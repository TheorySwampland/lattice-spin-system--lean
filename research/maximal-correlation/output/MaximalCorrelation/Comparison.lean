module

public import MaximalCorrelation.Average
public import MaximalCorrelation.Displacement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Comparing a pair with the pair of cube averages

The shift of each block ranges over the same positive octant of the coarse
lattice. Consequently the relative shift is bounded in sup norm by one side
length, independently of which pair of offsets was selected.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {F G H : Configuration S → ℝ} {L N : ℕ} {C K : ℝ}

private theorem covariance_avg_error (hμ : IsReflectionPositiveState μ) (a : Site)
    (hN : 0 < N) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (h : ∀ i ∈ range N, |covariance (shift (i • a) F) G μ - C| ≤ K) :
    |covariance (avg a N F) G μ - C| ≤ K := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs := (abs_sum_le_sum_abs (fun i => covariance (shift (i • a) F) G μ - C)
    (range N)).trans (sum_le_sum h)
  rw [sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at hs
  rw [avg, covariance_smul_left, line,
    covariance_sum_left' (fun i _ => mem_shift hμ (i • a) hF) hG,
    ← inv_mul_cancel_left₀ hn.ne' C, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn)]
  exact (inv_mul_le_iff₀ hn).mpr hs

private theorem offset_in_cube {i j k : ℕ} (hi : i ∈ range N) (hj : j ∈ range N)
    (hk : k ∈ range N) (L : ℕ) (c : Fin 3) :
    (((k • (L • (Pi.single (2 : Fin 3) 1 : Site)) +
      (j • (L • (Pi.single (1 : Fin 3) 1 : Site)) +
        i • (L • (Pi.single (0 : Fin 3) 1 : Site)))) c : ℤ) : ℝ) ∈
        Set.Icc (0 : ℝ) ((L : ℝ) * N) := by
  have aux (m : ℕ) (hm : m ∈ range N) :
      (m : ℝ) * L ∈ Set.Icc (0 : ℝ) ((L : ℝ) * N) := by
    refine ⟨by positivity, ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hm).le) (by positivity)
  fin_cases c
  · simpa [Pi.single_apply, Pi.smul_apply, nsmul_eq_mul] using aux i hi
  · simpa [Pi.single_apply, Pi.smul_apply, nsmul_eq_mul] using aux j hj
  · simpa [Pi.single_apply, Pi.smul_apply, nsmul_eq_mul] using aux k hk

private theorem covariance_cube_left_error (hμ : IsReflectionPositiveState μ)
    (hN : 0 < N) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (h : ∀ u : Site, (∀ c, (u c : ℝ) ∈ Set.Icc (0 : ℝ) ((L : ℝ) * N)) →
      |covariance (shift u F) G μ - C| ≤ K) :
    |covariance (cube L N F) G μ - C| ≤ K := by
  unfold cube
  apply covariance_avg_error hμ _ hN (mem_avg hμ _ _ (mem_avg hμ _ _ hF)) hG
  intro i hi
  rw [shift_avg, shift_avg]
  apply covariance_avg_error hμ _ hN (mem_avg hμ _ _ (mem_shift hμ _ hF)) hG
  intro j hj
  rw [shift_avg, shift_shift]
  apply covariance_avg_error hμ _ hN (mem_shift hμ _ hF) hG
  intro k hk
  rw [shift_shift]
  exact h _ (offset_in_cube hi hj hk L)

/-- Averaging the two observables independently keeps any uniform bound on
their relative displacement error. -/
theorem covariance_cube_error_of_shift (hμ : IsReflectionPositiveState μ)
    (hN : 0 < N) (hF : MemLp F 2 μ) (hH : MemLp H 2 μ)
    (h : ∀ w : Site, dist w 0 ≤ (L : ℝ) * N → |covariance F (shift w H) μ - C| ≤ K) :
    |covariance (cube L N F) (cube L N H) μ - C| ≤ K := by
  apply covariance_cube_left_error hμ hN hF (mem_cube hμ L N hH)
  intro u hu
  rw [covariance_comm]
  apply covariance_cube_left_error hμ hN hH (mem_shift hμ u hF)
  intro v hv
  have hd : dist (v - u) 0 ≤ (L : ℝ) * N := by
    rw [dist_zero_right, ← dist_eq_norm]
    apply (dist_pi_le_iff (by positivity : 0 ≤ (L : ℝ) * N)).mpr
    intro c
    rw [Int.dist_eq, abs_le]
    constructor <;> linarith [(hu c).1, (hu c).2, (hv c).1, (hv c).2]
  have hc := cov_shift hμ u hF (mem_shift hμ (v - u) hH)
  rw [shift_shift, add_sub_cancel] at hc
  rw [covariance_comm, hc]
  exact h _ hd

/-- The displacement error between the initial pair and the cube averages.
Both factors retain their original variances, even for zero-variance inputs. -/
theorem cube_covariance_error {x y : Site} {r b : ℕ} {M : ℝ}
    (hμ : IsReflectionPositiveState μ)
    (hm : 0 ≤ M) (hb : 2 * r ≤ b) (hxy : 4 * (b : ℝ) + 10 * ((L : ℝ) * N) ≤ dist x y)
    (hN : 0 < N)
    (hM : ∀ x y : Site, (b : ℝ) ≤ dist x y → ∀ F H : Configuration S → ℝ,
      IsLocalL2 μ (Metric.closedBall x r) F → IsLocalL2 μ (Metric.closedBall y r) H →
      |covariance F H μ| ≤ M * Real.sqrt (variance F μ * variance H μ))
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance (cube L N F) (cube L N H) μ - covariance F H μ| ≤
      5 * ((L : ℝ) * N) * (M / ((b : ℝ) + 1)) *
        Real.sqrt (variance F μ * variance H μ) := by
  apply covariance_cube_error_of_shift hμ hN hF.memLp hH.memLp
  intro w hw
  have hg : 4 * (b : ℝ) + 10 * dist w 0 ≤ dist x y := by linarith only [hw, hxy]
  refine (covariance_displacement_le hμ hm hb hg hM hF hH).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by norm_num)) (by positivity)) (Real.sqrt_nonneg _)

end QFTInfra.LatticeMaximalCorrelation
