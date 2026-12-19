module

public import MaximalCorrelation.Rectangular
import MaximalCorrelation.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variance loss from increment bounds

The second difference of the variance of a line sum is twice its endpoint
covariance. Subtracting a cubic polynomial leaves a sequence with increasing
second differences. Its quotient by the squared length is increasing as well.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

/-- A sequence with zero initial values and nonnegative increasing curvature
grows at least quadratically. -/
private theorem quadratic_growth {R u : ℕ → ℝ} (hr₀ : R 0 = 0) (hr₁ : R 1 = 0)
    (hu : ∀ n, R (n+2) - 2 * R (n+1) + R n = u n)
    (hu₀ : 0 ≤ u 0) (hmono : Monotone u)
    {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    R n / (n : ℝ)^2 ≤ R m / (m : ℝ)^2 := by
  have hd (k : ℕ) : 0 ≤ R (k+1) - R k ∧ R (k+1) - R k ≤ (k : ℝ) * u k := by
    induction k with
    | zero => simp [hr₀, hr₁]
    | succ k ih =>
      rw [Nat.cast_succ]
      constructor
      · linarith only [ih.1, hu k, hu₀.trans (hmono (Nat.zero_le k))]
      · have h := mul_le_mul_of_nonneg_left (hmono (Nat.le_succ k))
          (show 0 ≤ (k : ℝ) + 1 by positivity)
        linarith only [ih.2, hu k, h]
  have hR : Monotone R := monotone_nat_of_le_succ fun k => sub_nonneg.mp (hd k).1
  have hs (k : ℕ) : ((k : ℝ)+1) * R k ≤ ((k : ℝ)-1) * R (k+1) := by
    induction k with
    | zero => simp [hr₀, hr₁]
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith only [ih, (hd k).2, congrArg (fun x : ℝ => (k : ℝ) * x) (hu k)]
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hn.trans_le hnm
    refine ih.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    rw [Nat.cast_succ]
    have he := mul_le_mul_of_nonneg_left (hs m) (show 0 ≤ (m : ℝ)+1 by positivity)
    have hp := hR (Nat.zero_le (m+1))
    rw [hr₀] at hp
    linarith only [he, hp]

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {F : Configuration S → ℝ}

/-- Adding one term at each end identifies the curvature with the
covariance at the distance between those two new terms. -/
private theorem var_line_curvature (hμ : IsReflectionPositiveState μ) (a : Site)
    (hF : MemLp F 2 μ) (n : ℕ) :
    variance (line a (n+2) F) μ - 2 * variance (line a (n+1) F) μ +
      variance (line a n F) μ =
        2 * variance F μ - variance (incr ((n+1) • a) F) μ := by
  have hhead (m : ℕ) : line a (m+1) F = F + shift a (line a m F) := by
    rw [line, sum_range_succ', line, shift_sum, zero_smul, shift_zero, add_comm]
    apply congrArg (F + ·)
    apply sum_congr rfl
    intro i _
    rw [shift_shift, add_smul, one_smul, add_comm a]
  have hdiff (m : ℕ) :
      variance (line a (m+1) F) μ - variance (line a m F) μ =
        variance F μ + 2 * covariance F (shift a (line a m F)) μ := by
    have hm := mem_line hμ a m hF
    rw [hhead, variance_add hF (mem_shift hμ _ hm), var_shift hμ _ hm, add_sub_cancel_right]
  have hsum : line a (n+1) F = line a n F + shift (n • a) F := sum_range_succ _ _
  have h := hdiff (n+1)
  conv_rhs at h =>
    rw [hsum, shift_add, covariance_add_right hF (mem_shift hμ _ (mem_line hμ _ _ hF))
      (mem_shift hμ _ (mem_shift hμ _ hF)), shift_shift, add_comm a, ← succ_nsmul]
  rw [var_incr_eq hμ _ hF]
  linarith only [h, hdiff n]

/-- An upper bound on each increase in the variance of an increment controls
the loss when extending an average from length `n` to any larger length `m`. -/
theorem var_avg_loss_of_step (hμ : IsReflectionPositiveState μ) (a : Site)
    (hF : MemLp F 2 μ)
    (hstep : ∀ t : ℕ, variance (incr ((t+2) • a) F) μ -
      variance (incr ((t+1) • a) F) μ ≤ 3 / 2 * variance (incr a F) μ)
    {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    variance (avg a n F) μ - variance (avg a m F) μ ≤
      ((m : ℝ) - n) * variance (incr a F) μ / 4 := by
  let d := variance (incr a F) μ
  let R (i : ℕ) := variance (line a i F) μ -
    (i : ℝ)^2 * (variance F μ - ((i : ℝ)-1) * d / 4)
  let u (i : ℕ) := (1 + 3 / 2 * (i : ℝ)) * d - variance (incr ((i+1) • a) F) μ
  have hr₀ : R 0 = 0 := by simp [R, line]
  have hr₁ : R 1 = 0 := by simp [R, line]
  have hu (i : ℕ) : R (i+2) - 2 * R (i+1) + R i = u i := by
    simp only [R, u, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith only [var_line_curvature hμ a hF i]
  have hu₀ : 0 ≤ u 0 := by simp [u, d]
  have hmono : Monotone u := by
    apply monotone_nat_of_le_succ
    intro i
    simp only [u, Nat.cast_succ, d]
    linarith only [hstep i]
  have he (i : ℕ) (hi : 0 < i) :
      R i / (i : ℝ)^2 = variance (avg a i F) μ -
        (variance F μ - ((i : ℝ)-1) * d / 4) := by
    have hi' : (i : ℝ) ≠ 0 := by positivity
    rw [avg, variance_smul]
    unfold R
    field_simp
  have h := quadratic_growth hr₀ hr₁ hu hu₀ hmono hn hm
  rw [he n hn, he m (hn.trans_le hm)] at h
  unfold d at h
  linarith only [h]

/-- Doubling one side at a time gives a reciprocal length estimate from a
two-dimensional transverse gradient bound and the axial increment estimate. -/
theorem cube_variance_incremental (hμ : IsReflectionPositiveState μ)
    {L : ℕ} {K : ℝ} (hF : MemLp F 2 μ)
    (hzero : Tendsto (fun N : ℕ => variance (cube L N F) μ) atTop (𝓝 0))
    (htrans : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ M P : ℕ, 0 < M → 0 < P →
        variance (incr (L • (Normal.axis i).v)
          (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
          K / ((M : ℝ) * P) * variance F μ)
    (hstep : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ M P n : ℕ, 0 < M → 0 < P →
        let G := avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F)
        let a := L • (Normal.axis i).v
        variance (incr ((n+2) • a) G) μ - variance (incr ((n+1) • a) G) μ ≤
          3 / 2 * variance (incr a G) μ)
    {N : ℕ} (hN : 0 < N) :
    variance (cube L N F) μ ≤ (7 / 8 * K) / (N : ℝ) * variance F μ := by
  refine (cube_variance_of_rectangular_loss (C := K * variance F μ)
    hzero ?_ hN).trans_eq ?_
  · intro i j k hij hik hjk M P n hM hP hn
    have hG := mem_avg hμ (L • (Normal.axis j).v) M
      (mem_avg hμ (L • (Normal.axis k).v) P hF)
    have h := var_avg_loss_of_step hμ (L • (Normal.axis i).v) hG
      (fun t => hstep i j k hij hik hjk M P t hM hP) hn (Nat.le_add_right n n)
    rw [Nat.cast_add, add_sub_cancel_left] at h
    refine h.trans ?_
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htrans i j k hij hik hjk M P hM hP)
        (Nat.cast_nonneg n)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
    ring
  · ring

end QFTInfra.LatticeMaximalCorrelation
