module

public import MaximalCorrelation.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing positive-time correlations

Cauchy–Schwarz covers lags zero and one. A uniform bound on the remaining
absolute lag sum then gives inverse-length decay of the variance.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

/-- The lag sum starts at two. The observable need not have a definite parity. -/
theorem var_avg_of_lag {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsFiniteMeasure μ] (hμ : IsReflectionPositiveState μ) (a : Site)
    {H : Configuration S → ℝ} (hH : MemLp H 2 μ)
    (hlag : ∀ M : ℕ, (∑ m ∈ range M, |covariance H (shift ((m + 2) • a) H) μ|) ≤
      4 * variance H μ) {N : ℕ} (hN : 0 < N) :
    variance (avg a N H) μ ≤ 16 / (N : ℝ) * variance H μ := by
  let g (i : ℕ) := |covariance H (shift (i • a) H) μ|
  have hg (i : ℕ) : g i ≤ variance H μ := by
    have h := Real.abs_le_sqrt (covariance_sq_le hH (mem_shift hμ (i • a) hH))
    rw [var_shift hμ _ hH, Real.sqrt_mul_self (variance_nonneg _ _)] at h
    exact h
  have ht : (∑ m ∈ range N, g (m + 2)) ≤ 4 * variance H μ := hlag N
  have hsum : (∑ i ∈ range N, g i) ≤ 8 * variance H μ := by
    calc
      _ ≤ ∑ i ∈ range (N + 2), g i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
      _ = (∑ m ∈ range N, g (m + 2)) + g 1 + g 0 := by
        rw [sum_range_succ', sum_range_succ']
      _ ≤ _ := by linarith only [ht, hg 0, hg 1, variance_nonneg H μ]
  refine (var_avg_le_cesaro hμ a N hH).trans ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN'.le)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

end QFTInfra.LatticeMaximalCorrelation
