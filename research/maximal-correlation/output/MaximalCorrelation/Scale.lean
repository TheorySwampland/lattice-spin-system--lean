module

public import MaximalCorrelation.BlockVariance
public import MaximalCorrelation.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iteration over separation scales

At stride `L = 4 * (r + 1)`, use averages with `N` points along each axis.
The previous estimate applies at distance `b = 50 * L * N`. At distance
`5 * b` the translation error costs at most one tenth of the previous bound.
This gives a factor of five improvement after adding the averaged term.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {r L N : ℕ}

/-- A uniform bound at every distance greater than or equal to `d`. Using
the two variances directly avoids normalizing a zero-variance observable. -/
def AtDistance (μ : Measure (Configuration S)) (r d : ℕ) (M : ℝ) : Prop :=
  ∀ x y : Site, (d : ℝ) ≤ dist x y → ∀ F H : Configuration S → ℝ,
    IsLocalL2 μ (Metric.closedBall x r) F → IsLocalL2 μ (Metric.closedBall y r) H →
    |covariance F H μ| ≤ M * Real.sqrt (variance F μ * variance H μ)

variable [IsProbabilityMeasure μ]

theorem atDistance_trivial {M : ℝ} (h : 1 ≤ M) (r d : ℕ) : AtDistance μ r d M := by
  intro x y _ F H hF hH
  exact (Real.abs_le_sqrt (covariance_sq_le hF.memLp hH.memLp)).trans
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) h)

private theorem scale_arithmetic {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    393216 / m + 5 * (l * m) * (3932160 / m / (50 * l * m + 1)) ≤
      3932160 / (5 * m) := by
  field_simp
  linarith

/-- Pass from separation `50 * L * N` to five times that separation. -/
theorem AtDistance.step (h : AtDistance μ r (50 * L * N) (3932160 / (N : ℝ)))
    (hμ : IsReflectionPositiveState μ) (hL : L = 4 * (r + 1)) (hN : 0 < N) :
    AtDistance μ r (50 * L * (5 * N)) (3932160 / ((5 * N : ℕ) : ℝ)) := by
  intro x y hd F H hF hH
  have hL' : 0 < L := by omega
  have hb : 2 * r ≤ 50 * L * N :=
    (show 2 * r ≤ 50 * L by omega).trans (Nat.le_mul_of_pos_right _ hN)
  have hxy : 4 * ((50 * L * N : ℕ) : ℝ) + 10 * ((L : ℝ) * N) ≤ dist x y := by
    push_cast at hd ⊢
    linarith only [hd, show 0 ≤ (L : ℝ) * N by positivity]
  have herr := cube_covariance_error (M := 3932160 / (N : ℝ)) hμ
    (by positivity) hb hxy hN h hF hH
  have hav := cube_covariance_le hμ hL hN hF hH
  have ht := abs_sub_le (covariance F H μ)
    (covariance (cube L N F) (cube L N H) μ) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ht
  have hsum := ht.trans (add_le_add herr hav)
  rw [add_comm, ← add_mul] at hsum
  push_cast at hsum ⊢
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (scale_arithmetic (by exact_mod_cast hL') (by exact_mod_cast hN)) (Real.sqrt_nonneg _))

/-- No supremum over observables or laws is needed for the induction. -/
theorem atDistance_pow (hμ : IsReflectionPositiveState μ) (hL : L = 4 * (r + 1)) (k : ℕ) :
    AtDistance μ r (50 * L * 5^k) (3932160 / ((5^k : ℕ) : ℝ)) := by
  induction k with
  | zero => exact atDistance_trivial (by norm_num) _ _
  | succ k ih =>
    rw [pow_succ']
    exact ih.step hμ hL (by positivity)

/-- An explicit universal constant for the equal-radius estimate. -/
theorem equal_radius : EqualRadiusBound 3932160000 := by
  intro S _ μ _ hμ x y r hd F H hF hH
  let L := 4 * (r + 1)
  have hl : 0 < (L : ℝ) := by unfold L; positivity
  have hbase : 50 * (L : ℝ) = 200 * (1 + (r : ℝ)) := by
    dsimp [L]
    push_cast
    ring
  by_cases h : 50 * (L : ℝ) ≤ dist x y
  · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
      ((one_le_div (by positivity : 0 < 50 * (L : ℝ))).mpr h) (by norm_num : (1 : ℝ) < 5)
    have hdist : ((50 * L * 5 ^ k : ℕ) : ℝ) ≤ dist x y := by
      push_cast
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hk
    have he := atDistance_pow hμ (r := r) (L := L) rfl k x y hdist F H hF hH
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    push_cast
    rw [div_le_div_iff₀ (by positivity) hd]
    rw [div_lt_iff₀ (by positivity), pow_succ, hbase] at hk'
    linarith only [hk']
  · apply (atDistance_trivial (μ := μ) (M := 3932160000 * (1 + (r : ℝ)) / dist x y)
      _ r 0) x y (by simp) F H hF hH
    rw [one_le_div hd]
    linarith [Nat.cast_nonneg (α := ℝ) r]

end QFTInfra.LatticeMaximalCorrelation
