module

public import MaximalCorrelation.LineGradient
public import MaximalCorrelation.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block averages of arbitrary local observables

The line estimate, applied first in an axial direction and then twice along
face diagonals, bounds the gradients of a three-dimensional average. Dyadic
variance losses telescope, and mixing removes the limiting variance.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ] {F H : Configuration S → ℝ}
  {x y : Site} {r L N : ℕ}

/-- The origin case of the local block estimate on a sublattice of stride
four times the radius plus four. -/
theorem cube_variance_zero (hμ : IsReflectionPositiveState μ)
    (hL : L = 4 * (r + 1)) (hN : 0 < N)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) :
    variance (cube L N F) μ ≤ 393216 / (N : ℝ) * variance F μ :=
  cube_variance_of_gradient hμ hF.memLp
    (cube_tendsto hμ (site_closedBall_finite _ _) hF (show 0 < L by omega))
    (fun _ hn => cube_gradient hμ (line_gradient hμ) hL hn hF) hN

/-- No parity, sign, boundedness or single-site conditions on the observable. -/
theorem cube_variance (hμ : IsReflectionPositiveState μ)
    (hL : L = 4 * (r + 1)) (hN : 0 < N)
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) :
    variance (cube L N F) μ ≤ 393216 / (N : ℝ) * variance F μ := by
  have h := hF.shift_ball hμ (-x)
  rw [neg_add_cancel] at h
  have hc := cube_variance_zero hμ hL hN h
  have he : cube L N (shift (-x) F) = shift (-x) (cube L N F) := by
    simp only [cube, shift_avg]
  rwa [he, var_shift hμ _ (mem_cube hμ L N hF.memLp), var_shift hμ _ hF.memLp] at hc

/-- Two independently translated averages are paired by ordinary
Cauchy–Schwarz. This also handles degenerate variances. -/
theorem cube_covariance_le (hμ : IsReflectionPositiveState μ)
    (hL : L = 4 * (r + 1)) (hN : 0 < N)
    (hF : IsLocalL2 μ (Metric.closedBall x r) F)
    (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance (cube L N F) (cube L N H) μ| ≤
      393216 / (N : ℝ) * Real.sqrt (variance F μ * variance H μ) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _))]
  refine (covariance_sq_le (mem_cube hμ L N hF.memLp) (mem_cube hμ L N hH.memLp)).trans ?_
  rw [pow_two, mul_mul_mul_comm]
  exact mul_le_mul (cube_variance hμ hL hN hF) (cube_variance hμ hL hN hH)
    (variance_nonneg _ _) (mul_nonneg (by positivity) (variance_nonneg _ _))

end QFTInfra.LatticeMaximalCorrelation
