module

public import MaximalCorrelation.ProjectionCost
public import MaximalCorrelation.OddDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to a face-invariant observable at fixed separation

For an axial displacement of length `d`, add `3/5` times the scale ratio
times ordinary variance to autocovariance. This form is positive on the
whole cube. Each discarded odd function costs at most `5/3` times the
scale ratio in this form. The eight blends cost fifteen times that ratio.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {r d : ℕ} {F : Configuration S → ℝ}

omit [IsFiniteMeasure μ] in
private theorem reflected_of_even (i : Fin 3) (d : ℕ)
    (he : (Normal.axis i).reflect 0 F = F) :
    (Normal.axis i).reflectedCov μ d F = covariance F (shift (d • (Normal.axis i).v) F) μ := by
  have h := (Normal.axis i).reflect_reflect d 0 F
  rw [he, sub_zero, natCast_zsmul] at h
  rw [Normal.reflectedCov, h]

theorem scalar_reduction (hμ : IsReflectionPositiveState μ) (hd : 100*(r+1) ≤ d)
    (i : Fin 3) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (he : (Normal.axis i).reflect 0 F = F) {A : ℝ} (ha : 0 ≤ A)
    (hs : ∀ X : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) X →
      FaceInvariant X → (Normal.axis i).reflect 0 X = X →
      (Normal.axis i).reflectedCov μ d X ≤ A * variance X μ) :
    (Normal.axis i).reflectedCov μ d F ≤
      (A + 15 * ((1 + (r : ℝ)) / d)) * variance F μ := by
  let ρ := (1 + (r : ℝ)) / d
  let a := d • (Normal.axis i).v
  have hd' : 0 < d := by omega
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hpos (X : Configuration S → ℝ) (hX : IsLocalL2 μ (Metric.closedBall 0 r) X) :
      0 ≤ shiftedForm μ a (3/5 * ρ) X := by
    have h := axial_cov_lower_sharp hμ hd hX i
    rw [mul_div_assoc (17/33 : ℝ)] at h
    change -(17/33 * ρ * variance X μ) ≤ covariance X (shift a X) μ at h
    unfold shiftedForm
    linarith only [h, mul_nonneg hρ.le (variance_nonneg X μ)]
  have hodd (n : Normal) (ht : 1 ≤ n.ht (Normal.axis i).v) (X : Configuration S → ℝ)
      (hX : IsLocalL2 μ (Metric.closedBall 0 r) X) (ho : n.reflect 0 X = -X) :
      shiftedForm μ a (3/5 * ρ) X ≤ (5/3 * ρ) * variance X μ := by
    have h := odd_direction_cov_sharp hμ hd hX i n ht ho
    rw [mul_div_assoc (52/49 : ℝ)] at h
    change covariance X (shift a X) μ ≤ 52/49 * ρ * variance X μ at h
    unfold shiftedForm
    linarith only [h, mul_nonneg hρ.le (variance_nonneg X μ)]
  have hscalar (X : Configuration S → ℝ) (hX : IsLocalL2 μ (Metric.closedBall 0 r) X)
      (hf : FaceInvariant X) (heX : (Normal.axis i).reflect 0 X = X) :
      shiftedForm μ a (3/5 * ρ) X ≤ (A + 3/5 * ρ) * variance X μ := by
    rw [shiftedForm, add_mul]
    exact add_le_add (by rw [← reflected_of_even i d heX]; exact hs X hX hf heX) le_rfl
  have h := lift_face_invariant hμ hF i (by positivity : 0 < 5/3*ρ) hpos hodd
    (by positivity : 0 < A + 3/5*ρ) hscalar
  rw [shiftedForm] at h
  rw [reflected_of_even i d he]
  change covariance F (shift a F) μ ≤ (A + 15 * ρ) * variance F μ
  linarith only [h]

end QFTInfra.LatticeMaximalCorrelation
