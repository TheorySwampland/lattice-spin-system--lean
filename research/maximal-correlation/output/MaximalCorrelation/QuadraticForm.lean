module

public import MaximalCorrelation.Projection
public import MaximalCorrelation.AxialBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The quadratic cost of a reflection projection

Adding a multiple of the variance makes the axial covariance positive on a
fixed cube. A weighted Cauchy–Schwarz inequality for this quadratic form
charges the discarded part of each projection to the variance it removes.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G : Configuration S → ℝ} {r : ℕ} {a : Site} {δ : ℝ}

def shiftedForm (μ : Measure (Configuration S)) (a : Site) (δ : ℝ)
    (F : Configuration S → ℝ) : ℝ :=
  covariance F (shift a F) μ + δ * variance F μ

theorem Normal.blend_local (n : Normal) (hμ : IsReflectionPositiveState μ) (w : ℝ)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) :
    IsLocalL2 μ (Metric.closedBall 0 r) (n.blend w F) := by
  have hr := n.reflect_ball hμ 0 hF
  rw [n.mirror_zero, map_zero, zero_smul, sub_zero] at hr
  exact (hF.smul _).add (hr.smul _)

omit [MeasurableSpace S] in
theorem Normal.blend_residual (n : Normal) (w : ℝ) (F : Configuration S → ℝ) :
    F - n.blend w F = w • (F - n.reflect 0 F) := by
  unfold blend
  module

omit [MeasurableSpace S] in
theorem Normal.blend_odd (n : Normal) (w : ℝ) (F : Configuration S → ℝ) :
    n.reflect 0 (F - n.blend w F) = -(F - n.blend w F) := by
  rw [n.blend_residual]
  change w • (n.reflect 0 F - n.reflect 0 (n.reflect 0 F)) = -_
  rw [n.reflect_reflect, sub_self, zero_smul, shift_zero, ← smul_neg, neg_sub]

variable [IsFiniteMeasure μ]

theorem Normal.variance_blend (n : Normal) (hμ : IsReflectionPositiveState μ)
    (w : ℝ) (hF : MemLp F 2 μ) :
    (1-w) * variance (F - n.blend w F) μ =
      w * (variance F μ - variance (n.blend w F) μ) := by
  have hR := n.mem_reflect hμ 0 hF
  have hv : variance (n.reflect 0 F) μ = variance F μ :=
    (n.mirror_preserving hμ 0).variance_fun_comp hF.aemeasurable
  rw [n.blend_residual, variance_smul, variance_sub hF hR, blend,
    variance_add (hF.const_smul _) (hR.const_smul _), variance_smul, variance_smul,
    covariance_smul_left, covariance_smul_right, hv]
  ring

private theorem shiftedForm_add (hμ : IsReflectionPositiveState μ)
    (a : Site) (δ : ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (s t : ℝ) :
    shiftedForm μ a δ (s • F + t • G) =
      s^2 * shiftedForm μ a δ F + t^2 * shiftedForm μ a δ G + s*t *
      (covariance F (shift a G) μ + covariance G (shift a F) μ + 2*δ*covariance F G μ) := by
  have hf := mem_shift hμ a hF
  have hg := mem_shift hμ a hG
  unfold shiftedForm
  rw [shift_add, shift_smul, shift_smul, variance_add (hF.const_smul _) (hG.const_smul _),
    variance_smul, variance_smul, covariance_add_left (hF.const_smul _) (hG.const_smul _)
      ((hf.const_smul _).add (hg.const_smul _)),
    covariance_add_right (hF.const_smul _) (hf.const_smul _) (hg.const_smul _),
    covariance_add_right (hG.const_smul _) (hf.const_smul _) (hg.const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right]
  ring

/-- A bound on a projected observable and a bound on the residual combine
additively when the latter is paid from the loss of ordinary variance. -/
theorem shiftedForm_recombine (hμ : IsReflectionPositiveState μ)
    (hpos : ∀ X : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) X →
      0 ≤ shiftedForm μ a δ X)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (hG : IsLocalL2 μ (Metric.closedBall 0 r) G)
    {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hu : shiftedForm μ a δ G ≤ A * variance G μ)
    (hv : shiftedForm μ a δ (F-G) ≤ B * (variance F μ - variance G μ)) :
    shiftedForm μ a δ F ≤ (A+B) * variance F μ := by
  have hH := hF.sub hG
  have h := hpos _ ((hG.smul B).add (hH.smul (-A)))
  rw [shiftedForm_add hμ _ _ hG.memLp hH.memLp] at h
  have he := shiftedForm_add hμ a δ hG.memLp hH.memLp 1 1
  rw [one_smul, one_smul, add_sub_cancel] at he
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (A+B)*B by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ (A+B)*A by positivity)
  linarith only [h, h₁, h₂, congrArg (fun z : ℝ => A*B*z) he]

end QFTInfra.LatticeMaximalCorrelation
