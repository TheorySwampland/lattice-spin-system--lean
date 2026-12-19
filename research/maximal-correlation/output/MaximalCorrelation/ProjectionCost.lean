module

public import MaximalCorrelation.QuadraticForm
public import MaximalCorrelation.Symmetrize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of passing to the cubic average

The cost of a blend with weight `w` is the odd bound times `w / (1-w)`.
Seven half-averages and one two-thirds average cost nine units in total.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {r : ℕ} {F G : Configuration S → ℝ} {a : Site} {δ D : ℝ}

/-- An estimate on the current observable can be lifted to the initial one
by adding the accumulated cost to the coefficient of its variance. -/
private structure ProjectionCost (μ : Measure (Configuration S)) (r : ℕ)
    (a : Site) (δ : ℝ) (F G : Configuration S → ℝ) (loss : ℝ) : Prop where
  localL2 : IsLocalL2 μ (Metric.closedBall 0 r) G
  lift : ∀ A : ℝ, 0 < A → shiftedForm μ a δ G ≤ A * variance G μ →
    shiftedForm μ a δ F ≤ (A + loss) * variance F μ

private theorem ProjectionCost.extend (hμ : IsReflectionPositiveState μ)
    (hpos : ∀ X : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) X →
      0 ≤ shiftedForm μ a δ X)
    (n : Normal) (hD : 0 < D)
    (hodd : ∀ X : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) X →
      n.reflect 0 X = -X → shiftedForm μ a δ X ≤ D * variance X μ)
    {w q : ℝ} (hq : 0 < q) (hw : w < 1) (he : w = q * (1-w))
    {c : ℝ} (h : ProjectionCost μ r a δ F G c) :
    ProjectionCost μ r a δ F (n.blend w G) (c + q*D) := by
  have hg := h.localL2
  have hb := n.blend_local hμ w hg
  refine ⟨hb, ?_⟩
  intro A ha hu
  have hv := hodd _ (hg.sub hb) (n.blend_odd w G)
  have hd : variance (G - n.blend w G) μ = q * (variance G μ - variance (n.blend w G) μ) := by
    apply mul_left_cancel₀ (sub_pos.mpr hw).ne'
    rw [n.variance_blend hμ w hg.memLp, ← mul_assoc, mul_comm (1-w), ← he]
  rw [hd, ← mul_assoc, mul_comm D q] at hv
  have hnext := shiftedForm_recombine hμ hpos hg hb ha (mul_pos hq hD) hu hv
  rw [show A + (c + q*D) = (A + q*D) + c by ring]
  exact h.lift _ (by positivity) hnext

/-- An odd bound for the five normals through the distinguished axis
suffices to reduce the estimate to a face-invariant observable. -/
theorem lift_face_invariant (hμ : IsReflectionPositiveState μ)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i : Fin 3) (hD : 0 < D)
    (hpos : ∀ X : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) X →
      0 ≤ shiftedForm μ a δ X)
    (hodd : ∀ n : Normal, 1 ≤ n.ht (Normal.axis i).v →
      ∀ X : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) X →
      n.reflect 0 X = -X → shiftedForm μ a δ X ≤ D * variance X μ)
    {A : ℝ} (hA : 0 < A)
    (hs : ∀ X : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) X →
      FaceInvariant X → (Normal.axis i).reflect 0 X = X →
      shiftedForm μ a δ X ≤ A * variance X μ) :
    shiftedForm μ a δ F ≤ (A + 9*D) * variance F μ := by
  have indices : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨j,k,hij,hik,hjk⟩ := indices i
  have half (n : Normal) (ht : 1 ≤ n.ht (Normal.axis i).v) {G : Configuration S → ℝ}
      {c : ℝ} (h : ProjectionCost μ r a δ F G c) :
      ProjectionCost μ r a δ F (n.blend (1/2) G) (c + 1*D) :=
    ProjectionCost.extend hμ hpos n hD (hodd n ht) (by norm_num) (by norm_num)
      (by norm_num) h
  let x := Normal.axis i
  let m := Normal.diag i j hij (-1) (Or.inr rfl)
  let m' := Normal.diag i j hij 1 (Or.inl rfl)
  let n := Normal.diag i k hik (-1) (Or.inr rfl)
  let n' := Normal.diag i k hik 1 (Or.inl rfl)
  have hx : 1 ≤ x.ht (Normal.axis i).v := by simp [x]
  have hm : 1 ≤ m.ht (Normal.axis i).v := by simp [m, hij.symm]
  have hm' : 1 ≤ m'.ht (Normal.axis i).v := by simp [m', hij.symm]
  have hn : 1 ≤ n.ht (Normal.axis i).v := by simp [n, hik.symm]
  have hn' : 1 ≤ n'.ht (Normal.axis i).v := by simp [n', hik.symm]
  have h₀ : ProjectionCost μ r a δ F F 0 := ⟨hF, fun _ _ h => by rwa [add_zero]⟩
  have h₁ := half x hx (half m' hm' (half m hm h₀))
  have h₂ := half x hx (half n' hn' (half n hn h₁))
  have h₃ := ProjectionCost.extend hμ hpos m hD (hodd m hm)
    (w := 2/3) (q := 2) (by norm_num) (by norm_num) (by norm_num) h₂
  have h₄ := half n hn h₃
  have hv := symmetrize_invariant i j k hij hik hjk F
  have hfinal := h₄.lift A hA (hs _ h₄.localL2 hv.1 hv.2)
  exact hfinal.trans_eq (by ring)

end QFTInfra.LatticeMaximalCorrelation
