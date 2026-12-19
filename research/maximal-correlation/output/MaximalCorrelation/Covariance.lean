module

public import QFTInfra.LatticeMaximalCorrelation.Definition
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local observables and reflected covariance

Subtracting a constant preserves locality, so the assumed positivity of the raw
pairing applies to the centered pairing as well. Its Cauchy–Schwarz inequality
also covers the case of a vanishing reflected norm.
-/

@[expose] public section
noncomputable section

namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {A B : Set Site} {F G : Configuration S → ℝ}

namespace IsLocalL2

theorem mono (hF : IsLocalL2 μ A F) (hAB : A ⊆ B) : IsLocalL2 μ B F :=
  ⟨hF.measurable, hF.memLp, hF.dependsOn.mono hAB⟩

theorem const (μ : Measure (Configuration S)) [IsFiniteMeasure μ] (A : Set Site) (c : ℝ) :
    IsLocalL2 μ A (fun _ => c) :=
  ⟨measurable_const, memLp_const c, fun _ _ _ => rfl⟩

theorem add (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ A G) : IsLocalL2 μ A (F + G) :=
  ⟨hF.measurable.add hG.measurable, hF.memLp.add hG.memLp,
    fun _ _ h => congrArg₂ (· + ·) (hF.dependsOn h) (hG.dependsOn h)⟩

theorem sub (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ A G) : IsLocalL2 μ A (F - G) :=
  ⟨hF.measurable.sub hG.measurable, hF.memLp.sub hG.memLp,
    fun _ _ h => congrArg₂ (· - ·) (hF.dependsOn h) (hG.dependsOn h)⟩

theorem neg (hF : IsLocalL2 μ A F) : IsLocalL2 μ A (-F) :=
  ⟨hF.measurable.neg, hF.memLp.neg, fun _ _ h => congrArg Neg.neg (hF.dependsOn h)⟩

theorem smul (hF : IsLocalL2 μ A F) (c : ℝ) : IsLocalL2 μ A (c • F) :=
  ⟨measurable_const.mul hF.measurable, hF.memLp.const_smul c,
    fun _ _ h => congrArg (c * ·) (hF.dependsOn h)⟩

theorem const_mul (hF : IsLocalL2 μ A F) (c : ℝ) : IsLocalL2 μ A (fun ω => c * F ω) :=
  hF.smul c

theorem fun_sum {ι : Type*} {s : Finset ι} {X : ι → Configuration S → ℝ}
    (hX : ∀ i ∈ s, IsLocalL2 μ A (X i)) : IsLocalL2 μ A (fun ω => ∑ i ∈ s, X i ω) :=
  ⟨s.measurable_sum fun i hi => (hX i hi).measurable,
    memLp_finsetSum s fun i hi => (hX i hi).memLp,
    fun _ _ h => Finset.sum_congr rfl fun i hi => (hX i hi).dependsOn h⟩

theorem sum {ι : Type*} {s : Finset ι} {X : ι → Configuration S → ℝ}
    (hX : ∀ i ∈ s, IsLocalL2 μ A (X i)) : IsLocalL2 μ A (∑ i ∈ s, X i) := by
  simpa only [← Finset.sum_apply] using fun_sum hX

/-- A site map carries the support to its image. No bijectivity is needed. -/
theorem pullback (hF : IsLocalL2 μ A F) {θ : Site → Site}
    (hθ : MeasurePreserving (fun ω : Configuration S => ω ∘ θ) μ μ) :
    IsLocalL2 μ (θ '' A) (fun ω => F (ω ∘ θ)) :=
  ⟨hF.measurable.comp hθ.measurable, hF.memLp.comp_measurePreserving hθ,
    fun _ _ h => hF.dependsOn fun i hi => h (θ i) ⟨i, hi, rfl⟩⟩

end IsLocalL2

section General

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {p : Ω → Ω'} {X Y : Ω' → ℝ}

/-- Covariance is unchanged by a measure-preserving change of variables. -/
theorem covariance_comp (hp : MeasurePreserving p μ ν) (hX : MemLp X 2 ν) (hY : MemLp Y 2 ν) :
    covariance (X ∘ p) (Y ∘ p) μ = covariance X Y ν := by
  rw [← covariance_map _ _ hp.measurable.aemeasurable, hp.map_eq]
  · rw [hp.map_eq]
    exact hX.aestronglyMeasurable
  · rw [hp.map_eq]
    exact hY.aestronglyMeasurable

theorem sq_le_of_quadratic {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * (t * t) + (2 * b) * t + c) : b ^ 2 ≤ a * c := by
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem covariance_sq_le [IsFiniteMeasure ν] (hX : MemLp X 2 ν) (hY : MemLp Y 2 ν) :
    covariance X Y ν ^ 2 ≤ variance X ν * variance Y ν := by
  apply sq_le_of_quadratic
  intro t
  have h := variance_nonneg (t • X + Y) ν
  rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at h
  linarith only [h]

end General

variable {half : Set Site} {θ : Site → Site}

/-- Move an involutive reflection from one argument of the covariance to the other. -/
theorem covariance_reflection_comm
    (hθ : MeasurePreserving (fun ω : Configuration S => ω ∘ θ) μ μ)
    (hinv : Function.Involutive θ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F (fun ω => G (ω ∘ θ)) μ = covariance G (fun ω => F (ω ∘ θ)) μ := by
  have h := covariance_comp hθ hF (hG.comp_measurePreserving hθ)
  have he : (fun ω : Configuration S => (ω ∘ θ) ∘ θ) = id := by
    funext ω i
    exact congrArg ω (hinv i)
  rw [Function.comp_assoc, show (fun ω : Configuration S => ω ∘ θ) ∘
    (fun ω => ω ∘ θ) = id from he, Function.comp_id, covariance_comm] at h
  exact h.symm

namespace ReflectionPositive

variable [IsFiniteMeasure μ]

/-- Centering both factors preserves reflection positivity. -/
theorem covariance_nonneg (hrp : ReflectionPositive μ half θ)
    (hθ : MeasurePreserving (fun ω : Configuration S => ω ∘ θ) μ μ)
    (hAfin : A.Finite) (hAsub : A ⊆ half) (hF : IsLocalL2 μ A F) :
    0 ≤ covariance F (fun ω => F (ω ∘ θ)) μ := by
  have he : (∫ ω, F (ω ∘ θ) ∂μ) = ∫ ω, F ω ∂μ := by
    rw [← integral_map hθ.measurable.aemeasurable, hθ.map_eq]
    rw [hθ.map_eq]
    exact hF.memLp.aestronglyMeasurable
  unfold covariance
  rw [he]
  exact hrp A hAfin hAsub _ (hF.sub (IsLocalL2.const μ A (∫ ω, F ω ∂μ)))

/-- Reflected Cauchy–Schwarz for observables on two finite sets in the same half-space. -/
theorem covariance_sq_le (hrp : ReflectionPositive μ half θ)
    (hθ : MeasurePreserving (fun ω : Configuration S => ω ∘ θ) μ μ)
    (hinv : Function.Involutive θ)
    (hAfin : A.Finite) (hAsub : A ⊆ half) (hBfin : B.Finite) (hBsub : B ⊆ half)
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) :
    covariance F (fun ω => G (ω ∘ θ)) μ ^ 2 ≤
      covariance F (fun ω => F (ω ∘ θ)) μ * covariance G (fun ω => G (ω ∘ θ)) μ := by
  apply sq_le_of_quadratic
  intro t
  have h := hrp.covariance_nonneg hθ (hAfin.union hBfin) (Set.union_subset hAsub hBsub)
    (((hF.mono Set.subset_union_left).smul t).add (hG.mono Set.subset_union_right))
  let F' := fun ω : Configuration S => F (ω ∘ θ)
  let G' := fun ω : Configuration S => G (ω ∘ θ)
  have hF' : MemLp F' 2 μ := hF.memLp.comp_measurePreserving hθ
  have hG' : MemLp G' 2 μ := hG.memLp.comp_measurePreserving hθ
  change 0 ≤ covariance (t • F + G) (t • F' + G') μ at h
  rw [covariance_add_left (hF.memLp.const_smul t) hG.memLp ((hF'.const_smul t).add hG'),
    covariance_smul_left, covariance_add_right hF.memLp (hF'.const_smul t) hG',
    covariance_add_right hG.memLp (hF'.const_smul t) hG', covariance_smul_right,
    covariance_smul_right, covariance_reflection_comm hθ hinv hG.memLp hF.memLp] at h
  dsimp only [F', G'] at h
  linarith only [h]

end ReflectionPositive

end QFTInfra.LatticeMaximalCorrelation
