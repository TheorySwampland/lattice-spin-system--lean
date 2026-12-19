module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Local observables and reflections on the cubic lattice

The spatial symmetries act on sites. They do not act on the spin values.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The cubic lattice with its maximum metric. -/
abbrev Site : Type := Fin 3 → ℤ

/-- A spin at every site, with the product measurable space. -/
abbrev Configuration (S : Type) : Type := Site → S

variable {S : Type} [MeasurableSpace S]

/-- A real square-integrable observable determined by the spins in `A`. -/
structure IsLocalL2 (μ : Measure (Configuration S)) (A : Set Site)
    (F : Configuration S → ℝ) : Prop where
  measurable : Measurable F
  memLp : MemLp F 2 μ
  dependsOn : DependsOn F A

/-- Translation moves the support of an observable by `a`. -/
def translate (a : Site) (ω : Configuration S) : Configuration S :=
  fun x => ω (a + x)

/-- A permutation of the three coordinate axes followed by sign changes. -/
def signedPermutation (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (x : Site) : Site :=
  fun i => ε i * x (π i)

/-- Reflection in the plane `2 xᵢ = k`. Even and odd offsets give site and bond planes. -/
def axisReflection (i : Fin 3) (k : ℤ) (x : Site) : Site :=
  Function.update x i (k - x i)

/-- Reflection in the face-diagonal plane `xᵢ + ε xⱼ = k`, for distinct axes and `ε = ±1`. -/
def diagonalReflection (i j : Fin 3) (ε k : ℤ) (x : Site) : Site :=
  fun l => if l = i then k - ε * x j else if l = j then ε * (k - x i) else x l

/-- Positivity of the reflected pairing on observables of finite subsets of the half-space. -/
def ReflectionPositive (μ : Measure (Configuration S)) (half : Set Site) (θ : Site → Site) : Prop :=
  ∀ A : Set Site, A.Finite → A ⊆ half →
    ∀ F : Configuration S → ℝ, IsLocalL2 μ A F → 0 ≤ ∫ ω, F ω * F (ω ∘ θ) ∂μ

/-- The state is stationary, mixing under translations, invariant under all cubic
symmetries and reflection positive in the coordinate and face-diagonal planes.
The cofinite filter means that the displacement leaves every finite set. -/
structure IsReflectionPositiveState (μ : Measure (Configuration S)) : Prop where
  stationary : ∀ a : Site, MeasurePreserving (translate a) μ μ
  mixing : ∀ A B : Set Site, A.Finite → B.Finite →
    ∀ F H : Configuration S → ℝ, IsLocalL2 μ A F → IsLocalL2 μ B H →
      Tendsto (fun a : Site => covariance F (H ∘ translate a) μ) cofinite (𝓝 0)
  cubic : ∀ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
    MeasurePreserving (fun ω => ω ∘ signedPermutation π ε) μ μ
  axis : ∀ (i : Fin 3) (k : ℤ),
    ReflectionPositive μ {x | k ≤ 2 * x i} (axisReflection i k)
  diagonal : ∀ i j : Fin 3, i ≠ j → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ k : ℤ,
    ReflectionPositive μ {x | k ≤ x i + ε * x j} (diagonalReflection i j ε k)

end QFTInfra.LatticeMaximalCorrelation
