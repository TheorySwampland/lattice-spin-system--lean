module

public import QFTInfra.LatticeMaximalCorrelation.Definition

/-!
# Lattice normals

The height of one normal step is two, so increasing the mirror offset by one
moves the mirror by half a step. This convention treats an axial bond plane
and a face-diagonal plane in the same way.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory

/-- Data common to a coordinate or face-diagonal family of reflections. -/
structure Normal where
  v : Site
  ht : Site →+ ℤ
  ht_v : ht v = 2
  isom : Isometry (fun x : Site => x - ht x • v)
  unit : dist v 0 = 1
  bound : ∀ x : Site, |(ht x : ℝ)| ≤ 2 * dist x 0
  symm : ∀ {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)},
    IsReflectionPositiveState μ →
      MeasurePreserving (fun ω => ω ∘ fun x : Site => x - ht x • v) μ μ
  rp : ∀ {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)},
    IsReflectionPositiveState μ → ∀ k : ℤ,
      ReflectionPositive μ {x | k ≤ ht x} (fun x => x + (k - ht x) • v)

/-- The mirror with normal `n` and level `k`. -/
def Normal.mirror (n : Normal) (k : ℤ) (x : Site) : Site :=
  x + (k - n.ht x) • n.v

end QFTInfra.LatticeMaximalCorrelation
