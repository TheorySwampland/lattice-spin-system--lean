module

public import MaximalCorrelation.ReflectedDifference
public import MaximalCorrelation.Axis

/-!
# Averages with a central reflection
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

variable {S : Type}

/-- The part retained when averaging an observable with one reflection. -/
def Normal.blend (n : Normal) (w : ℝ) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  (1-w) • F + w • n.reflect 0 F

/-- Invariance under the central face-diagonal mirrors. -/
def FaceInvariant (F : Configuration S → ℝ) : Prop :=
  ∀ (u v : Fin 3) (huv : u ≠ v) (ε : ℤ) (hε : ε = 1 ∨ ε = -1),
    (Normal.diag u v huv ε hε).reflect 0 F = F

end QFTInfra.LatticeMaximalCorrelation
