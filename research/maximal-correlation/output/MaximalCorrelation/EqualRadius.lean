module

public import QFTInfra.LatticeMaximalCorrelation.Definition

/-!
# The equal-radius estimate
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

/-- The common-radius bound at all positive center distances. -/
def EqualRadiusBound (C : ℝ) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure (Configuration S)) [IsProbabilityMeasure μ],
    IsReflectionPositiveState μ →
    ∀ (x y : Site) (r : ℕ), 0 < dist x y →
    ∀ F H : Configuration S → ℝ,
      IsLocalL2 μ (Metric.closedBall x r) F →
      IsLocalL2 μ (Metric.closedBall y r) H →
      |covariance F H μ| ≤ C * (1 + (r : ℝ)) / dist x y *
        Real.sqrt (variance F μ * variance H μ)

end QFTInfra.LatticeMaximalCorrelation
