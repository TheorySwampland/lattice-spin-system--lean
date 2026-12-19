module

public import MaximalCorrelation.LongScale

/-!
# Maximal correlation between arbitrary blocks in the cubic lattice

At equal radii the bound follows by iteration over the distance. Reflecting
in the midpoint plane of a maximal coordinate gives the geometric mean of
the two equal-radius bounds, with the same absolute constant.
-/

@[expose] public section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

/-- The explicit uniform estimate, available without unpacking an existential. -/
theorem maximal_correlation_bound_explicit :
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure (Configuration S)) [IsProbabilityMeasure μ],
    IsReflectionPositiveState μ →
    ∀ (x y : Site) (r s : ℕ), 4 * (1 + (max r s : ℝ)) ≤ dist x y →
    ∀ F H : Configuration S → ℝ,
      IsLocalL2 μ (Metric.closedBall x r) F →
      IsLocalL2 μ (Metric.closedBall y s) H →
      |covariance F H μ| ≤ 300 * Real.sqrt ((1 + (r : ℝ)) * (1 + (s : ℝ))) / dist x y *
        Real.sqrt (variance F μ * variance H μ) :=
  two_block_of_equal_radius (by norm_num) long_equal_radius

/-- One absolute bound for every pair of real square-integrable local observables
on separated cubes, uniform in the one-site space, the law and both radii. -/
theorem maximal_correlation_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Type) [MeasurableSpace S] (μ : Measure (Configuration S)) [IsProbabilityMeasure μ],
        IsReflectionPositiveState μ →
        ∀ (x y : Site) (r s : ℕ), 4 * (1 + (max r s : ℝ)) ≤ dist x y →
        ∀ F H : Configuration S → ℝ,
          IsLocalL2 μ (Metric.closedBall x r) F →
          IsLocalL2 μ (Metric.closedBall y s) H →
          |covariance F H μ| ≤ C * Real.sqrt ((1 + (r : ℝ)) * (1 + (s : ℝ))) / dist x y *
            Real.sqrt (variance F μ * variance H μ) := by
  exact ⟨300, by norm_num, maximal_correlation_bound_explicit⟩

end QFTInfra.LatticeMaximalCorrelation
