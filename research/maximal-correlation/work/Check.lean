import MaximalCorrelation.Bound
import Lean.Util.CollectAxioms

/-!
Standalone check. The proof library never imports this file. The example
below restates the full problem and checks the actual proof against it.
-/

open Lean MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation

example :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Type) [MeasurableSpace S] (μ : Measure (Configuration S)) [IsProbabilityMeasure μ],
        IsReflectionPositiveState μ →
        ∀ (x y : Site) (r s : ℕ), 4 * (1 + (max r s : ℝ)) ≤ dist x y →
        ∀ F H : Configuration S → ℝ,
          IsLocalL2 μ (Metric.closedBall x r) F →
          IsLocalL2 μ (Metric.closedBall y s) H →
          |covariance F H μ| ≤ C * Real.sqrt ((1 + (r : ℝ)) * (1 + (s : ℝ))) / dist x y *
            Real.sqrt (variance F μ * variance H μ) :=
  maximal_correlation_bound

#print axioms QFTInfra.LatticeMaximalCorrelation.maximal_correlation_bound_explicit
#print axioms QFTInfra.LatticeMaximalCorrelation.maximal_correlation_bound

run_cmd do
  let env ← getEnv
  let target := ``QFTInfra.LatticeMaximalCorrelation.maximal_correlation_bound
  let some idx := env.getModuleIdxFor? target | throwError "missing theorem"
  unless env.header.moduleNames[idx]! == `MaximalCorrelation.Bound do
    throwError "unexpected source of the theorem"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let ax ← collectAxioms target
  unless ax.size == allowed.size && ax.all allowed.contains do
    throwError "unexpected axiom set {ax}"
  let mut count : Nat := 0
  let mut ndecl : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`QFTInfra).isPrefixOf m && m != `QFTInfra.LatticeMaximalCorrelation.Definition then
      throwError "unexpected statement dependency {m}"
    if (`MaximalCorrelation).isPrefixOf m || m == `QFTInfra.LatticeMaximalCorrelation.Definition then
      count := count + 1
      for imp in data.imports do
        unless (`Init).isPrefixOf imp.module || (`Mathlib).isPrefixOf imp.module ||
            (`MaximalCorrelation).isPrefixOf imp.module ||
            imp.module == `QFTInfra.LatticeMaximalCorrelation.Definition do
          throwError "unexpected direct import {imp.module} in {m}"
      for decl in data.constNames do
        let deps ← collectAxioms decl
        unless deps.all allowed.contains do
          throwError "nonstandard axiom in {decl} in {m} with dependencies {deps}"
        ndecl := ndecl + 1
  logInfo m!"Checked {ndecl} declarations in {count} local modules."
