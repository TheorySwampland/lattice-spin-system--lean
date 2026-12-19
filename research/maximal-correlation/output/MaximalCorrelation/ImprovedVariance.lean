module

public import MaximalCorrelation.Transverse
public import MaximalCorrelation.Incremental

/-!
# A smaller constant for the cube average

The two-dimensional estimate is combined with a linear bound on successive
axial energy increments. The sizes of the transverse faces are retained at
each stage of the doubling argument.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ]

/-- The cube estimate used in the sharpened reflection argument. -/
theorem improved_cube_variance (hμ : IsReflectionPositiveState μ) {r L N : ℕ}
    (hL : L = 4 * (r+1)) (hN : 0 < N)
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) :
    variance (cube L N F) μ ≤ 224 / (N : ℝ) * variance F μ := by
  refine (cube_variance_incremental hμ hF.memLp
    (cube_tendsto hμ (site_closedBall_finite _ _) hF (by omega))
    (sharp_transverse hμ hL hF) ?_ hN).trans_eq (by norm_num)
  intro i j k hij hik _ M P m _ _
  let p := 2 * (r + 1)
  have hp : 2*r ≤ p := by unfold p; omega
  have h := hF.slab (Normal.axis i) hp
  have hk : (Normal.axis i).ht (L • (Normal.axis k).v) = 0 := by simp [hik]
  have hj : (Normal.axis i).ht (L • (Normal.axis j).v) = 0 := by simp [hij]
  have hl : L = 2*p := by unfold p; omega
  have he := ((h.tangent hμ hk P).tangent hμ hj M).axial_step hμ m
  rwa [← hl] at he

end QFTInfra.LatticeMaximalCorrelation
