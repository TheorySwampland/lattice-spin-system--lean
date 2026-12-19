module

public import MaximalCorrelation.Tangent
public import MaximalCorrelation.MirrorAverage
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangential energy from a diagonal and an axial second difference

A central difference along a diagonal includes a displacement parallel
to the main mirror. Subtracting it from the purely axial difference gives
the average reflected energy of the tangential displacement at the two
neighboring levels. Convexity bounds the energy at the middle level.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F : Configuration S → ℝ} {n : Normal} {p : ℕ}

omit [MeasurableSpace S] in
theorem Normal.shift_reflect (n : Normal) (t d : ℤ) (F : Configuration S → ℝ) :
    shift (t • n.v) (n.reflect d F) = n.reflect (d+t) F := by
  funext ω
  apply congrArg F
  funext x
  apply congrArg ω
  rw [n.mirror_eq d, n.mirror_eq (d+t), add_smul]
  abel

variable [IsFiniteMeasure μ]

/-- A reflected energy is convex up to the first level that touches its support. -/
theorem Slab.reflected_midpoint (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    (d : ℤ) (t : ℕ) (hd : (p : ℤ) + t ≤ d) :
    2 * n.reflectedCov μ d F ≤ n.reflectedCov μ (d-t) F + n.reflectedCov μ (d+t) F := by
  obtain ⟨A, hA, hh, hF⟩ := hs
  let G := incr (t • n.v) F
  have hG : IsLocalL2 μ (((t • n.v + ·) '' A) ∪ A) G :=
    ((hF.shift_image hμ _).mono Set.subset_union_left).sub (hF.mono Set.subset_union_right)
  have hs' : Slab μ n (p+2*t) G := by
    refine ⟨_, (hA.image _).union hA, ?_, hG⟩
    rintro x (⟨y, hy, rfl⟩ | hx)
    · rw [map_add, n.ht_nsmul_v, abs_le]
      have := abs_le.mp (hh y hy)
      omega
    · have := hh _ hx
      omega
  have h := hs'.lower_nonneg hμ (d := d+t) (by omega)
  unfold G at h
  rw [n.reflectedCov_incr hμ _ _ hF.memLp, show d + t - 2*(t : ℤ) = d-t by ring,
    add_sub_cancel_right] at h
  exact sub_nonneg.mp h

theorem Normal.tangent_energy (n : Normal) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : n.ht a = 0) (hF : MemLp F 2 μ) (d : ℤ) :
    n.reflectedCov μ d (incr a F) =
      2 * n.reflectedCov μ d F - 2 * covariance F (shift a (n.reflect d F)) μ := by
  have he := covariance_reflection_comm (n.mirror_preserving hμ d) (n.mirror_involutive d)
    (mem_shift hμ a hF) hF
  change covariance (shift a F) (n.reflect d F) μ =
    covariance F (n.reflect d (shift a F)) μ at he
  rw [incr, n.reflectedCov_sub hμ _ (mem_shift hμ a hF) hF,
    n.reflectedCov_shift hμ _ _ hF, he, n.reflect_shift, ha, sub_zero, ← two_mul]

theorem Normal.tangent_energy_neg (n : Normal) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : n.ht a = 0) (hF : MemLp F 2 μ) (d : ℤ) :
    n.reflectedCov μ d (incr a F) =
      2 * n.reflectedCov μ d F - 2 * covariance F (shift (-a) (n.reflect d F)) μ := by
  have he := cov_shift hμ a hF (mem_shift hμ (-a) (n.mem_reflect hμ d hF))
  rw [shift_shift, add_neg_cancel, shift_zero] at he
  rw [incr, n.reflectedCov_sub hμ _ (mem_shift hμ a hF) hF,
    n.reflectedCov_shift hμ _ _ hF, ha, sub_zero, he, ← two_mul]

/-- The covariance curvature centered at the reflected partner. -/
def Normal.curve (n : Normal) (μ : Measure (Configuration S)) (d : ℤ)
    (F : Configuration S → ℝ) (u : Site) : ℝ :=
  covariance F (shift (-u) (n.reflect d F)) μ -
    2 * covariance F (n.reflect d F) μ + covariance F (shift u (n.reflect d F)) μ

theorem Slab.tangent_le_curves (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    (d : ℤ) (t : ℕ) (hd : (p : ℤ) + t ≤ d) {a : Site} (ha : n.ht a = 0) :
    n.reflectedCov μ d (incr a F) ≤
      n.curve μ d F (t • n.v) - n.curve μ d F (t • n.v + a) := by
  have h := (hs.incr_tangent hμ ha).reflected_midpoint hμ d t hd
  rw [n.tangent_energy_neg hμ ha hs.mem (d-t), n.tangent_energy hμ ha hs.mem (d+t)] at h
  have hm : shift (-(t • n.v)) (n.reflect d F) = n.reflect (d-t) F := by
    rw [← natCast_zsmul, ← neg_smul, n.shift_reflect, sub_eq_add_neg]
  have hp : shift (t • n.v) (n.reflect d F) = n.reflect (d+t) F := by
    rw [← natCast_zsmul, n.shift_reflect]
  unfold Normal.curve
  rw [neg_add_rev, ← shift_shift (-a), add_comm (t • n.v) a, ← shift_shift a, hm, hp]
  change 2 * n.reflectedCov μ d (incr a F) ≤
    2 * covariance F (n.reflect (d-t) F) μ - _ +
    (2 * covariance F (n.reflect (d+t) F) μ - _) at h
  linarith only [h]

end QFTInfra.LatticeMaximalCorrelation
