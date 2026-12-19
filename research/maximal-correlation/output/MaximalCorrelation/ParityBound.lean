module

public import MaximalCorrelation.AxialBound
public import MaximalCorrelation.LongBox
public import MaximalCorrelation.EvenAverage
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting the input to the axial bound by mirror parity

The reflected pairing may mix the two components. The ordinary variances
add orthogonally, so the two constants add with no additional factor.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G : Configuration S → ℝ} {r d : ℕ} {n : Normal}

omit [MeasurableSpace S] in
theorem Normal.reflect_avg_tangent (n : Normal) {a : Site} (ha : n.ht a = 0)
    (N : ℕ) (F : Configuration S → ℝ) :
    n.reflect 0 (avg a N F) = avg a N (n.reflect 0 F) := by
  have he : n.reflect 0 (avg a N F) =
      (N : ℝ)⁻¹ • (∑ j ∈ range N, n.reflect 0 (shift (j • a) F)) := by
    funext ω
    simp [Normal.reflect, avg, line]
  simp only [he, n.reflect_shift, map_nsmul, ha, smul_zero, sub_zero]
  rfl

variable [IsFiniteMeasure μ]

theorem Normal.square_cross (n : Normal) (hμ : IsReflectionPositiveState μ)
    (hd : 2*r ≤ d) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (hG : IsLocalL2 μ (Metric.closedBall 0 r) G) :
    covariance F (n.reflect d G) μ ^ 2 ≤ n.reflectedCov μ d F * n.reflectedCov μ d G := by
  have h := n.covariance_sq_le_of_separated hμ (d : ℤ)
    (x := n.mirror d 0) (y := 0) (r := r) (s := r)
    (by rw [n.ht_mirror, map_zero, sub_zero]
        exact_mod_cast (show (d : ℤ) + 2*r ≤ 2*d by omega))
    (by rw [map_zero, Int.cast_zero, zero_add]; exact_mod_cast hd)
    (n.reflect_ball hμ d hG) hF
  change covariance (n.reflect d G) F μ ^ 2 ≤
    covariance (n.reflect d G) (n.reflect d (n.reflect d G)) μ * n.reflectedCov μ d F at h
  rw [n.reflect_reflect, sub_self, zero_smul, shift_zero, covariance_comm,
    covariance_comm (n.reflect d G) G, mul_comm] at h
  exact h

private theorem cross_budget {a b e o x y z : ℝ}
    (he : 0 ≤ e) (ho : 0 ≤ o) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx' : x ≤ a*e) (hy' : y ≤ b*o) (hz : z^2 ≤ x*y) :
    x + y + 2*z ≤ (a+b)*(e+o) := by
  have hu := hz.trans (mul_le_mul hx' hy' hy (hx.trans hx'))
  have ht : 2*z ≤ a*o + b*e := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg ha ho) (mul_nonneg hb he))
    linarith only [hu, sq_nonneg (a*o - b*e)]
  linarith only [ht, hx', hy']

/-- The even and odd reflection estimates combine for a general observable. -/
theorem Normal.parity_bound (n : Normal) (hμ : IsReflectionPositiveState μ)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 2*r ≤ d)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (hplus : ∀ H : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) H →
      n.reflect 0 H = H → n.reflectedCov μ d H ≤ A * variance H μ)
    (hminus : ∀ H : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) H →
      n.reflect 0 H = -H → n.reflectedCov μ d H ≤ B * variance H μ) :
    n.reflectedCov μ d F ≤ (A+B) * variance F μ := by
  let E := F + n.reflect 0 F
  let O := F - n.reflect 0 F
  have hR := n.reflect_ball hμ 0 hF
  rw [n.mirror_zero, map_zero, zero_smul, sub_zero] at hR
  have hE : IsLocalL2 μ (Metric.closedBall 0 r) E := hF.add hR
  have hO : IsLocalL2 μ (Metric.closedBall 0 r) O := hF.sub hR
  have h₁ := hplus E hE (by
    change n.reflect 0 F + n.reflect 0 (n.reflect 0 F) = F + n.reflect 0 F
    rw [n.reflect_reflect, sub_self, zero_smul, shift_zero, add_comm])
  have h₂ := hminus O hO (by
    change n.reflect 0 F - n.reflect 0 (n.reflect 0 F) = -(F - n.reflect 0 F)
    rw [n.reflect_reflect, sub_self, zero_smul, shift_zero, neg_sub])
  have hx := (hE.slab n hd).lower_nonneg hμ (d := (d : ℤ)) le_rfl
  have hy := (hO.slab n hd).lower_nonneg hμ (d := (d : ℤ)) le_rfl
  have hu := cross_budget (variance_nonneg E μ) (variance_nonneg O μ)
    hx hy ha hb h₁ h₂ (n.square_cross hμ hd hE hO)
  have hve : variance (n.reflect 0 F) μ = variance F μ :=
    (n.mirror_preserving hμ 0).variance_fun_comp hF.memLp.aemeasurable
  have hv : variance E μ + variance O μ = 4 * variance F μ := by
    unfold E O
    rw [variance_add hF.memLp hR.memLp, variance_sub hF.memLp hR.memLp, hve]
    ring
  have hc : n.reflectedCov μ d (E + O) =
      n.reflectedCov μ d E + n.reflectedCov μ d O + 2*covariance E (n.reflect d O) μ := by
    have h := n.pair_smul_add_self hμ d hE.memLp hO.memLp 1 0
    simp only [one_smul, Normal.pair, Nat.cast_zero, sub_zero, mul_one] at h
    unfold Normal.reflectedCov Normal.reflect
    linarith only [h]
  rw [← hc, hv, show E + O = (2 : ℝ) • F by unfold E O; rw [two_smul]; abel] at hu
  change covariance ((2 : ℝ) • F) ((2 : ℝ) • n.reflect d F) μ ≤ _ at hu
  rw [covariance_smul_left, covariance_smul_right] at hu
  unfold Normal.reflectedCov
  linarith only [hu]

end QFTInfra.LatticeMaximalCorrelation
