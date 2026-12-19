module

public import MaximalCorrelation.Scale
public import MaximalCorrelation.PlaneAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# It suffices to control one axial mirror level

A bound on the positive mirror level `d` for observables centered at zero
controls the negative level by reflection, and all larger separations by
monotonicity. At a pair of centers, a midpoint mirror then suffices.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F : Configuration S → ℝ} {r d : ℕ} {M : ℝ}

/-- Only one family of self-pairings enters the distance induction. -/
def AxialBound (μ : Measure (Configuration S)) (r d : ℕ) (M : ℝ) : Prop :=
  ∀ (i : Fin 3) (F : Configuration S → ℝ), IsLocalL2 μ (Metric.closedBall 0 r) F →
    (Normal.axis i).reflectedCov μ d F ≤ M * variance F μ

theorem Normal.reflect_ball (n : Normal) (hμ : IsReflectionPositiveState μ)
    (k : ℤ) {x : Site} {s : ℝ} (hF : IsLocalL2 μ (Metric.closedBall x s) F) :
    IsLocalL2 μ (Metric.closedBall (n.mirror k x) s) (n.reflect k F) :=
  (hF.pullback (n.mirror_preserving hμ k)).mono
    ((n.mirror_isometry k).mapsTo_closedBall x s).image_subset

variable [IsFiniteMeasure μ]

theorem AxialBound.of_one (hμ : IsReflectionPositiveState μ) (hm : 1 ≤ M) :
    AxialBound μ r d M := by
  intro i F hF
  exact ((Normal.axis i).reflectedCov_le hμ d hF.memLp).trans
    (le_mul_of_one_le_left (variance_nonneg _ _) hm)

theorem AxialBound.positive (h : AxialBound μ r d M) (hμ : IsReflectionPositiveState μ)
    (hr : 2*r ≤ d) (i : Fin 3) {k : ℤ} (hk : (d : ℤ) ≤ k)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) :
    (Normal.axis i).reflectedCov μ k F ∈ Set.Icc 0 (M * variance F μ) := by
  have hs := hF.slab (Normal.axis i) hr
  exact ⟨hs.lower_nonneg hμ hk, ((Normal.axis i).reflectedCov_antitone hμ hs le_rfl hk).trans
    (h i F hF)⟩

theorem AxialBound.both (h : AxialBound μ r d M) (hμ : IsReflectionPositiveState μ)
    (hr : 2*r ≤ d) (i : Fin 3) {k : ℤ} (hk : (d : ℤ) ≤ |k|)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) :
    (Normal.axis i).reflectedCov μ k F ∈ Set.Icc 0 (M * variance F μ) := by
  rcases le_total 0 k with he | he
  · rw [abs_of_nonneg he] at hk
    exact h.positive hμ hr i hk hF
  rw [abs_of_nonpos he] at hk
  have hf := (Normal.axis i).reflect_ball hμ 0 hF
  rw [Normal.mirror_zero, map_zero, zero_smul, sub_zero] at hf
  have hh := h.positive hμ hr i hk hf
  have hv : variance ((Normal.axis i).reflect 0 F) μ = variance F μ :=
    ((Normal.axis i).mirror_preserving hμ 0).variance_fun_comp hF.memLp.aemeasurable
  rwa [Normal.reflectedCov_reflect_zero _ hμ _ hF.memLp, neg_neg, hv] at hh

theorem AxialBound.translated (h : AxialBound μ r d M) (hμ : IsReflectionPositiveState μ)
    (hr : 2*r ≤ d) (i : Fin 3) (k : ℤ) {x : Site}
    (hk : (d : ℤ) ≤ |k - (Normal.axis i).ht x|)
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) :
    (Normal.axis i).reflectedCov μ k F ∈ Set.Icc 0 (M * variance F μ) := by
  have hf := hF.shift_ball hμ (-x)
  rw [neg_add_cancel] at hf
  have hh := h.both hμ hr i hk hf
  rwa [Normal.reflectedCov_shift _ hμ _ _ hF.memLp, map_neg, sub_neg_eq_add,
    sub_add_cancel, var_shift hμ _ hF.memLp] at hh

theorem AxialBound.atDistance (h : AxialBound μ r d M) (hμ : IsReflectionPositiveState μ)
    (hr : 2*r ≤ d) (hm : 0 ≤ M) : AtDistance μ r d M := by
  intro x y hd F H hF hH
  obtain ⟨i, hi⟩ := exists_dist_eq_coord x y
  let n := Normal.axis i
  let k := x i + y i
  have hd' : (d : ℤ) ≤ |x i - y i| := by
    rw [hi] at hd
    exact_mod_cast hd
  have hx : (d : ℤ) ≤ |k - n.ht x| := by
    rw [show k - n.ht x = y i - x i by unfold k n; rw [Normal.axis_ht]; ring, abs_sub_comm]
    exact hd'
  have hy : (d : ℤ) ≤ |k - n.ht y| := by
    rw [show k - n.ht y = x i - y i by unfold k n; rw [Normal.axis_ht]; ring]
    exact hd'
  have hA : n.reflectedCov μ k F ∈ Set.Icc 0 (M * variance F μ) := h.translated hμ hr i k hx hF
  have hB : n.reflectedCov μ k H ∈ Set.Icc 0 (M * variance H μ) := h.translated hμ hr i k hy hH
  have hsq : covariance F H μ ^ 2 ≤ n.reflectedCov μ k F * n.reflectedCov μ k H := by
    have hr' : (2 : ℤ) * r ≤ d := by exact_mod_cast hr
    have ht : n.ht x + n.ht y = 2*k := by unfold n k; rw [Normal.axis_ht, Normal.axis_ht]; ring
    rcases le_total k (n.ht x) with h₁|h₁
    · rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at hx
      exact n.covariance_sq_le_of_separated hμ k
        (by exact_mod_cast (show k + 2 * (r : ℤ) ≤ n.ht x by omega))
        (by exact_mod_cast (show n.ht y + 2 * (r : ℤ) ≤ k by omega)) hF hH
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at hx
      rw [covariance_comm, mul_comm]
      exact n.covariance_sq_le_of_separated hμ k
        (by exact_mod_cast (show k + 2 * (r : ℤ) ≤ n.ht y by omega))
        (by exact_mod_cast (show n.ht x + 2 * (r : ℤ) ≤ k by omega)) hH hF
  refine (Real.abs_le_sqrt (hsq.trans (mul_le_mul hA.2 hB.2 hB.1
    (mul_nonneg hm (variance_nonneg _ _))))).trans_eq ?_
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg M), Real.sqrt_mul_self hm]

end QFTInfra.LatticeMaximalCorrelation
