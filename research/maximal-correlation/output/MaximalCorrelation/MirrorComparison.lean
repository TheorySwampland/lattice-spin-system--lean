module

public import MaximalCorrelation.AxialBound
public import MaximalCorrelation.Centered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic comparison between one mirror and a cube average

When the centers lie on an axis at distance at least `6b`, the available
half-height, after reserving `b` for the input bound, is `5b` on the axis
and `2b` on either diagonal. The sum of reciprocal squares is `29/(100b²)`.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {r b d L N : ℕ} {M : ℝ} {F : Configuration S → ℝ}

theorem Normal.mirror_curve_le (n m : Normal) (hμ : IsReflectionPositiveState μ)
    (hm : 0 ≤ M) (hb : 2 * r ≤ b) (J t : ℕ) (ht : t ≤ J)
    (hgap : 2 * ((b : ℤ) + J) ≤ m.ht (n.mirror d 0))
    (hM : AtDistance μ r b M) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) :
    |n.curve μ d F (t • m.v)| ≤ (t : ℝ)^2 / (J : ℝ)^2 * M * variance F μ := by
  have hH := n.reflect_ball hμ d hF
  have h := m.covariance_centered_strong hμ hm hb J t ht
    (by rw [map_zero, sub_zero]; exact hgap) hM hF hH
  have he : variance (n.reflect d F) μ = variance F μ :=
    (n.mirror_preserving hμ d).variance_fun_comp hF.memLp.aemeasurable
  rw [he, Real.sqrt_mul_self (variance_nonneg _ _)] at h
  exact h

/-- A transverse displacement is measured at the same center by a
diagonal curvature and a normal curvature. -/
theorem axis_tangent_le (hμ : IsReflectionPositiveState μ) (hm : 0 ≤ M)
    (hb : 2*r ≤ b) (hd : 6*b ≤ d) (hM : AtDistance μ r b M)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (i j : Fin 3) (hij : i ≠ j)
    (t : ℕ) (ht : t ≤ 2*b) :
    (Normal.axis i).reflectedCov μ d (incr (t • (Normal.axis j).v) F) ≤
      (t : ℝ)^2 * (29/100 / (b : ℝ)^2 * M * variance F μ) := by
  let n := Normal.axis i
  let m := Normal.diag i j hij 1 (Or.inl rfl)
  have h₀ : n.mirror d 0 = (d : ℤ) • n.v := by
    rw [Normal.mirror, map_zero, sub_zero, zero_add]
  have h₁ : 2 * ((b : ℤ) + ↑(5*b)) ≤ n.ht (n.mirror d 0) := by
    rw [h₀, n.ht_zsmul_v]
    omega
  have h₂ : 2 * ((b : ℤ) + ↑(2*b)) ≤ m.ht (n.mirror d 0) := by
    have he : m.ht n.v = 1 := by simp [m, n, hij.symm]
    rw [h₀, map_zsmul, he, zsmul_eq_mul, mul_one, Int.cast_id]
    omega
  have ha := n.mirror_curve_le n hμ hm hb (5*b) t (by omega) h₁ hM hF
  have hc := n.mirror_curve_le m hμ hm hb (2*b) t ht h₂ hM hF
  have hv : n.ht (t • (Normal.axis j).v) = 0 := by simp [n, hij]
  have he := (hF.slab n hb).tangent_le_curves hμ d t (by omega) hv
  have hu : t • n.v + t • (Normal.axis j).v = t • m.v := by
    simp only [n, m, Normal.diag_v_axis, one_smul, smul_add]
  rw [hu] at he
  refine he.trans ((sub_le_sub (abs_le.mp ha).2 (abs_le.mp hc).1).trans_eq ?_)
  push_cast
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev]
  ring

/-- The variance of a cube controls an arbitrary reflected block, with
error quadratic in the ratio of the averaging scale to the separation. -/
theorem mirror_le_cube (hμ : IsReflectionPositiveState μ) (hm : 0 ≤ M)
    (hb : 2*r ≤ b) (hd : 6*b ≤ d) (hM : AtDistance μ r b M)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (i : Fin 3)
    (hN : 0 < N) (hl : L*(N-1) ≤ 2*b) :
    (Normal.axis i).reflectedCov μ d F ≤ variance (cube L N F) μ +
      ((N : ℝ)^2 - 1) / 6 * ((L : ℝ)^2 * (29/100 / (b : ℝ)^2 * M * variance F μ)) := by
  apply plane_to_cube hμ hN (by rw [mul_assoc]; omega) hF
  intro j hij t ht
  have hs : t*L ≤ 2*b := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : t ≤ N-1)).trans hl
  rw [axisStep, ← mul_smul]
  refine (axis_tangent_le hμ hm hb hd hM hF i j hij _ hs).trans_eq ?_
  rw [Nat.cast_mul, mul_pow, mul_assoc]

end QFTInfra.LatticeMaximalCorrelation
