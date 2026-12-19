module

public import MaximalCorrelation.Transfer
public import MaximalCorrelation.Shift
public import MaximalCorrelation.Basis
import Mathlib.Tactic.Linarith

/-!
# Translation error for a pair of cubes

A step pointing toward the first block can be read backwards by swapping the
two observables and using stationarity. The distance hypothesis leaves room
for either endpoint of every step in a short path.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {x y w : Site} {r b : ℕ} {M : ℝ} {F H : Configuration S → ℝ}

/-- Control an edge in either orientation relative to the original centers.
The height discrepancy contributed by each offset is at most `10 * dist w 0`. -/
theorem Normal.covariance_edge_le (n : Normal) (hμ : IsReflectionPositiveState μ)
    (hm : 0 ≤ M) (hb : 2 * r ≤ b)
    (hgap : 4 * (b : ℝ) + 10 * dist w 0 ≤ |(n.ht (y - x) : ℝ)|)
    (hM : ∀ x y : Site, (b : ℝ) ≤ dist x y → ∀ F H : Configuration S → ℝ,
      IsLocalL2 μ (Metric.closedBall x r) F → IsLocalL2 μ (Metric.closedBall y r) H →
      |covariance F H μ| ≤ M * Real.sqrt (variance F μ * variance H μ))
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H)
    {u v : Site} (hu : dist u 0 ≤ 5 * dist w 0) (hv : dist v 0 ≤ 5 * dist w 0)
    (he : v = u + n.v) :
    |covariance F (shift v H) μ - covariance F (shift u H) μ| ≤
      M / ((b : ℝ) + 1) * Real.sqrt (variance F μ * variance H μ) := by
  have heq : shift v H = shift n.v (shift u H) := by rw [shift_shift, he, add_comm]
  rw [map_sub, Int.cast_sub] at hgap
  rcases le_total (n.ht x : ℝ) (n.ht y) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hgap
    have hxy : 4 * (b : ℤ) ≤ n.ht (u + y) - n.ht x := by
      rw [map_add]
      have ht := (abs_le.mp (n.bound u)).1
      exact_mod_cast (show 4 * (b : ℝ) ≤ (n.ht u : ℝ) + n.ht y - n.ht x by linarith)
    have hs := n.covariance_step_le hμ hm hb hxy hM hF (hH.shift_ball hμ u)
    rw [var_shift hμ u hH.memLp] at hs
    rw [heq]
    exact hs
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap
    have hxy : 4 * (b : ℤ) ≤ n.ht x - n.ht (v + y) := by
      rw [map_add]
      have ht := (abs_le.mp (n.bound v)).2
      exact_mod_cast (show 4 * (b : ℝ) ≤ (n.ht x : ℝ) - (n.ht v + (n.ht y : ℝ)) by linarith)
    have hs := n.covariance_step_le hμ hm hb hxy hM (hH.shift_ball hμ v) hF
    have hc : covariance (shift v H) (F ∘ translate n.v) μ = covariance (shift u H) F μ := by
      rw [heq]
      exact cov_shift hμ n.v (mem_shift hμ u hH.memLp) hF.memLp
    rw [hc, covariance_comm (shift u H) F, covariance_comm (shift v H) F,
      abs_sub_comm, var_shift hμ v hH.memLp, mul_comm (variance H μ)] at hs
    exact hs

private theorem path_telescope (f : ℕ → ℝ) {m : ℕ} {K : ℝ}
    (h : ∀ a < m, |f (a + 1) - f a| ≤ K) :
    |f m - f 0| ≤ (m : ℝ) * K := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine (abs_sub_le (f (m + 1)) (f m) (f 0)).trans ?_
    rw [Nat.cast_succ]
    have hi := ih fun a ha => h a (Nat.lt_succ_of_lt ha)
    linarith only [hi, h m (Nat.lt_succ_self m)]

/-- Sum the one-step transfer estimates over a path built from axial and
face-diagonal normals with large projection on the original separation. -/
theorem covariance_path_le (hμ : IsReflectionPositiveState μ)
    (hm : 0 ≤ M) (hb : 2 * r ≤ b) (hxy : 4 * (b : ℝ) + 10 * dist w 0 ≤ dist x y)
    (hM : ∀ x y : Site, (b : ℝ) ≤ dist x y → ∀ F H : Configuration S → ℝ,
      IsLocalL2 μ (Metric.closedBall x r) F → IsLocalL2 μ (Metric.closedBall y r) H →
      |covariance F H μ| ≤ M * Real.sqrt (variance F μ * variance H μ))
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H)
    {p : ℕ → Site} {m : ℕ} (hp : p 0 = 0) (hq : p m = w) (hl : (m : ℝ) ≤ 5 * dist w 0)
    (he : ∀ a < m, ∃ n : Normal, dist (y - x) 0 ≤ |(n.ht (y - x) : ℝ)| ∧
      (p (a + 1) = p a + n.v ∨ p (a + 1) = p a - n.v))
    (hd : ∀ a ≤ m, dist (p a) 0 ≤ 5 * dist w 0) :
    |covariance F (shift w H) μ - covariance F H μ| ≤
      5 * dist w 0 * (M / ((b : ℝ) + 1)) * Real.sqrt (variance F μ * variance H μ) := by
  let f := fun a => covariance F (shift (p a) H) μ
  have hs (a : ℕ) (ha : a < m) :
      |f (a + 1) - f a| ≤ M / ((b : ℝ) + 1) * Real.sqrt (variance F μ * variance H μ) := by
    obtain ⟨n, hn, hor⟩ := he a ha
    rw [dist_zero_right, ← dist_eq_norm, dist_comm y x] at hn
    rcases hor with hu | hu
    · exact n.covariance_edge_le hμ hm hb (hxy.trans hn) hM hF hH
        (hd a ha.le) (hd (a+1) ha) hu
    · rw [abs_sub_comm]
      exact n.covariance_edge_le hμ hm hb (hxy.trans hn) hM hF hH
        (hd (a+1) ha) (hd a ha.le) (by rw [hu, sub_add_cancel])
  have ht := path_telescope f hs
  dsimp only [f] at ht
  rw [hp, hq, shift_zero] at ht
  rw [mul_assoc (5 * dist w 0)]
  exact ht.trans (mul_le_mul_of_nonneg_right hl (by positivity))

/-- Uniform displacement estimate between arbitrary separated cubes of equal
radius. The factor five is the length bound for the chosen lattice basis. -/
theorem covariance_displacement_le (hμ : IsReflectionPositiveState μ)
    (hm : 0 ≤ M) (hb : 2 * r ≤ b) (hxy : 4 * (b : ℝ) + 10 * dist w 0 ≤ dist x y)
    (hM : ∀ x y : Site, (b : ℝ) ≤ dist x y → ∀ F H : Configuration S → ℝ,
      IsLocalL2 μ (Metric.closedBall x r) F → IsLocalL2 μ (Metric.closedBall y r) H →
      |covariance F H μ| ≤ M * Real.sqrt (variance F μ * variance H μ))
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance F (shift w H) μ - covariance F H μ| ≤
      5 * dist w 0 * (M / ((b : ℝ) + 1)) * Real.sqrt (variance F μ * variance H μ) := by
  obtain ⟨p, m, hp, hq, hl, he, hd⟩ := exists_good_path (y - x) w
  exact covariance_path_le hμ hm hb hxy hM hF hH hp hq hl he hd

end QFTInfra.LatticeMaximalCorrelation
