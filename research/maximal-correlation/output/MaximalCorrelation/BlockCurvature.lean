module

public import MaximalCorrelation.Curvature
public import MaximalCorrelation.Scale
import Mathlib.Tactic.Positivity

/-!
# Curvature of the two-block covariance along a lattice normal

A level is chosen so that reflecting the lower block places its center exactly
`b` height units above that level. After `j` units of delay the reflected
pairing recovers the original covariance. Every further delay is an outward
translation of the upper block.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation.Normal

open MeasureTheory ProbabilityTheory

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G : Configuration S → ℝ}

theorem pair_shift_left (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (j t : ℕ) :
    n.pair μ k (shift (t • n.v) F) G j = n.pair μ k F G (j + t) := by
  induction t generalizing j with
  | zero => rw [zero_smul, shift_zero, Nat.add_zero]
  | succ t ih =>
    rw [succ_nsmul, add_comm (t • n.v), ← shift_shift]
    change n.pair μ k (shift (t • n.v) F ∘ translate n.v) G j = _
    rw [n.pair_translate_left hμ k (mem_shift hμ _ hF) hG, ih,
      show j + 1 + t = j + t.succ by omega]

variable [IsFiniteMeasure μ]

/-- A common reflected representation for every nonnegative outward translation,
together with a bound for the product of the two initial reflected norms. -/
theorem exists_block_pair (hμ : IsReflectionPositiveState μ)
    {x y : Site} {r b : ℕ} {M : ℝ} (hm : 0 ≤ M) (hb : 2 * r ≤ b) (j : ℕ)
    (hxy : 2 * ((b : ℤ) + j) ≤ n.ht y - n.ht x) (hM : AtDistance μ r b M)
    {F H : Configuration S → ℝ}
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    ∃ (k : ℤ) (z : Site) (G : Configuration S → ℝ),
      Metric.closedBall y (r : ℝ) ⊆ {u | k ≤ n.ht u} ∧
      Metric.closedBall z (r : ℝ) ⊆ {u | k ≤ n.ht u} ∧
      IsLocalL2 μ (Metric.closedBall z r) G ∧
      (∀ t : ℕ, n.pair μ k H G (j + t) = covariance F (shift (t • n.v) H) μ) ∧
      Real.sqrt (n.pair μ k H H 0 * n.pair μ k G G 0) ≤
        M * Real.sqrt (variance F μ * variance H μ) := by
  let k : ℤ := n.ht x + b + 2 * j
  let z := n.mirror (k - j) x
  let G := fun ω : Configuration S => F (ω ∘ n.mirror (k - j))
  have hG : IsLocalL2 μ (Metric.closedBall z r) G :=
    (hF.pullback (n.mirror_preserving hμ (k - j))).mono
      ((n.mirror_isometry _).mapsTo_closedBall x r).image_subset
  have hy : k + b ≤ n.ht y := by unfold k; omega
  have hz : k + b ≤ n.ht z := by unfold z; rw [n.ht_mirror]; unfold k; omega
  have hs (w : Site) (hw : k + b ≤ n.ht w) : Metric.closedBall w (r : ℝ) ⊆ {u | k ≤ n.ht u} :=
    n.closedBall_subset_upper (by exact_mod_cast (show k + 2 * (r : ℤ) ≤ n.ht w by omega))
  refine ⟨k, z, G, hs y hy, hs z hz, hG, ?_, ?_⟩
  · intro t
    rw [← n.pair_shift_left hμ k hH.memLp hG.memLp j t]
    exact n.pair_reflected μ k j F (shift (t • n.v) H)
  have hbound (w : Site) (hw : k + b ≤ n.ht w) (X : Configuration S → ℝ)
      (hX : IsLocalL2 μ (Metric.closedBall w r) X) :
      n.pair μ k X X 0 ≤ M * variance X μ := by
    have hd : (b : ℝ) ≤ dist w (n.mirror k w) := by
      rw [n.dist_mirror, abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      exact_mod_cast (show (b : ℤ) ≤ n.ht w - k by omega)
    have hX' := (hX.pullback (n.mirror_preserving hμ k)).mono
      ((n.mirror_isometry k).mapsTo_closedBall w r).image_subset
    have hi := hM _ _ hd _ _ hX hX'
    rw [(n.mirror_preserving hμ k).variance_fun_comp hX.measurable.aemeasurable,
      Real.sqrt_mul_self (variance_nonneg X μ)] at hi
    rw [pair, Nat.cast_zero, sub_zero]
    exact (le_abs_self _).trans hi
  have hself := mul_le_mul (hbound y hy H hH) (hbound z hz G hG)
    (n.pair_nonneg hμ (site_closedBall_finite z r) (hs z hz) hG 0)
    (mul_nonneg hm (variance_nonneg H μ))
  have hvar : variance G μ = variance F μ :=
    (n.mirror_preserving hμ (k - j)).variance_fun_comp hF.measurable.aemeasurable
  rw [hvar, mul_mul_mul_comm, mul_comm (variance H μ)] at hself
  refine (Real.sqrt_le_sqrt hself).trans_eq ?_
  rw [Real.sqrt_mul (mul_self_nonneg M), Real.sqrt_mul_self hm]

/-- The improved first difference estimate for two blocks. -/
theorem covariance_diff_span_le (hμ : IsReflectionPositiveState μ)
    {x y : Site} {r b : ℕ} {M : ℝ} (hm : 0 ≤ M) (hb : 2 * r ≤ b) (j t : ℕ)
    (hxy : 2 * ((b : ℤ) + j) ≤ n.ht y - n.ht x) (hM : AtDistance μ r b M)
    {F H : Configuration S → ℝ}
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance F (shift (t • n.v) H) μ - covariance F H μ| ≤
      (t : ℝ) / (2 * (j : ℝ) + 1) * M * Real.sqrt (variance F μ * variance H μ) := by
  obtain ⟨k, z, G, hy, hz, hG, he, hbound⟩ := n.exists_block_pair hμ hm hb j hxy hM hF hH
  have h := n.pair_diff_span_le hμ (site_closedBall_finite y r) hy
    (site_closedBall_finite z r) hz hH hG j t
  have h0 := he 0
  rw [Nat.add_zero, zero_smul, shift_zero] at h0
  rw [he t, h0, abs_sub_comm] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hbound (by positivity))

/-- The cost of a second difference is quadratic in the step length and
inversely quadratic in the number of available reflection levels. -/
theorem covariance_second_diff_le (hμ : IsReflectionPositiveState μ)
    {x y : Site} {r b : ℕ} {M : ℝ} (hm : 0 ≤ M) (hb : 2 * r ≤ b) (j t : ℕ)
    (hxy : 2 * ((b : ℤ) + j) ≤ n.ht y - n.ht x) (hM : AtDistance μ r b M)
    {F H : Configuration S → ℝ}
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance F H μ - 2 * covariance F (shift (t • n.v) H) μ +
        covariance F (shift ((2 * t) • n.v) H) μ| ≤
      (t : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2 * M * Real.sqrt (variance F μ * variance H μ) := by
  obtain ⟨k, z, G, hy, hz, hG, he, hbound⟩ := n.exists_block_pair hμ hm hb j hxy hM hF hH
  have h := n.pair_second_diff_span_le hμ (site_closedBall_finite y r) hy
    (site_closedBall_finite z r) hz hH hG j t
  have h0 := he 0
  rw [Nat.add_zero, zero_smul, shift_zero] at h0
  rw [he t, he (2 * t), h0] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hbound (by positivity))

/-- Symmetric displacement around the original pair. The height condition
reserves room for the translation toward the first block. -/
theorem covariance_centered_le (hμ : IsReflectionPositiveState μ)
    {x y : Site} {r b : ℕ} {M : ℝ} (hm : 0 ≤ M) (hb : 2 * r ≤ b) (j t : ℕ)
    (hxy : 2 * ((b : ℤ) + j + t) ≤ n.ht y - n.ht x) (hM : AtDistance μ r b M)
    {F H : Configuration S → ℝ}
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance F (shift (-(t • n.v)) H) μ - 2 * covariance F H μ +
        covariance F (shift (t • n.v) H) μ| ≤
      (t : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2 * M * Real.sqrt (variance F μ * variance H μ) := by
  have ht : 2 * ((b : ℤ) + j) ≤ n.ht (-(t • n.v) + y) - n.ht x := by
    rw [map_add, map_neg, n.ht_nsmul_v]
    omega
  have h := n.covariance_second_diff_le hμ hm hb j t ht hM hF (hH.shift_ball hμ _)
  rw [shift_shift, add_neg_cancel, shift_zero, shift_shift, mul_smul, two_nsmul,
    add_assoc, add_neg_cancel, add_zero, var_shift hμ _ hH.memLp] at h
  exact h

end QFTInfra.LatticeMaximalCorrelation.Normal
