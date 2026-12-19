module

public import MaximalCorrelation.BlockCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered curvature at the full separation scale

Write `A t = f (J - t) - 2 * f J + f (J + t)`. If the second differences of
`f` are convex, then the second differences of `A` are increasing. The gain
`A (t + 1) - A t` divided by `2 t + 1` is therefore increasing as well. Summing
these gains shows that `A t / t²` is increasing for `1 ≤ t ≤ J`.

For a diagonal reflection pairing, `A J ≤ f 0`. Polarization then gives a
bound with denominator `J²` for every pair, even when the inward displacement
uses all available levels.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation.Normal

open MeasureTheory ProbabilityTheory

private def symmetricGap (f : ℕ → ℝ) (J t : ℕ) : ℝ :=
  f (J - t) - 2 * f J + f (J + t)

private theorem symmetricGap_zero (f : ℕ → ℝ) (J : ℕ) : symmetricGap f J 0 = 0 := by
  simp only [symmetricGap, Nat.sub_zero, Nat.add_zero]
  ring

private theorem symmetricGap_one (f : ℕ → ℝ) {J : ℕ} (hJ : 1 ≤ J) :
    symmetricGap f J 1 = dropSeq (dropSeq f) (J - 1) := by
  simp only [dropSeq, symmetricGap, Nat.sub_add_cancel hJ]
  ring

/-- Increasing the span once at each endpoint exposes a pair of curvatures. -/
private theorem symmetricGap_curvature (f : ℕ → ℝ) {J i : ℕ} (hi : i + 2 ≤ J) :
    dropSeq (dropSeq (symmetricGap f J)) i =
      dropSeq (dropSeq f) (J - (i + 2)) + dropSeq (dropSeq f) (J + i) := by
  simp only [dropSeq, symmetricGap, Nat.add_assoc]
  rw [show J - (i + 2) + 1 = J - (i + 1) by omega,
    show J - (i + 2) + (1 + 1) = J - i by omega]
  ring

private theorem symmetricGap_base {f : ℕ → ℝ}
    (hc : Antitone (dropSeq (dropSeq (dropSeq f)))) {J : ℕ} (hJ : 2 ≤ J) :
    2 * (symmetricGap f J 1 - symmetricGap f J 0) ≤
      dropSeq (dropSeq (symmetricGap f J)) 0 := by
  rw [symmetricGap_one f (by omega), symmetricGap_zero, sub_zero,
    symmetricGap_curvature f (by omega)]
  exact seq_midpoint hc (by omega)

private theorem symmetricGap_growth {f : ℕ → ℝ}
    (hc : Antitone (dropSeq (dropSeq (dropSeq f)))) {J i : ℕ} (hi : i + 3 ≤ J) :
    dropSeq (dropSeq (symmetricGap f J)) i ≤
      dropSeq (dropSeq (symmetricGap f J)) (i + 1) := by
  rw [symmetricGap_curvature f (by omega), symmetricGap_curvature f (by omega)]
  have h := hc (show J - (i + 1 + 2) ≤ J + i by omega)
  change dropSeq (dropSeq f) (J + i) - dropSeq (dropSeq f) (J + i + 1) ≤
    dropSeq (dropSeq f) (J - (i + 1 + 2)) -
    dropSeq (dropSeq f) (J - (i + 1 + 2) + 1) at h
  rw [show J - (i + 1 + 2) + 1 = J - (i + 2) by omega, Nat.add_assoc J i 1] at h
  linarith only [h]

/-- The normalized gain of the next layer dominates that of the current one. -/
private theorem layer_growth {A : ℕ → ℝ} {J : ℕ}
    (hb : 2 ≤ J → 2 * (A 1 - A 0) ≤ dropSeq (dropSeq A) 0)
    (hg : ∀ i : ℕ, i + 3 ≤ J → dropSeq (dropSeq A) i ≤ dropSeq (dropSeq A) (i + 1))
    (i : ℕ) (hi : i + 2 ≤ J) :
    2 * (A (i + 1) - A i) ≤ (2 * (i : ℝ) + 1) * dropSeq (dropSeq A) i := by
  induction i with
  | zero => simpa using hb hi
  | succ i ih =>
    have ht := mul_le_mul_of_nonneg_left (hg i hi) (show 0 ≤ 2 * (i : ℝ) + 3 by positivity)
    have hp := ih (by omega)
    rw [Nat.cast_succ]
    simp only [dropSeq] at ht hp ⊢
    linarith only [ht, hp]

/-- The next layer dominates the mean of all previous layers. -/
private theorem gap_step {A : ℕ → ℝ} {J : ℕ} (h0 : A 0 = 0)
    (hb : 2 ≤ J → 2 * (A 1 - A 0) ≤ dropSeq (dropSeq A) 0)
    (hg : ∀ i : ℕ, i + 3 ≤ J → dropSeq (dropSeq A) i ≤ dropSeq (dropSeq A) (i + 1))
    (i : ℕ) (hi : i + 1 ≤ J) :
    ((i : ℝ) + 1)^2 * A i ≤ (i : ℝ)^2 * A (i + 1) := by
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * (i : ℝ) + 1 by positivity)).mp
    have h₁ := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ 2 * (i : ℝ) + 3 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (layer_growth hb hg i hi)
      (sq_nonneg ((i : ℝ) + 1))
    simp only [dropSeq] at h₂
    linarith only [h₁, h₂]

/-- A symmetric second difference, divided by the squared span, increases
with the span when the unit curvatures are convex. -/
theorem centered_span_mono {f : ℕ → ℝ}
    (hc : Antitone (dropSeq (dropSeq (dropSeq f)))) (J : ℕ)
    {t u : ℕ} (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ J) :
    (f (J - t) - 2 * f J + f (J + t)) / (t : ℝ)^2 ≤
      (f (J - u) - 2 * f J + f (J + u)) / (u : ℝ)^2 := by
  change symmetricGap f J t / (t : ℝ)^2 ≤ symmetricGap f J u / (u : ℝ)^2
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u htu ih =>
    refine (ih (by omega)).trans ?_
    have hu' : 0 < u := ht.trans_le htu
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_succ,
      mul_comm (symmetricGap _ _ _), mul_comm (symmetricGap _ _ _)]
    exact gap_step (symmetricGap_zero f J) (symmetricGap_base hc)
      (fun _ hi => symmetricGap_growth hc hi) u hu

private theorem centered_self_bound {f : ℕ → ℝ} (hp : ∀ i, 0 ≤ f i) (hm : Antitone f)
    (hc : Antitone (dropSeq (dropSeq (dropSeq f)))) (J t : ℕ) (ht : t ≤ J) :
    f (J - t) - 2 * f J + f (J + t) ≤ (t : ℝ)^2 / (J : ℝ)^2 * f 0 := by
  by_cases hz : t = 0
  · subst t
    rw [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul]
    exact (symmetricGap_zero f J).le
  have ht' : 0 < t := Nat.pos_of_ne_zero hz
  have hJ : 0 < J := ht'.trans_le ht
  have h := centered_span_mono hc J ht' ht le_rfl
  rw [Nat.sub_self] at h
  have hmax : f 0 - 2 * f J + f (J + J) ≤ f 0 := by
    linarith only [hp J, hm (Nat.le_add_right J J)]
  have he := h.trans (div_le_div_of_nonneg_right hmax (sq_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (f 0)] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact he

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {A B : Set Site} {k : ℤ} {F G : Configuration S → ℝ}

private theorem pair_centered_nonneg (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) (J t : ℕ) (ht : t ≤ J) :
    0 ≤ n.pair μ k F F (J - t) - 2 * n.pair μ k F F J + n.pair μ k F F (J + t) := by
  have hc : Antitone (dropSeq (n.pair μ k F F)) :=
    antitone_nat_of_succ_le (n.pair_convex hμ hA hAs hF)
  linarith only [seq_midpoint hc (show J - t + (J + t) = 2 * J by omega)]

private theorem pair_centered_sq_le (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (J t : ℕ) (ht : t ≤ J) :
    (n.pair μ k F G (J - t) - 2 * n.pair μ k F G J + n.pair μ k F G (J + t)) ^ 2 ≤
      (n.pair μ k F F (J - t) - 2 * n.pair μ k F F J + n.pair μ k F F (J + t)) *
      (n.pair μ k G G (J - t) - 2 * n.pair μ k G G J + n.pair μ k G G (J + t)) := by
  apply sq_le_of_quadratic
  intro c
  have h := n.pair_centered_nonneg hμ (hA.union hB) (Set.union_subset hAs hBs)
    (((hF.mono Set.subset_union_left).smul c).add (hG.mono Set.subset_union_right)) J t ht
  simp only [n.pair_smul_add_self hμ k hF.memLp hG.memLp] at h
  linarith only [h]

/-- Centered curvature uses the distance from the center to the initial
reflection level. This includes the case `J = t = 0`. -/
theorem pair_centered_strong (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (J t : ℕ) (ht : t ≤ J) :
    |n.pair μ k F G (J - t) - 2 * n.pair μ k F G J + n.pair μ k F G (J + t)| ≤
      (t : ℝ)^2 / (J : ℝ)^2 * Real.sqrt (n.pair μ k F F 0 * n.pair μ k G G 0) := by
  have hf := centered_self_bound (n.pair_nonneg hμ hA hAs hF) (n.pair_antitone hμ hA hAs hF)
    (n.pair_drop_properties hμ hA hAs hF).2 J t ht
  have hg := centered_self_bound (n.pair_nonneg hμ hB hBs hG) (n.pair_antitone hμ hB hBs hG)
    (n.pair_drop_properties hμ hB hBs hG).2 J t ht
  have h0 := n.pair_nonneg hμ hA hAs hF 0
  have h1 := n.pair_nonneg hμ hB hBs hG 0
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg h0 h1),
    pow_two ((t : ℝ)^2 / (J : ℝ)^2), mul_mul_mul_comm]
  exact (n.pair_centered_sq_le hμ hA hAs hB hBs hF hG J t ht).trans
    (mul_le_mul hf hg (n.pair_centered_nonneg hμ hB hBs hG J t ht) (by positivity))

/-- Centered displacement of two blocks with no loss in the denominator
from the displacement toward the first block. -/
theorem covariance_centered_strong (hμ : IsReflectionPositiveState μ)
    {x y : Site} {r b : ℕ} {M : ℝ} (hm : 0 ≤ M) (hb : 2 * r ≤ b) (J t : ℕ) (ht : t ≤ J)
    (hxy : 2 * ((b : ℤ) + J) ≤ n.ht y - n.ht x) (hM : AtDistance μ r b M)
    {F H : Configuration S → ℝ}
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance F (shift (-(t • n.v)) H) μ - 2 * covariance F H μ +
        covariance F (shift (t • n.v) H) μ| ≤
      (t : ℝ) ^ 2 / (J : ℝ) ^ 2 * M * Real.sqrt (variance F μ * variance H μ) := by
  have hd : 2 * ((b : ℤ) + ↑(J - t)) ≤ n.ht (-(t • n.v) + y) - n.ht x := by
    rw [map_add, map_neg, n.ht_nsmul_v]
    omega
  have hT := hH.shift_ball hμ (-(t • n.v))
  obtain ⟨k, z, G, hy, hz, hG, he, hbound⟩ :=
    n.exists_block_pair hμ hm hb (J - t) hd hM hF hT
  have h := n.pair_centered_strong hμ (site_closedBall_finite _ r) hy
    (site_closedBall_finite z r) hz hT hG J t ht
  have h0 := he 0
  have h1 := he t
  have h2 := he (2 * t)
  rw [Nat.add_zero, zero_smul, shift_zero] at h0
  rw [Nat.sub_add_cancel ht, shift_shift, add_neg_cancel, shift_zero] at h1
  rw [show J - t + 2 * t = J + t by omega, shift_shift, mul_smul, two_nsmul,
    add_assoc, add_neg_cancel, add_zero] at h2
  rw [h0, h1, h2] at h
  rw [var_shift hμ _ hH.memLp] at hbound
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hbound (by positivity))

end QFTInfra.LatticeMaximalCorrelation.Normal
