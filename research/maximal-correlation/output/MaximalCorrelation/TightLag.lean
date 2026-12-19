module

public import MaximalCorrelation.SharpLag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the oblique and normal gradients

Add to the oblique line variance a nonnegative normal line variance from
the even part. Adding the corresponding alternating line variances removes
lag one. For each remaining positive lag the two contributions are bounded
by the curvature of the odd profile, which telescopes.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F : Configuration S → ℝ} {n : Normal} {p : ℕ}

theorem Slab.odd (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    Slab μ n p (F - n.reflect 0 F) := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  have hr := hf.pullback (n.mirror_preserving hμ 0)
  refine ⟨A ∪ n.mirror 0 '' A, hA.union (hA.image _), ?_,
    (hf.mono Set.subset_union_left).sub (hr.mono Set.subset_union_right)⟩
  rintro x (h | ⟨y, hy, rfl⟩)
  · exact hx x h
  · rw [n.ht_mirror, mul_zero, zero_sub, abs_neg]
    exact hx y hy

variable [IsFiniteMeasure μ]

namespace Normal

omit [MeasurableSpace S] in
private theorem shift_central (n : Normal) (k : ℤ) (F : Configuration S → ℝ) :
    shift (k • n.v) (n.reflect 0 F) = n.reflect k F := by
  have h := n.reflect_reflect k 0 (n.reflect 0 F)
  rw [n.reflect_reflect 0 0, sub_self, zero_smul, shift_zero, sub_zero] at h
  exact h.symm

/-- Subtracting the two normal autocovariances keeps the reflected cross terms. -/
theorem parity_cov_diff (n : Normal) (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ)
    (k : ℤ) :
    covariance (F + n.reflect 0 F) (shift (k • n.v) (F + n.reflect 0 F)) μ -
    covariance (F - n.reflect 0 F) (shift (k • n.v) (F - n.reflect 0 F)) μ =
      2 * (n.reflectedCov μ k F + n.reflectedCov μ (-k) F) := by
  have hr := n.mem_reflect hμ 0 hF
  have hu := mem_shift hμ (k • n.v) hF
  have hv := n.mem_reflect hμ k hF
  have he := covariance_reflection_comm (n.mirror_preserving hμ 0)
    (n.mirror_involutive 0) hu hF
  change covariance _ (n.reflect 0 F) μ = covariance F (n.reflect 0 (shift _ F)) μ at he
  rw [covariance_comm, n.reflect_normal, zero_sub] at he
  rw [shift_add, shift_sub, n.shift_central,
    covariance_add_left hF hr (hu.add hv), covariance_sub_left hF hr (hu.sub hv),
    covariance_add_right hF hu hv, covariance_add_right hr hu hv,
    covariance_sub_right hF hu hv, covariance_sub_right hr hu hv, he]
  unfold reflectedCov
  ring

theorem parity_grad_energy (n : Normal) (hμ : IsReflectionPositiveState μ)
    (hF : MemLp F 2 μ) (p : ℕ) :
    variance (incr (p • n.v) (F + n.reflect 0 F)) μ +
    variance (incr (p • n.v) (F - n.reflect 0 F)) μ =
      4 * variance (incr (p • n.v) F) μ := by
  have hr := n.mem_reflect hμ 0 hF
  have hvr : variance (n.reflect 0 F) μ = variance F μ :=
    (n.mirror_preserving hμ 0).variance_fun_comp hF.aemeasurable
  have h := covariance_comp (n.mirror_preserving hμ p) (n.mem_reflect hμ 0 hF)
    (n.mem_reflect hμ p hF)
  change covariance (n.reflect p (n.reflect 0 F)) (n.reflect p (n.reflect p F)) μ =
    covariance (n.reflect 0 F) (n.reflect p F) μ at h
  rw [reflect_reflect, reflect_reflect, sub_zero, sub_self, zero_smul, shift_zero,
    covariance_comm] at h
  have hv : variance (incr (p • n.v) (n.reflect 0 F)) μ =
      variance (incr (p • n.v) F) μ := by
    rw [var_incr_eq hμ _ hr, var_incr_eq hμ _ hF, hvr, ← natCast_zsmul, n.shift_central, h]
  rw [show incr (p • n.v) (F + n.reflect 0 F) =
        incr (p • n.v) F + incr (p • n.v) (n.reflect 0 F) by
      rw [incr, shift_add, add_sub_add_comm, incr, incr],
    show incr (p • n.v) (F - n.reflect 0 F) =
        incr (p • n.v) F - incr (p • n.v) (n.reflect 0 F) by
      rw [incr, shift_sub, sub_sub_sub_comm, incr, incr],
    variance_add (mem_incr hμ _ hF) (mem_incr hμ _ hr),
    variance_sub (mem_incr hμ _ hF) (mem_incr hμ _ hr), hv]
  ring

theorem odd_profile_le_energy (n : Normal) (hμ : IsReflectionPositiveState μ)
    (hF : MemLp F 2 μ) (p : ℕ) :
    n.profile μ p (F - n.reflect 0 F) 0 ≤ variance (incr (p • n.v) (F - n.reflect 0 F)) μ := by
  let G := F - n.reflect 0 F
  have hg : MemLp G 2 μ := hF.sub (n.mem_reflect hμ 0 hF)
  have h (k : ℤ) : n.reflectedCov μ k G = -covariance G (shift (k • n.v) G) μ := by
    have he : n.reflect k G = -(shift (k • n.v) G) := by
      change n.reflect k F - n.reflect k (n.reflect 0 F) = -(shift _ (F - n.reflect 0 F))
      rw [n.reflect_reflect, sub_zero, shift_sub, n.shift_central, neg_sub]
    rw [reflectedCov, he, covariance_neg_right]
  have he : covariance G (shift (-(p : ℤ) • n.v) G) μ =
      covariance G (shift ((p : ℤ) • n.v) G) μ := by
    rw [neg_smul, ← cov_shift hμ ((p : ℤ) • n.v) hg (mem_shift hμ _ hg),
      shift_shift, add_neg_cancel, shift_zero, covariance_comm]
  change n.profile μ p G 0 ≤ variance (incr (p • n.v) G) μ
  rw [profile, Nat.cast_zero, zero_add, one_mul, h, h, he, natCast_zsmul, var_incr_eq hμ _ hg]
  linarith only [variance_nonneg G μ]

end Normal

private theorem cov_incr_normal (hμ : IsReflectionPositiveState μ) (a : Site)
    (hF : MemLp F 2 μ) (j : ℕ) :
    covariance (incr a F) (shift ((j + 2) • a) (incr a F)) μ =
      2 * covariance F (shift ((j + 2) • a) F) μ -
      covariance F (shift ((j + 1) • a) F) μ - covariance F (shift ((j + 3) • a) F) μ := by
  have he : covariance (shift a F) (shift ((j + 2) • a) F) μ =
      covariance F (shift ((j + 1) • a) F) μ := by
    rw [show (j + 2) • a = a + (j + 1) • a by rw [succ_nsmul, add_comm],
      ← shift_shift, cov_shift hμ _ hF (mem_shift hμ _ hF)]
  have he' : covariance (shift a F) (shift ((j + 2) • a) (shift a F)) μ =
      covariance F (shift ((j + 2) • a) F) μ := by
    rw [shift_comm, cov_shift hμ _ hF (mem_shift hμ _ hF)]
  have hu := mem_shift hμ a hF
  have hv := mem_shift hμ ((j + 2) • a) hF
  have hw := mem_shift hμ ((j + 2) • a) hu
  rw [incr, shift_sub, covariance_sub_left hu hF (hw.sub hv),
    covariance_sub_right hu hw hv, covariance_sub_right hF hw hv, he, he', shift_shift,
    ← succ_nsmul]
  ring

/-- A positive normal correction from the even part leaves only odd
curvature as an upper bound for each oblique covariance. -/
theorem Slab.parity_lag (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : |n.ht a| = 2 * (p : ℤ)) (j : ℕ) :
    let b := p • n.v
    let D := incr b (F + n.reflect 0 F)
    let C := incr b (F - n.reflect 0 F)
    let H := incr b F
    4 * |covariance H (shift ((j + 2) • a) H) μ| +
      covariance D (shift ((j + 2) • b) D) μ ≤ covariance C (shift ((j + 2) • b) C) μ := by
  let E := F + n.reflect 0 F
  let G := F - n.reflect 0 F
  let b := p • n.v
  have hr := n.mem_reflect hμ 0 hs.mem
  have h (k : ℕ) : covariance E (shift ((k + 1) • b) E) μ -
      covariance G (shift ((k + 1) • b) G) μ = 2 * n.profile μ p F k := by
    dsimp only [b, E, G]
    rw [← mul_smul, ← natCast_zsmul, n.parity_cov_diff hμ hs.mem, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Normal.profile]
  dsimp only
  rw [cov_incr_normal hμ _ (hs.mem.add hr), cov_incr_normal hμ _ (hs.mem.sub hr)]
  dsimp only [E, G, b] at h
  linarith only [hs.profile_curvature hμ ha j, h j, h (j + 1), h (j + 2)]

private def weight (i j : ℕ) : ℝ := 1 + (-1 : ℝ) ^ i * (-1 : ℝ) ^ j

private theorem weight_bounds (i j : ℕ) : 0 ≤ weight i j ∧ weight i j ≤ 2 := by
  have h : |(-1 : ℝ) ^ i * (-1 : ℝ) ^ j| ≤ 1 := by simp [abs_mul, abs_pow]
  unfold weight
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

private theorem weight_diag (i : ℕ) : weight i i = 2 := by
  unfold weight
  rw [← sq, ← sq_abs]
  norm_num [abs_pow]

private theorem weight_next (i : ℕ) : weight i (i + 1) = 0 := by
  have h := weight_diag i
  unfold weight at *
  rw [pow_succ, ← mul_assoc]
  linarith only [h]

private theorem weighted_line (hμ : IsReflectionPositiveState μ) (a : Site) (N : ℕ)
    (hF : MemLp F 2 μ) : variance (line a N F) μ ≤
      ∑ i ∈ range N, ∑ j ∈ range N, weight i j *
        covariance (shift (i • a) F) (shift (j • a) F) μ := by
  let g (i : ℕ) := (-1 : ℝ) ^ i • shift (i • a) F
  have hg (i : ℕ) : MemLp (g i) 2 μ := (mem_shift hμ _ hF).const_smul _
  refine (le_add_of_nonneg_right (variance_nonneg (∑ i ∈ range N, g i) μ)).trans_eq ?_
  rw [var_line_eq_sum hμ a N hF, variance_sum' (fun i _ => hg i)]
  simp only [weight, g, covariance_smul_left, covariance_smul_right, add_mul, one_mul,
    mul_assoc, mul_left_comm, sum_add_distrib]

theorem signed_triangle_le {q : ℕ → ℕ → ℝ} {d B : ℝ}
    (hs : ∀ i j, q i j = q j i) (hd : ∀ i, q i i = d)
    (hc : ∀ m, (∑ i ∈ range m, q i m) ≤ B) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, q i j) ≤ (N : ℝ) * (d + 2 * B) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hr : (∑ j ∈ range m, q m j) ≤ B := by
      simpa only [hs m] using hc m
    rw [sum_range_succ, Nat.cast_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib, hd]
    linarith only [ih, hc m, hr]

private theorem corrected_var_line (hμ : IsReflectionPositiveState μ) (a b : Site)
    {H D C : Configuration S → ℝ} (hH : MemLp H 2 μ) (hD : MemLp D 2 μ)
    (hcomp : ∀ j : ℕ, 4 * |covariance H (shift ((j + 2) • a) H) μ| +
      covariance D (shift ((j + 2) • b) D) μ ≤ covariance C (shift ((j + 2) • b) C) μ)
    (htail : ∀ m : ℕ, 2 * (∑ j ∈ range m, |covariance C (shift ((j + 2) • b) C) μ|) ≤
      variance C μ) (N : ℕ) :
    4 * variance (line a N H) μ ≤
      (N : ℝ) * (8 * variance H μ + 2 * variance D μ + 2 * variance C μ) := by
  let q (i j : ℕ) := weight i j *
    (4 * covariance (shift (i • a) H) (shift (j • a) H) μ +
      covariance (shift (i • b) D) (shift (j • b) D) μ)
  let g (j : ℕ) := |covariance C (shift ((j + 2) • b) C) μ|
  have hdiag (i : ℕ) : q i i = 8 * variance H μ + 2 * variance D μ := by
    dsimp only [q]
    rw [weight_diag, cov_shift hμ _ hH hH, cov_shift hμ _ hD hD, covariance_self hH.aemeasurable,
      covariance_self hD.aemeasurable]
    ring
  have hsym (i j : ℕ) : q i j = q j i := by
    dsimp only [q, weight]
    rw [mul_comm ((-1 : ℝ) ^ i), covariance_comm (shift (i • a) H),
      covariance_comm (shift (i • b) D)]
  have hcol (m : ℕ) : (∑ i ∈ range m, q i m) ≤ variance C μ := by
    cases m with
    | zero => simp
    | succ m =>
      have hz : q m (m + 1) = 0 := by simp only [q, weight_next, zero_mul]
      rw [sum_range_succ, hz, add_zero]
      refine le_trans ?_ (htail m)
      change _ ≤ 2 * ∑ j ∈ range m, g j
      rw [← sum_range_reflect g m, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      dsimp only [q, g]
      rw [cov_nsmul_sub hμ a hH hH (by omega : i ≤ m + 1),
        cov_nsmul_sub hμ b hD hD (by omega : i ≤ m + 1),
        show m + 1 - i = m - 1 - i + 2 by omega]
      refine mul_le_mul_of_nonneg_left ?_ (weight_bounds i (m + 1)).1 |>.trans
        (mul_le_mul_of_nonneg_right (weight_bounds i (m + 1)).2 (abs_nonneg _))
      refine le_trans ?_ ((hcomp (m - 1 - i)).trans (le_abs_self _))
      exact add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) _
  have hq := signed_triangle_le hsym hdiag hcol N
  refine le_trans ?_ hq
  have hu := weighted_line hμ a N hH
  have hv := (variance_nonneg _ _).trans (weighted_line hμ b N hD)
  refine le_trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hu
    (by norm_num : (0 : ℝ) ≤ 4)) hv) ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => le_of_eq ?_
  dsimp only [q]
  ring

/-- The odd part alone controls the remaining positive lags. -/
private theorem odd_lag_sum (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) (m : ℕ) :
    let b := p • n.v
    let C := incr b (F - n.reflect 0 F)
    2 * (∑ j ∈ range m, |covariance C (shift ((j + 2) • b) C) μ|) ≤ variance C μ := by
  have h := hs.odd hμ
  have hb : |n.ht (p • n.v)| = 2 * (p : ℤ) := by
    rw [n.ht_nsmul_v, abs_of_nonneg (by positivity)]
  have hu := sum_le_initial_drop (u := n.profile μ p (F - n.reflect 0 F))
    ⟨_, n.profile_le hμ p h.mem⟩ (fun _ => abs_nonneg _) (h.profile_curvature hμ hb) m
  exact hu.trans ((sub_le_self _ (h.profile_nonneg hμ 1)).trans
    (n.odd_profile_le_energy hμ hs.mem p))

/-- An arbitrary tangential component costs at most a factor of four
relative to the variance of one normal increment. -/
theorem Slab.tight_oblique_gradient (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : |n.ht a| = 2 * (p : ℤ)) {N : ℕ} (hN : 0 < N) :
    variance (incr (p • n.v) (avg a N F)) μ ≤
      4 / (N : ℝ) * variance (incr (p • n.v) F) μ := by
  let b := p • n.v
  let H := incr b F
  let D := incr b (F + n.reflect 0 F)
  let C := incr b (F - n.reflect 0 F)
  have hD : MemLp D 2 μ := mem_incr hμ b (hs.mem.add (n.mem_reflect hμ 0 hs.mem))
  have h := corrected_var_line hμ a b (H := H) (C := C) (mem_incr hμ _ hs.mem) hD
    (hs.parity_lag hμ ha) (odd_lag_sum hs hμ) N
  have he : variance D μ + variance C μ = 4 * variance H μ :=
    n.parity_grad_energy hμ hs.mem p
  have hu : variance (line a N H) μ ≤ (N : ℝ) * (4 * variance H μ) := by
    linarith only [h, congrArg ((N : ℝ) * ·) he]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [incr_avg, avg, variance_smul]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg ((N : ℝ)⁻¹))).trans_eq ?_
  change (N : ℝ)⁻¹ ^ 2 * (N * (4 * variance H μ)) = 4 / (N : ℝ) * variance H μ
  field_simp

end QFTInfra.LatticeMaximalCorrelation
