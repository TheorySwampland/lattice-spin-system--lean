module

public import MaximalCorrelation.Axial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separate the zero lag in the gradient estimate

The diagonal of a covariance matrix contributes once, and each positive lag
appears in two triangles. Keep the bound on the positive-time tail separate
from the two short lags so it can be estimated either by the variance of the
increment or by that of the original observable.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

private theorem triangular_sum_le {q : ℕ → ℕ → ℝ} {D B : ℝ}
    (hs : ∀ i j, q i j = q j i) (hd : ∀ i, q i i = D)
    (hc : ∀ n, (∑ i ∈ range n, |q i n|) ≤ B) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, q i j) ≤ (N : ℝ) * (D + 2 * B) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hcol : (∑ i ∈ range n, q i n) ≤ B :=
      (sum_le_sum (fun i _ => le_abs_self (q i n))).trans (hc n)
    have hrow : (∑ j ∈ range n, q n j) ≤ B := by
      refine le_trans (sum_le_sum ?_) (hc n)
      intro j _
      rw [hs n j]
      exact le_abs_self _
    rw [sum_range_succ, Nat.cast_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib, hd]
    linarith only [ih, hcol, hrow]

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F : Configuration S → ℝ} {n : Normal} {p : ℕ}

/-- Only lag one needs a Cauchy–Schwarz bound. -/
theorem var_avg_precise (hμ : IsReflectionPositiveState μ) [IsFiniteMeasure μ] (a : Site)
    {H : Configuration S → ℝ} (hH : MemLp H 2 μ) {K : ℝ}
    (hlag : ∀ M : ℕ, (∑ j ∈ range M, |covariance H (shift ((j + 2) • a) H) μ|) ≤ K)
    {N : ℕ} (hN : 0 < N) :
    variance (avg a N H) μ ≤ (3 * variance H μ + 2 * K) / (N : ℝ) := by
  let q (i j : ℕ) := covariance (shift (i • a) H) (shift (j • a) H) μ
  let g (i : ℕ) := |covariance H (shift ((i + 1) • a) H) μ|
  have hd (i : ℕ) : q i i = variance H μ := by
    dsimp only [q]
    rw [cov_shift hμ _ hH hH, covariance_self hH.aemeasurable]
  have hg : g 0 ≤ variance H μ := by
    have h := Real.abs_le_sqrt (covariance_sq_le hH (mem_shift hμ ((0 + 1 : ℕ) • a) hH))
    rw [var_shift hμ _ hH, Real.sqrt_mul_self (variance_nonneg _ _)] at h
    exact h
  have hc (m : ℕ) : (∑ i ∈ range m, |q i m|) ≤ variance H μ + K := by
    calc
      _ = ∑ i ∈ range m, g (m - 1 - i) := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        dsimp only [q, g]
        rw [cov_nsmul_sub hμ a hH hH hi'.le, show m - 1 - i + 1 = m - i by omega]
      _ = ∑ i ∈ range m, g i := sum_range_reflect _ _
      _ ≤ ∑ i ∈ range (m + 1), g i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ m)) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := by
        rw [sum_range_succ', add_comm]
        exact add_le_add hg (hlag m)
  have hq := triangular_sum_le (q := q) (fun _ _ => covariance_comm _ _) hd hc N
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [avg, variance_smul, var_line_eq_sum hμ a N hH]
  refine (mul_le_mul_of_nonneg_left hq (sq_nonneg ((N : ℝ)⁻¹))).trans_eq ?_
  field_simp
  ring

variable [IsFiniteMeasure μ]

/-- An oblique average has the same cost as a normal average. -/
theorem Slab.oblique_gradient (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : |n.ht a| = 2 * (p : ℤ)) {N : ℕ} (hN : 0 < N) :
    variance (incr (p • n.v) (avg a N F)) μ ≤
      6 / (N : ℝ) * variance (incr (p • n.v) F) μ := by
  rw [incr_avg]
  have hlag (M : ℕ) : (∑ j ∈ range M, |covariance (incr (p • n.v) F)
      (shift ((j + 2) • a) (incr (p • n.v) F)) μ|) ≤
      (3 / 2) * variance (incr (p • n.v) F) μ := by
    have h := sum_le_initial_drop (u := n.profile μ p F)
      ⟨_, n.profile_le hμ p hs.mem⟩ (fun _ => abs_nonneg _) (hs.profile_curvature hμ ha) M
    linarith only [h, hs.profile_drop_three hμ]
  refine (var_avg_precise hμ a (mem_incr hμ _ hs.mem) hlag hN).trans_eq ?_
  ring

theorem Slab.profile_nonneg (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) (j : ℕ) :
    0 ≤ n.profile μ p F j := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  let k := ((j : ℤ) + 1) * p
  have hk : (p : ℤ) ≤ k := by
    rw [show k = (j : ℤ) * p + p by unfold k; ring]
    exact le_add_of_nonneg_left (by positivity)
  have hleft : ∀ x ∈ A, n.ht x ≤ k := fun x h => (abs_le.mp (hx x h)).2.trans hk
  have hright : ∀ x ∈ (k • n.v + ·) '' A, k ≤ n.ht x := by
    rintro _ ⟨x, h, rfl⟩
    rw [map_add, n.ht_zsmul_v]
    have := (abs_le.mp (hx x h)).1
    omega
  have h := n.two_abs_cov_le hμ k hA hleft (hA.image _) hright hf (hf.shift_image hμ _)
  rw [n.reflectedCov_shift hμ _ _ hf.memLp, n.ht_zsmul_v, show k - 2*k = -k by ring] at h
  exact (mul_nonneg (by norm_num) (abs_nonneg _)).trans h

/-- The alternating sum has nonnegative variance. Adding it cancels the
nearest-neighbor terms, at a cost of doubling the remaining lag bounds. -/
theorem var_avg_skip_one (hμ : IsReflectionPositiveState μ) (a : Site)
    {H : Configuration S → ℝ} (hH : MemLp H 2 μ) {K : ℝ}
    (hlag : ∀ M : ℕ, (∑ j ∈ range M, |covariance H (shift ((j + 2) • a) H) μ|) ≤ K)
    {N : ℕ} (hN : 0 < N) :
    variance (avg a N H) μ ≤ (2 * variance H μ + 4 * K) / (N : ℝ) := by
  let f (i : ℕ) := shift (i • a) H
  let s (i : ℕ) := (-1 : ℝ) ^ i
  let q (i j : ℕ) := (1 + s i * s j) * covariance (f i) (f j) μ
  let g (i : ℕ) := |covariance H (shift ((i + 2) • a) H) μ|
  have hs (i : ℕ) : |s i| = 1 := by simp [s, abs_pow]
  have hsq (i : ℕ) : s i * s i = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have hf (i : ℕ) : MemLp (f i) 2 μ := mem_shift hμ _ hH
  have hdiag (i : ℕ) : q i i = 2 * variance H μ := by
    simp only [q, f, hsq, cov_shift hμ _ hH hH, covariance_self hH.aemeasurable]
    ring
  have hsym (i j : ℕ) : q i j = q j i := by
    dsimp only [q]
    rw [mul_comm (s i), covariance_comm]
  have hcol (m : ℕ) : (∑ i ∈ range m, |q i m|) ≤ 2 * K := by
    cases m with
    | zero =>
      have hk := hlag 0
      simp only [range_zero, sum_empty] at hk ⊢
      exact mul_nonneg (by norm_num) hk
    | succ m =>
      have hz : q m (m + 1) = 0 := by
        have h : s (m + 1) = -s m := by simp [s, pow_succ]
        simp [q, h, hsq]
      rw [sum_range_succ, hz, abs_zero, add_zero]
      have h' : (∑ i ∈ range m, g (m - 1 - i)) ≤ K :=
        (sum_range_reflect g m).trans_le (hlag m)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 2))
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hw : |1 + s i * s (m + 1)| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, hs, hs]
        norm_num
      dsimp only [q, f, g]
      rw [abs_mul, cov_nsmul_sub hμ a hH hH (by omega : i ≤ m + 1),
        show m - 1 - i + 2 = m + 1 - i by omega]
      exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have hv := triangular_sum_le hsym hdiag hcol N
  have he : (∑ i ∈ range N, ∑ j ∈ range N, q i j) =
      variance (line a N H) μ + variance (∑ i ∈ range N, s i • f i) μ := by
    rw [var_line_eq_sum hμ a N hH, variance_sum' (fun i _ => (hf i).const_smul (s i))]
    simp only [q, add_mul, one_mul, covariance_smul_left, covariance_smul_right, mul_assoc,
      sum_add_distrib, f, mul_left_comm]
  rw [he] at hv
  have hu := (le_add_of_nonneg_right (variance_nonneg _ _)).trans hv
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [avg, variance_smul]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg ((N : ℝ)⁻¹))).trans_eq ?_
  field_simp
  ring

/-- If every positive lag is nonpositive then twice the magnitude of the
first one cannot exceed the diagonal. Test the covariance on long lines. -/
private theorem nonpos_lag_bound (hμ : IsReflectionPositiveState μ) (a : Site)
    {H : Configuration S → ℝ} (hH : MemLp H 2 μ)
    (hn : ∀ m : ℕ, covariance H (shift ((m + 1) • a) H) μ ≤ 0) :
    0 ≤ variance H μ + 2 * covariance H (shift a H) μ := by
  let q (i j : ℕ) := covariance (shift (i • a) H) (shift (j • a) H) μ
  let b := covariance H (shift a H) μ
  have hcol (m : ℕ) : (∑ i ∈ range (m + 1), q i (m + 1)) ≤ b := by
    rw [sum_range_succ]
    have hd : q m (m + 1) = b := by
      dsimp only [q, b]
      rw [cov_nsmul_sub hμ a hH hH (Nat.le_succ m), show m.succ - m = 1 by omega, one_smul]
    rw [hd]
    apply add_le_of_nonpos_left
    refine sum_nonpos fun i hi => ?_
    have hi' := mem_range.mp hi
    dsimp only [q]
    rw [cov_nsmul_sub hμ a hH hH (by omega : i ≤ m + 1),
      show m + 1 - i = m - i + 1 by omega]
    exact hn _
  have hdiag (i : ℕ) : q i i = variance H μ := by
    dsimp only [q]
    rw [cov_shift hμ _ hH hH, covariance_self hH.aemeasurable]
  have hsum (m : ℕ) : (∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), q i j) ≤
      variance H μ + (m : ℝ) * (variance H μ + 2 * b) := by
    induction m with
    | zero => simp [hdiag]
    | succ m ih =>
      have hrow : (∑ j ∈ range (m + 1), q (m + 1) j) ≤ b := by
        refine le_trans (sum_le_sum ?_) (hcol m)
        intro j _
        exact (covariance_comm _ _).le
      rw [sum_range_succ, Nat.cast_succ]
      conv_lhs =>
        lhs
        arg 2
        ext i
        rw [sum_range_succ]
      rw [sum_add_distrib, sum_range_succ (q (m + 1)), hdiag]
      linarith only [ih, hcol m, hrow]
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt (variance H μ / -(variance H μ + 2 * b))
  have ht := (div_lt_iff₀ (neg_pos.mpr h)).mp hm
  have hv := variance_nonneg (line a (m + 1) H) μ
  rw [var_line_eq_sum hμ a (m + 1) hH] at hv
  have hu := hv.trans (hsum m)
  linarith only [hu, ht]

/-- The normal autocovariance of the unnormalized odd part is the
difference of the ordinary and reflected pairings. -/
private theorem odd_cov_eq (n : Normal) (hμ : IsReflectionPositiveState μ)
    (hF : MemLp F 2 μ) (k : ℤ) :
    covariance (F - n.reflect 0 F) (shift (k • n.v) (F - n.reflect 0 F)) μ =
      2 * covariance F (shift (k • n.v) F) μ -
        (n.reflectedCov μ k F + n.reflectedCov μ (-k) F) := by
  have h := n.reflectedCov_sub hμ k hF (n.mem_reflect hμ 0 hF)
  rw [n.reflectedCov_reflect_zero hμ _ hF, n.reflect_reflect, sub_zero] at h
  have hi : n.reflect k F = shift (k • n.v) (n.reflect 0 F) := by
    have h' := n.reflect_reflect k 0 (n.reflect 0 F)
    rw [n.reflect_reflect 0 0, sub_self, zero_smul, shift_zero, sub_zero] at h'
    exact h'
  have hj : n.reflect k (F - n.reflect 0 F) = -(shift (k • n.v) (F - n.reflect 0 F)) := by
    change n.reflect k F - n.reflect k (n.reflect 0 F) = _
    rw [hi, n.reflect_reflect, sub_zero, shift_sub, neg_sub]
  rw [Normal.reflectedCov, hj, covariance_neg_right] at h
  linarith only [h]

/-- A nonpositive odd autocorrelation has limited mass at the first lag.
This bounds the sum of the increment variance and the initial profile. -/
theorem Slab.energy_add_profile (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    variance (incr (p • n.v) F) μ + n.profile μ p F 0 ≤ 4 * variance F μ := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  let G := F - n.reflect 0 F
  have hr := n.mem_reflect hμ 0 hf.memLp
  have hg : MemLp G 2 μ := hf.memLp.sub hr
  have hnon (m : ℕ) : covariance G (shift ((m + 1) • (p • n.v)) G) μ ≤ 0 := by
    let k := ((m + 1) * p : ℕ)
    have hk : (p : ℤ) ≤ (k : ℤ) := by
      have h : p ≤ k := by simp [k, Nat.add_mul]
      exact_mod_cast h
    have h := n.two_cov_le_reflected hμ (k := k) hA (fun x h => (hx x h).trans hk) hf
    rw [← mul_smul, ← natCast_zsmul]
    dsimp only [G]
    rw [odd_cov_eq n hμ hf.memLp, add_comm (n.reflectedCov _ _ _)]
    exact sub_nonpos.mpr h
  have h := nonpos_lag_bound hμ _ hg hnon
  have hv := var_sub_le hf.memLp hr
  have he : variance (n.reflect 0 F) μ = variance F μ :=
    (n.mirror_preserving hμ 0).variance_fun_comp hf.memLp.aemeasurable
  rw [he] at hv
  dsimp only [G] at h
  rw [← natCast_zsmul, odd_cov_eq n hμ hf.memLp, natCast_zsmul] at h
  rw [var_incr_eq hμ _ hf.memLp, Normal.profile, Nat.cast_zero, zero_add, one_mul]
  linarith only [h, hv]

/-- At the final step both the increment and its tail can be paid for by
the original variance. The alternating line sum avoids lag one. -/
theorem Slab.final_gradient (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : |n.ht a| = 2 * (p : ℤ)) {N : ℕ} (hN : 0 < N) :
    variance (incr (p • n.v) (avg a N F)) μ ≤ 8 / (N : ℝ) * variance F μ := by
  have hlag (M : ℕ) : (∑ j ∈ range M, |covariance (incr (p • n.v) F)
      (shift ((j + 2) • a) (incr (p • n.v) F)) μ|) ≤ n.profile μ p F 0 / 2 := by
    have h := sum_le_initial_drop (u := n.profile μ p F)
      ⟨_, n.profile_le hμ p hs.mem⟩ (fun _ => abs_nonneg _) (hs.profile_curvature hμ ha) M
    linarith only [h, hs.profile_nonneg hμ 1]
  rw [incr_avg]
  refine (var_avg_skip_one hμ a (mem_incr hμ _ hs.mem) hlag hN).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hs.energy_add_profile hμ]) (Nat.cast_nonneg N)

end QFTInfra.LatticeMaximalCorrelation
