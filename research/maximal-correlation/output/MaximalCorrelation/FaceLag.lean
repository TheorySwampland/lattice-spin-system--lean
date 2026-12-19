module

public import MaximalCorrelation.TightLag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First lag for a tangential step along a second normal

If the averaging step is the sum of the two face diagonals, the first lag
of the gradient involves an ordinary covariance along the other diagonal.
A lower bound on this covariance improves the final variance cost to seven.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {F : Configuration S → ℝ} {n : Normal} {p : ℕ}

/-- The sum of the two diagonal energies is the sum of the four edge
energies minus the variance of the mixed difference. -/
theorem var_incr_incr (hμ : IsReflectionPositiveState μ) (x y : Site) (hF : MemLp F 2 μ) :
    variance (incr x (incr y F)) μ =
      2 * (variance (incr x F) μ + variance (incr y F) μ) -
        (variance (incr (x+y) F) μ + variance (incr (x-y) F) μ) := by
  have hc : covariance (shift y F) (shift x F) μ = covariance F (shift (x-y) F) μ := by
    rw [← cov_shift hμ y hF (mem_shift hμ _ hF), shift_shift, add_sub_cancel]
  have hd : covariance (shift y F) (shift (x+y) F) μ = covariance F (shift x F) μ := by
    rw [← cov_shift hμ y hF (mem_shift hμ _ hF), shift_shift, add_comm y x]
  rw [var_incr_eq hμ x (mem_incr hμ y hF), var_incr_eq hμ _ hF, var_incr_eq hμ _ hF,
    var_incr_eq hμ _ hF, var_incr_eq hμ _ hF, incr, shift_sub, shift_shift,
    covariance_sub_sub (mem_shift hμ y hF) hF (mem_shift hμ (x+y) hF) (mem_shift hμ x hF),
    hc, hd]
  ring

/-- Compare the two short lags to both parities of the original observable. -/
private theorem Slab.profile_three (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    3 * n.profile μ p F 0 - 2 * covariance F (shift (p • n.v) F) μ ≤ 4 * variance F μ := by
  have hr := n.mem_reflect hμ 0 hs.mem
  have hodd := nonpos_lag_bound hμ (p • n.v) (hs.mem.sub hr) (by
    intro j
    rw [← mul_smul, ← natCast_zsmul, odd_cov_eq n hμ hs.mem]
    obtain ⟨A, hA, hx, hf⟩ := hs
    have hk : p ≤ (j + 1) * p := by simp [Nat.add_mul]
    rw [add_comm (n.reflectedCov _ _ _)]
    exact sub_nonpos.mpr (n.two_cov_le_reflected hμ hA
      (fun x h => (hx x h).trans (by exact_mod_cast hk)) hf))
  have heven := var_incr_eq hμ (p • n.v) (hs.mem.add hr)
  have hpar := n.parity_cov_diff hμ hs.mem p
  have hmix := odd_cov_eq n hμ hs.mem p
  have hv : variance (n.reflect 0 F) μ = variance F μ :=
    (n.mirror_preserving hμ 0).variance_fun_comp hs.mem.aemeasurable
  simp only [natCast_zsmul] at hpar hmix
  rw [variance_sub hs.mem hr, hv] at hodd
  rw [variance_add hs.mem hr, hv] at heven
  rw [Normal.profile, Nat.cast_zero, zero_add, one_mul]
  linarith only [hodd, heven, hpar, hmix,
    variance_nonneg (incr (p • n.v) (F + n.reflect 0 F)) μ]

private theorem Slab.offset_cov (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (j : ℕ) (ha : n.ht a = 2 * (((j : ℤ) + 1) * p)) :
    2 * |covariance F (shift a F) μ| ≤ n.profile μ p F j := by
  let q := ((j : ℤ) + 1) * p
  have hq : (p : ℤ) ≤ q := by
    unfold q
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨A, hA, hx, hf⟩ := hs
  have hleft : ∀ x ∈ A, n.ht x ≤ q := fun x h => (abs_le.mp (hx x h)).2.trans hq
  have hright : ∀ x ∈ (a + ·) '' A, q ≤ n.ht x := by
    rintro _ ⟨x, h, rfl⟩
    rw [map_add, ha]
    have := (abs_le.mp (hx x h)).1
    unfold q at *
    omega
  refine (n.two_abs_cov_le hμ q hA hleft (hA.image _) hright hf (hf.shift_image hμ _)).trans_eq ?_
  rw [n.reflectedCov_shift hμ _ _ hf.memLp, ha]
  change n.reflectedCov μ q F + n.reflectedCov μ (q - 2*q) F = _
  rw [show q - 2*q = -q by ring]
  rfl

/-- An upper bound on the sum of positive lags controls the average directly. -/
private theorem var_avg_signed (hμ : IsReflectionPositiveState μ)
    (a : Site) (hF : MemLp F 2 μ) {K : ℝ}
    (hlag : ∀ m, 2 * (∑ i ∈ range m, covariance F (shift ((i+1) • a) F) μ) +
      variance F μ ≤ K) {N : ℕ} (hN : 0 < N) :
    variance (avg a N F) μ ≤ K / (N : ℝ) := by
  let q (i j : ℕ) := covariance (shift (i • a) F) (shift (j • a) F) μ
  have hd (i : ℕ) : q i i = variance F μ := by
    rw [show q i i = covariance F F μ from cov_shift hμ _ hF hF, covariance_self hF.aemeasurable]
  have hc (m : ℕ) : (∑ i ∈ range m, q i m) ≤ (K - variance F μ) / 2 := by
    have h := hlag m
    rw [← sum_range_reflect] at h
    have hh (i : ℕ) (hi : i ∈ range m) :
        q i m = covariance F (shift ((m - 1 - i + 1) • a) F) μ := by
      have hi' := mem_range.mp hi
      rw [show m - 1 - i + 1 = m - i by omega]
      exact cov_nsmul_sub hμ _ hF hF hi'.le
    rw [sum_congr rfl hh]
    linarith only [h]
  have ht := signed_triangle_le (q := q) (fun _ _ => covariance_comm _ _) hd hc N
  rw [avg, variance_smul, var_line_eq_sum hμ a N hF]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

private theorem Slab.cov_lower (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    -variance F μ ≤ 2 * covariance F (shift (p • n.v) F) μ := by
  have hb := hs.energy_add_profile hμ
  rw [var_incr_eq hμ _ hs.mem] at hb
  have hc := hs.offset_cov hμ (a := p • n.v) 0 (by
    rw [n.ht_nsmul_v]; simp)
  linarith only [hb, hc, neg_le_abs (covariance F (shift (p • n.v) F) μ)]

/-- For the last transverse average, the tangential part of the averaging
step is itself an admissible normal. This controls the contribution of lag one. -/
theorem Slab.grid_gradient (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {m : Normal} (ht : Slab μ m p F) {a : Site}
    (ha : n.ht a = 2 * (p : ℤ)) (hm : a - p • n.v = p • m.v)
    {N : ℕ} (hN : 0 < N) :
    variance (incr (p • n.v) (avg a N F)) μ ≤ 7 / (N : ℝ) * variance F μ := by
  let v := p • n.v
  let H := incr v F
  have hv : n.ht v = 2 * (p : ℤ) := n.ht_nsmul_v p
  have ha' : |n.ht a| = 2 * (p : ℤ) := by rw [ha, abs_of_nonneg (by positivity)]
  have h₁ := hs.offset_cov hμ (a := a) 0 (by simpa using ha)
  have h₂ := hs.offset_cov hμ (a := a + v) 1 (by
    rw [map_add, ha, hv]
    push_cast
    ring)
  have h₃ := ht.cov_lower hμ
  rw [← hm] at h₃
  have he : 2 * covariance H (shift a H) μ =
      4 * covariance F (shift a F) μ - 2 * covariance F (shift (a+v) F) μ -
      2 * covariance F (shift (a-v) F) μ := by
    have h := var_incr_incr hμ a v hs.mem
    rw [var_incr_eq hμ a (mem_incr hμ _ hs.mem), var_incr_eq hμ _ hs.mem,
      var_incr_eq hμ _ hs.mem, var_incr_eq hμ _ hs.mem, var_incr_eq hμ _ hs.mem] at h
    unfold H
    linarith only [h]
  rw [incr_avg, div_mul_eq_mul_div]
  apply var_avg_signed hμ a (mem_incr hμ _ hs.mem) _ hN
  intro t
  cases t with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, zero_add]
    linarith only [var_incr_le hμ v hs.mem, variance_nonneg F μ]
  | succ t =>
    rw [sum_range_succ', zero_add, one_smul]
    have hl := sum_le_initial_drop (u := n.profile μ p F)
      ⟨_, n.profile_le hμ p hs.mem⟩ (fun _ => abs_nonneg _) (hs.profile_curvature hμ ha') t
    have hs' := sum_le_sum (s := range t) fun i _ =>
      le_abs_self (covariance H (shift ((i+2) • a) H) μ)
    change 2 * ((∑ i ∈ range t, covariance H (shift ((i+2) • a) H) μ) +
      covariance H (shift a H) μ) + variance H μ ≤ _
    have hD := var_incr_eq hμ v hs.mem
    linarith only [hl, hs', hD, hs.profile_three hμ, h₁, h₂, h₃, he,
      le_abs_self (covariance F (shift a F) μ), neg_le_abs (covariance F (shift (a+v) F) μ)]

end QFTInfra.LatticeMaximalCorrelation
