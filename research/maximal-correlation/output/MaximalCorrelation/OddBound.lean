module

public import MaximalCorrelation.TangentCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay of a reflection-odd observable

At every positive lag of a line of disjoint slabs, an odd autocovariance is
the negative of a nonnegative reflected pairing. Thus the slopes of the
variance of the line sums are decreasing. Nonnegativity of the variances
forces all slopes to be nonnegative, bounding the total reflected mass.
Pairing equidistant terms around a common mirror gives the pointwise bound.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F : Configuration S → ℝ} {n : Normal} {p : ℕ}

/-- Adding one site to a stationary line contributes the variance and twice
the sum of the preceding positive-lag covariances. -/
private theorem var_line_step (hμ : IsReflectionPositiveState μ) [IsFiniteMeasure μ]
    (a : Site) (hF : MemLp F 2 μ) (m : ℕ) :
    variance (line a (m + 1) F) μ = variance (line a m F) μ + variance F μ +
      2 * ∑ k ∈ range m, covariance F (shift ((k + 1) • a) F) μ := by
  have he : covariance (line a m F) (shift (m • a) F) μ =
      ∑ k ∈ range m, covariance F (shift ((k + 1) • a) F) μ := by
    rw [line, covariance_sum_left' (fun i _ => mem_shift hμ _ hF) (mem_shift hμ _ hF)]
    conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [cov_nsmul_sub hμ a hF hF hi'.le, show m - 1 - i + 1 = m - i by omega]
  rw [show line a (m + 1) F = line a m F + shift (m • a) F from sum_range_succ _ _,
    variance_add (mem_line hμ _ _ hF) (mem_shift hμ _ hF), he, var_shift hμ _ hF]
  ring

/-- For a nonpositive off-diagonal sequence the sum of the magnitudes of
any initial segment is at most half the variance. -/
theorem nonpos_lag_sum (hμ : IsReflectionPositiveState μ) [IsFiniteMeasure μ]
    (a : Site) (hF : MemLp F 2 μ)
    (hc : ∀ j : ℕ, covariance F (shift ((j + 1) • a) F) μ ≤ 0) (M : ℕ) :
    0 ≤ variance F μ + 2 * ∑ j ∈ range M, covariance F (shift ((j + 1) • a) F) μ := by
  let c (j : ℕ) := covariance F (shift ((j + 1) • a) F) μ
  let u (m : ℕ) := variance (line a m F) μ
  let b := variance F μ + 2 * ∑ j ∈ range M, c j
  have hu (m : ℕ) : u (M + m) ≤ u M + (m : ℝ) * b := by
    induction m with
    | zero => simp
    | succ m ih =>
      have ht : (∑ j ∈ range (M + m), c j) ≤ ∑ j ∈ range M, c j :=
        sum_le_sum_of_subset_of_nonpos (range_mono (by omega)) (fun i _ _ => hc i)
      have he : u (M + m + 1) = u (M + m) + variance F μ +
          2 * ∑ j ∈ range (M + m), c j := var_line_step hμ a hF _
      rw [← Nat.add_assoc, he, Nat.cast_succ]
      unfold b at *
      linarith only [ht, ih]
  change 0 ≤ b
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt (u M / -b)
  have hv : 0 ≤ u (M + m) := variance_nonneg _ _
  linarith only [hu m, hv, (div_lt_iff₀ (neg_pos.mpr h)).mp hm]

theorem Slab.odd_reflection_sum (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    [IsFiniteMeasure μ] (he : n.reflect 0 F = -F) (M : ℕ) :
    2 * (∑ j ∈ range M, n.reflectedCov μ ((j + 1) * p : ℕ) F) ≤ variance F μ := by
  have h (j : ℕ) : covariance F (shift ((j + 1) • (p • n.v)) F) μ =
      -n.reflectedCov μ ((j + 1) * p : ℕ) F := by
    rw [← mul_smul, ← natCast_zsmul]
    have hr := n.shift_reflect ((j + 1) * p : ℕ) 0 F
    rw [zero_add, he] at hr
    change -(shift ((((j + 1) * p : ℕ) : ℤ) • n.v) F) = _ at hr
    rw [Normal.reflectedCov, ← hr, covariance_neg_right, neg_neg]
  have hn (j : ℕ) : covariance F (shift ((j + 1) • (p • n.v)) F) μ ≤ 0 := by
    rw [h, neg_nonpos]
    apply hs.lower_nonneg hμ
    exact_mod_cast (show p ≤ (j + 1) * p by simp [Nat.add_mul])
  have hu := nonpos_lag_sum hμ _ hs.mem hn M
  simp only [h, sum_neg_distrib] at hu
  linarith only [hu]

private theorem mirror_pair_le (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    [IsFiniteMeasure μ] {a b c : ℕ} (ha : p ≤ a) (hb : p ≤ b) (he : a + b = 2 * c) :
    2 * n.reflectedCov μ c F ≤ n.reflectedCov μ a F + n.reflectedCov μ b F := by
  rcases le_total a b with hab | hba
  · have h := hs.reflected_midpoint hμ c (c - a) (by omega)
    rw [show (c : ℤ) - ↑(c - a) = a by omega, show (c : ℤ) + ↑(c - a) = b by omega] at h
    exact h
  · have h := hs.reflected_midpoint hμ c (c - b) (by omega)
    rw [show (c : ℤ) - ↑(c - b) = b by omega, show (c : ℤ) + ↑(c - b) = a by omega,
      add_comm] at h
    exact h

/-- Reflect the initial segment of length `2*m - 1` around its middle
lag. Convexity gives an upper bound on the middle term by the mean. -/
theorem Slab.odd_reflection_middle (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    [IsFiniteMeasure μ] (he : n.reflect 0 F = -F) {m : ℕ} (hm : 0 < m) :
    2 * ((2 * m - 1 : ℕ) : ℝ) * n.reflectedCov μ (m * p : ℕ) F ≤ variance F μ := by
  let M := 2 * m - 1
  let g (i : ℕ) := n.reflectedCov μ ((i + 1) * p : ℕ) F
  have h (i : ℕ) (hi : i ∈ range M) :
      2 * n.reflectedCov μ (m * p : ℕ) F ≤ g i + g (M - 1 - i) := by
    have hi' := mem_range.mp hi
    apply mirror_pair_le hs hμ
    · simp [Nat.add_mul]
    · simp [Nat.add_mul]
    · rw [← Nat.add_mul, show i + 1 + (M - 1 - i + 1) = 2 * m by unfold M at *; omega,
        Nat.mul_assoc]
  have hv := sum_le_sum h
  rw [sum_add_distrib, sum_range_reflect, sum_const, card_range, nsmul_eq_mul] at hv
  have hu : 2 * (∑ i ∈ range M, g i) ≤ variance F μ := hs.odd_reflection_sum hμ he M
  change 2 * (M : ℝ) * n.reflectedCov μ (m * p : ℕ) F ≤ variance F μ
  linarith only [hu, hv]

/-- An odd observable gains a factor two compared with the one-sided sum
bound. The integer part of the separation is at least two slab widths. -/
theorem Slab.odd_reflection_half (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    [IsFiniteMeasure μ] (he : n.reflect 0 F = -F) {d : ℕ} (hp : 0 < p) (hd : 2 * p ≤ d) :
    n.reflectedCov μ d F ≤ (p : ℝ) / (2 * d) * variance F μ := by
  let m := d / p
  have hm : 2 ≤ m := (Nat.le_div_iff_mul_le hp).mpr hd
  have hlow : p ≤ m * p := by
    simpa using Nat.mul_le_mul_right p (show 1 ≤ m by omega)
  have hstep : d ≤ (2 * m - 1) * p := by
    have hl : d < (m + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self m)
    exact hl.le.trans (Nat.mul_le_mul_right p (by omega))
  have hu := hs.odd_reflection_middle hμ he (m := m) (by omega)
  have hh := n.reflectedCov_antitone hμ hs (k := (m * p : ℕ)) (l := d)
    (by exact_mod_cast hlow) (by exact_mod_cast Nat.div_mul_le_self d p)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ n.reflectedCov μ (m * p : ℕ) F * (2 * d) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ n.reflectedCov μ (m * p : ℕ) F * (2 * (((2 * m - 1 : ℕ) : ℝ) * p)) := by
      refine mul_le_mul_of_nonneg_left ?_ (hs.lower_nonneg hμ (by exact_mod_cast hlow))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hstep) (by norm_num)
    _ = (p : ℝ) * (2 * ((2 * m - 1 : ℕ) : ℝ) * n.reflectedCov μ (m * p : ℕ) F) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

theorem Slab.odd_reflection_le (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    [IsFiniteMeasure μ] (he : n.reflect 0 F = -F) {d : ℕ} (hp : 0 < p) (hd : 2 * p ≤ d) :
    n.reflectedCov μ d F ≤ (p : ℝ) / (d : ℝ) * variance F μ := by
  refine (hs.odd_reflection_half hμ he hp hd).trans ?_
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd' (by linarith)) (variance_nonneg _ _)

end QFTInfra.LatticeMaximalCorrelation
