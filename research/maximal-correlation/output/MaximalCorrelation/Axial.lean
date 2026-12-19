module

public import MaximalCorrelation.LineGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long axial differences

The variance of twice an observable minus its two images controls the loss
between the first two mirror levels. Farther layers are handled by convexity
of the mirror profile and monotonicity of the pairing of the odd part.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F : Configuration S → ℝ} {n : Normal} {p : ℕ} [IsFiniteMeasure μ]

/-- The sum of the two reflected covariances is constrained by the ordinary
covariance at twice the distance, with no assumption on the support. -/
theorem Normal.reflected_sum_le (n : Normal) (hμ : IsReflectionPositiveState μ)
    (k : ℤ) (hF : MemLp F 2 μ) :
    n.reflectedCov μ k F + n.reflectedCov μ (-k) F ≤
      (3 * variance F μ + covariance F (shift ((2*k) • n.v) F) μ) / 2 := by
  have hu := n.mem_reflect hμ k hF
  have hv := n.mem_reflect hμ (-k) hF
  have he := covariance_comp (n.mirror_preserving hμ k) hu hv
  change covariance (n.reflect k (n.reflect k F)) (n.reflect k (n.reflect (-k) F)) μ =
    covariance (n.reflect k F) (n.reflect (-k) F) μ at he
  rw [n.reflect_reflect, sub_self, zero_smul, shift_zero, n.reflect_reflect,
    show k - -k = 2 * k by ring] at he
  have hi (l : ℤ) : variance (n.reflect l F) μ = variance F μ :=
    (n.mirror_preserving hμ l).variance_fun_comp hF.aemeasurable
  have h := variance_nonneg ((2 : ℝ) • F - (n.reflect k F + n.reflect (-k) F)) μ
  rw [variance_sub (hF.const_smul _) (hu.add hv), variance_smul, covariance_smul_left,
    covariance_add_right hF hu hv, variance_add hu hv, hi, hi, ← he] at h
  unfold reflectedCov
  linarith only [h]

/-- The first slope is at most three quarters of the energy of a double step. -/
theorem Slab.profile_drop_double (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    n.profile μ p F 0 - n.profile μ p F 1 ≤
      (3/4 : ℝ) * variance (incr ((2*p) • n.v) F) μ := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  have h₀ := n.reflected_sum_le hμ p hf.memLp
  have h₁ := n.two_cov_le_reflected hμ (k := 2*(p : ℤ)) hA
    (fun x h => (hx _ h).trans (by omega)) hf
  rw [var_incr_eq hμ _ hf.memLp]
  simp only [Normal.profile, Nat.cast_zero, Nat.cast_one, zero_add, one_mul, one_add_one_eq_two]
  rw [← natCast_zsmul, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h₀, h₁]

/-- In single-step units, this improves the first-slope coefficient from four to three. -/
theorem Slab.profile_drop_three (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    n.profile μ p F 0 - n.profile μ p F 1 ≤
      3 * variance (incr (p • n.v) F) μ := by
  have h := hs.profile_drop_double hμ
  rw [two_mul, add_smul] at h
  linarith only [h, var_incr_add hμ (p • n.v) (p • n.v) hs.mem]

/-- The losses of consecutive layers form a decreasing sequence. -/
theorem Slab.profile_slope_antitone (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    Antitone (fun i : ℕ => n.profile μ p F i - n.profile μ p F (i+1)) := by
  have ha : |n.ht (p • n.v)| = 2 * (p : ℤ) := by
    rw [n.ht_nsmul_v, abs_of_nonneg (by positivity)]
  apply antitone_nat_of_succ_le
  intro i
  have h := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)).trans
    (hs.profile_curvature hμ ha i)
  linarith only [h]

/-- Each subsequent loss is bounded by the initial slope. -/
theorem Slab.profile_loss (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) (k : ℕ) :
    n.profile μ p F 1 - n.profile μ p F (k+1) ≤
      (k : ℝ) * (n.profile μ p F 0 - n.profile μ p F 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hs.profile_slope_antitone hμ (Nat.zero_le (k+1))
    dsimp only at h
    rw [Nat.cast_succ]
    linarith only [ih, h]

/-- The usual difference energy differs from the complement of the profile by
the reflected pairing of the odd part at the corresponding level. -/
private theorem energy_profile_odd (n : Normal) (hμ : IsReflectionPositiveState μ)
    (hF : MemLp F 2 μ) (p j : ℕ) :
    variance (incr (((j+1)*p) • n.v) F) μ =
      2 * variance F μ - n.profile μ p F j +
        n.pair μ (-(p : ℤ)) (F - n.reflect 0 F) (F - n.reflect 0 F) (j*p) := by
  let H := F - n.reflect 0 F
  let t := ((j : ℤ) + 1) * p
  have he : n.pair μ (-(p : ℤ)) H H (j*p) = n.reflectedCov μ (-t) H := by
    rw [Normal.pair, Nat.cast_mul, show -(p : ℤ) - j*p = -t by unfold t; ring]
    rfl
  have hc : covariance F (shift (-(t • n.v)) F) μ = covariance F (shift (t • n.v) F) μ := by
    rw [← cov_shift hμ (t • n.v) hF (mem_shift hμ _ hF), shift_shift,
      add_neg_cancel, shift_zero, covariance_comm]
  rw [he]
  unfold H
  rw [n.reflectedCov_sub hμ _ hF (n.mem_reflect hμ 0 hF),
    n.reflectedCov_reflect_zero hμ _ hF, neg_neg, n.reflect_reflect, sub_zero,
    neg_smul, hc, var_incr_eq hμ _ hF, ← natCast_zsmul, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Normal.profile]
  unfold t
  ring

private theorem Slab.odd_antitone (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    Antitone (n.pair μ (-(p : ℤ)) (F - n.reflect 0 F) (F - n.reflect 0 F)) := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  have hg : IsLocalL2 μ (n.mirror 0 '' A) (n.reflect 0 F) :=
    hf.pullback (n.mirror_preserving hμ 0)
  apply n.pair_antitone hμ (hA.union (hA.image (n.mirror 0))) _
    ((hf.mono Set.subset_union_left).sub (hg.mono Set.subset_union_right))
  rintro x (hx' | ⟨y, hy, rfl⟩)
  · exact (abs_le.mp (hx x hx')).1
  · change -(p : ℤ) ≤ n.ht (n.mirror 0 y)
    rw [n.ht_mirror]
    have := (abs_le.mp (hx y hy)).2
    omega

/-- Linear growth with an explicit saving of one half-step. -/
theorem Slab.axial_gradient_sub_half (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {N : ℕ} (hN : 0 < N) :
    variance (incr (N • ((2*p) • n.v)) F) μ ≤
      ((3*(N : ℝ)-1)/2) * variance (incr ((2*p) • n.v) F) μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have he : ((2*m+1)+1)*p = (m+1)*(2*p) := by ring
  have h₁ := energy_profile_odd n hμ hs.mem p 1
  have h₂ := energy_profile_odd n hμ hs.mem p (2*m+1)
  rw [he, mul_smul] at h₂
  rw [one_mul] at h₁
  have ho := hs.odd_antitone hμ
    (show p ≤ (2*m+1)*p by simpa using Nat.mul_le_mul_right p (show 1 ≤ 2*m+1 by omega))
  have h := (hs.profile_loss hμ (2*m)).trans (mul_le_mul_of_nonneg_left
    (hs.profile_drop_double hμ) (by positivity))
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [Nat.cast_succ]
  linarith only [h₁, h₂, ho, h]

/-- Along a normal, the variance of a long difference grows at most linearly
relative to the double-step difference. -/
theorem Slab.axial_gradient (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {N : ℕ} (hN : 0 < N) :
    variance (incr (N • ((2*p) • n.v)) F) μ ≤
      (3/2 : ℝ) * (N : ℝ) * variance (incr ((2*p) • n.v) F) μ := by
  refine (hs.axial_gradient_sub_half hμ hN).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (variance_nonneg _ _)

/-- The same bound applies to each increase between successive positive lengths. -/
theorem Slab.axial_step (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) (m : ℕ) :
    variance (incr ((m+2) • ((2*p) • n.v)) F) μ -
      variance (incr ((m+1) • ((2*p) • n.v)) F) μ ≤
        (3/2 : ℝ) * variance (incr ((2*p) • n.v) F) μ := by
  have h₁ := energy_profile_odd n hμ hs.mem p (2*m+1)
  have h₂ := energy_profile_odd n hμ hs.mem p (2*m+3)
  rw [show (2*m+1+1)*p = (m+1)*(2*p) by ring, mul_smul] at h₁
  rw [show (2*m+3+1)*p = (m+2)*(2*p) by ring, mul_smul] at h₂
  have ho := hs.odd_antitone hμ (Nat.mul_le_mul_right p (show 2*m+1 ≤ 2*m+3 by omega))
  have h₃ := hs.profile_slope_antitone hμ (Nat.zero_le (2*m+1))
  have h₄ := hs.profile_slope_antitone hμ (Nat.zero_le (2*m+2))
  dsimp only at h₃ h₄
  linarith only [h₁, h₂, ho, h₃, h₄, hs.profile_drop_double hμ]

end QFTInfra.LatticeMaximalCorrelation
