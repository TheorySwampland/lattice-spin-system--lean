module

public import MaximalCorrelation.Slab
public import MaximalCorrelation.Lag
public import MaximalCorrelation.Dimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A one-dimensional gradient bound without spectral disintegration

We sum the two reflected profiles starting at positive time. At lags two
and above the second differences dominate the absolute autocovariances of
the gradient, even for an oblique translation. The sum telescopes to the
first slope. Positivity for the odd part bounds that slope by the variance
of the gradient itself. The first two lags are bounded by Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

/-- Summing a nonnegative sequence dominated by a discrete curvature
only costs the first slope of the bounded profile. -/
theorem sum_le_initial_drop {u c : ℕ → ℝ}
    (hb : ∃ B, ∀ i, u i ≤ B) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, 2 * c i ≤ u i + u (i+2) - 2 * u (i+1)) (N : ℕ) :
    2 * ∑ i ∈ range N, c i ≤ u 0 - u 1 := by
  have ha := seq_antitone (a := u) (fun i => by linarith only [h i, hc i]) hb
  have hs (m : ℕ) :
      2 * ∑ i ∈ range m, c i ≤ (u 0 - u 1) - (u m - u (m+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      linarith only [ih, h m]
  exact (hs N).trans (sub_le_self _ (sub_nonneg.mpr (ha (Nat.le_succ N))))

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F : Configuration S → ℝ} {n : Normal} {p : ℕ}

/-- Both mirror orientations, omitting the zero layer. -/
def Normal.profile (n : Normal) (μ : Measure (Configuration S)) (p : ℕ)
    (F : Configuration S → ℝ) (j : ℕ) : ℝ :=
  n.reflectedCov μ (((j : ℤ)+1)*p) F + n.reflectedCov μ (-(((j : ℤ)+1)*p)) F

variable [IsFiniteMeasure μ]

theorem Normal.profile_le (n : Normal) (hμ : IsReflectionPositiveState μ)
    (p : ℕ) (hF : MemLp F 2 μ) (j : ℕ) : n.profile μ p F j ≤ 2 * variance F μ := by
  rw [profile, two_mul]
  exact add_le_add (n.reflectedCov_le hμ _ hF) (n.reflectedCov_le hμ _ hF)

/-- The loss between the first two layers is bounded by the energy of a
single step, because an odd part contributes with the opposite sign. -/
theorem Slab.profile_drop (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    n.profile μ p F 0 - n.profile μ p F 1 ≤ 4 * variance (incr (p • n.v) F) μ := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  have h₀ := n.profile_le hμ p hf.memLp 0
  have h₁ := n.two_cov_le_reflected hμ (k := 2*(p : ℤ)) hA
    (fun x h => (hx _ h).trans (by omega)) hf
  have he : (2*(p : ℤ)) • n.v = p • n.v + p • n.v := by
    rw [two_mul, add_smul, natCast_zsmul]
  rw [he, add_comm (n.reflectedCov _ _ _)] at h₁
  have hv := var_incr_add hμ (p • n.v) (p • n.v) hf.memLp
  rw [var_incr_eq hμ _ hf.memLp] at hv
  have h₁' : 2 * covariance F (shift (p • n.v + p • n.v) F) μ ≤ n.profile μ p F 1 := by
    rw [Normal.profile, Nat.cast_one, one_add_one_eq_two]
    exact h₁
  linarith only [h₀, h₁', hv]

/-- Each lag from two on is controlled by the curvature at positive times. -/
theorem Slab.profile_curvature (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : |n.ht a| = 2 * (p : ℤ)) (j : ℕ) :
    2 * |covariance (incr (p • n.v) F) (shift ((j+2) • a) (incr (p • n.v) F)) μ| ≤
      n.profile μ p F j + n.profile μ p F (j+2) - 2 * n.profile μ p F (j+1) := by
  let q := ((j : ℤ)+2)*p
  have hq : 2*(p : ℤ) ≤ q := by
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have ht : |n.ht ((j+2) • a)| = 2*q := by
    rw [map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((j+2 : ℕ) : ℤ)),
      ha, Nat.cast_add, Nat.cast_ofNat]
    unfold q
    ring
  refine (hs.slide hμ _ q hq ht).trans_eq ?_
  rw [n.reflectedCov_incr hμ _ _ hs.mem, n.reflectedCov_incr hμ _ _ hs.mem]
  simp only [Normal.profile, q, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring_nf

theorem Slab.sum_abs_lag (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : |n.ht a| = 2 * (p : ℤ)) (M : ℕ) :
    (∑ j ∈ range M, |covariance (incr (p • n.v) F)
      (shift ((j+2) • a) (incr (p • n.v) F)) μ|) ≤
      2 * variance (incr (p • n.v) F) μ := by
  have h := sum_le_initial_drop (u := n.profile μ p F)
    ⟨_, n.profile_le hμ p hs.mem⟩ (fun _ => abs_nonneg _) (hs.profile_curvature hμ ha) M
  linarith only [h, hs.profile_drop hμ]

/-- Uniform gradient estimate for a finite slab. The steps of the average
and the difference may differ by any tangential displacement. -/
theorem line_gradient (hμ : IsReflectionPositiveState μ) : LineGradient μ := by
  intro n p a N F _ ha hN hs
  rw [incr_avg]
  apply var_avg_of_lag hμ a (mem_incr hμ _ hs.mem) _ hN
  intro M
  exact (hs.sum_abs_lag hμ ha M).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (variance_nonneg _ _))

end QFTInfra.LatticeMaximalCorrelation
