module

public import MaximalCorrelation.EvenComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-box induction at integer distances

Use a previous distance one sixth as large and the largest transverse
length for which the mean longitudinal lag fits. The numerical argument
includes both integer roundings, the transverse curvature and the two parity costs.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

private theorem long_scale_budget {R N b D : ℝ}
    (hr : 0 < R) (hn : 6 ≤ N) (hb : 50 ≤ b) (hd : 0 < D) (hrnd : D ≤ 6*b+5)
    (hu : 4*R*(32*N+1) ≤ 3*D) (hl : 3*D ≤ 4*R*(32*N+33)) :
    101/20 / N + (N^2 - 1) / 6 * ((4*R)^2 * (29/100 / b^2 * (300*R/b))) +
      16*(R/D) ≤ 300*R/D := by
  have hn' : 0 < N := by linarith
  have hb' : 0 < b := by linarith
  have h₁ : 101/20 / N ≤ 253 * (R/D) := by
    field_simp
    linarith only [hl, hr, mul_le_mul_of_nonneg_left hn hr.le]
  have h₂ : D ≤ 61/10*b := by linarith
  have h₃ : 4*R*N ≤ 183/320*b := by linarith only [hu, h₂, hr]
  have h₄ := mul_le_mul (pow_le_pow_left₀ (by positivity) h₃ 2) h₂ hd.le
    (by positivity : 0 ≤ (183/320*b)^2)
  have h₅ : (N^2-1)/6 * ((4*R)^2 * (29/100 / b^2 * (300*R/b))) ≤ 29 * (R/D) := by
    field_simp
    linarith only [h₄, show 0 ≤ R^2*D by positivity, show 0 ≤ b^3 by positivity]
  rw [mul_div_assoc 300 R D]
  linarith only [h₁, h₅, show 0 ≤ R / D by positivity]

private theorem long_parameters {d r : ℕ} (hd : 300 * (1+r) < d) :
    let L := 4 * (r+1)
    let b := d / 6
    let N := (3*d - L)/(32*L)
    6 ≤ N ∧ L*N ≤ 2*b ∧ L * (32*N+1) ≤ 3*d ∧ 3*d ≤ L * (32*N+33) := by
  intro L b N
  have hl : 0 < L := by unfold L; omega
  have h₁ : 6 ≤ N := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 32*L)).mpr
    unfold L
    omega
  have h₂ : 32*L*N ≤ 3*d-L := Nat.mul_div_le _ _
  have h₃ : 3*d-L < (N+1)*(32*L) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  rw [mul_assoc] at h₂
  rw [show (N+1)*(32*L) = 32*(L*N)+32*L by ring] at h₃
  rw [show L*(32*N+1) = 32*(L*N)+L by ring, show L*(32*N+33) = 32*(L*N)+33*L by ring]
  have h₄ : L ≤ 3*d := by unfold L; omega
  unfold b
  omega

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ]

theorem long_axial_bound (hμ : IsReflectionPositiveState μ) (r d : ℕ) (hd : 0 < d) :
    AxialBound μ r d (300 * (1 + (r : ℝ)) / d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases he : (d : ℝ) ≤ 300 * (1 + (r : ℝ))
    · exact AxialBound.of_one hμ ((one_le_div (by positivity)).mpr he)
    have hlarge : 300 * (1+r) < d := by exact_mod_cast (lt_of_not_ge he)
    let L := 4 * (r+1)
    let b := d / 6
    let N := (3*d - L)/(32*L)
    have hb : 50 ≤ b := by unfold b; omega
    have hr : 2*r ≤ b := by unfold b; omega
    have hl : 6*b ≤ d := by unfold b; omega
    have hgap : d ≤ 6*b+5 := by unfold b; omega
    have hM := (ih b (by omega) (by omega)).atDistance hμ hr (by positivity)
    obtain ⟨hN, hu, hc, hround⟩ := long_parameters hlarge
    have hL : (L : ℝ) = 4*(1+(r : ℝ)) := by unfold L; push_cast; ring
    have hbudget := long_scale_budget (show 0 < 1+(r : ℝ) by positivity)
      (show (6 : ℝ) ≤ N by exact_mod_cast hN) (show (50 : ℝ) ≤ b by exact_mod_cast hb)
      (show (0 : ℝ) < d by positivity) (by exact_mod_cast hgap)
      (by rw [← hL]; exact_mod_cast hc) (by rw [← hL]; exact_mod_cast hround)
    rw [← hL] at hbudget
    intro i F hF
    exact (parity_comparison hμ (by positivity) hr hl hM (L := L) rfl hN hu hc (by omega) i F hF).trans
      (mul_le_mul_of_nonneg_right hbudget (variance_nonneg _ _))

theorem long_equal_radius : EqualRadiusBound 300 := by
  intro S _ μ _ hμ x y r hd F H hF hH
  obtain ⟨i, hi⟩ := exists_dist_eq_coord x y
  let d := (x i - y i).natAbs
  have he : dist x y = (d : ℝ) := by
    rw [hi, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hd' : 0 < d := by rw [he] at hd; exact_mod_cast hd
  by_cases hr : 2*r ≤ d
  · rw [he]
    exact (long_axial_bound hμ r d hd').atDistance hμ hr (by positivity) x y he.ge F H hF hH
  · refine (Real.abs_le_sqrt (covariance_sq_le hF.memLp hH.memLp)).trans ?_
    apply le_mul_of_one_le_left (Real.sqrt_nonneg _)
    rw [one_le_div hd, he]
    have ht : (d : ℝ) ≤ 2*r := by exact_mod_cast (show d ≤ 2*r by omega)
    linarith [Nat.cast_nonneg (α := ℝ) r]

end QFTInfra.LatticeMaximalCorrelation
