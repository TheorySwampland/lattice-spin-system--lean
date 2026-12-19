module

public import MaximalCorrelation.MirrorComparison
public import MaximalCorrelation.ImprovedVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance induction with quadratic displacement error

For a target distance `d` choose `b = d / 6` (integer division) and average
over `N = b / L + 1` points per axis. The transverse error consumes less
than three tenths of the target. Using the exact distance for the induction
also avoids rounding the target distance to a geometric progression.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

private theorem quadratic_budget {A V N L b D : ℝ}
    (ha : 0 ≤ A) (hv : 0 ≤ V) (hn : 0 < N) (hl : 0 < L) (hb : 0 < b) (hd : 0 < D)
    (hsmall : 100 * L ≤ b) (hup : L*N ≤ b+L) (hdown : D ≤ 6*(L*N))
    (hmain : 60 * L * A ≤ 7 * V) :
    A/N + (N^2 - 1) / 6 * (L^2 * (29/100 / b^2 * (V/b))) ≤ V/D := by
  have h₁ : A/N ≤ 7/10 * (V/D) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hdown ha,
      mul_le_mul_of_nonneg_right hmain hn.le]
  have h₂ : L*N ≤ 101/100 * b := by linarith only [hsmall, hup]
  have h₃ : D ≤ 606/100 * b := by linarith only [h₂, hdown]
  have h₄ := mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2) h₃ hd.le
    (by positivity : 0 ≤ (101/100 * b)^2)
  have h₅ : (N^2 - 1) / 6 * (L^2 * (29/100 / b^2 * (V/b))) ≤ 3/10 * (V/D) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₄ hv,
      show 0 ≤ L ^ 2 * V * D by positivity, show 0 ≤ b ^ 3 * V by positivity]
  linarith only [h₁, h₅]

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ] {r L : ℕ}

/-- A cube variance constant `A` gives a correlation constant `C` as soon as
`240 * A ≤ 7 * C` and the rounding margin fits. -/
theorem axial_induction (hμ : IsReflectionPositiveState μ) (hL : L = 4 * (r+1))
    {A C : ℝ} (ha : 0 ≤ A) (hc : 2400 ≤ C) (hcost : 240 * A ≤ 7 * C)
    (hvar : ∀ N : ℕ, 0 < N → ∀ F : Configuration S → ℝ,
      IsLocalL2 μ (Metric.closedBall 0 r) F →
      variance (cube L N F) μ ≤ A / (N : ℝ) * variance F μ)
    (d : ℕ) (hd : 0 < d) : AxialBound μ r d (C * (1 + (r : ℝ)) / d) := by
  have hC : 0 < C := by linarith
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases he : (d : ℝ) ≤ C * (1 + (r : ℝ))
    · exact AxialBound.of_one hμ ((one_le_div (by positivity)).mpr he)
    let b := d / 6
    let N := b / L + 1
    have hlarge : 2400 * (1+r) < d := by
      have h := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 1 + r by positivity)
      exact_mod_cast h.trans_lt (lt_of_not_ge he)
    have hL' : 0 < L := by omega
    have hsmall : 100 * L ≤ b := by unfold b; omega
    have hb : 0 < b := by omega
    have hN : 0 < N := Nat.succ_pos _
    have hdc : 6*b ≤ d := by unfold b; omega
    have hh : 2*r ≤ b := by omega
    have hl : L * (N-1) ≤ b := by
      dsimp only [N, Nat.add_sub_cancel]
      exact Nat.mul_div_le _ _
    have hup : L*N ≤ b+L := by
      rw [show L*N = L*(N-1) + L by rw [← Nat.mul_succ, show (N-1).succ = N by omega]]
      omega
    have hlo : d ≤ 6 * (L*N) := by
      have h : b < L*N := by
        unfold N
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hL').mp (by omega)
      unfold b at h
      omega
    have hM := (ih b (by omega) hb).atDistance hμ hh (by positivity)
    have hmain : 60 * (L : ℝ) * A ≤ 7 * (C * (1 + (r : ℝ))) := by
      rw [hL]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hcost (show (0 : ℝ) ≤ 1 + r by positivity)]
    have hbudget := quadratic_budget ha (show 0 ≤ C * (1 + (r : ℝ)) by positivity)
      (show (0 : ℝ) < N by positivity) (show (0 : ℝ) < L by positivity)
      (show (0 : ℝ) < b by positivity) (show (0 : ℝ) < d by positivity)
      (by exact_mod_cast hsmall) (by exact_mod_cast hup) (by exact_mod_cast hlo) hmain
    intro i F hF
    have herr := mirror_le_cube hμ (by positivity) hh hdc hM hF i hN (hl.trans (by omega))
    refine (herr.trans (add_le_add_left (hvar N hN F hF) _)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hbudget (variance_nonneg F μ))
    ring

/-- Extend the bound from each single axial level to arbitrary pairs. -/
theorem equal_radius_of_cube {A C : ℝ} (ha : 0 ≤ A) (hc : 2400 ≤ C)
    (hcost : 240 * A ≤ 7 * C)
    (hvar : ∀ {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
      [IsProbabilityMeasure μ], IsReflectionPositiveState μ → ∀ r N : ℕ, 0 < N →
      ∀ F : Configuration S → ℝ, IsLocalL2 μ (Metric.closedBall 0 r) F →
      variance (cube (4*(r+1)) N F) μ ≤ A / (N : ℝ) * variance F μ) :
    EqualRadiusBound C := by
  intro S _ μ _ hμ x y r hd F H hF hH
  have hC : 0 < C := by linarith
  obtain ⟨i, hi⟩ := exists_dist_eq_coord x y
  let d := (x i - y i).natAbs
  have he : dist x y = (d : ℝ) := by
    rw [hi, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hd' : 0 < d := by rw [he] at hd; exact_mod_cast hd
  by_cases hr : 2*r ≤ d
  · have h := axial_induction hμ (r := r) (L := 4*(r+1)) rfl ha hc hcost
      (hvar hμ r) d hd'
    rw [he]
    exact h.atDistance hμ hr (by positivity) x y he.ge F H hF hH
  · refine (Real.abs_le_sqrt (covariance_sq_le hF.memLp hH.memLp)).trans ?_
    apply le_mul_of_one_le_left (Real.sqrt_nonneg _)
    rw [one_le_div hd, he]
    have ht : (d : ℝ) ≤ 2 * r := by exact_mod_cast (show d ≤ 2*r by omega)
    linarith [mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 1 + r by positivity),
      Nat.cast_nonneg (α := ℝ) r]

theorem improved_equal_radius : EqualRadiusBound 7680 := by
  apply equal_radius_of_cube (A := 224) (by norm_num) (by norm_num) (by norm_num)
  intro S _ μ _ hμ r N hN F hF
  exact improved_cube_variance hμ rfl hN hF

end QFTInfra.LatticeMaximalCorrelation
