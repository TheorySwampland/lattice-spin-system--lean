module

public import MaximalCorrelation.Shift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Variance of finite differences
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G : Configuration S → ℝ}

theorem var_incr_neg (hμ : IsReflectionPositiveState μ) (a : Site) (hF : MemLp F 2 μ) :
    variance (incr (-a) F) μ = variance (incr a F) μ := by
  rw [← var_shift hμ a (mem_incr hμ (-a) hF), incr, shift_sub, shift_shift,
    add_neg_cancel, shift_zero, ← neg_sub (shift a F) F, variance_neg, incr]

variable [IsFiniteMeasure μ]

theorem var_add_le (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    variance (F + G) μ ≤ 2 * (variance F μ + variance G μ) := by
  have h := variance_nonneg (F - G) μ
  rw [variance_sub hF hG] at h
  rw [variance_add hF hG]
  linarith

theorem var_sub_le (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    variance (F - G) μ ≤ 2 * (variance F μ + variance G μ) := by
  rw [sub_eq_add_neg]
  simpa only [variance_neg] using var_add_le hF hG.neg

theorem var_incr_le (hμ : IsReflectionPositiveState μ) (a : Site) (hF : MemLp F 2 μ) :
    variance (incr a F) μ ≤ 4 * variance F μ := by
  have h := var_sub_le (mem_shift hμ a hF) hF
  rw [var_shift hμ _ hF] at h
  unfold incr
  linarith

theorem var_incr_eq (hμ : IsReflectionPositiveState μ) (a : Site) (hF : MemLp F 2 μ) :
    variance (incr a F) μ = 2 * (variance F μ - covariance F (shift a F) μ) := by
  rw [incr, variance_sub (mem_shift hμ a hF) hF, var_shift hμ _ hF, covariance_comm]
  ring

theorem var_incr_add (hμ : IsReflectionPositiveState μ) (a b : Site) (hF : MemLp F 2 μ) :
    variance (incr (a + b) F) μ ≤ 2 * (variance (incr a F) μ + variance (incr b F) μ) := by
  have h := var_add_le (mem_incr hμ a hF) (mem_shift hμ a (mem_incr hμ b hF))
  rw [var_shift hμ a (mem_incr hμ b hF)] at h
  rw [show incr (a + b) F = incr a F + shift a (incr b F) by
    simp only [incr, shift_sub, shift_shift]
    abel]
  exact h

end QFTInfra.LatticeMaximalCorrelation
