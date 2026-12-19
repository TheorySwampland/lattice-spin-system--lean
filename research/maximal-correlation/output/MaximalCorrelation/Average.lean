module

public import MaximalCorrelation.Shift
import Mathlib.Tactic.FieldSimp

/-!
# Averaging along lattice lines

Stationarity makes each translation a variance isometry. Convex combinations
of translations are therefore contractions for the centered second moment.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G : Configuration S → ℝ}

section Algebra
omit [MeasurableSpace S]

theorem line_comm (a b : Site) (M N : ℕ) (F : Configuration S → ℝ) :
    line a M (line b N F) = line b N (line a M F) := by
  simp only [line, shift_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => shift_comm _ _ _

theorem line_smul (a : Site) (N : ℕ) (c : ℝ) (F : Configuration S → ℝ) :
    line a N (c • F) = c • line a N F := by
  simp only [line, shift_smul, smul_sum]

theorem avg_comm (a b : Site) (M N : ℕ) (F : Configuration S → ℝ) :
    avg a M (avg b N F) = avg b N (avg a M F) := by
  simp only [avg, line_smul]
  rw [line_comm, smul_comm]

end Algebra

theorem mem_cube (hμ : IsReflectionPositiveState μ) (L N : ℕ) (hF : MemLp F 2 μ) :
    MemLp (cube L N F) 2 μ :=
  mem_avg hμ _ _ (mem_avg hμ _ _ (mem_avg hμ _ _ hF))

variable [IsFiniteMeasure μ]

/-- Expansion of the variance before dividing by the square of the line length. -/
theorem var_line_eq_sum (hμ : IsReflectionPositiveState μ) (a : Site) (N : ℕ)
    (hF : MemLp F 2 μ) :
    variance (line a N F) μ =
      ∑ i ∈ range N, ∑ j ∈ range N, covariance (shift (i • a) F) (shift (j • a) F) μ :=
  variance_sum' (fun _ _ => mem_shift hμ _ hF)

theorem var_avg_le (hμ : IsReflectionPositiveState μ) (a : Site) (N : ℕ)
    (hF : MemLp F 2 μ) : variance (avg a N F) μ ≤ variance F μ := by
  by_cases hn : N = 0
  · simp [hn, avg]
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [avg, variance_smul, var_line_eq_sum hμ a N hF]
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ∑ _ ∈ range N, ∑ _ ∈ range N, variance F μ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have h := Real.abs_le_sqrt
        (covariance_sq_le (mem_shift hμ (i • a) hF) (mem_shift hμ (j • a) hF))
      rw [var_shift hμ _ hF, var_shift hμ _ hF, Real.sqrt_mul_self (variance_nonneg _ _)] at h
      exact (le_abs_self _).trans h
    _ = variance F μ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      field_simp

theorem var_cube_le (hμ : IsReflectionPositiveState μ) (L N : ℕ) (hF : MemLp F 2 μ) :
    variance (cube L N F) μ ≤ variance F μ :=
  (var_avg_le hμ _ _ (mem_avg hμ _ _ (mem_avg hμ _ _ hF))).trans
    ((var_avg_le hμ _ _ (mem_avg hμ _ _ hF)).trans (var_avg_le hμ _ _ hF))

end QFTInfra.LatticeMaximalCorrelation
