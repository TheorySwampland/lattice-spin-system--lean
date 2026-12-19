module

public import MaximalCorrelation.Average
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp

/-!
# Decay of the variance of a box average

In a row of the covariance matrix of a line, each unsigned lag occurs at
most twice. The mixing assumption implies that the Cesàro mean of the
absolute covariances at those lags tends to zero. The two remaining averages
are contractions.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

/-- Each lag occurs at most twice in an individual row. -/
theorem sum_lag_row_le {q : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hs : ∀ i j, q i j = q j i) (hq : ∀ i j, i ≤ j → q i j ≤ b (j - i))
    {N i : ℕ} (hi : i ∈ range N) :
    ∑ j ∈ range N, q i j ≤ 2 * ∑ k ∈ range N, b k := by
  have hi' := mem_range.mp hi
  rw [two_mul, ← sum_filter_add_sum_filter_not (range N) (fun j => i ≤ j)]
  apply add_le_add
  · let t := (range N).filter (fun j => i ≤ j)
    have hin : Set.InjOn (fun j => j - i) ↑t := by
      intro j hj k hk he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp only at he
      omega
    have hsub : t.image (fun j => j - i) ⊆ range N := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr ((Nat.sub_le j i).trans_lt (mem_range.mp (mem_filter.mp hj).1))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hb k)
    rw [sum_image hin]
    exact sum_le_sum fun j hj => hq i j (mem_filter.mp hj).2
  · let t := (range N).filter (fun j => ¬ i ≤ j)
    have hin : Set.InjOn (fun j => i - j) ↑t := by
      intro j hj k hk he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp only at he
      omega
    have hsub : t.image (fun j => i - j) ⊆ range N := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr ((Nat.sub_le i j).trans_lt hi')
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hb k)
    rw [sum_image hin]
    refine sum_le_sum fun j hj => ?_
    rw [hs i j]
    exact hq j i (le_of_not_ge (mem_filter.mp hj).2)

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {A : Set Site} {F G : Configuration S → ℝ}

theorem cov_nsmul_sub (hμ : IsReflectionPositiveState μ) (a : Site)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) {i j : ℕ} (hij : i ≤ j) :
    covariance (shift (i • a) F) (shift (j • a) G) μ =
      covariance F (shift ((j - i) • a) G) μ := by
  have he : j • a = i • a + (j - i) • a := by
    rw [← add_smul, Nat.add_sub_of_le hij]
  rw [he, ← shift_shift, cov_shift hμ _ hF (mem_shift hμ _ hG)]

theorem var_line_le_lag [IsFiniteMeasure μ] (hμ : IsReflectionPositiveState μ) (a : Site)
    (N : ℕ) (hF : MemLp F 2 μ) :
    variance (line a N F) μ ≤
      (N : ℝ) * (2 * ∑ k ∈ range N, |covariance F (shift (k • a) F) μ|) := by
  rw [var_line_eq_sum hμ a N hF, ← nsmul_eq_mul, ← card_range (n := N), ← sum_const, card_range]
  refine sum_le_sum fun i hi => sum_lag_row_le
    (q := fun i j => covariance (shift (i • a) F) (shift (j • a) F) μ)
    (b := fun k => |covariance F (shift (k • a) F) μ|) (fun _ => abs_nonneg _)
    (fun _ _ => covariance_comm _ _) (fun j k hjk => ?_) hi
  exact (cov_nsmul_sub hμ a hF hF hjk).le.trans (le_abs_self _)

theorem var_avg_le_cesaro [IsFiniteMeasure μ] (hμ : IsReflectionPositiveState μ) (a : Site)
    (N : ℕ) (hF : MemLp F 2 μ) :
    variance (avg a N F) μ ≤
      2 * ((N : ℝ)⁻¹ * ∑ k ∈ range N, |covariance F (shift (k • a) F) μ|) := by
  rw [avg, variance_smul]
  refine (mul_le_mul_of_nonneg_left (var_line_le_lag hμ a N hF) (sq_nonneg _)).trans_eq ?_
  by_cases hn : (N : ℝ) = 0
  · simp [hn]
  field_simp

theorem tendsto_nsmul_cofinite {a : Site} (ha : a ≠ 0) :
    Tendsto (fun k : ℕ => k • a) atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  apply Function.Injective.tendsto_cofinite
  intro i j he
  have h : (i : ℤ) • a = (j : ℤ) • a := by
    simpa only [natCast_zsmul] using he
  exact_mod_cast (smul_left_injective ℤ ha h)

variable [IsProbabilityMeasure μ]

theorem avg_tendsto (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hF : IsLocalL2 μ A F) {a : Site} (ha : a ≠ 0) :
    Tendsto (fun N : ℕ => variance (avg a N F) μ) atTop (𝓝 0) := by
  have hc : Tendsto (fun k : ℕ => covariance F (shift (k • a) F) μ) atTop (𝓝 0) :=
    (hμ.mixing A A hA hA F F hF hF).comp (tendsto_nsmul_cofinite ha)
  have hm := hc.abs.cesaro.const_mul 2
  rw [abs_zero, mul_zero] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => variance_nonneg _ _) (fun N => var_avg_le_cesaro hμ a N hF.memLp)

/-- Mixing kills the long-scale limit on every fixed nonzero sublattice. -/
theorem cube_tendsto (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hF : IsLocalL2 μ A F) {L : ℕ} (hL : 0 < L) :
    Tendsto (fun N : ℕ => variance (cube L N F) μ) atTop (𝓝 0) := by
  have ha : L • (Pi.single (2 : Fin 3) 1 : Site) ≠ 0 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    simp at h
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (avg_tendsto hμ hA hF ha) (fun _ => variance_nonneg _ _) ?_
  intro N
  exact (var_avg_le hμ _ _ (mem_avg hμ _ _ (mem_avg hμ _ _ hF.memLp))).trans
    (var_avg_le hμ _ _ (mem_avg hμ _ _ hF.memLp))

end QFTInfra.LatticeMaximalCorrelation
