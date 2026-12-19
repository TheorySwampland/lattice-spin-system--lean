module

public import MaximalCorrelation.Average
public import MaximalCorrelation.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic growth of a block

Averaging an observable with its translate decreases variance by exactly a
quarter of the variance of the increment. Combining three such identities
controls the loss in doubling a cube. Summing the losses uses only mixing
at infinity and works equally for vanishing variance.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

/-- After subtraction of the geometric tail, the corrected sequence increases
under doubling. Its limit then bounds each of its terms. -/
theorem dyadic_of_loss {f : ℕ → ℝ} {K : ℝ} (hzero : Tendsto f atTop (𝓝 0))
    (hstep : ∀ n : ℕ, 0 < n → f n ≤ f (n + n) + K / (n : ℝ))
    {N : ℕ} (hN : 0 < N) : f N ≤ 2 * K / (N : ℝ) := by
  let b (n : ℕ) := f n - 2 * K / (n : ℝ)
  have hmono (n : ℕ) (hn : 0 < n) : b n ≤ b (n+n) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have he : 2 * K / ((n : ℝ) + n) = K / (n : ℝ) := by field_simp; ring
    dsimp only [b]
    rw [Nat.cast_add, he, mul_div_assoc]
    linarith [hstep n hn]
  have hlim : Tendsto b atTop (𝓝 0) := by
    simpa only [sub_zero] using hzero.sub
      (tendsto_natCast_atTop_atTop.const_div_atTop (2 * K))
  apply sub_nonpos.mp
  apply ge_of_tendsto_of_frequently hlim
  apply frequently_atTop.mpr
  intro m
  suffices ∃ n : ℕ, m ≤ n ∧ 0 < n ∧ b N ≤ b n by
    obtain ⟨n, hmn, -, hn⟩ := this
    exact ⟨n, hmn, hn⟩
  induction m with
  | zero => exact ⟨N, Nat.zero_le N, hN, le_rfl⟩
  | succ m ih =>
    obtain ⟨n, hmn, hn, hb⟩ := ih
    exact ⟨n+n, by omega, by omega, hb.trans (hmono n hn)⟩

variable {S : Type} {F : Configuration S → ℝ}

private theorem avg_two (a : Site) (F : Configuration S → ℝ) :
    avg a 2 F = (2 : ℝ)⁻¹ • (shift a F + F) := by
  simp [avg, line, sum_range_succ, add_comm F]

private theorem avg_double (a : Site) (N : ℕ) (F : Configuration S → ℝ) :
    avg a (N+N) F = avg (N • a) 2 (avg a N F) := by
  have hl : line a (N+N) F = line a N F + shift (N • a) (line a N F) := by
    simp only [line, sum_range_add, shift_sum, shift_shift, add_smul]
  rw [avg_two, avg, hl, avg, shift_smul, ← smul_add, smul_smul, add_comm (line a N F),
    Nat.cast_add, ← two_mul, mul_inv]

private theorem line_increment (a : Site) (N : ℕ) (F : Configuration S → ℝ) :
    line a N (incr a F) = incr (N • a) F := by
  have he := sum_range_sub (fun i : ℕ => shift (i • a) F) N
  simp only [add_smul, one_smul, zero_smul, shift_zero] at he
  simpa only [line, incr, shift_sub, shift_shift] using he

variable [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]

private theorem var_loss_two (hμ : IsReflectionPositiveState μ)
    (a : Site) (hF : MemLp F 2 μ) :
    variance F μ - variance (avg a 2 F) μ = variance (incr a F) μ / 4 := by
  have ht := mem_shift hμ a hF
  rw [avg_two, variance_smul, variance_add ht hF, incr, variance_sub ht hF,
    var_shift hμ a hF]
  ring

/-- The long increment is the length times an average of single increments. -/
theorem var_incr_nsmul_le (hμ : IsReflectionPositiveState μ)
    (a : Site) {N : ℕ} (hN : 0 < N) (hF : MemLp F 2 μ) :
    variance (incr (N • a) F) μ ≤ (N : ℝ)^2 * variance (incr a F) μ := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have he : incr (N • a) F = (N : ℝ) • avg a N (incr a F) := by
    rw [avg, smul_smul, mul_inv_cancel₀ hn, one_smul, line_increment]
  rw [he, variance_smul]
  exact mul_le_mul_of_nonneg_left (var_avg_le hμ a N (mem_incr hμ a hF)) (sq_nonneg _)

omit [MeasurableSpace S] in
private theorem cube_double (L N : ℕ) (F : Configuration S → ℝ) :
    cube L (N+N) F =
      avg (N • (L • (Normal.axis 0).v)) 2
        (avg (N • (L • (Normal.axis 1).v)) 2
          (avg (N • (L • (Normal.axis 2).v)) 2 (cube L N F))) := by
  let a := L • (Normal.axis 0).v
  let b := L • (Normal.axis 1).v
  let c := L • (Normal.axis 2).v
  change avg a (N+N) (avg b (N+N) (avg c (N+N) F)) =
    avg (N • a) 2 (avg (N • b) 2 (avg (N • c) 2 (avg a N (avg b N (avg c N F)))))
  rw [avg_double a, avg_double b, avg_double c, avg_comm a (N • b) N 2,
    avg_comm b (N • c) N 2, avg_comm a (N • c) N 2]

private theorem var_loss_three (hμ : IsReflectionPositiveState μ)
    (a b c : Site) (hF : MemLp F 2 μ) :
    variance F μ - variance (avg a 2 (avg b 2 (avg c 2 F))) μ ≤
      (variance (incr a F) μ + variance (incr b F) μ + variance (incr c F) μ) / 4 := by
  have hc := mem_avg hμ c 2 hF
  have hbc := mem_avg hμ b 2 hc
  have h₁ := var_loss_two hμ c hF
  have h₂ := var_loss_two hμ b hc
  have h₃ := var_loss_two hμ a hbc
  rw [incr_avg] at h₂
  rw [incr_avg, incr_avg] at h₃
  have hb' := var_avg_le hμ c 2 (mem_incr hμ b hF)
  have ha' := (var_avg_le hμ b 2 (mem_avg hμ c 2 (mem_incr hμ a hF))).trans
    (var_avg_le hμ c 2 (mem_incr hμ a hF))
  linarith only [h₁, h₂, h₃, hb', ha']

/-- The three gradient bounds at a single scale control the variance lost
upon doubling. No regularity at intermediate scales is required. -/
theorem cube_doubling_loss (hμ : IsReflectionPositiveState μ) {L N : ℕ}
    (hF : MemLp F 2 μ) (hN : 0 < N) {K : ℝ}
    (hgrad : ∀ i : Fin 3, variance (incr (L • (Normal.axis i).v) (cube L N F)) μ ≤
      K / (N : ℝ)^3) :
    variance (cube L N F) μ ≤ variance (cube L (N+N) F) μ + (3 * K / 4) / (N : ℝ) := by
  have hG := mem_cube hμ L N hF
  have hlong (i : Fin 3) :
      variance (incr (N • (L • (Normal.axis i).v)) (cube L N F)) μ ≤ K / (N : ℝ) := by
    refine (var_incr_nsmul_le hμ _ hN hG).trans ?_
    refine (mul_le_mul_of_nonneg_left (hgrad i) (sq_nonneg _)).trans_eq ?_
    have hn : (N : ℝ) ≠ 0 := by positivity
    field_simp
  rw [cube_double]
  have h := var_loss_three hμ (N • (L • (Normal.axis 0).v))
    (N • (L • (Normal.axis 1).v)) (N • (L • (Normal.axis 2).v)) hG
  rw [show 3 * K / 4 / (N : ℝ) = 3 * (K / (N : ℝ)) / 4 by ring]
  linarith only [h, hlong 0, hlong 1, hlong 2]

/-- Summing the dyadic losses gives a reciprocal side-length estimate for
the variance of a cube average. -/
theorem cube_variance_of_gradient (hμ : IsReflectionPositiveState μ)
    {L : ℕ} (hF : MemLp F 2 μ)
    (hzero : Tendsto (fun N : ℕ => variance (cube L N F) μ) atTop (𝓝 0))
    (hgrad : ∀ N : ℕ, 0 < N → ∀ i : Fin 3,
      variance (incr (L • (Normal.axis i).v) (cube L N F)) μ ≤
        262144 / (N : ℝ)^3 * variance F μ)
    {N : ℕ} (hN : 0 < N) :
    variance (cube L N F) μ ≤ 393216 / (N : ℝ) * variance F μ := by
  refine (dyadic_of_loss (K := 3 * (262144 * variance F μ) / 4) hzero ?_ hN).trans_eq ?_
  · intro m hm
    apply cube_doubling_loss hμ hF hm
    intro i
    rw [mul_div_right_comm]
    exact hgrad m hm i
  · ring

end QFTInfra.LatticeMaximalCorrelation
