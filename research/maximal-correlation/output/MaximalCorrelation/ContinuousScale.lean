module

public import MaximalCorrelation.Incremental
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extending a cube by one lattice spacing

One side at a time is extended by a single step. The transverse areas are
`n²`, `n(n+1)` and `(n+1)²`. Relative to the difference of reciprocals, their
combined cost is `3 / 4 + 1 / (4n(n+1))`.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

private theorem three_area_loss {x u : ℝ} (hx : 100 ≤ x) (hu : 0 ≤ u) :
    u / (4*x*x) + u / (4*(x+1)*x) + u / (4*(x+1)*(x+1)) ≤
      751 / 1000 * u / x - 751 / 1000 * u / (x+1) := by
  have hp : 0 < x := by linarith
  have hq : 0 ≤ x * (x+1) - 250 := by nlinarith
  apply sub_nonneg.mp
  calc
    (0 : ℝ) ≤ u * (x * (x+1) - 250) / (1000 * x^2 * (x+1)^2) :=
      div_nonneg (mul_nonneg hu hq) (by positivity)
    _ = _ := by field_simp; ring

private theorem reciprocal_tail {f : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hzero : Tendsto f atTop (𝓝 0))
    (hstep : ∀ n : ℕ, N ≤ n → f n - f (n+1) ≤ C / n - C / ((n : ℝ)+1)) :
    f N ≤ C / N := by
  have hlim : Tendsto (fun n : ℕ => f n - C / n) atTop (𝓝 0) := by
    simpa only [sub_zero] using hzero.sub
      (tendsto_natCast_atTop_atTop.const_div_atTop C)
  apply sub_nonpos.mp
  apply ge_of_tendsto hlim
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [Nat.cast_succ]
    linarith only [ih, hstep n hn]

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {F : Configuration S → ℝ}
  (hμ : IsReflectionPositiveState μ) {L : ℕ} {K : ℝ} (hF : MemLp F 2 μ)
  (hzero : Tendsto (fun N : ℕ => variance (cube L N F) μ) atTop (𝓝 0))
  (htrans : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ M P : ℕ, 0 < M → 0 < P →
      variance (incr (L • (Normal.axis i).v)
        (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
        K / ((M : ℝ) * P) * variance F μ)
  (hstep : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ M P n : ℕ, 0 < M → 0 < P →
      let G := avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F)
      let a := L • (Normal.axis i).v
      variance (incr ((n+2) • a) G) μ - variance (incr ((n+1) • a) G) μ ≤
        3 / 2 * variance (incr a G) μ)

include hμ hF htrans hstep in
/-- With the two transverse lengths fixed, extending the axial average
from `n` to `m` costs at most a constant times the extension divided by
the transverse area. -/
theorem axis_variance_growth (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M P n m : ℕ) (hM : 0 < M) (hP : 0 < P) (hn : 0 < n) (hnm : n ≤ m) :
    let G := avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F)
    let a := L • (Normal.axis i).v
    variance (avg a n G) μ - variance (avg a m G) μ ≤
      ((m : ℝ) - n) * K * variance F μ / (4 * (M : ℝ) * P) := by
  have hG := mem_avg hμ (L • (Normal.axis j).v) M
    (mem_avg hμ (L • (Normal.axis k).v) P hF)
  have h := var_avg_loss_of_step hμ (L • (Normal.axis i).v) hG
    (fun t => hstep i j k hij hik hjk M P t hM hP) hn hnm
  have hd : 0 ≤ (m : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hnm)
  refine h.trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (htrans i j k hij hik hjk M P hM hP) hd)
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  ring

include hμ hF hzero htrans hstep in
/-- Taking all integer lengths in succession gives a coefficient within
`1/1000` of the limiting area coefficient `3/4`. -/
theorem cube_variance_continuous (hK : 0 ≤ K) {N : ℕ} (hN : 100 ≤ N) :
    variance (cube L N F) μ ≤ (751 / 1000 * K) / (N : ℝ) * variance F μ := by
  let e (i : Fin 3) := L • (Normal.axis i).v
  refine (reciprocal_tail (C := 751 / 1000 * (K * variance F μ)) (N := N)
    hzero ?_).trans_eq ?_
  · intro n hn
    have hn' : 0 < n := by omega
    have hd : 0 < n+1 := by omega
    have h := axis_variance_growth hμ hF htrans hstep
    have h₀ := h 0 1 2 (by decide) (by decide) (by decide) n n n (n+1)
      hn' hn' hn' (Nat.le_succ n)
    have h₁ := h 1 0 2 (by decide) (by decide) (by decide) (n+1) n n (n+1)
      hd hn' hn' (Nat.le_succ n)
    have h₂ := h 2 0 1 (by decide) (by decide) (by decide) (n+1) (n+1) n (n+1)
      hd hd hn' (Nat.le_succ n)
    dsimp only at h₀ h₁ h₂
    rw [avg_comm (e 1) (e 0) n, avg_comm (e 1) (e 0) (n+1)] at h₁
    rw [avg_comm (e 2) (e 0) n, avg_comm (e 2) (e 1) n,
      avg_comm (e 2) (e 0) (n+1), avg_comm (e 2) (e 1) (n+1)] at h₂
    have hs := add_le_add (add_le_add h₀ h₁) h₂
    simp only [e, sub_add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
      one_mul] at hs
    exact hs.trans (three_area_loss (by exact_mod_cast hN.trans hn)
      (mul_nonneg hK (variance_nonneg F μ)))
  · ring

end QFTInfra.LatticeMaximalCorrelation
