module

public import MaximalCorrelation.Dyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Successive doubling along the three axes

The two transverse sides already averaged can have different lengths. Each
doubling enlarges the transverse area for the next step, so the three losses
have relative weights 1, 1/2 and 1/4. Only the transverse average needs to
stay in the slab of the current normal.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {S : Type} {F : Configuration S → ℝ}
variable [MeasurableSpace S] {μ : Measure (Configuration S)}

/-- If doubling a side costs at most a quarter of its length divided by
the transverse area, times a common constant, the three losses sum with
relative weights `1`, `1/2`, `1/4`. -/
theorem cube_variance_of_rectangular_loss
    {L : ℕ} {C : ℝ}
    (hzero : Tendsto (fun N : ℕ => variance (cube L N F) μ) atTop (𝓝 0))
    (hloss : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ M P N : ℕ, 0 < M → 0 < P → 0 < N →
        let G := avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F)
        let a := L • (Normal.axis i).v
        variance (avg a N G) μ - variance (avg a (N+N) G) μ ≤
          C * (N : ℝ) / ((M : ℝ) * P) / 4)
    {N : ℕ} (hN : 0 < N) :
    variance (cube L N F) μ ≤ 7 / 8 * C / (N : ℝ) := by
  let e (i : Fin 3) := L • (Normal.axis i).v
  refine (dyadic_of_loss (K := 7 / 16 * C) hzero ?_ hN).trans_eq ?_
  · intro n hn
    have hstep (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
        (M P : ℕ) (hM : 0 < M) (hP : 0 < P) :
        variance (avg (e i) n (avg (e j) M (avg (e k) P F))) μ -
          variance (avg (e i) (n+n) (avg (e j) M (avg (e k) P F))) μ ≤
          C * (n : ℝ) / ((M : ℝ) * P) / 4 :=
      hloss i j k hij hik hjk M P n hM hP hn
    have hd : 0 < n+n := by omega
    have h₀ := hstep 0 1 2 (by decide) (by decide) (by decide) n n hn hn
    have h₁ := hstep 1 0 2 (by decide) (by decide) (by decide) (n+n) n hd hn
    have h₂ := hstep 2 0 1 (by decide) (by decide) (by decide) (n+n) (n+n) hd hd
    rw [avg_comm (e 1) (e 0) n, avg_comm (e 1) (e 0) (n+n)] at h₁
    rw [avg_comm (e 2) (e 0) n, avg_comm (e 2) (e 1) n,
      avg_comm (e 2) (e 0) (n+n), avg_comm (e 2) (e 1) (n+n)] at h₂
    have hs := add_le_add (add_le_add h₀ h₁) h₂
    rw [sub_add_sub_cancel, sub_add_sub_cancel, Nat.cast_add] at hs
    rw [add_comm (variance _ _), ← sub_le_iff_le_add]
    refine hs.trans_eq ?_
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · ring

end QFTInfra.LatticeMaximalCorrelation
