module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Secants of a bounded reflection sequence

The index zero may denote the first allowed positive time. Convexity suffices
for the estimates, with no continuity required at the excluded time layer.
-/

@[expose] public section
namespace QFTInfra.LatticeMaximalCorrelation

/-- A tangent line at the right endpoint lies below the initial term. -/
theorem seq_secant {a : ℕ → ℝ}
    (h : ∀ n, a (n + 1) - a (n + 2) ≤ a n - a (n + 1)) (i j : ℕ) :
    ((j : ℝ) + 1) * (a (i+j) - a (i+j+1)) ≤ a i - a (i+j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_left (h (i+j)) (show 0 ≤ (j : ℝ) + 1 by positivity)
    linarith

/-- A convex sequence on the positive ray bounded above is decreasing. -/
theorem seq_antitone {a : ℕ → ℝ}
    (h : ∀ n, a (n + 1) - a (n + 2) ≤ a n - a (n + 1))
    (hb : ∃ M : ℝ, ∀ n, a n ≤ M) : Antitone a := by
  apply antitone_nat_of_succ_le
  intro i
  by_contra! hi
  obtain ⟨M, hM⟩ := hb
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - a i) / (a (i+1) - a i))
  have ht := (div_lt_iff₀ (sub_pos.mpr hi)).mp hk
  have hg (j : ℕ) : (j : ℝ) * (a (i+1) - a i) ≤ a (i+j) - a i ∧
      a (i+1) - a i ≤ a (i+j+1) - a (i+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      constructor <;> linarith [ih.1, ih.2, h (i+j)]
  linarith [(hg k).1, hM (i+k)]

/-- The rank-one reflection increment is bounded using its initial mass. -/
theorem seq_diff_bound {a : ℕ → ℝ}
    (h : ∀ n, a (n + 1) - a (n + 2) ≤ a n - a (n + 1))
    (hp : ∀ n, 0 ≤ a n) (j : ℕ) : ((j : ℝ) + 1) * (a j - a (j + 1)) ≤ a 0 := by
  have hs := seq_secant h 0 j
  rw [zero_add] at hs
  linarith [hp (j+1)]

end QFTInfra.LatticeMaximalCorrelation
