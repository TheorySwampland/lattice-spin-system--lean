module

public import MaximalCorrelation.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First and second differences of the transfer pairing

The second difference of a diagonal pairing is itself a diagonal pairing,
so it is both decreasing and convex. Averaging the first difference on a
centered interval and the second difference on a square of lags then gives
the denominators `2 * j + 1` and `(j + 1)^2`. Neither comparison uses a
spectral density or any regularity at the boundary of a half-space.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation.Normal

open MeasureTheory ProbabilityTheory Finset

private def dropSeq (f : ℕ → ℝ) (i : ℕ) : ℝ := f i - f (i + 1)

private theorem sum_dropSeq (f : ℕ → ℝ) (j t : ℕ) :
    (∑ i ∈ range t, dropSeq f (j + i)) = f j - f (j + t) := by
  simpa only [dropSeq, Nat.add_assoc, Nat.add_zero] using
    sum_range_sub' (fun i => f (j + i)) t

private theorem sum_dropSeq_twice (f : ℕ → ℝ) (j t : ℕ) :
    (∑ i ∈ range t, ∑ l ∈ range t, dropSeq (dropSeq f) (j + i + l)) =
      f j - 2 * f (j + t) + f (j + 2 * t) := by
  simp_rw [sum_dropSeq (dropSeq f)]
  rw [sum_sub_distrib, sum_dropSeq f]
  have h (i : ℕ) : j + i + t = j + t + i := by omega
  simp_rw [h]
  rw [sum_dropSeq f, show j + t + t = j + 2 * t by omega]
  ring

private theorem seq_midpoint {f : ℕ → ℝ} (hc : Antitone (dropSeq f))
    {i l j : ℕ} (h : i + l = 2 * j) : 2 * f j ≤ f i + f l := by
  have aux (a b : ℕ) (hle : a ≤ j) (hs : a + b = 2 * j) : 2 * f j ≤ f a + f b := by
    have ht : (∑ m ∈ range (j - a), dropSeq f (j + m)) ≤
        ∑ m ∈ range (j - a), dropSeq f (a + m) :=
      sum_le_sum fun m _ => hc (Nat.add_le_add_right hle m)
    rw [sum_dropSeq, sum_dropSeq, show j + (j - a) = b by omega,
      show a + (j - a) = j by omega] at ht
    linarith only [ht]
  by_cases hi : i ≤ j
  · exact aux i l hi h
  · rw [add_comm]
    exact aux l i (by omega) (by omega)

/-- The two ends of the interval contribute at least twice its center. -/
private theorem seq_interval_mean {f : ℕ → ℝ} (hc : Antitone (dropSeq f)) (j : ℕ) :
    (2 * (j : ℝ) + 1) * f j ≤ ∑ i ∈ range (2 * j + 1), f i := by
  have h : (∑ _i ∈ range (2 * j + 1), 2 * f j) ≤
      ∑ i ∈ range (2 * j + 1), (f i + f (2 * j + 1 - 1 - i)) := by
    apply sum_le_sum
    intro i hi
    exact seq_midpoint hc (by have := mem_range.mp hi; omega)
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_range_reflect] at h
  push_cast at h
  linarith only [h]

/-- Reflection of both indices through the square's center pairs lags
whose sum is twice the central lag. -/
private theorem seq_square_mean {f : ℕ → ℝ} (hc : Antitone (dropSeq f)) (j : ℕ) :
    ((j : ℝ) + 1)^2 * f j ≤ ∑ i ∈ range (j + 1), ∑ l ∈ range (j + 1), f (i + l) := by
  let t := j + 1
  have hr : (∑ i ∈ range t, ∑ l ∈ range t, f (t - 1 - i + (t - 1 - l))) =
      ∑ i ∈ range t, ∑ l ∈ range t, f (i + l) := by
    calc
      _ = ∑ i ∈ range t, ∑ l ∈ range t, f (t - 1 - i + l) :=
        sum_congr rfl fun i _ => sum_range_reflect (fun l => f (t - 1 - i + l)) t
      _ = _ := sum_range_reflect (fun i => ∑ l ∈ range t, f (i + l)) t
  have h : (∑ _i ∈ range t, ∑ _l ∈ range t, 2 * f j) ≤
      ∑ i ∈ range t, ∑ l ∈ range t, (f (i + l) + f (t - 1 - i + (t - 1 - l))) := by
    refine sum_le_sum fun i hi => sum_le_sum fun l hl => ?_
    have := mem_range.mp hi
    have := mem_range.mp hl
    exact seq_midpoint hc (by omega)
  simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at h
  rw [hr] at h
  simp only [t, Nat.cast_succ] at h
  linarith only [h]

private theorem seq_first_bound {f : ℕ → ℝ} (hp : ∀ i, 0 ≤ f i)
    (hc : Antitone (dropSeq (dropSeq f))) (j : ℕ) :
    (2 * (j : ℝ) + 1) * (f j - f (j + 1)) ≤ f 0 := by
  have h := seq_interval_mean hc j
  unfold dropSeq at h
  rw [sum_range_sub'] at h
  exact h.trans (sub_le_self _ (hp _))

private theorem seq_second_bound {f : ℕ → ℝ} (hp : ∀ i, 0 ≤ f i) (hm : Antitone f)
    (hc : Antitone (dropSeq (dropSeq (dropSeq f)))) (j : ℕ) :
    ((j : ℝ) + 1)^2 * (f j - 2 * f (j + 1) + f (j + 2)) ≤ f 0 := by
  have h := seq_square_mean hc j
  have hs := sum_dropSeq_twice f 0 (j + 1)
  simp only [zero_add] at hs
  rw [hs] at h
  have ht := hm (show j + 1 ≤ 2 * (j + 1) by omega)
  simp only [dropSeq] at h
  linarith only [h, ht, hp (j + 1)]

private theorem abs_le_of_scaled_sq {p q a b c t : ℝ} (ht : 0 < t)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ha' : t * a ≤ p) (hb' : t * b ≤ q)
    (hc : c ^ 2 ≤ a * b) : |c| ≤ Real.sqrt (p * q) / t := by
  apply (le_div_iff₀ ht).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  rw [mul_comm, pow_two, mul_mul_mul_comm]
  exact mul_le_mul ha' hb' (mul_nonneg ht.le hb) hp

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {A B : Set Site} {k : ℤ} {F G : Configuration S → ℝ}

/-- The curvature sequence is the diagonal pairing of the observable increment.
Both monotonicity and convexity can therefore be applied a second time. -/
private theorem pair_drop_properties (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) :
    Antitone (dropSeq (dropSeq (n.pair μ k F F))) ∧
    Antitone (dropSeq (dropSeq (dropSeq (n.pair μ k F F)))) := by
  let u : Site → Site := fun x => n.v + x
  have hT : IsLocalL2 μ (u '' A) (F ∘ translate n.v) :=
    hF.pullback (θ := u) (hμ.stationary n.v)
  have hs : u '' A ⊆ {x | k ≤ n.ht x} := by
    rintro _ ⟨x, hx, rfl⟩
    change k ≤ n.ht (n.v + x)
    rw [map_add, n.ht_v]
    exact (hAs hx : k ≤ n.ht x).trans (le_add_of_nonneg_left (by decide))
  have hU := (hF.mono Set.subset_union_left).sub (hT.mono Set.subset_union_right)
  have he : dropSeq (dropSeq (n.pair μ k F F)) =
      n.pair μ k (F - F ∘ translate n.v) (F - F ∘ translate n.v) := by
    funext j
    rw [n.pair_sub_self hμ k hF.memLp hT.memLp, n.pair_translate_right,
      n.pair_translate_left hμ k hF.memLp hF.memLp,
      n.pair_translate_right, n.pair_translate_left hμ k hF.memLp hF.memLp]
    rfl
  rw [he]
  exact ⟨n.pair_antitone hμ (hA.union (hA.image u)) (Set.union_subset hAs hs) hU,
    antitone_nat_of_succ_le (n.pair_convex hμ (hA.union (hA.image u))
      (Set.union_subset hAs hs) hU)⟩

/-- Centering the first difference in an interval improves the denominator
from `j + 1` to `2 * j + 1`. -/
theorem pair_diff_le_sharp (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (j : ℕ) :
    |n.pair μ k F G j - n.pair μ k F G (j + 1)| ≤
      Real.sqrt (n.pair μ k F F 0 * n.pair μ k G G 0) / (2 * (j : ℝ) + 1) :=
  abs_le_of_scaled_sq (by positivity) (n.pair_nonneg hμ hA hAs hF 0)
    (sub_nonneg.mpr (n.pair_antitone hμ hB hBs hG (Nat.le_succ j)))
    (seq_first_bound (n.pair_nonneg hμ hA hAs hF) (n.pair_drop_properties hμ hA hAs hF).1 j)
    (seq_first_bound (n.pair_nonneg hμ hB hBs hG) (n.pair_drop_properties hμ hB hBs hG).1 j)
    (n.pair_diff_sq_le hμ hA hAs hB hBs hF hG j)

/-- Polarization of the reflected square of the increment. -/
theorem pair_second_diff_sq_le (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (j : ℕ) :
    (n.pair μ k F G j - 2 * n.pair μ k F G (j + 1) + n.pair μ k F G (j + 2)) ^ 2 ≤
      (n.pair μ k F F j - 2 * n.pair μ k F F (j + 1) + n.pair μ k F F (j + 2)) *
      (n.pair μ k G G j - 2 * n.pair μ k G G (j + 1) + n.pair μ k G G (j + 2)) := by
  apply sq_le_of_quadratic
  intro t
  have h := n.pair_convex hμ (hA.union hB) (Set.union_subset hAs hBs)
    (((hF.mono Set.subset_union_left).smul t).add (hG.mono Set.subset_union_right)) j
  simp only [n.pair_smul_add_self hμ k hF.memLp hG.memLp] at h
  linarith only [h]

/-- The second difference is bounded by the initial reflected norms divided
by the area of the square of available lags. -/
theorem pair_second_diff_le (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (j : ℕ) :
    |n.pair μ k F G j - 2 * n.pair μ k F G (j + 1) + n.pair μ k F G (j + 2)| ≤
      Real.sqrt (n.pair μ k F F 0 * n.pair μ k G G 0) / ((j : ℝ) + 1) ^ 2 :=
  abs_le_of_scaled_sq (by positivity) (n.pair_nonneg hμ hA hAs hF 0)
    (by linarith only [n.pair_convex hμ hB hBs hG j])
    (seq_second_bound (n.pair_nonneg hμ hA hAs hF) (n.pair_antitone hμ hA hAs hF)
      (n.pair_drop_properties hμ hA hAs hF).2 j)
    (seq_second_bound (n.pair_nonneg hμ hB hBs hG) (n.pair_antitone hμ hB hBs hG)
      (n.pair_drop_properties hμ hB hBs hG).2 j)
    (n.pair_second_diff_sq_le hμ hA hAs hB hBs hF hG j)

/-- A first difference over `t` levels is the sum of `t` unit steps. -/
theorem pair_diff_span_le (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (j t : ℕ) :
    |n.pair μ k F G j - n.pair μ k F G (j + t)| ≤
      (t : ℝ) / (2 * (j : ℝ) + 1) * Real.sqrt (n.pair μ k F F 0 * n.pair μ k G G 0) := by
  let C := Real.sqrt (n.pair μ k F F 0 * n.pair μ k G G 0)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  rw [← sum_dropSeq (n.pair μ k F G)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range t, C / (2 * (j : ℝ) + 1) := by
      refine sum_le_sum fun i _ => (n.pair_diff_le_sharp hμ hA hAs hB hBs hF hG (j + i)).trans ?_
      apply div_le_div_of_nonneg_left hC (by positivity)
      rw [Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, div_mul_eq_mul_div, ← mul_div_assoc]

/-- The second difference over `t` levels is a sum of `t^2` unit curvatures.
This includes the degenerate span `t = 0`. -/
theorem pair_second_diff_span_le (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (j t : ℕ) :
    |n.pair μ k F G j - 2 * n.pair μ k F G (j + t) + n.pair μ k F G (j + 2 * t)| ≤
      (t : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2 * Real.sqrt (n.pair μ k F F 0 * n.pair μ k G G 0) := by
  let C := Real.sqrt (n.pair μ k F F 0 * n.pair μ k G G 0)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have h (i : ℕ) : |dropSeq (dropSeq (n.pair μ k F G)) (j + i)| ≤ C / ((j : ℝ) + 1) ^ 2 := by
    have he (a : ℕ) : dropSeq (dropSeq (n.pair μ k F G)) a =
        n.pair μ k F G a - 2 * n.pair μ k F G (a + 1) + n.pair μ k F G (a + 2) := by
      simp only [dropSeq]
      ring
    rw [he]
    refine (n.pair_second_diff_le hμ hA hAs hB hBs hF hG _).trans ?_
    apply div_le_div_of_nonneg_left hC (by positivity)
    rw [Nat.cast_add]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i]) _
  rw [← sum_dropSeq_twice (n.pair μ k F G)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range t, ∑ _l ∈ range t, C / ((j : ℝ) + 1) ^ 2 := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      rw [Nat.add_assoc]
      exact h (i + l)
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, C]
      ring

end QFTInfra.LatticeMaximalCorrelation.Normal
