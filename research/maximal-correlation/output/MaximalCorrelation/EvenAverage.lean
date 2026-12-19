module

public import MaximalCorrelation.MirrorAverage
public import MaximalCorrelation.Mixing
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A normal average for an even observable

At positive lags the ordinary covariance is the reflected covariance.
At lag zero we replace the variance by the lower bound at lag one.
A supporting line of the discrete convex profile then bounds the whole
double sum at its mean adjusted lag.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

/-- Sum of the lags in the square of an interval, counting each diagonal
entry as one instead of zero. -/
theorem sum_lag_max_one (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, ((max 1 (Nat.dist i j) : ℕ) : ℝ)) =
      (N : ℝ) * ((N : ℝ)^2 + 2) / 3 := by
  let q (i j : ℕ) := ((max 1 (Nat.dist i j) : ℕ) : ℝ)
  have hc (n : ℕ) : (∑ i ∈ range n, q i n) = (n : ℝ) * (n+1) / 2 := by
    have hi : (∑ i ∈ range n, (i : ℝ)) = (n : ℝ) * (n-1) / 2 := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
    calc
      _ = ∑ i ∈ range n, ((n : ℝ) - i) := by
        refine sum_congr rfl fun i hi => ?_
        have hil := mem_range.mp hi
        unfold q
        rw [Nat.dist_eq_sub_of_le hil.le, max_eq_right (by omega), Nat.cast_sub hil.le]
      _ = _ := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hi]
        ring
  have hr (n : ℕ) : (∑ j ∈ range n, q n j) = (n : ℝ) * (n+1) / 2 := by
    rw [← hc n]
    exact sum_congr rfl fun j _ => by unfold q; rw [Nat.dist_comm]
  change (∑ i ∈ range N, ∑ j ∈ range N, q i j) = _
  induction N with
  | zero => simp
  | succ n ih =>
    have hd : q n n = 1 := by simp [q]
    rw [sum_range_succ, Nat.cast_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib, hd, hc, hr, ih]
    ring

/-- A descending convex sequence has an affine minorant at every index. -/
private theorem sequence_support {a : ℕ → ℝ}
    (h : ∀ i, a (i + 1) - a (i + 2) ≤ a i - a (i + 1))
    (ha : Antitone a) (k : ℕ) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ t : ℕ, a k + ((k : ℝ) - t) * m ≤ a t := by
  let b (i : ℕ) := a i - a (i+1)
  have hb : Antitone b := antitone_nat_of_succ_le h
  have hsum {i j : ℕ} (hij : i ≤ j) :
      (∑ m ∈ range (j-i), b (i+m)) = a i - a j := by
    simpa only [b, Nat.add_assoc, Nat.add_zero, Nat.add_sub_of_le hij] using
      sum_range_sub' (fun r => a (i+r)) (j-i)
  refine ⟨b k, sub_nonneg.mpr (ha (Nat.le_succ k)), ?_⟩
  intro t
  rcases le_total k t with hkt | htk
  · have ht : (∑ m ∈ range (t-k), b (k+m)) ≤ ∑ _ ∈ range (t-k), b k :=
      sum_le_sum fun m _ => hb (Nat.le_add_right k m)
    rw [hsum hkt, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hkt] at ht
    linarith only [ht]
  · have ht : (∑ _ ∈ range (k-t), b k) ≤ ∑ m ∈ range (k-t), b (t+m) :=
      sum_le_sum fun m hm => hb (by have := mem_range.mp hm; omega)
    rw [hsum htk, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub htk] at ht
    linarith only [ht]

namespace Normal

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {F : Configuration S → ℝ}

/-- A supporting line at level `d`, valid on all levels beyond the slab. -/
theorem reflectedCov_support (hμ : IsReflectionPositiveState μ) {p d : ℕ}
    (hd : p ≤ d) (hs : Slab μ n p F) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ t : ℕ, p ≤ t →
      n.reflectedCov μ d F + ((d : ℝ) - t) * m ≤ n.reflectedCov μ t F := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  let G := n.reflect 0 F
  have hr : IsLocalL2 μ (n.mirror 0 '' A) G := hf.pullback (n.mirror_preserving hμ 0)
  have ha : n.mirror 0 '' A ⊆ {x | -(p : ℤ) ≤ n.ht x} := by
    rintro _ ⟨x, h, rfl⟩
    change -(p : ℤ) ≤ n.ht (n.mirror 0 x)
    rw [n.ht_mirror]
    have := (abs_le.mp (hx x h)).2
    omega
  have he (t : ℕ) (ht : p ≤ t) :
      n.pair μ (-(p : ℤ)) G G (t-p) = n.reflectedCov μ t F := by
    change n.reflectedCov μ (-(p : ℤ) - ↑(t-p)) (n.reflect 0 F) = _
    rw [n.reflectedCov_reflect_zero hμ _ hf.memLp]
    congr 1
    omega
  obtain ⟨m, hm, hs⟩ := sequence_support (n.pair_convex hμ (hA.image _) ha hr)
    (n.pair_antitone hμ (hA.image _) ha hr) (d-p)
  refine ⟨m, hm, fun t ht => ?_⟩
  have h := hs (t-p)
  rw [he d hd, he t ht, Nat.cast_sub hd, Nat.cast_sub ht] at h
  linarith only [h]

/-- Replacing a zero lag by one step only lowers the covariance. All positive
lags agree exactly with the corresponding reflected pairings. -/
theorem even_lag_le_cov (hμ : IsReflectionPositiveState μ) (L : ℕ)
    (hF : MemLp F 2 μ) (he : n.reflect 0 F = F) (i j : ℕ) :
    n.reflectedCov μ (↑(L * max 1 (Nat.dist i j))) F ≤
      covariance (shift (i • (L • n.v)) F) (shift (j • (L • n.v)) F) μ := by
  have aux (u v : ℕ) (huv : u ≤ v) :
      n.reflectedCov μ (↑(L * max 1 (Nat.dist u v))) F ≤
        covariance (shift (u • (L • n.v)) F) (shift (v • (L • n.v)) F) μ := by
    rcases huv.eq_or_lt with rfl | h
    · rw [cov_shift hμ _ hF hF, covariance_self hF.aemeasurable]
      exact n.reflectedCov_le hμ _ hF
    · rw [cov_nsmul_sub hμ _ hF hF huv, Nat.dist_eq_sub_of_le huv, max_eq_right (by omega)]
      have hr := n.reflect_reflect ((L * (v-u) : ℕ) : ℤ) 0 F
      rw [he, sub_zero, natCast_zsmul, Nat.mul_comm L, mul_smul] at hr
      rw [reflectedCov, Nat.mul_comm L, hr]
  rcases le_total i j with h | h
  · exact aux i j h
  · rw [Nat.dist_comm, covariance_comm]
    exact aux j i h

/-- For an even observable the cost of averaging is governed by the mean
lag, with the zero layer counted as one. -/
theorem even_reflected_le_avg (hμ : IsReflectionPositiveState μ) {p L N d : ℕ}
    (hN : 0 < N) (hp : p ≤ L) (hd : L*(N^2+2) ≤ 3*N*d) (hs : Slab μ n p F)
    (he : n.reflect 0 F = F) :
    n.reflectedCov μ d F ≤ variance (avg (L • n.v) N F) μ := by
  have hmin : 3*N ≤ N^2+2 := by
    rcases eq_or_ne N 1 with rfl | h
    · decide
    · obtain ⟨m, hN'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ N by omega)
      rw [hN']
      nlinarith
  have hLd : L ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3*N)
    rw [Nat.mul_comm _ L]
    exact (Nat.mul_le_mul_left L hmin).trans hd
  obtain ⟨m, hm, hsup⟩ := n.reflectedCov_support hμ (hp.trans hLd) hs
  let B := n.reflectedCov μ d F
  let q (i j : ℕ) := ((max 1 (Nat.dist i j) : ℕ) : ℝ)
  have hterm (i j : ℕ) :
      B + ((d : ℝ) - L * q i j) * m ≤
        covariance (shift (i • (L • n.v)) F) (shift (j • (L • n.v)) F) μ := by
    have h := hsup (L * max 1 (Nat.dist i j))
      (hp.trans (Nat.le_mul_of_pos_right L (by omega)))
    rw [Nat.cast_mul] at h
    exact h.trans (n.even_lag_le_cov hμ L hs.mem he i j)
  have hsum : (∑ i ∈ range N, ∑ j ∈ range N, (B + ((d : ℝ) - L * q i j) * m)) =
      (N : ℝ)^2 * B + ((N : ℝ)^2 * d - L * (N * ((N : ℝ)^2 + 2) / 3)) * m := by
    simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum, sum_const,
      card_range, nsmul_eq_mul, q, sum_lag_max_one]
    ring
  have hscale : (L : ℝ) * ((N : ℝ)^2+2) ≤ 3*N*d := by exact_mod_cast hd
  have hcost : 0 ≤ (N : ℝ)^2 * d - L * (N * ((N : ℝ)^2 + 2) / 3) := by
    linarith only [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α := ℝ) N)]
  have hvar := sum_le_sum (s := range N) fun i _ =>
    sum_le_sum (s := range N) fun j _ => hterm i j
  rw [hsum] at hvar
  rw [avg, variance_smul, var_line_eq_sum hμ _ _ hs.mem]
  have h₀ : (N : ℝ) ≠ 0 := by positivity
  calc
    _ = (N : ℝ)⁻¹ ^ 2 * ((N : ℝ)^2 * B) := by unfold B; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (mul_nonneg hcost hm)).trans hvar) (sq_nonneg _)

end Normal
end QFTInfra.LatticeMaximalCorrelation
