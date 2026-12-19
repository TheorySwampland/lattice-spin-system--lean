module

public import MaximalCorrelation.LineGradient
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangential averages in the reflected pairing

The cost of averaging is exactly half the mean squared difference in the
reflected form. The mean squared lag of a uniform interval is `(N² - 1) / 6`.
This lets us use a quadratic displacement bound while keeping its constant.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

private theorem sum_real_index (N : ℕ) :
    ∑ i ∈ range N, (i : ℝ) = N * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sum_real_index_sq (N : ℕ) :
    ∑ i ∈ range N, (i : ℝ)^2 = N * ((N : ℝ) - 1) * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem sum_lag_sq (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, ((i : ℝ) - j)^2) =
      (N : ℝ)^2 * ((N : ℝ)^2 - 1) / 6 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, sum_real_index, sum_real_index_sq]
  simp only [← sum_mul, ← mul_sum, sum_real_index]
  ring

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G : Configuration S → ℝ} {n : Normal} {p N : ℕ} {a : Site}

theorem Slab.incr_tangent (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    (ha : n.ht a = 0) : Slab μ n p (incr a F) := by
  obtain ⟨A, hA, h, hf⟩ := hs
  refine ⟨((a + ·) '' A) ∪ A, (hA.image _).union hA, ?_,
    ((hf.shift_image hμ a).mono Set.subset_union_left).sub (hf.mono Set.subset_union_right)⟩
  rintro x (⟨y, hy, rfl⟩ | hx)
  · simpa only [map_add, ha, zero_add] using h y hy
  · exact h _ hx

variable [IsFiniteMeasure μ]

theorem Slab.lower_nonneg (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {d : ℤ} (hd : (p : ℤ) ≤ d) : 0 ≤ n.reflectedCov μ d F := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  have hR : IsLocalL2 μ (n.mirror 0 '' A) (n.reflect 0 F) :=
    hf.pullback (n.mirror_preserving hμ 0)
  have hside : ∀ x ∈ n.mirror 0 '' A, -d ≤ n.ht x := by
    rintro _ ⟨x, h, rfl⟩
    rw [n.ht_mirror]
    have := (abs_le.mp (hx x h)).2
    omega
  have h := n.reflectedCov_nonneg hμ (hA.image _) hside hR
  rwa [n.reflectedCov_reflect_zero hμ _ hf.memLp, neg_neg] at h

variable (n) in
theorem Normal.reflect_avg (hμ : IsReflectionPositiveState μ) (d : ℤ)
    (a : Site) (N : ℕ) (hF : MemLp F 2 μ) :
    n.reflectedCov μ d (avg a N F) = (N : ℝ)⁻¹ ^ 2 *
      ∑ i ∈ range N, ∑ j ∈ range N,
        covariance (shift (i • a) F) (n.reflect d (shift (j • a) F)) μ := by
  have hr : n.reflect d (avg a N F) =
      (N : ℝ)⁻¹ • ∑ j ∈ range N, n.reflect d (shift (j • a) F) := by
    funext ω
    simp [Normal.reflect, avg, line]
  have hm (i : ℕ) : MemLp (shift (i • a) F) 2 μ := mem_shift hμ _ hF
  have he (j : ℕ) := n.mem_reflect hμ d (hm j)
  rw [Normal.reflectedCov, hr, avg, covariance_smul_left, covariance_smul_right, line,
    covariance_sum_left' (fun i _ => hm i) (memLp_finsetSum' _ (fun j _ => he j)),
    sq, mul_assoc]
  congr 2
  exact sum_congr rfl fun i _ => covariance_sum_right' (fun j _ => he j) (hm i)

variable (n) in
theorem Normal.tangent_pair (hμ : IsReflectionPositiveState μ) (d : ℤ)
    (ha : n.ht a = 0) (hF : MemLp F 2 μ) (i j : ℕ) :
    2 * covariance (shift (i • a) F) (n.reflect d (shift (j • a) F)) μ =
      2 * n.reflectedCov μ d F -
        n.reflectedCov μ d (incr ((Nat.dist i j) • a) F) := by
  have aux (u v : ℕ) (hu : u ≤ v) :
      2 * covariance (shift (u • a) F) (n.reflect d (shift (v • a) F)) μ =
        2 * n.reflectedCov μ d F - n.reflectedCov μ d (incr ((Nat.dist u v) • a) F) := by
    rw [Nat.dist_eq_sub_of_le hu]
    have he : shift (u • a) F - shift (v • a) F =
        -(shift (u • a) (incr ((v-u) • a) F)) := by
      rw [incr, shift_sub, shift_shift, ← add_smul, Nat.add_sub_of_le hu, neg_sub]
    have ht := n.reflectedCov_sub hμ d (mem_shift hμ (u • a) hF) (mem_shift hμ (v • a) hF)
    have hneg (H : Configuration S → ℝ) :
        n.reflectedCov μ d (-H) = n.reflectedCov μ d H := by
      change covariance (-H) (-(n.reflect d H)) μ = covariance H (n.reflect d H) μ
      rw [covariance_neg_left, covariance_neg_right, neg_neg]
    rw [he, hneg, n.reflectedCov_shift hμ _ _ (mem_incr hμ _ hF),
      n.reflectedCov_shift hμ _ _ hF, n.reflectedCov_shift hμ _ _ hF] at ht
    simp only [map_nsmul, ha, smul_zero, sub_zero] at ht
    linarith only [ht]
  rcases le_total i j with h|h
  · exact aux i j h
  · have hc := covariance_reflection_comm (n.mirror_preserving hμ d) (n.mirror_involutive d)
      (mem_shift hμ (i • a) hF) (mem_shift hμ (j • a) hF)
    change covariance _ (n.reflect d (shift (j • a) F)) μ =
      covariance _ (n.reflect d (shift (i • a) F)) μ at hc
    rw [hc, Nat.dist_comm]
    exact aux j i h

/-- The tangential mean loses at most one twelfth times the squared length
times the bound on the reflected energy of a unit increment. -/
theorem tangent_loss (hμ : IsReflectionPositiveState μ) (d : ℤ) (ha : n.ht a = 0)
    (hF : MemLp F 2 μ) (hN : 0 < N) {K : ℝ}
    (h : ∀ t : ℕ, t < N →
      n.reflectedCov μ d (incr (t • a) F) ≤ (t : ℝ)^2 * K) :
    n.reflectedCov μ d F - n.reflectedCov μ d (avg a N F) ≤
      ((N : ℝ)^2 - 1) / 12 * K := by
  have hu (i j : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) :
      2 * n.reflectedCov μ d F - 2 *
        covariance (shift (i • a) F) (n.reflect d (shift (j • a) F)) μ ≤
      ((i : ℝ) - j)^2 * K := by
    rw [n.tangent_pair hμ d ha hF, sub_sub_cancel]
    have ht : Nat.dist i j < N := by
      rw [Nat.dist]
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    refine (h _ ht).trans_eq ?_
    rcases le_total i j with hij | hij
    · rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij, sub_sq_comm]
    · rw [Nat.dist_eq_sub_of_le_right hij, Nat.cast_sub hij]
  have hh := sum_le_sum (s := range N) fun i hi =>
    sum_le_sum (s := range N) fun j hj => hu i j hi hj
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul (α := ℝ), ← sum_mul, ← mul_sum,
    sum_lag_sq] at hh
  rw [n.reflect_avg hμ d a N hF]
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  field_simp
  linarith only [hh]

theorem Slab.tangent_contraction (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {d : ℤ} (hd : (p : ℤ) ≤ d) (ha : n.ht a = 0) (hN : 0 < N) :
    n.reflectedCov μ d (avg a N F) ≤ n.reflectedCov μ d F := by
  -- Positivity of every difference gives the reverse inequality to a loss bound.
  rw [n.reflect_avg hμ d a N hs.mem]
  have hu (i j : ℕ) :
      covariance (shift (i • a) F) (n.reflect d (shift (j • a) F)) μ ≤ n.reflectedCov μ d F := by
    have he := (hs.incr_tangent hμ (a := (Nat.dist i j) • a)
      (by rw [map_nsmul, ha, smul_zero])).lower_nonneg hμ hd
    linarith only [he, n.tangent_pair hμ d ha hs.mem i j]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    sum_le_sum fun j _ => hu i j) (sq_nonneg _)).trans_eq ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  field_simp

end QFTInfra.LatticeMaximalCorrelation
