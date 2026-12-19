module

public import MaximalCorrelation.ReflectedDifference
public import MaximalCorrelation.TwoBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sliding two increments across a plane

For a function supported on heights from `-p` to `p`, its forward difference
of step `p` has heights between `-p` and `3p`. Two copies whose centers are
separated by height `2q`, with `2p ≤ q`, admit a common mirror at `p + q`.
The relative translation may also have an arbitrary tangential component.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {A B : Set Site} {F G : Configuration S → ℝ} {n : Normal} {p : ℕ}

theorem Slab.mem (h : Slab μ n p F) : MemLp F 2 μ := by
  obtain ⟨_, _, _, hf⟩ := h
  exact hf.memLp

theorem Slab.incr_support (h : Slab μ n p F) (hμ : IsReflectionPositiveState μ) :
    ∃ A : Set Site, A.Finite ∧ (∀ x ∈ A, -(p : ℤ) ≤ n.ht x ∧ n.ht x ≤ 3*(p : ℤ)) ∧
      IsLocalL2 μ A (incr (p • n.v) F) := by
  obtain ⟨A, hA, hs, hf⟩ := h
  let t := p • n.v
  refine ⟨((t + ·) '' A) ∪ A, (hA.image _).union hA, ?_,
    ((hf.shift_image hμ t).mono Set.subset_union_left).sub (hf.mono Set.subset_union_right)⟩
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := abs_le.mp (hs _ hy)
    rw [map_add, show n.ht t = 2*(p : ℤ) from n.ht_nsmul_v p]
    omega
  · have := abs_le.mp (hs _ hx)
    omega

variable [IsFiniteMeasure μ]

/-- Arithmetic-mean form of the reflected Cauchy–Schwarz inequality. -/
theorem Normal.two_abs_cov_le (n : Normal) (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hA : A.Finite) (ha : ∀ x ∈ A, n.ht x ≤ k)
    (hB : B.Finite) (hb : ∀ x ∈ B, k ≤ n.ht x)
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) :
    2 * |covariance F G μ| ≤ n.reflectedCov μ k F + n.reflectedCov μ k G := by
  have hm : Set.MapsTo (n.mirror k) A {x | k ≤ n.ht x} := by
    intro x hx
    change k ≤ n.ht (n.mirror k x)
    rw [n.ht_mirror]
    have := ha x hx
    omega
  have hr := n.mirror_preserving hμ k
  have hp := n.mirror_positive hμ k
  have hf := hp.covariance_nonneg hr (hA.image _) hm.image_subset (hF.pullback hr)
  change 0 ≤ covariance (n.reflect k F) (n.reflect k (n.reflect k F)) μ at hf
  rw [Normal.reflect_reflect, sub_self, zero_smul, shift_zero, covariance_comm] at hf
  change 0 ≤ n.reflectedCov μ k F at hf
  have hg := n.reflectedCov_nonneg hμ hB hb hG
  have hsq := hp.covariance_sq_le_of_opposite hr (n.mirror_involutive k) hB
    (fun _ hx => hb _ hx) hA hm hG hF
  rw [covariance_comm G F] at hsq
  change covariance F G μ ^ 2 ≤ n.reflectedCov μ k G * n.reflectedCov μ k F at hsq
  apply le_of_sq_le_sq _ (add_nonneg hf hg)
  rw [mul_pow, sq_abs]
  linarith only [hsq, sq_nonneg (n.reflectedCov μ k G - n.reflectedCov μ k F)]

/-- Slide by a displacement whose normal height has either orientation.
Taking the opposite displacement preserves the autocovariance. -/
theorem Slab.slide (h : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    (t : Site) (q : ℤ) (hq : 2*(p : ℤ) ≤ q) (ht : |n.ht t| = 2*q) :
    2 * |covariance (incr (p • n.v) F) (shift t (incr (p • n.v) F)) μ| ≤
      n.reflectedCov μ (p + q) (incr (p • n.v) F) +
      n.reflectedCov μ (p - q) (incr (p • n.v) F) := by
  let H := incr (p • n.v) F
  obtain ⟨A, hA, ha, hH⟩ := h.incr_support hμ
  have aux (u : Site) (hu : n.ht u = 2*q) :
      2 * |covariance H (shift u H) μ| ≤
        n.reflectedCov μ (p + q) H + n.reflectedCov μ (p - q) H := by
    have hl (x : Site) (hx : x ∈ A) : n.ht x ≤ p + q := by
      have := (ha x hx).2
      omega
    have hr : ∀ x ∈ (u + ·) '' A, p + q ≤ n.ht x := by
      rintro _ ⟨x, hx, rfl⟩
      rw [map_add, hu]
      have := (ha x hx).1
      omega
    refine (n.two_abs_cov_le hμ (p + q) hA hl (hA.image _) hr hH (hH.shift_image hμ u)).trans_eq ?_
    rw [n.reflectedCov_shift hμ _ _ hH.memLp, hu, show (p : ℤ) + q - 2*q = p - q by ring]
  rcases le_total 0 (n.ht t) with ht' | ht'
  · rw [abs_of_nonneg ht'] at ht
    exact aux t ht
  · rw [abs_of_nonpos ht'] at ht
    have e : covariance H (shift t H) μ = covariance H (shift (-t) H) μ := by
      rw [← cov_shift hμ (-t) hH.memLp (mem_shift hμ t hH.memLp), shift_shift, neg_add_cancel,
        shift_zero, covariance_comm]
    rw [e]
    exact aux (-t) ((map_neg n.ht t).trans ht)

end QFTInfra.LatticeMaximalCorrelation
