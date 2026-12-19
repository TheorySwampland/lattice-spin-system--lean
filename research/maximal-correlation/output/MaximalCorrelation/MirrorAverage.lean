module

public import MaximalCorrelation.Slab
public import MaximalCorrelation.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Averaging toward a mirror

Sliding either copy in the positive normal direction decreases the level of
the corresponding mirror. Each term of the reflected double sum is therefore
at least the original pairing as long as all translates stay on one side.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation.Normal

open MeasureTheory ProbabilityTheory Finset

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {F G : Configuration S → ℝ}

/-- For a centered slab, a mirror on the positive side gives a decreasing
reflected pairing as its level increases. -/
theorem reflectedCov_antitone (hμ : IsReflectionPositiveState μ) {p : ℕ}
    (hs : Slab μ n p F) {k l : ℤ} (hk : (p : ℤ) ≤ k) (hkl : k ≤ l) :
    n.reflectedCov μ l F ≤ n.reflectedCov μ k F := by
  obtain ⟨A, hA, hx, hf⟩ := hs
  have hr : IsLocalL2 μ (n.mirror 0 '' A) (n.reflect 0 F) :=
    hf.pullback (n.mirror_preserving hμ 0)
  have hsub : n.mirror 0 '' A ⊆ {x | -(p : ℤ) ≤ n.ht x} := by
    rintro _ ⟨y, hy, rfl⟩
    change -(p : ℤ) ≤ n.ht (n.mirror 0 y)
    rw [n.ht_mirror]
    have := (abs_le.mp (hx y hy)).2
    omega
  have he (t : ℤ) (ht : (p : ℤ) ≤ t) :
      n.reflectedCov μ t F =
        n.pair μ (-(p : ℤ)) (n.reflect 0 F) (n.reflect 0 F) (t-p).toNat := by
    change n.reflectedCov μ t F =
      n.reflectedCov μ (-(p : ℤ) - ((t-p).toNat : ℤ)) (n.reflect 0 F)
    rw [n.reflectedCov_reflect_zero hμ _ hf.memLp]
    congr 1
    omega
  rw [he l (hk.trans hkl), he k hk]
  exact n.pair_antitone hμ (hA.image _) hsub hr (by omega)

omit [IsFiniteMeasure μ] in
/-- Both inward displacements subtract their respective distances from the
level of the mirror. -/
theorem cov_shift_reflect_shift (hμ : IsReflectionPositiveState μ) (k i j : ℤ)
    (hF : MemLp F 2 μ) :
    covariance (shift (i • n.v) F) (n.reflect k (shift (j • n.v) F)) μ =
      n.reflectedCov μ (k - j - i) F := by
  rw [n.reflect_normal]
  have hc := covariance_reflection_comm (n.mirror_preserving hμ (k-j))
    (n.mirror_involutive (k-j)) (mem_shift hμ (i • n.v) hF) hF
  change covariance _ (n.reflect (k-j) F) μ =
    covariance F (n.reflect (k-j) (shift (i • n.v) F)) μ at hc
  rw [hc, n.reflect_normal]
  rfl

/-- Expansion of a reflected line sum. -/
theorem reflectedCov_line (hμ : IsReflectionPositiveState μ) (k : ℤ) (L N : ℕ)
    (hF : MemLp F 2 μ) :
    n.reflectedCov μ k (line (L • n.v) N F) =
      ∑ i ∈ range N, ∑ j ∈ range N, n.reflectedCov μ (k - ↑(j*L) - ↑(i*L)) F := by
  let X (i : ℕ) := shift (i • (L • n.v)) F
  have hx (i : ℕ) : MemLp (X i) 2 μ := mem_shift hμ _ hF
  have he : n.reflect k (line (L • n.v) N F) =
      ∑ j ∈ range N, n.reflect k (X j) := by
    funext ω
    simp only [reflect, line, Finset.sum_apply, X]
  rw [reflectedCov, he]
  change covariance (∑ i ∈ range N, X i) (∑ j ∈ range N, n.reflect k (X j)) μ = _
  rw [covariance_sum_sum' (fun i _ => hx i) (fun j _ => n.mem_reflect hμ _ (hx j))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simpa only [X, natCast_zsmul, mul_smul] using
    n.cov_shift_reflect_shift hμ k (i*L : ℕ) (j*L : ℕ) hF

/-- An inward normal average has variance at least the original reflected
covariance. The last translate may touch the mirror. -/
theorem reflectedCov_le_avg (hμ : IsReflectionPositiveState μ) {r L N D : ℕ}
    (hN : 0 < N) (hd : 2*r + 2*L*(N-1) ≤ D) (hs : Slab μ n (2*r) G) :
    n.reflectedCov μ (D : ℤ) G ≤ variance (avg (L • n.v) N G) μ := by
  refine le_trans ?_ (n.reflectedCov_le hμ D (mem_avg hμ (L • n.v) N hs.mem))
  change n.reflectedCov μ (D : ℤ) G ≤
    covariance ((N : ℝ)⁻¹ • line (L • n.v) N G)
      ((N : ℝ)⁻¹ • n.reflect D (line (L • n.v) N G)) μ
  rw [covariance_smul_left, covariance_smul_right, ← mul_assoc, ← sq]
  change n.reflectedCov μ (D : ℤ) G ≤
    (N : ℝ)⁻¹ ^ 2 * n.reflectedCov μ D (line (L • n.v) N G)
  rw [n.reflectedCov_line hμ _ _ _ hs.mem]
  calc
    _ = (N : ℝ)⁻¹ ^ 2 * ∑ _ ∈ range N, ∑ _ ∈ range N, n.reflectedCov μ D G := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hn : (N : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_)
        (sq_nonneg _)
      have hsum : 2*r + j*L + i*L ≤ D := by
        have hi' := Nat.mul_le_mul_right L (show i ≤ N-1 by have := mem_range.mp hi; omega)
        have hj' := Nat.mul_le_mul_right L (show j ≤ N-1 by have := mem_range.mp hj; omega)
        rw [show 2*L*(N-1) = 2*((N-1)*L) by ring] at hd
        omega
      exact n.reflectedCov_antitone hμ hs (by omega) (by omega)

end QFTInfra.LatticeMaximalCorrelation.Normal
