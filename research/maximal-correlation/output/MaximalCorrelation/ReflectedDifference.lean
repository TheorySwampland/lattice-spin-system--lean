module

public import MaximalCorrelation.Transfer
public import MaximalCorrelation.Energy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second differences of reflected covariances

A translation perpendicular to the mirror changes its level in the reflected
pairing. The squared increment is therefore a second difference. We keep the
two orientations of the mirror separate until the last estimate. This is
important when the observable has no prescribed reflection parity.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation.Normal

open MeasureTheory ProbabilityTheory

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {A : Set Site} {F G : Configuration S → ℝ}

/-- Reflection of the sites on which an observable is evaluated. -/
def reflect (k : ℤ) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  fun ω => F (ω ∘ n.mirror k)

/-- The centered self-pairing at a specified mirror level. -/
def reflectedCov (μ : Measure (Configuration S)) (k : ℤ) (F : Configuration S → ℝ) : ℝ :=
  covariance F (n.reflect k F) μ

theorem mem_reflect (hμ : IsReflectionPositiveState μ) (k : ℤ) (hF : MemLp F 2 μ) :
    MemLp (n.reflect k F) 2 μ :=
  hF.comp_measurePreserving (n.mirror_preserving hμ k)

section Algebra
omit [MeasurableSpace S]

theorem mirror_comp (k l : ℤ) (x : Site) :
    n.mirror k (n.mirror l x) = (k-l) • n.v + x := by
  rw [mirror, ht_mirror, mirror, add_assoc, ← add_smul,
    show l - n.ht x + (k - (2*l - n.ht x)) = k-l by ring, add_comm]

theorem reflect_reflect (k l : ℤ) (F : Configuration S → ℝ) :
    n.reflect k (n.reflect l F) = shift ((k-l) • n.v) F := by
  funext ω
  apply congrArg F
  funext x
  exact congrArg ω (n.mirror_comp k l x)

theorem reflect_shift (k : ℤ) (a : Site) (F : Configuration S → ℝ) :
    n.reflect k (shift a F) = shift a (n.reflect (k - n.ht a) F) := by
  funext ω
  apply congrArg F
  funext x
  apply congrArg ω
  rw [mirror, map_add, mirror, sub_add_eq_sub_sub, add_assoc]

theorem reflect_normal (k p : ℤ) (F : Configuration S → ℝ) :
    n.reflect k (shift (p • n.v) F) = n.reflect (k - p) F := by
  funext ω
  apply congrArg F
  funext x
  apply congrArg ω
  rw [mirror, map_add, ht_zsmul_v, mirror,
    show k - p - n.ht x = p + (k - (2*p + n.ht x)) by ring, add_smul]
  abel

end Algebra

theorem reflectedCov_shift (hμ : IsReflectionPositiveState μ) (k : ℤ) (a : Site)
    (hF : MemLp F 2 μ) :
    n.reflectedCov μ k (shift a F) = n.reflectedCov μ (k - n.ht a) F := by
  rw [reflectedCov, reflect_shift, cov_shift hμ a hF (n.mem_reflect hμ _ hF), reflectedCov]

theorem reflectedCov_reflect_zero (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hF : MemLp F 2 μ) :
    n.reflectedCov μ k (n.reflect 0 F) = n.reflectedCov μ (-k) F := by
  have h := covariance_comp (n.mirror_preserving hμ 0) hF (n.mem_reflect hμ (-k) hF)
  change covariance (n.reflect 0 F) (n.reflect 0 (n.reflect (-k) F)) μ =
    n.reflectedCov μ (-k) F at h
  rw [reflect_reflect, sub_neg_eq_add, zero_add] at h
  rw [reflectedCov, reflect_reflect, sub_zero]
  exact h

variable [IsFiniteMeasure μ]

theorem reflectedCov_sub (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    n.reflectedCov μ k (F - G) =
      n.reflectedCov μ k F + n.reflectedCov μ k G - 2 * covariance F (n.reflect k G) μ := by
  have h := n.pair_sub_self hμ k hF hG 0
  rw [n.pair_comm hμ k hG hF] at h
  simp only [pair, Nat.cast_zero, sub_zero] at h
  unfold reflectedCov reflect
  linarith only [h]

/-- No sign constraint on the unreflected covariance is used. -/
theorem reflectedCov_incr (hμ : IsReflectionPositiveState μ) (k : ℤ) (p : ℕ)
    (hF : MemLp F 2 μ) :
    n.reflectedCov μ k (incr (p • n.v) F) =
      n.reflectedCov μ (k - 2*(p : ℤ)) F + n.reflectedCov μ k F -
        2 * n.reflectedCov μ (k - p) F := by
  rw [incr, reflectedCov_sub _ hμ _ (mem_shift hμ _ hF) hF,
    reflectedCov_shift _ hμ k _ hF, ht_nsmul_v]
  have hc := covariance_reflection_comm (n.mirror_preserving hμ k)
    (n.mirror_involutive k) (mem_shift hμ (p • n.v) hF) hF
  change covariance _ (n.reflect k F) μ = covariance F (n.reflect k (shift _ F)) μ at hc
  rw [hc, ← natCast_zsmul, n.reflect_normal]
  rfl

theorem reflectedCov_le (hμ : IsReflectionPositiveState μ) (k : ℤ) (hF : MemLp F 2 μ) :
    n.reflectedCov μ k F ≤ variance F μ := by
  have h := n.pair_le_variance hμ k hF 0
  rw [pair, Nat.cast_zero, sub_zero] at h
  exact h

theorem reflectedCov_nonneg (hμ : IsReflectionPositiveState μ) {k : ℤ}
    (hA : A.Finite) (hs : ∀ x ∈ A, k ≤ n.ht x) (hF : IsLocalL2 μ A F) :
    0 ≤ n.reflectedCov μ k F :=
  (n.mirror_positive hμ k).covariance_nonneg (n.mirror_preserving hμ k) hA
    (fun _ hx => hs _ hx) hF

/-- Positivity on the part odd under the central reflection bounds the ordinary
covariance by the mean of the reflected covariances on both sides. -/
theorem two_cov_le_reflected (hμ : IsReflectionPositiveState μ)
    {k : ℤ} (hA : A.Finite) (hs : ∀ x ∈ A, |n.ht x| ≤ k) (hF : IsLocalL2 μ A F) :
    2 * covariance F (shift (k • n.v) F) μ ≤
      n.reflectedCov μ (-k) F + n.reflectedCov μ k F := by
  let G := n.reflect 0 F
  have hG : IsLocalL2 μ (n.mirror 0 '' A) G := hF.pullback (n.mirror_preserving hμ 0)
  have hsub : ∀ x ∈ A ∪ n.mirror 0 '' A, -k ≤ n.ht x := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact (abs_le.mp (hs _ hx)).1
    · rw [ht_mirror]
      have := (abs_le.mp (hs _ hy)).2
      omega
  have h := n.reflectedCov_nonneg hμ (hA.union (hA.image _)) hsub
    ((hF.mono Set.subset_union_left).sub (hG.mono Set.subset_union_right))
  rw [n.reflectedCov_sub hμ _ hF.memLp hG.memLp] at h
  dsimp only [G] at h
  rw [n.reflectedCov_reflect_zero hμ _ hF.memLp, neg_neg, reflect_reflect, sub_zero,
    neg_smul] at h
  have he : covariance F (shift (-(k • n.v)) F) μ = covariance F (shift (k • n.v) F) μ := by
    rw [← cov_shift hμ (k • n.v) hF.memLp (mem_shift hμ _ hF.memLp), shift_shift,
      add_neg_cancel, shift_zero, covariance_comm]
  rw [he] at h
  exact sub_nonneg.mp h

end QFTInfra.LatticeMaximalCorrelation.Normal
