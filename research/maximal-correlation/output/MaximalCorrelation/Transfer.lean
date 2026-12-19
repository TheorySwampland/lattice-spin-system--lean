module

public import MaximalCorrelation.Covariance
public import MaximalCorrelation.Geometry
public import MaximalCorrelation.ConvexSequence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete derivative of the reflected pairing

Moving the mirror back by one level is equivalent to advancing either observable
one lattice step. Hence the second difference of a diagonal pairing is the
reflected square of an observable increment. Bounded convexity then makes first
differences positive semidefinite. This gives a derivative estimate directly
on local observables, including those of zero reflected norm.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation.Normal

open MeasureTheory ProbabilityTheory

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {A B : Set Site} {k : ℤ} {F G : Configuration S → ℝ}

/-- Covariance with the second observable reflected about level `k - j`. -/
def pair (μ : Measure (Configuration S)) (k : ℤ) (F G : Configuration S → ℝ)
    (j : ℕ) : ℝ :=
  covariance F (fun ω => G (ω ∘ n.mirror (k - j))) μ

theorem pair_comm (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (j : ℕ) :
    n.pair μ k F G j = n.pair μ k G F j :=
  covariance_reflection_comm (n.mirror_preserving hμ _) (n.mirror_involutive _) hF hG

theorem pair_translate_right (μ : Measure (Configuration S)) (k : ℤ)
    (F G : Configuration S → ℝ) (j : ℕ) :
    n.pair μ k F (G ∘ translate n.v) j = n.pair μ k F G (j + 1) := by
  have he (x : Site) : n.mirror (k - j) (n.v + x) = n.mirror (k - ↑(j + 1)) x := by
    rw [mirror, map_add, n.ht_v, mirror]
    rw [show k - ↑(j + 1) - n.ht x = (k - ↑j - (2 + n.ht x)) + 1 by omega,
      add_smul, one_smul]
    abel
  unfold pair
  congr 1
  funext ω
  change G (fun x => ω (n.mirror (k - j) (n.v + x))) = G _
  simp_rw [he]
  rfl

theorem pair_translate_left (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (j : ℕ) :
    n.pair μ k (F ∘ translate n.v) G j = n.pair μ k F G (j + 1) := by
  rw [n.pair_comm hμ k (hF.comp_measurePreserving (hμ.stationary n.v)) hG,
    n.pair_translate_right, n.pair_comm hμ k hG hF]

variable [IsFiniteMeasure μ]

theorem pair_nonneg (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) (j : ℕ) :
    0 ≤ n.pair μ k F F j := by
  apply (n.mirror_positive hμ (k - j)).covariance_nonneg
    (n.mirror_preserving hμ _) hA _ hF
  intro x hx
  exact (sub_le_self _ (Int.natCast_nonneg j)).trans (hAs hx)

theorem pair_le_variance (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hF : MemLp F 2 μ) (j : ℕ) : n.pair μ k F F j ≤ variance F μ := by
  have hθ := n.mirror_preserving hμ (k - j)
  have h := covariance_sq_le hF (hF.comp_measurePreserving hθ)
  rw [Function.comp_def, hθ.variance_fun_comp hF.aemeasurable] at h
  unfold pair
  exact le_of_sq_le_sq (by simpa only [pow_two] using h) (variance_nonneg _ _)

theorem pair_sub_self (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (j : ℕ) :
    n.pair μ k (F - G) (F - G) j =
      n.pair μ k F F j - n.pair μ k F G j - (n.pair μ k G F j - n.pair μ k G G j) := by
  have hθ := n.mirror_preserving hμ (k - j)
  refine (covariance_sub_sub hF hG (hF.comp_measurePreserving hθ)
    (hG.comp_measurePreserving hθ)).trans ?_
  unfold pair
  simp only [Function.comp_def]
  abel

/-- Each discrete curvature is a reflected square. -/
theorem pair_convex (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) (j : ℕ) :
    n.pair μ k F F (j + 1) - n.pair μ k F F (j + 2) ≤
      n.pair μ k F F j - n.pair μ k F F (j + 1) := by
  let t : Site → Site := fun x => n.v + x
  have hT : IsLocalL2 μ (t '' A) (F ∘ translate n.v) :=
    hF.pullback (θ := t) (hμ.stationary n.v)
  have hs : t '' A ⊆ {x | k ≤ n.ht x} := by
    rintro _ ⟨x, hx, rfl⟩
    change k ≤ n.ht (n.v + x)
    rw [map_add, n.ht_v]
    exact (hAs hx : k ≤ n.ht x).trans (le_add_of_nonneg_left (by decide))
  have h := n.pair_nonneg hμ (hA.union (hA.image t)) (Set.union_subset hAs hs)
    ((hF.mono Set.subset_union_left).sub (hT.mono Set.subset_union_right)) j
  rw [n.pair_sub_self hμ k hF.memLp hT.memLp, n.pair_translate_right,
    n.pair_translate_left hμ k hF.memLp hF.memLp,
    n.pair_translate_right, n.pair_translate_left hμ k hF.memLp hF.memLp] at h
  exact sub_nonneg.mp h

theorem pair_antitone (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) :
    Antitone (n.pair μ k F F) :=
  seq_antitone (n.pair_convex hμ hA hAs hF) ⟨_, n.pair_le_variance hμ k hF.memLp⟩

theorem pair_smul_add_self (hμ : IsReflectionPositiveState μ) (k : ℤ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (t : ℝ) (j : ℕ) :
    n.pair μ k (t • F + G) (t • F + G) j =
      n.pair μ k F F j * (t * t) + (2 * n.pair μ k F G j) * t + n.pair μ k G G j := by
  let θ := n.mirror (k - j)
  let F' := fun ω : Configuration S => F (ω ∘ θ)
  let G' := fun ω : Configuration S => G (ω ∘ θ)
  have hθ := n.mirror_preserving hμ (k - j)
  have hF' : MemLp F' 2 μ := hF.comp_measurePreserving hθ
  have hG' : MemLp G' 2 μ := hG.comp_measurePreserving hθ
  change covariance (t • F + G) (t • F' + G') μ = _
  rw [covariance_add_left (hF.const_smul t) hG ((hF'.const_smul t).add hG'),
    covariance_smul_left, covariance_add_right hF (hF'.const_smul t) hG',
    covariance_add_right hG (hF'.const_smul t) hG',
    covariance_smul_right, covariance_smul_right]
  change t * (t * n.pair μ k F F j + n.pair μ k F G j) +
    (t * n.pair μ k G F j + n.pair μ k G G j) = _
  rw [n.pair_comm hμ k hG hF]
  ring

/-- First differences satisfy Cauchy–Schwarz, by polarization of monotonicity. -/
theorem pair_diff_sq_le (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (j : ℕ) :
    (n.pair μ k F G j - n.pair μ k F G (j + 1)) ^ 2 ≤
      (n.pair μ k F F j - n.pair μ k F F (j + 1)) *
      (n.pair μ k G G j - n.pair μ k G G (j + 1)) := by
  apply sq_le_of_quadratic
  intro t
  have h := n.pair_antitone hμ (hA.union hB) (Set.union_subset hAs hBs)
    (((hF.mono Set.subset_union_left).smul t).add (hG.mono Set.subset_union_right))
    (Nat.le_succ j)
  rw [n.pair_smul_add_self hμ k hF.memLp hG.memLp,
    n.pair_smul_add_self hμ k hF.memLp hG.memLp] at h
  linarith only [h]

/-- The discrete transfer derivative loses at most the reciprocal of the number
of available levels, with only the two initial reflected norms on the right. -/
theorem pair_diff_le (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hAs : A ⊆ {x | k ≤ n.ht x}) (hB : B.Finite) (hBs : B ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (j : ℕ) :
    |n.pair μ k F G j - n.pair μ k F G (j + 1)| ≤
      Real.sqrt (n.pair μ k F F 0 * n.pair μ k G G 0) / ((j : ℝ) + 1) := by
  have hf := seq_diff_bound (n.pair_convex hμ hA hAs hF) (n.pair_nonneg hμ hA hAs hF) j
  have hg := seq_diff_bound (n.pair_convex hμ hB hBs hG) (n.pair_nonneg hμ hB hBs hG) j
  have hfg := n.pair_diff_sq_le hμ hA hAs hB hBs hF hG j
  have ht : 0 < (j : ℝ) + 1 := by positivity
  apply (le_div_iff₀ ht).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs]
  refine (mul_le_mul_of_nonneg_right hfg (sq_nonneg _)).trans ?_
  rw [mul_comm, pow_two, mul_mul_mul_comm]
  exact mul_le_mul hf hg
    (mul_nonneg ht.le (sub_nonneg.mpr (n.pair_antitone hμ hB hBs hG (Nat.le_succ j))))
    (n.pair_nonneg hμ hA hAs hF 0)

/-- Pairing with a reflected observable at the matching level recovers the
ordinary covariance, in either order. -/
theorem pair_reflected (μ : Measure (Configuration S)) (k : ℤ) (j : ℕ)
    (F G : Configuration S → ℝ) :
    n.pair μ k G (fun ω => F (ω ∘ n.mirror (k - j))) j = covariance F G μ := by
  have he : (fun ω : Configuration S => F ((ω ∘ n.mirror (k - j)) ∘ n.mirror (k - j))) = F := by
    funext ω
    exact congrArg F (funext fun x => congrArg ω (n.mirror_involutive _ x))
  rw [pair, he, covariance_comm]

/-- A single outward step. Reflect the lower block to a center of height
`n.ht x + 4 * b`, and start the mirror sequence `b` levels further up than
that reflection plane. Both initial self-pairings are then at distance at
least `b`, and level `b` recovers precisely the original two-block pairing. -/
theorem covariance_step_le (hμ : IsReflectionPositiveState μ) {x y : Site} {r b : ℕ} {M : ℝ}
    (hm : 0 ≤ M) (hb : 2 * r ≤ b) (hxy : 4 * (b : ℤ) ≤ n.ht y - n.ht x)
    (hM : ∀ x y : Site, (b : ℝ) ≤ dist x y → ∀ F H : Configuration S → ℝ,
      IsLocalL2 μ (Metric.closedBall x r) F → IsLocalL2 μ (Metric.closedBall y r) H →
      |covariance F H μ| ≤ M * Real.sqrt (variance F μ * variance H μ))
    {F H : Configuration S → ℝ}
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H) :
    |covariance F (H ∘ translate n.v) μ - covariance F H μ| ≤
      M / ((b : ℝ) + 1) * Real.sqrt (variance F μ * variance H μ) := by
  let k : ℤ := n.ht x + 3 * b
  let z := n.mirror (k - b) x
  let G := fun ω : Configuration S => F (ω ∘ n.mirror (k - b))
  have hG : IsLocalL2 μ (Metric.closedBall z r) G :=
    (hF.pullback (n.mirror_preserving hμ (k - b))).mono
      ((n.mirror_isometry _).mapsTo_closedBall x r).image_subset
  have hy : k + b ≤ n.ht y := by unfold k; omega
  have hz : k + b ≤ n.ht z := by unfold z; rw [n.ht_mirror]; unfold k; omega
  have hs (w : Site) (hw : k + b ≤ n.ht w) : Metric.closedBall w (r : ℝ) ⊆ {u | k ≤ n.ht u} :=
    n.closedBall_subset_upper (by exact_mod_cast (show k + 2 * (r : ℤ) ≤ n.ht w by omega))
  have hbound (w : Site) (hw : k + b ≤ n.ht w) (X : Configuration S → ℝ)
      (hX : IsLocalL2 μ (Metric.closedBall w r) X) :
      n.pair μ k X X 0 ≤ M * variance X μ := by
    have hd : (b : ℝ) ≤ dist w (n.mirror k w) := by
      rw [n.dist_mirror, abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      exact_mod_cast (show (b : ℤ) ≤ n.ht w - k by omega)
    have hX' := (hX.pullback (n.mirror_preserving hμ k)).mono
      ((n.mirror_isometry k).mapsTo_closedBall w r).image_subset
    have hi := hM _ _ hd _ _ hX hX'
    rw [(n.mirror_preserving hμ k).variance_fun_comp hX.measurable.aemeasurable,
      Real.sqrt_mul_self (variance_nonneg X μ)] at hi
    rw [pair, Nat.cast_zero, sub_zero]
    exact (le_abs_self _).trans hi
  have h := n.pair_diff_le hμ (site_closedBall_finite y r) (hs y hy)
    (site_closedBall_finite z r) (hs z hz) hH hG b
  have hstep : n.pair μ k H G (b + 1) = covariance F (H ∘ translate n.v) μ := by
    rw [← n.pair_translate_left hμ k hH.memLp hG.memLp b]
    exact n.pair_reflected μ k b F (H ∘ translate n.v)
  have horig : n.pair μ k H G b = covariance F H μ := n.pair_reflected μ k b F H
  rw [horig, hstep, abs_sub_comm] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hself := mul_le_mul (hbound y hy H hH) (hbound z hz G hG)
    (n.pair_nonneg hμ (site_closedBall_finite z r) (hs z hz) hG 0)
    (mul_nonneg hm (variance_nonneg H μ))
  have hvar : variance G μ = variance F μ :=
    (n.mirror_preserving hμ (k - b)).variance_fun_comp hF.measurable.aemeasurable
  rw [hvar, mul_mul_mul_comm, mul_comm (variance H μ)] at hself
  refine (Real.sqrt_le_sqrt hself).trans_eq ?_
  rw [Real.sqrt_mul (mul_self_nonneg M), Real.sqrt_mul_self hm]

end QFTInfra.LatticeMaximalCorrelation.Normal
