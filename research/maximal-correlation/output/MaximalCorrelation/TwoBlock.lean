module

public import MaximalCorrelation.Covariance
public import MaximalCorrelation.EqualRadius
public import MaximalCorrelation.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From equal radii to arbitrary blocks

The coordinate achieving the maximum distance gives a site or bond mirror
exactly halfway between the centers in that coordinate. Each center and its
own image are then at the original distance, even if the two original centers
differ in all three coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation
open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {A B half : Set Site} {F G : Configuration S → ℝ} {θ : Site → Site}

/-- For observables on opposite sides it suffices that the reflected second
support lie in the half-space. Both diagonal terms pair a block with its image. -/
theorem ReflectionPositive.covariance_sq_le_of_opposite [IsFiniteMeasure μ]
    (hrp : ReflectionPositive μ half θ)
    (hθ : MeasurePreserving (fun ω : Configuration S => ω ∘ θ) μ μ)
    (hinv : Function.Involutive θ)
    (hAfin : A.Finite) (hAsub : A ⊆ half) (hBfin : B.Finite) (hBsub : Set.MapsTo θ B half)
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) :
    covariance F G μ ^ 2 ≤
      covariance F (fun ω => F (ω ∘ θ)) μ * covariance G (fun ω => G (ω ∘ θ)) μ := by
  have h := hrp.covariance_sq_le hθ hinv hAfin hAsub (hBfin.image θ) hBsub.image_subset
    hF (hG.pullback hθ)
  have he : (fun ω : Configuration S => G ((ω ∘ θ) ∘ θ)) = G := by
    funext ω
    exact congrArg G (funext fun i => congrArg ω (hinv i))
  rw [he, covariance_comm (fun ω => G (ω ∘ θ)) G] at h
  exact h

/-- Reflected Cauchy–Schwarz with the half-space conditions expressed in terms
of the centers and radii of the two blocks. -/
theorem Normal.covariance_sq_le_of_separated [IsFiniteMeasure μ] (n : Normal)
    (hμ : IsReflectionPositiveState μ) (k : ℤ) {x y : Site} {r s : ℝ}
    (hx : (k : ℝ) + 2 * r ≤ n.ht x) (hy : (n.ht y : ℝ) + 2 * s ≤ k)
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hG : IsLocalL2 μ (Metric.closedBall y s) G) :
    covariance F G μ ^ 2 ≤ covariance F (fun ω => F (ω ∘ n.mirror k)) μ *
      covariance G (fun ω => G (ω ∘ n.mirror k)) μ := by
  apply (n.mirror_positive hμ k).covariance_sq_le_of_opposite (n.mirror_preserving hμ k)
    (n.mirror_involutive k) (site_closedBall_finite x r) (n.closedBall_subset_upper hx)
    (site_closedBall_finite y s) _ hF hG
  intro z hz
  change k ≤ n.ht (n.mirror k z)
  have hl : n.ht z ≤ k := n.closedBall_subset_lower hy hz
  rw [n.ht_mirror]
  omega

/-- For an isometric image, both variances in the equal-radius bound are the same. -/
theorem EqualRadiusBound.image_le [IsProbabilityMeasure μ] {C : ℝ} (h : EqualRadiusBound C)
    (hμ : IsReflectionPositiveState μ) {x : Site} {r : ℕ}
    (hθ : MeasurePreserving (fun ω : Configuration S => ω ∘ θ) μ μ)
    (hi : Isometry θ) (hd : 0 < dist x (θ x))
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) :
    |covariance F (fun ω => F (ω ∘ θ)) μ| ≤ C * (1 + (r : ℝ)) / dist x (θ x) * variance F μ := by
  have hF' := (hF.pullback hθ).mono (hi.mapsTo_closedBall x r).image_subset
  have hbound := h S μ hμ x (θ x) r hd _ _ hF hF'
  rwa [hθ.variance_fun_comp hF.measurable.aemeasurable,
    Real.sqrt_mul_self (variance_nonneg F μ)] at hbound

private theorem geometric_mean_bound {C D r s a b f g z : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hr : 0 ≤ r) (hs : 0 ≤ s) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : z ^ 2 ≤ a * b) (ha : |a| ≤ C * (1 + r) / D * f)
    (hb : |b| ≤ C * (1 + s) / D * g) :
    |z| ≤ C * Real.sqrt ((1 + r) * (1 + s)) / D * Real.sqrt (f * g) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  calc
    _ ≤ a * b := h
    _ ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ C * (1 + r) / D * f * (C * (1 + s) / D * g) :=
      mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    _ = _ := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring

/-- At the midpoint mirror of a maximal coordinate both image distances are
the original distance. The radius condition places the blocks on opposite sides. -/
theorem exists_midpoint_mirror (x y : Site) (r s : ℝ)
    (hr : 2 * r ≤ dist x y) (hs : 2 * s ≤ dist x y) :
    ∃ (n : Normal) (k : ℤ),
      dist x (n.mirror k x) = dist x y ∧ dist y (n.mirror k y) = dist x y ∧
      (((k : ℝ) + 2 * r ≤ n.ht x ∧ (n.ht y : ℝ) + 2 * s ≤ k) ∨
       ((k : ℝ) + 2 * s ≤ n.ht y ∧ (n.ht x : ℝ) + 2 * r ≤ k)) := by
  obtain ⟨i, hi⟩ := exists_dist_eq_coord x y
  refine ⟨Normal.axis i, x i + y i, ?_, ?_, ?_⟩
  · rw [Normal.dist_mirror, Normal.axis_ht, Int.cast_add, Int.cast_mul, Int.cast_ofNat, hi,
      abs_sub_comm]
    congr 1
    ring
  · rw [Normal.dist_mirror, Normal.axis_ht, Int.cast_add, Int.cast_mul, Int.cast_ofNat, hi]
    congr 1
    ring
  · simp only [Normal.axis_ht, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rcases le_total (y i : ℝ) (x i : ℝ) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
      left
      constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hi
      right
      constructor <;> linarith

/-- One final reflected Cauchy–Schwarz inequality gives the geometric mean
of the two radius factors, with the same absolute constant. -/
theorem two_block_of_equal_radius {C : ℝ} (hC : 0 < C) (h : EqualRadiusBound C) :
    ∀ (S : Type) [MeasurableSpace S] (μ : Measure (Configuration S)) [IsProbabilityMeasure μ],
      IsReflectionPositiveState μ →
      ∀ (x y : Site) (r s : ℕ), 4 * (1 + (max r s : ℝ)) ≤ dist x y →
      ∀ F H : Configuration S → ℝ,
        IsLocalL2 μ (Metric.closedBall x r) F →
        IsLocalL2 μ (Metric.closedBall y s) H →
        |covariance F H μ| ≤ C * Real.sqrt ((1 + (r : ℝ)) * (1 + (s : ℝ))) / dist x y *
          Real.sqrt (variance F μ * variance H μ) := by
  intro S _ μ _ hμ x y r s hd F H hF hH
  have hD : 0 < dist x y := lt_of_lt_of_le (by positivity) hd
  have hr : 2 * (r : ℝ) ≤ dist x y := by
    linarith [le_max_left (r : ℝ) s, Nat.cast_nonneg (α := ℝ) r]
  have hs : 2 * (s : ℝ) ≤ dist x y := by
    linarith [le_max_right (r : ℝ) s, Nat.cast_nonneg (α := ℝ) s]
  obtain ⟨n, k, hx, hy, hop⟩ := exists_midpoint_mirror x y r s hr hs
  have hFF := h.image_le hμ (n.mirror_preserving hμ k) (n.mirror_isometry k)
    (hx.symm ▸ hD) hF
  have hHH := h.image_le hμ (n.mirror_preserving hμ k) (n.mirror_isometry k)
    (hy.symm ▸ hD) hH
  rw [hx] at hFF
  rw [hy] at hHH
  refine geometric_mean_bound hC hD (Nat.cast_nonneg r) (Nat.cast_nonneg s)
    (variance_nonneg F μ) (variance_nonneg H μ) ?_ hFF hHH
  rcases hop with ⟨hx', hy'⟩ | ⟨hy', hx'⟩
  · exact n.covariance_sq_le_of_separated hμ k hx' hy' hF hH
  · rw [covariance_comm F H, mul_comm]
    exact n.covariance_sq_le_of_separated hμ k hy' hx' hH hF

end QFTInfra.LatticeMaximalCorrelation
