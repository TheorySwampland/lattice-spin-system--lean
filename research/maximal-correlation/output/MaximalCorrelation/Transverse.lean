module

public import MaximalCorrelation.Dimension
public import MaximalCorrelation.SharpLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transverse averages of an axial difference

Each of the two face-diagonal decompositions costs a factor of four in
variance. The oblique estimate passes a difference to the last direction,
where the estimate in terms of the original variance suffices.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ]

/-- The two averaging lengths and the two one-dimensional constants are independent. -/
theorem transverse_of_diagonal (hμ : IsReflectionPositiveState μ)
    {r p L : ℕ} (hp : 2 * r ≤ p) (hL : L = 2 * p)
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M P : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hfirst : ∀ (n : Normal) (a : Site) (G : Configuration S → ℝ),
      Slab μ n p G → |n.ht a| = 2 * (p : ℤ) →
        variance (incr (p • n.v) (avg a M G)) μ ≤
          A / (M : ℝ) * variance (incr (p • n.v) G) μ)
    (hlast : ∀ (n : Normal) (a : Site),
      Slab μ n p F → |n.ht a| = 2 * (p : ℤ) →
        variance (incr (p • n.v) (avg a P F)) μ ≤ B / (P : ℝ) * variance F μ) :
    variance (incr (L • (Normal.axis i).v)
      (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
      (16 * A * B) / ((M : ℝ) * P) * variance F μ := by
  let G := avg (L • (Normal.axis k).v) P F
  have hG : MemLp G 2 μ := mem_avg hμ _ _ hF.memLp
  have hdiag (d : Fin 3) (hdk : d ≠ k) {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
      variance (incr (p • (Normal.diag d k hdk ε he).v) G) μ ≤
        B / (P : ℝ) * variance F μ :=
    hlast _ _ (hF.slab _ hp) (diagonal_step_height hdk he hL)
  have hsecond {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
      variance (incr (p • (Normal.diag i j hij ε he).v)
        (avg (L • (Normal.axis j).v) M G)) μ ≤
        A / (M : ℝ) * (4 * (B / (P : ℝ) * variance F μ)) := by
    have ht : (Normal.diag i j hij ε he).ht (L • (Normal.axis k).v) = 0 := by
      simp [hik, hjk]
    refine (hfirst _ _ _ ((hF.slab _ hp).tangent hμ ht P)
      (diagonal_step_height hij he hL)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hi := hdiag i hik (Or.inl rfl)
    rcases he with rfl | rfl
    · rw [diagonal_split_plus hij hik hjk p]
      refine (var_incr_add hμ _ _ hG).trans ?_
      linarith only [hi, hdiag j hjk (Or.inr rfl)]
    · rw [diagonal_split_minus hij hik hjk p]
      refine (var_incr_add hμ _ _ hG).trans ?_
      rw [var_incr_neg hμ _ hG]
      linarith only [hi, hdiag j hjk (Or.inl rfl)]
  rw [diagonal_split_axis hij hL]
  refine (var_incr_add hμ _ _ (mem_avg hμ _ _ hG)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (hsecond (Or.inl rfl)) (hsecond (Or.inr rfl))) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

/-- The transverse gradient estimate on a rectangular grid. -/
theorem sharp_transverse (hμ : IsReflectionPositiveState μ)
    {r L : ℕ} (hL : L = 4 * (r + 1))
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M P : ℕ) (hM : 0 < M) (hP : 0 < P) :
    variance (incr (L • (Normal.axis i).v)
      (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
      768 / ((M : ℝ) * P) * variance F μ := by
  let p := 2 * (r + 1)
  have hp : 2 * r ≤ p := by unfold p; omega
  have hLp : L = 2 * p := by unfold p; omega
  refine (transverse_of_diagonal hμ hp hLp hF i j k hij hik hjk M P
    (A := 6) (B := 8) (by norm_num)
    (fun _ _ _ hs ha => hs.oblique_gradient hμ ha hM)
    (fun _ _ hs ha => hs.final_gradient hμ ha hP)).trans_eq ?_
  norm_num

end QFTInfra.LatticeMaximalCorrelation
