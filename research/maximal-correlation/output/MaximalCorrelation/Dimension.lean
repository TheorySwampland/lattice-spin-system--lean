module

public import MaximalCorrelation.Shift
public import MaximalCorrelation.Axis
public import MaximalCorrelation.Average
public import MaximalCorrelation.Energy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a single normal to three-dimensional averages

A tangential average leaves the height support unchanged. A long axial step
splits into two shorter face-diagonal steps which meet the second axis.
Each diagonal then splits into two diagonals meeting the third axis. At each
stage the directions of the remaining averages are tangent to the mirror.
The final coefficient is `16 ^ 3 * 4 ^ 3`. The three factors of four come
from the two splits and the final variance bound for an increment.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F : Configuration S → ℝ} {r p L N : ℕ}

/-- The single-normal estimate used at each of the three stages. -/
def LineGradient (μ : Measure (Configuration S)) : Prop :=
  ∀ (n : Normal) (p : ℕ) (a : Site) (N : ℕ) (G : Configuration S → ℝ),
    0 < p → |n.ht a| = 2 * (p : ℤ) → 0 < N → Slab μ n p G →
      variance (incr (p • n.v) (avg a N G)) μ ≤
        16 / (N : ℝ) * variance (incr (p • n.v) G) μ

theorem IsLocalL2.slab (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (n : Normal) (hp : 2 * r ≤ p) : Slab μ n p F := by
  refine ⟨_, site_closedBall_finite _ _, ?_, hF⟩
  intro x hx
  have h : |(n.ht x : ℝ)| ≤ (p : ℝ) :=
    (n.bound x).trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (by exact_mod_cast hp))
  exact_mod_cast h

/-- All translates in a tangential average belong to a common finite slab. -/
theorem Slab.tangent {n : Normal} (h : Slab μ n p F)
    (hμ : IsReflectionPositiveState μ) {a : Site} (ha : n.ht a = 0) (N : ℕ) :
    Slab μ n p (avg a N F) := by
  obtain ⟨A, hA, hs, hF⟩ := h
  let B (i : ℕ) := (i • a + ·) '' A
  refine ⟨⋃ i ∈ (range N : Set ℕ), B i, (range N).finite_toSet.biUnion
    (fun i _ => hA.image _), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
    simpa only [map_add, map_nsmul, ha, smul_zero, zero_add] using hs y hy
  · unfold avg line
    apply IsLocalL2.smul
    apply IsLocalL2.sum
    intro i hi
    exact (hF.shift_image hμ _).mono (Set.subset_biUnion_of_mem (u := B) hi)

private theorem diagonal_step_height {i j : Fin 3} (h : i ≠ j) {ε : ℤ}
    (he : ε = 1 ∨ ε = -1) (hL : L = 2 * p) :
    |(Normal.diag i j h ε he).ht (L • (Normal.axis j).v)| = 2 * (p : ℤ) := by
  rcases he with rfl | rfl <;> simp [h, hL]

private theorem diagonal_split_axis {i j : Fin 3} (h : i ≠ j) (hL : L = 2 * p) :
    L • (Normal.axis i).v =
      p • (Normal.diag i j h 1 (.inl rfl)).v +
      p • (Normal.diag i j h (-1) (.inr rfl)).v := by
  rw [hL, mul_smul, two_nsmul, Normal.diag_v_axis, Normal.diag_v_axis,
    one_smul, neg_one_smul, smul_add, smul_add, smul_neg]
  abel

private theorem diagonal_split_plus {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (p : ℕ) :
    p • (Normal.diag i j hij 1 (.inl rfl)).v =
      p • (Normal.diag i k hik 1 (.inl rfl)).v +
      p • (Normal.diag j k hjk (-1) (.inr rfl)).v := by
  simp only [Normal.diag_v_axis, one_smul, neg_one_smul, smul_add, smul_neg]
  abel

private theorem diagonal_split_minus {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (p : ℕ) :
    p • (Normal.diag i j hij (-1) (.inr rfl)).v =
      p • (Normal.diag i k hik 1 (.inl rfl)).v +
      -(p • (Normal.diag j k hjk 1 (.inl rfl)).v) := by
  simp only [Normal.diag_v_axis, one_smul, neg_one_smul, smul_add, smul_neg]
  abel

section Estimate

variable [IsProbabilityMeasure μ]

/-- The third direction reduces the last diagonal to an unaveraged increment. -/
private theorem LineGradient.last (hline : LineGradient μ)
    (hμ : IsReflectionPositiveState μ) (hp : 2 * r ≤ p) (hp' : 0 < p)
    (hL : L = 2 * p) (hN : 0 < N) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    {i k : Fin 3} (hik : i ≠ k) {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    variance (incr (p • (Normal.diag i k hik ε he).v)
      (avg (L • (Normal.axis k).v) N F)) μ ≤
      16 / (N : ℝ) * (4 * variance F μ) := by
  refine (hline _ _ _ _ _ hp' (diagonal_step_height hik he hL) hN
    (hF.slab _ hp)).trans ?_
  exact mul_le_mul_of_nonneg_left (var_incr_le hμ _ hF.memLp) (by positivity)

/-- Each sign in the second direction leads to two diagonals in the third. -/
private theorem LineGradient.second (hline : LineGradient μ)
    (hμ : IsReflectionPositiveState μ) (hp : 2 * r ≤ p) (hp' : 0 < p)
    (hL : L = 2 * p) (hN : 0 < N) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    variance (incr (p • (Normal.diag i j hij ε he).v)
      (avg (L • (Normal.axis j).v) N (avg (L • (Normal.axis k).v) N F))) μ ≤
      16 / (N : ℝ) * (4 * (16 / (N : ℝ) * (4 * variance F μ))) := by
  have ht : (Normal.diag i j hij ε he).ht (L • (Normal.axis k).v) = 0 := by
    simp [hik, hjk]
  refine (hline _ _ _ _ _ hp' (diagonal_step_height hij he hL) hN
    ((hF.slab _ hp).tangent hμ ht N)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hG := mem_avg hμ (L • (Normal.axis k).v) N hF.memLp
  have hi := hline.last hμ hp hp' hL hN hF hik (Or.inl rfl)
  rcases he with rfl | rfl
  · rw [diagonal_split_plus hij hik hjk p]
    refine (var_incr_add hμ _ _ hG).trans ?_
    linarith only [hi, hline.last hμ hp hp' hL hN hF hjk (Or.inr rfl)]
  · rw [diagonal_split_minus hij hik hjk p]
    refine (var_incr_add hμ _ _ hG).trans ?_
    rw [var_incr_neg hμ _ hG]
    linarith only [hi, hline.last hμ hp hp' hL hN hF hjk (Or.inl rfl)]

/-- An arbitrary ordering of the three axes with differentiation along the first. -/
private theorem LineGradient.ordered (hline : LineGradient μ)
    (hμ : IsReflectionPositiveState μ) (hL : L = 4 * (r + 1)) (hN : 0 < N)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    variance (incr (L • (Normal.axis i).v)
      (avg (L • (Normal.axis i).v) N (avg (L • (Normal.axis j).v) N
        (avg (L • (Normal.axis k).v) N F)))) μ ≤
      262144 / (N : ℝ) ^ 3 * variance F μ := by
  let p := 2 * (r + 1)
  have hp : 2 * r ≤ p := by unfold p; omega
  have hp' : 0 < p := by unfold p; omega
  have hLp : L = 2 * p := by unfold p; omega
  have htj : (Normal.axis i).ht (L • (Normal.axis j).v) = 0 := by simp [hij]
  have htk : (Normal.axis i).ht (L • (Normal.axis k).v) = 0 := by simp [hik]
  have hti : |(Normal.axis i).ht (L • (Normal.axis i).v)| = 2 * (L : ℤ) := by
    rw [Normal.ht_nsmul_v, abs_of_nonneg (by positivity)]
  have hs := ((hF.slab (Normal.axis i) (p := L) (by omega)).tangent hμ htk N).tangent hμ htj N
  refine (hline _ _ _ _ _ (by omega) hti hN hs).trans ?_
  have hG := mem_avg hμ (L • (Normal.axis j).v) N
    (mem_avg hμ (L • (Normal.axis k).v) N hF.memLp)
  rw [diagonal_split_axis hij hLp]
  have h := var_incr_add hμ (p • (Normal.diag i j hij 1 (.inl rfl)).v)
    (p • (Normal.diag i j hij (-1) (.inr rfl)).v) hG
  have h₁ := hline.second hμ hp hp' hLp hN hF hij hik hjk (Or.inl rfl)
  have h₂ := hline.second hμ hp hp' hLp hN hF hij hik hjk (Or.inr rfl)
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add h₁ h₂) (by norm_num))) (by positivity : 0 ≤ 16 / (N : ℝ))).trans_eq ?_
  ring

/-- The variance of one gradient of the three-dimensional average decays as
the reciprocal of the number of sampled sites. -/
theorem cube_gradient (hμ : IsReflectionPositiveState μ) (hline : LineGradient μ)
    {r L N : ℕ} (hL : L = 4 * (r + 1)) (hN : 0 < N)
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i : Fin 3) :
    variance (incr (L • (Normal.axis i).v) (cube L N F)) μ ≤
      262144 / (N : ℝ) ^ 3 * variance F μ := by
  unfold cube
  fin_cases i
  · exact hline.ordered hμ hL hN hF (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
  · rw [avg_comm]
    exact hline.ordered hμ hL hN hF (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide)
  · rw [avg_comm _ _ N N F, avg_comm]
    exact hline.ordered hμ hL hN hF (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide)

end Estimate

end QFTInfra.LatticeMaximalCorrelation
