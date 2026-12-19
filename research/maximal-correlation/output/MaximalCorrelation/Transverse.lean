module

public import MaximalCorrelation.Dimension
public import MaximalCorrelation.ScalarLag
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transverse averages of an axial difference

Splitting an axial difference into two face-diagonal differences costs a
factor of four. Comparing the two diagonals jointly to the ones on the
other two faces costs a further factor of two.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}

section Joint

variable [IsFiniteMeasure μ] {F : Configuration S → ℝ}

omit [MeasurableSpace S] in
private theorem incr_commute (x y : Site) (F : Configuration S → ℝ) :
    incr x (incr y F) = incr y (incr x F) := by
  simp only [incr, shift_sub, shift_shift, add_comm x y]
  abel

private theorem shift_sum_energy (hμ : IsReflectionPositiveState μ)
    (x : Site) (hF : MemLp F 2 μ) :
    variance (shift x F + F) μ = 4 * variance F μ - variance (incr x F) μ := by
  rw [incr, variance_add (mem_shift hμ x hF) hF, variance_sub (mem_shift hμ x hF) hF,
    var_shift hμ x hF]
  ring

/-- For any three displacements, the pair of diagonals on one face is
controlled by the four diagonals on the other two faces. -/
theorem var_diagonal_pair (hμ : IsReflectionPositiveState μ) (x y z : Site)
    (hF : MemLp F 2 μ) :
    variance (incr (x+y) F) μ + variance (incr (x-y) F) μ ≤
      variance (incr (x+z) F) μ + variance (incr (x-z) F) μ +
      (variance (incr (y+z) F) μ + variance (incr (y-z) F) μ) := by
  let H := incr z F
  have hH : MemLp H 2 μ := mem_incr hμ _ hF
  have hs := var_incr_le hμ x ((mem_shift hμ y hH).add hH)
  have he : incr x (shift y H + H) = shift y (incr x H) + incr x H := by
    simp only [incr, shift_add, shift_sub, shift_shift, add_comm x y]
    abel
  rw [he, shift_sum_energy hμ y (mem_incr hμ x hH), shift_sum_energy hμ y hH] at hs
  unfold H at hs
  have ht := var_incr_le hμ z (mem_incr hμ x (mem_incr hμ y hF))
  rw [incr_commute z x, incr_commute z y, incr_commute x y (incr z F)] at ht
  linarith only [hs, ht, var_incr_incr hμ x y hF, var_incr_incr hμ x z hF,
    var_incr_incr hμ y z hF]

end Joint

variable [IsProbabilityMeasure μ]

/-- The two averaging lengths and the two one-dimensional constants are independent. -/
theorem transverse_from_diagonals (hμ : IsReflectionPositiveState μ)
    {r p L : ℕ} (hp : 2 * r ≤ p) (hL : L = 2 * p)
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M P : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hfirst : ∀ (n : Normal) (a : Site) (G : Configuration S → ℝ),
      Slab μ n p G → |n.ht a| = 2 * (p : ℤ) →
        variance (incr (p • n.v) (avg a M G)) μ ≤
          A / (M : ℝ) * variance (incr (p • n.v) G) μ)
    (hlast : ∀ (d : Fin 3) (hdk : d ≠ k) {ε : ℤ} (he : ε = 1 ∨ ε = -1),
      variance (incr (p • (Normal.diag d k hdk ε he).v)
        (avg (L • (Normal.axis k).v) P F)) μ ≤ B / (P : ℝ) * variance F μ) :
    variance (incr (L • (Normal.axis i).v)
      (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
      (8 * A * B) / ((M : ℝ) * P) * variance F μ := by
  let G := avg (L • (Normal.axis k).v) P F
  have hG : MemLp G 2 μ := mem_avg hμ _ _ hF.memLp
  have hfirst' {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
      variance (incr (p • (Normal.diag i j hij ε he).v)
        (avg (L • (Normal.axis j).v) M G)) μ ≤
        A / (M : ℝ) * variance (incr (p • (Normal.diag i j hij ε he).v) G) μ := by
    have ht : (Normal.diag i j hij ε he).ht (L • (Normal.axis k).v) = 0 := by
      simp [hik, hjk]
    exact hfirst _ _ _ ((hF.slab _ hp).tangent hμ ht P) (diagonal_step_height hij he hL)
  have hpair :
      variance (incr (p • (Normal.diag i j hij 1 (.inl rfl)).v) G) μ +
      variance (incr (p • (Normal.diag i j hij (-1) (.inr rfl)).v) G) μ ≤
      4 * (B / (P : ℝ) * variance F μ) := by
    have hd := add_le_add
      (add_le_add (hlast i hik (Or.inl rfl)) (hlast i hik (Or.inr rfl)))
      (add_le_add (hlast j hjk (Or.inl rfl)) (hlast j hjk (Or.inr rfl)))
    simp only [Normal.diag_v_axis, one_smul, neg_one_smul, smul_add,
      smul_sub, ← sub_eq_add_neg] at hd ⊢
    refine (var_diagonal_pair hμ _ _ (p • (Normal.axis k).v) hG).trans (hd.trans_eq ?_)
    ring
  rw [diagonal_split_axis hij hL]
  refine (var_incr_add hμ _ _ (mem_avg hμ _ _ hG)).trans ?_
  have he := add_le_add (hfirst' (Or.inl rfl)) (hfirst' (Or.inr rfl))
  rw [← mul_add] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hpair
    (by positivity))) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

/-- The two averaging lengths and the two one-dimensional constants are independent. -/
theorem transverse_of_face (hμ : IsReflectionPositiveState μ)
    {r p L : ℕ} (hp : 2 * r ≤ p) (hL : L = 2 * p)
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M P : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hfirst : ∀ (n : Normal) (a : Site) (G : Configuration S → ℝ),
      Slab μ n p G → |n.ht a| = 2 * (p : ℤ) →
        variance (incr (p • n.v) (avg a M G)) μ ≤
          A / (M : ℝ) * variance (incr (p • n.v) G) μ)
    (hlast : ∀ (n m : Normal) (a : Site),
      Slab μ n p F → Slab μ m p F → n.ht a = 2 * (p : ℤ) → a - p • n.v = p • m.v →
        variance (incr (p • n.v) (avg a P F)) μ ≤ B / (P : ℝ) * variance F μ) :
    variance (incr (L • (Normal.axis i).v)
      (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
      (8 * A * B) / ((M : ℝ) * P) * variance F μ := by
  let G := avg (L • (Normal.axis k).v) P F
  have hG : MemLp G 2 μ := mem_avg hμ _ _ hF.memLp
  have hdiag (d : Fin 3) (hdk : d ≠ k) {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
      variance (incr (p • (Normal.diag d k hdk ε he).v) G) μ ≤
        B / (P : ℝ) * variance F μ := by
    let n := Normal.diag k d hdk.symm ε he
    let m := Normal.diag k d hdk.symm (-ε) (by rcases he with rfl | rfl <;> simp)
    have ha : n.ht (L • (Normal.axis k).v) = 2 * (p : ℤ) := by
      simp [n, hL, hdk]
    have hb : L • (Normal.axis k).v - p • n.v = p • m.v := by
      unfold n m
      rw [Normal.diag_v_axis, Normal.diag_v_axis, hL, mul_smul, two_nsmul,
        neg_smul, smul_add, smul_add, smul_neg]
      abel
    have h := hlast n m _ (hF.slab n hp) (hF.slab m hp) ha hb
    unfold n at h
    rcases he with rfl | rfl
    · rw [Normal.diag_v_axis, one_smul, add_comm (Normal.axis d).v,
        ← one_smul ℤ (Normal.axis d).v, ← Normal.diag_v_axis k d hdk.symm 1 (.inl rfl)]
      exact h
    · rw [Normal.diag_v_axis, neg_one_smul, ← sub_eq_add_neg,
        ← neg_sub (Normal.axis k).v (Normal.axis d).v, smul_neg, var_incr_neg hμ _ hG]
      rwa [Normal.diag_v_axis, neg_one_smul, ← sub_eq_add_neg] at h
  exact transverse_from_diagonals hμ hp hL hF i j k hij hik hjk M P hA hfirst hdiag

/-- A uniform final estimate also suffices without using the second normal. -/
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
      (8 * A * B) / ((M : ℝ) * P) * variance F μ := by
  refine transverse_of_face hμ hp hL hF i j k hij hik hjk M P hA hfirst ?_
  intro n _ a hs _ ha _
  exact hlast n a hs (by rw [ha, abs_of_nonneg (by positivity)])

/-- The transverse gradient estimate on a rectangular grid. -/
theorem sharp_transverse (hμ : IsReflectionPositiveState μ)
    {r L : ℕ} (hL : L = 4 * (r + 1))
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M P : ℕ) (hM : 0 < M) (hP : 0 < P) :
    variance (incr (L • (Normal.axis i).v)
      (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
      256 / ((M : ℝ) * P) * variance F μ := by
  let p := 2 * (r + 1)
  have hp : 2 * r ≤ p := by unfold p; omega
  have hLp : L = 2 * p := by unfold p; omega
  refine (transverse_of_diagonal hμ hp hLp hF i j k hij hik hjk M P
    (A := 4) (B := 8) (by norm_num)
    (fun _ _ _ hs ha => hs.tight_oblique_gradient hμ ha hM)
    (fun _ _ hs ha => hs.final_gradient hμ ha hP)).trans_eq ?_
  norm_num

/-- The sharper first lag is available on both faces of the transverse grid. -/
theorem sharp_transverse_224 (hμ : IsReflectionPositiveState μ)
    {r L : ℕ} (hL : L = 4 * (r + 1))
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M P : ℕ) (hM : 0 < M) (hP : 0 < P) :
    variance (incr (L • (Normal.axis i).v)
      (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
      224 / ((M : ℝ) * P) * variance F μ := by
  let p := 2 * (r + 1)
  have hp : 2 * r ≤ p := by unfold p; omega
  have hLp : L = 2 * p := by unfold p; omega
  refine (transverse_of_face hμ hp hLp hF i j k hij hik hjk M P
    (A := 4) (B := 7) (by norm_num)
    (fun _ _ _ hs ha => hs.tight_oblique_gradient hμ ha hM)
    (fun _ _ _ hs ht ha hm => hs.grid_gradient hμ ht ha hm hP)).trans_eq ?_
  norm_num

/-- The last lag estimate costs only two after the reflection projections. -/
theorem scalar_transverse (hμ : IsReflectionPositiveState μ)
    {r L : ℕ} (hL : L = 4 * (r + 1))
    {F : Configuration S → ℝ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (hsym : FaceInvariant F) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M P : ℕ) (hM : 0 < M) (hP : 0 < P) :
    variance (incr (L • (Normal.axis i).v)
      (avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F))) μ ≤
      64 / ((M : ℝ) * P) * variance F μ := by
  let p := 2 * (r + 1)
  have hp : 2 * r ≤ p := by unfold p; omega
  have hLp : L = 2 * p := by unfold p; omega
  refine (transverse_from_diagonals hμ hp hLp hF i j k hij hik hjk M P
    (A := 4) (B := 2) (by norm_num)
    (fun _ _ _ hs ha => hs.tight_oblique_gradient hμ ha hM)
    (by
      intro d hdk ε he
      rw [hLp]
      exact specialized_axis_face hμ hF hsym p hp d k hdk he P hP)).trans_eq ?_
  norm_num

end QFTInfra.LatticeMaximalCorrelation
