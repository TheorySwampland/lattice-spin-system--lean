module

public import MaximalCorrelation.Geometry
import Mathlib.Tactic.Ring

/-!
# Coordinate and face-diagonal normals

At offset zero each mirror is a signed permutation of the coordinates.
At arbitrary offset the affine formula agrees with the corresponding
reflection in the hypotheses of the theorem.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

theorem signedPermutation_isometry (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : Isometry (signedPermutation π ε) := by
  apply Isometry.of_dist_eq
  intro x y
  have h (i : Fin 3) : dist (signedPermutation π ε x i) (signedPermutation π ε y i) =
      dist (x (π i)) (y (π i)) := by
    rcases hε i with hi | hi <;> simp [signedPermutation, hi, dist_neg_neg]
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [h]
    exact dist_le_pi_dist _ _ _
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [← h]
    exact dist_le_pi_dist _ _ _

namespace Normal

def axisHeight (i : Fin 3) : Site →+ ℤ :=
  AddMonoidHom.mk' (fun x => 2 * x i) (by intros; simp only [Pi.add_apply, mul_add])

private def axisSign (i l : Fin 3) : ℤ := if l = i then -1 else 1

private theorem axisSign_mem (i l : Fin 3) : axisSign i l = 1 ∨ axisSign i l = -1 := by
  unfold axisSign
  split <;> simp

private theorem axis_linear (i : Fin 3) :
    (fun x : Site => x - axisHeight i x • (Pi.single i 1 : Site)) =
      signedPermutation (Equiv.refl _) (axisSign i) := by
  funext x l
  change x l - (2 * x i) • (Pi.single i 1 : Site) l = axisSign i l * x l
  by_cases hl : l = i
  · subst l
    simp [axisSign]
    ring
  · simp [axisSign, hl]

private theorem axis_affine (i : Fin 3) (k : ℤ) :
    (fun x : Site => x + (k - axisHeight i x) • (Pi.single i 1 : Site)) =
      axisReflection i k := by
  funext x l
  change x l + (k - 2 * x i) • (Pi.single i 1 : Site) l = axisReflection i k x l
  by_cases hl : l = i
  · subst l
    simp [axisReflection]
    ring
  · simp [Pi.single_eq_of_ne hl, axisReflection, Function.update_of_ne hl]

/-- The coordinate normal, with height twice the corresponding coordinate. -/
def axis (i : Fin 3) : Normal where
  v := Pi.single i 1
  ht := axisHeight i
  ht_v := by
    change 2 * (Pi.single i 1 : Site) i = 2
    simp
  isom := by
    rw [axis_linear]
    exact signedPermutation_isometry _ _ (axisSign_mem i)
  unit := by
    refine (dist_pi_eq_iff zero_lt_one).mpr ⟨⟨i, ?_⟩, ?_⟩
    · rw [Int.dist_eq]
      simp
    · intro l
      rw [Int.dist_eq, Pi.single_apply]
      split <;> simp
  bound := by
    intro x
    change |((2 * x i : ℤ) : ℝ)| ≤ 2 * dist x 0
    rw [Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (coord_le_dist_zero _ _) (by norm_num)
  symm := by
    intro S _ μ hμ
    rw [axis_linear]
    exact hμ.cubic _ _ (axisSign_mem i)
  rp := by
    intro S _ μ hμ k
    rw [axis_affine]
    exact hμ.axis i k

@[simp] theorem axis_v (i : Fin 3) : (axis i).v = Pi.single i 1 := rfl

@[simp] theorem axis_ht (i : Fin 3) (x : Site) : (axis i).ht x = 2 * x i := rfl

theorem axis_mirror (i : Fin 3) (k : ℤ) : (axis i).mirror k = axisReflection i k :=
  axis_affine i k

def diagHeight (i j : Fin 3) (ε : ℤ) : Site →+ ℤ :=
  AddMonoidHom.mk' (fun x => x i + ε * x j) (by
    intros
    simp only [Pi.add_apply]
    ring)

private def diagSign (i j : Fin 3) (ε : ℤ) (l : Fin 3) : ℤ :=
  if l = i ∨ l = j then -ε else 1

private theorem diagSign_mem (i j : Fin 3) (ε : ℤ) (he : ε = 1 ∨ ε = -1) (l : Fin 3) :
    diagSign i j ε l = 1 ∨ diagSign i j ε l = -1 := by
  unfold diagSign
  split
  · rcases he with rfl | rfl <;> simp
  · simp

private theorem diag_linear (i j : Fin 3) (h : i ≠ j) (ε : ℤ) (he : ε = 1 ∨ ε = -1) :
    (fun x : Site => x - diagHeight i j ε x • (Pi.single i 1 + Pi.single j ε : Site)) =
      signedPermutation (Equiv.swap i j) (diagSign i j ε) := by
  funext x l
  change x l - (x i + ε * x j) • (Pi.single i 1 + Pi.single j ε : Site) l =
    diagSign i j ε l * x (Equiv.swap i j l)
  by_cases hi : l = i
  · subst l
    simp [diagSign, h]
  by_cases hj : l = j
  · subst l
    rcases he with rfl | rfl <;> simp [diagSign, h.symm]
  · simp [diagSign, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem diag_affine (i j : Fin 3) (h : i ≠ j) (ε : ℤ) (he : ε = 1 ∨ ε = -1) (k : ℤ) :
    (fun x : Site => x + (k - diagHeight i j ε x) • (Pi.single i 1 + Pi.single j ε : Site)) =
      diagonalReflection i j ε k := by
  funext x l
  change x l + (k - (x i + ε * x j)) • (Pi.single i 1 + Pi.single j ε : Site) l =
    diagonalReflection i j ε k x l
  by_cases hi : l = i
  · subst l
    simp [diagonalReflection, h]
    ring
  by_cases hj : l = j
  · subst l
    rcases he with rfl | rfl <;> simp [diagonalReflection, h.symm] <;> ring
  · simp [diagonalReflection, hi, hj]

/-- The two possible face-diagonal normals of a pair of coordinates. -/
def diag (i j : Fin 3) (h : i ≠ j) (ε : ℤ) (he : ε = 1 ∨ ε = -1) : Normal where
  v := Pi.single i 1 + Pi.single j ε
  ht := diagHeight i j ε
  ht_v := by
    change (Pi.single i 1 + Pi.single j ε : Site) i +
      ε * (Pi.single i 1 + Pi.single j ε : Site) j = 2
    rcases he with rfl | rfl <;> norm_num [h, h.symm]
  isom := by
    rw [diag_linear i j h ε he]
    exact signedPermutation_isometry _ _ (diagSign_mem i j ε he)
  unit := by
    refine (dist_pi_eq_iff zero_lt_one).mpr ⟨⟨i, ?_⟩, ?_⟩
    · rw [Int.dist_eq]
      simp [h]
    · intro l
      rw [Int.dist_eq]
      by_cases hi : l = i
      · subst l
        simp [h]
      by_cases hj : l = j
      · subst l
        rcases he with rfl | rfl <;> simp [h.symm]
      · simp [hi, hj]
  bound := by
    intro x
    change |((x i + ε * x j : ℤ) : ℝ)| ≤ 2 * dist x 0
    rw [Int.cast_add, Int.cast_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (coord_le_dist_zero x i) ?_)
    have hε : |(ε : ℝ)| = 1 := by rcases he with rfl | rfl <;> simp
    rw [abs_mul, hε, one_mul]
    exact coord_le_dist_zero x j
  symm := by
    intro S _ μ hμ
    rw [diag_linear i j h ε he]
    exact hμ.cubic _ _ (diagSign_mem i j ε he)
  rp := by
    intro S _ μ hμ k
    rw [diag_affine i j h ε he]
    exact hμ.diagonal i j h ε he k

@[simp] theorem diag_v (i j : Fin 3) (h : i ≠ j) (ε : ℤ) (he : ε = 1 ∨ ε = -1) :
    (diag i j h ε he).v = Pi.single i 1 + Pi.single j ε := rfl

theorem diag_v_axis (i j : Fin 3) (h : i ≠ j) (ε : ℤ) (he : ε = 1 ∨ ε = -1) :
    (diag i j h ε he).v = (axis i).v + ε • (axis j).v := by
  rw [diag_v, axis_v, axis_v]
  congr 1
  funext l
  by_cases hl : l = j <;> simp [hl]

@[simp] theorem diag_ht (i j : Fin 3) (h : i ≠ j) (ε : ℤ) (he : ε = 1 ∨ ε = -1)
    (x : Site) : (diag i j h ε he).ht x = x i + ε * x j := rfl

theorem diag_mirror (i j : Fin 3) (h : i ≠ j) (ε : ℤ) (he : ε = 1 ∨ ε = -1) (k : ℤ) :
    (diag i j h ε he).mirror k = diagonalReflection i j ε k :=
  diag_affine i j h ε he k

end Normal
end QFTInfra.LatticeMaximalCorrelation
