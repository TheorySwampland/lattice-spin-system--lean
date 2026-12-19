module

public import MaximalCorrelation.Projection
import Mathlib.Tactic.Ring

/-!
# Cubic averaging by eight elementary projections

Each triple of half-averages over the two diagonal mirrors and a coordinate
mirror supplies both coordinate sign changes and the transposition. After
two triples only three cosets of the stabilizing transposition remain.
Weights two thirds and one half give these cosets equal mass.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

variable {S : Type}

/-- The initial axis is `i`. Each face containing it is used with both signs.
The last two blends complete the permutation average. -/
def symmetrize (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (F : Configuration S → ℝ) : Configuration S → ℝ :=
  let x := Normal.axis i
  let a := Normal.diag i j hij (-1) (Or.inr rfl)
  let a' := Normal.diag i j hij 1 (Or.inl rfl)
  let b := Normal.diag i k hik (-1) (Or.inr rfl)
  let b' := Normal.diag i k hik 1 (Or.inl rfl)
  let G := x.blend (1 / 2) (a'.blend (1 / 2) (a.blend (1 / 2) F))
  let H := x.blend (1 / 2) (b'.blend (1 / 2) (b.blend (1 / 2) G))
  b.blend (1 / 2) (a.blend (2 / 3) H)

namespace Cubic

private def pull (t : Site → Site) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  fun ω => F (ω ∘ t)

private def mix (t : Site → Site) (w : ℝ) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  (1 - w) • F + w • pull t F

private def flip (i : Fin 3) : Site → Site := axisReflection i 0

private def trans (i j : Fin 3) : Site → Site := diagonalReflection i j (-1) 0

private def negTrans (i j : Fin 3) : Site → Site := diagonalReflection i j 1 0

private def plane (i j : Fin 3) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  mix (flip i) (1 / 2) (mix (negTrans i j) (1 / 2) (mix (trans i j) (1 / 2) F))

private theorem reflect_pull (n : Normal) (F : Configuration S → ℝ) :
    n.reflect 0 F = pull (n.mirror 0) F := rfl

private theorem blend_mix (n : Normal) (w : ℝ) (F : Configuration S → ℝ) :
    n.blend w F = mix (n.mirror 0) w F := rfl

private theorem symmetrize_eq (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (F : Configuration S → ℝ) :
    symmetrize i j k hij hik F =
      mix (trans i k) (1 / 2) (mix (trans i j) (2 / 3) (plane i k (plane i j F))) := by
  simp only [symmetrize, blend_mix, Normal.axis_mirror, Normal.diag_mirror]
  rfl

private theorem pull_pull (s t : Site → Site) (F : Configuration S → ℝ) :
    pull s (pull t F) = pull (s ∘ t) F := rfl

private theorem pull_twice {s : Site → Site} (hs : Function.Involutive s)
    (F : Configuration S → ℝ) : pull s (pull s F) = F := by
  funext ω
  apply congrArg F
  funext x
  exact congrArg ω (hs x)

private theorem fixed_half {s : Site → Site} (hs : Function.Involutive s)
    (F : Configuration S → ℝ) : pull s (mix s (1 / 2) F) = mix s (1 / 2) F := by
  change (1 - (1 / 2 : ℝ)) • pull s F + (1 / 2 : ℝ) • pull s (pull s F) = _
  rw [pull_twice hs, mix, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, add_comm]

private theorem fixed_mix {s t u : Site → Site} (w : ℝ) {F : Configuration S → ℝ}
    (hs : pull s F = F) (hu : pull u F = F) (hc : s ∘ t = t ∘ u) :
    pull s (mix t w F) = mix t w F := by
  change (1 - w) • pull s F + w • pull s (pull t F) = _
  rw [hs, pull_pull, hc, ← pull_pull, hu]
  rfl

private theorem flip_inv (i : Fin 3) : Function.Involutive (flip i) := by
  simpa only [Normal.axis_mirror, flip] using (Normal.axis i).mirror_involutive 0

private theorem trans_inv {i j : Fin 3} (hij : i ≠ j) : Function.Involutive (trans i j) := by
  simpa only [Normal.diag_mirror, trans] using
    (Normal.diag i j hij (-1) (Or.inr rfl)).mirror_involutive 0

private theorem negTrans_inv {i j : Fin 3} (hij : i ≠ j) : Function.Involutive (negTrans i j) := by
  simpa only [Normal.diag_mirror, negTrans] using
    (Normal.diag i j hij 1 (Or.inl rfl)).mirror_involutive 0

private theorem trans_neg_comm {i j : Fin 3} (hij : i ≠ j) :
    trans i j ∘ negTrans i j = negTrans i j ∘ trans i j := by
  funext x l
  by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp [trans, negTrans, diagonalReflection, hi, hj, hij.symm]

private theorem trans_flip {i j : Fin 3} (hij : i ≠ j) :
    trans i j ∘ flip i = flip i ∘ negTrans i j := by
  funext x l
  by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp [trans, flip, negTrans, diagonalReflection, axisReflection,
      hi, hj, hij.symm]

private theorem flip_trans {i j : Fin 3} (hij : i ≠ j) :
    flip i ∘ trans i j = trans i j ∘ flip j := by
  funext x l
  by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp [trans, flip, diagonalReflection, axisReflection,
      hi, hj, hij, hij.symm]

private theorem trans_reverse {i j : Fin 3} (hij : i ≠ j) : trans j i = trans i j := by
  funext x l
  by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp [trans, diagonalReflection, hi, hj, hij, hij.symm]

private theorem flip_comm {i k : Fin 3} (hik : i ≠ k) : flip k ∘ flip i = flip i ∘ flip k := by
  funext x l
  by_cases hi : l = i <;> by_cases hk : l = k <;>
    simp [flip, axisReflection, hi, hk, hik, hik.symm]

private theorem outside_comm {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (ε : ℤ) :
    flip k ∘ diagonalReflection i j ε 0 = diagonalReflection i j ε 0 ∘ flip k := by
  funext x l
  by_cases hk : l = k
  · subst l
    simp [flip, axisReflection, diagonalReflection, hik.symm, hjk.symm]
  · simp [flip, axisReflection, diagonalReflection, hk, hik, hjk]

private theorem trans_conjugate {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    trans i j ∘ trans i k ∘ trans i j = trans j k := by
  funext x l
  by_cases hi : l = i
  · subst l
    simp [trans, diagonalReflection, hij, hik, hjk, hij.symm]
  by_cases hj : l = j
  · subst l
    simp [trans, diagonalReflection, hij.symm, hik.symm, hjk.symm]
  by_cases hk : l = k
  · subst l
    simp [trans, diagonalReflection, hik.symm, hjk.symm]
  · simp [trans, diagonalReflection, hi, hj, hk]

variable {i j k : Fin 3} {F : Configuration S → ℝ}

private theorem flip_second (hij : i ≠ j) (hx : pull (flip i) F = F)
    (ha : pull (trans i j) F = F) : pull (flip j) F = F := by
  have h := flip_trans hij.symm
  rw [trans_reverse hij] at h
  calc
    _ = pull (flip j) (pull (trans i j) F) := by rw [ha]
    _ = _ := by rw [pull_pull, h, ← pull_pull, hx, ha]

private theorem plane_fixed (hij : i ≠ j) (F : Configuration S → ℝ) :
    pull (trans i j) (plane i j F) = plane i j F ∧
    pull (flip i) (plane i j F) = plane i j F ∧
    pull (flip j) (plane i j F) = plane i j F := by
  let G := mix (trans i j) (1 / 2) F
  let H := mix (negTrans i j) (1 / 2) G
  have ha : pull (trans i j) G = G := fixed_half (trans_inv hij) F
  have ha' : pull (negTrans i j) H = H := fixed_half (negTrans_inv hij) G
  have hab : pull (trans i j) H = H := fixed_mix _ ha ha (trans_neg_comm hij)
  have hs : pull (trans i j) (plane i j F) = plane i j F :=
    fixed_mix _ hab ha' (trans_flip hij)
  have hx : pull (flip i) (plane i j F) = plane i j F := fixed_half (flip_inv i) H
  exact ⟨hs, hx, flip_second hij hx hs⟩

private theorem plane_outside (hik : i ≠ k) (hjk : j ≠ k) (hk : pull (flip k) F = F) :
    pull (flip k) (plane i j F) = plane i j F := by
  have h := fixed_mix (1 / 2) hk hk (outside_comm hik hjk (-1))
  have h' := fixed_mix (1 / 2) h h (outside_comm hik hjk 1)
  exact fixed_mix _ h' h' (flip_comm hik)

private theorem finish_trans (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hb : pull (trans i k) F = F) :
    let H := mix (trans i k) (1 / 2) (mix (trans i j) (2 / 3) F)
    pull (trans i j) H = H := by
  let a := trans i j
  let b := trans i k
  have braid : a ∘ b ∘ a = b ∘ a ∘ b := by
    dsimp only [a, b]
    rw [trans_conjugate hij hik hjk, trans_conjugate hik hij hjk.symm, trans_reverse hjk]
  have hba : pull a (pull b (pull a F)) = pull b (pull a F) := by
    rw [pull_pull b a, pull_pull a (b ∘ a), braid, ← pull_pull, ← pull_pull, hb]
    rfl
  have h : mix b (1 / 2) (mix a (2 / 3) F) =
      (1 / 3 : ℝ) • F + (1 / 3 : ℝ) • pull a F + (1 / 3 : ℝ) • pull b (pull a F) := by
    have he : pull b (mix a (2 / 3) F) =
        (1 - 2 / 3 : ℝ) • pull b F + (2 / 3 : ℝ) • pull b (pull a F) := rfl
    rw [mix, he, hb, mix]
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change pull a (mix b (1 / 2) (mix a (2 / 3) F)) = mix b (1 / 2) (mix a (2 / 3) F)
  rw [h]
  change (1 / 3 : ℝ) • pull a F + (1 / 3 : ℝ) • pull a (pull a F) +
    (1 / 3 : ℝ) • pull a (pull b (pull a F)) = _
  rw [hba, pull_twice (trans_inv hij), add_comm ((1 / 3 : ℝ) • pull a F)]

private theorem finish_flip (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : pull (flip i) F = F) (hy : pull (flip j) F = F) (hz : pull (flip k) F = F) :
    let H := mix (trans i k) (1 / 2) (mix (trans i j) (2 / 3) F)
    pull (flip i) H = H := by
  have hx' := fixed_mix (2 / 3) hx hy (flip_trans hij)
  have hz' := fixed_mix (2 / 3) hz hz (outside_comm hik hjk (-1))
  exact fixed_mix _ hx' hz' (flip_trans hik)

private theorem fixed_all_trans (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : pull (trans i j) F = F) (hb : pull (trans i k) F = F)
    (u v : Fin 3) (huv : u ≠ v) : pull (trans u v) F = F := by
  have hc : pull (trans j k) F = F := by
    rw [← trans_conjugate hij hik hjk, ← pull_pull, ← pull_pull, ha, hb, ha]
  have cover : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ u, u = i ∨ u = j ∨ u = k := by
    decide
  have hu := cover i j k hij hik hjk u
  have hv := cover i j k hij hik hjk v
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · contradiction
  · exact ha
  · exact hb
  · rw [trans_reverse hij, ha]
  · contradiction
  · exact hc
  · rw [trans_reverse hik, hb]
  · rw [trans_reverse hjk, hc]
  · contradiction

private theorem fixed_faces (i : Fin 3) (hx : pull (flip i) F = F)
    (ht : ∀ u v : Fin 3, u ≠ v → pull (trans u v) F = F) : FaceInvariant F := by
  intro u v huv ε hε
  rw [reflect_pull, Normal.diag_mirror]
  rcases hε with rfl | rfl
  · have hu : pull (flip u) F = F := by
      by_cases hi : i = u
      · rwa [← hi]
      · exact flip_second hi hx (ht i u hi)
    change pull (negTrans u v) F = F
    rw [← pull_twice (flip_inv u) (pull (negTrans u v) F), pull_pull (flip u) (negTrans u v),
      ← trans_flip huv, ← pull_pull, hu, ht u v huv, hu]
  · exact ht u v huv

end Cubic

open Cubic in
/-- The eight projections leave every central face mirror and the original
coordinate mirror invariant. -/
theorem symmetrize_invariant (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : Configuration S → ℝ) :
    FaceInvariant (symmetrize i j k hij hik F) ∧
    (Normal.axis i).reflect 0 (symmetrize i j k hij hik F) = symmetrize i j k hij hik F := by
  rw [symmetrize_eq, reflect_pull, Normal.axis_mirror]
  let G := plane i j F
  let H := plane i k G
  let K := mix (trans i k) (1 / 2) (mix (trans i j) (2 / 3) H)
  have hy : pull (Cubic.flip j) G = G := (plane_fixed hij F).2.2
  obtain ⟨hb, hx, hz⟩ := plane_fixed hik G
  have hy' : pull (Cubic.flip j) H = H := plane_outside hij hjk.symm hy
  have hx' : pull (Cubic.flip i) K = K := finish_flip hij hik hjk hx hy' hz
  have ha' : pull (trans i j) K = K := finish_trans hij hik hjk hb
  have hb' : pull (trans i k) K = K := fixed_half (trans_inv hik) _
  exact ⟨fixed_faces i hx' (fixed_all_trans hij hik hjk ha' hb'), hx'⟩

end QFTInfra.LatticeMaximalCorrelation
