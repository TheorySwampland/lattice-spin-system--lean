module

public import MaximalCorrelation.Normal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometry of lattice reflections

The sup metric makes every axial and face-diagonal step a unit step. The
reflection offset is integral even when a mirror cuts a coordinate bond.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory

theorem site_closedBall_finite (x : Site) (r : ℝ) : (Metric.closedBall x r).Finite :=
  (isCompact_closedBall x r).finite_of_discrete

theorem coord_le_dist (x y : Site) (i : Fin 3) : |(x i : ℝ) - y i| ≤ dist x y := by
  rw [← Int.dist_eq]
  exact dist_le_pi_dist x y i

theorem coord_le_dist_zero (x : Site) (i : Fin 3) : |(x i : ℝ)| ≤ dist x 0 := by
  simpa using coord_le_dist x 0 i

theorem exists_dist_eq_coord (x y : Site) : ∃ i : Fin 3, dist x y = |(x i : ℝ) - y i| := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun i : Fin 3 => nndist (x i) (y i))
  refine ⟨i, ?_⟩
  rw [dist_pi_def, hi, ← Int.dist_eq]
  rfl

theorem dist_zsmul_zero (k : ℤ) (x : Site) : dist (k • x) 0 = |(k : ℝ)| * dist x 0 := by
  have h (i : Fin 3) : dist ((k • x) i) ((0 : Site) i) = |(k : ℝ)| * |(x i : ℝ)| := by
    rw [Int.dist_eq, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Int.cast_mul,
      Pi.zero_apply, Int.cast_zero, sub_zero, abs_mul]
  refine le_antisymm ?_ ?_
  · apply (dist_pi_le_iff (mul_nonneg (abs_nonneg _) dist_nonneg)).mpr
    intro i
    rw [h]
    exact mul_le_mul_of_nonneg_left (coord_le_dist_zero x i) (abs_nonneg _)
  · obtain ⟨i, hi⟩ := exists_dist_eq_coord x 0
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at hi
    rw [hi, ← h]
    exact dist_le_pi_dist _ _ _

namespace Normal

variable (n : Normal)

@[simp] theorem ht_zsmul_v (k : ℤ) : n.ht (k • n.v) = 2 * k := by
  rw [map_zsmul, n.ht_v, zsmul_eq_mul, Int.cast_id, mul_comm]

@[simp] theorem ht_nsmul_v (k : ℕ) : n.ht (k • n.v) = 2 * k := by
  rw [map_nsmul, n.ht_v, nsmul_eq_mul, mul_comm]

@[simp] theorem ht_mirror (k : ℤ) (x : Site) : n.ht (n.mirror k x) = 2 * k - n.ht x := by
  rw [mirror, map_add, n.ht_zsmul_v]
  ring

theorem mirror_involutive (k : ℤ) : Function.Involutive (n.mirror k) := by
  intro x
  change n.mirror k x + (k - n.ht (n.mirror k x)) • n.v = x
  rw [n.ht_mirror, mirror, add_assoc, ← add_smul,
    show k - n.ht x + (k - (2 * k - n.ht x)) = 0 by ring, zero_smul, add_zero]

@[simp] theorem mirror_mirror (k : ℤ) (x : Site) : n.mirror k (n.mirror k x) = x :=
  n.mirror_involutive k x

theorem mirror_eq (k : ℤ) (x : Site) : n.mirror k x = k • n.v + (x - n.ht x • n.v) := by
  rw [mirror, sub_smul]
  abel

@[simp] theorem mirror_zero (x : Site) : n.mirror 0 x = x - n.ht x • n.v := by
  rw [n.mirror_eq, zero_smul, zero_add]

theorem mirror_isometry (k : ℤ) : Isometry (n.mirror k) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [n.mirror_eq, n.mirror_eq, dist_add_left]
  exact n.isom.dist_eq x y

theorem mirror_preserving {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    (hμ : IsReflectionPositiveState μ) (k : ℤ) :
    MeasurePreserving (fun ω => ω ∘ n.mirror k) μ μ := by
  rw [show n.mirror k = fun x => k • n.v + (x - n.ht x • n.v) from funext (n.mirror_eq k)]
  exact (n.symm hμ).comp (hμ.stationary (k • n.v))

theorem mirror_positive {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    (hμ : IsReflectionPositiveState μ) (k : ℤ) :
    ReflectionPositive μ {x | k ≤ n.ht x} (n.mirror k) :=
  n.rp hμ k

@[simp] theorem dist_zsmul_v (k : ℤ) : dist (k • n.v) 0 = |(k : ℝ)| := by
  rw [dist_zsmul_zero, n.unit, mul_one]

theorem dist_mirror (k : ℤ) (x : Site) : dist x (n.mirror k x) = |(k : ℝ) - n.ht x| := by
  rw [mirror, dist_self_add_right, ← dist_zero_right, n.dist_zsmul_v, Int.cast_sub]

theorem ht_bound (x y : Site) : |(n.ht x : ℝ) - n.ht y| ≤ 2 * dist x y := by
  simpa only [map_sub, Int.cast_sub, dist_zero_right, ← dist_eq_norm] using n.bound (x - y)

theorem closedBall_subset_upper {k : ℤ} {x : Site} {r : ℝ}
    (h : (k : ℝ) + 2 * r ≤ n.ht x) : Metric.closedBall x r ⊆ {z | k ≤ n.ht z} := by
  intro z hz
  change k ≤ n.ht z
  have hz' := (abs_le.mp (n.ht_bound x z)).2
  rw [dist_comm] at hz'
  have h' : (k : ℝ) ≤ n.ht z := by linarith [Metric.mem_closedBall.mp hz]
  exact_mod_cast h'

theorem closedBall_subset_lower {k : ℤ} {x : Site} {r : ℝ}
    (h : (n.ht x : ℝ) + 2 * r ≤ k) : Metric.closedBall x r ⊆ {z | n.ht z ≤ k} := by
  intro z hz
  change n.ht z ≤ k
  have hz' := (abs_le.mp (n.ht_bound z x)).2
  have h' : (n.ht z : ℝ) ≤ k := by linarith [Metric.mem_closedBall.mp hz]
  exact_mod_cast h'

end Normal
end QFTInfra.LatticeMaximalCorrelation
