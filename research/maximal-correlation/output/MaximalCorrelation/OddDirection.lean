module

public import MaximalCorrelation.OddBound
public import MaximalCorrelation.AxialBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Autocovariance in an oblique odd direction

Use the full odd reflection sum centered at the last available multiple of
`2 * (r + 1)`. At separation `100 * (r + 1)`, each of the two mirror images
allows at least 25 such steps. For a displacement along the mirror normal
there are at least 50 steps. In the latter case parity separates the two
self-pairings exactly, so only the odd part contributes to a lower bound.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {r d : ℕ} {F : Configuration S → ℝ}

/-- Retain the odd-mass denominator `2 * (2*q - 1)` up to the last
available multiple of the slab radius. -/
private theorem odd_multiple_bound (hμ : IsReflectionPositiveState μ)
    {n : Normal} (hs : Slab μ n (2 * (r + 1)) F) (he : n.reflect 0 F = -F)
    {q : ℕ} (hq : 0 < q) {k : ℤ} (hk : ((q * (2 * (r + 1)) : ℕ) : ℤ) ≤ k)
    {C : ℝ} (hd : 0 < d) (hc : (d : ℝ) ≤ C * (1 + (r : ℝ)) * (2 * (2 * (q : ℝ) - 1))) :
    n.reflectedCov μ k F ≤ C * (1 + (r : ℝ)) / d * variance F μ := by
  have hl : 2 * (r + 1) ≤ q * (2 * (r + 1)) := Nat.le_mul_of_pos_left _ hq
  have hb := n.reflectedCov_antitone hμ hs (by exact_mod_cast hl) hk
  have hm := hs.odd_reflection_middle hμ he hq
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * q), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hv : 0 < 2 * (2 * (q : ℝ) - 1) := by linarith only [hq']
  refine hb.trans (((le_div_iff₀' hv).mpr hm).trans ?_)
  rw [div_eq_mul_inv, mul_comm (variance F μ), ← one_div]
  refine mul_le_mul_of_nonneg_right ?_ (variance_nonneg F μ)
  exact (div_le_div_iff₀ hv (by positivity)).mpr (by rw [one_mul]; exact hc)

omit [IsFiniteMeasure μ] in
/-- Oddness at the origin equates the two signs of the mirror level. -/
private theorem odd_mirror_neg (hμ : IsReflectionPositiveState μ) (n : Normal)
    (hF : MemLp F 2 μ) (he : n.reflect 0 F = -F) (k : ℤ) :
    n.reflectedCov μ (-k) F = n.reflectedCov μ k F := by
  have h := n.reflectedCov_reflect_zero hμ k hF
  rw [he] at h
  change covariance (-F) (-(n.reflect k F)) μ = _ at h
  rw [covariance_neg_left, covariance_neg_right, neg_neg] at h
  exact h.symm

/-- An observable odd for a normal making at least one unit of height
per axial step has a small autocovariance along that axis. -/
theorem odd_direction_cov_sharp (hμ : IsReflectionPositiveState μ)
    (hd : 100 * (r + 1) ≤ d) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i : Fin 3) (n : Normal) (ht : 1 ≤ n.ht (Normal.axis i).v) (he : n.reflect 0 F = -F) :
    covariance F (shift (d • (Normal.axis i).v) F) μ ≤
      52 / 49 * (1 + (r : ℝ)) / d * variance F μ := by
  let y := d • (Normal.axis i).v
  let q := d / (4 * (r + 1))
  let k : ℤ := ((q * (2 * (r + 1)) : ℕ) : ℤ)
  have hp : 0 < 4 * (r + 1) := by omega
  have hq : 25 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : (25 : ℝ) ≤ q := by exact_mod_cast hq
  have hupper : (d : ℝ) < ((q : ℝ) + 1) * (4 * ((r : ℝ) + 1)) := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self q) :
      d < (q + 1) * (4 * (r + 1)))
  have hc : (d : ℝ) ≤ 52 / 49 * (1 + (r : ℝ)) * (2 * (2 * (q : ℝ) - 1)) := by
    linarith only [hupper, mul_nonneg (sub_nonneg.mpr hq')
      (show 0 ≤ (r : ℝ) + 1 by positivity)]
  have hy : (d : ℤ) ≤ n.ht y := by
    rw [show y = d • (Normal.axis i).v from rfl, map_nsmul, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) ht
  have hk : 2 * k ≤ n.ht y := by
    have hx : 2 * (q * (2 * (r + 1))) ≤ d := by
      rw [show 2 * (q * (2 * (r + 1))) = q * (4 * (r + 1)) by ring]
      exact Nat.div_mul_le_self _ _
    exact le_trans (by unfold k; exact_mod_cast hx) hy
  have hl : 2 * (r : ℤ) ≤ k := by
    have hh := Nat.le_mul_of_pos_left (2 * (r + 1)) (show 0 < q by omega)
    unfold k
    exact_mod_cast (show 2 * r ≤ q * (2 * (r + 1)) by omega)
  have hs := hF.slab n (p := 2 * (r + 1)) (by omega)
  have hbound (l : ℤ) (h : k ≤ l) :
      n.reflectedCov μ l F ≤ 52 / 49 * (1 + (r : ℝ)) / d * variance F μ :=
    odd_multiple_bound hμ hs he (q := q) (by omega) h (by omega) hc
  have hT : IsLocalL2 μ (Metric.closedBall y r) (shift y F) := by
    simpa only [add_zero] using hF.shift_ball hμ y
  have hcs := n.covariance_sq_le_of_separated hμ k
    (by exact_mod_cast (show k + 2 * (r : ℤ) ≤ n.ht y by omega))
    (by rw [map_zero, Int.cast_zero, zero_add]; exact_mod_cast hl) hT hF
  change covariance (shift y F) F μ ^ 2 ≤
    n.reflectedCov μ k (shift y F) * n.reflectedCov μ k F at hcs
  rw [covariance_comm, n.reflectedCov_shift hμ k y hF.memLp,
    ← neg_sub (n.ht y) k, odd_mirror_neg hμ n hF.memLp he] at hcs
  have hp' : (2 : ℤ) * (r + 1) ≤ k := by
    unfold k
    exact_mod_cast Nat.le_mul_of_pos_left (2 * (r + 1)) (show 0 < q by omega)
  have hnn := hs.lower_nonneg hμ (d := k) (by exact_mod_cast hp')
  have hn : 0 ≤ 52 / 49 * (1 + (r : ℝ)) / d * variance F μ := hnn.trans (hbound k le_rfl)
  apply le_of_sq_le_sq _ hn
  rw [sq (52 / 49 * (1 + (r : ℝ)) / d * variance F μ)]
  exact hcs.trans (mul_le_mul (hbound _ (by omega)) (hbound k le_rfl) hnn hn)

/-- The usual axial autocovariance is one quarter of the difference of
the two unnormalized reflected self-pairings. -/
private theorem parity_difference (hμ : IsReflectionPositiveState μ)
    (n : Normal) (hF : MemLp F 2 μ) (d : ℕ) :
    4 * covariance F (shift (d • n.v) F) μ =
      n.reflectedCov μ d (F + n.reflect 0 F) - n.reflectedCov μ d (F - n.reflect 0 F) := by
  have hr := n.mem_reflect hμ 0 hF
  have hp := n.pair_smul_add_self hμ d hF hr 1 0
  simp only [one_smul, Normal.pair, Nat.cast_zero, sub_zero, mul_one] at hp
  change n.reflectedCov μ d (F + n.reflect 0 F) =
    n.reflectedCov μ d F + 2 * covariance F (n.reflect d (n.reflect 0 F)) μ +
      n.reflectedCov μ d (n.reflect 0 F) at hp
  rw [hp, n.reflectedCov_sub hμ d hF hr, n.reflect_reflect, sub_zero, natCast_zsmul]
  ring

/-- Only the odd component can lower the ordinary axial covariance. -/
theorem axial_cov_lower_sharp (hμ : IsReflectionPositiveState μ)
    (hd : 100 * (r + 1) ≤ d) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (i : Fin 3) :
    -(17 / 33 * (1 + (r : ℝ)) / d * variance F μ) ≤
      covariance F (shift (d • (Normal.axis i).v) F) μ := by
  let n := Normal.axis i
  let E := F + n.reflect 0 F
  let O := F - n.reflect 0 F
  have hR := n.reflect_ball hμ 0 hF
  rw [n.mirror_zero, map_zero, zero_smul, sub_zero] at hR
  have hE : IsLocalL2 μ (Metric.closedBall 0 r) E := hF.add hR
  have hO : IsLocalL2 μ (Metric.closedBall 0 r) O := hF.sub hR
  have he : n.reflect 0 O = -O := by
    change n.reflect 0 F - n.reflect 0 (n.reflect 0 F) = -(F - n.reflect 0 F)
    rw [n.reflect_reflect, sub_self, zero_smul, shift_zero, neg_sub]
  have hplus : 0 ≤ n.reflectedCov μ d E :=
    (hE.slab n (p := d) (by omega)).lower_nonneg hμ le_rfl
  let q := d / (2 * (r + 1))
  have hp : 0 < 2 * (r + 1) := by omega
  have hq : 50 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : (50 : ℝ) ≤ q := by exact_mod_cast hq
  have hupper : (d : ℝ) < ((q : ℝ) + 1) * (2 * ((r : ℝ) + 1)) := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self q) :
      d < (q + 1) * (2 * (r + 1)))
  have hc : (d : ℝ) ≤ 17 / 33 * (1 + (r : ℝ)) * (2 * (2 * (q : ℝ) - 1)) := by
    linarith only [hupper, mul_nonneg (sub_nonneg.mpr hq')
      (show 0 ≤ (r : ℝ) + 1 by positivity)]
  have hk : ((q * (2 * (r + 1)) : ℕ) : ℤ) ≤ d := by exact_mod_cast Nat.div_mul_le_self d _
  have hminus := odd_multiple_bound hμ (hO.slab n (by omega)) he
    (q := q) (by omega) hk (by omega) hc
  have hvar : variance O μ ≤ 4 * variance F μ := by
    have h := var_sub_le hF.memLp hR.memLp
    have hv : variance (n.reflect 0 F) μ = variance F μ :=
      (n.mirror_preserving hμ 0).variance_fun_comp hF.memLp.aemeasurable
    rw [hv] at h
    unfold O
    linarith only [h]
  have hodd := hminus.trans (mul_le_mul_of_nonneg_left hvar (by positivity))
  have hu : 4 * covariance F (shift (d • n.v) F) μ =
      n.reflectedCov μ d E - n.reflectedCov μ d O := parity_difference hμ n hF.memLp d
  change -(17 / 33 * (1 + (r : ℝ)) / d * variance F μ) ≤ covariance F (shift (d • n.v) F) μ
  linarith only [hu, hodd, hplus]

end QFTInfra.LatticeMaximalCorrelation
