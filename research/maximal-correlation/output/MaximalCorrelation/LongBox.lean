module

public import MaximalCorrelation.ContinuousScale
public import MaximalCorrelation.Transverse
public import MaximalCorrelation.PlaneAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance of an elongated box

The normal side can be much longer than the two transverse sides. Grow these
short sides together, keeping the long side fixed until the box is a cube.
On each doubling interval, pass through a length between four thirds and
three halves of the initial length. This bounds the two-dimensional cost
by the elementary inequality `x/2 + 1/x ≤ 17/12` on that interval.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ] {r L T N : ℕ} {F : Configuration S → ℝ}

def longBox (L T N : ℕ) (i j k : Fin 3) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  avg (axisStep L i) T (avg (axisStep L j) N (avg (axisStep L k) N F))

private theorem axis_step_grid (hμ : IsReflectionPositiveState μ)
    (hL : L = 4 * (r+1)) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (_ : j ≠ k)
    (M P m : ℕ) (_ : 0 < M) (_ : 0 < P) :
    let G := avg (L • (Normal.axis j).v) M (avg (L • (Normal.axis k).v) P F)
    let a := L • (Normal.axis i).v
    variance (incr ((m+2) • a) G) μ - variance (incr ((m+1) • a) G) μ ≤
      3 / 2 * variance (incr a G) μ := by
  let p := 2 * (r+1)
  have h := hF.slab (Normal.axis i) (p := p) (by unfold p; omega)
  have hk : (Normal.axis i).ht (L • (Normal.axis k).v) = 0 := by simp [hik]
  have hj : (Normal.axis i).ht (L • (Normal.axis j).v) = 0 := by simp [hij]
  have he := ((h.tangent hμ hk P).tangent hμ hj M).axial_step hμ m
  rwa [← show L = 2*p by unfold p; omega] at he

private theorem longBox_grow (hμ : IsReflectionPositiveState μ)
    (hL : L = 4 * (r+1)) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hsym : FaceInvariant F)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : 0 < T) {M : ℕ} (hN : 0 < N) (hnm : N ≤ M) :
    variance (longBox L T N i j k F) μ - variance (longBox L T M i j k F) μ ≤
      ((M : ℝ) / N - (N : ℝ) / M) * (16 * variance F μ / (T : ℝ)) := by
  have h := axis_variance_growth hμ hF.memLp (scalar_transverse hμ hL hF hsym)
    (axis_step_grid hμ hL hF)
  have h₁ := h j i k hij.symm hjk hik T N N M hT hN hN hnm
  have h₂ := h k i j hik.symm hjk.symm hij T M N M hT (hN.trans_le hnm) hN hnm
  dsimp only at h₁ h₂
  rw [avg_comm _ _ N T, avg_comm _ _ M T] at h₁
  rw [avg_comm _ _ N T, avg_comm _ _ N M F, avg_comm _ _ M T,
    avg_comm (L • (Normal.axis k).v) _ M M F] at h₂
  have hs := add_le_add h₁ h₂
  rw [sub_add_sub_cancel] at hs
  refine hs.trans_eq ?_
  have hm : 0 < (M : ℝ) := by exact_mod_cast hN.trans_le hnm
  field_simp
  ring

private theorem ratio_bound {x y : ℝ} (hx : 0 < x) (hxy : 4*x ≤ 3*y) (hyx : 2*y ≤ 3*x) :
    y / x - x / y + (2*x / y - y / (2*x)) ≤ 17/12 := by
  have hy : 0 < y := by linarith
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyx)]

private theorem longBox_double (hμ : IsReflectionPositiveState μ)
    (hL : L = 4 * (r+1)) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hsym : FaceInvariant F)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : 0 < T) (hN : 6 ≤ N) :
    variance (longBox L T N i j k F) μ - variance (longBox L T (2*N) i j k F) μ ≤
      17 / 12 * (16 * variance F μ / (T : ℝ)) := by
  let M := 3*N/2
  have h₁ : 4*N ≤ 3*M := by unfold M; omega
  have h₂ : 2*M ≤ 3*N := by unfold M; omega
  have h := add_le_add (longBox_grow hμ hL hF hsym hij hik hjk hT
    (show 0 < N by omega) (show N ≤ M by omega))
    (longBox_grow hμ hL hF hsym hij hik hjk hT
      (show 0 < M by omega) (show M ≤ 2*N by omega))
  rw [sub_add_sub_cancel, ← add_mul, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (ratio_bound (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast h₁)
      (by exact_mod_cast h₂))
    (div_nonneg (mul_nonneg (by norm_num) (variance_nonneg _ _)) (by positivity)))

/-- Transverse side length `N` and normal side length `32N`. -/
theorem longBox_variance (hμ : IsReflectionPositiveState μ)
    (hL : L = 4 * (r+1)) (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hsym : FaceInvariant F)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hN : 6 ≤ N)
    (he : longBox L (32*N) (32*N) i j k F = cube L (32*N) F) :
    variance (longBox L (32*N) N i j k F) μ ≤
      101 / 20 / (N : ℝ) * variance F μ := by
  let T := 32*N
  have hT : 100 ≤ T := by unfold T; omega
  have h := cube_variance_continuous hμ hF.memLp
    (cube_tendsto hμ (site_closedBall_finite _ _) hF (by omega))
    (scalar_transverse hμ hL hF hsym) (axis_step_grid hμ hL hF) (by norm_num) hT
  have step (m : ℕ) (hm : 6 ≤ m) :=
    longBox_double hμ hL hF hsym hij hik hjk (show 0 < T by omega) hm
  let W (m : ℕ) := variance (longBox L T m i j k F) μ
  have hs (m : ℕ) :
      W N - W (2^m * N) ≤ (m : ℝ) * (17/12 * (16 * variance F μ / (T : ℝ))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hu : 6 ≤ 2^m * N := hN.trans (Nat.le_mul_of_pos_left N (by positivity))
      have hh := add_le_add ih (step _ hu)
      change W N - W _ + (W (2^m*N) - W (2*(2^m*N))) ≤ _ at hh
      rw [sub_add_sub_cancel] at hh
      rw [pow_succ', mul_assoc, Nat.cast_succ, add_mul, one_mul]
      exact hh
  have h5 := hs 5
  change W N - variance (longBox L (32*N) (32*N) i j k F) μ ≤ _ at h5
  rw [he] at h5
  refine (sub_le_iff_le_add.mp h5).trans ((add_le_add le_rfl h).trans ?_)
  unfold T
  push_cast
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  field_simp
  linarith only [variance_nonneg F μ]

end QFTInfra.LatticeMaximalCorrelation
