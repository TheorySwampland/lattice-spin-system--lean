module

public import MaximalCorrelation.ParityBound
public import MaximalCorrelation.OddBound
public import MaximalCorrelation.MirrorComparison
public import MaximalCorrelation.ScalarReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Longitudinal smoothing of the even component

The two tangential directions preserve the central reflection parity. For
the even component one can pay for the mean axial lag of a long box instead
of its full diameter. The odd component costs only the half-slab width
divided by the separation.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ] {r b d L N : ℕ} {M : ℝ} {F : Configuration S → ℝ}

theorem even_comparison (hμ : IsReflectionPositiveState μ) (hm : 0 ≤ M)
    (hb : 2*r ≤ b) (hd : 6*b ≤ d) (hM : AtDistance μ r b M)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (i : Fin 3)
    (he : (Normal.axis i).reflect 0 F = F) (hsym : FaceInvariant F)
    (hL : L = 4*(r+1)) (hN : 6 ≤ N) (hl : L * N ≤ 2*b)
    (hgap : L * (32*N + 1) ≤ 3*d) :
    (Normal.axis i).reflectedCov μ d F ≤
      (101/20 / (N : ℝ) + ((N : ℝ)^2 - 1) / 6 * ((L : ℝ)^2 * (29/100 / (b : ℝ)^2 * M))) *
        variance F μ := by
  let n := Normal.axis i
  obtain ⟨j, k, hij, hik, hjk, hc⟩ := cube_ordered L (32*N) F i
  have hj : n.ht (axisStep L j) = 0 := by simp [axisStep, n, hij]
  have hk : n.ht (axisStep L k) = 0 := by simp [axisStep, n, hik]
  let K := (L : ℝ)^2 * (29/100 / (b : ℝ)^2 * M * variance F μ)
  have hu (u : Fin 3) (hiu : i ≠ u) (t : ℕ) (ht : t < N) :
      n.reflectedCov μ d (incr (t • axisStep L u) F) ≤ (t : ℝ)^2 * K := by
    have ht' : t*L ≤ 2*b := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left L ht.le).trans hl
    rw [axisStep, ← mul_smul]
    refine (axis_tangent_le hμ hm hb hd hM hF i u hiu _ ht').trans_eq ?_
    rw [Nat.cast_mul, mul_pow, mul_assoc]
  have hs := hF.slab n (le_refl (2*r))
  have h₁ := hs.plane_loss hμ (d := d) (by omega) hj hk
    (show 0 < N by omega) (hu j hij) (hu k hik)
  let G := avg (axisStep L j) N (avg (axisStep L k) N F)
  have hG : Slab μ n (2*r) G := (hs.tangent hμ hk N).tangent hμ hj N
  have hE : n.reflect 0 G = G := by
    unfold G
    rw [n.reflect_avg_tangent hj, n.reflect_avg_tangent hk, he]
  have hsize : L * ((32*N)^2+2) ≤ 3*(32*N)*d := by
    calc
      _ ≤ L * ((32*N+1)*(32*N)) := Nat.mul_le_mul_left L (by rw [add_mul, one_mul, sq]; omega)
      _ = L * (32*N+1) * (32*N) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right (32*N) hgap).trans_eq (by ring)
  have h₂ := n.even_reflected_le_avg hμ (show 0 < 32*N by omega) (by omega) hsize hG hE
  have h₃ := longBox_variance hμ hL hF hsym hij hik hjk hN hc
  have hb' : n.reflectedCov μ d G ≤ _ := h₂.trans h₃
  refine ((sub_le_iff_le_add'.mp h₁).trans (add_le_add_left hb' _)).trans_eq ?_
  unfold K
  ring

/-- Uniform axial estimate from an input bound at distance `b`. -/
theorem parity_comparison (hμ : IsReflectionPositiveState μ) (hm : 0 ≤ M)
    (hb : 2*r ≤ b) (hd : 6*b ≤ d) (hM : AtDistance μ r b M)
    (hL : L = 4*(r+1)) (hN : 6 ≤ N) (hl : L * N ≤ 2*b)
    (hgap : L * (32*N+1) ≤ 3*d) (hfar : 100*(r+1) ≤ d) :
    AxialBound μ r d
      (101/20 / (N : ℝ) + ((N : ℝ)^2 - 1) / 6 * ((L : ℝ)^2 * (29/100 / (b : ℝ)^2 * M)) +
        16 * ((1+(r : ℝ)) / d)) := by
  intro i F hF
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : 0 ≤ (N : ℝ)^2 - 1 := by nlinarith
  rw [show (16 : ℝ) * ((1+(r : ℝ)) / d) =
    15 * ((1+(r : ℝ)) / d) + (1+(r : ℝ)) / d by ring, ← add_assoc]
  apply (Normal.axis i).parity_bound hμ (by positivity) (by positivity) (by omega) hF
  · intro E hE he
    apply scalar_reduction hμ hfar i hE he (by positivity)
    intro X hX hsym heX
    exact even_comparison hμ hm hb hd hM hX i heX hsym hL hN hl hgap
  · intro O hO he
    have hs := hO.slab (Normal.axis i) (p := 2*(r+1)) (by omega)
    have hdp : 2*(2*(r+1)) ≤ d := by
      have : L ≤ L*N := Nat.le_mul_of_pos_right L (by omega)
      omega
    refine (hs.odd_reflection_half hμ he (by omega) hdp).trans_eq ?_
    push_cast
    ring

end QFTInfra.LatticeMaximalCorrelation
