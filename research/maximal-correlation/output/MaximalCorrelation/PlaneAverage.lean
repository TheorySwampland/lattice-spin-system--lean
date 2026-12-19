module

public import MaximalCorrelation.TangentCurvature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing an axial reflection to a cube average

The two tangential averages incur a quadratic error. The normal average
moves toward the mirror and therefore has no error. In the reflected form
an average along a tangent contracts the increment along the other tangent.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {F : Configuration S → ℝ} {n : Normal}
  {p d L N : ℕ} {a b : Site}

/-- One common energy bound controls the two transverse directions. -/
theorem Slab.plane_loss (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    (hd : p ≤ d) (ha : n.ht a = 0) (hb : n.ht b = 0) (hN : 0 < N) {K : ℝ}
    (hea : ∀ t : ℕ, t < N → n.reflectedCov μ d (incr (t • a) F) ≤ (t : ℝ)^2 * K)
    (heb : ∀ t : ℕ, t < N → n.reflectedCov μ d (incr (t • b) F) ≤ (t : ℝ)^2 * K) :
    n.reflectedCov μ d F - n.reflectedCov μ d (avg a N (avg b N F)) ≤
      ((N : ℝ)^2 - 1) / 6 * K := by
  have he (t : ℕ) (ht : t < N) :
      n.reflectedCov μ d (incr (t • a) (avg b N F)) ≤ (t : ℝ)^2 * K := by
    rw [incr_avg]
    have hta : n.ht (t • a) = 0 := by rw [map_nsmul, ha, smul_zero]
    exact ((hs.incr_tangent hμ hta).tangent_contraction hμ
      (by exact_mod_cast hd) hb hN).trans (hea t ht)
  have h₁ := tangent_loss hμ d hb hs.mem hN heb
  have h₂ := tangent_loss hμ d ha (mem_avg hμ b N hs.mem) hN he
  linarith only [h₁, h₂]

def axisStep (L : ℕ) (i : Fin 3) : Site := L • (Normal.axis i).v

omit [MeasurableSpace S] in
theorem cube_ordered (L N : ℕ) (F : Configuration S → ℝ) (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      avg (axisStep L i) N (avg (axisStep L j) N (avg (axisStep L k) N F)) =
        cube L N F := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide, rfl⟩
  · refine ⟨0, 2, by decide, by decide, by decide, ?_⟩
    rw [avg_comm]
    rfl
  · refine ⟨0, 1, by decide, by decide, by decide, ?_⟩
    rw [avg_comm, avg_comm _ _ N N F]
    rfl

/-- Pay for the two transverse averages, then move the normal average
toward the mirror and apply ordinary Cauchy–Schwarz. -/
theorem plane_to_cube (hμ : IsReflectionPositiveState μ)
    {i : Fin 3} {r : ℕ} (hN : 0 < N) (hd : 2*r + 2*L*(N-1) ≤ d)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) {K : ℝ}
    (he : ∀ j : Fin 3, i ≠ j → ∀ t : ℕ, t < N →
      (Normal.axis i).reflectedCov μ d (incr (t • axisStep L j) F) ≤ (t : ℝ)^2 * K) :
    (Normal.axis i).reflectedCov μ d F ≤
      variance (cube L N F) μ + ((N : ℝ)^2 - 1) / 6 * K := by
  obtain ⟨j, k, hij, hik, _, hc⟩ := cube_ordered L N F i
  have hj : (Normal.axis i).ht (axisStep L j) = 0 := by simp [axisStep, hij]
  have hk : (Normal.axis i).ht (axisStep L k) = 0 := by simp [axisStep, hik]
  have hs := hF.slab (Normal.axis i) (le_refl (2*r))
  have h₁ := hs.plane_loss hμ (d := d) (by omega) hj hk hN (he j hij) (he k hik)
  have h₂ := (Normal.axis i).reflectedCov_le_avg hμ hN hd
    ((hs.tangent hμ hk N).tangent hμ hj N)
  rw [← hc]
  exact le_trans (sub_le_iff_le_add'.mp h₁) (add_le_add_left h₂ _)

end QFTInfra.LatticeMaximalCorrelation
