module

public import MaximalCorrelation.Covariance
public import MaximalCorrelation.Geometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation operators and finite averages
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G : Configuration S → ℝ} {A : Set Site}

def shift (a : Site) (F : Configuration S → ℝ) : Configuration S → ℝ := F ∘ translate a

def incr (a : Site) (F : Configuration S → ℝ) : Configuration S → ℝ := shift a F - F

def line (a : Site) (N : ℕ) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  ∑ i ∈ range N, shift (i • a) F

def avg (a : Site) (N : ℕ) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  (N : ℝ)⁻¹ • line a N F

def cube (L N : ℕ) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  avg (L • (Pi.single (0 : Fin 3) 1 : Site)) N
    (avg (L • (Pi.single (1 : Fin 3) 1 : Site)) N
      (avg (L • (Pi.single (2 : Fin 3) 1 : Site)) N F))

/-- A finite support in a slab of prescribed height. -/
def Slab (μ : Measure (Configuration S)) (n : Normal) (p : ℕ)
    (F : Configuration S → ℝ) : Prop :=
  ∃ A : Set Site, A.Finite ∧ (∀ x ∈ A, |n.ht x| ≤ (p : ℤ)) ∧ IsLocalL2 μ A F

section Algebra
omit [MeasurableSpace S]

@[simp] theorem shift_zero (F : Configuration S → ℝ) : shift 0 F = F := by
  funext ω
  apply congrArg F
  funext x
  change ω (0 + x) = ω x
  rw [zero_add]

theorem shift_shift (a b : Site) (F : Configuration S → ℝ) :
    shift a (shift b F) = shift (a+b) F := by
  funext ω
  apply congrArg F
  funext x
  change ω (a + (b + x)) = ω ((a + b) + x)
  rw [add_assoc]

theorem shift_comm (a b : Site) (F : Configuration S → ℝ) :
    shift a (shift b F) = shift b (shift a F) := by
  rw [shift_shift, shift_shift, add_comm]

theorem shift_add (a : Site) (F G : Configuration S → ℝ) :
    shift a (F + G) = shift a F + shift a G := rfl

theorem shift_sub (a : Site) (F G : Configuration S → ℝ) :
    shift a (F - G) = shift a F - shift a G := rfl

theorem shift_smul (a : Site) (c : ℝ) (F : Configuration S → ℝ) :
    shift a (c • F) = c • shift a F := rfl

theorem shift_sum {ι : Type*} (a : Site) (s : Finset ι) (f : ι → Configuration S → ℝ) :
    shift a (∑ i ∈ s, f i) = ∑ i ∈ s, shift a (f i) := by
  ext ω
  simp [shift]

theorem shift_incr (a b : Site) (F : Configuration S → ℝ) :
    shift a (incr b F) = incr b (shift a F) := by
  rw [incr, shift_sub, shift_comm, incr]

theorem shift_line (a b : Site) (N : ℕ) (F : Configuration S → ℝ) :
    shift a (line b N F) = line b N (shift a F) := by
  unfold line
  rw [shift_sum]
  exact sum_congr rfl fun i _ => shift_comm _ _ _

theorem shift_avg (a b : Site) (N : ℕ) (F : Configuration S → ℝ) :
    shift a (avg b N F) = avg b N (shift a F) := by
  rw [avg, shift_smul, shift_line, avg]

theorem incr_line (a b : Site) (N : ℕ) (F : Configuration S → ℝ) :
    incr a (line b N F) = line b N (incr a F) := by
  rw [incr, shift_line]
  simp only [incr, line, shift_sub, sum_sub_distrib]

theorem incr_avg (a b : Site) (N : ℕ) (F : Configuration S → ℝ) :
    incr a (avg b N F) = avg b N (incr a F) := by
  rw [avg, incr, shift_smul, ← smul_sub, ← incr, incr_line, avg]

end Algebra

theorem mem_shift (hμ : IsReflectionPositiveState μ) (a : Site) (hF : MemLp F 2 μ) :
    MemLp (shift a F) 2 μ := hF.comp_measurePreserving (hμ.stationary a)

theorem mem_incr (hμ : IsReflectionPositiveState μ) (a : Site) (hF : MemLp F 2 μ) :
    MemLp (incr a F) 2 μ := (mem_shift hμ a hF).sub hF

theorem mem_line (hμ : IsReflectionPositiveState μ) (a : Site) (N : ℕ) (hF : MemLp F 2 μ) :
    MemLp (line a N F) 2 μ := memLp_finsetSum' _ fun _ _ => mem_shift hμ _ hF

theorem mem_avg (hμ : IsReflectionPositiveState μ) (a : Site) (N : ℕ) (hF : MemLp F 2 μ) :
    MemLp (avg a N F) 2 μ := (mem_line hμ a N hF).const_smul _

theorem IsLocalL2.shift_image (hF : IsLocalL2 μ A F) (hμ : IsReflectionPositiveState μ)
    (a : Site) : IsLocalL2 μ ((a + ·) '' A) (shift a F) :=
  hF.pullback (θ := (a + ·)) (hμ.stationary a)

theorem IsLocalL2.shift_ball {x : Site} {r : ℝ} (hF : IsLocalL2 μ (Metric.closedBall x r) F)
    (hμ : IsReflectionPositiveState μ) (a : Site) :
    IsLocalL2 μ (Metric.closedBall (a+x) r) (shift a F) := by
  apply (hF.shift_image hμ a).mono
  rintro _ ⟨z, hz, rfl⟩
  simpa [Metric.mem_closedBall, dist_add_left] using hz

theorem cov_shift (hμ : IsReflectionPositiveState μ) (a : Site)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance (shift a F) (shift a G) μ = covariance F G μ :=
  covariance_comp (hμ.stationary a) hF hG

theorem var_shift (hμ : IsReflectionPositiveState μ) (a : Site) (hF : MemLp F 2 μ) :
    variance (shift a F) μ = variance F μ := by
  rw [← covariance_self (mem_shift hμ a hF).aemeasurable, cov_shift hμ a hF hF,
    covariance_self hF.aemeasurable]

end QFTInfra.LatticeMaximalCorrelation
