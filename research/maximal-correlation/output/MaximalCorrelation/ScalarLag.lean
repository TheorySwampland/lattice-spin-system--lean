module

public import MaximalCorrelation.FaceLag
public import MaximalCorrelation.Projection
public import MaximalCorrelation.TangentCurvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two short lags for an even slab observable

The two copies at lag two see the one-step difference with opposite signs
across the mirror. Positivity of the reflected square of the three-term
alternating sum bounds this lag by a tangential energy. Combined with the
lag-one identity, the remaining tail telescopes to a single variance.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

open MeasureTheory ProbabilityTheory Finset

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {F : Configuration S → ℝ} {n : Normal} {p : ℕ}

/-- The square of the alternating sum of three translates is nonnegative.
The middle translate is tangent to the mirror. -/
private theorem Slab.tangent_alternating (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {c : Site} (hc : n.ht c = 0) {d : ℤ} (hd : (p : ℤ) ≤ d) :
    -covariance F (shift (c+c) (n.reflect d F)) μ ≤ n.reflectedCov μ d (incr c F) := by
  have hcd : n.ht (c+c) = 0 := by rw [map_add, hc, add_zero]
  have hY : Slab μ n p (incr c F - shift (c+c) F) := by
    obtain ⟨A, hA, ha, hG⟩ := hs.incr_tangent hμ hc
    obtain ⟨B, hB, hb, hF⟩ := hs
    refine ⟨A ∪ ((c+c + ·) '' B), hA.union (hB.image _), ?_,
      (hG.mono Set.subset_union_left).sub ((hF.shift_image hμ _).mono Set.subset_union_right)⟩
    rintro x (h | ⟨y, hy, rfl⟩)
    · exact ha x h
    · simpa only [map_add, hcd, zero_add] using hb y hy
  have h := hY.lower_nonneg hμ hd
  have hg := n.mem_reflect hμ d hs.mem
  have he : covariance (incr c F) (shift (c+c) (n.reflect d F)) μ =
      covariance F (shift c (n.reflect d F)) μ -
      covariance F (shift (c+c) (n.reflect d F)) μ := by
    rw [incr, covariance_sub_left (mem_shift hμ c hs.mem) hs.mem (mem_shift hμ _ hg),
      ← shift_shift, cov_shift hμ c hs.mem (mem_shift hμ _ hg)]
  rw [n.reflectedCov_sub hμ _ (mem_incr hμ c hs.mem) (mem_shift hμ _ hs.mem),
    n.reflectedCov_shift hμ _ _ hs.mem, n.reflect_shift, hcd, sub_zero, he] at h
  linarith only [h, hs.lower_nonneg hμ hd, n.tangent_energy hμ hc hs.mem d]

omit [MeasurableSpace S] [IsFiniteMeasure μ] in
private theorem Normal.reflect_even (n : Normal) (he : n.reflect 0 F = F) (d : ℤ) :
    n.reflect d F = shift (d • n.v) F := by
  have h := n.reflect_reflect d 0 F
  rwa [he, sub_zero] at h

private theorem Slab.second_oblique (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    (he : n.reflect 0 F = F) {a c : Site} (hc : n.ht c = 0) (ha : a = c + p • n.v) :
    let H := incr (p • n.v) F
    let G := incr c F
    covariance H (shift ((2 : ℕ) • a) H) μ ≤
      n.reflectedCov μ p G + n.reflectedCov μ (3*(p : ℤ)) G -
        2 * n.reflectedCov μ (2*(p : ℤ)) G := by
  let b := p • n.v
  let H := incr b F
  have hH : Slab μ n (3*p) H := by
    obtain ⟨A, hA, ha', h⟩ := hs.incr_support hμ
    refine ⟨A, hA, fun x hx => ?_, h⟩
    have := ha' x hx
    rw [abs_le]
    omega
  have h := hH.tangent_alternating hμ hc (d := 3*(p : ℤ)) (by omega)
  have hneg : n.reflect (3*(p : ℤ)) H = -shift (b+b) H := by
    change n.reflect _ (shift (p • n.v) F) - n.reflect _ F = -(shift (b+b) (shift b F - F))
    rw [← natCast_zsmul, n.reflect_normal, n.reflect_even he, n.reflect_even he,
      shift_sub, shift_shift, neg_sub]
    unfold b
    rw [show 3*(p : ℤ) - p = p + p by ring, show 3*(p : ℤ) = p+p+p by ring,
      add_smul, add_smul, natCast_zsmul, add_smul, natCast_zsmul]
  have he' : shift (c+c) (n.reflect (3*(p : ℤ)) H) = -(shift ((2 : ℕ) • a) H) := by
    rw [hneg, show shift (c+c) (-(shift (b+b) H)) = -(shift (c+c) (shift (b+b) H)) from rfl,
      shift_shift, two_nsmul, ha, show c+c+(b+b) = c + p • n.v + (c + p • n.v) by unfold b; abel]
  have hi : incr c H = incr (p • n.v) (incr c F) := by
    simp only [H, b, incr, shift_sub, shift_shift, add_comm c (p • n.v)]
    abel
  rw [he', covariance_neg_right, neg_neg, hi, n.reflectedCov_incr hμ _ _ (mem_incr hμ _ hs.mem),
    show 3*(p : ℤ) - 2*p = p by ring, show 3*(p : ℤ) - p = 2*p by ring] at h
  exact h

/-- The first lag compares the two tangent energies at positive levels. -/
private theorem Slab.first_oblique (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    (he : n.reflect 0 F = F) {a c : Site} (hc : n.ht c = 0) (ha : a = c + p • n.v)
    (heq : covariance F (shift c F) μ = covariance F (shift (p • n.v) F) μ) :
    let H := incr (p • n.v) F
    let G := incr c F
    covariance H (shift a H) μ = covariance F (shift (p • n.v) F) μ -
      n.reflectedCov μ (2*(p : ℤ)) F - n.reflectedCov μ p G +
      n.reflectedCov μ (2*(p : ℤ)) G / 2 := by
  have h := var_incr_incr hμ a (p • n.v) hs.mem
  rw [var_incr_eq hμ a (mem_incr hμ _ hs.mem), var_incr_eq hμ _ hs.mem,
    var_incr_eq hμ _ hs.mem, var_incr_eq hμ _ hs.mem, var_incr_eq hμ _ hs.mem,
    show a - p • n.v = c by rw [ha, add_sub_cancel_right], heq] at h
  dsimp only
  rw [n.tangent_energy hμ hc hs.mem, n.tangent_energy hμ hc hs.mem,
    Normal.reflectedCov, Normal.reflectedCov, n.reflect_even he, n.reflect_even he,
    shift_shift, shift_shift, two_mul, add_smul, natCast_zsmul, ← ha,
    ← add_assoc, ← ha]
  linarith only [h]

/-- The unsigned tail beginning at lag three costs at most the second reflected layer. -/
private theorem Slab.tail_oblique (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    (he : n.reflect 0 F = F) {a : Site} (ha : n.ht a = 2 * (p : ℤ)) (t : ℕ) :
    let H := incr (p • n.v) F
    (∑ i ∈ range t, covariance H (shift ((i+3) • a) H) μ) ≤
      n.reflectedCov μ (2*(p : ℤ)) F := by
  let H := incr (p • n.v) F
  have h := sum_le_initial_drop (u := fun j => n.profile μ p F (j+1))
    (c := fun j => |covariance H (shift ((j+3) • a) H) μ|)
    ⟨_, fun i => n.profile_le hμ p hs.mem (i+1)⟩ (fun _ => abs_nonneg _)
    (fun i => hs.profile_curvature hμ (by rw [ha, abs_of_nonneg (by positivity)]) (i+1)) t
  have ht := sum_le_sum (s := range t) fun i _ =>
    le_abs_self (covariance H (shift ((i+3) • a) H) μ)
  have hp : n.profile μ p F 1 = 2 * n.reflectedCov μ (2*(p : ℤ)) F := by
    have hm := n.reflectedCov_reflect_zero hμ (2*(p : ℤ)) hs.mem
    rw [he] at hm
    rw [Normal.profile, Nat.cast_one, one_add_one_eq_two, ← hm, two_mul (n.reflectedCov _ _ _)]
  change (∑ i ∈ range t, covariance H (shift ((i+3) • a) H) μ) ≤ _
  linarith only [ht, h, hp, hs.profile_nonneg hμ 2]

/-- For an even observable with equal correlations in the two directions,
the first two lags together cancel the cost of the remaining tail. -/
theorem Slab.even_grid_gradient (hs : Slab μ n p F) (hμ : IsReflectionPositiveState μ)
    {m : Normal} {a : Site} (ha : n.ht a = 2 * (p : ℤ)) (hm : a - p • n.v = p • m.v)
    (he : n.reflect 0 F = F)
    (hc : covariance F (shift (p • m.v) F) μ = covariance F (shift (p • n.v) F) μ)
    {N : ℕ} (hN : 0 < N) :
    variance (incr (p • n.v) (avg a N F)) μ ≤ 2 / (N : ℝ) * variance F μ := by
  let H := incr (p • n.v) F
  let G := incr (p • m.v) F
  have ht : n.ht (p • m.v) = 0 := by rw [← hm, map_sub, ha, n.ht_nsmul_v, sub_self]
  have ha' : a = p • m.v + p • n.v := (sub_eq_iff_eq_add.mp hm)
  have hg : Slab μ n p G := hs.incr_tangent hμ ht
  have h₁ := hs.first_oblique hμ he ht ha' hc
  have h₂ := hs.second_oblique hμ he ht ha'
  have h₃ := n.reflectedCov_antitone hμ hg (k := 2*p) (l := 3*p) (by omega) (by omega)
  have h₄ := n.reflectedCov_antitone hμ hg (k := p) (l := 2*p) (by omega) (by omega)
  have h₅ := hg.lower_nonneg hμ (d := p) le_rfl
  have h₆ := hs.lower_nonneg hμ (d := 2*p) (by omega)
  have h₇ := hs.lower_nonneg hμ (d := p) le_rfl
  rw [Normal.reflectedCov, n.reflect_even he, natCast_zsmul] at h₇
  have hD := var_incr_eq hμ (p • n.v) hs.mem
  rw [incr_avg, div_mul_eq_mul_div]
  apply var_avg_signed hμ a (mem_incr hμ _ hs.mem) _ hN
  intro t
  change 2 * (∑ i ∈ range t, covariance H (shift ((i+1) • a) H) μ) + variance H μ ≤ _
  cases t with
  | zero =>
    rw [range_zero, sum_empty]
    linarith only [hD, h₇]
  | succ t =>
    rw [sum_range_succ', zero_add, one_smul]
    cases t with
    | zero =>
      rw [range_zero, sum_empty]
      linarith only [hD, h₁, h₄, h₅, h₆]
    | succ t =>
      rw [sum_range_succ']
      change 2 * (((∑ i ∈ range t, covariance H (shift ((i+3) • a) H) μ) +
        covariance H (shift ((2 : ℕ) • a) H) μ) + covariance H (shift a H) μ) + variance H μ ≤ _
      linarith only [hD, h₁, h₂, h₃, hg.lower_nonneg hμ (d := 2*p) (by omega),
        hs.tail_oblique hμ he ha t]

omit [IsFiniteMeasure μ] in
private theorem Normal.cov_even_mirror (n : Normal) (hμ : IsReflectionPositiveState μ)
    (hF : MemLp F 2 μ) (he : n.reflect 0 F = F) (a : Site) :
    covariance F (shift a F) μ = covariance F (shift (n.mirror 0 a) F) μ := by
  have h := covariance_comp (n.mirror_preserving hμ 0) hF (mem_shift hμ a hF)
  change covariance (n.reflect 0 F) (n.reflect 0 (shift a F)) μ = _ at h
  rw [he, n.reflect_shift, n.reflect_even he, shift_shift, zero_sub,
    neg_smul, ← sub_eq_add_neg, ← n.mirror_zero] at h
  exact h.symm

omit [IsFiniteMeasure μ] in
/-- Two face mirrors reverse the sign of axis `i` while preserving `k`.
The sign of the unused coordinate is immaterial. -/
theorem FaceInvariant.cov_opposite (hsym : FaceInvariant F)
    (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ)
    (p : ℕ) {k i : Fin 3} (hki : k ≠ i) {ε : ℤ}
    (he : ε = 1 ∨ ε = -1) (he' : -ε = 1 ∨ -ε = -1) :
    covariance F (shift (p • (Normal.diag k i hki (-ε) he').v) F) μ =
    covariance F (shift (p • (Normal.diag k i hki ε he).v) F) μ := by
  have hidx : ∀ k i : Fin 3, ∃ j : Fin 3, i ≠ j ∧ k ≠ j := by decide
  obtain ⟨j, hij, hkj⟩ := hidx k i
  let n₁ := Normal.diag i j hij 1 (Or.inl rfl)
  let n₂ := Normal.diag i j hij (-1) (Or.inr rfl)
  rw [n₁.cov_even_mirror hμ hF (hsym i j hij _ _), n₂.cov_even_mirror hμ hF (hsym i j hij _ _)]
  suffices h : n₂.mirror 0 (n₁.mirror 0 (p • (Normal.diag k i hki (-ε) he').v)) =
      p • (Normal.diag k i hki ε he).v by rw [h]
  unfold n₁ n₂
  rw [Normal.diag_mirror, Normal.diag_mirror]
  funext l
  by_cases hi : l = i
  · subst l
    simp [diagonalReflection, hij.symm, hki.symm]
  by_cases hj : l = j
  · subst l
    simp [diagonalReflection, hij.symm, hkj.symm]
  · simp [diagonalReflection, hi, hj]

/-- Averaging a face-invariant observable along one coordinate controls
both face-diagonal gradients meeting that coordinate. -/
theorem specialized_axis_face (hμ : IsReflectionPositiveState μ)
    {r : ℕ} (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hsym : FaceInvariant F)
    (p : ℕ) (hp : 2 * r ≤ p) (i k : Fin 3) (hik : i ≠ k)
    {ε : ℤ} (he : ε = 1 ∨ ε = -1) (P : ℕ) (hP : 0 < P) :
    variance (incr (p • (Normal.diag i k hik ε he).v)
      (avg ((2*p) • (Normal.axis k).v) P F)) μ ≤ 2 / (P : ℝ) * variance F μ := by
  have he' : -ε = 1 ∨ -ε = -1 := by rcases he with rfl | rfl <;> simp
  let n := Normal.diag k i hik.symm ε he
  let m := Normal.diag k i hik.symm (-ε) he'
  have ha : n.ht ((2*p) • (Normal.axis k).v) = 2 * (p : ℤ) := by simp [n, hik]
  have hm : (2*p) • (Normal.axis k).v - p • n.v = p • m.v := by
    unfold n m
    rw [Normal.diag_v_axis, Normal.diag_v_axis, mul_smul, two_nsmul, neg_smul,
      smul_add, smul_add, smul_neg]
    abel
  have h := (hF.slab n hp).even_grid_gradient hμ (m := m) ha hm (hsym k i hik.symm ε he)
    (hsym.cov_opposite hμ hF.memLp p hik.symm he he') hP
  unfold n at h
  rcases he with rfl | rfl
  · rw [Normal.diag_v_axis, one_smul, add_comm (Normal.axis i).v]
    rwa [Normal.diag_v_axis, one_smul] at h
  · rw [Normal.diag_v_axis, neg_one_smul, ← sub_eq_add_neg, ← neg_sub (Normal.axis k).v
      (Normal.axis i).v, smul_neg, var_incr_neg hμ _ (mem_avg hμ _ _ hF.memLp)]
    rwa [Normal.diag_v_axis, neg_one_smul, ← sub_eq_add_neg] at h

end QFTInfra.LatticeMaximalCorrelation
