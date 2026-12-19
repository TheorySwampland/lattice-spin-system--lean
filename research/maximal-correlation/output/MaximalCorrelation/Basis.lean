module

public import MaximalCorrelation.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unit steps with a large normal projection

Choose a coordinate realizing the maximum norm of the separation. The
coordinate step there and two suitably signed diagonals form an integral
basis. Their projection bounds make all the steps usable in the same
reflection estimate.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.LatticeMaximalCorrelation

private theorem exists_sign (a b : ℤ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ |a| ≤ |a + ε * b| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    rcases le_total 0 b with hb | hb
    · refine ⟨1, Or.inl rfl, le_trans ?_ (le_abs_self _)⟩
      simpa using hb
    · refine ⟨-1, Or.inr rfl, le_trans ?_ (le_abs_self _)⟩
      simpa using hb
  · rw [abs_of_nonpos ha]
    rcases le_total 0 b with hb | hb
    · refine ⟨-1, Or.inr rfl, le_trans ?_ (neg_le_abs _)⟩
      simpa using hb
    · refine ⟨1, Or.inl rfl, le_trans ?_ (neg_le_abs _)⟩
      simpa using hb

private theorem sign_coord_bound (w : Site) (j : Fin 3) (ε : ℤ) (he : ε = 1 ∨ ε = -1) :
    |((ε * w j : ℤ) : ℝ)| ≤ dist w 0 := by
  rcases he with rfl | rfl <;> simpa using coord_le_dist_zero w j

/-- Three allowed normals give a short integral decomposition, uniformly in
the target displacement, with no loss in their projections on the separation. -/
theorem exists_good_basis (z : Site) :
    ∃ n₁ n₂ n₃ : Normal, dist z 0 ≤ |(n₁.ht z : ℝ)| ∧
      dist z 0 ≤ |(n₂.ht z : ℝ)| ∧ dist z 0 ≤ |(n₃.ht z : ℝ)| ∧
      ∀ w : Site, ∃ i j k : ℤ, w = i • n₁.v + j • n₂.v + k • n₃.v ∧
        |(i : ℝ)| + |(j : ℝ)| + |(k : ℝ)| ≤ 5 * dist w 0 := by
  obtain ⟨i, hi⟩ := exists_dist_eq_coord z 0
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at hi
  have indices : ∀ i : Fin 3, ∃ j k : Fin 3,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide
  obtain ⟨j, k, hij, hik, hjk, cover⟩ := indices i
  obtain ⟨ε, he, hε⟩ := exists_sign (z i) (z j)
  obtain ⟨η, ht, hη⟩ := exists_sign (z i) (z k)
  refine ⟨Normal.axis i, Normal.diag i j hij ε he, Normal.diag i k hik η ht, ?_, ?_, ?_, ?_⟩
  · rw [hi, Normal.axis_ht, Int.cast_mul, Int.cast_ofNat, abs_mul]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_nonneg (z i : ℝ)]
  · rw [hi, Normal.diag_ht, ← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast hε
  · rw [hi, Normal.diag_ht, ← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast hη
  · intro w
    let b := ε * w j
    let c := η * w k
    refine ⟨w i - b - c, b, c, ?_, ?_⟩
    · funext l
      rw [Normal.axis_v, Normal.diag_v, Normal.diag_v]
      rcases cover l with rfl | rfl | rfl
      · simp [hij, hik]
        ring
      · rcases he with rfl | rfl <;> simp [b, hij.symm, hjk]
      · rcases ht with rfl | rfl <;> simp [c, hik.symm, hjk.symm]
    · rw [Int.cast_sub, Int.cast_sub]
      have hb : |(b : ℝ)| ≤ dist w 0 := sign_coord_bound w j ε he
      have hc : |(c : ℝ)| ≤ dist w 0 := sign_coord_bound w k η ht
      linarith [abs_sub ((w i : ℝ) - b) (c : ℝ), abs_sub (w i : ℝ) (b : ℝ),
        coord_le_dist_zero w i]

private def Walk (z w : Site) (m : ℕ) : Prop :=
  ∃ p : ℕ → Site, p 0 = 0 ∧ p m = w ∧ ∀ a < m, ∃ n : Normal,
    dist z 0 ≤ |(n.ht z : ℝ)| ∧ (p (a + 1) = p a + n.v ∨ p (a + 1) = p a - n.v)

private theorem Walk.extend {z w : Site} {m : ℕ} (h : Walk z w m)
    {n : Normal} (hn : dist z 0 ≤ |(n.ht z : ℝ)|)
    (v : Site) (hv : v = n.v ∨ v = -n.v) (t : ℕ) :
    Walk z (w + t • v) (m + t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    obtain ⟨p, hp, hpt, hpstep⟩ := ih
    refine ⟨fun a => if a ≤ m + t then p a else w + (t + 1) • v, ?_, ?_, ?_⟩
    · simpa using hp
    · exact ite_eq_right (show ¬ m + (t + 1) ≤ m + t by omega)
    · intro a ha
      simp only [ite_eq_left (show a ≤ m + t by omega)]
      by_cases heq : a = m + t
      · subst a
        rw [ite_eq_right (show ¬ m + t + 1 ≤ m + t by omega), hpt, succ_nsmul, ← add_assoc]
        refine ⟨n, hn, ?_⟩
        rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (sub_eq_add_neg _ _).symm
      · rw [ite_eq_left (show a + 1 ≤ m + t by omega)]
        exact hpstep a (by omega)

private theorem Walk.extend_int {z w : Site} {m : ℕ} (h : Walk z w m)
    {n : Normal} (hn : dist z 0 ≤ |(n.ht z : ℝ)|) (t : ℤ) :
    Walk z (w + t • n.v) (m + t.natAbs) := by
  rcases le_total 0 t with ht | ht
  · have hw := h.extend hn n.v (Or.inl rfl) t.natAbs
    rw [← natCast_zsmul, Int.natAbs_of_nonneg ht] at hw
    exact hw
  · have hw := h.extend hn (-n.v) (Or.inr rfl) t.natAbs
    rw [← natCast_zsmul, ← Int.abs_eq_natAbs, abs_of_nonpos ht, neg_zsmul,
      smul_neg, neg_neg] at hw
    exact hw

private theorem natAbs_cast_real (i : ℤ) : (i.natAbs : ℝ) = |(i : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- A walk reaching the prescribed displacement in at most five times its
maximum norm. Every intermediate point stays within that same radius. -/
theorem exists_good_path (z w : Site) :
    ∃ p : ℕ → Site, ∃ m : ℕ, p 0 = 0 ∧ p m = w ∧ (m : ℝ) ≤ 5 * dist w 0 ∧
      (∀ a < m, ∃ n : Normal, dist z 0 ≤ |(n.ht z : ℝ)| ∧
        (p (a + 1) = p a + n.v ∨ p (a + 1) = p a - n.v)) ∧
      ∀ a ≤ m, dist (p a) 0 ≤ 5 * dist w 0 := by
  obtain ⟨n₁, n₂, n₃, h₁, h₂, h₃, hw⟩ := exists_good_basis z
  obtain ⟨i, j, k, hijk, hlen⟩ := hw w
  have h0 : Walk z 0 0 := ⟨fun _ => 0, rfl, rfl, by intro a ha; omega⟩
  have h := ((h0.extend_int h₁ i).extend_int h₂ j).extend_int h₃ k
  rw [zero_add, zero_add, ← hijk] at h
  obtain ⟨p, hp, hpw, hstep⟩ := h
  let m := i.natAbs + j.natAbs + k.natAbs
  have hm : (m : ℝ) ≤ 5 * dist w 0 := by
    simp only [m, Nat.cast_add, natAbs_cast_real]
    exact hlen
  refine ⟨p, m, hp, hpw, hm, hstep, ?_⟩
  have hb (a : ℕ) (ha : a ≤ m) : dist (p a) 0 ≤ (a : ℝ) := by
    induction a with
    | zero => simp [hp]
    | succ a ih =>
      obtain ⟨n, -, hn⟩ := hstep a ha
      have hunit : dist (p (a + 1)) (p a) = 1 := by
        rcases hn with hn | hn
        · rw [hn, dist_comm, dist_self_add_right, ← dist_zero_right, n.unit]
        · rw [hn, dist_self_sub_left, ← dist_zero_right, n.unit]
      refine (dist_triangle _ (p a) _).trans ?_
      rw [hunit, Nat.cast_succ, add_comm (1 : ℝ)]
      exact add_le_add_left (ih (Nat.le_of_succ_le ha)) _
  exact fun a ha => (hb a ha).trans ((Nat.cast_le.mpr ha).trans hm)

end QFTInfra.LatticeMaximalCorrelation
