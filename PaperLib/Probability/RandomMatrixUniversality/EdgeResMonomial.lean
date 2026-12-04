module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeRowFluct

/-!
# Resolvent Monomials and Untruncated Telescoping Expansion

This module formalizes balanced resolvent monomials `sign * (∏ num) / (∏ den)` and their
untruncated telescoping expansion along singleton row indices via `minorRes_sub_insert` and
`inv_minorRes_diag_sub_insert` up to degree cap `cap`, supplying the algebraic engine for
`JointFluctAvg`.

## Main declarations

* `ProbabilityTheory.OffDiagEntry`, `ProbabilityTheory.DiagEntry`,
  `ProbabilityTheory.JResMonom`, `ProbabilityTheory.JResMonom.eval`: balanced resolvent
  monomial representation and evaluation.
* `ProbabilityTheory.JResMonom.norm_mul_eval_le_good`,
  `ProbabilityTheory.JResMonom.norm_mul_eval_le_entrySum`: good-event and universal `entrySum`
  norm estimates.
* `ProbabilityTheory.MonomialInv`, `ProbabilityTheory.expandFromInit`,
  `ProbabilityTheory.expandFromInit_spec`: degree-capped multi-index telescoping expansion and
  invariant preservation.
-/

public section
noncomputable section

open Complex MeasureTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Resolvent Monomials and Untruncated Telescoping Expansion -/

section ResolventMonomials

/-- An off-diagonal minor-resolvent factor `G^{(T)}_{a b}` with `a ≠ b` and `a, b ∉ T`. -/
structure OffDiagEntry (N : ℕ) where
  /-- Row index. -/
  a : Fin N
  /-- Column index. -/
  b : Fin N
  /-- Excluded minor index set. -/
  T : Finset (Fin N)
  /-- Proof that `a ≠ b`. -/
  hab : a ≠ b
  /-- Proof that `a ∉ T`. -/
  ha : a ∉ T
  /-- Proof that `b ∉ T`. -/
  hb : b ∉ T

/-- A diagonal minor-resolvent denominator factor `G^{(T)}_{c c}` with `c ∉ T`. -/
structure DiagEntry (N : ℕ) where
  /-- Diagonal index. -/
  c : Fin N
  /-- Excluded minor index set. -/
  T : Finset (Fin N)
  /-- Proof that `c ∉ T`. -/
  hc : c ∉ T

/-- Balanced resolvent monomial `sign * (∏ num) / (∏ den)` with
`den.length = num.length + 1`. -/
structure JResMonom (N : ℕ) where
  /-- Sign factor (`1` or `-1`). -/
  sign : ℤ
  /-- Proof that `sign` is `1` or `-1`. -/
  hsign : sign = 1 ∨ sign = -1
  /-- List of off-diagonal minor-resolvent numerator factors. -/
  num : List (OffDiagEntry N)
  /-- List of diagonal minor-resolvent denominator factors. -/
  den : List (DiagEntry N)
  /-- Balance invariant `den.length = num.length + 1`. -/
  hbal : den.length = num.length + 1

/-- Evaluate a balanced resolvent monomial at upper-triangular data `x` and parameter `z`. -/
def JResMonom.eval {N : ℕ} (M : JResMonom N) (x : UpperTri N → ℝ) (z : ℂ) : ℂ :=
  (M.sign : ℂ) *
    (M.num.map fun e ↦ Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b).prod /
    (M.den.map fun d ↦ Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c).prod

/-- `M.avoids k` holds if index `k` appears in the minor set `T` of every factor of `M`. -/
def JResMonom.avoids {N : ℕ} (M : JResMonom N) (k : Fin N) : Prop :=
  (∀ e ∈ M.num, k ∈ e.T) ∧ (∀ d ∈ M.den, k ∈ d.T)

instance JResMonom.decidableAvoids {N : ℕ} (M : JResMonom N) (k : Fin N) :
    Decidable (M.avoids k) :=
  inferInstanceAs (Decidable ((∀ e ∈ M.num, k ∈ e.T) ∧ (∀ d ∈ M.den, k ∈ d.T)))

private def JResMonom.fresh {N : ℕ} (M : JResMonom N) (k : Fin N) : Prop :=
  (∀ e ∈ M.num, e.a ≠ k ∧ e.b ≠ k ∧ k ∉ e.T) ∧
  (∀ d ∈ M.den, d.c ≠ k ∧ k ∉ d.T)

private instance JResMonom.decidableFresh {N : ℕ} (M : JResMonom N) (k : Fin N) :
    Decidable (M.fresh k) :=
  inferInstanceAs (Decidable
    ((∀ e ∈ M.num, e.a ≠ k ∧ e.b ≠ k ∧ k ∉ e.T) ∧
      (∀ d ∈ M.den, d.c ≠ k ∧ k ∉ d.T)))

/-- `M.indicesIn i0 S` asserts all factor endpoints lie in `insert i0 S` and minors in `S`. -/
def JResMonom.indicesIn {N : ℕ} (M : JResMonom N) (i0 : Fin N)
    (S : Finset (Fin N)) : Prop :=
  (∀ e ∈ M.num, e.a ∈ insert i0 S ∧ e.b ∈ insert i0 S ∧ e.T ⊆ S) ∧
  (∀ d ∈ M.den, d.c ∈ insert i0 S ∧ d.T ⊆ S)

private lemma JResMonom.fresh_of_indicesIn {N : ℕ} {M : JResMonom N} {i0 k : Fin N}
    {S : Finset (Fin N)} (h : M.indicesIn i0 S) (hk : k ∉ insert i0 S) : M.fresh k := by
  refine ⟨fun e he ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨ha, hb, hT⟩ := h.1 e he
    exact ⟨fun h1 ↦ hk (h1 ▸ ha), fun h1 ↦ hk (h1 ▸ hb),
      fun h1 ↦ hk (Finset.mem_insert_of_mem (hT h1))⟩
  · obtain ⟨hc, hT⟩ := h.2 d hd
    exact ⟨fun h1 ↦ hk (h1 ▸ hc), fun h1 ↦ hk (Finset.mem_insert_of_mem (hT h1))⟩

/-- If `M.avoids k`, then `M.eval · z` is invariant under replacing row/column `k`. -/
theorem JResMonom.eval_replaceRow_of_avoids {N : ℕ} {M : JResMonom N} {k : Fin N}
    (hav : M.avoids k) (x : UpperTri N → ℝ) (y : {p : UpperTri N // rowIncident k p} → ℝ)
    (z : ℂ) : M.eval (replaceRow k x y) z = M.eval x z := by
  unfold JResMonom.eval
  congr 1
  · congr 1
    refine congrArg List.prod (List.map_congr_left fun e he ↦ ?_)
    exact congrFun (congrFun (minorRes_symmMatrixOfUpper_replaceRow (hav.1 e he) x y z) e.a) e.b
  · refine congrArg List.prod (List.map_congr_left fun d hd ↦ ?_)
    exact congrFun (congrFun (minorRes_symmMatrixOfUpper_replaceRow (hav.2 d hd) x y z) d.c) d.c

/-- `M.eval · z` is continuous on upper-triangular matrix entries for `z.im ≠ 0`. -/
theorem JResMonom.continuous_eval {N : ℕ} (M : JResMonom N) {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun x : UpperTri N → ℝ ↦ M.eval x z) := by
  have hprod_cont : ∀ {α : Type} (l : List α) (f : α → (UpperTri N → ℝ) → ℂ),
      (∀ a ∈ l, Continuous (f a)) → Continuous (fun x ↦ (l.map fun a ↦ f a x).prod) := by
    intro α l f hf
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil]; exact continuous_const
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hf a List.mem_cons_self).mul (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
  have hnum : Continuous (fun x ↦
      (M.num.map fun e ↦ Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b).prod) :=
    hprod_cont M.num (fun e x ↦ Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b)
      fun e _ ↦ continuous_minorRes_apply e.T hz e.a e.b
  have hden : Continuous (fun x ↦
      (M.den.map fun d ↦ Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c).prod) :=
    hprod_cont M.den (fun d x ↦ Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c)
      fun d _ ↦ continuous_minorRes_apply d.T hz d.c d.c
  have hden_ne : ∀ x : UpperTri N → ℝ,
      (M.den.map fun d ↦ Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c).prod ≠ 0 :=
    fun x ↦ List.prod_ne_zero (by
      intro hmem
      obtain ⟨d, _, hd0⟩ := List.mem_map.mp hmem
      exact (isHermitian_symmMatrixOfUpper N x).jMinRes_diag_ne_zero hz d.hc hd0)
  unfold JResMonom.eval
  exact (continuous_const.mul hnum).div hden hden_ne

private def initMonomial {N : ℕ} (i0 : Fin N) : JResMonom N where
  sign := 1
  hsign := Or.inl rfl
  num := []
  den := [⟨i0, ∅, Finset.notMem_empty i0⟩]
  hbal := rfl

private lemma initMonomial_eval {N : ℕ} (i0 : Fin N) (x : UpperTri N → ℝ) (z : ℂ) :
    (initMonomial i0).eval x z = (Matrix.jMinRes (symmMatrixOfUpper N x) ∅ z i0 i0)⁻¹ := by
  simp [initMonomial, JResMonom.eval]

private lemma norm_sign_eq_one {s : ℤ} (hs : s = 1 ∨ s = -1) : ‖(s : ℂ)‖ = 1 := by
  rcases hs with rfl | rfl <;> simp

/-- Good-event norm bound for `m_sc(z) * M.eval x z` from diagonal lower and off-diagonal
upper bounds. -/
theorem JResMonom.norm_mul_eval_le_good {N : ℕ} {M : JResMonom N}
    {x : UpperTri N → ℝ} {z : ℂ} (hz : 0 < z.im) {K : ℕ} {Ψ : ℝ} (hΨ_nn : 0 ≤ Ψ)
    (hcard_n : ∀ e ∈ M.num, e.T.card ≤ K) (hcard_d : ∀ d ∈ M.den, d.T.card ≤ K)
    (hdiag : ∀ T : Finset (Fin N), T.card ≤ K → ∀ i : Fin N, i ∉ T →
      (2 / 3 : ℝ) * ‖resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖)
    (hoff : ∀ T : Finset (Fin N), T.card ≤ K → ∀ a : Fin N, a ∉ T →
      ∀ b : Fin N, b ∉ T → a ≠ b →
        ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z a b‖ ≤
          ‖resolventTransform (semicircleReal 0 1) z‖ * Ψ) :
    ‖resolventTransform (semicircleReal 0 1) z * M.eval x z‖ ≤
      (3 / 2 : ℝ) ^ (M.num.length + 1) * Ψ ^ M.num.length := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hlist_le : ∀ {α : Type} (l : List α) (f : α → ℂ) {C : ℝ}, 0 ≤ C →
      (∀ a ∈ l, ‖f a‖ ≤ C) → ‖(l.map f).prod‖ ≤ C ^ l.length := by
    intro α l f C hC hle
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
      exact mul_le_mul (hle a List.mem_cons_self)
        (ih fun b hb ↦ hle b (List.mem_cons_of_mem a hb)) (norm_nonneg _) hC
  have hlist_ge : ∀ {α : Type} (l : List α) (f : α → ℂ) {C : ℝ}, 0 ≤ C →
      (∀ a ∈ l, C ≤ ‖f a‖) → C ^ l.length ≤ ‖(l.map f).prod‖ := by
    intro α l f C hC hge
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
      exact mul_le_mul (hge a List.mem_cons_self)
        (ih fun b hb ↦ hge b (List.mem_cons_of_mem a hb)) (pow_nonneg hC _) (norm_nonneg _)
  set numP := (M.num.map fun e ↦ Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b).prod
  set denP := (M.den.map fun d ↦ Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c).prod
  have hnum_le : ‖numP‖ ≤ (‖m‖ * Ψ) ^ M.num.length :=
    hlist_le M.num (fun e ↦ Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b) (by positivity)
      fun e he ↦ hoff e.T (hcard_n e he) e.a e.ha e.b e.hb e.hab
  have hden_ge : ((2 / 3 : ℝ) * ‖m‖) ^ (M.num.length + 1) ≤ ‖denP‖ := by
    rw [← M.hbal]
    exact hlist_ge M.den (fun d ↦ Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c)
      (by positivity) fun d hd ↦ hdiag d.T (hcard_d d hd) d.c d.hc
  have hden_pos : 0 < ((2 / 3 : ℝ) * ‖m‖) ^ (M.num.length + 1) := by positivity
  unfold JResMonom.eval
  rw [norm_mul, norm_div, norm_mul, norm_sign_eq_one M.hsign, one_mul, ← mul_div_assoc]
  calc ‖m‖ * ‖numP‖ / ‖denP‖
      ≤ ‖m‖ * (‖m‖ * Ψ) ^ M.num.length /
          ((2 / 3 : ℝ) * ‖m‖) ^ (M.num.length + 1) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le hm_pos.le) hden_pos hden_ge
    _ = (3 / 2 : ℝ) ^ (M.num.length + 1) * Ψ ^ M.num.length := by
        rw [mul_pow, mul_pow, ← mul_assoc, ← pow_succ']
        have h1 : ‖m‖ ^ (M.num.length + 1) ≠ 0 := by positivity
        rw [mul_comm ((2 / 3 : ℝ) ^ (M.num.length + 1)), mul_div_mul_left _ _ h1,
          div_eq_mul_inv, ← inv_pow, show (2 / 3 : ℝ)⁻¹ = 3 / 2 by norm_num]
        ring

/-- Universal `entrySum` domination bound for `m_sc(z) * M.eval x z`. -/
theorem JResMonom.norm_mul_eval_le_entrySum {N : ℕ} (hN : 1 ≤ N) (M : JResMonom N)
    (x : UpperTri N → ℝ) {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) (hz_hi : z.im ≤ 10)
    (hre : |z.re| ≤ (N : ℝ)) {D : ℕ} (hD : M.num.length ≤ D) :
    ‖resolventTransform (semicircleReal 0 1) z * M.eval x z‖ ≤
      (13 * (N : ℝ) ^ 2) ^ (D + 1) * entrySum N x ^ (2 * (D + 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz_pos : 0 < z.im := (inv_pos.mpr hNpos).trans_le hz_lo
  have hinv_im : z.im⁻¹ ≤ (N : ℝ) := by rw [inv_le_comm₀ hz_pos hNpos]; exact hz_lo
  have hm1 : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
    norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
  have hS1 : 1 ≤ entrySum N x := one_le_entrySum N x
  set numP := (M.num.map fun e ↦ Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b).prod
  set denP := (M.den.map fun d ↦ Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c).prod
  have hnum_le : ‖numP‖ ≤ (N : ℝ) ^ M.num.length := by
    have aux : ∀ l : List (OffDiagEntry N),
        ‖(l.map fun e ↦ Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b).prod‖ ≤
          (N : ℝ) ^ l.length := fun l ↦ by
      induction l with
      | nil => simp
      | cons e rest ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
        have he := (isHermitian_symmMatrixOfUpper N x).norm_minorRes_apply_le
          e.T hz_pos.ne' e.a e.b
        rw [abs_of_pos hz_pos] at he
        exact mul_le_mul (he.trans hinv_im) ih (norm_nonneg _) hNpos.le
    exact aux M.num
  have hden_inv_le : ‖denP⁻¹‖ ≤ (13 * (N : ℝ) * entrySum N x ^ 2) ^ M.den.length := by
    have aux : ∀ l : List (DiagEntry N),
        ‖((l.map fun d ↦
            Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c).prod)⁻¹‖ ≤
          (13 * (N : ℝ) * entrySum N x ^ 2) ^ l.length := fun l ↦ by
      induction l with
      | nil => simp
      | cons d rest ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, mul_inv, norm_mul, pow_succ']
        have hd := norm_inv_minorRes_diag_le_entrySum hN x hz_lo hz_hi hre d.hc
        exact mul_le_mul hd ih (norm_nonneg _) (by positivity)
    exact aux M.den
  unfold JResMonom.eval
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_sign_eq_one M.hsign, one_mul]
  set B : ℝ := (13 * (N : ℝ) * entrySum N x ^ 2) ^ (M.num.length + 1)
  have hbase : ‖resolventTransform (semicircleReal 0 1) z‖ * (‖numP‖ * ‖denP⁻¹‖) ≤
      (N : ℝ) ^ M.num.length * B := by
    have h1 : ‖numP‖ * ‖denP⁻¹‖ ≤ (N : ℝ) ^ M.num.length * B := by
      dsimp only [B]; rw [← M.hbal]
      exact mul_le_mul hnum_le hden_inv_le (norm_nonneg _) (by positivity)
    calc ‖resolventTransform (semicircleReal 0 1) z‖ * (‖numP‖ * ‖denP⁻¹‖)
        ≤ 1 * ((N : ℝ) ^ M.num.length * B) := mul_le_mul hm1 h1 (by positivity) zero_le_one
      _ = _ := one_mul _
  refine hbase.trans ?_
  have h1 : (N : ℝ) ^ M.num.length ≤ (N : ℝ) ^ (M.num.length + 1) :=
    pow_le_pow_right₀ hN1 (Nat.le_succ _)
  have h2 : (N : ℝ) ^ (M.num.length + 1) * B =
      (13 * (N : ℝ) ^ 2 * entrySum N x ^ 2) ^ (M.num.length + 1) := by
    dsimp only [B]; rw [← mul_pow]; congr 1; ring
  have h3 : 1 ≤ 13 * (N : ℝ) ^ 2 * entrySum N x ^ 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have : (1 : ℝ) ≤ entrySum N x ^ 2 := one_le_pow₀ hS1
    nlinarith
  calc (N : ℝ) ^ M.num.length * B
      ≤ (N : ℝ) ^ (M.num.length + 1) * B := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (13 * (N : ℝ) ^ 2 * entrySum N x ^ 2) ^ (M.num.length + 1) := h2
    _ ≤ (13 * (N : ℝ) ^ 2 * entrySum N x ^ 2) ^ (D + 1) :=
        pow_le_pow_right₀ h3 (Nat.succ_le_succ hD)
    _ = (13 * (N : ℝ) ^ 2) ^ (D + 1) * entrySum N x ^ (2 * (D + 1)) := by
        rw [mul_pow, ← pow_mul]

private def OffDiagEntry.insertIdx {N : ℕ} (k : Fin N) (e : OffDiagEntry N)
    (hak : e.a ≠ k) (hbk : e.b ≠ k) : OffDiagEntry N where
  a := e.a
  b := e.b
  T := insert k e.T
  hab := e.hab
  ha := fun h ↦ (Finset.mem_insert.mp h).elim hak e.ha
  hb := fun h ↦ (Finset.mem_insert.mp h).elim hbk e.hb

private def DiagEntry.insertIdx {N : ℕ} (k : Fin N) (d : DiagEntry N)
    (hck : d.c ≠ k) : DiagEntry N where
  c := d.c
  T := insert k d.T
  hc := fun h ↦ (Finset.mem_insert.mp h).elim hck d.hc

private def expandNum {N : ℕ} (k : Fin N) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (den : List (DiagEntry N)) :
    ∀ (acc rest : List (OffDiagEntry N)),
      den.length = acc.length + rest.length + 1 →
      (∀ e ∈ rest, e.a ≠ k ∧ e.b ≠ k ∧ k ∉ e.T) →
      List (JResMonom N) × List (OffDiagEntry N)
  | acc, [], _, _ => ([], acc.reverse)
  | acc, e :: rest, hbal, hfr =>
    let he := hfr e List.mem_cons_self
    let e' := e.insertIdx k he.1 he.2.1
    let e1 : OffDiagEntry N := ⟨e.a, k, e.T, he.1, e.ha, he.2.2⟩
    let e2 : OffDiagEntry N := ⟨k, e.b, e.T, he.2.1.symm, he.2.2, e.hb⟩
    let dk : DiagEntry N := ⟨k, e.T, he.2.2⟩
    let rem : JResMonom N :=
      { sign := sign
        hsign := hsign
        num := acc.reverse ++ e1 :: e2 :: rest
        den := dk :: den
        hbal := by simp [List.length_append, hbal]; omega }
    let next := expandNum k sign hsign den (e' :: acc) rest
      (by simp at hbal ⊢; omega)
      (fun e0 he0 ↦ hfr e0 (List.mem_cons_of_mem e he0))
    (rem :: next.1, next.2)

private lemma expandNum_lengths {N : ℕ} (k : Fin N) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (den : List (DiagEntry N)) :
    ∀ (acc rest : List (OffDiagEntry N))
      (hbal : den.length = acc.length + rest.length + 1)
      (hfr : ∀ e ∈ rest, e.a ≠ k ∧ e.b ≠ k ∧ k ∉ e.T),
      (expandNum k sign hsign den acc rest hbal hfr).2.length = acc.length + rest.length ∧
      (expandNum k sign hsign den acc rest hbal hfr).1.length = rest.length := by
  intro acc rest
  induction rest generalizing acc with
  | nil => intro _ _; simp [expandNum]
  | cons e rest ih =>
    intro hbal hfr
    have h := ih (e.insertIdx k (hfr e List.mem_cons_self).1 (hfr e List.mem_cons_self).2.1 :: acc)
      (by simp at hbal ⊢; omega) (fun e0 he0 ↦ hfr e0 (List.mem_cons_of_mem e he0))
    simp only [expandNum, List.length_cons] at h ⊢
    omega

private lemma expandNum_props {N : ℕ} (k : Fin N) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (den : List (DiagEntry N)) :
    ∀ (acc rest : List (OffDiagEntry N))
      (hbal : den.length = acc.length + rest.length + 1)
      (hfr : ∀ e ∈ rest, e.a ≠ k ∧ e.b ≠ k ∧ k ∉ e.T),
      let res := expandNum k sign hsign den acc rest hbal hfr
      ((∀ a ∈ acc, k ∈ a.T) → ∀ e ∈ res.2, k ∈ e.T) ∧
      (∀ i0 S, (∀ e ∈ acc, e.a ∈ insert i0 (insert k S) ∧
          e.b ∈ insert i0 (insert k S) ∧ e.T ⊆ insert k S) →
        (∀ e ∈ rest, e.a ∈ insert i0 S ∧ e.b ∈ insert i0 S ∧ e.T ⊆ S) →
        (∀ d ∈ den, d.c ∈ insert i0 S ∧ d.T ⊆ S) →
        (∀ e ∈ res.2, e.a ∈ insert i0 (insert k S) ∧ e.b ∈ insert i0 (insert k S) ∧
          e.T ⊆ insert k S) ∧
        (∀ R ∈ res.1, R.indicesIn i0 (insert k S))) ∧
      (∀ j : Fin N, (∀ e ∈ acc, j ∈ e.T) → (∀ e ∈ rest, j ∈ e.T) →
        (∀ d ∈ den, j ∈ d.T) →
        (∀ e ∈ res.2, j ∈ e.T) ∧ (∀ R ∈ res.1, R.avoids j)) ∧
      (∀ R ∈ res.1, R.num.length = acc.length + rest.length + 1) ∧
      (∀ (x : UpperTri N → ℝ) {z : ℂ}, z.im ≠ 0 →
        (JResMonom.mk sign hsign (acc.reverse ++ rest) den
          (by simp [List.length_append, hbal])).eval x z =
        (JResMonom.mk sign hsign res.2 den
          (by rw [(expandNum_lengths k sign hsign den acc rest hbal hfr).1]; exact hbal)).eval x z +
          (res.1.map fun R ↦ R.eval x z).sum) := by
  intro acc rest
  induction rest generalizing acc with
  | nil =>
    intro hbal hfr
    refine ⟨fun hacc e he ↦ hacc e (List.mem_reverse.mp he), ?_, ?_, ?_, ?_⟩
    · intro i0 S hacc _ _
      exact ⟨fun e he ↦ hacc e (List.mem_reverse.mp he), fun R hR ↦ nomatch hR⟩
    · intro j hacc _ _
      exact ⟨fun e he ↦ hacc e (List.mem_reverse.mp he), fun R hR ↦ nomatch hR⟩
    · intro R hR; exact nomatch hR
    · intro x z _; simp [expandNum]
  | cons e rest ih =>
    intro hbal hfr
    have he := hfr e List.mem_cons_self
    let e' := e.insertIdx k he.1 he.2.1
    let e1 : OffDiagEntry N := ⟨e.a, k, e.T, he.1, e.ha, he.2.2⟩
    let e2 : OffDiagEntry N := ⟨k, e.b, e.T, he.2.1.symm, he.2.2, e.hb⟩
    let dk : DiagEntry N := ⟨k, e.T, he.2.2⟩
    let rem : JResMonom N :=
      { sign := sign
        hsign := hsign
        num := acc.reverse ++ e1 :: e2 :: rest
        den := dk :: den
        hbal := by simp [List.length_append, hbal]; omega }
    have hbal' : den.length = (e' :: acc).length + rest.length + 1 := by simp at hbal ⊢; omega
    have hfr' : ∀ e0 ∈ rest, e0.a ≠ k ∧ e0.b ≠ k ∧ k ∉ e0.T :=
      fun e0 he0 ↦ hfr e0 (List.mem_cons_of_mem e he0)
    obtain ⟨hk_ih, hind_ih, hav_ih, hlen_ih, heval_ih⟩ := ih (e' :: acc) hbal' hfr'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hacc e0 he0
      refine hk_ih (fun a ha ↦ ?_) e0 he0
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact Finset.mem_insert_self k e.T
      · exact hacc a ha'
    · intro i0 S hacc hrest hden
      have heS := hrest e List.mem_cons_self
      have hsub_ins : insert i0 S ⊆ insert i0 (insert k S) :=
        Finset.insert_subset_insert i0 (Finset.subset_insert k S)
      have hk_in : k ∈ insert i0 (insert k S) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self k S)
      have hacc' : ∀ a ∈ e' :: acc, a.a ∈ insert i0 (insert k S) ∧
          a.b ∈ insert i0 (insert k S) ∧ a.T ⊆ insert k S := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨hsub_ins heS.1, hsub_ins heS.2.1, Finset.insert_subset_insert k heS.2.2⟩
        · exact hacc a ha'
      obtain ⟨h2, h1⟩ := hind_ih i0 S hacc'
        (fun e0 he0 ↦ hrest e0 (List.mem_cons_of_mem e he0)) hden
      refine ⟨h2, fun R hR ↦ ?_⟩
      rcases List.mem_cons.mp hR with rfl | hR'
      · refine ⟨fun e0 he0 ↦ ?_, fun d hd ↦ ?_⟩
        · rcases List.mem_append.mp he0 with hL | hR0
          · exact hacc e0 (List.mem_reverse.mp hL)
          · rcases List.mem_cons.mp hR0 with rfl | hR1
            · exact ⟨hsub_ins heS.1, hk_in, heS.2.2.trans (Finset.subset_insert k S)⟩
            · rcases List.mem_cons.mp hR1 with rfl | hR2
              · exact ⟨hk_in, hsub_ins heS.2.1, heS.2.2.trans (Finset.subset_insert k S)⟩
              · have := hrest e0 (List.mem_cons_of_mem e hR2)
                exact ⟨hsub_ins this.1, hsub_ins this.2.1,
                  this.2.2.trans (Finset.subset_insert k S)⟩
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact ⟨hk_in, heS.2.2.trans (Finset.subset_insert k S)⟩
          · have := hden d hd'
            exact ⟨hsub_ins this.1, this.2.trans (Finset.subset_insert k S)⟩
      · exact h1 R hR'
    · intro j hacc hrest hden
      have hej : j ∈ e.T := hrest e List.mem_cons_self
      have hacc' : ∀ a ∈ e' :: acc, j ∈ a.T := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Finset.mem_insert_of_mem hej
        · exact hacc a ha'
      obtain ⟨h2, h1⟩ := hav_ih j hacc'
        (fun e0 he0 ↦ hrest e0 (List.mem_cons_of_mem e he0)) hden
      refine ⟨h2, fun R hR ↦ ?_⟩
      rcases List.mem_cons.mp hR with rfl | hR'
      · refine ⟨fun e0 he0 ↦ ?_, fun d hd ↦ ?_⟩
        · rcases List.mem_append.mp he0 with hL | hR0
          · exact hacc e0 (List.mem_reverse.mp hL)
          · rcases List.mem_cons.mp hR0 with rfl | hR1
            · exact hej
            · rcases List.mem_cons.mp hR1 with rfl | hR2
              · exact hej
              · exact hrest e0 (List.mem_cons_of_mem e hR2)
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact hej
          · exact hden d hd'
      · exact h1 R hR'
    · intro R hR
      rcases List.mem_cons.mp hR with rfl | hR'
      · simp; omega
      · have h1 := hlen_ih R hR'; simp at h1 ⊢; omega
    · intro x z hz
      have hih := heval_ih x hz
      have hrev : (e' :: acc).reverse ++ rest = acc.reverse ++ e' :: rest := by simp
      have hstep : (JResMonom.mk sign hsign (acc.reverse ++ e :: rest) den
            (by simp; omega)).eval x z =
          (JResMonom.mk sign hsign ((e' :: acc).reverse ++ rest) den
            (by simp; omega)).eval x z + rem.eval x z := by
        have hsub := (isHermitian_symmMatrixOfUpper N x).minorRes_sub_insert
          (T := e.T) hz he.2.2 e'.ha e'.hb
        dsimp only [e', OffDiagEntry.insertIdx] at hsub
        have hGeq : Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b =
            Matrix.jMinRes (symmMatrixOfUpper N x) (insert k e.T) z e.a e.b +
              Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a k *
                Matrix.jMinRes (symmMatrixOfUpper N x) e.T z k e.b /
                Matrix.jMinRes (symmMatrixOfUpper N x) e.T z k k := by
          linear_combination hsub
        simp only [JResMonom.eval, hrev, rem, e', e1, e2, dk,
          List.map_append, List.prod_append, List.map_cons, List.prod_cons]
        dsimp only [OffDiagEntry.insertIdx]
        conv_lhs => rw [hGeq]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      simp only [expandNum, List.map_cons, List.sum_cons]
      rw [hstep, hih]
      ring

private def expandDen {N : ℕ} (k : Fin N) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (num : List (OffDiagEntry N)) :
    ∀ (acc rest : List (DiagEntry N)),
      acc.length + rest.length = num.length + 1 →
      (∀ d ∈ rest, d.c ≠ k ∧ k ∉ d.T) →
      List (JResMonom N) × List (DiagEntry N)
  | acc, [], _, _ => ([], acc.reverse)
  | acc, d :: rest, hbal, hfr =>
    let hd := hfr d List.mem_cons_self
    let d' := d.insertIdx k hd.1
    let e1 : OffDiagEntry N := ⟨d.c, k, d.T, hd.1, d.hc, hd.2⟩
    let e2 : OffDiagEntry N := ⟨k, d.c, d.T, hd.1.symm, hd.2, d.hc⟩
    let dk : DiagEntry N := ⟨k, d.T, hd.2⟩
    let rem : JResMonom N :=
      { sign := -sign
        hsign := hsign.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega))
        num := e1 :: e2 :: num
        den := acc.reverse ++ d :: d' :: dk :: rest
        hbal := by simp at hbal ⊢; omega }
    let next := expandDen k sign hsign num (d' :: acc) rest
      (by simp at hbal ⊢; omega)
      (fun d0 hd0 ↦ hfr d0 (List.mem_cons_of_mem d hd0))
    (rem :: next.1, next.2)

private lemma expandDen_lengths {N : ℕ} (k : Fin N) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (num : List (OffDiagEntry N)) :
    ∀ (acc rest : List (DiagEntry N))
      (hbal : acc.length + rest.length = num.length + 1)
      (hfr : ∀ d ∈ rest, d.c ≠ k ∧ k ∉ d.T),
      (expandDen k sign hsign num acc rest hbal hfr).2.length = acc.length + rest.length ∧
      (expandDen k sign hsign num acc rest hbal hfr).1.length = rest.length := by
  intro acc rest
  induction rest generalizing acc with
  | nil => intro _ _; simp [expandDen]
  | cons d rest ih =>
    intro hbal hfr
    have h := ih (d.insertIdx k (hfr d List.mem_cons_self).1 :: acc)
      (by simp at hbal ⊢; omega) (fun d0 hd0 ↦ hfr d0 (List.mem_cons_of_mem d hd0))
    simp only [expandDen, List.length_cons] at h ⊢
    omega

private lemma expandDen_props {N : ℕ} (k : Fin N) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (num : List (OffDiagEntry N)) :
    ∀ (acc rest : List (DiagEntry N))
      (hbal : acc.length + rest.length = num.length + 1)
      (hfr : ∀ d ∈ rest, d.c ≠ k ∧ k ∉ d.T),
      let res := expandDen k sign hsign num acc rest hbal hfr
      ((∀ a ∈ acc, k ∈ a.T) → ∀ d ∈ res.2, k ∈ d.T) ∧
      (∀ i0 S, (∀ e ∈ num, e.a ∈ insert i0 (insert k S) ∧
          e.b ∈ insert i0 (insert k S) ∧ e.T ⊆ insert k S) →
        (∀ d ∈ acc, d.c ∈ insert i0 (insert k S) ∧ d.T ⊆ insert k S) →
        (∀ d ∈ rest, d.c ∈ insert i0 S ∧ d.T ⊆ S) →
        (∀ d ∈ res.2, d.c ∈ insert i0 (insert k S) ∧ d.T ⊆ insert k S) ∧
        (∀ R ∈ res.1, R.indicesIn i0 (insert k S))) ∧
      (∀ j : Fin N, (∀ e ∈ num, j ∈ e.T) → (∀ d ∈ acc, j ∈ d.T) →
        (∀ d ∈ rest, j ∈ d.T) →
        (∀ d ∈ res.2, j ∈ d.T) ∧ (∀ R ∈ res.1, R.avoids j)) ∧
      (∀ R ∈ res.1, R.num.length = num.length + 2) ∧
      (∀ (x : UpperTri N → ℝ) {z : ℂ}, z.im ≠ 0 →
        (JResMonom.mk sign hsign num (acc.reverse ++ rest)
          (by simp [List.length_append, hbal])).eval x z =
        (JResMonom.mk sign hsign num res.2
          (by rw [(expandDen_lengths k sign hsign num acc rest hbal hfr).1]; exact hbal)).eval x z +
          (res.1.map fun R ↦ R.eval x z).sum) := by
  intro acc rest
  induction rest generalizing acc with
  | nil =>
    intro hbal hfr
    refine ⟨fun hacc d hd ↦ hacc d (List.mem_reverse.mp hd), ?_, ?_, ?_, ?_⟩
    · intro i0 S _ hacc _
      exact ⟨fun d hd ↦ hacc d (List.mem_reverse.mp hd), fun R hR ↦ nomatch hR⟩
    · intro j _ hacc _
      exact ⟨fun d hd ↦ hacc d (List.mem_reverse.mp hd), fun R hR ↦ nomatch hR⟩
    · intro R hR; exact nomatch hR
    · intro x z _; simp [expandDen]
  | cons d rest ih =>
    intro hbal hfr
    have hd := hfr d List.mem_cons_self
    let d' := d.insertIdx k hd.1
    let e1 : OffDiagEntry N := ⟨d.c, k, d.T, hd.1, d.hc, hd.2⟩
    let e2 : OffDiagEntry N := ⟨k, d.c, d.T, hd.1.symm, hd.2, d.hc⟩
    let dk : DiagEntry N := ⟨k, d.T, hd.2⟩
    let rem : JResMonom N :=
      { sign := -sign
        hsign := hsign.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega))
        num := e1 :: e2 :: num
        den := acc.reverse ++ d :: d' :: dk :: rest
        hbal := by simp at hbal ⊢; omega }
    have hbal' : (d' :: acc).length + rest.length = num.length + 1 := by simp at hbal ⊢; omega
    have hfr' : ∀ d0 ∈ rest, d0.c ≠ k ∧ k ∉ d0.T :=
      fun d0 hd0 ↦ hfr d0 (List.mem_cons_of_mem d hd0)
    obtain ⟨hk_ih, hind_ih, hav_ih, hlen_ih, heval_ih⟩ := ih (d' :: acc) hbal' hfr'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hacc d0 hd0
      refine hk_ih (fun a ha ↦ ?_) d0 hd0
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact Finset.mem_insert_self k d.T
      · exact hacc a ha'
    · intro i0 S hnum hacc hrest
      have hdS := hrest d List.mem_cons_self
      have hsub_ins : insert i0 S ⊆ insert i0 (insert k S) :=
        Finset.insert_subset_insert i0 (Finset.subset_insert k S)
      have hk_in : k ∈ insert i0 (insert k S) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self k S)
      have hacc' : ∀ a ∈ d' :: acc,
          a.c ∈ insert i0 (insert k S) ∧ a.T ⊆ insert k S := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨hsub_ins hdS.1, Finset.insert_subset_insert k hdS.2⟩
        · exact hacc a ha'
      obtain ⟨h2, h1⟩ := hind_ih i0 S hnum hacc'
        (fun d0 hd0 ↦ hrest d0 (List.mem_cons_of_mem d hd0))
      refine ⟨h2, fun R hR ↦ ?_⟩
      rcases List.mem_cons.mp hR with rfl | hR'
      · refine ⟨fun e0 he0 ↦ ?_, fun d0 hd0 ↦ ?_⟩
        · rcases List.mem_cons.mp he0 with rfl | h1'
          · exact ⟨hsub_ins hdS.1, hk_in, hdS.2.trans (Finset.subset_insert k S)⟩
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact ⟨hk_in, hsub_ins hdS.1, hdS.2.trans (Finset.subset_insert k S)⟩
            · exact hnum e0 h2'
        · rcases List.mem_append.mp hd0 with hL | hR0
          · exact hacc d0 (List.mem_reverse.mp hL)
          · rcases List.mem_cons.mp hR0 with rfl | hR1
            · exact ⟨hsub_ins hdS.1, hdS.2.trans (Finset.subset_insert k S)⟩
            · rcases List.mem_cons.mp hR1 with rfl | hR2
              · exact ⟨hsub_ins hdS.1, Finset.insert_subset_insert k hdS.2⟩
              · rcases List.mem_cons.mp hR2 with rfl | hR3
                · exact ⟨hk_in, hdS.2.trans (Finset.subset_insert k S)⟩
                · have := hrest d0 (List.mem_cons_of_mem d hR3)
                  exact ⟨hsub_ins this.1, this.2.trans (Finset.subset_insert k S)⟩
      · exact h1 R hR'
    · intro j hnum hacc hrest
      have hdj : j ∈ d.T := hrest d List.mem_cons_self
      have hacc' : ∀ a ∈ d' :: acc, j ∈ a.T := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Finset.mem_insert_of_mem hdj
        · exact hacc a ha'
      obtain ⟨h2, h1⟩ := hav_ih j hnum hacc'
        (fun d0 hd0 ↦ hrest d0 (List.mem_cons_of_mem d hd0))
      refine ⟨h2, fun R hR ↦ ?_⟩
      rcases List.mem_cons.mp hR with rfl | hR'
      · refine ⟨fun e0 he0 ↦ ?_, fun d0 hd0 ↦ ?_⟩
        · rcases List.mem_cons.mp he0 with rfl | h1'
          · exact hdj
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact hdj
            · exact hnum e0 h2'
        · rcases List.mem_append.mp hd0 with hL | hR0
          · exact hacc d0 (List.mem_reverse.mp hL)
          · rcases List.mem_cons.mp hR0 with rfl | hR1
            · exact hdj
            · rcases List.mem_cons.mp hR1 with rfl | hR2
              · exact Finset.mem_insert_of_mem hdj
              · rcases List.mem_cons.mp hR2 with rfl | hR3
                · exact hdj
                · exact hrest d0 (List.mem_cons_of_mem d hR3)
      · exact h1 R hR'
    · intro R hR
      rcases List.mem_cons.mp hR with rfl | hR'
      · rfl
      · exact hlen_ih R hR'
    · intro x z hz
      have hih := heval_ih x hz
      have hrev : (d' :: acc).reverse ++ rest = acc.reverse ++ d' :: rest := by simp
      have hstep : (JResMonom.mk sign hsign num (acc.reverse ++ d :: rest)
            (by simp; omega)).eval x z =
          (JResMonom.mk sign hsign num ((d' :: acc).reverse ++ rest)
            (by simp; omega)).eval x z + rem.eval x z := by
        have hsub := (isHermitian_symmMatrixOfUpper N x).inv_minorRes_diag_sub_insert
          (T := d.T) hz hd.2 d'.hc
        dsimp only [d', DiagEntry.insertIdx] at hsub
        have hGeq : (Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c)⁻¹ =
            (Matrix.jMinRes (symmMatrixOfUpper N x) (insert k d.T) z d.c d.c)⁻¹ +
              -(Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c k *
                  Matrix.jMinRes (symmMatrixOfUpper N x) d.T z k d.c) /
                (Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c *
                  Matrix.jMinRes (symmMatrixOfUpper N x) (insert k d.T) z d.c d.c *
                  Matrix.jMinRes (symmMatrixOfUpper N x) d.T z k k) := by
          linear_combination hsub
        simp only [JResMonom.eval, hrev, rem, d', e1, e2, dk,
          List.map_append, List.prod_append, List.map_cons, List.prod_cons, Int.cast_neg]
        dsimp only [DiagEntry.insertIdx]
        simp only [div_eq_mul_inv, mul_inv]
        conv_lhs => rw [hGeq]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      simp only [expandDen, List.map_cons, List.sum_cons]
      rw [hstep, hih]
      ring

/-- Single-index expansion of a monomial `M` in index `k` with degree cap `cap`. -/
private def expandOne {N : ℕ} (cap : ℕ) (k : Fin N) (M : JResMonom N) :
    List (JResMonom N) :=
  if h : M.num.length < cap ∧ M.fresh k then
    let p1 := expandNum k M.sign M.hsign M.den [] M.num (by simpa using M.hbal) h.2.1
    let hlen1 : p1.2.length = M.num.length := by
      simpa using (expandNum_lengths k M.sign M.hsign M.den [] M.num
        (by simpa using M.hbal) h.2.1).1
    let p2 := expandDen k M.sign M.hsign p1.2 [] M.den
      (by simp [hlen1, M.hbal]) h.2.2
    let hlen2 : p2.2.length = M.den.length := by
      simpa using (expandDen_lengths k M.sign M.hsign p1.2 [] M.den
        (by simp [hlen1, M.hbal]) h.2.2).1
    let M_av : JResMonom N := ⟨M.sign, M.hsign, p1.2, p2.2, by rw [hlen1, hlen2, M.hbal]⟩
    M_av :: (p1.1 ++ p2.1)
  else [M]

/-- Multi-index expansion folding `expandOne` over a list `ks` of indices. -/
private def expandList {N : ℕ} (cap : ℕ) (ks : List (Fin N)) (ms : List (JResMonom N)) :
    List (JResMonom N) :=
  ks.foldl (fun cur k ↦ cur.flatMap (expandOne cap k)) ms

/-- Structural invariant for a monomial after expanding along indices `seen` avoiding `i0`. -/
def MonomialInv {N : ℕ} (cap : ℕ) (i0 : Fin N) (seen : Finset (Fin N))
    (M : JResMonom N) : Prop :=
  M.indicesIn i0 seen ∧
  M.num.length ≤ cap + 1 ∧
  (cap ≤ M.num.length ∨
    (M.num.length = 0 ∧ (seen.filter fun j ↦ ¬ M.avoids j).card = 0 ∧
      M.sign = 1 ∧ ∃ T : Finset (Fin N), T ⊆ seen ∧ ∃ hc : i0 ∉ T,
        M.den = [⟨i0, T, hc⟩]) ∨
    (seen.filter fun j ↦ ¬ M.avoids j).card + 1 ≤ M.num.length)

private lemma expandOne_spec {N : ℕ} (cap : ℕ) {i0 k : Fin N} {seen : Finset (Fin N)}
    (hk : k ∉ insert i0 seen) {M : JResMonom N} (hM : MonomialInv cap i0 seen M) :
    (expandOne cap k M).length ≤ 2 * cap + 2 ∧
    (∀ M' ∈ expandOne cap k M, MonomialInv cap i0 (insert k seen) M') ∧
    (∀ (x : UpperTri N → ℝ) {z : ℂ}, z.im ≠ 0 →
      M.eval x z = ((expandOne cap k M).map fun M' ↦ M'.eval x z).sum) := by
  have hfr : M.fresh k := M.fresh_of_indicesIn hM.1 hk
  have hsub_seen : seen ⊆ insert k seen := Finset.subset_insert k seen
  have hsub_ins : insert i0 seen ⊆ insert i0 (insert k seen) :=
    Finset.insert_subset_insert i0 hsub_seen
  by_cases hlt : M.num.length < cap
  · have hcond : M.num.length < cap ∧ M.fresh k := ⟨hlt, hfr⟩
    set p1 := expandNum k M.sign M.hsign M.den [] M.num (by simpa using M.hbal) hfr.1
    have hlen1 := expandNum_lengths k M.sign M.hsign M.den [] M.num (by simpa using M.hbal) hfr.1
    have hlen1_2 : p1.2.length = M.num.length := by
      simpa only [List.length_nil, zero_add] using hlen1.1
    have hlen1_1 : p1.1.length = M.num.length := hlen1.2
    set p2 := expandDen k M.sign M.hsign p1.2 [] M.den (by simp [hlen1_2, M.hbal]) hfr.2
    have hlen2 := expandDen_lengths k M.sign M.hsign p1.2 [] M.den
      (by simp [hlen1_2, M.hbal]) hfr.2
    have hlen2_2 : p2.2.length = M.den.length := by
      simpa only [List.length_nil, zero_add] using hlen2.1
    have hlen2_1 : p2.1.length = M.den.length := hlen2.2
    let M_av : JResMonom N := ⟨M.sign, M.hsign, p1.2, p2.2, by rw [hlen1_2, hlen2_2, M.hbal]⟩
    have hexp_eq : expandOne cap k M = M_av :: (p1.1 ++ p2.1) := by
      unfold expandOne
      simp only [hcond]
      rfl
    rw [hexp_eq]
    obtain ⟨hk1, hind1, hav1, hdeg1, heval1⟩ :=
      expandNum_props k M.sign M.hsign M.den [] M.num (by simpa using M.hbal) hfr.1
    obtain ⟨hk2, hind2, hav2, hdeg2, heval2⟩ :=
      expandDen_props k M.sign M.hsign p1.2 [] M.den (by simp [hlen1_2, M.hbal]) hfr.2
    obtain ⟨hnum1_ind, hrem1_ind⟩ := hind1 i0 seen (fun _ h ↦ nomatch h) hM.1.1 hM.1.2
    obtain ⟨hden2_ind, hrem2_ind⟩ := hind2 i0 seen hnum1_ind (fun _ h ↦ nomatch h) hM.1.2
    have hlen_tot : (M_av :: (p1.1 ++ p2.1)).length ≤ 2 * cap + 2 := by
      simp only [List.length_cons, List.length_append, hlen1_1, hlen2_1, M.hbal]; omega
    have hhit_le_inc : ∀ M' : JResMonom N, (∀ j ∈ seen, M.avoids j → M'.avoids j) →
        ((insert k seen).filter fun j ↦ ¬ M'.avoids j).card ≤
          (seen.filter fun j ↦ ¬ M.avoids j).card + 1 := fun M' hpres ↦ by
      have hsub : (insert k seen).filter (fun j ↦ ¬ M'.avoids j) ⊆
          insert k (seen.filter fun j ↦ ¬ M.avoids j) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjs
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hjs, fun hm ↦ hj.2 (hpres j hjs hm)⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hhit_le_same : ∀ M' : JResMonom N, M'.avoids k →
        (∀ j ∈ seen, M.avoids j → M'.avoids j) →
        ((insert k seen).filter fun j ↦ ¬ M'.avoids j).card ≤
          (seen.filter fun j ↦ ¬ M.avoids j).card := fun M' havk hpres ↦ by
      have hsub : (insert k seen).filter (fun j ↦ ¬ M'.avoids j) ⊆
          seen.filter fun j ↦ ¬ M.avoids j := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjs
        · exact absurd havk hj.2
        · exact Finset.mem_filter.mpr ⟨hjs, fun hm ↦ hj.2 (hpres j hjs hm)⟩
      exact Finset.card_le_card hsub
    refine ⟨hlen_tot, fun M' hM' ↦ ?_, fun x z hz ↦ ?_⟩
    · rcases List.mem_cons.mp hM' with rfl | hrest
      · have hav_k : M_av.avoids k :=
          ⟨hk1 (fun _ h ↦ nomatch h), hk2 (fun _ h ↦ nomatch h)⟩
        have hpres : ∀ j ∈ seen, M.avoids j → M_av.avoids j := fun j _ hj ↦ by
          have h1 := hav1 j (fun _ h ↦ nomatch h) hj.1 hj.2
          have h2 := hav2 j h1.1 (fun _ h ↦ nomatch h) hj.2
          exact ⟨h1.1, h2.1⟩
        have hhit_av := hhit_le_same M_av hav_k hpres
        have hlen_av : M_av.num.length = M.num.length := hlen1_2
        refine ⟨⟨hnum1_ind, hden2_ind⟩, by omega, ?_⟩
        rcases hM.2.2 with hcap | ⟨h0, hh0, hsg, T, hT, hci, hden_eq⟩ | hpos
        · exact Or.inl (by omega)
        · refine Or.inr (Or.inl ⟨by omega, by omega, hsg, insert k T,
            Finset.insert_subset_insert k hT, ?_, ?_⟩)
          · intro hmem
            rcases Finset.mem_insert.mp hmem with hEq | hTmem
            · exact hk (hEq ▸ Finset.mem_insert_self i0 seen)
            · exact hci hTmem
          · have hsing : ∀ (l : List (DiagEntry N)) (hb : ([] : List (DiagEntry N)).length +
                l.length = p1.2.length + 1) (hf : ∀ d ∈ l, d.c ≠ k ∧ k ∉ d.T),
                l = [⟨i0, T, hci⟩] →
                (expandDen k M.sign M.hsign p1.2 [] l hb hf).2 =
                  [⟨i0, insert k T, fun h ↦ (Finset.mem_insert.mp h).elim
                    (fun hEq ↦ hk (hEq ▸ Finset.mem_insert_self i0 seen)) hci⟩] := by
              intro l hb hf hl
              subst hl
              rfl
            exact hsing M.den (by simp [hlen1_2, M.hbal]) hfr.2 hden_eq
        · exact Or.inr (Or.inr (by omega))
      · rcases List.mem_append.mp hrest with h1 | h2
        · have hdeg := hdeg1 M' h1
          simp only [List.length_nil, zero_add] at hdeg
          have hpres : ∀ j ∈ seen, M.avoids j → M'.avoids j := fun j _ hj ↦
            (hav1 j (fun _ h ↦ nomatch h) hj.1 hj.2).2 M' h1
          have hhit_inc := hhit_le_inc M' hpres
          refine ⟨hrem1_ind M' h1, by omega, ?_⟩
          have hnum_pos : 0 < M.num.length := by
            have h1_ne : p1.1.length ≠ 0 := (List.length_pos_of_mem h1).ne'
            omega
          rcases hM.2.2 with hcap | ⟨h0, _⟩ | hpos
          · omega
          · omega
          · exact Or.inr (Or.inr (by omega))
        · have hdeg := hdeg2 M' h2
          rw [hlen1_2] at hdeg
          have hpres : ∀ j ∈ seen, M.avoids j → M'.avoids j := fun j _ hj ↦ by
            have ha1 := (hav1 j (fun _ h ↦ nomatch h) hj.1 hj.2).1
            exact (hav2 j ha1 (fun _ h ↦ nomatch h) hj.2).2 M' h2
          have hhit_inc := hhit_le_inc M' hpres
          refine ⟨hrem2_ind M' h2, by omega, ?_⟩
          rcases hM.2.2 with hcap | ⟨h0, hh0, _⟩ | hpos
          · omega
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inr (Or.inr (by omega))
    · have h1 := heval1 x hz
      have h2 := heval2 x hz
      simp only [List.reverse_nil, List.nil_append] at h1 h2
      have hM_eq : (JResMonom.mk M.sign M.hsign M.num M.den (by simpa using M.hbal)).eval x z =
          M.eval x z := by cases M; rfl
      rw [← hM_eq, h1]
      change (JResMonom.mk M.sign M.hsign p1.2 M.den _).eval x z +
          (p1.1.map fun R ↦ R.eval x z).sum = _
      rw [h2]
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      ring
  · have hcond : ¬ (M.num.length < cap ∧ M.fresh k) := fun h ↦ hlt h.1
    have hexp_eq : expandOne cap k M = [M] := by
      unfold expandOne
      simp only [hcond, dite_false]
    rw [hexp_eq]
    refine ⟨by simp, fun M' hM' ↦ ?_, fun x z _ ↦ by simp⟩
    rcases List.mem_singleton.mp hM' with rfl
    refine ⟨⟨fun e he ↦ ?_, fun d hd ↦ ?_⟩, hM.2.1, Or.inl (by omega)⟩
    · obtain ⟨ha, hb, hT⟩ := hM.1.1 e he
      exact ⟨hsub_ins ha, hsub_ins hb, hT.trans hsub_seen⟩
    · obtain ⟨hc, hT⟩ := hM.1.2 d hd
      exact ⟨hsub_ins hc, hT.trans hsub_seen⟩

private lemma expandList_spec {N : ℕ} (cap : ℕ) (i0 : Fin N) :
    ∀ (ks : List (Fin N)) (seen : Finset (Fin N)) (ms : List (JResMonom N)),
      ks.Nodup → (∀ k ∈ ks, k ∉ insert i0 seen) →
      (∀ M ∈ ms, MonomialInv cap i0 seen M) →
      (expandList cap ks ms).length ≤ ms.length * (2 * cap + 2) ^ ks.length ∧
      (∀ M ∈ expandList cap ks ms, MonomialInv cap i0 (ks.toFinset ∪ seen) M) ∧
      (∀ (x : UpperTri N → ℝ) {z : ℂ}, z.im ≠ 0 →
        (ms.map fun M ↦ M.eval x z).sum =
          ((expandList cap ks ms).map fun M ↦ M.eval x z).sum) := by
  intro ks
  induction ks with
  | nil =>
    intro seen ms _ _ hms
    simpa [expandList] using hms
  | cons k rest ih =>
    intro seen ms hnd hdisj hms
    rw [List.nodup_cons] at hnd
    have hk : k ∉ insert i0 seen := hdisj k List.mem_cons_self
    let ms1 := ms.flatMap (expandOne cap k)
    have hms1_len : ms1.length ≤ ms.length * (2 * cap + 2) := by
      have hflat : ms1.length = (ms.map fun M ↦ (expandOne cap k M).length).sum :=
        List.length_flatMap
      rw [hflat]
      have aux : ∀ l : List (JResMonom N),
          (∀ M ∈ l, (expandOne cap k M).length ≤ 2 * cap + 2) →
          (l.map fun M ↦ (expandOne cap k M).length).sum ≤ l.length * (2 * cap + 2) := by
        intro l hl
        induction l with
        | nil => simp
        | cons M tl iht =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hl M List.mem_cons_self
          have h2 := iht fun M0 hM0 ↦ hl M0 (List.mem_cons_of_mem M hM0)
          linarith
      exact aux ms fun M hM ↦ (expandOne_spec cap hk (hms M hM)).1
    have hms1_inv : ∀ M' ∈ ms1, MonomialInv cap i0 (insert k seen) M' := by
      intro M' hM'
      obtain ⟨M, hM, hM'in⟩ := List.mem_flatMap.mp hM'
      exact (expandOne_spec cap hk (hms M hM)).2.1 M' hM'in
    have hms1_sum : ∀ (x : UpperTri N → ℝ) {z : ℂ}, z.im ≠ 0 →
        (ms.map fun M ↦ M.eval x z).sum = (ms1.map fun M' ↦ M'.eval x z).sum := by
      intro x z hz
      have hflat : ∀ l : List (JResMonom N),
          ((l.flatMap (expandOne cap k)).map fun M' ↦ M'.eval x z).sum =
            (l.map fun M ↦ ((expandOne cap k M).map fun M' ↦ M'.eval x z).sum).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons M tl iht =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, iht]
      rw [hflat ms]
      congr 1
      refine List.map_congr_left fun M hM ↦ ?_
      exact (expandOne_spec cap hk (hms M hM)).2.2 x hz
    have hdisj_rest : ∀ j ∈ rest, j ∉ insert i0 (insert k seen) := by
      intro j hj hmem
      rcases Finset.mem_insert.mp hmem with rfl | h1
      · exact hdisj j (List.mem_cons_of_mem k hj) (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact hnd.1 hj
        · exact hdisj j (List.mem_cons_of_mem k hj) (Finset.mem_insert_of_mem h2)
    obtain ⟨hlen_ih, hinv_ih, hsum_ih⟩ := ih (insert k seen) ms1 hnd.2 hdisj_rest hms1_inv
    have hset_eq : rest.toFinset ∪ insert k seen = (k :: rest).toFinset ∪ seen := by
      ext j; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    refine ⟨?_, ?_, ?_⟩
    · simp only [expandList, List.foldl_cons, List.length_cons, pow_succ']
      calc (expandList cap rest ms1).length
          ≤ ms1.length * (2 * cap + 2) ^ rest.length := hlen_ih
        _ ≤ (ms.length * (2 * cap + 2)) * (2 * cap + 2) ^ rest.length :=
            Nat.mul_le_mul_right _ hms1_len
        _ = ms.length * ((2 * cap + 2) * (2 * cap + 2) ^ rest.length) := by ring
    · simp only [expandList, List.foldl_cons, ← hset_eq]
      exact hinv_ih
    · intro x z hz
      simp only [expandList, List.foldl_cons]
      exact (hms1_sum x hz).trans (hsum_ih x hz)

/-- Expansion of `initMonomial i0` along any `Finset` `S` not containing `i0`. -/
def expandFromInit {N : ℕ} (cap : ℕ) (i0 : Fin N) (S : Finset (Fin N)) :
    List (JResMonom N) :=
  expandList cap S.toList [initMonomial i0]

/-- Length, invariant, and exact telescoping sum specification of `expandFromInit`. -/
theorem expandFromInit_spec {N : ℕ} (cap : ℕ) {i0 : Fin N} {S : Finset (Fin N)}
    (hi0 : i0 ∉ S) :
    (expandFromInit cap i0 S).length ≤ (2 * cap + 2) ^ S.card ∧
    (∀ M ∈ expandFromInit cap i0 S, MonomialInv cap i0 S M) ∧
    (∀ (x : UpperTri N → ℝ) {z : ℂ}, z.im ≠ 0 →
      (Matrix.jMinRes (symmMatrixOfUpper N x) ∅ z i0 i0)⁻¹ =
        ((expandFromInit cap i0 S).map fun M ↦ M.eval x z).sum) := by
  have hinit : MonomialInv cap i0 ∅ (initMonomial i0) := by
    refine ⟨⟨(fun _ h ↦ nomatch h), fun d hd ↦ ?_⟩, by simp [initMonomial], ?_⟩
    · rcases List.mem_singleton.mp hd with rfl
      exact ⟨Finset.mem_insert_self _ _, Finset.Subset.refl _⟩
    · exact Or.inr (Or.inl
        ⟨rfl, by simp, rfl, ∅, Finset.Subset.refl _, Finset.notMem_empty i0, rfl⟩)
  obtain ⟨hlen, hinv, hsum⟩ := expandList_spec cap i0 S.toList ∅ [initMonomial i0]
    (Finset.nodup_toList S)
    (fun k hk hmem ↦ by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
      exact hi0 (hmem ▸ Finset.mem_toList.mp hk))
    (fun M hM ↦ by rcases List.mem_singleton.mp hM with rfl; exact hinit)
  have hset : S.toList.toFinset ∪ ∅ = S := by ext j; simp
  have hlenS : S.toList.length = S.card := Finset.length_toList S
  rw [hset] at hinv
  rw [hlenS, List.length_singleton, one_mul] at hlen
  refine ⟨hlen, hinv, fun x z hz ↦ ?_⟩
  have h0 := hsum x hz
  simpa [initMonomial_eval, expandFromInit] using h0

/-- Definitional expansion of `JResMonom.eval`. -/
theorem JResMonom.eval_def {N : ℕ} (M : JResMonom N) (x : UpperTri N → ℝ) (z : ℂ) :
    M.eval x z = (M.sign : ℂ) *
      (M.num.map fun e ↦ Matrix.jMinRes (symmMatrixOfUpper N x) e.T z e.a e.b).prod /
      (M.den.map fun d ↦ Matrix.jMinRes (symmMatrixOfUpper N x) d.T z d.c d.c).prod := by rfl

/-- Definitional expansion of `JResMonom.avoids`. -/
theorem JResMonom.avoids_def {N : ℕ} (M : JResMonom N) (k : Fin N) :
    M.avoids k ↔ (∀ e ∈ M.num, k ∈ e.T) ∧ (∀ d ∈ M.den, k ∈ d.T) := by rfl

/-- Definitional expansion of `JResMonom.indicesIn`. -/
theorem JResMonom.indicesIn_def {N : ℕ} (M : JResMonom N) (i0 : Fin N) (S : Finset (Fin N)) :
    M.indicesIn i0 S ↔
      (∀ e ∈ M.num, e.a ∈ insert i0 S ∧ e.b ∈ insert i0 S ∧ e.T ⊆ S) ∧
      (∀ d ∈ M.den, d.c ∈ insert i0 S ∧ d.T ⊆ S) := by rfl

/-- Definitional expansion of `MonomialInv`. -/
theorem monomialInv_def {N : ℕ} (cap : ℕ) (i0 : Fin N) (seen : Finset (Fin N))
    (M : JResMonom N) :
    MonomialInv cap i0 seen M ↔
      M.indicesIn i0 seen ∧
      M.num.length ≤ cap + 1 ∧
      (cap ≤ M.num.length ∨
        (M.num.length = 0 ∧ (seen.filter fun j ↦ ¬ M.avoids j).card = 0 ∧
          M.sign = 1 ∧ ∃ T : Finset (Fin N), T ⊆ seen ∧ ∃ hc : i0 ∉ T,
            M.den = [⟨i0, T, hc⟩]) ∨
        (seen.filter fun j ↦ ¬ M.avoids j).card + 1 ≤ M.num.length) := by rfl

/-- Evaluation of a degree-`0` unit-sign monomial with singleton denominator `⟨i0, T, hc⟩`. -/
theorem JResMonom.eval_of_singleton_den {N : ℕ} {M : JResMonom N} {i0 : Fin N}
    {T : Finset (Fin N)} {hc : i0 ∉ T} (hsg : M.sign = 1) (hnum : M.num = [])
    (hden : M.den = [⟨i0, T, hc⟩]) (x : UpperTri N → ℝ) (z : ℂ) :
    M.eval x z = (Matrix.jMinRes (symmMatrixOfUpper N x) T z i0 i0)⁻¹ := by
  rw [JResMonom.eval_def, hsg, hnum, hden]
  simp

/-- Simp normal form for the unit degree-`0` monomial with singleton denominator `⟨i0, T, hc⟩`. -/
@[simp]
theorem JResMonom.eval_mk_one_nil_singleton {N : ℕ} (i0 : Fin N) (T : Finset (Fin N))
    (hc : i0 ∉ T) (x : UpperTri N → ℝ) (z : ℂ) :
    (JResMonom.mk 1 (Or.inl rfl) [] [⟨i0, T, hc⟩] rfl).eval x z =
      (Matrix.jMinRes (symmMatrixOfUpper N x) T z i0 i0)⁻¹ :=
  JResMonom.eval_of_singleton_den rfl rfl rfl x z

end ResolventMonomials

end ProbabilityTheory

end
