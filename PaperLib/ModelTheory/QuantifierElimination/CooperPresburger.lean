module

public import PaperLib.ModelTheory.Arithmetic.PresburgerTheory
public import PaperLib.ModelTheory.LinearOrder.AtomicDNF
public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import Mathlib.ModelTheory.Definability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.PNat.Basic

/-!
# Effective Quantifier Elimination and Decidability of Presburger Arithmetic and `⟨ℕ; <⟩`

Cooper's effective quantifier-elimination algorithm over `ℤ` and `ℕ`, computable decision procedures
for Presburger arithmetic (`FirstOrder.Language.presburger`), ordered Presburger arithmetic
(`FirstOrder.Language.orderedPresburger`), and finite integer/natural linear inequality systems,
plus effective quantifier elimination, definability characterization, and decidability for
`⟨ℕ; 0, s, <⟩`, `⟨ℕ; <⟩`, and `⟨ℕ; ≤⟩`.
-/

public section

namespace PaperLib.FirstOrder.Presburger

open _root_.FirstOrder _root_.FirstOrder.Language BoundedFormula

/-! ### 1. Affine Linear Terms and Cooper Formulas -/

/-- An affine integer linear form `const + ∑ i, coeff i * x_i` in `n` variables. -/
@[ext] structure LinTerm (n : ℕ) : Type where
  /-- Constant integer term. -/
  const : ℤ
  /-- Coefficient of each variable `x_i`. -/
  coeff : Fin n → ℤ

namespace LinTerm
variable {n : ℕ}

/-- Evaluates an affine linear form `t : LinTerm n` at `v : Fin n → ℤ`. -/
def eval (t : LinTerm n) (v : Fin n → ℤ) : ℤ := t.const + ∑ i : Fin n, t.coeff i * v i
/-- Definitional equation unfolding `LinTerm.eval`. -/
theorem eval_def (t : LinTerm n) (v : Fin n → ℤ) :
    t.eval v = t.const + ∑ i : Fin n, t.coeff i * v i := by rfl
/-- The identically zero linear term in `n` variables. -/
def zero : LinTerm n := ⟨0, fun _ ↦ 0⟩
/-- Constant linear term with value `c : ℤ`. -/
def constTerm (c : ℤ) : LinTerm n := ⟨c, fun _ ↦ 0⟩
/-- Coordinate linear term representing the `i`-th variable `x_i`. -/
def var (i : Fin n) : LinTerm n := ⟨0, fun j ↦ if j = i then 1 else 0⟩
/-- Pointwise sum of two linear terms. -/
def add (s t : LinTerm n) : LinTerm n := ⟨s.const + t.const, fun i ↦ s.coeff i + t.coeff i⟩
/-- Pointwise negation of a linear term. -/
def neg (t : LinTerm n) : LinTerm n := ⟨-t.const, fun i ↦ -t.coeff i⟩
/-- Pointwise difference of two linear terms. -/
def sub (s t : LinTerm n) : LinTerm n := s.add t.neg
/-- Scalar multiple `k * t` of a linear term by `k : ℤ`. -/
def smul (k : ℤ) (t : LinTerm n) : LinTerm n := ⟨k * t.const, fun i ↦ k * t.coeff i⟩
/-- Shifts the constant term of `t` by `c : ℤ`. -/
def addConst (c : ℤ) (t : LinTerm n) : LinTerm n := ⟨t.const + c, t.coeff⟩
/-- Coefficient of the last variable `x_n` in a linear term of `n + 1` variables. -/
def lastCoeff (t : LinTerm (n + 1)) : ℤ := t.coeff (Fin.last n)
/-- Definitional equation unfolding `LinTerm.lastCoeff`. -/
theorem lastCoeff_def (t : LinTerm (n + 1)) : t.lastCoeff = t.coeff (Fin.last n) := by rfl
/-- Restriction of a linear term of `n + 1` variables to the first `n` variables. -/
def init (t : LinTerm (n + 1)) : LinTerm n := ⟨t.const, fun i ↦ t.coeff i.castSucc⟩
/-- Substitutes the `n`-variable linear term `s` for the last variable `x_n` of `t`. -/
def substLast (t : LinTerm (n + 1)) (s : LinTerm n) : LinTerm n := t.init.add (s.smul t.lastCoeff)

@[simp] theorem eval_zero (v : Fin n → ℤ) : (zero : LinTerm n).eval v = 0 := by simp [eval, zero]
@[simp] theorem eval_constTerm (c : ℤ) (v : Fin n → ℤ) : (constTerm c : LinTerm n).eval v = c := by
  simp [eval, constTerm]
@[simp] theorem eval_var (i : Fin n) (v : Fin n → ℤ) : (var i).eval v = v i := by simp [eval, var]
@[simp] theorem eval_add (s t : LinTerm n) (v : Fin n → ℤ) :
    (s.add t).eval v = s.eval v + t.eval v := by
  simp only [eval, add, add_mul, Finset.sum_add_distrib]; ring
@[simp] theorem eval_neg (t : LinTerm n) (v : Fin n → ℤ) : (t.neg).eval v = -t.eval v := by
  simp only [eval, neg, neg_mul, Finset.sum_neg_distrib]; ring
@[simp] theorem eval_sub (s t : LinTerm n) (v : Fin n → ℤ) :
    (s.sub t).eval v = s.eval v - t.eval v := by simp [sub, sub_eq_add_neg]
@[simp] theorem eval_smul (k : ℤ) (t : LinTerm n) (v : Fin n → ℤ) :
    (t.smul k).eval v = k * t.eval v := by simp only [eval, smul, mul_assoc, ← Finset.mul_sum]; ring
@[simp] theorem eval_addConst (c : ℤ) (t : LinTerm n) (v : Fin n → ℤ) :
    (t.addConst c).eval v = t.eval v + c := by simp only [eval, addConst]; ring
@[simp] theorem eval_snoc (t : LinTerm (n + 1)) (v : Fin n → ℤ) (z : ℤ) :
    t.eval (Fin.snoc v z) = t.init.eval v + t.lastCoeff * z := by
  simp only [eval, init, lastCoeff, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring
@[simp] theorem eval_substLast (t : LinTerm (n + 1)) (s : LinTerm n) (v : Fin n → ℤ) :
    (t.substLast s).eval v = t.eval (Fin.snoc v (s.eval v)) := by simp [substLast]
@[simp] theorem eval_zero_vars (t : LinTerm 0) : t.eval Fin.elim0 = t.const := by simp [eval]

end LinTerm

/-- Quantifier-free Presburger formula over `ℤ` in `n` variables, built from strict linear
inequalities `t < 0`, divisibility atoms `m ∣ t`, and Boolean connectives. -/
inductive CooperFormula (n : ℕ) : Type
  /-- Logical truth `⊤`. -/
  | tt : CooperFormula n
  /-- Logical falsity `⊥`. -/
  | ff : CooperFormula n
  /-- Strict inequality atom `t(v) < 0`. -/
  | lt (t : LinTerm n) : CooperFormula n
  /-- Divisibility atom `(m : ℤ) ∣ t(v)`. -/
  | dvd (m : ℕ) (t : LinTerm n) : CooperFormula n
  /-- Conjunction. -/
  | and (φ ψ : CooperFormula n) : CooperFormula n
  /-- Disjunction. -/
  | or (φ ψ : CooperFormula n) : CooperFormula n
  /-- Negation. -/
  | not (φ : CooperFormula n) : CooperFormula n

namespace CooperFormula
variable {n : ℕ}
/-- Satisfaction of a `CooperFormula n` at `v : Fin n → ℤ`. -/
def eval : CooperFormula n → (Fin n → ℤ) → Prop
  | .tt, _ => True | .ff, _ => False
  | .lt t, v => t.eval v < 0 | .dvd m t, v => (m : ℤ) ∣ t.eval v
  | .and φ ψ, v => φ.eval v ∧ ψ.eval v | .or φ ψ, v => φ.eval v ∨ ψ.eval v
  | .not φ, v => ¬ φ.eval v
@[simp] theorem eval_tt (v : Fin n → ℤ) : (tt : CooperFormula n).eval v ↔ True := by rfl
@[simp] theorem eval_ff (v : Fin n → ℤ) : (ff : CooperFormula n).eval v ↔ False := by rfl
@[simp] theorem eval_lt (t : LinTerm n) (v : Fin n → ℤ) : (lt t).eval v ↔ t.eval v < 0 := by rfl
@[simp] theorem eval_dvd (m : ℕ) (t : LinTerm n) (v : Fin n → ℤ) :
    (dvd m t).eval v ↔ (m : ℤ) ∣ t.eval v := by rfl
@[simp] theorem eval_and (φ ψ : CooperFormula n) (v : Fin n → ℤ) :
    (and φ ψ).eval v ↔ φ.eval v ∧ ψ.eval v := by rfl
@[simp] theorem eval_or (φ ψ : CooperFormula n) (v : Fin n → ℤ) :
    (or φ ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by rfl
@[simp] theorem eval_not (φ : CooperFormula n) (v : Fin n → ℤ) :
    (not φ).eval v ↔ ¬ φ.eval v := by rfl
/-- Computable Boolean evaluator for closed `CooperFormula 0` formulas. -/
def evalClosed : CooperFormula 0 → Bool
  | .tt => true | .ff => false
  | .lt t => decide (t.const < 0) | .dvd m t => decide ((m : ℤ) ∣ t.const)
  | .and φ ψ => φ.evalClosed && ψ.evalClosed | .or φ ψ => φ.evalClosed || ψ.evalClosed
  | .not φ => !φ.evalClosed
/-- Soundness and completeness of `evalClosed` on closed Cooper formulas. -/
@[simp] theorem evalClosed_eq_true_iff : ∀ (φ : CooperFormula 0),
    φ.evalClosed = true ↔ φ.eval Fin.elim0
  | .tt | .ff | .lt _ | .dvd _ _ => by simp [evalClosed]
  | .and φ ψ => by simp [evalClosed, evalClosed_eq_true_iff φ, evalClosed_eq_true_iff ψ]
  | .or φ ψ => by simp [evalClosed, evalClosed_eq_true_iff φ, evalClosed_eq_true_iff ψ]
  | .not φ => by simp [evalClosed, Bool.eq_false_iff, evalClosed_eq_true_iff φ]
end CooperFormula

/-! ### 2. Cooper's Effective Quantifier Elimination over `ℤ` and `ℕ` -/

private inductive PosForm (n : ℕ) : Type
  | tt | ff | lt (t : LinTerm n) | dvd (m : ℕ+) (t : LinTerm n)
  | and (φ ψ : PosForm n) | or (φ ψ : PosForm n)
private def PosForm.eval {n : ℕ} : PosForm n → (Fin n → ℤ) → Prop
  | .tt, _ => True | .ff, _ => False | .lt t, v => t.eval v < 0
  | .dvd m t, v => (m.1 : ℤ) ∣ t.eval v
  | .and φ ψ, v => φ.eval v ∧ ψ.eval v | .or φ ψ, v => φ.eval v ∨ ψ.eval v
private def PosForm.toCooper {n : ℕ} : PosForm n → CooperFormula n
  | .tt => .tt | .ff => .ff | .lt t => .lt t | .dvd m t => .dvd m.1 t
  | .and φ ψ => .and φ.toCooper ψ.toCooper | .or φ ψ => .or φ.toCooper ψ.toCooper
private lemma PosForm.eval_toCooper {n : ℕ} : ∀ (φ : PosForm n) (v : Fin n → ℤ),
    φ.toCooper.eval v ↔ φ.eval v
  | .tt, _ | .ff, _ | .lt _, _ | .dvd _ _, _ => Iff.rfl
  | .and φ ψ, v => and_congr (φ.eval_toCooper v) (ψ.eval_toCooper v)
  | .or φ ψ, v => or_congr (φ.eval_toCooper v) (ψ.eval_toCooper v)
private def PosForm.disjList {n : ℕ} (ls : List (PosForm n)) : PosForm n :=
  ls.foldr PosForm.or .ff
private lemma PosForm.eval_disjList {n : ℕ} : ∀ (ls : List (PosForm n)) (v : Fin n → ℤ),
    (PosForm.disjList ls).eval v ↔ ∃ φ ∈ ls, φ.eval v
  | [], _ => by simp [disjList, PosForm.eval]
  | _ :: ls, v => by
    simp only [disjList, List.foldr_cons, PosForm.eval, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right (eval_disjList ls v)

private lemma int_not_dvd_iff_exists_add {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ¬ ((m : ℤ) ∣ x) ↔ ∃ r ∈ List.range (m - 1), (m : ℤ) ∣ (x + ((r + 1 : ℕ) : ℤ)) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  constructor
  · intro hndvd
    have hmod_ne : x % (m : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    have hmod_nn : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (ne_of_gt hmZ)
    have hmod_lt : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x hmZ
    let r : ℕ := ((m : ℤ) - x % (m : ℤ) - 1).toNat
    refine ⟨r, List.mem_range.mpr (by omega), ⟨x / (m : ℤ) + 1, ?_⟩⟩
    have := Int.mul_ediv_add_emod x (m : ℤ)
    have : ((r + 1 : ℕ) : ℤ) = (m : ℤ) - x % (m : ℤ) := by omega
    linarith
  · rintro ⟨r, hr, hdvd⟩ hdvd_x
    rw [List.mem_range] at hr
    have := Nat.le_of_dvd (Nat.succ_pos r) (Int.ofNat_dvd.mp ((Int.dvd_add_right hdvd_x).mp hdvd))
    omega

private def toPosFormAux {n : ℕ} : Bool → CooperFormula n → PosForm n
  | false, .tt => .tt | true, .tt => .ff | false, .ff => .ff | true, .ff => .tt
  | false, .lt t => .lt t | true, .lt t => .lt (t.neg.addConst (-1))
  | false, .dvd m t =>
    if h : 0 < m then .dvd ⟨m, h⟩ t
    else .and (.lt (t.addConst (-1))) (.lt (t.neg.addConst (-1)))
  | true, .dvd m t =>
    if h : 0 < m then
      PosForm.disjList ((List.range (m - 1)).map fun r ↦
        PosForm.dvd ⟨m, h⟩ (t.addConst ((r + 1 : ℕ) : ℤ)))
    else .or (.lt t) (.lt t.neg)
  | false, .and φ ψ => .and (toPosFormAux false φ) (toPosFormAux false ψ)
  | true, .and φ ψ => .or (toPosFormAux true φ) (toPosFormAux true ψ)
  | false, .or φ ψ => .or (toPosFormAux false φ) (toPosFormAux false ψ)
  | true, .or φ ψ => .and (toPosFormAux true φ) (toPosFormAux true ψ)
  | b, .not φ => toPosFormAux (!b) φ
private lemma eval_toPosFormAux {n : ℕ} (b : Bool) (φ : CooperFormula n) (v : Fin n → ℤ) :
    (toPosFormAux b φ).eval v ↔ (if b then ¬ φ.eval v else φ.eval v) := by
  induction φ generalizing b with
  | tt | ff => cases b <;> simp [toPosFormAux, PosForm.eval]
  | lt _ => cases b <;> simp [toPosFormAux, PosForm.eval]; omega
  | dvd m _ =>
    cases b with
    | false =>
      by_cases hm : 0 < m
      · simp [toPosFormAux, hm, PosForm.eval]
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
        subst hm0; simp [toPosFormAux, PosForm.eval]; omega
    | true =>
      by_cases hm : 0 < m
      · simp only [toPosFormAux, hm, ↓reduceDIte, PosForm.eval_disjList, List.mem_map, ↓reduceIte,
          CooperFormula.eval_dvd]
        rw [int_not_dvd_iff_exists_add hm]
        exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, h⟩ ↦ ⟨r, hr, by simpa [PosForm.eval] using h⟩,
          fun ⟨r, hr, h⟩ ↦ ⟨_, ⟨r, hr, rfl⟩, by simpa [PosForm.eval] using h⟩⟩
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
        subst hm0; simp [toPosFormAux, PosForm.eval]
  | and _ _ ih₁ ih₂ =>
    cases b <;> simp only [toPosFormAux, PosForm.eval, ih₁, ih₂, Bool.false_eq_true, ↓reduceIte,
      CooperFormula.eval_and, not_and_or]
  | or _ _ ih₁ ih₂ =>
    cases b <;> simp only [toPosFormAux, PosForm.eval, ih₁, ih₂, Bool.false_eq_true, ↓reduceIte,
      CooperFormula.eval_or, not_or]
  | not _ ih => cases b <;> simp [toPosFormAux, ih]

private def pnatLcm (a b : ℕ+) : ℕ+ := ⟨Nat.lcm a.1 b.1, Nat.lcm_pos a.2 b.2⟩
private def PosForm.lastCoeffLcm {n : ℕ} : PosForm (n + 1) → ℕ+
  | .tt | .ff => 1
  | .lt t | .dvd _ t =>
    if h : t.lastCoeff ≠ 0 then ⟨t.lastCoeff.natAbs, Int.natAbs_pos.mpr h⟩ else 1
  | .and φ ψ | .or φ ψ => pnatLcm φ.lastCoeffLcm ψ.lastCoeffLcm
private def LinTerm.scaleLastAtom {n : ℕ} (D : ℕ+) (t : LinTerm (n + 1)) : LinTerm (n + 1) :=
  if t.lastCoeff = 0 then t
  else
    ⟨((D.1 : ℤ) / (t.lastCoeff.natAbs : ℤ)) * t.const,
      Fin.snoc (fun i ↦ ((D.1 : ℤ) / (t.lastCoeff.natAbs : ℤ)) * t.coeff i.castSucc)
        (if 0 < t.lastCoeff then 1 else -1)⟩
private lemma LinTerm.lastCoeff_scaleLastAtom_unit {n : ℕ} (D : ℕ+) (t : LinTerm (n + 1)) :
    (t.scaleLastAtom D).lastCoeff = 0 ∨
      (t.scaleLastAtom D).lastCoeff = 1 ∨ (t.scaleLastAtom D).lastCoeff = -1 := by
  by_cases h0 : t.lastCoeff = 0
  · simp [scaleLastAtom, h0]
  · simp only [scaleLastAtom, h0, ↓reduceIte]; split_ifs <;> simp [lastCoeff]
private lemma LinTerm.eval_scaleLastAtom_eq {n : ℕ} (D : ℕ+) (t : LinTerm (n + 1))
    (hdvd : t.lastCoeff ≠ 0 → t.lastCoeff.natAbs ∣ D.1) (v : Fin n → ℤ) (z : ℤ) :
    (t.scaleLastAtom D).eval (Fin.snoc v ((D.1 : ℤ) * z)) =
      (if t.lastCoeff = 0 then 1 else (D.1 : ℤ) / (t.lastCoeff.natAbs : ℤ)) *
        t.eval (Fin.snoc v z) := by
  by_cases ha : t.lastCoeff = 0
  · simp [scaleLastAtom, ha]
  · set k : ℤ := (D.1 : ℤ) / (t.lastCoeff.natAbs : ℤ)
    have hmul : k * (t.lastCoeff.natAbs : ℤ) = (D.1 : ℤ) :=
      Int.ediv_mul_cancel (Int.ofNat_dvd.mpr (hdvd ha))
    have hev : (t.scaleLastAtom D).eval (Fin.snoc v ((D.1 : ℤ) * z)) =
        k * t.init.eval v + (if 0 < t.lastCoeff then 1 else -1) * ((D.1 : ℤ) * z) := by
      simp only [scaleLastAtom, ha, ↓reduceIte, eval_snoc]
      simp only [init, lastCoeff, Fin.snoc_castSucc, Fin.snoc_last, eval]
      have hsum : (∑ i : Fin n,
          (D.1 : ℤ) / (t.coeff (Fin.last n)).natAbs * t.coeff i.castSucc * v i) =
          k * ∑ i : Fin n, t.coeff i.castSucc * v i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [k, lastCoeff]; ring
      rw [hsum]; dsimp [k, lastCoeff]; ring
    simp only [hev, ha, ↓reduceIte, eval_snoc]
    split_ifs with hpos
    · rw [← hmul, Int.natAbs_of_nonneg (le_of_lt hpos)]; ring
    · rw [← hmul, Int.ofNat_natAbs_of_nonpos (le_of_lt (lt_of_le_of_ne (not_lt.mp hpos) ha))]; ring

private def PosForm.scaleLast {n : ℕ} (D : ℕ+) : PosForm (n + 1) → PosForm (n + 1)
  | .tt => .tt | .ff => .ff | .lt t => .lt (t.scaleLastAtom D)
  | .dvd m t =>
    if t.lastCoeff = 0 then .dvd m t
    else
      let kNat : ℕ := D.1 / t.lastCoeff.natAbs
      .dvd (if hk : 0 < kNat then ⟨kNat * m.1, Nat.mul_pos hk m.2⟩ else m) (t.scaleLastAtom D)
  | .and φ ψ => .and (φ.scaleLast D) (ψ.scaleLast D)
  | .or φ ψ => .or (φ.scaleLast D) (ψ.scaleLast D)
private def PosForm.IsUnitLast {n : ℕ} : PosForm (n + 1) → Prop
  | .tt | .ff => True
  | .lt t | .dvd _ t => t.lastCoeff = 0 ∨ t.lastCoeff = 1 ∨ t.lastCoeff = -1
  | .and φ ψ | .or φ ψ => φ.IsUnitLast ∧ ψ.IsUnitLast
private lemma PosForm.isUnitLast_scaleLast {n : ℕ} (D : ℕ+) (φ : PosForm (n + 1)) :
    (φ.scaleLast D).IsUnitLast := by
  induction φ with
  | tt | ff => trivial
  | lt t => exact t.lastCoeff_scaleLastAtom_unit D
  | dvd _ t =>
    by_cases h : t.lastCoeff = 0
    · simp [scaleLast, h, IsUnitLast]
    · simp only [scaleLast, h, ↓reduceIte, IsUnitLast]; exact t.lastCoeff_scaleLastAtom_unit D
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
private lemma PosForm.eval_scaleLast {n : ℕ} (D : ℕ+) (φ : PosForm (n + 1))
    (hD : φ.lastCoeffLcm.1 ∣ D.1) (v : Fin n → ℤ) (z : ℤ) :
    (φ.scaleLast D).eval (Fin.snoc v ((D.1 : ℤ) * z)) ↔ φ.eval (Fin.snoc v z) := by
  induction φ with
  | tt | ff => rfl
  | lt t =>
    have hdvd : t.lastCoeff ≠ 0 → t.lastCoeff.natAbs ∣ D.1 := fun ha ↦ by
      simpa [lastCoeffLcm, ha] using hD
    simp only [scaleLast, PosForm.eval, LinTerm.eval_scaleLastAtom_eq D t hdvd]
    split_ifs with ha
    · simp
    · have hkpos : (0 : ℤ) < (D.1 : ℤ) / (t.lastCoeff.natAbs : ℤ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd D.2 (hdvd ha)) (Int.natAbs_pos.mpr ha)
      exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  | dvd m t =>
    by_cases ha : t.lastCoeff = 0
    · simp [scaleLast, ha, PosForm.eval]
    · have hdvd : t.lastCoeff.natAbs ∣ D.1 := by simpa [lastCoeffLcm, ha] using hD
      have hkPos : 0 < D.1 / t.lastCoeff.natAbs :=
        Nat.div_pos (Nat.le_of_dvd D.2 hdvd) (Int.natAbs_pos.mpr ha)
      have hkCast : ((D.1 / t.lastCoeff.natAbs : ℕ) : ℤ) = (D.1 : ℤ) / (t.lastCoeff.natAbs : ℤ) :=
        (Int.natCast_ediv D.1 t.lastCoeff.natAbs).symm
      have hkNe : ((D.1 : ℤ) / (t.lastCoeff.natAbs : ℤ)) ≠ 0 := by
        rw [← hkCast]; exact_mod_cast Nat.ne_of_gt hkPos
      simp only [scaleLast, ha, ↓reduceIte, hkPos, ↓reduceDIte, PosForm.eval,
        LinTerm.eval_scaleLastAtom_eq D t (fun _ ↦ hdvd), Nat.cast_mul, hkCast]
      exact Int.mul_dvd_mul_iff_left hkNe
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ ((Nat.dvd_lcm_left _ _).trans hD)) (ih₂ ((Nat.dvd_lcm_right _ _).trans hD))
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ ((Nat.dvd_lcm_left _ _).trans hD)) (ih₂ ((Nat.dvd_lcm_right _ _).trans hD))

private def PosForm.dvdLcm {n : ℕ} : PosForm n → ℕ+
  | .tt | .ff | .lt _ => 1 | .dvd m _ => m
  | .and φ ψ | .or φ ψ => pnatLcm φ.dvdLcm ψ.dvdLcm
private def PosForm.substLast {n : ℕ} (s : LinTerm n) : PosForm (n + 1) → PosForm n
  | .tt => .tt | .ff => .ff | .lt t => .lt (t.substLast s) | .dvd m t => .dvd m (t.substLast s)
  | .and φ ψ => .and (φ.substLast s) (ψ.substLast s)
  | .or φ ψ => .or (φ.substLast s) (ψ.substLast s)
private lemma PosForm.eval_substLast {n : ℕ} (s : LinTerm n) :
    ∀ (φ : PosForm (n + 1)) (v : Fin n → ℤ), (φ.substLast s).eval v ↔ φ.eval (Fin.snoc v (s.eval v))
  | .tt, _ | .ff, _ => Iff.rfl
  | .lt _, _ | .dvd _ _, _ => by simp [substLast, PosForm.eval]
  | .and φ ψ, v => and_congr (φ.eval_substLast s v) (ψ.eval_substLast s v)
  | .or φ ψ, v => or_congr (φ.eval_substLast s v) (ψ.eval_substLast s v)
private def PosForm.minusInf {n : ℕ} : PosForm (n + 1) → PosForm (n + 1)
  | .tt => .tt | .ff => .ff | .dvd m t => .dvd m t
  | .lt t => if t.lastCoeff = 1 then .tt else if t.lastCoeff = -1 then .ff else .lt t
  | .and φ ψ => .and φ.minusInf ψ.minusInf | .or φ ψ => .or φ.minusInf ψ.minusInf
private def PosForm.lowerBounds {n : ℕ} : PosForm (n + 1) → List (LinTerm n)
  | .lt t => if t.lastCoeff = -1 then [t.init] else []
  | .and φ ψ | .or φ ψ => φ.lowerBounds ++ ψ.lowerBounds
  | _ => []
private lemma dvd_shift_iff {m M : ℕ} (hmM : m ∣ M) (a c y j : ℤ)
    (hcong : (M : ℤ) ∣ (y - j)) : (m : ℤ) ∣ (c + a * y) ↔ (m : ℤ) ∣ (c + a * j) := by
  have h1 : (m : ℤ) ∣ a * (y - j) := dvd_mul_of_dvd_right ((Int.ofNat_dvd.mpr hmM).trans hcong) a
  rw [show c + a * y = (c + a * j) + a * (y - j) by ring, Int.dvd_add_left h1]
private lemma int_sub_toNat_mul_le (a b : ℤ) (M : ℕ+) :
    a - ((a - b).toNat : ℤ) * (M.1 : ℤ) ≤ b := by
  have hM1 : (1 : ℤ) ≤ M.1 := by exact_mod_cast M.2
  have hkm := le_mul_of_one_le_right (Int.natCast_nonneg (a - b).toNat) hM1; omega

private lemma PosForm.eval_of_eval_minusInf {n : ℕ} (φ : PosForm (n + 1)) (hU : φ.IsUnitLast)
    (M : ℕ+) (hM : φ.dvdLcm.1 ∣ M.1) (v : Fin n → ℤ) (j : ℤ) :
    ∃ Y : ℤ, ∀ y ≤ Y, (M.1 : ℤ) ∣ (y - j) →
      φ.minusInf.eval (Fin.snoc v j) → φ.eval (Fin.snoc v y) := by
  induction φ with
  | tt => exact ⟨0, fun _ _ _ _ ↦ trivial⟩
  | ff => exact ⟨0, fun _ _ _ h ↦ h⟩
  | lt t =>
    rcases hU with h0 | h1 | hm1
    · exact ⟨0, fun _ _ _ h ↦ by simpa [minusInf, h0, PosForm.eval] using h⟩
    · exact ⟨-t.init.eval v - 1, fun _ _ _ _ ↦ by
        simp only [PosForm.eval, LinTerm.eval_snoc, h1, one_mul]; omega⟩
    · exact ⟨0, fun _ _ _ h ↦ by simp [minusInf, hm1, PosForm.eval] at h⟩
  | dvd _ t =>
    exact ⟨0, fun y _ hc h ↦ by
      simp only [minusInf, PosForm.eval, LinTerm.eval_snoc] at h ⊢
      exact (dvd_shift_iff hM t.lastCoeff (t.init.eval v) y j hc).mpr h⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨Y₁, hY₁⟩ := ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM)
    obtain ⟨Y₂, hY₂⟩ := ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM)
    exact ⟨min Y₁ Y₂, fun y hy hc ⟨h1, h2⟩ ↦
      ⟨hY₁ y (hy.trans (min_le_left _ _)) hc h1, hY₂ y (hy.trans (min_le_right _ _)) hc h2⟩⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨Y₁, hY₁⟩ := ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM)
    obtain ⟨Y₂, hY₂⟩ := ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM)
    exact ⟨min Y₁ Y₂, fun y hy hc h ↦
      h.elim (fun h1 ↦ Or.inl (hY₁ y (hy.trans (min_le_left _ _)) hc h1))
        (fun h2 ↦ Or.inr (hY₂ y (hy.trans (min_le_right _ _)) hc h2))⟩
private lemma PosForm.eval_minusInf_of_unbounded_below {n : ℕ} (φ : PosForm (n + 1))
    (hU : φ.IsUnitLast) (M : ℕ+) (hM : φ.dvdLcm.1 ∣ M.1) (v : Fin n → ℤ) (j : ℤ)
    (hunb : ∀ B : ℤ, ∃ y ≤ B, (M.1 : ℤ) ∣ (y - j) ∧ φ.eval (Fin.snoc v y)) :
    φ.minusInf.eval (Fin.snoc v j) := by
  induction φ with
  | tt => trivial
  | ff => exact (hunb 0).choose_spec.2.2
  | lt t =>
    rcases hU with h0 | h1 | hm1
    · obtain ⟨_, _, _, hy⟩ := hunb 0; simpa [minusInf, h0, PosForm.eval] using hy
    · simp [minusInf, h1, PosForm.eval]
    · obtain ⟨_, _, _, hy⟩ := hunb (t.init.eval v)
      simp only [PosForm.eval, LinTerm.eval_snoc, hm1, neg_mul, one_mul] at hy; omega
  | dvd _ t =>
    obtain ⟨y, _, hc, hy⟩ := hunb 0; simp only [minusInf, PosForm.eval, LinTerm.eval_snoc] at hy ⊢
    exact (dvd_shift_iff hM t.lastCoeff (t.init.eval v) y j hc).mp hy
  | and _ _ ih₁ ih₂ =>
    exact ⟨ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) fun B ↦
        let ⟨y, hB, hc, h1, _⟩ := hunb B; ⟨y, hB, hc, h1⟩,
      ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) fun B ↦
        let ⟨y, hB, hc, _, h2⟩ := hunb B; ⟨y, hB, hc, h2⟩⟩
  | or _ _ ih₁ ih₂ =>
    by_contra hnot; simp only [minusInf, PosForm.eval, not_or] at hnot
    have h1 : ¬ ∀ B : ℤ, ∃ y ≤ B, (M.1 : ℤ) ∣ (y - j) ∧ _ :=
      fun h ↦ hnot.1 (ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) h)
    have h2 : ¬ ∀ B : ℤ, ∃ y ≤ B, (M.1 : ℤ) ∣ (y - j) ∧ _ :=
      fun h ↦ hnot.2 (ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) h)
    push Not at h1 h2; obtain ⟨B₁, hB₁⟩ := h1; obtain ⟨B₂, hB₂⟩ := h2
    obtain ⟨y, hy, hc, hor⟩ := hunb (min B₁ B₂)
    exact hor.elim (hB₁ y (hy.trans (min_le_left _ _)) hc) (hB₂ y (hy.trans (min_le_right _ _)) hc)
private lemma PosForm.exists_lowerBound_between {n : ℕ} (φ : PosForm (n + 1))
    (hU : φ.IsUnitLast) (M : ℕ+) (hM : φ.dvdLcm.1 ∣ M.1) (v : Fin n → ℤ) (y : ℤ)
    (hy : φ.eval (Fin.snoc v y)) (hym : ¬ φ.eval (Fin.snoc v (y - M.1))) :
    ∃ b ∈ φ.lowerBounds, y - (M.1 : ℤ) ≤ b.eval v ∧ b.eval v < y := by
  induction φ with
  | tt => exact (hym trivial).elim
  | ff => exact hy.elim
  | lt t =>
    rcases hU with h0 | h1 | hm1
    · simp only [PosForm.eval, LinTerm.eval_snoc, h0, zero_mul, add_zero] at hy hym
      exact (hym hy).elim
    · simp only [PosForm.eval, LinTerm.eval_snoc, h1, one_mul] at hy hym
      have : (0 : ℤ) < M.1 := Nat.cast_pos.mpr M.2; omega
    · simp only [PosForm.eval, LinTerm.eval_snoc, hm1, neg_mul, one_mul] at hy hym
      exact ⟨t.init, by simp [lowerBounds, hm1], by omega, by omega⟩
  | dvd _ t =>
    simp only [PosForm.eval, LinTerm.eval_snoc] at hy hym
    exact (hym ((dvd_shift_iff hM t.lastCoeff (t.init.eval v) y (y - M.1) ⟨1, by ring⟩).mp hy)).elim
  | and _ _ ih₁ ih₂ =>
    simp only [PosForm.eval, not_and_or] at hy hym
    rcases hym with h1 | h2
    · obtain ⟨b, hb, h⟩ := ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) hy.1 h1
      exact ⟨b, List.mem_append_left _ hb, h⟩
    · obtain ⟨b, hb, h⟩ := ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) hy.2 h2
      exact ⟨b, List.mem_append_right _ hb, h⟩
  | or _ _ ih₁ ih₂ =>
    simp only [PosForm.eval, not_or] at hy hym
    rcases hy with h1 | h2
    · obtain ⟨b, hb, h⟩ := ih₁ hU.1 ((Nat.dvd_lcm_left _ _).trans hM) h1 hym.1
      exact ⟨b, List.mem_append_left _ hb, h⟩
    · obtain ⟨b, hb, h⟩ := ih₂ hU.2 ((Nat.dvd_lcm_right _ _).trans hM) h2 hym.2
      exact ⟨b, List.mem_append_right _ hb, h⟩
private def PosForm.elimUnit {n : ℕ} (ψ : PosForm (n + 1)) : PosForm n :=
  let M := ψ.dvdLcm
  .or (PosForm.disjList ((List.range M.1).map fun r ↦
      ψ.minusInf.substLast (LinTerm.constTerm ((r + 1 : ℕ) : ℤ))))
    (PosForm.disjList (ψ.lowerBounds.flatMap fun b ↦
      (List.range M.1).map fun r ↦ ψ.substLast (b.addConst ((r + 1 : ℕ) : ℤ))))
private lemma PosForm.eval_elimUnit {n : ℕ} (ψ : PosForm (n + 1)) (hU : ψ.IsUnitLast)
    (v : Fin n → ℤ) : (ψ.elimUnit).eval v ↔ ∃ y : ℤ, ψ.eval (Fin.snoc v y) := by
  classical
  set M := ψ.dvdLcm
  constructor
  · intro h
    simp only [elimUnit, PosForm.eval, PosForm.eval_disjList, List.mem_map, List.mem_flatMap] at h
    rcases h with ⟨_, ⟨r, _, rfl⟩, hr⟩ | ⟨_, ⟨b, _, r, _, rfl⟩, hr⟩
    · rw [PosForm.eval_substLast, LinTerm.eval_constTerm] at hr
      let j : ℤ := ((r + 1 : ℕ) : ℤ)
      obtain ⟨Y, hY⟩ := ψ.eval_of_eval_minusInf hU M dvd_rfl v j
      exact ⟨j - ((j - Y).toNat : ℤ) * (M.1 : ℤ),
        hY _ (int_sub_toNat_mul_le j Y M) ⟨-((j - Y).toNat : ℤ), by ring⟩ hr⟩
    · rw [PosForm.eval_substLast] at hr; exact ⟨_, hr⟩
  · rintro ⟨y, hy⟩
    simp only [elimUnit, PosForm.eval, PosForm.eval_disjList, List.mem_map, List.mem_flatMap]
    by_cases hall : ∀ k : ℕ, ψ.eval (Fin.snoc v (y - (k : ℤ) * (M.1 : ℤ)))
    · left
      have hMpos : (0 : ℤ) < M.1 := Nat.cast_pos.mpr M.2
      have hrem_nn : 0 ≤ (y - 1) % (M.1 : ℤ) := Int.emod_nonneg (y - 1) (ne_of_gt hMpos)
      have hrem_lt : (y - 1) % (M.1 : ℤ) < M.1 := Int.emod_lt_of_pos (y - 1) hMpos
      let r : ℕ := ((y - 1) % (M.1 : ℤ)).toNat; let j : ℤ := ((r + 1 : ℕ) : ℤ)
      have hcong_yj : (M.1 : ℤ) ∣ (y - j) := by
        refine ⟨(y - 1) / (M.1 : ℤ), ?_⟩
        have hdiv := Int.mul_ediv_add_emod (y - 1) (M.1 : ℤ)
        have hj : j = (y - 1) % (M.1 : ℤ) + 1 := by
          dsimp only [j, r]; rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hrem_nn]
        linarith
      refine ⟨_, ⟨r, List.mem_range.mpr ((Int.toNat_lt hrem_nn).mpr hrem_lt), rfl⟩, ?_⟩
      rw [PosForm.eval_substLast, LinTerm.eval_constTerm]
      refine ψ.eval_minusInf_of_unbounded_below hU M dvd_rfl v j fun B ↦
        ⟨_, int_sub_toNat_mul_le y B M, ?_, hall (y - B).toNat⟩
      rw [show y - ((y - B).toNat : ℤ) * (M.1 : ℤ) - j =
        (y - j) - (M.1 : ℤ) * ((y - B).toNat : ℤ) by ring]
      exact dvd_sub hcong_yj (dvd_mul_right _ _)
    · right
      push Not at hall; let k₀ : ℕ := Nat.find hall
      have hk₀_f : ¬ ψ.eval (Fin.snoc v (y - (k₀ : ℤ) * (M.1 : ℤ))) := Nat.find_spec hall
      have hk₀_pos : 0 < k₀ := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hk₀_f; exact hk₀_f (by simpa using hy)
      have hk₁_t : ψ.eval (Fin.snoc v (y - ((k₀ - 1 : ℕ) : ℤ) * (M.1 : ℤ))) :=
        not_not.mp (Nat.find_min hall (Nat.sub_lt hk₀_pos Nat.one_pos))
      set y₁ : ℤ := y - ((k₀ - 1 : ℕ) : ℤ) * (M.1 : ℤ)
      rw [← show y₁ - (M.1 : ℤ) = y - (k₀ : ℤ) * (M.1 : ℤ) by
        rw [(Nat.sub_add_cancel hk₀_pos).symm, Nat.cast_add, Nat.cast_one]; ring] at hk₀_f
      obtain ⟨b, hb, hlo, hhi⟩ := ψ.exists_lowerBound_between hU M dvd_rfl v y₁ hk₁_t hk₀_f
      have hd_nn : 0 ≤ y₁ - b.eval v - 1 := by linarith
      have hd_lt : y₁ - b.eval v - 1 < (M.1 : ℤ) := by linarith
      let r : ℕ := (y₁ - b.eval v - 1).toNat
      refine ⟨_, ⟨b, hb, r, List.mem_range.mpr ((Int.toNat_lt hd_nn).mpr hd_lt), rfl⟩, ?_⟩
      rw [PosForm.eval_substLast, show (b.addConst ((r + 1 : ℕ) : ℤ)).eval v = y₁ by
        rw [LinTerm.eval_addConst, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hd_nn]; ring]
      exact hk₁_t

/-- Cooper's single-variable existential quantifier elimination over `ℤ`. -/
def elimExistsZ {n : ℕ} (φ : CooperFormula (n + 1)) : CooperFormula n :=
  let φPos := toPosFormAux false φ
  let D := φPos.lastCoeffLcm
  (PosForm.and (φPos.scaleLast D) (PosForm.dvd D (LinTerm.var (Fin.last n)))).elimUnit.toCooper

/-- **Cooper's Quantifier Elimination Soundness Theorem over `ℤ`**: `elimExistsZ φ` holds at `v`
if and only if there exists `z : ℤ` satisfying `φ` at `Fin.snoc v z`. -/
@[simp] theorem eval_elimExistsZ {n : ℕ} (φ : CooperFormula (n + 1)) (v : Fin n → ℤ) :
    (elimExistsZ φ).eval v ↔ ∃ z : ℤ, φ.eval (Fin.snoc v z) := by
  let φPos := toPosFormAux false φ; let D := φPos.lastCoeffLcm
  let ψ := PosForm.and (φPos.scaleLast D) (PosForm.dvd D (LinTerm.var (Fin.last n)))
  have hU : ψ.IsUnitLast :=
    ⟨φPos.isUnitLast_scaleLast D, by simp [PosForm.IsUnitLast, LinTerm.lastCoeff, LinTerm.var]⟩
  change ψ.elimUnit.toCooper.eval v ↔ ∃ z : ℤ, φ.eval (Fin.snoc v z)
  rw [PosForm.eval_toCooper, PosForm.eval_elimUnit ψ hU v]
  constructor
  · rintro ⟨y, hscale, hdvd⟩
    simp only [PosForm.eval, LinTerm.eval_var, Fin.snoc_last] at hdvd
    obtain ⟨z, rfl⟩ := hdvd
    exact ⟨z, (eval_toPosFormAux false φ _).mp ((φPos.eval_scaleLast D dvd_rfl v z).mp hscale)⟩
  · rintro ⟨z, hz⟩
    refine ⟨(D.1 : ℤ) * z, (φPos.eval_scaleLast D dvd_rfl v z).mpr
      ((eval_toPosFormAux false φ _).mpr hz), ?_⟩
    rw [PosForm.eval, LinTerm.eval_var, Fin.snoc_last]; exact dvd_mul_right _ _

/-- Single-variable existential quantifier elimination over `ℕ`, conjoining `0 ≤ x_n` and applying
`elimExistsZ`. -/
def elimExistsNat {n : ℕ} (φ : CooperFormula (n + 1)) : CooperFormula n :=
  elimExistsZ (.and (.lt ((LinTerm.var (Fin.last n)).neg.addConst (-1))) φ)
/-- Definitional equation unfolding `elimExistsNat`. -/
theorem elimExistsNat_def {n : ℕ} (φ : CooperFormula (n + 1)) :
    elimExistsNat φ =
      elimExistsZ (.and (.lt ((LinTerm.var (Fin.last n)).neg.addConst (-1))) φ) := by rfl

/-- **Cooper's Quantifier Elimination Soundness Theorem over `ℕ`**: `elimExistsNat φ` holds at `v`
if and only if there exists `k : ℕ` satisfying `φ` at `Fin.snoc v (k : ℤ)`. -/
@[simp] theorem eval_elimExistsNat {n : ℕ} (φ : CooperFormula (n + 1)) (v : Fin n → ℤ) :
    (elimExistsNat φ).eval v ↔ ∃ k : ℕ, φ.eval (Fin.snoc v (k : ℤ)) := by
  rw [elimExistsNat_def, eval_elimExistsZ]
  constructor
  · rintro ⟨z, hnn, hz⟩
    simp only [CooperFormula.eval_lt, LinTerm.eval_addConst, LinTerm.eval_neg, LinTerm.eval_var,
      Fin.snoc_last] at hnn
    exact ⟨z.toNat, by rwa [Int.toNat_of_nonneg (by omega)]⟩
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by simp only [CooperFormula.eval_lt, LinTerm.eval_addConst, LinTerm.eval_neg,
      LinTerm.eval_var, Fin.snoc_last]; omega, hk⟩

/-- Eliminates all `n` variables existentially over `ℤ`. -/
def elimAllExistsZ : ∀ {n : ℕ}, CooperFormula n → CooperFormula 0
  | 0, φ => φ | _ + 1, φ => elimAllExistsZ (elimExistsZ φ)
/-- `elimAllExistsZ φ` holds iff `φ` is satisfiable in `ℤ^n`. -/
@[simp] theorem eval_elimAllExistsZ : ∀ {n : ℕ} (φ : CooperFormula n),
    (elimAllExistsZ φ).eval Fin.elim0 ↔ ∃ v : Fin n → ℤ, φ.eval v
  | 0, _ => ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨v, hv⟩ ↦ by rwa [Subsingleton.elim Fin.elim0 v]⟩
  | n + 1, φ => by
    simp only [elimAllExistsZ, eval_elimAllExistsZ, eval_elimExistsZ]
    exact ⟨fun ⟨w, z, h⟩ ↦ ⟨Fin.snoc w z, h⟩,
      fun ⟨v, hv⟩ ↦ ⟨Fin.init v, v (Fin.last n), by simpa only [Fin.snoc_init_self] using hv⟩⟩

/-- Eliminates all `n` variables existentially over `ℕ`. -/
def elimAllExistsNat : ∀ {n : ℕ}, CooperFormula n → CooperFormula 0
  | 0, φ => φ | _ + 1, φ => elimAllExistsNat (elimExistsNat φ)
private lemma natCast_snoc {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    (fun i : Fin (n + 1) ↦ ((Fin.snoc (α := fun _ ↦ ℕ) w k i : ℕ) : ℤ)) =
      Fin.snoc (fun i ↦ (w i : ℤ)) (k : ℤ) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
/-- `elimAllExistsNat φ` holds iff `φ` is satisfiable in `ℕ^n`. -/
@[simp] theorem eval_elimAllExistsNat : ∀ {n : ℕ} (φ : CooperFormula n),
    (elimAllExistsNat φ).eval Fin.elim0 ↔ ∃ v : Fin n → ℕ, φ.eval (fun i ↦ (v i : ℤ))
  | 0, _ => ⟨fun h ↦ ⟨Fin.elim0, by rwa [Subsingleton.elim (fun i : Fin 0 ↦ ((Fin.elim0 i : ℕ) : ℤ))
      Fin.elim0]⟩, fun ⟨v, hv⟩ ↦ by rwa [Subsingleton.elim Fin.elim0 (fun i : Fin 0 ↦ (v i : ℤ))]⟩
  | n + 1, φ => by
    simp only [elimAllExistsNat, eval_elimAllExistsNat, eval_elimExistsNat]
    refine ⟨fun ⟨w, k, h⟩ ↦ ⟨Fin.snoc w k, by rwa [natCast_snoc]⟩,
      fun ⟨v, hv⟩ ↦ ⟨Fin.init v, v (Fin.last n), ?_⟩⟩
    rw [← natCast_snoc]; simpa only [Fin.snoc_init_self] using hv

/-! ### 3. Decidability of Presburger Arithmetic, Ordered Presburger, and Linear Systems -/

/-- Translates a `Language.orderedPresburger` term in `Empty ⊕ Fin n` to an integer `LinTerm n`. -/
def orderedPresburgerTermToLinTerm {n : ℕ} :
    Language.orderedPresburger.Term (Empty ⊕ Fin n) → LinTerm n
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => LinTerm.var i
  | .func (Sum.inl .zero) _ => LinTerm.zero
  | .func (Sum.inl .one) _ => LinTerm.constTerm 1
  | .func (Sum.inl .add) ts =>
    (orderedPresburgerTermToLinTerm (ts 0)).add (orderedPresburgerTermToLinTerm (ts 1))
  | .func (Sum.inr e) _ => Empty.elim e

/-- Semantic soundness of `orderedPresburgerTermToLinTerm` over `ℕ`. -/
@[simp] theorem eval_orderedPresburgerTermToLinTerm {n : ℕ}
    (t : Language.orderedPresburger.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    (orderedPresburgerTermToLinTerm t).eval (fun i ↦ (xs i : ℤ)) =
      ((t.realize (M := ℕ) (Sum.elim Empty.elim xs) : ℕ) : ℤ) := by
  induction t with
  | var x =>
    cases x with | inl e => exact Empty.elim e | inr _ => simp [orderedPresburgerTermToLinTerm]
  | func f ts ih =>
    rcases f with f | e
    · cases f with
      | zero =>
        simp only [orderedPresburgerTermToLinTerm, LinTerm.eval_zero, Term.realize]
        exact congrArg Nat.cast (OrderedPresburger.CompatibleOrderedPresburger.funMap_zero _).symm
      | one =>
        simp only [orderedPresburgerTermToLinTerm, LinTerm.eval_constTerm, Term.realize]
        exact congrArg Nat.cast (OrderedPresburger.CompatibleOrderedPresburger.funMap_one _).symm
      | add =>
        simp only [orderedPresburgerTermToLinTerm, LinTerm.eval_add, ih 0, ih 1, Term.realize]
        rw [OrderedPresburger.CompatibleOrderedPresburger.funMap_add, Nat.cast_add]
    · exact Empty.elim e

/-- Translates any `Language.orderedPresburger` bounded formula in `n` bound variables to an
equivalent quantifier-free `CooperFormula n` over `ℕ`. -/
def orderedPresburgerToCooper :
    ∀ {n : ℕ}, Language.orderedPresburger.BoundedFormula Empty n → CooperFormula n
  | _, .falsum => .ff
  | _, .equal t₁ t₂ =>
    let d := (orderedPresburgerTermToLinTerm t₁).sub (orderedPresburgerTermToLinTerm t₂)
    .and (.lt (d.addConst (-1))) (.lt (d.neg.addConst (-1)))
  | _, @BoundedFormula.rel _ _ _ l R ts =>
    match l, R with
    | _, Sum.inl e => Empty.elim e
    | 2, Sum.inr .le =>
      .lt (((orderedPresburgerTermToLinTerm (ts 0)).sub
        (orderedPresburgerTermToLinTerm (ts 1))).addConst (-1))
  | _, .imp φ₁ φ₂ => .or (.not (orderedPresburgerToCooper φ₁)) (orderedPresburgerToCooper φ₂)
  | _, .all φ => .not (elimExistsNat (.not (orderedPresburgerToCooper φ)))

/-- Semantic equivalence of `orderedPresburgerToCooper` over `ℕ`. -/
@[simp] theorem eval_orderedPresburgerToCooper :
    ∀ {n : ℕ} (φ : Language.orderedPresburger.BoundedFormula Empty n) (xs : Fin n → ℕ),
      (orderedPresburgerToCooper φ).eval (fun i ↦ (xs i : ℤ)) ↔ φ.Realize Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal _ _, _ => by
    simp only [orderedPresburgerToCooper, CooperFormula.eval_and, CooperFormula.eval_lt,
      LinTerm.eval_addConst, LinTerm.eval_neg, LinTerm.eval_sub,
      eval_orderedPresburgerTermToLinTerm, BoundedFormula.Realize]; omega
  | _, @BoundedFormula.rel _ _ _ l R ts, xs => by
    match l, R with
    | _, Sum.inl e => exact Empty.elim e
    | 2, Sum.inr .le =>
      simp only [orderedPresburgerToCooper, CooperFormula.eval_lt, LinTerm.eval_addConst,
        LinTerm.eval_sub, eval_orderedPresburgerTermToLinTerm, BoundedFormula.Realize]
      change _ ↔ Structure.RelMap (L := Language.orderedPresburger) (M := ℕ) leSymb _
      rw [OrderedPresburger.CompatibleOrderedPresburger.relMap_le]; omega
  | _, .imp _ _, _ => by
    simp only [orderedPresburgerToCooper, CooperFormula.eval_or, CooperFormula.eval_not,
      eval_orderedPresburgerToCooper, realize_imp, imp_iff_not_or]
  | _, .all _, _ => by
    simp only [orderedPresburgerToCooper, CooperFormula.eval_not, eval_elimExistsNat, realize_all,
      not_exists, not_not]
    exact forall_congr' fun _ ↦ by rw [← natCast_snoc, eval_orderedPresburgerToCooper]

/-- Computable Boolean decision procedure for `Language.orderedPresburger` sentences over `ℕ`. -/
def decideOrderedPresburger (φ : Language.orderedPresburger.Sentence) : Bool :=
  (orderedPresburgerToCooper φ).evalClosed
/-- Definitional equation unfolding `decideOrderedPresburger`. -/
theorem decideOrderedPresburger_def (φ : Language.orderedPresburger.Sentence) :
    decideOrderedPresburger φ = (orderedPresburgerToCooper φ).evalClosed := by rfl
/-- **Decidability of Ordered Presburger Arithmetic**: `decideOrderedPresburger φ = true` iff
`ℕ ⊨ φ`. -/
@[simp] theorem decideOrderedPresburger_iff (φ : Language.orderedPresburger.Sentence) :
    decideOrderedPresburger φ = true ↔ ℕ ⊨ φ := by
  rw [decideOrderedPresburger_def, CooperFormula.evalClosed_eq_true_iff,
    Subsingleton.elim Fin.elim0 (fun i : Fin 0 ↦ ((Fin.elim0 i : ℕ) : ℤ)),
    eval_orderedPresburgerToCooper]
  simp only [Sentence.Realize, Formula.Realize]; convert Iff.rfl
/-- Computable `DecidablePred` for truth of `Language.orderedPresburger` sentences in `ℕ`. -/
@[instance_reducible] def decidableRealizeOrderedPresburger :
    DecidablePred (fun φ : Language.orderedPresburger.Sentence ↦ ℕ ⊨ φ) :=
  fun φ ↦ decidable_of_iff (decideOrderedPresburger φ = true) (decideOrderedPresburger_iff φ)

/-- Translates any `Language.presburger` bounded formula in `n` bound variables to an equivalent
quantifier-free `CooperFormula n` over `ℕ`. -/
def presburgerToCooper {n : ℕ} (φ : Language.presburger.BoundedFormula Empty n) :
    CooperFormula n :=
  orderedPresburgerToCooper (Language.presburgerToOrderedPresburgerLHom.onBoundedFormula φ)
/-- Semantic equivalence of `presburgerToCooper` over `ℕ`. -/
@[simp] theorem eval_presburgerToCooper {n : ℕ}
    (φ : Language.presburger.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    (presburgerToCooper φ).eval (fun i ↦ (xs i : ℤ)) ↔ φ.Realize Empty.elim xs := by
  rw [presburgerToCooper, eval_orderedPresburgerToCooper, LHom.realize_onBoundedFormula]

/-- Computable Boolean decision procedure for `Language.presburger` sentences over `ℕ`. -/
def decidePresburger (φ : Language.presburger.Sentence) : Bool :=
  decideOrderedPresburger (Language.presburgerToOrderedPresburgerLHom.onSentence φ)
/-- Definitional equation unfolding `decidePresburger`. -/
theorem decidePresburger_def (φ : Language.presburger.Sentence) :
    decidePresburger φ =
      decideOrderedPresburger (Language.presburgerToOrderedPresburgerLHom.onSentence φ) := by rfl
/-- **Decidability of Presburger Arithmetic**: `decidePresburger φ = true` iff `ℕ ⊨ φ`. -/
@[simp] theorem decidePresburger_iff (φ : Language.presburger.Sentence) :
    decidePresburger φ = true ↔ ℕ ⊨ φ := by
  rw [decidePresburger_def, decideOrderedPresburger_iff, LHom.realize_onSentence]
/-- Computable `DecidablePred` for truth of `Language.presburger` sentences in `ℕ`. -/
@[instance_reducible] def decidableRealizePresburger :
    DecidablePred (fun φ : Language.presburger.Sentence ↦ ℕ ⊨ φ) :=
  fun φ ↦ decidable_of_iff (decidePresburger φ = true) (decidePresburger_iff φ)

/-- A linear inequality `∑ i, coeff i * x_i ≤ rhs` with integer coefficients in `n` variables. -/
@[ext] structure LinIneq (n : ℕ) : Type where
  /-- Integer coefficient vector. -/
  coeff : Fin n → ℤ
  /-- Integer right-hand side bound. -/
  rhs : ℤ

namespace LinIneq
variable {n : ℕ}
/-- Satisfaction of `c : LinIneq n` at an integer vector `v : Fin n → ℤ`. -/
def holdsInt (c : LinIneq n) (v : Fin n → ℤ) : Prop := (∑ i : Fin n, c.coeff i * v i) ≤ c.rhs
/-- Definitional equation unfolding `LinIneq.holdsInt`. -/
theorem holdsInt_def (c : LinIneq n) (v : Fin n → ℤ) :
    c.holdsInt v = ((∑ i : Fin n, c.coeff i * v i) ≤ c.rhs) := by rfl
@[simp] theorem holdsInt_iff (c : LinIneq n) (v : Fin n → ℤ) :
    c.holdsInt v ↔ (∑ i : Fin n, c.coeff i * v i) ≤ c.rhs := by rfl
/-- Satisfaction of `c : LinIneq n` at a natural-number vector `v : Fin n → ℕ`. -/
def holds (c : LinIneq n) (v : Fin n → ℕ) : Prop := c.holdsInt (fun i ↦ (v i : ℤ))
/-- Definitional equation unfolding `LinIneq.holds`. -/
theorem holds_def (c : LinIneq n) (v : Fin n → ℕ) :
    c.holds v = c.holdsInt (fun i ↦ (v i : ℤ)) := by rfl
@[simp] theorem holds_iff (c : LinIneq n) (v : Fin n → ℕ) :
    c.holds v ↔ (∑ i : Fin n, c.coeff i * (v i : ℤ)) ≤ c.rhs := by rfl
/-- Converts `c : LinIneq n` to the equivalent strict-inequality `LinTerm n`. -/
def toLinTerm (c : LinIneq n) : LinTerm n := ⟨-c.rhs - 1, c.coeff⟩
@[simp] theorem eval_toLinTerm_lt_zero_iff (c : LinIneq n) (v : Fin n → ℤ) :
    c.toLinTerm.eval v < 0 ↔ c.holdsInt v := by simp only [toLinTerm, LinTerm.eval, holdsInt]; omega
end LinIneq

/-- Conjunction of a finite list of linear inequalities as a `CooperFormula n`. -/
def linSystemFormula {n : ℕ} (cs : List (LinIneq n)) : CooperFormula n :=
  cs.foldr (fun c acc ↦ .and (.lt c.toLinTerm) acc) .tt
/-- Satisfaction of `linSystemFormula cs` at `v` iff every inequality in `cs` holds at `v`. -/
@[simp] theorem eval_linSystemFormula {n : ℕ} (cs : List (LinIneq n)) (v : Fin n → ℤ) :
    (linSystemFormula cs).eval v ↔ ∀ c ∈ cs, c.holdsInt v := by
  induction cs with
  | nil => simp [linSystemFormula]
  | cons _ _ ih =>
    simp only [linSystemFormula, List.foldr_cons, CooperFormula.eval_and, CooperFormula.eval_lt,
      LinIneq.eval_toLinTerm_lt_zero_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

/-- Computable satisfiability decider for a finite linear inequality system over `ℕ^n`. -/
def decideNatLinearSystem {n : ℕ} (cs : List (LinIneq n)) : Bool :=
  (elimAllExistsNat (linSystemFormula cs)).evalClosed
/-- Definitional equation unfolding `decideNatLinearSystem`. -/
theorem decideNatLinearSystem_def {n : ℕ} (cs : List (LinIneq n)) :
    decideNatLinearSystem cs = (elimAllExistsNat (linSystemFormula cs)).evalClosed := by rfl
/-- Soundness and completeness of `decideNatLinearSystem` over `ℕ^n`. -/
theorem decideNatLinearSystem_iff {n : ℕ} (cs : List (LinIneq n)) :
    decideNatLinearSystem cs = true ↔ ∃ v : Fin n → ℕ, ∀ c ∈ cs, c.holds v := by
  rw [decideNatLinearSystem_def, CooperFormula.evalClosed_eq_true_iff, eval_elimAllExistsNat]
  exact exists_congr fun v ↦ by
    simpa only [LinIneq.holds_def] using eval_linSystemFormula cs (fun i ↦ (v i : ℤ))
/-- Computable `Decidable` instance for satisfiability of a finite linear system over `ℕ^n`. -/
@[instance_reducible] def decidableSatNatLinearSystem {n : ℕ} (cs : List (LinIneq n)) :
    Decidable (∃ v : Fin n → ℕ, ∀ c ∈ cs, c.holds v) :=
  decidable_of_iff (decideNatLinearSystem cs = true) (decideNatLinearSystem_iff cs)

/-- Computable satisfiability decider for a finite linear inequality system over `ℤ^n`. -/
def decideIntLinearSystem {n : ℕ} (cs : List (LinIneq n)) : Bool :=
  (elimAllExistsZ (linSystemFormula cs)).evalClosed
/-- Definitional equation unfolding `decideIntLinearSystem`. -/
theorem decideIntLinearSystem_def {n : ℕ} (cs : List (LinIneq n)) :
    decideIntLinearSystem cs = (elimAllExistsZ (linSystemFormula cs)).evalClosed := by rfl
/-- Soundness and completeness of `decideIntLinearSystem` over `ℤ^n`. -/
theorem decideIntLinearSystem_iff {n : ℕ} (cs : List (LinIneq n)) :
    decideIntLinearSystem cs = true ↔ ∃ v : Fin n → ℤ, ∀ c ∈ cs, c.holdsInt v := by
  rw [decideIntLinearSystem_def, CooperFormula.evalClosed_eq_true_iff, eval_elimAllExistsZ]
  exact exists_congr fun v ↦ eval_linSystemFormula cs v
/-- Computable `Decidable` instance for satisfiability of a finite linear system over `ℤ^n`. -/
@[instance_reducible] def decidableSatIntLinearSystem {n : ℕ} (cs : List (LinIneq n)) :
    Decidable (∃ v : Fin n → ℤ, ∀ c ∈ cs, c.holdsInt v) :=
  decidable_of_iff (decideIntLinearSystem cs = true) (decideIntLinearSystem_iff cs)

/-! ### 4. Effective Quantifier Elimination and Decidability for `⟨ℕ; 0, s, <⟩` and `⟨ℕ; <⟩` -/

/-- Function symbols `(0, succ)` for the discrete linear order language with least element. -/
inductive NatSuccFunc : ℕ → Type
  /-- The nullary constant symbol `0`. -/
  | zero : NatSuccFunc 0
  /-- The unary successor symbol `succ`. -/
  | succ : NatSuccFunc 1
  deriving DecidableEq

/-- The first-order language `⟨0, succ, <⟩` of a discrete linear order with least element. -/
@[expose] def natSuccOrderLang : Language := ⟨NatSuccFunc, Language.StrictOrderRel⟩
/-- Definitional equation unfolding `natSuccOrderLang`. -/
theorem natSuccOrderLang_def : natSuccOrderLang = ⟨NatSuccFunc, Language.StrictOrderRel⟩ := rfl
/-- `natSuccOrderLang` is canonically strict-ordered via `Language.StrictOrderRel.lt`. -/
instance instIsStrictOrderedNatSuccOrderLang : Language.IsStrictOrdered natSuccOrderLang := ⟨.lt⟩
/-- Standard `natSuccOrderLang`-structure on `ℕ` interpreting `0`, `succ`, and `<`. -/
instance instStructureNatSuccOrderLangNat : natSuccOrderLang.Structure ℕ where
  funMap | .zero, _ => 0 | .succ, x => x 0 + 1
  RelMap | .lt, x => x 0 < x 1
/-- Standard `natSuccOrderLang`-structure on `ℕ` satisfies `StrictOrderedStructure`. -/
instance instStrictOrderedStructureNatSuccOrderLangNat :
    natSuccOrderLang.StrictOrderedStructure ℕ where
  relMap_ltSymb _ := Iff.rfl

/-- Constant term `0` in `natSuccOrderLang.Term β`. -/
def natSuccZero {β : Type*} : natSuccOrderLang.Term β := Constants.term NatSuccFunc.zero
/-- Successor term `succ(t)` in `natSuccOrderLang.Term β`. -/
def natSuccStep {β : Type*} (t : natSuccOrderLang.Term β) : natSuccOrderLang.Term β :=
  Functions.apply₁ NatSuccFunc.succ t
/-- `k`-fold successor term `succ^k(t)` in `natSuccOrderLang.Term β`. -/
def natSuccIter {β : Type*} : ℕ → natSuccOrderLang.Term β → natSuccOrderLang.Term β
  | 0, t => t | k + 1, t => natSuccStep (natSuccIter k t)
/-- Numeral term `succ^k(0)` in `natSuccOrderLang.Term β`. -/
def natSuccNumeral {β : Type*} (k : ℕ) : natSuccOrderLang.Term β := natSuccIter k natSuccZero

@[simp] theorem realize_natSuccZero {β : Type*} (v : β → ℕ) :
    (natSuccZero : natSuccOrderLang.Term β).realize v = 0 := by rfl
@[simp] theorem realize_natSuccStep {β : Type*} (t : natSuccOrderLang.Term β) (v : β → ℕ) :
    (natSuccStep t).realize v = t.realize v + 1 := by rfl
@[simp] theorem realize_natSuccIter {β : Type*} (k : ℕ) (t : natSuccOrderLang.Term β)
    (v : β → ℕ) : (natSuccIter k t).realize v = t.realize v + k := by
  induction k with | zero => simp [natSuccIter] | succ _ ih => simp [natSuccIter, ih, add_assoc]
@[simp] theorem realize_natSuccNumeral {β : Type*} (k : ℕ) (v : β → ℕ) :
    (natSuccNumeral k : natSuccOrderLang.Term β).realize v = k := by simp [natSuccNumeral]

/-- Canonical language embedding `Language.strictOrder →ᴸ natSuccOrderLang`. -/
def strictOrderToNatSuccLHom : Language.strictOrder →ᴸ natSuccOrderLang :=
  Language.strictOrderLHom natSuccOrderLang
/-- Definitional equation unfolding `strictOrderToNatSuccLHom`. -/
theorem strictOrderToNatSuccLHom_def :
    strictOrderToNatSuccLHom = Language.strictOrderLHom natSuccOrderLang := by rfl

/-- Quantifier-free Boolean combination of order-difference atoms `x_i = k`, `x_i > k`,
`x_i = x_j + k`, and `x_i > x_j + k` (`k : ℕ`) over `Fin n → ℕ`. -/
inductive NatOrderFormula (n : ℕ) : Type
  /-- Logical truth `⊤`. -/
  | tt : NatOrderFormula n
  /-- Logical falsity `⊥`. -/
  | ff : NatOrderFormula n
  /-- Atom `x_i = k`. -/
  | eqConst (i : Fin n) (k : ℕ) : NatOrderFormula n
  /-- Atom `x_i > k`. -/
  | gtConst (i : Fin n) (k : ℕ) : NatOrderFormula n
  /-- Atom `x_i = x_j + k`. -/
  | eqAdd (i j : Fin n) (k : ℕ) : NatOrderFormula n
  /-- Atom `x_i > x_j + k`. -/
  | gtAdd (i j : Fin n) (k : ℕ) : NatOrderFormula n
  /-- Conjunction. -/
  | and (φ ψ : NatOrderFormula n) : NatOrderFormula n
  /-- Disjunction. -/
  | or (φ ψ : NatOrderFormula n) : NatOrderFormula n
  /-- Negation. -/
  | not (φ : NatOrderFormula n) : NatOrderFormula n

namespace NatOrderFormula
variable {n : ℕ}

/-- Satisfaction of a `NatOrderFormula n` at `v : Fin n → ℕ`. -/
def eval : NatOrderFormula n → (Fin n → ℕ) → Prop
  | .tt, _ => True | .ff, _ => False
  | .eqConst i k, v => v i = k | .gtConst i k, v => v i > k
  | .eqAdd i j k, v => v i = v j + k | .gtAdd i j k, v => v i > v j + k
  | .and φ ψ, v => φ.eval v ∧ ψ.eval v | .or φ ψ, v => φ.eval v ∨ ψ.eval v
  | .not φ, v => ¬ φ.eval v

@[simp] theorem eval_tt (v : Fin n → ℕ) : (tt : NatOrderFormula n).eval v ↔ True := by rfl
@[simp] theorem eval_ff (v : Fin n → ℕ) : (ff : NatOrderFormula n).eval v ↔ False := by rfl
@[simp] theorem eval_eqConst (i : Fin n) (k : ℕ) (v : Fin n → ℕ) :
    (eqConst i k).eval v ↔ v i = k := by rfl
@[simp] theorem eval_gtConst (i : Fin n) (k : ℕ) (v : Fin n → ℕ) :
    (gtConst i k).eval v ↔ v i > k := by rfl
@[simp] theorem eval_eqAdd (i j : Fin n) (k : ℕ) (v : Fin n → ℕ) :
    (eqAdd i j k).eval v ↔ v i = v j + k := by rfl
@[simp] theorem eval_gtAdd (i j : Fin n) (k : ℕ) (v : Fin n → ℕ) :
    (gtAdd i j k).eval v ↔ v i > v j + k := by rfl
@[simp] theorem eval_and (φ ψ : NatOrderFormula n) (v : Fin n → ℕ) :
    (and φ ψ).eval v ↔ φ.eval v ∧ ψ.eval v := by rfl
@[simp] theorem eval_or (φ ψ : NatOrderFormula n) (v : Fin n → ℕ) :
    (or φ ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by rfl
@[simp] theorem eval_not (φ : NatOrderFormula n) (v : Fin n → ℕ) :
    (not φ).eval v ↔ ¬ φ.eval v := by rfl

/-- Reindexes variables of a `NatOrderFormula m` along `e : Fin m → Fin k`. -/
def reindex {m k : ℕ} (e : Fin m → Fin k) : NatOrderFormula m → NatOrderFormula k
  | .tt => .tt | .ff => .ff
  | .eqConst i c => .eqConst (e i) c | .gtConst i c => .gtConst (e i) c
  | .eqAdd i j c => .eqAdd (e i) (e j) c | .gtAdd i j c => .gtAdd (e i) (e j) c
  | .and φ ψ => .and (φ.reindex e) (ψ.reindex e)
  | .or φ ψ => .or (φ.reindex e) (ψ.reindex e) | .not φ => .not (φ.reindex e)

@[simp] theorem eval_reindex {m k : ℕ} (e : Fin m → Fin k) :
    ∀ (φ : NatOrderFormula m) (v : Fin k → ℕ), (φ.reindex e).eval v ↔ φ.eval (v ∘ e)
  | .tt, _ | .ff, _ | .eqConst _ _, _ | .gtConst _ _, _
  | .eqAdd _ _ _, _ | .gtAdd _ _ _, _ => Iff.rfl
  | .and φ ψ, v => and_congr (eval_reindex e φ v) (eval_reindex e ψ v)
  | .or φ ψ, v => or_congr (eval_reindex e φ v) (eval_reindex e ψ v)
  | .not φ, v => not_congr (eval_reindex e φ v)

/-- Computable Boolean evaluator for closed `NatOrderFormula 0` formulas. -/
def evalClosed : NatOrderFormula 0 → Bool
  | .tt => true | .ff => false
  | .eqConst i _ | .gtConst i _ | .eqAdd i _ _ | .gtAdd i _ _ => Fin.elim0 i
  | .and φ ψ => φ.evalClosed && ψ.evalClosed | .or φ ψ => φ.evalClosed || ψ.evalClosed
  | .not φ => !φ.evalClosed
@[simp] theorem evalClosed_eq_true_iff : ∀ (φ : NatOrderFormula 0),
    φ.evalClosed = true ↔ φ.eval Fin.elim0
  | .tt | .ff => by simp [evalClosed]
  | .eqConst i _ | .gtConst i _ | .eqAdd i _ _ | .gtAdd i _ _ => Fin.elim0 i
  | .and φ ψ => by simp [evalClosed, evalClosed_eq_true_iff φ, evalClosed_eq_true_iff ψ]
  | .or φ ψ => by simp [evalClosed, evalClosed_eq_true_iff φ, evalClosed_eq_true_iff ψ]
  | .not φ => by simp [evalClosed, Bool.eq_false_iff, evalClosed_eq_true_iff φ]

/-- Translates a `NatOrderFormula n` into a quantifier-free
`natSuccOrderLang.BoundedFormula Empty n`. -/
def toNatSuccFormula : NatOrderFormula n → natSuccOrderLang.BoundedFormula Empty n
  | .tt => ⊤ | .ff => ⊥
  | .eqConst i k => (Term.var (Sum.inr i)).bdEqual (natSuccNumeral k)
  | .gtConst i k => (natSuccNumeral k).bdLt (Term.var (Sum.inr i))
  | .eqAdd i j k => (Term.var (Sum.inr i)).bdEqual (natSuccIter k (Term.var (Sum.inr j)))
  | .gtAdd i j k => (natSuccIter k (Term.var (Sum.inr j))).bdLt (Term.var (Sum.inr i))
  | .and φ ψ => φ.toNatSuccFormula ⊓ ψ.toNatSuccFormula
  | .or φ ψ => φ.toNatSuccFormula ⊔ ψ.toNatSuccFormula | .not φ => ∼φ.toNatSuccFormula
/-- Every formula produced by `NatOrderFormula.toNatSuccFormula` is quantifier-free. -/
theorem isQF_toNatSuccFormula : ∀ (φ : NatOrderFormula n), φ.toNatSuccFormula.IsQF
  | .tt => isQF_bot.not
  | .ff => isQF_bot
  | .eqConst _ _ | .eqAdd _ _ _ => (IsAtomic.equal _ _).isQF
  | .gtConst _ _ | .gtAdd _ _ _ => Term.isQF_bdLt _ _
  | .and φ ψ => (isQF_toNatSuccFormula φ).inf (isQF_toNatSuccFormula ψ)
  | .or φ ψ => (isQF_toNatSuccFormula φ).sup (isQF_toNatSuccFormula ψ)
  | .not φ => (isQF_toNatSuccFormula φ).not
/-- `NatOrderFormula.toNatSuccFormula` preserves semantics over `ℕ`. -/
@[simp] theorem realize_toNatSuccFormula : ∀ (φ : NatOrderFormula n) (xs : Fin n → ℕ),
    φ.toNatSuccFormula.Realize Empty.elim xs ↔ φ.eval xs
  | .tt, _ | .ff, _ | .eqConst _ _, _ | .eqAdd _ _ _, _ => by simp [toNatSuccFormula]
  | .gtConst _ _, _ | .gtAdd _ _ _, _ => by simp [toNatSuccFormula, gt_iff_lt]
  | .and φ ψ, xs => by
    simp [toNatSuccFormula, realize_toNatSuccFormula φ xs, realize_toNatSuccFormula ψ xs]
  | .or φ ψ, xs => by
    simp [toNatSuccFormula, realize_toNatSuccFormula φ xs, realize_toNatSuccFormula ψ xs]
  | .not φ, xs => by simp [toNatSuccFormula, realize_toNatSuccFormula φ xs]

private def strictIsZero {n k : ℕ} (t : Language.strictOrder.Term (Fin n ⊕ Fin k)) :
    Language.strictOrder.BoundedFormula (Fin n) k := ∀' ∼(Term.lastVar.bdLt t.liftSucc)
private def strictIsSucc {n k : ℕ} (t₁ t₂ : Language.strictOrder.Term (Fin n ⊕ Fin k)) :
    Language.strictOrder.BoundedFormula (Fin n) k :=
  (t₁.bdLt t₂) ⊓ ∀' ∼((t₁.liftSucc.bdLt Term.lastVar) ⊓ (Term.lastVar.bdLt t₂.liftSucc))
private def strictEqConst {n : ℕ} : ∀ {k : ℕ}, ℕ → Language.strictOrder.Term (Fin n ⊕ Fin k) →
    Language.strictOrder.BoundedFormula (Fin n) k
  | _, 0, t => strictIsZero t
  | _, m + 1, t => ∃' (strictEqConst m Term.lastVar ⊓ strictIsSucc Term.lastVar t.liftSucc)
private def strictEqAdd {n : ℕ} : ∀ {k : ℕ}, ℕ → Language.strictOrder.Term (Fin n ⊕ Fin k) →
    Language.strictOrder.Term (Fin n ⊕ Fin k) → Language.strictOrder.BoundedFormula (Fin n) k
  | _, 0, t₁, t₂ => t₁.bdEqual t₂
  | _, m + 1, t₁, t₂ =>
    ∃' (strictEqAdd m Term.lastVar t₂.liftSucc ⊓ strictIsSucc Term.lastVar t₁.liftSucc)
section PrivateStrictRealize
/-- Local strict-order structure on `ℕ` for private realization lemmas. -/
local instance instPresDecStrictOrderNat : Language.strictOrder.Structure ℕ :=
  Language.strictOrderStructure ℕ
private lemma realize_strictIsZero {n k : ℕ} (t : Language.strictOrder.Term (Fin n ⊕ Fin k))
    (v : Fin n → ℕ) (xs : Fin k → ℕ) :
    (strictIsZero t).Realize v xs ↔ t.realize (Sum.elim v xs) = 0 := by
  simp only [strictIsZero, realize_all, realize_not, Term.realize_bdLt, Term.realize_liftSucc,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  exact ⟨fun h ↦ by by_contra hne; exact h 0 (Nat.pos_of_ne_zero hne), fun h _ _ ↦ by omega⟩
private lemma realize_strictIsSucc {n k : ℕ} (t₁ t₂ : Language.strictOrder.Term (Fin n ⊕ Fin k))
    (v : Fin n → ℕ) (xs : Fin k → ℕ) :
    (strictIsSucc t₁ t₂).Realize v xs ↔
      t₂.realize (Sum.elim v xs) = t₁.realize (Sum.elim v xs) + 1 := by
  simp only [strictIsSucc, realize_inf, Term.realize_bdLt, realize_all, realize_not,
    Term.realize_liftSucc, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  exact ⟨fun ⟨hlt, hno⟩ ↦ by
      by_contra hne; exact hno (t₁.realize (Sum.elim v xs) + 1) ⟨by omega, by omega⟩,
    fun heq ↦ ⟨by omega, fun _ ⟨_, _⟩ ↦ by omega⟩⟩
private lemma realize_strictEqConst {n : ℕ} : ∀ {k : ℕ} (m : ℕ)
    (t : Language.strictOrder.Term (Fin n ⊕ Fin k)) (v : Fin n → ℕ) (xs : Fin k → ℕ),
    (strictEqConst m t).Realize v xs ↔ t.realize (Sum.elim v xs) = m
  | _, 0, t, v, xs => realize_strictIsZero t v xs
  | _, m + 1, _, _, _ => by
    simp only [strictEqConst, realize_ex, realize_inf, realize_strictEqConst m,
      realize_strictIsSucc, Term.realize_liftSucc, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    exact ⟨fun ⟨_, hz, h⟩ ↦ hz ▸ h, fun h ↦ ⟨m, rfl, h⟩⟩
private lemma realize_strictEqAdd {n : ℕ} : ∀ {k : ℕ} (m : ℕ)
    (t₁ t₂ : Language.strictOrder.Term (Fin n ⊕ Fin k)) (v : Fin n → ℕ) (xs : Fin k → ℕ),
    (strictEqAdd m t₁ t₂).Realize v xs ↔ t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) + m
  | _, 0, _, _, _, _ => by simp [strictEqAdd]
  | _, m + 1, _, t₂, v, xs => by
    simp only [strictEqAdd, realize_ex, realize_inf, realize_strictEqAdd m,
      realize_strictIsSucc, Term.realize_liftSucc, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    exact ⟨fun ⟨_, hz, h⟩ ↦ by omega, fun h ↦ ⟨t₂.realize (Sum.elim v xs) + m, rfl, by omega⟩⟩
end PrivateStrictRealize

/-- Translates a `NatOrderFormula n` into a `Language.strictOrder.Formula (Fin n)` expressing the
same predicate over `⟨ℕ; <⟩`. -/
def toStrictOrderFormula : NatOrderFormula n → Language.strictOrder.Formula (Fin n)
  | .tt => ⊤ | .ff => ⊥
  | .eqConst i k => strictEqConst k (Term.var (Sum.inl i))
  | .gtConst i k =>
    ∃' (strictEqConst k Term.lastVar ⊓ Term.lastVar.bdLt (Term.var (Sum.inl i)))
  | .eqAdd i j k => strictEqAdd k (Term.var (Sum.inl i)) (Term.var (Sum.inl j))
  | .gtAdd i j k =>
    ∃' (strictEqAdd k Term.lastVar (Term.var (Sum.inl j)) ⊓
      Term.lastVar.bdLt (Term.var (Sum.inl i)))
  | .and φ ψ => φ.toStrictOrderFormula ⊓ ψ.toStrictOrderFormula
  | .or φ ψ => φ.toStrictOrderFormula ⊔ ψ.toStrictOrderFormula | .not φ => ∼φ.toStrictOrderFormula
/-- `NatOrderFormula.toStrictOrderFormula` preserves semantics over `⟨ℕ; <⟩`. -/
@[simp] theorem realize_toStrictOrderFormula (φ : NatOrderFormula n) (v : Fin n → ℕ) :
    @Formula.Realize Language.strictOrder ℕ (Language.strictOrderStructure ℕ) (Fin n)
      φ.toStrictOrderFormula v ↔ φ.eval v := by
  let _ : Language.strictOrder.Structure ℕ := Language.strictOrderStructure ℕ
  induction φ with
  | tt | ff => simp [toStrictOrderFormula]
  | eqConst _ _ | eqAdd _ _ _ =>
    simp [toStrictOrderFormula, Formula.Realize, realize_strictEqConst, realize_strictEqAdd]
  | gtConst _ k =>
    simp only [toStrictOrderFormula, Formula.Realize, realize_ex, realize_inf,
      realize_strictEqConst, Term.realize_bdLt, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
      Sum.elim_inl, eval_gtConst, gt_iff_lt]
    exact ⟨fun ⟨_, hz, h⟩ ↦ hz ▸ h, fun h ↦ ⟨k, rfl, h⟩⟩
  | gtAdd _ j k =>
    simp only [toStrictOrderFormula, Formula.Realize, realize_ex, realize_inf, realize_strictEqAdd,
      Term.realize_bdLt, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Sum.elim_inl, eval_gtAdd,
      gt_iff_lt]
    exact ⟨fun ⟨_, hz, h⟩ ↦ hz ▸ h, fun h ↦ ⟨v j + k, rfl, h⟩⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [toStrictOrderFormula, ih₁, ih₂]
  | not _ ih => simp [toStrictOrderFormula, ih]
end NatOrderFormula

private def optVal {n : ℕ} (v : Fin n → ℕ) : Option (Fin n) → ℤ
  | none => 0 | some i => (v i : ℤ)
private inductive DiffPosForm (n : ℕ) : Type
  | tt | ff | lt (a b : Option (Fin n)) (c : ℤ)
  | and (φ ψ : DiffPosForm n) | or (φ ψ : DiffPosForm n)
private def DiffPosForm.eval {n : ℕ} : DiffPosForm n → (Fin n → ℕ) → Prop
  | .tt, _ => True | .ff, _ => False | .lt a b c, v => optVal v a < optVal v b + c
  | .and φ ψ, v => φ.eval v ∧ ψ.eval v | .or φ ψ, v => φ.eval v ∨ ψ.eval v
private def DiffPosForm.neg {n : ℕ} : DiffPosForm n → DiffPosForm n
  | .tt => .ff | .ff => .tt | .lt a b c => .lt b a (1 - c)
  | .and φ ψ => .or φ.neg ψ.neg | .or φ ψ => .and φ.neg ψ.neg
private lemma DiffPosForm.eval_neg {n : ℕ} : ∀ (φ : DiffPosForm n) (v : Fin n → ℕ),
    φ.neg.eval v ↔ ¬ φ.eval v
  | .tt, _ | .ff, _ => by simp [neg, eval]
  | .lt _ _ _, _ => by simp only [neg, eval]; omega
  | .and φ ψ, v => by simp only [neg, eval, φ.eval_neg v, ψ.eval_neg v, not_and_or]
  | .or φ ψ, v => by simp only [neg, eval, φ.eval_neg v, ψ.eval_neg v, not_or]
private def substArg {n : ℕ} (s : Option (Fin n) × ℤ) : Option (Fin (n + 1)) → Option (Fin n) × ℤ
  | none => (none, 0) | some i => Fin.lastCases s (fun i' ↦ (some i', 0)) i
private lemma optVal_substArg {n : ℕ} (s : Option (Fin n) × ℤ) (v : Fin n → ℕ)
    (hnn : 0 ≤ optVal v s.1 + s.2) : ∀ (a : Option (Fin (n + 1))),
    optVal (Fin.snoc v (optVal v s.1 + s.2).toNat) a =
      optVal v (substArg s a).1 + (substArg s a).2
  | none => by simp [optVal, substArg]
  | some i => by
    induction i using Fin.lastCases with
    | last =>
      rw [optVal, Fin.snoc_last, substArg, Fin.lastCases_last]; exact Int.toNat_of_nonneg hnn
    | cast _ => simp [optVal, substArg]
private def DiffPosForm.substLast {n : ℕ} (s : Option (Fin n) × ℤ) :
    DiffPosForm (n + 1) → DiffPosForm n
  | .tt => .tt | .ff => .ff
  | .lt a b c => let pa := substArg s a; let pb := substArg s b; .lt pa.1 pb.1 (c + pb.2 - pa.2)
  | .and φ ψ => .and (φ.substLast s) (ψ.substLast s)
  | .or φ ψ => .or (φ.substLast s) (ψ.substLast s)
private lemma DiffPosForm.eval_substLast {n : ℕ} (s : Option (Fin n) × ℤ) :
    ∀ (φ : DiffPosForm (n + 1)) (v : Fin n → ℕ) (_ : 0 ≤ optVal v s.1 + s.2),
      (φ.substLast s).eval v ↔ φ.eval (Fin.snoc v (optVal v s.1 + s.2).toNat)
  | .tt, _, _ | .ff, _, _ => Iff.rfl
  | .lt a b _, v, hnn => by
    simp only [substLast, eval, optVal_substArg s v hnn a, optVal_substArg s v hnn b]; omega
  | .and φ ψ, v, hnn => and_congr (φ.eval_substLast s v hnn) (ψ.eval_substLast s v hnn)
  | .or φ ψ, v, hnn => or_congr (φ.eval_substLast s v hnn) (ψ.eval_substLast s v hnn)
private def optPred {n : ℕ} : Option (Fin (n + 1)) → Option (Option (Fin n))
  | none => some none | some i => Fin.lastCases none (fun i' ↦ some (some i')) i
private lemma optVal_snoc_cases {n : ℕ} (v : Fin n → ℕ) : ∀ (a : Option (Fin (n + 1))),
    (optPred a = none ∧ ∀ z, optVal (Fin.snoc v z) a = (z : ℤ)) ∨
    (∃ a', optPred a = some a' ∧ ∀ z, optVal (Fin.snoc v z) a = optVal v a')
  | none => Or.inr ⟨none, rfl, fun _ ↦ rfl⟩
  | some i => by
    induction i using Fin.lastCases with
    | last => exact Or.inl ⟨by simp [optPred], fun z ↦ by simp [optVal]⟩
    | cast j => exact Or.inr ⟨some j, by simp [optPred], fun z ↦ by simp [optVal]⟩
private def DiffPosForm.lowerBounds {n : ℕ} : DiffPosForm (n + 1) → List (Option (Fin n) × ℤ)
  | .lt a b c => match optPred b, optPred a with | none, some a' => [(a', 1 - c)] | _, _ => []
  | .and φ ψ | .or φ ψ => φ.lowerBounds ++ ψ.lowerBounds
  | _ => []
private lemma DiffPosForm.exists_lowerBound_nat {n : ℕ} (φ : DiffPosForm (n + 1))
    (v : Fin n → ℕ) (y : ℕ) (hy1 : φ.eval (Fin.snoc v (y + 1))) (hy0 : ¬ φ.eval (Fin.snoc v y)) :
    ∃ s ∈ φ.lowerBounds, ((y + 1 : ℕ) : ℤ) = optVal v s.1 + s.2 := by
  induction φ with
  | tt => exact (hy0 trivial).elim
  | ff => exact hy1.elim
  | lt a b c =>
    rcases optVal_snoc_cases v b with ⟨hb0, hb⟩ | ⟨_, _, hb⟩ <;>
      rcases optVal_snoc_cases v a with ⟨_, ha⟩ | ⟨a', ha0, ha⟩
    · simp only [eval, ha, hb] at hy1 hy0; omega
    · simp only [eval, ha, hb] at hy1 hy0
      exact ⟨(a', 1 - c), by simp [lowerBounds, hb0, ha0], by dsimp; omega⟩
    · simp only [eval, ha, hb] at hy1 hy0; omega
    · simp only [eval, ha, hb] at hy1 hy0; exact (hy0 hy1).elim
  | and _ _ ih₁ ih₂ =>
    simp only [eval, not_and_or] at hy1 hy0
    rcases hy0 with h1 | h2
    · obtain ⟨s, hs, h⟩ := ih₁ hy1.1 h1; exact ⟨s, List.mem_append_left _ hs, h⟩
    · obtain ⟨s, hs, h⟩ := ih₂ hy1.2 h2; exact ⟨s, List.mem_append_right _ hs, h⟩
  | or _ _ ih₁ ih₂ =>
    simp only [eval, not_or] at hy1 hy0
    rcases hy1 with h1 | h2
    · obtain ⟨s, hs, h⟩ := ih₁ h1 hy0.1; exact ⟨s, List.mem_append_left _ hs, h⟩
    · obtain ⟨s, hs, h⟩ := ih₂ h2 hy0.2; exact ⟨s, List.mem_append_right _ hs, h⟩
private def DiffPosForm.elimExists {n : ℕ} (φ : DiffPosForm (n + 1)) : DiffPosForm n :=
  ((none, 0) :: φ.lowerBounds).foldr
    (fun s acc ↦ .or (.and (.lt none s.1 (s.2 + 1)) (φ.substLast s)) acc) .ff
private lemma DiffPosForm.eval_foldr_or {n : ℕ} {β : Type} :
    ∀ (l : List β) (f : β → DiffPosForm n) (v : Fin n → ℕ),
      (l.foldr (fun a acc ↦ DiffPosForm.or (f a) acc) .ff).eval v ↔ ∃ a ∈ l, (f a).eval v
  | [], _, _ => by simp [eval]
  | _ :: l, f, v => by
    simp only [List.foldr_cons, eval, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right (eval_foldr_or l f v)
private lemma DiffPosForm.eval_elimExists {n : ℕ} (φ : DiffPosForm (n + 1)) (v : Fin n → ℕ) :
    φ.elimExists.eval v ↔ ∃ x : ℕ, φ.eval (Fin.snoc v x) := by
  classical
  rw [elimExists, eval_foldr_or]
  constructor
  · rintro ⟨s, _, hgd, hsub⟩
    have hnn : 0 ≤ optVal v s.1 + s.2 := by
      change (0 : ℤ) < optVal v s.1 + (s.2 + 1) at hgd; omega
    exact ⟨(optVal v s.1 + s.2).toNat, (φ.eval_substLast s v hnn).mp hsub⟩
  · intro hex
    let x₀ := Nat.find hex; have hx₀ : φ.eval (Fin.snoc v x₀) := Nat.find_spec hex
    cases hx : x₀ with
    | zero =>
      refine ⟨(none, 0), List.mem_cons_self, by simp [eval, optVal], ?_⟩
      rw [φ.eval_substLast (none, 0) v (by simp [optVal])]
      simpa [optVal] using (hx ▸ hx₀ : φ.eval (Fin.snoc v 0))
    | succ y =>
      have hy1 : φ.eval (Fin.snoc v (y + 1)) := hx ▸ hx₀
      obtain ⟨s, hs, heq⟩ := φ.exists_lowerBound_nat v y hy1 (Nat.find_min hex (by omega))
      refine ⟨s, List.mem_cons_of_mem _ hs, ?_, ?_⟩
      · change (0 : ℤ) < optVal v s.1 + (s.2 + 1); omega
      · rw [φ.eval_substLast s v (by omega), show (optVal v s.1 + s.2).toNat = y + 1 by omega]
        exact hy1
private def DiffPosForm.toNatOrder {n : ℕ} : DiffPosForm n → NatOrderFormula n
  | .tt => .tt | .ff => .ff
  | .lt none none c => if 0 < c then .tt else .ff
  | .lt none (some j) c => if 0 < c then .tt else .gtConst j (-c).toNat
  | .lt (some i) none c => if c ≤ 0 then .ff else .not (.gtConst i (c - 1).toNat)
  | .lt (some i) (some j) c =>
    if c ≤ 0 then .gtAdd j i (-c).toNat else .not (.gtAdd i j (c - 1).toNat)
  | .and φ ψ => .and φ.toNatOrder ψ.toNatOrder | .or φ ψ => .or φ.toNatOrder ψ.toNatOrder
private lemma DiffPosForm.eval_toNatOrder {n : ℕ} : ∀ (φ : DiffPosForm n) (v : Fin n → ℕ),
    φ.toNatOrder.eval v ↔ φ.eval v
  | .tt, _ | .ff, _ => Iff.rfl
  | .lt a b _, _ => by
    rcases a with _ | _ <;> rcases b with _ | _ <;>
      dsimp only [toNatOrder] <;> split_ifs <;> simp [eval, optVal] <;> omega
  | .and φ ψ, v => and_congr (φ.eval_toNatOrder v) (ψ.eval_toNatOrder v)
  | .or φ ψ, v => or_congr (φ.eval_toNatOrder v) (ψ.eval_toNatOrder v)

private lemma fin_append_snoc {m n : ℕ} (v : Fin m → ℕ) (xs : Fin n → ℕ) (z : ℕ) :
    Fin.append v (Fin.snoc xs z) = Fin.snoc (Fin.append v xs) z := by
  ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd (n + 1) a = (Fin.castAdd n a).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]; refine Fin.lastCases ?_ (fun c ↦ ?_) b
    · rw [show Fin.natAdd m (Fin.last n) = Fin.last (m + n) by ext; simp]; simp
    · rw [Fin.snoc_castSucc, show Fin.natAdd m c.castSucc = (Fin.natAdd m c).castSucc by ext; simp,
        Fin.snoc_castSucc, Fin.append_right]

private def normNatSuccTerm {A : Set ℕ} {α : Type} {m n : ℕ} (e : α → Fin m) :
    natSuccOrderLang[[A]].Term (α ⊕ Fin n) → Option (Fin (m + n)) × ℤ
  | .var (Sum.inl a) => (some (Fin.castAdd n (e a)), 0)
  | .var (Sum.inr j) => (some (Fin.natAdd m j), 0)
  | .func (Sum.inl .zero) _ => (none, 0)
  | .func (Sum.inl .succ) ts => let p := normNatSuccTerm e (ts 0); (p.1, p.2 + 1)
  | .func (l := 0) (Sum.inr c) _ => (none, (c.1 : ℤ))
  | .func (l := _ + 1) (Sum.inr c) _ => PEmpty.elim c
private lemma eval_normNatSuccTerm {A : Set ℕ} {α : Type} {m n : ℕ} (e : α → Fin m)
    (t : natSuccOrderLang[[A]].Term (α ⊕ Fin n)) (v : Fin m → ℕ) (xs : Fin n → ℕ) :
    optVal (Fin.append v xs) (normNatSuccTerm e t).1 + (normNatSuccTerm e t).2 =
      ((t.realize (M := ℕ) (Sum.elim (v ∘ e) xs) : ℕ) : ℤ) := by
  induction t with
  | var x => rcases x with a | j <;> simp [normNatSuccTerm, optVal]
  | @func l f ts ih =>
    rcases f with f | c
    · cases f with
      | zero => rfl
      | succ =>
        have h0 := ih 0
        change optVal (Fin.append v xs) (normNatSuccTerm e (ts 0)).1 +
            ((normNatSuccTerm e (ts 0)).2 + 1) =
          (((ts 0).realize (M := ℕ) (Sum.elim (v ∘ e) xs) + 1 : ℕ) : ℤ)
        push_cast; linarith
    · cases l with
      | zero => simp only [normNatSuccTerm, optVal, Term.realize, zero_add]; rfl
      | succ _ => exact PEmpty.elim c
private def natSuccWithConstToDiff {A : Set ℕ} {α : Type} {m : ℕ} (e : α → Fin m) :
    ∀ {n : ℕ}, natSuccOrderLang[[A]].BoundedFormula α n → DiffPosForm (m + n)
  | _, .falsum => .ff
  | _, .equal t₁ t₂ =>
    let a := normNatSuccTerm e t₁; let b := normNatSuccTerm e t₂
    .and (DiffPosForm.lt a.1 b.1 (b.2 - a.2)).neg (DiffPosForm.lt b.1 a.1 (a.2 - b.2)).neg
  | _, @BoundedFormula.rel _ _ _ l R ts =>
    match l, R with
    | 2, Sum.inl .lt =>
      let a := normNatSuccTerm e (ts 0); let b := normNatSuccTerm e (ts 1)
      .lt a.1 b.1 (b.2 - a.2)
    | _, Sum.inr e' => Empty.elim e'
  | _, .imp φ₁ φ₂ => .or (natSuccWithConstToDiff e φ₁).neg (natSuccWithConstToDiff e φ₂)
  | _, .all φ => (natSuccWithConstToDiff e φ).neg.elimExists.neg
private lemma eval_natSuccWithConstToDiff {A : Set ℕ} {α : Type} {m : ℕ} (e : α → Fin m) :
    ∀ {n : ℕ} (φ : natSuccOrderLang[[A]].BoundedFormula α n) (v : Fin m → ℕ) (xs : Fin n → ℕ),
      (natSuccWithConstToDiff e φ).eval (Fin.append v xs) ↔ φ.Realize (v ∘ e) xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    have h1 := eval_normNatSuccTerm e t₁ v xs; have h2 := eval_normNatSuccTerm e t₂ v xs
    simp only [natSuccWithConstToDiff, DiffPosForm.eval, DiffPosForm.eval_neg,
      BoundedFormula.Realize]; omega
  | _, @BoundedFormula.rel _ _ _ l R ts, v, xs => by
    match l, R with
    | 2, Sum.inl .lt =>
      have h1 := eval_normNatSuccTerm e (ts 0) v xs
      have h2 := eval_normNatSuccTerm e (ts 1) v xs
      simp only [natSuccWithConstToDiff, DiffPosForm.eval, BoundedFormula.Realize]
      change _ ↔ Structure.RelMap (L := natSuccOrderLang[[A]]) (M := ℕ)
        ((natSuccOrderLang.lhomWithConstants A).onRelation
          (ltSymb : natSuccOrderLang.Relations 2)) _
      rw [LHom.map_onRelation,
        Language.StrictOrderedStructure.relMap_ltSymb (L := natSuccOrderLang) (M := ℕ)]; omega
    | _, Sum.inr e' => exact Empty.elim e'
  | _, .imp _ _, _, _ => by
    simp only [natSuccWithConstToDiff, DiffPosForm.eval, DiffPosForm.eval_neg,
      eval_natSuccWithConstToDiff, realize_imp, imp_iff_not_or]
  | _, .all _, _, _ => by
    simp only [natSuccWithConstToDiff, DiffPosForm.eval_neg, DiffPosForm.eval_elimExists,
      realize_all, not_exists, not_not]
    exact forall_congr' fun _ ↦ by rw [← fin_append_snoc, eval_natSuccWithConstToDiff]

/-- Effectively eliminates quantifiers from any `natSuccOrderLang.BoundedFormula (Fin m) n`,
producing an equivalent `NatOrderFormula (m + n)`. -/
def natSuccElimToNatOrder {m n : ℕ} (φ : natSuccOrderLang.BoundedFormula (Fin m) n) :
    NatOrderFormula (m + n) :=
  (natSuccWithConstToDiff id
    ((natSuccOrderLang.lhomWithConstants (∅ : Set ℕ)).onBoundedFormula φ)).toNatOrder
/-- Soundness of `natSuccElimToNatOrder` over `ℕ`. -/
@[simp] theorem eval_natSuccElimToNatOrder {m n : ℕ}
    (φ : natSuccOrderLang.BoundedFormula (Fin m) n) (v : Fin m → ℕ) (xs : Fin n → ℕ) :
    (natSuccElimToNatOrder φ).eval (Fin.append v xs) ↔ φ.Realize v xs := by
  rw [natSuccElimToNatOrder, DiffPosForm.eval_toNatOrder, eval_natSuccWithConstToDiff,
    LHom.realize_onBoundedFormula]; rfl

/-- Effective quantifier elimination on `natSuccOrderLang.BoundedFormula Empty n`, returning a
quantifier-free `natSuccOrderLang.BoundedFormula Empty n`. -/
def natSuccElimQF {n : ℕ} (φ : natSuccOrderLang.BoundedFormula Empty n) :
    natSuccOrderLang.BoundedFormula Empty n :=
  ((natSuccWithConstToDiff (A := ∅) (m := 0) Empty.elim
    ((natSuccOrderLang.lhomWithConstants (∅ : Set ℕ)).onBoundedFormula φ)).toNatOrder.reindex
    (Fin.cast (Nat.zero_add n))).toNatSuccFormula
/-- Every formula produced by `natSuccElimQF` is quantifier-free. -/
theorem isQF_natSuccElimQF {n : ℕ} (φ : natSuccOrderLang.BoundedFormula Empty n) :
    (natSuccElimQF φ).IsQF := NatOrderFormula.isQF_toNatSuccFormula _
/-- Semantic equivalence of `natSuccElimQF` over `ℕ`. -/
@[simp] theorem realize_natSuccElimQF {n : ℕ} (φ : natSuccOrderLang.BoundedFormula Empty n)
    (xs : Fin n → ℕ) : (natSuccElimQF φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim xs := by
  have hcomp : xs ∘ Fin.cast (Nat.zero_add n) = Fin.append Fin.elim0 xs := by
    ext ⟨i, hi⟩
    rw [show (⟨i, hi⟩ : Fin (0 + n)) = Fin.natAdd 0 ⟨i, by omega⟩ by ext; simp, Fin.append_right]
    simp [Fin.cast, Fin.natAdd]
  have he : (Fin.elim0 : Fin 0 → ℕ) ∘ Empty.elim = Empty.elim := Subsingleton.elim _ _
  rw [natSuccElimQF, NatOrderFormula.realize_toNatSuccFormula, NatOrderFormula.eval_reindex,
    hcomp, DiffPosForm.eval_toNatOrder, eval_natSuccWithConstToDiff, he,
    LHom.realize_onBoundedFormula]

/-- Effective quantifier elimination translating `Language.strictOrder.BoundedFormula Empty n`
into an equivalent quantifier-free `natSuccOrderLang.BoundedFormula Empty n`. -/
def strictOrderElimToNatSuccQF {n : ℕ} (φ : Language.strictOrder.BoundedFormula Empty n) :
    natSuccOrderLang.BoundedFormula Empty n :=
  natSuccElimQF (strictOrderToNatSuccLHom.onBoundedFormula φ)
/-- Every formula produced by `strictOrderElimToNatSuccQF` is quantifier-free. -/
theorem isQF_strictOrderElimToNatSuccQF {n : ℕ}
    (φ : Language.strictOrder.BoundedFormula Empty n) :
    (strictOrderElimToNatSuccQF φ).IsQF := isQF_natSuccElimQF _
/-- Semantic equivalence of `strictOrderElimToNatSuccQF` over `⟨ℕ; <⟩`. -/
@[simp] theorem realize_strictOrderElimToNatSuccQF {n : ℕ}
    (φ : Language.strictOrder.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    (strictOrderElimToNatSuccQF φ).Realize Empty.elim xs ↔
      @BoundedFormula.Realize Language.strictOrder ℕ (Language.strictOrderStructure ℕ) _ _
        φ Empty.elim xs := by
  let _ : Language.strictOrder.Structure ℕ := Language.strictOrderStructure ℕ
  rw [strictOrderElimToNatSuccQF, realize_natSuccElimQF, strictOrderToNatSuccLHom_def,
    LHom.realize_onBoundedFormula]

/-- Effective quantifier elimination translating `Language.order.BoundedFormula Empty n` into an
equivalent quantifier-free `natSuccOrderLang.BoundedFormula Empty n`. -/
def orderElimToNatSuccQF {n : ℕ} (φ : Language.order.BoundedFormula Empty n) :
    natSuccOrderLang.BoundedFormula Empty n :=
  strictOrderElimToNatSuccQF φ.orderToStrictOrder
/-- Every formula produced by `orderElimToNatSuccQF` is quantifier-free. -/
theorem isQF_orderElimToNatSuccQF {n : ℕ} (φ : Language.order.BoundedFormula Empty n) :
    (orderElimToNatSuccQF φ).IsQF := isQF_strictOrderElimToNatSuccQF _
/-- Semantic equivalence of `orderElimToNatSuccQF` over `⟨ℕ; ≤⟩`. -/
@[simp] theorem realize_orderElimToNatSuccQF {n : ℕ}
    (φ : Language.order.BoundedFormula Empty n) (xs : Fin n → ℕ) :
    (orderElimToNatSuccQF φ).Realize Empty.elim xs ↔
      @BoundedFormula.Realize Language.order ℕ (Language.orderStructure ℕ) _ _
        φ Empty.elim xs := by
  let _ : Language.order.Structure ℕ := Language.orderStructure ℕ
  let _ : Language.strictOrder.Structure ℕ := Language.strictOrderStructure ℕ
  rw [orderElimToNatSuccQF, realize_strictOrderElimToNatSuccQF,
    BoundedFormula.realize_orderToStrictOrder]

/-- **Quantifier-Elimination Definability Theorem for `⟨ℕ; <⟩`**: for any parameter set
`A : Set ℕ` and arity `n : ℕ`, a subset `S : Set (Fin n → ℕ)` is `A`-definable in
`Language.strictOrder` over `ℕ` if and only if it is definable by a quantifier-free Boolean
combination `NatOrderFormula n` of atoms `x_i = k`, `x_i > k`, `x_i = x_j + k`, and
`x_i > x_j + k` (`k : ℕ`). -/
theorem natOrder_qe_equiv {A : Set ℕ} {n : ℕ} {S : Set (Fin n → ℕ)} :
    @Set.Definable ℕ A Language.strictOrder (Language.strictOrderStructure ℕ) (Fin n) S ↔
      ∃ φ : NatOrderFormula n, S = {v | φ.eval v} := by
  let _ : Language.strictOrder.Structure ℕ := Language.strictOrderStructure ℕ
  constructor
  · rintro ⟨ψ, rfl⟩
    let ψ' : natSuccOrderLang[[A]].Formula (Fin n) :=
      ((Language.strictOrderLHom natSuccOrderLang).addConstants A).onFormula ψ
    refine ⟨(natSuccWithConstToDiff id ψ').toNatOrder, ?_⟩
    ext v
    have h0 : Fin.append v Fin.elim0 = v := by ext i; exact Fin.append_left v Fin.elim0 i
    have heval : (natSuccWithConstToDiff id ψ').eval v ↔ BoundedFormula.Realize ψ' v Fin.elim0 := by
      simpa only [h0, Function.comp_id] using eval_natSuccWithConstToDiff id ψ' v Fin.elim0
    have hreal : BoundedFormula.Realize ψ' v Fin.elim0 ↔ ψ.Realize v := by
      have h1 : ψ'.Realize v ↔ ψ.Realize v :=
        LHom.realize_onFormula ((Language.strictOrderLHom natSuccOrderLang).addConstants A) ψ
      rw [← h1, Formula.Realize]; convert Iff.rfl
    simp only [Set.mem_ofPred_eq, DiffPosForm.eval_toNatOrder]
    exact (heval.trans hreal).symm
  · rintro ⟨φ, rfl⟩
    exact ((Set.empty_definable_iff.mpr
      ⟨φ.toStrictOrderFormula, by ext v; simp [Set.mem_ofPred_eq]⟩) :
      (∅ : Set ℕ).Definable Language.strictOrder {v | φ.eval v}).mono (Set.empty_subset A)

/-- Computable Boolean decision procedure for `natSuccOrderLang` sentences over `ℕ`. -/
def decideNatSuccOrder (φ : natSuccOrderLang.Sentence) : Bool :=
  (natSuccElimToNatOrder (Formula.relabel Empty.elim φ)).evalClosed
/-- Definitional equation unfolding `decideNatSuccOrder`. -/
theorem decideNatSuccOrder_def (φ : natSuccOrderLang.Sentence) :
    decideNatSuccOrder φ = (natSuccElimToNatOrder (Formula.relabel Empty.elim φ)).evalClosed := by
  rfl
/-- **Decidability of `⟨ℕ; 0, s, <⟩`**: `decideNatSuccOrder φ = true` iff `ℕ ⊨ φ`. -/
@[simp] theorem decideNatSuccOrder_iff (φ : natSuccOrderLang.Sentence) :
    decideNatSuccOrder φ = true ↔ ℕ ⊨ φ := by
  rw [decideNatSuccOrder_def, NatOrderFormula.evalClosed_eq_true_iff,
    Subsingleton.elim Fin.elim0 (Fin.append (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℕ)),
    eval_natSuccElimToNatOrder]
  have h1 : (Formula.relabel Empty.elim φ).Realize (Fin.elim0 : Fin 0 → ℕ) ↔
      Formula.Realize φ ((Fin.elim0 : Fin 0 → ℕ) ∘ Empty.elim) := Formula.realize_relabel
  rw [Sentence.Realize]; rw [Formula.Realize] at h1; convert h1
/-- Computable `DecidablePred` for truth of `natSuccOrderLang` sentences in `ℕ`. -/
@[instance_reducible] def decidableRealizeNatSuccOrder :
    DecidablePred (fun φ : natSuccOrderLang.Sentence ↦ ℕ ⊨ φ) :=
  fun φ ↦ decidable_of_iff (decideNatSuccOrder φ = true) (decideNatSuccOrder_iff φ)

/-- Computable Boolean decision procedure for `Language.strictOrder` sentences over `ℕ`. -/
def decideStrictOrderNat (φ : Language.strictOrder.Sentence) : Bool :=
  decideNatSuccOrder (strictOrderToNatSuccLHom.onSentence φ)
/-- Definitional equation unfolding `decideStrictOrderNat`. -/
theorem decideStrictOrderNat_def (φ : Language.strictOrder.Sentence) :
    decideStrictOrderNat φ = decideNatSuccOrder (strictOrderToNatSuccLHom.onSentence φ) := by rfl
/-- **Decidability of `⟨ℕ; <⟩`**: `decideStrictOrderNat φ = true` iff `ℕ ⊨ φ`. -/
@[simp] theorem decideStrictOrderNat_iff (φ : Language.strictOrder.Sentence) :
    decideStrictOrderNat φ = true ↔
      @Sentence.Realize Language.strictOrder ℕ (Language.strictOrderStructure ℕ) φ := by
  let _ : Language.strictOrder.Structure ℕ := Language.strictOrderStructure ℕ
  rw [decideStrictOrderNat_def, decideNatSuccOrder_iff, strictOrderToNatSuccLHom_def,
    LHom.realize_onSentence]
/-- Computable `DecidablePred` for truth of `Language.strictOrder` sentences in `ℕ`. -/
@[instance_reducible] def decidableRealizeStrictOrderNat :
    DecidablePred (fun φ : Language.strictOrder.Sentence ↦
      @Sentence.Realize Language.strictOrder ℕ (Language.strictOrderStructure ℕ) φ) :=
  fun φ ↦ decidable_of_iff (decideStrictOrderNat φ = true) (decideStrictOrderNat_iff φ)

/-- Computable Boolean decision procedure for `Language.order` sentences over `ℕ`. -/
def decideOrderNat (φ : Language.order.Sentence) : Bool :=
  decideStrictOrderNat φ.orderToStrictOrder
/-- Definitional equation unfolding `decideOrderNat`. -/
theorem decideOrderNat_def (φ : Language.order.Sentence) :
    decideOrderNat φ = decideStrictOrderNat φ.orderToStrictOrder := by rfl
/-- **Decidability of `⟨ℕ; ≤⟩`**: `decideOrderNat φ = true` iff `ℕ ⊨ φ`. -/
@[simp] theorem decideOrderNat_iff (φ : Language.order.Sentence) :
    decideOrderNat φ = true ↔
      @Sentence.Realize Language.order ℕ (Language.orderStructure ℕ) φ := by
  let _ : Language.order.Structure ℕ := Language.orderStructure ℕ
  let _ : Language.strictOrder.Structure ℕ := Language.strictOrderStructure ℕ
  rw [decideOrderNat_def, decideStrictOrderNat_iff]
  change BoundedFormula.Realize φ.orderToStrictOrder _ _ ↔ BoundedFormula.Realize φ _ _
  convert BoundedFormula.realize_orderToStrictOrder (M := ℕ) φ Empty.elim Fin.elim0
/-- Computable `DecidablePred` for truth of `Language.order` sentences in `ℕ`. -/
@[instance_reducible] def decidableRealizeOrderNat :
    DecidablePred (fun φ : Language.order.Sentence ↦
      @Sentence.Realize Language.order ℕ (Language.orderStructure ℕ) φ) :=
  fun φ ↦ decidable_of_iff (decideOrderNat φ = true) (decideOrderNat_iff φ)

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

private lemma witness_pair {α : Type*} {P : α → Prop} {d : α → Bool}
    (hd : ∀ x, d x = true ↔ P x) {a b : α} (ha : P a) (hb : ¬ P b) :
    (∃ x, d x = true ∧ P x) ∧ (∃ y, d y = false ∧ ¬ P y) :=
  ⟨⟨a, (hd a).mpr ha, ha⟩, ⟨b, Bool.eq_false_iff.mpr fun h ↦ hb ((hd b).mp h), hb⟩⟩

/-- Concrete positive and negative witnesses for `decidePresburger`: `∃ x, x + x = 1 + 1` is
decided `true`, whereas `∃ x, x + x = 1` is decided `false` (no integer half of `1`). -/
theorem exists_decidable_presburger_true_and_false :
    (∃ φ : Language.presburger.Sentence, decidePresburger φ = true ∧ ℕ ⊨ φ) ∧
    (∃ ψ : Language.presburger.Sentence, decidePresburger ψ = false ∧ ¬ (ℕ ⊨ ψ)) := by
  refine witness_pair decidePresburger_iff
    (a := (∃' ((&0 + &0) =' (1 + 1)) : Language.presburger.Sentence))
    (b := (∃' ((&0 + &0) =' 1) : Language.presburger.Sentence)) ?_ ?_
  · simp only [Sentence.Realize, Formula.Realize, realize_ex, realize_bdEqual,
      Language.presburger.realize_add, Language.presburger.realize_one]; exact ⟨1, rfl⟩
  · simp only [Sentence.Realize, Formula.Realize, realize_ex, realize_bdEqual,
      Language.presburger.realize_add, Language.presburger.realize_one]; rintro ⟨x, hx⟩; omega

/-- Concrete positive and negative witnesses for `decideNatLinearSystem`: `2x = 2` is satisfiable
over `ℕ`, while `2x = 1` is unsatisfiable over `ℕ` (and `ℤ`) despite having a rational solution. -/
theorem exists_sat_and_unsat_natLinearSystem :
    (∃ cs : List (LinIneq 1), decideNatLinearSystem cs = true ∧
      ∃ v : Fin 1 → ℕ, ∀ c ∈ cs, c.holds v) ∧
    (∃ cs : List (LinIneq 1), decideNatLinearSystem cs = false ∧
      ¬ ∃ v : Fin 1 → ℕ, ∀ c ∈ cs, c.holds v) := by
  refine witness_pair decideNatLinearSystem_iff
    (a := ([⟨![2], 2⟩, ⟨![-2], -2⟩] : List (LinIneq 1)))
    (b := ([⟨![2], 1⟩, ⟨![-2], -1⟩] : List (LinIneq 1))) ?_ ?_
  · exact ⟨![1], fun c hc ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [LinIneq.holds, LinIneq.holdsInt]⟩
  · rintro ⟨v, hv⟩
    have h1 := hv ⟨![2], 1⟩ (by simp); have h2 := hv ⟨![-2], -1⟩ (by simp)
    simp only [LinIneq.holds, LinIneq.holdsInt, Fin.sum_univ_one, Matrix.cons_val_zero] at h1 h2
    omega

/-- Concrete positive and negative witnesses for `decideStrictOrderNat`: `⟨ℕ; <⟩` has a least
element (`∃ x, ∀ y, ¬(y < x)`) and has no greatest element (`¬ ∃ x, ∀ y, ¬(x < y)`). -/
theorem exists_decidable_strictOrder_nat_true_and_false :
    (∃ φ : Language.strictOrder.Sentence, decideStrictOrderNat φ = true ∧
      @Sentence.Realize Language.strictOrder ℕ (Language.strictOrderStructure ℕ) φ) ∧
    (∃ ψ : Language.strictOrder.Sentence, decideStrictOrderNat ψ = false ∧
      ¬ @Sentence.Realize Language.strictOrder ℕ (Language.strictOrderStructure ℕ) ψ) := by
  let _ : Language.strictOrder.Structure ℕ := Language.strictOrderStructure ℕ
  refine witness_pair decideStrictOrderNat_iff
    (a := (∃' ∀' ∼((&1 : Language.strictOrder.Term _).bdLt (&0)) : Language.strictOrder.Sentence))
    (b := (∃' ∀' ∼((&0 : Language.strictOrder.Term _).bdLt (&1)) : Language.strictOrder.Sentence))
    ?_ ?_
  · simp only [Sentence.Realize, Formula.Realize, realize_ex, realize_all, realize_not,
      Term.realize_bdLt]; exact ⟨0, fun y ↦ Nat.not_lt_zero y⟩
  · simp only [Sentence.Realize, Formula.Realize, realize_ex, realize_all, realize_not,
      Term.realize_bdLt]; rintro ⟨x, hx⟩; exact hx (x + 1) (Nat.lt_succ_self x)

end PaperLib.FirstOrder.Presburger
