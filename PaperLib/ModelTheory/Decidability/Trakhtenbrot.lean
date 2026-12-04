module

public import PaperLib.ModelTheory.Decidability.FiniteValidity
import PaperLib.Computability.Halting.Completeness
import PaperLib.NumberTheory.Diophantine.DPRM
import Mathlib.Tactic.Ring

/-!
# Trakhtenbrot's Theorem on Finite First-Order Validity

Non-computable enumerability and undecidability of the set of Gödel codes of finitely valid
first-order sentences in the finite purely relational arithmetic signature `arithRelLang`, proved
under standard Lean axioms via the DPRM theorem and finite initial-segment arithmetic.

## Main declarations

- `not_rePred_finitelyValidCodes_arithRelLang`: Trakhtenbrot's theorem asserting that
  `finitelyValidCodes arithRelLang` is not computably enumerable (`¬ REPred`).
- `not_computablePred_finitelyValidCodes_arithRelLang`: undecidability corollary asserting that
  `finitelyValidCodes arithRelLang` is not computable (`¬ ComputablePred`).
-/

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Polynomial Arithmetic Expressions and DPRM Reduction -/

section DiophantineReduction

private inductive ArithExpr (r : ℕ) : Type
  | zero
  | one
  | var (i : Fin r)
  | add (t₁ t₂ : ArithExpr r)
  | mul (t₁ t₂ : ArithExpr r)

private def ArithExpr.eval {r : ℕ} (v : Fin r → ℕ) : ArithExpr r → ℕ
  | .zero => 0
  | .one => 1
  | .var i => v i
  | .add t₁ t₂ => t₁.eval v + t₂.eval v
  | .mul t₁ t₂ => t₁.eval v * t₂.eval v

private def ArithExpr.bound {r : ℕ} (v : Fin r → ℕ) : ArithExpr r → ℕ
  | .zero => 0
  | .one => 1
  | .var i => v i
  | .add t₁ t₂ => max (t₁.bound v) (max (t₂.bound v) (t₁.eval v + t₂.eval v))
  | .mul t₁ t₂ => max (t₁.bound v) (max (t₂.bound v) (t₁.eval v * t₂.eval v))

private lemma ArithExpr.eval_le_bound {r : ℕ} (v : Fin r → ℕ) :
    ∀ t : ArithExpr r, t.eval v ≤ t.bound v
  | .zero => le_rfl
  | .one => le_rfl
  | .var _ => le_rfl
  | .add _ _ => le_trans (le_max_right _ _) (le_max_right _ _)
  | .mul _ _ => le_trans (le_max_right _ _) (le_max_right _ _)

private def ArithExpr.ofNat {r : ℕ} : ℕ → ArithExpr r
  | 0 => .zero
  | n + 1 => .add (ofNat n) .one

private lemma ArithExpr.eval_ofNat {r : ℕ} (v : Fin r → ℕ) (n : ℕ) :
    (ArithExpr.ofNat n : ArithExpr r).eval v = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ArithExpr.ofNat, ArithExpr.eval, ih]

private lemma exists_pos_neg_arithExpr {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ∃ posT negT : ArithExpr (m + 1), ∀ (e : ℕ) (w : Fin m → ℕ),
      MvPolynomial.eval (Sum.elim ![(e : ℤ)] (fun j ↦ (w j : ℤ))) P =
        (posT.eval (Fin.cons e w) : ℤ) - (negT.eval (Fin.cons e w) : ℤ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    cases c with
    | ofNat n =>
      exact ⟨.ofNat n, .zero, fun _ _ ↦ by simp [ArithExpr.eval_ofNat, ArithExpr.eval]⟩
    | negSucc n =>
      exact ⟨.zero, .ofNat (n + 1), fun _ _ ↦ by simp [ArithExpr.eval_ofNat, ArithExpr.eval]⟩
  | add _ _ ihp ihq =>
    obtain ⟨p₁, p₂, hp⟩ := ihp
    obtain ⟨q₁, q₂, hq⟩ := ihq
    refine ⟨.add p₁ q₁, .add p₂ q₂, fun e w ↦ ?_⟩
    simp only [map_add, hp e w, hq e w, ArithExpr.eval, Nat.cast_add]
    ring
  | mul_X _ s ih =>
    obtain ⟨p₁, p₂, hp⟩ := ih
    let idx : Fin (m + 1) := match s with
      | .inl _ => 0
      | .inr j => j.succ
    refine ⟨.mul p₁ (.var idx), .mul p₂ (.var idx), fun e w ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, hp e w, ArithExpr.eval, Nat.cast_mul]
    have hidx : (((Fin.cons e w : Fin (m + 1) → ℕ) idx : ℕ) : ℤ) =
        Sum.elim ![(e : ℤ)] (fun j ↦ (w j : ℤ)) s := by
      rcases s with i | j
      · fin_cases i; rfl
      · simp [idx]
    rw [hidx]
    ring

private lemma exists_dioph_pair_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    ∃ (m : ℕ) (posT negT : ArithExpr (m + 1)), ∀ e : ℕ,
      P e ↔ ∃ w : Fin m → ℕ, posT.eval (Fin.cons e w) = negT.eval (Fin.cons e w) := by
  have hFin : REPred (· ∈ ({v : Fin 1 → ℕ | P (v 0)} : Set (Fin 1 → ℕ))) :=
    REPred.of_manyOneReducible
      ⟨fun v : Fin 1 → ℕ ↦ v 0, (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp,
        fun _ ↦ Iff.rfl⟩ hP
  obtain ⟨m, poly, hpoly⟩ := MvPolynomial.isNatDiophantine_iff.mp
    (MvPolynomial.isNatDiophantine_of_rePred hFin)
  obtain ⟨posT, negT, hPN⟩ := exists_pos_neg_arithExpr poly
  refine ⟨m, posT, negT, fun e ↦ ?_⟩
  have h1 := hpoly ![e]
  have heq : (fun i : Fin 1 ↦ ((![e] i : ℕ) : ℤ)) = ![(e : ℤ)] := by
    ext i; fin_cases i; rfl
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, heq] at h1
  rw [h1]
  refine exists_congr fun w ↦ ?_
  rw [hPN e w, sub_eq_zero]
  exact Nat.cast_inj

end DiophantineReduction

/-! ### 2. Relational Formula Evaluation on Standard Finite Initial Segments -/

section FiniteEvaluation

private def vTerm {n : ℕ} (x : Fin n) : arithRelLang.Term (Empty ⊕ Fin n) := Term.var (Sum.inr x)

private def eqVar {n : ℕ} (x y : Fin n) : arithRelLang.BoundedFormula Empty n :=
  (vTerm x).bdEqual (vTerm y)

private def zeroF {n : ℕ} (x : Fin n) : arithRelLang.BoundedFormula Empty n :=
  BoundedFormula.rel (ArithRel.zero : arithRelLang.Relations 1) ![vTerm x]

private def leF {n : ℕ} (x y : Fin n) : arithRelLang.BoundedFormula Empty n :=
  BoundedFormula.rel (ArithRel.le : arithRelLang.Relations 2) ![vTerm x, vTerm y]

private def addF {n : ℕ} (x y z : Fin n) : arithRelLang.BoundedFormula Empty n :=
  BoundedFormula.rel (ArithRel.add : arithRelLang.Relations 3) ![vTerm x, vTerm y, vTerm z]

private def mulF {n : ℕ} (x y z : Fin n) : arithRelLang.BoundedFormula Empty n :=
  BoundedFormula.rel (ArithRel.mul : arithRelLang.Relations 3) ![vTerm x, vTerm y, vTerm z]

private def isSuccF (n : ℕ) (x y : Fin n) : arithRelLang.BoundedFormula Empty n :=
  leF x y ⊓ ∼(eqVar x y) ⊓ BoundedFormula.all
    ((leF x.castSucc (Fin.last n) ⊓ ∼(eqVar x.castSucc (Fin.last n))).imp
      (leF y.castSucc (Fin.last n)))

private lemma realize_eqVar {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x y : Fin n) (xs : Fin n → M) : (eqVar x y).Realize Empty.elim xs ↔ xs x = xs y := by
  simp [eqVar, vTerm]

private lemma realize_zeroF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x : Fin n) (xs : Fin n → M) :
    (zeroF x).Realize Empty.elim xs ↔
      Structure.RelMap (L := arithRelLang) ArithRel.zero ![xs x] := by
  dsimp only [zeroF, BoundedFormula.Realize, vTerm, Term.realize, Sum.elim_inr]
  exact iff_of_eq (congrArg (Structure.RelMap (L := arithRelLang) ArithRel.zero)
    (funext fun i ↦ by fin_cases i; rfl))

private lemma realize_leF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x y : Fin n) (xs : Fin n → M) :
    (leF x y).Realize Empty.elim xs ↔
      Structure.RelMap (L := arithRelLang) ArithRel.le ![xs x, xs y] := by
  dsimp only [leF, BoundedFormula.Realize, vTerm, Term.realize, Sum.elim_inr]
  exact iff_of_eq (congrArg (Structure.RelMap (L := arithRelLang) ArithRel.le)
    (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_addF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x y z : Fin n) (xs : Fin n → M) :
    (addF x y z).Realize Empty.elim xs ↔
      Structure.RelMap (L := arithRelLang) ArithRel.add ![xs x, xs y, xs z] := by
  dsimp only [addF, BoundedFormula.Realize, vTerm, Term.realize, Sum.elim_inr]
  exact iff_of_eq (congrArg (Structure.RelMap (L := arithRelLang) ArithRel.add)
    (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_mulF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x y z : Fin n) (xs : Fin n → M) :
    (mulF x y z).Realize Empty.elim xs ↔
      Structure.RelMap (L := arithRelLang) ArithRel.mul ![xs x, xs y, xs z] := by
  dsimp only [mulF, BoundedFormula.Realize, vTerm, Term.realize, Sum.elim_inr]
  exact iff_of_eq (congrArg (Structure.RelMap (L := arithRelLang) ArithRel.mul)
    (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_isSuccF_fin (N : ℕ) {n : ℕ} (x y : Fin n) (xs : Fin n → Fin N) :
    @BoundedFormula.Realize arithRelLang (Fin N) (finArithStructure N) Empty n
      (isSuccF n x y) Empty.elim xs ↔ (xs y).val = (xs x).val + 1 := by
  let _ := finArithStructure N
  simp only [isSuccF, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_leF, realize_eqVar,
    Fin.snoc_castSucc, Fin.snoc_last, Structure.RelMap,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨hle, hne⟩, hmin⟩
    have hlt : (xs x).val < (xs y).val := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
    have hle' := hmin ⟨(xs x).val + 1, by omega⟩ ⟨by dsimp; omega, fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    dsimp only [Fin.val_mk] at hle'
    omega
  · intro hval
    refine ⟨⟨by omega, fun h ↦ by rw [h] at hval; omega⟩, fun w ⟨hxw, hne⟩ ↦ ?_⟩
    have hlt : (xs x).val < w.val := lt_of_le_of_ne hxw (Fin.val_ne_of_ne hne)
    omega

private def evalExprF {r : ℕ} :
    (t : ArithExpr r) → {n : ℕ} → (xsIdx : Fin r → Fin n) → (outIdx : Fin n) →
      arithRelLang.BoundedFormula Empty n
  | .zero, _, _, outIdx => zeroF outIdx
  | .one, n, _, outIdx =>
    BoundedFormula.ex (zeroF (Fin.last n) ⊓ isSuccF (n + 1) (Fin.last n) outIdx.castSucc)
  | .var i, _, xsIdx, outIdx => eqVar outIdx (xsIdx i)
  | .add t₁ t₂, n, xsIdx, outIdx =>
    BoundedFormula.ex (BoundedFormula.ex (
      evalExprF t₁ (fun i ↦ (xsIdx i).castSucc.castSucc) (Fin.last n).castSucc ⊓
      evalExprF t₂ (fun i ↦ (xsIdx i).castSucc.castSucc) (Fin.last (n + 1)) ⊓
      addF (Fin.last n).castSucc (Fin.last (n + 1)) outIdx.castSucc.castSucc))
  | .mul t₁ t₂, n, xsIdx, outIdx =>
    BoundedFormula.ex (BoundedFormula.ex (
      evalExprF t₁ (fun i ↦ (xsIdx i).castSucc.castSucc) (Fin.last n).castSucc ⊓
      evalExprF t₂ (fun i ↦ (xsIdx i).castSucc.castSucc) (Fin.last (n + 1)) ⊓
      mulF (Fin.last n).castSucc (Fin.last (n + 1)) outIdx.castSucc.castSucc))

private lemma realize_evalExprF_fin (N : ℕ) {r : ℕ} :
    ∀ (t : ArithExpr r) {n : ℕ} (xsIdx : Fin r → Fin n) (outIdx : Fin n) (xs : Fin n → Fin N),
      @BoundedFormula.Realize arithRelLang (Fin N) (finArithStructure N) Empty n
        (evalExprF t xsIdx outIdx) Empty.elim xs ↔
        t.eval (fun i ↦ (xs (xsIdx i)).val) = (xs outIdx).val ∧
          t.bound (fun i ↦ (xs (xsIdx i)).val) < N
  | .zero, _, _, outIdx, xs => by
    let _ := finArithStructure N
    simp only [evalExprF, realize_zeroF, ArithExpr.eval, ArithExpr.bound,
      Structure.RelMap, Matrix.cons_val_zero]
    exact ⟨fun h ↦ ⟨h.symm, h ▸ (xs outIdx).isLt⟩, fun ⟨h, _⟩ ↦ h.symm⟩
  | .one, _, _, outIdx, xs => by
    let _ := finArithStructure N
    simp only [evalExprF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_zeroF,
      realize_isSuccF_fin, Fin.snoc_last, Fin.snoc_castSucc, ArithExpr.eval, ArithExpr.bound,
      Structure.RelMap, Matrix.cons_val_zero]
    refine ⟨fun ⟨_, hy0, hy1⟩ ↦ ⟨by omega, by have := (xs outIdx).isLt; omega⟩,
      fun ⟨h1, hlt⟩ ↦ ⟨⟨0, by omega⟩, rfl, by dsimp; omega⟩⟩
  | .var i, _, xsIdx, outIdx, xs => by
    let _ := finArithStructure N
    simp only [evalExprF, realize_eqVar, ArithExpr.eval, ArithExpr.bound]
    exact ⟨fun h ↦ ⟨congrArg Fin.val h.symm, (xs (xsIdx i)).isLt⟩,
      fun ⟨h, _⟩ ↦ Fin.ext h.symm⟩
  | .add t₁ t₂, _, xsIdx, outIdx, xs => by
    let _ := finArithStructure N
    simp only [evalExprF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_evalExprF_fin N t₁, realize_evalExprF_fin N t₂, realize_addF, Fin.snoc_castSucc,
      Fin.snoc_last, ArithExpr.eval, ArithExpr.bound, Structure.RelMap,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨⟨he1, hb1⟩, ⟨he2, hb2⟩⟩, hadd⟩
      have hlt := (xs outIdx).isLt
      simp only [Nat.max_lt]
      exact ⟨by omega, hb1, hb2, by omega⟩
    · rintro ⟨heq, hb⟩
      simp only [Nat.max_lt] at hb
      have h1 : t₁.eval (fun i ↦ (xs (xsIdx i)).val) < N :=
        lt_of_le_of_lt (t₁.eval_le_bound _) hb.1
      have h2 : t₂.eval (fun i ↦ (xs (xsIdx i)).val) < N :=
        lt_of_le_of_lt (t₂.eval_le_bound _) hb.2.1
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨⟨rfl, hb.1⟩, ⟨rfl, hb.2.1⟩⟩, heq⟩
  | .mul t₁ t₂, _, xsIdx, outIdx, xs => by
    let _ := finArithStructure N
    simp only [evalExprF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_evalExprF_fin N t₁, realize_evalExprF_fin N t₂, realize_mulF, Fin.snoc_castSucc,
      Fin.snoc_last, ArithExpr.eval, ArithExpr.bound, Structure.RelMap,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨⟨he1, hb1⟩, ⟨he2, hb2⟩⟩, hmul⟩
      have heq : t₁.eval (fun i ↦ (xs (xsIdx i)).val) *
          t₂.eval (fun i ↦ (xs (xsIdx i)).val) = (xs outIdx).val := by rw [he1, he2, hmul]
      simp only [Nat.max_lt]
      exact ⟨heq, hb1, hb2, heq ▸ (xs outIdx).isLt⟩
    · rintro ⟨heq, hb⟩
      simp only [Nat.max_lt] at hb
      have h1 : t₁.eval (fun i ↦ (xs (xsIdx i)).val) < N :=
        lt_of_le_of_lt (t₁.eval_le_bound _) hb.1
      have h2 : t₂.eval (fun i ↦ (xs (xsIdx i)).val) < N :=
        lt_of_le_of_lt (t₂.eval_le_bound _) hb.2.1
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨⟨rfl, hb.1⟩, ⟨rfl, hb.2.1⟩⟩, heq⟩

private def witnessBound {m : ℕ} (posT negT : ArithExpr (m + 1)) (e : ℕ)
    (nw : Fin m → ℕ) : ℕ :=
  max e (max ((Finset.univ : Finset (Fin m)).sup nw)
    (max (posT.bound (Fin.cons e nw)) (negT.bound (Fin.cons e nw))))

private def witnessFormula {m : ℕ} (posT negT : ArithExpr (m + 1)) :
    arithRelLang.BoundedFormula Empty (m + 2) :=
  let xsIdx : Fin (m + 1) → Fin (m + 2) :=
    Fin.cons (Fin.last (m + 1)) (fun i ↦ ⟨i.1, by omega⟩)
  let outIdx : Fin (m + 2) := ⟨m, by omega⟩
  evalExprF posT xsIdx outIdx ⊓ evalExprF negT xsIdx outIdx

private lemma realize_witnessFormula_fin (N : ℕ) {m : ℕ} (posT negT : ArithExpr (m + 1))
    (xs : Fin (m + 2) → Fin N) :
    @BoundedFormula.Realize arithRelLang (Fin N) (finArithStructure N) Empty (m + 2)
      (witnessFormula posT negT) Empty.elim xs ↔
      let v : Fin (m + 1) → ℕ :=
        Fin.cons (xs (Fin.last (m + 1))).val (fun i : Fin m ↦ (xs ⟨i.1, by omega⟩).val)
      posT.eval v = (xs ⟨m, by omega⟩).val ∧ posT.bound v < N ∧
        negT.eval v = (xs ⟨m, by omega⟩).val ∧ negT.bound v < N := by
  let _ := finArithStructure N
  have hcons : (fun i : Fin (m + 1) ↦ (xs ((Fin.cons (Fin.last (m + 1))
      (fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin (m + 2))) : Fin (m + 1) → Fin (m + 2)) i)).val) =
      Fin.cons (xs (Fin.last (m + 1))).val (fun j : Fin m ↦ (xs ⟨j.1, by omega⟩).val) := by
    ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [witnessFormula, BoundedFormula.realize_inf, realize_evalExprF_fin, realize_evalExprF_fin,
    hcons]
  dsimp only
  tauto

private def satBody {m : ℕ} (posT negT : ArithExpr (m + 1)) (e : ℕ) :
    arithRelLang.BoundedFormula Empty (m + 2 + e) :=
  zeroF ⟨m + 1 + e, by omega⟩ ⊓
    ((List.finRange e).map fun i : Fin e ↦
      isSuccF (m + 2 + e) ⟨m + 1 + (i.1 + 1), by omega⟩ ⟨m + 1 + i.1, by omega⟩).foldr
      (· ⊓ ·) ⊤ ⊓
    (witnessFormula posT negT).liftAt e (m + 2)

private def satSent {m : ℕ} (posT negT : ArithExpr (m + 1)) (e : ℕ) : arithRelLang.Sentence :=
  segAxiomsSent ⊓ (satBody posT negT e).exs

private lemma realize_satBody_fin (N : ℕ) {m : ℕ} (posT negT : ArithExpr (m + 1)) (e : ℕ) :
    @FirstOrder.Language.Sentence.Realize arithRelLang (Fin N) (finArithStructure N)
      (satBody posT negT e).exs ↔
      ∃ nw : Fin m → ℕ, posT.eval (Fin.cons e nw) = negT.eval (Fin.cons e nw) ∧
        witnessBound posT negT e nw < N := by
  let _ := finArithStructure N
  rw [FirstOrder.Language.Sentence.Realize, Subsingleton.elim (default : Empty → Fin N) Empty.elim,
    BoundedFormula.realize_exs]
  constructor
  · rintro ⟨xs, hxs⟩
    simp only [satBody, BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf,
      List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, realize_zeroF, realize_isSuccF_fin,
      Structure.RelMap, Matrix.cons_val_zero] at hxs
    obtain ⟨⟨hz0, hsucc⟩, hwit⟩ := hxs
    have hval : ∀ k : ℕ, (hk : k ≤ e) → (xs ⟨m + 1 + (e - k), by omega⟩).val = k := by
      intro k; induction k with
      | zero =>
        intro _
        have h0 : (⟨m + 1 + (e - 0), by omega⟩ : Fin (m + 2 + e)) = ⟨m + 1 + e, by omega⟩ :=
          Fin.ext (by dsimp)
        rw [h0]; exact hz0
      | succ k ih =>
        intro hk
        have hstep := hsucc ⟨e - (k + 1), by omega⟩
        have h1 : (⟨m + 1 + (e - (k + 1) + 1), by omega⟩ : Fin (m + 2 + e)) =
            ⟨m + 1 + (e - k), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, ih (Nat.le_of_succ_le hk)] at hstep
        exact hstep
    have he_val : (xs ⟨m + 1, by omega⟩).val = e := by
      have he := hval e le_rfl
      have he_idx : (⟨m + 1 + (e - e), by omega⟩ : Fin (m + 2 + e)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [he_idx] at he
    rw [BoundedFormula.realize_liftAt (le_rfl : m + 2 ≤ m + 2)] at hwit
    have hcast : (fun i : Fin (m + 2) ↦
        if i.1 < m + 2 then Fin.castAdd e i else Fin.addNat i e) = Fin.castAdd e := by
      ext i; simp [i.isLt]
    rw [hcast, realize_witnessFormula_fin] at hwit
    dsimp only [Function.comp_apply] at hwit
    have hlast : (xs (Fin.castAdd e (Fin.last (m + 1)))).val = e := by
      have hidx : Fin.castAdd e (Fin.last (m + 1)) = (⟨m + 1, by omega⟩ : Fin (m + 2 + e)) :=
        Fin.ext rfl
      rw [hidx, he_val]
    rw [hlast] at hwit
    let nw : Fin m → ℕ := fun i ↦ (xs ⟨i.1, by omega⟩).val
    refine ⟨nw, hwit.1.trans hwit.2.2.1.symm, ?_⟩
    have hN_pos : 0 < N := Nat.zero_lt_of_lt (xs ⟨m, by omega⟩).isLt
    simp only [witnessBound, Nat.max_lt, Finset.sup_lt_iff hN_pos, Finset.mem_univ,
      forall_true_left]
    exact ⟨he_val ▸ (xs ⟨m + 1, by omega⟩).isLt, fun i ↦ (xs ⟨i.1, by omega⟩).isLt,
      hwit.2.1, hwit.2.2.2⟩
  · rintro ⟨nw, heq, hB⟩
    simp only [witnessBound, Nat.max_lt] at hB
    obtain ⟨he_lt, hw_sup, hpos_lt, hneg_lt⟩ := hB
    have hN_pos : 0 < N := Nat.zero_lt_of_lt he_lt
    rw [Finset.sup_lt_iff hN_pos] at hw_sup
    let out : ℕ := posT.eval (Fin.cons e nw)
    have hout_lt : out < N := lt_of_le_of_lt (posT.eval_le_bound _) hpos_lt
    let xs : Fin (m + 2 + e) → Fin N := fun j ↦
      if h1 : j.1 < m then ⟨nw ⟨j.1, h1⟩, hw_sup _ (Finset.mem_univ _)⟩
      else if h2 : j.1 = m then ⟨out, hout_lt⟩
      else ⟨e - (j.1 - (m + 1)), by omega⟩
    refine ⟨xs, ?_⟩
    simp only [satBody, BoundedFormula.realize_inf, BoundedFormula.realize_foldr_inf,
      List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, realize_zeroF, realize_isSuccF_fin,
      Structure.RelMap, Matrix.cons_val_zero]
    refine ⟨⟨?_, fun i ↦ ?_⟩, ?_⟩
    · simp [xs, show ¬ (m + 1 + e < m) by omega, show ¬ (m + 1 + e = m) by omega]
    · simp [xs, show ¬ (m + 1 + i.1 < m) by omega, show ¬ (m + 1 + i.1 = m) by omega,
        show ¬ (m + 1 + (i.1 + 1) < m) by omega, show ¬ (m + 1 + (i.1 + 1) = m) by omega]
      omega
    · rw [BoundedFormula.realize_liftAt (le_rfl : m + 2 ≤ m + 2)]
      have hcast : (fun i : Fin (m + 2) ↦
          if i.1 < m + 2 then Fin.castAdd e i else Fin.addNat i e) = Fin.castAdd e := by
        ext i; simp [i.isLt]
      rw [hcast, realize_witnessFormula_fin]
      dsimp only [Function.comp_apply]
      have hlast : (xs (Fin.castAdd e (Fin.last (m + 1)))).val = e := by
        simp [xs, show ¬ (m + 1 < m) by omega]
      have hw_eq : (fun i : Fin m ↦ (xs (Fin.castAdd e ⟨i.1, by omega⟩)).val) = nw := by
        ext i; simp [xs, i.isLt]
      have hout_eq : (xs (Fin.castAdd e ⟨m, by omega⟩)).val = out := by simp [xs]
      rw [hlast, hw_eq, hout_eq]
      exact ⟨rfl, hpos_lt, heq.symm, hneg_lt⟩

private lemma dioph_iff_not_finitelyValid {m : ℕ} (posT negT : ArithExpr (m + 1)) (e : ℕ) :
    (∃ nw : Fin m → ℕ, posT.eval (Fin.cons e nw) = negT.eval (Fin.cons e nw)) ↔
      ¬ FinitelyValid arithRelLang (∼(satSent posT negT e)) := by
  constructor
  · rintro ⟨nw, heq⟩ hfv
    set B := witnessBound posT negT e nw
    let _ := finArithStructure (B + 1)
    have hbody : Fin (B + 1) ⊨ (satBody posT negT e).exs :=
      (realize_satBody_fin (B + 1) posT negT e).mpr ⟨nw, heq, Nat.lt_succ_self B⟩
    have hsat : Fin (B + 1) ⊨ satSent posT negT e := by
      rw [satSent, FirstOrder.Language.Sentence.realize_inf]
      exact ⟨finArithStructure_models_segAxiomsSent B, hbody⟩
    exact (hfv (Fin (B + 1))) hsat
  · intro hnot
    rw [finitelyValid_iff] at hnot
    push Not at hnot
    obtain ⟨D, hne, hfin, hstr, hfals⟩ := hnot
    rw [FirstOrder.Language.Sentence.realize_not, Classical.not_not, satSent,
      FirstOrder.Language.Sentence.realize_inf] at hfals
    obtain ⟨hD, hbody⟩ := hfals
    obtain ⟨φ, hzero, hle, hadd, hmul⟩ := exists_equiv_fin_of_models_segAxiomsSent D hD
    let _ := finArithStructure (Nat.card D)
    let iso : @FirstOrder.Language.Equiv arithRelLang (Fin (Nat.card D)) D
        (finArithStructure (Nat.card D)) hstr :=
      { toEquiv := φ
        map_fun' := fun {_} f _ ↦ f.elim
        map_rel' := fun {_} r xs ↦ by
          cases r with
          | zero =>
            have h0 : φ.toFun ∘ xs = ![φ (xs 0)] := funext fun i ↦ by fin_cases i; rfl
            rw [h0, hzero (φ (xs 0)), φ.injective.eq_iff, Fin.ext_iff]
            rfl
          | le =>
            have h0 : φ.toFun ∘ xs = ![φ (xs 0), φ (xs 1)] :=
              funext fun i ↦ by fin_cases i <;> rfl
            rw [h0, hle (xs 0) (xs 1)]
            rfl
          | add =>
            have h0 : φ.toFun ∘ xs = ![φ (xs 0), φ (xs 1), φ (xs 2)] :=
              funext fun i ↦ by fin_cases i <;> rfl
            rw [h0, hadd (xs 0) (xs 1) (xs 2)]
            rfl
          | mul =>
            have h0 : φ.toFun ∘ xs = ![φ (xs 0), φ (xs 1), φ (xs 2)] :=
              funext fun i ↦ by fin_cases i <;> rfl
            rw [h0, hmul (xs 0) (xs 1) (xs 2)]
            rfl }
    have hfinBody : @FirstOrder.Language.Sentence.Realize arithRelLang (Fin (Nat.card D))
        (finArithStructure (Nat.card D)) (satBody posT negT e).exs :=
      (@FirstOrder.Language.StrongHomClass.realize_sentence arithRelLang (Fin (Nat.card D)) D
        (finArithStructure (Nat.card D)) hstr _ _ _ iso (satBody posT negT e).exs).mpr hbody
    obtain ⟨nw, heq, _⟩ := (realize_satBody_fin (Nat.card D) posT negT e).mp hfinBody
    exact ⟨nw, heq⟩

end FiniteEvaluation

/-! ### 3. Primitive Recursive Gödel Coding of Reduction Sentences -/

section ComputableCoding

private lemma primrec_list_ofFn {α : Type*} [Primcodable α] :
    ∀ {l : ℕ} {h : Fin l → α → ℕ}, (∀ i, Primrec (h i)) →
      Primrec fun a ↦ List.ofFn fun i : Fin l ↦ h i a
  | 0, _, _ => (Primrec.const []).of_eq fun _ ↦ rfl
  | _ + 1, h, hh => (Primrec.list_cons.comp (hh 0)
      (primrec_list_ofFn (h := fun i ↦ h i.succ) fun i ↦ hh i.succ)).of_eq
      fun _ ↦ by simp [List.ofFn_succ]

private lemma encode_sumInr_fin {k : ℕ} (j : Fin k) :
    Encodable.encode (Sum.inr j : Empty ⊕ Fin k) = 2 * j.1 + 1 := by
  change Nat.bit true j.1 = 2 * j.1 + 1
  simp [Nat.bit]

private lemma primrec_encodeTerm_liftAt {k : ℕ} (m₀ : ℕ)
    (t : arithRelLang.Term (Empty ⊕ Fin k)) :
    Primrec fun e : ℕ ↦ FirstOrder.Language.encodeTerm (t.liftAt e m₀) := by
  induction t with
  | var x =>
    rcases x with a | i
    · exact a.elim
    · by_cases hi : i.1 < m₀
      · refine (Primrec.const (FirstOrder.Language.varCode (2 * i.1 + 1))).of_eq fun e ↦ ?_
        simp only [Term.liftAt, Term.relabel, Sum.map_inr,
          FirstOrder.Language.encodeTerm_var, encode_sumInr_fin, hi, ↓reduceIte, Fin.val_castAdd]
      · refine (FirstOrder.Language.primrec_varCode.comp
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_add.comp (Primrec.const i.1) Primrec.id)))).of_eq fun e ↦ ?_
        simp only [Term.liftAt, Term.relabel, Sum.map_inr, FirstOrder.Language.encodeTerm_var,
          encode_sumInr_fin, hi, ↓reduceIte, Fin.val_addNat, id_eq, Nat.succ_eq_add_one]
  | func f _ => exact f.elim

private lemma primrec_encode_liftAt :
    ∀ {k : ℕ} (m₀ : ℕ) (φ : arithRelLang.BoundedFormula Empty k),
      Primrec fun e : ℕ ↦ FirstOrder.Language.encodeBoundedFormula (φ.liftAt e m₀)
  | _, _, .falsum => Primrec.const FirstOrder.Language.falsumCode
  | _, m₀, .equal t₁ t₂ =>
    FirstOrder.Language.primrec₂_equalCode.comp
      (primrec_encodeTerm_liftAt m₀ t₁) (primrec_encodeTerm_liftAt m₀ t₂)
  | _, m₀, .rel (l := l) R ts =>
    (FirstOrder.Language.primrec_relCode.comp
      ((Primrec.const (l, FirstOrder.Language.ComputableLanguage.encodeRel R)).pair
        (Primrec.encode.comp
          (primrec_list_ofFn fun i ↦ primrec_encodeTerm_liftAt m₀ (ts i))))).of_eq fun e ↦ by
      change relCode l (ComputableLanguage.encodeRel R)
          (Encodable.encode (List.ofFn fun i ↦ encodeTerm ((ts i).liftAt e m₀))) =
        encodeBoundedFormula (BoundedFormula.rel R fun i ↦ (ts i).liftAt e m₀)
      rw [FirstOrder.Language.encodeBoundedFormula_rel]
  | _, m₀, .imp φ₁ φ₂ =>
    FirstOrder.Language.primrec₂_impCode.comp
      (primrec_encode_liftAt m₀ φ₁) (primrec_encode_liftAt m₀ φ₂)
  | _, m₀, .all φ =>
    (FirstOrder.Language.primrec_allCode.comp (primrec_encode_liftAt m₀ φ)).of_eq fun e ↦ by
      change allCode (encodeBoundedFormula (φ.liftAt e m₀)) =
        encodeBoundedFormula ((BoundedFormula.castLE _ (φ.liftAt e m₀)).all)
      rw [FirstOrder.Language.encodeBoundedFormula_all,
        FirstOrder.Language.encodeBoundedFormula_castLE]

private noncomputable def varC (k : ℕ) : ℕ := FirstOrder.Language.varCode (2 * k + 1)

private noncomputable def eqC (a b : ℕ) : ℕ := FirstOrder.Language.equalCode (varC a) (varC b)

private noncomputable def leC (a b : ℕ) : ℕ :=
  FirstOrder.Language.relCode 2
    (FirstOrder.Language.ComputableLanguage.encodeRel (L := arithRelLang) ArithRel.le)
    (Encodable.encode [varC a, varC b])

private noncomputable def isSuccC (n a b : ℕ) : ℕ :=
  FirstOrder.Language.andCode
    (FirstOrder.Language.andCode (leC a b) (FirstOrder.Language.negCode (eqC a b)))
    (FirstOrder.Language.allCode
      (FirstOrder.Language.impCode
        (FirstOrder.Language.andCode (leC a n) (FirstOrder.Language.negCode (eqC a n)))
        (leC b n)))

private lemma primrec_varC : Primrec varC :=
  FirstOrder.Language.primrec_varCode.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

private lemma primrec₂_eqC : Primrec₂ eqC :=
  FirstOrder.Language.primrec₂_equalCode.comp
    (primrec_varC.comp Primrec.fst) (primrec_varC.comp Primrec.snd)

private lemma primrec₂_leC : Primrec₂ leC :=
  (FirstOrder.Language.primrec_relCode.comp
    ((Primrec.const (2,
        FirstOrder.Language.ComputableLanguage.encodeRel (L := arithRelLang) ArithRel.le)).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp (primrec_varC.comp Primrec.fst)
          (Primrec.list_cons.comp (primrec_varC.comp Primrec.snd) (Primrec.const [])))))).of_eq
    fun _ ↦ rfl

private lemma primrec_isSuccC {α : Type*} [Primcodable α] {gn ga gb : α → ℕ}
    (hn : Primrec gn) (ha : Primrec ga) (hb : Primrec gb) :
    Primrec fun x ↦ isSuccC (gn x) (ga x) (gb x) :=
  FirstOrder.Language.primrec₂_andCode.comp
    (FirstOrder.Language.primrec₂_andCode.comp (primrec₂_leC.comp ha hb)
      (FirstOrder.Language.primrec_negCode.comp (primrec₂_eqC.comp ha hb)))
    (FirstOrder.Language.primrec_allCode.comp
      (FirstOrder.Language.primrec₂_impCode.comp
        (FirstOrder.Language.primrec₂_andCode.comp (primrec₂_leC.comp ha hn)
          (FirstOrder.Language.primrec_negCode.comp (primrec₂_eqC.comp ha hn)))
        (primrec₂_leC.comp hb hn)))

private lemma encodeBoundedFormula_foldr_inf {L : FirstOrder.Language.{0, 0}}
    [FirstOrder.Language.ComputableLanguage L] {n : ℕ} (l : List (L.BoundedFormula Empty n)) :
    FirstOrder.Language.encodeBoundedFormula (l.foldr (· ⊓ ·) ⊤) =
      (l.map FirstOrder.Language.encodeBoundedFormula).foldr FirstOrder.Language.andCode
        FirstOrder.Language.topCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldr_cons, List.map_cons, FirstOrder.Language.encodeBoundedFormula_inf, ih]

private lemma encodeBoundedFormula_exs {L : FirstOrder.Language.{0, 0}}
    [FirstOrder.Language.ComputableLanguage L] {α : Type*} [Encodable α] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      FirstOrder.Language.encodeBoundedFormula φ.exs =
        FirstOrder.Language.exCode^[n] (FirstOrder.Language.encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [BoundedFormula.exs, encodeBoundedFormula_exs φ.ex,
      FirstOrder.Language.encodeBoundedFormula_ex, Function.iterate_succ_apply]

private lemma primrec_encodeSentence_not_satSent {m : ℕ}
    (posT negT : ArithExpr (m + 1)) :
    Primrec fun e : ℕ ↦ FirstOrder.Language.encodeSentence (∼(satSent posT negT e)) := by
  let cZero : ℕ → ℕ := fun e ↦
    FirstOrder.Language.relCode 1
      (FirstOrder.Language.ComputableLanguage.encodeRel (L := arithRelLang) ArithRel.zero)
      (Encodable.encode [varC (m + 1 + e)])
  let stepC : ℕ → ℕ → ℕ := fun e i ↦ isSuccC (m + 2 + e) (m + 1 + (i + 1)) (m + 1 + i)
  have heq : ∀ e : ℕ, FirstOrder.Language.encodeSentence (∼(satSent posT negT e)) =
      FirstOrder.Language.negCode
        (FirstOrder.Language.andCode
          (FirstOrder.Language.encodeSentence segAxiomsSent)
          (FirstOrder.Language.exCode^[m + 2 + e]
            (FirstOrder.Language.andCode
              (FirstOrder.Language.andCode (cZero e)
                (((List.range e).map (stepC e)).foldr FirstOrder.Language.andCode
                  FirstOrder.Language.topCode))
              (FirstOrder.Language.encodeBoundedFormula
                ((witnessFormula posT negT).liftAt e (m + 2)))))) := fun e ↦ by
    rw [FirstOrder.Language.encodeSentence_def, FirstOrder.Language.encodeFormula_def,
      satSent, FirstOrder.Language.encodeBoundedFormula_not,
      FirstOrder.Language.encodeBoundedFormula_inf, encodeBoundedFormula_exs,
      ← FirstOrder.Language.encodeFormula_def segAxiomsSent,
      ← FirstOrder.Language.encodeSentence_def segAxiomsSent]
    refine congrArg FirstOrder.Language.negCode
      (congrArg (FirstOrder.Language.andCode (FirstOrder.Language.encodeSentence segAxiomsSent))
        (congrArg (FirstOrder.Language.exCode^[m + 2 + e]) ?_))
    rw [satBody, FirstOrder.Language.encodeBoundedFormula_inf,
      FirstOrder.Language.encodeBoundedFormula_inf, encodeBoundedFormula_foldr_inf]
    refine congrArg (fun x ↦ FirstOrder.Language.andCode x
      (FirstOrder.Language.encodeBoundedFormula ((witnessFormula posT negT).liftAt e (m + 2)))) ?_
    refine congrArg₂ FirstOrder.Language.andCode ?_ ?_
    · refine (FirstOrder.Language.encodeBoundedFormula_rel (L := arithRelLang)
        (R := (ArithRel.zero : arithRelLang.Relations 1))
        (ts := ![vTerm ⟨m + 1 + e, by omega⟩])).trans ?_
      simp only [cZero, varC, vTerm, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
        List.ofFn_zero, FirstOrder.Language.encodeTerm_var, encode_sumInr_fin]
    · have hfr : (List.finRange e).map Fin.val = List.range e :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [List.map_map, ← hfr, List.map_map]
      congr 1
  have hp_zero : Primrec cZero :=
    (FirstOrder.Language.primrec_relCode.comp
      ((Primrec.const (1,
          FirstOrder.Language.ComputableLanguage.encodeRel (L := arithRelLang) ArithRel.zero)).pair
        (Primrec.encode.comp
          (Primrec.list_cons.comp
            (primrec_varC.comp (Primrec.nat_add.comp (Primrec.const (m + 1)) Primrec.id))
            (Primrec.const []))))).of_eq fun _ ↦ rfl
  have hp_step : Primrec₂ stepC :=
    (primrec_isSuccC (α := ℕ × ℕ)
      (Primrec.nat_add.comp (Primrec.const (m + 2)) Primrec.fst)
      (Primrec.nat_add.comp (Primrec.const (m + 1)) (Primrec.succ.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.const (m + 1)) Primrec.snd)).to₂
  have hp_chain : Primrec fun e ↦
      ((List.range e).map (stepC e)).foldr FirstOrder.Language.andCode
        FirstOrder.Language.topCode :=
    Primrec.list_foldr (Primrec.list_map Primrec.list_range hp_step)
      (Primrec.const FirstOrder.Language.topCode)
      (FirstOrder.Language.primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂
  have hp_body : Primrec fun e ↦
      FirstOrder.Language.andCode
        (FirstOrder.Language.andCode (cZero e)
          (((List.range e).map (stepC e)).foldr FirstOrder.Language.andCode
            FirstOrder.Language.topCode))
        (FirstOrder.Language.encodeBoundedFormula
          ((witnessFormula posT negT).liftAt e (m + 2))) :=
    FirstOrder.Language.primrec₂_andCode.comp
      (FirstOrder.Language.primrec₂_andCode.comp hp_zero hp_chain)
      (primrec_encode_liftAt (m + 2) (witnessFormula posT negT))
  have hp_exs : Primrec fun e ↦
      FirstOrder.Language.exCode^[m + 2 + e]
        (FirstOrder.Language.andCode
          (FirstOrder.Language.andCode (cZero e)
            (((List.range e).map (stepC e)).foldr FirstOrder.Language.andCode
              FirstOrder.Language.topCode))
          (FirstOrder.Language.encodeBoundedFormula
            ((witnessFormula posT negT).liftAt e (m + 2)))) :=
    Primrec.nat_iterate (Primrec.nat_add.comp (Primrec.const (m + 2)) Primrec.id) hp_body
      (FirstOrder.Language.primrec_exCode.comp Primrec.snd).to₂
  exact (FirstOrder.Language.primrec_negCode.comp
    (FirstOrder.Language.primrec₂_andCode.comp
      (Primrec.const (FirstOrder.Language.encodeSentence segAxiomsSent)) hp_exs)).of_eq
    fun e ↦ (heq e).symm

end ComputableCoding

/-! ### 4. Trakhtenbrot's Theorem -/

section Trakhtenbrot

/-- **Trakhtenbrot's Theorem**: the set of Gödel codes of finitely valid first-order sentences in
the finite purely relational arithmetic signature `arithRelLang` is not computably enumerable. -/
public theorem not_rePred_finitelyValidCodes_arithRelLang :
    ¬ REPred (finitelyValidCodes arithRelLang) := by
  obtain ⟨m, posT, negT, hdiag⟩ :=
    exists_dioph_pair_of_rePred Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred
  have hred : (fun e : ℕ ↦ e ∉ Nat.Partrec.diagonalHaltingSet) ≤₀
      finitelyValidCodes arithRelLang := by
    refine ⟨fun e ↦ FirstOrder.Language.encodeSentence (∼(satSent posT negT e)),
      (primrec_encodeSentence_not_satSent posT negT).to_comp, fun e ↦ ?_⟩
    rw [finitelyValidCodes_encodeSentence_iff]
    exact (not_congr ((hdiag e).trans (dioph_iff_not_finitelyValid posT negT e))).trans not_not
  exact fun hre ↦
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not
      (REPred.of_manyOneReducible hred hre)

/-- **Undecidability of Finite Validity**: the set of Gödel codes of finitely valid first-order
sentences in `arithRelLang` is not computable. -/
public theorem not_computablePred_finitelyValidCodes_arithRelLang :
    ¬ ComputablePred (finitelyValidCodes arithRelLang) :=
  fun hcomp ↦ not_rePred_finitelyValidCodes_arithRelLang hcomp.to_re

end Trakhtenbrot

end FirstOrder.Language
