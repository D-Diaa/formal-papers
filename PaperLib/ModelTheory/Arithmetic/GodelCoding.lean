module

public import PaperLib.ModelTheory.Arithmetic.PeanoTheory
public import Mathlib.Computability.RE
public import Mathlib.Logic.Godel.GodelBetaFunction

import PaperLib.Computability.Primrec.NormalForm

/-!
# Gödel Numbering, Quine–Tarski Substitution, and $\Sigma_1$-Representability in Arithmetic

This module develops closure of the ordered $\Delta_0 / \Sigma_1 / \Pi_1$ hierarchy under
simultaneous bound-variable substitution `BoundedFormula.substBound`, introduces Quine–Tarski
numeral substitution `FirstOrder.Arithmetic.substNumeral`, defines an explicit, total, injective
Gödel numbering on `FirstOrder.Language.arithmetic` terms and bounded formulas via Cantor pairing
`Nat.pair`, proves that numeral encoding and diagonal substitution are primitive recursive, and
establishes $\Sigma_1$-representability of all primitive recursive functions `Primrec` and all
computably enumerable predicates `REPred` on `ℕ` in `FirstOrder.Language.arithmetic` via Gödel's
$\beta$-function (`Nat.beta` / `Nat.unbeta`).

## Main declarations

- `FirstOrder.Language.BoundedFormula.IsOrderDelta0.substBound`,
  `FirstOrder.Language.BoundedFormula.IsOrderSigma1.substBound`,
  `FirstOrder.Language.BoundedFormula.IsOrderPi1.substBound`: closure of ordered $\Delta_0$,
  $\Sigma_1$, and $\Pi_1$ formulas under simultaneous term substitution for bound variables.
- `FirstOrder.Arithmetic.substNumeral`, `FirstOrder.Arithmetic.substNumeral_def`,
  `FirstOrder.Arithmetic.realize_substNumeral_iff`,
  `FirstOrder.Arithmetic.realize_substNumeral_nat_iff`,
  `FirstOrder.Arithmetic.isOrderSigma1_substNumeral`: Quine–Tarski numeral substitution
  $\exists x_0\,(x_0 = \overline{n} \wedge \varphi(x_0))$, its realization over compatible
  arithmetic structures and `ℕ`, and $\Sigma_1$-closure.
- `FirstOrder.Arithmetic.encodeTerm`, `FirstOrder.Arithmetic.encodeTerm_injective`,
  `FirstOrder.Arithmetic.encodeBoundedFormula`,
  `FirstOrder.Arithmetic.encodeBoundedFormula_injective`,
  `FirstOrder.Arithmetic.encodeSentence`, `FirstOrder.Arithmetic.encodeSentence_injective`,
  `FirstOrder.Arithmetic.encodeFormula1`, `FirstOrder.Arithmetic.encodeFormula1_injective`,
  `FirstOrder.Arithmetic.encodeNumeral`, `FirstOrder.Arithmetic.subCode`,
  `FirstOrder.Arithmetic.diagSub`, `FirstOrder.Arithmetic.primrec_encodeNumeral`,
  `FirstOrder.Arithmetic.primrec₂_subCode`, `FirstOrder.Arithmetic.primrec_diagSub`,
  `FirstOrder.Arithmetic.subCode_encodeFormula1`,
  `FirstOrder.Arithmetic.diagSub_encodeFormula1`: explicit injective Gödel coding on
  `Language.arithmetic` and primitive-recursive diagonal substitution.
- `FirstOrder.Arithmetic.pairFormula`, `FirstOrder.Arithmetic.isOrderDelta0_pairFormula`,
  `FirstOrder.Arithmetic.realize_pairFormula_iff`, `FirstOrder.Arithmetic.betaFormula`,
  `FirstOrder.Arithmetic.isOrderDelta0_betaFormula`,
  `FirstOrder.Arithmetic.realize_betaFormula_iff`,
  `FirstOrder.Arithmetic.exists_isOrderSigma1_graph_of_natPrimrec`,
  `FirstOrder.Arithmetic.exists_isOrderSigma1_graph_of_primrec`,
  `FirstOrder.Arithmetic.exists_isOrderSigma1_of_rePred`: $\Delta_0$-definability of Cantor
  pairing and Gödel's $\beta$-function, and $\Sigma_1$-representability of all `Primrec`
  functions and `REPred` predicates on `ℕ`.
-/

@[expose] public section

namespace FirstOrder.Language.BoundedFormula

/-! ### 1. Closure of the Ordered Hierarchy under `substBound` -/

section SubstBoundHierarchy

variable {L : Language} {α : Type*}

private lemma substBound_falsum {n m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (falsum : L.BoundedFormula α n).substBound σ = falsum := rfl

private lemma substBound_equal {n m : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (equal t₁ t₂).substBound σ =
      equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma substBound_rel {n m l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (rel R ts).substBound σ =
      rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma substBound_imp {n m : ℕ} (φ₁ φ₂ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ₁.imp φ₂).substBound σ = (φ₁.substBound σ).imp (φ₂.substBound σ) := rfl

private lemma substBound_all {n m : ℕ} (φ : L.BoundedFormula α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    φ.all.substBound σ =
      (φ.substBound (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last m))))).all := rfl

private lemma substBound_not {n m : ℕ} (φ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    φ.not.substBound σ = (φ.substBound σ).not := rfl

private lemma substBound_inf {n m : ℕ} (φ₁ φ₂ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ₁ ⊓ φ₂).substBound σ = φ₁.substBound σ ⊓ φ₂.substBound σ := rfl

private lemma substBound_sup {n m : ℕ} (φ₁ φ₂ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ₁ ⊔ φ₂).substBound σ = φ₁.substBound σ ⊔ φ₂.substBound σ := rfl

private lemma substBound_ex {n m : ℕ} (φ : L.BoundedFormula α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    φ.ex.substBound σ =
      (φ.substBound (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last m))))).ex := rfl

private lemma isAtomic_substBound {n m : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsAtomic) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (φ.substBound σ).IsAtomic := by
  cases hφ with
  | equal t₁ t₂ => exact .equal _ _
  | rel R ts => exact .rel _ _

private lemma term_relabel_castSucc_subst {n m : ℕ} (t : L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (t.relabel (Sum.map id Fin.castSucc)).subst
        (Sum.elim (Term.var ∘ Sum.inl)
          (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
            (Term.var (.inr (Fin.last m))))) =
      (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)).relabel (Sum.map id Fin.castSucc) := by
  induction t with
  | var x =>
    rcases x with a | i
    · rfl
    · simp
  | func f ts ih =>
    simp only [Term.relabel, Term.subst]
    congr 1
    exact funext ih

private lemma substBound_term_le [L.IsOrdered] {n m : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (t₁.le t₂).substBound σ =
      (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ)).le
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  change (rel leSymb ![t₁, t₂]).substBound σ = rel leSymb ![_, _]
  rw [substBound_rel]
  exact congrArg (rel leSymb) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma substBound_bdAllLe [L.IsOrdered] {n m : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (bdAllLe t φ).substBound σ =
      bdAllLe (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBound (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))) := by
  rw [bdAllLe_def, bdAllLe_def, substBound_all, substBound_imp, substBound_term_le,
    term_relabel_castSucc_subst]
  simp [Term.subst]

private lemma substBound_bdExLe [L.IsOrdered] {n m : ℕ} (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (bdExLe t φ).substBound σ =
      bdExLe (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBound (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))) := by
  rw [bdExLe_def, bdExLe_def, substBound_ex, substBound_inf, substBound_term_le,
    term_relabel_castSucc_subst]
  simp [Term.subst]

/-- `IsOrderDelta0` is preserved under simultaneous bound-variable term substitution
`BoundedFormula.substBound`. -/
theorem IsOrderDelta0.substBound [L.IsOrdered] {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsOrderDelta0) :
    ∀ {m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)), (φ.substBound σ).IsOrderDelta0 := by
  induction hφ with
  | falsum => exact fun _ ↦ .falsum
  | of_isAtomic ha => exact fun σ ↦ (isAtomic_substBound ha σ).isOrderDelta0
  | imp _ _ ih₁ ih₂ => exact fun σ ↦ (ih₁ σ).imp (ih₂ σ)
  | bdAllLe t _ ih => exact fun σ ↦ (substBound_bdAllLe t _ σ).symm ▸ .bdAllLe _ (ih _)
  | bdExLe t _ ih => exact fun σ ↦ (substBound_bdExLe t _ σ).symm ▸ .bdExLe _ (ih _)

/-- `IsOrderSigma1` is preserved under simultaneous bound-variable term substitution
`BoundedFormula.substBound`. -/
theorem IsOrderSigma1.substBound [L.IsOrdered] {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsOrderSigma1) :
    ∀ {m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)), (φ.substBound σ).IsOrderSigma1 := by
  induction hφ with
  | of_isOrderDelta0 h => exact fun σ ↦ (h.substBound σ).isOrderSigma1
  | inf _ _ ih₁ ih₂ => exact fun σ ↦ (ih₁ σ).inf (ih₂ σ)
  | sup _ _ ih₁ ih₂ => exact fun σ ↦ (ih₁ σ).sup (ih₂ σ)
  | bdAllLe t _ ih => exact fun σ ↦ (substBound_bdAllLe t _ σ).symm ▸ .bdAllLe _ (ih _)
  | bdExLe t _ ih => exact fun σ ↦ (substBound_bdExLe t _ σ).symm ▸ .bdExLe _ (ih _)
  | ex _ ih => exact fun σ ↦ (substBound_ex _ σ).symm ▸ (ih _).ex

/-- `IsOrderPi1` is preserved under simultaneous bound-variable term substitution
`BoundedFormula.substBound`. -/
theorem IsOrderPi1.substBound [L.IsOrdered] {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsOrderPi1) :
    ∀ {m : ℕ} (σ : Fin n → L.Term (α ⊕ Fin m)), (φ.substBound σ).IsOrderPi1 := by
  induction hφ with
  | of_isOrderDelta0 h => exact fun σ ↦ (h.substBound σ).isOrderPi1
  | inf _ _ ih₁ ih₂ => exact fun σ ↦ (ih₁ σ).inf (ih₂ σ)
  | sup _ _ ih₁ ih₂ => exact fun σ ↦ (ih₁ σ).sup (ih₂ σ)
  | bdAllLe t _ ih => exact fun σ ↦ (substBound_bdAllLe t _ σ).symm ▸ .bdAllLe _ (ih _)
  | bdExLe t _ ih => exact fun σ ↦ (substBound_bdExLe t _ σ).symm ▸ .bdExLe _ (ih _)
  | all _ ih => exact fun σ ↦ (substBound_all _ σ).symm ▸ (ih _).all

end SubstBoundHierarchy

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 2. Quine–Tarski Numeral Substitution -/

/-- Quine–Tarski numeral substitution: given a unary bounded formula `φ` in
`Language.arithmetic` and a natural number `n`, forms the sentence
$\exists x_0\,(x_0 = \overline{n} \wedge \varphi(x_0))$. -/
def substNumeral (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    Language.arithmetic.Sentence :=
  ∃' ((Term.var (Sum.inr (0 : Fin 1))).bdEqual
    (n : Language.arithmetic.Term (Empty ⊕ Fin 1)) ⊓ φ)

/-- Definitional equation unfolding `substNumeral`. -/
theorem substNumeral_def (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    substNumeral φ n =
      (∃' ((Term.var (Sum.inr (0 : Fin 1))).bdEqual
        (n : Language.arithmetic.Term (Empty ⊕ Fin 1)) ⊓ φ)) := rfl

private lemma eq_emptyElim {M : Type*} (v : Empty → M) : v = Empty.elim :=
  funext fun e ↦ e.elim

private lemma fin_snoc_default {M : Type*} (a : M) :
    Fin.snoc (default : Fin 0 → M) a = ![a] := by
  ext i
  fin_cases i
  rfl

/-- Realization of `substNumeral φ n` in any compatible `AddMonoidWithOne` arithmetic structure
`M` agrees with realizing `φ` at the standard numeral `(n : M)`. -/
@[simp, grind =]
theorem realize_substNumeral_iff {M : Type*} [AddMonoidWithOne M] [Mul M] [LE M]
    [CompatibleArithmetic M] (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    (substNumeral φ n).Realize M ↔ φ.Realize Empty.elim ![(n : M)] := by
  simp only [substNumeral, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    realize_natCast, fin_snoc_default, eq_emptyElim (default : Empty → M)]
  exact ⟨fun ⟨a, ha, hφ⟩ ↦ ha ▸ hφ, fun hφ ↦ ⟨(n : M), rfl, hφ⟩⟩

/-- Realization of `substNumeral φ n` in `ℕ` agrees with realizing `φ` at `![n]`. -/
theorem realize_substNumeral_nat_iff (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    (ℕ ⊨ substNumeral φ n) ↔ φ.Realize Empty.elim ![n] := by
  simp

/-- Quine–Tarski numeral substitution preserves `IsOrderSigma1`. -/
theorem isOrderSigma1_substNumeral {φ : Language.arithmetic.BoundedFormula Empty 1}
    (hφ : φ.IsOrderSigma1) (n : ℕ) :
    (substNumeral φ n).IsOrderSigma1 :=
  ((BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1.inf hφ).ex

/-! ### 3. Explicit Injective Gödel Coding on `Language.arithmetic` -/

/-- Explicit Cantor-pairing Gödel numbering of terms in `Language.arithmetic` with `k` bound
variables (and no free variables). -/
def encodeTerm {k : ℕ} : Language.arithmetic.Term (Empty ⊕ Fin k) → ℕ
  | .var (.inl e) => e.elim
  | .var (.inr i) => Nat.pair 0 i.val
  | .func (.inl .zero) _ => Nat.pair 1 0
  | .func (.inl .one) _ => Nat.pair 2 0
  | .func (.inl .add) ts => Nat.pair 3 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
  | .func (.inl .mul) ts => Nat.pair 4 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
  | .func (.inr f) _ => f.elim

/-- Encoding of a bound variable term `&i`. -/
@[simp, grind =]
theorem encodeTerm_var {k : ℕ} (i : Fin k) :
    encodeTerm (Term.var (Sum.inr i) : Language.arithmetic.Term (Empty ⊕ Fin k)) =
      Nat.pair 0 i.val := rfl

/-- Encoding of the zero constant term `0`. -/
@[simp, grind =]
theorem encodeTerm_zero {k : ℕ} :
    encodeTerm (0 : Language.arithmetic.Term (Empty ⊕ Fin k)) = Nat.pair 1 0 := rfl

/-- Encoding of the unit constant term `1`. -/
@[simp, grind =]
theorem encodeTerm_one {k : ℕ} :
    encodeTerm (1 : Language.arithmetic.Term (Empty ⊕ Fin k)) = Nat.pair 2 0 := rfl

/-- Encoding of a sum term `t₁ + t₂`. -/
@[simp, grind =]
theorem encodeTerm_add {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    encodeTerm (t₁ + t₂) = Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) := rfl

/-- Encoding of a product term `t₁ * t₂`. -/
@[simp, grind =]
theorem encodeTerm_mul {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    encodeTerm (t₁ * t₂) = Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) := rfl

/-- `encodeTerm` is injective on `Language.arithmetic.Term (Empty ⊕ Fin k)` for every `k`. -/
theorem encodeTerm_injective {k : ℕ} :
    Function.Injective (encodeTerm (k := k)) := by
  intro t₁
  induction t₁ with
  | var x₁ =>
    rcases x₁ with e | i
    · exact e.elim
    · intro t₂ h
      cases t₂ with
      | var x₂ =>
        rcases x₂ with e | j
        · exact e.elim
        · simp only [encodeTerm, Nat.pair_eq_pair, true_and] at h
          exact congrArg (Term.var ∘ Sum.inr) (Fin.ext h)
      | func f₂ ts₂ =>
        rcases f₂ with f₂ | f₂
        · cases f₂ <;> simp [encodeTerm] at h
        · exact f₂.elim
  | func f₁ ts₁ ih =>
    rcases f₁ with f₁ | f₁
    · cases f₁ with
      | zero =>
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | j
          · exact e.elim
          · simp [encodeTerm] at h
        | func f₂ ts₂ =>
          rcases f₂ with f₂ | f₂
          · cases f₂ with
            | zero => exact congrArg _ (funext fun i ↦ i.elim0)
            | one | add | mul => simp [encodeTerm] at h
          · exact f₂.elim
      | one =>
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | j
          · exact e.elim
          · simp [encodeTerm] at h
        | func f₂ ts₂ =>
          rcases f₂ with f₂ | f₂
          · cases f₂ with
            | one => exact congrArg _ (funext fun i ↦ i.elim0)
            | zero | add | mul => simp [encodeTerm] at h
          · exact f₂.elim
      | add =>
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | j
          · exact e.elim
          · simp [encodeTerm] at h
        | func f₂ ts₂ =>
          rcases f₂ with f₂ | f₂
          · cases f₂ with
            | add =>
              simp only [encodeTerm, Nat.pair_eq_pair, true_and] at h
              exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨ih 0 h.1, ih 1 h.2⟩))
            | zero | one | mul => simp [encodeTerm] at h
          · exact f₂.elim
      | mul =>
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | j
          · exact e.elim
          · simp [encodeTerm] at h
        | func f₂ ts₂ =>
          rcases f₂ with f₂ | f₂
          · cases f₂ with
            | mul =>
              simp only [encodeTerm, Nat.pair_eq_pair, true_and] at h
              exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨ih 0 h.1, ih 1 h.2⟩))
            | zero | one | add => simp [encodeTerm] at h
          · exact f₂.elim
    · exact f₁.elim

/-- Explicit Cantor-pairing Gödel numbering of bounded formulas in `Language.arithmetic` with
`k` bound variables (and no free variables). -/
def encodeBoundedFormula : ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))
  | _, .rel (.inl r) _ => r.elim
  | _, .rel (.inr .le) ts => Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
  | _, .imp φ₁ φ₂ => Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂))
  | _, .all φ => Nat.pair 4 (encodeBoundedFormula φ)

/-- Encoding of `⊥` (`BoundedFormula.falsum`). -/
@[simp, grind =]
theorem encodeBoundedFormula_bot {k : ℕ} :
    encodeBoundedFormula (⊥ : Language.arithmetic.BoundedFormula Empty k) = Nat.pair 0 0 := rfl

/-- Encoding of an equality atom `t₁ =' t₂`. -/
@[simp, grind =]
theorem encodeBoundedFormula_equal {k : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (t₁.bdEqual t₂) =
      Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) := rfl

/-- Encoding of an order atom `t₁ ≤ t₂`. -/
@[simp, grind =]
theorem encodeBoundedFormula_le {k : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (t₁.le t₂) =
      Nat.pair 2 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) := rfl

/-- Encoding of an implication `φ₁ ⟹ φ₂`. -/
@[simp, grind =]
theorem encodeBoundedFormula_imp {k : ℕ}
    (φ₁ φ₂ : Language.arithmetic.BoundedFormula Empty k) :
    encodeBoundedFormula (φ₁.imp φ₂) =
      Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)) := rfl

/-- Encoding of a universal quantification `∀' φ`. -/
@[simp, grind =]
theorem encodeBoundedFormula_all {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    encodeBoundedFormula φ.all = Nat.pair 4 (encodeBoundedFormula φ) := rfl

/-- `encodeBoundedFormula` is injective on `Language.arithmetic.BoundedFormula Empty k` for
every `k`. -/
theorem encodeBoundedFormula_injective {k : ℕ} :
    Function.Injective (encodeBoundedFormula (k := k)) := by
  intro φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ h
    cases φ₂ with
    | falsum => rfl
    | equal | imp | all => simp [encodeBoundedFormula] at h
    | rel R₂ ts₂ =>
      rcases R₂ with r₂ | r₂
      · exact r₂.elim
      · cases r₂; simp [encodeBoundedFormula] at h
  | equal t₁ t₂ =>
    intro φ₂ h
    cases φ₂ with
    | equal s₁ s₂ =>
      simp only [encodeBoundedFormula, Nat.pair_eq_pair, true_and] at h
      rw [encodeTerm_injective h.1, encodeTerm_injective h.2]
    | falsum | imp | all => simp [encodeBoundedFormula] at h
    | rel R₂ ts₂ =>
      rcases R₂ with r₂ | r₂
      · exact r₂.elim
      · cases r₂; simp [encodeBoundedFormula] at h
  | rel R₁ ts₁ =>
    rcases R₁ with r₁ | r₁
    · exact r₁.elim
    · cases r₁
      intro φ₂ h
      cases φ₂ with
      | rel R₂ ts₂ =>
        rcases R₂ with r₂ | r₂
        · exact r₂.elim
        · cases r₂
          simp only [encodeBoundedFormula, Nat.pair_eq_pair, true_and] at h
          exact congrArg _ (funext (Fin.forall_fin_two.mpr
            ⟨encodeTerm_injective h.1, encodeTerm_injective h.2⟩))
      | falsum | equal | imp | all => simp [encodeBoundedFormula] at h
  | imp φ₁ ψ₁ ih₁ ih₂ =>
    intro φ₂ h
    cases φ₂ with
    | imp φ₂ ψ₂ =>
      simp only [encodeBoundedFormula, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ h.1, ih₂ h.2]
    | falsum | equal | all => simp [encodeBoundedFormula] at h
    | rel R₂ ts₂ =>
      rcases R₂ with r₂ | r₂
      · exact r₂.elim
      · cases r₂; simp [encodeBoundedFormula] at h
  | all φ₁ ih =>
    intro φ₂ h
    cases φ₂ with
    | all φ₂ =>
      simp only [encodeBoundedFormula, Nat.pair_eq_pair, true_and] at h
      rw [ih h]
    | falsum | equal | imp => simp [encodeBoundedFormula] at h
    | rel R₂ ts₂ =>
      rcases R₂ with r₂ | r₂
      · exact r₂.elim
      · cases r₂; simp [encodeBoundedFormula] at h

/-- Gödel numbering of `Language.arithmetic`-sentences. -/
def encodeSentence : Language.arithmetic.Sentence → ℕ :=
  encodeBoundedFormula

/-- Definitional equation unfolding `encodeSentence`. -/
theorem encodeSentence_def (σ : Language.arithmetic.Sentence) :
    encodeSentence σ = encodeBoundedFormula σ := rfl

/-- `encodeSentence` is injective on `Language.arithmetic.Sentence`. -/
theorem encodeSentence_injective : Function.Injective encodeSentence :=
  encodeBoundedFormula_injective

/-- Gödel numbering of unary bounded formulas `Language.arithmetic.BoundedFormula Empty 1`. -/
def encodeFormula1 : Language.arithmetic.BoundedFormula Empty 1 → ℕ :=
  encodeBoundedFormula

/-- Definitional equation unfolding `encodeFormula1`. -/
theorem encodeFormula1_def (φ : Language.arithmetic.BoundedFormula Empty 1) :
    encodeFormula1 φ = encodeBoundedFormula φ := rfl

/-- `encodeFormula1` is injective on `Language.arithmetic.BoundedFormula Empty 1`. -/
theorem encodeFormula1_injective : Function.Injective encodeFormula1 :=
  encodeBoundedFormula_injective

/-- Gödel code of the standard unary numeral `(n : Language.arithmetic.Term (Empty ⊕ Fin 1))`. -/
def encodeNumeral (n : ℕ) : ℕ :=
  encodeTerm (n : Language.arithmetic.Term (Empty ⊕ Fin 1))

/-- Definitional equation unfolding `encodeNumeral`. -/
theorem encodeNumeral_def (n : ℕ) :
    encodeNumeral n = encodeTerm (n : Language.arithmetic.Term (Empty ⊕ Fin 1)) := rfl

/-- Code of the zero numeral `0`. -/
@[simp, grind =]
theorem encodeNumeral_zero : encodeNumeral 0 = Nat.pair 1 0 := rfl

/-- Recursive code equation for the successor numeral `n + 1`. -/
@[simp, grind =]
theorem encodeNumeral_succ (n : ℕ) :
    encodeNumeral (n + 1) = Nat.pair 3 (Nat.pair (encodeNumeral n) (Nat.pair 2 0)) := rfl

/-- Primitive recursiveness of `encodeNumeral`. -/
theorem primrec_encodeNumeral : Primrec encodeNumeral := by
  have hrec : Primrec (Nat.rec (Nat.pair 1 0)
      fun _ ih ↦ Nat.pair 3 (Nat.pair ih (Nat.pair 2 0))) :=
    Primrec.nat_rec₁ (Nat.pair 1 0)
      (Primrec₂.comp Primrec₂.natPair (Primrec.const 3)
        (Primrec₂.comp Primrec₂.natPair Primrec.snd (Primrec.const (Nat.pair 2 0))))
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Code-level Quine–Tarski numeral substitution: sends a formula code `c` and natural number `n`
to the Gödel code of $\exists x_0\,(x_0 = \overline{n} \wedge \varphi(x_0))$. -/
def subCode (c n : ℕ) : ℕ :=
  let eqCode := Nat.pair 1 (Nat.pair (Nat.pair 0 0) (encodeNumeral n))
  let notC := Nat.pair 3 (Nat.pair c (Nat.pair 0 0))
  let infCode := Nat.pair 3 (Nat.pair (Nat.pair 3 (Nat.pair eqCode notC)) (Nat.pair 0 0))
  let notInf := Nat.pair 3 (Nat.pair infCode (Nat.pair 0 0))
  Nat.pair 3 (Nat.pair (Nat.pair 4 notInf) (Nat.pair 0 0))

/-- Definitional equation unfolding `subCode`. -/
theorem subCode_def (c n : ℕ) :
    subCode c n =
      (let eqCode := Nat.pair 1 (Nat.pair (Nat.pair 0 0) (encodeNumeral n))
       let notC := Nat.pair 3 (Nat.pair c (Nat.pair 0 0))
       let infCode := Nat.pair 3 (Nat.pair (Nat.pair 3 (Nat.pair eqCode notC)) (Nat.pair 0 0))
       let notInf := Nat.pair 3 (Nat.pair infCode (Nat.pair 0 0))
       Nat.pair 3 (Nat.pair (Nat.pair 4 notInf) (Nat.pair 0 0))) := rfl

/-- Diagonal substitution function `diagSub c = subCode c c`, sending the code of a unary formula
$\varphi$ to the code of `substNumeral φ (encodeFormula1 φ)`. -/
def diagSub (c : ℕ) : ℕ :=
  subCode c c

/-- Definitional equation unfolding `diagSub`. -/
theorem diagSub_def (c : ℕ) : diagSub c = subCode c c := rfl

/-- `subCode` is a binary primitive recursive function. -/
theorem primrec₂_subCode : Primrec₂ subCode := by
  have hNot : Primrec fun x : ℕ ↦ Nat.pair 3 (Nat.pair x (Nat.pair 0 0)) :=
    Primrec₂.comp Primrec₂.natPair (Primrec.const 3)
      (Primrec₂.comp Primrec₂.natPair Primrec.id (Primrec.const (Nat.pair 0 0)))
  have hEq : Primrec fun p : ℕ × ℕ ↦
      Nat.pair 1 (Nat.pair (Nat.pair 0 0) (encodeNumeral p.2)) :=
    Primrec₂.comp Primrec₂.natPair (Primrec.const 1)
      (Primrec₂.comp Primrec₂.natPair (Primrec.const (Nat.pair 0 0))
        (primrec_encodeNumeral.comp Primrec.snd))
  have hInf : Primrec fun p : ℕ × ℕ ↦
      Nat.pair 3 (Nat.pair (Nat.pair 3
        (Nat.pair (Nat.pair 1 (Nat.pair (Nat.pair 0 0) (encodeNumeral p.2)))
          (Nat.pair 3 (Nat.pair p.1 (Nat.pair 0 0))))) (Nat.pair 0 0)) :=
    hNot.comp (Primrec₂.comp Primrec₂.natPair (Primrec.const 3)
      (Primrec₂.comp Primrec₂.natPair hEq (hNot.comp Primrec.fst)))
  exact hNot.comp (Primrec₂.comp Primrec₂.natPair (Primrec.const 4) (hNot.comp hInf))

/-- Diagonal substitution `diagSub` is primitive recursive. -/
theorem primrec_diagSub : Primrec diagSub :=
  primrec₂_subCode.comp Primrec.id Primrec.id

/-- Code-level numeral substitution agrees identically with `encodeSentence (substNumeral φ n)`. -/
@[simp, grind =]
theorem subCode_encodeFormula1 (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    subCode (encodeFormula1 φ) n = encodeSentence (substNumeral φ n) := rfl

/-- Code-level diagonal substitution agrees identically with
`encodeSentence (substNumeral φ (encodeFormula1 φ))`. -/
@[simp, grind =]
theorem diagSub_encodeFormula1 (φ : Language.arithmetic.BoundedFormula Empty 1) :
    diagSub (encodeFormula1 φ) = encodeSentence (substNumeral φ (encodeFormula1 φ)) := rfl

/-! ### 4. $\Delta_0$-Definability of Pairing and $\beta$, and $\Sigma_1$-Representability -/

private lemma realize_bvar {n : ℕ} (xs : Fin n → ℕ) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma isOrderDelta0_term_le {k : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.le t₂).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0

private lemma isOrderDelta0_term_lt {k : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.lt t₂).IsOrderDelta0 :=
  (isOrderDelta0_term_le t₁ t₂).inf (isOrderDelta0_term_le t₂ t₁).not

private lemma isOrderDelta0_bdEqual {k : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.bdEqual t₂).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.equal t₁ t₂).isOrderDelta0

/-- Ordered $\Delta_0$-formula in 3 bound variables (`&0 = a`, `&1 = b`, `&2 = p`) defining the
graph of Cantor's pairing function `Nat.pair a b = p`. -/
def pairFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  (Term.lt (L := Language.arithmetic) (&0) (&1) ⊓ (&2 =' (&1 * &1 + &0))) ⊔
    (Term.le (L := Language.arithmetic) (&1) (&0) ⊓ (&2 =' (&0 * &0 + &0 + &1)))

/-- Definitional equation unfolding `pairFormula`. -/
theorem pairFormula_def :
    pairFormula =
      ((Term.lt (L := Language.arithmetic) (&0) (&1) ⊓ (&2 =' (&1 * &1 + &0))) ⊔
        (Term.le (L := Language.arithmetic) (&1) (&0) ⊓ (&2 =' (&0 * &0 + &0 + &1)))) := rfl

/-- `pairFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_pairFormula : pairFormula.IsOrderDelta0 :=
  ((isOrderDelta0_term_lt _ _).inf (isOrderDelta0_bdEqual _ _)).sup
    ((isOrderDelta0_term_le _ _).inf (isOrderDelta0_bdEqual _ _))

/-- Over `ℕ`, `pairFormula` defines the exact graph `Nat.pair a b = p`. -/
@[simp, grind =]
theorem realize_pairFormula_iff (a b p : ℕ) :
    pairFormula.Realize Empty.elim ![a, b, p] ↔ Nat.pair a b = p := by
  simp only [pairFormula, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    Term.realize_lt, Term.realize_le, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
    realize_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.pair]
  split_ifs with h
  · constructor
    · rintro (⟨_, hp⟩ | ⟨hle, _⟩)
      · exact hp.symm
      · omega
    · intro hp
      exact Or.inl ⟨h, hp.symm⟩
  · constructor
    · rintro (⟨hlt, _⟩ | ⟨_, hp⟩)
      · exact (h hlt).elim
      · exact hp.symm
    · intro hp
      exact Or.inr ⟨Nat.le_of_not_lt h, hp.symm⟩

/-- Ordered $\Delta_0$-formula in 3 bound variables (`&0 = c`, `&1 = i`, `&2 = r`) defining the
graph of Gödel's $\beta$-function `Nat.beta c i = r`. -/
def betaFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&0)
    (bdExLe (&0)
      (pairFormula.substBound ![&3, &4, &0] ⊓
        Term.lt (L := Language.arithmetic) (&2) ((&1 + 1) * &4 + 1) ⊓
        bdExLe (&3) (&3 =' (&5 * ((&1 + 1) * &4 + 1) + &2))))

/-- Definitional equation unfolding `betaFormula`. -/
theorem betaFormula_def :
    betaFormula =
      bdExLe (&0)
        (bdExLe (&0)
          (pairFormula.substBound ![&3, &4, &0] ⊓
            Term.lt (L := Language.arithmetic) (&2) ((&1 + 1) * &4 + 1) ⊓
            bdExLe (&3) (&3 =' (&5 * ((&1 + 1) * &4 + 1) + &2)))) := rfl

/-- `betaFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_betaFormula : betaFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _
    (((isOrderDelta0_pairFormula.substBound _).inf (isOrderDelta0_term_lt _ _)).inf
      (.bdExLe _ (isOrderDelta0_bdEqual _ _))))

private lemma realize_subst2 {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k
  fin_cases k <;> rfl

private lemma realize_subst3 {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k
  fin_cases k <;> rfl

/-- Over `ℕ`, `betaFormula` defines the exact graph `Nat.beta c i = r`. -/
@[simp, grind =]
theorem realize_betaFormula_iff (c i r : ℕ) :
    betaFormula.Realize Empty.elim ![c, i, r] ↔ Nat.beta c i = r := by
  simp only [betaFormula, realize_bdExLe, BoundedFormula.realize_inf, realize_subst3,
    realize_pairFormula_iff, Term.realize_lt, BoundedFormula.realize_bdEqual, realize_add,
    realize_mul, realize_one, realize_bvar]
  constructor
  · rintro ⟨a, _, b, _, ⟨hpair, hrlt⟩, q, _, hdiv⟩
    change Nat.pair a b = c at hpair
    change r < (i + 1) * b + 1 at hrlt
    change a = q * ((i + 1) * b + 1) + r at hdiv
    have hunp : c.unpair = (a, b) := by rw [← hpair, Nat.unpair_pair]
    rw [Nat.beta, hunp, hdiv, Nat.mul_add_mod', Nat.mod_eq_of_lt hrlt]
  · intro hbeta
    refine ⟨c.unpair.1, Nat.unpair_left_le c, c.unpair.2, Nat.unpair_right_le c, ?_, ?_⟩
    · refine ⟨Nat.pair_unpair c, ?_⟩
      change r < (i + 1) * c.unpair.2 + 1
      rw [← hbeta, Nat.beta]
      exact Nat.mod_lt _ (Nat.succ_pos _)
    · refine ⟨c.unpair.1 / ((i + 1) * c.unpair.2 + 1), Nat.div_le_self _ _, ?_⟩
      change c.unpair.1 =
        (c.unpair.1 / ((i + 1) * c.unpair.2 + 1)) * ((i + 1) * c.unpair.2 + 1) + r
      rw [← hbeta, Nat.beta, Nat.mul_comm, Nat.div_add_mod]

private lemma exists_isOrderSigma1_graph_prec {f g : ℕ → ℕ}
    {φf φg : Language.arithmetic.BoundedFormula Empty 2}
    (hφf_s1 : φf.IsOrderSigma1) (hφf : ∀ x y : ℕ, φf.Realize Empty.elim ![x, y] ↔ f x = y)
    (hφg_s1 : φg.IsOrderSigma1) (hφg : ∀ x y : ℕ, φg.Realize Empty.elim ![x, y] ↔ g x = y) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2, φ.IsOrderSigma1 ∧
      ∀ p y : ℕ, φ.Realize Empty.elim ![p, y] ↔
        Nat.unpaired (fun z n ↦ n.rec (f z) fun k ih ↦ g (Nat.pair z (Nat.pair k ih))) p = y := by
  let stepBody : Language.arithmetic.BoundedFormula Empty 6 :=
    ∃' ∃' ∃' ∃'
      (betaFormula.substBound ![&4, &5, &6] ⊓
        pairFormula.substBound ![&5, &6, &7] ⊓
        pairFormula.substBound ![&2, &7, &8] ⊓
        φg.substBound ![&8, &9] ⊓
        betaFormula.substBound ![&4, &5 + 1, &9])
  let φ : Language.arithmetic.BoundedFormula Empty 2 :=
    bdExLe (&0)
      (bdExLe (&0)
        (pairFormula.substBound ![&2, &3, &0] ⊓
          ∃' ((∃' (φf.substBound ![&2, &5] ⊓ betaFormula.substBound ![&4, 0, &5])) ⊓
            bdAllLe (&3) (Term.le (L := Language.arithmetic) (&3) (&5) ⊔ stepBody) ⊓
            betaFormula.substBound ![&4, &3, &1])))
  have hstep_s1 : stepBody.IsOrderSigma1 :=
    (((((isOrderDelta0_betaFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (hφg_s1.substBound _)).inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex.ex.ex.ex
  have hφ_s1 : φ.IsOrderSigma1 :=
    .bdExLe _ (.bdExLe _
      ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
        ((((hφf_s1.substBound _).inf
          (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex.inf
          (.bdAllLe _ ((isOrderDelta0_term_le _ _).isOrderSigma1.sup hstep_s1))).inf
          (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex))
  refine ⟨φ, hφ_s1, fun p y ↦ ?_⟩
  let F : ℕ → ℕ → ℕ := fun z n ↦ n.rec (f z) fun k ih ↦ g (Nat.pair z (Nat.pair k ih))
  have hF0 : ∀ z, F z 0 = f z := fun _ ↦ rfl
  have hFs : ∀ z k, F z (k + 1) = g (Nat.pair z (Nat.pair k (F z k))) := fun _ _ ↦ rfl
  change φ.Realize Empty.elim ![p, y] ↔ F p.unpair.1 p.unpair.2 = y
  have hstep_real : ∀ z n c i : ℕ,
      stepBody.Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![p, y] z) n) c) i) ↔
        Nat.beta c (i + 1) = g (Nat.pair z (Nat.pair i (Nat.beta c i))) := by
    intro z n c i
    simp only [stepBody, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst3,
      realize_subst2, realize_betaFormula_iff, realize_pairFormula_iff, hφg, realize_add,
      realize_one, realize_bvar]
    constructor
    · rintro ⟨prev, inner, arg, next, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
      change Nat.beta c i = prev at h1
      change Nat.pair i prev = inner at h2
      change Nat.pair z inner = arg at h3
      change g arg = next at h4
      change Nat.beta c (i + 1) = next at h5
      rw [h5, ← h4, ← h3, ← h2, ← h1]
    · intro h
      refine ⟨Nat.beta c i, Nat.pair i (Nat.beta c i),
        Nat.pair z (Nat.pair i (Nat.beta c i)), Nat.beta c (i + 1),
        ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h.symm⟩, rfl⟩⟩
  simp only [φ, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bdAllLe, BoundedFormula.realize_sup, Term.realize_le, realize_subst3, realize_subst2,
    realize_pairFormula_iff, realize_betaFormula_iff, hφf, realize_zero, realize_bvar]
  constructor
  · rintro ⟨z, _, n, _, hpair, c, ⟨⟨v₀, hv₀, hb0⟩, hstep⟩, hbn⟩
    change Nat.pair z n = p at hpair
    change f z = v₀ at hv₀
    change Nat.beta c 0 = v₀ at hb0
    change Nat.beta c n = y at hbn
    have hunp : p.unpair = (z, n) := by rw [← hpair, Nat.unpair_pair]
    rw [hunp]
    have hrec : ∀ k ≤ n, Nat.beta c k = F z k := by
      intro k
      induction k with
      | zero => intro _; rw [hb0, ← hv₀, hF0]
      | succ k ih =>
        intro hk
        have hlt : k < n := hk
        have hki := hstep k (Nat.le_of_lt hlt)
        rcases hki with hge | hst
        · change n ≤ k at hge
          omega
        · rw [hstep_real] at hst
          rw [hst, ih (Nat.le_of_lt hlt), hFs]
    exact (hrec n le_rfl).symm.trans hbn
  · intro hFy
    set z := p.unpair.1
    set n := p.unpair.2
    let l : List ℕ := List.ofFn fun k : Fin (n + 1) ↦ F z k.val
    let c := Nat.unbeta l
    have hbeta_l : ∀ k (hk : k ≤ n), Nat.beta c k = F z k := by
      intro k hk
      have hlen : k < l.length := by simp [l]; omega
      have h := Nat.beta_unbeta_coe l ⟨k, hlen⟩
      change Nat.beta c k = l[k] at h
      rw [h]
      exact List.getElem_ofFn hlen
    refine ⟨z, Nat.unpair_left_le p, n, Nat.unpair_right_le p, Nat.pair_unpair p, c,
      ⟨⟨F z 0, rfl, hbeta_l 0 (Nat.zero_le n)⟩, fun i hi ↦ ?_⟩, ?_⟩
    · by_cases hlt : i < n
      · refine Or.inr ((hstep_real z n c i).mpr ?_)
        rw [hbeta_l (i + 1) hlt, hbeta_l i (Nat.le_of_lt hlt), hFs]
      · exact Or.inl (Nat.le_of_not_lt hlt)
    · exact (hbeta_l n le_rfl).trans hFy

/-- Every `Nat.Primrec` function `f : ℕ → ℕ` has an `IsOrderSigma1` graph formula in
`Language.arithmetic`. -/
theorem exists_isOrderSigma1_graph_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2, φ.IsOrderSigma1 ∧
      ∀ x y : ℕ, φ.Realize Empty.elim ![x, y] ↔ f x = y := by
  induction hf with
  | zero =>
    refine ⟨(&1 =' 0), (isOrderDelta0_bdEqual _ _).isOrderSigma1, fun x y ↦ ?_⟩
    simp [eq_comm]
  | succ =>
    refine ⟨(&1 =' (&0 + 1)), (isOrderDelta0_bdEqual _ _).isOrderSigma1, fun x y ↦ ?_⟩
    simp [eq_comm]
  | left =>
    refine ⟨bdExLe (&0) (pairFormula.substBound ![&1, &2, &0]),
      (IsOrderDelta0.bdExLe _ (isOrderDelta0_pairFormula.substBound _)).isOrderSigma1, fun x y ↦ ?_⟩
    simp only [realize_bdExLe, realize_subst3, realize_pairFormula_iff, realize_bvar]
    constructor
    · rintro ⟨b, _, hpair⟩
      change Nat.pair y b = x at hpair
      rw [← hpair, Nat.unpair_pair]
    · intro h
      refine ⟨x.unpair.2, Nat.unpair_right_le x, ?_⟩
      change Nat.pair y x.unpair.2 = x
      rw [← h, Nat.pair_unpair]
  | right =>
    refine ⟨bdExLe (&0) (pairFormula.substBound ![&2, &1, &0]),
      (IsOrderDelta0.bdExLe _ (isOrderDelta0_pairFormula.substBound _)).isOrderSigma1, fun x y ↦ ?_⟩
    simp only [realize_bdExLe, realize_subst3, realize_pairFormula_iff, realize_bvar]
    constructor
    · rintro ⟨a, _, hpair⟩
      change Nat.pair a y = x at hpair
      rw [← hpair, Nat.unpair_pair]
    · intro h
      refine ⟨x.unpair.1, Nat.unpair_left_le x, ?_⟩
      change Nat.pair x.unpair.1 y = x
      rw [← h, Nat.pair_unpair]
  | @pair f g _ _ ihf ihg =>
    obtain ⟨φf, hφf_s1, hφf⟩ := ihf
    obtain ⟨φg, hφg_s1, hφg⟩ := ihg
    refine ⟨∃' ∃' (φf.substBound ![&0, &2] ⊓ φg.substBound ![&0, &3] ⊓
        pairFormula.substBound ![&2, &3, &1]),
      (((hφf_s1.substBound _).inf (hφg_s1.substBound _)).inf
        (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).ex.ex, fun x y ↦ ?_⟩
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2,
      realize_subst3, hφf, hφg, realize_pairFormula_iff, realize_bvar]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, hpair⟩
      change f x = u at hu; change g x = v at hv; change Nat.pair u v = y at hpair
      rw [hu, hv, hpair]
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  | @comp f g _ _ ihf ihg =>
    obtain ⟨φf, hφf_s1, hφf⟩ := ihf
    obtain ⟨φg, hφg_s1, hφg⟩ := ihg
    refine ⟨∃' (φg.substBound ![&0, &2] ⊓ φf.substBound ![&2, &1]),
      ((hφg_s1.substBound _).inf (hφf_s1.substBound _)).ex, fun x y ↦ ?_⟩
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2, hφf, hφg,
      realize_bvar]
    constructor
    · rintro ⟨z, hz, hy⟩
      change g x = z at hz; change f z = y at hy
      rw [hz, hy]
    · intro h
      exact ⟨_, rfl, h⟩
  | prec _ _ ihf ihg =>
    obtain ⟨φf, hφf_s1, hφf⟩ := ihf
    obtain ⟨φg, hφg_s1, hφg⟩ := ihg
    exact exists_isOrderSigma1_graph_prec hφf_s1 hφf hφg_s1 hφg

/-- Every primitive recursive function `f : ℕ → ℕ` has an `IsOrderSigma1` graph formula in
`Language.arithmetic`. -/
theorem exists_isOrderSigma1_graph_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2, φ.IsOrderSigma1 ∧
      ∀ x y : ℕ, φ.Realize Empty.elim ![x, y] ↔ f x = y :=
  exists_isOrderSigma1_graph_of_natPrimrec (Primrec.nat_iff.mp hf)

/-- **$\Sigma_1$-Representability of Computably Enumerable Predicates**: every computably
enumerable predicate `P : ℕ → Prop` (`REPred P`) is defined over `ℕ` by an `IsOrderSigma1`
formula in `Language.arithmetic`. -/
theorem exists_isOrderSigma1_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 1, φ.IsOrderSigma1 ∧
      ∀ n : ℕ, φ.Realize Empty.elim ![n] ↔ P n := by
  obtain ⟨r, hr, hPr⟩ := rePred_iff_exists_primrec₂_bool.mp hP
  let f : ℕ → ℕ := fun p ↦ cond (r p.unpair.1 p.unpair.2) 1 0
  have hf : Primrec f :=
    Primrec.cond (hr.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
      (Primrec.const 1) (Primrec.const 0)
  obtain ⟨φf, hφf_s1, hφf⟩ := exists_isOrderSigma1_graph_of_primrec hf
  refine ⟨∃' ∃' (pairFormula.substBound ![&0, &1, &2] ⊓ φf.substBound ![&2, 1]),
    ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf (hφf_s1.substBound _)).ex.ex,
    fun n ↦ ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst3,
    realize_subst2, realize_pairFormula_iff, hφf, realize_one, realize_bvar]
  rw [hPr]
  constructor
  · rintro ⟨w, p, hpair, hfp⟩
    change Nat.pair n w = p at hpair
    change f p = 1 at hfp
    refine ⟨w, ?_⟩
    rw [← hpair] at hfp
    simpa [f] using hfp
  · rintro ⟨w, hrw⟩
    refine ⟨w, Nat.pair n w, rfl, ?_⟩
    change f (Nat.pair n w) = 1
    simp [f, hrw]

end FirstOrder.Arithmetic
