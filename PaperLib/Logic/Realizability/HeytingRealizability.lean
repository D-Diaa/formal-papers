module

public import PaperLib.Computability.Realizability.Defs
public import PaperLib.Computability.Realizability.Kleene

/-!
# Combinatory Completeness in PCAs and Kleene Realizability Soundness for Heyting Arithmetic

Combinatory completeness, primitive recursion, `HA` syntax and natural deduction, abstract Kleene
and $q$-realizability over any PCA, and `HA` metatheorems under standard Lean axioms.

## Main definitions

- `PaperLib.Logic.Realizability.Heyting.PartialCombinatoryAlgebra`: PCA typeclass alias.
- `PaperLib.Logic.Realizability.Heyting.recElem`, `recComb`, `addComb`, `mulComb`: PCA recursion.
- `PaperLib.Logic.Realizability.Heyting.HATerm`, `HAFormula`, `HAProvable`: `HA` syntax/proofs.
- `PaperLib.Logic.Realizability.Heyting.kleeneRealizes`, `envCode`, `qRealizes`: realizability.

## Main results

- `PaperLib.Logic.Realizability.Heyting.pca_combinatoryCompleteness_lambda`,
  `pca_combinatoryCompleteness_unary`: multivariable and unary combinatory completeness.
- `PaperLib.Logic.Realizability.Heyting.haProvable_kleeneRealizes_sound`,
  `intuitionisticHeyting_realizability_sound`: Kleene realizability soundness over any PCA.
- `PaperLib.Logic.Realizability.Heyting.intuitionisticHeyting_qRealizability_sound`,
  `ha_consistent`, `ha_sound_eq`, `ha_disjunction_property`,
  `ha_numerical_existence_property`: $q$-realizability soundness and `HA` metatheorems.

## References

- Kleene (1945), *On the interpretation of intuitionistic number theory*, J. Symb. Logic 10.
- Nelson (1947), *Recursive Functions and Intuitionistic Number Theory*, Trans. AMS 61.
- Troelstra (1973), *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*.
- van Oosten (2008), *Realizability: An Introduction to its Categorical Side*, Elsevier.
-/

public section

namespace PaperLib.Logic.Realizability.Heyting

open _root_.Realizability
open _root_.Realizability.PartialCombinatoryAlgebra

/-! ### 1. Combinatory Completeness, Combinator Toolkit, and Primitive Recursion -/

/-- Canonical partial combinatory algebra typeclass, definitionally equal to
`Realizability.PartialCombinatoryAlgebra`. -/
abbrev PartialCombinatoryAlgebra := _root_.Realizability.PartialCombinatoryAlgebra

section CombinatorToolkit

variable {A : Type*} [PartialCombinatoryAlgebra A]

@[simp] private lemma pappPart_papp_some (f x y : A) :
    pappPart (papp f x) (Part.some y) = papp₂ f x y := by simp [pappPart_def, papp₂_def]
@[simp] private lemma pappPart_papp₂_some (f x y z : A) :
    pappPart (papp₂ f x y) (Part.some z) = papp₃ f x y z := by simp [pappPart_def, papp₃_def]
@[simp] private lemma vec_cons_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private lemma papp₂_abst₂_of_eval (t : PCATerm A 2) {x y v : A}
    (h : t.eval ![x, y] = Part.some v) : papp₂ (abst₂ t) x y = Part.some v := by
  rw [papp₂_abst₂_eq_of_dom (h ▸ Part.some_dom _), h]

/-- Multivariable combinatory completeness via bracket abstraction: for every `n : ℕ` and
`t : Realizability.PCATerm A (n + 1)`, the compiled combinator `c = t.compile` is unconditionally
defined on every `init : Fin n → A` and dominates `t.eval (Fin.snoc init x)` on `x`. -/
theorem pca_combinatoryCompleteness_lambda {n : ℕ} (t : _root_.Realizability.PCATerm A (n + 1)) :
    ∃ c : A, ∀ (init : Fin n → A), (pappTuple c init).Dom ∧
      ∀ (x w : A), w ∈ t.eval (Fin.snoc init x) →
        w ∈ (pappTuple c init).bind (fun f ↦ papp f x) := by
  refine ⟨t.compile, fun init ↦ ⟨t.dom_pappTuple_compile init, fun x w hw ↦ ?_⟩⟩
  rw [t.pappTuple_compile_eq_eval_abstractLast init]; exact PCATerm.mem_eval_abstractLast_papp hw

/-- Unary specialization (`n = 0`) of combinatory completeness in any PCA. -/
theorem pca_combinatoryCompleteness_unary (t : _root_.Realizability.PCATerm A 1) :
    ∃ c : A, ∀ (x w : A), w ∈ t.eval ![x] → w ∈ papp c x := by
  obtain ⟨c, hc⟩ := pca_combinatoryCompleteness_lambda t; refine ⟨c, fun x w hw ↦ ?_⟩
  have hsnoc : Fin.snoc Fin.elim0 x = ![x] := by ext i; obtain rfl : i = 0 := Fin.eq_zero i; rfl
  have h0 := (hc Fin.elim0).2 x w (by rwa [hsnoc]); rwa [pappTuple_zero, Part.bind_some] at h0

/-- Summary of Boolean combinator reductions and distinctness in nontrivial PCAs. -/
theorem pca_boolean_summary [Nontrivial A] :
    (trueComb : A) ≠ falseComb ∧ (∀ x y : A, papp₂ trueComb x y = Part.some x) ∧
      (∀ x y : A, papp₂ falseComb x y = Part.some y) :=
  ⟨trueComb_ne_falseComb, papp₂_trueComb, papp₂_falseComb⟩

/-- Summary of pairing and projection reductions in any PCA. -/
theorem pca_pairing_summary (x y : A) :
    papp₂ pairComb x y = Part.some (pair x y) ∧
      papp fstComb (pair x y) = Part.some x ∧ papp sndComb (pair x y) = Part.some y :=
  ⟨papp₂_pairComb x y, papp_fstComb_pair x y, papp_sndComb_pair x y⟩

/-- Summary of Curry numeral and strict fixed-point reductions in any PCA. -/
theorem pca_numeral_fix_summary :
    (∀ n : ℕ, papp succComb (numeral n : A) = Part.some (numeral (n + 1))) ∧
      papp predComb (numeral 0 : A) = Part.some (numeral 0) ∧
      (∀ n : ℕ, papp predComb (numeral (n + 1) : A) = Part.some (numeral n)) ∧
      papp isZeroComb (numeral 0 : A) = Part.some trueComb ∧
      (∀ n : ℕ, papp isZeroComb (numeral (n + 1) : A) = Part.some falseComb) ∧
      (∀ f : A, papp fixComb f = Part.some (fixElem f)) ∧
      (∀ {f v w : A}, w ∈ papp₂ f (fixElem f) v → w ∈ papp (fixElem f) v) :=
  ⟨papp_succComb_numeral, papp_predComb_zero, papp_predComb_succ, papp_isZeroComb_zero,
    papp_isZeroComb_succ, papp_fixComb, fun hw ↦ mem_papp_fixElem hw⟩

private def recSuccTerm : PCATerm A 2 :=
  .app (.app (.app (.const fstComb) (.var 0))
    (.app (.const predComb) (.app (.const sndComb) (.app (.const sndComb) (.var 0)))))
    (.app (.app (.const fstComb) (.app (.const sndComb) (.var 0)))
      (.app (.const predComb) (.app (.const sndComb) (.app (.const sndComb) (.var 0)))))
private def recStepTerm : PCATerm A 3 :=
  .app (.app (.app (.const branchZeroComb) (.var 2))
    (.app (.const kComb) (.app (.const fstComb) (.var 0))))
    (.app (.const (abst₂ recSuccTerm)) (.app (.app (.const pairComb)
      (.app (.const sndComb) (.var 0))) (.app (.app (.const pairComb) (.var 1)) (.var 2))))

/-- Totalized primitive recursion operator `recElem z s = fixElem (step z s)` in a PCA `A`. -/
def recElem (z s : A) : A :=
  let tSucc : PCATerm A 2 := .app (.app (.app (.const fstComb) (.var 0))
    (.app (.const predComb) (.app (.const sndComb) (.app (.const sndComb) (.var 0)))))
    (.app (.app (.const fstComb) (.app (.const sndComb) (.var 0)))
      (.app (.const predComb) (.app (.const sndComb) (.app (.const sndComb) (.var 0)))))
  fixElem (abst₃App₁ (.app (.app (.app (.const branchZeroComb) (.var 2)) (.app (.const kComb)
    (.app (.const fstComb) (.var 0)))) (.app (.const (abst₂ tSucc)) (.app (.app (.const pairComb)
    (.app (.const sndComb) (.var 0))) (.app (.app (.const pairComb) (.var 1)) (.var 2)))))
    (pair z s))

/-- Primitive recursion combinator `recComb : A` satisfying
`papp₂ recComb z s = Part.some (recElem z s)` for all `z, s : A`. -/
def recComb : A :=
  let tSucc : PCATerm A 2 := .app (.app (.app (.const fstComb) (.var 0))
    (.app (.const predComb) (.app (.const sndComb) (.app (.const sndComb) (.var 0)))))
    (.app (.app (.const fstComb) (.app (.const sndComb) (.var 0)))
      (.app (.const predComb) (.app (.const sndComb) (.app (.const sndComb) (.var 0)))))
  abst₂ (.app (.const fixComb) (.app (.const (abst₃ (.app (.app (.app (.const branchZeroComb)
    (.var 2)) (.app (.const kComb) (.app (.const fstComb) (.var 0)))) (.app (.const (abst₂ tSucc))
    (.app (.app (.const pairComb) (.app (.const sndComb) (.var 0)))
    (.app (.app (.const pairComb) (.var 1)) (.var 2)))))))
    (.app (.app (.const pairComb) (.var 0)) (.var 1))))

private lemma recElem_eq (z s : A) :
    recElem z s = fixElem (abst₃App₁ recStepTerm (pair z s)) := rfl
private lemma mem_papp_recElem_branch {z s n w : A}
    (hw : w ∈ papp₃ branchZeroComb n (kApp z)
      (abst₂App₁ recSuccTerm (pair s (pair (recElem z s) n)))) :
    w ∈ papp (recElem z s) n := by
  rw [recElem_eq]; apply mem_papp_fixElem
  rw [papp₂_def, papp_abst₃App₁, Part.bind_some]; apply mem_papp_abst₃App₂
  simp only [recStepTerm, PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec_cons_two, pappPart_some_some,
    pappPart_papp_some, pappPart_papp₂_some, papp_fstComb_pair, papp_sndComb_pair, papp_kComb,
    papp₂_pairComb, papp_abst₂]
  exact hw

/-- Applying `recComb` to base `z` and step `s` unconditionally yields `recElem z s`. -/
@[simp] theorem papp₂_recComb (z s : A) : papp₂ recComb z s = Part.some (recElem z s) := by
  have hev : (PCATerm.app (.const fixComb) (.app (.const (abst₃ recStepTerm))
      (.app (.app (.const pairComb) (.var 0)) (.var 1))) : PCATerm A 2).eval ![z, s] =
      Part.some (recElem z s) := by simp [recElem_eq]
  exact papp₂_abst₂_of_eval _ hev

/-- Base reduction of `recElem z s` at Curry numeral `0`. -/
@[simp] theorem papp_recElem_zero (z s : A) : papp (recElem z s) (numeral 0) = Part.some z :=
  Part.eq_some_iff.mpr (mem_papp_recElem_branch (mem_papp₃_branchZeroComb_zero (by simp)))

/-- Recursive step reduction of `recElem z s` at Curry numeral `k + 1`. -/
theorem mem_papp_recElem_succ {z s u w : A} (k : ℕ)
    (hu : u ∈ papp (recElem z s) (numeral k)) (hw : w ∈ papp₂ s (numeral k) u) :
    w ∈ papp (recElem z s) (numeral (k + 1)) := by
  apply mem_papp_recElem_branch; apply mem_papp₃_branchZeroComb_succ; apply mem_papp_abst₂App₁
  rcases mem_papp₂_iff.mp hw with ⟨v, hv, hw'⟩
  simp only [recSuccTerm, PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var,
    Matrix.cons_val_zero, pappPart_some_some, papp_fstComb_pair, papp_sndComb_pair,
    papp_predComb_succ]
  exact mem_pappPart_iff.mpr ⟨v, hv, u, hu, hw'⟩

private def addStepComb : A :=
  abst₂ (.app (.const succComb) (.var 1))

/-- Addition combinator on Curry numerals in any PCA `A`. -/
def addComb : A :=
  abst₂ (.app (.app (.app (.const recComb) (.var 1))
    (.const (abst₂ (.app (.const succComb) (.var 1))))) (.var 0))

private lemma papp_recElem_addStep (m n : ℕ) :
    papp (recElem (numeral n : A) addStepComb) (numeral m) = Part.some (numeral (m + n)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    apply Part.eq_some_iff.mpr; rw [Nat.succ_add]
    have hev : (PCATerm.app (.const succComb) (.var 1) : PCATerm A 2).eval
        ![numeral k, numeral (k + n)] = Part.some (numeral (k + n + 1)) := by
      simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_one,
        Matrix.cons_val_zero, pappPart_some_some, papp_succComb_numeral]
    have hs : numeral (k + n + 1) ∈ papp₂ (addStepComb : A) (numeral k) (numeral (k + n)) := by
      rw [addStepComb, papp₂_abst₂_of_eval _ hev]; exact Part.mem_some _
    exact mem_papp_recElem_succ k (Part.eq_some_iff.mp ih) hs

/-- Addition combinator reduction on Curry numerals. -/
@[simp] theorem papp₂_addComb (m n : ℕ) :
    papp₂ (addComb : A) (numeral m) (numeral n) = Part.some (numeral (m + n)) := by
  have hev : (PCATerm.app (.app (.app (.const recComb) (.var 1)) (.const addStepComb))
      (.var 0) : PCATerm A 2).eval ![numeral m, numeral n] = Part.some (numeral (m + n)) := by
    simp [papp_recElem_addStep]
  exact papp₂_abst₂_of_eval _ hev

private def mulStepTerm : PCATerm A 3 :=
  .app (.app (.const addComb) (.var 2)) (.var 0)

/-- Multiplication combinator on Curry numerals in any PCA `A`. -/
def mulComb : A :=
  abst₂ (.app (.app (.app (.const recComb) (.const (numeral 0)))
    (.app (.const (abst₃ (.app (.app (.const addComb) (.var 2)) (.var 0)))) (.var 1))) (.var 0))

private lemma papp_recElem_mulStep (m n : ℕ) :
    papp (recElem (numeral 0 : A) (abst₃App₁ mulStepTerm (numeral n))) (numeral m) =
      Part.some (numeral (m * n)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    apply Part.eq_some_iff.mpr; rw [Nat.succ_mul]
    refine mem_papp_recElem_succ k (Part.eq_some_iff.mp ih) ?_
    rw [papp₂_def, papp_abst₃App₁, Part.bind_some]; apply mem_papp_abst₃App₂; simp [mulStepTerm]

/-- Multiplication combinator reduction on Curry numerals. -/
@[simp] theorem papp₂_mulComb (m n : ℕ) :
    papp₂ (mulComb : A) (numeral m) (numeral n) = Part.some (numeral (m * n)) := by
  have hev : (PCATerm.app (.app (.app (.const recComb) (.const (numeral 0)))
      (.app (.const (abst₃ mulStepTerm)) (.var 1))) (.var 0) : PCATerm A 2).eval
      ![numeral m, numeral n] = Part.some (numeral (m * n)) := by simp [papp_recElem_mulStep]
  exact papp₂_abst₂_of_eval _ hev

end CombinatorToolkit

/-! ### 2. First-Order Syntax and Proof System of Heyting Arithmetic (`HA`) -/

/-- First-order terms of Heyting arithmetic (`HA`). -/
inductive HATerm : Type
  | var (x : ℕ) : HATerm | zero : HATerm | succ (t : HATerm) : HATerm
  | add (t₁ t₂ : HATerm) : HATerm | mul (t₁ t₂ : HATerm) : HATerm
  deriving DecidableEq, Repr

namespace HATerm

/-- Standard semantic evaluation of an `HATerm` in `ℕ` under valuation `ρ : ℕ → ℕ`. -/
@[simp, expose] def eval (ρ : ℕ → ℕ) : HATerm → ℕ
  | .var x => ρ x | .zero => 0 | .succ t => t.eval ρ + 1
  | .add t₁ t₂ => t₁.eval ρ + t₂.eval ρ | .mul t₁ t₂ => t₁.eval ρ * t₂.eval ρ

/-- Syntactic numeral $S^n(0)$ in Heyting arithmetic. -/
@[simp, expose] def numeral : ℕ → HATerm | 0 => .zero | n + 1 => .succ (numeral n)
@[simp] lemma eval_numeral (ρ : ℕ → ℕ) (n : ℕ) : (numeral n).eval ρ = n := by
  induction n <;> simp [*]

/-- Predicate asserting that variable `x` occurs in term `t`. -/
@[simp, expose] def HasFreeVar (x : ℕ) : HATerm → Prop
  | .var y => x = y | .zero => False | .succ t => t.HasFreeVar x
  | .add t₁ t₂ => t₁.HasFreeVar x ∨ t₂.HasFreeVar x
  | .mul t₁ t₂ => t₁.HasFreeVar x ∨ t₂.HasFreeVar x
@[simp] lemma not_hasFreeVar_numeral (x n : ℕ) : ¬ (numeral n).HasFreeVar x := by
  induction n <;> simp [*]

/-- Computable list of variables occurring in term `t`. -/
@[expose] def freeVars : HATerm → List ℕ
  | .var x => [x] | .zero => [] | .succ t => t.freeVars
  | .add t₁ t₂ => t₁.freeVars ++ t₂.freeVars | .mul t₁ t₂ => t₁.freeVars ++ t₂.freeVars
@[simp] lemma mem_freeVars_iff {x : ℕ} {t : HATerm} : x ∈ t.freeVars ↔ t.HasFreeVar x := by
  induction t <;> simp [freeVars, *]

/-- Simultaneous substitution `t[σ]` on `HATerm`. -/
@[simp, expose] def substMap (σ : ℕ → HATerm) : HATerm → HATerm
  | .var x => σ x | .zero => .zero | .succ t => .succ (t.substMap σ)
  | .add t₁ t₂ => .add (t₁.substMap σ) (t₂.substMap σ)
  | .mul t₁ t₂ => .mul (t₁.substMap σ) (t₂.substMap σ)

/-- Single-variable substitution `t[x := s]` on `HATerm`. -/
@[simp, expose] def subst : HATerm → ℕ → HATerm → HATerm
  | .var y, x, s => if y = x then s else .var y | .zero, _, _ => .zero
  | .succ t, x, s => .succ (t.subst x s)
  | .add t₁ t₂, x, s => .add (t₁.subst x s) (t₂.subst x s)
  | .mul t₁ t₂, x, s => .mul (t₁.subst x s) (t₂.subst x s)
lemma subst_eq_substMap (x : ℕ) (s t : HATerm) :
    t.subst x s = t.substMap (Function.update HATerm.var x s) := by
  induction t with | var y => by_cases h : y = x <;> simp [h] | _ => simp [*]

/-- Closing substitution on `HATerm` replacing every variable `y` by `numeral (ρ y)`. -/
@[expose] def substEnv (ρ : ℕ → ℕ) (t : HATerm) : HATerm := t.substMap (fun y ↦ .numeral (ρ y))
lemma substEnv_def (ρ : ℕ → ℕ) (t : HATerm) :
    t.substEnv ρ = t.substMap (fun y ↦ .numeral (ρ y)) := rfl
theorem eval_substMap (ρ : ℕ → ℕ) (σ : ℕ → HATerm) (t : HATerm) :
    (t.substMap σ).eval ρ = t.eval (fun y ↦ (σ y).eval ρ) := by induction t <;> simp [*]

/-- Semantic substitution identity for `HATerm.eval` and `HATerm.subst`. -/
theorem eval_subst (ρ : ℕ → ℕ) (x : ℕ) (s t : HATerm) :
    (t.subst x s).eval ρ = t.eval (Function.update ρ x (s.eval ρ)) := by
  rw [subst_eq_substMap, eval_substMap]; congr 1; ext y; by_cases h : y = x <;> simp [h]
theorem eval_congr {ρ₁ ρ₂ : ℕ → ℕ} {t : HATerm} (h : ∀ x, t.HasFreeVar x → ρ₁ x = ρ₂ x) :
    t.eval ρ₁ = t.eval ρ₂ := by
  induction t with
  | var y => exact h y rfl | zero => rfl | succ _ ih => exact congrArg (· + 1) (ih h)
  | add _ _ i₁ i₂ | mul _ _ i₁ i₂ =>
    simp [i₁ fun x h' ↦ h x (.inl h'), i₂ fun x h' ↦ h x (.inr h')]
lemma substMap_congr {σ₁ σ₂ : ℕ → HATerm} {t : HATerm}
    (h : ∀ x, t.HasFreeVar x → σ₁ x = σ₂ x) : t.substMap σ₁ = t.substMap σ₂ := by
  induction t with
  | var y => exact h y rfl | zero => rfl | succ _ ih => exact congrArg succ (ih h)
  | add _ _ i₁ i₂ | mul _ _ i₁ i₂ =>
    simp [i₁ fun x h' ↦ h x (.inl h'), i₂ fun x h' ↦ h x (.inr h')]
lemma substMap_var (t : HATerm) : t.substMap HATerm.var = t := by induction t <;> simp [*]
lemma subst_of_not_hasFreeVar {x : ℕ} {s t : HATerm} (h : ¬ t.HasFreeVar x) : t.subst x s = t :=
  (subst_eq_substMap x s t).trans ((substMap_congr fun _ hy ↦
    Function.update_of_ne (by rintro rfl; exact h hy) s HATerm.var).trans (substMap_var t))
lemma hasFreeVar_substMap {σ : ℕ → HATerm} {t : HATerm} {z : ℕ} :
    (t.substMap σ).HasFreeVar z ↔ ∃ y, t.HasFreeVar y ∧ (σ y).HasFreeVar z := by
  induction t with | var _ | zero | succ _ => simp [*] | _ => simp [*, or_and_right, exists_or]
@[simp] lemma not_hasFreeVar_substEnv (ρ : ℕ → ℕ) (t : HATerm) (z : ℕ) :
    ¬ (t.substEnv ρ).HasFreeVar z := by
  rw [substEnv_def, hasFreeVar_substMap]; rintro ⟨y, _, hy⟩; exact not_hasFreeVar_numeral z (ρ y) hy

end HATerm

/-- First-order formulas of Heyting arithmetic (`HA`). -/
inductive HAFormula : Type
  | eq (t₁ t₂ : HATerm) : HAFormula | bot : HAFormula
  | and (φ ψ : HAFormula) : HAFormula | or (φ ψ : HAFormula) : HAFormula
  | imp (φ ψ : HAFormula) : HAFormula
  | all (x : ℕ) (φ : HAFormula) : HAFormula | ex (x : ℕ) (φ : HAFormula) : HAFormula
  deriving DecidableEq, Repr

namespace HAFormula

/-- Free-variable occurrence predicate on `HAFormula`. -/
@[simp, expose] def HasFreeVar (x : ℕ) : HAFormula → Prop
  | .eq t₁ t₂ => t₁.HasFreeVar x ∨ t₂.HasFreeVar x | .bot => False
  | .and φ ψ => φ.HasFreeVar x ∨ ψ.HasFreeVar x | .or φ ψ => φ.HasFreeVar x ∨ ψ.HasFreeVar x
  | .imp φ ψ => φ.HasFreeVar x ∨ ψ.HasFreeVar x
  | .all y φ => x ≠ y ∧ φ.HasFreeVar x | .ex y φ => x ≠ y ∧ φ.HasFreeVar x

/-- Sentence predicate (`IsClosed φ` iff `φ` has no free variables). -/
@[expose] def IsClosed (φ : HAFormula) : Prop := ∀ x, ¬ φ.HasFreeVar x

/-- Computable list of free variables of an `HAFormula`. -/
@[expose] def freeVars : HAFormula → List ℕ
  | .eq t₁ t₂ => t₁.freeVars ++ t₂.freeVars | .bot => []
  | .and φ ψ => φ.freeVars ++ ψ.freeVars | .or φ ψ => φ.freeVars ++ ψ.freeVars
  | .imp φ ψ => φ.freeVars ++ ψ.freeVars
  | .all y φ => φ.freeVars.filter (· != y) | .ex y φ => φ.freeVars.filter (· != y)
@[simp] lemma mem_freeVars_iff {x : ℕ} {φ : HAFormula} : x ∈ φ.freeVars ↔ φ.HasFreeVar x := by
  induction φ <;> simp [freeVars, *, and_comm]

/-- Capture-avoiding side condition `φ.IsFreeFor x s`. -/
@[simp, expose] def IsFreeFor (x : ℕ) (s : HATerm) : HAFormula → Prop
  | .eq _ _ | .bot => True
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsFreeFor x s ∧ ψ.IsFreeFor x s
  | .all y φ | .ex y φ => (y ≠ x ∧ φ.HasFreeVar x) → (¬ s.HasFreeVar y ∧ φ.IsFreeFor x s)

/-- Every closed term (in particular every numeral) is free for any variable in any formula. -/
theorem isFreeFor_of_closed_term {x : ℕ} {s : HATerm} (hs : ∀ y, ¬ s.HasFreeVar y)
    (φ : HAFormula) : φ.IsFreeFor x s := by
  induction φ <;> simp_all [IsFreeFor]

/-- The term `S(x)` is free for `x` in any formula `φ`. -/
theorem isFreeFor_succ_var (x : ℕ) (φ : HAFormula) : φ.IsFreeFor x (.succ (.var x)) := by
  induction φ with
  | all _ _ ih | ex _ _ ih => intro ⟨hyx, _⟩; exact ⟨fun hy ↦ hyx (by simpa using hy), ih⟩
  | _ => simp_all

/-- Simultaneous capture-avoiding substitution `φ[σ]` on `HAFormula`. -/
@[simp, expose] def substMap (σ : ℕ → HATerm) : HAFormula → HAFormula
  | .eq t₁ t₂ => .eq (t₁.substMap σ) (t₂.substMap σ) | .bot => .bot
  | .and φ ψ => .and (φ.substMap σ) (ψ.substMap σ) | .or φ ψ => .or (φ.substMap σ) (ψ.substMap σ)
  | .imp φ ψ => .imp (φ.substMap σ) (ψ.substMap σ)
  | .all y φ => .all y (φ.substMap (Function.update σ y (.var y)))
  | .ex y φ => .ex y (φ.substMap (Function.update σ y (.var y)))

/-- Single-variable substitution `φ[x := s]` on `HAFormula`. -/
@[simp, expose] def subst : HAFormula → ℕ → HATerm → HAFormula
  | .eq t₁ t₂, x, s => .eq (t₁.subst x s) (t₂.subst x s) | .bot, _, _ => .bot
  | .and φ ψ, x, s => .and (φ.subst x s) (ψ.subst x s)
  | .or φ ψ, x, s => .or (φ.subst x s) (ψ.subst x s)
  | .imp φ ψ, x, s => .imp (φ.subst x s) (ψ.subst x s)
  | .all y φ, x, s => if y = x then .all y φ else .all y (φ.subst x s)
  | .ex y φ, x, s => if y = x then .ex y φ else .ex y (φ.subst x s)
lemma substMap_congr {σ₁ σ₂ : ℕ → HATerm} {φ : HAFormula}
    (h : ∀ x, φ.HasFreeVar x → σ₁ x = σ₂ x) : φ.substMap σ₁ = φ.substMap σ₂ := by
  induction φ generalizing σ₁ σ₂ with
  | eq _ _ =>
    simp [HATerm.substMap_congr fun x hx ↦ h x (.inl hx),
      HATerm.substMap_congr fun x hx ↦ h x (.inr hx)]
  | bot => rfl
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ =>
    simp [i₁ fun x h' ↦ h x (.inl h'), i₂ fun x h' ↦ h x (.inr h')]
  | all y _ ih | ex y _ ih =>
    simp only [substMap]; congr 1; apply ih; intro x hx
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [Function.update_of_ne hxy]; exact h x ⟨hxy, hx⟩
lemma substMap_var (φ : HAFormula) : φ.substMap HATerm.var = φ := by
  induction φ <;> simp [HATerm.substMap_var, *]
lemma subst_eq_substMap (x : ℕ) (s : HATerm) (φ : HAFormula) :
    φ.subst x s = φ.substMap (Function.update HATerm.var x s) := by
  induction φ with
  | eq _ _ => simp [HATerm.subst_eq_substMap]
  | bot => rfl
  | all y _ ih | ex y _ ih =>
    by_cases hyx : y = x
    · subst hyx; simp [substMap_var]
    · have hcomm : Function.update (Function.update HATerm.var x s) y (.var y) =
          Function.update HATerm.var x s := by
        ext z; by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp_all [Function.update_of_ne]
      simp [hyx, ih, hcomm]
  | _ => simp [*]
lemma subst_of_not_hasFreeVar {x : ℕ} {s : HATerm} {φ : HAFormula} (h : ¬ φ.HasFreeVar x) :
    φ.subst x s = φ :=
  (subst_eq_substMap x s φ).trans ((substMap_congr fun _ hy ↦
    Function.update_of_ne (by rintro rfl; exact h hy) s HATerm.var).trans (substMap_var φ))
lemma hasFreeVar_subst_of_ne {x y : ℕ} {s : HATerm} {φ : HAFormula}
    (hyx : y ≠ x) (hy : φ.HasFreeVar y) : (φ.subst x s).HasFreeVar y := by
  induction φ with
  | eq _ _ =>
    rcases hy with h | h <;> [apply Or.inl; apply Or.inr] <;>
      · rw [HATerm.subst_eq_substMap, HATerm.hasFreeVar_substMap]; exact ⟨y, h, by simp [hyx]⟩
  | bot => exact hy.elim
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    exact hy.elim (fun h ↦ .inl (ih₁ h)) (fun h ↦ .inr (ih₂ h))
  | all z _ ih | ex z _ ih =>
    rcases hy with ⟨hyz, hψ⟩
    by_cases hzx : z = x <;> [simp [hzx, hyx, hψ]; simp [hzx, hyz, ih hψ]]
private lemma hasFreeVar_subst_elim {x y : ℕ} {s : HATerm} {φ : HAFormula}
    (hy : (φ.subst x s).HasFreeVar y) : (y ≠ x ∧ φ.HasFreeVar y) ∨ s.HasFreeVar y := by
  have ht : ∀ t : HATerm,
      (t.subst x s).HasFreeVar y → (y ≠ x ∧ t.HasFreeVar y) ∨ s.HasFreeVar y := by
    intro t h; rw [HATerm.subst_eq_substMap, HATerm.hasFreeVar_substMap] at h
    rcases h with ⟨z, hz, hzy⟩; by_cases hzx : z = x
    · subst hzx; exact .inr (by simpa using hzy)
    · simp only [Function.update_of_ne hzx, HATerm.HasFreeVar] at hzy
      subst hzy; exact .inl ⟨hzx, hz⟩
  induction φ with
  | eq _ _ => rcases hy with h | h <;> rcases ht _ h with ⟨_, _⟩ | _ <;> simp_all
  | bot => simp at hy
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    rcases hy with h | h <;>
      [rcases ih₁ h with ⟨_, _⟩ | _; rcases ih₂ h with ⟨_, _⟩ | _] <;> simp_all
  | all z _ ih | ex z _ ih =>
    by_cases hzx : z = x
    · subst hzx; simp only [subst, ↓reduceIte, HasFreeVar] at hy; exact .inl ⟨hy.1, hy.1, hy.2⟩
    · simp only [subst, hzx, ↓reduceIte, HasFreeVar] at hy
      rcases ih hy.2 with ⟨_, _⟩ | _ <;> simp_all

/-- Closing substitution on `HAFormula` replacing every free variable `y` by `numeral (ρ y)`. -/
@[expose] def substEnv (ρ : ℕ → ℕ) (φ : HAFormula) : HAFormula :=
  φ.substMap (fun y ↦ .numeral (ρ y))
lemma substEnv_def (ρ : ℕ → ℕ) (φ : HAFormula) :
    φ.substEnv ρ = φ.substMap (fun y ↦ .numeral (ρ y)) := rfl
lemma substEnv_congr {ρ₁ ρ₂ : ℕ → ℕ} {φ : HAFormula}
    (h : ∀ x, φ.HasFreeVar x → ρ₁ x = ρ₂ x) : φ.substEnv ρ₁ = φ.substEnv ρ₂ :=
  substMap_congr fun x hx ↦ by rw [h x hx]
lemma substEnv_of_isClosed {φ : HAFormula} (h : φ.IsClosed) (ρ : ℕ → ℕ) : φ.substEnv ρ = φ :=
  (substEnv_def ρ φ).trans ((substMap_congr fun x hx ↦ False.elim (h x hx)).trans (substMap_var φ))

end HAFormula

/-- Computable list of free variables occurring in a context `Γ : List HAFormula`. -/
@[expose] def ctxFreeVars (Γ : List HAFormula) : List ℕ := Γ.flatMap HAFormula.freeVars
@[grind =] lemma mem_ctxFreeVars_iff {x : ℕ} {Γ : List HAFormula} :
    x ∈ ctxFreeVars Γ ↔ ∃ γ ∈ Γ, γ.HasFreeVar x := by simp [ctxFreeVars]

/-- Intuitionistic Gentzen natural deduction provability `Γ ⊢ φ` for Heyting arithmetic (`HA`). -/
inductive HAProvable : List HAFormula → HAFormula → Prop
  | ax {Γ} {φ : HAFormula} : φ ∈ Γ → HAProvable Γ φ
  | botE {Γ} {φ : HAFormula} : HAProvable Γ .bot → HAProvable Γ φ
  | andI {Γ} {φ ψ : HAFormula} : HAProvable Γ φ → HAProvable Γ ψ → HAProvable Γ (.and φ ψ)
  | andEL {Γ} {φ ψ : HAFormula} : HAProvable Γ (.and φ ψ) → HAProvable Γ φ
  | andER {Γ} {φ ψ : HAFormula} : HAProvable Γ (.and φ ψ) → HAProvable Γ ψ
  | orIL {Γ} {φ ψ : HAFormula} : HAProvable Γ φ → HAProvable Γ (.or φ ψ)
  | orIR {Γ} {φ ψ : HAFormula} : HAProvable Γ ψ → HAProvable Γ (.or φ ψ)
  | orE {Γ} {φ ψ χ : HAFormula} :
      HAProvable Γ (.or φ ψ) → HAProvable (φ :: Γ) χ → HAProvable (ψ :: Γ) χ → HAProvable Γ χ
  | impI {Γ} {φ ψ : HAFormula} : HAProvable (φ :: Γ) ψ → HAProvable Γ (.imp φ ψ)
  | impE {Γ} {φ ψ : HAFormula} : HAProvable Γ (.imp φ ψ) → HAProvable Γ φ → HAProvable Γ ψ
  | allI {Γ} {x : ℕ} {φ : HAFormula} :
      HAProvable Γ φ → (∀ γ ∈ Γ, ¬ γ.HasFreeVar x) → HAProvable Γ (.all x φ)
  | allE {Γ} {x : ℕ} {φ : HAFormula} {t : HATerm} :
      HAProvable Γ (.all x φ) → φ.IsFreeFor x t → HAProvable Γ (φ.subst x t)
  | exI {Γ} {x : ℕ} {φ : HAFormula} {t : HATerm} :
      φ.IsFreeFor x t → HAProvable Γ (φ.subst x t) → HAProvable Γ (.ex x φ)
  | exE {Γ} {x : ℕ} {φ ψ : HAFormula} : HAProvable Γ (.ex x φ) → HAProvable (φ :: Γ) ψ →
      ¬ ψ.HasFreeVar x → (∀ γ ∈ Γ, ¬ γ.HasFreeVar x) → HAProvable Γ ψ
  | eqRefl {Γ} {t : HATerm} : HAProvable Γ (.eq t t)
  | eqSubst {Γ} {t₁ t₂ : HATerm} {x : ℕ} {φ : HAFormula} : HAProvable Γ (.eq t₁ t₂) →
      φ.IsFreeFor x t₁ → φ.IsFreeFor x t₂ → HAProvable Γ (φ.subst x t₁) →
        HAProvable Γ (φ.subst x t₂)
  | paZeroNeSucc {Γ} {t : HATerm} : HAProvable Γ (.imp (.eq .zero (.succ t)) .bot)
  | paSuccInj {Γ} {t₁ t₂ : HATerm} : HAProvable Γ (.imp (.eq (.succ t₁) (.succ t₂)) (.eq t₁ t₂))
  | paAddZero {Γ} {t : HATerm} : HAProvable Γ (.eq (.add t .zero) t)
  | paAddSucc {Γ} {t₁ t₂ : HATerm} : HAProvable Γ (.eq (.add t₁ (.succ t₂)) (.succ (.add t₁ t₂)))
  | paMulZero {Γ} {t : HATerm} : HAProvable Γ (.eq (.mul t .zero) .zero)
  | paMulSucc {Γ} {t₁ t₂ : HATerm} : HAProvable Γ (.eq (.mul t₁ (.succ t₂)) (.add (.mul t₁ t₂) t₁))
  | paInd {Γ} {x : ℕ} {φ : HAFormula} : HAProvable Γ (φ.subst x .zero) →
      HAProvable Γ (.all x (.imp φ (φ.subst x (.succ (.var x))))) → HAProvable Γ (.all x φ)

/-! ### 2b. Syntactic Substitution and Equational Lemmas for `HAProvable` -/

private def IsSafeSubst (σ : ℕ → HATerm) : Prop :=
  ∀ z, σ z = .var z ∨ ∀ u, ¬ (σ z).HasFreeVar u
private lemma isSafeSubst_update_var {σ : ℕ → HATerm} (hσ : IsSafeSubst σ) (x : ℕ) :
    IsSafeSubst (Function.update σ x (.var x)) := fun z ↦
  if h : z = x then .inl (by simp [h]) else (by rw [Function.update_of_ne h]; exact hσ z)
private lemma subst_substMap_binder (q : ℕ → HAFormula → HAFormula)
    (hq_subst : ∀ x s b ψ, (q b ψ).subst x s = if b = x then q b ψ else q b (ψ.subst x s))
    (hq_map : ∀ σ b ψ, (q b ψ).substMap σ = q b (ψ.substMap (Function.update σ b (.var b))))
    (hq_free : ∀ x s b ψ,
      (q b ψ).IsFreeFor x s ↔ ((b ≠ x ∧ ψ.HasFreeVar x) → (¬ s.HasFreeVar b ∧ ψ.IsFreeFor x s)))
    {σ : ℕ → HATerm} (hσ : IsSafeSubst σ) {x y : ℕ} {t : HATerm} {ψ : HAFormula}
    (hfree : (q y ψ).IsFreeFor x t)
    (ih : ∀ {σ' : ℕ → HATerm}, IsSafeSubst σ' → ψ.IsFreeFor x t →
      (ψ.subst x t).substMap σ' = ψ.substMap (Function.update σ' x (t.substMap σ'))) :
    ((q y ψ).subst x t).substMap σ = (q y ψ).substMap (Function.update σ x (t.substMap σ)) := by
  by_cases hyx : y = x
  · subst hyx; have hupd : Function.update (Function.update σ y (t.substMap σ)) y (.var y) =
        Function.update σ y (.var y) := by ext z; by_cases h : z = y <;> simp [h]
    simp [hq_subst, hq_map, hupd]
  · have hcomm : Function.update (Function.update σ x (t.substMap σ)) y (.var y) =
        Function.update (Function.update σ y (.var y)) x (t.substMap σ) := by
      ext z; by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp_all [Function.update_of_ne]
    simp only [hq_subst, hyx, ↓reduceIte, hq_map, hcomm]; congr 1
    by_cases hψx : ψ.HasFreeVar x
    · obtain ⟨hty, hψ⟩ := (hq_free x t y ψ).mp hfree ⟨hyx, hψx⟩
      have ht₁ : t.substMap (Function.update σ y (.var y)) = t.substMap σ :=
        HATerm.substMap_congr fun z hz ↦
          Function.update_of_ne (by rintro rfl; exact hty hz) (.var y) σ
      rw [← ht₁]; exact ih (isSafeSubst_update_var hσ y) hψ
    · rw [HAFormula.subst_of_not_hasFreeVar hψx]
      exact HAFormula.substMap_congr fun z hz ↦
        (Function.update_of_ne (by rintro rfl; exact hψx hz) _ _).symm
private lemma subst_substMap_of_isSafeSubst {σ : ℕ → HATerm} (hσ : IsSafeSubst σ)
    {φ : HAFormula} {x : ℕ} {t : HATerm} (hfree : φ.IsFreeFor x t) :
    (φ.subst x t).substMap σ = φ.substMap (Function.update σ x (t.substMap σ)) := by
  induction φ generalizing σ with
  | eq t₁ t₂ =>
    have ht : ∀ s : HATerm,
        (s.subst x t).substMap σ = s.substMap (Function.update σ x (t.substMap σ)) := fun s ↦ by
      induction s with | var z => by_cases hzx : z = x <;> simp [hzx] | _ => simp [*]
    simp [ht t₁, ht t₂]
  | bot => rfl
  | all _ _ ih | ex _ _ ih =>
    exact subst_substMap_binder _ (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ Iff.rfl) hσ hfree ih
  | _ => simp_all
private lemma substMap_subst_of_closed {σ : ℕ → HATerm} {x : ℕ} {s : HATerm}
    (hx : σ x = .var x) (hσ : ∀ z, z ≠ x → ¬ (σ z).HasFreeVar x) (φ : HAFormula) :
    (φ.substMap σ).subst x s = φ.substMap (Function.update σ x s) := by
  induction φ generalizing σ with
  | eq t₁ t₂ =>
    have ht : ∀ t : HATerm,
        (t.substMap σ).subst x s = t.substMap (Function.update σ x s) := fun t ↦ by
      induction t with
      | var z =>
        exact if hzx : z = x then (by subst hzx; simp [hx])
        else (by simp [hzx, HATerm.subst_of_not_hasFreeVar (hσ z hzx)])
      | _ => simp [*]
    simp [ht t₁, ht t₂]
  | bot => rfl
  | all y _ ih | ex y _ ih =>
    by_cases hyx : y = x
    · subst hyx; simp
    · have hcomm : Function.update (Function.update σ y (.var y)) x s =
          Function.update (Function.update σ x s) y (.var y) := by
        ext z; by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp_all [Function.update_of_ne]
      have hσ' : ∀ z, z ≠ x → ¬ (Function.update σ y (.var y) z).HasFreeVar x := fun z hzx ↦ by
        by_cases hzy : z = y <;> simp [hzy, Ne.symm hyx, hσ z hzx]
      simp [hyx, ih (by rw [Function.update_of_ne (Ne.symm hyx), hx]) hσ', hcomm]
  | _ => simp_all
private lemma ha_eq_subst0 (φ : HAFormula) {Γ : List HAFormula} {t₁ t₂ : HATerm}
    (h : HAProvable Γ (.eq t₁ t₂)) (hb : HAProvable Γ (φ.subst 0 t₁))
    (ht₁ : φ.IsFreeFor 0 t₁ := by simp) (ht₂ : φ.IsFreeFor 0 t₂ := by simp) :
    HAProvable Γ (φ.subst 0 t₂) := HAProvable.eqSubst h ht₁ ht₂ hb
private lemma ha_eq_symm {Γ : List HAFormula} {t₁ t₂ : HATerm} (ht₁ : ¬ t₁.HasFreeVar 0)
    (h : HAProvable Γ (.eq t₁ t₂)) : HAProvable Γ (.eq t₂ t₁) := by
  simpa [HATerm.subst_of_not_hasFreeVar ht₁] using ha_eq_subst0 (.eq (.var 0) t₁) h
    (by simpa [HATerm.subst_of_not_hasFreeVar ht₁] using HAProvable.eqRefl)
private lemma ha_eq_trans {Γ : List HAFormula} {t₁ t₂ t₃ : HATerm} (ht₁ : ¬ t₁.HasFreeVar 0)
    (h₁ : HAProvable Γ (.eq t₁ t₂)) (h₂ : HAProvable Γ (.eq t₂ t₃)) : HAProvable Γ (.eq t₁ t₃) := by
  simpa [HATerm.subst_of_not_hasFreeVar ht₁] using ha_eq_subst0 (.eq t₁ (.var 0)) h₂
    (by simpa [HATerm.subst_of_not_hasFreeVar ht₁] using h₁)
private lemma ha_eq_succ {Γ : List HAFormula} {t₁ t₂ : HATerm} (ht₁ : ¬ t₁.HasFreeVar 0)
    (h : HAProvable Γ (.eq t₁ t₂)) : HAProvable Γ (.eq (.succ t₁) (.succ t₂)) := by
  simpa [HATerm.subst_of_not_hasFreeVar ht₁] using ha_eq_subst0 (.eq (.succ t₁) (.succ (.var 0))) h
    (by simpa [HATerm.subst_of_not_hasFreeVar ht₁] using HAProvable.eqRefl)
private lemma ha_eq_binop (op : HATerm → HATerm → HATerm)
    (hop : ∀ x s a b, (op a b).subst x s = op (a.subst x s) (b.subst x s))
    (hopfv : ∀ a b, ¬ a.HasFreeVar 0 → ¬ b.HasFreeVar 0 → ¬ (op a b).HasFreeVar 0)
    {Γ : List HAFormula} {s₁ s₂ t₁ t₂ : HATerm}
    (hs₁ : ¬ s₁.HasFreeVar 0) (hs₂ : ¬ s₂.HasFreeVar 0) (ht₁ : ¬ t₁.HasFreeVar 0)
    (hs : HAProvable Γ (.eq s₁ s₂)) (ht : HAProvable Γ (.eq t₁ t₂)) :
    HAProvable Γ (.eq (op s₁ t₁) (op s₂ t₂)) := by
  have hstep : ∀ (g : HATerm → HATerm) (φ : HAFormula) {u₁ u₂ : HATerm},
      φ.IsFreeFor 0 u₁ → φ.IsFreeFor 0 u₂ →
      (∀ u, φ.subst 0 u = .eq (g u₁) (g u)) →
      HAProvable Γ (.eq u₁ u₂) → HAProvable Γ (.eq (g u₁) (g u₂)) :=
    fun g φ {u₁ u₂} hf₁ hf₂ e hu ↦ e u₂ ▸ HAProvable.eqSubst hu hf₁ hf₂ (e u₁ ▸ .eqRefl)
  have h1 := hstep (op · t₁) (.eq (op s₁ t₁) (op (.var 0) t₁)) (by simp) (by simp) (fun u ↦ by
    simp only [HAFormula.subst, hop, HATerm.subst, ↓reduceIte,
      HATerm.subst_of_not_hasFreeVar hs₁, HATerm.subst_of_not_hasFreeVar ht₁]) hs
  have h2 := hstep (op s₂ ·) (.eq (op s₂ t₁) (op s₂ (.var 0))) (by simp) (by simp) (fun u ↦ by
    simp only [HAFormula.subst, hop, HATerm.subst, ↓reduceIte,
      HATerm.subst_of_not_hasFreeVar hs₂, HATerm.subst_of_not_hasFreeVar ht₁]) ht
  exact ha_eq_trans (hopfv s₁ t₁ hs₁ ht₁) h1 h2
private lemma ha_add_numeral {Γ : List HAFormula} (m n : ℕ) :
    HAProvable Γ (.eq (.add (.numeral m) (.numeral n)) (.numeral (m + n))) := by
  induction n with
  | zero => exact .paAddZero
  | succ _ ih => rw [Nat.add_succ]; exact ha_eq_trans (by simp) .paAddSucc (ha_eq_succ (by simp) ih)
private lemma ha_mul_numeral {Γ : List HAFormula} (m n : ℕ) :
    HAProvable Γ (.eq (.mul (.numeral m) (.numeral n)) (.numeral (m * n))) := by
  induction n with
  | zero => exact .paMulZero
  | succ k ih =>
    rw [Nat.mul_succ]; exact ha_eq_trans (by simp) .paMulSucc (ha_eq_trans (by simp)
      (ha_eq_binop HATerm.add (fun _ _ _ _ ↦ rfl) (fun _ _ ha hb ↦ by simp [ha, hb])
        (by simp) (by simp) (by simp) ih .eqRefl) (ha_add_numeral (m * k) m))
private lemma ha_term_substEnv_eq {Γ : List HAFormula} (ρ : ℕ → ℕ) (t : HATerm) :
    HAProvable Γ (.eq (t.substEnv ρ) (.numeral (t.eval ρ))) := by
  have hbin : ∀ (op : HATerm → HATerm → HATerm) (fn : ℕ → ℕ → ℕ),
      (∀ x s a b, (op a b).subst x s = op (a.subst x s) (b.subst x s)) →
      (∀ a b, ¬ a.HasFreeVar 0 → ¬ b.HasFreeVar 0 → ¬ (op a b).HasFreeVar 0) →
      (∀ a b, (op a b).substEnv ρ = op (a.substEnv ρ) (b.substEnv ρ)) →
      (∀ a b, (op a b).eval ρ = fn (a.eval ρ) (b.eval ρ)) →
      (∀ m n, HAProvable Γ (.eq (op (.numeral m) (.numeral n)) (.numeral (fn m n)))) →
      ∀ t₁ t₂, HAProvable Γ (.eq (t₁.substEnv ρ) (.numeral (t₁.eval ρ))) →
        HAProvable Γ (.eq (t₂.substEnv ρ) (.numeral (t₂.eval ρ))) →
        HAProvable Γ (.eq ((op t₁ t₂).substEnv ρ) (.numeral ((op t₁ t₂).eval ρ))) :=
    fun op fn hop hopfv hsenv hev hnum t₁ t₂ ih₁ ih₂ ↦ by
      rw [hsenv, hev]
      exact ha_eq_trans (hopfv _ _ (HATerm.not_hasFreeVar_substEnv ρ t₁ 0)
        (HATerm.not_hasFreeVar_substEnv ρ t₂ 0))
        (ha_eq_binop op hop hopfv (HATerm.not_hasFreeVar_substEnv ρ t₁ 0)
          (HATerm.not_hasFreeVar_numeral 0 (t₁.eval ρ))
          (HATerm.not_hasFreeVar_substEnv ρ t₂ 0) ih₁ ih₂) (hnum _ _)
  induction t with
  | var _ | zero => exact .eqRefl
  | succ t ih => exact ha_eq_succ (HATerm.not_hasFreeVar_substEnv ρ t 0) ih
  | add t₁ t₂ ih₁ ih₂ =>
    exact hbin HATerm.add (· + ·) (fun _ _ _ _ ↦ rfl) (fun _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha_add_numeral t₁ t₂ ih₁ ih₂
  | mul t₁ t₂ ih₁ ih₂ =>
    exact hbin HATerm.mul (· * ·) (fun _ _ _ _ ↦ rfl) (fun _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha_mul_numeral t₁ t₂ ih₁ ih₂
private lemma haProvable_substEnv_subst_iff {φ : HAFormula} {x : ℕ} {t : HATerm}
    (hfree : φ.IsFreeFor x t) (ρ : ℕ → ℕ) :
    HAProvable [] ((φ.subst x t).substEnv ρ) ↔
      HAProvable [] (φ.substEnv (Function.update ρ x (t.eval ρ))) := by
  let σ₀ : ℕ → HATerm := Function.update (fun y ↦ .numeral (ρ y)) x (.var x)
  have hσ₀ : ∀ z, z ≠ x → ¬ (σ₀ z).HasFreeVar x := fun z hzx ↦ by simp [σ₀, hzx]
  have h1 : (φ.subst x t).substEnv ρ = (φ.substMap σ₀).subst x (t.substEnv ρ) := by
    rw [HAFormula.substEnv_def, subst_substMap_of_isSafeSubst
      (fun z ↦ .inr (HATerm.not_hasFreeVar_numeral · (ρ z))) hfree,
      substMap_subst_of_closed (by simp [σ₀]) hσ₀ φ]
    congr 1; ext z; by_cases hzx : z = x <;> simp [σ₀, hzx, HATerm.substEnv_def]
  have h2 : φ.substEnv (Function.update ρ x (t.eval ρ)) =
      (φ.substMap σ₀).subst x (.numeral (t.eval ρ)) := by
    rw [HAFormula.substEnv_def, substMap_subst_of_closed (by simp [σ₀]) hσ₀ φ]
    congr 1; ext z; by_cases hzx : z = x <;> simp [σ₀, hzx]
  have hf1 := HAFormula.isFreeFor_of_closed_term (x := x)
    (HATerm.not_hasFreeVar_substEnv ρ t) (φ.substMap σ₀)
  have hf2 := HAFormula.isFreeFor_of_closed_term (x := x)
    (HATerm.not_hasFreeVar_numeral · (t.eval ρ)) (φ.substMap σ₀)
  rw [h1, h2]
  exact ⟨fun h ↦ .eqSubst (ha_term_substEnv_eq ρ t) hf1 hf2 h, fun h ↦ .eqSubst
    (ha_eq_symm (HATerm.not_hasFreeVar_substEnv ρ t 0) (ha_term_substEnv_eq ρ t)) hf2 hf1 h⟩
private def closeImp : List HAFormula → HAFormula → HAFormula
  | [], φ => φ | γ :: Γ, φ => closeImp Γ (.imp γ φ)
private lemma closeImp_provable {Γ : List HAFormula} {φ : HAFormula} (h : HAProvable Γ φ) :
    HAProvable [] (closeImp Γ φ) := by
  induction Γ generalizing φ <;> simp_all [closeImp, HAProvable.impI]
private lemma closeImp_substEnv (ρ : ℕ → ℕ) (Γ : List HAFormula) (φ : HAFormula) :
    (closeImp Γ φ).substEnv ρ = closeImp (Γ.map (HAFormula.substEnv ρ)) (φ.substEnv ρ) := by
  induction Γ generalizing φ with | nil => rfl | cons γ _ ih => exact ih (.imp γ φ)
private lemma not_hasFreeVar_substMap_of_closed {τ : ℕ → HATerm} {x : ℕ}
    (hτ : ∀ z, ¬ (τ z).HasFreeVar x) (φ : HAFormula) : ¬ (φ.substMap τ).HasFreeVar x := by
  induction φ generalizing τ with
  | eq t₁ t₂ =>
    have ht : ∀ t : HATerm, ¬ (t.substMap τ).HasFreeVar x :=
      fun t ↦ by induction t with | var z => exact hτ z | _ => simp [*]
    simp [ht t₁, ht t₂]
  | bot => simp
  | all y _ ih | ex y _ ih =>
    simp only [HAFormula.substMap, HAFormula.HasFreeVar, not_and]; intro hxy
    exact ih fun z ↦ if hzy : z = y then (by subst hzy; simp [hxy])
      else (by rw [Function.update_of_ne hzy]; exact hτ z)
  | _ => simp_all
private def substVars (ρ : ℕ → ℕ) : List ℕ → HAFormula → HAFormula
  | [], ψ => ψ | x :: xs, ψ => (substVars ρ xs ψ).subst x (.numeral (ρ x))
private lemma substVars_eq_substMap (ρ : ℕ → ℕ) (xs : List ℕ) (ψ : HAFormula) :
    substVars ρ xs ψ = ψ.substMap (fun y ↦ if y ∈ xs then .numeral (ρ y) else .var y) := by
  induction xs generalizing ψ with
  | nil => simp [substVars, HAFormula.substMap_var]
  | cons x xs ih =>
    rw [substVars, ih]
    let τ : ℕ → HATerm := fun y ↦ if y ∈ xs then .numeral (ρ y) else .var y
    by_cases hx : x ∈ xs
    · have hτ : ∀ z, ¬ (τ z).HasFreeVar x := fun z ↦ by
        dsimp [τ]; split_ifs with hz
        · exact HATerm.not_hasFreeVar_numeral x (ρ z)
        · exact fun h ↦ hz (h ▸ hx)
      rw [HAFormula.subst_of_not_hasFreeVar (not_hasFreeVar_substMap_of_closed hτ ψ)]
      exact HAFormula.substMap_congr fun y _ ↦ by by_cases hy : y = x <;> simp [τ, hy, hx]
    · have hτ : ∀ z, z ≠ x → ¬ (τ z).HasFreeVar x := fun z hzx ↦ by
        dsimp [τ]; split_ifs with hz
        · exact HATerm.not_hasFreeVar_numeral x (ρ z)
        · exact Ne.symm hzx
      rw [substMap_subst_of_closed (by simp [τ, hx]) hτ ψ]
      exact HAFormula.substMap_congr fun y _ ↦ by by_cases hy : y = x <;> simp [τ, hy]
private lemma haProvable_substEnv_nil {Γ : List HAFormula} {φ : HAFormula} (h : HAProvable Γ φ)
    (ρ : ℕ → ℕ) (hΓ : ∀ γ ∈ Γ, HAProvable [] (γ.substEnv ρ)) :
    HAProvable [] (φ.substEnv ρ) := by
  have hvars : ∀ (xs : List ℕ) {ψ : HAFormula},
      HAProvable [] ψ → HAProvable [] (substVars ρ xs ψ) := by
    intro xs; induction xs with
    | nil => exact fun hψ ↦ hψ
    | cons x _ ih =>
      exact fun hψ ↦ .allE (.allI (ih hψ) (fun _ hm ↦ False.elim (List.not_mem_nil hm)))
        (HAFormula.isFreeFor_of_closed_term (HATerm.not_hasFreeVar_numeral · (ρ x)) _)
  have hsub : HAProvable [] ((closeImp Γ φ).substEnv ρ) := by
    rw [HAFormula.substEnv_def, ← HAFormula.substMap_congr (σ₁ := fun y ↦
      if y ∈ (closeImp Γ φ).freeVars then .numeral (ρ y) else .var y)
      fun y hy ↦ by simp [HAFormula.mem_freeVars_iff.mpr hy], ← substVars_eq_substMap]
    exact hvars _ (closeImp_provable h)
  rw [closeImp_substEnv] at hsub
  have hcut : ∀ (Δ : List HAFormula) {ψ : HAFormula},
      HAProvable [] (closeImp Δ ψ) → (∀ δ ∈ Δ, HAProvable [] δ) → HAProvable [] ψ := by
    intro Δ; induction Δ with
    | nil => exact fun hψ _ ↦ hψ
    | cons δ _ ih =>
      exact fun hψ hΔ ↦
        .impE (ih hψ fun γ hγ ↦ hΔ γ (List.mem_cons_of_mem δ hγ)) (hΔ δ List.mem_cons_self)
  exact hcut (Γ.map (HAFormula.substEnv ρ)) hsub fun δ hδ ↦ by
    rcases List.mem_map.mp hδ with ⟨γ, hγ, rfl⟩; exact hΓ γ hγ

/-! ### 3. Abstract Kleene Realizability Over Any PCA and Soundness -/

/-- Abstract Kleene realizability `e ⊩_ρ φ` over an arbitrary partial combinatory algebra `A`. -/
@[simp, expose] def kleeneRealizes {A : Type*} [PartialCombinatoryAlgebra A]
    (e : A) (ρ : ℕ → ℕ) : HAFormula → Prop
  | .eq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .bot => False
  | .and φ ψ => ∃ a b, e = pair a b ∧ kleeneRealizes a ρ φ ∧ kleeneRealizes b ρ ψ
  | .or φ ψ =>
    (∃ a, e = pair trueComb a ∧ kleeneRealizes a ρ φ) ∨
      (∃ b, e = pair falseComb b ∧ kleeneRealizes b ρ ψ)
  | .imp φ ψ => ∀ a, kleeneRealizes a ρ φ → ∃ b ∈ papp e a, kleeneRealizes b ρ ψ
  | .all x φ =>
    ∀ n : ℕ, ∃ b ∈ papp e (numeral n), kleeneRealizes b (Function.update ρ x n) φ
  | .ex x φ =>
    ∃ n : ℕ, ∃ b, e = pair (numeral n) b ∧ kleeneRealizes b (Function.update ρ x n) φ

section KleeneRealizability

variable {A : Type*} [PartialCombinatoryAlgebra A]

private def realizesAux (withProv : Bool) (e : A) (ρ : ℕ → ℕ) : HAFormula → Prop
  | .eq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .bot => False
  | .and φ ψ => ∃ a b, e = pair a b ∧ realizesAux withProv a ρ φ ∧ realizesAux withProv b ρ ψ
  | .or φ ψ =>
    (∃ a, e = pair trueComb a ∧ realizesAux withProv a ρ φ ∧
      (withProv = true → HAProvable [] (φ.substEnv ρ))) ∨
    (∃ b, e = pair falseComb b ∧ realizesAux withProv b ρ ψ ∧
      (withProv = true → HAProvable [] (ψ.substEnv ρ)))
  | .imp φ ψ =>
    ∀ a, realizesAux withProv a ρ φ → (withProv = true → HAProvable [] (φ.substEnv ρ)) →
      ∃ b ∈ papp e a, realizesAux withProv b ρ ψ
  | .all x φ =>
    ∀ n : ℕ, ∃ b ∈ papp e (numeral n), realizesAux withProv b (Function.update ρ x n) φ
  | .ex x φ =>
    ∃ n : ℕ, ∃ b, e = pair (numeral n) b ∧ realizesAux withProv b (Function.update ρ x n) φ ∧
      (withProv = true → HAProvable [] (φ.substEnv (Function.update ρ x n)))
private lemma kleeneRealizes_iff_realizesAux {e : A} {ρ : ℕ → ℕ} {φ : HAFormula} :
    kleeneRealizes e ρ φ ↔ realizesAux false e ρ φ := by
  induction φ generalizing e ρ <;> simp [realizesAux, *]
private lemma update_congr_of_ne {ρ₁ ρ₂ : ℕ → ℕ} {y n : ℕ} {ψ : HAFormula}
    (h : ∀ x, x ≠ y ∧ ψ.HasFreeVar x → ρ₁ x = ρ₂ x) :
    ∀ z, ψ.HasFreeVar z → Function.update ρ₁ y n z = Function.update ρ₂ y n z := fun z hz ↦
  if hzy : z = y then (by subst hzy; simp only [Function.update_self])
  else (by simp only [Function.update_of_ne hzy]; exact h z ⟨hzy, hz⟩)
private lemma realizesAux_congr (withProv : Bool) {e : A} {ρ₁ ρ₂ : ℕ → ℕ} {φ : HAFormula}
    (h : ∀ x, φ.HasFreeVar x → ρ₁ x = ρ₂ x) :
    realizesAux withProv e ρ₁ φ ↔ realizesAux withProv e ρ₂ φ := by
  induction φ generalizing e ρ₁ ρ₂ with
  | eq _ _ =>
    simp only [realizesAux]
    rw [HATerm.eval_congr fun x hx ↦ h x (.inl hx), HATerm.eval_congr fun x hx ↦ h x (.inr hx)]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr (ih₁ fun x hx ↦ h x (.inl hx)) (ih₂ fun x hx ↦ h x (.inr hx))
  | or _ _ ih₁ ih₂ =>
    simp only [realizesAux, HAFormula.substEnv_congr fun x hx ↦ h x (.inl hx),
      HAFormula.substEnv_congr fun x hx ↦ h x (.inr hx)]
    exact or_congr (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ih₁ fun x hx ↦ h x (.inl hx)) (exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ ih₂ fun x hx ↦ h x (.inr hx))
  | imp _ _ ih₁ ih₂ =>
    simp only [realizesAux, HAFormula.substEnv_congr fun x hx ↦ h x (.inl hx)]
    refine forall_congr' fun _ ↦ ?_; rw [ih₁ fun x hx ↦ h x (.inl hx)]
    exact imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun _ ↦ and_congr_right fun _ ↦ ih₂ fun x hx ↦ h x (.inr hx)
  | all _ _ ih =>
    exact forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      ih (update_congr_of_ne h)
  | ex _ _ ih =>
    refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [HAFormula.substEnv_congr (update_congr_of_ne h)]
    exact and_congr_left fun _ ↦ ih (update_congr_of_ne h)
private lemma update_subst_comm {ρ : ℕ → ℕ} {x y n : ℕ} {t : HATerm}
    (hyx : y ≠ x) (hty : ¬ t.HasFreeVar y) :
    Function.update (Function.update ρ y n) x (t.eval (Function.update ρ y n)) =
      Function.update (Function.update ρ x (t.eval ρ)) y n := by
  have hev : t.eval (Function.update ρ y n) = t.eval ρ :=
    HATerm.eval_congr fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hty hz) n ρ
  rw [hev]; exact (Function.update_comm (Ne.symm hyx) (t.eval ρ) n ρ).symm
private lemma realizesAux_subst (withProv : Bool) {e : A} {ρ : ℕ → ℕ} {x : ℕ} {t : HATerm}
    {φ : HAFormula} (hfree : φ.IsFreeFor x t) :
    realizesAux withProv e ρ (φ.subst x t) ↔
      realizesAux withProv e (Function.update ρ x (t.eval ρ)) φ := by
  induction φ generalizing e ρ with
  | eq _ _ => simp [realizesAux, HATerm.eval_subst]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr (ih₁ hfree.1) (ih₂ hfree.2)
  | or _ _ ih₁ ih₂ =>
    simp only [HAFormula.subst, realizesAux, haProvable_substEnv_subst_iff hfree.1 ρ,
      haProvable_substEnv_subst_iff hfree.2 ρ]
    exact or_congr
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ih₁ hfree.1)
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ih₂ hfree.2)
  | imp _ _ ih₁ ih₂ =>
    simp only [HAFormula.subst, realizesAux, haProvable_substEnv_subst_iff hfree.1 ρ]
    refine forall_congr' fun _ ↦ imp_congr (ih₁ hfree.1)
      (imp_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ih₂ hfree.2)
  | all y ψ ih =>
    by_cases hyx : y = x
    · subst hyx; simp [realizesAux]
    · simp only [HAFormula.subst, hyx, ↓reduceIte, realizesAux]
      refine forall_congr' fun n ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
      by_cases hψx : ψ.HasFreeVar x
      · obtain ⟨hty, hψ⟩ := hfree ⟨hyx, hψx⟩; rw [ih hψ, update_subst_comm hyx hty]
      · rw [HAFormula.subst_of_not_hasFreeVar hψx]
        exact realizesAux_congr withProv (update_congr_of_ne fun z ⟨_, hz⟩ ↦
          (Function.update_of_ne (by rintro rfl; exact hψx hz) (t.eval ρ) ρ).symm)
  | ex y ψ ih =>
    by_cases hyx : y = x
    · subst hyx; simp [realizesAux]
    · simp only [HAFormula.subst, hyx, ↓reduceIte, realizesAux]
      refine exists_congr fun n ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
      by_cases hψx : ψ.HasFreeVar x
      · obtain ⟨hty, hψ⟩ := hfree ⟨hyx, hψx⟩
        rw [ih hψ, haProvable_substEnv_subst_iff hψ (Function.update ρ y n),
          update_subst_comm hyx hty]
      · rw [HAFormula.subst_of_not_hasFreeVar hψx]
        have hupd : ∀ z, ψ.HasFreeVar z → Function.update ρ y n z =
            Function.update (Function.update ρ x (t.eval ρ)) y n z :=
          update_congr_of_ne fun z ⟨_, hz⟩ ↦
            (Function.update_of_ne (by rintro rfl; exact hψx hz) (t.eval ρ) ρ).symm
        rw [HAFormula.substEnv_congr hupd]
        exact and_congr_left fun _ ↦ realizesAux_congr withProv hupd

/-- Coincidence lemma for `kleeneRealizes`. -/
theorem kleeneRealizes_congr {e : A} {ρ₁ ρ₂ : ℕ → ℕ} {φ : HAFormula}
    (h : ∀ x, φ.HasFreeVar x → ρ₁ x = ρ₂ x) :
    kleeneRealizes e ρ₁ φ ↔ kleeneRealizes e ρ₂ φ := by
  simp only [kleeneRealizes_iff_realizesAux]; exact realizesAux_congr false h

/-- Substitution invariance for `kleeneRealizes` under `φ.IsFreeFor x t`. -/
theorem kleeneRealizes_subst {e : A} {ρ : ℕ → ℕ} {x : ℕ} {t : HATerm} {φ : HAFormula}
    (hfree : φ.IsFreeFor x t) :
    kleeneRealizes e ρ (φ.subst x t) ↔ kleeneRealizes e (Function.update ρ x (t.eval ρ)) φ := by
  simp only [kleeneRealizes_iff_realizesAux]; exact realizesAux_subst false hfree

/-- Context realizability encoding a list of context assumptions `Γ : List HAFormula`
as a right-nested PCA pair `g : A`. -/
@[expose] def ctxRealizes (ρ : ℕ → ℕ) : List HAFormula → A → Prop
  | [], _ => True
  | γ :: Γ, g => ∃ r g', g = pair r g' ∧ kleeneRealizes r ρ γ ∧ ctxRealizes ρ Γ g'

private def ctxRealizesAux (withProv : Bool) (ρ : ℕ → ℕ) : List HAFormula → A → Prop
  | [], _ => True
  | γ :: Γ, g => ∃ r g', g = pair r g' ∧ realizesAux withProv r ρ γ ∧ ctxRealizesAux withProv ρ Γ g'
private lemma ctxRealizes_iff_aux {ρ : ℕ → ℕ} {Γ : List HAFormula} {g : A} :
    ctxRealizes ρ Γ g ↔ ctxRealizesAux false ρ Γ g := by
  induction Γ generalizing g <;>
    simp [ctxRealizes, ctxRealizesAux, kleeneRealizes_iff_realizesAux, *]
private lemma ctxRealizesAux_congr (withProv : Bool) {ρ₁ ρ₂ : ℕ → ℕ} {Γ : List HAFormula} {g : A}
    (h : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → ρ₁ x = ρ₂ x) :
    ctxRealizesAux withProv ρ₁ Γ g ↔ ctxRealizesAux withProv ρ₂ Γ g := by
  induction Γ generalizing g with
  | nil => rfl
  | cons γ Γ' ih =>
    exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr (realizesAux_congr withProv (h γ List.mem_cons_self))
        (ih fun δ hδ ↦ h δ (List.mem_cons_of_mem γ hδ))
private lemma ctxRealizesAux_congr_prov (withProv : Bool) {ρ₁ ρ₂ : ℕ → ℕ} {Γ : List HAFormula}
    {g : A} (h : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → ρ₁ x = ρ₂ x)
    (hg : ctxRealizesAux withProv ρ₁ Γ g)
    (hΓp : withProv = true → ∀ γ ∈ Γ, HAProvable [] (γ.substEnv ρ₁)) :
    ctxRealizesAux withProv ρ₂ Γ g ∧
      (withProv = true → ∀ γ ∈ Γ, HAProvable [] (γ.substEnv ρ₂)) :=
  ⟨(ctxRealizesAux_congr withProv h).mp hg, fun hw γ hγ ↦ by
    rw [HAFormula.substEnv_congr (fun x hx ↦ (h γ hγ x hx).symm)]; exact hΓp hw γ hγ⟩
private lemma ctxRealizesAux_restrict (withProv : Bool) {vs : List ℕ} {ρ : ℕ → ℕ}
    {Γ : List HAFormula} {g : A} (hΓ : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → x ∈ vs)
    (hg : ctxRealizesAux withProv ρ Γ g)
    (hΓp : withProv = true → ∀ γ ∈ Γ, HAProvable [] (γ.substEnv ρ)) :
    let ρ' : ℕ → ℕ := fun y ↦ if y ∈ vs then ρ y else 0
    ctxRealizesAux withProv ρ' Γ g ∧
      (withProv = true → ∀ γ ∈ Γ, HAProvable [] (γ.substEnv ρ')) :=
  ctxRealizesAux_congr_prov withProv (fun γ hγ x hx ↦ by simp [hΓ γ hγ x hx]) hg hΓp
private lemma ctxRealizesAux_update_of_fresh (withProv : Bool) {x : ℕ} {Γ : List HAFormula}
    {ρ : ℕ → ℕ} {g : A} (hfresh : ∀ γ ∈ Γ, ¬ γ.HasFreeVar x)
    (hg : ctxRealizesAux withProv ρ Γ g)
    (hΓp : withProv = true → ∀ γ ∈ Γ, HAProvable [] (γ.substEnv ρ)) (n : ℕ) :
    ctxRealizesAux withProv (Function.update ρ x n) Γ g ∧
      (withProv = true → ∀ γ ∈ Γ, HAProvable [] (γ.substEnv (Function.update ρ x n))) :=
  ctxRealizesAux_congr_prov withProv
    (fun γ hγ y hy ↦ (Function.update_of_ne (by rintro rfl; exact hfresh γ hγ hy) n ρ).symm)
    hg hΓp

/-! #### Modular Combinator Builders for Realizability Soundness -/

end KleeneRealizability

/-- PCA environment tuple encoding `ρ` on `vs : List ℕ` as a right-nested pair terminated by
`iComb`. -/
@[expose] def envCode (A : Type*) [PartialCombinatoryAlgebra A] : List ℕ → (ℕ → ℕ) → A
  | [], _ => iComb
  | x :: vs, ρ => pair (numeral (ρ x)) (envCode A vs ρ)

section KleeneRealizabilitySoundness
variable {A : Type*} [PartialCombinatoryAlgebra A]
private def varProjComb (y : ℕ) : List ℕ → A
  | [] => kApp (numeral 0)
  | x :: vs =>
    if y = x then fstComb
    else abst₁ (.app (.const (varProjComb y vs)) (.app (.const sndComb) (.var 0)))
private def EnvMatches (vs : List ℕ) (ρ : ℕ → ℕ) (env : A) : Prop :=
  ∀ y ∈ vs, papp (varProjComb (A := A) y vs) env = Part.some (numeral (ρ y))
private lemma envMatches_envCode (vs : List ℕ) (ρ : ℕ → ℕ) : EnvMatches vs ρ (envCode A vs ρ) := by
  induction vs with
  | nil => intro _ hy; exact False.elim (List.not_mem_nil hy)
  | cons x vs ih =>
    intro y hy; by_cases hyx : y = x
    · subst hyx; simp [varProjComb, envCode]
    · simp only [varProjComb, hyx, ↓reduceIte, envCode]
      exact Part.eq_some_iff.mpr
        (mem_papp_abst₁ (by simp [ih y ((List.mem_cons.mp hy).resolve_left hyx)]))
private lemma envMatches_cons {vs : List ℕ} {ρ : ℕ → ℕ} {env : A}
    (h : EnvMatches vs ρ env) (x n : ℕ) :
    EnvMatches (x :: vs) (Function.update ρ x n) (pair (numeral n) env) := by
  intro y hy; by_cases hyx : y = x
  · subst hyx; simp [varProjComb]
  · simp only [varProjComb, hyx, ↓reduceIte, Function.update_of_ne hyx]
    exact Part.eq_some_iff.mpr
      (mem_papp_abst₁ (by simp [h y ((List.mem_cons.mp hy).resolve_left hyx)]))
private def termCode (vs : List ℕ) : HATerm → A
  | .var y => varProjComb y vs
  | .zero => kApp (numeral 0)
  | .succ t => abst₁ (.app (.const succComb) (.app (.const (termCode vs t)) (.var 0)))
  | .add t₁ t₂ => abst₁ (.app (.app (.const addComb)
    (.app (.const (termCode vs t₁)) (.var 0))) (.app (.const (termCode vs t₂)) (.var 0)))
  | .mul t₁ t₂ => abst₁ (.app (.app (.const mulComb)
    (.app (.const (termCode vs t₁)) (.var 0))) (.app (.const (termCode vs t₂)) (.var 0)))
private lemma papp_termCode {vs : List ℕ} {ρ : ℕ → ℕ} {env : A}
    (henv : EnvMatches vs ρ env) {t : HATerm} (ht : ∀ y, t.HasFreeVar y → y ∈ vs) :
    papp (termCode (A := A) vs t) env = Part.some (numeral (t.eval ρ)) := by
  induction t with
  | var y => exact henv y (ht y rfl)
  | zero => simp [termCode]
  | succ _ ih => exact Part.eq_some_iff.mpr (mem_papp_abst₁ (by simp [ih ht, numeral_succ]))
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    exact Part.eq_some_iff.mpr (mem_papp_abst₁
      (by simp [ih₁ fun y hy ↦ ht y (.inl hy), ih₂ fun y hy ↦ ht y (.inr hy)]))
private def extendEnvComb : List ℕ → List ℕ → A
  | [], _ => iComb
  | z :: extra, vs =>
    let elem := if z ∈ vs then varProjComb z vs else kApp (numeral 0)
    abst₁ (.app (.app (.const pairComb) (.app (.const elem) (.var 0)))
      (.app (.const (extendEnvComb extra vs)) (.var 0)))
private lemma exists_papp_extendEnvComb (extra vs : List ℕ) {ρ : ℕ → ℕ} {env : A}
    (henv : EnvMatches vs ρ env) :
    ∃ env' ∈ papp (extendEnvComb extra vs) env,
      EnvMatches (extra ++ vs) (fun y ↦ if y ∈ vs then ρ y else 0) env' := by
  induction extra with
  | nil =>
    refine ⟨env, by simp [extendEnvComb], fun y hy ↦ ?_⟩
    simp only [List.nil_append] at hy; simp [hy, henv y hy]
  | cons z extra' ih =>
    rcases ih with ⟨env'', henv'', hmatch''⟩
    have helem : papp (if z ∈ vs then varProjComb z vs else kApp (numeral 0)) env =
        Part.some (numeral (if z ∈ vs then ρ z else 0)) := by
      by_cases hz : z ∈ vs <;> [simp [hz, henv z hz]; simp [hz]]
    refine ⟨pair (numeral (if z ∈ vs then ρ z else 0)) env'', ?_, ?_⟩
    · apply mem_papp_abst₁; simp [helem, Part.eq_some_iff.mpr henv'']
    · simpa using envMatches_cons hmatch'' z (if z ∈ vs then ρ z else 0)
private def withExtraEnv (extra vs : List ℕ) (e : A) : A :=
  abst₂ (.app (.app (.const e) (.app (.const (extendEnvComb extra vs)) (.var 0))) (.var 1))
private lemma mem_papp₂_withExtraEnv {extra vs : List ℕ} {e env g env' w : A}
    (henv' : env' ∈ papp (extendEnvComb extra vs) env) (hw : w ∈ papp₂ e env' g) :
    w ∈ papp₂ (withExtraEnv extra vs e) env g := by
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hw'⟩
  exact mem_papp₂_abst₂
    (by simp [Part.eq_some_iff.mpr henv', Part.eq_some_iff.mpr hu, Part.eq_some_iff.mpr hw'])
private def ctxProjComb (φ : HAFormula) : List HAFormula → A
  | [] => iComb
  | γ :: Γ =>
    if φ = γ then fstComb
    else abst₁ (.app (.const (ctxProjComb φ Γ)) (.app (.const sndComb) (.var 0)))
private lemma ctxProjComb_sound {R : A → HAFormula → Prop} {C : List HAFormula → A → Prop}
    (hC : ∀ γ Γ g, C (γ :: Γ) g → ∃ r g', g = pair r g' ∧ R r γ ∧ C Γ g')
    {Γ : List HAFormula} {φ : HAFormula} (hmem : φ ∈ Γ) {g : A} (hg : C Γ g) :
    ∃ w ∈ papp (ctxProjComb φ Γ) g, R w φ := by
  induction Γ generalizing g with
  | nil => exact False.elim (List.not_mem_nil hmem)
  | cons γ Γ' ih =>
    rcases hC γ Γ' g hg with ⟨r, g', rfl, hr, hg'⟩
    by_cases hφγ : φ = γ
    · subst hφγ; exact ⟨r, by simp [ctxProjComb], hr⟩
    · obtain ⟨w, hw, hwφ⟩ := ih ((List.mem_cons.mp hmem).resolve_left hφγ) hg'
      refine ⟨w, ?_, hwφ⟩
      simp only [ctxProjComb, hφγ, ↓reduceIte]
      exact mem_papp_abst₁ (by simp [Part.eq_some_iff.mpr hw])
private def callPairComb (e : A) : A :=
  abst₁ (.app (.app (.const e) (.app (.const fstComb) (.var 0))) (.app (.const sndComb) (.var 0)))
private lemma mem_papp_callPairComb {e x y w : A} (hw : w ∈ papp₂ e x y) :
    w ∈ papp (callPairComb e) (pair x y) := by
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hw'⟩
  exact mem_papp_abst₁ (by simp [Part.eq_some_iff.mpr hu, Part.eq_some_iff.mpr hw'])
private def letApp₂ (e₀ : A) (t : PCATerm A 3) : A :=
  abst₂ (.app (.app (.app (.const (abst₃ t)) (.var 0)) (.var 1))
    (.app (.app (.const e₀) (.var 0)) (.var 1)))
private lemma mem_papp₂_letApp₂ {e₀ : A} {t : PCATerm A 3} {env g u w : A}
    (h₀ : u ∈ papp₂ e₀ env g) (hw : w ∈ t.eval ![env, g, u]) : w ∈ papp₂ (letApp₂ e₀ t) env g := by
  rcases mem_papp₂_iff.mp h₀ with ⟨v₀, hv₀, hu⟩; apply mem_papp₂_abst₂
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, pappPart_some_some, Part.eq_some_iff.mpr hv₀,
    Part.eq_some_iff.mpr hu, pappPart_papp_some, papp₂_abst₃]
  exact mem_papp_abst₃App₂ hw
private def binApp₂ (op e₁ e₂ : A) : A :=
  letApp₂ e₁ (.app (.app (.const op) (.var 2)) (.app (.app (.const e₂) (.var 0)) (.var 1)))
private lemma mem_papp₂_binApp₂ {op e₁ e₂ env g w₁ w₂ w : A}
    (h₁ : w₁ ∈ papp₂ e₁ env g) (h₂ : w₂ ∈ papp₂ e₂ env g) (hw : w ∈ papp₂ op w₁ w₂) :
    w ∈ papp₂ (binApp₂ op e₁ e₂) env g := by
  rcases mem_papp₂_iff.mp h₂ with ⟨u₂, hu₂, hw₂⟩
  exact mem_papp₂_letApp₂ h₁
    (by simp [Part.eq_some_iff.mpr hu₂, Part.eq_some_iff.mpr hw₂, Part.eq_some_iff.mpr hw])

/-! #### Unified Abstract Kleene & $q$-Realizability Soundness Theorem -/

private lemma mem_appL {α : Type*} {a : α} {l₁ l₂ : List α} (h : a ∈ l₁) : a ∈ l₁ ++ l₂ :=
  List.mem_append_left _ h
private lemma mem_appR {α : Type*} {a : α} {l₁ l₂ : List α} (h : a ∈ l₂) : a ∈ l₁ ++ l₂ :=
  List.mem_append_right _ h
private lemma mem_fv {x : ℕ} {φ : HAFormula} (h : φ.HasFreeVar x) : x ∈ φ.freeVars :=
  HAFormula.mem_freeVars_iff.mpr h
private lemma mem_tfv {x : ℕ} {t : HATerm} (h : t.HasFreeVar x) : x ∈ t.freeVars :=
  HATerm.mem_freeVars_iff.mpr h
private lemma update_update_succ (ρ : ℕ → ℕ) (x k : ℕ) :
    Function.update (Function.update ρ x k) x
      ((HATerm.succ (.var x)).eval (Function.update ρ x k)) =
      Function.update ρ x (k + 1) := by ext z; by_cases h : z = x <;> simp [h]
private lemma paInd_step_prov {x : ℕ} {φ : HAFormula} {ρ : ℕ → ℕ}
    (hstep : HAProvable [] ((HAFormula.all x (.imp φ (φ.subst x (.succ (.var x))))).substEnv ρ))
    {k : ℕ} (hk : HAProvable [] (φ.substEnv (Function.update ρ x k))) :
    HAProvable [] (φ.substEnv (Function.update ρ x (k + 1))) := by
  let σ : ℕ → HATerm := Function.update (fun y ↦ .numeral (ρ y)) x (.var x)
  have hallk := HAProvable.allE hstep (t := .numeral k)
    (HAFormula.isFreeFor_of_closed_term (HATerm.not_hasFreeVar_numeral · k) _)
  change HAProvable []
    (((HAFormula.imp φ (φ.subst x (.succ (.var x)))).substMap σ).subst x (.numeral k)) at hallk
  rw [substMap_subst_of_closed (by simp [σ]) (fun z hzx ↦ by simp [σ, hzx])] at hallk
  have hupdσ : Function.update σ x (.numeral k) =
      fun y ↦ HATerm.numeral (Function.update ρ x k y) := by
        ext z; by_cases h : z = x <;> simp [σ, h]
  rw [hupdσ] at hallk
  have himp := HAProvable.impE hallk hk
  change HAProvable [] ((φ.subst x (.succ (.var x))).substEnv (Function.update ρ x k)) at himp
  rw [haProvable_substEnv_subst_iff (HAFormula.isFreeFor_succ_var x φ)
    (Function.update ρ x k), update_update_succ] at himp
  exact himp
private def RealizesSound (withProv : Bool) (vs : List ℕ) (Γ : List HAFormula)
    (φ : HAFormula) (e : A) : Prop :=
  ∀ (ρ : ℕ → ℕ) (env g : A), EnvMatches vs ρ env → ctxRealizesAux withProv ρ Γ g →
    (withProv = true → ∀ γ ∈ Γ, HAProvable [] (γ.substEnv ρ)) →
    ∃ w ∈ papp₂ e env g,
      realizesAux withProv w ρ φ ∧ (withProv = true → HAProvable [] (φ.substEnv ρ))
private lemma withExtraEnv_sound (withProv : Bool) (extra vs : List ℕ) {Γ : List HAFormula}
    {φ : HAFormula} {e : A} (hΓ : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → x ∈ vs)
    (hφ : ∀ x, φ.HasFreeVar x → x ∈ vs) (he : RealizesSound withProv (extra ++ vs) Γ φ e) :
    RealizesSound withProv vs Γ φ (withExtraEnv extra vs e) := by
  intro ρ env g henv hg hΓp
  obtain ⟨env', henv', hmatch'⟩ := exists_papp_extendEnvComb extra vs henv
  obtain ⟨hg', hΓp'⟩ := ctxRealizesAux_restrict withProv hΓ hg hΓp
  obtain ⟨w, hw, hwφ, hwp⟩ := he _ env' g hmatch' hg' hΓp'
  have hcongr : ∀ x, φ.HasFreeVar x → (if x ∈ vs then ρ x else 0) = ρ x :=
    fun x hx ↦ by simp [hφ x hx]
  exact ⟨w, mem_papp₂_withExtraEnv henv' hw, (realizesAux_congr withProv hcongr).mp hwφ,
    fun hw' ↦ by have hwp' := hwp hw'; rwa [HAFormula.substEnv_congr hcongr] at hwp'⟩
private lemma axiom_realizesAux (withProv : Bool) (vs : List ℕ) {Γ : List HAFormula}
    {φ : HAFormula} (hprov : HAProvable [] φ)
    (hreal : ∀ ρ : ℕ → ℕ, realizesAux withProv (iComb : A) ρ φ) :
    ∃ e : A, RealizesSound withProv vs Γ φ e :=
  ⟨abst₂ (.const (iComb : A)), fun ρ _ _ _ _ _ ↦ ⟨(iComb : A), mem_papp₂_abst₂ (by simp),
    hreal ρ, fun _ ↦ haProvable_substEnv_nil hprov ρ (fun _ hm ↦ False.elim (List.not_mem_nil hm))⟩⟩
private lemma proj_sound (withProv : Bool) (extra vs : List ℕ) {Γ : List HAFormula}
    {φ ψ : HAFormula} (proj : A) {e₁ : A} (hΓ : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → x ∈ vs)
    (hψ : ∀ x, ψ.HasFreeVar x → x ∈ vs) (hprov : HAProvable Γ ψ)
    (he₁ : RealizesSound withProv (extra ++ vs) Γ φ e₁)
    (hstep : ∀ (ρ' : ℕ → ℕ) (w : A), realizesAux withProv w ρ' φ →
      ∃ u ∈ papp proj w, realizesAux withProv u ρ' ψ) :
    RealizesSound withProv vs Γ ψ
      (withExtraEnv extra vs (letApp₂ e₁ (.app (.const proj) (.var 2)))) :=
  withExtraEnv_sound withProv extra vs hΓ hψ fun ρ' env' g hmatch' hg' hΓp' ↦ by
    obtain ⟨w, hw, hwφ, _⟩ := he₁ ρ' env' g hmatch' hg' hΓp'
    obtain ⟨u, hu, huψ⟩ := hstep ρ' w hwφ
    exact ⟨u, mem_papp₂_letApp₂ hw (by simp [Part.eq_some_iff.mpr hu]), huψ,
      fun hw' ↦ haProvable_substEnv_nil hprov ρ' (hΓp' hw')⟩
private lemma haProvable_realizesAux (withProv : Bool) {Γ : List HAFormula} {φ : HAFormula}
    (h : HAProvable Γ φ) :
    ∀ (vs : List ℕ), (∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → x ∈ vs) →
      (∀ x, φ.HasFreeVar x → x ∈ vs) → ∃ e : A, RealizesSound withProv vs Γ φ e := by
  induction h with
  | @ax Γ φ hmem =>
    intro vs _ _
    exact ⟨abst₂ (.app (.const (ctxProjComb φ Γ)) (.var 1)), fun ρ _ g _ hg hΓp ↦
      let ⟨w, hw, hwφ⟩ := ctxProjComb_sound (R := fun r γ ↦ realizesAux withProv r ρ γ)
        (C := ctxRealizesAux withProv ρ) (fun _ _ _ h ↦ h) hmem hg
      ⟨w, mem_papp₂_abst₂ (by simp [Part.eq_some_iff.mpr hw]), hwφ, fun hw' ↦ hΓp hw' φ hmem⟩⟩
  | botE _ ih =>
    intro vs hΓ _; obtain ⟨e₁, he₁⟩ := ih vs hΓ (fun _ h ↦ h.elim)
    exact ⟨e₁, fun ρ env g henv hg hΓp ↦ False.elim (he₁ ρ env g henv hg hΓp).choose_spec.2.1⟩
  | @andI Γ φ ψ _ _ ih₁ ih₂ =>
    intro vs hΓ hφψ
    obtain ⟨e₁, he₁⟩ := ih₁ vs hΓ fun x hx ↦ hφψ x (.inl hx)
    obtain ⟨e₂, he₂⟩ := ih₂ vs hΓ fun x hx ↦ hφψ x (.inr hx)
    exact ⟨binApp₂ pairComb e₁ e₂, fun ρ env g henv hg hΓp ↦
      let ⟨w₁, hw₁, hr₁, hp₁⟩ := he₁ ρ env g henv hg hΓp
      let ⟨w₂, hw₂, hr₂, hp₂⟩ := he₂ ρ env g henv hg hΓp
      ⟨pair w₁ w₂, mem_papp₂_binApp₂ hw₁ hw₂ (by simp), ⟨w₁, w₂, rfl, hr₁, hr₂⟩,
        fun hw ↦ .andI (hp₁ hw) (hp₂ hw)⟩⟩
  | @andEL Γ φ ψ h₁ ih =>
    intro vs hΓ hφ
    obtain ⟨e₁, he₁⟩ := ih (ψ.freeVars ++ vs) (fun γ hγ x hx ↦ mem_appR (hΓ γ hγ x hx))
      fun x hx ↦ hx.elim (fun h ↦ mem_appR (hφ x h)) (fun h ↦ mem_appL (mem_fv h))
    exact ⟨_, proj_sound withProv ψ.freeVars vs fstComb hΓ hφ (.andEL h₁) he₁
      fun _ _ h ↦ by rcases h with ⟨a, _, rfl, ha, _⟩; exact ⟨a, by simp, ha⟩⟩
  | @andER Γ φ ψ h₁ ih =>
    intro vs hΓ hψ
    obtain ⟨e₁, he₁⟩ := ih (φ.freeVars ++ vs) (fun γ hγ x hx ↦ mem_appR (hΓ γ hγ x hx))
      fun x hx ↦ hx.elim (fun h ↦ mem_appL (mem_fv h)) (fun h ↦ mem_appR (hψ x h))
    exact ⟨_, proj_sound withProv φ.freeVars vs sndComb hΓ hψ (.andER h₁) he₁
      fun _ _ h ↦ by rcases h with ⟨_, b, rfl, _, hb⟩; exact ⟨b, by simp, hb⟩⟩
  | @orIL Γ φ ψ _ ih =>
    intro vs hΓ hφψ; obtain ⟨e₁, he₁⟩ := ih vs hΓ fun x hx ↦ hφψ x (.inl hx)
    exact ⟨letApp₂ e₁ (.app (.app (.const pairComb) (.const trueComb)) (.var 2)),
      fun ρ env g henv hg hΓp ↦ let ⟨a, ha, hr, hp⟩ := he₁ ρ env g henv hg hΓp
        ⟨pair trueComb a, mem_papp₂_letApp₂ ha (by simp), .inl ⟨a, rfl, hr, hp⟩,
          fun hw ↦ .orIL (hp hw)⟩⟩
  | @orIR Γ φ ψ _ ih =>
    intro vs hΓ hφψ; obtain ⟨e₂, he₂⟩ := ih vs hΓ fun x hx ↦ hφψ x (.inr hx)
    exact ⟨letApp₂ e₂ (.app (.app (.const pairComb) (.const falseComb)) (.var 2)),
      fun ρ env g henv hg hΓp ↦ let ⟨b, hb, hr, hp⟩ := he₂ ρ env g henv hg hΓp
        ⟨pair falseComb b, mem_papp₂_letApp₂ hb (by simp), .inr ⟨b, rfl, hr, hp⟩,
          fun hw ↦ .orIR (hp hw)⟩⟩
  | @orE Γ φ ψ χ _ _ _ ih₀ ih₁ ih₂ =>
    intro vs hΓ hχ; let extra := φ.freeVars ++ ψ.freeVars; let vs' := extra ++ vs
    have hΓ' : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → x ∈ vs' := fun γ hγ x hx ↦ mem_appR (hΓ γ hγ x hx)
    have hφ' : ∀ x, φ.HasFreeVar x → x ∈ vs' := fun x hx ↦ mem_appL (mem_appL (mem_fv hx))
    have hψ' : ∀ x, ψ.HasFreeVar x → x ∈ vs' := fun x hx ↦ mem_appL (mem_appR (mem_fv hx))
    obtain ⟨e₀, he₀⟩ := ih₀ vs' hΓ' fun x hx ↦ hx.elim (hφ' x) (hψ' x)
    obtain ⟨e₁, he₁⟩ := ih₁ vs' (fun γ hγ x hx ↦ (List.mem_cons.mp hγ).elim
      (fun heq ↦ hφ' x (heq ▸ hx)) (fun hm ↦ hΓ' γ hm x hx)) (fun x hx ↦ mem_appR (hχ x hx))
    obtain ⟨e₂, he₂⟩ := ih₂ vs' (fun γ hγ x hx ↦ (List.mem_cons.mp hγ).elim
      (fun heq ↦ hψ' x (heq ▸ hx)) (fun hm ↦ hΓ' γ hm x hx)) (fun x hx ↦ mem_appR (hχ x hx))
    let comb := letApp₂ e₀ (.app (.app (.app (.app (.const fstComb) (.var 2))
      (.const (callPairComb e₁))) (.const (callPairComb e₂))) (.app (.app (.const pairComb)
        (.var 0)) (.app (.app (.const pairComb) (.app (.const sndComb) (.var 2))) (.var 1))))
    refine ⟨withExtraEnv extra vs comb,
      withExtraEnv_sound withProv extra vs hΓ hχ fun ρ' env' g hmatch' hg' hΓp' ↦ ?_⟩
    obtain ⟨p, hp, hdisj, _⟩ := he₀ ρ' env' g hmatch' hg' hΓp'
    rcases hdisj with ⟨a, rfl, ha, hφp⟩ | ⟨b, rfl, hb, hψp⟩
    · obtain ⟨w, hw, hwχ, hχp⟩ := he₁ ρ' env' (pair a g) hmatch' ⟨a, g, rfl, ha, hg'⟩
        fun hw γ hγ ↦ (List.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hφp hw) (hΓp' hw γ)
      exact ⟨w, mem_papp₂_letApp₂ hp
        (by simp [Part.eq_some_iff.mpr (mem_papp_callPairComb hw)]), hwχ, hχp⟩
    · obtain ⟨w, hw, hwχ, hχp⟩ := he₂ ρ' env' (pair b g) hmatch' ⟨b, g, rfl, hb, hg'⟩
        fun hw γ hγ ↦ (List.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hψp hw) (hΓp' hw γ)
      exact ⟨w, mem_papp₂_letApp₂ hp
        (by simp [Part.eq_some_iff.mpr (mem_papp_callPairComb hw)]), hwχ, hχp⟩
  | @impI Γ φ ψ h₁ ih =>
    intro vs hΓ hφψ
    obtain ⟨e₁, he₁⟩ := ih vs (fun γ hγ x hx ↦ (List.mem_cons.mp hγ).elim
      (fun heq ↦ hφψ x (.inl (heq ▸ hx))) (fun hm ↦ hΓ γ hm x hx)) fun x hx ↦ hφψ x (.inr hx)
    let t : PCATerm A 3 :=
      .app (.app (.const e₁) (.var 0)) (.app (.app (.const pairComb) (.var 2)) (.var 1))
    exact ⟨abst₃ t, fun ρ env g henv hg hΓp ↦ ⟨abst₃App₂ t env g, by simp, fun a ha hφp ↦
      let ⟨w, hw, hwψ, _⟩ := he₁ ρ env (pair a g) henv ⟨a, g, rfl, ha, hg⟩
        fun hw γ hγ ↦ (List.mem_cons.mp hγ).elim (fun heq ↦ heq ▸ hφp hw) (hΓp hw γ)
      let ⟨u, hu, hw'⟩ := mem_papp₂_iff.mp hw
      ⟨w, mem_papp_abst₃App₂
        (by simp [t, Part.eq_some_iff.mpr hu, Part.eq_some_iff.mpr hw']), hwψ⟩,
      fun hw ↦ haProvable_substEnv_nil (.impI h₁) ρ (hΓp hw)⟩⟩
  | @impE Γ φ ψ h₁ h₂ ih₁ ih₂ =>
    intro vs hΓ hψ; let vs' := φ.freeVars ++ vs
    have hΓ' : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → x ∈ vs' := fun γ hγ x hx ↦ mem_appR (hΓ γ hγ x hx)
    have hφ' : ∀ x, φ.HasFreeVar x → x ∈ vs' := fun x hx ↦ mem_appL (mem_fv hx)
    obtain ⟨e₁, he₁⟩ := ih₁ vs' hΓ' fun x hx ↦ hx.elim (hφ' x) fun h ↦ mem_appR (hψ x h)
    obtain ⟨e₂, he₂⟩ := ih₂ vs' hΓ' hφ'
    exact ⟨withExtraEnv φ.freeVars vs (binApp₂ iComb e₁ e₂),
      withExtraEnv_sound withProv φ.freeVars vs hΓ hψ fun ρ' env' g hmatch' hg' hΓp' ↦
        let ⟨f, hf, hfun, _⟩ := he₁ ρ' env' g hmatch' hg' hΓp'
        let ⟨a, ha, haφ, hφp⟩ := he₂ ρ' env' g hmatch' hg' hΓp'
        let ⟨w, hw, hwψ⟩ := hfun a haφ hφp
        ⟨w, mem_papp₂_binApp₂ hf ha (by simp [Part.eq_some_iff.mpr hw]), hwψ,
          fun hw' ↦ haProvable_substEnv_nil (.impE h₁ h₂) ρ' (hΓp' hw')⟩⟩
  | @allI Γ x φ h₁ hfresh ih =>
    intro vs hΓ hall
    obtain ⟨e₁, he₁⟩ := ih (x :: vs) (fun γ hγ y hy ↦ List.mem_cons_of_mem x (hΓ γ hγ y hy))
      fun y hy ↦ if hyx : y = x then (by subst hyx; exact List.mem_cons_self)
        else List.mem_cons_of_mem x (hall y ⟨hyx, hy⟩)
    let t : PCATerm A 3 :=
      .app (.app (.const e₁) (.app (.app (.const pairComb) (.var 2)) (.var 0))) (.var 1)
    exact ⟨abst₃ t, fun ρ env g henv hg hΓp ↦ ⟨abst₃App₂ t env g, by simp, fun n ↦
      let ⟨hg', hΓp'⟩ := ctxRealizesAux_update_of_fresh withProv hfresh hg hΓp n
      let ⟨w, hw, hwφ, _⟩ := he₁ (Function.update ρ x n) (pair (numeral n) env) g
        (envMatches_cons henv x n) hg' hΓp'
      let ⟨v, hv, hw'⟩ := mem_papp₂_iff.mp hw
      ⟨w, mem_papp_abst₃App₂
        (by simp [t, Part.eq_some_iff.mpr hv, Part.eq_some_iff.mpr hw']), hwφ⟩,
      fun hw ↦ haProvable_substEnv_nil (.allI h₁ hfresh) ρ (hΓp hw)⟩⟩
  | @allE Γ x φ t h₁ hfree ih =>
    intro vs hΓ hsubst; let vs' := t.freeVars ++ vs; let tc : A := termCode vs' t
    obtain ⟨e₁, he₁⟩ := ih vs' (fun γ hγ y hy ↦ mem_appR (hΓ γ hγ y hy))
      fun y ⟨hyx, hy⟩ ↦ mem_appR (hsubst y (HAFormula.hasFreeVar_subst_of_ne hyx hy))
    refine ⟨withExtraEnv t.freeVars vs (letApp₂ e₁ (.app (.var 2) (.app (.const tc) (.var 0)))),
      withExtraEnv_sound withProv t.freeVars vs hΓ hsubst fun ρ' env' g hmatch' hg' hΓp' ↦ ?_⟩
    obtain ⟨f, hf, hfun, _⟩ := he₁ ρ' env' g hmatch' hg' hΓp'
    have htc : numeral (t.eval ρ') ∈ papp tc env' :=
      Part.eq_some_iff.mp (papp_termCode hmatch' fun y hy ↦ mem_appL (mem_tfv hy))
    obtain ⟨w, hw, hwφ⟩ := hfun (t.eval ρ'); rw [← realizesAux_subst withProv hfree] at hwφ
    exact ⟨w, mem_papp₂_letApp₂ hf (by simp [Part.eq_some_iff.mpr htc, Part.eq_some_iff.mpr hw]),
      hwφ, fun hw' ↦ haProvable_substEnv_nil (.allE h₁ hfree) ρ' (hΓp' hw')⟩
  | @exI Γ x φ t hfree h₁ ih =>
    intro vs hΓ hex; let vs' := t.freeVars ++ vs; let tc : A := termCode vs' t
    obtain ⟨e₁, he₁⟩ := ih vs' (fun γ hγ y hy ↦ mem_appR (hΓ γ hγ y hy)) fun y hy ↦
      (HAFormula.hasFreeVar_subst_elim hy).elim (fun ⟨hyx, hφy⟩ ↦ mem_appR (hex y ⟨hyx, hφy⟩))
        (fun hty ↦ mem_appL (mem_tfv hty))
    exact ⟨withExtraEnv t.freeVars vs
        (letApp₂ e₁ (.app (.app (.const pairComb) (.app (.const tc) (.var 0))) (.var 2))),
      withExtraEnv_sound withProv t.freeVars vs hΓ hex fun ρ' env' g hmatch' hg' hΓp' ↦
        let ⟨w, hw, hwsubst, hpsubst⟩ := he₁ ρ' env' g hmatch' hg' hΓp'
        let htc : numeral (t.eval ρ') ∈ papp tc env' :=
          Part.eq_some_iff.mp (papp_termCode hmatch' fun y hy ↦ mem_appL (mem_tfv hy))
        ⟨pair (numeral (t.eval ρ')) w, mem_papp₂_letApp₂ hw (by simp [Part.eq_some_iff.mpr htc]),
          ⟨t.eval ρ', w, rfl, (realizesAux_subst withProv hfree).mp hwsubst,
            fun hw' ↦ (haProvable_substEnv_subst_iff hfree ρ').mp (hpsubst hw')⟩,
          fun hw' ↦ haProvable_substEnv_nil (.exI hfree h₁) ρ' (hΓp' hw')⟩⟩
  | @exE Γ x φ ψ _ _ hψ hfresh ih₀ ih₁ =>
    intro vs hΓ hψvs; let vs' := φ.freeVars ++ vs
    have hΓ' : ∀ γ ∈ Γ, ∀ y, γ.HasFreeVar y → y ∈ vs' := fun γ hγ y hy ↦ mem_appR (hΓ γ hγ y hy)
    have hφ' : ∀ y, φ.HasFreeVar y → y ∈ vs' := fun y hy ↦ mem_appL (mem_fv hy)
    obtain ⟨e₀, he₀⟩ := ih₀ vs' hΓ' fun y ⟨_, hy⟩ ↦ hφ' y hy
    obtain ⟨e₁, he₁⟩ := ih₁ (x :: vs') (fun γ hγ y hy ↦
      (List.mem_cons.mp hγ).elim (fun heq ↦ List.mem_cons_of_mem x (hφ' y (heq ▸ hy)))
        (fun hm ↦ List.mem_cons_of_mem x (hΓ' γ hm y hy)))
      fun y hy ↦ List.mem_cons_of_mem x (mem_appR (hψvs y hy))
    let comb := letApp₂ e₀ (.app (.app (.const e₁)
      (.app (.app (.const pairComb) (.app (.const fstComb) (.var 2))) (.var 0)))
      (.app (.app (.const pairComb) (.app (.const sndComb) (.var 2))) (.var 1)))
    refine ⟨withExtraEnv φ.freeVars vs comb,
      withExtraEnv_sound withProv φ.freeVars vs hΓ hψvs fun ρ' env' g hmatch' hg' hΓp' ↦ ?_⟩
    obtain ⟨p, hp, ⟨n, b, rfl, hb, hφp⟩, _⟩ := he₀ ρ' env' g hmatch' hg' hΓp'
    obtain ⟨hg'', hΓp''⟩ := ctxRealizesAux_update_of_fresh withProv hfresh hg' hΓp' n
    obtain ⟨w, hw, hwψ, hψp⟩ := he₁ (Function.update ρ' x n) (pair (numeral n) env') (pair b g)
      (envMatches_cons hmatch' x n) ⟨b, g, rfl, hb, hg''⟩
      fun hw δ hδ ↦ (List.mem_cons.mp hδ).elim (fun heq ↦ heq ▸ hφp hw) (hΓp'' hw δ)
    have hψcongr : ∀ y, ψ.HasFreeVar y → Function.update ρ' x n y = ρ' y := fun y hy ↦
      Function.update_of_ne (by rintro rfl; exact hψ hy) n ρ'
    obtain ⟨v₁, hv₁, hw'⟩ := mem_papp₂_iff.mp hw
    exact ⟨w, mem_papp₂_letApp₂ hp (by simp [Part.eq_some_iff.mpr hv₁, Part.eq_some_iff.mpr hw']),
      (realizesAux_congr withProv hψcongr).mp hwψ,
      fun hw' ↦ by have hψp' := hψp hw'; rwa [HAFormula.substEnv_congr hψcongr] at hψp'⟩
  | eqRefl => intro vs _ _; exact axiom_realizesAux withProv vs .eqRefl fun _ ↦ rfl
  | @eqSubst Γ t₁ t₂ x φ h₁ hfree₁ hfree₂ h₂ ih₁ ih₂ =>
    intro vs hΓ hsubst₂; let extra := t₁.freeVars ++ t₂.freeVars; let vs' := extra ++ vs
    have hΓ' : ∀ γ ∈ Γ, ∀ y, γ.HasFreeVar y → y ∈ vs' := fun γ hγ y hy ↦ mem_appR (hΓ γ hγ y hy)
    obtain ⟨e₁, he₁⟩ := ih₁ vs' hΓ' fun y hy ↦
      hy.elim (fun h ↦ mem_appL (mem_appL (mem_tfv h))) (fun h ↦ mem_appL (mem_appR (mem_tfv h)))
    obtain ⟨e₂, he₂⟩ := ih₂ vs' hΓ' fun y hy ↦ (HAFormula.hasFreeVar_subst_elim hy).elim
      (fun ⟨hyx, hφy⟩ ↦ mem_appR (hsubst₂ y (HAFormula.hasFreeVar_subst_of_ne hyx hφy)))
      (fun ht₁y ↦ mem_appL (mem_appL (mem_tfv ht₁y)))
    refine ⟨withExtraEnv extra vs (letApp₂ e₁ (.app (.app (.const e₂) (.var 0)) (.var 1))),
      withExtraEnv_sound withProv extra vs hΓ hsubst₂ fun ρ' env' g hmatch' hg' hΓp' ↦ ?_⟩
    obtain ⟨w₁, hw₁, heq, _⟩ := he₁ ρ' env' g hmatch' hg' hΓp'
    obtain ⟨w₂, hw₂, hwsubst, _⟩ := he₂ ρ' env' g hmatch' hg' hΓp'
    obtain ⟨v₂, hv₂, hw₂'⟩ := mem_papp₂_iff.mp hw₂
    rw [realizesAux_subst withProv hfree₁, heq, ← realizesAux_subst withProv hfree₂] at hwsubst
    exact ⟨w₂, mem_papp₂_letApp₂ hw₁
        (by simp [Part.eq_some_iff.mpr hv₂, Part.eq_some_iff.mpr hw₂']), hwsubst,
      fun hw' ↦ haProvable_substEnv_nil (.eqSubst h₁ hfree₁ hfree₂ h₂) ρ' (hΓp' hw')⟩
  | paZeroNeSucc =>
    intro vs _ _; exact axiom_realizesAux withProv vs .paZeroNeSucc fun _ a ha _ ↦ by
      simp only [realizesAux, HATerm.eval] at ha; omega
  | paSuccInj =>
    intro vs _ _; exact axiom_realizesAux withProv vs .paSuccInj fun _ a ha _ ↦
      ⟨a, by simp, by simp only [realizesAux, HATerm.eval] at ha ⊢; omega⟩
  | paAddZero =>
    intro vs _ _; exact axiom_realizesAux withProv vs .paAddZero fun _ ↦ Nat.add_zero _
  | paAddSucc => intro vs _ _; exact axiom_realizesAux withProv vs .paAddSucc fun _ ↦ rfl
  | paMulZero =>
    intro vs _ _; exact axiom_realizesAux withProv vs .paMulZero fun _ ↦ Nat.mul_zero _
  | paMulSucc =>
    intro vs _ _; exact axiom_realizesAux withProv vs .paMulSucc fun _ ↦ Nat.mul_succ _ _
  | @paInd Γ x φ h₀ h₁ ih₀ ih₁ =>
    intro vs hΓ hall
    have hbaseFree : ∀ y, (φ.subst x .zero).HasFreeVar y → y ∈ vs := fun y hy ↦
      (HAFormula.hasFreeVar_subst_elim hy).elim (fun ⟨hyx, hφy⟩ ↦ hall y ⟨hyx, hφy⟩) False.elim
    have hstepFree : ∀ y,
        (HAFormula.all x (.imp φ (φ.subst x (.succ (.var x))))).HasFreeVar y → y ∈ vs :=
      fun y ⟨hyx, hy⟩ ↦ hy.elim (fun h ↦ hall y ⟨hyx, h⟩) fun hsub ↦
        (HAFormula.hasFreeVar_subst_elim hsub).elim (fun ⟨_, h⟩ ↦ hall y ⟨hyx, h⟩)
          fun hs ↦ False.elim (hyx (by simpa using hs))
    obtain ⟨e₀, he₀⟩ := ih₀ vs hΓ hbaseFree; obtain ⟨e₁, he₁⟩ := ih₁ vs hΓ hstepFree
    refine ⟨binApp₂ recComb e₀ e₁, fun ρ env g henv hg hΓp ↦ ?_⟩
    obtain ⟨z₀, hz₀, hrz₀, hpz₀⟩ := he₀ ρ env g henv hg hΓp
    obtain ⟨fstep, hfstep, hrfstep, hpfstep⟩ := he₁ ρ env g henv hg hΓp
    refine ⟨recElem z₀ fstep, mem_papp₂_binApp₂ hz₀ hfstep (by simp), fun n ↦ ?_,
      fun hw ↦ haProvable_substEnv_nil (.paInd h₀ h₁) ρ (hΓp hw)⟩
    have hfree0 : φ.IsFreeFor x .zero :=
      HAFormula.isFreeFor_of_closed_term (fun _ h ↦ by simp at h) φ
    have hind : ∀ n : ℕ, ∃ bn ∈ papp (recElem z₀ fstep) (numeral n),
        realizesAux withProv bn (Function.update ρ x n) φ ∧
          (withProv = true → HAProvable [] (φ.substEnv (Function.update ρ x n))) := by
      intro m; induction m with
      | zero => exact ⟨z₀, by simp, by rwa [realizesAux_subst withProv hfree0] at hrz₀,
          fun hw ↦ (haProvable_substEnv_subst_iff hfree0 ρ).mp (hpz₀ hw)⟩
      | succ k ihk =>
        rcases ihk with ⟨rk, hrk, hrrk, hprk⟩
        obtain ⟨gk, hgk, hrgk⟩ := hrfstep k; obtain ⟨rk1, hrk1, hrrk1⟩ := hrgk rk hrrk hprk
        rw [realizesAux_subst withProv (HAFormula.isFreeFor_succ_var x φ),
          update_update_succ] at hrrk1
        exact ⟨rk1, mem_papp_recElem_succ k hrk (mem_papp₂_iff.mpr ⟨gk, hgk, hrk1⟩), hrrk1,
          fun hw ↦ paInd_step_prov (hpfstep hw) (hprk hw)⟩
    obtain ⟨bn, hbn, hrbn, _⟩ := hind n; exact ⟨bn, hbn, hrbn⟩
private lemma closed_realizesAux_sound (withProv : Bool) {φ : HAFormula}
    (h : HAProvable [] φ) (hcl : φ.IsClosed) :
    ∃ e : A, ∀ ρ : ℕ → ℕ, realizesAux withProv e ρ φ := by
  obtain ⟨e₀, he₀⟩ := haProvable_realizesAux (A := A) withProv h []
    (fun _ hm ↦ False.elim (List.not_mem_nil hm)) (fun x hx ↦ False.elim (hcl x hx))
  have henv : ∀ ρ, EnvMatches ([] : List ℕ) ρ (iComb : A) :=
    fun _ _ hm ↦ False.elim (List.not_mem_nil hm)
  obtain ⟨w₀, hw₀, _, _⟩ := he₀ (fun _ ↦ 0) iComb iComb (henv _) trivial (by simp)
  exact ⟨w₀, fun ρ ↦ let ⟨w, hw, hwφ, _⟩ := he₀ ρ iComb iComb (henv ρ) trivial (by simp)
    (Part.mem_unique hw hw₀) ▸ hwφ⟩

/-- Context realizability soundness for Heyting arithmetic over any PCA `A`. -/
theorem haProvable_kleeneRealizes_sound {Γ : List HAFormula} {φ : HAFormula}
    (h : HAProvable Γ φ) (vs : List ℕ)
    (hΓ : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → x ∈ vs) (hφ : ∀ x, φ.HasFreeVar x → x ∈ vs) :
    ∃ e : A, ∀ (ρ : ℕ → ℕ) (g : A),
      ctxRealizes ρ Γ g → ∃ w ∈ papp₂ e (envCode A vs ρ) g, kleeneRealizes w ρ φ :=
  (haProvable_realizesAux (A := A) false h vs hΓ hφ).imp fun _ he ρ g hg ↦
    let ⟨w, hw, hwφ, _⟩ := he ρ (envCode A vs ρ) g (envMatches_envCode vs ρ)
      (ctxRealizes_iff_aux.mp hg) (fun hfalse ↦ False.elim (Bool.false_ne_true hfalse))
    ⟨w, hw, kleeneRealizes_iff_realizesAux.mpr hwφ⟩

/-- Soundness of abstract Kleene realizability for intuitionistic Heyting arithmetic over
any partial combinatory algebra `A`. -/
theorem intuitionisticHeyting_realizability_sound {φ : HAFormula}
    (h : HAProvable [] φ) (hcl : φ.IsClosed) :
    ∃ e : A, ∀ ρ : ℕ → ℕ, kleeneRealizes e ρ φ :=
  (closed_realizesAux_sound (A := A) false h hcl).imp
    fun _ he ρ ↦ kleeneRealizes_iff_realizesAux.mpr (he ρ)

end KleeneRealizabilitySoundness

/-! ### 4. Consistency, Equational Truth, Semantic & Syntactic Disjunction/Existence Properties -/

/-- Consistency of Heyting arithmetic (`HA`): `⊥` is not provable from the empty context. -/
theorem ha_consistent : ¬ HAProvable [] .bot := fun h ↦
  (intuitionisticHeyting_realizability_sound (A := _root_.Realizability.KleeneFirst)
    h (fun _ hf ↦ hf)).elim fun _ he ↦ he (fun _ ↦ 0)

/-- Equational soundness of Heyting arithmetic: every provable equation `t₁ = t₂` holds in `ℕ`. -/
theorem ha_sound_eq {t₁ t₂ : HATerm} (h : HAProvable [] (.eq t₁ t₂)) (ρ : ℕ → ℕ) :
    t₁.eval ρ = t₂.eval ρ :=
  (haProvable_kleeneRealizes_sound (A := _root_.Realizability.KleeneFirst)
    h (t₁.freeVars ++ t₂.freeVars) (fun _ hm ↦ False.elim (List.not_mem_nil hm)) fun _ hx ↦
      hx.elim (fun h1 ↦ mem_appL (mem_tfv h1)) (fun h2 ↦ mem_appR (mem_tfv h2))).elim
    fun _ he ↦ (he ρ iComb trivial).choose_spec.2

/-- Semantic disjunction extraction from `kleeneRealizes` in any PCA. -/
theorem kleeneRealizes_or_elim {A : Type*} [PartialCombinatoryAlgebra A]
    {e : A} {ρ : ℕ → ℕ} {φ ψ : HAFormula} (h : kleeneRealizes e ρ (.or φ ψ)) :
    (∃ a : A, kleeneRealizes a ρ φ) ∨ (∃ b : A, kleeneRealizes b ρ ψ) :=
  h.elim (fun ⟨a, _, ha⟩ ↦ .inl ⟨a, ha⟩) (fun ⟨b, _, hb⟩ ↦ .inr ⟨b, hb⟩)

/-- Disjointness of Boolean disjunction realizer tags in any nontrivial PCA. -/
theorem kleeneRealizes_or_disjoint_tags {A : Type*} [PartialCombinatoryAlgebra A] [Nontrivial A]
    (a b : A) : pair trueComb a ≠ pair falseComb b :=
  fun h ↦ trueComb_ne_falseComb (by simpa using h : (trueComb : A) = falseComb ∧ a = b).1

/-- Semantic numerical witness extraction from `kleeneRealizes` in any PCA. -/
theorem kleeneRealizes_ex_elim {A : Type*} [PartialCombinatoryAlgebra A]
    {e : A} {ρ : ℕ → ℕ} {x : ℕ} {φ : HAFormula} (h : kleeneRealizes e ρ (.ex x φ)) :
    ∃ n : ℕ, ∃ b : A, kleeneRealizes b (Function.update ρ x n) φ :=
  let ⟨n, b, _, hb⟩ := h; ⟨n, b, hb⟩

/-- Uniqueness of the witness numeral encoded in an existential realizer over any nontrivial PCA. -/
theorem kleeneRealizes_ex_witness_unique {A : Type*} [PartialCombinatoryAlgebra A] [Nontrivial A]
    {e b₁ b₂ : A} {n₁ n₂ : ℕ} (h₁ : e = pair (numeral n₁) b₁) (h₂ : e = pair (numeral n₂) b₂) :
    n₁ = n₂ ∧ b₁ = b₂ :=
  have hp : (numeral n₁ : A) = numeral n₂ ∧ b₁ = b₂ := by simpa using h₁.symm.trans h₂
  ⟨by simpa using hp.1, hp.2⟩

/-- Kleene $q$-realizability `e ⊩^q_ρ φ` over a PCA `A`. -/
@[simp, expose] def qRealizes {A : Type*} [PartialCombinatoryAlgebra A]
    (e : A) (ρ : ℕ → ℕ) : HAFormula → Prop
  | .eq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .bot => False
  | .and φ ψ => ∃ a b, e = pair a b ∧ qRealizes a ρ φ ∧ qRealizes b ρ ψ
  | .or φ ψ =>
    (∃ a, e = pair trueComb a ∧ qRealizes a ρ φ ∧ HAProvable [] (φ.substEnv ρ)) ∨
      (∃ b, e = pair falseComb b ∧ qRealizes b ρ ψ ∧ HAProvable [] (ψ.substEnv ρ))
  | .imp φ ψ =>
    ∀ a, qRealizes a ρ φ → HAProvable [] (φ.substEnv ρ) → ∃ b ∈ papp e a, qRealizes b ρ ψ
  | .all x φ =>
    ∀ n : ℕ, ∃ b ∈ papp e (numeral n), qRealizes b (Function.update ρ x n) φ
  | .ex x φ =>
    ∃ n : ℕ, ∃ b, e = pair (numeral n) b ∧ qRealizes b (Function.update ρ x n) φ ∧
      HAProvable [] (φ.substEnv (Function.update ρ x n))

/-- Soundness of Kleene $q$-realizability for closed provable sentences of `HA` over any PCA `A`. -/
theorem intuitionisticHeyting_qRealizability_sound {A : Type*} [PartialCombinatoryAlgebra A]
    {φ : HAFormula} (h : HAProvable [] φ) (hcl : φ.IsClosed) :
    ∃ e : A, ∀ ρ : ℕ → ℕ, qRealizes e ρ φ :=
  have hiff : ∀ {e : A} {ρ : ℕ → ℕ} {ψ : HAFormula}, qRealizes e ρ ψ ↔ realizesAux true e ρ ψ :=
    fun {e ρ ψ} ↦ by induction ψ generalizing e ρ <;> simp [realizesAux, *]
  (closed_realizesAux_sound (A := A) true h hcl).imp fun _ he ρ ↦ hiff.mpr (he ρ)

/-- Syntactic Disjunction Property of Heyting arithmetic (`HA`). -/
theorem ha_disjunction_property {φ ψ : HAFormula} (hφ : φ.IsClosed) (hψ : ψ.IsClosed)
    (h : HAProvable [] (.or φ ψ)) : HAProvable [] φ ∨ HAProvable [] ψ :=
  (intuitionisticHeyting_qRealizability_sound (A := _root_.Realizability.KleeneFirst)
    h fun x hx ↦ hx.elim (hφ x) (hψ x)).elim fun _ he ↦
    (he (fun _ ↦ 0)).elim
      (fun ⟨_, _, _, hp⟩ ↦ .inl (by rwa [HAFormula.substEnv_of_isClosed hφ] at hp))
      (fun ⟨_, _, _, hp⟩ ↦ .inr (by rwa [HAFormula.substEnv_of_isClosed hψ] at hp))

/-- Syntactic Numerical Existence Property of Heyting arithmetic (`HA`). -/
theorem ha_numerical_existence_property {x : ℕ} {φ : HAFormula}
    (hx : ∀ y, φ.HasFreeVar y → y = x) (h : HAProvable [] (.ex x φ)) :
    ∃ n : ℕ, HAProvable [] (φ.subst x (.numeral n)) := by
  obtain ⟨_, he⟩ := intuitionisticHeyting_qRealizability_sound
    (A := _root_.Realizability.KleeneFirst) h fun y ⟨hyx, hy⟩ ↦ hyx (hx y hy)
  obtain ⟨n, _, _, _, hp⟩ := he (fun _ ↦ 0)
  refine ⟨n, ?_⟩; rwa [show φ.substEnv (Function.update (fun _ ↦ 0) x n) = φ.subst x (.numeral n)
    by rw [HAFormula.substEnv_def, HAFormula.subst_eq_substMap]
       exact HAFormula.substMap_congr fun y hy ↦ by obtain rfl : y = x := hx y hy; simp] at hp

/-! ### 5. Non-Vacuity and Sharpness Witnesses in Kleene's First PCA -/

/-- Non-vacuity witness: Kleene's first PCA `Realizability.KleeneFirst` is nontrivial. -/
theorem kleeneFirst_nontrivial_pca : ∃ (A : Type) (_ : PartialCombinatoryAlgebra A), Nontrivial A :=
  ⟨_root_.Realizability.KleeneFirst, inferInstance, inferInstance⟩

/-- Concrete realizability witness in `KleeneFirst`: `iComb` realizes `(0 = 0) → (0 = 0)`. -/
theorem kleeneFirst_zero_eq_zero_realizer : ∃ e : _root_.Realizability.KleeneFirst,
    ∀ ρ : ℕ → ℕ, kleeneRealizes e ρ (.imp (.eq .zero .zero) (.eq .zero .zero)) :=
  ⟨iComb, fun _ a _ ↦ ⟨a, by simp, rfl⟩⟩

/-- Sharpness witness: no element of `Realizability.KleeneFirst` realizes `⊥`. -/
theorem kleeneFirst_not_realizes_bot (ρ : ℕ → ℕ) :
    ¬ ∃ e : _root_.Realizability.KleeneFirst, kleeneRealizes e ρ .bot := fun ⟨_, h⟩ ↦ h

/-- Concrete arithmetic derivation witness in `HA`. -/
theorem ha_concrete_derivations :
    HAProvable [] (.eq (.add .zero .zero) .zero) ∧
      HAProvable [] (.ex 0 (.eq (.var 0) .zero)) ∧
      (∃ n : ℕ, HAProvable [] ((HAFormula.eq (.var 0) .zero).subst 0 (.numeral n))) :=
  ⟨.paAddZero, .exI (t := .zero) trivial .eqRefl,
    ha_numerical_existence_property (fun _ hy ↦ by simpa using hy)
      (.exI (t := .zero) trivial .eqRefl)⟩

end PaperLib.Logic.Realizability.Heyting
end
