module

public import PaperLib.Logic.Propositional.BasicLogic.Defs
public import PaperLib.Order.Lattice.ResiduatedTriangularNorm

/-!
# Propositional Basic Logic Syntax, Valuation Semantics, and Deductive Calculus

This module formalizes the propositional syntax, valuation semantics, and Hilbert-style deductive
calculus of Hájek's Basic Logic (`BLFormula` and `BLProvable`). Formulas over an atomic variable
type `P` are generated inductively from atoms, falsity `bot`, strong conjunction `conj`, and
implication `impl`, with truth `top`, negation `neg`, bi-implication `iff`, lattice meet `meet`,
and lattice join `join` defined as syntactic abbreviations. We develop functorial variable renaming
(`BLFormula.map`, `BLFormula.mapEquiv`), simultaneous syntactic substitution (`BLFormula.bind`),
numerical truth-value semantics on `[0, 1]` for arbitrary triangular norms (`BLFormula.eval`) with
existence and uniqueness, general algebraic semantics in arbitrary `BLAlgebra`s
(`BLFormula.evalBL`) with homomorphism compatibility (`BLHom.map_evalBL`, `BLEquiv.map_evalBL`),
and deductive closure, algebraic soundness, and syntactic consistency of `BLProvable`.

## Main declarations

- `PaperLib.BLFormula`: inductive syntax of propositional Basic Logic formulas over `P`, with
  derived connectives `PaperLib.BLFormula.top`, `PaperLib.BLFormula.neg`,
  `PaperLib.BLFormula.iff`, `PaperLib.BLFormula.meet`, and `PaperLib.BLFormula.join`.
- `PaperLib.BLFormula.map`, `PaperLib.BLFormula.mapEquiv`, `PaperLib.BLFormula.bind`: functorial
  variable renaming, induced formula equivalences, and simultaneous syntactic substitution.
- `PaperLib.BLFormula.eval`, `PaperLib.BLFormula.eq_eval_of_rules`,
  `PaperLib.BLFormula.existsUnique_eval`: `[0, 1]`-valued evaluation for a triangular norm `T` and
  its residuum `T.resid`, together with structural uniqueness.
- `PaperLib.BLFormula.evalBL`, `PaperLib.BLHom.map_evalBL`, `PaperLib.BLEquiv.map_evalBL`:
  evaluation in any `BLAlgebra` and compatibility with bundled BL-algebra homomorphisms and
  isomorphisms.
- `PaperLib.BLProvable`: Hilbert-style deductive provability `Γ ⊢ φ` from a theory `Γ`, together
  with cut (`PaperLib.BLProvable.of_forall_blProvable`), substitution/renaming invariance
  (`PaperLib.BLProvable.bind`, `PaperLib.BLProvable.map`), algebraic soundness
  (`PaperLib.BLProvable.evalBL_eq_one`, `PaperLib.BLProvable.evalBL_le`,
  `PaperLib.BLProvable.evalBL_eq_of_iff`), and consistency
  (`PaperLib.BLProvable.not_blProvable_empty_bot`).
-/

public section

namespace PaperLib

section Syntax

/-- Propositional formulas of Hájek's Basic Logic generated inductively from atomic propositional
variables `p : P`, the falsity constant `bot`, strong conjunction `conj`, and implication `impl`. -/
inductive BLFormula (P : Type*) : Type _ where
  /-- Atomic propositional formula corresponding to `p : P`. -/
  | atom : P → BLFormula P
  /-- Syntactic falsity constant `⊥`. -/
  | bot : BLFormula P
  /-- Strong (monoidal) conjunction `φ & ψ`. -/
  | conj : BLFormula P → BLFormula P → BLFormula P
  /-- Residuated implication `φ → ψ`. -/
  | impl : BLFormula P → BLFormula P → BLFormula P
  deriving DecidableEq

namespace BLFormula

variable {P Q R : Type*}

/-- Defined truth constant `⊤ := ⊥ → ⊥`. -/
@[expose]
def top : BLFormula P := impl bot bot

/-- Definitional unfolding of the truth constant `top = impl bot bot`. -/
@[grind =]
lemma top_def : (top : BLFormula P) = impl bot bot := rfl

/-- Defined syntactic negation `¬ φ := φ → ⊥`. -/
@[expose]
def neg (φ : BLFormula P) : BLFormula P := impl φ bot

/-- Definitional unfolding of syntactic negation `neg φ = impl φ bot`. -/
@[grind =]
lemma neg_def (φ : BLFormula P) : neg φ = impl φ bot := rfl

/-- Defined syntactic bi-implication `φ ↔ ψ := (φ → ψ) & (ψ → φ)`. -/
@[expose]
def iff (φ ψ : BLFormula P) : BLFormula P := conj (impl φ ψ) (impl ψ φ)

/-- Definitional unfolding of syntactic bi-implication `iff φ ψ`. -/
@[grind =]
lemma iff_def (φ ψ : BLFormula P) : iff φ ψ = conj (impl φ ψ) (impl ψ φ) := rfl

/-- Defined lattice meet `φ ∧ ψ := φ & (φ → ψ)` governed by divisibility. -/
@[expose]
def meet (φ ψ : BLFormula P) : BLFormula P := conj φ (impl φ ψ)

/-- Definitional unfolding of syntactic lattice meet `meet φ ψ = conj φ (impl φ ψ)`. -/
@[grind =]
lemma meet_def (φ ψ : BLFormula P) : meet φ ψ = conj φ (impl φ ψ) := rfl

/-- Defined lattice join `φ ∨ ψ := ((φ → ψ) → ψ) ∧ ((ψ → φ) → φ)`. -/
@[expose]
def join (φ ψ : BLFormula P) : BLFormula P :=
  meet (impl (impl φ ψ) ψ) (impl (impl ψ φ) φ)

/-- Definitional unfolding of syntactic lattice join `join φ ψ`. -/
@[grind =]
lemma join_def (φ ψ : BLFormula P) :
    join φ ψ = meet (impl (impl φ ψ) ψ) (impl (impl ψ φ) φ) := rfl

/-- In `BLFormula P`, the falsity constant `bot` is syntactically distinct from `top`. -/
theorem bot_ne_top : (bot : BLFormula P) ≠ top := nofun

/-- Every formula type `BLFormula P` is nontrivial since `bot ≠ top`. -/
instance instNontrivial : Nontrivial (BLFormula P) := ⟨⟨bot, top, bot_ne_top⟩⟩

/-- Functorial variable renaming `f_* : BLFormula P → BLFormula Q` along `f : P → Q`. -/
@[expose]
def map (f : P → Q) : BLFormula P → BLFormula Q
  | atom p => atom (f p)
  | bot => bot
  | conj φ ψ => conj (map f φ) (map f ψ)
  | impl φ ψ => impl (map f φ) (map f ψ)

/-- Variable renaming `BLFormula.map f` maps `atom p` to `atom (f p)`. -/
@[simp, grind =]
lemma map_atom (f : P → Q) (p : P) : map f (atom p) = atom (f p) := rfl

/-- Variable renaming `BLFormula.map f` preserves `bot`. -/
@[simp, grind =]
lemma map_bot (f : P → Q) : map f (bot : BLFormula P) = bot := rfl

/-- Variable renaming `BLFormula.map f` distributes over strong conjunction `conj`. -/
@[simp, grind =]
lemma map_conj (f : P → Q) (φ ψ : BLFormula P) :
    map f (conj φ ψ) = conj (map f φ) (map f ψ) := rfl

/-- Variable renaming `BLFormula.map f` distributes over implication `impl`. -/
@[simp, grind =]
lemma map_impl (f : P → Q) (φ ψ : BLFormula P) :
    map f (impl φ ψ) = impl (map f φ) (map f ψ) := rfl

/-- Variable renaming `BLFormula.map f` preserves `top`. -/
@[simp, grind =]
lemma map_top (f : P → Q) : map f (top : BLFormula P) = top := rfl

/-- Variable renaming `BLFormula.map f` commutes with syntactic negation `neg`. -/
@[simp, grind =]
lemma map_neg (f : P → Q) (φ : BLFormula P) : map f (neg φ) = neg (map f φ) := rfl

/-- Variable renaming `BLFormula.map f` distributes over syntactic bi-implication `iff`. -/
@[simp, grind =]
lemma map_iff (f : P → Q) (φ ψ : BLFormula P) :
    map f (iff φ ψ) = iff (map f φ) (map f ψ) := rfl

/-- Variable renaming `BLFormula.map f` distributes over syntactic meet `meet`. -/
@[simp, grind =]
lemma map_meet (f : P → Q) (φ ψ : BLFormula P) :
    map f (meet φ ψ) = meet (map f φ) (map f ψ) := rfl

/-- Variable renaming `BLFormula.map f` distributes over syntactic join `join`. -/
@[simp, grind =]
lemma map_join (f : P → Q) (φ ψ : BLFormula P) :
    map f (join φ ψ) = join (map f φ) (map f ψ) := rfl

/-- Renaming atomic variables along the identity map fixes every formula. -/
@[simp, grind =]
theorem map_id (φ : BLFormula P) : map _root_.id φ = φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [map_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [map_impl, ih₁, ih₂]

/-- Functoriality of `BLFormula.map` under function composition. -/
@[simp, grind =]
theorem map_comp (g : Q → R) (f : P → Q) (φ : BLFormula P) :
    map (g ∘ f) φ = map g (map f φ) := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [map_conj, map_conj, map_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [map_impl, map_impl, map_impl, ih₁, ih₂]

/-- Equivalence `BLFormula P ≃ BLFormula Q` induced by a bijection `e : P ≃ Q` on atomic
variables. -/
@[expose]
def mapEquiv (e : P ≃ Q) : BLFormula P ≃ BLFormula Q where
  toFun := map e
  invFun := map e.symm
  left_inv φ := by rw [← map_comp, e.symm_comp_self, map_id]
  right_inv ψ := by rw [← map_comp, e.self_comp_symm, map_id]

/-- Evaluating `BLFormula.mapEquiv e` applies `BLFormula.map e`. -/
@[simp, grind =]
lemma mapEquiv_apply (e : P ≃ Q) (φ : BLFormula P) : mapEquiv e φ = map e φ := rfl

/-- Evaluating the inverse of `BLFormula.mapEquiv e` applies `BLFormula.map e.symm`. -/
@[grind =]
lemma mapEquiv_symm_apply (e : P ≃ Q) (ψ : BLFormula Q) :
    (mapEquiv e).symm ψ = map e.symm ψ := rfl

/-- `BLFormula.mapEquiv` sends the identity equivalence to `Equiv.refl`. -/
@[simp, grind =]
theorem mapEquiv_refl : BLFormula.mapEquiv (Equiv.refl P) = Equiv.refl (BLFormula P) :=
  Equiv.ext map_id

/-- `BLFormula.mapEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =]
theorem mapEquiv_symm (e : P ≃ Q) :
    (BLFormula.mapEquiv e).symm = BLFormula.mapEquiv e.symm := rfl

/-- `BLFormula.mapEquiv` commutes with `Equiv.trans`. -/
@[simp, grind =]
theorem mapEquiv_trans (e₁ : P ≃ Q) (e₂ : Q ≃ R) :
    (BLFormula.mapEquiv e₁).trans (BLFormula.mapEquiv e₂) =
      BLFormula.mapEquiv (e₁.trans e₂) :=
  Equiv.ext fun φ ↦ (map_comp e₂ e₁ φ).symm

/-- Simultaneous syntactic substitution `φ[σ]` replacing each atomic variable `p : P` with
`σ p : BLFormula Q`. -/
@[expose]
def bind (σ : P → BLFormula Q) : BLFormula P → BLFormula Q
  | atom p => σ p
  | bot => bot
  | conj φ ψ => conj (bind σ φ) (bind σ ψ)
  | impl φ ψ => impl (bind σ φ) (bind σ ψ)

/-- Simultaneous substitution `BLFormula.bind σ` maps `atom p` to `σ p`. -/
@[simp, grind =]
lemma bind_atom_apply (σ : P → BLFormula Q) (p : P) : bind σ (atom p) = σ p := rfl

/-- Simultaneous substitution `BLFormula.bind σ` preserves `bot`. -/
@[simp, grind =]
lemma bind_bot (σ : P → BLFormula Q) : bind σ (bot : BLFormula P) = bot := rfl

/-- Simultaneous substitution `BLFormula.bind σ` distributes over strong conjunction `conj`. -/
@[simp, grind =]
lemma bind_conj (σ : P → BLFormula Q) (φ ψ : BLFormula P) :
    bind σ (conj φ ψ) = conj (bind σ φ) (bind σ ψ) := rfl

/-- Simultaneous substitution `BLFormula.bind σ` distributes over implication `impl`. -/
@[simp, grind =]
lemma bind_impl (σ : P → BLFormula Q) (φ ψ : BLFormula P) :
    bind σ (impl φ ψ) = impl (bind σ φ) (bind σ ψ) := rfl

/-- Simultaneous substitution `BLFormula.bind σ` preserves `top`. -/
@[simp, grind =]
lemma bind_top (σ : P → BLFormula Q) : bind σ (top : BLFormula P) = top := rfl

/-- Simultaneous substitution `BLFormula.bind σ` commutes with syntactic negation `neg`. -/
@[simp, grind =]
lemma bind_neg (σ : P → BLFormula Q) (φ : BLFormula P) :
    bind σ (neg φ) = neg (bind σ φ) := rfl

/-- Simultaneous substitution `BLFormula.bind σ` distributes over syntactic bi-implication
`iff`. -/
@[simp, grind =]
lemma bind_iff (σ : P → BLFormula Q) (φ ψ : BLFormula P) :
    bind σ (iff φ ψ) = iff (bind σ φ) (bind σ ψ) := rfl

/-- Simultaneous substitution `BLFormula.bind σ` distributes over syntactic meet `meet`. -/
@[simp, grind =]
lemma bind_meet (σ : P → BLFormula Q) (φ ψ : BLFormula P) :
    bind σ (meet φ ψ) = meet (bind σ φ) (bind σ ψ) := rfl

/-- Simultaneous substitution `BLFormula.bind σ` distributes over syntactic join `join`. -/
@[simp, grind =]
lemma bind_join (σ : P → BLFormula Q) (φ ψ : BLFormula P) :
    bind σ (join φ ψ) = join (bind σ φ) (bind σ ψ) := rfl

/-- Substituting each atomic variable by itself leaves every formula unchanged. -/
@[simp, grind =]
theorem bind_atom (φ : BLFormula P) : bind atom φ = φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [bind_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [bind_impl, ih₁, ih₂]

/-- Associativity of simultaneous syntactic substitution `BLFormula.bind`. -/
@[simp, grind =]
theorem bind_comp (τ : Q → BLFormula R) (σ : P → BLFormula Q) (φ : BLFormula P) :
    bind τ (bind σ φ) = bind (fun p ↦ bind τ (σ p)) φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [bind_conj, bind_conj, bind_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [bind_impl, bind_impl, bind_impl, ih₁, ih₂]

/-- Variable renaming `BLFormula.map f` agrees with simultaneous substitution along `atom ∘ f`. -/
theorem map_eq_bind (f : P → Q) (φ : BLFormula P) : map f φ = bind (atom ∘ f) φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [map_conj, bind_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [map_impl, bind_impl, ih₁, ih₂]

end BLFormula

end Syntax

section Semantics

open BLAlgebra

namespace BLFormula

variable {P Q : Type*}

/-- Numerical truth-value evaluation of propositional Basic Logic formulas in `[0, 1]` induced by a
triangular norm `T`, its residuum `T.resid`, and an atomic valuation `e₀ : P → unitInterval`. -/
@[expose]
noncomputable def eval (T : TNorm) (e₀ : P → unitInterval) : BLFormula P → unitInterval
  | atom p => e₀ p
  | bot => 0
  | conj φ ψ => T (eval T e₀ φ) (eval T e₀ ψ)
  | impl φ ψ => T.resid (eval T e₀ φ) (eval T e₀ ψ)

/-- Evaluation `BLFormula.eval T e₀` on an atomic formula `atom p` yields `e₀ p`. -/
@[simp, grind =]
lemma eval_atom (T : TNorm) (e₀ : P → unitInterval) (p : P) : eval T e₀ (atom p) = e₀ p := rfl

/-- Evaluation `BLFormula.eval T e₀` on `bot` yields `0`. -/
@[simp, grind =]
lemma eval_bot (T : TNorm) (e₀ : P → unitInterval) : eval T e₀ bot = 0 := rfl

/-- Evaluation `BLFormula.eval T e₀` on `conj φ ψ` applies the triangular norm `T`. -/
@[simp, grind =]
lemma eval_conj (T : TNorm) (e₀ : P → unitInterval) (φ ψ : BLFormula P) :
    eval T e₀ (conj φ ψ) = T (eval T e₀ φ) (eval T e₀ ψ) := rfl

/-- Evaluation `BLFormula.eval T e₀` on `impl φ ψ` applies the residuum `T.resid`. -/
@[simp, grind =]
lemma eval_impl (T : TNorm) (e₀ : P → unitInterval) (φ ψ : BLFormula P) :
    eval T e₀ (impl φ ψ) = T.resid (eval T e₀ φ) (eval T e₀ ψ) := rfl

/-- Evaluation of `BLFormula.top` under any triangular norm `T` on `[0, 1]` equals `1`. -/
@[simp, grind =]
theorem eval_top (T : TNorm) (e₀ : P → unitInterval) : eval T e₀ top = 1 := by
  rw [top_def, eval_impl, eval_bot]
  exact le_antisymm unitInterval.le_one' (T.le_resid_of_mul_le (by rw [T.zero_right]))

/-- Evaluation of `BLFormula.neg` under `T` equals `T.resid (eval T e₀ φ) 0`. -/
@[simp, grind =]
theorem eval_neg (T : TNorm) (e₀ : P → unitInterval) (φ : BLFormula P) :
    eval T e₀ (neg φ) = T.resid (eval T e₀ φ) 0 := by
  rw [neg_def, eval_impl, eval_bot]

/-- Evaluation of `BLFormula.iff` under `T` equals the `T`-product of mutual residua. -/
@[simp, grind =]
theorem eval_iff (T : TNorm) (e₀ : P → unitInterval) (φ ψ : BLFormula P) :
    eval T e₀ (iff φ ψ) =
      T (T.resid (eval T e₀ φ) (eval T e₀ ψ)) (T.resid (eval T e₀ ψ) (eval T e₀ φ)) := by
  rw [iff_def, eval_conj, eval_impl, eval_impl]

/-- Naturality of `[0, 1]` formula evaluation `BLFormula.eval` with respect to `BLFormula.map`. -/
@[simp, grind =]
theorem eval_map (T : TNorm) (e₀ : Q → unitInterval) (f : P → Q) (φ : BLFormula P) :
    eval T e₀ (map f φ) = eval T (e₀ ∘ f) φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [map_conj, eval_conj, eval_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [map_impl, eval_impl, eval_impl, ih₁, ih₂]

/-- Compatibility of `[0, 1]` formula evaluation `BLFormula.eval` with simultaneous substitution
`BLFormula.bind`. -/
@[simp, grind =]
theorem eval_bind (T : TNorm) (e₀ : Q → unitInterval) (σ : P → BLFormula Q) (φ : BLFormula P) :
    eval T e₀ (bind σ φ) = eval T (fun p ↦ eval T e₀ (σ p)) φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [bind_conj, eval_conj, eval_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [bind_impl, eval_impl, eval_impl, ih₁, ih₂]

/-- Any map `e : BLFormula P → unitInterval` extending `e₀` and respecting the evaluation clauses
for `bot`, `conj`, and `impl` coincides with `BLFormula.eval T e₀`. -/
theorem eq_eval_of_rules (T : TNorm) (e₀ : P → unitInterval) (e : BLFormula P → unitInterval)
    (hatom : ∀ p, e (atom p) = e₀ p) (hbot : e bot = 0)
    (hconj : ∀ φ ψ, e (conj φ ψ) = T (e φ) (e ψ))
    (himpl : ∀ φ ψ, e (impl φ ψ) = T.resid (e φ) (e ψ)) :
    e = eval T e₀ := by
  funext φ
  induction φ with
  | atom p => exact hatom p
  | bot => exact hbot
  | conj φ ψ ihφ ihψ => rw [hconj, ihφ, ihψ, eval_conj]
  | impl φ ψ ihφ ihψ => rw [himpl, ihφ, ihψ, eval_impl]

/-- Existence and uniqueness of the truth-value evaluation `e : BLFormula P → unitInterval`
extending `e₀ : P → unitInterval` for a triangular norm `T`. -/
theorem existsUnique_eval (T : TNorm) (e₀ : P → unitInterval) :
    ∃! e : BLFormula P → unitInterval,
      (∀ p, e (atom p) = e₀ p) ∧
      e bot = 0 ∧
      (∀ φ ψ, e (conj φ ψ) = T (e φ) (e ψ)) ∧
      (∀ φ ψ, e (impl φ ψ) = T.resid (e φ) (e ψ)) := by
  refine ⟨eval T e₀, ⟨fun _ ↦ rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rintro e ⟨hatom, hbot, hconj, himpl⟩
  exact eq_eval_of_rules T e₀ e hatom hbot hconj himpl

/-- Algebraic evaluation `⟦φ⟧_v` of a propositional Basic Logic formula in any `BLAlgebra L` along
an atomic valuation `v : P → L`. -/
@[expose]
def evalBL {L : Type*} [BLAlgebra L] (v : P → L) : BLFormula P → L
  | atom p => v p
  | bot => 0
  | conj φ ψ => evalBL v φ * evalBL v ψ
  | impl φ ψ => evalBL v φ ↠ evalBL v ψ

/-- Algebraic evaluation `BLFormula.evalBL v` on an atomic formula `atom p` yields `v p`. -/
@[simp, grind =]
lemma evalBL_atom {L : Type*} [BLAlgebra L] (v : P → L) (p : P) : evalBL v (atom p) = v p := rfl

/-- Algebraic evaluation `BLFormula.evalBL v` on `bot` yields `0`. -/
@[simp, grind =]
lemma evalBL_bot {L : Type*} [BLAlgebra L] (v : P → L) : evalBL v bot = 0 := rfl

/-- Algebraic evaluation `BLFormula.evalBL v` on `conj φ ψ` yields the BL-algebra product `*`. -/
@[simp, grind =]
lemma evalBL_conj {L : Type*} [BLAlgebra L] (v : P → L) (φ ψ : BLFormula P) :
    evalBL v (conj φ ψ) = evalBL v φ * evalBL v ψ := rfl

/-- Algebraic evaluation `BLFormula.evalBL v` on `impl φ ψ` yields BL-algebra residuation `↠`. -/
@[simp, grind =]
lemma evalBL_impl {L : Type*} [BLAlgebra L] (v : P → L) (φ ψ : BLFormula P) :
    evalBL v (impl φ ψ) = evalBL v φ ↠ evalBL v ψ := rfl

/-- Algebraic evaluation of `BLFormula.top` in any `BLAlgebra` equals `1`. -/
@[simp, grind =]
theorem evalBL_top {L : Type*} [BLAlgebra L] (v : P → L) : evalBL v top = 1 := by
  rw [top_def, evalBL_impl, evalBL_bot, resid_self]

/-- Algebraic evaluation of `BLFormula.neg` in any `BLAlgebra` equals residual negation
`BLAlgebra.neg`. -/
@[simp, grind =]
theorem evalBL_neg {L : Type*} [BLAlgebra L] (v : P → L) (φ : BLFormula P) :
    evalBL v (neg φ) = BLAlgebra.neg (evalBL v φ) := by
  rw [neg_def, evalBL_impl, evalBL_bot, BLAlgebra.neg_def]

/-- Algebraic evaluation of `BLFormula.iff` in any `BLAlgebra` equals the product of mutual
residua. -/
@[simp, grind =]
theorem evalBL_iff {L : Type*} [BLAlgebra L] (v : P → L) (φ ψ : BLFormula P) :
    evalBL v (iff φ ψ) = (evalBL v φ ↠ evalBL v ψ) * (evalBL v ψ ↠ evalBL v φ) := by
  rw [iff_def, evalBL_conj, evalBL_impl, evalBL_impl]

/-- Algebraic evaluation of `BLFormula.meet` in any `BLAlgebra` equals the lattice meet `⊓`. -/
@[simp, grind =]
theorem evalBL_meet {L : Type*} [BLAlgebra L] (v : P → L) (φ ψ : BLFormula P) :
    evalBL v (meet φ ψ) = evalBL v φ ⊓ evalBL v ψ := by
  rw [meet_def, evalBL_conj, evalBL_impl, ← inf_eq_mul_resid]

/-- Algebraic evaluation of `BLFormula.join` in any `BLAlgebra` equals the lattice join `⊔`. -/
@[simp, grind =]
theorem evalBL_join {L : Type*} [BLAlgebra L] (v : P → L) (φ ψ : BLFormula P) :
    evalBL v (join φ ψ) = evalBL v φ ⊔ evalBL v ψ := by
  rw [join_def, evalBL_meet, evalBL_impl, evalBL_impl, evalBL_impl, evalBL_impl,
    ← sup_eq_resid_resid_inf]

/-- Naturality of algebraic evaluation `BLFormula.evalBL` with respect to `BLFormula.map`. -/
@[simp, grind =]
theorem evalBL_map {L : Type*} [BLAlgebra L] (v : Q → L) (f : P → Q) (φ : BLFormula P) :
    evalBL v (map f φ) = evalBL (v ∘ f) φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [map_conj, evalBL_conj, evalBL_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [map_impl, evalBL_impl, evalBL_impl, ih₁, ih₂]

/-- Compatibility of algebraic evaluation `BLFormula.evalBL` with simultaneous substitution
`BLFormula.bind`. -/
@[simp, grind =]
theorem evalBL_bind {L : Type*} [BLAlgebra L] (v : Q → L) (σ : P → BLFormula Q)
    (φ : BLFormula P) :
    evalBL v (bind σ φ) = evalBL (fun p ↦ evalBL v (σ p)) φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj _ _ ih₁ ih₂ => rw [bind_conj, evalBL_conj, evalBL_conj, ih₁, ih₂]
  | impl _ _ ih₁ ih₂ => rw [bind_impl, evalBL_impl, evalBL_impl, ih₁, ih₂]

end BLFormula

/-- Every BL-algebra homomorphism commutes with algebraic formula evaluation `BLFormula.evalBL`. -/
@[grind =]
theorem BLHom.map_evalBL {P L M : Type*} [BLAlgebra L] [BLAlgebra M] (f : BLHom L M)
    (v : P → L) (φ : BLFormula P) :
    f (φ.evalBL v) = φ.evalBL (fun p ↦ f (v p)) := by
  induction φ with
  | atom _ => rfl
  | bot => exact f.map_zero
  | conj _ _ ih₁ ih₂ => rw [BLFormula.evalBL_conj, f.map_mul, ih₁, ih₂, BLFormula.evalBL_conj]
  | impl _ _ ih₁ ih₂ => rw [BLFormula.evalBL_impl, f.map_resid, ih₁, ih₂, BLFormula.evalBL_impl]

/-- Every BL-algebra isomorphism commutes with algebraic formula evaluation `BLFormula.evalBL`. -/
@[grind =]
theorem BLEquiv.map_evalBL {P L M : Type*} [BLAlgebra L] [BLAlgebra M] (e : BLEquiv L M)
    (v : P → L) (φ : BLFormula P) :
    e (φ.evalBL v) = φ.evalBL (fun p ↦ e (v p)) :=
  e.toBLHom.map_evalBL v φ

end Semantics

section Provability

open BLAlgebra BLFormula

/-- Hilbert-style deductive provability `Γ ⊢ φ` from a theory `Γ : Set (BLFormula P)` in
propositional Basic Logic. -/
inductive BLProvable {P : Type*} (Γ : Set (BLFormula P)) : BLFormula P → Prop where
  /-- Every hypothesis belonging to `Γ` is provable from `Γ`. -/
  | ax_mem {φ} : φ ∈ Γ → BLProvable Γ φ
  /-- Modus ponens: from `Γ ⊢ φ` and `Γ ⊢ φ → ψ` infer `Γ ⊢ ψ`. -/
  | mp {φ ψ} : BLProvable Γ φ → BLProvable Γ (impl φ ψ) → BLProvable Γ ψ
  /-- Reflexivity of implication: `Γ ⊢ φ → φ`. -/
  | impl_refl (φ) : BLProvable Γ (impl φ φ)
  /-- Transitivity of implication (syllogism): from `Γ ⊢ φ → ψ` and `Γ ⊢ ψ → χ` infer
  `Γ ⊢ φ → χ`. -/
  | impl_trans {φ ψ χ} :
      BLProvable Γ (impl φ ψ) → BLProvable Γ (impl ψ χ) → BLProvable Γ (impl φ χ)
  /-- Ex falso quodlibet: `Γ ⊢ ⊥ → φ`. -/
  | bot_impl (φ) : BLProvable Γ (impl bot φ)
  /-- Verum ex quolibet: `Γ ⊢ φ → ⊤`. -/
  | impl_top (φ) : BLProvable Γ (impl φ top)
  /-- Commutativity of strong conjunction: `Γ ⊢ (φ & ψ) → (ψ & φ)`. -/
  | conj_comm (φ ψ) : BLProvable Γ (impl (conj φ ψ) (conj ψ φ))
  /-- Left-to-right associativity of strong conjunction: `Γ ⊢ ((φ & ψ) & χ) → (φ & (ψ & χ))`. -/
  | conj_assoc_left (φ ψ χ) : BLProvable Γ (impl (conj (conj φ ψ) χ) (conj φ (conj ψ χ)))
  /-- Right-to-left associativity of strong conjunction: `Γ ⊢ (φ & (ψ & χ)) → ((φ & ψ) & χ)`. -/
  | conj_assoc_right (φ ψ χ) : BLProvable Γ (impl (conj φ (conj ψ χ)) (conj (conj φ ψ) χ))
  /-- Left unit elimination for `⊤` in strong conjunction: `Γ ⊢ (⊤ & φ) → φ`. -/
  | top_conj (φ) : BLProvable Γ (impl (conj top φ) φ)
  /-- Left unit introduction for `⊤` in strong conjunction: `Γ ⊢ φ → (⊤ & φ)`. -/
  | conj_top_intro (φ) : BLProvable Γ (impl φ (conj top φ))
  /-- Uncurrying rule of the residuation adjunction: from `Γ ⊢ χ → (φ → ψ)` infer
  `Γ ⊢ (χ & φ) → ψ`. -/
  | resid_to_conj {φ ψ χ} : BLProvable Γ (impl χ (impl φ ψ)) → BLProvable Γ (impl (conj χ φ) ψ)
  /-- Currying rule of the residuation adjunction: from `Γ ⊢ (χ & φ) → ψ` infer
  `Γ ⊢ χ → (φ → ψ)`. -/
  | conj_to_resid {φ ψ χ} : BLProvable Γ (impl (conj χ φ) ψ) → BLProvable Γ (impl χ (impl φ ψ))
  /-- Left projection of defined meet: `Γ ⊢ (φ ∧ ψ) → φ`. -/
  | meet_le_left (φ ψ) : BLProvable Γ (impl (meet φ ψ) φ)
  /-- Right projection of defined meet: `Γ ⊢ (φ ∧ ψ) → ψ`. -/
  | meet_le_right (φ ψ) : BLProvable Γ (impl (meet φ ψ) ψ)
  /-- Greatest lower bound rule for defined meet: from `Γ ⊢ χ → φ` and `Γ ⊢ χ → ψ` infer
  `Γ ⊢ χ → (φ ∧ ψ)`. -/
  | le_meet {φ ψ χ} :
      BLProvable Γ (impl χ φ) → BLProvable Γ (impl χ ψ) → BLProvable Γ (impl χ (meet φ ψ))
  /-- Left injection into defined join: `Γ ⊢ φ → (φ ∨ ψ)`. -/
  | le_join_left (φ ψ) : BLProvable Γ (impl φ (join φ ψ))
  /-- Right injection into defined join: `Γ ⊢ ψ → (φ ∨ ψ)`. -/
  | le_join_right (φ ψ) : BLProvable Γ (impl ψ (join φ ψ))
  /-- Least upper bound rule for defined join: from `Γ ⊢ φ → χ` and `Γ ⊢ ψ → χ` infer
  `Γ ⊢ (φ ∨ ψ) → χ`. -/
  | join_le {φ ψ χ} :
      BLProvable Γ (impl φ χ) → BLProvable Γ (impl ψ χ) → BLProvable Γ (impl (join φ ψ) χ)
  /-- Prelinearity axiom: `Γ ⊢ ⊤ → ((φ → ψ) ∨ (ψ → φ))`. -/
  | prelin (φ ψ) : BLProvable Γ (impl top (join (impl φ ψ) (impl ψ φ)))
  /-- Bi-implication introduction from mutual implications. -/
  | iff_intro {φ ψ} : BLProvable Γ (impl φ ψ) → BLProvable Γ (impl ψ φ) → BLProvable Γ (iff φ ψ)
  /-- Left elimination of bi-implication: from `Γ ⊢ φ ↔ ψ` infer `Γ ⊢ φ → ψ`. -/
  | iff_elim_left {φ ψ} : BLProvable Γ (iff φ ψ) → BLProvable Γ (impl φ ψ)
  /-- Right elimination of bi-implication: from `Γ ⊢ φ ↔ ψ` infer `Γ ⊢ ψ → φ`. -/
  | iff_elim_right {φ ψ} : BLProvable Γ (iff φ ψ) → BLProvable Γ (impl ψ φ)

namespace BLProvable

variable {P Q : Type*} {Γ Δ : Set (BLFormula P)}

/-- The truth constant `BLFormula.top` is provable from every theory `Γ`. -/
theorem top : BLProvable Γ BLFormula.top := impl_refl bot

/-- Cut closure of `BLProvable`: if `Δ ⊢ φ` and every formula in `Δ` is provable from `Γ`, then
`Γ ⊢ φ`. -/
theorem of_forall_blProvable {φ : BLFormula P} (h : BLProvable Δ φ)
    (hΔ : ∀ ψ ∈ Δ, BLProvable Γ ψ) : BLProvable Γ φ := by
  induction h with
  | ax_mem hmem => exact hΔ _ hmem
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | impl_refl α => exact impl_refl α
  | impl_trans _ _ ih₁ ih₂ => exact impl_trans ih₁ ih₂
  | bot_impl α => exact bot_impl α
  | impl_top α => exact impl_top α
  | conj_comm α β => exact conj_comm α β
  | conj_assoc_left α β γ => exact conj_assoc_left α β γ
  | conj_assoc_right α β γ => exact conj_assoc_right α β γ
  | top_conj α => exact top_conj α
  | conj_top_intro α => exact conj_top_intro α
  | resid_to_conj _ ih => exact resid_to_conj ih
  | conj_to_resid _ ih => exact conj_to_resid ih
  | meet_le_left α β => exact meet_le_left α β
  | meet_le_right α β => exact meet_le_right α β
  | le_meet _ _ ih₁ ih₂ => exact le_meet ih₁ ih₂
  | le_join_left α β => exact le_join_left α β
  | le_join_right α β => exact le_join_right α β
  | join_le _ _ ih₁ ih₂ => exact join_le ih₁ ih₂
  | prelin α β => exact prelin α β
  | iff_intro _ _ ih₁ ih₂ => exact iff_intro ih₁ ih₂
  | iff_elim_left _ ih => exact iff_elim_left ih
  | iff_elim_right _ ih => exact iff_elim_right ih

/-- Monotonicity of `BLProvable` with respect to theory inclusion `Γ ⊆ Δ`. -/
theorem mono (hΓΔ : Γ ⊆ Δ) {φ : BLFormula P} (h : BLProvable Γ φ) : BLProvable Δ φ :=
  h.of_forall_blProvable fun _ hψ ↦ ax_mem (hΓΔ hψ)

/-- Invariance of `BLProvable` under simultaneous syntactic substitution `BLFormula.bind`. -/
theorem bind (σ : P → BLFormula Q) {φ : BLFormula P} (h : BLProvable Γ φ) :
    BLProvable (BLFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | ax_mem hmem => exact ax_mem ⟨_, hmem, rfl⟩
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | impl_refl α => exact impl_refl (α.bind σ)
  | impl_trans _ _ ih₁ ih₂ => exact impl_trans ih₁ ih₂
  | bot_impl α => exact bot_impl (α.bind σ)
  | impl_top α => exact impl_top (α.bind σ)
  | conj_comm α β => exact conj_comm (α.bind σ) (β.bind σ)
  | conj_assoc_left α β γ => exact conj_assoc_left (α.bind σ) (β.bind σ) (γ.bind σ)
  | conj_assoc_right α β γ => exact conj_assoc_right (α.bind σ) (β.bind σ) (γ.bind σ)
  | top_conj α => exact top_conj (α.bind σ)
  | conj_top_intro α => exact conj_top_intro (α.bind σ)
  | resid_to_conj _ ih => exact resid_to_conj ih
  | conj_to_resid _ ih => exact conj_to_resid ih
  | meet_le_left α β => exact meet_le_left (α.bind σ) (β.bind σ)
  | meet_le_right α β => exact meet_le_right (α.bind σ) (β.bind σ)
  | le_meet _ _ ih₁ ih₂ => exact le_meet ih₁ ih₂
  | le_join_left α β => exact le_join_left (α.bind σ) (β.bind σ)
  | le_join_right α β => exact le_join_right (α.bind σ) (β.bind σ)
  | join_le _ _ ih₁ ih₂ => exact join_le ih₁ ih₂
  | prelin α β => exact prelin (α.bind σ) (β.bind σ)
  | iff_intro _ _ ih₁ ih₂ => exact iff_intro ih₁ ih₂
  | iff_elim_left _ ih => exact iff_elim_left ih
  | iff_elim_right _ ih => exact iff_elim_right ih

/-- Invariance of `BLProvable` under functorial variable renaming `BLFormula.map`. -/
theorem map (f : P → Q) {φ : BLFormula P} (h : BLProvable Γ φ) :
    BLProvable (BLFormula.map f '' Γ) (φ.map f) := by
  have hEq : BLFormula.map f '' Γ = BLFormula.bind (atom ∘ f) '' Γ := by
    ext ψ; simp only [Set.mem_image, map_eq_bind]
  rw [hEq, map_eq_bind]
  exact h.bind (atom ∘ f)

/-- Algebraic soundness of `BLProvable`: if every formula in `Γ` evaluates to `1` under `v : P → L`
in a `BLAlgebra L`, then every `Γ`-provable formula evaluates to `1`. -/
theorem evalBL_eq_one {L : Type*} [BLAlgebra L] {φ : BLFormula P}
    (h : BLProvable Γ φ) (v : P → L) (hΓ : ∀ ψ ∈ Γ, evalBL v ψ = 1) : evalBL v φ = 1 := by
  induction h with
  | ax_mem hmem => exact hΓ _ hmem
  | mp _ _ ih₁ ih₂ =>
    simp only [evalBL_impl, resid_eq_one_iff] at ih₂; exact one_le_iff.mp (ih₁ ▸ ih₂)
  | impl_refl _ => simp only [evalBL_impl, resid_self]
  | impl_trans _ _ ih₁ ih₂ =>
    simp only [evalBL_impl, resid_eq_one_iff] at ih₁ ih₂ ⊢; exact le_trans ih₁ ih₂
  | bot_impl _ => simp only [evalBL_impl, evalBL_bot, zero_resid]
  | impl_top _ => simp only [evalBL_impl, evalBL_top, resid_one]
  | conj_comm _ _ =>
    simp only [evalBL_impl, evalBL_conj, resid_eq_one_iff]; exact (_root_.mul_comm _ _).le
  | conj_assoc_left _ _ _ =>
    simp only [evalBL_impl, evalBL_conj, resid_eq_one_iff]; exact (_root_.mul_assoc _ _ _).le
  | conj_assoc_right _ _ _ =>
    simp only [evalBL_impl, evalBL_conj, resid_eq_one_iff]; exact (_root_.mul_assoc _ _ _).symm.le
  | top_conj _ | conj_top_intro _ =>
    simp only [evalBL_impl, evalBL_conj, evalBL_top, one_mul, resid_self]
  | resid_to_conj _ ih =>
    simp only [evalBL_impl, evalBL_conj, resid_eq_one_iff] at ih ⊢
    exact (le_resid_iff _ _ _).mp ih
  | conj_to_resid _ ih =>
    simp only [evalBL_impl, evalBL_conj, resid_eq_one_iff] at ih ⊢
    exact (le_resid_iff _ _ _).mpr ih
  | meet_le_left _ _ => simp only [evalBL_impl, evalBL_meet, resid_eq_one_iff, inf_le_left]
  | meet_le_right _ _ => simp only [evalBL_impl, evalBL_meet, resid_eq_one_iff, inf_le_right]
  | le_meet _ _ ih₁ ih₂ =>
    simp only [evalBL_impl, evalBL_meet, resid_eq_one_iff] at ih₁ ih₂ ⊢; exact le_inf ih₁ ih₂
  | le_join_left _ _ => simp only [evalBL_impl, evalBL_join, resid_eq_one_iff, le_sup_left]
  | le_join_right _ _ => simp only [evalBL_impl, evalBL_join, resid_eq_one_iff, le_sup_right]
  | join_le _ _ ih₁ ih₂ =>
    simp only [evalBL_impl, evalBL_join, resid_eq_one_iff] at ih₁ ih₂ ⊢; exact sup_le ih₁ ih₂
  | prelin _ _ => simp only [evalBL_impl, evalBL_top, evalBL_join, resid_sup_resid, resid_self]
  | iff_intro _ _ ih₁ ih₂ =>
    simp only [evalBL_impl] at ih₁ ih₂; simp only [evalBL_iff, ih₁, ih₂, one_mul]
  | iff_elim_left _ ih => simp only [evalBL_iff, mul_eq_one_iff] at ih; exact ih.1
  | iff_elim_right _ ih => simp only [evalBL_iff, mul_eq_one_iff] at ih; exact ih.2

/-- Order soundness of `BLProvable`: if `Γ ⊢ φ → ψ` and `v : P → L` models `Γ`, then
`evalBL v φ ≤ evalBL v ψ`. -/
theorem evalBL_le {L : Type*} [BLAlgebra L] {φ ψ : BLFormula P}
    (h : BLProvable Γ (impl φ ψ)) (v : P → L) (hΓ : ∀ χ ∈ Γ, evalBL v χ = 1) :
    evalBL v φ ≤ evalBL v ψ :=
  le_iff_resid_eq_one.mpr (h.evalBL_eq_one v hΓ)

/-- Equivalence soundness of `BLProvable`: if `Γ ⊢ φ ↔ ψ` and `v : P → L` models `Γ`, then
`evalBL v φ = evalBL v ψ`. -/
theorem evalBL_eq_of_iff {L : Type*} [BLAlgebra L] {φ ψ : BLFormula P}
    (h : BLProvable Γ (iff φ ψ)) (v : P → L) (hΓ : ∀ χ ∈ Γ, evalBL v χ = 1) :
    evalBL v φ = evalBL v ψ :=
  le_antisymm ((iff_elim_left h).evalBL_le v hΓ) ((iff_elim_right h).evalBL_le v hΓ)

/-- Syntactic consistency of propositional Basic Logic: `bot` is not provable from `∅`. -/
theorem not_blProvable_empty_bot : ¬ BLProvable (∅ : Set (BLFormula P)) bot := fun h ↦
  zero_ne_one_of_nontrivial
    ((evalBL_bot (fun _ : P ↦ false)).symm.trans
      (h.evalBL_eq_one (fun _ ↦ false) fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)))

/-- From the singleton theory `{atom p}`, the strong square `conj (atom p) (atom p)` is provable in
Basic Logic. -/
theorem blProvable_singleton_conj_self (p : P) :
    BLProvable ({atom p} : Set (BLFormula P)) (conj (atom p) (atom p)) :=
  have hp : BLProvable ({atom p} : Set (BLFormula P)) (atom p) := ax_mem (Set.mem_singleton _)
  mp hp (mp hp (conj_to_resid (impl_refl (conj (atom p) (atom p)))))

/-- A bi-implication `iff φ ψ` is provable from `Γ` if and only if both `impl φ ψ` and `impl ψ φ`
are provable from `Γ`. -/
@[simp, grind =]
lemma iff_iff {φ ψ : BLFormula P} :
    BLProvable Γ (iff φ ψ) ↔ BLProvable Γ (impl φ ψ) ∧ BLProvable Γ (impl ψ φ) :=
  ⟨fun h ↦ ⟨iff_elim_left h, iff_elim_right h⟩, fun ⟨h₁, h₂⟩ ↦ iff_intro h₁ h₂⟩

/-- Left monotonicity of strong conjunction with respect to provable implication. -/
lemma conj_mono_left {φ₁ φ₂ : BLFormula P} (h : BLProvable Γ (impl φ₁ φ₂)) (ψ : BLFormula P) :
    BLProvable Γ (impl (conj φ₁ ψ) (conj φ₂ ψ)) :=
  resid_to_conj (impl_trans h (conj_to_resid (impl_refl (conj φ₂ ψ))))

/-- Right monotonicity of strong conjunction with respect to provable implication. -/
lemma conj_mono_right (φ : BLFormula P) {ψ₁ ψ₂ : BLFormula P} (h : BLProvable Γ (impl ψ₁ ψ₂)) :
    BLProvable Γ (impl (conj φ ψ₁) (conj φ ψ₂)) :=
  impl_trans (conj_comm φ ψ₁) (impl_trans (conj_mono_left h φ) (conj_comm ψ₂ φ))

/-- Joint monotonicity of strong conjunction with respect to provable implication. -/
lemma conj_mono {φ₁ φ₂ ψ₁ ψ₂ : BLFormula P}
    (hφ : BLProvable Γ (impl φ₁ φ₂)) (hψ : BLProvable Γ (impl ψ₁ ψ₂)) :
    BLProvable Γ (impl (conj φ₁ ψ₁) (conj φ₂ ψ₂)) :=
  impl_trans (conj_mono_left hφ ψ₁) (conj_mono_right φ₂ hψ)

/-- Contravariant-covariant monotonicity of implication with respect to provable implication. -/
lemma impl_mono {φ₁ φ₂ ψ₁ ψ₂ : BLFormula P}
    (hφ : BLProvable Γ (impl φ₂ φ₁)) (hψ : BLProvable Γ (impl ψ₁ ψ₂)) :
    BLProvable Γ (impl (impl φ₁ ψ₁) (impl φ₂ ψ₂)) :=
  conj_to_resid (impl_trans (conj_mono_right (impl φ₁ ψ₁) hφ)
    (impl_trans (resid_to_conj (impl_refl (impl φ₁ ψ₁))) hψ))

/-- Non-vacuity witness: there exists a formula over `Bool` provable from the empty theory `∅`. -/
theorem exists_blProvable_empty : ∃ φ : BLFormula Bool, BLProvable ∅ φ :=
  ⟨BLFormula.top, top⟩

/-- Non-vacuity witness: there exists a formula over `Bool` not provable from the empty theory
`∅`. -/
theorem exists_not_blProvable_empty : ∃ φ : BLFormula Bool, ¬ BLProvable ∅ φ :=
  ⟨bot, not_blProvable_empty_bot⟩

end BLProvable

end Provability

end PaperLib
