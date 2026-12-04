module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Nat.Pairing
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Substructures
import TauCeti.ModelTheory.Complexity

/-!
# Krajíček–Pudlák–Takeuti Witnessing for Universal First-Order Theories

This module proves the general model-theoretic Krajíček–Pudlák–Takeuti (KPT) witnessing theorem
(Herbrand's theorem for `∀∃∀` formulas) over universal first-order theories under standard Lean
axioms.

Given a first-order language `L` with a countable function-symbol signature and at least one
constant symbol, let `T : L.Theory` be a universal theory (`T.IsUniversal`) and let
`φ : L.Formula (α ⊕ Fin 2)` be a quantifier-free formula representing an open relation
`φ(x⃗, y, z)`. Whenever `T` semantically entails `∀ x⃗ ∃ y ∀ z φ(x⃗, y, z)`, compactness and
downward preservation of universal theories to term-generated substructures yield a positive finite
number of rounds `k ≥ 1` and an adaptive sequence of `L`-terms
`t₀(x⃗), t₁(x⃗, z₀), …, t_{k-1}(x⃗, z₀, …, z_{k-2})` such that `T` entails the quantifier-free
interactive disjunction `⋁_{i < k} φ(x⃗, t_i(x⃗, z₀, …, z_{i-1}), z_i)`.

In any model `M` of `T`, this sequence of terms defines a `k`-round Student strategy that wins the
Student–Teacher counterexample game for `φ` against every Teacher.

## Main definitions

* `PaperLib.FirstOrder.forallExistsForallFormula`: the `∀∃∀` formula `∃ y ∀ z φ(x⃗, y, z)` with free
  parameter variables `x⃗ : α` associated to an open formula `φ : L.Formula (α ⊕ Fin 2)`.
* `PaperLib.FirstOrder.KPTWitnessStrategy`: a `k`-round adaptive sequence of `L`-terms
  `t_i : L.Term (α ⊕ Fin i)` depending on parameters in `α` and the first `i` counterexample
  variables.
* `PaperLib.FirstOrder.kptRoundFormula`, `PaperLib.FirstOrder.kptDisjunctionFormula`: the
  single-step formula `φ(x⃗, t_i(x⃗, z_{<i}), z_i)` and the `k`-round disjunction over `i : Fin k`.
* `PaperLib.FirstOrder.StudentWinsInModel`: semantic victory of a `KPTWitnessStrategy` against every
  counterexample sequence in a given `L`-structure `M`.

## Main results

* `PaperLib.FirstOrder.realize_forallExistsForallFormula`: semantic characterization of
  `forallExistsForallFormula`.
* `PaperLib.FirstOrder.realize_kptDisjunctionFormula`: semantic characterization of
  `kptDisjunctionFormula`.
* `PaperLib.FirstOrder.exists_kpt_witness_of_isUniversal`: the Krajíček–Pudlák–Takeuti witnessing
  theorem for universal theories over countable function-symbol signatures.
* `PaperLib.FirstOrder.studentWinsInModel_of_models_kptDisjunction`: specialization of a valid KPT
  disjunction to an arbitrary nonempty model of `T`.

## References

* J. Krajíček, P. Pudlák, and G. Takeuti, *Bounded arithmetic and the polynomial hierarchy*,
  Annals of Pure and Applied Logic **52** (1991), no. 1–2, 143–153,
  `doi:10.1016/0168-0072(91)90043-L`.
* J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Encyclopedia of
  Mathematics and its Applications, vol. 60, Cambridge University Press, 1995,
  ISBN 978-0-521-45205-2.
* S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Perspectives in Logic,
  Cambridge University Press, 2010, ISBN 978-0-521-51729-4.
-/

public section

namespace PaperLib

namespace FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language

universe u v w

section Definitions

variable {L : Language.{u, v}} {α : Type w}

/-- Given an open formula `φ : L.Formula (α ⊕ Fin 2)` in parameter variables `α`, candidate
variable `Sum.inr 0`, and counterexample variable `Sum.inr 1`, constructs the formula
`∃ y ∀ z φ(x⃗, y, z)` in free parameter variables `α`. -/
def forallExistsForallFormula (φ : L.Formula (α ⊕ Fin 2)) : L.Formula α :=
  (BoundedFormula.relabel id φ).all.ex

/-- Semantic evaluation of `forallExistsForallFormula` in an `L`-structure `M`. -/
theorem realize_forallExistsForallFormula {M : Type*} [L.Structure M]
    (φ : L.Formula (α ⊕ Fin 2)) (v : α → M) :
    (forallExistsForallFormula φ).Realize v ↔
      ∃ y : M, ∀ z : M, φ.Realize (Sum.elim v ![y, z]) := by
  simp only [forallExistsForallFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all]
  refine exists_congr fun y ↦ forall_congr' fun z ↦ ?_
  have hrel := BoundedFormula.realize_relabel (φ := φ) (g := (id : α ⊕ Fin 2 → α ⊕ Fin 2))
    (v := v) (xs := Fin.snoc (Fin.snoc (![] : Fin 0 → M) y) z)
  refine hrel.trans ?_
  have hfun :
      (Sum.elim v ((Fin.snoc (Fin.snoc (![] : Fin 0 → M) y) z) ∘ Fin.castAdd 0) ∘ id) =
        Sum.elim v ![y, z] := by
    ext x
    cases x with
    | inl a => rfl
    | inr i =>
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  have hemp :
      ((Fin.snoc (Fin.snoc (![] : Fin 0 → M) y) z) ∘ Fin.natAdd 2) = (default : Fin 0 → M) :=
    Subsingleton.elim _ _
  rw [hfun, hemp]

/-- A `k`-round adaptive Krajíček–Pudlák–Takeuti witnessing strategy over parameter variables `α`:
in round `i : Fin k`, the Student proposes a term `term i` built from the parameters `α` and the
previous Teacher counterexamples `Fin i.1`. -/
@[ext]
structure KPTWitnessStrategy (L : Language.{u, v}) (α : Type w) (k : ℕ) where
  /-- The `i`-th adaptive witnessing term `t_i(x⃗, z_0, …, z_{i-1})`. -/
  term : ∀ i : Fin k, L.Term (α ⊕ Fin i.1)

/-- Lifts the `i`-th term of a `k`-round KPT strategy into the full `k`-counterexample variable
context `α ⊕ Fin k`. -/
def KPTWitnessStrategy.liftedTerm {k : ℕ} (S : KPTWitnessStrategy L α k) (i : Fin k) :
    L.Term (α ⊕ Fin k) :=
  (S.term i).relabel (Sum.map id (Fin.castLE i.isLt.le))

/-- Evaluation of `KPTWitnessStrategy.liftedTerm` restricts the counterexample assignment to the
first `i` rounds. -/
@[simp]
theorem KPTWitnessStrategy.realize_liftedTerm {M : Type*} [L.Structure M] {k : ℕ}
    (S : KPTWitnessStrategy L α k) (i : Fin k) (v : α → M) (zs : Fin k → M) :
    (S.liftedTerm i).realize (Sum.elim v zs) =
      (S.term i).realize (Sum.elim v fun j ↦ zs (Fin.castLE i.isLt.le j)) := by
  rw [KPTWitnessStrategy.liftedTerm, Term.realize_relabel]
  congr 1
  ext x
  cases x <;> rfl

/-- The single-round formula `φ(x⃗, t_i(x⃗, z_0, …, z_{i-1}), z_i)` in variables `α ⊕ Fin k`. -/
def kptRoundFormula {k : ℕ} (φ : L.Formula (α ⊕ Fin 2)) (S : KPTWitnessStrategy L α k)
    (i : Fin k) : L.Formula (α ⊕ Fin k) :=
  φ.subst (Sum.elim (fun a ↦ Term.var (Sum.inl a))
    ![S.liftedTerm i, Term.var (Sum.inr i)])

/-- Semantic evaluation of `kptRoundFormula`. -/
theorem realize_kptRoundFormula {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.Formula (α ⊕ Fin 2)) (S : KPTWitnessStrategy L α k) (i : Fin k)
    (v : α → M) (zs : Fin k → M) :
    (kptRoundFormula φ S i).Realize (Sum.elim v zs) ↔
      φ.Realize (Sum.elim v
        ![(S.term i).realize (Sum.elim v fun j ↦ zs (Fin.castLE i.isLt.le j)), zs i]) := by
  rw [kptRoundFormula, Formula.Realize, Formula.Realize, BoundedFormula.realize_subst]
  have hfun :
      (fun x : α ⊕ Fin 2 ↦
        (Sum.elim (fun a ↦ (Term.var (Sum.inl a) : L.Term (α ⊕ Fin k)))
          ![S.liftedTerm i, Term.var (Sum.inr i)] x).realize (Sum.elim v zs)) =
      Sum.elim v ![(S.term i).realize (Sum.elim v fun j ↦ zs (Fin.castLE i.isLt.le j)), zs i] := by
    ext x
    cases x with
    | inl a => rfl
    | inr j =>
      match j with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => rfl
  rw [hfun]

/-- Quantifier-free preservation for `kptRoundFormula`. -/
theorem isQF_kptRoundFormula {k : ℕ} {φ : L.Formula (α ⊕ Fin 2)} (hφ : φ.IsQF)
    (S : KPTWitnessStrategy L α k) (i : Fin k) :
    (kptRoundFormula φ S i).IsQF :=
  hφ.subst _

/-- The `k`-round KPT disjunction `⋁_{i < k} φ(x⃗, t_i(x⃗, z_0, …, z_{i-1}), z_i)`. -/
def kptDisjunctionFormula {k : ℕ} (φ : L.Formula (α ⊕ Fin 2))
    (S : KPTWitnessStrategy L α k) : L.Formula (α ⊕ Fin k) :=
  (List.finRange k).foldr (fun i acc ↦ kptRoundFormula φ S i ⊔ acc) ⊥

private theorem realize_foldr_sup {β : Type*} {M : Type*} [L.Structure M] {ι : Type*}
    (l : List ι) (f : ι → L.Formula β) (w : β → M) :
    (l.foldr (fun i acc ↦ f i ⊔ acc) (⊥ : L.Formula β)).Realize w ↔
      ∃ i ∈ l, (f i).Realize w := by
  induction l with
  | nil =>
    simp [Formula.Realize]
  | cons hd tl ih =>
    simp only [List.foldr_cons, Formula.Realize, BoundedFormula.realize_sup, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

/-- Semantic evaluation of `kptDisjunctionFormula`. -/
theorem realize_kptDisjunctionFormula {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.Formula (α ⊕ Fin 2)) (S : KPTWitnessStrategy L α k)
    (v : α → M) (zs : Fin k → M) :
    (kptDisjunctionFormula φ S).Realize (Sum.elim v zs) ↔
      ∃ i : Fin k, φ.Realize (Sum.elim v
        ![(S.term i).realize (Sum.elim v fun j ↦ zs (Fin.castLE i.isLt.le j)), zs i]) := by
  rw [kptDisjunctionFormula, realize_foldr_sup]
  constructor
  · rintro ⟨i, -, hi⟩
    exact ⟨i, (realize_kptRoundFormula φ S i v zs).1 hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, List.mem_finRange i, (realize_kptRoundFormula φ S i v zs).2 hi⟩

/-- Quantifier-free preservation for `kptDisjunctionFormula`. -/
theorem isQF_kptDisjunctionFormula {k : ℕ} {φ : L.Formula (α ⊕ Fin 2)} (hφ : φ.IsQF)
    (S : KPTWitnessStrategy L α k) :
    (kptDisjunctionFormula φ S).IsQF := by
  unfold kptDisjunctionFormula
  induction List.finRange k with
  | nil => exact BoundedFormula.isQF_bot
  | cons i tl ih => exact (isQF_kptRoundFormula hφ S i).sup ih

/-- Semantic statement that `S` wins the `k`-round Student–Teacher game for `φ` in structure `M`:
for every parameter assignment `v : α → M` and every sequence of Teacher responses `zs : Fin k → M`,
at least one round `i : Fin k` satisfies `φ(v, t_i(v, zs_{<i}), zs_i)`. -/
def StudentWinsInModel (M : Type*) [L.Structure M] {k : ℕ}
    (φ : L.Formula (α ⊕ Fin 2)) (S : KPTWitnessStrategy L α k) : Prop :=
  ∀ (v : α → M) (zs : Fin k → M),
    ∃ i : Fin k, φ.Realize (Sum.elim v
      ![(S.term i).realize (Sum.elim v fun j ↦ zs (Fin.castLE i.isLt.le j)), zs i])

/-- If `T` entails `kptDisjunctionFormula φ S`, then `S` wins the `k`-round Student–Teacher game
in every nonempty model `M` of `T`. -/
theorem studentWinsInModel_of_models_kptDisjunction {T : L.Theory} {k : ℕ}
    {φ : L.Formula (α ⊕ Fin 2)} {S : KPTWitnessStrategy L α k}
    (h : T ⊨ᵇ kptDisjunctionFormula φ S)
    (M : Type*) [L.Structure M] [M ⊨ T] [Nonempty M] :
    StudentWinsInModel M φ S := by
  intro v zs
  exact (realize_kptDisjunctionFormula φ S v zs).1
    (h.realize_formula M (v := Sum.elim v zs))

end Definitions

section WitnessingTheorem

variable {L : Language.{u, v}} {α : Type w}

/-- Checks whether every right-hand variable `Sum.inr j` occurring in `t` satisfies `j < i`, and if
so relabels `t` into `L.Term (α ⊕ Fin i)`, falling back to a default constant `c₀` otherwise. -/
private noncomputable def restrictTermToPrefix (c₀ : L.Constants) :
    ∀ (i : ℕ), L.Term (α ⊕ ℕ) → L.Term (α ⊕ Fin i)
  | _, .var (Sum.inl a) => .var (Sum.inl a)
  | i, .var (Sum.inr j) =>
    if h : j < i then .var (Sum.inr ⟨j, h⟩) else Constants.term c₀
  | i, .func f ts => .func f fun m ↦ restrictTermToPrefix c₀ i (ts m)

private theorem relabel_restrictTermToPrefix_eq_self [DecidableEq α] (c₀ : L.Constants)
    {i : ℕ} {t : L.Term (α ⊕ ℕ)}
    (ht : ∀ x ∈ t.varFinset, ∀ j : ℕ, x = Sum.inr j → j < i) :
    (restrictTermToPrefix c₀ i t).relabel (Sum.map id Fin.val) = t := by
  induction t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr j =>
      have hj : j < i := ht (Sum.inr j) (by simp [Term.varFinset]) j rfl
      simp [restrictTermToPrefix, hj]
  | func f ts ih =>
    simp only [restrictTermToPrefix, Term.relabel]
    congr 1
    funext m
    refine ih m fun x hx j hxj ↦ ht x ?_ j hxj
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨m, hx⟩

private theorem exists_nat_bound_varFinset [DecidableEq α] (t : L.Term (α ⊕ ℕ)) :
    ∃ N : ℕ, ∀ x ∈ t.varFinset, ∀ j : ℕ, x = Sum.inr j → j < N := by
  induction t with
  | var x =>
    cases x with
    | inl _ =>
      exact ⟨0, fun x hx j hxj ↦ by simp [Term.varFinset] at hx; cases hx.symm.trans hxj⟩
    | inr j₀ =>
      refine ⟨j₀ + 1, fun x hx j hxj ↦ ?_⟩
      simp only [Term.varFinset, Finset.mem_singleton] at hx
      cases hx.symm.trans hxj
      omega
  | func f ts ih =>
    classical
    choose b hb using ih
    refine ⟨(Finset.univ.sup b) + 1, fun x hx j hxj ↦ ?_⟩
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨m, hm⟩
    have hlt := hb m x hm j hxj
    have hle : b m ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ m)
    omega

/-- Converts an `L`-term in variables `α ⊕ ℕ` to a closed `L[[α ⊕ ℕ]]`-term on constants. -/
private def termToConstants (t : L.Term (α ⊕ ℕ)) : L[[α ⊕ ℕ]].Term Empty :=
  ((L.lhomWithConstants (α ⊕ ℕ)).onTerm t).subst fun x ↦ (L.con x).term

private theorem realize_termToConstants {M : Type*} [L.Structure M]
    [L[[α ⊕ ℕ]].Structure M] [(L.lhomWithConstants (α ⊕ ℕ)).IsExpansionOn M]
    (t : L.Term (α ⊕ ℕ)) (e : Empty → M) :
    (termToConstants t).realize e = t.realize (fun x : α ⊕ ℕ ↦ (L.con x : M)) := by
  rw [termToConstants, Term.realize_subst]
  have h1 := LHom.realize_onTerm (L.lhomWithConstants (α ⊕ ℕ)) t
    (fun x : α ⊕ ℕ ↦ ((L.con x).term : L[[α ⊕ ℕ]].Term Empty).realize e)
  refine h1.trans ?_
  congr 1
  funext x
  simp only [Constants.term, Term.realize_func]
  exact congr_arg (Structure.funMap (L.con x)) (Subsingleton.elim _ _)

/-- Closed `L[[α ⊕ ℕ]]`-sentence asserting `φ(c_α, t(c_α, d_ℕ), d_i)`. -/
private def stepSentence (φ : L.Formula (α ⊕ Fin 2)) (t : L.Term (α ⊕ ℕ)) (i : ℕ) :
    L[[α ⊕ ℕ]].Sentence :=
  ((L.lhomWithConstants (α ⊕ ℕ)).onFormula φ).subst
    (Sum.elim (fun a ↦ (L.con (Sum.inl a : α ⊕ ℕ)).term)
      ![termToConstants t, (L.con (Sum.inr i : α ⊕ ℕ)).term])

private theorem realize_stepSentence {M : Type*} [L.Structure M]
    [L[[α ⊕ ℕ]].Structure M] [(L.lhomWithConstants (α ⊕ ℕ)).IsExpansionOn M]
    (φ : L.Formula (α ⊕ Fin 2)) (t : L.Term (α ⊕ ℕ)) (i : ℕ) :
    M ⊨ stepSentence φ t i ↔
      φ.Realize (Sum.elim (fun a : α ↦ (L.con (Sum.inl a : α ⊕ ℕ) : M))
        ![t.realize (fun x : α ⊕ ℕ ↦ (L.con x : M)), (L.con (Sum.inr i : α ⊕ ℕ) : M)]) := by
  unfold Sentence.Realize Formula.Realize stepSentence
  rw [BoundedFormula.realize_subst]
  let empM : Empty → M := Empty.elim
  have hdef : (default : Empty → M) = empM := Subsingleton.elim _ _
  have h1 := LHom.realize_onBoundedFormula (L.lhomWithConstants (α ⊕ ℕ)) φ
    (v := fun x : α ⊕ Fin 2 ↦
      (Sum.elim (fun a ↦ ((L.con (Sum.inl a : α ⊕ ℕ)).term : L[[α ⊕ ℕ]].Term Empty))
        ![termToConstants t, (L.con (Sum.inr i : α ⊕ ℕ)).term] x).realize empM)
    (xs := default)
  rw [hdef]
  refine h1.trans ?_
  have hfun :
      (fun x : α ⊕ Fin 2 ↦
        (Sum.elim (fun a ↦ ((L.con (Sum.inl a : α ⊕ ℕ)).term : L[[α ⊕ ℕ]].Term Empty))
          ![termToConstants t, (L.con (Sum.inr i : α ⊕ ℕ)).term] x).realize empM) =
      Sum.elim (fun a : α ↦ (L.con (Sum.inl a : α ⊕ ℕ) : M))
        ![t.realize (fun x : α ⊕ ℕ ↦ (L.con x : M)), (L.con (Sum.inr i : α ⊕ ℕ) : M)] := by
    ext x
    cases x with
    | inl a =>
      simp only [Sum.elim_inl, Constants.term, Term.realize_func]
      exact congr_arg (Structure.funMap (L.con (Sum.inl a : α ⊕ ℕ))) (Subsingleton.elim _ _)
    | inr j =>
      match j with
      | ⟨0, _⟩ => exact realize_termToConstants t empM
      | ⟨1, _⟩ =>
        simp only [Sum.elim_inr, Constants.term]
        exact congr_arg (Structure.funMap (L.con (Sum.inr i : α ⊕ ℕ))) (Subsingleton.elim _ _)
  rw [hfun]

private theorem subtype_realize_term {M : Type*} [L.Structure M] (N : L.Substructure M)
    {β : Type*} (v : β → N) (t : L.Term β) :
    ((@Term.realize L N inferInstance β v t : N) : M) = t.realize (fun x ↦ (v x : M)) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    change Substructure.subtype N
      (Structure.funMap f fun m ↦ @Term.realize L N inferInstance β v (ts m)) =
      Structure.funMap f fun m ↦ (ts m).realize (fun x ↦ (v x : M))
    rw [HomClass.map_fun]
    congr 1
    funext m
    exact ih m

/-- **Krajíček–Pudlák–Takeuti Witnessing Theorem** (Herbrand's theorem for `∀∃∀` formulas over
universal theories): let `L` be a first-order language with countably many function symbols and at
least one constant symbol, let `T : L.Theory` be a universal theory (`T.IsUniversal`), and let
`φ : L.Formula (α ⊕ Fin 2)` be a quantifier-free formula over a countable parameter set `α`.
If `T ⊨ᵇ forallExistsForallFormula φ` (meaning `T` entails `∀ x⃗ ∃ y ∀ z φ(x⃗, y, z)`), then there
exist a positive round bound `k ≥ 1` and a `k`-round adaptive term strategy
`S : KPTWitnessStrategy L α k` such that `T ⊨ᵇ kptDisjunctionFormula φ S`. -/
theorem exists_kpt_witness_of_isUniversal
    [Countable α] [Countable (Σ l, L.Functions l)] [Nonempty L.Constants]
    {T : L.Theory} [T.IsUniversal]
    {φ : L.Formula (α ⊕ Fin 2)} (hφ : φ.IsQF)
    (hAE : T ⊨ᵇ forallExistsForallFormula φ) :
    ∃ (k : ℕ) (_ : 0 < k) (S : KPTWitnessStrategy L α k),
      T ⊨ᵇ kptDisjunctionFormula φ S := by
  classical
  let c₀ : L.Constants := Classical.arbitrary L.Constants
  have _ : Nonempty (L.Term (α ⊕ ℕ)) := ⟨Constants.term c₀⟩
  obtain ⟨enumTerm, henumSurj⟩ := exists_surjective_nat (L.Term (α ⊕ ℕ))
  let stepPrefix : ∀ i : ℕ, L.Term (α ⊕ Fin i) :=
    fun i ↦ restrictTermToPrefix c₀ i (enumTerm i.unpair.1)
  let stepFull : ℕ → L.Term (α ⊕ ℕ) :=
    fun i ↦ (stepPrefix i).relabel (Sum.map id Fin.val)
  -- Every term `t : L.Term (α ⊕ ℕ)` appears as `stepFull i` at some step `i`.
  have hstepCovers : ∀ t : L.Term (α ⊕ ℕ), ∃ i : ℕ, stepFull i = t := by
    intro t
    obtain ⟨a, rfl⟩ := henumSurj t
    obtain ⟨N, hN⟩ := exists_nat_bound_varFinset (enumTerm a)
    refine ⟨Nat.pair a N, ?_⟩
    have hle : N ≤ Nat.pair a N := Nat.right_le_pair a N
    have hbound : ∀ x ∈ (enumTerm a).varFinset, ∀ j : ℕ, x = Sum.inr j → j < Nat.pair a N :=
      fun x hx j hxj ↦ lt_of_lt_of_le (hN x hx j hxj) hle
    dsimp only [stepFull, stepPrefix]
    rw [Nat.unpair_pair]
    exact relabel_restrictTermToPrefix_eq_self c₀ hbound
  by_contra hNoStrat
  push Not at hNoStrat
  -- Expand `L` by constants for `α ⊕ ℕ` and negate every round `i : ℕ`.
  let negSet : Set (L[[α ⊕ ℕ]].Sentence) :=
    Set.range fun i : ℕ ↦ (stepSentence φ (stepFull i) i).not
  let Tstar : L[[α ⊕ ℕ]].Theory := (L.lhomWithConstants (α ⊕ ℕ)).onTheory T ∪ negSet
  have hFinSat : Tstar.IsFinitelySatisfiable := by
    intro F hF
    have hIdx : ∀ ψ : L[[α ⊕ ℕ]].Sentence, ψ ∈ F →
        ∃ b : ℕ, ψ ∈ (L.lhomWithConstants (α ⊕ ℕ)).onTheory T ∨
          ∃ i < b, ψ = (stepSentence φ (stepFull i) i).not := by
      intro ψ hψ
      rcases hF hψ with hTψ | ⟨i, rfl⟩
      · exact ⟨1, Or.inl hTψ⟩
      · exact ⟨i + 1, Or.inr ⟨i, Nat.lt_succ_self i, rfl⟩⟩
    choose b hb using fun ψ : F ↦ hIdx ψ.1 ψ.2
    let k : ℕ := (Finset.univ.sup b) + 1
    have hkPos : 0 < k := Nat.succ_pos _
    let Sk : KPTWitnessStrategy L α k := ⟨fun i ↦ stepPrefix i.1⟩
    have hNotModels : ¬ (T ⊨ᵇ kptDisjunctionFormula φ Sk) := hNoStrat k hkPos Sk
    rw [Theory.models_formula_iff] at hNotModels
    push Not at hNotModels
    rcases hNotModels with ⟨M, v, hFalseDisj⟩
    have hEachFalse : ∀ i : Fin k,
        ¬ φ.Realize (Sum.elim (v ∘ Sum.inl)
          ![(stepPrefix i.1).realize (Sum.elim (v ∘ Sum.inl)
            fun j ↦ v (Sum.inr (Fin.castLE i.isLt.le j))), v (Sum.inr i)]) := by
      intro i hi
      apply hFalseDisj
      have hsplit : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
        ext x; cases x <;> rfl
      rw [hsplit]
      exact (realize_kptDisjunctionFormula φ Sk (v ∘ Sum.inl) (v ∘ Sum.inr)).2 ⟨i, hi⟩
    let val : α ⊕ ℕ → M := Sum.elim (v ∘ Sum.inl) fun i ↦
      if hi : i < k then v (Sum.inr ⟨i, hi⟩) else Classical.arbitrary M
    let hConstStruct : (constantsOn (α ⊕ ℕ)).Structure M := constantsOn.structure val
    have hMT : M ⊨ (L.lhomWithConstants (α ⊕ ℕ)).onTheory T :=
      (LHom.onTheory_model _ _).2 M.is_model
    have hMF : M ⊨ (F : L[[α ⊕ ℕ]].Theory) := by
      rw [Theory.model_iff]
      intro ψ hψ
      rcases hb ⟨ψ, hψ⟩ with hTψ | ⟨i, hik, hψeq⟩
      · exact Theory.realize_sentence_of_mem _ hTψ
      · have hik' : i < k := lt_of_lt_of_le hik
          (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ (⟨ψ, hψ⟩ : F))))
        change ψ = (stepSentence φ (stepFull i) i).not at hψeq
        rw [hψeq, Sentence.realize_not, realize_stepSentence φ (stepFull i) i]
        have hconEq : (fun x : α ⊕ ℕ ↦ (L.con x : M)) = val := rfl
        have hconInl : (fun a : α ↦ (L.con (Sum.inl a : α ⊕ ℕ) : M)) = v ∘ Sum.inl := rfl
        have hconInr : (L.con (Sum.inr i : α ⊕ ℕ) : M) = v (Sum.inr ⟨i, hik'⟩) := by
          change val (Sum.inr i) = v (Sum.inr ⟨i, hik'⟩)
          simp [val, hik']
        have htermEq : (stepFull i).realize val =
            (stepPrefix i).realize (Sum.elim (v ∘ Sum.inl)
              fun j ↦ v (Sum.inr (Fin.castLE hik'.le j))) := by
          dsimp only [stepFull]
          rw [Term.realize_relabel]
          congr 1
          ext x
          cases x with
          | inl a => rfl
          | inr j =>
            have hj : j.1 < k := lt_trans j.2 hik'
            simp [val, hj, Fin.castLE]
        rw [hconEq, hconInl, hconInr, htermEq]
        exact hEachFalse ⟨i, hik'⟩
    exact Theory.Model.isSatisfiable M
  -- Apply first-order compactness to obtain a model `Mstar ⊨ Tstar`.
  obtain ⟨Mstar⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.2 hFinSat
  let hReduct : L.Structure Mstar := (L.lhomWithConstants (α ⊕ ℕ)).reduct Mstar
  have hExp : (L.lhomWithConstants (α ⊕ ℕ)).IsExpansionOn Mstar :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants (α ⊕ ℕ)) Mstar
  have hMstarOn : Mstar ⊨ (L.lhomWithConstants (α ⊕ ℕ)).onTheory T :=
    Mstar.subtheoryModel Set.subset_union_left |>.is_model
  have hMstarT : Mstar ⊨ T := (LHom.onTheory_model (L.lhomWithConstants (α ⊕ ℕ)) T).1 hMstarOn
  let cVal : α ⊕ ℕ → Mstar := fun x ↦ (L.con x : Mstar)
  -- Form the `L`-substructure generated by all constants `cVal (α ⊕ ℕ)`.
  let N : L.Substructure Mstar := Substructure.closure L (Set.range cVal)
  have hcMem : ∀ x : α ⊕ ℕ, cVal x ∈ N := fun x ↦ Substructure.subset_closure ⟨x, rfl⟩
  let cN : α ⊕ ℕ → N := fun x ↦ ⟨cVal x, hcMem x⟩
  have hNonemptyN : Nonempty N := ⟨cN (Sum.inr 0)⟩
  -- Since `T` is universal, `N ⊨ T` automatically via `Substructure.models_of_isUniversal`.
  have hNAE : (forallExistsForallFormula φ).Realize (cN ∘ Sum.inl) :=
    hAE.realize_formula N
  rw [realize_forallExistsForallFormula] at hNAE
  obtain ⟨yN, hyN⟩ := hNAE
  -- Every element of `N = closure L (range cVal)` is the realization of some `L`-term on `cN`.
  have hyTerm : ∃ t : L.Term (α ⊕ ℕ), t.realize cN = yN := by
    obtain ⟨yVal, hyMem⟩ := yN
    suffices ∀ z ∈ N, ∃ t : L.Term (α ⊕ ℕ), ((t.realize cN : N) : Mstar) = z by
      obtain ⟨t, ht⟩ := this yVal hyMem
      exact ⟨t, Subtype.ext ht⟩
    intro z hz
    exact Substructure.closure_induction
      (p := fun w ↦ ∃ t : L.Term (α ⊕ ℕ), ((t.realize cN : N) : Mstar) = w) hz
      (fun _ hx ↦ by
        rcases hx with ⟨x, rfl⟩
        exact ⟨Term.var x, rfl⟩)
      (fun {m} f ts hts ↦ by
        choose tf htf using hts
        refine ⟨Term.func f tf, ?_⟩
        change Substructure.subtype N (Structure.funMap f fun j ↦ (tf j).realize cN) =
          Structure.funMap f ts
        rw [HomClass.map_fun]
        congr 1
        funext j
        exact htf j)
  obtain ⟨t, rfl⟩ := hyTerm
  obtain ⟨i, hiEq⟩ := hstepCovers t
  have hRealizeN : φ.Realize (Sum.elim (cN ∘ Sum.inl) ![(stepFull i).realize cN,
    cN (Sum.inr i)]) := by
    rw [hiEq]
    exact hyN (cN (Sum.inr i))
  -- Push quantifier-free `φ` from `N` to `Mstar` along the substructure embedding `N.subtype`.
  have hRealizeM : φ.Realize
      (Sum.elim (cVal ∘ Sum.inl) ![(stepFull i).realize cVal, cVal (Sum.inr i)]) := by
    have hemb := (BoundedFormula.IsQF.realize_embedding hφ N.subtype
      (v := Sum.elim (cN ∘ Sum.inl) ![(stepFull i).realize cN, cN (Sum.inr i)])
      (xs := default)).2 hRealizeN
    have hcoeTerm : N.subtype ((stepFull i).realize cN) = (stepFull i).realize cVal :=
      subtype_realize_term N cN (stepFull i)
    have hcomp :
        N.subtype ∘ Sum.elim (cN ∘ Sum.inl) ![(stepFull i).realize cN, cN (Sum.inr i)] =
          Sum.elim (cVal ∘ Sum.inl) ![(stepFull i).realize cVal, cVal (Sum.inr i)] := by
      ext x
      cases x with
      | inl a => rfl
      | inr j =>
        match j with
        | ⟨0, _⟩ => exact hcoeTerm
        | ⟨1, _⟩ => rfl
    have hemp : N.subtype ∘ (default : Fin 0 → N) = default := Subsingleton.elim _ _
    rw [hcomp, hemp] at hemb
    exact hemb
  -- Compare with the negated sentence `(stepSentence φ (stepFull i) i).not ∈ Tstar` in `Mstar`.
  have hNegInTstar : (stepSentence φ (stepFull i) i).not ∈ Tstar :=
    Set.mem_union_right _ ⟨i, rfl⟩
  have hNegMstar : Mstar ⊨ (stepSentence φ (stepFull i) i).not :=
    Theory.realize_sentence_of_mem Tstar hNegInTstar
  rw [Sentence.realize_not] at hNegMstar
  exact hNegMstar ((realize_stepSentence φ (stepFull i) i).2 hRealizeM)

end WitnessingTheorem

section Examples

-- Private non-vacuity check on the Drinker's Paradox formula `∃ y ∀ z, (R(y) → R(z))`,
-- which genuinely requires 2 adaptive rounds (`t₀ = c₀`, `t₁(z₀) = z₀`).
private inductive DrinkerFunc : ℕ → Type
  | c₀ : DrinkerFunc 0

private inductive DrinkerRel : ℕ → Type
  | drinks : DrinkerRel 1

private abbrev drinkerLang : Language.{0, 0} where
  Functions := DrinkerFunc
  Relations := DrinkerRel

private instance : Countable (Σ l, drinkerLang.Functions l) := by
  refine Function.Injective.countable
    (f := fun s : Σ l, drinkerLang.Functions l ↦ match s with
      | ⟨0, .c₀⟩ => (0 : ℕ)) ?_
  rintro ⟨l₁, f₁⟩ ⟨l₂, f₂⟩ _
  cases f₁
  cases f₂
  rfl

private instance : Nonempty drinkerLang.Constants := ⟨DrinkerFunc.c₀⟩

private def drinkerAtom (j : Fin 2) : drinkerLang.Formula (Unit ⊕ Fin 2) :=
  Relations.boundedFormula₁ (L := drinkerLang) DrinkerRel.drinks (Term.var (Sum.inl (Sum.inr j)))

private def drinkerMatrix : drinkerLang.Formula (Unit ⊕ Fin 2) :=
  (drinkerAtom 0).imp (drinkerAtom 1)

private theorem realize_drinkerAtom (j : Fin 2) {M : Type*} [drinkerLang.Structure M]
    (w : Unit ⊕ Fin 2 → M) :
    (drinkerAtom j).Realize w ↔
      Structure.RelMap (L := drinkerLang) DrinkerRel.drinks ![w (Sum.inr j)] := by
  simp only [drinkerAtom, Formula.Realize, Relations.boundedFormula₁, Relations.boundedFormula]
  refine Eq.to_iff (congr_arg (Structure.RelMap (L := drinkerLang) DrinkerRel.drinks) ?_)
  funext i
  match i with
  | ⟨0, _⟩ => rfl

private theorem exists_drinker_kpt_witness :
    ∃ (k : ℕ) (_ : 0 < k) (S : KPTWitnessStrategy drinkerLang Unit k),
      (∅ : drinkerLang.Theory) ⊨ᵇ kptDisjunctionFormula drinkerMatrix S := by
  have _ : (∅ : drinkerLang.Theory).IsUniversal := ⟨fun _ h ↦ False.elim h⟩
  have hQF : drinkerMatrix.IsQF :=
    (Relations.isQF _ _).imp (Relations.isQF _ _)
  refine exists_kpt_witness_of_isUniversal hQF ?_
  rw [Theory.models_formula_iff]
  intro M v
  rw [realize_forallExistsForallFormula]
  by_cases hAll : ∀ z : M, (drinkerAtom 1).Realize (Sum.elim v ![Classical.arbitrary M, z])
  · refine ⟨Classical.arbitrary M, fun z ↦ ?_⟩
    simp only [drinkerMatrix, Formula.Realize, BoundedFormula.realize_imp]
    intro _
    have hz := (realize_drinkerAtom 1 _).1 (hAll z)
    exact (realize_drinkerAtom 1 _).2 hz
  · push Not at hAll
    obtain ⟨y₀, hy₀⟩ := hAll
    refine ⟨y₀, fun z ↦ ?_⟩
    simp only [drinkerMatrix, Formula.Realize, BoundedFormula.realize_imp]
    intro hy₀'
    exfalso
    apply hy₀
    have hy₀'' := (realize_drinkerAtom 0 (Sum.elim v ![y₀, z])).1 hy₀'
    exact (realize_drinkerAtom 1 (Sum.elim v ![Classical.arbitrary M, y₀])).2 hy₀''

end Examples

end FirstOrder

end PaperLib
