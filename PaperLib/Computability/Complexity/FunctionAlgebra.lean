/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import PaperLib.Analysis.DifferenceEquation.DiscreteODE

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Arity Numerical Function Algebras and Restricted Composition

This module develops the general algebraic framework of multi-arity numerical function classes
$f : (\mathrm{Fin}\ p \to \mathbb{N}) \to \mathbb{N}$ ($p \in \mathbb{N}$), standard composition
closure $[\mathscr{B}; \circ, \mathcal{O}_1, \dots, \mathcal{O}_k]$, restricted inner composition
closure $[\mathscr{B}; \circ_0, \mathcal{O}_1, \dots, \mathcal{O}_k]$ (where inner functions in
compositions are drawn strictly from the base algebra $\mathscr{B}$), syntactic
$\mathrm{sg}$-polynomial expressions with guarded recursive occurrences, and recursion schemas on
binary notation ($\mathrm{CRN}$, $\mathrm{FCRN}$, and $k$-bounded primitive recursion) under
standard Lean axioms.

## Main definitions

* `PaperLib.Computability.FuncClass`, `PaperLib.Computability.PredClass`,
  `PaperLib.Computability.FuncOp`: graded families of multi-arity natural-number functions,
  multi-arity predicates, and schema operators.
* `PaperLib.Computability.IsZeroOneValued`, `PaperLib.Computability.setIndicator`,
  `PaperLib.Computability.CharacterizesPredicates`: $\{0, 1\}$-valued functions, characteristic
  functions, and the predicate characterization relation $\mathbf{C} \equiv \mathscr{F}$.
* `PaperLib.Computability.IsClosedUnderComp`, `PaperLib.Computability.algClosure`,
  `PaperLib.Computability.restrictedAlgClosure`: standard and restricted-composition closures of a
  base function class under a set of operators.
* `PaperLib.Computability.SgPolyExpr`, `PaperLib.Computability.SgPolyExpr.RecUnderSign`,
  `PaperLib.Computability.SgPolyExpr.RecFree`: $\mathrm{sg}$-polynomial expressions over
  $\{+, -, \times, \mathrm{sg}\}$ and syntactic scope guards for recursive arguments.
* `PaperLib.Computability.natLen`, `PaperLib.Computability.natSg`,
  `PaperLib.Computability.natCosg`, `PaperLib.Computability.natMsp`,
  `PaperLib.Computability.natBit`, `PaperLib.Computability.natSmash`,
  `PaperLib.Computability.binSucc0`, `PaperLib.Computability.binSucc1`: standard numerical basis
  functions of implicit computational complexity.
* `PaperLib.Computability.IsCRN`, `PaperLib.Computability.IsFCRN`,
  `PaperLib.Computability.IsBoundedRec`: concatenation recursion on notation, full concatenation
  recursion on notation, and $k$-bounded primitive recursion.

## Main results

* `PaperLib.Computability.algClosure_induction`,
  `PaperLib.Computability.restrictedAlgClosure_induction`: structural induction principles for
  standard and restricted function-algebra closures under monotone operators.
* `PaperLib.Computability.restrictedAlgClosure_eq_of_unary_bridge`: invariance of
  restricted-composition closures $[\mathscr{B}_1; \circ_0, \mathcal{O}] =
  [\mathscr{B}_2; \circ_0, \mathcal{O}]$ when $\mathscr{B}_1$ and $\mathscr{B}_2$ translate into
  each other via unary combinators from a common composition- and projection-closed sub-basis.
* `PaperLib.Computability.SgPolyExpr.natAbs_eval_le_of_recUnderSign`: uniform growth bound on
  $\mathrm{sg}$-polynomial expressions whose recursive variable occurs only inside
  $\mathrm{sg}(\cdot)$, independent of the recursive argument value.

## References

* O. Bournez and A. Durand, *Recursion schemes, discrete differential equations and
  characterization of polynomial time computations*, in *44th International Symposium on
  Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs, Schloss Dagstuhl, 2019.
* P. Clote, *Sequential, machine-independent characterizations of the parallel complexity classes
  $\mathrm{ALOGTIME}$, $\mathrm{AC}^k$, $\mathrm{NC}^k$ and $\mathrm{NC}$*, in *Feasible
  Mathematics*, Birkhäuser, Boston, 1990, pp. 49–69, `doi:10.1007/978-1-4612-3466-1_4`.
* P. Clote and E. Kranakis, *Boolean Functions and Computation Models*, Texts in Theoretical
  Computer Science, Springer, Berlin, 2002, `ISBN 978-3-540-59436-9`.
* H. Ishihara, *Function algebraic characterizations of the polytime functions*, Computational
  Complexity **8** (1999), 346–356, `doi:10.1007/s000370050004`.
* I. Oitavem, *The polynomial hierarchy of functions and its levels*, Theoretical Computer Science
  **900** (2022), 25–34, `doi:10.1016/j.tcs.2021.11.013`.
-/

public section

namespace PaperLib.Computability

open PaperLib.DifferenceEquation

section FunctionClasses

/-- A multi-arity numerical function class assigns to each arity $p \in \mathbb{N}$ a set of
functions $(\mathrm{Fin}\ p \to \mathbb{N}) \to \mathbb{N}$. -/
abbrev FuncClass : Type :=
  ∀ p : ℕ, Set ((Fin p → ℕ) → ℕ)

/-- A multi-arity predicate class assigns to each arity $p \in \mathbb{N}$ a set of predicates
$\mathrm{Set}\ (\mathrm{Fin}\ p \to \mathbb{N})$. -/
abbrev PredClass : Type :=
  ∀ p : ℕ, Set (Set (Fin p → ℕ))

/-- An operator on multi-arity numerical function classes. -/
abbrev FuncOp : Type :=
  FuncClass → FuncClass

/-- A function $f : (\mathrm{Fin}\ p \to \mathbb{N}) \to \mathbb{N}$ is $\{0, 1\}$-valued when
$f(x) \le 1$ for all $x$. -/
@[expose]
def IsZeroOneValued {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∀ x, f x ≤ 1

/-- Characteristic $\{0, 1\}$-valued function of a set
$A \subseteq (\mathrm{Fin}\ p \to \mathbb{N})$. -/
noncomputable def setIndicator {p : ℕ} (A : Set (Fin p → ℕ)) (x : Fin p → ℕ) : ℕ := by
  classical
  exact if x ∈ A then 1 else 0

theorem setIndicator_of_mem {p : ℕ} {A : Set (Fin p → ℕ)} {x : Fin p → ℕ} (hx : x ∈ A) :
    setIndicator A x = 1 := by
  classical
  unfold setIndicator
  simp only [hx, ↓reduceIte]

theorem setIndicator_of_notMem {p : ℕ} {A : Set (Fin p → ℕ)} {x : Fin p → ℕ} (hx : x ∉ A) :
    setIndicator A x = 0 := by
  classical
  unfold setIndicator
  simp only [hx, ↓reduceIte]

theorem isZeroOneValued_setIndicator {p : ℕ} (A : Set (Fin p → ℕ)) :
    IsZeroOneValued (setIndicator A) := by
  intro x
  by_cases hx : x ∈ A
  · rw [setIndicator_of_mem hx]
  · rw [setIndicator_of_notMem hx]; exact Nat.zero_le 1

@[simp]
theorem setIndicator_eq_one_iff {p : ℕ} (A : Set (Fin p → ℕ)) (x : Fin p → ℕ) :
    setIndicator A x = 1 ↔ x ∈ A := by
  by_cases hx : x ∈ A
  · simp only [setIndicator_of_mem hx, hx]
  · simp only [setIndicator_of_notMem hx, hx, zero_ne_one]

@[simp]
theorem setIndicator_eq_zero_iff {p : ℕ} (A : Set (Fin p → ℕ)) (x : Fin p → ℕ) :
    setIndicator A x = 0 ↔ x ∉ A := by
  by_cases hx : x ∈ A
  · simp only [setIndicator_of_mem hx, hx, one_ne_zero, not_true_eq_false]
  · simp only [setIndicator_of_notMem hx, hx, not_false_eq_true]

/-- Lift a multi-arity predicate class $\mathbf{C}$ to the multi-arity function class of its
$\{0, 1\}$-valued characteristic functions. -/
def predClassToFuncClass (C : PredClass) : FuncClass :=
  fun p ↦ { f | IsZeroOneValued f ∧ { x | f x = 1 } ∈ C p }

theorem mem_predClassToFuncClass_iff {C : PredClass} {p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    f ∈ predClassToFuncClass C p ↔ IsZeroOneValued f ∧ { x | f x = 1 } ∈ C p := by
  unfold predClassToFuncClass
  rfl

theorem setIndicator_mem_predClassToFuncClass_iff {C : PredClass} {p : ℕ}
    {A : Set (Fin p → ℕ)} :
    setIndicator A ∈ predClassToFuncClass C p ↔ A ∈ C p := by
  rw [mem_predClassToFuncClass_iff]
  have hset : { x | setIndicator A x = 1 } = A := by
    ext x
    exact setIndicator_eq_one_iff A x
  rw [hset]
  exact ⟨fun h ↦ h.2, fun hA ↦ ⟨isZeroOneValued_setIndicator A, hA⟩⟩

/-- Every $\{0, 1\}$-valued function equals `setIndicator { x | f x = 1 }`. -/
theorem eq_setIndicator_of_isZeroOneValued {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : IsZeroOneValued f) :
    f = setIndicator { x | f x = 1 } := by
  funext x
  have hle := hf x
  by_cases hx : f x = 1
  · rw [hx, setIndicator_of_mem hx]
  · have hz : f x = 0 := by omega
    rw [hz, setIndicator_of_notMem hx]

/-- A predicate class $\mathbf{C}$ is characterized by the $\{0, 1\}$-valued functions in a
function class $\mathscr{F}$ ($\mathbf{C} \equiv \mathscr{F}$) when the $\{0, 1\}$-valued members
of $\mathscr{F}$ are precisely the characteristic functions of predicates in $\mathbf{C}$. -/
def CharacterizesPredicates (C : PredClass) (F : FuncClass) : Prop :=
  ∀ p (f : (Fin p → ℕ) → ℕ),
    (f ∈ F p ∧ IsZeroOneValued f) ↔ f ∈ predClassToFuncClass C p

/-- Equivalent characterization of `CharacterizesPredicates C F` directly via `setIndicator`. -/
theorem characterizesPredicates_iff_setIndicator {C : PredClass} {F : FuncClass} :
    CharacterizesPredicates C F ↔
      ∀ p (A : Set (Fin p → ℕ)), A ∈ C p ↔ setIndicator A ∈ F p := by
  unfold CharacterizesPredicates
  constructor
  · intro h p A
    rw [← setIndicator_mem_predClassToFuncClass_iff, ← h p (setIndicator A)]
    exact ⟨fun ⟨hF, _⟩ ↦ hF, fun hF ↦ ⟨hF, isZeroOneValued_setIndicator A⟩⟩
  · intro h p f
    rw [mem_predClassToFuncClass_iff]
    constructor
    · rintro ⟨hF, h01⟩
      refine ⟨h01, (h p { x | f x = 1 }).mpr ?_⟩
      rwa [← eq_setIndicator_of_isZeroOneValued h01]
    · rintro ⟨h01, hC⟩
      rw [eq_setIndicator_of_isZeroOneValued h01]
      exact ⟨(h p _).mp hC, isZeroOneValued_setIndicator _⟩

end FunctionClasses

section Closures

/-- Closure of `outer` under multi-arity composition whose inner functions come from `inner`:
if $h \in \mathrm{outer}\ m$ and $g_0, \dots, g_{m-1} \in \mathrm{inner}\ p$, then
$x \mapsto h(g_0(x), \dots, g_{m-1}(x)) \in \mathrm{outer}\ p$. -/
@[expose]
def IsClosedUnderComp (inner outer : FuncClass) : Prop :=
  ∀ ⦃m p : ℕ⦄ (h : (Fin m → ℕ) → ℕ) (g : Fin m → (Fin p → ℕ) → ℕ),
    h ∈ outer m → (∀ i, g i ∈ inner p) → (fun x ↦ h (fun i ↦ g i x)) ∈ outer p

/-- Standard function-algebra closure $[\mathscr{B}; \circ, \mathcal{O}_1, \dots, \mathcal{O}_k]$,
closed under arbitrary composition and all operators in `ops`. -/
def algClosure (B : FuncClass) (ops : Set FuncOp) : FuncClass :=
  sInf { F : FuncClass | B ≤ F ∧ IsClosedUnderComp F F ∧ ∀ op ∈ ops, op F ≤ F }

/-- Restricted-composition function-algebra closure
$[\mathscr{B}; \circ_0, \mathcal{O}_1, \dots, \mathcal{O}_k]$, where inner functions in compositions
must belong to the base class $\mathscr{B}$. -/
def restrictedAlgClosure (B : FuncClass) (ops : Set FuncOp) : FuncClass :=
  sInf { F : FuncClass | B ≤ F ∧ IsClosedUnderComp B F ∧ ∀ op ∈ ops, op F ≤ F }

theorem le_algClosure (B : FuncClass) (ops : Set FuncOp) :
    B ≤ algClosure B ops := by
  unfold algClosure
  exact le_sInf fun _ hF ↦ hF.1

theorem algClosure_closed_comp (B : FuncClass) (ops : Set FuncOp) :
    IsClosedUnderComp (algClosure B ops) (algClosure B ops) := by
  intro m p h g hh hg
  change (fun x ↦ h (fun i ↦ g i x)) ∈
    (sInf { F : FuncClass | B ≤ F ∧ IsClosedUnderComp F F ∧ ∀ op ∈ ops, op F ≤ F }) p
  rw [sInf_apply]
  refine Set.mem_iInter.mpr fun ⟨F, hF⟩ ↦ ?_
  have hle : algClosure B ops ≤ F := by
    unfold algClosure
    exact sInf_le hF
  exact hF.2.1 h g (hle m hh) fun i ↦ hle p (hg i)

theorem algClosure_closed_op {B : FuncClass} {ops : Set FuncOp} {op : FuncOp}
    (hop_mem : op ∈ ops) (hop_mono : Monotone op) :
    op (algClosure B ops) ≤ algClosure B ops := by
  refine le_sInf fun F hF ↦ ?_
  have hle : algClosure B ops ≤ F := by
    unfold algClosure
    exact sInf_le hF
  exact (hop_mono hle).trans (hF.2.2 op hop_mem)

theorem algClosure_le {B F : FuncClass} {ops : Set FuncOp}
    (hBF : B ≤ F) (hcomp : IsClosedUnderComp F F) (hops : ∀ op ∈ ops, op F ≤ F) :
    algClosure B ops ≤ F := by
  unfold algClosure
  exact sInf_le ⟨hBF, hcomp, hops⟩

/-- Monotonicity of `algClosure` in both the base class and operator set. -/
theorem algClosure_mono {B₁ B₂ : FuncClass} {ops₁ ops₂ : Set FuncOp}
    (hB : B₁ ≤ B₂) (hops : ops₁ ⊆ ops₂) :
    algClosure B₁ ops₁ ≤ algClosure B₂ ops₂ := by
  unfold algClosure
  exact sInf_le_sInf fun _ ⟨hBF, hcomp, hopF⟩ ↦
    ⟨hB.trans hBF, hcomp, fun op hop ↦ hopF op (hops hop)⟩

/-- Structural induction principle for `algClosure B ops` when all operators in `ops` are
monotone. -/
theorem algClosure_induction {B : FuncClass} {ops : Set FuncOp}
    (hmono : ∀ op ∈ ops, Monotone op)
    {P : ∀ p, ((Fin p → ℕ) → ℕ) → Prop}
    (hbase : ∀ p f, f ∈ B p → P p f)
    (hcomp : ∀ {m p : ℕ} (h : (Fin m → ℕ) → ℕ) (g : Fin m → (Fin p → ℕ) → ℕ),
      h ∈ algClosure B ops m → P m h →
      (∀ i, g i ∈ algClosure B ops p) → (∀ i, P p (g i)) →
      P p (fun x ↦ h (fun i ↦ g i x)))
    (hops : ∀ op ∈ ops, ∀ p f,
      f ∈ op (fun q ↦ { h ∈ algClosure B ops q | P q h }) p → P p f) :
    ∀ p f, f ∈ algClosure B ops p → P p f := by
  let S : FuncClass := fun q ↦ { h ∈ algClosure B ops q | P q h }
  have hS_le : S ≤ algClosure B ops := fun _ _ hf ↦ hf.1
  have hle : algClosure B ops ≤ S := by
    refine algClosure_le ?_ ?_ ?_
    · exact fun p f hf ↦ ⟨le_algClosure B ops p hf, hbase p f hf⟩
    · intro m p h g hh hg
      exact ⟨algClosure_closed_comp B ops h g hh.1 (fun i ↦ (hg i).1),
        hcomp h g hh.1 hh.2 (fun i ↦ (hg i).1) (fun i ↦ (hg i).2)⟩
    · intro op hop p f hf
      have hf_alg : f ∈ algClosure B ops p :=
        algClosure_closed_op hop (hmono op hop) p (hmono op hop hS_le p hf)
      exact ⟨hf_alg, hops op hop p f hf⟩
  exact fun p f hf ↦ (hle p hf).2

theorem le_restrictedAlgClosure (B : FuncClass) (ops : Set FuncOp) :
    B ≤ restrictedAlgClosure B ops := by
  unfold restrictedAlgClosure
  exact le_sInf fun _ hF ↦ hF.1

theorem restrictedAlgClosure_closed_comp (B : FuncClass) (ops : Set FuncOp) :
    IsClosedUnderComp B (restrictedAlgClosure B ops) := by
  intro m p h g hh hg
  change (fun x ↦ h (fun i ↦ g i x)) ∈
    (sInf { F : FuncClass | B ≤ F ∧ IsClosedUnderComp B F ∧ ∀ op ∈ ops, op F ≤ F }) p
  rw [sInf_apply]
  refine Set.mem_iInter.mpr fun ⟨F, hF⟩ ↦ ?_
  have hle : restrictedAlgClosure B ops ≤ F := by
    unfold restrictedAlgClosure
    exact sInf_le hF
  exact hF.2.1 h g (hle m hh) hg

theorem restrictedAlgClosure_closed_op {B : FuncClass} {ops : Set FuncOp} {op : FuncOp}
    (hop_mem : op ∈ ops) (hop_mono : Monotone op) :
    op (restrictedAlgClosure B ops) ≤ restrictedAlgClosure B ops := by
  refine le_sInf fun F hF ↦ ?_
  have hle : restrictedAlgClosure B ops ≤ F := by
    unfold restrictedAlgClosure
    exact sInf_le hF
  exact (hop_mono hle).trans (hF.2.2 op hop_mem)

theorem restrictedAlgClosure_le {B F : FuncClass} {ops : Set FuncOp}
    (hBF : B ≤ F) (hcomp : IsClosedUnderComp B F) (hops : ∀ op ∈ ops, op F ≤ F) :
    restrictedAlgClosure B ops ≤ F := by
  unfold restrictedAlgClosure
  exact sInf_le ⟨hBF, hcomp, hops⟩

/-- Monotonicity of `restrictedAlgClosure` in both the base class and operator set. -/
theorem restrictedAlgClosure_mono {B₁ B₂ : FuncClass} {ops₁ ops₂ : Set FuncOp}
    (hB : B₁ ≤ B₂) (hops : ops₁ ⊆ ops₂) :
    restrictedAlgClosure B₁ ops₁ ≤ restrictedAlgClosure B₂ ops₂ := by
  unfold restrictedAlgClosure
  refine sInf_le_sInf fun F ⟨hBF, hcompF, hopsF⟩ ↦ ⟨hB.trans hBF, ?_,
    fun op hop ↦ hopsF op (hops hop)⟩
  intro m p h g hh hg
  exact hcompF h g hh fun i ↦ hB p (hg i)

/-- Every restricted-composition algebra closure is contained in the corresponding standard
composition algebra closure. -/
theorem restrictedAlgClosure_le_algClosure (B : FuncClass) (ops : Set FuncOp) :
    restrictedAlgClosure B ops ≤ algClosure B ops := by
  unfold restrictedAlgClosure algClosure
  refine sInf_le_sInf fun F ⟨hBF, hcompF, hopsF⟩ ↦ ⟨hBF, ?_, hopsF⟩
  intro m p h g hh hg
  exact hcompF h g hh fun i ↦ hBF p (hg i)

/-- Structural induction principle for `restrictedAlgClosure B ops` when all operators in `ops` are
monotone. -/
theorem restrictedAlgClosure_induction {B : FuncClass} {ops : Set FuncOp}
    (hmono : ∀ op ∈ ops, Monotone op)
    {P : ∀ p, ((Fin p → ℕ) → ℕ) → Prop}
    (hbase : ∀ p f, f ∈ B p → P p f)
    (hcomp : ∀ {m p : ℕ} (h : (Fin m → ℕ) → ℕ) (g : Fin m → (Fin p → ℕ) → ℕ),
      h ∈ restrictedAlgClosure B ops m → P m h →
      (∀ i, g i ∈ B p) →
      P p (fun x ↦ h (fun i ↦ g i x)))
    (hops : ∀ op ∈ ops, ∀ p f,
      f ∈ op (fun q ↦ { h ∈ restrictedAlgClosure B ops q | P q h }) p → P p f) :
    ∀ p f, f ∈ restrictedAlgClosure B ops p → P p f := by
  let S : FuncClass := fun q ↦ { h ∈ restrictedAlgClosure B ops q | P q h }
  have hS_le : S ≤ restrictedAlgClosure B ops := fun _ _ hf ↦ hf.1
  have hle : restrictedAlgClosure B ops ≤ S := by
    refine restrictedAlgClosure_le ?_ ?_ ?_
    · exact fun p f hf ↦ ⟨le_restrictedAlgClosure B ops p hf, hbase p f hf⟩
    · intro m p h g hh hg
      exact ⟨restrictedAlgClosure_closed_comp B ops h g hh.1 hg, hcomp h g hh.1 hh.2 hg⟩
    · intro op hop p f hf
      have hf_alg : f ∈ restrictedAlgClosure B ops p :=
        restrictedAlgClosure_closed_op hop (hmono op hop) p (hmono op hop hS_le p hf)
      exact ⟨hf_alg, hops op hop p f hf⟩
  exact fun p f hf ↦ (hle p hf).2

/-- One-sided restricted-closure inclusion when every function in `B₁` either belongs to `B₂` or
factors as a unary combinator from `C ⊆ B₂` applied to a function in `B₂`. -/
theorem restrictedAlgClosure_le_of_unary_bridge {C B₁ B₂ : FuncClass} {ops : Set FuncOp}
    (hmono : ∀ op ∈ ops, Monotone op)
    (hCB₂ : C ≤ B₂)
    (hproj : ∀ p (i : Fin p), (fun x : Fin p → ℕ ↦ x i) ∈ C p)
    (hcompC : IsClosedUnderComp C C)
    (hbridge : ∀ p (g : (Fin p → ℕ) → ℕ), g ∈ B₁ p →
      g ∈ B₂ p ∨ ∃ (u : (Fin 1 → ℕ) → ℕ) (g' : (Fin p → ℕ) → ℕ),
        u ∈ C 1 ∧ g' ∈ B₂ p ∧ ∀ x, g x = u (Fin.cons (g' x) Fin.elim0)) :
    restrictedAlgClosure B₁ ops ≤ restrictedAlgClosure B₂ ops := by
  intro p0 f0 hf0
  refine restrictedAlgClosure_induction (P := fun q g ↦ g ∈ restrictedAlgClosure B₂ ops q)
    hmono ?_ ?_ ?_ p0 f0 hf0
  · intro p f hf
    rcases hbridge p f hf with hf2 | ⟨u, g', huC, hg'2, hfg⟩
    · exact le_restrictedAlgClosure B₂ ops p hf2
    · have huR : u ∈ restrictedAlgClosure B₂ ops 1 :=
        le_restrictedAlgClosure B₂ ops 1 (hCB₂ 1 huC)
      have hcomp := restrictedAlgClosure_closed_comp B₂ ops u
        (fun _ : Fin 1 ↦ g') huR (fun _ ↦ hg'2)
      have heq : f = fun x ↦ u (fun _ ↦ g' x) := by
        funext x
        rw [hfg x]
        refine congrArg u (funext fun i ↦ ?_)
        exact Fin.cases rfl (fun j ↦ j.elim0) i
      exact heq ▸ hcomp
  · intro m p h g _ hhR₂ hgB₁
    have hchoice : ∀ i : Fin m, ∃ (w : (Fin m → ℕ) → ℕ) (g' : (Fin p → ℕ) → ℕ),
        w ∈ B₂ m ∧ g' ∈ B₂ p ∧ ∀ (z : Fin m → ℕ) (x : Fin p → ℕ),
          (z i = g' x → w z = g i x) := by
      intro i
      rcases hbridge p (g i) (hgB₁ i) with hgi2 | ⟨u, g', huC, hg'2, hgi⟩
      · refine ⟨fun z ↦ z i, g i, hCB₂ m (hproj m i), hgi2, fun _ _ hzx ↦ hzx⟩
      · let w : (Fin m → ℕ) → ℕ := fun z ↦ u (Fin.cons (z i) Fin.elim0)
        have hwC : w ∈ C m := by
          have hc := hcompC u (fun _ : Fin 1 ↦ fun z : Fin m → ℕ ↦ z i) huC
            (fun _ ↦ hproj m i)
          have hweq : w = fun z ↦ u (fun _ ↦ z i) := by
            funext z
            refine congrArg u (funext fun j ↦ ?_)
            exact Fin.cases rfl (fun k ↦ k.elim0) j
          exact hweq ▸ hc
        refine ⟨w, g', hCB₂ m hwC, hg'2, fun z x hzx ↦ ?_⟩
        change u (Fin.cons (z i) Fin.elim0) = g i x
        rw [hzx, hgi x]
    choose w g' hwB₂ hg'B₂ hspec using hchoice
    have hh' : (fun z ↦ h (fun i ↦ w i z)) ∈ restrictedAlgClosure B₂ ops m :=
      restrictedAlgClosure_closed_comp B₂ ops h w hhR₂ hwB₂
    have hh'' : (fun x ↦ h (fun i ↦ w i (fun j ↦ g' j x))) ∈ restrictedAlgClosure B₂ ops p :=
      restrictedAlgClosure_closed_comp B₂ ops (fun z ↦ h (fun i ↦ w i z)) g' hh' hg'B₂
    have heq : (fun x ↦ h (fun i ↦ g i x)) = fun x ↦ h (fun i ↦ w i (fun j ↦ g' j x)) := by
      funext x
      refine congrArg h (funext fun i ↦ ?_)
      exact (hspec i (fun j ↦ g' j x) x rfl).symm
    rwa [heq]
  · intro op hop p f hf
    have hsub :
        (fun q ↦ { h ∈ restrictedAlgClosure B₁ ops q | h ∈ restrictedAlgClosure B₂ ops q }) ≤
          restrictedAlgClosure B₂ ops := fun _ _ hh ↦ hh.2
    exact restrictedAlgClosure_closed_op hop (hmono op hop) p (hmono op hop hsub p hf)

/-- Algebraic equality $[\mathscr{B}_1; \circ_0, \mathcal{O}] =
[\mathscr{B}_2; \circ_0, \mathcal{O}]$ when $\mathscr{B}_1$ and $\mathscr{B}_2$ mutually translate
via unary combinators from a common composition- and projection-closed sub-basis $\mathscr{C}$. -/
theorem restrictedAlgClosure_eq_of_unary_bridge {C B₁ B₂ : FuncClass} {ops : Set FuncOp}
    (hmono : ∀ op ∈ ops, Monotone op)
    (hCB₁ : C ≤ B₁) (hCB₂ : C ≤ B₂)
    (hproj : ∀ p (i : Fin p), (fun x : Fin p → ℕ ↦ x i) ∈ C p)
    (hcompC : IsClosedUnderComp C C)
    (h₁₂ : ∀ p (g : (Fin p → ℕ) → ℕ), g ∈ B₁ p →
      g ∈ B₂ p ∨ ∃ (u : (Fin 1 → ℕ) → ℕ) (g' : (Fin p → ℕ) → ℕ),
        u ∈ C 1 ∧ g' ∈ B₂ p ∧ ∀ x, g x = u (Fin.cons (g' x) Fin.elim0))
    (h₂₁ : ∀ p (g : (Fin p → ℕ) → ℕ), g ∈ B₂ p →
      g ∈ B₁ p ∨ ∃ (u : (Fin 1 → ℕ) → ℕ) (g' : (Fin p → ℕ) → ℕ),
        u ∈ C 1 ∧ g' ∈ B₁ p ∧ ∀ x, g x = u (Fin.cons (g' x) Fin.elim0)) :
    restrictedAlgClosure B₁ ops = restrictedAlgClosure B₂ ops :=
  le_antisymm
    (restrictedAlgClosure_le_of_unary_bridge hmono hCB₂ hproj hcompC h₁₂)
    (restrictedAlgClosure_le_of_unary_bridge hmono hCB₁ hproj hcompC h₂₁)

end Closures

section SgPolynomials

/-- Syntactic $\mathrm{sg}$-polynomial expressions over $\{+, -, \times, \mathrm{sg}\}$ in $n$
non-recursive integer variables `var i` and one distinguished recursive variable `recVar`. -/
inductive SgPolyExpr (n : ℕ) : Type
  /-- Integer constant literal. -/
  | const (c : ℤ) : SgPolyExpr n
  /-- Non-recursive parameter variable $v_i$. -/
  | var (i : Fin n) : SgPolyExpr n
  /-- Recursive function call variable $f(x, y)$. -/
  | recVar : SgPolyExpr n
  /-- Integer sum $e_1 + e_2$. -/
  | add (e₁ e₂ : SgPolyExpr n) : SgPolyExpr n
  /-- Integer difference $e_1 - e_2$. -/
  | sub (e₁ e₂ : SgPolyExpr n) : SgPolyExpr n
  /-- Integer product $e_1 \times e_2$. -/
  | mul (e₁ e₂ : SgPolyExpr n) : SgPolyExpr n
  /-- Integer sign threshold $\mathrm{sg}(e) \in \{0, 1\}$. -/
  | sg (e : SgPolyExpr n) : SgPolyExpr n
  deriving DecidableEq

namespace SgPolyExpr

/-- Evaluate an `SgPolyExpr n` at parameter assignment `vars : Fin n → ℤ` and recursive argument
`recVal : ℤ`. -/
def eval {n : ℕ} : SgPolyExpr n → (Fin n → ℤ) → ℤ → ℤ
  | .const c, _, _ => c
  | .var i, vars, _ => vars i
  | .recVar, _, recVal => recVal
  | .add e₁ e₂, vars, recVal => e₁.eval vars recVal + e₂.eval vars recVal
  | .sub e₁ e₂, vars, recVal => e₁.eval vars recVal - e₂.eval vars recVal
  | .mul e₁ e₂, vars, recVal => e₁.eval vars recVal * e₂.eval vars recVal
  | .sg e, vars, recVal => intSign (e.eval vars recVal)

@[simp]
theorem eval_const {n : ℕ} (c : ℤ) (vars : Fin n → ℤ) (recVal : ℤ) :
    (const c).eval vars recVal = c := by
  unfold eval; rfl

@[simp]
theorem eval_var {n : ℕ} (i : Fin n) (vars : Fin n → ℤ) (recVal : ℤ) :
    (var i).eval vars recVal = vars i := by
  unfold eval; rfl

@[simp]
theorem eval_recVar {n : ℕ} (vars : Fin n → ℤ) (recVal : ℤ) :
    (recVar (n := n)).eval vars recVal = recVal := by
  unfold eval; rfl

@[simp]
theorem eval_add {n : ℕ} (e₁ e₂ : SgPolyExpr n) (vars : Fin n → ℤ) (recVal : ℤ) :
    (add e₁ e₂).eval vars recVal = e₁.eval vars recVal + e₂.eval vars recVal := by
  conv_lhs => unfold eval

@[simp]
theorem eval_sub {n : ℕ} (e₁ e₂ : SgPolyExpr n) (vars : Fin n → ℤ) (recVal : ℤ) :
    (sub e₁ e₂).eval vars recVal = e₁.eval vars recVal - e₂.eval vars recVal := by
  conv_lhs => unfold eval

@[simp]
theorem eval_mul {n : ℕ} (e₁ e₂ : SgPolyExpr n) (vars : Fin n → ℤ) (recVal : ℤ) :
    (mul e₁ e₂).eval vars recVal = e₁.eval vars recVal * e₂.eval vars recVal := by
  conv_lhs => unfold eval

@[simp]
theorem eval_sg {n : ℕ} (e : SgPolyExpr n) (vars : Fin n → ℤ) (recVal : ℤ) :
    (sg e).eval vars recVal = intSign (e.eval vars recVal) := by
  conv_lhs => unfold eval

/-- Syntactic predicate asserting that `recVar` occurs only inside `sg(...)` subexpressions. -/
def RecUnderSign {n : ℕ} : SgPolyExpr n → Prop
  | .const _ => True
  | .var _ => True
  | .recVar => False
  | .add e₁ e₂ => e₁.RecUnderSign ∧ e₂.RecUnderSign
  | .sub e₁ e₂ => e₁.RecUnderSign ∧ e₂.RecUnderSign
  | .mul e₁ e₂ => e₁.RecUnderSign ∧ e₂.RecUnderSign
  | .sg _ => True

theorem RecUnderSign.const {n : ℕ} (c : ℤ) : (SgPolyExpr.const (n := n) c).RecUnderSign := by
  unfold RecUnderSign; trivial

theorem RecUnderSign.var {n : ℕ} (i : Fin n) : (SgPolyExpr.var i).RecUnderSign := by
  unfold RecUnderSign; trivial

theorem RecUnderSign.add {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecUnderSign)
    (h₂ : e₂.RecUnderSign) : (SgPolyExpr.add e₁ e₂).RecUnderSign := by
  unfold RecUnderSign; exact ⟨h₁, h₂⟩

theorem RecUnderSign.sub {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecUnderSign)
    (h₂ : e₂.RecUnderSign) : (SgPolyExpr.sub e₁ e₂).RecUnderSign := by
  unfold RecUnderSign; exact ⟨h₁, h₂⟩

theorem RecUnderSign.mul {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecUnderSign)
    (h₂ : e₂.RecUnderSign) : (SgPolyExpr.mul e₁ e₂).RecUnderSign := by
  unfold RecUnderSign; exact ⟨h₁, h₂⟩

theorem RecUnderSign.sg {n : ℕ} (e : SgPolyExpr n) : (SgPolyExpr.sg e).RecUnderSign := by
  unfold RecUnderSign; trivial

/-- Syntactic predicate asserting that `recVar` does not occur anywhere in the expression
(defining *strict* linear $\lambda$-ODE schemas). -/
def RecFree {n : ℕ} : SgPolyExpr n → Prop
  | .const _ => True
  | .var _ => True
  | .recVar => False
  | .add e₁ e₂ => e₁.RecFree ∧ e₂.RecFree
  | .sub e₁ e₂ => e₁.RecFree ∧ e₂.RecFree
  | .mul e₁ e₂ => e₁.RecFree ∧ e₂.RecFree
  | .sg e => e.RecFree

theorem RecFree.const {n : ℕ} (c : ℤ) : (SgPolyExpr.const (n := n) c).RecFree := by
  unfold RecFree; trivial

theorem RecFree.var {n : ℕ} (i : Fin n) : (SgPolyExpr.var i).RecFree := by
  unfold RecFree; trivial

theorem RecFree.add {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecFree) (h₂ : e₂.RecFree) :
    (SgPolyExpr.add e₁ e₂).RecFree := by
  unfold RecFree; exact ⟨h₁, h₂⟩

theorem RecFree.sub {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecFree) (h₂ : e₂.RecFree) :
    (SgPolyExpr.sub e₁ e₂).RecFree := by
  unfold RecFree; exact ⟨h₁, h₂⟩

theorem RecFree.mul {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecFree) (h₂ : e₂.RecFree) :
    (SgPolyExpr.mul e₁ e₂).RecFree := by
  unfold RecFree; exact ⟨h₁, h₂⟩

theorem RecFree.sg {n : ℕ} {e : SgPolyExpr n} (h : e.RecFree) : (SgPolyExpr.sg e).RecFree := by
  unfold RecFree; exact h

/-- Every `RecFree` expression satisfies `RecUnderSign`. -/
theorem RecFree.recUnderSign {n : ℕ} {e : SgPolyExpr n} (h : e.RecFree) : e.RecUnderSign := by
  induction e with
  | const _ | var _ | sg _ => trivial
  | recVar => exact h
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Evaluation of a `RecFree` expression does not depend on `recVal`. -/
theorem RecFree.eval_eq {n : ℕ} {e : SgPolyExpr n} (h : e.RecFree) (vars : Fin n → ℤ)
    (r₁ r₂ : ℤ) :
    e.eval vars r₁ = e.eval vars r₂ := by
  induction e with
  | const _ | var _ => rfl
  | recVar => exact False.elim h
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [eval_add, ih₁ h.1, ih₂ h.2]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [eval_sub, ih₁ h.1, ih₂ h.2]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [eval_mul, ih₁ h.1, ih₂ h.2]
  | sg e ih =>
    simp only [eval_sg, ih h]

/-- Recursive-value-independent upper bound on `|(e.eval vars recVal)|` for expressions satisfying
`RecUnderSign`, given an upper bound `M` on all parameter magnitudes `|(vars i)|`. -/
@[expose]
def magnitudeBound {n : ℕ} : SgPolyExpr n → ℕ → ℕ
  | .const c, _ => c.natAbs
  | .var _, M => M
  | .recVar, _ => 0
  | .add e₁ e₂, M => e₁.magnitudeBound M + e₂.magnitudeBound M
  | .sub e₁ e₂, M => e₁.magnitudeBound M + e₂.magnitudeBound M
  | .mul e₁ e₂, M => e₁.magnitudeBound M * e₂.magnitudeBound M
  | .sg _, _ => 1

@[simp]
theorem magnitudeBound_const {n : ℕ} (c : ℤ) (M : ℕ) :
    (const (n := n) c).magnitudeBound M = c.natAbs :=
  rfl

@[simp]
theorem magnitudeBound_var {n : ℕ} (i : Fin n) (M : ℕ) :
    (var i).magnitudeBound M = M :=
  rfl

@[simp]
theorem magnitudeBound_recVar {n : ℕ} (M : ℕ) :
    (recVar (n := n)).magnitudeBound M = 0 :=
  rfl

@[simp]
theorem magnitudeBound_add {n : ℕ} (e₁ e₂ : SgPolyExpr n) (M : ℕ) :
    (add e₁ e₂).magnitudeBound M = e₁.magnitudeBound M + e₂.magnitudeBound M :=
  rfl

@[simp]
theorem magnitudeBound_sub {n : ℕ} (e₁ e₂ : SgPolyExpr n) (M : ℕ) :
    (sub e₁ e₂).magnitudeBound M = e₁.magnitudeBound M + e₂.magnitudeBound M :=
  rfl

@[simp]
theorem magnitudeBound_mul {n : ℕ} (e₁ e₂ : SgPolyExpr n) (M : ℕ) :
    (mul e₁ e₂).magnitudeBound M = e₁.magnitudeBound M * e₂.magnitudeBound M :=
  rfl

@[simp]
theorem magnitudeBound_sg {n : ℕ} (e : SgPolyExpr n) (M : ℕ) :
    (sg e).magnitudeBound M = 1 :=
  rfl

/-- Monotonicity of `magnitudeBound` in the parameter bound `M`. -/
theorem magnitudeBound_mono {n : ℕ} (e : SgPolyExpr n) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    e.magnitudeBound M₁ ≤ e.magnitudeBound M₂ := by
  induction e with
  | const _ | recVar | sg _ => unfold magnitudeBound; exact le_rfl
  | var _ => unfold magnitudeBound; exact hM
  | add e₁ e₂ ih₁ ih₂ | sub e₁ e₂ ih₁ ih₂ =>
    unfold magnitudeBound
    exact Nat.add_le_add (ih₁) (ih₂)
  | mul e₁ e₂ ih₁ ih₂ =>
    unfold magnitudeBound
    exact Nat.mul_le_mul (ih₁) (ih₂)

/-- Syntactic degree of an `SgPolyExpr` for polynomial growth bounding. -/
@[expose]
def polyDeg {n : ℕ} : SgPolyExpr n → ℕ
  | .const _ | .recVar | .sg _ => 0
  | .var _ => 1
  | .add e₁ e₂ | .sub e₁ e₂ => max e₁.polyDeg e₂.polyDeg
  | .mul e₁ e₂ => e₁.polyDeg + e₂.polyDeg

@[simp]
theorem polyDeg_const {n : ℕ} (c : ℤ) :
    (const (n := n) c).polyDeg = 0 :=
  rfl

@[simp]
theorem polyDeg_var {n : ℕ} (i : Fin n) :
    (var i).polyDeg = 1 :=
  rfl

@[simp]
theorem polyDeg_recVar {n : ℕ} :
    (recVar (n := n)).polyDeg = 0 :=
  rfl

@[simp]
theorem polyDeg_add {n : ℕ} (e₁ e₂ : SgPolyExpr n) :
    (add e₁ e₂).polyDeg = max e₁.polyDeg e₂.polyDeg :=
  rfl

@[simp]
theorem polyDeg_sub {n : ℕ} (e₁ e₂ : SgPolyExpr n) :
    (sub e₁ e₂).polyDeg = max e₁.polyDeg e₂.polyDeg :=
  rfl

@[simp]
theorem polyDeg_mul {n : ℕ} (e₁ e₂ : SgPolyExpr n) :
    (mul e₁ e₂).polyDeg = e₁.polyDeg + e₂.polyDeg :=
  rfl

@[simp]
theorem polyDeg_sg {n : ℕ} (e : SgPolyExpr n) :
    (sg e).polyDeg = 0 :=
  rfl

/-- Syntactic coefficient constant of an `SgPolyExpr` for polynomial growth bounding. -/
@[expose]
def polyCoeff {n : ℕ} : SgPolyExpr n → ℕ
  | .const c => c.natAbs + 1
  | .var _ | .recVar | .sg _ => 1
  | .add e₁ e₂ | .sub e₁ e₂ => e₁.polyCoeff + e₂.polyCoeff
  | .mul e₁ e₂ => e₁.polyCoeff * e₂.polyCoeff

@[simp]
theorem polyCoeff_const {n : ℕ} (c : ℤ) :
    (const (n := n) c).polyCoeff = c.natAbs + 1 :=
  rfl

@[simp]
theorem polyCoeff_var {n : ℕ} (i : Fin n) :
    (var i).polyCoeff = 1 :=
  rfl

@[simp]
theorem polyCoeff_recVar {n : ℕ} :
    (recVar (n := n)).polyCoeff = 1 :=
  rfl

@[simp]
theorem polyCoeff_add {n : ℕ} (e₁ e₂ : SgPolyExpr n) :
    (add e₁ e₂).polyCoeff = e₁.polyCoeff + e₂.polyCoeff :=
  rfl

@[simp]
theorem polyCoeff_sub {n : ℕ} (e₁ e₂ : SgPolyExpr n) :
    (sub e₁ e₂).polyCoeff = e₁.polyCoeff + e₂.polyCoeff :=
  rfl

@[simp]
theorem polyCoeff_mul {n : ℕ} (e₁ e₂ : SgPolyExpr n) :
    (mul e₁ e₂).polyCoeff = e₁.polyCoeff * e₂.polyCoeff :=
  rfl

@[simp]
theorem polyCoeff_sg {n : ℕ} (e : SgPolyExpr n) :
    (sg e).polyCoeff = 1 :=
  rfl

/-- Polynomial upper bound `e.magnitudeBound M ≤ e.polyCoeff * (M + 1) ^ e.polyDeg`. -/
theorem magnitudeBound_le_poly {n : ℕ} (e : SgPolyExpr n) (M : ℕ) :
    e.magnitudeBound M ≤ e.polyCoeff * (M + 1) ^ e.polyDeg := by
  have hpos : 1 ≤ M + 1 := Nat.succ_pos M
  induction e with
  | const c =>
    unfold magnitudeBound polyCoeff polyDeg
    simp only [pow_zero, mul_one]
    omega
  | var _ =>
    unfold magnitudeBound polyCoeff polyDeg
    simp only [pow_one, one_mul]
    omega
  | recVar =>
    unfold magnitudeBound
    exact Nat.zero_le _
  | sg _ =>
    unfold magnitudeBound polyCoeff polyDeg
    simp only [pow_zero, one_mul, le_refl]
  | add e₁ e₂ ih₁ ih₂ =>
    unfold magnitudeBound polyCoeff polyDeg
    have h₁ : (M + 1) ^ e₁.polyDeg ≤ (M + 1) ^ max e₁.polyDeg e₂.polyDeg :=
      Nat.pow_le_pow_right hpos (le_max_left _ _)
    have h₂ : (M + 1) ^ e₂.polyDeg ≤ (M + 1) ^ max e₁.polyDeg e₂.polyDeg :=
      Nat.pow_le_pow_right hpos (le_max_right _ _)
    calc
      e₁.magnitudeBound M + e₂.magnitudeBound M
        ≤ e₁.polyCoeff * (M + 1) ^ e₁.polyDeg + e₂.polyCoeff * (M + 1) ^ e₂.polyDeg :=
          Nat.add_le_add ih₁ ih₂
      _ ≤ e₁.polyCoeff * (M + 1) ^ max e₁.polyDeg e₂.polyDeg +
            e₂.polyCoeff * (M + 1) ^ max e₁.polyDeg e₂.polyDeg :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
      _ = (e₁.polyCoeff + e₂.polyCoeff) * (M + 1) ^ max e₁.polyDeg e₂.polyDeg := by ring
  | sub e₁ e₂ ih₁ ih₂ =>
    unfold magnitudeBound polyCoeff polyDeg
    have h₁ : (M + 1) ^ e₁.polyDeg ≤ (M + 1) ^ max e₁.polyDeg e₂.polyDeg :=
      Nat.pow_le_pow_right hpos (le_max_left _ _)
    have h₂ : (M + 1) ^ e₂.polyDeg ≤ (M + 1) ^ max e₁.polyDeg e₂.polyDeg :=
      Nat.pow_le_pow_right hpos (le_max_right _ _)
    calc
      e₁.magnitudeBound M + e₂.magnitudeBound M
        ≤ e₁.polyCoeff * (M + 1) ^ e₁.polyDeg + e₂.polyCoeff * (M + 1) ^ e₂.polyDeg :=
          Nat.add_le_add ih₁ ih₂
      _ ≤ e₁.polyCoeff * (M + 1) ^ max e₁.polyDeg e₂.polyDeg +
            e₂.polyCoeff * (M + 1) ^ max e₁.polyDeg e₂.polyDeg :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
      _ = (e₁.polyCoeff + e₂.polyCoeff) * (M + 1) ^ max e₁.polyDeg e₂.polyDeg := by ring
  | mul e₁ e₂ ih₁ ih₂ =>
    unfold magnitudeBound polyCoeff polyDeg
    calc
      e₁.magnitudeBound M * e₂.magnitudeBound M
        ≤ (e₁.polyCoeff * (M + 1) ^ e₁.polyDeg) * (e₂.polyCoeff * (M + 1) ^ e₂.polyDeg) :=
          Nat.mul_le_mul ih₁ ih₂
      _ = (e₁.polyCoeff * e₂.polyCoeff) * (M + 1) ^ (e₁.polyDeg + e₂.polyDeg) := by
          rw [pow_add]; ring

/-- Fundamental uniform growth bound: if `e.RecUnderSign` holds and every non-recursive variable has
magnitude at most `M`, then `(e.eval vars recVal).natAbs ≤ e.magnitudeBound M` for **every**
recursive value `recVal : ℤ`. -/
theorem natAbs_eval_le_of_recUnderSign {n : ℕ} {e : SgPolyExpr n} (he : e.RecUnderSign)
    {vars : Fin n → ℤ} {M : ℕ} (hvars : ∀ i, (vars i).natAbs ≤ M) (recVal : ℤ) :
    (e.eval vars recVal).natAbs ≤ e.magnitudeBound M := by
  induction e with
  | const c =>
    rw [eval_const]
    unfold magnitudeBound
    exact le_rfl
  | var i =>
    rw [eval_var]
    unfold magnitudeBound
    exact hvars i
  | recVar => exact False.elim he
  | add e₁ e₂ ih₁ ih₂ =>
    rw [eval_add]
    unfold magnitudeBound
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih₁ he.1) (ih₂ he.2))
  | sub e₁ e₂ ih₁ ih₂ =>
    rw [eval_sub]
    unfold magnitudeBound
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ih₁ he.1) (ih₂ he.2))
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [eval_mul, Int.natAbs_mul]
    unfold magnitudeBound
    exact Nat.mul_le_mul (ih₁ he.1) (ih₂ he.2)
  | sg e₀ =>
    rw [eval_sg]
    unfold magnitudeBound
    rcases intSign_eq_zero_or_one (e₀.eval vars recVal) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide

end SgPolyExpr

end SgPolynomials

section BasisAndRecursionSchemas

/-- Binary bit-length $\ell(x) = \lceil \log_2(x + 1) \rceil$ (with $\ell(0) = 0$). -/
@[expose]
def natLen (x : ℕ) : ℕ :=
  x.size

@[simp]
theorem natLen_zero : natLen 0 = 0 := by
  unfold natLen
  exact Nat.eq_zero_of_le_zero (Nat.size_le.mpr (by decide))

theorem natLen_eq_size (x : ℕ) : natLen x = x.size := by
  unfold natLen
  rfl

/-- Natural-number sign function $\mathrm{sg}(x) \in \{0, 1\}$. -/
@[expose]
def natSg (x : ℕ) : ℕ :=
  if 0 < x then 1 else 0

/-- Natural-number negated sign function $\mathrm{cosg}(x) = 1 - \mathrm{sg}(x) \in \{0, 1\}$. -/
@[expose]
def natCosg (x : ℕ) : ℕ :=
  1 - natSg x

@[simp]
theorem natSg_zero : natSg 0 = 0 := by
  unfold natSg; rfl

theorem natSg_of_pos {x : ℕ} (hx : 0 < x) : natSg x = 1 := by
  unfold natSg
  simp only [hx, ↓reduceIte]

theorem natSg_eq_zero_of_not_pos {x : ℕ} (hx : ¬ 0 < x) : natSg x = 0 := by
  unfold natSg
  simp only [hx, ↓reduceIte]

theorem natSg_eq_ite (x : ℕ) : natSg x = if 0 < x then 1 else 0 := by
  unfold natSg; rfl

theorem natSg_le_one (x : ℕ) : natSg x ≤ 1 := by
  unfold natSg
  split_ifs <;> omega

@[simp]
theorem natCosg_zero : natCosg 0 = 1 := by
  unfold natCosg; rfl

theorem natCosg_of_pos {x : ℕ} (hx : 0 < x) : natCosg x = 0 := by
  unfold natCosg
  rw [natSg_of_pos hx]

theorem natCosg_eq_sub_natSg (x : ℕ) : natCosg x = 1 - natSg x := by
  unfold natCosg; rfl

theorem natCosg_le_one (x : ℕ) : natCosg x ≤ 1 := by
  unfold natCosg
  omega

/-- Binary zero-successor $\mathsf{s}_0(x) = 2x$. -/
@[expose]
def binSucc0 (x : ℕ) : ℕ :=
  2 * x

theorem binSucc0_eq_two_mul (x : ℕ) : binSucc0 x = 2 * x := by
  unfold binSucc0; rfl

/-- Binary one-successor $\mathsf{s}_1(x) = 2x + 1$. -/
@[expose]
def binSucc1 (x : ℕ) : ℕ :=
  2 * x + 1

theorem binSucc1_eq_two_mul_add_one (x : ℕ) : binSucc1 x = 2 * x + 1 := by
  unfold binSucc1; rfl

/-- Division by two $\lfloor x / 2 \rfloor$. -/
@[expose]
def natDiv2 (x : ℕ) : ℕ :=
  x / 2

theorem natDiv2_eq_div (x : ℕ) : natDiv2 x = x / 2 := by
  unfold natDiv2; rfl

@[simp]
theorem natDiv2_zero : natDiv2 0 = 0 := by
  unfold natDiv2; rfl

/-- Remainder modulo two $x \bmod 2$. -/
@[expose]
def natMod2 (x : ℕ) : ℕ :=
  x % 2

theorem natMod2_eq_mod (x : ℕ) : natMod2 x = x % 2 := by
  unfold natMod2; rfl

@[simp]
theorem natMod2_zero : natMod2 0 = 0 := by
  unfold natMod2; rfl

/-- Most-significant-part shift $\mathsf{msp}(v, w) = \lfloor w / 2^{\ell(v)} \rfloor$. -/
@[expose]
def natMsp (v w : ℕ) : ℕ :=
  w / 2 ^ v.size

theorem natMsp_eq_div_pow (v w : ℕ) : natMsp v w = w / 2 ^ v.size := by
  unfold natMsp; rfl

@[simp]
theorem natMsp_zero_left (w : ℕ) : natMsp 0 w = w := by
  unfold natMsp; simp

/-- Binary bit extraction $\mathsf{BIT}(w, v) = \lfloor w / 2^v \rfloor \bmod 2 \in \{0, 1\}$. -/
@[expose]
def natBit (w v : ℕ) : ℕ :=
  (w / 2 ^ v) % 2

theorem natBit_eq_div_mod (w v : ℕ) : natBit w v = (w / 2 ^ v) % 2 := by
  unfold natBit; rfl

@[simp]
theorem natBit_zero_right (w : ℕ) : natBit w 0 = w % 2 := by
  unfold natBit; simp

@[simp]
theorem natBit_zero_left (v : ℕ) : natBit 0 v = 0 := by
  unfold natBit; simp

theorem natBit_le_one (w v : ℕ) : natBit w v ≤ 1 := by
  unfold natBit
  omega

theorem natBit_eq_testBit (w v : ℕ) : natBit w v = Bool.toNat (w.testBit v) := by
  unfold natBit
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : (w / 2 ^ v) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (w / 2 ^ v) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk
    rfl

/-- Binary smash function $x \# y = 2^{\ell(x) \cdot \ell(y)}$. -/
@[expose]
def natSmash (x y : ℕ) : ℕ :=
  2 ^ (x.size * y.size)

theorem natSmash_eq_pow (x y : ℕ) : natSmash x y = 2 ^ (x.size * y.size) := by
  unfold natSmash; rfl

/-- Projection $\pi^p_i(x_0, \dots, x_{p-1}) = x_i$. -/
@[expose]
def projFun (p : ℕ) (i : Fin p) (x : Fin p → ℕ) : ℕ :=
  x i

theorem projFun_eval (p : ℕ) (i : Fin p) (x : Fin p → ℕ) : projFun p i x = x i := by
  unfold projFun; rfl

/-- Concatenation Recursion on Notation ($\mathrm{CRN}$): $f(0, y) = g(y)$,
$f(2x, y) = 2 f(x, y) + h_0(x, y)$ for $x > 0$, and
$f(2x + 1, y) = 2 f(x, y) + h_1(x, y)$, with $h_0, h_1$ taking values in $\{0, 1\}$. -/
structure IsCRN {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ)
    (f : (Fin (p + 1) → ℕ) → ℕ) : Prop where
  /-- $h_0$ is $\{0, 1\}$-valued. -/
  h₀_le_one : IsZeroOneValued h₀
  /-- $h_1$ is $\{0, 1\}$-valued. -/
  h₁_le_one : IsZeroOneValued h₁
  /-- Base value at $x = 0$. -/
  init : ∀ y, f (Fin.cons 0 y) = g y
  /-- Even binary successor step for $x > 0$. -/
  step_zero : ∀ x y, 0 < x → f (Fin.cons (2 * x) y) = 2 * f (Fin.cons x y) + h₀ (Fin.cons x y)
  /-- Odd binary successor step for all $x \in \mathbb{N}$. -/
  step_one : ∀ x y, f (Fin.cons (2 * x + 1) y) = 2 * f (Fin.cons x y) + h₁ (Fin.cons x y)

/-- Full Concatenation Recursion on Notation ($\mathrm{FCRN}$): $f(0, y) = g(y)$,
$f(2x, y) = 2 f(x, y) + h_0(x, f(x, y), y)$ for $x > 0$, and
$f(2x + 1, y) = 2 f(x, y) + h_1(x, f(x, y), y)$, with $h_0, h_1$ taking values in $\{0, 1\}$. -/
structure IsFCRN {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : (Fin (p + 2) → ℕ) → ℕ)
    (f : (Fin (p + 1) → ℕ) → ℕ) : Prop where
  /-- $h_0$ is $\{0, 1\}$-valued. -/
  h₀_le_one : IsZeroOneValued h₀
  /-- $h_1$ is $\{0, 1\}$-valued. -/
  h₁_le_one : IsZeroOneValued h₁
  /-- Base value at $x = 0$. -/
  init : ∀ y, f (Fin.cons 0 y) = g y
  /-- Even binary successor step for $x > 0$. -/
  step_zero : ∀ x y, 0 < x →
    f (Fin.cons (2 * x) y) = 2 * f (Fin.cons x y) + h₀ (Fin.cons x (Fin.cons (f (Fin.cons x y)) y))
  /-- Odd binary successor step for all $x \in \mathbb{N}$. -/
  step_one : ∀ x y,
    f (Fin.cons (2 * x + 1) y) =
      2 * f (Fin.cons x y) + h₁ (Fin.cons x (Fin.cons (f (Fin.cons x y)) y))

/-- $k$-Bounded Primitive Recursion ($k$-$\mathrm{BR}$): $f(0, y) = g(y)$,
$f(x + 1, y) = h(x, f(x, y), y)$, and $f(x, y) \le k$ for all $x, y$. -/
structure IsBoundedRec (k : ℕ) {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : (Fin (p + 2) → ℕ) → ℕ)
    (f : (Fin (p + 1) → ℕ) → ℕ) : Prop where
  /-- Uniform value bound $f(x, y) \le k$. -/
  bounded : ∀ x y, f (Fin.cons x y) ≤ k
  /-- Base value at $x = 0$. -/
  init : ∀ y, f (Fin.cons 0 y) = g y
  /-- Primitive recursive step $f(x + 1, y) = h(x, f(x, y), y)$. -/
  step : ∀ x y, f (Fin.cons (x + 1) y) = h (Fin.cons x (Fin.cons (f (Fin.cons x y)) y))

end BasisAndRecursionSchemas

end PaperLib.Computability
