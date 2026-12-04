module

public import PaperLib.Logic.Realizability.HeytingRealizability
public import PaperLib.Computability.TypeTheory.SimpleType
public import Mathlib.Computability.RE

import PaperLib.Computability.Realizability.Defs
import PaperLib.Computability.Realizability.Kleene
import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
import Mathlib.Computability.Halting
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Option.Basic
import Mathlib.Data.Part
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic

/-!
# Partial Combinatory Algebras, Combinatory Completeness, and Kleene Realizability Soundness

Unified, universe-polymorphic foundation for PCAs, combinatory completeness, certified combinatory
programming, Kleene realizability, Kreisel modified realizability over finite types, formal
Church's Thesis (`CT₀`), and non-realizability of excluded middle, under standard Lean axioms.

## Main definitions

- `PaperLib.Logic.Realizability.Kleene.PartialCombinatoryAlgebra`, `PCATerm`, `ElementarySubPCA`,
  `PCAHom`: canonical PCA interface, applicative terms, subalgebras, and homomorphisms.
- `PaperLib.Logic.Realizability.Kleene.lambdaStar`, `iElem`, `bElem`, `cElem`, `wElem`,
  `condComb`: bracket abstraction and standard combinatory programming toolkit.
- `PaperLib.Logic.Realizability.Kleene.ModType`, `modType`, `modRealizes`, `ctxModRealizes`:
  finite types and Kreisel modified realizability for `HA`.
- `PaperLib.Logic.Realizability.Kleene.HACTFormula`, `hactRealizes`, `HAPlusCT₀`,
  `lemHaltingFormula`: extended arithmetic language with Kleene's $T$-predicate and `HA + CT₀`.

## Main results

- `PaperLib.Logic.Realizability.Kleene.pca_combinatoryCompleteness_lambdaStar`,
  `pca_pairing_numerals_fixpoint`: combinatory completeness and certified combinatory programming.
- `PaperLib.Logic.Realizability.Kleene.kleeneFirst_secondRecursionTheorem`,
  `kleeneFirst_secondRecursion_papp`: Kleene's Second Recursion Theorem in `ℕ` and `KleeneFirst`.
- `PaperLib.Logic.Realizability.Kleene.kleeneRealizes_heytingArithmetic_sound`,
  `qRealizes_heytingArithmetic_sound`: Nelson's realizability soundness and `HA` metatheorems.
- `PaperLib.Logic.Realizability.Kleene.haProvable_modRealizes_sound`,
  `modRealizes_program_extraction`, `modRealizes_independence_of_premise`: Kreisel modified
  realizability soundness, witness extraction, and Independence of Premise.
- `PaperLib.Logic.Realizability.Kleene.kleeneFirst_realizes_ct0_uniform`,
  `haPlusCT₀_realizes_sound`, `ha_plus_ct0_consistent`,
  `exists_realizesAllLEM_iff_computablePred`, `ha_plus_ct0_not_provable_lem_halting`: uniform
  realizability of `CT₀`, consistency of `HA + CT₀`, and unprovability of halting LEM.

## References

- S. C. Kleene, *On notation for ordinal numbers*, J. Symb. Logic 3 (1938), 150–155,
  DOI `10.2307/2267778`.
- D. Nelson, *Recursive Functions and Intuitionistic Number Theory*, Trans. Amer. Math. Soc. 61
  (1947), 307–368, DOI `10.1090/s0002-9947-1947-0025420-1`.
- G. Kreisel, *Interpretation of analysis by means of constructive functionals of finite types*,
  in *Constructivity in Mathematics*, North-Holland, 1959, pp. 101–128.
- A. S. Troelstra, *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*,
  Lecture Notes in Mathematics 344, Springer, 1973, DOI `10.1007/bfb0066739`.
- S. Feferman, *A language and axioms for explicit mathematics*, in *Algebra and Logic*,
  Lecture Notes in Mathematics 450, Springer, 1975, pp. 87–139, DOI `10.1007/bfb0062852`.
- E. Engeler, *Algebras and combinators*, Algebra Universalis 13 (1981), 389–392,
  DOI `10.1007/bf02483849`.
- J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and
  the Foundations of Mathematics 152, Elsevier, 2008, ISBN `978-0-444-51584-1`.
-/
namespace PaperLib.Logic.Realizability.Kleene
open _root_.Realizability
open _root_.Realizability.PartialCombinatoryAlgebra (papp pappPart papp₂ papp₃ pappTuple kComb sComb
  kApp sApp₁ sApp₂ dom_papp_kComb papp_kComb papp_kComb_papp papp₂_kComb dom_papp_sComb
  papp_sComb papp₂_sComb papp₃_sComb mem_papp_sComb papp_sApp₁ mem_papp_sApp₂ iComb iComb_def
  papp_iComb iComb_mem bComb bCombApp₂ papp₂_bComb mem_papp_bCombApp₂ bComb_mem abst₂_mem
  abst₃_mem abst₂App₁ abst₃App₂ papp_abst₂ papp₂_abst₃ mem_papp_abst₁ mem_papp₂_abst₂
  mem_papp₃_abst₃ mem_papp_abst₃App₂ papp_abst₁_eq_of_dom papp₂_abst₂_eq_of_dom
  papp₃_abst₃_eq_of_dom mem_papp₂_iff mem_pappPart_iff pappPart_some_some pappPart_def papp₂_def
  papp₃_def papp₂_pairComb papp_fstComb_pair papp_sndComb_pair pair_eq_pair_iff
  papp_isZeroComb_zero papp_isZeroComb_succ papp_succComb_numeral papp_predComb_zero
  papp_predComb_succ papp₃_branchZeroComb_zero_of_dom papp₃_branchZeroComb_succ_of_dom
  papp_fixComb mem_papp_fixElem)
open PaperLib.Logic.Realizability.Heyting (envCode ctxRealizes ha_consistent ha_sound_eq
  ha_disjunction_property ha_numerical_existence_property intuitionisticHeyting_realizability_sound
  haProvable_kleeneRealizes_sound intuitionisticHeyting_qRealizability_sound
  kleeneFirst_zero_eq_zero_realizer kleeneFirst_not_realizes_bot recComb recElem papp₂_recComb
  papp_recElem_zero mem_papp_recElem_succ addComb mulComb papp₂_addComb papp₂_mulComb)
private lemma vec_cons_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private lemma pappPart_papp_some {A : Type*} [_root_.Realizability.PartialCombinatoryAlgebra A]
    (f x y : A) : pappPart (papp f x) (Part.some y) = papp₂ f x y := by
  simp [pappPart_def, papp₂_def]
private lemma pappPart_papp₂_some {A : Type*} [_root_.Realizability.PartialCombinatoryAlgebra A]
    (f x y z : A) : pappPart (papp₂ f x y) (Part.some z) = papp₃ f x y z := by
  simp [pappPart_def, papp₃_def]
public section
/-! ### 1. Canonical PCA Interface, Partial Application, Terms, and Homomorphisms -/
/-- Canonical PCA typeclass. -/ abbrev PartialCombinatoryAlgebra :=
  _root_.Realizability.PartialCombinatoryAlgebra
/-- Partial applicative terms. -/ abbrev PCATerm := _root_.Realizability.PCATerm
/-- Elementary sub-PCAs. -/ abbrev ElementarySubPCA := _root_.Realizability.ElementarySubPCA
/-- Scoped infix notation for partial binary application `a • b` in any PCA. -/
scoped infixl:70 " • " => _root_.Realizability.PartialCombinatoryAlgebra.papp
section CoreAPI
variable {A : Type*} [PartialCombinatoryAlgebra A]
/-- Constant combinator $\mathsf{K} \in A$. -/ def kElem : A := kComb
/-- Unfolding of `kElem`. -/ lemma kElem_def : (kElem : A) = kComb := by rw [kElem]
/-- Substitution combinator $\mathsf{S} \in A$. -/ def sElem : A := sComb
/-- Unfolding of `sElem`. -/ lemma sElem_def : (sElem : A) = sComb := by rw [sElem]
/-- Totality of `kElem`: $(\mathsf{K} \cdot x){\downarrow}$. -/
theorem k_total (x : A) : ((kElem : A) • x).Dom := dom_papp_kComb x
/-- One-arg evaluation of `kElem`. -/
@[simp, grind =] theorem papp_kElem (x : A) : (kElem : A) • x = Part.some (kApp x) := papp_kComb x
/-- Two-arg law for `kElem`. -/ theorem k_spec (x y : A) :
    ((kElem : A) • x).bind (fun u ↦ u • y) = Part.some x := papp_kComb_papp x y
/-- Two-arg `papp₂` reduction for `kElem`. -/
@[simp, grind =] theorem papp₂_kElem (x y : A) : papp₂ (kElem : A) x y = Part.some x :=
  papp₂_kComb x y
/-- Intermediate totality of `sElem`. -/
theorem s_total (x y : A) : (((sElem : A) • x).bind fun u ↦ u • y).Dom := dom_papp_sComb x y
/-- One-arg evaluation of `sElem`. -/
@[simp, grind =] theorem papp_sElem (x : A) : (sElem : A) • x = Part.some (sApp₁ x) := papp_sComb x
/-- Two-arg evaluation of `sElem`. -/ @[simp, grind =] theorem papp₂_sElem (x y : A) :
    papp₂ (sElem : A) x y = Part.some (sApp₂ x y) := papp₂_sComb x y
/-- Three-arg evaluation of `sElem`. -/ @[simp, grind =] theorem papp₃_sElem (x y z : A) :
    papp₃ (sElem : A) x y z = sApp₂ x y • z := papp₃_sComb x y z
/-- Kleene directedness law for `sElem`. -/
theorem s_spec {x y z w : A} (h : w ∈ ((x • z).bind fun u ↦ (y • z).bind fun v ↦ u • v)) :
    w ∈ (((sElem : A) • x).bind fun u ↦ (u • y).bind fun v ↦ v • z) := mem_papp_sComb h
/-- Exact 3-arg equality for `sElem` whenever $(x \cdot z) \cdot (y \cdot z)$ is defined. -/
theorem papp₃_sElem_of_dom {x y z : A}
    (h : ((x • z).bind fun u ↦ (y • z).bind fun v ↦ u • v).Dom) :
    papp₃ (sElem : A) x y z = (x • z).bind fun u ↦ (y • z).bind fun v ↦ u • v := by
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp h; have hs := s_spec hw
  rw [papp_sElem, Part.bind_some, papp_sApp₁, Part.bind_some] at hs
  rw [papp₃_sElem, Part.eq_some_iff.mpr hw, Part.eq_some_iff.mpr hs]
/-- Sub-PCA closure under `kElem`. -/
@[simp] theorem kElem_mem (A' : ElementarySubPCA A) : (kElem : A) ∈ A' := A'.kComb_mem
/-- Sub-PCA closure under `sElem`. -/
@[simp] theorem sElem_mem (A' : ElementarySubPCA A) : (sElem : A) ∈ A' := A'.sComb_mem
/-- Variable evaluation of `PCATerm`. -/ lemma pcaTerm_eval_var {n : ℕ} (i : Fin n)
    (env : Fin n → A) : (PCATerm.var i).eval env = Part.some (env i) := rfl
/-- Constant evaluation of `PCATerm`. -/ lemma pcaTerm_eval_const {n : ℕ} (a : A)
    (env : Fin n → A) : (PCATerm.const a : PCATerm A n).eval env = Part.some a := rfl
/-- Application evaluation of `PCATerm`. -/ lemma pcaTerm_eval_app {n : ℕ} (t₁ t₂ : PCATerm A n)
    (env : Fin n → A) : (PCATerm.app t₁ t₂).eval env = pappPart (t₁.eval env) (t₂.eval env) := rfl
end CoreAPI
/-- A morphism of PCAs preserving defined partial applications and `kElem`, `sElem`. -/
@[ext] structure PCAHom (A : Type*) (B : Type*) [PartialCombinatoryAlgebra A]
    [PartialCombinatoryAlgebra B] where
  /-- Underlying function. -/ toFun : A → B
  /-- Preservation of partial application. -/
  map_papp' : ∀ {x y w : A}, w ∈ x • y → toFun w ∈ toFun x • toFun y
  /-- Preservation of `kElem`. -/ map_kElem' : toFun kElem = kElem
  /-- Preservation of `sElem`. -/ map_sElem' : toFun sElem = sElem
namespace PCAHom
/-- Identity PCA morphism. -/
def id (A : Type*) [PartialCombinatoryAlgebra A] : PCAHom A A := ⟨fun x ↦ x, fun h ↦ h, rfl, rfl⟩
section HomAPI
variable {A B C : Type*} [PartialCombinatoryAlgebra A] [PartialCombinatoryAlgebra B]
  [PartialCombinatoryAlgebra C]
instance instFunLike : FunLike (PCAHom A B) A B where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr
/-- Application simp lemma for `PCAHom`. -/ @[simp, grind =] lemma coe_mk (f : A → B)
    (hp : ∀ {x y w : A}, w ∈ x • y → f w ∈ f x • f y) (hk : f kElem = kElem)
    (hs : f sElem = sElem) (x : A) : (PCAHom.mk f hp hk hs : A → B) x = f x := rfl
/-- Preservation of partial application. -/ theorem map_papp (f : PCAHom A B) {x y w : A}
    (hw : w ∈ x • y) : f w ∈ f x • f y := f.map_papp' hw
/-- Preservation of `kElem`. -/ @[simp, grind =] theorem map_kElem (f : PCAHom A B) :
    f kElem = kElem := f.map_kElem'
/-- Preservation of `sElem`. -/ @[simp, grind =] theorem map_sElem (f : PCAHom A B) :
    f sElem = sElem := f.map_sElem'
/-- Preservation of `sApp₁`. -/ @[simp, grind =] theorem map_sApp₁ (f : PCAHom A B) (x : A) :
    f (sApp₁ x) = sApp₁ (f x) := by
  have h : f (sApp₁ x) ∈ f sElem • f x := f.map_papp (by simp [papp_sElem])
  rw [map_sElem, papp_sElem, Part.mem_some_iff] at h; exact h
/-- Preservation of `sApp₂`. -/ @[simp, grind =] theorem map_sApp₂ (f : PCAHom A B) (x y : A) :
    f (sApp₂ x y) = sApp₂ (f x) (f y) := by
  have h : f (sApp₂ x y) ∈ f (sApp₁ x) • f y := f.map_papp (by simp [papp_sApp₁])
  rw [map_sApp₁, papp_sApp₁, Part.mem_some_iff] at h; exact h
/-- Evaluation of `PCAHom.id`. -/ @[simp, grind =] lemma id_apply (x : A) :
    PCAHom.id A x = x := by rw [PCAHom.id]; rfl
/-- Composition of PCA morphisms. -/ def comp (g : PCAHom B C) (f : PCAHom A B) : PCAHom A C :=
  ⟨fun x ↦ g (f x), fun h ↦ g.map_papp (f.map_papp h), by simp, by simp⟩
/-- Evaluation of `PCAHom.comp`. -/ @[simp, grind =] lemma comp_apply (g : PCAHom B C)
    (f : PCAHom A B) (x : A) : (g.comp f) x = g (f x) := by rw [PCAHom.comp]; rfl
end HomAPI
end PCAHom

/-! ### 2. Combinatory Completeness and `I, K, S, B, C, W` Beta Laws -/
section CombinatoryCompleteness
variable {A : Type*} [PartialCombinatoryAlgebra A]
/-- Iterated bracket abstraction $\lambda^* x_0 \dots x_n.\, t$. -/
def lambdaStar {n : ℕ} (t : PCATerm A (n + 1)) : A := t.compile
/-- Unfolding of `lambdaStar`. -/ lemma lambdaStar_def {n : ℕ} (t : PCATerm A (n + 1)) :
    lambdaStar t = t.compile := by rw [lambdaStar]
/-- Sub-PCA closure under `lambdaStar`. -/ theorem lambdaStar_mem {n : ℕ}
    {A' : ElementarySubPCA A} {t : PCATerm A (n + 1)} (ht : t.ConstsIn A') :
    lambdaStar t ∈ A' := t.compile_mem ht
/-- Unary abstraction. -/ abbrev abst₁ := @_root_.Realizability.PartialCombinatoryAlgebra.abst₁
/-- Binary abstraction. -/ abbrev abst₂ := @_root_.Realizability.PartialCombinatoryAlgebra.abst₂
/-- Ternary abstraction. -/ abbrev abst₃ := @_root_.Realizability.PartialCombinatoryAlgebra.abst₃
/-- Combinatory completeness (`λ*`): for every `t : PCATerm A (n + 1)`, bracket abstraction
`lambdaStar t` is defined on all proper prefixes and reduces beta-equivalently. -/
theorem pca_combinatoryCompleteness_lambdaStar {n : ℕ} (t : PCATerm A (n + 1)) :
    (∀ init : Fin n → A, (pappTuple (lambdaStar t) init).Dom) ∧
      (∀ (env : Fin (n + 1) → A) (w : A), w ∈ t.eval env → w ∈ pappTuple (lambdaStar t) env) ∧
      (∀ env : Fin (n + 1) → A, (t.eval env).Dom → pappTuple (lambdaStar t) env = t.eval env) :=
  ⟨t.dom_pappTuple_compile, fun _ _ hw ↦ t.mem_pappTuple_compile hw,
    fun _ h ↦ t.pappTuple_compile_eq_of_dom h⟩
/-- Unary beta-equality. -/ theorem papp_abst₁_of_dom (t : PCATerm A 1) {x : A}
    (h : (t.eval ![x]).Dom) : abst₁ t • x = t.eval ![x] := papp_abst₁_eq_of_dom h
/-- Binary beta-equality. -/ theorem papp₂_abst₂_of_dom (t : PCATerm A 2) {x y : A}
    (h : (t.eval ![x, y]).Dom) : papp₂ (abst₂ t) x y = t.eval ![x, y] := papp₂_abst₂_eq_of_dom h
/-- Ternary beta-equality. -/ theorem papp₃_abst₃_of_dom (t : PCATerm A 3) {x y z : A}
    (h : (t.eval ![x, y, z]).Dom) : papp₃ (abst₃ t) x y z = t.eval ![x, y, z] :=
  papp₃_abst₃_eq_of_dom h
/-- Identity combinator $\mathsf{I} = \mathsf{S}\mathsf{K}\mathsf{K}$. -/ def iElem : A := iComb
/-- Unfolding of `iElem`. -/ lemma iElem_def : (iElem : A) = iComb := by rw [iElem]
/-- Beta reduction of `iElem`. -/
@[simp, grind =] theorem papp_iElem (x : A) : (iElem : A) • x = Part.some x := papp_iComb x
/-- Sub-PCA closure under `iElem`. -/
@[simp] theorem iElem_mem (A' : ElementarySubPCA A) : (iElem : A) ∈ A' := iComb_mem A'
/-- Preservation of `iElem` under `PCAHom`. -/ @[simp, grind =] theorem PCAHom.map_iElem
    {B : Type*} [PartialCombinatoryAlgebra B] (f : PCAHom A B) : f iElem = iElem := by
  rw [iElem_def, iComb_def, ← kElem_def, map_sApp₂, map_kElem, iElem_def, iComb_def, ← kElem_def]
/-- Composition combinator $\mathsf{B} = \lambda^* f\, g\, x.\, f(gx)$. -/ def bElem : A := bComb
/-- Unfolding of `bElem`. -/ lemma bElem_def : (bElem : A) = bComb := by rw [bElem]
/-- Curried $\mathsf{B} \cdot f \cdot g$. -/ def bElemApp₂ (f g : A) : A := bCombApp₂ f g
/-- Two-arg reduction of `bElem`. -/ @[simp, grind =] theorem papp₂_bElem (f g : A) :
    papp₂ (bElem : A) f g = Part.some (bElemApp₂ f g) := papp₂_bComb f g
/-- Directed beta law of `bElem`. -/ theorem mem_papp₃_bElem {f g x u w : A} (hu : u ∈ g • x)
    (hw : w ∈ f • u) : w ∈ papp₃ (bElem : A) f g x := by
  rw [papp₃_def, papp₂_bElem, Part.bind_some]; exact mem_papp_bCombApp₂ hu hw
/-- Exact beta reduction of `bElem`. -/ @[grind =] theorem papp₃_bElem_of_dom {f g x : A}
    (h : ((g • x).bind fun u ↦ f • u).Dom) : papp₃ (bElem : A) f g x = (g • x).bind (f • ·) := by
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp h; rcases Part.mem_bind_iff.mp hw with ⟨u, hu, hwu⟩
  rw [Part.eq_some_iff.mpr hw, Part.eq_some_iff.mpr (mem_papp₃_bElem hu hwu)]
/-- Sub-PCA closure under `bElem`. -/
@[simp] theorem bElem_mem (A' : ElementarySubPCA A) : (bElem : A) ∈ A' := bComb_mem A'
/-- Flip combinator $\mathsf{C} = \lambda^* f\, x\, y.\, f y x$. -/
def cElem : A := abst₃ (.app (.app (.var 0) (.var 2)) (.var 1))
/-- Unfolding of `cElem`. -/ lemma cElem_def :
    (cElem : A) = abst₃ (.app (.app (.var 0) (.var 2)) (.var 1)) := by rw [cElem]
/-- Curried $\mathsf{C} \cdot f \cdot x$. -/
def cElemApp₂ (f x : A) : A := abst₃App₂ (.app (.app (.var 0) (.var 2)) (.var 1)) f x
/-- Two-arg reduction of `cElem`. -/ @[simp, grind =] theorem papp₂_cElem (f x : A) :
    papp₂ (cElem : A) f x = Part.some (cElemApp₂ f x) := papp₂_abst₃ _ f x
/-- Directed beta law of `cElem`. -/ theorem mem_papp₃_cElem {f x y w : A}
    (hw : w ∈ papp₂ f y x) : w ∈ papp₃ (cElem : A) f x y := by
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hw'⟩; apply mem_papp₃_abst₃
  simpa [vec_cons_two] using mem_pappPart_iff.mpr ⟨u, hu, x, Part.mem_some x, hw'⟩
/-- Exact beta reduction of `cElem`. -/ @[simp, grind =] theorem papp₃_cElem_of_dom {f x y : A}
    (h : (papp₂ f y x).Dom) : papp₃ (cElem : A) f x y = papp₂ f y x := by
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp h
  rw [Part.eq_some_iff.mpr hw, Part.eq_some_iff.mpr (mem_papp₃_cElem hw)]
/-- Sub-PCA closure under `cElem`. -/
@[simp] theorem cElem_mem (A' : ElementarySubPCA A) : (cElem : A) ∈ A' := abst₃_mem (by simp)
/-- Duplication combinator $\mathsf{W} = \lambda^* f\, x.\, f x x$. -/
def wElem : A := abst₂ (.app (.app (.var 0) (.var 1)) (.var 1))
/-- Unfolding of `wElem`. -/ lemma wElem_def :
    (wElem : A) = abst₂ (.app (.app (.var 0) (.var 1)) (.var 1)) := by rw [wElem]
/-- Curried $\mathsf{W} \cdot f$. -/
def wElemApp₁ (f : A) : A := abst₂App₁ (.app (.app (.var 0) (.var 1)) (.var 1)) f
/-- One-arg reduction of `wElem`. -/ @[simp, grind =] theorem papp_wElem (f : A) :
    (wElem : A) • f = Part.some (wElemApp₁ f) := papp_abst₂ _ f
/-- Directed beta law of `wElem`. -/ theorem mem_papp₂_wElem {f x w : A}
    (hw : w ∈ papp₂ f x x) : w ∈ papp₂ (wElem : A) f x := by
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hw'⟩; apply mem_papp₂_abst₂
  simpa using mem_pappPart_iff.mpr ⟨u, hu, x, Part.mem_some x, hw'⟩
/-- Exact beta reduction of `wElem`. -/ @[simp, grind =] theorem papp₂_wElem_of_dom {f x : A}
    (h : (papp₂ f x x).Dom) : papp₂ (wElem : A) f x = papp₂ f x x := by
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp h
  rw [Part.eq_some_iff.mpr hw, Part.eq_some_iff.mpr (mem_papp₂_wElem hw)]
/-- Sub-PCA closure under `wElem`. -/
@[simp] theorem wElem_mem (A' : ElementarySubPCA A) : (wElem : A) ∈ A' := abst₂_mem (by simp)
end CombinatoryCompleteness

/-! ### 3. Certified Combinatory Programming Toolkit & Kleene's Second Recursion Theorem -/
section ProgrammingToolkit
variable {A : Type*} [PartialCombinatoryAlgebra A]
/-- Boolean true. -/ abbrev trueComb := @_root_.Realizability.PartialCombinatoryAlgebra.trueComb
/-- Boolean false. -/ abbrev falseComb := @_root_.Realizability.PartialCombinatoryAlgebra.falseComb
/-- Pairing combinator. -/
abbrev pairComb := @_root_.Realizability.PartialCombinatoryAlgebra.pairComb
/-- Binary pairing. -/ abbrev pair := @_root_.Realizability.PartialCombinatoryAlgebra.pair
/-- First projection. -/ abbrev fstComb := @_root_.Realizability.PartialCombinatoryAlgebra.fstComb
/-- Second projection. -/ abbrev sndComb := @_root_.Realizability.PartialCombinatoryAlgebra.sndComb
/-- Curry numerals. -/ abbrev numeral := @_root_.Realizability.PartialCombinatoryAlgebra.numeral
/-- Zero test. -/ abbrev isZeroComb := @_root_.Realizability.PartialCombinatoryAlgebra.isZeroComb
/-- Successor. -/ abbrev succComb := @_root_.Realizability.PartialCombinatoryAlgebra.succComb
/-- Predecessor. -/ abbrev predComb := @_root_.Realizability.PartialCombinatoryAlgebra.predComb
/-- Zero-branching. -/ abbrev branchZeroComb :=
  @_root_.Realizability.PartialCombinatoryAlgebra.branchZeroComb
/-- Fixpoint combinator. -/
abbrev fixComb := @_root_.Realizability.PartialCombinatoryAlgebra.fixComb
/-- Fixpoint element. -/
abbrev fixElem := @_root_.Realizability.PartialCombinatoryAlgebra.fixElem
/-- Boolean conditional $\mathsf{cond} = \lambda^* b\, x\, y.\, b x y$. -/
def condComb : A := abst₃ (.app (.app (.var 0) (.var 1)) (.var 2))
/-- Unfolding of `condComb`. -/ lemma condComb_def :
    (condComb : A) = abst₃ (.app (.app (.var 0) (.var 1)) (.var 2)) := by rw [condComb]
/-- Sub-PCA closure under `condComb`. -/
@[simp] theorem condComb_mem (A' : ElementarySubPCA A) : (condComb : A) ∈ A' := abst₃_mem (by simp)
/-- Reduction of `condComb` on `trueComb`. -/ @[simp, grind =] theorem papp₃_condComb_true
    (x y : A) : papp₃ (condComb : A) trueComb x y = Part.some x :=
  Part.eq_some_iff.mpr (mem_papp₃_abst₃ (by simp [vec_cons_two]))
/-- Reduction of `condComb` on `falseComb`. -/ @[simp, grind =] theorem papp₃_condComb_false
    (x y : A) : papp₃ (condComb : A) falseComb x y = Part.some y :=
  Part.eq_some_iff.mpr (mem_papp₃_abst₃ (by simp [vec_cons_two]))
/-- Exact partial recursive fixpoint equation. -/ @[simp, grind =] theorem papp_fixElem_of_dom
    {f x : A} (h : (papp₂ f (fixElem f) x).Dom) : fixElem f • x = papp₂ f (fixElem f) x := by
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp h
  rw [Part.eq_some_iff.mpr hw, Part.eq_some_iff.mpr (mem_papp_fixElem hw)]
/-- Certified combinatory programming toolkit in any `PartialCombinatoryAlgebra A`:
Booleans, pairing and projections, Curry numerals, and partial recursive fixed points. -/
theorem pca_pairing_numerals_fixpoint :
    (∀ x y : A, papp₃ (condComb : A) trueComb x y = Part.some x ∧
      papp₃ (condComb : A) falseComb x y = Part.some y) ∧
    (∀ x y : A, papp₂ (pairComb : A) x y = Part.some (pair x y) ∧
      (fstComb : A) • pair x y = Part.some x ∧ (sndComb : A) • pair x y = Part.some y) ∧
    ((isZeroComb : A) • numeral 0 = Part.some trueComb ∧
      (∀ n : ℕ, (isZeroComb : A) • numeral (n + 1) = Part.some falseComb) ∧
      (∀ n : ℕ, (succComb : A) • numeral n = Part.some (numeral (n + 1))) ∧
      (predComb : A) • numeral 0 = Part.some (numeral 0) ∧
      (∀ n : ℕ, (predComb : A) • numeral (n + 1) = Part.some (numeral n)) ∧
      (∀ f g : A, (f • iElem).Dom → papp₃ branchZeroComb (numeral 0) f g = f • iElem) ∧
      (∀ (n : ℕ) (f g : A), (g • iElem).Dom →
        papp₃ branchZeroComb (numeral (n + 1)) f g = g • iElem)) ∧
    (∀ f : A, (fixComb : A) • f = Part.some (fixElem f) ∧
      ∀ x : A, (papp₂ f (fixElem f) x).Dom → fixElem f • x = papp₂ f (fixElem f) x) :=
  ⟨fun x y ↦ ⟨papp₃_condComb_true x y, papp₃_condComb_false x y⟩,
   fun x y ↦ ⟨papp₂_pairComb x y, papp_fstComb_pair x y, papp_sndComb_pair x y⟩,
   ⟨papp_isZeroComb_zero, papp_isZeroComb_succ, papp_succComb_numeral, papp_predComb_zero,
    papp_predComb_succ, fun _ g hf ↦ papp₃_branchZeroComb_zero_of_dom g hf,
    fun n f _ hg ↦ papp₃_branchZeroComb_succ_of_dom n f hg⟩,
   fun f ↦ ⟨papp_fixComb f, fun _ h ↦ papp_fixElem_of_dom h⟩⟩
end ProgrammingToolkit
end
private lemma ofNatCode_encodeCode (c : Nat.Partrec.Code) :
    Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode c) = c := by
  rw [← Nat.Partrec.Code.ofNatCode_eq, ← Nat.Partrec.Code.encodeCode_eq]
  exact Denumerable.ofNat_encode c
private lemma computable_ofNatCode : Computable Nat.Partrec.Code.ofNatCode := by
  rw [← Nat.Partrec.Code.ofNatCode_eq]; exact Computable.ofNat Nat.Partrec.Code
private lemma computable_diagCurry :
    Computable fun u : ℕ ↦
      Nat.Partrec.Code.encodeCode ((Nat.Partrec.Code.ofNatCode u).curry u) := by
  rw [← Nat.Partrec.Code.encodeCode_eq]; exact Primrec.encode.to_comp.comp
    (Nat.Partrec.Code.primrec₂_curry.to_comp.comp computable_ofNatCode Computable.id)
public section
/-- Kleene's Second Recursion Theorem for Gödel-numbered partial recursive functions: for every
total computable `f : ℕ → ℕ`, there is a code index `e : ℕ` agreeing identically with `f e`. -/
theorem kleeneFirst_secondRecursionTheorem {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e : ℕ, ∀ x : ℕ,
      (Nat.Partrec.Code.ofNatCode e).eval x = (Nat.Partrec.Code.ofNatCode (f e)).eval x := by
  let d : ℕ → ℕ := fun u ↦ Nat.Partrec.Code.encodeCode ((Nat.Partrec.Code.ofNatCode u).curry u)
  have hstep : Nat.Partrec (Nat.unpaired fun u x : ℕ ↦
      (Nat.Partrec.Code.ofNatCode (f (d u))).eval x) := Partrec₂.unpaired'.mpr
    (Nat.Partrec.Code.eval_part.comp (computable_ofNatCode.comp
      (hf.comp (computable_diagCurry.comp Computable.fst))) Computable.snd)
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.Code.exists_code.mp hstep
  let v := Nat.Partrec.Code.encodeCode c₀; refine ⟨d v, fun x ↦ ?_⟩
  have h1 : Nat.Partrec.Code.ofNatCode (d v) = c₀.curry v := by
    simp only [d, v, ofNatCode_encodeCode]
  rw [h1, Nat.Partrec.Code.eval_curry]
  simpa only [Nat.unpaired, Nat.unpair_pair] using congrFun hc₀ (Nat.pair v x)
/-- Kleene's Second Recursion Theorem stated directly in `KleeneFirst`. -/
theorem kleeneFirst_secondRecursion_papp {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e : KleeneFirst, ∀ x : KleeneFirst, e • x = KleeneFirst.ofNat (f e.toNat) • x := by
  obtain ⟨e, he⟩ := kleeneFirst_secondRecursionTheorem hf; refine ⟨KleeneFirst.ofNat e, fun x ↦ ?_⟩
  rw [KleeneFirst.papp_eq, KleeneFirst.papp_eq, KleeneFirst.papp_def, KleeneFirst.papp_def]
  exact congrArg (fun p ↦ p.map KleeneFirst.ofNat) (he x.toNat)

/-! ### 4. Nelson's Kleene Realizability Soundness for Heyting Arithmetic (`HA`) -/
/-- Terms of `HA`. -/ abbrev HATerm := PaperLib.Logic.Realizability.Heyting.HATerm
/-- Formulas of `HA`. -/ abbrev HAFormula := PaperLib.Logic.Realizability.Heyting.HAFormula
/-- `HA` provability. -/ abbrev HAProvable := PaperLib.Logic.Realizability.Heyting.HAProvable
/-- Realizability. -/
abbrev kleeneRealizes := @PaperLib.Logic.Realizability.Heyting.kleeneRealizes
/-- Kleene $q$-realizability. -/
abbrev qRealizes := @PaperLib.Logic.Realizability.Heyting.qRealizes
/-- Nelson's Realizability Soundness Theorem for intuitionistic Heyting arithmetic (`HA`). -/
theorem kleeneRealizes_heytingArithmetic_sound {A : Type*} [PartialCombinatoryAlgebra A]
    {φ : HAFormula} (h : HAProvable [] φ) (hcl : φ.IsClosed) :
    ∃ e : A, ∀ ρ : ℕ → ℕ, kleeneRealizes e ρ φ := intuitionisticHeyting_realizability_sound h hcl
/-- Context-level Kleene realizability soundness for Heyting arithmetic over any PCA `A`. -/
theorem kleeneRealizes_heytingArithmetic_ctx_sound {A : Type*} [PartialCombinatoryAlgebra A]
    {Γ : List HAFormula} {φ : HAFormula} (h : HAProvable Γ φ) (vs : List ℕ)
    (hΓ : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → x ∈ vs) (hφ : ∀ x, φ.HasFreeVar x → x ∈ vs) :
    ∃ e : A, ∀ (ρ : ℕ → ℕ) (g : A), ctxRealizes ρ Γ g →
      ∃ w ∈ papp₂ e (envCode A vs ρ) g, kleeneRealizes w ρ φ :=
  haProvable_kleeneRealizes_sound h vs hΓ hφ
/-- Soundness of Kleene $q$-realizability for closed provable sentences of `HA`. -/
theorem qRealizes_heytingArithmetic_sound {A : Type*} [PartialCombinatoryAlgebra A]
    {φ : HAFormula} (h : HAProvable [] φ) (hcl : φ.IsClosed) :
    ∃ e : A, ∀ ρ : ℕ → ℕ, qRealizes e ρ φ := intuitionisticHeyting_qRealizability_sound h hcl
/-- Consistency of `HA`. -/ theorem heytingArithmetic_consistent : ¬ HAProvable [] .bot :=
  ha_consistent
/-- Equational soundness of `HA`. -/ theorem heytingArithmetic_sound_eq {t₁ t₂ : HATerm}
    (h : HAProvable [] (.eq t₁ t₂)) (ρ : ℕ → ℕ) : t₁.eval ρ = t₂.eval ρ := ha_sound_eq h ρ
/-- Disjunction property of `HA`. -/ theorem heytingArithmetic_disjunction_property
    {φ ψ : HAFormula} (hφ : φ.IsClosed) (hψ : ψ.IsClosed) (h : HAProvable [] (.or φ ψ)) :
    HAProvable [] φ ∨ HAProvable [] ψ := ha_disjunction_property hφ hψ h
/-- Numerical existence property of `HA`. -/ theorem heytingArithmetic_numerical_existence_property
    {x : ℕ} {φ : HAFormula} (hx : ∀ y, φ.HasFreeVar y → y = x) (h : HAProvable [] (.ex x φ)) :
    ∃ n : ℕ, HAProvable [] (φ.subst x (.numeral n)) := ha_numerical_existence_property hx h

/-! ### 5. Gödel's System T and Kreisel Modified Realizability over `SimpleType` -/
/-- System T combinator $K_{\sigma,\tau}$. -/ def sysTK {B : Type*} (σ τ : SimpleType) :
    (SimpleType.arrow σ (.arrow τ σ)).interp B := fun x _ ↦ x
/-- Beta reduction for `sysTK`. -/ @[simp, grind =] lemma sysTK_apply {B : Type*}
    (σ τ : SimpleType) (x : σ.interp B) (y : τ.interp B) : sysTK σ τ x y = x := by rw [sysTK]
/-- System T combinator $S_{\sigma,\tau,\rho}$. -/ def sysTS {B : Type*} (σ τ ρ : SimpleType) :
    (SimpleType.arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ))).interp B :=
  fun f g x ↦ f x (g x)
/-- Beta reduction for `sysTS`. -/ @[simp, grind =] lemma sysTS_apply {B : Type*}
    (σ τ ρ : SimpleType) (f : (SimpleType.arrow σ (.arrow τ ρ)).interp B)
    (g : (SimpleType.arrow σ τ).interp B) (x : σ.interp B) :
    sysTS σ τ ρ f g x = f x (g x) := by rw [sysTS]
/-- System T primitive recursion functional $R_\sigma$. -/ def sysTRec (σ : SimpleType) :
    σ.carrier → (ℕ → σ.carrier → σ.carrier) → ℕ → σ.carrier := fun z s n ↦ Nat.rec z s n
/-- Base-case reduction for `sysTRec`. -/ @[simp, grind =] lemma sysTRec_zero (σ : SimpleType)
    (z : σ.carrier) (s : ℕ → σ.carrier → σ.carrier) : sysTRec σ z s 0 = z := by rw [sysTRec]; rfl
/-- Successor-case reduction for `sysTRec`. -/ @[simp, grind =] lemma sysTRec_succ
    (σ : SimpleType) (z : σ.carrier) (s : ℕ → σ.carrier → σ.carrier) (n : ℕ) :
    sysTRec σ z s (n + 1) = s n (sysTRec σ z s n) := by rw [sysTRec]; rfl
/-- Finite types extending `SimpleType` with unit, ground, and product types for Kreisel modified
realizability. -/
inductive ModType : Type
  | unit | base | simple (σ : SimpleType) | prod (α β : ModType) | arrow (α β : ModType)
  deriving DecidableEq, Repr
namespace ModType
/-- Full set-theoretic functional interpretation of `ModType` over `B : Type u`. -/
@[reducible, expose] def interp.{u} (B : Type u) : ModType → Type u
  | .unit => PUnit | .base => B | .simple σ => σ.interp B
  | .prod α β => α.interp B × β.interp B | .arrow α β => α.interp B → β.interp B
/-- Arithmetic finite-type carrier `ModType.interp ℕ`. -/
@[reducible, expose] def carrier (α : ModType) : Type := α.interp ℕ
/-- Canonical constant functional in `α.interp B`. -/
def defaultVal {B : Type*} (b : B) : (α : ModType) → α.interp B
  | .unit => PUnit.unit | .base => b | .simple σ => SimpleType.constFunctional b σ
  | .prod α β => (defaultVal b α, defaultVal b β) | .arrow _ β => fun _ ↦ defaultVal b β
/-- Canonical zero functional in `α.carrier`. -/
def zeroVal (α : ModType) : α.carrier := defaultVal (0 : ℕ) α
/-- Inhabitation of `ModType.interp B`. -/ theorem nonempty_interp {B : Type*} [Nonempty B]
    (α : ModType) : Nonempty (α.interp B) := let ⟨b⟩ := ‹Nonempty B›; ⟨defaultVal b α⟩
end ModType
/-- Kreisel modified realizability type assignment `τ(φ) : ModType` for `HAFormula`. -/
@[expose] def modType : HAFormula → ModType
  | .eq _ _ | .bot => .unit | .and φ ψ => .prod (modType φ) (modType ψ)
  | .or φ ψ => .prod .base (.prod (modType φ) (modType ψ))
  | .imp φ ψ => .arrow (modType φ) (modType ψ)
  | .all _ φ => .arrow .base (modType φ) | .ex _ φ => .prod .base (modType φ)
end
private lemma haSubst_eq (t₁ t₂ : HATerm) (x : ℕ) (s : HATerm) :
    PaperLib.Logic.Realizability.Heyting.HAFormula.subst (.eq t₁ t₂) x s =
      .eq (t₁.subst x s) (t₂.subst x s) := rfl
private lemma haSubst_all (y : ℕ) (φ : HAFormula) (x : ℕ) (s : HATerm) :
    PaperLib.Logic.Realizability.Heyting.HAFormula.subst (.all y φ) x s =
      if y = x then .all y φ else .all y (φ.subst x s) := rfl
private lemma haSubst_ex (y : ℕ) (φ : HAFormula) (x : ℕ) (s : HATerm) :
    PaperLib.Logic.Realizability.Heyting.HAFormula.subst (.ex y φ) x s =
      if y = x then .ex y φ else .ex y (φ.subst x s) := rfl
private lemma hatEval_succ_var (ρ : ℕ → ℕ) (x : ℕ) :
    PaperLib.Logic.Realizability.Heyting.HATerm.eval ρ (.succ (.var x)) = ρ x + 1 := rfl
private lemma hatEval_congr {ρ₁ ρ₂ : ℕ → ℕ} {t : HATerm}
    (h : ∀ x, t.HasFreeVar x → ρ₁ x = ρ₂ x) : t.eval ρ₁ = t.eval ρ₂ :=
  PaperLib.Logic.Realizability.Heyting.HATerm.eval_congr h
private lemma hatEval_subst (ρ : ℕ → ℕ) (x : ℕ) (s t : HATerm) :
    (t.subst x s).eval ρ = t.eval (Function.update ρ x (s.eval ρ)) :=
  PaperLib.Logic.Realizability.Heyting.HATerm.eval_subst ρ x s t
private lemma hatSubst_unused {x : ℕ} {s t : HATerm} (h : ¬ t.HasFreeVar x) : t.subst x s = t :=
  PaperLib.Logic.Realizability.Heyting.HATerm.subst_of_not_hasFreeVar h
private lemma haSubst_unused {x : ℕ} {s : HATerm} {φ : HAFormula} (h : ¬ φ.HasFreeVar x) :
    φ.subst x s = φ := PaperLib.Logic.Realizability.Heyting.HAFormula.subst_of_not_hasFreeVar h
private lemma upd_congr {ρ₁ ρ₂ : ℕ → ℕ} {y n z : ℕ} (h : z ≠ y → ρ₁ z = ρ₂ z) :
    Function.update ρ₁ y n z = Function.update ρ₂ y n z := by by_cases hzy : z = y <;> simp [hzy, h]
public section
/-- Substitution invariance of the modified realizability type assignment. -/
@[simp, grind =] theorem modType_subst (φ : HAFormula) (x : ℕ) (t : HATerm) :
    modType (φ.subst x t) = modType φ := by
  induction φ with
  | eq _ _ | bot => rfl
  | and _ _ i₁ i₂ => exact congrArg₂ ModType.prod i₁ i₂
  | or _ _ i₁ i₂ => exact congrArg (ModType.prod .base) (congrArg₂ ModType.prod i₁ i₂)
  | imp _ _ i₁ i₂ => exact congrArg₂ ModType.arrow i₁ i₂
  | all _ _ ih => rw [haSubst_all]; split_ifs <;> simp [modType, ih]
  | ex _ _ ih => rw [haSubst_ex]; split_ifs <;> simp [modType, ih]
/-- Kreisel's modified realizability relation `a mr_ρ φ` for finite-type functionals. -/
@[expose] def modRealizes (ρ : ℕ → ℕ) : (φ : HAFormula) → (modType φ).carrier → Prop
  | .eq t₁ t₂ => fun _ ↦ t₁.eval ρ = t₂.eval ρ | .bot => fun _ ↦ False
  | .and φ ψ => fun p ↦ modRealizes ρ φ p.1 ∧ modRealizes ρ ψ p.2
  | .or φ ψ => fun p ↦ (p.1 = 0 → modRealizes ρ φ p.2.1) ∧ (p.1 ≠ 0 → modRealizes ρ ψ p.2.2)
  | .imp φ ψ => fun f ↦ ∀ a, modRealizes ρ φ a → modRealizes ρ ψ (f a)
  | .all x φ => fun f ↦ ∀ n : ℕ, modRealizes (Function.update ρ x n) φ (f n)
  | .ex x φ => fun p ↦ modRealizes (Function.update ρ x p.1) φ p.2
/-- Environment-congruence invariance of `modRealizes`. -/
theorem modRealizes_congr {ρ₁ ρ₂ : ℕ → ℕ} {φ : HAFormula} {a : (modType φ).carrier}
    (h : ∀ x, φ.HasFreeVar x → ρ₁ x = ρ₂ x) : modRealizes ρ₁ φ a ↔ modRealizes ρ₂ φ a := by
  induction φ generalizing ρ₁ ρ₂ with
  | eq _ _ =>
    simp only [modRealizes]
    rw [hatEval_congr fun x hx ↦ h x (.inl hx), hatEval_congr fun x hx ↦ h x (.inr hx)]
  | bot => rfl
  | and _ _ i₁ i₂ => exact and_congr (i₁ fun x hx ↦ h x (.inl hx)) (i₂ fun x hx ↦ h x (.inr hx))
  | or _ _ i₁ i₂ =>
    exact and_congr (imp_congr_right fun _ ↦ i₁ fun x hx ↦ h x (.inl hx))
      (imp_congr_right fun _ ↦ i₂ fun x hx ↦ h x (.inr hx))
  | imp _ _ i₁ i₂ =>
    exact forall_congr' fun _ ↦
      imp_congr (i₁ fun x hx ↦ h x (.inl hx)) (i₂ fun x hx ↦ h x (.inr hx))
  | all _ _ ih => exact forall_congr' fun _ ↦ ih fun z hz ↦ upd_congr fun hzy ↦ h z ⟨hzy, hz⟩
  | ex _ _ ih => exact ih fun z hz ↦ upd_congr fun hzy ↦ h z ⟨hzy, hz⟩
/-- Context product type for Kreisel modified realizability. -/
@[expose] def ctxModType : List HAFormula → ModType
  | [] => .unit | φ :: Γ => .prod (modType φ) (ctxModType Γ)
/-- Context modified realizability predicate. -/
@[expose] def ctxModRealizes (ρ : ℕ → ℕ) : (Γ : List HAFormula) → (ctxModType Γ).carrier → Prop
  | [] => fun _ ↦ True | φ :: Γ => fun p ↦ modRealizes ρ φ p.1 ∧ ctxModRealizes ρ Γ p.2
end
private lemma heq_prod_elim {α₁ α₂ β₁ β₂ : Type} (h₁ : α₁ = β₁) (h₂ : α₂ = β₂)
    {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂} (h : HEq (a₁, a₂) (b₁, b₂)) :
    HEq a₁ b₁ ∧ HEq a₂ b₂ := by subst h₁; subst h₂; cases eq_of_heq h; exact ⟨.rfl, .rfl⟩
private lemma heq_fun_app {α₁ α₂ β₁ β₂ : Type} (h₁ : α₁ = β₁) (h₂ : α₂ = β₂)
    {f : α₁ → α₂} {g : β₁ → β₂} (hfg : HEq f g) {a : α₁} {b : β₁} (hab : HEq a b) :
    HEq (f a) (g b) := by subst h₁; subst h₂; cases eq_of_heq hfg; cases eq_of_heq hab; rfl
private lemma update_eval_comm {ρ : ℕ → ℕ} {x y n : ℕ} {t : HATerm} (hyx : y ≠ x)
    (hty : ¬ t.HasFreeVar y) :
    Function.update (Function.update ρ y n) x (t.eval (Function.update ρ y n)) =
      Function.update (Function.update ρ x (t.eval ρ)) y n := by
  rw [hatEval_congr (ρ₂ := ρ) fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hty hz) n ρ]
  ext z; by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp_all
private lemma modRealizes_subst_binder {ρ : ℕ → ℕ} {x y n : ℕ} {t : HATerm} {ψ : HAFormula}
    {a : (modType (ψ.subst x t)).carrier} {b : (modType ψ).carrier} (hyx : y ≠ x)
    (hf : (y ≠ x ∧ ψ.HasFreeVar x) → (¬ t.HasFreeVar y ∧ ψ.IsFreeFor x t)) (hab : HEq a b)
    (ih : ψ.IsFreeFor x t → (modRealizes (Function.update ρ y n) (ψ.subst x t) a ↔
      modRealizes (Function.update (Function.update ρ y n) x
        (t.eval (Function.update ρ y n))) ψ b)) :
    modRealizes (Function.update ρ y n) (ψ.subst x t) a ↔
      modRealizes (Function.update (Function.update ρ x (t.eval ρ)) y n) ψ b := by
  by_cases hψx : ψ.HasFreeVar x
  · obtain ⟨hty, hf'⟩ := hf ⟨hyx, hψx⟩; have h1 := ih hf'; rwa [update_eval_comm hyx hty] at h1
  · have hs : ψ.subst x t = ψ := haSubst_unused hψx
    clear ih; revert a; rw [hs]; intro a hab; cases eq_of_heq hab
    exact modRealizes_congr fun z hz ↦
      upd_congr fun _ ↦ (Function.update_of_ne (by rintro rfl; exact hψx hz) _ ρ).symm
private lemma modRealizes_subst_aux {φ : HAFormula} {x : ℕ} {t : HATerm} (hfree : φ.IsFreeFor x t)
    {ρ : ℕ → ℕ} {a : (modType (φ.subst x t)).carrier} {b : (modType φ).carrier} (hab : HEq a b) :
    modRealizes ρ (φ.subst x t) a ↔ modRealizes (Function.update ρ x (t.eval ρ)) φ b := by
  induction φ generalizing ρ with
  | eq _ _ => revert a; rw [haSubst_eq]; intro _ _; simp only [modRealizes, hatEval_subst]
  | bot => rfl
  | and φ ψ i₁ i₂ =>
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    obtain ⟨h1, h2⟩ := heq_prod_elim (congrArg ModType.carrier (modType_subst φ x t))
      (congrArg ModType.carrier (modType_subst ψ x t)) hab
    exact and_congr (i₁ hfree.1 h1) (i₂ hfree.2 h2)
  | or φ ψ i₁ i₂ =>
    rcases a with ⟨n₁, a₁, a₂⟩; rcases b with ⟨n₂, b₁, b₂⟩
    obtain ⟨hn, hp⟩ := heq_prod_elim rfl (congrArg ModType.carrier
      (congrArg₂ ModType.prod (modType_subst φ x t) (modType_subst ψ x t))) hab
    obtain ⟨h1, h2⟩ := heq_prod_elim (congrArg ModType.carrier (modType_subst φ x t))
      (congrArg ModType.carrier (modType_subst ψ x t)) hp
    cases eq_of_heq hn
    exact and_congr (imp_congr_right fun _ ↦ i₁ hfree.1 h1) (imp_congr_right fun _ ↦ i₂ hfree.2 h2)
  | imp φ ψ i₁ i₂ =>
    have hφc := congrArg ModType.carrier (modType_subst φ x t)
    have hψc := congrArg ModType.carrier (modType_subst ψ x t)
    exact ⟨fun h u hu ↦ (i₂ hfree.2 (heq_fun_app hφc hψc hab (cast_heq hφc.symm u))).mp
        (h _ ((i₁ hfree.1 (cast_heq hφc.symm u)).mpr hu)),
      fun h u hu ↦ (i₂ hfree.2 (heq_fun_app hφc hψc hab (cast_heq hφc u).symm)).mpr
        (h _ ((i₁ hfree.1 (cast_heq hφc u).symm).mp hu))⟩
  | all y φ ih =>
    by_cases hyx : y = x
    · subst hyx; have hs : (.all y φ : HAFormula).subst y t = .all y φ := by simp
      revert a; rw [hs]; intro a hab; cases eq_of_heq hab
      exact forall_congr' fun _ ↦ by rw [Function.update_idem]
    · have hs : (.all y φ : HAFormula).subst x t = .all y (φ.subst x t) := by simp [hyx]
      revert a; rw [hs]; intro a hab; refine forall_congr' fun _ ↦ modRealizes_subst_binder hyx
        hfree (heq_fun_app rfl (congrArg ModType.carrier (modType_subst φ x t)) hab .rfl)
        (fun hf' ↦ ih hf' (heq_fun_app rfl
          (congrArg ModType.carrier (modType_subst φ x t)) hab .rfl))
  | ex y φ ih =>
    by_cases hyx : y = x
    · subst hyx; have hs : (.ex y φ : HAFormula).subst y t = .ex y φ := by simp
      revert a; rw [hs]; intro a hab; cases eq_of_heq hab
      simp only [modRealizes, Function.update_idem]
    · have hs : (.ex y φ : HAFormula).subst x t = .ex y (φ.subst x t) := by simp [hyx]
      revert a; rw [hs]; intro a hab; rcases a with ⟨n₁, a₂⟩; rcases b with ⟨n₂, b₂⟩
      obtain ⟨hn, h2⟩ := heq_prod_elim rfl (congrArg ModType.carrier (modType_subst φ x t)) hab
      cases eq_of_heq hn; exact modRealizes_subst_binder hyx hfree h2 (fun hf' ↦ ih hf' h2)
private lemma ctxModRealizes_update {Γ : List HAFormula} {x n : ℕ} {ρ : ℕ → ℕ}
    {g : (ctxModType Γ).carrier} (hfresh : ∀ γ ∈ Γ, ¬ γ.HasFreeVar x)
    (hg : ctxModRealizes ρ Γ g) : ctxModRealizes (Function.update ρ x n) Γ g := by
  induction Γ with
  | nil => trivial
  | cons γ Γ ih => exact ⟨(modRealizes_congr fun z hz ↦ (Function.update_of_ne
      (by rintro rfl; exact hfresh γ List.mem_cons_self hz) n ρ).symm).mp hg.1,
      ih (fun δ hδ ↦ hfresh δ (List.mem_cons_of_mem γ hδ)) hg.2⟩
private lemma ctxModRealizes_ax {Γ : List HAFormula} {φ : HAFormula} (h : φ ∈ Γ) :
    ∃ proj : (ctxModType Γ).carrier → (modType φ).carrier,
      ∀ ρ g, ctxModRealizes ρ Γ g → modRealizes ρ φ (proj g) := by
  induction Γ with
  | nil => cases h
  | cons _ _ ih => rcases List.mem_cons.mp h with rfl | hmem
                   · exact ⟨Prod.fst, fun _ _ hg ↦ hg.1⟩
                   · obtain ⟨p, hp⟩ := ih hmem; exact ⟨fun q ↦ p q.2, fun ρ q hq ↦ hp ρ q.2 hq.2⟩
private lemma haProvable_modRealizes_ctx {Γ : List HAFormula} {φ : HAFormula}
    (h : HAProvable Γ φ) :
    ∃ f : (ℕ → ℕ) → (ctxModType Γ).carrier → (modType φ).carrier,
      ∀ ρ g, ctxModRealizes ρ Γ g → modRealizes ρ φ (f ρ g) := by
  induction h with
  | ax hmem => obtain ⟨p, hp⟩ := ctxModRealizes_ax hmem; exact ⟨fun _ g ↦ p g, hp⟩
  | botE _ ih => exact let ⟨_, hf⟩ := ih
      ⟨fun _ _ ↦ ModType.zeroVal _, fun ρ g hg ↦ (hf ρ g hg).elim⟩
  | andI _ _ i₁ i₂ => exact let ⟨f₁, h₁⟩ := i₁; let ⟨f₂, h₂⟩ := i₂
      ⟨fun ρ g ↦ (f₁ ρ g, f₂ ρ g), fun ρ g hg ↦ ⟨h₁ ρ g hg, h₂ ρ g hg⟩⟩
  | andEL _ ih => exact let ⟨f, hf⟩ := ih; ⟨fun ρ g ↦ (f ρ g).1, fun ρ g hg ↦ (hf ρ g hg).1⟩
  | andER _ ih => exact let ⟨f, hf⟩ := ih; ⟨fun ρ g ↦ (f ρ g).2, fun ρ g hg ↦ (hf ρ g hg).2⟩
  | orIL _ ih => exact let ⟨f, hf⟩ := ih; ⟨fun ρ g ↦ (0, f ρ g, ModType.zeroVal _),
      fun ρ g hg ↦ ⟨fun _ ↦ hf ρ g hg, fun h ↦ (h rfl).elim⟩⟩
  | orIR _ ih => exact let ⟨f, hf⟩ := ih; ⟨fun ρ g ↦ (1, ModType.zeroVal _, f ρ g),
      fun ρ g hg ↦ ⟨fun h ↦ (Nat.one_ne_zero h).elim, fun _ ↦ hf ρ g hg⟩⟩
  | orE _ _ _ ihd ihl ihr =>
    obtain ⟨fd, hfd⟩ := ihd; obtain ⟨fl, hfl⟩ := ihl; obtain ⟨fr, hfr⟩ := ihr
    refine ⟨fun ρ g ↦ if (fd ρ g).1 = 0 then fl ρ ((fd ρ g).2.1, g) else fr ρ ((fd ρ g).2.2, g),
      fun ρ g hg ↦ ?_⟩
    by_cases h0 : (fd ρ g).1 = 0 <;> simp only [h0, ↓reduceIte]
    · exact hfl ρ _ ⟨(hfd ρ g hg).1 h0, hg⟩
    · exact hfr ρ _ ⟨(hfd ρ g hg).2 h0, hg⟩
  | impI _ ih => exact let ⟨f, hf⟩ := ih
      ⟨fun ρ g a ↦ f ρ (a, g), fun ρ g hg a ha ↦ hf ρ (a, g) ⟨ha, hg⟩⟩
  | impE _ _ i₁ i₂ => exact let ⟨f₁, h₁⟩ := i₁; let ⟨f₂, h₂⟩ := i₂
      ⟨fun ρ g ↦ f₁ ρ g (f₂ ρ g), fun ρ g hg ↦ h₁ ρ g hg (f₂ ρ g) (h₂ ρ g hg)⟩
  | @allI Γ x φ _ hfresh ih => exact let ⟨f, hf⟩ := ih; ⟨fun ρ g n ↦ f (Function.update ρ x n) g,
      fun ρ g hg _ ↦ hf _ g (ctxModRealizes_update hfresh hg)⟩
  | @allE Γ x φ t _ hfree ih =>
    obtain ⟨f, hf⟩ := ih; have heq := (congrArg ModType.carrier (modType_subst φ x t)).symm
    exact ⟨fun ρ g ↦ cast heq (f ρ g (t.eval ρ)), fun ρ g hg ↦
      (modRealizes_subst_aux hfree (cast_heq heq _)).mpr (hf ρ g hg (t.eval ρ))⟩
  | @exI Γ x φ t hfree _ ih =>
    obtain ⟨f, hf⟩ := ih; have heq := congrArg ModType.carrier (modType_subst φ x t)
    exact ⟨fun ρ g ↦ (t.eval ρ, cast heq (f ρ g)), fun ρ g hg ↦
      (modRealizes_subst_aux hfree (cast_heq heq _).symm).mp (hf ρ g hg)⟩
  | @exE Γ x φ ψ _ _ hψ hΓ ihe ihb => exact let ⟨fe, hfe⟩ := ihe; let ⟨fb, hfb⟩ := ihb
      ⟨fun ρ g ↦ fb (Function.update ρ x (fe ρ g).1) ((fe ρ g).2, g), fun ρ g hg ↦
        (modRealizes_congr fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hψ hz) _ ρ).mp
          (hfb _ _ ⟨hfe ρ g hg, ctxModRealizes_update hΓ hg⟩)⟩
  | @eqSubst Γ t₁ t₂ x φ _ hfree₁ hfree₂ _ ihe ihp =>
    obtain ⟨_, hfe⟩ := ihe; obtain ⟨fp, hfp⟩ := ihp
    have h1 := congrArg ModType.carrier (modType_subst φ x t₁)
    have h2 := h1.trans (congrArg ModType.carrier (modType_subst φ x t₂)).symm
    refine ⟨fun ρ g ↦ cast h2 (fp ρ g), fun ρ g hg ↦ ?_⟩
    have hp := (modRealizes_subst_aux hfree₁ (cast_heq h1 (fp ρ g)).symm).mp (hfp ρ g hg)
    exact (modRealizes_subst_aux hfree₂ ((cast_heq h2 (fp ρ g)).trans
      (cast_heq h1 (fp ρ g)).symm)).mpr (by rw [← hfe ρ g hg]; exact hp)
  | eqRefl => exact ⟨fun _ _ ↦ PUnit.unit, fun _ _ _ ↦ rfl⟩
  | paZeroNeSucc => exact ⟨fun _ _ _ ↦ PUnit.unit, fun _ _ _ _ h ↦ Nat.zero_ne_add_one _ h⟩
  | paSuccInj => exact ⟨fun _ _ _ ↦ PUnit.unit, fun _ _ _ _ h ↦ Nat.succ.inj h⟩
  | paAddZero => exact ⟨fun _ _ ↦ PUnit.unit, fun _ _ _ ↦ Nat.add_zero _⟩
  | paAddSucc => exact ⟨fun _ _ ↦ PUnit.unit, fun _ _ _ ↦ Nat.add_succ _ _⟩
  | paMulZero => exact ⟨fun _ _ ↦ PUnit.unit, fun _ _ _ ↦ Nat.mul_zero _⟩
  | paMulSucc => exact ⟨fun _ _ ↦ PUnit.unit, fun _ _ _ ↦ Nat.mul_succ _ _⟩
  | @paInd Γ x φ _ _ ihz ihs =>
    obtain ⟨fz, hfz⟩ := ihz; obtain ⟨fs, hfs⟩ := ihs
    have h0 := congrArg ModType.carrier (modType_subst φ x .zero)
    have hs := congrArg ModType.carrier (modType_subst φ x (.succ (.var x)))
    refine ⟨fun ρ g n ↦ Nat.rec (cast h0 (fz ρ g)) (fun k ih ↦ cast hs (fs ρ g k ih)) n,
      fun ρ g hg n ↦ ?_⟩
    induction n with
    | zero => exact (modRealizes_subst_aux
        (PaperLib.Logic.Realizability.Heyting.HAFormula.isFreeFor_of_closed_term (s := .zero)
          (fun _ hf ↦ hf) φ) (cast_heq h0 (fz ρ g)).symm).mp (hfz ρ g hg)
    | succ k ih =>
      have hsub := (modRealizes_subst_aux
        (PaperLib.Logic.Realizability.Heyting.HAFormula.isFreeFor_succ_var x φ)
        (cast_heq hs (fs ρ g k _)).symm).mp (hfs ρ g hg k _ ih)
      rw [hatEval_succ_var, Function.update_self, Function.update_idem] at hsub; exact hsub
public section
/-- Kreisel's Modified Realizability Soundness Theorem for intuitionistic Heyting arithmetic
(`HA`) over `SimpleType.interp ℕ`. -/
theorem haProvable_modRealizes_sound {φ : HAFormula} (h : HAProvable [] φ) (hcl : φ.IsClosed) :
    ∃ a : (modType φ).carrier, ∀ ρ : ℕ → ℕ, modRealizes ρ φ a := by
  obtain ⟨f, hf⟩ := haProvable_modRealizes_ctx h
  exact ⟨f (fun _ ↦ 0) PUnit.unit, fun ρ ↦
    (modRealizes_congr fun x hx ↦ False.elim (hcl x hx)).mp (hf (fun _ ↦ 0) PUnit.unit trivial)⟩
/-- Consistency of `HA` via Kreisel modified realizability. -/
theorem modRealizes_ha_consistent : ¬ HAProvable [] .bot := fun h ↦
  (haProvable_modRealizes_sound h fun _ hf ↦ hf).elim fun _ ha ↦ ha (fun _ ↦ 0)
/-- Finite-type program extraction from Kreisel modified realizability for `HA`. -/
theorem modRealizes_program_extraction {x y : ℕ} {φ : HAFormula}
    (h : HAProvable [] (.all x (.ex y φ)))
    (hcl : (PaperLib.Logic.Realizability.Heyting.HAFormula.all x (.ex y φ)).IsClosed) :
    ∃ g : (SimpleType.arrow .base .base).carrier, ∀ (ρ : ℕ → ℕ) (n : ℕ), ∃ b : (modType φ).carrier,
        modRealizes (Function.update (Function.update ρ x n) y (g n)) φ b := by
  obtain ⟨a, ha⟩ := haProvable_modRealizes_sound h hcl
  exact ⟨fun n ↦ (a n).1, fun ρ n ↦ ⟨(a n).2, ha ρ n⟩⟩
/-- Kreisel's Independence of Premise (`IP`) for Harrop formulas (`modType φ = .unit`). -/
theorem modRealizes_independence_of_premise {x : ℕ} {φ ψ : HAFormula}
    (hH : modType φ = .unit) (hx : ¬ φ.HasFreeVar x) :
    ∃ r : (modType (.imp (.imp φ (.ex x ψ)) (.ex x (.imp φ ψ)))).carrier,
      ∀ ρ : ℕ → ℕ, modRealizes ρ (.imp (.imp φ (.ex x ψ)) (.ex x (.imp φ ψ))) r := by
  have hφc : PUnit = (modType φ).carrier := (congrArg ModType.carrier hH).symm
  let u₀ : (modType φ).carrier := cast hφc PUnit.unit
  refine ⟨fun f ↦ ((f u₀).1, fun _ ↦ (f u₀).2), fun ρ f hf a ha ↦ ?_⟩
  have ha' : a = u₀ := have : Subsingleton (modType φ).carrier := hφc ▸ inferInstance
    Subsingleton.elim a u₀
  exact hf _ (ha' ▸ (modRealizes_congr fun z hz ↦
    Function.update_of_ne (by rintro rfl; exact hx hz) _ ρ).mp ha)
/-! ### 6. Formal Church's Thesis (`CT₀`), `HA + CT₀` Consistency, and LEM Non-Realizability -/
end
private lemma primrec_option_isSome : Primrec (Option.isSome : Option ℕ → Bool) := by
  have h : (Option.isSome : Option ℕ → Bool) = fun o ↦ Option.casesOn o false fun _ ↦ true := by
    funext o; cases o <;> rfl
  rw [h]; exact Primrec.option_casesOn Primrec.id (Primrec.const false) (Primrec.const true)
private noncomputable def findStepRaw (m n : ℕ) : Part ℕ :=
  Nat.rfind fun s ↦ Part.some ((Nat.Partrec.Code.ofNatCode m).evaln s n).isSome
private lemma partrec_findStepRaw : Partrec fun p : ℕ × ℕ ↦ findStepRaw p.1 p.2 :=
  Partrec.rfind (Computable.partrec (primrec_option_isSome.to_comp.comp
    (Nat.Partrec.Code.primrec_evaln.to_comp.comp (Computable.pair (Computable.pair Computable.snd
      (computable_ofNatCode.comp (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.fst)))))
private noncomputable def findStepDecoded : ℕ → ℕ →. ℕ := fun u v ↦
  (KleeneFirst.decodeNumeralPart u).bind fun m ↦ (KleeneFirst.decodeNumeralPart v).bind fun n ↦
    (findStepRaw m n).map fun s ↦ (numeral s : KleeneFirst).toNat
private lemma partrec_findStepDecoded : Nat.Partrec (Nat.unpaired findStepDecoded) := by
  rw [Partrec₂.unpaired']
  exact (KleeneFirst.partrec_decodeNumeralPart.comp Computable.fst).bind
    (((KleeneFirst.partrec_decodeNumeralPart.comp (Computable.snd.comp Computable.fst)).bind
      ((partrec_findStepRaw.comp (Computable.pair (Computable.snd.comp Computable.fst)
        Computable.snd)).map
        (KleeneFirst.computable_numeral_toNat.comp Computable.snd).to₂).to₂).to₂)
private noncomputable def findStepCode : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp partrec_findStepDecoded)
private lemma computable_curryFindStep :
    Computable fun u : ℕ ↦ Nat.Partrec.Code.encodeCode (findStepCode.curry u) := by
  rw [← Nat.Partrec.Code.encodeCode_eq]; exact Primrec.encode.to_comp.comp
    (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const findStepCode) Computable.id)
private noncomputable def findStepComb : KleeneFirst := KleeneFirst.ofNat
  (Nat.Partrec.Code.encodeCode (Classical.choose (Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp computable_curryFindStep.partrec))))
private lemma papp₂_findStepComb {m n y : ℕ}
    (heval : (Nat.Partrec.Code.ofNatCode m).eval n = Part.some y) :
    ∃ s : ℕ, papp₂ findStepComb (numeral m) (numeral n) = Part.some (numeral s) ∧
      (Nat.Partrec.Code.ofNatCode m).evaln s n = some y := by
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp (heval ▸ Part.mem_some y)
  obtain ⟨s, hs⟩ := Part.dom_iff_mem.mp <|
    (@Nat.rfind_dom fun s ↦ Part.some ((Nat.Partrec.Code.ofNatCode m).evaln s n).isSome).mpr
      ⟨k, by rw [Part.mem_some_iff, Option.mem_def.mp hk]; rfl, fun {_} _ ↦ Part.some_dom _⟩
  have his : ((Nat.Partrec.Code.ofNatCode m).evaln s n).isSome = true := by
    simpa using (Nat.mem_rfind.mp hs).1
  cases hopt : (Nat.Partrec.Code.ofNatCode m).evaln s n with
  | none => simp [hopt] at his
  | some y' =>
    have hy' : y' = y := (Part.mem_some_iff.mp <| heval ▸
      Nat.Partrec.Code.evaln_sound (hopt ▸ Option.mem_some_self y'))
    subst hy'; refine ⟨s, ?_, hopt⟩
    have hstep1 : papp findStepComb (numeral m) = Part.some (KleeneFirst.ofNat
        (Nat.Partrec.Code.encodeCode (findStepCode.curry (numeral m : KleeneFirst).toNat))) := by
      apply Part.eq_some_iff.mpr; rw [KleeneFirst.papp_eq, KleeneFirst.mem_papp_iff, findStepComb]
      change _ ∈ (Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode _)).eval _
      rw [ofNatCode_encodeCode, congrFun (Classical.choose_spec (Nat.Partrec.Code.exists_code.mp
        (Partrec.nat_iff.mp computable_curryFindStep.partrec))) _]; exact Part.mem_some _
    rw [papp₂_def, hstep1, Part.bind_some]; apply Part.eq_some_iff.mpr
    rw [KleeneFirst.papp_eq, KleeneFirst.mem_papp_iff]
    change _ ∈ (Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode _)).eval _
    rw [ofNatCode_encodeCode, Nat.Partrec.Code.eval_curry, findStepCode,
      congrFun (Classical.choose_spec (Nat.Partrec.Code.exists_code.mp partrec_findStepDecoded)) _]
    change (numeral s : KleeneFirst).toNat ∈
      findStepDecoded (Nat.pair _ _).unpair.1 (Nat.pair _ _).unpair.2
    rw [Nat.unpair_pair, findStepDecoded, KleeneFirst.decodeNumeralPart_numeral, Part.bind_some,
      KleeneFirst.decodeNumeralPart_numeral, Part.bind_some, Part.mem_map_iff]; exact ⟨s, hs, rfl⟩
public section
/-- Uniform Church's Thesis code-extraction combinator in `KleeneFirst`. -/
noncomputable def ctZeroCodeExtractor : KleeneFirst := abst₁ (.app
  (.const KleeneFirst.realizerToCodeComb) (.app (.app (.const bElem) (.const fstComb)) (.var 0)))
/-- Unfolding of `ctZeroCodeExtractor`. -/ lemma ctZeroCodeExtractor_def : ctZeroCodeExtractor =
    abst₁ (.app (.const KleeneFirst.realizerToCodeComb)
      (.app (.app (.const bElem) (.const fstComb)) (.var 0))) := by rw [ctZeroCodeExtractor]
private lemma extractCode_of_witnesses {r : KleeneFirst} {g : ℕ → ℕ} {b : ℕ → KleeneFirst}
    (hrb : ∀ n : ℕ, pair (numeral (g n)) (b n) ∈ r • (numeral n : KleeneFirst)) :
    ∃ m : ℕ, ctZeroCodeExtractor • r = Part.some (numeral m) ∧
      ∀ n : ℕ, (Nat.Partrec.Code.ofNatCode m).eval n = Part.some (g n) := by
  obtain ⟨m, hm1, hm2⟩ := KleeneFirst.exists_code_of_realizer (r := bElemApp₂ fstComb r) (g := g)
    fun n ↦ Part.eq_some_iff.mpr
      (mem_papp_bCombApp₂ (hrb n) (by rw [papp_fstComb_pair]; exact Part.mem_some _))
  exact ⟨m, Part.eq_some_iff.mpr (by rw [ctZeroCodeExtractor_def]
                                     exact mem_papp_abst₁ (by simp [pappPart_papp_some, hm1])), hm2⟩
/-- Uniform Kleene realizability of formal Church's Thesis (`CT₀`) in `KleeneFirst`. -/
theorem kleeneFirst_realizes_ct0_uniform {x y : ℕ} {φ : HAFormula} {ρ : ℕ → ℕ}
    {r : KleeneFirst} (hr : kleeneRealizes r ρ (.all x (.ex y φ))) :
    ∃ m : ℕ, ctZeroCodeExtractor • r = Part.some (numeral m) ∧ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ n : ℕ, (Nat.Partrec.Code.ofNatCode m).eval n = Part.some (g n) ∧
        (∃ s : ℕ, (Nat.Partrec.Code.ofNatCode m).evaln s n = some (g n)) ∧
        (∃ b : KleeneFirst,
          kleeneRealizes b (Function.update (Function.update ρ x n) y (g n)) φ) := by
  have hw : ∀ n : ℕ, ∃ k : ℕ, ∃ b : KleeneFirst, pair (numeral k) b ∈ r • (numeral n : KleeneFirst)
      ∧ kleeneRealizes b (Function.update (Function.update ρ x n) y k) φ := fun n ↦ by
    obtain ⟨w, hw, k, b, rfl, hb⟩ := hr n; exact ⟨k, b, hw, hb⟩
  choose g b hrb hφb using hw; obtain ⟨m, hm1, hm2⟩ := extractCode_of_witnesses hrb
  refine ⟨m, hm1, g, KleeneFirst.computable_iff_exists_code_index.mpr ⟨m, hm2⟩, fun n ↦ ?_⟩
  obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (hm2 n ▸ Part.mem_some (g n))
  exact ⟨hm2 n, ⟨s, Option.mem_def.mp hs⟩, ⟨b n, hφb n⟩⟩
/-- Formulas of Heyting arithmetic extended with Kleene's primitive recursive $T$-predicate
`kleeneT e x s y` expressing `(ofNatCode e).evaln s x = some y`. -/
inductive HACTFormula : Type
  | eq (t₁ t₂ : HATerm) | kleeneT (e x s y : HATerm) | bot
  | and (φ ψ : HACTFormula) | or (φ ψ : HACTFormula) | imp (φ ψ : HACTFormula)
  | all (x : ℕ) (φ : HACTFormula) | ex (x : ℕ) (φ : HACTFormula)
  deriving DecidableEq, Repr
namespace HACTFormula
/-- Canonical embedding of `HAFormula` into `HACTFormula`. -/
@[expose] def ofHA : HAFormula → HACTFormula
  | .eq t₁ t₂ => .eq t₁ t₂ | .bot => .bot
  | .and φ ψ => .and (ofHA φ) (ofHA ψ) | .or φ ψ => .or (ofHA φ) (ofHA ψ)
  | .imp φ ψ => .imp (ofHA φ) (ofHA ψ) | .all x φ => .all x (ofHA φ) | .ex x φ => .ex x (ofHA φ)
/-- Free variable predicate for `HACTFormula`. -/
@[expose] def HasFreeVar (z : ℕ) : HACTFormula → Prop
  | .eq t₁ t₂ => t₁.HasFreeVar z ∨ t₂.HasFreeVar z
  | .kleeneT e x s y => e.HasFreeVar z ∨ x.HasFreeVar z ∨ s.HasFreeVar z ∨ y.HasFreeVar z
  | .bot => False | .and φ ψ | .or φ ψ | .imp φ ψ => φ.HasFreeVar z ∨ ψ.HasFreeVar z
  | .all x φ | .ex x φ => z ≠ x ∧ φ.HasFreeVar z
/-- Closedness predicate for `HACTFormula`. -/
@[expose] def IsClosed (φ : HACTFormula) : Prop := ∀ z, ¬ φ.HasFreeVar z
/-- Capture-avoiding side condition `φ.IsFreeFor x s` for `HACTFormula`. -/
@[simp, expose] def IsFreeFor (x : ℕ) (s : HATerm) : HACTFormula → Prop
  | .eq _ _ | .kleeneT _ _ _ _ | .bot => True
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsFreeFor x s ∧ ψ.IsFreeFor x s
  | .all y φ | .ex y φ => (y ≠ x ∧ φ.HasFreeVar x) → (¬ s.HasFreeVar y ∧ φ.IsFreeFor x s)
/-- Single-variable capture-avoiding substitution `φ[x := s]` on `HACTFormula`. -/
@[simp, expose] def subst : HACTFormula → ℕ → HATerm → HACTFormula
  | .eq t₁ t₂, x, s => .eq (t₁.subst x s) (t₂.subst x s)
  | .kleeneT e a b c, x, s => .kleeneT (e.subst x s) (a.subst x s) (b.subst x s) (c.subst x s)
  | .bot, _, _ => .bot | .and φ ψ, x, s => .and (φ.subst x s) (ψ.subst x s)
  | .or φ ψ, x, s => .or (φ.subst x s) (ψ.subst x s)
  | .imp φ ψ, x, s => .imp (φ.subst x s) (ψ.subst x s)
  | .all y φ, x, s => if y = x then .all y φ else .all y (φ.subst x s)
  | .ex y φ, x, s => if y = x then .ex y φ else .ex y (φ.subst x s)
/-- `ofHA` preserves free variables. -/
@[simp, grind =] lemma hasFreeVar_ofHA (z : ℕ) (φ : HAFormula) :
    (ofHA φ).HasFreeVar z ↔ φ.HasFreeVar z := by
  induction φ with
  | eq _ _ | bot => rfl
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ => exact or_congr i₁ i₂
  | all _ _ ih | ex _ _ ih => exact and_congr_right fun _ ↦ ih
/-- `ofHA` preserves `IsFreeFor`. -/
@[simp, grind =] lemma isFreeFor_ofHA (x : ℕ) (s : HATerm) (φ : HAFormula) :
    (ofHA φ).IsFreeFor x s ↔ φ.IsFreeFor x s := by induction φ <;> simp [ofHA, *]
/-- `ofHA` commutes with substitution. -/
@[simp, grind =] lemma subst_ofHA (φ : HAFormula) (x : ℕ) (s : HATerm) :
    (ofHA φ).subst x s = ofHA (φ.subst x s) := by
  induction φ with
  | all y _ ih | ex y _ ih => by_cases h : y = x <;> simp [ofHA, h, ih]
  | _ => simp [ofHA, *]
/-- Every closed term (in particular `.zero`) is free for any variable in any `HACTFormula`. -/
theorem isFreeFor_of_closed_term {x : ℕ} {s : HATerm} (hs : ∀ y, ¬ s.HasFreeVar y)
    (φ : HACTFormula) : φ.IsFreeFor x s := by induction φ <;> simp_all
/-- The term `S(x)` is free for `x` in any `HACTFormula`. -/
theorem isFreeFor_succ_var (x : ℕ) (φ : HACTFormula) : φ.IsFreeFor x (.succ (.var x)) := by
  induction φ with
  | all _ _ ih | ex _ _ ih => intro ⟨hyx, _⟩; exact ⟨fun hy ↦ hyx (by simpa using hy), ih⟩
  | _ => simp_all
end HACTFormula
/-- Kleene realizability `e ⊩_ρ φ` for `HACTFormula` in Kleene's first PCA `KleeneFirst`. -/
@[expose] def hactRealizes (e : KleeneFirst) (ρ : ℕ → ℕ) : HACTFormula → Prop
  | .eq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .kleeneT te tx ts ty =>
      (Nat.Partrec.Code.ofNatCode (te.eval ρ)).evaln (ts.eval ρ) (tx.eval ρ) = some (ty.eval ρ)
  | .bot => False | .and φ ψ => ∃ a b, e = pair a b ∧ hactRealizes a ρ φ ∧ hactRealizes b ρ ψ
  | .or φ ψ => (∃ a, e = pair trueComb a ∧ hactRealizes a ρ φ) ∨
      (∃ b, e = pair falseComb b ∧ hactRealizes b ρ ψ)
  | .imp φ ψ => ∀ a, hactRealizes a ρ φ → ∃ b ∈ e • a, hactRealizes b ρ ψ
  | .all x φ =>
      ∀ n : ℕ, ∃ b ∈ e • (numeral n : KleeneFirst), hactRealizes b (Function.update ρ x n) φ
  | .ex x φ => ∃ n : ℕ, ∃ b, e = pair (numeral n) b ∧ hactRealizes b (Function.update ρ x n) φ
/-- Context Kleene realizability `g ⊩_ρ Γ` for lists of `HACTFormula`s in `KleeneFirst`. -/
@[expose] def hactCtxRealizes (ρ : ℕ → ℕ) : List HACTFormula → KleeneFirst → Prop
  | [], _ => True
  | γ :: Γ, g => ∃ r g', g = pair r g' ∧ hactRealizes r ρ γ ∧ hactCtxRealizes ρ Γ g'
/-- `hactRealizes` agrees identically with `kleeneRealizes` on embedded `HAFormula`s. -/
theorem hactRealizes_ofHA (e : KleeneFirst) (ρ : ℕ → ℕ) (φ : HAFormula) :
    hactRealizes e ρ (HACTFormula.ofHA φ) ↔ kleeneRealizes e ρ φ := match φ with
  | .eq _ _ | .bot => Iff.rfl
  | .and φ ψ => exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
      and_congr (hactRealizes_ofHA a ρ φ) (hactRealizes_ofHA b ρ ψ)
  | .or φ ψ => or_congr (exists_congr fun a ↦ and_congr_right fun _ ↦ hactRealizes_ofHA a ρ φ)
      (exists_congr fun b ↦ and_congr_right fun _ ↦ hactRealizes_ofHA b ρ ψ)
  | .imp φ ψ => forall_congr' fun a ↦ imp_congr (hactRealizes_ofHA a ρ φ)
      (exists_congr fun b ↦ and_congr_right fun _ ↦ hactRealizes_ofHA b ρ ψ)
  | .all _ φ => forall_congr' fun _ ↦ exists_congr fun b ↦
      and_congr_right fun _ ↦ hactRealizes_ofHA b _ φ
  | .ex _ φ => exists_congr fun _ ↦ exists_congr fun b ↦
      and_congr_right fun _ ↦ hactRealizes_ofHA b _ φ
/-- Full first-order intuitionistic Gentzen natural deduction provability `Γ ⊢ φ` for Heyting
arithmetic extended with Kleene's $T$-predicate and formal Church's Thesis (`HA + CT₀`). -/
inductive HAPlusCT₀ : List HACTFormula → HACTFormula → Prop
  | ax {Γ} {φ} : φ ∈ Γ → HAPlusCT₀ Γ φ | botE {Γ} {φ} : HAPlusCT₀ Γ .bot → HAPlusCT₀ Γ φ
  | andI {Γ} {φ ψ} : HAPlusCT₀ Γ φ → HAPlusCT₀ Γ ψ → HAPlusCT₀ Γ (.and φ ψ)
  | andEL {Γ} {φ ψ} : HAPlusCT₀ Γ (.and φ ψ) → HAPlusCT₀ Γ φ
  | andER {Γ} {φ ψ} : HAPlusCT₀ Γ (.and φ ψ) → HAPlusCT₀ Γ ψ
  | orIL {Γ} {φ ψ} : HAPlusCT₀ Γ φ → HAPlusCT₀ Γ (.or φ ψ)
  | orIR {Γ} {φ ψ} : HAPlusCT₀ Γ ψ → HAPlusCT₀ Γ (.or φ ψ)
  | orE {Γ} {φ ψ χ} :
      HAPlusCT₀ Γ (.or φ ψ) → HAPlusCT₀ (φ :: Γ) χ → HAPlusCT₀ (ψ :: Γ) χ → HAPlusCT₀ Γ χ
  | impI {Γ} {φ ψ} : HAPlusCT₀ (φ :: Γ) ψ → HAPlusCT₀ Γ (.imp φ ψ)
  | impE {Γ} {φ ψ} : HAPlusCT₀ Γ (.imp φ ψ) → HAPlusCT₀ Γ φ → HAPlusCT₀ Γ ψ
  | allI {Γ} {x} {φ} : HAPlusCT₀ Γ φ → (∀ γ ∈ Γ, ¬ γ.HasFreeVar x) → HAPlusCT₀ Γ (.all x φ)
  | allE {Γ} {x} {φ : HACTFormula} {t} :
      HAPlusCT₀ Γ (.all x φ) → φ.IsFreeFor x t → HAPlusCT₀ Γ (φ.subst x t)
  | exI {Γ} {x} {φ : HACTFormula} {t} :
      φ.IsFreeFor x t → HAPlusCT₀ Γ (φ.subst x t) → HAPlusCT₀ Γ (.ex x φ)
  | exE {Γ} {x} {φ ψ} : HAPlusCT₀ Γ (.ex x φ) → HAPlusCT₀ (φ :: Γ) ψ →
      ¬ ψ.HasFreeVar x → (∀ γ ∈ Γ, ¬ γ.HasFreeVar x) → HAPlusCT₀ Γ ψ
  | eqRefl {Γ} {t} : HAPlusCT₀ Γ (.eq t t)
  | eqSubst {Γ} {t₁ t₂} {x} {φ : HACTFormula} : HAPlusCT₀ Γ (.eq t₁ t₂) → φ.IsFreeFor x t₁ →
      φ.IsFreeFor x t₂ → HAPlusCT₀ Γ (φ.subst x t₁) → HAPlusCT₀ Γ (φ.subst x t₂)
  | paZeroNeSucc {Γ} {t} : HAPlusCT₀ Γ (.imp (.eq .zero (.succ t)) .bot)
  | paSuccInj {Γ} {t₁ t₂} : HAPlusCT₀ Γ (.imp (.eq (.succ t₁) (.succ t₂)) (.eq t₁ t₂))
  | paAddZero {Γ} {t} : HAPlusCT₀ Γ (.eq (.add t .zero) t)
  | paAddSucc {Γ} {t₁ t₂} : HAPlusCT₀ Γ (.eq (.add t₁ (.succ t₂)) (.succ (.add t₁ t₂)))
  | paMulZero {Γ} {t} : HAPlusCT₀ Γ (.eq (.mul t .zero) .zero)
  | paMulSucc {Γ} {t₁ t₂} : HAPlusCT₀ Γ (.eq (.mul t₁ (.succ t₂)) (.add (.mul t₁ t₂) t₁))
  | paInd {Γ} {x} {φ : HACTFormula} : HAPlusCT₀ Γ (φ.subst x .zero) →
      HAPlusCT₀ Γ (.all x (.imp φ (φ.subst x (.succ (.var x))))) → HAPlusCT₀ Γ (.all x φ)
  | ct₀ {Γ} {x y e s} {φ : HACTFormula} :
      x ≠ y → e ≠ x → e ≠ y → s ≠ x → s ≠ y → s ≠ e → ¬ φ.HasFreeVar e → ¬ φ.HasFreeVar s →
      HAPlusCT₀ Γ (.imp (.all x (.ex y φ))
        (.ex e (.all x (.ex y (.ex s (.and (.kleeneT (.var e) (.var x) (.var s) (.var y)) φ))))))
/-- Every derivation in `HAProvable` embeds canonically into `HAPlusCT₀`. -/
theorem HAPlusCT₀.ofHA {Γ : List HAFormula} {φ : HAFormula} (h : HAProvable Γ φ) :
    HAPlusCT₀ (Γ.map HACTFormula.ofHA) (HACTFormula.ofHA φ) := by
  induction h with
  | ax h => exact .ax (List.mem_map_of_mem h)
  | allI _ hΓ ih =>
    exact .allI ih fun _ h ↦ by rcases List.mem_map.mp h with ⟨γ, hγ, rfl⟩; simpa using hΓ γ hγ
  | allE _ hf ih => rw [← HACTFormula.subst_ofHA]; exact .allE ih (by simpa using hf)
  | exI hf _ ih => exact .exI (by simpa using hf) (by simpa [HACTFormula.subst_ofHA] using ih)
  | exE _ _ hψ hΓ i₁ i₂ =>
    exact .exE i₁ i₂ (by simpa using hψ) fun _ h ↦ by
      rcases List.mem_map.mp h with ⟨γ, hγ, rfl⟩; simpa using hΓ γ hγ
  | eqSubst _ h₁ h₂ _ i₁ i₂ =>
    rw [← HACTFormula.subst_ofHA]
    exact .eqSubst i₁ (by simpa using h₁) (by simpa using h₂) (by simpa using i₂)
  | paInd _ _ i₀ is =>
    exact .paInd (by simpa [HACTFormula.subst_ofHA] using i₀)
      (by simpa [HACTFormula.ofHA, HACTFormula.subst_ofHA] using is)
  | botE _ ih => exact .botE ih | andI _ _ i₁ i₂ => exact .andI i₁ i₂
  | andEL _ ih => exact .andEL ih | andER _ ih => exact .andER ih
  | orIL _ ih => exact .orIL ih | orIR _ ih => exact .orIR ih
  | orE _ _ _ i₁ i₂ i₃ => exact .orE i₁ i₂ i₃
  | impI _ ih => exact .impI ih | impE _ _ i₁ i₂ => exact .impE i₁ i₂
  | eqRefl => exact .eqRefl | paZeroNeSucc => exact .paZeroNeSucc | paSuccInj => exact .paSuccInj
  | paAddZero => exact .paAddZero | paAddSucc => exact .paAddSucc
  | paMulZero => exact .paMulZero | paMulSucc => exact .paMulSucc
end
private lemma hactRealizes_congr {e : KleeneFirst} {ρ₁ ρ₂ : ℕ → ℕ} {φ : HACTFormula}
    (h : ∀ x, φ.HasFreeVar x → ρ₁ x = ρ₂ x) : hactRealizes e ρ₁ φ ↔ hactRealizes e ρ₂ φ :=
  match φ with
  | .eq _ _ => by simp only [hactRealizes]; rw [hatEval_congr fun x hx ↦ h x (.inl hx),
      hatEval_congr fun x hx ↦ h x (.inr hx)]
  | .kleeneT _ _ _ _ => by
    simp only [hactRealizes]
    rw [hatEval_congr fun z hz ↦ h z (.inl hz), hatEval_congr fun z hz ↦ h z (.inr (.inl hz)),
      hatEval_congr fun z hz ↦ h z (.inr (.inr (.inl hz))),
      hatEval_congr fun z hz ↦ h z (.inr (.inr (.inr hz)))]
  | .bot => Iff.rfl
  | .and _ _ => exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr (hactRealizes_congr fun z hz ↦ h z (.inl hz))
        (hactRealizes_congr fun z hz ↦ h z (.inr hz))
  | .or _ _ => or_congr
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ hactRealizes_congr fun z hz ↦ h z (.inl hz))
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ hactRealizes_congr fun z hz ↦ h z (.inr hz))
  | .imp _ _ => forall_congr' fun _ ↦ imp_congr (hactRealizes_congr fun z hz ↦ h z (.inl hz))
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ hactRealizes_congr fun z hz ↦ h z (.inr hz))
  | .all _ _ => forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      hactRealizes_congr fun z hz ↦ upd_congr fun hzy ↦ h z ⟨hzy, hz⟩
  | .ex _ _ => exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      hactRealizes_congr fun z hz ↦ upd_congr fun hzy ↦ h z ⟨hzy, hz⟩
private lemma hactSubst_of_not_hasFreeVar {x : ℕ} {s : HATerm} {φ : HACTFormula}
    (h : ¬ φ.HasFreeVar x) : φ.subst x s = φ := by
  induction φ with
  | eq _ _ => simp [HACTFormula.HasFreeVar] at h; simp [hatSubst_unused h.1, hatSubst_unused h.2]
  | kleeneT _ _ _ _ =>
    simp [HACTFormula.HasFreeVar] at h
    simp [hatSubst_unused h.1, hatSubst_unused h.2.1,
      hatSubst_unused h.2.2.1, hatSubst_unused h.2.2.2]
  | bot => rfl
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ =>
    simp [HACTFormula.HasFreeVar] at h; simp [i₁ h.1, i₂ h.2]
  | all y _ ih | ex y _ ih =>
    by_cases hyx : y = x
    · simp [hyx]
    · simp [hyx, ih fun hx ↦ h ⟨Ne.symm hyx, hx⟩]
private lemma hactRealizes_subst_binder {b : KleeneFirst} {ρ : ℕ → ℕ} {x y n : ℕ} {t : HATerm}
    {ψ : HACTFormula} (hyx : y ≠ x)
    (hf : (y ≠ x ∧ ψ.HasFreeVar x) → (¬ t.HasFreeVar y ∧ ψ.IsFreeFor x t))
    (ih : ψ.IsFreeFor x t → (hactRealizes b (Function.update ρ y n) (ψ.subst x t) ↔
      hactRealizes b (Function.update (Function.update ρ y n) x
        (t.eval (Function.update ρ y n))) ψ)) :
    hactRealizes b (Function.update ρ y n) (ψ.subst x t) ↔
      hactRealizes b (Function.update (Function.update ρ x (t.eval ρ)) y n) ψ := by
  by_cases hψx : ψ.HasFreeVar x
  · obtain ⟨hty, hf'⟩ := hf ⟨hyx, hψx⟩
    rw [ih hf', Function.update_comm (Ne.symm hyx),
      hatEval_congr (ρ₂ := ρ) fun z hz ↦ Function.update_of_ne (by rintro rfl; exact hty hz) n ρ]
  · rw [hactSubst_of_not_hasFreeVar hψx]
    exact hactRealizes_congr fun z hz ↦ upd_congr fun _ ↦
      (Function.update_of_ne (by rintro rfl; exact hψx hz) _ ρ).symm
public section
/-- Substitution lemma for Kleene realizability on `HACTFormula`. -/
theorem hactRealizes_subst {e : KleeneFirst} {ρ : ℕ → ℕ} {x : ℕ} {t : HATerm} {φ : HACTFormula}
    (hf : φ.IsFreeFor x t) :
    hactRealizes e ρ (φ.subst x t) ↔ hactRealizes e (Function.update ρ x (t.eval ρ)) φ :=
  match φ with
  | .eq _ _ | .kleeneT _ _ _ _ => by simp [hactRealizes, hatEval_subst]
  | .bot => Iff.rfl
  | .and _ _ => exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr (hactRealizes_subst hf.1) (hactRealizes_subst hf.2)
  | .or _ _ => or_congr (exists_congr fun _ ↦ and_congr_right fun _ ↦ hactRealizes_subst hf.1)
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ hactRealizes_subst hf.2)
  | .imp _ _ => forall_congr' fun _ ↦ imp_congr (hactRealizes_subst hf.1)
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ hactRealizes_subst hf.2)
  | .all y _ => by
    by_cases hyx : y = x
    · subst hyx; simp only [HACTFormula.subst, ↓reduceIte, hactRealizes, Function.update_idem]
    · simp only [HACTFormula.subst, hyx, ↓reduceIte, hactRealizes]
      exact forall_congr' fun _ ↦ exists_congr fun _ ↦
        and_congr_right fun _ ↦ hactRealizes_subst_binder hyx hf hactRealizes_subst
  | .ex y _ => by
    by_cases hyx : y = x
    · subst hyx; simp only [HACTFormula.subst, ↓reduceIte, hactRealizes, Function.update_idem]
    · simp only [HACTFormula.subst, hyx, ↓reduceIte, hactRealizes]
      exact exists_congr fun _ ↦ exists_congr fun _ ↦
        and_congr_right fun _ ↦ hactRealizes_subst_binder hyx hf hactRealizes_subst
end
private noncomputable def ct₀StepTerm : PCATerm KleeneFirst 3 :=
  .app (.app (.const pairComb) (.app (.const fstComb) (.app (.var 0) (.var 2))))
    (.app (.app (.const pairComb) (.app (.app (.const findStepComb) (.var 1)) (.var 2)))
      (.app (.app (.const pairComb) (.const iElem))
        (.app (.const sndComb) (.app (.var 0) (.var 2)))))
private noncomputable def ct₀RealizerComb : KleeneFirst :=
  abst₁ (.app (.app (.const pairComb) (.app (.const ctZeroCodeExtractor) (.var 0)))
    (.app (.app (.const (abst₃ ct₀StepTerm)) (.var 0))
      (.app (.const ctZeroCodeExtractor) (.var 0))))
private lemma ct₀RealizerComb_sound {x y e s : ℕ} {φ : HACTFormula} {ρ : ℕ → ℕ}
    (hxy : x ≠ y) (hex : e ≠ x) (hey : e ≠ y) (hsx : s ≠ x) (hsy : s ≠ y) (hse : s ≠ e)
    (hef : ¬ φ.HasFreeVar e) (hsf : ¬ φ.HasFreeVar s) :
    hactRealizes ct₀RealizerComb ρ (.imp (.all x (.ex y φ)) (.ex e (.all x (.ex y (.ex s
      (.and (.kleeneT (.var e) (.var x) (.var s) (.var y)) φ)))))) := by
  intro r hr
  have hw : ∀ n : ℕ, ∃ k : ℕ, ∃ b : KleeneFirst, pair (numeral k) b ∈ r • (numeral n : KleeneFirst)
      ∧ hactRealizes b (Function.update (Function.update ρ x n) y k) φ := fun n ↦ by
    obtain ⟨_, hw, k, b, rfl, hb⟩ := hr n; exact ⟨k, b, hw, hb⟩
  choose g b hrb hφb using hw; obtain ⟨m, hct, hm2⟩ := extractCode_of_witnesses hrb
  let fOut := abst₃App₂ ct₀StepTerm r (numeral m)
  refine ⟨pair (numeral m) fOut,
    mem_papp_abst₁ (by simp [hct, pappPart_papp_some]; rfl), m, fOut, rfl, fun n ↦ ?_⟩
  obtain ⟨st, hst, hevaln⟩ := papp₂_findStepComb (hm2 n)
  refine ⟨pair (numeral (g n)) (pair (numeral st) (pair iElem (b n))), mem_papp_abst₃App₂
    (by simp [ct₀StepTerm, vec_cons_two, Part.eq_some_iff.mpr (hrb n), pappPart_papp_some, hst]),
    g n, pair (numeral st) (pair iElem (b n)), rfl, st, pair iElem (b n), rfl,
    iElem, b n, rfl, ?_, ?_⟩
  · let ρ' := Function.update (Function.update (Function.update
      (Function.update ρ e m) x n) y (g n)) s st
    change (Nat.Partrec.Code.ofNatCode (ρ' e)).evaln (ρ' s) (ρ' x) = some (ρ' y); dsimp only [ρ']
    rw [Function.update_of_ne hse.symm, Function.update_of_ne hey, Function.update_of_ne hex,
      Function.update_self, Function.update_of_ne hsx.symm, Function.update_of_ne hxy,
      Function.update_self, Function.update_of_ne hsy.symm, Function.update_self,
      Function.update_self]; exact hevaln
  · refine (hactRealizes_congr fun z hz ↦ ?_).mp (hφb n)
    have hze : z ≠ e := by rintro rfl; exact hef hz
    have hzs : z ≠ s := by rintro rfl; exact hsf hz
    by_cases hzy : z = y
    · subst hzy; simp [Function.update_of_ne hzs]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_of_ne hzs, Function.update_of_ne hzy]
      · simp [Function.update_of_ne hzs, Function.update_of_ne hzy, Function.update_of_ne hzx,
          Function.update_of_ne hze]
private def EnvReal (ρ : ℕ → ℕ) (env : KleeneFirst) : Prop :=
  ∀ x : ℕ, env • (numeral x : KleeneFirst) = Part.some (numeral (ρ x))
private lemma exists_natEqComb (x : ℕ) :
    ∃ e : KleeneFirst, ∀ y : ℕ,
      e • (numeral y : KleeneFirst) = Part.some (if y = x then trueComb else falseComb) := by
  have hc : Computable (fun y : ℕ ↦ cond (y == x) 0 1) :=
    Computable.cond (Primrec.beq.to_comp.comp Computable.id (Computable.const x))
      (Computable.const 0) (Computable.const 1)
  obtain ⟨r, hr⟩ := KleeneFirst.exists_realizer_natFun_iff_computable.mpr hc
  refine ⟨abst₁ (.app (.const isZeroComb) (.app (.const r) (.var 0))), fun y ↦
    Part.eq_some_iff.mpr (mem_papp_abst₁ ?_)⟩
  have hry := hr y; by_cases h : y = x <;> simp [h] at hry ⊢ <;> simp [hry]
private noncomputable def natEqComb (x : ℕ) : KleeneFirst := Classical.choose (exists_natEqComb x)
private lemma papp_natEqComb (x y : ℕ) :
    natEqComb x • (numeral y : KleeneFirst) = Part.some (if y = x then trueComb else falseComb) :=
  Classical.choose_spec (exists_natEqComb x) y
private noncomputable def updEnvTerm (x : ℕ) : PCATerm KleeneFirst 3 :=
  .app (.app (.app (.app (.const condComb) (.app (.const (natEqComb x)) (.var 2)))
    (.app (.const kComb) (.var 0))) (.var 1)) (.var 2)
private lemma envReal_upd {ρ : ℕ → ℕ} {env : KleeneFirst} (h : EnvReal ρ env) (x n : ℕ) :
    EnvReal (Function.update ρ x n) (abst₃App₂ (updEnvTerm x) (numeral n) env) := fun y ↦ by
  apply Part.eq_some_iff.mpr; apply mem_papp_abst₃App₂
  simp only [updEnvTerm, PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec_cons_two, pappPart_some_some, papp_natEqComb,
    papp_kComb, pappPart_papp_some, pappPart_papp₂_some]
  by_cases hyx : y = x
  · subst hyx; simp [papp₃_condComb_true]
  · simp [hyx, papp₃_condComb_false, h y]
private noncomputable def hactTermCode : HATerm → KleeneFirst
  | .var y => abst₁ (.app (.var 0) (.const (numeral y))) | .zero => kApp (numeral 0)
  | .succ t => abst₁ (.app (.const succComb) (.app (.const (hactTermCode t)) (.var 0)))
  | .add t₁ t₂ => abst₁ (.app (.app (.const addComb) (.app (.const (hactTermCode t₁)) (.var 0)))
      (.app (.const (hactTermCode t₂)) (.var 0)))
  | .mul t₁ t₂ => abst₁ (.app (.app (.const mulComb) (.app (.const (hactTermCode t₁)) (.var 0)))
      (.app (.const (hactTermCode t₂)) (.var 0)))
private lemma papp_hactTermCode {ρ : ℕ → ℕ} {env : KleeneFirst} (henv : EnvReal ρ env)
    (t : HATerm) : hactTermCode t • env = Part.some (numeral (t.eval ρ)) := match t with
  | .var y => Part.eq_some_iff.mpr (mem_papp_abst₁ (by simp [henv y]))
  | .zero => by simp [hactTermCode]
  | .succ t => Part.eq_some_iff.mpr (mem_papp_abst₁ (by simp [papp_hactTermCode henv t]; rfl))
  | .add t₁ t₂ => Part.eq_some_iff.mpr (mem_papp_abst₁
      (by simp [papp_hactTermCode henv t₁, papp_hactTermCode henv t₂,
        pappPart_papp_some, papp₂_addComb]))
  | .mul t₁ t₂ => Part.eq_some_iff.mpr (mem_papp_abst₁
      (by simp [papp_hactTermCode henv t₁, papp_hactTermCode henv t₂,
        pappPart_papp_some, papp₂_mulComb]))
private noncomputable def hactCtxProj (φ : HACTFormula) : List HACTFormula → KleeneFirst
  | [] => iElem
  | γ :: Γ => if φ = γ then fstComb
      else abst₁ (.app (.const (hactCtxProj φ Γ)) (.app (.const sndComb) (.var 0)))
private lemma hactCtxProj_sound {ρ : ℕ → ℕ} {Γ : List HACTFormula} {φ : HACTFormula}
    (hmem : φ ∈ Γ) {g : KleeneFirst} (hg : hactCtxRealizes ρ Γ g) :
    ∃ w ∈ hactCtxProj φ Γ • g, hactRealizes w ρ φ := by
  induction Γ generalizing g with
  | nil => exact False.elim (List.not_mem_nil hmem)
  | cons γ Γ ih =>
    rcases hg with ⟨r, g', rfl, hr, hg'⟩
    by_cases hφγ : φ = γ
    · subst hφγ; exact ⟨r, by simp [hactCtxProj], hr⟩
    · obtain ⟨w, hw, hwφ⟩ := ih ((List.mem_cons.mp hmem).resolve_left hφγ) hg'
      refine ⟨w, ?_, hwφ⟩; simp only [hactCtxProj, hφγ, ↓reduceIte]
      exact mem_papp_abst₁ (by simp [Part.eq_some_iff.mpr hw])
private lemma hactCtxRealizes_congr {ρ₁ ρ₂ : ℕ → ℕ} {Γ : List HACTFormula} {g : KleeneFirst}
    (h : ∀ γ ∈ Γ, ∀ x, γ.HasFreeVar x → ρ₁ x = ρ₂ x) (hg : hactCtxRealizes ρ₁ Γ g) :
    hactCtxRealizes ρ₂ Γ g := by
  induction Γ generalizing g with
  | nil => trivial
  | cons γ Γ ih =>
    rcases hg with ⟨r, g', rfl, hr, hg'⟩
    exact ⟨r, g', rfl, (hactRealizes_congr (h γ List.mem_cons_self)).mp hr,
      ih (fun δ hδ ↦ h δ (List.mem_cons_of_mem γ hδ)) hg'⟩
private noncomputable def hactLetApp₂ (e₀ : KleeneFirst) (t : PCATerm KleeneFirst 3) :
    KleeneFirst := abst₂ (.app (.app (.app (.const (abst₃ t)) (.var 0)) (.var 1))
  (.app (.app (.const e₀) (.var 0)) (.var 1)))
private lemma mem_papp₂_hactLetApp₂ {e₀ env g u w : KleeneFirst} {t : PCATerm KleeneFirst 3}
    (h₀ : u ∈ papp₂ e₀ env g) (hw : w ∈ t.eval ![env, g, u]) :
    w ∈ papp₂ (hactLetApp₂ e₀ t) env g := by
  rcases mem_papp₂_iff.mp h₀ with ⟨v₀, hv₀, hu⟩; apply mem_papp₂_abst₂
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, pappPart_some_some, Part.eq_some_iff.mpr hv₀, Part.eq_some_iff.mpr hu,
    pappPart_papp_some, papp₂_abst₃]
  exact mem_papp_abst₃App₂ hw
private noncomputable def hactBinApp₂ (op e₁ e₂ : KleeneFirst) : KleeneFirst :=
  hactLetApp₂ e₁ (.app (.app (.const op) (.var 2)) (.app (.app (.const e₂) (.var 0)) (.var 1)))
private lemma mem_papp₂_hactBinApp₂ {op e₁ e₂ env g w₁ w₂ w : KleeneFirst}
    (h₁ : w₁ ∈ papp₂ e₁ env g) (h₂ : w₂ ∈ papp₂ e₂ env g) (hw : w ∈ papp₂ op w₁ w₂) :
    w ∈ papp₂ (hactBinApp₂ op e₁ e₂) env g := by
  rcases mem_papp₂_iff.mp h₂ with ⟨u₂, hu₂, hw₂⟩
  exact mem_papp₂_hactLetApp₂ h₁ (by simp [vec_cons_two, Part.eq_some_iff.mpr hu₂,
    Part.eq_some_iff.mpr hw₂, pappPart_papp_some, Part.eq_some_iff.mpr hw])
private lemma hactConstSound {Γ : List HACTFormula} {φ : HACTFormula} (c : KleeneFirst)
    (hc : ∀ ρ : ℕ → ℕ, hactRealizes c ρ φ) :
    ∃ e : KleeneFirst, ∀ (ρ : ℕ → ℕ) (env g : KleeneFirst), EnvReal ρ env →
      hactCtxRealizes ρ Γ g → ∃ w ∈ papp₂ e env g, hactRealizes w ρ φ :=
  ⟨abst₂ (.const c), fun ρ _ _ _ _ ↦ ⟨c, mem_papp₂_abst₂ (by simp), hc ρ⟩⟩
private noncomputable def hactOrBranch (e : KleeneFirst) : PCATerm KleeneFirst 3 :=
  .app (.app (.const e) (.var 0)) (.app (.app (.const pairComb) (.var 2)) (.var 1))
private noncomputable def hactOrDisp (e₂ e₃ : KleeneFirst) : PCATerm KleeneFirst 3 :=
  .app (.app (.app (.app (.const condComb) (.app (.const fstComb) (.var 2)))
    (.app (.app (.const (abst₃ (hactOrBranch e₂))) (.var 0)) (.var 1)))
    (.app (.app (.const (abst₃ (hactOrBranch e₃))) (.var 0)) (.var 1)))
    (.app (.const sndComb) (.var 2))
private lemma mem_hactOrDisp (b : Bool) {e₂ e₃ env g a u : KleeneFirst}
    (hu : u ∈ papp₂ (cond b e₂ e₃) env (pair a g)) :
    u ∈ (hactOrDisp e₂ e₃).eval ![env, g, pair (cond b trueComb falseComb) a] := by
  have h1 : ∀ (c : KleeneFirst) (v : KleeneFirst), v ∈ c • env → u ∈ v • pair a g →
      u ∈ abst₃App₂ (hactOrBranch c) env g • a := fun c v hv huv ↦
    mem_papp_abst₃App₂ (by simp [hactOrBranch, vec_cons_two, pappPart_papp_some,
      Part.eq_some_iff.mpr hv, Part.eq_some_iff.mpr huv])
  cases b <;> rcases mem_papp₂_iff.mp hu with ⟨v, hv, huv⟩ <;>
    simpa [hactOrDisp, vec_cons_two, pappPart_papp_some, pappPart_papp₂_some] using h1 _ v hv huv
private lemma haPlusCT₀_realizes_aux {Γ : List HACTFormula} {φ : HACTFormula} (h : HAPlusCT₀ Γ φ) :
    ∃ e : KleeneFirst, ∀ (ρ : ℕ → ℕ) (env g : KleeneFirst), EnvReal ρ env →
      hactCtxRealizes ρ Γ g → ∃ w ∈ papp₂ e env g, hactRealizes w ρ φ := by
  induction h with
  | @ax Γ φ hmem => exact ⟨abst₂ (.app (.const (hactCtxProj φ Γ)) (.var 1)), fun ρ _ g _ hg ↦
      let ⟨w, hw, hwφ⟩ := hactCtxProj_sound hmem hg
      ⟨w, mem_papp₂_abst₂ (by simp [Part.eq_some_iff.mpr hw]), hwφ⟩⟩
  | botE _ ih => exact let ⟨e₁, he₁⟩ := ih
      ⟨e₁, fun ρ env g henv hg ↦ False.elim (he₁ ρ env g henv hg).choose_spec.2⟩
  | andI _ _ i₁ i₂ => exact let ⟨e₁, he₁⟩ := i₁; let ⟨e₂, he₂⟩ := i₂
      ⟨hactBinApp₂ pairComb e₁ e₂, fun ρ env g henv hg ↦
        let ⟨w₁, hw₁, hr₁⟩ := he₁ ρ env g henv hg; let ⟨w₂, hw₂, hr₂⟩ := he₂ ρ env g henv hg
        ⟨pair w₁ w₂, mem_papp₂_hactBinApp₂ hw₁ hw₂ (by simp), ⟨w₁, w₂, rfl, hr₁, hr₂⟩⟩⟩
  | andEL _ ih => exact let ⟨e₁, he₁⟩ := ih
      ⟨hactLetApp₂ e₁ (.app (.const fstComb) (.var 2)), fun ρ env g henv hg ↦
        let ⟨_, hw, a, _, h, ha, _⟩ := he₁ ρ env g henv hg
        ⟨a, mem_papp₂_hactLetApp₂ (h ▸ hw) (by simp [vec_cons_two]), ha⟩⟩
  | andER _ ih => exact let ⟨e₁, he₁⟩ := ih
      ⟨hactLetApp₂ e₁ (.app (.const sndComb) (.var 2)), fun ρ env g henv hg ↦
        let ⟨_, hw, _, b, h, _, hb⟩ := he₁ ρ env g henv hg
        ⟨b, mem_papp₂_hactLetApp₂ (h ▸ hw) (by simp [vec_cons_two]), hb⟩⟩
  | orIL _ ih => exact let ⟨e₁, he₁⟩ := ih
      ⟨hactLetApp₂ e₁ (.app (.app (.const pairComb) (.const trueComb)) (.var 2)),
        fun ρ env g henv hg ↦ let ⟨a, ha, hr⟩ := he₁ ρ env g henv hg
          ⟨pair trueComb a, mem_papp₂_hactLetApp₂ ha (by simp [vec_cons_two, pappPart_papp_some]),
            .inl ⟨a, rfl, hr⟩⟩⟩
  | orIR _ ih => exact let ⟨e₁, he₁⟩ := ih
      ⟨hactLetApp₂ e₁ (.app (.app (.const pairComb) (.const falseComb)) (.var 2)),
        fun ρ env g henv hg ↦ let ⟨b, hb, hr⟩ := he₁ ρ env g henv hg
          ⟨pair falseComb b, mem_papp₂_hactLetApp₂ hb (by simp [vec_cons_two, pappPart_papp_some]),
            .inr ⟨b, rfl, hr⟩⟩⟩
  | orE _ _ _ i₁ i₂ i₃ =>
    obtain ⟨e₁, he₁⟩ := i₁; obtain ⟨e₂, he₂⟩ := i₂; obtain ⟨e₃, he₃⟩ := i₃
    refine ⟨hactLetApp₂ e₁ (hactOrDisp e₂ e₃), fun ρ env g henv hg ↦ ?_⟩
    obtain ⟨_, hw, ⟨a, rfl, ha⟩ | ⟨b, rfl, hb⟩⟩ := he₁ ρ env g henv hg
    · obtain ⟨u, hu, huχ⟩ := he₂ ρ env (pair a g) henv ⟨a, g, rfl, ha, hg⟩
      exact ⟨u, mem_papp₂_hactLetApp₂ hw (mem_hactOrDisp true hu), huχ⟩
    · obtain ⟨u, hu, huχ⟩ := he₃ ρ env (pair b g) henv ⟨b, g, rfl, hb, hg⟩
      exact ⟨u, mem_papp₂_hactLetApp₂ hw (mem_hactOrDisp false hu), huχ⟩
  | impI _ ih => obtain ⟨e₁, he₁⟩ := ih; let body := hactOrBranch e₁
                 exact ⟨abst₃ body, fun ρ env g henv hg ↦
      ⟨abst₃App₂ body env g, papp₂_abst₃ body env g ▸ Part.mem_some _,
        fun a ha ↦ let ⟨w, hw, hwψ⟩ := he₁ ρ env (pair a g) henv ⟨a, g, rfl, ha, hg⟩
          let ⟨v, hv, hvw⟩ := mem_papp₂_iff.mp hw
          ⟨w, mem_papp_abst₃App₂ (by simp [body, hactOrBranch, vec_cons_two, pappPart_papp_some,
            Part.eq_some_iff.mpr hv, Part.eq_some_iff.mpr hvw]), hwψ⟩⟩⟩
  | impE _ _ i₁ i₂ => obtain ⟨e₁, he₁⟩ := i₁; obtain ⟨e₂, he₂⟩ := i₂
                      exact ⟨hactLetApp₂ e₁ (.app (.var 2)
      (.app (.app (.const e₂) (.var 0)) (.var 1))), fun ρ env g henv hg ↦ by
        obtain ⟨_, hf, hfi⟩ := he₁ ρ env g henv hg; obtain ⟨_, ha, haφ⟩ := he₂ ρ env g henv hg
        obtain ⟨w, hw, hwψ⟩ := hfi _ haφ; rcases mem_papp₂_iff.mp ha with ⟨v, hv, hva⟩
        exact ⟨w, mem_papp₂_hactLetApp₂ hf (by simp [vec_cons_two, Part.eq_some_iff.mpr hv,
          Part.eq_some_iff.mpr hva, Part.eq_some_iff.mpr hw]), hwψ⟩⟩
  | @allI Γ x φ _ hΓx ih => obtain ⟨e₁, he₁⟩ := ih
                            let body : PCATerm KleeneFirst 3 := .app (.app (.const e₁)
      (.app (.app (.const (abst₃ (updEnvTerm x))) (.var 2)) (.var 0))) (.var 1)
                            exact ⟨abst₃ body, fun ρ env g henv hg ↦
      ⟨abst₃App₂ body env g, papp₂_abst₃ body env g ▸ Part.mem_some _, fun n ↦ by
        obtain ⟨w, hw, hwφ⟩ := he₁ (Function.update ρ x n)
          (abst₃App₂ (updEnvTerm x) (numeral n) env) g (envReal_upd henv x n)
          (hactCtxRealizes_congr (fun γ hγ y hy ↦
            (Function.update_of_ne (by rintro rfl; exact hΓx γ hγ hy) n ρ).symm) hg)
        rcases mem_papp₂_iff.mp hw with ⟨v, hv, hvw⟩
        exact ⟨w, mem_papp_abst₃App₂ (by simp [body, vec_cons_two, Part.eq_some_iff.mpr hv,
          Part.eq_some_iff.mpr hvw]), hwφ⟩⟩⟩
  | @allE Γ x φ t _ hf ih => obtain ⟨e₁, he₁⟩ := ih
                             exact ⟨hactLetApp₂ e₁ (.app (.var 2)
      (.app (.const (hactTermCode t)) (.var 0))), fun ρ env g henv hg ↦ by
        obtain ⟨_, hf₁, hfall⟩ := he₁ ρ env g henv hg; obtain ⟨w, hw, hwφ⟩ := hfall (t.eval ρ)
        exact ⟨w, mem_papp₂_hactLetApp₂ hf₁ (by simp [vec_cons_two, papp_hactTermCode henv t,
          Part.eq_some_iff.mpr hw]), (hactRealizes_subst hf).mpr hwφ⟩⟩
  | @exI Γ x φ t hf _ ih => obtain ⟨e₁, he₁⟩ := ih
                            exact ⟨hactLetApp₂ e₁ (.app (.app (.const pairComb)
      (.app (.const (hactTermCode t)) (.var 0))) (.var 2)), fun ρ env g henv hg ↦ by
        obtain ⟨w, hw, hwφ⟩ := he₁ ρ env g henv hg
        exact ⟨pair (numeral (t.eval ρ)) w, mem_papp₂_hactLetApp₂ hw
          (by simp [vec_cons_two, papp_hactTermCode henv t, pappPart_papp_some]),
          t.eval ρ, w, rfl, (hactRealizes_subst hf).mp hwφ⟩⟩
  | @exE Γ x φ ψ _ _ hψx hΓx i₁ i₂ => obtain ⟨e₁, he₁⟩ := i₁; obtain ⟨e₂, he₂⟩ := i₂
                                      exact ⟨hactLetApp₂ e₁ (.app (.app (.const e₂)
      (.app (.app (.const (abst₃ (updEnvTerm x))) (.app (.const fstComb) (.var 2))) (.var 0)))
      (.app (.app (.const pairComb) (.app (.const sndComb) (.var 2))) (.var 1))),
      fun ρ env g henv hg ↦ by
        obtain ⟨_, hw, n, b, rfl, hb⟩ := he₁ ρ env g henv hg
        obtain ⟨u, hu, huψ⟩ := he₂ (Function.update ρ x n)
          (abst₃App₂ (updEnvTerm x) (numeral n) env) (pair b g) (envReal_upd henv x n)
          ⟨b, g, rfl, hb, hactCtxRealizes_congr (fun γ hγ y hy ↦
            (Function.update_of_ne (by rintro rfl; exact hΓx γ hγ hy) n ρ).symm) hg⟩
        rcases mem_papp₂_iff.mp hu with ⟨v, hv, huv⟩
        exact ⟨u, mem_papp₂_hactLetApp₂ hw (by simp [vec_cons_two, pappPart_papp_some,
          Part.eq_some_iff.mpr hv, Part.eq_some_iff.mpr huv]), (hactRealizes_congr fun y hy ↦
            Function.update_of_ne (by rintro rfl; exact hψx hy) n ρ).mp huψ⟩⟩
  | eqSubst _ h₁ h₂ _ i₁ i₂ => obtain ⟨e₁, he₁⟩ := i₁; obtain ⟨e₂, he₂⟩ := i₂
                               exact ⟨e₂, fun ρ env g henv hg ↦ by
      obtain ⟨_, _, heq⟩ := he₁ ρ env g henv hg; obtain ⟨w, hw, hw₁⟩ := he₂ ρ env g henv hg
      exact ⟨w, hw, (hactRealizes_subst h₂).mpr (heq ▸ (hactRealizes_subst h₁).mp hw₁)⟩⟩
  | eqRefl => exact hactConstSound iElem fun _ ↦ rfl
  | paZeroNeSucc => exact hactConstSound iElem fun _ _ h ↦ False.elim (Nat.zero_ne_add_one _ h)
  | paSuccInj => exact hactConstSound iElem fun _ a h ↦ ⟨a, by simp, Nat.succ.inj h⟩
  | paAddZero => exact hactConstSound iElem fun _ ↦ Nat.add_zero _
  | paAddSucc => exact hactConstSound iElem fun _ ↦ Nat.add_succ _ _
  | paMulZero => exact hactConstSound iElem fun _ ↦ Nat.mul_zero _
  | paMulSucc => exact hactConstSound iElem fun _ ↦ Nat.mul_succ _ _
  | @paInd Γ x φ _ _ i₀ is =>
    obtain ⟨e₀, he₀⟩ := i₀; obtain ⟨e₁, he₁⟩ := is
    refine ⟨hactBinApp₂ recComb e₀ e₁, fun ρ env g henv hg ↦ ?_⟩
    obtain ⟨w₀, hw₀, hr₀⟩ := he₀ ρ env g henv hg; obtain ⟨w₁, hw₁, hr₁⟩ := he₁ ρ env g henv hg
    refine ⟨recElem w₀ w₁,
      mem_papp₂_hactBinApp₂ hw₀ hw₁ (papp₂_recComb w₀ w₁ ▸ Part.mem_some _), fun n ↦ ?_⟩
    induction n with
    | zero => exact ⟨w₀, papp_recElem_zero w₀ w₁ ▸ Part.mem_some _, (hactRealizes_subst
        (HACTFormula.isFreeFor_of_closed_term (s := .zero) (fun _ h ↦ h) φ)).mp hr₀⟩
    | succ k ihk =>
      obtain ⟨u, hu, huφ⟩ := ihk; obtain ⟨f, hf, hfi⟩ := hr₁ k; obtain ⟨v, hv, hvφ⟩ := hfi u huφ
      have hsub := (hactRealizes_subst (HACTFormula.isFreeFor_succ_var x φ)).mp hvφ
      rw [hatEval_succ_var, Function.update_self, Function.update_idem] at hsub
      exact ⟨v, mem_papp_recElem_succ k hu (mem_papp₂_iff.mpr ⟨f, hf, hv⟩), hsub⟩
  | ct₀ hxy hex hey hsx hsy hse hef hsf =>
    exact hactConstSound ct₀RealizerComb
      fun _ ↦ ct₀RealizerComb_sound hxy hex hey hsx hsy hse hef hsf
public section
/-- Context Kleene realizability soundness for full first-order `HA + CT₀` in `KleeneFirst`. -/
theorem haPlusCT₀_ctx_realizes_sound {Γ : List HACTFormula} {φ : HACTFormula}
    (h : HAPlusCT₀ Γ φ) (hΓ : ∀ γ ∈ Γ, γ.IsClosed) (hφ : φ.IsClosed) :
    ∃ c : KleeneFirst, ∀ (ρ : ℕ → ℕ) (g : KleeneFirst), hactCtxRealizes ρ Γ g →
      ∃ w ∈ c • g, hactRealizes w ρ φ := by
  obtain ⟨e, he⟩ := haPlusCT₀_realizes_aux h
  refine ⟨abst₁ (.app (.app (.const e) (.const (kApp (numeral 0)))) (.var 0)), fun ρ g hg ↦ ?_⟩
  have henv0 : EnvReal (fun _ ↦ 0) (kApp (numeral 0)) := fun _ ↦ by simp
  obtain ⟨w, hw, hwφ⟩ := he (fun _ ↦ 0) (kApp (numeral 0)) g henv0
    (hactCtxRealizes_congr (fun γ hγ x hx ↦ False.elim (hΓ γ hγ x hx)) hg)
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hwu⟩
  exact ⟨w, mem_papp_abst₁ (by simp [Part.eq_some_iff.mpr hu, Part.eq_some_iff.mpr hwu]),
    (hactRealizes_congr fun x hx ↦ False.elim (hφ x hx)).mp hwφ⟩
/-- Kleene realizability soundness for closed theorems of full first-order `HA + CT₀`. -/
theorem haPlusCT₀_realizes_sound {φ : HACTFormula} (h : HAPlusCT₀ [] φ) (hcl : φ.IsClosed) :
    ∃ e : KleeneFirst, ∀ ρ : ℕ → ℕ, hactRealizes e ρ φ := by
  obtain ⟨c, hc⟩ := haPlusCT₀_ctx_realizes_sound h (fun _ hm ↦ False.elim (List.not_mem_nil hm)) hcl
  obtain ⟨w₀, hw₀, _⟩ := hc (fun _ ↦ 0) iElem trivial
  exact ⟨w₀, fun ρ ↦ let ⟨w, hw, hwφ⟩ := hc ρ iElem trivial; (Part.mem_unique hw hw₀) ▸ hwφ⟩
/-- Consistency of `HA + CT₀`. -/ theorem ha_plus_ct0_consistent : ¬ HAPlusCT₀ [] .bot := fun h ↦
  (haPlusCT₀_realizes_sound h (fun _ hx ↦ hx)).elim fun _ he ↦ he (fun _ ↦ 0)
/-- General consistency of `HA` with Kleene-realizable closed axioms. -/
theorem ha_plus_realizable_consistent {Γ : List HAFormula}
    (hΓ : ∀ γ ∈ Γ, γ.IsClosed ∧ ∃ e : KleeneFirst, ∀ ρ : ℕ → ℕ, kleeneRealizes e ρ γ) :
    ¬ HAProvable Γ .bot := fun hp ↦ by
  obtain ⟨c, hc⟩ := kleeneRealizes_heytingArithmetic_ctx_sound (A := KleeneFirst) hp []
    (fun γ hγ x hx ↦ False.elim ((hΓ γ hγ).1 x hx)) (fun _ hf ↦ False.elim hf)
  have hctx : ∃ g : KleeneFirst, ctxRealizes (fun _ ↦ 0) Γ g := by
    clear hp hc c; induction Γ with
    | nil => exact ⟨iElem, trivial⟩
    | cons γ Γ ih =>
      obtain ⟨e, he⟩ := (hΓ γ List.mem_cons_self).2
      obtain ⟨g, hg⟩ := ih fun δ hδ ↦ hΓ δ (List.mem_cons_of_mem γ hδ)
      exact ⟨pair e g, e, g, rfl, he (fun _ ↦ 0), hg⟩
  obtain ⟨g, hg⟩ := hctx; exact (hc (fun _ ↦ 0) g hg).choose_spec.2
/-- Realizability in `KleeneFirst` of `∀ n : ℕ, P n ∨ ¬ P n`. -/
def RealizesAllLEM (e : KleeneFirst) (P : ℕ → Prop) : Prop :=
  ∀ n : ℕ, ∃ w ∈ e • (numeral n : KleeneFirst),
    (∃ a : KleeneFirst, w = pair trueComb a ∧ P n) ∨
      (∃ b : KleeneFirst, w = pair falseComb b ∧ ¬ P n)
/-- Exact characterization of realizable excluded middle in `KleeneFirst`:
`∀ n : ℕ, P n ∨ ¬ P n` is Kleene-realized iff `P` is a computable predicate on `ℕ`. -/
theorem exists_realizesAllLEM_iff_computablePred (P : ℕ → Prop) :
    (∃ e : KleeneFirst, RealizesAllLEM e P) ↔ ComputablePred P := by
  classical
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun hP ↦ ?_⟩
  · let g : ℕ → ℕ := fun n ↦ if P n then 0 else 1
    let r : KleeneFirst := abst₁ (.app (.app (.app (.const fstComb) (.app (.const e) (.var 0)))
      (.const (numeral 0))) (.const (numeral 1)))
    have hr : ∀ n : ℕ, r • (numeral n : KleeneFirst) = Part.some (numeral (g n)) := fun n ↦ by
      obtain ⟨w, hw, ⟨a, rfl, hp⟩ | ⟨b, rfl, hnp⟩⟩ := he n <;> apply Part.eq_some_iff.mpr <;>
        apply mem_papp_abst₁ <;> simp [Part.eq_some_iff.mpr hw, g, *]
    have hdec : (fun n : ℕ ↦ decide (P n)) = fun n ↦ (g n == 0) := by
      funext n; by_cases hp : P n <;> simp [g, hp]
    refine Computable.computablePred (p := P) (hdec ▸ Primrec.beq.to_comp.comp
      (KleeneFirst.exists_realizer_natFun_iff_computable.mp ⟨r, hr⟩) (Computable.const 0))
  · obtain ⟨r, hr⟩ := KleeneFirst.exists_realizer_natFun_iff_computable.mpr
      (Computable.cond ((computablePred_iff_computable_decide (p := P)).mp hP)
        (Computable.const 0) (Computable.const 1))
    refine ⟨abst₁ (.app (.app (.app (.const isZeroComb) (.app (.const r) (.var 0)))
      (.const (pair trueComb iElem))) (.const (pair falseComb iElem))), fun n ↦ ?_⟩
    by_cases hp : P n
    · exact ⟨pair trueComb iElem, mem_papp_abst₁ (by simp [hr n, hp]), .inl ⟨iElem, rfl, hp⟩⟩
    · exact ⟨pair falseComb iElem, mem_papp_abst₁ (by simp [hr n, hp]), .inr ⟨iElem, rfl, hp⟩⟩
/-- Undecidability of the code-indexed halting predicate on `ℕ`. -/
theorem not_computablePred_haltingAtZero :
    ¬ ComputablePred (fun n : ℕ ↦ ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom) := by
  classical
  intro h; have hdec := (computablePred_iff_computable_decide
    (p := fun n : ℕ ↦ ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom)).mp h
  have henc : Computable Nat.Partrec.Code.encodeCode := by
    rw [← Nat.Partrec.Code.encodeCode_eq]; exact Primrec.encode.to_comp
  have heq : (fun c : Nat.Partrec.Code ↦ decide (c.eval 0).Dom) =
      (fun n : ℕ ↦ decide ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom) ∘
        Nat.Partrec.Code.encodeCode := by funext c; simp [ofNatCode_encodeCode]
  exact ComputablePred.halting_problem 0
    (Computable.computablePred (p := fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom)
      (heq ▸ hdec.comp henc))
/-- Non-realizability of classical excluded middle for halting in `KleeneFirst`. -/
theorem kleeneFirst_not_realizes_lem_halting :
    ¬ ∃ e : KleeneFirst, RealizesAllLEM e (fun n ↦ ((Nat.Partrec.Code.ofNatCode n).eval 0).Dom) :=
  fun h ↦ not_computablePred_haltingAtZero ((exists_realizesAllLEM_iff_computablePred _).mp h)
/-- Closed syntactic `HACTFormula` expressing classical excluded middle for halting at `0`. -/
def lemHaltingFormula : HACTFormula :=
  let halts : HACTFormula := .ex 1 (.ex 2 (.kleeneT (.var 0) .zero (.var 1) (.var 2)))
  .all 0 (.or halts (.imp halts .bot))
/-- Closedness of `lemHaltingFormula`. -/ theorem lemHaltingFormula_isClosed :
    lemHaltingFormula.IsClosed := fun _ hz ↦ by
  simp only [lemHaltingFormula, HACTFormula.HasFreeVar] at hz; aesop
private lemma upd3_hact (e : KleeneFirst) (n s y : ℕ) :
    hactRealizes e (Function.update (Function.update (Function.update
      (fun _ : ℕ ↦ 0) 0 n) 1 s) 2 y) (.kleeneT (.var 0) .zero (.var 1) (.var 2)) ↔
      (Nat.Partrec.Code.ofNatCode n).evaln s 0 = some y := by simp [hactRealizes]
/-- Strict constructivity of `KleeneFirst`: `lemHaltingFormula` has no Kleene realizer. -/
theorem kleeneFirst_not_realizes_lemHaltingFormula :
    ¬ ∃ e : KleeneFirst, ∀ ρ : ℕ → ℕ, hactRealizes e ρ lemHaltingFormula := by
  rintro ⟨e, he⟩; refine kleeneFirst_not_realizes_lem_halting ⟨e, fun n ↦ ?_⟩
  obtain ⟨_, hw, ⟨a, rfl, s, _, _, y, w, _, hT⟩ | ⟨b, rfl, hb⟩⟩ := he (fun _ ↦ 0) n
  · exact ⟨_, hw, .inl ⟨a, rfl, Part.dom_iff_mem.mpr
      ⟨y, Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr ((upd3_hact w n s y).mp hT))⟩⟩⟩
  · refine ⟨_, hw, .inr ⟨b, rfl, fun hdom ↦ ?_⟩⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    exact (hb _ ⟨s, pair (numeral y) iElem, rfl, y, iElem, rfl,
      (upd3_hact iElem n s y).mpr (Option.mem_def.mp hs)⟩).choose_spec.2
/-- Strict constructivity of `HA + CT₀`: classical excluded middle for halting is unprovable. -/
theorem ha_plus_ct0_not_provable_lem_halting : ¬ HAPlusCT₀ [] lemHaltingFormula := fun h ↦
  kleeneFirst_not_realizes_lemHaltingFormula (haPlusCT₀_realizes_sound h lemHaltingFormula_isClosed)
/-! ### 7. Unconditional Non-Vacuity and Sharpness Witnesses -/
/-- Non-vacuity and strict-partiality witness in `KleeneFirst`. -/
private theorem kleeneFirst_pca_witness : ∃ (A : Type) (_ : PartialCombinatoryAlgebra A),
    Nontrivial A ∧ (∃ x y : A, ¬ (x • y).Dom) ∧ (∀ x : A, (iElem : A) • x = Part.some x) :=
  ⟨KleeneFirst, inferInstance, inferInstance, KleeneFirst.exists_not_dom_papp, papp_iElem⟩
/-- Universe-polymorphic total PCA witness from `CombinatoryAlgebra`. -/
private theorem totalCA_pca_witness.{u} : ∃ (A : Type u) (inst : PartialCombinatoryAlgebra A),
    Nontrivial A ∧ ∀ x y : A, (@papp A inst x y).Dom :=
  ⟨Set (EngelerBasis PUnit.{u + 1}), @CombinatoryAlgebra.toPartialCombinatoryAlgebra
    (Set (EngelerBasis PUnit.{u + 1})) EngelerBasis.instCombinatoryAlgebraSet,
   ⟨⟨∅, Set.univ, Set.empty_ne_univ⟩⟩, fun _ _ ↦ Part.some_dom _⟩
/-- Universe-polymorphic Engeler graph-model PCA witness. -/
private theorem engeler_pca_witness.{u} {α : Type u} [Nonempty α] :
    Nontrivial (Set (EngelerBasis α)) ∧ (kElem : Set (EngelerBasis α)) ≠ sElem ∧
      ∀ X Y : Set (EngelerBasis α), X • Y = Part.some (EngelerBasis.appSet X Y) :=
  ⟨⟨⟨∅, Set.univ, Set.empty_ne_univ⟩⟩, EngelerBasis.kSet_ne_sSet, EngelerBasis.papp_set⟩
/-- Unconditional non-vacuity and sharpness witness for Heyting arithmetic realizability. -/
private theorem ha_realizability_nonvacuous :
    HAProvable [] (.ex 0 (.eq (.var 0) .zero)) ∧ ¬ HAProvable [] .bot ∧ ¬ HAPlusCT₀ [] .bot ∧
      (∃ e : KleeneFirst, ∀ ρ : ℕ → ℕ,
        kleeneRealizes e ρ (.imp (.eq .zero .zero) (.eq .zero .zero))) ∧
      (∀ ρ : ℕ → ℕ, ¬ ∃ e : KleeneFirst, kleeneRealizes e ρ .bot) ∧
      ¬ ∃ e : KleeneFirst, ∀ ρ : ℕ → ℕ, hactRealizes e ρ lemHaltingFormula :=
  ⟨.exI (t := .zero) trivial .eqRefl, heytingArithmetic_consistent, ha_plus_ct0_consistent,
   kleeneFirst_zero_eq_zero_realizer, kleeneFirst_not_realizes_bot,
   kleeneFirst_not_realizes_lemHaltingFormula⟩
end
end PaperLib.Logic.Realizability.Kleene
