module

public import PaperLib.ModelTheory.Stability.Categoricity.Defs
public import PaperLib.ModelTheory.LinearOrder.QuantifierElimination

import PaperLib.ModelTheory.Stability.Categoricity.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.ModelTheory.Skolem

/-!
# Relative Categoricity, the $P$-Part Theory, and Gaifman's Conjecture

This module develops the foundational model-theoretic infrastructure for theories $T$ with a
distinguished unary predicate symbol $P$ in a relational first-order language $\mathcal{L}$,
together with the definitions of relative categoricity, the Gaifman property ($P$-existence), and
the open conjecture attributed to Gaifman:

1. **The $P$-Part Substructure and Relativization**:
   `PaperLib.FirstOrder.Language.pCarrier` and `PaperLib.FirstOrder.Language.pSubstructure` define
   the subset and $\mathcal{L}$-substructure $M^P$ determined by $P(M)$ when $\mathcal{L}$ is
   relational. Syntactic relativization `PaperLib.FirstOrder.Language.BoundedFormula.relativizeP`
   (and `PaperLib.FirstOrder.Language.Sentence.relativizeP`) commutes with realization in $M^P$
   (`PaperLib.FirstOrder.Language.BoundedFormula.realize_relativizeP_iff`), showing that elementary
   substructures $S \preceq M$ restrict to elementary substructures $S^P \preceq M^P$.
2. **Infinite Predicates and the Relativized Theory $T^P$**:
   `PaperLib.FirstOrder.Language.Theory.PInfinite` formalizes that $P$ is infinite in models of
   $T$, and `PaperLib.FirstOrder.Language.Theory.pPartTheory` defines
   $T^P = \{ \sigma \mid T \models \sigma^P \}$. For a complete theory $T$ in which $P$ is
   infinite, $T^P$ is complete, inherits quantifier elimination from $T$, forces $P(x)$ universally
   in all its models, and has only infinite models.
3. **Relative Categoricity, the Gaifman Property, and Gaifman's Conjecture**:
   `PaperLib.FirstOrder.Language.Theory.IsRelativelyCategorical`,
   `PaperLib.FirstOrder.Language.Theory.IsRelativelyKappaCategorical`, and
   `PaperLib.FirstOrder.Language.Theory.IsRelativelyKappaKappaCategorical` formalize relative
   categoricity along $\mathcal{L}$-isomorphisms $M_1^P \simeq_{\mathcal{L}} M_2^P$, including
   universe-lift invariance and monotonicity.
   `PaperLib.FirstOrder.Language.Theory.HasGaifmanProperty` formalizes the Gaifman property
   ($P$-existence), `PaperLib.FirstOrder.Language.Theory.GaifmanConjecture` defines the open
   conjecture of Gaifman (1974) as a canonical `Prop` predicate with conditional corollaries, and
   explicit witnesses verify non-vacuity and sharpness.

## Main declarations

- `PaperLib.FirstOrder.Language.pCarrier`, `PaperLib.FirstOrder.Language.pSubstructure`,
  `PaperLib.FirstOrder.Language.pSubstructureEquivOfEquiv`.
- `PaperLib.FirstOrder.Language.BoundedFormula.relativizeP`,
  `PaperLib.FirstOrder.Language.Sentence.relativizeP`,
  `PaperLib.FirstOrder.Language.BoundedFormula.realize_relativizeP_iff`,
  `PaperLib.FirstOrder.Language.Sentence.realize_relativizeP_iff`,
  `PaperLib.FirstOrder.Language.ElementarySubstructure.pSubstructureMap`.
- `PaperLib.FirstOrder.Language.Theory.PInfinite`,
  `PaperLib.FirstOrder.Language.Theory.pPartTheory`,
  `PaperLib.FirstOrder.Language.Theory.PInfinite.model_pPartTheory`,
  `PaperLib.FirstOrder.Language.Theory.PInfinite.isComplete_pPartTheory`,
  `PaperLib.FirstOrder.Language.Theory.PInfinite.hasQuantifierElimination_pPartTheory`,
  `PaperLib.FirstOrder.Language.Theory.forall_relMap_of_model_pPartTheory`,
  `PaperLib.FirstOrder.Language.Theory.PInfinite.infinite_of_model_pPartTheory`.
- `PaperLib.FirstOrder.Language.Theory.IsRelativelyCategorical`,
  `PaperLib.FirstOrder.Language.Theory.IsRelativelyKappaCategorical`,
  `PaperLib.FirstOrder.Language.Theory.IsRelativelyKappaKappaCategorical`,
  `PaperLib.FirstOrder.Language.Theory.HasGaifmanProperty`,
  `PaperLib.FirstOrder.Language.Theory.GaifmanConjecture`.

## References

- H. Gaifman, *Operations on relational structures, functors and classes. I*, Proc. Sympos. Pure
  Math., Vol. XXV, Amer. Math. Soc., 1974, 21–39, `doi:10.1090/pspum/025/9940`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, `doi:10.1017/cbo9780511551574`,
  ISBN `978-0-521-30442-9`.
-/

public section

open Cardinal FirstOrder FirstOrder.Language

namespace PaperLib

namespace FirstOrder.Language

universe u v u' v' w w' w₁ w₂

section PPartAndRelativization

variable {L : Language.{u, v}}

/-- The unary predicate carrier `P(M) = {m : M | RelMap P ![m]}` of a unary relation symbol
`P : L.Relations 1` in an `L`-structure `M`. -/
@[expose] def pCarrier (P : L.Relations 1) (M : Type w) [L.Structure M] : Set M :=
  {m : M | Structure.RelMap P ![m]}

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.pCarrier`. -/
theorem pCarrier_def (P : L.Relations 1) (M : Type w) [L.Structure M] :
    pCarrier P M = {m : M | Structure.RelMap P ![m]} := (rfl)

/-- Membership characterization for `PaperLib.FirstOrder.Language.pCarrier`. -/
@[simp, grind =]
theorem mem_pCarrier {P : L.Relations 1} {M : Type w} [L.Structure M] {m : M} :
    m ∈ pCarrier P M ↔ Structure.RelMap P ![m] := Iff.rfl

/-- Strong homomorphisms preserve and reflect membership in `pCarrier P`. -/
theorem map_mem_pCarrier_iff {P : L.Relations 1} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [StrongHomClass L F M N]
    (f : F) (m : M) : f m ∈ pCarrier P N ↔ m ∈ pCarrier P M := by
  simp only [mem_pCarrier]
  have h := StrongHomClass.map_rel f P ![m]
  have heq : (f ∘ ![m] : Fin 1 → N) = ![f m] := by
    ext i; fin_cases i; rfl
  rwa [heq] at h

/-- When `L` is relational, the `P`-part `pCarrier P M` forms an `L`-substructure `M^P` of
`M`. -/
@[expose] def pSubstructure [L.IsRelational] (P : L.Relations 1) (M : Type w) [L.Structure M] :
    L.Substructure M where
  carrier := pCarrier P M
  fun_mem {_} f := isEmptyElim f

/-- The underlying set of `pSubstructure P M` is `pCarrier P M`. -/
@[simp, grind =]
theorem coe_pSubstructure [L.IsRelational] (P : L.Relations 1) (M : Type w) [L.Structure M] :
    (pSubstructure P M : Set M) = pCarrier P M := (rfl)

/-- Membership characterization for `pSubstructure P M`. -/
@[simp, grind =]
theorem mem_pSubstructure [L.IsRelational] {P : L.Relations 1} {M : Type w} [L.Structure M]
    {m : M} : m ∈ pSubstructure P M ↔ Structure.RelMap P ![m] := Iff.rfl

/-- An `L`-isomorphism `e : M ≃[L] N` induces an `L`-isomorphism between the `P`-parts
`pSubstructure P M ≃[L] pSubstructure P N`. -/
@[expose] def pSubstructureEquivOfEquiv [L.IsRelational] {P : L.Relations 1}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    pSubstructure P M ≃[L] pSubstructure P N where
  toFun x := ⟨e x.1, (map_mem_pCarrier_iff e x.1).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (map_mem_pCarrier_iff e.symm y.1).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} R x := StrongHomClass.map_rel e R (fun i ↦ (x i).1)

@[simp]
theorem pSubstructureEquivOfEquiv_apply [L.IsRelational] {P : L.Relations 1}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (x : pSubstructure P M) :
    ((pSubstructureEquivOfEquiv e x : pSubstructure P N) : N) = e x.1 := (rfl)

@[simp]
theorem pSubstructureEquivOfEquiv_symm_apply [L.IsRelational] {P : L.Relations 1}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (y : pSubstructure P N) :
    (((pSubstructureEquivOfEquiv e).symm y : pSubstructure P M) : M) = e.symm y.1 := (rfl)

/-- Syntactic relativization of a bounded `L`-formula `φ` to the unary predicate `P`: every
universal quantifier `∀ x, ψ` becomes `∀ x, P(x) → ψ^P`. -/
@[expose] def BoundedFormula.relativizeP (P : L.Relations 1) {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => .imp (BoundedFormula.relativizeP P φ) (BoundedFormula.relativizeP P ψ)
  | n, .all φ =>
      .all ((P.boundedFormula₁ (.var (.inr (Fin.last n)))).imp (BoundedFormula.relativizeP P φ))

/-- Syntactic relativization of an `L`-sentence `σ` to the unary predicate `P`. -/
@[expose] def Sentence.relativizeP (P : L.Relations 1) (σ : L.Sentence) : L.Sentence :=
  BoundedFormula.relativizeP P σ

@[simp] theorem BoundedFormula.relativizeP_falsum (P : L.Relations 1) {α : Type u'} {n : ℕ} :
    BoundedFormula.relativizeP P (.falsum : L.BoundedFormula α n) = .falsum := (rfl)

@[simp] theorem BoundedFormula.relativizeP_equal (P : L.Relations 1) {α : Type u'} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    BoundedFormula.relativizeP P (.equal t₁ t₂) = .equal t₁ t₂ := (rfl)

@[simp] theorem BoundedFormula.relativizeP_rel (P : L.Relations 1) {α : Type u'} {n k : ℕ}
    (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
    BoundedFormula.relativizeP P (.rel R ts) = .rel R ts := (rfl)

@[simp] theorem BoundedFormula.relativizeP_rel₁ (P R : L.Relations 1) {α : Type u'} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) :
    BoundedFormula.relativizeP P (R.boundedFormula₁ t) = R.boundedFormula₁ t := (rfl)

@[simp] theorem BoundedFormula.relativizeP_imp (P : L.Relations 1) {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) : BoundedFormula.relativizeP P (φ.imp ψ) =
      (BoundedFormula.relativizeP P φ).imp (BoundedFormula.relativizeP P ψ) := (rfl)

@[simp] theorem BoundedFormula.relativizeP_all (P : L.Relations 1) {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) : BoundedFormula.relativizeP P (.all φ) =
      .all ((P.boundedFormula₁ (.var (.inr (Fin.last n)))).imp
        (BoundedFormula.relativizeP P φ)) := (rfl)

@[simp] theorem BoundedFormula.relativizeP_not (P : L.Relations 1) {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    BoundedFormula.relativizeP P (∼φ) = ∼(BoundedFormula.relativizeP P φ) := (rfl)

@[simp] theorem BoundedFormula.relativizeP_top (P : L.Relations 1) {α : Type u'} {n : ℕ} :
    BoundedFormula.relativizeP P (⊤ : L.BoundedFormula α n) = ⊤ := (rfl)

@[simp] theorem BoundedFormula.relativizeP_inf (P : L.Relations 1) {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) : BoundedFormula.relativizeP P (φ ⊓ ψ) =
      (BoundedFormula.relativizeP P φ) ⊓ (BoundedFormula.relativizeP P ψ) := (rfl)

@[simp] theorem BoundedFormula.relativizeP_sup (P : L.Relations 1) {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) : BoundedFormula.relativizeP P (φ ⊔ ψ) =
      (BoundedFormula.relativizeP P φ) ⊔ (BoundedFormula.relativizeP P ψ) := (rfl)

@[simp] theorem BoundedFormula.relativizeP_iff (P : L.Relations 1) {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) : BoundedFormula.relativizeP P (φ.iff ψ) =
      (BoundedFormula.relativizeP P φ).iff (BoundedFormula.relativizeP P ψ) := (rfl)

/-- Quantifier-free bounded formulas are fixed by `BoundedFormula.relativizeP`. -/
theorem BoundedFormula.IsQF.relativizeP {P : L.Relations 1} {α : Type u'} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    BoundedFormula.relativizeP P φ = φ := by
  induction hφ with
  | falsum => rfl
  | of_isAtomic hA => cases hA <;> rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma term_realize_relational [L.IsRelational] {M : Type w} [L.Structure M]
    {α : Type u'} {n : ℕ} (S : L.Substructure M) (t : L.Term (α ⊕ Fin n))
    (v : α → S) (xs : Fin n → S) :
    t.realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs)) =
      ((t.realize (Sum.elim v xs) : S) : M) := by
  cases t with
  | var w => cases w <;> rfl
  | func f _ => exact isEmptyElim f

/-- Semantic equivalence of syntactic relativization: in any structure `M` for a relational language
`L`, `BoundedFormula.relativizeP P φ` evaluated in `M` on `P`-elements agrees with `φ` evaluated
in `pSubstructure P M`. -/
theorem BoundedFormula.realize_relativizeP_iff [L.IsRelational] (P : L.Relations 1)
    {M : Type w} [L.Structure M] {α : Type u'} {n : ℕ} (φ : L.BoundedFormula α n)
    (v : α → pSubstructure P M) (xs : Fin n → pSubstructure P M) :
    (BoundedFormula.relativizeP P φ).Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    dsimp [BoundedFormula.relativizeP, _root_.FirstOrder.Language.BoundedFormula.Realize]
    rw [term_realize_relational (pSubstructure P M) t₁ v xs,
      term_realize_relational (pSubstructure P M) t₂ v xs,
      Subtype.val_injective.eq_iff]
  | rel R ts =>
    dsimp [BoundedFormula.relativizeP, _root_.FirstOrder.Language.BoundedFormula.Realize]
    have hts : (fun i ↦ (ts i).realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs))) =
        fun i ↦ ((ts i).realize (Sum.elim v xs) : pSubstructure P M).1 :=
      funext fun i ↦ term_realize_relational (pSubstructure P M) (ts i) v xs
    rw [hts]
    rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [relativizeP_imp, _root_.FirstOrder.Language.BoundedFormula.realize_imp, ih₁, ih₂]
  | @all k θ ih =>
    simp only [relativizeP_all, _root_.FirstOrder.Language.BoundedFormula.realize_all,
      _root_.FirstOrder.Language.BoundedFormula.realize_imp,
      _root_.FirstOrder.Language.BoundedFormula.realize_rel₁, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last]
    constructor
    · intro h a
      have ha : Structure.RelMap P ![a.1] := a.2
      have h' := h a.1 ha
      have hsnoc : Fin.snoc (Subtype.val ∘ xs) a.1 = Subtype.val ∘ Fin.snoc xs a := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      rwa [hsnoc, ih] at h'
    · intro h m hm
      have h' := h ⟨m, hm⟩
      have hsnoc : Subtype.val ∘ Fin.snoc xs ⟨m, hm⟩ = Fin.snoc (Subtype.val ∘ xs) m := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      rwa [← hsnoc, ih]

/-- Formula specialization of `BoundedFormula.realize_relativizeP_iff`. -/
theorem Formula.realize_relativizeP_iff [L.IsRelational] (P : L.Relations 1)
    {M : Type w} [L.Structure M] {α : Type u'} (φ : L.Formula α)
    (v : α → pSubstructure P M) :
    _root_.FirstOrder.Language.Formula.Realize (BoundedFormula.relativizeP P φ)
        (Subtype.val ∘ v) ↔
      _root_.FirstOrder.Language.Formula.Realize φ v := by
  have h := BoundedFormula.realize_relativizeP_iff P φ v
    (default : Fin 0 → pSubstructure P M)
  simpa [_root_.FirstOrder.Language.Formula.Realize,
    Subsingleton.elim (Subtype.val ∘ (default : Fin 0 → pSubstructure P M)) default] using h

/-- Sentence specialization of `BoundedFormula.realize_relativizeP_iff`:
`M ⊨ Sentence.relativizeP P σ` if and only if `pSubstructure P M ⊨ σ`. -/
@[simp]
theorem Sentence.realize_relativizeP_iff [L.IsRelational] (P : L.Relations 1)
    {M : Type w} [L.Structure M] (σ : L.Sentence) :
    M ⊨ Sentence.relativizeP P σ ↔ pSubstructure P M ⊨ σ := by
  have h := BoundedFormula.realize_relativizeP_iff P σ
    (default : Empty → pSubstructure P M) (default : Fin 0 → pSubstructure P M)
  simpa [_root_.FirstOrder.Language.Sentence.Realize, Sentence.relativizeP,
    _root_.FirstOrder.Language.Formula.Realize,
    Subsingleton.elim (Subtype.val ∘ (default : Empty → pSubstructure P M)) default,
    Subsingleton.elim (Subtype.val ∘ (default : Fin 0 → pSubstructure P M)) default] using h

private lemma elementarySubstructure_relMap_p [L.IsRelational] (P : L.Relations 1)
    {M : Type w} [L.Structure M] (S : L.ElementarySubstructure M) (x : S)
    (hx : x ∈ pSubstructure P S) :
    x.1 ∈ pSubstructure P M := by
  simp only [mem_pSubstructure] at hx ⊢
  have hmap := (S.subtype.map_rel P ![x]).mpr hx
  have heq : (⇑S.subtype ∘ ![x] : Fin 1 → M) = ![x.1] := by
    ext i; fin_cases i; rfl
  rwa [heq] at hmap

/-- An elementary substructure `S ≼[L] M` induces an elementary embedding of `P`-parts
`S^P ↪ₑ[L] M^P`. -/
@[expose] def ElementarySubstructure.pSubstructureMap [L.IsRelational] (P : L.Relations 1)
    {M : Type w} [L.Structure M] (S : L.ElementarySubstructure M) :
    pSubstructure P S ↪ₑ[L] pSubstructure P M where
  toFun x := ⟨x.1.1, by
    have hmap := (S.subtype.map_rel P ![x.1]).mpr (mem_pSubstructure.mp x.2)
    have heq : (⇑S.subtype ∘ ![x.1] : Fin 1 → M) = ![x.1.1] := funext fun i ↦ by fin_cases i; rfl
    exact mem_pSubstructure.mpr (heq ▸ hmap)⟩
  map_formula' n φ x := by
    have hxmem : ∀ i : Fin n, (x i).1.1 ∈ pSubstructure P M := fun i ↦ by
      have hmap := (S.subtype.map_rel P ![(x i).1]).mpr (mem_pSubstructure.mp (x i).2)
      have heq : (⇑S.subtype ∘ ![(x i).1] : Fin 1 → M) = ![(x i).1.1] :=
        funext fun j ↦ by fin_cases j; rfl
      exact mem_pSubstructure.mpr (heq ▸ hmap)
    have h1 := Formula.realize_relativizeP_iff P φ x
    have h2 := Formula.realize_relativizeP_iff P φ (fun i ↦ ⟨(x i).1.1, hxmem i⟩)
    have hS := S.subtype.map_formula (BoundedFormula.relativizeP P φ) (fun i ↦ (x i).1)
    have hcoe : (⇑S.subtype ∘ fun i ↦ (x i).1) =
        (Subtype.val ∘ fun i : Fin n ↦ (⟨(x i).1.1, hxmem i⟩ : pSubstructure P M)) := rfl
    exact h2.symm.trans ((hcoe ▸ hS).trans h1)

@[simp]
theorem ElementarySubstructure.pSubstructureMap_apply [L.IsRelational] (P : L.Relations 1)
    {M : Type w} [L.Structure M] (S : L.ElementarySubstructure M) (x : pSubstructure P S) :
    ((ElementarySubstructure.pSubstructureMap P S x : pSubstructure P M) : M) = x.1.1 := (rfl)

end PPartAndRelativization

section PInfiniteAndPPartTheory

variable {L : Language.{u, v}}

namespace Theory

/-- A theory `T` asserts that a unary predicate `P` is infinite if for every `n : ℕ`, `T` models
the relativized cardinality sentence `Sentence.relativizeP P (Sentence.cardGe L n)`. -/
@[expose] def PInfinite (T : L.Theory) (P : L.Relations 1) : Prop :=
  ∀ n : ℕ, T ⊨ᵇ Sentence.relativizeP P (_root_.FirstOrder.Language.Sentence.cardGe L n)

/-- Definitional unfolding of `Theory.PInfinite`. -/
theorem pInfinite_def (T : L.Theory) (P : L.Relations 1) :
    PInfinite T P =
      (∀ n : ℕ, T ⊨ᵇ Sentence.relativizeP P (_root_.FirstOrder.Language.Sentence.cardGe L n)) :=
  (rfl)

/-- Characterization of `Theory.PInfinite`. -/
@[grind =]
theorem pInfinite_iff {T : L.Theory} {P : L.Relations 1} :
    PInfinite T P ↔
      ∀ n : ℕ, T ⊨ᵇ Sentence.relativizeP P (_root_.FirstOrder.Language.Sentence.cardGe L n) :=
  Iff.rfl

/-- If `PInfinite T P`, then `pCarrier P M` is infinite in every nonempty model `M ⊨ T`. -/
theorem PInfinite.infinite_pCarrier [L.IsRelational] {T : L.Theory} {P : L.Relations 1}
    (hP : PInfinite T P) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    Infinite (pCarrier P M) := by
  rw [_root_.Cardinal.infinite_iff]
  refine _root_.Cardinal.aleph0_le.mpr fun n ↦ ?_
  have hsent := (hP n).realize_sentence M
  rw [Sentence.realize_relativizeP_iff, _root_.FirstOrder.Language.Sentence.realize_cardGe] at hsent
  exact hsent

/-- If `PInfinite T P`, then `pCarrier P M` is nonempty in every nonempty model `M ⊨ T`. -/
theorem PInfinite.nonempty_pCarrier [L.IsRelational] {T : L.Theory} {P : L.Relations 1}
    (hP : PInfinite T P) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    Nonempty (pCarrier P M) :=
  let _ := hP.infinite_pCarrier M
  inferInstance

/-- If `PInfinite T P`, then `pSubstructure P M` is nonempty in every nonempty model `M ⊨ T`. -/
theorem PInfinite.nonempty_pSubstructure [L.IsRelational] {T : L.Theory} {P : L.Relations 1}
    (hP : PInfinite T P) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    Nonempty (pSubstructure P M) :=
  let ⟨x, hx⟩ := hP.nonempty_pCarrier M
  ⟨⟨x, mem_pSubstructure.mpr (mem_pCarrier.mp hx)⟩⟩

/-- Over a relational language, `PInfinite T P` holds if and only if `pCarrier P M` is infinite
in every nonempty model `M : Type (max u v)` of `T`. -/
theorem pInfinite_iff_forall_infinite [L.IsRelational] {T : L.Theory} {P : L.Relations 1} :
    PInfinite T P ↔
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T → Infinite (pCarrier P M) := by
  refine ⟨fun hP M _ _ _ ↦ hP.infinite_pCarrier M, fun hM n ↦ ?_⟩
  rw [_root_.FirstOrder.Language.Theory.models_sentence_iff]
  intro M
  have hinf := hM M M.is_model
  rw [Sentence.realize_relativizeP_iff, _root_.FirstOrder.Language.Sentence.realize_cardGe]
  exact (_root_.Cardinal.natCast_lt_aleph0.trans_le
    (_root_.Cardinal.aleph0_le_mk (pCarrier P M))).le

/-- The relativized theory `T^P = { σ : L.Sentence | T ⊨ᵇ Sentence.relativizeP P σ }`. -/
@[expose] def pPartTheory (T : L.Theory) (P : L.Relations 1) : L.Theory :=
  {σ : L.Sentence | T ⊨ᵇ Sentence.relativizeP P σ}

/-- Definitional unfolding of `Theory.pPartTheory`. -/
theorem pPartTheory_def (T : L.Theory) (P : L.Relations 1) :
    pPartTheory T P = {σ : L.Sentence | T ⊨ᵇ Sentence.relativizeP P σ} := (rfl)

/-- Membership characterization of `Theory.pPartTheory`. -/
@[simp, grind =]
theorem mem_pPartTheory_iff {T : L.Theory} {P : L.Relations 1} {σ : L.Sentence} :
    σ ∈ pPartTheory T P ↔ T ⊨ᵇ Sentence.relativizeP P σ := Iff.rfl

/-- For any nonempty model `M ⊨ T` (in a relational language), the substructure `M^P` models
`T^P = pPartTheory T P`. -/
theorem model_pPartTheory [L.IsRelational] {T : L.Theory} (P : L.Relations 1)
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    pSubstructure P M ⊨ pPartTheory T P :=
  ⟨fun σ hσ ↦ (Sentence.realize_relativizeP_iff P σ).mp
    ((mem_pPartTheory_iff.mp hσ).realize_sentence M)⟩

/-- If `T` is complete and `PInfinite T P`, then `pSubstructure P M ⊨ pPartTheory T P` for every
nonempty model `M ⊨ T`. -/
theorem PInfinite.model_pPartTheory [L.IsRelational] {T : L.Theory} {P : L.Relations 1}
    (_hP : PInfinite T P) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    pSubstructure P M ⊨ pPartTheory T P :=
  Theory.model_pPartTheory P M

/-- If `T` is complete and `PInfinite T P`, then `L.completeTheory (pSubstructure P M)` equals
`pPartTheory T P` for every nonempty model `M ⊨ T`. -/
theorem PInfinite.completeTheory_pSubstructure [L.IsRelational] {T : L.Theory} {P : L.Relations 1}
    (hT : T.IsComplete) (_hP : PInfinite T P) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    L.completeTheory (pSubstructure P M) = pPartTheory T P := by
  ext σ
  simp only [mem_completeTheory, mem_pPartTheory_iff, ← Sentence.realize_relativizeP_iff P σ]
  exact hT.realize_sentence_iff (Sentence.relativizeP P σ) M

/-- If `T` is complete and `PInfinite T P`, then `pPartTheory T P` is complete. -/
theorem PInfinite.isComplete_pPartTheory [L.IsRelational] {T : L.Theory} {P : L.Relations 1}
    (hT : T.IsComplete) (hP : PInfinite T P) :
    (pPartTheory T P).IsComplete := by
  obtain ⟨M⟩ := hT.1
  have _ : Nonempty (pSubstructure P M) := hP.nonempty_pSubstructure M
  have _ : pSubstructure P M ⊨ pPartTheory T P := hP.model_pPartTheory M
  refine ⟨_root_.FirstOrder.Language.Theory.Model.isSatisfiable (pSubstructure P M), fun σ ↦ ?_⟩
  rcases hT.2 (Sentence.relativizeP P σ) with hpos | hneg
  · exact Or.inl (_root_.FirstOrder.Language.Theory.models_sentence_of_mem hpos)
  · exact Or.inr (_root_.FirstOrder.Language.Theory.models_sentence_of_mem
      (by simpa [Sentence.relativizeP] using hneg))

/-- If `T` is complete, `T.HasQuantifierElimination`, and `PInfinite T P` (in a relational
language), then `pPartTheory T P` also admits quantifier elimination. -/
theorem PInfinite.hasQuantifierElimination_pPartTheory [L.IsRelational] {T : L.Theory}
    {P : L.Relations 1} (hT : T.IsComplete) (hQE : T.HasQuantifierElimination)
    (hP : PInfinite T P) :
    (pPartTheory T P).HasQuantifierElimination := by
  rw [_root_.FirstOrder.Language.Theory.hasQuantifierElimination_iff_fin]
  intro k n φ
  obtain ⟨ψ, hψQF, hIff⟩ := hQE.exists_isQF (BoundedFormula.relativizeP P φ)
  refine ⟨ψ, hψQF, ?_⟩
  obtain ⟨M⟩ := hT.1
  have _ : Nonempty (pSubstructure P M) := hP.nonempty_pSubstructure M
  have _ : pSubstructure P M ⊨ pPartTheory T P := hP.model_pPartTheory M
  have hcomplete : (pPartTheory T P).IsComplete := hP.isComplete_pPartTheory hT
  have hagree : ∀ (v : Fin k → pSubstructure P M) (xs : Fin n → pSubstructure P M),
      φ.Realize v xs ↔ ψ.Realize v xs := fun v xs ↦ by
    have hM := _root_.FirstOrder.Language.BoundedFormula.realize_iff.mp
      (hIff.realize_boundedFormula M (v := Subtype.val ∘ v) (xs := Subtype.val ∘ xs))
    have hφ := BoundedFormula.realize_relativizeP_iff P φ v xs
    have hψ := BoundedFormula.realize_relativizeP_iff P ψ v xs
    rw [BoundedFormula.IsQF.relativizeP hψQF] at hψ
    exact hφ.symm.trans (hM.trans hψ)
  intro N v xs
  have hN_equiv : (N : Type _) ≅[L] pSubstructure P M :=
    hcomplete.models_elementarily_equivalent N (pSubstructure P M)
  have hsent : pSubstructure P M ⊨
      (((φ.iff ψ).toFormula.relabel Sum.inr).iAlls (Fin k ⊕ Fin n)) := by
    simp only [_root_.FirstOrder.Language.Sentence.Realize, Sum.elim_comp_inr,
      _root_.FirstOrder.Language.Formula.realize_iAlls,
      _root_.FirstOrder.Language.Formula.realize_relabel,
      _root_.FirstOrder.Language.BoundedFormula.realize_toFormula,
      _root_.FirstOrder.Language.BoundedFormula.realize_iff]
    intro tup
    simpa [Sum.elim_comp_inl, Sum.elim_comp_inr] using hagree (tup ∘ Sum.inl) (tup ∘ Sum.inr)
  have hsentN := (hN_equiv.realize_sentence _).mpr hsent
  simp only [_root_.FirstOrder.Language.Sentence.Realize, Sum.elim_comp_inr,
    _root_.FirstOrder.Language.Formula.realize_iAlls,
    _root_.FirstOrder.Language.Formula.realize_relabel,
    _root_.FirstOrder.Language.BoundedFormula.realize_toFormula,
    _root_.FirstOrder.Language.BoundedFormula.realize_iff] at hsentN
  simpa [Sum.elim_comp_inl, Sum.elim_comp_inr] using hsentN (Sum.elim v xs)

/-- In every model `N` of `pPartTheory T P`, every element satisfies the unary predicate `P`. -/
theorem forall_relMap_of_model_pPartTheory {T : L.Theory} (P : L.Relations 1)
    {N : Type w} [L.Structure N] (hN : N ⊨ pPartTheory T P) (x : N) :
    Structure.RelMap P ![x] := by
  let σ : L.Sentence := (P.boundedFormula₁ (.var (.inr (Fin.last 0)))).all
  have hσ : σ ∈ pPartTheory T P := by
    rw [mem_pPartTheory_iff, _root_.FirstOrder.Language.Theory.models_sentence_iff]
    intro M
    simp only [σ, Sentence.relativizeP, BoundedFormula.relativizeP_all,
      BoundedFormula.relativizeP_rel₁, _root_.FirstOrder.Language.Sentence.Realize,
      _root_.FirstOrder.Language.Formula.Realize,
      _root_.FirstOrder.Language.BoundedFormula.realize_all,
      _root_.FirstOrder.Language.BoundedFormula.realize_imp,
      _root_.FirstOrder.Language.BoundedFormula.realize_rel₁, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last]
    intro _ hx; exact hx
  have hNσ := hN.realize_of_mem σ hσ
  simp only [σ, _root_.FirstOrder.Language.Sentence.Realize, Term.realize_var, Sum.elim_inr,
    _root_.FirstOrder.Language.Formula.Realize,
      _root_.FirstOrder.Language.BoundedFormula.realize_all,
    _root_.FirstOrder.Language.BoundedFormula.realize_rel₁, Fin.snoc_last] at hNσ
  exact hNσ x

/-- If `[L.IsRelational]` and `N ⊨ pPartTheory T P`, then `pSubstructure P N = ⊤`. -/
theorem pSubstructure_eq_top_of_model_pPartTheory [L.IsRelational] {T : L.Theory}
    (P : L.Relations 1) {N : Type w} [L.Structure N] (hN : N ⊨ pPartTheory T P) :
    pSubstructure P N = ⊤ := by
  ext x
  simp [forall_relMap_of_model_pPartTheory P hN x]

/-- Every model `N` of `pPartTheory T P` (when `PInfinite T P`) is infinite. -/
theorem PInfinite.infinite_of_model_pPartTheory {T : L.Theory} {P : L.Relations 1}
    (hP : PInfinite T P) {N : Type w} [L.Structure N] (hN : N ⊨ pPartTheory T P) :
    Infinite N := by
  rw [← L.model_infiniteTheory_iff]
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with ⟨n, rfl⟩
  exact hN.realize_of_mem _ (mem_pPartTheory_iff.mpr (hP n))

end Theory

end PInfiniteAndPPartTheory

section RelativeCategoricityAndGaifman

variable {L : Language.{u, v}} [L.IsRelational]

namespace Theory

/-- `T` is *relatively categorical* over `P` in universe `w` if whenever `M₁, M₂ : Type w` are
nonempty models of `T`, every `L`-isomorphism `M₁^P ≃[L] M₂^P` extends to an `L`-isomorphism
`M₁ ≃[L] M₂`. -/
@[expose] def IsRelativelyCategorical (T : L.Theory) (P : L.Relations 1) : Prop :=
  ∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
    [M₂ ⊨ T] (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
    ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1

/-- Definitional unfolding of `Theory.IsRelativelyCategorical`. -/
theorem isRelativelyCategorical_def (T : L.Theory) (P : L.Relations 1) :
    IsRelativelyCategorical.{u, v, w} T P =
      (∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
        [M₂ ⊨ T] (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
        ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1) := (rfl)

/-- Characterization of `Theory.IsRelativelyCategorical`. -/
@[grind =] theorem isRelativelyCategorical_iff {T : L.Theory} {P : L.Relations 1} :
    IsRelativelyCategorical.{u, v, w} T P ↔
      ∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
        [M₂ ⊨ T] (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
        ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1 := Iff.rfl

/-- `T` is *relatively `κ`-categorical* over `P` if every isomorphism `M₁^P ≃[L] M₂^P` between
nonempty models `M₁, M₂ : Type w` of `T` whose `P`-parts have cardinality `κ` lifts to an
isomorphism `M₁ ≃[L] M₂`. -/
@[expose] def IsRelativelyKappaCategorical (T : L.Theory) (P : L.Relations 1)
    (κ : _root_.Cardinal.{w}) : Prop :=
  ∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
    [M₂ ⊨ T], #(pCarrier P M₁) = κ → #(pCarrier P M₂) = κ →
    ∀ (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
    ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1

/-- Definitional unfolding of `Theory.IsRelativelyKappaCategorical`. -/
theorem isRelativelyKappaCategorical_def (T : L.Theory) (P : L.Relations 1)
    (κ : _root_.Cardinal.{w}) :
    IsRelativelyKappaCategorical T P κ =
      (∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
        [M₂ ⊨ T], #(pCarrier P M₁) = κ → #(pCarrier P M₂) = κ →
        ∀ (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
        ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1) := (rfl)

/-- Characterization of `Theory.IsRelativelyKappaCategorical`. -/
@[grind =] theorem isRelativelyKappaCategorical_iff {T : L.Theory} {P : L.Relations 1}
    {κ : _root_.Cardinal.{w}} : IsRelativelyKappaCategorical T P κ ↔
      ∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
        [M₂ ⊨ T], #(pCarrier P M₁) = κ → #(pCarrier P M₂) = κ →
        ∀ (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
        ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1 := Iff.rfl

/-- `T` is *relatively `(κ, κ)`-categorical* over `P` if every isomorphism `M₁^P ≃[L] M₂^P`
between models `M₁, M₂ : Type w` of `T` of cardinality `κ` whose `P`-parts also have cardinality
`κ` lifts to an isomorphism `M₁ ≃[L] M₂`. -/
@[expose] def IsRelativelyKappaKappaCategorical (T : L.Theory) (P : L.Relations 1)
    (κ : _root_.Cardinal.{w}) : Prop :=
  ∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
    [M₂ ⊨ T], #M₁ = κ → #M₂ = κ → #(pCarrier P M₁) = κ → #(pCarrier P M₂) = κ →
    ∀ (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
    ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1

/-- Definitional unfolding of `Theory.IsRelativelyKappaKappaCategorical`. -/
theorem isRelativelyKappaKappaCategorical_def (T : L.Theory) (P : L.Relations 1)
    (κ : _root_.Cardinal.{w}) : IsRelativelyKappaKappaCategorical T P κ =
      (∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
        [M₂ ⊨ T], #M₁ = κ → #M₂ = κ → #(pCarrier P M₁) = κ → #(pCarrier P M₂) = κ →
        ∀ (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
        ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1) := (rfl)

/-- Characterization of `Theory.IsRelativelyKappaKappaCategorical`. -/
@[grind =] theorem isRelativelyKappaKappaCategorical_iff {T : L.Theory} {P : L.Relations 1}
    {κ : _root_.Cardinal.{w}} : IsRelativelyKappaKappaCategorical T P κ ↔
      ∀ (M₁ M₂ : Type w) [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T]
        [M₂ ⊨ T], #M₁ = κ → #M₂ = κ → #(pCarrier P M₁) = κ → #(pCarrier P M₂) = κ →
        ∀ (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂),
        ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1 := Iff.rfl

/-- `T` has the *Gaifman property* (`P`-existence) in universe `w` if every nonempty model
`N : Type w` of `T^P` is isomorphic to `M^P` for some nonempty model `M : Type w` of `T`. -/
@[expose] def HasGaifmanProperty (T : L.Theory) (P : L.Relations 1) : Prop :=
  ∀ (N : Type w) [L.Structure N] [Nonempty N], N ⊨ pPartTheory T P →
    ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M),
      M ⊨ T ∧ Nonempty (pSubstructure P M ≃[L] N)

/-- Definitional unfolding of `Theory.HasGaifmanProperty`. -/
theorem hasGaifmanProperty_def (T : L.Theory) (P : L.Relations 1) :
    HasGaifmanProperty.{u, v, w} T P =
      (∀ (N : Type w) [L.Structure N] [Nonempty N], N ⊨ pPartTheory T P →
        ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M),
          M ⊨ T ∧ Nonempty (pSubstructure P M ≃[L] N)) := (rfl)

/-- Characterization of `Theory.HasGaifmanProperty`. -/
@[grind =] theorem hasGaifmanProperty_iff {T : L.Theory} {P : L.Relations 1} :
    HasGaifmanProperty.{u, v, w} T P ↔
      ∀ (N : Type w) [L.Structure N] [Nonempty N], N ⊨ pPartTheory T P →
        ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M),
          M ⊨ T ∧ Nonempty (pSubstructure P M ≃[L] N) := Iff.rfl

/-- **Gaifman's Conjecture** (open conjecture, attributed to H. Gaifman, c. 1974): for every
countable relational language `L`, unary predicate symbol `P`, and complete theory `T` with
quantifier elimination asserting that `P` is infinite, if `T` is relatively categorical over `P`
then `T` has the Gaifman property ($P$-existence). -/
@[expose] def GaifmanConjecture : Prop :=
  ∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ l, L.Relations l)]
    (T : L.Theory) (P : L.Relations 1), T.IsComplete → T.HasQuantifierElimination →
    PInfinite T P → IsRelativelyCategorical.{u, v, w} T P → HasGaifmanProperty.{u, v, w} T P

/-- Definitional unfolding of `Theory.GaifmanConjecture`. -/
theorem gaifmanConjecture_def : GaifmanConjecture.{u, v, w} =
    (∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ l, L.Relations l)]
      (T : L.Theory) (P : L.Relations 1), T.IsComplete → T.HasQuantifierElimination →
      PInfinite T P → IsRelativelyCategorical.{u, v, w} T P → HasGaifmanProperty.{u, v, w} T P) :=
  (rfl)

/-- Characterization of `Theory.GaifmanConjecture`. -/
@[grind =] theorem gaifmanConjecture_iff : GaifmanConjecture.{u, v, w} ↔
    ∀ (L : Language.{u, v}) [L.IsRelational] [Countable (Σ l, L.Relations l)]
      (T : L.Theory) (P : L.Relations 1), T.IsComplete → T.HasQuantifierElimination →
      PInfinite T P → IsRelativelyCategorical.{u, v, w} T P → HasGaifmanProperty.{u, v, w} T P :=
  Iff.rfl

/-- Conditional consequence of `Theory.GaifmanConjecture`: assuming Gaifman's conjecture holds in
universes `(u, v, w)`, any complete quantifier-eliminating theory over a countable relational
language in which `P` is infinite and which is relatively categorical has the Gaifman property. -/
theorem GaifmanConjecture.hasGaifmanProperty (hGC : GaifmanConjecture.{u, v, w})
    [Countable (Σ l, L.Relations l)] {T : L.Theory} {P : L.Relations 1}
    (hT : T.IsComplete) (hQE : T.HasQuantifierElimination) (hP : PInfinite T P)
    (hcat : IsRelativelyCategorical.{u, v, w} T P) : HasGaifmanProperty.{u, v, w} T P :=
  hGC L T P hT hQE hP hcat

/-- Relative categoricity implies relative `κ`-categoricity for every cardinal `κ`. -/
theorem IsRelativelyCategorical.isRelativelyKappaCategorical {T : L.Theory} {P : L.Relations 1}
    (h : IsRelativelyCategorical.{u, v, w} T P) (κ : _root_.Cardinal.{w}) :
    IsRelativelyKappaCategorical T P κ := fun M₁ M₂ _ _ _ _ _ _ _ _ f ↦ h M₁ M₂ f

/-- Relative `κ`-categoricity implies relative `(κ, κ)`-categoricity. -/
theorem IsRelativelyKappaCategorical.isRelativelyKappaKappaCategorical {T : L.Theory}
    {P : L.Relations 1} {κ : _root_.Cardinal.{w}} (h : IsRelativelyKappaCategorical T P κ) :
    IsRelativelyKappaKappaCategorical T P κ := fun M₁ M₂ _ _ _ _ _ _ _ _ _ _ f ↦ h M₁ M₂ ‹_› ‹_› f

/-- Relative categoricity implies relative `(κ, κ)`-categoricity for every cardinal `κ`. -/
theorem IsRelativelyCategorical.isRelativelyKappaKappaCategorical {T : L.Theory}
    {P : L.Relations 1} (h : IsRelativelyCategorical.{u, v, w} T P) (κ : _root_.Cardinal.{w}) :
    IsRelativelyKappaKappaCategorical T P κ :=
  (h.isRelativelyKappaCategorical κ).isRelativelyKappaKappaCategorical

private noncomputable def transportSubstructureEquivOfLifts
    {P : L.Relations 1} {M₁ : Type w₁} {M₂ : Type w₂} {N₁ N₂ : Type w'}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (e₁ : M₁ ≃[L] N₁) (e₂ : M₂ ≃[L] N₂)
    (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂) :
    pSubstructure P N₁ ≃[L] pSubstructure P N₂ :=
  ((pSubstructureEquivOfEquiv e₂).comp f).comp (pSubstructureEquivOfEquiv e₁.symm)

private lemma liftEquivAlong {P : L.Relations 1}
    {M₁ : Type w₁} {M₂ : Type w₂} {N₁ N₂ : Type w'}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (e₁ : M₁ ≃[L] N₁) (e₂ : M₂ ≃[L] N₂)
    (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂) (F : N₁ ≃[L] N₂)
    (hF : ∀ x : pSubstructure P N₁,
      F x.1 = (transportSubstructureEquivOfLifts e₁ e₂ f x).1) :
    ∃ G : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, G x.1 = (f x).1 := by
  refine ⟨(e₂.symm.comp F).comp e₁, fun x ↦ ?_⟩
  let x' : pSubstructure P N₁ := pSubstructureEquivOfEquiv e₁ x
  have hx' := hF x'
  have htr : (transportSubstructureEquivOfLifts e₁ e₂ f x').1 = e₂ (f x).1 := by
    have hsym : (pSubstructureEquivOfEquiv e₁.symm) x' = x :=
      Subtype.ext (e₁.symm_apply_apply x.1)
    change (pSubstructureEquivOfEquiv e₂ (f ((pSubstructureEquivOfEquiv e₁.symm) x'))).1 =
      e₂ (f x).1
    rw [hsym, pSubstructureEquivOfEquiv_apply]
  change e₂.symm (F (e₁ x.1)) = (f x).1
  have hx'val : x'.1 = e₁ x.1 := rfl
  rw [← hx'val, hx', htr, e₂.symm_apply_apply]

private lemma lift_mk_pCarrier_eq {P : L.Relations 1}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] (iso : M ≃[L] N) :
    _root_.Cardinal.lift.{w₂} #(pCarrier P M) = _root_.Cardinal.lift.{w₁} #(pCarrier P N) := by
  rw [← coe_pSubstructure, ← coe_pSubstructure]
  exact _root_.Cardinal.lift_mk_eq'.mpr ⟨(pSubstructureEquivOfEquiv iso).toEquiv⟩

private lemma mk_pCarrier_ulift {P : L.Relations 1}
    {M : Type w} [L.Structure M] {κ : _root_.Cardinal.{w}} (hP : #(pCarrier P M) = κ) :
    let _ : L.Structure (ULift.{w'} M) :=
      (_root_.Equiv.ulift.symm : M ≃ ULift.{w'} M).inducedStructure
    #(pCarrier P (ULift.{w'} M)) = _root_.Cardinal.lift.{w'} κ := by
  let e : M ≃ ULift.{w'} M := _root_.Equiv.ulift.symm
  let _ : L.Structure (ULift.{w'} M) := e.inducedStructure
  have hl := lift_mk_pCarrier_eq (P := P) (e.inducedStructureEquiv : M ≃[L] ULift.{w'} M)
  rw [hP, _root_.Cardinal.lift_id'.{w, w'}, _root_.Cardinal.lift_umax.{w, w'}] at hl
  exact hl.symm

private lemma lift_equiv_of_ulift {T : L.Theory} {P : L.Relations 1}
    {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    [M₁ ⊨ T] [M₂ ⊨ T] (f : pSubstructure P M₁ ≃[L] pSubstructure P M₂)
    (h : ∀ (N₁ N₂ : Type (max w w')) [L.Structure N₁] [L.Structure N₂] [Nonempty N₁]
      [Nonempty N₂] [N₁ ⊨ T] [N₂ ⊨ T],
      #N₁ = _root_.Cardinal.lift.{w'} #M₁ → #N₂ = _root_.Cardinal.lift.{w'} #M₂ →
      #(pCarrier P N₁) = _root_.Cardinal.lift.{w'} #(pCarrier P M₁) →
      #(pCarrier P N₂) = _root_.Cardinal.lift.{w'} #(pCarrier P M₂) →
      ∀ g : pSubstructure P N₁ ≃[L] pSubstructure P N₂,
        ∃ G : N₁ ≃[L] N₂, ∀ x : pSubstructure P N₁, G x.1 = (g x).1) :
    ∃ F : M₁ ≃[L] M₂, ∀ x : pSubstructure P M₁, F x.1 = (f x).1 := by
  let e₁ : M₁ ≃ ULift.{w'} M₁ := _root_.Equiv.ulift.symm
  let e₂ : M₂ ≃ ULift.{w'} M₂ := _root_.Equiv.ulift.symm
  let _ : L.Structure (ULift.{w'} M₁) := e₁.inducedStructure
  let _ : L.Structure (ULift.{w'} M₂) := e₂.inducedStructure
  let iso₁ : M₁ ≃[L] ULift.{w'} M₁ := e₁.inducedStructureEquiv
  let iso₂ : M₂ ≃[L] ULift.{w'} M₂ := e₂.inducedStructureEquiv
  let _ : ULift.{w'} M₁ ⊨ T := (iso₁.toElementaryEmbedding.theory_model_iff T).mp inferInstance
  let _ : ULift.{w'} M₂ ⊨ T := (iso₂.toElementaryEmbedding.theory_model_iff T).mp inferInstance
  obtain ⟨F, hF⟩ := h (ULift.{w'} M₁) (ULift.{w'} M₂) (by simp) (by simp)
    (mk_pCarrier_ulift rfl) (mk_pCarrier_ulift rfl)
    (transportSubstructureEquivOfLifts iso₁ iso₂ f)
  exact liftEquivAlong iso₁ iso₂ f F hF

/-- Relative `κ`-categoricity descends from a lifted cardinal `_root_.Cardinal.lift.{w'} κ` to
`κ`. -/
theorem isRelativelyKappaCategorical_of_lift {T : L.Theory} {P : L.Relations 1}
    {κ : _root_.Cardinal.{w}}
    (h : IsRelativelyKappaCategorical T P (_root_.Cardinal.lift.{w'} κ)) :
    IsRelativelyKappaCategorical T P κ := by
  intro M₁ M₂ _ _ _ _ _ _ hP₁ hP₂ f
  refine lift_equiv_of_ulift.{u, v, w, w'} (T := T) f ?_
  intro N₁ N₂ _ _ _ _ _ _ _ _ hNP₁ hNP₂ g
  exact h N₁ N₂ (hP₁ ▸ hNP₁) (hP₂ ▸ hNP₂) g

/-- Universe-lift invariance of `Theory.IsRelativelyKappaKappaCategorical`. -/
@[simp, grind =]
theorem isRelativelyKappaKappaCategorical_lift_iff {T : L.Theory} {P : L.Relations 1}
    {κ : _root_.Cardinal.{w}} :
    IsRelativelyKappaKappaCategorical T P (_root_.Cardinal.lift.{w'} κ) ↔
      IsRelativelyKappaKappaCategorical T P κ := by
  constructor
  · intro h M₁ M₂ _ _ _ _ _ _ hM₁ hM₂ hP₁ hP₂ f
    refine lift_equiv_of_ulift.{u, v, w, w'} (T := T) f ?_
    intro N₁ N₂ _ _ _ _ _ _ hN₁ hN₂ hNP₁ hNP₂ g
    exact h N₁ N₂ (hM₁ ▸ hN₁) (hM₂ ▸ hN₂) (hP₁ ▸ hNP₁) (hP₂ ▸ hNP₂) g
  · intro h M₁ M₂ _ _ _ _ _ _ hM₁ hM₂ hP₁ hP₂ f
    have hm₁ : _root_.Cardinal.lift.{w} #M₁ = _root_.Cardinal.lift.{max w w'} #κ.out := by
      rw [_root_.Cardinal.mk_out, hM₁, _root_.Cardinal.lift_id'.{w, w'},
        _root_.Cardinal.lift_umax.{w, w'}]
    have hm₂ : _root_.Cardinal.lift.{w} #M₂ = _root_.Cardinal.lift.{max w w'} #κ.out := by
      rw [_root_.Cardinal.mk_out, hM₂, _root_.Cardinal.lift_id'.{w, w'},
        _root_.Cardinal.lift_umax.{w, w'}]
    obtain ⟨e₁⟩ := _root_.Cardinal.lift_mk_eq'.mp hm₁
    obtain ⟨e₂⟩ := _root_.Cardinal.lift_mk_eq'.mp hm₂
    let N₁ := ULift.{0} κ.out; let N₂ := PUnit.{1} → κ.out
    let f₁ : M₁ ≃ N₁ := e₁.trans _root_.Equiv.ulift.symm
    let f₂ : M₂ ≃ N₂ := e₂.trans (_root_.Equiv.funUnique PUnit.{1} κ.out).symm
    let _ : L.Structure N₁ := f₁.inducedStructure; let _ : L.Structure N₂ := f₂.inducedStructure
    let iso₁ : M₁ ≃[L] N₁ := f₁.inducedStructureEquiv
    let iso₂ : M₂ ≃[L] N₂ := f₂.inducedStructureEquiv
    let _ : Nonempty N₁ := ⟨f₁ (Classical.arbitrary M₁)⟩
    let _ : Nonempty N₂ := ⟨f₂ (Classical.arbitrary M₂)⟩
    let _ : N₁ ⊨ T := (iso₁.toElementaryEmbedding.theory_model_iff T).mp inferInstance
    let _ : N₂ ⊨ T := (iso₂.toElementaryEmbedding.theory_model_iff T).mp inferInstance
    have hp₁ : #(pCarrier P N₁) = κ := by
      have hl := lift_mk_pCarrier_eq (P := P) iso₁
      rw [hP₁, _root_.Cardinal.lift_id'.{w, w'}, _root_.Cardinal.lift_umax.{w, w'}] at hl
      exact _root_.Cardinal.lift_injective hl.symm
    have hp₂ : #(pCarrier P N₂) = κ := by
      have hl := lift_mk_pCarrier_eq (P := P) iso₂
      rw [hP₂, _root_.Cardinal.lift_id'.{w, w'}, _root_.Cardinal.lift_umax.{w, w'}] at hl
      exact _root_.Cardinal.lift_injective hl.symm
    obtain ⟨F, hF⟩ := h N₁ N₂ (by simp [N₁])
      (by rw [_root_.Cardinal.mk_congr (_root_.Equiv.funUnique PUnit.{1} κ.out),
        _root_.Cardinal.mk_out])
      hp₁ hp₂ (transportSubstructureEquivOfLifts iso₁ iso₂ f)
    exact liftEquivAlong iso₁ iso₂ f F hF

/-- Relative categoricity descends from a larger universe `max w w'` to `w`. -/
theorem IsRelativelyCategorical.ulift {T : L.Theory} {P : L.Relations 1}
    (h : IsRelativelyCategorical.{u, v, max w w'} T P) :
    IsRelativelyCategorical.{u, v, w} T P := by
  intro M₁ M₂ _ _ _ _ _ _ f
  refine lift_equiv_of_ulift.{u, v, w, w'} (T := T) f ?_
  intro N₁ N₂ _ _ _ _ _ _ _ _ _ _ g
  exact h N₁ N₂ g

/-- Over a countable relational language, the Gaifman property descends from a larger universe
`max w w'` to `w` by Downward Löwenheim–Skolem over the `P`-part. -/
theorem HasGaifmanProperty.of_countable_ulift [Countable (Σ l, L.Relations l)] {T : L.Theory}
    {P : L.Relations 1} (hP : PInfinite T P)
    (h : HasGaifmanProperty.{u, v, max w w'} T P) :
    HasGaifmanProperty.{u, v, w} T P := by
  intro N _ _ hN
  let _ : Infinite N := hP.infinite_of_model_pPartTheory hN
  let e : N ≃ ULift.{w'} N := _root_.Equiv.ulift.symm
  let _ : L.Structure (ULift.{w'} N) := e.inducedStructure
  let iso : N ≃[L] ULift.{w'} N := e.inducedStructureEquiv
  let _ : ULift.{w'} N ⊨ pPartTheory T P :=
    (iso.toElementaryEmbedding.theory_model_iff _).mp inferInstance
  obtain ⟨M', _, _, hM'T, ⟨f'⟩⟩ := h (ULift.{w'} N) inferInstance
  have hcard : #(pCarrier P M') = _root_.Cardinal.lift.{w'} #N := by
    change #(pSubstructure P M') = _
    rw [_root_.Cardinal.mk_congr f'.toEquiv, _root_.Cardinal.mk_uLift]
  have hLcnt : L.card ≤ ℵ₀ := by
    have _ : IsEmpty (Σ l, L.Functions l) := ⟨fun ⟨_, f⟩ ↦ isEmptyElim f⟩
    rw [Language.card, Language.Symbols, _root_.Cardinal.mk_sum]
    exact add_le_of_le (le_refl ℵ₀) _root_.Cardinal.mk_le_aleph0 _root_.Cardinal.mk_le_aleph0
  have hinfM' : ℵ₀ ≤ #(pCarrier P M') := by
    rw [hcard, ← _root_.Cardinal.lift_aleph0.{w', w}]
    exact _root_.Cardinal.lift_le.mpr (_root_.Cardinal.aleph0_le_mk N)
  have hLcard : _root_.Cardinal.lift.{max w w'} L.card ≤
      _root_.Cardinal.lift.{max u v} #(pCarrier P M') :=
    (_root_.Cardinal.lift_le.mpr hLcnt).trans_eq (by simp) |>.trans
      (_root_.Cardinal.lift_le.mpr hinfM')
  obtain ⟨S, hPS, hScard⟩ := L.exists_elementarySubstructure_card_eq
    (pCarrier P M') #(pCarrier P M') hinfM' le_rfl hLcard
    (_root_.Cardinal.lift_le.mpr (_root_.Cardinal.mk_subtype_le _))
  have hSeq : Nonempty (S ≃ ULift.{w'} N) :=
    _root_.Cardinal.lift_mk_eq'.mp (by rw [hScard, hcard, _root_.Cardinal.mk_uLift])
  obtain ⟨eSN⟩ := hSeq
  have _ : Small.{w} S := ⟨N, ⟨eSN.trans _root_.Equiv.ulift⟩⟩
  let es : S ≃ Shrink.{w} S := equivShrink.{w} S
  let _ : L.Structure (Shrink.{w} S) := es.inducedStructure
  let isos : S ≃[L] Shrink.{w} S := es.inducedStructureEquiv
  let _ : Nonempty (Shrink.{w} S) := ⟨es (Classical.arbitrary S)⟩
  have hST : Shrink.{w} S ⊨ T := (isos.toElementaryEmbedding.theory_model_iff T).mp inferInstance
  have hPequiv : pSubstructure P S ≃[L] pSubstructure P M' :=
    { toFun := fun x ↦ ⟨x.1.1, elementarySubstructure_relMap_p P S x.1 x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hPS y.2⟩, mem_pSubstructure.mpr
        ((S.subtype.map_rel P ![⟨y.1, hPS y.2⟩]).mp (by
          have heq : ⇑S.subtype ∘ ![⟨y.1, hPS y.2⟩] = ![y.1] :=
            funext fun i ↦ by fin_cases i; rfl
          exact heq.symm ▸ mem_pSubstructure.mp y.2))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_fun' := fun {_} f ↦ isEmptyElim f
      map_rel' := fun {_} R x ↦ S.subtype.map_rel R (fun i ↦ (x i).1) }
  exact ⟨Shrink.{w} S, inferInstance, inferInstance, hST,
    ⟨iso.symm.comp (f'.comp (hPequiv.comp (pSubstructureEquivOfEquiv isos.symm)))⟩⟩

end Theory

end RelativeCategoricityAndGaifman

section Witnesses

variable {L : Language.{u, v}} [L.IsRelational]

namespace Theory

/-- Relation symbol type for the pure unary predicate language `{P}`. -/
inductive PureUnaryRel : ℕ → Type
  | pred : PureUnaryRel 1

/-- Pure unary predicate language `{P}`. -/
@[expose] def pureUnaryLang : Language.{0, 0} where
  Functions := fun _ ↦ Empty
  Relations := PureUnaryRel

/-- `Theory.pureUnaryLang` is a relational language. -/
instance instIsRelationalPureUnaryLang : pureUnaryLang.IsRelational := fun _ ↦ ⟨Empty.elim⟩

/-- `Theory.pureUnaryLang` has countably many relation symbols. -/
instance instCountablePureUnaryLang : Countable (Σ l, pureUnaryLang.Relations l) := by
  refine Function.Injective.countable (f := fun _ : Σ l, pureUnaryLang.Relations l ↦ ()) ?_
  intro ⟨_, r₁⟩ ⟨_, r₂⟩ _; cases r₁; cases r₂; rfl

/-- The unique unary relation symbol `P` in `Theory.pureUnaryLang`. -/
@[expose] def pureUnaryP : pureUnaryLang.Relations 1 := PureUnaryRel.pred

private lemma exists_perm_comp_eq_preserving {α : Type*} (P : α → Prop) :
    ∀ (m : ℕ) (u v : Fin m → α),
      (∀ i j : Fin m, u i = u j ↔ v i = v j) → (∀ i : Fin m, P (u i) ↔ P (v i)) →
      ∃ σ : Equiv.Perm α, (∀ x, P (σ x) ↔ P x) ∧ σ ∘ u = v
  | 0, _, _, _, _ => ⟨_root_.Equiv.refl α, fun _ ↦ Iff.rfl, funext fun i ↦ Fin.elim0 i⟩
  | m + 1, u, v, heq, hrel => by
    classical
    obtain ⟨σ₀, hP₀, hσ₀⟩ := exists_perm_comp_eq_preserving P m
      (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
      (fun i j ↦ heq i.castSucc j.castSucc) (fun i ↦ hrel i.castSucc)
    by_cases hhit : ∃ i : Fin m, u i.castSucc = u (Fin.last m)
    · obtain ⟨i, hi⟩ := hhit
      refine ⟨σ₀, hP₀, funext (Fin.lastCases ?_ fun j ↦ congrFun hσ₀ j)⟩
      calc σ₀ (u (Fin.last m)) = σ₀ (u i.castSucc) := congrArg σ₀ hi.symm
        _ = v i.castSucc := congrFun hσ₀ i
        _ = v (Fin.last m) := (heq i.castSucc (Fin.last m)).mp hi
    · push Not at hhit
      have hv_ne : ∀ i : Fin m, v i.castSucc ≠ v (Fin.last m) := fun i h ↦
        hhit i ((heq i.castSucc (Fin.last m)).mpr h)
      let a := σ₀ (u (Fin.last m)); let b := v (Fin.last m)
      have hPab : P a ↔ P b := (hP₀ (u (Fin.last m))).trans (hrel (Fin.last m))
      refine ⟨σ₀.trans (_root_.Equiv.swap a b), fun x ↦ ?_,
        funext (Fin.lastCases (_root_.Equiv.swap_apply_left a b) fun j ↦ ?_)⟩
      · change P (_root_.Equiv.swap a b (σ₀ x)) ↔ P x
        refine _root_.Iff.trans ?_ (hP₀ x)
        by_cases h1 : σ₀ x = a
        · simp [h1, hPab]
        · by_cases h2 : σ₀ x = b
          · simp [h2, hPab]
          · simp [_root_.Equiv.swap_apply_of_ne_of_ne h1 h2]
      · change _root_.Equiv.swap a b (σ₀ (u j.castSucc)) = v j.castSucc
        have hjv : σ₀ (u j.castSucc) = v j.castSucc := congrFun hσ₀ j
        rw [hjv]
        exact _root_.Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hhit j (σ₀.injective (hjv.trans h))) (hv_ne j)

private lemma hasQuantifierElimination_completeTheory_pureUnary {M : Type w}
    [pureUnaryLang.Structure M] [Nonempty M] :
    (pureUnaryLang.completeTheory M).HasQuantifierElimination := by
  classical
  rw [_root_.FirstOrder.Language.Theory.hasQuantifierElimination_iff_fin]
  intro k n φ
  let m := k + n
  let varTerm : Fin m → pureUnaryLang.Term (Fin k ⊕ Fin n) := fun i ↦ .var (finSumFinEquiv.symm i)
  let eqLit (d : (Fin m → Fin m → Bool) × (Fin m → Bool)) (p : Fin m × Fin m) :
      pureUnaryLang.BoundedFormula (Fin k) n :=
    if d.1 p.1 p.2 then varTerm p.1 =' varTerm p.2 else ∼(varTerm p.1 =' varTerm p.2)
  let pLit (d : (Fin m → Fin m → Bool) × (Fin m → Bool)) (i : Fin m) :
      pureUnaryLang.BoundedFormula (Fin k) n :=
    if d.2 i then pureUnaryP.boundedFormula₁ (varTerm i)
    else ∼(pureUnaryP.boundedFormula₁ (varTerm i))
  let diagFormula (d : (Fin m → Fin m → Bool) × (Fin m → Bool)) :
      pureUnaryLang.BoundedFormula (Fin k) n :=
    _root_.FirstOrder.Language.BoundedFormula.listInf
        (((List.finRange m).product (List.finRange m)).map (eqLit d)) ⊓
      _root_.FirstOrder.Language.BoundedFormula.listInf ((List.finRange m).map (pLit d))
  have hdiagQF : ∀ d, (diagFormula d).IsQF := fun d ↦ by
    refine _root_.FirstOrder.Language.BoundedFormula.IsQF.inf
      (_root_.FirstOrder.Language.BoundedFormula.IsQF.listInf fun δ hδ ↦ ?_)
      (_root_.FirstOrder.Language.BoundedFormula.IsQF.listInf fun δ hδ ↦ ?_)
    · rcases List.mem_map.mp hδ with ⟨p, _, rfl⟩
      dsimp only [eqLit]; split_ifs
      · exact _root_.FirstOrder.Language.BoundedFormula.IsQF.of_isAtomic (.equal _ _)
      · exact (_root_.FirstOrder.Language.BoundedFormula.IsQF.of_isAtomic (.equal _ _)).not
    · rcases List.mem_map.mp hδ with ⟨i, _, rfl⟩
      dsimp only [pLit]; split_ifs
      · exact _root_.FirstOrder.Language.BoundedFormula.IsQF.of_isAtomic (.rel _ _)
      · exact (_root_.FirstOrder.Language.BoundedFormula.IsQF.of_isAtomic (.rel _ _)).not
  have hdiagRealize : ∀ d (v : Fin k → M) (xs : Fin n → M), (diagFormula d).Realize v xs ↔
      (∀ i j, d.1 i j = true ↔
        Sum.elim v xs (finSumFinEquiv.symm i) = Sum.elim v xs (finSumFinEquiv.symm j)) ∧
      (∀ i, d.2 i = true ↔
        Structure.RelMap pureUnaryP ![Sum.elim v xs (finSumFinEquiv.symm i)]) := by
    intro d v xs; dsimp only [diagFormula]
    rw [_root_.FirstOrder.Language.BoundedFormula.realize_inf,
      _root_.FirstOrder.Language.BoundedFormula.realize_listInf,
      _root_.FirstOrder.Language.BoundedFormula.realize_listInf]
    simp only [List.mem_map]
    refine ⟨fun ⟨he, hp⟩ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun ⟨he, hp⟩ ↦ ⟨?_, ?_⟩⟩
    · have h1 := he (eqLit d (i, j))
        ⟨(i, j), List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩, rfl⟩
      by_cases h : d.1 i j <;> simpa [eqLit, varTerm, h] using h1
    · have h2 := hp (pLit d i) ⟨i, List.mem_finRange i, rfl⟩
      by_cases h : d.2 i <;> simpa [pLit, varTerm, h] using h2
    · rintro δ ⟨⟨a, b⟩, _, rfl⟩; have h1 := he a b
      by_cases h : d.1 a b <;> simpa [eqLit, varTerm, h] using h1
    · rintro δ ⟨a, _, rfl⟩; have h2 := hp a
      by_cases h : d.2 a <;> simpa [pLit, varTerm, h] using h2
  let goodDiags :=
    (Finset.univ : Finset ((Fin m → Fin m → Bool) × (Fin m → Bool))).toList.filter
      fun d ↦ ∃ (v : Fin k → M) (xs : Fin n → M), (diagFormula d).Realize v xs ∧ φ.Realize v xs
  refine ⟨_root_.FirstOrder.Language.BoundedFormula.listSup (goodDiags.map diagFormula),
    _root_.FirstOrder.Language.BoundedFormula.IsQF.listSup fun δ hδ ↦ by
      rcases List.mem_map.mp hδ with ⟨d, _, rfl⟩; exact hdiagQF d, ?_⟩
  have hM : ∀ (v : Fin k → M) (xs : Fin n → M),
      φ.Realize v xs ↔
        (_root_.FirstOrder.Language.BoundedFormula.listSup
          (goodDiags.map diagFormula)).Realize v xs := fun v xs ↦ by
    rw [_root_.FirstOrder.Language.BoundedFormula.realize_listSup]
    constructor
    · intro hφ
      let pack : Fin m → M := fun i ↦ Sum.elim v xs (finSumFinEquiv.symm i)
      let d : (Fin m → Fin m → Bool) × (Fin m → Bool) := (fun i j ↦ decide (pack i = pack j),
        fun i ↦ decide (Structure.RelMap pureUnaryP ![pack i]))
      have hd : (diagFormula d).Realize v xs :=
        (hdiagRealize d v xs).mpr ⟨fun i j ↦ by simp [d, pack], fun i ↦ by simp [d, pack]⟩
      refine ⟨diagFormula d, List.mem_map.mpr ⟨d, ?_, rfl⟩, hd⟩
      simp only [goodDiags, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      exact ⟨v, xs, hd, hφ⟩
    · rintro ⟨δ, hδ, hδr⟩
      rcases List.mem_map.mp hδ with ⟨d, hd, rfl⟩
      obtain ⟨v', xs', hd', hφ'⟩ : ∃ v' xs', (diagFormula d).Realize v' xs' ∧ φ.Realize v' xs' :=
        by simpa [goodDiags] using hd
      have hpack1 := (hdiagRealize d v xs).mp hδr
      have hpack2 := (hdiagRealize d v' xs').mp hd'
      obtain ⟨σ, hσP, hσeq⟩ := exists_perm_comp_eq_preserving
        (fun x : M ↦ Structure.RelMap pureUnaryP ![x]) m
        (fun i ↦ Sum.elim v' xs' (finSumFinEquiv.symm i))
        (fun i ↦ Sum.elim v xs (finSumFinEquiv.symm i))
        (fun i j ↦ (hpack2.1 i j).symm.trans (hpack1.1 i j))
        (fun i ↦ (hpack2.2 i).symm.trans (hpack1.2 i))
      let e : M ≃[pureUnaryLang] M :=
        { toEquiv := σ, map_fun' := fun {_} f ↦ Empty.elim f
          map_rel' := fun {l} R x ↦ by
            cases R
            have hσx : σ ∘ x = ![σ (x 0)] := funext fun i ↦ by fin_cases i; rfl
            have hx0 : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
            change Structure.RelMap pureUnaryP (σ ∘ x) ↔ Structure.RelMap pureUnaryP x
            rw [hσx, hx0]; exact hσP (x 0) }
      have hev : e ∘ v' = v := funext fun j ↦ by
        change σ (v' j) = v j; simpa using congrFun hσeq (finSumFinEquiv (.inl j))
      have hexs : e ∘ xs' = xs := funext fun j ↦ by
        change σ (xs' j) = xs j; simpa using congrFun hσeq (finSumFinEquiv (.inr j))
      rw [← hev, ← hexs]; exact (e.toElementaryEmbedding.map_boundedFormula φ v' xs').mpr hφ'
  intro N v xs
  have hNM : (N : Type _) ≅[pureUnaryLang] M :=
    (completeTheory.isComplete (L := pureUnaryLang) M).models_elementarily_equivalent N M
  have hsent : M ⊨
      (((φ.iff (_root_.FirstOrder.Language.BoundedFormula.listSup
        (goodDiags.map diagFormula))).toFormula.relabel Sum.inr).iAlls (Fin k ⊕ Fin n)) := by
    simp only [_root_.FirstOrder.Language.Sentence.Realize,
      _root_.FirstOrder.Language.Formula.realize_iAlls, Sum.elim_comp_inr,
      _root_.FirstOrder.Language.Formula.realize_relabel,
      _root_.FirstOrder.Language.BoundedFormula.realize_toFormula,
      _root_.FirstOrder.Language.BoundedFormula.realize_iff]
    intro tup
    simpa [Sum.elim_comp_inl, Sum.elim_comp_inr] using hM (tup ∘ Sum.inl) (tup ∘ Sum.inr)
  have hsentN := (hNM.realize_sentence _).mpr hsent
  simp only [_root_.FirstOrder.Language.Sentence.Realize,
    _root_.FirstOrder.Language.Formula.realize_iAlls, Sum.elim_comp_inr,
    _root_.FirstOrder.Language.Formula.realize_relabel,
    _root_.FirstOrder.Language.BoundedFormula.realize_toFormula,
    _root_.FirstOrder.Language.BoundedFormula.realize_iff] at hsentN
  simpa [Sum.elim_comp_inl, Sum.elim_comp_inr] using hsentN (Sum.elim v xs)

@[instance_reducible]
private def pureUnaryStructure (α : Type w) (S : Set α) : pureUnaryLang.Structure α where
  funMap {_} f := Empty.elim f
  RelMap {_} R x :=
    PureUnaryRel.casesOn (motive := fun n _ ↦ (Fin n → α) → Prop) R (fun y ↦ y 0 ∈ S) x

@[simp] private lemma pureUnaryStructure_relMap (α : Type w) (S : Set α)
    (R : pureUnaryLang.Relations 1) (x : Fin 1 → α) :
    @Structure.RelMap pureUnaryLang α (pureUnaryStructure α S) 1 R x ↔ x 0 ∈ S := by
  cases R; rfl

private def equivOfPSubstructureEqTop {L : Language.{u, v}} [L.IsRelational] {P : L.Relations 1}
    {M : Type w} [L.Structure M] (htop : pSubstructure P M = ⊤) : pSubstructure P M ≃[L] M where
  toFun x := x.1; invFun x := ⟨x, by rw [htop]; trivial⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_fun' {_} f := isEmptyElim f; map_rel' {_} _ _ := Iff.rfl

/-- Complete theory of `(ℕ, P = univ)` in `Theory.pureUnaryLang`. -/
@[expose] def pureUnaryTheory : pureUnaryLang.Theory :=
  @Language.completeTheory pureUnaryLang ℕ
    { funMap := fun {_} f ↦ Empty.elim f
      RelMap := fun {_} R x ↦
        PureUnaryRel.casesOn (motive := fun n _ ↦ (Fin n → ℕ) → Prop) R
          (fun y ↦ y 0 ∈ (Set.univ : Set ℕ)) x }

private lemma pureUnaryTheory_eq :
    pureUnaryTheory = @Language.completeTheory pureUnaryLang ℕ (pureUnaryStructure ℕ Set.univ) :=
  rfl

private lemma pureUnary_elemEquiv {M : Type w} [pureUnaryLang.Structure M] [Nonempty M]
    (hM : M ⊨ pureUnaryTheory) :
    @_root_.FirstOrder.Language.ElementarilyEquivalent pureUnaryLang M ℕ _
      (pureUnaryStructure ℕ Set.univ) := by
  let _ : pureUnaryLang.Structure ℕ := pureUnaryStructure ℕ Set.univ
  have _ : M ⊨ pureUnaryLang.completeTheory ℕ := pureUnaryTheory_eq ▸ hM
  exact (completeTheory.isComplete (L := pureUnaryLang) ℕ).models_elementarily_equivalent M ℕ

private lemma pureUnary_pSubstructure_eq_top {M : Type w} [pureUnaryLang.Structure M]
    [Nonempty M] (hM : M ⊨ pureUnaryTheory) :
    pSubstructure pureUnaryP M = ⊤ := by
  let _ : pureUnaryLang.Structure ℕ := pureUnaryStructure ℕ Set.univ
  have heq : M ≅[pureUnaryLang] ℕ := pureUnary_elemEquiv hM
  have hall : M ⊨ (pureUnaryP.boundedFormula₁ (.var (.inr (Fin.last 0)))).all := by
    rw [heq.realize_sentence]
    simp [_root_.FirstOrder.Language.Sentence.Realize, _root_.FirstOrder.Language.Formula.Realize]
  ext x
  simp only [_root_.FirstOrder.Language.Sentence.Realize,
    _root_.FirstOrder.Language.Formula.Realize,
    _root_.FirstOrder.Language.BoundedFormula.realize_all,
    _root_.FirstOrder.Language.BoundedFormula.realize_rel₁, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last] at hall
  simpa using hall x

/-- `Theory.pureUnaryTheory` is complete. -/
theorem isComplete_pureUnaryTheory : pureUnaryTheory.IsComplete := by
  let _ : pureUnaryLang.Structure ℕ := pureUnaryStructure ℕ Set.univ
  rw [pureUnaryTheory_eq]
  exact completeTheory.isComplete (L := pureUnaryLang) ℕ

/-- In `Theory.pureUnaryTheory`, `P` is infinite. -/
theorem pInfinite_pureUnaryTheory : PInfinite pureUnaryTheory pureUnaryP := by
  let _ : pureUnaryLang.Structure ℕ := pureUnaryStructure ℕ Set.univ
  rw [pInfinite_iff]; intro n
  rw [_root_.FirstOrder.Language.Theory.models_sentence_iff]; intro M
  have hM : (M : Type _) ≅[pureUnaryLang] ℕ := pureUnary_elemEquiv M.is_model
  rw [Sentence.realize_relativizeP_iff, _root_.FirstOrder.Language.Sentence.realize_cardGe]
  have hPeq := pureUnary_pSubstructure_eq_top M.is_model
  have hinfM : Infinite (M : Type _) := hM.infinite_iff.mpr inferInstance
  have _ : Infinite (pSubstructure pureUnaryP (M : Type _)) :=
    (_root_.Equiv.infinite_iff (equivOfPSubstructureEqTop hPeq).toEquiv).mpr hinfM
  exact (_root_.Cardinal.natCast_lt_aleph0.trans_le (_root_.Cardinal.aleph0_le_mk _)).le

/-- `Theory.pureUnaryTheory` has quantifier elimination. -/
theorem hasQuantifierElimination_pureUnaryTheory : pureUnaryTheory.HasQuantifierElimination := by
  let _ : pureUnaryLang.Structure ℕ := pureUnaryStructure ℕ Set.univ
  rw [pureUnaryTheory_eq]
  exact hasQuantifierElimination_completeTheory_pureUnary

/-- `Theory.pureUnaryTheory` is relatively categorical over `P`. -/
theorem isRelativelyCategorical_pureUnaryTheory :
    IsRelativelyCategorical.{0, 0, w} pureUnaryTheory pureUnaryP := by
  intro M₁ M₂ _ _ _ _ hM₁ hM₂ f
  let e₁ := (equivOfPSubstructureEqTop (pureUnary_pSubstructure_eq_top hM₁)).symm
  let e₂ := equivOfPSubstructureEqTop (pureUnary_pSubstructure_eq_top hM₂)
  refine ⟨(e₂.comp f).comp e₁, fun x ↦ ?_⟩
  have hx : e₁ x.1 = x := Subtype.ext rfl
  change e₂ (f (e₁ x.1)) = (f x).1; rw [hx]; rfl

/-- `Theory.pureUnaryTheory` has the Gaifman property over `P`. -/
theorem hasGaifmanProperty_pureUnaryTheory :
    HasGaifmanProperty.{0, 0, w} pureUnaryTheory pureUnaryP := by
  intro N _ _ hN
  have htop := pSubstructure_eq_top_of_model_pPartTheory pureUnaryP hN
  have hNT : N ⊨ pureUnaryTheory := ⟨fun σ hσ ↦ hN.realize_of_mem σ (mem_pPartTheory_iff.mpr (by
    rw [_root_.FirstOrder.Language.Theory.models_sentence_iff]; intro M
    have hiso := equivOfPSubstructureEqTop (pureUnary_pSubstructure_eq_top M.is_model)
    rw [Sentence.realize_relativizeP_iff]
    exact (StrongHomClass.elementarilyEquivalent hiso.symm).realize_sentence σ |>.mp
      (M.is_model.realize_of_mem σ hσ)))⟩
  exact ⟨N, inferInstance, inferInstance, hNT, ⟨equivOfPSubstructureEqTop htop⟩⟩

/-- Complete theory of `(ℕ ⊕ ℕ, P = inl)` in `Theory.pureUnaryLang`: both `P` and `¬P` are
infinite and completely independent. -/
@[expose] def splitUnaryTheory : pureUnaryLang.Theory :=
  @Language.completeTheory pureUnaryLang (ℕ ⊕ ℕ)
    { funMap := fun {_} f ↦ Empty.elim f
      RelMap := fun {_} R x ↦
        PureUnaryRel.casesOn (motive := fun n _ ↦ (Fin n → ℕ ⊕ ℕ) → Prop) R
          (fun y ↦ y 0 ∈ {z : ℕ ⊕ ℕ | z.isLeft}) x }

private lemma splitUnaryTheory_eq :
    splitUnaryTheory = @Language.completeTheory pureUnaryLang (ℕ ⊕ ℕ)
      (pureUnaryStructure (ℕ ⊕ ℕ) {x | x.isLeft}) := rfl

private lemma splitUnary_elemEquiv {M : Type w} [pureUnaryLang.Structure M] [Nonempty M]
    (hM : M ⊨ splitUnaryTheory) :
    @_root_.FirstOrder.Language.ElementarilyEquivalent pureUnaryLang M (ℕ ⊕ ℕ) _
      (pureUnaryStructure (ℕ ⊕ ℕ) {x | x.isLeft}) := by
  let _ : pureUnaryLang.Structure (ℕ ⊕ ℕ) := pureUnaryStructure (ℕ ⊕ ℕ) {x | x.isLeft}
  have _ : M ⊨ pureUnaryLang.completeTheory (ℕ ⊕ ℕ) := splitUnaryTheory_eq ▸ hM
  exact (completeTheory.isComplete (L := pureUnaryLang) (ℕ ⊕ ℕ)).models_elementarily_equivalent
    M (ℕ ⊕ ℕ)

/-- `Theory.splitUnaryTheory` is complete. -/
theorem isComplete_splitUnaryTheory : splitUnaryTheory.IsComplete := by
  let _ : pureUnaryLang.Structure (ℕ ⊕ ℕ) := pureUnaryStructure (ℕ ⊕ ℕ) {x | x.isLeft}
  rw [splitUnaryTheory_eq]
  exact completeTheory.isComplete (L := pureUnaryLang) (ℕ ⊕ ℕ)

/-- `Theory.splitUnaryTheory` has quantifier elimination. -/
theorem hasQuantifierElimination_splitUnaryTheory : splitUnaryTheory.HasQuantifierElimination := by
  let _ : pureUnaryLang.Structure (ℕ ⊕ ℕ) := pureUnaryStructure (ℕ ⊕ ℕ) {x | x.isLeft}
  rw [splitUnaryTheory_eq]
  exact hasQuantifierElimination_completeTheory_pureUnary

private noncomputable def pureUnaryCardPredSentence (pos : Bool) (n : ℕ) :
    pureUnaryLang.Sentence :=
  ((_root_.FirstOrder.Language.BoundedFormula.iInf fun i : Fin n ↦ match pos with
      | true => pureUnaryP.boundedFormula₁ (.var (.inr i))
      | false => ∼(pureUnaryP.boundedFormula₁ (.var (.inr i)))) ⊓
    _root_.FirstOrder.Language.BoundedFormula.iInf
      fun ij : { p : Fin n × Fin n // p.1 ≠ p.2 } ↦
        ∼(.var (.inr ij.1.1) =' .var (.inr ij.1.2))).exs

private lemma realize_pureUnaryCardPredSentence_iff {M : Type w} [pureUnaryLang.Structure M]
    (pos : Bool) (n : ℕ) : M ⊨ pureUnaryCardPredSentence pos n ↔
      ∃ f : Fin n → M, Function.Injective f ∧
        ∀ i, (pos = true ↔ Structure.RelMap pureUnaryP ![f i]) := by
  simp only [pureUnaryCardPredSentence, _root_.FirstOrder.Language.Sentence.Realize,
    _root_.FirstOrder.Language.BoundedFormula.realize_exs,
    _root_.FirstOrder.Language.BoundedFormula.realize_inf,
    _root_.FirstOrder.Language.BoundedFormula.realize_iInf, Subtype.forall, Prod.forall,
    _root_.FirstOrder.Language.BoundedFormula.realize_not,
    _root_.FirstOrder.Language.BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨f, hfP, hfInj⟩
    refine ⟨f, fun i j hij ↦ by by_contra hne; exact hfInj i j hne hij, fun i ↦ ?_⟩
    cases pos <;> simpa using hfP i
  · rintro ⟨f, hfInj, hfP⟩
    refine ⟨f, fun i ↦ ?_, fun i j hij h ↦ hij (hfInj h)⟩
    cases pos <;> simpa using hfP i

private lemma splitUnary_infinite_pred {M : Type w} [pureUnaryLang.Structure M] [Nonempty M]
    (hM : M ⊨ splitUnaryTheory) (pos : Bool) :
    Infinite {m : M | pos = true ↔ Structure.RelMap pureUnaryP ![m]} := by
  let _ : pureUnaryLang.Structure (ℕ ⊕ ℕ) := pureUnaryStructure (ℕ ⊕ ℕ) {x | x.isLeft}
  have heq : M ≅[pureUnaryLang] (ℕ ⊕ ℕ) := splitUnary_elemEquiv hM
  rw [_root_.Cardinal.infinite_iff, _root_.Cardinal.aleph0_le]; intro n
  have hnat : (ℕ ⊕ ℕ) ⊨ pureUnaryCardPredSentence pos n :=
    (realize_pureUnaryCardPredSentence_iff pos n).mpr (by
      cases pos
      · exact ⟨fun i ↦ .inr i.1, fun i j h ↦ Fin.ext (Sum.inr.inj h), fun i ↦ by simp⟩
      · exact ⟨fun i ↦ .inl i.1, fun i j h ↦ Fin.ext (Sum.inl.inj h), fun i ↦ by simp⟩)
  obtain ⟨f, hfInj, hfP⟩ :=
    (realize_pureUnaryCardPredSentence_iff pos n).mp ((heq.realize_sentence _).mpr hnat)
  let sub : Fin n → {m : M | pos = true ↔ Structure.RelMap pureUnaryP ![m]} := fun i ↦ ⟨f i, hfP i⟩
  have hsub : Function.Injective sub := fun i j h ↦ hfInj (congrArg Subtype.val h)
  simpa [_root_.Cardinal.lift_natCast] using _root_.Cardinal.lift_mk_le'.mpr ⟨⟨sub, hsub⟩⟩

private lemma splitUnary_infinite_pCarrier {M : Type w} [pureUnaryLang.Structure M] [Nonempty M]
    (hM : M ⊨ splitUnaryTheory) : Infinite {m : M | Structure.RelMap pureUnaryP ![m]} :=
  (_root_.Equiv.infinite_iff (_root_.Equiv.subtypeEquivRight fun _ ↦ by simp)).mp
    (splitUnary_infinite_pred hM true)

private lemma splitUnary_infinite_not_pCarrier {M : Type w} [pureUnaryLang.Structure M] [Nonempty M]
    (hM : M ⊨ splitUnaryTheory) : Infinite {m : M | ¬ Structure.RelMap pureUnaryP ![m]} :=
  (_root_.Equiv.infinite_iff (_root_.Equiv.subtypeEquivRight fun _ ↦ by simp)).mp
    (splitUnary_infinite_pred hM false)

/-- In `Theory.splitUnaryTheory`, `P` is infinite. -/
theorem pInfinite_splitUnaryTheory : PInfinite splitUnaryTheory pureUnaryP := by
  rw [pInfinite_iff]; intro n
  rw [_root_.FirstOrder.Language.Theory.models_sentence_iff]; intro M
  have _ : Infinite (pSubstructure pureUnaryP (M : Type _)) :=
    splitUnary_infinite_pCarrier M.is_model
  rw [Sentence.realize_relativizeP_iff, _root_.FirstOrder.Language.Sentence.realize_cardGe]
  exact (_root_.Cardinal.natCast_lt_aleph0.trans_le (_root_.Cardinal.aleph0_le_mk _)).le

/-- `Theory.splitUnaryTheory` is relatively `(ℵ₀, ℵ₀)`-categorical over `P`. -/
theorem isRelativelyKappaKappaCategorical_aleph0_splitUnaryTheory :
    IsRelativelyKappaKappaCategorical splitUnaryTheory pureUnaryP (ℵ₀ : _root_.Cardinal.{w}) := by
  classical
  intro M₁ M₂ _ _ _ _ hM₁ hM₂ hcard₁ hcard₂ _ _ f
  have _ := splitUnary_infinite_not_pCarrier hM₁; have _ := splitUnary_infinite_not_pCarrier hM₂
  have hc1 : #{m : M₁ | ¬ Structure.RelMap pureUnaryP ![m]} = ℵ₀ :=
    le_antisymm ((_root_.Cardinal.mk_subtype_le _).trans hcard₁.le)
      (_root_.Cardinal.aleph0_le_mk _)
  have hc2 : #{m : M₂ | ¬ Structure.RelMap pureUnaryP ![m]} = ℵ₀ :=
    le_antisymm ((_root_.Cardinal.mk_subtype_le _).trans hcard₂.le)
      (_root_.Cardinal.aleph0_le_mk _)
  obtain ⟨g⟩ := _root_.Cardinal.eq.mp (hc1.trans hc2.symm)
  let eqv : M₁ ≃ M₂ :=
    { toFun := fun x ↦ if hx : Structure.RelMap pureUnaryP ![x]
        then (f ⟨x, mem_pSubstructure.mpr hx⟩).1 else (g ⟨x, hx⟩).1
      invFun := fun y ↦ if hy : Structure.RelMap pureUnaryP ![y]
        then (f.symm ⟨y, mem_pSubstructure.mpr hy⟩).1 else (g.symm ⟨y, hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : Structure.RelMap pureUnaryP ![x]
        · have hx' : Structure.RelMap pureUnaryP ![(f ⟨x, mem_pSubstructure.mpr hx⟩).1] :=
            mem_pSubstructure.mp (f ⟨x, mem_pSubstructure.mpr hx⟩).2
          simp only [hx, hx', ↓reduceDIte]; exact congrArg Subtype.val (f.symm_apply_apply _)
        · have hx' : ¬ Structure.RelMap pureUnaryP ![(g ⟨x, hx⟩).1] := (g ⟨x, hx⟩).2
          simp only [hx, hx', ↓reduceDIte]; exact congrArg Subtype.val (g.symm_apply_apply _)
      right_inv := fun y ↦ by
        by_cases hy : Structure.RelMap pureUnaryP ![y]
        · have hy' : Structure.RelMap pureUnaryP ![(f.symm ⟨y, mem_pSubstructure.mpr hy⟩).1] :=
            mem_pSubstructure.mp (f.symm ⟨y, mem_pSubstructure.mpr hy⟩).2
          simp only [hy, hy', ↓reduceDIte]; exact congrArg Subtype.val (f.apply_symm_apply _)
        · have hy' : ¬ Structure.RelMap pureUnaryP ![(g.symm ⟨y, hy⟩).1] := (g.symm ⟨y, hy⟩).2
          simp only [hy, hy', ↓reduceDIte]; exact congrArg Subtype.val (g.apply_symm_apply _) }
  refine ⟨⟨eqv, fun {_} fn ↦ Empty.elim fn, fun {n} R x ↦ ?_⟩, fun x ↦ ?_⟩
  · cases R
    change Structure.RelMap pureUnaryP (fun i ↦ eqv (x i)) ↔ Structure.RelMap pureUnaryP x
    rw [show (fun i ↦ eqv (x i)) = ![eqv (x 0)] from funext fun i ↦ by fin_cases i; rfl]
    conv_rhs => rw [show x = ![x 0] from funext fun i ↦ by fin_cases i; rfl]
    by_cases hx : Structure.RelMap pureUnaryP ![x 0]
    · simp [eqv, hx, mem_pSubstructure.mp (f ⟨x 0, mem_pSubstructure.mpr hx⟩).2]
    · simp only [eqv, hx, ↓reduceDIte, Equiv.coe_fn_mk, iff_false]; exact (g ⟨x 0, hx⟩).2
  · change eqv x.1 = (f x).1; simp [eqv, mem_pSubstructure.mp x.2]

private lemma splitUnary_step {A : Type w₁} {B : Type w₂}
    [pureUnaryLang.Structure A] [pureUnaryLang.Structure B]
    (hBP : Infinite {b : B | Structure.RelMap pureUnaryP ![b]})
    (hBN : Infinite {b : B | ¬ Structure.RelMap pureUnaryP ![b]})
    {k₀ : ℕ} (u' : Fin k₀ → A) (v' : Fin k₀ → B) (heq' : ∀ i j, u' i = u' j ↔ v' i = v' j)
    (hrel' : ∀ i, Structure.RelMap pureUnaryP ![u' i] ↔ Structure.RelMap pureUnaryP ![v' i])
    (x : A) :
    let us : Fin (k₀ + 1) → A := Fin.snoc u' x
    ∃ y : B, let vs : Fin (k₀ + 1) → B := Fin.snoc v' y
      (∀ i j, us i = us j ↔ vs i = vs j) ∧
      (∀ i, Structure.RelMap pureUnaryP ![us i] ↔ Structure.RelMap pureUnaryP ![vs i]) := by
  classical
  by_cases hhit : ∃ i : Fin k₀, u' i = x
  · obtain ⟨i₀, rfl⟩ := hhit
    refine ⟨v' i₀, fun a b ↦ ?_, fun a ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · simp
      · simpa using heq' i₀ b'
      · simpa using heq' a' i₀
      · simpa using heq' a' b'
    · refine Fin.lastCases (by simpa using hrel' i₀) (fun a' ↦ by simpa using hrel' a') a
  · push Not at hhit
    have hex : ∃ y : B, y ∉ Set.range v' ∧
        (Structure.RelMap pureUnaryP ![x] ↔ Structure.RelMap pureUnaryP ![y]) := by
      by_cases hx : Structure.RelMap pureUnaryP ![x]
      · obtain ⟨y, hyP, hyR⟩ := ((Set.infinite_coe_iff.mp hBP).sdiff (Set.finite_range v')).nonempty
        exact ⟨y, hyR, by simpa [hx] using Set.mem_ofPred_eq.mp hyP⟩
      · obtain ⟨y, hyP, hyR⟩ := ((Set.infinite_coe_iff.mp hBN).sdiff (Set.finite_range v')).nonempty
        exact ⟨y, hyR, by simpa [hx] using Set.mem_ofPred_eq.mp hyP⟩
    obtain ⟨y, hyR, hyP⟩ := hex
    have hy_ne : ∀ i : Fin k₀, v' i ≠ y := fun i h ↦ hyR ⟨i, h⟩
    refine ⟨y, fun a b ↦ ?_, fun a ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · simp
      · simpa [eq_comm] using iff_of_false (hhit b').symm (hy_ne b').symm
      · simp [hhit a', hy_ne a']
      · simpa using heq' a' b'
    · refine Fin.lastCases (by simpa using hyP) (fun a' ↦ by simpa using hrel' a') a

private lemma splitUnary_boundedFormula_realize_iff {M : Type w₁} {N : Type w₂}
    [pureUnaryLang.Structure M] [pureUnaryLang.Structure N]
    (hMP : Infinite {m : M | Structure.RelMap pureUnaryP ![m]})
    (hMN : Infinite {m : M | ¬ Structure.RelMap pureUnaryP ![m]})
    (hNP : Infinite {n : N | Structure.RelMap pureUnaryP ![n]})
    (hNN : Infinite {n : N | ¬ Structure.RelMap pureUnaryP ![n]}) :
    ∀ {k : ℕ} (φ : pureUnaryLang.BoundedFormula Empty k) (u : Fin k → M) (v : Fin k → N),
      (∀ i j : Fin k, u i = u j ↔ v i = v j) →
      (∀ i : Fin k, Structure.RelMap pureUnaryP ![u i] ↔ Structure.RelMap pureUnaryP ![v i]) →
      (φ.Realize Empty.elim u ↔ φ.Realize Empty.elim v) := by
  intro k φ
  induction φ with
  | falsum => intro _ _ _ _; rfl
  | equal t₁ t₂ =>
    intro u v heq _
    rcases t₁ with ⟨e | i⟩ | f; · exact Empty.elim e
    · rcases t₂ with ⟨e' | j⟩ | f'; · exact Empty.elim e'
      · dsimp [_root_.FirstOrder.Language.BoundedFormula.Realize]; simpa using heq i j
      · exact Empty.elim f'
    · exact Empty.elim f
  | @rel _ l R ts =>
    intro u v _ hrel
    cases R
    rcases hts : ts 0 with ⟨e | i⟩ | f
    · exact Empty.elim e
    · change (Structure.RelMap pureUnaryP fun j ↦ (ts j).realize (Sum.elim Empty.elim u)) ↔
        (Structure.RelMap pureUnaryP fun j ↦ (ts j).realize (Sum.elim Empty.elim v))
      rw [show (fun j : Fin 1 ↦ (ts j).realize (Sum.elim Empty.elim u)) = ![u i] from
          funext fun j ↦ by fin_cases j; simp [hts],
        show (fun j : Fin 1 ↦ (ts j).realize (Sum.elim Empty.elim v)) = ![v i] from
          funext fun j ↦ by fin_cases j; simp [hts] ]
      exact hrel i
    · exact Empty.elim f
  | imp _ _ ih₁ ih₂ => intro u v heq hrel; exact imp_congr (ih₁ u v heq hrel) (ih₂ u v heq hrel)
  | @all k₀ ψ ih =>
    intro u v heq hrel
    simp only [_root_.FirstOrder.Language.BoundedFormula.realize_all]
    constructor
    · intro h y
      obtain ⟨x, heqx, hrelx⟩ := splitUnary_step hMP hMN v u
        (fun i j ↦ (heq i j).symm) (fun i ↦ (hrel i).symm) y
      exact (ih (Fin.snoc u x) (Fin.snoc v y)
        (fun i j ↦ (heqx i j).symm) (fun i ↦ (hrelx i).symm)).mp (h x)
    · intro h x
      obtain ⟨y, heqy, hrely⟩ := splitUnary_step hNP hNN u v heq hrel x
      exact (ih (Fin.snoc u x) (Fin.snoc v y) heqy hrely).mpr (h y)

private lemma splitUnary_model_of_infinite {M : Type w} [pureUnaryLang.Structure M]
    (hP : Infinite {m : M | Structure.RelMap pureUnaryP ![m]})
    (hNP : Infinite {m : M | ¬ Structure.RelMap pureUnaryP ![m]}) : M ⊨ splitUnaryTheory := by
  let _ : pureUnaryLang.Structure (ℕ ⊕ ℕ) := pureUnaryStructure (ℕ ⊕ ℕ) {x | x.isLeft}
  let e1 : ℕ ≃ {m : ℕ ⊕ ℕ | Structure.RelMap pureUnaryP ![m]} :=
    { toFun := fun n ↦ ⟨.inl n, by simp⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with | .inl n => n | .inr _ => absurd hx (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢ }
  let e2 : ℕ ≃ {m : ℕ ⊕ ℕ | ¬ Structure.RelMap pureUnaryP ![m]} :=
    { toFun := fun n ↦ ⟨.inr n, by simp⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with | .inr n => n | .inl _ => absurd (by simp) hx
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢ }
  have h1 := (_root_.Equiv.infinite_iff e1).mp (inferInstance : Infinite ℕ)
  have h2 := (_root_.Equiv.infinite_iff e2).mp (inferInstance : Infinite ℕ)
  have heq : M ≅[pureUnaryLang] (ℕ ⊕ ℕ) := by
    rw [_root_.FirstOrder.Language.ElementarilyEquivalent, Set.ext_iff]; intro σ
    simp only [mem_completeTheory, _root_.FirstOrder.Language.Sentence.Realize,
      _root_.FirstOrder.Language.Formula.Realize]
    convert splitUnary_boundedFormula_realize_iff hP hNP h1 h2 σ
      Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  rw [splitUnaryTheory_eq]
  exact heq.theory_model_iff.mpr inferInstance

private def uliftSumLeftEquiv {α : Type u'} {β : Type v'} :
    {x : ULift.{w} (α ⊕ β) | x.down.isLeft} ≃ α where
  toFun | ⟨⟨.inl a⟩, _⟩ => a | ⟨⟨.inr _⟩, h⟩ => absurd h (by simp)
  invFun a := ⟨⟨.inl a⟩, rfl⟩
  left_inv := fun ⟨⟨x⟩, hx⟩ ↦ by cases x <;> simp at hx ⊢
  right_inv _ := rfl

private def uliftSumRightEquiv {α : Type u'} {β : Type v'} :
    {x : ULift.{w} (α ⊕ β) | ¬ x.down.isLeft} ≃ β where
  toFun | ⟨⟨.inr b⟩, _⟩ => b | ⟨⟨.inl _⟩, h⟩ => absurd (by simp) h
  invFun b := ⟨⟨.inr b⟩, by simp⟩
  left_inv := fun ⟨⟨x⟩, hx⟩ ↦ by cases x <;> simp at hx ⊢
  right_inv _ := rfl

/-- `Theory.splitUnaryTheory` is NOT relatively `ω`-categorical over `P`. -/
theorem not_isRelativelyOmegaCategorical_splitUnaryTheory :
    ¬ IsRelativelyKappaCategorical splitUnaryTheory pureUnaryP (ℵ₀ : _root_.Cardinal.{w}) := by
  intro hcat
  let M₁ := ULift.{w} (ℕ ⊕ ℕ); let M₂ := ULift.{w} (ℕ ⊕ (ℕ → Bool))
  let _ : pureUnaryLang.Structure M₁ := pureUnaryStructure M₁ {m | m.down.isLeft}
  let _ : pureUnaryLang.Structure M₂ := pureUnaryStructure M₂ {m | m.down.isLeft}
  have eP₁ : {m : M₁ | Structure.RelMap pureUnaryP ![m]} ≃ ℕ := uliftSumLeftEquiv
  have eP₂ : {m : M₂ | Structure.RelMap pureUnaryP ![m]} ≃ ℕ := uliftSumLeftEquiv
  have hP₁ := (_root_.Equiv.infinite_iff eP₁).mpr (inferInstance : Infinite ℕ)
  have hP₂ := (_root_.Equiv.infinite_iff eP₂).mpr (inferInstance : Infinite ℕ)
  have hNP₁ : Infinite {m : M₁ | ¬ Structure.RelMap pureUnaryP ![m]} :=
    (_root_.Equiv.infinite_iff uliftSumRightEquiv).mpr (inferInstance : Infinite ℕ)
  have hNP₂ : Infinite {m : M₂ | ¬ Structure.RelMap pureUnaryP ![m]} :=
    (_root_.Equiv.infinite_iff uliftSumRightEquiv).mpr (inferInstance : Infinite (ℕ → Bool))
  have hM₁ : M₁ ⊨ splitUnaryTheory := splitUnary_model_of_infinite hP₁ hNP₁
  have hM₂ : M₂ ⊨ splitUnaryTheory := splitUnary_model_of_infinite hP₂ hNP₂
  have hc₁ : #(pCarrier pureUnaryP M₁) = (ℵ₀ : _root_.Cardinal.{w}) := by
    have hl := _root_.Cardinal.lift_mk_eq'.mpr ⟨eP₁⟩
    rw [pCarrier_def]
    simpa [_root_.Cardinal.lift_id', _root_.Cardinal.mk_nat, _root_.Cardinal.lift_aleph0] using hl
  have hc₂ : #(pCarrier pureUnaryP M₂) = (ℵ₀ : _root_.Cardinal.{w}) := by
    have hl := _root_.Cardinal.lift_mk_eq'.mpr ⟨eP₂⟩
    rw [pCarrier_def]
    simpa [_root_.Cardinal.lift_id', _root_.Cardinal.mk_nat, _root_.Cardinal.lift_aleph0] using hl
  let e12 := eP₁.trans eP₂.symm
  let f : pSubstructure pureUnaryP M₁ ≃[pureUnaryLang] pSubstructure pureUnaryP M₂ :=
    { toFun := fun x ↦ ⟨(e12 ⟨x.1, mem_pSubstructure.mp x.2⟩).1,
        mem_pSubstructure.mpr (e12 ⟨x.1, mem_pSubstructure.mp x.2⟩).2⟩
      invFun := fun y ↦ ⟨(e12.symm ⟨y.1, mem_pSubstructure.mp y.2⟩).1,
        mem_pSubstructure.mpr (e12.symm ⟨y.1, mem_pSubstructure.mp y.2⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (congrArg Subtype.val (e12.symm_apply_apply _))
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (congrArg Subtype.val (e12.apply_symm_apply _))
      map_fun' := fun {_} fn ↦ Empty.elim fn
      map_rel' := fun {n} R x ↦ by
        cases R
        have hx0 : Structure.RelMap pureUnaryP ![(x 0).1] := mem_pSubstructure.mp (x 0).2
        have hy0 : Structure.RelMap pureUnaryP ![(e12 ⟨(x 0).1, hx0⟩).1] :=
          (e12 ⟨(x 0).1, hx0⟩).2
        have hx' : (fun i : Fin 1 ↦ (x i).1) = ![(x 0).1] :=
          funext fun i ↦ by fin_cases i; rfl
        have hy' : (fun i : Fin 1 ↦ (e12 ⟨(x i).1, mem_pSubstructure.mp (x i).2⟩).1) =
            ![(e12 ⟨(x 0).1, hx0⟩).1] := funext fun i ↦ by fin_cases i; rfl
        change Structure.RelMap pureUnaryP
            (fun i ↦ (e12 ⟨(x i).1, mem_pSubstructure.mp (x i).2⟩).1) ↔
          Structure.RelMap pureUnaryP (fun i ↦ (x i).1)
        rw [hy', hx']; exact iff_of_true hy0 hx0 }
  obtain ⟨F, _⟩ := hcat M₁ M₂ hc₁ hc₂ f
  have hmk1 : #M₁ = (ℵ₀ : _root_.Cardinal.{w}) := by simp [M₁]
  have hlt : (ℵ₀ : _root_.Cardinal.{w}) < #M₂ := by
    have h2 : (ℵ₀ : _root_.Cardinal.{0}) < #(ℕ → Bool) := by
      simpa using _root_.Cardinal.cantor (ℵ₀ : _root_.Cardinal.{0})
    have hlift : (ℵ₀ : _root_.Cardinal.{w}) < _root_.Cardinal.lift.{w} #(ℕ → Bool) := by
      simpa [_root_.Cardinal.lift_aleph0] using _root_.Cardinal.lift_strictMono h2
    exact hlift.trans_le (_root_.Cardinal.mk_le_of_injective (f := fun g : ULift.{w} (ℕ → Bool) ↦
      ULift.up (.inr g.down)) fun a b h ↦ by cases a; cases b; cases h; rfl)
  exact ne_of_lt hlt (hmk1.symm.trans (_root_.Cardinal.mk_congr F.toEquiv))

/-- `Theory.splitUnaryTheory` is NOT relatively categorical over `P`. -/
theorem not_isRelativelyCategorical_splitUnaryTheory :
    ¬ IsRelativelyCategorical.{0, 0, w} splitUnaryTheory pureUnaryP :=
  fun h ↦ not_isRelativelyOmegaCategorical_splitUnaryTheory
    (h.isRelativelyKappaCategorical (ℵ₀ : _root_.Cardinal.{w}))

end Theory

end Witnesses

end FirstOrder.Language

end PaperLib
