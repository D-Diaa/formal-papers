module

public import PaperLib.Algebra.Universal.DefinableFactor.Basic
public import PaperLib.ModelTheory.Semantics.ExistentialNormalForm

/-!
# Primitive Positive Formulas, Mal'cev Chain Specifications, and Vaggione–Sánchez Terraf Equivalence

Primitive positive first-order formulas (`BoundedFormula.IsPrimitivePositive`), syntactic Mal'cev
chain specifications (`MalcevChainSpec`) and their prenex primitive-positive defining formulas
`MalcevChainSpec.toFormula`, Mal'cev chain soundness and completeness for finitely generated
congruences (`mem_conGenSet_range_iff_exists_malcevChainSpec`), primitive-positive definable factor
congruences (`DefinesPrimitivePositiveFactorCongruences`, `HasPrimitivePositiveFactorCongruences`),
universe-polymorphic transfer across arbitrary carrier universes
(`DefinesPrimitivePositiveFactorCongruences.realize_prod_iff_of_modelsFinEquations`), the
Vaggione–Sánchez Terraf equivalence between compact, primitive-positive, positive, and
surjective-preserved definable factor congruences
(`IsEquationalVariety.hasCompactFactorCongruencesClass_tfae`), the implication from compact (and
primitive-positive definable) factor congruences to Boolean factor congruences
(`HasCompactFactorCongruencesClass.hasBooleanFactorCongruencesClass`), and concrete witnesses on
`mulZeroOneVariety`, `(ℤ, ·, 0, 1)`, and `majorityVariety`.

## Main declarations

- `BoundedFormula.IsPrimitivePositive`, `BoundedFormula.isPrimitivePositive_top`,
  `BoundedFormula.not_isPrimitivePositive_bot`, `BoundedFormula.IsAtomic.isPrimitivePositive`,
  `BoundedFormula.IsConjAtoms.isPrimitivePositive`, `BoundedFormula.IsPrimitivePositive.exsK`,
  `BoundedFormula.IsPrimitivePositive.isPositiveExistential`,
  `BoundedFormula.IsPrimitivePositive.isPositive`,
  `BoundedFormula.IsPrimitivePositive.isStrictHorn`, `BoundedFormula.IsPrimitivePositive.isHorn`,
  `BoundedFormula.IsPrimitivePositive.isSurjectiveHomPreserved`,
  `BoundedFormula.IsPrimitivePositive.realize_hom`,
  `Formula.realize_hom_of_isPrimitivePositive`,
  `BoundedFormula.IsPrimitivePositive.realize_prod_iff`,
  `Formula.realize_prod_iff_of_isPrimitivePositive`.
- `MalcevChainSpec`, `MalcevChainSpec.Realizes`, `MalcevChainSpec.toMatrix`,
  `MalcevChainSpec.toFormula`, `MalcevChainSpec.isPrimitivePositive_toFormula`,
  `MalcevChainSpec.isExistential_toFormula`, `MalcevChainSpec.realize_toFormula_iff`,
  `mem_conGenSet_range_iff_exists_malcevChainSpec`.
- `DefinesPrimitivePositiveFactorCongruences`, `HasPrimitivePositiveFactorCongruences`,
  `DefinesClosedPrimitivePositiveFactorCongruences`, `HasClosedPrimitivePositiveFactorCongruences`.
- `FreeAlgebra.liftOfModelsFinEquations`,
  `DefinesPrimitivePositiveFactorCongruences.realize_prod_iff_of_modelsFinEquations`,
  `DefinesPrimitivePositiveFactorCongruences.modelsFinEquations`,
  `HasPrimitivePositiveFactorCongruences.modelsFinEquations`,
  `HasCompactFactorCongruencesClass.modelsFinEquations`.
- `HasCompactFactorCongruencesClass.hasPrimitivePositiveFactorCongruences`,
  `IsEquationalVariety.hasCompactFactorCongruencesClass_iff_hasPrimitivePositiveFactorCongruences`,
  `IsEquationalVariety.hasCompactFactorCongruencesClass_iff_hasPositiveDefinableFactorCongruences`,
  `IsEquationalVariety`
  `.hasCompactFactorCongruencesClass_iff_hasSurjectivePreservedFactorCongruences`,
  `IsEquationalVariety.hasCompactFactorCongruencesClass_tfae`.
- `HasPrimitivePositiveFactorCongruences.hasBooleanFactorCongruencesClass`,
  `HasCompactFactorCongruencesClass.hasBooleanFactorCongruencesClass`.
- `hasClosedPrimitivePositiveFactorCongruences_mulZeroOneVariety`,
  `hasPrimitivePositiveFactorCongruences_mulZeroOneVariety`,
  `hasBooleanFactorCongruencesClass_mulZeroOneVariety`, `exists_malcevChainSpec_int_one_pair`,
  `not_exists_malcevChainSpec_int_zero_pair`, `not_hasDefinableFactorCongruences_majorityVariety`,
  `not_hasPrimitivePositiveFactorCongruences_majorityVariety`.
-/

@[expose] public section

universe u v w w' w₁ w₂ u'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### 1. Primitive Positive Formulas: Closure, Homomorphism Preservation, and Products -/

namespace BoundedFormula

section PrimitivePositiveDefs
variable {L : Language.{u, v}} {α : Type u'} {n : ℕ}

/-- A bounded `L`-formula is *primitive positive* if it belongs to the smallest family across all
bound arities containing `⊤` and atomic formulas and closed under binary conjunction `⊓` and
existential quantification `ex`. -/
inductive IsPrimitivePositive {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Verum `⊤` is primitive positive. -/
  | top {n : ℕ} : IsPrimitivePositive (⊤ : L.BoundedFormula α n)
  /-- Every atomic bounded formula is primitive positive. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsPrimitivePositive φ
  /-- Primitive positive formulas are closed under binary conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsPrimitivePositive φ) (hψ : IsPrimitivePositive ψ) : IsPrimitivePositive (φ ⊓ ψ)
  /-- Primitive positive formulas are closed under existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)}
      (hφ : IsPrimitivePositive φ) : IsPrimitivePositive φ.ex

/-- Verum `⊤` is primitive positive. -/
@[simp] theorem isPrimitivePositive_top :
    (⊤ : L.BoundedFormula α n).IsPrimitivePositive := .top

/-- Falsum `⊥` is not primitive positive. -/
theorem not_isPrimitivePositive_bot : ¬ (⊥ : L.BoundedFormula α n).IsPrimitivePositive := by
  intro h; cases h with | of_isAtomic ha => cases ha

/-- Every atomic bounded formula is primitive positive. -/
theorem IsAtomic.isPrimitivePositive {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    φ.IsPrimitivePositive := .of_isAtomic h

/-- Every conjunction of atoms is primitive positive. -/
theorem IsConjAtoms.isPrimitivePositive {φ : L.BoundedFormula α n} (h : φ.IsConjAtoms) :
    φ.IsPrimitivePositive :=
  IsConjAtoms.recOn h .top (fun ha ↦ .of_isAtomic ha) fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂

/-- Iterated existential prefix `exsK k` preserves `IsPrimitivePositive`. -/
theorem IsPrimitivePositive.exsK {k : ℕ} {φ : L.BoundedFormula α (n + k)}
    (hφ : φ.IsPrimitivePositive) : (exsK k φ).IsPrimitivePositive := by
  induction k with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.ex

/-- Every primitive positive bounded formula is positive existential. -/
theorem IsPrimitivePositive.isPositiveExistential {φ : L.BoundedFormula α n}
    (hφ : φ.IsPrimitivePositive) : φ.IsPositiveExistential :=
  IsPrimitivePositive.recOn hφ .top (fun ha ↦ .of_isAtomic ha)
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ ih ↦ ih.ex

/-- Every primitive positive bounded formula is positive. -/
theorem IsPrimitivePositive.isPositive {φ : L.BoundedFormula α n}
    (hφ : φ.IsPrimitivePositive) : φ.IsPositive :=
  hφ.isPositiveExistential.isPositive

/-- Every primitive positive bounded formula is strict Horn. -/
theorem IsPrimitivePositive.isStrictHorn {φ : L.BoundedFormula α n}
    (hφ : φ.IsPrimitivePositive) : φ.IsStrictHorn :=
  IsPrimitivePositive.recOn hφ .top (fun ha ↦ .of_isAtomic ha)
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ ih ↦ ih.ex

/-- Every primitive positive bounded formula is Horn. -/
theorem IsPrimitivePositive.isHorn {φ : L.BoundedFormula α n}
    (hφ : φ.IsPrimitivePositive) : φ.IsHorn :=
  hφ.isStrictHorn.isHorn

/-- Every primitive positive `L`-formula is preserved forward along surjective `L`-homomorphisms. -/
theorem IsPrimitivePositive.isSurjectiveHomPreserved {Φ : L.Formula α}
    (hΦ : Φ.IsPrimitivePositive) : Formula.IsSurjectiveHomPreserved.{u, v, w, u'} Φ :=
  hΦ.isPositiveExistential.isSurjectiveHomPreserved
end PrimitivePositiveDefs

section PrimitivePositiveClosure
variable {L : Language.{u, v}} {α β : Type*} {l m n : ℕ}
/-- Primitive positive formulas are closed under free-variable relabeling. -/
theorem IsPrimitivePositive.relabel {k : ℕ} {φ : L.BoundedFormula α k}
    (hφ : φ.IsPrimitivePositive) (g : α → β ⊕ Fin m) : (φ.relabel g).IsPrimitivePositive :=
  IsPrimitivePositive.recOn hφ .top (fun ha ↦ .of_isAtomic (ha.relabel g))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ ih ↦ by rw [relabel_ex]; exact ih.ex

/-- Primitive positive formulas are closed under bound-slot weakening `BoundedFormula.castLE`. -/
theorem IsPrimitivePositive.castLE {φ : L.BoundedFormula α l} (hφ : φ.IsPrimitivePositive) :
    ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsPrimitivePositive :=
  IsPrimitivePositive.recOn
    (motive := @fun l φ _ ↦ ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsPrimitivePositive) hφ
    .top (fun ha ↦ .of_isAtomic ha.castLE) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ ih ↦ ih.ex

/-- Primitive positive formulas are closed under bound-slot lifting `BoundedFormula.liftAt`. -/
theorem IsPrimitivePositive.liftAt {k : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsPrimitivePositive) : (φ.liftAt k m).IsPrimitivePositive :=
  IsPrimitivePositive.recOn hφ .top (fun ha ↦ .of_isAtomic ha.liftAt)
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ ih ↦ ih.castLE.ex

/-- Primitive positive formulas are closed under free-variable term substitution. -/
theorem IsPrimitivePositive.subst {φ : L.BoundedFormula α n} (hφ : φ.IsPrimitivePositive)
    (tf : α → L.Term β) : (φ.subst tf).IsPrimitivePositive :=
  IsPrimitivePositive.recOn hφ .top (fun ha ↦ .of_isAtomic (isAtomic_subst_iff.mpr ha))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ ih ↦ ih.ex

private lemma isExistential_relabel {k : ℕ} {φ : L.BoundedFormula α k}
    (hφ : φ.IsExistential) (g : α → β ⊕ Fin m) : (φ.relabel g).IsExistential :=
  IsExistential.recOn hφ (fun hqf ↦ (hqf.relabel g).isExistential)
    fun _ ih ↦ by rw [relabel_ex]; exact ih.ex
end PrimitivePositiveClosure

section PrimitivePositiveSemantics
variable {L : Language.{u, v}} {α : Type u'} {n : ℕ}

/-- Every primitive positive bounded `L`-formula is preserved forward unconditionally along any
`L`-homomorphism `f : M → N`. -/
theorem IsPrimitivePositive.realize_hom {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [HomClass L F M N] {φ : L.BoundedFormula α n}
    (hφ : φ.IsPrimitivePositive) (f : F) {v : α → M} {xs : Fin n → M} :
    φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) :=
  hφ.isPositiveExistential.realize_hom f

private lemma snoc_prod {A : Type w} {B : Type w'} {n : ℕ}
    (xsA : Fin n → A) (xsB : Fin n → B) (a : A) (b : B) :
    Fin.snoc (fun i ↦ (xsA i, xsB i)) (a, b) =
      fun i ↦ ((Fin.snoc xsA a : Fin (n + 1) → A) i, (Fin.snoc xsB b : Fin (n + 1) → B) i) :=
  funext (Fin.lastCases (by simp) fun i ↦ by simp)

/-- **Direct-Product Factorization of Primitive Positive Formulas**: a primitive positive bounded
`L`-formula holds in a binary product `A × B` if and only if it holds in both `A` and `B`, with no
nonemptiness assumptions on `A` or `B`. -/
theorem IsPrimitivePositive.realize_prod_iff {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {φ : L.BoundedFormula α n} (hφ : φ.IsPrimitivePositive)
    {vA : α → A} {vB : α → B} {xsA : Fin n → A} {xsB : Fin n → B} :
    φ.Realize (fun a ↦ (vA a, vB a)) (fun i ↦ (xsA i, xsB i)) ↔
      φ.Realize vA xsA ∧ φ.Realize vB xsB := by
  refine ⟨fun h ↦ ⟨hφ.realize_hom (Hom.fst L A B) h, hφ.realize_hom (Hom.snd L A B) h⟩, ?_⟩
  induction hφ with
  | top => intro _; exact realize_top.mpr trivial
  | of_isAtomic ha =>
    exact (ha.realize_prod (fun a ↦ (vA a, vB a)) (fun i ↦ (xsA i, xsB i))).mpr
  | inf _ _ ih₁ ih₂ =>
    rintro ⟨hA, hB⟩
    exact realize_inf.mpr ⟨ih₁ ⟨(realize_inf.mp hA).1, (realize_inf.mp hB).1⟩,
      ih₂ ⟨(realize_inf.mp hA).2, (realize_inf.mp hB).2⟩⟩
  | ex _ ih =>
    rintro ⟨hA, hB⟩
    obtain ⟨a, ha⟩ := realize_ex.mp hA
    obtain ⟨b, hb⟩ := realize_ex.mp hB
    exact realize_ex.mpr ⟨(a, b), by rw [snoc_prod]; exact ih ⟨ha, hb⟩⟩

end PrimitivePositiveSemantics
end BoundedFormula

section FormulaPrimitivePositive
variable {L : Language.{u, v}} {α : Type u'}
/-- Every primitive positive `L`-formula is preserved forward along any `L`-homomorphism. -/
theorem Formula.realize_hom_of_isPrimitivePositive {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [HomClass L F M N]
    {φ : L.Formula α} (hφ : φ.IsPrimitivePositive) (f : F) {v : α → M} (h : φ.Realize v) :
    φ.Realize (f ∘ v) :=
  Formula.realize_hom_of_isPositiveExistential hφ.isPositiveExistential f h

/-- A primitive positive `L`-formula holds in a binary product `A × B` if and only if it holds in
both `A` and `B`, with no nonemptiness assumptions on `A` or `B`. -/
theorem Formula.realize_prod_iff_of_isPrimitivePositive {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {φ : L.Formula α} (hφ : φ.IsPrimitivePositive)
    {vA : α → A} {vB : α → B} :
    φ.Realize (fun a ↦ (vA a, vB a)) ↔ φ.Realize vA ∧ φ.Realize vB := by
  have hxs : (fun i : Fin 0 ↦ ((default : Fin 0 → A) i, (default : Fin 0 → B) i)) = default :=
    funext fun i ↦ i.elim0
  simpa only [Formula.Realize, hxs] using
    hφ.realize_prod_iff (vA := vA) (vB := vB) (xsA := default) (xsB := default)
end FormulaPrimitivePositive

/-! ### 2. Mal'cev Chain Specifications and Prenex Formulas `Φ_Σ` -/

section MalcevChains

/-- A syntactic *Mal'cev chain specification* over `k` generating pairs in language `L`, recording
chain length `len`, shared parameter count `paramCount`, step pair indices `genIdx`, step
orientations `dir`, and step terms `terms`. -/
structure MalcevChainSpec (L : Language.{u, v}) (k : ℕ) : Type u where
  /-- Number of Mal'cev polynomial translation steps in the chain. -/
  len : ℕ
  /-- Number of shared polynomial parameters across the chain. -/
  paramCount : ℕ
  /-- Index `ι(s) : Fin k` of the generating pair used at step `s`. -/
  genIdx : Fin len → Fin k
  /-- Orientation `ε(s) : Bool` (`false` forward, `true` reversed) at step `s`. -/
  dir : Fin len → Bool
  /-- Unary polynomial step term `t_s(z, u₀, ..., u_{paramCount - 1})` at step `s`. -/
  terms : Fin len → L.Term (Unit ⊕ Fin paramCount)

namespace MalcevChainSpec
variable {L : Language.{u, v}} {k : ℕ}

/-- Semantic realization of a Mal'cev chain specification `σ` at endpoints `x, y : M` and indexed
generating-pair endpoints `g : Fin k × Bool → M`. -/
def Realizes (σ : MalcevChainSpec L k) {M : Type w} [L.Structure M]
    (x y : M) (g : Fin k × Bool → M) : Prop :=
  ∃ (w : Fin (σ.len + 1) → M) (p : Fin σ.paramCount → M),
    w 0 = x ∧ w (Fin.last σ.len) = y ∧
    ∀ s : Fin σ.len,
      w s.castSucc = (σ.terms s).realize (Sum.elim (fun _ ↦ g (σ.genIdx s, σ.dir s)) p) ∧
      w s.succ = (σ.terms s).realize (Sum.elim (fun _ ↦ g (σ.genIdx s, !σ.dir s)) p)

/-- Definitional unfolding of `MalcevChainSpec.Realizes`. -/
theorem realizes_def (σ : MalcevChainSpec L k) {M : Type w} [L.Structure M]
    (x y : M) (g : Fin k × Bool → M) :
    σ.Realizes x y g =
      (∃ (w : Fin (σ.len + 1) → M) (p : Fin σ.paramCount → M),
        w 0 = x ∧ w (Fin.last σ.len) = y ∧
        ∀ s : Fin σ.len,
          w s.castSucc = (σ.terms s).realize (Sum.elim (fun _ ↦ g (σ.genIdx s, σ.dir s)) p) ∧
          w s.succ = (σ.terms s).realize (Sum.elim (fun _ ↦ g (σ.genIdx s, !σ.dir s)) p)) := rfl

@[grind =] theorem realizes_iff {σ : MalcevChainSpec L k} {M : Type w} [L.Structure M]
    {x y : M} {g : Fin k × Bool → M} :
    σ.Realizes x y g ↔
      ∃ (w : Fin (σ.len + 1) → M) (p : Fin σ.paramCount → M),
        w 0 = x ∧ w (Fin.last σ.len) = y ∧
        ∀ s : Fin σ.len,
          w s.castSucc = (σ.terms s).realize (Sum.elim (fun _ ↦ g (σ.genIdx s, σ.dir s)) p) ∧
          w s.succ = (σ.terms s).realize (Sum.elim (fun _ ↦ g (σ.genIdx s, !σ.dir s)) p) :=
  Iff.rfl

/-- Quantifier-free conjunction-of-atoms matrix of `MalcevChainSpec.toFormula`, expressing the
endpoint and step equations over `0 + (σ.len + 1 + σ.paramCount)` bound variables. -/
def toMatrix (σ : MalcevChainSpec L k) :
    L.BoundedFormula (Fin 2 ⊕ (Fin k × Bool)) (0 + (σ.len + 1 + σ.paramCount)) :=
  let chainVar (i : Fin (σ.len + 1)) :
      L.Term ((Fin 2 ⊕ (Fin k × Bool)) ⊕ Fin (0 + (σ.len + 1 + σ.paramCount))) :=
    Term.var (Sum.inr (Fin.natAdd 0 (Fin.castAdd σ.paramCount i)))
  let stepTerm (s : Fin σ.len) (b : Bool) :
      L.Term ((Fin 2 ⊕ (Fin k × Bool)) ⊕ Fin (0 + (σ.len + 1 + σ.paramCount))) :=
    (σ.terms s).relabel
      (Sum.elim (fun _ ↦ Sum.inl (Sum.inr (σ.genIdx s, b)))
        (fun j ↦ Sum.inr (Fin.natAdd 0 (Fin.natAdd (σ.len + 1) j))))
  let stepFormula (s : Fin σ.len) :
      L.BoundedFormula (Fin 2 ⊕ (Fin k × Bool)) (0 + (σ.len + 1 + σ.paramCount)) :=
    (chainVar s.castSucc).bdEqual (stepTerm s (σ.dir s)) ⊓
      (chainVar s.succ).bdEqual (stepTerm s (!σ.dir s))
  (chainVar 0).bdEqual (Term.var (Sum.inl (Sum.inl 0))) ⊓
    (chainVar (Fin.last σ.len)).bdEqual (Term.var (Sum.inl (Sum.inl 1))) ⊓
    BoundedFormula.listInf ((List.finRange σ.len).map stepFormula)

/-- Prenex primitive-positive `L`-formula associated to a Mal'cev chain specification `σ`,
existentially quantifying the chain vertices and polynomial parameters over `σ.toMatrix`. -/
def toFormula (σ : MalcevChainSpec L k) : L.Formula (Fin 2 ⊕ (Fin k × Bool)) :=
  BoundedFormula.exsK (n := 0) (σ.len + 1 + σ.paramCount) σ.toMatrix

/-- Definitional unfolding of `MalcevChainSpec.toFormula`. -/
theorem toFormula_def (σ : MalcevChainSpec L k) :
    σ.toFormula = BoundedFormula.exsK (n := 0) (σ.len + 1 + σ.paramCount) σ.toMatrix := rfl

private lemma isConjAtoms_listInf {α : Type*} {n : ℕ} {fs : List (L.BoundedFormula α n)}
    (hfs : ∀ φ ∈ fs, φ.IsConjAtoms) : (BoundedFormula.listInf fs).IsConjAtoms := by
  induction fs with
  | nil => exact .top
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem φ hψ))

private lemma isConjAtoms_toMatrix (σ : MalcevChainSpec L k) : σ.toMatrix.IsConjAtoms := by
  refine ((BoundedFormula.IsAtomic.equal _ _).isConjAtoms.inf
    (BoundedFormula.IsAtomic.equal _ _).isConjAtoms).inf (isConjAtoms_listInf fun ψ hψ ↦ ?_)
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hψ
  exact (BoundedFormula.IsAtomic.equal _ _).isConjAtoms.inf
    (BoundedFormula.IsAtomic.equal _ _).isConjAtoms

private lemma isQF_of_isConjAtoms {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsConjAtoms) : φ.IsQF :=
  BoundedFormula.IsConjAtoms.recOn hφ .top (fun ha ↦ ha.isQF) fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂

/-- Every Mal'cev chain formula `σ.toFormula` is primitive positive. -/
theorem isPrimitivePositive_toFormula (σ : MalcevChainSpec L k) :
    σ.toFormula.IsPrimitivePositive :=
  σ.isConjAtoms_toMatrix.isPrimitivePositive.exsK

/-- Every Mal'cev chain formula `σ.toFormula` is prenex existential. -/
theorem isExistential_toFormula (σ : MalcevChainSpec L k) : σ.toFormula.IsExistential :=
  (isQF_of_isConjAtoms σ.isConjAtoms_toMatrix).exsK_isExistential

private lemma realize_stepTerm {M : Type w} [L.Structure M] (σ : MalcevChainSpec L k)
    (v : Fin 2 ⊕ (Fin k × Bool) → M) (ys : Fin (0 + (σ.len + 1 + σ.paramCount)) → M)
    (s : Fin σ.len) (b : Bool) :
    ((σ.terms s).relabel
        (Sum.elim (fun _ ↦ Sum.inl (Sum.inr (σ.genIdx s, b)))
          (fun j ↦ Sum.inr (Fin.natAdd 0 (Fin.natAdd (σ.len + 1) j))))).realize (Sum.elim v ys) =
      (σ.terms s).realize
        (Sum.elim (fun _ ↦ v (Sum.inr (σ.genIdx s, b)))
          (fun j ↦ ys (Fin.natAdd 0 (Fin.natAdd (σ.len + 1) j)))) := by
  rw [Term.realize_relabel]
  exact congrArg (σ.terms s).realize (funext fun u ↦ by cases u <;> rfl)

/-- `σ.toFormula` holds at `(x, y, g)` in `M` if and only if `(x, y, g)` realizes `σ` in `M`. -/
theorem realize_toFormula_iff {M : Type w} [L.Structure M] (σ : MalcevChainSpec L k)
    (x y : M) (g : Fin k × Bool → M) :
    σ.toFormula.Realize (Sum.elim ![x, y] g) ↔ σ.Realizes x y g := by
  rw [Formula.Realize, toFormula, ← Unique.eq_default (![] : Fin 0 → M),
    BoundedFormula.realize_exsK_zero, realizes_iff]
  constructor
  · rintro ⟨ys, hmat⟩
    refine ⟨fun i ↦ ys (Fin.natAdd 0 (Fin.castAdd σ.paramCount i)),
      fun j ↦ ys (Fin.natAdd 0 (Fin.natAdd (σ.len + 1) j)), ?_, ?_, fun s ↦ ?_⟩
    · exact (BoundedFormula.realize_inf.mp (BoundedFormula.realize_inf.mp hmat).1).1
    · exact (BoundedFormula.realize_inf.mp (BoundedFormula.realize_inf.mp hmat).1).2
    · have hs := (BoundedFormula.realize_listInf _ _ _).mp
        (BoundedFormula.realize_inf.mp hmat).2 _
        (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
      obtain ⟨h1, h2⟩ := BoundedFormula.realize_inf.mp hs
      rw [BoundedFormula.realize_bdEqual, realize_stepTerm] at h1 h2
      exact ⟨h1, h2⟩
  · rintro ⟨w, p, hw0, hwm, hsteps⟩
    let ys : Fin (0 + (σ.len + 1 + σ.paramCount)) → M :=
      fun r ↦ Fin.append w p (Fin.cast (Nat.zero_add _) r)
    have hysW : ∀ i : Fin (σ.len + 1),
        ys (Fin.natAdd 0 (Fin.castAdd σ.paramCount i)) = w i := fun i ↦ by
      have hcast : Fin.cast (Nat.zero_add _) (Fin.natAdd 0 (Fin.castAdd σ.paramCount i)) =
          Fin.castAdd σ.paramCount i := by ext; simp
      simp only [ys, hcast, Fin.append_left]
    have hysP : ∀ j : Fin σ.paramCount,
        ys (Fin.natAdd 0 (Fin.natAdd (σ.len + 1) j)) = p j := fun j ↦ by
      have hcast : Fin.cast (Nat.zero_add _) (Fin.natAdd 0 (Fin.natAdd (σ.len + 1) j)) =
          Fin.natAdd (σ.len + 1) j := by ext; simp
      simp only [ys, hcast, Fin.append_right]
    refine ⟨ys, BoundedFormula.realize_inf.mpr ⟨BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact (hysW 0).trans hw0
    · exact (hysW (Fin.last σ.len)).trans hwm
    · refine (BoundedFormula.realize_listInf _ _ _).mpr fun ψ hψ ↦ ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hψ
      obtain ⟨hs1, hs2⟩ := hsteps s
      refine BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩ <;>
        rw [BoundedFormula.realize_bdEqual, realize_stepTerm]
      · simpa only [Term.realize_var, Sum.elim_inr, hysW, hysP, Sum.elim_inl] using hs1
      · simpa only [Term.realize_var, Sum.elim_inr, hysW, hysP, Sum.elim_inl] using hs2

end MalcevChainSpec

private lemma exists_malcevChainSpec_of_reflTransGen {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k : ℕ} (g : Fin k × Bool → M) {x y : M}
    (h : Relation.ReflTransGen
      (Congruence.MalcevStep L fun u v ↦
        (u, v) ∈ Set.range fun i : Fin k ↦ (g (i, false), g (i, true))) x y) :
    ∃ σ : MalcevChainSpec L k, σ.Realizes x y g := by
  induction h with
  | refl =>
    exact ⟨⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩, fun _ ↦ x, Fin.elim0, rfl, rfl,
      fun s ↦ s.elim0⟩
  | @tail u v _ hstep ih =>
    obtain ⟨σ₁, w₁, p₁, hw0, hwm, hsteps⟩ := ih
    rcases hstep with ⟨q, a, b, hq, hab, rfl, rfl⟩
    obtain ⟨r, t, p₂, ht⟩ := isUnaryPolyOp_iff_exists_term.mp hq
    have hpair : ∃ (i : Fin k) (d : Bool), a = g (i, d) ∧ b = g (i, !d) := by
      rcases hab with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, false, (Prod.mk.inj hi).1.symm, (Prod.mk.inj hi).2.symm⟩
      · exact ⟨i, true, (Prod.mk.inj hi).2.symm, (Prod.mk.inj hi).1.symm⟩
    obtain ⟨i, d, rfl, rfl⟩ := hpair
    let σ : MalcevChainSpec L k :=
      { len := σ₁.len + 1
        paramCount := σ₁.paramCount + r
        genIdx := Fin.snoc σ₁.genIdx i
        dir := Fin.snoc σ₁.dir d
        terms := Fin.snoc
          (fun s ↦ (σ₁.terms s).relabel (Sum.map id (Fin.castAdd r)))
          (t.relabel (Sum.map id (Fin.natAdd σ₁.paramCount))) }
    refine ⟨σ, Fin.snoc w₁ (q (g (i, !d))), Fin.append p₁ p₂, ?_, by simp, fun s ↦ ?_⟩
    · have h0 : (0 : Fin (σ₁.len + 1 + 1)) = (0 : Fin (σ₁.len + 1)).castSucc := by ext; rfl
      rw [h0, Fin.snoc_castSucc, hw0]
    · refine Fin.lastCases ?_ (fun s₀ ↦ ?_) s
      · have hl : (Fin.last σ₁.len).succ = Fin.last (σ₁.len + 1) := by ext; simp
        simp only [σ, Fin.snoc_castSucc, Fin.snoc_last, hl, Term.realize_relabel]
        have hcomp : ∀ z : M, Sum.elim (fun _ : Unit ↦ z) (Fin.append p₁ p₂) ∘
            Sum.map id (Fin.natAdd σ₁.paramCount) = Sum.elim (fun _ ↦ z) p₂ := fun z ↦
          funext fun u ↦ by cases u <;> simp
        rw [hcomp, hcomp, ← ht, ← ht, hwm]; exact ⟨rfl, rfl⟩
      · have hs : s₀.castSucc.succ = s₀.succ.castSucc := by ext; simp
        simp only [σ, hs, Fin.snoc_castSucc, Term.realize_relabel]
        have hcomp : ∀ z : M, Sum.elim (fun _ : Unit ↦ z) (Fin.append p₁ p₂) ∘
            Sum.map id (Fin.castAdd r) = Sum.elim (fun _ ↦ z) p₁ := fun z ↦
          funext fun u ↦ by cases u <;> simp
        rw [hcomp, hcomp]; exact hsteps s₀

/-- **Mal'cev Chain Soundness and Completeness**: `(x, y)` lies in the congruence generated by the
`k` pairs `(g (i, false), g (i, true))` in `M` if and only if some Mal'cev chain formula
`σ.toFormula` holds at `(x, y, g)` in `M`. -/
theorem mem_conGenSet_range_iff_exists_malcevChainSpec {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k : ℕ} (g : Fin k × Bool → M) (x y : M) :
    Congruence.conGenSet (L := L)
        (Set.range fun i : Fin k ↦ (g (i, false), g (i, true))) x y ↔
      ∃ σ : MalcevChainSpec L k, σ.toFormula.Realize (Sum.elim ![x, y] g) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_malcevChainSpec_of_reflTransGen g
      (Congruence.conGenSet_iff_reflTransGen_malcevStep.mp h)
    exact ⟨σ, (σ.realize_toFormula_iff x y g).mpr hσ⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨w, p, hw0, hwm, hsteps⟩ := (σ.realize_toFormula_iff x y g).mp hσ
    let c := Congruence.conGenSet (L := L) (Set.range fun i : Fin k ↦ (g (i, false), g (i, true)))
    have hreach : ∀ r : Fin (σ.len + 1), c (w 0) (w r) := fun r ↦ by
      refine Fin.induction (c.refl (w 0)) (fun s ih ↦ ?_) r
      obtain ⟨hs1, hs2⟩ := hsteps s
      have hpoly : IsUnaryPolyOp L fun z ↦ (σ.terms s).realize (Sum.elim (fun _ ↦ z) p) :=
        isUnaryPolyOp_iff_exists_term.mpr ⟨σ.paramCount, σ.terms s, p, fun _ ↦ rfl⟩
      have hgen : c (g (σ.genIdx s, σ.dir s)) (g (σ.genIdx s, !σ.dir s)) := by
        cases hdir : σ.dir s
        · exact Congruence.le_conGenSet_of_mem ⟨σ.genIdx s, rfl⟩
        · exact c.symm (Congruence.le_conGenSet_of_mem ⟨σ.genIdx s, rfl⟩)
      exact c.trans ih (hs1 ▸ hs2 ▸ hpoly.congr_congruence c hgen)
    exact hw0 ▸ hwm ▸ hreach (Fin.last σ.len)

end MalcevChains

/-! ### 3. Primitive-Positive Definable Factor Congruences -/

section PrimitivePositiveDFC
variable {L : Language.{u, v}}

section Defs
variable (V : Set (Bundled.{w} L.Structure)) {l : ℕ}
/-- `(zeroT, oneT, Φ)` *primitive-positively defines factor congruences* on `V` if `Φ` is both
primitive positive and prenex existential and `(zeroT, oneT, Φ)` defines factor congruences on
`V`. -/
def DefinesPrimitivePositiveFactorCongruences (zeroT oneT : Fin l → L.Term Unit)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) : Prop :=
  Φ.IsPrimitivePositive ∧ Φ.IsExistential ∧ DefinesFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `DefinesPrimitivePositiveFactorCongruences`. -/
theorem definesPrimitivePositiveFactorCongruences_def (zeroT oneT : Fin l → L.Term Unit)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ =
      (Φ.IsPrimitivePositive ∧ Φ.IsExistential ∧ DefinesFactorCongruences V zeroT oneT Φ) := rfl

@[grind =] theorem definesPrimitivePositiveFactorCongruences_iff
    {V : Set (Bundled.{w} L.Structure)} {zeroT oneT : Fin l → L.Term Unit}
    {Φ : L.Formula (Fin 2 ⊕ Fin l)} :
    DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ ↔
      Φ.IsPrimitivePositive ∧ Φ.IsExistential ∧ DefinesFactorCongruences V zeroT oneT Φ := Iff.rfl

/-- `V` has *primitive-positive definable factor congruences*. -/
def HasPrimitivePositiveFactorCongruences : Prop :=
  ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
    DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `HasPrimitivePositiveFactorCongruences V`. -/
theorem hasPrimitivePositiveFactorCongruences_def :
    HasPrimitivePositiveFactorCongruences V =
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ := rfl

@[grind =] theorem hasPrimitivePositiveFactorCongruences_iff
    {V : Set (Bundled.{w} L.Structure)} :
    HasPrimitivePositiveFactorCongruences V ↔
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ := Iff.rfl

/-- Closed tuples `(zeroT, oneT)` and `Φ` *primitive-positively define closed factor congruences*
on `V` if `Φ` is primitive positive and prenex existential and defines closed factor congruences
on `V`. -/
def DefinesClosedPrimitivePositiveFactorCongruences (zeroT oneT : Fin l → L.Term Empty)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) : Prop :=
  Φ.IsPrimitivePositive ∧ Φ.IsExistential ∧ DefinesClosedFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `DefinesClosedPrimitivePositiveFactorCongruences`. -/
theorem definesClosedPrimitivePositiveFactorCongruences_def (zeroT oneT : Fin l → L.Term Empty)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesClosedPrimitivePositiveFactorCongruences V zeroT oneT Φ =
      (Φ.IsPrimitivePositive ∧ Φ.IsExistential ∧
        DefinesClosedFactorCongruences V zeroT oneT Φ) := rfl

@[grind =] theorem definesClosedPrimitivePositiveFactorCongruences_iff
    {V : Set (Bundled.{w} L.Structure)} {zeroT oneT : Fin l → L.Term Empty}
    {Φ : L.Formula (Fin 2 ⊕ Fin l)} :
    DefinesClosedPrimitivePositiveFactorCongruences V zeroT oneT Φ ↔
      Φ.IsPrimitivePositive ∧ Φ.IsExistential ∧
        DefinesClosedFactorCongruences V zeroT oneT Φ := Iff.rfl

/-- `V` has *closed primitive-positive definable factor congruences*. -/
def HasClosedPrimitivePositiveFactorCongruences : Prop :=
  ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
    DefinesClosedPrimitivePositiveFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `HasClosedPrimitivePositiveFactorCongruences V`. -/
theorem hasClosedPrimitivePositiveFactorCongruences_def :
    HasClosedPrimitivePositiveFactorCongruences V =
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesClosedPrimitivePositiveFactorCongruences V zeroT oneT Φ := rfl

@[grind =] theorem hasClosedPrimitivePositiveFactorCongruences_iff
    {V : Set (Bundled.{w} L.Structure)} :
    HasClosedPrimitivePositiveFactorCongruences V ↔
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesClosedPrimitivePositiveFactorCongruences V zeroT oneT Φ := Iff.rfl
end Defs

section Bridges
variable {V : Set (Bundled.{w} L.Structure)} {l : ℕ} {Φ : L.Formula (Fin 2 ⊕ Fin l)}
/-- Primitive-positive definable factor congruences are positive definable factor congruences. -/
theorem DefinesPrimitivePositiveFactorCongruences.definesPositiveFactorCongruences
    {zeroT oneT : Fin l → L.Term Unit}
    (h : DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ) :
    DefinesPositiveFactorCongruences V zeroT oneT Φ := ⟨h.2.2, h.1.isPositive⟩

/-- Primitive-positive definable factor congruences are surjective-preserved. -/
theorem DefinesPrimitivePositiveFactorCongruences.definesSurjectivePreservedFactorCongruences
    {zeroT oneT : Fin l → L.Term Unit}
    (h : DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ) :
    DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ :=
  h.definesPositiveFactorCongruences.definesSurjectivePreservedFactorCongruences

/-- Primitive-positive definable factor congruences imply positive definable factor congruences. -/
theorem HasPrimitivePositiveFactorCongruences.hasPositiveDefinableFactorCongruences
    (h : HasPrimitivePositiveFactorCongruences V) : HasPositiveDefinableFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ⟩ := h; ⟨l, z, o, Φ, hΦ.definesPositiveFactorCongruences⟩

/-- Primitive-positive definable factor congruences imply surjective-preserved definable factor
congruences. -/
theorem HasPrimitivePositiveFactorCongruences.hasSurjectivePreservedFactorCongruences
    (h : HasPrimitivePositiveFactorCongruences V) : HasSurjectivePreservedFactorCongruences V :=
  h.hasPositiveDefinableFactorCongruences.hasSurjectivePreservedFactorCongruences

/-- Primitive-positive definable factor congruences imply definable factor congruences. -/
theorem HasPrimitivePositiveFactorCongruences.hasDefinableFactorCongruences
    (h : HasPrimitivePositiveFactorCongruences V) : HasDefinableFactorCongruences V :=
  h.hasSurjectivePreservedFactorCongruences.hasDefinableFactorCongruences

/-- Over an algebraic language `L`, primitive-positive definable factor congruences on an equational
variety `V` imply compact factor congruences. -/
theorem HasPrimitivePositiveFactorCongruences.hasCompactFactorCongruencesClass [L.IsAlgebraic]
    (h : HasPrimitivePositiveFactorCongruences V) (hV : IsEquationalVariety V) :
    HasCompactFactorCongruencesClass V :=
  h.hasSurjectivePreservedFactorCongruences.hasCompactFactorCongruencesClass hV

/-- Closed primitive-positive definable factor congruences yield unary primitive-positive definable
factor congruences via `closedToUnaryTuple`. -/
theorem DefinesClosedPrimitivePositiveFactorCongruences.definesPrimitivePositiveFactorCongruences
    {zeroT oneT : Fin l → L.Term Empty}
    (h : DefinesClosedPrimitivePositiveFactorCongruences V zeroT oneT Φ) :
    DefinesPrimitivePositiveFactorCongruences V
      (closedToUnaryTuple zeroT) (closedToUnaryTuple oneT) Φ :=
  ⟨h.1, h.2.1,
    (definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
      zeroT oneT Φ).mp h.2.2⟩

/-- Closed primitive-positive definable factor congruences are closed positive definable factor
congruences. -/
theorem DefinesClosedPrimitivePositiveFactorCongruences.definesClosedPositiveFactorCongruences
    {zeroT oneT : Fin l → L.Term Empty}
    (h : DefinesClosedPrimitivePositiveFactorCongruences V zeroT oneT Φ) :
    DefinesClosedPositiveFactorCongruences V zeroT oneT Φ := ⟨h.2.2, h.1.isPositive⟩

/-- Closed primitive-positive definable factor congruences are closed surjective-preserved. -/
theorem DefinesClosedPrimitivePositiveFactorCongruences.definesClosedSurjectivePreserved
    {zeroT oneT : Fin l → L.Term Empty}
    (h : DefinesClosedPrimitivePositiveFactorCongruences V zeroT oneT Φ) :
    DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ :=
  h.definesClosedPositiveFactorCongruences.definesClosedSurjectivePreservedFactorCongruences

/-- Closed primitive-positive definable factor congruences imply unary primitive-positive definable
factor congruences. -/
theorem HasClosedPrimitivePositiveFactorCongruences.hasPrimitivePositiveFactorCongruences
    (h : HasClosedPrimitivePositiveFactorCongruences V) :
    HasPrimitivePositiveFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ⟩ := h
  ⟨l, closedToUnaryTuple z, closedToUnaryTuple o, Φ, hΦ.definesPrimitivePositiveFactorCongruences⟩

/-- Closed primitive-positive definable factor congruences imply closed positive definable factor
congruences. -/
theorem HasClosedPrimitivePositiveFactorCongruences.hasClosedPositiveDefinableFactorCongruences
    (h : HasClosedPrimitivePositiveFactorCongruences V) :
    HasClosedPositiveDefinableFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ⟩ := h; ⟨l, z, o, Φ, hΦ.definesClosedPositiveFactorCongruences⟩

/-- Closed primitive-positive definable factor congruences imply closed surjective-preserved
definable factor congruences. -/
theorem HasClosedPrimitivePositiveFactorCongruences.hasClosedSurjectivePreservedFactorCongruences
    (h : HasClosedPrimitivePositiveFactorCongruences V) :
    HasClosedSurjectivePreservedFactorCongruences V :=
  h.hasClosedPositiveDefinableFactorCongruences.hasClosedSurjectivePreservedFactorCongruences
end Bridges

end PrimitivePositiveDFC

/-! ### 4. Universe-Polymorphic Transfer Across Arbitrary Model Universes -/

section UniversePolymorphicTransfer
variable {L : Language.{u, v}}

/-- Universe-polymorphic lift `FreeAlgebra K α →[L] B` of a valuation `v : α → B` into any model
`B ∈ modelsFinEquations (finEquationalTheory K)` in an arbitrary universe `w'`. -/
def FreeAlgebra.liftOfModelsFinEquations {K : Set (Bundled.{w} L.Structure)} {α : Type u'}
    {B : Bundled.{w'} L.Structure} (hB : B ∈ modelsFinEquations (finEquationalTheory K))
    (v : α → B) : FreeAlgebra K α →[L] B :=
  FreeAlgebra.lift (fun _ _ ht ↦ satisfiesEquation_of_finEquationalTheory hB ht) v

/-- Definitional unfolding of `FreeAlgebra.liftOfModelsFinEquations`. -/
theorem FreeAlgebra.liftOfModelsFinEquations_def {K : Set (Bundled.{w} L.Structure)} {α : Type u'}
    {B : Bundled.{w'} L.Structure} (hB : B ∈ modelsFinEquations (finEquationalTheory K))
    (v : α → B) :
    FreeAlgebra.liftOfModelsFinEquations hB v =
      FreeAlgebra.lift (fun _ _ ht ↦ satisfiesEquation_of_finEquationalTheory hB ht) v := rfl

@[simp, grind =] theorem FreeAlgebra.liftOfModelsFinEquations_quotMk
    {K : Set (Bundled.{w} L.Structure)} {α : Type u'} {B : Bundled.{w'} L.Structure}
    (hB : B ∈ modelsFinEquations (finEquationalTheory K)) (v : α → B) (t : L.Term α) :
    FreeAlgebra.liftOfModelsFinEquations hB v (FreeAlgebra.quotMk K α t) = t.realize v := rfl

@[simp, grind =] theorem FreeAlgebra.liftOfModelsFinEquations_iot
    {K : Set (Bundled.{w} L.Structure)} {α : Type u'} {B : Bundled.{w'} L.Structure}
    (hB : B ∈ modelsFinEquations (finEquationalTheory K)) (v : α → B) (a : α) :
    FreeAlgebra.liftOfModelsFinEquations hB v (FreeAlgebra.iot K α a) = v a := rfl

private def algebraicEmbeddingOfInjective [L.IsAlgebraic] {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : M →[L] N) (hf : Function.Injective f) : M ↪[L] N where
  toFun := f
  inj' := hf
  map_fun' fn x := f.map_fun fn x
  map_rel' {_} r _ := IsEmpty.elim' inferInstance r

/-- **Universe-Polymorphic Transfer**: over an algebraic language `L`, if `(zeroT, oneT, Φ)`
primitive-positively defines factor congruences on an equational variety `V` in universe
`max u w`, then the same defining equivalence holds on `A × B` for models `A, B` of
`finEquationalTheory V` in arbitrary universes `w₁` and `w₂`. -/
theorem DefinesPrimitivePositiveFactorCongruences.realize_prod_iff_of_modelsFinEquations
    [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V)
    {l : ℕ} {zeroT oneT : Fin l → L.Term Unit} {Φ : L.Formula (Fin 2 ⊕ Fin l)}
    (hΦ : DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ)
    {A : Bundled.{w₁} L.Structure} {B : Bundled.{w₂} L.Structure}
    (hA : A ∈ modelsFinEquations (finEquationalTheory V))
    (hB : B ∈ modelsFinEquations (finEquationalTheory V))
    (a c e : A) (b d f : B) :
    Φ.Realize (dfcValuation (a, b) (c, d)
      (prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f))) ↔ a = c := by
  constructor
  · intro hreal
    have hAreal : Φ.Realize (dfcValuation a c (evalUnaryTuple zeroT e)) := by
      have hfst := Formula.realize_hom_of_isPrimitivePositive hΦ.1 (Hom.fst L A B) hreal
      rwa [comp_dfcValuation] at hfst
    obtain ⟨m, ψ, hψ, hΦeq⟩ := hΦ.2.1.exists_exsK_isQF
    rw [hΦeq, Formula.Realize, ← Unique.eq_default (![] : Fin 0 → A),
      BoundedFormula.realize_exsK_zero] at hAreal
    obtain ⟨ys, hys⟩ := hAreal
    let β : Type (max u w) := ULift.{max u w} (Fin 3 ⊕ Fin (0 + m))
    let v₀ : β → A := fun u ↦ match u.down with
      | Sum.inl 0 => a | Sum.inl 1 => c | Sum.inl 2 => e | Sum.inr j => ys j
    let π : FreeAlgebra V β →[L] A := FreeAlgebra.liftOfModelsFinEquations hA v₀
    let θ : L.Congruence (FreeAlgebra V β) := Congruence.ker π
    let Q : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) θ.Quotient
    have hQ : Q ∈ V := hV.quotient_mem (hV.freeAlgebra_mem β) θ
    let ι : Q ↪[L] A := algebraicEmbeddingOfInjective (θ.lift π le_rfl)
      ((Congruence.injective_lift_iff le_rfl).mpr rfl)
    let aQ : Q := θ.quotMk (FreeAlgebra.iot V β ⟨Sum.inl 0⟩)
    let cQ : Q := θ.quotMk (FreeAlgebra.iot V β ⟨Sum.inl 1⟩)
    let eQ : Q := θ.quotMk (FreeAlgebra.iot V β ⟨Sum.inl 2⟩)
    let ysQ : Fin (0 + m) → Q := fun j ↦ θ.quotMk (FreeAlgebra.iot V β ⟨Sum.inr j⟩)
    have hvQ : (ι : Q → A) ∘ dfcValuation aQ cQ (evalUnaryTuple zeroT eQ) =
        dfcValuation a c (evalUnaryTuple zeroT e) := by
      rw [comp_dfcValuation, map_evalUnaryTuple]; rfl
    have hysQ : (ι : Q → A) ∘ ysQ = ys := funext fun _ ↦ rfl
    have hψQ : ψ.Realize (dfcValuation aQ cQ (evalUnaryTuple zeroT eQ)) ysQ :=
      (hψ.realize_embedding ι).mp (by rwa [hvQ, hysQ])
    have hΦQ : Φ.Realize (dfcValuation aQ cQ (evalUnaryTuple zeroT eQ)) := by
      rw [hΦeq, Formula.Realize, ← Unique.eq_default (![] : Fin 0 → Q),
        BoundedFormula.realize_exsK_zero]
      exact ⟨ysQ, hψQ⟩
    exact congrArg ι ((hΦ.2.2.realize_zero_iff hV hQ aQ cQ eQ).mp hΦQ)
  · rintro rfl
    let α₂ : Type (max u w) := ULift.{max u w} (Fin 2)
    let α₃ : Type (max u w) := ULift.{max u w} (Fin 3)
    let A₀ : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) (FreeAlgebra V α₂)
    let B₀ : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) (FreeAlgebra V α₃)
    let a₀ : A₀ := FreeAlgebra.iot V α₂ ⟨0⟩
    let e₀ : A₀ := FreeAlgebra.iot V α₂ ⟨1⟩
    let b₀ : B₀ := FreeAlgebra.iot V α₃ ⟨0⟩
    let d₀ : B₀ := FreeAlgebra.iot V α₃ ⟨1⟩
    let f₀ : B₀ := FreeAlgebra.iot V α₃ ⟨2⟩
    have hbase : Φ.Realize (dfcValuation (a₀, b₀) (a₀, d₀)
        (prodTuple (evalUnaryTuple zeroT e₀) (evalUnaryTuple oneT f₀))) :=
      (hΦ.2.2 A₀ (hV.freeAlgebra_mem α₂) B₀ (hV.freeAlgebra_mem α₃) a₀ a₀ e₀ b₀ d₀ f₀).mpr rfl
    let φA : A₀ →[L] A := FreeAlgebra.liftOfModelsFinEquations hA fun i ↦
      match i.down with | 0 => a | 1 => e
    let φB : B₀ →[L] B := FreeAlgebra.liftOfModelsFinEquations hB fun i ↦
      match i.down with | 0 => b | 1 => d | 2 => f
    let φ : A₀ × B₀ →[L] A × B := (φA.comp (Hom.fst L A₀ B₀)).prod (φB.comp (Hom.snd L A₀ B₀))
    have hpush := Formula.realize_hom_of_isPrimitivePositive hΦ.1 φ hbase
    have hval : (φ : A₀ × B₀ → A × B) ∘
        dfcValuation (a₀, b₀) (a₀, d₀)
          (prodTuple (evalUnaryTuple zeroT e₀) (evalUnaryTuple oneT f₀)) =
        dfcValuation (a, b) (a, d)
          (prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f)) := by
      rw [comp_dfcValuation]
      exact congrArg (dfcValuation (a, b) (a, d)) (funext fun i ↦ Prod.ext
        (congrFun (map_evalUnaryTuple φA zeroT e₀) i) (congrFun (map_evalUnaryTuple φB oneT f₀) i))
    rwa [hval] at hpush

/-- Universe-polymorphic transfer of `DefinesPrimitivePositiveFactorCongruences` from `V` in
universe `max u w` to `modelsFinEquations (finEquationalTheory V)` in any universe `w'`. -/
theorem DefinesPrimitivePositiveFactorCongruences.modelsFinEquations [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V)
    {l : ℕ} {zeroT oneT : Fin l → L.Term Unit} {Φ : L.Formula (Fin 2 ⊕ Fin l)}
    (hΦ : DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ) :
    DefinesPrimitivePositiveFactorCongruences
      (modelsFinEquations.{u, v, w'} (finEquationalTheory V)) zeroT oneT Φ :=
  ⟨hΦ.1, hΦ.2.1, fun _ hA _ hB a c e b d f ↦
    hΦ.realize_prod_iff_of_modelsFinEquations hV hA hB a c e b d f⟩

/-- Universe-polymorphic transfer of `HasPrimitivePositiveFactorCongruences` from `V` in universe
`max u w` to `modelsFinEquations (finEquationalTheory V)` in any universe `w'`. -/
theorem HasPrimitivePositiveFactorCongruences.modelsFinEquations [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V)
    (h : HasPrimitivePositiveFactorCongruences V) :
    HasPrimitivePositiveFactorCongruences
      (modelsFinEquations.{u, v, w'} (finEquationalTheory V)) :=
  let ⟨l, z, o, Φ, hΦ⟩ := h; ⟨l, z, o, Φ, hΦ.modelsFinEquations hV⟩

end UniversePolymorphicTransfer

/-! ### 5. Vaggione–Sánchez Terraf Three-Way Equivalence -/

section VaggioneSanchezTerraf
variable {L : Language.{u, v}} [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)}

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def eventuallyCyclicSubstructure {M : Type (max u w)} [L.Structure M] (c : M) :
    L.Substructure (ULift.{max u w} ℕ → M) where
  carrier := {u | ∃ N : ℕ, ∀ n : ULift.{max u w} ℕ, N ≤ n.down →
    ∃ t : L.Term Unit, t.realize (fun _ ↦ c) = u n}
  fun_mem {r} fn xs hxs := by
    choose b hb using hxs
    refine ⟨Finset.univ.sup b, fun n hn ↦ ?_⟩
    have hstep : ∀ j : Fin r, ∃ t : L.Term Unit, t.realize (fun _ ↦ c) = xs j n :=
      fun j ↦ hb j n ((Finset.le_sup (Finset.mem_univ j)).trans hn)
    choose t ht using hstep
    exact ⟨Term.func fn t,
      by rw [Term.realize_func]; exact congrArg (Structure.funMap fn) (funext ht)⟩

private lemma exists_unary_terms_conGenSet
    (hC : HasCompactFactorCongruencesClass V) (hV : IsEquationalVariety V)
    {A₀ B₀ : Bundled.{max u w} L.Structure} (hA₀ : A₀ ∈ V) (hB₀ : B₀ ∈ V)
    (a₀ e₀ : A₀) (b₀ d₀ f₀ : B₀) :
    ∃ (k : ℕ) (p q q' : Fin k → L.Term Unit),
      Congruence.conGenSet (L := L)
        (Set.range fun m : Fin k ↦
          (((p m).realize (fun _ ↦ e₀), (q m).realize (fun _ ↦ f₀)),
           ((p m).realize (fun _ ↦ e₀), (q' m).realize (fun _ ↦ f₀))))
        (a₀, b₀) (a₀, d₀) := by
  classical
  let I : Type (max u w) := ULift.{max u w} ℕ
  let W₁ : L.Substructure (I → A₀) := eventuallyCyclicSubstructure e₀
  let W₂ : L.Substructure (I → B₀) := eventuallyCyclicSubstructure f₀
  let W₁b : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) W₁
  let W₂b : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) W₂
  have hW₁ : W₁b ∈ V := hV.substructure_mem (hV.pi_mem fun _ : I ↦ hA₀) W₁
  have hW₂ : W₂b ∈ V := hV.substructure_mem (hV.pi_mem fun _ : I ↦ hB₀) W₂
  obtain ⟨F, hF⟩ := Congruence.isCompactElement_iff_exists_finset.mp
    ((hV.hasCompactFactorCongruencesClass_iff_forall_isCompactElement_fstKer.mp hC)
      W₁b hW₁ W₂b hW₂)
  have hbound : ∀ r : F, ∃ N : ℕ, ∀ n : I, N ≤ n.down →
      (∃ p : L.Term Unit, p.realize (fun _ ↦ e₀) = r.1.1.1.1 n) ∧
      (∃ q : L.Term Unit, q.realize (fun _ ↦ f₀) = r.1.1.2.1 n) ∧
      (∃ q' : L.Term Unit, q'.realize (fun _ ↦ f₀) = r.1.2.2.1 n) := fun r ↦ by
    obtain ⟨N₁, hN₁⟩ := r.1.1.1.2
    obtain ⟨N₂, hN₂⟩ := r.1.1.2.2
    obtain ⟨N₃, hN₃⟩ := r.1.2.2.2
    exact ⟨max N₁ (max N₂ N₃), fun n hn ↦
      ⟨hN₁ n ((le_max_left _ _).trans hn),
       hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn),
       hN₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)⟩⟩
  choose bF hbF using hbound
  let N₀ : ℕ := F.attach.sup bF
  let idx₀ : I := ULift.up N₀
  let ev₁ : W₁b →[L] A₀ := (Hom.proj L (fun _ : I ↦ A₀) idx₀).comp W₁.subtype.toHom
  let ev₂ : W₂b →[L] B₀ := (Hom.proj L (fun _ : I ↦ B₀) idx₀).comp W₂.subtype.toHom
  let ev : W₁b × W₂b →[L] A₀ × B₀ :=
    (ev₁.comp (Hom.fst L W₁b W₂b)).prod (ev₂.comp (Hom.snd L W₁b W₂b))
  let enum : Fin F.card ≃ F := F.equivFin.symm
  have hterms : ∀ m : Fin F.card, ∃ t : L.Term Unit × L.Term Unit × L.Term Unit,
      t.1.realize (fun _ ↦ e₀) = (enum m).1.1.1.1 idx₀ ∧
      t.2.1.realize (fun _ ↦ f₀) = (enum m).1.1.2.1 idx₀ ∧
      t.2.2.realize (fun _ ↦ f₀) = (enum m).1.2.2.1 idx₀ := fun m ↦ by
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨q', hq'⟩⟩ :=
      hbF (enum m) idx₀ (Finset.le_sup (Finset.mem_attach F (enum m)))
    exact ⟨(p, q, q'), hp, hq, hq'⟩
  choose trip htrip using hterms
  let p : Fin F.card → L.Term Unit := fun m ↦ (trip m).1
  let q : Fin F.card → L.Term Unit := fun m ↦ (trip m).2.1
  let q' : Fin F.card → L.Term Unit := fun m ↦ (trip m).2.2
  let R₀ : Set ((A₀ × B₀) × (A₀ × B₀)) := Set.range fun m : Fin F.card ↦
    (((p m).realize (fun _ ↦ e₀), (q m).realize (fun _ ↦ f₀)),
     ((p m).realize (fun _ ↦ e₀), (q' m).realize (fun _ ↦ f₀)))
  have hF_le : Congruence.conGenSet (L := L) (↑F) ≤
      (Congruence.conGenSet (L := L) R₀).comap ev := by
    refine Congruence.conGenSet_le_iff.mpr fun r hr ↦ ?_
    have hfst_eq : r.1.1 = r.2.1 :=
      (hF ▸ Congruence.le_conGenSet_of_mem hr : Congruence.fstKer L W₁b W₂b r.1 r.2)
    let m : Fin F.card := enum.symm ⟨r, hr⟩
    have hm : (enum m).1 = r := congrArg Subtype.val (enum.apply_symm_apply ⟨r, hr⟩)
    obtain ⟨hp, hq, hq'⟩ := htrip m
    have hev1 : ev r.1 = ((p m).realize (fun _ ↦ e₀), (q m).realize (fun _ ↦ f₀)) :=
      Prod.ext (hm ▸ hp.symm) (hm ▸ hq.symm)
    have hev2 : ev r.2 = ((p m).realize (fun _ ↦ e₀), (q' m).realize (fun _ ↦ f₀)) :=
      Prod.ext (show r.2.1.1 idx₀ = (p m).realize (fun _ ↦ e₀) by rw [← hfst_eq, ← hm, hp])
        (hm ▸ hq'.symm)
    change Congruence.conGenSet (L := L) R₀ (ev r.1) (ev r.2)
    rw [hev1, hev2]; exact Congruence.le_conGenSet_of_mem ⟨m, rfl⟩
  rw [hF] at hF_le
  have hne : ∀ n : I, N₀ + 1 ≤ n.down → n ≠ idx₀ := fun n hn heq ↦ by
    have : n.down = N₀ := congrArg ULift.down heq; omega
  let wA : W₁b := ⟨Function.update (fun _ : I ↦ e₀) idx₀ a₀, N₀ + 1, fun n hn ↦
    ⟨Term.var (), by rw [Function.update_of_ne (hne n hn)]; rfl⟩⟩
  let wB₁ : W₂b := ⟨Function.update (fun _ : I ↦ f₀) idx₀ b₀, N₀ + 1, fun n hn ↦
    ⟨Term.var (), by rw [Function.update_of_ne (hne n hn)]; rfl⟩⟩
  let wB₂ : W₂b := ⟨Function.update (fun _ : I ↦ f₀) idx₀ d₀, N₀ + 1, fun n hn ↦
    ⟨Term.var (), by rw [Function.update_of_ne (hne n hn)]; rfl⟩⟩
  refine ⟨F.card, p, q, q', ?_⟩
  have hstep : Congruence.conGenSet (L := L) R₀ (ev (wA, wB₁)) (ev (wA, wB₂)) := hF_le rfl
  have h1 : ev (wA, wB₁) = (a₀, b₀) :=
    Prod.ext (show Function.update (fun _ : I ↦ e₀) idx₀ a₀ idx₀ = a₀ from
        Function.update_self _ _ _)
      (show Function.update (fun _ : I ↦ f₀) idx₀ b₀ idx₀ = b₀ from Function.update_self _ _ _)
  have h2 : ev (wA, wB₂) = (a₀, d₀) :=
    Prod.ext (show Function.update (fun _ : I ↦ e₀) idx₀ a₀ idx₀ = a₀ from
        Function.update_self _ _ _)
      (show Function.update (fun _ : I ↦ f₀) idx₀ d₀ idx₀ = d₀ from Function.update_self _ _ _)
  rwa [h1, h2] at hstep

/-- **Vaggione–Sánchez Terraf Construction**: over an algebraic language `L`, every equational
variety `V` in universe `max u w` with compact factor congruences has primitive-positive definable
factor congruences. -/
theorem HasCompactFactorCongruencesClass.hasPrimitivePositiveFactorCongruences
    (hC : HasCompactFactorCongruencesClass V) (hV : IsEquationalVariety V) :
    HasPrimitivePositiveFactorCongruences V := by
  let α₂ : Type (max u w) := ULift.{max u w} (Fin 2)
  let α₃ : Type (max u w) := ULift.{max u w} (Fin 3)
  let A₀ : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) (FreeAlgebra V α₂)
  let B₀ : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) (FreeAlgebra V α₃)
  let a₀ : A₀ := FreeAlgebra.iot V α₂ ⟨0⟩
  let e₀ : A₀ := FreeAlgebra.iot V α₂ ⟨1⟩
  let b₀ : B₀ := FreeAlgebra.iot V α₃ ⟨0⟩
  let d₀ : B₀ := FreeAlgebra.iot V α₃ ⟨1⟩
  let f₀ : B₀ := FreeAlgebra.iot V α₃ ⟨2⟩
  obtain ⟨k, p, q, q', hrel0⟩ :=
    exists_unary_terms_conGenSet hC hV (hV.freeAlgebra_mem α₂) (hV.freeAlgebra_mem α₃)
      a₀ e₀ b₀ d₀ f₀
  let g₀ : Fin k × Bool → A₀ × B₀ := fun s ↦
    ((p s.1).realize (fun _ ↦ e₀), (if s.2 then q' s.1 else q s.1).realize (fun _ ↦ f₀))
  obtain ⟨σ, hσ⟩ := (mem_conGenSet_range_iff_exists_malcevChainSpec g₀ (a₀, b₀) (a₀, d₀)).mp hrel0
  let eIdx : Fin k × Bool ≃ Fin (k * 2) :=
    (_root_.Equiv.prodCongr (_root_.Equiv.refl (Fin k)) boolEquivFinTwo).trans finProdFinEquiv
  let zeroT : Fin (k * 2) → L.Term Unit := fun r ↦ p (eIdx.symm r).1
  let oneT : Fin (k * 2) → L.Term Unit :=
    fun r ↦ if (eIdx.symm r).2 then q' (eIdx.symm r).1 else q (eIdx.symm r).1
  let Φ : L.Formula (Fin 2 ⊕ Fin (k * 2)) := σ.toFormula.relabel (Sum.map id eIdx)
  refine ⟨k * 2, zeroT, oneT, Φ,
    σ.isPrimitivePositive_toFormula.relabel (Sum.inl ∘ Sum.map id eIdx),
    BoundedFormula.isExistential_relabel σ.isExistential_toFormula (Sum.inl ∘ Sum.map id eIdx),
    fun A hA B hB a c e b d f ↦ ?_⟩
  constructor
  · intro hreal
    have hAreal : Φ.Realize (dfcValuation a c (evalUnaryTuple zeroT e)) := by
      have hfst := Formula.realize_hom_of_isPrimitivePositive
        (σ.isPrimitivePositive_toFormula.relabel (Sum.inl ∘ Sum.map id eIdx))
        (Hom.fst L A B) hreal
      rwa [comp_dfcValuation] at hfst
    rw [Formula.realize_relabel] at hAreal
    let gA : Fin k × Bool → A := fun s ↦ (p s.1).realize (fun _ ↦ e)
    have hvalA : dfcValuation a c (evalUnaryTuple zeroT e) ∘ Sum.map id eIdx =
        Sum.elim ![a, c] gA := funext fun s ↦ by
      cases s with
      | inl i => fin_cases i <;> rfl
      | inr s =>
        simp only [Function.comp_apply, Sum.map_inr, dfcValuation_inr, evalUnaryTuple_apply,
          zeroT, _root_.Equiv.symm_apply_apply, Sum.elim_inr, gA]
    rw [hvalA] at hAreal
    have hcg := (mem_conGenSet_range_iff_exists_malcevChainSpec gA a c).mpr ⟨σ, hAreal⟩
    have hbot : Congruence.conGenSet (L := L)
        (Set.range fun i : Fin k ↦ (gA (i, false), gA (i, true))) ≤ ⊥ :=
      Congruence.conGenSet_le_iff.mpr fun _ ⟨_, hi⟩ ↦ hi ▸ rfl
    exact hbot hcg
  · rintro rfl
    let φA : A₀ →[L] A := FreeAlgebra.liftOfMem hA fun i ↦ match i.down with | 0 => a | 1 => e
    let φB : B₀ →[L] B := FreeAlgebra.liftOfMem hB fun i ↦
      match i.down with | 0 => b | 1 => d | 2 => f
    let φ : A₀ × B₀ →[L] A × B := (φA.comp (Hom.fst L A₀ B₀)).prod (φB.comp (Hom.snd L A₀ B₀))
    have hpush := Formula.realize_hom_of_isPrimitivePositive σ.isPrimitivePositive_toFormula φ hσ
    rw [Formula.realize_relabel]
    have hval : (φ : A₀ × B₀ → A × B) ∘ Sum.elim ![(a₀, b₀), (a₀, d₀)] g₀ =
        dfcValuation (a, b) (a, d)
          (prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f)) ∘ Sum.map id eIdx := by
      funext s
      cases s with
      | inl i => fin_cases i <;> rfl
      | inr s =>
        simp only [Function.comp_apply, Sum.elim_inr, Sum.map_inr, dfcValuation_inr,
          prodTuple_apply, evalUnaryTuple_apply, zeroT, oneT, _root_.Equiv.symm_apply_apply,
          g₀, φ, Hom.prod_apply, Hom.comp_apply, Hom.fst_apply, Hom.snd_apply]
        refine Prod.ext ?_ ?_
        · exact (HomClass.realize_term φA (v := fun _ : Unit ↦ e₀) (t := p s.1)).symm
        · exact (HomClass.realize_term φB (v := fun _ : Unit ↦ f₀)
            (t := if s.2 then q' s.1 else q s.1)).symm
    rwa [hval] at hpush

/-- Universe-polymorphic transfer of `HasCompactFactorCongruencesClass` from `V` in universe
`max u w` to `modelsFinEquations (finEquationalTheory V)` in any universe `w'`. -/
theorem HasCompactFactorCongruencesClass.modelsFinEquations
    (hC : HasCompactFactorCongruencesClass V) (hV : IsEquationalVariety V) :
    HasCompactFactorCongruencesClass (modelsFinEquations.{u, v, w'} (finEquationalTheory V)) :=
  ((hC.hasPrimitivePositiveFactorCongruences hV).modelsFinEquations
    hV).hasCompactFactorCongruencesClass (isEquationalVariety_modelsFinEquations _)

namespace IsEquationalVariety
/-- **Vaggione–Sánchez Terraf Equivalence (Primitive Positive)**: over an algebraic language `L`,
an equational variety `V` in universe `max u w` has compact factor congruences iff it has
primitive-positive definable factor congruences. -/
theorem hasCompactFactorCongruencesClass_iff_hasPrimitivePositiveFactorCongruences
    (hV : IsEquationalVariety V) :
    HasCompactFactorCongruencesClass V ↔ HasPrimitivePositiveFactorCongruences V :=
  ⟨fun h ↦ h.hasPrimitivePositiveFactorCongruences hV,
   fun h ↦ h.hasCompactFactorCongruencesClass hV⟩

/-- **Vaggione–Sánchez Terraf Equivalence (Positive)**: over an algebraic language `L`, an
equational variety `V` in universe `max u w` has compact factor congruences iff it has positive
definable factor congruences. -/
theorem hasCompactFactorCongruencesClass_iff_hasPositiveDefinableFactorCongruences
    (hV : IsEquationalVariety V) :
    HasCompactFactorCongruencesClass V ↔ HasPositiveDefinableFactorCongruences V :=
  ⟨fun h ↦ (h.hasPrimitivePositiveFactorCongruences hV).hasPositiveDefinableFactorCongruences,
   fun h ↦ h.hasCompactFactorCongruencesClass hV⟩

/-- **Vaggione–Sánchez Terraf Equivalence (Surjective-Preserved)**: over an algebraic language `L`,
an equational variety `V` in universe `max u w` has compact factor congruences iff it has
surjective-homomorphism-preserved definable factor congruences. -/
theorem hasCompactFactorCongruencesClass_iff_hasSurjectivePreservedFactorCongruences
    (hV : IsEquationalVariety V) :
    HasCompactFactorCongruencesClass V ↔ HasSurjectivePreservedFactorCongruences V :=
  ⟨fun h ↦ (h.hasPrimitivePositiveFactorCongruences hV).hasSurjectivePreservedFactorCongruences,
   fun h ↦ h.hasCompactFactorCongruencesClass hV⟩

/-- **Vaggione–Sánchez Terraf Four-Way Equivalence**: over an algebraic language `L`, for any
equational variety `V` in universe `max u w`, compact factor congruences, primitive-positive
definable factor congruences, positive definable factor congruences, and
surjective-homomorphism-preserved definable factor congruences are equivalent. -/
theorem hasCompactFactorCongruencesClass_tfae (hV : IsEquationalVariety V) :
    List.TFAE
      [HasCompactFactorCongruencesClass V,
       HasPrimitivePositiveFactorCongruences V,
       HasPositiveDefinableFactorCongruences V,
       HasSurjectivePreservedFactorCongruences V] := by
  tfae_have 1 ↔ 2 := hV.hasCompactFactorCongruencesClass_iff_hasPrimitivePositiveFactorCongruences
  tfae_have 1 ↔ 3 := hV.hasCompactFactorCongruencesClass_iff_hasPositiveDefinableFactorCongruences
  tfae_have 1 ↔ 4 := hV.hasCompactFactorCongruencesClass_iff_hasSurjectivePreservedFactorCongruences
  tfae_finish
end IsEquationalVariety

end VaggioneSanchezTerraf

/-! ### 6. Compact Factor Congruences Imply Boolean Factor Congruences -/

section BooleanFactorFromPrimitivePositive
variable {L : Language.{u, v}}

private lemma exists_prod_congruence_of_prod_rel {A B : Type w} [L.Structure A] [L.Structure B]
    (θ : L.Congruence (A × B)) (R₁ : A → A → Prop) (R₂ : B → B → Prop) (eA : A) (eB : B)
    (hθ : ∀ p q : A × B, θ p q ↔ R₁ p.1 q.1 ∧ R₂ p.2 q.2) :
    ∃ (α : L.Congruence A) (β : L.Congruence B), θ = α.prod β := by
  have hR₁_refl : ∀ a : A, R₁ a a := fun a ↦ ((hθ (a, eB) (a, eB)).mp (θ.refl (a, eB))).1
  have hR₂_refl : ∀ b : B, R₂ b b := fun b ↦ ((hθ (eA, b) (eA, b)).mp (θ.refl (eA, b))).2
  let α : L.Congruence A :=
    { toSetoid :=
        { r := R₁
          iseqv :=
            ⟨hR₁_refl,
             fun {a₁ a₂} h ↦ ((hθ (a₂, eB) (a₁, eB)).mp
               (θ.symm ((hθ (a₁, eB) (a₂, eB)).mpr ⟨h, hR₂_refl eB⟩))).1,
             fun {a₁ a₂ a₃} h₁ h₂ ↦ ((hθ (a₁, eB) (a₃, eB)).mp (θ.trans
               ((hθ (a₁, eB) (a₂, eB)).mpr ⟨h₁, hR₂_refl eB⟩)
               ((hθ (a₂, eB) (a₃, eB)).mpr ⟨h₂, hR₂_refl eB⟩))).1⟩ }
      fun_equiv' {_} fn {x y} hxy :=
        ((hθ _ _).mp (θ.fun_equiv fn (x := fun i ↦ (x i, eB)) (y := fun i ↦ (y i, eB))
          fun i ↦ (hθ (x i, eB) (y i, eB)).mpr ⟨hxy i, hR₂_refl eB⟩)).1 }
  let β : L.Congruence B :=
    { toSetoid :=
        { r := R₂
          iseqv :=
            ⟨hR₂_refl,
             fun {b₁ b₂} h ↦ ((hθ (eA, b₂) (eA, b₁)).mp
               (θ.symm ((hθ (eA, b₁) (eA, b₂)).mpr ⟨hR₁_refl eA, h⟩))).2,
             fun {b₁ b₂ b₃} h₁ h₂ ↦ ((hθ (eA, b₁) (eA, b₃)).mp (θ.trans
               ((hθ (eA, b₁) (eA, b₂)).mpr ⟨hR₁_refl eA, h₁⟩)
               ((hθ (eA, b₂) (eA, b₃)).mpr ⟨hR₁_refl eA, h₂⟩))).2⟩ }
      fun_equiv' {_} fn {x y} hxy :=
        ((hθ _ _).mp (θ.fun_equiv fn (x := fun i ↦ (eA, x i)) (y := fun i ↦ (eA, y i))
          fun i ↦ (hθ (eA, x i) (eA, y i)).mpr ⟨hR₁_refl eA, hxy i⟩)).2 }
  exact ⟨α, β, Congruence.ext fun p q ↦ hθ p q⟩

variable [L.IsAlgebraic]

private lemma exists_prod_factorPair_of_isFactorPair {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) {l : ℕ} {zeroT oneT : Fin l → L.Term Unit}
    {Φ : L.Formula (Fin 2 ⊕ Fin l)} (hΦ : DefinesPrimitivePositiveFactorCongruences V zeroT oneT Φ)
    {A B : Bundled.{w} L.Structure} (hA : A ∈ V) (hB : B ∈ V) (eA : A) (eB : B)
    {θ θ' : L.Congruence (A × B)} (hpair : θ.IsFactorPair θ') :
    ∃ (α α' : L.Congruence A) (β β' : L.Congruence B),
      α.IsFactorPair α' ∧ β.IsFactorPair β' ∧ θ = α.prod β ∧ θ' = α'.prod β' := by
  have hAB : Bundled.of (c := L.Structure) (A × B) ∈ V := hV.prod_mem hA hB
  obtain ⟨z, _, hz⟩ := (hΦ.2.2.isFactorCongruence_iff_exists_isLambdaCentralElement
    hV hAB (eA, eB) θ).mp ⟨θ', hpair⟩
  obtain ⟨z', _, hz'⟩ := (hΦ.2.2.isFactorCongruence_iff_exists_isLambdaCentralElement
    hV hAB (eA, eB) θ').mp ⟨θ, hpair.symm⟩
  have hθ : ∀ p q : A × B, θ p q ↔
      Φ.Realize (dfcValuation p.1 q.1 (Prod.fst ∘ z)) ∧
      Φ.Realize (dfcValuation p.2 q.2 (Prod.snd ∘ z)) := fun p q ↦ by
    rw [hz p q, show dfcValuation p q z =
      fun s ↦ (dfcValuation p.1 q.1 (Prod.fst ∘ z) s, dfcValuation p.2 q.2 (Prod.snd ∘ z) s) from
        prod_dfcValuation p.1 q.1 p.2 q.2 (Prod.fst ∘ z) (Prod.snd ∘ z),
      Formula.realize_prod_iff_of_isPrimitivePositive hΦ.1]
  have hθ' : ∀ p q : A × B, θ' p q ↔
      Φ.Realize (dfcValuation p.1 q.1 (Prod.fst ∘ z')) ∧
      Φ.Realize (dfcValuation p.2 q.2 (Prod.snd ∘ z')) := fun p q ↦ by
    rw [hz' p q, show dfcValuation p q z' =
      fun s ↦ (dfcValuation p.1 q.1 (Prod.fst ∘ z') s, dfcValuation p.2 q.2 (Prod.snd ∘ z') s) from
        prod_dfcValuation p.1 q.1 p.2 q.2 (Prod.fst ∘ z') (Prod.snd ∘ z'),
      Formula.realize_prod_iff_of_isPrimitivePositive hΦ.1]
  obtain ⟨α, β, rfl⟩ := exists_prod_congruence_of_prod_rel θ
    (fun a₁ a₂ ↦ Φ.Realize (dfcValuation a₁ a₂ (Prod.fst ∘ z)))
    (fun b₁ b₂ ↦ Φ.Realize (dfcValuation b₁ b₂ (Prod.snd ∘ z))) eA eB hθ
  obtain ⟨α', β', rfl⟩ := exists_prod_congruence_of_prod_rel θ'
    (fun a₁ a₂ ↦ Φ.Realize (dfcValuation a₁ a₂ (Prod.fst ∘ z')))
    (fun b₁ b₂ ↦ Φ.Realize (dfcValuation b₁ b₂ (Prod.snd ∘ z'))) eA eB hθ'
  refine ⟨α, α', β, β', ⟨?_, fun a₁ a₂ ↦ ?_⟩, ⟨?_, fun b₁ b₂ ↦ ?_⟩, rfl, rfl⟩
  · refine Congruence.ext fun a₁ a₂ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ h ▸ ⟨α.refl a₁, α'.refl a₁⟩⟩
    have hinf : (α.prod β ⊓ α'.prod β') (a₁, eB) (a₂, eB) :=
      ⟨⟨h₁, β.refl eB⟩, ⟨h₂, β'.refl eB⟩⟩
    rw [hpair.1, Congruence.bot_rel] at hinf; exact congrArg Prod.fst hinf
  · obtain ⟨⟨mA, mB⟩, h₁, h₂⟩ := hpair.2 (a₁, eB) (a₂, eB); exact ⟨mA, h₁.1, h₂.1⟩
  · refine Congruence.ext fun b₁ b₂ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ h ▸ ⟨β.refl b₁, β'.refl b₁⟩⟩
    have hinf : (α.prod β ⊓ α'.prod β') (eA, b₁) (eA, b₂) :=
      ⟨⟨α.refl eA, h₁⟩, ⟨α'.refl eA, h₂⟩⟩
    rw [hpair.1, Congruence.bot_rel] at hinf; exact congrArg Prod.snd hinf
  · obtain ⟨⟨mA, mB⟩, h₁, h₂⟩ := hpair.2 (eA, b₁) (eA, b₂); exact ⟨mB, h₁.2, h₂.2⟩

/-- Over an algebraic language `L`, every equational variety `V` (in any universe `w`) with
primitive-positive definable factor congruences has Boolean factor congruences. -/
theorem HasPrimitivePositiveFactorCongruences.hasBooleanFactorCongruencesClass
    {V : Set (Bundled.{w} L.Structure)} (hPP : HasPrimitivePositiveFactorCongruences V)
    (hV : IsEquationalVariety V) : HasBooleanFactorCongruencesClass V := by
  obtain ⟨l, zeroT, oneT, Φ, hΦ⟩ := hPP
  intro D hD
  by_cases hne : Nonempty D
  · rcases hne with ⟨d₀⟩
    have hdecomp : ∀ {θ₁ θ₂ θ₁' : L.Congruence D} (hpair₁ : θ₁.IsFactorPair θ₁'),
        θ₂.IsFactorCongruence →
        ∃ (α₂ : L.Congruence θ₁.Quotient) (β₂ : L.Congruence θ₁'.Quotient),
          α₂.IsFactorCongruence ∧ β₂.IsFactorCongruence ∧
          hpair₁.quotientProdEquiv.congruenceOrderIso θ₂ = α₂.prod β₂ := by
      intro θ₁ θ₂ θ₁' hpair₁ ⟨θ₂', hpair₂⟩
      let e := hpair₁.quotientProdEquiv
      obtain ⟨α₂, α₂', β₂, β₂', hα₂, hβ₂, hEq, _⟩ :=
        exists_prod_factorPair_of_isFactorPair hV hΦ (hV.quotient_mem hD θ₁)
          (hV.quotient_mem hD θ₁') (θ₁.quotMk d₀) (θ₁'.quotMk d₀)
          (e.isFactorPair_congruenceOrderIso_iff.mpr hpair₂)
      exact ⟨α₂, β₂, ⟨α₂', hα₂⟩, ⟨β₂', hβ₂⟩, hEq⟩
    have hmap_fst : ∀ {θ₁ θ₁' : L.Congruence D} (hpair₁ : θ₁.IsFactorPair θ₁'),
        hpair₁.quotientProdEquiv.congruenceOrderIso θ₁ =
          (⊥ : L.Congruence θ₁.Quotient).prod (⊤ : L.Congruence θ₁'.Quotient) := by
      intro θ₁ θ₁' hpair₁
      rw [Congruence.bot_prod_top_eq_fstKer]
      refine (hpair₁.quotientProdEquiv.symm.congruenceOrderIso).injective ?_
      have h1 : hpair₁.quotientProdEquiv.symm.congruenceOrderIso
          (hpair₁.quotientProdEquiv.congruenceOrderIso θ₁) = θ₁ :=
        hpair₁.quotientProdEquiv.congruenceOrderIso.symm_apply_apply θ₁
      rw [h1, Equiv.congruenceOrderIso_def, Equiv.symm_symm,
        hpair₁.quotientProdEquiv_toHom, Congruence.comap_fstKer_quotientProdHom]
    refine ⟨?_, ?_, ?_⟩
    · intro θ₁ θ₂ ⟨θ₁', hpair₁⟩ h₂
      let e := hpair₁.quotientProdEquiv
      obtain ⟨α₂, β₂, _, ⟨β₂', hβ₂⟩, hEq₂⟩ := hdecomp hpair₁ h₂
      rw [← e.isFactorCongruence_congruenceOrderIso_iff, e.congruenceOrderIso.map_inf,
        hmap_fst hpair₁, hEq₂, Congruence.prod_inf_prod, bot_inf_eq, top_inf_eq]
      exact ⟨(⊤ : L.Congruence θ₁.Quotient).prod β₂', Congruence.isFactorPair_bot_top.prod hβ₂⟩
    · intro θ₁ θ₂ ⟨θ₁', hpair₁⟩ h₂
      let e := hpair₁.quotientProdEquiv
      obtain ⟨α₂, β₂, ⟨α₂', hα₂⟩, _, hEq₂⟩ := hdecomp hpair₁ h₂
      rw [← e.isFactorCongruence_congruenceOrderIso_iff, e.congruenceOrderIso.map_sup,
        hmap_fst hpair₁, hEq₂, Congruence.prod_sup_prod, bot_sup_eq, top_sup_eq]
      exact ⟨α₂'.prod (⊥ : L.Congruence θ₁'.Quotient), hα₂.prod Congruence.isFactorPair_top_bot⟩
    · intro θ₁ θ₂ θ₃ ⟨θ₁', hpair₁⟩ h₂ h₃
      let e := hpair₁.quotientProdEquiv
      obtain ⟨α₂, β₂, _, _, hEq₂⟩ := hdecomp hpair₁ h₂
      obtain ⟨α₃, β₃, _, _, hEq₃⟩ := hdecomp hpair₁ h₃
      apply e.congruenceOrderIso.injective
      rw [e.congruenceOrderIso.map_inf, e.congruenceOrderIso.map_sup,
        e.congruenceOrderIso.map_sup, e.congruenceOrderIso.map_inf,
        e.congruenceOrderIso.map_inf, hmap_fst hpair₁, hEq₂, hEq₃,
        Congruence.prod_sup_prod, Congruence.prod_inf_prod, Congruence.prod_inf_prod,
        Congruence.prod_inf_prod, Congruence.prod_sup_prod,
        bot_inf_eq, bot_inf_eq, bot_inf_eq, top_inf_eq, top_inf_eq, top_inf_eq, bot_sup_eq]
  · have hemp : IsEmpty D := not_nonempty_iff.mp hne
    have hsub : ∀ c₁ c₂ : L.Congruence D, c₁ = c₂ := fun _ _ ↦ Congruence.ext fun x ↦ hemp.elim x
    exact ⟨fun a b _ _ ↦ by rw [hsub (a ⊓ b) ⊥]; exact Congruence.isFactorCongruence_bot,
      fun a b _ _ ↦ by rw [hsub (a ⊔ b) ⊥]; exact Congruence.isFactorCongruence_bot,
      fun _ _ _ _ _ _ ↦ hsub _ _⟩

/-- **Compact Factor Congruences Imply Boolean Factor Congruences**: over an algebraic language `L`,
every equational variety `V` in universe `max u w` with compact factor congruences has Boolean
factor congruences. -/
theorem HasCompactFactorCongruencesClass.hasBooleanFactorCongruencesClass
    {V : Set (Bundled.{max u w} L.Structure)} (hC : HasCompactFactorCongruencesClass V)
    (hV : IsEquationalVariety V) : HasBooleanFactorCongruencesClass V :=
  (hC.hasPrimitivePositiveFactorCongruences hV).hasBooleanFactorCongruencesClass hV

end BooleanFactorFromPrimitivePositive

/-! ### 7. Concrete Witnesses on `mulZeroOneVariety`, `(ℤ, ·, 0, 1)`, and `majorityVariety` -/

section ConcreteWitnesses

/-- `mulZeroOneVariety` has closed primitive-positive definable factor congruences in every
universe `w`. -/
theorem hasClosedPrimitivePositiveFactorCongruences_mulZeroOneVariety :
    HasClosedPrimitivePositiveFactorCongruences mulZeroOneVariety.{w} :=
  ⟨1, fun _ ↦ mulOneConst.term, fun _ ↦ mulZeroConst.term, mulZeroOneDFCFormula,
    isAtomic_mulZeroOneDFCFormula.isPrimitivePositive,
    isAtomic_mulZeroOneDFCFormula.isExistential,
    definesClosedFactorCongruences_mulZeroOneVariety⟩

/-- `mulZeroOneVariety` has primitive-positive definable factor congruences in every universe
`w`. -/
theorem hasPrimitivePositiveFactorCongruences_mulZeroOneVariety :
    HasPrimitivePositiveFactorCongruences mulZeroOneVariety.{w} :=
  HasClosedPrimitivePositiveFactorCongruences.hasPrimitivePositiveFactorCongruences
    hasClosedPrimitivePositiveFactorCongruences_mulZeroOneVariety

/-- `mulZeroOneVariety` has Boolean factor congruences in every universe `w`. -/
theorem hasBooleanFactorCongruencesClass_mulZeroOneVariety :
    HasBooleanFactorCongruencesClass mulZeroOneVariety.{w} :=
  HasPrimitivePositiveFactorCongruences.hasBooleanFactorCongruencesClass
    hasPrimitivePositiveFactorCongruences_mulZeroOneVariety
    isEquationalVariety_mulZeroOneVariety

/-- On `(ℤ, ·, 0, 1)`, a `1`-step Mal'cev chain over `k = 1` generating pair `(0, 1)` relates
`0 ≠ 1`. -/
theorem exists_malcevChainSpec_int_one_pair :
    ∃ σ : MalcevChainSpec mulZeroOneLanguage 1, σ.len = 1 ∧
      σ.toFormula.Realize
        (Sum.elim ![(0 : ℤ), (1 : ℤ)] fun p : Fin 1 × Bool ↦ if p.2 then (1 : ℤ) else 0) := by
  let σ : MalcevChainSpec mulZeroOneLanguage 1 :=
    { len := 1
      paramCount := 0
      genIdx := fun _ ↦ 0
      dir := fun _ ↦ false
      terms := fun _ ↦ Term.var (Sum.inl ()) }
  refine ⟨σ, rfl, (σ.realize_toFormula_iff (0 : ℤ) (1 : ℤ)
    (fun p : Fin 1 × Bool ↦ if p.2 then (1 : ℤ) else 0)).mpr ?_⟩
  refine ⟨![(0 : ℤ), 1], Fin.elim0, rfl, rfl, fun s ↦ ?_⟩
  fin_cases s; exact ⟨rfl, rfl⟩

/-- On `(ℤ, ·, 0, 1)`, no Mal'cev chain over `k = 0` generating pairs relates `0` and `1`. -/
theorem not_exists_malcevChainSpec_int_zero_pair :
    ¬ ∃ σ : MalcevChainSpec mulZeroOneLanguage 0,
      σ.toFormula.Realize
        (Sum.elim ![(0 : ℤ), (1 : ℤ)] fun p : Fin 0 × Bool ↦ p.1.elim0) := by
  intro h
  have hcg := (mem_conGenSet_range_iff_exists_malcevChainSpec
    (L := mulZeroOneLanguage) (M := ℤ) (fun p : Fin 0 × Bool ↦ p.1.elim0) (0 : ℤ) (1 : ℤ)).mpr h
  have hbot : Congruence.conGenSet (L := mulZeroOneLanguage)
      (Set.range fun i : Fin 0 ↦ ((i.elim0 : ℤ), (i.elim0 : ℤ))) ≤ ⊥ :=
    Congruence.conGenSet_le_iff.mpr fun _ ⟨i, _⟩ ↦ i.elim0
  exact absurd (Congruence.bot_rel.mp (hbot hcg)) (by decide)

/-- `majorityVariety` has Boolean factor congruences yet does *not* have definable factor
congruences in any universe `w`. -/
theorem not_hasDefinableFactorCongruences_majorityVariety :
    ¬ HasDefinableFactorCongruences majorityVariety.{w} :=
  fun h ↦ not_isSemidegenerateClass_majorityVariety h.isSemidegenerateClass

/-- `majorityVariety` does *not* have closed definable factor congruences in any universe `w`. -/
theorem not_hasClosedDefinableFactorCongruences_majorityVariety :
    ¬ HasClosedDefinableFactorCongruences majorityVariety.{w} :=
  fun h ↦ not_isSemidegenerateClass_majorityVariety h.isSemidegenerateClass

/-- `majorityVariety` has Boolean factor congruences yet does *not* have primitive-positive
definable factor congruences in any universe `w`, refuting the converse of the implication from
compact (or primitive-positive definable) factor congruences to Boolean factor congruences. -/
theorem not_hasPrimitivePositiveFactorCongruences_majorityVariety :
    ¬ HasPrimitivePositiveFactorCongruences majorityVariety.{w} :=
  fun h ↦ not_hasDefinableFactorCongruences_majorityVariety h.hasDefinableFactorCongruences

end ConcreteWitnesses

end FirstOrder.Language
