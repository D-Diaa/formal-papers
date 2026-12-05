module

public import PaperLib.ModelTheory.Semantics.Preservation
public import TauCeti.GroupTheory.LimitGroup.Characterization
public import TauCeti.ModelTheory.Algebra.Group.QuantifierFree

import PaperLib.GroupTheory.Equations.PowerEquation
import TauCeti.GroupTheory.GroupAlgGeom.SingleEquation

/-!
# Single-Equation Reductions, Positive Formulas, and Merzljakov's Theorem

Combining Lyndon's square theorem (`IsFreeGroup.isVaught`) with Mal'cev's conjunctive and
disjunctive words unconditionally collapses finite systems and finite unions of algebraic sets over
nonabelian free, fully residually free, and limit groups to single equations, and connects group
algebraic geometry to Lyndon's positive homomorphism preservation and Merzljakov's formal Skolem
word theorem for positive $\forall\exists$-sentences.

1. **Quantifier-free positive formulas (`BoundedFormula.IsQFPositive`)**: inductive syntax,
   inclusions into `BoundedFormula.IsPositiveExistential`, `BoundedFormula.IsPositive`, and
   `BoundedFormula.IsQF`, structural closure, and nontrivial witnesses over `Language.group`.
2. **Lyndon homomorphism preservation, retractions, sharpness, and purely equational normal form**:
   general and group homomorphism preservation, retraction preservation, sharpness witnesses between
   `Multiplicative Unit` and `Multiplicative ℤ` in `Language.group`, and the uniform purely
   equational disjunctive normal form `FirstOrder.Language.group.qfPositive_iff_systems`.
3. **Unconditional single-equation collapse**: `exists_V_singleton_eq_of_finite` and
   `exists_V_singleton_eq_biUnion` over `IsFreeGroup`, `FreeGroup`, `IsFullyResiduallyFree`, and
   `IsLimitGroup`, plus quantifier-free positive collapse on `FreeGroup A` (`a ≠ b`).
4. **Merzljakov's formal Skolem word theorem and non-positive counterexample**:
   `TauCeti.GroupAlgGeom.merzljakov_generic_tfae` over `GX G X`, coefficient-free
   `FirstOrder.Language.group.merzljakov_freeGroup_tfae` over free groups, and failure of
   `∀ x, (x = 1 ∨ ∃ y, ⁅x, y⁆ ≠ 1)` between `FreeGroup (Fin 2)` and `FreeGroup (Fin 1)`.

## Main declarations

* `FirstOrder.Language.BoundedFormula.IsQFPositive`, `IsPositive.realize_of_leftInverse`,
  `IsPositiveExistential.realize_iff_of_leftInverse`, `TauCeti.Group.coeffStructure`.
* `FirstOrder.Language.group.forallEqOneSentence`, `FirstOrder.Language.group.existsNeOneSentence`,
  `FirstOrder.Language.group.qfPositive_iff_systems`,
  `FirstOrder.Language.group.qfPositive_iff_wordLists`.
* `IsFreeGroup.exists_V_singleton_eq_of_finite`, `IsFreeGroup.exists_V_singleton_eq_biUnion`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.exists_V_singleton_eq_of_finite`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.exists_V_singleton_eq_biUnion`,
  `TauCeti.GroupAlgGeom.exists_eval_eq_one_iff_of_isQFPositive`.
* `TauCeti.GroupAlgGeom.genericTuple`, `TauCeti.GroupAlgGeom.merzljakov_skolem_eval`,
  `TauCeti.GroupAlgGeom.merzljakov_generic_tfae`, `FirstOrder.Language.group.forallExistsSentence`,
  `FirstOrder.Language.group.merzljakov_freeGroup_tfae`,
  `FirstOrder.Language.group.nonPositiveForallExistsSentence`.
-/

@[expose] public section

open scoped commutatorElement

universe u v w

/-! ### 1. Quantifier-Free Positive Formulas and Structural Closure -/

namespace FirstOrder.Language.BoundedFormula

section QFPositive

variable {L L' : Language} {α β : Type*} {l m n : ℕ}

/-- A bounded `L`-formula is *quantifier-free positive* if it belongs to the smallest inductive
family containing `⊥`, `⊤`, and atomic formulas, and closed under `⊓` and `⊔`. -/
inductive IsQFPositive {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | bot {n : ℕ} : IsQFPositive (⊥ : L.BoundedFormula α n)
  | top {n : ℕ} : IsQFPositive (⊤ : L.BoundedFormula α n)
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsQFPositive φ
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsQFPositive φ) (hψ : IsQFPositive ψ) : IsQFPositive (φ ⊓ ψ)
  | sup {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsQFPositive φ) (hψ : IsQFPositive ψ) : IsQFPositive (φ ⊔ ψ)

namespace IsAtomic

/-- Every atomic bounded formula is quantifier-free positive. -/
theorem isQFPositive {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : φ.IsQFPositive :=
  .of_isAtomic h

end IsAtomic

@[simp] theorem isQFPositive_bot : (⊥ : L.BoundedFormula α n).IsQFPositive := .bot

@[simp] theorem isQFPositive_top : (⊤ : L.BoundedFormula α n).IsQFPositive := .top

namespace IsConjAtoms

/-- Every conjunction of atomic formulas is quantifier-free positive. -/
theorem isQFPositive {φ : L.BoundedFormula α n} (hφ : φ.IsConjAtoms) :
    φ.IsQFPositive :=
  IsConjAtoms.recOn hφ .top (fun h ↦ .of_isAtomic h) fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂

end IsConjAtoms

/-- Every quantifier-free positive bounded formula is positive existential. -/
theorem IsQFPositive.isPositiveExistential {φ : L.BoundedFormula α n} (hφ : φ.IsQFPositive) :
    φ.IsPositiveExistential :=
  IsQFPositive.recOn hφ .bot .top (fun h ↦ .of_isAtomic h) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂

/-- Every quantifier-free positive bounded formula is positive. -/
theorem IsQFPositive.isPositive {φ : L.BoundedFormula α n} (hφ : φ.IsQFPositive) :
    φ.IsPositive := hφ.isPositiveExistential.isPositive

/-- Every quantifier-free positive bounded formula is quantifier-free. -/
theorem IsQFPositive.isQF {φ : L.BoundedFormula α n} (hφ : φ.IsQFPositive) : φ.IsQF :=
  IsQFPositive.recOn hφ isQF_bot IsQF.top (fun h ↦ h.isQF) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂

private lemma isAtomic_subst_aux {φ : L.BoundedFormula α n} (h : φ.IsAtomic)
    (tf : α → L.Term β) : (φ.subst tf).IsAtomic :=
  IsAtomic.recOn h (fun _ _ ↦ .equal _ _) fun _ _ ↦ .rel _ _

private lemma foldr_map_isQFPositive
    {op : L.BoundedFormula α n → L.BoundedFormula α n → L.BoundedFormula α n}
    {init : L.BoundedFormula α n} (hinit : init.IsQFPositive)
    (hop : ∀ {ψ₁ ψ₂}, ψ₁.IsQFPositive → ψ₂.IsQFPositive → (op ψ₁ ψ₂).IsQFPositive)
    {f : β → L.BoundedFormula α n} (hf : ∀ b, (f b).IsQFPositive) (as : List β) :
    ((as.map f).foldr op init).IsQFPositive :=
  List.recOn as hinit fun b _ ih ↦ hop (hf b) ih

/-- Quantifier-free positive formulas are closed under free-variable relabeling. -/
theorem IsQFPositive.relabel {k : ℕ} {φ : L.BoundedFormula α k} (hφ : φ.IsQFPositive)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsQFPositive :=
  IsQFPositive.recOn hφ .bot .top (fun h ↦ .of_isAtomic (h.relabel g))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂

/-- Quantifier-free positive formulas are closed under `BoundedFormula.castLE`. -/
theorem IsQFPositive.castLE {φ : L.BoundedFormula α l} (hφ : φ.IsQFPositive) :
    ∀ {k : ℕ} {h : l ≤ k}, (φ.castLE h).IsQFPositive := by
  induction hφ with
  | bot => exact .bot
  | top => exact .top
  | of_isAtomic ha => exact .of_isAtomic ha.castLE
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂

/-- Quantifier-free positive formulas are closed under `BoundedFormula.liftAt`. -/
theorem IsQFPositive.liftAt {k : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsQFPositive) :
    (φ.liftAt k m).IsQFPositive :=
  IsQFPositive.recOn hφ .bot .top (fun ha ↦ .of_isAtomic ha.liftAt)
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂

/-- Quantifier-free positive formulas are closed under free-variable term substitution. -/
theorem IsQFPositive.subst {φ : L.BoundedFormula α n} (hφ : φ.IsQFPositive)
    (tf : α → L.Term β) : (φ.subst tf).IsQFPositive :=
  IsQFPositive.recOn hφ .bot .top (fun ha ↦ .of_isAtomic (isAtomic_subst_aux ha tf))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂

/-- Quantifier-free positive formulas are closed under language homomorphisms. -/
theorem IsQFPositive.onBoundedFormula {φ : L.BoundedFormula α n} (hφ : φ.IsQFPositive)
    (ϕ : L →ᴸ L') : (ϕ.onBoundedFormula φ).IsQFPositive :=
  IsQFPositive.recOn hφ .bot .top (fun ha ↦ .of_isAtomic (ha.onBoundedFormula ϕ))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂

/-- Finite indexed conjunctions preserve quantifier-free positivity. -/
theorem IsQFPositive.iInf [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsQFPositive) : (BoundedFormula.iInf f).IsQFPositive := by
  let _ := Fintype.ofFinite β; exact foldr_map_isQFPositive .top .inf hf _

/-- Finite indexed disjunctions preserve quantifier-free positivity. -/
theorem IsQFPositive.iSup [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsQFPositive) : (BoundedFormula.iSup f).IsQFPositive := by
  let _ := Fintype.ofFinite β; exact foldr_map_isQFPositive .bot .sup hf _

end QFPositive

/-! ### 2. Homomorphism Preservation, Retraction Transfer, and Group Specializations -/

section RetractionPreservation

variable {L : Language} {M N K : Type*} [L.Structure M] [L.Structure N] [L.Structure K]
variable {α : Type*} {n : ℕ}

/-- Every quantifier-free positive bounded `L`-formula is preserved forward unconditionally along
any `L`-homomorphism `f : M → N`. -/
theorem IsQFPositive.realize_hom {F : Type*} [FunLike F M N] [L.HomClass F M N]
    {φ : L.BoundedFormula α n} (hφ : φ.IsQFPositive) (f : F) {v : α → M} {xs : Fin n → M} :
    φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) :=
  hφ.isPositiveExistential.realize_hom f

namespace IsPositive

/-- If `ι : M → K` admits an `L`-homomorphism retraction `ρ : K → M`, then every positive bounded
formula realized in `K` at `(ι ∘ v, ι ∘ xs)` holds in `M` at `(v, xs)`. -/
theorem realize_of_leftInverse {F₂ : Type*} [FunLike F₂ K M] [L.HomClass F₂ K M]
    {φ : L.BoundedFormula α n} (hφ : φ.IsPositive) {ι : M → K} {ρ : F₂}
    (hρι : Function.LeftInverse ρ ι) {v : α → M} {xs : Fin n → M}
    (hK : φ.Realize (ι ∘ v) (ι ∘ xs)) : φ.Realize v xs := by
  have hcomp_v : (ρ ∘ ι ∘ v) = v := funext fun a ↦ hρι (v a)
  have hcomp_xs : (ρ ∘ ι ∘ xs) = xs := funext fun i ↦ hρι (xs i)
  simpa only [← Function.comp_assoc, hcomp_v, hcomp_xs] using
    hφ.realize_hom_of_surjective hρι.surjective hK

end IsPositive

namespace IsPositiveExistential

/-- Along an `L`-homomorphism `ι : M → K` with an `L`-homomorphism retraction `ρ : K → M`,
realization of any positive existential bounded formula is preserved and reflected. -/
theorem realize_iff_of_leftInverse
    {F₁ F₂ : Type*} [FunLike F₁ M K] [L.HomClass F₁ M K] [FunLike F₂ K M] [L.HomClass F₂ K M]
    {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveExistential) {ι : F₁} {ρ : F₂}
    (hρι : Function.LeftInverse ρ ι) {v : α → M} {xs : Fin n → M} :
    φ.Realize (ι ∘ v) (ι ∘ xs) ↔ φ.Realize v xs :=
  ⟨hφ.isPositive.realize_of_leftInverse hρι, hφ.realize_hom ι⟩

end IsPositiveExistential

end RetractionPreservation

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language

section FormulaAndSentenceRetraction

variable {L : Language} {M K : Type*} [L.Structure M] [L.Structure K] {α : Type*}

namespace Formula

/-- Formula specialization of downward positive preservation along a retraction `ρ ∘ ι = id`. -/
theorem realize_of_isPositive_of_leftInverse
    {F₂ : Type*} [FunLike F₂ K M] [L.HomClass F₂ K M] {φ : L.Formula α} (hφ : φ.IsPositive)
    {ι : M → K} {ρ : F₂} (hρι : Function.LeftInverse ρ ι) {v : α → M}
    (hK : φ.Realize (ι ∘ v)) : φ.Realize v := by
  rw [Formula.Realize] at hK ⊢
  refine hφ.realize_of_leftInverse hρι ?_
  simpa only [Unique.eq_default (ι ∘ default)] using hK

/-- Formula specialization of positive existential equivalence along a retraction `ρ ∘ ι = id`. -/
theorem realize_iff_of_isPositiveExistential_of_leftInverse
    {F₁ F₂ : Type*} [FunLike F₁ M K] [L.HomClass F₁ M K] [FunLike F₂ K M] [L.HomClass F₂ K M]
    {φ : L.Formula α} (hφ : φ.IsPositiveExistential) {ι : F₁} {ρ : F₂}
    (hρι : Function.LeftInverse ρ ι) {v : α → M} :
    φ.Realize (ι ∘ v) ↔ φ.Realize v :=
  ⟨realize_of_isPositive_of_leftInverse hφ.isPositive hρι,
    realize_hom_of_isPositiveExistential hφ ι⟩

end Formula

namespace Sentence

/-- Sentence specialization of Lyndon's retraction transfer: if `ι : M → K` admits an
`L`-homomorphism retraction `ρ : K → M`, then `K ⊨ σ → M ⊨ σ` for every positive sentence `σ`. -/
theorem realize_of_isPositive_of_leftInverse
    {F₂ : Type*} [FunLike F₂ K M] [L.HomClass F₂ K M] {σ : L.Sentence} (hσ : σ.IsPositive)
    {ι : M → K} {ρ : F₂} (hρι : Function.LeftInverse ρ ι) (hK : K ⊨ σ) : M ⊨ σ :=
  realize_hom_of_isPositive_of_surjective hρι.surjective hσ hK

/-- If an `L`-homomorphism `ι : M → K` admits an `L`-homomorphism retraction `ρ : K → M`, then
`M ⊨ σ ↔ K ⊨ σ` for every positive existential sentence `σ`. -/
theorem realize_iff_of_isPositiveExistential_of_leftInverse
    {F₁ F₂ : Type*} [FunLike F₁ M K] [L.HomClass F₁ M K] [FunLike F₂ K M] [L.HomClass F₂ K M]
    {σ : L.Sentence} (hσ : σ.IsPositiveExistential) {ι : F₁} {ρ : F₂}
    (hρι : Function.LeftInverse ρ ι) : M ⊨ σ ↔ K ⊨ σ :=
  ⟨realize_hom_of_isPositiveExistential ι hσ,
    realize_of_isPositive_of_leftInverse hσ.isPositive hρι⟩

end Sentence

end FormulaAndSentenceRetraction

end FirstOrder.Language

namespace TauCeti.Group

open FirstOrder FirstOrder.Language

/-- Canonical `Language.group[[A]]`-structure on a group `G` interpreting the group symbols via
`TauCeti.Group.structureOfGroup G` and the named constants `A` via `c : A → G`. -/
@[instance_reducible]
def coeffStructure {G A : Type*} [One G] [Inv G] [Mul G] (c : A → G) :
    Language.group[[A]].Structure G :=
  @Language.withConstantsStructure Language.group G (structureOfGroup G) A
    (Language.constantsOn.structure c)

end TauCeti.Group

namespace MonoidHom

open FirstOrder FirstOrder.Language TauCeti.Group

section GroupPreservation

variable {G H K A X : Type*} [Group G] [Group H] [Group K] {n : ℕ}

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Positive existential bounded formulas in `Language.group` are preserved along `φ : G →* H`. -/
theorem realize_of_isPositiveExistential (φ : G →* H) {ψ : Language.group.BoundedFormula X n}
    (hψ : ψ.IsPositiveExistential) {v : X → G} {xs : Fin n → G} (h : ψ.Realize v xs) :
    ψ.Realize (φ ∘ v) (φ ∘ xs) := by
  have hcoe : (φ.groupLanguageHom : G → H) = φ := funext φ.groupLanguageHom_apply
  simpa only [hcoe] using hψ.realize_hom φ.groupLanguageHom h

/-- Positive existential bounded formulas in `Language.group[[A]]` are preserved along any
coefficient-preserving group homomorphism `φ : G →* H`. -/
theorem realize_coeff_of_isPositiveExistential (φ : G →* H) {c : A → G} {d : A → H}
    (hc : ∀ a, φ (c a) = d a) {ψ : Language.group[[A]].BoundedFormula X n}
    (hψ : ψ.IsPositiveExistential) {v : X → G} {xs : Fin n → G} :
    @BoundedFormula.Realize _ G (coeffStructure c) X n ψ v xs →
    @BoundedFormula.Realize _ H (coeffStructure d) X n ψ (φ ∘ v) (φ ∘ xs) := by
  let _ : (Language.constantsOn A).Structure G := Language.constantsOn.structure c
  let _ : (Language.constantsOn A).Structure H := Language.constantsOn.structure d
  intro h
  have hcoe : (φ.coeffGroupLanguageHom c d hc : G → H) = φ :=
    funext (φ.coeffGroupLanguageHom_apply c d hc)
  simpa only [hcoe] using hψ.realize_hom (φ.coeffGroupLanguageHom c d hc) h

/-- Positive bounded formulas in `Language.group` are preserved along surjective `φ : G →* H`. -/
theorem realize_of_isPositive_of_surjective {φ : G →* H} (hφ : Function.Surjective φ)
    {ψ : Language.group.BoundedFormula X n} (hψ : ψ.IsPositive) {v : X → G} {xs : Fin n → G}
    (h : ψ.Realize v xs) : ψ.Realize (φ ∘ v) (φ ∘ xs) := by
  have hcoe : (φ.groupLanguageHom : G → H) = φ := funext φ.groupLanguageHom_apply
  have hsurj : Function.Surjective φ.groupLanguageHom := by rwa [hcoe]
  simpa only [hcoe] using hψ.realize_hom_of_surjective hsurj h

/-- Positive bounded formulas in `Language.group[[A]]` are preserved along any surjective
coefficient-preserving group homomorphism `φ : G →* H`. -/
theorem realize_coeff_of_isPositive_of_surjective {φ : G →* H} (hφ : Function.Surjective φ)
    {c : A → G} {d : A → H} (hc : ∀ a, φ (c a) = d a) {ψ : Language.group[[A]].BoundedFormula X n}
    (hψ : ψ.IsPositive) {v : X → G} {xs : Fin n → G} :
    @BoundedFormula.Realize _ G (coeffStructure c) X n ψ v xs →
    @BoundedFormula.Realize _ H (coeffStructure d) X n ψ (φ ∘ v) (φ ∘ xs) := by
  let _ : (Language.constantsOn A).Structure G := Language.constantsOn.structure c
  let _ : (Language.constantsOn A).Structure H := Language.constantsOn.structure d
  intro h
  have hcoe : (φ.coeffGroupLanguageHom c d hc : G → H) = φ :=
    funext (φ.coeffGroupLanguageHom_apply c d hc)
  have hsurj : Function.Surjective (φ.coeffGroupLanguageHom c d hc) := by rwa [hcoe]
  simpa only [hcoe] using hψ.realize_hom_of_surjective hsurj h

/-- If `ι : G → K` admits a group homomorphism retraction `ρ : K →* G`, then `K ⊨ σ → G ⊨ σ`
for every positive group sentence `σ`. -/
theorem realize_sentence_of_isPositive_of_leftInverse {ι : G → K} {ρ : K →* G}
    (hρι : Function.LeftInverse ρ ι) {σ : Language.group.Sentence} (hσ : σ.IsPositive)
    (hK : K ⊨ σ) : G ⊨ σ := by
  have hli : Function.LeftInverse ρ.groupLanguageHom ι := fun g ↦ by
    simpa only [groupLanguageHom_apply] using hρι g
  exact Sentence.realize_of_isPositive_of_leftInverse hσ hli hK

/-- If `ι : G →* K` admits a group homomorphism retraction `ρ : K →* G`, then `G ⊨ σ ↔ K ⊨ σ`
for every positive existential group sentence `σ`. -/
theorem realize_sentence_iff_of_isPositiveExistential_of_leftInverse {ι : G →* K} {ρ : K →* G}
    (hρι : Function.LeftInverse ρ ι) {σ : Language.group.Sentence}
    (hσ : σ.IsPositiveExistential) : G ⊨ σ ↔ K ⊨ σ := by
  have hli : Function.LeftInverse ρ.groupLanguageHom ι.groupLanguageHom := fun g ↦ by
    simpa only [groupLanguageHom_apply] using hρι g
  exact Sentence.realize_iff_of_isPositiveExistential_of_leftInverse hσ hli

end GroupPreservation

end MonoidHom

/-! ### 3. Sharpness Witnesses in `Language.group` and Purely Equational Normal Form -/

namespace FirstOrder.Language.group

open FirstOrder TauCeti TauCeti.Group

section SharpnessAndNormalForm

attribute [local instance] TauCeti.Group.structureOfGroup

/-- The positive universal sentence `∀ x, x = 1` in `Language.group`. -/
def forallEqOneSentence : Language.group.Sentence :=
  ∀' ((&0 : Language.group.Term (Empty ⊕ Fin 1)).bdEqual 1)

/-- Definitional expansion of `forallEqOneSentence`. -/
theorem forallEqOneSentence_def :
    forallEqOneSentence = ∀' ((&0 : Language.group.Term (Empty ⊕ Fin 1)).bdEqual 1) := rfl

/-- `forallEqOneSentence` is a positive sentence. -/
theorem isPositive_forallEqOneSentence : forallEqOneSentence.IsPositive :=
  (BoundedFormula.IsAtomic.equal _ _).isPositive.all

@[simp]
theorem realize_forallEqOneSentence_iff {G : Type*} [Group G] :
    G ⊨ forallEqOneSentence ↔ ∀ x : G, x = 1 := by
  simp [forallEqOneSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- The trivial group `Multiplicative Unit` models `forallEqOneSentence`. -/
theorem realize_unit_forallEqOneSentence : Multiplicative Unit ⊨ forallEqOneSentence :=
  realize_forallEqOneSentence_iff.mpr fun _ ↦ Subsingleton.elim _ _

/-- The infinite cyclic group `Multiplicative ℤ` does not model `forallEqOneSentence`. -/
theorem not_realize_multiplicative_int_forallEqOneSentence :
    ¬ Multiplicative ℤ ⊨ forallEqOneSentence := fun h ↦ by
  have h1 := congrArg Multiplicative.toAdd (realize_forallEqOneSentence_iff.mp h (.ofAdd 1))
  simp at h1

/-- `forallEqOneSentence` is positive but neither positive existential nor quantifier-free
positive. -/
theorem not_isPositiveExistential_forallEqOneSentence :
    ¬ forallEqOneSentence.IsPositiveExistential := fun hpe ↦
  not_realize_multiplicative_int_forallEqOneSentence
    (Sentence.realize_hom_of_isPositiveExistential
      (1 : Multiplicative Unit →* Multiplicative ℤ).groupLanguageHom hpe
      realize_unit_forallEqOneSentence)

/-- Sharpness of surjectivity: `forallEqOneSentence` is positive and holds in `Multiplicative Unit`,
yet fails in `Multiplicative ℤ` along `1 : Multiplicative Unit →* Multiplicative ℤ`. -/
theorem sharpness_surjectivity_forallEqOneSentence :
    Nontrivial (Multiplicative ℤ) ∧
      ¬ Function.Surjective (1 : Multiplicative Unit →* Multiplicative ℤ) ∧
      forallEqOneSentence.IsPositive ∧
      Multiplicative Unit ⊨ forallEqOneSentence ∧
      ¬ Multiplicative ℤ ⊨ forallEqOneSentence := by
  refine ⟨inferInstance, fun hsurj ↦ ?_, isPositive_forallEqOneSentence,
    realize_unit_forallEqOneSentence, not_realize_multiplicative_int_forallEqOneSentence⟩
  obtain ⟨_, hx⟩ := hsurj (.ofAdd 1); have h1 := congrArg Multiplicative.toAdd hx; simp at h1

/-- The existential non-positive sentence `∃ x, x ≠ 1` in `Language.group`. -/
def existsNeOneSentence : Language.group.Sentence :=
  ∃' (∼((&0 : Language.group.Term (Empty ⊕ Fin 1)).bdEqual 1))

/-- Definitional expansion of `existsNeOneSentence`. -/
theorem existsNeOneSentence_def :
    existsNeOneSentence = ∃' (∼((&0 : Language.group.Term (Empty ⊕ Fin 1)).bdEqual 1)) := rfl

/-- `existsNeOneSentence` is an existential sentence. -/
theorem isExistential_existsNeOneSentence : existsNeOneSentence.IsExistential :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not.isExistential.ex

@[simp]
theorem realize_existsNeOneSentence_iff {G : Type*} [Group G] :
    G ⊨ existsNeOneSentence ↔ ∃ x : G, x ≠ 1 := by
  simp [existsNeOneSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- The infinite cyclic group `Multiplicative ℤ` models `existsNeOneSentence`. -/
theorem realize_multiplicative_int_existsNeOneSentence :
    Multiplicative ℤ ⊨ existsNeOneSentence :=
  realize_existsNeOneSentence_iff.mpr ⟨Multiplicative.ofAdd 1, fun h ↦ by
    have h1 := congrArg Multiplicative.toAdd h; simp at h1⟩

/-- The trivial group `Multiplicative Unit` does not model `existsNeOneSentence`. -/
theorem not_realize_unit_existsNeOneSentence : ¬ Multiplicative Unit ⊨ existsNeOneSentence := by
  rw [realize_existsNeOneSentence_iff]; rintro ⟨x, hx⟩; exact hx (Subsingleton.elim x 1)

/-- `existsNeOneSentence` is not positive, since it holds in `Multiplicative ℤ` and fails in
`Multiplicative Unit` along the surjection `1 : Multiplicative ℤ →* Multiplicative Unit`. -/
theorem not_isPositive_existsNeOneSentence : ¬ existsNeOneSentence.IsPositive := by
  intro hpos
  have hsurj : Function.Surjective
      (1 : Multiplicative ℤ →* Multiplicative Unit).groupLanguageHom :=
    fun u ↦ ⟨1, Subsingleton.elim _ u⟩
  exact not_realize_unit_existsNeOneSentence
    (Sentence.realize_hom_of_isPositive_of_surjective hsurj hpos
      realize_multiplicative_int_existsNeOneSentence)

/-- Sharpness of positivity: `1 : Multiplicative ℤ →* Multiplicative Unit` is surjective and
`existsNeOneSentence` holds in `Multiplicative ℤ`, yet fails in `Multiplicative Unit`. -/
theorem sharpness_positivity_existsNeOneSentence :
    Nontrivial (Multiplicative ℤ) ∧
      Function.Surjective (1 : Multiplicative ℤ →* Multiplicative Unit) ∧
      existsNeOneSentence.IsExistential ∧ ¬ existsNeOneSentence.IsPositive ∧
      Multiplicative ℤ ⊨ existsNeOneSentence ∧
      ¬ Multiplicative Unit ⊨ existsNeOneSentence :=
  ⟨inferInstance, fun u ↦ ⟨1, Subsingleton.elim _ u⟩, isExistential_existsNeOneSentence,
    not_isPositive_existsNeOneSentence, realize_multiplicative_int_existsNeOneSentence,
    not_realize_unit_existsNeOneSentence⟩

/-- Non-vacuity positive witness for `BoundedFormula.IsQFPositive` over `Language.group`. -/
theorem exists_isQFPositive_sentence :
    Nontrivial (Multiplicative ℤ) ∧
      ∃ σ : Language.group.Sentence, σ.IsQFPositive ∧ Multiplicative ℤ ⊨ σ :=
  ⟨inferInstance, (1 : Language.group.Term (Empty ⊕ Fin 0)).bdEqual 1,
    (BoundedFormula.IsAtomic.equal _ _).isQFPositive, by simp [Sentence.Realize, Formula.Realize]⟩

/-- Non-tautology negative witness for `BoundedFormula.IsQFPositive` over `Language.group`. -/
theorem exists_not_isQFPositive_sentence :
    Nontrivial (Multiplicative ℤ) ∧
      ∃ σ : Language.group.Sentence, ¬ σ.IsQFPositive ∧ Multiplicative ℤ ⊨ σ :=
  ⟨inferInstance, existsNeOneSentence,
    fun h ↦ not_isPositive_existsNeOneSentence h.isPositive,
    realize_multiplicative_int_existsNeOneSentence⟩

/-- **Uniform purely equational disjunctive normal form (`EqIneqSystem` form)**: every
quantifier-free positive `φ` in `Language.group[[A]]` is uniformly equivalent to a finite
disjunction of purely equational systems (`S.ineqs = []`). -/
theorem qfPositive_iff_systems {X A : Type*} {n : ℕ}
    {φ : Language.group[[A]].BoundedFormula X n} (hφ : φ.IsQFPositive) :
    ∃ systems : List (EqIneqSystem (X ⊕ Fin n) A),
      (∀ S ∈ systems, S.ineqs = []) ∧
      ∀ (G : Type*) [Group G] (c : A → G) (v : X → G) (xs : Fin n → G),
        @BoundedFormula.Realize _ G (coeffStructure c) X n φ v xs ↔
          ∃ S ∈ systems, S.IsSolution (Sum.elim v xs) c := by
  induction hφ with
  | bot =>
    refine ⟨[], by simp, fun G _ c v xs ↦ ?_⟩
    let _ : (Language.constantsOn A).Structure G := Language.constantsOn.structure c; simp
  | top =>
    refine ⟨[EqIneqSystem.empty _ _], by simp, fun G _ c v xs ↦ ?_⟩
    let _ : (Language.constantsOn A).Structure G := Language.constantsOn.structure c; simp
  | of_isAtomic ha =>
    cases ha with
    | equal t s =>
      let w := Term.toWord t * (Term.toWord s)⁻¹
      refine ⟨[⟨[w], []⟩], by simp, fun G _ c v xs ↦ ?_⟩
      let _ : (Language.constantsOn A).Structure G := Language.constantsOn.structure c
      have heq : t.realize (Sum.elim v xs) = s.realize (Sum.elim v xs) ↔
          FreeGroup.lift (Sum.elim (Sum.elim v xs) c) w = 1 :=
        Term.realize_equal_iff c (Sum.elim v xs) t s
      simpa [EqIneqSystem.isSolution_iff, EqIneqSystem.eval_eq_lift, w] using heq
    | rel R _ =>
      rcases R with r | r <;> exact r.elim
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hP₁_ineq, hP₁⟩ := ih₁
    obtain ⟨P₂, hP₂_ineq, hP₂⟩ := ih₂
    refine ⟨EqIneqSystem.disjunctionProduct P₁ P₂, ?_, fun G _ c v xs ↦ ?_⟩
    · rintro U hU
      obtain ⟨s, hs, t, ht, rfl⟩ := (EqIneqSystem.mem_disjunctionProduct_iff P₁ P₂ U).mp hU
      simp [hP₁_ineq s hs, hP₂_ineq t ht]
    · let _ : (Language.constantsOn A).Structure G := Language.constantsOn.structure c
      rw [BoundedFormula.realize_inf, hP₁ G c v xs, hP₂ G c v xs,
        EqIneqSystem.exists_isSolution_disjunctionProduct]
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hP₁_ineq, hP₁⟩ := ih₁
    obtain ⟨P₂, hP₂_ineq, hP₂⟩ := ih₂
    refine ⟨P₁ ++ P₂, fun U hU ↦ (List.mem_append.mp hU).elim (hP₁_ineq U) (hP₂_ineq U),
      fun G _ c v xs ↦ ?_⟩
    let _ : (Language.constantsOn A).Structure G := Language.constantsOn.structure c
    simp only [BoundedFormula.realize_sup, hP₁ G c v xs, hP₂ G c v xs,
      List.mem_append, or_and_right, exists_or]

/-- **Uniform purely equational disjunctive normal form (word-list form)**: every quantifier-free
positive `φ` in `Language.group[[A]]` is uniformly equivalent to a finite disjunction of finite
word lists vanishing under `EqIneqSystem.eval (Sum.elim v xs) c`. -/
theorem qfPositive_iff_wordLists {X A : Type*} {n : ℕ}
    {φ : Language.group[[A]].BoundedFormula X n} (hφ : φ.IsQFPositive) :
    ∃ systems : List (List (FreeGroup ((X ⊕ Fin n) ⊕ A))),
      ∀ (G : Type*) [Group G] (c : A → G) (v : X → G) (xs : Fin n → G),
        @BoundedFormula.Realize _ G (coeffStructure c) X n φ v xs ↔
          ∃ S ∈ systems, ∀ w ∈ S, EqIneqSystem.eval (Sum.elim v xs) c w = 1 := by
  obtain ⟨sys, hineq, hsys⟩ := qfPositive_iff_systems hφ
  refine ⟨sys.map EqIneqSystem.eqs, fun G _ c v xs ↦ ?_⟩
  rw [hsys G c v xs]
  simp only [List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun S ↦ and_congr_right fun hS ↦ ?_
  simp [EqIneqSystem.isSolution_iff, hineq S hS]

end SharpnessAndNormalForm

end FirstOrder.Language.group

/-! ### 4. Unconditional Single-Equation Collapse over Nonabelian Free and Limit Groups -/

namespace IsFreeGroup

open TauCeti.GroupAlgGeom

variable {G H X : Type*} [Group G] [Group H] [IsFreeGroup H] {ι : G →* H} {a b : G}

/-- Over any free group `H` with `¬ Commute (ι a) (ι b)`, every finite system `S ⊆ G[X]` has the
same algebraic solution set `V ι S` as a single equation `V ι {s}`. -/
theorem exists_V_singleton_eq_of_finite (hab : ¬ Commute (ι a) (ι b))
    {S : Set (GX G X)} (hS : S.Finite) : ∃ s : GX G X, V ι {s} = V ι S :=
  TauCeti.GroupAlgGeom.exists_V_singleton_eq_of_finite isVaught isCSA hab hS

/-- Over any free group `H` with `¬ Commute (ι a) (ι b)`, every finite union `⋃ i ∈ t, V ι (S i)`
of algebraic sets of finite systems equals `V ι {s}` for a single equation `s ∈ G[X]`. -/
theorem exists_V_singleton_eq_biUnion (hab : ¬ Commute (ι a) (ι b)) {κ : Type*}
    (t : Finset κ) (S : κ → Set (GX G X)) (hS : ∀ i ∈ t, (S i).Finite) :
    ∃ s : GX G X, V ι {s} = ⋃ i ∈ t, V ι (S i) :=
  TauCeti.GroupAlgGeom.exists_V_singleton_eq_biUnion isVaught isCSA hab t S hS

end IsFreeGroup

namespace FreeGroup

open TauCeti.GroupAlgGeom

variable {G α X : Type*} [Group G] {ι : G →* FreeGroup α} {a b : G}

/-- Over `FreeGroup α` with `¬ Commute (ι a) (ι b)`, every finite system `S ⊆ G[X]` is cut out by a
single equation. -/
theorem exists_V_singleton_eq_of_finite (hab : ¬ Commute (ι a) (ι b))
    {S : Set (GX G X)} (hS : S.Finite) : ∃ s : GX G X, V ι {s} = V ι S :=
  IsFreeGroup.exists_V_singleton_eq_of_finite hab hS

/-- Over `FreeGroup α` with `¬ Commute (ι a) (ι b)`, every finite union of algebraic sets of finite
systems is cut out by a single equation. -/
theorem exists_V_singleton_eq_biUnion (hab : ¬ Commute (ι a) (ι b)) {κ : Type*}
    (t : Finset κ) (S : κ → Set (GX G X)) (hS : ∀ i ∈ t, (S i).Finite) :
    ∃ s : GX G X, V ι {s} = ⋃ i ∈ t, V ι (S i) :=
  IsFreeGroup.exists_V_singleton_eq_biUnion hab t S hS

end FreeGroup

namespace TauCeti.LimitGroup

open TauCeti.GroupAlgGeom

variable {G H X : Type*} [Group G] [Group H] {ι : G →* H} {a b : G}

namespace IsFullyResiduallyFree

/-- Over any fully residually free group `H` with `¬ Commute (ι a) (ι b)`, every finite system
`S ⊆ G[X]` has the same algebraic solution set as a single equation. -/
theorem exists_V_singleton_eq_of_finite (hH : IsFullyResiduallyFree H)
    (hab : ¬ Commute (ι a) (ι b)) {S : Set (GX G X)} (hS : S.Finite) :
    ∃ s : GX G X, V ι {s} = V ι S := by
  have _ : IsMulTorsionFree H := hH.isResiduallyFree.isMulTorsionFree
  exact TauCeti.GroupAlgGeom.exists_V_singleton_eq_of_finite hH.isVaught hH.isCSA hab hS

/-- Over any fully residually free group `H` with `¬ Commute (ι a) (ι b)`, every finite union
`⋃ i ∈ t, V ι (S i)` of algebraic sets of finite systems equals `V ι {s}`. -/
theorem exists_V_singleton_eq_biUnion (hH : IsFullyResiduallyFree H)
    (hab : ¬ Commute (ι a) (ι b)) {κ : Type*} (t : Finset κ) (S : κ → Set (GX G X))
    (hS : ∀ i ∈ t, (S i).Finite) : ∃ s : GX G X, V ι {s} = ⋃ i ∈ t, V ι (S i) := by
  have _ : IsMulTorsionFree H := hH.isResiduallyFree.isMulTorsionFree
  exact TauCeti.GroupAlgGeom.exists_V_singleton_eq_biUnion hH.isVaught hH.isCSA hab t S hS

end IsFullyResiduallyFree

namespace IsLimitGroup

/-- Over any limit group `H` with `¬ Commute (ι a) (ι b)`, every finite system `S ⊆ G[X]` has the
same algebraic solution set as a single equation. -/
theorem exists_V_singleton_eq_of_finite (hH : IsLimitGroup H)
    (hab : ¬ Commute (ι a) (ι b)) {S : Set (GX G X)} (hS : S.Finite) :
    ∃ s : GX G X, V ι {s} = V ι S :=
  hH.isFullyResiduallyFree.exists_V_singleton_eq_of_finite hab hS

/-- Over any limit group `H` with `¬ Commute (ι a) (ι b)`, every finite union of algebraic sets of
finite systems equals `V ι {s}` for a single equation `s ∈ G[X]`. -/
theorem exists_V_singleton_eq_biUnion (hH : IsLimitGroup H)
    (hab : ¬ Commute (ι a) (ι b)) {κ : Type*} (t : Finset κ) (S : κ → Set (GX G X))
    (hS : ∀ i ∈ t, (S i).Finite) : ∃ s : GX G X, V ι {s} = ⋃ i ∈ t, V ι (S i) :=
  hH.isFullyResiduallyFree.exists_V_singleton_eq_biUnion hab t S hS

end IsLimitGroup

end TauCeti.LimitGroup

namespace TauCeti.GroupAlgGeom

open FirstOrder FirstOrder.Language Monoid.Coprod TauCeti.Group

section QFPositiveCollapse

attribute [local instance] TauCeti.Group.structureOfGroup

/-- **Quantifier-free positive single-equation collapse over `FreeGroup A`**: for `a ≠ b` in `A`,
every quantifier-free positive `φ` in `Language.group[[A]].Formula X` is equivalent on `FreeGroup A`
(with `A` interpreted via `FreeGroup.of`) to a single word equation. -/
theorem exists_eval_eq_one_iff_of_isQFPositive {A X : Type*} {a b : A} (hab : a ≠ b)
    {φ : Language.group[[A]].Formula X} (hφ : φ.IsQFPositive) :
    ∃ s : GX (FreeGroup A) X, ∀ v : X → FreeGroup A,
      @Formula.Realize _ (FreeGroup A) (coeffStructure FreeGroup.of) X φ v ↔
        eval (.id (FreeGroup A)) v s = 1 := by
  obtain ⟨systems, hineq, hsys⟩ := FirstOrder.Language.group.qfPositive_iff_systems hφ
  let f : X ⊕ Fin 0 → X := Sum.elim id Fin.elim0
  let sysX : List (EqIneqSystem X A) := systems.map (EqIneqSystem.relabel f)
  let S_idx : Fin sysX.length → Set (GX (FreeGroup A) X) :=
    fun j ↦ (EqIneqSystem.toGX X FreeGroup.of) '' {w | w ∈ (sysX.get j).eqs}
  have hS_fin : ∀ j ∈ (Finset.univ : Finset (Fin sysX.length)), (S_idx j).Finite :=
    fun j _ ↦ (List.finite_toSet _).image _
  have hab_nc : ¬ Commute ((MonoidHom.id (FreeGroup A)) (FreeGroup.of a))
      ((MonoidHom.id (FreeGroup A)) (FreeGroup.of b)) :=
    fun hc ↦ hab (FreeGroup.eq_of_commute_of_of hc)
  obtain ⟨s, hs⟩ := FreeGroup.exists_V_singleton_eq_biUnion hab_nc Finset.univ S_idx hS_fin
  refine ⟨s, fun v ↦ ?_⟩
  let _ : (Language.constantsOn A).Structure (FreeGroup A) :=
    Language.constantsOn.structure FreeGroup.of
  have hmem_s : (eval (.id (FreeGroup A)) v s = 1) ↔ v ∈ V (.id (FreeGroup A)) {s} := by
    simp [mem_V]
  let xs0 : Fin 0 → FreeGroup A := Fin.elim0
  rw [← Formula.boundedFormula_realize_eq_realize φ v xs0]
  refine Iff.trans (hsys (FreeGroup A) FreeGroup.of v xs0) (Iff.trans ?_ (Iff.symm hmem_s))
  rw [hs]
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, mem_V, S_idx, Set.mem_image,
    Set.mem_ofPred_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    EqIneqSystem.eval_toGX, MonoidHom.coe_id, Function.id_comp]
  have hcomp : v ∘ f = Sum.elim v xs0 :=
    funext fun | .inl _ => rfl | .inr i => i.elim0
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, hsol⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_map_of_mem (f := EqIneqSystem.relabel f) hS)
    refine ⟨j, ?_⟩
    rw [hj]
    exact ((EqIneqSystem.isSolution_iff _ _ _).mp
      ((EqIneqSystem.isSolution_relabel f S v FreeGroup.of).mpr (hcomp.symm ▸ hsol))).1
  · rintro ⟨j, hj⟩
    obtain ⟨S, hS, hSj⟩ := List.mem_map.mp (List.get_mem sysX j)
    refine ⟨S, hS, ?_⟩
    rw [← hcomp, ← EqIneqSystem.isSolution_relabel, hSj, EqIneqSystem.isSolution_iff]
    have hi : (sysX.get j).ineqs = [] := by
      rw [← hSj, EqIneqSystem.ineqs_relabel, hineq S hS, List.map_nil]
    exact ⟨hj, by rw [hi]; simp⟩

/-- Algebraic-set form of quantifier-free positive single-equation collapse over `FreeGroup A`
for `a ≠ b`. -/
theorem exists_mem_V_singleton_iff_of_isQFPositive {A X : Type*} {a b : A} (hab : a ≠ b)
    {φ : Language.group[[A]].Formula X} (hφ : φ.IsQFPositive) :
    ∃ s : GX (FreeGroup A) X, ∀ v : X → FreeGroup A,
      @Formula.Realize _ (FreeGroup A) (coeffStructure FreeGroup.of) X φ v ↔
        v ∈ V (.id (FreeGroup A)) {s} := by
  obtain ⟨s, hs⟩ := exists_eval_eq_one_iff_of_isQFPositive hab hφ
  exact ⟨s, fun v ↦ (hs v).trans (by simp [mem_V])⟩

end QFPositiveCollapse

/-! ### 5. Merzljakov's Formal Skolem Word Theorem -/

section MerzljakovGeneric

attribute [local instance] TauCeti.Group.structureOfGroup

/-- The generic parameter tuple `x_gen : X → GX G X` mapping each variable `x : X` to its free
generator `inr (FreeGroup.of x)` in `G[X] = G ∗ F(X)`. -/
def genericTuple (G : Type u) [Group G] (X : Type v) : X → GX G X :=
  fun x ↦ inr (FreeGroup.of x)

/-- Definitional expansion of `genericTuple`. -/
theorem genericTuple_def (G : Type u) [Group G] (X : Type v) :
    genericTuple G X = fun x ↦ inr (FreeGroup.of x) := rfl

@[simp, grind =]
theorem genericTuple_apply (G : Type u) [Group G] (X : Type v) (x : X) :
    genericTuple G X x = inr (FreeGroup.of x) := rfl

@[simp]
theorem eval_comp_genericTuple {G : Type u} [Group G] {X : Type v} {H : Type w} [Group H]
    (ι : G →* H) (v : X → H) : eval ι v ∘ genericTuple G X = v :=
  funext fun x ↦ eval_inr_of ι v x

/-- **Universe-polymorphic forward Merzljakov Skolem evaluation**: if `w : Fin k → GX G X`
realizes a positive existential `ψ` over `(GX G X, inl)` at `genericTuple G X`, then
`fun j ↦ eval ι v (w j)` realizes `ψ` over `(H, ι)` at `v` for every group `H : Type w`. -/
theorem merzljakov_skolem_eval {G : Type u} [Group G] {X : Type v} {k : ℕ}
    {ψ : Language.group[[G]].BoundedFormula X k} (hψ : ψ.IsPositiveExistential)
    {w : Fin k → GX G X}
    (hw : @BoundedFormula.Realize _ (GX G X) (coeffStructure (inl : G → GX G X)) X k ψ
      (genericTuple G X) w)
    (H : Type w) [Group H] (ι : G →* H) (v : X → H) :
    @BoundedFormula.Realize _ H (coeffStructure ι) X k ψ v (fun j ↦ eval ι v (w j)) := by
  have h1 := (eval ι v).realize_coeff_of_isPositiveExistential
    (c := (inl : G → GX G X)) (d := ι) (eval_inl ι v) hψ hw
  rwa [eval_comp_genericTuple] at h1

/-- **Universe-polymorphic Merzljakov Skolem extraction**: if `ψ.exs` holds at `genericTuple G X`
in `(GX G X, inl)` for a positive existential `ψ`, then formal Skolem words `w : Fin k → GX G X`
uniformly solve `ψ` across every group `H : Type w`, `ι : G →* H`, and `v : X → H`. -/
theorem merzljakov_exists_skolem_of_realize_exs {G : Type u} [Group G] {X : Type v} {k : ℕ}
    {ψ : Language.group[[G]].BoundedFormula X k} (hψ : ψ.IsPositiveExistential)
    (hgen : @Formula.Realize _ (GX G X) (coeffStructure (inl : G → GX G X)) X ψ.exs
      (genericTuple G X)) :
    ∃ w : Fin k → GX G X,
      @BoundedFormula.Realize _ (GX G X) (coeffStructure (inl : G → GX G X)) X k ψ
        (genericTuple G X) w ∧
      ∀ (H : Type w) [Group H] (ι : G →* H) (v : X → H),
        @BoundedFormula.Realize _ H (coeffStructure ι) X k ψ v (fun j ↦ eval ι v (w j)) := by
  let _ : (Language.constantsOn G).Structure (GX G X) :=
    Language.constantsOn.structure (inl : G → GX G X)
  obtain ⟨w, hw⟩ := BoundedFormula.realize_exs.mp hgen
  exact ⟨w, hw, fun H _ ι v ↦ merzljakov_skolem_eval hψ hw H ι v⟩

/-- **Merzljakov's Formal Skolem Word Theorem (universal `G[X]` form)**: equivalence of generic
realization at `genericTuple G X`, universal realization over `GX G X`, uniform formal Skolem word
evaluation across all groups `H : Type u` and `ι : G →* H`, and universal solvability across `H`. -/
theorem merzljakov_generic_tfae {G : Type u} [Group G] (X : Type u) {k : ℕ}
    {ψ : Language.group[[G]].BoundedFormula X k} (hψ : ψ.IsPositiveExistential) :
    List.TFAE [
      @Formula.Realize _ (GX G X) (coeffStructure (inl : G → GX G X)) X ψ.exs (genericTuple G X),
      ∀ x : X → GX G X, @Formula.Realize _ (GX G X) (coeffStructure (inl : G → GX G X)) X ψ.exs x,
      ∃ w : Fin k → GX G X, ∀ (H : Type u) [Group H] (ι : G →* H) (v : X → H),
        @BoundedFormula.Realize _ H (coeffStructure ι) X k ψ v (fun j ↦ eval ι v (w j)),
      ∀ (H : Type u) [Group H] (ι : G →* H) (v : X → H), ∃ y : Fin k → H,
        @BoundedFormula.Realize _ H (coeffStructure ι) X k ψ v y
    ] := by
  let _ : (Language.constantsOn G).Structure (GX G X) :=
    Language.constantsOn.structure (inl : G → GX G X)
  tfae_have 2 → 1 := fun h ↦ h (genericTuple G X)
  tfae_have 1 → 3 := fun h ↦ by
    obtain ⟨w, _, hw⟩ := merzljakov_exists_skolem_of_realize_exs.{u, u, u} hψ h
    exact ⟨w, hw⟩
  tfae_have 3 → 4 := fun ⟨w, hw⟩ H _ ι v ↦ ⟨fun j ↦ eval ι v (w j), hw H ι v⟩
  tfae_have 4 → 2 := fun h x ↦ BoundedFormula.realize_exs.mpr (h (GX G X) inl x)
  tfae_finish

end MerzljakovGeneric

end TauCeti.GroupAlgGeom

namespace FirstOrder.Language.group

open FirstOrder TauCeti

section MerzljakovFreeGroup

attribute [local instance] TauCeti.Group.structureOfGroup

/-- The coefficient-free $\forall\exists$-sentence `∀ x₁ … ∀ x_m ∃ y₁ … ∃ y_k, ψ(x, y)` in
`Language.group` associated to a bounded formula `ψ : Language.group.BoundedFormula (Fin m) k`. -/
def forallExistsSentence {m k : ℕ} (ψ : Language.group.BoundedFormula (Fin m) k) :
    Language.group.Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin m → Empty ⊕ Fin m) ψ.exs).alls

/-- Definitional expansion of `forallExistsSentence`. -/
theorem forallExistsSentence_def {m k : ℕ} (ψ : Language.group.BoundedFormula (Fin m) k) :
    forallExistsSentence ψ =
      (BoundedFormula.relabel (Sum.inr : Fin m → Empty ⊕ Fin m) ψ.exs).alls := rfl

/-- When `ψ` is positive existential, `forallExistsSentence ψ` is a positive sentence. -/
theorem isPositive_forallExistsSentence {m k : ℕ} {ψ : Language.group.BoundedFormula (Fin m) k}
    (hψ : ψ.IsPositiveExistential) : (forallExistsSentence ψ).IsPositive :=
  ((hψ.exs.isPositive).relabel (Sum.inr : Fin m → Empty ⊕ Fin m)).alls

/-- In any group `H`, `H ⊨ forallExistsSentence ψ` iff for every parameter tuple `x : Fin m → H`
there exists a witness tuple `y : Fin k → H` realizing `ψ`. -/
@[simp, grind =]
theorem realize_forallExistsSentence {H : Type u} [Group H] {m k : ℕ}
    (ψ : Language.group.BoundedFormula (Fin m) k) :
    H ⊨ forallExistsSentence ψ ↔ ∀ x : Fin m → H, ∃ y : Fin k → H, ψ.Realize x y := by
  rw [forallExistsSentence, Sentence.Realize, BoundedFormula.realize_alls]
  exact forall_congr' fun _ ↦ (Formula.realize_relabel_sumInr _).trans BoundedFormula.realize_exs

/-- **Universe-polymorphic Merzljakov evaluation over `FreeGroup (Fin m)`**: if positive
existential `ψ` holds in `FreeGroup (Fin m)` at `(FreeGroup.of, w)`, then
`fun j ↦ FreeGroup.lift v (w j)` realizes `ψ` in any group `H : Type u` at `v : Fin m → H`. -/
theorem merzljakov_freeGroup_skolem_lift {m k : ℕ} {ψ : Language.group.BoundedFormula (Fin m) k}
    (hψ : ψ.IsPositiveExistential) {w : Fin k → FreeGroup (Fin m)}
    (hw : ψ.Realize FreeGroup.of w) (H : Type u) [Group H] (v : Fin m → H) :
    ψ.Realize v (fun j ↦ FreeGroup.lift v (w j)) := by
  have h1 := (FreeGroup.lift v).realize_of_isPositiveExistential hψ hw
  have hcomp : FreeGroup.lift v ∘ FreeGroup.of = v := funext fun i ↦ FreeGroup.lift_apply_of
  simpa only [hcomp, Function.comp_def] using h1

private lemma surjective_lift_freeGroup_of_rightInverse {α : Type*} {m : ℕ}
    (f : α → FreeGroup (Fin m)) (g : Fin m → α) (hfg : ∀ i : Fin m, f (g i) = FreeGroup.of i) :
    Function.Surjective (FreeGroup.lift f) := fun u ↦
  ⟨FreeGroup.map g u, DFunLike.congr_fun
    (FreeGroup.ext_hom ((FreeGroup.lift f).comp (FreeGroup.map g)) (.id _) fun i ↦ by simp [hfg i])
    u⟩

private lemma surjective_groupLanguageHom {G H : Type*} [Group G] [Group H] {π : G →* H}
    (hπ : Function.Surjective π) : Function.Surjective π.groupLanguageHom := by
  have hcoe : (π.groupLanguageHom : G → H) = π := funext π.groupLanguageHom_apply
  rwa [hcoe]

/-- **Merzljakov's Formal Skolem Word Theorem for positive $\forall\exists$-sentences**:
equivalence of validity in all groups `H`, validity in `FreeGroup ℕ`, validity in
`FreeGroup (Fin m)`, and formal Skolem word witnesses in `FreeGroup (Fin m)`. -/
theorem merzljakov_freeGroup_tfae {m k : ℕ} {ψ : Language.group.BoundedFormula (Fin m) k}
    (hψ : ψ.IsPositiveExistential) :
    List.TFAE [
      ∀ (H : Type) [Group H], H ⊨ forallExistsSentence ψ,
      FreeGroup ℕ ⊨ forallExistsSentence ψ,
      FreeGroup (Fin m) ⊨ forallExistsSentence ψ,
      ∃ w : Fin k → FreeGroup (Fin m), ψ.Realize FreeGroup.of w ∧
        ∀ (H : Type) [Group H] (v : Fin m → H), ψ.Realize v (fun j ↦ FreeGroup.lift v (w j))
    ] := by
  tfae_have 1 → 2 := fun h ↦ h (FreeGroup ℕ)
  tfae_have 2 → 3 := fun h ↦ by
    have hsurj := surjective_groupLanguageHom
      (surjective_lift_freeGroup_of_rightInverse
        (fun j : ℕ ↦ if hj : j < m then FreeGroup.of ⟨j, hj⟩ else 1) Fin.val
        fun i ↦ dite_eq_left i.2)
    exact Sentence.realize_hom_of_isPositive_of_surjective hsurj
      (isPositive_forallExistsSentence hψ) h
  tfae_have 3 → 4 := fun h ↦ by
    obtain ⟨w, hw⟩ := (realize_forallExistsSentence ψ).mp h FreeGroup.of
    exact ⟨w, hw, fun H _ v ↦ merzljakov_freeGroup_skolem_lift hψ hw H v⟩
  tfae_have 4 → 1 := fun ⟨w, _, hw⟩ H _ ↦
    (realize_forallExistsSentence ψ).mpr fun v ↦ ⟨fun j ↦ FreeGroup.lift v (w j), hw H v⟩
  tfae_finish

/-- Universe-polymorphic validity of `forallExistsSentence ψ`: for positive existential `ψ`,
`forallExistsSentence ψ` holds in every group `H : Type u` iff it holds in `FreeGroup (Fin m)`. -/
theorem realize_forallExistsSentence_forall_iff_univ {m k : ℕ}
    {ψ : Language.group.BoundedFormula (Fin m) k} (hψ : ψ.IsPositiveExistential) :
    (∀ (H : Type u) [Group H], H ⊨ forallExistsSentence ψ) ↔
      FreeGroup (Fin m) ⊨ forallExistsSentence ψ := by
  refine ⟨fun h ↦ ?_, fun h H _ ↦ ?_⟩
  · have hsurj := surjective_groupLanguageHom
      (π := (FreeGroup.freeGroupCongr (Equiv.ulift : ULift.{u} (Fin m) ≃ Fin m)).toMonoidHom)
      (FreeGroup.freeGroupCongr Equiv.ulift).surjective
    exact Sentence.realize_hom_of_isPositive_of_surjective hsurj
      (isPositive_forallExistsSentence hψ) (h (FreeGroup (ULift.{u} (Fin m))))
  · obtain ⟨w, hw⟩ := (realize_forallExistsSentence ψ).mp h FreeGroup.of
    exact (realize_forallExistsSentence ψ).mpr fun v ↦
      ⟨fun j ↦ FreeGroup.lift v (w j), merzljakov_freeGroup_skolem_lift hψ hw H v⟩

/-- For `n ≥ m` and positive existential `ψ`, `FreeGroup (Fin n) ⊨ forallExistsSentence ψ` iff
`FreeGroup (Fin m) ⊨ forallExistsSentence ψ`. -/
theorem realize_forallExistsSentence_freeGroup_fin_iff {m n k : ℕ} (hmn : m ≤ n)
    {ψ : Language.group.BoundedFormula (Fin m) k} (hψ : ψ.IsPositiveExistential) :
    FreeGroup (Fin n) ⊨ forallExistsSentence ψ ↔ FreeGroup (Fin m) ⊨ forallExistsSentence ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsurj := surjective_groupLanguageHom
      (surjective_lift_freeGroup_of_rightInverse
        (fun j : Fin n ↦ if hj : j.1 < m then FreeGroup.of ⟨j.1, hj⟩ else 1) (Fin.castLE hmn)
        fun i ↦ dite_eq_left i.2)
    exact Sentence.realize_hom_of_isPositive_of_surjective hsurj
      (isPositive_forallExistsSentence hψ) h
  · exact (realize_forallExistsSentence_forall_iff_univ.{0} hψ).mpr h (FreeGroup (Fin n))

/-! ### 6. Failure of Merzljakov's Theorem for Non-Positive $\forall\exists$-Sentences -/

/-- The non-positive $\forall\exists$-sentence `∀ x, (x = 1 ∨ ∃ y, ⁅x, y⁆ ≠ 1)` in
`Language.group`. -/
def nonPositiveForallExistsSentence : Language.group.Sentence :=
  ∀' (((&0 : Language.group.Term (Empty ⊕ Fin 1)).bdEqual 1) ⊔
    ∃' (∼(((&0 * &1 * (&0)⁻¹ * (&1)⁻¹ : Language.group.Term (Empty ⊕ Fin 2)).bdEqual 1))))

/-- Definitional expansion of `nonPositiveForallExistsSentence`. -/
theorem nonPositiveForallExistsSentence_def :
    nonPositiveForallExistsSentence = ∀' (((&0 : Language.group.Term (Empty ⊕ Fin 1)).bdEqual 1) ⊔
      ∃' (∼(((&0 * &1 * (&0)⁻¹ * (&1)⁻¹ : Language.group.Term (Empty ⊕ Fin 2)).bdEqual 1)))) :=
  rfl

@[simp]
theorem realize_nonPositiveForallExistsSentence_iff {G : Type*} [Group G] :
    G ⊨ nonPositiveForallExistsSentence ↔ ∀ x : G, x = 1 ∨ ∃ y : G, ⁅x, y⁆ ≠ 1 := by
  simp only [nonPositiveForallExistsSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
  exact forall_congr' fun _ ↦ or_congr (by simp [Fin.snoc])
    (exists_congr fun _ ↦ not_congr (by simp [commutatorElement_def, Fin.snoc]))

/-- The rank-`2` free group `FreeGroup (Fin 2)` models `nonPositiveForallExistsSentence`. -/
theorem realize_freeGroup_fin_two_nonPositiveForallExistsSentence :
    FreeGroup (Fin 2) ⊨ nonPositiveForallExistsSentence := by
  rw [realize_nonPositiveForallExistsSentence_iff]
  intro x
  by_cases hx : x = 1
  · exact Or.inl hx
  · refine Or.inr ?_
    by_contra hcomm_all
    push Not at hcomm_all
    have hc0 : Commute x (FreeGroup.of 0) :=
      commutatorElement_eq_one_iff_commute.mp (hcomm_all (FreeGroup.of 0))
    have hc1 : Commute x (FreeGroup.of 1) :=
      commutatorElement_eq_one_iff_commute.mp (hcomm_all (FreeGroup.of 1))
    have h01 : Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of 1) :=
      (Group.isCommTransitive_iff (FreeGroup (Fin 2))).mp IsFreeGroup.isCommTransitive
        (FreeGroup.of 0) x (FreeGroup.of 1) hx hc0.symm hc1
    exact Fin.zero_ne_one (FreeGroup.eq_of_commute_of_of h01)

/-- The rank-`1` free group `FreeGroup (Fin 1)` fails to model `nonPositiveForallExistsSentence`. -/
theorem not_realize_freeGroup_fin_one_nonPositiveForallExistsSentence :
    ¬ FreeGroup (Fin 1) ⊨ nonPositiveForallExistsSentence := by
  have _ : IsMulCommutative (FreeGroup (Fin 1)) :=
    FreeGroup.isMulCommutative_iff_subsingleton.mpr inferInstance
  rw [realize_nonPositiveForallExistsSentence_iff]
  intro h
  rcases h (FreeGroup.of 0) with hx1 | ⟨y, hxy⟩
  · exact FreeGroup.of_ne_one (0 : Fin 1) hx1
  · exact hxy (commutatorElement_eq_one_iff_commute.mpr (mul_comm' _ _))

/-- `nonPositiveForallExistsSentence` is not a positive sentence. -/
theorem not_isPositive_nonPositiveForallExistsSentence :
    ¬ nonPositiveForallExistsSentence.IsPositive := by
  intro hpos
  have hsurj := surjective_groupLanguageHom
    (surjective_lift_freeGroup_of_rightInverse
      (fun j : Fin 2 ↦ if hj : j.1 < 1 then FreeGroup.of ⟨j.1, hj⟩ else 1) (Fin.castLE (by omega))
      fun i ↦ dite_eq_left i.2)
  exact not_realize_freeGroup_fin_one_nonPositiveForallExistsSentence
    (Sentence.realize_hom_of_isPositive_of_surjective hsurj hpos
      realize_freeGroup_fin_two_nonPositiveForallExistsSentence)

/-- There is no formal word `w : FreeGroup (Fin 1)` witnessing `x = 1 ∨ ⁅x, w⁆ ≠ 1` at the
generator `x = FreeGroup.of 0` in `FreeGroup (Fin 1)`. -/
theorem not_exists_skolem_word_fin_one_commutator :
    ¬ ∃ w : FreeGroup (Fin 1),
      FreeGroup.of (0 : Fin 1) = 1 ∨ ⁅FreeGroup.of (0 : Fin 1), w⁆ ≠ 1 := by
  have _ : IsMulCommutative (FreeGroup (Fin 1)) :=
    FreeGroup.isMulCommutative_iff_subsingleton.mpr inferInstance
  rintro ⟨w, h0 | hcomm⟩
  · exact FreeGroup.of_ne_one (0 : Fin 1) h0
  · exact hcomm (commutatorElement_eq_one_iff_commute.mpr (mul_comm' _ _))

end MerzljakovFreeGroup

end FirstOrder.Language.group
