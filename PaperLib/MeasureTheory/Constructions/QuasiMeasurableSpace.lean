module

public import PaperLib.MeasureTheory.Constructions.SuslinBorelGraph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Quasi-Measurable Spaces, Cartesian Closure, and Quasi-Universal Spaces

This module develops Patrick Forré's theory of quasi-measurable spaces (QMS) and quasi-universal
spaces (QUS), solving Aumann's non-measurability obstruction for evaluation on function spaces:

1. **Quasi-measurable spaces and maps**: `PaperLib.MeasureTheory.QuasiMeasurableSpace mΩ A` equips
   a type `A` with a collection of distinguished random variables `Ω → A` containing constants and
   closed under precomposition with measurable endomorphisms of `(Ω, mΩ)`, yielding a complete
   API (`IsRandomVar`, `IsQuasiMeasurable`, `QuasiMeasurableMap`, `inducedMeasurableSpace`).
2. **Structural combinators and `IsBorelQMS`**: products, arbitrary dependent products, subtypes,
   comaps, standard spaces (`PUnit`, `Bool`, `ℕ`, `ℤ`, `ℝ`, `NNReal`, `EReal`, `ENNReal`), and the
   `IsBorelQMS mΩ A` compatibility class without introducing instance diamonds.
3. **Cartesian closed structure**: exponential space `QuasiMeasurableMap mΩ A B`, joint
   quasi-measurability of `evalMap`, currying equivalence `curryEquiv`, and quasi-measurability of
   pre- and post-composition.
4. **Induced $\sigma$-algebra and Forré's isomorphism**: when $\Omega$ is an uncountable Polish
   Borel space equipped with `mΩ = MeasurableSpace.universallyMeasurable Ω`, the induced
   $\sigma$-algebra on any standard Borel space coincides with the universal $\sigma$-algebra
   (`inducedMeasurableSpace_eq_universallyMeasurable`). Moreover, `InducedEvent mΩ A` is
   QMS-isomorphic to `QuasiMeasurableMap mΩ A Bool` (`boolMapEquivInducedEvent`, Forré Lemma 2.51).
5. **Analytic-graph infimum measurability**: `isSuslinSpace_ereal` and universal measurability of
   parametric infima over analytic subgraphs (`AnalyticSet.measurable_sInf_of_isSuslinSpace`).

## Main declarations

- `PaperLib.MeasureTheory.QuasiMeasurableSpace`, `PaperLib.MeasureTheory.IsRandomVar`,
  `PaperLib.MeasureTheory.QuasiMeasurableSpace.ofMeasurable`,
  `PaperLib.MeasureTheory.QuasiMeasurableSpace.sampleSpace`,
  `PaperLib.MeasureTheory.QuasiMeasurableSpace.comap`,
  `PaperLib.MeasureTheory.IsBorelQMS`.
- `PaperLib.MeasureTheory.IsQuasiMeasurable`, `PaperLib.MeasureTheory.QuasiMeasurableMap`,
  `PaperLib.MeasureTheory.QuasiMeasurableSpace.inducedMeasurableSpace`,
  `PaperLib.MeasureTheory.inducedMeasurableSpace_eq_universallyMeasurable`.
- `PaperLib.MeasureTheory.QuasiMeasurableMap.evalMap`,
  `PaperLib.MeasureTheory.QuasiMeasurableMap.curry`,
  `PaperLib.MeasureTheory.QuasiMeasurableMap.uncurry`,
  `PaperLib.MeasureTheory.QuasiMeasurableMap.curryEquiv`,
  `PaperLib.MeasureTheory.QuasiMeasurableMap.precomp`,
  `PaperLib.MeasureTheory.QuasiMeasurableMap.postcomp`.
- `PaperLib.MeasureTheory.QuasiMeasurableSpace.InducedEvent`,
  `PaperLib.MeasureTheory.QuasiMeasurableSpace.boolMapEquivInducedEvent`.
- `PaperLib.MeasureTheory.isSuslinSpace_ereal`,
  `PaperLib.MeasureTheory.AnalyticSet.measurable_sInf_of_isSuslinSpace`,
  `PaperLib.MeasureTheory.isRandomVar_sInf_of_analytic_pullback`,
  `PaperLib.MeasureTheory.isRandomVar_sInf_of_analytic`.
- `PaperLib.MeasureTheory.isQuasiMeasurable_indicator_analytic_real_bool`,
  `PaperLib.MeasureTheory.not_isQuasiMeasurable_vitali_real_bool`: `[Nontrivial]` QUS witnesses.
-/

public section

open Set Function Filter Topology MeasurableSpace MeasureTheory
open scoped NNReal ENNReal

namespace PaperLib.MeasureTheory

/-! ### Core QMS definitions, random variables, and quasi-measurable maps -/

section Core

/-- A quasi-measurable space over a sample measurable space `(Ω, mΩ)` equips a type `A` with a
set of distinguished random variables `Ω → A` containing constants and closed under precomposition
with measurable endomorphisms of `(Ω, mΩ)`. -/
@[ext]
class QuasiMeasurableSpace {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*) where
  /-- Distinguished set of random variables `Ω → A`. -/
  isRV : Set (Ω → A)
  /-- Every constant map `Ω → A` is a random variable. -/
  const_mem : ∀ a : A, (fun _ ↦ a) ∈ isRV
  /-- Precomposing a random variable with an `(mΩ, mΩ)`-measurable map yields a random variable. -/
  comp_measurable : ∀ {α : Ω → A} {φ : Ω → Ω},
    α ∈ isRV → @Measurable Ω Ω mΩ mΩ φ → (α ∘ φ) ∈ isRV

/-- Explicit-`mΩ` predicate stating that `α : Ω → A` is a distinguished random variable in the
quasi-measurable space `A` over `(Ω, mΩ)`. -/
def IsRandomVar {Ω : Type*} (mΩ : MeasurableSpace Ω) {A : Type*} [QuasiMeasurableSpace mΩ A]
    (α : Ω → A) : Prop :=
  α ∈ QuasiMeasurableSpace.isRV (mΩ := mΩ)

theorem isRandomVar_def {Ω : Type*} (mΩ : MeasurableSpace Ω) {A : Type*}
    [QuasiMeasurableSpace mΩ A] (α : Ω → A) :
    IsRandomVar mΩ α = (α ∈ QuasiMeasurableSpace.isRV (mΩ := mΩ)) := by
  rfl

@[simp]
theorem isRandomVar_const {Ω : Type*} (mΩ : MeasurableSpace Ω) {A : Type*}
    [QuasiMeasurableSpace mΩ A] (a : A) :
    IsRandomVar mΩ (fun _ : Ω ↦ a) :=
  QuasiMeasurableSpace.const_mem a

theorem IsRandomVar.comp_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {A : Type*}
    [QuasiMeasurableSpace mΩ A] {α : Ω → A} {φ : Ω → Ω}
    (hα : IsRandomVar mΩ α) (hφ : @Measurable Ω Ω mΩ mΩ φ) :
    IsRandomVar mΩ (α ∘ φ) :=
  QuasiMeasurableSpace.comp_measurable hα hφ

/-- A function `f : A → B` between quasi-measurable spaces over `(Ω, mΩ)` is quasi-measurable if
postcomposition sends random variables on `A` to random variables on `B`. -/
def IsQuasiMeasurable {Ω : Type*} (mΩ : MeasurableSpace Ω) {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] (f : A → B) : Prop :=
  ∀ ⦃α : Ω → A⦄, IsRandomVar mΩ α → IsRandomVar mΩ (f ∘ α)

theorem isQuasiMeasurable_def {Ω : Type*} (mΩ : MeasurableSpace Ω) {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] (f : A → B) :
    IsQuasiMeasurable mΩ f = ∀ ⦃α : Ω → A⦄, IsRandomVar mΩ α → IsRandomVar mΩ (f ∘ α) := by
  rfl

theorem isQuasiMeasurable_id {Ω : Type*} (mΩ : MeasurableSpace Ω) {A : Type*}
    [QuasiMeasurableSpace mΩ A] :
    IsQuasiMeasurable mΩ (id : A → A) :=
  fun _ hα ↦ hα

theorem isQuasiMeasurable_const {Ω : Type*} (mΩ : MeasurableSpace Ω) {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] (b : B) :
    IsQuasiMeasurable mΩ (fun _ : A ↦ b) :=
  fun _ _ ↦ isRandomVar_const mΩ b

theorem IsQuasiMeasurable.comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B C : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    {g : B → C} {f : A → B} (hg : IsQuasiMeasurable mΩ g) (hf : IsQuasiMeasurable mΩ f) :
    IsQuasiMeasurable mΩ (g ∘ f) :=
  fun _ hα ↦ hg (hf hα)

/-- Bundled morphism of quasi-measurable spaces over `(Ω, mΩ)`. -/
structure QuasiMeasurableMap {Ω : Type*} (mΩ : MeasurableSpace Ω) (A B : Type*)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] where
  /-- Underlying function of a quasi-measurable map. -/
  toFun : A → B
  /-- Preservation of distinguished random variables. -/
  isQuasiMeasurable' : IsQuasiMeasurable mΩ toFun

namespace QuasiMeasurableMap

instance {Ω : Type*} (mΩ : MeasurableSpace Ω) (A B : Type*)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] :
    FunLike (QuasiMeasurableMap mΩ A B) A B where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    {f g : QuasiMeasurableMap mΩ A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    (f : A → B) (hf : IsQuasiMeasurable mΩ f) :
    ((⟨f, hf⟩ : QuasiMeasurableMap mΩ A B) : A → B) = f := by
  rfl

theorem isQuasiMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    (f : QuasiMeasurableMap mΩ A B) :
    IsQuasiMeasurable mΩ f :=
  f.isQuasiMeasurable'

theorem isRandomVar_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    (f : QuasiMeasurableMap mΩ A B) {α : Ω → A} (hα : IsRandomVar mΩ α) :
    IsRandomVar mΩ (f ∘ α) :=
  f.isQuasiMeasurable hα

/-- Identity quasi-measurable map. -/
def id {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*) [QuasiMeasurableSpace mΩ A] :
    QuasiMeasurableMap mΩ A A where
  toFun := _root_.id
  isQuasiMeasurable' := isQuasiMeasurable_id mΩ

@[simp]
theorem id_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {A : Type*}
    [QuasiMeasurableSpace mΩ A] (a : A) :
    id mΩ A a = a := by
  rfl

/-- Constant quasi-measurable map. -/
def const {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*) {B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] (b : B) :
    QuasiMeasurableMap mΩ A B where
  toFun := fun _ ↦ b
  isQuasiMeasurable' := isQuasiMeasurable_const mΩ b

@[simp]
theorem const_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] (b : B) (a : A) :
    const mΩ A b a = b := by
  rfl

/-- Composition of quasi-measurable maps. -/
def comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B C : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (g : QuasiMeasurableMap mΩ B C) (f : QuasiMeasurableMap mΩ A B) :
    QuasiMeasurableMap mΩ A C where
  toFun := g ∘ f
  isQuasiMeasurable' := g.isQuasiMeasurable.comp f.isQuasiMeasurable

@[simp]
theorem comp_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B C : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (g : QuasiMeasurableMap mΩ B C) (f : QuasiMeasurableMap mΩ A B) (a : A) :
    g.comp f a = g (f a) := by
  rfl

end QuasiMeasurableMap

/-- The $\sigma$-algebra induced on `A` by all distinguished random variables `Ω → A`. -/
@[instance_reducible]
def QuasiMeasurableSpace.inducedMeasurableSpace {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (A : Type*) [QuasiMeasurableSpace mΩ A] : MeasurableSpace A where
  MeasurableSet' s := ∀ ⦃α : Ω → A⦄, IsRandomVar mΩ α → MeasurableSet[mΩ] (α ⁻¹' s)
  measurableSet_empty _ _ := @MeasurableSet.empty Ω mΩ
  measurableSet_compl _ hs _ hα := @MeasurableSet.compl Ω _ mΩ (hs hα)
  measurableSet_iUnion _ hs _ hα := by
    let _ := mΩ
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun n ↦ hs n hα

theorem measurableSet_inducedMeasurableSpace_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {A : Type*} [QuasiMeasurableSpace mΩ A] {s : Set A} :
    MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace mΩ A] s ↔
      ∀ ⦃α : Ω → A⦄, IsRandomVar mΩ α → MeasurableSet[mΩ] (α ⁻¹' s) := by
  rfl

theorem IsQuasiMeasurable.measurable_induced {Ω : Type*} {mΩ : MeasurableSpace Ω} {A B : Type*}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] {f : A → B}
    (hf : IsQuasiMeasurable mΩ f) :
    @Measurable A B (QuasiMeasurableSpace.inducedMeasurableSpace mΩ A)
      (QuasiMeasurableSpace.inducedMeasurableSpace mΩ B) f :=
  fun _ hs _ hα ↦ hs (hf hα)

end Core

/-! ### Standard Borel QMS instances, products, countable products, and subtypes -/

section StandardAndCombinators

/-- Quasi-measurable space on a measurable space `(A, mA)` whose random variables are all
`(mΩ, mA)`-measurable maps `Ω → A`. Defined as an explicit constructor rather than a global
instance to avoid diamonds with structural product and function instances. -/
@[instance_reducible]
def QuasiMeasurableSpace.ofMeasurable {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*)
    [mA : MeasurableSpace A] : QuasiMeasurableSpace mΩ A where
  isRV := {α | @Measurable Ω A mΩ mA α}
  const_mem a := @measurable_const A Ω mA mΩ a
  comp_measurable hα hφ := hα.comp hφ

theorem isRandomVar_ofMeasurable_iff {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*)
    [mA : MeasurableSpace A] {α : Ω → A} :
    @IsRandomVar Ω mΩ A (QuasiMeasurableSpace.ofMeasurable mΩ A) α ↔ @Measurable Ω A mΩ mA α := by
  rfl

/-- Sample space `(Ω, mΩ)` regarded as a quasi-measurable space over itself. -/
@[instance_reducible]
def QuasiMeasurableSpace.sampleSpace (Ω : Type*) (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ Ω :=
  @QuasiMeasurableSpace.ofMeasurable Ω mΩ Ω mΩ

theorem isRandomVar_sampleSpace_iff {Ω : Type*} (mΩ : MeasurableSpace Ω) {φ : Ω → Ω} :
    @IsRandomVar Ω mΩ Ω (QuasiMeasurableSpace.sampleSpace Ω mΩ) φ ↔ @Measurable Ω Ω mΩ mΩ φ := by
  rfl

/-- Pullback quasi-measurable space structure along a map `f : A → B`. -/
@[instance_reducible]
def QuasiMeasurableSpace.comap {Ω A B : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ B] (f : A → B) : QuasiMeasurableSpace mΩ A where
  isRV := {α | IsRandomVar mΩ (f ∘ α)}
  const_mem a := isRandomVar_const mΩ (f a)
  comp_measurable hα hφ := hα.comp_measurable hφ

theorem isRandomVar_comap_iff {Ω A B : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ B] {f : A → B} {α : Ω → A} :
    @IsRandomVar Ω mΩ A (QuasiMeasurableSpace.comap mΩ f) α ↔ IsRandomVar mΩ (f ∘ α) := by
  rfl

/-- Compatibility class recording that the distinguished random variables of `A` coincide with the
`(mΩ, mA)`-measurable maps `Ω → A`. -/
class IsBorelQMS {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*)
    [QuasiMeasurableSpace mΩ A] [mA : MeasurableSpace A] : Prop where
  /-- Characterization of random variables as `(mΩ, mA)`-measurable maps. -/
  isRandomVar_iff_measurable : ∀ α : Ω → A, IsRandomVar mΩ α ↔ @Measurable Ω A mΩ mA α

theorem isRandomVar_iff_measurable {Ω : Type*} (mΩ : MeasurableSpace Ω) {A : Type*}
    [QuasiMeasurableSpace mΩ A] [mA : MeasurableSpace A] [IsBorelQMS mΩ A] (α : Ω → A) :
    IsRandomVar mΩ α ↔ @Measurable Ω A mΩ mA α :=
  IsBorelQMS.isRandomVar_iff_measurable α

theorem isRandomVar_of_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {A : Type*}
    [QuasiMeasurableSpace mΩ A] [mA : MeasurableSpace A] [IsBorelQMS mΩ A] {α : Ω → A}
    (hα : @Measurable Ω A mΩ mA α) :
    IsRandomVar mΩ α :=
  (isRandomVar_iff_measurable mΩ α).mpr hα

theorem IsRandomVar.measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {A : Type*}
    [QuasiMeasurableSpace mΩ A] [mA : MeasurableSpace A] [IsBorelQMS mΩ A] {α : Ω → A}
    (hα : IsRandomVar mΩ α) :
    @Measurable Ω A mΩ mA α :=
  (isRandomVar_iff_measurable mΩ α).mp hα

instance instQuasiMeasurableSpacePUnit {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ PUnit :=
  QuasiMeasurableSpace.ofMeasurable mΩ PUnit

instance instIsBorelQMSPUnit {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    IsBorelQMS mΩ PUnit where
  isRandomVar_iff_measurable _ := Iff.rfl

instance instQuasiMeasurableSpaceBool {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ Bool :=
  QuasiMeasurableSpace.ofMeasurable mΩ Bool

instance instIsBorelQMSBool {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    IsBorelQMS mΩ Bool where
  isRandomVar_iff_measurable _ := Iff.rfl

instance instQuasiMeasurableSpaceNat {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ ℕ :=
  QuasiMeasurableSpace.ofMeasurable mΩ ℕ

instance instIsBorelQMSNat {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    IsBorelQMS mΩ ℕ where
  isRandomVar_iff_measurable _ := Iff.rfl

instance instQuasiMeasurableSpaceInt {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ ℤ :=
  QuasiMeasurableSpace.ofMeasurable mΩ ℤ

instance instIsBorelQMSInt {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    IsBorelQMS mΩ ℤ where
  isRandomVar_iff_measurable _ := Iff.rfl

noncomputable instance instQuasiMeasurableSpaceReal {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ ℝ :=
  QuasiMeasurableSpace.ofMeasurable mΩ ℝ

instance instIsBorelQMSReal {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    IsBorelQMS mΩ ℝ where
  isRandomVar_iff_measurable _ := Iff.rfl

noncomputable instance instQuasiMeasurableSpaceNNReal {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ ℝ≥0 :=
  QuasiMeasurableSpace.ofMeasurable mΩ ℝ≥0

instance instIsBorelQMSNNReal {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    IsBorelQMS mΩ ℝ≥0 where
  isRandomVar_iff_measurable _ := Iff.rfl

noncomputable instance instQuasiMeasurableSpaceEReal {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ EReal :=
  QuasiMeasurableSpace.ofMeasurable mΩ EReal

instance instIsBorelQMSEReal {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    IsBorelQMS mΩ EReal where
  isRandomVar_iff_measurable _ := Iff.rfl

noncomputable instance instQuasiMeasurableSpaceENNReal {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    QuasiMeasurableSpace mΩ ℝ≥0∞ :=
  QuasiMeasurableSpace.ofMeasurable mΩ ℝ≥0∞

instance instIsBorelQMSENNReal {Ω : Type*} (mΩ : MeasurableSpace Ω) :
    IsBorelQMS mΩ ℝ≥0∞ where
  isRandomVar_iff_measurable _ := Iff.rfl

/-- Product quasi-measurable space: a random variable into `A × B` is a pair of random variables
into `A` and `B`. -/
instance instQuasiMeasurableSpaceProd {Ω A B : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] :
    QuasiMeasurableSpace mΩ (A × B) where
  isRV := {α | IsRandomVar mΩ (Prod.fst ∘ α) ∧ IsRandomVar mΩ (Prod.snd ∘ α)}
  const_mem _ := ⟨isRandomVar_const mΩ _, isRandomVar_const mΩ _⟩
  comp_measurable h hφ := ⟨h.1.comp_measurable hφ, h.2.comp_measurable hφ⟩

@[simp, grind =]
theorem isRandomVar_prod_iff {Ω A B : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] {α : Ω → A × B} :
    IsRandomVar mΩ α ↔ IsRandomVar mΩ (Prod.fst ∘ α) ∧ IsRandomVar mΩ (Prod.snd ∘ α) := by
  rfl

instance instIsBorelQMSProd {Ω A B : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [IsBorelQMS mΩ A] [IsBorelQMS mΩ B] :
    IsBorelQMS mΩ (A × B) where
  isRandomVar_iff_measurable α := by
    let _ : MeasurableSpace Ω := mΩ
    rw [isRandomVar_prod_iff, isRandomVar_iff_measurable, isRandomVar_iff_measurable]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.prodMk h2, fun h ↦ ⟨measurable_fst.comp h, measurable_snd.comp h⟩⟩

theorem isQuasiMeasurable_fst {Ω A B : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] :
    IsQuasiMeasurable mΩ (Prod.fst : A × B → A) :=
  fun _ hα ↦ (isRandomVar_prod_iff.mp hα).1

theorem isQuasiMeasurable_snd {Ω A B : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] :
    IsQuasiMeasurable mΩ (Prod.snd : A × B → B) :=
  fun _ hα ↦ (isRandomVar_prod_iff.mp hα).2

theorem IsQuasiMeasurable.prodMk {Ω C A B : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ C] [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    {f : C → A} {g : C → B} (hf : IsQuasiMeasurable mΩ f) (hg : IsQuasiMeasurable mΩ g) :
    IsQuasiMeasurable mΩ (fun c ↦ (f c, g c)) :=
  fun _ hα ↦ isRandomVar_prod_iff.mpr ⟨hf hα, hg hα⟩

theorem IsQuasiMeasurable.prodMap {Ω A B A' B' : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    [QuasiMeasurableSpace mΩ A'] [QuasiMeasurableSpace mΩ B']
    {f : A → A'} {g : B → B'} (hf : IsQuasiMeasurable mΩ f) (hg : IsQuasiMeasurable mΩ g) :
    IsQuasiMeasurable mΩ (Prod.map f g) :=
  (hf.comp (isQuasiMeasurable_fst mΩ)).prodMk (hg.comp (isQuasiMeasurable_snd mΩ))

/-- Dependent product quasi-measurable space. -/
instance instQuasiMeasurableSpacePi {Ω ι : Type*} (X : ι → Type*) (mΩ : MeasurableSpace Ω)
    [∀ i, QuasiMeasurableSpace mΩ (X i)] :
    QuasiMeasurableSpace mΩ (∀ i, X i) where
  isRV := {α | ∀ i, IsRandomVar mΩ (fun ω ↦ α ω i)}
  const_mem a i := isRandomVar_const mΩ (a i)
  comp_measurable h hφ i := (h i).comp_measurable hφ

@[grind =]
theorem isRandomVar_pi_iff {Ω ι : Type*} {X : ι → Type*} {mΩ : MeasurableSpace Ω}
    [∀ i, QuasiMeasurableSpace mΩ (X i)] {α : Ω → ∀ i, X i} :
    IsRandomVar mΩ α ↔ ∀ i, IsRandomVar mΩ (fun ω ↦ α ω i) := by
  rfl

instance instIsBorelQMSPi {Ω ι : Type*} {X : ι → Type*} (mΩ : MeasurableSpace Ω)
    [∀ i, QuasiMeasurableSpace mΩ (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, IsBorelQMS mΩ (X i)] :
    IsBorelQMS mΩ (∀ i, X i) where
  isRandomVar_iff_measurable α := by
    let _ : MeasurableSpace Ω := mΩ
    simp only [isRandomVar_pi_iff, isRandomVar_iff_measurable]
    exact measurable_pi_iff.symm

theorem isQuasiMeasurable_apply {Ω ι : Type*} {X : ι → Type*} (mΩ : MeasurableSpace Ω)
    [∀ i, QuasiMeasurableSpace mΩ (X i)] (i : ι) :
    IsQuasiMeasurable mΩ (fun f : ∀ j, X j ↦ f i) :=
  fun _ hα ↦ isRandomVar_pi_iff.mp hα i

theorem isQuasiMeasurable_pi {Ω A ι : Type*} {X : ι → Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [∀ i, QuasiMeasurableSpace mΩ (X i)] {f : A → ∀ i, X i}
    (hf : ∀ i, IsQuasiMeasurable mΩ (fun a ↦ f a i)) :
    IsQuasiMeasurable mΩ f :=
  fun _ hα i ↦ hf i hα

/-- Subtype quasi-measurable space induced by `Subtype.val`. -/
instance instQuasiMeasurableSpaceSubtype {Ω A : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] (p : A → Prop) :
    QuasiMeasurableSpace mΩ {a : A // p a} :=
  QuasiMeasurableSpace.comap mΩ Subtype.val

@[simp, grind =]
theorem isRandomVar_subtype_iff {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] {p : A → Prop} {α : Ω → {a : A // p a}} :
    IsRandomVar mΩ α ↔ IsRandomVar mΩ (Subtype.val ∘ α) := by
  rfl

instance instIsBorelQMSSubtype {Ω A : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [mA : MeasurableSpace A] [IsBorelQMS mΩ A] (p : A → Prop) :
    IsBorelQMS mΩ {a : A // p a} where
  isRandomVar_iff_measurable α := by
    let _ : MeasurableSpace Ω := mΩ
    rw [isRandomVar_subtype_iff, isRandomVar_iff_measurable]
    exact ⟨fun h ↦ by
      simpa only [Function.comp_apply, Subtype.eta] using h.subtype_mk (h := fun ω ↦ (α ω).2),
      fun h ↦ measurable_subtype_coe.comp h⟩

theorem isQuasiMeasurable_subtype_val {Ω A : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] (p : A → Prop) :
    IsQuasiMeasurable mΩ (Subtype.val : {a : A // p a} → A) :=
  fun _ hα ↦ hα

theorem IsQuasiMeasurable.subtype_mk {Ω C A : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ C] [QuasiMeasurableSpace mΩ A] {p : A → Prop}
    {f : C → A} (hf : IsQuasiMeasurable mΩ f) (hp : ∀ c, p (f c)) :
    IsQuasiMeasurable mΩ (fun c ↦ (⟨f c, hp c⟩ : {a : A // p a})) :=
  fun _ hα ↦ hf hα

theorem isQuasiMeasurable_of_measurable {Ω A B : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [IsBorelQMS mΩ A] [IsBorelQMS mΩ B] {f : A → B} (hf : @Measurable A B mA mB f) :
    IsQuasiMeasurable mΩ f :=
  fun _ hα ↦ isRandomVar_of_measurable (hf.comp hα.measurable)

/-- Any map measurable from the universal $\sigma$-algebra of `X` to `(Y, mY)` remains measurable
into the universal $\sigma$-algebra of `Y` (by idempotence of universal measurability). -/
theorem measurable_universallyMeasurable_right {X Y : Type*} [mX : MeasurableSpace X]
    [mY : MeasurableSpace Y] {f : X → Y}
    (hf : @Measurable X Y (universallyMeasurable X) mY f) :
    @Measurable X Y (universallyMeasurable X) (universallyMeasurable Y) f := by
  have h1 : @Measurable X Y (@universallyMeasurable X (universallyMeasurable X))
      (universallyMeasurable Y) f :=
    @Measurable.universallyMeasurable X Y (universallyMeasurable X) mY f hf
  rwa [MeasurableSpace.universallyMeasurable_idem] at h1

theorem isQuasiMeasurable_of_universallyMeasurable {Ω A B : Type*}
    [mΩ : MeasurableSpace Ω]
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) B]
    [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    [IsBorelQMS (universallyMeasurable Ω) A] [IsBorelQMS (universallyMeasurable Ω) B]
    {f : A → B} (hf : @Measurable A B (universallyMeasurable A) mB f) :
    IsQuasiMeasurable (universallyMeasurable Ω) f := by
  intro α hα
  refine isRandomVar_of_measurable ?_
  have hα' : @Measurable Ω A (universallyMeasurable Ω) (universallyMeasurable A) α :=
    measurable_universallyMeasurable_right hα.measurable
  exact hf.comp hα'

end StandardAndCombinators

/-! ### Cartesian closed structure on quasi-measurable spaces -/

section Exponential

/-- Exponential QMS on `QuasiMeasurableMap mΩ A B` (Forré, Definition 2.13): a map
`β : Ω → QuasiMeasurableMap mΩ A B` is a random variable iff `ω ↦ β (φ ω) (α ω)` is a random
variable for every `α ∈ A^Ω` and `(mΩ, mΩ)`-measurable `φ : Ω → Ω`. -/
instance instQuasiMeasurableSpaceMap {Ω A B : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] :
    QuasiMeasurableSpace mΩ (QuasiMeasurableMap mΩ A B) where
  isRV := {β | ∀ (α : Ω → A) (φ : Ω → Ω),
    IsRandomVar mΩ α → @Measurable Ω Ω mΩ mΩ φ → IsRandomVar mΩ fun ω ↦ β (φ ω) (α ω)}
  const_mem f α _ hα _ := f.isRandomVar_comp hα
  comp_measurable hβ hψ α φ hα hφ := by
    simpa only [Function.comp_apply] using hβ α _ hα (hψ.comp hφ)

@[grind =]
theorem isRandomVar_map_iff {Ω A B : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    {β : Ω → QuasiMeasurableMap mΩ A B} :
    IsRandomVar mΩ β ↔
      ∀ (α : Ω → A) (φ : Ω → Ω),
        IsRandomVar mΩ α → @Measurable Ω Ω mΩ mΩ φ → IsRandomVar mΩ fun ω ↦ β (φ ω) (α ω) := by
  rfl

theorem isQuasiMeasurable_eval {Ω A B : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] :
    IsQuasiMeasurable mΩ (fun p : A × QuasiMeasurableMap mΩ A B ↦ p.2 p.1) := by
  intro γ hγ
  rcases isRandomVar_prod_iff.mp hγ with ⟨hγ₁, hγ₂⟩
  exact isRandomVar_map_iff.mp hγ₂ _ _root_.id hγ₁ (@measurable_id Ω mΩ)

/-- Evaluation map `A × QuasiMeasurableMap mΩ A B → B` as a quasi-measurable map. -/
def QuasiMeasurableMap.evalMap {Ω A B : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] :
    QuasiMeasurableMap mΩ (A × QuasiMeasurableMap mΩ A B) B where
  toFun p := p.2 p.1
  isQuasiMeasurable' := isQuasiMeasurable_eval mΩ

@[simp]
theorem QuasiMeasurableMap.evalMap_apply {Ω A B : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    (p : A × QuasiMeasurableMap mΩ A B) :
    QuasiMeasurableMap.evalMap mΩ p = p.2 p.1 := by
  rfl

/-- Currying of a quasi-measurable map on a product `A × B → C`. -/
def QuasiMeasurableMap.curry {Ω A B C : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (f : QuasiMeasurableMap mΩ (A × B) C) :
    QuasiMeasurableMap mΩ A (QuasiMeasurableMap mΩ B C) where
  toFun a :=
    { toFun := fun b ↦ f (a, b)
      isQuasiMeasurable' := fun β hβ ↦ by
        have hpair : IsRandomVar mΩ (fun ω ↦ (a, β ω)) :=
          isRandomVar_prod_iff.mpr ⟨isRandomVar_const mΩ a, hβ⟩
        exact f.isRandomVar_comp hpair }
  isQuasiMeasurable' := by
    intro α hα β φ hβ hφ
    have hpair : IsRandomVar mΩ (fun ω ↦ (α (φ ω), β ω)) :=
      isRandomVar_prod_iff.mpr ⟨hα.comp_measurable hφ, hβ⟩
    exact f.isRandomVar_comp hpair

@[simp]
theorem QuasiMeasurableMap.curry_apply {Ω A B C : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (f : QuasiMeasurableMap mΩ (A × B) C) (a : A) (b : B) :
    f.curry a b = f (a, b) := by
  rfl

/-- Uncurrying of a curried quasi-measurable map `A → B → C`. -/
def QuasiMeasurableMap.uncurry {Ω A B C : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (g : QuasiMeasurableMap mΩ A (QuasiMeasurableMap mΩ B C)) :
    QuasiMeasurableMap mΩ (A × B) C where
  toFun p := g p.1 p.2
  isQuasiMeasurable' := by
    intro γ hγ
    rcases isRandomVar_prod_iff.mp hγ with ⟨hγ₁, hγ₂⟩
    exact isRandomVar_map_iff.mp (g.isRandomVar_comp hγ₁) _ _root_.id hγ₂ (@measurable_id Ω mΩ)

@[simp]
theorem QuasiMeasurableMap.uncurry_apply {Ω A B C : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (g : QuasiMeasurableMap mΩ A (QuasiMeasurableMap mΩ B C)) (p : A × B) :
    g.uncurry p = g p.1 p.2 := by
  rfl

/-- Cartesian closure bijection between `QuasiMeasurableMap mΩ (A × B) C` and
`QuasiMeasurableMap mΩ A (QuasiMeasurableMap mΩ B C)`. -/
def QuasiMeasurableMap.curryEquiv {Ω A B C : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C] :
    QuasiMeasurableMap mΩ (A × B) C ≃
      QuasiMeasurableMap mΩ A (QuasiMeasurableMap mΩ B C) where
  toFun := QuasiMeasurableMap.curry
  invFun := QuasiMeasurableMap.uncurry
  left_inv f := by
    ext ⟨a, b⟩
    change f.curry.uncurry (a, b) = f (a, b)
    rw [QuasiMeasurableMap.uncurry_apply, QuasiMeasurableMap.curry_apply]
  right_inv g := by
    ext a b
    change g.uncurry.curry a b = g a b
    rw [QuasiMeasurableMap.curry_apply, QuasiMeasurableMap.uncurry_apply]

@[simp]
theorem QuasiMeasurableMap.curryEquiv_apply {Ω A B C : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (f : QuasiMeasurableMap mΩ (A × B) C) (a : A) (b : B) :
    QuasiMeasurableMap.curryEquiv mΩ f a b = f (a, b) := by
  rfl

@[simp]
theorem QuasiMeasurableMap.curryEquiv_symm_apply {Ω A B C : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (g : QuasiMeasurableMap mΩ A (QuasiMeasurableMap mΩ B C)) (p : A × B) :
    (QuasiMeasurableMap.curryEquiv mΩ).symm g p = g p.1 p.2 := by
  rfl

/-- Pre-composition by a quasi-measurable map `f : A → B` as a quasi-measurable map
`QuasiMeasurableMap mΩ B C → QuasiMeasurableMap mΩ A C`. -/
def QuasiMeasurableMap.precomp {Ω A B C : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (f : QuasiMeasurableMap mΩ A B) :
    QuasiMeasurableMap mΩ (QuasiMeasurableMap mΩ B C) (QuasiMeasurableMap mΩ A C) where
  toFun g := g.comp f
  isQuasiMeasurable' := fun _ hγ α φ hα hφ ↦
    isRandomVar_map_iff.mp hγ (f ∘ α) φ (f.isRandomVar_comp hα) hφ

@[simp]
theorem QuasiMeasurableMap.precomp_apply {Ω A B C : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B] [QuasiMeasurableSpace mΩ C]
    (f : QuasiMeasurableMap mΩ A B) (g : QuasiMeasurableMap mΩ B C) (a : A) :
    f.precomp g a = g (f a) := by
  rfl

/-- Post-composition by a quasi-measurable map `f : A → B` as a quasi-measurable map
`QuasiMeasurableMap mΩ C A → QuasiMeasurableMap mΩ C B`. -/
def QuasiMeasurableMap.postcomp {Ω C A B : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ C] [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    (f : QuasiMeasurableMap mΩ A B) :
    QuasiMeasurableMap mΩ (QuasiMeasurableMap mΩ C A) (QuasiMeasurableMap mΩ C B) where
  toFun h := f.comp h
  isQuasiMeasurable' := fun _ hγ α φ hα hφ ↦
    f.isRandomVar_comp (isRandomVar_map_iff.mp hγ α φ hα hφ)

@[simp]
theorem QuasiMeasurableMap.postcomp_apply {Ω C A B : Type*} {mΩ : MeasurableSpace Ω}
    [QuasiMeasurableSpace mΩ C] [QuasiMeasurableSpace mΩ A] [QuasiMeasurableSpace mΩ B]
    (f : QuasiMeasurableMap mΩ A B) (h : QuasiMeasurableMap mΩ C A) (c : C) :
    f.postcomp h c = f (h c) := by
  rfl

end Exponential

/-! ### Induced $\sigma$-algebra on standard Borel QUS and Forré's event-space isomorphism -/

section InducedAndEvents

theorem measurableSpace_le_inducedMeasurableSpace {Ω A : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] [mA : MeasurableSpace A] [IsBorelQMS mΩ A] :
    mA ≤ QuasiMeasurableSpace.inducedMeasurableSpace mΩ A :=
  fun _ hs _ hα ↦ hα.measurable hs

theorem universallyMeasurable_le_inducedMeasurableSpace {Ω A : Type*} [mΩ : MeasurableSpace Ω]
    [QuasiMeasurableSpace (universallyMeasurable Ω) A] [mA : MeasurableSpace A]
    [IsBorelQMS (universallyMeasurable Ω) A] :
    universallyMeasurable A ≤
      QuasiMeasurableSpace.inducedMeasurableSpace (universallyMeasurable Ω) A := by
  intro s hs α hα
  have hα' : @Measurable Ω A (universallyMeasurable Ω) (universallyMeasurable A) α :=
    measurable_universallyMeasurable_right hα.measurable
  exact hα' hs

/-- When $\Omega$ is an uncountable Polish Borel space equipped with its universal $\sigma$-algebra
`universallyMeasurable Ω`, the induced QUS $\sigma$-algebra on any standard Borel space `A` with
`IsBorelQMS` coincides with the universal $\sigma$-algebra `universallyMeasurable A`. -/
theorem inducedMeasurableSpace_eq_universallyMeasurable {Ω A : Type*}
    [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (hΩ : ¬ Countable Ω)
    [MeasurableSpace A] [StandardBorelSpace A]
    [QuasiMeasurableSpace (universallyMeasurable Ω) A]
    [IsBorelQMS (universallyMeasurable Ω) A] :
    QuasiMeasurableSpace.inducedMeasurableSpace (universallyMeasurable Ω) A =
      universallyMeasurable A := by
  refine le_antisymm ?_ universallyMeasurable_le_inducedMeasurableSpace
  intro s hs
  by_cases hA : Countable A
  · rw [universallyMeasurable_eq_top_of_discreteMeasurableSpace A]
    trivial
  · let e : A ≃ᵐ Ω := PolishSpace.measurableEquivOfNotCountable hA hΩ
    have hes_rv : IsRandomVar (universallyMeasurable Ω) (e.symm : Ω → A) :=
      isRandomVar_of_measurable (e.symm.measurable.mono (le_universallyMeasurable Ω) le_rfl)
    have hpre : MeasurableSet[universallyMeasurable Ω] ((e.symm : Ω → A) ⁻¹' s) :=
      measurableSet_inducedMeasurableSpace_iff.mp hs hes_rv
    have hpre_u : UniversallyMeasurableSet ((e.symm : Ω → A) ⁻¹' s) :=
      measurableSet_universallyMeasurable_iff.mp hpre
    have hs_eq : s = e ⁻¹' ((e.symm : Ω → A) ⁻¹' s) := by
      ext a
      simp
    rw [measurableSet_universallyMeasurable_iff, hs_eq]
    exact hpre_u.preimage e.measurable

/-- Space of measurable events in `QuasiMeasurableSpace.inducedMeasurableSpace mΩ A`, equipped
with Forré's QMS structure (Definition 2.47). -/
structure QuasiMeasurableSpace.InducedEvent {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*)
    [QuasiMeasurableSpace mΩ A] where
  /-- Underlying subset of `A`. -/
  carrier : Set A
  /-- Measurability in the induced QMS $\sigma$-algebra. -/
  measurableSet' : MeasurableSet[QuasiMeasurableSpace.inducedMeasurableSpace mΩ A] carrier

namespace QuasiMeasurableSpace.InducedEvent

instance {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*) [QuasiMeasurableSpace mΩ A] :
    SetLike (InducedEvent mΩ A) A where
  coe := carrier
  coe_injective s t h := by cases s; cases t; congr

@[ext]
theorem ext {Ω : Type*} {mΩ : MeasurableSpace Ω} {A : Type*} [QuasiMeasurableSpace mΩ A]
    {s t : InducedEvent mΩ A} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t :=
  SetLike.ext h

@[simp]
theorem mem_mk {Ω : Type*} {mΩ : MeasurableSpace Ω} {A : Type*} [QuasiMeasurableSpace mΩ A]
    {s : Set A} (hs) (a : A) :
    a ∈ (⟨s, hs⟩ : InducedEvent mΩ A) ↔ a ∈ s := by
  rfl

theorem measurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {A : Type*} [QuasiMeasurableSpace mΩ A]
    (s : InducedEvent mΩ A) :
    MeasurableSet[inducedMeasurableSpace mΩ A] (s : Set A) :=
  s.measurableSet'

instance instQuasiMeasurableSpace {Ω : Type*} (mΩ : MeasurableSpace Ω) (A : Type*)
    [QuasiMeasurableSpace mΩ A] :
    QuasiMeasurableSpace mΩ (InducedEvent mΩ A) where
  isRV := {β | ∀ (γ : Ω → Ω × A),
    @Measurable Ω Ω mΩ mΩ (Prod.fst ∘ γ) → IsRandomVar mΩ (Prod.snd ∘ γ) →
    MeasurableSet[mΩ] {ω | (γ ω).2 ∈ (β (γ ω).1 : Set A)}}
  const_mem s _ _ hγ₂ := measurableSet_inducedMeasurableSpace_iff.mp s.measurableSet hγ₂
  comp_measurable {β φ} hβ hφ γ hγ₁ hγ₂ := by
    simpa only [Function.comp_apply] using
      hβ (fun ω ↦ (φ (γ ω).1, (γ ω).2)) (hφ.comp hγ₁) hγ₂

theorem isRandomVar_iff {Ω A : Type*} {mΩ : MeasurableSpace Ω} [QuasiMeasurableSpace mΩ A]
    {β : Ω → InducedEvent mΩ A} :
    IsRandomVar mΩ β ↔
      ∀ (γ : Ω → Ω × A),
        @Measurable Ω Ω mΩ mΩ (Prod.fst ∘ γ) → IsRandomVar mΩ (Prod.snd ∘ γ) →
        MeasurableSet[mΩ] {ω | (γ ω).2 ∈ (β (γ ω).1 : Set A)} := by
  rfl

end QuasiMeasurableSpace.InducedEvent

private lemma measurable_bool_of_preimage_true {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Ω → Bool} (hf : MeasurableSet[mΩ] (f ⁻¹' {true})) :
    @Measurable Ω Bool mΩ inferInstance f := by
  let _ := mΩ
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf' : false ∈ s
  · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf']
    rw [hs, Set.preimage_univ]
    exact MeasurableSet.univ
  · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf']
    rw [hs]
    exact hf
  · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf']
    have hpre : f ⁻¹' {false} = (f ⁻¹' {true})ᶜ := by
      ext ω
      cases h : f ω <;> simp [h]
    rw [hs, hpre]
    exact hf.compl
  · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf']
    rw [hs, Set.preimage_empty]
    exact MeasurableSet.empty

/-- **Forré's Lemma 2.51**: canonical equivalence between `QuasiMeasurableMap mΩ A Bool` and
`QuasiMeasurableSpace.InducedEvent mΩ A`. -/
noncomputable def QuasiMeasurableSpace.boolMapEquivInducedEvent {Ω : Type*}
    (mΩ : MeasurableSpace Ω) (A : Type*) [QuasiMeasurableSpace mΩ A] :
    QuasiMeasurableMap mΩ A Bool ≃ QuasiMeasurableSpace.InducedEvent mΩ A where
  toFun f :=
    ⟨f ⁻¹' {true}, measurableSet_inducedMeasurableSpace_iff.mpr fun α hα ↦ by
      have hm := (f.isRandomVar_comp hα).measurable
      exact hm (measurableSet_singleton true)⟩
  invFun s :=
    { toFun := fun a ↦ by
        classical
        exact decide (a ∈ (s : Set A))
      isQuasiMeasurable' := fun α hα ↦ by
        classical
        refine isRandomVar_of_measurable (measurable_bool_of_preimage_true ?_)
        have hpre : ((fun a ↦ decide (a ∈ (s : Set A))) ∘ α) ⁻¹' {true} = α ⁻¹' (s : Set A) := by
          ext ω; simp
        rw [hpre]
        exact measurableSet_inducedMeasurableSpace_iff.mp s.measurableSet hα }
  left_inv f := by
    classical
    ext a
    change decide (a ∈ (f : A → Bool) ⁻¹' {true}) = f a
    simp
  right_inv s := by
    classical
    ext a
    change a ∈ (fun a ↦ decide (a ∈ (s : Set A))) ⁻¹' {true} ↔ a ∈ s
    simp

@[simp]
theorem QuasiMeasurableSpace.boolMapEquivInducedEvent_apply_mem {Ω A : Type*}
    (mΩ : MeasurableSpace Ω) [QuasiMeasurableSpace mΩ A]
    (f : QuasiMeasurableMap mΩ A Bool) (a : A) :
    a ∈ QuasiMeasurableSpace.boolMapEquivInducedEvent mΩ A f ↔ f a = true := by
  rfl

@[simp]
theorem QuasiMeasurableSpace.boolMapEquivInducedEvent_symm_apply {Ω A : Type*}
    (mΩ : MeasurableSpace Ω) [QuasiMeasurableSpace mΩ A]
    (s : QuasiMeasurableSpace.InducedEvent mΩ A) (a : A) :
    ((QuasiMeasurableSpace.boolMapEquivInducedEvent mΩ A).symm s a = true) ↔ a ∈ s := by
  classical
  change (decide (a ∈ (s : Set A)) = true) ↔ a ∈ s
  simp

theorem isQuasiMeasurable_boolMapEquivInducedEvent {Ω A : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] :
    IsQuasiMeasurable mΩ (QuasiMeasurableSpace.boolMapEquivInducedEvent mΩ A) := by
  intro β hβ
  refine QuasiMeasurableSpace.InducedEvent.isRandomVar_iff.mpr fun γ hγ₁ hγ₂ ↦ ?_
  have hb := (isRandomVar_map_iff.mp hβ (Prod.snd ∘ γ) (Prod.fst ∘ γ) hγ₂ hγ₁).measurable
  exact hb (measurableSet_singleton true)

theorem isQuasiMeasurable_boolMapEquivInducedEvent_symm {Ω A : Type*} (mΩ : MeasurableSpace Ω)
    [QuasiMeasurableSpace mΩ A] :
    IsQuasiMeasurable mΩ (QuasiMeasurableSpace.boolMapEquivInducedEvent mΩ A).symm := by
  intro δ hδ α φ hα hφ
  refine isRandomVar_of_measurable (measurable_bool_of_preimage_true ?_)
  have hpre :
      (fun ω ↦
        (((QuasiMeasurableSpace.boolMapEquivInducedEvent mΩ A).symm ∘ δ) (φ ω)) (α ω)) ⁻¹'
        {true} =
      {ω | (φ ω, α ω).2 ∈ (δ (φ ω, α ω).1 : Set A)} := by
    ext ω
    simp [QuasiMeasurableSpace.boolMapEquivInducedEvent_symm_apply]
  rw [hpre]
  exact (QuasiMeasurableSpace.InducedEvent.isRandomVar_iff.mp hδ) (fun ω ↦ (φ ω, α ω)) hφ hα

end InducedAndEvents

/-! ### Extended reals as a Suslin space and analytic-graph `sInf` measurability -/

section AnalyticInfimum

/-- `EReal` is a Suslin space (continuous image of `{⊥} ∪ {⊤} ∪ Set.range Real.toEReal`). -/
theorem isSuslinSpace_ereal : IsSuslinSpace EReal := by
  refine ⟨?_⟩
  have hbot_range : AnalyticSet (Set.range fun _ : ℝ ↦ (⊥ : EReal)) :=
    analyticSet_range_of_polishSpace (continuous_const : Continuous fun _ : ℝ ↦ (⊥ : EReal))
  have hbot : AnalyticSet ({⊥} : Set EReal) := by
    convert hbot_range using 1
    ext x
    simp
  have htop_range : AnalyticSet (Set.range fun _ : ℝ ↦ (⊤ : EReal)) :=
    analyticSet_range_of_polishSpace (continuous_const : Continuous fun _ : ℝ ↦ (⊤ : EReal))
  have htop : AnalyticSet ({⊤} : Set EReal) := by
    convert htop_range using 1
    ext x
    simp
  have hreal : AnalyticSet (Set.range (Real.toEReal : ℝ → EReal)) :=
    analyticSet_range_of_polishSpace continuous_coe_real_ereal
  have huniv : (Set.univ : Set EReal) = {⊥} ∪ {⊤} ∪ Set.range Real.toEReal := by
    ext x
    simp only [mem_univ, mem_union, mem_singleton_iff, mem_range, true_iff]
    exact EReal.rec (Or.inl (Or.inl rfl)) (fun r ↦ Or.inr ⟨r, rfl⟩) (Or.inl (Or.inr rfl)) x
  rw [huniv]
  exact (hbot.union htop).union hreal

/-- Scoped `IsSuslinSpace EReal` instance for QUS order completions. -/
scoped instance instIsSuslinSpaceEReal : IsSuslinSpace EReal :=
  isSuslinSpace_ereal

/-- **Repaired analytic-graph infimum measurability**: if `D ⊆ Z × P` is an analytic relation
between a topological space `Z` and a Suslin complete linear order `P` carrying its order
topology, then `z ↦ sInf {p | (z, p) ∈ D}` has analytic strict sublevel sets. -/
theorem AnalyticSet.analyticSet_sInf_lt {Z P : Type*}
    [TopologicalSpace Z] [TopologicalSpace P] [IsSuslinSpace P]
    [CompleteLinearOrder P] [OrderTopology P]
    {D : Set (Z × P)} (hD : AnalyticSet D) (b : P) :
    AnalyticSet {z : Z | sInf {p : P | (z, p) ∈ D} < b} := by
  have heq : {z : Z | sInf {p : P | (z, p) ∈ D} < b} =
      Prod.fst '' (D ∩ Prod.snd ⁻¹' Set.Iio b) := by
    ext z
    simp only [mem_ofPred_eq, sInf_lt_iff, mem_image, mem_inter_iff, mem_preimage, mem_Iio,
      Prod.exists, exists_and_right, exists_eq_right]
  rw [heq]
  have hIio : AnalyticSet (Set.Iio b) :=
    analyticSet_iff_isSuslinSpace.mpr isOpen_Iio.isSuslinSpace
  exact (hD.inter_preimage continuous_snd hIio).image_fst

/-- If `D ⊆ Z × P` is an analytic relation from a Hausdorff topological measurable space `Z`
with `[OpensMeasurableSpace Z]` to a second-countable Suslin complete linear order `P` carrying
its order topology and Borel $\sigma$-algebra, then `z ↦ sInf {p | (z, p) ∈ D}` is measurable
from `universallyMeasurable Z` to `P`. -/
theorem AnalyticSet.measurable_sInf_of_isSuslinSpace {Z P : Type*}
    [TopologicalSpace Z] [T2Space Z] [mZ : MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace P] [SecondCountableTopology P] [IsSuslinSpace P]
    [CompleteLinearOrder P] [OrderTopology P] [MeasurableSpace P] [BorelSpace P]
    {D : Set (Z × P)} (hD : AnalyticSet D) :
    @Measurable Z P (universallyMeasurable Z) inferInstance
      (fun z ↦ sInf {p : P | (z, p) ∈ D}) := by
  rw [BorelSpace.measurable_eq (α := P), borel_eq_generateFrom_Iio P]
  refine @measurable_generateFrom Z P (universallyMeasurable Z) _ _ ?_
  rintro _ ⟨b, rfl⟩
  rw [MeasurableSpace.measurableSet_universallyMeasurable_iff]
  exact (AnalyticSet.analyticSet_sInf_lt hD b).universallyMeasurableSet

/-- If `g : Ω → Z` is measurable from `universallyMeasurable Ω` into a Hausdorff space `Z` with
`[OpensMeasurableSpace Z]` and `E ⊆ Z × P` is analytic, then `ω ↦ sInf {p | (g ω, p) ∈ E}` is
a random variable in any Borel-compatible QUS `P`. -/
theorem isRandomVar_sInf_of_analytic_pullback {Ω Z P : Type*}
    [mΩ : MeasurableSpace Ω]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace P] [SecondCountableTopology P] [IsSuslinSpace P]
    [CompleteLinearOrder P] [OrderTopology P] [MeasurableSpace P] [BorelSpace P]
    [QuasiMeasurableSpace (universallyMeasurable Ω) P]
    [IsBorelQMS (universallyMeasurable Ω) P]
    {g : Ω → Z} (hg : @Measurable Ω Z (universallyMeasurable Ω) inferInstance g)
    {E : Set (Z × P)} (hE : AnalyticSet E) :
    IsRandomVar (universallyMeasurable Ω) (fun ω ↦ sInf {p : P | (g ω, p) ∈ E}) := by
  refine isRandomVar_of_measurable ?_
  have hg' : @Measurable Ω Z (universallyMeasurable Ω) (universallyMeasurable Z) g :=
    measurable_universallyMeasurable_right hg
  exact (AnalyticSet.measurable_sInf_of_isSuslinSpace hE).comp hg'

/-- If `D ⊆ Ω × P` is analytic, then `ω ↦ sInf {p | (ω, p) ∈ D}` is a random variable in any
Borel-compatible QUS `P`. -/
theorem isRandomVar_sInf_of_analytic {Ω P : Type*}
    [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace P] [SecondCountableTopology P] [IsSuslinSpace P]
    [CompleteLinearOrder P] [OrderTopology P] [MeasurableSpace P] [BorelSpace P]
    [QuasiMeasurableSpace (universallyMeasurable Ω) P]
    [IsBorelQMS (universallyMeasurable Ω) P]
    {D : Set (Ω × P)} (hD : AnalyticSet D) :
    IsRandomVar (universallyMeasurable Ω) (fun ω ↦ sInf {p : P | (ω, p) ∈ D}) :=
  isRandomVar_sInf_of_analytic_pullback
    ((@measurable_id Ω _).mono (le_universallyMeasurable Ω) le_rfl) hD

end AnalyticInfimum

/-! ### `[Nontrivial]` positive and negative QUS witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Positive `[Nontrivial]` QUS witness: on `(ℝ, universallyMeasurable ℝ)`, the indicator of a
non-Borel analytic subset of `ℝ` is quasi-measurable into `Bool`. -/
theorem isQuasiMeasurable_indicator_analytic_real_bool :
    Nontrivial ℝ ∧
      ∃ (s : Set ℝ) (f : ℝ → Bool),
        (∀ x, f x = true ↔ x ∈ s) ∧ AnalyticSet s ∧ ¬ MeasurableSet s ∧
          IsQuasiMeasurable (universallyMeasurable ℝ) f := by
  refine ⟨inferInstance, ?_⟩
  classical
  obtain ⟨s, hs_an, hs_nb⟩ := exists_analyticSet_not_measurableSet_real
  refine ⟨s, fun x ↦ decide (x ∈ s), by simp, hs_an, hs_nb, ?_⟩
  refine isQuasiMeasurable_of_universallyMeasurable (measurable_bool_of_preimage_true ?_)
  have hpre : (fun x : ℝ ↦ decide (x ∈ s)) ⁻¹' {true} = s := by
    ext x
    simp
  rw [hpre, MeasurableSpace.measurableSet_universallyMeasurable_iff]
  exact hs_an.universallyMeasurableSet

/-- Negative `[Nontrivial]` QUS witness: on `(ℝ, universallyMeasurable ℝ)`, the indicator of a
non-universally-measurable subset of `ℝ` fails to be quasi-measurable into `Bool`. -/
theorem not_isQuasiMeasurable_vitali_real_bool :
    Nontrivial ℝ ∧
      ∃ (s : Set ℝ) (f : ℝ → Bool),
        (∀ x, f x = true ↔ x ∈ s) ∧ ¬ UniversallyMeasurableSet s ∧
          ¬ IsQuasiMeasurable (universallyMeasurable ℝ) f := by
  refine ⟨inferInstance, ?_⟩
  classical
  obtain ⟨s, hs⟩ := exists_not_universallyMeasurableSet_real
  refine ⟨s, fun x ↦ decide (x ∈ s), by simp, hs, fun hqm ↦ hs ?_⟩
  have hid : IsRandomVar (universallyMeasurable ℝ) (id : ℝ → ℝ) :=
    isRandomVar_of_measurable ((@measurable_id ℝ _).mono (le_universallyMeasurable ℝ) le_rfl)
  have hf_rv : IsRandomVar (universallyMeasurable ℝ) (fun x : ℝ ↦ decide (x ∈ s)) :=
    hqm hid
  have hpre : (fun x : ℝ ↦ decide (x ∈ s)) ⁻¹' {true} = s := by
    ext x
    simp
  have hm : MeasurableSet[universallyMeasurable ℝ] s := by
    rw [← hpre]
    exact hf_rv.measurable (measurableSet_singleton true)
  exact MeasurableSpace.measurableSet_universallyMeasurable_iff.mp hm

end Witnesses

end PaperLib.MeasureTheory
