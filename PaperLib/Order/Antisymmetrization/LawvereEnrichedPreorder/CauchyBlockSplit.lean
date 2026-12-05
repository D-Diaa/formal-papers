module

public import PaperLib.Order.PartialOrder.SeriesParallel.Decomposition
public import PaperLib.Topology.LawvereMetric.Defs
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Heyting.Hom

import PaperLib.Order.Hom.SigmaLex
import PaperLib.Order.PartialOrder.SeriesParallel.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Category.Preord
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Sigma
import Mathlib.Tactic.FinCases

/-!
# Preorder Antisymmetrization, Lawvere `{0, ∞}`-Metric Core, and Gallai Modular Decomposition

Structural theory of preorder antisymmetrization, `{0, ∞}`-enriched Lawvere metric cores,
preservation of arbitrary joins, meets, Galois connections, bi-Heyting lower-set frames, and
interval convexity, together with autonomous block quotients, lexicographic wreath inflation,
and Gallai's modular decomposition theorem for finite posets, proved under standard Lean axioms.

## Main results

1. **Antisymmetrization reflector and Lawvere `{0, ∞}`-metric core**:
   `preorderCondensation_universalPosetAdj`, `preordToCatAntisymmetrizationEquiv`,
   `preorderLawvereDist`, `lawverePreorder_isLawvereMetric`, `lawverePreorder_isSeparated_iff`,
   `lawverePreorder_antisymmetrization_isometry`, `IsCauchyCoreRetraction`, and
   `cauchyCoreOrderIsoAntisymmetrization`.
2. **Joins, meets, Galois connections, Heyting implications, and interval convexity**:
   `antisymmetrization_preservesAllSupsInfs`, `completeLatticeAntisymmetrizationOfExistsIsLUB`,
   `galoisConnection_antisymmetrization_iff`, `lowerSetAntisymmetrizationOrderIso`,
   `lowerSetAntisymmetrizationHeytingHom`, `lowerSetAntisymmetrizationBiheytingHom`,
   `IsPreorderHImp`, `image_toAntisymmetrization_Icc`, and `ordConnected_iff_image_and_saturated`.
3. **Wreath inflation, autonomous block quotients, and Gallai modular decomposition**:
   `IsAutonomousModule`, `isAutonomousModule_union_inter_sdiff_of_overlap`,
   `AutonomousBlockPartition`, `BlockQuotient`, `WreathPreorder`,
   `blockPreorderWreathInflationOrderIso`,
   `overlap_maximal_proper_modules_implies_sum_or_ordinalSum`, `IsModularPrime`,
   `primeWreathDecomp_unique`, `blockPreorder_gallaiModular_quotient`,
   `isModularPrime_not_isNFree`, `isNFree_iff_no_prime_gallai_factor`, and concrete witnesses.
-/

public section

namespace Order.KatonaLawvereGreene

open CategoryTheory Order PaperLib.Order LawvereMetric
open scoped ENNReal

universe u v w

/-! ### 1. Antisymmetrization Reflector, Categorical Equivalence, and Lawvere Metric Core -/

section AntisymmetrizationReflector

/-- Canonical monotone quotient map from a preorder to its antisymmetrization. -/
def toAntisymmetrizationOrderHom (α : Type*) [Preorder α] :
    α →o Antisymmetrization α (· ≤ ·) := ⟨toAntisymmetrization (· ≤ ·), toAntisymmetrization_mono⟩

theorem toAntisymmetrizationOrderHom_def (α : Type*) [Preorder α] :
    toAntisymmetrizationOrderHom α =
      ⟨toAntisymmetrization (· ≤ ·), toAntisymmetrization_mono⟩ := by rfl

@[simp, grind =] theorem toAntisymmetrizationOrderHom_apply {α : Type*} [Preorder α] (a : α) :
    toAntisymmetrizationOrderHom α a = toAntisymmetrization (· ≤ ·) a := by rfl

private theorem toAntisymmetrization_surjective (α : Type*) [Preorder α] :
    Function.Surjective (toAntisymmetrization (α := α) (· ≤ ·)) := Quotient.exists_rep

theorem antisymmRel_ofAntisymmetrization_toAntisymmetrization {α : Type*} [Preorder α] (a : α) :
    AntisymmRel (· ≤ ·) (ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) a)) a :=
  (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mp (toAntisymmetrization_ofAntisymmetrization _ _)

/-- On a partial order, `toAntisymmetrization` is an order isomorphism. -/
def antisymmetrizationOrderIsoOfPartialOrder (α : Type*) [PartialOrder α] :
    α ≃o Antisymmetrization α (· ≤ ·) where
  toFun := toAntisymmetrization (· ≤ ·); invFun q := Quotient.liftOn' q id fun _ _ h ↦ h.eq
  left_inv _ := rfl; right_inv q := Antisymmetrization.induction_on (· ≤ ·) q fun _ ↦ rfl
  map_rel_iff' := toAntisymmetrization_le_toAntisymmetrization_iff

@[simp, grind =] theorem antisymmetrizationOrderIsoOfPartialOrder_apply {α : Type*}
    [PartialOrder α] (a : α) :
    antisymmetrizationOrderIsoOfPartialOrder α a = toAntisymmetrization (· ≤ ·) a := by rfl

@[simp, grind =] theorem antisymmetrizationOrderIsoOfPartialOrder_symm_apply {α : Type*}
    [PartialOrder α] (a : α) :
    (antisymmetrizationOrderIsoOfPartialOrder α).symm (toAntisymmetrization (· ≤ ·) a) = a := by
  rfl

/-- Universal factorization of a monotone map into a partial order through antisymmetrization. -/
def antisymmetrizationLift {α β : Type*} [Preorder α] [PartialOrder β] (f : α →o β) :
    Antisymmetrization α (· ≤ ·) →o β where
  toFun q := Quotient.liftOn' q f fun _ _ h ↦ (AntisymmRel.image h f.monotone).eq
  monotone' a b := Quotient.inductionOn₂' a b fun _ _ h ↦ f.monotone h

theorem antisymmetrizationLift_def {α β : Type*} [Preorder α] [PartialOrder β] (f : α →o β) :
    ⇑(antisymmetrizationLift f) =
      fun q ↦ Quotient.liftOn' q f fun _ _ h ↦ (AntisymmRel.image h f.monotone).eq := by rfl

@[simp, grind =] theorem antisymmetrizationLift_apply_mk {α β : Type*} [Preorder α]
    [PartialOrder β] (f : α →o β) (a : α) :
    antisymmetrizationLift f (toAntisymmetrization (· ≤ ·) a) = f a := by rfl

@[simp, grind =] theorem antisymmetrizationLift_comp {α β : Type*} [Preorder α] [PartialOrder β]
    (f : α →o β) : (antisymmetrizationLift f).comp (toAntisymmetrizationOrderHom α) = f :=
  OrderHom.ext _ _ rfl

theorem existsUnique_antisymmetrization_factor {α β : Type*} [Preorder α] [PartialOrder β]
    (f : α →o β) :
    ∃! g : Antisymmetrization α (· ≤ ·) →o β, g.comp (toAntisymmetrizationOrderHom α) = f :=
  ⟨antisymmetrizationLift f, antisymmetrizationLift_comp f, fun _ hg ↦ OrderHom.ext _ _
    (funext fun q ↦ Antisymmetrization.induction_on (· ≤ ·) q (DFunLike.congr_fun hg))⟩

theorem preordToPartOrd_essSurj : Functor.EssSurj preordToPartOrd.{u} :=
  ⟨fun Y ↦ ⟨(forget₂ PartOrd Preord).obj Y,
    ⟨(PartOrd.Iso.mk (antisymmetrizationOrderIsoOfPartialOrder Y)).symm⟩⟩⟩

/-- The forgetful functor `forget₂ PartOrd Preord` is fully faithful. -/
def forget₂PartOrdPreordFullyFaithful : (forget₂ PartOrd.{u} Preord.{u}).FullyFaithful where
  preimage f := PartOrd.ofHom f.hom; map_preimage _ := rfl; preimage_map _ := rfl

theorem forget₂_partOrd_preord_full : (forget₂ PartOrd.{u} Preord.{u}).Full :=
  forget₂PartOrdPreordFullyFaithful.full

theorem forget₂_partOrd_preord_faithful : (forget₂ PartOrd.{u} Preord.{u}).Faithful :=
  forget₂PartOrdPreordFullyFaithful.faithful

/-- Every preorder `X` is categorically equivalent in `Cat` to its antisymmetrization. -/
noncomputable def preordToCatAntisymmetrizationEquiv (X : Preord.{u}) :
    preordToCat.obj X ≌
      preordToCat.obj ((forget₂ PartOrd Preord).obj (preordToPartOrd.obj X)) :=
  CategoryTheory.Equivalence.mk
    (preordToCat.map (Preord.ofHom (toAntisymmetrizationOrderHom X))).toFunctor
    (preordToCat.map
      (Preord.ofHom (OrderEmbedding.ofAntisymmetrization (α := X)).toOrderHom)).toFunctor
    (NatIso.ofComponents (fun x ↦
      let hrel := antisymmRel_ofAntisymmetrization_toAntisymmetrization (α := X) x
      ⟨homOfLE (X := X) hrel.ge, homOfLE (X := X) hrel.le, rfl, rfl⟩) fun _ ↦ rfl)
    (NatIso.ofComponents (fun q ↦
      let heq := toAntisymmetrization_ofAntisymmetrization (α := X) (· ≤ ·) q
      ⟨homOfLE (X := Antisymmetrization X (· ≤ ·)) (le_of_eq heq),
        homOfLE (X := Antisymmetrization X (· ≤ ·)) (le_of_eq heq.symm), rfl, rfl⟩) fun _ ↦ rfl)

/-- Reflective-adjunction and categorical-equivalence characterization of antisymmetrization. -/
theorem preorderCondensation_universalPosetAdj :
    preordToPartOrd.{u}.IsLeftAdjoint ∧ Functor.EssSurj preordToPartOrd.{u} ∧
      ((forget₂ PartOrd.{u} Preord.{u}).Full ∧ (forget₂ PartOrd.{u} Preord.{u}).Faithful) ∧
      (∀ (X : Preord.{u}) (Y : PartOrd.{u}) (f : X →o Y),
        ∃! g : Antisymmetrization X (· ≤ ·) →o Y, g.comp (toAntisymmetrizationOrderHom X) = f) ∧
      (∀ X : Preord.{u}, Nonempty (preordToCat.obj X ≌
        preordToCat.obj ((forget₂ PartOrd Preord).obj (preordToPartOrd.obj X)))) :=
  ⟨preordToPartOrdForgetAdjunction.{u}.isLeftAdjoint, preordToPartOrd_essSurj.{u},
   ⟨forget₂_partOrd_preord_full.{u}, forget₂_partOrd_preord_faithful.{u}⟩,
   fun _ _ f ↦ existsUnique_antisymmetrization_factor f,
   fun X ↦ ⟨preordToCatAntisymmetrizationEquiv X⟩⟩

end AntisymmetrizationReflector

section LawvereEnrichedCore

/-- The `{0, ∞}`-valued Lawvere metric attached to a binary relation `≤`. -/
noncomputable def preorderLawvereDist {α : Type*} [LE α] (x y : α) : ℝ≥0∞ := by
  classical exact if x ≤ y then 0 else ⊤

theorem preorderLawvereDist_def {α : Type*} [LE α] (x y : α) :
    preorderLawvereDist x y = by classical exact if x ≤ y then 0 else ⊤ := by rfl

theorem preorderLawvereDist_eq_ite {α : Type*} [LE α] [DecidableRel (· ≤ · : α → α → Prop)]
    (x y : α) : preorderLawvereDist x y = if x ≤ y then 0 else ⊤ := by
  classical simp only [preorderLawvereDist]; split_ifs <;> rfl

@[simp, grind =] theorem preorderLawvereDist_of_le {α : Type*} [LE α] {x y : α} (h : x ≤ y) :
    preorderLawvereDist x y = 0 := by classical simp [preorderLawvereDist, h]

@[simp, grind =] theorem preorderLawvereDist_of_not_le {α : Type*} [LE α] {x y : α}
    (h : ¬ x ≤ y) : preorderLawvereDist x y = ⊤ := by classical simp [preorderLawvereDist, h]

@[simp, grind =] theorem preorderLawvereDist_eq_zero_iff {α : Type*} [LE α] {x y : α} :
    preorderLawvereDist x y = 0 ↔ x ≤ y := by by_cases h : x ≤ y <;> simp [h]

@[simp, grind =] theorem preorderLawvereDist_eq_top_iff {α : Type*} [LE α] {x y : α} :
    preorderLawvereDist x y = ⊤ ↔ ¬ x ≤ y := by by_cases h : x ≤ y <;> simp [h]

theorem lawverePreorder_isLawvereMetric {α : Type*} [Preorder α] :
    IsLawvereMetric (preorderLawvereDist (α := α)) where
  self _ := preorderLawvereDist_of_le le_rfl; triangle x y z := by
    by_cases hxy : x ≤ y
    · by_cases hyz : y ≤ z <;> simp [hxy, hyz, fun h ↦ hxy.trans h]
    · simp [hxy]

theorem lawverePreorder_specializationPreorder_eq {α : Type*} [p : Preorder α] :
    specializationPreorder (preorderLawvereDist (α := α)) lawverePreorder_isLawvereMetric = p :=
  Preorder.ext fun x y ↦ (specializationPreorder_le _ _ x y).trans preorderLawvereDist_eq_zero_iff

theorem lawverePreorder_isNonExpansive_iff_monotone {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} :
    IsNonExpansive (preorderLawvereDist (α := α)) (preorderLawvereDist (α := β)) f ↔
      Monotone f := by
  rw [isNonExpansive_iff]; refine ⟨fun hf x y hxy ↦ ?_, fun hf x y ↦ ?_⟩
  · simpa [preorderLawvereDist_of_le hxy] using hf x y
  · by_cases hxy : x ≤ y <;> simp [hxy, fun h ↦ hf h]

theorem lawverePreorder_isSeparated_iff {α : Type*} [Preorder α] :
    IsSeparated (preorderLawvereDist (α := α)) ↔ Std.Antisymm (· ≤ · : α → α → Prop) :=
  isSeparated_iff.trans ⟨fun h ↦ ⟨fun _ _ hxy hyx ↦ h (preorderLawvereDist_of_le hxy)
      (preorderLawvereDist_of_le hyx)⟩, fun h _ _ hxy hyx ↦ h.antisymm _ _
      (preorderLawvereDist_eq_zero_iff.mp hxy) (preorderLawvereDist_eq_zero_iff.mp hyx)⟩

theorem lawverePreorder_isSeparated_of_partialOrder {α : Type*} [PartialOrder α] :
    IsSeparated (preorderLawvereDist (α := α)) :=
  lawverePreorder_isSeparated_iff.mpr ⟨fun _ _ ↦ le_antisymm⟩

/-- `toAntisymmetrization` is a surjective isometry onto a separated Lawvere metric space. -/
theorem lawverePreorder_antisymmetrization_isometry {α : Type*} [Preorder α] :
    Function.Surjective (toAntisymmetrization (α := α) (· ≤ ·)) ∧
      IsIsometry (preorderLawvereDist (α := α))
        (preorderLawvereDist (α := Antisymmetrization α (· ≤ ·))) (toAntisymmetrization (· ≤ ·)) ∧
      IsSeparated (preorderLawvereDist (α := Antisymmetrization α (· ≤ ·))) := by
  refine ⟨toAntisymmetrization_surjective α, isIsometry_iff.mpr fun x y ↦ ?_,
    lawverePreorder_isSeparated_of_partialOrder⟩
  by_cases h : x ≤ y <;> simp [h, toAntisymmetrization_le_toAntisymmetrization_iff]

/-- Canonical split-idempotent endomorphism `ofAntisymmetrization ∘ toAntisymmetrization`. -/
noncomputable def antisymmetrizationIdempotent (α : Type*) [Preorder α] : α →o α :=
  (OrderEmbedding.ofAntisymmetrization (α := α)).toOrderHom.comp (toAntisymmetrizationOrderHom α)

theorem antisymmetrizationIdempotent_def (α : Type*) [Preorder α] :
    antisymmetrizationIdempotent α = (OrderEmbedding.ofAntisymmetrization (α := α)).toOrderHom.comp
      (toAntisymmetrizationOrderHom α) := by rfl

@[simp, grind =] theorem antisymmetrizationIdempotent_apply {α : Type*} [Preorder α] (a : α) :
    antisymmetrizationIdempotent α a =
      ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) a) := by rfl

theorem antisymmetrizationIdempotent_idem {α : Type*} [Preorder α] (a : α) :
    antisymmetrizationIdempotent α (antisymmetrizationIdempotent α a) =
      antisymmetrizationIdempotent α a := by
  simp only [antisymmetrizationIdempotent_apply, toAntisymmetrization_ofAntisymmetrization]

/-- A monotone idempotent whose image is a separated Lawvere-distance-0 core of `α`. -/
def IsCauchyCoreRetraction {α : Type*} [Preorder α] (r : α →o α) : Prop :=
  (∀ a : α, r (r a) = r a) ∧ (∀ a : α, AntisymmRel (· ≤ ·) (r a) a) ∧
    (∀ x y : α, r x = x → r y = y → x ≤ y → y ≤ x → x = y)

theorem isCauchyCoreRetraction_def {α : Type*} [Preorder α] (r : α →o α) :
    IsCauchyCoreRetraction r = ((∀ a : α, r (r a) = r a) ∧
      (∀ a : α, AntisymmRel (· ≤ ·) (r a) a) ∧
      (∀ x y : α, r x = x → r y = y → x ≤ y → y ≤ x → x = y)) := by rfl

@[simp, grind =] theorem isCauchyCoreRetraction_iff {α : Type*} [Preorder α] {r : α →o α} :
    IsCauchyCoreRetraction r ↔ (∀ a : α, r (r a) = r a) ∧ (∀ a : α, AntisymmRel (· ≤ ·) (r a) a) ∧
      (∀ x y : α, r x = x → r y = y → x ≤ y → y ≤ x → x = y) := by rfl

theorem antisymmetrizationIdempotent_isCauchyCoreRetraction (α : Type*) [Preorder α] :
    IsCauchyCoreRetraction (antisymmetrizationIdempotent α) :=
  ⟨antisymmetrizationIdempotent_idem, antisymmRel_ofAntisymmetrization_toAntisymmetrization,
    fun x y hx hy hxy hyx ↦ by
      rw [← hx, ← hy, antisymmetrizationIdempotent_apply, antisymmetrizationIdempotent_apply,
        (toAntisymmetrization_eq (r := (· ≤ ·)) x y).mpr ⟨hxy, hyx⟩]⟩

/-- The fixed-point core of any Cauchy-core retraction is order-isomorphic to
`Antisymmetrization α (· ≤ ·)`. -/
def cauchyCoreOrderIsoAntisymmetrization {α : Type*} [Preorder α] {r : α →o α}
    (hr : IsCauchyCoreRetraction r) : {x : α // r x = x} ≃o Antisymmetrization α (· ≤ ·) where
  toFun x := toAntisymmetrization (· ≤ ·) x.1
  invFun q := ⟨Quotient.liftOn' q r fun a b hab ↦
    hr.2.2 (r a) (r b) (hr.1 a) (hr.1 b) (r.monotone hab.le) (r.monotone hab.ge),
    Antisymmetrization.induction_on (· ≤ ·) q fun a ↦ hr.1 a⟩
  left_inv x := Subtype.ext x.2
  right_inv q := Antisymmetrization.induction_on (· ≤ ·) q fun a ↦
    (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr (hr.2.1 a)
  map_rel_iff' := toAntisymmetrization_le_toAntisymmetrization_iff

theorem cauchyCore_isIsometry_and_separated {α : Type*} [Preorder α] {r : α →o α}
    (hr : IsCauchyCoreRetraction r) :
    IsIsometry (preorderLawvereDist (α := α)) (preorderLawvereDist (α := α)) r ∧
      IsSeparated (preorderLawvereDist (α := {x : α // r x = x})) := by
  refine ⟨isIsometry_iff.mpr fun x y ↦ ?_, isSeparated_iff.mpr fun x y hxy hyx ↦ Subtype.ext
    (hr.2.2 x.1 y.1 x.2 y.2 (preorderLawvereDist_eq_zero_iff.mp hxy)
      (preorderLawvereDist_eq_zero_iff.mp hyx))⟩
  have hiff : r x ≤ r y ↔ x ≤ y :=
    ⟨fun h ↦ ((hr.2.1 x).ge.trans h).trans (hr.2.1 y).le, fun h ↦ r.monotone h⟩
  by_cases h : x ≤ y <;> simp [h, hiff]

end LawvereEnrichedCore

/-! ### 2. Joins, Meets, Galois Connections, Heyting Implications, and Interval Convexity -/

section SupsInfsGaloisHeytingConvexity

theorem isLUB_image_toAntisymmetrization_iff {α : Type*} [Preorder α] {s : Set α} {a : α} :
    IsLUB (toAntisymmetrization (· ≤ ·) '' s) (toAntisymmetrization (· ≤ ·) a) ↔ IsLUB s a :=
  ⟨fun ⟨hub, hlub⟩ ↦ ⟨fun x hx ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp
    (hub ⟨x, hx, rfl⟩), fun _ hb ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp
    (hlub (by rintro _ ⟨x, hx, rfl⟩; exact toAntisymmetrization_mono (hb hx)))⟩,
   fun ⟨hub, hlub⟩ ↦ ⟨by rintro _ ⟨x, hx, rfl⟩; exact toAntisymmetrization_mono (hub hx),
    fun q hq ↦ Antisymmetrization.induction_on (· ≤ ·) q (fun _ hb ↦ toAntisymmetrization_mono
      (hlub fun x hx ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp (hb ⟨x, hx, rfl⟩))) hq⟩⟩

theorem isGLB_image_toAntisymmetrization_iff {α : Type*} [Preorder α] {s : Set α} {a : α} :
    IsGLB (toAntisymmetrization (· ≤ ·) '' s) (toAntisymmetrization (· ≤ ·) a) ↔ IsGLB s a :=
  ⟨fun ⟨hlb, hglb⟩ ↦ ⟨fun x hx ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp
    (hlb ⟨x, hx, rfl⟩), fun _ hb ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp
    (hglb (by rintro _ ⟨x, hx, rfl⟩; exact toAntisymmetrization_mono (hb hx)))⟩,
   fun ⟨hlb, hglb⟩ ↦ ⟨by rintro _ ⟨x, hx, rfl⟩; exact toAntisymmetrization_mono (hlb hx),
    fun q hq ↦ Antisymmetrization.induction_on (· ≤ ·) q (fun _ hb ↦ toAntisymmetrization_mono
      (hglb fun x hx ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp (hb ⟨x, hx, rfl⟩))) hq⟩⟩

theorem isLUB_preimage_toAntisymmetrization_iff {α : Type*} [Preorder α]
    {S : Set (Antisymmetrization α (· ≤ ·))} {a : α} :
    IsLUB (toAntisymmetrization (· ≤ ·) ⁻¹' S) a ↔ IsLUB S (toAntisymmetrization (· ≤ ·) a) := by
  rw [← isLUB_image_toAntisymmetrization_iff,
    Set.image_preimage_eq S (toAntisymmetrization_surjective α)]

theorem isGLB_preimage_toAntisymmetrization_iff {α : Type*} [Preorder α]
    {S : Set (Antisymmetrization α (· ≤ ·))} {a : α} :
    IsGLB (toAntisymmetrization (· ≤ ·) ⁻¹' S) a ↔ IsGLB S (toAntisymmetrization (· ≤ ·) a) := by
  rw [← isGLB_image_toAntisymmetrization_iff,
    Set.image_preimage_eq S (toAntisymmetrization_surjective α)]

private theorem image_to_of_antisymmetrization {α : Type*} [Preorder α]
    (S : Set (Antisymmetrization α (· ≤ ·))) :
    toAntisymmetrization (· ≤ ·) '' (ofAntisymmetrization (· ≤ ·) '' S) = S := by
  ext r; simp [toAntisymmetrization_ofAntisymmetrization]

theorem isLUB_image_ofAntisymmetrization_iff {α : Type*} [Preorder α]
    {S : Set (Antisymmetrization α (· ≤ ·))} {q : Antisymmetrization α (· ≤ ·)} :
    IsLUB (ofAntisymmetrization (· ≤ ·) '' S) (ofAntisymmetrization (· ≤ ·) q) ↔ IsLUB S q := by
  rw [← isLUB_image_toAntisymmetrization_iff, image_to_of_antisymmetrization,
    toAntisymmetrization_ofAntisymmetrization]

theorem isGLB_image_ofAntisymmetrization_iff {α : Type*} [Preorder α]
    {S : Set (Antisymmetrization α (· ≤ ·))} {q : Antisymmetrization α (· ≤ ·)} :
    IsGLB (ofAntisymmetrization (· ≤ ·) '' S) (ofAntisymmetrization (· ≤ ·) q) ↔ IsGLB S q := by
  rw [← isGLB_image_toAntisymmetrization_iff, image_to_of_antisymmetrization,
    toAntisymmetrization_ofAntisymmetrization]

/-- Complete-lattice lifting when every subset of a preorder admits a least upper bound. -/
@[instance_reducible]
noncomputable def completeLatticeAntisymmetrizationOfExistsIsLUB {α : Type*} [Preorder α]
    (hSup : ∀ s : Set α, ∃ a : α, IsLUB s a) : CompleteLattice (Antisymmetrization α (· ≤ ·)) :=
  @completeLatticeOfSup (Antisymmetrization α (· ≤ ·)) inferInstance
    ⟨fun S ↦ toAntisymmetrization (· ≤ ·)
      (Classical.choose (hSup (toAntisymmetrization (· ≤ ·) ⁻¹' S)))⟩
    fun S ↦ isLUB_preimage_toAntisymmetrization_iff.mp
      (Classical.choose_spec (hSup (toAntisymmetrization (· ≤ ·) ⁻¹' S)))

theorem galoisConnection_antisymmetrization_iff {α β : Type*} [Preorder α] [Preorder β]
    (l : α →o β) (u : β →o α) :
    GaloisConnection l u ↔ GaloisConnection l.antisymmetrization u.antisymmetrization :=
  ⟨fun hgc q r ↦ Antisymmetrization.induction_on (· ≤ ·) q fun a ↦
    Antisymmetrization.induction_on (· ≤ ·) r fun b ↦ by
      simpa only [OrderHom.antisymmetrization_apply_mk,
        toAntisymmetrization_le_toAntisymmetrization_iff] using hgc a b,
   fun hgc a b ↦ by
    simpa only [OrderHom.antisymmetrization_apply_mk,
      toAntisymmetrization_le_toAntisymmetrization_iff] using
      hgc (toAntisymmetrization (· ≤ ·) a) (toAntisymmetrization (· ≤ ·) b)⟩

private def mkGaloisInsertionAntisymmetrization {α β : Type*} [Preorder α] [Preorder β]
    {l : α →o β} {u : β →o α} (hgc : GaloisConnection l u) (hle : ∀ b : β, b ≤ l (u b)) :
    GaloisInsertion l.antisymmetrization u.antisymmetrization :=
  GaloisInsertion.monotoneIntro u.antisymmetrization.monotone l.antisymmetrization.monotone
    (fun q ↦ Antisymmetrization.induction_on (· ≤ ·) q fun a ↦
      toAntisymmetrization_le_toAntisymmetrization_iff.mpr (hgc.le_u_l a))
    (fun r ↦ Antisymmetrization.induction_on (· ≤ ·) r fun b ↦
      (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr ⟨hgc.l_u_le b, hle b⟩)

/-- Induced Galois insertion on antisymmetrizations. -/
def galoisInsertionAntisymmetrization {α β : Type*} [Preorder α] [Preorder β]
    {l : α →o β} {u : β →o α} (gi : GaloisInsertion l u) :
    GaloisInsertion l.antisymmetrization u.antisymmetrization :=
  mkGaloisInsertionAntisymmetrization gi.gc gi.le_l_u

theorem nonempty_galoisInsertion_antisymmetrization_iff {α β : Type*} [Preorder α] [Preorder β]
    (l : α →o β) (u : β →o α) :
    Nonempty (GaloisInsertion l.antisymmetrization u.antisymmetrization) ↔
      GaloisConnection l u ∧ ∀ b : β, b ≤ l (u b) :=
  ⟨fun ⟨gi⟩ ↦ ⟨(galoisConnection_antisymmetrization_iff l u).mpr gi.gc, fun b ↦ by
      simpa only [OrderHom.antisymmetrization_apply_mk,
        toAntisymmetrization_le_toAntisymmetrization_iff] using
        gi.le_l_u (toAntisymmetrization (· ≤ ·) b)⟩,
   fun ⟨hgc, hle⟩ ↦ ⟨mkGaloisInsertionAntisymmetrization hgc hle⟩⟩

private def mkGaloisCoinsertionAntisymmetrization {α β : Type*} [Preorder α] [Preorder β]
    {l : α →o β} {u : β →o α} (hgc : GaloisConnection l u) (hle : ∀ a : α, u (l a) ≤ a) :
    GaloisCoinsertion l.antisymmetrization u.antisymmetrization :=
  GaloisCoinsertion.monotoneIntro u.antisymmetrization.monotone l.antisymmetrization.monotone
    (fun r ↦ Antisymmetrization.induction_on (· ≤ ·) r fun b ↦
      toAntisymmetrization_le_toAntisymmetrization_iff.mpr (hgc.l_u_le b))
    (fun q ↦ Antisymmetrization.induction_on (· ≤ ·) q fun a ↦
      (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr ⟨hle a, hgc.le_u_l a⟩)

/-- Induced Galois coinsertion on antisymmetrizations. -/
def galoisCoinsertionAntisymmetrization {α β : Type*} [Preorder α] [Preorder β]
    {l : α →o β} {u : β →o α} (gci : GaloisCoinsertion l u) :
    GaloisCoinsertion l.antisymmetrization u.antisymmetrization :=
  mkGaloisCoinsertionAntisymmetrization gci.gc gci.u_l_le

theorem nonempty_galoisCoinsertion_antisymmetrization_iff {α β : Type*} [Preorder α] [Preorder β]
    (l : α →o β) (u : β →o α) :
    Nonempty (GaloisCoinsertion l.antisymmetrization u.antisymmetrization) ↔
      GaloisConnection l u ∧ ∀ a : α, u (l a) ≤ a :=
  ⟨fun ⟨gci⟩ ↦ ⟨(galoisConnection_antisymmetrization_iff l u).mpr gci.gc, fun a ↦ by
      simpa only [OrderHom.antisymmetrization_apply_mk,
        toAntisymmetrization_le_toAntisymmetrization_iff] using
        gci.u_l_le (toAntisymmetrization (· ≤ ·) a)⟩,
   fun ⟨hgc, hle⟩ ↦ ⟨mkGaloisCoinsertionAntisymmetrization hgc hle⟩⟩

/-- Canonical order isomorphism `LowerSet (Antisymmetrization α (· ≤ ·)) ≃o LowerSet α`. -/
noncomputable def lowerSetAntisymmetrizationOrderIso (α : Type*) [Preorder α] :
    LowerSet (Antisymmetrization α (· ≤ ·)) ≃o LowerSet α where
  toFun J :=
    ⟨toAntisymmetrization (· ≤ ·) ⁻¹' (J : Set _), J.lower.preimage toAntisymmetrization_mono⟩
  invFun I := ⟨ofAntisymmetrization (· ≤ ·) ⁻¹' (I : Set α),
    I.lower.preimage (OrderEmbedding.ofAntisymmetrization (α := α)).monotone⟩
  left_inv J := LowerSet.ext_iff.mpr <| Set.ext fun q ↦ by
    change toAntisymmetrization (· ≤ ·) (ofAntisymmetrization (· ≤ ·) q) ∈ J ↔ q ∈ J
    rw [toAntisymmetrization_ofAntisymmetrization]
  right_inv I := LowerSet.ext_iff.mpr <| Set.ext fun a ↦ by
    change ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) a) ∈ I ↔ a ∈ I
    have hrel := antisymmRel_ofAntisymmetrization_toAntisymmetrization (α := α) a
    exact ⟨fun h ↦ I.lower hrel.ge h, fun h ↦ I.lower hrel.le h⟩
  map_rel_iff' := ⟨fun h q hq ↦ by
    obtain ⟨a, rfl⟩ := toAntisymmetrization_surjective α q; exact h hq, fun h _ ha ↦ h ha⟩

@[simp, grind =] theorem mem_lowerSetAntisymmetrizationOrderIso {α : Type*} [Preorder α]
    (J : LowerSet (Antisymmetrization α (· ≤ ·))) (a : α) :
    a ∈ lowerSetAntisymmetrizationOrderIso α J ↔ toAntisymmetrization (· ≤ ·) a ∈ J := by rfl

@[simp, grind =] theorem mem_lowerSetAntisymmetrizationOrderIso_symm {α : Type*} [Preorder α]
    (I : LowerSet α) (q : Antisymmetrization α (· ≤ ·)) :
    q ∈ (lowerSetAntisymmetrizationOrderIso α).symm I ↔ ofAntisymmetrization (· ≤ ·) q ∈ I := by rfl

private theorem orderIso_map_himp {L M : Type*} [HeytingAlgebra L] [HeytingAlgebra M]
    (e : L ≃o M) (a b : L) : e (a ⇨ b) = e a ⇨ e b :=
  le_antisymm (le_himp_iff.mpr (by rw [← map_inf]; exact e.monotone himp_inf_le))
    (e.symm_apply_le.mp (le_himp_iff.mpr (e.le_iff_le.mp (by
      rw [map_inf, e.apply_symm_apply]; exact himp_inf_le))))

private theorem orderIso_map_sdiff {L M : Type*} [CoheytingAlgebra L] [CoheytingAlgebra M]
    (e : L ≃o M) (a b : L) : e (a \ b) = e a \ e b :=
  le_antisymm (e.le_symm_apply.mp (sdiff_le_iff.mpr (e.le_iff_le.mp (by
      rw [map_sup, e.apply_symm_apply]; exact le_sup_sdiff))))
    (sdiff_le_iff.mpr (by rw [← map_sup]; exact e.monotone le_sup_sdiff))

theorem lowerSetAntisymmetrizationOrderIso_map_himp {α : Type*} [Preorder α]
    (J₁ J₂ : LowerSet (Antisymmetrization α (· ≤ ·))) :
    lowerSetAntisymmetrizationOrderIso α (J₁ ⇨ J₂) =
      lowerSetAntisymmetrizationOrderIso α J₁ ⇨ lowerSetAntisymmetrizationOrderIso α J₂ :=
  orderIso_map_himp (lowerSetAntisymmetrizationOrderIso α) J₁ J₂

theorem lowerSetAntisymmetrizationOrderIso_map_sdiff {α : Type*} [Preorder α]
    (J₁ J₂ : LowerSet (Antisymmetrization α (· ≤ ·))) :
    lowerSetAntisymmetrizationOrderIso α (J₁ \ J₂) =
      lowerSetAntisymmetrizationOrderIso α J₁ \ lowerSetAntisymmetrizationOrderIso α J₂ :=
  orderIso_map_sdiff (lowerSetAntisymmetrizationOrderIso α) J₁ J₂

/-- Bundled `HeytingHom` on lower-set frames induced by antisymmetrization. -/
noncomputable def lowerSetAntisymmetrizationHeytingHom (α : Type*) [Preorder α] :
    HeytingHom (LowerSet (Antisymmetrization α (· ≤ ·))) (LowerSet α) where
  toFun := lowerSetAntisymmetrizationOrderIso α
  map_sup' := map_sup _; map_inf' := map_inf _; map_bot' := map_bot _
  map_himp' := lowerSetAntisymmetrizationOrderIso_map_himp

/-- Bundled `BiheytingHom` on lower-set frames induced by antisymmetrization. -/
noncomputable def lowerSetAntisymmetrizationBiheytingHom (α : Type*) [Preorder α] :
    BiheytingHom (LowerSet (Antisymmetrization α (· ≤ ·))) (LowerSet α) where
  toFun := lowerSetAntisymmetrizationOrderIso α; map_sup' := map_sup _; map_inf' := map_inf _
  map_himp' := lowerSetAntisymmetrizationOrderIso_map_himp
  map_sdiff' := lowerSetAntisymmetrizationOrderIso_map_sdiff

/-- Relative pseudocomplement predicate in an arbitrary preorder. -/
def IsPreorderHImp {α : Type*} [Preorder α] (a b c : α) : Prop :=
  ∀ x : α, (∀ w : α, w ≤ x → w ≤ a → w ≤ b) ↔ x ≤ c

theorem isPreorderHImp_def {α : Type*} [Preorder α] (a b c : α) :
    IsPreorderHImp a b c = (∀ x : α, (∀ w : α, w ≤ x → w ≤ a → w ≤ b) ↔ x ≤ c) := by rfl

@[simp, grind =] theorem isPreorderHImp_iff {α : Type*} [Preorder α] {a b c : α} :
    IsPreorderHImp a b c ↔ ∀ x : α, (∀ w : α, w ≤ x → w ≤ a → w ≤ b) ↔ x ≤ c := by rfl

theorem isPreorderHImp_iff_isGreatest {α : Type*} [Preorder α] {a b c : α} :
    IsPreorderHImp a b c ↔ IsGreatest {x : α | ∀ w : α, w ≤ x → w ≤ a → w ≤ b} c :=
  ⟨fun h ↦ ⟨(h c).mpr le_rfl, fun x hx ↦ (h x).mp hx⟩,
   fun ⟨hc, hmax⟩ _ ↦ ⟨fun hx ↦ hmax hx, fun hxc w hwx hwa ↦ hc w (hwx.trans hxc) hwa⟩⟩

theorem isPreorderHImp_iff_eq_himp {α : Type*} [HeytingAlgebra α] {a b c : α} :
    IsPreorderHImp a b c ↔ c = a ⇨ b := by
  refine ⟨fun h ↦ le_antisymm (le_himp_iff.mpr ((h c).mpr le_rfl (c ⊓ a) inf_le_left
    inf_le_right)) ((h (a ⇨ b)).mp fun _ h1 h2 ↦ (le_inf h1 h2).trans himp_inf_le), fun h x ↦ ?_⟩
  subst h; rw [le_himp_iff]
  exact ⟨fun hx ↦ hx (x ⊓ a) inf_le_left inf_le_right, fun hx _ h1 h2 ↦ (le_inf h1 h2).trans hx⟩

theorem isPreorderHImp_toAntisymmetrization_iff {α : Type*} [Preorder α] {a b c : α} :
    IsPreorderHImp (toAntisymmetrization (· ≤ ·) a) (toAntisymmetrization (· ≤ ·) b)
      (toAntisymmetrization (· ≤ ·) c) ↔ IsPreorderHImp a b c := by
  have haux (x : α) : (∀ r : Antisymmetrization α (· ≤ ·), r ≤ toAntisymmetrization (· ≤ ·) x →
      r ≤ toAntisymmetrization (· ≤ ·) a → r ≤ toAntisymmetrization (· ≤ ·) b) ↔
      (∀ w : α, w ≤ x → w ≤ a → w ≤ b) :=
    ⟨fun hq w hwx hwa ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp
      (hq _ (toAntisymmetrization_mono hwx) (toAntisymmetrization_mono hwa)),
     fun hw r hrx hra ↦ Antisymmetrization.induction_on (· ≤ ·) r (fun w hwx hwa ↦
       toAntisymmetrization_mono (hw w (toAntisymmetrization_le_toAntisymmetrization_iff.mp hwx)
         (toAntisymmetrization_le_toAntisymmetrization_iff.mp hwa))) hrx hra⟩
  exact ⟨fun h x ↦ by rw [← haux x, h _, toAntisymmetrization_le_toAntisymmetrization_iff],
    fun h q ↦ Antisymmetrization.induction_on (· ≤ ·) q fun x ↦ by
      rw [haux x, h x, toAntisymmetrization_le_toAntisymmetrization_iff]⟩

theorem image_toAntisymmetrization_Icc {α : Type*} [Preorder α] (a b : α) :
    toAntisymmetrization (· ≤ ·) '' Set.Icc a b =
      Set.Icc (toAntisymmetrization (· ≤ ·) a) (toAntisymmetrization (· ≤ ·) b) := by
  ext q; refine Antisymmetrization.induction_on (· ≤ ·) q fun x ↦ ?_
  simp only [Set.mem_image, Set.mem_Icc, toAntisymmetrization_le_toAntisymmetrization_iff]
  exact ⟨fun ⟨y, ⟨hay, hyb⟩, hyx⟩ ↦ let hr := (toAntisymmetrization_eq (r := (· ≤ ·)) y x).mp hyx
    ⟨hay.trans hr.le, hr.ge.trans hyb⟩, fun h ↦ ⟨x, h, rfl⟩⟩

theorem ordConnected_mem_of_antisymmRel {α : Type*} [Preorder α] {s : Set α}
    (hs : s.OrdConnected) {a b : α} (ha : a ∈ s) (hab : AntisymmRel (· ≤ ·) a b) : b ∈ s :=
  hs.out ha ha ⟨hab.le, hab.ge⟩

theorem ordConnected_preimage_toAntisymmetrization_iff {α : Type*} [Preorder α]
    {T : Set (Antisymmetrization α (· ≤ ·))} :
    T.OrdConnected ↔ (toAntisymmetrization (· ≤ ·) ⁻¹' T).OrdConnected :=
  ⟨fun hT ↦ ⟨fun _ ha _ hb _ ⟨hax, hxb⟩ ↦
      hT.out ha hb ⟨toAntisymmetrization_mono hax, toAntisymmetrization_mono hxb⟩⟩,
   fun hpre ↦ ⟨fun q₁ hq₁ q₂ hq₂ r ⟨h₁, h₂⟩ ↦ Antisymmetrization.induction_on (· ≤ ·) q₁
      (fun _ ha h₁ ↦ Antisymmetrization.induction_on (· ≤ ·) q₂ (fun _ hb h₂ ↦
        Antisymmetrization.induction_on (· ≤ ·) r (fun _ hax hxb ↦
          hpre.out ha hb ⟨toAntisymmetrization_le_toAntisymmetrization_iff.mp hax,
            toAntisymmetrization_le_toAntisymmetrization_iff.mp hxb⟩) h₁ h₂) hq₂ h₂) hq₁ h₁⟩⟩

theorem ordConnected_iff_image_and_saturated {α : Type*} [Preorder α] {s : Set α} :
    s.OrdConnected ↔ (toAntisymmetrizationOrderHom α '' s).OrdConnected ∧
      ∀ a ∈ s, ∀ b : α, AntisymmRel (· ≤ ·) a b → b ∈ s := by
  have hpre_of (hsat : ∀ a ∈ s, ∀ b : α, AntisymmRel (· ≤ ·) a b → b ∈ s) :
      toAntisymmetrization (· ≤ ·) ⁻¹' (toAntisymmetrizationOrderHom α '' s) = s :=
    Set.ext fun x ↦ ⟨fun ⟨a, ha, hax⟩ ↦
      hsat a ha x ((toAntisymmetrization_eq (r := (· ≤ ·)) a x).mp hax), fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine ⟨fun hs ↦ ?_, fun ⟨himg, hsat⟩ ↦ (hpre_of hsat) ▸
    (ordConnected_preimage_toAntisymmetrization_iff
      (T := toAntisymmetrizationOrderHom α '' s)).mp himg⟩
  have hsat : ∀ a ∈ s, ∀ b : α, AntisymmRel (· ≤ ·) a b → b ∈ s :=
    fun _ ha _ hab ↦ ordConnected_mem_of_antisymmRel hs ha hab
  exact ⟨(ordConnected_preimage_toAntisymmetrization_iff
    (T := toAntisymmetrizationOrderHom α '' s)).mpr ((hpre_of hsat).symm ▸ hs), hsat⟩

/-- Headline preservation theorem: antisymmetrization commutes with arbitrary joins and meets,
Galois connections, lower-set bi-Heyting frames, preorder relative pseudocomplements, and
interval convexity. -/
theorem antisymmetrization_preservesAllSupsInfs {α : Type u} [Preorder α] :
    (∀ (s : Set α) (a : α), IsLUB (toAntisymmetrization (· ≤ ·) '' s)
        (toAntisymmetrization (· ≤ ·) a) ↔ IsLUB s a) ∧
      (∀ (s : Set α) (a : α), IsGLB (toAntisymmetrization (· ≤ ·) '' s)
        (toAntisymmetrization (· ≤ ·) a) ↔ IsGLB s a) ∧
      (∀ {β : Type u} [Preorder β] (l : α →o β) (u : β →o α),
        GaloisConnection l u ↔ GaloisConnection l.antisymmetrization u.antisymmetrization) ∧
      (∀ J₁ J₂ : LowerSet (Antisymmetrization α (· ≤ ·)),
        lowerSetAntisymmetrizationOrderIso α (J₁ ⇨ J₂) =
          lowerSetAntisymmetrizationOrderIso α J₁ ⇨ lowerSetAntisymmetrizationOrderIso α J₂) ∧
      (∀ a b c : α, IsPreorderHImp (toAntisymmetrization (· ≤ ·) a)
        (toAntisymmetrization (· ≤ ·) b) (toAntisymmetrization (· ≤ ·) c) ↔ IsPreorderHImp a b c) ∧
      (∀ a b : α, toAntisymmetrization (· ≤ ·) '' Set.Icc a b =
        Set.Icc (toAntisymmetrization (· ≤ ·) a) (toAntisymmetrization (· ≤ ·) b)) ∧
      (∀ T : Set (Antisymmetrization α (· ≤ ·)),
        T.OrdConnected ↔ (toAntisymmetrization (· ≤ ·) ⁻¹' T).OrdConnected) :=
  ⟨fun _ _ ↦ isLUB_image_toAntisymmetrization_iff, fun _ _ ↦ isGLB_image_toAntisymmetrization_iff,
   fun l u ↦ galoisConnection_antisymmetrization_iff l u,
   fun J₁ J₂ ↦ lowerSetAntisymmetrizationOrderIso_map_himp J₁ J₂,
   fun _ _ _ ↦ isPreorderHImp_toAntisymmetrization_iff,
   fun a b ↦ image_toAntisymmetrization_Icc a b,
   fun _ ↦ ordConnected_preimage_toAntisymmetrization_iff⟩

end SupsInfsGaloisHeytingConvexity

/-! ### 3. Lexicographic Wreath Inflation, Autonomous Block Quotients, and Gallai Decomposition -/

section AutonomousModulesAndWreath

/-- A subset `M` of a preorder `P` is an *autonomous module* if external elements have uniform
order relations to all elements of `M`. -/
def IsAutonomousModule {P : Type*} [Preorder P] (M : Set P) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, ∀ x ∉ M, (a ≤ x ↔ b ≤ x) ∧ (x ≤ a ↔ x ≤ b)

theorem isAutonomousModule_def {P : Type*} [Preorder P] (M : Set P) :
    IsAutonomousModule M =
      (∀ a ∈ M, ∀ b ∈ M, ∀ x ∉ M, (a ≤ x ↔ b ≤ x) ∧ (x ≤ a ↔ x ≤ b)) := by rfl

@[simp, grind =] theorem isAutonomousModule_iff {P : Type*} [Preorder P] {M : Set P} :
    IsAutonomousModule M ↔ ∀ a ∈ M, ∀ b ∈ M, ∀ x ∉ M, (a ≤ x ↔ b ≤ x) ∧ (x ≤ a ↔ x ≤ b) := by
  rfl

theorem isAutonomousModule_empty {P : Type*} [Preorder P] :
    IsAutonomousModule (∅ : Set P) := fun _ ha ↦ ha.elim

theorem isAutonomousModule_univ {P : Type*} [Preorder P] :
    IsAutonomousModule (Set.univ : Set P) := fun _ _ _ _ _ hx ↦ (hx trivial).elim

theorem isAutonomousModule_singleton {P : Type*} [Preorder P] (a : P) :
    IsAutonomousModule ({a} : Set P) := fun _ hx _ hy _ _ ↦ by
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; exact ⟨Iff.rfl, Iff.rfl⟩

theorem IsAutonomousModule.ordConnected {P : Type*} [PartialOrder P] {M : Set P}
    (hM : IsAutonomousModule M) : M.OrdConnected :=
  ⟨fun a ha b hb x ⟨hax, hxb⟩ ↦ by_contra fun hx ↦
    hx ((le_antisymm hxb ((hM a ha b hb x hx).1.mp hax)) ▸ hb)⟩

theorem IsAutonomousModule.inter {P : Type*} [Preorder P] {M₁ M₂ : Set P}
    (h₁ : IsAutonomousModule M₁) (h₂ : IsAutonomousModule M₂) :
    IsAutonomousModule (M₁ ∩ M₂) := fun a ha b hb x hx ↦ by
  by_cases hx₁ : x ∈ M₁
  · exact h₂ a ha.2 b hb.2 x fun h ↦ hx ⟨hx₁, h⟩
  · exact h₁ a ha.1 b hb.1 x hx₁

theorem IsAutonomousModule.union {P : Type*} [Preorder P] {M₁ M₂ : Set P}
    (h₁ : IsAutonomousModule M₁) (h₂ : IsAutonomousModule M₂) (hover : (M₁ ∩ M₂).Nonempty) :
    IsAutonomousModule (M₁ ∪ M₂) := by
  obtain ⟨c, hc₁, hc₂⟩ := hover; intro a ha b hb x hx
  have hrel : ∀ u ∈ M₁ ∪ M₂, (u ≤ x ↔ c ≤ x) ∧ (x ≤ u ↔ x ≤ c) := fun u hu ↦ hu.elim
    (fun h ↦ h₁ u h c hc₁ x fun hx₁ ↦ hx (.inl hx₁))
      (fun h ↦ h₂ u h c hc₂ x fun hx₂ ↦ hx (.inr hx₂))
  exact ⟨(hrel a ha).1.trans (hrel b hb).1.symm, (hrel a ha).2.trans (hrel b hb).2.symm⟩

theorem IsAutonomousModule.sdiff {P : Type*} [Preorder P] {M₁ M₂ : Set P}
    (h₁ : IsAutonomousModule M₁) (h₂ : IsAutonomousModule M₂) (hdiff : (M₂ \ M₁).Nonempty) :
    IsAutonomousModule (M₁ \ M₂) := by
  obtain ⟨d, hd₂, hd₁⟩ := hdiff; intro a ha b hb x hx
  by_cases hx₁ : x ∈ M₁
  · have hx₂ : x ∈ M₂ := by_contra fun h ↦ hx ⟨hx₁, h⟩
    have hax := h₂ x hx₂ d hd₂ a ha.2; have hbx := h₂ x hx₂ d hd₂ b hb.2
    have hab := h₁ a ha.1 b hb.1 d hd₁
    exact ⟨hax.2.trans (hab.1.trans hbx.2.symm), hax.1.trans (hab.2.trans hbx.1.symm)⟩
  · exact h₁ a ha.1 b hb.1 x hx₁

theorem isAutonomousModule_union_inter_sdiff_of_overlap {P : Type*} [Preorder P]
    {M₁ M₂ : Set P} (h₁ : IsAutonomousModule M₁) (h₂ : IsAutonomousModule M₂)
    (hover : (M₁ ∩ M₂).Nonempty) (h₁₂ : (M₁ \ M₂).Nonempty) (h₂₁ : (M₂ \ M₁).Nonempty) :
    IsAutonomousModule (M₁ ∪ M₂) ∧ IsAutonomousModule (M₁ ∩ M₂) ∧
      IsAutonomousModule (M₁ \ M₂) ∧ IsAutonomousModule (M₂ \ M₁) :=
  ⟨h₁.union h₂ hover, h₁.inter h₂, h₁.sdiff h₂ h₂₁, h₂.sdiff h₁ h₁₂⟩

theorem OrderIso.isAutonomousModule_image_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) {M : Set P} : IsAutonomousModule (e '' M) ↔ IsAutonomousModule M := by
  refine ⟨fun h a ha b hb x hx ↦ ?_, fun h _ hx₁ _ hy₁ z hz ↦ ?_⟩
  · simpa only [e.le_iff_le] using
      h (e a) ⟨a, ha, rfl⟩ (e b) ⟨b, hb, rfl⟩ (e x) fun ⟨_, hy, hyx⟩ ↦ hx (e.injective hyx ▸ hy)
  · rcases hx₁ with ⟨a, ha, rfl⟩; rcases hy₁ with ⟨b, hb, rfl⟩
    simpa only [e.le_symm_apply, e.symm_apply_le] using
      h a ha b hb (e.symm z) fun h' ↦ hz ⟨e.symm z, h', e.apply_symm_apply z⟩

/-- An *autonomous block partition* of a preorder `P` is a setoid whose classes are autonomous
modules and absorb `AntisymmRel (· ≤ ·)`. -/
@[ext] structure AutonomousBlockPartition (P : Type*) [Preorder P] where
  /-- Equivalence relation defining the partition blocks. -/
  setoid : Setoid P
  /-- Every equivalence class is an autonomous module. -/
  isModule : ∀ x : P, IsAutonomousModule {y : P | setoid.r x y}
  /-- `AntisymmRel`-equivalent elements lie in the same block. -/
  antisymm_compat : ∀ ⦃x y : P⦄, AntisymmRel (· ≤ ·) x y → setoid.r x y

/-- Quotient of `P` by an autonomous block partition `B`. -/
@[expose] def BlockQuotient {P : Type*} [Preorder P] (B : AutonomousBlockPartition P) : Type _ :=
  Quotient B.setoid

/-- Projection onto `BlockQuotient B`. -/
@[expose] def blockQuotientMk {P : Type*} [Preorder P] (B : AutonomousBlockPartition P) (x : P) :
    BlockQuotient B := Quotient.mk B.setoid x

@[simp, grind =] theorem blockQuotientMk_eq_iff {P : Type*} [Preorder P]
    {B : AutonomousBlockPartition P} {x y : P} :
    blockQuotientMk B x = blockQuotientMk B y ↔ B.setoid.r x y := Quotient.eq (r := B.setoid)

theorem blockQuotientMk_surjective {P : Type*} [Preorder P] (B : AutonomousBlockPartition P) :
    Function.Surjective (blockQuotientMk B) := Quotient.exists_rep

/-- Partial order structure on `BlockQuotient B`. -/
instance BlockQuotient.instPartialOrder {P : Type*} [Preorder P]
    (B : AutonomousBlockPartition P) : PartialOrder (BlockQuotient B) where
  le q₁ q₂ := Quotient.liftOn₂ q₁ q₂ (fun x y ↦ B.setoid.r x y ∨ x ≤ y) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    apply propext; by_cases hxy : B.setoid.r x₁ y₁
    · exact iff_of_true (Or.inl hxy)
        (Or.inl (B.setoid.trans (B.setoid.symm hx) (B.setoid.trans hxy hy)))
    · have hxy₂ : ¬ B.setoid.r x₂ y₂ :=
        fun h ↦ hxy (B.setoid.trans hx (B.setoid.trans h (B.setoid.symm hy)))
      simp only [hxy, hxy₂, false_or]
      exact (B.isModule x₁ x₁ (B.setoid.refl x₁) x₂ hx y₁ hxy).1.trans
        (B.isModule y₁ y₁ (B.setoid.refl y₁) y₂ hy x₂
          fun h ↦ hxy (B.setoid.trans hx (B.setoid.symm h))).2
  le_refl q := Quotient.inductionOn q fun x ↦ Or.inl (B.setoid.refl x)
  le_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z hxy hyz ↦ by
    rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
    · exact Or.inl (B.setoid.trans hxy hyz)
    · by_cases hxz : B.setoid.r x z <;> [exact Or.inl hxz; exact Or.inr ((B.isModule y x
        (B.setoid.symm hxy) y (B.setoid.refl y) z fun h ↦ hxz (B.setoid.trans hxy h)).1.mpr hyz)]
    · by_cases hxz : B.setoid.r x z <;> [exact Or.inl hxz; exact Or.inr ((B.isModule y y
        (B.setoid.refl y) z hyz x fun h ↦ hxz (B.setoid.trans (B.setoid.symm h) hyz)).2.mp hxy)]
    · exact Or.inr (hxy.trans hyz)
  le_antisymm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y hxy hyx ↦ Quotient.sound <|
    hxy.elim id fun h1 ↦ hyx.elim B.setoid.symm fun h2 ↦ B.antisymm_compat ⟨h1, h2⟩

@[simp, grind =] theorem blockQuotientMk_le_iff {P : Type*} [Preorder P]
    {B : AutonomousBlockPartition P} {x y : P} :
    blockQuotientMk B x ≤ blockQuotientMk B y ↔ B.setoid.r x y ∨ x ≤ y := Iff.rfl

theorem blockQuotientMk_le_iff_of_ne {P : Type*} [Preorder P]
    {B : AutonomousBlockPartition P} {x y : P}
    (hne : blockQuotientMk B x ≠ blockQuotientMk B y) :
    blockQuotientMk B x ≤ blockQuotientMk B y ↔ x ≤ y := by
  simp [blockQuotientMk_le_iff, show ¬ B.setoid.r x y from mt blockQuotientMk_eq_iff.mpr hne]

theorem blockQuotientMk_lt_iff {P : Type*} [Preorder P]
    {B : AutonomousBlockPartition P} {x y : P} :
    blockQuotientMk B x < blockQuotientMk B y ↔ ¬ B.setoid.r x y ∧ x ≤ y := by
  rw [lt_iff_le_and_ne, blockQuotientMk_le_iff, ne_eq, blockQuotientMk_eq_iff]; tauto

theorem blockQuotientMk_mono {P : Type*} [Preorder P] (B : AutonomousBlockPartition P) :
    Monotone (blockQuotientMk B) := fun _ _ h ↦ blockQuotientMk_le_iff.mpr (Or.inr h)

/-- Representative embedding `BlockQuotient B ↪o P`. -/
noncomputable def blockQuotientEmb {P : Type*} [Preorder P] (B : AutonomousBlockPartition P) :
    BlockQuotient B ↪o P where
  toFun q := Quotient.out q
  inj' q₁ q₂ h := by dsimp only at h; rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, h]
  map_rel_iff' {q₁ q₂} := by
    have h₁ : blockQuotientMk B (Quotient.out q₁) = q₁ := Quotient.out_eq q₁
    have h₂ : blockQuotientMk B (Quotient.out q₂) = q₂ := Quotient.out_eq q₂
    by_cases hq : q₁ = q₂; · subst hq; simp
    · have h := (blockQuotientMk_le_iff_of_ne (h₁.symm ▸ h₂.symm ▸ hq)).symm; rwa [h₁, h₂] at h

/-- Subtype fiber of `P` over a quotient block `q`. -/
abbrev BlockFiber {P : Type*} [Preorder P] (B : AutonomousBlockPartition P)
    (q : BlockQuotient B) : Type _ := {x : P // blockQuotientMk B x = q}

theorem nonempty_blockFiber {P : Type*} [Preorder P] (B : AutonomousBlockPartition P)
    (q : BlockQuotient B) : Nonempty (BlockFiber B q) := Quotient.inductionOn q fun x ↦ ⟨⟨x, rfl⟩⟩

/-- Lexicographic wreath inflation over a base order `Q`. -/
abbrev WreathPreorder (Q : Type*) (F : Q → Type*) := Σₗ q : Q, F q

private theorem sigmaLex_le_iff_lt_of_ne {Q : Type*} [PartialOrder Q] {F : Q → Type*}
    [∀ q, Preorder (F q)] {p₁ p₂ : Σₗ q : Q, F q} (hne : (ofLex p₁).1 ≠ (ofLex p₂).1) :
    p₁ ≤ p₂ ↔ (ofLex p₁).1 < (ofLex p₂).1 :=
  Sigma.Lex.le_def.trans ⟨fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ (hne heq).elim, Or.inl⟩

private theorem sigmaLex_le_iff_le_of_ne {Q : Type*} [PartialOrder Q] {F : Q → Type*}
    [∀ q, Preorder (F q)] {p₁ p₂ : Σₗ q : Q, F q} (hne : (ofLex p₁).1 ≠ (ofLex p₂).1) :
    p₁ ≤ p₂ ↔ (ofLex p₁).1 ≤ (ofLex p₂).1 :=
  (sigmaLex_le_iff_lt_of_ne hne).trans (lt_iff_le_and_ne.trans (by simp [hne]))

/-- Every fiber of a lexicographic wreath inflation is an autonomous module. -/
theorem isAutonomousModule_wreathFiber {Q : Type*} [PartialOrder Q] {F : Q → Type*}
    [∀ q, Preorder (F q)] (q : Q) :
    IsAutonomousModule ({p : WreathPreorder Q F | (ofLex p).1 = q}) := by
  intro p₁ hp₁ p₂ hp₂ x hx
  have h1 : (ofLex p₁).1 ≠ (ofLex x).1 := fun h ↦ hx (h.symm.trans hp₁)
  have h2 : (ofLex p₂).1 ≠ (ofLex x).1 := fun h ↦ hx (h.symm.trans hp₂)
  rw [sigmaLex_le_iff_lt_of_ne h1, sigmaLex_le_iff_lt_of_ne h2,
    sigmaLex_le_iff_lt_of_ne h1.symm, sigmaLex_le_iff_lt_of_ne h2.symm, hp₁, hp₂]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Every preorder is order-isomorphic to the wreath inflation of its fibers over any autonomous
block quotient. -/
def blockPreorderWreathInflationOrderIso {P : Type*} [Preorder P]
    (B : AutonomousBlockPartition P) : P ≃o WreathPreorder (BlockQuotient B) (BlockFiber B) where
  toFun x := toLex ⟨blockQuotientMk B x, ⟨x, rfl⟩⟩
  invFun p := (ofLex p).2.1; left_inv _ := rfl; right_inv p := by rcases p with ⟨_, ⟨_, rfl⟩⟩; rfl
  map_rel_iff' {x y} := by
    have hcast : ∀ {q₁ q₂ : BlockQuotient B} (h : q₁ = q₂) (z : BlockFiber B q₁),
        (h ▸ z).1 = z.1 := by rintro _ _ rfl _; rfl
    change toLex (⟨blockQuotientMk B x, ⟨x, rfl⟩⟩ : Σ q, BlockFiber B q) ≤
      toLex ⟨blockQuotientMk B y, ⟨y, rfl⟩⟩ ↔ x ≤ y
    rw [Sigma.Lex.le_def]; constructor
    · rintro (hlt | ⟨heq, hle⟩)
      · exact (blockQuotientMk_lt_iff.mp hlt).2
      · exact le_of_eq_of_le (hcast heq ⟨x, rfl⟩).symm hle
    · intro hxy; by_cases heq : blockQuotientMk B x = blockQuotientMk B y
      · exact Or.inr ⟨heq, by change (heq ▸ (⟨x, rfl⟩ : BlockFiber B _)).1 ≤ y; rwa [hcast]⟩
      · exact Or.inl (blockQuotientMk_lt_iff.mpr ⟨fun h ↦ heq (blockQuotientMk_eq_iff.mpr h), hxy⟩)

@[simp, grind =] theorem blockPreorderWreathInflationOrderIso_apply {P : Type*} [Preorder P]
    (B : AutonomousBlockPartition P) (x : P) :
    blockPreorderWreathInflationOrderIso B x = toLex ⟨blockQuotientMk B x, ⟨x, rfl⟩⟩ := by rfl

@[simp, grind =] theorem blockPreorderWreathInflationOrderIso_symm_apply {P : Type*}
    [Preorder P] (B : AutonomousBlockPartition P)
    (p : WreathPreorder (BlockQuotient B) (BlockFiber B)) :
    (blockPreorderWreathInflationOrderIso B).symm p = (ofLex p).2.1 := by rfl

/-- Over an antichain base, lexicographic wreath inflation coincides with disjoint sum. -/
def wreathPreorderAntichainOrderIso {ι : Type*} (F : ι → Type*) [∀ i, Preorder (F i)] :
    WreathPreorder (AntichainPoset ι) (fun c ↦ F c.toDiscrete) ≃o Σ i : ι, F i where
  toFun p := ⟨(ofLex p).1.toDiscrete, (ofLex p).2⟩
  invFun p := toLex ⟨AntichainPoset.ofDiscrete p.1, p.2⟩
  left_inv p := (by rcases p with ⟨⟨_⟩, _⟩; rfl); right_inv p := by rcases p with ⟨_, _⟩; rfl
  map_rel_iff' {p₁ p₂} := by
    rcases p₁ with ⟨⟨i₁⟩, x₁⟩; rcases p₂ with ⟨⟨i₂⟩, x₂⟩
    change (⟨i₁, x₁⟩ : Σ i, F i) ≤ ⟨i₂, x₂⟩ ↔
      toLex (⟨AntichainPoset.ofDiscrete i₁, x₁⟩ : Σ c : AntichainPoset ι, F c.toDiscrete) ≤
        toLex ⟨AntichainPoset.ofDiscrete i₂, x₂⟩
    rw [Sigma.le_def, Sigma.Lex.le_def]
    exact ⟨by rintro ⟨hi, hle⟩; dsimp only at hi; subst hi; exact Or.inr ⟨rfl, hle⟩,
      by rintro (hlt | ⟨heq, hle⟩); · exact (hlt.ne hlt.le).elim
         · cases congrArg AntichainPoset.toDiscrete heq; exact ⟨rfl, hle⟩⟩

/-- Autonomous block partition induced by `AntisymmRel (· ≤ ·)`. -/
def antisymmBlockPartition (P : Type*) [Preorder P] : AutonomousBlockPartition P where
  setoid := AntisymmRel.setoid P (· ≤ ·)
  isModule _ _ ha _ hb _ _ := let hab := ha.symm.trans hb
    ⟨⟨fun h ↦ hab.ge.trans h, fun h ↦ hab.le.trans h⟩,
     ⟨fun h ↦ h.trans hab.le, fun h ↦ h.trans hab.ge⟩⟩
  antisymm_compat _ _ h := h

/-- The antisymmetrization block quotient is order-isomorphic to `Antisymmetrization P (· ≤ ·)`. -/
def antisymmBlockQuotientOrderIso (P : Type*) [Preorder P] :
    BlockQuotient (antisymmBlockPartition P) ≃o Antisymmetrization P (· ≤ ·) where
  toFun q := Quotient.liftOn q (toAntisymmetrization (· ≤ ·)) fun _ _ h ↦
    (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr h
  invFun q := Quotient.liftOn' q (blockQuotientMk (antisymmBlockPartition P)) fun _ _ h ↦
    blockQuotientMk_eq_iff.mpr h
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Antisymmetrization.induction_on (· ≤ ·) q fun _ ↦ rfl
  map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.trans
      ⟨fun h ↦ blockQuotientMk_le_iff.mpr (Or.inr h),
       fun h ↦ (blockQuotientMk_le_iff.mp h).elim AntisymmRel.le id⟩

end AutonomousModulesAndWreath

section GallaiModularDecomposition

/-- A nonempty proper autonomous module maximal under inclusion among proper autonomous modules. -/
def IsMaximalProperModule {P : Type*} [PartialOrder P] (M : Set P) : Prop :=
  IsAutonomousModule M ∧ M.Nonempty ∧ M ≠ Set.univ ∧
    ∀ N : Set P, IsAutonomousModule N → N ≠ Set.univ → M ⊆ N → N = M

theorem isMaximalProperModule_def {P : Type*} [PartialOrder P] (M : Set P) :
    IsMaximalProperModule M = (IsAutonomousModule M ∧ M.Nonempty ∧ M ≠ Set.univ ∧
      ∀ N : Set P, IsAutonomousModule N → N ≠ Set.univ → M ⊆ N → N = M) := by rfl

@[simp, grind =] theorem isMaximalProperModule_iff {P : Type*} [PartialOrder P] {M : Set P} :
    IsMaximalProperModule M ↔ IsAutonomousModule M ∧ M.Nonempty ∧ M ≠ Set.univ ∧
      ∀ N : Set P, IsAutonomousModule N → N ≠ Set.univ → M ⊆ N → N = M := by rfl

/-- **Gallai's Overlap Lemma**: overlapping distinct maximal proper autonomous modules force
the poset to be either disjoint-union or ordinal-sum decomposable. -/
theorem overlap_maximal_proper_modules_implies_sum_or_ordinalSum {P : Type*} [PartialOrder P]
    {M₁ M₂ : Set P} (h₁ : IsMaximalProperModule M₁) (h₂ : IsMaximalProperModule M₂)
    (hne : M₁ ≠ M₂) (hover : (M₁ ∩ M₂).Nonempty) :
    IsSumDecomposable P ∨ IsOrdinalSumDecomposable P := by
  have h12 : (M₁ \ M₂).Nonempty := by_contra fun h ↦ hne (h₁.2.2.2 M₂ h₂.1 h₂.2.2.1
    (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h))).symm
  have h21 : (M₂ \ M₁).Nonempty := by_contra fun h ↦ hne (h₂.2.2.2 M₁ h₁.1 h₁.2.2.1
    (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)))
  have hunion : M₁ ∪ M₂ = Set.univ := by_contra fun hne_u ↦ by
    have heq := h₁.2.2.2 (M₁ ∪ M₂) (h₁.1.union h₂.1 hover) hne_u Set.subset_union_left
    obtain ⟨c, hc₂, hc₁⟩ := h21; exact hc₁ (heq ▸ Or.inr hc₂)
  obtain ⟨a₀, ha₀₁, ha₀₂⟩ := h12; obtain ⟨c₀, hc₀₂, hc₀₁⟩ := h21; let A : Set P := M₁ \ M₂
  have hrel : ∀ a ∈ A, ∀ y ∉ A, (a ≤ y ↔ a₀ ≤ c₀) ∧ (y ≤ a ↔ c₀ ≤ a₀) := fun a ha y hy ↦ by
    have hy₂ : y ∈ M₂ := (hunion ▸ Set.mem_univ y : y ∈ M₁ ∪ M₂).elim
      (fun hy₁ ↦ by_contra fun hy₂ ↦ hy ⟨hy₁, hy₂⟩) id
    exact ⟨(h₂.1 y hy₂ c₀ hc₀₂ a ha.2).2.trans (h₁.1 a ha.1 a₀ ha₀₁ c₀ hc₀₁).1,
      (h₂.1 y hy₂ c₀ hc₀₂ a ha.2).1.trans (h₁.1 a ha.1 a₀ ha₀₁ c₀ hc₀₁).2⟩
  by_cases hac : a₀ ≤ c₀
  · exact Or.inr ⟨A, ⟨a₀, ha₀₁, ha₀₂⟩, ⟨c₀, fun h ↦ hc₀₁ h.1⟩,
      fun a ha y hy ↦ (hrel a ha y hy).1.mpr hac⟩
  · by_cases hca : c₀ ≤ a₀
    · exact Or.inr ⟨Aᶜ, ⟨c₀, fun h ↦ hc₀₁ h.1⟩, by rw [compl_compl]; exact ⟨a₀, ha₀₁, ha₀₂⟩,
        fun y hy a ha ↦ (hrel a (not_not.mp ha) y hy).2.mpr hca⟩
    · exact Or.inl ⟨A, ⟨a₀, ha₀₁, ha₀₂⟩, ⟨c₀, fun h ↦ hc₀₁ h.1⟩, fun a ha y hy ↦
        ⟨fun h ↦ hac ((hrel a ha y hy).1.mp h), fun h ↦ hca ((hrel a ha y hy).2.mp h)⟩⟩

private theorem eq_of_maxProperModule_overlap {P : Type*} [PartialOrder P]
    (hsum : ¬ IsSumDecomposable P) (hord : ¬ IsOrdinalSumDecomposable P) {M₁ M₂ : Set P}
    (h₁ : IsMaximalProperModule M₁) (h₂ : IsMaximalProperModule M₂)
    (hover : (M₁ ∩ M₂).Nonempty) : M₁ = M₂ := by_contra fun hne ↦
  (overlap_maximal_proper_modules_implies_sum_or_ordinalSum h₁ h₂ hne hover).elim hsum hord

theorem exists_isMaximalProperModule_of_mem {P : Type*} [PartialOrder P] [Finite P]
    [Nontrivial P] (x : P) : ∃ M : Set P, x ∈ M ∧ IsMaximalProperModule M := by
  classical
  have : Fintype P := Fintype.ofFinite P; let S : Finset (Finset P) :=
    Finset.univ.filter fun A ↦ x ∈ A ∧ IsAutonomousModule (A : Set P) ∧ (A : Set P) ≠ Set.univ
  have hsing : ({x} : Finset P) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.coe_singleton, isAutonomousModule_singleton]
    intro h; obtain ⟨y, hy⟩ := exists_ne x; exact hy (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ y))
  obtain ⟨A, hAS, hAmax⟩ := Finset.exists_max_image S Finset.card ⟨{x}, hsing⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hAS
  refine ⟨(A : Set P), hAS.1, hAS.2.1, ⟨x, hAS.1⟩, hAS.2.2, fun N hN hNne hAN ↦ ?_⟩
  let B : Finset P := (Set.toFinite N).toFinset
  have hBcoe : (B : Set P) = N := Set.Finite.coe_toFinset _
  have hBS : B ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hBcoe]
    exact ⟨Finset.mem_coe.mp (hBcoe.symm ▸ hAN hAS.1), hN, hNne⟩
  rw [← hBcoe, ← Finset.eq_of_subset_of_card_le (fun z hz ↦
    Finset.mem_coe.mp (hBcoe.symm ▸ hAN (Finset.mem_coe.mpr hz))) (hAmax B hBS)]

/-- A poset is *modular-prime* if it is nontrivial, neither disjoint-union nor ordinal-sum
decomposable, and admits only trivial autonomous modules. -/
def IsModularPrime (P : Type*) [PartialOrder P] : Prop :=
  Nontrivial P ∧ ¬ IsSumDecomposable P ∧ ¬ IsOrdinalSumDecomposable P ∧
    ∀ M : Set P, IsAutonomousModule M → M = ∅ ∨ M.Subsingleton ∨ M = Set.univ

theorem isModularPrime_def (P : Type*) [PartialOrder P] :
    IsModularPrime P = (Nontrivial P ∧ ¬ IsSumDecomposable P ∧ ¬ IsOrdinalSumDecomposable P ∧
      ∀ M : Set P, IsAutonomousModule M → M = ∅ ∨ M.Subsingleton ∨ M = Set.univ) := by rfl

@[simp, grind =] theorem isModularPrime_iff {P : Type*} [PartialOrder P] :
    IsModularPrime P ↔ Nontrivial P ∧ ¬ IsSumDecomposable P ∧ ¬ IsOrdinalSumDecomposable P ∧
      ∀ M : Set P, IsAutonomousModule M → M = ∅ ∨ M.Subsingleton ∨ M = Set.univ := by rfl

private theorem isModularPrime_of_orderIso {A B : Type*} [PartialOrder A] [PartialOrder B]
    (f : A ≃o B) (hA : IsModularPrime A) : IsModularPrime B := by
  rcases hA with ⟨hnt, hsum, hord, htriv⟩; have : Nontrivial A := hnt
  refine ⟨f.injective.nontrivial, fun h ↦ hsum ((isSumDecomposable_congr f).mpr h),
    fun h ↦ hord ((isOrdinalSumDecomposable_congr f).mpr h), fun M hM ↦ ?_⟩
  rcases htriv _ ((OrderIso.isAutonomousModule_image_iff f.symm).mpr hM) with h | h | h
  · left; ext y; have : f.symm y ∉ f.symm '' M := h ▸ Set.notMem_empty _
    exact iff_of_false (fun hy ↦ this ⟨y, hy, rfl⟩) (Set.notMem_empty _)
  · exact Or.inr (Or.inl fun y₁ hy₁ y₂ hy₂ ↦ f.symm.injective (h ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩))
  · right; right; ext y; obtain ⟨_, hz, hzy⟩ : f.symm y ∈ f.symm '' M := h ▸ Set.mem_univ _
    exact iff_of_true (f.symm.injective hzy ▸ hz) trivial

theorem OrderIso.isModularPrime_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsModularPrime P ↔ IsModularPrime Q :=
  ⟨isModularPrime_of_orderIso e, isModularPrime_of_orderIso e.symm⟩

theorem not_isOrdinalSumDecomposable_of_isSumDecomposable {P : Type u} [PartialOrder P]
    (h : IsSumDecomposable P) : ¬ IsOrdinalSumDecomposable P := by
  obtain ⟨A, B, _, _, _, _, ⟨e⟩⟩ := isSumDecomposable_iff_exists_orderIso.mp h
  rw [isOrdinalSumDecomposable_congr e]; exact not_isOrdinalSumDecomposable_of_sum

/-- Autonomous block partition of a finite indecomposable poset by its maximal proper modules. -/
def maxProperModulePartition (P : Type*) [PartialOrder P] [Finite P] [Nontrivial P]
    (hsum : ¬ IsSumDecomposable P) (hord : ¬ IsOrdinalSumDecomposable P) :
    AutonomousBlockPartition P where
  setoid :=
    { r x y := ∃ M : Set P, IsMaximalProperModule M ∧ x ∈ M ∧ y ∈ M
      iseqv :=
        { refl x := let ⟨M, hxM, hM⟩ := exists_isMaximalProperModule_of_mem x; ⟨M, hM, hxM, hxM⟩
          symm := fun ⟨M, hM, hx, hy⟩ ↦ ⟨M, hM, hy, hx⟩
          trans := fun ⟨M₁, hM₁, hx, hy₁⟩ ⟨M₂, hM₂, hy₂, hz⟩ ↦
            ⟨M₁, hM₁, hx, eq_of_maxProperModule_overlap hsum hord hM₁ hM₂ ⟨_, hy₁, hy₂⟩ ▸ hz⟩ } }
  isModule x := by
    obtain ⟨M, hxM, hM⟩ := exists_isMaximalProperModule_of_mem x
    have hcls : {y : P | ∃ N : Set P, IsMaximalProperModule N ∧ x ∈ N ∧ y ∈ N} = M :=
      Set.ext fun y ↦ ⟨fun ⟨N, hN, hxN, hyN⟩ ↦
        eq_of_maxProperModule_overlap hsum hord hN hM ⟨x, hxN, hxM⟩ ▸ hyN,
        fun hyM ↦ ⟨M, hM, hxM, hyM⟩⟩
    change IsAutonomousModule {y : P | ∃ N : Set P, IsMaximalProperModule N ∧ x ∈ N ∧ y ∈ N}
    rw [hcls]; exact hM.1
  antisymm_compat _ _ h := by rw [h.eq]

theorem isModularPrime_blockQuotient_maxProperModulePartition (P : Type*) [PartialOrder P]
    [Finite P] [Nontrivial P] (hsum : ¬ IsSumDecomposable P)
    (hord : ¬ IsOrdinalSumDecomposable P) :
    IsModularPrime (BlockQuotient (maxProperModulePartition P hsum hord)) := by
  let B := maxProperModulePartition P hsum hord; let π := blockQuotientMk B
  have hnt : Nontrivial (BlockQuotient B) := by
    obtain ⟨x₀⟩ : Nonempty P := inferInstance
    obtain ⟨M, hx₀M, hM⟩ := exists_isMaximalProperModule_of_mem x₀
    obtain ⟨y, hyM⟩ : ∃ y : P, y ∉ M :=
      not_forall.mp fun hall ↦ hM.2.2.1 (Set.eq_univ_iff_forall.mpr hall)
    refine ⟨π x₀, π y, fun h ↦ ?_⟩
    obtain ⟨N, hN, hx₀N, hyN⟩ := blockQuotientMk_eq_iff.mp h
    exact hyM (eq_of_maxProperModule_overlap hsum hord hN hM ⟨x₀, hx₀N, hx₀M⟩ ▸ hyN)
  have hqsum : ¬ IsSumDecomposable (BlockQuotient B) := fun ⟨S, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hcl⟩ ↦ by
    obtain ⟨x₁, rfl⟩ := blockQuotientMk_surjective B q₁
    obtain ⟨x₂, rfl⟩ := blockQuotientMk_surjective B q₂
    refine hsum ⟨π ⁻¹' S, ⟨x₁, hq₁⟩, ⟨x₂, hq₂⟩, fun a ha b hb ↦ ?_⟩
    have hne : π a ≠ π b := fun h ↦ hb (show π b ∈ S from h ▸ ha)
    rw [← blockQuotientMk_le_iff_of_ne hne, ← blockQuotientMk_le_iff_of_ne hne.symm]
    exact hcl (π a) ha (π b) hb
  have hqord : ¬ IsOrdinalSumDecomposable (BlockQuotient B) :=
    fun ⟨S, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hcut⟩ ↦ by
      obtain ⟨x₁, rfl⟩ := blockQuotientMk_surjective B q₁
      obtain ⟨x₂, rfl⟩ := blockQuotientMk_surjective B q₂
      refine hord ⟨π ⁻¹' S, ⟨x₁, hq₁⟩, ⟨x₂, hq₂⟩, fun a ha b hb ↦ ?_⟩
      have hne : π a ≠ π b := fun h ↦ hb (show π b ∈ S from h ▸ ha)
      exact (blockQuotientMk_le_iff_of_ne hne).mp (hcut (π a) ha (π b) hb)
  refine ⟨hnt, hqsum, hqord, fun S hS ↦ ?_⟩
  by_cases hSe : S = ∅; · exact Or.inl hSe
  by_cases hSu : S = Set.univ; · exact Or.inr (Or.inr hSu)
  right; left; intro q₁ hq₁ q₂ hq₂; by_contra hne
  obtain ⟨x₁, rfl⟩ := blockQuotientMk_surjective B q₁
  obtain ⟨x₂, rfl⟩ := blockQuotientMk_surjective B q₂
  have hpre_mod : IsAutonomousModule (π ⁻¹' S) := fun a ha b hb z hz ↦ by
    have haz : π a ≠ π z := fun h ↦ hz (show π z ∈ S from h ▸ ha)
    have hbz : π b ≠ π z := fun h ↦ hz (show π z ∈ S from h ▸ hb)
    rw [← blockQuotientMk_le_iff_of_ne haz, ← blockQuotientMk_le_iff_of_ne hbz,
      ← blockQuotientMk_le_iff_of_ne haz.symm, ← blockQuotientMk_le_iff_of_ne hbz.symm]
    exact hS (π a) ha (π b) hb (π z) hz
  have hpre_ne : π ⁻¹' S ≠ Set.univ := fun h ↦ hSu (Set.eq_univ_iff_forall.mpr fun q ↦ by
    obtain ⟨z, rfl⟩ := blockQuotientMk_surjective B q; exact (Set.ext_iff.mp h z).mpr trivial)
  obtain ⟨M₁, hx₁M₁, hM₁⟩ := exists_isMaximalProperModule_of_mem x₁
  have hsub : M₁ ⊆ π ⁻¹' S := fun z hz ↦ by
    have hzx : π z = π x₁ := blockQuotientMk_eq_iff.mpr ⟨M₁, hM₁, hz, hx₁M₁⟩
    exact show π z ∈ S from hzx ▸ hq₁
  exact hne (blockQuotientMk_eq_iff.mpr
    ⟨M₁, hM₁, hx₁M₁, (hM₁.2.2.2 (π ⁻¹' S) hpre_mod hpre_ne hsub) ▸ hq₂⟩)

theorem natCard_blockFiber_maxProperModulePartition_lt (P : Type*) [PartialOrder P]
    [Finite P] [Nontrivial P] (hsum : ¬ IsSumDecomposable P)
    (hord : ¬ IsOrdinalSumDecomposable P)
    (q : BlockQuotient (maxProperModulePartition P hsum hord)) :
    Nat.card (BlockFiber (maxProperModulePartition P hsum hord) q) < Nat.card P := by
  classical
  have : Fintype P := Fintype.ofFinite P; let B := maxProperModulePartition P hsum hord
  obtain ⟨x, rfl⟩ := blockQuotientMk_surjective B q
  obtain ⟨M, hxM, hM⟩ := exists_isMaximalProperModule_of_mem x
  obtain ⟨y, hyM⟩ : ∃ y : P, y ∉ M :=
    not_forall.mp fun hall ↦ hM.2.2.1 (Set.eq_univ_iff_forall.mpr hall)
  have hy_not : blockQuotientMk B y ≠ blockQuotientMk B x := fun h ↦ by
    obtain ⟨N, hN, hyN, hxN⟩ := blockQuotientMk_eq_iff.mp h
    exact hyM (eq_of_maxProperModule_overlap hsum hord hN hM ⟨x, hxN, hxM⟩ ▸ hyN)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ]
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
    hy_not (Finset.mem_filter.mp (hsub (Finset.mem_univ y))).2⟩

private theorem subset_fiber_of_isAutonomousModule_prime_wreath {P : Type*} [PartialOrder P]
    {Q : Type*} [PartialOrder Q] {F : Q → Type*} [∀ q, PartialOrder (F q)]
    (hQ : IsModularPrime Q) (hF : ∀ q, Nonempty (F q)) (e : P ≃o Σₗ q : Q, F q)
    {N : Set P} (hN : IsAutonomousModule N) (hNne : N.Nonempty) (hNproper : N ≠ Set.univ) :
    ∃ q : Q, N ⊆ {x : P | (ofLex (e x)).1 = q} := by
  have : Nontrivial Q := hQ.1
  let S : Set Q := {q' : Q | ∃ x ∈ N, (ofLex (e x)).1 = q'}
  have hS_mod : IsAutonomousModule S := by
    rintro q₁ ⟨x₁, hx₁, hq₁⟩ q₂ ⟨x₂, hx₂, hq₂⟩ q₃ hq₃
    obtain ⟨v₃⟩ := hF q₃; let x₃ := e.symm (toLex ⟨q₃, v₃⟩)
    have hq₃_eq : (ofLex (e x₃)).1 = q₃ := by simp [x₃]
    have hne₁₃ : (ofLex (e x₁)).1 ≠ (ofLex (e x₃)).1 := by
      rw [hq₁, hq₃_eq]; exact fun h ↦ hq₃ (h ▸ ⟨x₁, hx₁, hq₁⟩)
    have hne₂₃ : (ofLex (e x₂)).1 ≠ (ofLex (e x₃)).1 := by
      rw [hq₂, hq₃_eq]; exact fun h ↦ hq₃ (h ▸ ⟨x₂, hx₂, hq₂⟩)
    have hNrel := hN x₁ hx₁ x₂ hx₂ x₃ (fun h ↦ hq₃ ⟨x₃, h, hq₃_eq⟩)
    rw [← e.le_iff_le, ← e.le_iff_le, ← e.le_iff_le, ← e.le_iff_le,
      sigmaLex_le_iff_le_of_ne hne₁₃, sigmaLex_le_iff_le_of_ne hne₂₃,
      sigmaLex_le_iff_le_of_ne hne₁₃.symm, sigmaLex_le_iff_le_of_ne hne₂₃.symm,
      hq₁, hq₂, hq₃_eq] at hNrel; exact hNrel
  obtain ⟨x₀, hx₀⟩ := hNne; have hq₀S : (ofLex (e x₀)).1 ∈ S := ⟨x₀, hx₀, rfl⟩
  have hS_not_univ : S ≠ Set.univ := fun hSu ↦ by
    obtain ⟨y, hyN⟩ : ∃ y : P, y ∉ N :=
      not_forall.mp fun hall ↦ hNproper (Set.eq_univ_iff_forall.mpr hall)
    let qy := (ofLex (e y)).1; obtain ⟨x, hxN, _⟩ := (hSu ▸ Set.mem_univ qy : qy ∈ S)
    have hconst : ∀ q' : Q, q' ≠ qy → (q' ≤ qy ↔ x ≤ y) ∧ (qy ≤ q' ↔ y ≤ x) := fun q' hne' ↦ by
      obtain ⟨z, hzN, hqz⟩ := (hSu ▸ Set.mem_univ q' : q' ∈ S)
      have hne_zy : (ofLex (e z)).1 ≠ (ofLex (e y)).1 := by rwa [hqz]
      have hz_rel := hN x hxN z hzN y hyN
      exact ⟨(by rw [← e.le_iff_le, sigmaLex_le_iff_le_of_ne hne_zy, hqz] :
          z ≤ y ↔ q' ≤ qy).symm.trans hz_rel.1.symm,
        (by rw [← e.le_iff_le, sigmaLex_le_iff_le_of_ne hne_zy.symm, hqz] :
          y ≤ z ↔ qy ≤ q').symm.trans hz_rel.2.symm⟩
    obtain ⟨q₀, hq₀⟩ := exists_ne qy; by_cases hxy : x ≤ y
    · exact hQ.2.2.1 ⟨{qy}ᶜ, ⟨q₀, hq₀⟩, by rw [compl_compl]; exact Set.singleton_nonempty qy,
        fun a ha b hb ↦ by rw [not_not.mp hb]; exact (hconst a ha).1.mpr hxy⟩
    · by_cases hyx : y ≤ x
      · exact hQ.2.2.1 ⟨{qy}, Set.singleton_nonempty qy, ⟨q₀, hq₀⟩, fun a ha b hb ↦ by
          rw [Set.mem_singleton_iff.mp ha]; exact (hconst b hb).2.mpr hyx⟩
      · exact hQ.2.1 ⟨{qy}, Set.singleton_nonempty qy, ⟨q₀, hq₀⟩, fun a ha b hb ↦ by
          rw [Set.mem_singleton_iff.mp ha]
          exact ⟨fun h ↦ hyx ((hconst b hb).2.mp h), fun h ↦ hxy ((hconst b hb).1.mp h)⟩⟩
  rcases hQ.2.2.2 S hS_mod with hSe | hSsub | hSu
  · exact ((Set.nonempty_of_mem hq₀S).ne_empty hSe).elim
  · exact ⟨(ofLex (e x₀)).1, fun x hxN ↦ hSsub ⟨x, hxN, rfl⟩ hq₀S⟩
  · exact (hS_not_univ hSu).elim

private theorem fiber_props_of_prime_wreath {P : Type*} [PartialOrder P]
    {Q : Type*} [PartialOrder Q] {F : Q → Type*} [∀ q, PartialOrder (F q)]
    (hQ : IsModularPrime Q) (hF : ∀ q, Nonempty (F q)) (e : P ≃o Σₗ q : Q, F q) (q : Q) :
    IsAutonomousModule {x : P | (ofLex (e x)).1 = q} ∧
      {x : P | (ofLex (e x)).1 = q}.Nonempty ∧ {x : P | (ofLex (e x)).1 = q} ≠ Set.univ := by
  have : Nontrivial Q := hQ.1
  have h2 : e '' {x : P | (ofLex (e x)).1 = q} = {p : WreathPreorder Q F | (ofLex p).1 = q} :=
    Set.ext fun p ↦ ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hp ↦ ⟨e.symm p, by simpa, by simp⟩⟩
  refine ⟨(OrderIso.isAutonomousModule_image_iff e).mp (h2.symm ▸ isAutonomousModule_wreathFiber q),
    let ⟨v⟩ := hF q; ⟨e.symm (toLex ⟨q, v⟩), by simp⟩, fun hu ↦ ?_⟩
  obtain ⟨q', hq'⟩ := exists_ne q; obtain ⟨v'⟩ := hF q'
  have hmem : e.symm (toLex ⟨q', v'⟩) ∈ {x : P | (ofLex (e x)).1 = q} := hu ▸ Set.mem_univ _
  simp only [Set.mem_ofPred_eq, OrderIso.apply_symm_apply, ofLex_toLex] at hmem; exact hq' hmem

private theorem sigma_mk_cast {α : Type*} (β : α → Type*) {i j : α} (h : i = j) (v : β i) :
    (⟨j, h ▸ v⟩ : Σ a, β a) = ⟨i, v⟩ := by subst h; rfl

private def wreathFiberOrderIso {P : Type*} [PartialOrder P]
    {Q : Type*} [PartialOrder Q] {F : Q → Type*} [∀ q, PartialOrder (F q)]
    (e : P ≃o Σₗ q : Q, F q) (q : Q) : F q ≃o {x : P // (ofLex (e x)).1 = q} where
  toFun v := ⟨e.symm (toLex ⟨q, v⟩), by simp⟩
  invFun x := x.2 ▸ (ofLex (e x.1)).2
  left_inv v := eq_of_heq (Sigma.mk.inj_iff.mp (by
    change (⟨q, (by simp : (ofLex (e (e.symm (toLex ⟨q, v⟩)))).1 = q) ▸
      (ofLex (e (e.symm (toLex ⟨q, v⟩)))).2⟩ : Σ a, F a) = ⟨q, v⟩
    rw [sigma_mk_cast F]; simp)).2
  right_inv x := Subtype.ext <| e.injective <| ofLex.injective <| by
    rw [e.apply_symm_apply, ofLex_toLex, sigma_mk_cast F x.2]
  map_rel_iff' {v₁ v₂} := by
    change e.symm (toLex ⟨q, v₁⟩) ≤ e.symm (toLex ⟨q, v₂⟩) ↔ v₁ ≤ v₂
    rw [e.symm.le_iff_le, Sigma.Lex.le_def]
    exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl q hlt).elim) fun ⟨_, hle⟩ ↦ hle,
      fun hle ↦ Or.inr ⟨rfl, hle⟩⟩

/-- **Uniqueness of prime wreath decompositions**: the modular-prime quotient is unique up to
order isomorphism and corresponding fibers are order-isomorphic. -/
theorem primeWreathDecomp_unique {P : Type u} [PartialOrder P]
    {Q₁ : Type v} {Q₂ : Type w} {F₁ : Q₁ → Type v} {F₂ : Q₂ → Type w}
    [PartialOrder Q₁] [PartialOrder Q₂] [∀ q, PartialOrder (F₁ q)] [∀ q, PartialOrder (F₂ q)]
    (hQ₁ : IsModularPrime Q₁) (hQ₂ : IsModularPrime Q₂)
    (hF₁ : ∀ q, Nonempty (F₁ q)) (hF₂ : ∀ q, Nonempty (F₂ q))
    (e₁ : P ≃o Σₗ q : Q₁, F₁ q) (e₂ : P ≃o Σₗ q : Q₂, F₂ q) :
    ∃ φ : Q₁ ≃o Q₂, ∀ q : Q₁, Nonempty (F₁ q ≃o F₂ (φ q)) := by
  classical
  have hfib_eq : ∀ {q₁ : Q₁} {q₂ : Q₂} {x : P}, (ofLex (e₁ x)).1 = q₁ → (ofLex (e₂ x)).1 = q₂ →
      {z : P | (ofLex (e₁ z)).1 = q₁} = {z : P | (ofLex (e₂ z)).1 = q₂} :=
        fun {q₁ q₂ x} hx₁ hx₂ ↦ by
    obtain ⟨hm1, hne1, hp1⟩ := fiber_props_of_prime_wreath hQ₁ hF₁ e₁ q₁
    obtain ⟨hm2, hne2, hp2⟩ := fiber_props_of_prime_wreath hQ₂ hF₂ e₂ q₂
    obtain ⟨q₂', h12⟩ := subset_fiber_of_isAutonomousModule_prime_wreath hQ₂ hF₂ e₂ hm1 hne1 hp1
    obtain ⟨q₁', h21⟩ := subset_fiber_of_isAutonomousModule_prime_wreath hQ₁ hF₁ e₁ hm2 hne2 hp2
    exact Set.Subset.antisymm (((h12 hx₁).symm.trans hx₂) ▸ h12) (((h21 hx₂).symm.trans hx₁) ▸ h21)
  let rep₁ := fun q ↦ Classical.choice (hF₁ q); let rep₂ := fun q ↦ Classical.choice (hF₂ q)
  let φ : Q₁ ≃o Q₂ :=
    { toFun := fun q₁ ↦ (ofLex (e₂ (e₁.symm (toLex ⟨q₁, rep₁ q₁⟩)))).1
      invFun := fun q₂ ↦ (ofLex (e₁ (e₂.symm (toLex ⟨q₂, rep₂ q₂⟩)))).1
      left_inv := fun q₁ ↦ by
        dsimp only; let x := e₁.symm (toLex ⟨q₁, rep₁ q₁⟩); let q₂ := (ofLex (e₂ x)).1
        have heq := hfib_eq (by simp [x] : (ofLex (e₁ x)).1 = q₁) (rfl : (ofLex (e₂ x)).1 = q₂)
        exact show e₂.symm (toLex ⟨q₂, rep₂ q₂⟩) ∈ {z : P | (ofLex (e₁ z)).1 = q₁} by
          rw [heq]; simp [q₂]
      right_inv := fun q₂ ↦ by
        dsimp only; let y := e₂.symm (toLex ⟨q₂, rep₂ q₂⟩); let q₁ := (ofLex (e₁ y)).1
        have heq := hfib_eq (rfl : (ofLex (e₁ y)).1 = q₁) (by simp [y] : (ofLex (e₂ y)).1 = q₂)
        exact show e₁.symm (toLex ⟨q₁, rep₁ q₁⟩) ∈ {z : P | (ofLex (e₂ z)).1 = q₂} by
          rw [← heq]; simp [q₁]
      map_rel_iff' := fun {a b} ↦ by
        by_cases hab : a = b
        · subst hab; simp
        · let xa := e₁.symm (toLex ⟨a, rep₁ a⟩); let xb := e₁.symm (toLex ⟨b, rep₁ b⟩)
          have hxa : (ofLex (e₁ xa)).1 = a := by simp [xa]
          have hxb : (ofLex (e₁ xb)).1 = b := by simp [xb]
          have hne₂ : (ofLex (e₂ xa)).1 ≠ (ofLex (e₂ xb)).1 := fun h ↦ hab (hxb.symm.trans
            (show xb ∈ {z : P | (ofLex (e₁ z)).1 = a} from (hfib_eq hxa rfl).symm ▸ h.symm)).symm
          have hne₁ : (ofLex (e₁ xa)).1 ≠ (ofLex (e₁ xb)).1 := by rwa [hxa, hxb]
          change (ofLex (e₂ xa)).1 ≤ (ofLex (e₂ xb)).1 ↔ a ≤ b
          rw [← sigmaLex_le_iff_le_of_ne hne₂, e₂.le_iff_le, ← e₁.le_iff_le,
            sigmaLex_le_iff_le_of_ne hne₁, hxa, hxb] }
  refine ⟨φ, fun q ↦ ⟨?_⟩⟩
  have hfib := hfib_eq (by simp : (ofLex (e₁ (e₁.symm (toLex ⟨q, rep₁ q⟩)))).1 = q)
    (rfl : (ofLex (e₂ (e₁.symm (toLex ⟨q, rep₁ q⟩)))).1 = φ q)
  exact (wreathFiberOrderIso e₁ q).trans
    ((Set.orderIsoOfEq _ _ hfib).trans (wreathFiberOrderIso e₂ (φ q)).symm)

/-- The three mutually exclusive root types in Gallai's modular decomposition theorem. -/
inductive GallaiModularType
  | parallel | series | prime
  deriving DecidableEq

/-- Root type classifier of a partial order in Gallai's modular decomposition. -/
noncomputable def gallaiModularType (P : Type*) [PartialOrder P] : GallaiModularType := by
  classical exact if IsSumDecomposable P then .parallel
    else if IsOrdinalSumDecomposable P then .series else .prime

@[simp] theorem gallaiModularType_eq_parallel_iff {P : Type*} [PartialOrder P] :
    gallaiModularType P = .parallel ↔ IsSumDecomposable P := by
  classical unfold gallaiModularType; split_ifs <;> simp_all

@[simp] theorem gallaiModularType_eq_series_iff {P : Type*} [PartialOrder P] :
    gallaiModularType P = .series ↔ ¬ IsSumDecomposable P ∧ IsOrdinalSumDecomposable P := by
  classical unfold gallaiModularType; split_ifs <;> simp_all

@[simp] theorem gallaiModularType_eq_prime_iff {P : Type*} [PartialOrder P] :
    gallaiModularType P = .prime ↔ ¬ IsSumDecomposable P ∧ ¬ IsOrdinalSumDecomposable P := by
  classical unfold gallaiModularType; split_ifs <;> simp_all

/-- **Gallai's Modular Decomposition Theorem** for finite nontrivial partial orders. -/
theorem blockPreorder_gallaiModular_quotient (P : Type u) [PartialOrder P] [Finite P]
    [Nontrivial P] :
    (IsSumDecomposable P ∧ ¬ IsOrdinalSumDecomposable P ∧ Nontrivial (CompComponent P) ∧
        (∀ c : CompComponent P, Nonempty (CompFiber P c) ∧ ¬ IsSumDecomposable (CompFiber P c) ∧
          Nat.card (CompFiber P c) < Nat.card P) ∧
        Nonempty (P ≃o Σ c : CompComponent P, CompFiber P c) ∧
        Nonempty (P ≃o WreathPreorder (AntichainPoset (CompComponent P))
          (fun c ↦ CompFiber P c.toDiscrete))) ∨
    (IsOrdinalSumDecomposable P ∧ ¬ IsSumDecomposable P ∧
        ∃ (m : ℕ) (F : Fin m → Type u) (_ : ∀ i, PartialOrder (F i)), 2 ≤ m ∧
          (∀ i, Nonempty (F i) ∧ ¬ IsOrdinalSumDecomposable (F i) ∧ Nat.card (F i) < Nat.card P) ∧
          Nonempty (P ≃o Σₗ i : Fin m, F i)) ∨
    (¬ IsSumDecomposable P ∧ ¬ IsOrdinalSumDecomposable P ∧
        ∃ (Q : Type u) (_ : PartialOrder Q) (F : Q → Type u) (_ : ∀ q, PartialOrder (F q)),
          IsModularPrime Q ∧ (∀ q, Nonempty (F q) ∧ Nat.card (F q) < Nat.card P) ∧
          Nonempty (P ≃o WreathPreorder Q F)) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  by_cases hsum : IsSumDecomposable P
  · left; obtain ⟨x₀, y₀, hnc⟩ := isSumDecomposable_iff_exists_not_compConnected.mp hsum
    have hnt : Nontrivial (CompComponent P) :=
      ⟨compComponentMk P x₀, compComponentMk P y₀, fun h ↦ hnc (compComponentMk_eq_iff.mp h)⟩
    refine ⟨hsum, not_isOrdinalSumDecomposable_of_isSumDecomposable hsum, hnt,
      fun c ↦ ⟨nonempty_compFiber P c, not_isSumDecomposable_compFiber P c, ?_⟩,
      ⟨compComponentOrderIso P⟩,
      ⟨(compComponentOrderIso P).trans (wreathPreorderAntichainOrderIso (CompFiber P)).symm⟩⟩
    obtain ⟨c', hc'⟩ := exists_ne c; obtain ⟨⟨z, hz⟩⟩ := nonempty_compFiber P c'
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rw [← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
      hc' (hz.symm.trans (Finset.mem_filter.mp (hsub (Finset.mem_univ z))).2)⟩
  · by_cases hord : IsOrdinalSumDecomposable P
    · right; left; refine ⟨hord, hsum, ?_⟩
      obtain ⟨m, F, hPO, hF, ⟨e⟩⟩ := exists_ordinalSumDecomp_finite P
      have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m
        · obtain ⟨x⟩ : Nonempty P := inferInstance; exact (ofLex (e x)).1.elim0
        · have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
          have h0 : (@default (Fin (0 + 1)) Unique.instInhabited) = 0 := Subsingleton.elim _ _
          exact ((hF 0).2 (h0 ▸ (isOrdinalSumDecomposable_congr
            (e.trans (OrderIso.uniqueSigmaLex F))).mp hord)).elim
        · exact Nat.le_add_left 2 m
      refine ⟨m, F, hPO, hm2, fun i ↦ ⟨(hF i).1, (hF i).2, ?_⟩, ⟨e⟩⟩
      have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
      obtain ⟨j, hj⟩ := exists_ne i; obtain ⟨v⟩ := (hF j).1
      rw [Nat.card_congr (wreathFiberOrderIso e i).toEquiv, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ]
      exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
        have hmem := (Finset.mem_filter.mp (hsub (Finset.mem_univ (e.symm (toLex ⟨j, v⟩))))).2
        simp only [OrderIso.apply_symm_apply, ofLex_toLex] at hmem; exact hj hmem⟩
    · right; right; let B := maxProperModulePartition P hsum hord
      exact ⟨hsum, hord, BlockQuotient B, inferInstance, BlockFiber B, fun _ ↦ inferInstance,
        isModularPrime_blockQuotient_maxProperModulePartition P hsum hord,
        fun q ↦ ⟨nonempty_blockFiber B q,
          natCard_blockFiber_maxProperModulePartition_lt P hsum hord q⟩,
        ⟨blockPreorderWreathInflationOrderIso B⟩⟩

end GallaiModularDecomposition

section NFreeAndWitnesses

private theorem exists_minimal_le_univ {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    ∃ m : P, Minimal (fun _ : P ↦ True) m ∧ m ≤ x := by
  have : WellFoundedLT P := Finite.to_wellFoundedLT
  obtain ⟨m, hm, hmin⟩ := WellFounded.has_min wellFounded_lt {y : P | y ≤ x} ⟨x, le_rfl⟩
  exact ⟨m, ⟨trivial, fun y _ hym ↦
    le_of_eq (eq_of_le_of_not_lt hym (hmin y (hym.trans hm))).symm⟩, hm⟩

private def nPosetEmbeddingOfFour {P : Type*} [PartialOrder P] {a b c d : P}
    (hac : a < c) (hbc : b < c) (hbd : b < d) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (had : ¬ a ≤ d) (hda : ¬ d ≤ a) (hcd : ¬ c ≤ d) (hdc : ¬ d ≤ c) : NPoset ↪o P where
  toFun x := match x.val with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
  inj' := fun ⟨i⟩ ⟨j⟩ h ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only at h <;>
      first | rfl | exact (hab (h ▸ le_rfl)).elim | exact (hac.ne h).elim |
        exact (hac.ne h.symm).elim | exact (hbc.ne h).elim | exact (hbc.ne h.symm).elim |
        exact (hbd.ne h).elim | exact (hbd.ne h.symm).elim |
        exact (had (h ▸ le_rfl)).elim | exact (hcd (h ▸ le_rfl)).elim
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨i⟩; rcases y with ⟨j⟩
    change (match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d) ≤
      (match j with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d) ↔ NPoset.of i ≤ .of j
    fin_cases i <;> fin_cases j <;> simp [NPoset.le_iff, hac.le, hbc.le, hbd.le, hac.not_ge,
      hbc.not_ge, hbd.not_ge, hab, hba, had, hda, hcd, hdc]

private theorem exists_edge_across_of_eqvGen {α : Type*} {r : α → α → Prop} {p : α → Prop}
    {u v : α} (h : Relation.EqvGen r u v) (hu : p u) (hnv : ¬ p v) :
    ∃ x y : α, p x ∧ ¬ p y ∧ (r x y ∨ r y x) := by
  induction h generalizing p with
  | rel x y hxy => exact ⟨x, y, hu, hnv, Or.inl hxy⟩
  | refl _ => exact (hnv hu).elim
  | symm _ _ _ ih =>
    obtain ⟨x, y, hx, hy, hxy⟩ := ih (p := fun w ↦ ¬ p w) hnv (not_not.mpr hu)
    exact ⟨y, x, not_not.mp hy, hx, hxy.symm⟩
  | trans _ w _ _ _ ih₁ ih₂ => by_cases hpw : p w <;> [exact ih₂ hpw hnv; exact ih₁ hu hpw]

private theorem eqvGen_commonUpper_of_compConnected {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (h : CompConnected P x y) :
    ∀ {m₁ m₂ : P} (hm₁ : Minimal (fun _ : P ↦ True) m₁) (hm₂ : Minimal (fun _ : P ↦ True) m₂),
      m₁ ≤ x → m₂ ≤ y →
      Relation.EqvGen (fun a b : {m : P // Minimal (fun _ : P ↦ True) m} ↦
        ∃ z : P, a.1 ≤ z ∧ b.1 ≤ z) ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ := by
  induction h with
  | rel u v huv =>
    intro _ _ _ _ h₁ h₂
    exact huv.elim (fun h ↦ Relation.EqvGen.rel _ _ ⟨v, h₁.trans h, h₂⟩)
      (fun h ↦ Relation.EqvGen.rel _ _ ⟨u, h₁, h₂.trans h⟩)
  | refl u => intro _ _ _ _ h₁ h₂; exact Relation.EqvGen.rel _ _ ⟨u, h₁, h₂⟩
  | symm _ _ _ ih => intro _ _ hm₁ hm₂ h₁ h₂; exact Relation.EqvGen.symm _ _ (ih hm₂ hm₁ h₂ h₁)
  | trans _ w _ _ _ ih₁ ih₂ =>
    intro _ _ hm₁ hm₂ h₁ h₂; obtain ⟨mw, hmw, hmww⟩ := exists_minimal_le_univ w
    exact Relation.EqvGen.trans _ ⟨mw, hmw⟩ _ (ih₁ hm₁ hmw h₁ hmww) (ih₂ hmw hm₂ hmww h₂)

private theorem isOrdinalSumDecomposable_of_isNFree_not_isSumDecomposable {P : Type*}
    [PartialOrder P] [Finite P] [Nontrivial P] (hN : IsNFree P) (hconn : ¬ IsSumDecomposable P) :
    IsOrdinalSumDecomposable P := by
  let M : Set P := {m : P | Minimal (fun _ : P ↦ True) m}
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne P; obtain ⟨m₀, hm₀M, _⟩ := exists_minimal_le_univ x₀
  by_cases hsub : M.Subsingleton
  · refine ⟨{m₀}, Set.singleton_nonempty m₀, ?_, fun a ha b _ ↦ ?_⟩
    · by_cases hx : x₀ = m₀
      exacts [⟨y₀, fun hy ↦ hxy₀ (hx.trans (Set.mem_singleton_iff.mp hy).symm)⟩, ⟨x₀, hx⟩]
    · rw [Set.mem_singleton_iff.mp ha]
      obtain ⟨mb, hmbM, hmbb⟩ := exists_minimal_le_univ b; exact (hsub hm₀M hmbM).trans_le hmbb
  · rw [Set.not_subsingleton_iff] at hsub; obtain ⟨m_a, hm_aM, m_b, hm_bM, hne_mab⟩ := hsub
    let T : Set P := {y : P | ∀ m ∈ M, m < y}
    have hT_ne : T.Nonempty := by
      classical
      have : Fintype P := Fintype.ofFinite P
      obtain ⟨y, -, hyMax⟩ := Finset.exists_max_image (Finset.univ : Finset P)
        (fun z ↦ {m ∈ M | m ≤ z}.ncard) ⟨m₀, Finset.mem_univ m₀⟩
      have hall_le : ∀ m ∈ M, m ≤ y := fun m_goal hm_goal ↦ by_contra fun hnot ↦ by
        obtain ⟨my, hmyM, hmy_le⟩ := exists_minimal_le_univ y
        have hrel := eqvGen_commonUpper_of_compConnected
          ((not_isSumDecomposable_iff_forall_compConnected.mp hconn) y m_goal)
          hmyM hm_goal hmy_le le_rfl
        obtain ⟨⟨m₁, hm₁M⟩, ⟨m₂, hm₂M⟩, hm₁y, hm₂ny, hstep⟩ :=
          exists_edge_across_of_eqvGen (p := fun m : ↥M ↦ m.1 ≤ y) hrel hmy_le hnot
        have ⟨z, hm₁z, hm₂z⟩ : ∃ z : P, m₁ ≤ z ∧ m₂ ≤ z :=
          hstep.elim id fun ⟨z, h₂, h₁⟩ ↦ ⟨z, h₁, h₂⟩
        have hm₁₂ : m₁ ≠ m₂ := fun h ↦ hm₂ny (h ▸ hm₁y)
        have hlt_max : ∀ {w : P}, {m ∈ M | m ≤ y} ⊂ {m ∈ M | m ≤ w} → False := fun hss ↦
          (Set.ncard_lt_ncard hss (Set.toFinite _)).not_ge (hyMax _ (Finset.mem_univ _))
        have hyz : ¬ y ≤ z := fun h ↦ hlt_max
          ⟨fun m ⟨hmM, hml⟩ ↦ ⟨hmM, hml.trans h⟩, fun hsub' ↦ hm₂ny (hsub' ⟨hm₂M, hm₂z⟩).2⟩
        have hm₁y_lt : m₁ < y := lt_of_le_of_ne hm₁y fun h ↦ by
          subst h; exact hlt_max ⟨fun m ⟨hmM, hml⟩ ↦ ⟨hmM, hml.trans hm₁z⟩, fun hsub' ↦
            hm₁₂ (le_antisymm (hm₁M.2 trivial (hsub' ⟨hm₂M, hm₂z⟩).2) (hsub' ⟨hm₂M, hm₂z⟩).2)⟩
        have hm₂z_lt : m₂ < z := lt_of_le_of_ne hm₂z fun h ↦ by
          subst h; exact hm₁₂ (le_antisymm hm₁z (hm₂M.2 trivial hm₁z))
        have hm₁z_lt : m₁ < z := lt_of_le_of_ne hm₁z fun h ↦ by
          subst h; exact hm₁₂.symm (le_antisymm hm₂z (hm₁M.2 trivial hm₂z))
        have hm₂m₁ : ¬ m₂ ≤ m₁ := fun h ↦ hm₁₂.symm (le_antisymm h (hm₁M.2 trivial h))
        have hm₁m₂ : ¬ m₁ ≤ m₂ := fun h ↦ hm₁₂ (le_antisymm h (hm₂M.2 trivial h))
        exact hN.false (nPosetEmbeddingOfFour hm₂z_lt hm₁z_lt hm₁y_lt hm₂m₁ hm₁m₂ hm₂ny
          (fun h ↦ hm₁m₂ (hm₁y.trans h)) (fun h ↦ hm₂ny (hm₂z.trans h)) hyz)
      refine ⟨y, fun m hmM ↦ lt_of_le_of_ne (hall_le m hmM) fun hmy ↦ hne_mab ?_⟩
      subst hmy; exact (le_antisymm (hall_le m_a hm_aM) (hmM.2 trivial (hall_le m_a hm_aM))).trans
        (le_antisymm (hall_le m_b hm_bM) (hmM.2 trivial (hall_le m_b hm_bM))).symm
    refine ⟨Tᶜ, ⟨m₀, fun hm₀T ↦ (hm₀T m₀ hm₀M).false⟩, by rwa [compl_compl], fun a ha b hb ↦ ?_⟩
    have hbT : b ∈ T := not_not.mp hb; by_contra hnab
    obtain ⟨m₂, hm₂M, hnm₂a⟩ : ∃ m ∈ M, ¬ m < a := by have : ¬ ∀ m ∈ M, m < a := ha; simpa
    obtain ⟨m₁, hm₁M, hm₁a⟩ := exists_minimal_le_univ a
    have hm₁a_lt : m₁ < a := lt_of_le_of_ne hm₁a fun h ↦ hnab (h ▸ (hbT m₁ hm₁M).le)
    have hm₁₂ : m₁ ≠ m₂ := fun h ↦ hnm₂a (h ▸ hm₁a_lt)
    have hm₂m₁ : ¬ m₂ ≤ m₁ := fun h ↦ hm₁₂.symm (le_antisymm h (hm₁M.2 trivial h))
    have hm₁m₂ : ¬ m₁ ≤ m₂ := fun h ↦ hm₁₂ (le_antisymm h (hm₂M.2 trivial h))
    exact hN.false (nPosetEmbeddingOfFour (hbT m₂ hm₂M) (hbT m₁ hm₁M) hm₁a_lt hm₂m₁ hm₁m₂
      (fun h ↦ hnm₂a (lt_of_le_of_ne h fun heq ↦ by subst heq; exact hm₁m₂ hm₁a))
      (fun h ↦ hm₁m₂ (hm₁a.trans h)) (fun h ↦ hnm₂a ((hbT m₂ hm₂M).trans_le h)) hnab)

/-- Every finite modular-prime poset contains an embedded copy of `PaperLib.Order.NPoset`
(`¬ IsNFree`). -/
theorem isModularPrime_not_isNFree {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsModularPrime P) : ¬ IsNFree P := fun hN ↦
  have : Nontrivial P := hP.1
  hP.2.2.1 (isOrdinalSumDecomposable_of_isNFree_not_isSumDecomposable hN hP.2.1)

/-- Concrete positive witness: `PaperLib.Order.NPoset` is modular-prime. -/
theorem isModularPrime_nPoset : IsModularPrime NPoset := by
  refine ⟨inferInstance, not_isSumDecomposable_nPoset, not_isOrdinalSumDecomposable_nPoset,
    fun M hM ↦ ?_⟩
  classical
  let F : Finset NPoset := (Set.toFinite M).toFinset
  have hFM : (F : Set NPoset) = M := Set.Finite.coe_toFinset _
  have hfin : ∀ A : Finset NPoset, (∀ a ∈ A, ∀ b ∈ A, ∀ x ∉ A,
      (a ≤ x ↔ b ≤ x) ∧ (x ≤ a ↔ x ≤ b)) → A = ∅ ∨ A.card ≤ 1 ∨ A = Finset.univ := by decide
  rcases hfin F (fun a ha b hb x hx ↦ hM a (hFM ▸ ha) b (hFM ▸ hb) x (hFM ▸ hx)) with h | h | h
  · left; rw [← hFM, h, Finset.coe_empty]
  · right; left; rw [← hFM]; exact Finset.card_le_one.mp h
  · right; right; rw [← hFM, h, Finset.coe_univ]

/-- **Characterization of finite $N$-free posets via Gallai quotients**: a finite poset is
$N$-free iff no autonomous block quotient of any induced subposet is modular-prime. -/
theorem isNFree_iff_no_prime_gallai_factor {P : Type*} [PartialOrder P] [Finite P] :
    IsNFree P ↔
      ∀ (S : Set P) (B : AutonomousBlockPartition S), ¬ IsModularPrime (BlockQuotient B) := by
  constructor
  · intro hN S B hprime
    have : Finite (BlockQuotient B) :=
      Finite.of_injective (blockQuotientEmb B) (blockQuotientEmb B).injective
    have hNS : IsNFree S := hN.of_orderEmbedding (OrderEmbedding.subtype (· ∈ S))
    exact isModularPrime_not_isNFree hprime (hNS.of_orderEmbedding (blockQuotientEmb B))
  · intro hno; refine ⟨fun f ↦ ?_⟩
    let S : Set P := Set.range f
    let eS : NPoset ≃o S :=
      { toFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩, invFun := fun y ↦ Classical.choose y.2
        left_inv := fun x ↦ f.injective (Classical.choose_spec (⟨x, rfl⟩ : ∃ x', f x' = f x))
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2)
        map_rel_iff' := fun {_ _} ↦ f.map_rel_iff }
    let B : AutonomousBlockPartition S :=
      { setoid := ⟨Eq, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
        isModule := fun _ _ ha _ hb _ _ ↦ by rw [← ha, hb]; exact ⟨Iff.rfl, Iff.rfl⟩
        antisymm_compat := fun _ _ h ↦ h.eq }
    let eB : S ≃o BlockQuotient B :=
      { toFun := blockQuotientMk B, invFun := fun q ↦ Quotient.liftOn q id fun _ _ h ↦ h
        left_inv := fun _ ↦ rfl, right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
        map_rel_iff' {a b} := (blockQuotientMk_le_iff (B := B) (x := a) (y := b)).trans
          ⟨fun h ↦ h.elim le_of_eq id, Or.inr⟩ }
    exact hno S B ((OrderIso.isModularPrime_iff (eS.trans eB)).mp isModularPrime_nPoset)

theorem finThree_series_not_modularPrime :
    IsOrdinalSumDecomposable (Fin 3) ∧ ¬ IsModularPrime (Fin 3) :=
  have hord : IsOrdinalSumDecomposable (Fin 3) := ⟨{0}, Set.singleton_nonempty 0, ⟨1, by decide⟩,
    fun a ha b _ ↦ by rw [Set.mem_singleton_iff.mp ha]; exact Fin.zero_le b⟩
  ⟨hord, fun h ↦ h.2.2.1 hord⟩

theorem antichainFinThree_parallel_not_modularPrime :
    IsSumDecomposable (AntichainPoset (Fin 3)) ∧ ¬ IsModularPrime (AntichainPoset (Fin 3)) :=
  ⟨AntichainPoset.isSumDecomposable, fun h ↦ h.2.1 AntichainPoset.isSumDecomposable⟩

/-- Concrete nontrivial proper `IsAutonomousModule` witness `{0, 1}` inside `Fin 3`. -/
theorem finThree_autonomousModule_witness :
    IsAutonomousModule ({(0 : Fin 3), 1} : Set (Fin 3)) ∧
      ({(0 : Fin 3), 1} : Set (Fin 3)).Nontrivial ∧
      ({(0 : Fin 3), 1} : Set (Fin 3)) ≠ Set.univ := by
  refine ⟨fun a ha b hb x hx ↦ ?_, ⟨0, by simp, 1, by simp, by decide⟩, fun h ↦ ?_⟩
  · fin_cases x <;> fin_cases a <;> fin_cases b <;> revert ha hb hx <;> decide
  · exact absurd ((Set.ext_iff.mp h 2).mpr trivial) (by simp)

/-- Concrete witness exercising all three `GallaiModularType` constructors. -/
theorem gallaiModularType_witnesses :
    gallaiModularType (AntichainPoset (Fin 3)) = .parallel ∧
      gallaiModularType (Fin 3) = .series ∧ gallaiModularType NPoset = .prime :=
  ⟨gallaiModularType_eq_parallel_iff.mpr AntichainPoset.isSumDecomposable,
   gallaiModularType_eq_series_iff.mpr
     ⟨fun h ↦ not_isOrdinalSumDecomposable_of_isSumDecomposable h
        finThree_series_not_modularPrime.1, finThree_series_not_modularPrime.1⟩,
   gallaiModularType_eq_prime_iff.mpr ⟨isModularPrime_nPoset.2.1, isModularPrime_nPoset.2.2.1⟩⟩

/-- Wrapper type carrying the 2-point indiscrete preorder on `Bool`. -/
@[ext] structure IndiscreteBool : Type where
  /-- Underlying Boolean label. -/
  val : Bool
  deriving DecidableEq

instance IndiscreteBool.instPreorder : Preorder IndiscreteBool where
  le _ _ := True; le_refl _ := trivial; le_trans _ _ _ _ _ := trivial

@[simp] theorem indiscreteBool_le (x y : IndiscreteBool) : x ≤ y := trivial

/-- Concrete non-poset preorder witness on `IndiscreteBool`. -/
theorem indiscreteBool_antisymmetrization_witness :
    Nontrivial IndiscreteBool ∧ (∀ x y : IndiscreteBool, preorderLawvereDist x y = 0) ∧
      IsCauchyCoreRetraction (antisymmetrizationIdempotent IndiscreteBool) ∧
      ¬ IsSeparated (preorderLawvereDist (α := IndiscreteBool)) ∧
      IsSeparated (preorderLawvereDist (α := Antisymmetrization IndiscreteBool (· ≤ ·))) ∧
      Nonempty (Antisymmetrization IndiscreteBool (· ≤ ·) ≃o PUnit.{1}) :=
  ⟨⟨⟨false⟩, ⟨true⟩, by decide⟩, fun _ _ ↦ preorderLawvereDist_of_le trivial,
    antisymmetrizationIdempotent_isCauchyCoreRetraction IndiscreteBool, fun hsep ↦
      Bool.false_ne_true (congrArg IndiscreteBool.val (hsep.eq_of_eq_zero
        (preorderLawvereDist_of_le trivial) (preorderLawvereDist_of_le trivial))),
    lawverePreorder_isSeparated_of_partialOrder,
    ⟨{ toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ toAntisymmetrization (· ≤ ·) ⟨false⟩
       left_inv := fun q ↦ Antisymmetrization.induction_on (· ≤ ·) q fun _ ↦
         (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mpr ⟨trivial, trivial⟩
       right_inv := fun _ ↦ rfl
       map_rel_iff' := fun {q₁ q₂} ↦ Antisymmetrization.induction_on (· ≤ ·) q₁ fun _ ↦
         Antisymmetrization.induction_on (· ≤ ·) q₂ fun _ ↦
           iff_of_true le_rfl (toAntisymmetrization_le_toAntisymmetrization_iff.mpr trivial) }⟩⟩

end NFreeAndWitnesses

end Order.KatonaLawvereGreene
