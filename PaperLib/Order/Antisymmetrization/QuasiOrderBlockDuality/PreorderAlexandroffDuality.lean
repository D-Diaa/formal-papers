module

public import PaperLib.Combinatorics.Digraph.TransitiveReduction
public import PaperLib.Order.Category.PosetColimit
public import PaperLib.Topology.TopologicalSpace.Basic.KuratowskiSpecialization.KuratowskiAlexandroffSobriety
public import PaperLib.Topology.LawvereMetric.Defs

import PaperLib.Order.Antisymmetrization.PosetReflectionCondensation.PreorderReflectionCondensation
import Mathlib.CategoryTheory.ConcreteCategory.Elementwise
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.NatIso
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Category.PartOrd
import Mathlib.Order.Category.Preord
import Mathlib.Order.Cover
import Mathlib.Tactic.FinCases
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Specialization

/-!
# Preorder Antisymmetrization, Alexandroff Duality, Lawvere Condensation, and Reduction Uniqueness

Develops four facets of block-quotient duality for preorders, Alexandroff-discrete spaces,
Lawvere metric spaces, and finite directed acyclic condensations under standard Lean axioms:

1. **Poset reflection & preservation**: `antisymmetrization_leftAdjoint_posetReflect` (adjunction
   `preordToPartOrd ⊣ forget₂`, colimits, counit iso, universal factorization, product/dual isos,
   and `PreservesLimitsOfShape (Discrete ι)`).
2. **Alexandroff duality & `T₀`-quotient**: `AlexandrovTop`, `T0AlexandrovTop`, equivalences with
   `Preord`/`PartOrd`, `alexandroffPreorder_topologicalEquiv_upSets`, `SeparationQuotient`
   homeomorphism, and witnesses (`sierpinski_bool_witness`, `fin2Indiscrete_collapse_witness`,
   `not_alexandrovDiscrete_real_witness`).
3. **Lawvere condensation**: `{0, ⊤}`-valued `preorderLawvereDist`, `LawvereCondensation` with
   separated `condensationDist` and universal factorization, and `OrderIso` to `Antisymmetrization`.
4. **Transitive reduction uniqueness**: `preorderInterval_transitiveReduction_uniqueness` (Hasse
   cover uniqueness, `D.condensation` acyclicity, unique reduction and minimum-arc-count
   uniqueness) plus `Fin 3`, 4-element block preorder, and `ℚ` witnesses.

## Main declarations

- **Poset reflection**: `Order.PreorderRollerMacNeille.antisymQuotHom`,
  `antisymmetrizationPiOrderIso`, `antisymmetrizationProdOrderIso`,
  `antisymmetrizationDualOrderIso`, `preservesLimitsOfShape_discrete_preordToPartOrd`,
  `not_preservesLimitsOfShape_walkingCospan_preordToPartOrd`,
  `antisymmetrization_leftAdjoint_posetReflect`.
- **Alexandroff duality**: `AlexandrovTop`, `T0AlexandrovTop`, `preordEquivAlexandrovTop`,
  `partOrdEquivT0AlexandrovTop`, `separationQuotientWithUpperSetHomeomorph`,
  `alexandroffPreorder_topologicalEquiv_upSets`, `sierpinski_bool_witness`,
  `fin2Indiscrete_collapse_witness`, `not_alexandrovDiscrete_real_witness`.
- **Lawvere condensation**: `preorderLawvereDist`, `LawvereCondensation`, `condensationDist`,
  `lawvereCondensation_universal_factorization`, `lawvereCondensationPreorderOrderIso`.
- **Reduction uniqueness**: `isAcyclic_condensation_via_antisymReachOrderIsoSCC`,
  `finite_condensation_unique_transitiveReduction_and_minArcs`,
  `preorderInterval_transitiveReduction_uniqueness`,
  `fin4BlockPreorder_transitiveReduction_witness`,
  `completeFin3_cyclic_nonunique_transitiveReduction_witness`,
  `rat_nonIntervalFinite_no_transitiveReduction_witness`.
-/

public section

universe u v w

namespace Order.PreorderRollerMacNeille

open CategoryTheory Limits Order.AntisymCompareBetween Topology Finset
open scoped ENNReal

/-! ### 1. Poset Reflection, Universal Factorization, and Product/Colimit Preservation -/

section PosetReflection

/-- Canonical monotone quotient map from a preorder `P` to `Antisymmetrization P (· ≤ ·)`. -/
@[expose] def antisymQuotHom (P : Type*) [Preorder P] : P →o Antisymmetrization P (· ≤ ·) where
  toFun := toAntisymmetrization (· ≤ ·)
  monotone' := toAntisymmetrization_mono

lemma antisymQuotHom_def (P : Type*) [Preorder P] :
    antisymQuotHom P = ⟨toAntisymmetrization (· ≤ ·), toAntisymmetrization_mono⟩ := rfl

@[simp] theorem antisymQuotHom_apply {P : Type*} [Preorder P] (a : P) :
    antisymQuotHom P a = toAntisymmetrization (· ≤ ·) a := rfl

/-- Indexed-product order isomorphism
`Antisymmetrization (∀ i, P i) (· ≤ ·) ≃o ∀ i, Antisymmetrization (P i) (· ≤ ·)`. -/
@[expose] noncomputable def antisymmetrizationPiOrderIso {ι : Type w} (P : ι → Type u)
    [∀ i, Preorder (P i)] :
    Antisymmetrization (∀ i, P i) (· ≤ ·) ≃o ∀ i, Antisymmetrization (P i) (· ≤ ·) where
  toFun := Quotient.lift (fun x i ↦ toAntisymmetrization (· ≤ ·) (x i)) fun x y h ↦
    funext fun i ↦ (toAntisymmetrization_eq (· ≤ ·) (x i) (y i)).mpr ⟨h.1 i, h.2 i⟩
  invFun q := toAntisymmetrization (· ≤ ·) fun i ↦ ofAntisymmetrization (· ≤ ·) (q i)
  left_inv q := Quotient.inductionOn' q fun x ↦ (toAntisymmetrization_eq (· ≤ ·) _ x).mpr
    ⟨fun i ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp
        (toAntisymmetrization_ofAntisymmetrization (· ≤ ·)
          (toAntisymmetrization (· ≤ ·) (x i))).le,
     fun i ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp
        (toAntisymmetrization_ofAntisymmetrization (· ≤ ·)
          (toAntisymmetrization (· ≤ ·) (x i))).ge⟩
  right_inv q := funext fun i ↦ toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (q i)
  map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ Iff.rfl

@[simp] theorem antisymmetrizationPiOrderIso_apply_mk {ι : Type w} (P : ι → Type u)
    [∀ i, Preorder (P i)] (x : ∀ i, P i) :
    antisymmetrizationPiOrderIso P (toAntisymmetrization (· ≤ ·) x) =
      fun i ↦ toAntisymmetrization (· ≤ ·) (x i) := rfl

@[simp] theorem antisymmetrizationPiOrderIso_symm_apply {ι : Type w} (P : ι → Type u)
    [∀ i, Preorder (P i)] (q : ∀ i, Antisymmetrization (P i) (· ≤ ·)) :
    (antisymmetrizationPiOrderIso P).symm q =
      toAntisymmetrization (· ≤ ·) (fun i ↦ ofAntisymmetrization (· ≤ ·) (q i)) := rfl

/-- Binary-product order isomorphism for antisymmetrization. -/
@[expose] def antisymmetrizationProdOrderIso (P₁ : Type u) (P₂ : Type v)
    [Preorder P₁] [Preorder P₂] :
    Antisymmetrization (P₁ × P₂) (· ≤ ·) ≃o
      Antisymmetrization P₁ (· ≤ ·) × Antisymmetrization P₂ (· ≤ ·) :=
  Antisymmetrization.prodEquiv P₁ P₂

@[simp] theorem antisymmetrizationProdOrderIso_apply_mk {P₁ : Type u} {P₂ : Type v}
    [Preorder P₁] [Preorder P₂] (a : P₁) (b : P₂) :
    antisymmetrizationProdOrderIso P₁ P₂ (toAntisymmetrization (· ≤ ·) (a, b)) =
      (toAntisymmetrization (· ≤ ·) a, toAntisymmetrization (· ≤ ·) b) := rfl

/-- Order-dual commutation isomorphism for antisymmetrization. -/
@[expose] def antisymmetrizationDualOrderIso (P : Type u) [Preorder P] :
    (Antisymmetrization P (· ≤ ·))ᵒᵈ ≃o Antisymmetrization Pᵒᵈ (· ≤ ·) :=
  OrderIso.dualAntisymmetrization P

/-- Canonical product fan for an indexed family `P : ι → Preord.{u}`. -/
@[expose] def preordProductFan {ι : Type u} (P : ι → Preord.{u}) : Fan P :=
  Fan.mk (Preord.of (∀ i, P i)) fun i ↦ Preord.ofHom ⟨fun x ↦ x i, fun _ _ h ↦ h i⟩

/-- `preordProductFan P` is a limit cone in `Preord.{u}`. -/
def isLimitPreordProductFan {ι : Type u} (P : ι → Preord.{u}) : IsLimit (preordProductFan P) :=
  Fan.IsLimit.mk (preordProductFan P)
    (fun s ↦ Preord.ofHom ⟨fun z i ↦ s.proj i z, fun _ _ h i ↦ (s.proj i).hom.mono h⟩)
    (fun _ _ ↦ Preord.ext fun _ ↦ rfl)
    (fun _ _ hm ↦ Preord.ext fun z ↦ funext fun i ↦ congrArg (fun f : _ ⟶ P i ↦ f z) (hm i))

/-- `Preord.{u}` has all `Type u`-indexed categorical products. -/
theorem preord_hasProducts : HasProducts.{u} Preord.{u} :=
  hasProducts_of_limit_fans (fun P ↦ preordProductFan P) fun P ↦ isLimitPreordProductFan P

/-- Canonical product fan for an indexed family `Q : ι → PartOrd.{u}`. -/
@[expose] def partOrdProductFan {ι : Type u} (Q : ι → PartOrd.{u}) : Fan Q :=
  Fan.mk (PartOrd.of (∀ i, Q i)) fun i ↦ PartOrd.ofHom ⟨fun x ↦ x i, fun _ _ h ↦ h i⟩

/-- `partOrdProductFan Q` is a limit cone in `PartOrd.{u}`. -/
def isLimitPartOrdProductFan {ι : Type u} (Q : ι → PartOrd.{u}) :
    IsLimit (partOrdProductFan Q) :=
  Fan.IsLimit.mk (partOrdProductFan Q)
    (fun s ↦ PartOrd.ofHom ⟨fun z i ↦ s.proj i z, fun _ _ h i ↦ (s.proj i).hom.mono h⟩)
    (fun _ _ ↦ PartOrd.ext fun _ ↦ rfl)
    (fun _ _ hm ↦ PartOrd.ext fun z ↦ funext fun i ↦ congrArg (fun f : _ ⟶ Q i ↦ f z) (hm i))

/-- `PartOrd.{u}` has all `Type u`-indexed categorical products. -/
theorem partOrd_hasProducts : HasProducts.{u} PartOrd.{u} :=
  hasProducts_of_limit_fans (fun Q ↦ partOrdProductFan Q) fun Q ↦ isLimitPartOrdProductFan Q

private noncomputable def limitConeOrderIsoPi {ι : Type w} {K : Discrete ι ⥤ Preord.{u}}
    {c : Cone K} (hc : IsLimit c) : c.pt ≃o ∀ i : ι, K.obj ⟨i⟩ := by
  let eval : c.pt → ∀ i : ι, K.obj ⟨i⟩ := fun x i ↦ c.π.app ⟨i⟩ x
  let pt : Preord.{u} := Preord.of (ULift.{u} PUnit)
  let mkC : (∀ i, K.obj ⟨i⟩) → Cone K := fun v ↦
    { pt := pt
      π := Discrete.natTrans fun ⟨i⟩ ↦ Preord.ofHom ⟨fun _ ↦ v i, fun _ _ _ ↦ le_rfl⟩ }
  have hbij : Function.Bijective eval := ⟨fun x y hxy ↦ by
    let gx : pt ⟶ c.pt := Preord.ofHom ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩
    let gy : pt ⟶ c.pt := Preord.ofHom ⟨fun _ ↦ y, fun _ _ _ ↦ le_rfl⟩
    have hx := hc.uniq (mkC (eval x)) gx fun ⟨_⟩ ↦ Preord.ext fun _ ↦ rfl
    have hy := hc.uniq (mkC (eval x)) gy fun ⟨i⟩ ↦ Preord.ext fun _ ↦ (congrFun hxy i).symm
    exact ConcreteCategory.congr_hom (hx.trans hy.symm) (ULift.up PUnit.unit),
    fun v ↦ ⟨hc.lift (mkC v) (ULift.up PUnit.unit), funext fun i ↦
      ConcreteCategory.congr_hom (hc.fac (mkC v) ⟨i⟩) (ULift.up PUnit.unit)⟩⟩
  refine { toEquiv := Equiv.ofBijective eval hbij
           map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ ?_, fun h i ↦ (c.π.app ⟨i⟩).hom.mono h⟩ }
  let pair : Preord.{u} := Preord.of (ULift.{u} (Fin 2))
  let s : Cone K :=
    { pt := pair
      π := Discrete.natTrans fun ⟨i⟩ ↦ Preord.ofHom
        ⟨fun t ↦ if t.down = 0 then c.π.app ⟨i⟩ x else c.π.app ⟨i⟩ y, fun ⟨a⟩ ⟨b⟩ ht ↦ by
          fin_cases a <;> fin_cases b <;>
            first | exact le_rfl | exact h i | exact absurd (ULift.up_le.mp ht) (by decide)⟩ }
  have lift_eq (t : ULift.{u} (Fin 2)) (w : c.pt)
      (hw : ∀ i : ι, s.π.app ⟨i⟩ t = c.π.app ⟨i⟩ w) : hc.lift s t = w := by
    let cst : pt ⟶ c.pt := Preord.ofHom ⟨fun _ ↦ w, fun _ _ _ ↦ le_rfl⟩
    let pick : pt ⟶ pair := Preord.ofHom ⟨fun _ ↦ t, fun _ _ _ ↦ le_rfl⟩
    have h1 := hc.uniq (mkC (eval w)) (pick ≫ hc.lift s) fun ⟨i⟩ ↦
      Preord.ext fun _ ↦ (ConcreteCategory.congr_hom (hc.fac s ⟨i⟩) t).trans (hw i)
    exact ConcreteCategory.congr_hom
      (h1.trans (hc.uniq (mkC (eval w)) cst fun ⟨_⟩ ↦ Preord.ext fun _ ↦ rfl).symm)
      (ULift.up PUnit.unit)
  rw [← lift_eq (ULift.up 0) x (fun _ ↦ rfl), ← lift_eq (ULift.up 1) y (fun _ ↦ rfl)]
  exact (hc.lift s).hom.mono (ULift.up_le.mpr (by decide : (0 : Fin 2) ≤ 1))

/-- `preordToPartOrd` preserves arbitrary products of any index type `ι : Type w`. -/
theorem preservesLimitsOfShape_discrete_preordToPartOrd (ι : Type w) :
    PreservesLimitsOfShape (Discrete ι) preordToPartOrd.{u} := by
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  let e := limitConeOrderIsoPi hc
  refine
    { lift := fun s ↦ PartOrd.ofHom
        { toFun := fun z ↦ toAntisymmetrization (· ≤ ·)
            (e.symm fun i ↦ ofAntisymmetrization (· ≤ ·) (s.π.app ⟨i⟩ z))
          monotone' := fun z₁ z₂ hz ↦ toAntisymmetrization_mono (e.symm.monotone fun i ↦
            ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr ((s.π.app ⟨i⟩).hom.mono hz)) }
      fac := fun s ⟨i⟩ ↦ PartOrd.ext fun z ↦ by
        have hei : c.π.app ⟨i⟩ (e.symm fun j ↦ ofAntisymmetrization (· ≤ ·) (s.π.app ⟨j⟩ z)) =
            ofAntisymmetrization (· ≤ ·) (s.π.app ⟨i⟩ z) :=
          congrFun (e.apply_symm_apply fun j ↦ ofAntisymmetrization (· ≤ ·) (s.π.app ⟨j⟩ z)) i
        change toAntisymmetrization (· ≤ ·)
            (c.π.app ⟨i⟩ (e.symm fun j ↦ ofAntisymmetrization (· ≤ ·) (s.π.app ⟨j⟩ z))) =
          s.π.app ⟨i⟩ z
        rw [hei]; exact toAntisymmetrization_ofAntisymmetrization (· ≤ ·) _
      uniq := fun s m hm ↦ PartOrd.ext fun z ↦ by
        obtain ⟨w, hw⟩ := Quotient.mk_surjective (m z)
        change toAntisymmetrization (· ≤ ·) w = m z at hw
        have hcomp : ∀ i, c.π.app ⟨i⟩ w ≤ ofAntisymmetrization (· ≤ ·) (s.π.app ⟨i⟩ z) ∧
            ofAntisymmetrization (· ≤ ·) (s.π.app ⟨i⟩ z) ≤ c.π.app ⟨i⟩ w := fun i ↦ by
          have hmi := congrArg (fun f : s.pt ⟶ preordToPartOrd.obj (K.obj ⟨i⟩) ↦ f z) (hm ⟨i⟩)
          simp only [Functor.mapCone_π_app, PartOrd.comp_apply] at hmi
          rw [← hw] at hmi
          change toAntisymmetrization (· ≤ ·) (c.π.app ⟨i⟩ w) = s.π.app ⟨i⟩ z at hmi
          rwa [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (s.π.app ⟨i⟩ z),
            toAntisymmetrization_eq] at hmi
        rw [← hw]
        exact (toAntisymmetrization_eq (· ≤ ·) _ _).mpr
          ⟨e.le_symm_apply.mpr fun i ↦ (hcomp i).1, e.symm_apply_le.mpr fun i ↦ (hcomp i).2⟩ }

/-- Concrete categorical product preservation witness for `preordProductFan P`. -/
theorem preordToPartOrd_preserves_product_witness {ι : Type u} (P : ι → Preord.{u}) :
    Nonempty (IsLimit (preordToPartOrd.{u}.mapCone (preordProductFan P))) :=
  have := preservesLimitsOfShape_discrete_preordToPartOrd.{u, u} ι
  ⟨isLimitOfPreserves preordToPartOrd.{u} (isLimitPreordProductFan P)⟩

/-- Contrast witness: `preordToPartOrd` does not preserve pullbacks (`WalkingCospan`). -/
theorem not_preservesLimitsOfShape_walkingCospan_preordToPartOrd :
    ¬ PreservesLimitsOfShape WalkingCospan preordToPartOrd.{u} := by
  intro _
  let P_ind : Preorder (ULift.{u} Bool) :=
    { le := fun _ _ ↦ True, lt := fun _ _ ↦ False, le_refl := fun _ ↦ trivial,
      le_trans := fun _ _ _ _ _ ↦ trivial, lt_iff_le_not_ge := fun _ _ ↦ by simp }
  let Q : Preord.{u} := @Preord.of (ULift.{u} Bool) P_ind
  let pt : Preord.{u} := Preord.of (ULift.{u} PUnit)
  let K : WalkingCospan ⥤ Preord.{u} :=
    cospan (@Preord.ofHom pt Q pt.str P_ind ⟨fun _ ↦ ULift.up false, fun _ _ _ ↦ trivial⟩)
      (@Preord.ofHom pt Q pt.str P_ind ⟨fun _ ↦ ULift.up true, fun _ _ _ ↦ trivial⟩)
  have hbot (s : Cone K) (z : s.pt) : False := by
    have hl := ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inl) z
    have hr := ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inr) z
    simp only [K, cospan_map_inl, cospan_map_inr, Preord.comp_apply, Preord.hom_ofHom] at hl hr
    exact Bool.false_ne_true (congrArg ULift.down (hl.trans hr.symm))
  let c : Cone K :=
    { pt := Preord.of (ULift.{u} Empty)
      π := { app := fun _ ↦ Preord.ofHom ⟨fun x ↦ Empty.elim x.down, fun x ↦ Empty.elim x.down⟩
             naturality := fun {_ _} _ ↦ Preord.ext fun x ↦ Empty.elim x.down } }
  have hc : IsLimit c :=
    { lift := fun s ↦ Preord.ofHom ⟨fun z ↦ (hbot s z).elim, fun z ↦ (hbot s z).elim⟩
      fac := fun s _ ↦ Preord.ext fun z ↦ (hbot s z).elim
      uniq := fun s _ _ ↦ Preord.ext fun z ↦ (hbot s z).elim }
  have hclim := isLimitOfPreserves preordToPartOrd.{u} hc
  let sP : Cone (K ⋙ preordToPartOrd.{u}) :=
    { pt := PartOrd.of (ULift.{u} PUnit)
      π :=
        { app := fun
            | .left | .right => PartOrd.ofHom
                ⟨fun _ ↦ toAntisymmetrization (· ≤ ·) (ULift.up PUnit.unit), fun _ _ _ ↦ le_rfl⟩
            | .one => PartOrd.ofHom
                ⟨fun _ ↦ @toAntisymmetrization (ULift.{u} Bool) P_ind.le _ (ULift.up false),
                 fun _ _ _ ↦ le_rfl⟩
          naturality := fun {j₁ j₂} u ↦ PartOrd.ext fun _ ↦ by
            cases u with
            | id => simp
            | term => cases ‹WalkingPair› with
              | left => rfl
              | right =>
                exact (@toAntisymmetrization_eq _ P_ind.le _ _ _).mpr ⟨trivial, trivial⟩ } }
  obtain ⟨e⟩ := Quotient.mk_surjective (hclim.lift sP (ULift.up PUnit.unit))
  exact Empty.elim e.down

/-- **Poset reflection adjunction and preservation theorem**: packages
`preordToPartOrd ⊣ forget₂ PartOrd Preord`, `IsLeftAdjoint`, `PreservesColimitsOfSize`,
`IsIso` counit, universal factorization of `P →o Q`, indexed and binary product `OrderIso`s,
`OrderDual` `OrderIso`, and categorical product preservation. -/
theorem antisymmetrization_leftAdjoint_posetReflect :
    Nonempty (preordToPartOrd.{u} ⊣ forget₂ PartOrd.{u} Preord.{u}) ∧
      preordToPartOrd.{u}.IsLeftAdjoint ∧
      PreservesColimitsOfSize.{v, w} preordToPartOrd.{u} ∧
      (∀ Q : PartOrd.{u}, IsIso (preordToPartOrdForgetAdjunction.{u}.counit.app Q)) ∧
      (∀ {P Q : Type u} [Preorder P] [PartialOrder Q] (f : P →o Q),
        ∃! g : Antisymmetrization P (· ≤ ·) →o Q, g.comp (antisymQuotHom P) = f) ∧
      (∀ {ι : Type w} (P : ι → Type u) [∀ i, Preorder (P i)],
        Nonempty (Antisymmetrization (∀ i, P i) (· ≤ ·) ≃o
          ∀ i, Antisymmetrization (P i) (· ≤ ·))) ∧
      (∀ (P₁ : Type u) (P₂ : Type v) [Preorder P₁] [Preorder P₂],
        Nonempty (Antisymmetrization (P₁ × P₂) (· ≤ ·) ≃o
          Antisymmetrization P₁ (· ≤ ·) × Antisymmetrization P₂ (· ≤ ·))) ∧
      (∀ (P : Type u) [Preorder P],
        Nonempty ((Antisymmetrization P (· ≤ ·))ᵒᵈ ≃o Antisymmetrization Pᵒᵈ (· ≤ ·))) ∧
      (∀ (ι : Type w), PreservesLimitsOfShape (Discrete ι) preordToPartOrd.{u}) := by
  refine ⟨⟨preordToPartOrdForgetAdjunction.{u}⟩, PartOrd.isLeftAdjoint_preordToPartOrd.{u},
    PartOrd.preservesColimits_preordToPartOrd, PartOrd.isIso_counit_preordToPartOrd.{u},
    fun {P Q} _ _ f ↦ ?_, fun P _ ↦ ⟨antisymmetrizationPiOrderIso P⟩,
    fun P₁ P₂ _ _ ↦ ⟨antisymmetrizationProdOrderIso P₁ P₂⟩,
    fun P _ ↦ ⟨antisymmetrizationDualOrderIso P⟩,
    fun ι ↦ preservesLimitsOfShape_discrete_preordToPartOrd.{u, w} ι⟩
  refine ⟨antisymReflectLift f, ?_, fun g hg ↦ ?_⟩
  · ext a; exact antisymReflectLift_apply_mk f a
  · refine antisymReflectLift_unique (OrderHom.ext _ _ (funext fun a ↦ ?_))
    change g (toAntisymmetrizationHom P a) = f a
    rw [toAntisymmetrizationHom_apply]; exact DFunLike.congr_fun hg a

end PosetReflection

/-! ### 2. Alexandroff Topology Equivalence and Kolmogorov `T₀`-Quotient -/

section AlexandroffEquivalence

/-- The category of Alexandroff-discrete topological spaces and continuous maps. -/
structure AlexandrovTop where
  /-- Construct a bundled `AlexandrovTop` from an Alexandroff-discrete space. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [str : TopologicalSpace carrier]
  [isAlexandrov : AlexandrovDiscrete carrier]

attribute [instance] AlexandrovTop.str AlexandrovTop.isAlexandrov

namespace AlexandrovTop
/-- Coercion from an object of `AlexandrovTop.{u}` to its underlying type. -/
instance : CoeSort AlexandrovTop.{u} (Type u) := ⟨AlexandrovTop.carrier⟩

/-- Morphisms in `AlexandrovTop.{u}` are continuous maps. -/
@[ext] structure Hom (X Y : AlexandrovTop.{u}) where
  /-- Constructor for morphisms in `AlexandrovTop`. -/
  _mkInternal ::
  /-- Underlying continuous map. -/
  hom' : C(X, Y)

/-- Category structure on `AlexandrovTop.{u}` with continuous maps as morphisms. -/
instance : Category AlexandrovTop.{u} where
  Hom X Y := Hom X Y; id _ := ⟨ContinuousMap.id _⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `AlexandrovTop.{u}` via continuous maps. -/
instance : ConcreteCategory.{u} AlexandrovTop (fun X Y ↦ C(X, Y)) where
  hom := Hom.hom'; ofHom := Hom._mkInternal

/-- Underlying continuous map of an `AlexandrovTop` morphism. -/
abbrev Hom.hom {X Y : AlexandrovTop.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := AlexandrovTop) f

/-- Package a continuous map as a morphism in `AlexandrovTop`. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [AlexandrovDiscrete X]
    [TopologicalSpace Y] [AlexandrovDiscrete Y] (f : C(X, Y)) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := AlexandrovTop) f

@[ext] theorem hom_ext {X Y : AlexandrovTop.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[ext] theorem ext {X Y : AlexandrovTop.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[simp] theorem hom_id {X : AlexandrovTop.{u}} : (𝟙 X : X ⟶ X).hom = ContinuousMap.id X := rfl

@[simp] theorem hom_comp {X Y Z : AlexandrovTop.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp] theorem hom_ofHom {X Y : Type u} [TopologicalSpace X] [AlexandrovDiscrete X]
    [TopologicalSpace Y] [AlexandrovDiscrete Y] (f : C(X, Y)) : (ofHom f).hom = f := rfl

@[simp] theorem ofHom_hom {X Y : AlexandrovTop.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Constructs an isomorphism in `AlexandrovTop` from a homeomorphism. -/
@[expose] def Iso.mk {X Y : AlexandrovTop.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ofHom e; inv := ofHom e.symm
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

/-- Extracts a homeomorphism from an isomorphism in `AlexandrovTop`. -/
@[expose] def homeoOfIso {X Y : AlexandrovTop.{u}} (e : X ≅ Y) : X ≃ₜ Y where
  toFun := e.hom; invFun := e.inv
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y
  continuous_toFun := e.hom.hom.continuous; continuous_invFun := e.inv.hom.continuous

/-- Forgetful embedding `AlexandrovTop.{u} ⥤ TopCat.{u}`. -/
@[expose] def toTopCat : AlexandrovTop.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of X; map f := TopCat.ofHom f.hom
end AlexandrovTop

/-- The category of `T₀` Alexandroff-discrete topological spaces and continuous maps. -/
structure T0AlexandrovTop where
  /-- Construct a bundled `T0AlexandrovTop` from a `T₀` Alexandroff-discrete type. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [str : TopologicalSpace carrier]
  [isAlexandrov : AlexandrovDiscrete carrier]
  [isT0 : T0Space carrier]

attribute [instance] T0AlexandrovTop.str T0AlexandrovTop.isAlexandrov T0AlexandrovTop.isT0

namespace T0AlexandrovTop
/-- Coercion from an object of `T0AlexandrovTop.{u}` to its underlying type. -/
instance : CoeSort T0AlexandrovTop.{u} (Type u) := ⟨T0AlexandrovTop.carrier⟩

/-- Morphisms in `T0AlexandrovTop.{u}` are continuous maps. -/
@[ext] structure Hom (X Y : T0AlexandrovTop.{u}) where
  /-- Constructor for morphisms in `T0AlexandrovTop`. -/
  _mkInternal ::
  /-- Underlying continuous map. -/
  hom' : C(X, Y)

/-- Category structure on `T0AlexandrovTop.{u}` with continuous maps as morphisms. -/
instance : Category T0AlexandrovTop.{u} where
  Hom X Y := Hom X Y; id _ := ⟨ContinuousMap.id _⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `T0AlexandrovTop.{u}` via continuous maps. -/
instance : ConcreteCategory.{u} T0AlexandrovTop (fun X Y ↦ C(X, Y)) where
  hom := Hom.hom'; ofHom := Hom._mkInternal

/-- Underlying continuous map of a `T0AlexandrovTop` morphism. -/
abbrev Hom.hom {X Y : T0AlexandrovTop.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := T0AlexandrovTop) f

/-- Package a continuous map as a morphism in `T0AlexandrovTop`. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [AlexandrovDiscrete X] [T0Space X]
    [TopologicalSpace Y] [AlexandrovDiscrete Y] [T0Space Y] (f : C(X, Y)) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := T0AlexandrovTop) f

@[ext] theorem hom_ext {X Y : T0AlexandrovTop.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[ext] theorem ext {X Y : T0AlexandrovTop.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[simp] theorem hom_id {X : T0AlexandrovTop.{u}} : (𝟙 X : X ⟶ X).hom = ContinuousMap.id X := rfl

@[simp] theorem hom_comp {X Y Z : T0AlexandrovTop.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp] theorem hom_ofHom {X Y : Type u} [TopologicalSpace X] [AlexandrovDiscrete X] [T0Space X]
    [TopologicalSpace Y] [AlexandrovDiscrete Y] [T0Space Y] (f : C(X, Y)) :
    (ofHom f).hom = f := rfl

@[simp] theorem ofHom_hom {X Y : T0AlexandrovTop.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Constructs an isomorphism in `T0AlexandrovTop` from a homeomorphism. -/
@[expose] def Iso.mk {X Y : T0AlexandrovTop.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ofHom e; inv := ofHom e.symm
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

/-- Forgetful embedding `T0AlexandrovTop.{u} ⥤ AlexandrovTop.{u}`. -/
@[expose] def toAlexandrovTop : T0AlexandrovTop.{u} ⥤ AlexandrovTop.{u} where
  obj X := AlexandrovTop.of X; map f := AlexandrovTop.ofHom f.hom
end T0AlexandrovTop

/-- Upper-set topology functor `Preord.{u} ⥤ AlexandrovTop.{u}`. -/
@[expose] def preordToAlexandrovTop : Preord.{u} ⥤ AlexandrovTop.{u} where
  obj P := AlexandrovTop.of (Topology.WithUpperSet P)
  map f := AlexandrovTop.ofHom (Topology.WithUpperSet.map f.hom)

/-- Specialization preorder functor `AlexandrovTop.{u} ⥤ Preord.{u}`. -/
@[expose] def alexandrovTopToPreord : AlexandrovTop.{u} ⥤ Preord.{u} where
  obj X := Preord.of (Specialization X); map f := Preord.ofHom (Specialization.map f.hom)

/-- Categorical equivalence `Preord.{u} ≌ AlexandrovTop.{u}`. -/
def preordEquivAlexandrovTop : Preord.{u} ≌ AlexandrovTop.{u} where
  functor := preordToAlexandrovTop; inverse := alexandrovTopToPreord
  unitIso := NatIso.ofComponents
    (fun P ↦ Preord.Iso.mk (orderIsoSpecializationWithUpperSetTopology P))
    fun _ ↦ Preord.ext fun _ ↦ rfl
  counitIso := NatIso.ofComponents
    (fun X ↦ AlexandrovTop.Iso.mk (homeoWithUpperSetTopologyorderIso X).symm)
    fun _ ↦ AlexandrovTop.ext fun _ ↦ rfl

/-- `Topology.WithUpperSet P` is `T₀` whenever `P` is a partial order. -/
theorem t0Space_withUpperSet (P : Type u) [PartialOrder P] :
    T0Space (Topology.WithUpperSet P) := by
  rw [t0Space_iff_inseparable]; intro a b hab
  have h1 := Topology.WithUpperSet.ofUpperSet_le_iff.mpr
    (Topology.IsUpperSet.specializes_iff_le.mp hab.le)
  have h2 := Topology.WithUpperSet.ofUpperSet_le_iff.mpr
    (Topology.IsUpperSet.specializes_iff_le.mp hab.ge)
  exact Topology.WithUpperSet.ofUpperSet.injective (le_antisymm h2 h1)

/-- Upper-set topology functor `PartOrd.{u} ⥤ T0AlexandrovTop.{u}`. -/
def partOrdToT0AlexandrovTop : PartOrd.{u} ⥤ T0AlexandrovTop.{u} where
  obj P := @T0AlexandrovTop.of (Topology.WithUpperSet P) inferInstance inferInstance
    (t0Space_withUpperSet P)
  map {P Q} f := @T0AlexandrovTop.ofHom (Topology.WithUpperSet P) (Topology.WithUpperSet Q)
    inferInstance inferInstance (t0Space_withUpperSet P)
    inferInstance inferInstance (t0Space_withUpperSet Q) (Topology.WithUpperSet.map f.hom)

/-- Specialization poset functor `T0AlexandrovTop.{u} ⥤ PartOrd.{u}`. -/
@[expose] def t0AlexandrovTopToPartOrd : T0AlexandrovTop.{u} ⥤ PartOrd.{u} where
  obj X := PartOrd.of (Specialization X); map f := PartOrd.ofHom (Specialization.map f.hom)

/-- Categorical equivalence `PartOrd.{u} ≌ T0AlexandrovTop.{u}`. -/
def partOrdEquivT0AlexandrovTop : PartOrd.{u} ≌ T0AlexandrovTop.{u} where
  functor := partOrdToT0AlexandrovTop; inverse := t0AlexandrovTopToPartOrd
  unitIso := NatIso.ofComponents
    (fun P ↦ PartOrd.Iso.mk (orderIsoSpecializationWithUpperSetTopology P))
    fun _ ↦ PartOrd.ext fun _ ↦ rfl
  counitIso := NatIso.ofComponents
    (fun X ↦ T0AlexandrovTop.Iso.mk (homeoWithUpperSetTopologyorderIso X).symm)
    fun _ ↦ T0AlexandrovTop.ext fun _ ↦ rfl

/-- **Kolmogorov `T₀`-quotient intertwining homeomorphism**:
`SeparationQuotient (Topology.WithUpperSet α) ≃ₜ Topology.WithUpperSet (Antisymmetrization α _)`. -/
def separationQuotientWithUpperSetHomeomorph (α : Type u) [Preorder α] :
    SeparationQuotient (Topology.WithUpperSet α) ≃ₜ
      Topology.WithUpperSet (Antisymmetrization α (· ≤ ·)) where
  toFun := SeparationQuotient.lift
    (fun x ↦ Topology.WithUpperSet.toUpperSet
      (toAntisymmetrization (· ≤ ·) (Topology.WithUpperSet.ofUpperSet x)))
    fun x y hxy ↦ by
      rw [inseparable_iff_specializes_and] at hxy
      exact congrArg Topology.WithUpperSet.toUpperSet ((toAntisymmetrization_eq (· ≤ ·) _ _).mpr
        ⟨Topology.WithUpperSet.ofUpperSet_le_ofUpperSet.mpr hxy.2,
         Topology.WithUpperSet.ofUpperSet_le_ofUpperSet.mpr hxy.1⟩)
  invFun := fun z ↦ Quotient.lift (fun a : α ↦ SeparationQuotient.mk
      (Topology.WithUpperSet.toUpperSet a))
    (fun a b (hab : AntisymmRel (· ≤ ·) a b) ↦ SeparationQuotient.mk_eq_mk.mpr
      (inseparable_iff_specializes_and.mpr
        ⟨Topology.WithUpperSet.toUpperSet_specializes_toUpperSet.mpr hab.2,
         Topology.WithUpperSet.toUpperSet_specializes_toUpperSet.mpr hab.1⟩))
    (Topology.WithUpperSet.ofUpperSet z)
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv z := by
    induction z using Topology.WithUpperSet.rec with | toUpperSet q =>
    induction q using Antisymmetrization.induction_on with | h a => rfl
  continuous_toFun := by
    rw [SeparationQuotient.continuous_lift_iff]
    exact (Topology.WithUpperSet.map (antisymQuotHom α)).continuous
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    rw [← Topology.WithUpperSet.isUpperSet_toUpperSet_preimage]
    intro q₁ q₂ hq
    induction q₁ using Antisymmetrization.induction_on with | h a =>
    induction q₂ using Antisymmetrization.induction_on with | h b =>
    intro ha
    have hUpre : IsUpperSet (Topology.WithUpperSet.toUpperSet ⁻¹'
        (SeparationQuotient.mk ⁻¹' U)) :=
      Topology.WithUpperSet.isUpperSet_toUpperSet_preimage.mpr
        (hU.preimage SeparationQuotient.continuous_mk)
    exact hUpre (toAntisymmetrization_le_toAntisymmetrization_iff.mp hq) ha

@[simp] theorem separationQuotientWithUpperSetHomeomorph_apply_mk {α : Type u} [Preorder α]
    (a : α) :
    separationQuotientWithUpperSetHomeomorph α
        (SeparationQuotient.mk (Topology.WithUpperSet.toUpperSet a)) =
      Topology.WithUpperSet.toUpperSet (toAntisymmetrization (· ≤ ·) a) := by
  unfold separationQuotientWithUpperSetHomeomorph; rfl

@[simp] theorem separationQuotientWithUpperSetHomeomorph_symm_apply_mk {α : Type u} [Preorder α]
    (a : α) :
    (separationQuotientWithUpperSetHomeomorph α).symm
        (Topology.WithUpperSet.toUpperSet (toAntisymmetrization (· ≤ ·) a)) =
      SeparationQuotient.mk (Topology.WithUpperSet.toUpperSet a) := by
  unfold separationQuotientWithUpperSetHomeomorph; rfl

/-- The Kolmogorov quotient homeomorphism intertwines `SeparationQuotient.mk` with
`Topology.WithUpperSet.map (antisymQuotHom α)`. -/
theorem separationQuotientWithUpperSetHomeomorph_comp_mk (α : Type u) [Preorder α] :
    ContinuousMap.comp
        ⟨separationQuotientWithUpperSetHomeomorph α,
          (separationQuotientWithUpperSetHomeomorph α).continuous⟩
        ⟨SeparationQuotient.mk, SeparationQuotient.continuous_mk⟩ =
      Topology.WithUpperSet.map (antisymQuotHom α) := by
  ext x
  exact separationQuotientWithUpperSetHomeomorph_apply_mk (Topology.WithUpperSet.ofUpperSet x)

/-- **Alexandroff-preorder topological equivalence theorem**: packages `Preord ≌ AlexandrovTop`,
`PartOrd ≌ T0AlexandrovTop`, arbitrary intersection openness in `WithUpperSet α`,
`Continuous ↔ Monotone`, and the Kolmogorov `T₀`-quotient intertwining homeomorphism. -/
theorem alexandroffPreorder_topologicalEquiv_upSets :
    Nonempty (Preord.{u} ≌ AlexandrovTop.{u}) ∧
      Nonempty (PartOrd.{u} ≌ T0AlexandrovTop.{u}) ∧
      (∀ {α : Type u} [Preorder α] (𝒰 : Set (Set (Topology.WithUpperSet α))),
        (∀ U ∈ 𝒰, IsOpen U) → IsOpen (⋂₀ 𝒰)) ∧
      (∀ {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β),
        Continuous (Topology.WithUpperSet.toUpperSet ∘ f ∘ Topology.WithUpperSet.ofUpperSet) ↔
          Monotone f) ∧
      (∀ {α : Type u} [Preorder α],
        Nonempty (SeparationQuotient (Topology.WithUpperSet α) ≃ₜ
          Topology.WithUpperSet (Antisymmetrization α (· ≤ ·)))) := by
  refine ⟨⟨preordEquivAlexandrovTop⟩, ⟨partOrdEquivT0AlexandrovTop⟩,
    fun {_} _ 𝒰 h𝒰 ↦ isOpen_sInter h𝒰, fun {α β} _ _ f ↦ ?_,
    fun {α} _ ↦ ⟨separationQuotientWithUpperSetHomeomorph α⟩⟩
  exact (Topology.IsUpperSet.monotone_iff_continuous (α := Topology.WithUpperSet α)
    (β := Topology.WithUpperSet β)
    (f := Topology.WithUpperSet.toUpperSet ∘ f ∘ Topology.WithUpperSet.ofUpperSet)).symm

/-- Indiscrete 2-point preorder on `Fin 2` where every pair is mutually comparable. -/
@[expose, instance_reducible] def fin2IndiscretePreorder : Preorder (Fin 2) where
  le _ _ := True; lt _ _ := False; le_refl _ := trivial; le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

/-- Sierpiński witness: `Topology.WithUpperSet Bool` is nontrivial, Alexandroff-discrete, `T₀`,
non-`T₁`, and homeomorphic to its `SeparationQuotient`. -/
theorem sierpinski_bool_witness :
    Nontrivial (Topology.WithUpperSet Bool) ∧
      AlexandrovDiscrete (Topology.WithUpperSet Bool) ∧
      T0Space (Topology.WithUpperSet Bool) ∧
      ¬ T1Space (Topology.WithUpperSet Bool) ∧
      Nonempty (SeparationQuotient (Topology.WithUpperSet Bool) ≃ₜ Topology.WithUpperSet Bool) := by
  obtain ⟨hnt, hAlex, hT0⟩ :=
    PaperLib.Logic.GlivenkoSmallObjectTopo.sierpinski_nontrivial_alexandroff_t0
  refine ⟨hnt, hAlex, hT0, PaperLib.Logic.GlivenkoSmallObjectTopo.not_t1Space_sierpinski, ⟨?_⟩⟩
  let iso := partialOrderAntisymIso Bool
  let e : Topology.WithUpperSet (Antisymmetrization Bool (· ≤ ·)) ≃ₜ Topology.WithUpperSet Bool :=
    { toFun := fun x ↦ Topology.WithUpperSet.toUpperSet (iso (Topology.WithUpperSet.ofUpperSet x))
      invFun := fun y ↦
        Topology.WithUpperSet.toUpperSet (iso.symm (Topology.WithUpperSet.ofUpperSet y))
      left_inv := fun x ↦ by simp [Topology.WithUpperSet.ofUpperSet_toUpperSet]
      right_inv := fun y ↦ by simp [Topology.WithUpperSet.ofUpperSet_toUpperSet]
      continuous_toFun := (Topology.WithUpperSet.map ⟨iso, iso.monotone⟩).continuous
      continuous_invFun := (Topology.WithUpperSet.map ⟨iso.symm, iso.symm.monotone⟩).continuous }
  exact (separationQuotientWithUpperSetHomeomorph Bool).trans e

/-- Collapse witness: the upper-set topology of `fin2IndiscretePreorder` on `Fin 2` equals `⊤`,
is Alexandroff-discrete and not `T₀`, and collapses to a subsingleton under both
`Antisymmetrization` and `SeparationQuotient`. -/
theorem fin2Indiscrete_collapse_witness :
    @Topology.upperSet (Fin 2) fin2IndiscretePreorder = (⊤ : TopologicalSpace (Fin 2)) ∧
      @AlexandrovDiscrete (Fin 2) (@Topology.upperSet (Fin 2) fin2IndiscretePreorder) ∧
      ¬ @T0Space (Fin 2) (@Topology.upperSet (Fin 2) fin2IndiscretePreorder) ∧
      Subsingleton (@Antisymmetrization (Fin 2) fin2IndiscretePreorder.le
        { refl := fin2IndiscretePreorder.le_refl, trans := fin2IndiscretePreorder.le_trans }) ∧
      Subsingleton (@SeparationQuotient (Topology.WithUpperSet (Fin 2))
        (@Topology.WithUpperSet.instTopologicalSpace (Fin 2) fin2IndiscretePreorder)) := by
  let T := @Topology.WithUpperSet.instTopologicalSpace (Fin 2) fin2IndiscretePreorder
  have htop : @Topology.upperSet (Fin 2) fin2IndiscretePreorder =
      (⊤ : TopologicalSpace (Fin 2)) := by
    rw [TopologicalSpace.ext_iff]; intro s; rw [TopologicalSpace.isOpen_top_iff]
    change @IsUpperSet (Fin 2) fin2IndiscretePreorder.toLE s ↔ s = ∅ ∨ s = Set.univ
    refine ⟨fun hs ↦ (em ((0 : Fin 2) ∈ s)).elim
      (fun h0 ↦ Or.inr (Set.eq_univ_of_forall fun i ↦ hs (by trivial) h0))
      (fun h0 ↦ Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ h0 (hs (by trivial) hi))),
      fun h ↦ h.elim (fun h1 ↦ h1.symm ▸ @isUpperSet_empty _ fin2IndiscretePreorder.toLE)
        (fun h1 ↦ h1.symm ▸ @isUpperSet_univ _ fin2IndiscretePreorder.toLE)⟩
  have hAlex :
      @AlexandrovDiscrete (Fin 2) (@Topology.upperSet (Fin 2) fin2IndiscretePreorder) := by
    have hInd : @IndiscreteTopology (Fin 2) ⊤ := @IndiscreteTopology.mk (Fin 2) ⊤ rfl
    rw [htop]; exact @IndiscreteTopology.toAlexandrovDiscrete (Fin 2) ⊤ hInd
  have hspec : ∀ a b : Fin 2, @Specializes (Fin 2) ⊤ a b := fun a b ↦
    (@specializes_iff_forall_open (Fin 2) ⊤ a b).mpr fun s hs hb ↦ by
      rw [TopologicalSpace.isOpen_top_iff] at hs
      rcases hs with rfl | rfl
      · exact False.elim hb
      · trivial
  have hnotT0 : ¬ @T0Space (Fin 2) (@Topology.upperSet (Fin 2) fin2IndiscretePreorder) := by
    rw [htop]; intro hT0
    exact (by decide : (0 : Fin 2) ≠ 1)
      ((@PaperLib.Logic.GlivenkoSmallObjectTopo.t0Space_iff_specialization_antisymm (Fin 2) ⊤).mp
        hT0 0 1 (hspec 0 1) (hspec 1 0))
  let hPre : IsPreorder (Fin 2) fin2IndiscretePreorder.le :=
    { refl := fin2IndiscretePreorder.le_refl, trans := fin2IndiscretePreorder.le_trans }
  have hsubA : Subsingleton (@Antisymmetrization (Fin 2) fin2IndiscretePreorder.le hPre) :=
    ⟨fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦
      (@toAntisymmetrization_eq (Fin 2) fin2IndiscretePreorder.le hPre a b).mpr ⟨trivial, trivial⟩⟩
  have hsubQ : Subsingleton (@SeparationQuotient (Topology.WithUpperSet (Fin 2)) T) := by
    refine ⟨fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦
      (@SeparationQuotient.mk_eq_mk _ T).mpr ?_⟩
    rw [@inseparable_iff_specializes_and _ T]
    have hsp : ∀ u v : Topology.WithUpperSet (Fin 2), @Specializes _ T u v := fun u v ↦
      (@specializes_iff_forall_open _ T u v).mpr fun s hs hv ↦ by
        have hs' : @IsOpen (Fin 2) (@Topology.upperSet (Fin 2) fin2IndiscretePreorder)
            (Topology.WithUpperSet.toUpperSet ⁻¹' s) := hs
        rw [htop, TopologicalSpace.isOpen_top_iff] at hs'
        rcases hs' with h0 | h1
        · have hmem := Set.eq_empty_iff_forall_notMem.mp h0 (Topology.WithUpperSet.ofUpperSet v)
          rw [Set.mem_preimage, Topology.WithUpperSet.toUpperSet_ofUpperSet] at hmem
          exact absurd hv hmem
        · have hmem := Set.eq_univ_iff_forall.mp h1 (Topology.WithUpperSet.ofUpperSet u)
          rwa [Set.mem_preimage, Topology.WithUpperSet.toUpperSet_ofUpperSet] at hmem
    exact ⟨hsp a b, hsp b a⟩
  exact ⟨htop, hAlex, hnotT0, hsubA, hsubQ⟩

/-- Negative witness: `ℝ` with its standard metric topology is not Alexandroff-discrete. -/
theorem not_alexandrovDiscrete_real_witness : ¬ AlexandrovDiscrete ℝ :=
  PaperLib.Logic.GlivenkoSmallObjectTopo.not_alexandrovDiscrete_real

end AlexandroffEquivalence

/-! ### 3. Lawvere Metric Preorder Condensation -/

section LawvereCondensationSection

/-- `{0, ⊤}`-valued Lawvere metric associated to a preorder `α`. -/
@[expose] noncomputable def preorderLawvereDist {α : Type*} [Preorder α] (a b : α) : ℝ≥0∞ := by
  classical exact if a ≤ b then 0 else ⊤

lemma preorderLawvereDist_def (α : Type*) [Preorder α] (a b : α) :
    preorderLawvereDist a b = by classical exact if a ≤ b then 0 else ⊤ := rfl

@[simp] theorem preorderLawvereDist_of_le {α : Type*} [Preorder α] {a b : α} (hab : a ≤ b) :
    preorderLawvereDist a b = 0 := by classical simp [preorderLawvereDist, hab]

@[simp] theorem preorderLawvereDist_of_not_le {α : Type*} [Preorder α] {a b : α}
    (hab : ¬ a ≤ b) : preorderLawvereDist a b = ⊤ := by classical simp [preorderLawvereDist, hab]

@[simp] theorem preorderLawvereDist_eq_zero_iff {α : Type*} [Preorder α] (a b : α) :
    preorderLawvereDist a b = 0 ↔ a ≤ b := by classical by_cases hab : a ≤ b <;> simp [hab]

@[simp] theorem preorderLawvereDist_eq_top_iff {α : Type*} [Preorder α] (a b : α) :
    preorderLawvereDist a b = ⊤ ↔ ¬ a ≤ b := by classical by_cases hab : a ≤ b <;> simp [hab]

/-- `preorderLawvereDist` satisfies the Lawvere metric axioms on any preorder `α`. -/
theorem isLawvereMetric_preorderLawvereDist (α : Type*) [Preorder α] :
    LawvereMetric.IsLawvereMetric (preorderLawvereDist (α := α)) where
  self a := preorderLawvereDist_of_le (le_refl a)
  triangle a b c := by
    classical by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c
    · simp [hab.trans hbc, hab, hbc]
    · simp [hbc]
    · simp [hab]
    · simp [hab]

/-- Scoped `IsLawvereMetric` instance for `preorderLawvereDist`. -/
scoped instance instIsLawvereMetricPreorderLawvereDist (α : Type*) [Preorder α] :
    LawvereMetric.IsLawvereMetric (preorderLawvereDist (α := α)) :=
  isLawvereMetric_preorderLawvereDist α

/-- Non-expansive maps between `{0, ⊤}`-preorder Lawvere metrics are monotone functions. -/
theorem isNonExpansive_preorderLawvereDist_iff {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β) :
    LawvereMetric.IsNonExpansive (preorderLawvereDist (α := α))
        (preorderLawvereDist (α := β)) f ↔ Monotone f := by
  refine ⟨fun hf a b hab ↦ ?_, fun hf a b ↦ ?_⟩
  · have hle := hf a b
    rwa [preorderLawvereDist_of_le hab, nonpos_iff_eq_zero, preorderLawvereDist_eq_zero_iff] at hle
  · classical by_cases hab : a ≤ b
    · rw [preorderLawvereDist_of_le hab, preorderLawvereDist_of_le (hf hab)]
    · rw [preorderLawvereDist_of_not_le hab]; exact le_top

/-- `preorderLawvereDist` is separated iff `α` is antisymmetric (a partial order). -/
theorem isSeparated_preorderLawvereDist_iff (α : Type*) [Preorder α] :
    LawvereMetric.IsSeparated (preorderLawvereDist (α := α)) ↔
      Std.Antisymm (· ≤ · : α → α → Prop) := by
  rw [LawvereMetric.isSeparated_iff]
  exact ⟨fun h ↦ ⟨fun a b hab hba ↦ h ((preorderLawvereDist_eq_zero_iff a b).mpr hab)
      ((preorderLawvereDist_eq_zero_iff b a).mpr hba)⟩,
    fun h a b hab hba ↦ h.antisymm a b ((preorderLawvereDist_eq_zero_iff a b).mp hab)
      ((preorderLawvereDist_eq_zero_iff b a).mp hba)⟩

/-- The specialization preorder induced by `preorderLawvereDist` agrees with `p`. -/
theorem specializationPreorder_preorderLawvereDist_eq (α : Type*) [p : Preorder α] :
    LawvereMetric.specializationPreorder (preorderLawvereDist (α := α))
      (isLawvereMetric_preorderLawvereDist α) = p :=
  Preorder.ext fun a b ↦ preorderLawvereDist_eq_zero_iff a b

/-- Mutual-zero equivalence relation `d x y = 0 ∧ d y x = 0` on a Lawvere metric space `(X, d)`. -/
@[expose] def lawvereCondensationSetoid {X : Type*} (d : X → X → ℝ≥0∞)
    (hd : LawvereMetric.IsLawvereMetric d) : Setoid X where
  r x y := d x y = 0 ∧ d y x = 0
  iseqv :=
    { refl := fun x ↦ ⟨hd.self x, hd.self x⟩, symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun {x y z} hxy hyz ↦
        ⟨nonpos_iff_eq_zero.mp ((hd.triangle x y z).trans_eq (by rw [hxy.1, hyz.1, zero_add])),
         nonpos_iff_eq_zero.mp ((hd.triangle z y x).trans_eq (by rw [hyz.2, hxy.2, zero_add]))⟩ }

/-- General Lawvere metric condensation quotient of `(X, d)` by mutual-zero distance. -/
@[expose] def LawvereCondensation {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] : Type _ :=
  Quotient (lawvereCondensationSetoid d hd)

/-- Canonical projection from `X` to `LawvereCondensation d`. -/
@[expose] def toLawvereCondensation {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] : X → LawvereCondensation d :=
  Quotient.mk _

/-- Induction principle on `LawvereCondensation d` along the quotient map. -/
@[elab_as_elim, induction_eliminator]
protected theorem LawvereCondensation.induction_on {X : Type*} {d : X → X → ℝ≥0∞}
    [hd : LawvereMetric.IsLawvereMetric d] {p : LawvereCondensation d → Prop}
    (q : LawvereCondensation d) (h : ∀ x : X, p (toLawvereCondensation d x)) : p q :=
  Quotient.inductionOn' q h

/-- The quotient map `toLawvereCondensation d` is surjective. -/
theorem toLawvereCondensation_surjective {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] : Function.Surjective (toLawvereCondensation d) :=
  Quotient.mk_surjective

@[simp] theorem toLawvereCondensation_eq_iff {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] (x y : X) :
    toLawvereCondensation d x = toLawvereCondensation d y ↔ d x y = 0 ∧ d y x = 0 :=
  Quotient.eq''

private lemma lawvereCondensation_dist_congr {X : Type*} {d : X → X → ℝ≥0∞}
    (hd : LawvereMetric.IsLawvereMetric d) {x₁ y₁ x₂ y₂ : X}
    (hx : (lawvereCondensationSetoid d hd).r x₁ x₂)
    (hy : (lawvereCondensationSetoid d hd).r y₁ y₂) : d x₁ y₁ = d x₂ y₂ :=
  le_antisymm
    ((hd.triangle x₁ x₂ y₁).trans_eq (by rw [hx.1, zero_add]) |>.trans
      ((hd.triangle x₂ y₂ y₁).trans_eq (by rw [hy.2, add_zero])))
    ((hd.triangle x₂ x₁ y₂).trans_eq (by rw [hx.2, zero_add]) |>.trans
      ((hd.triangle x₁ y₁ y₂).trans_eq (by rw [hy.1, add_zero])))

/-- Quotient Lawvere distance `condensationDist d` on `LawvereCondensation d`. -/
def condensationDist {X : Type*} (d : X → X → ℝ≥0∞) [hd : LawvereMetric.IsLawvereMetric d] :
    LawvereCondensation d → LawvereCondensation d → ℝ≥0∞ :=
  Quotient.lift₂ d fun _ _ _ _ hx hy ↦ lawvereCondensation_dist_congr hd hx hy

@[simp] theorem condensationDist_mk {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] (x y : X) :
    condensationDist d (toLawvereCondensation d x) (toLawvereCondensation d y) = d x y := by
  unfold condensationDist; rfl

/-- `condensationDist d` defines a Lawvere metric on `LawvereCondensation d`. -/
theorem isLawvereMetric_condensationDist {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] :
    LawvereMetric.IsLawvereMetric (condensationDist d) where
  self q := LawvereCondensation.induction_on q fun x ↦ (condensationDist_mk d x x).trans (hd.self x)
  triangle q₁ q₂ q₃ := LawvereCondensation.induction_on q₁ fun x ↦
    LawvereCondensation.induction_on q₂ fun y ↦ LawvereCondensation.induction_on q₃ fun z ↦ by
      simp only [condensationDist_mk]; exact hd.triangle x y z

/-- Scoped `IsLawvereMetric` instance for `condensationDist d`. -/
scoped instance instIsLawvereMetricCondensationDist {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] :
    LawvereMetric.IsLawvereMetric (condensationDist d) :=
  isLawvereMetric_condensationDist d

/-- `condensationDist d` is always separated on `LawvereCondensation d`. -/
theorem isSeparated_condensationDist {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] :
    LawvereMetric.IsSeparated (condensationDist d) := fun q₁ q₂ ↦
  LawvereCondensation.induction_on q₁ fun x ↦ LawvereCondensation.induction_on q₂ fun y h12 h21 ↦
    (toLawvereCondensation_eq_iff d x y).mpr
      ⟨(condensationDist_mk d x y).symm.trans h12, (condensationDist_mk d y x).symm.trans h21⟩

/-- The quotient projection `toLawvereCondensation d` is an isometry. -/
theorem isIsometry_toLawvereCondensation {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] :
    LawvereMetric.IsIsometry d (condensationDist d) (toLawvereCondensation d) := fun x y ↦
  (condensationDist_mk d x y).symm

/-- The quotient projection `toLawvereCondensation d` is non-expansive. -/
theorem isNonExpansive_toLawvereCondensation {X : Type*} (d : X → X → ℝ≥0∞)
    [hd : LawvereMetric.IsLawvereMetric d] :
    LawvereMetric.IsNonExpansive d (condensationDist d) (toLawvereCondensation d) :=
  (isIsometry_toLawvereCondensation d).isNonExpansive

/-- Canonical factorization of a non-expansive map `f : X → Y` into a separated Lawvere metric
space `(Y, dY)` through `LawvereCondensation dX`. -/
@[expose] def lawvereCondensationLift {X Y : Type*} {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    [hdX : LawvereMetric.IsLawvereMetric dX] (_hdY : LawvereMetric.IsLawvereMetric dY)
    (hsep : LawvereMetric.IsSeparated dY) (f : X → Y)
    (hf : LawvereMetric.IsNonExpansive dX dY f) : LawvereCondensation dX → Y :=
  Quotient.lift f fun x₁ x₂ ⟨h12, h21⟩ ↦
    hsep (nonpos_iff_eq_zero.mp ((hf x₁ x₂).trans_eq h12))
      (nonpos_iff_eq_zero.mp ((hf x₂ x₁).trans_eq h21))

@[simp] theorem lawvereCondensationLift_mk {X Y : Type*} {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    [hdX : LawvereMetric.IsLawvereMetric dX] (hdY : LawvereMetric.IsLawvereMetric dY)
    (hsep : LawvereMetric.IsSeparated dY) (f : X → Y)
    (hf : LawvereMetric.IsNonExpansive dX dY f) (x : X) :
    lawvereCondensationLift hdY hsep f hf (toLawvereCondensation dX x) = f x := rfl

/-- The lifted map `lawvereCondensationLift` out of `LawvereCondensation dX` is non-expansive. -/
theorem isNonExpansive_lawvereCondensationLift {X Y : Type*} {dX : X → X → ℝ≥0∞}
    {dY : Y → Y → ℝ≥0∞} [hdX : LawvereMetric.IsLawvereMetric dX]
    (hdY : LawvereMetric.IsLawvereMetric dY) (hsep : LawvereMetric.IsSeparated dY) (f : X → Y)
    (hf : LawvereMetric.IsNonExpansive dX dY f) :
    LawvereMetric.IsNonExpansive (condensationDist dX) dY (lawvereCondensationLift hdY hsep f hf) :=
  fun q₁ q₂ ↦ LawvereCondensation.induction_on q₁ fun x₁ ↦
    LawvereCondensation.induction_on q₂ fun x₂ ↦ by rw [condensationDist_mk]; exact hf x₁ x₂

/-- **Universal property of `LawvereCondensation`**: unique non-expansive factorization into any
separated Lawvere metric space. -/
theorem lawvereCondensation_universal_factorization {X Y : Type*} {dX : X → X → ℝ≥0∞}
    {dY : Y → Y → ℝ≥0∞} [hdX : LawvereMetric.IsLawvereMetric dX]
    (hdY : LawvereMetric.IsLawvereMetric dY) (hsep : LawvereMetric.IsSeparated dY) (f : X → Y)
    (hf : LawvereMetric.IsNonExpansive dX dY f) :
    ∃! g : LawvereCondensation dX → Y,
      LawvereMetric.IsNonExpansive (condensationDist dX) dY g ∧
        g ∘ toLawvereCondensation dX = f :=
  ⟨lawvereCondensationLift hdY hsep f hf,
    ⟨isNonExpansive_lawvereCondensationLift hdY hsep f hf, rfl⟩,
    fun _ ⟨_, hg⟩ ↦ funext fun q ↦ LawvereCondensation.induction_on q fun x ↦ congrFun hg x⟩

/-- Canonical bijection identifying the Lawvere condensation of `preorderLawvereDist` with
`Antisymmetrization α (· ≤ ·)`. -/
@[expose] noncomputable def lawvereCondensationPreorderEquiv (α : Type*) [Preorder α] :
    @LawvereCondensation α (preorderLawvereDist (α := α))
      (isLawvereMetric_preorderLawvereDist α) ≃ Antisymmetrization α (· ≤ ·) where
  toFun := Quotient.lift (toAntisymmetrization (· ≤ ·)) fun a b ⟨hab, hba⟩ ↦
    (toAntisymmetrization_eq (· ≤ ·) a b).mpr
      ⟨(preorderLawvereDist_eq_zero_iff a b).mp hab,
       (preorderLawvereDist_eq_zero_iff b a).mp hba⟩
  invFun := Quotient.lift (toLawvereCondensation (preorderLawvereDist (α := α)))
    fun a b ⟨hab, hba⟩ ↦
      (toLawvereCondensation_eq_iff (preorderLawvereDist (α := α)) a b).mpr
        ⟨(preorderLawvereDist_eq_zero_iff a b).mpr hab,
         (preorderLawvereDist_eq_zero_iff b a).mpr hba⟩
  left_inv q := LawvereCondensation.induction_on q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl

@[simp] theorem lawvereCondensationPreorderEquiv_mk (α : Type*) [Preorder α] (a : α) :
    lawvereCondensationPreorderEquiv α
        (toLawvereCondensation (preorderLawvereDist (α := α)) a) =
      toAntisymmetrization (· ≤ ·) a := rfl

@[simp] theorem lawvereCondensationPreorderEquiv_symm_mk (α : Type*) [Preorder α] (a : α) :
    (lawvereCondensationPreorderEquiv α).symm (toAntisymmetrization (· ≤ ·) a) =
      toLawvereCondensation (preorderLawvereDist (α := α)) a := rfl

/-- `lawvereCondensationPreorderEquiv α` is an isometry. -/
theorem isIsometry_lawvereCondensationPreorderEquiv (α : Type*) [Preorder α] :
    LawvereMetric.IsIsometry
      (@condensationDist α (preorderLawvereDist (α := α))
        (isLawvereMetric_preorderLawvereDist α))
      (preorderLawvereDist (α := Antisymmetrization α (· ≤ ·)))
      (lawvereCondensationPreorderEquiv α) := fun q₁ q₂ ↦
  LawvereCondensation.induction_on q₁ fun a ↦ LawvereCondensation.induction_on q₂ fun b ↦ by
    change preorderLawvereDist (toAntisymmetrization (· ≤ ·) a)
        (toAntisymmetrization (· ≤ ·) b) =
      @condensationDist α _ (isLawvereMetric_preorderLawvereDist α)
        (toLawvereCondensation _ a) (toLawvereCondensation _ b)
    rw [condensationDist_mk]
    classical by_cases hab : a ≤ b
    · have hq : toAntisymmetrization (· ≤ ·) a ≤ toAntisymmetrization (· ≤ ·) b := hab
      rw [preorderLawvereDist_of_le hq, preorderLawvereDist_of_le hab]
    · have hq : ¬ toAntisymmetrization (· ≤ ·) a ≤ toAntisymmetrization (· ≤ ·) b := hab
      rw [preorderLawvereDist_of_not_le hq, preorderLawvereDist_of_not_le hab]

/-- Order isomorphism identifying the specialization poset of `LawvereCondensation
(preorderLawvereDist)` with `Antisymmetrization α (· ≤ ·)`. -/
@[expose] noncomputable def lawvereCondensationPreorderOrderIso (α : Type*) [Preorder α] :
    @OrderIso
      (@LawvereCondensation α (preorderLawvereDist (α := α))
        (isLawvereMetric_preorderLawvereDist α))
      (Antisymmetrization α (· ≤ ·))
      (@LawvereMetric.specializationPartialOrder _
        (@condensationDist α (preorderLawvereDist (α := α))
          (isLawvereMetric_preorderLawvereDist α))
        (@isLawvereMetric_condensationDist α (preorderLawvereDist (α := α))
          (isLawvereMetric_preorderLawvereDist α))
        (@isSeparated_condensationDist α (preorderLawvereDist (α := α))
          (isLawvereMetric_preorderLawvereDist α))).toLE
      (@instPartialOrderAntisymmetrization α _).toLE where
  toEquiv := lawvereCondensationPreorderEquiv α
  map_rel_iff' {q₁ q₂} := LawvereCondensation.induction_on q₁ fun a ↦
    LawvereCondensation.induction_on q₂ fun b ↦ by
      change toAntisymmetrization (· ≤ ·) a ≤ toAntisymmetrization (· ≤ ·) b ↔
        @condensationDist α _ (isLawvereMetric_preorderLawvereDist α)
          (toLawvereCondensation _ a) (toLawvereCondensation _ b) = 0
      rw [condensationDist_mk, toAntisymmetrization_le_toAntisymmetrization_iff,
        preorderLawvereDist_eq_zero_iff]

end LawvereCondensationSection

/-! ### 4. Aho–Garey–Ullman Transitive Reduction Uniqueness -/

section TransitiveReductionUniqueness

/-- Direct proof of acyclicity of `D.condensation` via `antisymReachOrderIsoSCC D`. -/
theorem isAcyclic_condensation_via_antisymReachOrderIsoSCC {V : Type*} (D : Digraph V) :
    D.condensation.IsAcyclic := by
  let _ := reachPreorder D; intro C hCC
  obtain ⟨x, hx⟩ := (@OrderIso.surjective _ _
    (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLE _
    (antisymReachOrderIsoSCC D)) C
  rw [← hx, transGen_condensation_apply_antisymReachOrderIsoSCC_iff] at hCC; exact lt_irrefl x hCC

private lemma reflTransGen_loopless_of_reflTransGen {W : Type*} {H : Digraph W}
    {u v : W} (h : Relation.ReflTransGen H.Adj u v) :
    Relation.ReflTransGen H.loopless.Adj u v := by
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    rcases eq_or_ne x y with rfl | hne
    · exact ih
    · exact ih.tail ⟨hxy, hne⟩

/-- **Aho–Garey–Ullman Core Inclusion Lemma**: in any acyclic digraph `E`,
`Digraph.minimalEdges E` is contained in *every* digraph `H` on `W` having the same
reflexive-transitive reachability relation as `E`. -/
theorem minimalEdges_le_of_isAcyclic_of_reachable_iff {W : Type*} {E H : Digraph W}
    (hE : E.IsAcyclic)
    (hreach : ∀ u v : W, Digraph.Reachable H u v ↔ Digraph.Reachable E u v) :
    Digraph.minimalEdges E ≤ H := by
  intro u v huv; rw [Digraph.minimalEdges_adj] at huv
  have hne : u ≠ v := hE.isLoopless.ne_of_adj huv.1
  have hHuv := reflTransGen_loopless_of_reflTransGen
    (Digraph.reachable_iff.mp ((hreach u v).mpr (Digraph.Reachable.single huv.1)))
  rcases Relation.ReflTransGen.cases_head hHuv with rfl | ⟨w, huw, hwv⟩
  · exact (hne rfl).elim
  · obtain ⟨huw_adj, huw_ne⟩ := (Digraph.loopless_adj H u w).mp huw
    have hHwv : Digraph.Reachable H w v :=
      Digraph.reachable_iff.mpr (Relation.ReflTransGen.mono (fun _ _ h ↦ h.1) _ _ hwv)
    rcases eq_or_ne w v with rfl | hwv_ne
    · exact huw_adj
    · exact (huv.2 ⟨w, huw_ne.symm, hwv_ne,
        (hreach u w).mp (Digraph.Reachable.single huw_adj), (hreach w v).mp hHwv⟩).elim

/-- On any finite acyclic digraph `E`, `Digraph.minimalEdges E` is the unique minimum-`arcSet.ncard`
digraph having the same reflexive-transitive reachability relation as `E`. -/
theorem minimalEdges_arcSet_ncard_min_of_finite_isAcyclic {W : Type*} [Finite W]
    {E H : Digraph W} (hE : E.IsAcyclic)
    (hreach : ∀ u v : W, Digraph.Reachable H u v ↔ Digraph.Reachable E u v) :
    (Digraph.minimalEdges E).arcSet.ncard ≤ H.arcSet.ncard ∧
      (H.arcSet.ncard ≤ (Digraph.minimalEdges E).arcSet.ncard → H = Digraph.minimalEdges E) := by
  have hle := minimalEdges_le_of_isAcyclic_of_reachable_iff hE hreach
  have hsub : (Digraph.minimalEdges E).arcSet ⊆ H.arcSet := fun _ hp ↦ hle hp
  have hfin : H.arcSet.Finite := Set.toFinite _
  refine ⟨Set.ncard_le_ncard hsub hfin, fun hcard ↦ ?_⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard hfin
  ext u v; exact (Digraph.mem_arcSet_iff (p := (u, v))).symm.trans
    ((congrArg ((u, v) ∈ ·) heq.symm).to_iff.trans (Digraph.mem_arcSet_iff (p := (u, v))))

/-- `Finset.card` / `Digraph.arcCount` version of minimum-arc uniqueness on finite acyclic
digraphs. -/
theorem minimalEdges_arcCount_min_of_fintype_isAcyclic {W : Type*} [Fintype W]
    {E H : Digraph W} [DecidableRel (Digraph.minimalEdges E).Adj] [DecidableRel H.Adj]
    (hE : E.IsAcyclic)
    (hreach : ∀ u v : W, Digraph.Reachable H u v ↔ Digraph.Reachable E u v) :
    #{p : W × W | (Digraph.minimalEdges E).Adj p.1 p.2} ≤ #{p : W × W | H.Adj p.1 p.2} ∧
      (#{p : W × W | H.Adj p.1 p.2} ≤ #{p : W × W | (Digraph.minimalEdges E).Adj p.1 p.2} →
        H = Digraph.minimalEdges E) := by
  have hnc := minimalEdges_arcSet_ncard_min_of_finite_isAcyclic hE hreach
  rwa [← Digraph.arcCount_eq_ncard, Digraph.arcCount_eq_card_filter,
    ← Digraph.arcCount_eq_ncard, Digraph.arcCount_eq_card_filter] at hnc

/-- For any finite digraph `D`, `D.condensation` is acyclic, has a unique transitive reduction,
and that reduction is the unique minimum-`arcSet.ncard` reachability-equivalent digraph. -/
theorem finite_condensation_unique_transitiveReduction_and_minArcs {V : Type*} [Finite V]
    (D : Digraph V) :
    (∃! H : Digraph (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩),
      Digraph.IsDigraphTransitiveReduction D.condensation H) ∧
      (∀ H : Digraph (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩),
        (∀ C₁ C₂, Digraph.Reachable H C₁ C₂ ↔ Digraph.Reachable D.condensation C₁ C₂) →
        (Digraph.minimalEdges D.condensation).arcSet.ncard ≤ H.arcSet.ncard ∧
          (H.arcSet.ncard ≤ (Digraph.minimalEdges D.condensation).arcSet.ncard →
            H = Digraph.minimalEdges D.condensation)) := by
  have _ : Finite (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) :=
    Finite.of_surjective _ (@Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩)
  let _ := Fintype.ofFinite (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)
  have hacyc := isAcyclic_condensation_via_antisymReachOrderIsoSCC D
  exact ⟨Digraph.existsUnique_isDigraphTransitiveReduction_of_boundedWalkLength
      (Digraph.isBoundedWalkLength_card_of_finite_of_isAcyclic hacyc),
    fun H hreach ↦ minimalEdges_arcSet_ncard_min_of_finite_isAcyclic hacyc hreach⟩

/-- **Aho–Garey–Ullman Transitive Reduction Uniqueness Theorem**: packages Hasse cover
uniqueness for interval-finite antisymmetrizations, acyclicity of `D.condensation`, unique
`IsDigraphTransitiveReduction` for finite condensations, and unique `arcSet.ncard` and
`Finset.card` minimality. -/
theorem preorderInterval_transitiveReduction_uniqueness :
    (∀ {α : Type u} [Preorder α],
      Order.IsIntervalFinite (Antisymmetrization α (· ≤ ·)) →
      Order.IsTransitiveReduction (· < · : Antisymmetrization α (· ≤ ·) → _ → Prop) (· ⋖ ·) ∧
        (∀ F, Order.IsTransitiveReduction
          (· < · : Antisymmetrization α (· ≤ ·) → _ → Prop) F → F = (· ⋖ ·)) ∧
        Digraph.IsDigraphTransitiveReduction
          (⟨(· < ·)⟩ : Digraph (Antisymmetrization α (· ≤ ·))) ⟨(· ⋖ ·)⟩ ∧
        (∀ H, Digraph.IsDigraphTransitiveReduction
          (⟨(· < ·)⟩ : Digraph (Antisymmetrization α (· ≤ ·))) H → H = ⟨(· ⋖ ·)⟩)) ∧
    (∀ {V : Type u} (D : Digraph V), D.condensation.IsAcyclic) ∧
    (∀ {V : Type u} [Finite V] (D : Digraph V),
      (∃! H : Digraph (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩),
        Digraph.IsDigraphTransitiveReduction D.condensation H) ∧
      (∀ H : Digraph (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩),
        (∀ C₁ C₂, Digraph.Reachable H C₁ C₂ ↔ Digraph.Reachable D.condensation C₁ C₂) →
        (Digraph.minimalEdges D.condensation).arcSet.ncard ≤ H.arcSet.ncard ∧
          (H.arcSet.ncard ≤ (Digraph.minimalEdges D.condensation).arcSet.ncard →
            H = Digraph.minimalEdges D.condensation))) ∧
    (∀ {V : Type u} (D : Digraph V)
      [Fintype (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)]
      [DecidableRel (Digraph.minimalEdges D.condensation).Adj]
      (H : Digraph (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)) [DecidableRel H.Adj],
      (∀ C₁ C₂, Digraph.Reachable H C₁ C₂ ↔ Digraph.Reachable D.condensation C₁ C₂) →
      #{p : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ ×
          @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ |
        (Digraph.minimalEdges D.condensation).Adj p.1 p.2} ≤
        #{p : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ ×
            @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ | H.Adj p.1 p.2} ∧
        (#{p : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ ×
            @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ | H.Adj p.1 p.2} ≤
          #{p : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ ×
              @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ |
            (Digraph.minimalEdges D.condensation).Adj p.1 p.2} →
          H = Digraph.minimalEdges D.condensation)) := by
  refine ⟨fun {_} _ hfin ↦ ?_, fun {_} D ↦ isAcyclic_condensation_via_antisymReachOrderIsoSCC D,
    fun {_} _ D ↦ finite_condensation_unique_transitiveReduction_and_minArcs D,
    fun {_} D _ _ H _ hreach ↦ ?_⟩
  · have h3 := Digraph.isDigraphTransitiveReduction_lt_covBy_of_isIntervalFinite hfin
    exact ⟨Order.covBy_isTransitiveReduction_of_isIntervalFinite hfin,
      fun _ hF ↦ Order.eq_covBy_of_isTransitiveReduction hF, h3.1, h3.2⟩
  · exact minimalEdges_arcCount_min_of_fintype_isAcyclic
      (isAcyclic_condensation_via_antisymReachOrderIsoSCC D) hreach

/-- **Cyclic non-uniqueness witness**: the complete loopless digraph on `Fin 3` admits two
distinct 3-cycle transitive reductions `C₁` (`0 → 1 → 2 → 0`) and `C₂` (`0 → 2 → 1 → 0`), both
of minimum arc count `3`. -/
theorem completeFin3_cyclic_nonunique_transitiveReduction_witness :
    let K₃ : Digraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toDigraph
    let C₁ : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
    let C₂ : Digraph (Fin 3) := ⟨fun u v ↦ u = v + 1⟩
    Digraph.IsDigraphTransitiveReduction K₃ C₁ ∧
      Digraph.IsDigraphTransitiveReduction K₃ C₂ ∧
      C₁ ≠ C₂ ∧ C₁.arcSet.ncard = 3 ∧ C₂.arcSet.ncard = 3 ∧
      (∀ H : Digraph (Fin 3),
        (∀ u v, Digraph.Reachable H u v ↔ Digraph.Reachable K₃ u v) → 3 ≤ H.arcSet.ncard) := by
  let K₃ : Digraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toDigraph
  let C₁ : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  let C₂ : Digraph (Fin 3) := ⟨fun u v ↦ u = v + 1⟩
  have hK₃ : ∀ u v : Fin 3, Digraph.Reachable K₃ u v := fun u v ↦ (eq_or_ne u v).elim
    (fun h ↦ h ▸ Digraph.reachable_refl K₃ _)
    fun hne ↦ Digraph.Reachable.single ((SimpleGraph.toDigraph_adj _ u v).mpr hne)
  have hC₁_reach : ∀ u v : Fin 3, Digraph.Reachable C₁ u v ↔ Digraph.Reachable K₃ u v := fun u v ↦
    ⟨fun _ ↦ hK₃ u v, fun _ ↦ by
      rw [Digraph.reachable_iff]
      fin_cases u <;> fin_cases v <;> first
        | exact .refl | exact .single (by decide)
        | exact (Relation.ReflTransGen.single (by decide : C₁.Adj 0 1)).tail (by decide)
        | exact (Relation.ReflTransGen.single (by decide : C₁.Adj 1 2)).tail (by decide)
        | exact (Relation.ReflTransGen.single (by decide : C₁.Adj 2 0)).tail (by decide)⟩
  have hTR₁ : Digraph.IsDigraphTransitiveReduction K₃ C₁ := by
    rw [Digraph.isDigraphTransitiveReduction_iff]
    refine ⟨fun u v h ↦ ?_, hC₁_reach, fun H' hle hreach' ↦ le_antisymm hle fun u v huv ↦ ?_⟩
    · rw [SimpleGraph.toDigraph_adj]; simp only [SimpleGraph.top_adj]
      rintro rfl; exact absurd h (by fin_cases u <;> decide)
    · rcases Relation.ReflTransGen.cases_head
          (Digraph.reachable_iff.mp ((hreach' u v).mpr (hK₃ u v))) with rfl | ⟨w, huw, -⟩
      · exact absurd huv (by fin_cases u <;> decide)
      · have hw1 : C₁.Adj u w := hle huw
        exact ((by change w = u + 1 at hw1; change v = u + 1 at huv
                   exact hw1.trans huv.symm : w = v) ▸ huw)
  have hC₂_eq : C₂ = C₁.reverse := by ext u v; rfl
  have hK₃_rev : K₃ = K₃.reverse := (SimpleGraph.reverse_toDigraph (⊤ : SimpleGraph (Fin 3))).symm
  have hTR₂ : Digraph.IsDigraphTransitiveReduction K₃ C₂ := by
    rw [hC₂_eq, hK₃_rev]; exact Digraph.isDigraphTransitiveReduction_reverse hTR₁
  have hmin : ∀ H : Digraph (Fin 3),
      (∀ u v, Digraph.Reachable H u v ↔ Digraph.Reachable K₃ u v) → 3 ≤ H.arcSet.ncard := by
    intro H hH
    have hout : ∀ u : Fin 3, 1 ≤ H.outDegree u := fun u ↦ by
      apply Nat.succ_le_of_lt; rw [Digraph.outDegree_pos_iff]
      rcases Relation.ReflTransGen.cases_head
          (Digraph.reachable_iff.mp ((hH u (u + 1)).mpr (hK₃ u (u + 1)))) with heq | ⟨w, huw, -⟩
      · exact False.elim ((by fin_cases u <;> decide : u ≠ u + 1) heq)
      · exact ⟨w, huw⟩
    rw [← Digraph.arcCount_eq_ncard, ← Digraph.sum_outDegree_eq_arcCount]
    exact (by decide : 3 = ∑ _u : Fin 3, 1).trans_le (Finset.sum_le_sum fun u _ ↦ hout u)
  have hne : C₁ ≠ C₂ :=
    fun h ↦ absurd (congrArg (fun D : Digraph (Fin 3) ↦ D.Adj 0 1) h) (by decide)
  have hc1 : C₁.arcSet.ncard = 3 := by
    classical rw [← Digraph.arcCount_eq_ncard, Digraph.arcCount_eq_card_filter]; decide
  have hc2 : C₂.arcSet.ncard = 3 := by
    rw [hC₂_eq, ← Digraph.arcCount_eq_ncard, Digraph.arcCount_reverse,
      Digraph.arcCount_eq_ncard, hc1]
  exact ⟨hTR₁, hTR₂, hne, hc1, hc2, hmin⟩

/-- Explicit 4-element block preorder `{0, 1} < 2 < 3` on `Fin 4`. -/
@[expose, instance_reducible] def fin4BlockPreorder : Preorder (Fin 4) where
  le a b := (if a.1 ≤ 1 then (0 : ℕ) else a.1) ≤ (if b.1 ≤ 1 then (0 : ℕ) else b.1)
  lt a b := (if a.1 ≤ 1 then (0 : ℕ) else a.1) < (if b.1 ≤ 1 then (0 : ℕ) else b.1)
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := by omega

/-- **Finite 4-element block preorder witness**: `fin4BlockPreorder` collapses `{0, 1}` into one
block in `Antisymmetrization (Fin 4) (· ≤ ·) ≃o Fin 3` and has 2 Hasse cover arcs in the unique
transitive reduction of its condensation (dropping `[0] → [3]`). -/
theorem fin4BlockPreorder_transitiveReduction_witness :
    let P : Preorder (Fin 4) := fin4BlockPreorder
    let hP : IsPreorder (Fin 4) P.le := { refl := P.le_refl, trans := P.le_trans }
    let Q := @Antisymmetrization (Fin 4) P.le hP
    let toQ : Fin 4 → Q := @toAntisymmetrization (Fin 4) P.le hP
    (toQ 0 = toQ 1 ∧ toQ 0 < toQ 2 ∧ toQ 2 < toQ 3 ∧ ¬ (toQ 0 ⋖ toQ 3)) ∧
      Nonempty (@OrderIso Q (Fin 3)
        (@instPartialOrderAntisymmetrization (Fin 4) P).toLE inferInstance) ∧
      (let D : Digraph (Fin 4) := ⟨P.le⟩
       D.condensation.IsAcyclic ∧
         (∃! H : Digraph (@Quiver.StronglyConnectedComponent (Fin 4) ⟨D.AdjHom⟩),
           Digraph.IsDigraphTransitiveReduction D.condensation H) ∧
         (Digraph.minimalEdges D.condensation).arcSet.ncard = 2) := by
  let P : Preorder (Fin 4) := fin4BlockPreorder
  let hP : IsPreorder (Fin 4) P.le := { refl := P.le_refl, trans := P.le_trans }
  let Q := @Antisymmetrization (Fin 4) P.le hP
  let toQ : Fin 4 → Q := @toAntisymmetrization (Fin 4) P.le hP
  have h01 : toQ 0 = toQ 1 :=
    (@toAntisymmetrization_eq (Fin 4) P.le hP 0 1).mpr ⟨by decide, by decide⟩
  have h02 : toQ 0 < toQ 2 :=
    (@toAntisymmetrization_lt_toAntisymmetrization_iff (Fin 4) 0 2 P).mpr (by decide)
  have h23 : toQ 2 < toQ 3 :=
    (@toAntisymmetrization_lt_toAntisymmetrization_iff (Fin 4) 2 3 P).mpr (by decide)
  let fn : Fin 4 → Fin 3 := fun a ↦ if a.1 ≤ 1 then 0 else if a.1 = 2 then 1 else 2
  let iso : @OrderIso Q (Fin 3)
      (@instPartialOrderAntisymmetrization (Fin 4) P).toLE inferInstance :=
    { toFun := @Quotient.lift (Fin 4) (Fin 3) (@AntisymmRel.setoid (Fin 4) P.le hP) fn
        fun a b ⟨hab, hba⟩ ↦ by fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd hab (by decide) | exact absurd hba (by decide)
      invFun := fun i ↦ if i = 0 then toQ 0 else if i = 1 then toQ 2 else toQ 3
      left_inv q := Quotient.inductionOn' q fun a ↦ by
        rcases a with ⟨n, hn⟩
        match n with | 0 | 2 | 3 => rfl | 1 => change toQ 0 = toQ 1; exact h01 | n + 4 => omega
      right_inv i := by fin_cases i <;> rfl
      map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂' q₁ q₂ fun a b ↦ by
        change fn a ≤ fn b ↔ P.le a b; fin_cases a <;> fin_cases b <;> decide }
  let D : Digraph (Fin 4) := ⟨P.le⟩
  have hpair := finite_condensation_unique_transitiveReduction_and_minArcs D
  have hrt : ∀ a b : Fin 4, Relation.ReflTransGen D.Adj a b ↔ P.le a b := fun a b ↦
    ⟨fun h ↦ by
      induction h with
      | refl => exact P.le_refl _
      | tail _ hxy ih => exact P.le_trans _ _ _ ih hxy, fun h ↦ .single h⟩
  let isoSCC : @OrderIso (@Quiver.StronglyConnectedComponent (Fin 4) ⟨D.AdjHom⟩) (Fin 3)
      inferInstance inferInstance :=
    { toFun := @Quotient.lift (Fin 4) (Fin 3) (@Quiver.stronglyConnectedSetoid (Fin 4) ⟨D.AdjHom⟩)
        fn fun a b h ↦ by
          have hab := (hrt a b).mp (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1)
          have hba := (hrt b a).mp (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2)
          fin_cases a <;> fin_cases b <;>
            first | rfl | exact absurd hab (by decide) | exact absurd hba (by decide)
      invFun := fun i ↦ @Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩
        (if i = 0 then 0 else if i = 1 then 2 else 3)
      left_inv C := by
        obtain ⟨a, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective _ ⟨D.AdjHom⟩ C
        change (fun i ↦ @Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩
            (if i = 0 then 0 else if i = 1 then 2 else 3)) (fn a) =
          @Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩ a
        fin_cases a
        · rfl
        · exact (Digraph.stronglyConnectedComponent_mk_eq_mk_iff (D := D)).mpr
            ⟨.single (show P.le 0 1 by decide), .single (show P.le 1 0 by decide)⟩
        · rfl
        · rfl
      right_inv i := by fin_cases i <;> rfl
      map_rel_iff' {C₁ C₂} := by
        obtain ⟨a, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective _ ⟨D.AdjHom⟩ C₁
        obtain ⟨b, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective _ ⟨D.AdjHom⟩ C₂
        change fn a ≤ fn b ↔ @Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩ a ≤
          @Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩ b
        rw [Digraph.stronglyConnectedComponent_mk_le_mk_iff, hrt]
        fin_cases a <;> fin_cases b <;> decide }
  have hDadj : ∀ X Y : @Quiver.StronglyConnectedComponent (Fin 4) ⟨D.AdjHom⟩,
      D.condensation.Adj X Y ↔ isoSCC X < isoSCC Y := fun X Y ↦ by
    rw [Digraph.condensation_adj]
    refine ⟨fun ⟨hne, u, v, hu, hv, huv⟩ ↦ lt_of_le_of_ne (isoSCC.monotone
        (by rw [← hu, ← hv]
            exact Digraph.stronglyConnectedComponent_mk_le_mk_iff.mpr (.single huv)))
        (fun h ↦ hne (isoSCC.injective h)), fun hlt ↦ ?_⟩
    obtain ⟨u, hu⟩ := @Quiver.StronglyConnectedComponent.mk_surjective _ ⟨D.AdjHom⟩ X
    obtain ⟨v, hv⟩ := @Quiver.StronglyConnectedComponent.mk_surjective _ ⟨D.AdjHom⟩ Y
    exact ⟨fun heq ↦ lt_irrefl _ (heq ▸ hlt), u, v, hu, hv,
      (hrt u v).mp (Digraph.stronglyConnectedComponent_mk_le_mk_iff.mp
        (isoSCC.le_iff_le.mp (by rw [hu, hv]; exact hlt.le)))⟩
  have hR : ∀ X Y, Digraph.Reachable D.condensation X Y ↔ isoSCC X ≤ isoSCC Y := fun X Y ↦ by
    rw [Digraph.reachable_iff, Digraph.reflTransGen_condensation_iff_le, isoSCC.le_iff_le]
  have hadj_symm : ∀ i j : Fin 3,
      (Digraph.minimalEdges D.condensation).Adj (isoSCC.symm i) (isoSCC.symm j) ↔
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := fun i j ↦ by
    rw [Digraph.minimalEdges_adj, hDadj, isoSCC.apply_symm_apply, isoSCC.apply_symm_apply]
    refine ⟨fun ⟨hlt, hno⟩ ↦ ?_, fun h ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> try exact absurd hlt (by decide)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact (hno ⟨isoSCC.symm 1, isoSCC.symm.injective.ne (by decide),
          isoSCC.symm.injective.ne (by decide), (hR _ _).mpr (by simp),
          (hR _ _).mpr (by simp)⟩).elim
      · exact Or.inr ⟨rfl, rfl⟩
    · refine ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide, ?_⟩
      rintro ⟨W, h0, h1, h0W, hW1⟩
      rw [hR, isoSCC.apply_symm_apply] at h0W hW1
      have : isoSCC W ≠ i := fun heq ↦ h0 (isoSCC.symm_apply_eq.mpr heq.symm).symm
      have : isoSCC W ≠ j := fun heq ↦ h1 (isoSCC.symm_apply_eq.mpr heq.symm).symm
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hncard2 : (Digraph.minimalEdges D.condensation).arcSet.ncard = 2 := by
    have himg : (Digraph.minimalEdges D.condensation).arcSet =
        {(isoSCC.symm 0, isoSCC.symm 1), (isoSCC.symm 1, isoSCC.symm 2)} := by
      ext ⟨C₁, C₂⟩
      rw [← isoSCC.symm_apply_apply C₁, ← isoSCC.symm_apply_apply C₂, Digraph.mem_arcSet_iff,
        hadj_symm, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq,
        isoSCC.symm.injective.eq_iff, isoSCC.symm.injective.eq_iff,
        isoSCC.symm.injective.eq_iff, isoSCC.symm.injective.eq_iff]
    rw [himg, Set.ncard_pair fun h ↦ by have h01' := congrArg (fun p ↦ isoSCC p.1) h; simp at h01']
  exact ⟨⟨h01, h02, h23, fun h ↦ h.2 h02 h23⟩, ⟨iso⟩,
    isAcyclic_condensation_via_antisymReachOrderIsoSCC D, hpair.1, hncard2⟩

/-- Non-interval-finite non-existence witness: `Antisymmetrization ℚ (· ≤ ·)` is not
interval-finite, and `(· < · : ℚ → ℚ → Prop)` admits neither a relational nor a digraph
transitive reduction. -/
theorem rat_nonIntervalFinite_no_transitiveReduction_witness :
    ¬ Order.IsIntervalFinite (Antisymmetrization ℚ (· ≤ ·)) ∧
      (¬ ∃ F : ℚ → ℚ → Prop, Order.IsTransitiveReduction (· < ·) F) ∧
      (¬ ∃ H : Digraph ℚ, Digraph.IsDigraphTransitiveReduction (⟨(· < ·)⟩ : Digraph ℚ) H) := by
  have hnot_fin : ¬ Order.IsIntervalFinite (Antisymmetrization ℚ (· ≤ ·)) := by
    intro hfin; rw [Order.isIntervalFinite_iff] at hfin
    let f : ℕ → Antisymmetrization ℚ (· ≤ ·) :=
      fun n ↦ toAntisymmetrization (· ≤ ·) (1 / ((n : ℚ) + 2))
    have hfinIcc := hfin (toAntisymmetrization (· ≤ ·) (0 : ℚ))
      (toAntisymmetrization (· ≤ ·) (1 : ℚ))
      (toAntisymmetrization_lt_toAntisymmetrization_iff.mpr (by norm_num))
    have hsub : Set.range f ⊆
        Set.Icc (toAntisymmetrization (· ≤ ·) (0 : ℚ)) (toAntisymmetrization (· ≤ ·) (1 : ℚ)) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨toAntisymmetrization_le_toAntisymmetrization_iff.mpr (by positivity),
        toAntisymmetrization_le_toAntisymmetrization_iff.mpr
          (div_le_one_of_le₀ (by norm_cast; omega) (by positivity))⟩
    have hinj : Function.Injective f := fun m n hmn ↦ by
      have heq := congrArg (partialOrderAntisymIso ℚ) hmn
      rw [partialOrderAntisymIso_apply_mk, partialOrderAntisymIso_apply_mk, one_div, one_div] at heq
      exact Nat.cast_injective (add_right_cancel (inv_injective heq))
    exact (Set.infinite_range_of_injective hinj) (hfinIcc.subset hsub)
  have hno_digraph : ¬ ∃ H : Digraph ℚ,
      Digraph.IsDigraphTransitiveReduction (⟨(· < ·)⟩ : Digraph ℚ) H := by
    rintro ⟨H, hTR⟩; rw [Digraph.isDigraphTransitiveReduction_iff] at hTR
    rcases Relation.ReflTransGen.cases_head
        (Digraph.reachable_iff.mp ((hTR.2.1 0 1).mpr (Digraph.Reachable.single (by norm_num)))) with
      heq | ⟨z, h0z, _⟩
    · norm_num at heq
    · obtain ⟨w, h0w, hwz⟩ := exists_between (hTR.1 h0z : (0 : ℚ) < z)
      let H' : Digraph ℚ := Digraph.deleteEdge H 0 z
      have hHlt : ∀ {x y : ℚ}, Relation.TransGen H.Adj x y → x < y := fun hxy ↦ by
        induction hxy with | single h1 => exact hTR.1 h1 | tail _ h2 ih => exact ih.trans (hTR.1 h2)
      have hH'_reach : ∀ u v : ℚ, Digraph.Reachable H' u v ↔
          Digraph.Reachable (⟨(· < ·)⟩ : Digraph ℚ) u v := fun u v ↦
        ((Digraph.reachable_deleteEdge_iff_exists_between
            (fun v hv ↦ lt_irrefl v (hHlt hv)) h0z).mpr
          ⟨w, h0w.ne', hwz.ne, (hTR.2.1 0 w).mpr (Digraph.Reachable.single h0w),
            (hTR.2.1 w z).mpr (Digraph.Reachable.single hwz)⟩ u v).trans (hTR.2.1 u v)
      have hnot : ¬ H'.Adj 0 z := fun h ↦ (Digraph.deleteEdge_adj H 0 z 0 z).mp h |>.2 ⟨rfl, rfl⟩
      rw [hTR.2.2 H' (Digraph.deleteEdge_le H 0 z) hH'_reach] at hnot; exact hnot h0z
  exact ⟨hnot_fin, Order.not_exists_isTransitiveReduction_of_denselyOrdered
    (by norm_num : (0 : ℚ) < 1), hno_digraph⟩

end TransitiveReductionUniqueness

end Order.PreorderRollerMacNeille

end
