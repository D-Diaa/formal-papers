module

public import PaperLib.CategoryTheory.Enriched.Poset.Category
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Poset-Enriched Specializations: Preorders, Lawvere Metrics, Ultrametrics, and Extended Groups

This module formalizes the canonical specializations of `PCat`, `PFunctor`, functor categories,
presheaves, copresheaves, and the enriched Yoneda and co-Yoneda embeddings over the four main
families of symmetric monoidal closed complete lattices (`boolSMC` / `propSMC`,
`ennrealLawvereSMC` / `enatLawvereSMC`, `ennrealCartSMC` / `enatCartSMC`, and `extGroupSMC K`).

## Main declarations

* **Truth-value bases (`boolSMC`, `propSMC`)**: `CategoryTheory.PosetEnriched.PCat.ofPreorderProp`,
  `CategoryTheory.PosetEnriched.PCat.ofPreorderBool`,
  `CategoryTheory.PosetEnriched.boolFunctorEquivOrderHom`,
  `CategoryTheory.PosetEnriched.propFunctorEquivOrderHom`,
  `CategoryTheory.PosetEnriched.boolPresheafOrderIsoLowerSet`,
  `CategoryTheory.PosetEnriched.boolOpCopresheafOrderIsoUpperSet`,
  `CategoryTheory.PosetEnriched.propPresheafOrderIsoLowerSet`,
  `CategoryTheory.PosetEnriched.propOpCopresheafOrderIsoUpperSet`, and Yoneda/co-Yoneda
  identifications with principal lower/upper sets `LowerSet.Iic` and `UpperSet.Ici`.
* **Lawvere metric bases (`ennrealLawvereSMC`, `enatLawvereSMC`)**:
  `CategoryTheory.PosetEnriched.PCat.ofPseudoEMetricSpace`,
  `CategoryTheory.PosetEnriched.lawvereCat_id_eq_zero`,
  `CategoryTheory.PosetEnriched.lawvereCat_triangle`,
  `CategoryTheory.PosetEnriched.lawvereFunctorEquivLipschitzWith`,
  `CategoryTheory.PosetEnriched.lawvereFunctor_isFullyFaithful_iff_isometry`,
  `CategoryTheory.PosetEnriched.lawvereFunctor_isIso_iff_isometry_bijective`,
  `CategoryTheory.PosetEnriched.lawvereFunctor_canLe_iff`,
  `CategoryTheory.PosetEnriched.lawvereFunCat_hom`,
  `CategoryTheory.PosetEnriched.lawvereYoneda_edist_eq`,
  `CategoryTheory.PosetEnriched.lawvereCoYoneda_edist_eq`, and the symmetric Fréchet/Katětov
  representation `CategoryTheory.PosetEnriched.frechet_edist_eq_iSup_abs`.
* **Ultrametric bases (`ennrealCartSMC`, `enatCartSMC`)**:
  `CategoryTheory.PosetEnriched.PCat.ofUltrametric`,
  `CategoryTheory.PosetEnriched.ultrametricCat_id_eq_zero`,
  `CategoryTheory.PosetEnriched.ultrametricCat_triangle_max`,
  `CategoryTheory.PosetEnriched.ultrametricPresheafCat_hom`,
  `CategoryTheory.PosetEnriched.ultrametricYoneda_hom_eq`,
  `CategoryTheory.PosetEnriched.ultrametricCoYoneda_hom_eq`.
* **Two-sided extended ordered-group bases (`extGroupSMC K`)**:
  `CategoryTheory.PosetEnriched.extCat_id_le_iff`,
  `CategoryTheory.PosetEnriched.extCat_comp_le_iff`,
  `CategoryTheory.PosetEnriched.extCat_hom_self_eq_zero_or_bot`,
  `CategoryTheory.PosetEnriched.extFunctor_map_le_iff`,
  `CategoryTheory.PosetEnriched.extFunctor_canLe_iff`,
  `CategoryTheory.PosetEnriched.extSelfCat_hom`,
  `CategoryTheory.PosetEnriched.extSelfCat_hom_coe_self`,
  `CategoryTheory.PosetEnriched.extSelfCat_hom_bot_self`,
  `CategoryTheory.PosetEnriched.extSelfCat_hom_top_self`,
  `CategoryTheory.PosetEnriched.extFunCat_hom`,
  `CategoryTheory.PosetEnriched.extPresheaf_map_le_iff`,
  `CategoryTheory.PosetEnriched.extCopresheaf_map_le_iff`,
  `CategoryTheory.PosetEnriched.extPresheafCat_hom`,
  `CategoryTheory.PosetEnriched.extOpCopresheafCat_hom`,
  `CategoryTheory.PosetEnriched.extYoneda_hom_eq`,
  `CategoryTheory.PosetEnriched.extCoYoneda_hom_eq`.
-/

@[expose] public section

universe u v v₁ v₂

namespace CategoryTheory.PosetEnriched

open CategoryTheory OrderDual
open scoped ENNReal

/-! ### 1. Truth-value bases (`boolSMC` and `propSMC`) -/

section TruthValueBases

/-- View any preordered type `α` as a `propSMC`-enriched category with `hom a b := (a ≤ b)`. -/
def PCat.ofPreorderProp (α : Type v) [Preorder α] : PCat.{0, v} propSMC.toSymMonPoset where
  Ob := α
  hom a b := a ≤ b
  comp_le _ _ _ h := h.1.trans h.2
  id_le a _ := le_refl a

/-- Evaluation of `(PCat.ofPreorderProp α).hom`. -/
@[simp]
theorem PCat.ofPreorderProp_hom (α : Type v) [Preorder α] (a b : α) :
    (PCat.ofPreorderProp α).hom a b = (a ≤ b) :=
  rfl

/-- View any preordered type `α` as a `boolSMC`-enriched category using `decide` on `(· ≤ ·)`. -/
def PCat.ofPreorderBool (α : Type v) [Preorder α] [DecidableRel (α := α) (· ≤ ·)] :
    PCat.{0, v} boolSMC.toSymMonPoset where
  Ob := α
  hom a b := decide (a ≤ b)
  comp_le a b c := by
    change (decide (a ≤ b) && decide (b ≤ c)) ≤ decide (a ≤ c)
    intro h
    rw [Bool.and_eq_true] at h
    exact decide_eq_true ((of_decide_eq_true h.1).trans (of_decide_eq_true h.2))
  id_le a := by
    change true ≤ decide (a ≤ a)
    simp

/-- Evaluation of `(PCat.ofPreorderBool α).hom`. -/
@[simp]
theorem PCat.ofPreorderBool_hom (α : Type v) [Preorder α] [DecidableRel (α := α) (· ≤ ·)]
    (a b : α) : (PCat.ofPreorderBool α).hom a b = decide (a ≤ b) :=
  rfl

/-- `PFunctor`s between `boolSMC`-categories coincide with monotone maps `OrderHom` on their
underlying preorders `toPreorder`. -/
def boolFunctorEquivOrderHom (A : PCat.{0, v₁} boolSMC.toSymMonPoset)
    (B : PCat.{0, v₂} boolSMC.toSymMonPoset) :
    PFunctor A B ≃ (let _ := A.toPreorder; let _ := B.toPreorder; A.Ob →o B.Ob) :=
  let _ := A.toPreorder; let _ := B.toPreorder
  { toFun := fun F ↦
      { toFun := F.obj
        monotone' := fun a a' h ↦ (A.toPreorder_le_iff a a' |>.mp h).trans (F.map_le a a') }
    invFun := fun f ↦
      { obj := f.toFun
        map_le := fun a a' ↦ by
          change A.hom a a' ≤ B.hom (f a) (f a')
          cases h : A.hom a a'
          · exact Bool.false_le _
          · exact f.monotone' (by change boolSMC.unit ≤ A.hom a a'; simp [h]) }
    left_inv := fun F ↦ by ext a; rfl
    right_inv := fun f ↦ by ext a; rfl }

/-- Evaluation of `boolFunctorEquivOrderHom` on objects. -/
@[simp]
theorem boolFunctorEquivOrderHom_apply (A : PCat.{0, v₁} boolSMC.toSymMonPoset)
    (B : PCat.{0, v₂} boolSMC.toSymMonPoset) (F : PFunctor A B) (a : A.Ob) :
    (let _ := A.toPreorder; let _ := B.toPreorder; (boolFunctorEquivOrderHom A B F) a) =
      F.obj a :=
  rfl

/-- `PFunctor`s between `propSMC`-categories coincide with monotone maps `OrderHom` on their
underlying preorders `toPreorder`. -/
def propFunctorEquivOrderHom (A : PCat.{0, v₁} propSMC.toSymMonPoset)
    (B : PCat.{0, v₂} propSMC.toSymMonPoset) :
    PFunctor A B ≃ (let _ := A.toPreorder; let _ := B.toPreorder; A.Ob →o B.Ob) :=
  let _ := A.toPreorder; let _ := B.toPreorder
  { toFun := fun F ↦
      { toFun := F.obj
        monotone' := fun a a' h ↦ (A.toPreorder_le_iff a a' |>.mp h).trans (F.map_le a a') }
    invFun := fun f ↦
      { obj := f.toFun
        map_le := fun a a' h ↦ f.monotone' (fun _ ↦ h) trivial }
    left_inv := fun F ↦ by ext a; rfl
    right_inv := fun f ↦ by ext a; rfl }

/-- Evaluation of `propFunctorEquivOrderHom` on objects. -/
@[simp]
theorem propFunctorEquivOrderHom_apply (A : PCat.{0, v₁} propSMC.toSymMonPoset)
    (B : PCat.{0, v₂} propSMC.toSymMonPoset) (F : PFunctor A B) (a : A.Ob) :
    (let _ := A.toPreorder; let _ := B.toPreorder; (propFunctorEquivOrderHom A B F) a) =
      F.obj a :=
  rfl

/-- Over `boolSMC`, `F.CanLe G` is pointwise inequality in `B.toPreorder`. -/
theorem boolFunctor_canLe_iff (A : PCat.{0, v₁} boolSMC.toSymMonPoset)
    (B : PCat.{0, v₂} boolSMC.toSymMonPoset) (F G : PFunctor A B) :
    let _ := B.toPreorder
    F.CanLe G ↔ ∀ a : A.Ob, F.obj a ≤ G.obj a :=
  Iff.rfl

/-- Over `propSMC`, `F.CanLe G` is pointwise inequality in `B.toPreorder`. -/
theorem propFunctor_canLe_iff (A : PCat.{0, v₁} propSMC.toSymMonPoset)
    (B : PCat.{0, v₂} propSMC.toSymMonPoset) (F G : PFunctor A B) :
    let _ := B.toPreorder
    F.CanLe G ↔ ∀ a : A.Ob, F.obj a ≤ G.obj a :=
  Iff.rfl

/-- Over `boolSMC`, presheaves on `A` form a poset order-isomorphic to `LowerSet A.Ob` (with
respect to `A.toPreorder`). -/
noncomputable def boolPresheafOrderIsoLowerSet (A : PCat.{0, v} boolSMC.toSymMonPoset) :
    let _ := A.toPreorder
    Presheaf boolSMC A ≃o LowerSet A.Ob :=
  let _ := A.toPreorder
  { toFun := fun P ↦
      ⟨{a : A.Ob | (P.obj a : Bool) = true}, fun {a b} hba ha ↦ by
        let pa : Bool := P.obj a
        let pb : Bool := P.obj b
        have hle : A.hom b a ≤ boolSMC.ihom pa pb := P.map_le a b
        have hba' : A.hom b a = true := by
          have hba1 : true ≤ A.hom b a := hba
          cases hx : A.hom b a
          · rw [hx] at hba1; exact absurd hba1 (by decide)
          · rfl
        have ha' : pa = true := ha
        rw [boolSMC_ihom, hba', ha'] at hle
        cases hpb : pb
        · rw [hpb] at hle; exact absurd hle (by decide)
        · exact hpb⟩
    invFun := fun L ↦ by
      classical
      exact
        { obj := fun a ↦ decide (a ∈ L)
          map_le := fun a b ↦ by
            change A.hom b a ≤ boolSMC.ihom (decide (a ∈ L)) (decide (b ∈ L))
            rw [boolSMC_ihom]
            cases hba : A.hom b a
            · exact Bool.false_le _
            · by_cases ha : (a : A.Ob) ∈ L
              · have hle : @LE.le A.Ob A.toPreorder.toLE b a := by
                  change boolSMC.unit ≤ A.hom b a; simp [hba]
                have hb : (b : A.Ob) ∈ L := L.lower hle ha
                rw [show decide ((b : A.Ob) ∈ L) = true from decide_eq_true hb]
                cases decide ((a : A.Ob) ∈ L) <;> simp
              · rw [show decide ((a : A.Ob) ∈ L) = false from decide_eq_false ha]
                simp }
    left_inv := fun P ↦ by
      classical
      ext a
      change decide ((P.obj a : Bool) = true) = (P.obj a : Bool)
      cases (P.obj a : Bool) <;> simp
    right_inv := fun L ↦ by
      classical
      exact @LowerSet.ext A.Ob A.toPreorder.toLE _ _
        (Set.ext fun a ↦ by change decide (a ∈ L) = true ↔ a ∈ L; simp)
    map_rel_iff' := by
      intro P Q
      change ({a : A.Ob | (P.obj a : Bool) = true} : Set A.Ob) ⊆
          {a : A.Ob | (Q.obj a : Bool) = true} ↔ P ≤ Q
      rw [PFunctor.le_iff_canLe, selfCat_canLe_iff]
      constructor
      · intro h a
        cases hp : (P.obj a : Bool)
        · exact Bool.false_le _
        · have hq : (Q.obj a : Bool) = true := h hp
          change true ≤ (Q.obj a : Bool)
          rw [hq]
      · intro h a ha
        have hle : @LE.le Bool _ (P.obj a) (Q.obj a) := h a
        have ha' : (P.obj a : Bool) = true := ha
        rw [ha'] at hle
        cases hq : (Q.obj a : Bool)
        · rw [hq] at hle; exact absurd hle (by decide)
        · exact hq }

/-- Under `boolPresheafOrderIsoLowerSet A`, the Yoneda image `yonedaObj boolSMC A b` corresponds
to the principal lower set `LowerSet.Iic b`. -/
@[simp]
theorem boolPresheafOrderIsoLowerSet_yonedaObj (A : PCat.{0, v} boolSMC.toSymMonPoset) (b : A.Ob) :
    let _ := A.toPreorder
    boolPresheafOrderIsoLowerSet A (yonedaObj boolSMC A b) = LowerSet.Iic b := by
  let _ := A.toPreorder
  refine @LowerSet.ext A.Ob A.toPreorder.toLE _ _ (Set.ext fun a ↦ ?_)
  dsimp [boolPresheafOrderIsoLowerSet]
  change A.hom a b = true ↔ true ≤ A.hom a b
  cases A.hom a b <;> decide

/-- Over `boolSMC`, the dual of copresheaves `(Copresheaf boolSMC A)ᵒᵈ` (representing
`opCopresheafCat boolSMC A`) is order-isomorphic to `UpperSet A.Ob` (which Mathlib orders by
reverse inclusion). -/
noncomputable def boolOpCopresheafOrderIsoUpperSet (A : PCat.{0, v} boolSMC.toSymMonPoset) :
    let _ := A.toPreorder
    (Copresheaf boolSMC A)ᵒᵈ ≃o UpperSet A.Ob :=
  let _ := A.toPreorder
  { toFun := fun Q ↦
      ⟨{a : A.Ob | ((ofDual Q).obj a : Bool) = true}, fun {a b} hab ha ↦ by
        let qa : Bool := (ofDual Q).obj a
        let qb : Bool := (ofDual Q).obj b
        have hle : A.hom a b ≤ boolSMC.ihom qa qb := (ofDual Q).map_le a b
        have hab' : A.hom a b = true := by
          have hab1 : true ≤ A.hom a b := hab
          cases hx : A.hom a b
          · rw [hx] at hab1; exact absurd hab1 (by decide)
          · rfl
        have ha' : qa = true := ha
        rw [boolSMC_ihom, hab', ha'] at hle
        cases hqb : qb
        · rw [hqb] at hle; exact absurd hle (by decide)
        · exact hqb⟩
    invFun := fun U ↦ toDual <| by
      classical
      exact
        { obj := fun a ↦ decide (a ∈ U)
          map_le := fun a b ↦ by
            change A.hom a b ≤ boolSMC.ihom (decide (a ∈ U)) (decide (b ∈ U))
            rw [boolSMC_ihom]
            cases hab : A.hom a b
            · exact Bool.false_le _
            · by_cases ha : a ∈ U
              · have hle : @LE.le A.Ob A.toPreorder.toLE a b := by
                  change boolSMC.unit ≤ A.hom a b; simp [hab]
                have hb : b ∈ U := U.upper hle ha
                simp [decide_eq_true hb]
              · simp [decide_eq_false ha] }
    left_inv := fun Q ↦ by
      classical
      refine congrArg toDual ?_
      ext a
      change decide (((ofDual Q).obj a : Bool) = true) = ((ofDual Q).obj a : Bool)
      cases ((ofDual Q).obj a : Bool) <;> simp
    right_inv := fun U ↦ by
      classical
      exact @UpperSet.ext A.Ob A.toPreorder.toLE _ _
        (Set.ext fun a ↦ by change decide (a ∈ U) = true ↔ a ∈ U; simp)
    map_rel_iff' := by
      intro Q R
      change ({a : A.Ob | ((ofDual R).obj a : Bool) = true} : Set A.Ob) ⊆
          {a : A.Ob | ((ofDual Q).obj a : Bool) = true} ↔ Q ≤ R
      rw [← ofDual_le_ofDual, PFunctor.le_iff_canLe, selfCat_canLe_iff]
      constructor
      · intro h a
        cases hr : ((ofDual R).obj a : Bool)
        · exact Bool.false_le _
        · have hq : ((ofDual Q).obj a : Bool) = true := h hr
          change true ≤ ((ofDual Q).obj a : Bool)
          rw [hq]
      · intro h a ha
        have hle : @LE.le Bool _ ((ofDual R).obj a) ((ofDual Q).obj a) := h a
        have ha' : ((ofDual R).obj a : Bool) = true := ha
        rw [ha'] at hle
        cases hq : ((ofDual Q).obj a : Bool)
        · rw [hq] at hle; exact absurd hle (by decide)
        · exact hq }

/-- Under `boolOpCopresheafOrderIsoUpperSet A`, `toDual (coYonedaObj boolSMC A a)` corresponds to
the principal upper set `UpperSet.Ici a`. -/
@[simp]
theorem boolOpCopresheafOrderIsoUpperSet_coYonedaObj (A : PCat.{0, v} boolSMC.toSymMonPoset)
    (a : A.Ob) :
    let _ := A.toPreorder
    boolOpCopresheafOrderIsoUpperSet A (toDual (coYonedaObj boolSMC A a)) = UpperSet.Ici a := by
  let _ := A.toPreorder
  refine @UpperSet.ext A.Ob A.toPreorder.toLE _ _ (Set.ext fun b ↦ ?_)
  dsimp [boolOpCopresheafOrderIsoUpperSet]
  change A.hom a b = true ↔ true ≤ A.hom a b
  cases A.hom a b <;> decide

/-- Over `propSMC`, presheaves on `A` form a poset order-isomorphic to `LowerSet A.Ob` (without
any decidability assumption). -/
def propPresheafOrderIsoLowerSet (A : PCat.{0, v} propSMC.toSymMonPoset) :
    let _ := A.toPreorder
    Presheaf propSMC A ≃o LowerSet A.Ob :=
  let _ := A.toPreorder
  { toFun := fun P ↦
      ⟨{a : A.Ob | (P.obj a : Prop)}, fun {_ _} hba ha ↦ P.map_le _ _ (hba trivial) ha⟩
    invFun := fun L ↦
      { obj := fun a ↦ a ∈ L
        map_le := fun _ _ hba ha ↦ L.lower (fun _ ↦ hba) ha }
    left_inv := fun P ↦ by ext a; exact propext ⟨fun h ↦ h, fun h ↦ h⟩
    right_inv := fun L ↦ @LowerSet.ext A.Ob A.toPreorder.toLE _ _ (Set.ext fun _ ↦ Iff.rfl)
    map_rel_iff' := by
      intro P Q
      change ({a : A.Ob | (P.obj a : Prop)} : Set A.Ob) ⊆
          {a : A.Ob | (Q.obj a : Prop)} ↔ P ≤ Q
      rw [PFunctor.le_iff_canLe, selfCat_canLe_iff]
      exact ⟨fun h a ha ↦ h ha, fun h a ha ↦ h a ha⟩ }

/-- Under `propPresheafOrderIsoLowerSet A`, `yonedaObj propSMC A b` corresponds to
`LowerSet.Iic b`. -/
@[simp]
theorem propPresheafOrderIsoLowerSet_yonedaObj (A : PCat.{0, v} propSMC.toSymMonPoset) (b : A.Ob) :
    let _ := A.toPreorder
    propPresheafOrderIsoLowerSet A (yonedaObj propSMC A b) = LowerSet.Iic b := by
  let _ := A.toPreorder
  refine @LowerSet.ext A.Ob A.toPreorder.toLE _ _ (Set.ext fun a ↦ ?_)
  dsimp [propPresheafOrderIsoLowerSet]
  change (A.hom a b : Prop) ↔ (True → A.hom a b)
  exact ⟨fun h _ ↦ h, fun h ↦ h trivial⟩

/-- Over `propSMC`, `(Copresheaf propSMC A)ᵒᵈ` is order-isomorphic to `UpperSet A.Ob`. -/
def propOpCopresheafOrderIsoUpperSet (A : PCat.{0, v} propSMC.toSymMonPoset) :
    let _ := A.toPreorder
    (Copresheaf propSMC A)ᵒᵈ ≃o UpperSet A.Ob :=
  let _ := A.toPreorder
  { toFun := fun Q ↦
      ⟨{a : A.Ob | ((ofDual Q).obj a : Prop)},
        fun {_ _} hab ha ↦ (ofDual Q).map_le _ _ (hab trivial) ha⟩
    invFun := fun U ↦ toDual
      { obj := fun a ↦ a ∈ U
        map_le := fun _ _ hab ha ↦ U.upper (fun _ ↦ hab) ha }
    left_inv := fun Q ↦ by
      refine congrArg toDual ?_
      ext a
      exact propext ⟨fun h ↦ h, fun h ↦ h⟩
    right_inv := fun U ↦ @UpperSet.ext A.Ob A.toPreorder.toLE _ _ (Set.ext fun _ ↦ Iff.rfl)
    map_rel_iff' := by
      intro Q R
      change ({a : A.Ob | ((ofDual R).obj a : Prop)} : Set A.Ob) ⊆
          {a : A.Ob | ((ofDual Q).obj a : Prop)} ↔ Q ≤ R
      rw [← ofDual_le_ofDual, PFunctor.le_iff_canLe, selfCat_canLe_iff]
      exact ⟨fun h a ha ↦ h ha, fun h a ha ↦ h a ha⟩ }

/-- Under `propOpCopresheafOrderIsoUpperSet A`, `toDual (coYonedaObj propSMC A a)` corresponds to
`UpperSet.Ici a`. -/
@[simp]
theorem propOpCopresheafOrderIsoUpperSet_coYonedaObj (A : PCat.{0, v} propSMC.toSymMonPoset)
    (a : A.Ob) :
    let _ := A.toPreorder
    propOpCopresheafOrderIsoUpperSet A (toDual (coYonedaObj propSMC A a)) = UpperSet.Ici a := by
  let _ := A.toPreorder
  refine @UpperSet.ext A.Ob A.toPreorder.toLE _ _ (Set.ext fun b ↦ ?_)
  dsimp [propOpCopresheafOrderIsoUpperSet]
  change (A.hom a b : Prop) ↔ (True → A.hom a b)
  exact ⟨fun h _ ↦ h, fun h ↦ h trivial⟩

end TruthValueBases

/-! ### 2. Lawvere metric bases (`ennrealLawvereSMC` and `enatLawvereSMC`) -/

section LawvereMetricBases

/-- View any `PseudoEMetricSpace` (in particular any `EMetricSpace`, `PseudoMetricSpace`, or
`MetricSpace`) as a Lawvere metric space (`PCat ennrealLawvereSMC.toSymMonPoset`). -/
noncomputable def PCat.ofPseudoEMetricSpace (α : Type v) [PseudoEMetricSpace α] :
    PCat.{0, v} ennrealLawvereSMC.toSymMonPoset where
  Ob := α
  hom x y := toDual (edist x y)
  comp_le x y z := toDual_le_toDual.mpr (edist_triangle x y z)
  id_le x := toDual_le_toDual.mpr (edist_self x).le

/-- The distance between points in `PCat.ofPseudoEMetricSpace α` equals `edist`. -/
@[simp]
theorem PCat.ofPseudoEMetricSpace_hom (α : Type v) [PseudoEMetricSpace α] (x y : α) :
    ofDual ((PCat.ofPseudoEMetricSpace α).hom x y) = edist x y :=
  rfl

/-- In any Lawvere metric space (`PCat ennrealLawvereSMC.toSymMonPoset`), self-distance is `0`. -/
theorem lawvereCat_id_eq_zero (A : PCat.{0, v} ennrealLawvereSMC.toSymMonPoset) (a : A.Ob) :
    ofDual (A.hom a a) = 0 :=
  le_antisymm (toDual_le_toDual.mp (A.id_le a)) bot_le

/-- Triangle inequality in any Lawvere metric space (`PCat ennrealLawvereSMC.toSymMonPoset`). -/
theorem lawvereCat_triangle (A : PCat.{0, v} ennrealLawvereSMC.toSymMonPoset) (a b c : A.Ob) :
    ofDual (A.hom a c) ≤ ofDual (A.hom a b) + ofDual (A.hom b c) :=
  A.comp_le a b c

/-- Functors between `PCat.ofPseudoEMetricSpace` spaces coincide with `1`-Lipschitz
(`LipschitzWith 1`) maps. -/
def lawvereFunctorEquivLipschitzWith (α : Type v₁) (β : Type v₂)
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] :
    PFunctor (PCat.ofPseudoEMetricSpace α) (PCat.ofPseudoEMetricSpace β) ≃
      { f : α → β // LipschitzWith 1 f } where
  toFun F := ⟨F.obj, LipschitzWith.of_edist_le fun x y ↦ F.map_le x y⟩
  invFun f :=
    { obj := f.1
      map_le := fun x y ↦ toDual_le_toDual.mpr (by simpa using f.2.edist_le_mul x y) }
  left_inv F := by ext x; rfl
  right_inv f := by ext x; rfl

/-- Evaluation of `lawvereFunctorEquivLipschitzWith`. -/
@[simp]
theorem lawvereFunctorEquivLipschitzWith_apply (α : Type v₁) (β : Type v₂)
    [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (F : PFunctor (PCat.ofPseudoEMetricSpace α) (PCat.ofPseudoEMetricSpace β)) :
    (lawvereFunctorEquivLipschitzWith α β F).1 = F.obj :=
  rfl

/-- Over `PseudoEMetricSpace`s, fully faithful Lawvere functors are precisely isometries. -/
theorem lawvereFunctor_isFullyFaithful_iff_isometry {α : Type v₁} {β : Type v₂}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (F : PFunctor (PCat.ofPseudoEMetricSpace α) (PCat.ofPseudoEMetricSpace β)) :
    F.IsFullyFaithful ↔ @Isometry α β _ _ F.obj := by
  rw [PFunctor.isFullyFaithful_iff]
  constructor
  · intro h x y
    exact congrArg (fun u : ℝ≥0∞ᵒᵈ ↦ ofDual u) (h x y).symm
  · intro h x y
    exact congrArg toDual (h x y).symm

/-- Over `PseudoEMetricSpace`s, Lawvere category isomorphisms are surjective isometries. -/
theorem lawvereFunctor_isIso_iff_isometry_bijective {α : Type v₁} {β : Type v₂}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (F : PFunctor (PCat.ofPseudoEMetricSpace α) (PCat.ofPseudoEMetricSpace β)) :
    F.IsIso ↔ @Isometry α β _ _ F.obj ∧ Function.Bijective F.obj := by
  rw [F.isIso_iff_isFullyFaithful_and_bijective, lawvereFunctor_isFullyFaithful_iff_isometry]

/-- In any Lawvere metric space, `F.CanLe G` holds iff `d(F a, G a) = 0` for all `a`. -/
theorem lawvereFunctor_canLe_iff (A : PCat.{0, v₁} ennrealLawvereSMC.toSymMonPoset)
    (B : PCat.{0, v₂} ennrealLawvereSMC.toSymMonPoset) (F G : PFunctor A B) :
    F.CanLe G ↔ ∀ a : A.Ob, ofDual (B.hom (F.obj a) (G.obj a)) = 0 := by
  simp only [PFunctor.canLe_iff, ennrealLawvereSMC_unit]
  exact forall_congr' fun a ↦ ⟨fun h ↦ le_antisymm (toDual_le_toDual.mp h) bot_le,
    fun h ↦ toDual_le_toDual.mpr h.le⟩

/-- Self-enrichment distance in `ennrealLawvereSMC.selfCat`: `d(x, y) = y ∸ x`. -/
@[simp]
theorem lawvereSelfCat_hom (x y : ℝ≥0∞ᵒᵈ) :
    ofDual (ennrealLawvereSMC.selfCat.hom x y) = ofDual y - ofDual x :=
  rfl

/-- Hom-distance in a Lawvere functor category `A.funCat B` is the supremum `⨆ a, d_B(F a, G a)`. -/
theorem lawvereFunCat_hom (A : PCat.{0, v₁} ennrealLawvereSMC.toSymMonPoset)
    (B : PCat.{0, v₂} ennrealLawvereSMC.toSymMonPoset) (F G : PFunctor A B) :
    ofDual ((A.funCat B).hom F G) = ⨆ a : A.Ob, ofDual (B.hom (F.obj a) (G.obj a)) := by
  change ofDual (⨅ a : A.Ob, B.hom (F.obj a) (G.obj a)) = _
  rw [ofDual_iInf]

/-- Presheaves `P : Presheaf ennrealLawvereSMC A` satisfy `P a ≤ P b + d(a, b)`. -/
theorem lawverePresheaf_map_le_iff (A : PCat.{0, v} ennrealLawvereSMC.toSymMonPoset)
    (P : Presheaf ennrealLawvereSMC A) (a b : A.Ob) :
    (A.hom a b ≤ ennrealLawvereSMC.ihom (P.obj b) (P.obj a)) ↔
      @ofDual ℝ≥0∞ (P.obj a) ≤ @ofDual ℝ≥0∞ (P.obj b) + ofDual (A.hom a b) := by
  change @ofDual ℝ≥0∞ (P.obj a) - @ofDual ℝ≥0∞ (P.obj b) ≤ ofDual (A.hom a b) ↔ _
  exact tsub_le_iff_left

/-- Copresheaves `Q : Copresheaf ennrealLawvereSMC A` satisfy `Q b ≤ Q a + d(a, b)`. -/
theorem lawvereCopresheaf_map_le_iff (A : PCat.{0, v} ennrealLawvereSMC.toSymMonPoset)
    (Q : Copresheaf ennrealLawvereSMC A) (a b : A.Ob) :
    (A.hom a b ≤ ennrealLawvereSMC.ihom (Q.obj a) (Q.obj b)) ↔
      @ofDual ℝ≥0∞ (Q.obj b) ≤ @ofDual ℝ≥0∞ (Q.obj a) + ofDual (A.hom a b) := by
  change @ofDual ℝ≥0∞ (Q.obj b) - @ofDual ℝ≥0∞ (Q.obj a) ≤ ofDual (A.hom a b) ↔ _
  exact tsub_le_iff_left

/-- Directed supremum metric on `presheafCat ennrealLawvereSMC A`:
`d(P, Q) = ⨆ a, (Q a ∸ P a)`. -/
theorem lawverePresheafCat_hom (A : PCat.{0, v} ennrealLawvereSMC.toSymMonPoset)
    (P Q : Presheaf ennrealLawvereSMC A) :
    ofDual ((presheafCat ennrealLawvereSMC A).hom P Q) =
      ⨆ a : A.Ob, (@ofDual ℝ≥0∞ (Q.obj a) - @ofDual ℝ≥0∞ (P.obj a)) :=
  lawvereFunCat_hom A.op ennrealLawvereSMC.selfCat P Q

/-- Directed supremum metric on `opCopresheafCat ennrealLawvereSMC A`:
`d(Q, R) = ⨆ a, (Q a ∸ R a)`. -/
theorem lawvereOpCopresheafCat_hom (A : PCat.{0, v} ennrealLawvereSMC.toSymMonPoset)
    (Q R : Copresheaf ennrealLawvereSMC A) :
    ofDual ((opCopresheafCat ennrealLawvereSMC A).hom Q R) =
      ⨆ a : A.Ob, (@ofDual ℝ≥0∞ (Q.obj a) - @ofDual ℝ≥0∞ (R.obj a)) :=
  lawvereFunCat_hom A ennrealLawvereSMC.selfCat R Q

/-- Enriched Yoneda representation for Lawvere metric spaces:
`d(x, y) = ⨆ z, (d(z, y) ∸ d(z, x))`. -/
theorem lawvereYoneda_edist_eq (A : PCat.{0, v} ennrealLawvereSMC.toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) = ⨆ z : A.Ob, (ofDual (A.hom z y) - ofDual (A.hom z x)) := by
  have hy := congrArg (fun u : ℝ≥0∞ᵒᵈ ↦ ofDual u)
    (yoneda_isFullyFaithful ennrealLawvereSMC A x y)
  simpa only [yoneda_obj, lawverePresheafCat_hom, yonedaObj_obj] using hy

/-- Enriched co-Yoneda representation for Lawvere metric spaces:
`d(x, y) = ⨆ z, (d(x, z) ∸ d(y, z))`. -/
theorem lawvereCoYoneda_edist_eq (A : PCat.{0, v} ennrealLawvereSMC.toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) = ⨆ z : A.Ob, (ofDual (A.hom x z) - ofDual (A.hom y z)) := by
  have hy := congrArg (fun u : ℝ≥0∞ᵒᵈ ↦ ofDual u)
    (coYoneda_isFullyFaithful ennrealLawvereSMC A x y)
  simpa only [coYoneda_obj, lawvereOpCopresheafCat_hom, coYonedaObj_obj] using hy

/-- Classical Fréchet/Katětov representation on a `PseudoMetricSpace`:
`edist x y = ⨆ z, ENNReal.ofReal |dist x z - dist y z|`. -/
theorem frechet_edist_eq_iSup_abs (α : Type v) [PseudoMetricSpace α] (x y : α) :
    edist x y = ⨆ z : α, ENNReal.ofReal |dist x z - dist y z| := by
  let A := PCat.ofPseudoEMetricSpace α
  have h1 := lawvereCoYoneda_edist_eq A x y
  have h2 := lawvereCoYoneda_edist_eq A y x
  change edist x y = ⨆ z : α, (edist x z - edist y z) at h1
  change edist y x = ⨆ z : α, (edist y z - edist x z) at h2
  refine le_antisymm ?_ (iSup_le fun z ↦ ?_)
  · rw [h1]
    refine iSup_le fun z ↦ le_iSup_of_le z ?_
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_sub _ dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · rcases le_total (dist y z) (dist x z) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), ENNReal.ofReal_sub _ dist_nonneg,
        ← edist_dist, ← edist_dist]
      exact h1 ▸ le_iSup (fun w : α ↦ edist x w - edist y w) z
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, ENNReal.ofReal_sub _ dist_nonneg,
        ← edist_dist, ← edist_dist, edist_comm x y]
      exact h2 ▸ le_iSup (fun w : α ↦ edist y w - edist x w) z

/-- In any discrete Lawvere metric space (`PCat enatLawvereSMC.toSymMonPoset`), self-distance is
`0`. -/
theorem enatCat_id_eq_zero (A : PCat.{0, v} enatLawvereSMC.toSymMonPoset) (a : A.Ob) :
    ofDual (A.hom a a) = 0 :=
  le_antisymm (toDual_le_toDual.mp (A.id_le a)) bot_le

/-- Hom-distance in a discrete Lawvere functor category `A.funCat B` is `⨆ a, d_B(F a, G a)`. -/
theorem enatFunCat_hom (A : PCat.{0, v₁} enatLawvereSMC.toSymMonPoset)
    (B : PCat.{0, v₂} enatLawvereSMC.toSymMonPoset) (F G : PFunctor A B) :
    ofDual ((A.funCat B).hom F G) = ⨆ a : A.Ob, ofDual (B.hom (F.obj a) (G.obj a)) := by
  change ofDual (⨅ a : A.Ob, B.hom (F.obj a) (G.obj a)) = _
  rw [ofDual_iInf]

/-- Enriched Yoneda representation over `enatLawvereSMC`:
`d(x, y) = ⨆ z, (d(z, y) ∸ d(z, x))`. -/
theorem enatYoneda_eq (A : PCat.{0, v} enatLawvereSMC.toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) = ⨆ z : A.Ob, (ofDual (A.hom z y) - ofDual (A.hom z x)) := by
  have hy := congrArg (fun u : ℕ∞ᵒᵈ ↦ ofDual u) (yoneda_isFullyFaithful enatLawvereSMC A x y)
  change ofDual (A.hom x y) =
    ofDual ((A.op.funCat enatLawvereSMC.selfCat).hom (yonedaObj enatLawvereSMC A x)
      (yonedaObj enatLawvereSMC A y)) at hy
  rw [enatFunCat_hom] at hy
  exact hy

/-- Enriched co-Yoneda representation over `enatLawvereSMC`:
`d(x, y) = ⨆ z, (d(x, z) ∸ d(y, z))`. -/
theorem enatCoYoneda_eq (A : PCat.{0, v} enatLawvereSMC.toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) = ⨆ z : A.Ob, (ofDual (A.hom x z) - ofDual (A.hom y z)) := by
  have hy := congrArg (fun u : ℕ∞ᵒᵈ ↦ ofDual u) (coYoneda_isFullyFaithful enatLawvereSMC A x y)
  change ofDual (A.hom x y) =
    ofDual ((A.funCat enatLawvereSMC.selfCat).hom (coYonedaObj enatLawvereSMC A y)
      (coYonedaObj enatLawvereSMC A x)) at hy
  rw [enatFunCat_hom] at hy
  exact hy

end LawvereMetricBases

/-! ### 3. Ultrametric bases (`ennrealCartSMC` and `enatCartSMC`) -/

section UltrametricBases

/-- View any `PseudoMetricSpace` with `IsUltrametricDist` as an `ennrealCartSMC`-enriched
category. -/
noncomputable def PCat.ofUltrametric (α : Type v) [PseudoMetricSpace α] [IsUltrametricDist α] :
    PCat.{0, v} ennrealCartSMC.toSymMonPoset where
  Ob := α
  hom x y := toDual (edist x y)
  comp_le x y z := by
    change max (edist x y) (edist y z) ≥ edist x z
    simp only [edist_dist, ← ENNReal.ofReal_max]
    exact ENNReal.ofReal_le_ofReal (IsUltrametricDist.dist_triangle_max x y z)
  id_le x := toDual_le_toDual.mpr (edist_self x).le

/-- The distance between points in `PCat.ofUltrametric α` equals `edist`. -/
@[simp]
theorem PCat.ofUltrametric_hom (α : Type v) [PseudoMetricSpace α] [IsUltrametricDist α]
    (x y : α) : ofDual ((PCat.ofUltrametric α).hom x y) = edist x y :=
  rfl

/-- In any extended quasi-ultrametric space (`PCat ennrealCartSMC.toSymMonPoset`), self-distance
is `0`. -/
theorem ultrametricCat_id_eq_zero (A : PCat.{0, v} ennrealCartSMC.toSymMonPoset) (a : A.Ob) :
    ofDual (A.hom a a) = 0 :=
  le_antisymm (toDual_le_toDual.mp (A.id_le a)) bot_le

/-- Strong triangle inequality `d(a, c) ≤ max (d(a, b)) (d(b, c))` in any
`ennrealCartSMC`-category. -/
theorem ultrametricCat_triangle_max (A : PCat.{0, v} ennrealCartSMC.toSymMonPoset)
    (a b c : A.Ob) : ofDual (A.hom a c) ≤ max (ofDual (A.hom a b)) (ofDual (A.hom b c)) :=
  A.comp_le a b c

/-- Presheaves `P : Presheaf ennrealCartSMC A` satisfy
`P a ≤ max (P b) (d(a, b))` (equivalently `P b < P a → P a ≤ d(a, b)`). -/
theorem ultrametricPresheaf_map_le_iff (A : PCat.{0, v} ennrealCartSMC.toSymMonPoset)
    (P : Presheaf ennrealCartSMC A) (a b : A.Ob) :
    (A.hom a b ≤ ennrealCartSMC.ihom (P.obj b) (P.obj a)) ↔
      @ofDual ℝ≥0∞ (P.obj a) ≤ max (@ofDual ℝ≥0∞ (P.obj b)) (ofDual (A.hom a b)) := by
  change (if @ofDual ℝ≥0∞ (P.obj a) ≤ @ofDual ℝ≥0∞ (P.obj b) then (0 : ℝ≥0∞)
    else @ofDual ℝ≥0∞ (P.obj a)) ≤ ofDual (A.hom a b) ↔ _
  split_ifs with h
  · exact ⟨fun _ ↦ h.trans (le_max_left _ _), fun _ ↦ bot_le⟩
  · have hlt : @ofDual ℝ≥0∞ (P.obj b) < @ofDual ℝ≥0∞ (P.obj a) := lt_of_not_ge h
    exact ⟨fun ha ↦ ha.trans (le_max_right _ _),
      fun hm ↦ (le_max_iff.mp hm).resolve_left (not_le_of_gt hlt)⟩

/-- Copresheaves `Q : Copresheaf ennrealCartSMC A` satisfy `Q b ≤ max (Q a) (d(a, b))`. -/
theorem ultrametricCopresheaf_map_le_iff (A : PCat.{0, v} ennrealCartSMC.toSymMonPoset)
    (Q : Copresheaf ennrealCartSMC A) (a b : A.Ob) :
    (A.hom a b ≤ ennrealCartSMC.ihom (Q.obj a) (Q.obj b)) ↔
      @ofDual ℝ≥0∞ (Q.obj b) ≤ max (@ofDual ℝ≥0∞ (Q.obj a)) (ofDual (A.hom a b)) := by
  change (if @ofDual ℝ≥0∞ (Q.obj b) ≤ @ofDual ℝ≥0∞ (Q.obj a) then (0 : ℝ≥0∞)
    else @ofDual ℝ≥0∞ (Q.obj b)) ≤ ofDual (A.hom a b) ↔ _
  split_ifs with h
  · exact ⟨fun _ ↦ h.trans (le_max_left _ _), fun _ ↦ bot_le⟩
  · have hlt : @ofDual ℝ≥0∞ (Q.obj a) < @ofDual ℝ≥0∞ (Q.obj b) := lt_of_not_ge h
    exact ⟨fun ha ↦ ha.trans (le_max_right _ _),
      fun hm ↦ (le_max_iff.mp hm).resolve_left (not_le_of_gt hlt)⟩

/-- Ultrametric on `presheafCat ennrealCartSMC A`:
`d(P, Q) = ⨆ a, if P a < Q a then Q a else 0`. -/
theorem ultrametricPresheafCat_hom (A : PCat.{0, v} ennrealCartSMC.toSymMonPoset)
    (P Q : Presheaf ennrealCartSMC A) :
    ofDual ((presheafCat ennrealCartSMC A).hom P Q) =
      ⨆ a : A.Ob,
        if @ofDual ℝ≥0∞ (P.obj a) < @ofDual ℝ≥0∞ (Q.obj a) then @ofDual ℝ≥0∞ (Q.obj a)
        else 0 := by
  change ofDual (⨅ a : A.Ob, ennrealCartSMC.ihom (P.obj a) (Q.obj a)) = _
  rw [ofDual_iInf]
  refine iSup_congr fun a ↦ ?_
  let pa : ℝ≥0∞ᵒᵈ := P.obj a
  let qa : ℝ≥0∞ᵒᵈ := Q.obj a
  change ofDual (ennrealCartSMC.ihom pa qa) =
    if ofDual pa < ofDual qa then ofDual qa else 0
  rw [ennrealCartSMC_ihom, ofDual_toDual]
  by_cases h : ofDual pa < ofDual qa
  · simp [h, not_le_of_gt h]
  · simp [h, not_lt.mp h]

/-- Ultrametric on `opCopresheafCat ennrealCartSMC A`:
`d(Q, R) = ⨆ a, if R a < Q a then Q a else 0`. -/
theorem ultrametricOpCopresheafCat_hom (A : PCat.{0, v} ennrealCartSMC.toSymMonPoset)
    (Q R : Copresheaf ennrealCartSMC A) :
    ofDual ((opCopresheafCat ennrealCartSMC A).hom Q R) =
      ⨆ a : A.Ob,
        if @ofDual ℝ≥0∞ (R.obj a) < @ofDual ℝ≥0∞ (Q.obj a) then @ofDual ℝ≥0∞ (Q.obj a)
        else 0 := by
  change ofDual (⨅ a : A.Ob, ennrealCartSMC.ihom (R.obj a) (Q.obj a)) = _
  rw [ofDual_iInf]
  refine iSup_congr fun a ↦ ?_
  let ra : ℝ≥0∞ᵒᵈ := R.obj a
  let qa : ℝ≥0∞ᵒᵈ := Q.obj a
  change ofDual (ennrealCartSMC.ihom ra qa) =
    if ofDual ra < ofDual qa then ofDual qa else 0
  rw [ennrealCartSMC_ihom, ofDual_toDual]
  by_cases h : ofDual ra < ofDual qa
  · simp [h, not_le_of_gt h]
  · simp [h, not_lt.mp h]

/-- Ultrametric Yoneda representation:
`d(x, y) = ⨆ z, if d(z, x) < d(z, y) then d(z, y) else 0`. -/
theorem ultrametricYoneda_hom_eq (A : PCat.{0, v} ennrealCartSMC.toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) =
      ⨆ z : A.Ob, if ofDual (A.hom z x) < ofDual (A.hom z y) then ofDual (A.hom z y) else 0 := by
  have hy := congrArg (fun u : ℝ≥0∞ᵒᵈ ↦ ofDual u) (yoneda_isFullyFaithful ennrealCartSMC A x y)
  simp only [yoneda_obj, ultrametricPresheafCat_hom, yonedaObj_obj] at hy
  exact hy

/-- Ultrametric co-Yoneda representation:
`d(x, y) = ⨆ z, if d(y, z) < d(x, z) then d(x, z) else 0`. -/
theorem ultrametricCoYoneda_hom_eq (A : PCat.{0, v} ennrealCartSMC.toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) =
      ⨆ z : A.Ob, if ofDual (A.hom y z) < ofDual (A.hom x z) then ofDual (A.hom x z) else 0 := by
  have hy := congrArg (fun u : ℝ≥0∞ᵒᵈ ↦ ofDual u) (coYoneda_isFullyFaithful ennrealCartSMC A x y)
  simp only [coYoneda_obj, ultrametricOpCopresheafCat_hom, coYonedaObj_obj] at hy
  exact hy

/-- Ultrametric Yoneda representation over `enatCartSMC`. -/
theorem enatUltrametricYoneda_hom_eq (A : PCat.{0, v} enatCartSMC.toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) =
      ⨆ z : A.Ob, if ofDual (A.hom z x) < ofDual (A.hom z y) then ofDual (A.hom z y) else 0 := by
  have hy := congrArg (fun u : ℕ∞ᵒᵈ ↦ ofDual u) (yoneda_isFullyFaithful enatCartSMC A x y)
  change ofDual (A.hom x y) =
    ofDual (⨅ z : A.Ob, enatCartSMC.ihom (A.hom z x) (A.hom z y)) at hy
  rw [ofDual_iInf] at hy
  refine hy.trans (iSup_congr fun z ↦ ?_)
  rw [enatCartSMC_ihom, ofDual_toDual]
  by_cases h : ofDual (A.hom z x) < ofDual (A.hom z y)
  · simp [h, not_le_of_gt h]
  · simp [h, not_lt.mp h]

end UltrametricBases

/-! ### 4. Two-sided extended ordered-group bases (`extGroupSMC K`) -/

section ExtendedGroupBases

variable {K : Type u} [AddCommGroup K] [ConditionallyCompleteLinearOrder K] [IsOrderedAddMonoid K]

/-- In any `(extGroupSMC K)`-category `A`, the identity law `0 ≥ d_A(a, a)` is
`ofDual (A.hom a a) ≤ 0`. -/
theorem extCat_id_le_iff (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset) (a : A.Ob) :
    (extGroupSMC K).unit ≤ A.hom a a ↔ ofDual (A.hom a a) ≤ 0 :=
  Iff.rfl

/-- In any `(extGroupSMC K)`-category `A`, the composition law is
`d_A(a, c) ≤ d_A(a, b) + d_A(b, c)`. -/
theorem extCat_comp_le_iff (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset) (a b c : A.Ob) :
    (extGroupSMC K).tensor (A.hom a b) (A.hom b c) ≤ A.hom a c ↔
      ofDual (A.hom a c) ≤ ofDual (A.hom a b) + ofDual (A.hom b c) :=
  Iff.rfl

/-- Every self-distance `d_A(a, a)` in an `(extGroupSMC K)`-category equals either `0` or `-∞`
(`⊥`), since no negative element of `K` satisfies `k ≤ k + k`. -/
theorem extCat_hom_self_eq_zero_or_bot (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset) (a : A.Ob) :
    ofDual (A.hom a a) = 0 ∨ ofDual (A.hom a a) = ⊥ := by
  have hid : ofDual (A.hom a a) ≤ 0 := A.id_le a
  have hcomp : ofDual (A.hom a a) ≤ ofDual (A.hom a a) + ofDual (A.hom a a) := A.comp_le a a a
  cases h : ofDual (A.hom a a) using WithTop.recTopCoe with
  | top =>
    rw [h] at hid
    exact absurd hid (not_le_of_gt (WithTop.coe_lt_top _))
  | coe x => cases x using WithBot.recBotCoe with
    | bot => exact Or.inr rfl
    | coe s =>
      rw [h] at hid hcomp
      have hs0 : s ≤ 0 := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hid)
      have hs2 : s ≤ s + s := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hcomp)
      have h0s : 0 ≤ s := by
        have := add_le_add_right hs2 (-s)
        simpa using this
      exact Or.inl (by rw [le_antisymm hs0 h0s]; rfl)

/-- Nonexpansiveness of a `PFunctor` between `(extGroupSMC K)`-categories in terms of `ofDual`:
`d_B(F a, F a') ≤ d_A(a, a')`. -/
theorem extFunctor_map_le_iff {A : PCat.{u, v₁} (extGroupSMC K).toSymMonPoset}
    {B : PCat.{u, v₂} (extGroupSMC K).toSymMonPoset} (F : PFunctor A B) :
    (∀ a a' : A.Ob, A.hom a a' ≤ B.hom (F.obj a) (F.obj a')) ↔
      ∀ a a' : A.Ob, ofDual (B.hom (F.obj a) (F.obj a')) ≤ ofDual (A.hom a a') :=
  Iff.rfl

/-- Full faithfulness of a `PFunctor` between `(extGroupSMC K)`-categories:
`d_A(a, a') = d_B(F a, F a')`. -/
theorem extFunctor_isFullyFaithful_iff {A : PCat.{u, v₁} (extGroupSMC K).toSymMonPoset}
    {B : PCat.{u, v₂} (extGroupSMC K).toSymMonPoset} (F : PFunctor A B) :
    F.IsFullyFaithful ↔
      ∀ a a' : A.Ob, ofDual (A.hom a a') = ofDual (B.hom (F.obj a) (F.obj a')) := by
  simp only [PFunctor.isFullyFaithful_iff]
  exact forall₂_congr fun a a' ↦
    ⟨fun h ↦ congrArg (fun x : (WithTop (WithBot K))ᵒᵈ ↦ ofDual x) h, fun h ↦ congrArg toDual h⟩

/-- Canonical ordering `F.CanLe G` between `(extGroupSMC K)`-functors:
`∀ a, d_B(F a, G a) ≤ 0`. -/
theorem extFunctor_canLe_iff {A : PCat.{u, v₁} (extGroupSMC K).toSymMonPoset}
    {B : PCat.{u, v₂} (extGroupSMC K).toSymMonPoset} (F G : PFunctor A B) :
    F.CanLe G ↔ ∀ a : A.Ob, ofDual (B.hom (F.obj a) (G.obj a)) ≤ 0 :=
  Iff.rfl

/-- Distance in `(extGroupSMC K).selfCat` is `extSub (ofDual y) (ofDual x)`. -/
@[simp]
theorem extSelfCat_hom (x y : (WithTop (WithBot K))ᵒᵈ) :
    ofDual ((extGroupSMC K).selfCat.hom x y) = extSub (ofDual y) (ofDual x) :=
  rfl

/-- Self-distance of any finite scalar `s : K` in `(extGroupSMC K).selfCat` is `0`. -/
theorem extSelfCat_hom_coe_self (s : K) :
    ofDual ((extGroupSMC K).selfCat.hom (toDual ((s : WithBot K) : WithTop (WithBot K)))
      (toDual ((s : WithBot K) : WithTop (WithBot K)))) = 0 := by
  let x : (WithTop (WithBot K))ᵒᵈ := toDual ((s : WithBot K) : WithTop (WithBot K))
  change ofDual ((extGroupSMC K).ihom x x) = 0
  rw [extGroupSMC_ihom, ofDual_toDual, ofDual_toDual, extSub_coe_coe, sub_self]
  rfl

/-- Self-distance of `-∞` (`⊥`) in `(extGroupSMC K).selfCat` is `-∞` (`⊥`). -/
theorem extSelfCat_hom_bot_self :
    ofDual ((extGroupSMC K).selfCat.hom (toDual (⊥ : WithTop (WithBot K)))
      (toDual (⊥ : WithTop (WithBot K)))) = ⊥ := by
  let x : (WithTop (WithBot K))ᵒᵈ := toDual (⊥ : WithTop (WithBot K))
  change ofDual ((extGroupSMC K).ihom x x) = ⊥
  rw [extGroupSMC_ihom, ofDual_toDual, ofDual_toDual, extSub_bot_left]

/-- Self-distance of `+∞` (`⊤`) in `(extGroupSMC K).selfCat` is `-∞` (`⊥`). -/
theorem extSelfCat_hom_top_self :
    ofDual ((extGroupSMC K).selfCat.hom (toDual (⊤ : WithTop (WithBot K)))
      (toDual (⊤ : WithTop (WithBot K)))) = ⊥ := by
  let x : (WithTop (WithBot K))ᵒᵈ := toDual (⊤ : WithTop (WithBot K))
  change ofDual ((extGroupSMC K).ihom x x) = ⊥
  rw [extGroupSMC_ihom, ofDual_toDual, ofDual_toDual, extSub_top]

/-- Sup-distance in the functor `(extGroupSMC K)`-category `A.funCat B`:
`d(F, G) = ⨆ a, d_B(F a, G a)`. -/
theorem extFunCat_hom (A : PCat.{u, v₁} (extGroupSMC K).toSymMonPoset)
    (B : PCat.{u, v₂} (extGroupSMC K).toSymMonPoset) (F G : PFunctor A B) :
    ofDual ((A.funCat B).hom F G) = ⨆ a : A.Ob, ofDual (B.hom (F.obj a) (G.obj a)) := by
  change ofDual (⨅ a : A.Ob, B.hom (F.obj a) (G.obj a)) = _
  rw [ofDual_iInf]

/-- Presheaves `P : Presheaf (extGroupSMC K) A` satisfy `extSub (P a) (P b) ≤ d_A(a, b)`. -/
theorem extPresheaf_map_le_iff (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset)
    (P : Presheaf (extGroupSMC K) A) (a b : A.Ob) :
    (A.hom a b ≤ (extGroupSMC K).ihom (P.obj b) (P.obj a)) ↔
      extSub (@ofDual (WithTop (WithBot K)) (P.obj a))
        (@ofDual (WithTop (WithBot K)) (P.obj b)) ≤ ofDual (A.hom a b) :=
  Iff.rfl

/-- Equivalent additive form of `extPresheaf_map_le_iff`: `P a ≤ P b + d_A(a, b)`. -/
theorem extPresheaf_map_le_add_iff (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset)
    (P : Presheaf (extGroupSMC K) A) (a b : A.Ob) :
    (A.hom a b ≤ (extGroupSMC K).ihom (P.obj b) (P.obj a)) ↔
      @ofDual (WithTop (WithBot K)) (P.obj a) ≤
        ofDual (A.hom a b) + @ofDual (WithTop (WithBot K)) (P.obj b) :=
  extSub_le_iff_le_add

/-- Copresheaves `Q : Copresheaf (extGroupSMC K) A` satisfy `extSub (Q b) (Q a) ≤ d_A(a, b)`. -/
theorem extCopresheaf_map_le_iff (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset)
    (Q : Copresheaf (extGroupSMC K) A) (a b : A.Ob) :
    (A.hom a b ≤ (extGroupSMC K).ihom (Q.obj a) (Q.obj b)) ↔
      extSub (@ofDual (WithTop (WithBot K)) (Q.obj b))
        (@ofDual (WithTop (WithBot K)) (Q.obj a)) ≤ ofDual (A.hom a b) :=
  Iff.rfl

/-- Equivalent additive form of `extCopresheaf_map_le_iff`: `Q b ≤ Q a + d_A(a, b)`. -/
theorem extCopresheaf_map_le_add_iff (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset)
    (Q : Copresheaf (extGroupSMC K) A) (a b : A.Ob) :
    (A.hom a b ≤ (extGroupSMC K).ihom (Q.obj a) (Q.obj b)) ↔
      @ofDual (WithTop (WithBot K)) (Q.obj b) ≤
        ofDual (A.hom a b) + @ofDual (WithTop (WithBot K)) (Q.obj a) :=
  extSub_le_iff_le_add

/-- Sup-distance in `presheafCat (extGroupSMC K) A`: `d(P, Q) = ⨆ a, extSub (Q a) (P a)`. -/
theorem extPresheafCat_hom (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset)
    (P Q : Presheaf (extGroupSMC K) A) :
    ofDual ((presheafCat (extGroupSMC K) A).hom P Q) =
      ⨆ a : A.Ob, extSub (@ofDual (WithTop (WithBot K)) (Q.obj a))
        (@ofDual (WithTop (WithBot K)) (P.obj a)) :=
  extFunCat_hom A.op (extGroupSMC K).selfCat P Q

/-- Sup-distance in `opCopresheafCat (extGroupSMC K) A`: `d(Q, R) = ⨆ a, extSub (Q a) (R a)`. -/
theorem extOpCopresheafCat_hom (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset)
    (Q R : Copresheaf (extGroupSMC K) A) :
    ofDual ((opCopresheafCat (extGroupSMC K) A).hom Q R) =
      ⨆ a : A.Ob, extSub (@ofDual (WithTop (WithBot K)) (Q.obj a))
        (@ofDual (WithTop (WithBot K)) (R.obj a)) :=
  extFunCat_hom A (extGroupSMC K).selfCat R Q

/-- Canonical ordering on `Presheaf (extGroupSMC K) A`: `P.CanLe Q ↔ ∀ a, Q a ≤ P a`. -/
theorem extPresheafCat_canLe_iff (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset)
    (P Q : Presheaf (extGroupSMC K) A) :
    P.CanLe Q ↔
      ∀ a : A.Ob, @ofDual (WithTop (WithBot K)) (Q.obj a) ≤
        @ofDual (WithTop (WithBot K)) (P.obj a) :=
  selfCat_canLe_iff (extGroupSMC K) P Q

/-- Enriched Yoneda representation for `(extGroupSMC K)`-categories:
`d_A(x, y) = ⨆ z, extSub (d_A(z, y)) (d_A(z, x))`. -/
theorem extYoneda_hom_eq (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) = ⨆ z : A.Ob, extSub (ofDual (A.hom z y)) (ofDual (A.hom z x)) := by
  have hy := congrArg (fun u : (WithTop (WithBot K))ᵒᵈ ↦ ofDual u)
    (yoneda_isFullyFaithful (extGroupSMC K) A x y)
  simpa only [yoneda_obj, extPresheafCat_hom, yonedaObj_obj] using hy

/-- Enriched co-Yoneda representation for `(extGroupSMC K)`-categories:
`d_A(x, y) = ⨆ z, extSub (d_A(x, z)) (d_A(y, z))`. -/
theorem extCoYoneda_hom_eq (A : PCat.{u, v} (extGroupSMC K).toSymMonPoset) (x y : A.Ob) :
    ofDual (A.hom x y) = ⨆ z : A.Ob, extSub (ofDual (A.hom x z)) (ofDual (A.hom y z)) := by
  have hy := congrArg (fun u : (WithTop (WithBot K))ᵒᵈ ↦ ofDual u)
    (coYoneda_isFullyFaithful (extGroupSMC K) A x y)
  simpa only [coYoneda_obj, extOpCopresheafCat_hom, coYonedaObj_obj] using hy

end ExtendedGroupBases

end CategoryTheory.PosetEnriched
