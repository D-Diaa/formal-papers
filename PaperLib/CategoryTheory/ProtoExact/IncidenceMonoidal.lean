module

public import PaperLib.CategoryTheory.ProtoExact.Incidence

/-!
# Symmetric Monoidal Structure on Incidence Categories

This module equips the incidence category `CategoryTheory.IncidenceCategory F` of any poset family
`F : CategoryTheory.IncidencePosetFamily` with its canonical symmetric monoidal structure given by
disjoint union of posets `F.sum` and monoidal unit `⟨F.empty⟩`.

## Main declarations

* `CategoryTheory.IncidenceCategory.isLowerSet_sum_preimage`,
  `CategoryTheory.IncidenceCategory.sum_preimage_compl`,
  `CategoryTheory.IncidenceCategory.sumConvexSubEquiv`,
  `CategoryTheory.IncidenceCategory.clopenSumOrderIso`: order-theoretic and convex-subposet
  identifications for disjoint unions and clopen order ideals.
* `CategoryTheory.IncidencePosetFamily.clopenSumIso`,
  `CategoryTheory.IncidencePosetFamily.HasAdmissibleClopenDecomp`,
  `CategoryTheory.IncidencePosetFamily.hasAdmissibleClopenDecomp_ofFull`: admissibility of
  decompositions of a poset into complementary order ideals.
* `CategoryTheory.IncidenceCategory.tensorObj`,
  `CategoryTheory.IncidenceCategory.tensorUnit`,
  `CategoryTheory.IncidenceCategory.tensorHom`,
  `CategoryTheory.IncidenceCategory.associator`,
  `CategoryTheory.IncidenceCategory.leftUnitor`,
  `CategoryTheory.IncidenceCategory.rightUnitor`,
  `CategoryTheory.IncidenceCategory.braiding`: disjoint-union tensor product and structural
  isomorphisms in `IncidenceCategory F`.
* `CategoryTheory.IncidenceCategory.instMonoidalCategory`,
  `CategoryTheory.IncidenceCategory.instSymmetricCategory`: canonical `MonoidalCategory` and
  `SymmetricCategory` instances on `IncidenceCategory F`.

## References

* Matt Szczęsny, *Incidence categories*, J. Pure Appl. Algebra **215** (2011), no. 4, 503–509.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits ZeroObject

universe u v

namespace IncidenceCategory

section SumOrderHelpers

/-- Preimage of a disjoint union of lower sets under an order isomorphism `γ ≃o α₁ ⊕ α₂` is a
lower set. -/
theorem isLowerSet_sum_preimage {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) {S₁ : Set α₁} {S₂ : Set α₂} (h₁ : IsLowerSet S₁) (h₂ : IsLowerSet S₂) :
    IsLowerSet (e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂)) := by
  intro x y hyx hx
  have hle : e y ≤ e x := e.monotone hyx
  rcases hx with ⟨a, ha, hax⟩ | ⟨b, hb, hbx⟩
  · rw [← hax] at hle
    cases hy : e y with
    | inl a' =>
      rw [hy] at hle
      exact Or.inl ⟨a', h₁ (Sum.inl_le_inl_iff.mp hle) ha, hy.symm⟩
    | inr b' =>
      rw [hy] at hle
      simp at hle
  · rw [← hbx] at hle
    cases hy : e y with
    | inl a' =>
      rw [hy] at hle
      simp at hle
    | inr b' =>
      rw [hy] at hle
      exact Or.inr ⟨b', h₂ (Sum.inr_le_inr_iff.mp hle) hb, hy.symm⟩

/-- The left summand trace of a lower set under `e : γ ≃o α₁ ⊕ α₂` is a lower set. -/
theorem isLowerSet_sum_inl_preimage {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) {S : Set γ} (hS : IsLowerSet S) :
    IsLowerSet ((fun a : α₁ => e.symm (.inl a)) ⁻¹' S) :=
  fun _ _ hle ha => hS (e.symm.monotone (Sum.inl_le_inl_iff.mpr hle)) ha

/-- The right summand trace of a lower set under `e : γ ≃o α₁ ⊕ α₂` is a lower set. -/
theorem isLowerSet_sum_inr_preimage {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) {S : Set γ} (hS : IsLowerSet S) :
    IsLowerSet ((fun b : α₂ => e.symm (.inr b)) ⁻¹' S) :=
  fun _ _ hle hb => hS (e.symm.monotone (Sum.inr_le_inr_iff.mpr hle)) hb

/-- Every subset of a sum poset decomposes as the preimage of the union of its summand traces. -/
theorem sum_preimage_decomp {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) (S : Set γ) :
    e ⁻¹' (Sum.inl '' ((fun a : α₁ => e.symm (.inl a)) ⁻¹' S) ∪
      Sum.inr '' ((fun b : α₂ => e.symm (.inr b)) ⁻¹' S)) = S := by
  ext x
  cases hx : e x with
  | inl a =>
    have hax : e.symm (.inl a) = x := by rw [← hx, e.symm_apply_apply]
    simp [hx, hax]
  | inr b =>
    have hbx : e.symm (.inr b) = x := by rw [← hx, e.symm_apply_apply]
    simp [hx, hbx]

/-- Complement of a sum-preimage subset is the sum-preimage of the complements. -/
theorem sum_preimage_compl {α₁ α₂ γ : Type*} [LE α₁] [LE α₂] [LE γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) :
    (e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂))ᶜ = e ⁻¹' (Sum.inl '' S₁ᶜ ∪ Sum.inr '' S₂ᶜ) := by
  ext x
  cases hx : e x <;> simp [hx]

private theorem mem_sum_preimage_symm_inl {α₁ α₂ γ : Type*} [LE α₁] [LE α₂] [LE γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) (a : α₁) :
    e.symm (.inl a) ∈ e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂) ↔ a ∈ S₁ := by
  simp

private theorem mem_sum_preimage_symm_inr {α₁ α₂ γ : Type*} [LE α₁] [LE α₂] [LE γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) (b : α₂) :
    e.symm (.inr b) ∈ e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂) ↔ b ∈ S₂ := by
  simp

theorem coe_sumSubOrderIso_inl {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) (x : S₁) :
    ((sumSubOrderIso e S₁ S₂ (.inl x) : _) : γ) = e.symm (.inl x.1) := rfl

theorem coe_sumSubOrderIso_inr {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) (y : S₂) :
    ((sumSubOrderIso e S₁ S₂ (.inr y) : _) : γ) = e.symm (.inr y.1) := rfl

theorem sumSubOrderIso_symm_inl {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) (a : α₁) (ha : a ∈ S₁)
    (hx : e.symm (.inl a) ∈ e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂)) :
    (sumSubOrderIso e S₁ S₂).symm ⟨e.symm (.inl a), hx⟩ = .inl ⟨a, ha⟩ :=
  (sumSubOrderIso e S₁ S₂).symm_apply_apply (.inl ⟨a, ha⟩)

theorem sumSubOrderIso_symm_inr {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) (b : α₂) (hb : b ∈ S₂)
    (hx : e.symm (.inr b) ∈ e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂)) :
    (sumSubOrderIso e S₁ S₂).symm ⟨e.symm (.inr b), hx⟩ = .inr ⟨b, hb⟩ :=
  (sumSubOrderIso e S₁ S₂).symm_apply_apply (.inr ⟨b, hb⟩)

/-- Canonical order isomorphism `(I ⊕ Iᶜ) ≃o α` when both `I` and `Iᶜ` are lower sets in `α`. -/
noncomputable def clopenSumOrderIso {α : Type*} [Preorder α] (I : Set α)
    (hI : IsLowerSet I) (hIc : IsLowerSet Iᶜ) : (I ⊕ (Iᶜ : Set α)) ≃o α where
  toFun
    | .inl x => x.1
    | .inr y => y.1
  invFun a := by
    classical
    exact if h : a ∈ I then .inl ⟨a, h⟩ else .inr ⟨a, h⟩
  left_inv
    | .inl x => by classical simp [x.2]
    | .inr y => by classical simp [show y.1 ∉ I from y.2]
  right_inv a := by
    classical
    by_cases h : a ∈ I <;> simp [h]
  map_rel_iff' := by
    rintro (x₁ | y₁) (x₂ | y₂)
    · simp
    · simp only [Equiv.coe_fn_mk, Sum.not_inl_le_inr, iff_false]
      exact fun hle => hIc hle y₂.2 x₁.2
    · simp only [Equiv.coe_fn_mk, Sum.not_inr_le_inl, iff_false]
      exact fun hle => y₁.2 (hI hle x₂.2)
    · simp

@[simp]
theorem clopenSumOrderIso_inl {α : Type*} [Preorder α] (I : Set α)
    (hI : IsLowerSet I) (hIc : IsLowerSet Iᶜ) (x : I) :
    clopenSumOrderIso I hI hIc (.inl x) = x.1 := rfl

@[simp]
theorem clopenSumOrderIso_inr {α : Type*} [Preorder α] (I : Set α)
    (hI : IsLowerSet I) (hIc : IsLowerSet Iᶜ) (y : (Iᶜ : Set α)) :
    clopenSumOrderIso I hI hIc (.inr y) = y.1 := rfl

/-- Canonical admissible order isomorphism identifying the disjoint union of two convex subposets
with the corresponding convex subposet of `F.sum P₁ P₂`. -/
def sumConvexSubEquiv (F : IncidencePosetFamily.{u, v}) (P₁ P₂ : F.Obj)
    (S₁ : Set (F.Carrier P₁)) (S₂ : Set (F.Carrier P₂))
    (hS₁ : S₁.OrdConnected) (hS₂ : S₂.OrdConnected) :
    F.Carrier (F.sum (F.convexSub P₁ S₁ hS₁) (F.convexSub P₂ S₂ hS₂)) ≃o
      F.Carrier (F.convexSub (F.sum P₁ P₂)
        ((F.sumEquiv P₁ P₂) ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂))
        ((ordConnected_sum_image hS₁ hS₂).preimage_mono (F.sumEquiv P₁ P₂).monotone)) :=
  (F.sumEquiv (F.convexSub P₁ S₁ hS₁) (F.convexSub P₂ S₂ hS₂)).trans
    ((OrderIso.sumCongr (F.convexSubEquiv P₁ S₁ hS₁) (F.convexSubEquiv P₂ S₂ hS₂)).trans
    ((sumSubOrderIso (F.sumEquiv P₁ P₂) S₁ S₂).trans
    (F.convexSubEquiv (F.sum P₁ P₂)
      ((F.sumEquiv P₁ P₂) ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂))
      ((ordConnected_sum_image hS₁ hS₂).preimage_mono (F.sumEquiv P₁ P₂).monotone)).symm))

/-- `sumConvexSubEquiv` lies in `F.isoSet`. -/
theorem sumConvexSubEquiv_mem (F : IncidencePosetFamily.{u, v}) (P₁ P₂ : F.Obj)
    (S₁ : Set (F.Carrier P₁)) (S₂ : Set (F.Carrier P₂))
    (hS₁ : S₁.OrdConnected) (hS₂ : S₂.OrdConnected) :
    sumConvexSubEquiv F P₁ P₂ S₁ S₂ hS₁ hS₂ ∈
      F.isoSet (F.sum (F.convexSub P₁ S₁ hS₁) (F.convexSub P₂ S₂ hS₂))
        (F.convexSub (F.sum P₁ P₂)
          ((F.sumEquiv P₁ P₂) ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂))
          ((ordConnected_sum_image hS₁ hS₂).preimage_mono (F.sumEquiv P₁ P₂).monotone)) :=
  F.convexSub_sum_mem P₁ P₂ S₁ S₂ hS₁ hS₂

end SumOrderHelpers

end IncidenceCategory

namespace IncidencePosetFamily

/-- Canonical order isomorphism identifying `F.sum (F.convexSub P I _) (F.convexSub P Iᶜ _)` with
`P` when both `I` and `Iᶜ` are lower sets in `F.Carrier P`. -/
noncomputable def clopenSumIso (F : IncidencePosetFamily.{u, v}) (P : F.Obj)
    (I : Set (F.Carrier P)) (hI : IsLowerSet I) (hIc : IsLowerSet Iᶜ) :
    F.Carrier (F.sum (F.convexSub P I hI.ordConnected) (F.convexSub P Iᶜ hIc.ordConnected)) ≃o
      F.Carrier P :=
  (F.sumEquiv (F.convexSub P I hI.ordConnected) (F.convexSub P Iᶜ hIc.ordConnected)).trans
    ((OrderIso.sumCongr (F.convexSubEquiv P I hI.ordConnected)
      (F.convexSubEquiv P Iᶜ hIc.ordConnected)).trans
      (IncidenceCategory.clopenSumOrderIso I hI hIc))

@[simp]
theorem clopenSumIso_symm_inl (F : IncidencePosetFamily.{u, v}) (P : F.Obj)
    (I : Set (F.Carrier P)) (hI : IsLowerSet I) (hIc : IsLowerSet Iᶜ)
    (u : F.Carrier (F.convexSub P I hI.ordConnected)) :
    F.clopenSumIso P I hI hIc
      ((F.sumEquiv (F.convexSub P I hI.ordConnected)
        (F.convexSub P Iᶜ hIc.ordConnected)).symm (.inl u)) =
      (F.convexSubEquiv P I hI.ordConnected u : F.Carrier P) := by
  simp [clopenSumIso]

@[simp]
theorem clopenSumIso_symm_inr (F : IncidencePosetFamily.{u, v}) (P : F.Obj)
    (I : Set (F.Carrier P)) (hI : IsLowerSet I) (hIc : IsLowerSet Iᶜ)
    (v : F.Carrier (F.convexSub P Iᶜ hIc.ordConnected)) :
    F.clopenSumIso P I hI hIc
      ((F.sumEquiv (F.convexSub P I hI.ordConnected)
        (F.convexSub P Iᶜ hIc.ordConnected)).symm (.inr v)) =
      (F.convexSubEquiv P Iᶜ hIc.ordConnected v : F.Carrier P) := by
  simp [clopenSumIso]

/-- A poset family `F` has admissible clopen decompositions if whenever a poset `P` splits into
two complementary lower sets `I` and `Iᶜ`, the canonical order isomorphism `F.clopenSumIso P I`
is admissible in `F.isoSet`. -/
def HasAdmissibleClopenDecomp (F : IncidencePosetFamily.{u, v}) : Prop :=
  ∀ (P : F.Obj) (I : Set (F.Carrier P)) (hI : IsLowerSet I) (hIc : IsLowerSet Iᶜ),
    F.clopenSumIso P I hI hIc ∈
      F.isoSet (F.sum (F.convexSub P I hI.ordConnected) (F.convexSub P Iᶜ hIc.ordConnected)) P

/-- Every full poset family `ofFull` automatically has admissible clopen decompositions. -/
theorem hasAdmissibleClopenDecomp_ofFull (Obj : Type u) (Carrier : Obj → Type v)
    [∀ P : Obj, PartialOrder (Carrier P)] (empty : Obj) [IsEmpty (Carrier empty)]
    (sum : Obj → Obj → Obj) (sumEquiv : ∀ P Q : Obj, Carrier (sum P Q) ≃o (Carrier P ⊕ Carrier Q))
    (convexSub : ∀ (P : Obj) (S : Set (Carrier P)), S.OrdConnected → Obj)
    (convexSubEquiv : ∀ (P : Obj) (S : Set (Carrier P)) (hS : S.OrdConnected),
      Carrier (convexSub P S hS) ≃o S) :
    (ofFull Obj Carrier empty sum sumEquiv convexSub convexSubEquiv).HasAdmissibleClopenDecomp :=
  fun _ _ _ _ => Set.mem_univ _

/-- The canonical family of finite posets has admissible clopen decompositions. -/
theorem hasAdmissibleClopenDecomp_finitePosets : finitePosets.HasAdmissibleClopenDecomp :=
  fun _ _ _ _ => Set.mem_univ _

@[simp]
theorem sumAssocIso_symm_inl (F : IncidencePosetFamily.{u, v}) (P Q R : F.Obj) (a : F.Carrier P) :
    (F.sumAssocIso P Q R).symm ((F.sumEquiv P (F.sum Q R)).symm (.inl a)) =
      (F.sumEquiv (F.sum P Q) R).symm (.inl ((F.sumEquiv P Q).symm (.inl a))) := by
  apply (F.sumAssocIso P Q R).injective
  simp

@[simp]
theorem sumAssocIso_symm_inr_inl (F : IncidencePosetFamily.{u, v}) (P Q R : F.Obj)
    (b : F.Carrier Q) :
    (F.sumAssocIso P Q R).symm
        ((F.sumEquiv P (F.sum Q R)).symm (.inr ((F.sumEquiv Q R).symm (.inl b)))) =
      (F.sumEquiv (F.sum P Q) R).symm (.inl ((F.sumEquiv P Q).symm (.inr b))) := by
  apply (F.sumAssocIso P Q R).injective
  simp

@[simp]
theorem sumAssocIso_symm_inr_inr (F : IncidencePosetFamily.{u, v}) (P Q R : F.Obj)
    (c : F.Carrier R) :
    (F.sumAssocIso P Q R).symm
        ((F.sumEquiv P (F.sum Q R)).symm (.inr ((F.sumEquiv Q R).symm (.inr c)))) =
      (F.sumEquiv (F.sum P Q) R).symm (.inr c) := by
  apply (F.sumAssocIso P Q R).injective
  simp

end IncidencePosetFamily

namespace IncidenceCategory

section IsoHelpers

variable {F : IncidencePosetFamily.{u, v}}

@[simp]
theorem isoOfOrderIso_inv_domIdeal {P Q : IncidenceCategory F}
    (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj) (he : e ∈ F.isoSet P.toObj Q.toObj) :
    Hom.domIdeal (isoOfOrderIso e he).inv = ∅ := rfl

@[simp]
theorem isoOfOrderIso_inv_imgIdeal {P Q : IncidenceCategory F}
    (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj) (he : e ∈ F.isoSet P.toObj Q.toObj) :
    Hom.imgIdeal (isoOfOrderIso e he).inv = Set.univ := rfl

theorem isoOfOrderIso_inv_apply {P Q : IncidenceCategory F}
    (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj) (he : e ∈ F.isoSet P.toObj Q.toObj)
    (y : F.Carrier Q.toObj)
    (hy : y ∈ (Hom.domIdeal (isoOfOrderIso e he).inv : Set (F.Carrier Q.toObj))ᶜ) :
    ((Hom.toOrderIso (isoOfOrderIso e he).inv) ⟨y, hy⟩ : F.Carrier P.toObj) = e.symm y := rfl

theorem isoOfOrderIso_hom_symm_apply {P Q : IncidenceCategory F}
    (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj) (he : e ∈ F.isoSet P.toObj Q.toObj)
    (y : F.Carrier Q.toObj) (hy : y ∈ Hom.imgIdeal (isoOfOrderIso e he).hom) :
    ((Hom.toOrderIso (isoOfOrderIso e he).hom).symm ⟨y, hy⟩ : F.Carrier P.toObj) = e.symm y := rfl

theorem isoOfOrderIso_refl (P : IncidenceCategory F) :
    (isoOfOrderIso (P := P) (Q := P) (OrderIso.refl (F.Carrier P.toObj))
      (F.refl_mem P.toObj)).hom = 𝟙 P :=
  hom_ext rfl rfl (fun _ _ _ => rfl)

theorem isoOfOrderIso_symm_hom {P Q : IncidenceCategory F}
    (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj) (he : e ∈ F.isoSet P.toObj Q.toObj) :
    (isoOfOrderIso e he).inv = (isoOfOrderIso e.symm (F.symm_mem he)).hom := rfl

theorem isoOfOrderIso_trans {P Q R : IncidenceCategory F}
    {e₁ : F.Carrier P.toObj ≃o F.Carrier Q.toObj} {e₂ : F.Carrier Q.toObj ≃o F.Carrier R.toObj}
    (h₁ : e₁ ∈ F.isoSet P.toObj Q.toObj) (h₂ : e₂ ∈ F.isoSet Q.toObj R.toObj) :
    (isoOfOrderIso e₁ h₁).hom ≫ (isoOfOrderIso e₂ h₂).hom =
      (isoOfOrderIso (e₁.trans e₂) (F.trans_mem h₁ h₂)).hom := by
  refine hom_ext (by ext x; simp) (by ext z; simp) (fun x hx₁ _ => ?_)
  rw [comp_toOrderIso_apply _ _ x hx₁ (Set.notMem_empty x) (Set.notMem_empty _)]
  rfl

theorem isoOfOrderIso_hom_ext {P Q : IncidenceCategory F}
    {e₁ e₂ : F.Carrier P.toObj ≃o F.Carrier Q.toObj}
    (h₁ : e₁ ∈ F.isoSet P.toObj Q.toObj) (h₂ : e₂ ∈ F.isoSet P.toObj Q.toObj)
    (h : ∀ x, e₁ x = e₂ x) :
    (isoOfOrderIso e₁ h₁).hom = (isoOfOrderIso e₂ h₂).hom :=
  hom_ext rfl rfl (fun x _ _ => h x)

theorem comp_isoOfOrderIso_eq_isoOfOrderIso_comp {P Q P' Q' : IncidenceCategory F}
    (f : P ⟶ Q) (g : P' ⟶ Q')
    (eP : F.Carrier P.toObj ≃o F.Carrier P'.toObj) (hP : eP ∈ F.isoSet P.toObj P'.toObj)
    (eQ : F.Carrier Q.toObj ≃o F.Carrier Q'.toObj) (hQ : eQ ∈ F.isoSet Q.toObj Q'.toObj)
    (hdom : ∀ x, x ∈ Hom.domIdeal f ↔ eP x ∈ Hom.domIdeal g)
    (himg : ∀ y, y ∈ Hom.imgIdeal f ↔ eQ y ∈ Hom.imgIdeal g)
    (hmap : ∀ x (hxf : x ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ)
      (hxg : eP x ∈ (Hom.domIdeal g : Set (F.Carrier P'.toObj))ᶜ),
      eQ ((Hom.toOrderIso f) ⟨x, hxf⟩ : F.Carrier Q.toObj) =
        ((Hom.toOrderIso g) ⟨eP x, hxg⟩ : F.Carrier Q'.toObj)) :
    f ≫ (isoOfOrderIso eQ hQ).hom = (isoOfOrderIso eP hP).hom ≫ g := by
  refine hom_ext ?_ ?_ ?_
  · ext x
    simp only [comp_domIdeal, isoOfOrderIso_hom_domIdeal, Set.mem_empty_iff_false, exists_false,
      or_false, false_or, Set.mem_ofPred_eq]
    constructor
    · intro hx; exact ⟨Set.notMem_empty x, (hdom x).mp hx⟩
    · rintro ⟨_, hx⟩; exact (hdom x).mpr hx
  · ext z
    simp only [comp_imgIdeal, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hz⟩
      change eQ.symm z ∈ Hom.imgIdeal f at hz
      have h := (himg (eQ.symm z)).mp hz
      simpa using h
    · intro hz
      refine ⟨trivial, ?_⟩
      change eQ.symm z ∈ Hom.imgIdeal f
      exact (himg (eQ.symm z)).mpr (by simpa using hz)
  · intro x hx₁ hx₂
    have hxf : x ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ := fun h => hx₁ (Or.inl h)
    have hxg : eP x ∈ (Hom.domIdeal g : Set (F.Carrier P'.toObj))ᶜ := fun h =>
      hx₂ (Or.inr ⟨Set.notMem_empty x, h⟩)
    rw [comp_toOrderIso_apply f (isoOfOrderIso eQ hQ).hom x hx₁ hxf (Set.notMem_empty _),
      comp_toOrderIso_apply (isoOfOrderIso eP hP).hom g x hx₂ (Set.notMem_empty x) hxg]
    exact hmap x hxf hxg

end IsoHelpers

section MonoidalConstruction

variable {F : IncidencePosetFamily.{u, v}}

/-- Disjoint union of two objects in `IncidenceCategory F`. -/
abbrev tensorObj (P Q : IncidenceCategory F) : IncidenceCategory F := ⟨F.sum P.toObj Q.toObj⟩

/-- The monoidal unit of `IncidenceCategory F`, given by the empty poset `⟨F.empty⟩`. -/
abbrev tensorUnit (F : IncidencePosetFamily.{u, v}) : IncidenceCategory F := ⟨F.empty⟩

/-- Disjoint union of two morphisms in `IncidenceCategory F`. -/
def tensorHom {P₁ Q₁ P₂ Q₂ : IncidenceCategory F} (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) :
    tensorObj P₁ P₂ ⟶ tensorObj Q₁ Q₂ :=
  let eP := F.sumEquiv P₁.toObj P₂.toObj
  let eQ := F.sumEquiv Q₁.toObj Q₂.toObj
  let D : Set (F.Carrier (F.sum P₁.toObj P₂.toObj)) :=
    eP ⁻¹' (Sum.inl '' Hom.domIdeal f₁ ∪ Sum.inr '' Hom.domIdeal f₂)
  let I : Set (F.Carrier (F.sum Q₁.toObj Q₂.toObj)) :=
    eQ ⁻¹' (Sum.inl '' Hom.imgIdeal f₁ ∪ Sum.inr '' Hom.imgIdeal f₂)
  have hD : IsLowerSet D :=
    isLowerSet_sum_preimage eP (Hom.isLowerSet_dom f₁) (Hom.isLowerSet_dom f₂)
  have hI : IsLowerSet I :=
    isLowerSet_sum_preimage eQ (Hom.isLowerSet_img f₁) (Hom.isLowerSet_img f₂)
  let hcompl : Dᶜ = eP ⁻¹' (Sum.inl '' (Hom.domIdeal f₁)ᶜ ∪ Sum.inr '' (Hom.domIdeal f₂)ᶜ) :=
    sum_preimage_compl eP (Hom.domIdeal f₁) (Hom.domIdeal f₂)
  let φ : (Dᶜ : Set (F.Carrier (F.sum P₁.toObj P₂.toObj))) ≃o I :=
    (setOrderIsoOfEq Dᶜ _ hcompl).trans
      ((sumSubOrderIso eP (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ).symm.trans
      ((OrderIso.sumCongr (Hom.toOrderIso f₁) (Hom.toOrderIso f₂)).trans
      (sumSubOrderIso eQ (Hom.imgIdeal f₁) (Hom.imgIdeal f₂))))
  { domIdeal := D
    imgIdeal := I
    isLowerSet_dom := hD
    isLowerSet_img := hI
    toOrderIso := φ
    mem_isoSet := by
      have h1 := F.inducedIso_mem_of_eq (P := F.sum P₁.toObj P₂.toObj) hcompl
        hD.compl.ordConnected
        ((ordConnected_sum_image (Hom.isLowerSet_dom f₁).compl.ordConnected
          (Hom.isLowerSet_dom f₂).compl.ordConnected).preimage_mono eP.monotone)
      have h2 := F.symm_mem (sumConvexSubEquiv_mem F P₁.toObj P₂.toObj
        (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ
        (Hom.isLowerSet_dom f₁).compl.ordConnected (Hom.isLowerSet_dom f₂).compl.ordConnected)
      have h3 := F.sum_mem (Hom.mem_isoSet f₁) (Hom.mem_isoSet f₂)
      have h4 := sumConvexSubEquiv_mem F Q₁.toObj Q₂.toObj (Hom.imgIdeal f₁) (Hom.imgIdeal f₂)
        (Hom.isLowerSet_img f₁).ordConnected (Hom.isLowerSet_img f₂).ordConnected
      have h5 := F.inducedIso_mem_of_eq (P := F.sum Q₁.toObj Q₂.toObj) rfl
        ((ordConnected_sum_image (Hom.isLowerSet_img f₁).ordConnected
          (Hom.isLowerSet_img f₂).ordConnected).preimage_mono eQ.monotone)
        hI.ordConnected
      have hall := F.trans_mem (F.trans_mem (F.trans_mem (F.trans_mem h1 h2) h3) h4) h5
      have heq :
          ((((F.inducedIso hD.compl.ordConnected _ (setOrderIsoOfEq Dᶜ _ hcompl)).trans
            (sumConvexSubEquiv F P₁.toObj P₂.toObj (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ
              (Hom.isLowerSet_dom f₁).compl.ordConnected
              (Hom.isLowerSet_dom f₂).compl.ordConnected).symm).trans
            ((F.sumEquiv _ _).trans
              ((OrderIso.sumCongr
                (F.inducedIso (Hom.isLowerSet_dom f₁).compl.ordConnected
                  (Hom.isLowerSet_img f₁).ordConnected (Hom.toOrderIso f₁))
                (F.inducedIso (Hom.isLowerSet_dom f₂).compl.ordConnected
                  (Hom.isLowerSet_img f₂).ordConnected (Hom.toOrderIso f₂))).trans
                (F.sumEquiv _ _).symm))).trans
            (sumConvexSubEquiv F Q₁.toObj Q₂.toObj (Hom.imgIdeal f₁) (Hom.imgIdeal f₂)
              (Hom.isLowerSet_img f₁).ordConnected (Hom.isLowerSet_img f₂).ordConnected)).trans
            (F.inducedIso _ hI.ordConnected (setOrderIsoOfEq I I rfl)) =
          F.inducedIso hD.compl.ordConnected hI.ordConnected φ := by
        apply OrderIso.ext
        funext x
        apply (F.convexSubEquiv (F.sum Q₁.toObj Q₂.toObj) I hI.ordConnected).injective
        apply Subtype.ext
        dsimp only [sumConvexSubEquiv, φ, eP, eQ, D, I]
        simp only [OrderIso.trans_apply, OrderIso.symm_trans, OrderIso.symm_symm,
          IncidencePosetFamily.inducedIso_apply, OrderIso.apply_symm_apply,
          coe_setOrderIsoOfEq_apply, OrderIso.sumCongr_apply]
        cases h : (sumSubOrderIso (F.sumEquiv P₁.toObj P₂.toObj) (Hom.domIdeal f₁)ᶜ
            (Hom.domIdeal f₂)ᶜ).symm
            ((setOrderIsoOfEq _ _ hcompl)
              (F.convexSubEquiv (F.sum P₁.toObj P₂.toObj) _ hD.compl.ordConnected x)) with
        | inl a => simp
        | inr b => simp
      rw [← heq]
      exact hall }

/-- Associator isomorphism `(P ⊗ Q) ⊗ R ≅ P ⊗ (Q ⊗ R)` in `IncidenceCategory F`. -/
def associator (P Q R : IncidenceCategory F) :
    tensorObj (tensorObj P Q) R ≅ tensorObj P (tensorObj Q R) :=
  isoOfOrderIso (F.sumAssocIso P.toObj Q.toObj R.toObj) (F.sumAssocIso_mem P.toObj Q.toObj R.toObj)

/-- Left unitor isomorphism `𝟙_ (IncidenceCategory F) ⊗ P ≅ P`. -/
def leftUnitor (P : IncidenceCategory F) : tensorObj (tensorUnit F) P ≅ P :=
  isoOfOrderIso (F.emptySumIso P.toObj) (F.emptySumIso_mem P.toObj)

/-- Right unitor isomorphism `P ⊗ 𝟙_ (IncidenceCategory F) ≅ P`. -/
def rightUnitor (P : IncidenceCategory F) : tensorObj P (tensorUnit F) ≅ P :=
  isoOfOrderIso (F.sumEmptyIso P.toObj) (F.sumEmptyIso_mem P.toObj)

/-- Braiding (symmetry) isomorphism `P ⊗ Q ≅ Q ⊗ P` in `IncidenceCategory F`. -/
def braiding (P Q : IncidenceCategory F) : tensorObj P Q ≅ tensorObj Q P :=
  isoOfOrderIso (F.sumCommIso P.toObj Q.toObj) (F.sumCommIso_mem P.toObj Q.toObj)

private theorem tensorHom_apply_inl_aux {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (a : F.Carrier P₁.toObj)
    (ha : a ∈ (Hom.domIdeal f₁ : Set (F.Carrier P₁.toObj))ᶜ)
    (hx : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) ∈
      (Hom.domIdeal (tensorHom f₁ f₂) : Set (F.Carrier (F.sum P₁.toObj P₂.toObj)))ᶜ) :
    ((Hom.toOrderIso (tensorHom f₁ f₂))
      ⟨(F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a), hx⟩ :
      F.Carrier (F.sum Q₁.toObj Q₂.toObj)) =
      (F.sumEquiv Q₁.toObj Q₂.toObj).symm
        (.inl ((Hom.toOrderIso f₁) ⟨a, ha⟩ : F.Carrier Q₁.toObj)) := by
  have h1 : (sumSubOrderIso (F.sumEquiv P₁.toObj P₂.toObj)
      (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ).symm
      (setOrderIsoOfEq _ _ (sum_preimage_compl (F.sumEquiv P₁.toObj P₂.toObj)
        (Hom.domIdeal f₁) (Hom.domIdeal f₂))
        ⟨(F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a), hx⟩) = .inl ⟨a, ha⟩ :=
    sumSubOrderIso_symm_inl _ _ _ a ha _
  change ((sumSubOrderIso (F.sumEquiv Q₁.toObj Q₂.toObj) (Hom.imgIdeal f₁) (Hom.imgIdeal f₂)
      ((OrderIso.sumCongr (Hom.toOrderIso f₁) (Hom.toOrderIso f₂))
        ((sumSubOrderIso (F.sumEquiv P₁.toObj P₂.toObj)
          (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ).symm
          (setOrderIsoOfEq _ _ (sum_preimage_compl (F.sumEquiv P₁.toObj P₂.toObj)
            (Hom.domIdeal f₁) (Hom.domIdeal f₂))
            ⟨(F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a), hx⟩)))) :
      F.Carrier (F.sum Q₁.toObj Q₂.toObj)) = _
  rw [h1]
  rfl

private theorem tensorHom_apply_inr_aux {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (b : F.Carrier P₂.toObj)
    (hb : b ∈ (Hom.domIdeal f₂ : Set (F.Carrier P₂.toObj))ᶜ)
    (hx : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) ∈
      (Hom.domIdeal (tensorHom f₁ f₂) : Set (F.Carrier (F.sum P₁.toObj P₂.toObj)))ᶜ) :
    ((Hom.toOrderIso (tensorHom f₁ f₂))
      ⟨(F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b), hx⟩ :
      F.Carrier (F.sum Q₁.toObj Q₂.toObj)) =
      (F.sumEquiv Q₁.toObj Q₂.toObj).symm
        (.inr ((Hom.toOrderIso f₂) ⟨b, hb⟩ : F.Carrier Q₂.toObj)) := by
  have h1 : (sumSubOrderIso (F.sumEquiv P₁.toObj P₂.toObj)
      (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ).symm
      (setOrderIsoOfEq _ _ (sum_preimage_compl (F.sumEquiv P₁.toObj P₂.toObj)
        (Hom.domIdeal f₁) (Hom.domIdeal f₂))
        ⟨(F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b), hx⟩) = .inr ⟨b, hb⟩ :=
    sumSubOrderIso_symm_inr _ _ _ b hb _
  change ((sumSubOrderIso (F.sumEquiv Q₁.toObj Q₂.toObj) (Hom.imgIdeal f₁) (Hom.imgIdeal f₂)
      ((OrderIso.sumCongr (Hom.toOrderIso f₁) (Hom.toOrderIso f₂))
        ((sumSubOrderIso (F.sumEquiv P₁.toObj P₂.toObj)
          (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ).symm
          (setOrderIsoOfEq _ _ (sum_preimage_compl (F.sumEquiv P₁.toObj P₂.toObj)
            (Hom.domIdeal f₁) (Hom.domIdeal f₂))
            ⟨(F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b), hx⟩)))) :
      F.Carrier (F.sum Q₁.toObj Q₂.toObj)) = _
  rw [h1]
  rfl

private theorem tensorHom_symm_apply_inl_aux {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (c : F.Carrier Q₁.toObj) (hc : c ∈ Hom.imgIdeal f₁)
    (hy : (F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inl c) ∈ Hom.imgIdeal (tensorHom f₁ f₂)) :
    ((Hom.toOrderIso (tensorHom f₁ f₂)).symm
      ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inl c), hy⟩ :
      F.Carrier (F.sum P₁.toObj P₂.toObj)) =
      (F.sumEquiv P₁.toObj P₂.toObj).symm
        (.inl ((Hom.toOrderIso f₁).symm ⟨c, hc⟩ : F.Carrier P₁.toObj)) := by
  have h1 : (sumSubOrderIso (F.sumEquiv Q₁.toObj Q₂.toObj)
      (Hom.imgIdeal f₁) (Hom.imgIdeal f₂)).symm
      ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inl c), hy⟩ = .inl ⟨c, hc⟩ :=
    sumSubOrderIso_symm_inl _ _ _ c hc _
  change ((sumSubOrderIso (F.sumEquiv P₁.toObj P₂.toObj) (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ
      ((OrderIso.sumCongr (Hom.toOrderIso f₁) (Hom.toOrderIso f₂)).symm
        ((sumSubOrderIso (F.sumEquiv Q₁.toObj Q₂.toObj) (Hom.imgIdeal f₁) (Hom.imgIdeal f₂)).symm
          ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inl c), hy⟩))) :
      F.Carrier (F.sum P₁.toObj P₂.toObj)) = _
  rw [h1]
  rfl

private theorem tensorHom_symm_apply_inr_aux {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (d : F.Carrier Q₂.toObj) (hd : d ∈ Hom.imgIdeal f₂)
    (hy : (F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inr d) ∈ Hom.imgIdeal (tensorHom f₁ f₂)) :
    ((Hom.toOrderIso (tensorHom f₁ f₂)).symm
      ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inr d), hy⟩ :
      F.Carrier (F.sum P₁.toObj P₂.toObj)) =
      (F.sumEquiv P₁.toObj P₂.toObj).symm
        (.inr ((Hom.toOrderIso f₂).symm ⟨d, hd⟩ : F.Carrier P₂.toObj)) := by
  have h1 : (sumSubOrderIso (F.sumEquiv Q₁.toObj Q₂.toObj)
      (Hom.imgIdeal f₁) (Hom.imgIdeal f₂)).symm
      ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inr d), hy⟩ = .inr ⟨d, hd⟩ :=
    sumSubOrderIso_symm_inr _ _ _ d hd _
  change ((sumSubOrderIso (F.sumEquiv P₁.toObj P₂.toObj) (Hom.domIdeal f₁)ᶜ (Hom.domIdeal f₂)ᶜ
      ((OrderIso.sumCongr (Hom.toOrderIso f₁) (Hom.toOrderIso f₂)).symm
        ((sumSubOrderIso (F.sumEquiv Q₁.toObj Q₂.toObj) (Hom.imgIdeal f₁) (Hom.imgIdeal f₂)).symm
          ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inr d), hy⟩))) :
      F.Carrier (F.sum P₁.toObj P₂.toObj)) = _
  rw [h1]
  rfl

private theorem tensorHom_isoOfOrderIso_aux {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    {e₁ : F.Carrier P₁.toObj ≃o F.Carrier Q₁.toObj} {e₂ : F.Carrier P₂.toObj ≃o F.Carrier Q₂.toObj}
    (h₁ : e₁ ∈ F.isoSet P₁.toObj Q₁.toObj) (h₂ : e₂ ∈ F.isoSet P₂.toObj Q₂.toObj) :
    tensorHom (isoOfOrderIso e₁ h₁).hom (isoOfOrderIso e₂ h₂).hom =
      (isoOfOrderIso (P := tensorObj P₁ P₂) (Q := tensorObj Q₁ Q₂)
        ((F.sumEquiv P₁.toObj P₂.toObj).trans
          ((OrderIso.sumCongr e₁ e₂).trans (F.sumEquiv Q₁.toObj Q₂.toObj).symm))
        (F.sum_mem h₁ h₂)).hom := by
  refine hom_ext ?_ ?_ ?_
  · ext x; cases hx : F.sumEquiv P₁.toObj P₂.toObj x <;> simp [tensorHom]
  · ext y; cases hy : F.sumEquiv Q₁.toObj Q₂.toObj y <;> simp [tensorHom, hy]
  · intro x hx₁ hxg
    cases hx : F.sumEquiv P₁.toObj P₂.toObj x with
    | inl a =>
      have hax : x = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) := by
        rw [← hx, OrderIso.symm_apply_apply]
      subst hax
      rw [tensorHom_apply_inl_aux _ _ a (Set.notMem_empty a) hx₁,
        isoOfOrderIso_hom_apply e₁ h₁ a (Set.notMem_empty a),
        isoOfOrderIso_hom_apply _ _ _ hxg]
      simp
    | inr b =>
      have hbx : x = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) := by
        rw [← hx, OrderIso.symm_apply_apply]
      subst hbx
      rw [tensorHom_apply_inr_aux _ _ b (Set.notMem_empty b) hx₁,
        isoOfOrderIso_hom_apply e₂ h₂ b (Set.notMem_empty b),
        isoOfOrderIso_hom_apply _ _ _ hxg]
      simp

private theorem id_tensorHom_id_aux (P₁ P₂ : IncidenceCategory F) :
    tensorHom (𝟙 P₁) (𝟙 P₂) = 𝟙 (tensorObj P₁ P₂) := by
  rw [← isoOfOrderIso_refl P₁, ← isoOfOrderIso_refl P₂, tensorHom_isoOfOrderIso_aux,
    ← isoOfOrderIso_refl (tensorObj P₁ P₂)]
  refine isoOfOrderIso_hom_ext _ _ (fun x => ?_)
  cases hx : F.sumEquiv P₁.toObj P₂.toObj x <;> simp

private theorem tensorHom_comp_domIdeal_aux {P₁ Q₁ R₁ P₂ Q₂ R₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (g₁ : Q₁ ⟶ R₁) (g₂ : Q₂ ⟶ R₂) :
    Hom.domIdeal (tensorHom f₁ f₂ ≫ tensorHom g₁ g₂) =
      Hom.domIdeal (tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂)) := by
  ext x
  cases hx : F.sumEquiv P₁.toObj P₂.toObj x with
  | inl a =>
    have hax : x = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) := by
      rw [← hx, OrderIso.symm_apply_apply]
    subst hax
    simp only [comp_domIdeal, Set.mem_ofPred_eq]
    change ((F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) ∈ Hom.domIdeal (tensorHom f₁ f₂) ∨
        ∃ hx' : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) ∈ (Hom.domIdeal (tensorHom f₁ f₂))ᶜ,
          ((Hom.toOrderIso (tensorHom f₁ f₂)) ⟨_, hx'⟩ : F.Carrier (F.sum Q₁.toObj Q₂.toObj)) ∈
            Hom.domIdeal (tensorHom g₁ g₂)) ↔
      (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) ∈
        (F.sumEquiv P₁.toObj P₂.toObj) ⁻¹'
          (Sum.inl '' Hom.domIdeal (f₁ ≫ g₁) ∪ Sum.inr '' Hom.domIdeal (f₂ ≫ g₂))
    rw [mem_sum_preimage_symm_inl]
    constructor
    · rintro (ha | ⟨hx', hga⟩)
      · exact Or.inl (by simpa [tensorHom] using ha)
      · have ha' : a ∈ (Hom.domIdeal f₁ : Set (F.Carrier P₁.toObj))ᶜ := by
          simpa [tensorHom] using hx'
        rw [tensorHom_apply_inl_aux f₁ f₂ a ha' hx'] at hga
        exact Or.inr ⟨ha', by simpa [tensorHom] using hga⟩
    · rintro (ha | ⟨ha', hga⟩)
      · exact Or.inl (by simpa [tensorHom] using ha)
      · have hx' : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) ∈
            (Hom.domIdeal (tensorHom f₁ f₂))ᶜ := by simpa [tensorHom] using ha'
        refine Or.inr ⟨hx', ?_⟩
        rw [tensorHom_apply_inl_aux f₁ f₂ a ha' hx']
        simpa [tensorHom] using hga
  | inr b =>
    have hbx : x = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) := by
      rw [← hx, OrderIso.symm_apply_apply]
    subst hbx
    simp only [comp_domIdeal, Set.mem_ofPred_eq]
    change ((F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) ∈ Hom.domIdeal (tensorHom f₁ f₂) ∨
        ∃ hx' : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) ∈ (Hom.domIdeal (tensorHom f₁ f₂))ᶜ,
          ((Hom.toOrderIso (tensorHom f₁ f₂)) ⟨_, hx'⟩ : F.Carrier (F.sum Q₁.toObj Q₂.toObj)) ∈
            Hom.domIdeal (tensorHom g₁ g₂)) ↔
      (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) ∈
        (F.sumEquiv P₁.toObj P₂.toObj) ⁻¹'
          (Sum.inl '' Hom.domIdeal (f₁ ≫ g₁) ∪ Sum.inr '' Hom.domIdeal (f₂ ≫ g₂))
    rw [mem_sum_preimage_symm_inr]
    constructor
    · rintro (hb | ⟨hx', hgb⟩)
      · exact Or.inl (by simpa [tensorHom] using hb)
      · have hb' : b ∈ (Hom.domIdeal f₂ : Set (F.Carrier P₂.toObj))ᶜ := by
          simpa [tensorHom] using hx'
        rw [tensorHom_apply_inr_aux f₁ f₂ b hb' hx'] at hgb
        exact Or.inr ⟨hb', by simpa [tensorHom] using hgb⟩
    · rintro (hb | ⟨hb', hgb⟩)
      · exact Or.inl (by simpa [tensorHom] using hb)
      · have hx' : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) ∈
            (Hom.domIdeal (tensorHom f₁ f₂))ᶜ := by simpa [tensorHom] using hb'
        refine Or.inr ⟨hx', ?_⟩
        rw [tensorHom_apply_inr_aux f₁ f₂ b hb' hx']
        simpa [tensorHom] using hgb

private theorem tensorHom_comp_imgIdeal_aux {P₁ Q₁ R₁ P₂ Q₂ R₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (g₁ : Q₁ ⟶ R₁) (g₂ : Q₂ ⟶ R₂) :
    Hom.imgIdeal (tensorHom f₁ f₂ ≫ tensorHom g₁ g₂) =
      Hom.imgIdeal (tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂)) := by
  ext z
  cases hz : F.sumEquiv R₁.toObj R₂.toObj z with
  | inl c =>
    have hcz : z = (F.sumEquiv R₁.toObj R₂.toObj).symm (.inl c) := by
      rw [← hz, OrderIso.symm_apply_apply]
    subst hcz
    simp only [comp_imgIdeal, Set.mem_ofPred_eq]
    change (∃ hz' : (F.sumEquiv R₁.toObj R₂.toObj).symm (.inl c) ∈ Hom.imgIdeal (tensorHom g₁ g₂),
        ((Hom.toOrderIso (tensorHom g₁ g₂)).symm ⟨_, hz'⟩ :
          F.Carrier (F.sum Q₁.toObj Q₂.toObj)) ∈ Hom.imgIdeal (tensorHom f₁ f₂)) ↔
      (F.sumEquiv R₁.toObj R₂.toObj).symm (.inl c) ∈
        (F.sumEquiv R₁.toObj R₂.toObj) ⁻¹'
          (Sum.inl '' Hom.imgIdeal (f₁ ≫ g₁) ∪ Sum.inr '' Hom.imgIdeal (f₂ ≫ g₂))
    rw [mem_sum_preimage_symm_inl]
    constructor
    · rintro ⟨hz', hmem⟩
      have hc : c ∈ Hom.imgIdeal g₁ := by simpa [tensorHom] using hz'
      rw [tensorHom_symm_apply_inl_aux g₁ g₂ c hc hz'] at hmem
      exact ⟨hc, by simpa [tensorHom] using hmem⟩
    · rintro ⟨hc, hmem⟩
      have hz' : (F.sumEquiv R₁.toObj R₂.toObj).symm (.inl c) ∈ Hom.imgIdeal (tensorHom g₁ g₂) :=
        by simpa [tensorHom] using hc
      refine ⟨hz', ?_⟩
      rw [tensorHom_symm_apply_inl_aux g₁ g₂ c hc hz']
      simpa [tensorHom] using hmem
  | inr d =>
    have hdz : z = (F.sumEquiv R₁.toObj R₂.toObj).symm (.inr d) := by
      rw [← hz, OrderIso.symm_apply_apply]
    subst hdz
    simp only [comp_imgIdeal, Set.mem_ofPred_eq]
    change (∃ hz' : (F.sumEquiv R₁.toObj R₂.toObj).symm (.inr d) ∈ Hom.imgIdeal (tensorHom g₁ g₂),
        ((Hom.toOrderIso (tensorHom g₁ g₂)).symm ⟨_, hz'⟩ :
          F.Carrier (F.sum Q₁.toObj Q₂.toObj)) ∈ Hom.imgIdeal (tensorHom f₁ f₂)) ↔
      (F.sumEquiv R₁.toObj R₂.toObj).symm (.inr d) ∈
        (F.sumEquiv R₁.toObj R₂.toObj) ⁻¹'
          (Sum.inl '' Hom.imgIdeal (f₁ ≫ g₁) ∪ Sum.inr '' Hom.imgIdeal (f₂ ≫ g₂))
    rw [mem_sum_preimage_symm_inr]
    constructor
    · rintro ⟨hz', hmem⟩
      have hd : d ∈ Hom.imgIdeal g₂ := by simpa [tensorHom] using hz'
      rw [tensorHom_symm_apply_inr_aux g₁ g₂ d hd hz'] at hmem
      exact ⟨hd, by simpa [tensorHom] using hmem⟩
    · rintro ⟨hd, hmem⟩
      have hz' : (F.sumEquiv R₁.toObj R₂.toObj).symm (.inr d) ∈ Hom.imgIdeal (tensorHom g₁ g₂) :=
        by simpa [tensorHom] using hd
      refine ⟨hz', ?_⟩
      rw [tensorHom_symm_apply_inr_aux g₁ g₂ d hd hz']
      simpa [tensorHom] using hmem

private theorem tensorHom_comp_tensorHom_aux {P₁ Q₁ R₁ P₂ Q₂ R₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (g₁ : Q₁ ⟶ R₁) (g₂ : Q₂ ⟶ R₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  refine hom_ext (tensorHom_comp_domIdeal_aux f₁ f₂ g₁ g₂)
    (tensorHom_comp_imgIdeal_aux f₁ f₂ g₁ g₂) ?_
  intro x hx₁ hx₂
  cases hx : F.sumEquiv P₁.toObj P₂.toObj x with
  | inl a =>
    have hax : x = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) := by
      rw [← hx, OrderIso.symm_apply_apply]
    subst hax
    have ha_comp : a ∈ (Hom.domIdeal (f₁ ≫ g₁) : Set (F.Carrier P₁.toObj))ᶜ := by
      simpa [tensorHom] using hx₂
    have ha₁ : a ∈ (Hom.domIdeal f₁ : Set (F.Carrier P₁.toObj))ᶜ :=
      fun h => ha_comp (Or.inl h)
    have ha₂ : ((Hom.toOrderIso f₁) ⟨a, ha₁⟩ : F.Carrier Q₁.toObj) ∈
        (Hom.domIdeal g₁ : Set (F.Carrier Q₁.toObj))ᶜ :=
      fun h => ha_comp (Or.inr ⟨ha₁, h⟩)
    have hxf : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) ∈
        (Hom.domIdeal (tensorHom f₁ f₂))ᶜ := by simpa [tensorHom] using ha₁
    have hxg : ((Hom.toOrderIso (tensorHom f₁ f₂)) ⟨_, hxf⟩ :
        F.Carrier (F.sum Q₁.toObj Q₂.toObj)) ∈ (Hom.domIdeal (tensorHom g₁ g₂))ᶜ := by
      rw [tensorHom_apply_inl_aux f₁ f₂ a ha₁ hxf]
      simpa [tensorHom] using ha₂
    rw [comp_toOrderIso_apply (tensorHom f₁ f₂) (tensorHom g₁ g₂) _ hx₁ hxf hxg,
      tensorHom_apply_inl_aux (f₁ ≫ g₁) (f₂ ≫ g₂) a ha_comp hx₂]
    have hsub : (⟨((Hom.toOrderIso (tensorHom f₁ f₂)) ⟨_, hxf⟩ :
        F.Carrier (F.sum Q₁.toObj Q₂.toObj)), hxg⟩ :
          ↥(Hom.domIdeal (tensorHom g₁ g₂))ᶜ) =
        ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm
          (.inl ((Hom.toOrderIso f₁) ⟨a, ha₁⟩ : F.Carrier Q₁.toObj)),
          by simpa [tensorHom] using ha₂⟩ :=
      Subtype.ext (tensorHom_apply_inl_aux f₁ f₂ a ha₁ hxf)
    rw [hsub, tensorHom_apply_inl_aux g₁ g₂ _ ha₂ _,
      comp_toOrderIso_apply f₁ g₁ a ha_comp ha₁ ha₂]
  | inr b =>
    have hbx : x = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) := by
      rw [← hx, OrderIso.symm_apply_apply]
    subst hbx
    have hb_comp : b ∈ (Hom.domIdeal (f₂ ≫ g₂) : Set (F.Carrier P₂.toObj))ᶜ := by
      simpa [tensorHom] using hx₂
    have hb₁ : b ∈ (Hom.domIdeal f₂ : Set (F.Carrier P₂.toObj))ᶜ :=
      fun h => hb_comp (Or.inl h)
    have hb₂ : ((Hom.toOrderIso f₂) ⟨b, hb₁⟩ : F.Carrier Q₂.toObj) ∈
        (Hom.domIdeal g₂ : Set (F.Carrier Q₂.toObj))ᶜ :=
      fun h => hb_comp (Or.inr ⟨hb₁, h⟩)
    have hxf : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) ∈
        (Hom.domIdeal (tensorHom f₁ f₂))ᶜ := by simpa [tensorHom] using hb₁
    have hxg : ((Hom.toOrderIso (tensorHom f₁ f₂)) ⟨_, hxf⟩ :
        F.Carrier (F.sum Q₁.toObj Q₂.toObj)) ∈ (Hom.domIdeal (tensorHom g₁ g₂))ᶜ := by
      rw [tensorHom_apply_inr_aux f₁ f₂ b hb₁ hxf]
      simpa [tensorHom] using hb₂
    rw [comp_toOrderIso_apply (tensorHom f₁ f₂) (tensorHom g₁ g₂) _ hx₁ hxf hxg,
      tensorHom_apply_inr_aux (f₁ ≫ g₁) (f₂ ≫ g₂) b hb_comp hx₂]
    have hsub : (⟨((Hom.toOrderIso (tensorHom f₁ f₂)) ⟨_, hxf⟩ :
        F.Carrier (F.sum Q₁.toObj Q₂.toObj)), hxg⟩ :
          ↥(Hom.domIdeal (tensorHom g₁ g₂))ᶜ) =
        ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm
          (.inr ((Hom.toOrderIso f₂) ⟨b, hb₁⟩ : F.Carrier Q₂.toObj)),
          by simpa [tensorHom] using hb₂⟩ :=
      Subtype.ext (tensorHom_apply_inr_aux f₁ f₂ b hb₁ hxf)
    rw [hsub, tensorHom_apply_inr_aux g₁ g₂ _ hb₂ _,
      comp_toOrderIso_apply f₂ g₂ b hb_comp hb₁ hb₂]

private theorem associator_naturality_aux {P₁ P₂ P₃ Q₁ Q₂ Q₃ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (f₃ : P₃ ⟶ Q₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator Q₁ Q₂ Q₃).hom =
      (associator P₁ P₂ P₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  refine comp_isoOfOrderIso_eq_isoOfOrderIso_comp _ _ _ _ _ _ ?_ ?_ ?_
  · intro x
    cases hx : F.sumEquiv (F.sum P₁.toObj P₂.toObj) P₃.toObj x with
    | inl xy =>
      cases hxy : F.sumEquiv P₁.toObj P₂.toObj xy with
      | inl a => simp [tensorHom, hx, hxy]
      | inr b => simp [tensorHom, hx, hxy]
    | inr c => simp [tensorHom, hx]
  · intro y
    cases hy : F.sumEquiv (F.sum Q₁.toObj Q₂.toObj) Q₃.toObj y with
    | inl xy =>
      cases hxy : F.sumEquiv Q₁.toObj Q₂.toObj xy with
      | inl a => simp [tensorHom, hy, hxy]
      | inr b => simp [tensorHom, hy, hxy]
    | inr c => simp [tensorHom, hy]
  · intro x hxf hxg
    cases hx : F.sumEquiv (F.sum P₁.toObj P₂.toObj) P₃.toObj x with
    | inl xy =>
      have hxy_eq : x = (F.sumEquiv (F.sum P₁.toObj P₂.toObj) P₃.toObj).symm (.inl xy) := by
        rw [← hx, OrderIso.symm_apply_apply]
      subst hxy_eq
      cases hxy : F.sumEquiv P₁.toObj P₂.toObj xy with
      | inl a =>
        have ha_eq : xy = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) := by
          rw [← hxy, OrderIso.symm_apply_apply]
        subst ha_eq
        have ha : a ∈ (Hom.domIdeal f₁ : Set (F.Carrier P₁.toObj))ᶜ := by
          simpa [tensorHom] using hxf
        have hxy' : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) ∈
            (Hom.domIdeal (tensorHom f₁ f₂))ᶜ := by simpa [tensorHom] using ha
        rw [tensorHom_apply_inl_aux (tensorHom f₁ f₂) f₃ _ hxy' hxf,
          tensorHom_apply_inl_aux f₁ f₂ a ha hxy']
        have hsub : (⟨F.sumAssocIso P₁.toObj P₂.toObj P₃.toObj
            ((F.sumEquiv (F.sum P₁.toObj P₂.toObj) P₃.toObj).symm
              (.inl ((F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a)))), hxg⟩ :
            ↥(Hom.domIdeal (tensorHom f₁ (tensorHom f₂ f₃)))ᶜ) =
          ⟨(F.sumEquiv P₁.toObj (F.sum P₂.toObj P₃.toObj)).symm (.inl a),
            by simpa [tensorHom] using ha⟩ := Subtype.ext (by simp)
        rw [hsub, tensorHom_apply_inl_aux f₁ (tensorHom f₂ f₃) a ha _]
        simp
      | inr b =>
        have hb_eq : xy = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) := by
          rw [← hxy, OrderIso.symm_apply_apply]
        subst hb_eq
        have hb : b ∈ (Hom.domIdeal f₂ : Set (F.Carrier P₂.toObj))ᶜ := by
          simpa [tensorHom] using hxf
        have hxy' : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) ∈
            (Hom.domIdeal (tensorHom f₁ f₂))ᶜ := by simpa [tensorHom] using hb
        have hyz' : (F.sumEquiv P₂.toObj P₃.toObj).symm (.inl b) ∈
            (Hom.domIdeal (tensorHom f₂ f₃))ᶜ := by simpa [tensorHom] using hb
        rw [tensorHom_apply_inl_aux (tensorHom f₁ f₂) f₃ _ hxy' hxf,
          tensorHom_apply_inr_aux f₁ f₂ b hb hxy']
        have hsub : (⟨F.sumAssocIso P₁.toObj P₂.toObj P₃.toObj
            ((F.sumEquiv (F.sum P₁.toObj P₂.toObj) P₃.toObj).symm
              (.inl ((F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b)))), hxg⟩ :
            ↥(Hom.domIdeal (tensorHom f₁ (tensorHom f₂ f₃)))ᶜ) =
          ⟨(F.sumEquiv P₁.toObj (F.sum P₂.toObj P₃.toObj)).symm
            (.inr ((F.sumEquiv P₂.toObj P₃.toObj).symm (.inl b))),
            by simpa [tensorHom] using hb⟩ := Subtype.ext (by simp)
        rw [hsub, tensorHom_apply_inr_aux f₁ (tensorHom f₂ f₃) _ hyz' _,
          tensorHom_apply_inl_aux f₂ f₃ b hb hyz']
        simp
    | inr c =>
      have hc_eq : x = (F.sumEquiv (F.sum P₁.toObj P₂.toObj) P₃.toObj).symm (.inr c) := by
        rw [← hx, OrderIso.symm_apply_apply]
      subst hc_eq
      have hc : c ∈ (Hom.domIdeal f₃ : Set (F.Carrier P₃.toObj))ᶜ := by
        simpa [tensorHom] using hxf
      have hyz' : (F.sumEquiv P₂.toObj P₃.toObj).symm (.inr c) ∈
          (Hom.domIdeal (tensorHom f₂ f₃))ᶜ := by simpa [tensorHom] using hc
      rw [tensorHom_apply_inr_aux (tensorHom f₁ f₂) f₃ c hc hxf]
      have hsub : (⟨F.sumAssocIso P₁.toObj P₂.toObj P₃.toObj
          ((F.sumEquiv (F.sum P₁.toObj P₂.toObj) P₃.toObj).symm (.inr c)), hxg⟩ :
          ↥(Hom.domIdeal (tensorHom f₁ (tensorHom f₂ f₃)))ᶜ) =
        ⟨(F.sumEquiv P₁.toObj (F.sum P₂.toObj P₃.toObj)).symm
          (.inr ((F.sumEquiv P₂.toObj P₃.toObj).symm (.inr c))),
          by simpa [tensorHom] using hc⟩ := Subtype.ext (by simp)
      rw [hsub, tensorHom_apply_inr_aux f₁ (tensorHom f₂ f₃) _ hyz' _,
        tensorHom_apply_inr_aux f₂ f₃ c hc hyz']
      simp

private theorem leftUnitor_naturality_aux {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    tensorHom (𝟙 (tensorUnit F)) f ≫ (leftUnitor Q).hom = (leftUnitor P).hom ≫ f := by
  refine comp_isoOfOrderIso_eq_isoOfOrderIso_comp _ _ _ _ _ _ ?_ ?_ ?_
  · intro x
    cases hx : F.sumEquiv F.empty P.toObj x with
    | inl a => exact isEmptyElim a
    | inr b => simp [tensorHom, hx]
  · intro y
    cases hy : F.sumEquiv F.empty Q.toObj y with
    | inl a => exact isEmptyElim a
    | inr b => simp [tensorHom, hy]
  · intro x hxf hxg
    cases hx : F.sumEquiv F.empty P.toObj x with
    | inl a => exact isEmptyElim a
    | inr b =>
      have hb_eq : x = (F.sumEquiv F.empty P.toObj).symm (.inr b) := by
        rw [← hx, OrderIso.symm_apply_apply]
      subst hb_eq
      have hb : b ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ := by simpa [tensorHom] using hxf
      rw [tensorHom_apply_inr_aux (𝟙 (tensorUnit F)) f b hb hxf]
      have hsub : (⟨F.emptySumIso P.toObj ((F.sumEquiv F.empty P.toObj).symm (.inr b)), hxg⟩ :
          ↥(Hom.domIdeal f)ᶜ) = ⟨b, hb⟩ := Subtype.ext (by simp)
      rw [hsub]
      simp

private theorem rightUnitor_naturality_aux {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    tensorHom f (𝟙 (tensorUnit F)) ≫ (rightUnitor Q).hom = (rightUnitor P).hom ≫ f := by
  refine comp_isoOfOrderIso_eq_isoOfOrderIso_comp _ _ _ _ _ _ ?_ ?_ ?_
  · intro x
    cases hx : F.sumEquiv P.toObj F.empty x with
    | inl a => simp [tensorHom, hx]
    | inr b => exact isEmptyElim b
  · intro y
    cases hy : F.sumEquiv Q.toObj F.empty y with
    | inl a => simp [tensorHom, hy]
    | inr b => exact isEmptyElim b
  · intro x hxf hxg
    cases hx : F.sumEquiv P.toObj F.empty x with
    | inl a =>
      have ha_eq : x = (F.sumEquiv P.toObj F.empty).symm (.inl a) := by
        rw [← hx, OrderIso.symm_apply_apply]
      subst ha_eq
      have ha : a ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ := by simpa [tensorHom] using hxf
      rw [tensorHom_apply_inl_aux f (𝟙 (tensorUnit F)) a ha hxf]
      have hsub : (⟨F.sumEmptyIso P.toObj ((F.sumEquiv P.toObj F.empty).symm (.inl a)), hxg⟩ :
          ↥(Hom.domIdeal f)ᶜ) = ⟨a, ha⟩ := Subtype.ext (by simp)
      rw [hsub]
      simp
    | inr b => exact isEmptyElim b

private theorem pentagon_aux (W X Y Z : IncidenceCategory F) :
    tensorHom (associator W X Y).hom (𝟙 Z) ≫
        (associator W (tensorObj X Y) Z).hom ≫ tensorHom (𝟙 W) (associator X Y Z).hom =
      (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom := by
  dsimp only [associator]
  rw [← isoOfOrderIso_refl Z, ← isoOfOrderIso_refl W, tensorHom_isoOfOrderIso_aux,
    tensorHom_isoOfOrderIso_aux, isoOfOrderIso_trans, isoOfOrderIso_trans, isoOfOrderIso_trans]
  refine isoOfOrderIso_hom_ext _ _ (fun x => ?_)
  cases h1 : F.sumEquiv (F.sum (F.sum W.toObj X.toObj) Y.toObj) Z.toObj x with
  | inl u =>
    cases h2 : F.sumEquiv (F.sum W.toObj X.toObj) Y.toObj u with
    | inl v =>
      cases h3 : F.sumEquiv W.toObj X.toObj v <;> simp [h1, h2, h3]
    | inr y => simp [h1, h2]
  | inr z => simp [h1]

private theorem triangle_aux (X Y : IncidenceCategory F) :
    (associator X (tensorUnit F) Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
      tensorHom (rightUnitor X).hom (𝟙 Y) := by
  dsimp only [associator, leftUnitor, rightUnitor]
  rw [← isoOfOrderIso_refl X, ← isoOfOrderIso_refl Y, tensorHom_isoOfOrderIso_aux,
    tensorHom_isoOfOrderIso_aux, isoOfOrderIso_trans]
  refine isoOfOrderIso_hom_ext _ _ (fun x => ?_)
  cases h1 : F.sumEquiv (F.sum X.toObj F.empty) Y.toObj x with
  | inl u =>
    cases h2 : F.sumEquiv X.toObj F.empty u with
    | inl a => simp [h1, h2]
    | inr e => exact isEmptyElim e
  | inr b => simp [h1]

/-- The canonical monoidal category structure on `IncidenceCategory F` given by disjoint union. -/
instance instMonoidalCategory : MonoidalCategory (IncidenceCategory F) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit F
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  tensorHom_def f g := by
    rw [tensorHom_comp_tensorHom_aux, Category.comp_id, Category.id_comp]
  id_tensorHom_id X₁ X₂ := by exact id_tensorHom_id_aux X₁ X₂
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by exact tensorHom_comp_tensorHom_aux f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := by exact id_tensorHom_id_aux X Y
  id_whiskerRight X Y := by exact id_tensorHom_id_aux X Y
  associator_naturality f₁ f₂ f₃ := by exact associator_naturality_aux f₁ f₂ f₃
  leftUnitor_naturality f := by exact leftUnitor_naturality_aux f
  rightUnitor_naturality f := by exact rightUnitor_naturality_aux f
  pentagon W X Y Z := by exact pentagon_aux W X Y Z
  triangle X Y := by exact triangle_aux X Y

end MonoidalConstruction

section MonoidalAPI

open MonoidalCategory BraidedCategory

variable {F : IncidencePosetFamily.{u, v}}

@[simp]
theorem tensorObj_toObj (P Q : IncidenceCategory F) :
    (P ⊗ Q).toObj = F.sum P.toObj Q.toObj := rfl

@[simp]
theorem tensorUnit_toObj :
    (𝟙_ (IncidenceCategory F)).toObj = F.empty := rfl

@[simp]
theorem tensorHom_domIdeal {P₁ Q₁ P₂ Q₂ : IncidenceCategory F} (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) :
    Hom.domIdeal (f₁ ⊗ₘ f₂) =
      (F.sumEquiv P₁.toObj P₂.toObj) ⁻¹'
        (Sum.inl '' Hom.domIdeal f₁ ∪ Sum.inr '' Hom.domIdeal f₂) := rfl

@[simp]
theorem tensorHom_imgIdeal {P₁ Q₁ P₂ Q₂ : IncidenceCategory F} (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) :
    Hom.imgIdeal (f₁ ⊗ₘ f₂) =
      (F.sumEquiv Q₁.toObj Q₂.toObj) ⁻¹'
        (Sum.inl '' Hom.imgIdeal f₁ ∪ Sum.inr '' Hom.imgIdeal f₂) := rfl

@[simp]
theorem whiskerLeft_domIdeal (X : IncidenceCategory F) {Y₁ Y₂ : IncidenceCategory F} (f : Y₁ ⟶ Y₂) :
    Hom.domIdeal (X ◁ f) =
      (F.sumEquiv X.toObj Y₁.toObj) ⁻¹' (Sum.inr '' Hom.domIdeal f) := by
  change (F.sumEquiv X.toObj Y₁.toObj) ⁻¹'
    (Sum.inl '' (∅ : Set (F.Carrier X.toObj)) ∪ Sum.inr '' Hom.domIdeal f) = _
  simp

@[simp]
theorem whiskerLeft_imgIdeal (X : IncidenceCategory F) {Y₁ Y₂ : IncidenceCategory F} (f : Y₁ ⟶ Y₂) :
    Hom.imgIdeal (X ◁ f) =
      (F.sumEquiv X.toObj Y₂.toObj) ⁻¹'
        (Sum.inl '' Set.univ ∪ Sum.inr '' Hom.imgIdeal f) := rfl

@[simp]
theorem whiskerRight_domIdeal {X₁ X₂ : IncidenceCategory F} (f : X₁ ⟶ X₂)
    (Y : IncidenceCategory F) :
    Hom.domIdeal (f ▷ Y) =
      (F.sumEquiv X₁.toObj Y.toObj) ⁻¹' (Sum.inl '' Hom.domIdeal f) := by
  change (F.sumEquiv X₁.toObj Y.toObj) ⁻¹'
    (Sum.inl '' Hom.domIdeal f ∪ Sum.inr '' (∅ : Set (F.Carrier Y.toObj))) = _
  simp

@[simp]
theorem whiskerRight_imgIdeal {X₁ X₂ : IncidenceCategory F} (f : X₁ ⟶ X₂)
    (Y : IncidenceCategory F) :
    Hom.imgIdeal (f ▷ Y) =
      (F.sumEquiv X₂.toObj Y.toObj) ⁻¹'
        (Sum.inl '' Hom.imgIdeal f ∪ Sum.inr '' Set.univ) := rfl

theorem tensorHom_toOrderIso_inl {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (a : F.Carrier P₁.toObj)
    (ha : a ∈ (Hom.domIdeal f₁ : Set (F.Carrier P₁.toObj))ᶜ)
    (hx : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) ∈
      (Hom.domIdeal (f₁ ⊗ₘ f₂) : Set (F.Carrier (P₁ ⊗ P₂).toObj))ᶜ) :
    ((Hom.toOrderIso (f₁ ⊗ₘ f₂))
      ⟨(F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a), hx⟩ : F.Carrier (Q₁ ⊗ Q₂).toObj) =
      (F.sumEquiv Q₁.toObj Q₂.toObj).symm
        (.inl ((Hom.toOrderIso f₁) ⟨a, ha⟩ : F.Carrier Q₁.toObj)) :=
  tensorHom_apply_inl_aux f₁ f₂ a ha hx

theorem tensorHom_toOrderIso_inr {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (b : F.Carrier P₂.toObj)
    (hb : b ∈ (Hom.domIdeal f₂ : Set (F.Carrier P₂.toObj))ᶜ)
    (hx : (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) ∈
      (Hom.domIdeal (f₁ ⊗ₘ f₂) : Set (F.Carrier (P₁ ⊗ P₂).toObj))ᶜ) :
    ((Hom.toOrderIso (f₁ ⊗ₘ f₂))
      ⟨(F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b), hx⟩ : F.Carrier (Q₁ ⊗ Q₂).toObj) =
      (F.sumEquiv Q₁.toObj Q₂.toObj).symm
        (.inr ((Hom.toOrderIso f₂) ⟨b, hb⟩ : F.Carrier Q₂.toObj)) :=
  tensorHom_apply_inr_aux f₁ f₂ b hb hx

theorem tensorHom_toOrderIso_symm_inl {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (c : F.Carrier Q₁.toObj) (hc : c ∈ Hom.imgIdeal f₁)
    (hy : (F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inl c) ∈ Hom.imgIdeal (f₁ ⊗ₘ f₂)) :
    ((Hom.toOrderIso (f₁ ⊗ₘ f₂)).symm
      ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inl c), hy⟩ : F.Carrier (P₁ ⊗ P₂).toObj) =
      (F.sumEquiv P₁.toObj P₂.toObj).symm
        (.inl ((Hom.toOrderIso f₁).symm ⟨c, hc⟩ : F.Carrier P₁.toObj)) :=
  tensorHom_symm_apply_inl_aux f₁ f₂ c hc hy

theorem tensorHom_toOrderIso_symm_inr {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (d : F.Carrier Q₂.toObj) (hd : d ∈ Hom.imgIdeal f₂)
    (hy : (F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inr d) ∈ Hom.imgIdeal (f₁ ⊗ₘ f₂)) :
    ((Hom.toOrderIso (f₁ ⊗ₘ f₂)).symm
      ⟨(F.sumEquiv Q₁.toObj Q₂.toObj).symm (.inr d), hy⟩ : F.Carrier (P₁ ⊗ P₂).toObj) =
      (F.sumEquiv P₁.toObj P₂.toObj).symm
        (.inr ((Hom.toOrderIso f₂).symm ⟨d, hd⟩ : F.Carrier P₂.toObj)) :=
  tensorHom_symm_apply_inr_aux f₁ f₂ d hd hy

theorem tensorHom_toOrderIso_apply {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (x : F.Carrier (P₁ ⊗ P₂).toObj)
    (hx : x ∈ (Hom.domIdeal (f₁ ⊗ₘ f₂) : Set (F.Carrier (P₁ ⊗ P₂).toObj))ᶜ) :
    ((Hom.toOrderIso (f₁ ⊗ₘ f₂)) ⟨x, hx⟩ : F.Carrier (Q₁ ⊗ Q₂).toObj) =
      match h : F.sumEquiv P₁.toObj P₂.toObj x with
      | .inl a =>
        (F.sumEquiv Q₁.toObj Q₂.toObj).symm
          (.inl ((Hom.toOrderIso f₁) ⟨a, by
            intro ha; apply hx; simp [tensorHom_domIdeal, h, ha]⟩ : F.Carrier Q₁.toObj))
      | .inr b =>
        (F.sumEquiv Q₁.toObj Q₂.toObj).symm
          (.inr ((Hom.toOrderIso f₂) ⟨b, by
            intro hb; apply hx; simp [tensorHom_domIdeal, h, hb]⟩ : F.Carrier Q₂.toObj)) := by
  split
  next a h =>
    have hax : x = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inl a) := by
      rw [← h, OrderIso.symm_apply_apply]
    subst hax
    exact tensorHom_toOrderIso_inl f₁ f₂ a _ hx
  next b h =>
    have hbx : x = (F.sumEquiv P₁.toObj P₂.toObj).symm (.inr b) := by
      rw [← h, OrderIso.symm_apply_apply]
    subst hbx
    exact tensorHom_toOrderIso_inr f₁ f₂ b _ hx

theorem isoOfOrderIso_tensorHom {P₁ Q₁ P₂ Q₂ : IncidenceCategory F}
    {e₁ : F.Carrier P₁.toObj ≃o F.Carrier Q₁.toObj} {e₂ : F.Carrier P₂.toObj ≃o F.Carrier Q₂.toObj}
    (h₁ : e₁ ∈ F.isoSet P₁.toObj Q₁.toObj) (h₂ : e₂ ∈ F.isoSet P₂.toObj Q₂.toObj) :
    (isoOfOrderIso e₁ h₁).hom ⊗ₘ (isoOfOrderIso e₂ h₂).hom =
      (isoOfOrderIso (P := P₁ ⊗ P₂) (Q := Q₁ ⊗ Q₂)
        ((F.sumEquiv P₁.toObj P₂.toObj).trans
          ((OrderIso.sumCongr e₁ e₂).trans (F.sumEquiv Q₁.toObj Q₂.toObj).symm))
        (F.sum_mem h₁ h₂)).hom :=
  tensorHom_isoOfOrderIso_aux h₁ h₂

/-- The canonical symmetric monoidal category structure on `IncidenceCategory F`. -/
instance instSymmetricCategory : SymmetricCategory (IncidenceCategory F) where
  braiding := IncidenceCategory.braiding
  braiding_naturality_right X {Y Z} f := by
    change IncidenceCategory.tensorHom (𝟙 X) f ≫ (IncidenceCategory.braiding X Z).hom =
      (IncidenceCategory.braiding X Y).hom ≫ IncidenceCategory.tensorHom f (𝟙 X)
    refine comp_isoOfOrderIso_eq_isoOfOrderIso_comp _ _ _ _ _ _ ?_ ?_ ?_
    · intro x
      cases hx : F.sumEquiv X.toObj Y.toObj x <;> simp [IncidenceCategory.tensorHom, hx]
    · intro y
      cases hy : F.sumEquiv X.toObj Z.toObj y <;> simp [IncidenceCategory.tensorHom, hy]
    · intro x hxf hxg
      cases hx : F.sumEquiv X.toObj Y.toObj x with
      | inl a =>
        have hax : x = (F.sumEquiv X.toObj Y.toObj).symm (.inl a) := by
          rw [← hx, OrderIso.symm_apply_apply]
        subst hax
        rw [tensorHom_apply_inl_aux (𝟙 X) f a (Set.notMem_empty a) hxf]
        have hsub : (⟨F.sumCommIso X.toObj Y.toObj
            ((F.sumEquiv X.toObj Y.toObj).symm (.inl a)), hxg⟩ :
            ↥(Hom.domIdeal (IncidenceCategory.tensorHom f (𝟙 X)))ᶜ) =
          ⟨(F.sumEquiv Y.toObj X.toObj).symm (.inr a), by simp [IncidenceCategory.tensorHom]⟩ :=
          Subtype.ext (by simp)
        rw [hsub, tensorHom_apply_inr_aux f (𝟙 X) a (Set.notMem_empty a) _]
        simp
      | inr b =>
        have hbx : x = (F.sumEquiv X.toObj Y.toObj).symm (.inr b) := by
          rw [← hx, OrderIso.symm_apply_apply]
        subst hbx
        have hb : b ∈ (Hom.domIdeal f : Set (F.Carrier Y.toObj))ᶜ := by
          simpa [IncidenceCategory.tensorHom] using hxf
        rw [tensorHom_apply_inr_aux (𝟙 X) f b hb hxf]
        have hsub : (⟨F.sumCommIso X.toObj Y.toObj
            ((F.sumEquiv X.toObj Y.toObj).symm (.inr b)), hxg⟩ :
            ↥(Hom.domIdeal (IncidenceCategory.tensorHom f (𝟙 X)))ᶜ) =
          ⟨(F.sumEquiv Y.toObj X.toObj).symm (.inl b),
            by simpa [IncidenceCategory.tensorHom] using hb⟩ :=
          Subtype.ext (by simp)
        rw [hsub, tensorHom_apply_inl_aux f (𝟙 X) b hb _]
        simp
  braiding_naturality_left {X Y} f Z := by
    change IncidenceCategory.tensorHom f (𝟙 Z) ≫ (IncidenceCategory.braiding Y Z).hom =
      (IncidenceCategory.braiding X Z).hom ≫ IncidenceCategory.tensorHom (𝟙 Z) f
    refine comp_isoOfOrderIso_eq_isoOfOrderIso_comp _ _ _ _ _ _ ?_ ?_ ?_
    · intro x
      cases hx : F.sumEquiv X.toObj Z.toObj x <;> simp [IncidenceCategory.tensorHom, hx]
    · intro y
      cases hy : F.sumEquiv Y.toObj Z.toObj y <;> simp [IncidenceCategory.tensorHom, hy]
    · intro x hxf hxg
      cases hx : F.sumEquiv X.toObj Z.toObj x with
      | inl a =>
        have hax : x = (F.sumEquiv X.toObj Z.toObj).symm (.inl a) := by
          rw [← hx, OrderIso.symm_apply_apply]
        subst hax
        have ha : a ∈ (Hom.domIdeal f : Set (F.Carrier X.toObj))ᶜ := by
          simpa [IncidenceCategory.tensorHom] using hxf
        rw [tensorHom_apply_inl_aux f (𝟙 Z) a ha hxf]
        have hsub : (⟨F.sumCommIso X.toObj Z.toObj
            ((F.sumEquiv X.toObj Z.toObj).symm (.inl a)), hxg⟩ :
            ↥(Hom.domIdeal (IncidenceCategory.tensorHom (𝟙 Z) f))ᶜ) =
          ⟨(F.sumEquiv Z.toObj X.toObj).symm (.inr a),
            by simpa [IncidenceCategory.tensorHom] using ha⟩ :=
          Subtype.ext (by simp)
        rw [hsub, tensorHom_apply_inr_aux (𝟙 Z) f a ha _]
        simp
      | inr b =>
        have hbx : x = (F.sumEquiv X.toObj Z.toObj).symm (.inr b) := by
          rw [← hx, OrderIso.symm_apply_apply]
        subst hbx
        rw [tensorHom_apply_inr_aux f (𝟙 Z) b (Set.notMem_empty b) hxf]
        have hsub : (⟨F.sumCommIso X.toObj Z.toObj
            ((F.sumEquiv X.toObj Z.toObj).symm (.inr b)), hxg⟩ :
            ↥(Hom.domIdeal (IncidenceCategory.tensorHom (𝟙 Z) f))ᶜ) =
          ⟨(F.sumEquiv Z.toObj X.toObj).symm (.inl b), by simp [IncidenceCategory.tensorHom]⟩ :=
          Subtype.ext (by simp)
        rw [hsub, tensorHom_apply_inl_aux (𝟙 Z) f b (Set.notMem_empty b) _]
        simp
  hexagon_forward X Y Z := by
    change (IncidenceCategory.associator X Y Z).hom ≫
        (IncidenceCategory.braiding X (IncidenceCategory.tensorObj Y Z)).hom ≫
        (IncidenceCategory.associator Y Z X).hom =
      IncidenceCategory.tensorHom (IncidenceCategory.braiding X Y).hom (𝟙 Z) ≫
        (IncidenceCategory.associator Y X Z).hom ≫
        IncidenceCategory.tensorHom (𝟙 Y) (IncidenceCategory.braiding X Z).hom
    dsimp only [IncidenceCategory.associator, IncidenceCategory.braiding]
    rw [← isoOfOrderIso_refl Z, ← isoOfOrderIso_refl Y, tensorHom_isoOfOrderIso_aux,
      tensorHom_isoOfOrderIso_aux, isoOfOrderIso_trans, isoOfOrderIso_trans,
      isoOfOrderIso_trans, isoOfOrderIso_trans]
    refine isoOfOrderIso_hom_ext _ _ (fun x => ?_)
    cases h1 : F.sumEquiv (F.sum X.toObj Y.toObj) Z.toObj x with
    | inl u =>
      cases h2 : F.sumEquiv X.toObj Y.toObj u <;> simp [h1, h2]
    | inr z => simp [h1]
  hexagon_reverse X Y Z := by
    change (IncidenceCategory.associator X Y Z).inv ≫
        (IncidenceCategory.braiding (IncidenceCategory.tensorObj X Y) Z).hom ≫
        (IncidenceCategory.associator Z X Y).inv =
      IncidenceCategory.tensorHom (𝟙 X) (IncidenceCategory.braiding Y Z).hom ≫
        (IncidenceCategory.associator X Z Y).inv ≫
        IncidenceCategory.tensorHom (IncidenceCategory.braiding X Z).hom (𝟙 Y)
    dsimp only [IncidenceCategory.associator, IncidenceCategory.braiding]
    rw [isoOfOrderIso_symm_hom, isoOfOrderIso_symm_hom, isoOfOrderIso_symm_hom,
      ← isoOfOrderIso_refl X, ← isoOfOrderIso_refl Y, tensorHom_isoOfOrderIso_aux,
      tensorHom_isoOfOrderIso_aux, isoOfOrderIso_trans, isoOfOrderIso_trans,
      isoOfOrderIso_trans, isoOfOrderIso_trans]
    refine isoOfOrderIso_hom_ext _ _ (fun x => ?_)
    cases h1 : F.sumEquiv X.toObj (F.sum Y.toObj Z.toObj) x with
    | inl a =>
      have ha : x = (F.sumEquiv X.toObj (F.sum Y.toObj Z.toObj)).symm (.inl a) := by
        rw [← h1, OrderIso.symm_apply_apply]
      subst ha
      simp
    | inr u =>
      have hu : x = (F.sumEquiv X.toObj (F.sum Y.toObj Z.toObj)).symm (.inr u) := by
        rw [← h1, OrderIso.symm_apply_apply]
      subst hu
      cases h2 : F.sumEquiv Y.toObj Z.toObj u with
      | inl b =>
        have hb : u = (F.sumEquiv Y.toObj Z.toObj).symm (.inl b) := by
          rw [← h2, OrderIso.symm_apply_apply]
        subst hb
        simp
      | inr c =>
        have hc : u = (F.sumEquiv Y.toObj Z.toObj).symm (.inr c) := by
          rw [← h2, OrderIso.symm_apply_apply]
        subst hc
        simp
  symmetry X Y := by
    change (IncidenceCategory.braiding X Y).hom ≫ (IncidenceCategory.braiding Y X).hom =
      𝟙 (IncidenceCategory.tensorObj X Y)
    dsimp only [IncidenceCategory.braiding]
    rw [isoOfOrderIso_trans, ← isoOfOrderIso_refl (IncidenceCategory.tensorObj X Y)]
    refine isoOfOrderIso_hom_ext _ _ (fun x => ?_)
    simp only [OrderIso.trans_apply, IncidencePosetFamily.sumCommIso_apply, OrderIso.sumComm_apply,
      OrderIso.apply_symm_apply, Sum.swap_swap, OrderIso.symm_apply_apply, OrderIso.refl_apply]

@[simp]
theorem leftUnitor_hom_domIdeal (P : IncidenceCategory F) :
    Hom.domIdeal (λ_ P).hom = ∅ := rfl

@[simp]
theorem leftUnitor_hom_imgIdeal (P : IncidenceCategory F) :
    Hom.imgIdeal (λ_ P).hom = Set.univ := rfl

@[simp]
theorem leftUnitor_inv_domIdeal (P : IncidenceCategory F) :
    Hom.domIdeal (λ_ P).inv = ∅ := rfl

@[simp]
theorem leftUnitor_inv_imgIdeal (P : IncidenceCategory F) :
    Hom.imgIdeal (λ_ P).inv = Set.univ := rfl

@[simp]
theorem rightUnitor_hom_domIdeal (P : IncidenceCategory F) :
    Hom.domIdeal (ρ_ P).hom = ∅ := rfl

@[simp]
theorem rightUnitor_hom_imgIdeal (P : IncidenceCategory F) :
    Hom.imgIdeal (ρ_ P).hom = Set.univ := rfl

@[simp]
theorem rightUnitor_inv_domIdeal (P : IncidenceCategory F) :
    Hom.domIdeal (ρ_ P).inv = ∅ := rfl

@[simp]
theorem rightUnitor_inv_imgIdeal (P : IncidenceCategory F) :
    Hom.imgIdeal (ρ_ P).inv = Set.univ := rfl

theorem leftUnitor_hom_apply (P : IncidenceCategory F)
    (x : F.Carrier (𝟙_ (IncidenceCategory F) ⊗ P).toObj)
    (hx : x ∈ (Hom.domIdeal (λ_ P).hom : Set (F.Carrier (𝟙_ (IncidenceCategory F) ⊗ P).toObj))ᶜ) :
    ((Hom.toOrderIso (λ_ P).hom) ⟨x, hx⟩ : F.Carrier P.toObj) = F.emptySumIso P.toObj x := rfl

theorem leftUnitor_inv_apply (P : IncidenceCategory F) (a : F.Carrier P.toObj)
    (ha : a ∈ (Hom.domIdeal (λ_ P).inv : Set (F.Carrier P.toObj))ᶜ) :
    ((Hom.toOrderIso (λ_ P).inv) ⟨a, ha⟩ : F.Carrier (𝟙_ (IncidenceCategory F) ⊗ P).toObj) =
      (F.sumEquiv F.empty P.toObj).symm (.inr a) := rfl

theorem leftUnitor_hom_symm_apply (P : IncidenceCategory F) (a : F.Carrier P.toObj)
    (ha : a ∈ Hom.imgIdeal (λ_ P).hom) :
    ((Hom.toOrderIso (λ_ P).hom).symm ⟨a, ha⟩ : F.Carrier (𝟙_ (IncidenceCategory F) ⊗ P).toObj) =
      (F.sumEquiv F.empty P.toObj).symm (.inr a) := rfl

theorem rightUnitor_hom_apply (P : IncidenceCategory F)
    (x : F.Carrier (P ⊗ 𝟙_ (IncidenceCategory F)).toObj)
    (hx : x ∈ (Hom.domIdeal (ρ_ P).hom : Set (F.Carrier (P ⊗ 𝟙_ (IncidenceCategory F)).toObj))ᶜ) :
    ((Hom.toOrderIso (ρ_ P).hom) ⟨x, hx⟩ : F.Carrier P.toObj) = F.sumEmptyIso P.toObj x := rfl

theorem rightUnitor_inv_apply (P : IncidenceCategory F) (a : F.Carrier P.toObj)
    (ha : a ∈ (Hom.domIdeal (ρ_ P).inv : Set (F.Carrier P.toObj))ᶜ) :
    ((Hom.toOrderIso (ρ_ P).inv) ⟨a, ha⟩ : F.Carrier (P ⊗ 𝟙_ (IncidenceCategory F)).toObj) =
      (F.sumEquiv P.toObj F.empty).symm (.inl a) := rfl

theorem rightUnitor_hom_symm_apply (P : IncidenceCategory F) (a : F.Carrier P.toObj)
    (ha : a ∈ Hom.imgIdeal (ρ_ P).hom) :
    ((Hom.toOrderIso (ρ_ P).hom).symm ⟨a, ha⟩ : F.Carrier (P ⊗ 𝟙_ (IncidenceCategory F)).toObj) =
      (F.sumEquiv P.toObj F.empty).symm (.inl a) := rfl

theorem isZero_tensorUnit (F : IncidencePosetFamily.{u, v}) :
    IsZero (𝟙_ (IncidenceCategory F)) :=
  isZero_empty F

/-- The tensor product of two zero morphisms in `IncidenceCategory F` is zero. -/
theorem zero_tensorHom_zero (P₁ Q₁ P₂ Q₂ : IncidenceCategory F) :
    (0 : P₁ ⟶ Q₁) ⊗ₘ (0 : P₂ ⟶ Q₂) = 0 := by
  rw [eq_zero_iff_domIdeal]
  ext x
  cases F.sumEquiv P₁.toObj P₂.toObj x <;> simp

end MonoidalAPI

end IncidenceCategory

end CategoryTheory
