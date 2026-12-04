module

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Karoubi
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Mat
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Opposite

/-!
# Complete Quantale of Morphism Ideals, Residuation, and Envelopes

This module develops the complete-lattice and unital integral quantale structure of two-sided
morphism ideals `TauCeti.MorphismIdeal C` on an arbitrary preadditive category `C`, explicit
morphism-level formulas for quantale residuations and annihilators, generated two-sided morphism
ideals, endomorphism corner two-sided ideals, the single-object dictionary with `TwoSidedIdeal R`,
and multiplicative order isomorphisms across `Cᵒᵖ`, `Mat_ C`, and `Idempotents.Karoubi C`.

## Main declarations

- `TauCeti.MorphismIdeal.instCompleteLattice`: componentwise `CompleteLattice (MorphismIdeal C)`
  reusing `TauCeti.MorphismIdeal`'s `PartialOrder`, `Top`, `Bot`, `le_top`, and `bot_le`.
- `TauCeti.MorphismIdeal.instIsQuantale`: `IsQuantale (MorphismIdeal C)` witnessing two-sided
  distributivity of ideal multiplication over arbitrary suprema.
- `TauCeti.MorphismIdeal.mem_leftMulResiduation_hom`,
  `TauCeti.MorphismIdeal.mem_rightMulResiduation_hom`,
  `TauCeti.MorphismIdeal.mem_leftAnnihilator_hom`,
  `TauCeti.MorphismIdeal.mem_rightAnnihilator_hom`: morphism-level characterizations of `I ⇨ₗ J`,
  `I ⇨ᵣ J`, `I ⇨ₗ ⊥`, and `I ⇨ᵣ ⊥`.
- `TauCeti.MorphismIdeal.span`, `TauCeti.MorphismIdeal.span_hom_eq_closure`: generated morphism
  ideal and its explicit two-sided composite additive-closure formula.
- `TauCeti.MorphismIdeal.endTwoSidedIdeal`: corner ideal in `TwoSidedIdeal (End X)`.
- `CategoryTheory.SingleObj.morphismIdealOrderIso`: order isomorphism
  `MorphismIdeal (SingleObj R) ≃o TwoSidedIdeal R`.
- `TauCeti.MorphismIdeal.opOrderIso`, `TauCeti.MorphismIdeal.opMulEquiv`,
  `TauCeti.MorphismIdeal.matOrderIso`, `TauCeti.MorphismIdeal.matMulEquiv`,
  `TauCeti.MorphismIdeal.karoubiOrderIso`, `TauCeti.MorphismIdeal.karoubiMulEquiv`: order and
  monoid isomorphisms of morphism ideals on `Cᵒᵖ`, `Mat_ C`, and `Idempotents.Karoubi C`.
-/

@[expose] public section

universe v u

/-! ### Complete lattice, quantale distributivity, and residuation of morphism ideals -/

namespace TauCeti.MorphismIdeal

open CategoryTheory
open scoped Quantale

section Quantale

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Join-semilattice structure (`⊔`) on two-sided morphism ideals, computed objectwise on additive
subgroups of morphisms. -/
instance instSemilatticeSup : SemilatticeSup (MorphismIdeal C) where
  sup I J :=
    { hom X Y := I.hom X Y ⊔ J.hom X Y
      comp_mem_left {X Y Z} f {_} hg :=
        (sup_le
          (fun _ hh ↦ (le_sup_left : I.hom X Z ≤ _) (I.comp_mem_left f hh))
          (fun _ hh ↦ (le_sup_right : J.hom X Z ≤ _) (J.comp_mem_left f hh)) :
            I.hom Y Z ⊔ J.hom Y Z ≤
              (I.hom X Z ⊔ J.hom X Z).comap (Preadditive.leftComp Z f)) hg
      comp_mem_right {X Y Z} {_} g hf :=
        (sup_le
          (fun _ hh ↦ (le_sup_left : I.hom X Z ≤ _) (I.comp_mem_right g hh))
          (fun _ hh ↦ (le_sup_right : J.hom X Z ≤ _) (J.comp_mem_right g hh)) :
            I.hom X Y ⊔ J.hom X Y ≤
              (I.hom X Z ⊔ J.hom X Z).comap (Preadditive.rightComp X g)) hf }
  le_sup_left I _ := le_def.mpr fun X Y _ hf ↦ (le_sup_left : I.hom X Y ≤ _) hf
  le_sup_right _ J := le_def.mpr fun X Y _ hf ↦ (le_sup_right : J.hom X Y ≤ _) hf
  sup_le I J K hI hJ := le_def.mpr fun X Y _ hf ↦
    (sup_le (fun _ h ↦ le_def.mp hI _ h) (fun _ h ↦ le_def.mp hJ _ h) :
      I.hom X Y ⊔ J.hom X Y ≤ K.hom X Y) hf

/-- Lattice structure (`⊔`, `⊓`) on two-sided morphism ideals, with meets computed objectwise by
intersection of additive subgroups of morphisms. -/
instance instLattice : Lattice (MorphismIdeal C) where
  inf I J :=
    { hom X Y := I.hom X Y ⊓ J.hom X Y
      comp_mem_left {_ _ _} f {_} hg := ⟨I.comp_mem_left f hg.1, J.comp_mem_left f hg.2⟩
      comp_mem_right {_ _ _} {_} g hf := ⟨I.comp_mem_right g hf.1, J.comp_mem_right g hf.2⟩ }
  inf_le_left I _ := le_def.mpr fun X Y _ hf ↦ (inf_le_left : _ ≤ I.hom X Y) hf
  inf_le_right _ J := le_def.mpr fun X Y _ hf ↦ (inf_le_right : _ ≤ J.hom X Y) hf
  le_inf I J K hI hJ := le_def.mpr fun X Y _ hf ↦
    (le_inf (fun _ h ↦ le_def.mp hI _ h) (fun _ h ↦ le_def.mp hJ _ h) :
      I.hom X Y ≤ J.hom X Y ⊓ K.hom X Y) hf

/-- Arbitrary supremum of a set of two-sided morphism ideals, computed objectwise in the complete
lattice of additive subgroups of `X ⟶ Y`. -/
instance instSupSet : SupSet (MorphismIdeal C) where
  sSup S :=
    { hom X Y := ⨆ I ∈ S, I.hom X Y
      comp_mem_left {X Y Z} f {_} hg :=
        (iSup₂_le fun I hI _ hh ↦
          (le_iSup₂_of_le I hI le_rfl : I.hom X Z ≤ ⨆ K ∈ S, K.hom X Z)
            (I.comp_mem_left f hh) :
          (⨆ I ∈ S, I.hom Y Z) ≤
            (⨆ I ∈ S, I.hom X Z).comap (Preadditive.leftComp Z f)) hg
      comp_mem_right {X Y Z} {_} g hf :=
        (iSup₂_le fun I hI _ hh ↦
          (le_iSup₂_of_le I hI le_rfl : I.hom X Z ≤ ⨆ K ∈ S, K.hom X Z)
            (I.comp_mem_right g hh) :
          (⨆ I ∈ S, I.hom X Y) ≤
            (⨆ I ∈ S, I.hom X Z).comap (Preadditive.rightComp X g)) hf }

/-- Arbitrary infimum of a set of two-sided morphism ideals, computed objectwise in the complete
lattice of additive subgroups of `X ⟶ Y`. -/
instance instInfSet : InfSet (MorphismIdeal C) where
  sInf S :=
    { hom X Y := ⨅ I ∈ S, I.hom X Y
      comp_mem_left {_ _ _} f {_} hg := by
        rw [AddSubgroup.mem_iInf] at hg ⊢
        intro I
        rw [AddSubgroup.mem_iInf]
        exact fun hI ↦ I.comp_mem_left f (AddSubgroup.mem_iInf.mp (hg I) hI)
      comp_mem_right {_ _ _} {_} g hf := by
        rw [AddSubgroup.mem_iInf] at hf ⊢
        intro I
        rw [AddSubgroup.mem_iInf]
        exact fun hI ↦ I.comp_mem_right g (AddSubgroup.mem_iInf.mp (hf I) hI) }

/-- The hom-subgroup of a binary join `I ⊔ J` of morphism ideals is the join of hom-subgroups. -/
@[simp, grind =]
theorem sup_hom (I J : MorphismIdeal C) (X Y : C) :
    (I ⊔ J).hom X Y = I.hom X Y ⊔ J.hom X Y := rfl

/-- The hom-subgroup of a binary meet `I ⊓ J` of morphism ideals is the meet of hom-subgroups. -/
@[simp, grind =]
theorem inf_hom (I J : MorphismIdeal C) (X Y : C) :
    (I ⊓ J).hom X Y = I.hom X Y ⊓ J.hom X Y := rfl

/-- The hom-subgroup of a supremum `sSup S` of morphism ideals is the objectwise supremum. -/
@[simp, grind =]
theorem sSup_hom (S : Set (MorphismIdeal C)) (X Y : C) :
    (sSup S).hom X Y = ⨆ I ∈ S, I.hom X Y := rfl

/-- The hom-subgroup of an infimum `sInf S` of morphism ideals is the objectwise infimum. -/
@[simp, grind =]
theorem sInf_hom (S : Set (MorphismIdeal C)) (X Y : C) :
    (sInf S).hom X Y = ⨅ I ∈ S, I.hom X Y := rfl

/-- Complete lattice structure on `MorphismIdeal C`, reusing the existing `PartialOrder`, `Top`,
`Bot`, `OrderTop`, and `OrderBot` instances without introducing diamonds. -/
instance instCompleteLattice : CompleteLattice (MorphismIdeal C) where
  isLUB_sSup S :=
    { left := fun I hI ↦ le_def.mpr fun X Y _ hf ↦
        (le_iSup₂_of_le I hI le_rfl : I.hom X Y ≤ ⨆ K ∈ S, K.hom X Y) hf
      right := fun J hJ ↦ le_def.mpr fun X Y _ hf ↦
        (iSup₂_le (fun _ hI _ h ↦ le_def.mp (hJ hI) _ h) :
          (⨆ I ∈ S, I.hom X Y) ≤ J.hom X Y) hf }
  isGLB_sInf S :=
    { left := fun I hI ↦ le_def.mpr fun X Y _ hf ↦
        (iInf₂_le I hI : (⨅ K ∈ S, K.hom X Y) ≤ I.hom X Y) hf
      right := fun J hJ ↦ le_def.mpr fun X Y _ hf ↦
        (le_iInf₂ (fun _ hI _ h ↦ le_def.mp (hJ hI) _ h) :
          J.hom X Y ≤ ⨅ I ∈ S, I.hom X Y) hf }

/-- The hom-subgroup of an indexed supremum of morphism ideals is the objectwise supremum. -/
@[simp, grind =]
theorem iSup_hom {ι : Sort*} (f : ι → MorphismIdeal C) (X Y : C) :
    (⨆ i, f i).hom X Y = ⨆ i, (f i).hom X Y := by
  rw [iSup, sSup_hom, iSup_range]

/-- The hom-subgroup of an indexed infimum of morphism ideals is the objectwise infimum. -/
@[simp, grind =]
theorem iInf_hom {ι : Sort*} (f : ι → MorphismIdeal C) (X Y : C) :
    (⨅ i, f i).hom X Y = ⨅ i, (f i).hom X Y := by
  rw [iInf, sInf_hom, iInf_range]

/-- Membership in the binary meet of two morphism ideals is conjunction of memberships. -/
@[grind =]
theorem mem_inf_hom {I J : MorphismIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (I ⊓ J).hom X Y ↔ f ∈ I.hom X Y ∧ f ∈ J.hom X Y := Iff.rfl

/-- Membership in the infimum of a set of morphism ideals is objectwise universal membership. -/
@[grind =]
theorem mem_sInf_hom {S : Set (MorphismIdeal C)} {X Y : C} {f : X ⟶ Y} :
    f ∈ (sInf S).hom X Y ↔ ∀ I ∈ S, f ∈ I.hom X Y := by
  simp [AddSubgroup.mem_iInf]

/-- Membership in an indexed infimum of morphism ideals is universal membership across indices. -/
@[grind =]
theorem mem_iInf_hom {ι : Sort*} {g : ι → MorphismIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (⨅ i, g i).hom X Y ↔ ∀ i, f ∈ (g i).hom X Y := by
  simp [AddSubgroup.mem_iInf]

/-- A morphism in the left summand ideal belongs to the binary join ideal. -/
theorem mem_sup_left {I J : MorphismIdeal C} {X Y : C} {f : X ⟶ Y} (hf : f ∈ I.hom X Y) :
    f ∈ (I ⊔ J).hom X Y :=
  (le_sup_left : I.hom X Y ≤ _) hf

/-- A morphism in the right summand ideal belongs to the binary join ideal. -/
theorem mem_sup_right {I J : MorphismIdeal C} {X Y : C} {f : X ⟶ Y} (hf : f ∈ J.hom X Y) :
    f ∈ (I ⊔ J).hom X Y :=
  (le_sup_right : J.hom X Y ≤ _) hf

/-- Ideal multiplication distributes on the left over arbitrary suprema of morphism ideals. -/
theorem mul_sSup_distrib (I : MorphismIdeal C) (S : Set (MorphismIdeal C)) :
    I * sSup S = ⨆ K ∈ S, I * K := by
  rw [← sSup_image]
  refine le_antisymm ?_
    (sSup_le (Set.forall_mem_image.mpr fun K hK ↦ mul_le_mul le_rfl (le_sSup hK)))
  refine mul_le_iff.mpr fun X Z Y g f hg hf ↦ ?_
  rw [sSup_hom] at hg
  exact (iSup₂_le (fun K hK g' hg' ↦
    le_def.mp (le_sSup (Set.mem_image_of_mem (I * ·) hK)) (g' ≫ f) (comp_mem_mul hg' hf)) :
      (⨆ K ∈ S, K.hom X Z) ≤
        ((sSup ((I * ·) '' S)).hom X Y).comap (Preadditive.rightComp X f)) hg

/-- Ideal multiplication distributes on the right over arbitrary suprema of morphism ideals. -/
theorem sSup_mul_distrib (S : Set (MorphismIdeal C)) (J : MorphismIdeal C) :
    sSup S * J = ⨆ K ∈ S, K * J := by
  rw [← sSup_image]
  refine le_antisymm ?_
    (sSup_le (Set.forall_mem_image.mpr fun K hK ↦ mul_le_mul (le_sSup hK) le_rfl))
  refine mul_le_iff.mpr fun X Z Y g f hg hf ↦ ?_
  rw [sSup_hom] at hf
  exact (iSup₂_le (fun K hK f' hf' ↦
    le_def.mp (le_sSup (Set.mem_image_of_mem (· * J) hK)) (g ≫ f') (comp_mem_mul hg hf')) :
      (⨆ K ∈ S, K.hom Z Y) ≤
        ((sSup ((· * J) '' S)).hom X Y).comap (Preadditive.leftComp Y g)) hf

/-- Two-sided morphism ideals of a preadditive category form a quantale under ideal
multiplication. -/
instance instIsQuantale : IsQuantale (MorphismIdeal C) where
  mul_sSup_distrib := mul_sSup_distrib
  sSup_mul_distrib := sSup_mul_distrib

/-- Ideal multiplication distributes on the left over binary joins. -/
theorem mul_sup (I J₁ J₂ : MorphismIdeal C) : I * (J₁ ⊔ J₂) = I * J₁ ⊔ I * J₂ :=
  Quantale.mul_sup_distrib

/-- Ideal multiplication distributes on the right over binary joins. -/
theorem sup_mul (I₁ I₂ J : MorphismIdeal C) : (I₁ ⊔ I₂) * J = I₁ * J ⊔ I₂ * J :=
  Quantale.sup_mul_distrib

/-- Ideal multiplication distributes on the left over arbitrary indexed suprema. -/
theorem mul_iSup {ι : Sort*} (I : MorphismIdeal C) (f : ι → MorphismIdeal C) :
    I * ⨆ i, f i = ⨆ i, I * f i := by
  rw [iSup, mul_sSup_distrib, ← sSup_image, iSup, ← Set.range_comp]
  rfl

/-- Ideal multiplication distributes on the right over arbitrary indexed suprema. -/
theorem iSup_mul {ι : Sort*} (f : ι → MorphismIdeal C) (J : MorphismIdeal C) :
    (⨆ i, f i) * J = ⨆ i, f i * J := by
  rw [iSup, sSup_mul_distrib, ← sSup_image, iSup, ← Set.range_comp]
  rfl

/-- The product of two morphism ideals is bounded above by their binary meet. -/
theorem mul_le_inf (I J : MorphismIdeal C) : I * J ≤ I ⊓ J :=
  le_inf (mul_le_left I J) (mul_le_right I J)

private def leftResiduationIdeal (I J : MorphismIdeal C) : MorphismIdeal C where
  hom X Y :=
    { carrier := {f : X ⟶ Y | ∀ ⦃W : C⦄ (g : W ⟶ X), g ∈ I.hom W X → g ≫ f ∈ J.hom W Y}
      zero_mem' := by simp
      add_mem' := fun h₁ h₂ _ g hg ↦ by rw [Preadditive.comp_add]; exact add_mem (h₁ g hg) (h₂ g hg)
      neg_mem' := fun hf _ g hg ↦ by rw [Preadditive.comp_neg]; exact neg_mem (hf g hg) }
  comp_mem_left {_ _ _} a {_} hf _ g hg := by
    rw [← Category.assoc]; exact hf (g ≫ a) (I.comp_mem_right a hg)
  comp_mem_right {_ _ _} {_} b hf _ g hg := by
    rw [← Category.assoc]; exact J.comp_mem_right b (hf g hg)

private def rightResiduationIdeal (I J : MorphismIdeal C) : MorphismIdeal C where
  hom X Y :=
    { carrier := {f : X ⟶ Y | ∀ ⦃W : C⦄ (g : Y ⟶ W), g ∈ I.hom Y W → f ≫ g ∈ J.hom X W}
      zero_mem' := by simp
      add_mem' := fun h₁ h₂ _ g hg ↦ by rw [Preadditive.add_comp]; exact add_mem (h₁ g hg) (h₂ g hg)
      neg_mem' := fun hf _ g hg ↦ by rw [Preadditive.neg_comp]; exact neg_mem (hf g hg) }
  comp_mem_left {_ _ _} a {_} hf _ g hg := by
    rw [Category.assoc]; exact J.comp_mem_left a (hf g hg)
  comp_mem_right {_ _ _} {_} b hf _ g hg := by
    rw [Category.assoc]; exact hf (b ≫ g) (I.comp_mem_left b hg)

private theorem leftMulResiduation_eq_ideal (I J : MorphismIdeal C) :
    I ⇨ₗ J = leftResiduationIdeal I J := by
  refine le_antisymm ?_
    (Quantale.leftMulResiduation_le_iff_mul_le.mpr (mul_le_iff.mpr fun _ _ _ g f hg hf ↦ hf g hg))
  rw [Quantale.leftMulResiduation]
  exact sSup_le fun _ hK ↦ le_def.mpr fun _ _ f hf _ g hg ↦ mul_le_iff.mp hK g f hg hf

private theorem rightMulResiduation_eq_ideal (I J : MorphismIdeal C) :
    I ⇨ᵣ J = rightResiduationIdeal I J := by
  refine le_antisymm ?_
    (Quantale.rightMulResiduation_le_iff_mul_le.mpr (mul_le_iff.mpr fun _ _ _ f g hf hg ↦ hf g hg))
  rw [Quantale.rightMulResiduation]
  exact sSup_le fun _ hK ↦ le_def.mpr fun _ _ f hf _ g hg ↦ mul_le_iff.mp hK f g hf hg

/-- Explicit morphism-level characterization of the left quantale residuation `I ⇨ₗ J`: a morphism
`f : X ⟶ Y` lies in `(I ⇨ₗ J).hom X Y` if and only if `g ≫ f ∈ J.hom W Y` for every `W : C` and
`g ∈ I.hom W X`. -/
@[grind =]
theorem mem_leftMulResiduation_hom {I J : MorphismIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (I ⇨ₗ J).hom X Y ↔ ∀ ⦃W : C⦄ (g : W ⟶ X), g ∈ I.hom W X → g ≫ f ∈ J.hom W Y := by
  rw [leftMulResiduation_eq_ideal]; rfl

/-- Explicit morphism-level characterization of the right quantale residuation `I ⇨ᵣ J`: a morphism
`f : X ⟶ Y` lies in `(I ⇨ᵣ J).hom X Y` if and only if `f ≫ g ∈ J.hom X W` for every `W : C` and
`g ∈ I.hom Y W`. -/
@[grind =]
theorem mem_rightMulResiduation_hom {I J : MorphismIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (I ⇨ᵣ J).hom X Y ↔ ∀ ⦃W : C⦄ (g : Y ⟶ W), g ∈ I.hom Y W → f ≫ g ∈ J.hom X W := by
  rw [rightMulResiduation_eq_ideal]; rfl

/-- Characterization of the left ideal annihilator `I ⇨ₗ ⊥`: `f : X ⟶ Y` belongs to
`(I ⇨ₗ ⊥).hom X Y` if and only if `g ≫ f = 0` for all `g ∈ I.hom W X`. -/
theorem mem_leftAnnihilator_hom {I : MorphismIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (I ⇨ₗ ⊥).hom X Y ↔ ∀ ⦃W : C⦄ (g : W ⟶ X), g ∈ I.hom W X → g ≫ f = 0 := by
  rw [mem_leftMulResiduation_hom]; simp

/-- Characterization of the right ideal annihilator `I ⇨ᵣ ⊥`: `f : X ⟶ Y` belongs to
`(I ⇨ᵣ ⊥).hom X Y` if and only if `f ≫ g = 0` for all `g ∈ I.hom Y W`. -/
theorem mem_rightAnnihilator_hom {I : MorphismIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (I ⇨ᵣ ⊥).hom X Y ↔ ∀ ⦃W : C⦄ (g : Y ⟶ W), g ∈ I.hom Y W → f ≫ g = 0 := by
  rw [mem_rightMulResiduation_hom]; simp

/-- Left residuation by the top morphism ideal is the identity. -/
@[simp]
theorem top_leftMulResiduation (J : MorphismIdeal C) : (⊤ : MorphismIdeal C) ⇨ₗ J = J := by
  ext X Y f
  rw [mem_leftMulResiduation_hom]
  exact ⟨fun h ↦ by simpa using h (𝟙 X) (mem_top _), fun hf _ g _ ↦ J.comp_mem_left g hf⟩

/-- Right residuation by the top morphism ideal is the identity. -/
@[simp]
theorem top_rightMulResiduation (J : MorphismIdeal C) : (⊤ : MorphismIdeal C) ⇨ᵣ J = J := by
  ext X Y f
  rw [mem_rightMulResiduation_hom]
  exact ⟨fun h ↦ by simpa using h (𝟙 Y) (mem_top _), fun hf _ g _ ↦ J.comp_mem_right g hf⟩

/-- Left residuation by the zero morphism ideal `⊥` is the top morphism ideal `⊤`. -/
@[simp]
theorem bot_leftMulResiduation (J : MorphismIdeal C) : (⊥ : MorphismIdeal C) ⇨ₗ J = ⊤ := by
  ext X Y f; rw [mem_leftMulResiduation_hom]; simp

/-- Right residuation by the zero morphism ideal `⊥` is the top morphism ideal `⊤`. -/
@[simp]
theorem bot_rightMulResiduation (J : MorphismIdeal C) : (⊥ : MorphismIdeal C) ⇨ᵣ J = ⊤ := by
  ext X Y f; rw [mem_rightMulResiduation_hom]; simp

end Quantale

/-! ### Generated morphism ideals and endomorphism corner two-sided ideals -/

section SpanAndCorner

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The two-sided morphism ideal generated by a family `S` of morphism subsets, defined as the
infimum of all morphism ideals containing `S` objectwise. -/
def span (S : ∀ X Y : C, Set (X ⟶ Y)) : MorphismIdeal C :=
  sInf {I | ∀ X Y, S X Y ⊆ I.hom X Y}

/-- Explicit `sInf` formula for `MorphismIdeal.span S`. -/
theorem span_def (S : ∀ X Y : C, Set (X ⟶ Y)) :
    span S = sInf {I | ∀ X Y, S X Y ⊆ I.hom X Y} := rfl

/-- Every generating morphism in `S X Y` belongs to `(span S).hom X Y`. -/
theorem subset_span {S : ∀ X Y : C, Set (X ⟶ Y)} (X Y : C) :
    S X Y ⊆ (span S).hom X Y := fun _ hf ↦
  mem_sInf_hom.mpr fun _ hI ↦ hI X Y hf

/-- Galois adjunction for `MorphismIdeal.span`: `span S ≤ I` holds if and only if `I` contains
every morphism set `S X Y`. -/
@[simp, grind =]
theorem span_le_iff {S : ∀ X Y : C, Set (X ⟶ Y)} {I : MorphismIdeal C} :
    span S ≤ I ↔ ∀ X Y, S X Y ⊆ I.hom X Y :=
  ⟨fun h X Y _ hf ↦ le_def.mp h _ (subset_span X Y hf), fun h ↦ sInf_le h⟩

/-- `MorphismIdeal.span` is monotone with respect to objectwise inclusion of generating sets. -/
theorem span_mono {S₁ S₂ : ∀ X Y : C, Set (X ⟶ Y)} (h : ∀ X Y, S₁ X Y ⊆ S₂ X Y) :
    span S₁ ≤ span S₂ :=
  span_le_iff.mpr fun X Y ↦ (h X Y).trans (subset_span X Y)

/-- Generating from the bottom family yields the zero morphism ideal. -/
@[simp, grind =]
theorem span_bot : span (⊥ : ∀ X Y : C, Set (X ⟶ Y)) = ⊥ :=
  le_antisymm (span_le_iff.mpr fun _ _ ↦ Set.empty_subset _) bot_le

/-- Generating from objectwise empty sets yields the zero morphism ideal. -/
@[simp, grind =]
theorem span_empty : span (fun (X Y : C) ↦ (∅ : Set (X ⟶ Y))) = ⊥ := span_bot

/-- `MorphismIdeal.span` carries objectwise binary unions to binary joins of morphism ideals. -/
theorem span_union (S₁ S₂ : ∀ X Y : C, Set (X ⟶ Y)) :
    span (fun X Y ↦ S₁ X Y ∪ S₂ X Y) = span S₁ ⊔ span S₂ := by
  refine le_antisymm ?_ (sup_le
    (span_mono fun _ _ ↦ Set.subset_union_left)
    (span_mono fun _ _ ↦ Set.subset_union_right))
  refine span_le_iff.mpr fun X Y _ hf ↦ ?_
  exact hf.elim (fun h ↦ mem_sup_left (subset_span X Y h))
    (fun h ↦ mem_sup_right (subset_span X Y h))

/-- `MorphismIdeal.span` preserves binary joins of generating families. -/
@[simp, grind =]
theorem span_sup (S₁ S₂ : ∀ X Y : C, Set (X ⟶ Y)) :
    span (S₁ ⊔ S₂) = span S₁ ⊔ span S₂ := span_union S₁ S₂

private def spanClosureIdeal (S : ∀ X Y : C, Set (X ⟶ Y)) : MorphismIdeal C where
  hom X Y := AddSubgroup.closure
    {h : X ⟶ Y | ∃ (U V : C) (a : X ⟶ U) (s : U ⟶ V) (b : V ⟶ Y), s ∈ S U V ∧ h = a ≫ s ≫ b}
  comp_mem_left {_ _ _} p {_} hh := by
    induction hh using AddSubgroup.closure_induction with
    | mem _ hh =>
      obtain ⟨U, V, a, s, b, hs, rfl⟩ := hh
      exact AddSubgroup.subset_closure ⟨U, V, p ≫ a, s, b, hs, by simp⟩
    | zero => simp
    | add _ _ _ _ hx hy => simpa using add_mem hx hy
    | neg _ _ hx => simpa using neg_mem hx
  comp_mem_right {_ _ _} {_} q hh := by
    induction hh using AddSubgroup.closure_induction with
    | mem _ hh =>
      obtain ⟨U, V, a, s, b, hs, rfl⟩ := hh
      exact AddSubgroup.subset_closure ⟨U, V, a, s, b ≫ q, hs, by simp⟩
    | zero => simp
    | add _ _ _ _ hx hy => simpa using add_mem hx hy
    | neg _ _ hx => simpa using neg_mem hx

/-- Explicit constructive formula for `MorphismIdeal.span`: on each hom group `X ⟶ Y`,
`(span S).hom X Y` is the additive subgroup generated by all two-sided composites `a ≫ s ≫ b` with
`s ∈ S U V`. -/
theorem span_hom_eq_closure (S : ∀ X Y : C, Set (X ⟶ Y)) (X Y : C) :
    (span S).hom X Y = AddSubgroup.closure
      {h : X ⟶ Y |
        ∃ (U V : C) (a : X ⟶ U) (s : U ⟶ V) (b : V ⟶ Y), s ∈ S U V ∧ h = a ≫ s ≫ b} := by
  have heq : span S = spanClosureIdeal S := by
    refine le_antisymm
      (span_le_iff.mpr fun A B s hs ↦ AddSubgroup.subset_closure ⟨A, B, 𝟙 A, s, 𝟙 B, hs, by simp⟩)
      (le_def.mpr fun A B _ hh ↦ (AddSubgroup.closure_le ((span S).hom A B)).mpr ?_ hh)
    rintro _ ⟨U, V, a, s, b, hs, rfl⟩
    exact (span S).comp_mem_left a ((span S).comp_mem_right b (subset_span U V hs))
  rw [heq]; rfl

/-- Membership characterization for `MorphismIdeal.span` via the additive closure of two-sided
composites `a ≫ s ≫ b`. -/
theorem mem_span_hom_iff {S : ∀ X Y : C, Set (X ⟶ Y)} {X Y : C} {f : X ⟶ Y} :
    f ∈ (span S).hom X Y ↔
      f ∈ AddSubgroup.closure
        {h : X ⟶ Y |
          ∃ (U V : C) (a : X ⟶ U) (s : U ⟶ V) (b : V ⟶ Y), s ∈ S U V ∧ h = a ≫ s ≫ b} := by
  rw [span_hom_eq_closure]

/-- The two-sided ideal of the endomorphism ring `End X` cut out by evaluating a morphism ideal
`I : MorphismIdeal C` at `(X, X)`. -/
def endTwoSidedIdeal (I : MorphismIdeal C) (X : C) : TwoSidedIdeal (End X) :=
  TwoSidedIdeal.mk' {u : End X | u.asHom ∈ I.hom X X} (zero_mem _)
    (fun hu hv ↦ add_mem hu hv) (fun hu ↦ neg_mem hu)
    (fun {u _} hv ↦ I.comp_mem_right u.asHom hv)
    (fun {_ v} hu ↦ I.comp_mem_left v.asHom hu)

/-- Explicit `TwoSidedIdeal.mk'` constructor formula for `I.endTwoSidedIdeal X`. -/
theorem endTwoSidedIdeal_def (I : MorphismIdeal C) (X : C) :
    I.endTwoSidedIdeal X =
      TwoSidedIdeal.mk' {u : End X | u.asHom ∈ I.hom X X} (zero_mem _)
        (fun hu hv ↦ add_mem hu hv) (fun hu ↦ neg_mem hu)
        (fun {u _} hv ↦ I.comp_mem_right u.asHom hv)
        (fun {_ v} hu ↦ I.comp_mem_left v.asHom hu) := rfl

/-- An endomorphism `u : End X` belongs to `I.endTwoSidedIdeal X` iff `u.asHom ∈ I.hom X X`. -/
@[simp, grind =]
theorem mem_endTwoSidedIdeal_iff {I : MorphismIdeal C} {X : C} {u : End X} :
    u ∈ I.endTwoSidedIdeal X ↔ u.asHom ∈ I.hom X X :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ u

/-- Evaluating morphism ideals at `End X` is monotone. -/
theorem endTwoSidedIdeal_mono (X : C) :
    Monotone (fun I : MorphismIdeal C ↦ I.endTwoSidedIdeal X) := fun _ _ h _ hu ↦
  mem_endTwoSidedIdeal_iff.mpr (le_def.mp h _ (mem_endTwoSidedIdeal_iff.mp hu))

/-- Evaluating the zero morphism ideal at `End X` yields the zero two-sided ideal. -/
@[simp, grind =]
theorem bot_endTwoSidedIdeal (X : C) : (⊥ : MorphismIdeal C).endTwoSidedIdeal X = ⊥ := by
  ext u; simp [End.ext_iff]

/-- Evaluating the top morphism ideal at `End X` yields the top two-sided ideal. -/
@[simp, grind =]
theorem top_endTwoSidedIdeal (X : C) : (⊤ : MorphismIdeal C).endTwoSidedIdeal X = ⊤ := by
  ext u; simp

/-- Evaluating morphism ideals at `End X` preserves binary meets. -/
@[simp, grind =]
theorem inf_endTwoSidedIdeal (I J : MorphismIdeal C) (X : C) :
    (I ⊓ J).endTwoSidedIdeal X = I.endTwoSidedIdeal X ⊓ J.endTwoSidedIdeal X := by
  ext u; simp [TwoSidedIdeal.mem_inf]

/-- Evaluating morphism ideals at `End X` preserves binary joins. -/
@[simp, grind =]
theorem sup_endTwoSidedIdeal (I J : MorphismIdeal C) (X : C) :
    (I ⊔ J).endTwoSidedIdeal X = I.endTwoSidedIdeal X ⊔ J.endTwoSidedIdeal X := by
  ext u
  rw [mem_endTwoSidedIdeal_iff, sup_hom, AddSubgroup.mem_sup, TwoSidedIdeal.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨End.of a, mem_endTwoSidedIdeal_iff.mpr ha,
      End.of b, mem_endTwoSidedIdeal_iff.mpr hb, End.ext hab⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a.asHom, mem_endTwoSidedIdeal_iff.mp ha, b.asHom, mem_endTwoSidedIdeal_iff.mp hb, rfl⟩

/-- Evaluating morphism ideals at `End X` preserves arbitrary infima. -/
@[simp, grind =]
theorem sInf_endTwoSidedIdeal (S : Set (MorphismIdeal C)) (X : C) :
    (sInf S).endTwoSidedIdeal X = ⨅ I ∈ S, I.endTwoSidedIdeal X := by
  ext u
  rw [← sInf_image, mem_endTwoSidedIdeal_iff, mem_sInf_hom, TwoSidedIdeal.mem_sInf]
  simp

/-- Evaluating morphism ideals at `End X` preserves indexed infima. -/
@[simp, grind =]
theorem iInf_endTwoSidedIdeal {ι : Type*} (f : ι → MorphismIdeal C) (X : C) :
    (⨅ i, f i).endTwoSidedIdeal X = ⨅ i, (f i).endTwoSidedIdeal X := by
  ext u
  rw [mem_endTwoSidedIdeal_iff, mem_iInf_hom, TwoSidedIdeal.mem_iInf]
  simp

/-- The two-sided ideal of `End X` generated by pairwise products `x * y` with
`x ∈ I.endTwoSidedIdeal X` and `y ∈ J.endTwoSidedIdeal X` is contained in
`(I * J).endTwoSidedIdeal X` (and this inclusion can be strict on general preadditive
categories). -/
theorem span_mul_endTwoSidedIdeal_le (I J : MorphismIdeal C) (X : C) :
    TwoSidedIdeal.span
      {z : End X | ∃ x ∈ I.endTwoSidedIdeal X, ∃ y ∈ J.endTwoSidedIdeal X, z = x * y} ≤
        (I * J).endTwoSidedIdeal X := by
  rw [TwoSidedIdeal.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe, mem_endTwoSidedIdeal_iff, End.mul_asHom]
  exact comp_mem_mul (mem_endTwoSidedIdeal_iff.mp hy) (mem_endTwoSidedIdeal_iff.mp hx)

end SpanAndCorner

end TauCeti.MorphismIdeal

/-! ### Single-object ideal order isomorphism -/

namespace CategoryTheory.SingleObj

/-- Evaluating morphism ideals of the single-object preadditive category `SingleObj R` at its
unique object defines an order isomorphism onto `TwoSidedIdeal R`. -/
def morphismIdealOrderIso (R : Type u) [Ring R] :
    TauCeti.MorphismIdeal (SingleObj R) ≃o TwoSidedIdeal R where
  toFun I :=
    TwoSidedIdeal.mk' (I.hom (SingleObj.star R) (SingleObj.star R) : Set R) (zero_mem _)
      (fun hx hy ↦ add_mem hx hy) (fun hx ↦ neg_mem hx)
      (fun {x _} hy ↦ I.comp_mem_right x hy)
      (fun {_ y} hx ↦ I.comp_mem_left y hx)
  invFun J :=
    { hom _ _ :=
        { carrier := (J : Set R)
          zero_mem' := J.zero_mem
          add_mem' := fun hx hy ↦ J.add_mem hx hy
          neg_mem' := fun hx ↦ J.neg_mem hx }
      comp_mem_left {_ _ _} f {g} hg := J.mul_mem_right g f hg
      comp_mem_right {_ _ _} {f} g hf := J.mul_mem_left g f hf }
  left_inv I := by ext ⟨⟩ ⟨⟩ r; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ r
  right_inv J := by ext r; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ r
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun h ↦ TauCeti.MorphismIdeal.le_def.mpr fun ⟨⟩ ⟨⟩ (r : R) hr ↦ ?_,
      fun h (r : R) hr ↦ ?_⟩
    · have hr' : r ∈ _ → r ∈ _ := @h r
      rw [Equiv.coe_fn_mk, TwoSidedIdeal.mem_mk', TwoSidedIdeal.mem_mk'] at hr'
      exact hr' hr
    · rw [Equiv.coe_fn_mk, TwoSidedIdeal.mem_mk'] at hr ⊢
      exact TauCeti.MorphismIdeal.le_def.mp h r hr

/-- Explicit `TwoSidedIdeal.mk'` formula for `SingleObj.morphismIdealOrderIso R I`. -/
theorem morphismIdealOrderIso_def {R : Type u} [Ring R]
    (I : TauCeti.MorphismIdeal (SingleObj R)) :
    morphismIdealOrderIso R I =
      TwoSidedIdeal.mk' (I.hom (SingleObj.star R) (SingleObj.star R) : Set R) (zero_mem _)
        (fun hx hy ↦ add_mem hx hy) (fun hx ↦ neg_mem hx)
        (fun {x _} hy ↦ I.comp_mem_right x hy)
        (fun {_ y} hx ↦ I.comp_mem_left y hx) := rfl

/-- Membership in `SingleObj.morphismIdealOrderIso R I` coincides with membership at
`SingleObj.star R`. -/
@[simp, grind =]
theorem mem_morphismIdealOrderIso_iff {R : Type u} [Ring R]
    {I : TauCeti.MorphismIdeal (SingleObj R)} {r : R} :
    r ∈ morphismIdealOrderIso R I ↔ r ∈ I.hom (SingleObj.star R) (SingleObj.star R) := by
  rw [morphismIdealOrderIso_def, TwoSidedIdeal.mem_mk']
  rfl

/-- Membership in `((SingleObj.morphismIdealOrderIso R).symm J).hom X Y` coincides with membership
in `J : TwoSidedIdeal R`. -/
@[simp, grind =]
theorem mem_morphismIdealOrderIso_symm_hom_iff {R : Type u} [Ring R]
    {J : TwoSidedIdeal R} {X Y : SingleObj R} {r : X ⟶ Y} :
    r ∈ ((morphismIdealOrderIso R).symm J).hom X Y ↔ (r : R) ∈ J := by
  rfl

/-- `SingleObj.morphismIdealOrderIso` preserves `⊥`. -/
theorem morphismIdealOrderIso_bot (R : Type u) [Ring R] :
    morphismIdealOrderIso R ⊥ = ⊥ := OrderIso.map_bot (morphismIdealOrderIso R)

/-- `SingleObj.morphismIdealOrderIso` preserves `⊤`. -/
theorem morphismIdealOrderIso_top (R : Type u) [Ring R] :
    morphismIdealOrderIso R ⊤ = ⊤ := OrderIso.map_top (morphismIdealOrderIso R)

/-- `SingleObj.morphismIdealOrderIso` preserves binary meets. -/
theorem morphismIdealOrderIso_inf {R : Type u} [Ring R]
    (I J : TauCeti.MorphismIdeal (SingleObj R)) :
    morphismIdealOrderIso R (I ⊓ J) =
      morphismIdealOrderIso R I ⊓ morphismIdealOrderIso R J :=
  OrderIso.map_inf (morphismIdealOrderIso R) I J

/-- `SingleObj.morphismIdealOrderIso` preserves binary joins. -/
theorem morphismIdealOrderIso_sup {R : Type u} [Ring R]
    (I J : TauCeti.MorphismIdeal (SingleObj R)) :
    morphismIdealOrderIso R (I ⊔ J) =
      morphismIdealOrderIso R I ⊔ morphismIdealOrderIso R J :=
  OrderIso.map_sup (morphismIdealOrderIso R) I J

end CategoryTheory.SingleObj

/-! ### Multiplicative order isomorphisms on opposite, matrix, and Karoubi envelopes -/

namespace TauCeti.MorphismIdeal

open CategoryTheory

section Envelopes

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Opposite transport `I ↦ I.op` as an order isomorphism between morphism ideals of `C` and
morphism ideals of `Cᵒᵖ`. -/
def opOrderIso : MorphismIdeal C ≃o MorphismIdeal Cᵒᵖ where
  toFun := op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop
  map_rel_iff' := op_le_op_iff

/-- Underlying equivalence of `MorphismIdeal.opOrderIso`. -/
theorem opOrderIso_def :
    (opOrderIso : MorphismIdeal C ≃o MorphismIdeal Cᵒᵖ).toEquiv = ⟨op, unop, unop_op, op_unop⟩ :=
  rfl

/-- Evaluation of `MorphismIdeal.opOrderIso` sends `I` to `I.op`. -/
@[simp, grind =]
theorem opOrderIso_apply (I : MorphismIdeal C) : opOrderIso I = I.op := rfl

/-- Inverse evaluation of `MorphismIdeal.opOrderIso` sends `I` to `I.unop`. -/
@[simp, grind =]
theorem opOrderIso_symm_apply (I : MorphismIdeal Cᵒᵖ) : opOrderIso.symm I = I.unop := rfl

/-- Taking opposites preserves the zero morphism ideal `⊥`. -/
@[simp, grind =]
theorem op_bot : (⊥ : MorphismIdeal C).op = ⊥ := OrderIso.map_bot opOrderIso

/-- Taking opposites preserves the top morphism ideal `⊤`. -/
@[simp, grind =]
theorem op_top : (⊤ : MorphismIdeal C).op = ⊤ := OrderIso.map_top opOrderIso

/-- Taking opposites preserves the multiplicative identity ideal (`1 = ⊤`). Note that `one_eq_top`
is `@[simp]`, so `simp` normalizes `(1 : MorphismIdeal C).op` via `one_eq_top` and `op_top`. -/
theorem op_one : (1 : MorphismIdeal C).op = 1 := by simp

/-- Taking unopposites preserves the zero morphism ideal `⊥`. -/
@[simp, grind =]
theorem unop_bot : (⊥ : MorphismIdeal Cᵒᵖ).unop = ⊥ := OrderIso.map_bot opOrderIso.symm

/-- Taking unopposites preserves the top morphism ideal `⊤`. -/
@[simp, grind =]
theorem unop_top : (⊤ : MorphismIdeal Cᵒᵖ).unop = ⊤ := OrderIso.map_top opOrderIso.symm

/-- Taking unopposites preserves the multiplicative identity ideal (`1 = ⊤`). -/
theorem unop_one : (1 : MorphismIdeal Cᵒᵖ).unop = 1 := by simp

private theorem op_mul_le (I J : MorphismIdeal C) : (I * J).op ≤ J.op * I.op := by
  rw [← unop_le_unop_iff, unop_op]
  refine mul_le_iff.mpr fun _ _ _ g f hg hf ↦ ?_
  rw [mem_unop_hom, op_comp]
  exact comp_mem_mul ((I.mem_op_hom f.op).mpr hf) ((J.mem_op_hom g.op).mpr hg)

private theorem unop_mul_le (I J : MorphismIdeal Cᵒᵖ) : (I * J).unop ≤ J.unop * I.unop := by
  rw [← op_le_op_iff, op_unop]
  refine mul_le_iff.mpr fun _ _ _ g f hg hf ↦ ?_
  rw [mem_op_hom, unop_comp]
  exact comp_mem_mul ((I.mem_unop_hom f.unop).mpr hf) ((J.mem_unop_hom g.unop).mpr hg)

/-- Taking the opposite of a product of morphism ideals reverses the order of multiplication. -/
@[simp, grind =]
theorem op_mul (I J : MorphismIdeal C) : (I * J).op = J.op * I.op := by
  refine le_antisymm (op_mul_le I J) ?_
  rw [← unop_le_unop_iff, unop_op]
  simpa using unop_mul_le J.op I.op

/-- Taking the unopposite of a product of morphism ideals on `Cᵒᵖ` reverses the order of
multiplication. -/
@[simp, grind =]
theorem unop_mul (I J : MorphismIdeal Cᵒᵖ) : (I * J).unop = J.unop * I.unop :=
  op_injective (by simp)

/-- Opposite transport defines a multiplicative monoid isomorphism from `MorphismIdeal C` onto the
multiplicative opposite `(MorphismIdeal Cᵒᵖ)ᵐᵒᵖ`. -/
def opMulEquiv : MorphismIdeal C ≃* (MorphismIdeal Cᵒᵖ)ᵐᵒᵖ where
  toFun I := MulOpposite.op I.op
  invFun I := I.unop.unop
  left_inv I := by simp
  right_inv I := by simp
  map_mul' I J := by simp [MulOpposite.op_mul]

/-- Explicit formula for `opMulEquiv` on a morphism ideal `I`. -/
@[simp, grind =]
theorem opMulEquiv_apply (I : MorphismIdeal C) : opMulEquiv I = MulOpposite.op I.op := rfl

/-- Inverse evaluation of `opMulEquiv` unwraps `MulOpposite` and `Cᵒᵖ`. -/
@[simp, grind =]
theorem opMulEquiv_symm_apply (I : (MorphismIdeal Cᵒᵖ)ᵐᵒᵖ) :
    opMulEquiv.symm I = I.unop.unop := rfl

/-- Entrywise matrix extension `I ↦ I.mat` and pullback along `Mat_.embedding C` form an order
isomorphism between `MorphismIdeal C` and `MorphismIdeal (Mat_ C)`. -/
noncomputable def matOrderIso : MorphismIdeal C ≃o MorphismIdeal (Mat_ C) where
  toFun := mat
  invFun J := J.comap (Mat_.embedding C)
  left_inv := mat_comap_embedding
  right_inv := comap_embedding_mat
  map_rel_iff' := mat_le_mat_iff

/-- Underlying equivalence of `MorphismIdeal.matOrderIso`. -/
theorem matOrderIso_def :
    (matOrderIso : MorphismIdeal C ≃o MorphismIdeal (Mat_ C)).toEquiv =
      ⟨mat, fun J ↦ J.comap (Mat_.embedding C), mat_comap_embedding, comap_embedding_mat⟩ := rfl

/-- Evaluation of `MorphismIdeal.matOrderIso` sends `I` to `I.mat`. -/
@[simp, grind =]
theorem matOrderIso_apply (I : MorphismIdeal C) : matOrderIso I = I.mat := rfl

/-- Inverse evaluation of `MorphismIdeal.matOrderIso` pulls back along `Mat_.embedding C`. -/
@[simp, grind =]
theorem matOrderIso_symm_apply (J : MorphismIdeal (Mat_ C)) :
    matOrderIso.symm J = J.comap (Mat_.embedding C) := rfl

/-- Entrywise matrix extension preserves the zero morphism ideal `⊥`. -/
@[simp, grind =]
theorem mat_bot : (⊥ : MorphismIdeal C).mat = ⊥ := OrderIso.map_bot matOrderIso

/-- Entrywise matrix extension preserves the top morphism ideal `⊤`. -/
@[simp, grind =]
theorem mat_top : (⊤ : MorphismIdeal C).mat = ⊤ := OrderIso.map_top matOrderIso

/-- Entrywise matrix extension preserves the multiplicative identity ideal (`1 = ⊤`). -/
theorem mat_one : (1 : MorphismIdeal C).mat = 1 := by simp

/-- Entrywise matrix extension commutes with multiplication of morphism ideals. -/
@[simp, grind =]
theorem mat_mul (I J : MorphismIdeal C) : (I * J).mat = I.mat * J.mat := by
  refine le_antisymm ?_ ?_
  · have h := I.mat.mul_comap_le_comap_mul J.mat (Mat_.embedding C)
    rw [mat_comap_embedding, mat_comap_embedding] at h
    calc
      (I * J).mat ≤ ((I.mat * J.mat).comap (Mat_.embedding C)).mat := mat_le_mat_iff.mpr h
      _ = I.mat * J.mat := comap_embedding_mat _
  · refine mul_le_iff.mpr fun _ _ _ g f hg hf ↦ ?_
    rw [mem_mat_hom]
    intro i k
    rw [Mat_.comp_apply]
    exact sum_mem fun j _ ↦ comp_mem_mul ((J.mem_mat_hom.mp hg) i j) ((I.mem_mat_hom.mp hf) j k)

/-- Entrywise matrix extension defines a multiplicative monoid isomorphism between
`MorphismIdeal C` and `MorphismIdeal (Mat_ C)`. -/
noncomputable def matMulEquiv : MorphismIdeal C ≃* MorphismIdeal (Mat_ C) where
  __ := matOrderIso.toEquiv
  map_mul' := mat_mul

/-- Explicit formula for `matMulEquiv` on a morphism ideal `I`. -/
@[simp, grind =]
theorem matMulEquiv_apply (I : MorphismIdeal C) : matMulEquiv I = I.mat := rfl

/-- Inverse evaluation of `matMulEquiv` pulls back along `Mat_.embedding C`. -/
@[simp, grind =]
theorem matMulEquiv_symm_apply (J : MorphismIdeal (Mat_ C)) :
    matMulEquiv.symm J = J.comap (Mat_.embedding C) := rfl

/-- Underlying-morphism extension `I ↦ I.karoubi` and pullback along `Idempotents.toKaroubi C` form
an order isomorphism between `MorphismIdeal C` and `MorphismIdeal (Idempotents.Karoubi C)`. -/
def karoubiOrderIso : MorphismIdeal C ≃o MorphismIdeal (Idempotents.Karoubi C) where
  toFun := karoubi
  invFun J := J.comap (Idempotents.toKaroubi C)
  left_inv := karoubi_comap_toKaroubi
  right_inv := comap_toKaroubi_karoubi
  map_rel_iff' := karoubi_le_karoubi_iff

/-- Underlying equivalence of `MorphismIdeal.karoubiOrderIso`. -/
theorem karoubiOrderIso_def :
    (karoubiOrderIso : MorphismIdeal C ≃o MorphismIdeal (Idempotents.Karoubi C)).toEquiv =
      ⟨karoubi, fun J ↦ J.comap (Idempotents.toKaroubi C),
        karoubi_comap_toKaroubi, comap_toKaroubi_karoubi⟩ := rfl

/-- Evaluation of `MorphismIdeal.karoubiOrderIso` sends `I` to `I.karoubi`. -/
@[simp, grind =]
theorem karoubiOrderIso_apply (I : MorphismIdeal C) : karoubiOrderIso I = I.karoubi := rfl

/-- Inverse evaluation of `MorphismIdeal.karoubiOrderIso` pulls back along
`Idempotents.toKaroubi C`. -/
@[simp, grind =]
theorem karoubiOrderIso_symm_apply (J : MorphismIdeal (Idempotents.Karoubi C)) :
    karoubiOrderIso.symm J = J.comap (Idempotents.toKaroubi C) := rfl

/-- Karoubi extension preserves the zero morphism ideal `⊥`. -/
@[simp, grind =]
theorem karoubi_bot : (⊥ : MorphismIdeal C).karoubi = ⊥ := OrderIso.map_bot karoubiOrderIso

/-- Karoubi extension preserves the top morphism ideal `⊤`. -/
@[simp, grind =]
theorem karoubi_top : (⊤ : MorphismIdeal C).karoubi = ⊤ := OrderIso.map_top karoubiOrderIso

/-- Karoubi extension preserves the multiplicative identity ideal (`1 = ⊤`). -/
theorem karoubi_one : (1 : MorphismIdeal C).karoubi = 1 := by simp

/-- Karoubi extension commutes with multiplication of morphism ideals. -/
@[simp, grind =]
theorem karoubi_mul (I J : MorphismIdeal C) : (I * J).karoubi = I.karoubi * J.karoubi := by
  refine le_antisymm ?_ ?_
  · have h := I.karoubi.mul_comap_le_comap_mul J.karoubi (Idempotents.toKaroubi C)
    rw [karoubi_comap_toKaroubi, karoubi_comap_toKaroubi] at h
    calc
      (I * J).karoubi ≤ ((I.karoubi * J.karoubi).comap (Idempotents.toKaroubi C)).karoubi :=
        karoubi_le_karoubi_iff.mpr h
      _ = I.karoubi * J.karoubi := comap_toKaroubi_karoubi _
  · refine mul_le_iff.mpr fun _ _ _ g f hg hf ↦ ?_
    rw [mem_karoubi_hom, Idempotents.Karoubi.comp_f]
    exact comp_mem_mul (J.mem_karoubi_hom.mp hg) (I.mem_karoubi_hom.mp hf)

/-- Karoubi extension defines a multiplicative monoid isomorphism between `MorphismIdeal C` and
`MorphismIdeal (Idempotents.Karoubi C)`. -/
def karoubiMulEquiv : MorphismIdeal C ≃* MorphismIdeal (Idempotents.Karoubi C) where
  __ := karoubiOrderIso.toEquiv
  map_mul' := karoubi_mul

/-- Explicit formula for `karoubiMulEquiv` on a morphism ideal `I`. -/
@[simp, grind =]
theorem karoubiMulEquiv_apply (I : MorphismIdeal C) : karoubiMulEquiv I = I.karoubi := rfl

/-- Inverse evaluation of `karoubiMulEquiv` pulls back along `Idempotents.toKaroubi C`. -/
@[simp, grind =]
theorem karoubiMulEquiv_symm_apply (J : MorphismIdeal (Idempotents.Karoubi C)) :
    karoubiMulEquiv.symm J = J.comap (Idempotents.toKaroubi C) := rfl

end Envelopes

end TauCeti.MorphismIdeal
