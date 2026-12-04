module

public import PaperLib.CategoryTheory.Exact.QuillenExact.ObscureAxiom
public import TauCeti.CategoryTheory.Products.Basic

import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Quillen's Obscure Axioms and Weakly Idempotent Complete Exact Categories

Building on `PaperLib.CategoryTheory.Exact.QuillenExact.ObscureAxiom`, this module establishes
self-pushouts via cokernels and self-pullbacks via kernels, colimit/limit cancellation forms of
Quillen's obscure axioms, Bühler's preadditive splitting characterizations and permanence properties
of `PaperLib.CategoryTheory.IsWeaklyIdempotentComplete`, the five-way Thomason–Trobaugh cancellation
criterion for `TauCeti.ExactStructure`, and a strict three-tier separation inside
`FGModuleCat.{0} ℚ` pairing `evenDimRatVec` with upstream `notIsoOneDim`.

## Main declarations

- `CategoryTheory.isPushout_self_biprod_inl_of_isColimit`,
  `CategoryTheory.isPushout_self_biprod_inl`,
  `CategoryTheory.isPullback_self_biprod_fst_of_isLimit`,
  `CategoryTheory.isPullback_self_biprod_fst`: self-pushout and self-pullback squares.
- `CategoryTheory.IsWeaklyIdempotentComplete.exists_splitting_of_isSplitMono`,
  `CategoryTheory.IsWeaklyIdempotentComplete.exists_splitting_of_isSplitEpi`,
  `CategoryTheory.IsWeaklyIdempotentComplete.hasKernel`,
  `CategoryTheory.isWeaklyIdempotentComplete_tfae`,
  `CategoryTheory.instIsWeaklyIdempotentCompleteOfHasKernels`,
  `CategoryTheory.instIsWeaklyIdempotentCompleteProd`,
  `CategoryTheory.instIsWeaklyIdempotentCompleteFunctor`: preadditive splitting characterizations
  and permanence of weak idempotent completeness.
- `TauCeti.ExactStructure.isInflation_of_comp_of_isColimit`,
  `TauCeti.ExactStructure.conflation_cokernel_of_isInflation_comp`,
  `TauCeti.ExactStructure.isDeflation_of_comp_of_isLimit`,
  `TauCeti.ExactStructure.conflation_kernel_of_isDeflation_comp`: colimit/limit and
  cokernel/kernel conflation forms of Quillen's obscure axioms.
- `TauCeti.ExactStructure.tfae_isWeaklyIdempotentComplete`: five-way Thomason–Trobaugh
  cancellation criterion.
- `TauCeti.ExactStructure.instNontrivialFGModuleCatRat`, `TauCeti.ExactStructure.evenDimRatVec`,
  `TauCeti.ExactStructure.instIsWeaklyIdempotentCompleteEvenDimRatVec`,
  `TauCeti.ExactStructure.not_isIdempotentComplete_evenDimRatVec`,
  `TauCeti.ExactStructure.notIsoOneDim_of_fin`,
  `TauCeti.ExactStructure.nonUnitDimProj`, `TauCeti.ExactStructure.not_hasKernel_nonUnitDimProj`,
  `TauCeti.ExactStructure.not_split_isDeflation_nonUnitDimProj`: strict three-tier separation
  witnesses inside `FGModuleCat.{0} ℚ`.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits

section SelfPushoutPullback

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- If `q : B ⟶ Q` is a cokernel of `i : A ⟶ B`, then `biprod.inl : B ⟶ B ⊞ Q` and
`biprod.lift (𝟙 B) q : B ⟶ B ⊞ Q` form a pushout square of `i` along `i`. -/
theorem isPushout_self_biprod_inl_of_isColimit {A B Q : C} {i : A ⟶ B} {q : B ⟶ Q}
    {hiq : i ≫ q = 0} (hcolim : IsColimit (CokernelCofork.ofπ q hiq)) :
    IsPushout i i (biprod.inl : B ⟶ B ⊞ Q) (biprod.lift (𝟙 B) q) := by
  have hw : i ≫ (biprod.inl : B ⟶ B ⊞ Q) = i ≫ biprod.lift (𝟙 B) q := by
    apply biprod.hom_ext <;> simp [hiq]
  have hd (s : PushoutCocone i i) := CokernelCofork.IsColimit.desc' hcolim (s.inr - s.inl)
    (by rw [Preadditive.comp_sub, s.condition, sub_self])
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw
    (fun s ↦ biprod.desc s.inl (hd s).1) (fun s ↦ by simp)
    (fun s ↦ by
      have hds : q ≫ (hd s).1 = s.inr - s.inl := (hd s).2
      rw [biprod.lift_desc, Category.id_comp, hds, add_sub_cancel])
    (fun s m hm₁ hm₂ ↦ by
      have : Epi q := epi_of_isColimit_cofork hcolim
      have hds : q ≫ (hd s).1 = s.inr - s.inl := (hd s).2
      have hlift : biprod.lift (𝟙 B) q = biprod.inl + q ≫ biprod.inr := by
        apply biprod.hom_ext <;> simp
      refine biprod.hom_ext' _ _ (by simpa using hm₁) ?_
      rw [biprod.inr_desc, ← cancel_epi q, hds, ← hm₁, ← hm₂, hlift, Preadditive.add_comp,
        add_sub_cancel_left, Category.assoc]))

/-- For `i : A ⟶ B` with a cokernel, `biprod.inl : B ⟶ B ⊞ cokernel i` and
`biprod.lift (𝟙 B) (cokernel.π i)` form a pushout square of `i` along `i`. -/
theorem isPushout_self_biprod_inl {A B : C} (i : A ⟶ B) [HasCokernel i] :
    IsPushout i i (biprod.inl : B ⟶ B ⊞ cokernel i) (biprod.lift (𝟙 B) (cokernel.π i)) :=
  isPushout_self_biprod_inl_of_isColimit (hiq := cokernel.condition i) (cokernelIsCokernel i)

/-- If `k : K ⟶ B` is a kernel of `p : B ⟶ D`, then `biprod.fst : B ⊞ K ⟶ B` and
`biprod.desc (𝟙 B) k : B ⊞ K ⟶ B` form a pullback square of `p` along `p`. -/
theorem isPullback_self_biprod_fst_of_isLimit {K B D : C} {k : K ⟶ B} {p : B ⟶ D}
    {hkp : k ≫ p = 0} (hlim : IsLimit (KernelFork.ofι k hkp)) :
    IsPullback (biprod.fst : B ⊞ K ⟶ B) (biprod.desc (𝟙 B) k) p p := by
  have hw : (biprod.fst : B ⊞ K ⟶ B) ≫ p = biprod.desc (𝟙 B) k ≫ p := by
    apply biprod.hom_ext' <;> simp [hkp]
  have hl (s : PullbackCone p p) := KernelFork.IsLimit.lift' hlim (s.snd - s.fst)
    (by rw [Preadditive.sub_comp, s.condition, sub_self])
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s ↦ biprod.lift s.fst (hl s).1) (fun s ↦ by simp)
    (fun s ↦ by
      have hls : (hl s).1 ≫ k = s.snd - s.fst := (hl s).2
      rw [biprod.lift_desc, Category.comp_id, hls, add_sub_cancel])
    (fun s m hm₁ hm₂ ↦ by
      have : Mono k := mono_of_isLimit_fork hlim
      have hls : (hl s).1 ≫ k = s.snd - s.fst := (hl s).2
      have hdesc : biprod.desc (𝟙 B) k = biprod.fst + biprod.snd ≫ k := by
        apply biprod.hom_ext' <;> simp
      refine biprod.hom_ext _ _ (by simpa using hm₁) ?_
      rw [biprod.lift_snd, ← cancel_mono k, hls, ← hm₁, ← hm₂, hdesc, Preadditive.comp_add,
        add_sub_cancel_left, Category.assoc]))

/-- For `p : B ⟶ D` with a kernel, `biprod.fst : B ⊞ kernel p ⟶ B` and
`biprod.desc (𝟙 B) (kernel.ι p)` form a pullback square of `p` along `p`. -/
theorem isPullback_self_biprod_fst {B D : C} (p : B ⟶ D) [HasKernel p] :
    IsPullback (biprod.fst : B ⊞ kernel p ⟶ B) (biprod.desc (𝟙 B) (kernel.ι p)) p p :=
  isPullback_self_biprod_fst_of_isLimit (hkp := kernel.condition p) (kernelIsKernel p)

end SelfPushoutPullback

section WeakIdempotentCompleteness

universe v v₁ v₂ u u₁ u₂

namespace IsWeaklyIdempotentComplete

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

private theorem splittingOfCokernelAux {Y X : C} (s : Y ⟶ X) (r : X ⟶ Y) (hsr : s ≫ r = 𝟙 Y)
    [HasCokernel s] :
    ∃ ι : cokernel s ⟶ X,
      ι ≫ cokernel.π s = 𝟙 (cokernel s) ∧ cokernel.π s ≫ ι = 𝟙 X - r ≫ s := by
  have hsub : s ≫ (𝟙 X - r ≫ s) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hsr, Category.id_comp, sub_self]
  refine ⟨cokernel.desc s (𝟙 X - r ≫ s) hsub, ?_, cokernel.π_desc s (𝟙 X - r ≫ s) hsub⟩
  rw [← cancel_epi (cokernel.π s), ← Category.assoc, cokernel.π_desc, Preadditive.sub_comp,
    Category.id_comp, Category.assoc, cokernel.condition, comp_zero, sub_zero, Category.comp_id]

private theorem splittingOfKernelAux {X Y : C} (r : X ⟶ Y) (s : Y ⟶ X) (hrs : s ≫ r = 𝟙 Y)
    [HasKernel r] :
    ∃ q : X ⟶ kernel r, kernel.ι r ≫ q = 𝟙 (kernel r) ∧ q ≫ kernel.ι r = 𝟙 X - r ≫ s := by
  have hsub : (𝟙 X - r ≫ s) ≫ r = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hrs, Category.comp_id, sub_self]
  refine ⟨kernel.lift r (𝟙 X - r ≫ s) hsub, ?_, kernel.lift_ι r (𝟙 X - r ≫ s) hsub⟩
  rw [← cancel_mono (kernel.ι r), Category.assoc, kernel.lift_ι, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, kernel.condition, zero_comp, sub_zero, Category.id_comp]

variable [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C]

/-- Every split monomorphism in a weakly idempotent complete preadditive category fits into a split
short complex. -/
theorem exists_splitting_of_isSplitMono {Y X : C} (s : Y ⟶ X) [IsSplitMono s] :
    ∃ (Q : C) (q : X ⟶ Q) (hq : s ≫ q = 0), Nonempty (ShortComplex.mk s q hq).Splitting := by
  obtain ⟨ι, hιπ, hπι⟩ := splittingOfCokernelAux s (retraction s) (IsSplitMono.id s)
  exact ⟨cokernel s, cokernel.π s, cokernel.condition s,
    ⟨{ r := retraction s, s := ι, f_r := IsSplitMono.id s, s_g := hιπ,
       id := by rw [hπι, add_sub_cancel] }⟩⟩

/-- Every split epimorphism in a weakly idempotent complete preadditive category fits into a split
short complex. -/
theorem exists_splitting_of_isSplitEpi {X Y : C} (r : X ⟶ Y) [IsSplitEpi r] :
    ∃ (K : C) (k : K ⟶ X) (hk : k ≫ r = 0), Nonempty (ShortComplex.mk k r hk).Splitting := by
  have hrs : section_ r ≫ r = 𝟙 Y := IsSplitEpi.id r
  have : IsSplitMono (section_ r) := ⟨⟨r, hrs⟩⟩
  obtain ⟨ι, hιπ, hπι⟩ := splittingOfCokernelAux (section_ r) r hrs
  have hιr : ι ≫ r = 0 := by
    rw [← cancel_epi (cokernel.π (section_ r)), ← Category.assoc, hπι, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, hrs, Category.comp_id, sub_self, comp_zero]
  exact ⟨cokernel (section_ r), ι, hιr,
    ⟨{ r := cokernel.π (section_ r), s := section_ r, f_r := hιπ, s_g := hrs,
       id := by rw [hπι, sub_add_cancel] }⟩⟩

/-- Every split epimorphism in a weakly idempotent complete preadditive category admits a kernel. -/
theorem hasKernel {X Y : C} (r : X ⟶ Y) [IsSplitEpi r] : HasKernel r := by
  obtain ⟨K, k, hk, ⟨sp⟩⟩ := exists_splitting_of_isSplitEpi r
  exact ⟨⟨{ cone := KernelFork.ofι k hk
            isLimit := (TauCeti.IsKernelCokernelPair.of_splitting sp).fIsKernel }⟩⟩

end Preadditive

end IsWeaklyIdempotentComplete

/-- Self-dual splitting characterizations of weak idempotent completeness for a preadditive
category `C`: cokernels of split monomorphisms, kernels of split epimorphisms, splittings of split
epimorphisms, and splittings of split monomorphisms are all equivalent. -/
theorem isWeaklyIdempotentComplete_tfae (C : Type u) [Category.{v} C] [Preadditive C] :
    List.TFAE [
      PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C,
      ∀ ⦃X Y : C⦄ (r : X ⟶ Y) [IsSplitEpi r], HasKernel r,
      ∀ ⦃X Y : C⦄ (r : X ⟶ Y) [IsSplitEpi r],
        ∃ (K : C) (k : K ⟶ X) (hk : k ≫ r = 0), Nonempty (ShortComplex.mk k r hk).Splitting,
      ∀ ⦃Y X : C⦄ (s : Y ⟶ X) [IsSplitMono s],
        ∃ (Q : C) (q : X ⟶ Q) (hq : s ≫ q = 0), Nonempty (ShortComplex.mk s q hq).Splitting] := by
  tfae_have 1 → 3 := fun h _ _ r _ ↦
    @IsWeaklyIdempotentComplete.exists_splitting_of_isSplitEpi _ _ _ h _ _ r _
  tfae_have 3 → 2 := fun h _ _ r _ ↦ by
    obtain ⟨K, k, hk, ⟨sp⟩⟩ := h r
    exact ⟨⟨{ cone := KernelFork.ofι k hk
              isLimit := (TauCeti.IsKernelCokernelPair.of_splitting sp).fIsKernel }⟩⟩
  tfae_have 2 → 4 := fun h _ _ s _ ↦ by
    have hsr : s ≫ retraction s = 𝟙 _ := IsSplitMono.id s
    have : IsSplitEpi (retraction s) := ⟨⟨s, hsr⟩⟩
    have : HasKernel (retraction s) := h (retraction s)
    obtain ⟨q, hkq, hqk⟩ := IsWeaklyIdempotentComplete.splittingOfKernelAux (retraction s) s hsr
    have hsq : s ≫ q = 0 := by
      rw [← cancel_mono (kernel.ι (retraction s)), Category.assoc, hqk, Preadditive.comp_sub,
        Category.comp_id, ← Category.assoc, hsr, Category.id_comp, sub_self, zero_comp]
    exact ⟨kernel (retraction s), q, hsq,
      ⟨{ r := retraction s, s := kernel.ι (retraction s), f_r := hsr, s_g := hkq,
         id := by rw [hqk, add_sub_cancel] }⟩⟩
  tfae_have 4 → 1 := fun h ↦ ⟨fun s _ ↦ by
    obtain ⟨Q, q, hq, ⟨sp⟩⟩ := h s
    exact ⟨⟨{ cocone := CokernelCofork.ofπ q hq
              isColimit := (TauCeti.IsKernelCokernelPair.of_splitting sp).gIsCokernel }⟩⟩⟩
  tfae_finish

/-- Every preadditive category with all kernels (hence every abelian category) is weakly
idempotent complete. -/
instance (priority := 100) instIsWeaklyIdempotentCompleteOfHasKernels
    (C : Type u) [Category.{v} C] [Preadditive C] [HasKernels C] :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C :=
  ((isWeaklyIdempotentComplete_tfae C).out 1 2).mpr fun _ _ r _ ↦ (inferInstance : HasKernel r)

/-- The product `C × D` of two weakly idempotent complete categories with zero morphisms is weakly
idempotent complete. -/
instance instIsWeaklyIdempotentCompleteProd {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete D] :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete (C × D) where
  hasCokernel_of_isSplitMono {X Y} i _ := by
    have hir : i ≫ retraction i = 𝟙 X := IsSplitMono.id i
    have : IsSplitMono i.1 := ⟨⟨(retraction i).1, congrArg _root_.Prod.fst hir⟩⟩
    have : IsSplitMono i.2 := ⟨⟨(retraction i).2, congrArg _root_.Prod.snd hir⟩⟩
    let q : Y ⟶ (cokernel i.1, cokernel i.2) := (cokernel.π i.1, cokernel.π i.2)
    have hiq : i ≫ q = 0 := Prod.hom_ext (cokernel.condition i.1) (cokernel.condition i.2)
    have : Epi q := ⟨fun {T} a b hab ↦ Prod.hom_ext
      ((cancel_epi (cokernel.π i.1)).mp (congrArg _root_.Prod.fst hab))
      ((cancel_epi (cokernel.π i.2)).mp (congrArg _root_.Prod.snd hab))⟩
    exact ⟨⟨{ cocone := CokernelCofork.ofπ q hiq
              isColimit := CokernelCofork.IsColimit.ofπ' q hiq fun {T} x hx ↦
                ⟨(cokernel.desc i.1 x.1 (congrArg _root_.Prod.fst hx),
                  cokernel.desc i.2 x.2 (congrArg _root_.Prod.snd hx)),
                  Prod.hom_ext (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)⟩ }⟩⟩

/-- For any category `J` and weakly idempotent complete `C`, `J ⥤ C` is weakly idempotent
complete. -/
instance instIsWeaklyIdempotentCompleteFunctor {J : Type u₁} [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C] [HasZeroMorphisms C]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C] :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete (J ⥤ C) where
  hasCokernel_of_isSplitMono {F G} i _ := by
    let r := retraction i
    have hir : i ≫ r = 𝟙 F := IsSplitMono.id i
    have hobj : ∀ j : J, HasColimit ((parallelPair i 0).flip.obj j) := fun j ↦ by
      have : IsSplitMono (i.app j) := ⟨⟨r.app j, by simpa using congrArg (fun η ↦ η.app j) hir⟩⟩
      let hIso : (parallelPair i 0).flip.obj j ≅ parallelPair (i.app j) 0 :=
        parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      exact hasColimit_of_iso hIso
    exact functorCategoryHasColimit (parallelPair i 0)

end WeakIdempotentCompleteness

end CategoryTheory

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits ZeroObject
open PaperLib.CategoryTheory.Exact.ExactStructure

section ObscureAndCancellation

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Left cancellation of inflations under an explicit cokernel colimit witness. -/
theorem isInflation_of_comp_of_isColimit (E : ExactStructure C)
    {A B D Q : C} {i : A ⟶ B} {j : B ⟶ D} {q : B ⟶ Q} {hiq : i ≫ q = 0}
    (hij : E.IsInflation (i ≫ j)) (hcolim : IsColimit (CokernelCofork.ofπ q hiq)) :
    E.IsInflation i :=
  E.isInflation_f
    (conflation_of_isColimit_of_isInflation_comp E (S := ShortComplex.mk i q hiq) hcolim hij)

/-- If `i : A ⟶ B` has a cokernel and `i ≫ j` is an `E`-inflation, `A ⟶ B ⟶ cokernel i` is an
`E`-conflation. -/
theorem conflation_cokernel_of_isInflation_comp (E : ExactStructure C)
    {A B D : C} {i : A ⟶ B} {j : B ⟶ D} [HasCokernel i] (hij : E.IsInflation (i ≫ j)) :
    E.Conflation (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)) :=
  conflation_of_isColimit_of_isInflation_comp E (cokernelIsCokernel i) hij

/-- Right cancellation of deflations under an explicit kernel limit witness. -/
theorem isDeflation_of_comp_of_isLimit (E : ExactStructure C)
    {K A B D : C} {k : K ⟶ B} {p : A ⟶ B} {q : B ⟶ D} {hkq : k ≫ q = 0}
    (hpq : E.IsDeflation (p ≫ q)) (hlim : IsLimit (KernelFork.ofι k hkq)) :
    E.IsDeflation q :=
  E.isDeflation_g
    (conflation_of_isLimit_of_isDeflation_comp E (S := ShortComplex.mk k q hkq) hlim hpq)

/-- If `q : B ⟶ D` has a kernel and `p ≫ q` is an `E`-deflation, `kernel q ⟶ B ⟶ D` is an
`E`-conflation. -/
theorem conflation_kernel_of_isDeflation_comp (E : ExactStructure C)
    {A B D : C} {p : A ⟶ B} {q : B ⟶ D} [HasKernel q] (hpq : E.IsDeflation (p ≫ q)) :
    E.Conflation (ShortComplex.mk (kernel.ι q) q (kernel.condition q)) :=
  conflation_of_isLimit_of_isDeflation_comp E (kernelIsKernel q) hpq

/-- **Thomason–Trobaugh Cancellation Criterion**: for any Quillen exact structure `E` on `C`,
weak idempotent completeness of `C`, left cancellation of `E`-inflations, `E`-inflation of all
split monomorphisms, right cancellation of `E`-deflations, and `E`-deflation of all split
epimorphisms are equivalent. -/
theorem tfae_isWeaklyIdempotentComplete (E : ExactStructure C) :
    List.TFAE [
      PaperLib.CategoryTheory.IsWeaklyIdempotentComplete C,
      ∀ ⦃A B D : C⦄ (i : A ⟶ B) (j : B ⟶ D), E.IsInflation (i ≫ j) → E.IsInflation i,
      ∀ ⦃A B : C⦄ (s : A ⟶ B) [IsSplitMono s], E.IsInflation s,
      ∀ ⦃A B D : C⦄ (p : A ⟶ B) (q : B ⟶ D), E.IsDeflation (p ≫ q) → E.IsDeflation q,
      ∀ ⦃A B : C⦄ (r : A ⟶ B) [IsSplitEpi r], E.IsDeflation r] := by
  tfae_have 1 → 2 := fun h _ _ _ _ _ hij ↦
    @isInflation_of_comp _ _ _ _ _ h E _ _ _ _ _ hij
  tfae_have 2 → 3 := fun h A _ s _ ↦ h s (retraction s)
    (by change E.inflations (s ≫ retraction s); rw [IsSplitMono.id]; exact E.isInflation_id A)
  tfae_have 3 → 1 := fun h ↦ ⟨fun s _ ↦ by
    obtain ⟨Q, q, hq, hS⟩ := (ConflationClass.isInflation_iff E.toConflationClass s).mp (h s)
    exact ⟨⟨{ cocone := CokernelCofork.ofπ q hq
              isColimit := (E.isKernelCokernelPair _ hS).gIsCokernel }⟩⟩⟩
  tfae_have 1 → 4 := fun h _ _ _ _ _ hpq ↦
    @isDeflation_of_comp _ _ _ _ _ h E _ _ _ _ _ hpq
  tfae_have 4 → 5 := fun h _ B r _ ↦ h (section_ r) r
    (by change E.deflations (section_ r ≫ r); rw [IsSplitEpi.id]; exact E.isDeflation_id B)
  tfae_have 5 → 1 := fun h ↦
    ((isWeaklyIdempotentComplete_tfae C).out 1 2).mpr fun _ _ r (_ : IsSplitEpi r) ↦ by
      obtain ⟨K, k, hk, hS⟩ := (ConflationClass.isDeflation_iff E.toConflationClass r).mp (h r)
      exact ⟨⟨{ cone := KernelFork.ofι k hk
                isLimit := (E.isKernelCokernelPair _ hS).fIsKernel }⟩⟩
  tfae_finish

end ObscureAndCancellation

section SeparationWitnesses

private theorem finrank_fgModuleCat_biprod (X Y : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (X ⊞ Y : FGModuleCat.{0} ℚ) = Module.finrank ℚ X + Module.finrank ℚ Y := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have : PreservesBinaryBiproduct X Y F := preservesBinaryBiproduct_of_preservesBinaryProduct F
  exact (LinearEquiv.finrank_eq
    (F.mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd X.obj Y.obj).toLinearEquiv).trans
    Module.finrank_prod

private theorem fgModuleCat_fin_ne {m n : ℕ} (hmn : m ≠ n) :
    FGModuleCat.of ℚ (Fin m → ℚ) ≠ FGModuleCat.of ℚ (Fin n → ℚ) := fun h ↦
  hmn <| by simpa using LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv (eqToIso h))

/-- `FGModuleCat.{0} ℚ` is `[Nontrivial]`, `IsIdempotentComplete`, and
`IsWeaklyIdempotentComplete`. -/
scoped instance instNontrivialFGModuleCatRat : Nontrivial (FGModuleCat.{0} ℚ) :=
  ⟨⟨FGModuleCat.of ℚ (Fin 0 → ℚ), FGModuleCat.of ℚ (Fin 1 → ℚ), fgModuleCat_fin_ne (by decide)⟩⟩

/-- Even-dimensional `ℚ`-vector spaces in `FGModuleCat.{0} ℚ`. -/
def evenDimRatVec : ObjectProperty (FGModuleCat.{0} ℚ) :=
  fun V ↦ ∃ n : ℕ, Nonempty (V ≅ FGModuleCat.of ℚ (Fin (2 * n) → ℚ))

/-- Characterization of membership in `evenDimRatVec`. -/
@[grind =]
theorem evenDimRatVec_iff (V : FGModuleCat.{0} ℚ) :
    evenDimRatVec V ↔ ∃ n : ℕ, Nonempty (V ≅ FGModuleCat.of ℚ (Fin (2 * n) → ℚ)) := Iff.rfl

private theorem evenDimRatVec_iff_even_finrank (V : FGModuleCat.{0} ℚ) :
    evenDimRatVec V ↔ Even (Module.finrank ℚ V) := by
  refine ⟨fun ⟨n, ⟨e⟩⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · have hdim := LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv e)
    simp only [FGModuleCat.of_carrier, Module.finrank_fin_fun] at hdim; exact ⟨n, by omega⟩
  · have h2n : Module.finrank ℚ V = 2 * n := by omega
    exact ⟨n, ⟨((Module.finBasis ℚ V).equivFun.trans
      (LinearEquiv.funCongrLeft ℚ ℚ (finCongr h2n.symm))).toFGModuleCatIso⟩⟩

/-- `evenDimRatVec` is closed under isomorphism. -/
scoped instance instIsClosedUnderIsomorphismsEvenDimRatVec :
    evenDimRatVec.IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨e.symm ≪≫ f⟩⟩

/-- `evenDimRatVec` contains a zero object. -/
scoped instance instContainsZeroEvenDimRatVec : evenDimRatVec.ContainsZero where
  exists_zero := ⟨FGModuleCat.of ℚ (Fin (2 * 0) → ℚ),
    (IsZero.iff_id_eq_zero _).mpr (by ext x i; exact Fin.elim0 i), 0, ⟨Iso.refl _⟩⟩

/-- `evenDimRatVec` is closed under binary products and binary biproducts. -/
scoped instance instIsClosedUnderBinaryProductsEvenDimRatVec :
    evenDimRatVec.IsClosedUnderBinaryProducts :=
  evenDimRatVec.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦ by
    rw [evenDimRatVec_iff_even_finrank] at hX hY ⊢
    rw [finrank_fgModuleCat_biprod]; exact hX.add hY

/-- `evenDimRatVec.FullSubcategory` is `[Nontrivial]`. -/
scoped instance instNontrivialEvenDimRatVecFullSubcategory :
    Nontrivial evenDimRatVec.FullSubcategory :=
  ⟨⟨⟨FGModuleCat.of ℚ (Fin (2 * 0) → ℚ), 0, ⟨Iso.refl _⟩⟩,
    ⟨FGModuleCat.of ℚ (Fin (2 * 1) → ℚ), 1, ⟨Iso.refl _⟩⟩,
    fun h ↦ fgModuleCat_fin_ne (by decide) (congrArg ObjectProperty.FullSubcategory.obj h)⟩⟩

/-- `evenDimRatVec.FullSubcategory` is weakly idempotent complete. -/
scoped instance instIsWeaklyIdempotentCompleteEvenDimRatVec :
    PaperLib.CategoryTheory.IsWeaklyIdempotentComplete evenDimRatVec.FullSubcategory where
  hasCokernel_of_isSplitMono {U W} s _ := by
    have : IsSplitMono s.hom :=
      ⟨⟨(retraction s).hom, congrArg InducedCategory.Hom.hom (IsSplitMono.id s)⟩⟩
    obtain ⟨Q_amb, q_amb, hq_amb, ⟨sp_amb⟩⟩ :=
      CategoryTheory.IsWeaklyIdempotentComplete.exists_splitting_of_isSplitMono s.hom
    have hQ_cok := (IsKernelCokernelPair.of_splitting sp_amb).gIsCokernel
    have hdim_sum : Module.finrank ℚ W.obj =
        Module.finrank ℚ U.obj + Module.finrank ℚ Q_amb :=
      (LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv sp_amb.isoBinaryBiproduct)).trans
        (finrank_fgModuleCat_biprod U.obj Q_amb)
    rcases (evenDimRatVec_iff_even_finrank W.obj).mp W.property with ⟨m, hm⟩
    rcases (evenDimRatVec_iff_even_finrank U.obj).mp U.property with ⟨n, hn⟩
    let q : W ⟶ ⟨Q_amb, (evenDimRatVec_iff_even_finrank Q_amb).mpr ⟨m - n, by omega⟩⟩ :=
      ObjectProperty.homMk q_amb
    have hsq : s ≫ q = 0 := ObjectProperty.hom_ext _ hq_amb
    have : Epi q_amb := epi_of_isColimit_cofork hQ_cok
    have : Epi q := ⟨fun {T} a b hab ↦ ObjectProperty.hom_ext _
      ((cancel_epi q_amb).mp (congrArg InducedCategory.Hom.hom hab))⟩
    exact ⟨⟨{ cocone := CokernelCofork.ofπ q hsq
              isColimit := CokernelCofork.IsColimit.ofπ' q hsq fun {T} x hx ↦
                ⟨ObjectProperty.homMk
                  (CokernelCofork.IsColimit.desc' hQ_cok x.hom
                    (congrArg InducedCategory.Hom.hom hx)).1,
                  ObjectProperty.hom_ext _
                    (CokernelCofork.IsColimit.desc' hQ_cok x.hom _).2⟩ }⟩⟩

/-- `evenDimRatVec.FullSubcategory` is *not* idempotent complete: the rank-`1` projector
`(x, y) ↦ (x, 0)` on `ℚ²` has no even-dimensional splitting summand. -/
theorem not_isIdempotentComplete_evenDimRatVec :
    ¬ IsIdempotentComplete evenDimRatVec.FullSubcategory := fun hIC ↦ by
  let V2 : evenDimRatVec.FullSubcategory := ⟨FGModuleCat.of ℚ (Fin (2 * 1) → ℚ), 1, ⟨Iso.refl _⟩⟩
  let projLin : (Fin (2 * 1) → ℚ) →ₗ[ℚ] (Fin (2 * 1) → ℚ) :=
    { toFun := fun v i ↦ if i = 0 then v 0 else 0
      map_add' := fun u v ↦ by ext i; by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun c v ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] }
  let e : V2 ⟶ V2 := ObjectProperty.homMk (FGModuleCat.ofHom projLin)
  have hidem : e ≫ e = e := ObjectProperty.hom_ext _ <| FGModuleCat.hom_ext <| by
    ext v i; change projLin (projLin _) i = projLin _ i; by_cases hi : i = 0 <;> simp [projLin, hi]
  obtain ⟨A, iA, pA, h₁, h₂⟩ := @IsIdempotentComplete.idempotents_split _ _ hIC V2 e hidem
  have hA_even := (evenDimRatVec_iff_even_finrank A.obj).mp A.property
  let iL : A.obj →ₗ[ℚ] (Fin (2 * 1) → ℚ) := iA.hom.hom.hom
  let pL : (Fin (2 * 1) → ℚ) →ₗ[ℚ] A.obj := pA.hom.hom.hom
  have hpLiL : iL.comp pL = projLin := congrArg (fun f : V2 ⟶ V2 ↦ f.hom.hom.hom) h₂
  have hiLpL : pL.comp iL = LinearMap.id := congrArg (fun f : A ⟶ A ↦ f.hom.hom.hom) h₁
  have hinj : Function.Injective iL :=
    Function.LeftInverse.injective (fun x ↦ LinearMap.congr_fun hiLpL x)
  have hrange : LinearMap.range iL = LinearMap.range projLin := le_antisymm
    (by rintro _ ⟨a, rfl⟩; exact ⟨iL a, (LinearMap.congr_fun hpLiL (iL a)).symm.trans
          (congrArg iL (LinearMap.congr_fun hiLpL a))⟩)
    (by rintro _ ⟨v, rfl⟩; exact ⟨pL v, LinearMap.congr_fun hpLiL v⟩)
  have hdimA : Module.finrank ℚ A.obj = Module.finrank ℚ (LinearMap.range projLin) := by
    rw [← hrange]; exact (LinearEquiv.ofInjective iL hinj).finrank_eq
  let toRange : ℚ →ₗ[ℚ] LinearMap.range projLin :=
    { toFun := fun q ↦ ⟨projLin (fun _ ↦ q), ⟨fun _ ↦ q, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (by ext i; by_cases hi : i = 0 <;> simp [projLin, hi])
      map_smul' := fun c a ↦ Subtype.ext (by
        ext i; change projLin (fun _ ↦ c * a) i = c * projLin (fun _ ↦ a) i
        by_cases hi : i = 0 <;> simp [projLin, hi]) }
  let eqv1 : ℚ ≃ₗ[ℚ] LinearMap.range projLin :=
    LinearEquiv.ofBijective toRange
      ⟨fun a b hab ↦ by simpa [toRange, projLin] using congr_fun (congrArg Subtype.val hab) 0,
       fun ⟨w, v, hv⟩ ↦ ⟨v 0, Subtype.ext (by
        ext i; change projLin (fun _ ↦ v 0) i = w i
        rw [← hv]; by_cases hi : i = 0 <;> simp [projLin, hi])⟩⟩
  rw [hdimA, ← eqv1.finrank_eq, Module.finrank_self] at hA_even
  rcases hA_even with ⟨k, hk⟩; omega

/-- For any `n ≠ 1`, `Fin n → ℚ` lies in `notIsoOneDim`. -/
theorem notIsoOneDim_of_fin {n : ℕ} (hn : n ≠ 1) :
    notIsoOneDim (FGModuleCat.of ℚ (Fin n → ℚ)) :=
  (notIsoOneDim_iff_finrank_ne_one _).mpr (by simpa using hn)

/-- Coordinate projection `ℚ³ ⟶ ℚ²`, `(x, y, z) ↦ (x, y)`, in `notIsoOneDim.FullSubcategory`. -/
noncomputable def nonUnitDimProj :
    (⟨FGModuleCat.of ℚ (Fin 3 → ℚ), notIsoOneDim_of_fin (by decide)⟩ :
      notIsoOneDim.FullSubcategory) ⟶
    ⟨FGModuleCat.of ℚ (Fin 2 → ℚ), notIsoOneDim_of_fin (by decide)⟩ :=
  ObjectProperty.homMk (FGModuleCat.ofHom
    { toFun := fun (v : Fin 3 → ℚ) (i : Fin 2) ↦ v (Fin.castLE (by decide) i)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })

/-- Definitional unfolding of `nonUnitDimProj`. -/
theorem nonUnitDimProj_def :
    nonUnitDimProj = ObjectProperty.homMk (FGModuleCat.ofHom
      { toFun := fun (v : Fin 3 → ℚ) (i : Fin 2) ↦ v (Fin.castLE (by decide) i)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }) := rfl

/-- `nonUnitDimProj : ℚ³ ⟶ ℚ²` is a split epimorphism in `notIsoOneDim.FullSubcategory`. -/
scoped instance instIsSplitEpiNonUnitDimProj : IsSplitEpi nonUnitDimProj := by
  refine ⟨⟨ObjectProperty.homMk (FGModuleCat.ofHom
    { toFun := fun w j ↦ if j = 0 then w 0 else if j = 1 then w 1 else 0
      map_add' := fun u v ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun c u ↦ by ext j; fin_cases j <;> simp }), ?_⟩⟩
  apply ObjectProperty.hom_ext; apply FGModuleCat.hom_ext; ext w i; fin_cases i <;> rfl

/-- `nonUnitDimProj : ℚ³ ⟶ ℚ²` admits *no* kernel in `notIsoOneDim.FullSubcategory`. -/
theorem not_hasKernel_nonUnitDimProj : ¬ HasKernel nonUnitDimProj := fun hker ↦ by
  let V3 : notIsoOneDim.FullSubcategory :=
    ⟨FGModuleCat.of ℚ (Fin 3 → ℚ), notIsoOneDim_of_fin (by decide)⟩
  let V2 : notIsoOneDim.FullSubcategory :=
    ⟨FGModuleCat.of ℚ (Fin 2 → ℚ), notIsoOneDim_of_fin (by decide)⟩
  let K : notIsoOneDim.FullSubcategory := kernel nonUnitDimProj
  let k : K ⟶ V3 := kernel.ι nonUnitDimProj
  let tLin : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun w j ↦ if j = 2 then w 0 else 0
      map_add' := fun u v ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun c u ↦ by ext j; fin_cases j <;> simp }
  let t : V2 ⟶ V3 := ObjectProperty.homMk (FGModuleCat.ofHom tLin)
  have ht_zero : t ≫ nonUnitDimProj = 0 := by
    apply ObjectProperty.hom_ext; apply FGModuleCat.hom_ext; ext w i; fin_cases i <;> rfl
  have hlk : kernel.lift nonUnitDimProj t ht_zero ≫ k = t := kernel.lift_ι nonUnitDimProj t ht_zero
  have hK_ne0 : Module.finrank ℚ K.obj ≠ 0 := fun h0 ↦ by
    have hl0 : kernel.lift nonUnitDimProj t ht_zero = 0 := ObjectProperty.hom_ext _ <|
      FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ (Module.finrank_zero_iff.mp h0).elim _ _
    have ht0 : t = 0 := by rw [← hlk, hl0, zero_comp]
    have hval : tLin (fun _ ↦ 1) 2 = 0 :=
      congr_fun (congrArg (fun f : V2 ⟶ V3 ↦ f.hom.hom.hom (fun _ ↦ 1)) ht0) 2
    simp [tLin] at hval
  have hK_ne1 := (notIsoOneDim_iff_finrank_ne_one K.obj).mp K.property
  let kL : K.obj →ₗ[ℚ] (Fin 3 → ℚ) := k.hom.hom.hom
  have hkL_proj : nonUnitDimProj.hom.hom.hom.comp kL = 0 :=
    congrArg (fun f : K ⟶ V2 ↦ f.hom.hom.hom) (kernel.condition nonUnitDimProj)
  obtain ⟨v₀, hv₀_ne, hkLv₀⟩ : ∃ v₀ : K.obj, v₀ ≠ 0 ∧ kL v₀ = 0 := by
    by_contra! htriv
    have hinj_ev : Function.Injective ((LinearMap.proj (R := ℚ) (2 : Fin 3)).comp kL) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; by_contra hx0
      refine htriv x hx0 (funext fun j ↦ ?_)
      have h01 := LinearMap.congr_fun hkL_proj x
      fin_cases j
      · exact congr_fun h01 0
      · exact congr_fun h01 1
      · exact hx
    have hle1 := LinearMap.finrank_le_finrank_of_injective hinj_ev
    rw [Module.finrank_self] at hle1; omega
  let gLin : (Fin 2 → ℚ) →ₗ[ℚ] K.obj :=
    { toFun := fun w ↦ w 0 • v₀, map_add' := fun u w ↦ add_smul (u 0) (w 0) v₀
      map_smul' := fun c w ↦ by simp [mul_smul] }
  have hgk : (ObjectProperty.homMk (FGModuleCat.ofHom gLin) : V2 ⟶ K) ≫ k = 0 ≫ k := by
    rw [zero_comp]; refine ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun w ↦ ?_))
    change kL (w 0 • v₀) = 0; rw [map_smul, hkLv₀, smul_zero]
  have hval : gLin (fun _ ↦ 1) = 0 :=
    congrArg (fun f : V2 ⟶ K ↦ f.hom.hom.hom (fun _ ↦ 1)) ((cancel_mono k).mp hgk)
  exact hv₀_ne (by simpa [gLin] using hval)

/-- In `(notIsoOneDim.FullSubcategory, ExactStructure.split _)`, `nonUnitDimProj : ℚ³ ⟶ ℚ²` is
a split epimorphism that is *not* a split deflation. -/
theorem not_split_isDeflation_nonUnitDimProj :
    ¬ (ExactStructure.split notIsoOneDim.FullSubcategory).IsDeflation nonUnitDimProj :=
  fun hdef ↦ not_hasKernel_nonUnitDimProj <| by
    obtain ⟨X, i, zero, hS⟩ :=
      (ConflationClass.isDeflation_iff
        (ExactStructure.split notIsoOneDim.FullSubcategory).toConflationClass _).mp hdef
    obtain ⟨sp⟩ := (split_conflation _).mp hS
    exact ⟨⟨{ cone := KernelFork.ofι i zero
              isLimit := (IsKernelCokernelPair.of_splitting sp).fIsKernel }⟩⟩

end SeparationWitnesses

end TauCeti.ExactStructure
