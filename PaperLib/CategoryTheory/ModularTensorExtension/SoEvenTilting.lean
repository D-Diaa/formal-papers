/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenNegligible

/-!
# Tilting Spherical Ribbon Subcategory `SoEvenTilting`

This module completes the closure of `isTiltingObj` under tensor products (via
`exists_alcoveFamily_gen`, `pieriSplit_vec`, and `pieriSplit_spin`) and right duals (via
`vecRep_rightDual_iso` and `spinRep_rightDual_iso`), and equips `SoEvenTilting r k hr hk`
with its full `ℂ`-linear finite-biproduct monoidal, braided, rigid, pivotal, balanced,
ribbon, and spherical category structure.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CategoryTheory

open MonoidalCategory BraidedCategory Limits
open scoped MonoidalCategory ZeroObject

/-! ### Section 6: Pieri Splitting, Tensor Products, and Right Duals -/

private lemma isSoEvenAlcove_of_dominant {r k : ℕ} (hr : 4 ≤ r)
    {ν : SoEvenWt r} (hν : soEvenDominant r ν)
    (hbd : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ)) :
    IsSoEvenAlcove r k ν.1 := by
  obtain ⟨hord, hnn⟩ := dominant_coords_ordered hr hν
  refine ⟨ν.2, fun a ↦ ?_, hord, fun _ ↦ hbd⟩
  have h0_nn : 0 ≤ ν.1 ⟨0, by omega⟩ := hnn ⟨0, by omega⟩ (by dsimp; omega)
  have h1_nn : 0 ≤ ν.1 ⟨1, by omega⟩ := hnn ⟨1, by omega⟩ (by dsimp; omega)
  by_cases ha : a.1 = 0
  · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha
    rw [haeq, abs_of_nonneg h0_nn]; omega
  · have hlt : (⟨0, by omega⟩ : Fin r) < a := by change 0 < a.1; omega
    exact le_trans (hord ⟨0, by omega⟩ a hlt) (by omega)

private lemma wordFamily_tilting_of_bound {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    {L : List (MinusculeRep r)} {ν : SoEvenWt r} {hν : soEvenDominant r ν}
    (F : WordIdemFamily hr (Set.Ioc 0 (1 / (soEvenModulus r k : ℝ))) L ν hν)
    (hbd : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2) :
    isTiltingObj r k hr hk (wordFamilyRibbonMod hr F) := by
  have hpar := ν.2 ⟨0, by omega⟩ ⟨1, by omega⟩
  by_cases hwall : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ = 2 * (k : ℤ) + 2
  · exact isTiltingObj_negligible (IsNegligibleObj.wallFamily hr hk F hwall)
  · have hle : ν.1 ⟨0, by omega⟩ + ν.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) := by omega
    let u : soEvenAlcove r k := ⟨ν.1, isSoEvenAlcove_of_dominant hr hν hle⟩
    have hu_eq : soEvenAlcoveToWt u = ν := Subtype.ext rfl
    let Fu := (alcoveFamily r k hr hk u).congrWt hν hu_eq
    obtain ⟨e⟩ := WordIdemFamily.nonempty_iso_at_modulus hr hk Fu F hbd
    have hobj : Fu.toMod (soEvenModulus_inv_mem hr) (qDiff_soEvenModulus_inv_ne_zero hr) =
        (alcoveRibbonMod r k hr hk u).obj := rfl
    have e' : alcoveRibbonMod r k hr hk u ≅ wordFamilyRibbonMod hr F :=
      ribbonIsoMk (eqToIso hobj.symm ≪≫ e)
    exact isTiltingObj_of_iso (isTiltingObj_alcove hr hk u) e'

private lemma toWordMap_zero_eq {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)} :
    toWordMap (0 : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂) = 0 := by
  apply LinearMap.ext; intro x
  rw [toWordMap_apply, LinearMap.zero_apply]
  change (tensorWordEquiv hr t ht L₂) (0 : (tensorWordMod hr t ht L₂).carrier) = 0
  exact map_zero _

private lemma toWordMap_id_eq {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)} :
    toWordMap (𝟙 (tensorWordMod hr t ht L)) = LinearMap.id := by
  apply LinearMap.ext; intro x
  rw [toWordMap_apply, LinearMap.id_apply]
  exact (tensorWordEquiv hr t ht L).apply_symm_apply x

private lemma toWordMap_sum_eq {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)} {ι : Type*} (s : Finset ι)
    (g : ι → (tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂)) :
    toWordMap (∑ j ∈ s, g j) = ∑ j ∈ s, toWordMap (g j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, toWordMap_zero_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, toWordMap_add, ih]

private noncomputable def biproductTensorLeftIso {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    {J : Type} [Finite J] (X : C) (F : J → C) :
    X ⊗ (⨁ F) ≅ ⨁ fun j ↦ X ⊗ F j :=
  { hom := biproduct.lift fun j ↦ X ◁ biproduct.π F j
    inv := biproduct.desc fun j ↦ X ◁ biproduct.ι F j
    hom_inv_id := by
      classical
      have : Fintype J := Fintype.ofFinite J
      rw [biproduct.lift_desc]
      calc ∑ j : J, (X ◁ biproduct.π F j) ≫ (X ◁ biproduct.ι F j)
          = ∑ j : J, X ◁ (biproduct.π F j ≫ biproduct.ι F j) := by
            refine Finset.sum_congr rfl fun j _ ↦ (MonoidalCategory.whiskerLeft_comp _ _ _).symm
        _ = X ◁ (∑ j : J, biproduct.π F j ≫ biproduct.ι F j) := by
            induction (Finset.univ : Finset J) using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha,
                MonoidalPreadditive.whiskerLeft_add, ih]
        _ = 𝟙 (X ⊗ ⨁ F) := by rw [biproduct.total, MonoidalCategory.whiskerLeft_id]
    inv_hom_id := by
      classical
      apply biproduct.hom_ext'; intro i
      apply biproduct.hom_ext; intro j
      simp only [Category.assoc, Category.comp_id,
        biproduct.lift_π, biproduct.ι_desc_assoc, ← MonoidalCategory.whiskerLeft_comp,
        biproduct.ι_π]
      split_ifs with h
      · subst h; simp
      · simp }

private noncomputable def biprodTensorLeftIso {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasBinaryBiproducts C]
    (X A B : C) : X ⊗ (A ⊞ B) ≅ (X ⊗ A) ⊞ (X ⊗ B) :=
  { hom := biprod.lift (X ◁ biprod.fst) (X ◁ biprod.snd)
    inv := biprod.desc (X ◁ biprod.inl) (X ◁ biprod.inr)
    hom_inv_id := by
      rw [biprod.lift_desc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalPreadditive.whiskerLeft_add,
        biprod.total, MonoidalCategory.whiskerLeft_id]
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [← MonoidalCategory.whiskerLeft_comp] }

private noncomputable def biproductTensorRightIso {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [HasFiniteBiproducts C]
    {J : Type} [Finite J] (F : J → C) (Y : C) :
    (⨁ F) ⊗ Y ≅ ⨁ fun j ↦ F j ⊗ Y :=
  β_ (⨁ F) Y ≪≫ biproductTensorLeftIso Y F ≪≫ biproduct.mapIso fun j ↦ β_ Y (F j)

private noncomputable def biprodTensorRightIso {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [HasBinaryBiproducts C]
    (A B Y : C) : (A ⊞ B) ⊗ Y ≅ (A ⊗ Y) ⊞ (B ⊗ Y) :=
  β_ (A ⊞ B) Y ≪≫ biprodTensorLeftIso Y A B ≪≫ biprod.mapIso (β_ Y A) (β_ Y B)

private lemma isTiltingObj_vec_tensor_alcove {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (v : soEvenAlcove r k) :
    isTiltingObj r k hr hk (vecRibbonMod r k hr ⊗ alcoveRibbonMod r k hr hk v) := by
  have hr2 : 2 ≤ r := by omega
  let t := 1 / (soEvenModulus r k : ℝ)
  let htS := soEvenModulus_inv_mem (k := k) hr
  let ht := qDiff_soEvenModulus_inv_ne_zero (k := k) hr
  let V := vecRep r hr2
  let F := alcoveFamily r k hr hk v
  let L := alcoveWord r k hr hk v
  obtain ⟨fam, horth, hsum⟩ := pieriSplit_vec hr hk v F
  let S := pieriSet r (soEvenAlcoveToWt v) V
  let J := { ν : SoEvenWt r // ν ∈ S }
  let obj : J → SoEvenRibbonAt r k hr := fun j ↦ wordFamilyRibbonMod hr (fam j.1 j.2)
  let Vmod := V.toSoEvenMod hr2 t ht
  let W := Vmod ⊗ tensorWordMod hr2 t ht L
  let fincl : ∀ j : J, (obj j).obj ⟶ W := fun j ↦ (fam j.1 j.2).incl htS ht
  let fretr : ∀ j : J, W ⟶ (obj j).obj := fun j ↦ (fam j.1 j.2).retr htS ht
  let fend : J → (W ⟶ W) := fun j ↦ (fam j.1 j.2).toEndHom htS ht
  have hf_ri : ∀ j : J, fretr j ≫ fincl j = fend j :=
    fun j ↦ WordIdemFamily.retr_comp_incl (fam j.1 j.2) htS ht
  have hf_ir : ∀ j : J, fincl j ≫ fretr j = 𝟙 (obj j).obj :=
    fun j ↦ WordIdemFamily.incl_comp_retr (fam j.1 j.2) htS ht
  have hsum_hom : ∑ j : J, fend j = 𝟙 Vmod ⊗ₘ F.toEndHom htS ht := by
    change ∑ j : J, (fam j.1 j.2).toEndHom htS ht =
      (𝟙 (V.toSoEvenMod hr2 t ht) ⊗ₘ F.toEndHom htS ht :
        tensorWordMod hr2 t ht (V :: L) ⟶ tensorWordMod hr2 t ht (V :: L))
    apply toWordMap_injective
    rw [toWordMap_sum_eq, toWordMap_id_tensorHom V (F.toEndHom htS ht),
      WordIdemFamily.toWordMap_toEndHom]
    have hsum' := hsum t htS
    rw [← hsum']
    exact (Finset.sum_congr rfl fun j _ ↦
      WordIdemFamily.toWordMap_toEndHom (fam j.1 j.2) htS ht).trans
      (Finset.sum_coe_sort_eq_attach S fun ν ↦ (fam ν.1 ν.2).proj t)
  have horth_hom : ∀ i j : J, i ≠ j → fend i ≫ fend j = 0 := by
    intro i j hij
    change (fam i.1 i.2).toEndHom htS ht ≫ (fam j.1 j.2).toEndHom htS ht = 0
    apply toWordMap_injective
    rw [toWordMap_comp, WordIdemFamily.toWordMap_toEndHom, WordIdemFamily.toWordMap_toEndHom,
      toWordMap_zero_eq]
    exact horth t htS j.1 j.2 i.1 i.2 (fun h ↦ hij (Subtype.ext h.symm))
  let VA := Vmod ⊗ F.toMod htS ht
  let pF : W ⟶ VA := 𝟙 Vmod ⊗ₘ F.retr htS ht
  let iF : VA ⟶ W := 𝟙 Vmod ⊗ₘ F.incl htS ht
  let inclJ : ∀ j : J, (obj j).obj ⟶ VA := fun j ↦ fincl j ≫ pF
  let retrJ : ∀ j : J, VA ⟶ (obj j).obj := fun j ↦ iF ≫ fretr j
  have hmid : pF ≫ iF = 𝟙 Vmod ⊗ₘ F.toEndHom htS ht := by
    dsimp only [pF, iF]
    rw [tensorHom_comp_tensorHom, Category.id_comp, WordIdemFamily.retr_comp_incl]
  have hcomp_diag : ∀ i : J, inclJ i ≫ retrJ i = 𝟙 (obj i).obj := by
    intro i
    dsimp only [inclJ, retrJ]
    rw [Category.assoc, ← Category.assoc pF, hmid, ← hsum_hom,
      Preadditive.sum_comp, Preadditive.comp_sum]
    have hterm : ∀ ξ : J, fincl i ≫ fend ξ ≫ fretr i =
        if ξ = i then 𝟙 (obj i).obj else 0 := fun ξ ↦ by
      by_cases hξi : ξ = i
      · subst hξi
        simp only [↓reduceIte]
        rw [← hf_ri ξ, ← Category.assoc, ← Category.assoc, hf_ir ξ, Category.id_comp, hf_ir ξ]
      · simp only [hξi, ↓reduceIte]
        have hin : fincl i = fincl i ≫ fend i := by
          rw [← hf_ri i, ← Category.assoc, hf_ir i, Category.id_comp]
        rw [hin, Category.assoc, ← Category.assoc (fend i),
          horth_hom i ξ (Ne.symm hξi), zero_comp, comp_zero]
    rw [Finset.sum_congr rfl fun ξ _ ↦ hterm ξ, Finset.sum_eq_single i]
    · simp
    · intro ξ _ hξi; simp only [hξi, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hcomp_off : ∀ i j : J, i ≠ j → inclJ i ≫ retrJ j = 0 := by
    intro i j hij
    dsimp only [inclJ, retrJ]
    rw [Category.assoc, ← Category.assoc pF, hmid, ← hsum_hom,
      Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun ξ _ ↦ ?_
    by_cases hξi : ξ = i
    · subst hξi
      have hre : fretr j = fend j ≫ fretr j := by
        rw [← hf_ri j, Category.assoc, hf_ir j, Category.comp_id]
      rw [hre, ← Category.assoc (fend ξ), horth_hom ξ j hij, zero_comp, comp_zero]
    · have hin : fincl i = fincl i ≫ fend i := by
        rw [← hf_ri i, ← Category.assoc, hf_ir i, Category.id_comp]
      rw [hin, Category.assoc, ← Category.assoc (fend i),
        horth_hom i ξ (Ne.symm hξi), zero_comp, comp_zero]
  have hsum_ri : ∑ j : J, retrJ j ≫ inclJ j = 𝟙 VA := by
    dsimp only [retrJ, inclJ]
    have h1 : ∀ j : J, (iF ≫ fretr j) ≫ (fincl j ≫ pF) = iF ≫ fend j ≫ pF := fun j ↦ by
      rw [Category.assoc, ← Category.assoc (fretr j), hf_ri j]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      hsum_hom]
    dsimp only [iF, pF]
    rw [← WordIdemFamily.retr_comp_incl, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp,
      ← Category.assoc (F.incl htS ht), ← Category.assoc (F.incl htS ht),
      WordIdemFamily.incl_comp_retr, Category.id_comp, WordIdemFamily.incl_comp_retr,
      tensorHom_id, id_whiskerRight]
  let e : (vecRibbonMod r k hr ⊗ alcoveRibbonMod r k hr hk v) ≅ ⨁ obj :=
    { hom := biproduct.lift fun j ↦ ObjectProperty.homMk (retrJ j)
      inv := biproduct.desc fun j ↦ ObjectProperty.homMk (inclJ j)
      hom_inv_id := by
        rw [biproduct.lift_desc]
        apply ObjectProperty.hom_ext
        have hsum_obj : ∀ (s : Finset J)
            (g : J → (vecRibbonMod r k hr ⊗ alcoveRibbonMod r k hr hk v ⟶
              vecRibbonMod r k hr ⊗ alcoveRibbonMod r k hr hk v)),
            (∑ j ∈ s, g j).hom = ∑ j ∈ s, (g j).hom := fun s g ↦ by
          induction s using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [hsum_obj]
        exact hsum_ri
      inv_hom_id := by
        classical
        apply biproduct.hom_ext'; intro i
        apply biproduct.hom_ext; intro j
        simp only [Category.assoc, Category.comp_id,
          biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.ι_π]
        split_ifs with h
        · subst h
          simp only [eqToHom_refl]
          exact ObjectProperty.hom_ext _ (hcomp_diag i)
        · exact ObjectProperty.hom_ext _ (hcomp_off i j h) }
  refine isTiltingObj_of_iso (isTiltingObj_biproduct fun j ↦ ?_) e.symm
  obtain ⟨hdom, p, hp⟩ := mem_pieriSet_iff.mp j.2
  have hvp : (V.wt p).1 ⟨0, by omega⟩ + (V.wt p).1 ⟨1, by omega⟩ ≤ 2 := by
    have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    cases p with
    | inl a =>
      change (if (⟨0, by omega⟩ : Fin r) = a then (2 : ℤ) else 0) +
        (if (⟨1, by omega⟩ : Fin r) = a then (2 : ℤ) else 0) ≤ 2
      split_ifs with h1 h2
      · exact (h01 (h1.trans h2.symm)).elim
      · omega
      · omega
      · omega
    | inr a =>
      change (if (⟨0, by omega⟩ : Fin r) = a then (-2 : ℤ) else 0) +
        (if (⟨1, by omega⟩ : Fin r) = a then (-2 : ℤ) else 0) ≤ 2
      split_ifs <;> omega
  have hbd : j.1.1 ⟨0, by omega⟩ + j.1.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2 := by
    rw [← hp]
    have hv := v.2.2.2.2 (by omega : 1 < r)
    change v.1 ⟨0, by omega⟩ + (V.wt p).1 ⟨0, by omega⟩ +
      (v.1 ⟨1, by omega⟩ + (V.wt p).1 ⟨1, by omega⟩) ≤ 2 * (k : ℤ) + 2
    omega
  exact wordFamily_tilting_of_bound hr hk (fam j.1 j.2) hbd

private lemma isTiltingObj_vec_tensor {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {X : SoEvenRibbonAt r k hr} (hX : isTiltingObj r k hr hk X) :
    isTiltingObj r k hr hk (vecRibbonMod r k hr ⊗ X) := by
  obtain ⟨n, N, hN, ⟨e⟩⟩ := hX
  let V := vecRibbonMod r k hr
  have hS : isTiltingObj r k hr hk (V ⊗ alcoveSum r k hr hk n) := by
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun v ↦ ?_)
      (biproductTensorLeftIso V _).symm
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun _ : Fin (n v) ↦ ?_)
      (biproductTensorLeftIso V _).symm
    exact isTiltingObj_vec_tensor_alcove hr hk v
  have hVN : isTiltingObj r k hr hk (V ⊗ N) :=
    isTiltingObj_negligible (hN.tensor_left V)
  exact isTiltingObj_of_iso (isTiltingObj_biprod hS hVN)
    ((biprodTensorLeftIso V _ _).symm ≪≫ (Iso.refl V ⊗ᵢ e.symm))

/-- Iterated right-associated tensor power $V^{\otimes m}$ in `SoEvenRibbonAt r k hr`. -/
noncomputable def vecPow (r k : ℕ) (hr : 4 ≤ r) : ℕ → SoEvenRibbonAt r k hr
  | 0 => 𝟙_ (SoEvenRibbonAt r k hr)
  | m + 1 => vecRibbonMod r k hr ⊗ vecPow r k hr m

private lemma isTiltingObj_vecPow_tensor {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k} (m : ℕ)
    {X : SoEvenRibbonAt r k hr} (hX : isTiltingObj r k hr hk X) :
    isTiltingObj r k hr hk (vecPow r k hr m ⊗ X) := by
  induction m with
  | zero => exact isTiltingObj_of_iso hX (λ_ X).symm
  | succ m ih =>
    exact isTiltingObj_of_iso (isTiltingObj_vec_tensor ih) (α_ _ _ _).symm

private noncomputable def vecPow_add_iso (r k : ℕ) (hr : 4 ≤ r) (m₁ m₂ : ℕ) :
    vecPow r k hr m₁ ⊗ vecPow r k hr m₂ ≅ vecPow r k hr (m₁ + m₂) := by
  induction m₁ with
  | zero =>
    rw [zero_add]
    exact λ_ (vecPow r k hr m₂)
  | succ m₁ ih =>
    rw [Nat.succ_add]
    exact α_ _ _ _ ≪≫ (Iso.refl (vecRibbonMod r k hr) ⊗ᵢ ih)

private lemma vecPow_rightDual_iso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (m : ℕ) :
    Nonempty ((vecPow r k hr m)ᘁ ≅ vecPow r k hr m) := by
  induction m with
  | zero =>
    exact ⟨rightDualIso (RightRigidCategory.rightDual (𝟙_ _)).exact exactPairingUnit⟩
  | succ m ih =>
    obtain ⟨em⟩ := ih
    obtain ⟨eV⟩ := vecRibbonMod_rightDual_iso r k hr hk
    exact ⟨rightDualTensorIso _ _ ≪≫ (em ⊗ᵢ eV) ≪≫ β_ _ _⟩

private lemma isTiltingObj_spin (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (s : Bool) :
    isTiltingObj r k hr hk (spinRibbonMod r k hr s) := by
  let S := spinRep r (by omega) s
  let F := minFamily hr (soEvenModulus_inv_lt_one (k := k) hr) S
  have hbd : (S.wt S.pMax).1 ⟨0, by omega⟩ + (S.wt S.pMax).1 ⟨1, by omega⟩ ≤
      2 * (k : ℤ) + 2 := by
    change (if (s && decide (0 = r - 1)) then (-1 : ℤ) else 1) +
        (if (s && decide (1 = r - 1)) then (-1 : ℤ) else 1) ≤ _
    have h0 : 0 ≠ r - 1 := by omega
    have h1 : 1 ≠ r - 1 := by omega
    simp only [h0, h1, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hF := wordFamily_tilting_of_bound hr hk F hbd
  have htS := soEvenModulus_inv_mem (k := k) hr
  have ht := qDiff_soEvenModulus_inv_ne_zero (k := k) hr
  have hri : F.retr htS ht ≫ F.incl htS ht = 𝟙 _ := by
    rw [WordIdemFamily.retr_comp_incl]
    apply toWordMap_injective
    rw [WordIdemFamily.toWordMap_toEndHom, toWordMap_id_eq]
    rfl
  have e : (wordFamilyRibbonMod hr F).obj ≅ (spinRibbonMod r k hr s).obj :=
    { hom := F.incl htS ht
      inv := F.retr htS ht
      hom_inv_id := F.incl_comp_retr htS ht
      inv_hom_id := hri } ≪≫ ρ_ _
  exact isTiltingObj_of_iso hF (ribbonIsoMk e)

private lemma isTiltingObj_spin_tensor_spin (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k)
    (s₁ s₂ : Bool) :
    isTiltingObj r k hr hk (spinRibbonMod r k hr s₂ ⊗ spinRibbonMod r k hr s₁) := by
  let t := 1 / (soEvenModulus r k : ℝ)
  let htS := soEvenModulus_inv_mem (k := k) hr
  let ht := qDiff_soEvenModulus_inv_ne_zero (k := k) hr
  let S₁ := spinRep r (by omega) s₁
  let S₂ := spinRep r (by omega) s₂
  obtain ⟨fam, horth, hsum⟩ := pieriSplit_spin hr hk s₁ s₂
  let P := pieriSet r (S₁.wt S₁.pMax) S₂
  let J := { ν : SoEvenWt r // ν ∈ P }
  let obj : J → SoEvenRibbonAt r k hr := fun j ↦ wordFamilyRibbonMod hr (fam j.1 j.2)
  let W : SoEvenRibbonAt r k hr :=
    ⟨tensorWordMod (by omega) t ht [S₂, S₁],
      tensorWordMod_isRibbonObj (by omega) t ht [S₂, S₁]⟩
  have hsum_hom : ∑ j : J, (fam j.1 j.2).toEndHom htS ht = 𝟙 W.obj := by
    apply toWordMap_injective
    rw [toWordMap_sum_eq, toWordMap_id_eq]
    have hsum' := hsum t htS
    rw [← hsum']
    exact (Finset.sum_congr rfl fun j _ ↦
      WordIdemFamily.toWordMap_toEndHom (fam j.1 j.2) htS ht).trans
      (Finset.sum_coe_sort_eq_attach P fun ν ↦ (fam ν.1 ν.2).proj t)
  have horth_hom : ∀ i j : J, i ≠ j →
      (fam i.1 i.2).toEndHom htS ht ≫ (fam j.1 j.2).toEndHom htS ht = 0 := by
    intro i j hij
    apply toWordMap_injective
    rw [toWordMap_comp, WordIdemFamily.toWordMap_toEndHom, WordIdemFamily.toWordMap_toEndHom,
      toWordMap_zero_eq]
    exact horth t htS j.1 j.2 i.1 i.2 (fun h ↦ hij (Subtype.ext h.symm))
  let eW : W ≅ ⨁ obj :=
    { hom := biproduct.lift fun j ↦ ObjectProperty.homMk ((fam j.1 j.2).retr htS ht)
      inv := biproduct.desc fun j ↦ ObjectProperty.homMk ((fam j.1 j.2).incl htS ht)
      hom_inv_id := by
        rw [biproduct.lift_desc]
        apply ObjectProperty.hom_ext
        have hsum_obj : ∀ (s : Finset J) (g : J → (W ⟶ W)),
            (∑ j ∈ s, g j).hom = ∑ j ∈ s, (g j).hom := fun s g ↦ by
          induction s using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [hsum_obj]
        change ∑ j : J, (fam j.1 j.2).retr htS ht ≫ (fam j.1 j.2).incl htS ht = 𝟙 W.obj
        exact (Finset.sum_congr rfl fun j _ ↦
          WordIdemFamily.retr_comp_incl (fam j.1 j.2) htS ht).trans hsum_hom
      inv_hom_id := by
        classical
        apply biproduct.hom_ext'; intro i
        apply biproduct.hom_ext; intro j
        simp only [Category.assoc, Category.comp_id,
          biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.ι_π]
        split_ifs with h
        · subst h
          simp only [eqToHom_refl]
          exact ObjectProperty.hom_ext _ (WordIdemFamily.incl_comp_retr _ htS ht)
        · apply ObjectProperty.hom_ext
          have hin : (fam i.1 i.2).incl htS ht =
              (fam i.1 i.2).incl htS ht ≫ (fam i.1 i.2).toEndHom htS ht := by
            rw [← WordIdemFamily.retr_comp_incl, ← Category.assoc,
              WordIdemFamily.incl_comp_retr, Category.id_comp]
          have hre : (fam j.1 j.2).retr htS ht =
              (fam j.1 j.2).toEndHom htS ht ≫ (fam j.1 j.2).retr htS ht := by
            rw [← WordIdemFamily.retr_comp_incl, Category.assoc,
              WordIdemFamily.incl_comp_retr, Category.comp_id]
          change (fam i.1 i.2).incl htS ht ≫ (fam j.1 j.2).retr htS ht = 0
          rw [hin, hre, Category.assoc, ← Category.assoc ((fam i.1 i.2).toEndHom _ _),
            horth_hom i j h, zero_comp, comp_zero] }
  have hW_tilt : isTiltingObj r k hr hk W := by
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun j ↦ ?_) eW.symm
    obtain ⟨_, p, hp⟩ := mem_pieriSet_iff.mp j.2
    have hbd : j.1.1 ⟨0, by omega⟩ + j.1.1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2 := by
      rw [← hp]
      have h1_0 : (S₁.wt S₁.pMax).1 ⟨0, by omega⟩ ≤ 1 := by
        change (if (s₁ && decide (0 = r - 1)) then (-1 : ℤ) else 1) ≤ 1; split_ifs <;> omega
      have h1_1 : (S₁.wt S₁.pMax).1 ⟨1, by omega⟩ ≤ 1 := by
        change (if (s₁ && decide (1 = r - 1)) then (-1 : ℤ) else 1) ≤ 1; split_ifs <;> omega
      have h2_0 : (S₂.wt p).1 ⟨0, by omega⟩ ≤ 1 := by
        change (if p.1 ⟨0, by omega⟩ then (-1 : ℤ) else 1) ≤ 1; split_ifs <;> omega
      have h2_1 : (S₂.wt p).1 ⟨1, by omega⟩ ≤ 1 := by
        change (if p.1 ⟨1, by omega⟩ then (-1 : ℤ) else 1) ≤ 1; split_ifs <;> omega
      change (S₁.wt S₁.pMax).1 ⟨0, by omega⟩ + (S₂.wt p).1 ⟨0, by omega⟩ +
        ((S₁.wt S₁.pMax).1 ⟨1, by omega⟩ + (S₂.wt p).1 ⟨1, by omega⟩) ≤ _
      omega
    exact wordFamily_tilting_of_bound hr hk (fam j.1 j.2) hbd
  have hr2 : 2 ≤ r := by omega
  have eSpin : W ≅ spinRibbonMod r k hr s₂ ⊗ spinRibbonMod r k hr s₁ :=
    ribbonIsoMk (Iso.refl (S₂.toSoEvenMod hr2 t ht) ⊗ᵢ ρ_ (S₁.toSoEvenMod hr2 t ht))
  exact isTiltingObj_of_iso hW_tilt eSpin

private noncomputable def tensorWordRepIso (r k : ℕ) (hr : 4 ≤ r) (m : ℕ)
    (tail : List (MinusculeRep r)) :
    (⟨tensorWordMod (by omega) (1 / (soEvenModulus r k : ℝ))
        (qDiff_soEvenModulus_inv_ne_zero hr)
        (List.replicate m (vecRep r (by omega)) ++ tail),
      tensorWordMod_isRibbonObj (by omega) _ _ _⟩ : SoEvenRibbonAt r k hr) ≅
    vecPow r k hr m ⊗
      ⟨tensorWordMod (by omega) (1 / (soEvenModulus r k : ℝ))
        (qDiff_soEvenModulus_inv_ne_zero hr) tail,
        tensorWordMod_isRibbonObj (by omega) _ _ _⟩ := by
  induction m with
  | zero => exact (λ_ _).symm
  | succ m ih =>
    exact (Iso.refl (vecRibbonMod r k hr) ⊗ᵢ ih) ≪≫ (α_ _ _ _).symm

private lemma alcoveRibbonMod_retract_vecPow (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k)
    (v : soEvenAlcove r k) :
    ∃ (m : ℕ) (B : SoEvenRibbonAt r k hr),
      (B = 𝟙_ (SoEvenRibbonAt r k hr) ∨ ∃ s : Bool, B = spinRibbonMod r k hr s) ∧
      ∃ (i : alcoveRibbonMod r k hr hk v ⟶ vecPow r k hr m ⊗ B)
        (p : vecPow r k hr m ⊗ B ⟶ alcoveRibbonMod r k hr hk v), i ≫ p = 𝟙 _ := by
  obtain ⟨m, tail, htail, ⟨F⟩⟩ := exists_alcoveFamily_gen r k hr hk v
  let htS := soEvenModulus_inv_mem (k := k) hr
  let ht := qDiff_soEvenModulus_inv_ne_zero (k := k) hr
  have hv_bd : (soEvenAlcoveToWt v).1 ⟨0, by omega⟩ +
      (soEvenAlcoveToWt v).1 ⟨1, by omega⟩ ≤ 2 * (k : ℤ) + 2 := by
    have hv := v.2.2.2.2 (by omega : 1 < r)
    exact le_trans (by simpa only [soEvenAlcoveToWt_val] using hv) (by omega)
  obtain ⟨eF⟩ := WordIdemFamily.nonempty_iso_at_modulus hr hk (alcoveFamily r k hr hk v) F hv_bd
  let eFR : alcoveRibbonMod r k hr hk v ≅ wordFamilyRibbonMod hr F := ribbonIsoMk eF
  let W : SoEvenRibbonAt r k hr :=
    ⟨tensorWordMod (by omega) (1 / (soEvenModulus r k : ℝ)) ht
      (List.replicate m (vecRep r (by omega)) ++ tail),
      tensorWordMod_isRibbonObj (by omega) _ _ _⟩
  let inclF : wordFamilyRibbonMod hr F ⟶ W := ObjectProperty.homMk (F.incl htS ht)
  let retrF : W ⟶ wordFamilyRibbonMod hr F := ObjectProperty.homMk (F.retr htS ht)
  have hFR : inclF ≫ retrF = 𝟙 _ := ObjectProperty.hom_ext _ (F.incl_comp_retr htS ht)
  let eW := tensorWordRepIso r k hr m tail
  rcases htail with rfl | ⟨s, rfl⟩
  · let eW0 : W ≅ vecPow r k hr m ⊗ 𝟙_ (SoEvenRibbonAt r k hr) := eW
    refine ⟨m, 𝟙_ _, Or.inl rfl,
      eFR.hom ≫ inclF ≫ eW0.hom, eW0.inv ≫ retrF ≫ eFR.inv, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc inclF, hFR, Category.id_comp, eFR.hom_inv_id]
  · let eTail : (⟨tensorWordMod (by omega) (1 / (soEvenModulus r k : ℝ)) ht
        [spinRep r (by omega) s],
        tensorWordMod_isRibbonObj (by omega) _ _ _⟩ : SoEvenRibbonAt r k hr) ≅
        spinRibbonMod r k hr s :=
      ribbonIsoMk (ρ_ _)
    let eTot : W ≅ vecPow r k hr m ⊗ spinRibbonMod r k hr s :=
      eW ≪≫ (Iso.refl (vecPow r k hr m) ⊗ᵢ eTail)
    refine ⟨m, spinRibbonMod r k hr s, Or.inr ⟨s, rfl⟩,
      eFR.hom ≫ inclF ≫ eTot.hom, eTot.inv ≫ retrF ≫ eFR.inv, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc inclF, hFR, Category.id_comp, eFR.hom_inv_id]

private lemma isTiltingObj_alcove_tensor_alcove {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (v₁ v₂ : soEvenAlcove r k) :
    isTiltingObj r k hr hk (alcoveRibbonMod r k hr hk v₁ ⊗ alcoveRibbonMod r k hr hk v₂) := by
  obtain ⟨m₁, B₁, hB₁, i₁, p₁, hip₁⟩ :=
    alcoveRibbonMod_retract_vecPow r k hr hk v₁
  obtain ⟨m₂, B₂, hB₂, i₂, p₂, hip₂⟩ :=
    alcoveRibbonMod_retract_vecPow r k hr hk v₂
  have hret : (i₁ ⊗ₘ i₂) ≫ (p₁ ⊗ₘ p₂) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, hip₁, hip₂, tensorHom_id, id_whiskerRight]
  have hmid : (vecPow r k hr m₁ ⊗ B₁) ⊗ (vecPow r k hr m₂ ⊗ B₂) ≅
      vecPow r k hr (m₁ + m₂) ⊗ (B₁ ⊗ B₂) :=
    (α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ (α_ _ _ _).symm) ≪≫
      (Iso.refl _ ⊗ᵢ (β_ B₁ (vecPow r k hr m₂) ⊗ᵢ Iso.refl B₂)) ≪≫
      (Iso.refl _ ⊗ᵢ α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      (vecPow_add_iso r k hr m₁ m₂ ⊗ᵢ Iso.refl (B₁ ⊗ B₂))
  have hB : isTiltingObj r k hr hk (B₁ ⊗ B₂) := by
    rcases hB₁ with rfl | ⟨s₁, rfl⟩
    · rcases hB₂ with rfl | ⟨s₂, rfl⟩
      · exact isTiltingObj_of_iso (isTiltingObj_unit r k hr hk) (λ_ _).symm
      · exact isTiltingObj_of_iso (isTiltingObj_spin r k hr hk s₂) (λ_ _).symm
    · rcases hB₂ with rfl | ⟨s₂, rfl⟩
      · exact isTiltingObj_of_iso (isTiltingObj_spin r k hr hk s₁) (ρ_ _).symm
      · exact isTiltingObj_spin_tensor_spin r k hr hk s₂ s₁
  have hT : isTiltingObj r k hr hk
      ((vecPow r k hr m₁ ⊗ B₁) ⊗ (vecPow r k hr m₂ ⊗ B₂)) :=
    isTiltingObj_of_iso (isTiltingObj_vecPow_tensor (m₁ + m₂) hB) hmid.symm
  exact isTiltingObj_of_retract hT (i₁ ⊗ₘ i₂) (p₁ ⊗ₘ p₂) hret

/-- `isTiltingObj` is closed under tensor products. -/
theorem isTiltingObj_tensor {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {X Y : SoEvenRibbonAt r k hr}
    (hX : isTiltingObj r k hr hk X) (hY : isTiltingObj r k hr hk Y) :
    isTiltingObj r k hr hk (X ⊗ Y) := by
  obtain ⟨n₁, N₁, hN₁, ⟨e₁⟩⟩ := hX
  obtain ⟨n₂, N₂, hN₂, ⟨e₂⟩⟩ := hY
  have hSS : isTiltingObj r k hr hk (alcoveSum r k hr hk n₁ ⊗ alcoveSum r k hr hk n₂) := by
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun v₁ ↦ ?_)
      (biproductTensorRightIso _ _).symm
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun _ : Fin (n₁ v₁) ↦ ?_)
      (biproductTensorRightIso _ _).symm
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun v₂ ↦ ?_)
      (biproductTensorLeftIso _ _).symm
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun _ : Fin (n₂ v₂) ↦ ?_)
      (biproductTensorLeftIso _ _).symm
    exact isTiltingObj_alcove_tensor_alcove hr hk v₁ v₂
  have hSN : isTiltingObj r k hr hk (alcoveSum r k hr hk n₁ ⊗ N₂) :=
    isTiltingObj_negligible (hN₂.tensor_left _)
  have hNS : isTiltingObj r k hr hk (N₁ ⊗ alcoveSum r k hr hk n₂) :=
    isTiltingObj_negligible (hN₁.tensor_right _)
  have hNN : isTiltingObj r k hr hk (N₁ ⊗ N₂) :=
    isTiltingObj_negligible (hN₁.tensor_right _)
  have hL : isTiltingObj r k hr hk
      (alcoveSum r k hr hk n₁ ⊗ (alcoveSum r k hr hk n₂ ⊞ N₂)) :=
    isTiltingObj_of_iso (isTiltingObj_biprod hSS hSN) (biprodTensorLeftIso _ _ _).symm
  have hR : isTiltingObj r k hr hk (N₁ ⊗ (alcoveSum r k hr hk n₂ ⊞ N₂)) :=
    isTiltingObj_of_iso (isTiltingObj_biprod hNS hNN) (biprodTensorLeftIso _ _ _).symm
  exact isTiltingObj_of_iso (isTiltingObj_biprod hL hR)
    ((biprodTensorRightIso _ _ _).symm ≪≫ (e₁.symm ⊗ᵢ e₂.symm))

private noncomputable def rightDualBiproductIso {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [HasFiniteBiproducts C]
    {J : Type} [Finite J] (F : J → C) :
    ((⨁ F)ᘁ : C) ≅ ⨁ fun j ↦ (F j)ᘁ :=
  { hom := biproduct.lift fun j ↦ (biproduct.ι F j)ᘁ
    inv := biproduct.desc fun j ↦ (biproduct.π F j)ᘁ
    hom_inv_id := by
      classical
      have : Fintype J := Fintype.ofFinite J
      rw [biproduct.lift_desc]
      calc ∑ j : J, (biproduct.ι F j)ᘁ ≫ (biproduct.π F j)ᘁ
          = ∑ j : J, (biproduct.π F j ≫ biproduct.ι F j)ᘁ := by
            refine Finset.sum_congr rfl fun j _ ↦ comp_rightAdjointMate.symm
        _ = (∑ j : J, biproduct.π F j ≫ biproduct.ι F j)ᘁ := by
            induction (Finset.univ : Finset J) using Finset.induction with
            | empty => simp [TauCeti.rightAdjointMate_zero]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha,
                TauCeti.rightAdjointMate_add, ih]
        _ = 𝟙 _ := by rw [biproduct.total, rightAdjointMate_id]
    inv_hom_id := by
      classical
      apply biproduct.hom_ext'; intro i
      apply biproduct.hom_ext; intro j
      simp only [Category.assoc, Category.comp_id,
        biproduct.lift_π, biproduct.ι_desc_assoc, ← comp_rightAdjointMate, biproduct.ι_π]
      by_cases h : i = j
      · subst h; simp [rightAdjointMate_id]
      · simp [h, Ne.symm h, TauCeti.rightAdjointMate_zero] }

private lemma isTiltingObj_alcove_rightDual {r k : ℕ} (hr : 4 ≤ r) (hk : 1 ≤ k)
    (v : soEvenAlcove r k) :
    isTiltingObj r k hr hk ((alcoveRibbonMod r k hr hk v)ᘁ) := by
  obtain ⟨m, B, hB, i, p, hip⟩ := alcoveRibbonMod_retract_vecPow r k hr hk v
  have hret : pᘁ ≫ iᘁ = 𝟙 ((alcoveRibbonMod r k hr hk v)ᘁ) := by
    rw [← comp_rightAdjointMate, hip, rightAdjointMate_id]
  obtain ⟨eP⟩ := vecPow_rightDual_iso r k hr hk m
  have hBd : isTiltingObj r k hr hk (Bᘁ) := by
    rcases hB with rfl | ⟨s, rfl⟩
    · exact isTiltingObj_of_iso (isTiltingObj_unit r k hr hk)
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ _)).exact exactPairingUnit).symm
    · obtain ⟨eS⟩ := spinRibbonMod_rightDual_iso r k hr hk s
      exact isTiltingObj_of_iso (isTiltingObj_spin r k hr hk _) eS.symm
  have hT : isTiltingObj r k hr hk ((vecPow r k hr m ⊗ B)ᘁ) :=
    isTiltingObj_of_iso (isTiltingObj_vecPow_tensor m hBd)
      (β_ _ _ ≪≫ (Iso.refl (Bᘁ) ⊗ᵢ eP.symm) ≪≫ (rightDualTensorIso _ _).symm)
  exact isTiltingObj_of_retract hT (rightAdjointMate p) (rightAdjointMate i) hret

/-- `isTiltingObj` is closed under right duals. -/
theorem isTiltingObj_rightDual {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}
    {X : SoEvenRibbonAt r k hr} (hX : isTiltingObj r k hr hk X) :
    isTiltingObj r k hr hk (Xᘁ) := by
  obtain ⟨n, N, hN, ⟨e⟩⟩ := hX
  have hS : isTiltingObj r k hr hk ((alcoveSum r k hr hk n)ᘁ) := by
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun v ↦ ?_)
      (rightDualBiproductIso _).symm
    refine isTiltingObj_of_iso (isTiltingObj_biproduct fun _ : Fin (n v) ↦ ?_)
      (rightDualBiproductIso _).symm
    exact isTiltingObj_alcove_rightDual hr hk v
  have hNd : isTiltingObj r k hr hk (Nᘁ) := isTiltingObj_negligible hN.rightDual
  have eDual : ((alcoveSum r k hr hk n ⊞ N)ᘁ) ≅ Xᘁ :=
    { hom := e.homᘁ
      inv := e.invᘁ
      hom_inv_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id] }
  exact isTiltingObj_of_iso (isTiltingObj_biprod hS hNd)
    ((TauCeti.rightDualBiprodIso _ _).symm ≪≫ eDual)

/-! ### Section 7: The Tilting Spherical Ribbon Subcategory `SoEvenTilting` -/

instance instIsMonoidalIsTiltingObj (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    (isTiltingObj r k hr hk).IsMonoidal where
  prop_unit := isTiltingObj_unit r k hr hk
  prop_tensor _ _ h₁ h₂ := isTiltingObj_tensor h₁ h₂

instance instContainsZeroIsTiltingObj (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    (isTiltingObj r k hr hk).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, isTiltingObj_zero r k hr hk⟩

instance instIsClosedUnderIsoIsTiltingObj (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    (isTiltingObj r k hr hk).IsClosedUnderIsomorphisms where
  of_iso e hX := isTiltingObj_of_iso hX e

/-- The full subcategory of tilting modules at $t = 1 / (k + 2r - 2)$. -/
abbrev SoEvenTilting (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) : Type 1 :=
  (isTiltingObj r k hr hk).FullSubcategory

namespace SoEvenTilting

variable {r k : ℕ} {hr : 4 ≤ r} {hk : 1 ≤ k}

/-- Canonical alcove object inside `SoEvenTilting r k hr hk`. -/
noncomputable def alcoveObj (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) (v : soEvenAlcove r k) :
    SoEvenTilting r k hr hk :=
  ⟨alcoveRibbonMod r k hr hk v, isTiltingObj_alcove hr hk v⟩

noncomputable instance instHasFiniteBiproducts :
    HasFiniteBiproducts (SoEvenTilting r k hr hk) where
  out n := ⟨fun F ↦ by
    let pt : SoEvenTilting r k hr hk :=
      ⟨⨁ fun j ↦ (F j).obj, isTiltingObj_biproduct fun j ↦ (F j).property⟩
    refine hasBiproduct_of_total
      { pt := pt
        π := fun j ↦ ObjectProperty.homMk (biproduct.π (fun i ↦ (F i).obj) j)
        ι := fun j ↦ ObjectProperty.homMk (biproduct.ι (fun i ↦ (F i).obj) j)
        ι_π := fun i j ↦ by
          apply ObjectProperty.hom_ext
          change biproduct.ι (fun l ↦ (F l).obj) i ≫ biproduct.π (fun l ↦ (F l).obj) j = _
          rw [biproduct.ι_π]
          split_ifs with h
          · subst h; rfl
          · rfl }
      (by
        apply ObjectProperty.hom_ext
        have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → (pt ⟶ pt)),
            (∑ j ∈ s, g j).hom = ∑ j ∈ s, (g j).hom := fun s g ↦ by
          induction s using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [hsum]
        exact biproduct.total)⟩

instance instHasBinaryBiproducts : HasBinaryBiproducts (SoEvenTilting r k hr hk) :=
  hasBinaryBiproducts_of_finite_biproducts _

noncomputable instance instHasRightDual (X : SoEvenTilting r k hr hk) : HasRightDual X where
  rightDual := ⟨X.objᘁ, isTiltingObj_rightDual X.property⟩
  exact := ObjectProperty.exactPairingFullSubcategory X
    ⟨X.objᘁ, isTiltingObj_rightDual X.property⟩

noncomputable instance instRightRigidCategory :
    RightRigidCategory (SoEvenTilting r k hr hk) where

@[simp] lemma rightDual_obj (X : SoEvenTilting r k hr hk) :
    (Xᘁ : SoEvenTilting r k hr hk).obj = X.objᘁ := rfl

lemma evaluation_hom (X : SoEvenTilting r k hr hk) :
    (ε_ X Xᘁ).hom = ε_ X.obj X.objᘁ :=
  ObjectProperty.exactPairingFullSubcategory_evaluation_hom X
    ⟨X.objᘁ, isTiltingObj_rightDual X.property⟩

lemma coevaluation_hom (X : SoEvenTilting r k hr hk) :
    (η_ X Xᘁ).hom = η_ X.obj X.objᘁ :=
  ObjectProperty.exactPairingFullSubcategory_coevaluation_hom X
    ⟨X.objᘁ, isTiltingObj_rightDual X.property⟩

@[simp] lemma whiskerLeft_hom (X : SoEvenTilting r k hr hk)
    {Y Z : SoEvenTilting r k hr hk} (f : Y ⟶ Z) : (X ◁ f).hom = X.obj ◁ f.hom := rfl

@[simp] lemma whiskerRight_hom {X Y : SoEvenTilting r k hr hk} (f : X ⟶ Y)
    (Z : SoEvenTilting r k hr hk) : (f ▷ Z).hom = f.hom ▷ Z.obj := rfl

@[simp] lemma braiding_hom_hom (X Y : SoEvenTilting r k hr hk) :
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom := rfl

@[simp] lemma rightAdjointMate_hom {X Y : SoEvenTilting r k hr hk} (f : X ⟶ Y) :
    (fᘁ).hom = (f.hom)ᘁ := by
  refine @ExactPairing.rightHom_ext _ _ _ X.obj X.objᘁ Y.objᘁ inferInstance _ _ ?_
  have h := congrArg (fun g : Yᘁ ⊗ X ⟶ 𝟙_ (SoEvenTilting r k hr hk) ↦ g.hom)
    (rightAdjointMate_comp_evaluation f)
  simp only [ObjectProperty.FullSubcategory.comp_hom, whiskerLeft_hom, whiskerRight_hom,
    evaluation_hom] at h
  exact h.trans (rightAdjointMate_comp_evaluation f.hom).symm

/-- Pivotal natural isomorphism on `SoEvenTilting`, lifted from `SoEvenRibbonAt`. -/
noncomputable def pivotalIso (r k : ℕ) (hr : 4 ≤ r) (hk : 1 ≤ k) :
    𝟭 (SoEvenTilting r k hr hk) ≅
      TauCeti.doubleRightDualFunctor (SoEvenTilting r k hr hk) :=
  NatIso.ofComponents
    (fun X ↦ (isTiltingObj r k hr hk).isoMk (TauCeti.pivotalIsoApp X.obj))
    (fun {X Y} f ↦ by
      apply ObjectProperty.hom_ext
      change f.hom ≫ (TauCeti.pivotalIsoApp Y.obj).hom =
        (TauCeti.pivotalIsoApp X.obj).hom ≫ ((fᘁ)ᘁ).hom
      rw [rightAdjointMate_hom, rightAdjointMate_hom]
      exact TauCeti.pivotalIsoApp_hom_naturality f.hom)

private lemma tiltMate_hom {X X' Y Y' : SoEvenTilting r k hr hk}
    (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (qX : ExactPairing X.obj X'.obj) (qY : ExactPairing Y.obj Y'.obj)
    (heX : (@ExactPairing.evaluation _ _ _ X X' pX).hom =
      @ExactPairing.evaluation _ _ _ X.obj X'.obj qX)
    (heY : (@ExactPairing.evaluation _ _ _ Y Y' pY).hom =
      @ExactPairing.evaluation _ _ _ Y.obj Y'.obj qY)
    (f : X ⟶ Y) :
    (ExactPairing.rightMate pX pY f).hom = ExactPairing.rightMate qX qY f.hom := by
  refine @ExactPairing.rightHom_ext _ _ _ X.obj X'.obj Y'.obj qX _ _ ?_
  have h1 := congrArg (fun g : Y' ⊗ X ⟶ 𝟙_ (SoEvenTilting r k hr hk) ↦ g.hom)
    (ExactPairing.rightMate_comp_evaluation pX pY f)
  change (ExactPairing.rightMate pX pY f).hom ▷ X.obj ≫
      (@ExactPairing.evaluation _ _ _ X X' pX).hom =
    Y'.obj ◁ f.hom ≫ (@ExactPairing.evaluation _ _ _ Y Y' pY).hom at h1
  rw [heX, heY] at h1
  exact h1.trans (ExactPairing.rightMate_comp_evaluation qX qY f.hom).symm

private lemma tensor_evaluation_hom (X Y : SoEvenTilting r k hr hk) :
    (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom = ε_ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) := by
  have hL : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      (α_ Yᘁ Xᘁ (X ⊗ Y)).hom ≫ Yᘁ ◁ (α_ Xᘁ X Y).inv ≫
      Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ≫ Yᘁ ◁ (λ_ Y).hom ≫ ε_ Y Yᘁ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  have hR : ε_ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) =
      (α_ Y.objᘁ X.objᘁ (X.obj ⊗ Y.obj)).hom ≫ Y.objᘁ ◁ (α_ X.objᘁ X.obj Y.obj).inv ≫
      Y.objᘁ ◁ (ε_ X.obj X.objᘁ ▷ Y.obj) ≫ Y.objᘁ ◁ (λ_ Y.obj).hom ≫ ε_ Y.obj Y.objᘁ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  rw [hL, hR]
  simp only [ObjectProperty.FullSubcategory.comp_hom, whiskerLeft_hom, whiskerRight_hom,
    evaluation_hom]
  rfl

noncomputable instance instIsMonoidalPivotalIso :
    NatTrans.IsMonoidal (pivotalIso r k hr hk).hom where
  unit := by
    apply ObjectProperty.hom_ext
    rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
      TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
    have h0 := TauCeti.pivotalIsoApp_unit_hom (C := SoEvenRibbonAt r k hr)
    rw [TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate] at h0
    let p1 := (RightRigidCategory.rightDual (𝟙_ (SoEvenTilting r k hr hk))).exact
    let p2 : ExactPairing (𝟙_ (SoEvenTilting r k hr hk)) (𝟙_ (SoEvenTilting r k hr hk)) :=
      exactPairingUnit
    let q1 := (RightRigidCategory.rightDual (𝟙_ (SoEvenRibbonAt r k hr))).exact
    let q2 : ExactPairing (𝟙_ (SoEvenRibbonAt r k hr)) (𝟙_ (SoEvenRibbonAt r k hr)) :=
      exactPairingUnit
    have hev : (@ExactPairing.evaluation _ _ _ _ _ p1).hom =
        @ExactPairing.evaluation _ _ _ _ _ q1 := evaluation_hom _
    have hinv : (rightDualIso p1 p2).inv.hom = (rightDualIso q1 q2).inv := by
      rw [ExactPairing.rightDualIso_inv, ExactPairing.rightDualIso_inv]
      exact tiltMate_hom p1 p2 q1 q2 hev rfl (𝟙 _)
    have hhom : (rightDualIso p1 p2).hom.hom = (rightDualIso q1 q2).hom := by
      rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom]
      exact tiltMate_hom p2 p1 q2 q1 rfl hev (𝟙 _)
    change (TauCeti.pivotalIsoApp (𝟙_ (SoEvenRibbonAt r k hr))).hom =
      (rightDualIso p1 p2).inv.hom ≫ (((rightDualIso p1 p2).hom)ᘁ).hom
    rw [rightAdjointMate_hom, hinv, hhom]
    exact h0
  tensor X Y := by
    apply ObjectProperty.hom_ext
    rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
    have h0 := TauCeti.pivotalIsoApp_tensor_hom X.obj Y.obj
    rw [TauCeti.doubleRightDualFunctor_μ] at h0
    have h1 : (rightDualTensorIso X Y).hom.hom = (rightDualTensorIso X.obj Y.obj).hom := by
      refine @ExactPairing.rightHom_ext _ _ _ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ)
        ((X.obj ⊗ Y.obj)ᘁ) inferInstance _ _ ?_
      have ha := congrArg (fun g : (X ⊗ Y)ᘁ ⊗ (X ⊗ Y) ⟶ 𝟙_ _ ↦ g.hom)
        (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X Y)
      have hb := TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X.obj Y.obj
      simp only [ObjectProperty.FullSubcategory.comp_hom, whiskerRight_hom, evaluation_hom,
        tensor_evaluation_hom] at ha
      exact ha.trans hb.symm
    have h2 : (rightDualTensorIso Yᘁ Xᘁ).inv.hom =
        (rightDualTensorIso Y.objᘁ X.objᘁ).inv := by
      refine @ExactPairing.rightHom_ext _ _ _ (Y.objᘁ ⊗ X.objᘁ) ((Y.objᘁ ⊗ X.objᘁ)ᘁ)
        ((X.objᘁ : SoEvenRibbonAt r k hr)ᘁ ⊗ (Y.objᘁ : SoEvenRibbonAt r k hr)ᘁ)
        inferInstance _ _ ?_
      have ha := congrArg
        (fun g : ((Xᘁ : SoEvenTilting r k hr hk)ᘁ ⊗ (Yᘁ : SoEvenTilting r k hr hk)ᘁ) ⊗
            (Yᘁ ⊗ Xᘁ) ⟶ 𝟙_ _ ↦ g.hom)
        (TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation Yᘁ Xᘁ)
      have hb := TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation Y.objᘁ X.objᘁ
      simp only [ObjectProperty.FullSubcategory.comp_hom, whiskerRight_hom, evaluation_hom,
        tensor_evaluation_hom] at ha
      exact ha.trans hb.symm
    change (TauCeti.pivotalIsoApp (X.obj ⊗ Y.obj)).hom =
      ((TauCeti.pivotalIsoApp X.obj).hom ⊗ₘ (TauCeti.pivotalIsoApp Y.obj).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv.hom ≫ ((rightDualTensorIso X Y).homᘁ).hom
    rw [rightAdjointMate_hom, h1, h2]
    exact h0

noncomputable instance instRigidCategory : RigidCategory (SoEvenTilting r k hr hk) :=
  TauCeti.rigidCategoryOfIsoDoubleRightDual (pivotalIso r k hr hk).app

noncomputable instance instPivotalCategory :
    TauCeti.PivotalCategory (SoEvenTilting r k hr hk) :=
  TauCeti.pivotalCategoryOfRightRigid (pivotalIso r k hr hk)

@[simp] lemma pivotalIsoApp_hom_hom (X : SoEvenTilting r k hr hk) :
    (TauCeti.pivotalIsoApp X).hom.hom = (TauCeti.pivotalIsoApp X.obj).hom := by
  rw [TauCeti.pivotalIsoApp_pivotalCategoryOfRightRigid]; rfl

@[simp] lemma pivotalIsoApp_inv_hom (X : SoEvenTilting r k hr hk) :
    (TauCeti.pivotalIsoApp X).inv.hom = (TauCeti.pivotalIsoApp X.obj).inv := by
  rw [TauCeti.pivotalIsoApp_pivotalCategoryOfRightRigid]; rfl

noncomputable instance instBalancedCategory :
    TauCeti.BalancedCategory (SoEvenTilting r k hr hk) :=
  TauCeti.balancedOfBraidedPivotal (SoEvenTilting r k hr hk)

@[simp] lemma drinfeldIso_hom_hom (X : SoEvenTilting r k hr hk) :
    (TauCeti.drinfeldIso X).hom.hom = (TauCeti.drinfeldIso X.obj).hom := by
  refine @ExactPairing.rightHom_ext _ _ _ X.objᘁ
    ((X.objᘁ : SoEvenRibbonAt r k hr)ᘁ) X.obj inferInstance _ _ ?_
  have h := congrArg (fun g : X ⊗ Xᘁ ⟶ 𝟙_ (SoEvenTilting r k hr hk) ↦ g.hom)
    (TauCeti.drinfeldIso_hom_comp_evaluation X)
  simp only [ObjectProperty.FullSubcategory.comp_hom, whiskerRight_hom, evaluation_hom,
    braiding_hom_hom] at h
  exact h.trans (TauCeti.drinfeldIso_hom_comp_evaluation X.obj).symm

@[simp] lemma drinfeldIso_inv_hom (X : SoEvenTilting r k hr hk) :
    (TauCeti.drinfeldIso X).inv.hom = (TauCeti.drinfeldIso X.obj).inv := by
  rw [← cancel_mono (TauCeti.drinfeldIso X.obj).hom, Iso.inv_hom_id, ← drinfeldIso_hom_hom]
  exact congrArg (fun g : ((Xᘁ : SoEvenTilting r k hr hk)ᘁ : SoEvenTilting r k hr hk) ⟶
      ((Xᘁ : SoEvenTilting r k hr hk)ᘁ : SoEvenTilting r k hr hk) ↦ g.hom)
    (TauCeti.drinfeldIso X).inv_hom_id

lemma twist_hom_app_hom (X : SoEvenTilting r k hr hk) :
    (TauCeti.BalancedCategory.twist.hom.app X).hom =
      TauCeti.BalancedCategory.twist.hom.app X.obj := by
  rw [TauCeti.balancedOfBraidedPivotal_twist_hom_app,
    TauCeti.balancedOfBraidedPivotal_twist_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, pivotalIsoApp_hom_hom, drinfeldIso_inv_hom]

noncomputable instance instRibbonCategory :
    TauCeti.RibbonCategory (SoEvenTilting r k hr hk) where
  twist_rightDual X := by
    apply ObjectProperty.hom_ext
    rw [twist_hom_app_hom, rightAdjointMate_hom, twist_hom_app_hom]
    exact TauCeti.RibbonCategory.twist_rightDual X.obj

noncomputable instance instSphericalCategory :
    TauCeti.SphericalCategory (SoEvenTilting r k hr hk) :=
  TauCeti.sphericalCategory_of_ribbonCategory inferInstance

@[simp] lemma rightTrace_hom {X : SoEvenTilting r k hr hk} (f : X ⟶ X) :
    (TauCeti.rightTrace f).hom = TauCeti.rightTrace f.hom := by
  rw [TauCeti.rightTrace_eq_pivotalIsoApp, TauCeti.rightTrace_eq_pivotalIsoApp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, coevaluation_hom,
    whiskerRight_hom, pivotalIsoApp_hom_hom, evaluation_hom, rightDual_obj]

@[simp] lemma trace_hom {X : SoEvenTilting r k hr hk} (f : X ⟶ X) :
    (TauCeti.trace f).hom = TauCeti.trace f.hom := by
  rw [TauCeti.trace_eq_rightTrace, TauCeti.trace_eq_rightTrace, rightTrace_hom]

@[simp] lemma quantumDim_hom (X : SoEvenTilting r k hr hk) :
    (TauCeti.quantumDim X).hom = TauCeti.quantumDim X.obj := by
  rw [← TauCeti.trace_id, ← TauCeti.trace_id, trace_hom]; rfl

@[simp] lemma hopfLink_hom (X Y : SoEvenTilting r k hr hk) :
    (hopfLink X Y).hom = hopfLink X.obj Y.obj := by
  rw [hopfLink_def, hopfLink_def, trace_hom]; rfl

lemma endUnit_eq_smul
    (a : 𝟙_ (SoEvenTilting r k hr hk) ⟶ 𝟙_ (SoEvenTilting r k hr hk)) :
    a = SoEvenMod.unitScalar a.hom.hom • 𝟙 (𝟙_ (SoEvenTilting r k hr hk)) := by
  apply ObjectProperty.hom_ext
  exact RibbonSoEvenMod.endUnit_eq_smul a.hom

end SoEvenTilting

end CategoryTheory
