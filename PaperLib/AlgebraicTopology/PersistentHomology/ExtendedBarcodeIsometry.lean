module

public import PaperLib.AlgebraicTopology.PersistentHomology.TameModuleExt
public import PaperLib.AlgebraicTopology.PersistentHomology.AlgebraicStability

import TauCeti.Data.Fintype.Fiber

/-!
# Algebraic Stability and the Barcode Isometry Theorem for Tame Persistence Modules

This module establishes the converse stability inequality, unconditional base cases, bounded-below
sharpness, algebraic stability, and barcode isometry theorem for bounded-below finite-type
one-parameter persistence modules `M, N : ℝ ⥤ ModuleCat.{u} K` over an arbitrary field `K`:

1. **Converse stability under standard Lean axioms**
   (`realInterleavingDist_le_extendedBottleneckDist_tameBarcode`): proves unconditionally from
   indicator shift morphisms and diagonal-padded matchings that `realInterleavingDist M N` is at
   most `extendedBottleneckDist (tameBarcode M hM hbM) (tameBarcode N hN hbN)`.
2. **Unconditional base-case isometries and bounded-below sharpness** (standard Lean axioms):
   - `realInterleavingDist_intervalModule_Ici_eq` and
     `extendedBottleneckDist_tameBarcode_essential_interval_eq`: exact isometry
     `extendedBottleneckDist = realInterleavingDist = ENNReal.ofReal |b₁ - b₂|` on essential ray
     modules `intervalModule K (Set.Ici b)`.
   - `extendedBottleneckDist_tameBarcode_zero_right_eq_realInterleavingDist`: exact isometry
     against any zero persistence module `Z` for every bounded-below finite-type module `M`.
   - `exists_not_boundedBelow_no_extendedPersistenceDiagram_match`: the unbounded-below interval
     module `intervalModule K (Set.Iic 0)` is of finite type, is not bounded below, has infinite
     interleaving distance to `0`, and admits no `ExtendedPersistenceDiagram` matching its
     off-critical persistent Betti counts.
3. **Algebraic stability and the Barcode Isometry Theorem** (standard Lean axioms):
   - `extendedBottleneckDist_tameBarcode_le_realInterleavingDist`: proved constructively via
     `algebraicStability_tameBarcode_le_realInterleavingDist` (Chazal et al. 2016,
     Theorem 4.11; Bubenik and Scott 2014, Theorem 4.16; Bauer and Lesnick 2015, Theorem 6.4).
   - `extendedBottleneckDist_tameBarcode_eq_realInterleavingDist`: combines both inequalities
     into exact metric isometry (Chazal et al. 2016, Theorem 4.11).

## Main declarations

- `CategoryTheory.realInterleavingDist_le_extendedBottleneckDist_tameBarcode`
- `CategoryTheory.realInterleavingDist_intervalModule_Ici_eq`
- `CategoryTheory.extendedBottleneckDist_tameBarcode_essential_interval_eq`
- `CategoryTheory.extendedBottleneckDist_tameBarcode_zero_right_eq_realInterleavingDist`
- `CategoryTheory.exists_not_boundedBelow_no_extendedPersistenceDiagram_match`
- `CategoryTheory.extendedBottleneckDist_tameBarcode_le_realInterleavingDist`
- `CategoryTheory.extendedBottleneckDist_tameBarcode_eq_realInterleavingDist`

## Formalization notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

universe u

namespace CategoryTheory

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-! ### Internal biproduct, permutation, and indicator-interleaving helpers -/

private lemma isZero_biproduct_fin_zero {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] (F : Fin 0 → C) : IsZero (⨁ F) := by
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext'; intro i
  exact Fin.elim0 i

private lemma isZero_biproduct_of_card_eq_zero {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {m : ℕ} (hm : m = 0) (F : Fin m → C) : IsZero (⨁ F) := by
  subst hm; exact isZero_biproduct_fin_zero F

private lemma eqToHom_biproduct_ι {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {m : ℕ} (G : Fin m → C) {a b : Fin m} (h : a = b) :
    eqToHom (congrArg G h) ≫ biproduct.ι G b = biproduct.ι G a := by
  subst h; simp

private noncomputable def biproductFinEquivIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {m n : ℕ} (e : Fin m ≃ Fin n) (F : Fin n → C) :
    (⨁ fun i : Fin m ↦ F (e i)) ≅ ⨁ F where
  hom := biproduct.desc fun i ↦ biproduct.ι F (e i)
  inv := biproduct.desc fun j ↦
    eqToHom (congrArg F (e.apply_symm_apply j).symm) ≫
      biproduct.ι (fun i : Fin m ↦ F (e i)) (e.symm j)
  hom_inv_id := by
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro i'
    rw [Category.assoc, Category.assoc, biproduct.ι_desc_assoc, biproduct.ι_desc_assoc,
      Category.comp_id]
    have hι : eqToHom (congrArg F (e.apply_symm_apply (e i)).symm) ≫
        biproduct.ι (fun k : Fin m ↦ F (e k)) (e.symm (e i)) =
        biproduct.ι (fun k : Fin m ↦ F (e k)) i :=
      eqToHom_biproduct_ι (fun k : Fin m ↦ F (e k)) (e.symm_apply_apply i).symm
    by_cases h : i = i'
    · subst h; rw [hι]
    · rw [hι, biproduct.ι_π_ne _ h]
  inv_hom_id := by
    apply biproduct.hom_ext'; intro j
    apply biproduct.hom_ext; intro j'
    rw [Category.assoc, Category.assoc, biproduct.ι_desc_assoc, Category.assoc,
      biproduct.ι_desc_assoc, Category.comp_id]
    have hι : eqToHom (congrArg F (e.apply_symm_apply j).symm) ≫
        biproduct.ι F (e (e.symm j)) = biproduct.ι F j :=
      eqToHom_biproduct_ι F (e.apply_symm_apply j).symm
    by_cases h : j = j'
    · subst h; rw [← Category.assoc, hι]
    · rw [← Category.assoc, hι, biproduct.ι_π_ne _ h]

private noncomputable def biprodBiproductSuccIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {m : ℕ} (F : Fin (m + 1) → C) :
    (F 0 ⊞ ⨁ fun i : Fin m ↦ F i.succ) ≅ ⨁ F where
  hom := biprod.desc (biproduct.ι F 0) (biproduct.desc fun i : Fin m ↦ biproduct.ι F i.succ)
  inv := biproduct.desc (Fin.cases biprod.inl
    fun i : Fin m ↦ biproduct.ι (fun k : Fin m ↦ F k.succ) i ≫ biprod.inr)
  hom_inv_id := by
    apply biprod.hom_ext'
    · simp
    · apply biproduct.hom_ext'; intro i; simp
  inv_hom_id := by
    apply biproduct.hom_ext'; intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

private noncomputable def biprodBiproductAddIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {m₁ m₂ : ℕ} (F : Fin (m₁ + m₂) → C) :
    ((⨁ fun i : Fin m₁ ↦ F (Fin.castAdd m₂ i)) ⊞
      (⨁ fun j : Fin m₂ ↦ F (Fin.natAdd m₁ j))) ≅ ⨁ F where
  hom := biprod.desc
    (biproduct.desc fun i : Fin m₁ ↦ biproduct.ι F (Fin.castAdd m₂ i))
    (biproduct.desc fun j : Fin m₂ ↦ biproduct.ι F (Fin.natAdd m₁ j))
  inv := biproduct.desc (Fin.addCases
    (fun i : Fin m₁ ↦ biproduct.ι (fun i' : Fin m₁ ↦ F (Fin.castAdd m₂ i')) i ≫ biprod.inl)
    (fun j : Fin m₂ ↦ biproduct.ι (fun j' : Fin m₂ ↦ F (Fin.natAdd m₁ j')) j ≫ biprod.inr))
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biproduct.hom_ext'; intro i; simp
    · apply biproduct.hom_ext'; intro j; simp
  inv_hom_id := by
    apply biproduct.hom_ext'; intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private noncomputable def biprodBiproductSumEquivIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {m₁ m₂ n : ℕ}
    (F₁ : Fin m₁ → C) (F₂ : Fin m₂ → C) (G : Fin n → C)
    (e : Fin m₁ ⊕ Fin m₂ ≃ Fin n)
    (eL : ∀ i : Fin m₁, F₁ i ≅ G (e (Sum.inl i)))
    (eR : ∀ j : Fin m₂, F₂ j ≅ G (e (Sum.inr j))) :
    ((⨁ F₁) ⊞ (⨁ F₂)) ≅ ⨁ G := by
  let H : Fin (m₁ + m₂) → C := fun k ↦ G (e (finSumFinEquiv.symm k))
  have hcastL : ∀ i : Fin m₁, Sum.inl i = finSumFinEquiv.symm (Fin.castAdd m₂ i) := fun i ↦
    (finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_left i).symm).symm
  have hcastR : ∀ j : Fin m₂, Sum.inr j = finSumFinEquiv.symm (Fin.natAdd m₁ j) := fun j ↦
    (finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_right j).symm).symm
  have hL : ∀ i : Fin m₁, F₁ i ≅ H (Fin.castAdd m₂ i) := fun i ↦
    eL i ≪≫ eqToIso (congrArg (G ∘ e) (hcastL i))
  have hR : ∀ j : Fin m₂, F₂ j ≅ H (Fin.natAdd m₁ j) := fun j ↦
    eR j ≪≫ eqToIso (congrArg (G ∘ e) (hcastR j))
  exact biprod.mapIso (biproduct.mapIso hL) (biproduct.mapIso hR) ≪≫
    biprodBiproductAddIso H ≪≫ biproductFinEquivIso (finSumFinEquiv.symm.trans e) G

private noncomputable def biprodInterchangeIso {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] (A₁ B₁ A₂ B₂ : C) :
    ((A₁ ⊞ B₁) ⊞ (A₂ ⊞ B₂)) ≅ ((A₁ ⊞ A₂) ⊞ (B₁ ⊞ B₂)) where
  hom := biprod.lift
    (biprod.lift ((biprod.fst : (A₁ ⊞ B₁) ⊞ (A₂ ⊞ B₂) ⟶ _) ≫ biprod.fst)
      ((biprod.snd : (A₁ ⊞ B₁) ⊞ (A₂ ⊞ B₂) ⟶ _) ≫ biprod.fst))
    (biprod.lift ((biprod.fst : (A₁ ⊞ B₁) ⊞ (A₂ ⊞ B₂) ⟶ _) ≫ biprod.snd)
      ((biprod.snd : (A₁ ⊞ B₁) ⊞ (A₂ ⊞ B₂) ⟶ _) ≫ biprod.snd))
  inv := biprod.lift
    (biprod.lift ((biprod.fst : (A₁ ⊞ A₂) ⊞ (B₁ ⊞ B₂) ⟶ _) ≫ biprod.fst)
      ((biprod.snd : (A₁ ⊞ A₂) ⊞ (B₁ ⊞ B₂) ⟶ _) ≫ biprod.fst))
    (biprod.lift ((biprod.fst : (A₁ ⊞ A₂) ⊞ (B₁ ⊞ B₂) ⟶ _) ≫ biprod.snd)
      ((biprod.snd : (A₁ ⊞ A₂) ⊞ (B₁ ⊞ B₂) ⟶ _) ≫ biprod.snd))
  hom_inv_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext <;>
      apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext <;>
      apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp

private noncomputable def intervalModuleEqIso {K : Type u} [Field K] {I J : Set ℝ} (heq : I = J)
    (hI : I.OrdConnected) (hJ : J.OrdConnected) :
    @intervalModule ℝ _ K _ I hI ≅ @intervalModule ℝ _ K _ J hJ := by
  subst heq
  exact eqToIso (congrArg (@intervalModule ℝ _ K _ I) (Subsingleton.elim hI hJ))

private lemma isZero_intervalModule_empty (K : Type u) [Field K] :
    IsZero (intervalModule K (∅ : Set ℝ)) := by
  rw [IsZero.iff_id_eq_zero]
  ext t : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; funext h
  exact False.elim h.down

private noncomputable def interleavingBiprod {K : Type u} [Field K]
    {F₁ F₂ G₁ G₂ : ℝ ⥤ ModuleCat.{u} K} {v : ℝ} {hv : 0 ≤ v}
    (I₁ : Interleaving F₁ G₁ hv) (I₂ : Interleaving F₂ G₂ hv) :
    Interleaving (F₁ ⊞ F₂) (G₁ ⊞ G₂) hv where
  φ t := (biprod.fst : F₁ ⊞ F₂ ⟶ F₁).app t ≫ I₁.φ t ≫ (biprod.inl : G₁ ⟶ G₁ ⊞ G₂).app (t + v) +
    (biprod.snd : F₁ ⊞ F₂ ⟶ F₂).app t ≫ I₂.φ t ≫ (biprod.inr : G₂ ⟶ G₁ ⊞ G₂).app (t + v)
  ψ t := (biprod.fst : G₁ ⊞ G₂ ⟶ G₁).app t ≫ I₁.ψ t ≫ (biprod.inl : F₁ ⟶ F₁ ⊞ F₂).app (t + v) +
    (biprod.snd : G₁ ⊞ G₂ ⟶ G₂).app t ≫ I₂.ψ t ≫ (biprod.inr : F₂ ⟶ F₁ ⊞ F₂).app (t + v)
  naturality_φ h := by
    rw [Preadditive.comp_add, Preadditive.add_comp]
    congr 1
    · rw [(biprod.fst : F₁ ⊞ F₂ ⟶ F₁).naturality_assoc, I₁.naturality_φ_assoc h,
        Category.assoc, Category.assoc, ← (biprod.inl : G₁ ⟶ G₁ ⊞ G₂).naturality]
    · rw [(biprod.snd : F₁ ⊞ F₂ ⟶ F₂).naturality_assoc, I₂.naturality_φ_assoc h,
        Category.assoc, Category.assoc, ← (biprod.inr : G₂ ⟶ G₁ ⊞ G₂).naturality]
  naturality_ψ h := by
    rw [Preadditive.comp_add, Preadditive.add_comp]
    congr 1
    · rw [(biprod.fst : G₁ ⊞ G₂ ⟶ G₁).naturality_assoc, I₁.naturality_ψ_assoc h,
        Category.assoc, Category.assoc, ← (biprod.inl : F₁ ⟶ F₁ ⊞ F₂).naturality]
    · rw [(biprod.snd : G₁ ⊞ G₂ ⟶ G₂).naturality_assoc, I₂.naturality_ψ_assoc h,
        Category.assoc, Category.assoc, ← (biprod.inr : F₂ ⟶ F₁ ⊞ F₂).naturality]
  φ_ψ t := by
    have hinl_fst : (biprod.inl : G₁ ⟶ G₁ ⊞ G₂).app (t + v) ≫
        (biprod.fst : G₁ ⊞ G₂ ⟶ G₁).app (t + v) = 𝟙 _ :=
      congrArg (fun η ↦ η.app (t + v)) (biprod.inl_fst : (biprod.inl : G₁ ⟶ G₁ ⊞ G₂) ≫
        biprod.fst = 𝟙 G₁)
    have hinl_snd : (biprod.inl : G₁ ⟶ G₁ ⊞ G₂).app (t + v) ≫
        (biprod.snd : G₁ ⊞ G₂ ⟶ G₂).app (t + v) = 0 :=
      congrArg (fun η ↦ η.app (t + v)) (biprod.inl_snd : (biprod.inl : G₁ ⟶ G₁ ⊞ G₂) ≫
        biprod.snd = 0)
    have hinr_fst : (biprod.inr : G₂ ⟶ G₁ ⊞ G₂).app (t + v) ≫
        (biprod.fst : G₁ ⊞ G₂ ⟶ G₁).app (t + v) = 0 :=
      congrArg (fun η ↦ η.app (t + v)) (biprod.inr_fst : (biprod.inr : G₂ ⟶ G₁ ⊞ G₂) ≫
        biprod.fst = 0)
    have hinr_snd : (biprod.inr : G₂ ⟶ G₁ ⊞ G₂).app (t + v) ≫
        (biprod.snd : G₁ ⊞ G₂ ⟶ G₂).app (t + v) = 𝟙 _ :=
      congrArg (fun η ↦ η.app (t + v)) (biprod.inr_snd : (biprod.inr : G₂ ⟶ G₁ ⊞ G₂) ≫
        biprod.snd = 𝟙 G₂)
    have htot := congrArg (fun η ↦ η.app (t + v + v))
      (biprod.total : (biprod.fst : F₁ ⊞ F₂ ⟶ F₁) ≫ biprod.inl + biprod.snd ≫ biprod.inr =
        𝟙 (F₁ ⊞ F₂))
    simp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app] at htot
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    simp only [Category.assoc]
    rw [reassoc_of% hinl_fst, reassoc_of% hinl_snd, reassoc_of% hinr_fst, reassoc_of% hinr_snd]
    simp only [Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
    rw [I₁.φ_ψ_assoc, I₂.φ_ψ_assoc, ← (biprod.fst : F₁ ⊞ F₂ ⟶ F₁).naturality_assoc,
      ← (biprod.snd : F₁ ⊞ F₂ ⟶ F₂).naturality_assoc, ← Preadditive.comp_add, htot,
      Category.comp_id]
  ψ_φ t := by
    have hinl_fst : (biprod.inl : F₁ ⟶ F₁ ⊞ F₂).app (t + v) ≫
        (biprod.fst : F₁ ⊞ F₂ ⟶ F₁).app (t + v) = 𝟙 _ :=
      congrArg (fun η ↦ η.app (t + v)) (biprod.inl_fst : (biprod.inl : F₁ ⟶ F₁ ⊞ F₂) ≫
        biprod.fst = 𝟙 F₁)
    have hinl_snd : (biprod.inl : F₁ ⟶ F₁ ⊞ F₂).app (t + v) ≫
        (biprod.snd : F₁ ⊞ F₂ ⟶ F₂).app (t + v) = 0 :=
      congrArg (fun η ↦ η.app (t + v)) (biprod.inl_snd : (biprod.inl : F₁ ⟶ F₁ ⊞ F₂) ≫
        biprod.snd = 0)
    have hinr_fst : (biprod.inr : F₂ ⟶ F₁ ⊞ F₂).app (t + v) ≫
        (biprod.fst : F₁ ⊞ F₂ ⟶ F₁).app (t + v) = 0 :=
      congrArg (fun η ↦ η.app (t + v)) (biprod.inr_fst : (biprod.inr : F₂ ⟶ F₁ ⊞ F₂) ≫
        biprod.fst = 0)
    have hinr_snd : (biprod.inr : F₂ ⟶ F₁ ⊞ F₂).app (t + v) ≫
        (biprod.snd : F₁ ⊞ F₂ ⟶ F₂).app (t + v) = 𝟙 _ :=
      congrArg (fun η ↦ η.app (t + v)) (biprod.inr_snd : (biprod.inr : F₂ ⟶ F₁ ⊞ F₂) ≫
        biprod.snd = 𝟙 F₂)
    have htot := congrArg (fun η ↦ η.app (t + v + v))
      (biprod.total : (biprod.fst : G₁ ⊞ G₂ ⟶ G₁) ≫ biprod.inl + biprod.snd ≫ biprod.inr =
        𝟙 (G₁ ⊞ G₂))
    simp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app] at htot
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    simp only [Category.assoc]
    rw [reassoc_of% hinl_fst, reassoc_of% hinl_snd, reassoc_of% hinr_fst, reassoc_of% hinr_snd]
    simp only [Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
    rw [I₁.ψ_φ_assoc, I₂.ψ_φ_assoc, ← (biprod.fst : G₁ ⊞ G₂ ⟶ G₁).naturality_assoc,
      ← (biprod.snd : G₁ ⊞ G₂ ⟶ G₂).naturality_assoc, ← Preadditive.comp_add, htot,
      Category.comp_id]

private noncomputable def interleavingBiproductFin {K : Type u} [Field K] {m : ℕ}
    {F G : Fin m → ℝ ⥤ ModuleCat.{u} K} {v : ℝ} {hv : 0 ≤ v}
    (I : ∀ i : Fin m, Interleaving (F i) (G i) hv) :
    Interleaving (⨁ F) (⨁ G) hv where
  φ t := ∑ i : Fin m, (biproduct.π F i).app t ≫ (I i).φ t ≫ (biproduct.ι G i).app (t + v)
  ψ t := ∑ i : Fin m, (biproduct.π G i).app t ≫ (I i).ψ t ≫ (biproduct.ι F i).app (t + v)
  naturality_φ h := by
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(biproduct.π F i).naturality_assoc, (I i).naturality_φ_assoc h, Category.assoc,
      Category.assoc, ← (biproduct.ι G i).naturality]
  naturality_ψ h := by
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(biproduct.π G i).naturality_assoc, (I i).naturality_ψ_assoc h, Category.assoc,
      Category.assoc, ← (biproduct.ι F i).naturality]
  φ_ψ t := by
    have htot := congrArg (fun η ↦ η.app (t + v + v))
      (biproduct.total : (∑ i : Fin m, biproduct.π F i ≫ biproduct.ι F i) = 𝟙 (⨁ F))
    simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app] at htot
    rw [Preadditive.sum_comp]
    have hstep : ∀ i : Fin m,
        ((biproduct.π F i).app t ≫ (I i).φ t ≫ (biproduct.ι G i).app (t + v)) ≫
          (∑ j : Fin m, (biproduct.π G j).app (t + v) ≫ (I j).ψ (t + v) ≫
            (biproduct.ι F j).app (t + v + v)) =
          (⨁ F).map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv))) ≫
            (biproduct.π F i).app (t + v + v) ≫ (biproduct.ι F i).app (t + v + v) := by
      intro i
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · simp only [Category.assoc]
        have hself : (biproduct.ι G i).app (t + v) ≫ (biproduct.π G i).app (t + v) = 𝟙 _ :=
          congrArg (fun η ↦ η.app (t + v)) (biproduct.ι_π_self G i)
        rw [reassoc_of% hself, (I i).φ_ψ_assoc, ← (biproduct.π F i).naturality_assoc]
      · intro j _ hji
        simp only [Category.assoc]
        have hne : (biproduct.ι G i).app (t + v) ≫ (biproduct.π G j).app (t + v) = 0 :=
          congrArg (fun η ↦ η.app (t + v)) (biproduct.ι_π_ne G hji.symm)
        rw [reassoc_of% hne, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hstep, ← Preadditive.comp_sum, htot, Category.comp_id]
  ψ_φ t := by
    have htot := congrArg (fun η ↦ η.app (t + v + v))
      (biproduct.total : (∑ i : Fin m, biproduct.π G i ≫ biproduct.ι G i) = 𝟙 (⨁ G))
    simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app] at htot
    rw [Preadditive.sum_comp]
    have hstep : ∀ i : Fin m,
        ((biproduct.π G i).app t ≫ (I i).ψ t ≫ (biproduct.ι F i).app (t + v)) ≫
          (∑ j : Fin m, (biproduct.π F j).app (t + v) ≫ (I j).φ (t + v) ≫
            (biproduct.ι G j).app (t + v + v)) =
          (⨁ G).map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv))) ≫
            (biproduct.π G i).app (t + v + v) ≫ (biproduct.ι G i).app (t + v + v) := by
      intro i
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · simp only [Category.assoc]
        have hself : (biproduct.ι F i).app (t + v) ≫ (biproduct.π F i).app (t + v) = 𝟙 _ :=
          congrArg (fun η ↦ η.app (t + v)) (biproduct.ι_π_self F i)
        rw [reassoc_of% hself, (I i).ψ_φ_assoc, ← (biproduct.π G i).naturality_assoc]
      · intro j _ hji
        simp only [Category.assoc]
        have hne : (biproduct.ι F i).app (t + v) ≫ (biproduct.π F j).app (t + v) = 0 :=
          congrArg (fun η ↦ η.app (t + v)) (biproduct.ι_π_ne F hji.symm)
        rw [reassoc_of% hne, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hstep, ← Preadditive.comp_sum, htot, Category.comp_id]

private lemma realInterleavingDist_eq_zero_of_forall_pos {C : Type*} [Category* C]
    {F G : ℝ ⥤ C}
    (h : ∀ δ : ℝ≥0, 0 < δ →
      Nonempty (Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay δ))) :
    realInterleavingDist F G = 0 := by
  by_contra hne
  have hle : ∀ δ : ℝ≥0, 0 < δ → realInterleavingDist F G ≤ (δ : ℝ≥0∞) := fun δ hδ ↦ by
    obtain ⟨I⟩ := h δ hδ
    exact interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay) I
  have hlt_top : realInterleavingDist F G < ⊤ :=
    (hle 1 zero_lt_one).trans_lt ENNReal.coe_lt_top
  lift realInterleavingDist F G to ℝ≥0 using hlt_top.ne with c
  have hc_pos : 0 < c := pos_iff_ne_zero.mpr fun hc0 ↦ hne (by simp [hc0])
  have hhalf : (c : ℝ≥0∞) ≤ ((c / 2 : ℝ≥0) : ℝ≥0∞) := hle (c / 2) (half_pos hc_pos)
  exact not_lt_of_ge (ENNReal.coe_le_coe.mp hhalf) (NNReal.half_lt_self hc_pos.ne')

private lemma realInterleavingDist_biprod_eq_zero {K : Type u} [Field K]
    {F₁ F₂ G₁ G₂ : ℝ ⥤ ModuleCat.{u} K}
    (h₁ : realInterleavingDist F₁ G₁ = 0) (h₂ : realInterleavingDist F₂ G₂ = 0) :
    realInterleavingDist (F₁ ⊞ F₂) (G₁ ⊞ G₂) = 0 := by
  refine realInterleavingDist_eq_zero_of_forall_pos fun δ hδ ↦ ?_
  have hlt₁ : realInterleavingDist F₁ G₁ < (δ : ℝ≥0∞) := by
    rw [h₁]; exact ENNReal.coe_pos.mpr hδ
  have hlt₂ : realInterleavingDist F₂ G₂ < (δ : ℝ≥0∞) := by
    rw [h₂]; exact ENNReal.coe_pos.mpr hδ
  obtain ⟨I₁⟩ := nonempty_interleaving_of_interleavingDist_lt hlt₁
  obtain ⟨I₂⟩ := nonempty_interleaving_of_interleavingDist_lt hlt₂
  exact ⟨interleavingBiprod I₁ I₂⟩

private noncomputable def intervalShiftHom (K : Type u) [Field K]
    (I J : Set ℝ) [I.OrdConnected] [J.OrdConnected] (v t : ℝ) :
    (intervalModule K I).obj t ⟶ (intervalModule K J).obj (t + v) := by
  classical
  exact ModuleCat.ofHom
    { toFun := fun g _ ↦ if ht : t ∈ I then g ⟨ht⟩ else 0
      map_add' := fun g₁ g₂ ↦ by funext _; split_ifs with ht <;> simp
      map_smul' := fun r g ↦ by funext _; split_ifs with ht <;> simp }

private lemma intervalShiftHom_apply_of_mem (K : Type u) [Field K]
    (I J : Set ℝ) [I.OrdConnected] [J.OrdConnected] {v t : ℝ} (ht : t ∈ I)
    (g : (intervalModule K I).obj t) (h : PLift (t + v ∈ J)) :
    (intervalShiftHom K I J v t).hom g h = g ⟨ht⟩ := by
  classical
  change (if ht' : t ∈ I then g ⟨ht'⟩ else 0) = g ⟨ht⟩
  simp only [ht, ↓reduceDIte]

private lemma intervalShiftHom_eq_zero_of_notMem (K : Type u) [Field K]
    (I J : Set ℝ) [I.OrdConnected] [J.OrdConnected] {v t : ℝ} (ht : t ∉ I)
    (g : (intervalModule K I).obj t) :
    (intervalShiftHom K I J v t).hom g = 0 := by
  classical
  funext h
  change (if ht' : t ∈ I then g ⟨ht'⟩ else 0) = 0
  simp only [ht, ↓reduceDIte]

private lemma intervalShiftHom_apply_of_notMem (K : Type u) [Field K]
    (I J : Set ℝ) [I.OrdConnected] [J.OrdConnected] {v t : ℝ} (ht : t ∉ I)
    (g : (intervalModule K I).obj t) (h : PLift (t + v ∈ J)) :
    (intervalShiftHom K I J v t).hom g h = 0 := by
  rw [intervalShiftHom_eq_zero_of_notMem K I J ht g]; rfl

private noncomputable def intervalInterleavingOfConds (K : Type u) [Field K]
    (I J : Set ℝ) [I.OrdConnected] [J.OrdConnected] {v : ℝ} (hv : 0 ≤ v)
    (hφ₁ : ∀ ⦃s t : ℝ⦄, s ≤ t → s ∈ I → t ∈ I → t + v ∈ J → s + v ∈ J)
    (hφ₂ : ∀ ⦃s t : ℝ⦄, s ≤ t → s ∈ I → s + v ∈ J → t + v ∈ J → t ∈ I)
    (hψ₁ : ∀ ⦃s t : ℝ⦄, s ≤ t → s ∈ J → t ∈ J → t + v ∈ I → s + v ∈ I)
    (hψ₂ : ∀ ⦃s t : ℝ⦄, s ≤ t → s ∈ J → s + v ∈ I → t + v ∈ I → t ∈ J)
    (hφψ : ∀ ⦃t : ℝ⦄, t ∈ I → t + v + v ∈ I → t + v ∈ J)
    (hψφ : ∀ ⦃t : ℝ⦄, t ∈ J → t + v + v ∈ J → t + v ∈ I) :
    Interleaving (intervalModule K I) (intervalModule K J) hv where
  φ t := intervalShiftHom K I J v t
  ψ t := intervalShiftHom K J I v t
  naturality_φ {s t} h := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro g; funext ⟨htv⟩
    change (intervalShiftHom K I J v t).hom (((intervalModule K I).map (homOfLE h)).hom g) ⟨htv⟩ =
      (((intervalModule K J).map (homOfLE (add_le_add_left h v))).hom
        ((intervalShiftHom K I J v s).hom g)) ⟨htv⟩
    by_cases hs : s ∈ I
    · by_cases ht : t ∈ I
      · have hsv : s + v ∈ J := hφ₁ h hs ht htv
        rw [intervalShiftHom_apply_of_mem K I J ht,
          intervalModule_map_apply_of_mem K (homOfLE h) hs ⟨ht⟩ g,
          intervalModule_map_apply_of_mem K (homOfLE (add_le_add_left h v)) hsv ⟨htv⟩,
          intervalShiftHom_apply_of_mem K I J hs]
      · have hnsv : s + v ∉ J := fun hsv ↦ ht (hφ₂ h hs hsv htv)
        rw [intervalShiftHom_apply_of_notMem K I J ht,
          intervalModule_map_eq_zero_of_notMem_left K (homOfLE (add_le_add_left h v)) hnsv]
        rfl
    · rw [intervalShiftHom_eq_zero_of_notMem K I J hs g, map_zero]
      by_cases ht : t ∈ I
      · rw [intervalShiftHom_apply_of_mem K I J ht,
          intervalModule_map_eq_zero_of_notMem_left K (homOfLE h) hs]
        rfl
      · rw [intervalShiftHom_apply_of_notMem K I J ht]; rfl
  naturality_ψ {s t} h := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro g; funext ⟨htv⟩
    change (intervalShiftHom K J I v t).hom (((intervalModule K J).map (homOfLE h)).hom g) ⟨htv⟩ =
      (((intervalModule K I).map (homOfLE (add_le_add_left h v))).hom
        ((intervalShiftHom K J I v s).hom g)) ⟨htv⟩
    by_cases hs : s ∈ J
    · by_cases ht : t ∈ J
      · have hsv : s + v ∈ I := hψ₁ h hs ht htv
        rw [intervalShiftHom_apply_of_mem K J I ht,
          intervalModule_map_apply_of_mem K (homOfLE h) hs ⟨ht⟩ g,
          intervalModule_map_apply_of_mem K (homOfLE (add_le_add_left h v)) hsv ⟨htv⟩,
          intervalShiftHom_apply_of_mem K J I hs]
      · have hnsv : s + v ∉ I := fun hsv ↦ ht (hψ₂ h hs hsv htv)
        rw [intervalShiftHom_apply_of_notMem K J I ht,
          intervalModule_map_eq_zero_of_notMem_left K (homOfLE (add_le_add_left h v)) hnsv]
        rfl
    · rw [intervalShiftHom_eq_zero_of_notMem K J I hs g, map_zero]
      by_cases ht : t ∈ J
      · rw [intervalShiftHom_apply_of_mem K J I ht,
          intervalModule_map_eq_zero_of_notMem_left K (homOfLE h) hs]
        rfl
      · rw [intervalShiftHom_apply_of_notMem K J I ht]; rfl
  φ_ψ t := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro g; funext ⟨ht2v⟩
    change (intervalShiftHom K J I v (t + v)).hom
        ((intervalShiftHom K I J v t).hom g) ⟨ht2v⟩ =
      (((intervalModule K I).map
        (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))).hom g) ⟨ht2v⟩
    by_cases ht : t ∈ I
    · have htv : t + v ∈ J := hφψ ht ht2v
      rw [intervalShiftHom_apply_of_mem K J I htv, intervalShiftHom_apply_of_mem K I J ht,
        intervalModule_map_apply_of_mem K _ ht ⟨ht2v⟩ g]
    · rw [intervalShiftHom_eq_zero_of_notMem K I J ht g, map_zero,
        intervalModule_map_eq_zero_of_notMem_left K _ ht]
      rfl
  ψ_φ t := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro g; funext ⟨ht2v⟩
    change (intervalShiftHom K I J v (t + v)).hom
        ((intervalShiftHom K J I v t).hom g) ⟨ht2v⟩ =
      (((intervalModule K J).map
        (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))).hom g) ⟨ht2v⟩
    by_cases ht : t ∈ J
    · have htv : t + v ∈ I := hψφ ht ht2v
      rw [intervalShiftHom_apply_of_mem K I J htv, intervalShiftHom_apply_of_mem K J I ht,
        intervalModule_map_apply_of_mem K _ ht ⟨ht2v⟩ g]
    · rw [intervalShiftHom_eq_zero_of_notMem K J I ht g, map_zero,
        intervalModule_map_eq_zero_of_notMem_left K _ ht]
      rfl

/-! ### Endpoint standardization and canonical diagram models -/

private lemma realInterleavingDist_ephemeral_empty (K : Type u) [Field K]
    (I : Set ℝ) [I.OrdConnected] (hnt : ¬ ∃ x ∈ I, ∃ y ∈ I, x < y) :
    realInterleavingDist (intervalModule K I) (intervalModule K (∅ : Set ℝ)) = 0 := by
  refine realInterleavingDist_eq_zero_of_forall_pos fun δ hδ ↦ ⟨?_⟩
  have hv : 0 < Preorder.realShiftRay δ := NNReal.coe_pos.mpr hδ
  exact intervalInterleavingOfConds K I ∅
    (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)
    (fun _ _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ False.elim h)
    (fun _ _ _ h ↦ False.elim h) (fun _ _ _ h ↦ False.elim h)
    (fun t ht ht2 ↦ False.elim (hnt ⟨t, ht, t + _ + _, ht2, by linarith⟩))
    (fun _ h ↦ False.elim h)

private lemma realInterleavingDist_bddAbove_Ico (K : Type u) [Field K]
    (I : Set ℝ) [hI : I.OrdConnected] (hb : BddBelow I) (ha : BddAbove I)
    (hnt : ∃ x ∈ I, ∃ y ∈ I, x < y) :
    realInterleavingDist (intervalModule K I)
      (intervalModule K (Set.Ico (sInf I) (sSup I))) = 0 := by
  have hIne : I.Nonempty := let ⟨x, hx, _⟩ := hnt; ⟨x, hx⟩
  have hmem_of_lt : ∀ u : ℝ, sInf I < u → u < sSup I → u ∈ I := fun u h1 h2 ↦ by
    obtain ⟨x, hxI, hxu⟩ := exists_lt_of_csInf_lt hIne h1
    obtain ⟨y, hyI, huy⟩ := exists_lt_of_lt_csSup hIne h2
    exact hI.out hxI hyI ⟨hxu.le, huy.le⟩
  refine realInterleavingDist_eq_zero_of_forall_pos fun δ hδ ↦ ⟨?_⟩
  have hv : 0 < Preorder.realShiftRay δ := NNReal.coe_pos.mpr hδ
  refine intervalInterleavingOfConds K I (Set.Ico (sInf I) (sSup I))
    (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) ?_ ?_ ?_ ?_ ?_ ?_
  · intro s t hst hs _ htv
    exact ⟨(csInf_le hb hs).trans (by linarith), by linarith [htv.2]⟩
  · intro s t hst hs _ htv
    rcases hst.eq_or_lt with rfl | hlt
    · exact hs
    · exact hmem_of_lt t ((csInf_le hb hs).trans_lt hlt) (by linarith [htv.2])
  · intro s t hst hs _ htv
    have htv_le : t + Preorder.realShiftRay δ ≤ sSup I := le_csSup ha htv
    have hle : s + Preorder.realShiftRay δ ≤ sSup I := by linarith
    rcases hle.eq_or_lt with heq | hlt
    · have hst_eq : s + Preorder.realShiftRay δ = t + Preorder.realShiftRay δ := by linarith
      rwa [hst_eq]
    · exact hmem_of_lt _ (by linarith [hs.1]) hlt
  · intro s t hst hs _ htv
    exact ⟨hs.1.trans hst, by linarith [le_csSup ha htv]⟩
  · intro t ht ht2
    exact ⟨(csInf_le hb ht).trans (by linarith), by linarith [le_csSup ha ht2]⟩
  · intro t ht ht2
    exact hmem_of_lt _ (by linarith [ht.1]) (by linarith [ht2.2])

private lemma realInterleavingDist_notBddAbove_Ici (K : Type u) [Field K]
    (I : Set ℝ) [hI : I.OrdConnected] (hb : BddBelow I) (ha : ¬ BddAbove I)
    (hnt : ∃ x ∈ I, ∃ y ∈ I, x < y) :
    realInterleavingDist (intervalModule K I) (intervalModule K (Set.Ici (sInf I))) = 0 := by
  have hIne : I.Nonempty := let ⟨x, hx, _⟩ := hnt; ⟨x, hx⟩
  have hmem_of_lt : ∀ u : ℝ, sInf I < u → u ∈ I := fun u h1 ↦ by
    obtain ⟨x, hxI, hxu⟩ := exists_lt_of_csInf_lt hIne h1
    obtain ⟨y, hyI, huy⟩ := not_bddAbove_iff.mp ha u
    exact hI.out hxI hyI ⟨hxu.le, huy.le⟩
  refine realInterleavingDist_eq_zero_of_forall_pos fun δ hδ ↦ ⟨?_⟩
  have hv : 0 < Preorder.realShiftRay δ := NNReal.coe_pos.mpr hδ
  exact intervalInterleavingOfConds K I (Set.Ici (sInf I))
    (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)
    (fun s _ _ hs _ _ ↦ Set.mem_Ici.mpr ((csInf_le hb hs).trans (by linarith)))
    (fun s t hst hs _ _ ↦ by
      rcases hst.eq_or_lt with rfl | hlt
      · exact hs
      · exact hmem_of_lt t ((csInf_le hb hs).trans_lt hlt))
    (fun s _ _ hs _ _ ↦ hmem_of_lt _ (by linarith [Set.mem_Ici.mp hs]))
    (fun s t hst hs _ _ ↦ Set.mem_Ici.mpr ((Set.mem_Ici.mp hs).trans hst))
    (fun t ht _ ↦ Set.mem_Ici.mpr ((csInf_le hb ht).trans (by linarith)))
    (fun t ht _ ↦ hmem_of_lt _ (by linarith [Set.mem_Ici.mp ht]))

private noncomputable def diagramModel (K : Type u) [Field K]
    (D : AlgebraicTopology.ExtendedPersistenceDiagram) : ℝ ⥤ ModuleCat.{u} K :=
  (⨁ fun i : Fin D.toPersistenceDiagram.card ↦
    intervalModule K (Set.Ico (D.toPersistenceDiagram.toFamily i).1
      (D.toPersistenceDiagram.toFamily i).2)) ⊞
  (⨁ fun i : Fin D.essentialCard ↦
    intervalModule K (Set.Ici (D.toEssentialFamily i)))

private lemma isZero_diagramModel_zero (K : Type u) [Field K] :
    IsZero (diagramModel K 0) := by
  let D0 : AlgebraicTopology.ExtendedPersistenceDiagram := 0
  have h1 : D0.toPersistenceDiagram.card = 0 := by
    simp [D0, AlgebraicTopology.ExtendedPersistenceDiagram.zero_eq_empty]
  have h2 : D0.essentialCard = 0 := by
    simp [D0, AlgebraicTopology.ExtendedPersistenceDiagram.zero_eq_empty]
  have hz1 : IsZero (⨁ fun i : Fin D0.toPersistenceDiagram.card ↦
      intervalModule K (Set.Ico (D0.toPersistenceDiagram.toFamily i).1
        (D0.toPersistenceDiagram.toFamily i).2)) := isZero_biproduct_of_card_eq_zero h1 _
  have hz2 : IsZero (⨁ fun i : Fin D0.essentialCard ↦
      intervalModule K (Set.Ici (D0.toEssentialFamily i))) := isZero_biproduct_of_card_eq_zero h2 _
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext'
  · exact hz1.eq_of_src _ _
  · exact hz2.eq_of_src _ _

private noncomputable def biproductFinOneIso {C : Type*} [Category* C] [Preadditive C]
    (F : Fin 1 → C) : (⨁ F) ≅ F 0 where
  hom := biproduct.desc fun i ↦ eqToHom (congrArg F (Fin.eq_zero i))
  inv := biproduct.ι F 0
  hom_inv_id := by
    apply biproduct.hom_ext'; intro i
    rcases Fin.eq_zero i with rfl; simp
  inv_hom_id := by simp

private noncomputable def biprodZeroRightIso {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] (A Z : C) (hZ : IsZero Z) : (A ⊞ Z) ≅ A where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext'
    · simp
    · exact hZ.eq_of_src _ _
  inv_hom_id := biprod.inl_fst

private noncomputable def biprodZeroLeftIso {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] (Z B : C) (hZ : IsZero Z) : (Z ⊞ B) ≅ B where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext'
    · exact hZ.eq_of_src _ _
    · simp
  inv_hom_id := biprod.inr_snd

private noncomputable def diagramModelSingletonCoeIso (K : Type u) [Field K]
    (b d : ℝ) (hlt : (b : WithTop ℝ) < (d : WithTop ℝ)) :
    diagramModel K (AlgebraicTopology.ExtendedPersistenceDiagram.singleton (b, (d : WithTop ℝ))
      hlt) ≅ intervalModule K (Set.Ico b d) := by
  let D := AlgebraicTopology.ExtendedPersistenceDiagram.singleton (b, (d : WithTop ℝ)) hlt
  have hfin : D.finitePoints = {(b, d)} := by
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.finitePoints_def,
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton_points, ← Multiset.cons_zero,
      Multiset.filterMap_cons, Multiset.filterMap_zero]
    rfl
  have hess : D.essentialBirths = 0 := by
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.essentialBirths_def,
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton_points, ← Multiset.cons_zero,
      Multiset.filterMap_cons, Multiset.filterMap_zero]
    rfl
  have hc1 : D.toPersistenceDiagram.card = 1 := by
    rw [PaperLib.AlgebraicTopology.PersistenceDiagram.card_def,
      AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points, hfin,
      Multiset.card_singleton]
  have hc2 : D.essentialCard = 0 := by
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.essentialCard_def, hess, Multiset.card_zero]
  have hpt : ∀ i : Fin D.toPersistenceDiagram.card,
      D.toPersistenceDiagram.toFamily i = (b, d) := fun i ↦ by
    have hmem := D.toPersistenceDiagram.toFamily_mem i
    rw [PaperLib.AlgebraicTopology.PersistenceDiagram.mem_iff,
      AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points, hfin,
      Multiset.mem_singleton] at hmem
    exact hmem
  have hz2 : IsZero (⨁ fun i : Fin D.essentialCard ↦
      intervalModule K (Set.Ici (D.toEssentialFamily i))) :=
    isZero_biproduct_of_card_eq_zero hc2 _
  refine biprodZeroRightIso _ _ hz2 ≪≫ (biproductFinEquivIso (finCongr hc1.symm) _).symm ≪≫
    biproductFinOneIso _ ≪≫ ?_
  have heq := hpt (finCongr hc1.symm 0)
  exact intervalModuleEqIso (by rw [heq]) inferInstance inferInstance

private noncomputable def diagramModelSingletonTopIso (K : Type u) [Field K] (b : ℝ) :
    diagramModel K (AlgebraicTopology.ExtendedPersistenceDiagram.singleton (b, ⊤)
      (WithTop.coe_lt_top b)) ≅ intervalModule K (Set.Ici b) := by
  let D := AlgebraicTopology.ExtendedPersistenceDiagram.singleton (b, ⊤) (WithTop.coe_lt_top b)
  have hfin : D.finitePoints = 0 := by
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.finitePoints_def,
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton_points, ← Multiset.cons_zero,
      Multiset.filterMap_cons, Multiset.filterMap_zero]
    rfl
  have hess : D.essentialBirths = {b} := by
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.essentialBirths_def,
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton_points, ← Multiset.cons_zero,
      Multiset.filterMap_cons, Multiset.filterMap_zero]
    rfl
  have hc1 : D.toPersistenceDiagram.card = 0 := by
    rw [PaperLib.AlgebraicTopology.PersistenceDiagram.card_def,
      AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points, hfin,
      Multiset.card_zero]
  have hc2 : D.essentialCard = 1 := by
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.essentialCard_def, hess,
      Multiset.card_singleton]
  have hpt : ∀ i : Fin D.essentialCard, D.toEssentialFamily i = b := fun i ↦ by
    have hmem := D.toEssentialFamily_mem i
    rwa [hess, Multiset.mem_singleton] at hmem
  have hz1 : IsZero (⨁ fun i : Fin D.toPersistenceDiagram.card ↦
      intervalModule K (Set.Ico (D.toPersistenceDiagram.toFamily i).1
        (D.toPersistenceDiagram.toFamily i).2)) :=
    isZero_biproduct_of_card_eq_zero hc1 _
  refine biprodZeroLeftIso _ _ hz1 ≪≫ (biproductFinEquivIso (finCongr hc2.symm) _).symm ≪≫
    biproductFinOneIso _ ≪≫ ?_
  have heq := hpt (finCongr hc2.symm 0)
  exact intervalModuleEqIso (by rw [heq]) inferInstance inferInstance

private lemma occCount_sum_elim {m₁ m₂ : ℕ} {S : Type}
    (f : Fin m₁ → S) (g : Fin m₂ → S) (y : S) :
    Function.occCount (Sum.elim f g) y = Function.occCount f y + Function.occCount g y := by
  classical
  have hcount : ∀ {γ : Type} [Fintype γ] (h : γ → S),
      Function.occCount h y = ∑ x : γ, if y = h x then 1 else 0 := by
    intro γ _ h
    rw [Function.occCount_eq_count_map_univ, Multiset.count_map, ← Finset.filter_val,
      ← Finset.card_def, Finset.card_filter]
  rw [hcount (Sum.elim f g), hcount f, hcount g, Fintype.sum_sum_type]
  rfl

private noncomputable def diagramModelAddIso (K : Type u) [Field K]
    (D₁ D₂ : AlgebraicTopology.ExtendedPersistenceDiagram) :
    (diagramModel K D₁ ⊞ diagramModel K D₂) ≅ diagramModel K (D₁ + D₂) := by
  have hexFin := Function.exists_equiv_of_occCount_eq
    (u := Sum.elim D₁.toPersistenceDiagram.toFamily D₂.toPersistenceDiagram.toFamily)
    (v := (D₁ + D₂).toPersistenceDiagram.toFamily) fun y ↦ by
      classical
      rw [occCount_sum_elim, Function.occCount_eq_count_map_univ,
        Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ,
        D₁.toPersistenceDiagram.multiset_map_toFamily,
        D₂.toPersistenceDiagram.multiset_map_toFamily,
        (D₁ + D₂).toPersistenceDiagram.multiset_map_toFamily]
      simp
  let eFin := hexFin.choose
  have heFin := hexFin.choose_spec
  have hexEss := Function.exists_equiv_of_occCount_eq
    (u := Sum.elim D₁.toEssentialFamily D₂.toEssentialFamily)
    (v := (D₁ + D₂).toEssentialFamily) fun y ↦ by
      classical
      rw [occCount_sum_elim, Function.occCount_eq_count_map_univ,
        Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ,
        D₁.multiset_map_toEssentialFamily, D₂.multiset_map_toEssentialFamily,
        (D₁ + D₂).multiset_map_toEssentialFamily]
      simp
  let eEss := hexEss.choose
  have heEss := hexEss.choose_spec
  have isoFin := biprodBiproductSumEquivIso
    (fun i ↦ intervalModule K (Set.Ico (D₁.toPersistenceDiagram.toFamily i).1
      (D₁.toPersistenceDiagram.toFamily i).2))
    (fun j ↦ intervalModule K (Set.Ico (D₂.toPersistenceDiagram.toFamily j).1
      (D₂.toPersistenceDiagram.toFamily j).2))
    (fun k ↦ intervalModule K (Set.Ico ((D₁ + D₂).toPersistenceDiagram.toFamily k).1
      ((D₁ + D₂).toPersistenceDiagram.toFamily k).2))
    eFin
    (fun i ↦ intervalModuleEqIso (by
        have hi := congrFun heFin (Sum.inl i)
        simp only [Function.comp_apply, Sum.elim_inl] at hi; rw [hi]) inferInstance inferInstance)
    (fun j ↦ intervalModuleEqIso (by
        have hj := congrFun heFin (Sum.inr j)
        simp only [Function.comp_apply, Sum.elim_inr] at hj; rw [hj]) inferInstance inferInstance)
  have isoEss := biprodBiproductSumEquivIso
    (fun i ↦ intervalModule K (Set.Ici (D₁.toEssentialFamily i)))
    (fun j ↦ intervalModule K (Set.Ici (D₂.toEssentialFamily j)))
    (fun k ↦ intervalModule K (Set.Ici ((D₁ + D₂).toEssentialFamily k)))
    eEss
    (fun i ↦ intervalModuleEqIso (by
        have hi := congrFun heEss (Sum.inl i)
        simp only [Function.comp_apply, Sum.elim_inl] at hi; rw [hi]) inferInstance inferInstance)
    (fun j ↦ intervalModuleEqIso (by
        have hj := congrFun heEss (Sum.inr j)
        simp only [Function.comp_apply, Sum.elim_inr] at hj; rw [hj]) inferInstance inferInstance)
  exact biprodInterchangeIso _ _ _ _ ≪≫ biprod.mapIso isoFin isoEss

private lemma realInterleavingDist_intervalModule_diagramModel (K : Type u) [Field K]
    (I : Set ℝ) [I.OrdConnected] (hb : BddBelow I) :
    realInterleavingDist (intervalModule K I) (diagramModel K (intervalDiagram I)) = 0 := by
  by_cases hnt : ∃ x ∈ I, ∃ y ∈ I, x < y
  · by_cases ha : BddAbove I
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      have hlt : ((sInf I : ℝ) : WithTop ℝ) < ((sSup I : ℝ) : WithTop ℝ) :=
        WithTop.coe_lt_coe.mpr ((csInf_le hb hx).trans_lt (hxy.trans_le (le_csSup ha hy)))
      rw [intervalDiagram_of_bddAbove hb ha ⟨x, hx, y, hy, hxy⟩ hlt]
      refine nonpos_iff_eq_zero.mp ?_
      refine (realInterleavingDist_triangle _ (intervalModule K (Set.Ico (sInf I) (sSup I)))
        _).trans ?_
      rw [realInterleavingDist_bddAbove_Ico K I hb ha ⟨x, hx, y, hy, hxy⟩,
        realInterleavingDist_eq_zero_of_iso (diagramModelSingletonCoeIso K _ _ hlt).symm, add_zero]
    · rw [intervalDiagram_of_not_bddAbove hb ha hnt]
      refine nonpos_iff_eq_zero.mp ?_
      refine (realInterleavingDist_triangle _ (intervalModule K (Set.Ici (sInf I))) _).trans ?_
      rw [realInterleavingDist_notBddAbove_Ici K I hb ha hnt,
        realInterleavingDist_eq_zero_of_iso (diagramModelSingletonTopIso K _).symm, add_zero]
  · have hcond : ¬ (BddBelow I ∧ ∃ x ∈ I, ∃ y ∈ I, x < y) := fun h ↦ hnt h.2
    rw [intervalDiagram_eq_zero_of_not_nontrivial hcond]
    refine nonpos_iff_eq_zero.mp ?_
    refine (realInterleavingDist_triangle _ (intervalModule K (∅ : Set ℝ)) _).trans ?_
    have e0 : intervalModule K (∅ : Set ℝ) ≅ diagramModel K 0 :=
      (isZero_intervalModule_empty K).iso (isZero_diagramModel_zero K)
    rw [realInterleavingDist_ephemeral_empty K I hnt, realInterleavingDist_eq_zero_of_iso e0,
      add_zero]

private lemma bddBelow_of_iso_biproduct_intervalModule {K : Type u} [Field K]
    {M : ℝ ⥤ ModuleCat.{u} K} (hbM : IsBoundedBelowPersistenceModule M)
    {m : ℕ} {I : Fin m → Set ℝ} (hI : ∀ i, (I i).OrdConnected)
    (e : M ≅ ⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i)) (i : Fin m) :
    BddBelow (I i) := by
  rcases isBoundedBelowPersistenceModule_iff.mp (hbM.ofIso e) with ⟨t₀, ht₀⟩
  refine ⟨t₀, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  let F : Fin m → ℝ ⥤ ModuleCat.{u} K := fun j ↦ @intervalModule ℝ _ K _ (I j) (hI j)
  have hsub := ht₀ x hlt
  have hnt : Nontrivial ((F i).obj x) :=
    (@intervalModuleObjLinearEquiv ℝ _ K _ (I i) (hI i) x hx).symm.injective.nontrivial
  obtain ⟨u, v, huv⟩ := exists_pair_ne ((F i).obj x)
  have h1 := congrArg (fun η ↦ (η.app x).hom) (biproduct.ι_π_self F i)
  have hu := LinearMap.congr_fun h1 u
  have hv := LinearMap.congr_fun h1 v
  simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply] at hu hv
  have heq : ((biproduct.ι F i).app x).hom u = ((biproduct.ι F i).app x).hom v :=
    Subsingleton.elim _ _
  exact huv (hu.symm.trans ((congrArg ((biproduct.π F i).app x).hom heq).trans hv))

private lemma realInterleavingDist_biproduct_diagramModel (K : Type u) [Field K] :
    ∀ (m : ℕ) (I : Fin m → Set ℝ) (hI : ∀ i, (I i).OrdConnected), (∀ i, BddBelow (I i)) →
      realInterleavingDist (⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i))
        (diagramModel K (∑ i : Fin m, intervalDiagram (I i))) = 0
  | 0, I, hI, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact realInterleavingDist_eq_zero_of_iso
      ((isZero_biproduct_fin_zero _).iso (isZero_diagramModel_zero K))
  | m + 1, I, hI, hb => by
    let F : Fin (m + 1) → ℝ ⥤ ModuleCat.{u} K := fun i ↦ @intervalModule ℝ _ K _ (I i) (hI i)
    have ih := realInterleavingDist_biproduct_diagramModel K m (fun j ↦ I j.succ)
      (fun j ↦ hI j.succ) (fun j ↦ hb j.succ)
    have h0 := @realInterleavingDist_intervalModule_diagramModel K _ (I 0) (hI 0) (hb 0)
    have hsum : (∑ i : Fin (m + 1), intervalDiagram (I i)) =
        intervalDiagram (I 0) + ∑ j : Fin m, intervalDiagram (I j.succ) := Fin.sum_univ_succ _
    refine nonpos_iff_eq_zero.mp ?_
    refine (realInterleavingDist_triangle _ (F 0 ⊞ ⨁ fun j : Fin m ↦ F j.succ) _).trans ?_
    rw [realInterleavingDist_eq_zero_of_iso (biprodBiproductSuccIso F).symm, zero_add]
    refine (realInterleavingDist_triangle _
      (diagramModel K (intervalDiagram (I 0)) ⊞
        diagramModel K (∑ j : Fin m, intervalDiagram (I j.succ))) _).trans ?_
    rw [realInterleavingDist_biprod_eq_zero h0 ih, zero_add, hsum]
    exact (realInterleavingDist_eq_zero_of_iso (diagramModelAddIso K _ _)).le

private lemma realInterleavingDist_tameBarcode_diagramModel (K : Type u) [Field K]
    {M : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M) :
    realInterleavingDist M (diagramModel K (tameBarcode M hM hbM)) = 0 := by
  have hM' := hM
  rw [isFiniteTypePersistenceModule_def] at hM'
  rcases hM' with ⟨m, I, hI, ⟨e⟩⟩
  have hb : ∀ i : Fin m, BddBelow (I i) := bddBelow_of_iso_biproduct_intervalModule hbM hI e
  rw [tameBarcode_eq_sum_of_iso hM hbM hI e]
  refine nonpos_iff_eq_zero.mp ?_
  refine (realInterleavingDist_triangle _
    (⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i)) _).trans ?_
  rw [realInterleavingDist_eq_zero_of_iso e, zero_add,
    realInterleavingDist_biproduct_diagramModel K m I hI hb]

/-! ### Converse stability under standard Lean axioms -/

private noncomputable def interleavingIntervalModuleIcoOfDistLe (K : Type u) [Field K]
    {p q : ℝ × ℝ} {δ : ℝ≥0} (hdist : dist p q ≤ (δ : ℝ)) :
    Interleaving (intervalModule K (Set.Ico p.1 p.2)) (intervalModule K (Set.Ico q.1 q.2))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hdist
  obtain ⟨⟨h1L, h1R⟩, ⟨h2L, h2R⟩⟩ := abs_sub_le_iff.mp hdist.1, abs_sub_le_iff.mp hdist.2
  exact intervalInterleavingOfConds K (Set.Ico p.1 p.2) (Set.Ico q.1 q.2)
    (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)
    (fun s t hst hs _ htv ↦ ⟨by simp only [Preorder.realShiftRay_apply] at *; linarith [hs.1],
      by simp only [Preorder.realShiftRay_apply] at *; linarith [htv.2]⟩)
    (fun s t hst hs _ htv ↦ ⟨hs.1.trans hst,
      by simp only [Preorder.realShiftRay_apply] at *; linarith [htv.2]⟩)
    (fun s t hst hs _ htv ↦ ⟨by simp only [Preorder.realShiftRay_apply] at *; linarith [hs.1],
      by simp only [Preorder.realShiftRay_apply] at *; linarith [htv.2]⟩)
    (fun s t hst hs _ htv ↦ ⟨hs.1.trans hst,
      by simp only [Preorder.realShiftRay_apply] at *; linarith [htv.2]⟩)
    (fun t ht ht2 ↦ ⟨by simp only [Preorder.realShiftRay_apply] at *; linarith [ht.1],
      by simp only [Preorder.realShiftRay_apply] at *; linarith [ht2.2]⟩)
    (fun t ht ht2 ↦ ⟨by simp only [Preorder.realShiftRay_apply] at *; linarith [ht.1],
      by simp only [Preorder.realShiftRay_apply] at *; linarith [ht2.2]⟩)

private noncomputable def interleavingIntervalModuleIciOfDistLe (K : Type u) [Field K]
    {b₁ b₂ : ℝ} {δ : ℝ≥0} (hdist : ‖b₁ - b₂‖ ≤ (δ : ℝ)) :
    Interleaving (intervalModule K (Set.Ici b₁)) (intervalModule K (Set.Ici b₂))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) := by
  rw [Real.norm_eq_abs] at hdist
  obtain ⟨hL, hR⟩ := abs_sub_le_iff.mp hdist
  exact intervalInterleavingOfConds K (Set.Ici b₁) (Set.Ici b₂)
    (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)
    (fun s _ _ hs _ _ ↦ Set.mem_Ici.mpr
      (by simp only [Preorder.realShiftRay_apply]; linarith [Set.mem_Ici.mp hs]))
    (fun s t hst hs _ _ ↦ Set.mem_Ici.mpr ((Set.mem_Ici.mp hs).trans hst))
    (fun s _ _ hs _ _ ↦ Set.mem_Ici.mpr
      (by simp only [Preorder.realShiftRay_apply]; linarith [Set.mem_Ici.mp hs]))
    (fun s t hst hs _ _ ↦ Set.mem_Ici.mpr ((Set.mem_Ici.mp hs).trans hst))
    (fun t ht _ ↦ Set.mem_Ici.mpr
      (by simp only [Preorder.realShiftRay_apply]; linarith [Set.mem_Ici.mp ht]))
    (fun t ht _ ↦ Set.mem_Ici.mpr
      (by simp only [Preorder.realShiftRay_apply]; linarith [Set.mem_Ici.mp ht]))

private lemma isZero_biproduct_of_forall_isZero {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {m : ℕ} (F : Fin m → C) (h0 : ∀ i, IsZero (F i)) : IsZero (⨁ F) := by
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext'; intro i
  exact (h0 i).eq_of_src _ _

private lemma realInterleavingDist_diagramModel_le (K : Type u) [Field K]
    (D₁ D₂ : AlgebraicTopology.ExtendedPersistenceDiagram) :
    realInterleavingDist (diagramModel K D₁) (diagramModel K D₂) ≤
      AlgebraicTopology.extendedBottleneckDist D₁ D₂ := by
  by_cases hcard : D₁.essentialCard = D₂.essentialCard
  · generalize hdist : AlgebraicTopology.extendedBottleneckDist D₁ D₂ = d
    have hne_top : d ≠ ⊤ := by
      rw [← hdist]
      exact fun ht ↦
        (AlgebraicTopology.extendedBottleneckDist_eq_top_iff_essentialCard_ne.mp ht) hcard
    lift d to ℝ≥0 using hne_top with δ
    have hle_real : AlgebraicTopology.extendedBottleneckDist D₁ D₂ ≤ ENNReal.ofReal (δ : ℝ) := by
      rw [hdist, ENNReal.ofReal_coe_nnreal]
    obtain ⟨_, hb, σ, hσ⟩ :=
      (AlgebraicTopology.extendedBottleneckDist_le_ofReal_iff δ.coe_nonneg).mp hle_real
    obtain ⟨m, hm⟩ := PaperLib.AlgebraicTopology.exists_pequiv_bottleneckMatchingCost_eq
      D₁.toPersistenceDiagram D₂.toPersistenceDiagram
    let γ := PaperLib.AlgebraicTopology.PaddedBijection.ofPEquiv
      D₁.toPersistenceDiagram D₂.toPersistenceDiagram m
    have hγ : γ.bottleneckCost ≤ (δ : ℝ) := by
      rw [PaperLib.AlgebraicTopology.PaddedBijection.ofPEquiv_bottleneckCost, hm]; exact hb
    let padL : Fin γ.leftPadCount → ℝ ⥤ ModuleCat.{u} K :=
      fun l ↦ intervalModule K (Set.Ico (γ.leftPad l).1 (γ.leftPad l).2)
    let padR : Fin γ.rightPadCount → ℝ ⥤ ModuleCat.{u} K :=
      fun r ↦ intervalModule K (Set.Ico (γ.rightPad r).1 (γ.rightPad r).2)
    have hzL : IsZero (⨁ padL) := isZero_biproduct_of_forall_isZero padL fun l ↦ by
      have hdiag : (γ.leftPad l).1 = (γ.leftPad l).2 := γ.leftPad_mem_diagonal l
      have heq : Set.Ico (γ.leftPad l).1 (γ.leftPad l).2 = ∅ := by simp [hdiag]
      exact (isZero_intervalModule_empty K).of_iso (intervalModuleEqIso heq _ _)
    have hzR : IsZero (⨁ padR) := isZero_biproduct_of_forall_isZero padR fun r ↦ by
      have hdiag : (γ.rightPad r).1 = (γ.rightPad r).2 := γ.rightPad_mem_diagonal r
      have heq : Set.Ico (γ.rightPad r).1 (γ.rightPad r).2 = ∅ := by simp [hdiag]
      exact (isZero_intervalModule_empty K).of_iso (intervalModuleEqIso heq _ _)
    let famL : Fin (D₁.toPersistenceDiagram.card + γ.leftPadCount) → ℝ ⥤ ModuleCat.{u} K := fun k ↦
      intervalModule K (Set.Ico (γ.leftPoint (finSumFinEquiv.symm k)).1
        (γ.leftPoint (finSumFinEquiv.symm k)).2)
    let famR : Fin (D₁.toPersistenceDiagram.card + γ.leftPadCount) → ℝ ⥤ ModuleCat.{u} K := fun k ↦
      intervalModule K (Set.Ico (γ.rightPoint (γ.equiv (finSumFinEquiv.symm k))).1
        (γ.rightPoint (γ.equiv (finSumFinEquiv.symm k))).2)
    have isoFin₁ : (⨁ fun i : Fin D₁.toPersistenceDiagram.card ↦
        intervalModule K (Set.Ico (D₁.toPersistenceDiagram.toFamily i).1
          (D₁.toPersistenceDiagram.toFamily i).2)) ≅ ⨁ famL :=
      (biprodZeroRightIso _ _ hzL).symm ≪≫
        biprodBiproductSumEquivIso _ padL famL finSumFinEquiv
          (fun i ↦ intervalModuleEqIso (by dsimp [famL]; simp) _ _)
          (fun l ↦ intervalModuleEqIso (by dsimp [famL]; simp) _ _)
    have isoFin₂ : (⨁ fun j : Fin D₂.toPersistenceDiagram.card ↦
        intervalModule K (Set.Ico (D₂.toPersistenceDiagram.toFamily j).1
          (D₂.toPersistenceDiagram.toFamily j).2)) ≅ ⨁ famR :=
      (biprodZeroRightIso _ _ hzR).symm ≪≫
        biprodBiproductSumEquivIso _ padR famR
          (γ.equiv.symm.trans finSumFinEquiv)
          (fun j ↦ intervalModuleEqIso (by dsimp [famR]; simp) _ _)
          (fun r ↦ intervalModuleEqIso (by dsimp [famR]; simp) _ _)
    have IF : Interleaving (⨁ famL) (⨁ famR)
        (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) :=
      interleavingBiproductFin fun k ↦ interleavingIntervalModuleIcoOfDistLe K
        ((γ.dist_le_bottleneckCost (finSumFinEquiv.symm k)).trans hγ)
    let essR : Fin D₁.essentialCard → ℝ ⥤ ModuleCat.{u} K := fun i ↦
      intervalModule K (Set.Ici (D₂.toEssentialFamily (finCongr hcard (σ i))))
    have isoEss₂ : (⨁ fun j : Fin D₂.essentialCard ↦
        intervalModule K (Set.Ici (D₂.toEssentialFamily j))) ≅ ⨁ essR :=
      (biproductFinEquivIso (σ.trans (finCongr hcard)) _).symm
    have IE : Interleaving
        (⨁ fun i : Fin D₁.essentialCard ↦ intervalModule K (Set.Ici (D₁.toEssentialFamily i)))
        (⨁ essR) (monotone_shift_nonneg Preorder.monotone_realShiftRay δ) :=
      interleavingBiproductFin fun i ↦ interleavingIntervalModuleIciOfDistLe K (hσ i)
    have iso₁ : diagramModel K D₁ ≅ (⨁ famL) ⊞
        (⨁ fun i : Fin D₁.essentialCard ↦ intervalModule K (Set.Ici (D₁.toEssentialFamily i))) :=
      biprod.mapIso isoFin₁ (Iso.refl _)
    have iso₂ : diagramModel K D₂ ≅ (⨁ famR) ⊞ (⨁ essR) :=
      biprod.mapIso isoFin₂ isoEss₂
    have hmid : realInterleavingDist
        ((⨁ famL) ⊞ (⨁ fun i : Fin D₁.essentialCard ↦
          intervalModule K (Set.Ici (D₁.toEssentialFamily i))))
        ((⨁ famR) ⊞ (⨁ essR)) ≤ (δ : ℝ≥0∞) :=
      interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay)
        (interleavingBiprod IF IE)
    refine (realInterleavingDist_triangle _ ((⨁ famL) ⊞
      (⨁ fun i : Fin D₁.essentialCard ↦ intervalModule K (Set.Ici (D₁.toEssentialFamily i))))
      _).trans ?_
    rw [realInterleavingDist_eq_zero_of_iso iso₁, zero_add]
    refine (realInterleavingDist_triangle _ ((⨁ famR) ⊞ (⨁ essR)) _).trans ?_
    rw [realInterleavingDist_eq_zero_of_iso iso₂.symm, add_zero]
    exact hmid
  · rw [AlgebraicTopology.extendedBottleneckDist_of_essentialCard_ne hcard]
    exact le_top

/-- **Converse Stability for Bounded-Below Tame Persistence Modules**: for bounded-below
finite-type persistence modules `M, N : ℝ ⥤ ModuleCat.{u} K` over any field `K`, the interleaving
distance is bounded above by the extended bottleneck distance between their barcodes. -/
theorem realInterleavingDist_le_extendedBottleneckDist_tameBarcode (K : Type u) [Field K]
    {M N : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M)
    (hN : IsFiniteTypePersistenceModule N) (hbN : IsBoundedBelowPersistenceModule N) :
    realInterleavingDist M N ≤
      AlgebraicTopology.extendedBottleneckDist (tameBarcode M hM hbM) (tameBarcode N hN hbN) := by
  refine (realInterleavingDist_triangle M (diagramModel K (tameBarcode M hM hbM)) N).trans ?_
  rw [realInterleavingDist_tameBarcode_diagramModel K hM hbM, zero_add]
  refine (realInterleavingDist_triangle _ (diagramModel K (tameBarcode N hN hbN)) N).trans ?_
  rw [realInterleavingDist_comm (diagramModel K (tameBarcode N hN hbN)) N,
    realInterleavingDist_tameBarcode_diagramModel K hN hbN, add_zero]
  exact realInterleavingDist_diagramModel_le K (tameBarcode M hM hbM) (tameBarcode N hN hbN)

/-! ### Unconditional base cases and sharpness of `IsBoundedBelowPersistenceModule` -/

private lemma le_realInterleavingDist_intervalModule_Ici_of_le (K : Type u) [Field K]
    {b₁ b₂ : ℝ} (_hb : b₁ ≤ b₂) :
    ENNReal.ofReal (b₂ - b₁) ≤
      realInterleavingDist (intervalModule K (Set.Ici b₁)) (intervalModule K (Set.Ici b₂)) := by
  rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  dsimp only
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt; push Not at hlt
  have hnotMem : b₁ + Preorder.realShiftRay δ ∉ Set.Ici b₂ := by
    simp only [Set.mem_Ici, Preorder.realShiftRay_apply, not_le]; linarith
  have hsub := subsingleton_intervalModule_obj_of_notMem K hnotMem
  have hφ0 : I.φ b₁ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro _
    exact Subsingleton.elim _ _
  have htri := I.φ_ψ b₁
  rw [hφ0, Limits.zero_comp] at htri
  have hb₁ : b₁ ∈ Set.Ici b₁ := Set.mem_Ici.mpr le_rfl
  have hb₁2 : b₁ + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ Set.Ici b₁ :=
    Set.mem_Ici.mpr (by simp only [Preorder.realShiftRay_apply]; linarith [δ.coe_nonneg])
  let g₀ : (intervalModule K (Set.Ici b₁)).obj b₁ := fun _ ↦ (1 : K)
  have happ := congrFun (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp htri) g₀) ⟨hb₁2⟩
  rw [intervalModule_map_apply_of_mem K _ hb₁ ⟨hb₁2⟩ g₀] at happ
  exact one_ne_zero happ.symm

/-- Exact interleaving distance between two essential ray interval modules `K_{[b_1, \infty)}` and
`K_{[b_2, \infty)}` over any field `K`. -/
theorem realInterleavingDist_intervalModule_Ici_eq (K : Type u) [Field K] (b₁ b₂ : ℝ) :
    realInterleavingDist (intervalModule K (Set.Ici b₁)) (intervalModule K (Set.Ici b₂)) =
      ENNReal.ofReal |b₁ - b₂| := by
  apply le_antisymm
  · let δ : ℝ≥0 := ⟨|b₁ - b₂|, abs_nonneg _⟩
    have hdist : ‖b₁ - b₂‖ ≤ (δ : ℝ) := by rw [Real.norm_eq_abs]; exact le_rfl
    have hle := interleavingDist_le_of_interleaving (hσ := Preorder.monotone_realShiftRay)
      (interleavingIntervalModuleIciOfDistLe K hdist)
    rw [realInterleavingDist_def]
    exact hle.trans_eq (by rw [← ENNReal.ofReal_coe_nnreal]; rfl)
  · rcases le_total b₁ b₂ with hb | hb
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb)]
      exact le_realInterleavingDist_intervalModule_Ici_of_le K hb
    · rw [abs_of_nonneg (sub_nonneg.mpr hb), realInterleavingDist_comm]
      exact le_realInterleavingDist_intervalModule_Ici_of_le K hb

/-- Unconditional base-case barcode isometry on essential ray interval modules `K_{[b_1, \infty)}`
and `K_{[b_2, \infty)}` under standard Lean axioms. -/
theorem extendedBottleneckDist_tameBarcode_essential_interval_eq (K : Type u) [Field K]
    (b₁ b₂ : ℝ)
    (hM₁ : IsFiniteTypePersistenceModule (intervalModule K (Set.Ici b₁)))
    (hbM₁ : IsBoundedBelowPersistenceModule (intervalModule K (Set.Ici b₁)))
    (hM₂ : IsFiniteTypePersistenceModule (intervalModule K (Set.Ici b₂)))
    (hbM₂ : IsBoundedBelowPersistenceModule (intervalModule K (Set.Ici b₂))) :
    AlgebraicTopology.extendedBottleneckDist
        (tameBarcode (intervalModule K (Set.Ici b₁)) hM₁ hbM₁)
        (tameBarcode (intervalModule K (Set.Ici b₂)) hM₂ hbM₂) =
      realInterleavingDist (intervalModule K (Set.Ici b₁)) (intervalModule K (Set.Ici b₂)) := by
  apply le_antisymm
  · rw [realInterleavingDist_intervalModule_Ici_eq,
      tameBarcode_intervalModule K (Set.Ici b₁) hM₁ hbM₁,
      tameBarcode_intervalModule K (Set.Ici b₂) hM₂ hbM₂,
      intervalDiagram_Ici, intervalDiagram_Ici]
    let D₁ := AlgebraicTopology.ExtendedPersistenceDiagram.singleton (b₁, ⊤) (WithTop.coe_lt_top b₁)
    let D₂ := AlgebraicTopology.ExtendedPersistenceDiagram.singleton (b₂, ⊤) (WithTop.coe_lt_top b₂)
    have hfin₁ : D₁.toPersistenceDiagram = ∅ := by
      apply PaperLib.AlgebraicTopology.PersistenceDiagram.ext
      rw [AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points,
        AlgebraicTopology.ExtendedPersistenceDiagram.finitePoints_def,
        AlgebraicTopology.ExtendedPersistenceDiagram.singleton_points, ← Multiset.cons_zero,
        Multiset.filterMap_cons, Multiset.filterMap_zero]
      rfl
    have hfin₂ : D₂.toPersistenceDiagram = ∅ := by
      apply PaperLib.AlgebraicTopology.PersistenceDiagram.ext
      rw [AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points,
        AlgebraicTopology.ExtendedPersistenceDiagram.finitePoints_def,
        AlgebraicTopology.ExtendedPersistenceDiagram.singleton_points, ← Multiset.cons_zero,
        Multiset.filterMap_cons, Multiset.filterMap_zero]
      rfl
    have hess₁ : D₁.essentialBirths = {b₁} := by
      rw [AlgebraicTopology.ExtendedPersistenceDiagram.essentialBirths_def,
        AlgebraicTopology.ExtendedPersistenceDiagram.singleton_points, ← Multiset.cons_zero,
        Multiset.filterMap_cons, Multiset.filterMap_zero]
      rfl
    have hess₂ : D₂.essentialBirths = {b₂} := by
      rw [AlgebraicTopology.ExtendedPersistenceDiagram.essentialBirths_def,
        AlgebraicTopology.ExtendedPersistenceDiagram.singleton_points, ← Multiset.cons_zero,
        Multiset.filterMap_cons, Multiset.filterMap_zero]
      rfl
    have hcard : D₁.essentialCard = D₂.essentialCard := by
      simp [AlgebraicTopology.ExtendedPersistenceDiagram.essentialCard_def, hess₁, hess₂]
    refine (AlgebraicTopology.extendedBottleneckDist_le_ofReal_iff (abs_nonneg _)).mpr
      ⟨hcard, ?_, Equiv.refl _, fun i ↦ ?_⟩
    · rw [hfin₁, hfin₂, PaperLib.AlgebraicTopology.bottleneckDist_self]; exact abs_nonneg _
    · have hi₁ : D₁.toEssentialFamily i = b₁ := by
        have hm := D₁.toEssentialFamily_mem i; rwa [hess₁, Multiset.mem_singleton] at hm
      have hi₂ : D₂.toEssentialFamily (finCongr hcard i) = b₂ := by
        have hm := D₂.toEssentialFamily_mem (finCongr hcard i)
        rwa [hess₂, Multiset.mem_singleton] at hm
      change ‖D₁.toEssentialFamily i - D₂.toEssentialFamily (finCongr hcard i)‖ ≤ |b₁ - b₂|
      rw [hi₁, hi₂, Real.norm_eq_abs]
  · exact realInterleavingDist_le_extendedBottleneckDist_tameBarcode K hM₁ hbM₁ hM₂ hbM₂

private lemma exists_mem_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ S := by
  by_contra hall; push Not at hall
  have hsub : Set.Ioo a b ⊆ (S : Set ℝ) := fun x hx ↦ hall x hx.1 hx.2
  exact Set.Infinite.not_finite (Set.Ioo_infinite hab) (S.finite_toSet.subset hsub)

private lemma persistentBetti_eq_zero_of_interleaving_isZero {K : Type u} [Field K]
    {M Z : ℝ ⥤ ModuleCat.{u} K} (hZ : IsZero Z) {δ : ℝ≥0}
    (I : Interleaving M Z (monotone_shift_nonneg Preorder.monotone_realShiftRay δ))
    {s t : ℝ} (hst : s ≤ t) (hgap : s + 2 * (δ : ℝ) ≤ t) :
    persistentBetti M hst = 0 := by
  have hφ0 : I.φ s = 0 := (hZ.obj _).eq_of_tgt _ _
  have htri := I.φ_ψ s
  rw [hφ0, Limits.zero_comp] at htri
  have hs_mid : s + Preorder.realShiftRay δ + Preorder.realShiftRay δ ≤ t := by
    simp only [Preorder.realShiftRay_apply]; linarith
  have hfac : M.map (homOfLE hst) =
      M.map (homOfLE ((le_add_of_nonneg_right
        (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)).trans
        (le_add_of_nonneg_right (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)))) ≫
        M.map (homOfLE hs_mid) := by
    rw [← M.map_comp, homOfLE_comp]
  rw [persistentBetti_def, persistentSubmodule_def, hfac, ← htri, Limits.zero_comp,
    ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]

/-- Unconditional base-case barcode isometry against any zero persistence module `Z` (`IsZero Z`)
for every bounded-below finite-type persistence module `M` under standard Lean axioms. -/
theorem extendedBottleneckDist_tameBarcode_zero_right_eq_realInterleavingDist
    (K : Type u) [Field K] {M Z : ℝ ⥤ ModuleCat.{u} K} (hZ0 : IsZero Z)
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M)
    (hZ : IsFiniteTypePersistenceModule Z) (hbZ : IsBoundedBelowPersistenceModule Z) :
    AlgebraicTopology.extendedBottleneckDist
        (tameBarcode M hM hbM) (tameBarcode Z hZ hbZ) =
      realInterleavingDist M Z := by
  apply le_antisymm
  · rw [tameBarcode_of_isZero hZ0 hZ hbZ,
      AlgebraicTopology.ExtendedPersistenceDiagram.zero_eq_empty,
      realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨I⟩, rfl⟩
    dsimp only
    rw [← ENNReal.ofReal_coe_nnreal]
    obtain ⟨S, hS⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti M hM hbM
    let D := tameBarcode M hM hbM
    have hess0 : D.essentialCard = 0 := by
      rw [AlgebraicTopology.ExtendedPersistenceDiagram.essentialCard_eq_zero_iff,
        Multiset.eq_zero_iff_forall_notMem]
      intro b hb
      obtain ⟨s, hbs, _, hsS⟩ := exists_mem_Ioo_notMem_finset (lt_add_one b) S
      obtain ⟨t, hst', _, htS⟩ :=
        exists_mem_Ioo_notMem_finset (lt_add_one (s + 2 * (δ : ℝ))) S
      have hst : s ≤ t := by linarith [δ.coe_nonneg]
      have hcnt0 : D.persistentCount s t = 0 := by
        rw [hS s t hst hsS htS]
        exact persistentBetti_eq_zero_of_interleaving_isZero hZ0 I hst (by linarith)
      have hpos : 0 < D.persistentCount s t := by
        classical
        rw [AlgebraicTopology.ExtendedPersistenceDiagram.persistentCount_def,
          Multiset.card_pos_iff_exists_mem]
        exact ⟨(b, ⊤), Multiset.mem_filter.mpr
          ⟨AlgebraicTopology.ExtendedPersistenceDiagram.mem_essentialBirths.mp hb,
            hbs.le, WithTop.coe_lt_top t⟩⟩
      omega
    have hcard : D.essentialCard =
        (∅ : AlgebraicTopology.ExtendedPersistenceDiagram).essentialCard := by simp [hess0]
    refine (AlgebraicTopology.extendedBottleneckDist_le_ofReal_iff δ.coe_nonneg).mpr
      ⟨hcard, ?_, Equiv.refl _, fun i ↦ absurd (lt_of_lt_of_eq i.isLt hess0) (Nat.not_lt_zero _)⟩
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_empty,
      PaperLib.AlgebraicTopology.bottleneckDist_empty_right_le_iff δ.coe_nonneg]
    intro p hp
    by_contra hgt; push Not at hgt
    have hgap : p.1 + 2 * (δ : ℝ) < p.2 := by linarith
    let η : ℝ := (p.2 - (p.1 + 2 * (δ : ℝ))) / 3
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨s, hs1, hs2, hsS⟩ := exists_mem_Ioo_notMem_finset (lt_add_of_pos_right p.1 hη) S
    obtain ⟨t, ht1, ht2, htS⟩ := exists_mem_Ioo_notMem_finset (sub_lt_self p.2 hη) S
    have hgap_st : s + 2 * (δ : ℝ) ≤ t := by dsimp [η] at hs2 ht1; linarith
    have hst : s ≤ t := by linarith [δ.coe_nonneg]
    have hcnt0 : D.persistentCount s t = 0 := by
      rw [hS s t hst hsS htS]
      exact persistentBetti_eq_zero_of_interleaving_isZero hZ0 I hst hgap_st
    have hpos : 0 < D.persistentCount s t := by
      classical
      rw [AlgebraicTopology.ExtendedPersistenceDiagram.persistentCount_def,
        Multiset.card_pos_iff_exists_mem]
      exact ⟨(p.1, (p.2 : WithTop ℝ)), Multiset.mem_filter.mpr
        ⟨AlgebraicTopology.ExtendedPersistenceDiagram.mem_toPersistenceDiagram.mp hp,
          hs1.le, WithTop.coe_lt_coe.mpr ht2⟩⟩
    omega
  · exact realInterleavingDist_le_extendedBottleneckDist_tameBarcode K hM hbM hZ hbZ

/-- **Sharpness of `IsBoundedBelowPersistenceModule`**: over any field `K`, there exists a
finite-type persistence module (`intervalModule K (Set.Iic 0)`) that is not bounded below, has
infinite interleaving distance to `0`, and admits no `ExtendedPersistenceDiagram` matching its
persistent Betti counts off a finite set. -/
theorem exists_not_boundedBelow_no_extendedPersistenceDiagram_match (K : Type u) [Field K] :
    ∃ M : ℝ ⥤ ModuleCat.{u} K,
      IsFiniteTypePersistenceModule M ∧
        ¬ IsBoundedBelowPersistenceModule M ∧
        realInterleavingDist M (intervalModule K (∅ : Set ℝ)) = ⊤ ∧
        ∀ (D : AlgebraicTopology.ExtendedPersistenceDiagram) (S : Finset ℝ),
          ¬ ∀ (s t : ℝ) (hst : s ≤ t), s ∉ S → t ∉ S →
            D.persistentCount s t = persistentBetti M hst := by
  let M := intervalModule K (Set.Iic (0 : ℝ))
  refine ⟨M, isFiniteTypePersistenceModule_intervalModule K (Set.Iic (0 : ℝ)), ?_, ?_, ?_⟩
  · intro hb
    rcases isBoundedBelowPersistenceModule_iff.mp hb with ⟨t₀, ht₀⟩
    let t : ℝ := min (t₀ - 1) (-1)
    have ht_lt : t < t₀ := (min_le_left _ _).trans_lt (by linarith)
    have ht_mem : t ∈ Set.Iic (0 : ℝ) :=
      Set.mem_Iic.mpr ((min_le_right _ _).trans (by norm_num))
    have hsub := ht₀ t ht_lt
    have hnt : Nontrivial (M.obj t) :=
      (intervalModuleObjLinearEquiv K ht_mem).symm.injective.nontrivial
    exact false_of_nontrivial_of_subsingleton (M.obj t)
  · rw [realInterleavingDist_def, interleavingDist_eq_top_iff]
    refine fun δ ↦ ⟨fun I ↦ ?_⟩
    let t : ℝ := -(2 * (δ : ℝ) + 1)
    have ht_mem : t ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.mpr (by dsimp [t]; linarith [δ.coe_nonneg])
    have ht2_mem : t + Preorder.realShiftRay δ + Preorder.realShiftRay δ ∈ Set.Iic (0 : ℝ) :=
      Set.mem_Iic.mpr (by simp only [t, Preorder.realShiftRay_apply]; linarith)
    have hφ0 : I.φ t = 0 := ((isZero_intervalModule_empty K).obj _).eq_of_tgt _ _
    have htri := I.φ_ψ t
    rw [hφ0, Limits.zero_comp] at htri
    let g₀ : M.obj t := fun _ ↦ (1 : K)
    have happ := congrFun (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp htri) g₀) ⟨ht2_mem⟩
    rw [intervalModule_map_apply_of_mem K _ ht_mem ⟨ht2_mem⟩ g₀] at happ
    exact one_ne_zero happ.symm
  · intro D S hall
    classical
    let fstMap : ℝ × WithTop ℝ → ℝ := fun p ↦ p.1
    let B : Finset ℝ := S ∪ (D.points.map fstMap).toFinset
    let s : ℝ := if hB : B.Nonempty then min (-1) (B.min' hB - 1) else -1
    have hs_neg : s ≤ 0 := by
      by_cases hB : B.Nonempty
      · simp only [s, hB, ↓reduceDIte]
        exact (min_le_left (-1) (B.min' hB - 1)).trans (by norm_num)
      · simp only [s, hB, ↓reduceDIte]; norm_num
    have hs_notB : ∀ x ∈ B, s < x := fun x hx ↦ by
      have hB : B.Nonempty := ⟨x, hx⟩
      have hs_eq : s = min (-1) (B.min' hB - 1) := by dsimp [s]; split_ifs; rfl
      have hle := B.min'_le x hx
      linarith [min_le_right (-1) (B.min' hB - 1)]
    have hsS : s ∉ S := fun hs ↦ (hs_notB s (Finset.mem_union_left _ hs)).ne rfl
    have hcnt0 : D.persistentCount s s = 0 := by
      rw [AlgebraicTopology.ExtendedPersistenceDiagram.persistentCount_def,
        Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro p hp hcond
      have hpB : p.1 ∈ B := Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem fstMap hp))
      linarith [hs_notB p.1 hpB, hcond.1]
    have hs_mem : s ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.mpr hs_neg
    have hbetti1 : persistentBetti M (le_refl s) = 1 := by
      rw [persistentBetti_self, (intervalModuleObjLinearEquiv K hs_mem).finrank_eq,
        Module.finrank_self]
    have heq := hall s s (le_refl s) hsS hsS
    rw [hcnt0, hbetti1] at heq
    exact zero_ne_one heq

/-! ### Algebraic stability and the Barcode Isometry Theorem -/

/-- **Algebraic Stability Theorem for Bounded-Below Tame Persistence Modules**
(Chazal, de Silva, Glisse, and Oudot 2016, Theorem 4.11; Bubenik and Scott 2014, Theorem 4.16;
Bauer and Lesnick 2015, Theorem 6.4): for bounded-below finite-type persistence modules
`M, N : ℝ ⥤ ModuleCat.{u} K` over any field `K`, the extended bottleneck distance between their
barcodes is bounded above by their interleaving distance. -/
theorem extendedBottleneckDist_tameBarcode_le_realInterleavingDist (K : Type u) [Field K]
    {M N : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M)
    (hN : IsFiniteTypePersistenceModule N) (hbN : IsBoundedBelowPersistenceModule N) :
    AlgebraicTopology.extendedBottleneckDist
        (tameBarcode M hM hbM) (tameBarcode N hN hbN) ≤
      realInterleavingDist M N :=
  algebraicStability_tameBarcode_le_realInterleavingDist K hM hbM hN hbN

/-- **Barcode Isometry Theorem for Bounded-Below Tame Persistence Modules**
(Chazal, de Silva, Glisse, and Oudot 2016, Theorem 4.11; Bauer and Lesnick 2015, Theorem 6.4;
Bubenik and Scott 2014, Theorem 4.16): on bounded-below finite-type persistence modules over any
field `K`, the extended bottleneck distance between barcodes equals the interleaving distance. -/
theorem extendedBottleneckDist_tameBarcode_eq_realInterleavingDist (K : Type u) [Field K]
    {M N : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M)
    (hN : IsFiniteTypePersistenceModule N) (hbN : IsBoundedBelowPersistenceModule N) :
    AlgebraicTopology.extendedBottleneckDist
      (tameBarcode M hM hbM) (tameBarcode N hN hbN) =
      realInterleavingDist M N :=
  le_antisymm
    (extendedBottleneckDist_tameBarcode_le_realInterleavingDist K hM hbM hN hbN)
    (realInterleavingDist_le_extendedBottleneckDist_tameBarcode K hM hbM hN hbN)

end CategoryTheory
