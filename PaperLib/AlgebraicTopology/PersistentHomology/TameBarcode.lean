/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.TameBar
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Barcode Structure Theorem, Rank, Indecomposables, and Projective Bars

Structure Theorem of 1-parameter tame persistence modules over a field `K` (existence and
uniqueness up to permutation of finite bar decompositions), additive barcode rank, classification
of indecomposables, projectivity of `barModule K a ⊤`, and two-term projective resolutions.

## Main definitions

- `PaperLib.CategoryTheory.TamePersistenceModule.barDirectSum`: finite direct sum of half-open bars.
- `PaperLib.CategoryTheory.TamePersistenceModule.BarcodeDecomposition`: bundled finite nondegenerate
  barcode decomposition of a tame persistence module.
- `PaperLib.CategoryTheory.TamePersistenceModule.chosenBarcode`,
  `PaperLib.CategoryTheory.TamePersistenceModule.rank`: canonical barcode decomposition and
  isomorphism-invariant barcode rank.
- `PaperLib.CategoryTheory.barHomTopLinearEquiv`: corepresentability of stalk evaluation by
  infinite bars `barModule K a ⊤`.

## Main results

- `PaperLib.CategoryTheory.TamePersistenceModule.finrank_range_barDirectSum_map`,
  `PaperLib.CategoryTheory.TamePersistenceModule.finrank_barDirectSum_obj`: transition-image and
  stalk dimension counts for bar direct sums.
- `PaperLib.CategoryTheory.TamePersistenceModule.exists_barcodeDecomposition`,
  `PaperLib.CategoryTheory.TamePersistenceModule.barcodeDecomposition_unique`,
  `PaperLib.CategoryTheory.TamePersistenceModule.barcodeDecomposition_length_eq`,
  `PaperLib.CategoryTheory.TamePersistenceModule.barcodeDecomposition_unique_perm`: Barcode
  Structure Theorem (existence and uniqueness up to permutation).
- `PaperLib.CategoryTheory.TamePersistenceModule.rank_congr_iso`,
  `PaperLib.CategoryTheory.TamePersistenceModule.rank_biprod`,
  `PaperLib.CategoryTheory.TamePersistenceModule.indecomposable_iff_exists_iso_barModule`:
  additivity of barcode rank and classification of indecomposables as half-open bars.
- `PaperLib.CategoryTheory.instProjectiveBarModuleTop`,
  `PaperLib.CategoryTheory.shortExact_barModule_resolution`: projectivity of infinite bars and
  canonical two-term projective resolutions of finite bars.

## References

- A. Zomorodian and G. Carlsson, *Computing Persistent Homology*, Discrete & Computational Geometry
  33 (2005), 249–274, `doi:10.1007/s00454-004-1146-y`.
- S. Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, Mathematical
  Surveys and Monographs 209, American Mathematical Society, 2015, `doi:10.1090/surv/209`.
-/

public section

universe u v

open CategoryTheory Limits ZeroObject
open CategoryTheory.TamePersistenceModule (epi_iff_app_epi exact_iff_app_exact)

namespace PaperLib.CategoryTheory

private noncomputable def barSectionHom {K : Type u} [Field K] {a : NNReal} {b : ENNReal}
    {X : TamePersistenceModule K} (x : X.obj.obj a)
    (hvanish : ∀ ⦃u : NNReal⦄ (hau : a ≤ u), u ∉ barInterval a b → X.obj.map (homOfLE hau) x = 0) :
    barModule K a b ⟶ X :=
  ObjectProperty.homMk (f :=
    { app := fun s ↦ ModuleCat.ofHom
        { toFun := fun g ↦ by
            classical
            exact if hs : s ∈ barInterval a b then
              g ⟨hs⟩ • X.obj.map (homOfLE (mem_barInterval_iff.mp hs).1) x else 0
          map_add' := fun _ _ ↦ by classical dsimp; split_ifs; exacts [add_smul _ _ _, by simp]
          map_smul' := fun _ _ ↦ by classical dsimp; split_ifs; exacts [mul_smul _ _ _, by simp] }
      naturality := fun {s u} f ↦ by
        classical
        by_cases hs : s ∈ barInterval a b
        · have hsu : s ≤ u := leOfHom f
          refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
          change (if hu : u ∈ barInterval a b then ((intervalModule K (barInterval a b)).map f v)
              ⟨hu⟩ • X.obj.map (homOfLE (mem_barInterval_iff.mp hu).1) x else 0) =
            X.obj.map f (if hs' : s ∈ barInterval a b then
              v ⟨hs'⟩ • X.obj.map (homOfLE (mem_barInterval_iff.mp hs').1) x else 0)
          by_cases hu : u ∈ barInterval a b
          · simp only [hs, hu, ↓reduceDIte, intervalModule_map_apply_of_mem K f hs ⟨hu⟩ v, map_smul]
            exact congrArg (v ⟨hs⟩ • ·) (by rw [← ModuleCat.comp_apply, ← X.obj.map_comp]; rfl)
          · simp only [hs, hu, ↓reduceDIte, map_smul]
            have hmap : X.obj.map f (X.obj.map (homOfLE (mem_barInterval_iff.mp hs).1) x) =
                X.obj.map (homOfLE ((mem_barInterval_iff.mp hs).1.trans hsu)) x := by
              rw [← ModuleCat.comp_apply, ← X.obj.map_comp]; rfl
            rw [hmap, hvanish ((mem_barInterval_iff.mp hs).1.trans hsu) hu, smul_zero]
        · exact (isZero_intervalModule_obj_of_notMem K hs).eq_of_src _ _ })

private lemma barSectionHom_app_apply_of_mem {K : Type u} [Field K] {a : NNReal} {b : ENNReal}
    {X : TamePersistenceModule K} (x : X.obj.obj a)
    (hvanish : ∀ ⦃u : NNReal⦄ (hau : a ≤ u), u ∉ barInterval a b → X.obj.map (homOfLE hau) x = 0)
    {s : NNReal} (hs : s ∈ barInterval a b) (g : (barFunctor K a b).obj s) :
    (barSectionHom x hvanish).hom.app s g =
      g ⟨hs⟩ • X.obj.map (homOfLE (mem_barInterval_iff.mp hs).1) x := by
  classical
  change (if hs' : s ∈ barInterval a b then
    g ⟨hs'⟩ • X.obj.map (homOfLE (mem_barInterval_iff.mp hs').1) x else 0) = _
  simp only [hs, ↓reduceDIte]

namespace TamePersistenceModule

/-- `TamePersistenceModule K` admits all finite biproducts as an abelian category. -/
instance instHasFiniteBiproducts (K : Type u) [Field K] :
    HasFiniteBiproducts (TamePersistenceModule K) := Abelian.hasFiniteBiproducts

section BarDirectSum

/-- Finite direct sum `⨁ fun i : Fin k ↦ barModule K (a i) (b i)` of half-open bars. -/
@[expose] noncomputable def barDirectSum (K : Type u) [Field K] {k : ℕ} (a : Fin k → NNReal)
    (b : Fin k → ENNReal) : TamePersistenceModule K := ⨁ fun i : Fin k ↦ barModule K (a i) (b i)

/-- Definitional unfolding of `PaperLib.CategoryTheory.TamePersistenceModule.barDirectSum`. -/
theorem barDirectSum_def (K : Type u) [Field K] {k : ℕ} (a : Fin k → NNReal) (b : Fin k → ENNReal) :
    barDirectSum K a b = ⨁ fun i : Fin k ↦ barModule K (a i) (b i) := rfl

private lemma isZero_barDirectSum_zero {K : Type u} [Field K] {a : Fin 0 → NNReal}
    {b : Fin 0 → ENNReal} : IsZero (barDirectSum K a b) := by
  rw [barDirectSum_def, IsZero.iff_id_eq_zero, ← biproduct.total]; simp

/-- Transition-image dimension `finrank K (range (X(s ≤ u)))` is invariant under isomorphism. -/
theorem finrank_range_map_of_iso {K : Type u} [Field K] {X Y : TamePersistenceModule K} (e : X ≅ Y)
    {s u : NNReal} (hsu : s ≤ u) :
    Module.finrank K (LinearMap.range (X.obj.map (homOfLE hsu)).hom) =
      Module.finrank K (LinearMap.range (Y.obj.map (homOfLE hsu)).hom) := by
  let es : X.obj.obj s ≃ₗ[K] Y.obj.obj s := (((evaluation NNReal (ModuleCat.{u} K)).obj s).mapIso
    ((tamePersistenceProperty K).ι.mapIso e)).toLinearEquiv
  let eu : X.obj.obj u ≃ₗ[K] Y.obj.obj u := (((evaluation NNReal (ModuleCat.{u} K)).obj u).mapIso
    ((tamePersistenceProperty K).ι.mapIso e)).toLinearEquiv
  have hnat : eu.toLinearMap.comp (X.obj.map (homOfLE hsu)).hom =
      (Y.obj.map (homOfLE hsu)).hom.comp es.toLinearMap :=
    LinearMap.ext fun v ↦ congrArg (fun m ↦ m.hom v) (e.hom.hom.naturality (homOfLE hsu))
  rw [← (eu.finrank_map_eq _), ← LinearMap.range_comp, hnat, LinearMap.range_comp, es.range,
    Submodule.map_top]

private noncomputable def biproductStalkLinearEquiv {K : Type u} [Field K] {J : Type v}
    [Fintype J] (F : J → TamePersistenceModule K) (s : NNReal) :
    (⨁ F).obj.obj s ≃ₗ[K] ∀ j : J, (F j).obj.obj s where
  toFun z j := (biproduct.π F j).hom.app s z
  map_add' x y := funext fun j ↦ map_add ((biproduct.π F j).hom.app s).hom x y
  map_smul' c x := funext fun j ↦ map_smul ((biproduct.π F j).hom.app s).hom c x
  invFun v := ∑ j : J, (biproduct.ι F j).hom.app s (v j)
  left_inv z := by
    let ev : ((⨁ F) ⟶ (⨁ F)) →+ ((⨁ F).obj.obj s →ₗ[K] (⨁ F).obj.obj s) :=
      { toFun := fun g ↦ (g.hom.app s).hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hsum := congrArg (fun φ : (⨁ F).obj.obj s →ₗ[K] (⨁ F).obj.obj s ↦ φ z)
      ((map_sum ev (fun j : J ↦ biproduct.π F j ≫ biproduct.ι F j) Finset.univ).symm.trans
        (congrArg ev (biproduct.total (f := F))))
    change (∑ j : J, ((biproduct.π F j ≫ biproduct.ι F j).hom.app s).hom) z =
      ((𝟙 (⨁ F) : (⨁ F) ⟶ (⨁ F)).hom.app s).hom z at hsum
    simpa [LinearMap.sum_apply] using hsum
  right_inv v := by
    classical
    funext j; dsimp; rw [map_sum ((biproduct.π F j).hom.app s).hom]
    have hterm (i : J) : ((biproduct.π F j).hom.app s) (((biproduct.ι F i).hom.app s) (v i)) =
        if i = j then v j else 0 := by
      change ((biproduct.ι F i ≫ biproduct.π F j).hom.app s) (v i) = _
      split_ifs with hij
      exacts [hij ▸ by rw [biproduct.ι_π_self]; rfl, by rw [biproduct.ι_π_ne F hij]; rfl]
    simp [hterm]

/-- Transition-image dimension of a finite biproduct is the sum of summand transition dimensions. -/
theorem finrank_range_biproduct_map {K : Type u} [Field K] {J : Type v} [Fintype J]
    (F : J → TamePersistenceModule K) {s u : NNReal} (hsu : s ≤ u) :
    Module.finrank K (LinearMap.range ((⨁ F).obj.map (homOfLE hsu)).hom) =
      ∑ j : J, Module.finrank K (LinearMap.range ((F j).obj.map (homOfLE hsu)).hom) := by
  let es := biproductStalkLinearEquiv F s; let eu := biproductStalkLinearEquiv F u
  let M : (∀ j : J, (F j).obj.obj s) →ₗ[K] (∀ j : J, (F j).obj.obj u) :=
    LinearMap.pi fun j ↦ ((F j).obj.map (homOfLE hsu)).hom.comp (LinearMap.proj j)
  have hcomm : eu.toLinearMap.comp ((⨁ F).obj.map (homOfLE hsu)).hom = M.comp es.toLinearMap :=
    LinearMap.ext fun z ↦ funext fun j ↦
      congrArg (fun m ↦ m z) ((biproduct.π F j).hom.naturality (homOfLE hsu))
  let eRange : LinearMap.range M ≃ₗ[K] ∀ j : J, LinearMap.range ((F j).obj.map (homOfLE hsu)).hom :=
    { toFun := fun w j ↦ ⟨w.1 j, by obtain ⟨v, hv⟩ := w.2; exact ⟨v j, congrFun hv j⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦
        ⟨fun j ↦ (g j).1, fun j ↦ (g j).2.choose, funext fun j ↦ (g j).2.choose_spec⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [← (eu.finrank_map_eq _), ← LinearMap.range_comp, hcomm, LinearMap.range_comp, es.range,
    Submodule.map_top, eRange.finrank_eq, Module.finrank_pi_fintype K]

/-- Transition-image dimension of `barModule K a b` along `s ≤ u` is `1` if `a ≤ s ∧ ↑u < b` else
`0`. -/
theorem finrank_range_barModule_map (K : Type u) [Field K] (a : NNReal) (b : ENNReal)
    {s u : NNReal} (hsu : s ≤ u) :
    Module.finrank K (LinearMap.range ((barModule K a b).obj.map (homOfLE hsu)).hom) =
      if a ≤ s ∧ (u : ENNReal) < b then 1 else 0 := by
  split_ifs with h
  · have hu : u ∈ barInterval a b := ⟨h.1.trans hsu, h.2⟩
    have : IsIso ((barModule K a b).obj.map (homOfLE hsu)) :=
      isIso_intervalModule_map_of_mem K (homOfLE hsu)
        ⟨h.1, (ENNReal.coe_le_coe.mpr hsu).trans_lt h.2⟩ hu
    rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance),
      finrank_top, barModule_obj, finrank_barFunctor_obj_of_mem K hu]
  · by_cases hs : s ∈ barInterval a b
    · have : Subsingleton ((barModule K a b).obj.obj u) :=
        subsingleton_intervalModule_obj_of_notMem K fun hu_mem ↦ h ⟨hs.1, hu_mem.2⟩
      exact Module.finrank_zero_of_subsingleton
    · have hZ : IsZero ((barModule K a b).obj.obj s) := isZero_intervalModule_obj_of_notMem K hs
      rw [congrArg ModuleCat.Hom.hom (hZ.eq_of_src _ 0), ModuleCat.hom_zero,
        LinearMap.range_zero, finrank_bot]

/-- Transition-image dimension of `barDirectSum K a b` along `s ≤ u` counts bars containing
`[s, u]`. -/
theorem finrank_range_barDirectSum_map (K : Type u) [Field K] {k : ℕ} (a : Fin k → NNReal)
    (b : Fin k → ENNReal) {s u : NNReal} (hsu : s ≤ u) :
    Module.finrank K (LinearMap.range ((barDirectSum K a b).obj.map (homOfLE hsu)).hom) =
      (Finset.univ.filter fun i : Fin k ↦ a i ≤ s ∧ (u : ENNReal) < b i).card := by
  rw [barDirectSum_def, finrank_range_biproduct_map]; simp_rw [finrank_range_barModule_map]; simp

/-- Stalk dimension of `barDirectSum K a b` at `s` counts the bars containing `s`. -/
theorem finrank_barDirectSum_obj (K : Type u) [Field K] {k : ℕ} (a : Fin k → NNReal)
    (b : Fin k → ENNReal) (s : NNReal) :
    Module.finrank K ((barDirectSum K a b).obj.obj s) =
      (Finset.univ.filter fun i : Fin k ↦ a i ≤ s ∧ (s : ENNReal) < b i).card := by
  have hr : LinearMap.range ((barDirectSum K a b).obj.map (homOfLE (le_rfl : s ≤ s))).hom = ⊤ := by
    rw [Subsingleton.elim (homOfLE _) (𝟙 s), (barDirectSum K a b).obj.map_id]
    exact LinearMap.range_id
  rw [← finrank_top, ← hr, finrank_range_barDirectSum_map K a b le_rfl]

end BarDirectSum

section StructureTheorem

variable {K : Type u} [Field K]

private noncomputable def biproductConsIso {k : ℕ} (X₀ : TamePersistenceModule K)
    (F : Fin k → TamePersistenceModule K) : (⨁ Fin.cons X₀ F) ≅ X₀ ⊞ ⨁ F := by
  let G : Fin (k + 1) → TamePersistenceModule K := Fin.cons X₀ F
  have hG (i : Fin k) : F i = G i.succ := rfl
  let i₂ : ⨁ F ⟶ ⨁ G := biproduct.desc fun i : Fin k ↦ eqToHom (hG i) ≫ biproduct.ι G i.succ
  let r₂ : ⨁ G ⟶ ⨁ F := biproduct.lift fun i : Fin k ↦ biproduct.π G i.succ ≫ eqToHom (hG i).symm
  have h₂ : i₂ ≫ r₂ = 𝟙 (⨁ F) := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [i₂, r₂, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases hij : i = j
    · subst hij; simp
    · rw [biproduct.ι_π_ne_assoc G ((Fin.succ_injective _).ne hij), zero_comp, comp_zero,
        biproduct.ι_π_ne F hij]
  have hsum : biproduct.π G 0 ≫ biproduct.ι G 0 + r₂ ≫ i₂ = 𝟙 (⨁ G) := by
    rw [show r₂ ≫ i₂ = ∑ i : Fin k, biproduct.π G i.succ ≫ biproduct.ι G i.succ by
      simp [r₂, i₂, biproduct.lift_desc],
      ← Fin.sum_univ_succ (fun j : Fin (k + 1) ↦ biproduct.π G j ≫ biproduct.ι G j)]
    exact biproduct.total
  exact TauCeti.isoBiprodOfRetracts (biproduct.ι G 0) (biproduct.π G 0) i₂ r₂
    (biproduct.ι_π_self G 0) h₂ hsum

private noncomputable def barDirectSumConsIso' {k : ℕ} (a₀ : NNReal) (a : Fin k → NNReal)
    (b₀ : ENNReal) (b : Fin k → ENNReal) :
    barDirectSum K (Fin.cons a₀ a) (Fin.cons b₀ b) ≅ barModule K a₀ b₀ ⊞ barDirectSum K a b :=
  eqToIso (by rw [barDirectSum_def]; congr 1; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i) ≪≫
    biproductConsIso _ _

private noncomputable def barDirectSumConsIso {k : ℕ} (a : Fin (k + 1) → NNReal)
    (b : Fin (k + 1) → ENNReal) :
    barDirectSum K a b ≅ barModule K (a 0) (b 0) ⊞ barDirectSum K (Fin.tail a) (Fin.tail b) :=
  eqToIso (congrArg₂ (barDirectSum K) (Fin.cons_self_tail a).symm (Fin.cons_self_tail b).symm) ≪≫
    barDirectSumConsIso' (a 0) (Fin.tail a) (b 0) (Fin.tail b)

private lemma exists_grid_le_isIso_map {X : NNReal ⥤ ModuleCat.{u} K} {m : ℕ}
    {t : Fin (m + 1) → NNReal} (ht : tameGridAxiom X t) (s : NNReal) :
    ∃ (r : Fin (m + 1)) (hrs : t r ≤ s), IsIso (X.map (homOfLE hrs)) := by
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ t r ≤ s
  have h0 : (0 : Fin (m + 1)) ∈ S := by simp [S, ht.zero_eq]
  exact ⟨S.max' ⟨0, h0⟩, (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2,
    ht.isIso_map _ fun i ⟨hlt, hle⟩ ↦ not_lt_of_ge (ht.strictMono.monotone
      (Finset.le_max' S i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))) hlt⟩

private lemma tameGridAxiom_of_retract {X Z : NNReal ⥤ ModuleCat.{u} K} {m : ℕ}
    {t : Fin (m + 1) → NNReal} (ht : tameGridAxiom X t) (j : Z ⟶ X) (q : X ⟶ Z)
    (hjq : j ≫ q = 𝟙 Z) : tameGridAxiom Z t := by
  refine ⟨ht.strictMono, ht.zero_eq, fun s u hsu havoid ↦ ?_⟩
  have : IsIso (X.map (homOfLE hsu)) := ht.isIso_map hsu havoid
  exact ⟨j.app u ≫ inv (X.map (homOfLE hsu)) ≫ q.app s,
    by rw [← Category.assoc, j.naturality (homOfLE hsu), Category.assoc, IsIso.hom_inv_id_assoc,
        ← NatTrans.comp_app, hjq, NatTrans.id_app],
    by rw [Category.assoc, Category.assoc, ← q.naturality (homOfLE hsu), IsIso.inv_hom_id_assoc,
        ← NatTrans.comp_app, hjq, NatTrans.id_app]⟩

private lemma isZero_of_finrank_zero {V : ModuleCat.{u} K} [Module.Finite K V]
    (h : Module.finrank K V = 0) : IsZero V := by
  have : Subsingleton V := (Module.finrank_zero_iff (R := K)).mp h
  exact (IsZero.iff_id_eq_zero V).mpr
    (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))

private theorem exists_barcodeDecomposition_of_grid {m : ℕ} {t : Fin (m + 1) → NNReal} :
    ∀ (n : ℕ) (X : TamePersistenceModule K), tameGridAxiom X.obj t →
      (∑ r : Fin (m + 1), Module.finrank K (X.obj.obj (t r))) ≤ n →
      ∃ (k : ℕ) (a : Fin k → NNReal) (b : Fin k → ENNReal),
        (∀ i, (a i : ENNReal) < b i) ∧ Nonempty (X ≅ barDirectSum K a b)
  | 0, X, ht, hsum => by
    have hZX : IsZero X := IsZero.of_full_of_faithful_of_isZero (tamePersistenceProperty K).ι X <|
      (Functor.isZero_iff X.obj).mpr fun s ↦ by
        obtain ⟨r, hrs, _⟩ := exists_grid_le_isIso_map ht s
        have : Module.Finite K (X.obj.obj (t r)) := X.property.1 (t r)
        exact (isZero_of_finrank_zero (Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans hsum))).of_iso
          (asIso (X.obj.map (homOfLE hrs))).symm
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ⟨hZX.iso isZero_barDirectSum_zero⟩⟩
  | n + 1, X, ht, hsum => by
    classical
    by_cases hle : (∑ r : Fin (m + 1), Module.finrank K (X.obj.obj (t r))) ≤ n
    · exact exists_barcodeDecomposition_of_grid n X ht hle
    -- Step 1: Select minimal positive-rank grid point `r₀` and maximal nonzero propagation `r₁`.
    let S₀ : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun r ↦ 0 < Module.finrank K (X.obj.obj (t r))
    have hS₀ : S₀.Nonempty := by
      obtain ⟨r, _, hr⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (Nat.zero_lt_of_lt (Nat.not_le.mp hle)).ne'
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, Nat.pos_of_ne_zero hr⟩⟩
    let r₀ := S₀.min' hS₀
    have hr₀_pos : 0 < Module.finrank K (X.obj.obj (t r₀)) :=
      (Finset.mem_filter.mp (Finset.min'_mem S₀ hS₀)).2
    have hzero_before ⦃s : NNReal⦄ (hs : s < t r₀) : IsZero (X.obj.obj s) := by
      obtain ⟨r, hrs, _⟩ := exists_grid_le_isIso_map ht s
      have : Module.Finite K (X.obj.obj (t r)) := X.property.1 (t r)
      have hr_not : r ∉ S₀ := fun hm ↦
        not_lt_of_ge (Finset.min'_le S₀ r hm) (ht.strictMono.lt_iff_lt.mp (hrs.trans_lt hs))
      have hr0 : Module.finrank K (X.obj.obj (t r)) = 0 := by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr_not
        exact Nat.eq_zero_of_le_zero hr_not
      exact (isZero_of_finrank_zero hr0).of_iso (asIso (X.obj.map (homOfLE hrs))).symm
    let S₁ : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦
      ∃ hr : r₀ ≤ r, X.obj.map (homOfLE (ht.strictMono.monotone hr)) ≠ 0
    have hS₁ : S₁.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, le_rfl, by
      rw [Subsingleton.elim (homOfLE _) (𝟙 (t r₀)), X.obj.map_id]
      have : Nontrivial (X.obj.obj (t r₀)) := Module.nontrivial_of_finrank_pos hr₀_pos
      obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.obj (t r₀)); exact fun hid ↦ hv congr(($hid).hom v)⟩⟩
    let r₁ := S₁.max' hS₁
    obtain ⟨hr₀₁, hmap_ne⟩ := (Finset.mem_filter.mp (Finset.max'_mem S₁ hS₁)).2
    obtain ⟨x, hy⟩ : ∃ x : X.obj.obj (t r₀),
        X.obj.map (homOfLE (ht.strictMono.monotone hr₀₁)) x ≠ 0 := by
      by_contra! hall; exact hmap_ne (ModuleCat.hom_ext (LinearMap.ext hall))
    -- Step 2: Construct section `g : barModule K a₀ b₀ ⟶ X` from the surviving vector `x`.
    set y := X.obj.map (homOfLE (ht.strictMono.monotone hr₀₁)) x; let a₀ : NNReal := t r₀
    let b₀ : ENNReal :=
      if hlast : r₁.val < m then (t ⟨r₁.val + 1, Nat.add_lt_add_right hlast 1⟩ : ENNReal) else ⊤
    have hab₀ : (a₀ : ENNReal) < b₀ := by
      dsimp [b₀]; split_ifs with hlast
      exacts [ENNReal.coe_lt_coe.mpr (ht.strictMono (Nat.lt_succ_of_le hr₀₁)), ENNReal.coe_lt_top]
    have hvanish ⦃u : NNReal⦄ (hau : a₀ ≤ u) (hu_not : u ∉ barInterval a₀ b₀) :
        X.obj.map (homOfLE hau) x = 0 := by
      have hbu : b₀ ≤ (u : ENNReal) := not_lt.mp fun hlt ↦ hu_not ⟨hau, hlt⟩
      have hlast : r₁.val < m := by
        by_contra hnl
        simp only [b₀, hnl, ↓reduceDIte, top_le_iff, ENNReal.coe_ne_top] at hbu
      let r₂ : Fin (m + 1) := ⟨r₁.val + 1, Nat.add_lt_add_right hlast 1⟩
      have hr₂_le : t r₂ ≤ u := by simpa [b₀, hlast, r₂] using hbu
      have hr₀₂ : r₀ ≤ r₂ := hr₀₁.trans (Nat.lt_succ_self r₁.val).le
      have hr₂_not : r₂ ∉ S₁ := fun hm ↦
        not_lt_of_ge (Finset.le_max' S₁ r₂ hm) (Nat.lt_succ_self r₁.val)
      have hmap0 : X.obj.map (homOfLE (ht.strictMono.monotone hr₀₂)) = 0 :=
        by_contra fun hne ↦ hr₂_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀₂, hne⟩)
      rw [show homOfLE hau = homOfLE (ht.strictMono.monotone hr₀₂) ≫ homOfLE hr₂_le from rfl,
        X.obj.map_comp, hmap0, zero_comp]; rfl
    let g : barModule K a₀ b₀ ⟶ X := barSectionHom x hvanish
    -- Step 3: Construct retraction `π : X ⟶ barModule K a₀ b₀` via a dual functional `φ`.
    have hiso_after_r₁ ⦃s : NNReal⦄ (hs : s ∈ barInterval a₀ b₀) (hrs : t r₁ ≤ s) :
        IsIso (X.obj.map (homOfLE hrs)) := by
      by_cases hlast : r₁.val < m
      · exact ht.isIso_map_of_mem_Ico ⟨r₁.val, hlast⟩ le_rfl hrs
          (by have := (mem_barInterval_iff.mp hs).2; simpa [b₀, hlast] using this)
      · have hr₁_last : t (Fin.last m) ≤ t r₁ := by
          rw [show Fin.last m = r₁ from
            Fin.ext (by have := r₁.isLt; simp only [Fin.val_last]; omega)]
        exact ht.isIso_map_of_last_le hr₁_last hrs
    let α (s : NNReal) (hs : s ∈ barInterval a₀ b₀) : X.obj.obj s ⟶ X.obj.obj (t r₁) :=
      if h : s ≤ t r₁ then X.obj.map (homOfLE h) else
        have := hiso_after_r₁ hs (le_of_not_ge h); inv (X.obj.map (homOfLE (le_of_not_ge h)))
    have hα_comp ⦃s u : NNReal⦄ (hsu : s ≤ u) (hs : s ∈ barInterval a₀ b₀)
        (hu : u ∈ barInterval a₀ b₀) : X.obj.map (homOfLE hsu) ≫ α u hu = α s hs := by
      by_cases hs1 : s ≤ t r₁ <;> by_cases hu1 : u ≤ t r₁ <;> simp only [α, hs1, hu1, ↓reduceDIte]
      · rw [← X.obj.map_comp]; rfl
      · have := hiso_after_r₁ hu (le_of_not_ge hu1); rw [IsIso.comp_inv_eq, ← X.obj.map_comp]; rfl
      · exact (hs1 (hsu.trans hu1)).elim
      · have := hiso_after_r₁ hu (le_of_not_ge hu1); have := hiso_after_r₁ hs (le_of_not_ge hs1)
        rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← X.obj.map_comp]; rfl
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hy
    let πApp (s : NNReal) : X.obj.obj s ⟶ (barFunctor K a₀ b₀).obj s := ModuleCat.ofHom
      { toFun := fun v ⟨hs⟩ ↦ φ (α s hs v), map_add' := fun _ _ ↦ funext fun ⟨_⟩ ↦ by simp
        map_smul' := fun _ _ ↦ funext fun ⟨_⟩ ↦ by simp }
    let π : X ⟶ barModule K a₀ b₀ := ObjectProperty.homMk
      { app := πApp
        naturality := fun {s u} f ↦ by
          have hsu : s ≤ u := leOfHom f
          refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ funext fun ⟨hu⟩ ↦ ?_
          by_cases hs : s ∈ barInterval a₀ b₀
          · change φ ((X.obj.map (homOfLE hsu) ≫ α u hu) v) =
              ((barFunctor K a₀ b₀).map f) (πApp s v) ⟨hu⟩
            have hrhs : ((barFunctor K a₀ b₀).map f) (πApp s v) ⟨hu⟩ = φ (α s hs v) :=
              intervalModule_map_apply_of_mem K f hs ⟨hu⟩ (πApp s v)
            rw [hα_comp hsu hs hu, hrhs]
          · have hsa : s < t r₀ := by_contra fun has ↦
              hs ⟨le_of_not_gt has, (ENNReal.coe_le_coe.mpr hsu).trans_lt hu.2⟩
            have hv0 : v = 0 := congr(($((IsZero.iff_id_eq_zero _).mp (hzero_before hsa))).hom v)
            change ((X.obj.map f ≫ πApp u).hom v) ⟨hu⟩ =
              ((πApp s ≫ (barFunctor K a₀ b₀).map f).hom v) ⟨hu⟩
            rw [hv0, map_zero, map_zero] }
    have hgπ : g ≫ π = 𝟙 (barModule K a₀ b₀) := by
      refine (tamePersistenceProperty K).hom_ext <| NatTrans.ext <| funext fun s ↦ ?_
      refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ funext fun ⟨hs⟩ ↦ ?_
      change φ (α s hs (g.hom.app s f)) = f ⟨hs⟩
      rw [barSectionHom_app_apply_of_mem x hvanish hs f, map_smul, map_smul]
      have hα_x : (X.obj.map (homOfLE (mem_barInterval_iff.mp hs).1) ≫ α s hs) x = y := by
        rw [hα_comp (mem_barInterval_iff.mp hs).1 (left_mem_barInterval hab₀) hs]
        have hr₀₁_le : a₀ ≤ t r₁ := ht.strictMono.monotone hr₀₁; simp [α, hr₀₁_le, y]
      rw [show α s hs (X.obj.map (homOfLE (mem_barInterval_iff.mp hs).1) x) = y from hα_x,
        hφ, smul_eq_mul, mul_one]
    -- Step 4: Split `X ≅ barModule K a₀ b₀ ⊞ kernel π` and apply induction.
    let Z := Limits.kernel π
    let r₂ : X ⟶ Z := Limits.kernel.lift π (𝟙 X - π ≫ g) (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hgπ, Category.comp_id, sub_self])
    have hιr₂ : Limits.kernel.ι π ≫ r₂ = 𝟙 Z := by
      rw [← cancel_mono (Limits.kernel.ι π), Category.assoc, Limits.kernel.lift_ι,
        Preadditive.comp_sub, Category.comp_id, ← Category.assoc, Limits.kernel.condition,
        zero_comp, sub_zero, Category.id_comp]
    let eSplit : X ≅ barModule K a₀ b₀ ⊞ Z := TauCeti.isoBiprodOfRetracts g π (Limits.kernel.ι π)
      r₂ hgπ hιr₂ (by rw [Limits.kernel.lift_ι, add_sub_cancel])
    have htZ : tameGridAxiom Z.obj t :=
      tameGridAxiom_of_retract ht (Limits.kernel.ι π).hom r₂.hom congr(($hιr₂).hom)
    have hdim_eq (s : NNReal) : Module.finrank K (X.obj.obj s) =
        Module.finrank K ((barModule K a₀ b₀).obj.obj s) + Module.finrank K (Z.obj.obj s) := by
      let F : Fin 2 → TamePersistenceModule K := Fin.cons (barModule K a₀ b₀) (fun _ ↦ Z)
      let eF : X ≅ ⨁ F := eSplit ≪≫ (biproductConsIso _ _ ≪≫
        biprod.mapIso (Iso.refl _) (biproductUniqueIso fun _ : Fin 1 ↦ Z)).symm
      let es : X.obj.obj s ≃ₗ[K] (⨁ F).obj.obj s :=
        (((evaluation NNReal (ModuleCat.{u} K)).obj s).mapIso
          ((tamePersistenceProperty K).ι.mapIso eF)).toLinearEquiv
      rw [es.finrank_eq, (biproductStalkLinearEquiv F s).finrank_eq,
        Module.finrank_pi_fintype K, Fin.sum_univ_two]; rfl
    have hbar_pos : 1 ≤ ∑ r : Fin (m + 1), Module.finrank K ((barModule K a₀ b₀).obj.obj (t r)) :=
      (finrank_barFunctor_obj_of_mem K (left_mem_barInterval hab₀)).symm.le.trans
        (Finset.single_le_sum (f := fun r ↦ Module.finrank K ((barModule K a₀ b₀).obj.obj (t r)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀))
    simp_rw [hdim_eq, Finset.sum_add_distrib] at hsum hle
    obtain ⟨k', a', b', hab', ⟨eZ⟩⟩ := exists_barcodeDecomposition_of_grid n Z htZ (by omega)
    exact ⟨k' + 1, Fin.cons a₀ a', Fin.cons b₀ b', Fin.forall_fin_succ.mpr ⟨hab₀, hab'⟩,
      ⟨eSplit ≪≫ biprod.mapIso (Iso.refl _) eZ ≪≫ (barDirectSumConsIso' a₀ a' b₀ b').symm⟩⟩

/-- **Structure Theorem — Existence**: every 1-parameter tame persistence module `X` over a field
`K` decomposes into a finite direct sum of nondegenerate half-open bars. -/
theorem exists_barcodeDecomposition (X : TamePersistenceModule K) :
    ∃ (k : ℕ) (a : Fin k → NNReal) (b : Fin k → ENNReal),
      (∀ i : Fin k, (a i : ENNReal) < b i) ∧ Nonempty (X ≅ barDirectSum K a b) := by
  obtain ⟨_, _, _, ht⟩ := X.property; exact exists_barcodeDecomposition_of_grid _ X ht le_rfl

private lemma card_filter_succAbove_add {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P]
    (i₀ : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin n ↦ P (i₀.succAbove i)).card + (if P i₀ then 1 else 0) =
      (Finset.univ.filter P).card := by
  have hmap : (Finset.univ.filter fun i : Fin n ↦ P (i₀.succAbove i)).map i₀.succAboveEmb =
      (Finset.univ.filter P).erase i₀ := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Fin.succAboveEmb_apply]
    refine ⟨fun ⟨i, hPi, hi⟩ ↦ ⟨hi ▸ Fin.succAbove_ne i₀ i, hi ▸ hPi⟩, fun ⟨hne, hPx⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne; exact ⟨i, hPx, rfl⟩
  rw [← Finset.card_map i₀.succAboveEmb, hmap]
  by_cases h : P i₀
  · simp only [h, ↓reduceIte]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)
  · simp only [h, ↓reduceIte, add_zero]; rw [Finset.erase_eq_of_notMem (by simp [h])]

private theorem exists_equiv_of_card_bar_filter_eq :
    ∀ {k ℓ : ℕ} {a : Fin k → NNReal} {b : Fin k → ENNReal}, (∀ i, (a i : ENNReal) < b i) →
      ∀ {c : Fin ℓ → NNReal} {d : Fin ℓ → ENNReal}, (∀ j, (c j : ENNReal) < d j) →
      (∀ ⦃s u : NNReal⦄, s ≤ u →
        (Finset.univ.filter fun i : Fin k ↦ a i ≤ s ∧ (u : ENNReal) < b i).card =
          (Finset.univ.filter fun j : Fin ℓ ↦ c j ≤ s ∧ (u : ENNReal) < d j).card) →
      ∃ e : Fin k ≃ Fin ℓ, ∀ i, a i = c (e i) ∧ b i = d (e i)
  | 0, ℓ, _, _, _, c, d, hcd, hcard => by
    rcases ℓ with _ | ℓ
    · exact ⟨Equiv.refl (Fin 0), fun i ↦ i.elim0⟩
    · have h0 : (0 : Fin (ℓ + 1)) ∈
          Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ c j ≤ c 0 ∧ (c 0 : ENNReal) < d j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, le_rfl, hcd 0⟩
      exact ((Finset.card_pos.mpr ⟨0, h0⟩).ne'
        (by simpa using (hcard (le_rfl : c 0 ≤ c 0)).symm)).elim
  | k + 1, ℓ, a, b, hab, c, d, hcd, hcard => by
    classical
    -- Step 1: Pick minimal birth `aMin` and maximal death `bMax` among bars born at `aMin`.
    let births : Finset NNReal := Finset.univ.image a ∪ Finset.univ.image c
    have hbirths : births.Nonempty :=
      ⟨a 0, Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ 0))⟩
    let aMin := births.min' hbirths
    have ha_ge (i : Fin (k + 1)) : aMin ≤ a i :=
      Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    have hc_ge (j : Fin ℓ) : aMin ≤ c j :=
      Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c (Finset.mem_univ j)))
    let deaths : Finset ENNReal := ((Finset.univ.filter fun i ↦ a i = aMin).image b) ∪
      ((Finset.univ.filter fun j ↦ c j = aMin).image d)
    have hdeaths : deaths.Nonempty := by
      rcases Finset.mem_union.mp (Finset.min'_mem births hbirths) with ha0 | hc0
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha0
        exact ⟨b i, Finset.mem_union_left _
          (Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))⟩
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc0
        exact ⟨d j, Finset.mem_union_right _
          (Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))⟩
    let bMax := deaths.max' hdeaths
    have hexMax : ((∃ i, a i = aMin ∧ b i = bMax) ∨ (∃ j, c j = aMin ∧ d j = bMax)) ∧
        (aMin : ENNReal) < bMax := by
      rcases Finset.mem_union.mp (Finset.max'_mem deaths hdeaths) with hb0 | hd0
      · obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hb0; have hai := (Finset.mem_filter.mp hi).2
        refine ⟨Or.inl ⟨i, hai, hbi⟩, ?_⟩
        change (aMin : ENNReal) < deaths.max' hdeaths; rw [← hbi, ← hai]; exact hab i
      · obtain ⟨j, hj, hdj⟩ := Finset.mem_image.mp hd0; have hcj := (Finset.mem_filter.mp hj).2
        refine ⟨Or.inr ⟨j, hcj, hdj⟩, ?_⟩
        change (aMin : ENNReal) < deaths.max' hdeaths; rw [← hdj, ← hcj]; exact hcd j
    -- Step 2: Evaluate rank equality at `(aMin, M)` to match multiplicity of `(aMin, bMax)`.
    let B : Finset ENNReal := insert (aMin : ENNReal) (deaths.erase bMax)
    let M : ENNReal := B.max' (Finset.insert_nonempty _ _)
    have hM_lt : M < bMax := by
      rcases Finset.mem_insert.mp (Finset.max'_mem B (Finset.insert_nonempty _ _)) with hM | hM
      · change B.max' (Finset.insert_nonempty _ _) < bMax; rw [hM]; exact hexMax.2
      · exact lt_of_le_of_ne (Finset.le_max' deaths M (Finset.mem_of_mem_erase hM))
          (Finset.ne_of_mem_erase hM)
    let u : NNReal := M.toNNReal
    have hu_coe : (u : ENNReal) = M := ENNReal.coe_toNNReal (hM_lt.trans_le le_top).ne
    have ha_le_u : aMin ≤ u := ENNReal.coe_le_coe.mp
      (hu_coe.symm ▸ Finset.le_max' B (aMin : ENNReal) (Finset.mem_insert_self _ _))
    have hiff {n : ℕ} (x : Fin n → NNReal) (y : Fin n → ENNReal) (hx : ∀ r, aMin ≤ x r)
        (hy : ∀ r, x r = aMin → y r ∈ deaths) (r : Fin n) :
        (x r ≤ aMin ∧ (u : ENNReal) < y r) ↔ x r = aMin ∧ y r = bMax := by
      refine ⟨fun ⟨hle, hlt⟩ ↦ ?_, fun ⟨hxr, hyr⟩ ↦ ⟨hxr.le, hu_coe ▸ hyr ▸ hM_lt⟩⟩
      have hx_eq : x r = aMin := le_antisymm hle (hx r)
      refine ⟨hx_eq, by_contra fun hne ↦ not_lt_of_ge ?_ (hu_coe ▸ hlt)⟩
      exact Finset.le_max' B (y r)
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hy r hx_eq⟩))
    have hL := hiff a b ha_ge fun i hi ↦ Finset.mem_union_left _
      (Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
    have hR := hiff c d hc_ge fun j hj ↦ Finset.mem_union_right _
      (Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    have hcard_eq : (Finset.univ.filter fun i : Fin (k + 1) ↦ a i = aMin ∧ b i = bMax).card =
        (Finset.univ.filter fun j : Fin ℓ ↦ c j = aMin ∧ d j = bMax).card := by
      simpa only [hL, hR] using hcard ha_le_u
    have hboth_pos : 0 < (Finset.univ.filter fun i : Fin (k + 1) ↦ a i = aMin ∧ b i = bMax).card ∧
        0 < (Finset.univ.filter fun j : Fin ℓ ↦ c j = aMin ∧ d j = bMax).card := by
      rcases hexMax.1 with ⟨i, hai, hbi⟩ | ⟨j, hcj, hdj⟩
      · have hp : 0 < (Finset.univ.filter fun i : Fin (k + 1) ↦ a i = aMin ∧ b i = bMax).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai, hbi⟩⟩
        exact ⟨hp, hcard_eq ▸ hp⟩
      · have hp : 0 < (Finset.univ.filter fun j : Fin ℓ ↦ c j = aMin ∧ d j = bMax).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj, hdj⟩⟩
        exact ⟨hcard_eq.symm ▸ hp, hp⟩
    -- Step 3: Peel off matched pair `(i₀, j₀)` and recurse on the remaining indices.
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hboth_pos.1
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hboth_pos.2
    obtain ⟨hai₀, hbi₀⟩ := (Finset.mem_filter.mp hi₀).2
    obtain ⟨hcj₀, hdj₀⟩ := (Finset.mem_filter.mp hj₀).2
    rcases ℓ with _ | ℓ'
    · exact j₀.elim0
    obtain ⟨e', he'⟩ := exists_equiv_of_card_bar_filter_eq
      (fun i ↦ hab (i₀.succAbove i)) (fun j ↦ hcd (j₀.succAbove j)) fun s' u' hsu' ↦ by
        have hsumL := card_filter_succAbove_add
          (fun i : Fin (k + 1) ↦ a i ≤ s' ∧ (u' : ENNReal) < b i) i₀
        have hsumR := card_filter_succAbove_add
          (fun j : Fin (ℓ' + 1) ↦ c j ≤ s' ∧ (u' : ENNReal) < d j) j₀
        have htop := hcard hsu'; simp only [hai₀, hbi₀, hcj₀, hdj₀] at hsumL hsumR; omega
    refine ⟨(finSuccEquiv' i₀).trans ((Equiv.optionCongr e').trans (finSuccEquiv' j₀).symm),
      fun i ↦ ?_⟩
    rcases eq_or_ne i i₀ with rfl | hne
    · simp [hai₀, hbi₀, hcj₀, hdj₀]
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hne; simpa using he' i'

/-- **Structure Theorem — Uniqueness**: any two decompositions of isomorphic tame persistence
modules into nondegenerate bars match up to a bijection of index sets. -/
theorem barcodeDecomposition_unique {k ℓ : ℕ} {a : Fin k → NNReal} {b : Fin k → ENNReal}
    (hab : ∀ i : Fin k, (a i : ENNReal) < b i) {c : Fin ℓ → NNReal} {d : Fin ℓ → ENNReal}
    (hcd : ∀ j : Fin ℓ, (c j : ENNReal) < d j)
    (hiso : Nonempty (barDirectSum K a b ≅ barDirectSum K c d)) :
    ∃ e : Fin k ≃ Fin ℓ, ∀ i : Fin k, a i = c (e i) ∧ b i = d (e i) := by
  obtain ⟨eIso⟩ := hiso; refine exists_equiv_of_card_bar_filter_eq hab hcd fun s u hsu ↦ ?_
  have h := finrank_range_map_of_iso eIso hsu
  rwa [finrank_range_barDirectSum_map, finrank_range_barDirectSum_map] at h

/-- Any two nondegenerate bar decompositions of isomorphic objects have equal bar counts `k = ℓ`. -/
theorem barcodeDecomposition_length_eq {k ℓ : ℕ} {a : Fin k → NNReal} {b : Fin k → ENNReal}
    (hab : ∀ i : Fin k, (a i : ENNReal) < b i) {c : Fin ℓ → NNReal} {d : Fin ℓ → ENNReal}
    (hcd : ∀ j : Fin ℓ, (c j : ENNReal) < d j)
    (hiso : Nonempty (barDirectSum K a b ≅ barDirectSum K c d)) : k = ℓ := by
  obtain ⟨e, _⟩ := barcodeDecomposition_unique hab hcd hiso; simpa using Fintype.card_congr e

/-- Permutation form of barcode uniqueness when both decompositions are indexed by `Fin k`. -/
theorem barcodeDecomposition_unique_perm {k : ℕ} {a c : Fin k → NNReal} {b d : Fin k → ENNReal}
    (hab : ∀ i : Fin k, (a i : ENNReal) < b i) (hcd : ∀ i : Fin k, (c i : ENNReal) < d i)
    (hiso : Nonempty (barDirectSum K a b ≅ barDirectSum K c d)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, a i = c (σ i) ∧ b i = d (σ i) :=
  barcodeDecomposition_unique hab hcd hiso

end StructureTheorem

section RankAndIndecomposables

/-- Bundled finite nondegenerate barcode decomposition of `X : TamePersistenceModule K`. -/
structure BarcodeDecomposition {K : Type u} [Field K] (X : TamePersistenceModule K) where
  /-- Number of nondegenerate bars in the decomposition. -/
  length : ℕ
  /-- Birth parameter of each bar. -/
  birth : Fin length → NNReal
  /-- Death parameter of each bar. -/
  death : Fin length → ENNReal
  /-- Every bar in the decomposition satisfies `(birth i : ENNReal) < death i`. -/
  birth_lt_death : ∀ i : Fin length, (birth i : ENNReal) < death i
  /-- Isomorphism between `X` and the direct sum of its bars. -/
  iso : X ≅ barDirectSum K birth death

variable {K : Type u} [Field K]

/-- Every tame persistence module admits a `BarcodeDecomposition`. -/
instance instNonemptyBarcodeDecomposition (X : TamePersistenceModule K) :
    Nonempty (BarcodeDecomposition X) := by
  obtain ⟨k, a, b, hab, ⟨e⟩⟩ := exists_barcodeDecomposition X; exact ⟨⟨k, a, b, hab, e⟩⟩

/-- Canonical chosen barcode decomposition of `X : TamePersistenceModule K`. -/
@[expose] noncomputable def chosenBarcode (X : TamePersistenceModule K) : BarcodeDecomposition X :=
  (instNonemptyBarcodeDecomposition X).some

/-- Definitional unfolding of `PaperLib.CategoryTheory.TamePersistenceModule.chosenBarcode`. -/
lemma chosenBarcode_def (X : TamePersistenceModule K) :
    chosenBarcode X = (instNonemptyBarcodeDecomposition X).some := rfl

/-- The barcode rank (total number of nondegenerate bars) of `X : TamePersistenceModule K`. -/
@[expose] noncomputable def rank (X : TamePersistenceModule K) : ℕ := (chosenBarcode X).length

/-- Definitional unfolding of `PaperLib.CategoryTheory.TamePersistenceModule.rank`. -/
lemma rank_def (X : TamePersistenceModule K) : rank X = (chosenBarcode X).length := rfl

/-- Every `BarcodeDecomposition` of `X` has length equal to `rank X`. -/
theorem BarcodeDecomposition.length_eq_rank {X : TamePersistenceModule K}
    (D : BarcodeDecomposition X) : D.length = rank X :=
  barcodeDecomposition_length_eq D.birth_lt_death (chosenBarcode X).birth_lt_death
    ⟨D.iso.symm ≪≫ (chosenBarcode X).iso⟩

/-- Isomorphic tame persistence modules have equal barcode rank. -/
theorem rank_congr_iso {X Y : TamePersistenceModule K} (e : X ≅ Y) : rank X = rank Y :=
  (BarcodeDecomposition.length_eq_rank
    ⟨(chosenBarcode Y).length, (chosenBarcode Y).birth, (chosenBarcode Y).death,
      (chosenBarcode Y).birth_lt_death, e ≪≫ (chosenBarcode Y).iso⟩).symm

private noncomputable def barDirectSumUniqueIso (a : Fin 1 → NNReal) (b : Fin 1 → ENNReal) :
    barDirectSum K a b ≅ barModule K (a 0) (b 0) :=
  biproductUniqueIso fun i : Fin 1 ↦ barModule K (a i) (b i)

/-- Every zero object in `TamePersistenceModule K` has barcode rank `0`. -/
theorem rank_of_isZero {X : TamePersistenceModule K} (hX : IsZero X) : rank X = 0 :=
  (BarcodeDecomposition.length_eq_rank
    ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, hX.iso isZero_barDirectSum_zero⟩).symm

/-- The zero tame persistence module has barcode rank `0`. -/
@[simp] theorem rank_zero : rank (0 : TamePersistenceModule K) = 0 :=
  rank_of_isZero (isZero_zero _)

/-- Every nondegenerate bar `barModule K a b` (`↑a < b`) has barcode rank `1`. -/
@[simp] theorem rank_barModule_of_lt {a : NNReal} {b : ENNReal} (hab : (a : ENNReal) < b) :
    rank (barModule K a b) = 1 :=
  (BarcodeDecomposition.length_eq_rank
    ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ hab, (barDirectSumUniqueIso _ _).symm⟩).symm

/-- The barcode rank of `barDirectSum K a b` with nondegenerate bars equals `k`. -/
@[simp] theorem rank_barDirectSum {k : ℕ} {a : Fin k → NNReal} {b : Fin k → ENNReal}
    (hab : ∀ i : Fin k, (a i : ENNReal) < b i) : rank (barDirectSum K a b) = k :=
  (BarcodeDecomposition.length_eq_rank ⟨k, a, b, hab, Iso.refl _⟩).symm

private lemma exists_barDirectSum_biprod :
    ∀ {k₁ k₂ : ℕ} {a₁ : Fin k₁ → NNReal} {b₁ : Fin k₁ → ENNReal}, (∀ i, (a₁ i : ENNReal) < b₁ i) →
      ∀ {a₂ : Fin k₂ → NNReal} {b₂ : Fin k₂ → ENNReal}, (∀ j, (a₂ j : ENNReal) < b₂ j) →
      ∃ (a : Fin (k₂ + k₁) → NNReal) (b : Fin (k₂ + k₁) → ENNReal), (∀ i, (a i : ENNReal) < b i) ∧
        Nonempty (barDirectSum K a₁ b₁ ⊞ barDirectSum K a₂ b₂ ≅ barDirectSum K a b)
  | 0, _, _, _, _, a₂, b₂, hab₂ => by
    have hZ : IsZero (barDirectSum K Fin.elim0 Fin.elim0) := isZero_barDirectSum_zero
    exact ⟨a₂, b₂, hab₂, ⟨biprod.mapIso (isZero_barDirectSum_zero.iso hZ) (Iso.refl _) ≪≫
      { hom := biprod.snd, inv := biprod.inr, inv_hom_id := biprod.inr_snd, hom_inv_id := by
          rw [← biprod.total, hZ.eq_of_tgt (biprod.fst : _ ⟶ _) 0, zero_comp, zero_add] }⟩⟩
  | k₁ + 1, _, a₁, b₁, hab₁, a₂, b₂, hab₂ => by
    obtain ⟨a', b', hab', ⟨e'⟩⟩ := exists_barDirectSum_biprod (fun i ↦ hab₁ i.succ) hab₂
    exact ⟨Fin.cons (a₁ 0) a', Fin.cons (b₁ 0) b', Fin.forall_fin_succ.mpr ⟨hab₁ 0, hab'⟩,
      ⟨biprod.mapIso (barDirectSumConsIso a₁ b₁) (Iso.refl _) ≪≫ biprod.associator _ _ _ ≪≫
        biprod.mapIso (Iso.refl _) e' ≪≫ (barDirectSumConsIso' (a₁ 0) a' (b₁ 0) b').symm⟩⟩

/-- Barcode rank is additive across binary biproducts in `TamePersistenceModule K`. -/
@[simp] theorem rank_biprod (X Y : TamePersistenceModule K) : rank (X ⊞ Y) = rank X + rank Y := by
  let DX := chosenBarcode X; let DY := chosenBarcode Y
  obtain ⟨a, b, hab, ⟨e⟩⟩ :=
    exists_barDirectSum_biprod (K := K) DX.birth_lt_death DY.birth_lt_death
  exact (BarcodeDecomposition.length_eq_rank
    (X := X ⊞ Y) ⟨DY.length + DX.length, a, b, hab, biprod.mapIso DX.iso DY.iso ≪≫ e⟩).symm.trans
    (Nat.add_comm _ _)

/-- Every indecomposable tame persistence module is isomorphic to a nondegenerate bar. -/
theorem exists_iso_barModule_of_indecomposable {X : TamePersistenceModule K}
    (hX : Indecomposable X) :
    ∃ (a : NNReal) (b : ENNReal), (a : ENNReal) < b ∧ Nonempty (X ≅ barModule K a b) := by
  obtain ⟨len, a, b, hab, e⟩ := chosenBarcode X
  rcases len with _ | _ | k''
  · exact (hX.1 (isZero_barDirectSum_zero.of_iso e)).elim
  · exact ⟨a 0, b 0, hab 0, ⟨e ≪≫ barDirectSumUniqueIso a b⟩⟩
  · exfalso
    rcases hX.2 _ _ (e ≪≫ barDirectSumConsIso a b) with hZ₁ | hZ₂
    · exact not_le_of_gt (hab 0) ((isZero_barModule_iff K _ _).mp hZ₁)
    · have hr0 : rank (barDirectSum K (Fin.tail a) (Fin.tail b)) = 0 := rank_of_isZero hZ₂
      rw [rank_barDirectSum (K := K) (a := Fin.tail a) (b := Fin.tail b)
        (fun i ↦ hab i.succ)] at hr0
      exact Nat.succ_ne_zero k'' hr0

/-- Classification of indecomposable objects in `TamePersistenceModule K`. -/
theorem indecomposable_iff_exists_iso_barModule (X : TamePersistenceModule K) :
    Indecomposable X ↔
      ∃ (a : NNReal) (b : ENNReal), (a : ENNReal) < b ∧ Nonempty (X ≅ barModule K a b) := by
  refine ⟨exists_iso_barModule_of_indecomposable, fun ⟨a, b, hab, ⟨e⟩⟩ ↦ ?_⟩
  have hbar := indecomposable_barModule K hab
  exact ⟨fun hZX ↦ hbar.1 (hZX.of_iso e.symm), fun Y Z eYZ ↦ hbar.2 Y Z (e.symm ≪≫ eYZ)⟩

end RankAndIndecomposables

end TamePersistenceModule

section ProjectiveBars

/-- Corepresentability of evaluation at `a : NNReal` by the infinite bar `barModule K a ⊤`. -/
noncomputable def barHomTopLinearEquiv (K : Type u) [Field K] (a : NNReal)
    (X : TamePersistenceModule K) : (barModule K a ⊤ ⟶ X) ≃ₗ[K] X.obj.obj a where
  toFun f := (f.hom.app a).hom ((intervalModuleObjLinearEquiv K
    (left_mem_barInterval (ENNReal.coe_lt_top : (a : ENNReal) < ⊤))).symm 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := barSectionHom x fun _ hau hu ↦ (hu ⟨hau, ENNReal.coe_lt_top⟩).elim
  left_inv f := by
    have ha : a ∈ barInterval a ⊤ := left_mem_barInterval ENNReal.coe_lt_top
    let gen : (intervalModule K (barInterval a ⊤)).obj a :=
      (intervalModuleObjLinearEquiv K ha).symm (1 : K)
    let fNat : intervalModule K (barInterval a ⊤) ⟶ X.obj := f.hom
    refine (tamePersistenceProperty K).hom_ext <| NatTrans.ext <| funext fun s ↦ ?_
    by_cases hs : s ∈ barInterval a ⊤
    · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ ?_
      let g' : (intervalModule K (barInterval a ⊤)).obj s := g
      have has : a ≤ s := (mem_barInterval_iff.mp hs).1
      change ((barSectionHom ((fNat.app a).hom gen) _).hom.app s).hom g' = (fNat.app s).hom g'
      rw [barSectionHom_app_apply_of_mem _ _ hs g']
      have hg_map :
          (intervalModule K (barInterval a ⊤)).map (homOfLE has) (g' ⟨hs⟩ • gen) = g' := by
        have hsmul : g' ⟨hs⟩ • gen = (intervalModuleObjLinearEquiv K ha).symm (g' ⟨hs⟩) := by
          dsimp [gen]; rw [← map_smul, smul_eq_mul, mul_one]
        rw [hsmul, intervalModule_map_symm_apply K (homOfLE has) ha hs,
          ← intervalModuleObjLinearEquiv_apply K hs g']
        exact (intervalModuleObjLinearEquiv K hs).symm_apply_apply g'
      have hnat := congrArg (fun m ↦ m.hom (g' ⟨hs⟩ • gen)) (fNat.naturality (homOfLE has))
      change (fNat.app s).hom
          ((intervalModule K (barInterval a ⊤)).map (homOfLE has) (g' ⟨hs⟩ • gen)) =
        (X.obj.map (homOfLE has)).hom ((fNat.app a).hom (g' ⟨hs⟩ • gen)) at hnat
      rw [hg_map, map_smul, map_smul] at hnat; exact hnat.symm
    · exact (isZero_intervalModule_obj_of_notMem K hs).eq_of_src _ _
  right_inv x := by
    have ha : a ∈ barInterval a ⊤ := left_mem_barInterval ENNReal.coe_lt_top
    let gen : (intervalModule K (barInterval a ⊤)).obj a :=
      (intervalModuleObjLinearEquiv K ha).symm (1 : K)
    change ((barSectionHom x _).hom.app a).hom gen = x
    rw [barSectionHom_app_apply_of_mem _ _ ha gen]; dsimp [gen]
    rw [intervalModuleObjLinearEquiv_symm_apply K ha 1 ⟨ha⟩, one_smul, X.obj.map_id]; rfl

/-- Evaluating `barHomTopLinearEquiv K a X` on `f` applies `f.hom.app a` to the generator at `a`. -/
@[simp] lemma barHomTopLinearEquiv_apply (K : Type u) [Field K] (a : NNReal)
    (X : TamePersistenceModule K) (f : barModule K a ⊤ ⟶ X) :
    barHomTopLinearEquiv K a X f = (f.hom.app a).hom ((intervalModuleObjLinearEquiv K
      (left_mem_barInterval (ENNReal.coe_lt_top : (a : ENNReal) < ⊤))).symm 1) := by rfl

/-- Pointwise action of `(barHomTopLinearEquiv K a X).symm x` at `s ∈ barInterval a ⊤`. -/
lemma barHomTopLinearEquiv_symm_app_apply_of_mem (K : Type u) [Field K] (a : NNReal)
    (X : TamePersistenceModule K) (x : X.obj.obj a) {s : NNReal} (hs : s ∈ barInterval a ⊤)
    (g : (barFunctor K a ⊤).obj s) :
    ((barHomTopLinearEquiv K a X).symm x).hom.app s g =
      g ⟨hs⟩ • X.obj.map (homOfLE (mem_barInterval_iff.mp hs).1) x :=
  barSectionHom_app_apply_of_mem x (fun _ hau hu ↦ (hu ⟨hau, ENNReal.coe_lt_top⟩).elim) hs g

/-- Every infinite bar `barModule K a ⊤` is a projective object in `TamePersistenceModule K`. -/
instance instProjectiveBarModuleTop (K : Type u) [Field K] (a : NNReal) :
    Projective (barModule K a ⊤) :=
  Projective.mk fun {X Y} f e _ ↦ by
    obtain ⟨x, hx⟩ := ((ModuleCat.epi_iff_surjective (e.hom.app a)).mp
      ((epi_iff_app_epi e).mp inferInstance a)) (barHomTopLinearEquiv K a Y f)
    refine ⟨(barHomTopLinearEquiv K a X).symm x, (barHomTopLinearEquiv K a Y).injective ?_⟩
    have hcomp : barHomTopLinearEquiv K a Y ((barHomTopLinearEquiv K a X).symm x ≫ e) =
        (e.hom.app a).hom (barHomTopLinearEquiv K a X ((barHomTopLinearEquiv K a X).symm x)) := rfl
    rw [hcomp, (barHomTopLinearEquiv K a X).apply_symm_apply, hx]

/-- The canonical composite `barModule K b ⊤ ⟶ barModule K a ⊤ ⟶ barModule K a b` vanishes for all
`a ≤ b` in `NNReal`. -/
theorem barHom_comp_barHom_eq_zero (K : Type u) [Field K] {a b : NNReal} (ha : a ≤ b) :
    barHom K ha (le_rfl : (⊤ : ENNReal) ≤ ⊤) ≫
      barHom K (le_rfl : a ≤ a) (le_top : (b : ENNReal) ≤ ⊤) = 0 := by
  refine (tamePersistenceProperty K).hom_ext <| NatTrans.ext <| funext fun s ↦ ?_
  rcases lt_or_ge s b with hsb | hbs
  · exact (isZero_intervalModule_obj_of_notMem K (by simp [not_le.mpr hsb])).eq_of_src _ _
  · exact (isZero_intervalModule_obj_of_notMem K (by simp [not_lt.mpr hbs])).eq_of_tgt _ _

/-- Canonical two-term projective resolution
`0 → barModule K b ⊤ → barModule K a ⊤ → barModule K a b → 0` of any finite bar. -/
theorem shortExact_barModule_resolution (K : Type u) [Field K] {a b : NNReal} (ha : a ≤ b) :
    (ShortComplex.mk (barHom K ha (le_rfl : (⊤ : ENNReal) ≤ ⊤))
      (barHom K (le_rfl : a ≤ a) (le_top : (b : ENNReal) ≤ ⊤))
      (barHom_comp_barHom_eq_zero K ha)).ShortExact := by
  have hmono : Mono (barHom K ha (le_rfl : (⊤ : ENNReal) ≤ ⊤)) :=
    (mono_barModule_hom_iff ENNReal.coe_lt_top _).mpr
      ⟨barHom_ne_zero K ha ENNReal.coe_lt_top le_rfl, rfl⟩
  have hepi : Epi (barHom K (le_rfl : a ≤ a) (le_top : (b : ENNReal) ≤ ⊤)) := by
    rcases eq_or_lt_of_le ha with rfl | hab
    · exact ⟨fun g₁ g₂ _ ↦ ((isZero_barModule_iff K a a).mpr le_rfl).eq_of_src g₁ g₂⟩
    · exact (epi_barModule_hom_iff (ENNReal.coe_lt_coe.mpr hab) _).mpr
        ⟨barHom_ne_zero K le_rfl (ENNReal.coe_lt_coe.mpr hab) le_top, rfl⟩
  refine ShortComplex.ShortExact.mk' ((exact_iff_app_exact _).mpr fun s ↦ ?_) hmono hepi
  rw [ShortComplex.moduleCat_exact_iff]; intro (x₂ : (barFunctor K a ⊤).obj s) hx₂
  let x₂' : (intervalModule K (barInterval a ⊤)).obj s := x₂
  by_cases hsb : s ∈ barInterval b ⊤
  · have hsa : s ∈ barInterval a ⊤ := ⟨ha.trans (mem_barInterval_iff.mp hsb).1, ENNReal.coe_lt_top⟩
    let x₁ : (barFunctor K b ⊤).obj s := (intervalModuleObjLinearEquiv K hsb).symm (x₂' ⟨hsa⟩)
    refine ⟨x₁, funext fun ⟨hsa'⟩ ↦ ?_⟩
    change ((barFunctorHom K ha (le_rfl : (⊤ : ENNReal) ≤ ⊤)).app s x₁) ⟨hsa'⟩ = x₂' ⟨hsa'⟩
    rw [barFunctorHom_app_apply_of_mem K ha (le_rfl : (⊤ : ENNReal) ≤ ⊤) hsb ⟨hsa'⟩ x₁]
    exact intervalModuleObjLinearEquiv_symm_apply K hsb (x₂' ⟨hsa⟩) ⟨hsb⟩
  · refine ⟨0, (map_zero _).trans (funext fun ⟨hsa⟩ ↦ ?_)⟩
    have hsab : s ∈ barInterval a (b : ENNReal) := ⟨(mem_barInterval_iff.mp hsa).1,
      ENNReal.coe_lt_coe.mpr (not_le.mp fun hbs ↦ hsb ⟨hbs, ENNReal.coe_lt_top⟩)⟩
    have heval : ((barFunctorHom K le_rfl (le_top : (b : ENNReal) ≤ ⊤)).app s x₂) ⟨hsab⟩ = 0 :=
      congrFun hx₂ ⟨hsab⟩
    rwa [barFunctorHom_app_apply_of_mem K le_rfl (le_top : (b : ENNReal) ≤ ⊤) hsa ⟨hsab⟩ x₂,
      eq_comm] at heval

end ProjectiveBars

end PaperLib.CategoryTheory
