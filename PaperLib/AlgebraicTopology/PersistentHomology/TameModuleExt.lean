module

public import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
public import PaperLib.AlgebraicTopology.PersistentHomology.ExtendedDiagramDist
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tame Persistence Modules, Finite-Type Interval Decompositions, and Canonical Barcodes

This module develops the structure theory of tame one-parameter persistence modules
`M : ℝ ⥤ ModuleCat.{u} K` over an arbitrary field `K`:

1. Regular and critical values (`IsRegularValue`, `criticalValues`) and the topological Critical
   Value Lemma (`isIso_map_of_disjoint_criticalValues`) showing that structure morphisms are
   isomorphisms across every order-convex subset disjoint from `criticalValues M`.
2. Tame persistence modules (`IsTamePersistenceModule`), bounded-below persistence modules
   (`IsBoundedBelowPersistenceModule`), and finite-type interval-decomposable persistence modules
   (`IsFiniteTypePersistenceModule`), together with the constructive equivalence
   `isFiniteTypePersistenceModule_iff_isTamePersistenceModule` proving that a persistence module
   is of finite type if and only if it is pointwise finite-dimensional with finitely many critical
   values.
3. The canonical extended persistence diagram `tameBarcode` of a bounded-below finite-type
   persistence module, proved independent of the chosen interval decomposition via off-critical
   persistent Betti counts (`exists_finset_persistentCount_tameBarcode_eq_persistentBetti`,
   `tameBarcode_eq_sum_of_iso`, `tameBarcode_congr_of_iso`, `tameBarcode_biprod`).

## Main declarations

- `CategoryTheory.IsRegularValue`, `CategoryTheory.criticalValues`,
  `CategoryTheory.isIso_map_of_disjoint_criticalValues`.
- `CategoryTheory.IsTamePersistenceModule`, `CategoryTheory.IsBoundedBelowPersistenceModule`,
  `CategoryTheory.IsFiniteTypePersistenceModule`,
  `CategoryTheory.isFiniteTypePersistenceModule_iff_isTamePersistenceModule`.
- `CategoryTheory.intervalDiagram`, `CategoryTheory.tameBarcode`,
  `CategoryTheory.exists_finset_persistentCount_tameBarcode_eq_persistentBetti`,
  `CategoryTheory.tameBarcode_eq_sum_of_iso`, `CategoryTheory.tameBarcode_congr_of_iso`,
  `CategoryTheory.tameBarcode_of_isZero`, `CategoryTheory.tameBarcode_intervalModule`,
  `CategoryTheory.tameBarcode_biprod`.

## Formalization notes

None.
-/

public section

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

universe v u

namespace CategoryTheory

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-! ### Internal functor-category biproduct helpers -/

section FunctorBiproductHelpers

private lemma isZero_biproduct_fin_zero {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] (F : Fin 0 → C) : IsZero (⨁ F) := by
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext'; intro i
  exact Fin.elim0 i

private noncomputable def functorBiproductPiEquiv {D : Type*} [Category* D]
    {K : Type u} [Field K] {m : ℕ} (F : Fin m → D ⥤ ModuleCat.{v} K) (d : D) :
    ((⨁ F).obj d) ≃ₗ[K] (∀ i : Fin m, (F i).obj d) where
  toFun z i := ((biproduct.π F i).app d).hom z
  map_add' z₁ z₂ := by ext i; exact map_add (((biproduct.π F i).app d).hom) z₁ z₂
  map_smul' r z := by ext i; exact map_smul (((biproduct.π F i).app d).hom) r z
  invFun g := ∑ i : Fin m, ((biproduct.ι F i).app d).hom (g i)
  left_inv z := by
    have htot : (∑ i : Fin m, biproduct.π F i ≫ biproduct.ι F i) = 𝟙 (⨁ F) := biproduct.total
    have happ := congrArg (fun η ↦ η.app d) htot
    simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app] at happ
    simpa only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp happ) z
  right_inv g := by
    ext i
    simp only [map_sum]
    have hterm : ∀ j : Fin m,
        ((biproduct.π F i).app d).hom (((biproduct.ι F j).app d).hom (g j)) =
          if j = i then g i else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have h1 := congrArg (fun η ↦ η.app d) (biproduct.ι_π_self F j)
        simp only [NatTrans.comp_app, NatTrans.id_app, ↓reduceIte] at h1 ⊢
        exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h1) (g j)
      · have h0 := congrArg (fun η ↦ η.app d) (biproduct.ι_π_ne F hji)
        simp only [NatTrans.comp_app, NatTrans.app_zero, hji, ↓reduceIte] at h0 ⊢
        exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h0) (g j)
    simp [hterm]

private lemma functorBiproductPiEquiv_map {D : Type*} [Category* D]
    {K : Type u} [Field K] {m : ℕ} (F : Fin m → D ⥤ ModuleCat.{v} K)
    {d d' : D} (f : d ⟶ d') (z : (⨁ F).obj d) (i : Fin m) :
    functorBiproductPiEquiv F d' (((⨁ F).map f).hom z) i =
      ((F i).map f).hom (functorBiproductPiEquiv F d z i) := by
  have hnat := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ((biproduct.π F i).naturality f)) z
  simpa only [functorBiproductPiEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ModuleCat.hom_comp, LinearMap.comp_apply] using hnat

private noncomputable def functorBiprodProdEquiv {D : Type*} [Category* D]
    {K : Type u} [Field K] (F G : D ⥤ ModuleCat.{v} K) (d : D) :
    ((F ⊞ G).obj d) ≃ₗ[K] ((F.obj d) × (G.obj d)) where
  toFun z := (((biprod.fst : F ⊞ G ⟶ F).app d).hom z, ((biprod.snd : F ⊞ G ⟶ G).app d).hom z)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun p := ((biprod.inl : F ⟶ F ⊞ G).app d).hom p.1 + ((biprod.inr : G ⟶ F ⊞ G).app d).hom p.2
  left_inv z := by
    have htot : (biprod.fst : F ⊞ G ⟶ F) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (F ⊞ G) :=
      biprod.total
    have happ := congrArg (fun η ↦ η.app d) htot
    simp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app] at happ
    simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp happ) z
  right_inv p := by
    have h11 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg (fun η ↦ η.app d)
      (biprod.inl_fst : (biprod.inl : F ⟶ F ⊞ G) ≫ biprod.fst = 𝟙 F))) p.1
    have h12 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg (fun η ↦ η.app d)
      (biprod.inl_snd : (biprod.inl : F ⟶ F ⊞ G) ≫ biprod.snd = 0))) p.1
    have h21 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg (fun η ↦ η.app d)
      (biprod.inr_fst : (biprod.inr : G ⟶ F ⊞ G) ≫ biprod.fst = 0))) p.2
    have h22 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg (fun η ↦ η.app d)
      (biprod.inr_snd : (biprod.inr : G ⟶ F ⊞ G) ≫ biprod.snd = 𝟙 G))) p.2
    simp only [NatTrans.comp_app, NatTrans.id_app, NatTrans.app_zero, ModuleCat.hom_comp,
      ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply] at h11 h12 h21 h22
    ext <;> simp [h11, h12, h21, h22]

private noncomputable def biprodBiproductSuccIso {C : Type*} [Category* C]
    [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C] {m : ℕ}
    (F : Fin (m + 1) → C) :
    F 0 ⊞ (⨁ fun i : Fin m ↦ F i.succ) ≅ ⨁ F where
  hom := biprod.desc (biproduct.ι F 0) (biproduct.desc fun i : Fin m ↦ biproduct.ι F i.succ)
  inv := biproduct.desc (Fin.cases biprod.inl
    fun i : Fin m ↦ biproduct.ι (fun k : Fin m ↦ F k.succ) i ≫ biprod.inr)
  hom_inv_id := by
    apply biprod.hom_ext'
    · simp
    · apply biproduct.hom_ext'; intro i; simp
  inv_hom_id := by
    apply biproduct.hom_ext'; intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp

private noncomputable def biprodBiproductAddIso {C : Type*} [Category* C]
    [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C] {m₁ m₂ : ℕ}
    (F : Fin (m₁ + m₂) → C) :
    (⨁ fun i : Fin m₁ ↦ F (Fin.castAdd m₂ i)) ⊞
      (⨁ fun j : Fin m₂ ↦ F (Fin.natAdd m₁ j)) ≅ ⨁ F where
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
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp
    · simp

private noncomputable def restrictDiagramFunctorBiproductIso
    {Q P : Type*} [Preorder Q] [Preorder P]
    {K : Type u} [Field K] {γ : Q → P} (hγ : Monotone γ) {m : ℕ}
    (F : Fin m → Preorder.Diagram P (ModuleCat.{v} K)) :
    (Preorder.restrictDiagramFunctor hγ).obj (⨁ F) ≅
      ⨁ fun i : Fin m ↦ (Preorder.restrictDiagramFunctor hγ).obj (F i) where
  hom := biproduct.lift fun i ↦ (Preorder.restrictDiagramFunctor hγ).map (biproduct.π F i)
  inv := biproduct.desc fun i ↦ (Preorder.restrictDiagramFunctor hγ).map (biproduct.ι F i)
  hom_inv_id := by
    have htot : (∑ i : Fin m, biproduct.π F i ≫ biproduct.ι F i) = 𝟙 (⨁ F) := biproduct.total
    rw [biproduct.lift_desc]
    ext q : 2
    have happ := congrArg (fun η ↦ η.app (γ q)) htot
    simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app,
      Preorder.restrictDiagramFunctor_map_app] at happ ⊢
    exact happ
  inv_hom_id := by
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro j
    rw [Category.assoc, Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
    ext q : 2
    by_cases hij : i = j
    · subst hij
      rw [biproduct.ι_π_self, ← Functor.map_comp, biproduct.ι_π_self, Functor.map_id]
    · rw [biproduct.ι_π_ne _ hij]
      have h0 := congrArg (fun η ↦ η.app (γ q)) (biproduct.ι_π_ne F hij)
      simp only [NatTrans.comp_app, NatTrans.app_zero,
        Preorder.restrictDiagramFunctor_map_app] at h0 ⊢
      exact h0

private noncomputable def restrictDiagramBiproductIso {Q P : Type*} [Preorder Q] [Preorder P]
    {K : Type u} [Field K] {γ : Q → P} (hγ : Monotone γ) {m : ℕ}
    (F : Fin m → Preorder.Diagram P (ModuleCat.{v} K)) :
    Preorder.restrictDiagram hγ (⨁ F) ≅ ⨁ fun i : Fin m ↦ Preorder.restrictDiagram hγ (F i) :=
  eqToIso (Preorder.restrictDiagramFunctor_obj hγ (⨁ F)).symm ≪≫
    restrictDiagramFunctorBiproductIso hγ F ≪≫
    biproduct.mapIso fun i ↦ eqToIso (Preorder.restrictDiagramFunctor_obj hγ (F i))

end FunctorBiproductHelpers

/-! ### Regular values, critical values, and the Critical Value Lemma -/

section RegularAndCriticalValues

variable {K : Type u} [Field K]

/-- A scale value `t : ℝ` is a *regular value* of a one-parameter persistence module
`M : ℝ ⥤ ModuleCat.{v} K` if `t` admits an open neighborhood `(a, b)` on which all transition
morphisms `M(s ≤ s')` are isomorphisms. -/
def IsRegularValue (M : ℝ ⥤ ModuleCat.{v} K) (t : ℝ) : Prop :=
  ∃ a b : ℝ, a < t ∧ t < b ∧
    ∀ ⦃s s' : ℝ⦄ (h : s ≤ s'), a < s → s' < b → IsIso (M.map (homOfLE h))

lemma isRegularValue_def (M : ℝ ⥤ ModuleCat.{v} K) (t : ℝ) :
    IsRegularValue M t =
      (∃ a b : ℝ, a < t ∧ t < b ∧
        ∀ ⦃s s' : ℝ⦄ (h : s ≤ s'), a < s → s' < b → IsIso (M.map (homOfLE h)) ) := by
  unfold IsRegularValue; rfl

@[simp, grind =]
lemma isRegularValue_iff {M : ℝ ⥤ ModuleCat.{v} K} {t : ℝ} :
    IsRegularValue M t ↔
      ∃ a b : ℝ, a < t ∧ t < b ∧
        ∀ ⦃s s' : ℝ⦄ (h : s ≤ s'), a < s → s' < b → IsIso (M.map (homOfLE h)) := by
  unfold IsRegularValue; rfl

/-- Natural-isomorphism invariance of `IsRegularValue`. -/
theorem IsRegularValue.ofIso {M N : ℝ ⥤ ModuleCat.{v} K} (e : M ≅ N) {t : ℝ}
    (ht : IsRegularValue M t) : IsRegularValue N t := by
  rcases isRegularValue_iff.mp ht with ⟨a, b, hat, htb, hiso⟩
  refine isRegularValue_iff.mpr ⟨a, b, hat, htb, fun s s' h hs hs' ↦ ?_⟩
  have hfac : N.map (homOfLE h) = e.inv.app s ≫ M.map (homOfLE h) ≫ e.hom.app s' := by
    rw [e.hom.naturality (homOfLE h), Iso.inv_hom_id_app_assoc]
  have := hiso h hs hs'
  rw [hfac]
  infer_instance

/-- The set of *critical values* of `M : ℝ ⥤ ModuleCat.{v} K`, i.e. real parameters that are not
regular values of `M`. -/
def criticalValues (M : ℝ ⥤ ModuleCat.{v} K) : Set ℝ :=
  {t : ℝ | ¬ IsRegularValue M t}

lemma criticalValues_def (M : ℝ ⥤ ModuleCat.{v} K) :
    criticalValues M = {t : ℝ | ¬ IsRegularValue M t} := by
  unfold criticalValues; rfl

@[simp, grind =]
lemma mem_criticalValues_iff {M : ℝ ⥤ ModuleCat.{v} K} {t : ℝ} :
    t ∈ criticalValues M ↔ ¬ IsRegularValue M t := by
  rw [criticalValues_def]; rfl

/-- Naturally isomorphic persistence modules have identical sets of critical values. -/
theorem criticalValues_congr_of_iso {M N : ℝ ⥤ ModuleCat.{v} K} (e : M ≅ N) :
    criticalValues M = criticalValues N := by
  ext t
  simp only [mem_criticalValues_iff, not_iff_not]
  exact ⟨IsRegularValue.ofIso e, IsRegularValue.ofIso e.symm⟩

/-- **Critical Value Lemma** (Bubenik & Scott 2014): on any order-convex subset `I ⊆ ℝ` disjoint
from `criticalValues M`, every transition morphism `M(s ≤ t)` with `s, t ∈ I` is an isomorphism. -/
theorem isIso_map_of_disjoint_criticalValues {M : ℝ ⥤ ModuleCat.{v} K} {I : Set ℝ}
    [hI : I.OrdConnected] (hdisj : Disjoint I (criticalValues M))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    IsIso (M.map (homOfLE hst)) := by
  have hsub : Set.Icc s t ⊆ I := hI.out hs ht
  let A : Set (Set.Icc s t) := {x | IsIso (M.map (homOfLE x.2.1))}
  have hloc : ∀ x : Set.Icc s t, ∃ U : Set (Set.Icc s t),
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ A ↔ x ∈ A := by
    intro x
    have hxreg : IsRegularValue M x.1 := by
      by_contra hnc
      exact Set.disjoint_left.mp hdisj (hsub x.2) (mem_criticalValues_iff.mpr hnc)
    rcases isRegularValue_iff.mp hxreg with ⟨a, b, hax, hxb, hiso⟩
    refine ⟨Subtype.val ⁻¹' Set.Ioo a b, isOpen_Ioo.preimage continuous_subtype_val,
      ⟨hax, hxb⟩, fun y hy ↦ ?_⟩
    rcases le_total y.1 x.1 with hyx | hxy
    · have hg : IsIso (M.map (homOfLE hyx)) := hiso hyx hy.1 hxb
      have hcomp : M.map (homOfLE x.2.1) = M.map (homOfLE y.2.1) ≫ M.map (homOfLE hyx) := by
        rw [← M.map_comp]; rfl
      change IsIso (M.map (homOfLE y.2.1)) ↔ IsIso (M.map (homOfLE x.2.1))
      rw [hcomp, isIso_comp_right_iff]
    · have hg : IsIso (M.map (homOfLE hxy)) := hiso hxy hax hy.2
      have hcomp : M.map (homOfLE y.2.1) = M.map (homOfLE x.2.1) ≫ M.map (homOfLE hxy) := by
        rw [← M.map_comp]; rfl
      change IsIso (M.map (homOfLE y.2.1)) ↔ IsIso (M.map (homOfLE x.2.1))
      rw [hcomp, isIso_comp_right_iff]
  have hopenA : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    rcases hloc x with ⟨U, hUo, hxU, hUA⟩
    exact Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy ↦ (hUA y hy).mpr hx
  have hopenAc : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    rcases hloc x with ⟨U, hUo, hxU, hUA⟩
    exact Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy hyA ↦ hx ((hUA y hy).mp hyA)
  have hclopen : IsClopen A := ⟨isOpen_compl_iff.mp hopenAc, hopenA⟩
  have : PreconnectedSpace (Set.Icc s t) := Subtype.preconnectedSpace isPreconnected_Icc
  have hsA : (⟨s, Set.left_mem_Icc.mpr hst⟩ : Set.Icc s t) ∈ A := by
    change IsIso (M.map (homOfLE (le_refl s)))
    rw [Subsingleton.elim (homOfLE (le_refl s)) (𝟙 s), M.map_id]
    infer_instance
  rcases isClopen_iff.mp hclopen with hA0 | hAuniv
  · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hA0 _ hsA)
  · have htA : (⟨t, Set.right_mem_Icc.mpr hst⟩ : Set.Icc s t) ∈ A := by rw [hAuniv]; trivial
    exact htA

end RegularAndCriticalValues

/-! ### Tame, bounded-below, and finite-type persistence modules -/

section TameAndBoundedBelow

variable {K : Type u} [Field K]

/-- A one-parameter persistence module `M : ℝ ⥤ ModuleCat.{v} K` over `K` is *tame* (in the finite
critical-value sense of Bubenik & Scott) if every fiber `M.obj t` is finite-dimensional over `K`
and `criticalValues M` is a finite subset of `ℝ`. -/
def IsTamePersistenceModule (M : ℝ ⥤ ModuleCat.{v} K) : Prop :=
  (∀ t : ℝ, FiniteDimensional K (M.obj t)) ∧ (criticalValues M).Finite

lemma isTamePersistenceModule_def (M : ℝ ⥤ ModuleCat.{v} K) :
    IsTamePersistenceModule M =
      ((∀ t : ℝ, FiniteDimensional K (M.obj t)) ∧ (criticalValues M).Finite) := by
  unfold IsTamePersistenceModule; rfl

@[simp, grind =]
lemma isTamePersistenceModule_iff {M : ℝ ⥤ ModuleCat.{v} K} :
    IsTamePersistenceModule M ↔
      (∀ t : ℝ, FiniteDimensional K (M.obj t)) ∧ (criticalValues M).Finite := by
  unfold IsTamePersistenceModule; rfl

/-- Natural-isomorphism invariance of `IsTamePersistenceModule`. -/
theorem IsTamePersistenceModule.ofIso {M N : ℝ ⥤ ModuleCat.{v} K} (e : M ≅ N)
    (hM : IsTamePersistenceModule M) : IsTamePersistenceModule N := by
  rcases isTamePersistenceModule_iff.mp hM with ⟨hfin, hcrit⟩
  refine isTamePersistenceModule_iff.mpr ⟨fun t ↦ ?_, ?_⟩
  · have := hfin t
    exact Module.Finite.equiv (e.app t).toLinearEquiv
  · rwa [← criticalValues_congr_of_iso e]

/-- Every tame persistence module is $q$-tame. -/
theorem IsTamePersistenceModule.isQTamePersistenceModule {M : ℝ ⥤ ModuleCat.{v} K}
    (hM : IsTamePersistenceModule M) : IsQTamePersistenceModule M :=
  isQTamePersistenceModule_of_finiteDimensional (isTamePersistenceModule_iff.mp hM).1

private lemma isIso_biproduct_map_of_forall {m : ℕ} (F : Fin m → ℝ ⥤ ModuleCat.{v} K)
    {s s' : ℝ} (h : s ≤ s') (hiso : ∀ i : Fin m, IsIso ((F i).map (homOfLE h))) :
    IsIso ((⨁ F).map (homOfLE h)) := by
  let e₁ := (functorBiproductPiEquiv F s).toModuleIso
  let e₂ := (functorBiproductPiEquiv F s').toModuleIso
  let φ : (∀ i : Fin m, (F i).obj s) ≃ₗ[K] (∀ i : Fin m, (F i).obj s') :=
    LinearEquiv.piCongrRight fun i ↦ (asIso ((F i).map (homOfLE h))).toLinearEquiv
  have hfac : (⨁ F).map (homOfLE h) = e₁.hom ≫ φ.toModuleIso.hom ≫ e₂.inv := by
    apply (cancel_mono e₂.hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; funext i
    exact functorBiproductPiEquiv_map F (homOfLE h) z i
  rw [hfac]
  infer_instance

private lemma fold_max_lt {ι : Type*} (s : Finset ι) {t c : ℝ} (hc : c < t)
    {a : ι → ℝ} (ha : ∀ i, a i < t) : s.fold max c a < t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hc
  | insert i s _ ih => simp only [Finset.fold_insert_idem]; exact max_lt (ha i) ih

private lemma lt_fold_min {ι : Type*} (s : Finset ι) {t c : ℝ} (hc : t < c)
    {b : ι → ℝ} (hb : ∀ i, t < b i) : t < s.fold min c b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hc
  | insert i s _ ih => simp only [Finset.fold_insert_idem]; exact lt_min (hb i) ih

private lemma le_fold_max {ι : Type*} (s : Finset ι) (c : ℝ) (a : ι → ℝ) {i : ι}
    (hi : i ∈ s) : a i ≤ s.fold max c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert j s _ ih =>
    simp only [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hi with rfl | hs
    · exact le_max_left _ _
    · exact (ih hs).trans (le_max_right _ _)

private lemma fold_min_le {ι : Type*} (s : Finset ι) (c : ℝ) (b : ι → ℝ) {i : ι}
    (hi : i ∈ s) : s.fold min c b ≤ b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert j s _ ih =>
    simp only [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hi with rfl | hs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hs)

/-- Finite biproducts of tame persistence modules are tame. -/
theorem isTamePersistenceModule_biproduct {m : ℕ} (F : Fin m → ℝ ⥤ ModuleCat.{v} K)
    (hF : ∀ i, IsTamePersistenceModule (F i)) :
    IsTamePersistenceModule (⨁ F) := by
  refine isTamePersistenceModule_iff.mpr ⟨fun t ↦ ?_, ?_⟩
  · have hfd : ∀ i : Fin m, FiniteDimensional K ((F i).obj t) :=
      fun i ↦ (isTamePersistenceModule_iff.mp (hF i)).1 t
    exact Module.Finite.equiv (functorBiproductPiEquiv F t).symm
  · have hfin_union : (⋃ i : Fin m, criticalValues (F i)).Finite :=
      Set.finite_iUnion fun i ↦ (isTamePersistenceModule_iff.mp (hF i)).2
    refine hfin_union.subset fun t ht ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, mem_criticalValues_iff, not_exists, not_not] at hnot
    choose a b hat htb hiso using fun i ↦ isRegularValue_iff.mp (hnot i)
    exact mem_criticalValues_iff.mp ht (isRegularValue_iff.mpr
      ⟨Finset.univ.fold max (t - 1) a, Finset.univ.fold min (t + 1) b,
        fold_max_lt Finset.univ (by linarith) hat,
        lt_fold_min Finset.univ (by linarith) htb,
        fun s s' h hs hs' ↦ isIso_biproduct_map_of_forall F h fun i ↦
          hiso i h ((le_fold_max Finset.univ _ a (Finset.mem_univ i)).trans_lt hs)
            (hs'.trans_le (fold_min_le Finset.univ _ b (Finset.mem_univ i)))⟩)

/-- Binary biproducts of tame persistence modules are tame. -/
theorem IsTamePersistenceModule.biprod {M N : ℝ ⥤ ModuleCat.{v} K}
    (hM : IsTamePersistenceModule M) (hN : IsTamePersistenceModule N) :
    IsTamePersistenceModule (M ⊞ N) := by
  let F : Fin 2 → ℝ ⥤ ModuleCat.{v} K := Fin.cases M fun _ ↦ N
  have hF : ∀ i : Fin 2, IsTamePersistenceModule (F i) :=
    Fin.cases hM fun _ ↦ hN
  have e1 : M ⊞ (⨁ fun _ : Fin 1 ↦ N) ≅ ⨁ F := biprodBiproductSuccIso F
  have e0 : (⨁ fun _ : Fin 1 ↦ N) ≅ N :=
    { hom := biproduct.desc fun _ ↦ 𝟙 N
      inv := biproduct.ι (fun _ : Fin 1 ↦ N) 0
      hom_inv_id := by
        apply biproduct.hom_ext'; intro i
        rcases Fin.eq_zero i with rfl; simp
      inv_hom_id := by simp }
  exact (isTamePersistenceModule_biproduct F hF).ofIso
    (e1.symm ≪≫ Limits.biprod.mapIso (Iso.refl M) e0)

/-- A one-parameter persistence module `M : ℝ ⥤ ModuleCat.{v} K` is *bounded below* if `M.obj t`
is a zero (subsingleton) module for all sufficiently negative scale values `t < t₀`. -/
def IsBoundedBelowPersistenceModule (M : ℝ ⥤ ModuleCat.{v} K) : Prop :=
  ∃ t₀ : ℝ, ∀ t < t₀, Subsingleton (M.obj t)

lemma isBoundedBelowPersistenceModule_def (M : ℝ ⥤ ModuleCat.{v} K) :
    IsBoundedBelowPersistenceModule M = (∃ t₀ : ℝ, ∀ t < t₀, Subsingleton (M.obj t)) := by
  unfold IsBoundedBelowPersistenceModule; rfl

@[simp, grind =]
lemma isBoundedBelowPersistenceModule_iff {M : ℝ ⥤ ModuleCat.{v} K} :
    IsBoundedBelowPersistenceModule M ↔ ∃ t₀ : ℝ, ∀ t < t₀, Subsingleton (M.obj t) := by
  unfold IsBoundedBelowPersistenceModule; rfl

/-- Natural-isomorphism invariance of `IsBoundedBelowPersistenceModule`. -/
theorem IsBoundedBelowPersistenceModule.ofIso {M N : ℝ ⥤ ModuleCat.{v} K} (e : M ≅ N)
    (hM : IsBoundedBelowPersistenceModule M) : IsBoundedBelowPersistenceModule N := by
  rcases isBoundedBelowPersistenceModule_iff.mp hM with ⟨t₀, ht₀⟩
  exact isBoundedBelowPersistenceModule_iff.mpr ⟨t₀, fun t ht ↦
    have := ht₀ t ht
    (e.app t).toLinearEquiv.symm.injective.subsingleton⟩

/-- Every zero persistence module is bounded below. -/
theorem isBoundedBelowPersistenceModule_of_isZero {M : ℝ ⥤ ModuleCat.{v} K} (hM : IsZero M) :
    IsBoundedBelowPersistenceModule M :=
  isBoundedBelowPersistenceModule_iff.mpr ⟨0, fun t _ ↦ by
    have hz : IsZero (M.obj t) := hM.obj t
    have hid : 𝟙 (M.obj t) = 0 := hz.eq_of_src _ _
    exact ⟨fun x y ↦ by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hid) x
      have hy := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hid) y
      simpa using hx.trans hy.symm⟩⟩

/-- Finite biproducts of bounded-below persistence modules are bounded below. -/
theorem isBoundedBelowPersistenceModule_biproduct {m : ℕ} (F : Fin m → ℝ ⥤ ModuleCat.{v} K)
    (hF : ∀ i, IsBoundedBelowPersistenceModule (F i)) :
    IsBoundedBelowPersistenceModule (⨁ F) := by
  choose t₀ ht₀ using fun i ↦ isBoundedBelowPersistenceModule_iff.mp (hF i)
  refine isBoundedBelowPersistenceModule_iff.mpr ⟨Finset.univ.fold min 0 t₀, fun t ht ↦ ?_⟩
  have : ∀ i : Fin m, Subsingleton ((F i).obj t) := fun i ↦
    ht₀ i t (ht.trans_le (fold_min_le Finset.univ 0 t₀ (Finset.mem_univ i)))
  exact (functorBiproductPiEquiv F t).injective.subsingleton

/-- Binary biproducts of bounded-below persistence modules are bounded below. -/
theorem IsBoundedBelowPersistenceModule.biprod {M N : ℝ ⥤ ModuleCat.{v} K}
    (hM : IsBoundedBelowPersistenceModule M) (hN : IsBoundedBelowPersistenceModule N) :
    IsBoundedBelowPersistenceModule (M ⊞ N) := by
  rcases isBoundedBelowPersistenceModule_iff.mp hM with ⟨t₁, ht₁⟩
  rcases isBoundedBelowPersistenceModule_iff.mp hN with ⟨t₂, ht₂⟩
  refine isBoundedBelowPersistenceModule_iff.mpr ⟨min t₁ t₂, fun t ht ↦ ?_⟩
  have := ht₁ t (ht.trans_le (min_le_left _ _))
  have := ht₂ t (ht.trans_le (min_le_right _ _))
  exact (functorBiprodProdEquiv M N t).injective.subsingleton

variable (K) in
/-- An interval persistence module `intervalModule K I` on a bounded-below subset `I ⊆ ℝ` is
bounded below. -/
theorem isBoundedBelowPersistenceModule_intervalModule
    (I : Set ℝ) [I.OrdConnected] (hb : BddBelow I) :
    IsBoundedBelowPersistenceModule (intervalModule K I) := by
  rcases hb with ⟨t₀, ht₀⟩
  refine isBoundedBelowPersistenceModule_iff.mpr ⟨t₀, fun t ht ↦ ?_⟩
  exact subsingleton_intervalModule_obj_of_notMem K fun hmem ↦ not_le_of_gt ht (ht₀ hmem)

end TameAndBoundedBelow

/-! ### Finite-type persistence modules and equivalence with tameness -/

section FiniteTypeEquivalence

variable {K : Type u} [Field K]

/-- A one-parameter persistence module `M : ℝ ⥤ ModuleCat.{u} K` is of *finite type* if it is
naturally isomorphic to a finite biproduct of interval persistence modules over order-convex
subsets of `ℝ`. -/
def IsFiniteTypePersistenceModule (M : ℝ ⥤ ModuleCat.{u} K) : Prop :=
  ∃ (m : ℕ) (I : Fin m → Set ℝ) (hI : ∀ i, (I i).OrdConnected),
    Nonempty (M ≅ ⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i))

lemma isFiniteTypePersistenceModule_def (M : ℝ ⥤ ModuleCat.{u} K) :
    IsFiniteTypePersistenceModule M =
      (∃ (m : ℕ) (I : Fin m → Set ℝ) (hI : ∀ i, (I i).OrdConnected),
        Nonempty (M ≅ ⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i))) := by
  unfold IsFiniteTypePersistenceModule; rfl

/-- Natural-isomorphism invariance of `IsFiniteTypePersistenceModule`. -/
theorem IsFiniteTypePersistenceModule.ofIso {M N : ℝ ⥤ ModuleCat.{u} K} (e : M ≅ N)
    (hM : IsFiniteTypePersistenceModule M) : IsFiniteTypePersistenceModule N := by
  rcases hM with ⟨m, I, hI, ⟨eM⟩⟩
  exact ⟨m, I, hI, ⟨e.symm ≪≫ eM⟩⟩

/-- Every zero persistence module is of finite type (with `0` interval summands). -/
theorem isFiniteTypePersistenceModule_of_isZero {M : ℝ ⥤ ModuleCat.{u} K} (hM : IsZero M) :
    IsFiniteTypePersistenceModule M :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ⟨hM.iso (isZero_biproduct_fin_zero _)⟩⟩

variable (K) in
/-- Every single interval persistence module `intervalModule K I` is of finite type. -/
theorem isFiniteTypePersistenceModule_intervalModule
    (I : Set ℝ) [hI : I.OrdConnected] :
    IsFiniteTypePersistenceModule (intervalModule K I) := by
  refine ⟨1, fun _ ↦ I, fun _ ↦ hI, ⟨?_⟩⟩
  exact
    { hom := biproduct.ι (fun _ : Fin 1 ↦ intervalModule K I) 0
      inv := biproduct.desc fun _ ↦ 𝟙 (intervalModule K I)
      hom_inv_id := by simp
      inv_hom_id := by
        apply biproduct.hom_ext'; intro i
        rcases Fin.eq_zero i with rfl; simp }

private noncomputable def intervalModuleEqIso {I J : Set ℝ} (heq : I = J)
    (hI : I.OrdConnected) (hJ : J.OrdConnected) :
    @intervalModule ℝ _ K _ I hI ≅ @intervalModule ℝ _ K _ J hJ := by
  subst heq
  exact eqToIso (congrArg (@intervalModule ℝ _ K _ I) (Subsingleton.elim hI hJ))

/-- Binary biproducts of finite-type persistence modules are of finite type. -/
theorem IsFiniteTypePersistenceModule.biprod {M N : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) (hN : IsFiniteTypePersistenceModule N) :
    IsFiniteTypePersistenceModule (M ⊞ N) := by
  rcases hM with ⟨m₁, I₁, hI₁, ⟨e₁⟩⟩
  rcases hN with ⟨m₂, I₂, hI₂, ⟨e₂⟩⟩
  let I : Fin (m₁ + m₂) → Set ℝ := Fin.append I₁ I₂
  have hI : ∀ k, (I k).OrdConnected := fun k ↦
    Fin.addCases (motive := fun k ↦ (I k).OrdConnected)
      (fun i ↦ by dsimp [I]; rw [Fin.append_left]; exact hI₁ i)
      (fun j ↦ by dsimp [I]; rw [Fin.append_right]; exact hI₂ j) k
  let F : Fin (m₁ + m₂) → ℝ ⥤ ModuleCat.{u} K := fun k ↦ @intervalModule ℝ _ K _ (I k) (hI k)
  have eL : (⨁ fun i : Fin m₁ ↦ @intervalModule ℝ _ K _ (I₁ i) (hI₁ i)) ≅
      ⨁ fun i : Fin m₁ ↦ F (Fin.castAdd m₂ i) :=
    biproduct.mapIso fun i ↦ intervalModuleEqIso (Fin.append_left I₁ I₂ i).symm (hI₁ i) _
  have eR : (⨁ fun j : Fin m₂ ↦ @intervalModule ℝ _ K _ (I₂ j) (hI₂ j)) ≅
      ⨁ fun j : Fin m₂ ↦ F (Fin.natAdd m₁ j) :=
    biproduct.mapIso fun j ↦ intervalModuleEqIso (Fin.append_right I₁ I₂ j).symm (hI₂ j) _
  exact ⟨m₁ + m₂, I, hI, ⟨Limits.biprod.mapIso (e₁ ≪≫ eL) (e₂ ≪≫ eR) ≪≫ biprodBiproductAddIso F⟩⟩

variable (K) in
/-- Every interval persistence module `intervalModule K I` on an order-convex subset `I ⊆ ℝ` is
tame, with at most two critical values (`sInf I` and `sSup I` when bounded). -/
theorem isTamePersistenceModule_intervalModule
    (I : Set ℝ) [hI : I.OrdConnected] :
    IsTamePersistenceModule (intervalModule K I) := by
  classical
  refine isTamePersistenceModule_iff.mpr ⟨fun t ↦ inferInstance, ?_⟩
  let S_low : Set ℝ := if BddBelow I then {sInf I} else ∅
  let S_high : Set ℝ := if BddAbove I then {sSup I} else ∅
  have hSfin : (S_low ∪ S_high).Finite := by
    refine Set.Finite.union ?_ ?_ <;> (dsimp [S_low, S_high]; split_ifs <;> simp)
  refine hSfin.subset fun t ht ↦ ?_
  by_contra hnot
  have hnot_low : t ∉ S_low := fun h ↦ hnot (Or.inl h)
  have hnot_high : t ∉ S_high := fun h ↦ hnot (Or.inr h)
  apply mem_criticalValues_iff.mp ht
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · refine isRegularValue_iff.mpr ⟨t - 1, t + 1, by linarith, by linarith, fun s s' h _ _ ↦ ?_⟩
    have hs0 := isZero_intervalModule_obj_of_notMem K (Set.notMem_empty s)
    have hs'0 := isZero_intervalModule_obj_of_notMem K (Set.notMem_empty s')
    exact ⟨0, hs0.eq_of_src _ _, hs'0.eq_of_src _ _⟩
  · by_cases htI : t ∈ I
    · have hex_lt : ∃ x ∈ I, x < t := by
        by_contra hall; push Not at hall
        have hb : BddBelow I := ⟨t, hall⟩
        have hinf : sInf I = t := le_antisymm (csInf_le hb htI) (le_csInf hIne hall)
        exact hnot_low (by simp [S_low, hb, hinf])
      have hex_gt : ∃ y ∈ I, t < y := by
        by_contra hall; push Not at hall
        have ha : BddAbove I := ⟨t, hall⟩
        have hsup : sSup I = t := le_antisymm (csSup_le hIne hall) (le_csSup ha htI)
        exact hnot_high (by simp [S_high, ha, hsup])
      rcases hex_lt with ⟨a, haI, hat⟩
      rcases hex_gt with ⟨b, hbI, htb⟩
      refine isRegularValue_iff.mpr ⟨a, b, hat, htb, fun s s' h hs hs' ↦ ?_⟩
      exact isIso_intervalModule_map_of_mem K (homOfLE h)
        (hI.out haI hbI ⟨hs.le, h.trans hs'.le⟩) (hI.out haI hbI ⟨hs.le.trans h, hs'.le⟩)
    · rcases hIne with ⟨x₀, hx₀⟩
      rcases lt_or_gt_of_ne (fun heq : t = x₀ ↦ htI (heq ▸ hx₀)) with htx₀ | hx₀t
      · have hall : ∀ x ∈ I, t ≤ x := fun x hx ↦ by
          by_contra hlt; push Not at hlt
          exact htI (hI.out hx hx₀ ⟨hlt.le, htx₀.le⟩)
        have hb : BddBelow I := ⟨t, hall⟩
        have hlt_inf : t < sInf I := lt_of_le_of_ne (le_csInf ⟨x₀, hx₀⟩ hall)
          fun heq ↦ hnot_low (by simp [S_low, hb, heq])
        refine isRegularValue_iff.mpr ⟨t - 1, sInf I, by linarith, hlt_inf, fun s s' h _ hs' ↦ ?_⟩
        have hs0 := isZero_intervalModule_obj_of_notMem K fun hsI ↦
          not_le_of_gt (h.trans_lt hs') (csInf_le hb hsI)
        have hs'0 := isZero_intervalModule_obj_of_notMem K fun hs'I ↦
          not_le_of_gt hs' (csInf_le hb hs'I)
        exact ⟨0, hs0.eq_of_src _ _, hs'0.eq_of_src _ _⟩
      · have hall : ∀ x ∈ I, x ≤ t := fun x hx ↦ by
          by_contra hgt; push Not at hgt
          exact htI (hI.out hx₀ hx ⟨hx₀t.le, hgt.le⟩)
        have ha : BddAbove I := ⟨t, hall⟩
        have hgt_sup : sSup I < t := lt_of_le_of_ne (csSup_le ⟨x₀, hx₀⟩ hall)
          fun heq ↦ hnot_high (by simp [S_high, ha, heq])
        refine isRegularValue_iff.mpr ⟨sSup I, t + 1, hgt_sup, by linarith, fun s s' h hs _ ↦ ?_⟩
        have hs0 := isZero_intervalModule_obj_of_notMem K fun hsI ↦
          not_le_of_gt hs (le_csSup ha hsI)
        have hs'0 := isZero_intervalModule_obj_of_notMem K fun hs'I ↦
          not_le_of_gt (hs.trans_le h) (le_csSup ha hs'I)
        exact ⟨0, hs0.eq_of_src _ _, hs'0.eq_of_src _ _⟩

/-- Every finite-type persistence module is tame. -/
theorem IsFiniteTypePersistenceModule.isTamePersistenceModule {M : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) : IsTamePersistenceModule M := by
  rcases hM with ⟨m, I, hI, ⟨e⟩⟩
  exact (isTamePersistenceModule_biproduct
    (fun i ↦ @intervalModule ℝ _ K _ (I i) (hI i))
    (fun i ↦ @isTamePersistenceModule_intervalModule K _ (I i) (hI i))).ofIso e.symm

/-! #### Gabriel interval decomposition over `Fin (n + 1)` and cell reduction -/

private lemma exists_dual_eq_one {V : Type u} [AddCommGroup V] [Module K V]
    {w : V} (hw : w ≠ 0) : ∃ φ : V →ₗ[K] K, φ w = 1 := by
  let ι : K →ₗ[K] V := LinearMap.toSpanSingleton K V w
  have hι : Function.Injective ι := smul_left_injective K hw
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ι)
  refine ⟨LinearMap.linearProjOfIsCompl W ι hι hW, ?_⟩
  simpa [ι] using LinearMap.linearProjOfIsCompl_apply_left W ι hι hW (1 : K)

private noncomputable def kernelSubfunctor {C : Type*} [Category* C]
    {D E : C ⥤ ModuleCat.{u} K} (π : D ⟶ E) : C ⥤ ModuleCat.{u} K where
  obj j := ModuleCat.of K (LinearMap.ker (π.app j).hom)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨(D.map f).hom x.1, by
        rw [LinearMap.mem_ker]
        have hnat := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (π.naturality f)) x.1
        dsimp at hnat
        rw [hnat, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x.1) }
  map_id j := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext; simp
  map_comp f g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext; simp

private noncomputable def splitIsoOfSectionRetraction {C : Type*} [Category* C]
    {I_mod D : C ⥤ ModuleCat.{u} K} (ι : I_mod ⟶ D) (π : D ⟶ I_mod)
    (hsec : ι ≫ π = 𝟙 I_mod) :
    D ≅ I_mod ⊞ kernelSubfunctor π := by
  let κ : kernelSubfunctor π ⟶ D :=
    { app := fun j ↦ ModuleCat.ofHom (LinearMap.ker (π.app j).hom).subtype
      naturality := fun _ _ _ ↦ rfl }
  have hmono : Mono κ :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ κ fun j ↦
      (ModuleCat.mono_iff_injective (κ.app j)).mpr Subtype.val_injective
  let ρ : D ⟶ kernelSubfunctor π :=
    { app := fun j ↦ ModuleCat.ofHom
        { toFun := fun x ↦ ⟨x - (ι.app j).hom ((π.app j).hom x), by
            rw [LinearMap.mem_ker, map_sub]
            have hid := LinearMap.congr_fun
              (ModuleCat.hom_ext_iff.mp (congrArg (fun η ↦ η.app j) hsec)) ((π.app j).hom x)
            dsimp at hid; rw [hid, sub_self]⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [sub_add_sub_comm])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub]) }
      naturality := fun {j j'} f ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
        have hnat : (ι.app j').hom ((π.app j').hom ((D.map f).hom x)) =
            (D.map f).hom ((ι.app j).hom ((π.app j).hom x)) :=
          LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ((π ≫ ι).naturality f)) x
        change (D.map f).hom x - (ι.app j').hom ((π.app j').hom ((D.map f).hom x)) =
          (D.map f).hom (x - (ι.app j).hom ((π.app j).hom x))
        rw [map_sub, hnat] }
  have hρκ : ρ ≫ κ = 𝟙 D - π ≫ ι := by
    ext j : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  have hκπ : κ ≫ π = 0 := by
    ext j : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact LinearMap.mem_ker.mp x.2
  have hιρ : ι ≫ ρ = 0 := (cancel_mono κ).mp (by
    rw [Category.assoc, hρκ, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hsec, Category.id_comp, sub_self, Limits.zero_comp])
  have hκρ : κ ≫ ρ = 𝟙 (kernelSubfunctor π) := (cancel_mono κ).mp (by
    rw [Category.assoc, hρκ, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hκπ, Limits.zero_comp, sub_zero, Category.id_comp])
  refine
    { hom := Limits.biprod.lift π ρ
      inv := Limits.biprod.desc ι κ
      hom_inv_id := by rw [Limits.biprod.lift_desc, hρκ, add_sub_cancel]
      inv_hom_id := by
        apply Limits.biprod.hom_ext' <;> apply Limits.biprod.hom_ext <;>
          simp [hsec, hιρ, hκπ, hκρ] }

private theorem exists_intervalDecomposition_fin {n : ℕ} :
    ∀ (N : ℕ) (D : Fin (n + 1) ⥤ ModuleCat.{u} K) [∀ j, FiniteDimensional K (D.obj j)],
      (∑ j : Fin (n + 1), Module.finrank K (D.obj j)) = N →
      ∃ (m : ℕ) (a b : Fin m → Fin (n + 1)),
        Nonempty (D ≅ ⨁ fun i : Fin m ↦ intervalModule K (Set.Icc (a i) (b i))) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro D _ hsum
    by_cases hN0 : N = 0
    · subst hN0
      have hsub : ∀ j : Fin (n + 1), Subsingleton (D.obj j) := fun j ↦
        Module.finrank_zero_iff.mp (Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j))
      have hD0 : IsZero D := by
        rw [IsZero.iff_id_eq_zero]
        ext j : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro _
        exact Subsingleton.elim _ _
      exact ⟨0, Fin.elim0, Fin.elim0, ⟨hD0.iso (isZero_biproduct_fin_zero _)⟩⟩
    · have hpos_sum : 0 < ∑ j : Fin (n + 1), Module.finrank K (D.obj j) := by omega
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
      let S_pos : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun j ↦ 0 < Module.finrank K (D.obj j)
      have hS_pos_ne : S_pos.Nonempty :=
        ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, Nat.pos_of_ne_zero hj₀⟩⟩
      let p : Fin (n + 1) := S_pos.min' hS_pos_ne
      have hp_pos : 0 < Module.finrank K (D.obj p) :=
        (Finset.mem_filter.mp (S_pos.min'_mem hS_pos_ne)).2
      have hp_min : ∀ j : Fin (n + 1), j < p → Subsingleton (D.obj j) := fun j hjp ↦ by
        have hnot : j ∉ S_pos := fun hj ↦ not_le_of_gt hjp (S_pos.min'_le j hj)
        simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Nat.le_zero] at hnot
        exact Module.finrank_zero_iff.mp hnot
      have : Nontrivial (D.obj p) := Module.nontrivial_of_finrank_pos hp_pos
      obtain ⟨v_p, hv_p⟩ := exists_ne (0 : D.obj p)
      classical
      let S_reach : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun j ↦ ∃ hpj : p ≤ j, (D.map (homOfLE hpj)).hom v_p ≠ 0
      have hp_reach : p ∈ S_reach := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl, ?_⟩
        rw [Subsingleton.elim (homOfLE (le_refl p)) (𝟙 p), D.map_id]; exact hv_p
      have hS_reach : S_reach.Nonempty := ⟨p, hp_reach⟩
      let q : Fin (n + 1) := S_reach.max' hS_reach
      obtain ⟨hpq, hw_q⟩ := (Finset.mem_filter.mp (S_reach.max'_mem hS_reach)).2
      have hq_max : ∀ (j : Fin (n + 1)) (hpj : p ≤ j), q < j →
          (D.map (homOfLE hpj)).hom v_p = 0 := fun j hpj hqj ↦ by
        by_contra hne
        exact not_le_of_gt hqj (S_reach.le_max' j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpj, hne⟩))
      obtain ⟨φ, hφ⟩ := exists_dual_eq_one (K := K) hw_q
      let ι : intervalModule K (Set.Icc p q) ⟶ D :=
        { app := fun j ↦ ModuleCat.ofHom
            { toFun := fun g ↦ if hj : j ∈ Set.Icc p q then
                g ⟨hj⟩ • (D.map (homOfLE (Set.mem_Icc.mp hj).1)).hom v_p else 0
              map_add' := fun g₁ g₂ ↦ by
                split_ifs with hj
                · exact add_smul (g₁ ⟨hj⟩) (g₂ ⟨hj⟩) _
                · exact (add_zero 0).symm
              map_smul' := fun r g ↦ by
                split_ifs with hj
                · exact mul_smul r (g ⟨hj⟩) _
                · exact (smul_zero r).symm }
          naturality := fun {j j'} f ↦ by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
            change (if hj' : j' ∈ Set.Icc p q then
                ((intervalModule K (Set.Icc p q)).map f g) ⟨hj'⟩ •
                  (D.map (homOfLE (Set.mem_Icc.mp hj').1)).hom v_p else 0) =
              (D.map f).hom (if hj : j ∈ Set.Icc p q then
                g ⟨hj⟩ • (D.map (homOfLE (Set.mem_Icc.mp hj).1)).hom v_p else 0)
            by_cases hj' : j' ∈ Set.Icc p q <;> by_cases hj : j ∈ Set.Icc p q <;>
              simp only [hj', hj, ↓reduceDIte]
            · rw [map_smul, intervalModule_map_apply_of_mem K f hj ⟨hj'⟩ g]
              have hcomp : (D.map f).hom ((D.map (homOfLE (Set.mem_Icc.mp hj).1)).hom v_p) =
                  (D.map (homOfLE (Set.mem_Icc.mp hj').1)).hom v_p := by
                rw [← ModuleCat.comp_apply, ← D.map_comp]; rfl
              rw [hcomp]
            · rw [map_zero, intervalModule_map_eq_zero_of_notMem_left K f hj]
              change (0 : K) • _ = 0; rw [zero_smul]
            · rw [map_smul]
              have hpj' : p ≤ j' := (Set.mem_Icc.mp hj).1.trans f.le
              have hcomp : (D.map f).hom ((D.map (homOfLE (Set.mem_Icc.mp hj).1)).hom v_p) =
                  (D.map (homOfLE hpj')).hom v_p := by
                rw [← ModuleCat.comp_apply, ← D.map_comp]; rfl
              have hqj' : q < j' := by
                by_contra hle; push Not at hle; exact hj' (Set.mem_Icc.mpr ⟨hpj', hle⟩)
              rw [hcomp, hq_max j' hpj' hqj', smul_zero]
            · rw [map_zero] }
      let π_fun : ∀ j : Fin (n + 1), D.obj j → (intervalModule K (Set.Icc p q)).obj j :=
        fun j x h ↦ φ ((D.map (homOfLE (Set.mem_Icc.mp h.down).2)).hom x)
      let π : D ⟶ intervalModule K (Set.Icc p q) :=
        { app := fun j ↦ ModuleCat.ofHom
            { toFun := π_fun j
              map_add' := fun _ _ ↦ by funext _; simp [π_fun]
              map_smul' := fun _ _ ↦ by funext _; simp [π_fun] }
          naturality := fun {j j'} f ↦ by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext ⟨hj'⟩
            change π_fun j' ((D.map f).hom x) ⟨hj'⟩ =
              ((intervalModule K (Set.Icc p q)).map f (π_fun j x)) ⟨hj'⟩
            by_cases hj : j ∈ Set.Icc p q
            · rw [intervalModule_map_apply_of_mem K f hj ⟨hj'⟩ (π_fun j x)]
              dsimp only [π_fun]
              rw [← ModuleCat.comp_apply, ← D.map_comp]; rfl
            · have hjp : j < p := by
                by_contra hle; push Not at hle
                exact hj (Set.mem_Icc.mpr ⟨hle, f.le.trans (Set.mem_Icc.mp hj').2⟩)
              have := hp_min j hjp
              rw [Subsingleton.elim x 0, map_zero,
                intervalModule_map_eq_zero_of_notMem_left K f hj]
              simp only [π_fun, map_zero]; rfl }
      have hsec : ι ≫ π = 𝟙 (intervalModule K (Set.Icc p q)) := by
        ext j : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro g; funext ⟨hj⟩
        change π_fun j (if hj' : j ∈ Set.Icc p q then
          g ⟨hj'⟩ • (D.map (homOfLE (Set.mem_Icc.mp hj').1)).hom v_p else 0) ⟨hj⟩ = g ⟨hj⟩
        simp only [π_fun, hj, ↓reduceDIte, map_smul]
        have hcomp : (D.map (homOfLE (Set.mem_Icc.mp hj).2)).hom
            ((D.map (homOfLE (Set.mem_Icc.mp hj).1)).hom v_p) =
            (D.map (homOfLE hpq)).hom v_p := by
          rw [← ModuleCat.comp_apply, ← D.map_comp]; rfl
        rw [hcomp, hφ, smul_eq_mul, mul_one]
      let K_sub := kernelSubfunctor π
      have hfinK : ∀ j, FiniteDimensional K (K_sub.obj j) := fun j ↦ by
        change FiniteDimensional K (LinearMap.ker (π.app j).hom); infer_instance
      have hlt_p : Module.finrank K (K_sub.obj p) < Module.finrank K (D.obj p) := by
        refine Submodule.finrank_lt fun htop ↦ ?_
        have hmem : v_p ∈ LinearMap.ker (π.app p).hom := htop ▸ Submodule.mem_top
        have hp_mem : p ∈ Set.Icc p q := Set.mem_Icc.mpr ⟨le_rfl, hpq⟩
        have hval := congrArg (intervalModuleObjLinearEquiv K hp_mem) (LinearMap.mem_ker.mp hmem)
        rw [map_zero, intervalModuleObjLinearEquiv_apply] at hval
        change π_fun p v_p ⟨hp_mem⟩ = 0 at hval
        dsimp only [π_fun] at hval
        exact one_ne_zero (hφ.symm.trans hval)
      have hsum_lt : (∑ j : Fin (n + 1), Module.finrank K (K_sub.obj j)) < N := by
        rw [← hsum]
        exact Finset.sum_lt_sum (fun j _ ↦ Submodule.finrank_le (LinearMap.ker (π.app j).hom))
          ⟨p, Finset.mem_univ p, hlt_p⟩
      obtain ⟨m', a', b', ⟨eK⟩⟩ := ih _ hsum_lt K_sub rfl
      let a : Fin (m' + 1) → Fin (n + 1) := Fin.cases p a'
      let b : Fin (m' + 1) → Fin (n + 1) := Fin.cases q b'
      let F : Fin (m' + 1) → Fin (n + 1) ⥤ ModuleCat.{u} K :=
        fun i ↦ intervalModule K (Set.Icc (a i) (b i))
      exact ⟨m' + 1, a, b, ⟨splitIsoOfSectionRetraction ι π hsec ≪≫
        Limits.biprod.mapIso (Iso.refl _) eK ≪≫ biprodBiproductSuccIso F⟩⟩

private noncomputable def critCellIndex (S : Finset ℝ) (t : ℝ) : Fin (2 * S.card + 1) := by
  classical
  refine ⟨(S.filter (· < t)).card + (S.filter (· ≤ t)).card, ?_⟩
  have h1 := Finset.card_filter_le S (· < t); have h2 := Finset.card_filter_le S (· ≤ t); omega

private lemma monotone_critCellIndex (S : Finset ℝ) : Monotone (critCellIndex S) := by
  classical
  intro s t hst
  change (S.filter (· < s)).card + (S.filter (· ≤ s)).card ≤
    (S.filter (· < t)).card + (S.filter (· ≤ t)).card
  have h1 : (S.filter (· < s)).card ≤ (S.filter (· < t)).card :=
    Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans_le hst⟩
  have h2 : (S.filter (· ≤ s)).card ≤ (S.filter (· ≤ t)).card :=
    Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hst⟩
  omega

private lemma disjoint_Icc_of_critCellIndex_eq (S : Finset ℝ) {s t : ℝ}
    (hst : s < t) (heq : critCellIndex S s = critCellIndex S t) :
    Disjoint (Set.Icc s t) (S : Set ℝ) := by
  classical
  have hval : (S.filter (· < s)).card + (S.filter (· ≤ s)).card =
      (S.filter (· < t)).card + (S.filter (· ≤ t)).card := congrArg Fin.val heq
  have hsub1 : S.filter (· < s) ⊆ S.filter (· < t) := fun x hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hst⟩
  have hsub2 : S.filter (· ≤ s) ⊆ S.filter (· ≤ t) := fun x hx ↦
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hst.le⟩
  have hc1 := Finset.card_le_card hsub1; have hc2 := Finset.card_le_card hsub2
  have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
  have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
  rw [Set.disjoint_left]; intro x hxI hxS
  rcases hxI.1.eq_or_lt with hxs | hsx
  · rw [← hxs] at hxS
    have hmem : s ∈ S.filter (· < t) := Finset.mem_filter.mpr ⟨hxS, hst⟩
    rw [← heq1] at hmem; exact lt_irrefl s (Finset.mem_filter.mp hmem).2
  · have hmem : x ∈ S.filter (· ≤ t) := Finset.mem_filter.mpr ⟨hxS, hxI.2⟩
    rw [← heq2] at hmem; exact not_le_of_gt hsx (Finset.mem_filter.mp hmem).2

private lemma surjective_critCellIndex (S : Finset ℝ) :
    Function.Surjective (critCellIndex S) := by
  classical
  intro j
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨0, Fin.ext ?_⟩
    have hj := j.2; simp only [Finset.card_empty] at hj
    have hj0 : j.1 = 0 := by omega
    simp [critCellIndex, hj0]
  · let L : List ℝ := S.sort (· ≤ ·)
    have hlen : L.length = S.card := S.length_sort (· ≤ ·)
    have hleL : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hnodup : L.Nodup := S.sort_nodup (· ≤ ·)
    have hmemL : ∀ x, x ∈ L ↔ x ∈ S := fun x ↦ S.mem_sort (· ≤ ·)
    have hstrict : ∀ ⦃i₁ i₂ : ℕ⦄ (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length),
        i₁ < i₂ → L[i₁] < L[i₂] := fun i₁ i₂ hi₁ hi₂ hlt ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hleL i₁ i₂ hi₁ hi₂ hlt) fun heq ↦
        hlt.ne ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    have hcard_pred : ∀ (P : ℝ → Prop) [DecidablePred P] (m : ℕ) (hm : m ≤ L.length),
        (∀ i (hi : i < L.length), i < m → P L[i]) →
        (∀ i (hi : i < L.length), m ≤ i → ¬ P L[i]) →
        (S.filter P).card = m := by
      intro P _ m hm h_in h_out
      let sub : Finset ℝ := (Finset.range m).image fun i ↦
        if hi : i < L.length then L[i] else 0
      have hsub_eq : S.filter P = sub := by
        ext x; simp only [Finset.mem_filter, sub, Finset.mem_image, Finset.mem_range]
        refine ⟨fun ⟨hxS, hPx⟩ ↦ ?_, fun ⟨i, him, hx⟩ ↦ ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmemL x).mpr hxS)
          have him : i < m := by by_contra hge; push Not at hge; exact h_out i hi hge hPx
          exact ⟨i, him, by simp [hi]⟩
        · have hi : i < L.length := him.trans_le hm
          simp only [hi, ↓reduceDIte] at hx; subst hx
          exact ⟨(hmemL L[i]).mp (List.getElem_mem hi), h_in i hi him⟩
      rw [hsub_eq, Finset.card_image_of_injOn, Finset.card_range]
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < L.length := (Finset.mem_range.mp hi₁).trans_le hm
      have h2 : i₂ < L.length := (Finset.mem_range.mp hi₂).trans_le hm
      simp only [h1, h2, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hnodup).mp heq
    rcases Nat.even_or_odd' j.1 with ⟨m, hm_eq | hm_eq⟩
    · rcases eq_or_lt_of_le (show m ≤ S.card by omega) with rfl | hmlt
      · refine ⟨S.max' hSne + 1, Fin.ext ?_⟩
        have h1 : (S.filter (· < S.max' hSne + 1)).card = S.card := by
          rw [Finset.filter_true_of_mem fun x hx ↦ by linarith [S.le_max' x hx]]
        have h2 : (S.filter (· ≤ S.max' hSne + 1)).card = S.card := by
          rw [Finset.filter_true_of_mem fun x hx ↦ by linarith [S.le_max' x hx]]
        change (S.filter _).card + (S.filter _).card = j.1; omega
      · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
        · refine ⟨S.min' hSne - 1, Fin.ext ?_⟩
          have h1 : S.filter (· < S.min' hSne - 1) = ∅ :=
            Finset.filter_false_of_mem fun x hx ↦ by linarith [S.min'_le x hx]
          have h2 : S.filter (· ≤ S.min' hSne - 1) = ∅ :=
            Finset.filter_false_of_mem fun x hx ↦ by linarith [S.min'_le x hx]
          change (S.filter _).card + (S.filter _).card = j.1; rw [h1, h2]; simp [hm_eq]
        · have hm1 : m - 1 < L.length := by omega
          have hmL : m < L.length := by omega
          let t := (L[m - 1] + L[m]) / 2
          have hgap : L[m - 1] < L[m] := hstrict hm1 hmL (by omega)
          have hlo : ∀ i (hi : i < L.length), i < m → L[i] < t := fun i hi him ↦ by
            rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt him) with rfl | hilt
            · dsimp [t]; linarith
            · have := hstrict hi hm1 hilt; dsimp [t]; linarith
          have hhi : ∀ i (hi : i < L.length), m ≤ i → t < L[i] := fun i hi hmi ↦ by
            rcases eq_or_lt_of_le hmi with rfl | hm_lt_i
            · dsimp [t]; linarith
            · have := hstrict hmL hi hm_lt_i; dsimp [t]; linarith
          refine ⟨t, Fin.ext ?_⟩
          have hc1 := hcard_pred (· < t) m hmL.le hlo fun i hi hmi ↦ not_lt_of_gt (hhi i hi hmi)
          have hc2 := hcard_pred (· ≤ t) m hmL.le (fun i hi him ↦ (hlo i hi him).le)
            fun i hi hmi ↦ not_le_of_gt (hhi i hi hmi)
          change (S.filter _).card + (S.filter _).card = j.1; omega
    · have hmL : m < L.length := by omega
      let t := L[m]
      refine ⟨t, Fin.ext ?_⟩
      have hc1 := hcard_pred (· < t) m hmL.le (fun i hi him ↦ hstrict hi hmL him)
        fun i hi hmi ↦ not_lt.mpr (by
          rcases eq_or_lt_of_le hmi with rfl | hlt
          · exact le_rfl
          · exact (hstrict hmL hi hlt).le)
      have hc2 := hcard_pred (· ≤ t) (m + 1) hmL
        (fun i hi him ↦ by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ him) with rfl | hlt
          · exact le_rfl
          · exact (hstrict hi hmL hlt).le)
        fun i hi hmi ↦ not_le_of_gt (hstrict hmL hi hmi)
      change (S.filter _).card + (S.filter _).card = j.1; omega

private noncomputable def cellReductionIso {M : ℝ ⥤ ModuleCat.{u} K} {n : ℕ}
    {κ : ℝ → Fin (n + 1)} (hκ : Monotone κ) {r : Fin (n + 1) → ℝ}
    (hr : ∀ j, κ (r j) = j) (hr_mono : Monotone r)
    (hiso : ∀ ⦃s t : ℝ⦄ (hst : s ≤ t), κ s = κ t → IsIso (M.map (homOfLE hst))) :
    M ≅ Preorder.restrictDiagram hκ (Preorder.restrictDiagram hr_mono M) := by
  classical
  have hiso_right : ∀ (t : ℝ) (ht : t ≤ r (κ t)), IsIso (M.map (homOfLE ht)) :=
    fun t ht ↦ hiso ht (hr (κ t)).symm
  have hiso_left : ∀ (t : ℝ) (ht : r (κ t) ≤ t), IsIso (M.map (homOfLE ht)) :=
    fun t ht ↦ hiso ht (hr (κ t))
  let compIso : ∀ t : ℝ, M.obj t ≅ M.obj (r (κ t)) := fun t ↦
    if ht : t ≤ r (κ t) then
      @asIso _ _ _ _ (M.map (homOfLE ht)) (hiso_right t ht)
    else
      (@asIso _ _ _ _ (M.map (homOfLE (le_of_not_ge ht))) (hiso_left t (le_of_not_ge ht))).symm
  refine NatIso.ofComponents compIso fun {s t} f ↦ ?_
  have hst : s ≤ t := f.le
  have hrst : r (κ s) ≤ r (κ t) := hr_mono (hκ hst)
  have hf_eq : f = homOfLE hst := Subsingleton.elim _ _
  rw [hf_eq]
  change M.map (homOfLE hst) ≫ (compIso t).hom = (compIso s).hom ≫ M.map (homOfLE hrst)
  by_cases hs : s ≤ r (κ s) <;> by_cases ht : t ≤ r (κ t) <;>
    simp only [compIso, hs, ht, ↓reduceDIte]
  · simp only [asIso_hom, ← M.map_comp]; rfl
  · have ht' : r (κ t) ≤ t := le_of_not_ge ht
    have := hiso_left t ht'
    apply (cancel_mono (M.map (homOfLE ht'))).mp
    simp only [asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, ← M.map_comp]; rfl
  · have hs' : r (κ s) ≤ s := le_of_not_ge hs
    have := hiso_left s hs'
    apply (cancel_epi (M.map (homOfLE hs'))).mp
    simp only [asIso_hom, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc, ← M.map_comp]; rfl
  · have hs' : r (κ s) ≤ s := le_of_not_ge hs
    have ht' : r (κ t) ≤ t := le_of_not_ge ht
    have := hiso_left s hs'
    have := hiso_left t ht'
    apply (cancel_epi (M.map (homOfLE hs'))).mp
    apply (cancel_mono (M.map (homOfLE ht'))).mp
    simp only [Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, ← M.map_comp]; rfl

/-- Every tame one-parameter persistence module over a field `K` is of finite type. -/
theorem IsTamePersistenceModule.isFiniteTypePersistenceModule {M : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsTamePersistenceModule M) : IsFiniteTypePersistenceModule M := by
  rcases isTamePersistenceModule_iff.mp hM with ⟨hfd, hcrit⟩
  let S : Finset ℝ := hcrit.toFinset
  let κ := critCellIndex S
  have hκ : Monotone κ := monotone_critCellIndex S
  choose r hr using surjective_critCellIndex S
  have hr_mono : Monotone r := fun j₁ j₂ hj ↦ by
    by_contra hlt; push Not at hlt
    rcases hj.eq_or_lt with rfl | hjlt
    · exact lt_irrefl _ hlt
    · have hle : j₂ ≤ j₁ := by rw [← hr j₂, ← hr j₁]; exact hκ hlt.le
      exact not_le_of_gt hjlt hle
  have hiso : ∀ ⦃s t : ℝ⦄ (hst : s ≤ t), κ s = κ t → IsIso (M.map (homOfLE hst)) := by
    intro s t hst heq
    rcases hst.eq_or_lt with rfl | hlt
    · rw [Subsingleton.elim (homOfLE (le_refl s)) (𝟙 s), M.map_id]; infer_instance
    · have hdisjS := disjoint_Icc_of_critCellIndex_eq S hlt heq
      have hdisj : Disjoint (Set.Icc s t) (criticalValues M) :=
        Set.disjoint_left.mpr fun x hxI hxc ↦
          Set.disjoint_left.mp hdisjS hxI (hcrit.mem_toFinset.mpr hxc)
      exact isIso_map_of_disjoint_criticalValues hdisj
        (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
  let D : Fin (2 * S.card + 1) ⥤ ModuleCat.{u} K := Preorder.restrictDiagram hr_mono M
  have hfdD : ∀ j, FiniteDimensional K (D.obj j) := fun j ↦ hfd (r j)
  obtain ⟨m, a, b, ⟨eD⟩⟩ := exists_intervalDecomposition_fin (K := K) _ D rfl
  let I : Fin m → Set ℝ := fun i ↦ κ ⁻¹' Set.Icc (a i) (b i)
  have hI : ∀ i, (I i).OrdConnected := fun i ↦ Set.ordConnected_Icc.preimage_mono hκ
  have e_pull : Preorder.restrictDiagram hκ D ≅
      ⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i) :=
    Preorder.restrictDiagramIso hκ eD ≪≫
      restrictDiagramBiproductIso hκ (fun i ↦ intervalModule K (Set.Icc (a i) (b i))) ≪≫
      biproduct.mapIso fun i ↦ (restrictIntervalModuleIso K (Set.Icc (a i) (b i)) hκ).symm
  exact ⟨m, I, hI, ⟨cellReductionIso hκ hr hr_mono hiso ≪≫ e_pull⟩⟩

/-- **Structure Theorem for Tame Persistence Modules** (Bubenik & Scott 2014, Theorem 4.6): a
one-parameter persistence module `M : ℝ ⥤ ModuleCat.{u} K` over a field `K` is of finite type
if and only if it is tame (pointwise finite-dimensional with finitely many critical values). -/
theorem isFiniteTypePersistenceModule_iff_isTamePersistenceModule
    (M : ℝ ⥤ ModuleCat.{u} K) :
    IsFiniteTypePersistenceModule M ↔ IsTamePersistenceModule M :=
  ⟨IsFiniteTypePersistenceModule.isTamePersistenceModule,
    IsTamePersistenceModule.isFiniteTypePersistenceModule⟩

end FiniteTypeEquivalence

/-! ### Canonical extended persistence barcode of a bounded-below finite-type module -/

section TameBarcode

variable {K : Type u} [Field K]

private lemma sInf_lt_sSup_of_nontrivial {I : Set ℝ} (hb : BddBelow I) (ha : BddAbove I)
    (hnt : ∃ x ∈ I, ∃ y ∈ I, x < y) : sInf I < sSup I := by
  rcases hnt with ⟨x, hx, y, hy, hxy⟩
  exact (csInf_le hb hx).trans_lt (hxy.trans_le (le_csSup ha hy))

/-- Extended persistence diagram associated to a single interval `I ⊆ ℝ`: emits the single bar
`(sInf I, sSup I)` (or `(sInf I, ⊤)` if unbounded above) when `I` is bounded below and contains at
least two distinct points, and `0` (`∅`) otherwise (in particular for empty or singleton
ephemeral intervals). -/
noncomputable def intervalDiagram (I : Set ℝ) : AlgebraicTopology.ExtendedPersistenceDiagram := by
  classical
  exact if h : BddBelow I ∧ ∃ x ∈ I, ∃ y ∈ I, x < y then
    if ha : BddAbove I then
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton
        (sInf I, ((sSup I : ℝ) : WithTop ℝ))
        (WithTop.coe_lt_coe.mpr (sInf_lt_sSup_of_nontrivial h.1 ha h.2))
    else
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton
        (sInf I, ⊤) (WithTop.coe_lt_top (sInf I))
  else 0

theorem intervalDiagram_of_bddAbove {I : Set ℝ} (hb : BddBelow I) (ha : BddAbove I)
    (hnt : ∃ x ∈ I, ∃ y ∈ I, x < y)
    (hlt : ((sInf I : ℝ) : WithTop ℝ) < ((sSup I : ℝ) : WithTop ℝ)) :
    intervalDiagram I =
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton
        (sInf I, ((sSup I : ℝ) : WithTop ℝ)) hlt := by
  unfold intervalDiagram
  have hc : BddBelow I ∧ ∃ x ∈ I, ∃ y ∈ I, x < y := ⟨hb, hnt⟩
  simp [hc, ha]

theorem intervalDiagram_of_not_bddAbove {I : Set ℝ} (hb : BddBelow I) (ha : ¬ BddAbove I)
    (hnt : ∃ x ∈ I, ∃ y ∈ I, x < y) :
    intervalDiagram I =
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton
        (sInf I, ⊤) (WithTop.coe_lt_top (sInf I)) := by
  unfold intervalDiagram
  have hc : BddBelow I ∧ ∃ x ∈ I, ∃ y ∈ I, x < y := ⟨hb, hnt⟩
  simp [hc, ha]

theorem intervalDiagram_eq_zero_of_not_nontrivial {I : Set ℝ}
    (h : ¬ (BddBelow I ∧ ∃ x ∈ I, ∃ y ∈ I, x < y)) :
    intervalDiagram I = 0 := by
  unfold intervalDiagram
  simp [h]

@[simp, grind =]
theorem intervalDiagram_empty : intervalDiagram (∅ : Set ℝ) = 0 :=
  intervalDiagram_eq_zero_of_not_nontrivial (by simp)

@[simp, grind =]
theorem intervalDiagram_singleton (c : ℝ) : intervalDiagram ({c} : Set ℝ) = 0 :=
  intervalDiagram_eq_zero_of_not_nontrivial fun ⟨_, x, hx, y, hy, hlt⟩ ↦ by
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at hlt
    exact lt_irrefl c hlt

@[simp]
theorem intervalDiagram_Ico {b d : ℝ} (hbd : b < d) :
    intervalDiagram (Set.Ico b d) =
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton
        (b, (d : WithTop ℝ)) (WithTop.coe_lt_coe.mpr hbd) := by
  have hnt : ∃ x ∈ Set.Ico b d, ∃ y ∈ Set.Ico b d, x < y :=
    ⟨b, ⟨le_rfl, hbd⟩, (b + d) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  rw [intervalDiagram_of_bddAbove bddBelow_Ico bddAbove_Ico hnt
    (WithTop.coe_lt_coe.mpr (sInf_lt_sSup_of_nontrivial bddBelow_Ico bddAbove_Ico hnt))]
  apply AlgebraicTopology.ExtendedPersistenceDiagram.ext
  simp [csInf_Ico hbd, csSup_Ico hbd]

@[simp]
theorem intervalDiagram_Ici (b : ℝ) :
    intervalDiagram (Set.Ici b) =
      AlgebraicTopology.ExtendedPersistenceDiagram.singleton
        (b, (⊤ : WithTop ℝ)) (WithTop.coe_lt_top b) := by
  have hnt : ∃ x ∈ Set.Ici b, ∃ y ∈ Set.Ici b, x < y :=
    ⟨b, Set.mem_Ici.mpr le_rfl, b + 1, Set.mem_Ici.mpr (by linarith), by linarith⟩
  have hna : ¬ BddAbove (Set.Ici b) := fun ⟨M, hM⟩ ↦ by
    have := hM (Set.mem_Ici.mpr ((le_max_left b M).trans (by linarith) : b ≤ max b M + 1))
    linarith [le_max_right b M]
  rw [intervalDiagram_of_not_bddAbove bddBelow_Ici hna hnt]
  apply AlgebraicTopology.ExtendedPersistenceDiagram.ext
  simp [csInf_Ici]

private lemma bddBelow_of_iso_biproduct_intervalModule {M : ℝ ⥤ ModuleCat.{u} K}
    (hbM : IsBoundedBelowPersistenceModule M) {m : ℕ} {I : Fin m → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected)
    (e : M ≅ ⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i)) (i : Fin m) :
    BddBelow (I i) := by
  rcases isBoundedBelowPersistenceModule_iff.mp (hbM.ofIso e) with ⟨t₀, ht₀⟩
  refine ⟨t₀, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hsub := ht₀ x hlt
  let F : Fin m → ℝ ⥤ ModuleCat.{u} K := fun j ↦ @intervalModule ℝ _ K _ (I j) (hI j)
  have hsub_pi : Subsingleton (∀ j : Fin m, (F j).obj x) :=
    (functorBiproductPiEquiv F x).symm.injective.subsingleton
  have hsub_i : Subsingleton ((F i).obj x) :=
    ⟨fun u v ↦ by
      classical
      let f₁ : ∀ j : Fin m, (F j).obj x := fun j ↦ if h : j = i then h ▸ u else 0
      let f₂ : ∀ j : Fin m, (F j).obj x := fun j ↦ if h : j = i then h ▸ v else 0
      have heq := congrFun (Subsingleton.elim f₁ f₂) i
      simpa [f₁, f₂] using heq⟩
  have hnt : Nontrivial ((F i).obj x) :=
    (@intervalModuleObjLinearEquiv ℝ _ K _ (I i) (hI i) x hx).symm.injective.nontrivial
  exact false_of_nontrivial_of_subsingleton ((F i).obj x)

private lemma persistentBetti_congr_of_iso {M N : ℝ ⥤ ModuleCat.{v} K} (e : M ≅ N)
    {s t : ℝ} (hst : s ≤ t) :
    persistentBetti M hst = persistentBetti N hst := by
  let φ : persistentSubmodule M hst ≃ₗ[K] persistentSubmodule N hst :=
    { toFun := fun y ↦ ⟨(e.hom.app t).hom y.1, by
        rcases y.2 with ⟨x, hx⟩
        refine ⟨(e.hom.app s).hom x, ?_⟩
        have hnat := LinearMap.congr_fun
          (ModuleCat.hom_ext_iff.mp (e.hom.naturality (homOfLE hst))) x
        dsimp at hnat; rw [← hnat, hx]⟩
      invFun := fun z ↦ ⟨(e.inv.app t).hom z.1, by
        rcases z.2 with ⟨x, hx⟩
        refine ⟨(e.inv.app s).hom x, ?_⟩
        have hnat := LinearMap.congr_fun
          (ModuleCat.hom_ext_iff.mp (e.inv.naturality (homOfLE hst))) x
        dsimp at hnat; rw [← hnat, hx]⟩
      left_inv := fun y ↦ Subtype.ext <|
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (e.hom_inv_id_app t)) y.1
      right_inv := fun z ↦ Subtype.ext <|
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (e.inv_hom_id_app t)) z.1
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  rw [persistentBetti_def, persistentBetti_def, φ.finrank_eq]

private lemma persistentBetti_biproduct {m : ℕ} (F : Fin m → ℝ ⥤ ModuleCat.{v} K)
    {s t : ℝ} (hst : s ≤ t) [∀ i, FiniteDimensional K ((F i).obj t)] :
    persistentBetti (⨁ F) hst = ∑ i : Fin m, persistentBetti (F i) hst := by
  let e_s := functorBiproductPiEquiv F s
  let e_t := functorBiproductPiEquiv F t
  let ψ : persistentSubmodule (⨁ F) hst ≃ₗ[K] ∀ i : Fin m, persistentSubmodule (F i) hst :=
    { toFun := fun y i ↦ ⟨e_t y.1 i, by
        rcases y.2 with ⟨x, hx⟩
        refine ⟨e_s x i, ?_⟩
        rw [← hx, functorBiproductPiEquiv_map]⟩
      invFun := fun g ↦ ⟨e_t.symm (fun i ↦ (g i).1), by
        choose x hx using fun i ↦ (g i).2
        refine ⟨e_s.symm x, e_t.injective ?_⟩
        ext i
        rw [functorBiproductPiEquiv_map, e_s.apply_symm_apply, e_t.apply_symm_apply, hx]⟩
      left_inv := fun y ↦ Subtype.ext (e_t.symm_apply_apply y.1)
      right_inv := fun g ↦ by
        ext i
        exact congrFun (e_t.apply_symm_apply (fun j ↦ (g j).1)) i
      map_add' := fun y₁ y₂ ↦ by ext i; exact congrFun (map_add e_t y₁.1 y₂.1) i
      map_smul' := fun r y ↦ by ext i; exact congrFun (map_smul e_t r y.1) i }
  rw [persistentBetti_def, ψ.finrank_eq, Module.finrank_pi_fintype]
  rfl

variable (K) in
private lemma persistentBetti_intervalModule
    (I : Set ℝ) [I.OrdConnected] {s t : ℝ} (hst : s ≤ t)
    [Decidable (s ∈ I ∧ t ∈ I)] :
    persistentBetti (intervalModule K I) hst = if s ∈ I ∧ t ∈ I then 1 else 0 := by
  split_ifs with hmem
  · rw [persistentBetti_def]
    have hiso : IsIso ((intervalModule K I).map (homOfLE hst)) :=
      isIso_intervalModule_map_of_mem K (homOfLE hst) hmem.1 hmem.2
    have hsurj : Function.Surjective ((intervalModule K I).map (homOfLE hst)).hom :=
      fun y ↦ ⟨(inv ((intervalModule K I).map (homOfLE hst))).hom y, by simp⟩
    have htop : persistentSubmodule (intervalModule K I) hst = ⊤ := by
      rw [persistentSubmodule_def]; exact LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top, (intervalModuleObjLinearEquiv K hmem.2).finrank_eq,
      Module.finrank_self]
  · rw [persistentBetti_def]
    by_cases ht : t ∈ I
    · have hs : s ∉ I := fun hs ↦ hmem ⟨hs, ht⟩
      rw [persistentSubmodule_def, intervalModule_map_eq_zero_of_notMem_left K (homOfLE hst) hs,
        ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
    · have := subsingleton_intervalModule_obj_of_notMem K ht
      exact Module.finrank_zero_of_subsingleton

variable (K) in
private lemma exists_finset_persistentCount_intervalDiagram_eq_persistentBetti
    (I : Set ℝ) [hI : I.OrdConnected] (hb : BddBelow I) :
    ∃ S : Finset ℝ, ∀ (s t : ℝ) (hst : s ≤ t), s ∉ S → t ∉ S →
      (intervalDiagram I).persistentCount s t =
        persistentBetti (intervalModule K I) hst := by
  classical
  by_cases hnt : ∃ x ∈ I, ∃ y ∈ I, x < y
  · have hIne : I.Nonempty := let ⟨x, hx, _⟩ := hnt; ⟨x, hx⟩
    by_cases ha : BddAbove I
    · refine ⟨{sInf I, sSup I}, fun s t hst hs ht ↦ ?_⟩
      have hs_ne_inf : s ≠ sInf I := fun h ↦ hs (by simp [h])
      have hs_ne_sup : s ≠ sSup I := fun h ↦ hs (by simp [h])
      have ht_ne_inf : t ≠ sInf I := fun h ↦ ht (by simp [h])
      have ht_ne_sup : t ≠ sSup I := fun h ↦ ht (by simp [h])
      have hmem_iff : ∀ u : ℝ, u ≠ sInf I → u ≠ sSup I → (u ∈ I ↔ sInf I < u ∧ u < sSup I) := by
        intro u hu1 hu2
        refine ⟨fun huI ↦ ⟨lt_of_le_of_ne (csInf_le hb huI) hu1.symm,
          lt_of_le_of_ne (le_csSup ha huI) hu2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        obtain ⟨x, hxI, hxu⟩ := exists_lt_of_csInf_lt hIne h1
        obtain ⟨y, hyI, huy⟩ := exists_lt_of_lt_csSup hIne h2
        exact hI.out hxI hyI ⟨hxu.le, huy.le⟩
      rw [intervalDiagram_of_bddAbove hb ha hnt
          (WithTop.coe_lt_coe.mpr (sInf_lt_sSup_of_nontrivial hb ha hnt)),
        persistentBetti_intervalModule K I hst,
        AlgebraicTopology.ExtendedPersistenceDiagram.persistentCount_singleton]
      simp only [WithTop.coe_lt_coe]
      congr 1; apply propext
      rw [hmem_iff s hs_ne_inf hs_ne_sup, hmem_iff t ht_ne_inf ht_ne_sup]
      exact ⟨fun ⟨hbs, htd⟩ ↦
          have hbt := lt_of_le_of_ne hbs hs_ne_inf.symm
          ⟨⟨hbt, hst.trans_lt htd⟩, ⟨hbt.trans_le hst, htd⟩⟩,
        fun ⟨⟨hbs, _⟩, ⟨_, htd⟩⟩ ↦ ⟨hbs.le, htd⟩⟩
    · refine ⟨{sInf I}, fun s t hst hs ht ↦ ?_⟩
      have hs_ne : s ≠ sInf I := Finset.notMem_singleton.mp hs
      have ht_ne : t ≠ sInf I := Finset.notMem_singleton.mp ht
      have hmem_iff : ∀ u : ℝ, u ≠ sInf I → (u ∈ I ↔ sInf I < u) := by
        intro u hu
        refine ⟨fun huI ↦ lt_of_le_of_ne (csInf_le hb huI) hu.symm, fun h1 ↦ ?_⟩
        obtain ⟨x, hxI, hxu⟩ := exists_lt_of_csInf_lt hIne h1
        obtain ⟨y, hyI, huy⟩ := not_bddAbove_iff.mp ha u
        exact hI.out hxI hyI ⟨hxu.le, huy.le⟩
      rw [intervalDiagram_of_not_bddAbove hb ha hnt, persistentBetti_intervalModule K I hst,
        AlgebraicTopology.ExtendedPersistenceDiagram.persistentCount_singleton]
      simp only [WithTop.coe_lt_top, and_true]
      congr 1; apply propext
      rw [hmem_iff s hs_ne, hmem_iff t ht_ne]
      exact ⟨fun hbs ↦
          have hbt := lt_of_le_of_ne hbs hs_ne.symm
          ⟨hbt, hbt.trans_le hst⟩,
        fun ⟨hbs, _⟩ ↦ hbs.le⟩
  · have hcond : ¬ (BddBelow I ∧ ∃ x ∈ I, ∃ y ∈ I, x < y) := fun h ↦ hnt h.2
    rcases I.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · refine ⟨∅, fun s t hst _ _ ↦ ?_⟩
      rw [intervalDiagram_empty, persistentBetti_intervalModule K ∅ hst]; simp
    · have hsub : I ⊆ {c} := fun x hx ↦ by
        rcases lt_trichotomy x c with hlt | rfl | hgt
        · exact absurd ⟨x, hx, c, hc, hlt⟩ hnt
        · exact Set.mem_singleton x
        · exact absurd ⟨c, hc, x, hx, hgt⟩ hnt
      refine ⟨{c}, fun s t hst hs _ ↦ ?_⟩
      have hsI : s ∉ I := fun h ↦
        hs (Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hsub h)))
      rw [intervalDiagram_eq_zero_of_not_nontrivial hcond,
        persistentBetti_intervalModule K I hst]
      simp [hsI]

/-- Canonical extended persistence diagram (barcode) of a bounded-below finite-type persistence
module `M : ℝ ⥤ ModuleCat.{u} K`, independent of the chosen interval decomposition. -/
noncomputable def tameBarcode (M : ℝ ⥤ ModuleCat.{u} K)
    (hM : IsFiniteTypePersistenceModule M) (_hbM : IsBoundedBelowPersistenceModule M) :
    AlgebraicTopology.ExtendedPersistenceDiagram :=
  ∑ i : Fin hM.choose, intervalDiagram (hM.choose_spec.choose i)

private lemma exists_finset_persistentCount_sum_intervalDiagram_eq_persistentBetti
    {M : ℝ ⥤ ModuleCat.{u} K} (hbM : IsBoundedBelowPersistenceModule M)
    {m : ℕ} {I : Fin m → Set ℝ} (hI : ∀ i, (I i).OrdConnected)
    (e : M ≅ ⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i)) :
    ∃ S : Finset ℝ, ∀ (s t : ℝ) (hst : s ≤ t), s ∉ S → t ∉ S →
      (∑ i : Fin m, intervalDiagram (I i)).persistentCount s t =
        persistentBetti M hst := by
  classical
  have hb : ∀ i : Fin m, BddBelow (I i) := bddBelow_of_iso_biproduct_intervalModule hbM hI e
  choose Si hSi using fun i ↦
    @exists_finset_persistentCount_intervalDiagram_eq_persistentBetti K _ (I i) (hI i) (hb i)
  refine ⟨Finset.univ.biUnion Si, fun s t hst hs ht ↦ ?_⟩
  rw [AlgebraicTopology.ExtendedPersistenceDiagram.persistentCount_sum,
    persistentBetti_congr_of_iso e hst]
  let F : Fin m → ℝ ⥤ ModuleCat.{u} K := fun i ↦ @intervalModule ℝ _ K _ (I i) (hI i)
  have hfd : ∀ i : Fin m, FiniteDimensional K ((F i).obj t) := fun i ↦
    @instFiniteIntervalModuleObj ℝ _ K _ (I i) (hI i) t
  rw [persistentBetti_biproduct F hst]
  exact Finset.sum_congr rfl fun i _ ↦ hSi i s t hst
    (fun h ↦ hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))
    (fun h ↦ ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))

/-- Off a finite set of critical endpoints, the active-bar count `persistentCount s t` of
`tameBarcode M hM hbM` equals `persistentBetti M hst` for all `s ≤ t`. -/
theorem exists_finset_persistentCount_tameBarcode_eq_persistentBetti
    (M : ℝ ⥤ ModuleCat.{u} K) (hM : IsFiniteTypePersistenceModule M)
    (hbM : IsBoundedBelowPersistenceModule M) :
    ∃ S : Finset ℝ, ∀ (s t : ℝ) (hst : s ≤ t), s ∉ S → t ∉ S →
      (tameBarcode M hM hbM).persistentCount s t = persistentBetti M hst := by
  unfold tameBarcode
  exact exists_finset_persistentCount_sum_intervalDiagram_eq_persistentBetti hbM
    hM.choose_spec.choose_spec.choose hM.choose_spec.choose_spec.choose_spec.some

/-- **Decomposition-independence of `tameBarcode`**: for *any* finite interval decomposition
`e : M ≅ ⨁ i : Fin m, intervalModule K (I i)`, `tameBarcode M hM hbM` equals the sum of
`intervalDiagram (I i)`. -/
theorem tameBarcode_eq_sum_of_iso {M : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M)
    {m : ℕ} {I : Fin m → Set ℝ} (hI : ∀ i, (I i).OrdConnected)
    (e : M ≅ ⨁ fun i : Fin m ↦ @intervalModule ℝ _ K _ (I i) (hI i)) :
    tameBarcode M hM hbM = ∑ i : Fin m, intervalDiagram (I i) := by
  classical
  obtain ⟨S₁, hS₁⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti M hM hbM
  obtain ⟨S₂, hS₂⟩ := exists_finset_persistentCount_sum_intervalDiagram_eq_persistentBetti hbM hI e
  refine AlgebraicTopology.ExtendedPersistenceDiagram.eq_of_persistentCount_eq_off_finset
    (S₁ ∪ S₂) fun s t hst hs ht ↦ ?_
  rw [hS₁ s t hst (fun h ↦ hs (Finset.mem_union_left _ h))
      (fun h ↦ ht (Finset.mem_union_left _ h)),
    hS₂ s t hst (fun h ↦ hs (Finset.mem_union_right _ h))
      (fun h ↦ ht (Finset.mem_union_right _ h))]

/-- Natural-isomorphism invariance of `tameBarcode`. -/
theorem tameBarcode_congr_of_iso {M N : ℝ ⥤ ModuleCat.{u} K} (e : M ≅ N)
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M)
    (hN : IsFiniteTypePersistenceModule N) (hbN : IsBoundedBelowPersistenceModule N) :
    tameBarcode M hM hbM = tameBarcode N hN hbN := by
  classical
  obtain ⟨S₁, hS₁⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti M hM hbM
  obtain ⟨S₂, hS₂⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti N hN hbN
  refine AlgebraicTopology.ExtendedPersistenceDiagram.eq_of_persistentCount_eq_off_finset
    (S₁ ∪ S₂) fun s t hst hs ht ↦ ?_
  rw [hS₁ s t hst (fun h ↦ hs (Finset.mem_union_left _ h))
      (fun h ↦ ht (Finset.mem_union_left _ h)),
    hS₂ s t hst (fun h ↦ hs (Finset.mem_union_right _ h))
      (fun h ↦ ht (Finset.mem_union_right _ h)),
    persistentBetti_congr_of_iso e hst]

/-- Barcode of a zero persistence module is `0` (`∅`). -/
theorem tameBarcode_of_isZero {M : ℝ ⥤ ModuleCat.{u} K} (h0 : IsZero M)
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M) :
    tameBarcode M hM hbM = 0 := by
  let I₀ : Fin 0 → Set ℝ := Fin.elim0
  have hI₀ : ∀ i : Fin 0, (I₀ i).OrdConnected := fun i ↦ Fin.elim0 i
  have hz : IsZero (⨁ fun i : Fin 0 ↦ @intervalModule ℝ _ K _ (I₀ i) (hI₀ i)) :=
    isZero_biproduct_fin_zero _
  rw [tameBarcode_eq_sum_of_iso hM hbM hI₀ (h0.iso hz)]
  simp

variable (K) in
/-- Barcode of a single bounded-below interval persistence module `intervalModule K I` is
`intervalDiagram I`. -/
@[simp]
theorem tameBarcode_intervalModule
    (I : Set ℝ) [hI : I.OrdConnected]
    (hM : IsFiniteTypePersistenceModule (intervalModule K I))
    (hbM : IsBoundedBelowPersistenceModule (intervalModule K I)) :
    tameBarcode (intervalModule K I) hM hbM = intervalDiagram I := by
  let e : intervalModule K I ≅ ⨁ fun _ : Fin 1 ↦ intervalModule K I :=
    { hom := biproduct.ι (fun _ : Fin 1 ↦ intervalModule K I) 0
      inv := biproduct.desc fun _ ↦ 𝟙 (intervalModule K I)
      hom_inv_id := by simp
      inv_hom_id := by
        apply biproduct.hom_ext'; intro i
        rcases Fin.eq_zero i with rfl; simp }
  rw [tameBarcode_eq_sum_of_iso hM hbM (fun _ ↦ hI) e]
  simp

/-- Additivity of `tameBarcode` under binary biproducts. -/
theorem tameBarcode_biprod {M N : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M)
    (hN : IsFiniteTypePersistenceModule N) (hbN : IsBoundedBelowPersistenceModule N)
    (hMN : IsFiniteTypePersistenceModule (M ⊞ N))
    (hbMN : IsBoundedBelowPersistenceModule (M ⊞ N)) :
    tameBarcode (M ⊞ N) hMN hbMN = tameBarcode M hM hbM + tameBarcode N hN hbN := by
  let m₁ := hM.choose
  let I₁ := hM.choose_spec.choose
  let hI₁ := hM.choose_spec.choose_spec.choose
  let e₁ := hM.choose_spec.choose_spec.choose_spec.some
  let m₂ := hN.choose
  let I₂ := hN.choose_spec.choose
  let hI₂ := hN.choose_spec.choose_spec.choose
  let e₂ := hN.choose_spec.choose_spec.choose_spec.some
  let I : Fin (m₁ + m₂) → Set ℝ := Fin.append I₁ I₂
  have hI : ∀ k, (I k).OrdConnected := fun k ↦
    Fin.addCases (motive := fun k ↦ (I k).OrdConnected)
      (fun i ↦ by dsimp [I]; rw [Fin.append_left]; exact hI₁ i)
      (fun j ↦ by dsimp [I]; rw [Fin.append_right]; exact hI₂ j) k
  let F : Fin (m₁ + m₂) → ℝ ⥤ ModuleCat.{u} K := fun k ↦ @intervalModule ℝ _ K _ (I k) (hI k)
  have eL : (⨁ fun i : Fin m₁ ↦ @intervalModule ℝ _ K _ (I₁ i) (hI₁ i)) ≅
      ⨁ fun i : Fin m₁ ↦ F (Fin.castAdd m₂ i) :=
    biproduct.mapIso fun i ↦ intervalModuleEqIso (Fin.append_left I₁ I₂ i).symm (hI₁ i) _
  have eR : (⨁ fun j : Fin m₂ ↦ @intervalModule ℝ _ K _ (I₂ j) (hI₂ j)) ≅
      ⨁ fun j : Fin m₂ ↦ F (Fin.natAdd m₁ j) :=
    biproduct.mapIso fun j ↦ intervalModuleEqIso (Fin.append_right I₁ I₂ j).symm (hI₂ j) _
  let e : M ⊞ N ≅ ⨁ F :=
    Limits.biprod.mapIso (e₁ ≪≫ eL) (e₂ ≪≫ eR) ≪≫ biprodBiproductAddIso F
  rw [tameBarcode_eq_sum_of_iso hMN hbMN hI e, tameBarcode_eq_sum_of_iso hM hbM hI₁ e₁,
    tameBarcode_eq_sum_of_iso hN hbN hI₂ e₂, Fin.sum_univ_add]
  simp only [I, Fin.append_left, Fin.append_right]
  rfl

end TameBarcode

end CategoryTheory
