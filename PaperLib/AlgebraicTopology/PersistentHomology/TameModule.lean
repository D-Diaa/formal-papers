module

public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.Data.Finset.Sort
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tame 1-Parameter Persistence Modules, Abelian Subcategory Structure, and Bar Modules

This module formalizes 1-parameter tame persistence modules over a field `K`, defined as functors
`X : NNReal ⥤ ModuleCat.{u} K` with finite-dimensional stalks and a finite strictly increasing
critical grid `0 = t₀ < t₁ < ⋯ < tₖ` outside of which all transition maps are isomorphisms.
`tamePersistenceProperty K` endows `TamePersistenceModule K` with a `K`-linear abelian structure
whose inclusion preserves finite limits and colimits, and supports half-open bar objects
`barModule K a b`.

## Main declarations

- `CategoryTheory.tameGridAxiom`, `CategoryTheory.exists_common_tameGridAxiom`
- `CategoryTheory.IsTamePersistence`, `CategoryTheory.tamePersistenceProperty`,
  `CategoryTheory.TamePersistenceModule`
- `CategoryTheory.TamePersistenceModule.mono_iff_app_mono`, `epi_iff_app_epi`,
  `isIso_iff_app_isIso`, `exact_iff_app_exact`, `shortExact_iff_app_shortExact`
- `CategoryTheory.barInterval`, `CategoryTheory.barFunctor`, `isTamePersistence_barFunctor`,
  `not_isClosedUnderSubobjects_tamePersistenceProperty`, `barModule`
-/

@[expose] public section

universe u

open PaperLib.CategoryTheory

namespace CategoryTheory
open Limits ZeroObject

section TameGrid
variable {K : Type u} [Field K]

/-- A 1-parameter persistence module `X : NNReal ⥤ ModuleCat.{u} K` satisfies the tame grid axiom
with respect to `t : Fin (k + 1) → NNReal` if `t` is strictly increasing with `t 0 = 0` and every
transition map `X.map (homOfLE hsu)` across `(s, u]` avoiding `{t 1, …, t k}` is an isomorphism. -/
def tameGridAxiom (X : NNReal ⥤ ModuleCat.{u} K) {k : ℕ} (t : Fin (k + 1) → NNReal) : Prop :=
  StrictMono t ∧ t 0 = 0 ∧ ∀ ⦃s u : NNReal⦄ (hsu : s ≤ u),
    (∀ i : Fin k, ¬ (s < t i.succ ∧ t i.succ ≤ u)) → IsIso (X.map (homOfLE hsu))

/-- Definitional unfolding of `CategoryTheory.tameGridAxiom`. -/
lemma tameGridAxiom_def (X : NNReal ⥤ ModuleCat.{u} K) {k : ℕ} (t : Fin (k + 1) → NNReal) :
    tameGridAxiom X t = (StrictMono t ∧ t 0 = 0 ∧ ∀ ⦃s u : NNReal⦄ (hsu : s ≤ u),
      (∀ i : Fin k, ¬ (s < t i.succ ∧ t i.succ ≤ u)) → IsIso (X.map (homOfLE hsu))) := rfl

/-- Logical characterization of `CategoryTheory.tameGridAxiom`. -/
@[grind =] lemma tameGridAxiom_iff {X : NNReal ⥤ ModuleCat.{u} K} {k : ℕ}
    {t : Fin (k + 1) → NNReal} : tameGridAxiom X t ↔ StrictMono t ∧ t 0 = 0 ∧
      ∀ ⦃s u : NNReal⦄ (hsu : s ≤ u),
        (∀ i : Fin k, ¬ (s < t i.succ ∧ t i.succ ≤ u)) → IsIso (X.map (homOfLE hsu)) := Iff.rfl

/-- Strict monotonicity of a tame grid `t`. -/
lemma tameGridAxiom.strictMono {X : NNReal ⥤ ModuleCat.{u} K} {k : ℕ} {t : Fin (k + 1) → NNReal}
    (ht : tameGridAxiom X t) : StrictMono t := ht.1

/-- Basepoint condition `t 0 = 0` of a tame grid `t`. -/
lemma tameGridAxiom.zero_eq {X : NNReal ⥤ ModuleCat.{u} K} {k : ℕ} {t : Fin (k + 1) → NNReal}
    (ht : tameGridAxiom X t) : t 0 = 0 := ht.2.1

/-- Interval constancy of `X` away from positive grid points of `t`. -/
theorem tameGridAxiom.isIso_map {X : NNReal ⥤ ModuleCat.{u} K} {k : ℕ} {t : Fin (k + 1) → NNReal}
    (ht : tameGridAxiom X t) {s u : NNReal} (hsu : s ≤ u)
    (havoid : ∀ i : Fin k, ¬ (s < t i.succ ∧ t i.succ ≤ u)) : IsIso (X.map (homOfLE hsu)) :=
  ht.2.2 hsu havoid

/-- Constancy of `X` on half-open grid subintervals `[t j, t j.succ)`. -/
theorem tameGridAxiom.isIso_map_of_mem_Ico {X : NNReal ⥤ ModuleCat.{u} K} {k : ℕ}
    {t : Fin (k + 1) → NNReal} (ht : tameGridAxiom X t) (j : Fin k) {s u : NNReal}
    (hs : t j.castSucc ≤ s) (hsu : s ≤ u) (hu : u < t j.succ) : IsIso (X.map (homOfLE hsu)) := by
  refine ht.isIso_map hsu fun i ⟨hlt, hle⟩ ↦ ?_
  rcases lt_or_ge i j with hij | hij
  · exact not_lt_of_ge ((ht.strictMono.monotone hij).trans hs) hlt
  · exact not_lt_of_ge ((ht.strictMono.monotone (Fin.succ_le_succ_iff.mpr hij)).trans hle) hu

/-- Constancy of `X` on the terminal ray `[t (Fin.last k), ∞)`. -/
theorem tameGridAxiom.isIso_map_of_last_le {X : NNReal ⥤ ModuleCat.{u} K} {k : ℕ}
    {t : Fin (k + 1) → NNReal} (ht : tameGridAxiom X t) {s u : NNReal}
    (hs : t (Fin.last k) ≤ s) (hsu : s ≤ u) : IsIso (X.map (homOfLE hsu)) :=
  ht.isIso_map hsu fun i ⟨hlt, _⟩ ↦
    not_lt_of_ge ((ht.strictMono.monotone (Fin.le_last i.succ)).trans hs) hlt

/-- Transfer of `tameGridAxiom` across a natural isomorphism of persistence modules. -/
theorem tameGridAxiom.of_iso {X Y : NNReal ⥤ ModuleCat.{u} K} {k : ℕ} {t : Fin (k + 1) → NNReal}
    (ht : tameGridAxiom X t) (e : X ≅ Y) : tameGridAxiom Y t := by
  refine ⟨ht.strictMono, ht.zero_eq, fun s u hsu havoid ↦ ?_⟩
  have : IsIso (X.map (homOfLE hsu)) := ht.isIso_map hsu havoid
  have heq : Y.map (homOfLE hsu) = e.inv.app s ≫ X.map (homOfLE hsu) ≫ e.hom.app u := by
    rw [e.hom.naturality (homOfLE hsu), Iso.inv_hom_id_app_assoc]
  rw [heq]; infer_instance

/-- Refinement of a tame grid along a finer strictly increasing grid starting at `0`. -/
theorem tameGridAxiom.refine {X : NNReal ⥤ ModuleCat.{u} K} {k k' : ℕ}
    {t : Fin (k + 1) → NNReal} {t' : Fin (k' + 1) → NNReal} (ht : tameGridAxiom X t)
    (hmono : StrictMono t') (hzero : t' 0 = 0)
    (hsub : ∀ i : Fin k, ∃ j : Fin (k' + 1), t i.succ = t' j) : tameGridAxiom X t' := by
  refine ⟨hmono, hzero, fun s u hsu havoid ↦ ht.isIso_map hsu fun i ⟨hlt, hle⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := hsub i
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact (ht.zero_eq ▸ ht.strictMono (Fin.succ_pos i)).ne' (hj.trans hzero)
  · exact havoid j' ⟨hj ▸ hlt, hj ▸ hle⟩

/-- Canonical strictly increasing grid built from `S : Finset NNReal` by inserting `0`. -/
noncomputable def gridOfFinset (S : Finset NNReal) :
    Fin ((insert (0 : NNReal) S).card - 1 + 1) → NNReal :=
  (insert (0 : NNReal) S).orderEmbOfFin
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 S⟩)).symm

/-- Definitional unfolding of `CategoryTheory.gridOfFinset`. -/
lemma gridOfFinset_def (S : Finset NNReal) : gridOfFinset S = (insert (0 : NNReal) S).orderEmbOfFin
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 S⟩)).symm := rfl

private lemma strictMono_gridOfFinset (S : Finset NNReal) : StrictMono (gridOfFinset S) :=
  ((insert (0 : NNReal) S).orderEmbOfFin _).strictMono

private lemma gridOfFinset_zero (S : Finset NNReal) : gridOfFinset S 0 = 0 := by
  have hcard : (insert (0 : NNReal) S).card = (insert (0 : NNReal) S).card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 S⟩)).symm
  change (insert (0 : NNReal) S).orderEmbOfFin hcard ⟨0, Nat.succ_pos _⟩ = 0
  rw [Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)]
  exact le_antisymm (Finset.min'_le _ 0 (Finset.mem_insert_self 0 S)) bot_le

private lemma mem_range_gridOfFinset {S : Finset NNReal} {x : NNReal} (hx : x ∈ S) :
    ∃ j, x = gridOfFinset S j := by
  have hmem : x ∈ Set.range (gridOfFinset S) := by
    rw [gridOfFinset, Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)
  rcases hmem with ⟨j, rfl⟩; exact ⟨j, rfl⟩

/-- Any two tame grids admit a common strictly increasing refinement. -/
theorem exists_common_tameGridAxiom {X₁ X₂ : NNReal ⥤ ModuleCat.{u} K} {k₁ k₂ : ℕ}
    {t₁ : Fin (k₁ + 1) → NNReal} {t₂ : Fin (k₂ + 1) → NNReal}
    (ht₁ : tameGridAxiom X₁ t₁) (ht₂ : tameGridAxiom X₂ t₂) :
    ∃ (k : ℕ) (t : Fin (k + 1) → NNReal), tameGridAxiom X₁ t ∧ tameGridAxiom X₂ t := by
  classical
  let S : Finset NNReal := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  exact ⟨(insert (0 : NNReal) S).card - 1, gridOfFinset S,
    ht₁.refine (strictMono_gridOfFinset S) (gridOfFinset_zero S) fun _ ↦
      mem_range_gridOfFinset (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))),
    ht₂.refine (strictMono_gridOfFinset S) (gridOfFinset_zero S) fun _ ↦
      mem_range_gridOfFinset (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp)))⟩
end TameGrid

section AbelianSubcategory
/-- A 1-parameter persistence module `X : NNReal ⥤ ModuleCat.{u} K` is tame if every stalk `X.obj s`
is finite-dimensional over `K` and `X` admits a finite tame grid. -/
def IsTamePersistence (K : Type u) [Field K] (X : NNReal ⥤ ModuleCat.{u} K) : Prop :=
  (∀ s : NNReal, FiniteDimensional K (X.obj s)) ∧
    ∃ (k : ℕ) (t : Fin (k + 1) → NNReal), tameGridAxiom X t

/-- Definitional unfolding of `CategoryTheory.IsTamePersistence`. -/
lemma isTamePersistence_def (K : Type u) [Field K] (X : NNReal ⥤ ModuleCat.{u} K) :
    IsTamePersistence K X = ((∀ s : NNReal, FiniteDimensional K (X.obj s)) ∧
      ∃ (k : ℕ) (t : Fin (k + 1) → NNReal), tameGridAxiom X t) := rfl

/-- Logical characterization of `CategoryTheory.IsTamePersistence`. -/
@[grind =] lemma isTamePersistence_iff {K : Type u} [Field K] {X : NNReal ⥤ ModuleCat.{u} K} :
    IsTamePersistence K X ↔ (∀ s : NNReal, FiniteDimensional K (X.obj s)) ∧
      ∃ (k : ℕ) (t : Fin (k + 1) → NNReal), tameGridAxiom X t := Iff.rfl

/-- The object property `IsTamePersistence K` on `NNReal ⥤ ModuleCat.{u} K`. -/
def tamePersistenceProperty (K : Type u) [Field K] :
    ObjectProperty (NNReal ⥤ ModuleCat.{u} K) := IsTamePersistence K

/-- Definitional unfolding of `CategoryTheory.tamePersistenceProperty`. -/
lemma tamePersistenceProperty_def (K : Type u) [Field K] :
    tamePersistenceProperty K = IsTamePersistence K := rfl

/-- Logical characterization of `CategoryTheory.tamePersistenceProperty`. -/
@[simp, grind =] lemma tamePersistenceProperty_iff {K : Type u} [Field K]
    {X : NNReal ⥤ ModuleCat.{u} K} : tamePersistenceProperty K X ↔ IsTamePersistence K X := Iff.rfl

/-- The full subcategory of 1-parameter tame persistence modules over a field `K`. -/
abbrev TamePersistenceModule (K : Type u) [Field K] := (tamePersistenceProperty K).FullSubcategory

/-- Every stalk `M.obj.obj s` of a `TamePersistenceModule K` is finite-dimensional over `K`. -/
instance instFiniteDimensionalTamePersistenceObj (K : Type u) [Field K]
    (M : TamePersistenceModule K) (s : NNReal) : FiniteDimensional K (M.obj.obj s) :=
  M.property.1 s

/-- Every zero persistence module is tame, witnessed by the 1-point grid `![0]`. -/
theorem isTamePersistence_of_isZero {K : Type u} [Field K] {Z : NNReal ⥤ ModuleCat.{u} K}
    (hZ : IsZero Z) : IsTamePersistence K Z := by
  refine ⟨fun s ↦ ?_, 0, fun _ ↦ 0, fun _ _ hij ↦ (lt_irrefl 0 (by omega)).elim, rfl,
    fun s u _ _ ↦ ⟨0, (hZ.obj s).eq_of_src _ _, (hZ.obj u).eq_of_src _ _⟩⟩
  have hid := (IsZero.iff_id_eq_zero _).mp (hZ.obj s)
  have : Subsingleton (Z.obj s) := ⟨fun x y ↦ congr(($hid).hom x).trans congr(($hid).hom y).symm⟩
  infer_instance

/-- `tamePersistenceProperty K` contains the zero persistence module. -/
instance instContainsZeroTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isTamePersistence_of_isZero (isZero_zero _)⟩

/-- `IsTamePersistence` is invariant under natural isomorphism. -/
theorem IsTamePersistence.of_iso {K : Type u} [Field K] {X Y : NNReal ⥤ ModuleCat.{u} K}
    (hX : IsTamePersistence K X) (e : X ≅ Y) : IsTamePersistence K Y := by
  obtain ⟨hfd, k, t, ht⟩ := hX
  exact ⟨fun s ↦ by have := hfd s; exact LinearEquiv.finiteDimensional (e.app s).toLinearEquiv,
    k, t, ht.of_iso e⟩

/-- `tamePersistenceProperty K` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).IsClosedUnderIsomorphisms := ⟨fun e hX ↦ hX.of_iso e⟩

/-- The kernel of any morphism `f : X ⟶ Y` between tame persistence modules is tame. -/
theorem IsTamePersistence.kernel {K : Type u} [Field K] {X Y : NNReal ⥤ ModuleCat.{u} K}
    (f : X ⟶ Y) (hX : IsTamePersistence K X) (hY : IsTamePersistence K Y) :
    IsTamePersistence K (Limits.kernel f) := by
  obtain ⟨hfdX, _, _, ht₁⟩ := hX; obtain ⟨_, _, _, ht₂⟩ := hY
  obtain ⟨k, t, htX, htY⟩ := exists_common_tameGridAxiom ht₁ ht₂
  refine ⟨fun s ↦ by
    have := hfdX s
    exact FiniteDimensional.of_injective ((Limits.kernel.ι f).app s).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance),
    k, t, htX.strictMono, htX.zero_eq, fun s u hsu havoid ↦ ?_⟩
  have : IsIso (X.map (homOfLE hsu)) := htX.isIso_map hsu havoid
  have : IsIso (Y.map (homOfLE hsu)) := htY.isIso_map hsu havoid
  let E_s := (evaluation NNReal (ModuleCat.{u} K)).obj s
  let E_u := (evaluation NNReal (ModuleCat.{u} K)).obj u
  let kIso := Limits.kernel.mapIso (E_s.map f) (E_u.map f)
    (asIso (X.map (homOfLE hsu))) (asIso (Y.map (homOfLE hsu))) (f.naturality (homOfLE hsu)).symm
  have hcomm : (Limits.kernel f).map (homOfLE hsu) =
      (PreservesKernel.iso E_s f).hom ≫ kIso.hom ≫ (PreservesKernel.iso E_u f).inv := by
    rw [← cancel_mono (E_u.map (Limits.kernel.ι f))]
    have hnat : (Limits.kernel f).map (homOfLE hsu) ≫ E_u.map (Limits.kernel.ι f) =
        E_s.map (Limits.kernel.ι f) ≫ X.map (homOfLE hsu) :=
      (Limits.kernel.ι f).naturality (homOfLE hsu)
    rw [hnat, Category.assoc, Category.assoc]; simp [kIso]
  rw [hcomm]; infer_instance

/-- `tamePersistenceProperty K` is closed under kernels. -/
instance instIsClosedUnderKernelsTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, _, hkf, hX, hY⟩
    exact (IsTamePersistence.kernel f hX hY).of_iso
      (IsLimit.conePointUniqueUpToIso (limit.isLimit _) hkf)

/-- The cokernel of any morphism `f : X ⟶ Y` between tame persistence modules is tame. -/
theorem IsTamePersistence.cokernel {K : Type u} [Field K] {X Y : NNReal ⥤ ModuleCat.{u} K}
    (f : X ⟶ Y) (hX : IsTamePersistence K X) (hY : IsTamePersistence K Y) :
    IsTamePersistence K (Limits.cokernel f) := by
  obtain ⟨_, _, _, ht₁⟩ := hX; obtain ⟨hfdY, _, _, ht₂⟩ := hY
  obtain ⟨k, t, htX, htY⟩ := exists_common_tameGridAxiom ht₁ ht₂
  refine ⟨fun s ↦ by
    have := hfdY s
    exact FiniteDimensional.of_surjective ((Limits.cokernel.π f).app s).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance),
    k, t, htX.strictMono, htX.zero_eq, fun s u hsu havoid ↦ ?_⟩
  have : IsIso (X.map (homOfLE hsu)) := htX.isIso_map hsu havoid
  have : IsIso (Y.map (homOfLE hsu)) := htY.isIso_map hsu havoid
  let E_s := (evaluation NNReal (ModuleCat.{u} K)).obj s
  let E_u := (evaluation NNReal (ModuleCat.{u} K)).obj u
  let cIso := Limits.cokernel.mapIso (E_s.map f) (E_u.map f)
    (asIso (X.map (homOfLE hsu))) (asIso (Y.map (homOfLE hsu))) (f.naturality (homOfLE hsu)).symm
  have hcomm : (Limits.cokernel f).map (homOfLE hsu) =
      (PreservesCokernel.iso E_s f).hom ≫ cIso.hom ≫ (PreservesCokernel.iso E_u f).inv := by
    rw [← cancel_epi (E_s.map (Limits.cokernel.π f))]
    have hnat : E_s.map (Limits.cokernel.π f) ≫ (Limits.cokernel f).map (homOfLE hsu) =
        Y.map (homOfLE hsu) ≫ E_u.map (Limits.cokernel.π f) :=
      ((Limits.cokernel.π f).naturality (homOfLE hsu)).symm
    rw [hnat, ← Category.assoc, ← Category.assoc]; simp [cIso]
  rw [hcomm]; infer_instance

/-- `tamePersistenceProperty K` is closed under cokernels. -/
instance instIsClosedUnderCokernelsTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, _, hcf, hX, hY⟩
    exact (IsTamePersistence.cokernel f hX hY).of_iso
      (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hcf)

/-- `IsTamePersistence` is closed under extensions in `NNReal ⥤ ModuleCat.{u} K`. -/
theorem IsTamePersistence.of_shortExact {K : Type u} [Field K]
    {S : ShortComplex (NNReal ⥤ ModuleCat.{u} K)} (hS : S.ShortExact)
    (h₁ : IsTamePersistence K S.X₁) (h₃ : IsTamePersistence K S.X₃) :
    IsTamePersistence K S.X₂ := by
  obtain ⟨hfd₁, _, _, ht₁⟩ := h₁; obtain ⟨hfd₃, _, _, ht₃⟩ := h₃
  obtain ⟨k, t, htX₁, htX₃⟩ := exists_common_tameGridAxiom ht₁ ht₃
  refine ⟨fun s ↦ ?_, k, t, htX₁.strictMono, htX₁.zero_eq, fun s u hsu havoid ↦
    ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
      (S.mapNatTrans ((evaluation _ _).map (homOfLE hsu)))
      (hS.map_of_exact _) (hS.map_of_exact _) (htX₁.isIso_map hsu havoid)
      (htX₃.isIso_map hsu havoid)⟩
  let E_s := (evaluation NNReal (ModuleCat.{u} K)).obj s
  have : Module.Finite K (S.map E_s).X₁ := hfd₁ s
  have : Module.Finite K (S.map E_s).X₃ := hfd₃ s
  have hSs : (S.map E_s).ShortExact := hS.map_of_exact E_s
  exact Module.Finite.of_exact
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSs.exact)
    hSs.moduleCat_surjective_g

/-- `tamePersistenceProperty K` is closed under extensions. -/
instance instIsClosedUnderExtensionsTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ ↦ IsTamePersistence.of_shortExact hS h₁ h₃⟩

/-- The binary biproduct of two tame persistence modules is tame. -/
theorem IsTamePersistence.biprod {K : Type u} [Field K] {X Y : NNReal ⥤ ModuleCat.{u} K}
    (hX : IsTamePersistence K X) (hY : IsTamePersistence K Y) : IsTamePersistence K (X ⊞ Y) :=
  (tamePersistenceProperty K).prop_biprod hX hY

/-- `tamePersistenceProperty K` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact ((p.prop_diag_obj (.mk .left)).biprod (p.prop_diag_obj (.mk .right))).of_iso
      (biprod.isoProd _ _ ≪≫ IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))

/-- `tamePersistenceProperty K` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- `tamePersistenceProperty K` is closed under binary coproducts. -/
instance instIsClosedUnderBinaryCoproductsTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).IsClosedUnderBinaryCoproducts where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    exact ((p.prop_diag_obj (.mk .left)).biprod (p.prop_diag_obj (.mk .right))).of_iso
      (biprod.isoCoprod _ _ ≪≫ IsColimit.coconePointUniqueUpToIso (coprodIsCoprod _ _)
        ((IsColimit.precomposeInvEquiv (diagramIsoPair p.diag) _).2 p.isColimit))

/-- `tamePersistenceProperty K` is closed under finite coproducts. -/
instance instIsClosedUnderFiniteCoproductsTamePersistenceProperty (K : Type u) [Field K] :
    (tamePersistenceProperty K).IsClosedUnderFiniteCoproducts :=
  ObjectProperty.IsClosedUnderFiniteCoproducts.mk'

/-- The forgetful inclusion `(tamePersistenceProperty K).ι` preserves monomorphisms. -/
instance instPreservesMonomorphismsTamePersistenceι (K : Type u) [Field K] :
    (tamePersistenceProperty K).ι.PreservesMonomorphisms :=
  (tamePersistenceProperty K).preservesMonomorphisms_ι_of_isNormalEpiCategory

/-- The forgetful inclusion `(tamePersistenceProperty K).ι` preserves epimorphisms. -/
instance instPreservesEpimorphismsTamePersistenceι (K : Type u) [Field K] :
    (tamePersistenceProperty K).ι.PreservesEpimorphisms :=
  (tamePersistenceProperty K).preservesEpimorphisms_ι_of_isNormalMonoCategory

namespace TamePersistenceModule

variable {K : Type u} [Field K]

/-- A morphism in `TamePersistenceModule K` is mono iff every stalk map is mono. -/
theorem mono_iff_app_mono {X Y : TamePersistenceModule K} (f : X ⟶ Y) :
    Mono f ↔ ∀ s : NNReal, Mono (f.hom.app s) := by
  rw [← NatTrans.mono_iff_mono_app]
  exact ⟨fun _ ↦ inferInstanceAs (Mono ((tamePersistenceProperty K).ι.map f)),
    fun h ↦ (tamePersistenceProperty K).ι.mono_of_mono_map h⟩

/-- A morphism in `TamePersistenceModule K` is epi iff every stalk map is epi. -/
theorem epi_iff_app_epi {X Y : TamePersistenceModule K} (f : X ⟶ Y) :
    Epi f ↔ ∀ s : NNReal, Epi (f.hom.app s) := by
  rw [← NatTrans.epi_iff_epi_app]
  exact ⟨fun _ ↦ inferInstanceAs (Epi ((tamePersistenceProperty K).ι.map f)),
    fun h ↦ (tamePersistenceProperty K).ι.epi_of_epi_map h⟩

/-- A morphism in `TamePersistenceModule K` is an iso iff every stalk map is an iso. -/
theorem isIso_iff_app_isIso {X Y : TamePersistenceModule K} (f : X ⟶ Y) :
    IsIso f ↔ ∀ s : NNReal, IsIso (f.hom.app s) := by
  rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]

/-- A short complex in `TamePersistenceModule K` is exact iff every stalk complex is exact. -/
theorem exact_iff_app_exact (S : ShortComplex (TamePersistenceModule K)) :
    S.Exact ↔ ∀ s : NNReal,
      (S.map ((tamePersistenceProperty K).ι ⋙
        (evaluation NNReal (ModuleCat.{u} K)).obj s)).Exact := by
  rw [← S.exact_map_iff_of_faithful (tamePersistenceProperty K).ι]
  refine ⟨fun h s ↦ h.map ((evaluation NNReal (ModuleCat.{u} K)).obj s), fun h ↦ ?_⟩
  rw [(S.map (tamePersistenceProperty K).ι).exact_iff_isZero_homology, Functor.isZero_iff]
  intro s
  let E_s := (evaluation NNReal (ModuleCat.{u} K)).obj s
  have hs := h s
  have heq : S.map ((tamePersistenceProperty K).ι ⋙ E_s) =
      (S.map (tamePersistenceProperty K).ι).map E_s := rfl
  rw [heq, ShortComplex.exact_iff_isZero_homology] at hs
  exact hs.of_iso ((S.map (tamePersistenceProperty K).ι).mapHomologyIso E_s).symm

/-- A short complex in `TamePersistenceModule K` is short exact iff every stalk complex is. -/
theorem shortExact_iff_app_shortExact (S : ShortComplex (TamePersistenceModule K)) :
    S.ShortExact ↔ ∀ s : NNReal,
      (S.map ((tamePersistenceProperty K).ι ⋙
        (evaluation NNReal (ModuleCat.{u} K)).obj s)).ShortExact :=
  ⟨fun hS _ ↦ hS.map_of_exact _, fun h ↦ ShortComplex.ShortExact.mk'
    ((exact_iff_app_exact S).mpr fun s ↦ (h s).exact)
    ((mono_iff_app_mono S.f).mpr fun s ↦ (h s).mono_f)
    ((epi_iff_app_epi S.g).mpr fun s ↦ (h s).epi_g)⟩

end TamePersistenceModule

end AbelianSubcategory

section BarIntervals

/-- The left-closed, right-open bar interval `[a, b) = {s : NNReal | a ≤ s ∧ (s : ENNReal) < b}`. -/
def barInterval (a : NNReal) (b : ENNReal) : Set NNReal :=
  {s : NNReal | a ≤ s ∧ (s : ENNReal) < b}

/-- Definitional unfolding of `CategoryTheory.barInterval`. -/
lemma barInterval_def (a : NNReal) (b : ENNReal) :
    barInterval a b = {s : NNReal | a ≤ s ∧ (s : ENNReal) < b} := rfl

/-- Membership characterization for `CategoryTheory.barInterval`. -/
@[simp, grind =]
lemma mem_barInterval_iff {a : NNReal} {b : ENNReal} {s : NNReal} :
    s ∈ barInterval a b ↔ a ≤ s ∧ (s : ENNReal) < b := Iff.rfl

/-- When `b = ⊤`, `barInterval a ⊤` coincides with `Set.Ici a`. -/
@[simp]
lemma barInterval_top (a : NNReal) : barInterval a ⊤ = Set.Ici a := by
  ext s; simp [ENNReal.coe_lt_top]

/-- For finite death `(b : NNReal)`, `barInterval a b` coincides with `Set.Ico a b`. -/
@[simp]
lemma barInterval_coe (a b : NNReal) : barInterval a (b : ENNReal) = Set.Ico a b := by ext s; simp

/-- Every bar interval `barInterval a b` is order-convex in `NNReal`. -/
instance instOrdConnectedBarInterval (a : NNReal) (b : ENNReal) :
    (barInterval a b).OrdConnected :=
  ⟨fun _ hx _ hy _ ⟨hxz, hzy⟩ ↦ ⟨hx.1.trans hxz, (ENNReal.coe_le_coe.mpr hzy).trans_lt hy.2⟩⟩

/-- `barInterval a b` is empty if and only if `b ≤ (a : ENNReal)`. -/
@[simp]
theorem barInterval_eq_empty_iff {a : NNReal} {b : ENNReal} :
    barInterval a b = ∅ ↔ b ≤ (a : ENNReal) := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ by_contra fun hab ↦ h a ⟨le_rfl, lt_of_not_ge hab⟩,
    fun hba s ⟨has, hsb⟩ ↦ not_lt_of_ge (hba.trans (ENNReal.coe_le_coe.mpr has)) hsb⟩

/-- `barInterval a b` is nonempty if and only if `(a : ENNReal) < b`. -/
@[simp]
theorem barInterval_nonempty_iff {a : NNReal} {b : ENNReal} :
    (barInterval a b).Nonempty ↔ (a : ENNReal) < b := by
  rw [Set.nonempty_iff_ne_empty, Ne, barInterval_eq_empty_iff, not_le]

/-- When `(a : ENNReal) < b`, the birth point `a` lies in `barInterval a b`. -/
lemma left_mem_barInterval {a : NNReal} {b : ENNReal} (hab : (a : ENNReal) < b) :
    a ∈ barInterval a b := ⟨le_rfl, hab⟩

/-- For `(a : ENNReal) < b`, the bar interval `barInterval a b` is poset-connected. -/
theorem isPosetConnected_barInterval {a : NNReal} {b : ENNReal} (hab : (a : ENNReal) < b) :
    PaperLib.Set.IsPosetConnected (barInterval a b) := by
  rw [PaperLib.Set.isPosetConnected_iff]
  have ha : a ∈ barInterval a b := left_mem_barInterval hab
  refine ⟨⟨a, ha⟩, fun x hx y hy ↦ ?_⟩
  let r : barInterval a b → barInterval a b → Prop := fun u v ↦ (u : NNReal) ≤ v
  exact Relation.EqvGen.trans (r := r) ⟨x, hx⟩ ⟨a, ha⟩ ⟨y, hy⟩
    (Relation.EqvGen.symm (r := r) ⟨a, ha⟩ ⟨x, hx⟩ (Relation.EqvGen.rel (r := r) _ _ hx.1))
    (Relation.EqvGen.rel (r := r) ⟨a, ha⟩ ⟨y, hy⟩ hy.1)

/-- Intersection of two bar intervals is `barInterval (max a₁ a₂) (min b₁ b₂)`. -/
lemma barInterval_inter_barInterval (a₁ a₂ : NNReal) (b₁ b₂ : ENNReal) :
    barInterval a₁ b₁ ∩ barInterval a₂ b₂ = barInterval (max a₁ a₂) (min b₁ b₂) := by
  ext s; simp [max_le_iff, lt_min_iff, and_left_comm, and_assoc]

end BarIntervals

section BarModules

/-- The 1-parameter bar functor `K(a, b) : NNReal ⥤ ModuleCat.{u} K` supported on `[a, b)`. -/
noncomputable def barFunctor (K : Type u) [Field K] (a : NNReal) (b : ENNReal) :
    NNReal ⥤ ModuleCat.{u} K :=
  intervalModule K (barInterval a b)

/-- Definitional unfolding of `CategoryTheory.barFunctor`. -/
lemma barFunctor_def (K : Type u) [Field K] (a : NNReal) (b : ENNReal) :
    barFunctor K a b = intervalModule K (barInterval a b) := rfl

/-- Every bar functor `barFunctor K a b` is a tame persistence module. -/
theorem isTamePersistence_barFunctor (K : Type u) [Field K] (a : NNReal) (b : ENNReal) :
    IsTamePersistence K (barFunctor K a b) := by
  classical
  let S : Finset NNReal := if b = ⊤ then {a} else {a, b.toNNReal}
  refine ⟨fun s ↦ by rw [barFunctor_def]; infer_instance, (insert (0 : NNReal) S).card - 1,
    gridOfFinset S, strictMono_gridOfFinset S, gridOfFinset_zero S, fun s u hsu havoid ↦ ?_⟩
  have hmem_grid : ∀ x : NNReal, x ∈ S → 0 < x → ¬ (s < x ∧ x ≤ u) := fun x hx hpos hcross ↦ by
    obtain ⟨j, hj⟩ := mem_range_gridOfFinset hx
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact hpos.ne' (hj.trans (gridOfFinset_zero S))
    · exact havoid i ⟨hj ▸ hcross.1, hj ▸ hcross.2⟩
  have haS : a ∈ S := by dsimp [S]; split_ifs <;> simp
  by_cases hs : s ∈ barInterval a b
  · have hu : u ∈ barInterval a b := by
      refine ⟨hs.1.trans hsu, ?_⟩
      rcases eq_or_ne b ⊤ with rfl | hb_top
      · exact ENNReal.coe_lt_top
      · have hsb : s < b.toNNReal := by
          have := hs.2; rwa [← ENNReal.coe_toNNReal hb_top, ENNReal.coe_lt_coe] at this
        have hub : u < b.toNNReal := by_contra fun hbu ↦ hmem_grid b.toNNReal
          (by simp [S, hb_top]) (bot_le.trans_lt hsb) ⟨hsb, le_of_not_gt hbu⟩
        rwa [← ENNReal.coe_toNNReal hb_top, ENNReal.coe_lt_coe]
    exact isIso_intervalModule_map_of_mem K (homOfLE hsu) hs hu
  · have hu : u ∉ barInterval a b := fun hu_mem ↦ by
      rcases lt_or_ge s a with hsa | has
      · exact hmem_grid a haS (bot_le.trans_lt hsa) ⟨hsa, hu_mem.1⟩
      · exact not_lt_of_ge ((not_lt.mp fun hsb ↦ hs ⟨has, hsb⟩).trans
          (ENNReal.coe_le_coe.mpr hsu)) hu_mem.2
    exact ⟨0, (isZero_intervalModule_obj_of_notMem K hs).eq_of_src _ _,
      (isZero_intervalModule_obj_of_notMem K hu).eq_of_src _ _⟩

private noncomputable def intervalIndicatorHom (K : Type u) [Field K] {A B : Set NNReal}
    [A.OrdConnected] [B.OrdConnected]
    (hcompat : ∀ ⦃s u : NNReal⦄, s ≤ u → s ∈ A → u ∈ B → u ∈ A ∧ s ∈ B) :
    intervalModule K A ⟶ intervalModule K B where
  app s := ModuleCat.ofHom
    { toFun := fun g _ ↦ by classical exact if hsA : s ∈ A then g ⟨hsA⟩ else 0
      map_add' := fun g₁ g₂ ↦ by
        classical
        funext _
        change (if hsA : s ∈ A then g₁ ⟨hsA⟩ + g₂ ⟨hsA⟩ else 0) =
          (if hsA : s ∈ A then g₁ ⟨hsA⟩ else 0) + (if hsA : s ∈ A then g₂ ⟨hsA⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r g ↦ by
        classical
        funext _
        change (if hsA : s ∈ A then r * g ⟨hsA⟩ else 0) = r * (if hsA : s ∈ A then g ⟨hsA⟩ else 0)
        split_ifs <;> simp }
  naturality {s u} f := by
    classical
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨huB⟩ ↦ ?_
    change (if huA : u ∈ A then (if hsA : s ∈ A then g ⟨hsA⟩ else 0) else 0) =
      if hsB : s ∈ B then (if hsA : s ∈ A then g ⟨hsA⟩ else 0) else 0
    by_cases hsA : s ∈ A
    · obtain ⟨huA, hsB⟩ := hcompat (leOfHom f) hsA huB; simp [hsA, huA, hsB]
    · simp [hsA]

private lemma intervalIndicatorHom_app_apply_of_mem (K : Type u) [Field K] {A B : Set NNReal}
    [A.OrdConnected] [B.OrdConnected]
    (hcompat : ∀ ⦃s u : NNReal⦄, s ≤ u → s ∈ A → u ∈ B → u ∈ A ∧ s ∈ B)
    {s : NNReal} (hsA : s ∈ A) (hsB : PLift (s ∈ B)) (g : (intervalModule K A).obj s) :
    (intervalIndicatorHom K hcompat).app s g hsB = g ⟨hsA⟩ := by
  classical
  change (if hsA' : s ∈ A then g ⟨hsA'⟩ else 0) = g ⟨hsA⟩; simp [hsA]

/-- Sharpness counterexample: `tamePersistenceProperty K` is not closed under arbitrary ambient
subobjects in `NNReal ⥤ ModuleCat.{u} K` (`intervalModule K (Set.Ioo 0 1) ↪ barFunctor K 0 1`). -/
theorem not_isClosedUnderSubobjects_tamePersistenceProperty (K : Type u) [Field K] :
    ¬ (tamePersistenceProperty K).IsClosedUnderSubobjects := by
  intro hsub
  let I₀ : Set NNReal := Set.Ioo 0 1
  let Y : NNReal ⥤ ModuleCat.{u} K := intervalModule K I₀
  have hcompat : ∀ ⦃s u : NNReal⦄, s ≤ u → s ∈ I₀ → u ∈ barInterval 0 1 →
      u ∈ I₀ ∧ s ∈ barInterval 0 1 := fun s u hsu hs hu ↦
    ⟨⟨hs.1.trans_le hsu, by simpa using hu.2⟩, ⟨bot_le, by simpa using hs.2⟩⟩
  let ιMap : Y ⟶ barFunctor K 0 1 := intervalIndicatorHom K hcompat
  have hmono : Mono ιMap := (NatTrans.mono_iff_mono_app ιMap).mpr fun s ↦ by
    rw [ModuleCat.mono_iff_injective]; intro g₁ g₂ hg; funext ⟨hs⟩
    have hsX : s ∈ barInterval 0 1 := ⟨bot_le, by simpa using hs.2⟩
    have heval := congrFun hg ⟨hsX⟩
    change ((intervalIndicatorHom K hcompat).app s g₁) ⟨hsX⟩ =
      ((intervalIndicatorHom K hcompat).app s g₂) ⟨hsX⟩ at heval
    rwa [intervalIndicatorHom_app_apply_of_mem K hcompat hs ⟨hsX⟩,
      intervalIndicatorHom_app_apply_of_mem K hcompat hs ⟨hsX⟩] at heval
  obtain ⟨_, k, t, ht⟩ : IsTamePersistence K Y :=
    @ObjectProperty.prop_of_mono _ _ (tamePersistenceProperty K) hsub Y _ ιMap hmono
      (isTamePersistence_barFunctor K 0 1)
  let u : NNReal := if hk : 0 < k then min (1 / 2) (t ⟨1, Nat.succ_lt_succ hk⟩ / 2) else 1 / 2
  have hu_pos : 0 < u := by
    dsimp [u]; split_ifs with hk
    · exact lt_min (by norm_num) (half_pos (ht.zero_eq ▸
        ht.strictMono (Nat.zero_lt_one : (0 : Fin (k + 1)) < ⟨1, Nat.succ_lt_succ hk⟩)))
    · norm_num
  have havoid : ∀ i : Fin k, ¬ ((0 : NNReal) < t i.succ ∧ t i.succ ≤ u) := fun i ⟨_, hle⟩ ↦ by
    have hk : 0 < k := Fin.pos i
    have ht1_le : t ⟨1, Nat.succ_lt_succ hk⟩ ≤ t i.succ :=
      ht.strictMono.monotone (Nat.succ_le_succ (Nat.zero_le i.1))
    have ht1_pos : 0 < t ⟨1, Nat.succ_lt_succ hk⟩ :=
      ht.zero_eq ▸ ht.strictMono (Nat.zero_lt_one : (0 : Fin (k + 1)) < ⟨1, Nat.succ_lt_succ hk⟩)
    exact not_lt_of_ge (ht1_le.trans (hle.trans (by simp [u, hk])))
      (NNReal.half_lt_self ht1_pos.ne')
  have : IsIso (Y.map (homOfLE (bot_le : (0 : NNReal) ≤ u))) := ht.isIso_map bot_le havoid
  have hYu : IsZero (Y.obj u) := (isZero_intervalModule_obj_of_notMem K (by simp [I₀])).of_iso
    (asIso (Y.map (homOfLE (bot_le : (0 : NNReal) ≤ u)))).symm
  have huI₀ : u ∈ I₀ := ⟨hu_pos, by
    dsimp [u]; split_ifs with hk; exacts [(min_le_left _ _).trans_lt (by norm_num), by norm_num]⟩
  have hid := (IsZero.iff_id_eq_zero _).mp (hYu.of_iso (intervalModuleObjIso K huI₀).symm)
  exact one_ne_zero (α := K) congr(($hid).hom (1 : K))

/-- The bar persistence module `K(a, b)` as an object of `TamePersistenceModule K`. -/
noncomputable def barModule (K : Type u) [Field K] (a : NNReal) (b : ENNReal) :
    TamePersistenceModule K :=
  ⟨barFunctor K a b, isTamePersistence_barFunctor K a b⟩

/-- Definitional unfolding of `CategoryTheory.barModule`. -/
lemma barModule_def (K : Type u) [Field K] (a : NNReal) (b : ENNReal) :
    barModule K a b = ⟨barFunctor K a b, isTamePersistence_barFunctor K a b⟩ := rfl

/-- Underlying functor of `barModule K a b`. -/
@[simp]
lemma barModule_obj (K : Type u) [Field K] (a : NNReal) (b : ENNReal) :
    (barModule K a b).obj = barFunctor K a b := rfl

end BarModules

end CategoryTheory
