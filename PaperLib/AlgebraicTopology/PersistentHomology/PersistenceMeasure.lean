module

public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import PaperLib.AlgebraicTopology.PersistentHomology.RankInvariant
public import PaperLib.AlgebraicTopology.PersistentHomology.SublevelStability
public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti
public import Mathlib.Basic.Real.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Persistence Measure, Rank Inclusion-Exclusion, and Homological Regular Values

This module formalizes the persistence measure on rectangles in persistent homology, its exact
rank inclusion-exclusion formula via rank-nullity, the sharp zero-measure characterization,
the long-exact-sequence homological regular-value criterion for sublevel sets, and positive and
sharpness counterexamples.

## Main declarations

- `CategoryTheory.IsQTamePersistence`, `CategoryTheory.IsPointwiseFiniteDimensional`:
  quadrant-tameness and pointwise finite-dimensionality for persistence modules, with
  `IsPointwiseFiniteDimensional.isQTamePersistence`, interval-module instances, and biproduct
  closure.
- `CategoryTheory.persistenceDyingSubmodule`, `CategoryTheory.persistenceQuotient`,
  `CategoryTheory.persistenceMeasure`: the submodule of elements born by `s` and dying by `u`,
  the persistence quotient module on `[a, b] × [c, d]`, and its finite dimension
  `persistenceMeasure`.
- `CategoryTheory.persistenceMeasure_add_persistentBetti`,
  `CategoryTheory.cast_persistenceMeasure_eq`,
  `CategoryTheory.IsQTamePersistence.cast_persistenceMeasure_eq`: exact inclusion-exclusion
  formulas relating `persistenceMeasure` to the four corner `persistentBetti` numbers.
- `CategoryTheory.persistenceMeasure_eq_zero_iff`,
  `CategoryTheory.persistenceMeasure_eq_zero_of_injective`,
  `CategoryTheory.persistenceMeasure_eq_zero_of_surjective`: sharp necessary and sufficient
  zero-measure criterion together with its injective and surjective sufficient conditions.
- `CategoryTheory.persistentBetti_intervalModule`,
  `CategoryTheory.persistenceMeasure_intervalModule`, `CategoryTheory.persistenceMeasure_biprod`:
  exact evaluation of persistent Betti numbers and persistence measures on interval modules and
  biproducts.
- `AlgebraicTopology.forall_isIso_homologyMap_map_iff_forall_isZero`,
  `AlgebraicTopology.forall_isIso_sublevelPersistentHomology_iff_forall_isZero`,
  `AlgebraicTopology.persistenceMeasure_sublevel_eq_zero_of_isZero_left`,
  `AlgebraicTopology.persistenceMeasure_sublevel_eq_zero_of_isZero_right`: homological
  regular-value criterion equating isomorphisms on all singular homology degrees with vanishing
  of all relative homology groups, and induced zero-measure consequences.
- `CategoryTheory.persistenceMeasure_intervalModule_Ico_witness`,
  `CategoryTheory.doubleSharpnessModule`,
  `CategoryTheory.not_forall_persistenceMeasure_eq_zero_imp_injective_or_surjective`: positive
  unit-measure witness and sharpness counterexamples showing that vanishing persistence measure
  need not force either `v_c^d` to be injective or `v_a^b` to be surjective.
-/

public section

universe w v u

namespace CategoryTheory

open Limits PaperLib.CategoryTheory

section QTameAndPointwiseFiniteDimensional

variable {P : Type v} [Preorder P]

section Ring

variable {K : Type u} [Ring K]

/-- A persistence module `V : P ⥤ ModuleCat.{w} K` is q-tame (quadrant-tame) if for every strict
pair `s < t`, the persistent image submodule `persistentSubmodule V hst.le` is finitely
generated over `K`. -/
def IsQTamePersistence (V : P ⥤ ModuleCat.{w} K) : Prop :=
  ∀ s t : P, (hst : s < t) → Module.Finite K (persistentSubmodule V hst.le)

/-- Definitional unfolding of `CategoryTheory.IsQTamePersistence`. -/
lemma isQTamePersistence_def (V : P ⥤ ModuleCat.{w} K) :
    IsQTamePersistence V =
      ∀ s t : P, (hst : s < t) → Module.Finite K (persistentSubmodule V hst.le) := by
  unfold IsQTamePersistence; rfl

/-- Characterization of `CategoryTheory.IsQTamePersistence`. -/
lemma isQTamePersistence_iff (V : P ⥤ ModuleCat.{w} K) :
    IsQTamePersistence V ↔
      ∀ s t : P, (hst : s < t) → Module.Finite K (persistentSubmodule V hst.le) := by
  unfold IsQTamePersistence; exact Iff.rfl

/-- Range-based characterization of `CategoryTheory.IsQTamePersistence`. -/
lemma isQTamePersistence_iff_range (V : P ⥤ ModuleCat.{w} K) :
    IsQTamePersistence V ↔
      ∀ s t : P, (hst : s < t) →
        Module.Finite K (LinearMap.range (V.map (homOfLE hst.le)).hom) := by
  unfold IsQTamePersistence; exact Iff.rfl

/-- Finite generation of `persistentSubmodule V hst.le` extracted from `IsQTamePersistence V`. -/
lemma IsQTamePersistence.finite_persistentSubmodule {V : P ⥤ ModuleCat.{w} K}
    (hV : IsQTamePersistence V) {s t : P} (hst : s < t) :
    Module.Finite K (persistentSubmodule V hst.le) :=
  hV s t hst

/-- A persistence module `V : P ⥤ ModuleCat.{w} K` is pointwise finite-dimensional (finitely
generated) if every stalk `V.obj t` is finitely generated over `K`. -/
def IsPointwiseFiniteDimensional (V : P ⥤ ModuleCat.{w} K) : Prop :=
  ∀ t : P, Module.Finite K (V.obj t)

/-- Definitional unfolding of `CategoryTheory.IsPointwiseFiniteDimensional`. -/
lemma isPointwiseFiniteDimensional_def (V : P ⥤ ModuleCat.{w} K) :
    IsPointwiseFiniteDimensional V = ∀ t : P, Module.Finite K (V.obj t) := by
  unfold IsPointwiseFiniteDimensional; rfl

/-- Characterization of `CategoryTheory.IsPointwiseFiniteDimensional`. -/
lemma isPointwiseFiniteDimensional_iff (V : P ⥤ ModuleCat.{w} K) :
    IsPointwiseFiniteDimensional V ↔ ∀ t : P, Module.Finite K (V.obj t) := by
  unfold IsPointwiseFiniteDimensional; exact Iff.rfl

/-- Finite generation of the stalk `V.obj t` from `IsPointwiseFiniteDimensional V`. -/
lemma IsPointwiseFiniteDimensional.finite_obj {V : P ⥤ ModuleCat.{w} K}
    (hV : IsPointwiseFiniteDimensional V) (t : P) : Module.Finite K (V.obj t) :=
  hV t

private lemma biprod_nat_apply' {M N : P ⥤ ModuleCat.{w} K} (η : M ⟶ N) {s t : P}
    (h : s ≤ t) (x : M.obj s) :
    (η.app t).hom ((M.map (homOfLE h)).hom x) = (N.map (homOfLE h)).hom ((η.app s).hom x) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun m : M.obj s ⟶ N.obj t ↦ m.hom x) (η.naturality (homOfLE h))

private lemma biprod_comp_id_apply' {M N : P ⥤ ModuleCat.{w} K} (α : M ⟶ N) (β : N ⟶ M)
    (hid : α ≫ β = 𝟙 M) (t : P) (x : M.obj t) : (β.app t).hom ((α.app t).hom x) = x := by
  simpa only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply] using
    congrArg (fun η : M ⟶ M ↦ (η.app t).hom x) hid

private lemma biprod_comp_zero_apply' {M N L : P ⥤ ModuleCat.{w} K} (α : M ⟶ N) (β : N ⟶ L)
    (h0 : α ≫ β = 0) (t : P) (x : M.obj t) : (β.app t).hom ((α.app t).hom x) = 0 := by
  simpa only [NatTrans.comp_app, NatTrans.app_zero, ModuleCat.hom_comp, ModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.zero_apply] using
    congrArg (fun η : M ⟶ L ↦ (η.app t).hom x) h0

private noncomputable def biprodObjLinearEquiv (M N : P ⥤ ModuleCat.{w} K) (t : P) :
    ((M ⊞ N).obj t) ≃ₗ[K] M.obj t × N.obj t where
  toFun y :=
    (((biprod.fst : M ⊞ N ⟶ M).app t).hom y, ((biprod.snd : M ⊞ N ⟶ N).app t).hom y)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun z :=
    ((biprod.inl : M ⟶ M ⊞ N).app t).hom z.1 + ((biprod.inr : N ⟶ M ⊞ N).app t).hom z.2
  left_inv y := by
    simpa only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using
      congrArg (fun η : M ⊞ N ⟶ M ⊞ N ↦ (η.app t).hom y) (biprod.total (X := M) (Y := N))
  right_inv z := by
    ext
    · change ((biprod.fst : M ⊞ N ⟶ M).app t).hom
        (((biprod.inl : M ⟶ M ⊞ N).app t).hom z.1 +
          ((biprod.inr : N ⟶ M ⊞ N).app t).hom z.2) = z.1
      rw [map_add, biprod_comp_id_apply' biprod.inl biprod.fst biprod.inl_fst t z.1,
        biprod_comp_zero_apply' biprod.inr biprod.fst biprod.inr_fst t z.2, add_zero]
    · change ((biprod.snd : M ⊞ N ⟶ N).app t).hom
        (((biprod.inl : M ⟶ M ⊞ N).app t).hom z.1 +
          ((biprod.inr : N ⟶ M ⊞ N).app t).hom z.2) = z.2
      rw [map_add, biprod_comp_zero_apply' biprod.inl biprod.snd biprod.inl_snd t z.1,
        biprod_comp_id_apply' biprod.inr biprod.snd biprod.inr_snd t z.2, zero_add]

private noncomputable def biprodPersistentSubmoduleEquiv (M N : P ⥤ ModuleCat.{w} K)
    {s t : P} (hst : s ≤ t) :
    persistentSubmodule (M ⊞ N) hst ≃ₗ[K]
      persistentSubmodule M hst × persistentSubmodule N hst where
  toFun y :=
    (⟨((biprod.fst : M ⊞ N ⟶ M).app t).hom y.1, by
        rcases (mem_persistentSubmodule_iff).mp y.2 with ⟨x, hx⟩
        exact (mem_persistentSubmodule_iff).mpr
          ⟨((biprod.fst : M ⊞ N ⟶ M).app s).hom x,
            (biprod_nat_apply' biprod.fst hst x).symm.trans (congrArg _ hx)⟩⟩,
     ⟨((biprod.snd : M ⊞ N ⟶ N).app t).hom y.1, by
        rcases (mem_persistentSubmodule_iff).mp y.2 with ⟨x, hx⟩
        exact (mem_persistentSubmodule_iff).mpr
          ⟨((biprod.snd : M ⊞ N ⟶ N).app s).hom x,
            (biprod_nat_apply' biprod.snd hst x).symm.trans (congrArg _ hx)⟩⟩)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun z :=
    ⟨((biprod.inl : M ⟶ M ⊞ N).app t).hom z.1.1 + ((biprod.inr : N ⟶ M ⊞ N).app t).hom z.2.1, by
      rcases (mem_persistentSubmodule_iff).mp z.1.2 with ⟨x₁, hx₁⟩
      rcases (mem_persistentSubmodule_iff).mp z.2.2 with ⟨x₂, hx₂⟩
      refine (mem_persistentSubmodule_iff).mpr
        ⟨((biprod.inl : M ⟶ M ⊞ N).app s).hom x₁ + ((biprod.inr : N ⟶ M ⊞ N).app s).hom x₂, ?_⟩
      rw [map_add, ← biprod_nat_apply' biprod.inl hst x₁,
        ← biprod_nat_apply' biprod.inr hst x₂, hx₁, hx₂]⟩
  left_inv y := Subtype.ext <| by
    simpa only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using
      congrArg (fun η : M ⊞ N ⟶ M ⊞ N ↦ (η.app t).hom y.1) (biprod.total (X := M) (Y := N))
  right_inv z := by
    ext
    · change ((biprod.fst : M ⊞ N ⟶ M).app t).hom
        (((biprod.inl : M ⟶ M ⊞ N).app t).hom z.1.1 +
          ((biprod.inr : N ⟶ M ⊞ N).app t).hom z.2.1) = z.1.1
      rw [map_add, biprod_comp_id_apply' biprod.inl biprod.fst biprod.inl_fst t z.1.1,
        biprod_comp_zero_apply' biprod.inr biprod.fst biprod.inr_fst t z.2.1, add_zero]
    · change ((biprod.snd : M ⊞ N ⟶ N).app t).hom
        (((biprod.inl : M ⟶ M ⊞ N).app t).hom z.1.1 +
          ((biprod.inr : N ⟶ M ⊞ N).app t).hom z.2.1) = z.2.1
      rw [map_add, biprod_comp_zero_apply' biprod.inl biprod.snd biprod.inl_snd t z.1.1,
        biprod_comp_id_apply' biprod.inr biprod.snd biprod.inr_snd t z.2.1, zero_add]

/-- Biproducts preserve pointwise finite generation of persistence modules. -/
theorem IsPointwiseFiniteDimensional.biprod {M N : P ⥤ ModuleCat.{w} K}
    (hM : IsPointwiseFiniteDimensional M) (hN : IsPointwiseFiniteDimensional N) :
    IsPointwiseFiniteDimensional (M ⊞ N) := by
  intro t
  have : Module.Finite K (M.obj t) := hM t
  have : Module.Finite K (N.obj t) := hN t
  exact Module.Finite.equiv (biprodObjLinearEquiv M N t).symm

/-- Biproducts preserve q-tameness of persistence modules. -/
theorem IsQTamePersistence.biprod {M N : P ⥤ ModuleCat.{w} K}
    (hM : IsQTamePersistence M) (hN : IsQTamePersistence N) :
    IsQTamePersistence (M ⊞ N) := by
  intro s t hst
  have : Module.Finite K (persistentSubmodule M hst.le) := hM s t hst
  have : Module.Finite K (persistentSubmodule N hst.le) := hN s t hst
  exact Module.Finite.equiv (biprodPersistentSubmoduleEquiv M N hst.le).symm

/-- Natural isomorphism preserves pointwise finite generation of persistence modules. -/
theorem IsPointwiseFiniteDimensional.of_iso {M N : P ⥤ ModuleCat.{w} K}
    (e : M ≅ N) (hM : IsPointwiseFiniteDimensional M) : IsPointwiseFiniteDimensional N := by
  intro t
  have : Module.Finite K (M.obj t) := hM t
  exact Module.Finite.equiv (e.app t).toLinearEquiv

private noncomputable def isoPersistentSubmoduleEquiv {M N : P ⥤ ModuleCat.{w} K}
    (e : M ≅ N) {s t : P} (hst : s ≤ t) :
    persistentSubmodule M hst ≃ₗ[K] persistentSubmodule N hst := by
  have hnat : (e.hom.app t).hom.comp (M.map (homOfLE hst)).hom =
      (N.map (homOfLE hst)).hom.comp (e.hom.app s).hom := by
    simpa only [ModuleCat.hom_comp] using
      congrArg ModuleCat.Hom.hom (e.hom.naturality (homOfLE hst))
  have hmap :
      (persistentSubmodule M hst).map ((e.app t).toLinearEquiv : M.obj t →ₗ[K] N.obj t) =
        persistentSubmodule N hst := by
    change (LinearMap.range (M.map (homOfLE hst)).hom).map (e.hom.app t).hom =
      LinearMap.range (N.map (homOfLE hst)).hom
    rw [← LinearMap.range_comp, hnat, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr (e.app s).toLinearEquiv.surjective
  exact ((e.app t).toLinearEquiv.submoduleMap (persistentSubmodule M hst)).trans
    (LinearEquiv.ofEq _ _ hmap)

/-- Natural isomorphism preserves q-tameness of persistence modules. -/
theorem IsQTamePersistence.of_iso {M N : P ⥤ ModuleCat.{w} K}
    (e : M ≅ N) (hM : IsQTamePersistence M) : IsQTamePersistence N := by
  intro s t hst
  have : Module.Finite K (persistentSubmodule M hst.le) := hM s t hst
  exact Module.Finite.equiv (isoPersistentSubmoduleEquiv e hst.le)

/-- Natural isomorphism preserves `persistentBetti` over any ring `K`. -/
theorem persistentBetti_congr_iso {M N : P ⥤ ModuleCat.{w} K} (e : M ≅ N) {a b : P}
    (hab : a ≤ b) : persistentBetti M hab = persistentBetti N hab := by
  rw [persistentBetti_def, persistentBetti_def]
  exact (isoPersistentSubmoduleEquiv e hab).finrank_eq

end Ring

section IntervalQTame

/-- Every interval persistence module `intervalModule K I` is pointwise finitely generated. -/
theorem isPointwiseFiniteDimensional_intervalModule (K : Type u) [Ring K]
    (I : Set P) [I.OrdConnected] :
    IsPointwiseFiniteDimensional (intervalModule K I) :=
  fun _ ↦ inferInstance

/-- Every interval persistence module over a division ring is q-tame. -/
theorem isQTamePersistence_intervalModule (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] : IsQTamePersistence (intervalModule K I) := by
  intro _ t _
  have : FiniteDimensional K ((intervalModule K I).obj t) := inferInstance
  infer_instance

end IntervalQTame

section DivisionRing

variable {K : Type u} [DivisionRing K]

/-- Division-ring characterization of `CategoryTheory.IsQTamePersistence`. -/
lemma isQTamePersistence_iff_finiteDimensional (V : P ⥤ ModuleCat.{w} K) :
    IsQTamePersistence V ↔
      ∀ s t : P, (hst : s < t) → FiniteDimensional K (persistentSubmodule V hst.le) := by
  unfold IsQTamePersistence; exact Iff.rfl

/-- Finite-dimensionality of `persistentSubmodule V hst.le` from `IsQTamePersistence V`. -/
lemma IsQTamePersistence.finiteDimensional_persistentSubmodule {V : P ⥤ ModuleCat.{w} K}
    (hV : IsQTamePersistence V) {s t : P} (hst : s < t) :
    FiniteDimensional K (persistentSubmodule V hst.le) :=
  hV s t hst

/-- Division-ring characterization of `CategoryTheory.IsPointwiseFiniteDimensional`. -/
lemma isPointwiseFiniteDimensional_iff_finiteDimensional (V : P ⥤ ModuleCat.{w} K) :
    IsPointwiseFiniteDimensional V ↔ ∀ t : P, FiniteDimensional K (V.obj t) := by
  unfold IsPointwiseFiniteDimensional; exact Iff.rfl

/-- Finite-dimensionality of `V.obj t` from `IsPointwiseFiniteDimensional V`. -/
lemma IsPointwiseFiniteDimensional.finiteDimensional_obj {V : P ⥤ ModuleCat.{w} K}
    (hV : IsPointwiseFiniteDimensional V) (t : P) : FiniteDimensional K (V.obj t) :=
  hV t

/-- Every pointwise finite-dimensional persistence module over a division ring is q-tame. -/
theorem IsPointwiseFiniteDimensional.isQTamePersistence {V : P ⥤ ModuleCat.{w} K}
    (hV : IsPointwiseFiniteDimensional V) : IsQTamePersistence V := by
  intro _ t _
  have : FiniteDimensional K (V.obj t) := hV t
  infer_instance

end DivisionRing

end QTameAndPointwiseFiniteDimensional

section PersistenceMeasureDefs

variable {P : Type v} [Preorder P] {R : Type u} [Ring R]

/-- The submodule of `V.obj t` consisting of elements already born at `s ≤ t` that vanish by
`u ≥ t`, namely `persistentSubmodule V hst ⊓ LinearMap.ker (V.map (homOfLE htu)).hom`. -/
def persistenceDyingSubmodule (V : P ⥤ ModuleCat.{w} R) {s t u : P}
    (hst : s ≤ t) (htu : t ≤ u) : Submodule R (V.obj t) :=
  persistentSubmodule V hst ⊓ LinearMap.ker (V.map (homOfLE htu)).hom

/-- Definitional unfolding of `CategoryTheory.persistenceDyingSubmodule`. -/
lemma persistenceDyingSubmodule_def (V : P ⥤ ModuleCat.{w} R) {s t u : P}
    (hst : s ≤ t) (htu : t ≤ u) :
    persistenceDyingSubmodule V hst htu =
      persistentSubmodule V hst ⊓ LinearMap.ker (V.map (homOfLE htu)).hom := by
  unfold persistenceDyingSubmodule; rfl

/-- Membership characterization for `CategoryTheory.persistenceDyingSubmodule`. -/
@[simp, grind =]
lemma mem_persistenceDyingSubmodule_iff {V : P ⥤ ModuleCat.{w} R} {s t u : P}
    {hst : s ≤ t} {htu : t ≤ u} {y : V.obj t} :
    y ∈ persistenceDyingSubmodule V hst htu ↔
      y ∈ persistentSubmodule V hst ∧ (V.map (homOfLE htu)).hom y = 0 := by
  rw [persistenceDyingSubmodule_def, Submodule.mem_inf, LinearMap.mem_ker]

/-- Birth-parameter monotonicity of `CategoryTheory.persistenceDyingSubmodule`. -/
theorem persistenceDyingSubmodule_mono_left (V : P ⥤ ModuleCat.{w} R) {s' s t u : P}
    (hs's : s' ≤ s) (hst : s ≤ t) (htu : t ≤ u) :
    persistenceDyingSubmodule V (hs's.trans hst) htu ≤ persistenceDyingSubmodule V hst htu := by
  rw [persistenceDyingSubmodule_def, persistenceDyingSubmodule_def]
  exact inf_le_inf_right _ (persistentSubmodule_mono_left V hs's hst)

/-- Inclusion of `persistenceDyingSubmodule V hst htu` into `persistentSubmodule V hst`. -/
theorem persistenceDyingSubmodule_le_persistentSubmodule (V : P ⥤ ModuleCat.{w} R) {s t u : P}
    (hst : s ≤ t) (htu : t ≤ u) :
    persistenceDyingSubmodule V hst htu ≤ persistentSubmodule V hst := by
  rw [persistenceDyingSubmodule_def]
  exact inf_le_left

/-- Inclusion of `persistenceDyingSubmodule V hst htu` into `ker (V(t ≤ u))`. -/
theorem persistenceDyingSubmodule_le_ker (V : P ⥤ ModuleCat.{w} R) {s t u : P}
    (hst : s ≤ t) (htu : t ≤ u) :
    persistenceDyingSubmodule V hst htu ≤ LinearMap.ker (V.map (homOfLE htu)).hom := by
  rw [persistenceDyingSubmodule_def]
  exact inf_le_right

/-- When `V(t ≤ u)` is injective, `persistenceDyingSubmodule V hst htu` collapses to `⊥`. -/
theorem persistenceDyingSubmodule_eq_bot_of_injective (V : P ⥤ ModuleCat.{w} R) {s t u : P}
    (hst : s ≤ t) (htu : t ≤ u) (hinj : Function.Injective (V.map (homOfLE htu)).hom) :
    persistenceDyingSubmodule V hst htu = ⊥ := by
  rw [persistenceDyingSubmodule_def, LinearMap.ker_eq_bot.mpr hinj, inf_bot_eq]

/-- When `V(a ≤ b)` is surjective, `persistenceDyingSubmodule` agrees at `a` and `b`. -/
theorem persistenceDyingSubmodule_eq_of_surjective (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hsurj : Function.Surjective (V.map (homOfLE hab)).hom) :
    persistenceDyingSubmodule V (hab.trans hbc) hcd = persistenceDyingSubmodule V hbc hcd := by
  apply le_antisymm (persistenceDyingSubmodule_mono_left V hab hbc hcd)
  intro y hy
  rw [mem_persistenceDyingSubmodule_iff] at hy ⊢
  rcases hy with ⟨⟨x, rfl⟩, hy0⟩
  rcases hsurj x with ⟨x₀, rfl⟩
  have hmor : homOfLE (hab.trans hbc) = homOfLE hab ≫ homOfLE hbc := Subsingleton.elim _ _
  refine ⟨⟨x₀, ?_⟩, hy0⟩
  rw [hmor, V.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- The persistence quotient module on a rectangle `[a, b] × [c, d]` with `a ≤ b ≤ c ≤ d`:
features born in `(a, b]` and dying in `(c, d]`, presented as `(im v_b^c ∩ ker v_c^d) /
(im v_a^c ∩ ker v_c^d)`. -/
abbrev persistenceQuotient (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : Type w :=
  ↥(persistenceDyingSubmodule V hbc hcd) ⧸
    (persistenceDyingSubmodule V (hab.trans hbc) hcd).comap
      (persistenceDyingSubmodule V hbc hcd).subtype

/-- Definitional unfolding of `CategoryTheory.persistenceQuotient`. -/
lemma persistenceQuotient_def (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceQuotient V hab hbc hcd =
      (↥(persistenceDyingSubmodule V hbc hcd) ⧸
        (persistenceDyingSubmodule V (hab.trans hbc) hcd).comap
          (persistenceDyingSubmodule V hbc hcd).subtype) :=
  rfl

/-- Triviality of `persistenceQuotient` is equivalent to `im v_b^c ∩ ker v_c^d ≤ im v_a^c`. -/
theorem subsingleton_persistenceQuotient_iff (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Subsingleton (persistenceQuotient V hab hbc hcd) ↔
      persistenceDyingSubmodule V hbc hcd ≤ persistentSubmodule V (hab.trans hbc) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  constructor
  · intro h y hy
    have hy' := h (x := ⟨y, hy⟩) (by trivial)
    exact ((mem_persistenceDyingSubmodule_iff).mp ((Submodule.mem_comap).mp hy')).1
  · intro h y _
    exact (mem_persistenceDyingSubmodule_iff).mpr
      ⟨h y.2, (persistenceDyingSubmodule_le_ker V hbc hcd) y.2⟩

/-- The persistence measure `μ([a, b] × [c, d])` of a persistence module `V` on a rectangle
`a ≤ b ≤ c ≤ d`, defined as the `R`-module finite rank of `persistenceQuotient V hab hbc hcd`. -/
noncomputable def persistenceMeasure (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : ℕ :=
  Module.finrank R (persistenceQuotient V hab hbc hcd)

/-- Definitional unfolding of `CategoryTheory.persistenceMeasure`. -/
lemma persistenceMeasure_def (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceMeasure V hab hbc hcd = Module.finrank R (persistenceQuotient V hab hbc hcd) := by
  unfold persistenceMeasure; rfl

/-- Explicit submodule-intersection quotient presentation of `persistenceMeasure`. -/
lemma persistenceMeasure_eq_finrank_quotient (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceMeasure V hab hbc hcd =
      Module.finrank R
        (↥(persistentSubmodule V hbc ⊓ LinearMap.ker (V.map (homOfLE hcd)).hom) ⧸
          (persistentSubmodule V (hab.trans hbc) ⊓ LinearMap.ker (V.map (homOfLE hcd)).hom).comap
            (persistentSubmodule V hbc ⊓ LinearMap.ker (V.map (homOfLE hcd)).hom).subtype) := by
  unfold persistenceMeasure persistenceQuotient persistenceDyingSubmodule; rfl

private lemma iso_map_persistenceDyingSubmodule {M N : P ⥤ ModuleCat.{w} R}
    (e : M ≅ N) {s t u : P} (hst : s ≤ t) (htu : t ≤ u) :
    (persistenceDyingSubmodule M hst htu).map
      ((e.app t).toLinearEquiv : M.obj t →ₗ[R] N.obj t) =
      persistenceDyingSubmodule N hst htu := by
  ext z
  rw [Submodule.mem_map, mem_persistenceDyingSubmodule_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_persistenceDyingSubmodule_iff, mem_persistentSubmodule_iff] at hy
    rcases hy with ⟨⟨x, rfl⟩, hy0⟩
    refine ⟨(mem_persistentSubmodule_iff).mpr
      ⟨(e.hom.app s).hom x, (biprod_nat_apply' e.hom hst x).symm⟩, ?_⟩
    change (N.map (homOfLE htu)).hom ((e.hom.app t).hom ((M.map (homOfLE hst)).hom x)) = 0
    rw [← biprod_nat_apply' e.hom htu, hy0, map_zero]
  · rintro ⟨hz1, hz0⟩
    refine ⟨(e.inv.app t).hom z, (mem_persistenceDyingSubmodule_iff).mpr ⟨?_, ?_⟩, ?_⟩
    · rcases (mem_persistentSubmodule_iff).mp hz1 with ⟨x, hx⟩
      refine (mem_persistentSubmodule_iff).mpr ⟨(e.inv.app s).hom x, ?_⟩
      rw [← biprod_nat_apply' e.inv hst, hx]
    · rw [← biprod_nat_apply' e.inv htu, hz0, map_zero]
    · exact biprod_comp_id_apply' e.inv e.hom e.inv_hom_id t z

private noncomputable def isoPersistenceDyingSubmoduleEquiv {M N : P ⥤ ModuleCat.{w} R}
    (e : M ≅ N) {s t u : P} (hst : s ≤ t) (htu : t ≤ u) :
    persistenceDyingSubmodule M hst htu ≃ₗ[R] persistenceDyingSubmodule N hst htu :=
  ((e.app t).toLinearEquiv.submoduleMap (persistenceDyingSubmodule M hst htu)).trans
    (LinearEquiv.ofEq _ _ (iso_map_persistenceDyingSubmodule e hst htu))

private noncomputable def isoPersistenceQuotientEquiv {M N : P ⥤ ModuleCat.{w} R}
    (e : M ≅ N) {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceQuotient M hab hbc hcd ≃ₗ[R] persistenceQuotient N hab hbc hcd := by
  let f := isoPersistenceDyingSubmoduleEquiv e hbc hcd
  refine Submodule.Quotient.equiv _ _ f ?_
  ext ⟨y, hy⟩
  rw [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨⟨x, hx⟩, hxA, hxy⟩
    have hmem : (e.hom.app c).hom x ∈ persistenceDyingSubmodule N (hab.trans hbc) hcd := by
      rw [← iso_map_persistenceDyingSubmodule e (hab.trans hbc) hcd]
      exact Submodule.mem_map.mpr ⟨x, hxA, rfl⟩
    have hval : y = (e.hom.app c).hom x := (congrArg Subtype.val hxy).symm
    change y ∈ persistenceDyingSubmodule N (hab.trans hbc) hcd
    rw [hval]
    exact hmem
  · intro hyN
    have hinv : (e.inv.app c).hom y ∈ persistenceDyingSubmodule M (hab.trans hbc) hcd := by
      rw [← iso_map_persistenceDyingSubmodule e.symm (hab.trans hbc) hcd]
      exact Submodule.mem_map.mpr ⟨y, hyN, rfl⟩
    refine ⟨f.symm ⟨y, hy⟩, hinv, ?_⟩
    exact f.apply_symm_apply ⟨y, hy⟩

/-- Natural isomorphism preserves `persistenceMeasure` over any ring `R`. -/
theorem persistenceMeasure_congr_iso {M N : P ⥤ ModuleCat.{w} R} (e : M ≅ N) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceMeasure M hab hbc hcd = persistenceMeasure N hab hbc hcd := by
  rw [persistenceMeasure_def, persistenceMeasure_def]
  exact (isoPersistenceQuotientEquiv e hab hbc hcd).finrank_eq

section Nontrivial

variable [Nontrivial R]

/-- If `persistenceQuotient V hab hbc hcd` is subsingleton over a nontrivial ring `R`, its
persistence measure vanishes. -/
theorem persistenceMeasure_eq_zero_of_subsingleton (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hsub : Subsingleton (persistenceQuotient V hab hbc hcd)) :
    persistenceMeasure V hab hbc hcd = 0 := by
  rw [persistenceMeasure_def]
  exact Module.finrank_zero_of_subsingleton

/-- If `persistenceDyingSubmodule V hbc hcd ≤ persistentSubmodule V (hab.trans hbc)` over a
nontrivial ring `R`, then `persistenceMeasure V hab hbc hcd = 0`. -/
theorem persistenceMeasure_eq_zero_of_le (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hle : persistenceDyingSubmodule V hbc hcd ≤ persistentSubmodule V (hab.trans hbc)) :
    persistenceMeasure V hab hbc hcd = 0 :=
  persistenceMeasure_eq_zero_of_subsingleton V hab hbc hcd
    ((subsingleton_persistenceQuotient_iff V hab hbc hcd).mpr hle)

/-- Sufficient zero-measure condition: over a nontrivial ring `R`, if `V(c ≤ d)` is injective,
then `persistenceMeasure` on `[a, b] × [c, d]` vanishes. -/
theorem persistenceMeasure_eq_zero_of_injective (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hinj : Function.Injective (V.map (homOfLE hcd)).hom) :
    persistenceMeasure V hab hbc hcd = 0 := by
  refine persistenceMeasure_eq_zero_of_le V hab hbc hcd ?_
  rw [persistenceDyingSubmodule_eq_bot_of_injective V hbc hcd hinj]
  exact bot_le

/-- Sufficient zero-measure condition: over a nontrivial ring `R`, if `V(a ≤ b)` is surjective,
then `persistenceMeasure` on `[a, b] × [c, d]` vanishes. -/
theorem persistenceMeasure_eq_zero_of_surjective (V : P ⥤ ModuleCat.{w} R) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hsurj : Function.Surjective (V.map (homOfLE hab)).hom) :
    persistenceMeasure V hab hbc hcd = 0 := by
  refine persistenceMeasure_eq_zero_of_le V hab hbc hcd ?_
  rw [← persistenceDyingSubmodule_eq_of_surjective V hab hbc hcd hsurj]
  exact persistenceDyingSubmodule_le_persistentSubmodule V (hab.trans hbc) hcd

/-- Combined sufficient condition over a nontrivial ring `R`: injectivity of `V(c ≤ d)` or
surjectivity of `V(a ≤ b)` forces `persistenceMeasure V hab hbc hcd = 0`. -/
theorem persistenceMeasure_eq_zero_of_injective_or_surjective (V : P ⥤ ModuleCat.{w} R)
    {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h : Function.Injective (V.map (homOfLE hcd)).hom ∨
      Function.Surjective (V.map (homOfLE hab)).hom) :
    persistenceMeasure V hab hbc hcd = 0 :=
  h.elim (persistenceMeasure_eq_zero_of_injective V hab hbc hcd)
    (persistenceMeasure_eq_zero_of_surjective V hab hbc hcd)

end Nontrivial

end PersistenceMeasureDefs

section InclusionExclusionAndZeroCriterion

variable {P : Type v} [Preorder P] {K : Type u} [DivisionRing K]

private noncomputable def kerDomRestrictEquivDying (V : P ⥤ ModuleCat.{w} K) {s t u : P}
    (hst : s ≤ t) (htu : t ≤ u) :
    LinearMap.ker ((V.map (homOfLE htu)).hom.domRestrict (persistentSubmodule V hst)) ≃ₗ[K]
      persistenceDyingSubmodule V hst htu where
  toFun x := ⟨x.1.1, (mem_persistenceDyingSubmodule_iff).mpr ⟨x.1.2, x.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.1, (persistenceDyingSubmodule_le_persistentSubmodule V hst htu) y.2⟩,
    (persistenceDyingSubmodule_le_ker V hst htu) y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Rank-nullity identity relating `persistenceDyingSubmodule` to persistent Betti numbers. -/
theorem finrank_persistenceDyingSubmodule_add_persistentBetti (V : P ⥤ ModuleCat.{w} K)
    {s t u : P} (hst : s ≤ t) (htu : t ≤ u) [FiniteDimensional K (persistentSubmodule V hst)] :
    Module.finrank K (persistenceDyingSubmodule V hst htu) + persistentBetti V (hst.trans htu) =
      persistentBetti V hst := by
  let f : persistentSubmodule V hst →ₗ[K] V.obj u :=
    (V.map (homOfLE htu)).hom.domRestrict (persistentSubmodule V hst)
  have hrng : LinearMap.range f = persistentSubmodule V (hst.trans htu) := by
    rw [← map_persistentSubmodule V hst htu, LinearMap.range_domRestrict]
  have hker : Module.finrank K (LinearMap.ker f) =
      Module.finrank K (persistenceDyingSubmodule V hst htu) :=
    (kerDomRestrictEquivDying V hst htu).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrng, hker, ← persistentBetti_def, ← persistentBetti_def] at hrk
  linarith

private lemma finiteDimensional_of_le {M : Type w} [AddCommGroup M] [Module K M]
    {S₁ S₂ : Submodule K M} (hle : S₁ ≤ S₂) [FiniteDimensional K S₂] :
    FiniteDimensional K S₁ :=
  (Submodule.comapSubtypeEquivOfLe hle).finiteDimensional

/-- Quotient finrank identity relating `persistenceMeasure` to the two `persistenceDyingSubmodule`
dimensions. -/
theorem persistenceMeasure_add_finrank_persistenceDyingSubmodule (V : P ⥤ ModuleCat.{w} K)
    {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V hab hbc hcd +
        Module.finrank K (persistenceDyingSubmodule V (hab.trans hbc) hcd) =
      Module.finrank K (persistenceDyingSubmodule V hbc hcd) := by
  have : FiniteDimensional K (persistenceDyingSubmodule V hbc hcd) :=
    finiteDimensional_of_le (persistenceDyingSubmodule_le_persistentSubmodule V hbc hcd)
  let N := (persistenceDyingSubmodule V (hab.trans hbc) hcd).comap
    (persistenceDyingSubmodule V hbc hcd).subtype
  have hq := Submodule.finrank_quotient_add_finrank N
  have hsub : Module.finrank K N =
      Module.finrank K (persistenceDyingSubmodule V (hab.trans hbc) hcd) :=
    (Submodule.comapSubtypeEquivOfLe (persistenceDyingSubmodule_mono_left V hab hbc hcd)).finrank_eq
  rw [hsub] at hq
  rw [persistenceMeasure_def]
  exact hq

/-- Natural-number inclusion-exclusion identity for `persistenceMeasure` when
`persistentSubmodule V hbc` is finite-dimensional. -/
theorem persistenceMeasure_add_persistentBetti (V : P ⥤ ModuleCat.{w} K)
    {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V hab hbc hcd + persistentBetti V (hab.trans hbc) +
        persistentBetti V (hbc.trans hcd) =
      persistentBetti V hbc + persistentBetti V (hab.trans (hbc.trans hcd)) := by
  have : FiniteDimensional K (persistentSubmodule V (hab.trans hbc)) :=
    finiteDimensional_of_le (persistentSubmodule_mono_left V hab hbc)
  have h1 := finrank_persistenceDyingSubmodule_add_persistentBetti V hbc hcd
  have h2 := finrank_persistenceDyingSubmodule_add_persistentBetti V (hab.trans hbc) hcd
  have h3 := persistenceMeasure_add_finrank_persistenceDyingSubmodule V hab hbc hcd
  have hmor : (hab.trans hbc).trans hcd = hab.trans (hbc.trans hcd) := rfl
  rw [hmor] at h2
  omega

/-- Exact signed inclusion-exclusion formula for `persistenceMeasure` in `ℤ` when
`persistentSubmodule V hbc` is finite-dimensional. -/
theorem cast_persistenceMeasure_eq (V : P ⥤ ModuleCat.{w} K)
    {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    [FiniteDimensional K (persistentSubmodule V hbc)] :
    (persistenceMeasure V hab hbc hcd : ℤ) =
      (persistentBetti V hbc : ℤ) - (persistentBetti V (hab.trans hbc) : ℤ) -
        (persistentBetti V (hbc.trans hcd) : ℤ) +
        (persistentBetti V (hab.trans (hbc.trans hcd)) : ℤ) := by
  have h := persistenceMeasure_add_persistentBetti V hab hbc hcd
  omega

/-- Natural-number inclusion-exclusion identity for a q-tame persistence module whenever
`a ≤ b < c ≤ d`. -/
theorem IsQTamePersistence.persistenceMeasure_add_persistentBetti {V : P ⥤ ModuleCat.{w} K}
    (hV : IsQTamePersistence V) {a b c d : P} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    persistenceMeasure V hab hbc.le hcd + persistentBetti V (hab.trans hbc.le) +
        persistentBetti V (hbc.le.trans hcd) =
      persistentBetti V hbc.le + persistentBetti V (hab.trans (hbc.le.trans hcd)) := by
  have : FiniteDimensional K (persistentSubmodule V hbc.le) :=
    hV.finiteDimensional_persistentSubmodule hbc
  exact CategoryTheory.persistenceMeasure_add_persistentBetti V hab hbc.le hcd

/-- Signed inclusion-exclusion formula in `ℤ` for a q-tame persistence module whenever
`a ≤ b < c ≤ d`. -/
theorem IsQTamePersistence.cast_persistenceMeasure_eq {V : P ⥤ ModuleCat.{w} K}
    (hV : IsQTamePersistence V) {a b c d : P} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    (persistenceMeasure V hab hbc.le hcd : ℤ) =
      (persistentBetti V hbc.le : ℤ) - (persistentBetti V (hab.trans hbc.le) : ℤ) -
        (persistentBetti V (hbc.le.trans hcd) : ℤ) +
        (persistentBetti V (hab.trans (hbc.le.trans hcd)) : ℤ) := by
  have : FiniteDimensional K (persistentSubmodule V hbc.le) :=
    hV.finiteDimensional_persistentSubmodule hbc
  exact CategoryTheory.cast_persistenceMeasure_eq V hab hbc.le hcd

/-- Natural-number inclusion-exclusion identity for a pointwise finite-dimensional persistence
module for all `a ≤ b ≤ c ≤ d`. -/
theorem IsPointwiseFiniteDimensional.persistenceMeasure_add_persistentBetti
    {V : P ⥤ ModuleCat.{w} K} (hV : IsPointwiseFiniteDimensional V) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceMeasure V hab hbc hcd + persistentBetti V (hab.trans hbc) +
        persistentBetti V (hbc.trans hcd) =
      persistentBetti V hbc + persistentBetti V (hab.trans (hbc.trans hcd)) := by
  have : FiniteDimensional K (V.obj c) := hV.finiteDimensional_obj c
  have : FiniteDimensional K (persistentSubmodule V hbc) := inferInstance
  exact CategoryTheory.persistenceMeasure_add_persistentBetti V hab hbc hcd

/-- Signed inclusion-exclusion formula in `ℤ` for a pointwise finite-dimensional persistence
module for all `a ≤ b ≤ c ≤ d`. -/
theorem IsPointwiseFiniteDimensional.cast_persistenceMeasure_eq
    {V : P ⥤ ModuleCat.{w} K} (hV : IsPointwiseFiniteDimensional V) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (persistenceMeasure V hab hbc hcd : ℤ) =
      (persistentBetti V hbc : ℤ) - (persistentBetti V (hab.trans hbc) : ℤ) -
        (persistentBetti V (hbc.trans hcd) : ℤ) +
        (persistentBetti V (hab.trans (hbc.trans hcd)) : ℤ) := by
  have : FiniteDimensional K (V.obj c) := hV.finiteDimensional_obj c
  have : FiniteDimensional K (persistentSubmodule V hbc) := inferInstance
  exact CategoryTheory.cast_persistenceMeasure_eq V hab hbc hcd

/-- Sharp zero-measure characterization: when `persistentSubmodule V hbc` is finite-dimensional,
`persistenceMeasure V hab hbc hcd = 0` holds if and only if
`persistenceDyingSubmodule V hbc hcd ≤ persistentSubmodule V (hab.trans hbc)`. -/
theorem persistenceMeasure_eq_zero_iff (V : P ⥤ ModuleCat.{w} K) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V hab hbc hcd = 0 ↔
      persistenceDyingSubmodule V hbc hcd ≤ persistentSubmodule V (hab.trans hbc) := by
  have : FiniteDimensional K (persistenceDyingSubmodule V hbc hcd) :=
    finiteDimensional_of_le (persistenceDyingSubmodule_le_persistentSubmodule V hbc hcd)
  have : FiniteDimensional K (persistenceQuotient V hab hbc hcd) := inferInstance
  rw [persistenceMeasure_def, Module.finrank_eq_zero_iff_of_free,
    subsingleton_persistenceQuotient_iff]

/-- Expanded form of the sharp zero-measure characterization in terms of `persistentSubmodule`
and `LinearMap.ker`. -/
theorem persistenceMeasure_eq_zero_iff_inf_le (V : P ⥤ ModuleCat.{w} K) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V hab hbc hcd = 0 ↔
      persistentSubmodule V hbc ⊓ LinearMap.ker (V.map (homOfLE hcd)).hom ≤
        persistentSubmodule V (hab.trans hbc) := by
  rw [persistenceMeasure_eq_zero_iff V hab hbc hcd, persistenceDyingSubmodule_def]

/-- Sharp zero-measure characterization for q-tame persistence modules when `b < c`. -/
theorem IsQTamePersistence.persistenceMeasure_eq_zero_iff {V : P ⥤ ModuleCat.{w} K}
    (hV : IsQTamePersistence V) {a b c d : P} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    persistenceMeasure V hab hbc.le hcd = 0 ↔
      persistenceDyingSubmodule V hbc.le hcd ≤ persistentSubmodule V (hab.trans hbc.le) := by
  have : FiniteDimensional K (persistentSubmodule V hbc.le) :=
    hV.finiteDimensional_persistentSubmodule hbc
  exact CategoryTheory.persistenceMeasure_eq_zero_iff V hab hbc.le hcd

/-- Sharp zero-measure characterization for pointwise finite-dimensional persistence modules. -/
theorem IsPointwiseFiniteDimensional.persistenceMeasure_eq_zero_iff {V : P ⥤ ModuleCat.{w} K}
    (hV : IsPointwiseFiniteDimensional V) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceMeasure V hab hbc hcd = 0 ↔
      persistenceDyingSubmodule V hbc hcd ≤ persistentSubmodule V (hab.trans hbc) := by
  have : FiniteDimensional K (V.obj c) := hV.finiteDimensional_obj c
  have : FiniteDimensional K (persistentSubmodule V hbc) := inferInstance
  exact CategoryTheory.persistenceMeasure_eq_zero_iff V hab hbc hcd

/-- Left rectangle monotonicity: shrinking `[a, b]` to `[a', b']` decreases `persistenceMeasure`
whenever `persistentSubmodule V hbc` is finite-dimensional. -/
theorem persistenceMeasure_mono_left (V : P ⥤ ModuleCat.{w} K) {a a' b' b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b)
    [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V ha'b' (hb'b.trans hbc) hcd ≤ persistenceMeasure V hab hbc hcd := by
  have : FiniteDimensional K (persistentSubmodule V (hb'b.trans hbc)) :=
    finiteDimensional_of_le (persistentSubmodule_mono_left V hb'b hbc)
  have h1 := persistenceMeasure_add_finrank_persistenceDyingSubmodule V hab hbc hcd
  have h2 := persistenceMeasure_add_finrank_persistenceDyingSubmodule V ha'b' (hb'b.trans hbc) hcd
  have : FiniteDimensional K (persistenceDyingSubmodule V hbc hcd) :=
    finiteDimensional_of_le (persistenceDyingSubmodule_le_persistentSubmodule V hbc hcd)
  have : FiniteDimensional K (persistenceDyingSubmodule V (hb'b.trans hbc) hcd) :=
    finiteDimensional_of_le
      (persistenceDyingSubmodule_le_persistentSubmodule V (hb'b.trans hbc) hcd)
  have : FiniteDimensional K (persistenceDyingSubmodule V (ha'b'.trans (hb'b.trans hbc)) hcd) :=
    finiteDimensional_of_le (persistenceDyingSubmodule_mono_left V ha'b' (hb'b.trans hbc) hcd)
  have hBdim := Submodule.finrank_mono (persistenceDyingSubmodule_mono_left V hb'b hbc hcd)
  have hAdim := Submodule.finrank_mono
    (persistenceDyingSubmodule_mono_left V haa' (ha'b'.trans (hb'b.trans hbc)) hcd)
  omega

private lemma persistenceMeasure_mono_right_top (V : P ⥤ ModuleCat.{w} K) {a b c d' d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd' : c ≤ d') (hd'd : d' ≤ d)
    [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V hab hbc hcd' ≤ persistenceMeasure V hab hbc (hcd'.trans hd'd) := by
  have hB : persistenceDyingSubmodule V hbc hcd' ≤
      persistenceDyingSubmodule V hbc (hcd'.trans hd'd) := by
    intro y hy
    rw [mem_persistenceDyingSubmodule_iff] at hy ⊢
    have hmor : homOfLE (hcd'.trans hd'd) = homOfLE hcd' ≫ homOfLE hd'd := Subsingleton.elim _ _
    exact ⟨hy.1, by rw [hmor, V.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hy.2, map_zero]⟩
  let f := Submodule.inclusion hB
  have hf_mem :
      (persistenceDyingSubmodule V (hab.trans hbc) hcd').comap
          (persistenceDyingSubmodule V hbc hcd').subtype ≤
        Submodule.comap f
          ((persistenceDyingSubmodule V (hab.trans hbc) (hcd'.trans hd'd)).comap
            (persistenceDyingSubmodule V hbc (hcd'.trans hd'd)).subtype) := by
    intro x hx
    simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_persistenceDyingSubmodule_iff]
      at hx ⊢
    exact ⟨hx.1, (persistenceDyingSubmodule_le_ker V hbc (hcd'.trans hd'd)) (f x).2⟩
  let q := Submodule.mapQ _ _ f hf_mem
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    induction y using Submodule.Quotient.induction_on with | _ x =>
    change Submodule.Quotient.mk (f x) = 0 at hy
    simp only [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      mem_persistenceDyingSubmodule_iff] at hy ⊢
    exact ⟨hy.1, (persistenceDyingSubmodule_le_ker V hbc hcd') x.2⟩
  have : FiniteDimensional K (persistenceDyingSubmodule V hbc (hcd'.trans hd'd)) :=
    finiteDimensional_of_le
      (persistenceDyingSubmodule_le_persistentSubmodule V hbc (hcd'.trans hd'd))
  have : FiniteDimensional K (persistenceQuotient V hab hbc (hcd'.trans hd'd)) := inferInstance
  rw [persistenceMeasure_def, persistenceMeasure_def]
  exact LinearMap.finrank_le_finrank_of_injective hq_inj

private lemma persistenceMeasure_mono_right_bottom (V : P ⥤ ModuleCat.{w} K) {a b c c' d' : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcc' : c ≤ c') (hc'd' : c' ≤ d')
    [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V hab (hbc.trans hcc') hc'd' ≤
      persistenceMeasure V hab hbc (hcc'.trans hc'd') := by
  have hmap_mem : ∀ {s : P} (hs : s ≤ c) {y : V.obj c},
      y ∈ persistenceDyingSubmodule V hs (hcc'.trans hc'd') →
        (V.map (homOfLE hcc')).hom y ∈ persistenceDyingSubmodule V (hs.trans hcc') hc'd' := by
    intro s hs y hy
    rw [mem_persistenceDyingSubmodule_iff] at hy ⊢
    rcases (mem_persistentSubmodule_iff).mp hy.1 with ⟨x, rfl⟩
    have h1 : homOfLE (hs.trans hcc') = homOfLE hs ≫ homOfLE hcc' := Subsingleton.elim _ _
    have h2 : homOfLE (hcc'.trans hc'd') = homOfLE hcc' ≫ homOfLE hc'd' := Subsingleton.elim _ _
    refine ⟨(mem_persistentSubmodule_iff).mpr
      ⟨x, by rw [h1, V.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]⟩, ?_⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← V.map_comp, ← h2]
    exact hy.2
  let f : persistenceDyingSubmodule V hbc (hcc'.trans hc'd') →ₗ[K]
      persistenceDyingSubmodule V (hbc.trans hcc') hc'd' :=
    (V.map (homOfLE hcc')).hom.restrict (fun _ hy ↦ hmap_mem hbc hy)
  have hf_mem :
      (persistenceDyingSubmodule V (hab.trans hbc) (hcc'.trans hc'd')).comap
          (persistenceDyingSubmodule V hbc (hcc'.trans hc'd')).subtype ≤
        Submodule.comap f
          ((persistenceDyingSubmodule V (hab.trans (hbc.trans hcc')) hc'd').comap
            (persistenceDyingSubmodule V (hbc.trans hcc') hc'd').subtype) := by
    intro x hx
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
    change (V.map (homOfLE hcc')).hom x.1 ∈ _
    exact hmap_mem (hab.trans hbc) hx
  let q := Submodule.mapQ _ _ f hf_mem
  have hq_surj : Function.Surjective q := by
    intro y
    induction y using Submodule.Quotient.induction_on with | _ z =>
    rcases (mem_persistentSubmodule_iff).mp
      (persistenceDyingSubmodule_le_persistentSubmodule V _ _ z.2) with ⟨w, hw⟩
    have h1 : homOfLE (hbc.trans hcc') = homOfLE hbc ≫ homOfLE hcc' := Subsingleton.elim _ _
    have h2 : homOfLE (hcc'.trans hc'd') = homOfLE hcc' ≫ homOfLE hc'd' := Subsingleton.elim _ _
    have hval : (V.map (homOfLE hcc')).hom ((V.map (homOfLE hbc)).hom w) = z.1 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← V.map_comp, ← h1, hw]
    refine ⟨Submodule.Quotient.mk ⟨(V.map (homOfLE hbc)).hom w,
      (mem_persistenceDyingSubmodule_iff).mpr
        ⟨(mem_persistentSubmodule_iff).mpr ⟨w, rfl⟩, ?_⟩⟩, ?_⟩
    · rw [h2, V.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hval]
      exact (persistenceDyingSubmodule_le_ker V _ _ z.2)
    · exact congrArg Submodule.Quotient.mk (Subtype.ext hval)
  have : FiniteDimensional K (persistenceDyingSubmodule V hbc (hcc'.trans hc'd')) :=
    finiteDimensional_of_le
      (persistenceDyingSubmodule_le_persistentSubmodule V hbc (hcc'.trans hc'd'))
  have : FiniteDimensional K (persistenceQuotient V hab hbc (hcc'.trans hc'd')) := inferInstance
  rw [persistenceMeasure_def, persistenceMeasure_def]
  exact LinearMap.finrank_le_finrank_of_surjective hq_surj

/-- Right rectangle monotonicity: shrinking `[c, d]` to `[c', d']` decreases `persistenceMeasure`
whenever `persistentSubmodule V hbc` is finite-dimensional. -/
theorem persistenceMeasure_mono_right (V : P ⥤ ModuleCat.{w} K) {a b c c' d' d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcc' : c ≤ c') (hc'd' : c' ≤ d') (hd'd : d' ≤ d)
    [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V hab (hbc.trans hcc') hc'd' ≤ persistenceMeasure V hab hbc hcd :=
  (persistenceMeasure_mono_right_bottom V hab hbc hcc' hc'd').trans
    (persistenceMeasure_mono_right_top V hab hbc (hcc'.trans hc'd') hd'd)

/-- Rectangle monotonicity: for nested rectangles `[a', b'] × [c', d'] ⊆ [a, b] × [c, d]`,
`persistenceMeasure` is monotone whenever `persistentSubmodule V hbc` is finite-dimensional. -/
theorem persistenceMeasure_mono (V : P ⥤ ModuleCat.{w} K) {a a' b' b c c' d' d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b)
    (hcc' : c ≤ c') (hc'd' : c' ≤ d') (hd'd : d' ≤ d)
    [FiniteDimensional K (persistentSubmodule V hbc)] :
    persistenceMeasure V ha'b' (hb'b.trans (hbc.trans hcc')) hc'd' ≤
      persistenceMeasure V hab hbc hcd := by
  have : FiniteDimensional K (persistentSubmodule V (hb'b.trans hbc)) :=
    finiteDimensional_of_le (persistentSubmodule_mono_left V hb'b hbc)
  exact (persistenceMeasure_mono_right V ha'b' (hb'b.trans hbc) hcd hcc' hc'd' hd'd).trans
    (persistenceMeasure_mono_left V hab hbc hcd haa' ha'b' hb'b)

/-- Rectangle monotonicity for q-tame persistence modules when `b < c`. -/
theorem IsQTamePersistence.persistenceMeasure_mono {V : P ⥤ ModuleCat.{w} K}
    (hV : IsQTamePersistence V) {a a' b' b c c' d' d : P}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b)
    (hcc' : c ≤ c') (hc'd' : c' ≤ d') (hd'd : d' ≤ d) :
    persistenceMeasure V ha'b' (hb'b.trans (hbc.le.trans hcc')) hc'd' ≤
      persistenceMeasure V hab hbc.le hcd := by
  have : FiniteDimensional K (persistentSubmodule V hbc.le) :=
    hV.finiteDimensional_persistentSubmodule hbc
  exact CategoryTheory.persistenceMeasure_mono V hab hbc.le hcd haa' ha'b' hb'b hcc' hc'd' hd'd

/-- Rectangle monotonicity for pointwise finite-dimensional persistence modules. -/
theorem IsPointwiseFiniteDimensional.persistenceMeasure_mono {V : P ⥤ ModuleCat.{w} K}
    (hV : IsPointwiseFiniteDimensional V) {a a' b' b c c' d' d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b)
    (hcc' : c ≤ c') (hc'd' : c' ≤ d') (hd'd : d' ≤ d) :
    persistenceMeasure V ha'b' (hb'b.trans (hbc.trans hcc')) hc'd' ≤
      persistenceMeasure V hab hbc hcd := by
  have : FiniteDimensional K (V.obj c) := hV.finiteDimensional_obj c
  have : FiniteDimensional K (persistentSubmodule V hbc) := inferInstance
  exact CategoryTheory.persistenceMeasure_mono V hab hbc hcd haa' ha'b' hb'b hcc' hc'd' hd'd

end InclusionExclusionAndZeroCriterion

section BiprodAndInterval

variable {P : Type v} [Preorder P]

/-- Additivity of `persistentBetti` under finite biproducts over a division ring `K`. -/
theorem persistentBetti_biprod {K : Type u} [DivisionRing K] (M N : P ⥤ ModuleCat.{w} K)
    {a b : P} (hab : a ≤ b) [FiniteDimensional K (persistentSubmodule M hab)]
    [FiniteDimensional K (persistentSubmodule N hab)] :
    persistentBetti (M ⊞ N) hab = persistentBetti M hab + persistentBetti N hab := by
  rw [persistentBetti_def, persistentBetti_def, persistentBetti_def,
    (biprodPersistentSubmoduleEquiv M N hab).finrank_eq, Module.finrank_prod]

private lemma finiteDimensional_persistentSubmodule_trans {K : Type u} [DivisionRing K]
    (M : P ⥤ ModuleCat.{w} K) {b c d : P} (hbc : b ≤ c) (hcd : c ≤ d)
    [FiniteDimensional K (persistentSubmodule M hbc)] :
    FiniteDimensional K (persistentSubmodule M (hbc.trans hcd)) := by
  rw [← map_persistentSubmodule M hbc hcd, ← LinearMap.range_domRestrict]
  exact LinearMap.finiteDimensional_range _

/-- Additivity of `persistenceMeasure` under biproducts over a division ring `K`. -/
theorem persistenceMeasure_biprod {K : Type u} [DivisionRing K] (M N : P ⥤ ModuleCat.{w} K)
    {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    [FiniteDimensional K (persistentSubmodule M hbc)]
    [FiniteDimensional K (persistentSubmodule N hbc)] :
    persistenceMeasure (M ⊞ N) hab hbc hcd =
      persistenceMeasure M hab hbc hcd + persistenceMeasure N hab hbc hcd := by
  have : FiniteDimensional K (persistentSubmodule M (hab.trans hbc)) :=
    finiteDimensional_of_le (persistentSubmodule_mono_left M hab hbc)
  have : FiniteDimensional K (persistentSubmodule N (hab.trans hbc)) :=
    finiteDimensional_of_le (persistentSubmodule_mono_left N hab hbc)
  have : FiniteDimensional K (persistentSubmodule M (hbc.trans hcd)) :=
    finiteDimensional_persistentSubmodule_trans M hbc hcd
  have : FiniteDimensional K (persistentSubmodule N (hbc.trans hcd)) :=
    finiteDimensional_persistentSubmodule_trans N hbc hcd
  have : FiniteDimensional K (persistentSubmodule M (hab.trans (hbc.trans hcd))) :=
    finiteDimensional_persistentSubmodule_trans M (hab.trans hbc) hcd
  have : FiniteDimensional K (persistentSubmodule N (hab.trans (hbc.trans hcd))) :=
    finiteDimensional_persistentSubmodule_trans N (hab.trans hbc) hcd
  have : FiniteDimensional K (persistentSubmodule (M ⊞ N) hbc) :=
    Module.Finite.equiv (biprodPersistentSubmoduleEquiv M N hbc).symm
  have hsumMN := persistenceMeasure_add_persistentBetti (M ⊞ N) hab hbc hcd
  have hsumM := persistenceMeasure_add_persistentBetti M hab hbc hcd
  have hsumN := persistenceMeasure_add_persistentBetti N hab hbc hcd
  rw [persistentBetti_biprod M N hbc, persistentBetti_biprod M N (hab.trans hbc),
    persistentBetti_biprod M N (hbc.trans hcd),
    persistentBetti_biprod M N (hab.trans (hbc.trans hcd))] at hsumMN
  omega

/-- Evaluation of `persistentBetti` on `intervalModule K I` when both endpoints lie in `I`. -/
theorem persistentBetti_intervalModule_eq_one_of_mem (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] {a b : P} (hab : a ≤ b) (ha : a ∈ I) (hb : b ∈ I) :
    persistentBetti (intervalModule K I) hab = 1 := by
  have : FiniteDimensional K ((intervalModule K I).obj b) :=
    (isPointwiseFiniteDimensional_intervalModule K I).finiteDimensional_obj b
  have hcast := cast_persistentBetti_eq_rankInvariant_of_finiteDimensional (intervalModule K I) hab
  rw [rankInvariant_intervalModule_eq_one_of_mem K hab ha hb] at hcast
  exact_mod_cast hcast

/-- Vanishing of `persistentBetti` on `intervalModule K I` when not both endpoints lie in `I`. -/
theorem persistentBetti_intervalModule_eq_zero_of_not_and (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] {a b : P} (hab : a ≤ b) (hnot : ¬ (a ∈ I ∧ b ∈ I)) :
    persistentBetti (intervalModule K I) hab = 0 := by
  have : FiniteDimensional K ((intervalModule K I).obj b) :=
    (isPointwiseFiniteDimensional_intervalModule K I).finiteDimensional_obj b
  have hcast := cast_persistentBetti_eq_rankInvariant_of_finiteDimensional (intervalModule K I) hab
  rw [rankInvariant_intervalModule_eq_zero_of_not_and K hab hnot] at hcast
  exact_mod_cast hcast

/-- Exact evaluation of `persistentBetti` on an interval persistence module over a division
ring `K`. -/
theorem persistentBetti_intervalModule (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] {a b : P} (hab : a ≤ b) :
    persistentBetti (intervalModule K I) hab =
      @ite ℕ (a ∈ I ∧ b ∈ I) (Classical.propDecidable _) 1 0 := by
  split_ifs with h
  · exact persistentBetti_intervalModule_eq_one_of_mem K I hab h.1 h.2
  · exact persistentBetti_intervalModule_eq_zero_of_not_and K I hab h

/-- When `a ∉ I`, `b ∈ I`, `c ∈ I`, and `d ∉ I`, the persistence measure of `intervalModule K I`
on `[a, b] × [c, d]` equals `1`. -/
theorem persistenceMeasure_intervalModule_eq_one_of_mem (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha : a ∉ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∉ I) :
    persistenceMeasure (intervalModule K I) hab hbc hcd = 1 := by
  have : FiniteDimensional K ((intervalModule K I).obj c) :=
    (isPointwiseFiniteDimensional_intervalModule K I).finiteDimensional_obj c
  have hZ := cast_persistenceMeasure_eq (intervalModule K I) hab hbc hcd
  rw [persistentBetti_intervalModule_eq_one_of_mem K I hbc hb hc,
    persistentBetti_intervalModule_eq_zero_of_not_and K I (hab.trans hbc) (fun h ↦ ha h.1),
    persistentBetti_intervalModule_eq_zero_of_not_and K I (hbc.trans hcd) (fun h ↦ hd h.2),
    persistentBetti_intervalModule_eq_zero_of_not_and K I (hab.trans (hbc.trans hcd))
      (fun h ↦ ha h.1)] at hZ
  omega

/-- Whenever `¬ (a ∉ I ∧ b ∈ I ∧ c ∈ I ∧ d ∉ I)`, the persistence measure of `intervalModule K I`
on `[a, b] × [c, d]` vanishes. -/
theorem persistenceMeasure_intervalModule_eq_zero_of_not (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hnot : ¬ (a ∉ I ∧ b ∈ I ∧ c ∈ I ∧ d ∉ I)) :
    persistenceMeasure (intervalModule K I) hab hbc hcd = 0 := by
  by_cases hbc_mem : b ∈ I ∧ c ∈ I
  · by_cases ha : a ∈ I
    · refine persistenceMeasure_eq_zero_of_surjective _ hab hbc hcd ?_
      have hiso : IsIso ((intervalModule K I).map (homOfLE hab)) :=
        isIso_intervalModule_map_of_mem K (homOfLE hab) ha hbc_mem.1
      exact (@asIso _ _ _ _ _ hiso).toLinearEquiv.surjective
    · have hd : d ∈ I := by
        by_contra hd'
        exact hnot ⟨ha, hbc_mem.1, hbc_mem.2, hd'⟩
      refine persistenceMeasure_eq_zero_of_injective _ hab hbc hcd ?_
      have hiso : IsIso ((intervalModule K I).map (homOfLE hcd)) :=
        isIso_intervalModule_map_of_mem K (homOfLE hcd) hbc_mem.2 hd
      exact (@asIso _ _ _ _ _ hiso).toLinearEquiv.injective
  · refine persistenceMeasure_eq_zero_of_le _ hab hbc hcd ?_
    have hmap : (intervalModule K I).map (homOfLE hbc) = 0 := by
      by_cases hb : b ∈ I
      · have hc : c ∉ I := fun hc ↦ hbc_mem ⟨hb, hc⟩
        exact intervalModule_map_eq_zero_of_notMem_right K (homOfLE hbc) hc
      · exact intervalModule_map_eq_zero_of_notMem_left K (homOfLE hbc) hb
    have hsub : persistentSubmodule (intervalModule K I) hbc = ⊥ := by
      rw [persistentSubmodule_def, hmap, ModuleCat.hom_zero, LinearMap.range_zero]
    rw [persistenceDyingSubmodule_def, hsub, bot_inf_eq]
    exact bot_le

/-- Complete closed-form evaluation of `persistenceMeasure` on any interval persistence module
`intervalModule K I`: `1` if `a ∉ I`, `b ∈ I`, `c ∈ I`, and `d ∉ I`, and `0` otherwise. -/
theorem persistenceMeasure_intervalModule (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceMeasure (intervalModule K I) hab hbc hcd =
      @ite ℕ (a ∉ I ∧ b ∈ I ∧ c ∈ I ∧ d ∉ I) (Classical.propDecidable _) 1 0 := by
  split_ifs with h
  · exact persistenceMeasure_intervalModule_eq_one_of_mem K I hab hbc hcd
      h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact persistenceMeasure_intervalModule_eq_zero_of_not K I hab hbc hcd h

end BiprodAndInterval

end CategoryTheory

namespace AlgebraicTopology

open CategoryTheory Limits PaperLib.AlgebraicTopology

section HomologicalRegularValue

variable {C : Type u} [Category.{v} C] [Limits.HasCoproducts.{w} C] [Abelian C]

/-- If the degree-`0` inclusion map `H_0(A) ⟶ H_0(X)` of a topological pair `P = (X, A)` is an
epimorphism, then `H_0(X, A)` is a zero object. -/
theorem isZero_singularHomology_zero_of_epi (P : TopPair.{w}) (R : C)
    (hepi : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) R 0)) :
    IsZero (P.singularHomology R 0) := by
  have hπ : P.singularHomologyπ R 0 = 0 :=
    hepi.left_cancellation _ 0 ((P.homologyMap_comp_singularHomologyπ R 0).trans comp_zero.symm)
  exact IsZero.of_epi_eq_zero (P.singularHomologyπ R 0) hπ

/-- If the inclusion map `H_{n+1}(A) ⟶ H_{n+1}(X)` is an epimorphism and `H_n(A) ⟶ H_n(X)` is
a monomorphism, then the relative singular homology `H_{n+1}(X, A)` is a zero object. -/
theorem isZero_singularHomology_succ_of_epi_of_mono (P : TopPair.{w}) (R : C) (n : ℕ)
    (hepi : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) R (n + 1)))
    (hmono : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) R n)) :
    IsZero (P.singularHomology R (n + 1)) := by
  have hπ : P.singularHomologyπ R (n + 1) = 0 :=
    hepi.left_cancellation _ 0
      ((P.homologyMap_comp_singularHomologyπ R (n + 1)).trans comp_zero.symm)
  have hδ : P.singularHomologyδ R (n + 1) n = 0 :=
    hmono.right_cancellation _ 0 ((P.singularHomologyδ_comp R (n + 1) n).trans zero_comp.symm)
  exact (P.singularHomology_exact_relative R (n + 1) n).isZero_X₂ hπ hδ

/-- Homological regular-value criterion for a topological pair `P = (X, A)` in any abelian
category `C`: the inclusion induces isomorphisms `H_n(A; R) ≅ H_n(X; R)` for all `n : ℕ` if and
only if every relative homology object `H_n(X, A; R)` is zero for all `n : ℕ`. -/
theorem forall_isIso_homologyMap_map_iff_forall_isZero (P : TopPair.{w}) (R : C) :
    (∀ n : ℕ, IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) R n)) ↔
      ∀ n : ℕ, IsZero (P.singularHomology R n) := by
  constructor
  · intro hiso n
    cases n with
    | zero =>
      have := hiso 0
      exact isZero_singularHomology_zero_of_epi P R inferInstance
    | succ m =>
      have := hiso (m + 1)
      have := hiso m
      exact isZero_singularHomology_succ_of_epi_of_mono P R m inferInstance inferInstance
  · intro hzero n
    exact P.isIso_homologyMap_map_of_isZero R (hzero (n + 1)) (hzero n)

end HomologicalRegularValue

section SublevelRegularValue

variable {X : Type w} [TopologicalSpace X] {P : Type*} [Preorder P] (f : X → P)

/-- Homological regular-value criterion for sublevel sets `{x | f x ≤ p}`: the sublevel
inclusion induces isomorphisms `H_n(X^s; R) ≅ H_n(X^t; R)` for all `n : ℕ` if and only if
every relative homology group `H_n(X^t, X^s; R)` vanishes for all `n : ℕ`. -/
theorem forall_isIso_sublevelPersistentHomology_iff_forall_isZero
    (C : Type u) [Category.{v} C] [Limits.HasCoproducts.{w} C] [Abelian C] (R : C)
    {s t : P} (hst : s ≤ t) :
    (∀ n : ℕ, IsIso ((sublevelPersistentHomologyFunctor f C R n).map (homOfLE hst))) ↔
      ∀ n : ℕ, IsZero ((TauCeti.sublevelPair f hst).singularHomology R n) := by
  have heq : ∀ n : ℕ, (sublevelPersistentHomologyFunctor f C R n).map (homOfLE hst) =
      SSet.homologyMap (TopCat.toSSet.map (TauCeti.sublevelPair f hst).map) R n := fun n ↦ by
    rw [sublevelPersistentHomologyFunctor_map, TauCeti.singularHomologyFunctor_obj_map]
  simp_rw [heq]
  exact forall_isIso_homologyMap_map_iff_forall_isZero (TauCeti.sublevelPair f hst) R

/-- `ModuleCat`-valued homological regular-value criterion expressing relative vanishing via
`Subsingleton`. -/
theorem forall_isIso_sublevelPersistentHomology_moduleCat_iff_forall_subsingleton
    {R₀ : Type u} [Ring R₀] [Limits.HasCoproducts.{w} (ModuleCat.{u} R₀)]
    {s t : P} (hst : s ≤ t) :
    (∀ n : ℕ, IsIso ((sublevelPersistentHomologyFunctor f (ModuleCat.{u} R₀)
        (ModuleCat.of R₀ R₀) n).map (homOfLE hst))) ↔
      ∀ n : ℕ, Subsingleton ((TauCeti.sublevelPair f hst).singularHomology
        (C := ModuleCat.{u} R₀) (ModuleCat.of R₀ R₀) n) := by
  rw [forall_isIso_sublevelPersistentHomology_iff_forall_isZero f (ModuleCat.{u} R₀)
    (ModuleCat.of R₀ R₀) hst]
  simp_rw [ModuleCat.isZero_iff_subsingleton]

/-- If the relative sublevel homology vanishes in degrees `n` and `n + 1` on `[a, b]` over a
nontrivial ring `R₀`, then the degree-`n` sublevel persistence measure vanishes on
`[a, b] × [c, d]`. -/
theorem persistenceMeasure_sublevel_eq_zero_of_isZero_left {R₀ : Type u} [Ring R₀] [Nontrivial R₀]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R₀)] (n : ℕ) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : IsZero ((TauCeti.sublevelPair f hab).singularHomology (ModuleCat.of R₀ R₀) (n + 1)))
    (h0 : IsZero ((TauCeti.sublevelPair f hab).singularHomology (ModuleCat.of R₀ R₀) n)) :
    CategoryTheory.persistenceMeasure
      (sublevelPersistentHomologyFunctor f (ModuleCat.{u} R₀) (ModuleCat.of R₀ R₀) n)
      hab hbc hcd = 0 := by
  refine CategoryTheory.persistenceMeasure_eq_zero_of_surjective _ hab hbc hcd ?_
  have hiso : IsIso ((sublevelPersistentHomologyFunctor f (ModuleCat.{u} R₀)
      (ModuleCat.of R₀ R₀) n).map (homOfLE hab)) := by
    rw [sublevelPersistentHomologyFunctor_map, TauCeti.singularHomologyFunctor_obj_map]
    exact (TauCeti.sublevelPair f hab).isIso_homologyMap_map_of_isZero (ModuleCat.of R₀ R₀) h1 h0
  exact (@asIso _ _ _ _ _ hiso).toLinearEquiv.surjective

/-- If the relative sublevel homology vanishes in degrees `n` and `n + 1` on `[c, d]` over a
nontrivial ring `R₀`, then the degree-`n` sublevel persistence measure vanishes on
`[a, b] × [c, d]`. -/
theorem persistenceMeasure_sublevel_eq_zero_of_isZero_right {R₀ : Type u} [Ring R₀] [Nontrivial R₀]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R₀)] (n : ℕ) {a b c d : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : IsZero ((TauCeti.sublevelPair f hcd).singularHomology (ModuleCat.of R₀ R₀) (n + 1)))
    (h0 : IsZero ((TauCeti.sublevelPair f hcd).singularHomology (ModuleCat.of R₀ R₀) n)) :
    CategoryTheory.persistenceMeasure
      (sublevelPersistentHomologyFunctor f (ModuleCat.{u} R₀) (ModuleCat.of R₀ R₀) n)
      hab hbc hcd = 0 := by
  refine CategoryTheory.persistenceMeasure_eq_zero_of_injective _ hab hbc hcd ?_
  have hiso : IsIso ((sublevelPersistentHomologyFunctor f (ModuleCat.{u} R₀)
      (ModuleCat.of R₀ R₀) n).map (homOfLE hcd)) := by
    rw [sublevelPersistentHomologyFunctor_map, TauCeti.singularHomologyFunctor_obj_map]
    exact (TauCeti.sublevelPair f hcd).isIso_homologyMap_map_of_isZero (ModuleCat.of R₀ R₀) h1 h0
  exact (@asIso _ _ _ _ _ hiso).toLinearEquiv.injective

end SublevelRegularValue

end AlgebraicTopology

namespace CategoryTheory

open Limits PaperLib.CategoryTheory

section WitnessesAndSharpness

/-- Positive witness: `intervalModule K (Set.Ico 1 4)` has persistence measure `1` on the
rectangle `[0, 2] × [3, 5]`. -/
theorem persistenceMeasure_intervalModule_Ico_witness (K : Type u) [DivisionRing K] :
    persistenceMeasure (intervalModule K (Set.Ico (1 : ℝ) 4))
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 5) = 1 :=
  persistenceMeasure_intervalModule_eq_one_of_mem K (Set.Ico (1 : ℝ) 4) _ _ _
    (by simp only [Set.mem_Ico]; norm_num) (by simp only [Set.mem_Ico]; norm_num)
    (by simp only [Set.mem_Ico]; norm_num) (by simp only [Set.mem_Ico]; norm_num)

/-- Non-vacuity witness: there exists a q-tame persistence module on `ℝ` and a strict rectangle
`a < b < c < d` with strictly positive persistence measure. -/
theorem exists_qTame_persistenceMeasure_pos (K : Type u) [DivisionRing K] :
    ∃ (V : ℝ ⥤ ModuleCat.{u} K) (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d),
      a < b ∧ b < c ∧ c < d ∧ IsQTamePersistence V ∧ 0 < persistenceMeasure V hab hbc hcd := by
  refine ⟨intervalModule K (Set.Ico (1 : ℝ) 4), 0, 2, 3, 5,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isQTamePersistence_intervalModule K _, ?_⟩
  rw [persistenceMeasure_intervalModule_Ico_witness K]
  exact Nat.one_pos

/-- Sharpness witness 1: on `intervalModule K (Set.Ico 2 5)` and `[2, 3] × [4, 5]`, the
persistence measure vanishes and `v_2^3` is surjective while `v_4^5` is not injective. -/
theorem persistenceMeasure_intervalModule_surjective_not_injective_witness
    (K : Type u) [DivisionRing K] :
    let V := intervalModule K (Set.Ico (2 : ℝ) 5)
    let hab : (2 : ℝ) ≤ 3 := by norm_num
    let hbc : (3 : ℝ) ≤ 4 := by norm_num
    let hcd : (4 : ℝ) ≤ 5 := by norm_num
    IsQTamePersistence V ∧
      persistenceMeasure V hab hbc hcd = 0 ∧
      Function.Surjective (V.map (homOfLE hab)).hom ∧
      ¬ Function.Injective (V.map (homOfLE hcd)).hom := by
  refine ⟨isQTamePersistence_intervalModule K _, ?_, ?_, ?_⟩
  · refine persistenceMeasure_intervalModule_eq_zero_of_not K _ _ _ _ fun hmem ↦ ?_
    have h2 : (2 : ℝ) ∈ Set.Ico (2 : ℝ) 5 := by simp only [Set.mem_Ico]; norm_num
    exact hmem.1 h2
  · have h2 : (2 : ℝ) ∈ Set.Ico (2 : ℝ) 5 := by simp only [Set.mem_Ico]; norm_num
    have h3 : (3 : ℝ) ∈ Set.Ico (2 : ℝ) 5 := by simp only [Set.mem_Ico]; norm_num
    have hiso : IsIso ((intervalModule K (Set.Ico (2 : ℝ) 5)).map
        (homOfLE (by norm_num : (2 : ℝ) ≤ 3))) :=
      isIso_intervalModule_map_of_mem K (homOfLE (by norm_num : (2 : ℝ) ≤ 3)) h2 h3
    exact (@asIso _ _ _ _ _ hiso).toLinearEquiv.surjective
  · intro hinj
    have h4 : (4 : ℝ) ∈ Set.Ico (2 : ℝ) 5 := by simp only [Set.mem_Ico]; norm_num
    have h5 : (5 : ℝ) ∉ Set.Ico (2 : ℝ) 5 := by simp only [Set.mem_Ico]; norm_num
    let x : (intervalModule K (Set.Ico (2 : ℝ) 5)).obj 4 :=
      (intervalModuleObjLinearEquiv K h4).symm 1
    have hx_ne : x ≠ 0 := by
      intro h0
      have h10 := congrArg (intervalModuleObjLinearEquiv K h4) h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at h10
      exact one_ne_zero h10
    have hsub : Subsingleton ((intervalModule K (Set.Ico (2 : ℝ) 5)).obj 5) :=
      subsingleton_intervalModule_obj_of_notMem K h5
    have hmap : ((intervalModule K (Set.Ico (2 : ℝ) 5)).map
        (homOfLE (by norm_num : (4 : ℝ) ≤ 5))).hom x =
        ((intervalModule K (Set.Ico (2 : ℝ) 5)).map
        (homOfLE (by norm_num : (4 : ℝ) ≤ 5))).hom 0 := Subsingleton.elim _ _
    exact hx_ne (hinj hmap)

/-- Sharpness witness 2: on `intervalModule K (Set.Ico 2 6)` and `[1, 2] × [3, 4]`, the
persistence measure vanishes and `v_3^4` is injective while `v_1^2` is not surjective. -/
theorem persistenceMeasure_intervalModule_injective_not_surjective_witness
    (K : Type u) [DivisionRing K] :
    let V := intervalModule K (Set.Ico (2 : ℝ) 6)
    let hab : (1 : ℝ) ≤ 2 := by norm_num
    let hbc : (2 : ℝ) ≤ 3 := by norm_num
    let hcd : (3 : ℝ) ≤ 4 := by norm_num
    IsQTamePersistence V ∧
      persistenceMeasure V hab hbc hcd = 0 ∧
      Function.Injective (V.map (homOfLE hcd)).hom ∧
      ¬ Function.Surjective (V.map (homOfLE hab)).hom := by
  refine ⟨isQTamePersistence_intervalModule K _, ?_, ?_, ?_⟩
  · refine persistenceMeasure_intervalModule_eq_zero_of_not K _ _ _ _ fun hmem ↦ ?_
    have h4 : (4 : ℝ) ∈ Set.Ico (2 : ℝ) 6 := by simp only [Set.mem_Ico]; norm_num
    exact hmem.2.2.2 h4
  · have h3 : (3 : ℝ) ∈ Set.Ico (2 : ℝ) 6 := by simp only [Set.mem_Ico]; norm_num
    have h4 : (4 : ℝ) ∈ Set.Ico (2 : ℝ) 6 := by simp only [Set.mem_Ico]; norm_num
    have hiso : IsIso ((intervalModule K (Set.Ico (2 : ℝ) 6)).map
        (homOfLE (by norm_num : (3 : ℝ) ≤ 4))) :=
      isIso_intervalModule_map_of_mem K (homOfLE (by norm_num : (3 : ℝ) ≤ 4)) h3 h4
    exact (@asIso _ _ _ _ _ hiso).toLinearEquiv.injective
  · intro hsurj
    have h1 : (1 : ℝ) ∉ Set.Ico (2 : ℝ) 6 := by simp only [Set.mem_Ico]; norm_num
    have h2 : (2 : ℝ) ∈ Set.Ico (2 : ℝ) 6 := by simp only [Set.mem_Ico]; norm_num
    let y : (intervalModule K (Set.Ico (2 : ℝ) 6)).obj 2 :=
      (intervalModuleObjLinearEquiv K h2).symm 1
    rcases hsurj y with ⟨x, hx⟩
    have hsub : Subsingleton ((intervalModule K (Set.Ico (2 : ℝ) 6)).obj 1) :=
      subsingleton_intervalModule_obj_of_notMem K h1
    have hx0 : x = 0 := Subsingleton.elim _ _
    rw [hx0, map_zero] at hx
    have h10 := congrArg (intervalModuleObjLinearEquiv K h2) hx.symm
    rw [LinearEquiv.apply_symm_apply, map_zero] at h10
    exact one_ne_zero h10

/-- Double-sharpness biproduct persistence module `K_{[2, ∞)} ⊕ K_{[0, 5)}` on `ℝ`, whose
persistence measure on `[1, 3] × [4, 6]` vanishes even though `v_1^3` fails to be surjective
and `v_4^6` fails to be injective. -/
noncomputable def doubleSharpnessModule (K : Type u) [Ring K] : ℝ ⥤ ModuleCat.{u} K :=
  intervalModule K (Set.Ici (2 : ℝ)) ⊞ intervalModule K (Set.Ico (0 : ℝ) 5)

/-- Definitional unfolding of `CategoryTheory.doubleSharpnessModule`. -/
lemma doubleSharpnessModule_def (K : Type u) [Ring K] :
    doubleSharpnessModule K =
      (intervalModule K (Set.Ici (2 : ℝ)) ⊞ intervalModule K (Set.Ico (0 : ℝ) 5)) := by
  unfold doubleSharpnessModule
  rfl

/-- `CategoryTheory.doubleSharpnessModule K` is pointwise finitely generated. -/
theorem isPointwiseFiniteDimensional_doubleSharpnessModule (K : Type u) [Ring K] :
    IsPointwiseFiniteDimensional (doubleSharpnessModule K) := by
  rw [doubleSharpnessModule_def]
  exact (isPointwiseFiniteDimensional_intervalModule K _).biprod
    (isPointwiseFiniteDimensional_intervalModule K _)

/-- Over a division ring `K`, `CategoryTheory.doubleSharpnessModule K` is q-tame. -/
theorem isQTamePersistence_doubleSharpnessModule (K : Type u) [DivisionRing K] :
    IsQTamePersistence (doubleSharpnessModule K) :=
  (isPointwiseFiniteDimensional_doubleSharpnessModule K).isQTamePersistence

/-- On the rectangle `[1, 3] × [4, 6]`, `doubleSharpnessModule K` has persistence measure `0`. -/
theorem persistenceMeasure_doubleSharpnessModule (K : Type u) [DivisionRing K] :
    persistenceMeasure (doubleSharpnessModule K)
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 6) = 0 := by
  let M := intervalModule K (Set.Ici (2 : ℝ))
  let N := intervalModule K (Set.Ico (0 : ℝ) 5)
  have : FiniteDimensional K (persistentSubmodule M (by norm_num : (3 : ℝ) ≤ 4)) :=
    (isQTamePersistence_intervalModule K _).finiteDimensional_persistentSubmodule (by norm_num)
  have : FiniteDimensional K (persistentSubmodule N (by norm_num : (3 : ℝ) ≤ 4)) :=
    (isQTamePersistence_intervalModule K _).finiteDimensional_persistentSubmodule (by norm_num)
  rw [doubleSharpnessModule_def, persistenceMeasure_biprod M N,
    persistenceMeasure_intervalModule_eq_zero_of_not K _ _ _ _
      (fun h ↦ h.2.2.2 (by simp only [Set.mem_Ici]; norm_num)),
    persistenceMeasure_intervalModule_eq_zero_of_not K _ _ _ _
      (fun h ↦ h.1 (by simp only [Set.mem_Ico]; norm_num)),
    add_zero]

/-- On `[1, 3] × [4, 6]`, the left transition map `v_1^3` of `doubleSharpnessModule K` is not
surjective. -/
theorem not_surjective_doubleSharpnessModule_left (K : Type u) [DivisionRing K] :
    ¬ Function.Surjective
      ((doubleSharpnessModule K).map (homOfLE (by norm_num : (1 : ℝ) ≤ 3))).hom := by
  rw [doubleSharpnessModule_def]
  intro hsurj
  let M := intervalModule K (Set.Ici (2 : ℝ))
  let N := intervalModule K (Set.Ico (0 : ℝ) 5)
  have h3 : (3 : ℝ) ∈ Set.Ici (2 : ℝ) := by simp only [Set.mem_Ici]; norm_num
  have h1 : (1 : ℝ) ∉ Set.Ici (2 : ℝ) := by simp only [Set.mem_Ici]; norm_num
  let y₀ : M.obj 3 := (intervalModuleObjLinearEquiv K h3).symm 1
  let y : (M ⊞ N).obj 3 := ((biprod.inl : M ⟶ M ⊞ N).app 3).hom y₀
  rcases hsurj y with ⟨x, hx⟩
  have hfst := congrArg (fun z ↦ ((biprod.fst : M ⊞ N ⟶ M).app 3).hom z) hx
  change ((biprod.fst : M ⊞ N ⟶ M).app 3).hom
      (((M ⊞ N).map (homOfLE (by norm_num : (1 : ℝ) ≤ 3))).hom x) =
    ((biprod.fst : M ⊞ N ⟶ M).app 3).hom (((biprod.inl : M ⟶ M ⊞ N).app 3).hom y₀) at hfst
  rw [biprod_nat_apply' biprod.fst, biprod_comp_id_apply' biprod.inl biprod.fst biprod.inl_fst]
    at hfst
  have hsub : Subsingleton (M.obj 1) := subsingleton_intervalModule_obj_of_notMem K h1
  have hx1 : ((biprod.fst : M ⊞ N ⟶ M).app 1).hom x = 0 := Subsingleton.elim _ _
  rw [hx1, map_zero] at hfst
  have h10 := congrArg (intervalModuleObjLinearEquiv K h3) hfst.symm
  rw [LinearEquiv.apply_symm_apply, map_zero] at h10
  exact one_ne_zero h10

/-- On `[1, 3] × [4, 6]`, the right transition map `v_4^6` of `doubleSharpnessModule K` is not
injective. -/
theorem not_injective_doubleSharpnessModule_right (K : Type u) [DivisionRing K] :
    ¬ Function.Injective
      ((doubleSharpnessModule K).map (homOfLE (by norm_num : (4 : ℝ) ≤ 6))).hom := by
  rw [doubleSharpnessModule_def]
  intro hinj
  let M := intervalModule K (Set.Ici (2 : ℝ))
  let N := intervalModule K (Set.Ico (0 : ℝ) 5)
  have h4 : (4 : ℝ) ∈ Set.Ico (0 : ℝ) 5 := by simp only [Set.mem_Ico]; norm_num
  have h6 : (6 : ℝ) ∉ Set.Ico (0 : ℝ) 5 := by simp only [Set.mem_Ico]; norm_num
  let x₀ : N.obj 4 := (intervalModuleObjLinearEquiv K h4).symm 1
  let x : (M ⊞ N).obj 4 := ((biprod.inr : N ⟶ M ⊞ N).app 4).hom x₀
  have hx_ne : x ≠ 0 := by
    intro h0
    have hsnd := congrArg (fun z ↦ ((biprod.snd : M ⊞ N ⟶ N).app 4).hom z) h0
    rw [map_zero] at hsnd
    change ((biprod.snd : M ⊞ N ⟶ N).app 4).hom (((biprod.inr : N ⟶ M ⊞ N).app 4).hom x₀) = 0
      at hsnd
    rw [biprod_comp_id_apply' biprod.inr biprod.snd biprod.inr_snd] at hsnd
    have h10 := congrArg (intervalModuleObjLinearEquiv K h4) hsnd
    rw [LinearEquiv.apply_symm_apply, map_zero] at h10
    exact one_ne_zero h10
  have hmap : ((M ⊞ N).map (homOfLE (by norm_num : (4 : ℝ) ≤ 6))).hom x = 0 := by
    change ((M ⊞ N).map (homOfLE (by norm_num : (4 : ℝ) ≤ 6))).hom
      (((biprod.inr : N ⟶ M ⊞ N).app 4).hom x₀) = 0
    rw [← biprod_nat_apply' biprod.inr]
    have hsub : Subsingleton (N.obj 6) := subsingleton_intervalModule_obj_of_notMem K h6
    have h0 : (N.map (homOfLE (by norm_num : (4 : ℝ) ≤ 6))).hom x₀ = 0 := Subsingleton.elim _ _
    rw [h0, map_zero]
  exact hx_ne (hinj (hmap.trans (map_zero _).symm))

/-- Sharpness refutation: vanishing persistence measure on a strict rectangle `a < b < c < d`
for a q-tame persistence module does not imply that either `v_c^d` is injective or `v_a^b` is
surjective (and in particular does not imply their conjunction). -/
theorem not_forall_persistenceMeasure_eq_zero_imp_injective_or_surjective
    (K : Type u) [DivisionRing K] :
    ¬ ∀ (V : ℝ ⥤ ModuleCat.{u} K) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d),
      IsQTamePersistence V → a < b → b < c → c < d → persistenceMeasure V hab hbc hcd = 0 →
        Function.Injective (V.map (homOfLE hcd)).hom ∨
          Function.Surjective (V.map (homOfLE hab)).hom := by
  intro h
  rcases h (doubleSharpnessModule K) (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)
      (by norm_num : (4 : ℝ) ≤ 6) (isQTamePersistence_doubleSharpnessModule K)
      (by norm_num) (by norm_num) (by norm_num)
      (persistenceMeasure_doubleSharpnessModule K) with hinj | hsurj
  · exact not_injective_doubleSharpnessModule_right K hinj
  · exact not_surjective_doubleSharpnessModule_left K hsurj

end WitnessesAndSharpness

end CategoryTheory

end
