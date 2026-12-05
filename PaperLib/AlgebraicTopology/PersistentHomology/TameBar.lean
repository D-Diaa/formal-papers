module

public import PaperLib.AlgebraicTopology.PersistentHomology.TameModule

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Algebraic Theory of 1-Parameter Tame Bar Persistence Modules

This module develops the endomorphism, morphism, kernel, cokernel, monomorphism, epimorphism, and
isomorphism classification of half-open bar objects `barModule K a b` in `TamePersistenceModule K`:
stalk dimensions and vanishing (`isZero_barModule_iff`), scalar endomorphism rings and
indecomposability (`barModuleEndRingEquiv`, `indecomposable_barModule`), 1-dimensional Hom-spaces
spanned by `barHom K ha hb` (`existsUnique_smul_barHom`, `barModule_hom_ne_zero_iff`), explicit bar
kernels and cokernels (`barModuleKernelIso`, `barModuleCokernelIso`), and mono/epi/iso criteria.

## Main declarations

- `CategoryTheory.finrank_barFunctor_obj_of_mem`, `finrank_barFunctor_obj_of_notMem`,
  `isZero_barFunctor_iff`, `isZero_barModule_iff`, `barModuleIsoZero`
- `CategoryTheory.barModuleEndRingEquiv`, `isLocalRing_end_barModule`, `indecomposable_barModule`
- `CategoryTheory.barFunctorHom`, `barHom`, `barHom_ne_zero`,
  `le_and_lt_and_le_of_barModule_hom_ne_zero`, `existsUnique_smul_barHom`,
  `exists_barModule_hom_ne_zero_iff`, `barModule_hom_eq_zero_of_not`, `barModule_hom_ne_zero_iff`
- `CategoryTheory.isZero_kernel_of_barModule_hom_top`, `nonempty_kernel_iso_barModule`,
  `barModuleKernelIso`, `nonempty_cokernel_iso_barModule`, `barModuleCokernelIso`
- `CategoryTheory.mono_barModule_hom_iff`, `epi_barModule_hom_iff`, `nonempty_iso_barModule_iff`,
  `ratBarHom23To13`, `ratBarHom23To13CokernelIso`
-/

@[expose] public section

universe u

open PaperLib.CategoryTheory

namespace CategoryTheory
open Limits ZeroObject

section BarEndomorphisms
/-- Inside `[a, b)`, the stalk of `barFunctor K a b` has `K`-dimension `1`. -/
theorem finrank_barFunctor_obj_of_mem (K : Type u) [Field K] {a : NNReal} {b : ENNReal}
    {s : NNReal} (hs : s ∈ barInterval a b) :
    Module.finrank K ((barFunctor K a b).obj s) = 1 := by
  rw [barFunctor_def, (intervalModuleObjLinearEquiv K hs).finrank_eq, Module.finrank_self]

/-- Outside `[a, b)`, the stalk of `barFunctor K a b` has `K`-dimension `0`. -/
theorem finrank_barFunctor_obj_of_notMem (K : Type u) [Field K] {a : NNReal} {b : ENNReal}
    {s : NNReal} (hs : s ∉ barInterval a b) :
    Module.finrank K ((barFunctor K a b).obj s) = 0 := by
  rw [barFunctor_def]
  have : Subsingleton ((intervalModule K (barInterval a b)).obj s) :=
    subsingleton_intervalModule_obj_of_notMem K hs
  exact Module.finrank_zero_of_subsingleton

/-- `barFunctor K a b` is a zero object if and only if `b ≤ (a : ENNReal)`. -/
@[simp] theorem isZero_barFunctor_iff (K : Type u) [Field K] (a : NNReal) (b : ENNReal) :
    IsZero (barFunctor K a b) ↔ b ≤ (a : ENNReal) := by
  rw [barFunctor_def, isZero_intervalModule_iff, barInterval_eq_empty_iff]

/-- `barModule K a b` is a zero object in `TamePersistenceModule K` iff `b ≤ (a : ENNReal)`. -/
@[simp] theorem isZero_barModule_iff (K : Type u) [Field K] (a : NNReal) (b : ENNReal) :
    IsZero (barModule K a b) ↔ b ≤ (a : ENNReal) :=
  ⟨fun h ↦ (isZero_barFunctor_iff K a b).mp ((tamePersistenceProperty K).ι.map_isZero h),
    fun h ↦ IsZero.of_full_of_faithful_of_isZero (tamePersistenceProperty K).ι _
      ((isZero_barFunctor_iff K a b).mpr h)⟩

/-- Canonical isomorphism `barModule K a b ≅ 0` whenever `b ≤ (a : ENNReal)`. -/
noncomputable def barModuleIsoZero (K : Type u) [Field K] {a : NNReal} {b : ENNReal}
    (hba : b ≤ (a : ENNReal)) : barModule K a b ≅ 0 :=
  ((isZero_barModule_iff K a b).mpr hba).isoZero

/-- Explicit ring isomorphism `End (barModule K a b) ≃+* K` for `(a : ENNReal) < b`. -/
noncomputable def barModuleEndRingEquiv (K : Type u) [Field K] {a : NNReal} {b : ENNReal}
    (hab : (a : ENNReal) < b) : End (barModule K a b) ≃+* K :=
  ({ toFun := fun η : End (barModule K a b) ↦ End.of η.asHom.hom
     invFun := fun η : End (barFunctor K a b) ↦ End.of (ObjectProperty.homMk η.asHom)
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
     map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
    End (barModule K a b) ≃+* End (barFunctor K a b)).trans
      (intervalModuleEndCommRingEquiv K (isPosetConnected_barInterval hab))

/-- Evaluation of `CategoryTheory.barModuleEndRingEquiv` on `η` at `s ∈ barInterval a b`. -/
lemma barModuleEndRingEquiv_apply_of_mem (K : Type u) [Field K] {a : NNReal} {b : ENNReal}
    (hab : (a : ENNReal) < b) (η : End (barModule K a b)) {s : NNReal}
    (hs : s ∈ barInterval a b) :
    barModuleEndRingEquiv K hab η = intervalModuleEndScalar K hs (End.of η.asHom.hom) :=
  intervalModuleEndCommRingEquiv_apply_of_mem K (isPosetConnected_barInterval hab)
    (End.of η.asHom.hom) hs

/-- Underlying natural transformation of `(barModuleEndRingEquiv K hab).symm c`. -/
@[simp] lemma barModuleEndRingEquiv_symm_apply_hom (K : Type u) [Field K] {a : NNReal} {b : ENNReal}
    (hab : (a : ENNReal) < b) (c : K) :
    ((barModuleEndRingEquiv K hab).symm c).asHom.hom =
      (intervalModuleEndFromOpposite K (barInterval a b) (MulOpposite.op c)).asHom := by
  change ((intervalModuleEndCommRingEquiv K (isPosetConnected_barInterval hab)).symm c).asHom = _
  rw [intervalModuleEndCommRingEquiv_symm_apply]

/-- For `(a : ENNReal) < b`, the endomorphism ring `End (barModule K a b)` is a local ring. -/
theorem isLocalRing_end_barModule (K : Type u) [Field K] {a : NNReal} {b : ENNReal}
    (hab : (a : ENNReal) < b) : IsLocalRing (End (barModule K a b)) :=
  (barModuleEndRingEquiv K hab).symm.isLocalRing

/-- Every nondegenerate bar `barModule K a b` (`↑a < b`) is indecomposable. -/
theorem indecomposable_barModule (K : Type u) [Field K] {a : NNReal} {b : ENNReal}
    (hab : (a : ENNReal) < b) : Indecomposable (barModule K a b) := by
  have : IsLocalRing (End (barModule K a b)) := isLocalRing_end_barModule K hab
  exact TauCeti.indecomposable_of_isLocalRing_end
end BarEndomorphisms

section BarMorphisms

/-- Canonical natural transformation `barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂` sending `1 ↦ 1` on
`barInterval a₁ b₂` whenever `a₂ ≤ a₁` and `b₂ ≤ b₁`. -/
noncomputable def barFunctorHom (K : Type u) [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂ where
  app s := ModuleCat.ofHom
    { toFun := fun g _ ↦ by classical exact if hs₁ : s ∈ barInterval a₁ b₁ then g ⟨hs₁⟩ else 0
      map_add' := fun g₁ g₂ ↦ by
        classical
        funext _
        change (if hs₁ : s ∈ barInterval a₁ b₁ then g₁ ⟨hs₁⟩ + g₂ ⟨hs₁⟩ else 0) =
          (if hs₁ : s ∈ barInterval a₁ b₁ then g₁ ⟨hs₁⟩ else 0) +
            (if hs₁ : s ∈ barInterval a₁ b₁ then g₂ ⟨hs₁⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r g ↦ by
        classical
        funext _
        change (if hs₁ : s ∈ barInterval a₁ b₁ then r * g ⟨hs₁⟩ else 0) =
          r * (if hs₁ : s ∈ barInterval a₁ b₁ then g ⟨hs₁⟩ else 0)
        split_ifs <;> simp }
  naturality {s u} f := by
    classical
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hu₂⟩ ↦ ?_
    have hsu : s ≤ u := leOfHom f
    change (if hu₁ : u ∈ barInterval a₁ b₁ then
        (if hs₁ : s ∈ barInterval a₁ b₁ then g ⟨hs₁⟩ else 0) else 0) =
      if hs₂ : s ∈ barInterval a₂ b₂ then
        (if hs₁ : s ∈ barInterval a₁ b₁ then g ⟨hs₁⟩ else 0) else 0
    by_cases hs₁ : s ∈ barInterval a₁ b₁
    · have hs₂ : s ∈ barInterval a₂ b₂ := ⟨ha.trans (mem_barInterval_iff.mp hs₁).1,
        (ENNReal.coe_le_coe.mpr hsu).trans_lt (mem_barInterval_iff.mp hu₂).2⟩
      have hu₁ : u ∈ barInterval a₁ b₁ := ⟨(mem_barInterval_iff.mp hs₁).1.trans hsu,
        (mem_barInterval_iff.mp hu₂).2.trans_le hb⟩
      simp [hs₁, hs₂, hu₁]
    · simp [hs₁]

/-- Pointwise action of `barFunctorHom K ha hb` at `s ∈ barInterval a₁ b₁`. -/
@[simp]
lemma barFunctorHom_app_apply_of_mem (K : Type u) [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) {s : NNReal} (hs₁ : s ∈ barInterval a₁ b₁)
    (hs₂ : PLift (s ∈ barInterval a₂ b₂)) (g : (barFunctor K a₁ b₁).obj s) :
    (barFunctorHom K ha hb).app s g hs₂ = g ⟨hs₁⟩ := by
  classical
  change (if hs₁' : s ∈ barInterval a₁ b₁ then g ⟨hs₁'⟩ else 0) = g ⟨hs₁⟩; simp [hs₁]

/-- Pointwise vanishing of `barFunctorHom K ha hb` outside `barInterval a₁ b₁`. -/
@[simp]
lemma barFunctorHom_app_eq_zero_of_notMem (K : Type u) [Field K] {a₁ a₂ : NNReal}
    {b₁ b₂ : ENNReal} (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) {s : NNReal}
    (hs₁ : s ∉ barInterval a₁ b₁) : (barFunctorHom K ha hb).app s = 0 :=
  (isZero_intervalModule_obj_of_notMem K hs₁).eq_of_src _ _

/-- Canonical morphism `barModule K a₁ b₁ ⟶ barModule K a₂ b₂` for `a₂ ≤ a₁` and `b₂ ≤ b₁`. -/
noncomputable def barHom (K : Type u) [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) : barModule K a₁ b₁ ⟶ barModule K a₂ b₂ :=
  ObjectProperty.homMk (barFunctorHom K ha hb)

/-- Definitional unfolding of `CategoryTheory.barHom`. -/
lemma barHom_def (K : Type u) [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) :
    barHom K ha hb = ObjectProperty.homMk (barFunctorHom K ha hb) := rfl

/-- Underlying natural transformation of `barHom K ha hb`. -/
@[simp]
lemma barHom_hom (K : Type u) [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) : (barHom K ha hb).hom = barFunctorHom K ha hb := rfl

/-- `barHom K ha hb` is nonzero whenever `(a₁ : ENNReal) < b₂`. -/
theorem barHom_ne_zero (K : Type u) [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (ha : a₂ ≤ a₁) (hab : (a₁ : ENNReal) < b₂) (hb : b₂ ≤ b₁) : barHom K ha hb ≠ 0 := by
  intro hzero
  have hs₁ : a₁ ∈ barInterval a₁ b₁ := ⟨le_rfl, hab.trans_le hb⟩
  have hs₂ : a₁ ∈ barInterval a₂ b₂ := ⟨ha, hab⟩
  let gen₁ : (barFunctor K a₁ b₁).obj a₁ := (intervalModuleObjLinearEquiv K hs₁).symm 1
  have hzero_hom : barFunctorHom K ha hb = 0 := congr(($hzero).hom)
  have heval : ((barFunctorHom K ha hb).app a₁ gen₁) ⟨hs₂⟩ = 0 := by rw [hzero_hom]; rfl
  rw [barFunctorHom_app_apply_of_mem K ha hb hs₁ ⟨hs₂⟩] at heval
  exact one_ne_zero (α := K) ((intervalModuleObjLinearEquiv_symm_apply K hs₁ 1 ⟨hs₁⟩) ▸ heval)

/-- Any nonzero morphism `f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂` forces
`a₂ ≤ a₁ ∧ (a₁ : ENNReal) < b₂ ∧ b₂ ≤ b₁`. -/
theorem le_and_lt_and_le_of_barModule_hom_ne_zero {K : Type u} [Field K]
    {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal} {f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂}
    (hf : f ≠ 0) : a₂ ≤ a₁ ∧ (a₁ : ENNReal) < b₂ ∧ b₂ ≤ b₁ := by
  let φ : intervalModule K (barInterval a₁ b₁) ⟶ intervalModule K (barInterval a₂ b₂) := f.hom
  obtain ⟨s, hs_ne⟩ : ∃ s : NNReal, φ.app s ≠ 0 := by
    by_contra! hall; exact hf ((tamePersistenceProperty K).hom_ext (NatTrans.ext (funext hall)))
  have hs₁ : s ∈ barInterval a₁ b₁ := by
    by_contra hs₁; exact hs_ne ((isZero_intervalModule_obj_of_notMem K hs₁).eq_of_src _ _)
  have hs₂ : s ∈ barInterval a₂ b₂ := by
    by_contra hs₂; exact hs_ne ((isZero_intervalModule_obj_of_notMem K hs₂).eq_of_tgt _ _)
  have ha₁_s : a₁ ≤ s := (mem_barInterval_iff.mp hs₁).1
  have ha₁_lt_b₂ : (a₁ : ENNReal) < b₂ :=
    (ENNReal.coe_le_coe.mpr ha₁_s).trans_lt (mem_barInterval_iff.mp hs₂).2
  have ha₁_mem₁ : a₁ ∈ barInterval a₁ b₁ :=
    ⟨le_rfl, (ENNReal.coe_le_coe.mpr ha₁_s).trans_lt (mem_barInterval_iff.mp hs₁).2⟩
  have hfa₁_ne : φ.app a₁ ≠ 0 := fun hzero ↦ hs_ne <| by
    have hnat := φ.naturality (homOfLE ha₁_s)
    rw [hzero, zero_comp] at hnat
    have : IsIso ((intervalModule K (barInterval a₁ b₁)).map (homOfLE ha₁_s)) :=
      isIso_intervalModule_map_of_mem K (homOfLE ha₁_s) ha₁_mem₁ hs₁
    exact (cancel_epi ((intervalModule K (barInterval a₁ b₁)).map (homOfLE ha₁_s))).mp
      (hnat.trans comp_zero.symm)
  have ha₁_mem₂ : a₁ ∈ barInterval a₂ b₂ := by
    by_contra hnot; exact hfa₁_ne ((isZero_intervalModule_obj_of_notMem K hnot).eq_of_tgt _ _)
  have ha₂_a₁ : a₂ ≤ a₁ := (mem_barInterval_iff.mp ha₁_mem₂).1
  refine ⟨ha₂_a₁, ha₁_lt_b₂, ?_⟩
  by_contra! hb₁_lt_b₂
  have hb₁_ne_top : b₁ ≠ ⊤ := (hb₁_lt_b₂.trans_le le_top).ne
  let u : NNReal := b₁.toNNReal
  have hu_coe : (u : ENNReal) = b₁ := ENNReal.coe_toNNReal hb₁_ne_top
  have ha₁_le_u : a₁ ≤ u :=
    ENNReal.coe_le_coe.mp (hu_coe.symm ▸ (mem_barInterval_iff.mp ha₁_mem₁).2.le)
  have hu_mem₂ : u ∈ barInterval a₂ b₂ := ⟨ha₂_a₁.trans ha₁_le_u, hu_coe ▸ hb₁_lt_b₂⟩
  have hnat := φ.naturality (homOfLE ha₁_le_u)
  rw [intervalModule_map_eq_zero_of_notMem_right K (homOfLE ha₁_le_u) (by simp [hu_coe]),
    zero_comp] at hnat
  have : IsIso ((intervalModule K (barInterval a₂ b₂)).map (homOfLE ha₁_le_u)) :=
    isIso_intervalModule_map_of_mem K (homOfLE ha₁_le_u) ha₁_mem₂ hu_mem₂
  exact hfa₁_ne ((cancel_mono ((intervalModule K (barInterval a₂ b₂)).map (homOfLE ha₁_le_u))).mp
    (hnat.symm.trans zero_comp.symm))

/-- When `a₂ ≤ a₁`, `(a₁ : ENNReal) < b₂`, and `b₂ ≤ b₁`, every morphism
`f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂` is a unique scalar multiple `c • barHom K ha hb`. -/
theorem existsUnique_smul_barHom (K : Type u) [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (ha : a₂ ≤ a₁) (hab : (a₁ : ENNReal) < b₂) (hb : b₂ ≤ b₁)
    (f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) : ∃! c : K, f = c • barHom K ha hb := by
  let φ : intervalModule K (barInterval a₁ b₁) ⟶ intervalModule K (barInterval a₂ b₂) := f.hom
  have ha₁_mem₁ : a₁ ∈ barInterval a₁ b₁ := ⟨le_rfl, hab.trans_le hb⟩
  have ha₁_mem₂ : a₁ ∈ barInterval a₂ b₂ := ⟨ha, hab⟩
  let gen₁ := (intervalModuleObjLinearEquiv K ha₁_mem₁).symm 1
  let c₀ : K := (φ.app a₁ gen₁) ⟨ha₁_mem₂⟩
  refine ⟨c₀, ?_, fun c hc ↦ ?_⟩
  · refine (tamePersistenceProperty K).hom_ext <| NatTrans.ext <| funext fun s ↦ ?_
    change φ.app s = c₀ • (barFunctorHom K ha hb).app s
    by_cases hs₁ : s ∈ barInterval a₁ b₁
    · refine ModuleCat.hom_ext <| LinearMap.ext fun
          (g : (intervalModule K (barInterval a₁ b₁)).obj s) ↦ funext fun ⟨hs₂⟩ ↦ ?_
      have hsu : a₁ ≤ s := (mem_barInterval_iff.mp hs₁).1
      let v : (intervalModule K (barInterval a₁ b₁)).obj a₁ :=
        (intervalModuleObjLinearEquiv K ha₁_mem₁).symm (g ⟨hs₁⟩)
      have hv_smul : v = g ⟨hs₁⟩ • gen₁ :=
        (intervalModuleObjLinearEquiv K ha₁_mem₁).injective (by simp [v, gen₁])
      have hnat := congrArg
        (fun m : (intervalModule K (barInterval a₁ b₁)).obj a₁ ⟶
            (intervalModule K (barInterval a₂ b₂)).obj s ↦ m v ⟨hs₂⟩)
        (φ.naturality (homOfLE hsu))
      have hmap₁ : (intervalModule K (barInterval a₁ b₁)).map (homOfLE hsu) v = g := by
        rw [intervalModule_map_symm_apply K (homOfLE hsu) ha₁_mem₁ hs₁,
          ← intervalModuleObjLinearEquiv_apply K hs₁ g]
        exact (intervalModuleObjLinearEquiv K hs₁).symm_apply_apply g
      have hlhs : ((intervalModule K (barInterval a₁ b₁)).map (homOfLE hsu) ≫ φ.app s) v ⟨hs₂⟩ =
          (φ.app s g) ⟨hs₂⟩ := by
        change φ.app s ((intervalModule K (barInterval a₁ b₁)).map (homOfLE hsu) v) ⟨hs₂⟩ = _
        rw [hmap₁]
      have hrhs_nat :
          (φ.app a₁ ≫ (intervalModule K (barInterval a₂ b₂)).map (homOfLE hsu)) v ⟨hs₂⟩ =
            g ⟨hs₁⟩ * c₀ := by
        change ((intervalModule K (barInterval a₂ b₂)).map (homOfLE hsu) (φ.app a₁ v)) ⟨hs₂⟩ = _
        rw [intervalModule_map_apply_of_mem K (homOfLE hsu) ha₁_mem₂ ⟨hs₂⟩, hv_smul,
          (φ.app a₁).hom.map_smul]; rfl
      have hrhs : c₀ * ((barFunctorHom K ha hb).app s g ⟨hs₂⟩) = c₀ * g ⟨hs₁⟩ :=
        congrArg (c₀ * ·) (barFunctorHom_app_apply_of_mem K ha hb hs₁ ⟨hs₂⟩ g)
      rw [hlhs, hrhs_nat] at hnat
      exact hnat.trans ((mul_comm _ _).trans hrhs.symm)
    · exact (isZero_intervalModule_obj_of_notMem K hs₁).eq_of_src _ _
  · have hhom : φ = c • barFunctorHom K ha hb := congr(($hc).hom)
    have heval : c₀ = c * ((barFunctorHom K ha hb).app a₁ gen₁ ⟨ha₁_mem₂⟩) := by
      change (φ.app a₁ gen₁) ⟨ha₁_mem₂⟩ = _; rw [hhom]; rfl
    rw [barFunctorHom_app_apply_of_mem K ha hb ha₁_mem₁ ⟨ha₁_mem₂⟩ gen₁] at heval
    dsimp [gen₁] at heval
    rw [intervalModuleObjLinearEquiv_symm_apply K ha₁_mem₁ 1 ⟨ha₁_mem₁⟩, mul_one] at heval
    exact heval.symm

/-- Nonzero morphism existence characterization between bars. -/
theorem exists_barModule_hom_ne_zero_iff (K : Type u) [Field K] {a₁ a₂ : NNReal}
    {b₁ b₂ : ENNReal} :
    (∃ f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂, f ≠ 0) ↔
      a₂ ≤ a₁ ∧ (a₁ : ENNReal) < b₂ ∧ b₂ ≤ b₁ :=
  ⟨fun ⟨_, hf⟩ ↦ le_and_lt_and_le_of_barModule_hom_ne_zero hf,
    fun ⟨ha, hab, hb⟩ ↦ ⟨barHom K ha hb, barHom_ne_zero K ha hab hb⟩⟩

/-- When `¬ (a₂ ≤ a₁ ∧ (a₁ : ENNReal) < b₂ ∧ b₂ ≤ b₁)`, every bar morphism vanishes. -/
theorem barModule_hom_eq_zero_of_not (K : Type u) [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (h : ¬ (a₂ ≤ a₁ ∧ (a₁ : ENNReal) < b₂ ∧ b₂ ≤ b₁))
    (f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) : f = 0 :=
  by_contra fun hf ↦ h (le_and_lt_and_le_of_barModule_hom_ne_zero hf)

/-- Pointwise characterization of nonzero morphisms `f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂`. -/
theorem barModule_hom_ne_zero_iff {K : Type u} [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) :
    f ≠ 0 ↔ ∃ (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) (c : K),
      (a₁ : ENNReal) < b₂ ∧ c ≠ 0 ∧ f = c • barHom K ha hb := by
  refine ⟨fun hf ↦ ?_, fun ⟨ha, hb, c, hab, hc, hfc⟩ ↦ ?_⟩
  · obtain ⟨ha, hab, hb⟩ := le_and_lt_and_le_of_barModule_hom_ne_zero hf
    obtain ⟨c, hfc, _⟩ := existsUnique_smul_barHom K ha hab hb f
    exact ⟨ha, hb, c, hab, fun hc0 ↦ hf (hfc.trans (hc0 ▸ zero_smul K _)), hfc⟩
  · rw [hfc]; intro hzero
    obtain ⟨_, _, huniq⟩ := existsUnique_smul_barHom K ha hab hb 0
    exact hc ((huniq c hzero.symm).trans (huniq 0 (zero_smul K _).symm).symm)

private lemma mem_barInterval_kernel_iff {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (ha : a₂ ≤ a₁) (hab : (a₁ : ENNReal) < b₂) (hb₂ : b₂ < ⊤) {s : NNReal} :
    s ∈ barInterval b₂.toNNReal b₁ ↔ s ∈ barInterval a₁ b₁ ∧ s ∉ barInterval a₂ b₂ := by
  have hb₂_coe : (b₂.toNNReal : ENNReal) = b₂ := ENNReal.coe_toNNReal hb₂.ne
  simp only [mem_barInterval_iff]
  exact ⟨fun ⟨hbs, hsb₁⟩ ↦ ⟨⟨(ENNReal.coe_le_coe.mp (hb₂_coe ▸ hab.le)).trans hbs, hsb₁⟩,
      fun ⟨_, hsb₂⟩ ↦ not_lt_of_ge (hb₂_coe ▸ ENNReal.coe_le_coe.mpr hbs) hsb₂⟩,
    fun ⟨⟨has₁, hsb₁⟩, hnot₂⟩ ↦ ⟨by_contra fun hsb₂ ↦
      hnot₂ ⟨ha.trans has₁, hb₂_coe ▸ ENNReal.coe_lt_coe.mpr (lt_of_not_ge hsb₂)⟩, hsb₁⟩⟩

private lemma mem_barInterval_cokernel_iff {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (hab : (a₁ : ENNReal) < b₂) (hb : b₂ ≤ b₁) {s : NNReal} :
    s ∈ barInterval a₂ (a₁ : ENNReal) ↔ s ∈ barInterval a₂ b₂ ∧ s ∉ barInterval a₁ b₁ := by
  simp only [mem_barInterval_iff, ENNReal.coe_lt_coe]
  exact ⟨fun ⟨has₂, hsa₁⟩ ↦ ⟨⟨has₂, (ENNReal.coe_lt_coe.mpr hsa₁).trans hab⟩,
      fun ⟨has₁, _⟩ ↦ not_lt_of_ge has₁ hsa₁⟩,
    fun ⟨⟨has₂, hsb₂⟩, hnot₁⟩ ↦ ⟨has₂, by_contra fun has₁ ↦
      hnot₁ ⟨le_of_not_gt has₁, hsb₂.trans_le hb⟩⟩⟩

/-- When `b₂ = ⊤`, any nonzero morphism `f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂` is mono, so
`Limits.kernel f` is a zero object. -/
theorem isZero_kernel_of_barModule_hom_top {K : Type u} [Field K] {a₁ a₂ : NNReal}
    {b₁ b₂ : ENNReal} {f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂} (hf : f ≠ 0)
    (hb₂ : b₂ = ⊤) : IsZero (Limits.kernel f) := by
  obtain ⟨ha, hb, c, _, hc, hfc⟩ := (barModule_hom_ne_zero_iff f).mp hf
  have hhom : (f.hom : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂) = c • barFunctorHom K ha hb :=
    congr(($hfc).hom)
  have hmono : Mono f := (TamePersistenceModule.mono_iff_app_mono f).mpr fun s ↦ by
    rw [ModuleCat.mono_iff_injective]
    intro (g₁ : (barFunctor K a₁ b₁).obj s) (g₂ : (barFunctor K a₁ b₁).obj s) hg; funext ⟨hs₁⟩
    have hs₂ : s ∈ barInterval a₂ b₂ :=
      ⟨ha.trans (mem_barInterval_iff.mp hs₁).1, hb₂ ▸ ENNReal.coe_lt_top⟩
    have heval := congrFun hg ⟨hs₂⟩
    change ((f.hom : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂).app s g₁) ⟨hs₂⟩ =
      ((f.hom : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂).app s g₂) ⟨hs₂⟩ at heval
    rw [hhom] at heval
    change c * ((barFunctorHom K ha hb).app s g₁ ⟨hs₂⟩) =
      c * ((barFunctorHom K ha hb).app s g₂ ⟨hs₂⟩) at heval
    rw [barFunctorHom_app_apply_of_mem K ha hb hs₁ ⟨hs₂⟩,
      barFunctorHom_app_apply_of_mem K ha hb hs₁ ⟨hs₂⟩] at heval
    exact mul_left_cancel₀ hc heval
  exact @KernelFork.IsLimit.isZero_of_mono _ _ _ _ _ f
    (KernelFork.ofι (Limits.kernel.ι f) (Limits.kernel.condition f)) (kernelIsKernel f) hmono

private noncomputable def barModuleKernelIsoAux {K : Type u} [Field K] {a₁ a₂ : NNReal}
    {b₁ b₂ : ENNReal} {f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂} (hf : f ≠ 0) (hb₂ : b₂ < ⊤) :
    Limits.kernel f ≅ barModule K b₂.toNNReal b₁ := by
  have hex := (barModule_hom_ne_zero_iff f).mp hf
  let ha := hex.choose; let hb := hex.choose_spec.choose
  let c := hex.choose_spec.choose_spec.choose
  obtain ⟨hab, hc, hfc⟩ := hex.choose_spec.choose_spec.choose_spec
  have hhom : (f.hom : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂) = c • barFunctorHom K ha hb :=
    congr(($hfc).hom)
  have ha₁_b₂ : a₁ ≤ b₂.toNNReal :=
    ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hb₂.ne) ▸ hab.le)
  let ιK : barModule K b₂.toNNReal b₁ ⟶ barModule K a₁ b₁ := barHom K ha₁_b₂ le_rfl
  have hw : ιK ≫ f = 0 := by
    refine (tamePersistenceProperty K).hom_ext <| NatTrans.ext <| funext fun s ↦ ?_
    by_cases hsk : s ∈ barInterval b₂.toNNReal b₁
    · exact (isZero_intervalModule_obj_of_notMem K
        ((mem_barInterval_kernel_iff ha hab hb₂).mp hsk).2).eq_of_tgt _ _
    · exact (isZero_intervalModule_obj_of_notMem K hsk).eq_of_src _ _
  have hlim_amb : IsLimit (KernelFork.ofι ιK.hom congr(($hw).hom)) := by
    refine evaluationJointlyReflectsLimits _ fun s ↦ (KernelFork.isLimitMapConeEquiv _ _).symm ?_
    by_cases hsk : s ∈ barInterval b₂.toNNReal b₁
    · obtain ⟨hs₁, hs₂⟩ := (mem_barInterval_kernel_iff ha hab hb₂).mp hsk
      have hf_zero : f.hom.app s = 0 :=
        (isZero_intervalModule_obj_of_notMem K hs₂).eq_of_tgt _ _
      have : IsIso (ιK.hom.app s) :=
        ⟨ModuleCat.ofHom
          { toFun := fun g _ ↦ g ⟨hs₁⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
          ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨_⟩ ↦
            barFunctorHom_app_apply_of_mem K ha₁_b₂ le_rfl hsk ⟨hs₁⟩ g,
          ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hs₁'⟩ ↦
            barFunctorHom_app_apply_of_mem K ha₁_b₂ le_rfl hsk ⟨hs₁'⟩ _⟩
      exact IsLimit.ofIsoLimit (KernelFork.IsLimit.ofId (f.hom.app s) hf_zero)
        (Fork.ext (asIso (ιK.hom.app s)).symm (IsIso.inv_hom_id (ιK.hom.app s)))
    · have hmono_fs : Mono (f.hom.app s) := by
        rw [ModuleCat.mono_iff_injective]
        intro (g₁ : (barFunctor K a₁ b₁).obj s) (g₂ : (barFunctor K a₁ b₁).obj s) hg; funext ⟨hs₁⟩
        have hs₂ : s ∈ barInterval a₂ b₂ :=
          by_contra fun hs₂ ↦ hsk ((mem_barInterval_kernel_iff ha hab hb₂).mpr ⟨hs₁, hs₂⟩)
        have heval : ((f.hom : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂).app s g₁) ⟨hs₂⟩ =
            ((f.hom : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂).app s g₂) ⟨hs₂⟩ := congrFun hg ⟨hs₂⟩
        rw [hhom] at heval
        change c * ((barFunctorHom K ha hb).app s g₁ ⟨hs₂⟩) =
          c * ((barFunctorHom K ha hb).app s g₂ ⟨hs₂⟩) at heval
        rw [barFunctorHom_app_apply_of_mem K ha hb hs₁ ⟨hs₂⟩,
          barFunctorHom_app_apply_of_mem K ha hb hs₁ ⟨hs₂⟩] at heval
        exact mul_left_cancel₀ hc heval
      exact KernelFork.IsLimit.ofMonoOfIsZero _ hmono_fs
        (isZero_intervalModule_obj_of_notMem K hsk)
  exact IsLimit.conePointUniqueUpToIso (kernelIsKernel f)
    (isLimitOfReflects (tamePersistenceProperty K).ι
      ((KernelFork.isLimitMapConeEquiv (KernelFork.ofι ιK hw) _).symm hlim_amb))

/-- Existence form of `barModuleKernelIso` for any nonzero bar morphism with `b₂ < ⊤`. -/
theorem nonempty_kernel_iso_barModule {K : Type u} [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    {f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂} (hf : f ≠ 0) (hb₂ : b₂ < ⊤) :
    Nonempty (Limits.kernel f ≅ barModule K b₂.toNNReal b₁) :=
  ⟨barModuleKernelIsoAux hf hb₂⟩

/-- Explicit isomorphism `Limits.kernel f ≅ barModule K b₂.toNNReal b₁` for nonzero `f` and
`b₂ < ⊤`. -/
noncomputable def barModuleKernelIso {K : Type u} [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    {f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂} (hf : f ≠ 0) (hb₂ : b₂ < ⊤) :
    Limits.kernel f ≅ barModule K b₂.toNNReal b₁ :=
  (nonempty_kernel_iso_barModule hf hb₂).some

private noncomputable def barModuleCokernelIsoAux {K : Type u} [Field K] {a₁ a₂ : NNReal}
    {b₁ b₂ : ENNReal} {f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂} (hf : f ≠ 0) :
    Limits.cokernel f ≅ barModule K a₂ (a₁ : ENNReal) := by
  have hex := (barModule_hom_ne_zero_iff f).mp hf
  let ha := hex.choose; let hb := hex.choose_spec.choose
  let c := hex.choose_spec.choose_spec.choose
  obtain ⟨hab, hc, hfc⟩ := hex.choose_spec.choose_spec.choose_spec
  have hhom : (f.hom : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂) = c • barFunctorHom K ha hb :=
    congr(($hfc).hom)
  let πC : barModule K a₂ b₂ ⟶ barModule K a₂ (a₁ : ENNReal) := barHom K le_rfl hab.le
  have hw : f ≫ πC = 0 := by
    refine (tamePersistenceProperty K).hom_ext <| NatTrans.ext <| funext fun s ↦ ?_
    by_cases hsc : s ∈ barInterval a₂ (a₁ : ENNReal)
    · exact (isZero_intervalModule_obj_of_notMem K
        ((mem_barInterval_cokernel_iff hab hb).mp hsc).2).eq_of_src _ _
    · exact (isZero_intervalModule_obj_of_notMem K hsc).eq_of_tgt _ _
  have hcolim_amb : IsColimit (CokernelCofork.ofπ πC.hom congr(($hw).hom)) := by
    refine evaluationJointlyReflectsColimits _ fun s ↦
      (CokernelCofork.isColimitMapCoconeEquiv _ _).symm ?_
    by_cases hsc : s ∈ barInterval a₂ (a₁ : ENNReal)
    · obtain ⟨hs₂, hs₁⟩ := (mem_barInterval_cokernel_iff hab hb).mp hsc
      have hf_zero : f.hom.app s = 0 :=
        (isZero_intervalModule_obj_of_notMem K hs₁).eq_of_src _ _
      have : IsIso (πC.hom.app s) :=
        ⟨ModuleCat.ofHom
          { toFun := fun g _ ↦ g ⟨hsc⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
          ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨_⟩ ↦
            barFunctorHom_app_apply_of_mem K le_rfl hab.le hs₂ ⟨hsc⟩ g,
          ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hsc'⟩ ↦
            barFunctorHom_app_apply_of_mem K le_rfl hab.le hs₂ ⟨hsc'⟩ _⟩
      exact IsColimit.ofIsoColimit (CokernelCofork.IsColimit.ofId (f.hom.app s) hf_zero)
        (Cofork.ext (asIso (πC.hom.app s)) (Category.id_comp (πC.hom.app s)))
    · have hepi_fs : Epi (f.hom.app s) := by
        rw [ModuleCat.epi_iff_surjective]; intro (g₂ : (barFunctor K a₂ b₂).obj s)
        by_cases hs₂ : s ∈ barInterval a₂ b₂
        · have hs₁ : s ∈ barInterval a₁ b₁ :=
            by_contra fun hs₁ ↦ hsc ((mem_barInterval_cokernel_iff hab hb).mpr ⟨hs₂, hs₁⟩)
          let w : (barFunctor K a₁ b₁).obj s :=
            (intervalModuleObjLinearEquiv K hs₁).symm (c⁻¹ * g₂ ⟨hs₂⟩)
          refine ⟨w, funext fun ⟨hs₂'⟩ ↦ ?_⟩
          have heval : ((f.hom : barFunctor K a₁ b₁ ⟶ barFunctor K a₂ b₂).app s w) ⟨hs₂'⟩ =
              c * ((barFunctorHom K ha hb).app s w ⟨hs₂'⟩) := by rw [hhom]; rfl
          exact heval.trans ((congrArg (c * ·)
            ((barFunctorHom_app_apply_of_mem K ha hb hs₁ ⟨hs₂'⟩ w).trans
              (intervalModuleObjLinearEquiv_symm_apply K hs₁ (c⁻¹ * g₂ ⟨hs₂⟩) ⟨hs₁⟩))).trans
            (mul_inv_cancel_left₀ hc (g₂ ⟨hs₂⟩)))
        · exact ⟨0, funext fun ⟨hs₂'⟩ ↦ (hs₂ hs₂').elim⟩
      exact CokernelCofork.IsColimit.ofEpiOfIsZero _ hepi_fs
        (isZero_intervalModule_obj_of_notMem K hsc)
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f)
    (isColimitOfReflects (tamePersistenceProperty K).ι
      ((CokernelCofork.isColimitMapCoconeEquiv (CokernelCofork.ofπ πC hw) _).symm hcolim_amb))

/-- Existence form of `barModuleCokernelIso` for any nonzero bar morphism. -/
theorem nonempty_cokernel_iso_barModule {K : Type u} [Field K] {a₁ a₂ : NNReal}
    {b₁ b₂ : ENNReal} {f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂} (hf : f ≠ 0) :
    Nonempty (Limits.cokernel f ≅ barModule K a₂ (a₁ : ENNReal)) :=
  ⟨barModuleCokernelIsoAux hf⟩

/-- Explicit isomorphism `Limits.cokernel f ≅ barModule K a₂ (a₁ : ENNReal)` for nonzero `f`. -/
noncomputable def barModuleCokernelIso {K : Type u} [Field K] {a₁ a₂ : NNReal}
    {b₁ b₂ : ENNReal} {f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂} (hf : f ≠ 0) :
    Limits.cokernel f ≅ barModule K a₂ (a₁ : ENNReal) :=
  (nonempty_cokernel_iso_barModule hf).some

/-- For `(a₁ : ENNReal) < b₁`, `Mono f ↔ f ≠ 0 ∧ b₂ = b₁`. -/
theorem mono_barModule_hom_iff {K : Type u} [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (hab₁ : (a₁ : ENNReal) < b₁) (f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) :
    Mono f ↔ f ≠ 0 ∧ b₂ = b₁ := by
  refine ⟨fun hmono ↦ ?_, fun ⟨hf, hbeq⟩ ↦ ?_⟩
  · have hf : f ≠ 0 := by
      rintro rfl
      have hcomp : 𝟙 (barModule K a₁ b₁) ≫ (0 : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) =
          0 ≫ (0 : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) := by simp
      exact ((isZero_barModule_iff K a₁ b₁).not.mpr (not_le_of_gt hab₁))
        ((IsZero.iff_id_eq_zero _).mpr (hmono.right_cancellation _ _ hcomp))
    obtain ⟨_, _, hb⟩ := le_and_lt_and_le_of_barModule_hom_ne_zero hf
    refine ⟨hf, ?_⟩
    rcases eq_or_lt_of_le hb with hbeq | hblt
    · exact hbeq
    · have hb₂_lt_top : b₂ < ⊤ := hblt.trans_le le_top
      have hkerZ : IsZero (Limits.kernel f) :=
        @KernelFork.IsLimit.isZero_of_mono _ _ _ _ _ f
          (KernelFork.ofι (Limits.kernel.ι f) (Limits.kernel.condition f)) (kernelIsKernel f) hmono
      have hb₁_le : b₁ ≤ (b₂.toNNReal : ENNReal) :=
        (isZero_barModule_iff K _ _).mp (hkerZ.of_iso (barModuleKernelIso hf hb₂_lt_top).symm)
      rw [ENNReal.coe_toNNReal hb₂_lt_top.ne] at hb₁_le
      exact (not_lt_of_ge hb₁_le hblt).elim
  · rcases eq_or_lt_of_le (le_top : b₂ ≤ ⊤) with hb₂_top | hb₂_lt_top
    · exact Abelian.mono_of_kernel_ι_eq_zero f
        ((isZero_kernel_of_barModule_hom_top hf hb₂_top).eq_of_src _ _)
    · have hb_le : b₁ ≤ (b₂.toNNReal : ENNReal) := by
        rw [ENNReal.coe_toNNReal hb₂_lt_top.ne, hbeq]
      exact Abelian.mono_of_kernel_ι_eq_zero f
        ((((isZero_barModule_iff K _ _).mpr hb_le).of_iso
          (barModuleKernelIso hf hb₂_lt_top)).eq_of_src _ _)

/-- For `(a₂ : ENNReal) < b₂`, `Epi f ↔ f ≠ 0 ∧ a₂ = a₁`. -/
theorem epi_barModule_hom_iff {K : Type u} [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (hab₂ : (a₂ : ENNReal) < b₂) (f : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) :
    Epi f ↔ f ≠ 0 ∧ a₂ = a₁ := by
  refine ⟨fun hepi ↦ ?_, fun ⟨hf, haeq⟩ ↦ ?_⟩
  · have hf : f ≠ 0 := by
      rintro rfl
      have hcomp : (0 : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) ≫ 𝟙 (barModule K a₂ b₂) =
          (0 : barModule K a₁ b₁ ⟶ barModule K a₂ b₂) ≫ 0 := by simp
      exact ((isZero_barModule_iff K a₂ b₂).not.mpr (not_le_of_gt hab₂))
        ((IsZero.iff_id_eq_zero _).mpr (hepi.left_cancellation _ _ hcomp))
    obtain ⟨ha, _, _⟩ := le_and_lt_and_le_of_barModule_hom_ne_zero hf
    have hcokerZ : IsZero (Limits.cokernel f) :=
      @CokernelCofork.IsColimit.isZero_of_epi _ _ _ _ _ f
        (CokernelCofork.ofπ (Limits.cokernel.π f) (Limits.cokernel.condition f))
        (cokernelIsCokernel f) hepi
    exact ⟨hf, le_antisymm ha (ENNReal.coe_le_coe.mp ((isZero_barModule_iff K _ _).mp
      (hcokerZ.of_iso (barModuleCokernelIso hf).symm)))⟩
  · exact Abelian.epi_of_cokernel_π_eq_zero f
      ((((isZero_barModule_iff K _ _).mpr (ENNReal.coe_le_coe.mpr haeq.symm.le)).of_iso
        (barModuleCokernelIso hf)).eq_of_tgt _ _)

/-- Two nondegenerate bars `barModule K a₁ b₁` and `barModule K a₂ b₂` (`↑aᵢ < bᵢ`) are
isomorphic in `TamePersistenceModule K` if and only if `a₁ = a₂` and `b₁ = b₂`. -/
theorem nonempty_iso_barModule_iff {K : Type u} [Field K] {a₁ a₂ : NNReal} {b₁ b₂ : ENNReal}
    (hab₁ : (a₁ : ENNReal) < b₁) (hab₂ : (a₂ : ENNReal) < b₂) :
    Nonempty (barModule K a₁ b₁ ≅ barModule K a₂ b₂) ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨rfl, rfl⟩ ↦ ⟨Iso.refl _⟩⟩
  obtain ⟨_, hbeq⟩ := (mono_barModule_hom_iff hab₁ e.hom).mp inferInstance
  obtain ⟨_, haeq⟩ := (epi_barModule_hom_iff hab₂ e.hom).mp inferInstance
  exact ⟨haeq.symm, hbeq.symm⟩

/-- Concrete rational bar morphism witness `barModule ℚ 2 3 ⟶ barModule ℚ 1 3`. -/
noncomputable def ratBarHom23To13 : barModule ℚ 2 3 ⟶ barModule ℚ 1 3 :=
  barHom ℚ (by norm_num : (1 : NNReal) ≤ 2) le_rfl

/-- Definitional unfolding of `CategoryTheory.ratBarHom23To13`. -/
lemma ratBarHom23To13_def :
    ratBarHom23To13 = barHom ℚ (by norm_num : (1 : NNReal) ≤ 2) le_rfl := rfl

/-- `ratBarHom23To13` is nonzero (`barModule ℚ 2 3 ⟶ barModule ℚ 1 3` is `Nontrivial`). -/
theorem ratBarHom23To13_ne_zero : ratBarHom23To13 ≠ 0 :=
  barHom_ne_zero ℚ (by norm_num) (by norm_num) le_rfl

/-- `barModule ℚ 2 3 ⟶ barModule ℚ 1 3` is a nontrivial Hom-type. -/
instance instNontrivialRatBarHom23To13 : Nontrivial (barModule ℚ 2 3 ⟶ barModule ℚ 1 3) :=
  ⟨ratBarHom23To13, 0, ratBarHom23To13_ne_zero⟩

/-- `ratBarHom23To13 : barModule ℚ 2 3 ⟶ barModule ℚ 1 3` is a monomorphism. -/
instance instMonoRatBarHom23To13 : Mono ratBarHom23To13 :=
  (mono_barModule_hom_iff (by norm_num) ratBarHom23To13).mpr ⟨ratBarHom23To13_ne_zero, rfl⟩

/-- `ratBarHom23To13 : barModule ℚ 2 3 ⟶ barModule ℚ 1 3` has cokernel isomorphic to
`barModule ℚ 1 2`. -/
noncomputable def ratBarHom23To13CokernelIso :
    Limits.cokernel ratBarHom23To13 ≅ barModule ℚ 1 2 :=
  barModuleCokernelIso ratBarHom23To13_ne_zero

end BarMorphisms

end CategoryTheory
