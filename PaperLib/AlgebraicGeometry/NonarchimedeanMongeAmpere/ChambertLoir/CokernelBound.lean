module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.CokernelEval

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FiberMultiplicity
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelSeparation
import PaperLib.AlgebraicGeometry.Picard.Ample
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Cokernel Tensor Powers, Global Annihilators, and Subsheaf Invariance

Develops:
1. `invertibleNpowHom` and tensor-power multiplicativity
   `valSnapperSheaf_locComp_cokernel_npow_left`.
2. Global annihilators for coherent sheaves vanishing at a stalk
   (`exists_global_annihilator_of_stalk_subsingleton`).
3. Subsheaf cokernel invariance (`valSnapperSheaf_locComp_cokernel_sub_eq`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentExact
open AlgebraicGeometry.CokernelSnapper AlgebraicGeometry.ValEvaluation
open AlgebraicGeometry.CokernelEval
open scoped BigOperators Cardinal TensorProduct ZeroObject

namespace AlgebraicGeometry.CokernelBound

section CokernelPower

/-- Canonical isomorphism `(L.npow (k + 1)).obj ≅ (L.npow k).obj ⊗ L.obj`. -/
noncomputable def npowSuccObjIso {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳) (k : ℕ) :
    (L.npow (k + 1)).obj ≅ (L.npow k).obj ⊗ L.obj :=
  eqToIso (congrArg (fun M : InvertibleSheaf 𝒳 ↦ M.obj) (L.npow_succ k)) ≪≫
    InvertibleSheaf.tensorProductObjIso (L.npow k) L

/-- Tensor-power morphism `Φ^{⊗ k} : (𝒜₁.npow k).obj ⟶ (𝒜₂.npow k).obj` induced by
`Φ : 𝒜₁.obj ⟶ 𝒜₂.obj`. -/
noncomputable def invertibleNpowHom {𝒳 : Scheme.{u}} {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒳}
    (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) :
    ∀ k : ℕ, (𝒜₁.npow k).obj ⟶ (𝒜₂.npow k).obj
  | 0 => 𝟙 (InvertibleSheaf.trivial 𝒳).obj
  | k + 1 =>
    (npowSuccObjIso 𝒜₁ k).hom ≫ (invertibleNpowHom Φ k ⊗ₘ Φ) ≫
      (npowSuccObjIso 𝒜₂ k).inv

private lemma invertibleNpowHom_succ {𝒳 : Scheme.{u}} {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒳}
    (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) (k : ℕ) :
    invertibleNpowHom Φ (k + 1) =
      ((npowSuccObjIso 𝒜₁ k).hom ≫ (invertibleNpowHom Φ k ▷ 𝒜₁.obj)) ≫
        (((𝒜₂.npow k).obj ◁ Φ) ≫ (npowSuccObjIso 𝒜₂ k).inv) := by
  simp only [invertibleNpowHom, MonoidalCategory.tensorHom_def, Category.assoc]

private lemma mono_whiskerRight_invertible {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {M N : 𝒳.Modules} (f : M ⟶ N) [Mono f] :
    Mono (f ▷ L.obj) := by
  have _ : Mono (L.obj ◁ f) := mono_tensorLeft_invertible L f
  have hcomm : f ▷ L.obj = (β_ M L.obj).hom ≫ (L.obj ◁ f) ≫ (β_ N L.obj).symm.hom := by
    rw [Iso.symm_hom, ← Category.assoc, ← BraidedCategory.braiding_naturality_left,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hcomm]
  exact inferInstance

lemma invertibleNpowHom_mono {𝒳 : Scheme.{u}} {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒳}
    (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) [Mono Φ] :
    ∀ k : ℕ, Mono (invertibleNpowHom Φ k)
  | 0 => inferInstanceAs (Mono (𝟙 (InvertibleSheaf.trivial 𝒳).obj))
  | k + 1 => by
    have _ := invertibleNpowHom_mono Φ k
    rw [invertibleNpowHom_succ]
    have _ : Mono (invertibleNpowHom Φ k ▷ 𝒜₁.obj) := mono_whiskerRight_invertible 𝒜₁ _
    have _ : Mono ((𝒜₂.npow k).obj ◁ Φ) := mono_tensorLeft_invertible (𝒜₂.npow k) Φ
    exact mono_comp _ _

lemma globalSectionsSmul_mul_eq_zero_of_shortExact {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {S : ShortComplex 𝒳.Modules} (hS : S.ShortExact)
    {r₁ r₂ : R}
    (h₁ : S.X₁.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r₁) = 0)
    (h₂ : S.X₃.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r₂) = 0) :
    S.X₂.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 (r₁ * r₂)) = 0 := by
  let g₁ := Scheme.Modules.baseRingToGlobalSections R 𝒳 r₁
  let g₂ := Scheme.Modules.baseRingToGlobalSections R 𝒳 r₂
  have hzero : S.X₂.globalSectionsSmul g₂ ≫ S.g = 0 := by
    rw [Scheme.Modules.globalSectionsSmul_naturality, h₂, Limits.comp_zero]
  let fk : KernelFork S.g := KernelFork.ofι (S.X₂.globalSectionsSmul g₂) hzero
  let h : S.X₂ ⟶ S.X₁ := hS.fIsKernel.lift fk
  have hfac : h ≫ S.f = S.X₂.globalSectionsSmul g₂ :=
    hS.fIsKernel.fac fk WalkingParallelPair.zero
  calc S.X₂.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 (r₁ * r₂))
      = S.X₂.globalSectionsSmul (g₁ * g₂) := by rw [map_mul]
    _ = S.X₂.globalSectionsSmul g₂ ≫ S.X₂.globalSectionsSmul g₁ :=
        Scheme.Modules.globalSectionsSmul_mul S.X₂ g₁ g₂
    _ = (h ≫ S.f) ≫ S.X₂.globalSectionsSmul g₁ := by rw [hfac]
    _ = h ≫ (S.X₁.globalSectionsSmul g₁ ≫ S.f) := by
        rw [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
    _ = 0 := by rw [h₁, Limits.zero_comp, Limits.comp_zero]

lemma isBaseTorsion_implies_kill_pow {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {𝒬 : 𝒳.Modules} (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧
      𝒬.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections
        (NormedField.valuationSubring K) 𝒳 (π ^ N)) = 0 := by
  let R := NormedField.valuationSubring K
  obtain ⟨r, hr0, hr⟩ := ht
  have hrK : (r : K) ≠ 0 := fun h ↦ hr0 (Subtype.ext h)
  have hr_pos : 0 < ‖(r : K)‖ := norm_pos_iff.mpr hrK
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr_pos hπ1
  let N' : ℕ := max N 1
  have hN'_lt : ‖(π : K)‖ ^ N' < ‖(r : K)‖ := by
    have hle : ‖(π : K)‖ ^ N' ≤ ‖(π : K)‖ ^ N :=
      pow_le_pow_of_le_one (norm_nonneg _) hπ1.le (le_max_left _ _)
    exact hle.trans_lt hN
  let q : R := ⟨(π : K) ^ N' / (r : K), by
    change ‖(π : K) ^ N' / (r : K)‖ ≤ 1
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ hN'_lt.le hr_pos.le⟩
  have hmul : π ^ N' = r * q := by
    apply Subtype.ext
    change (π : K) ^ N' = (r : K) * ((π : K) ^ N' / (r : K))
    field_simp [hrK]
  refine ⟨N', le_max_right _ _, ?_⟩
  rw [hmul, map_mul, Scheme.Modules.globalSectionsSmul_mul, hr, Limits.comp_zero]

/-- Cokernel of `L.obj ◁ f` for an invertible sheaf `L` and monomorphism `f` is isomorphic to
`L.obj ⊗ cokernel f`. -/
noncomputable def cokernelWhiskerLeftIsoEval {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {A B : 𝒳.Modules} (f : A ⟶ B) [Mono f] :
    cokernel (L.obj ◁ f) ≅ L.obj ⊗ cokernel f :=
  let hS := Scheme.Modules.shortExact_map_tensorLeft L.obj
    (TauCeti.cokernelSequence_shortExact f)
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hS.gIsCokernel

@[simp]
lemma cokernelWhiskerLeftIsoEval_inv_fac {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {A B : 𝒳.Modules} (f : A ⟶ B) [Mono f] :
    (L.obj ◁ cokernel.π f) ≫ (cokernelWhiskerLeftIsoEval L f).inv =
      cokernel.π (L.obj ◁ f) := by
  rw [← cancel_mono (cokernelWhiskerLeftIsoEval L f).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact (IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (Scheme.Modules.shortExact_map_tensorLeft L.obj
      (TauCeti.cokernelSequence_shortExact f)).gIsCokernel WalkingParallelPair.one).symm

private noncomputable def cokernelCompLeftIso {C : Type*} [Category C] [Abelian C]
    {A' A B : C} (e : A' ≅ A) (f : A ⟶ B) :
    cokernel (e.hom ≫ f) ≅ cokernel f :=
  HasColimit.isoOfNatIso (parallelPair.ext e (Iso.refl _) (by simp) (by simp))

private noncomputable def cokernelCompRightIso {C : Type*} [Category C] [Abelian C]
    {A B B' : C} (f : A ⟶ B) (e : B ≅ B') :
    cokernel (f ≫ e.hom) ≅ cokernel f :=
  HasColimit.isoOfNatIso (parallelPair.ext (Iso.refl _) e.symm (by simp) (by simp))

private noncomputable def cokernelConjugateIsoEval {C : Type*} [Category C] [Abelian C]
    {A A' B B' : C} (eA : A' ≅ A) (eB : B ≅ B') (f : A ⟶ B) :
    cokernel (eA.hom ≫ f ≫ eB.hom) ≅ cokernel f :=
  HasColimit.isoOfNatIso (parallelPair.ext eA eB.symm (by simp) (by simp))

private noncomputable def cokernelWhiskerRightIsoEval {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {A B : 𝒳.Modules} (f : A ⟶ B) [Mono f] :
    cokernel (f ▷ L.obj) ≅ cokernel f ⊗ L.obj :=
  let hcomm : f ▷ L.obj = (β_ A L.obj).hom ≫ (L.obj ◁ f) ≫ (β_ B L.obj).symm.hom := by
    rw [Iso.symm_hom, ← Category.assoc, ← BraidedCategory.braiding_naturality_left,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  eqToIso (congrArg (fun g : A ⊗ L.obj ⟶ B ⊗ L.obj ↦ cokernel g) hcomm) ≪≫
    cokernelConjugateIsoEval (β_ A L.obj) (β_ B L.obj).symm (L.obj ◁ f) ≪≫
    cokernelWhiskerLeftIsoEval L f ≪≫ β_ L.obj (cokernel f)

private lemma globalSectionsSmul_eq_zero_of_iso {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {A B : 𝒳.Modules} (e : A ≅ B) {r : R}
    (hA : A.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) = 0) :
    B.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) = 0 := by
  rw [← cancel_epi e.hom, ← Scheme.Modules.globalSectionsSmul_naturality, hA,
    Limits.zero_comp, Limits.comp_zero]

lemma globalSectionsSmul_pow_kill_cokernel_invertibleNpowHom {R : Type u} [CommRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒳}
    (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) [Mono Φ] {π : R} {N₀ : ℕ}
    (hkill : (cokernel Φ).globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ N₀)) = 0) :
    ∀ k : ℕ, (cokernel (invertibleNpowHom Φ k)).globalSectionsSmul
        (Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ (k * N₀))) = 0
  | 0 => by
    have h_pi0 : cokernel.π (invertibleNpowHom Φ 0) = 0 := by
      have _ : Epi (invertibleNpowHom Φ 0) :=
        inferInstanceAs (Epi (𝟙 (InvertibleSheaf.trivial 𝒳).obj))
      exact (cancel_epi (invertibleNpowHom Φ 0)).mp (by
        rw [cokernel.condition, Limits.comp_zero])
    rw [← cancel_epi (cokernel.π (invertibleNpowHom Φ 0)),
      ← Scheme.Modules.globalSectionsSmul_naturality, h_pi0,
      Limits.zero_comp, Limits.comp_zero]
  | k + 1 => by
    have ih := globalSectionsSmul_pow_kill_cokernel_invertibleNpowHom Φ hkill k
    have _ : Mono (invertibleNpowHom Φ k) := invertibleNpowHom_mono Φ k
    have _ : Mono (invertibleNpowHom Φ k ▷ 𝒜₁.obj) := mono_whiskerRight_invertible 𝒜₁ _
    have _ : Mono ((𝒜₂.npow k).obj ◁ Φ) := mono_tensorLeft_invertible (𝒜₂.npow k) Φ
    let fL := (npowSuccObjIso 𝒜₁ k).hom ≫ (invertibleNpowHom Φ k ▷ 𝒜₁.obj)
    let fR := ((𝒜₂.npow k).obj ◁ Φ) ≫ (npowSuccObjIso 𝒜₂ k).inv
    have _ : Mono fL := mono_comp _ _
    have _ : Mono fR := mono_comp _ _
    have hS := cokernel_comp_shortExact fL fR
    have hkill_L : (cokernel fL).globalSectionsSmul
        (Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ (k * N₀))) = 0 := by
      let e := cokernelCompLeftIso (npowSuccObjIso 𝒜₁ k)
          (invertibleNpowHom Φ k ▷ 𝒜₁.obj) ≪≫
        cokernelWhiskerRightIsoEval 𝒜₁ (invertibleNpowHom Φ k) ≪≫
        β_ (cokernel (invertibleNpowHom Φ k)) 𝒜₁.obj
      refine globalSectionsSmul_eq_zero_of_iso e.symm ?_
      rw [globalSectionsSmul_tensor_eq_whiskerLeft]
      change (tensorLeft 𝒜₁.obj).map
        ((cokernel (invertibleNpowHom Φ k)).globalSectionsSmul _) = 0
      rw [ih, Functor.map_zero]
    have hkill_R : (cokernel fR).globalSectionsSmul
        (Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ N₀)) = 0 := by
      let e := cokernelCompRightIso ((𝒜₂.npow k).obj ◁ Φ)
          (npowSuccObjIso 𝒜₂ k).symm ≪≫
        cokernelWhiskerLeftIsoEval (𝒜₂.npow k) Φ
      refine globalSectionsSmul_eq_zero_of_iso e.symm ?_
      rw [globalSectionsSmul_tensor_eq_whiskerLeft]
      change (tensorLeft (𝒜₂.npow k).obj).map ((cokernel Φ).globalSectionsSmul _) = 0
      rw [hkill, Functor.map_zero]
    have hcomp := globalSectionsSmul_mul_eq_zero_of_shortExact hS hkill_L hkill_R
    have he_cok : cokernel (invertibleNpowHom Φ (k + 1)) ≅ cokernel (fL ≫ fR) :=
      eqToIso (congrArg
        (fun f : (𝒜₁.npow (k + 1)).obj ⟶ (𝒜₂.npow (k + 1)).obj ↦ cokernel f)
        (invertibleNpowHom_succ Φ k))
    have hres := globalSectionsSmul_eq_zero_of_iso he_cok.symm hcomp
    rwa [← pow_add, ← Nat.succ_mul] at hres

lemma isBaseTorsion_cokernel_invertibleNpowHom {R : Type u} [CommRing R] [IsDomain R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒳}
    (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) [Mono Φ]
    (htΦ : IsBaseTorsion R 𝒳 (cokernel Φ)) (k : ℕ) :
    IsBaseTorsion R 𝒳 (cokernel (invertibleNpowHom Φ k)) := by
  obtain ⟨r, hr0, hr⟩ := htΦ
  refine ⟨r ^ (k * 1), pow_ne_zero _ hr0, ?_⟩
  simpa only [pow_one] using
    globalSectionsSmul_pow_kill_cokernel_invertibleNpowHom Φ (by simpa only [pow_one] using hr) k

private lemma stalkMapLinear_multSectionMor_eq_zero_of_iso {𝒳 : Scheme.{u}} (x : 𝒳)
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤)) {𝒬₁ 𝒬₂ : 𝒳.Modules}
    [𝒬₁.IsQuasicoherent] [𝒬₂.IsQuasicoherent] (e : 𝒬₁ ≅ 𝒬₂)
    (h : stalkMapLinear x (multSectionMor M F 𝒬₁) = 0) :
    stalkMapLinear x (multSectionMor M F 𝒬₂) = 0 :=
  stalkMapLinear_multSectionMor_eq_zero_of_epi x M F e.hom h

private lemma stalkMapLinear_id_eval {Y : Scheme.{u}} (x : Y) (M : Y.Modules) :
    stalkMapLinear x (𝟙 M) = LinearMap.id := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact stalkMapLinear_germ x (𝟙 M) U hxU s

private noncomputable def stalkLinearEquivOfIsoEval {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (e : M ≅ N) : M.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] N.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (stalkMapLinear x e.hom) (stalkMapLinear x e.inv)
    (by rw [stalkMapLinear_comp, e.inv_hom_id, stalkMapLinear_id_eval])
    (by rw [stalkMapLinear_comp, e.hom_inv_id, stalkMapLinear_id_eval])

private noncomputable def tensorStalkLinearEquivEval {Y : Scheme.{u}} (M N : Y.Modules) (x : Y) :
    (M ⊗ N).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      M.presheaf.stalk x ⊗[Y.presheaf.stalk x] N.presheaf.stalk x :=
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let e₁ := stalkLinearEquivOfIsoEval x iso
  let e₂ := SheafOfModules.tensorStalkEquiv Y.sheaf M N x
  { toFun := fun z ↦ e₂ (e₁ z)
    invFun := fun z ↦ e₁.symm (e₂.symm z)
    map_add' := fun a b ↦
      (congrArg e₂ (e₁.map_add a b)).trans (e₂.map_add (e₁ a) (e₁ b))
    map_smul' := fun r a ↦ (congrArg e₂ (e₁.map_smul r a)).trans (e₂.map_smul r (e₁ a))
    left_inv := fun z ↦
      (congrArg e₁.symm (e₂.symm_apply_apply (e₁ z))).trans (e₁.symm_apply_apply z)
    right_inv := fun z ↦
      (congrArg e₂ (e₁.apply_symm_apply (e₂.symm z))).trans (e₂.apply_symm_apply z) }

private lemma stalkMapLinear_eq_stalkMapCommRing_eval {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) :
    (stalkMapLinear x f : M.presheaf.stalk x → N.presheaf.stalk x) =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val := by
  funext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [stalkMapLinear_germ]; erw [PresheafOfModules.stalkMapCommRing_germ]; rfl

private lemma tensorStalkLinearEquivEval_naturality_aux {Y : Scheme.{u}}
    {M M' N N' : SheafOfModules (SheafOfModules.ringCatSheaf Y.sheaf)}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y)
    (m : ↑(TopCat.Presheaf.stalk (M ⊗ N).val.presheaf x)) :
    (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
        (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
          (M'.tensorUnderlyingIso N' ≪≫
            (SheafOfModules.tensorProductIso Y.sheaf M' N').symm).hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m)) =
      TensorProduct.map
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk M'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val)
        (show ↑(TopCat.Presheaf.stalk N.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk N'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val)
        ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x)
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
            (M.tensorUnderlyingIso N ≪≫
              (SheafOfModules.tensorProductIso Y.sheaf M N).symm).hom.val
            m)) := by
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (M ⊗ N).val.presheaf m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  let φ : SheafOfModules.tensorProduct Y.sheaf M N ⟶
      SheafOfModules.tensorProduct Y.sheaf M' N' :=
    (SheafOfModules.tensorProductIso Y.sheaf M N).hom ≫
      (PresheafOfModules.sheafification (𝟙 (SheafOfModules.ringCatSheaf Y.sheaf).obj)).map
        (f.val ⊗ₘ g.val) ≫
      (SheafOfModules.tensorProductIso Y.sheaf M' N').inv
  have hcomp : (f ⊗ₘ g) ≫ iso'.hom = iso.hom ≫ φ := by
    dsimp only [iso, iso', φ, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, SheafOfModules.tensorUnderlyingIso_naturality f g]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hsec :
      iso'.hom.val.app (Opposite.op U) ((f ⊗ₘ g).val.app (Opposite.op U) s) =
        φ.val.app (Opposite.op U) (iso.hom.val.app (Opposite.op U) s) :=
    congrArg (fun k ↦ k.val.app (Opposite.op U) s) hcomp
  have hg1 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x (f ⊗ₘ g).val U hxU s
  have hg2 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso'.hom.val U hxU
    ((f ⊗ₘ g).val.app (Opposite.op U) s)
  have hg3 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso.hom.val U hxU s
  have hg4 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x φ.val U hxU
    (iso.hom.val.app (Opposite.op U) s)
  have h1 :
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) =
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) := by
    refine (congrArg
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val) hg1).trans ?_
    refine hg2.trans ((congrArg
      (TopCat.Presheaf.germ (SheafOfModules.tensorProduct Y.sheaf M' N').val.presheaf U x hxU)
      hsec).trans (hg4.symm.trans ?_))
    exact congrArg (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val) hg3.symm
  refine (congrArg (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x) h1).trans ?_
  exact LinearMap.congr_fun (SheafOfModules.tensorStalkEquiv_naturality Y.sheaf M N x f g)
    (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
      (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s))

private lemma tensorStalkLinearEquivEval_naturality {Y : Scheme.{u}} {M M' N N' : Y.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y) :
    (tensorStalkLinearEquivEval M' N' x).toLinearMap.comp (stalkMapLinear x (f ⊗ₘ g)) =
      (TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)).comp
        (tensorStalkLinearEquivEval M N x).toLinearMap := by
  ext m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  change (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
      (stalkMapLinear x iso'.hom (stalkMapLinear x (f ⊗ₘ g) m)) =
    TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)
      ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x) (stalkMapLinear x iso.hom m))
  have hnat := tensorStalkLinearEquivEval_naturality_aux f g x m
  have hf :
      (show (M.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] M'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val) =
      stalkMapLinear x f := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing_eval x f) z).symm
  have hg :
      (show (N.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] N'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val) =
      stalkMapLinear x g := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing_eval x g) z).symm
  have h1 : stalkMapLinear x (f ⊗ₘ g) m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing_eval x (f ⊗ₘ g)) m
  have h2 : ∀ z, stalkMapLinear x iso'.hom z =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val z :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing_eval x iso'.hom)
  have h3 : stalkMapLinear x iso.hom m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing_eval x iso.hom) m
  erw [h1, h2, h3, ← hf, ← hg]
  exact hnat

private lemma stalkMapLinear_multSectionMor_tensorLeft_eq_zero {𝒳 : Scheme.{u}} (x : 𝒳)
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤)) (L : InvertibleSheaf 𝒳)
    (𝒬 : 𝒳.Modules) [𝒬.IsQuasicoherent]
    (h : stalkMapLinear x (multSectionMor M F 𝒬) = 0) :
    stalkMapLinear x (multSectionMor M F (L.obj ⊗ 𝒬)) = 0 := by
  have _ : (L.obj ⊗ locComp M F 𝒬).IsQuasicoherent := inferInstance
  have _ : Subsingleton ((locComp M F 𝒬).presheaf.stalk x) :=
    stalkMapLinear_locComp_subsingleton x M F 𝒬 h
  have eSt := tensorStalkLinearEquivEval L.obj (locComp M F 𝒬) x
  have _ : Subsingleton ((L.obj ⊗ locComp M F 𝒬).presheaf.stalk x) := by
    have _ : Subsingleton (L.obj.presheaf.stalk x ⊗[𝒳.presheaf.stalk x]
        (locComp M F 𝒬).presheaf.stalk x) := by
      refine ⟨fun a b ↦ ?_⟩
      suffices hz : ∀ t : L.obj.presheaf.stalk x ⊗[𝒳.presheaf.stalk x]
          (locComp M F 𝒬).presheaf.stalk x, t = 0 from (hz a).trans (hz b).symm
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul u v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact eSt.injective.subsingleton
  have eLoc := locCompTensorIso M F L 𝒬
  have _ : Subsingleton ((locComp M F (L.obj ⊗ 𝒬)).presheaf.stalk x) :=
    (stalkMapLinear_injective_of_mono x eLoc.hom).subsingleton
  ext z
  change (stalkMapLinear x (multSectionMor M F (L.obj ⊗ 𝒬))) z = 0
  have hfac : multSectionMor M F (L.obj ⊗ 𝒬) =
      Abelian.factorThruImage (multSectionMor M F (L.obj ⊗ 𝒬)) ≫
        Abelian.image.ι (multSectionMor M F (L.obj ⊗ 𝒬)) := (Abelian.image.fac _).symm
  rw [hfac, ← stalkMapLinear_comp]
  have h0 : stalkMapLinear x
      (Abelian.factorThruImage (multSectionMor M F (L.obj ⊗ 𝒬))) z = 0 :=
    Subsingleton.elim _ _
  simp only [LinearMap.comp_apply, h0, map_zero]

/-- Tensor-power multiplicativity of `valSnapperSheaf` for `locComp` of cokernels:
`valSnapperSheaf ... (locComp M' F' (cokernel (invertibleNpowHom Φ b))) =`
`b * valSnapperSheaf ... (locComp M F (cokernel Φ))`. -/
theorem valSnapperSheaf_locComp_cokernel_npow_left {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒳} (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) [Mono Φ]
    (htΦ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (cokernel Φ))
    (b : ℕ) (M M' : InvertibleSheaf 𝒳)
    (s : Γ(M.obj, ⊤)) (s' : Γ(M'.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳)
    (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus s)
    (hξ_nv' : ξ.1 ∈ M'.obj.nonvanishingLocus s')
    (hη_zero : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M s (cokernel Φ)) = 0)
    (hη_zero' : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M' s' (cokernel (invertibleNpowHom Φ b))) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : 𝒜₁.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₁.obj)
    let _ : 𝒜₂.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₂.obj)
    let _ : (𝒜₁.npow b).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₁.npow b).obj)
    let _ : (𝒜₂.npow b).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₂.npow b).obj)
    let _ : (cokernel Φ).IsCoherent := inferInstance
    let _ : (cokernel (invertibleNpowHom Φ b)).IsCoherent := inferInstance
    let _ : (locComp M s (cokernel Φ)).IsCoherent := isCoherent_locComp M s (cokernel Φ)
    let _ : (locComp M' s' (cokernel (invertibleNpowHom Φ b))).IsCoherent :=
      isCoherent_locComp M' s' (cokernel (invertibleNpowHom Φ b))
    let ht_b := isBaseTorsion_cokernel_invertibleNpowHom Φ htΦ b
    let ht_1 := isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htΦ
    let ht_loc_b := isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_b
    valSnapperSheaf K 𝒳 (X.varietyDim K)
        (locComp M' s' (cokernel (invertibleNpowHom Φ b))) ht_loc_b ℒs =
      (b : ℝ) * valSnapperSheaf K 𝒳 (X.varietyDim K)
        (locComp M s (cokernel Φ)) ht_1 ℒs := by
  intro R _ _ _ _ _ _ _ _ _ ht_b ht_1 ht_loc_b
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  obtain ⟨N₀, hN₀, hkill₀⟩ := isBaseTorsion_implies_kill_pow htΦ hπ0 hπ1
  let _ : HasFiniteBiproducts 𝒳.Modules := .of_hasFiniteProducts
  let 𝒬_pre : Fin (b + 1) → 𝒳.Modules := fun k ↦ cokernel (invertibleNpowHom Φ k.1)
  let 𝒬_fam : Fin (b + 2) → 𝒳.Modules := Fin.snoc 𝒬_pre (cokernel Φ)
  have hcoh_k : ∀ k : ℕ, (cokernel (invertibleNpowHom Φ k)).IsCoherent := fun k ↦ by
    have _ : (𝒜₁.npow k).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₁.npow k).obj)
    have _ : (𝒜₂.npow k).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₂.npow k).obj)
    exact inferInstance
  have hcoh_fam : ∀ i : Fin (b + 2), (𝒬_fam i).IsCoherent := fun i ↦ by
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · dsimp only [𝒬_fam]; rw [Fin.snoc_last]; exact inferInstance
    · dsimp only [𝒬_fam]; rw [Fin.snoc_castSucc]; exact hcoh_k k.1
  have _ : ∀ i, (𝒬_fam i).IsCoherent := hcoh_fam
  let 𝒬_big := biproduct 𝒬_fam
  have _ : 𝒬_big.IsCoherent := isCoherent_biproduct_eval 𝒬_fam
  have _ : (⨁ 𝒬_fam).IsQuasicoherent :=
    (inferInstance : 𝒬_big.IsCoherent).toIsQuasicoherent
  let N_big : ℕ := max b 1 * N₀
  let c_big := Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ N_big)
  have hkill_big : 𝒬_big.globalSectionsSmul c_big = 0 := by
    apply biproduct.hom_ext'
    intro i
    rw [Limits.comp_zero, ← Scheme.Modules.globalSectionsSmul_naturality]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have hlast_eq : 𝒬_fam (Fin.last (b + 1)) = cokernel Φ := by
        dsimp only [𝒬_fam]; exact Fin.snoc_last _ _
      have hnat := Scheme.Modules.globalSectionsSmul_naturality (eqToHom hlast_eq.symm) c_big
      have h0 : (cokernel Φ).globalSectionsSmul c_big = 0 := by
        have hsub : N_big = N₀ + (N_big - N₀) := (Nat.add_sub_of_le
          (Nat.le_mul_of_pos_left N₀ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right b 1)))).symm
        dsimp only [c_big]
        rw [hsub, pow_add, map_mul, Scheme.Modules.globalSectionsSmul_mul, hkill₀,
          Limits.comp_zero]
      have hlast : (𝒬_fam (Fin.last (b + 1))).globalSectionsSmul c_big = 0 := by
        rw [← cancel_epi (eqToHom hlast_eq.symm), ← hnat, h0, Limits.zero_comp,
          Limits.comp_zero]
      rw [hlast, Limits.zero_comp]
    · have hcast_eq : 𝒬_fam k.castSucc = 𝒬_pre k := by
        dsimp only [𝒬_fam]; exact Fin.snoc_castSucc _ _ _
      have hnat := Scheme.Modules.globalSectionsSmul_naturality (eqToHom hcast_eq.symm) c_big
      have h0 : (𝒬_pre k).globalSectionsSmul c_big = 0 := by
        have hle : k.1 * N₀ ≤ N_big :=
          Nat.mul_le_mul_right N₀ (le_trans (Nat.le_of_lt_succ k.2) (le_max_left b 1))
        have hsub : N_big = k.1 * N₀ + (N_big - k.1 * N₀) := (Nat.add_sub_of_le hle).symm
        change (cokernel (invertibleNpowHom Φ k.1)).globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ N_big)) = 0
        rw [hsub, pow_add, map_mul, Scheme.Modules.globalSectionsSmul_mul,
          globalSectionsSmul_pow_kill_cokernel_invertibleNpowHom Φ hkill₀ k.1, Limits.comp_zero]
      have hcast : (𝒬_fam k.castSucc).globalSectionsSmul c_big = 0 := by
        rw [← cancel_epi (eqToHom hcast_eq.symm), ← hnat, h0, Limits.zero_comp,
          Limits.comp_zero]
      rw [hcast, Limits.zero_comp]
  obtain ⟨ℋ, hℋ⟩ := exists_isVeryAmple_of_isProjectiveOver R (X := 𝒳)
  obtain ⟨D, _, F_big, hF_big_nv, hF_big_zero⟩ :=
    exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒳 hℋ hπ0 hπ1 N_big 𝒬_big
      hkill_big ξ.2
  let M_big := ℋ.npow D
  have hη_big_k : ∀ (k : ℕ) (_ : k ≤ b) (η : topSpecialFiberPoints K X 𝒳 h𝒳),
      η ≠ ξ → stalkMapLinear η.1
        (multSectionMor M_big F_big (cokernel (invertibleNpowHom Φ k))) = 0 :=
    fun k hk η hne ↦ by
      let idx : Fin (b + 2) := Fin.castSucc ⟨k, Nat.lt_succ_of_le hk⟩
      have heq : 𝒬_fam idx = cokernel (invertibleNpowHom Φ k) := by
        dsimp only [𝒬_fam, 𝒬_pre, idx]; exact Fin.snoc_castSucc _ _ _
      have hzero_big := hF_big_zero η.1 η.2 (fun h ↦ hne (Subtype.ext h))
      have _ : Epi (biproduct.π 𝒬_fam idx) := inferInstance
      have hzero_idx := stalkMapLinear_multSectionMor_eq_zero_of_epi η.1 M_big F_big
        (biproduct.π 𝒬_fam idx) hzero_big
      exact heq ▸ hzero_idx
  have hη_big_Φ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_big F_big (cokernel Φ)) = 0 := fun η hne ↦ by
    have heq : 𝒬_fam (Fin.last (b + 1)) = cokernel Φ := Fin.snoc_last _ _
    have hzero_big := hF_big_zero η.1 η.2 (fun h ↦ hne (Subtype.ext h))
    have _ : Epi (biproduct.π 𝒬_fam (Fin.last (b + 1))) := inferInstance
    have hzero_last := stalkMapLinear_multSectionMor_eq_zero_of_epi η.1 M_big F_big
      (biproduct.π 𝒬_fam (Fin.last (b + 1))) hzero_big
    exact heq ▸ hzero_last
  have hind : ∀ k : ℕ, k ≤ b →
      let _ := hcoh_k k
      let _ : (locComp M_big F_big (cokernel (invertibleNpowHom Φ k))).IsCoherent :=
        isCoherent_locComp M_big F_big _
      let _ : (locComp M_big F_big (cokernel Φ)).IsCoherent := isCoherent_locComp M_big F_big _
      let ht_k := isBaseTorsion_cokernel_invertibleNpowHom Φ htΦ k
      valSnapperSheaf K 𝒳 (X.varietyDim K)
          (locComp M_big F_big (cokernel (invertibleNpowHom Φ k)))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_k) ℒs =
        (k : ℝ) * valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M_big F_big (cokernel Φ))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htΦ) ℒs := by
    intro k hk _ _ _ ht_k
    induction k with
    | zero =>
      have h_pi0 : cokernel.π (invertibleNpowHom Φ 0) = 0 := by
        have _ : Epi (invertibleNpowHom Φ 0) :=
          inferInstanceAs (Epi (𝟙 (InvertibleSheaf.trivial 𝒳).obj))
        exact (cancel_epi (invertibleNpowHom Φ 0)).mp (by
          rw [cokernel.condition, Limits.comp_zero])
      have hzero_loc : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
          Subsingleton ((locComp M_big F_big (cokernel (invertibleNpowHom Φ 0))).presheaf.stalk
            η.1) := fun η ↦ by
        have hsurj := stalkMapLinear_surjective_of_epi_of_isAffine
          (cokernel.π (invertibleNpowHom Φ 0)) η.1
        have _ : Subsingleton ((cokernel (invertibleNpowHom Φ 0)).presheaf.stalk η.1) := by
          refine ⟨fun a b ↦ ?_⟩
          obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
          rw [h_pi0, stalkMapLinear_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        exact (stalkMapLinear_injective_of_mono η.1 (Abelian.image.ι _)).subsingleton
      have hdim_lt : topologicalKrullDim (specialFiberSupport R
            (locComp M_big F_big (cokernel (invertibleNpowHom Φ 0))) :
              Set (specialFiber R 𝒳)) <
          (X.varietyDim K : WithBot ℕ∞) :=
        topologicalKrullDim_lt_of_miss_topSpecialFiberPoints h𝒳 _ fun z hz hm ↦
          not_nontrivial_iff_subsingleton.mpr (hzero_loc ⟨specialFiberFst R 𝒳 z, hm⟩) hz
      have h0 := valSnapperSheaf_eq_zero_of_dim_lt K 𝒳 (X.varietyDim K)
        (locComp M_big F_big (cokernel (invertibleNpowHom Φ 0)))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_k) ℒs hdim_lt
      simp [h0]
    | succ k ih =>
      have hk_le : k ≤ b := Nat.le_of_succ_le hk
      let _ := hcoh_k k
      have ih' := ih hk_le
      have _ : Mono (invertibleNpowHom Φ k) := invertibleNpowHom_mono Φ k
      have _ : Mono (invertibleNpowHom Φ k ▷ 𝒜₁.obj) :=
        mono_whiskerRight_invertible 𝒜₁ _
      have _ : Mono ((𝒜₂.npow k).obj ◁ Φ) := mono_tensorLeft_invertible (𝒜₂.npow k) Φ
      let fL := (npowSuccObjIso 𝒜₁ k).hom ≫ (invertibleNpowHom Φ k ▷ 𝒜₁.obj)
      let fR := ((𝒜₂.npow k).obj ◁ Φ) ≫ (npowSuccObjIso 𝒜₂ k).inv
      have _ : Mono fL := mono_comp _ _
      have _ : Mono fR := mono_comp _ _
      have hS := cokernel_comp_shortExact fL fR
      let e_succ : cokernel (invertibleNpowHom Φ (k + 1)) ≅ cokernel (fL ≫ fR) :=
        eqToIso (congrArg
          (fun f : (𝒜₁.npow (k + 1)).obj ⟶ (𝒜₂.npow (k + 1)).obj ↦ cokernel f)
          (invertibleNpowHom_succ Φ k))
      let eL : cokernel fL ≅ 𝒜₁.obj ⊗ cokernel (invertibleNpowHom Φ k) :=
        cokernelCompLeftIso (npowSuccObjIso 𝒜₁ k)
            (invertibleNpowHom Φ k ▷ 𝒜₁.obj) ≪≫
          cokernelWhiskerRightIsoEval 𝒜₁ (invertibleNpowHom Φ k) ≪≫
          β_ (cokernel (invertibleNpowHom Φ k)) 𝒜₁.obj
      let eR : cokernel fR ≅ (𝒜₂.npow k).obj ⊗ cokernel Φ :=
        cokernelCompRightIso ((𝒜₂.npow k).obj ◁ Φ) (npowSuccObjIso 𝒜₂ k).symm ≪≫
          cokernelWhiskerLeftIsoEval (𝒜₂.npow k) Φ
      have _ : (𝒜₁.npow k).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₁.npow k).obj)
      have _ : (𝒜₂.npow k).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₂.npow k).obj)
      have _ : ((𝒜₁.npow (k + 1)).obj).IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₁.npow (k + 1)).obj)
      have _ : ((𝒜₂.npow (k + 1)).obj).IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₂.npow (k + 1)).obj)
      have _ : ((𝒜₁.npow k).obj ⊗ 𝒜₁.obj).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) (𝒜₁.npow k) 𝒜₁.obj
      have _ : ((𝒜₂.npow k).obj ⊗ 𝒜₁.obj).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) (𝒜₂.npow k) 𝒜₁.obj
      have _ : ((𝒜₂.npow k).obj ⊗ 𝒜₂.obj).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) (𝒜₂.npow k) 𝒜₂.obj
      have _ : (cokernel fL).IsCoherent := inferInstance
      have _ : (cokernel fR).IsCoherent := inferInstance
      have _ : (cokernel (fL ≫ fR)).IsCoherent := inferInstance
      have _ : (𝒜₁.obj ⊗ cokernel (invertibleNpowHom Φ k)).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) 𝒜₁ _
      have _ : ((𝒜₂.npow k).obj ⊗ cokernel Φ).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) (𝒜₂.npow k) _
      have _ : (locComp M_big F_big (cokernel fL)).IsCoherent := isCoherent_locComp _ _ _
      have _ : (locComp M_big F_big (cokernel fR)).IsCoherent := isCoherent_locComp _ _ _
      have _ : (locComp M_big F_big (cokernel (fL ≫ fR))).IsCoherent :=
        isCoherent_locComp _ _ _
      have _ : (locComp M_big F_big
          (𝒜₁.obj ⊗ cokernel (invertibleNpowHom Φ k))).IsCoherent :=
        isCoherent_locComp _ _ _
      have _ : (locComp M_big F_big ((𝒜₂.npow k).obj ⊗ cokernel Φ)).IsCoherent :=
        isCoherent_locComp _ _ _
      have ht_L : IsBaseTorsion R 𝒳 (cokernel fL) := isBaseTorsion_of_iso eL.symm
        (isBaseTorsion_tensor_invertible 𝒜₁
          (isBaseTorsion_cokernel_invertibleNpowHom Φ htΦ k))
      have ht_R : IsBaseTorsion R 𝒳 (cokernel fR) :=
        isBaseTorsion_of_iso eR.symm (isBaseTorsion_tensor_invertible (𝒜₂.npow k) htΦ)
      have ht_comp := isBaseTorsion_of_shortExact hS ht_L ht_R
      have hη_L : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
          stalkMapLinear η.1 (multSectionMor M_big F_big (cokernel fL)) = 0 := fun η hne ↦
        stalkMapLinear_multSectionMor_eq_zero_of_iso η.1 M_big F_big eL.symm
          (stalkMapLinear_multSectionMor_tensorLeft_eq_zero η.1 M_big F_big 𝒜₁ _
            (hη_big_k k hk_le η hne))
      have hη_R : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
          stalkMapLinear η.1 (multSectionMor M_big F_big (cokernel fR)) = 0 := fun η hne ↦
        stalkMapLinear_multSectionMor_eq_zero_of_iso η.1 M_big F_big eR.symm
          (stalkMapLinear_multSectionMor_tensorLeft_eq_zero η.1 M_big F_big (𝒜₂.npow k) _
            (hη_big_Φ η hne))
      have hη_comp : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
          stalkMapLinear η.1 (multSectionMor M_big F_big (cokernel (fL ≫ fR))) = 0 :=
        fun η hne ↦
          stalkMapLinear_multSectionMor_eq_zero_of_iso η.1 M_big F_big e_succ
            (hη_big_k (k + 1) hk η hne)
      let u_c : cokernel fL ⟶ cokernel (fL ≫ fR) :=
        cokernel.desc fL (fR ≫ cokernel.π (fL ≫ fR))
          ((Category.assoc fL fR (cokernel.π (fL ≫ fR))).symm.trans (cokernel.condition _))
      let v_c : cokernel (fL ≫ fR) ⟶ cokernel fR :=
        cokernel.desc (fL ≫ fR) (cokernel.π fR) (by
          rw [Category.assoc, cokernel.condition, Limits.comp_zero])
      have _ : Mono u_c := hS.mono_f
      have h_add := valSnapperSheaf_locComp_add_of_exact_stalk h𝒳 M_big F_big ξ hF_big_nv
        ht_L ht_comp ht_R hη_L hη_comp hη_R u_c v_c
        (by
          rw [← cancel_epi (cokernel.π fL), ← Category.assoc, cokernel.π_desc, Category.assoc,
            cokernel.π_desc, cokernel.condition, Limits.comp_zero])
        (stalkMapLinear_injective_of_mono ξ.1 u_c)
        (stalkMapLinear_surjective_of_epi_of_isAffine v_c ξ.1)
        (fun y hy ↦ (stalkMapLinear_exact_of_shortExact ξ.1 hS y).mp
          (LinearMap.mem_ker.mp hy)) ℒs
      have h_congr_succ :
          valSnapperSheaf K 𝒳 (X.varietyDim K)
              (locComp M_big F_big (cokernel (invertibleNpowHom Φ (k + 1))))
              (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_k) ℒs =
            valSnapperSheaf K 𝒳 (X.varietyDim K)
              (locComp M_big F_big (cokernel (fL ≫ fR)))
              (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_comp) ℒs :=
        valSnapperSheaf_locComp_congr_of_stalk_bijective h𝒳 M_big F_big ξ hF_big_nv
          ht_k ht_comp (hη_big_k (k + 1) hk) hη_comp e_succ.hom
          ⟨fun a b hab ↦ by
            have := congrArg (stalkMapLinear ξ.1 e_succ.inv) hab
            change (stalkMapLinear ξ.1 e_succ.inv ∘ₗ stalkMapLinear ξ.1 e_succ.hom) a =
              (stalkMapLinear ξ.1 e_succ.inv ∘ₗ stalkMapLinear ξ.1 e_succ.hom) b at this
            rwa [stalkMapLinear_comp, e_succ.hom_inv_id, stalkMapLinear_id] at this,
          fun y ↦ ⟨stalkMapLinear ξ.1 e_succ.inv y, by
            change (stalkMapLinear ξ.1 e_succ.hom ∘ₗ stalkMapLinear ξ.1 e_succ.inv) y = y
            rw [stalkMapLinear_comp, e_succ.inv_hom_id, stalkMapLinear_id]; rfl⟩⟩ ℒs
      have h_congr_L :
          valSnapperSheaf K 𝒳 (X.varietyDim K)
              (locComp M_big F_big (cokernel fL))
              (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_L) ℒs =
            valSnapperSheaf K 𝒳 (X.varietyDim K)
              (locComp M_big F_big (𝒜₁.obj ⊗ cokernel (invertibleNpowHom Φ k)))
              (isBaseTorsion_sub_mono_eval (Abelian.image.ι _)
                (isBaseTorsion_tensor_invertible 𝒜₁
                  (isBaseTorsion_cokernel_invertibleNpowHom Φ htΦ k))) ℒs :=
        valSnapperSheaf_locComp_congr_of_stalk_bijective h𝒳 M_big F_big ξ hF_big_nv
          ht_L (isBaseTorsion_tensor_invertible 𝒜₁
            (isBaseTorsion_cokernel_invertibleNpowHom Φ htΦ k))
          hη_L (fun η hne ↦
            stalkMapLinear_multSectionMor_tensorLeft_eq_zero η.1 M_big F_big 𝒜₁ _
              (hη_big_k k hk_le η hne))
          eL.hom ⟨fun a b hab ↦ by
            have := congrArg (stalkMapLinear ξ.1 eL.inv) hab
            change (stalkMapLinear ξ.1 eL.inv ∘ₗ stalkMapLinear ξ.1 eL.hom) a =
              (stalkMapLinear ξ.1 eL.inv ∘ₗ stalkMapLinear ξ.1 eL.hom) b at this
            rwa [stalkMapLinear_comp, eL.hom_inv_id, stalkMapLinear_id] at this,
          fun y ↦ ⟨stalkMapLinear ξ.1 eL.inv y, by
            change (stalkMapLinear ξ.1 eL.hom ∘ₗ stalkMapLinear ξ.1 eL.inv) y = y
            rw [stalkMapLinear_comp, eL.inv_hom_id, stalkMapLinear_id]; rfl⟩⟩ ℒs
      have h_congr_R :
          valSnapperSheaf K 𝒳 (X.varietyDim K)
              (locComp M_big F_big (cokernel fR))
              (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_R) ℒs =
            valSnapperSheaf K 𝒳 (X.varietyDim K)
              (locComp M_big F_big ((𝒜₂.npow k).obj ⊗ cokernel Φ))
              (isBaseTorsion_sub_mono_eval (Abelian.image.ι _)
                (isBaseTorsion_tensor_invertible (𝒜₂.npow k) htΦ)) ℒs :=
        valSnapperSheaf_locComp_congr_of_stalk_bijective h𝒳 M_big F_big ξ hF_big_nv
          ht_R (isBaseTorsion_tensor_invertible (𝒜₂.npow k) htΦ) hη_R (fun η hne ↦
            stalkMapLinear_multSectionMor_tensorLeft_eq_zero η.1 M_big F_big (𝒜₂.npow k) _
              (hη_big_Φ η hne))
          eR.hom ⟨fun a b hab ↦ by
            have := congrArg (stalkMapLinear ξ.1 eR.inv) hab
            change (stalkMapLinear ξ.1 eR.inv ∘ₗ stalkMapLinear ξ.1 eR.hom) a =
              (stalkMapLinear ξ.1 eR.inv ∘ₗ stalkMapLinear ξ.1 eR.hom) b at this
            rwa [stalkMapLinear_comp, eR.hom_inv_id, stalkMapLinear_id] at this,
          fun y ↦ ⟨stalkMapLinear ξ.1 eR.inv y, by
            change (stalkMapLinear ξ.1 eR.hom ∘ₗ stalkMapLinear ξ.1 eR.inv) y = y
            rw [stalkMapLinear_comp, eR.inv_hom_id, stalkMapLinear_id]; rfl⟩⟩ ℒs
      have h_ten_L := valSnapperSheaf_locComp_tensor_invertible_eq h𝒳 M_big F_big 𝒜₁
        (cokernel (invertibleNpowHom Φ k))
        (isBaseTorsion_cokernel_invertibleNpowHom Φ htΦ k) ℒs
      have h_ten_R := valSnapperSheaf_locComp_tensor_invertible_eq h𝒳 M_big F_big
        (𝒜₂.npow k) (cokernel Φ) htΦ ℒs
      rw [h_congr_succ, h_add, h_congr_L, h_congr_R, h_ten_L, h_ten_R, ih']
      push_cast; ring
  have _ : (locComp M_big F_big (cokernel (invertibleNpowHom Φ b))).IsCoherent :=
    isCoherent_locComp M_big F_big _
  have _ : (locComp M_big F_big (cokernel Φ)).IsCoherent := isCoherent_locComp M_big F_big _
  have hind_b := hind b le_rfl
  have h_indep_L := valSnapperSheaf_locComp_indep_mf h𝒳 M' M_big s' F_big ξ hξ_nv' hF_big_nv
    (cokernel (invertibleNpowHom Φ b)) ht_b hη_zero' (hη_big_k b le_rfl) ℒs
  have h_indep_R := valSnapperSheaf_locComp_indep_mf h𝒳 M M_big s F_big ξ hξ_nv hF_big_nv
    (cokernel Φ) htΦ hη_zero hη_big_Φ ℒs
  rw [h_indep_L, h_indep_R]
  exact hind_b

end CokernelPower

section GlobalAnnihilator

private lemma stalks_zero_of_isAffineOpen_annihilator {𝒳 : Scheme.{u}}
    (𝒦 : 𝒳.Modules) [𝒦.IsQuasicoherent] {W : 𝒳.Opens} (hW : IsAffineOpen W)
    {c : Γ(𝒳, W)} {N : ℕ} (hkill : ∀ m : Γ(𝒦, W), c ^ N • m = 0)
    {x : 𝒳} (hxW : x ∈ W) :
    ∀ q : 𝒦.presheaf.stalk x, (𝒳.presheaf.germ W x hxW (c ^ N)) • q = 0 := by
  let η : W := ⟨x, hxW⟩
  let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf η
  let _ := 𝒦.moduleSectionStalk η
  have _ := 𝒦.isScalarTower_sectionStalk η
  have _ := hW.isLocalization_stalk η
  have hloc := 𝒦.isLocalizedModule_germₗ η hW
  intro q
  obtain ⟨⟨m, t⟩, hmt⟩ := hloc.surj q
  have hmt' : t.1 • q = 𝒦.germₗ η m := hmt
  have h0 : 𝒦.germₗ η (c ^ N • m) = 0 := by rw [hkill m, map_zero]
  rw [map_smul] at h0
  have hc0 : (𝒳.presheaf.germ W x hxW (c ^ N)) • (t.1 • q) = 0 := by
    rw [hmt']; exact h0
  rw [smul_comm] at hc0
  exact ((Module.End.isUnit_iff _).mp (hloc.map_units t)).1 (by
    simpa [Submonoid.smul_def] using hc0)

private lemma zeroLocusIdealSheaf_trivial_one {𝒳 : Scheme.{u}} :
    (InvertibleSheaf.trivial 𝒳).zeroLocusIdealSheaf
      ((InvertibleSheaf.trivialObjIsoUnit 𝒳).inv.app ⊤ (1 : Γ(𝒳, ⊤))) = ⊤ := by
  let one_top : Γ(SheafOfModules.unit 𝒳.ringCatSheaf, ⊤) := (1 : Γ(𝒳, ⊤))
  rw [InvertibleSheaf.zeroLocusIdealSheaf_eq_top_iff, Scheme.Modules.isNowhereVanishing_iff]
  change (InvertibleSheaf.trivial 𝒳).obj.nonvanishingLocus
    ((InvertibleSheaf.trivialObjIsoUnit 𝒳).symm.hom.app ⊤ one_top) = ⊤
  rw [Scheme.Modules.nonvanishingLocus_hom_app
      (InvertibleSheaf.trivialObjIsoUnit 𝒳).symm one_top]
  change Scheme.Modules.nonvanishingLocus (SheafOfModules.unit 𝒳.ringCatSheaf) one_top = ⊤
  rw [Scheme.Modules.nonvanishingLocus_unit one_top, 𝒳.basicOpen_one]

private lemma zeroLocusIdealSheaf_npowSection {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    (u : Γ(L.obj, ⊤)) :
    ∀ N : ℕ, (L.npow N).zeroLocusIdealSheaf (L.npowSection N ⊤ u) =
      (L.zeroLocusIdealSheaf u) ^ N
  | 0 => by
    change (InvertibleSheaf.trivial 𝒳).zeroLocusIdealSheaf (L.npowSection 0 ⊤ u) = _
    rw [InvertibleSheaf.npowSection_zero, pow_zero]
    exact zeroLocusIdealSheaf_trivial_one
  | k + 1 => by
    change (InvertibleSheaf.tensorProduct (L.npow k) L).zeroLocusIdealSheaf
      (L.npowSection (k + 1) ⊤ u) = _
    rw [InvertibleSheaf.npowSection_succ, InvertibleSheaf.zeroLocusIdealSheaf_tmulSection,
      zeroLocusIdealSheaf_npowSection L u k, pow_succ]

private lemma imageIdeal_dualEvaluationHom_npowSection_eq_span {𝒳 : Scheme.{u}}
    (L : InvertibleSheaf 𝒳) {V : 𝒳.Opens}
    (t : _root_.SheafOfModules.free (R := 𝒳.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    (U : 𝒳.affineOpens) (hUV : U.1 ≤ V) (u : Γ(L.obj, ⊤)) :
    ∀ N : ℕ, ((L.npow N).dualEvaluationHom (L.npowSection N ⊤ u)).imageIdeal U.1 =
      Ideal.span {(Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
        (L.obj.presheaf.map U.1.leTop.op u)) ^ N}
  | 0 => by
    rw [← Scheme.Modules.Hom.imageIdealSheaf_ideal, ← InvertibleSheaf.zeroLocusIdealSheaf_def,
      zeroLocusIdealSheaf_npowSection L u 0, pow_zero, pow_zero, Ideal.span_singleton_one]
    change (⊤ : 𝒳.IdealSheafData).ideal U = ⊤
    rw [Scheme.IdealSheafData.ideal_top, Pi.top_apply]
  | k + 1 => by
    rw [← Scheme.Modules.Hom.imageIdealSheaf_ideal, ← InvertibleSheaf.zeroLocusIdealSheaf_def,
      zeroLocusIdealSheaf_npowSection L u (k + 1), pow_succ, Scheme.IdealSheafData.ideal_mul,
      Pi.mul_apply, ← zeroLocusIdealSheaf_npowSection L u k,
      InvertibleSheaf.zeroLocusIdealSheaf_def, Scheme.Modules.Hom.imageIdealSheaf_ideal,
      imageIdeal_dualEvaluationHom_npowSection_eq_span L t U hUV u k,
      L.zeroLocusIdealSheaf_ideal_eq_span t U hUV u,
      Ideal.span_singleton_mul_span_singleton, pow_succ]

/-- For a coherent sheaf `𝒦` on a projective scheme `𝒳` over `Spec R` whose stalk at `η` is
subsingleton, there exist an invertible sheaf `M₀` and a global section `g ∈ Γ(M₀.obj, ⊤)`
nonvanishing at `η` such that `multSectionMor M₀ g 𝒦 = 0` globally. -/
theorem exists_global_annihilator_of_stalk_subsingleton {R : Type u} [CommRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [IsProper (𝒳 ↘ Spec (.of R))]
    {ℋ : InvertibleSheaf 𝒳} (hℋ : ℋ.IsVeryAmple R) (𝒦 : 𝒳.Modules) [𝒦.IsCoherent]
    {η : 𝒳} (hsub : Subsingleton (𝒦.presheaf.stalk η)) :
    ∃ (M₀ : InvertibleSheaf 𝒳) (g : Γ(M₀.obj, ⊤)),
      η ∈ M₀.obj.nonvanishingLocus g ∧ multSectionMor M₀ g 𝒦 = 0 := by
  classical
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : QuasiSeparatedSpace 𝒳 := quasiSeparatedSpace_of_quasiSeparated (𝒳 ↘ Spec (.of R))
  obtain ⟨D₀, _, s₀, hUaff, hηU⟩ :=
    exists_npow_affineOpen_containing_finset_of_isVeryAmple R hℋ {η}
  let L₀ := ℋ.npow D₀
  let U : 𝒳.Opens := L₀.obj.nonvanishingLocus s₀
  have hηU' : η ∈ U := hηU η (Finset.mem_singleton_self η)
  let ηU : U := ⟨η, hηU'⟩
  let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ηU
  let _ := 𝒦.moduleSectionStalk ηU
  have _ := 𝒦.isScalarTower_sectionStalk ηU
  have _ := hUaff.isLocalization_stalk ηU
  have hlocU := 𝒦.isLocalizedModule_germₗ ηU hUaff
  have hfinU : Module.Finite Γ(𝒳, U) Γ(𝒦, U) := 𝒦.finite_sections_of_isAffineOpen U hUaff
  obtain ⟨S, hS⟩ := hfinU.fg_top
  have hkill_S : ∀ s : S, ∃ c ∈ (hUaff.primeIdealOf ηU).asIdeal.primeCompl,
      c • s.1 = (0 : Γ(𝒦, U)) := fun s ↦ by
    have hs0 : 𝒦.germₗ ηU s.1 = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := hlocU.exists_of_eq (x₁ := s.1) (x₂ := 0)
      (by simpa [map_zero] using hs0)
    exact ⟨c.1, c.2, by simpa [Submonoid.smul_def] using hc⟩
  choose c_U hc_mem hc_zero using hkill_S
  let f : Γ(𝒳, U) := ∏ s : S, c_U s
  have hf_mem : f ∈ (hUaff.primeIdealOf ηU).asIdeal.primeCompl :=
    Submonoid.prod_mem _ fun s _ ↦ hc_mem s
  have hη_basic : η ∈ 𝒳.basicOpen f := by
    have hpre : hUaff.primeIdealOf ηU ∈ PrimeSpectrum.basicOpen f :=
      (PrimeSpectrum.mem_basicOpen f _).mpr hf_mem
    rw [← hUaff.fromSpec_preimage_basicOpen f] at hpre
    change hUaff.fromSpec (hUaff.primeIdealOf ηU) ∈ 𝒳.basicOpen f at hpre
    rwa [hUaff.fromSpec_primeIdealOf] at hpre
  have hf_kill_S : ∀ s ∈ S, f • s = (0 : Γ(𝒦, U)) := fun s hs ↦ by
    let s' : S := ⟨s, hs⟩
    have hmul : f = (∏ t ∈ Finset.univ.erase s', c_U t) * c_U s' :=
      (Finset.mul_prod_erase Finset.univ c_U (Finset.mem_univ s')).symm.trans (mul_comm _ _)
    rw [hmul, mul_smul, hc_zero s', smul_zero]
  have hf_kill : ∀ m : Γ(𝒦, U), f • m = 0 := fun m ↦ by
    have hm : m ∈ Submodule.span Γ(𝒳, U) (S : Set Γ(𝒦, U)) := by
      rw [hS]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem s hs => exact hf_kill_S s hs
    | zero => exact smul_zero f
    | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_comm, ha, smul_zero]
  have hsub_basic : ∀ y ∈ 𝒳.basicOpen f, Subsingleton (𝒦.presheaf.stalk y) :=
    fun y hy ↦ by
      have hyU : y ∈ U := 𝒳.basicOpen_le f hy
      let ηy : U := ⟨y, hyU⟩
      let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ηy
      let _ := 𝒦.moduleSectionStalk ηy
      have _ := 𝒦.isScalarTower_sectionStalk ηy
      have _ := hUaff.isLocalization_stalk ηy
      have hlocy := 𝒦.isLocalizedModule_germₗ ηy hUaff
      have hf_not : f ∈ (hUaff.primeIdealOf ηy).asIdeal.primeCompl := by
        have hy' : hUaff.fromSpec (hUaff.primeIdealOf ηy) ∈ 𝒳.basicOpen f := by
          rw [hUaff.fromSpec_primeIdealOf]; exact hy
        change hUaff.primeIdealOf ηy ∈ hUaff.fromSpec ⁻¹ᵁ 𝒳.basicOpen f at hy'
        rw [hUaff.fromSpec_preimage_basicOpen f] at hy'
        exact (PrimeSpectrum.mem_basicOpen f _).mp hy'
      refine ⟨fun a b ↦ ?_⟩
      suffices h0 : ∀ z : 𝒦.presheaf.stalk y, z = 0 from (h0 a).trans (h0 b).symm
      intro z
      obtain ⟨⟨m, t⟩, hmt⟩ := hlocy.surj z
      have hm0 : 𝒦.germₗ ηy (f • m) = 0 := by rw [hf_kill m, map_zero]
      rw [map_smul] at hm0
      have hgm0 : 𝒦.germₗ ηy m = 0 :=
        ((Module.End.isUnit_iff _).mp (hlocy.map_units ⟨f, hf_not⟩)).1 (by
          simpa [Submonoid.smul_def] using hm0)
      rw [hgm0] at hmt
      exact ((Module.End.isUnit_iff _).mp (hlocy.map_units t)).1 (by
        simpa [Submonoid.smul_def] using hmt)
  let t : Γ((InvertibleSheaf.trivial 𝒳).obj, U) :=
    (InvertibleSheaf.trivialObjIsoUnit 𝒳).inv.app U f
  obtain ⟨k, _, u, _, hu_nv⟩ :=
    InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq
      L₀ (InvertibleSheaf.trivial 𝒳) s₀ t
  let M₁ := InvertibleSheaf.tensorPowLeft L₀ (InvertibleSheaf.trivial 𝒳) k
  have hnv_u : M₁.obj.nonvanishingLocus u = 𝒳.basicOpen f := by
    rw [hu_nv]
    exact (Scheme.Modules.nonvanishingLocus_hom_app
      (InvertibleSheaf.trivialObjIsoUnit 𝒳).symm f).trans
      (Scheme.Modules.nonvanishingLocus_unit f)
  have hchart (x : 𝒳) : ∃ W : 𝒳.affineOpens, x ∈ W.1 ∧
      ∃ (T : 𝒳.Opens)
        (_ : _root_.SheafOfModules.free (R := 𝒳.ringCatSheaf.over T) PUnit ≅ M₁.obj.over T),
        W.1 ≤ T := by
    obtain ⟨T, tr, hxT⟩ := Scheme.Modules.exists_mem_trivialization M₁.obj x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWT⟩ :=
      𝒳.isBasis_affineOpens.exists_subset_of_mem_open hxT T.isOpen
    exact ⟨⟨W, hW⟩, hxW, T, tr, hWT⟩
  choose W hxW T tr hWT using hchart
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : 𝒳 ↦ ((W x).1 : Set 𝒳))
    (fun x ↦ (W x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  let coord (i : F) : Γ(𝒳, (W i.1).1) :=
    Scheme.Modules.trivializationCoordinate M₁.obj (tr i.1) (homOfLE (hWT i.1))
      (M₁.obj.presheaf.map (W i.1).1.leTop.op u)
  have hW_kill : ∀ i : F, ∃ N_i : ℕ,
      ∀ m : Γ(𝒦, (W i.1).1), (coord i) ^ N_i • m = 0 := fun i ↦ by
    have hfinW : Module.Finite Γ(𝒳, (W i.1).1) Γ(𝒦, (W i.1).1) :=
      𝒦.finite_sections_of_isAffineOpen (W i.1).1 (W i.1).2
    obtain ⟨SW, hSW⟩ := hfinW.fg_top
    have hpow_gen : ∀ s : SW,
        ∃ n : ℕ, (coord i) ^ n • s.1 = (0 : Γ(𝒦, (W i.1).1)) := fun s ↦ by
      let I_s : Ideal Γ(𝒳, (W i.1).1) :=
        { carrier := {r | r • s.1 = (0 : Γ(𝒦, (W i.1).1))}
          zero_mem' := zero_smul _ _
          add_mem' := fun ha hb ↦ by change (_ + _) • s.1 = 0; rw [add_smul, ha, hb, add_zero]
          smul_mem' := fun r a ha ↦ by change (r * a) • s.1 = 0; rw [mul_smul, ha, smul_zero] }
      have hrad : coord i ∈ I_s.radical := by
        rw [Ideal.radical_eq_sInf]
        refine Ideal.mem_sInf.mpr fun p ⟨hIp, hp⟩ ↦ ?_
        by_contra hnot
        let p_pt : PrimeSpectrum Γ(𝒳, (W i.1).1) := ⟨p, hp⟩
        let y_U := (W i.1).2.fromSpec p_pt
        have hy_basic : y_U ∈ 𝒳.basicOpen (coord i) := by
          have hp_b : p_pt ∈ PrimeSpectrum.basicOpen (coord i) :=
            (PrimeSpectrum.mem_basicOpen (coord i) p_pt).mpr hnot
          rwa [← (W i.1).2.fromSpec_preimage_basicOpen (coord i)] at hp_b
        have hbasic_eq : 𝒳.basicOpen (coord i) = (W i.1).1 ⊓ 𝒳.basicOpen f := by
          rw [← hnv_u, ← Scheme.Modules.nonvanishingLocus_map,
            Scheme.Modules.nonvanishingLocus_eq_basicOpen (tr i.1) (homOfLE (hWT i.1))]
        have hy_Wf : y_U ∈ (W i.1).1 ⊓ 𝒳.basicOpen f := hbasic_eq ▸ hy_basic
        have _ := hsub_basic y_U hy_Wf.2
        let ηy : (W i.1).1 := ⟨y_U, hy_Wf.1⟩
        let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ηy
        let _ := 𝒦.moduleSectionStalk ηy
        have _ := 𝒦.isScalarTower_sectionStalk ηy
        have _ := (W i.1).2.isLocalization_stalk ηy
        have hloc_y := 𝒦.isLocalizedModule_germₗ ηy (W i.1).2
        have hs0 : 𝒦.germₗ ηy s.1 = 0 := Subsingleton.elim _ _
        obtain ⟨t_y, ht_y⟩ := hloc_y.exists_of_eq (x₁ := s.1) (x₂ := 0)
          (by simpa [map_zero] using hs0)
        have h_iso : (W i.1).2.isoSpec.inv p_pt = ηy := Subtype.ext rfl
        have h1 : (W i.1).2.primeIdealOf ηy = p_pt := by
          dsimp only [IsAffineOpen.primeIdealOf]
          rw [← h_iso]
          change ((W i.1).2.isoSpec.inv ≫ (W i.1).2.isoSpec.hom) p_pt = p_pt
          rw [Iso.inv_hom_id]; rfl
        have hp_eq : ((W i.1).2.primeIdealOf ηy).asIdeal = p := congrArg PrimeSpectrum.asIdeal h1
        have ht_mem : t_y.1 ∈ I_s := by simpa [I_s, Submonoid.smul_def] using ht_y
        have hIp' : I_s ≤ ((W i.1).2.primeIdealOf ηy).asIdeal := by rwa [hp_eq]
        exact t_y.2 (hIp' ht_mem)
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
      exact ⟨n, hn⟩
    choose n_s hn_s using hpow_gen
    let N_i : ℕ := Finset.univ.sup n_s
    refine ⟨N_i, fun m ↦ ?_⟩
    have hm : m ∈ Submodule.span Γ(𝒳, (W i.1).1) (SW : Set Γ(𝒦, (W i.1).1)) := by
      rw [hSW]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem s hs =>
      let s' : SW := ⟨s, hs⟩
      have hsub : N_i = (N_i - n_s s') + n_s s' :=
        (Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ s'))).symm
      rw [hsub, pow_add, mul_smul, hn_s s', smul_zero]
    | zero => exact smul_zero _
    | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_comm, ha, smul_zero]
  choose N_i hN_i using hW_kill
  let N : ℕ := Finset.univ.sup N_i + 1
  let M₀ := M₁.npow N
  let g : Γ(M₀.obj, ⊤) := M₁.npowSection N ⊤ u
  refine ⟨M₀, g, ?_, ?_⟩
  · rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos M₁ (Nat.succ_pos _) ⊤ u, hnv_u]
    exact hη_basic
  · have hstalk_zero : ∀ x : 𝒳, stalkMapLinear x (multSectionMor M₀ g 𝒦) = 0 :=
      fun x ↦ by
        obtain ⟨x₀, hx₀F, hxW₀⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
        let i : F := ⟨x₀, hx₀F⟩
        have hxW : x ∈ (W i.1).1 := hxW₀
        have hN_kill_W : ∀ m : Γ(𝒦, (W i.1).1), (coord i) ^ N • m = 0 := fun m ↦ by
          have hle : N_i i ≤ N :=
            Nat.le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_succ _)
          rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hN_i i m, smul_zero]
        have hgerm_kill : ∀ q : 𝒦.presheaf.stalk x,
            (𝒳.presheaf.germ (W i.1).1 x hxW ((coord i) ^ N)) • q = 0 :=
          stalks_zero_of_isAffineOpen_annihilator 𝒦 (W i.1).2 hN_kill_W hxW
        ext z
        simp only [LinearMap.zero_apply]
        let eTensor := tensorStalkLinearEquivEval M₀.dual.obj 𝒦 x
        let eUnit := tensorStalkLinearEquivEval (𝟙_ 𝒳.Modules) 𝒦 x
        have hnat : eUnit (stalkMapLinear x (M₀.dualEvaluationHom g ⊗ₘ 𝟙 𝒦) z) =
            TensorProduct.map (stalkMapLinear x (M₀.dualEvaluationHom g))
              (stalkMapLinear x (𝟙 𝒦)) (eTensor z) := by
          simpa [eTensor, eUnit] using
            LinearMap.congr_fun
              (tensorStalkLinearEquivEval_naturality (M₀.dualEvaluationHom g) (𝟙 𝒦) x) z
        have heq : stalkMapLinear x (multSectionMor M₀ g 𝒦) z =
            (stalkMapLinear x (λ_ 𝒦).hom)
              ((stalkMapLinear x (M₀.dualEvaluationHom g ⊗ₘ 𝟙 𝒦)) z) := by
          change stalkMapLinear x
            ((M₀.dualEvaluationHom g ⊗ₘ 𝟙 𝒦) ≫ (λ_ 𝒦).hom) z = _
          rw [← stalkMapLinear_comp]; rfl
        rw [heq, ← eUnit.symm_apply_apply
            (stalkMapLinear x (M₀.dualEvaluationHom g ⊗ₘ 𝟙 𝒦) z), hnat]
        suffices hz_t : ∀ w :
            M₀.dual.obj.presheaf.stalk x ⊗[𝒳.presheaf.stalk x] 𝒦.presheaf.stalk x,
            (stalkMapLinear x (λ_ 𝒦).hom) (eUnit.symm
              (TensorProduct.map (stalkMapLinear x (M₀.dualEvaluationHom g))
                (stalkMapLinear x (𝟙 𝒦)) w)) = 0 from hz_t (eTensor z)
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul m q =>
          dsimp only [TensorProduct.map_tmul]
          have h_id : stalkMapLinear x (𝟙 𝒦) q = q := by rw [stalkMapLinear_id_eval]; rfl
          rw [h_id]
          obtain ⟨U_m, hxU_m, m₀, hm₀⟩ := M₀.dual.obj.presheaf.exists_germ_eq m
          obtain ⟨_, ⟨V_aff, hV_aff, rfl⟩, hxV, hVU⟩ :=
            𝒳.isBasis_affineOpens.exists_subset_of_mem_open
              (show x ∈ ((U_m ⊓ (W i.1).1 : Opens 𝒳) : Set 𝒳) from ⟨hxU_m, hxW⟩)
              (U_m ⊓ (W i.1).1).isOpen
          have hVU_m : V_aff ≤ U_m := hVU.trans inf_le_left
          have hVW : V_aff ≤ (W i.1).1 := hVU.trans inf_le_right
          let V_open : 𝒳.affineOpens := ⟨V_aff, hV_aff⟩
          have hm₀' : M₀.dual.obj.presheaf.germ V_aff x hxV
              (M₀.dual.obj.presheaf.map (homOfLE hVU_m).op m₀) = m := by
            rw [← hm₀]
            exact ConcreteCategory.congr_hom
              (M₀.dual.obj.presheaf.germ_res (homOfLE hVU_m) x hxV) m₀
          let eD := M₀.dualEvaluationHom g
          let y₀ : Γ(𝒳, V_aff) :=
            eD.app V_aff (M₀.dual.obj.presheaf.map (homOfLE hVU_m).op m₀)
          have him : y₀ ∈ eD.imageIdeal V_aff := by
            rw [Scheme.Modules.Hom.mem_imageIdeal]; exact ⟨_, rfl⟩
          rw [imageIdeal_dualEvaluationHom_npowSection_eq_span M₁ (tr i.1) V_open
            (hVW.trans (hWT i.1)) u N] at him
          obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp him
          have hcoord_res :
              Scheme.Modules.trivializationCoordinate M₁.obj (tr i.1)
                (homOfLE (hVW.trans (hWT i.1)))
                (M₁.obj.presheaf.map (Opens.leTop V_open.1).op u) =
              𝒳.presheaf.map (homOfLE hVW).op (coord i) := by
            have htr := Scheme.Modules.trivializationCoordinate_map M₁.obj (tr i.1)
              (homOfLE (hWT i.1)) (homOfLE hVW) (M₁.obj.presheaf.map (W i.1).1.leTop.op u)
            have hle : homOfLE hVW ≫ Opens.leTop (W i.1).1 = Opens.leTop V_open.1 := rfl
            rw [← hle, op_comp, Functor.map_comp_apply]
            exact htr
          let b1 : Γ(𝟙_ 𝒳.Modules, V_aff) := b
          have hb' : eD.app V_aff (M₀.dual.obj.presheaf.map (homOfLE hVU_m).op m₀) =
              (𝒳.presheaf.map (homOfLE hVW).op ((coord i) ^ N)) • b1 := by
            change y₀ = _ * b
            rw [hb, hcoord_res, map_pow]
          have heD_eq : stalkMapLinear x eD m =
              (𝒳.presheaf.germ (W i.1).1 x hxW ((coord i) ^ N)) •
                ((𝟙_ 𝒳.Modules).presheaf.germ V_aff x hxV b1) := by
            rw [← hm₀', stalkMapLinear_germ, hb',
              (𝟙_ 𝒳.Modules).germ_smul x V_aff hxV _ b1]
            congr 1
            exact ConcreteCategory.congr_hom
              (𝒳.presheaf.germ_res (homOfLE hVW) x hxV) ((coord i) ^ N)
          rw [heD_eq, TensorProduct.smul_tmul, hgerm_kill q, TensorProduct.tmul_zero, map_zero,
            map_zero]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
    ext U_op s_op
    simp only [Scheme.Modules.Hom.zero_app]
    refine TopCat.Presheaf.section_ext ⟨𝒦.presheaf, 𝒦.isSheaf⟩ U_op _ 0 fun x hxU ↦ ?_
    have h1 : 𝒦.presheaf.germ U_op x hxU ((multSectionMor M₀ g 𝒦).app U_op s_op) =
        stalkMapLinear x (multSectionMor M₀ g 𝒦)
          ((M₀.dual.obj ⊗ 𝒦).presheaf.germ U_op x hxU s_op) := by rw [stalkMapLinear_germ]
    rw [h1, hstalk_zero x, LinearMap.zero_apply, map_zero]

end GlobalAnnihilator

section CokernelSub

private noncomputable abbrev snakeInputOfShortExactPair {C : Type*} [Category C] [Abelian C]
    {L₁ L₂ : ShortComplex C} (v₁₂ : L₁ ⟶ L₂)
    (h₁ : L₁.Exact) (hepi : Epi L₁.g) (h₂ : L₂.Exact) (hmono : Mono L₂.f) :
    ShortComplex.SnakeInput C :=
  let L₀ : ShortComplex C := ShortComplex.mk
    (kernel.lift v₁₂.τ₂ (kernel.ι v₁₂.τ₁ ≫ L₁.f) (by
      rw [Category.assoc, ← v₁₂.comm₁₂, ← Category.assoc, kernel.condition, zero_comp]))
    (kernel.lift v₁₂.τ₃ (kernel.ι v₁₂.τ₂ ≫ L₁.g) (by
      rw [Category.assoc, ← v₁₂.comm₂₃, ← Category.assoc, kernel.condition, zero_comp]))
    (by rw [← cancel_mono (kernel.ι v₁₂.τ₃)]; simp [L₁.zero])
  let v₀₁ : L₀ ⟶ L₁ :=
    { τ₁ := kernel.ι v₁₂.τ₁, τ₂ := kernel.ι v₁₂.τ₂
      τ₃ := kernel.ι v₁₂.τ₃
      comm₁₂ := (kernel.lift_ι _ _ _).symm, comm₂₃ := (kernel.lift_ι _ _ _).symm }
  let L₃ : ShortComplex C := ShortComplex.mk
    (cokernel.desc v₁₂.τ₁ (L₂.f ≫ cokernel.π v₁₂.τ₂) (by
      rw [← Category.assoc, v₁₂.comm₁₂, Category.assoc, cokernel.condition, comp_zero]))
    (cokernel.desc v₁₂.τ₂ (L₂.g ≫ cokernel.π v₁₂.τ₃) (by
      rw [← Category.assoc, v₁₂.comm₂₃, Category.assoc, cokernel.condition, comp_zero]))
    (by rw [← cancel_epi (cokernel.π v₁₂.τ₁)]; simp [L₂.zero_assoc])
  let v₂₃ : L₂ ⟶ L₃ :=
    { τ₁ := cokernel.π v₁₂.τ₁, τ₂ := cokernel.π v₁₂.τ₂
      τ₃ := cokernel.π v₁₂.τ₃
      comm₁₂ := cokernel.π_desc _ _ _, comm₂₃ := cokernel.π_desc _ _ _ }
  { L₀ := L₀, L₁ := L₁, L₂ := L₂, L₃ := L₃
    v₀₁ := v₀₁, v₁₂ := v₁₂, v₂₃ := v₂₃
    w₀₂ := by ext <;> exact kernel.condition _
    w₁₃ := by ext <;> exact cokernel.condition _
    h₀ := KernelFork.IsLimit.ofι v₀₁ (by ext <;> exact kernel.condition _)
      (fun {T} f hf ↦
        { τ₁ := kernel.lift v₁₂.τ₁ f.τ₁
            (show f.τ₁ ≫ v₁₂.τ₁ = 0 from congrArg ShortComplex.Hom.τ₁ hf)
          τ₂ := kernel.lift v₁₂.τ₂ f.τ₂
            (show f.τ₂ ≫ v₁₂.τ₂ = 0 from congrArg ShortComplex.Hom.τ₂ hf)
          τ₃ := kernel.lift v₁₂.τ₃ f.τ₃
            (show f.τ₃ ≫ v₁₂.τ₃ = 0 from congrArg ShortComplex.Hom.τ₃ hf)
          comm₁₂ := (cancel_mono (kernel.ι v₁₂.τ₂)).mp
            (((Category.assoc _ _ _).trans
              (congrArg (kernel.lift v₁₂.τ₁ f.τ₁ _ ≫ ·) (kernel.lift_ι _ _ _))).trans
              ((kernel.lift_ι_assoc _ _ _ _).trans (f.comm₁₂.trans
                ((Category.assoc _ _ _).trans
                  (congrArg (T.f ≫ ·) (kernel.lift_ι _ _ _))).symm)))
          comm₂₃ := (cancel_mono (kernel.ι v₁₂.τ₃)).mp
            (((Category.assoc _ _ _).trans
              (congrArg (kernel.lift v₁₂.τ₂ f.τ₂ _ ≫ ·) (kernel.lift_ι _ _ _))).trans
              ((kernel.lift_ι_assoc _ _ _ _).trans (f.comm₂₃.trans
                ((Category.assoc _ _ _).trans
                  (congrArg (T.g ≫ ·) (kernel.lift_ι _ _ _))).symm))) })
      (fun _ _ ↦ by ext <;> exact kernel.lift_ι _ _ _)
      (fun _ _ m hm ↦ ShortComplex.Hom.ext
        ((cancel_mono (kernel.ι v₁₂.τ₁)).mp
          ((congrArg ShortComplex.Hom.τ₁ hm).trans (kernel.lift_ι _ _ _).symm))
        ((cancel_mono (kernel.ι v₁₂.τ₂)).mp
          ((congrArg ShortComplex.Hom.τ₂ hm).trans (kernel.lift_ι _ _ _).symm))
        ((cancel_mono (kernel.ι v₁₂.τ₃)).mp
          ((congrArg ShortComplex.Hom.τ₃ hm).trans (kernel.lift_ι _ _ _).symm)))
    h₃ := CokernelCofork.IsColimit.ofπ v₂₃ (by ext <;> exact cokernel.condition _)
      (fun {T} f hf ↦
        { τ₁ := cokernel.desc v₁₂.τ₁ f.τ₁
            (show v₁₂.τ₁ ≫ f.τ₁ = 0 from congrArg ShortComplex.Hom.τ₁ hf)
          τ₂ := cokernel.desc v₁₂.τ₂ f.τ₂
            (show v₁₂.τ₂ ≫ f.τ₂ = 0 from congrArg ShortComplex.Hom.τ₂ hf)
          τ₃ := cokernel.desc v₁₂.τ₃ f.τ₃
            (show v₁₂.τ₃ ≫ f.τ₃ = 0 from congrArg ShortComplex.Hom.τ₃ hf)
          comm₁₂ := by
            dsimp only [L₃]
            rw [← cancel_epi (cokernel.π v₁₂.τ₁), cokernel.π_desc_assoc,
              cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, f.comm₁₂]
          comm₂₃ := by
            dsimp only [L₃]
            rw [← cancel_epi (cokernel.π v₁₂.τ₂), cokernel.π_desc_assoc,
              cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, f.comm₂₃] })
      (fun _ _ ↦ by ext <;> exact cokernel.π_desc _ _ _)
      (fun _ _ m hm ↦ ShortComplex.Hom.ext
        ((cancel_epi (cokernel.π v₁₂.τ₁)).mp
          ((congrArg ShortComplex.Hom.τ₁ hm).trans (cokernel.π_desc _ _ _).symm))
        ((cancel_epi (cokernel.π v₁₂.τ₂)).mp
          ((congrArg ShortComplex.Hom.τ₂ hm).trans (cokernel.π_desc _ _ _).symm))
        ((cancel_epi (cokernel.π v₁₂.τ₃)).mp
          ((congrArg ShortComplex.Hom.τ₃ hm).trans (cokernel.π_desc _ _ _).symm)))
    L₁_exact := h₁, epi_L₁_g := hepi, L₂_exact := h₂, mono_L₂_f := hmono }

private lemma globalSectionsSmul_whiskerRight {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (A B : 𝒳.Modules) (r : R) :
    (A ⊗ B).globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) =
      (A.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)) ▷ B := by
  let c := Scheme.Modules.baseRingToGlobalSections R 𝒳 r
  have hnat : (A ⊗ B).globalSectionsSmul c ≫ (β_ A B).hom =
      (β_ A B).hom ≫ (B ⊗ A).globalSectionsSmul c :=
    Scheme.Modules.globalSectionsSmul_naturality (β_ A B).hom c
  rw [← cancel_mono (β_ A B).hom, hnat, globalSectionsSmul_tensor_eq_whiskerLeft]
  exact (BraidedCategory.braiding_naturality_left (A.globalSectionsSmul c) B).symm

lemma isBaseTorsion_cokernel_whiskerRight {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {𝒜 𝒞 : InvertibleSheaf 𝒳}
    (u : 𝒜.obj ⟶ 𝒞.obj) [Mono u] (htu : IsBaseTorsion R 𝒳 (cokernel u))
    (M : 𝒳.Modules) : IsBaseTorsion R 𝒳 (cokernel (u ▷ M)) := by
  obtain ⟨r, hr0, hr⟩ := htu
  refine ⟨r, hr0, ?_⟩
  let c := Scheme.Modules.baseRingToGlobalSections R 𝒳 r
  have hS := TauCeti.cokernelSequence_shortExact u
  have hzero : 𝒞.obj.globalSectionsSmul c ≫ cokernel.π u = 0 := by
    rw [Scheme.Modules.globalSectionsSmul_naturality, hr, Limits.comp_zero]
  let φ : 𝒞.obj ⟶ 𝒜.obj :=
    hS.fIsKernel.lift (KernelFork.ofι (𝒞.obj.globalSectionsSmul c) hzero)
  have hfac : φ ≫ u = 𝒞.obj.globalSectionsSmul c :=
    hS.fIsKernel.fac (KernelFork.ofι _ hzero) WalkingParallelPair.zero
  rw [← cancel_epi (cokernel.π (u ▷ M)), ← Scheme.Modules.globalSectionsSmul_naturality,
    globalSectionsSmul_whiskerRight, ← hfac, MonoidalCategory.comp_whiskerRight, Category.assoc,
    cokernel.condition, Limits.comp_zero, Limits.comp_zero]

private lemma shortComplex_exact_delta_factorThruImage {C : Type*} [Category C] [Abelian C]
    {A B D : C} (δ : A ⟶ B) (f : B ⟶ D) (hf : δ ≫ f = 0)
    (hEx : (ShortComplex.mk δ f hf).Exact) :
    (ShortComplex.mk δ (Abelian.factorThruImage f) (by
      rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, hf,
        Limits.zero_comp])).Exact := by
  let S₁ := ShortComplex.mk δ (Abelian.factorThruImage f) (by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, hf,
      Limits.zero_comp])
  let φ : S₁ ⟶ ShortComplex.mk δ f hf :=
    ⟨𝟙 A, 𝟙 B, Abelian.image.ι f, (Category.id_comp _).trans (Category.comp_id _).symm,
      (Category.id_comp _).trans (Abelian.image.fac f).symm⟩
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hEx

private lemma shortComplex_exact_image_g {C : Type*} [Category C] [Abelian C]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0)
    (hEx : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk (Abelian.image.ι f) g (by
      rw [← cancel_epi (Abelian.factorThruImage f), ← Category.assoc, Abelian.image.fac, hfg,
        Limits.comp_zero])).Exact := by
  let S₂ := ShortComplex.mk (Abelian.image.ι f) g (by
    rw [← cancel_epi (Abelian.factorThruImage f), ← Category.assoc, Abelian.image.fac, hfg,
      Limits.comp_zero])
  let φ : ShortComplex.mk f g hfg ⟶ S₂ :=
    ⟨Abelian.factorThruImage f, 𝟙 B, 𝟙 D,
      (Abelian.image.fac f).trans (Category.comp_id _).symm,
      (Category.id_comp _).trans (Category.comp_id _).symm⟩
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hEx

/-- Additivity of `valSnapperSheaf` of `locComp` along a globally short exact sequence `S`. -/
lemma valSnapperSheaf_locComp_add_of_shortExact {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳) (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus F)
    {S : ShortComplex 𝒳.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent]
    [(locComp M F S.X₁).IsCoherent] [(locComp M F S.X₂).IsCoherent]
    [(locComp M F S.X₃).IsCoherent]
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₁)
    (ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₂)
    (ht₃ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 S.X₃)
    (hη₁ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F S.X₁) = 0)
    (hη₂ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F S.X₂) = 0)
    (hη₃ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F S.X₃) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F S.X₂)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₂) ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F S.X₁)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₁) ℒs +
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F S.X₃)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₃) ℒs := by
  have _ := hS.mono_f; have _ := hS.epi_g
  refine valSnapperSheaf_locComp_add_of_exact_stalk h𝒳 M F ξ hξ_nv ht₁ ht₂ ht₃
    hη₁ hη₂ hη₃ S.f S.g S.zero
    (stalkMapLinear_injective_of_mono ξ.1 S.f)
    (stalkMapLinear_surjective_of_epi_of_isAffine S.g ξ.1)
    (fun y hy ↦ LinearMap.mem_range.mpr
      ((stalkMapLinear_exact_of_shortExact ξ.1 hS y).mp (LinearMap.mem_ker.mp hy)))
    ℒs

/-- Along `0 → 𝒥 → E → 𝒬₀ → 0` with `𝒬₀` base-torsion and a monomorphism
`u : 𝒜.obj ⟶ 𝒞.obj` between invertible sheaves with base-torsion cokernel,
`valSnapperSheaf` of `locComp M F (cokernel (u ▷ 𝒥))` equals that of
`locComp M F (cokernel (u ▷ E))`. -/
theorem valSnapperSheaf_locComp_cokernel_sub_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {𝒥 E 𝒬₀ : 𝒳.Modules} [𝒥.IsCoherent] [E.IsCoherent] [𝒬₀.IsCoherent]
    (ι : 𝒥 ⟶ E) (p : E ⟶ 𝒬₀) (hιp : ι ≫ p = 0)
    (hS : (ShortComplex.mk ι p hιp).ShortExact)
    (ht𝒬₀ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬₀)
    (𝒜 𝒞 : InvertibleSheaf 𝒳) (u : 𝒜.obj ⟶ 𝒞.obj) [Mono u] [Mono (u ▷ E)]
    (htu : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (cokernel u))
    (M M' : InvertibleSheaf 𝒳) (s : Γ(M.obj, ⊤)) (s' : Γ(M'.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳)
    (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus s)
    (hξ_nv' : ξ.1 ∈ M'.obj.nonvanishingLocus s')
    (hη_zero : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M s (cokernel (u ▷ 𝒥))) = 0)
    (hη_zero' : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M' s' (cokernel (u ▷ E))) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : 𝒜.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜.obj)
    let _ : 𝒞.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒞.obj)
    let _ : (𝒜.obj ⊗ 𝒥).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒜 𝒥
    let _ : (𝒞.obj ⊗ 𝒥).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒞 𝒥
    let _ : (𝒜.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒜 E
    let _ : (𝒞.obj ⊗ E).IsCoherent := isCoherent_tensor_invertible_proj (R := R) 𝒞 E
    let _ : (cokernel (u ▷ 𝒥)).IsCoherent := inferInstance
    let _ : (cokernel (u ▷ E)).IsCoherent := inferInstance
    let _ : (locComp M s (cokernel (u ▷ 𝒥))).IsCoherent :=
      isCoherent_locComp M s (cokernel (u ▷ 𝒥))
    let _ : (locComp M' s' (cokernel (u ▷ E))).IsCoherent :=
      isCoherent_locComp M' s' (cokernel (u ▷ E))
    let ht_J : IsBaseTorsion R 𝒳 (cokernel (u ▷ 𝒥)) :=
      isBaseTorsion_cokernel_whiskerRight u htu 𝒥
    let ht_E : IsBaseTorsion R 𝒳 (cokernel (u ▷ E)) :=
      isBaseTorsion_cokernel_whiskerRight u htu E
    valSnapperSheaf K 𝒳 (X.varietyDim K)
        (locComp M s (cokernel (u ▷ 𝒥)))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_J) ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K)
        (locComp M' s' (cokernel (u ▷ E)))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_E) ℒs := by
  intro R _ _ _ _ _ _ _ _ _ _ _ ht_J ht_E
  let _ : HasFiniteBiproducts 𝒳.Modules := .of_hasFiniteProducts
  have _ : (𝒜.obj ⊗ 𝒬₀).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜 𝒬₀
  have _ : (𝒞.obj ⊗ 𝒬₀).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒞 𝒬₀
  have _ : (kernel (u ▷ 𝒬₀)).IsCoherent := inferInstance
  have _ : (cokernel (u ▷ 𝒬₀)).IsCoherent := inferInstance
  let IQ := Abelian.image (u ▷ 𝒬₀)
  have _ : IQ.IsCoherent := isCoherent_image_eval (u ▷ 𝒬₀)
  let L₁ : ShortComplex 𝒳.Modules := ShortComplex.mk (𝒜.obj ◁ ι) (𝒜.obj ◁ p) (by
    rw [← MonoidalCategory.whiskerLeft_comp, hιp]
    exact (MonoidalCategory.tensorLeft 𝒜.obj).map_zero _ _)
  let L₂ : ShortComplex 𝒳.Modules := ShortComplex.mk (𝒞.obj ◁ ι) (𝒞.obj ◁ p) (by
    rw [← MonoidalCategory.whiskerLeft_comp, hιp]
    exact (MonoidalCategory.tensorLeft 𝒞.obj).map_zero _ _)
  have hL₁ : L₁.ShortExact := Scheme.Modules.shortExact_map_tensorLeft 𝒜.obj hS
  have hL₂ : L₂.ShortExact := Scheme.Modules.shortExact_map_tensorLeft 𝒞.obj hS
  let v₁₂ : L₁ ⟶ L₂ :=
    { τ₁ := u ▷ 𝒥, τ₂ := u ▷ E, τ₃ := u ▷ 𝒬₀
      comm₁₂ := (MonoidalCategory.whisker_exchange u ι).symm
      comm₂₃ := (MonoidalCategory.whisker_exchange u p).symm }
  let S := snakeInputOfShortExactPair v₁₂ hL₁.exact hL₁.epi_g hL₂.exact hL₂.mono_f
  have _ : Mono S.δ := S.mono_δ (Limits.isZero_kernel_of_mono (u ▷ E))
  have _ : Epi S.L₃.g := by
    have _ := hL₂.epi_g
    have _ : Epi S.v₂₃.τ₃ := inferInstanceAs (Epi (cokernel.π (u ▷ 𝒬₀)))
    exact epi_of_epi_fac S.v₂₃.comm₂₃
  let If := Abelian.image S.L₃.f
  have _ : If.IsCoherent := isCoherent_image_eval S.L₃.f
  let p_f : cokernel (u ▷ 𝒥) ⟶ If := Abelian.factorThruImage S.L₃.f
  let i_f : If ⟶ cokernel (u ▷ E) := Abelian.image.ι S.L₃.f
  have hSδp : S.δ ≫ p_f = 0 := by
    rw [← cancel_mono i_f, Category.assoc, Abelian.image.fac, S.δ_L₃_f, Limits.zero_comp]
  have hSip : i_f ≫ S.L₃.g = 0 := by
    rw [← cancel_epi p_f, ← Category.assoc, Abelian.image.fac, S.L₃.zero, Limits.comp_zero]
  let S₂' : ShortComplex 𝒳.Modules := ShortComplex.mk S.δ p_f hSδp
  let S₃' : ShortComplex 𝒳.Modules := ShortComplex.mk i_f S.L₃.g hSip
  have hS₂' : S₂'.ShortExact :=
    { exact := shortComplex_exact_delta_factorThruImage S.δ S.L₃.f S.δ_L₃_f S.L₂'_exact
      mono_f := inferInstance, epi_g := inferInstance }
  have hS₃' : S₃'.ShortExact :=
    { exact := shortComplex_exact_image_g S.L₃.f S.L₃.g S.L₃.zero S.L₃_exact
      mono_f := inferInstance, epi_g := inferInstance }
  let iQ : IQ ⟶ 𝒞.obj ⊗ 𝒬₀ := Abelian.image.ι (u ▷ 𝒬₀)
  let pQ : 𝒜.obj ⊗ 𝒬₀ ⟶ IQ := Abelian.factorThruImage (u ▷ 𝒬₀)
  let SQ1 : ShortComplex 𝒳.Modules := ShortComplex.mk (kernel.ι (u ▷ 𝒬₀)) pQ
    (by rw [← cancel_mono iQ, Category.assoc, Abelian.image.fac, kernel.condition, zero_comp])
  let SQ2 : ShortComplex 𝒳.Modules := ShortComplex.mk iQ (cokernel.π (u ▷ 𝒬₀))
    (by
      rw [← cancel_epi pQ, ← Category.assoc, Abelian.image.fac, cokernel.condition, comp_zero])
  have hSQ1' : SQ1.ShortExact :=
    { exact := shortComplex_exact_delta_factorThruImage (kernel.ι (u ▷ 𝒬₀)) (u ▷ 𝒬₀)
        (kernel.condition _) (ShortComplex.exact_kernel (u ▷ 𝒬₀))
      mono_f := inferInstance, epi_g := inferInstance }
  have hSQ2' : SQ2.ShortExact :=
    { exact := shortComplex_exact_image_g (u ▷ 𝒬₀) (cokernel.π (u ▷ 𝒬₀))
        (cokernel.condition _) (ShortComplex.exact_cokernel (u ▷ 𝒬₀))
      mono_f := inferInstance, epi_g := inferInstance }
  have htA𝒬 : IsBaseTorsion R 𝒳 (𝒜.obj ⊗ 𝒬₀) :=
    isBaseTorsion_tensor_invertible 𝒜 ht𝒬₀
  have htC𝒬 : IsBaseTorsion R 𝒳 (𝒞.obj ⊗ 𝒬₀) :=
    isBaseTorsion_tensor_invertible 𝒞 ht𝒬₀
  have ht_kerQ : IsBaseTorsion R 𝒳 (kernel (u ▷ 𝒬₀)) :=
    isBaseTorsion_sub_mono_eval (kernel.ι (u ▷ 𝒬₀)) htA𝒬
  have ht_IQ : IsBaseTorsion R 𝒳 IQ := isBaseTorsion_sub_mono_eval iQ htC𝒬
  have ht_cokQ : IsBaseTorsion R 𝒳 (cokernel (u ▷ 𝒬₀)) :=
    isBaseTorsion_cokernel_whiskerRight u htu 𝒬₀
  have ht_If : IsBaseTorsion R 𝒳 If := isBaseTorsion_sub_mono_eval i_f ht_E
  let 𝒬_all := cokernel (u ▷ 𝒥) ⊞ (cokernel (u ▷ E) ⊞ 𝒬₀)
  have ht_all := isBaseTorsion_biprod_eval ht_J (isBaseTorsion_biprod_eval ht_E ht𝒬₀)
  obtain ⟨ℋ, hℋ⟩ := ValSerre.exists_isVeryAmple_of_isProjectiveOver R (X := 𝒳)
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  obtain ⟨N, _, hN_kill⟩ := isBaseTorsion_implies_kill_pow ht_all hπ0 hπ1
  obtain ⟨D, _, F_big, hξ_big, hη_big⟩ :=
    exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒳 hℋ hπ0 hπ1 N 𝒬_all hN_kill ξ.2
  let M_big := ℋ.npow D
  have hη_J := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big biprod.inl
      (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_E := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inl ≫ biprod.inr) (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_Q := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (biprod.inr ≫ biprod.inr) (hη_big η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
  have hη_AQ := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_tensorLeft_eq_zero η.1 M_big F_big 𝒜 𝒬₀ (hη_Q η hne)
  have hη_CQ := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_tensorLeft_eq_zero η.1 M_big F_big 𝒞 𝒬₀ (hη_Q η hne)
  have hη_kerQ := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big
      (kernel.ι (u ▷ 𝒬₀)) (hη_AQ η hne)
  have hη_IQ := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big iQ (hη_CQ η hne)
  have hη_cokQ := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_epi η.1 M_big F_big
      (cokernel.π (u ▷ 𝒬₀)) (hη_CQ η hne)
  have hη_If := fun (η : topSpecialFiberPoints K X 𝒳 h𝒳) (hne : η ≠ ξ) ↦
    stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_big F_big i_f (hη_E η hne)
  have _ : (locComp M_big F_big (cokernel (u ▷ 𝒥))).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (cokernel (u ▷ E))).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (𝒜.obj ⊗ 𝒬₀)).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (𝒞.obj ⊗ 𝒬₀)).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (kernel (u ▷ 𝒬₀))).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big IQ).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big (cokernel (u ▷ 𝒬₀))).IsCoherent := isCoherent_locComp _ _ _
  have _ : (locComp M_big F_big If).IsCoherent := isCoherent_locComp _ _ _
  have hQ_eq :=
    (valSnapperSheaf_locComp_tensor_invertible_eq
      h𝒳 M_big F_big 𝒜 𝒬₀ ht𝒬₀ ℒs).trans
      (valSnapperSheaf_locComp_tensor_invertible_eq
        h𝒳 M_big F_big 𝒞 𝒬₀ ht𝒬₀ ℒs).symm
  have hQ_add1 := valSnapperSheaf_locComp_add_of_shortExact h𝒳 M_big F_big ξ hξ_big
    hSQ1' ht_kerQ htA𝒬 ht_IQ hη_kerQ hη_AQ hη_IQ ℒs
  have hQ_add2 := valSnapperSheaf_locComp_add_of_shortExact h𝒳 M_big F_big ξ hξ_big
    hSQ2' ht_IQ htC𝒬 ht_cokQ hη_IQ hη_CQ hη_cokQ ℒs
  have hJ_add := valSnapperSheaf_locComp_add_of_shortExact h𝒳 M_big F_big ξ hξ_big hS₂'
    ht_kerQ ht_J ht_If hη_kerQ hη_J hη_If ℒs
  have hE_add := valSnapperSheaf_locComp_add_of_shortExact h𝒳 M_big F_big ξ hξ_big hS₃'
    ht_If ht_E ht_cokQ hη_If hη_E hη_cokQ ℒs
  have hJE_big :
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M_big F_big (cokernel (u ▷ 𝒥)))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_J) ℒs =
        valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M_big F_big (cokernel (u ▷ E)))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_E) ℒs := by
    dsimp only [SQ1, SQ2] at hQ_add1 hQ_add2; linarith
  have hind_J := valSnapperSheaf_locComp_indep_mf h𝒳 M M_big s F_big ξ hξ_nv hξ_big
    (cokernel (u ▷ 𝒥)) ht_J hη_zero hη_J ℒs
  have hind_E := valSnapperSheaf_locComp_indep_mf h𝒳 M' M_big s' F_big ξ hξ_nv' hξ_big
    (cokernel (u ▷ E)) ht_E hη_zero' hη_E ℒs
  exact hind_J.trans (hJE_big.trans hind_E.symm)

end CokernelSub

end AlgebraicGeometry.CokernelBound
