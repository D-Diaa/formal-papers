module

public import PaperLib.RingTheory.FinitisticDimension.Basic
public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Localization.Away.Presentation
public import TauCeti.RingTheory.Regular.ProjectiveDimension

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Module.Projective.Quotient
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import TauCeti.RingTheory.QuotSMulTop

/-!
# Regular-Element Shift for Projective and Flat Dimensions

This module establishes the regular-element change-of-rings shift for projective and flat
dimensions (`ModuleCat.projectiveDimension_of_isScalarTower_quotient` and
`Module.flatDimension_of_isScalarTower_quotient`) together with the resulting lower bounds for
`Ring.finitisticProjectiveDimension` and `Ring.finitisticFlatDimension` of quotients `T ⧸ (c)`
and formal power series rings `R⟦X⟧`.

## Main declarations

* `Module.not_flat_of_smul_eq_zero_of_mem_nonZeroDivisors`,
  `Module.hasFlatDimensionLE_one_of_flat_quotient`,
  `Module.hasFlatDimensionLE_of_isScalarTower_quotient`,
  `Module.hasFlatDimensionLE_quotient_smul_top`,
  `ModuleCat.hasProjectiveDimensionLE_quotient_of_succ`,
  `Module.hasFlatDimensionLE_quotient_of_succ`,
  `ModuleCat.projectiveDimension_of_isScalarTower_quotient`,
  `Module.flatDimension_of_isScalarTower_quotient`: regular-element shift for projective and flat
  dimensions.
* `Ring.finitisticProjectiveDimension_quotient_add_one_le`,
  `Ring.finitisticFlatDimension_quotient_add_one_le`,
  `Ring.finitisticProjectiveDimension_add_one_le_powerSeries`,
  `Ring.finitisticFlatDimension_add_one_le_powerSeries`: lower bounds
  `FPD(T / cT) + 1 ≤ FPD(T)`, `FFD(T / cT) + 1 ≤ FFD(T)`, and `FPD(R) + 1 ≤ FPD(R⟦X⟧)`,
  `FFD(R) + 1 ≤ FFD(R⟦X⟧)`.
-/

@[expose] public section

universe v u

open CategoryTheory Ideal LinearMap Submodule TensorProduct
open scoped Pointwise PowerSeries

/-! ### Regular-element shift for projective and flat dimensions -/

section RegularShift

variable {T : Type u} [CommRing T] {c : T}

/-- A nontrivial `T`-module annihilated by a nonzerodivisor `c ∈ nonZeroDivisors T` cannot be flat
over `T`. -/
theorem Module.not_flat_of_smul_eq_zero_of_mem_nonZeroDivisors (hc : c ∈ nonZeroDivisors T)
    {M : Type v} [AddCommGroup M] [Module T M] [Nontrivial M] (hkill : ∀ m : M, c • m = 0) :
    ¬ Module.Flat T M := by
  intro hFlat
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm ((Module.Flat.isSMulRegular_of_nonZeroDivisors (M := M) hc).right_eq_zero_of_smul
    (hkill m))

private noncomputable def tensorQuotSMulEquiv {I : Ideal T} (X : Type*) [AddCommGroup X]
    [Module T X] (F : Type v) [AddCommGroup F] [Module T F] [Module (T ⧸ I) F]
    [IsScalarTower T (T ⧸ I) F] :
    X ⊗[T] F ≃ₗ[T] (X ⧸ I • (⊤ : Submodule T X)) ⊗[T ⧸ I] F :=
  (TensorProduct.comm T X F).trans <|
    ((AlgebraTensorModule.cancelBaseChange T (T ⧸ I) (T ⧸ I) F X).restrictScalars T).symm.trans <|
      ((TensorProduct.comm (T ⧸ I) F ((T ⧸ I) ⊗[T] X)).restrictScalars T).trans <|
        (LinearEquiv.rTensor F ((quotTensorEquivQuotSMul X I).extendScalarsOfSurjective
          (Ideal.Quotient.mk_surjective (I := I)))).restrictScalars T

private theorem tensorQuotSMulEquiv_tmul {I : Ideal T} (X : Type*) [AddCommGroup X] [Module T X]
    (F : Type v) [AddCommGroup F] [Module T F] [Module (T ⧸ I) F] [IsScalarTower T (T ⧸ I) F]
    (x : X) (f : F) :
    tensorQuotSMulEquiv X F (x ⊗ₜ[T] f) = Submodule.Quotient.mk x ⊗ₜ[T ⧸ I] f := by
  change (quotTensorEquivQuotSMul X I ((1 : T ⧸ I) ⊗ₜ[T] x)) ⊗ₜ[T ⧸ I] f = _
  rw [quotTensorEquivQuotSMul_mk_one_tmul]

private theorem rTensor_quotientModule_injective_of_isSMulRegular
    {F : Type v} [AddCommGroup F] [Module T F] [Module (T ⧸ Ideal.span {c}) F]
    [IsScalarTower T (T ⧸ Ideal.span {c}) F] [Module.Flat (T ⧸ Ideal.span {c}) F]
    {A B Q : Type*} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
    [AddCommGroup Q] [Module T Q]
    {i : A →ₗ[T] B} {q : B →ₗ[T] Q} (hi : Function.Injective i)
    (hex : Function.Exact i q) (hQreg : IsSMulRegular Q c) :
    Function.Injective (i.rTensor F) := by
  let I : Ideal T := Ideal.span {c}
  have hinjBar : Function.Injective (I.mapQSMulTop i) :=
    Ideal.mapQSMulTop_span_singleton_injective hex hi hQreg
  let iBar : (A ⧸ I • (⊤ : Submodule T A)) →ₗ[T ⧸ I] (B ⧸ I • (⊤ : Submodule T B)) :=
    (I.mapQSMulTop i).extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := I))
  have hFlat_inj : Function.Injective (iBar.rTensor F) :=
    Module.Flat.rTensor_preserves_injective_linearMap iBar hinjBar
  have hcomm : ∀ z : A ⊗[T] F,
      tensorQuotSMulEquiv B F (i.rTensor F z) = iBar.rTensor F (tensorQuotSMulEquiv A F z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a f =>
      rw [rTensor_tmul, tensorQuotSMulEquiv_tmul, tensorQuotSMulEquiv_tmul, rTensor_tmul]
      exact congrArg (· ⊗ₜ[T ⧸ I] f) (by
        change Submodule.Quotient.mk (i a) = I.mapQSMulTop i (Submodule.Quotient.mk a)
        rw [Ideal.mapQSMulTop_mk])
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  intro x y hxy
  apply (tensorQuotSMulEquiv (I := I) A F).injective
  apply hFlat_inj
  rw [← hcomm, ← hcomm, hxy]

/-- A flat module over `T ⧸ Ideal.span {c}` (for `c ∈ nonZeroDivisors T`) has flat dimension at
most `1` as a `T`-module. -/
theorem Module.hasFlatDimensionLE_one_of_flat_quotient [Small.{v} T] (hc : c ∈ nonZeroDivisors T)
    (F : Type v) [AddCommGroup F] [Module T F] [Module (T ⧸ Ideal.span {c}) F]
    [IsScalarTower T (T ⧸ Ideal.span {c}) F] [Module.Flat (T ⧸ Ideal.span {c}) F] :
    Module.HasFlatDimensionLE T F 1 := by
  let G : Type v := F →₀ Shrink.{v} T
  let eSh : Shrink.{v} T ≃ₗ[T] T := Shrink.linearEquiv.{v} T T
  let p : G →ₗ[T] F :=
    (Finsupp.linearCombination T _root_.id).comp (Finsupp.mapRange.linearEquiv eSh).toLinearMap
  have hp : Function.Surjective p := fun x ↦ by
    obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective T Function.surjective_id x
    exact ⟨(Finsupp.mapRange.linearEquiv eSh).symm y, by
      change Finsupp.linearCombination T _root_.id
        ((Finsupp.mapRange.linearEquiv eSh) ((Finsupp.mapRange.linearEquiv eSh).symm y)) = x
      rw [LinearEquiv.apply_symm_apply, hy]⟩
  have hGproj : Module.Projective T G :=
    Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eSh).symm
  have hGflat : Module.Flat T G := Module.Flat.of_projective
  refine (Module.hasFlatDimensionLE_succ_iff_ker p hp 0).mpr ?_
  rw [Module.hasFlatDimensionLE_zero_iff, Module.Flat.iff_rTensor_injective']
  intro J
  let K := LinearMap.ker p
  let PJ := J →₀ T
  let qJ : PJ →ₗ[T] J := Finsupp.linearCombination T _root_.id
  have hqJ : Function.Surjective qJ := Finsupp.linearCombination_surjective T Function.surjective_id
  let RJ := LinearMap.ker qJ
  have hPJflat : Module.Flat T PJ := inferInstance
  have hTreg : IsSMulRegular T c := fun a b hab ↦
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hc).1 (a - b)
      (by
        rw [mul_sub]
        exact sub_eq_zero.mpr (by simpa [smul_eq_mul] using hab)))
  have hJreg : IsSMulRegular J c := hTreg.submodule J
  have hRJ_F_inj : Function.Injective (RJ.subtype.rTensor F) :=
    rTensor_quotientModule_injective_of_isSMulRegular (Submodule.injective_subtype RJ)
      (LinearMap.exact_subtype_ker_map qJ) hJreg
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hv0 : (K.subtype.lTensor J) u = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := G) J.subtype
      (Submodule.injective_subtype J)
    have hcomm : (J.subtype.rTensor G) ((K.subtype.lTensor J) u) =
        (K.subtype.lTensor T) ((J.subtype.rTensor K) u) := by
      change ((J.subtype.rTensor G).comp (K.subtype.lTensor J)) u =
        ((K.subtype.lTensor T).comp (J.subtype.rTensor K)) u
      congr 1; ext j k; simp
    rw [hcomm, hu, map_zero, map_zero]
  obtain ⟨u', rfl⟩ := LinearMap.rTensor_surjective K hqJ u
  have hu'G : (qJ.rTensor G) ((K.subtype.lTensor PJ) u') = 0 := by
    have hcomm : (qJ.rTensor G) ((K.subtype.lTensor PJ) u') =
        (K.subtype.lTensor J) ((qJ.rTensor K) u') := by
      change ((qJ.rTensor G).comp (K.subtype.lTensor PJ)) u' =
        ((K.subtype.lTensor J).comp (qJ.rTensor K)) u'
      congr 1; ext x k; simp
    rw [hcomm, hv0]
  obtain ⟨w, hw⟩ := (rTensor_exact G (LinearMap.exact_subtype_ker_map qJ) hqJ _).mp hu'G
  have hwF : (RJ.subtype.rTensor F) ((p.lTensor RJ) w) = 0 := by
    have hcomm1 : (RJ.subtype.rTensor F) ((p.lTensor RJ) w) =
        (p.lTensor PJ) ((RJ.subtype.rTensor G) w) := by
      change ((RJ.subtype.rTensor F).comp (p.lTensor RJ)) w =
        ((p.lTensor PJ).comp (RJ.subtype.rTensor G)) w
      congr 1; ext r g; simp
    rw [hcomm1, hw, ← LinearMap.lTensor_comp_apply]
    have : p.comp K.subtype = 0 := by ext k; exact k.2
    rw [this, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hwF0 : (p.lTensor RJ) w = 0 := hRJ_F_inj (hwF.trans (map_zero _).symm)
  obtain ⟨w', rfl⟩ := (_root_.lTensor_exact RJ (LinearMap.exact_subtype_ker_map p) hp w).mp hwF0
  have hu'w' : (K.subtype.lTensor PJ) (u' - (RJ.subtype.rTensor K) w') = 0 := by
    rw [map_sub, ← hw]
    have hcomm2 : (K.subtype.lTensor PJ) ((RJ.subtype.rTensor K) w') =
        (RJ.subtype.rTensor G) ((K.subtype.lTensor RJ) w') := by
      change ((K.subtype.lTensor PJ).comp (RJ.subtype.rTensor K)) w' =
        ((RJ.subtype.rTensor G).comp (K.subtype.lTensor RJ)) w'
      congr 1; ext r k; simp
    rw [hcomm2, sub_self]
  have heq : u' = (RJ.subtype.rTensor K) w' := sub_eq_zero.mp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := PJ) K.subtype
      (Submodule.injective_subtype K) (hu'w'.trans (map_zero _).symm))
  rw [heq, ← LinearMap.rTensor_comp_apply]
  have : qJ.comp RJ.subtype = 0 := LinearMap.ext fun r ↦ r.2
  rw [this, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- **Change of rings for flat dimension (upper bound)**: if `c ∈ nonZeroDivisors T` and `M` is a
`T ⧸ Ideal.span {c}`-module of flat dimension at most `n`, then `M` has flat dimension at most
`n + 1` over `T`. -/
theorem Module.hasFlatDimensionLE_of_isScalarTower_quotient [Small.{v} T]
    (hc : c ∈ nonZeroDivisors T) (n : ℕ) (M : Type v) [AddCommGroup M] [Module T M]
    [Module (T ⧸ Ideal.span {c}) M] [IsScalarTower T (T ⧸ Ideal.span {c}) M]
    (hM : Module.HasFlatDimensionLE (T ⧸ Ideal.span {c}) M n) :
    Module.HasFlatDimensionLE T M (n + 1) := by
  induction n generalizing M with
  | zero =>
    have : Module.Flat (T ⧸ Ideal.span {c}) M := Module.hasFlatDimensionLE_zero_iff.mp hM
    exact Module.hasFlatDimensionLE_one_of_flat_quotient hc M
  | succ n ih =>
    obtain ⟨F, hAG, hModQ, f, hFflat, hf_surj, hker⟩ := hM
    let : Module T F := Module.compHom F (algebraMap T (T ⧸ Ideal.span {c}))
    have : IsScalarTower T (T ⧸ Ideal.span {c}) F :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have hF1 : Module.HasFlatDimensionLE T F 1 :=
      Module.hasFlatDimensionLE_one_of_flat_quotient hc F
    let fT : F →ₗ[T] M := f.restrictScalars T
    let : Module T (LinearMap.ker f) :=
      Module.compHom (LinearMap.ker f) (algebraMap T (T ⧸ Ideal.span {c}))
    have : IsScalarTower T (T ⧸ Ideal.span {c}) (LinearMap.ker f) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have hkerT : Module.HasFlatDimensionLE T (LinearMap.ker f) (n + 1) := ih _ hker
    let iK : LinearMap.ker f →ₗ[T] F := (LinearMap.ker f).subtype.restrictScalars T
    exact Module.HasFlatDimensionLE.of_exact_right (R := T) (f := iK) (g := fT)
      (Submodule.injective_subtype _) hf_surj (LinearMap.exact_subtype_ker_map f)
      hkerT (Module.hasFlatDimensionLE_of_le (by omega) hF1)

/-- **Change of rings for flat dimension, by reduction**: if `c ∈ nonZeroDivisors T` is regular on a
`T`-module `M` of flat dimension at most `n`, then `M ⧸ Ideal.span {c} • ⊤` has flat dimension at
most `n` over `T ⧸ Ideal.span {c}`. -/
theorem Module.hasFlatDimensionLE_quotient_smul_top [Small.{v} T] (hc : c ∈ nonZeroDivisors T)
    (n : ℕ) (M : Type v) [AddCommGroup M] [Module T M] (hMreg : IsSMulRegular M c)
    (hM : Module.HasFlatDimensionLE T M n) :
    Module.HasFlatDimensionLE (T ⧸ Ideal.span {c})
      (M ⧸ Ideal.span {c} • (⊤ : Submodule T M)) n := by
  let I : Ideal T := Ideal.span {c}
  have : Small.{v} (T ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  induction n generalizing M with
  | zero =>
    have : Module.Flat T M := Module.hasFlatDimensionLE_zero_iff.mp hM
    exact Module.hasFlatDimensionLE_zero_iff.mpr (Module.Flat.quotient_smul_top I)
  | succ n ih =>
    obtain ⟨F, hAG, hModT, f, hFflat, hf_surj, hker⟩ := hM
    have hFreg : IsSMulRegular F c := Module.Flat.isSMulRegular_of_nonZeroDivisors hc
    have hkerReg : IsSMulRegular (LinearMap.ker f) c := hFreg.submodule (LinearMap.ker f)
    have hkerBar : Module.HasFlatDimensionLE (T ⧸ I)
        ((LinearMap.ker f) ⧸ I • (⊤ : Submodule T (LinearMap.ker f))) n := ih _ hkerReg hker
    have hFQflat : Module.Flat (T ⧸ I) (F ⧸ I • (⊤ : Submodule T F)) :=
      Module.Flat.quotient_smul_top I
    have hex := I.mapQSMulTop_exact (LinearMap.exact_subtype_ker_map f) hf_surj
    have hinj := Ideal.mapQSMulTop_span_singleton_injective (LinearMap.exact_subtype_ker_map f)
      (Submodule.injective_subtype _) hMreg
    have hsurj := I.mapQSMulTop_surjective hf_surj
    let iBar : ((LinearMap.ker f) ⧸ I • (⊤ : Submodule T (LinearMap.ker f))) →ₗ[T ⧸ I]
        (F ⧸ I • (⊤ : Submodule T F)) :=
      (I.mapQSMulTop (LinearMap.ker f).subtype).extendScalarsOfSurjective
        (Ideal.Quotient.mk_surjective (I := I))
    let fBar : (F ⧸ I • (⊤ : Submodule T F)) →ₗ[T ⧸ I] (M ⧸ I • (⊤ : Submodule T M)) :=
      (I.mapQSMulTop f).extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := I))
    let eKerMap : ((LinearMap.ker f) ⧸ I • (⊤ : Submodule T (LinearMap.ker f))) →ₗ[T ⧸ I]
        LinearMap.ker fBar :=
      { toFun := fun x ↦ ⟨iBar x, hex.apply_apply_eq_zero x⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add iBar _ _)
        map_smul' := fun r x ↦ Subtype.ext (map_smul iBar r x) }
    let eKer : ((LinearMap.ker f) ⧸ I • (⊤ : Submodule T (LinearMap.ker f))) ≃ₗ[T ⧸ I]
        LinearMap.ker fBar :=
      LinearEquiv.ofBijective eKerMap
        ⟨fun x y h ↦ hinj (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hex y).mp hy; ⟨x, Subtype.ext hx⟩⟩
    exact (Module.hasFlatDimensionLE_succ_iff_ker fBar hsurj n).mpr
      ((Module.hasFlatDimensionLE_congr eKer n).mp hkerBar)

/-- Key lifted-syzygy exact sequence over `T ⧸ Ideal.span {c}`: given a surjection
`q : P →ₗ[T ⧸ (c)] M` and a surjection `π : G →ₗ[T] P` from a `T`-module `G` on which `c` is
regular, let `p = q ∘ π : G →ₗ[T] M`. Then there is a short exact sequence of
`T ⧸ Ideal.span {c}`-modules `0 → M → (ker p) ⧸ c (ker p) → ker (q ∘ π̄) → 0`. -/
private theorem exact_quotient_lifted_ker
    {G P M : Type v} [AddCommGroup G] [Module T G] (hGreg : IsSMulRegular G c)
    [AddCommGroup P] [Module T P] [Module (T ⧸ Ideal.span {c}) P]
    [IsScalarTower T (T ⧸ Ideal.span {c}) P]
    [AddCommGroup M] [Module T M] [Module (T ⧸ Ideal.span {c}) M]
    [IsScalarTower T (T ⧸ Ideal.span {c}) M]
    (π : G →ₗ[T] P) (hπ : Function.Surjective π)
    (q : P →ₗ[T ⧸ Ideal.span {c}] M) (hq : Function.Surjective q)
    (p : G →ₗ[T] M) (hp_apply : ∀ g, p g = q (π g))
    (πBar : (G ⧸ Ideal.span {c} • (⊤ : Submodule T G)) →ₗ[T ⧸ Ideal.span {c}] P)
    (hπBar_mk : ∀ g, πBar (Submodule.Quotient.mk g) = π g) :
    let I : Ideal T := Ideal.span {c}
    let pBar : (G ⧸ I • (⊤ : Submodule T G)) →ₗ[T ⧸ I] M := q.comp πBar
    ∃ (ι : M →ₗ[T ⧸ I] ((LinearMap.ker p) ⧸ I • (⊤ : Submodule T (LinearMap.ker p))))
      (ρ : ((LinearMap.ker p) ⧸ I • (⊤ : Submodule T (LinearMap.ker p))) →ₗ[T ⧸ I]
        LinearMap.ker pBar),
      Function.Injective ι ∧ Function.Surjective ρ ∧ Function.Exact ι ρ ∧
      Function.Surjective πBar := by
  intro I pBar
  have hπBar : Function.Surjective πBar := fun x ↦ by
    obtain ⟨g, rfl⟩ := hπ x
    exact ⟨Submodule.Quotient.mk g, hπBar_mk g⟩
  let K := LinearMap.ker p
  have hc_killP : ∀ x : P, c • x = 0 := fun x ↦ by
    rw [← algebraMap_smul (T ⧸ I) c x, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c), zero_smul]
  let ιG : G →ₗ[T] (K ⧸ I • (⊤ : Submodule T K)) :=
    { toFun := fun g ↦ Submodule.Quotient.mk ⟨c • g, by
        rw [LinearMap.mem_ker, hp_apply, map_smul, hc_killP, map_zero]⟩
      map_add' := fun a b ↦ by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (smul_add c a b))
      map_smul' := fun r g ↦ by
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (smul_comm c r g)) }
  have hker_ιG : K ≤ LinearMap.ker ιG := fun k hk ↦ by
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (⟨c • k, _⟩ : K) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self c)
      (Submodule.mem_top : (⟨k, hk⟩ : K) ∈ ⊤)
  have hp_surj : Function.Surjective p := fun m ↦ by
    obtain ⟨x, rfl⟩ := hq m
    obtain ⟨g, rfl⟩ := hπ x
    exact ⟨g, hp_apply g⟩
  let ιT : M →ₗ[T] (K ⧸ I • (⊤ : Submodule T K)) :=
    p.liftOfSurjective hp_surj ⟨ιG, hker_ιG⟩
  let ι : M →ₗ[T ⧸ I] (K ⧸ I • (⊤ : Submodule T K)) :=
    ιT.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := I))
  let ρ0 : K →ₗ[T] LinearMap.ker pBar :=
    { toFun := fun k ↦ ⟨Submodule.Quotient.mk k.1, by
        rw [LinearMap.mem_ker]
        change q (πBar (Submodule.Quotient.mk k.1)) = 0
        rw [hπBar_mk, ← hp_apply]; exact k.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r k ↦ Subtype.ext <| by
        change (Submodule.Quotient.mk (r • k.1) : G ⧸ I • (⊤ : Submodule T G)) =
          (Ideal.Quotient.mk I r) • (Submodule.Quotient.mk k.1 : G ⧸ I • (⊤ : Submodule T G))
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]; rfl }
  have hIK_ker : I • (⊤ : Submodule T K) ≤ LinearMap.ker ρ0 := by
    rw [Submodule.smul_le]
    intro r hr k _
    refine LinearMap.mem_ker.mpr (Subtype.ext ?_)
    change Submodule.Quotient.mk (r • k.1) = (0 : G ⧸ I • (⊤ : Submodule T G))
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr (Submodule.mem_top : k.1 ∈ ⊤)
  let ρ : (K ⧸ I • (⊤ : Submodule T K)) →ₗ[T ⧸ I] LinearMap.ker pBar :=
    (Submodule.liftQ (I • (⊤ : Submodule T K)) ρ0 hIK_ker).extendScalarsOfSurjective
      (Ideal.Quotient.mk_surjective (I := I))
  refine ⟨ι, ρ, ?_, ?_, ?_, hπBar⟩
  · rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨g, rfl⟩ := hp_surj m
    have hg : ιG g = 0 := by simpa [ι, ιT] using hm
    change Submodule.Quotient.mk _ = 0 at hg
    rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul] at hg
    obtain ⟨k, _, hck⟩ := (Submodule.mem_smul_pointwise_iff_exists _ c (⊤ : Submodule T K)).mp hg
    have hgk : g = k.1 := hGreg (congrArg Subtype.val hck.symm)
    rw [hgk]; exact k.2
  · rintro ⟨x, hx⟩
    induction x using Submodule.Quotient.induction_on with
    | _ g =>
      have hg : p g = 0 := by
        rw [hp_apply, ← hπBar_mk]; exact hx
      exact ⟨Submodule.Quotient.mk ⟨g, hg⟩, rfl⟩
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | _ k =>
      simp only [Set.mem_range]
      constructor
      · intro hρk
        have hkI : k.1 ∈ I • (⊤ : Submodule T G) := by
          have h1 : (Submodule.Quotient.mk k.1 : G ⧸ I • (⊤ : Submodule T G)) = 0 :=
            congrArg Subtype.val hρk
          exact (Submodule.Quotient.mk_eq_zero _).mp h1
        rw [Submodule.ideal_span_singleton_smul] at hkI
        obtain ⟨g, _, hcg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ c
          (⊤ : Submodule T G)).mp hkI
        refine ⟨p g, ?_⟩
        have hιg : ι (p g) = ιG g := by simp [ι, ιT]
        rw [hιg]
        exact congrArg Submodule.Quotient.mk (Subtype.ext hcg)
      · rintro ⟨m, hm⟩
        obtain ⟨g, rfl⟩ := hp_surj m
        rw [← hm]
        have hιg : ι (p g) = ιG g := by simp [ι, ιT]
        rw [hιg]
        apply Subtype.ext
        change Submodule.Quotient.mk (c • g) = (0 : G ⧸ I • (⊤ : Submodule T G))
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self c) Submodule.mem_top

/-- **Regular-element shift for `HasProjectiveDimensionLE` (lower bound)**: if
`c ∈ nonZeroDivisors T`, `M` is a `T ⧸ Ideal.span {c}`-module of finite projective dimension over
`T ⧸ Ideal.span {c}`, and `HasProjectiveDimensionLE (ModuleCat.of T M) (n + 1)`, then
`HasProjectiveDimensionLE (ModuleCat.of (T ⧸ Ideal.span {c}) M) n`. -/
theorem ModuleCat.hasProjectiveDimensionLE_quotient_of_succ [Small.{v} T]
    (hc : c ∈ nonZeroDivisors T) (n d : ℕ) (M : Type v) [AddCommGroup M] [Module T M]
    [Module (T ⧸ Ideal.span {c}) M] [IsScalarTower T (T ⧸ Ideal.span {c}) M]
    (hfin : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ Ideal.span {c}) M) d)
    (hT : HasProjectiveDimensionLE (ModuleCat.of T M) (n + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of (T ⧸ Ideal.span {c}) M) n := by
  let I : Ideal T := Ideal.span {c}
  have : Small.{v} (T ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  rcases d with _ | d
  · exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
  · let P0 : Type v := M →₀ Shrink.{v} (T ⧸ I)
    let eShQ : Shrink.{v} (T ⧸ I) ≃ₗ[T ⧸ I] (T ⧸ I) := Shrink.linearEquiv.{v} (T ⧸ I) (T ⧸ I)
    let q0 : P0 →ₗ[T ⧸ I] M :=
      (Finsupp.linearCombination (T ⧸ I) _root_.id).comp
        (Finsupp.mapRange.linearEquiv eShQ).toLinearMap
    have hq0 : Function.Surjective q0 := fun m ↦ by
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective (T ⧸ I) Function.surjective_id m
      exact ⟨(Finsupp.mapRange.linearEquiv eShQ).symm y, by
        change Finsupp.linearCombination (T ⧸ I) _root_.id
          ((Finsupp.mapRange.linearEquiv eShQ) ((Finsupp.mapRange.linearEquiv eShQ).symm y)) = m
        rw [LinearEquiv.apply_symm_apply, hy]⟩
    have hP0proj : Module.Projective (T ⧸ I) P0 :=
      Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShQ).symm
    -- Abstract `(P, q)` so `Module T P` has no definitional collision with `Finsupp.module`.
    suffices hGen : ∀ (P : Type v) [AddCommGroup P] [Module (T ⧸ I) P] [Module.Projective (T ⧸ I) P]
        (q : P →ₗ[T ⧸ I] M), Function.Surjective q →
        HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) n from hGen P0 q0 hq0
    intro P _ _ hPproj q hq
    let : Module T P := Module.compHom P (algebraMap T (T ⧸ I))
    have : IsScalarTower T (T ⧸ I) P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let G : Type v := P →₀ Shrink.{v} T
    let eShT : Shrink.{v} T ≃ₗ[T] T := Shrink.linearEquiv.{v} T T
    let π : G →ₗ[T] P :=
      (Finsupp.linearCombination T _root_.id).comp (Finsupp.mapRange.linearEquiv eShT).toLinearMap
    have hπ : Function.Surjective π := fun x ↦ by
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective T Function.surjective_id x
      exact ⟨(Finsupp.mapRange.linearEquiv eShT).symm y, by
        change Finsupp.linearCombination T _root_.id
          ((Finsupp.mapRange.linearEquiv eShT) ((Finsupp.mapRange.linearEquiv eShT).symm y)) = x
        rw [LinearEquiv.apply_symm_apply, hy]⟩
    have hGproj : Module.Projective T G :=
      Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShT).symm
    have hGreg : IsSMulRegular G c := Module.Flat.isSMulRegular_of_nonZeroDivisors hc
    let qT : P →ₗ[T] M :=
      { toFun := q, map_add' := q.map_add,
        map_smul' := fun r x ↦ by
          change q ((algebraMap T (T ⧸ I) r) • x) = r • q x
          rw [q.map_smul, algebraMap_smul] }
    let p : G →ₗ[T] M := qT.comp π
    have hp : Function.Surjective p := hq.comp hπ
    have hK_pd : HasProjectiveDimensionLE (ModuleCat.of T (LinearMap.ker p)) n :=
      (p.hasProjectiveDimensionLE_succ_iff_ker hp n).mp hT
    have hKreg : IsSMulRegular (LinearMap.ker p) c := hGreg.submodule (LinearMap.ker p)
    have hKbar_pd : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I)
        ((LinearMap.ker p) ⧸ I • (⊤ : Submodule T (LinearMap.ker p)))) n :=
      ModuleCat.hasProjectiveDimensionLE_quotient_smul_top hc n
        (ModuleCat.of T (LinearMap.ker p)) hKreg
    have hIπ : I • (⊤ : Submodule T G) ≤ LinearMap.ker π := by
      rw [Submodule.smul_le]
      intro r hr g _
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      rw [LinearMap.mem_ker, map_smul, mul_smul]
      change a • ((algebraMap T (T ⧸ I) c) • π g) = 0
      rw [Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c), zero_smul, smul_zero]
    let πBar : (G ⧸ I • (⊤ : Submodule T G)) →ₗ[T ⧸ I] P :=
      (Submodule.liftQ (I • (⊤ : Submodule T G)) π hIπ).extendScalarsOfSurjective
        (Ideal.Quotient.mk_surjective (I := I))
    let pBar : (G ⧸ I • (⊤ : Submodule T G)) →ₗ[T ⧸ I] M := q.comp πBar
    obtain ⟨ι, ρ, hι, hρ, hex, hπBar⟩ :=
      exact_quotient_lifted_ker (P := P) hGreg π hπ q hq p (fun _ ↦ rfl) πBar (fun _ ↦ rfl)
    have hGQproj : Module.Projective (T ⧸ I) (G ⧸ I • (⊤ : Submodule T G)) :=
      (Ideal.Quotient.mk I).projective_quotient_smul_top Ideal.Quotient.mk_surjective
        (Ideal.mk_ker (I := I)).ge fun _ _ ↦ rfl
    have hkerπBar_proj : Projective (ModuleCat.of (T ⧸ I) (LinearMap.ker πBar)) := by
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property πBar LinearMap.id hπBar
      let retMap : (G ⧸ I • (⊤ : Submodule T G)) →ₗ[T ⧸ I] LinearMap.ker πBar :=
        { toFun := fun x ↦ ⟨x - σ (πBar x), by
            rw [LinearMap.mem_ker, map_sub,
              show πBar (σ (πBar x)) = πBar x from LinearMap.congr_fun hσ (πBar x), sub_self]⟩
          map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
          map_smul' := fun r a ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
      have hret : retMap.comp (LinearMap.ker πBar).subtype = LinearMap.id := by
        ext ⟨x, hx⟩
        change x - σ (πBar x) = x
        rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
      exact (Retract.mk (ModuleCat.ofHom (LinearMap.ker πBar).subtype) (ModuleCat.ofHom retMap)
        (by ext x; exact congrArg Subtype.val (LinearMap.congr_fun hret x))).projective
    let iKP : LinearMap.ker πBar →ₗ[T ⧸ I] LinearMap.ker pBar :=
      { toFun := fun x ↦ ⟨x.1, by change q (πBar x.1) = 0; rw [LinearMap.mem_ker.mp x.2, map_zero]⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let qKP : LinearMap.ker pBar →ₗ[T ⧸ I] LinearMap.ker q :=
      { toFun := fun x ↦ ⟨πBar x.1, x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add πBar _ _)
        map_smul' := fun r x ↦ Subtype.ext (map_smul πBar r x.1) }
    have hqKP_surj : Function.Surjective qKP := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hπBar y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hexKP : Function.Exact iKP qKP := fun ⟨x, hx⟩ ↦ by
      simp only [Set.mem_range]
      exact ⟨fun h ↦ ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩,
        fun ⟨⟨z, hz⟩, hzx⟩ ↦ Subtype.ext (by
          change πBar x = 0
          have : z = x := congrArg Subtype.val hzx
          rw [← this]; exact hz)⟩
    have hiKP_inj : Function.Injective iKP := fun a b h ↦
      Subtype.ext (congrArg (fun z : LinearMap.ker pBar ↦ z.1) h)
    have hSKP : (ModuleCat.shortComplexOfCompEqZero iKP qKP
        (LinearMap.ext fun x ↦ hexKP.apply_apply_eq_zero x)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ hexKP hiKP_inj hqKP_surj
    have hSM : (ModuleCat.shortComplexOfCompEqZero ι ρ
        (LinearMap.ext fun m ↦ hex.apply_apply_eq_zero m)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ hex hι hρ
    rcases n with _ | n'
    · suffices hboot : ∀ k : ℕ, HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) k →
          HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) 0 from hboot (d + 1) hfin
      intro k
      induction k with
      | zero => exact id
      | succ k ihk =>
        intro hMk
        have hkq : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) (LinearMap.ker q)) k :=
          (q.hasProjectiveDimensionLE_succ_iff_ker hq k).mp hMk
        have hkpBar : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) (LinearMap.ker pBar)) k :=
          hSKP.hasProjectiveDimensionLT_X₂ (k + 1)
            (hasProjectiveDimensionLT_of_ge _ 1 (k + 1) (by omega)) hkq
        apply ihk
        rcases k with _ | k'
        · have hproj_kpBar : Module.Projective (T ⧸ I) (LinearMap.ker pBar) :=
            (IsProjective.iff_projective (R := T ⧸ I) _).mpr
              (projective_iff_hasProjectiveDimensionLT_one.mpr hkpBar)
          obtain ⟨σ, hσ⟩ := Module.projective_lifting_property ρ LinearMap.id hρ
          let rM0 : ((LinearMap.ker p) ⧸ I • (⊤ : Submodule T (LinearMap.ker p))) →ₗ[T ⧸ I]
              LinearMap.ker ρ :=
            { toFun := fun z ↦ ⟨z - σ (ρ z), by
                rw [LinearMap.mem_ker, map_sub,
                  show ρ (σ (ρ z)) = ρ z from LinearMap.congr_fun hσ (ρ z), sub_self]⟩
              map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
              map_smul' := fun r a ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
          let eMMap : M →ₗ[T ⧸ I] LinearMap.ker ρ :=
            { toFun := fun m ↦ ⟨ι m, hex.apply_apply_eq_zero m⟩
              map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _)
              map_smul' := fun r m ↦ Subtype.ext (map_smul ι r m) }
          let eM : M ≃ₗ[T ⧸ I] LinearMap.ker ρ :=
            LinearEquiv.ofBijective eMMap
              ⟨fun a b h ↦ hι (congrArg Subtype.val h),
               fun ⟨z, hz⟩ ↦ let ⟨m, hm⟩ := (hex z).mp hz; ⟨m, Subtype.ext hm⟩⟩
          let rM : ((LinearMap.ker p) ⧸ I • (⊤ : Submodule T (LinearMap.ker p))) →ₗ[T ⧸ I] M :=
            eM.symm.toLinearMap.comp rM0
          have hrM : rM.comp ι = LinearMap.id := by
            ext m
            change eM.symm ⟨ι m - σ (ρ (ι m)), _⟩ = m
            have h0 : ρ (ι m) = 0 := hex.apply_apply_eq_zero m
            simp only [h0, map_zero, sub_zero]
            exact eM.symm_apply_apply m
          exact (Retract.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom rM)
            (by ext m; exact LinearMap.congr_fun hrM m)).hasProjectiveDimensionLT 1
        · have : HasProjectiveDimensionLT (ModuleCat.of (T ⧸ I) M) (k' + 1) :=
            hSM.hasProjectiveDimensionLT_X₁ (k' + 1)
              (hasProjectiveDimensionLT_of_ge _ 1 (k' + 1) (by omega)) hkpBar
          exact hasProjectiveDimensionLT_of_ge _ (k' + 1) (k' + 2) (by omega)
    · suffices hboot : ∀ k : ℕ, HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) (n' + 1 + k) →
          HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) (n' + 1) by
        exact hboot d (hasProjectiveDimensionLT_of_ge _ (d + 1 + 1) (n' + 1 + d + 1) (by omega))
      intro k
      induction k with
      | zero => exact id
      | succ k ihk =>
        intro hMk
        have hMk' : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) ((n' + 1 + k) + 1) := hMk
        have hkq : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) (LinearMap.ker q))
            (n' + 1 + k) := (q.hasProjectiveDimensionLE_succ_iff_ker hq (n' + 1 + k)).mp hMk'
        have hkpBar : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) (LinearMap.ker pBar))
            (n' + 1 + k) :=
          hSKP.hasProjectiveDimensionLT_X₂ (n' + 1 + k + 1)
            (hasProjectiveDimensionLT_of_ge _ 1 (n' + 1 + k + 1) (by omega)) hkq
        have hMstep : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) (n' + 1 + k) :=
          hSM.hasProjectiveDimensionLT_X₁ (n' + 1 + k + 1)
            (hasProjectiveDimensionLT_of_ge _ (n' + 2) (n' + 1 + k + 1) (by omega))
            (hasProjectiveDimensionLT_of_ge _ (n' + 1 + k + 1) (n' + 1 + k + 2) (by omega))
        exact ihk hMstep

/-- **Regular-element shift for `HasFlatDimensionLE` (lower bound)**: if
`c ∈ nonZeroDivisors T`, `M` is a `T ⧸ Ideal.span {c}`-module of finite flat dimension over
`T ⧸ Ideal.span {c}`, and `Module.HasFlatDimensionLE T M (n + 1)`, then
`Module.HasFlatDimensionLE (T ⧸ Ideal.span {c}) M n`. -/
theorem Module.hasFlatDimensionLE_quotient_of_succ [Small.{v} T]
    (hc : c ∈ nonZeroDivisors T) (n d : ℕ) (M : Type v) [AddCommGroup M] [Module T M]
    [Module (T ⧸ Ideal.span {c}) M] [IsScalarTower T (T ⧸ Ideal.span {c}) M]
    (hfin : Module.HasFlatDimensionLE (T ⧸ Ideal.span {c}) M d)
    (hT : Module.HasFlatDimensionLE T M (n + 1)) :
    Module.HasFlatDimensionLE (T ⧸ Ideal.span {c}) M n := by
  let I : Ideal T := Ideal.span {c}
  have : Small.{v} (T ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  rcases d with _ | d
  · exact Module.hasFlatDimensionLE_of_le (Nat.zero_le n) hfin
  · obtain ⟨P, hAGP, hModP, q, hPflat, hq, hkerQ_d⟩ := hfin
    let : Module T P := Module.compHom P (algebraMap T (T ⧸ I))
    have : IsScalarTower T (T ⧸ I) P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let G : Type v := P →₀ Shrink.{v} T
    let eShT : Shrink.{v} T ≃ₗ[T] T := Shrink.linearEquiv.{v} T T
    let π : G →ₗ[T] P :=
      (Finsupp.linearCombination T _root_.id).comp (Finsupp.mapRange.linearEquiv eShT).toLinearMap
    have hπ : Function.Surjective π := fun x ↦ by
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_surjective T Function.surjective_id x
      exact ⟨(Finsupp.mapRange.linearEquiv eShT).symm y, by
        change Finsupp.linearCombination T _root_.id
          ((Finsupp.mapRange.linearEquiv eShT) ((Finsupp.mapRange.linearEquiv eShT).symm y)) = x
        rw [LinearEquiv.apply_symm_apply, hy]⟩
    have hGproj : Module.Projective T G :=
      Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv eShT).symm
    have hGflat : Module.Flat T G := Module.Flat.of_projective
    have hGreg : IsSMulRegular G c := Module.Flat.isSMulRegular_of_nonZeroDivisors hc
    let qT : P →ₗ[T] M :=
      { toFun := q, map_add' := q.map_add,
        map_smul' := fun r x ↦ by
          change q ((algebraMap T (T ⧸ I) r) • x) = r • q x
          rw [q.map_smul, algebraMap_smul] }
    let p : G →ₗ[T] M := qT.comp π
    have hp : Function.Surjective p := hq.comp hπ
    have hK_fd : Module.HasFlatDimensionLE T (LinearMap.ker p) n :=
      (Module.hasFlatDimensionLE_succ_iff_ker p hp n).mp hT
    have hKreg : IsSMulRegular (LinearMap.ker p) c := hGreg.submodule (LinearMap.ker p)
    have hKbar_fd : Module.HasFlatDimensionLE (T ⧸ I)
        ((LinearMap.ker p) ⧸ I • (⊤ : Submodule T (LinearMap.ker p))) n :=
      Module.hasFlatDimensionLE_quotient_smul_top hc n (LinearMap.ker p) hKreg hK_fd
    have hIπ : I • (⊤ : Submodule T G) ≤ LinearMap.ker π := by
      rw [Submodule.smul_le]
      intro r hr g _
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      rw [LinearMap.mem_ker, map_smul, mul_smul]
      change a • ((algebraMap T (T ⧸ I) c) • π g) = 0
      rw [Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c), zero_smul, smul_zero]
    let πBar : (G ⧸ I • (⊤ : Submodule T G)) →ₗ[T ⧸ I] P :=
      (Submodule.liftQ (I • (⊤ : Submodule T G)) π hIπ).extendScalarsOfSurjective
        (Ideal.Quotient.mk_surjective (I := I))
    let pBar : (G ⧸ I • (⊤ : Submodule T G)) →ₗ[T ⧸ I] M := q.comp πBar
    obtain ⟨ι, ρ, hι, hρ, hex, hπBar⟩ :=
      exact_quotient_lifted_ker (P := P) hGreg π hπ q hq p (fun _ ↦ rfl) πBar (fun _ ↦ rfl)
    have hGQproj : Module.Projective (T ⧸ I) (G ⧸ I • (⊤ : Submodule T G)) :=
      (Ideal.Quotient.mk I).projective_quotient_smul_top Ideal.Quotient.mk_surjective
        (Ideal.mk_ker (I := I)).ge fun _ _ ↦ rfl
    have hGQflat : Module.Flat (T ⧸ I) (G ⧸ I • (⊤ : Submodule T G)) := Module.Flat.of_projective
    have hkerπBar_fd0 : Module.HasFlatDimensionLE (T ⧸ I) (LinearMap.ker πBar) 0 :=
      Module.HasFlatDimensionLE.of_exact_left
        (Submodule.injective_subtype _) hπBar (LinearMap.exact_subtype_ker_map πBar)
        (Module.hasFlatDimensionLE_zero_iff.mpr hGQflat)
        (Module.hasFlatDimensionLE_of_le (Nat.zero_le 1)
          (Module.hasFlatDimensionLE_zero_iff.mpr hPflat))
    let iKP : LinearMap.ker πBar →ₗ[T ⧸ I] LinearMap.ker pBar :=
      { toFun := fun x ↦ ⟨x.1, by change q (πBar x.1) = 0; rw [LinearMap.mem_ker.mp x.2, map_zero]⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let qKP : LinearMap.ker pBar →ₗ[T ⧸ I] LinearMap.ker q :=
      { toFun := fun x ↦ ⟨πBar x.1, x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add πBar _ _)
        map_smul' := fun r x ↦ Subtype.ext (map_smul πBar r x.1) }
    have hqKP_surj : Function.Surjective qKP := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hπBar y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hexKP : Function.Exact iKP qKP := fun ⟨x, hx⟩ ↦ by
      simp only [Set.mem_range]
      exact ⟨fun h ↦ ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩,
        fun ⟨⟨z, hz⟩, hzx⟩ ↦ Subtype.ext (by
          change πBar x = 0
          have : z = x := congrArg Subtype.val hzx
          rw [← this]; exact hz)⟩
    have hiKP_inj : Function.Injective iKP := fun a b h ↦
      Subtype.ext (congrArg (fun z : LinearMap.ker pBar ↦ z.1) h)
    suffices hboot : ∀ k : ℕ, Module.HasFlatDimensionLE (T ⧸ I) (LinearMap.ker q) k →
        Module.HasFlatDimensionLE (T ⧸ I) M n from hboot d hkerQ_d
    intro k
    induction k with
    | zero =>
      intro hkq0
      have hkpBar0 : Module.HasFlatDimensionLE (T ⧸ I) (LinearMap.ker pBar) 0 :=
        Module.HasFlatDimensionLE.of_exact_middle hiKP_inj hqKP_surj hexKP hkerπBar_fd0 hkq0
      exact Module.HasFlatDimensionLE.of_exact_left hι hρ hex hKbar_fd
        (Module.hasFlatDimensionLE_of_le (Nat.zero_le (n + 1)) hkpBar0)
    | succ k ihk =>
      intro hkq_succ
      rcases le_or_gt (k + 1) n with hkn | hnk
      · have hkpBar : Module.HasFlatDimensionLE (T ⧸ I) (LinearMap.ker pBar) (k + 1) :=
          Module.HasFlatDimensionLE.of_exact_middle hiKP_inj hqKP_surj hexKP
            (Module.hasFlatDimensionLE_of_le (Nat.zero_le _) hkerπBar_fd0) hkq_succ
        exact Module.HasFlatDimensionLE.of_exact_left hι hρ hex hKbar_fd
          (Module.hasFlatDimensionLE_of_le (by omega) hkpBar)
      · have hkpBar : Module.HasFlatDimensionLE (T ⧸ I) (LinearMap.ker pBar) (k + 1) :=
          Module.HasFlatDimensionLE.of_exact_middle hiKP_inj hqKP_surj hexKP
            (Module.hasFlatDimensionLE_of_le (Nat.zero_le _) hkerπBar_fd0) hkq_succ
        have hMk : Module.HasFlatDimensionLE (T ⧸ I) M k :=
          Module.HasFlatDimensionLE.of_exact_left hι hρ hex
            (Module.hasFlatDimensionLE_of_le (by omega) hKbar_fd) hkpBar
        rcases k with _ | k'
        · exact Module.hasFlatDimensionLE_of_le (Nat.zero_le n) hMk
        · exact ihk (Module.hasFlatDimensionLE_of_le (Nat.le_succ k')
            ((Module.hasFlatDimensionLE_succ_iff_ker q hq k').mp hMk))

/-- **Regular-element shift for projective dimension**: if `c ∈ nonZeroDivisors T`, `M` is a
nontrivial `T ⧸ Ideal.span {c}`-module of finite projective dimension over `T ⧸ Ideal.span {c}`,
then
`projectiveDimension (ModuleCat.of T M) = projectiveDimension (ModuleCat.of (T ⧸ (c)) M) + 1`. -/
theorem ModuleCat.projectiveDimension_of_isScalarTower_quotient [Small.{v} T]
    (hc : c ∈ nonZeroDivisors T) (M : Type v) [AddCommGroup M] [Module T M]
    [Module (T ⧸ Ideal.span {c}) M] [IsScalarTower T (T ⧸ Ideal.span {c}) M] [Nontrivial M]
    (hfin : projectiveDimension (ModuleCat.of (T ⧸ Ideal.span {c}) M) ≠ ⊤) :
    projectiveDimension (ModuleCat.of T M) =
      projectiveDimension (ModuleCat.of (T ⧸ Ideal.span {c}) M) + 1 := by
  classical
  let I : Ideal T := Ideal.span {c}
  obtain ⟨d, hd⟩ := (CategoryTheory.projectiveDimension_ne_top_iff _).mp hfin
  set q := Nat.find (⟨d, hd⟩ : ∃ m, HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) m) with hq_def
  have hq : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) q := Nat.find_spec _
  have hQ_eq : projectiveDimension (ModuleCat.of (T ⧸ I) M) = ((q : ℕ) : WithBot ℕ∞) := by
    refine le_antisymm ((projectiveDimension_le_iff _ q).mpr hq) ?_
    rcases eq_or_ne q 0 with hq0 | hq_pos
    · rw [hq0, Nat.cast_zero, ← not_lt, WithBot.lt_zero_iff_eq_bot, projectiveDimension_eq_bot_iff,
        ModuleCat.isZero_iff_subsingleton]
      exact not_subsingleton M
    · obtain ⟨q', hqq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos
      rw [hqq', projectiveDimension_ge_iff]
      exact Nat.find_min (⟨d, hd⟩ : ∃ m, HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) m)
        (by rw [← hq_def, hqq']; exact Nat.lt_succ_self q')
  rw [hQ_eq]
  change projectiveDimension (ModuleCat.of T M) = ((q + 1 : ℕ) : WithBot ℕ∞)
  have hle : HasProjectiveDimensionLE (ModuleCat.of T M) (q + 1) :=
    ModuleCat.hasProjectiveDimensionLE_of_isScalarTower_quotient hc q M
  refine le_antisymm ((projectiveDimension_le_iff _ (q + 1)).mpr hle) ?_
  rw [projectiveDimension_ge_iff]
  rcases eq_or_ne q 0 with hq0 | hq_pos
  · rw [hq0]
    intro h0
    have hproj : Module.Projective T M :=
      (IsProjective.iff_projective (R := T) M).mpr
        (projective_iff_hasProjectiveDimensionLT_one.mpr h0)
    have hflat : Module.Flat T M := Module.Flat.of_projective
    exact Module.not_flat_of_smul_eq_zero_of_mem_nonZeroDivisors hc
      (fun m ↦ by
        rw [← algebraMap_smul (T ⧸ I) c m, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c), zero_smul]) hflat
  · obtain ⟨q', hqq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos
    intro hle_q
    rw [hqq'] at hle_q
    exact Nat.find_min (⟨d, hd⟩ : ∃ m, HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) m)
      (by rw [← hq_def, hqq']; exact Nat.lt_succ_self q')
      (ModuleCat.hasProjectiveDimensionLE_quotient_of_succ hc q' q M hq hle_q)

/-- **Regular-element shift for flat dimension**: if `c ∈ nonZeroDivisors T`, `M` is a nontrivial
`T ⧸ Ideal.span {c}`-module of finite flat dimension over `T ⧸ Ideal.span {c}`, then
`Module.flatDimension T M = Module.flatDimension (T ⧸ Ideal.span {c}) M + 1`. -/
theorem Module.flatDimension_of_isScalarTower_quotient [Small.{v} T]
    (hc : c ∈ nonZeroDivisors T) (M : Type v) [AddCommGroup M] [Module T M]
    [Module (T ⧸ Ideal.span {c}) M] [IsScalarTower T (T ⧸ Ideal.span {c}) M] [Nontrivial M]
    (hfin : Module.flatDimension (T ⧸ Ideal.span {c}) M ≠ ⊤) :
    Module.flatDimension T M = Module.flatDimension (T ⧸ Ideal.span {c}) M + 1 := by
  classical
  let I : Ideal T := Ideal.span {c}
  obtain ⟨d, hd⟩ := (Module.flatDimension_ne_top_iff).mp hfin
  set q := Nat.find (⟨d, hd⟩ : ∃ m, Module.HasFlatDimensionLE (T ⧸ I) M m) with hq_def
  have hq : Module.HasFlatDimensionLE (T ⧸ I) M q := Nat.find_spec _
  have hQ_eq : Module.flatDimension (T ⧸ I) M = ((q : ℕ) : WithBot ℕ∞) := by
    refine le_antisymm ((Module.flatDimension_le_iff q).mpr hq) ?_
    rcases eq_or_ne q 0 with hq0 | hq_pos
    · rw [hq0, Nat.cast_zero, Module.zero_le_flatDimension_iff]
      infer_instance
    · obtain ⟨q', hqq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos
      rw [hqq']
      by_contra hlt
      rw [not_le] at hlt
      have hle_q' : Module.flatDimension (T ⧸ I) M ≤ (q' : ℕ) := by
        cases hfd : Module.flatDimension (T ⧸ I) M with
        | bot => exact bot_le
        | coe x =>
          cases x with
          | top => rw [hfd] at hlt; exact absurd hlt (by simp)
          | coe m =>
            rw [hfd] at hlt
            have hm : m < q' + 1 := Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
            exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
      exact Nat.find_min (⟨d, hd⟩ : ∃ m, Module.HasFlatDimensionLE (T ⧸ I) M m)
        (by rw [← hq_def, hqq']; exact Nat.lt_succ_self q')
        ((Module.flatDimension_le_iff q').mp hle_q')
  rw [hQ_eq]
  change Module.flatDimension T M = ((q + 1 : ℕ) : WithBot ℕ∞)
  have hle : Module.HasFlatDimensionLE T M (q + 1) :=
    Module.hasFlatDimensionLE_of_isScalarTower_quotient hc q M hq
  refine le_antisymm ((Module.flatDimension_le_iff (q + 1)).mpr hle) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hle_q : Module.flatDimension T M ≤ (q : ℕ) := by
    cases hfd : Module.flatDimension T M with
    | bot => exact absurd (Module.flatDimension_eq_bot_iff.mp hfd) (not_subsingleton M)
    | coe x =>
      cases x with
      | top => rw [hfd] at hlt; exact absurd hlt (by simp)
      | coe m =>
        rw [hfd] at hlt
        have hm : m < q + 1 := Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
  have hfd_q : Module.HasFlatDimensionLE T M q := (Module.flatDimension_le_iff q).mp hle_q
  rcases eq_or_ne q 0 with hq0 | hq_pos
  · rw [hq0, Module.hasFlatDimensionLE_zero_iff] at hfd_q
    exact Module.not_flat_of_smul_eq_zero_of_mem_nonZeroDivisors hc
      (fun m ↦ by
        rw [← algebraMap_smul (T ⧸ I) c m, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c), zero_smul]) hfd_q
  · obtain ⟨q', hqq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos
    rw [hqq'] at hfd_q
    exact Nat.find_min (⟨d, hd⟩ : ∃ m, Module.HasFlatDimensionLE (T ⧸ I) M m)
      (by rw [← hq_def, hqq']; exact Nat.lt_succ_self q')
      (Module.hasFlatDimensionLE_quotient_of_succ hc q' q M hq hfd_q)

/-- For a regular nonunit `c` of `T`, `FPD(T ⧸ (c)) + 1 ≤ FPD(T)`. -/
theorem Ring.finitisticProjectiveDimension_quotient_add_one_le [Small.{v} T]
    (hc : c ∈ nonZeroDivisors T) (hcu : ¬ IsUnit c) :
    Ring.finitisticProjectiveDimension.{v} (T ⧸ Ideal.span {c}) + 1 ≤
      Ring.finitisticProjectiveDimension.{v} T := by
  let I : Ideal T := Ideal.span {c}
  have : Small.{v} (T ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  have : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    hcu (Ideal.span_singleton_eq_top.mp htop)
  have hBase : (1 : WithBot ℕ∞) ≤ Ring.finitisticProjectiveDimension.{v} T := by
    have hpd1 : projectiveDimension (ModuleCat.of T (Shrink.{v} (T ⧸ I))) = 1 :=
      ModuleCat.projectiveDimension_quotient_span_singleton_eq_one hc hcu
    rw [← hpd1]
    exact Ring.projectiveDimension_le_finitisticProjectiveDimension _
      (by rw [hpd1]; decide)
  cases hfpd : Ring.finitisticProjectiveDimension.{v} (T ⧸ I) with
  | bot =>
    exact absurd ((Ring.finitisticProjectiveDimension_eq_bot_iff_subsingleton _).mp hfpd)
      (not_subsingleton _)
  | coe x =>
    cases x with
    | top =>
      change (⊤ : WithBot ℕ∞) ≤ Ring.finitisticProjectiveDimension.{v} T
      rw [top_le_iff]
      by_contra hne_top
      cases hT : Ring.finitisticProjectiveDimension.{v} T with
      | bot => exact absurd (hT ▸ hBase) (by decide)
      | coe y =>
        cases y with
        | top => exact hne_top hT
        | coe n =>
          have hle_n : Ring.finitisticProjectiveDimension.{v} (T ⧸ I) ≤ (n : ℕ) := by
            rw [Ring.finitisticProjectiveDimension_le_iff]
            intro M hM
            by_cases hsub : Subsingleton M
            · rw [(projectiveDimension_eq_bot_iff M).mpr
                (ModuleCat.isZero_iff_subsingleton.mpr hsub)]
              exact bot_le
            · rw [not_subsingleton_iff_nontrivial] at hsub
              let : Module T M := Module.compHom M (algebraMap T (T ⧸ I))
              have : IsScalarTower T (T ⧸ I) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
              have hshift : projectiveDimension (ModuleCat.of T M) = projectiveDimension M + 1 :=
                ModuleCat.projectiveDimension_of_isScalarTower_quotient hc M hM
              have hMT_ne_top : projectiveDimension (ModuleCat.of T M) ≠ ⊤ := by
                rw [hshift]
                cases hpdM : projectiveDimension M with
                | bot => simp
                | coe z =>
                  cases z with
                  | top => exact absurd hpdM hM
                  | coe m =>
                    intro htop
                    exact ENat.natCast_ne_top (m + 1) (WithBot.coe_injective htop)
              have hMT_le : projectiveDimension (ModuleCat.of T M) ≤ (n : ℕ) := by
                have h1 := Ring.projectiveDimension_le_finitisticProjectiveDimension
                  (ModuleCat.of T M) hMT_ne_top
                rw [hT] at h1; exact h1
              rw [hshift] at hMT_le
              cases hpdM : projectiveDimension M with
              | bot => exact bot_le
              | coe z =>
                cases z with
                | top => exact absurd hpdM hM
                | coe m =>
                  rw [hpdM] at hMT_le
                  have hm : m + 1 ≤ n := Nat.cast_le.mp (WithBot.coe_le_coe.mp hMT_le)
                  exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
          rw [hfpd] at hle_n
          exact absurd (WithBot.coe_le_coe.mp hle_n) (by simp)
    | coe m =>
      rcases eq_or_ne m 0 with rfl | hm_pos
      · simpa using hBase
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
        have hnot_le : ¬ Ring.finitisticProjectiveDimension.{v} (T ⧸ I) ≤ (m' : ℕ) := by
          rw [hfpd]
          intro h
          have := Nat.cast_le.mp (WithBot.coe_le_coe.mp h)
          omega
        rw [Ring.finitisticProjectiveDimension_le_iff, not_forall] at hnot_le
        obtain ⟨M, hM_not⟩ := hnot_le
        rw [not_imp] at hM_not
        obtain ⟨hM_ne_top, hM_gt⟩ := hM_not
        have hntM : Nontrivial M := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          exact hM_gt (((projectiveDimension_eq_bot_iff M).mpr
            (ModuleCat.isZero_iff_subsingleton.mpr hsub)).trans_le bot_le)
        let : Module T M := Module.compHom M (algebraMap T (T ⧸ I))
        have : IsScalarTower T (T ⧸ I) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        have hshift : projectiveDimension (ModuleCat.of T M) = projectiveDimension M + 1 :=
          ModuleCat.projectiveDimension_of_isScalarTower_quotient hc M hM_ne_top
        have hM_le : projectiveDimension M ≤ (m' + 1 : ℕ) := by
          have h1 := Ring.projectiveDimension_le_finitisticProjectiveDimension M hM_ne_top
          rw [hfpd] at h1; exact h1
        have hM_eq : projectiveDimension M = (m' + 1 : ℕ) := by
          cases hpd : projectiveDimension M with
          | bot => rw [hpd] at hM_gt; exact absurd bot_le hM_gt
          | coe z =>
            cases z with
            | top => exact absurd hpd hM_ne_top
            | coe k =>
              rw [hpd] at hM_le hM_gt
              have hk1 : k ≤ m' + 1 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hM_le)
              have hk2 : ¬ k ≤ m' := fun h ↦ hM_gt (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h))
              have : k = m' + 1 := by omega
              subst this; rfl
        have hMT_eq : projectiveDimension (ModuleCat.of T M) = ((m' + 2 : ℕ) : WithBot ℕ∞) := by
          rw [hshift, hM_eq]; rfl
        have hMT_ne_top : projectiveDimension (ModuleCat.of T M) ≠ ⊤ := by
          rw [hMT_eq]
          intro htop
          exact ENat.natCast_ne_top (m' + 2) (WithBot.coe_injective htop)
        calc (((m' + 1 : ℕ) : WithBot ℕ∞) + 1)
            = ((m' + 2 : ℕ) : WithBot ℕ∞) := rfl
          _ = projectiveDimension (ModuleCat.of T M) := hMT_eq.symm
          _ ≤ Ring.finitisticProjectiveDimension.{v} T :=
              Ring.projectiveDimension_le_finitisticProjectiveDimension (ModuleCat.of T M)
                hMT_ne_top

/-- For a regular nonunit `c` of `T`, `FFD(T ⧸ (c)) + 1 ≤ FFD(T)`. -/
theorem Ring.finitisticFlatDimension_quotient_add_one_le [Small.{v} T]
    (hc : c ∈ nonZeroDivisors T) (hcu : ¬ IsUnit c) :
    Ring.finitisticFlatDimension.{v} (T ⧸ Ideal.span {c}) + 1 ≤
      Ring.finitisticFlatDimension.{v} T := by
  let I : Ideal T := Ideal.span {c}
  have : Small.{v} (T ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  have : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    hcu (Ideal.span_singleton_eq_top.mp htop)
  have hBase : (1 : WithBot ℕ∞) ≤ Ring.finitisticFlatDimension.{v} T := by
    let Q := Shrink.{v} (T ⧸ I)
    have : IsScalarTower T (T ⧸ I) Q := (equivShrink.{v} (T ⧸ I)).symm.isScalarTower T (T ⧸ I)
    have : Nontrivial Q := (equivShrink.{v} (T ⧸ I)).symm.nontrivial
    have hQflat : Module.Flat (T ⧸ I) Q :=
      Module.Flat.of_linearEquiv (Shrink.linearEquiv.{v} (T ⧸ I) (T ⧸ I))
    have hQfd0 : Module.flatDimension (T ⧸ I) Q = 0 :=
      Module.flatDimension_eq_zero_iff.mpr ⟨hQflat, inferInstance⟩
    have hQfd1 : Module.flatDimension T Q = 1 := by
      have := Module.flatDimension_of_isScalarTower_quotient hc Q (by rw [hQfd0]; decide)
      rw [hQfd0] at this; simpa using this
    rw [← hQfd1]
    exact Ring.flatDimension_le_finitisticFlatDimension (ModuleCat.of T Q) (by rw [hQfd1]; decide)
  cases hffd : Ring.finitisticFlatDimension.{v} (T ⧸ I) with
  | bot =>
    exact absurd ((Ring.finitisticFlatDimension_eq_bot_iff_subsingleton _).mp hffd)
      (not_subsingleton _)
  | coe x =>
    cases x with
    | top =>
      change (⊤ : WithBot ℕ∞) ≤ Ring.finitisticFlatDimension.{v} T
      rw [top_le_iff]
      by_contra hne_top
      cases hT : Ring.finitisticFlatDimension.{v} T with
      | bot => exact absurd (hT ▸ hBase) (by decide)
      | coe y =>
        cases y with
        | top => exact hne_top hT
        | coe n =>
          have hle_n : Ring.finitisticFlatDimension.{v} (T ⧸ I) ≤ (n : ℕ) := by
            rw [Ring.finitisticFlatDimension_le_iff]
            intro M hM
            by_cases hsub : Subsingleton M
            · rw [(Module.flatDimension_eq_bot_iff).mpr hsub]; exact bot_le
            · rw [not_subsingleton_iff_nontrivial] at hsub
              let : Module T M := Module.compHom M (algebraMap T (T ⧸ I))
              have : IsScalarTower T (T ⧸ I) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
              have hshift : Module.flatDimension T M = Module.flatDimension (T ⧸ I) M + 1 :=
                Module.flatDimension_of_isScalarTower_quotient hc M hM
              have hMT_ne_top : Module.flatDimension T M ≠ ⊤ := by
                rw [hshift]
                cases hfdM : Module.flatDimension (T ⧸ I) M with
                | bot => simp
                | coe z =>
                  cases z with
                  | top => exact absurd hfdM hM
                  | coe m =>
                    intro htop
                    exact ENat.natCast_ne_top (m + 1) (WithBot.coe_injective htop)
              have hMT_le : Module.flatDimension T M ≤ (n : ℕ) := by
                have h1 := Ring.flatDimension_le_finitisticFlatDimension
                  (ModuleCat.of T M) hMT_ne_top
                rw [hT] at h1; exact h1
              rw [hshift] at hMT_le
              cases hfdM : Module.flatDimension (T ⧸ I) M with
              | bot => exact bot_le
              | coe z =>
                cases z with
                | top => exact absurd hfdM hM
                | coe m =>
                  rw [hfdM] at hMT_le
                  have hm : m + 1 ≤ n := Nat.cast_le.mp (WithBot.coe_le_coe.mp hMT_le)
                  exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
          rw [hffd] at hle_n
          exact absurd (WithBot.coe_le_coe.mp hle_n) (by simp)
    | coe m =>
      rcases eq_or_ne m 0 with rfl | hm_pos
      · simpa using hBase
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
        have hnot_le : ¬ Ring.finitisticFlatDimension.{v} (T ⧸ I) ≤ (m' : ℕ) := by
          rw [hffd]
          intro h
          have := Nat.cast_le.mp (WithBot.coe_le_coe.mp h)
          omega
        rw [Ring.finitisticFlatDimension_le_iff, not_forall] at hnot_le
        obtain ⟨M, hM_not⟩ := hnot_le
        rw [not_imp] at hM_not
        obtain ⟨hM_ne_top, hM_gt⟩ := hM_not
        have hntM : Nontrivial M := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          exact hM_gt ((Module.flatDimension_eq_bot_iff.mpr hsub).trans_le bot_le)
        let : Module T M := Module.compHom M (algebraMap T (T ⧸ I))
        have : IsScalarTower T (T ⧸ I) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        have hshift : Module.flatDimension T M = Module.flatDimension (T ⧸ I) M + 1 :=
          Module.flatDimension_of_isScalarTower_quotient hc M hM_ne_top
        have hM_le : Module.flatDimension (T ⧸ I) M ≤ (m' + 1 : ℕ) := by
          have h1 := Ring.flatDimension_le_finitisticFlatDimension M hM_ne_top
          rw [hffd] at h1; exact h1
        have hM_eq : Module.flatDimension (T ⧸ I) M = (m' + 1 : ℕ) := by
          cases hfd : Module.flatDimension (T ⧸ I) M with
          | bot => rw [hfd] at hM_gt; exact absurd bot_le hM_gt
          | coe z =>
            cases z with
            | top => exact absurd hfd hM_ne_top
            | coe k =>
              rw [hfd] at hM_le hM_gt
              have hk1 : k ≤ m' + 1 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hM_le)
              have hk2 : ¬ k ≤ m' := fun h ↦ hM_gt (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h))
              have : k = m' + 1 := by omega
              subst this; rfl
        have hMT_eq : Module.flatDimension T M = ((m' + 2 : ℕ) : WithBot ℕ∞) := by
          rw [hshift, hM_eq]; rfl
        have hMT_ne_top : Module.flatDimension T M ≠ ⊤ := by
          rw [hMT_eq]
          intro htop
          exact ENat.natCast_ne_top (m' + 2) (WithBot.coe_injective htop)
        calc (((m' + 1 : ℕ) : WithBot ℕ∞) + 1)
            = ((m' + 2 : ℕ) : WithBot ℕ∞) := rfl
          _ = Module.flatDimension T M := hMT_eq.symm
          _ ≤ Ring.finitisticFlatDimension.{v} T :=
              Ring.flatDimension_le_finitisticFlatDimension (ModuleCat.of T M) hMT_ne_top

/-- For any nontrivial commutative ring `R`, `FPD(R) + 1 ≤ FPD(R⟦X⟧)` (when `R⟦X⟧` is
`Small.{v}`). -/
theorem Ring.finitisticProjectiveDimension_add_one_le_powerSeries (R : Type u) [CommRing R]
    [Nontrivial R] [Small.{v} R⟦X⟧] :
    Ring.finitisticProjectiveDimension.{v} R + 1 ≤
      Ring.finitisticProjectiveDimension.{v} R⟦X⟧ := by
  have : Small.{v} R := small_of_surjective PowerSeries.constantCoeff_surj
  have : Small.{v} (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)}) :=
    small_of_surjective Ideal.Quotient.mk_surjective
  have hX : (PowerSeries.X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ :=
    MvPowerSeries.X_mem_nonZeroDivisors
  have hXu : ¬ IsUnit (PowerSeries.X : R⟦X⟧) := fun hu ↦ by
    have h0 : IsUnit (PowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧)) :=
      hu.map PowerSeries.constantCoeff
    rw [PowerSeries.constantCoeff_X] at h0
    exact not_isUnit_zero h0
  rw [← (PowerSeries.quotientSpanXRingEquiv R).finitisticProjectiveDimension_eq]
  exact Ring.finitisticProjectiveDimension_quotient_add_one_le hX hXu

/-- For any nontrivial commutative ring `R`, `FFD(R) + 1 ≤ FFD(R⟦X⟧)` (when `R⟦X⟧` is
`Small.{v}`). -/
theorem Ring.finitisticFlatDimension_add_one_le_powerSeries (R : Type u) [CommRing R]
    [Nontrivial R] [Small.{v} R⟦X⟧] :
    Ring.finitisticFlatDimension.{v} R + 1 ≤ Ring.finitisticFlatDimension.{v} R⟦X⟧ := by
  have : Small.{v} R := small_of_surjective PowerSeries.constantCoeff_surj
  have : Small.{v} (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)}) :=
    small_of_surjective Ideal.Quotient.mk_surjective
  have hX : (PowerSeries.X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ :=
    MvPowerSeries.X_mem_nonZeroDivisors
  have hXu : ¬ IsUnit (PowerSeries.X : R⟦X⟧) := fun hu ↦ by
    have h0 : IsUnit (PowerSeries.constantCoeff (PowerSeries.X : R⟦X⟧)) :=
      hu.map PowerSeries.constantCoeff
    rw [PowerSeries.constantCoeff_X] at h0
    exact not_isUnit_zero h0
  rw [← (PowerSeries.quotientSpanXRingEquiv R).finitisticFlatDimension_eq]
  exact Ring.finitisticFlatDimension_quotient_add_one_le hX hXu

end RegularShift
