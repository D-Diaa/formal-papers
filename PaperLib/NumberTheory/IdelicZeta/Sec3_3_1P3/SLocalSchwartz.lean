/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.ArchFunctionalEq
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.NonArchEpsilon

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# `S`-Local Schwartz Spaces, Box Decompositions, and `S`-Local Fourier Duality

Let `F` be a number field and `S_f` a finite set of finite places of `F`. This module develops the
`S`-local Schwartz--Bruhat space `SLocalSchwartz F S_f` on `SLocalAdele F S_f`, together with:

* **Existence of smooth unitary additive characters:** `exists_isSmoothUnitaryAddChar` and
  `defaultSmoothUnitaryAddChar` on any nonarchimedean local field `K`.
* **Canonical `S`-local Haar measure:** `archAdeleMeasure F` on `InfiniteAdeleRing F` (obtained by
  pushing forward Lebesgue volume along `(InfiniteAdeleRing.ringEquiv_mixedSpace F).symm`) and
  `sLocalMeasure μ` on `SLocalAdele F S_f`.
* **`S`-local Schwartz space & pure tensors:** `SLocalSchwartz F S_f`, `sLocalPureTensor`,
  `sLocalPureTensor_mem`, `sLocalUnramifiedPureTensor`, and the finite disjoint coset-box sum
  decomposition `exists_finset_box_sum_of_mem_sLocalSchwartz`.
* **`S`-local Fourier transform & inversion:** `sLocalFourier`, linearity
  (`sLocalFourier_add_of_mem_sLocalSchwartz`, `sLocalFourier_smul`), pure-tensor factorization
  (`sLocalFourier_sLocalPureTensor`), invariance (`sLocalFourier_mem_sLocalSchwartz`), and Fourier
  inversion (`sLocalFourier_sLocalFourier_apply`) under self-dual non-archimedean Haar measures.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.mixedEmbedding SchwartzMap Set TauCeti TauCeti.GlobalNumberFields
  Topology ValuativeRel
open scoped BigOperators ENNReal FourierTransform NNReal Pointwise Real Topology

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### 1. Existence of Smooth Nontrivial Unitary Additive Characters -/

section SmoothAddCharExistence

private lemma one_notMem_valuationBall_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    (1 : K) ∉ valuationBall K 1 := by
  intro h1
  rcases (mem_valuationBall_iff (K := K) (x := 1) (n := 1)).mp h1 with h0 | hle
  · exact one_ne_zero h0
  · rw [map_one, ← WithZero.exp_zero] at hle
    have hle' : (1 : ℤ) ≤ 0 := WithZero.exp_le_exp.mp hle
    omega

private lemma exists_nontrivial_addMonoidHom_addCircle
    {Q : Type*} [AddCommGroup Q] {x₀ : Q} (hx₀ : x₀ ≠ 0) :
    ∃ g : Q →+ AddCircle (1 : ℝ), g x₀ ≠ 0 := by
  have hbaer : Module.Baer ℤ (AddCircle (1 : ℝ)) :=
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    Module.Baer.of_divisible (AddCircle (1 : ℝ))
  let zmult : ℤ →+ Q :=
    { toFun n := n • x₀
      map_zero' := zero_zsmul x₀
      map_add' a b := add_zsmul x₀ a b }
  let C : AddSubgroup Q := zmult.range
  have hx₀_mem : x₀ ∈ C := ⟨1, one_zsmul x₀⟩
  by_cases hfin : IsOfFinAddOrder x₀
  · set d : ℕ := addOrderOf x₀
    have hd_pos : 0 < d := hfin.addOrderOf_pos
    have hd_ne_one : d ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero x₀
      change d • x₀ = 0 at h0
      rw [h1, one_nsmul] at h0
      exact hx₀ h0
    have hd_ge_two : 2 ≤ d := by omega
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    let f : ℤ →+ AddCircle (1 : ℝ) :=
      { toFun n := (((n : ℝ) / (d : ℝ) : ℝ) : AddCircle (1 : ℝ))
        map_zero' := by simp
        map_add' a b := by push_cast; rw [add_div, AddCircle.coe_add] }
    have hker : zmult.ker ≤ f.ker := by
      intro n hn
      rw [AddMonoidHom.mem_ker] at hn
      change n • x₀ = 0 at hn
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero] at hn
      obtain ⟨k, rfl⟩ := hn
      rw [AddMonoidHom.mem_ker]
      change ((((((addOrderOf x₀ : ℤ) * k : ℤ) : ℝ) / (d : ℝ) : ℝ)) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_eq_zero_iff]
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one]
      change (k : ℝ) = (((d : ℤ) * k : ℤ) : ℝ) / (d : ℝ)
      push_cast
      field_simp [hd_real_pos.ne']
    let eQ : (ℤ ⧸ zmult.ker) ≃+ C := QuotientAddGroup.quotientKerEquivRange zmult
    let qHom : C →+ AddCircle (1 : ℝ) :=
      (QuotientAddGroup.lift _ f hker).comp eQ.symm.toAddMonoidHom
    obtain ⟨g, hg⟩ := hbaer.extension_property_addMonoidHom
      C.subtype Subtype.val_injective qHom
    refine ⟨g, fun h0 ↦ ?_⟩
    have hmap : eQ (QuotientAddGroup.mk 1) = ⟨x₀, hx₀_mem⟩ :=
      Subtype.ext (one_zsmul x₀)
    have hq1 : qHom ⟨x₀, hx₀_mem⟩ = f 1 := by
      rw [← hmap]
      simp [qHom]
    have hval := DFunLike.congr_fun hg ⟨x₀, hx₀_mem⟩
    change g x₀ = qHom ⟨x₀, hx₀_mem⟩ at hval
    rw [hq1, h0] at hval
    have hcoe : ((((1 : ℤ) : ℝ) / (d : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (0 : AddCircle (1 : ℝ)) :=
      hval.symm
    rw [AddCircle.coe_eq_zero_iff] at hcoe
    obtain ⟨n, hn⟩ := hcoe
    have hn' : (n : ℝ) = 1 / (d : ℝ) := by simpa using hn
    have hlt : (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by
      refine ⟨by rw [hn']; positivity, ?_⟩
      rw [hn', div_lt_one hd_real_pos]
      exact_mod_cast (by omega : 1 < d)
    have hlt' : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
    omega
  · let f : ℤ →+ AddCircle (1 : ℝ) :=
      { toFun n := (((n : ℝ) / (2 : ℝ) : ℝ) : AddCircle (1 : ℝ))
        map_zero' := by simp
        map_add' a b := by push_cast; rw [add_div, AddCircle.coe_add] }
    have hker : zmult.ker ≤ f.ker := by
      intro n hn
      rw [AddMonoidHom.mem_ker] at hn
      change n • x₀ = 0 at hn
      by_cases hn0 : n = 0
      · subst hn0; exact f.map_zero
      · exfalso
        refine hfin (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n.natAbs, Int.natAbs_pos.mpr hn0, ?_⟩)
        rcases Int.natAbs_eq n with h | h
        · have h1 : (n.natAbs : ℤ) • x₀ = 0 := h ▸ hn
          simpa using h1
        · have h1 : (n.natAbs : ℤ) • x₀ = 0 := by
            have hneg : -((n.natAbs : ℤ) • x₀) = 0 := by rwa [← neg_zsmul, ← h]
            exact neg_eq_zero.mp hneg
          simpa using h1
    let eQ : (ℤ ⧸ zmult.ker) ≃+ C := QuotientAddGroup.quotientKerEquivRange zmult
    let qHom : C →+ AddCircle (1 : ℝ) :=
      (QuotientAddGroup.lift _ f hker).comp eQ.symm.toAddMonoidHom
    obtain ⟨g, hg⟩ := hbaer.extension_property_addMonoidHom
      C.subtype Subtype.val_injective qHom
    refine ⟨g, fun h0 ↦ ?_⟩
    have hmap : eQ (QuotientAddGroup.mk 1) = ⟨x₀, hx₀_mem⟩ :=
      Subtype.ext (one_zsmul x₀)
    have hq1 : qHom ⟨x₀, hx₀_mem⟩ = f 1 := by
      rw [← hmap]
      simp [qHom]
    have hval := DFunLike.congr_fun hg ⟨x₀, hx₀_mem⟩
    change g x₀ = qHom ⟨x₀, hx₀_mem⟩ at hval
    rw [hq1, h0] at hval
    have hcoe : ((((1 : ℤ) : ℝ) / (2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (0 : AddCircle (1 : ℝ)) :=
      hval.symm
    rw [AddCircle.coe_eq_zero_iff] at hcoe
    obtain ⟨n, hn⟩ := hcoe
    have hn' : (n : ℝ) = 1 / 2 := by simpa using hn
    have hlt : (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have hlt' : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
    omega

/-- **Existence of smooth nontrivial unitary additive characters:** every nonarchimedean local
field `K` admits a continuous unitary additive character `ψ : AddChar K ℂ` with `ψ ≠ 1`. -/
theorem exists_isSmoothUnitaryAddChar (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    ∃ ψ : AddChar K ℂ, IsSmoothUnitaryAddChar ψ := by
  let H : AddSubgroup K := valuationBallAddSubgroup K 1
  let q : K →+ K ⧸ H := QuotientAddGroup.mk' H
  have hq1 : q 1 ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
    exact one_notMem_valuationBall_one K h0
  obtain ⟨g, hg1⟩ := exists_nontrivial_addMonoidHom_addCircle hq1
  let eC : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let ψ : AddChar K ℂ :=
    { toFun x := (eC (g (q x)) : ℂ)
      map_zero_eq_one' := by
        simp [eC, AddCircle.homeomorphCircle_apply]
      map_add_eq_mul' x y := by
        simp [eC, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add, Circle.coe_mul] }
  have hloc : IsLocallyConstant ψ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h0_mem : (0 : K) ∈ valuationBall K 1 := zero_mem_valuationBall 1
    have hnhd : {y : K | y - x ∈ valuationBall K 1} ∈ 𝓝 x :=
      (continuous_sub_right x).continuousAt.preimage_mem_nhds
        ((isOpen_valuationBall' 1).mem_nhds (by simp [h0_mem]))
    filter_upwards [hnhd] with y hy
    have hqy : q y = q x := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      have hneg : -y + x ∈ valuationBall K 1 := by
        convert neg_mem_valuationBall hy using 1
        abel
      exact hneg
    simp [ψ, hqy]
  refine ⟨ψ, hloc.continuous, fun x ↦ Circle.norm_coe _, ⟨1, fun h1 ↦ hg1 ?_⟩⟩
  have hc1 : eC (g (q 1)) = eC 0 := by
    apply Subtype.ext
    simpa [ψ, eC, AddCircle.homeomorphCircle_apply] using h1
  exact eC.injective hc1

/-- A canonical smooth nontrivial unitary additive character on a nonarchimedean local field `K`. -/
def defaultSmoothUnitaryAddChar (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : AddChar K ℂ :=
  Classical.choose (exists_isSmoothUnitaryAddChar K)

/-- `defaultSmoothUnitaryAddChar K` is a smooth nontrivial unitary additive character. -/
theorem isSmoothUnitaryAddChar_defaultSmoothUnitaryAddChar (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    IsSmoothUnitaryAddChar (defaultSmoothUnitaryAddChar K) :=
  Classical.choose_spec (exists_isSmoothUnitaryAddChar K)

end SmoothAddCharExistence

/-! ### 2. Canonical `S`-Local Additive Haar Measure and `S`-Local Schwartz Space -/

section SLocalSchwartzDef

variable (F : Type*) [Field F] [NumberField F]

/-- Homeomorphism between `InfiniteAdeleRing F` and `mixedSpace F`. -/
@[expose] def infiniteAdeleRingHomeomorphMixedSpace : InfiniteAdeleRing F ≃ₜ mixedSpace F where
  toEquiv := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toEquiv
  continuous_toFun := InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F
  continuous_invFun := InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F

omit [NumberField F] in
/-- Pointwise evaluation of `infiniteAdeleRingHomeomorphMixedSpace`. -/
@[simp]
theorem infiniteAdeleRingHomeomorphMixedSpace_apply (x : InfiniteAdeleRing F) :
    infiniteAdeleRingHomeomorphMixedSpace F x = InfiniteAdeleRing.ringEquiv_mixedSpace F x :=
  rfl

omit [NumberField F] in
/-- Pointwise evaluation of `(infiniteAdeleRingHomeomorphMixedSpace F).symm`. -/
@[simp]
theorem infiniteAdeleRingHomeomorphMixedSpace_symm_apply (x : mixedSpace F) :
    (infiniteAdeleRingHomeomorphMixedSpace F).symm x =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x :=
  rfl

/-- Canonical archimedean Haar measure on `InfiniteAdeleRing F`, obtained by pushing forward the
Lebesgue volume measure on `mixedSpace F` via `(InfiniteAdeleRing.ringEquiv_mixedSpace F).symm`. -/
def archAdeleMeasure [MeasurableSpace (InfiniteAdeleRing F)] : Measure (InfiniteAdeleRing F) :=
  (volume : Measure (mixedSpace F)).map (infiniteAdeleRingHomeomorphMixedSpace F).symm

/-- Definitional pushforward formula for `archAdeleMeasure F`. -/
theorem archAdeleMeasure_def [MeasurableSpace (InfiniteAdeleRing F)] :
    archAdeleMeasure F =
      (volume : Measure (mixedSpace F)).map (infiniteAdeleRingHomeomorphMixedSpace F).symm := by
  rw [archAdeleMeasure]

/-- `InfiniteAdeleRing.ringEquiv_mixedSpace F` is measure-preserving from `archAdeleMeasure F` to
`volume` on `mixedSpace F`. -/
theorem measurePreserving_ringEquiv_mixedSpace
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)] :
    MeasurePreserving (InfiniteAdeleRing.ringEquiv_mixedSpace F)
      (archAdeleMeasure F) (volume : Measure (mixedSpace F)) := by
  let e := infiniteAdeleRingHomeomorphMixedSpace F
  have hm : Measurable (InfiniteAdeleRing.ringEquiv_mixedSpace F) := e.continuous.measurable
  refine ⟨hm, ?_⟩
  rw [archAdeleMeasure_def, Measure.map_map hm e.symm.continuous.measurable]
  have hid : (InfiniteAdeleRing.ringEquiv_mixedSpace F) ∘ e.symm = id :=
    funext fun x ↦ e.apply_symm_apply x
  rw [hid, Measure.map_id]

instance instSigmaFiniteArchAdeleMeasure
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)] :
    SigmaFinite (archAdeleMeasure F) :=
  (infiniteAdeleRingHomeomorphMixedSpace F).symm.measurableEmbedding.sigmaFinite_map

variable (S_f : Finset (HeightOneSpectrum (𝓞 F)))

/-- Canonical `S`-local Haar measure on `SLocalAdele F S_f` attached to a family `μ` of
non-archimedean additive Haar measures at `v ∈ S_f`. -/
def sLocalMeasure
    [MeasurableSpace (InfiniteAdeleRing F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F)) : Measure (SLocalAdele F S_f) :=
  (archAdeleMeasure F).prod (Measure.pi μ)

/-- The `S`-local Schwartz--Bruhat space `𝒮(A_{F,S})` of functions `f : SLocalAdele F S_f → ℂ`
whose finite-place slice `x_f ↦ (x_∞ ↦ f (x_∞, x_f))` belongs to
`C_c^∞(∏_{v ∈ S_f} F_v, 𝒮(mixedSpace F, ℂ))`. -/
def SLocalSchwartz : Submodule ℂ (SLocalAdele F S_f → ℂ) where
  carrier := {f : SLocalAdele F S_f → ℂ |
    ∃ Φ ∈ localSchwartzSubmodule (∀ v : S_f, v.1.adicCompletion F) (ArchSLocalTestFn F),
      ∀ x : SLocalAdele F S_f, f x = Φ x.2 (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)}
  zero_mem' := ⟨0, Submodule.zero_mem _, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨Φ, hΦ, hf⟩ ⟨Ψ, hΨ, hg⟩
    refine ⟨Φ + Ψ, Submodule.add_mem _ hΦ hΨ, fun x ↦ ?_⟩
    simp [hf x, hg x]
  smul_mem' := by
    rintro c f ⟨Φ, hΦ, hf⟩
    refine ⟨c • Φ, Submodule.smul_mem _ c hΦ, fun x ↦ ?_⟩
    simp [hf x]

variable {F S_f}

/-- Membership characterization for `SLocalSchwartz F S_f`. -/
theorem mem_sLocalSchwartz_iff {f : SLocalAdele F S_f → ℂ} :
    f ∈ SLocalSchwartz F S_f ↔
      ∃ Φ ∈ localSchwartzSubmodule (∀ v : S_f, v.1.adicCompletion F) (ArchSLocalTestFn F),
        ∀ x : SLocalAdele F S_f, f x = Φ x.2 (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) :=
  Iff.rfl

/-- Constructor for elements of `SLocalSchwartz F S_f` from a Schwartz--Bruhat function valued in
`ArchSLocalTestFn F`. -/
theorem of_mem_localSchwartzSubmodule_mem_sLocalSchwartz
    {Φ : (∀ v : S_f, v.1.adicCompletion F) → ArchSLocalTestFn F}
    (hΦ : Φ ∈ localSchwartzSubmodule (∀ v : S_f, v.1.adicCompletion F) (ArchSLocalTestFn F)) :
    (fun x : SLocalAdele F S_f ↦
      Φ x.2 (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)) ∈ SLocalSchwartz F S_f :=
  ⟨Φ, hΦ, fun _ ↦ rfl⟩

/-- Pure-tensor test function `φ ⊗ ∏_{v ∈ S_f} f_v` on `SLocalAdele F S_f`. -/
@[expose] def sLocalPureTensor (φ : ArchSLocalTestFn F)
    (f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ) : SLocalAdele F S_f → ℂ :=
  fun x ↦ φ (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ∏ v : S_f, f_v v (x.2 v)

/-- Pointwise evaluation of `sLocalPureTensor`. -/
@[simp]
theorem sLocalPureTensor_apply (φ : ArchSLocalTestFn F)
    (f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ) (x : SLocalAdele F S_f) :
    sLocalPureTensor φ f_v x =
      φ (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ∏ v : S_f, f_v v (x.2 v) :=
  rfl

/-- Every pure tensor `φ ⊗ ∏_{v ∈ S_f} f_v` with `f_v v ∈ localSchwartz (v.1.adicCompletion F)`
belongs to `SLocalSchwartz F S_f`. -/
theorem sLocalPureTensor_mem (φ : ArchSLocalTestFn F)
    {f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ}
    (hf : ∀ v : S_f, f_v v ∈ localSchwartz (v.1.adicCompletion F)) :
    sLocalPureTensor φ f_v ∈ SLocalSchwartz F S_f := by
  let g : (∀ v : S_f, v.1.adicCompletion F) → ℂ := fun x_f ↦ ∏ v : S_f, f_v v (x_f v)
  have hg_loc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x_f
    have hcoord : ∀ v : S_f, ∀ᶠ y_f : ∀ v : S_f, v.1.adicCompletion F in 𝓝 x_f,
        f_v v (y_f v) = f_v v (x_f v) := fun v ↦
      ((hf v).1.comp_continuous (continuous_apply v)).eventually_eq x_f
    have hall : ∀ᶠ y_f : ∀ v : S_f, v.1.adicCompletion F in 𝓝 x_f,
        ∀ v ∈ (Finset.univ : Finset S_f), f_v v (y_f v) = f_v v (x_f v) := by
      rw [Filter.eventually_all_finset]
      exact fun v _ ↦ hcoord v
    filter_upwards [hall] with y_f hy_f
    exact Finset.prod_congr rfl hy_f
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun v : S_f ↦ (hf v).2.isCompact) fun x_f hx_f ↦ ?_
    rw [Set.mem_pi]
    intro v _
    by_contra hv
    have hv0 : f_v v (x_f v) = 0 := by
      by_contra hne
      exact hv (subset_tsupport (f_v v) hne)
    exact hx_f (Finset.prod_eq_zero (Finset.mem_univ v) hv0)
  let Φ : (∀ v : S_f, v.1.adicCompletion F) → ArchSLocalTestFn F := fun x_f ↦ g x_f • φ
  have hΦ_loc : IsLocallyConstant Φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x_f
    filter_upwards [hg_loc.eventually_eq x_f] with y_f hy_f
    simp [Φ, hy_f]
  have hΦ_supp : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x_f hx_f ↦ ?_
    refine subset_tsupport g fun hg0 ↦ hx_f ?_
    simp [Φ, hg0]
  refine ⟨Φ, ⟨hΦ_loc, hΦ_supp⟩, fun x ↦ ?_⟩
  simp [Φ, g, smul_eq_mul, mul_comm]

/-- Canonical unramified pure tensor `φ ⊗ ∏_{v ∈ S_f} 1_{𝒪_{F_v}}` on `SLocalAdele F S_f`. -/
@[expose] def sLocalUnramifiedPureTensor (φ : ArchSLocalTestFn F) : SLocalAdele F S_f → ℂ :=
  sLocalPureTensor φ (fun v ↦ (𝒪[v.1.adicCompletion F] : Set (v.1.adicCompletion F)).indicator 1)

/-- Definitional formula for `sLocalUnramifiedPureTensor`. -/
theorem sLocalUnramifiedPureTensor_def (φ : ArchSLocalTestFn F) :
    sLocalUnramifiedPureTensor (S_f := S_f) φ =
      sLocalPureTensor φ
        (fun v ↦ (𝒪[v.1.adicCompletion F] : Set (v.1.adicCompletion F)).indicator 1) :=
  rfl

/-- `sLocalUnramifiedPureTensor φ` belongs to `SLocalSchwartz F S_f`. -/
theorem sLocalUnramifiedPureTensor_mem (φ : ArchSLocalTestFn F) :
    sLocalUnramifiedPureTensor (S_f := S_f) φ ∈ SLocalSchwartz F S_f :=
  sLocalPureTensor_mem φ fun v ↦
    localSchwartz_indicator_isCompact_isOpen
      (IsNonarchimedeanLocalField.isCompact_closedBall (v.1.adicCompletion F) 1)
      Valuation.isOpen_integer (1 : ℂ)

end SLocalSchwartzDef

/-! ### 3. Finite Disjoint Coset-Box Decomposition of `SLocalSchwartz` -/

section BoxDecomposition

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

private lemma sub_mem_valuationBall' {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℤ} {x y : K}
    (hx : x ∈ valuationBall K n) (hy : y ∈ valuationBall K n) :
    x - y ∈ valuationBall K n := by
  rw [sub_eq_add_neg]
  exact add_mem_valuationBall hx (neg_mem_valuationBall hy)

private lemma exists_finset_le_bound {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∃ B : ℤ, ∀ a ∈ s, f a ≤ B := by
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert b s _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max (f b) B, fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact (hB a has).trans (le_max_right _ _)

private lemma exists_finset_ge_bound {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∃ B : ℤ, ∀ a ∈ s, B ≤ f a := by
  obtain ⟨B, hB⟩ := exists_finset_le_bound s (fun a ↦ -f a)
  exact ⟨-B, fun a ha ↦ neg_le.mp (hB a ha)⟩

private lemma exists_valuationBall_subset_nhds_zero (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ n : ℤ, (valuationBall K n : Set K) ⊆ U := by
  let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
  have hU1 : e ⁻¹' U ∈ 𝓝 (0 : Fin 1 → K) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa [e] using hU)
  obtain ⟨n, hn⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero (F := K) (d := 1) hU1
  refine ⟨n, fun x hx ↦ ?_⟩
  have hmem : e.symm x ∈ localLatticeBox K 1 n :=
    mem_localLatticeBox_iff.mpr fun _ ↦ hx
  have hres := hn hmem
  simpa [e] using hres

private lemma exists_cosets_valuationBall_of_le (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {M N : ℤ} (hMN : M ≤ N) :
    ∃ R : Finset K,
      (∀ r ∈ R, r ∈ valuationBall K M) ∧
      ((valuationBall K M : Set K) = ⋃ r ∈ R, (r +ᵥ (valuationBall K N : Set K))) ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        Disjoint (r₁ +ᵥ (valuationBall K N : Set K)) (r₂ +ᵥ (valuationBall K N : Set K))) := by
  let e : (Fin 1 → K) ≃ₜ K := Homeomorph.funUnique (Fin 1) K
  have hcomp1 : IsCompact (e.symm '' (valuationBall K M : Set K)) :=
    (isCompact_valuationBall' (K := K) M).image e.symm.continuous
  obtain ⟨R₁, hR₁_mem, hR₁_disj, hR₁_cov⟩ :=
    exists_coset_representatives_localLatticeBox (F := K) (d := 1) hcomp1 N
  refine ⟨R₁.image e, ?_, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hya⟩ := hR₁_mem a ha
    rcases hy with ⟨x, hxM, rfl⟩
    have h0 : x - a 0 ∈ valuationBall K N := mem_localLatticeBox_iff.mp hya 0
    have h0' : x - a 0 ∈ valuationBall K M := valuationBall_antitone' hMN h0
    have ha0 : a 0 = x - (x - a 0) := by abel
    change a 0 ∈ valuationBall K M
    rw [ha0]
    exact sub_mem_valuationBall' hxM h0'
  · ext x
    simp only [Finset.mem_image, Set.mem_iUnion, exists_prop, exists_exists_and_eq_and,
      Set.mem_vadd_set, vadd_eq_add]
    constructor
    · intro hx
      obtain ⟨a, ha, hxa⟩ := hR₁_cov (e.symm x) (Set.mem_image_of_mem _ hx)
      rcases hxa with ⟨u, hu, hau⟩
      refine ⟨a, ha, u 0, mem_localLatticeBox_iff.mp hu 0, ?_⟩
      have h0 := congrFun hau 0
      simpa [e] using h0
    · rintro ⟨a, ha, u, hu, rfl⟩
      obtain ⟨y, hy, hya⟩ := hR₁_mem a ha
      rcases hy with ⟨z, hzM, rfl⟩
      have h0 : z - a 0 ∈ valuationBall K M :=
        valuationBall_antitone' hMN (mem_localLatticeBox_iff.mp hya 0)
      have ha0 : a 0 ∈ valuationBall K M := by
        have : a 0 = z - (z - a 0) := by abel
        rw [this]
        exact sub_mem_valuationBall' hzM h0
      exact add_mem_valuationBall ha0 (valuationBall_antitone' hMN hu)
  · intro r₁ hr₁ r₂ hr₂ hne
    rcases Finset.mem_image.mp hr₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨a₂, ha₂, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg e h)
    rw [Set.disjoint_left]
    rintro x ⟨u₁, hu₁, hu₁_eq⟩ ⟨u₂, hu₂, hu₂_eq⟩
    have hdis := Set.disjoint_left.mp (hR₁_disj a₁ ha₁ a₂ ha₂ ha_ne)
    have hmem1 : (fun _ : Fin 1 ↦ x) ∈ a₁ +ᵥ (localLatticeBox K 1 N : Set (Fin 1 → K)) := by
      refine ⟨fun _ ↦ u₁, mem_localLatticeBox_iff.mpr fun _ ↦ hu₁, ?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      exact hu₁_eq
    have hmem2 : (fun _ : Fin 1 ↦ x) ∈ a₂ +ᵥ (localLatticeBox K 1 N : Set (Fin 1 → K)) := by
      refine ⟨fun _ ↦ u₂, mem_localLatticeBox_iff.mpr fun _ ↦ hu₂, ?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      exact hu₂_eq
    exact hdis hmem1 hmem2

private lemma exists_uniform_radius_and_bound
    (Φ : (∀ v : S_f, v.1.adicCompletion F) → ArchSLocalTestFn F)
    (hΦ : IsLocallyConstant Φ ∧ HasCompactSupport Φ) :
    ∃ (M N : ℤ), M ≤ N ∧
      (∀ x y : ∀ v : S_f, v.1.adicCompletion F,
        (∀ v : S_f, x v ∈ y v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)) →
        Φ x = Φ y) ∧
      (∀ x ∈ tsupport Φ, ∀ v : S_f, x v ∈ valuationBall (v.1.adicCompletion F) M) := by
  let X := ∀ v : S_f, v.1.adicCompletion F
  let box (a : X) (n : ℤ) : Set X :=
    Set.univ.pi fun v : S_f ↦ (a v +ᵥ (valuationBall (v.1.adicCompletion F) n : Set _))
  have hbox_open (a : X) (n : ℤ) : IsOpen (box a n) := by
    refine isOpen_set_pi Set.finite_univ fun v _ ↦ ?_
    exact (Homeomorph.addLeft (a v)).isOpenMap _ (isOpen_valuationBall' n)
  have hmem_box_self (a : X) (n : ℤ) : a ∈ box a n := by
    rw [Set.mem_pi]
    intro v _
    exact ⟨0, zero_mem_valuationBall n, add_zero (a v)⟩
  have hbox_mono {a : X} {m n : ℤ} (hmn : m ≤ n) : box a n ⊆ box a m := by
    intro x hx
    rw [Set.mem_pi] at hx ⊢
    intro v hv
    rcases hx v hv with ⟨u, hu, hux⟩
    exact ⟨u, valuationBall_antitone' hmn hu, hux⟩
  have hbox_trans {a b : X} {n : ℤ} (hb : b ∈ box a n) : box b n ⊆ box a n := by
    intro x hx
    rw [Set.mem_pi] at hb hx ⊢
    intro v hv
    rcases hb v hv with ⟨u₁, hu₁, hub⟩
    rcases hx v hv with ⟨u₂, hu₂, hux⟩
    refine ⟨u₁ + u₂, add_mem_valuationBall hu₁ hu₂, ?_⟩
    change a v + (u₁ + u₂) = x v
    have h1 : a v + u₁ = b v := hub
    have h2 : b v + u₂ = x v := hux
    rw [← add_assoc, h1, h2]
  have hloc_box : ∀ a : X, ∃ m : ℤ, ∀ x ∈ box a m, Φ x = Φ a := by
    intro a
    have hnhd : {x : X | Φ x = Φ a} ∈ Filter.pi fun v : S_f ↦ 𝓝 (a v) := by
      rw [← nhds_pi]
      exact hΦ.1.eventually_eq a
    rw [Filter.mem_pi] at hnhd
    obtain ⟨I, _, U, hU_nhds, hU_sub⟩ := hnhd
    have hm_v : ∀ v : S_f,
        ∃ m : ℤ, (a v +ᵥ (valuationBall (v.1.adicCompletion F) m : Set _)) ⊆ U v := by
      intro v
      have h0 : (-a v) +ᵥ U v ∈ 𝓝 (0 : v.1.adicCompletion F) := by
        have hpre :
            (fun z : v.1.adicCompletion F ↦ a v + z) ⁻¹' U v ∈ 𝓝 (0 : v.1.adicCompletion F) :=
          (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
            (by simpa using hU_nhds v)
        refine Filter.mem_of_superset hpre fun z hz ↦ ?_
        exact ⟨a v + z, hz, by simp⟩
      obtain ⟨m, hm⟩ := exists_valuationBall_subset_nhds_zero (v.1.adicCompletion F) h0
      refine ⟨m, fun y hy ↦ ?_⟩
      rcases hy with ⟨u, hu, huy⟩
      rcases hm hu with ⟨w, hw, hwu⟩
      have hwu' : -a v + w = u := hwu
      have huy' : a v + u = y := huy
      have hyw : y = w := by rw [← huy', ← hwu', add_neg_cancel_left]
      rwa [hyw]
    choose m_v hm_v using hm_v
    obtain ⟨B, hB⟩ := exists_finset_le_bound (Finset.univ : Finset S_f) m_v
    refine ⟨B, fun x hx ↦ hU_sub ?_⟩
    rw [Set.mem_pi] at hx ⊢
    intro v _
    exact hm_v v (hbox_mono (hB v (Finset.mem_univ v)) hx v (Set.mem_univ v))
  choose m_loc hm_loc using hloc_box
  let K : Set X := tsupport Φ
  have hK_comp : IsCompact K := hΦ.2
  obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover (fun a : X ↦ box a (m_loc a))
    (fun a ↦ hbox_open a (m_loc a)) (fun a _ ↦ Set.mem_iUnion_of_mem a (hmem_box_self a _))
  obtain ⟨N, hN⟩ := exists_finset_le_bound s m_loc
  have hM_v : ∀ v : S_f, ∃ M : ℤ, M ≤ N ∧
      ∀ x ∈ K, x v ∈ valuationBall (v.1.adicCompletion F) M := by
    intro v
    have hcomp_v : IsCompact ((fun x : X ↦ x v) '' K) :=
      hK_comp.image (continuous_apply v)
    obtain ⟨t, ht_cov⟩ := hcomp_v.elim_finite_subcover
      (fun k : ℕ ↦ (valuationBall (v.1.adicCompletion F) (-(k : ℤ)) : Set _))
      (fun k ↦ isOpen_valuationBall' _)
      (fun y _ ↦ by
        rw [Set.mem_iUnion]
        by_cases hy0 : y = 0
        · exact ⟨0, hy0 ▸ zero_mem_valuationBall _⟩
        · set n : ℤ := (normalizedValuation (v.1.adicCompletion F) (Units.mk0 y hy0)).toAdd
          refine ⟨n.natAbs, ?_⟩
          rw [mem_valuationBall_iff]
          right
          have hc := normalizedValuationWithZero_coe (Units.mk0 y hy0)
          rw [Units.val_mk0] at hc
          rw [hc, ← ofAdd_toAdd (normalizedValuation _ (Units.mk0 y hy0)),
            ← WithZero.exp_eq_coe_ofAdd]
          exact WithZero.exp_le_exp.mpr (by omega))
    obtain ⟨B_t, hB_t⟩ := exists_finset_ge_bound t (fun k : ℕ ↦ -(k : ℤ))
    refine ⟨min N B_t, min_le_left _ _, fun x hx ↦ ?_⟩
    have hy_mem := ht_cov (Set.mem_image_of_mem _ hx)
    simp only [Set.mem_iUnion, exists_prop] at hy_mem
    obtain ⟨k, hk, hyk⟩ := hy_mem
    exact valuationBall_antitone' ((min_le_right _ _).trans (hB_t k hk)) hyk
  choose M_v _ hM_v_mem using hM_v
  obtain ⟨B_M, hB_M⟩ := exists_finset_ge_bound (Finset.univ : Finset S_f) M_v
  refine ⟨min N B_M, N, min_le_left _ _, fun x y hxy ↦ ?_, fun x hx v ↦ ?_⟩
  · have hx_in_box : x ∈ box y N := by
      rw [Set.mem_pi]
      exact fun v _ ↦ hxy v
    by_cases hyK : y ∈ K
    · have ha_mem := hs_cov hyK
      simp only [Set.mem_iUnion, exists_prop] at ha_mem
      obtain ⟨a, ha, hya⟩ := ha_mem
      have hxa : x ∈ box a (m_loc a) :=
        hbox_trans hya (hbox_mono (hN a ha) hx_in_box)
      rw [hm_loc a x hxa, hm_loc a y hya]
    · have hΦy : Φ y = 0 := by
        by_contra hne
        exact hyK (subset_tsupport Φ hne)
      by_cases hxK : x ∈ K
      · have ha_mem := hs_cov hxK
        simp only [Set.mem_iUnion, exists_prop] at ha_mem
        obtain ⟨a, ha, hxa⟩ := ha_mem
        have hy_box : y ∈ box a (m_loc a) := by
          rw [Set.mem_pi] at hxa ⊢
          intro v _
          rcases hxa v (Set.mem_univ v) with ⟨u₁, hu₁, h1⟩
          rcases hxy v with ⟨u₂, hu₂, h2⟩
          have hu₂' : u₂ ∈ valuationBall (v.1.adicCompletion F) (m_loc a) :=
            valuationBall_antitone' (hN a ha) hu₂
          refine ⟨u₁ - u₂, sub_mem_valuationBall' hu₁ hu₂', ?_⟩
          change a v + (u₁ - u₂) = y v
          have h1' : a v + u₁ = x v := h1
          have h2' : y v + u₂ = x v := h2
          rw [← add_sub_assoc, h1', ← h2', add_sub_cancel_right]
        rw [hm_loc a x hxa, hm_loc a y hy_box]
      · have hΦx : Φ x = 0 := by
          by_contra hne
          exact hxK (subset_tsupport Φ hne)
        rw [hΦx, hΦy]
  · exact valuationBall_antitone'
      ((min_le_right _ _).trans (hB_M v (Finset.mem_univ v))) (hM_v_mem v x hx)

/-- **Finite disjoint coset-box decomposition of `SLocalSchwartz`:** every
`f ∈ SLocalSchwartz F S_f` equals a finite sum (indexed by `Fin m`) of pure tensors
`φ_i ⊗ ∏_{v ∈ S_f} 1_{c_{i,v} + ϖ_v^N 𝒪_{F_v}}` over pairwise disjoint coset boxes of a common
valuation radius `N : ℤ`. -/
theorem exists_finset_box_sum_of_mem_sLocalSchwartz
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f) :
    ∃ (m : ℕ) (c : Fin m → ∀ v : S_f, v.1.adicCompletion F) (N : ℤ)
      (φ : Fin m → ArchSLocalTestFn F),
      ∀ x : SLocalAdele F S_f,
        f x = ∑ i : Fin m, sLocalPureTensor (φ i)
          (fun v ↦ (c i v +ᵥ
            (valuationBall (v.1.adicCompletion F) N : Set (v.1.adicCompletion F))).indicator 1)
          x := by
  obtain ⟨Φ, hΦ, hfΦ⟩ := hf
  obtain ⟨M, N, hMN, hΦ_const, hK_M⟩ := exists_uniform_radius_and_bound Φ hΦ
  choose R hR_mem hR_cov hR_disj using fun v : S_f ↦
    exists_cosets_valuationBall_of_le (v.1.adicCompletion F) hMN
  obtain ⟨m, ⟨e_fin⟩⟩ : ∃ m : ℕ, Nonempty (Fin m ≃ ∀ v : S_f, R v) :=
    ⟨Fintype.card (∀ v : S_f, R v), ⟨(Fintype.equivFin (∀ v : S_f, R v)).symm⟩⟩
  refine ⟨m, fun k v ↦ (e_fin k v).1, N, fun k ↦ Φ (fun v ↦ (e_fin k v).1), fun x ↦ ?_⟩
  rw [hfΦ x]
  simp only [sLocalPureTensor_apply]
  by_cases hxM : ∀ v : S_f, x.2 v ∈ valuationBall (v.1.adicCompletion F) M
  · have hex_v : ∀ v : S_f, ∃ r : R v,
        x.2 v ∈ (r.1 +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)) := by
      intro v
      have hxv := hxM v
      rw [hR_cov v] at hxv
      simp only [Set.mem_iUnion, exists_prop] at hxv
      obtain ⟨r, hr, hxr⟩ := hxv
      exact ⟨⟨r, hr⟩, hxr⟩
    choose r₀ hr₀ using hex_v
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin m, e_fin k₀ = r₀ := ⟨e_fin.symm r₀, e_fin.apply_symm_apply r₀⟩
    have hck₀ (v : S_f) : (e_fin k₀ v).1 = (r₀ v).1 :=
      congrArg (fun g : ∀ v : S_f, R v ↦ (g v).1) hk₀
    rw [Finset.sum_eq_single k₀]
    · have hprod1 : (∏ v : S_f,
          ((e_fin k₀ v).1 +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator
            (1 : v.1.adicCompletion F → ℂ) (x.2 v)) = 1 :=
        Finset.prod_eq_one fun v _ ↦ by
          rw [hck₀ v, Set.indicator_of_mem (hr₀ v), Pi.one_apply]
      rw [hprod1, mul_one, hΦ_const x.2 (fun v ↦ (e_fin k₀ v).1) fun v ↦ ?_]
      rw [hck₀ v]
      exact hr₀ v
    · intro k _ hkk₀
      have hv_ne : ∃ v : S_f, e_fin k v ≠ r₀ v := by
        by_contra hall
        push Not at hall
        exact hkk₀ (e_fin.injective (by rw [hk₀]; exact funext hall))
      obtain ⟨v₀, hv₀⟩ := hv_ne
      have hnot_mem :
          x.2 v₀ ∉ ((e_fin k v₀).1 +ᵥ (valuationBall (v₀.1.adicCompletion F) N : Set _)) := by
        intro hmem
        have hdis := Set.disjoint_left.mp
          (hR_disj v₀ (e_fin k v₀).1 (e_fin k v₀).2 (r₀ v₀).1 (r₀ v₀).2
            (Subtype.coe_ne_coe.mpr hv₀))
        exact hdis hmem (hr₀ v₀)
      have hprod0 : (∏ v : S_f,
          ((e_fin k v).1 +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator
            (1 : v.1.adicCompletion F → ℂ) (x.2 v)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀)
          (Set.indicator_of_notMem hnot_mem (1 : v₀.1.adicCompletion F → ℂ))
      rw [hprod0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot
  · push Not at hxM
    obtain ⟨v₀, hv₀⟩ := hxM
    have hxK : x.2 ∉ tsupport Φ := fun hxK ↦ hv₀ (hK_M x.2 hxK v₀)
    have hΦx : Φ x.2 = 0 := by
      by_contra hne
      exact hxK (subset_tsupport Φ hne)
    rw [hΦx]
    change (0 : ℂ) = _
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot_mem :
        x.2 v₀ ∉ ((e_fin k v₀).1 +ᵥ (valuationBall (v₀.1.adicCompletion F) N : Set _)) := by
      rintro ⟨u, hu, hxu⟩
      refine hv₀ ?_
      have hxu' : (e_fin k v₀).1 + u = x.2 v₀ := hxu
      rw [← hxu']
      exact add_mem_valuationBall (hR_mem v₀ (e_fin k v₀).1 (e_fin k v₀).2)
        (valuationBall_antitone' hMN hu)
    have hprod0 : (∏ v : S_f,
        ((e_fin k v).1 +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator
          (1 : v.1.adicCompletion F → ℂ) (x.2 v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v₀)
        (Set.indicator_of_notMem hnot_mem (1 : v₀.1.adicCompletion F → ℂ))
    rw [hprod0, mul_zero]

end BoxDecomposition

/-! ### 4. `S`-Local Fourier Transform, Pure-Tensor Factorization, and Inversion -/

section SLocalFourier

variable (F : Type*) [Field F] [NumberField F]

/-- The archimedean self-dual Fourier kernel
`2^{r₂} exp(-2πi (∑_{w real} x_w y_w + 2 ∑_{w complex} Re(x_w y_w)))` on `mixedSpace F`. -/
@[expose] def sLocalArchKernel (x y : mixedSpace F) : ℂ :=
  (2 : ℂ) ^ InfinitePlace.nrComplexPlaces F *
    Complex.exp ((-2 : ℂ) * Real.pi * Complex.I *
      (((∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * y.1 w) +
        (∑ w : {w : InfinitePlace F // w.IsComplex},
          2 * (x.2 w * y.2 w).re) : ℝ) : ℂ))

variable {F} {S_f : Finset (HeightOneSpectrum (𝓞 F))}

/-- The `S`-local Fourier transform on `SLocalAdele F S_f` with respect to local additive
characters `ψ_v` and additive Haar measures `μ_v` (`v ∈ S_f`). -/
@[expose] def sLocalFourier
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [MeasurableSpace (InfiniteAdeleRing F)]
    (f : SLocalAdele F S_f → ℂ) (y : SLocalAdele F S_f) : ℂ :=
  ∫ x : SLocalAdele F S_f,
    f x * (sLocalArchKernel F
      (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
      (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) *
      ∏ v : S_f, ψ v (x.2 v * y.2 v))
    ∂(sLocalMeasure F S_f μ)

/-- Defining integral formula for `sLocalFourier`. -/
theorem sLocalFourier_def
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [MeasurableSpace (InfiniteAdeleRing F)]
    (f : SLocalAdele F S_f → ℂ) (y : SLocalAdele F S_f) :
    sLocalFourier ψ μ f y =
      ∫ x : SLocalAdele F S_f,
        f x * (sLocalArchKernel F
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) *
          ∏ v : S_f, ψ v (x.2 v * y.2 v))
        ∂(sLocalMeasure F S_f μ) :=
  rfl

/-- Scaling linearity of `sLocalFourier`. -/
@[simp]
theorem sLocalFourier_smul
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    (c : ℂ) (f : SLocalAdele F S_f → ℂ)
    [MeasurableSpace (InfiniteAdeleRing F)] :
    sLocalFourier ψ μ (c • f) = c • sLocalFourier ψ μ f := by
  ext y
  rw [Pi.smul_apply, sLocalFourier_def, sLocalFourier_def, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sLocalPureTensor_kernel
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    (φ : ArchSLocalTestFn F)
    {f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ}
    (hf : ∀ v : S_f, f_v v ∈ localSchwartz (v.1.adicCompletion F))
    (y : SLocalAdele F S_f) :
    Integrable (fun x : SLocalAdele F S_f ↦
      sLocalPureTensor φ f_v x * (sLocalArchKernel F
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) *
        ∏ v : S_f, ψ v (x.2 v * y.2 v)))
      (sLocalMeasure F S_f μ) := by
  let gA : InfiniteAdeleRing F → ℂ := fun x₁ ↦
    φ (InfiniteAdeleRing.ringEquiv_mixedSpace F x₁) *
      sLocalArchKernel F (InfiniteAdeleRing.ringEquiv_mixedSpace F x₁)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1)
  let gF : (∀ v : S_f, v.1.adicCompletion F) → ℂ := fun x₂ ↦
    ∏ v : S_f, f_v v (x₂ v) * ψ v (x₂ v * y.2 v)
  have heq : (fun x : SLocalAdele F S_f ↦
      sLocalPureTensor φ f_v x * (sLocalArchKernel F
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) *
        ∏ v : S_f, ψ v (x.2 v * y.2 v))) =
      fun x ↦ gA x.1 * gF x.2 := by
    ext x
    dsimp only [sLocalPureTensor, gA, gF]
    have hprod : (∏ v : S_f, f_v v (x.2 v)) * (∏ v : S_f, ψ v (x.2 v * y.2 v)) =
        ∏ v : S_f, f_v v (x.2 v) * ψ v (x.2 v * y.2 v) :=
      (Finset.prod_mul_distrib).symm
    rw [← hprod]
    ring
  rw [heq]
  have hgA : Integrable gA (archAdeleMeasure F) := by
    have hmp := (measurePreserving_ringEquiv_mixedSpace F).integrable_comp_emb
      (infiniteAdeleRingHomeomorphMixedSpace F).measurableEmbedding
      (g := fun u : mixedSpace F ↦
        φ u * sLocalArchKernel F u (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1))
    refine hmp.mpr ?_
    refine φ.integrable.norm.mul_const ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F) |>.mono' ?_ ?_
    · have hcont : Continuous fun u : mixedSpace F ↦
          φ u * sLocalArchKernel F u (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) := by
        unfold sLocalArchKernel
        fun_prop
      exact hcont.aestronglyMeasurable
    · refine .of_forall fun u ↦ ?_
      dsimp only [sLocalArchKernel]
      set r : ℝ := (∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w *
          (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1).1 w) +
        (∑ w : {w : InfinitePlace F // w.IsComplex},
          2 * (u.2 w * (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1).2 w).re)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_exp]
      have hre : ((-2 : ℂ) * Real.pi * Complex.I * (r : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre, Real.exp_zero, mul_one]
  have hgF : Integrable gF (Measure.pi μ) := by
    change Integrable (fun x₂ : ∀ v : S_f, v.1.adicCompletion F ↦
      ∏ v : S_f, (fun z ↦ f_v v z * ψ v (z * y.2 v)) (x₂ v)) (Measure.pi μ)
    refine Integrable.fintype_prod_dep (f := fun v z ↦ f_v v z * ψ v (z * y.2 v)) fun v : S_f ↦ ?_
    refine (localSchwartz_integrable (μ v) (hf v)).norm.mono' ?_ (.of_forall fun z ↦ ?_)
    · exact ((hf v).1.continuous.mul
        ((hψ v).1.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    · rw [norm_mul, (hψ v).2.1, mul_one]
  exact hgA.mul_prod hgF

/-- **Pure-tensor factorization of `sLocalFourier`:**
`sLocalFourier ψ μ (φ ⊗ ∏_{v ∈ S_f} f_v) =`
`(archFourier φ) ⊗ ∏_{v ∈ S_f} (nonArchFourier (ψ v) (μ v) (f_v v))`. -/
theorem sLocalFourier_sLocalPureTensor
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    (ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    (φ : ArchSLocalTestFn F)
    (f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ) :
    sLocalFourier ψ μ (sLocalPureTensor φ f_v) =
      sLocalPureTensor (archFourier φ) (fun v ↦ nonArchFourier (ψ v) (μ v) (f_v v)) := by
  ext y
  rw [sLocalFourier_def, sLocalPureTensor_apply]
  let gA : InfiniteAdeleRing F → ℂ := fun x₁ ↦
    φ (InfiniteAdeleRing.ringEquiv_mixedSpace F x₁) *
      sLocalArchKernel F (InfiniteAdeleRing.ringEquiv_mixedSpace F x₁)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1)
  let gF : (∀ v : S_f, v.1.adicCompletion F) → ℂ := fun x₂ ↦
    ∏ v : S_f, f_v v (x₂ v) * ψ v (x₂ v * y.2 v)
  have heq : (fun x : SLocalAdele F S_f ↦
      sLocalPureTensor φ f_v x * (sLocalArchKernel F
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) *
        ∏ v : S_f, ψ v (x.2 v * y.2 v))) =
      fun x ↦ gA x.1 * gF x.2 := by
    ext x
    dsimp only [sLocalPureTensor, gA, gF]
    have hprod : (∏ v : S_f, f_v v (x.2 v)) * (∏ v : S_f, ψ v (x.2 v * y.2 v)) =
        ∏ v : S_f, f_v v (x.2 v) * ψ v (x.2 v * y.2 v) :=
      (Finset.prod_mul_distrib).symm
    rw [← hprod]
    ring
  rw [heq, sLocalMeasure, integral_prod_mul gA gF]
  congr 1
  · have hcomp := (measurePreserving_ringEquiv_mixedSpace F).integral_comp
      (infiniteAdeleRingHomeomorphMixedSpace F).measurableEmbedding
      (fun u : mixedSpace F ↦ φ u * sLocalArchKernel F u
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1))
    change ∫ x₁ : InfiniteAdeleRing F, gA x₁ ∂(archAdeleMeasure F) =
      ∫ u : mixedSpace F, φ u * sLocalArchKernel F u
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) at hcomp
    rw [hcomp, archFourier_eq_integral, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [sLocalArchKernel]
    ring
  · exact integral_fintype_prod_eq_prod
      (fun (v : S_f) (z : v.1.adicCompletion F) ↦ f_v v z * ψ v (z * y.2 v))

private lemma integrable_sLocalSchwartz_kernel
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (y : SLocalAdele F S_f) :
    Integrable (fun x : SLocalAdele F S_f ↦
      f x * (sLocalArchKernel F
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) *
        ∏ v : S_f, ψ v (x.2 v * y.2 v)))
      (sLocalMeasure F S_f μ) := by
  obtain ⟨m, c, N, φ, hsum⟩ := exists_finset_box_sum_of_mem_sLocalSchwartz hf
  have hfun : (fun x : SLocalAdele F S_f ↦
      f x * (sLocalArchKernel F
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
        (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) *
        ∏ v : S_f, ψ v (x.2 v * y.2 v))) =
      fun x ↦ ∑ i : Fin m,
        sLocalPureTensor (φ i)
          (fun v ↦ (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1) x *
        (sLocalArchKernel F
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F y.1) *
          ∏ v : S_f, ψ v (x.2 v * y.2 v)) := by
    ext x
    rw [hsum x, Finset.sum_mul]
  rw [hfun]
  refine integrable_sum_finset Finset.univ fun i _ ↦
    integrable_sLocalPureTensor_kernel hψ μ (φ i) (fun v ↦ ?_) y
  have hcomp : IsCompact (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)) :=
    (isCompact_valuationBall' N).image (Homeomorph.addLeft (c i v)).continuous
  have hopen : IsOpen (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)) :=
    (Homeomorph.addLeft (c i v)).isOpenMap _ (isOpen_valuationBall' N)
  exact localSchwartz_indicator_isCompact_isOpen hcomp hopen 1

/-- Additivity of `sLocalFourier` on `SLocalSchwartz F S_f`. -/
theorem sLocalFourier_add_of_mem_sLocalSchwartz
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    {f g : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (hg : g ∈ SLocalSchwartz F S_f) :
    sLocalFourier ψ μ (f + g) = sLocalFourier ψ μ f + sLocalFourier ψ μ g := by
  ext y
  rw [Pi.add_apply, sLocalFourier_def, sLocalFourier_def, sLocalFourier_def]
  simp_rw [Pi.add_apply, add_mul]
  exact integral_add (integrable_sLocalSchwartz_kernel hψ μ hf y)
    (integrable_sLocalSchwartz_kernel hψ μ hg y)

/-- Finite-sum linearity of `sLocalFourier` on `SLocalSchwartz F S_f`. -/
theorem sLocalFourier_sum_of_mem_sLocalSchwartz
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    {κ : Type*} (s : Finset κ) (f : κ → SLocalAdele F S_f → ℂ)
    (hf : ∀ i ∈ s, f i ∈ SLocalSchwartz F S_f) :
    sLocalFourier ψ μ (∑ i ∈ s, f i) = ∑ i ∈ s, sLocalFourier ψ μ (f i) := by
  induction s using Finset.induction with
  | empty =>
    ext y
    simp [sLocalFourier_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sLocalFourier_add_of_mem_sLocalSchwartz hψ μ (hf a (Finset.mem_insert_self a s))
        ((SLocalSchwartz F S_f).sum_mem fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Invariance of `SLocalSchwartz` under `sLocalFourier`:** if `f ∈ SLocalSchwartz F S_f`, then
`sLocalFourier ψ μ f ∈ SLocalSchwartz F S_f`. -/
theorem sLocalFourier_mem_sLocalSchwartz
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f) :
    sLocalFourier ψ μ f ∈ SLocalSchwartz F S_f := by
  obtain ⟨m, c, N, φ, hsum⟩ := exists_finset_box_sum_of_mem_sLocalSchwartz hf
  let b : Fin m → ∀ v : S_f, v.1.adicCompletion F → ℂ := fun i v ↦
    (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1
  have hb_mem (i : Fin m) (v : S_f) : b i v ∈ localSchwartz (v.1.adicCompletion F) :=
    localSchwartz_indicator_isCompact_isOpen
      ((isCompact_valuationBall' N).image (Homeomorph.addLeft (c i v)).continuous)
      ((Homeomorph.addLeft (c i v)).isOpenMap _ (isOpen_valuationBall' N)) 1
  have hfeq : f = ∑ i : Fin m, sLocalPureTensor (φ i) (b i) := by
    ext x
    rw [hsum x, Finset.sum_apply]
  rw [hfeq, sLocalFourier_sum_of_mem_sLocalSchwartz hψ μ Finset.univ _
    (fun i _ ↦ sLocalPureTensor_mem (φ i) (hb_mem i))]
  refine (SLocalSchwartz F S_f).sum_mem fun i _ ↦ ?_
  rw [sLocalFourier_sLocalPureTensor μ ψ (φ i) (b i)]
  exact sLocalPureTensor_mem (archFourier (φ i)) fun v ↦
    nonArchFourier_mem_localSchwartz (hψ v) (μ v) (hb_mem i v)

/-- **`S`-local Fourier inversion on `SLocalSchwartz F S_f`:** under self-dual non-archimedean
Haar measures `IsSelfDualAddHaar (ψ v) (μ v)` for all `v ∈ S_f`, applying `sLocalFourier ψ μ`
twice reflects the argument: `sLocalFourier ψ μ (sLocalFourier ψ μ f) x = f (-x)`. -/
theorem sLocalFourier_sLocalFourier_apply
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    {μ : ∀ v : S_f, Measure (v.1.adicCompletion F)}
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    (hμ : ∀ v : S_f, IsSelfDualAddHaar (ψ v) (μ v))
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (x : SLocalAdele F S_f) :
    sLocalFourier ψ μ (sLocalFourier ψ μ f) x = f (-x) := by
  obtain ⟨m, c, N, φ, hsum⟩ := exists_finset_box_sum_of_mem_sLocalSchwartz hf
  let b : Fin m → ∀ v : S_f, v.1.adicCompletion F → ℂ := fun i v ↦
    (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1
  have hb_mem (i : Fin m) (v : S_f) : b i v ∈ localSchwartz (v.1.adicCompletion F) :=
    localSchwartz_indicator_isCompact_isOpen
      ((isCompact_valuationBall' N).image (Homeomorph.addLeft (c i v)).continuous)
      ((Homeomorph.addLeft (c i v)).isOpenMap _ (isOpen_valuationBall' N)) 1
  have hfeq : f = ∑ i : Fin m, sLocalPureTensor (φ i) (b i) := by
    ext z
    rw [hsum z, Finset.sum_apply]
  rw [hfeq, sLocalFourier_sum_of_mem_sLocalSchwartz hψ μ Finset.univ _
    (fun i _ ↦ sLocalPureTensor_mem (φ i) (hb_mem i)),
    sLocalFourier_sum_of_mem_sLocalSchwartz hψ μ Finset.univ _ fun i _ ↦ by
      rw [sLocalFourier_sLocalPureTensor μ ψ (φ i) (b i)]
      exact sLocalPureTensor_mem (archFourier (φ i)) fun v ↦
        nonArchFourier_mem_localSchwartz (hψ v) (μ v) (hb_mem i v)]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sLocalFourier_sLocalPureTensor μ ψ (φ i) (b i),
    sLocalFourier_sLocalPureTensor μ ψ (archFourier (φ i))
      (fun v ↦ nonArchFourier (ψ v) (μ v) (b i v)),
    sLocalPureTensor_apply, sLocalPureTensor_apply,
    Prod.fst_neg, map_neg, archFourier_archFourier_apply]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  exact nonArchFourier_nonArchFourier (hμ v) (hb_mem i v) (x.2 v)

/-- Every `f ∈ SLocalSchwartz F S_f` is integrable with respect to `sLocalMeasure F S_f μ`. -/
theorem sLocalSchwartz_integrable
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    (μ : ∀ v : S_f, Measure (v.1.adicCompletion F))
    [∀ v : S_f, (μ v).IsAddHaarMeasure]
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f) :
    Integrable f (sLocalMeasure F S_f μ) := by
  obtain ⟨m, c, N, φ, hsum⟩ := exists_finset_box_sum_of_mem_sLocalSchwartz hf
  have hfun : f = fun x : SLocalAdele F S_f ↦ ∑ i : Fin m,
      sLocalPureTensor (φ i)
        (fun v ↦ (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1) x :=
    funext hsum
  rw [hfun]
  refine integrable_sum_finset Finset.univ fun i _ ↦ ?_
  have hgA : Integrable (fun x₁ : InfiniteAdeleRing F ↦
      φ i (InfiniteAdeleRing.ringEquiv_mixedSpace F x₁)) (archAdeleMeasure F) := by
    have hmp := (measurePreserving_ringEquiv_mixedSpace F).integrable_comp_emb
      (infiniteAdeleRingHomeomorphMixedSpace F).measurableEmbedding (g := φ i)
    exact hmp.mpr (φ i).integrable
  have hgF : Integrable (fun x₂ : ∀ v : S_f, v.1.adicCompletion F ↦
      ∏ v : S_f, (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator
        (1 : v.1.adicCompletion F → ℂ) (x₂ v)) (Measure.pi μ) := by
    refine Integrable.fintype_prod_dep
      (f := fun v ↦ (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator
        (1 : v.1.adicCompletion F → ℂ))
      fun v : S_f ↦ localSchwartz_integrable (μ v) ?_
    exact localSchwartz_indicator_isCompact_isOpen
      ((isCompact_valuationBall' N).image (Homeomorph.addLeft (c i v)).continuous)
      ((Homeomorph.addLeft (c i v)).isOpenMap _ (isOpen_valuationBall' N)) 1
  exact hgA.mul_prod hgF

end SLocalFourier

end IdelicZeta
