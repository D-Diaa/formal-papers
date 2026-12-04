module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_3_2.SAdele
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Topology.Algebra.Support

/-!
# The `S`-Local Schwartz–Bruhat Space `𝓢(𝔸_{F,S})` and Directional Derivatives

Let `F` be a number field and `S` a finite set of finite places of `F`. This module defines the
`S`-local Schwartz–Bruhat space `𝓢(𝔸_{F,S})` (`SSchwartzBruhat F S`), equips it with its canonical
Hausdorff locally convex LF-topology (`TauCeti.finalLocallyConvexTopology` over fixed compact-open
finite-place stages), and proves that for every continuous 1-parameter subgroup
`γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})` and every `f ∈ 𝓢(𝔸_{F,S})`, the directional derivative

`(∂_γ f)(x) = lim_{t → 1} (f(γ(t)x) - f(x)) / (t - 1)`

exists everywhere on `𝔸_{F,S}`, is continuous, lies again in `𝓢(𝔸_{F,S})`, and defines a
continuous `ℂ`-linear endomorphism `∂_γ : 𝓢(𝔸_{F,S}) →L[ℂ] 𝓢(𝔸_{F,S})`.

## Main definitions

* `NumberField.AdelicTheta.SSchwartzBruhat F S`: the `S`-local Schwartz–Bruhat space `𝓢(𝔸_{F,S})`
  of functions `f : 𝔸_{F,S} → ℂ` that are locally constant and compactly supported in the finite
  variable `x_f ∈ ∏_{v ∈ S} F_v` with every Archimedean fiber `x_∞ ↦ f(x_∞, x_f)` belonging to
  `𝓢(mixedSpace F, ℂ)`.
* `NumberField.AdelicTheta.SSchwartzBruhat.instTopologicalSpace`: the canonical Hausdorff locally
  convex LF-topology on `𝓢(𝔸_{F,S})`.
* `NumberField.AdelicTheta.SSchwartzBruhat.pure`: the pure-tensor Schwartz–Bruhat function
  `(x_∞, x_f) ↦ φ(toMixedSpace x_∞) · 1_K(x_f)` for `φ ∈ 𝓢(mixedSpace F, ℂ)` and compact open
  `K ⊆ ∏_{v ∈ S} F_v`.
* `NumberField.AdelicTheta.sSchwartzDirDerivCLM`: the continuous `ℂ`-linear directional derivative
  operator `∂_γ : 𝓢(𝔸_{F,S}) →L[ℂ] 𝓢(𝔸_{F,S})` along `γ : ℝ≥0ˣ →ₜ* GL₁(𝔸_{F,S})`.

## Main results

* `NumberField.AdelicTheta.SSchwartzBruhat.instT2Space`,
  `NumberField.AdelicTheta.SSchwartzBruhat.instLocallyConvexSpace`: `𝓢(𝔸_{F,S})` is a Hausdorff
  locally convex topological vector space.
* `NumberField.AdelicTheta.hasDerivAt_sSchwartz_oneParam`: for every `f ∈ 𝓢(𝔸_{F,S})` and
  `x ∈ 𝔸_{F,S}`, `t ↦ f(γ(t)x)` is differentiable at `t = 1` with derivative
  `sSchwartzDirDerivCLM γ f x`.
* `NumberField.AdelicTheta.tendsto_sSchwartz_dirDeriv`: the difference quotient
  `(f(γ(t)x) - f(x)) / (t - 1)` converges to `(∂_γ f)(x)` as `t → 1` (`t ≠ 1`).
* `NumberField.AdelicTheta.continuous_sSchwartzDirDeriv`: `∂_γ f` is continuous on `𝔸_{F,S}`.
* `NumberField.AdelicTheta.continuous_sSchwartzDirDerivCLM`: `∂_γ` is a continuous linear
  endomorphism of `𝓢(𝔸_{F,S})`.
-/

public section

noncomputable section

open Filter IsDedekindDomain HeightOneSpectrum NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Topology
open NumberField.AdelicTheta.SUnitDecay (SAdeleRing SIdeleGroup)
open scoped NNReal Real SchwartzMap NumberField.AdelicTheta NumberField.AdelicTheta.SUnitDecay

namespace NumberField.AdelicTheta

variable {F : Type*} [Field F] [NumberField F]

/-- Classical decidability of `InfinitePlace.IsReal` used for `mixedSpace F` coordinates. -/
local instance instDecidablePredIsReal :
    DecidablePred (InfinitePlace.IsReal (K := F)) :=
  Classical.decPred _

/-- Classical decidability of `InfinitePlace.IsComplex` used for `mixedSpace F` coordinates. -/
local instance instDecidablePredIsComplex :
    DecidablePred (InfinitePlace.IsComplex (K := F)) :=
  Classical.decPred _

/-! ### Euler / infinitesimal multiplication-derivative on `𝓢(mixedSpace F, ℂ)` -/

section MixedSchwartzDirDeriv

/-- Left multiplication by a fixed `A : mixedSpace F`, viewed as a continuous `ℝ`-linear map
`mixedSpace F →L[ℝ] mixedSpace F`. -/
def mixedMulLeftCLM (A : mixedSpace F) : mixedSpace F →L[ℝ] mixedSpace F :=
  ContinuousLinearMap.mulLeftRight ℝ (mixedSpace F) A 1

@[simp]
theorem mixedMulLeftCLM_apply (A x : mixedSpace F) :
    mixedMulLeftCLM A x = A * x := by
  simp [mixedMulLeftCLM]

/-- The real-linear Euler derivative `f ↦ (x ↦ fderiv ℝ f x (A * x))` as a continuous `ℝ`-linear
map on `𝓢(mixedSpace F, ℂ)`. -/
private def mixedEulerDerivRealCLM (A : mixedSpace F) :
    𝓢(mixedSpace F, ℂ) →L[ℝ] 𝓢(mixedSpace F, ℂ) :=
  let ev : (mixedSpace F →L[ℝ] ℂ) →L[ℝ] mixedSpace F →L[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℝ ℂ (E' := mixedSpace F)).flip
  (SchwartzMap.bilinLeftCLM ev (mixedMulLeftCLM A).hasTemperateGrowth).comp
    (SchwartzMap.fderivCLM ℝ (mixedSpace F) ℂ)

private theorem mixedEulerDerivRealCLM_apply (A : mixedSpace F) (f : 𝓢(mixedSpace F, ℂ))
    (x : mixedSpace F) :
    mixedEulerDerivRealCLM A f x = fderiv ℝ f x (A * x) := by
  simp [mixedEulerDerivRealCLM, SchwartzMap.bilinLeftCLM_apply, SchwartzMap.fderivCLM_apply]

/-- The Euler derivative `f ↦ (x ↦ fderiv ℝ f x (A * x))` packaged as a continuous `ℂ`-linear
endomorphism on `𝓢(mixedSpace F, ℂ)`. -/
def mixedEulerDerivCLM (A : mixedSpace F) :
    𝓢(mixedSpace F, ℂ) →L[ℂ] 𝓢(mixedSpace F, ℂ) :=
  { toFun := mixedEulerDerivRealCLM A
    map_add' := (mixedEulerDerivRealCLM A).map_add
    map_smul' := fun c f ↦ by
      ext x
      rw [mixedEulerDerivRealCLM_apply, RingHom.id_apply, _root_.smul_apply,
        mixedEulerDerivRealCLM_apply]
      have hdiff : DifferentiableAt ℝ f x := f.differentiableAt
      have hfun : (⇑(c • f) : mixedSpace F → ℂ) = fun y ↦ c • f y := funext fun y ↦ rfl
      rw [hfun]
      have hsmul : fderiv ℝ (fun y ↦ c • f y) x = c • fderiv ℝ f x :=
        fderiv_const_smul hdiff c
      simpa using congrArg (fun L : mixedSpace F →L[ℝ] ℂ ↦ L (A * x)) hsmul
    cont := (mixedEulerDerivRealCLM A).continuous }

@[simp]
theorem mixedEulerDerivCLM_apply (A : mixedSpace F) (f : 𝓢(mixedSpace F, ℂ)) (x : mixedSpace F) :
    mixedEulerDerivCLM A f x = fderiv ℝ f x (A * x) :=
  mixedEulerDerivRealCLM_apply A f x

/-- For any continuous 1-parameter subgroup `γ`, the curve `t ↦ φ(γ_∞(t) * x)` has derivative
`t⁻¹ • (mixedEulerDerivCLM (oneParamGenerator γ) φ (γ_∞(t) * x))` at every `t > 0`. -/
theorem hasDerivAt_mixedSchwartz_oneParam {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (φ : 𝓢(mixedSpace F, ℂ)) (x : mixedSpace F)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ φ (oneParamMixedCurve γ s * x))
      ((t⁻¹ : ℝ) • mixedEulerDerivCLM (oneParamGenerator γ) φ (oneParamMixedCurve γ t * x)) t := by
  have hcurve := hasDerivAt_oneParamMixedCurve γ ht
  have hmul : HasDerivAt (fun s : ℝ ↦ oneParamMixedCurve γ s * x)
      ((t⁻¹ • (oneParamGenerator γ * oneParamMixedCurve γ t)) * x) t := by
    let L : mixedSpace F →L[ℝ] mixedSpace F :=
      ContinuousLinearMap.mulLeftRight ℝ (mixedSpace F) 1 x
    have hL : HasDerivAt (fun s : ℝ ↦ L (oneParamMixedCurve γ s))
        (L (t⁻¹ • (oneParamGenerator γ * oneParamMixedCurve γ t))) t :=
      L.hasFDerivAt.comp_hasDerivAt t hcurve
    simpa [L] using hL
  have hcomp : HasDerivAt (fun s : ℝ ↦ φ (oneParamMixedCurve γ s * x))
      (fderiv ℝ φ (oneParamMixedCurve γ t * x)
        ((t⁻¹ • (oneParamGenerator γ * oneParamMixedCurve γ t)) * x)) t :=
    (φ.hasFDerivAt (oneParamMixedCurve γ t * x)).comp_hasDerivAt t hmul
  refine hcomp.congr_deriv ?_
  rw [mixedEulerDerivCLM_apply, smul_mul_assoc, map_smul, mul_assoc]

/-- At `t = 1`, `t ↦ φ(γ_∞(t) * x)` has derivative
`mixedEulerDerivCLM (oneParamGenerator γ) φ x`. -/
theorem hasDerivAt_mixedSchwartz_oneParam_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (φ : 𝓢(mixedSpace F, ℂ)) (x : mixedSpace F) :
    HasDerivAt (fun s : ℝ ↦ φ (oneParamMixedCurve γ s * x))
      (mixedEulerDerivCLM (oneParamGenerator γ) φ x) 1 := by
  simpa using hasDerivAt_mixedSchwartz_oneParam γ φ x zero_lt_one

end MixedSchwartzDirDeriv

/-! ### Compact-open finite-place stages and the `S`-local Schwartz–Bruhat space -/

section SSchwartzBruhatDef

variable (F) in
/-- The `S`-local Schwartz–Bruhat space `𝓢(𝔸_{F,S})` of functions `f : 𝔸_{F,S} → ℂ` that are
locally constant and compactly supported in the finite variable `x_f ∈ ∏_{v ∈ S} F_v`, with
Archimedean fibers in `𝓢(mixedSpace F, ℂ)`.

Because a locally constant function with compact support on `∏_{v ∈ S} F_v` is invariant under an
open additive subgroup and takes values on finitely many compact-open cosets, this space is
canonically isomorphic to the algebraic tensor product
`𝓢(mixedSpace F, ℂ) ⊗_ℂ C_c^∞(∏_{v ∈ S} F_v)`. -/
structure SSchwartzBruhat (S : Finset (HeightOneSpectrum (𝓞 F))) where
  /-- The fiber `x_f ↦ (x_∞ ↦ f(x_∞, x_f))` valued in `𝓢(mixedSpace F, ℂ)`. -/
  fiber : SLocalFiniteAdeleRing F S → 𝓢(mixedSpace F, ℂ)
  /-- `fiber` is locally constant in the finite-place variable `x_f ∈ ∏_{v ∈ S} F_v`. -/
  isLocallyConstant_fiber : IsLocallyConstant fiber
  /-- `fiber` has compact support in `∏_{v ∈ S} F_v`. -/
  hasCompactSupport_fiber : HasCompactSupport fiber

namespace SSchwartzBruhat

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- Evaluate an `S`-local Schwartz–Bruhat function at an `S`-adele `x = (x_∞, x_f)`. -/
instance instFunLike : FunLike (SSchwartzBruhat F S) (SAdeleRing F S) ℂ where
  coe f x := f.fiber x.2 (toMixedSpace x)
  coe_injective f g h := by
    cases f with | mk ff fl fc =>
    cases g with | mk gf gl gc =>
    congr
    funext xf
    apply DFunLike.ext
    intro xm
    let x : SAdeleRing F S := sAdeleHomeomorphMixed.symm (xm, xf)
    have hpair : (toMixedSpace x, x.2) = (xm, xf) := by
      rw [← sAdeleHomeomorphMixed_apply x, Homeomorph.apply_symm_apply]
    have hxm : toMixedSpace x = xm := congrArg Prod.fst hpair
    have hxf : x.2 = xf := congrArg Prod.snd hpair
    have hx := congrFun h x
    simpa [hxm, hxf] using hx

theorem apply_eq_fiber (f : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    f x = f.fiber x.2 (toMixedSpace x) :=
  rfl

@[ext]
theorem ext {f g : SSchwartzBruhat F S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem ext_fiber {f g : SSchwartzBruhat F S} (h : ∀ xf, f.fiber xf = g.fiber xf) : f = g :=
  ext fun x ↦ by simp [apply_eq_fiber, h x.2]

/-- Every `f ∈ 𝓢(𝔸_{F,S})` is continuous on `𝔸_{F,S}`. -/
@[continuity, fun_prop]
theorem continuous (f : SSchwartzBruhat F S) : Continuous f := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen {xf : SLocalFiniteAdeleRing F S | f.fiber xf = f.fiber x.2} :=
    f.isLocallyConstant_fiber.isOpen_fiber (f.fiber x.2)
  have hmem : {y : SAdeleRing F S | f.fiber y.2 = f.fiber x.2} ∈ 𝓝 x :=
    (hopen.preimage continuous_snd).mem_nhds rfl
  have hcont_const : Continuous (fun y : SAdeleRing F S ↦ f.fiber x.2 (toMixedSpace y)) :=
    (f.fiber x.2).continuous.comp continuous_toMixedSpace
  refine hcont_const.continuousAt.congr ?_
  filter_upwards [hmem] with y hy
  exact congrArg (fun φ ↦ φ (toMixedSpace y)) (Set.mem_ofPred.mp hy).symm

/-- The image `Set.range f.fiber` of a compactly supported locally constant map is finite. -/
theorem finite_range_fiber (f : SSchwartzBruhat F S) : (Set.range f.fiber).Finite := by
  classical
  have hK : IsCompact (tsupport f.fiber) := f.hasCompactSupport_fiber
  have hcov : tsupport f.fiber ⊆ ⋃ xf ∈ tsupport f.fiber, {y | f.fiber y = f.fiber xf} :=
    fun y hy ↦ Set.mem_biUnion hy rfl
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun xf _ ↦ f.isLocallyConstant_fiber.isOpen_fiber (f.fiber xf)) hcov
  refine ((ht_fin.image f.fiber).union (Set.finite_singleton 0)).subset ?_
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ tsupport f.fiber
  · obtain ⟨xf, hxf, hyeq⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    exact Or.inl ⟨xf, hxf, hyeq.symm⟩
  · exact Or.inr (image_eq_zero_of_notMem_tsupport hy)

/-- Every `f ∈ 𝓢(𝔸_{F,S})` has bounded finite-place support: there exists `R : S → ℝ` with
`0 ≤ R v` such that `f x ≠ 0` implies `‖x.2 v‖ ≤ R v` for all `v ∈ S`. -/
theorem exists_bound_fin_support (f : SSchwartzBruhat F S) :
    ∃ R : S → ℝ, (∀ v, 0 ≤ R v) ∧
      ∀ x : SAdeleRing F S, f x ≠ 0 → ∀ v : S, ‖x.2 v‖ ≤ R v := by
  classical
  have hK : IsCompact (tsupport f.fiber) := f.hasCompactSupport_fiber
  have hR (v : S) : ∃ r : ℝ, 0 ≤ r ∧ ∀ xf ∈ tsupport f.fiber, ‖xf v‖ ≤ r := by
    have himg : IsCompact ((fun xf : SLocalFiniteAdeleRing F S ↦ ‖xf v‖) '' tsupport f.fiber) :=
      hK.image (continuous_norm.comp (continuous_apply v))
    obtain ⟨M, hM⟩ := himg.bddAbove
    exact ⟨max M 0, le_max_right _ _, fun xf hxf ↦
      (hM ⟨xf, hxf, rfl⟩).trans (le_max_left _ _)⟩
  choose R hR0 hRle using hR
  refine ⟨R, hR0, fun x hx v ↦ ?_⟩
  have hmem : x.2 ∈ tsupport f.fiber := by
    by_contra hnot
    have h0 : f.fiber x.2 = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp [apply_eq_fiber, h0])
  exact hRle v x.2 hmem

instance instZero : Zero (SSchwartzBruhat F S) where
  zero :=
    { fiber := 0
      isLocallyConstant_fiber := IsLocallyConstant.const 0
      hasCompactSupport_fiber := HasCompactSupport.zero }

instance instAdd : Add (SSchwartzBruhat F S) where
  add f g :=
    { fiber := f.fiber + g.fiber
      isLocallyConstant_fiber :=
        f.isLocallyConstant_fiber.comp₂ g.isLocallyConstant_fiber (· + ·)
      hasCompactSupport_fiber := f.hasCompactSupport_fiber.add g.hasCompactSupport_fiber }

instance instNeg : Neg (SSchwartzBruhat F S) where
  neg f :=
    { fiber := -f.fiber
      isLocallyConstant_fiber := f.isLocallyConstant_fiber.comp Neg.neg
      hasCompactSupport_fiber := f.hasCompactSupport_fiber.neg }

instance instSub : Sub (SSchwartzBruhat F S) where
  sub f g :=
    { fiber := f.fiber - g.fiber
      isLocallyConstant_fiber :=
        f.isLocallyConstant_fiber.comp₂ g.isLocallyConstant_fiber (· - ·)
      hasCompactSupport_fiber := f.hasCompactSupport_fiber.sub g.hasCompactSupport_fiber }

instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    SMul 𝕜 (SSchwartzBruhat F S) where
  smul c f :=
    { fiber := fun xf ↦ c • f.fiber xf
      isLocallyConstant_fiber := f.isLocallyConstant_fiber.comp (c • ·)
      hasCompactSupport_fiber := f.hasCompactSupport_fiber.comp_left (smul_zero c) }

@[simp]
theorem zero_apply (x : SAdeleRing F S) : (0 : SSchwartzBruhat F S) x = 0 :=
  (rfl)

@[simp]
theorem add_apply (f g : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    (f + g) x = f x + g x :=
  (rfl)

@[simp]
theorem neg_apply (f : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    (-f) x = -f x :=
  (rfl)

@[simp]
theorem sub_apply (f g : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    (f - g) x = f x - g x :=
  (rfl)

@[simp]
theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (c : 𝕜) (f : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    (c • f) x = c • f x :=
  (rfl)

@[simp]
theorem fiber_zero (xf : SLocalFiniteAdeleRing F S) :
    (0 : SSchwartzBruhat F S).fiber xf = 0 :=
  (rfl)

@[simp]
theorem fiber_add (f g : SSchwartzBruhat F S) (xf : SLocalFiniteAdeleRing F S) :
    (f + g).fiber xf = f.fiber xf + g.fiber xf :=
  (rfl)

@[simp]
theorem fiber_neg (f : SSchwartzBruhat F S) (xf : SLocalFiniteAdeleRing F S) :
    (-f).fiber xf = -f.fiber xf :=
  (rfl)

@[simp]
theorem fiber_sub (f g : SSchwartzBruhat F S) (xf : SLocalFiniteAdeleRing F S) :
    (f - g).fiber xf = f.fiber xf - g.fiber xf :=
  (rfl)

@[simp]
theorem fiber_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (c : 𝕜) (f : SSchwartzBruhat F S) (xf : SLocalFiniteAdeleRing F S) :
    (c • f).fiber xf = c • f.fiber xf :=
  (rfl)

instance instAddCommGroup : AddCommGroup (SSchwartzBruhat F S) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 (SSchwartzBruhat F S) where
  one_smul _ := ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul _ _

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (SSchwartzBruhat F S) where
  smul_assoc r c f := ext fun x ↦ smul_assoc r c (f x)

/-! ### Pure tensors and the canonical Hausdorff locally convex LF-topology -/

variable (F) in
/-- A compact-open subset `U ⊆ ∏_{v ∈ S} F_v`, indexing the elementary building blocks
`φ ⊗ 1_U : 𝓢(mixedSpace F, ℂ) →ₗ[ℂ] 𝓢(𝔸_{F,S})` of the locally convex final topology. -/
structure CompactOpenFinSet (S : Finset (HeightOneSpectrum (𝓞 F))) where
  /-- The underlying subset of `∏_{v ∈ S} F_v`. -/
  carrier : Set (SLocalFiniteAdeleRing F S)
  isCompact' : IsCompact carrier
  isOpen' : IsOpen carrier

/-- The pure-tensor Schwartz–Bruhat function `(x_∞, x_f) ↦ φ(toMixedSpace x_∞) · 1_U(x_f)`. -/
def pure (U : CompactOpenFinSet F S) (φ : 𝓢(mixedSpace F, ℂ)) : SSchwartzBruhat F S where
  fiber := U.carrier.indicator (fun _ ↦ φ)
  isLocallyConstant_fiber := by
    classical
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro ψ
    have hclopen : IsClopen U.carrier := ⟨U.isCompact'.isClosed, U.isOpen'⟩
    by_cases h1 : ψ = φ
    · by_cases h0 : φ = 0
      · have hpre : (U.carrier.indicator (fun _ ↦ φ)) ⁻¹' {ψ} = Set.univ := by
          ext xf; simp [h1, h0]
        rw [hpre]; exact isOpen_univ
      · have hpre : (U.carrier.indicator (fun _ ↦ φ)) ⁻¹' {ψ} = U.carrier := by
          ext xf
          by_cases h : xf ∈ U.carrier <;> simp [h, h1, Ne.symm h0]
        rw [hpre]; exact hclopen.isOpen
    · by_cases h0 : ψ = 0
      · have hne0 : φ ≠ 0 := fun hφ0 ↦ h1 (h0.trans hφ0.symm)
        have hpre : (U.carrier.indicator (fun _ ↦ φ)) ⁻¹' {ψ} = U.carrierᶜ := by
          ext xf
          by_cases h : xf ∈ U.carrier <;> simp [h, h0, hne0]
        rw [hpre]; exact hclopen.isClosed.isOpen_compl
      · have hpre : (U.carrier.indicator (fun _ ↦ φ)) ⁻¹' {ψ} = ∅ := by
          ext xf
          by_cases h : xf ∈ U.carrier <;> simp [h, Ne.symm h1, Ne.symm h0]
        rw [hpre]; exact isOpen_empty
  hasCompactSupport_fiber := by
    refine HasCompactSupport.of_support_subset_isCompact U.isCompact' ?_
    intro xf hxf
    by_contra hnot
    exact hxf (Set.indicator_of_notMem hnot _)

@[simp]
theorem pure_fiber (U : CompactOpenFinSet F S) (φ : 𝓢(mixedSpace F, ℂ))
    (xf : SLocalFiniteAdeleRing F S) :
    (pure U φ).fiber xf = U.carrier.indicator (fun _ ↦ φ) xf :=
  (rfl)

@[simp]
theorem pure_apply (U : CompactOpenFinSet F S) (φ : 𝓢(mixedSpace F, ℂ)) (x : SAdeleRing F S) :
    pure U φ x = U.carrier.indicator (fun _ ↦ φ (toMixedSpace x)) x.2 := by
  by_cases h : x.2 ∈ U.carrier <;> simp [apply_eq_fiber, pure_fiber, h]

/-- The pure-tensor insertion map `φ ↦ φ ⊗ 1_U` as a `ℂ`-linear map. -/
def pureLinearMap (U : CompactOpenFinSet F S) :
    𝓢(mixedSpace F, ℂ) →ₗ[ℂ] SSchwartzBruhat F S where
  toFun := pure U
  map_add' φ ψ := ext_fiber fun xf ↦ by by_cases h : xf ∈ U.carrier <;> simp [h]
  map_smul' c φ := ext_fiber fun xf ↦ by by_cases h : xf ∈ U.carrier <;> simp [h]

/-- **Canonical Hausdorff locally convex LF-topology on `𝓢(𝔸_{F,S})`**: the finest locally convex
real vector topology making every pure-tensor insertion `φ ↦ φ ⊗ 1_U` (for `U ⊆ ∏_{v ∈ S} F_v`
compact open) continuous. -/
instance instTopologicalSpace : TopologicalSpace (SSchwartzBruhat F S) :=
  TauCeti.finalLocallyConvexTopology (fun U : CompactOpenFinSet F S ↦
    (pureLinearMap U).restrictScalars ℝ)

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SSchwartzBruhat F S) :=
  inferInstanceAs <| @IsTopologicalAddGroup _ (TauCeti.finalLocallyConvexTopology _) _

instance instContinuousSMulReal : ContinuousSMul ℝ (SSchwartzBruhat F S) :=
  inferInstanceAs <| @ContinuousSMul ℝ _ _ _ (TauCeti.finalLocallyConvexTopology _)

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SSchwartzBruhat F S) :=
  inferInstanceAs <| @LocallyConvexSpace ℝ _ _ _ _ _ (TauCeti.finalLocallyConvexTopology _)

/-- Every pure-tensor inclusion `φ ↦ φ ⊗ 1_U` is continuous for the LF-topology on `𝓢(𝔸_{F,S})`. -/
@[fun_prop]
theorem continuous_pure (U : CompactOpenFinSet F S) :
    Continuous (pure (F := F) (S := S) U) := by
  exact TauCeti.FinalLocallyConvexTopology.continuous
    (fun V : CompactOpenFinSet F S ↦ (pureLinearMap V).restrictScalars ℝ) U

/-- Point evaluation `f ↦ f(x)` is a continuous `ℂ`-linear functional on `𝓢(𝔸_{F,S})`. -/
def evalCLM (x : SAdeleRing F S) : SSchwartzBruhat F S →L[ℂ] ℂ :=
  TauCeti.FinalLocallyConvexTopology.lift
    (fun U : CompactOpenFinSet F S ↦ (pureLinearMap U).restrictScalars ℝ)
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun U ↦ by
      by_cases hx : x.2 ∈ U.carrier
      · have hcomp : (fun φ : 𝓢(mixedSpace F, ℂ) ↦ pure U φ x) =
            fun φ ↦ φ (toMixedSpace x) := by
          ext φ; simp [hx]
        change Continuous (fun φ : 𝓢(mixedSpace F, ℂ) ↦ pure U φ x)
        rw [hcomp]
        let ev : 𝓢(mixedSpace F, ℂ) →L[ℝ] ℂ :=
          SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℝ) (fun φ : 𝓢(mixedSpace F, ℂ) ↦ φ (toMixedSpace x))
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            ⟨{(0, 0)}, 1, zero_le_one, fun φ ↦ by
              simpa using SchwartzMap.norm_le_seminorm ℝ φ (toMixedSpace x)⟩
        exact ev.continuous
      · have hcomp : (fun φ : 𝓢(mixedSpace F, ℂ) ↦ pure U φ x) = fun _ ↦ 0 := by
          ext φ; simp [hx]
        change Continuous (fun φ : 𝓢(mixedSpace F, ℂ) ↦ pure U φ x)
        rw [hcomp]
        exact continuous_const

@[simp]
theorem evalCLM_apply (x : SAdeleRing F S) (f : SSchwartzBruhat F S) :
    evalCLM x f = f x := by
  exact TauCeti.FinalLocallyConvexTopology.lift_apply _ _ _ f

/-- **Hausdorffness of `𝓢(𝔸_{F,S})`**: distinct functions differ at some point `x ∈ 𝔸_{F,S}`,
and point evaluation `evalCLM x` is continuous into the Hausdorff space `ℂ`. -/
instance instT2Space : T2Space (SSchwartzBruhat F S) := by
  refine t2Space_iff_disjoint_nhds.mpr fun f g hne ↦ ?_
  have hex : ∃ x : SAdeleRing F S, f x ≠ g x := by
    by_contra! hall
    exact hne (ext hall)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨u, v, hu, hv, huv⟩ := t2_separation_nhds hx
  exact Filter.disjoint_iff.mpr ⟨(evalCLM x) ⁻¹' u,
    (evalCLM x).continuous.continuousAt (by simpa using hu),
    (evalCLM x) ⁻¹' v,
    (evalCLM x).continuous.continuousAt (by simpa using hv),
    huv.preimage _⟩

/-- Every `S`-local Schwartz–Bruhat function is a finite sum of pure tensors `φ_i ⊗ 1_{U_i}`. -/
theorem eq_finset_sum_pure (f : SSchwartzBruhat F S) :
    ∃ (ι : Finset (𝓢(mixedSpace F, ℂ))) (U : ∀ φ ∈ ι, CompactOpenFinSet F S),
      ∀ xf : SLocalFiniteAdeleRing F S,
        f.fiber xf = ∑ φ ∈ ι.attach, (pure (U φ.1 φ.2) φ.1).fiber xf := by
  classical
  let s : Finset (𝓢(mixedSpace F, ℂ)) := (f.finite_range_fiber.toFinset).erase 0
  have hU (φ : 𝓢(mixedSpace F, ℂ)) (hφ : φ ∈ s) :
      IsCompact (f.fiber ⁻¹' {φ}) ∧ IsOpen (f.fiber ⁻¹' {φ}) := by
    have hφ0 : φ ≠ 0 := (Finset.mem_erase.mp hφ).1
    have hopen : IsOpen (f.fiber ⁻¹' {φ}) := f.isLocallyConstant_fiber.isOpen_fiber φ
    have hclosed : IsClosed (f.fiber ⁻¹' {φ}) :=
      isClosed_singleton.preimage f.isLocallyConstant_fiber.continuous
    have hsub : f.fiber ⁻¹' {φ} ⊆ tsupport f.fiber := fun xf hxf ↦ by
      refine subset_tsupport _ ?_
      change f.fiber xf ≠ 0
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hxf
      rwa [hxf]
    exact ⟨f.hasCompactSupport_fiber.of_isClosed_subset hclosed hsub, hopen⟩
  let U : ∀ φ ∈ s, CompactOpenFinSet F S := fun φ hφ ↦
    ⟨f.fiber ⁻¹' {φ}, (hU φ hφ).1, (hU φ hφ).2⟩
  refine ⟨s, U, fun xf ↦ ?_⟩
  by_cases h0 : f.fiber xf = 0
  · rw [h0, Finset.sum_eq_zero]
    intro φ _
    have hne : φ.1 ≠ 0 := (Finset.mem_erase.mp φ.2).1
    have hnot : xf ∉ (U φ.1 φ.2).carrier := by
      simp [U, h0, Ne.symm hne]
    simp [pure_fiber, Set.indicator_of_notMem hnot]
  · have hmem : f.fiber xf ∈ s :=
      Finset.mem_erase.mpr ⟨h0, f.finite_range_fiber.mem_toFinset.mpr ⟨xf, rfl⟩⟩
    rw [Finset.sum_eq_single ⟨f.fiber xf, hmem⟩]
    · simp [U, pure_fiber]
    · intro φ _ hne
      have hnot : xf ∉ (U φ.1 φ.2).carrier := by
        intro hmem'
        apply hne
        exact Subtype.ext (Set.mem_singleton_iff.mp hmem').symm
      simp [pure_fiber, Set.indicator_of_notMem hnot]
    · intro habs
      exact (habs (Finset.mem_attach s ⟨f.fiber xf, hmem⟩)).elim

/-- Fiberwise application of a continuous `ℂ`-linear endomorphism
`T : 𝓢(mixedSpace F, ℂ) →L[ℂ] 𝓢(mixedSpace F, ℂ)` defines a continuous `ℂ`-linear endomorphism of
`𝓢(𝔸_{F,S})` in its locally convex LF-topology. -/
def mapFiberCLM (T : 𝓢(mixedSpace F, ℂ) →L[ℂ] 𝓢(mixedSpace F, ℂ)) :
    SSchwartzBruhat F S →L[ℂ] SSchwartzBruhat F S :=
  let toLin : SSchwartzBruhat F S →ₗ[ℂ] SSchwartzBruhat F S :=
    { toFun := fun f ↦
        { fiber := T ∘ f.fiber
          isLocallyConstant_fiber := f.isLocallyConstant_fiber.comp T
          hasCompactSupport_fiber := f.hasCompactSupport_fiber.comp_left (map_zero T) }
      map_add' := fun f g ↦ ext_fiber fun xf ↦ map_add T (f.fiber xf) (g.fiber xf)
      map_smul' := fun c f ↦ ext_fiber fun xf ↦ map_smul T c (f.fiber xf) }
  TauCeti.FinalLocallyConvexTopology.lift
    (fun U : CompactOpenFinSet F S ↦ (pureLinearMap U).restrictScalars ℝ)
    toLin
    fun U ↦ by
      have hcomp : toLin ∘ (pureLinearMap U).restrictScalars ℝ =
          (pure (F := F) (S := S) U) ∘ T := by
        ext φ x
        by_cases h : x.2 ∈ U.carrier <;> simp [toLin, pureLinearMap, apply_eq_fiber, h]
      rw [hcomp]
      exact (continuous_pure U).comp T.continuous

@[simp]
theorem mapFiberCLM_fiber (T : 𝓢(mixedSpace F, ℂ) →L[ℂ] 𝓢(mixedSpace F, ℂ))
    (f : SSchwartzBruhat F S) (xf : SLocalFiniteAdeleRing F S) :
    (mapFiberCLM T f).fiber xf = T (f.fiber xf) := by
  have h := TauCeti.FinalLocallyConvexTopology.lift_apply
    (fun U : CompactOpenFinSet F S ↦ (pureLinearMap U).restrictScalars ℝ)
    { toFun := fun g : SSchwartzBruhat F S ↦
        { fiber := T ∘ g.fiber
          isLocallyConstant_fiber := g.isLocallyConstant_fiber.comp T
          hasCompactSupport_fiber := g.hasCompactSupport_fiber.comp_left (map_zero T) }
      map_add' := fun g h ↦ ext_fiber fun xf ↦ map_add T (g.fiber xf) (h.fiber xf)
      map_smul' := fun c g ↦ ext_fiber fun xf ↦ map_smul T c (g.fiber xf) }
    (fun U ↦ by
      have hcomp : (fun g : SSchwartzBruhat F S ↦
          ({ fiber := T ∘ g.fiber
             isLocallyConstant_fiber := g.isLocallyConstant_fiber.comp T
             hasCompactSupport_fiber := g.hasCompactSupport_fiber.comp_left (map_zero T) } :
            SSchwartzBruhat F S)) ∘ (pureLinearMap U).restrictScalars ℝ =
          (pure (F := F) (S := S) U) ∘ T := by
        ext φ x
        by_cases h : x.2 ∈ U.carrier <;> simp [pureLinearMap, apply_eq_fiber, h]
      exact hcomp ▸ (continuous_pure U).comp T.continuous)
    f
  exact congrArg (fun g : SSchwartzBruhat F S ↦ g.fiber xf) h

@[simp]
theorem mapFiberCLM_apply (T : 𝓢(mixedSpace F, ℂ) →L[ℂ] 𝓢(mixedSpace F, ℂ))
    (f : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    mapFiberCLM T f x = T (f.fiber x.2) (toMixedSpace x) := by
  rw [apply_eq_fiber, mapFiberCLM_fiber]

end SSchwartzBruhat

end SSchwartzBruhatDef

/-! ### Directional derivative `∂_γ` on `𝓢(𝔸_{F,S})` -/

section SSchwartzDirDeriv

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- **The directional derivative operator `∂_γ : 𝓢(𝔸_{F,S}) →L[ℂ] 𝓢(𝔸_{F,S})`** along a continuous
1-parameter subgroup `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, acting fiberwise by the Archimedean Euler
derivative `mixedEulerDerivCLM (oneParamGenerator γ)`. -/
def sSchwartzDirDerivCLM (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) :
    SSchwartzBruhat F S →L[ℂ] SSchwartzBruhat F S :=
  SSchwartzBruhat.mapFiberCLM (mixedEulerDerivCLM (oneParamGenerator γ))

@[simp]
theorem sSchwartzDirDerivCLM_fiber (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (xf : SLocalFiniteAdeleRing F S) :
    (sSchwartzDirDerivCLM γ f).fiber xf =
      mixedEulerDerivCLM (oneParamGenerator γ) (f.fiber xf) := by
  rw [sSchwartzDirDerivCLM, SSchwartzBruhat.mapFiberCLM_fiber]

theorem sSchwartzDirDerivCLM_apply (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    sSchwartzDirDerivCLM γ f x =
      fderiv ℝ (f.fiber x.2) (toMixedSpace x) (oneParamGenerator γ * toMixedSpace x) := by
  rw [sSchwartzDirDerivCLM, SSchwartzBruhat.mapFiberCLM_apply, mixedEulerDerivCLM_apply]

/-- Evaluation of `f(γ(t) · x)` for `t > 0` equals
`f.fiber x.2 (oneParamMixedCurve γ t * toMixedSpace x)`. -/
theorem sSchwartz_apply_oneParam_mul (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (x : SAdeleRing F S) {t : ℝ} (ht : 0 < t) :
    f ((γ (posRealToNNRealUnits t ht) : SAdeleRing F S) * x) =
      f.fiber x.2 (oneParamMixedCurve γ t * toMixedSpace x) := by
  rw [SSchwartzBruhat.apply_eq_fiber, Prod.snd_mul, oneParam_snd_eq_one, one_mul,
    toMixedSpace_mul, oneParamMixedCurve_eq_toMixedSpace γ ht]

/-- Differentiability of `t ↦ f(γ(t)x)` at every `t > 0`, with derivative
`t⁻¹ • (∂_γ f)(γ(t)x)`. -/
theorem hasDerivAt_sSchwartz_oneParam_pos (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (x : SAdeleRing F S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ if hs : 0 < s then
        f ((γ (posRealToNNRealUnits s hs) : SAdeleRing F S) * x) else 0)
      ((t⁻¹ : ℝ) • sSchwartzDirDerivCLM γ f
        ((γ (posRealToNNRealUnits t ht) : SAdeleRing F S) * x)) t := by
  classical
  have h1 := hasDerivAt_mixedSchwartz_oneParam γ (f.fiber x.2) (toMixedSpace x) ht
  have heq : (fun s : ℝ ↦ if hs : 0 < s then
      f ((γ (posRealToNNRealUnits s hs) : SAdeleRing F S) * x) else 0) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ f.fiber x.2 (oneParamMixedCurve γ s * toMixedSpace x)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    simp only [hs', ↓reduceDIte, sSchwartz_apply_oneParam_mul γ f x hs']
  refine h1.congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [sSchwartzDirDerivCLM_apply, Prod.snd_mul, oneParam_snd_eq_one, one_mul,
    toMixedSpace_mul, oneParamMixedCurve_eq_toMixedSpace γ ht, mixedEulerDerivCLM_apply]

/-- Differentiability at `t = 1`: for every `f ∈ 𝓢(𝔸_{F,S})` and `x ∈ 𝔸_{F,S}`, the map
`t ↦ f(γ(t)x)` is differentiable at `t = 1` with derivative `(∂_γ f)(x)`. -/
theorem hasDerivAt_sSchwartz_oneParam (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    HasDerivAt (fun s : ℝ ↦ if hs : 0 < s then
        f ((γ (posRealToNNRealUnits s hs) : SAdeleRing F S) * x) else 0)
      (sSchwartzDirDerivCLM γ f x) 1 := by
  simpa using hasDerivAt_sSchwartz_oneParam_pos γ f x zero_lt_one

/-- For every `f ∈ 𝓢(𝔸_{F,S})` and `x ∈ 𝔸_{F,S}`, the difference quotient
`(f(γ(t)x) - f(x)) / (t - 1)` converges to `(∂_γ f)(x)` as `t → 1` in `ℝ>0 \ {1}`. -/
theorem tendsto_sSchwartz_dirDeriv (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) (x : SAdeleRing F S) :
    Tendsto (fun t : ℝ≥0ˣ ↦ (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (f ((γ t : SAdeleRing F S) * x) - f x))
      (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (sSchwartzDirDerivCLM γ f x)) := by
  have hderiv := (hasDerivAt_sSchwartz_oneParam γ f x).tendsto_slope_zero
  -- Convert `t : ℝ≥0ˣ` approaching `1` (`t ≠ 1`) to `s = (t : ℝ) - 1` approaching `0` (`s ≠ 0`).
  have hmap : Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) - 1) (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) - 1) :=
        (NNReal.continuous_coe.comp Units.continuous_val).sub continuous_const
      have h0 : Tendsto (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) - 1) (𝓝 (1 : ℝ≥0ˣ)) (𝓝 (0 : ℝ)) := by
        simpa using hc.continuousAt (x := (1 : ℝ≥0ˣ)).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro h0
      apply ht
      apply Units.ext
      apply NNReal.eq
      exact sub_eq_zero.mp h0
  have hcomp := hderiv.comp hmap
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  have htpos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  have hteq : posRealToNNRealUnits (((t : ℝ≥0) : ℝ)) htpos = t := by
    apply Units.ext
    apply NNReal.eq
    exact coe_posRealToNNRealUnits (((t : ℝ≥0) : ℝ)) htpos
  simp only [Function.comp_apply, add_sub_cancel, htpos, zero_lt_one, ↓reduceDIte,
    hteq, posRealToNNRealUnits_one, map_one, Units.val_one, one_mul]

/-- The directional derivative `∂_γ f` is continuous on `𝔸_{F,S}`. -/
@[continuity, fun_prop]
theorem continuous_sSchwartzDirDeriv (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) :
    Continuous (sSchwartzDirDerivCLM γ f) :=
  (sSchwartzDirDerivCLM γ f).continuous

/-- The directional derivative operator `∂_γ` is continuous with respect to the Hausdorff locally
convex topology on `𝓢(𝔸_{F,S})`. -/
@[continuity, fun_prop]
theorem continuous_sSchwartzDirDerivCLM (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) :
    Continuous (sSchwartzDirDerivCLM γ) :=
  (sSchwartzDirDerivCLM γ).continuous

end SSchwartzDirDeriv

end NumberField.AdelicTheta
