/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.Algebra.Module.ZLattice.Summable
public import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# Global Adelic Schwartz--Bruhat Space and the Adelic Theta-Function Operator

For a number field `K`, this module constructs the global adelic Schwartz--Bruhat space
`𝓢(𝔸_K)` as the `ℂ`-linear span of pure tensors `f_∞ ⊗ f_f`, where `f_∞ ∈ 𝓢(mixedSpace K, ℂ)` is a
Schwartz function on the archimedean Minkowski mixed space (identified with `InfiniteAdeleRing K`
via `InfiniteAdeleRing.ringEquiv_mixedSpace K`) and `f_f ∈ C_c^∞(𝔸_{K,f})` is a locally constant
compactly supported function on the finite adeles.

It establishes denominator clearing on compact subsets of `𝔸_{K,f}`, the fractional-ideal
archimedean majorization bound
`∑_{ξ ∈ Kˣ} |f(ξ g')| ≤ C * ∑_{ξ ∈ I_f \ {0}} |f_∞(ξ g_∞)|`,
uniform summable domination on compact subsets of the idele group `𝕀_K`, continuity and
`Kˣ`-invariance of the adelic `θ`-function `Φ_K(f)(g) = ∑_{ξ ∈ Kˣ} f(ξ g)`, the `ℂ`-linear
operator `Φ_K : 𝓢(𝔸_K) → C(C_K, ℂ)`, and a strictly positive standard adelic Gaussian witness.

## Main declarations

* `NumberField.AdelicTheta.adelicPureTensor`: pure tensor `f_∞ ⊗ f_f : 𝔸_K → ℂ`.
* `NumberField.AdelicTheta.adelicSchwartz`: the `ℂ`-submodule `𝓢(𝔸_K) ⊆ (𝔸_K → ℂ)`.
* `NumberField.AdelicTheta.standardAdelicGaussian`: the standard adelic Gaussian
  `archGaussianSchwartz 1 ⊗ 1_{𝒪̂_K} ∈ 𝓢(𝔸_K)`.
* `NumberField.AdelicTheta.exists_mul_mem_integralAdeles_of_isCompact`: uniform denominator clearing
  on compact subsets of `𝔸_{K,f}`.
* `NumberField.AdelicTheta.exists_fractionalIdeal_bound_adelicPureTensor`: the fractional-ideal
  upper bound for pure tensors.
* `NumberField.AdelicTheta.exists_uniform_dominator_adelicSchwartz`: uniform summable `Kˣ`-majorant
  on any compact subset of `𝕀_K`.
* `NumberField.AdelicTheta.adelicThetaIdele`, `NumberField.AdelicTheta.adelicThetaNormIdele`,
  `NumberField.AdelicTheta.adelicTheta`, `NumberField.AdelicTheta.adelicThetaNorm`: the global
  adelic `θ`-function and its absolute-value series on `𝕀_K` and `C_K`.
* `NumberField.AdelicTheta.adelicThetaOp`: the `ℂ`-linear operator `Φ_K : 𝓢(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)`.
* `NumberField.AdelicTheta.adelicTheta_standardAdelicGaussian_re_pos`: `Re Φ_K(f₀)(g) > 0` for
  every `g ∈ C_K`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions Filter Topology Set
open scoped SchwartzMap nonZeroDivisors

namespace NumberField.AdelicTheta

variable {K : Type*} [Field K] [NumberField K]

-- `mixedSpace K` is a product over `{w // IsReal w}` and `{w // IsComplex w}`; its
-- `NormedAddCommGroup` structure uses classical `Fintype` instances on these subtypes.
attribute [local instance 10] Classical.propDecidable

/-! ### Global adelic Schwartz--Bruhat space `𝓢(𝔸_K)` -/

/-- A pure-tensor global Schwartz--Bruhat function `f_∞ ⊗ f_f : 𝔸_K → ℂ`, pairing a Schwartz
function on the archimedean mixed space `mixedSpace K` with a locally constant compactly supported
function on the finite adeles `𝔸_{K,f}`. -/
def adelicPureTensor (f_inf : 𝓢(mixedSpace K, ℂ))
    (f_fin : localSchwartz (FiniteAdeleRing (𝓞 K) K)) : AdeleRing (𝓞 K) K → ℂ :=
  fun a ↦ f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) * f_fin.1 a.2

/-- Pointwise evaluation of a pure tensor on an adele. -/
@[simp]
theorem adelicPureTensor_apply (f_inf : 𝓢(mixedSpace K, ℂ))
    (f_fin : localSchwartz (FiniteAdeleRing (𝓞 K) K)) (a : AdeleRing (𝓞 K) K) :
    adelicPureTensor f_inf f_fin a =
      f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) * f_fin.1 a.2 := by
  rw [adelicPureTensor]

variable (K) in
/-- The **global adelic Schwartz--Bruhat space** `𝓢(𝔸_K)`: the `ℂ`-linear span inside
`𝔸_K → ℂ` of all pure tensors `f_∞ ⊗ f_f`. -/
def adelicSchwartz : Submodule ℂ (AdeleRing (𝓞 K) K → ℂ) :=
  Submodule.span ℂ
    {f : AdeleRing (𝓞 K) K → ℂ |
      ∃ (f_inf : 𝓢(mixedSpace K, ℂ)) (f_fin : localSchwartz (FiniteAdeleRing (𝓞 K) K)),
        f = adelicPureTensor f_inf f_fin}

/-- Every pure tensor belongs to the global adelic Schwartz--Bruhat space `𝓢(𝔸_K)`. -/
theorem adelicPureTensor_mem (f_inf : 𝓢(mixedSpace K, ℂ))
    (f_fin : localSchwartz (FiniteAdeleRing (𝓞 K) K)) :
    adelicPureTensor f_inf f_fin ∈ adelicSchwartz K :=
  Submodule.subset_span ⟨f_inf, f_fin, rfl⟩

/-- Induction principle for `adelicSchwartz K`: a predicate closed under pure tensors, `0`,
addition, and `ℂ`-scalar multiplication holds on all of `𝓢(𝔸_K)`. -/
theorem adelicSchwartz_induction {P : (AdeleRing (𝓞 K) K → ℂ) → Prop}
    (hpure : ∀ (f_inf : 𝓢(mixedSpace K, ℂ)) (f_fin : localSchwartz (FiniteAdeleRing (𝓞 K) K)),
      P (adelicPureTensor f_inf f_fin))
    (hzero : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (c : ℂ) f, P f → P (c • f))
    {f : AdeleRing (𝓞 K) K → ℂ} (hf : f ∈ adelicSchwartz K) : P f := by
  refine Submodule.span_induction ?_ hzero (fun x y _ _ hx hy ↦ hadd x y hx hy)
    (fun c x _ hx ↦ hsmul c x hx) hf
  rintro _ ⟨f_inf, f_fin, rfl⟩
  exact hpure f_inf f_fin

/-- Every global adelic Schwartz--Bruhat function is continuous on `𝔸_K`. -/
theorem continuous_of_mem_adelicSchwartz {f : AdeleRing (𝓞 K) K → ℂ}
    (hf : f ∈ adelicSchwartz K) : Continuous f := by
  refine adelicSchwartz_induction (fun f_inf f_fin ↦ ?_) continuous_const
    (fun _ _ h1 h2 ↦ h1.add h2) (fun c _ h1 ↦ continuous_const.smul h1) hf
  exact (f_inf.continuous.comp
    ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp continuous_fst)).mul
    (f_fin.2.1.continuous.comp continuous_snd)

/-- The finite component of a product of adeles is the product of the finite components. -/
private theorem adele_snd_mul (a b : AdeleRing (𝓞 K) K) : (a * b).2 = a.2 * b.2 :=
  rfl

/-- Multiplying an adele on the right by an idele preserves `adelicSchwartz K`. -/
theorem mul_right_mem_adelicSchwartz {f : AdeleRing (𝓞 K) K → ℂ}
    (hf : f ∈ adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    (fun a : AdeleRing (𝓞 K) K ↦ f (a * (g : AdeleRing (𝓞 K) K))) ∈ adelicSchwartz K := by
  refine adelicSchwartz_induction (P := fun h ↦
      (fun a : AdeleRing (𝓞 K) K ↦ h (a * (g : AdeleRing (𝓞 K) K))) ∈ adelicSchwartz K)
    ?_ (by exact (adelicSchwartz K).zero_mem)
    (fun h₁ h₂ hh₁ hh₂ ↦ by exact (adelicSchwartz K).add_mem hh₁ hh₂)
    (fun c h hh ↦ by exact (adelicSchwartz K).smul_mem c hh) hf
  intro f_inf f_fin
  -- Archimedean factor: invertible `ℝ`-linear multiplication on `mixedSpace K`.
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let u_inf : (mixedSpace K)ˣ :=
    Units.map ((e : InfiniteAdeleRing K →* mixedSpace K).comp
      (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))) g
  let L_inf : mixedSpace K ≃L[ℝ] mixedSpace K :=
    LinearEquiv.toContinuousLinearEquiv (u_inf.mulRightLinearEquiv ℝ)
  let f_inf' : 𝓢(mixedSpace K, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L_inf f_inf
  -- Finite factor: homeomorphism `x ↦ x * g.2`.
  let u_fin : (FiniteAdeleRing (𝓞 K) K)ˣ := IdeleGroup.toFiniteIdele (𝓞 K) K g
  let h_fin : FiniteAdeleRing (𝓞 K) K ≃ₜ FiniteAdeleRing (𝓞 K) K :=
    { toFun := fun x ↦ x * (u_fin : FiniteAdeleRing (𝓞 K) K)
      invFun := fun x ↦ x * ((u_fin⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K)
      left_inv := fun x ↦ by
        simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      right_inv := fun x ↦ by
        simp only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  let f_fin' : localSchwartz (FiniteAdeleRing (𝓞 K) K) :=
    ⟨f_fin.1 ∘ h_fin, localSchwartz_comp_homeomorph f_fin.2 h_fin⟩
  have heq : (fun a : AdeleRing (𝓞 K) K ↦
      adelicPureTensor f_inf f_fin (a * (g : AdeleRing (𝓞 K) K))) =
      adelicPureTensor f_inf' f_fin' := by
    funext a
    have h1 : L_inf (e a.1) = e a.1 * e (g : AdeleRing (𝓞 K) K).1 := by
      change e a.1 * (u_inf : mixedSpace K) = _
      rfl
    have h2 : h_fin a.2 = a.2 * (g : AdeleRing (𝓞 K) K).2 := by
      change a.2 * (u_fin : FiniteAdeleRing (𝓞 K) K) = _
      rw [IdeleGroup.coe_toFiniteIdele]
    rw [adelicPureTensor_apply, adelicPureTensor_apply, AdeleRing.fst_mul, map_mul, adele_snd_mul]
    simp only [f_inf', f_fin', SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply]
    rw [h1, h2]
  rw [heq]
  exact adelicPureTensor_mem f_inf' f_fin'

/-- Multiplying an adele on the left by an idele preserves `adelicSchwartz K`. -/
theorem mul_left_mem_adelicSchwartz {f : AdeleRing (𝓞 K) K → ℂ}
    (hf : f ∈ adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    (fun a : AdeleRing (𝓞 K) K ↦ f ((g : AdeleRing (𝓞 K) K) * a)) ∈ adelicSchwartz K := by
  simpa only [mul_comm] using mul_right_mem_adelicSchwartz hf g

variable (K) in
/-- The indicator function of the compact open subring `𝒪̂_K = integralAdeles (𝓞 K) K`, as an
element of `localSchwartz (FiniteAdeleRing (𝓞 K) K)`. -/
def integralAdelesIndicator : localSchwartz (FiniteAdeleRing (𝓞 K) K) :=
  ⟨(FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)).indicator
      (fun _ ↦ (1 : ℂ)),
    localSchwartz_indicator_isCompact_isOpen
      (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 K) (K := K))
      (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K) (1 : ℂ)⟩

variable (K) in
/-- The **standard adelic Gaussian** `f₀ = archGaussianSchwartz 1 ⊗ 1_{𝒪̂_K} ∈ 𝓢(𝔸_K)`:
its archimedean factor is the positive Gaussian `exp (-π ∑_w |x_w|²)` and its finite factor is the
indicator of `𝒪̂_K`. -/
def standardAdelicGaussian : adelicSchwartz K :=
  ⟨adelicPureTensor (archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))
      (integralAdelesIndicator K),
    adelicPureTensor_mem _ _⟩

/-- The standard adelic Gaussian is real-valued (`im = 0`). -/
theorem standardAdelicGaussian_im_eq_zero (a : AdeleRing (𝓞 K) K) :
    ((standardAdelicGaussian K : AdeleRing (𝓞 K) K → ℂ) a).im = 0 := by
  change (adelicPureTensor (archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))
      (integralAdelesIndicator K) a).im = 0
  rw [adelicPureTensor_apply, archGaussianSchwartz_apply]
  by_cases ha : a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K
  · simp [integralAdelesIndicator, Set.indicator_of_mem ha]
  · simp [integralAdelesIndicator, Set.indicator_of_notMem ha]

/-- The standard adelic Gaussian has nonnegative real part everywhere. -/
theorem standardAdelicGaussian_re_nonneg (a : AdeleRing (𝓞 K) K) :
    0 ≤ ((standardAdelicGaussian K : AdeleRing (𝓞 K) K → ℂ) a).re := by
  change 0 ≤ (adelicPureTensor (archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))
      (integralAdelesIndicator K) a).re
  rw [adelicPureTensor_apply, archGaussianSchwartz_apply]
  by_cases ha : a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K
  · simp only [integralAdelesIndicator, Set.indicator_of_mem ha, mul_one]
    exact (archGaussian_re_pos 1 _).le
  · simp [integralAdelesIndicator, Set.indicator_of_notMem ha]

/-- The standard adelic Gaussian has strictly positive real part whenever the finite component is
integral. -/
theorem standardAdelicGaussian_re_pos_of_mem_integralAdeles {a : AdeleRing (𝓞 K) K}
    (ha : a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    0 < ((standardAdelicGaussian K : AdeleRing (𝓞 K) K → ℂ) a).re := by
  change 0 < (adelicPureTensor (archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))
      (integralAdelesIndicator K) a).re
  rw [adelicPureTensor_apply, archGaussianSchwartz_apply]
  simp only [integralAdelesIndicator, Set.indicator_of_mem ha, mul_one]
  exact archGaussian_re_pos 1 _

/-! ### Uniform denominator clearing in `𝔸_{K,f}` and archimedean lattice domination -/

/-- **Uniform denominator clearing on compact subsets of `𝔸_{K,f}`**: for any compact subset
`S ⊆ 𝔸_{K,f}`, there exists a nonzero `d : 𝓞 K` such that `d * x ∈ 𝒪̂_K` for every `x ∈ S`. -/
theorem exists_mul_mem_integralAdeles_of_isCompact
    {S : Set (FiniteAdeleRing (𝓞 K) K)} (hS : IsCompact S) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ x ∈ S,
      algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) d * x ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  classical
  let U : (𝓞 K)⁰ → Set (FiniteAdeleRing (𝓞 K) K) := fun b ↦
    {x | algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) b.1 * x ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K}
  have hU_open : ∀ b : (𝓞 K)⁰, IsOpen (U b) := fun b ↦
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage
      (continuous_const.mul continuous_id)
  have hcover : S ⊆ ⋃ b : (𝓞 K)⁰, U b := by
    intro x _
    obtain ⟨b, hb0, hbx⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles x
    refine Set.mem_iUnion.mpr ⟨⟨b, hb0⟩, ?_⟩
    change algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) b * x ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K
    rw [mul_comm]
    exact hbx
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU_open hcover
  let d : 𝓞 K := ∏ b ∈ t, b.1
  have hd0 : d ≠ 0 := by
    have : d ∈ (𝓞 K)⁰ := prod_mem fun b _ ↦ b.2
    exact nonZeroDivisors.ne_zero this
  refine ⟨d, hd0, fun x hx ↦ ?_⟩
  have hxt := ht hx
  rw [Set.mem_iUnion₂] at hxt
  obtain ⟨b, hbt, hxb⟩ := hxt
  obtain ⟨q, hq⟩ : b.1 ∣ d := Finset.dvd_prod_of_mem (fun b : (𝓞 K)⁰ ↦ b.1) hbt
  rw [hq, map_mul, mul_comm (algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) b.1), mul_assoc]
  exact mul_mem ((FiniteAdeleRing.integralAdeles (𝓞 K) K).algebraMap_mem q) hxb

/-- Bridge between multiplying an idele by `unitEmbedding (𝓞 K) K ξ` and multiplying the underlying
adele by `algebraMap K (AdeleRing (𝓞 K) K) ξ`. -/
theorem coe_unitEmbedding_mul (ξ : Kˣ) (g : IdeleGroup (𝓞 K) K) :
    ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) =
      algebraMap K (AdeleRing (𝓞 K) K) ξ * (g : AdeleRing (𝓞 K) K) := by
  rw [Units.val_mul, IdeleGroup.val_unitEmbedding_apply]

/-- For a nonzero `d : 𝓞 K`, the principal fractional ideal `(d⁻¹) ⊆ K` as a unit of
`FractionalIdeal (𝓞 K)⁰ K`. -/
private def invPrincipalFractionalIdeal (d : 𝓞 K) (hd : d ≠ 0) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d)⁻¹) <| by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact inv_ne_zero (by simpa using hd)

/-- Membership in `invPrincipalFractionalIdeal d hd` is equivalent to `d * x ∈ 𝓞 K`. -/
private theorem mem_invPrincipalFractionalIdeal_iff {d : 𝓞 K} (hd : d ≠ 0) {x : K} :
    x ∈ (invPrincipalFractionalIdeal d hd : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ r : 𝓞 K, algebraMap (𝓞 K) K d * x = algebraMap (𝓞 K) K r := by
  simp only [invPrincipalFractionalIdeal, Units.val_mk0, FractionalIdeal.mem_spanSingleton]
  have hdK : (algebraMap (𝓞 K) K d : K) ≠ 0 := by simpa using hd
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [← hr, Algebra.smul_def, mul_left_comm, mul_inv_cancel₀ hdK, mul_one]
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Algebra.smul_def, mul_comm, inv_mul_eq_iff_eq_mul₀ hdK]
    exact hr.symm

/-- **Uniform archimedean lattice domination for Schwartz functions**: for any Schwartz function
`f_inf : 𝓢(mixedSpace K, ℂ)`, invertible fractional ideal `I`, and compact set `S ⊆ 𝕀_K`, there
exists a summable nonnegative majorant `M : Kˣ → ℝ` supported on `I ∩ Kˣ` such that
`‖f_inf (e (ξ * g.1))‖ ≤ M ξ` for all `g ∈ S` and all `ξ ∈ I ∩ Kˣ`. -/
theorem exists_uniform_archimedean_dominator (f_inf : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {S : Set (IdeleGroup (𝓞 K) K)} (hS : IsCompact S) :
    ∃ M : Kˣ → ℝ, Summable M ∧ (∀ ξ, 0 ≤ M ξ) ∧
      ∀ g ∈ S, ∀ ξ : Kˣ, (ξ : K) ∈ (I : Set K) →
        ‖f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K
          (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1))‖ ≤ M ξ := by
  classical
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let L : Submodule ℤ (mixedSpace K) := mixedEmbedding.idealLattice K I
  have _ : DiscreteTopology L := inferInstance
  -- On compact `S`, `‖e ((g⁻¹ : 𝕀_K).1)‖` is bounded above by some `R ≥ 0`.
  let invNorm : IdeleGroup (𝓞 K) K → ℝ :=
    fun g ↦ ‖e (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1)‖
  have hinvNorm_cont : Continuous invNorm :=
    continuous_norm.comp
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
        (continuous_fst.comp (Units.continuous_val.comp continuous_inv)))
  have hbdd : BddAbove (invNorm '' S) := (hS.image hinvNorm_cont).bddAbove
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_le : ∀ g ∈ S, invNorm g ≤ R := fun g hg ↦ (hR₀ ⟨g, hg, rfl⟩).trans (le_max_left R₀ 1)
  -- Schwartz rapid decay at exponent `k = finrank ℤ L + 1`.
  let k : ℕ := Module.finrank ℤ L + 1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : mixedSpace K, (1 + ‖y‖) ^ k * ‖f_inf y‖ ≤ C :=
    ⟨_, fun y ↦ by
      simpa using f_inf.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl y⟩
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hC'_le : ∀ y : mixedSpace K, (1 + ‖y‖) ^ k * ‖f_inf y‖ ≤ C' :=
    fun y ↦ (hC y).trans (le_max_left C 0)
  -- Summability of `(1 + ‖ℓ‖)^(-k)` over `L`.
  have hL_sum : Summable (fun ℓ : L ↦ ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹) :=
    ZLattice.summable_one_add_norm_pow_inv L (r := k) (by omega)
  -- Embed `{ξ : Kˣ // (ξ : K) ∈ (I : Set K)}` injectively into `L`.
  let ι : {ξ : Kˣ // (ξ : K) ∈ (I : Set K)} → L := fun ξ ↦
    ⟨mixedEmbedding K (ξ.1 : K),
      (mixedEmbedding.mem_idealLattice K I).mpr ⟨ξ.1, ξ.2, rfl⟩⟩
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have h1 : mixedEmbedding K (a.1 : K) = mixedEmbedding K (b.1 : K) := congrArg Subtype.val hab
    exact Subtype.ext (Units.ext (mixedEmbedding_injective K h1))
  let M : Kˣ → ℝ := fun ξ ↦
    if (ξ : K) ∈ (I : Set K) then
      C' * R ^ k * ((1 + ‖mixedEmbedding K (ξ : K)‖) ^ k)⁻¹
    else 0
  have hM_nonneg : ∀ ξ : Kˣ, 0 ≤ M ξ := by
    intro ξ
    dsimp only [M]
    split_ifs
    · positivity
    · exact le_rfl
  have hM_sum : Summable M := by
    have hsub : Summable (fun ξ : {ξ : Kˣ // (ξ : K) ∈ (I : Set K)} ↦ M ξ.1) := by
      have hcomp : Summable (fun ξ : {ξ : Kˣ // (ξ : K) ∈ (I : Set K)} ↦
          C' * R ^ k * ((1 + ‖(ι ξ : mixedSpace K)‖) ^ k)⁻¹) :=
        (hL_sum.comp_injective hι_inj).mul_left (C' * R ^ k)
      refine hcomp.congr fun ξ ↦ ?_
      change C' * R ^ k * ((1 + ‖mixedEmbedding K (ξ.1 : K)‖) ^ k)⁻¹ =
        if (ξ.1 : K) ∈ (I : Set K) then
          C' * R ^ k * ((1 + ‖mixedEmbedding K (ξ.1 : K)‖) ^ k)⁻¹
        else 0
      simp only [ξ.2, ↓reduceIte]
    refine ((summable_subtype_iff_indicator (f := M)
        (s := {ξ : Kˣ | (ξ : K) ∈ (I : Set K)})).mp hsub).congr fun ξ ↦ ?_
    · by_cases hξ : ξ ∈ {ξ : Kˣ | (ξ : K) ∈ (I : Set K)}
      · exact Set.indicator_of_mem hξ M
      · rw [Set.indicator_of_notMem hξ]
        have hnot : (ξ : K) ∉ (I : Set K) := hξ
        dsimp only [M]
        simp only [hnot, ↓reduceIte]
  refine ⟨M, hM_sum, hM_nonneg, fun g hg ξ hξI ↦ ?_⟩
  change ‖f_inf _‖ ≤ if (ξ : K) ∈ (I : Set K) then _ else 0
  simp only [hξI, ↓reduceIte]
  -- Compare `‖mixedEmbedding K ξ‖` with `‖e (ξ * g.1)‖` via submultiplicativity in `mixedSpace K`.
  have hξ_eq : e (algebraMap K (InfiniteAdeleRing K) ξ) = mixedEmbedding K (ξ : K) := by
    rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  have hmul_inv : mixedEmbedding K (ξ : K) =
      e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1) *
        e (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1) := by
    rw [← map_mul, mul_assoc]
    have hgg : (g : AdeleRing (𝓞 K) K).1 *
        (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1) = 1 := by
      have h1 := congrArg (fun a : AdeleRing (𝓞 K) K ↦ a.1) (Units.mul_inv g)
      rw [AdeleRing.fst_mul] at h1
      exact h1
    rw [hgg, mul_one, hξ_eq]
  have hnorm_le : ‖mixedEmbedding K (ξ : K)‖ ≤
      R * ‖e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1)‖ := by
    calc ‖mixedEmbedding K (ξ : K)‖
        ≤ ‖e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1)‖ *
            invNorm g := by
              rw [hmul_inv]
              exact norm_mul_le _ _
      _ ≤ ‖e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1)‖ * R :=
            mul_le_mul_of_nonneg_left (hR_le g hg) (norm_nonneg _)
      _ = R * ‖e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1)‖ :=
            mul_comm _ _
  have h1_le : 1 + ‖mixedEmbedding K (ξ : K)‖ ≤
      R * (1 + ‖e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1)‖) := by
    have hR1 : (1 : ℝ) ≤ R := le_max_right R₀ 1
    linarith
  have hpos : 0 < (1 + ‖mixedEmbedding K (ξ : K)‖) ^ k := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖f_inf (e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1))‖ *
        (1 + ‖mixedEmbedding K (ξ : K)‖) ^ k
      ≤ ‖f_inf (e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1))‖ *
          (R * (1 + ‖e (algebraMap K (InfiniteAdeleRing K) ξ *
            (g : AdeleRing (𝓞 K) K).1)‖)) ^ k := by
            gcongr
    _ = R ^ k * ((1 + ‖e (algebraMap K (InfiniteAdeleRing K) ξ *
          (g : AdeleRing (𝓞 K) K).1)‖) ^ k *
        ‖f_inf (e (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1))‖) := by
          rw [mul_pow]; ring
    _ ≤ R ^ k * C' := by gcongr; exact hC'_le _
    _ = C' * R ^ k := mul_comm _ _

/-- **Fractional-ideal archimedean bound for pure tensors**: for any pure tensor `f_∞ ⊗ f_f` and
compact set `S ⊆ 𝕀_K`, there exist an invertible fractional ideal `I` and constant `C ≥ 0` such
that for every `g ∈ S`:
1. `f_∞ ⊗ f_f (ξ g) = 0` whenever `ξ ∉ I`;
2. `‖(f_∞ ⊗ f_f)(ξ g)‖ ≤ C * ‖f_∞ (ξ g_∞)‖` for every `ξ ∈ Kˣ`;
3. `∑' ξ : Kˣ, ‖(f_∞ ⊗ f_f)(ξ g)‖ ≤ C * ∑' ξ : {x : Kˣ // (x : K) ∈ (I : Set K)}, ‖f_∞ (ξ g_∞)‖`,
   with both series summable. -/
theorem exists_fractionalIdeal_bound_adelicPureTensor (f_inf : 𝓢(mixedSpace K, ℂ))
    (f_fin : localSchwartz (FiniteAdeleRing (𝓞 K) K)) {S : Set (IdeleGroup (𝓞 K) K)}
    (hS : IsCompact S) :
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (C : ℝ), 0 ≤ C ∧
      (∀ g ∈ S, ∀ ξ : Kˣ, (ξ : K) ∉ (I : Set K) →
        adelicPureTensor f_inf f_fin
          ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
            AdeleRing (𝓞 K) K) = 0) ∧
      (∀ g ∈ S, ∀ ξ : Kˣ,
        ‖adelicPureTensor f_inf f_fin
          ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
            AdeleRing (𝓞 K) K)‖ ≤
          C * ‖f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K
            (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1))‖) ∧
      (∀ g ∈ S,
        Summable (fun ξ : {x : Kˣ // (x : K) ∈ (I : Set K)} ↦
          ‖f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K
            (algebraMap K (InfiniteAdeleRing K) ξ.1 * (g : AdeleRing (𝓞 K) K).1))‖) ∧
        ∑' ξ : Kˣ,
          ‖adelicPureTensor f_inf f_fin
            ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
              AdeleRing (𝓞 K) K)‖ ≤
          C * ∑' ξ : {x : Kˣ // (x : K) ∈ (I : Set K)},
            ‖f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K
              (algebraMap K (InfiniteAdeleRing K) ξ.1 * (g : AdeleRing (𝓞 K) K).1))‖) := by
  -- Clear denominators simultaneously on the compact set `tsupport f_fin * (S⁻¹)_fin`.
  let invFin : IdeleGroup (𝓞 K) K → FiniteAdeleRing (𝓞 K) K :=
    fun g ↦ (((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2)
  have hcomp_prod : IsCompact (tsupport f_fin.1 ×ˢ (invFin '' S)) :=
    f_fin.2.2.prod (hS.image (continuous_snd.comp (Units.continuous_val.comp continuous_inv)))
  have hcomp_mul : IsCompact
      ((fun p : FiniteAdeleRing (𝓞 K) K × FiniteAdeleRing (𝓞 K) K ↦ p.1 * p.2) ''
        (tsupport f_fin.1 ×ˢ (invFin '' S))) :=
    hcomp_prod.image continuous_mul
  obtain ⟨d, hd0, hd⟩ := exists_mul_mem_integralAdeles_of_isCompact hcomp_mul
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := invPrincipalFractionalIdeal d hd0
  -- Global uniform bound `C ≥ 0` on `‖f_fin‖` from compact support + continuity.
  obtain ⟨C₀, hC₀⟩ := (f_fin.2.2.image (continuous_norm.comp f_fin.2.1.continuous)).bddAbove
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC_bound : ∀ x : FiniteAdeleRing (𝓞 K) K, ‖f_fin.1 x‖ ≤ C := by
    intro x
    by_cases hx : x ∈ tsupport f_fin.1
    · exact (hC₀ ⟨x, hx, rfl⟩).trans (le_max_left C₀ 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact hC_nonneg
  have hvanish : ∀ g ∈ S, ∀ ξ : Kˣ, (ξ : K) ∉ (I : Set K) →
      adelicPureTensor f_inf f_fin
        ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
          AdeleRing (𝓞 K) K) = 0 := by
    intro g hg ξ hξI
    rw [coe_unitEmbedding_mul, adelicPureTensor_apply, adele_snd_mul]
    suffices hf0 :
        f_fin.1 ((algebraMap K (AdeleRing (𝓞 K) K) ξ).2 * (g : AdeleRing (𝓞 K) K).2) = 0 by
      rw [hf0, mul_zero]
    by_contra hne
    have hmem_supp : (algebraMap K (AdeleRing (𝓞 K) K) ξ).2 * (g : AdeleRing (𝓞 K) K).2 ∈
        tsupport f_fin.1 := subset_tsupport _ hne
    have hprod_mem : ((algebraMap K (AdeleRing (𝓞 K) K) ξ).2 * (g : AdeleRing (𝓞 K) K).2) *
        invFin g ∈
        (fun p : FiniteAdeleRing (𝓞 K) K × FiniteAdeleRing (𝓞 K) K ↦ p.1 * p.2) ''
          (tsupport f_fin.1 ×ˢ (invFin '' S)) :=
      ⟨(_, _), ⟨hmem_supp, ⟨g, hg, rfl⟩⟩, rfl⟩
    have hgg : (g : AdeleRing (𝓞 K) K).2 * invFin g = 1 := by
      have h1 := congrArg (fun a : AdeleRing (𝓞 K) K ↦ a.2) (Units.mul_inv g)
      rw [adele_snd_mul] at h1
      exact h1
    have hint := hd _ hprod_mem
    rw [mul_assoc, hgg, mul_one] at hint
    have hdξ : algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K d * (ξ : K)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K]
      exact hint
    obtain ⟨r, hr⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) _).mp hdξ
    exact hξI ((mem_invPrincipalFractionalIdeal_iff hd0).mpr ⟨r, hr.symm⟩)
  have hpt : ∀ g ∈ S, ∀ ξ : Kˣ,
      ‖adelicPureTensor f_inf f_fin
        ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
          AdeleRing (𝓞 K) K)‖ ≤
        C * ‖f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K
          (algebraMap K (InfiniteAdeleRing K) ξ * (g : AdeleRing (𝓞 K) K).1))‖ := by
    intro g _ ξ
    rw [coe_unitEmbedding_mul, adelicPureTensor_apply, norm_mul, mul_comm, AdeleRing.fst_mul]
    exact mul_le_mul_of_nonneg_right (hC_bound _) (norm_nonneg _)
  obtain ⟨M, hM_sum, _, hM_bound⟩ := exists_uniform_archimedean_dominator f_inf I hS
  refine ⟨I, C, hC_nonneg, hvanish, hpt, fun g hg ↦ ?_⟩
  have hsum_I : Summable (fun ξ : {x : Kˣ // (x : K) ∈ (I : Set K)} ↦
      ‖f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K
        (algebraMap K (InfiniteAdeleRing K) ξ.1 * (g : AdeleRing (𝓞 K) K).1))‖) :=
    (hM_sum.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ hM_bound g hg ξ.1 ξ.2)
  refine ⟨hsum_I, ?_⟩
  -- Rewrite the full `Kˣ`-sum as the subtype sum over `{x : Kˣ // (x : K) ∈ (I : Set K)}`.
  have htsum_eq :
      ∑' ξ : Kˣ,
        ‖adelicPureTensor f_inf f_fin
          ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
            AdeleRing (𝓞 K) K)‖ =
      ∑' ξ : {x : Kˣ // (x : K) ∈ (I : Set K)},
        ‖adelicPureTensor f_inf f_fin
          ((IdeleGroup.unitEmbedding (𝓞 K) K ξ.1 * g : IdeleGroup (𝓞 K) K) :
            AdeleRing (𝓞 K) K)‖ := by
    exact (tsum_subtype_eq_of_support_subset (s := {x : Kˣ | (x : K) ∈ (I : Set K)}) fun ξ hξ ↦ by
      by_contra hnot
      exact hξ (by dsimp only; rw [hvanish g hg ξ hnot, norm_zero])).symm
  rw [htsum_eq, ← tsum_mul_left]
  have hsum_lhs : Summable (fun ξ : {x : Kˣ // (x : K) ∈ (I : Set K)} ↦
      ‖adelicPureTensor f_inf f_fin
        ((IdeleGroup.unitEmbedding (𝓞 K) K ξ.1 * g : IdeleGroup (𝓞 K) K) :
          AdeleRing (𝓞 K) K)‖) :=
    (hsum_I.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ hpt g hg ξ.1)
  exact hsum_lhs.tsum_le_tsum (fun ξ ↦ hpt g hg ξ.1) (hsum_I.mul_left C)

/-- **Uniform summable `Kˣ`-dominator on compact subsets of `𝕀_K`**: for every global
Schwartz--Bruhat function `f ∈ 𝓢(𝔸_K)` and compact subset `S ⊆ 𝕀_K`, there exists a summable
nonnegative `M : Kˣ → ℝ` dominating `‖f(ξ g)‖` uniformly for all `g ∈ S` and `ξ ∈ Kˣ`. -/
theorem exists_uniform_dominator_adelicSchwartz (f : adelicSchwartz K)
    {S : Set (IdeleGroup (𝓞 K) K)} (hS : IsCompact S) :
    ∃ M : Kˣ → ℝ, Summable M ∧ (∀ ξ, 0 ≤ M ξ) ∧
      ∀ g ∈ S, ∀ ξ : Kˣ,
        ‖(f : AdeleRing (𝓞 K) K → ℂ)
          ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
            AdeleRing (𝓞 K) K)‖ ≤ M ξ := by
  refine adelicSchwartz_induction
    (P := fun h ↦ ∃ M : Kˣ → ℝ, Summable M ∧ (∀ ξ, 0 ≤ M ξ) ∧
      ∀ g ∈ S, ∀ ξ : Kˣ,
        ‖h ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
          AdeleRing (𝓞 K) K)‖ ≤ M ξ)
    ?_ ?_ ?_ ?_ f.2
  · intro f_inf f_fin
    obtain ⟨I, C, hC_nonneg, hvanish, hpt, _⟩ :=
      exists_fractionalIdeal_bound_adelicPureTensor f_inf f_fin hS
    obtain ⟨M, hM_sum, hM_nonneg, hM_bound⟩ := exists_uniform_archimedean_dominator f_inf I hS
    refine ⟨fun ξ ↦ C * M ξ, hM_sum.mul_left C, fun ξ ↦ mul_nonneg hC_nonneg (hM_nonneg ξ),
      fun g hg ξ ↦ ?_⟩
    by_cases hξ : (ξ : K) ∈ (I : Set K)
    · exact (hpt g hg ξ).trans (mul_le_mul_of_nonneg_left (hM_bound g hg ξ hξ) hC_nonneg)
    · rw [hvanish g hg ξ hξ, norm_zero]
      exact mul_nonneg hC_nonneg (hM_nonneg ξ)
  · exact ⟨0, summable_zero, fun _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩
  · rintro h₁ h₂ ⟨M₁, hM₁_sum, hM₁_nn, hM₁⟩ ⟨M₂, hM₂_sum, hM₂_nn, hM₂⟩
    refine ⟨M₁ + M₂, hM₁_sum.add hM₂_sum, fun ξ ↦ add_nonneg (hM₁_nn ξ) (hM₂_nn ξ),
      fun g hg ξ ↦ ?_⟩
    exact (norm_add_le _ _).trans (add_le_add (hM₁ g hg ξ) (hM₂ g hg ξ))
  · rintro c h ⟨M, hM_sum, hM_nn, hM⟩
    refine ⟨fun ξ ↦ ‖c‖ * M ξ, hM_sum.mul_left ‖c‖,
      fun ξ ↦ mul_nonneg (norm_nonneg c) (hM_nn ξ), fun g hg ξ ↦ ?_⟩
    simpa [Pi.smul_apply, _root_.norm_smul] using
      mul_le_mul_of_nonneg_left (hM g hg ξ) (norm_nonneg c)

/-! ### Global adelic theta-function `Φ_K` and operator `𝓢(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)` -/

/-- The global adelic theta series on the idele group:
`Φ_K(f)(g) = ∑_{ξ ∈ Kˣ} f(ξ g)`. -/
def adelicThetaIdele (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) : ℂ :=
  ∑' ξ : Kˣ, (f : AdeleRing (𝓞 K) K → ℂ)
    ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)

/-- Unfolding formula for `adelicThetaIdele`. -/
theorem adelicThetaIdele_def (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele f g =
      ∑' ξ : Kˣ, (f : AdeleRing (𝓞 K) K → ℂ)
        ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) := by
  rw [adelicThetaIdele]

/-- The absolute-value adelic theta series on the idele group:
`g ↦ ∑_{ξ ∈ Kˣ} ‖f(ξ g)‖`. -/
def adelicThetaNormIdele (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) : ℝ :=
  ∑' ξ : Kˣ, ‖(f : AdeleRing (𝓞 K) K → ℂ)
    ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)‖

/-- Unfolding formula for `adelicThetaNormIdele`. -/
theorem adelicThetaNormIdele_def (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaNormIdele f g =
      ∑' ξ : Kˣ, ‖(f : AdeleRing (𝓞 K) K → ℂ)
        ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)‖ := by
  rw [adelicThetaNormIdele]

/-- The terms `ξ ↦ ‖f(ξ g)‖` are summable over `Kˣ` for every `f ∈ 𝓢(𝔸_K)` and `g ∈ 𝕀_K`. -/
theorem summable_norm_adelicThetaTerm (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Summable fun ξ : Kˣ ↦ ‖(f : AdeleRing (𝓞 K) K → ℂ)
      ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)‖ := by
  obtain ⟨M, hM_sum, _, hM⟩ := exists_uniform_dominator_adelicSchwartz f isCompact_singleton
  exact hM_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ hM g rfl ξ)

/-- The terms `ξ ↦ f(ξ g)` are summable over `Kˣ` for every `f ∈ 𝓢(𝔸_K)` and `g ∈ 𝕀_K`. -/
theorem summable_adelicThetaTerm (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Summable fun ξ : Kˣ ↦ (f : AdeleRing (𝓞 K) K → ℂ)
      ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) :=
  (summable_norm_adelicThetaTerm f g).of_norm

/-- Continuity of `adelicThetaIdele f` on `𝕀_K`, by local uniform domination and the Weierstrass
M-test on compact neighborhoods. -/
theorem continuous_adelicThetaIdele (f : adelicSchwartz K) :
    Continuous (adelicThetaIdele f) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  obtain ⟨S, hS_comp, hS_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨M, hM_sum, _, hM⟩ := exists_uniform_dominator_adelicSchwartz f hS_comp
  have hf_cont : Continuous (f : AdeleRing (𝓞 K) K → ℂ) := continuous_of_mem_adelicSchwartz f.2
  have hcontOn : ContinuousOn (adelicThetaIdele f) S :=
    continuousOn_tsum (fun ξ ↦
      (hf_cont.comp (Units.continuous_val.comp (continuous_const.mul continuous_id))).continuousOn)
      hM_sum (fun ξ g hg ↦ hM g hg ξ)
  exact hcontOn.continuousAt hS_nhds

/-- Continuity of `adelicThetaNormIdele f` on `𝕀_K`. -/
theorem continuous_adelicThetaNormIdele (f : adelicSchwartz K) :
    Continuous (adelicThetaNormIdele f) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  obtain ⟨S, hS_comp, hS_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨M, hM_sum, _, hM⟩ := exists_uniform_dominator_adelicSchwartz f hS_comp
  have hf_cont : Continuous (f : AdeleRing (𝓞 K) K → ℂ) := continuous_of_mem_adelicSchwartz f.2
  have hcontOn : ContinuousOn (adelicThetaNormIdele f) S :=
    continuousOn_tsum (fun ξ ↦
      ((continuous_norm.comp hf_cont).comp
        (Units.continuous_val.comp (continuous_const.mul continuous_id))).continuousOn)
      hM_sum (fun ξ g hg ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM g hg ξ)
  exact hcontOn.continuousAt hS_nhds

/-- Left `Kˣ`-invariance of `adelicThetaIdele f`. -/
theorem adelicThetaIdele_unitEmbedding_mul (f : adelicSchwartz K) (η : Kˣ)
    (g : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele f (IdeleGroup.unitEmbedding (𝓞 K) K η * g) = adelicThetaIdele f g := by
  rw [adelicThetaIdele, adelicThetaIdele]
  let F : Kˣ → ℂ := fun ξ ↦ (f : AdeleRing (𝓞 K) K → ℂ)
    ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)
  have hcongr : (fun ξ : Kˣ ↦ (f : AdeleRing (𝓞 K) K → ℂ)
      ((IdeleGroup.unitEmbedding (𝓞 K) K ξ *
        (IdeleGroup.unitEmbedding (𝓞 K) K η * g) : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) =
      fun ξ ↦ F (Equiv.mulRight η ξ) := by
    funext ξ
    simp only [F, Equiv.coe_mulRight, map_mul, mul_assoc]
  rw [hcongr]
  exact (Equiv.mulRight η).tsum_eq F

/-- Left `Kˣ`-invariance of `adelicThetaNormIdele f`. -/
theorem adelicThetaNormIdele_unitEmbedding_mul (f : adelicSchwartz K) (η : Kˣ)
    (g : IdeleGroup (𝓞 K) K) :
    adelicThetaNormIdele f (IdeleGroup.unitEmbedding (𝓞 K) K η * g) =
      adelicThetaNormIdele f g := by
  rw [adelicThetaNormIdele, adelicThetaNormIdele]
  let F : Kˣ → ℝ := fun ξ ↦ ‖(f : AdeleRing (𝓞 K) K → ℂ)
    ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)‖
  have hcongr : (fun ξ : Kˣ ↦ ‖(f : AdeleRing (𝓞 K) K → ℂ)
      ((IdeleGroup.unitEmbedding (𝓞 K) K ξ *
        (IdeleGroup.unitEmbedding (𝓞 K) K η * g) : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)‖) =
      fun ξ ↦ F (Equiv.mulRight η ξ) := by
    funext ξ
    simp only [F, Equiv.coe_mulRight, map_mul, mul_assoc]
  rw [hcongr]
  exact (Equiv.mulRight η).tsum_eq F

/-- Triangle inequality `‖Φ_K(f)(g)‖ ≤ ∑_{ξ ∈ Kˣ} ‖f(ξ g)‖`. -/
theorem norm_adelicThetaIdele_le (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    ‖adelicThetaIdele f g‖ ≤ adelicThetaNormIdele f g :=
  norm_tsum_le_tsum_norm (summable_norm_adelicThetaTerm f g)

/-- `adelicThetaIdele` vanishes on `0`. -/
@[simp]
theorem adelicThetaIdele_zero (g : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele (0 : adelicSchwartz K) g = 0 := by
  simp [adelicThetaIdele]

/-- `adelicThetaIdele` is additive in `f`. -/
@[simp]
theorem adelicThetaIdele_add (f₁ f₂ : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele (f₁ + f₂) g = adelicThetaIdele f₁ g + adelicThetaIdele f₂ g := by
  simp only [adelicThetaIdele, Submodule.coe_add, Pi.add_apply]
  exact (summable_adelicThetaTerm f₁ g).tsum_add (summable_adelicThetaTerm f₂ g)

/-- `adelicThetaIdele` is `ℂ`-homogeneous in `f`. -/
@[simp]
theorem adelicThetaIdele_smul (c : ℂ) (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele (c • f) g = c * adelicThetaIdele f g := by
  simp only [adelicThetaIdele, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

/-- The **global adelic theta-function** `Φ_K(f) ∈ C(C_K, ℂ)`, obtained by descending the
continuous `Kˣ`-invariant function `adelicThetaIdele f` from `𝕀_K` to `C_K = 𝕀_K / Kˣ`. -/
def adelicTheta (f : adelicSchwartz K) : C(IdeleClassGroup (𝓞 K) K, ℂ) where
  toFun := Quotient.lift (adelicThetaIdele f) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
      (QuotientGroup.leftRel_apply (s := IdeleGroup.principalSubgroup (𝓞 K) K)).mp hrel
    obtain ⟨ξ, hξ⟩ := hmem
    have hg₂ : g₂ = IdeleGroup.unitEmbedding (𝓞 K) K ξ * g₁ := by
      have : g₁ * (g₁⁻¹ * g₂) = g₁ * IdeleGroup.unitEmbedding (𝓞 K) K ξ :=
        congrArg (g₁ * ·) hξ.symm
      rw [mul_inv_cancel_left] at this
      rw [this, mul_comm]
    rw [hg₂, adelicThetaIdele_unitEmbedding_mul]
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk
      (N := IdeleGroup.principalSubgroup (𝓞 K) K)).continuous_iff.mpr
      (continuous_adelicThetaIdele f)

/-- Evaluating `adelicTheta f` on an idele class `QuotientGroup.mk g` gives `adelicThetaIdele f g`.
-/
@[simp]
theorem adelicTheta_mk (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta f (QuotientGroup.mk g) = adelicThetaIdele f g := by
  rw [adelicTheta]
  rfl

/-- The continuous absolute-value adelic theta-function `g ↦ ∑_{ξ ∈ Kˣ} ‖f(ξ g')‖` on `C_K`. -/
def adelicThetaNorm (f : adelicSchwartz K) : C(IdeleClassGroup (𝓞 K) K, ℝ) where
  toFun := Quotient.lift (adelicThetaNormIdele f) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
      (QuotientGroup.leftRel_apply (s := IdeleGroup.principalSubgroup (𝓞 K) K)).mp hrel
    obtain ⟨ξ, hξ⟩ := hmem
    have hg₂ : g₂ = IdeleGroup.unitEmbedding (𝓞 K) K ξ * g₁ := by
      have : g₁ * (g₁⁻¹ * g₂) = g₁ * IdeleGroup.unitEmbedding (𝓞 K) K ξ :=
        congrArg (g₁ * ·) hξ.symm
      rw [mul_inv_cancel_left] at this
      rw [this, mul_comm]
    rw [hg₂, adelicThetaNormIdele_unitEmbedding_mul]
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk
      (N := IdeleGroup.principalSubgroup (𝓞 K) K)).continuous_iff.mpr
      (continuous_adelicThetaNormIdele f)

/-- Evaluating `adelicThetaNorm f` on `QuotientGroup.mk g` gives `adelicThetaNormIdele f g`. -/
@[simp]
theorem adelicThetaNorm_mk (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaNorm f (QuotientGroup.mk g) = adelicThetaNormIdele f g := by
  rw [adelicThetaNorm]
  rfl

/-- Pointwise bound `‖adelicTheta f c‖ ≤ adelicThetaNorm f c` on `C_K`. -/
theorem norm_adelicTheta_le (f : adelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    ‖adelicTheta f c‖ ≤ adelicThetaNorm f c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact norm_adelicThetaIdele_le f g

variable (K) in
/-- The **global adelic theta-function operator** `Φ_K : 𝓢(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)`. -/
def adelicThetaOp : adelicSchwartz K →ₗ[ℂ] C(IdeleClassGroup (𝓞 K) K, ℂ) where
  toFun := adelicTheta
  map_add' f₁ f₂ := ContinuousMap.ext fun c ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact adelicThetaIdele_add f₁ f₂ g
  map_smul' c f := ContinuousMap.ext fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact adelicThetaIdele_smul c f g

/-- Evaluation of `adelicThetaOp K`. -/
@[simp]
theorem adelicThetaOp_apply (f : adelicSchwartz K) : adelicThetaOp K f = adelicTheta f := by
  rw [adelicThetaOp]
  rfl

/-- The global adelic theta-function of the standard adelic Gaussian is purely real (`im = 0`). -/
theorem adelicTheta_standardAdelicGaussian_im_eq_zero (c : IdeleClassGroup (𝓞 K) K) :
    (adelicTheta (standardAdelicGaussian K) c).im = 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [adelicTheta_mk, adelicThetaIdele,
    Complex.im_tsum (summable_adelicThetaTerm (standardAdelicGaussian K) g)]
  simp [standardAdelicGaussian_im_eq_zero]

/-- **Strict positivity (non-vanishing witness)**: for every number field `K` and every idele class
`c ∈ C_K`, the real part of `Φ_K(f₀)(c)` for the standard adelic Gaussian `f₀` is strictly positive.
-/
theorem adelicTheta_standardAdelicGaussian_re_pos (c : IdeleClassGroup (𝓞 K) K) :
    0 < (adelicTheta (standardAdelicGaussian K) c).re := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [adelicTheta_mk, adelicThetaIdele,
    Complex.re_tsum (summable_adelicThetaTerm (standardAdelicGaussian K) g)]
  -- Find a nonzero `d : 𝓞 K` clearing the denominators of `g.2`.
  obtain ⟨d, hd0, hd⟩ :=
    exists_mul_mem_integralAdeles_of_isCompact (K := K) (S := {(g : AdeleRing (𝓞 K) K).2})
      isCompact_singleton
  have hdK : algebraMap (𝓞 K) K d ≠ 0 := by simpa using hd0
  let ξ₀ : Kˣ := Units.mk0 (algebraMap (𝓞 K) K d) hdK
  have hsum_re : Summable fun ξ : Kˣ ↦
      ((standardAdelicGaussian K : AdeleRing (𝓞 K) K → ℂ)
        ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * g : IdeleGroup (𝓞 K) K) :
          AdeleRing (𝓞 K) K)).re :=
    Complex.reCLM.summable (summable_adelicThetaTerm (standardAdelicGaussian K) g)
  have hpos₀ : 0 < ((standardAdelicGaussian K : AdeleRing (𝓞 K) K → ℂ)
      ((IdeleGroup.unitEmbedding (𝓞 K) K ξ₀ * g : IdeleGroup (𝓞 K) K) :
        AdeleRing (𝓞 K) K)).re := by
    refine standardAdelicGaussian_re_pos_of_mem_integralAdeles ?_
    rw [coe_unitEmbedding_mul, adele_snd_mul]
    have hmem := hd (g : AdeleRing (𝓞 K) K).2 rfl
    have hcoe : (algebraMap K (AdeleRing (𝓞 K) K) ξ₀).2 =
        algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) d := by
      change algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K d) = _
      exact (IsScalarTower.algebraMap_apply (𝓞 K) K (FiniteAdeleRing (𝓞 K) K) d).symm
    rw [hcoe]
    exact hmem
  exact lt_of_lt_of_le hpos₀
    (hsum_re.le_tsum ξ₀ fun ξ _ ↦ standardAdelicGaussian_re_nonneg _)

end NumberField.AdelicTheta
