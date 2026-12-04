/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.MellinInversion
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_1.ModulatedGroup

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Exponentially Decaying Schwartz Space $\mathcal{S}_I(\mathbb{R}_{>0})$ and $\mathcal{AS}(C_I)$

This module constructs the two foundational locally convex spaces on $\mathbb{R}_{>0}$ and on
vertical strips $C_I = \{s \in \mathbb{C} \mid \mathrm{Re}\, s \in I\}$:

1. **Exponentially decaying Schwartz space $\mathcal{S}_I(\mathbb{R}_{>0})$**
   (`MeasureTheory.ExpSchwartzPosReal I`):
   functions `ϕ : ℝ≥0ˣ → ℂ` such that for every `a ∈ I`, the logarithmic exponential twist
   `u ↦ exp(a * u) * ϕ(exp u)` lies in Mathlib's Schwartz space `𝓢(ℝ, ℂ)`, equipped with the
   projective locally convex topology induced by the twist maps `T_a`.
2. **Canonical bridge to $\mathcal{S}_E(\mathbb{R}_{>0})$**
   (`ExpSchwartzPosReal.ofCanonicalCLM`, `ExpSchwartzPosReal.toCanonical`,
   `ExpSchwartzPosReal.equivCanonical`):
   continuous inclusion of the canonical space `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal`
   into `ExpSchwartzPosReal I` for every `I : Set ℝ`, and a continuous linear isomorphism
   `ExpSchwartzPosReal Set.univ ≃L[ℂ] PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal` intertwining
   left translation `translateCLE` with multiplicative dilation `dilateCLM`.
3. **Analytic rapidly decreasing strip space $\mathcal{AS}(C_I)$**
   (`MeasureTheory.AnalyticSchwartzStrip I`):
   functions `F : ℂ → ℂ` holomorphic on `C_I`, normalized to `0` outside `C_I`, whose vertical
   slices `y ↦ F(a + i y)` lie in `𝓢(ℝ, ℂ)` with uniform quadratic vertical decay on closed
   subintervals `[[a₁, a₂]] ⊆ I`, topologized by the vertical-slice maps `S_a`.
4. **Continuous linear automorphisms**:
   - `ExpSchwartzPosReal.translateCLE` (left translation `L_q ϕ(t) = ϕ(q⁻¹ t)`),
   - `ExpSchwartzPosReal.mulUnitaryCLE` (unitary power twist `t ↦ t^{i x₀} ϕ(t)`),
   - `AnalyticSchwartzStrip.mulCpowCLE` (multiplication by `q^s`),
   - `AnalyticSchwartzStrip.shiftImCLE` (vertical imaginary shift `s ↦ s + i x₀`).
5. **Rescaled Fourier isomorphism `mellinSliceFourierCLE`**:
   `f ↦ (y ↦ 𝓕 f (-y / (2π)))` on `𝓢(ℝ, ℂ)` with its forward and inverse integral formulas.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff FourierTransform NNReal SchwartzMap

namespace MeasureTheory

/-! ### Open vertical strips `C_I` and temperate phase multipliers -/

/-- The vertical strip `C_I = {s : ℂ | s.re ∈ I}` associated to a set of real abscissas `I`. -/
def verticalStripSet (I : Set ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ I}

@[simp, grind =]
theorem mem_verticalStripSet_iff {I : Set ℝ} {s : ℂ} :
    s ∈ verticalStripSet I ↔ s.re ∈ I := Iff.rfl

theorem isOpen_verticalStripSet {I : Set ℝ} (hI : IsOpen I) : IsOpen (verticalStripSet I) :=
  hI.preimage Complex.continuous_re

/-- Vertical shift `s ↦ s + i x₀` preserves every vertical strip `C_I`. -/
theorem add_mul_I_mem_verticalStripSet_iff {I : Set ℝ} {s : ℂ} (x₀ : ℝ) :
    s + (x₀ : ℂ) * Complex.I ∈ verticalStripSet I ↔ s ∈ verticalStripSet I := by
  simp [verticalStripSet]

/-- The oscillatory phase `u ↦ exp(i * c * u)` has temperate growth on `ℝ` for every `c : ℝ`. -/
theorem hasTemperateGrowth_exp_ofReal_mul_I (c : ℝ) :
    (fun u : ℝ ↦ Complex.exp (((c * u : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth := by
  have hsmooth : ContDiff ℝ ∞ (fun u : ℝ ↦ Complex.exp (((c * u : ℝ) : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hiter : ∀ (n : ℕ) (u : ℝ),
      iteratedDeriv n (fun v : ℝ ↦ Complex.exp (((c * v : ℝ) : ℂ) * Complex.I)) u =
        ((c : ℂ) * Complex.I) ^ n * Complex.exp (((c * u : ℝ) : ℂ) * Complex.I) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [iteratedDeriv_succ, show iteratedDeriv n
          (fun v : ℝ ↦ Complex.exp (((c * v : ℝ) : ℂ) * Complex.I)) =
          fun v ↦ ((c : ℂ) * Complex.I) ^ n * Complex.exp (((c * v : ℝ) : ℂ) * Complex.I)
          from funext ih]
      have hlin : HasDerivAt (fun v : ℝ ↦ ((c : ℂ) * Complex.I) * (v : ℂ))
          ((c : ℂ) * Complex.I) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul ((c : ℂ) * Complex.I)
      have hmul := (hlin.cexp).const_mul (((c : ℂ) * Complex.I) ^ n)
      have hfun : (fun v : ℝ ↦ ((c : ℂ) * Complex.I) ^ n *
          Complex.exp (((c : ℂ) * Complex.I) * (v : ℂ))) =
          fun v ↦ ((c : ℂ) * Complex.I) ^ n * Complex.exp (((c * v : ℝ) : ℂ) * Complex.I) := by
        ext v; congr 2; push_cast; ring
      rw [hfun] at hmul
      rw [hmul.deriv, pow_succ]
      have harg : (c : ℂ) * Complex.I * (u : ℂ) = ((c * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      ring
  refine ⟨hsmooth, fun n ↦ ⟨0, |c| ^ n, fun u ↦ ?_⟩⟩
  rw [pow_zero, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter n u, norm_mul,
    norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The Fourier transform as a `ℂ`-linear topological isomorphism `𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ)`. -/
def schwartzFourierCLE : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  let invCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))).comp
      (SchwartzMap.fourierTransformCLM ℂ)
  { toLinearMap := (SchwartzMap.fourierTransformCLM ℂ).toLinearMap
    invFun := invCLM
    left_inv := fun f ↦ by
      change 𝓕⁻ (𝓕 f) = f
      exact FourierPair.fourierInv_fourier_eq f
    right_inv := fun f ↦ by
      change 𝓕 (𝓕⁻ f) = f
      exact FourierInvPair.fourier_fourierInv_eq f
    continuous_toFun := (SchwartzMap.fourierTransformCLM ℂ).continuous
    continuous_invFun := invCLM.continuous }

@[simp, grind =]
theorem schwartzFourierCLE_apply (f : 𝓢(ℝ, ℂ)) :
    schwartzFourierCLE f = 𝓕 f :=
  SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ) f

@[simp, grind =]
theorem schwartzFourierCLE_symm_apply (f : 𝓢(ℝ, ℂ)) :
    schwartzFourierCLE.symm f = 𝓕⁻ f := rfl

/-- The linear homeomorphism `y ↦ -(y / (2π))` on `ℝ` with inverse `ξ ↦ -(2π ξ)`. -/
def mellinFreqCLE : ℝ ≃L[ℝ] ℝ where
  toFun y := -(y / (2 * Real.pi))
  invFun ξ := -(2 * Real.pi * ξ)
  map_add' x y := by ring
  map_smul' r x := by simp; ring
  left_inv y := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  right_inv ξ := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  continuous_toFun := (continuous_id.div_const _).neg
  continuous_invFun := (continuous_const.mul continuous_id).neg

@[simp, grind =]
theorem mellinFreqCLE_apply (y : ℝ) : mellinFreqCLE y = -(y / (2 * Real.pi)) := rfl

@[simp, grind =]
theorem mellinFreqCLE_symm_apply (ξ : ℝ) : mellinFreqCLE.symm ξ = -(2 * Real.pi * ξ) := rfl

/-- The rescaled Fourier transform `f ↦ (y ↦ 𝓕 f (-y / (2π)))` as a `ℂ`-linear topological
isomorphism `𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ)`, matching the Mellin integral `∫ e^{i y u} f(u) du`. -/
def mellinSliceFourierCLE : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  schwartzFourierCLE.trans
    { toLinearMap := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mellinFreqCLE).toLinearMap
      invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mellinFreqCLE.symm
      left_inv := fun f ↦ by
        ext ξ
        change (f : ℝ → ℂ) (mellinFreqCLE (mellinFreqCLE.symm ξ)) = (f : ℝ → ℂ) ξ
        rw [mellinFreqCLE.apply_symm_apply]
      right_inv := fun f ↦ by
        ext y
        change (f : ℝ → ℂ) (mellinFreqCLE.symm (mellinFreqCLE y)) = (f : ℝ → ℂ) y
        rw [mellinFreqCLE.symm_apply_apply]
      continuous_toFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mellinFreqCLE).continuous
      continuous_invFun :=
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mellinFreqCLE.symm).continuous }

@[simp, grind =]
theorem mellinSliceFourierCLE_apply (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (mellinSliceFourierCLE f : ℝ → ℂ) y = 𝓕 (f : ℝ → ℂ) (-(y / (2 * Real.pi))) := by
  change (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mellinFreqCLE (schwartzFourierCLE f) :
    ℝ → ℂ) y = _
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    schwartzFourierCLE_apply, SchwartzMap.fourier_coe]
  rfl

@[simp, grind =]
theorem mellinSliceFourierCLE_symm_apply (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (mellinSliceFourierCLE.symm g : ℝ → ℂ) u =
      𝓕⁻ (fun ξ : ℝ ↦ (g : ℝ → ℂ) (-(2 * Real.pi * ξ))) u := by
  let g' : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mellinFreqCLE.symm g
  change ((𝓕⁻ g' : 𝓢(ℝ, ℂ)) : ℝ → ℂ) u = _
  rw [SchwartzMap.fourierInv_coe]
  rfl

/-- Integral representation of `mellinSliceFourierCLE f`:
`mellinSliceFourierCLE f y = ∫ u : ℝ, Complex.exp (i y u) * f u`. -/
theorem mellinSliceFourierCLE_eq_integral (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (mellinSliceFourierCLE f : ℝ → ℂ) y =
      ∫ u : ℝ, Complex.exp ((u : ℂ) * ((y : ℂ) * Complex.I)) * (f : ℝ → ℂ) u := by
  rw [mellinSliceFourierCLE_apply, Real.fourier_eq']
  congr 1
  ext u
  rw [smul_eq_mul]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinner : inner ℝ u (-(y / (2 * Real.pi))) = -(y / (2 * Real.pi)) * u := rfl
  have harg : (-2 * Real.pi * inner ℝ u (-(y / (2 * Real.pi))) : ℝ) = u * y := by
    rw [hinner]
    field_simp [hpi]
  rw [harg]
  congr 1
  push_cast
  ring

/-- Inverse integral representation of `mellinSliceFourierCLE.symm g`:
`mellinSliceFourierCLE.symm g u = (2π)⁻¹ * ∫ y : ℝ, exp(-i y u) * g y`. -/
theorem mellinSliceFourierCLE_symm_eq_integral (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (mellinSliceFourierCLE.symm g : ℝ → ℂ) u =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, Complex.exp (-((u : ℂ) * ((y : ℂ) * Complex.I))) * (g : ℝ → ℂ) y := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [mellinSliceFourierCLE_symm_apply, Real.fourierInv_eq']
  have hchange := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp ((2 * Real.pi * ((-(2 * Real.pi)⁻¹ * y) * u) : ℝ) * Complex.I) •
      (g : ℝ → ℂ) y) (-(2 * Real.pi))
  have hsub : (fun ξ : ℝ ↦
      Complex.exp ((2 * Real.pi * inner ℝ ξ u : ℝ) * Complex.I) •
        (g : ℝ → ℂ) (-(2 * Real.pi * ξ))) =
      fun ξ ↦
        (fun y : ℝ ↦ Complex.exp ((2 * Real.pi * ((-(2 * Real.pi)⁻¹ * y) * u) : ℝ) * Complex.I) •
          (g : ℝ → ℂ) y) (-(2 * Real.pi) * ξ) := by
    ext ξ
    have hinner : inner ℝ ξ u = u * ξ := rfl
    rw [hinner]
    congr 2
    · congr 2
      field_simp [hpi.ne']
    · ring
  rw [hsub, hchange, abs_inv, abs_neg, abs_of_pos hpi, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  congr 1
  ext y
  rw [smul_eq_mul]
  congr 1
  have harg : (2 * Real.pi * ((-(2 * Real.pi)⁻¹ * y) * u) : ℝ) = -(u * y) := by
    field_simp [hpi.ne']
  rw [harg]
  congr 1
  push_cast
  ring

/-! ### Exponentially decaying Schwartz space $\mathcal{S}_I(\mathbb{R}_{>0})$ -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- A function `ϕ : ℝ≥0ˣ → ℂ` belongs to $\mathcal{S}_I(\mathbb{R}_{>0})$ if for every `a ∈ I`,
its logarithmic exponential twist `u ↦ exp(a * u) * ϕ (posRealExp u)` lies in Mathlib's Schwartz
space `𝓢(ℝ, ℂ)`. For `I = Set.univ`, `ExpSchwartzPosReal.equivCanonical` identifies this space
continuously and linearly with the canonical hub `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal`. -/
@[ext]
structure ExpSchwartzPosReal (I : Set ℝ) where
  /-- The underlying complex-valued function on `ℝ≥0ˣ`. -/
  toFun : ℝ≥0ˣ → ℂ
  /-- For each `a ∈ I`, the exponential twist `u ↦ exp(a * u) * toFun (posRealExp u)` lies in
  `𝓢(ℝ, ℂ)`. -/
  twist_mem : ∀ a ∈ I, ∃ ψ : 𝓢(ℝ, ℂ),
    ∀ u : ℝ, (ψ : ℝ → ℂ) u = (Real.exp (a * u) : ℂ) * toFun (posRealExp u)

namespace ExpSchwartzPosReal

variable {I : Set ℝ}

instance instFunLike : FunLike (ExpSchwartzPosReal I) ℝ≥0ˣ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem coe_mk (f : ℝ≥0ˣ → ℂ)
    (hf : ∀ a ∈ I, ∃ ψ : 𝓢(ℝ, ℂ),
      ∀ u : ℝ, (ψ : ℝ → ℂ) u = (Real.exp (a * u) : ℂ) * f (posRealExp u)) (t : ℝ≥0ˣ) :
    (⟨f, hf⟩ : ExpSchwartzPosReal I) t = f t := rfl

/-- The canonical twist operator `T_a : ExpSchwartzPosReal I → 𝓢(ℝ, ℂ)` for `a ∈ I`, sending
`ϕ` to `u ↦ exp(a * u) * ϕ (posRealExp u)`. -/
def twistSchwartz (ϕ : ExpSchwartzPosReal I) {a : ℝ} (ha : a ∈ I) : 𝓢(ℝ, ℂ) :=
  (ϕ.twist_mem a ha).choose

@[simp, grind =]
theorem twistSchwartz_apply (ϕ : ExpSchwartzPosReal I) {a : ℝ} (ha : a ∈ I) (u : ℝ) :
    (ϕ.twistSchwartz ha : ℝ → ℂ) u = (Real.exp (a * u) : ℂ) * ϕ (posRealExp u) :=
  (ϕ.twist_mem a ha).choose_spec u

/-- Every element of `ExpSchwartzPosReal I` is continuous whenever `I` is nonempty. -/
theorem continuous (ϕ : ExpSchwartzPosReal I) (hI : I.Nonempty) : Continuous ϕ := by
  obtain ⟨a, ha⟩ := hI
  have hfn : (ϕ : ℝ≥0ˣ → ℂ) = fun t ↦
      (Real.exp (-a * posRealLog t) : ℂ) * (ϕ.twistSchwartz ha : ℝ → ℂ) (posRealLog t) := by
    ext t
    rw [twistSchwartz_apply, posRealExp_posRealLog, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    have h0 : -a * posRealLog t + a * posRealLog t = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [hfn]
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_posRealLog))).mul
    ((ϕ.twistSchwartz ha).continuous.comp continuous_posRealLog)

/-! #### Complex vector space and projective locally convex topology -/

instance instZero : Zero (ExpSchwartzPosReal I) where
  zero := ⟨0, fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩

@[simp, grind =]
theorem zero_apply (t : ℝ≥0ˣ) : (0 : ExpSchwartzPosReal I) t = 0 := rfl

instance instAdd : Add (ExpSchwartzPosReal I) where
  add ϕ₁ ϕ₂ := ⟨fun t ↦ ϕ₁ t + ϕ₂ t, fun a ha ↦
    ⟨ϕ₁.twistSchwartz ha + ϕ₂.twistSchwartz ha, fun u ↦ by
      simp [mul_add]⟩⟩

@[simp, grind =]
theorem add_apply (ϕ₁ ϕ₂ : ExpSchwartzPosReal I) (t : ℝ≥0ˣ) :
    (ϕ₁ + ϕ₂) t = ϕ₁ t + ϕ₂ t := rfl

instance instNeg : Neg (ExpSchwartzPosReal I) where
  neg ϕ := ⟨fun t ↦ -ϕ t, fun a ha ↦
    ⟨-(ϕ.twistSchwartz ha), fun u ↦ by simp⟩⟩

@[simp, grind =]
theorem neg_apply (ϕ : ExpSchwartzPosReal I) (t : ℝ≥0ˣ) : (-ϕ) t = -ϕ t := rfl

instance instSub : Sub (ExpSchwartzPosReal I) where
  sub ϕ₁ ϕ₂ := ⟨fun t ↦ ϕ₁ t - ϕ₂ t, fun a ha ↦
    ⟨ϕ₁.twistSchwartz ha - ϕ₂.twistSchwartz ha, fun u ↦ by
      simp [mul_sub]⟩⟩

@[simp, grind =]
theorem sub_apply (ϕ₁ ϕ₂ : ExpSchwartzPosReal I) (t : ℝ≥0ˣ) :
    (ϕ₁ - ϕ₂) t = ϕ₁ t - ϕ₂ t := rfl

instance instSMulComplex : SMul ℂ (ExpSchwartzPosReal I) where
  smul c ϕ := ⟨fun t ↦ c * ϕ t, fun a ha ↦
    ⟨c • ϕ.twistSchwartz ha, fun u ↦ by
      simp [smul_eq_mul, mul_left_comm]⟩⟩

@[simp, grind =]
theorem smul_apply (c : ℂ) (ϕ : ExpSchwartzPosReal I) (t : ℝ≥0ˣ) :
    (c • ϕ) t = c * ϕ t := rfl

instance instAddCommGroup : AddCommGroup (ExpSchwartzPosReal I) where
  add_assoc ϕ₁ ϕ₂ ϕ₃ := by ext t; exact add_assoc (ϕ₁ t) (ϕ₂ t) (ϕ₃ t)
  zero_add ϕ := by ext t; exact zero_add (ϕ t)
  add_zero ϕ := by ext t; exact add_zero (ϕ t)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel ϕ := by ext t; exact neg_add_cancel (ϕ t)
  add_comm ϕ₁ ϕ₂ := by ext t; exact add_comm (ϕ₁ t) (ϕ₂ t)
  sub_eq_add_neg ϕ₁ ϕ₂ := by ext t; exact sub_eq_add_neg (ϕ₁ t) (ϕ₂ t)

instance instModuleComplex : Module ℂ (ExpSchwartzPosReal I) where
  one_smul ϕ := by ext t; exact one_mul (ϕ t)
  mul_smul c₁ c₂ ϕ := by ext t; exact mul_assoc c₁ c₂ (ϕ t)
  smul_zero c := by ext t; exact mul_zero c
  smul_add c ϕ₁ ϕ₂ := by ext t; exact mul_add c (ϕ₁ t) (ϕ₂ t)
  add_smul c₁ c₂ ϕ := by ext t; exact add_mul c₁ c₂ (ϕ t)
  zero_smul ϕ := by ext t; exact zero_mul (ϕ t)

instance instModuleReal : Module ℝ (ExpSchwartzPosReal I) :=
  Module.compHom (ExpSchwartzPosReal I) (algebraMap ℝ ℂ)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (ExpSchwartzPosReal I) where
  smul_assoc r c ϕ := by
    ext t
    change ((r : ℂ) * c) * ϕ t = (r : ℂ) * (c * ϕ t)
    ring

/-- The twist operator `T_a : ExpSchwartzPosReal I →ₗ[ℂ] 𝓢(ℝ, ℂ)` as a `ℂ`-linear map. -/
def twistLinearMap (I : Set ℝ) {a : ℝ} (ha : a ∈ I) :
    ExpSchwartzPosReal I →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun ϕ := ϕ.twistSchwartz ha
  map_add' ϕ₁ ϕ₂ := by ext u; simp [mul_add]
  map_smul' c ϕ := by ext u; simp [smul_eq_mul, mul_left_comm]

@[simp, grind =]
theorem twistLinearMap_apply (I : Set ℝ) {a : ℝ} (ha : a ∈ I) (ϕ : ExpSchwartzPosReal I) :
    twistLinearMap I ha ϕ = ϕ.twistSchwartz ha := rfl

/-- The generating family of seminorms on `ExpSchwartzPosReal I`:
`p_{a, k, n}(ϕ) = SchwartzMap.seminorm ℂ k n (T_a ϕ)`. -/
def seminormFamily (I : Set ℝ) :
    SeminormFamily ℂ (ExpSchwartzPosReal I) (I × ℕ × ℕ) :=
  fun idx ↦ (SchwartzMap.seminorm ℂ idx.2.1 idx.2.2).comp (twistLinearMap I idx.1.2)

theorem seminormFamily_apply (I : Set ℝ) (idx : I × ℕ × ℕ) (ϕ : ExpSchwartzPosReal I) :
    seminormFamily I idx ϕ = SchwartzMap.seminorm ℂ idx.2.1 idx.2.2 (ϕ.twistSchwartz idx.1.2) :=
  rfl

/-- Projective locally convex topology on `ExpSchwartzPosReal I` induced by the twist operators
`T_a : ExpSchwartzPosReal I → 𝓢(ℝ, ℂ)` (`a ∈ I`). -/
instance instTopologicalSpace : TopologicalSpace (ExpSchwartzPosReal I) :=
  (seminormFamily I).moduleFilterBasis.topology

theorem withSeminorms : WithSeminorms (seminormFamily I) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ExpSchwartzPosReal I) :=
  withSeminorms.isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (ExpSchwartzPosReal I) :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (ExpSchwartzPosReal I) :=
  ⟨(continuous_smul (M := ℂ) (X := ExpSchwartzPosReal I)).comp
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)⟩

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ExpSchwartzPosReal I) :=
  (withSeminorms (I := I)).toLocallyConvexSpace

/-- For each `a ∈ I`, the twist operator `T_a : ExpSchwartzPosReal I →L[ℂ] 𝓢(ℝ, ℂ)` is
continuous. -/
def twistCLM (I : Set ℝ) {a : ℝ} (ha : a ∈ I) :
    ExpSchwartzPosReal I →L[ℂ] 𝓢(ℝ, ℂ) where
  toLinearMap := twistLinearMap I ha
  cont := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms (I := I))
      (schwartz_withSeminorms ℂ ℝ ℂ) (twistLinearMap I ha) fun ⟨k, n⟩ ↦ ?_
    refine ⟨{(⟨a, ha⟩, k, n)}, 1, ?_⟩
    intro ϕ
    simp [seminormFamily]

@[simp, grind =]
theorem twistCLM_apply (I : Set ℝ) {a : ℝ} (ha : a ∈ I) (ϕ : ExpSchwartzPosReal I) :
    twistCLM I ha ϕ = ϕ.twistSchwartz ha := rfl

/-- When `I` is nonempty, `ExpSchwartzPosReal I` is Hausdorff (`T2Space`). -/
theorem t2Space_of_nonempty (hI : I.Nonempty) : T2Space (ExpSchwartzPosReal I) := by
  obtain ⟨a, ha⟩ := hI
  have hinj : Function.Injective (twistCLM I ha) := by
    intro ϕ₁ ϕ₂ h
    ext t
    have hu := congrArg (fun ψ : 𝓢(ℝ, ℂ) ↦ (ψ : ℝ → ℂ) (posRealLog t)) h
    simp only [twistCLM_apply, twistSchwartz_apply, posRealExp_posRealLog] at hu
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hu
  exact T2Space.of_injective_continuous hinj (twistCLM I ha).continuous

/-- Universal continuity criterion into `ExpSchwartzPosReal I`: a linear map `L : E →ₗ[ℂ]
ExpSchwartzPosReal I` is continuous iff `T_a ∘ L` is continuous for every `a ∈ I`. -/
theorem continuous_linearMap_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (L : E →ₗ[ℂ] ExpSchwartzPosReal I) :
    Continuous L ↔ ∀ a (ha : a ∈ I), Continuous ((twistLinearMap I ha).comp L) := by
  constructor
  · intro hL a ha
    exact (twistCLM I ha).continuous.comp hL
  · intro h
    rw [WithSeminorms.continuous_iff_continuous_comp (withSeminorms (I := I))]
    rintro ⟨⟨a, ha⟩, k, n⟩
    have hcomp := ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp (h a ha)
    exact hcomp

/-! #### Continuous left translation and unitary power twisting on `ExpSchwartzPosReal I` -/

/-- Left translation `L_q ϕ(t) = ϕ(q⁻¹ * t)` on `ExpSchwartzPosReal I`. -/
def translate (q : ℝ≥0ˣ) (ϕ : ExpSchwartzPosReal I) : ExpSchwartzPosReal I where
  toFun t := ϕ (q⁻¹ * t)
  twist_mem a ha := by
    refine ⟨((Real.exp (a * posRealLog q) : ℝ) : ℂ) •
      (ϕ.twistSchwartz ha).compSubConstCLM ℂ (posRealLog q), fun u ↦ ?_⟩
    simp only [SchwartzMap.compSubConstCLM_apply, twistSchwartz_apply, smul_eq_mul,
      _root_.smul_apply]
    have hmul : posRealExp (u - posRealLog q) = q⁻¹ * posRealExp u := by
      rw [sub_eq_add_neg, posRealExp_add, posRealExp_neg, posRealExp_posRealLog, mul_comm]
    rw [hmul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have harg : a * posRealLog q + a * (u - posRealLog q) = a * u := by ring
    rw [harg]

@[simp, grind =]
theorem translate_apply (q : ℝ≥0ˣ) (ϕ : ExpSchwartzPosReal I) (t : ℝ≥0ˣ) :
    (translate q ϕ) t = ϕ (q⁻¹ * t) := rfl

@[simp, grind =]
theorem twistSchwartz_translate (q : ℝ≥0ˣ) (ϕ : ExpSchwartzPosReal I) {a : ℝ} (ha : a ∈ I) :
    (translate q ϕ).twistSchwartz ha =
      ((Real.exp (a * posRealLog q) : ℝ) : ℂ) •
        (ϕ.twistSchwartz ha).compSubConstCLM ℂ (posRealLog q) := by
  ext u
  simp only [twistSchwartz_apply, translate_apply, SchwartzMap.compSubConstCLM_apply, smul_eq_mul,
    _root_.smul_apply]
  have hmul : posRealExp (u - posRealLog q) = q⁻¹ * posRealExp u := by
    rw [sub_eq_add_neg, posRealExp_add, posRealExp_neg, posRealExp_posRealLog, mul_comm]
  rw [hmul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have harg : a * posRealLog q + a * (u - posRealLog q) = a * u := by ring
  rw [harg]

/-- Left translation `L_q` as a `ℂ`-linear map on `ExpSchwartzPosReal I`. -/
def translateLM (I : Set ℝ) (q : ℝ≥0ˣ) :
    ExpSchwartzPosReal I →ₗ[ℂ] ExpSchwartzPosReal I where
  toFun := translate q
  map_add' _ _ := by ext t; rfl
  map_smul' _ _ := by ext t; rfl

theorem continuous_translateLM (I : Set ℝ) (q : ℝ≥0ˣ) : Continuous (translateLM I q) := by
  rw [continuous_linearMap_iff]
  intro a ha
  let rhs : ExpSchwartzPosReal I →L[ℂ] 𝓢(ℝ, ℂ) :=
    (((Real.exp (a * posRealLog q) : ℝ) : ℂ) •
      (SchwartzMap.compSubConstCLM ℂ (posRealLog q))).comp (twistCLM I ha)
  have heq : ⇑((twistLinearMap I ha).comp (translateLM I q)) = ⇑rhs := by
    ext ϕ u
    change ((translate q ϕ).twistSchwartz ha : ℝ → ℂ) u =
      ((Real.exp (a * posRealLog q) : ℝ) : ℂ) *
        ((ϕ.twistSchwartz ha).compSubConstCLM ℂ (posRealLog q) : ℝ → ℂ) u
    rw [twistSchwartz_translate]
    rfl
  rw [heq]
  exact rhs.continuous

/-- Left translation `L_q` as a continuous linear automorphism of `ExpSchwartzPosReal I`. -/
def translateCLE (I : Set ℝ) (q : ℝ≥0ˣ) : ExpSchwartzPosReal I ≃L[ℂ] ExpSchwartzPosReal I where
  toLinearMap := translateLM I q
  invFun := translateLM I q⁻¹
  left_inv ϕ := by ext t; change ϕ (q⁻¹ * ((q⁻¹)⁻¹ * t)) = ϕ t; simp
  right_inv ϕ := by ext t; change ϕ ((q⁻¹)⁻¹ * (q⁻¹ * t)) = ϕ t; simp
  continuous_toFun := continuous_translateLM I q
  continuous_invFun := continuous_translateLM I q⁻¹

@[simp, grind =]
theorem translateCLE_apply (I : Set ℝ) (q : ℝ≥0ˣ) (ϕ : ExpSchwartzPosReal I) (t : ℝ≥0ˣ) :
    translateCLE I q ϕ t = ϕ (q⁻¹ * t) := rfl

@[simp, grind =]
theorem translateCLE_symm (I : Set ℝ) (q : ℝ≥0ˣ) :
    (translateCLE I q).symm = translateCLE I q⁻¹ := by
  ext ϕ t
  rfl

/-- Unitary power twist `(M_{x₀} ϕ)(t) = t^{i x₀} * ϕ(t)` on `ExpSchwartzPosReal I`. -/
def mulUnitary (x₀ : ℝ) (ϕ : ExpSchwartzPosReal I) : ExpSchwartzPosReal I where
  toFun t := (posRealVal t : ℂ) ^ ((x₀ : ℂ) * Complex.I) * ϕ t
  twist_mem a ha := by
    refine ⟨SchwartzMap.smulLeftCLM ℂ
      (fun u : ℝ ↦ Complex.exp (((x₀ * u : ℝ) : ℂ) * Complex.I)) (ϕ.twistSchwartz ha),
      fun u ↦ ?_⟩
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_ofReal_mul_I x₀),
      smul_eq_mul, twistSchwartz_apply, posRealVal_posRealExp,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    have hexp_eq : Complex.exp (((x₀ * u : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((u : ℂ) * ((x₀ : ℂ) * Complex.I)) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    ring

@[simp, grind =]
theorem mulUnitary_apply (x₀ : ℝ) (ϕ : ExpSchwartzPosReal I) (t : ℝ≥0ˣ) :
    mulUnitary x₀ ϕ t = (posRealVal t : ℂ) ^ ((x₀ : ℂ) * Complex.I) * ϕ t := rfl

@[simp, grind =]
theorem twistSchwartz_mulUnitary (x₀ : ℝ) (ϕ : ExpSchwartzPosReal I) {a : ℝ} (ha : a ∈ I) :
    (mulUnitary x₀ ϕ).twistSchwartz ha =
      SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ Complex.exp (((x₀ * u : ℝ) : ℂ) * Complex.I))
        (ϕ.twistSchwartz ha) := by
  ext u
  rw [twistSchwartz_apply, mulUnitary_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_ofReal_mul_I x₀), smul_eq_mul,
    twistSchwartz_apply, posRealVal_posRealExp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  have hexp_eq : Complex.exp (((x₀ * u : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((u : ℂ) * ((x₀ : ℂ) * Complex.I)) := by
    congr 1; push_cast; ring
  rw [hexp_eq]
  ring

/-- Multiplication by `t^{i x₀}` as a `ℂ`-linear map on `ExpSchwartzPosReal I`. -/
def mulUnitaryLM (I : Set ℝ) (x₀ : ℝ) :
    ExpSchwartzPosReal I →ₗ[ℂ] ExpSchwartzPosReal I where
  toFun := mulUnitary x₀
  map_add' ϕ₁ ϕ₂ := by ext t; exact mul_add _ (ϕ₁ t) (ϕ₂ t)
  map_smul' c ϕ := by ext t; exact mul_left_comm _ c (ϕ t)

theorem continuous_mulUnitaryLM (I : Set ℝ) (x₀ : ℝ) : Continuous (mulUnitaryLM I x₀) := by
  rw [continuous_linearMap_iff]
  intro a ha
  let rhs : ExpSchwartzPosReal I →L[ℂ] 𝓢(ℝ, ℂ) :=
    (SchwartzMap.smulLeftCLM ℂ
      (fun u : ℝ ↦ Complex.exp (((x₀ * u : ℝ) : ℂ) * Complex.I))).comp (twistCLM I ha)
  have heq : ⇑((twistLinearMap I ha).comp (mulUnitaryLM I x₀)) = ⇑rhs := by
    ext ϕ u
    change ((mulUnitary x₀ ϕ).twistSchwartz ha : ℝ → ℂ) u = (rhs ϕ : ℝ → ℂ) u
    rw [twistSchwartz_mulUnitary]
    rfl
  rw [heq]
  exact rhs.continuous

/-- Multiplication by `t^{i x₀}` as a continuous linear automorphism of `ExpSchwartzPosReal I`. -/
def mulUnitaryCLE (I : Set ℝ) (x₀ : ℝ) : ExpSchwartzPosReal I ≃L[ℂ] ExpSchwartzPosReal I where
  toLinearMap := mulUnitaryLM I x₀
  invFun := mulUnitaryLM I (-x₀)
  left_inv ϕ := by
    ext t
    change (posRealVal t : ℂ) ^ (((-x₀ : ℝ) : ℂ) * Complex.I) *
      ((posRealVal t : ℂ) ^ ((x₀ : ℂ) * Complex.I) * ϕ t) = ϕ t
    rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero t))]
    have h0 : ((-x₀ : ℝ) : ℂ) * Complex.I + (x₀ : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.cpow_zero, one_mul]
  right_inv ϕ := by
    ext t
    change (posRealVal t : ℂ) ^ ((x₀ : ℂ) * Complex.I) *
      ((posRealVal t : ℂ) ^ (((-x₀ : ℝ) : ℂ) * Complex.I) * ϕ t) = ϕ t
    rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero t))]
    have h0 : (x₀ : ℂ) * Complex.I + ((-x₀ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.cpow_zero, one_mul]
  continuous_toFun := continuous_mulUnitaryLM I x₀
  continuous_invFun := continuous_mulUnitaryLM I (-x₀)

@[simp, grind =]
theorem mulUnitaryCLE_apply (I : Set ℝ) (x₀ : ℝ) (ϕ : ExpSchwartzPosReal I) (t : ℝ≥0ˣ) :
    mulUnitaryCLE I x₀ ϕ t = (posRealVal t : ℂ) ^ ((x₀ : ℂ) * Complex.I) * ϕ t := rfl

/-- The log-Gaussian witness `t ↦ exp(-(log t)²)` lies in `ExpSchwartzPosReal I` for every `I`. -/
def logGaussian (I : Set ℝ) : ExpSchwartzPosReal I where
  toFun t := Complex.exp (-((posRealLog t : ℂ) ^ 2))
  twist_mem a _ := by
    let ψ : 𝓢(ℝ, ℂ) :=
      ((Real.exp (a ^ 2 / 4) : ℝ) : ℂ) •
        (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by simp)).compSubConstCLM ℂ (a / 2)
    refine ⟨ψ, fun u ↦ ?_⟩
    simp only [ψ, _root_.smul_apply, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.gaussian_apply, smul_eq_mul, posRealLog_posRealExp, Real.norm_eq_abs]
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

@[simp, grind =]
theorem logGaussian_apply (I : Set ℝ) (t : ℝ≥0ˣ) :
    logGaussian I t = Complex.exp (-((posRealLog t : ℂ) ^ 2)) := rfl

theorem logGaussian_ne_zero (I : Set ℝ) : logGaussian I ≠ 0 := by
  intro h
  have h1 := congrArg (fun ϕ : ExpSchwartzPosReal I ↦ ϕ 1) h
  simp [logGaussian] at h1

/-! #### Canonical bridge to `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal` -/

private lemma contDiff_ofReal_exp_mul (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (Real.exp (a * u) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma iteratedDeriv_ofReal_exp_mul (a : ℝ) (m : ℕ) (u : ℝ) :
    iteratedDeriv m (fun v : ℝ ↦ (Real.exp (a * v) : ℂ)) u =
      (a : ℂ) ^ m * (Real.exp (a * u) : ℂ) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv m (fun v : ℝ ↦ (Real.exp (a * v) : ℂ)) =
        fun v ↦ (a : ℂ) ^ m * (Real.exp (a * v) : ℂ) from funext ih]
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (a * v)) (Real.exp (a * u) * a) u := by
      simpa using ((hasDerivAt_id u).const_mul a).exp
    have h2 : HasDerivAt (fun v : ℝ ↦ (Real.exp (a * v) : ℂ))
        ((Real.exp (a * u) * a : ℝ) : ℂ) u := by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.hasFDerivAt (x := Real.exp (a * u))).comp_hasDerivAt u h1
    rw [(h2.const_mul ((a : ℂ) ^ m)).deriv, pow_succ]; push_cast; ring

private lemma iteratedDeriv_exp_mul (a : ℝ) {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * F v) u =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * (a : ℂ) ^ i * (Real.exp (a * u) : ℂ) *
          iteratedDeriv (n - i) F u := by
  have h1 : ContDiffAt ℝ n (fun v : ℝ ↦ (Real.exp (a * v) : ℂ)) u :=
    ((contDiff_ofReal_exp_mul a).of_le (mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ n F u := (hF.of_le (mod_cast le_top)).contDiffAt
  change iteratedDeriv n ((fun v : ℝ ↦ (Real.exp (a * v) : ℂ)) * F) u = _
  rw [iteratedDeriv_mul h1 h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_ofReal_exp_mul]; ring

private lemma ofCanonical_twist_pointwise_le
    (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal) (a : ℝ) (k n : ℕ) (u : ℝ) :
    ‖u‖ ^ k * ‖iteratedFDeriv ℝ n
        (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * f.logFun v) u‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |a| ^ i * (Nat.factorial k : ℝ)) *
        (((Finset.range (n + 1)).image (fun i ↦ (n - i, Nat.ceil |a| + 1))).sup
          (fun p ↦ PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.seminorm p.1 p.2)) f := by
  let N : ℕ := Nat.ceil |a| + 1
  let pFam : ℕ × ℕ → Seminorm ℂ PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal :=
    fun p ↦ PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.seminorm p.1 p.2
  let s : Finset (ℕ × ℕ) := (Finset.range (n + 1)).image (fun i ↦ (n - i, N))
  change ‖u‖ ^ k * ‖iteratedFDeriv ℝ n
      (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * f.logFun v) u‖ ≤
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |a| ^ i * (Nat.factorial k : ℝ)) *
      (s.sup pFam) f
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
    iteratedDeriv_exp_mul a f.smooth']
  have hexp_fac : |u| ^ k * Real.exp (a * u) ≤
      (Nat.factorial k : ℝ) * Real.exp ((N : ℝ) * |u|) := by
    have hpow : |u| ^ k ≤ (Nat.factorial k : ℝ) * Real.exp |u| := by
      have h := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) k
      rw [div_le_iff₀ (by positivity)] at h; simpa [mul_comm] using h
    have hN : |a| + 1 ≤ (N : ℝ) := by push_cast [N]; linarith [Nat.le_ceil |a|]
    have harg : |u| + a * u ≤ (N : ℝ) * |u| := by
      have h1 : a * u ≤ |a| * |u| := (le_abs_self _).trans_eq (abs_mul a u)
      have h2 : (|a| + 1) * |u| ≤ (N : ℝ) * |u| := mul_le_mul_of_nonneg_right hN (abs_nonneg u)
      linarith
    calc |u| ^ k * Real.exp (a * u)
        ≤ ((Nat.factorial k : ℝ) * Real.exp |u|) * Real.exp (a * u) := by gcongr
      _ = (Nat.factorial k : ℝ) * Real.exp (|u| + a * u) := by rw [mul_assoc, Real.exp_add]
      _ ≤ (Nat.factorial k : ℝ) * Real.exp ((N : ℝ) * |u|) := by gcongr
  calc |u| ^ k * ‖∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * (a : ℂ) ^ i *
          (Real.exp (a * u) : ℂ) * iteratedDeriv (n - i) f.logFun u‖
      ≤ |u| ^ k * ∑ i ∈ Finset.range (n + 1), ‖(n.choose i : ℂ) * (a : ℂ) ^ i *
          (Real.exp (a * u) : ℂ) * iteratedDeriv (n - i) f.logFun u‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), |u| ^ k * ‖(n.choose i : ℂ) * (a : ℂ) ^ i *
          (Real.exp (a * u) : ℂ) * iteratedDeriv (n - i) f.logFun u‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          ((n.choose i : ℝ) * |a| ^ i * (Nat.factorial k : ℝ)) * (s.sup pFam) f := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hnorm : ‖(n.choose i : ℂ) * (a : ℂ) ^ i * (Real.exp (a * u) : ℂ) *
            iteratedDeriv (n - i) f.logFun u‖ = (n.choose i : ℝ) * |a| ^ i * Real.exp (a * u) *
              ‖iteratedDeriv (n - i) f.logFun u‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hle_sup : pFam (n - i, N) ≤ s.sup pFam :=
          Finset.le_sup (f := pFam) (Finset.mem_image_of_mem _ hi)
        have hsem : Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv (n - i) f.logFun u‖ ≤
            (s.sup pFam) f :=
          (PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.le_seminorm (n - i) N f u).trans (hle_sup f)
        rw [hnorm]
        calc |u| ^ k * ((n.choose i : ℝ) * |a| ^ i * Real.exp (a * u) *
                ‖iteratedDeriv (n - i) f.logFun u‖)
            = (n.choose i : ℝ) * |a| ^ i *
                ((|u| ^ k * Real.exp (a * u)) * ‖iteratedDeriv (n - i) f.logFun u‖) := by ring
          _ ≤ (n.choose i : ℝ) * |a| ^ i * (((Nat.factorial k : ℝ) * Real.exp ((N : ℝ) * |u|)) *
                ‖iteratedDeriv (n - i) f.logFun u‖) := by gcongr
          _ = ((n.choose i : ℝ) * |a| ^ i * (Nat.factorial k : ℝ)) *
                (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv (n - i) f.logFun u‖) := by ring
          _ ≤ ((n.choose i : ℝ) * |a| ^ i * (Nat.factorial k : ℝ)) * (s.sup pFam) f := by gcongr
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |a| ^ i * (Nat.factorial k : ℝ)) *
          (s.sup pFam) f := (Finset.sum_mul _ _ _).symm

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Canonical inclusion of the hub space `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal`
($\mathcal{S}_E(\mathbb{R}_{>0})$) into `ExpSchwartzPosReal I` ($\mathcal{S}_I(\mathbb{R}_{>0})$)
for any abscissa set `I : Set ℝ`. -/
def ofCanonical (I : Set ℝ) (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal) :
    ExpSchwartzPosReal I where
  toFun t := f.logFun (posRealLog t)
  twist_mem a _ := by
    refine ⟨⟨fun u ↦ (Real.exp (a * u) : ℂ) * f.logFun u,
      (contDiff_ofReal_exp_mul a).mul f.smooth',
      fun k n ↦ ⟨_, by exact ofCanonical_twist_pointwise_le f a k n⟩⟩, fun u ↦ ?_⟩
    change (Real.exp (a * u) : ℂ) * f.logFun u =
      (Real.exp (a * u) : ℂ) * f.logFun (posRealLog (posRealExp u))
    rw [posRealLog_posRealExp]

@[simp, grind =]
theorem ofCanonical_apply (I : Set ℝ) (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal)
    (t : ℝ≥0ˣ) : ofCanonical I f t = f.logFun (posRealLog t) := rfl

@[grind =]
theorem ofCanonical_posRealExp (I : Set ℝ) (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal)
    (u : ℝ) : ofCanonical I f (posRealExp u) = f.logFun u := by simp [ofCanonical]

/-- `ofCanonical I f` agrees with `f.evalPos` on every `t : ℝ≥0ˣ`. -/
theorem ofCanonical_eq_evalPos (I : Set ℝ) (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal)
    (t : ℝ≥0ˣ) : ofCanonical I f t = f.evalPos (posRealVal t) := by
  rw [ofCanonical_apply, PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.evalPos_of_pos f
    (posRealVal_pos t), posRealLog_def]

/-- Continuous `ℂ`-linear inclusion `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal →L[ℂ]
ExpSchwartzPosReal I` for any `I : Set ℝ`. -/
def ofCanonicalCLM (I : Set ℝ) :
    PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal →L[ℂ] ExpSchwartzPosReal I :=
  let L : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal →ₗ[ℂ] ExpSchwartzPosReal I :=
    { toFun := ofCanonical I
      map_add' := fun _ _ ↦ by ext t; rfl
      map_smul' := fun _ _ ↦ by ext t; rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded
        PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.withSeminorms (withSeminorms (I := I)) L
        fun ⟨⟨a, ha⟩, k, n⟩ ↦ ?_
      let C : ℝ := ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * |a| ^ i * (Nat.factorial k : ℝ)
      have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
      refine ⟨(Finset.range (n + 1)).image (fun i ↦ (n - i, Nat.ceil |a| + 1)), ⟨C, hC⟩,
        fun f ↦ ?_⟩
      change SchwartzMap.seminorm ℂ k n ((ofCanonical I f).twistSchwartz ha) ≤ _
      have htw : ((ofCanonical I f).twistSchwartz ha : ℝ → ℂ) =
          fun v ↦ (Real.exp (a * v) : ℂ) * f.logFun v := by
        ext v; simp [twistSchwartz_apply]
      refine SchwartzMap.seminorm_le_bound ℂ k n ((ofCanonical I f).twistSchwartz ha)
        (mul_nonneg hC (apply_nonneg _ _)) fun u ↦ ?_
      rw [htw]; exact ofCanonical_twist_pointwise_le f a k n u }

@[simp, grind =]
theorem ofCanonicalCLM_apply (I : Set ℝ) (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal) :
    ofCanonicalCLM I f = ofCanonical I f := rfl

private lemma toCanonical_exp_mul_le (ϕ : ExpSchwartzPosReal Set.univ) (a : ℝ) (k : ℕ) (u : ℝ) :
    Real.exp (a * u) * ‖iteratedDeriv k (fun v : ℝ ↦ ϕ (posRealExp v)) u‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * |a| ^ i * seminormFamily Set.univ (⟨a, mem_univ _⟩, 0, k - i) ϕ := by
  let ψ : 𝓢(ℝ, ℂ) := ϕ.twistSchwartz (mem_univ a)
  have hfun : (fun v : ℝ ↦ ϕ (posRealExp v)) =
      fun v : ℝ ↦ (Real.exp ((-a) * v) : ℂ) * (ψ : ℝ → ℂ) v := by
    ext v
    simp only [ψ, twistSchwartz_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : (-a) * v + a * v = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [hfun, iteratedDeriv_exp_mul (-a) (ψ.smooth ⊤) k u]
  calc Real.exp (a * u) * ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * ((-a : ℝ) : ℂ) ^ i *
          (Real.exp ((-a) * u) : ℂ) * iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖
      ≤ Real.exp (a * u) * ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : ℂ) * ((-a : ℝ) : ℂ) ^ i *
          (Real.exp ((-a) * u) : ℂ) * iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ i ∈ Finset.range (k + 1), Real.exp (a * u) * ‖(k.choose i : ℂ) * ((-a : ℝ) : ℂ) ^ i *
          (Real.exp ((-a) * u) : ℂ) * iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |a| ^ i *
          seminormFamily Set.univ (⟨a, mem_univ _⟩, 0, k - i) ϕ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnorm : ‖(k.choose i : ℂ) * ((-a : ℝ) : ℂ) ^ i * (Real.exp ((-a) * u) : ℂ) *
            iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖ = (k.choose i : ℝ) * |a| ^ i *
              Real.exp ((-a) * u) * ‖iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
            Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (a * u) * Real.exp ((-a) * u) = 1 := by
          rw [← Real.exp_add, show a * u + (-a) * u = 0 by ring, Real.exp_zero]
        have hsem : ‖iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖ ≤
            seminormFamily Set.univ (⟨a, mem_univ _⟩, 0, k - i) ϕ := by
          simpa [seminormFamily_apply, ψ] using SchwartzMap.le_seminorm' ℂ 0 (k - i) ψ u
        rw [hnorm]
        calc Real.exp (a * u) * ((k.choose i : ℝ) * |a| ^ i * Real.exp ((-a) * u) *
                ‖iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖)
            = (k.choose i : ℝ) * |a| ^ i * (Real.exp (a * u) * Real.exp ((-a) * u)) *
                ‖iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖ := by ring
          _ = (k.choose i : ℝ) * |a| ^ i * ‖iteratedDeriv (k - i) (ψ : ℝ → ℂ) u‖ := by
                rw [hexp1, mul_one]
          _ ≤ (k.choose i : ℝ) * |a| ^ i *
                seminormFamily Set.univ (⟨a, mem_univ _⟩, 0, k - i) ϕ := by gcongr

private lemma toCanonical_decay_pointwise_le
    (ϕ : ExpSchwartzPosReal Set.univ) (k N : ℕ) (u : ℝ) :
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k (fun v : ℝ ↦ ϕ (posRealExp v)) u‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (N : ℝ) ^ i) *
        ((((Finset.range (k + 1)).image
            (fun i ↦ ((⟨(N : ℝ), mem_univ _⟩ : ↑(Set.univ : Set ℝ)), 0, k - i))) ∪
          ((Finset.range (k + 1)).image
            (fun i ↦ ((⟨-(N : ℝ), mem_univ _⟩ : ↑(Set.univ : Set ℝ)), 0, k - i)))).sup
          (seminormFamily Set.univ)) ϕ := by
  let s₁ : Finset (↑(Set.univ : Set ℝ) × ℕ × ℕ) :=
    (Finset.range (k + 1)).image (fun i ↦ (⟨(N : ℝ), mem_univ _⟩, 0, k - i))
  let s₂ : Finset (↑(Set.univ : Set ℝ) × ℕ × ℕ) :=
    (Finset.range (k + 1)).image (fun i ↦ (⟨-(N : ℝ), mem_univ _⟩, 0, k - i))
  change Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k (fun v : ℝ ↦ ϕ (posRealExp v)) u‖ ≤
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (N : ℝ) ^ i) *
      ((s₁ ∪ s₂).sup (seminormFamily Set.univ)) ϕ
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    refine (toCanonical_exp_mul_le ϕ (N : ℝ) k u).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [abs_of_nonneg (Nat.cast_nonneg N)]
    have hle : seminormFamily Set.univ (⟨(N : ℝ), mem_univ _⟩, 0, k - i) ≤
        (s₁ ∪ s₂).sup (seminormFamily Set.univ) :=
      Finset.le_sup (f := seminormFamily Set.univ)
        (Finset.mem_union_left s₂ (Finset.mem_image_of_mem _ hi))
    exact mul_le_mul_of_nonneg_left (hle ϕ) (by positivity)
  · rw [abs_of_nonpos hu, show (N : ℝ) * -u = (-(N : ℝ)) * u by ring]
    refine (toCanonical_exp_mul_le ϕ (-(N : ℝ)) k u).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
    have hle : seminormFamily Set.univ (⟨-(N : ℝ), mem_univ _⟩, 0, k - i) ≤
        (s₁ ∪ s₂).sup (seminormFamily Set.univ) :=
      Finset.le_sup (f := seminormFamily Set.univ)
        (Finset.mem_union_right s₁ (Finset.mem_image_of_mem _ hi))
    exact mul_le_mul_of_nonneg_left (hle ϕ) (by positivity)

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Canonical projection from `ExpSchwartzPosReal Set.univ`
($\mathcal{S}_{\mathbb{R}}(\mathbb{R}_{>0})$) to the hub space
`PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal` ($\mathcal{S}_E(\mathbb{R}_{>0})$). -/
def toCanonical (ϕ : ExpSchwartzPosReal Set.univ) :
    PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal where
  logFun u := ϕ (posRealExp u)
  smooth' := by
    have hfun : (fun u : ℝ ↦ ϕ (posRealExp u)) = (ϕ.twistSchwartz (mem_univ 0) : ℝ → ℂ) := by
      ext u; simp [twistSchwartz_apply]
    rw [hfun]; exact (ϕ.twistSchwartz (mem_univ 0)).smooth ⊤
  decay' k N := by exact ⟨_, toCanonical_decay_pointwise_le ϕ k N⟩

@[simp, grind =]
theorem toCanonical_logFun (ϕ : ExpSchwartzPosReal Set.univ) (u : ℝ) :
    (toCanonical ϕ).logFun u = ϕ (posRealExp u) := rfl

/-- `(toCanonical ϕ).evalPos` agrees with `ϕ` on every `t : ℝ≥0ˣ`. -/
theorem toCanonical_evalPos (ϕ : ExpSchwartzPosReal Set.univ) (t : ℝ≥0ˣ) :
    (toCanonical ϕ).evalPos (posRealVal t) = ϕ t := by
  rw [PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.evalPos_of_pos _ (posRealVal_pos t),
    toCanonical_logFun, ← posRealLog_def, posRealExp_posRealLog]

@[simp, grind =]
theorem toCanonical_ofCanonical (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal) :
    toCanonical (ofCanonical Set.univ f) = f := by ext u; simp

@[simp, grind =]
theorem ofCanonical_toCanonical (ϕ : ExpSchwartzPosReal Set.univ) :
    ofCanonical Set.univ (toCanonical ϕ) = ϕ := by
  ext t
  change (toCanonical ϕ).logFun (posRealLog t) = ϕ t
  rw [toCanonical_logFun, posRealExp_posRealLog]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Canonical `ℂ`-linear topological isomorphism
`ExpSchwartzPosReal Set.univ ≃L[ℂ] PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal`
bridging $\mathcal{S}_{\mathbb{R}}(\mathbb{R}_{>0})$ onto the canonical hub
$\mathcal{S}_E(\mathbb{R}_{>0})$. -/
def equivCanonical :
    ExpSchwartzPosReal Set.univ ≃L[ℂ] PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal :=
  let toLM : ExpSchwartzPosReal Set.univ →ₗ[ℂ] PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal :=
    { toFun := toCanonical
      map_add' := fun _ _ ↦ by ext u; rfl
      map_smul' := fun _ _ ↦ by ext u; rfl }
  have hcont : Continuous toLM := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms (I := Set.univ))
      PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.withSeminorms toLM fun ⟨k, N⟩ ↦ ?_
    let C : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (N : ℝ) ^ i
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
    let s : Finset (↑(Set.univ : Set ℝ) × ℕ × ℕ) :=
      ((Finset.range (k + 1)).image (fun i ↦ (⟨(N : ℝ), mem_univ _⟩, 0, k - i))) ∪
      ((Finset.range (k + 1)).image (fun i ↦ (⟨-(N : ℝ), mem_univ _⟩, 0, k - i)))
    refine ⟨s, ⟨C, hC⟩, fun ϕ ↦ ?_⟩
    refine PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.seminorm_le_bound k N (toCanonical ϕ)
      (mul_nonneg hC (apply_nonneg _ _)) fun u ↦ ?_
    change Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k (fun v : ℝ ↦ ϕ (posRealExp v)) u‖ ≤
      C * (s.sup (seminormFamily Set.univ)) ϕ
    exact toCanonical_decay_pointwise_le ϕ k N u
  { toLinearMap := toLM
    invFun := ofCanonical Set.univ
    left_inv := ofCanonical_toCanonical
    right_inv := toCanonical_ofCanonical
    continuous_toFun := hcont
    continuous_invFun := (ofCanonicalCLM Set.univ).continuous }

@[simp, grind =]
theorem equivCanonical_apply (ϕ : ExpSchwartzPosReal Set.univ) :
    equivCanonical ϕ = toCanonical ϕ := rfl

@[simp, grind =]
theorem equivCanonical_symm_apply (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal) :
    equivCanonical.symm f = ofCanonical Set.univ f := rfl

/-- `toCanonical` intertwines left translation `translateCLE Set.univ q` with multiplicative
dilation `dilateCLM (posRealVal q⁻¹)` on the canonical hub. -/
theorem toCanonical_translateCLE (q : ℝ≥0ˣ) (ϕ : ExpSchwartzPosReal Set.univ) :
    toCanonical (translateCLE Set.univ q ϕ) =
      PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.dilateCLM
        (posRealVal q⁻¹) (posRealVal_pos q⁻¹) (toCanonical ϕ) := by
  ext u
  rw [toCanonical_logFun, translateCLE_apply,
    PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.logFun_dilateCLM, toCanonical_logFun]
  congr 1
  rw [posRealVal_inv, Real.log_inv, ← posRealLog_def, posRealExp_add, posRealExp_neg,
    posRealExp_posRealLog, mul_comm]

/-- `ofCanonical I` intertwines multiplicative dilation `dilateCLM (posRealVal q⁻¹)` with left
translation `translateCLE I q`. -/
theorem ofCanonical_dilateCLM (I : Set ℝ) (q : ℝ≥0ˣ)
    (f : PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal) :
    ofCanonical I
        (PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.dilateCLM
          (posRealVal q⁻¹) (posRealVal_pos q⁻¹) f) =
      translateCLE I q (ofCanonical I f) := by
  ext t
  change ofCanonical I _ t = translateCLE I q (ofCanonical I f) t
  rw [ofCanonical_apply, PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.logFun_dilateCLM,
    translateCLE_apply, ofCanonical_apply]
  congr 1
  rw [posRealLog_def, posRealLog_def, posRealVal_mul,
    Real.log_mul (posRealVal_ne_zero q⁻¹) (posRealVal_ne_zero t), add_comm]

end ExpSchwartzPosReal

/-! ### Holomorphic rapidly decreasing strip space $\mathcal{AS}(C_I)$ -/

/-- A function `F : ℂ → ℂ` belongs to $\mathcal{AS}(C_I)$ if:
1. `F` is holomorphic on `C_I = {s : ℂ | s.re ∈ I}`, normalized to `0` outside `C_I`,
2. every vertical slice `y ↦ F(a + i y)` (`a ∈ I`) belongs to `𝓢(ℝ, ℂ)`, and
3. on every compact closed subinterval `[[a₁, a₂]] ⊆ I`, `F` satisfies uniform quadratic vertical
   decay `‖F(σ + i y)‖ ≤ C / (1 + y²)`. -/
@[ext]
structure AnalyticSchwartzStrip (I : Set ℝ) where
  /-- The underlying function `ℂ → ℂ` (normalized to `0` outside `verticalStripSet I`). -/
  toFun : ℂ → ℂ
  /-- Normalization outside `C_I`: `toFun s = 0` when `s.re ∉ I`. -/
  eq_zero_of_notMem : ∀ s : ℂ, s.re ∉ I → toFun s = 0
  /-- Holomorphicity on the open vertical strip `C_I`. -/
  differentiableOn : DifferentiableOn ℂ toFun (verticalStripSet I)
  /-- Each vertical slice `y ↦ toFun (a + i y)` belongs to `𝓢(ℝ, ℂ)`. -/
  slice_mem : ∀ a ∈ I, ∃ ψ : 𝓢(ℝ, ℂ),
    ∀ y : ℝ, (ψ : ℝ → ℂ) y = toFun ((a : ℂ) + (y : ℂ) * Complex.I)
  /-- Uniform vertical quadratic decay on closed subintervals `[[a₁, a₂]] ⊆ I`. -/
  vertical_decay : ∀ a₁ a₂ : ℝ, Set.uIcc a₁ a₂ ⊆ I →
    ∃ C : ℝ, ∀ σ ∈ Set.uIcc a₁ a₂, ∀ y : ℝ,
      ‖toFun ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + y ^ 2)

namespace AnalyticSchwartzStrip

variable {I : Set ℝ}

instance instFunLike : FunLike (AnalyticSchwartzStrip I) ℂ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hz hdiff hslice hdec) (s : ℂ) :
    (⟨f, hz, hdiff, hslice, hdec⟩ : AnalyticSchwartzStrip I) s = f s := rfl

/-- Vertical slice `S_a F ∈ 𝓢(ℝ, ℂ)` at abscissa `a ∈ I`: `y ↦ F(a + i y)`. -/
def sliceSchwartz (F : AnalyticSchwartzStrip I) {a : ℝ} (ha : a ∈ I) : 𝓢(ℝ, ℂ) :=
  (F.slice_mem a ha).choose

@[simp, grind =]
theorem sliceSchwartz_apply (F : AnalyticSchwartzStrip I) {a : ℝ} (ha : a ∈ I) (y : ℝ) :
    (F.sliceSchwartz ha : ℝ → ℂ) y = F ((a : ℂ) + (y : ℂ) * Complex.I) :=
  (F.slice_mem a ha).choose_spec y

/-! #### Complex vector space and projective locally convex topology -/

instance instZero : Zero (AnalyticSchwartzStrip I) where
  zero :=
    { toFun := 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      differentiableOn := differentiableOn_const 0
      slice_mem := fun _ _ ↦ ⟨0, fun _ ↦ rfl⟩
      vertical_decay := fun _ _ _ ↦ ⟨0, fun _ _ y ↦ by simp⟩ }

@[simp, grind =]
theorem zero_apply (s : ℂ) : (0 : AnalyticSchwartzStrip I) s = 0 := rfl

instance instAdd : Add (AnalyticSchwartzStrip I) where
  add F₁ F₂ :=
    { toFun := fun s ↦ F₁ s + F₂ s
      eq_zero_of_notMem := fun s hs ↦ by
        change F₁.toFun s + F₂.toFun s = 0
        rw [F₁.eq_zero_of_notMem s hs, F₂.eq_zero_of_notMem s hs, add_zero]
      differentiableOn := F₁.differentiableOn.add F₂.differentiableOn
      slice_mem := fun a ha ↦ ⟨F₁.sliceSchwartz ha + F₂.sliceSchwartz ha, fun y ↦ by simp⟩
      vertical_decay := fun a₁ a₂ hsub ↦ by
        obtain ⟨C₁, hC₁⟩ := F₁.vertical_decay a₁ a₂ hsub
        obtain ⟨C₂, hC₂⟩ := F₂.vertical_decay a₁ a₂ hsub
        refine ⟨C₁ + C₂, fun σ hσ y ↦ ?_⟩
        calc ‖F₁ ((σ : ℂ) + (y : ℂ) * Complex.I) + F₂ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ ‖F₁ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ + ‖F₂ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ :=
              norm_add_le _ _
          _ ≤ C₁ / (1 + y ^ 2) + C₂ / (1 + y ^ 2) := add_le_add (hC₁ σ hσ y) (hC₂ σ hσ y)
          _ = (C₁ + C₂) / (1 + y ^ 2) := (add_div _ _ _).symm }

@[simp, grind =]
theorem add_apply (F₁ F₂ : AnalyticSchwartzStrip I) (s : ℂ) :
    (F₁ + F₂) s = F₁ s + F₂ s := rfl

instance instNeg : Neg (AnalyticSchwartzStrip I) where
  neg F :=
    { toFun := fun s ↦ -F s
      eq_zero_of_notMem := fun s hs ↦ by
        change -(F.toFun s) = 0
        rw [F.eq_zero_of_notMem s hs, neg_zero]
      differentiableOn := F.differentiableOn.neg
      slice_mem := fun a ha ↦ ⟨-(F.sliceSchwartz ha), fun y ↦ by simp⟩
      vertical_decay := fun a₁ a₂ hsub ↦ by
        obtain ⟨C, hC⟩ := F.vertical_decay a₁ a₂ hsub
        exact ⟨C, fun σ hσ y ↦ by
          change ‖-(F.toFun ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C / (1 + y ^ 2)
          rw [norm_neg]
          exact hC σ hσ y⟩ }

@[simp, grind =]
theorem neg_apply (F : AnalyticSchwartzStrip I) (s : ℂ) : (-F) s = -F s := rfl

instance instSub : Sub (AnalyticSchwartzStrip I) where
  sub F₁ F₂ := F₁ + (-F₂)

@[simp, grind =]
theorem sub_apply (F₁ F₂ : AnalyticSchwartzStrip I) (s : ℂ) :
    (F₁ - F₂) s = F₁ s - F₂ s := (sub_eq_add_neg _ _).symm

instance instSMulComplex : SMul ℂ (AnalyticSchwartzStrip I) where
  smul c F :=
    { toFun := fun s ↦ c * F s
      eq_zero_of_notMem := fun s hs ↦ by
        change c * F.toFun s = 0
        rw [F.eq_zero_of_notMem s hs, mul_zero]
      differentiableOn := (differentiableOn_const c).mul F.differentiableOn
      slice_mem := fun a ha ↦ ⟨c • F.sliceSchwartz ha, fun y ↦ by simp [smul_eq_mul]⟩
      vertical_decay := fun a₁ a₂ hsub ↦ by
        obtain ⟨C, hC⟩ := F.vertical_decay a₁ a₂ hsub
        refine ⟨‖c‖ * C, fun σ hσ y ↦ ?_⟩
        rw [norm_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hC σ hσ y) (norm_nonneg c) }

@[simp, grind =]
theorem smul_apply (c : ℂ) (F : AnalyticSchwartzStrip I) (s : ℂ) :
    (c • F) s = c * F s := rfl

instance instAddCommGroup : AddCommGroup (AnalyticSchwartzStrip I) where
  add_assoc F₁ F₂ F₃ := by ext s; exact add_assoc (F₁ s) (F₂ s) (F₃ s)
  zero_add F := by ext s; exact zero_add (F s)
  add_zero F := by ext s; exact add_zero (F s)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel F := by ext s; exact neg_add_cancel (F s)
  add_comm F₁ F₂ := by ext s; exact add_comm (F₁ s) (F₂ s)
  sub_eq_add_neg _ _ := rfl

instance instModuleComplex : Module ℂ (AnalyticSchwartzStrip I) where
  one_smul F := by ext s; exact one_mul (F s)
  mul_smul c₁ c₂ F := by ext s; exact mul_assoc c₁ c₂ (F s)
  smul_zero c := by ext s; exact mul_zero c
  smul_add c F₁ F₂ := by ext s; exact mul_add c (F₁ s) (F₂ s)
  add_smul c₁ c₂ F := by ext s; exact add_mul c₁ c₂ (F s)
  zero_smul F := by ext s; exact zero_mul (F s)

instance instModuleReal : Module ℝ (AnalyticSchwartzStrip I) :=
  Module.compHom (AnalyticSchwartzStrip I) (algebraMap ℝ ℂ)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (AnalyticSchwartzStrip I) where
  smul_assoc r c F := by
    ext s
    change ((r : ℂ) * c) * F s = (r : ℂ) * (c * F s)
    ring

/-- The vertical slice operator `S_a : AnalyticSchwartzStrip I →ₗ[ℂ] 𝓢(ℝ, ℂ)` (`a ∈ I`). -/
def sliceLinearMap (I : Set ℝ) {a : ℝ} (ha : a ∈ I) :
    AnalyticSchwartzStrip I →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun F := F.sliceSchwartz ha
  map_add' F₁ F₂ := by ext y; simp
  map_smul' c F := by ext y; simp [smul_eq_mul]

@[simp, grind =]
theorem sliceLinearMap_apply (I : Set ℝ) {a : ℝ} (ha : a ∈ I) (F : AnalyticSchwartzStrip I) :
    sliceLinearMap I ha F = F.sliceSchwartz ha := rfl

/-- Generating family of seminorms on `AnalyticSchwartzStrip I`:
`q_{a, k, n}(F) = SchwartzMap.seminorm ℂ k n (S_a F)`. -/
def seminormFamily (I : Set ℝ) :
    SeminormFamily ℂ (AnalyticSchwartzStrip I) (I × ℕ × ℕ) :=
  fun idx ↦ (SchwartzMap.seminorm ℂ idx.2.1 idx.2.2).comp (sliceLinearMap I idx.1.2)

/-- Projective locally convex topology on `AnalyticSchwartzStrip I` induced by all vertical slice
maps `S_a : AnalyticSchwartzStrip I → 𝓢(ℝ, ℂ)` (`a ∈ I`). -/
instance instTopologicalSpace : TopologicalSpace (AnalyticSchwartzStrip I) :=
  (seminormFamily I).moduleFilterBasis.topology

theorem withSeminorms : WithSeminorms (seminormFamily I) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (AnalyticSchwartzStrip I) :=
  withSeminorms.isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (AnalyticSchwartzStrip I) :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (AnalyticSchwartzStrip I) :=
  ⟨(continuous_smul (M := ℂ) (X := AnalyticSchwartzStrip I)).comp
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)⟩

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (AnalyticSchwartzStrip I) :=
  (withSeminorms (I := I)).toLocallyConvexSpace

/-- For each `a ∈ I`, the vertical slice map `S_a : AnalyticSchwartzStrip I →L[ℂ] 𝓢(ℝ, ℂ)` is
continuous. -/
def sliceCLM (I : Set ℝ) {a : ℝ} (ha : a ∈ I) :
    AnalyticSchwartzStrip I →L[ℂ] 𝓢(ℝ, ℂ) where
  toLinearMap := sliceLinearMap I ha
  cont := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms (I := I))
      (schwartz_withSeminorms ℂ ℝ ℂ) (sliceLinearMap I ha) fun ⟨k, n⟩ ↦ ?_
    refine ⟨{(⟨a, ha⟩, k, n)}, 1, ?_⟩
    intro F
    simp [seminormFamily]

@[simp, grind =]
theorem sliceCLM_apply (I : Set ℝ) {a : ℝ} (ha : a ∈ I) (F : AnalyticSchwartzStrip I) :
    sliceCLM I ha F = F.sliceSchwartz ha := rfl

/-- Universal continuity criterion into `AnalyticSchwartzStrip I`: a linear map `L` is continuous
iff `S_a ∘ L` is continuous for every `a ∈ I`. -/
theorem continuous_linearMap_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (L : E →ₗ[ℂ] AnalyticSchwartzStrip I) :
    Continuous L ↔ ∀ a (ha : a ∈ I), Continuous ((sliceLinearMap I ha).comp L) := by
  constructor
  · intro hL a ha
    exact (sliceCLM I ha).continuous.comp hL
  · intro h
    rw [WithSeminorms.continuous_iff_continuous_comp (withSeminorms (I := I))]
    rintro ⟨⟨a, ha⟩, k, n⟩
    have hcomp := ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp (h a ha)
    exact hcomp

/-- `AnalyticSchwartzStrip I` is always Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (AnalyticSchwartzStrip I) := by
  let evalAll : AnalyticSchwartzStrip I → (I → 𝓢(ℝ, ℂ)) :=
    fun F a ↦ sliceCLM I a.2 F
  have hinj : Function.Injective evalAll := by
    intro F₁ F₂ h
    ext s
    by_cases hs : s.re ∈ I
    · have ha := congrArg (fun g : I → 𝓢(ℝ, ℂ) ↦ (g ⟨s.re, hs⟩ : ℝ → ℂ) s.im) h
      simp only [evalAll, sliceCLM_apply, sliceSchwartz_apply, Complex.re_add_im] at ha
      exact ha
    · rw [F₁.eq_zero_of_notMem s hs, F₂.eq_zero_of_notMem s hs]
  have hcont : Continuous evalAll := continuous_pi fun a ↦ (sliceCLM I a.2).continuous
  exact T2Space.of_injective_continuous hinj hcont

/-! #### Continuous operators: multiplication by `q^s` and vertical imaginary shift -/

/-- Multiplication operator `(M_q F)(s) = q^s * F(s)` on `AnalyticSchwartzStrip I`. -/
def mulCpow (q : ℝ≥0ˣ) (F : AnalyticSchwartzStrip I) : AnalyticSchwartzStrip I where
  toFun s := (posRealVal q : ℂ) ^ s * F s
  eq_zero_of_notMem s hs := by
    change (posRealVal q : ℂ) ^ s * F.toFun s = 0
    rw [F.eq_zero_of_notMem s hs, mul_zero]
  differentiableOn := by
    have hq : Differentiable ℂ (fun s : ℂ ↦ (posRealVal q : ℂ) ^ s) :=
      Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero q)))
    exact hq.differentiableOn.mul F.differentiableOn
  slice_mem a ha := by
    let ψ : 𝓢(ℝ, ℂ) :=
      ((Real.exp (a * posRealLog q) : ℝ) : ℂ) •
        SchwartzMap.smulLeftCLM ℂ
          (fun y : ℝ ↦ Complex.exp (((posRealLog q * y : ℝ) : ℂ) * Complex.I))
          (F.sliceSchwartz ha)
    refine ⟨ψ, fun y ↦ ?_⟩
    simp only [ψ, _root_.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_ofReal_mul_I (posRealLog q)),
      sliceSchwartz_apply, smul_eq_mul]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero q)),
      ← Complex.ofReal_log (posRealVal_pos q).le, Complex.ofReal_exp, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    rw [posRealLog_def]
    push_cast
    ring
  vertical_decay a₁ a₂ hsub := by
    obtain ⟨C, hC⟩ := F.vertical_decay a₁ a₂ hsub
    let Mq : ℝ := max (posRealVal q ^ a₁) (posRealVal q ^ a₂)
    refine ⟨Mq * C, fun σ hσ y ↦ ?_⟩
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (posRealVal_pos q), Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have hpow_le : posRealVal q ^ σ ≤ Mq := by
      rcases le_total 1 (posRealVal q) with hq1 | hq1
      · rcases Set.mem_uIcc.mp hσ with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact (Real.rpow_le_rpow_of_exponent_le hq1 h2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le hq1 h1).trans (le_max_left _ _)
      · rcases Set.mem_uIcc.mp hσ with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact (Real.rpow_le_rpow_of_exponent_ge (posRealVal_pos q) hq1 h1).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge (posRealVal_pos q) hq1 h2).trans
            (le_max_right _ _)
    have hMq0 : 0 ≤ Mq := le_trans (Real.rpow_pos_of_pos (posRealVal_pos q) a₁).le (le_max_left _ _)
    rw [mul_div_assoc]
    exact mul_le_mul hpow_le (hC σ hσ y) (norm_nonneg _) hMq0

@[simp, grind =]
theorem mulCpow_apply (q : ℝ≥0ˣ) (F : AnalyticSchwartzStrip I) (s : ℂ) :
    mulCpow q F s = (posRealVal q : ℂ) ^ s * F s := rfl

@[simp, grind =]
theorem sliceSchwartz_mulCpow (q : ℝ≥0ˣ) (F : AnalyticSchwartzStrip I) {a : ℝ} (ha : a ∈ I) :
    (mulCpow q F).sliceSchwartz ha =
      ((Real.exp (a * posRealLog q) : ℝ) : ℂ) •
        SchwartzMap.smulLeftCLM ℂ
          (fun y : ℝ ↦ Complex.exp (((posRealLog q * y : ℝ) : ℂ) * Complex.I))
          (F.sliceSchwartz ha) := by
  ext y
  rw [sliceSchwartz_apply, mulCpow_apply]
  simp only [_root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_ofReal_mul_I (posRealLog q)),
    sliceSchwartz_apply, smul_eq_mul]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero q)),
    ← Complex.ofReal_log (posRealVal_pos q).le, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  rw [posRealLog_def]
  push_cast
  ring

/-- Multiplication by `q^s` as a `ℂ`-linear map on `AnalyticSchwartzStrip I`. -/
def mulCpowLM (I : Set ℝ) (q : ℝ≥0ˣ) :
    AnalyticSchwartzStrip I →ₗ[ℂ] AnalyticSchwartzStrip I where
  toFun := mulCpow q
  map_add' F₁ F₂ := by
    ext s
    exact mul_add ((posRealVal q : ℂ) ^ s) (F₁ s) (F₂ s)
  map_smul' c F := by
    ext s
    exact mul_left_comm ((posRealVal q : ℂ) ^ s) c (F s)

theorem continuous_mulCpowLM (I : Set ℝ) (q : ℝ≥0ˣ) : Continuous (mulCpowLM I q) := by
  rw [continuous_linearMap_iff]
  intro a ha
  let rhs : AnalyticSchwartzStrip I →L[ℂ] 𝓢(ℝ, ℂ) :=
    (((Real.exp (a * posRealLog q) : ℝ) : ℂ) •
      SchwartzMap.smulLeftCLM ℂ
        (fun y : ℝ ↦ Complex.exp (((posRealLog q * y : ℝ) : ℂ) * Complex.I))).comp (sliceCLM I ha)
  have heq : ⇑((sliceLinearMap I ha).comp (mulCpowLM I q)) = ⇑rhs := by
    ext F y
    change ((mulCpow q F).sliceSchwartz ha : ℝ → ℂ) y = (rhs F : ℝ → ℂ) y
    rw [sliceSchwartz_mulCpow]
    rfl
  rw [heq]
  exact rhs.continuous

/-- Multiplication by `q^s` as a continuous linear automorphism of `AnalyticSchwartzStrip I`. -/
def mulCpowCLE (I : Set ℝ) (q : ℝ≥0ˣ) : AnalyticSchwartzStrip I ≃L[ℂ] AnalyticSchwartzStrip I where
  toLinearMap := mulCpowLM I q
  invFun := mulCpowLM I q⁻¹
  left_inv F := by
    ext s
    change (posRealVal q⁻¹ : ℂ) ^ s * ((posRealVal q : ℂ) ^ s * F s) = F s
    rw [← mul_assoc, ← Complex.mul_cpow_ofReal_nonneg
      (posRealVal_pos q⁻¹).le (posRealVal_pos q).le s, ← Complex.ofReal_mul, ← posRealVal_mul,
      inv_mul_cancel, posRealVal_one, Complex.ofReal_one, Complex.one_cpow, one_mul]
  right_inv F := by
    ext s
    change (posRealVal q : ℂ) ^ s * ((posRealVal q⁻¹ : ℂ) ^ s * F s) = F s
    rw [← mul_assoc, ← Complex.mul_cpow_ofReal_nonneg
      (posRealVal_pos q).le (posRealVal_pos q⁻¹).le s, ← Complex.ofReal_mul, ← posRealVal_mul,
      mul_inv_cancel, posRealVal_one, Complex.ofReal_one, Complex.one_cpow, one_mul]
  continuous_toFun := continuous_mulCpowLM I q
  continuous_invFun := continuous_mulCpowLM I q⁻¹

@[simp, grind =]
theorem mulCpowCLE_apply (I : Set ℝ) (q : ℝ≥0ˣ) (F : AnalyticSchwartzStrip I) (s : ℂ) :
    mulCpowCLE I q F s = (posRealVal q : ℂ) ^ s * F s := rfl

/-- Multiplication by `q^{-s}` is `mulCpowCLE I q⁻¹`, since `(q⁻¹)^s = q^{-s}`. -/
theorem mulCpowCLE_inv_apply (I : Set ℝ) (q : ℝ≥0ˣ) (F : AnalyticSchwartzStrip I) (s : ℂ) :
    mulCpowCLE I q⁻¹ F s = (posRealVal q : ℂ) ^ (-s) * F s := by
  rw [mulCpowCLE_apply, posRealVal_inv, Complex.ofReal_inv, Complex.cpow_neg,
    Complex.inv_cpow_eq_ite, ite_eq_right (by
      rw [Complex.arg_ofReal_of_nonneg (posRealVal_pos q).le]
      exact Real.pi_ne_zero.symm)]

/-- Vertical imaginary shift `(V_{x₀} F)(s) = F(s + i x₀)` on `AnalyticSchwartzStrip I`. -/
def shiftIm (x₀ : ℝ) (F : AnalyticSchwartzStrip I) : AnalyticSchwartzStrip I where
  toFun s := F (s + (x₀ : ℂ) * Complex.I)
  eq_zero_of_notMem s hs := by
    apply F.eq_zero_of_notMem
    simpa using hs
  differentiableOn := by
    have hmap : MapsTo (fun s : ℂ ↦ s + (x₀ : ℂ) * Complex.I)
        (verticalStripSet I) (verticalStripSet I) := fun s hs ↦ by simpa using hs
    exact F.differentiableOn.comp (differentiable_id.add (differentiable_const _)).differentiableOn
      hmap
  slice_mem a ha := by
    refine ⟨(F.sliceSchwartz ha).compSubConstCLM ℂ (-x₀), fun y ↦ ?_⟩
    simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, sliceSchwartz_apply]
    congr 1
    push_cast
    ring
  vertical_decay a₁ a₂ hsub := by
    obtain ⟨C, hC⟩ := F.vertical_decay a₁ a₂ hsub
    refine ⟨max C 0 * (2 * (1 + x₀ ^ 2)), fun σ hσ y ↦ ?_⟩
    have hre : (σ : ℂ) + (y : ℂ) * Complex.I + (x₀ : ℂ) * Complex.I =
        (σ : ℂ) + ((y + x₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hre]
    have h1 := (hC σ hσ (y + x₀)).trans
      (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
    have hquad : 1 + y ^ 2 ≤ 2 * (1 + x₀ ^ 2) * (1 + (y + x₀) ^ 2) := by
      have hsq : y ^ 2 ≤ 2 * (y + x₀) ^ 2 + 2 * x₀ ^ 2 := by
        nlinarith [sq_nonneg (y + 2 * x₀)]
      nlinarith [sq_nonneg x₀, sq_nonneg (y + x₀)]
    have hden1 : 0 < 1 + y ^ 2 := by positivity
    have hden2 : 0 < 1 + (y + x₀) ^ 2 := by positivity
    have hinv : (1 + (y + x₀) ^ 2)⁻¹ ≤ 2 * (1 + x₀ ^ 2) * (1 + y ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hden1, inv_mul_eq_div, div_le_iff₀ hden2]
      linarith
    calc ‖F ((σ : ℂ) + ((y + x₀ : ℝ) : ℂ) * Complex.I)‖
        ≤ max C 0 / (1 + (y + x₀) ^ 2) := h1
      _ = max C 0 * (1 + (y + x₀) ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ max C 0 * (2 * (1 + x₀ ^ 2) * (1 + y ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (le_max_right C 0)
      _ = max C 0 * (2 * (1 + x₀ ^ 2)) / (1 + y ^ 2) := by rw [← mul_assoc, div_eq_mul_inv]

@[simp, grind =]
theorem shiftIm_apply (x₀ : ℝ) (F : AnalyticSchwartzStrip I) (s : ℂ) :
    shiftIm x₀ F s = F (s + (x₀ : ℂ) * Complex.I) := rfl

@[simp, grind =]
theorem sliceSchwartz_shiftIm (x₀ : ℝ) (F : AnalyticSchwartzStrip I) {a : ℝ} (ha : a ∈ I) :
    (shiftIm x₀ F).sliceSchwartz ha = (F.sliceSchwartz ha).compSubConstCLM ℂ (-x₀) := by
  ext y
  simp only [sliceSchwartz_apply, shiftIm_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  congr 1
  push_cast
  ring

/-- Vertical imaginary shift as a `ℂ`-linear map on `AnalyticSchwartzStrip I`. -/
def shiftImLM (I : Set ℝ) (x₀ : ℝ) :
    AnalyticSchwartzStrip I →ₗ[ℂ] AnalyticSchwartzStrip I where
  toFun := shiftIm x₀
  map_add' _ _ := by ext s; rfl
  map_smul' _ _ := by ext s; rfl

theorem continuous_shiftImLM (I : Set ℝ) (x₀ : ℝ) : Continuous (shiftImLM I x₀) := by
  rw [continuous_linearMap_iff]
  intro a ha
  let rhs : AnalyticSchwartzStrip I →L[ℂ] 𝓢(ℝ, ℂ) :=
    (SchwartzMap.compSubConstCLM ℂ (-x₀)).comp (sliceCLM I ha)
  have heq : ⇑((sliceLinearMap I ha).comp (shiftImLM I x₀)) = ⇑rhs := by
    ext F y
    change ((shiftIm x₀ F).sliceSchwartz ha : ℝ → ℂ) y = (rhs F : ℝ → ℂ) y
    rw [sliceSchwartz_shiftIm]
    rfl
  rw [heq]
  exact rhs.continuous

/-- Imaginary vertical shift `F ↦ (s ↦ F(s + i x₀))` as a continuous linear automorphism of
`AnalyticSchwartzStrip I` (the rightmost vertical isomorphism in diagram (4.4.1.3)). -/
def shiftImCLE (I : Set ℝ) (x₀ : ℝ) : AnalyticSchwartzStrip I ≃L[ℂ] AnalyticSchwartzStrip I where
  toLinearMap := shiftImLM I x₀
  invFun := shiftImLM I (-x₀)
  left_inv F := by
    ext s
    change F ((s + ((-x₀ : ℝ) : ℂ) * Complex.I) + (x₀ : ℂ) * Complex.I) = F s
    congr 1; push_cast; ring
  right_inv F := by
    ext s
    change F ((s + (x₀ : ℂ) * Complex.I) + ((-x₀ : ℝ) : ℂ) * Complex.I) = F s
    congr 1; push_cast; ring
  continuous_toFun := continuous_shiftImLM I x₀
  continuous_invFun := continuous_shiftImLM I (-x₀)

@[simp, grind =]
theorem shiftImCLE_apply (I : Set ℝ) (x₀ : ℝ) (F : AnalyticSchwartzStrip I) (s : ℂ) :
    shiftImCLE I x₀ F s = F (s + (x₀ : ℂ) * Complex.I) := rfl

@[simp, grind =]
theorem shiftImCLE_symm (I : Set ℝ) (x₀ : ℝ) :
    (shiftImCLE I x₀).symm = shiftImCLE I (-x₀) := by
  ext F s
  rfl

end AnalyticSchwartzStrip

end MeasureTheory
