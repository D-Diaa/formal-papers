/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Pontryagin Dual of the Additive Reals

This module classifies the Pontryagin dual `PontryaginDual (Multiplicative ℝ)` of the additive
group of real numbers under the $2\pi$ Fourier normalization $t \mapsto e^{2\pi i s t}$, constructs
the canonical topological group isomorphisms
`Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ)` and
`ℝ ≃ₜ+ Additive (PontryaginDual (Multiplicative ℝ))`, computes derivatives of Fourier characters
at arbitrary points and at `0`, establishes continuous parametric frequency extraction from jointly
continuous character families, and builds the post-composition homeomorphism on spaces of
continuous homomorphisms `(H →ₜ* Multiplicative ℝ) ≃ₜ (H →ₜ* PontryaginDual (Multiplicative ℝ))`.

## Main declarations

* `PontryaginDual.realFourierChar`: the Fourier character $t \mapsto e^{2\pi i s t}$ on
  `Multiplicative ℝ`, defined via `PontryaginDual.realExpChar`.
* `PontryaginDual.realFourierChar_injective`: injectivity of `s ↦ realFourierChar s`.
* `PontryaginDual.existsUnique_realFourierChar_eq`: every continuous character of
  `Multiplicative ℝ` is uniquely of the form `realFourierChar s`.
* `PontryaginDual.realFourierMulEquiv`, `PontryaginDual.realAddEquiv`: the canonical topological
  group isomorphisms `Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ)` and
  `ℝ ≃ₜ+ Additive (PontryaginDual (Multiplicative ℝ))`.
* `PontryaginDual.hasDerivAt_realFourierChar`, `PontryaginDual.hasDerivAt_realFourierChar_zero`,
  `PontryaginDual.deriv_realFourierChar_zero`: derivative formulas for Fourier characters.
* `PontryaginDual.continuous_realAddEquiv_symm_of_continuous_uncurry`: continuous extraction of the
  frequency parameter from a jointly continuous family of characters.
* `PontryaginDual.homRealEquiv`, `PontryaginDual.homRealHomeomorph`: post-composition equivalence
  and homeomorphism `(H →ₜ* Multiplicative ℝ) ≃ₜ (H →ₜ* PontryaginDual (Multiplicative ℝ))`.
* `PontryaginDual.realAddEquiv_symm_one`, `PontryaginDual.realFourierChar_one_apply_half`,
  `PontryaginDual.nontrivial_pontryaginDual_multiplicativeReal`: concrete witnesses.

## Source correspondence

Self-contained reusable harmonic-analysis infrastructure supporting the identification
$\widehat{\mathbb{R}} \cong \mathbb{R}$ and the continuous homomorphism correspondence
$\mathrm{Hom}_{\mathrm{cont}}(H, \mathbb{R}) \cong
\mathrm{Hom}_{\mathrm{cont}}(H, \widehat{\mathbb{R}})$.
-/

public section
noncomputable section

open Complex Filter Real Set Topology

namespace PontryaginDual

section FourierCharacter

/-- The Fourier character `x ↦ exp (2πi s · toAdd x)` on `Multiplicative ℝ`. -/
def realFourierChar (s : ℝ) : PontryaginDual (Multiplicative ℝ) :=
  realExpChar (2 * π * s)

/-- Definitional unfolding of `realFourierChar`. -/
theorem realFourierChar_def (s : ℝ) :
    realFourierChar s = realExpChar (2 * π * s) := by
  rfl

/-- Evaluation formula for `realFourierChar`. -/
@[simp, grind =]
theorem realFourierChar_apply (s : ℝ) (x : Multiplicative ℝ) :
    realFourierChar s x = Circle.exp (2 * π * s * Multiplicative.toAdd x) :=
  realExpChar_apply (2 * π * s) x

/-- The Fourier character at frequency `0` is the trivial character `1`. -/
@[simp]
theorem realFourierChar_zero : realFourierChar 0 = 1 := by
  ext x
  simp

/-- Addition of frequencies corresponds to pointwise multiplication of Fourier characters. -/
@[simp]
theorem realFourierChar_add (s₁ s₂ : ℝ) :
    realFourierChar (s₁ + s₂) = realFourierChar s₁ * realFourierChar s₂ := by
  refine PontryaginDual.ext fun x ↦ ?_
  simp only [realFourierChar_apply, mul_apply, ← Circle.exp_add]
  exact congrArg Circle.exp (by ring)

/-- Negation of frequencies corresponds to inversion of Fourier characters. -/
@[simp]
theorem realFourierChar_neg (s : ℝ) :
    realFourierChar (-s) = (realFourierChar s)⁻¹ := by
  refine PontryaginDual.ext fun x ↦ ?_
  simp only [realFourierChar_apply, inv_apply, ← Circle.exp_neg]
  exact congrArg Circle.exp (by ring)

/-- Distinct real frequencies produce distinct characters of `Multiplicative ℝ`. -/
theorem realFourierChar_injective : Function.Injective realFourierChar := by
  intro s₁ s₂ h
  by_contra hne
  have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
  have hx := DFunLike.congr_fun h (Multiplicative.ofAdd (1 / (2 * (s₁ - s₂))))
  simp only [realFourierChar_apply, toAdd_ofAdd] at hx
  have hdiff : Circle.exp (2 * π * s₁ * (1 / (2 * (s₁ - s₂))) -
      2 * π * s₂ * (1 / (2 * (s₁ - s₂)))) = 1 := by
    rw [Circle.exp_sub, hx, div_self']
  have harg : 2 * π * s₁ * (1 / (2 * (s₁ - s₂))) -
      2 * π * s₂ * (1 / (2 * (s₁ - s₂))) = π := by
    field_simp [hsub]
  rw [harg] at hdiff
  exact Circle.exp_pi_ne_one hdiff

end FourierCharacter

section Classification

/-- Every continuous character `χ : PontryaginDual (Multiplicative ℝ)` is uniquely of the form
`realFourierChar s` for a real frequency `s : ℝ`. -/
theorem existsUnique_realFourierChar_eq (χ : PontryaginDual (Multiplicative ℝ)) :
    ∃! s : ℝ, realFourierChar s = χ := by
  let f : C(ℝ, Circle) :=
    ⟨fun t ↦ χ (Multiplicative.ofAdd t), (map_continuous χ).comp continuous_ofAdd⟩
  have hf0 : Circle.exp 0 = f 0 := by
    change Circle.exp 0 = χ (Multiplicative.ofAdd 0)
    rw [Circle.exp_zero, ofAdd_zero, _root_.map_one]
  obtain ⟨F, ⟨hF0, hFlift⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 hf0
  have hFexp : ∀ t : ℝ, Circle.exp (F t) = χ (Multiplicative.ofAdd t) := fun t ↦
    congrFun hFlift t
  have hFadd : ∀ t u : ℝ, F (t + u) = F t + F u := by
    intro t u
    let g : ℝ → ℝ := fun x ↦ F (x + u) - F x - F u
    have hg_cont : Continuous g :=
      ((F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous).sub
        continuous_const
    have hg_exp : ∀ x : ℝ, Circle.exp (g x) = 1 := by
      intro x
      dsimp only [g]
      rw [Circle.exp_sub, Circle.exp_sub, hFexp, hFexp, hFexp, ofAdd_add, _root_.map_mul,
        mul_div_cancel_left, div_self']
    have hg_const : g t = g 0 :=
      Circle.isCoveringMap_exp.const_of_comp hg_cont
        (fun a a' ↦ by rw [hg_exp a, hg_exp a']) t 0
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [zero_add, hF0]
      ring
    dsimp only [g] at hg_const
    linarith [hg_const.trans hg0]
  let Fhom : ℝ →+ ℝ := AddMonoidHom.mk' F hFadd
  have hFlin : ∀ t : ℝ, F t = t * F 1 := by
    intro t
    have h1 := map_real_smul Fhom F.continuous t (1 : ℝ)
    simpa [Fhom, smul_eq_mul] using h1
  have hchar : realFourierChar (F 1 / (2 * π)) = χ := by
    refine PontryaginDual.ext fun x ↦ ?_
    rw [realFourierChar_apply]
    have hcoef : 2 * π * (F 1 / (2 * π)) * Multiplicative.toAdd x = F (Multiplicative.toAdd x) := by
      rw [hFlin (Multiplicative.toAdd x)]
      field_simp [pi_ne_zero]
    rw [hcoef, hFexp, ofAdd_toAdd]
  refine ⟨F 1 / (2 * π), hchar, fun s hs ↦ realFourierChar_injective (hs.trans hchar.symm)⟩

/-- Auxiliary lemma: `‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)|` for all real `θ`. -/
private theorem norm_circleExp_sub_one_eq (θ : ℝ) :
    ‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rwa [h2] at h
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    rw [hcos, hsin, mul_pow, sq_abs]
    nlinarith
  have hnonneg₁ : 0 ≤ ‖(Circle.exp θ : ℂ) - 1‖ := norm_nonneg _
  have hnonneg₂ : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

/-- Continuity of `realFourierChar : ℝ → PontryaginDual (Multiplicative ℝ)` for the compact-open
topology. -/
private theorem continuous_realFourierChar : Continuous realFourierChar := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry realFourierChar ?_
  exact Circle.exp.continuous.comp
    ((continuous_const.mul continuous_fst).mul (continuous_toAdd.comp continuous_snd))

/-- Auxiliary lemma: if `realFourierChar s` lies in `compactBall 1 (ofAdd '' Icc 0 1) η` with
`η := min √2 (4 * δ)`, then `|s| < δ`. -/
private theorem abs_lt_of_realFourierChar_mem_compactBall {s δ : ℝ}
    (hmem : realFourierChar s ∈
      compactBall (1 : PontryaginDual (Multiplicative ℝ))
        (Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1) (min (Real.sqrt 2) (4 * δ))) :
    |s| < δ := by
  have hs_half : |s| < 1 / 2 := by
    by_contra hge
    push Not at hge
    have hs_pos : 0 < |s| := lt_of_lt_of_le (by norm_num) hge
    let t : ℝ := 1 / (2 * |s|)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      dsimp only [t]
      rw [div_le_one (by positivity)]
      linarith
    have hball := hmem (Multiplicative.ofAdd t) (Set.mem_image_of_mem _ ht_mem)
    simp only [realFourierChar_apply, toAdd_ofAdd, one_apply, Circle.coe_one] at hball
    rw [norm_circleExp_sub_one_eq] at hball
    have hhalf_arg : 2 * π * s * t / 2 = if 0 ≤ s then π / 2 else -(π / 2) := by
      dsimp only [t]
      split_ifs with hs0
      · rw [abs_of_nonneg hs0]
        field_simp [hs0, (abs_pos.mp hs_pos)]
      · rw [abs_of_neg (not_le.mp hs0)]
        field_simp [(abs_pos.mp hs_pos)]
    have hsin : |Real.sin (2 * π * s * t / 2)| = 1 := by
      rw [hhalf_arg]
      split_ifs <;> simp
    rw [hsin, mul_one] at hball
    have hlt_sqrt : (2 : ℝ) < Real.sqrt 2 := lt_of_lt_of_le hball (min_le_left _ _)
    have hsqrt_le : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have h1 := hmem (Multiplicative.ofAdd (1 : ℝ))
    (Set.mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
  simp only [realFourierChar_apply, toAdd_ofAdd, mul_one, one_apply, Circle.coe_one] at h1
  rw [norm_circleExp_sub_one_eq] at h1
  have harg : 2 * π * s / 2 = π * s := by ring
  rw [harg] at h1
  have habs_le : |π * s| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_pos]
  have hjordan : 2 / π * |π * s| ≤ |Real.sin (π * s)| :=
    Real.mul_abs_le_abs_sin habs_le
  have hlhs : 2 * (2 / π * |π * s|) = 4 * |s| := by
    rw [abs_mul, abs_of_pos pi_pos]
    field_simp [pi_ne_zero]
    ring
  have hbound : 4 * |s| ≤ 2 * |Real.sin (π * s)| := by
    linarith [hjordan, hlhs]
  have hlt4 : 4 * |s| < 4 * δ := lt_of_le_of_lt hbound (lt_of_lt_of_le h1 (min_le_right _ _))
  linarith

/-- Underlying multiplicative group isomorphism
`Multiplicative ℝ ≃* PontryaginDual (Multiplicative ℝ)`. -/
private def realMulEquivAlg : Multiplicative ℝ ≃* PontryaginDual (Multiplicative ℝ) :=
  MulEquiv.ofBijective
    ({ toFun := fun x ↦ realFourierChar (Multiplicative.toAdd x)
       map_one' := by simp
       map_mul' := fun x y ↦ by simp } :
      Multiplicative ℝ →* PontryaginDual (Multiplicative ℝ))
    ⟨fun x y h ↦ Multiplicative.toAdd.injective (realFourierChar_injective h),
      fun χ ↦ by
        obtain ⟨s, hs, _⟩ := existsUnique_realFourierChar_eq χ
        exact ⟨Multiplicative.ofAdd s, by simpa using hs⟩⟩

/-- Auxiliary continuity of `realMulEquivAlg.symm` for the compact-open topology. -/
private theorem continuous_realMulEquivAlg_symm : Continuous realMulEquivAlg.symm := by
  refine continuous_of_continuousAt_one realMulEquivAlg.symm ?_
  rw [ContinuousAt, _root_.map_one]
  change Tendsto (fun χ ↦ Multiplicative.toAdd (realMulEquivAlg.symm χ))
    (𝓝 (1 : PontryaginDual (Multiplicative ℝ))) (𝓝 (0 : ℝ))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image continuous_ofAdd
  let η : ℝ := min (Real.sqrt 2) (4 * δ)
  have hη : 0 < η := lt_min (Real.sqrt_pos.mpr two_pos) (by positivity)
  have hball_nhds : compactBall (1 : PontryaginDual (Multiplicative ℝ)) K η ∈
      𝓝 (1 : PontryaginDual (Multiplicative ℝ)) :=
    (isOpen_compactBall 1 hK η).mem_nhds (self_mem_compactBall 1 K hη)
  refine Filter.mem_of_superset hball_nhds ?_
  intro χ hχ
  have hspec : realFourierChar (Multiplicative.toAdd (realMulEquivAlg.symm χ)) = χ :=
    realMulEquivAlg.apply_symm_apply χ
  have hlt : |Multiplicative.toAdd (realMulEquivAlg.symm χ)| < δ :=
    abs_lt_of_realFourierChar_mem_compactBall (hspec.symm ▸ hχ)
  change dist (Multiplicative.toAdd (realMulEquivAlg.symm χ)) (0 : ℝ) < δ
  rwa [Real.dist_eq, sub_zero]

/-- The canonical topological group isomorphism
`Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ)` sending `ofAdd s` to
`realFourierChar s`. -/
def realFourierMulEquiv : Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ) where
  toFun x := realFourierChar (Multiplicative.toAdd x)
  invFun χ := realMulEquivAlg.symm χ
  left_inv x := realMulEquivAlg.symm_apply_apply x
  right_inv χ := realMulEquivAlg.apply_symm_apply χ
  map_mul' x y := by simp
  continuous_toFun := continuous_realFourierChar.comp continuous_toAdd
  continuous_invFun := continuous_realMulEquivAlg_symm

/-- Evaluation formula for `realFourierMulEquiv`. -/
@[simp, grind =]
theorem realFourierMulEquiv_apply (x : Multiplicative ℝ) :
    realFourierMulEquiv x = realFourierChar (Multiplicative.toAdd x) := by
  rfl

/-- Applying `realFourierChar` to the inverse image under `realFourierMulEquiv` recovers the
character. -/
@[simp]
theorem realFourierChar_realFourierMulEquiv_symm (χ : PontryaginDual (Multiplicative ℝ)) :
    realFourierChar (Multiplicative.toAdd (realFourierMulEquiv.symm χ)) = χ :=
  realFourierMulEquiv.apply_symm_apply χ

/-- The additive topological group isomorphism
`ℝ ≃ₜ+ Additive (PontryaginDual (Multiplicative ℝ))` sending `s` to
`Additive.ofMul (realFourierChar s)`. -/
def realAddEquiv : ℝ ≃ₜ+ Additive (PontryaginDual (Multiplicative ℝ)) where
  toFun s := Additive.ofMul (realFourierChar s)
  invFun χ := Multiplicative.toAdd (realFourierMulEquiv.symm (Additive.toMul χ))
  left_inv s := by
    have h : realFourierMulEquiv.symm (realFourierMulEquiv (Multiplicative.ofAdd s)) =
        Multiplicative.ofAdd s := realFourierMulEquiv.symm_apply_apply _
    simpa [realFourierMulEquiv_apply] using congrArg Multiplicative.toAdd h
  right_inv χ := by
    apply Additive.toMul.injective
    simp
  map_add' s₁ s₂ := by
    apply Additive.toMul.injective
    simp
  continuous_toFun := continuous_ofMul.comp continuous_realFourierChar
  continuous_invFun :=
    continuous_toAdd.comp (realFourierMulEquiv.symm.continuous.comp continuous_toMul)

/-- Evaluation formula for `realAddEquiv`. -/
@[simp, grind =]
theorem realAddEquiv_apply (s : ℝ) :
    realAddEquiv s = Additive.ofMul (realFourierChar s) := by
  rfl

/-- Applying `realFourierChar` to `realAddEquiv.symm (Additive.ofMul χ)` recovers `χ`. -/
@[simp]
theorem realFourierChar_realAddEquiv_symm (χ : PontryaginDual (Multiplicative ℝ)) :
    realFourierChar (realAddEquiv.symm (Additive.ofMul χ)) = χ :=
  realFourierChar_realFourierMulEquiv_symm χ

end Classification

section DerivativesAndParameters

/-- Derivative of `t ↦ (realFourierChar s (Multiplicative.ofAdd t) : ℂ)` at any `t₀ : ℝ`. -/
theorem hasDerivAt_realFourierChar (s t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (realFourierChar s (Multiplicative.ofAdd t) : ℂ))
      (2 * π * s * I * (realFourierChar s (Multiplicative.ofAdd t₀) : ℂ)) t₀ := by
  have hfun : (fun t : ℝ ↦ (realFourierChar s (Multiplicative.ofAdd t) : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((2 * (π : ℂ) * (s : ℂ) * I) * (t : ℂ)) := by
    ext t
    simp only [realFourierChar_apply, toAdd_ofAdd, Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [hfun]
  have hcx : HasDerivAt (fun z : ℂ ↦ Complex.exp ((2 * (π : ℂ) * (s : ℂ) * I) * z))
      (Complex.exp ((2 * (π : ℂ) * (s : ℂ) * I) * (t₀ : ℂ)) * (2 * (π : ℂ) * (s : ℂ) * I))
      (t₀ : ℂ) := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (2 * (π : ℂ) * (s : ℂ) * I) * z)
        (2 * (π : ℂ) * (s : ℂ) * I) (t₀ : ℂ) := by
      simpa using (hasDerivAt_id (t₀ : ℂ)).const_mul (2 * (π : ℂ) * (s : ℂ) * I)
    exact (Complex.hasDerivAt_exp _).comp (t₀ : ℂ) hlin
  have hreal := hcx.comp_ofReal
  have hderiv : Complex.exp ((2 * (π : ℂ) * (s : ℂ) * I) * (t₀ : ℂ)) *
      (2 * (π : ℂ) * (s : ℂ) * I) =
      2 * (π : ℂ) * (s : ℂ) * I * (realFourierChar s (Multiplicative.ofAdd t₀) : ℂ) := by
    rw [mul_comm, ← congrFun hfun t₀]
  rwa [hderiv] at hreal

/-- Derivative of `t ↦ (realFourierChar s (Multiplicative.ofAdd t) : ℂ)` at `t = 0`. -/
theorem hasDerivAt_realFourierChar_zero (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (realFourierChar s (Multiplicative.ofAdd t) : ℂ))
      (2 * π * s * I) 0 := by
  simpa using hasDerivAt_realFourierChar s 0

/-- The derivative at `0` of `t ↦ (realFourierChar s (Multiplicative.ofAdd t) : ℂ)` equals
`2 * π * s * I`. -/
theorem deriv_realFourierChar_zero (s : ℝ) :
    deriv (fun t : ℝ ↦ (realFourierChar s (Multiplicative.ofAdd t) : ℂ)) 0 =
      2 * π * s * I :=
  (hasDerivAt_realFourierChar_zero s).deriv

/-- Continuous parametric frequency extraction: if `Φ : α → PontryaginDual (Multiplicative ℝ)`
is jointly continuous on `α × Multiplicative ℝ`, then the frequency map
`a ↦ realAddEquiv.symm (Additive.ofMul (Φ a))` is continuous. -/
theorem continuous_realAddEquiv_symm_of_continuous_uncurry {α : Type*} [TopologicalSpace α]
    (Φ : α → PontryaginDual (Multiplicative ℝ))
    (hΦ : Continuous (fun p : α × Multiplicative ℝ ↦ Φ p.1 p.2)) :
    Continuous (fun a ↦ realAddEquiv.symm (Additive.ofMul (Φ a))) := by
  have hcontΦ : Continuous Φ :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry Φ hΦ
  exact realAddEquiv.symm.continuous.comp (continuous_ofMul.comp hcontΦ)

end DerivativesAndParameters

section HomEquivalence

variable (H : Type*) [Monoid H] [TopologicalSpace H]

/-- Underlying continuous monoid homomorphism of `realFourierMulEquiv`. -/
private def realMulEquivHom : Multiplicative ℝ →ₜ* PontryaginDual (Multiplicative ℝ) where
  toFun := realFourierMulEquiv
  map_one' := _root_.map_one realFourierMulEquiv
  map_mul' := _root_.map_mul realFourierMulEquiv
  continuous_toFun := realFourierMulEquiv.continuous

/-- Underlying continuous monoid homomorphism of `realFourierMulEquiv.symm`. -/
private def realMulEquivSymmHom : PontryaginDual (Multiplicative ℝ) →ₜ* Multiplicative ℝ where
  toFun := realFourierMulEquiv.symm
  map_one' := _root_.map_one realFourierMulEquiv.symm
  map_mul' := _root_.map_mul realFourierMulEquiv.symm
  continuous_toFun := realFourierMulEquiv.symm.continuous

/-- Post-composition equivalence
`(H →ₜ* Multiplicative ℝ) ≃ (H →ₜ* PontryaginDual (Multiplicative ℝ))`
induced by `realFourierMulEquiv`. -/
def homRealEquiv :
    (H →ₜ* Multiplicative ℝ) ≃ (H →ₜ* PontryaginDual (Multiplicative ℝ)) where
  toFun f := realMulEquivHom.comp f
  invFun g := realMulEquivSymmHom.comp g
  left_inv f := ContinuousMonoidHom.ext fun h ↦ realFourierMulEquiv.symm_apply_apply (f h)
  right_inv g := ContinuousMonoidHom.ext fun h ↦ realFourierMulEquiv.apply_symm_apply (g h)

/-- Evaluation formula for `homRealEquiv`. -/
@[simp, grind =]
theorem homRealEquiv_apply (f : H →ₜ* Multiplicative ℝ) (h : H) :
    homRealEquiv H f h = realFourierMulEquiv (f h) := by
  rfl

/-- Evaluation formula for `(homRealEquiv H).symm`. -/
@[simp, grind =]
theorem homRealEquiv_symm_apply (g : H →ₜ* PontryaginDual (Multiplicative ℝ)) (h : H) :
    (homRealEquiv H).symm g h = realFourierMulEquiv.symm (g h) := by
  rfl

/-- Post-composition homeomorphism
`(H →ₜ* Multiplicative ℝ) ≃ₜ (H →ₜ* PontryaginDual (Multiplicative ℝ))` for the compact-open
topologies. -/
def homRealHomeomorph :
    (H →ₜ* Multiplicative ℝ) ≃ₜ (H →ₜ* PontryaginDual (Multiplicative ℝ)) where
  toEquiv := homRealEquiv H
  continuous_toFun := realMulEquivHom.continuous_comp_right
  continuous_invFun := realMulEquivSymmHom.continuous_comp_right

/-- Coercion of `homRealHomeomorph` agrees with `homRealEquiv`. -/
@[simp, grind =]
theorem homRealHomeomorph_apply (f : H →ₜ* Multiplicative ℝ) :
    homRealHomeomorph H f = homRealEquiv H f := by
  rfl

/-- Coercion of `(homRealHomeomorph H).symm` agrees with `(homRealEquiv H).symm`. -/
@[simp, grind =]
theorem homRealHomeomorph_symm_apply (g : H →ₜ* PontryaginDual (Multiplicative ℝ)) :
    (homRealHomeomorph H).symm g = (homRealEquiv H).symm g := by
  rfl

end HomEquivalence

section Witnesses

/-- The trivial character `1` corresponds to frequency `0` under `realAddEquiv.symm`. -/
theorem realAddEquiv_symm_one :
    realAddEquiv.symm (Additive.ofMul (1 : PontryaginDual (Multiplicative ℝ))) = 0 := by
  rw [← realFourierChar_zero, ← realAddEquiv_apply, realAddEquiv.symm_apply_apply]

/-- Concrete evaluation witness: `realFourierChar 1 (ofAdd (1 / 2))` equals `-1` in `ℂ`. -/
theorem realFourierChar_one_apply_half :
    (realFourierChar 1 (Multiplicative.ofAdd (1 / 2 : ℝ)) : ℂ) = -1 := by
  simp only [realFourierChar_apply, toAdd_ofAdd, Circle.coe_exp]
  have hmul : (2 * π * 1 * (1 / 2 : ℝ) : ℝ) = π := by ring
  rw [hmul]
  exact Complex.exp_pi_mul_I

/-- `PontryaginDual (Multiplicative ℝ)` is nontrivial, witnessed by `realFourierChar 1 ≠ 1`. -/
theorem nontrivial_pontryaginDual_multiplicativeReal :
    Nontrivial (PontryaginDual (Multiplicative ℝ)) := by
  refine ⟨⟨realFourierChar 1, 1, ?_⟩⟩
  intro h
  have hval := DFunLike.congr_fun h (Multiplicative.ofAdd (1 / 2 : ℝ))
  have hcoe : (realFourierChar 1 (Multiplicative.ofAdd (1 / 2 : ℝ)) : ℂ) = 1 := by
    simpa using congrArg Subtype.val hval
  rw [realFourierChar_one_apply_half] at hcoe
  norm_num at hcoe

end Witnesses

end PontryaginDual
