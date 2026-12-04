/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.SobolevSpace
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fourier–Mellin Transform on $\mathbb{R}_{>0}$-Modulated LCA Groups

This module defines the Fourier–Mellin transform $M_I(f)(z, \omega)$ on an
$\mathbb{R}_{>0}$-modulated locally compact abelian group $G$ and develops its disintegration,
elementary-tensor factorization, strip holomorphy on Hardy–Sobolev spaces $W_I^{s,2}(G)$, and
Haar normalization scaling.

## Main declarations

* `HarmonicAnalysis.ModulatedGroup.characterSlice`,
  `HarmonicAnalysis.ModulatedGroup.characterSlicePos`: fiber-averaged character slices and weighted
  $L^1$ bounds (`integrable_exp_smul_characterSlice`,
  `integral_norm_exp_smul_characterSlice_le`).
* `HarmonicAnalysis.ModulatedGroup.mellinTransform`: the Fourier–Mellin transform $M_I$, with
  Fubini disintegration (`mellinTransform_eq_integral_characterSlice`,
  `mellinTransform_eq_mellin_characterSlicePos`) and tensor factorization
  (`mellinTransform_tensor`).
* `HarmonicAnalysis.ModulatedGroup.integrable_mellinIntegrand_of_hardySobolev`,
  `HarmonicAnalysis.ModulatedGroup.exists_norm_mellinTransform_le_of_hardySobolev`,
  `HarmonicAnalysis.ModulatedGroup.hasDerivAt_mellinTransform`,
  `HarmonicAnalysis.ModulatedGroup.iteratedDeriv_mellinTransform_of_hardySobolev`,
  `HarmonicAnalysis.ModulatedGroup.differentiableOn_mellinTransform_of_hardySobolev`,
  `HarmonicAnalysis.ModulatedGroup.analyticOnNhd_mellinTransform_of_hardySobolev`:
  Hardy–Sobolev strip integrability, closed sub-strip bounds, and analyticity on $C_I$.
* `HarmonicAnalysis.ModulatedGroup.mellinTransformWith`,
  `HarmonicAnalysis.ModulatedGroup.mellinTransformWith_canonicalHaar`,
  `HarmonicAnalysis.ModulatedGroup.mellinTransformWith_smul`,
  `HarmonicAnalysis.ModulatedGroup.mellinTransformWith_haar_eq_haarScalarFactor`:
  Haar measure normalization scaling.
* `HarmonicAnalysis.ModulatedGroup.mellinTransform_gaussianFn_zero_one`,
  `HarmonicAnalysis.ModulatedGroup.mellinTransform_gaussianWitness_zero_one_ne_zero`:
  non-vacuity computation on the Gaussian-in-`log` witness.

## Source correspondence

Corresponds to the Fourier–Mellin transform $M_I$, its fiber disintegration and tensor
factorization, open-strip holomorphy on $C_I$, and the Haar-normalization scaling in
Remark 9.2.0.1 of Chapter 9 (Sections 9.1–9.2).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HarmonicAnalysis

namespace ModulatedGroup

section Helpers

private lemma ofReal_exp_cpow (u : ℝ) (z : ℂ) :
    ((Real.exp u : ℂ) ^ z) = Complex.exp (z * (u : ℂ)) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg), mul_comm]

private lemma real_smul_ofReal_exp_cpow_sub_one (u : ℝ) (z w : ℂ) :
    Real.exp u • ((Real.exp u : ℂ) ^ (z - 1) • w) = Complex.exp (z * (u : ℂ)) * w := by
  have hexp0 : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc]
  conv_lhs => lhs; lhs; rw [← Complex.cpow_one (Real.exp u : ℂ)]
  rw [← Complex.cpow_add _ _ hexp0, add_sub_cancel, ofReal_exp_cpow]

private lemma quasiMeasurePreserving_log_Ioi :
    QuasiMeasurePreserving Real.log (volume.restrict (Ioi (0 : ℝ))) (volume : Measure ℝ) := by
  refine ⟨Real.measurable_log.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply (Real.measurable_log hs)]
  have himg : Real.log ⁻¹' s ∩ Ioi (0 : ℝ) = Real.exp '' s := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_image]
    exact ⟨fun ⟨hm, hp⟩ ↦ ⟨Real.log t, hm, Real.exp_log hp⟩,
      fun ⟨u, hm, hu⟩ ↦ hu ▸ ⟨by simpa [Real.log_exp] using hm, Real.exp_pos u⟩⟩
  rw [himg]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := (volume : Measure ℝ))
    Real.differentiable_exp.differentiableOn hs0

private lemma integrable_exp_neg_abs_mul_pow_mul_one_add_sq {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-2 * δ * |x|) * x ^ (2 * n) * (1 + x ^ 2) ^ (-s / 2))
      (volume : Measure ℝ) := by
  let k : ℕ := Nat.ceil (max (-s / 2) 0)
  let m : ℕ := n + k
  let C : ℝ := (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp δ
  have hcont : Continuous (fun x : ℝ ↦
      Real.exp (-2 * δ * |x|) * x ^ (2 * n) * (1 + x ^ 2) ^ (-s / 2)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (continuous_id.pow (2 * n))).mul
      ((continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x))))
  refine ((TauCeti.integrable_exp_neg_mul_abs hδ).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity)]
  have h1x_ge : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hpow_le : x ^ (2 * n) * (1 + x ^ 2) ^ (-s / 2) ≤ (1 + |x|) ^ (2 * m) := by
    have h1 : x ^ (2 * n) ≤ (1 + x ^ 2) ^ n := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg x) (le_add_of_nonneg_left zero_le_one) n
    have h2 : (1 + x ^ 2) ^ (-s / 2) ≤ (1 + x ^ 2) ^ k := by
      rw [← Real.rpow_natCast (1 + x ^ 2) k]
      exact Real.rpow_le_rpow_of_exponent_le h1x_ge
        ((le_max_left (-s / 2) 0).trans (Nat.le_ceil _))
    have h3 : (1 + x ^ 2) ^ m ≤ (1 + |x|) ^ (2 * m) := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have h2abs : 0 ≤ 2 * |x| := by positivity
      nlinarith [sq_abs x]
    calc x ^ (2 * n) * (1 + x ^ 2) ^ (-s / 2)
        ≤ (1 + x ^ 2) ^ n * (1 + x ^ 2) ^ k := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 + x ^ 2) ^ m := (pow_add (1 + x ^ 2) n k).symm
      _ ≤ (1 + |x|) ^ (2 * m) := h3
  have hexp_bound : Real.exp (-δ * |x|) * (1 + |x|) ^ (2 * m) ≤ C := by
    have hmpos : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac' : δ ^ (2 * m) * (1 + |x|) ^ (2 * m) ≤
        (Nat.factorial (2 * m) : ℝ) * Real.exp (δ * (1 + |x|)) := by
      rw [← mul_pow]
      exact ((div_le_iff₀ hmpos).mp
        (Real.pow_div_factorial_le_exp (δ * (1 + |x|)) (by positivity) (2 * m))).trans_eq
        (mul_comm _ _)
    have h1x : (1 + |x|) ^ (2 * m) ≤
        (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp (δ * (1 + |x|)) := by
      calc (1 + |x|) ^ (2 * m) = (δ⁻¹) ^ (2 * m) * (δ ^ (2 * m) * (1 + |x|) ^ (2 * m)) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
        _ ≤ (δ⁻¹) ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ) * Real.exp (δ * (1 + |x|))) :=
            mul_le_mul_of_nonneg_left hfac' (by positivity)
        _ = (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp (δ * (1 + |x|)) := by ring
    calc Real.exp (-δ * |x|) * (1 + |x|) ^ (2 * m)
        ≤ Real.exp (-δ * |x|) *
            ((Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) * Real.exp (δ * (1 + |x|))) :=
          mul_le_mul_of_nonneg_left h1x (Real.exp_pos _).le
      _ = (Nat.factorial (2 * m) : ℝ) * (δ⁻¹) ^ (2 * m) *
            Real.exp (-δ * |x| + δ * (1 + |x|)) := by rw [Real.exp_add]; ring
      _ = C := by dsimp only [C]; congr 2; ring
  have hexp_split : Real.exp (-2 * δ * |x|) = Real.exp (-(δ * |x|)) * Real.exp (-δ * |x|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-2 * δ * |x|) * x ^ (2 * n) * (1 + x ^ 2) ^ (-s / 2)
      = Real.exp (-(δ * |x|)) *
          (Real.exp (-δ * |x|) * (x ^ (2 * n) * (1 + x ^ 2) ^ (-s / 2))) := by
        rw [hexp_split]; ring
    _ ≤ Real.exp (-(δ * |x|)) * (Real.exp (-δ * |x|) * (1 + |x|) ^ (2 * m)) := by gcongr
    _ ≤ Real.exp (-(δ * |x|)) * C := mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos _).le
    _ = C * Real.exp (-(δ * |x|)) := mul_comm _ _

end Helpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-! ### Fiber-averaged character slice -/

section CharacterSlice

variable (M : ModulatedGroup G)

/-- Fiber-averaged character slice of `f : G → ℂ` against a character `ω` of `G¹`:
`u ↦ ∫ g₀ : G¹, ω(g₀) f(g₀ · τ(exp u)) dμ₁(g₀)`. -/
def characterSlice (f : G → ℂ) (ω : PontryaginDual M.kerOne) (u : ℝ) : ℂ :=
  ∫ g₀ : M.kerOne, (ω g₀ : ℂ) * f ((g₀ : G) * M.expSection u) ∂M.haarKerOne

/-- Definitional unfolding of `characterSlice`. -/
theorem characterSlice_def (f : G → ℂ) (ω : PontryaginDual M.kerOne) (u : ℝ) :
    M.characterSlice f ω u =
      ∫ g₀ : M.kerOne, (ω g₀ : ℂ) * f ((g₀ : G) * M.expSection u) ∂M.haarKerOne := rfl

@[simp, grind =]
theorem characterSlice_zero (ω : PontryaginDual M.kerOne) (u : ℝ) :
    M.characterSlice 0 ω u = 0 := by simp [characterSlice_def]

/-- Scalar multiplication equivariance of `characterSlice`. -/
theorem characterSlice_const_smul (c : ℂ) (f : G → ℂ) (ω : PontryaginDual M.kerOne) (u : ℝ) :
    M.characterSlice (fun g ↦ c • f g) ω u = c * M.characterSlice f ω u := by
  rw [characterSlice_def, characterSlice_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun g₀ ↦ by simp [smul_eq_mul, mul_left_comm])

/-- Almost-everywhere equal functions on `(G, canonicalHaar)` have almost-everywhere equal
character slices on `(ℝ, volume)`. -/
theorem characterSlice_congr_ae {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[M.canonicalHaar] f₂)
    (ω : PontryaginDual M.kerOne) :
    M.characterSlice f₁ ω =ᵐ[volume] M.characterSlice f₂ ω := by
  have hprod : (fun p : M.kerOne × ℝ ↦ f₁ ((p.1 : G) * M.expSection p.2)) =ᵐ[
      M.haarKerOne.prod volume] fun p : M.kerOne × ℝ ↦ f₂ ((p.1 : G) * M.expSection p.2) := by
    have hq := M.measurePreserving_splitRealHomeo_symm.quasiMeasurePreserving.ae_eq_comp h
    simpa [Function.comp_def, M.splitRealHomeo_symm_apply] using hq
  have hswap : (fun p : ℝ × M.kerOne ↦ f₁ ((p.2 : G) * M.expSection p.1)) =ᵐ[
      (volume : Measure ℝ).prod M.haarKerOne]
      fun p : ℝ × M.kerOne ↦ f₂ ((p.2 : G) * M.expSection p.1) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := M.haarKerOne)).quasiMeasurePreserving.ae_eq_comp hprod
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with u hu
  rw [characterSlice_def, characterSlice_def]
  exact integral_congr_ae (hu.mono fun g₀ hg₀ ↦ by dsimp only; rw [hg₀])

/-- Positive-half-line transport of `characterSlice`:
`t ↦ if 0 < t then M.characterSlice f ω (Real.log t) else 0`. -/
def characterSlicePos (f : G → ℂ) (ω : PontryaginDual M.kerOne) (t : ℝ) : ℂ :=
  if 0 < t then M.characterSlice f ω (Real.log t) else 0

/-- Definitional unfolding of `characterSlicePos`. -/
theorem characterSlicePos_def (f : G → ℂ) (ω : PontryaginDual M.kerOne) (t : ℝ) :
    M.characterSlicePos f ω t =
      if 0 < t then M.characterSlice f ω (Real.log t) else 0 := rfl

/-- Evaluation of `characterSlicePos` on positive reals. -/
theorem characterSlicePos_of_pos (f : G → ℂ) (ω : PontryaginDual M.kerOne) {t : ℝ}
    (ht : 0 < t) : M.characterSlicePos f ω t = M.characterSlice f ω (Real.log t) := by
  simp [characterSlicePos_def, ht]

/-- `characterSlicePos` vanishes on nonpositive reals. -/
theorem characterSlicePos_of_nonpos (f : G → ℂ) (ω : PontryaginDual M.kerOne) {t : ℝ}
    (ht : t ≤ 0) : M.characterSlicePos f ω t = 0 := by simp [characterSlicePos_def, ht]

@[simp, grind =]
theorem characterSlicePos_exp (f : G → ℂ) (ω : PontryaginDual M.kerOne) (u : ℝ) :
    M.characterSlicePos f ω (Real.exp u) = M.characterSlice f ω u := by
  rw [M.characterSlicePos_of_pos f ω (Real.exp_pos u), Real.log_exp]

@[simp, grind =]
theorem characterSlicePos_zero (ω : PontryaginDual M.kerOne) (t : ℝ) :
    M.characterSlicePos 0 ω t = 0 := by simp [characterSlicePos_def]

/-- `characterSlice` is `AEStronglyMeasurable` on `ℝ` whenever `f` is `AEStronglyMeasurable` on
`(G, canonicalHaar)`. -/
theorem aestronglyMeasurable_characterSlice {f : G → ℂ}
    (hf : AEStronglyMeasurable f M.canonicalHaar) (ω : PontryaginDual M.kerOne) :
    AEStronglyMeasurable (M.characterSlice f ω) (volume : Measure ℝ) := by
  have hf_prod : AEStronglyMeasurable
      (fun p : M.kerOne × ℝ ↦ f ((p.1 : G) * M.expSection p.2))
      (M.haarKerOne.prod (volume : Measure ℝ)) := by
    have hq := hf.comp_quasiMeasurePreserving
      M.measurePreserving_splitRealHomeo_symm.quasiMeasurePreserving
    simpa [Function.comp_def, M.splitRealHomeo_symm_apply] using hq
  have hω_cont : Continuous (fun p : ℝ × M.kerOne ↦ (ω p.2 : ℂ)) :=
    continuous_subtype_val.comp (ω.continuous.comp continuous_snd)
  have hprod_swap : AEStronglyMeasurable
      (fun p : ℝ × M.kerOne ↦ (ω p.2 : ℂ) * f ((p.2 : G) * M.expSection p.1))
      ((volume : Measure ℝ).prod M.haarKerOne) :=
    hω_cont.aestronglyMeasurable.mul hf_prod.prod_swap
  convert hprod_swap.integral_prod_right'; rfl

/-- `characterSlicePos` is `AEStronglyMeasurable` on `ℝ` whenever `f` is `AEStronglyMeasurable` on
`(G, canonicalHaar)`. -/
theorem aestronglyMeasurable_characterSlicePos {f : G → ℂ}
    (hf : AEStronglyMeasurable f M.canonicalHaar) (ω : PontryaginDual M.kerOne) :
    AEStronglyMeasurable (M.characterSlicePos f ω) (volume : Measure ℝ) := by
  have hlog : AEStronglyMeasurable (fun t : ℝ ↦ M.characterSlice f ω (Real.log t))
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) :=
    (M.aestronglyMeasurable_characterSlice hf ω).comp_quasiMeasurePreserving
      quasiMeasurePreserving_log_Ioi
  have hind : (M.characterSlicePos f ω) =
      Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ M.characterSlice f ω (Real.log t)) := by
    ext t; simp [characterSlicePos_def, Set.indicator]
  rw [hind]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hlog

private lemma integrable_twisted_prod_of_modVal_rpow_smul {f : G → ℂ} {σ : ℝ}
    (hf : Integrable (fun g : G ↦ (M.modVal g ^ σ) • f g) M.canonicalHaar)
    (ω : PontryaginDual M.kerOne) :
    Integrable
      (fun p : M.kerOne × ℝ ↦
        (ω p.1 : ℂ) * (Real.exp (σ * p.2) • f ((p.1 : G) * M.expSection p.2)))
      (M.haarKerOne.prod (volume : Measure ℝ)) := by
  have hf_prod : Integrable
      (fun p : M.kerOne × ℝ ↦
        (M.modVal ((p.1 : G) * M.expSection p.2) ^ σ) • f ((p.1 : G) * M.expSection p.2))
      (M.haarKerOne.prod (volume : Measure ℝ)) := by
    have hcomp := (M.measurePreserving_splitRealHomeo_symm.integrable_comp_emb
      M.splitRealHomeo.symm.toMeasurableEquiv.measurableEmbedding).mpr hf
    simpa [Function.comp_def, M.splitRealHomeo_symm_apply] using hcomp
  have hf_exp : Integrable
      (fun p : M.kerOne × ℝ ↦ Real.exp (σ * p.2) • f ((p.1 : G) * M.expSection p.2))
      (M.haarKerOne.prod (volume : Measure ℝ)) := by
    refine hf_prod.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [M.modVal_kerOne_mul, M.modVal_expSection,
      Real.rpow_def_of_pos (Real.exp_pos p.2), Real.log_exp, mul_comm p.2 σ]
  have hω_cont : Continuous (fun p : M.kerOne × ℝ ↦ (ω p.1 : ℂ)) :=
    continuous_subtype_val.comp (ω.continuous.comp continuous_fst)
  exact hf_exp.norm.mono' (hω_cont.aestronglyMeasurable.mul hf_exp.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ by rw [norm_mul, Circle.norm_coe, one_mul])

/-- If `g ↦ |g|_G ^ σ • f g` is integrable on `(G, canonicalHaar)`, then the exponentially
weighted slice `u ↦ exp (σ * u) • characterSlice f ω u` is integrable on `(ℝ, volume)`. -/
theorem integrable_exp_smul_characterSlice {f : G → ℂ} {σ : ℝ}
    (hf : Integrable (fun g : G ↦ (M.modVal g ^ σ) • f g) M.canonicalHaar)
    (ω : PontryaginDual M.kerOne) :
    Integrable (fun u : ℝ ↦ Real.exp (σ * u) • M.characterSlice f ω u) (volume : Measure ℝ) := by
  refine (M.integrable_twisted_prod_of_modVal_rpow_smul hf ω).integral_prod_right.congr
    (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [characterSlice_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun g₀ ↦ ?_)
  dsimp only
  exact mul_smul_comm (Real.exp (σ * u)) (ω g₀ : ℂ) (f ((g₀ : G) * M.expSection u))

/-- Weighted $L^1$ bound for the character slice:
`∫ u, ‖exp (σ * u) • characterSlice f ω u‖ ≤ ∫ g, |g|_G ^ σ * ‖f g‖ ∂μ_G`. -/
theorem integral_norm_exp_smul_characterSlice_le {f : G → ℂ} {σ : ℝ}
    (hf : Integrable (fun g : G ↦ (M.modVal g ^ σ) • f g) M.canonicalHaar)
    (ω : PontryaginDual M.kerOne) :
    ∫ u : ℝ, ‖Real.exp (σ * u) • M.characterSlice f ω u‖ ≤
      ∫ g : G, M.modVal g ^ σ * ‖f g‖ ∂M.canonicalHaar := by
  have hnorm_prod : Integrable
      (fun p : M.kerOne × ℝ ↦
        ‖(ω p.1 : ℂ) * (Real.exp (σ * p.2) • f ((p.1 : G) * M.expSection p.2))‖)
      (M.haarKerOne.prod (volume : Measure ℝ)) :=
    (M.integrable_twisted_prod_of_modVal_rpow_smul hf ω).norm
  have hpw : ∀ u : ℝ,
      ‖Real.exp (σ * u) • M.characterSlice f ω u‖ ≤
        ∫ g₀ : M.kerOne,
          ‖(ω g₀ : ℂ) * (Real.exp (σ * u) • f ((g₀ : G) * M.expSection u))‖
          ∂M.haarKerOne := fun u ↦ by
    have heq : Real.exp (σ * u) • M.characterSlice f ω u =
        ∫ g₀ : M.kerOne,
          (ω g₀ : ℂ) * (Real.exp (σ * u) • f ((g₀ : G) * M.expSection u)) ∂M.haarKerOne := by
      rw [characterSlice_def, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun g₀ ↦ ?_)
      exact (mul_smul_comm (Real.exp (σ * u)) (ω g₀ : ℂ) (f ((g₀ : G) * M.expSection u))).symm
    rw [heq]; exact norm_integral_le_integral_norm _
  have hle_int :
      ∫ u : ℝ, ‖Real.exp (σ * u) • M.characterSlice f ω u‖ ≤
        ∫ u : ℝ, ∫ g₀ : M.kerOne,
          ‖(ω g₀ : ℂ) * (Real.exp (σ * u) • f ((g₀ : G) * M.expSection u))‖ ∂M.haarKerOne :=
    integral_mono (M.integrable_exp_smul_characterSlice hf ω).norm
      hnorm_prod.integral_prod_right hpw
  refine hle_int.trans_eq ?_
  rw [← integral_prod_symm _ hnorm_prod, M.integral_canonicalHaar_eq_prod]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [norm_mul, Circle.norm_coe, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    M.modVal_kerOne_mul, M.modVal_expSection,
    Real.rpow_def_of_pos (Real.exp_pos p.2), Real.log_exp, mul_comm p.2 σ]

/-- If `g ↦ |g|_G ^ (Re z) • f g` is integrable on `(G, canonicalHaar)`, then
`characterSlicePos f ω` is Mellin convergent at `z`. -/
theorem mellinConvergent_characterSlicePos {f : G → ℂ} {z : ℂ}
    (hf : Integrable (fun g : G ↦ (M.modVal g ^ z.re) • f g) M.canonicalHaar)
    (ω : PontryaginDual M.kerOne) :
    MellinConvergent (M.characterSlicePos f ω) z := by
  rw [MellinConvergent, ← integrable_comp_exp]
  have hslice := M.integrable_exp_smul_characterSlice hf ω
  have hphase : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * ((z.im * u : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦
        Real.exp u • ((Real.exp u : ℂ) ^ (z - 1) • M.characterSlicePos f ω (Real.exp u)))
      (volume : Measure ℝ) := by
    refine (hphase.aestronglyMeasurable.mul hslice.aestronglyMeasurable).congr
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [characterSlicePos_exp, real_smul_ofReal_exp_cpow_sub_one, Complex.real_smul,
      Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2; conv_rhs => rw [← Complex.re_add_im z]
    push_cast; ring
  refine hslice.norm.mono' hmeas (Eventually.of_forall fun u ↦ ?_)
  simp_rw [characterSlicePos_exp, real_smul_ofReal_exp_cpow_sub_one, norm_mul,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

end CharacterSlice

/-! ### The Fourier–Mellin transform $M_I$, Fubini disintegration, and tensor factorization -/

section MellinTransform

variable (M : ModulatedGroup G)

/-- The Fourier–Mellin transform $M_I(f)(z, \omega)$ on an $\mathbb{R}_{>0}$-modulated LCA
group $G$:
$$M_I(f)(z, \omega) = \int_G |g|_G^z \, \omega(g_0) \, f(g) \, d\mu_G(g),$$
where $g_0 = g \cdot \tau(|g|_G)^{-1} \in G^1$. -/
def mellinTransform (f : G → ℂ) (z : ℂ) (ω : PontryaginDual M.kerOne) : ℂ :=
  ∫ g : G, ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g ∂M.canonicalHaar

/-- Definitional unfolding of `mellinTransform`. -/
theorem mellinTransform_def (f : G → ℂ) (z : ℂ) (ω : PontryaginDual M.kerOne) :
    M.mellinTransform f z ω =
      ∫ g : G, ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g
        ∂M.canonicalHaar := rfl

@[simp, grind =]
theorem mellinTransform_zero (z : ℂ) (ω : PontryaginDual M.kerOne) :
    M.mellinTransform 0 z ω = 0 := by simp [mellinTransform_def]

/-- Almost-everywhere equal functions on `(G, canonicalHaar)` have equal Fourier–Mellin
transforms. -/
theorem mellinTransform_congr_ae {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[M.canonicalHaar] f₂)
    (z : ℂ) (ω : PontryaginDual M.kerOne) :
    M.mellinTransform f₁ z ω = M.mellinTransform f₂ z ω := by
  rw [mellinTransform_def, mellinTransform_def]
  exact integral_congr_ae (h.mono fun g hg ↦ by dsimp only; rw [hg])

/-- Scalar multiplication equivariance of `mellinTransform`. -/
theorem mellinTransform_const_smul (c : ℂ) (f : G → ℂ) (z : ℂ)
    (ω : PontryaginDual M.kerOne) :
    M.mellinTransform (fun g ↦ c • f g) z ω = c * M.mellinTransform f z ω := by
  rw [mellinTransform_def, mellinTransform_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun g ↦ by simp [smul_eq_mul, mul_left_comm])

/-- Additivity of `mellinTransform` on functions with integrable Fourier–Mellin integrands. -/
theorem mellinTransform_add {f₁ f₂ : G → ℂ} {z : ℂ} {ω : PontryaginDual M.kerOne}
    (hf₁ : Integrable (fun g : G ↦
      ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f₁ g) M.canonicalHaar)
    (hf₂ : Integrable (fun g : G ↦
      ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f₂ g) M.canonicalHaar) :
    M.mellinTransform (f₁ + f₂) z ω = M.mellinTransform f₁ z ω + M.mellinTransform f₂ z ω := by
  rw [mellinTransform_def, mellinTransform_def, mellinTransform_def, ← integral_add hf₁ hf₂]
  exact integral_congr_ae (Eventually.of_forall fun g ↦ by simp [mul_add])

omit [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_mellinKernel (z : ℂ) (ω : PontryaginDual M.kerOne) :
    Continuous (fun g : G ↦ ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ)) :=
  (continuous_iff_continuousAt.mpr fun g ↦
    (Complex.continuousAt_ofReal_cpow_const (M.modVal g) z
      (Or.inr (M.modVal_ne_zero g))).comp M.continuous_modVal.continuousAt).mul
    (continuous_subtype_val.comp
      (ω.continuous.comp (continuous_fst.comp M.splitRealHomeo.continuous)))

omit [MeasurableSpace G] [BorelSpace G] in
private lemma mellinIntegrand_comp_splitRealHomeo_symm (f : G → ℂ) (z : ℂ)
    (ω : PontryaginDual M.kerOne) (p : M.kerOne × ℝ) :
    ((M.modVal ((p.1 : G) * M.expSection p.2) : ℂ) ^ z) *
        (ω (M.splitRealHomeo ((p.1 : G) * M.expSection p.2)).1 : ℂ) *
        f ((p.1 : G) * M.expSection p.2) =
      Complex.exp (z * (p.2 : ℂ)) * ((ω p.1 : ℂ) * f ((p.1 : G) * M.expSection p.2)) := by
  have hsplit : M.splitRealHomeo ((p.1 : G) * M.expSection p.2) = p := by
    rw [← M.splitRealHomeo_symm_apply p]; exact M.splitRealHomeo.apply_symm_apply p
  rw [hsplit, M.modVal_kerOne_mul, M.modVal_expSection, ofReal_exp_cpow]; ring

/-- Integrability of the Fourier–Mellin integrand at `z` is equivalent to integrability of
`g ↦ |g|_G ^ (Re z) • f g` against `canonicalHaar`. -/
theorem integrable_mellinIntegrand_iff {f : G → ℂ} {z : ℂ} {ω : PontryaginDual M.kerOne} :
    Integrable
        (fun g : G ↦ ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g)
        M.canonicalHaar ↔
      Integrable (fun g : G ↦ (M.modVal g ^ z.re) • f g) M.canonicalHaar := by
  have hnorm_eq : ∀ g : G,
      ‖((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g‖ =
        ‖(M.modVal g ^ z.re) • f g‖ := fun g ↦ by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (M.modVal_pos g),
      Circle.norm_coe, mul_one, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (M.modVal_nonneg g) _)]
  constructor
  · intro hf
    have hinv_cont : Continuous (fun g : G ↦ ((M.modVal g ^ z.re : ℝ) : ℂ) *
        (((M.modVal g : ℂ) ^ (-z)) * ((ω (M.splitRealHomeo g).1 : ℂ))⁻¹)) :=
      (Complex.continuous_ofReal.comp
        (M.continuous_modVal.rpow_const fun g ↦ Or.inl (M.modVal_ne_zero g))).mul
        ((continuous_iff_continuousAt.mpr fun g ↦
          (Complex.continuousAt_ofReal_cpow_const (M.modVal g) (-z)
            (Or.inr (M.modVal_ne_zero g))).comp M.continuous_modVal.continuousAt).mul
          ((continuous_subtype_val.comp (ω.continuous.comp
            (continuous_fst.comp M.splitRealHomeo.continuous))).inv₀ fun _ ↦
              Circle.coe_ne_zero _))
    have hmeas : AEStronglyMeasurable (fun g : G ↦ (M.modVal g ^ z.re) • f g) M.canonicalHaar := by
      refine (hinv_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr
        (Eventually.of_forall fun g ↦ ?_)
      have hg0 : (M.modVal g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.modVal_ne_zero g)
      dsimp only; rw [Complex.real_smul]
      calc ((M.modVal g ^ z.re : ℝ) : ℂ) * (((M.modVal g : ℂ) ^ (-z)) *
              ((ω (M.splitRealHomeo g).1 : ℂ))⁻¹) *
            (((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g)
          = ((M.modVal g ^ z.re : ℝ) : ℂ) * (((M.modVal g : ℂ) ^ (-z) * (M.modVal g : ℂ) ^ z) *
              (((ω (M.splitRealHomeo g).1 : ℂ))⁻¹ * (ω (M.splitRealHomeo g).1 : ℂ))) * f g := by
            ring
        _ = ((M.modVal g ^ z.re : ℝ) : ℂ) * f g := by
            rw [← Complex.cpow_add _ _ hg0, neg_add_cancel, Complex.cpow_zero,
              inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one, mul_one]
    exact hf.norm.mono' hmeas (Eventually.of_forall fun g ↦ (hnorm_eq g).symm.le)
  · intro hf
    have hinv_rpow : Continuous (fun g : G ↦ ((M.modVal g ^ z.re)⁻¹ : ℝ)) :=
      (M.continuous_modVal.rpow_const fun g ↦ Or.inl (M.modVal_ne_zero g)).inv₀
        fun g ↦ (Real.rpow_pos_of_pos (M.modVal_pos g) z.re).ne'
    have hf_meas : AEStronglyMeasurable f M.canonicalHaar := by
      refine (hinv_rpow.aestronglyMeasurable.smul hf.aestronglyMeasurable).congr
        (Eventually.of_forall fun g ↦ ?_)
      change ((M.modVal g ^ z.re)⁻¹ • ((M.modVal g ^ z.re) • f g)) = f g
      rw [smul_smul, inv_mul_cancel₀ (Real.rpow_pos_of_pos (M.modVal_pos g) z.re).ne', one_smul]
    exact hf.norm.mono' ((M.continuous_mellinKernel z ω).aestronglyMeasurable.mul hf_meas)
      (Eventually.of_forall fun g ↦ (hnorm_eq g).le)

/-- **Fubini disintegration of the Fourier–Mellin transform**: when the Fourier–Mellin integrand
is integrable on `(G, canonicalHaar)`,
$$M_I(f)(z, \omega) = \int_{\mathbb{R}} e^{z u} \, \mathrm{characterSlice}(f, \omega, u) \, du.$$
-/
theorem mellinTransform_eq_integral_characterSlice {f : G → ℂ} {z : ℂ}
    {ω : PontryaginDual M.kerOne}
    (hf : Integrable
      (fun g : G ↦ ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g)
      M.canonicalHaar) :
    M.mellinTransform f z ω =
      ∫ u : ℝ, Complex.exp (z * (u : ℂ)) * M.characterSlice f ω u := by
  let F : M.kerOne × ℝ → ℂ := fun p ↦
    Complex.exp (z * (p.2 : ℂ)) * ((ω p.1 : ℂ) * f ((p.1 : G) * M.expSection p.2))
  have hF_int : Integrable F (M.haarKerOne.prod (volume : Measure ℝ)) := by
    have hcomp := (M.measurePreserving_splitRealHomeo_symm.integrable_comp_emb
      M.splitRealHomeo.symm.toMeasurableEquiv.measurableEmbedding).mpr hf
    exact hcomp.congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_def, F]
      rw [M.splitRealHomeo_symm_apply, M.mellinIntegrand_comp_splitRealHomeo_symm])
  rw [mellinTransform_def, M.integral_canonicalHaar_eq_prod]
  have heq : (fun p : M.kerOne × ℝ ↦
      ((M.modVal ((p.1 : G) * M.expSection p.2) : ℂ) ^ z) *
        (ω (M.splitRealHomeo ((p.1 : G) * M.expSection p.2)).1 : ℂ) *
        f ((p.1 : G) * M.expSection p.2)) = F :=
    funext fun p ↦ M.mellinIntegrand_comp_splitRealHomeo_symm f z ω p
  rw [heq, integral_prod_symm F hF_int]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only [F]; rw [integral_const_mul, characterSlice_def])

/-- Mathlib's `mellin` of `characterSlicePos f ω` equals the logarithmic integral of
`characterSlice f ω`. -/
theorem mellin_characterSlicePos_eq_integral (f : G → ℂ) (z : ℂ)
    (ω : PontryaginDual M.kerOne) :
    mellin (M.characterSlicePos f ω) z =
      ∫ u : ℝ, Complex.exp (z * (u : ℂ)) * M.characterSlice f ω u := by
  rw [mellin, ← integral_comp_exp]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only; rw [M.characterSlicePos_exp, real_smul_ofReal_exp_cpow_sub_one])

/-- **Identification with Mathlib's `mellin`**: under integrability of the Fourier–Mellin integrand
on `(G, canonicalHaar)`, `M.mellinTransform f z ω = mellin (M.characterSlicePos f ω) z`. -/
theorem mellinTransform_eq_mellin_characterSlicePos {f : G → ℂ} {z : ℂ}
    {ω : PontryaginDual M.kerOne}
    (hf : Integrable
      (fun g : G ↦ ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g)
      M.canonicalHaar) :
    M.mellinTransform f z ω = mellin (M.characterSlicePos f ω) z :=
  (M.mellinTransform_eq_integral_characterSlice hf).trans
    (M.mellin_characterSlicePos_eq_integral f z ω).symm

private lemma integrable_tensor_prod {φ : M.kerOne → ℂ} {ψ : ℝ → ℂ} {z : ℂ}
    (ω : PontryaginDual M.kerOne)
    (hφ : Integrable φ M.haarKerOne) (hψ : MellinConvergent ψ z) :
    Integrable
      (fun p : M.kerOne × ℝ ↦
        ((ω p.1 : ℂ) * φ p.1) * (Complex.exp (z * (p.2 : ℂ)) * ψ (Real.exp p.2)))
      (M.haarKerOne.prod (volume : Measure ℝ)) := by
  have h1 : Integrable (fun g₀ : M.kerOne ↦ (ω g₀ : ℂ) * φ g₀) M.haarKerOne :=
    hφ.norm.mono'
      ((continuous_subtype_val.comp ω.continuous).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (Eventually.of_forall fun g₀ ↦ by simp)
  have h2 : Integrable (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) * ψ (Real.exp u))
      (volume : Measure ℝ) := by
    rw [MellinConvergent, ← integrable_comp_exp] at hψ
    exact hψ.congr (Eventually.of_forall fun u ↦ real_smul_ofReal_exp_cpow_sub_one u z _)
  exact h1.mul_prod h2

omit [MeasurableSpace G] [BorelSpace G] in
private lemma tensor_integrand_comp_splitRealHomeo_symm {f : G → ℂ} {φ : M.kerOne → ℂ}
    {ψ : ℝ → ℂ} {z : ℂ} (ω : PontryaginDual M.kerOne)
    (hf : ∀ g : G, f g = φ (M.splitRealHomeo g).1 * ψ (M.modVal g)) (p : M.kerOne × ℝ) :
    ((M.modVal ((p.1 : G) * M.expSection p.2) : ℂ) ^ z) *
        (ω (M.splitRealHomeo ((p.1 : G) * M.expSection p.2)).1 : ℂ) *
        f ((p.1 : G) * M.expSection p.2) =
      ((ω p.1 : ℂ) * φ p.1) * (Complex.exp (z * (p.2 : ℂ)) * ψ (Real.exp p.2)) := by
  rw [M.mellinIntegrand_comp_splitRealHomeo_symm]
  have hsplit : M.splitRealHomeo ((p.1 : G) * M.expSection p.2) = p := by
    rw [← M.splitRealHomeo_symm_apply p]; exact M.splitRealHomeo.apply_symm_apply p
  rw [hf, hsplit, M.modVal_kerOne_mul, M.modVal_expSection]; ring

/-- Integrability of the Fourier–Mellin integrand on an elementary tensor
`φ (M.splitRealHomeo g).1 * ψ (M.modVal g)`. -/
theorem integrable_mellinIntegrand_of_tensor {f : G → ℂ} {φ : M.kerOne → ℂ} {ψ : ℝ → ℂ}
    {z : ℂ} (ω : PontryaginDual M.kerOne)
    (hf : ∀ g : G, f g = φ (M.splitRealHomeo g).1 * ψ (M.modVal g))
    (hφ : Integrable φ M.haarKerOne) (hψ : MellinConvergent ψ z) :
    Integrable
      (fun g : G ↦ ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g)
      M.canonicalHaar := by
  refine (M.measurePreserving_splitRealHomeo_symm.integrable_comp_emb
    M.splitRealHomeo.symm.toMeasurableEquiv.measurableEmbedding).mp ?_
  exact (M.integrable_tensor_prod ω hφ hψ).congr (Eventually.of_forall fun p ↦ by
    dsimp only [Function.comp_def]
    rw [M.splitRealHomeo_symm_apply, M.tensor_integrand_comp_splitRealHomeo_symm ω hf p])

/-- **Factorization on elementary tensors** ($M_I = \mathcal{F}_{G^1} \otimes
M_I^{\mathbb{R}_{>0}}$): if `f g = φ (M.splitRealHomeo g).1 * ψ (M.modVal g)` with `φ`
integrable on `M.haarKerOne` and `MellinConvergent ψ z`, then
`M.mellinTransform f z ω = (∫ g₀, (ω g₀ : ℂ) * φ g₀ ∂M.haarKerOne) * mellin ψ z`. -/
theorem mellinTransform_tensor {f : G → ℂ} {φ : M.kerOne → ℂ} {ψ : ℝ → ℂ} {z : ℂ}
    (ω : PontryaginDual M.kerOne)
    (hf : ∀ g : G, f g = φ (M.splitRealHomeo g).1 * ψ (M.modVal g))
    (hφ : Integrable φ M.haarKerOne) (hψ : MellinConvergent ψ z) :
    M.mellinTransform f z ω =
      (∫ g₀ : M.kerOne, (ω g₀ : ℂ) * φ g₀ ∂M.haarKerOne) * mellin ψ z := by
  rw [mellinTransform_def, M.integral_canonicalHaar_eq_prod]
  have heq : (fun p : M.kerOne × ℝ ↦
      ((M.modVal ((p.1 : G) * M.expSection p.2) : ℂ) ^ z) *
        (ω (M.splitRealHomeo ((p.1 : G) * M.expSection p.2)).1 : ℂ) *
        f ((p.1 : G) * M.expSection p.2)) =
      fun p : M.kerOne × ℝ ↦
        ((ω p.1 : ℂ) * φ p.1) * (Complex.exp (z * (p.2 : ℂ)) * ψ (Real.exp p.2)) :=
    funext fun p ↦ M.tensor_integrand_comp_splitRealHomeo_symm ω hf p
  rw [heq, integral_prod _ (M.integrable_tensor_prod ω hφ hψ)]
  simp_rw [integral_const_mul, integral_mul_const]
  congr 1; rw [mellin, ← integral_comp_exp]
  exact integral_congr_ae (Eventually.of_forall fun u ↦
    (real_smul_ofReal_exp_cpow_sub_one u z (ψ (Real.exp u))).symm)

end MellinTransform

/-! ### Hardy–Sobolev strip integrability, uniform bounds, and holomorphy on $C_I$ -/

section HardySobolevAnalyticity

variable (M : ModulatedGroup G)

private lemma hardySobolev_strip_dominator_integrable_and_bound
    {α β : ℝ} (hβ₀ : 0 ≤ β) (hβα : β < α) (s : ℝ) (n : ℕ) :
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (-2 * (α - β) * |x|) * x ^ (2 * n) * (1 + x ^ 2) ^ (-s / 2)
    Integrable ψ (volume : Measure ℝ) ∧ 0 < √(∫ x : ℝ, ψ x) ∧
      ∀ f : M.HardySobolevSpace α s,
        Integrable
          (fun g : G ↦ Real.exp (β * |M.logMod g|) * |M.logMod g| ^ n * ‖(f : G → ℂ) g‖)
          M.canonicalHaar ∧
        ∫ g : G, Real.exp (β * |M.logMod g|) * |M.logMod g| ^ n * ‖(f : G → ℂ) g‖
            ∂M.canonicalHaar ≤
          √(∫ x : ℝ, ψ x) * ‖f‖ := by
  intro ψ
  have hα : 0 ≤ α := hβ₀.trans hβα.le
  have hψ_int := integrable_exp_neg_abs_mul_pow_mul_one_add_sq (sub_pos.mpr hβα) n s
  have hψ_cont : Continuous ψ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (continuous_id.pow (2 * n))).mul ((continuous_const.add (continuous_id.pow 2)).rpow_const
      fun x ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x))))
  have hψ_pos : 0 < ∫ x : ℝ, ψ x := integral_pos_of_integrable_nonneg_ne_zero hψ_cont hψ_int
    (fun x ↦ by dsimp only [ψ]; rw [pow_mul]; positivity) (x := 1) (by dsimp only [ψ]; positivity)
  refine ⟨hψ_int, Real.sqrt_pos.mpr hψ_pos, fun f ↦ ?_⟩
  have hψ_G_eq : (fun g : G ↦
      (Real.exp (β * |M.logMod g|) * |M.logMod g| ^ n) ^ 2 / M.hardySobolevWeight α s g) =
      fun g : G ↦ ψ (M.logMod g) := by
    funext g; dsimp only [ψ]
    rw [hardySobolevWeight_def, M.max_modVal_rpow_eq_exp_abs hα, mul_pow,
      ← Real.exp_nat_mul, pow_right_comm _ n 2, sq_abs, ← pow_mul, div_eq_mul_inv, mul_inv,
      ← Real.exp_neg, ← Real.rpow_neg (by positivity), ← neg_div]
    calc Real.exp ((2 : ℕ) * (β * |M.logMod g|)) * M.logMod g ^ (2 * n) *
          (Real.exp (-(2 * α * |M.logMod g|)) * (1 + M.logMod g ^ 2) ^ (-s / 2))
        = (Real.exp ((2 : ℕ) * (β * |M.logMod g|)) * Real.exp (-(2 * α * |M.logMod g|))) *
            M.logMod g ^ (2 * n) * (1 + M.logMod g ^ 2) ^ (-s / 2) := by ring
      _ = Real.exp (-2 * (α - β) * |M.logMod g|) * M.logMod g ^ (2 * n) *
            (1 + M.logMod g ^ 2) ^ (-s / 2) := by rw [← Real.exp_add]; congr 2; norm_num; ring
  have hψ_G_int := (M.integrable_comp_logMod_iff hψ_int.aestronglyMeasurable).mpr hψ_int
  let aFun : G → ℝ := fun g ↦
    Real.exp (β * |M.logMod g|) * |M.logMod g| ^ n / √(M.hardySobolevWeight α s g)
  have ha_cont : Continuous aFun :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp M.continuous_logMod))).mul
      ((continuous_abs.comp M.continuous_logMod).pow n)).div
      (M.continuous_hardySobolevWeight α s).sqrt
      fun g ↦ (Real.sqrt_pos.mpr (M.hardySobolevWeight_pos α s g)).ne'
  have ha_sq : ∀ g : G, (aFun g) ^ 2 = ψ (M.logMod g) := fun g ↦ by
    dsimp only [aFun]; rw [div_pow, Real.sq_sqrt (M.hardySobolevWeight_pos α s g).le]
    exact congrFun hψ_G_eq g
  have ha_mem : MemLp aFun 2 M.canonicalHaar := by
    rw [memLp_two_iff_integrable_sq ha_cont.aestronglyMeasurable]
    exact hψ_G_int.congr (Eventually.of_forall fun g ↦ (ha_sq g).symm)
  let bFun : G → ℝ := fun g ↦ ‖(M.hardySobolevL2Equiv α s f : G → ℂ) g‖
  have hb_mem : MemLp bFun 2 M.canonicalHaar := (Lp.memLp (M.hardySobolevL2Equiv α s f)).norm
  have hab_eq : (fun g : G ↦ Real.exp (β * |M.logMod g|) * |M.logMod g| ^ n * ‖(f : G → ℂ) g‖) =ᵐ[
      M.canonicalHaar] fun g : G ↦ aFun g * bFun g := by
    filter_upwards [M.coeFn_hardySobolevL2Equiv α s f] with g hg
    dsimp only [aFun, bFun]; rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt_ne := (Real.sqrt_pos.mpr (M.hardySobolevWeight_pos α s g)).ne'
    field_simp [hsqrt_ne]
  have hab_int : Integrable (fun g : G ↦ aFun g * bFun g) M.canonicalHaar := by
    have ha2 := (memLp_two_iff_integrable_sq_norm ha_mem.aestronglyMeasurable).mp ha_mem
    have hb2 := (memLp_two_iff_integrable_sq_norm hb_mem.aestronglyMeasurable).mp hb_mem
    refine (ha2.add hb2).mono' (ha_mem.aestronglyMeasurable.mul hb_mem.aestronglyMeasurable)
      (Eventually.of_forall fun g ↦ ?_)
    change ‖aFun g * bFun g‖ ≤ ‖aFun g‖ ^ 2 + ‖bFun g‖ ^ 2
    rw [norm_mul]; nlinarith [sq_nonneg (‖aFun g‖ - ‖bFun g‖)]
  refine ⟨hab_int.congr hab_eq.symm, ?_⟩
  let u : Lp ℝ 2 M.canonicalHaar := ha_mem.toLp aFun
  let v : Lp ℝ 2 M.canonicalHaar := hb_mem.toLp bFun
  have huv : ∫ g : G, Real.exp (β * |M.logMod g|) * |M.logMod g| ^ n * ‖(f : G → ℂ) g‖
      ∂M.canonicalHaar = inner ℝ u v := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hab_eq, ha_mem.coeFn_toLp, hb_mem.coeFn_toLp] with g hg h1 h2
    rw [hg, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hu_norm : ‖u‖ = √(∫ x : ℝ, ψ x) := by
    have hsq : ‖u‖ ^ 2 = ∫ x : ℝ, ψ x := by
      rw [ha_mem.norm_toLp_sq]
      have h1 : ∫ g : G, ‖aFun g‖ ^ 2 ∂M.canonicalHaar =
          ∫ g : G, ψ (M.logMod g) ∂M.canonicalHaar :=
        integral_congr_ae (Eventually.of_forall fun g ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs, ha_sq])
      rw [h1, M.integral_comp_logMod hψ_int.aestronglyMeasurable]
    rw [← hsq, Real.sqrt_sq (norm_nonneg u)]
  have hv_norm : ‖v‖ = ‖f‖ := by
    have hsq : ‖v‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [hb_mem.norm_toLp_sq, ← (M.hardySobolevL2Equiv α s).norm_map,
        ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (Eventually.of_forall fun g ↦ by simp [bFun])
    nlinarith [norm_nonneg v, norm_nonneg f]
  rw [huv, ← hu_norm, ← hv_norm]; exact real_inner_le_norm u v

private lemma aestronglyMeasurable_logMod_pow_mul_mellinIntegrand {α s : ℝ} (n : ℕ)
    (z : ℂ) (ω : PontryaginDual M.kerOne) (f : M.HardySobolevSpace α s) :
    AEStronglyMeasurable (fun g : G ↦ ((M.modVal g : ℂ) ^ z) *
      (ω (M.splitRealHomeo g).1 : ℂ) * ((M.logMod g : ℂ) ^ n * (f : G → ℂ) g)) M.canonicalHaar :=
  ((M.continuous_mellinKernel z ω).aestronglyMeasurable).mul
    (((Complex.continuous_ofReal.comp M.continuous_logMod).pow n).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).mono_ac (M.canonicalHaar_ac_hardySobolevMeasure α s)))

private lemma norm_logMod_pow_mul_mellinIntegrand_le {α s β : ℝ} {n : ℕ} {z : ℂ}
    (hz : |z.re| ≤ β) (ω : PontryaginDual M.kerOne) (f : M.HardySobolevSpace α s) (g : G) :
    ‖((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) *
        ((M.logMod g : ℂ) ^ n * (f : G → ℂ) g)‖ ≤
      Real.exp (β * |M.logMod g|) * |M.logMod g| ^ n * ‖(f : G → ℂ) g‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (M.modVal_pos g),
    Circle.norm_coe, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    M.modVal_rpow_eq_exp_mul_logMod, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (norm_nonneg _)
  exact Real.exp_le_exp.mpr (by
    calc z.re * M.logMod g ≤ |z.re * M.logMod g| := le_abs_self _
      _ = |z.re| * |M.logMod g| := abs_mul _ _
      _ ≤ β * |M.logMod g| := mul_le_mul_of_nonneg_right hz (abs_nonneg _))

/-- For every `f ∈ W_{[-α,α]}^{s,2}(G)`, every `n : ℕ`, and every `z : ℂ` in the open strip
`|Re z| < α`, the `n`-th logarithmic moment Fourier–Mellin integrand is integrable on
`(G, canonicalHaar)`. -/
theorem integrable_logMod_pow_mul_mellinIntegrand_of_hardySobolev {α s : ℝ} (n : ℕ)
    {z : ℂ} (hz : |z.re| < α) (ω : PontryaginDual M.kerOne)
    (f : M.HardySobolevSpace α s) :
    Integrable (fun g : G ↦ ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) *
      ((M.logMod g : ℂ) ^ n * (f : G → ℂ) g)) M.canonicalHaar := by
  obtain ⟨_, _, hbound⟩ :=
    M.hardySobolev_strip_dominator_integrable_and_bound (abs_nonneg z.re) hz s n
  exact (hbound f).1.mono' (M.aestronglyMeasurable_logMod_pow_mul_mellinIntegrand n z ω f)
    (Eventually.of_forall fun g ↦ M.norm_logMod_pow_mul_mellinIntegrand_le le_rfl ω f g)

/-- For every `f ∈ W_{[-α,α]}^{s,2}(G)` and every `z : ℂ` with `|Re z| < α`, the Fourier–Mellin
integrand is integrable on `(G, canonicalHaar)`. -/
theorem integrable_mellinIntegrand_of_hardySobolev {α s : ℝ}
    {z : ℂ} (hz : |z.re| < α) (ω : PontryaginDual M.kerOne)
    (f : M.HardySobolevSpace α s) :
    Integrable
      (fun g : G ↦ ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * (f : G → ℂ) g)
      M.canonicalHaar := by
  simpa using M.integrable_logMod_pow_mul_mellinIntegrand_of_hardySobolev 0 hz ω f

/-- **Uniform closed sub-strip bound** (with logarithmic moments): for `0 ≤ β < α` and `n : ℕ`,
there exists `C > 0` independent of `f`, `ω`, `z` such that for all `f : M.HardySobolevSpace α s`,
all `ω`, and all `z` with `|z.re| ≤ β`,
`‖M.mellinTransform (fun g ↦ (M.logMod g : ℂ) ^ n * (f : G → ℂ) g) z ω‖ ≤ C * ‖f‖`. -/
theorem exists_norm_mellinTransform_logMod_pow_le_of_hardySobolev {α β : ℝ}
    (hβ₀ : 0 ≤ β) (hβα : β < α) (s : ℝ) (n : ℕ) :
    ∃ C > 0, ∀ (f : M.HardySobolevSpace α s) (ω : PontryaginDual M.kerOne) (z : ℂ),
      |z.re| ≤ β →
        ‖M.mellinTransform (fun g ↦ (M.logMod g : ℂ) ^ n * (f : G → ℂ) g) z ω‖ ≤ C * ‖f‖ := by
  obtain ⟨_, hCpos, hbound⟩ := M.hardySobolev_strip_dominator_integrable_and_bound hβ₀ hβα s n
  refine ⟨_, hCpos, fun f ω z hz ↦ ?_⟩
  obtain ⟨hdom_int, hdom_le⟩ := hbound f
  rw [mellinTransform_def]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hdom_le)
  exact integral_mono
    (M.integrable_logMod_pow_mul_mellinIntegrand_of_hardySobolev n (hz.trans_lt hβα) ω f).norm
    hdom_int fun g ↦ M.norm_logMod_pow_mul_mellinIntegrand_le hz ω f g

/-- **Uniform closed sub-strip bound**: for `0 ≤ β < α`, there exists `C > 0` independent of `f`,
`ω`, `z` such that for all `f : M.HardySobolevSpace α s`, all `ω : PontryaginDual M.kerOne`, and
all `z : ℂ` with `|z.re| ≤ β`, `‖M.mellinTransform (f : G → ℂ) z ω‖ ≤ C * ‖f‖`. -/
theorem exists_norm_mellinTransform_le_of_hardySobolev {α β : ℝ}
    (hβ₀ : 0 ≤ β) (hβα : β < α) (s : ℝ) :
    ∃ C > 0, ∀ (f : M.HardySobolevSpace α s) (ω : PontryaginDual M.kerOne) (z : ℂ),
      |z.re| ≤ β → ‖M.mellinTransform (f : G → ℂ) z ω‖ ≤ C * ‖f‖ := by
  simpa using M.exists_norm_mellinTransform_logMod_pow_le_of_hardySobolev hβ₀ hβα s 0

/-- Complex differentiability and derivative formula for the `n`-th logarithmic moment
Fourier–Mellin transform on the open strip `{z : ℂ | |z.re| < α}`. -/
theorem hasDerivAt_mellinTransform_logMod_pow {α s : ℝ} (n : ℕ) {z : ℂ} (hz : |z.re| < α)
    (ω : PontryaginDual M.kerOne) (f : M.HardySobolevSpace α s) :
    HasDerivAt
      (fun w : ℂ ↦ M.mellinTransform (fun g ↦ (M.logMod g : ℂ) ^ n * (f : G → ℂ) g) w ω)
      (M.mellinTransform (fun g ↦ (M.logMod g : ℂ) ^ (n + 1) * (f : G → ℂ) g) z ω) z := by
  let β : ℝ := (|z.re| + α) / 2
  have hβ₀ : 0 ≤ β := by have hre := abs_nonneg z.re; dsimp only [β]; linarith
  have hzβ : |z.re| < β := by dsimp only [β]; linarith
  have hβα : β < α := by dsimp only [β]; linarith
  obtain ⟨_, _, hbound⟩ := M.hardySobolev_strip_dominator_integrable_and_bound hβ₀ hβα s (n + 1)
  let F : ℂ → G → ℂ := fun w g ↦
    ((M.modVal g : ℂ) ^ w) * (ω (M.splitRealHomeo g).1 : ℂ) *
      ((M.logMod g : ℂ) ^ n * (f : G → ℂ) g)
  let F' : ℂ → G → ℂ := fun w g ↦
    ((M.modVal g : ℂ) ^ w) * (ω (M.splitRealHomeo g).1 : ℂ) *
      ((M.logMod g : ℂ) ^ (n + 1) * (f : G → ℂ) g)
  have h4 : ∀ᵐ g ∂M.canonicalHaar, ∀ w ∈ Metric.ball z (β - |z.re|),
      ‖F' w g‖ ≤ Real.exp (β * |M.logMod g|) * |M.logMod g| ^ (n + 1) * ‖(f : G → ℂ) g‖ :=
    Eventually.of_forall fun g w hw ↦ by
      have hwre : |w.re| ≤ β := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hre : |w.re - z.re| ≤ ‖w - z‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
        have htri : |w.re| ≤ |z.re| + |w.re - z.re| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le z.re (w.re - z.re)
        linarith
      exact M.norm_logMod_pow_mul_mellinIntegrand_le hwre ω f g
  have h6 : ∀ᵐ g ∂M.canonicalHaar, ∀ w ∈ Metric.ball z (β - |z.re|),
      HasDerivAt (fun u : ℂ ↦ F u g) (F' w g) w :=
    Eventually.of_forall fun g w _ ↦ by
      have hg0 : (M.modVal g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.modVal_ne_zero g)
      have hpow : HasDerivAt (fun u : ℂ ↦ (M.modVal g : ℂ) ^ u)
          ((M.modVal g : ℂ) ^ w * (M.logMod g : ℂ)) w := by
        simpa [Complex.ofReal_log (M.modVal_nonneg g), M.logMod_def] using
          (hasDerivAt_id w).const_cpow (Or.inl hg0)
      have hmul := hpow.mul_const
        ((ω (M.splitRealHomeo g).1 : ℂ) * ((M.logMod g : ℂ) ^ n * (f : G → ℂ) g))
      have heq_fn : (fun u : ℂ ↦
          ((M.modVal g : ℂ) ^ u) *
            ((ω (M.splitRealHomeo g).1 : ℂ) * ((M.logMod g : ℂ) ^ n * (f : G → ℂ) g))) =
          fun u : ℂ ↦ F u g := funext fun u ↦ by dsimp only [F]; ring
      rw [heq_fn] at hmul
      refine hmul.congr_deriv ?_
      dsimp only [F']; rw [pow_succ']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (sub_pos.mpr hzβ))
    (Eventually.of_forall fun w ↦ M.aestronglyMeasurable_logMod_pow_mul_mellinIntegrand n w ω f)
    (M.integrable_logMod_pow_mul_mellinIntegrand_of_hardySobolev n hz ω f)
    (M.aestronglyMeasurable_logMod_pow_mul_mellinIntegrand (n + 1) z ω f)
    h4 (hbound f).1 h6).2

/-- **Complex differentiability and derivative formula on $C_I$**: for `f ∈ W_{[-α,α]}^{s,2}(G)`
and `|Re z| < α`, the derivative of `w ↦ M.mellinTransform (f : G → ℂ) w ω` at `z` is
`M.mellinTransform (fun g ↦ (M.logMod g : ℂ) * (f : G → ℂ) g) z ω`. -/
theorem hasDerivAt_mellinTransform {α s : ℝ} {z : ℂ} (hz : |z.re| < α)
    (ω : PontryaginDual M.kerOne) (f : M.HardySobolevSpace α s) :
    HasDerivAt
      (fun w : ℂ ↦ M.mellinTransform (f : G → ℂ) w ω)
      (M.mellinTransform (fun g ↦ (M.logMod g : ℂ) * (f : G → ℂ) g) z ω) z := by
  simpa using M.hasDerivAt_mellinTransform_logMod_pow 0 hz ω f

/-- **Iterated complex derivative formula on $C_I$**: for all `n : ℕ` and all `z : ℂ` with
`|Re z| < α`, the `n`-th complex derivative of `w ↦ M.mellinTransform (f : G → ℂ) w ω` at `z`
equals `M.mellinTransform (fun g ↦ (M.logMod g : ℂ) ^ n * (f : G → ℂ) g) z ω`. -/
theorem iteratedDeriv_mellinTransform_of_hardySobolev {α s : ℝ} (n : ℕ) {z : ℂ} (hz : |z.re| < α)
    (ω : PontryaginDual M.kerOne) (f : M.HardySobolevSpace α s) :
    iteratedDeriv n (fun w : ℂ ↦ M.mellinTransform (f : G → ℂ) w ω) z =
      M.mellinTransform (fun g ↦ (M.logMod g : ℂ) ^ n * (f : G → ℂ) g) z ω := by
  have hopen : IsOpen {w : ℂ | |w.re| < α} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev :
        iteratedDeriv n (fun w : ℂ ↦ M.mellinTransform (f : G → ℂ) w ω) =ᶠ[𝓝 z]
          fun w : ℂ ↦ M.mellinTransform (fun g ↦ (M.logMod g : ℂ) ^ n * (f : G → ℂ) g) w ω :=
      eventually_of_mem (hopen.mem_nhds hz) fun _ hw ↦ ih hw
    rw [hev.deriv_eq]
    exact (M.hasDerivAt_mellinTransform_logMod_pow n hz ω f).deriv

/-- **Holomorphy (`DifferentiableOn`) on the open strip**: for every `f : M.HardySobolevSpace α s`
and `ω : PontryaginDual M.kerOne`, `w ↦ M.mellinTransform (f : G → ℂ) w ω` is complex
differentiable on `{z : ℂ | |z.re| < α}`. -/
theorem differentiableOn_mellinTransform_of_hardySobolev (α s : ℝ)
    (ω : PontryaginDual M.kerOne) (f : M.HardySobolevSpace α s) :
    DifferentiableOn ℂ (fun w : ℂ ↦ M.mellinTransform (f : G → ℂ) w ω) {z : ℂ | |z.re| < α} :=
  fun _ hz ↦ (M.hasDerivAt_mellinTransform hz ω f).differentiableAt.differentiableWithinAt

/-- **Analyticity (`AnalyticOnNhd`) on the open strip**: for every `f : M.HardySobolevSpace α s`
and `ω : PontryaginDual M.kerOne`, `w ↦ M.mellinTransform (f : G → ℂ) w ω` is complex analytic on
neighborhoods throughout `{z : ℂ | |z.re| < α}`. -/
theorem analyticOnNhd_mellinTransform_of_hardySobolev (α s : ℝ)
    (ω : PontryaginDual M.kerOne) (f : M.HardySobolevSpace α s) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ M.mellinTransform (f : G → ℂ) w ω) {z : ℂ | |z.re| < α} :=
  (M.differentiableOn_mellinTransform_of_hardySobolev α s ω f).analyticOnNhd
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)

end HardySobolevAnalyticity

/-! ### Haar measure normalization scaling -/

section HaarScaling

variable (M : ModulatedGroup G)

omit [BorelSpace G] in
/-- The Fourier–Mellin transform computed against an arbitrary measure `μ` on `G`. -/
def mellinTransformWith (μ : Measure G) (f : G → ℂ) (z : ℂ) (ω : PontryaginDual M.kerOne) : ℂ :=
  ∫ g : G, ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g ∂μ

omit [BorelSpace G] in
/-- Definitional unfolding of `mellinTransformWith`. -/
theorem mellinTransformWith_def (μ : Measure G) (f : G → ℂ) (z : ℂ) (ω : PontryaginDual M.kerOne) :
    M.mellinTransformWith μ f z ω =
      ∫ g : G, ((M.modVal g : ℂ) ^ z) * (ω (M.splitRealHomeo g).1 : ℂ) * f g ∂μ := rfl

@[simp, grind =]
theorem mellinTransformWith_canonicalHaar (f : G → ℂ) (z : ℂ) (ω : PontryaginDual M.kerOne) :
    M.mellinTransformWith M.canonicalHaar f z ω = M.mellinTransform f z ω := rfl

/-- Scaling the canonical Haar measure by a finite nonnegative constant `c : ℝ≥0` scales the
Fourier–Mellin transform by `(c : ℂ)`. -/
theorem mellinTransformWith_smul (c : ℝ≥0) (f : G → ℂ) (z : ℂ) (ω : PontryaginDual M.kerOne) :
    M.mellinTransformWith ((c : ℝ≥0∞) • M.canonicalHaar) f z ω =
      (c : ℂ) * M.mellinTransform f z ω := by
  rw [mellinTransformWith_def, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul,
    mellinTransform_def]

/-- **Haar normalization scaling**: on a second-countable modulated LCA group $G$, for any Haar
measure `μ` on `G`, `M.mellinTransformWith μ f z ω` equals
`((Measure.haarScalarFactor μ M.canonicalHaar : ℝ) : ℂ) * M.mellinTransform f z ω`. -/
theorem mellinTransformWith_haar_eq_haarScalarFactor [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] (f : G → ℂ) (z : ℂ) (ω : PontryaginDual M.kerOne) :
    M.mellinTransformWith μ f z ω =
      ((Measure.haarScalarFactor μ M.canonicalHaar : ℝ) : ℂ) * M.mellinTransform f z ω := by
  have hμ : μ = (Measure.haarScalarFactor μ M.canonicalHaar : ℝ≥0∞) • M.canonicalHaar :=
    Measure.isMulLeftInvariant_eq_smul μ M.canonicalHaar
  conv_lhs => rw [mellinTransformWith_def, hμ, ← mellinTransformWith_def]
  exact M.mellinTransformWith_smul (Measure.haarScalarFactor μ M.canonicalHaar) f z ω

end HaarScaling

/-! ### Concrete non-vacuity computation on the Gaussian witness -/

section NonVacuity

variable (M : ModulatedGroup G)

/-- Explicit evaluation of the Fourier–Mellin transform on the Gaussian-in-`log` function
`M.gaussianFn` at `(0, 1)`: $M_I(f_0)(0, 1) = \sqrt{\pi}$. -/
theorem mellinTransform_gaussianFn_zero_one :
    M.mellinTransform M.gaussianFn 0 1 = (√Real.pi : ℂ) := by
  have hgf : ∀ g : G, M.gaussianFn g = ((Real.exp (-(M.logMod g) ^ 2) : ℝ) : ℂ) := fun _ ↦ rfl
  have heq : (fun g : G ↦ ((M.modVal g : ℂ) ^ (0 : ℂ)) *
      ((1 : PontryaginDual M.kerOne) (M.splitRealHomeo g).1 : ℂ) * M.gaussianFn g) =
      fun g : G ↦ ((Real.exp (-(M.logMod g) ^ 2) : ℝ) : ℂ) := funext fun g ↦ by
    rw [hgf, Complex.cpow_zero, PontryaginDual.one_apply, Circle.coe_one, one_mul, one_mul]
  have hcont : Continuous (fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.pow 2).neg)
  rw [mellinTransform_def, heq, M.integral_comp_logMod hcont.aestronglyMeasurable]
  simp_rw [← Complex.coe_algebraMap, RCLike.algebraMap_eq_ofReal]
  rw [integral_ofReal]; simpa [neg_mul, one_mul, div_one] using congrArg Complex.ofReal
    (integral_gaussian (1 : ℝ))

/-- Explicit evaluation of the Fourier–Mellin transform on the Hardy–Sobolev Gaussian witness
`M.gaussianWitness hα s` at `(0, 1)`: $M_I(f_0)(0, 1) = \sqrt{\pi}$. -/
theorem mellinTransform_gaussianWitness_zero_one {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    M.mellinTransform (M.gaussianWitness hα s : G → ℂ) 0 1 = (√Real.pi : ℂ) := by
  have hgw : M.gaussianWitness hα s = (M.memLp_gaussianFn hα s).toLp M.gaussianFn := rfl
  have hae : (M.gaussianWitness hα s : G → ℂ) =ᵐ[M.canonicalHaar] M.gaussianFn :=
    hgw ▸ (M.memLp_gaussianFn hα s).coeFn_toLp.filter_mono
      (M.canonicalHaar_ac_hardySobolevMeasure α s).ae_le
  rw [M.mellinTransform_congr_ae hae, M.mellinTransform_gaussianFn_zero_one]

/-- Non-vanishing of the Fourier–Mellin transform on the Hardy–Sobolev Gaussian witness at
`(0, 1)` for every `α ≥ 0` and `s : ℝ`. -/
theorem mellinTransform_gaussianWitness_zero_one_ne_zero {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    M.mellinTransform (M.gaussianWitness hα s : G → ℂ) 0 1 ≠ 0 := by
  rw [M.mellinTransform_gaussianWitness_zero_one hα s, Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- Non-vacuity witness on the open strip `{z : ℂ | |z.re| < α}`: for every `α > 0` and
`s : ℝ`, there exist `f : M.HardySobolevSpace α s`, `z` in the open strip, and
`ω : PontryaginDual M.kerOne` such that `M.mellinTransform (f : G → ℂ) z ω ≠ 0`. -/
theorem exists_mellinTransform_ne_zero_of_hardySobolev {α : ℝ} (hα : 0 < α) (s : ℝ) :
    ∃ f : M.HardySobolevSpace α s, ∃ z ∈ {w : ℂ | |w.re| < α},
      ∃ ω : PontryaginDual M.kerOne, M.mellinTransform (f : G → ℂ) z ω ≠ 0 :=
  ⟨M.gaussianWitness hα.le s, 0, by simpa using hα, 1,
    M.mellinTransform_gaussianWitness_zero_one_ne_zero hα.le s⟩

end NonVacuity

end ModulatedGroup

end HarmonicAnalysis
