/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.DePagter
public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import PaperLib.Analysis.Spectral.CompactInvariance

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Spectral Simplicity and Block Multiplicity Additivity on `Lᵖ(μ)`

This module develops the complexification bridge, Schwartz's block upper-triangular multiplicity
additivity lemma, and Schwartz's algebraic simplicity theorem for compact ideal-irreducible
positive operators on real `Lᵖ(μ)` spaces (`1 ≤ p < ∞`, `[SigmaFinite μ]`):

1. **Complexification bridge**: `MeasureTheory.Lp.complexificationLpEquiv` identifies
   `TauCeti.Complexification (Lp ℝ p μ)` with `Lp ℂ p μ` as complex Banach spaces,
   intertwining `T.complexify` with `MeasureTheory.Lp.complexExt T` and giving equality of
   `spectrum`, `gelfandRadius`, `HasAscent`, `algebraicMultiplicity`, and
   `Module.finrank ℂ (Module.End.maxGenEigenspace _ ν)`.
2. **Schwartz (1961) Lemma 11 (block upper-triangular multiplicity additivity)**: for a compact
   operator `T` on a real or complex Banach space, a bounded idempotent `P`, and `Q = 1 - P` with
   `Q ∘L T ∘L P = 0`, the algebraic multiplicity at every nonzero scalar `μ` splits additively:
   `finrank (maxGenEigenspace T μ) =`
   `finrank (maxGenEigenspace (P ∘L T ∘L P) μ) +`
   `finrank (maxGenEigenspace (Q ∘L T ∘L Q) μ)`,
   with corresponding spectral and spectral-radius identities.
3. **Schwartz (1961) Theorem 8 (simplicity of the spectral radius)**: for a compact
   ideal-irreducible positive operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`)
   with `0 < r := gelfandRadius T`, `r` admits a strictly a.e.-positive primal eigenvector `u₀`,
   a strictly positive dual eigenvector `φ₀`, Riesz ascent `HasAscent T.complexify (r : ℂ) 1`,
   and algebraic multiplicity `1`.
4. **Concrete witness**: a 2×2 irreducible witness on
   `Lp ℝ 2 (Measure.count : Measure (Fin 2))` verifying Schwartz simplicity.

## Main declarations

* Complexification bridge:
  - `MeasureTheory.Lp.complexificationLpEquiv`, `MeasureTheory.Lp.complexExt`
  - `MeasureTheory.Lp.spectrum_complexExt`, `MeasureTheory.Lp.gelfandRadius_complexExt`,
    `MeasureTheory.Lp.hasAscent_complexExt_iff`,
    `MeasureTheory.Lp.algebraicMultiplicity_complexExt`,
    `MeasureTheory.Lp.finrank_maxGenEigenspace_complexExt`
* Block upper-triangular multiplicity additivity (Schwartz Lemma 11):
  - `ContinuousLinearMap.finrank_maxGenEigenspace_eq_add_of_comp_eq_zero`
  - `ContinuousLinearMap.mem_spectrum_iff_or_of_comp_eq_zero`
  - `ContinuousLinearMap.gelfandRadius_eq_max_of_comp_eq_zero`
  - `ContinuousLinearMap.finrank_maxGenEigenspace_complexify_eq_add_of_comp_eq_zero`
  - `ContinuousLinearMap.gelfandRadius_eq_max_real_of_comp_eq_zero`
* Algebraic simplicity (Schwartz Theorem 8):
  - `MeasureTheory.Lp.exists_ae_pos_eigenvector_gelfandRadius_of_isIdealIrreducible`
  - `MeasureTheory.Lp.exists_strictlyPos_dualCone_eigenvector_gelfandRadius_of_isIdealIrreducible`
  - `MeasureTheory.Lp.hasAscent_one_gelfandRadius_of_isIdealIrreducible`
  - `MeasureTheory.Lp.algebraicMultiplicity_gelfandRadius_eq_one_of_isIdealIrreducible`
  - `MeasureTheory.Lp.finrank_maxGenEigenspace_gelfandRadius_eq_one_of_isIdealIrreducible`
  - `MeasureTheory.Lp.schwartz_simplicity_of_isIdealIrreducible`
* Concrete witness:
  - `MeasureTheory.Lp.witness_schwartz_simplicity_finTwo`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal BigOperators

private lemma mem_maxGenEigenspace_iff_exists_iteratedKernel {𝕜 G : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {S : G →L[𝕜] G} {ν : 𝕜} {x : G} :
    x ∈ Module.End.maxGenEigenspace S.toLinearMap ν ↔
      ∃ k : ℕ, x ∈ iteratedKernel S ν k := by
  rw [Module.End.mem_maxGenEigenspace]
  exact exists_congr fun k ↦ by
    rw [iteratedKernel_eq_genEigenspace, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]

/-! ### Part 1: Complexification bridge for `Lp` spaces -/

namespace MeasureTheory.Lp

section ComplexificationBridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical `ℂ`-linear topological isomorphism between
`TauCeti.Complexification (Lp ℝ p μ)` and `Lp ℂ p μ`, sending `⟨u, v⟩` to `u + i v`. -/
@[expose]
def complexificationLpEquiv : TauCeti.Complexification (Lp ℝ p μ) ≃L[ℂ] Lp ℂ p μ :=
  let oR := Complex.ofRealCLM.compLpL p μ
  let reL := Complex.reCLM.compLpL p μ
  let imL := Complex.imCLM.compLpL p μ
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun z ↦ oR z.re + Complex.I • oR z.im
      invFun := fun f ↦ ⟨reL f, imL f⟩
      map_add' := fun z w ↦ by
        simp only [TauCeti.Complexification.add_re, TauCeti.Complexification.add_im, map_add,
          smul_add]; abel
      map_smul' := fun c z ↦ by
        dsimp only [RingHom.id_apply]
        rw [TauCeti.Complexification.smul_re, TauCeti.Complexification.smul_im,
          map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_add (c.re • oR z.re - c.im • oR z.im)
            (Complex.I • (c.im • oR z.re + c.re • oR z.im)),
          Lp.coeFn_sub (c.re • oR z.re) (c.im • oR z.im),
          Lp.coeFn_smul Complex.I (c.im • oR z.re + c.re • oR z.im),
          Lp.coeFn_add (c.im • oR z.re) (c.re • oR z.im),
          Lp.coeFn_smul c.re (oR z.re), Lp.coeFn_smul c.im (oR z.im),
          Lp.coeFn_smul c.im (oR z.re), Lp.coeFn_smul c.re (oR z.im),
          Lp.coeFn_smul c (oR z.re + Complex.I • oR z.im),
          Lp.coeFn_add (oR z.re) (Complex.I • oR z.im),
          Lp.coeFn_smul Complex.I (oR z.im)]
          with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        calc (c.re : ℂ) * oR z.re x - (c.im : ℂ) * oR z.im x +
              Complex.I * ((c.im : ℂ) * oR z.re x + (c.re : ℂ) * oR z.im x)
            = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * (oR z.re x + Complex.I * oR z.im x) := by
              linear_combination -((c.im : ℂ) * oR z.im x * Complex.I_sq)
          _ = c * (oR z.re x + Complex.I * oR z.im x) := by rw [Complex.re_add_im c]
      left_inv := fun z ↦ TauCeti.Complexification.ext
        (Lp.ext <| by
          filter_upwards [Complex.reCLM.coeFn_compLpL (p := p) (μ := μ)
              (oR z.re + Complex.I • oR z.im),
            Lp.coeFn_add (oR z.re) (Complex.I • oR z.im), Lp.coeFn_smul Complex.I (oR z.im),
            Complex.ofRealCLM.coeFn_compLpL (p := p) (μ := μ) z.re,
            Complex.ofRealCLM.coeFn_compLpL (p := p) (μ := μ) z.im] with x h1 h2 h3 h4 h5
          change (reL (oR z.re + Complex.I • oR z.im) : Ω → ℝ) x = z.re x
          rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]; simp)
        (Lp.ext <| by
          filter_upwards [Complex.imCLM.coeFn_compLpL (p := p) (μ := μ)
              (oR z.re + Complex.I • oR z.im),
            Lp.coeFn_add (oR z.re) (Complex.I • oR z.im), Lp.coeFn_smul Complex.I (oR z.im),
            Complex.ofRealCLM.coeFn_compLpL (p := p) (μ := μ) z.re,
            Complex.ofRealCLM.coeFn_compLpL (p := p) (μ := μ) z.im] with x h1 h2 h3 h4 h5
          change (imL (oR z.re + Complex.I • oR z.im) : Ω → ℝ) x = z.im x
          rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]; simp)
      right_inv := fun f ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_add (oR (reL f)) (Complex.I • oR (imL f)),
          Lp.coeFn_smul Complex.I (oR (imL f)),
          Complex.ofRealCLM.coeFn_compLpL (p := p) (μ := μ) (reL f),
          Complex.ofRealCLM.coeFn_compLpL (p := p) (μ := μ) (imL f),
          Complex.reCLM.coeFn_compLpL (p := p) (μ := μ) f,
          Complex.imCLM.coeFn_compLpL (p := p) (μ := μ) f] with x h1 h2 h3 h4 h5 h6
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5, h6, mul_comm Complex.I]
        exact Complex.re_add_im (f x) }
    (‖oR‖ + ‖oR‖) (‖reL‖ + ‖imL‖)
    (fun z ↦ by
      calc ‖oR z.re + Complex.I • oR z.im‖
          ≤ ‖oR z.re‖ + ‖oR z.im‖ := by
            simpa [norm_smul, Complex.norm_I] using norm_add_le (oR z.re) (Complex.I • oR z.im)
        _ ≤ ‖oR‖ * ‖z‖ + ‖oR‖ * ‖z‖ := add_le_add
            ((oR.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (TauCeti.Complexification.norm_re_le z) (norm_nonneg _)))
            ((oR.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (TauCeti.Complexification.norm_im_le z) (norm_nonneg _)))
        _ = (‖oR‖ + ‖oR‖) * ‖z‖ := by ring)
    (fun f ↦ by
      calc ‖(⟨reL f, imL f⟩ : TauCeti.Complexification (Lp ℝ p μ))‖
          ≤ ‖reL f‖ + ‖imL f‖ := TauCeti.Complexification.norm_le_norm_re_add_norm_im _
        _ ≤ ‖reL‖ * ‖f‖ + ‖imL‖ * ‖f‖ :=
            add_le_add (reL.le_opNorm f) (imL.le_opNorm f)
        _ = (‖reL‖ + ‖imL‖) * ‖f‖ := by ring)

@[simp] theorem complexificationLpEquiv_apply (z : TauCeti.Complexification (Lp ℝ p μ)) :
    complexificationLpEquiv (p := p) (μ := μ) z =
      Complex.ofRealCLM.compLpL p μ z.re + Complex.I • Complex.ofRealCLM.compLpL p μ z.im := rfl

@[simp] theorem complexificationLpEquiv_symm_re (f : Lp ℂ p μ) :
    ((complexificationLpEquiv (p := p) (μ := μ)).symm f).re = Complex.reCLM.compLpL p μ f := rfl

@[simp] theorem complexificationLpEquiv_symm_im (f : Lp ℂ p μ) :
    ((complexificationLpEquiv (p := p) (μ := μ)).symm f).im = Complex.imCLM.compLpL p μ f := rfl

/-- Complex-linear extension `T_ℂ : Lp ℂ p μ →L[ℂ] Lp ℂ p μ` of
`T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` obtained by conjugating `T.complexify` along
`complexificationLpEquiv`. -/
@[expose]
def complexExt (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  (complexificationLpEquiv (p := p) (μ := μ)).conjContinuousAlgEquiv T.complexify

theorem complexExt_def (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    complexExt T =
      (complexificationLpEquiv (p := p) (μ := μ)).conjContinuousAlgEquiv T.complexify := rfl

@[simp]
theorem complexExt_apply (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (f : Lp ℂ p μ) :
    complexExt T f =
      Complex.ofRealCLM.compLpL p μ (T (Complex.reCLM.compLpL p μ f)) +
        Complex.I • Complex.ofRealCLM.compLpL p μ (T (Complex.imCLM.compLpL p μ f)) := by
  simp [complexExt_def, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]

theorem complexExt_intertwine (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (z : TauCeti.Complexification (Lp ℝ p μ)) :
    complexExt T (complexificationLpEquiv z) = complexificationLpEquiv (T.complexify z) := by
  rw [complexExt_def, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem complexExt_isCompactOperator {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsCompactOperator T) : IsCompactOperator (complexExt T) :=
  (hT.complexify.comp_clm (complexificationLpEquiv (p := p) (μ := μ)).symm.toContinuousLinearMap
    ).clm_comp (complexificationLpEquiv (p := p) (μ := μ)).toContinuousLinearMap

private lemma iteratedKernel_conjContinuousAlgEquiv {𝕜 G H : Type*} [NormedField 𝕜]
    [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G] [Module 𝕜 G]
    [ContinuousSMul 𝕜 G] [TopologicalSpace H] [AddCommGroup H] [IsTopologicalAddGroup H]
    [Module 𝕜 H] [ContinuousSMul 𝕜 H]
    (e : G ≃L[𝕜] H) (S : G →L[𝕜] G) (ν : 𝕜) (k : ℕ) :
    iteratedKernel (e.conjContinuousAlgEquiv S) ν k =
      (iteratedKernel S ν k).map (e.toLinearEquiv : G →ₗ[𝕜] H) := by
  have hshift : shiftedCLM (e.conjContinuousAlgEquiv S) ν ^ k =
      e.conjContinuousAlgEquiv (shiftedCLM S ν ^ k) := by
    rw [show shiftedCLM (e.conjContinuousAlgEquiv S) ν =
        e.conjContinuousAlgEquiv (shiftedCLM S ν) by
      ext y; simp [shiftedCLM_apply, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply],
      map_pow]
  ext y
  rw [mem_iteratedKernel_iff, hshift, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    Submodule.mem_map]
  exact ⟨fun hy ↦ ⟨e.symm y, by
      rw [mem_iteratedKernel_iff]; exact e.injective (by simpa using hy), e.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ by subst hxy; rw [mem_iteratedKernel_iff] at hx; simp [hx]⟩

/-- `complexExt T` and `T.complexify` have identical complex spectra. -/
@[simp] theorem spectrum_complexExt (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    spectrum ℂ (complexExt T) = spectrum ℂ T.complexify :=
  AlgEquiv.spectrum_eq
    (complexificationLpEquiv (p := p) (μ := μ)).conjContinuousAlgEquiv.toAlgEquiv T.complexify

/-- `complexExt T` has the same Gelfand spectral radius as `T`. -/
@[simp] theorem gelfandRadius_complexExt (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    gelfandRadius (complexExt T) = gelfandRadius T := by
  have h := spectrum.spectralRadius_eq_gelfandRadius (complexExt T)
  have h2 := spectralRadius_complexify_eq_gelfandRadius T
  rw [spectralRadius_eq_of_unital, spectrum_complexExt, ← spectralRadius_eq_of_unital, h2] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg T)
    (gelfandRadius_nonneg (complexExt T))).mp h |>.symm

/-- `complexExt T` and `T.complexify` have identical Riesz ascents at every complex scalar `ν`. -/
theorem hasAscent_complexExt_iff (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (ν : ℂ) (α : ℕ) :
    HasAscent (complexExt T) ν α ↔ HasAscent T.complexify ν α := by
  have hsim (k : ℕ) :
      iteratedKernel (complexExt T) ν (k + 1) = iteratedKernel (complexExt T) ν k ↔
        iteratedKernel T.complexify ν (k + 1) = iteratedKernel T.complexify ν k := by
    rw [complexExt_def, iteratedKernel_conjContinuousAlgEquiv,
      iteratedKernel_conjContinuousAlgEquiv]
    exact (Submodule.map_injective_of_injective
      (complexificationLpEquiv (p := p) (μ := μ)).injective).eq_iff
  rw [hasAscent_iff, hasAscent_iff, hsim α]
  exact and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ not_congr (hsim k)

/-- `complexExt T` and `T.complexify` have identical algebraic multiplicities at every order
`α`. -/
@[simp] theorem algebraicMultiplicity_complexExt (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (ν : ℂ)
    (α : ℕ) :
    algebraicMultiplicity (complexExt T) ν α = algebraicMultiplicity T.complexify ν α := by
  rw [algebraicMultiplicity_def, algebraicMultiplicity_def, complexExt_def,
    iteratedKernel_conjContinuousAlgEquiv]
  exact LinearEquiv.finrank_map_eq
    (complexificationLpEquiv (p := p) (μ := μ)).toLinearEquiv _

/-- `complexExt T` and `T.complexify` have equal `finrank` of `Module.End.maxGenEigenspace` at
every complex scalar `ν`. -/
@[simp] theorem finrank_maxGenEigenspace_complexExt (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (ν : ℂ) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (complexExt T).toLinearMap ν) =
      Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap ν) := by
  have hmap : Module.End.maxGenEigenspace (complexExt T).toLinearMap ν =
      (Module.End.maxGenEigenspace T.complexify.toLinearMap ν).map
        ((complexificationLpEquiv (p := p) (μ := μ)).toLinearEquiv : _ →ₗ[ℂ] _) := by
    ext y
    simp only [mem_maxGenEigenspace_iff_exists_iteratedKernel, Submodule.mem_map, complexExt_def,
      iteratedKernel_conjContinuousAlgEquiv]
    exact ⟨fun ⟨k, x, hx, hx_eq⟩ ↦ ⟨x, ⟨k, hx⟩, hx_eq⟩,
      fun ⟨x, ⟨k, hx⟩, hx_eq⟩ ↦ ⟨k, x, hx, hx_eq⟩⟩
  rw [hmap]
  exact LinearEquiv.finrank_map_eq (complexificationLpEquiv (p := p) (μ := μ)).toLinearEquiv _

end ComplexificationBridge

end MeasureTheory.Lp

/-! ### Part 2: Schwartz (1961) Lemma 11 — Block upper-triangular multiplicity additivity -/

namespace ContinuousLinearMap

section BlockUpperTriangular

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] in
private lemma mul_shiftedCLM_pow_of_block {T P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) (hQTP : ((1 : E →L[𝕜] E) - P) ∘L T ∘L P = 0)
    (μ : 𝕜) (k : ℕ) :
    ((1 : E →L[𝕜] E) - P) * shiftedCLM T μ ^ k =
      shiftedCLM (((1 : E →L[𝕜] E) - P) ∘L T ∘L ((1 : E →L[𝕜] E) - P)) μ ^ k *
        ((1 : E →L[𝕜] E) - P) := by
  set Q : E →L[𝕜] E := 1 - P
  have hQQ : Q * Q = Q := by simp only [Q, mul_sub, sub_mul, one_mul, mul_one, hP.eq]; abel
  have hQT : Q * T = Q ∘L T ∘L Q := by
    change Q * T = Q * T * Q
    calc Q * T = Q * T * (P + Q) := by simp [Q]
      _ = Q * T * P + Q * T * Q := mul_add _ _ _
      _ = Q * T * Q := by rw [show Q * T * P = 0 from hQTP, zero_add]
  have hbase : Q * shiftedCLM T μ = shiftedCLM (Q ∘L T ∘L Q) μ * Q := by
    ext x
    have hx : Q (T x) = Q (T (Q x)) := DFunLike.congr_fun hQT x
    have hQQx : Q (Q x) = Q x := DFunLike.congr_fun hQQ x
    simp only [mul_apply_eq_comp, comp_apply, shiftedCLM_apply, map_sub, map_smul]
    rw [hQQx, ← hx]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', ← mul_assoc, hbase, mul_assoc, ih, ← mul_assoc]

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] in
private lemma shiftedCLM_pow_mul_of_block {T P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) (hQTP : ((1 : E →L[𝕜] E) - P) ∘L T ∘L P = 0)
    (μ : 𝕜) (k : ℕ) :
    shiftedCLM T μ ^ k * P = shiftedCLM (P ∘L T ∘L P) μ ^ k * P := by
  have hTP : T * P = P ∘L T ∘L P := by
    have h1 : ((1 : E →L[𝕜] E) - P) * T * P = 0 := hQTP
    rwa [sub_mul, one_mul, sub_mul, sub_eq_zero] at h1
  have hcommP : Commute (shiftedCLM (P ∘L T ∘L P) μ) P := by
    rw [commute_iff_eq]; ext x
    have hPx : P (P x) = P x := DFunLike.congr_fun hP.eq x
    have hPTPx : P (P (T (P x))) = P (T (P x)) := DFunLike.congr_fun hP.eq (T (P x))
    simp only [mul_apply_eq_comp, comp_apply, shiftedCLM_apply, map_sub, map_smul]
    rw [hPx, hPTPx]
  have hbase : shiftedCLM T μ * P = shiftedCLM (P ∘L T ∘L P) μ * P := by
    ext x
    have hx : T (P x) = P (T (P x)) := DFunLike.congr_fun hTP x
    have hPx : P (P x) = P x := DFunLike.congr_fun hP.eq x
    simp only [mul_apply_eq_comp, comp_apply, shiftedCLM_apply]; rw [hPx, ← hx]
  induction k with
  | zero => simp
  | succ k ih =>
    calc shiftedCLM T μ ^ (k + 1) * P = shiftedCLM T μ * (shiftedCLM T μ ^ k * P) := by
          rw [pow_succ', mul_assoc]
      _ = (shiftedCLM T μ * P) * shiftedCLM (P ∘L T ∘L P) μ ^ k := by
          rw [ih, (hcommP.pow_left k).eq, mul_assoc]
      _ = shiftedCLM (P ∘L T ∘L P) μ ^ (k + 1) * P := by
          rw [hbase, mul_assoc, ← (hcommP.pow_left k).eq, ← mul_assoc, ← pow_succ']

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] in
private lemma apply_compl_eq_zero_of_mem_maxGenEigenspace_compress {T P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) {μ : 𝕜} (hμ : μ ≠ 0) {x : E}
    (hx : x ∈ Module.End.maxGenEigenspace (P ∘L T ∘L P).toLinearMap μ) :
    ((1 : E →L[𝕜] E) - P) x = 0 ∧ P x = x := by
  set Q : E →L[𝕜] E := 1 - P
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP.eq]
  obtain ⟨k, hk⟩ := mem_maxGenEigenspace_iff_exists_iteratedKernel.mp hx
  have h1 : Q * shiftedCLM (P ∘L T ∘L P) μ = μ • Q := by
    ext v; have hQPv : Q (P (T (P v))) = 0 := DFunLike.congr_fun hQP (T (P v))
    simp only [mul_apply_eq_comp, comp_apply, shiftedCLM_apply, map_sub, map_smul, smul_apply,
      hQPv, sub_zero]
  have hpow : ∀ n : ℕ, Q * shiftedCLM (P ∘L T ∘L P) μ ^ n = (μ ^ n) • Q := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h1, smul_smul, pow_succ]
  have hQx : (μ ^ k) • Q x = 0 := by
    have h := DFunLike.congr_fun (hpow k) x
    rw [mul_apply_eq_comp, mem_iteratedKernel_iff.mp hk, map_zero, smul_apply] at h; exact h.symm
  have hQ0 : Q x = 0 := (smul_eq_zero.mp hQx).resolve_left (pow_ne_zero k hμ)
  exact ⟨hQ0, (sub_eq_zero.mp (by simpa [Q] using hQ0)).symm⟩

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] in
private def blockMaxGenMap {T P : E →L[𝕜] E} (hP : IsIdempotentElem P)
    (hQTP : ((1 : E →L[𝕜] E) - P) ∘L T ∘L P = 0) (μ : 𝕜) :
    Module.End.maxGenEigenspace T.toLinearMap μ →ₗ[𝕜]
      Module.End.maxGenEigenspace
        (((1 : E →L[𝕜] E) - P) ∘L T ∘L ((1 : E →L[𝕜] E) - P)).toLinearMap μ where
  toFun x := ⟨((1 : E →L[𝕜] E) - P) x.1, by
    obtain ⟨k, hk⟩ := mem_maxGenEigenspace_iff_exists_iteratedKernel.mp x.2
    refine mem_maxGenEigenspace_iff_exists_iteratedKernel.mpr ⟨k, ?_⟩
    rw [mem_iteratedKernel_iff] at hk ⊢
    have h := DFunLike.congr_fun (mul_shiftedCLM_pow_of_block hP hQTP μ k) x.1
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hk, map_zero] at h; exact h.symm⟩
  map_add' x y := Subtype.ext (map_add ((1 : E →L[𝕜] E) - P) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul ((1 : E →L[𝕜] E) - P) c x.1)

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] in
private lemma finrank_ker_blockMaxGenMap {T P : E →L[𝕜] E} (hP : IsIdempotentElem P)
    (hQTP : ((1 : E →L[𝕜] E) - P) ∘L T ∘L P = 0) {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (LinearMap.ker (blockMaxGenMap hP hQTP μ)) =
      Module.finrank 𝕜 (Module.End.maxGenEigenspace (P ∘L T ∘L P).toLinearMap μ) := by
  have hmap :
      (LinearMap.ker (blockMaxGenMap hP hQTP μ)).map
          (Module.End.maxGenEigenspace T.toLinearMap μ).subtype =
        Module.End.maxGenEigenspace (P ∘L T ∘L P).toLinearMap μ := by
    ext x
    simp only [Submodule.mem_map, Submodule.coe_subtype, LinearMap.mem_ker, Subtype.exists,
      exists_and_right, exists_eq_right]
    refine ⟨fun ⟨hx, hQx⟩ ↦ ?_, fun hx ↦ ⟨?_, Subtype.ext
        (apply_compl_eq_zero_of_mem_maxGenEigenspace_compress hP hμ hx).1⟩⟩
    · have hQx' : ((1 : E →L[𝕜] E) - P) x = 0 := congrArg Subtype.val hQx
      have hPx : P x = x := (sub_eq_zero.mp (by simpa using hQx')).symm
      obtain ⟨k, hk⟩ := mem_maxGenEigenspace_iff_exists_iteratedKernel.mp hx
      refine mem_maxGenEigenspace_iff_exists_iteratedKernel.mpr ⟨k, ?_⟩
      rw [mem_iteratedKernel_iff] at hk ⊢
      have h := DFunLike.congr_fun (shiftedCLM_pow_mul_of_block hP hQTP μ k) x
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hPx] at h; exact h.symm.trans hk
    · have hPx := (apply_compl_eq_zero_of_mem_maxGenEigenspace_compress hP hμ hx).2
      obtain ⟨k, hk⟩ := mem_maxGenEigenspace_iff_exists_iteratedKernel.mp hx
      refine mem_maxGenEigenspace_iff_exists_iteratedKernel.mpr ⟨k, ?_⟩
      rw [mem_iteratedKernel_iff] at hk ⊢
      have h := DFunLike.congr_fun (shiftedCLM_pow_mul_of_block hP hQTP μ k) x
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hPx] at h; exact h.trans hk
  rw [← hmap, Submodule.finrank_map_subtype_eq]

omit [CompleteSpace E] in
private lemma blockMaxGenMap_surjective {T P : E →L[𝕜] E} (hT : IsCompactOperator T)
    (hP : IsIdempotentElem P) (hQTP : ((1 : E →L[𝕜] E) - P) ∘L T ∘L P = 0)
    {μ : 𝕜} (hμ : μ ≠ 0) :
    Function.Surjective (blockMaxGenMap hP hQTP μ) := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  set Q : E →L[𝕜] E := 1 - P; set TP : E →L[𝕜] E := P ∘L T ∘L P
  have hQ : IsIdempotentElem Q := by
    rw [IsIdempotentElem]; simp only [Q, mul_sub, sub_mul, one_mul, mul_one, hP.eq]; abel
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP.eq]
  have hTP_comp : IsCompactOperator TP := (hT.comp_clm P).clm_comp P
  rintro ⟨y, hy⟩
  have hyPQ : P y = 0 ∧ Q y = y := by
    have h1P : (1 : E →L[𝕜] E) - Q = P := by simp [Q]
    simpa [h1P] using apply_compl_eq_zero_of_mem_maxGenEigenspace_compress hQ hμ hy
  obtain ⟨k, hk⟩ := mem_maxGenEigenspace_iff_exists_iteratedKernel.mp hy
  set z : E := (shiftedCLM T μ ^ k) y
  have hPz : P z = z := by
    have h := DFunLike.congr_fun (mul_shiftedCLM_pow_of_block hP hQTP μ k) y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hyPQ.2] at h
    exact (sub_eq_zero.mp (by simpa [Q] using h.trans (mem_iteratedKernel_iff.mp hk))).symm
  obtain ⟨p, hp_stable, hp_compl⟩ := hTP_comp.exists_stable_ker_range_pow_sub_smul hμ
  have hker_eq (n : ℕ) :
      LinearMap.ker (((TP - μ • (1 : E →L[𝕜] E) : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ n) =
        iteratedKernel TP μ n := by
    rw [iteratedKernel_eq_genEigenspace, Module.End.genEigenspace_nat]; rfl
  have hrange_eq (n : ℕ) :
      LinearMap.range
          (((TP - μ • (1 : E →L[𝕜] E) : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ n) =
        LinearMap.range ((shiftedCLM TP μ ^ n : E →L[𝕜] E) : E →ₗ[𝕜] E) := by
    have hneg : ((TP - μ • (1 : E →L[𝕜] E) : E →L[𝕜] E) : E →ₗ[𝕜] E) =
        (-1 : 𝕜) • (shiftedCLM TP μ : E →ₗ[𝕜] E) := by
      ext v; simp [shiftedCLM_apply, sub_eq_add_neg, add_comm]
    rw [hneg, smul_pow, LinearMap.range_smul _ _ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)),
      ← toLinearMap_pow]
  obtain ⟨z₁, hz₁, z₂, hz₂, hzz⟩ := Submodule.mem_sup.mp
    (show z ∈
        LinearMap.ker
          (((TP - μ • (1 : E →L[𝕜] E) : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ p) ⊔
        LinearMap.range
          (((TP - μ • (1 : E →L[𝕜] E) : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ p) by
      rw [hp_compl.isCompl.codisjoint.eq_top]; trivial)
  rw [hker_eq p] at hz₁
  have hz₁_P : P z₁ = z₁ :=
    (apply_compl_eq_zero_of_mem_maxGenEigenspace_compress hP hμ
      (mem_maxGenEigenspace_iff_exists_iteratedKernel.mpr ⟨p, hz₁⟩)).2
  have hz₂_P : P z₂ = z₂ := by
    have h1 : P (z₁ + z₂) = z₁ + z₂ := hzz.symm ▸ hPz
    rw [map_add, hz₁_P] at h1; exact add_left_cancel h1
  rw [← (hp_stable (k + p) (Nat.le_add_left p k)).2, hrange_eq (k + p)] at hz₂
  obtain ⟨w, hw⟩ := hz₂; change (shiftedCLM TP μ ^ (k + p)) w = z₂ at hw
  set u : E := -P ((shiftedCLM TP μ ^ p) w)
  have hPu : P u = u := by
    simpa [u] using congrArg Neg.neg (DFunLike.congr_fun hP.eq ((shiftedCLM TP μ ^ p) w))
  have hQu : Q u = 0 := by
    simpa [u] using neg_eq_zero.mpr (DFunLike.congr_fun hQP ((shiftedCLM TP μ ^ p) w))
  have hcommP : Commute P (shiftedCLM TP μ) := by
    rw [commute_iff_eq]; ext v
    have hPv : P (P v) = P v := DFunLike.congr_fun hP.eq v
    have hPTPv : P (P (T (P v))) = P (T (P v)) := DFunLike.congr_fun hP.eq (T (P v))
    simp only [mul_apply_eq_comp, comp_apply, shiftedCLM_apply, map_sub, map_smul, TP]
    rw [hPv, hPTPv]
  have hSu : (shiftedCLM T μ ^ k) u = -z₂ := by
    have h1 := DFunLike.congr_fun (shiftedCLM_pow_mul_of_block hP hQTP μ k) u
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hPu] at h1; rw [h1]
    calc (shiftedCLM TP μ ^ k) (-P ((shiftedCLM TP μ ^ p) w))
        = -((shiftedCLM TP μ ^ k * P) ((shiftedCLM TP μ ^ p) w)) := by rw [map_neg]; rfl
      _ = -((P * shiftedCLM TP μ ^ k) ((shiftedCLM TP μ ^ p) w)) := by
          rw [(hcommP.pow_right k).eq]
      _ = -P ((shiftedCLM TP μ ^ (k + p)) w) := by
          rw [mul_apply_eq_comp, pow_add, mul_apply_eq_comp]
      _ = -z₂ := by rw [hw, hz₂_P]
  have hyuV : y + u ∈ Module.End.maxGenEigenspace T.toLinearMap μ := by
    refine mem_maxGenEigenspace_iff_exists_iteratedKernel.mpr ⟨p + k, ?_⟩
    rw [mem_iteratedKernel_iff, pow_add, mul_apply_eq_comp, map_add, hSu,
      show z + -z₂ = z₁ by rw [← hzz]; abel]
    have h1 := DFunLike.congr_fun (shiftedCLM_pow_mul_of_block hP hQTP μ p) z₁
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hz₁_P] at h1
    exact h1.trans (mem_iteratedKernel_iff.mp hz₁)
  refine ⟨⟨y + u, hyuV⟩, Subtype.ext ?_⟩
  change Q (y + u) = y; rw [map_add, hyPQ.2, hQu, add_zero]

omit [CompleteSpace E] in
/-- **Schwartz (1961) Lemma 11 (block upper-triangular multiplicity additivity)**: for a compact
operator `T : E →L[𝕜] E` on a real or complex Banach space, a bounded idempotent
`P : E →L[𝕜] E` with `Q := 1 - P` and `Q ∘L T ∘L P = 0`, and every nonzero scalar
`μ ≠ 0`, `Module.End.maxGenEigenspace T.toLinearMap μ` equals the sum of the dimensions for the
diagonal compressions `P ∘L T ∘L P` and `Q ∘L T ∘L Q`. -/
theorem finrank_maxGenEigenspace_eq_add_of_comp_eq_zero {T P : E →L[𝕜] E}
    (hT : IsCompactOperator T) (hP : IsIdempotentElem P)
    (hQTP : ((1 : E →L[𝕜] E) - P) ∘L T ∘L P = 0) {μ : 𝕜} (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (Module.End.maxGenEigenspace T.toLinearMap μ) =
      Module.finrank 𝕜 (Module.End.maxGenEigenspace (P ∘L T ∘L P).toLinearMap μ) +
        Module.finrank 𝕜
          (Module.End.maxGenEigenspace
            (((1 : E →L[𝕜] E) - P) ∘L T ∘L
              ((1 : E →L[𝕜] E) - P)).toLinearMap μ) := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hT hμ
  have _ : FiniteDimensional 𝕜 (Module.End.maxGenEigenspace T.toLinearMap μ) := by
    rw [hα.maxGenEigenspace_eq_iteratedKernel]
    exact finiteDimensional_iteratedKernel_of_isCompactOperator hT hμ α
  have hdim := LinearMap.finrank_range_add_finrank_ker (blockMaxGenMap hP hQTP μ)
  rw [LinearMap.range_eq_top.mpr (blockMaxGenMap_surjective hT hP hQTP hμ), finrank_top,
    finrank_ker_blockMaxGenMap hP hQTP hμ, add_comm] at hdim
  exact hdim.symm

/-- For a compact operator `T : E →L[𝕜] E` and a nonzero scalar `μ`, `μ ∈ spectrum 𝕜 T`
iff `Module.finrank 𝕜 (Module.End.maxGenEigenspace T.toLinearMap μ) ≠ 0`. -/
theorem mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero {T : E →L[𝕜] E}
    (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    μ ∈ spectrum 𝕜 T ↔
      Module.finrank 𝕜 (Module.End.maxGenEigenspace T.toLinearMap μ) ≠ 0 := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hT hμ
  have _ : FiniteDimensional 𝕜 (Module.End.maxGenEigenspace T.toLinearMap μ) := by
    rw [hα.maxGenEigenspace_eq_iteratedKernel]
    exact finiteDimensional_iteratedKernel_of_isCompactOperator hT hμ α
  rw [← IsCompactOperator.hasEigenvalue_iff_mem_spectrum hT hμ, Module.End.HasEigenvalue, ne_eq,
    Submodule.finrank_eq_zero.not]
  refine ⟨fun hne hbot ↦ hne (le_antisymm (hbot ▸ fun x hx ↦
    (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by
      simpa [Module.End.mem_eigenspace_iff, sub_eq_zero] using hx⟩) bot_le),
    fun hne hbot ↦ hne ?_⟩
  have hiter1 : iteratedKernel T μ 1 = ⊥ := by
    rw [← generalizedEigenspace_def, generalizedEigenspace_one_eq_eigenspace]; exact hbot
  have hα0 : α = 0 := hα.unique
    ⟨by rw [hiter1, iteratedKernel_zero], fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  rw [hα.maxGenEigenspace_eq_iteratedKernel, hα0, iteratedKernel_zero]

/-- For a compact operator `T` and block upper-triangular splitting `Q ∘L T ∘L P = 0`
(`Q = 1 - P`), every nonzero spectral value belongs to `spectrum 𝕜 T` iff it belongs to
`spectrum 𝕜 (P ∘L T ∘L P)` or `spectrum 𝕜 (Q ∘L T ∘L Q)`. -/
theorem mem_spectrum_iff_or_of_comp_eq_zero {T P : E →L[𝕜] E}
    (hT : IsCompactOperator T) (hP : IsIdempotentElem P)
    (hQTP : ((1 : E →L[𝕜] E) - P) ∘L T ∘L P = 0) {μ : 𝕜} (hμ : μ ≠ 0) :
    μ ∈ spectrum 𝕜 T ↔
      μ ∈ spectrum 𝕜 (P ∘L T ∘L P) ∨
        μ ∈ spectrum 𝕜
          (((1 : E →L[𝕜] E) - P) ∘L T ∘L ((1 : E →L[𝕜] E) - P)) := by
  rw [mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero hT hμ,
    mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero ((hT.comp_clm P).clm_comp P) hμ,
    mem_spectrum_iff_finrank_maxGenEigenspace_ne_zero
      ((hT.comp_clm ((1 : E →L[𝕜] E) - P)).clm_comp ((1 : E →L[𝕜] E) - P)) hμ,
    finrank_maxGenEigenspace_eq_add_of_comp_eq_zero hT hP hQTP hμ]
  omega

end BlockUpperTriangular

section BlockGelfandRadius

private lemma complexify_block_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (hQTP : ((1 : E →L[ℝ] E) - P) ∘L T ∘L P = 0) :
    IsIdempotentElem P.complexify ∧
      ((1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) - P.complexify =
        ((1 : E →L[ℝ] E) - P).complexify) ∧
      ((1 : TauCeti.Complexification E →L[ℂ] _) - P.complexify) ∘L
        T.complexify ∘L P.complexify = 0 := by
  have hPc : IsIdempotentElem P.complexify := by
    rw [IsIdempotentElem, mul_def, ← complexify_comp, ← mul_def, hP.eq]
  have hQeq : (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) - P.complexify =
      ((1 : E →L[ℝ] E) - P).complexify := by
    rw [complexify_sub]; congr 1; exact (complexify_id (X := E)).symm
  have hQTPc : ((1 : TauCeti.Complexification E →L[ℂ] _) - P.complexify) ∘L
      T.complexify ∘L P.complexify = 0 := by
    rw [hQeq, ← complexify_comp, ← complexify_comp, hQTP, complexify_zero]
  exact ⟨hPc, hQeq, hQTPc⟩

/-- For a compact operator `T` on a complex Banach space and a block upper-triangular splitting
`Q ∘L T ∘L P = 0` (`Q = 1 - P`), `gelfandRadius T` equals the maximum of the Gelfand radii of
the two diagonal blocks `P ∘L T ∘L P` and `Q ∘L T ∘L Q`. -/
theorem gelfandRadius_eq_max_of_comp_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T P : E →L[ℂ] E} (hT : IsCompactOperator T)
    (hP : IsIdempotentElem P) (hQTP : ((1 : E →L[ℂ] E) - P) ∘L T ∘L P = 0) :
    gelfandRadius T =
      max (gelfandRadius (P ∘L T ∘L P))
        (gelfandRadius (((1 : E →L[ℂ] E) - P) ∘L T ∘L ((1 : E →L[ℂ] E) - P))) := by
  set Q : E →L[ℂ] E := 1 - P
  have hsr : spectralRadius ℂ T =
      max (spectralRadius ℂ (P ∘L T ∘L P)) (spectralRadius ℂ (Q ∘L T ∘L Q)) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (max_le (iSup₂_le fun μ hμ ↦ ?_)
        (iSup₂_le fun μ hμ ↦ ?_))
    · by_cases hμ0 : μ = 0
      · simp [hμ0]
      · rcases (mem_spectrum_iff_or_of_comp_eq_zero hT hP hQTP hμ0).mp hμ with h1 | h2
        · exact le_max_of_le_left (le_iSup₂_of_le μ h1 le_rfl)
        · exact le_max_of_le_right (le_iSup₂_of_le μ h2 le_rfl)
    · by_cases hμ0 : μ = 0
      · simp [hμ0]
      · exact le_iSup₂_of_le μ
          ((mem_spectrum_iff_or_of_comp_eq_zero hT hP hQTP hμ0).mpr (Or.inl hμ)) le_rfl
    · by_cases hμ0 : μ = 0
      · simp [hμ0]
      · exact le_iSup₂_of_le μ
          ((mem_spectrum_iff_or_of_comp_eq_zero hT hP hQTP hμ0).mpr (Or.inr hμ)) le_rfl
  rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius,
    spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_max] at hsr
  exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg T)
    (le_max_of_le_left (gelfandRadius_nonneg _))).mp hsr

/-- Real Banach space complexified version of Schwartz Lemma 11. -/
theorem finrank_maxGenEigenspace_complexify_eq_add_of_comp_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T P : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hP : IsIdempotentElem P)
    (hQTP : ((1 : E →L[ℝ] E) - P) ∘L T ∘L P = 0) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap μ) =
      Module.finrank ℂ (Module.End.maxGenEigenspace (P ∘L T ∘L P).complexify.toLinearMap μ) +
        Module.finrank ℂ
          (Module.End.maxGenEigenspace
            (((1 : E →L[ℝ] E) - P) ∘L T ∘L ((1 : E →L[ℝ] E) - P)).complexify.toLinearMap
            μ) := by
  obtain ⟨hPc, hQeq, hQTPc⟩ := complexify_block_data hP hQTP
  have h := finrank_maxGenEigenspace_eq_add_of_comp_eq_zero hT.complexify hPc hQTPc hμ
  rwa [hQeq, ← complexify_comp, ← complexify_comp, ← complexify_comp,
    ← complexify_comp] at h

/-- Real Banach space Gelfand spectral radius splitting under block upper-triangular invariance. -/
theorem gelfandRadius_eq_max_real_of_comp_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T P : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hP : IsIdempotentElem P)
    (hQTP : ((1 : E →L[ℝ] E) - P) ∘L T ∘L P = 0) :
    gelfandRadius T =
      max (gelfandRadius (P ∘L T ∘L P))
        (gelfandRadius (((1 : E →L[ℝ] E) - P) ∘L T ∘L ((1 : E →L[ℝ] E) - P))) := by
  obtain ⟨hPc, hQeq, hQTPc⟩ := complexify_block_data hP hQTP
  have h := gelfandRadius_eq_max_of_comp_eq_zero hT.complexify hPc hQTPc
  rw [hQeq, ← complexify_comp, ← complexify_comp, ← complexify_comp, ← complexify_comp] at h
  simpa only [gelfandRadius_complexify] using h

end BlockGelfandRadius

end ContinuousLinearMap

/-! ### Part 3: Schwartz (1961) Theorem 8 — Algebraic simplicity of the spectral radius -/

namespace MeasureTheory.Lp

section SchwartzSimplicity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma isIdempotentElem_mulOp_linftyIndicator {A : Set Ω} (hA : MeasurableSet A) :
    IsIdempotentElem (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)) := by
  rw [IsIdempotentElem, ← Lp.mulOp_mul]; congr 1; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_mul (TauCeti.linftyIndicator μ A hA) (TauCeti.linftyIndicator μ A hA),
    TauCeti.coeFn_linftyIndicator (μ := μ) hA] with x hm hAx
  rw [hm, Pi.mul_apply, hAx]; by_cases hx : x ∈ A <;> simp [hx]

private lemma one_sub_mulOp_linftyIndicator {A : Set Ω} (hA : MeasurableSet A) :
    (1 : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) -
        Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) =
      Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl) := by
  rw [← Lp.mulOp_one, ← Lp.mulOp_sub]; congr 1; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (1 : Lp ℝ ∞ μ) (TauCeti.linftyIndicator μ A hA),
    Lp.coeFn_one (E := ℝ) (μ := μ), TauCeti.coeFn_linftyIndicator (μ := μ) hA,
    TauCeti.coeFn_linftyIndicator (μ := μ) hA.compl] with x hs h1 hA1 hAc1
  rw [hs, Pi.sub_apply, h1, hA1, hAc1]; by_cases hx : x ∈ A <;> simp [hx]

private lemma mulOp_linftyIndicator_inter {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ (A ∩ B) (hA.inter hB)) =
      Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) ∘L
        Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ B hB) := by
  rw [Lp.mulOp_comp_mulOp]; congr 1; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_mul (TauCeti.linftyIndicator μ A hA) (TauCeti.linftyIndicator μ B hB),
    TauCeti.coeFn_linftyIndicator (μ := μ) (hA.inter hB),
    TauCeti.coeFn_linftyIndicator (μ := μ) hA,
    TauCeti.coeFn_linftyIndicator (μ := μ) hB] with x hm hAB hAx hBx
  rw [hm, Pi.mul_apply, hAB, hAx, hBx]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

private lemma mulOp_linftyIndicator_eq_zero_of_disjoint {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) ∘L
        Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ B hB) = 0 := by
  have heq : TauCeti.linftyIndicator μ (A ∩ B) (hA.inter hB) = 0 :=
    TauCeti.linftyIndicator_of_measure_eq_zero (hA.inter hB) (by rw [hdisj.inter_eq, measure_empty])
  rw [← mulOp_linftyIndicator_inter hA hB, heq, Lp.mulOp_zero]

private lemma abs_apply_le_of_isPositiveLinearMap {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsPositiveLinearMap T) (f : Lp ℝ p μ) : |T f| ≤ T |f| :=
  sup_le (hT.monotone (le_abs_self f)) (map_neg T f ▸ hT.monotone (neg_le_abs f))

omit [Fact (1 ≤ p)] in
private lemma ae_pos_ne_zero {u : Lp ℝ p μ} (hu_pos : ∀ᵐ x ∂μ, 0 < u x)
    (hnt : Nontrivial (Lp ℝ p μ)) : u ≠ 0 := fun h0 ↦ by
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hu_pos, h0 ▸ Lp.coeFn_zero ℝ p μ] with x hx h0x
    rw [h0x, Pi.zero_apply] at hx; exact lt_irrefl 0 hx
  have hμ0 : μ Set.univ = 0 := by simpa using ae_iff.mp hfalse
  have : Subsingleton (Lp ℝ p μ) := ⟨fun f g ↦ Lp.ext <| by
    rw [Filter.EventuallyEq, ae_iff]; exact measure_mono_null (Set.subset_univ _) hμ0⟩
  exact false_of_nontrivial_of_subsingleton (Lp ℝ p μ)

private lemma ae_zero_of_isIdealIrreducible_of_mem_ideal {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    [SigmaFinite μ] (hp : p ≠ ∞) (hT_irr : IsIdealIrreducible T)
    {u : Lp ℝ p μ} (hu0 : 0 ≤ u) (hu_ne : u ≠ 0) (huT : T u ≤ gelfandRadius T • u) :
    ∀ᵐ x ∂μ, 0 < u x := by
  let J : Submodule ℝ (Lp ℝ p μ) :=
    { carrier := {g : Lp ℝ p μ | ∀ᵐ x ∂μ, u x = 0 → g x = 0}
      zero_mem' := by filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx _; exact hx
      add_mem' := fun {f g} hf hg ↦ by
        filter_upwards [hf, hg, Lp.coeFn_add f g] with x hfx hgx hadd hx0
        rw [hadd, Pi.add_apply, hfx hx0, hgx hx0, add_zero]
      smul_mem' := fun c {f} hf ↦ by
        filter_upwards [hf, Lp.coeFn_smul c f] with x hfx hsmul hx0
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hfx hx0, mul_zero] }
  have hJ_ideal : IsLatticeIdeal J := (isLatticeIdeal_iff J).mpr fun f g hg hfg ↦ by
    rw [← Lp.coeFn_le] at hfg
    filter_upwards [hg, hfg, Lp.coeFn_abs f, Lp.coeFn_abs g] with x hgx hle hfa hga hx0
    rw [hfa, hga, hgx hx0, abs_zero] at hle; exact abs_nonpos_iff.mp hle
  let Z : Set Ω := {x | (Lp.aestronglyMeasurable u).mk u x = 0}
  have hZ : MeasurableSet Z :=
    (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  have hJ_closed : IsClosed (J : Set (Lp ℝ p μ)) := by
    have hpre : (J : Set (Lp ℝ p μ)) =
        (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Z hZ)) ⁻¹' {0} := by
      ext g
      have hmk : ∀ᵐ x ∂μ, x ∈ Z ↔ u x = 0 :=
        (Lp.aestronglyMeasurable u).ae_eq_mk.mono fun x hx ↦ by simp [Z, ← hx]
      rw [Set.mem_preimage, Set.mem_singleton_iff, Lp.ext_iff]
      refine ⟨fun hg ↦ ?_, fun h0 ↦ ?_⟩
      · filter_upwards [Lp.coeFn_mulOp (TauCeti.linftyIndicator μ Z hZ) g,
          TauCeti.coeFn_linftyIndicator (μ := μ) hZ, Lp.coeFn_zero ℝ p μ, hg, hmk]
          with x h1 h2 h3 hgx hmkx
        change (Lp.mulOp (TauCeti.linftyIndicator μ Z hZ) g : Ω → ℝ) x = (0 : Lp ℝ p μ) x
        rw [h1, h2, h3, Pi.zero_apply, smul_eq_mul]
        by_cases hx : x ∈ Z <;> simp [hx, fun h ↦ hgx (hmkx.mp h)]
      · filter_upwards [h0, Lp.coeFn_mulOp (TauCeti.linftyIndicator μ Z hZ) g,
          TauCeti.coeFn_linftyIndicator (μ := μ) hZ, Lp.coeFn_zero ℝ p μ, hmk]
          with x hx0 h1 h2 h3 hmkx hu_x
        change (Lp.mulOp (TauCeti.linftyIndicator μ Z hZ) g : Ω → ℝ) x =
          (0 : Lp ℝ p μ) x at hx0
        rw [h1, h2, Set.indicator_of_mem (hmkx.mpr hu_x), Pi.one_apply, one_smul, h3,
          Pi.zero_apply] at hx0
        exact hx0
    rw [hpre]; exact isClosed_singleton.preimage (Lp.mulOp _).continuous
  have hJ_maps : Set.MapsTo T J J := fun g hg ↦ by
    change ∀ᵐ x ∂μ, u x = 0 → T g x = 0
    have hsupp : ∀ᵐ x ∂μ, u x = 0 → |g| x = 0 := by
      filter_upwards [hg, Lp.coeFn_abs g] with x hgx hga hx0; rw [hga, hgx hx0, abs_zero]
    let v : ℕ → Lp ℝ p μ := fun n ↦ |g| ⊓ ((n : ℝ) • u)
    have hv_tendsto : Tendsto (fun n : ℕ ↦ v n) atTop (𝓝 |g|) := by
      have h_ae_v : ∀ n : ℕ,
          (v n : Ω → ℝ) =ᵐ[μ] fun x ↦ min (|g| x) ((n : ℝ) * u x) := fun n ↦ by
        filter_upwards [Lp.coeFn_inf |g| ((n : ℝ) • u), Lp.coeFn_smul (n : ℝ) u]
          with x h1 h2
        rw [h1, Pi.inf_apply, h2, Pi.smul_apply, smul_eq_mul]
      have htend :
          ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (v n : Ω → ℝ) x) atTop (𝓝 (|g| x)) := by
        filter_upwards [ae_all_iff.mpr h_ae_v, (Lp.coeFn_nonneg u).mpr hu0, hsupp]
          with x hvx hux hsx
        refine tendsto_atTop_of_eventually_const
          (i₀ := Nat.ceil (|g| x / u x) + 1) fun n hn ↦ ?_
        rw [hvx n]
        rcases eq_or_lt_of_le hux with h0 | hpos
        · simp [← h0, hsx h0.symm]
        · exact min_eq_left ((div_le_iff₀ hpos).mp ((Nat.le_ceil _).trans
            (by exact_mod_cast (by omega : Nat.ceil (|g| x / u x) ≤ n))))
      have hdom : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ,
          ‖(v n : Ω → ℝ) x - |g| x‖ₑ ≤ (1 : ℝ≥0) * ‖|g| x‖ₑ :=
        Eventually.of_forall fun n ↦ by
          filter_upwards [h_ae_v n, (Lp.coeFn_nonneg |g|).mpr (abs_nonneg g),
            (Lp.coeFn_nonneg u).mpr hu0] with x hvx hgx hux
          rw [hvx, ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs,
            Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have hmin0 : 0 ≤ min (|g| x) ((n : ℝ) * u x) :=
            le_min hgx (mul_nonneg (Nat.cast_nonneg n) hux)
          rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _)), abs_of_nonneg hgx]; linarith
      have heLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp
        (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable (v n)) (Lp.memLp |g|) hdom htend
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp).congr'
          (Eventually.of_forall fun n ↦ ?_)
      simp only [Function.comp_def, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub (v n) |g|).symm)
    have hTvn_mem : ∀ n : ℕ, T (v n) ∈ J := fun n ↦ by
      have h0 : 0 ≤ T (v n) :=
        hT_irr.1 (le_inf (abs_nonneg g) (smul_nonneg (Nat.cast_nonneg n) hu0))
      have hle : T (v n) ≤ ((n : ℝ) * gelfandRadius T) • u :=
        (hT_irr.1.monotone inf_le_right).trans
          (by
            rw [map_smul, ← smul_smul]
            exact smul_le_smul_of_nonneg_left huT (Nat.cast_nonneg n))
      filter_upwards [(Lp.coeFn_nonneg (T (v n))).mpr h0, (Lp.coeFn_le _ _).mpr hle,
        Lp.coeFn_smul ((n : ℝ) * gelfandRadius T) u] with x h1 h2 h3 hx0
      rw [h3, Pi.smul_apply, smul_eq_mul, hx0, mul_zero] at h2; exact le_antisymm h2 h1
    have hTabs_mem : T |g| ∈ J :=
      hJ_closed.mem_of_tendsto ((T.continuous.tendsto |g|).comp hv_tendsto)
        (Eventually.of_forall hTvn_mem)
    exact (isLatticeIdeal_iff J).mp hJ_ideal hTabs_mem <|
      (abs_apply_le_of_isPositiveLinearMap hT_irr.1 g).trans_eq
        (abs_of_nonneg (hT_irr.1 (abs_nonneg g))).symm
  have hu_mem : u ∈ J := by
    change ∀ᵐ x ∂μ, u x = 0 → u x = 0; exact Eventually.of_forall fun _ h ↦ h
  have hJ_top : J = ⊤ := (hT_irr.eq_bot_or_eq_top hJ_closed hJ_ideal hJ_maps).resolve_left
    fun hbot ↦ hu_ne (by simpa [hbot] using hu_mem)
  let S : Set Ω := {x | (Lp.aestronglyMeasurable u).mk u x ≤ 0}
  have hS_meas : MeasurableSet S :=
    (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable measurableSet_Iic
  have hμS : μ S = 0 := by
    by_contra hμS0
    obtain ⟨B, hB, hBS, hμB_pos, hμB_top⟩ :=
      Measure.exists_subset_measure_lt_top hS_meas (pos_iff_ne_zero.mpr hμS0)
    have h1_mem : indicatorConstLp p hB hμB_top.ne (1 : ℝ) ∈ J := by simp [hJ_top]
    have h0 : indicatorConstLp p hB hμB_top.ne (1 : ℝ) = 0 := Lp.ext <| by
      filter_upwards [h1_mem, (Lp.coeFn_nonneg u).mpr hu0, (Lp.aestronglyMeasurable u).ae_eq_mk,
        indicatorConstLp_coeFn (p := p) (hs := hB) (hμs := hμB_top.ne) (c := (1 : ℝ)),
        Lp.coeFn_zero ℝ p μ] with x hx1 hux hmk h1c h0
      rw [h0, Pi.zero_apply]
      by_cases hxB : x ∈ B
      · exact hx1 (le_antisymm (by simpa [S, ← hmk] using hBS hxB) hux)
      · rw [h1c, Set.indicator_of_notMem hxB]
    have hnorm := norm_indicatorConstLp' (p := p) (hs := hB) (hμs := hμB_top.ne) (c := (1 : ℝ))
      (zero_lt_one.trans_le Fact.out).ne' hμB_pos.ne'
    rw [h0, norm_zero, norm_one, one_mul] at hnorm
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hμB_pos.ne' hμB_top.ne)
      (1 / p.toReal)).ne hnorm
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμS, (Lp.aestronglyMeasurable u).ae_eq_mk]
    with x hx hmk
  rw [hmk]; exact lt_of_not_ge (by simpa [S] using hx)

/-- **Schwartz (1961) Theorem 8 (primal eigenvector)**: for a compact ideal-irreducible positive
operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`) with `r := gelfandRadius T > 0`,
there exists a strictly almost-everywhere positive eigenvector `u₀` with `T u₀ = r • u₀`. -/
theorem exists_ae_pos_eigenvector_gelfandRadius_of_isIdealIrreducible [SigmaFinite μ]
    (hp : p ≠ ∞) {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_irr : IsIdealIrreducible T) (hr : 0 < gelfandRadius T) :
    ∃ u₀ : Lp ℝ p μ,
      0 ≤ u₀ ∧ (∀ᵐ x ∂μ, 0 < u₀ x) ∧ T u₀ = gelfandRadius T • u₀ := by
  obtain ⟨u₀, hu₀, hu₀_ne, hTu₀⟩ := exists_mem_cone_eigenvector_gelfandRadius
    (isTotalCone_nonneg_of_hasDenseConeSpan (E := Lp ℝ p μ)) hT_comp (fun _ h ↦ hT_irr.1 h) hr
  exact ⟨u₀, hu₀,
    ae_zero_of_isIdealIrreducible_of_mem_ideal hp hT_irr hu₀ hu₀_ne hTu₀.le, hTu₀⟩

/-- **Schwartz (1961) Theorem 8 (strictly positive dual eigenvector)**: for a compact
ideal-irreducible positive operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`) with
`r := gelfandRadius T > 0`, there exists a strictly positive dual eigenvector
`φ₀ ∈ dualCone {f | 0 ≤ f}` (`∀ f ≥ 0, f ≠ 0 → 0 < φ₀ f`) with
`ContinuousLinearMap.precomp ℝ T φ₀ = r • φ₀`. -/
theorem exists_strictlyPos_dualCone_eigenvector_gelfandRadius_of_isIdealIrreducible
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_irr : IsIdealIrreducible T) (hr : 0 < gelfandRadius T) :
    ∃ φ₀ ∈ dualCone {f : Lp ℝ p μ | 0 ≤ f},
      (∀ f : Lp ℝ p μ, 0 ≤ f → f ≠ 0 → 0 < φ₀ f) ∧
      ContinuousLinearMap.precomp ℝ T φ₀ = gelfandRadius T • φ₀ := by
  obtain ⟨φ₀, hφ₀K, hφ₀_ne, hTφ₀⟩ := exists_mem_dualCone_eigenvector_gelfandRadius
    (isTotalCone_nonneg_of_hasDenseConeSpan (E := Lp ℝ p μ)) hT_comp (fun _ h ↦ hT_irr.1 h) hr
  have hφ₀_nonneg : ∀ f : Lp ℝ p μ, 0 ≤ f → 0 ≤ φ₀ f := fun f hf ↦ hφ₀K f hf
  have hφ₀_mono : ∀ ⦃f g : Lp ℝ p μ⦄, f ≤ g → φ₀ f ≤ φ₀ g :=
    fun f g hfg ↦ by
      have := hφ₀_nonneg (g - f) (sub_nonneg.mpr hfg); rw [map_sub] at this; linarith
  let J : Submodule ℝ (Lp ℝ p μ) :=
    { carrier := {g : Lp ℝ p μ | φ₀ |g| = 0}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by
        have h0 : 0 ≤ φ₀ |f + g| := hφ₀_nonneg _ (abs_nonneg _)
        have h1 : φ₀ |f + g| ≤ φ₀ (|f| + |g|) := hφ₀_mono (abs_add_le f g)
        rw [map_add, hf, hg, add_zero] at h1; exact le_antisymm h1 h0
      smul_mem' := fun c {f} hf ↦ by
        change φ₀ |c • f| = 0
        have habs : |c • f| = |c| • |f| := Lp.ext <| by
          filter_upwards [Lp.coeFn_abs (c • f), Lp.coeFn_smul c f,
            Lp.coeFn_smul |c| |f|, Lp.coeFn_abs f] with x h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, abs_mul, h3, Pi.smul_apply, smul_eq_mul, h4]
        rw [habs, map_smul, smul_eq_mul, hf, mul_zero] }
  have hJ_closed : IsClosed (J : Set (Lp ℝ p μ)) := by
    have habs_cont : Continuous fun g : Lp ℝ p μ ↦ |g| :=
      continuous_iff_continuousAt.mpr fun g ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun {f} hf ↦ by
          rw [dist_eq_norm, show -f + g = -(f - g) by abel, norm_neg] at hf
          have hnorm : ‖|f| - |g|‖ ≤ ‖f - g‖ := Lp.norm_le_norm_of_ae_le <| by
            filter_upwards [Lp.coeFn_sub |f| |g|, Lp.coeFn_abs f, Lp.coeFn_abs g,
              Lp.coeFn_sub f g] with x h1 h2 h3 h4
            rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
            exact abs_abs_sub_abs_le_abs_sub (f x) (g x)
          rw [dist_eq_norm, show -|f| + |g| = -(|f| - |g|) by abel, norm_neg]
          exact hnorm.trans_lt hf⟩
    exact isClosed_singleton.preimage (φ₀.continuous.comp habs_cont)
  have hJ_ideal : IsLatticeIdeal J := (isLatticeIdeal_iff J).mpr fun f g hg hfg ↦ by
    have h0 : 0 ≤ φ₀ |f| := hφ₀_nonneg _ (abs_nonneg _)
    have hle : φ₀ |f| ≤ φ₀ |g| := hφ₀_mono hfg
    change φ₀ |g| = 0 at hg; change φ₀ |f| = 0; linarith
  have hJ_maps : Set.MapsTo T J J := fun g hg ↦ by
    have h0 : 0 ≤ φ₀ |T g| := hφ₀_nonneg _ (abs_nonneg _)
    have h1 : φ₀ |T g| ≤ φ₀ (T |g|) :=
      hφ₀_mono (abs_apply_le_of_isPositiveLinearMap hT_irr.1 g)
    have h2 : φ₀ (T |g|) = gelfandRadius T * φ₀ |g| := by
      simpa [ContinuousLinearMap.precomp_apply] using DFunLike.congr_fun hTφ₀ |g|
    change φ₀ |g| = 0 at hg; change φ₀ |T g| = 0; rw [hg, mul_zero] at h2; linarith
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦ by
    apply hφ₀_ne; ext f
    have h1 : φ₀ f⁺ = 0 := by
      simpa [J, abs_of_nonneg (_root_.posPart_nonneg f)] using (by simp [htop] : f⁺ ∈ J)
    have h2 : φ₀ f⁻ = 0 := by
      simpa [J, abs_of_nonneg (_root_.negPart_nonneg f)] using (by simp [htop] : f⁻ ∈ J)
    rw [← posPart_sub_negPart f, map_sub, h1, h2, sub_zero, zero_apply]
  have hJ_bot : J = ⊥ :=
    (hT_irr.eq_bot_or_eq_top hJ_closed hJ_ideal hJ_maps).resolve_right hJ_ne_top
  refine ⟨φ₀, hφ₀K,
    fun f hf hf0 ↦ lt_of_le_of_ne (hφ₀_nonneg f hf) fun h0 ↦ hf0 ?_, hTφ₀⟩
  have hf_mem : f ∈ J := by change φ₀ |f| = 0; rw [abs_of_nonneg hf, ← h0]
  rwa [hJ_bot, Submodule.mem_bot] at hf_mem

private lemma eigenspace_eq_span_of_isIdealIrreducible [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_irr : IsIdealIrreducible T)
    (hr : 0 < gelfandRadius T) {u₀ : Lp ℝ p μ}
    (hu₀_nonneg : 0 ≤ u₀) (hu₀_ne : u₀ ≠ 0)
    (hTu₀ : T u₀ = gelfandRadius T • u₀) {φ₀ : StrongDual ℝ (Lp ℝ p μ)}
    (hφ₀_strict : ∀ f : Lp ℝ p μ, 0 ≤ f → f ≠ 0 → 0 < φ₀ f)
    (hTφ₀ : ContinuousLinearMap.precomp ℝ T φ₀ = gelfandRadius T • φ₀)
    {v : Lp ℝ p μ} (hv : T v = gelfandRadius T • v) :
    ∃ c : ℝ, v = c • u₀ := by
  set r : ℝ := gelfandRadius T
  have hφu : 0 < φ₀ u₀ := hφ₀_strict u₀ hu₀_nonneg hu₀_ne
  let c : ℝ := φ₀ v / φ₀ u₀
  let z : Lp ℝ p μ := v - c • u₀
  have hz_eig : T z = r • z := by
    simp only [z, map_sub, map_smul, hv, hTu₀, smul_sub, smul_comm c r u₀]
  have hz_abs_eig : T |z| = r • |z| := by
    have hrabs : r • |z| = |r • z| := Lp.ext <| by
      filter_upwards [Lp.coeFn_smul r |z|, Lp.coeFn_abs z, Lp.coeFn_abs (r • z),
        Lp.coeFn_smul r z] with x h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos hr]
    have hle : r • |z| ≤ T |z| :=
      (hz_eig ▸ hrabs).symm ▸ abs_apply_le_of_isPositiveLinearMap hT_irr.1 z
    have hφ0 : φ₀ (T |z| - r • |z|) = 0 := by
      have h := DFunLike.congr_fun hTφ₀ |z|
      simp only [ContinuousLinearMap.precomp_apply, comp_apply, smul_apply, smul_eq_mul] at h
      rw [map_sub, map_smul, smul_eq_mul, h, sub_self]
    by_contra hne
    linarith [hφ₀_strict (T |z| - r • |z|) (sub_nonneg.mpr hle) (sub_ne_zero.mpr hne)]
  have hTz_add : T z⁺ + T z⁻ = r • z⁺ + r • z⁻ := by
    simpa [← map_add, ← smul_add, posPart_add_negPart] using hz_abs_eig
  have hTz_sub : T z⁺ - T z⁻ = r • z⁺ - r • z⁻ := by
    simpa [← map_sub, ← smul_sub, posPart_sub_negPart] using hz_eig
  have hTzp : T z⁺ = r • z⁺ :=
    smul_right_injective (Lp ℝ p μ) (by norm_num : (2 : ℝ) ≠ 0) <| by
      dsimp only; rw [show (2 : ℝ) • T z⁺ = T z⁺ + T z⁺ from by module,
        show (2 : ℝ) • (r • z⁺) = r • z⁺ + r • z⁺ from by module]
      calc T z⁺ + T z⁺ = (T z⁺ + T z⁻) + (T z⁺ - T z⁻) := by abel
        _ = (r • z⁺ + r • z⁻) + (r • z⁺ - r • z⁻) := by rw [hTz_add, hTz_sub]
        _ = r • z⁺ + r • z⁺ := by abel
  have hTzn : T z⁻ = r • z⁻ :=
    smul_right_injective (Lp ℝ p μ) (by norm_num : (2 : ℝ) ≠ 0) <| by
      dsimp only; rw [show (2 : ℝ) • T z⁻ = T z⁻ + T z⁻ from by module,
        show (2 : ℝ) • (r • z⁻) = r • z⁻ + r • z⁻ from by module]
      calc T z⁻ + T z⁻ = (T z⁺ + T z⁻) - (T z⁺ - T z⁻) := by abel
        _ = (r • z⁺ + r • z⁻) - (r • z⁺ - r • z⁻) := by rw [hTz_add, hTz_sub]
        _ = r • z⁻ + r • z⁻ := by abel
  have hzn_or_zp : z⁺ = 0 ∨ z⁻ = 0 := by
    by_contra hboth; push Not at hboth
    have hp_pos := ae_zero_of_isIdealIrreducible_of_mem_ideal hp hT_irr (_root_.posPart_nonneg z)
      hboth.1 hTzp.le
    have hn_pos := ae_zero_of_isIdealIrreducible_of_mem_ideal hp hT_irr (_root_.negPart_nonneg z)
      hboth.2 hTzn.le
    have hdisj : z⁺ ⊓ z⁻ = 0 := posPart_inf_negPart_eq_zero z
    have hfalse : ∀ᵐ x ∂μ, False := by
      filter_upwards [hp_pos, hn_pos, Lp.coeFn_inf z⁺ z⁻, Lp.coeFn_zero ℝ p μ]
        with x hpx hnx hinf h0
      have hmin : min (z⁺ x) (z⁻ x) = 0 := by
        calc min (z⁺ x) (z⁻ x) = (z⁺ ⊓ z⁻ : Lp ℝ p μ) x := by rw [hinf, Pi.inf_apply]
          _ = (0 : Lp ℝ p μ) x := by rw [hdisj]
          _ = 0 := h0
      linarith [lt_min hpx hnx]
    have hμ0 : μ Set.univ = 0 := by simpa using ae_iff.mp hfalse
    have : Subsingleton (Lp ℝ p μ) := ⟨fun f g ↦ Lp.ext <| by
      rw [Filter.EventuallyEq, ae_iff]; exact measure_mono_null (Set.subset_univ _) hμ0⟩
    exact hu₀_ne (Subsingleton.elim u₀ 0)
  have hz_zero : z = 0 := by
    have hφz : φ₀ z = 0 := by
      simp only [z, c, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφu.ne', sub_self]
    rcases hzn_or_zp with hzp | hzn
    · have hz_le : z = -z⁻ := by
        calc z = z⁺ - z⁻ := (posPart_sub_negPart z).symm
          _ = -z⁻ := by rw [hzp, zero_sub]
      by_contra hzne
      have hzn_ne : z⁻ ≠ 0 := fun h0 ↦ hzne (hz_le.trans (by rw [h0, neg_zero]))
      have hpos := hφ₀_strict z⁻ (_root_.negPart_nonneg z) hzn_ne
      rw [hz_le, map_neg] at hφz; linarith
    · have hz_ge : z = z⁺ := by
        calc z = z⁺ - z⁻ := (posPart_sub_negPart z).symm
          _ = z⁺ := by rw [hzn, sub_zero]
      by_contra hzne
      have hzp_ne : z⁺ ≠ 0 := fun h0 ↦ hzne (hz_ge.trans h0)
      have hpos := hφ₀_strict z⁺ (_root_.posPart_nonneg z) hzp_ne
      rw [hz_ge] at hφz; linarith
  exact ⟨c, sub_eq_zero.mp hz_zero⟩

private lemma simplicity_setup [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_irr : IsIdealIrreducible T) (hr : 0 < gelfandRadius T) :
    ∃ (u₀ : Lp ℝ p μ) (φ₀ : StrongDual ℝ (Lp ℝ p μ)),
      u₀ ≠ 0 ∧ T u₀ = gelfandRadius T • u₀ ∧ 0 < φ₀ u₀ ∧
      ContinuousLinearMap.precomp ℝ T φ₀ = gelfandRadius T • φ₀ ∧
      LinearMap.ker (shiftedCLM T (gelfandRadius T) : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ) =
        Submodule.span ℝ {u₀} := by
  have hnt : Nontrivial (Lp ℝ p μ) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hT0 : T = 0 := Subsingleton.elim T 0
    rw [hT0, gelfandRadius_zero] at hr; exact lt_irrefl 0 hr
  obtain ⟨u₀, hu₀_nonneg, hu₀_pos, hTu₀⟩ :=
    exists_ae_pos_eigenvector_gelfandRadius_of_isIdealIrreducible hp hT_comp hT_irr hr
  have hu₀_ne : u₀ ≠ 0 := ae_pos_ne_zero hu₀_pos hnt
  obtain ⟨φ₀, _, hφ₀_strict, hTφ₀⟩ :=
    exists_strictlyPos_dualCone_eigenvector_gelfandRadius_of_isIdealIrreducible hT_comp hT_irr hr
  refine ⟨u₀, φ₀, hu₀_ne, hTu₀, hφ₀_strict u₀ hu₀_nonneg hu₀_ne, hTφ₀, ?_⟩
  ext v
  rw [LinearMap.mem_ker, coe_coe, shiftedCLM_apply, sub_eq_zero, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; rw [map_smul, hTu₀, smul_comm]⟩
  obtain ⟨c, hc⟩ := eigenspace_eq_span_of_isIdealIrreducible hp hT_irr hr hu₀_nonneg hu₀_ne
    hTu₀ hφ₀_strict hTφ₀ hv.symm
  exact ⟨c, hc.symm⟩

/-- **Schwartz (1961) Theorem 8 (Riesz ascent one)**: for a compact ideal-irreducible positive
operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`) with `r := gelfandRadius T > 0`,
`T.complexify` has Riesz ascent `1` at `(r : ℂ)`. -/
theorem hasAscent_one_gelfandRadius_of_isIdealIrreducible [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_irr : IsIdealIrreducible T) (hr : 0 < gelfandRadius T) :
    HasAscent T.complexify (gelfandRadius T : ℂ) 1 := by
  set r : ℝ := gelfandRadius T
  obtain ⟨u₀, φ₀, hu₀_ne, hTu₀, hφu, hTφ₀, heig⟩ :=
    simplicity_setup hp hT_comp hT_irr hr
  have hreal_ascent : HasAscent T r 1 := by
    rw [hasAscent_iff]
    refine ⟨le_antisymm (fun w hw ↦ ?_) (iteratedKernel_mono T r (Nat.le_succ 1)), ?_⟩
    · rw [mem_iteratedKernel_iff, pow_two, mul_apply_eq_comp] at hw
      have hSw : shiftedCLM T r w ∈ Submodule.span ℝ {u₀} := by
        rw [← heig, LinearMap.mem_ker, coe_coe]; exact hw
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hSw
      have h1 : φ₀ (shiftedCLM T r w) = 0 := by
        have h := DFunLike.congr_fun hTφ₀ w
        simp only [ContinuousLinearMap.precomp_apply, comp_apply, smul_apply, smul_eq_mul] at h
        rw [shiftedCLM_apply, map_sub, map_smul, smul_eq_mul, h, sub_self]
      rw [← hc, map_smul, smul_eq_mul] at h1
      rw [mem_iteratedKernel_iff, pow_one, ← hc, (mul_eq_zero.mp h1).resolve_right hφu.ne',
        zero_smul]
    · intro k hk; have hk0 := Nat.lt_one_iff.mp hk; subst hk0; intro heq
      have hu_mem : u₀ ∈ iteratedKernel T r 1 := by
        rw [mem_iteratedKernel_iff, pow_one, shiftedCLM_apply, hTu₀, sub_self]
      rw [heq, iteratedKernel_zero, Submodule.mem_bot] at hu_mem; exact hu₀_ne hu_mem
  have hkerC (k : ℕ) : Module.finrank ℂ (iteratedKernel T.complexify (r : ℂ) k) =
      Module.finrank ℝ (iteratedKernel T r k) := by
    rw [iteratedKernel_eq_genEigenspace, iteratedKernel_eq_genEigenspace]
    simpa using finrank_genEigenspace_complexify_ofReal T r k
  have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hT_comp.complexify
    (Complex.ofReal_ne_zero.mpr hr.ne')
  have _ := finiteDimensional_iteratedKernel_of_isCompactOperator hT_comp hr.ne'
  have hstep (k : ℕ) :
      iteratedKernel T.complexify (r : ℂ) (k + 1) = iteratedKernel T.complexify (r : ℂ) k ↔
        iteratedKernel T r (k + 1) = iteratedKernel T r k :=
    ⟨fun h ↦ (Submodule.eq_of_le_of_finrank_eq (iteratedKernel_mono T r (Nat.le_succ k))
        (by rw [← hkerC k, ← hkerC (k + 1), h])).symm,
     fun h ↦ (Submodule.eq_of_le_of_finrank_eq
        (iteratedKernel_mono T.complexify (r : ℂ) (Nat.le_succ k))
        (by rw [hkerC k, hkerC (k + 1), h])).symm⟩
  rw [hasAscent_iff] at hreal_ascent ⊢
  exact ⟨(hstep 1).mpr hreal_ascent.1, fun k hk ↦ mt (hstep k).mp (hreal_ascent.2 k hk)⟩

/-- **Schwartz (1961) Theorem 8 (algebraic multiplicity one)**: for a compact ideal-irreducible
positive operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`) with
`r := gelfandRadius T > 0`, the algebraic multiplicity of `(r : ℂ)` is `1`. -/
theorem algebraicMultiplicity_gelfandRadius_eq_one_of_isIdealIrreducible [SigmaFinite μ]
    (hp : p ≠ ∞) {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_irr : IsIdealIrreducible T) (hr : 0 < gelfandRadius T) :
    algebraicMultiplicity T.complexify (gelfandRadius T : ℂ) 1 = 1 := by
  obtain ⟨u₀, _, hu₀_ne, _, _, _, heig⟩ := simplicity_setup hp hT_comp hT_irr hr
  have hC : Module.finrank ℂ (Module.End.genEigenspace T.complexify.toLinearMap
      ((gelfandRadius T : ℝ) : ℂ) 1) =
      Module.finrank ℝ (Module.End.genEigenspace T.toLinearMap (gelfandRadius T) 1) := by
    simpa using finrank_genEigenspace_complexify_ofReal T (gelfandRadius T) 1
  rw [algebraicMultiplicity_def, iteratedKernel_eq_genEigenspace,
    show ((1 : ℕ) : ℕ∞) = 1 from rfl, hC]
  change Module.finrank ℝ
    (Module.End.genEigenspace T.toLinearMap (gelfandRadius T) ((1 : ℕ) : ℕ∞)) = 1
  rw [← iteratedKernel_eq_genEigenspace, iteratedKernel_one, heig,
    finrank_span_singleton hu₀_ne]

/-- **Schwartz (1961) Theorem 8 (dimension of `maxGenEigenspace`)**: for a compact
ideal-irreducible positive operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`) with
`r := gelfandRadius T > 0`,
`Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap (r : ℂ)) = 1`. -/
theorem finrank_maxGenEigenspace_gelfandRadius_eq_one_of_isIdealIrreducible [SigmaFinite μ]
    (hp : p ≠ ∞) {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_irr : IsIdealIrreducible T) (hr : 0 < gelfandRadius T) :
    Module.finrank ℂ
      (Module.End.maxGenEigenspace T.complexify.toLinearMap (gelfandRadius T : ℂ)) = 1 :=
  (hasAscent_one_gelfandRadius_of_isIdealIrreducible hp hT_comp hT_irr hr
    ).finrank_maxGenEigenspace_eq_algebraicMultiplicity.trans
    (algebraicMultiplicity_gelfandRadius_eq_one_of_isIdealIrreducible hp hT_comp hT_irr hr)

/-- **Schwartz (1961) Theorem 8 (full simplicity bundle)**: for a compact ideal-irreducible
positive operator `T` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `[SigmaFinite μ]`) with
`r := gelfandRadius T > 0`, `r` admits an a.e.-strictly positive primal eigenvector `u₀`, a
strictly positive dual eigenvector `φ₀`, Riesz ascent `1`, algebraic multiplicity `1`, and
one-dimensional maximal generalized eigenspace. -/
theorem schwartz_simplicity_of_isIdealIrreducible [SigmaFinite μ] (hp : p ≠ ∞)
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT_comp : IsCompactOperator T)
    (hT_irr : IsIdealIrreducible T) (hr : 0 < gelfandRadius T) :
    (∃ u₀ : Lp ℝ p μ,
        0 ≤ u₀ ∧ (∀ᵐ x ∂μ, 0 < u₀ x) ∧ T u₀ = gelfandRadius T • u₀) ∧
      (∃ φ₀ ∈ dualCone {f : Lp ℝ p μ | 0 ≤ f},
        (∀ f : Lp ℝ p μ, 0 ≤ f → f ≠ 0 → 0 < φ₀ f) ∧
        ContinuousLinearMap.precomp ℝ T φ₀ = gelfandRadius T • φ₀) ∧
      HasAscent T.complexify (gelfandRadius T : ℂ) 1 ∧
      algebraicMultiplicity T.complexify (gelfandRadius T : ℂ) 1 = 1 ∧
      Module.finrank ℂ
        (Module.End.maxGenEigenspace T.complexify.toLinearMap (gelfandRadius T : ℂ)) = 1 :=
  ⟨exists_ae_pos_eigenvector_gelfandRadius_of_isIdealIrreducible hp hT_comp hT_irr hr,
   exists_strictlyPos_dualCone_eigenvector_gelfandRadius_of_isIdealIrreducible hT_comp hT_irr hr,
   hasAscent_one_gelfandRadius_of_isIdealIrreducible hp hT_comp hT_irr hr,
   algebraicMultiplicity_gelfandRadius_eq_one_of_isIdealIrreducible hp hT_comp hT_irr hr,
   finrank_maxGenEigenspace_gelfandRadius_eq_one_of_isIdealIrreducible hp hT_comp hT_irr hr⟩

end SchwartzSimplicity

section Witnesses

/-- Concrete 2×2 irreducible witness on `Lp ℝ 2 (Measure.count : Measure (Fin 2))` satisfying
Schwartz's algebraic simplicity theorem at its spectral radius. -/
theorem witness_schwartz_simplicity_finTwo :
    ∃ T : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ]
        Lp ℝ 2 (Measure.count : Measure (Fin 2)),
      IsCompactOperator T ∧ IsIdealIrreducible T ∧ 0 < gelfandRadius T ∧
      (∃ u₀ : Lp ℝ 2 (Measure.count : Measure (Fin 2)),
        0 ≤ u₀ ∧ (∀ᵐ x ∂(Measure.count : Measure (Fin 2)), 0 < u₀ x) ∧
          T u₀ = gelfandRadius T • u₀) ∧
      HasAscent T.complexify (gelfandRadius T : ℂ) 1 ∧
      algebraicMultiplicity T.complexify (gelfandRadius T : ℂ) 1 = 1 ∧
      Module.finrank ℂ
        (Module.End.maxGenEigenspace T.complexify.toLinearMap (gelfandRadius T : ℂ)) = 1 := by
  obtain ⟨T, hT_comp, hT_irr, hr⟩ := witness_dePagter_swap_finTwo
  obtain ⟨hu₀, _, hasc, hmult, hdim⟩ :=
    schwartz_simplicity_of_isIdealIrreducible (by simp) hT_comp hT_irr hr
  exact ⟨T, hT_comp, hT_irr, hr, hu₀, hasc, hmult, hdim⟩

end Witnesses

end MeasureTheory.Lp
