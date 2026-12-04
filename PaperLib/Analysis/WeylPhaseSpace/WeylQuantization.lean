/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.FormDeriv
public import PaperLib.Analysis.WeylPhaseSpace.ModulationSpace

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

/-!
# Weyl Quantization of Tempered Distributions

This module defines the Weyl quantization continuous sesquilinear form
`TemperedDistribution.weylForm`, associating a jointly continuous sesquilinear form `op^w(f)` on
`𝓢(EuclideanSpace ℝ (Fin d), ℂ)` to any `f : 𝓢'(EuclideanSpace ℝ (Fin (2 * d)), G)`:

1. **Weyl quantization form**: `TemperedDistribution.weylForm` with evaluation `weylForm_apply`
   (`weylForm f φ ψ = f (SchwartzMap.wignerSchwartz φ ψ)`) and `ℂ`-linearity (`weylForm_zero`,
   `weylForm_add`, `weylForm_neg`, `weylForm_sub`, `weylForm_smul`).
2. **Hermitian characterization**: `TemperedDistribution.weylForm_isHermitian_iff`, showing
   `(weylForm f).IsHermitian ↔ ∀ Φ, f (conjCLE _ Φ) = star (f Φ)`, and specialization
   `weylForm_ofPolyBound_isHermitian` to pointwise self-adjoint polynomially bounded symbols.
3. **Phase-space covariance and derivative intertwining**: `translateForm_weylForm`,
   `translatePhaseForm_weylForm`, `phaseDeriv_weylForm`, `phaseCoordDeriv_weylForm`, and
   `iteratedPhaseCoordDeriv_weylForm`.
4. **Canonical symbols**: evaluation on constants (`weylForm_const`, `weylForm_one`), position
   coordinates (`weylForm_posCoord`), and momentum coordinates (`weylForm_momCoord`).
5. **Non-vacuity witnesses**: `weylForm_one_ne_zero`, `weylForm_posCoord_ne_zero`,
   `weylForm_momCoord_ne_zero`, and `weylForm_id_op_witness`.

## Main declarations

- `TemperedDistribution.weylForm`, `TemperedDistribution.weylForm_apply`,
  `TemperedDistribution.weylForm_zero`, `TemperedDistribution.weylForm_add`,
  `TemperedDistribution.weylForm_neg`, `TemperedDistribution.weylForm_sub`,
  `TemperedDistribution.weylForm_smul`
- `TemperedDistribution.weylForm_isHermitian_iff`,
  `TemperedDistribution.weylForm_ofPolyBound_isHermitian`
- `TemperedDistribution.translateForm_weylForm`,
  `TemperedDistribution.translatePhaseForm_weylForm`,
  `TemperedDistribution.phaseDeriv_weylForm`,
  `TemperedDistribution.phaseCoordDeriv_weylForm`,
  `TemperedDistribution.iteratedPhaseCoordDeriv_weylForm`
- `TemperedDistribution.hasPolyBound_posCoord`, `TemperedDistribution.hasPolyBound_momCoord`,
  `TemperedDistribution.weylForm_const`, `TemperedDistribution.weylForm_one`,
  `TemperedDistribution.weylForm_posCoord`, `TemperedDistribution.weylForm_momCoord`
- `TemperedDistribution.weylForm_one_ne_zero`, `TemperedDistribution.weylForm_posCoord_ne_zero`,
  `TemperedDistribution.weylForm_momCoord_ne_zero`, `TemperedDistribution.weylForm_id_op_witness`
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Real Set Topology
open scoped BigOperators ComplexConjugate ContDiff FourierTransform InnerProductSpace LineDeriv
  RealInnerProductSpace SchwartzMap

namespace TemperedDistribution

open PhaseSpace SchwartzMap

/-! ### 1. Weyl quantization form -/

section WeylForm

variable {d : ℕ} {G : Type*} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]

local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

/-- The Weyl quantization continuous sesquilinear form `op^w(f)` of a tempered distribution
`f : 𝓢'(EuclideanSpace ℝ (Fin (2 * d)), G)`, acting on Schwartz functions `φ, ψ` by
`op^w(f)(φ, ψ) = f (SchwartzMap.wignerSchwartz φ ψ)`. -/
def weylForm (f : 𝓢'(Eucl2d, G)) : ContSesqForm Eucl ℂ G :=
  ContSesqForm.mk'
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ f (wignerSchwartz φ ψ)
          map_add' := fun ψ₁ ψ₂ ↦ by rw [wignerSchwartz_add_right, map_add]
          map_smul' := fun c ψ ↦ by
            rw [wignerSchwartz_smul_right, map_smul]; rfl }
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun ψ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, wignerSchwartz_add_left,
          map_add]
      map_smul' := fun c φ ↦ LinearMap.ext fun ψ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          wignerSchwartz_smul_left, map_smul] }
    (f.continuous.comp continuous_wignerSchwartz)

/-- Pointwise evaluation of `TemperedDistribution.weylForm`. -/
@[simp, grind =]
theorem weylForm_apply (f : 𝓢'(Eucl2d, G)) (φ ψ : 𝓢(Eucl, ℂ)) :
    weylForm f φ ψ = f (wignerSchwartz φ ψ) := by
  rw [weylForm]; rfl

section AddGroup

variable [IsTopologicalAddGroup G]

/-- `TemperedDistribution.weylForm` sends the zero distribution to the zero form. -/
@[simp, grind =]
theorem weylForm_zero :
    weylForm (0 : 𝓢'(Eucl2d, G)) = 0 := by
  ext φ ψ; simp

/-- Additivity of `TemperedDistribution.weylForm`. -/
@[simp, grind =]
theorem weylForm_add (f g : 𝓢'(Eucl2d, G)) :
    weylForm (f + g) = weylForm f + weylForm g := by
  ext φ ψ; simp

/-- Negation invariance of `TemperedDistribution.weylForm`. -/
@[simp, grind =]
theorem weylForm_neg (f : 𝓢'(Eucl2d, G)) :
    weylForm (-f) = -weylForm f := by
  ext φ ψ; simp

/-- Subtraction compatibility of `TemperedDistribution.weylForm`. -/
@[simp, grind =]
theorem weylForm_sub (f g : 𝓢'(Eucl2d, G)) :
    weylForm (f - g) = weylForm f - weylForm g := by
  ext φ ψ; simp

end AddGroup

section SMul

variable [ContinuousConstSMul ℂ G]

/-- Complex homogeneity of `TemperedDistribution.weylForm`. -/
@[simp, grind =]
theorem weylForm_smul (c : ℂ) (f : 𝓢'(Eucl2d, G)) :
    weylForm (c • f) = c • weylForm f := by
  ext φ ψ; simp

end SMul

end WeylForm

/-! ### 2. Hermitian symmetry characterization -/

section Hermitian

variable {d : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

/-- A Weyl quantization form `weylForm f` is Hermitian if and only if `f` is real on Schwartz
test functions (`f (conjCLE _ Φ) = star (f Φ)`). -/
theorem weylForm_isHermitian_iff {G : Type*} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [T2Space G] [StarAddMonoid G] [StarModule ℂ G] [ContinuousStar G]
    (f : 𝓢'(Eucl2d, G)) :
    (weylForm f).IsHermitian ↔ ∀ Φ : 𝓢(Eucl2d, ℂ), f (conjCLE Eucl2d Φ) = star (f Φ) := by
  constructor
  · intro hHerm
    let L₁ : 𝓢(Eucl2d, ℂ) →L[ℂ] G :=
      { toLinearMap :=
          { toFun := f
            map_add' := fun Φ₁ Φ₂ ↦ map_add f Φ₁ Φ₂
            map_smul' := fun c Φ ↦ map_smul f c Φ }
        cont := f.continuous }
    let L₂ : 𝓢(Eucl2d, ℂ) →L[ℂ] G :=
      { toLinearMap :=
          { toFun := fun Φ ↦ star (f (conjCLE Eucl2d Φ))
            map_add' := fun Φ₁ Φ₂ ↦ by rw [map_add, map_add, star_add]
            map_smul' := fun c Φ ↦ by
              rw [conjCLE_smul_complex, map_smul, star_smul, star_star, RingHom.id_apply] }
        cont := continuous_star.comp (f.continuous.comp (conjCLE Eucl2d).continuous) }
    have hL : L₁ = L₂ := continuousLinearMap_ext_wignerSchwartz fun φ ψ ↦ by
      change f (wignerSchwartz φ ψ) = star (f (conjCLE Eucl2d (wignerSchwartz φ ψ)))
      rw [conjCLE_wignerSchwartz]
      exact ((ContSesqForm.isHermitian_iff (weylForm f)).mp hHerm ψ φ).symm
    intro Φ
    have hΦ := DFunLike.congr_fun hL (conjCLE Eucl2d Φ)
    change f (conjCLE Eucl2d Φ) = star (f (conjCLE Eucl2d (conjCLE Eucl2d Φ))) at hΦ
    rwa [conjCLE_conjCLE] at hΦ
  · intro hf
    refine (ContSesqForm.isHermitian_iff (weylForm f)).mpr fun φ ψ ↦ ?_
    rw [weylForm_apply, weylForm_apply, ← hf (wignerSchwartz φ ψ), conjCLE_wignerSchwartz]

/-- If `g : EuclideanSpace ℝ (Fin (2 * d)) → G` is continuous, polynomially bounded, and
pointwise self-adjoint, then `weylForm (ofPolyBound g hg_cont hg_poly)` is Hermitian. -/
theorem weylForm_ofPolyBound_isHermitian {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] [StarAddMonoid G] [StarModule ℂ G] [ContinuousStar G]
    {g : Eucl2d → G} (hg_cont : Continuous g) (hg_poly : HasPolyBound g)
    (hg_sa : ∀ z : Eucl2d, IsSelfAdjoint (g z)) :
    (weylForm (ofPolyBound g hg_cont hg_poly)).IsHermitian := by
  refine (weylForm_isHermitian_iff _).mpr fun Φ ↦ ?_
  rw [ofPolyBound_apply, ofPolyBound_apply]
  let S : G →L[ℝ] G := (starL ℝ : G ≃L[ℝ] G).toContinuousLinearMap
  have hcomm := S.integral_comp_comm (hg_poly.integrable_smul hg_cont Φ volume)
  change _ = S (∫ x : Eucl2d, Φ x • g x)
  rw [← hcomm]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change conjCLE Eucl2d Φ z • g z = star (Φ z • g z)
  rw [SchwartzMap.conjCLE_apply, star_smul, (hg_sa z).star_eq]

end Hermitian

/-! ### 3. Phase-space covariance and derivative intertwining -/

section Covariance

variable {d : ℕ} {G : Type*} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousConstSMul ℂ G]

local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

/-- Phase-space translation `translateForm z` on `weylForm f` corresponds to translating `f` via
`compSubConstCLM (-((phaseCoordCLE d).symm z))`. -/
@[simp, grind =]
theorem translateForm_weylForm (z : Eucl × Eucl) (f : 𝓢'(Eucl2d, G)) :
    (weylForm f).translateForm z = weylForm (compSubConstCLM (-((phaseCoordCLE d).symm z)) f) := by
  ext φ ψ
  rw [ContSesqForm.translateForm_apply, weylForm_apply, weylForm_apply,
    wignerSchwartz_weylOpCLE_neg, compSubConstCLM_apply_apply, neg_neg]

/-- Phase-space translation `translatePhaseForm z` on `weylForm f` corresponds to translating `f`
via `compSubConstCLM (-z)`. -/
@[simp, grind =]
theorem translatePhaseForm_weylForm (z : Eucl2d) (f : 𝓢'(Eucl2d, G)) :
    (weylForm f).translatePhaseForm z = weylForm (compSubConstCLM (-z) f) := by
  rw [ContSesqForm.translatePhaseForm_def, translateForm_weylForm,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Directional phase-space form differentiation intertwines with distributional directional
differentiation: `(weylForm f).phaseDeriv w = weylForm (∂_{(phaseCoordCLE d).symm w} f)`. -/
@[simp, grind =]
theorem phaseDeriv_weylForm (w : Eucl × Eucl) (f : 𝓢'(Eucl2d, G)) :
    (weylForm f).phaseDeriv w = weylForm (∂_{(phaseCoordCLE d).symm w} f) := by
  ext φ ψ
  rw [ContSesqForm.phaseDeriv_apply, weylForm_apply, weylForm_apply, weylForm_apply, ← map_sub,
    ← map_smul, wignerSchwartz_sympOpCLM_comm, lineDerivOp_apply_apply]

/-- Coordinate phase-space form differentiation intertwines with distributional coordinate
differentiation along `EuclideanSpace.single j (1 : ℝ)`. -/
@[simp, grind =]
theorem phaseCoordDeriv_weylForm (j : Fin (2 * d)) (f : 𝓢'(Eucl2d, G)) :
    (weylForm f).phaseCoordDeriv j = weylForm (∂_{EuclideanSpace.single j (1 : ℝ)} f) := by
  rw [ContSesqForm.phaseCoordDeriv_def, phaseDeriv_weylForm,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Iterated coordinate phase-space form differentiation intertwines with iterated distributional
coordinate differentiation along `js : List (Fin (2 * d))`. -/
@[grind =]
theorem iteratedPhaseCoordDeriv_weylForm (js : List (Fin (2 * d))) (f : 𝓢'(Eucl2d, G)) :
    ContSesqForm.iteratedPhaseCoordDeriv js (weylForm f) =
      weylForm (js.foldr (fun j T ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} T) f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [ContSesqForm.iteratedPhaseCoordDeriv_cons, ih, phaseCoordDeriv_weylForm]; rfl

end Covariance

/-! ### 4. Canonical symbols: constants, position, and momentum -/

section CanonicalSymbols

variable {d : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private lemma hasTemperateGrowth_phase_fst_coord (j : Fin d) :
    (fun p : Eucl × Eucl ↦ (p.1 j : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ Eucl Eucl)).hasTemperateGrowth

private lemma hasTemperateGrowth_phase_snd_coord (j : Fin d) :
    (fun p : Eucl × Eucl ↦ (p.2 j : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    ((EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ Eucl Eucl)).hasTemperateGrowth

/-- Polynomial growth of the `j`-th position coordinate `z ↦ (phaseCoordCLE d z).1 j` on phase
space `EuclideanSpace ℝ (Fin (2 * d))`. -/
theorem hasPolyBound_posCoord (d : ℕ) (j : Fin d) :
    HasPolyBound (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦
      (((phaseCoordCLE d z).1 j : ℝ) : ℂ)) := by
  refine ⟨1, 1, zero_le_one, fun z ↦ ?_⟩
  rw [one_mul, pow_one, Complex.norm_real]
  have h1 : ‖(phaseCoordCLE d z).1‖ ≤ ‖z‖ := by
    have hsq : ‖(phaseCoordCLE d z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [norm_sq_phaseCoordCLE]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg z)
  have hj : ‖(phaseCoordCLE d z).1 j‖ ≤ ‖(phaseCoordCLE d z).1‖ :=
    PiLp.norm_apply_le _ j
  exact (hj.trans h1).trans (le_add_of_nonneg_left zero_le_one)

/-- Polynomial growth of the `j`-th momentum coordinate `z ↦ (phaseCoordCLE d z).2 j` on phase
space `EuclideanSpace ℝ (Fin (2 * d))`. -/
theorem hasPolyBound_momCoord (d : ℕ) (j : Fin d) :
    HasPolyBound (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦
      (((phaseCoordCLE d z).2 j : ℝ) : ℂ)) := by
  refine ⟨1, 1, zero_le_one, fun z ↦ ?_⟩
  rw [one_mul, pow_one, Complex.norm_real]
  have h2 : ‖(phaseCoordCLE d z).2‖ ≤ ‖z‖ := by
    have hsq : ‖(phaseCoordCLE d z).2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [norm_sq_phaseCoordCLE]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg z)
  have hj : ‖(phaseCoordCLE d z).2 j‖ ≤ ‖(phaseCoordCLE d z).2‖ :=
    PiLp.norm_apply_le _ j
  exact (hj.trans h2).trans (le_add_of_nonneg_left zero_le_one)

private lemma integrable_prod_of_schwartz (G_s : 𝓢(Eucl × Eucl, ℂ)) :
    Integrable G_s (volume.prod volume) := by
  have h1 : Integrable (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d) G_s) volume :=
    (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d) G_s).integrable
  have h2 := ((measurePreserving_phaseCoordCLE_symm d).integrable_comp_emb
    (phaseCoordCLE d).symm.toHomeomorph.measurableEmbedding).mpr h1
  refine h2.congr (.of_forall fun p ↦ ?_)
  rw [Function.comp_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma integral_comp_inv_two_pi (F : Eucl → ℂ) :
    ((2 * π) ^ d : ℂ)⁻¹ * ∫ ξ : Eucl, F ((2 * π)⁻¹ • ξ) = ∫ ζ : Eucl, F ζ := by
  have hcov := Measure.integral_comp_smul (E := Eucl) (μ := volume) F (2 * π)⁻¹
  have hdim : Module.finrank ℝ Eucl = d := by simp
  have hpos : 0 < (2 * π)⁻¹ := inv_pos.mpr two_pi_pos
  rw [hdim, abs_inv, abs_of_pos (pow_pos hpos d), inv_pow, inv_inv, ← Complex.coe_smul,
    smul_eq_mul] at hcov
  have h2pi : ((2 : ℂ) * π) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  rw [hcov]; push_cast; rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

private lemma inner_toLp_complex_eq_integral (f g : 𝓢(Eucl, ℂ)) :
    ⟪f.toLp 2 (volume : Measure Eucl), g.toLp 2 (volume : Measure Eucl)⟫_ℂ =
      ∫ x : Eucl, star (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg, RCLike.inner_apply', Complex.star_def]

private lemma inner_toLp_eq_integral (f g : 𝓢(Eucl, ℂ)) :
    ⟪f.toLp 2 (volume : Measure Eucl), g.toLp 2 (volume : Measure Eucl)⟫_ℂ =
      ∫ x : Eucl, ⟪f x, g x⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg]

/-- Weyl quantization of a constant symbol `c : G` equals `identityForm.postcomp (· • c)`. -/
theorem weylForm_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (c : G) :
    weylForm (ofPolyBound (fun _ : Eucl2d ↦ c) continuous_const (HasPolyBound.const c)) =
      ContSesqForm.identityForm.postcomp ((ContinuousLinearMap.id ℂ ℂ).smulRight c) := by
  ext φ ψ
  rw [weylForm_apply, ofPolyBound_apply, ContSesqForm.postcomp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContSesqForm.identityForm_apply, integral_smul_const, integral_wignerSchwartz]

/-- Weyl quantization of the constant symbol `1 : ℂ` is `PhaseSpace.ContSesqForm.identityForm`. -/
theorem weylForm_one :
    weylForm (ofPolyBound (fun _ : Eucl2d ↦ (1 : ℂ)) continuous_const (HasPolyBound.const 1)) =
      ContSesqForm.identityForm := by
  ext φ ψ
  rw [weylForm_const (1 : ℂ), ContSesqForm.postcomp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- Weyl quantization of the `j`-th position coordinate `z ↦ (phaseCoordCLE d z).1 j` equals
`coordObsForm (EuclideanSpace.single j (1 : ℝ), 0)`. -/
theorem weylForm_posCoord (j : Fin d) :
    weylForm (ofPolyBound (fun z : Eucl2d ↦ (((phaseCoordCLE d z).1 j : ℝ) : ℂ))
      (by fun_prop) (hasPolyBound_posCoord d j)) =
      ContSesqForm.coordObsForm (EuclideanSpace.single j (1 : ℝ), 0) := by
  ext φ ψ
  rw [weylForm_apply, ofPolyBound_apply, ContSesqForm.coordObsForm_apply]
  have hsymp : sympOpCLM (F := ℂ) ((0 : Eucl), -EuclideanSpace.single j (1 : ℝ)) =
      posOpCLM j := by
    rw [show ((0 : Eucl), -EuclideanSpace.single j (1 : ℝ)) =
        -((0 : Eucl), EuclideanSpace.single j (1 : ℝ)) by ext <;> simp,
      sympOpCLM_neg, sympOpCLM_zero_single, neg_neg]
  rw [hsymp, inner_toLp_complex_eq_integral]
  have hpull := (measurePreserving_phaseCoordCLE_symm d).integral_comp
    (phaseCoordCLE d).symm.toHomeomorph.measurableEmbedding
    (fun z : Eucl2d ↦ wignerSchwartz φ ψ z • (((phaseCoordCLE d z).1 j : ℝ) : ℂ))
  have hint_prod : Integrable (fun p : Eucl × Eucl ↦
      wignerSchwartz φ ψ ((phaseCoordCLE d).symm p) * (p.1 j : ℂ)) (volume.prod volume) := by
    let S : 𝓢(Eucl × Eucl, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun p : Eucl × Eucl ↦ (p.1 j : ℂ))
      (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm (wignerSchwartz φ ψ))
    refine (integrable_prod_of_schwartz S).congr (.of_forall fun p ↦ ?_)
    dsimp only [S]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phase_fst_coord j),
      compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul, mul_comm]
  rw [← hpull]
  have hrew : (fun p : Eucl × Eucl ↦ wignerSchwartz φ ψ ((phaseCoordCLE d).symm p) •
        (((phaseCoordCLE d ((phaseCoordCLE d).symm p)).1 j : ℝ) : ℂ)) =
      fun p : Eucl × Eucl ↦ wignerSchwartz φ ψ ((phaseCoordCLE d).symm p) * (p.1 j : ℂ) := by
    funext p; rw [ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
  rw [hrew, integral_prod _ hint_prod]
  let H : 𝓢(Eucl × Eucl, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) (prodMul φ (conjCLE Eucl ψ))
  have hslice (u : Eucl) :
      ∫ ξ : Eucl, wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) * (u j : ℂ) =
        star (ψ u) * posOpCLM j φ u := by
    rw [integral_mul_const]
    have hxi : ∫ ξ : Eucl, wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) =
        φ u * star (ψ u) := by
      have hslice_eq : (⇑(sliceRightCLM ℂ u H) : Eucl → ℂ) =
          fun v : Eucl ↦ φ (u + (2 : ℝ)⁻¹ • v) * star (ψ (u - (2 : ℝ)⁻¹ • v)) := by
        funext v
        simp [H, sliceRightCLM_apply, compCLMOfContinuousLinearEquiv_apply, prodMul_apply]
      have hfn (ξ : Eucl) : wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) =
          ((2 * π) ^ d : ℂ)⁻¹ * (𝓕 (sliceRightCLM ℂ u H) : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ) := by
        rw [wignerSchwartz_phaseCoordCLE_symm, fourier_coe, hslice_eq]
      simp_rw [hfn, integral_const_mul, integral_comp_inv_two_pi]
      have hinv0 : ∫ ζ : Eucl, (𝓕 (sliceRightCLM ℂ u H) : 𝓢(Eucl, ℂ)) ζ =
          (𝓕⁻ (𝓕 (sliceRightCLM ℂ u H) : 𝓢(Eucl, ℂ)) : 𝓢(Eucl, ℂ)) 0 := by
        rw [fourierInv_coe, Real.fourierInv_eq]; simp
      rw [hinv0, fourierInv_fourier_eq]
      simp [H, sliceRightCLM_apply, compCLMOfContinuousLinearEquiv_apply, prodMul_apply]
    rw [hxi, posOpCLM_apply, smul_eq_mul]; ring
  simp_rw [hslice]

private lemma lineDerivOp_sliceRight_wignerShear (φ ψ : 𝓢(Eucl, ℂ)) (u : Eucl) (j : Fin d) :
    ∂_{EuclideanSpace.single j (1 : ℝ)}
      (sliceRightCLM ℂ u
        (compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) (prodMul φ (conjCLE Eucl ψ)))) 0 =
      (2 : ℝ)⁻¹ •
        ((∂_{EuclideanSpace.single j (1 : ℝ)} φ u) * star (ψ u) -
          φ u * star (∂_{EuclideanSpace.single j (1 : ℝ)} ψ u)) := by
  let H : 𝓢(Eucl × Eucl, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) (prodMul φ (conjCLE Eucl ψ))
  let g₁ : Eucl → ℂ := fun v ↦ φ (u + (2 : ℝ)⁻¹ • v)
  let g₂ : Eucl → ℂ := fun v ↦ star (ψ (u - (2 : ℝ)⁻¹ • v))
  have hfn : (⇑(sliceRightCLM ℂ u H) : Eucl → ℂ) = g₁ * g₂ := by
    funext v
    simp [H, g₁, g₂, sliceRightCLM_apply, compCLMOfContinuousLinearEquiv_apply, prodMul_apply]
  have haff₁ : HasFDerivAt (fun v : Eucl ↦ u + (2 : ℝ)⁻¹ • v)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Eucl) 0 :=
    ((hasFDerivAt_id (0 : Eucl)).const_smul (2 : ℝ)⁻¹).const_add u
  have haff₂ : HasFDerivAt (fun v : Eucl ↦ u - (2 : ℝ)⁻¹ • v)
      (-((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Eucl)) 0 :=
    ((hasFDerivAt_id (0 : Eucl)).const_smul (2 : ℝ)⁻¹).const_sub u
  have hg₁₀ : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) u) (u + (2 : ℝ)⁻¹ • (0 : Eucl)) := by
    rw [smul_zero, add_zero]; exact (φ.differentiableAt (x := u)).hasFDerivAt
  have hg₂₀ : HasFDerivAt (⇑ψ) (fderiv ℝ (⇑ψ) u) (u - (2 : ℝ)⁻¹ • (0 : Eucl)) := by
    rw [smul_zero, sub_zero]; exact (ψ.differentiableAt (x := u)).hasFDerivAt
  have hg₁ : HasFDerivAt g₁
      ((fderiv ℝ (⇑φ) u).comp ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Eucl)) 0 :=
    hg₁₀.comp 0 haff₁
  have hg₂ : HasFDerivAt g₂
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((fderiv ℝ (⇑ψ) u).comp (-((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Eucl)))) 0 :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp 0 (hg₂₀.comp 0 haff₂)
  have hmul := hg₁.mul hg₂
  rw [lineDerivOp_apply_eq_fderiv, hfn, hmul.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    ← Complex.star_def, map_smul, map_neg, ← lineDerivOp_apply_eq_fderiv, g₁, g₂, smul_zero,
    add_zero, sub_zero, smul_eq_mul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [smul_eq_mul]
  ring

/-- Weyl quantization of the `j`-th momentum coordinate `z ↦ (phaseCoordCLE d z).2 j` equals
`coordObsForm (0, EuclideanSpace.single j (1 : ℝ))`. -/
theorem weylForm_momCoord (j : Fin d) :
    weylForm (ofPolyBound (fun z : Eucl2d ↦ (((phaseCoordCLE d z).2 j : ℝ) : ℂ))
      (by fun_prop) (hasPolyBound_momCoord d j)) =
      ContSesqForm.coordObsForm (0, EuclideanSpace.single j (1 : ℝ)) := by
  ext φ ψ
  rw [weylForm_apply, ofPolyBound_apply, ContSesqForm.coordObsForm_apply]
  dsimp only
  rw [neg_zero, sympOpCLM_single_zero, inner_toLp_complex_eq_integral]
  have hpull := (measurePreserving_phaseCoordCLE_symm d).integral_comp
    (phaseCoordCLE d).symm.toHomeomorph.measurableEmbedding
    (fun z : Eucl2d ↦ wignerSchwartz φ ψ z • (((phaseCoordCLE d z).2 j : ℝ) : ℂ))
  have hint_prod : Integrable (fun p : Eucl × Eucl ↦
      (p.2 j : ℂ) * wignerSchwartz φ ψ ((phaseCoordCLE d).symm p)) (volume.prod volume) := by
    let S : 𝓢(Eucl × Eucl, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun p : Eucl × Eucl ↦ (p.2 j : ℂ))
      (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm (wignerSchwartz φ ψ))
    refine (integrable_prod_of_schwartz S).congr (.of_forall fun p ↦ ?_)
    dsimp only [S]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phase_snd_coord j),
      compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]
  rw [← hpull]
  have hrew : (fun p : Eucl × Eucl ↦ wignerSchwartz φ ψ ((phaseCoordCLE d).symm p) •
        (((phaseCoordCLE d ((phaseCoordCLE d).symm p)).2 j : ℝ) : ℂ)) =
      fun p : Eucl × Eucl ↦ (p.2 j : ℂ) * wignerSchwartz φ ψ ((phaseCoordCLE d).symm p) := by
    funext p; rw [ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_comm]
  rw [hrew, integral_prod _ hint_prod]
  let ej : Eucl := EuclideanSpace.single j (1 : ℝ)
  let H : 𝓢(Eucl × Eucl, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) (prodMul φ (conjCLE Eucl ψ))
  have hslice (u : Eucl) :
      ∫ ξ : Eucl, (ξ j : ℂ) * wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) =
        ((2 : ℝ)⁻¹ : ℂ) * (star (ψ u) * momOpCLM j φ u + star (momOpCLM j ψ u) * φ u) := by
    let g_u : 𝓢(Eucl, ℂ) := sliceRightCLM ℂ u H
    have hslice_eq : (⇑g_u : Eucl → ℂ) =
        fun v : Eucl ↦ φ (u + (2 : ℝ)⁻¹ • v) * star (ψ (u - (2 : ℝ)⁻¹ • v)) := by
      funext v
      simp [g_u, H, sliceRightCLM_apply, compCLMOfContinuousLinearEquiv_apply, prodMul_apply]
    have hfn (ξ : Eucl) :
        (ξ j : ℂ) * wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) =
          ((2 * π) ^ d : ℂ)⁻¹ *
            ((2 * π * (((2 * π)⁻¹ • ξ) j : ℂ)) * (𝓕 g_u : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ)) := by
      have hw : wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) =
          ((2 * π) ^ d : ℂ)⁻¹ * (𝓕 g_u : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ) := by
        rw [wignerSchwartz_phaseCoordCLE_symm, fourier_coe, hslice_eq]
      rw [hw]
      have h2pi : (2 * π : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp [h2pi]
      push_cast; ring
    simp_rw [hfn, integral_const_mul,
      integral_comp_inv_two_pi (fun ζ : Eucl ↦ (2 * π * (ζ j : ℂ)) * (𝓕 g_u : 𝓢(Eucl, ℂ)) ζ)]
    have hfour (ζ : Eucl) :
        (2 * π * (ζ j : ℂ)) * (𝓕 g_u : 𝓢(Eucl, ℂ)) ζ =
          (-Complex.I) * (𝓕 (∂_{ej} g_u) : 𝓢(Eucl, ℂ)) ζ := by
      have hf := fourier_lineDerivOp_apply g_u ej ζ
      rw [EuclideanSpace.inner_single_right, one_mul, smul_eq_mul] at hf
      rw [hf]
      have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
      calc (2 * π * (ζ j : ℂ)) * (𝓕 g_u : 𝓢(Eucl, ℂ)) ζ
          = ((-Complex.I) * Complex.I) * ((2 * π * (ζ j : ℂ)) * (𝓕 g_u : 𝓢(Eucl, ℂ)) ζ) := by
            rw [hI, one_mul]
        _ = (-Complex.I) * ((2 * π * Complex.I * (ζ j : ℂ)) * (𝓕 g_u : 𝓢(Eucl, ℂ)) ζ) := by
            ring
    simp_rw [hfour, integral_const_mul]
    have hinv0 : ∫ ζ : Eucl, (𝓕 (∂_{ej} g_u) : 𝓢(Eucl, ℂ)) ζ =
        (𝓕⁻ (𝓕 (∂_{ej} g_u) : 𝓢(Eucl, ℂ)) : 𝓢(Eucl, ℂ)) 0 := by
      rw [fourierInv_coe, Real.fourierInv_eq]; simp
    rw [hinv0, fourierInv_fourier_eq]
    dsimp only [g_u, H]
    rw [lineDerivOp_sliceRight_wignerShear φ ψ u j, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul]
    simp only [momOpCLM_apply, smul_eq_mul, star_mul', star_neg, Complex.star_def, Complex.conj_I,
      neg_neg]
    push_cast; ring
  simp_rw [hslice, integral_const_mul]
  let mulBilin : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hint₁ : Integrable (fun u : Eucl ↦ star (ψ u) * momOpCLM j φ u) volume :=
    (pairing mulBilin (conjCLE Eucl ψ) (momOpCLM j φ)).integrable.congr
      (.of_forall fun u ↦ by simp [mulBilin])
  have hint₂ : Integrable (fun u : Eucl ↦ star (momOpCLM j ψ u) * φ u) volume :=
    (pairing mulBilin (conjCLE Eucl (momOpCLM j ψ)) φ).integrable.congr
      (.of_forall fun u ↦ by simp [mulBilin])
  rw [integral_add hint₁ hint₂]
  have hsymm : ∫ u : Eucl, star (momOpCLM j ψ u) * φ u =
      ∫ u : Eucl, star (ψ u) * momOpCLM j φ u := by
    have hi := integral_inner_momOpCLM j ψ φ
    simpa only [RCLike.inner_apply', Complex.star_def] using hi.symm
  rw [hsymm, ← two_mul]
  push_cast; ring

end CanonicalSymbols

/-! ### 5. Non-vacuity witnesses -/

section NonVacuity

variable {d : ℕ}

local notation "Eucl" => EuclideanSpace ℝ (Fin d)
local notation "Eucl2d" => EuclideanSpace ℝ (Fin (2 * d))

private lemma inner_hermite_zero_self :
    ⟪(hermitePiSchwartz d 0).toLp 2 (volume : Measure Eucl),
      (hermitePiSchwartz d 0).toLp 2 (volume : Measure Eucl)⟫_ℂ = 1 := by
  rw [inner_toLp_complex_eq_integral]
  have hconj (x : Eucl) : star (hermitePiSchwartz d 0 x) = hermitePiSchwartz d 0 x := by
    rw [← SchwartzMap.conjCLE_apply, conjCLE_hermitePiSchwartz]
  simp_rw [hconj]
  have hc := hermiteCoeffCLM_hermitePiSchwartz d 0 0
  rw [hermiteCoeffCLM_apply] at hc
  simpa only [↓reduceIte] using hc

/-- Non-vacuity witness: the Weyl quantization of the constant symbol `1 : ℂ` is nonzero for
every dimension `d`. -/
theorem weylForm_one_ne_zero :
    weylForm (ofPolyBound (fun _ : Eucl2d ↦ (1 : ℂ)) continuous_const (HasPolyBound.const 1)) ≠
      0 := by
  intro h0
  let ψ₀ := hermitePiSchwartz d 0
  have heval := congrArg (fun A : ContSesqForm Eucl ℂ ℂ ↦ A ψ₀ ψ₀) h0
  rw [weylForm_one, ContSesqForm.identityForm_apply, ContSesqForm.zero_apply,
    inner_hermite_zero_self] at heval
  exact one_ne_zero heval

private lemma integral_pos_of_continuous_nonneg_single {f : Eucl → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ u, 0 ≤ f u) (hf_int : Integrable f volume) {u₀ : Eucl} (hu₀ : 0 < f u₀) :
    0 < ∫ u : Eucl, f u := by
  refine lt_of_le_of_ne (integral_nonneg hf_nn) (fun hzero ↦ ?_)
  have hu := congrFun ((hf_cont.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hzero.symm)) u₀
  simp [hu] at hu₀

private lemma integrable_norm_sq_schwartz (φ : 𝓢(Eucl, ℂ)) :
    Integrable (fun u : Eucl ↦ ‖φ u‖ ^ 2) volume := by
  let mulBilin : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hp : Integrable (fun u : Eucl ↦ mulBilin (conjCLE Eucl φ u) (φ u)) volume :=
    (SchwartzMap.pairing mulBilin (conjCLE Eucl φ) φ).integrable
  refine hp.norm.congr (.of_forall fun u ↦ ?_)
  simp [mulBilin, sq]

private lemma integral_inner_self_ne_zero {φ : 𝓢(Eucl, ℂ)} {u₀ : Eucl} (hu₀ : φ u₀ ≠ 0) :
    ∫ u : Eucl, ⟪φ u, φ u⟫_ℂ ≠ 0 := by
  have hfn : (fun u : Eucl ↦ ⟪φ u, φ u⟫_ℂ) = fun u : Eucl ↦ ((‖φ u‖ ^ 2 : ℝ) : ℂ) := by
    funext u; rw [RCLike.inner_apply', RCLike.conj_mul]; norm_cast
  rw [hfn, integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact (integral_pos_of_continuous_nonneg_single (φ.continuous.norm.pow 2)
    (fun _ ↦ sq_nonneg _) (integrable_norm_sq_schwartz φ)
    (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hu₀))).ne'

private lemma hermite_zero_ne_zero (u : Eucl) : hermitePiSchwartz d 0 u ≠ 0 := by
  simp only [hermitePiSchwartz_apply, Pi.zero_apply, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies]
  intro i
  rw [Complex.ofReal_ne_zero, TauCeti.hermiteFunction_zero]
  positivity

/-- Non-vacuity witness: the Weyl quantization of the `j`-th position coordinate `x_j` is nonzero
for every `d` and every `j : Fin d`. -/
theorem weylForm_posCoord_ne_zero (j : Fin d) :
    weylForm (ofPolyBound (fun z : Eucl2d ↦ (((phaseCoordCLE d z).1 j : ℝ) : ℂ))
      (by fun_prop) (hasPolyBound_posCoord d j)) ≠ 0 := by
  intro h0
  let ψ₀ := hermitePiSchwartz d 0
  let φ := posOpCLM j ψ₀
  have heval := congrArg (fun A : ContSesqForm Eucl ℂ ℂ ↦ A φ ψ₀) h0
  rw [weylForm_posCoord j, ContSesqForm.coordObsForm_apply, ContSesqForm.zero_apply] at heval
  have hsymp : sympOpCLM (F := ℂ) ((0 : Eucl), -EuclideanSpace.single j (1 : ℝ)) =
      posOpCLM j := by
    rw [show ((0 : Eucl), -EuclideanSpace.single j (1 : ℝ)) =
        -((0 : Eucl), EuclideanSpace.single j (1 : ℝ)) by ext <;> simp,
      sympOpCLM_neg, sympOpCLM_zero_single, neg_neg]
  rw [hsymp, inner_toLp_eq_integral, integral_inner_posOpCLM] at heval
  let u₀ : Eucl := EuclideanSpace.single j (1 : ℝ)
  have hu₀ : φ u₀ ≠ 0 := by
    rw [posOpCLM_apply j ψ₀ u₀, show u₀ j = 1 from by simp [u₀], Complex.ofReal_one, one_smul]
    exact hermite_zero_ne_zero u₀
  exact integral_inner_self_ne_zero hu₀ heval

/-- Non-vacuity witness: the Weyl quantization of the `j`-th momentum coordinate `ξ_j` is nonzero
for every `d` and every `j : Fin d`. -/
theorem weylForm_momCoord_ne_zero (j : Fin d) :
    weylForm (ofPolyBound (fun z : Eucl2d ↦ (((phaseCoordCLE d z).2 j : ℝ) : ℂ))
      (by fun_prop) (hasPolyBound_momCoord d j)) ≠ 0 := by
  intro h0
  let ψ₀ := hermitePiSchwartz d 0
  let φ := momOpCLM j ψ₀
  have heval := congrArg (fun A : ContSesqForm Eucl ℂ ℂ ↦ A φ ψ₀) h0
  rw [weylForm_momCoord j, ContSesqForm.coordObsForm_apply, ContSesqForm.zero_apply] at heval
  dsimp only at heval
  rw [neg_zero, sympOpCLM_single_zero, inner_toLp_eq_integral,
    integral_inner_momOpCLM] at heval
  let ej : Eucl := EuclideanSpace.single j (1 : ℝ)
  have hderiv (u : Eucl) : ∂_{ej} ψ₀ u = -(u j : ℂ) * ψ₀ u := by
    have hψ_exp : (⇑ψ₀ : Eucl → ℂ) = fun x : Eucl ↦
        ((Real.sqrt (Real.sqrt Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
          Complex.exp (-((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) := by
      funext x
      have hprod : (∏ i : Fin d, ((TauCeti.hermiteFunction 0 (x i) : ℝ) : ℂ)) =
          (((∏ i : Fin d, Real.exp (-(x i ^ 2 / 2))) /
            Real.sqrt (Real.sqrt Real.pi) ^ d : ℝ) : ℂ) := by
        simp only [TauCeti.hermiteFunction_zero, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hexp : ∏ i : Fin d, Real.exp (-(x i ^ 2 / 2)) = Real.exp (-(‖x‖ ^ 2 / 2)) := by
        rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
        congr 1
        simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_neg_distrib]
      rw [show ψ₀ x = ∏ i : Fin d, ((TauCeti.hermiteFunction 0 (x i) : ℝ) : ℂ) from
          hermitePiSchwartz_apply d 0 x,
        hprod, hexp, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg, div_eq_mul_inv,
        mul_comm]
    have hnorm_fd : HasFDerivAt (fun x : Eucl ↦ ‖x‖ ^ 2) ((2 : ℕ) • innerSL ℝ u) u :=
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    have hexp_fd : HasFDerivAt (fun x : Eucl ↦ Complex.exp (-((‖x‖ ^ 2 / 2 : ℝ) : ℂ)))
        (Complex.exp (-((‖u‖ ^ 2 / 2 : ℝ) : ℂ)) •
          ((-2⁻¹ : ℂ) • (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ u)))) u := by
      have harg : HasFDerivAt (fun x : Eucl ↦ -((‖x‖ ^ 2 / 2 : ℝ) : ℂ))
          ((-2⁻¹ : ℂ) • (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ u))) u := by
        have h1 : (fun x : Eucl ↦ -((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) =
            fun x ↦ (-2⁻¹ : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
          funext x; push_cast; ring
        rw [h1]
        exact (Complex.ofRealCLM.hasFDerivAt.comp u hnorm_fd).const_mul (-2⁻¹ : ℂ)
      exact (Complex.hasDerivAt_exp _).comp_hasFDerivAt u harg
    have hfd := hexp_fd.const_mul (((Real.sqrt (Real.sqrt Real.pi) ^ d : ℝ) : ℂ)⁻¹)
    rw [lineDerivOp_apply_eq_fderiv, hψ_exp, hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply ℝ, ej, smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial,
      one_mul, nsmul_eq_mul, Nat.cast_ofNat]
    push_cast; ring
  have hu₀ : φ ej ≠ 0 := by
    rw [show φ ej = -Complex.I • ∂_{ej} ψ₀ ej from rfl, hderiv ej,
      show ej j = 1 from by simp [ej]]
    rw [Complex.ofReal_one, smul_eq_mul, neg_one_mul, neg_mul_neg]
    exact mul_ne_zero Complex.I_ne_zero (hermite_zero_ne_zero ej)
  exact integral_inner_self_ne_zero hu₀ heval

/-- Non-vacuity witness: for any nontrivial complex Hilbert space `K`, the Weyl quantization of the
constant identity operator symbol `z ↦ ContinuousLinearMap.id ℂ K` is Hermitian and nonzero. -/
theorem weylForm_id_op_witness {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] :
    let f : 𝓢'(Eucl2d, K →L[ℂ] K) :=
      ofPolyBound (fun _ : Eucl2d ↦ ContinuousLinearMap.id ℂ K) continuous_const
        (HasPolyBound.const _)
    (weylForm f).IsHermitian ∧ weylForm f ≠ 0 := by
  intro f
  refine ⟨weylForm_ofPolyBound_isHermitian continuous_const (HasPolyBound.const _) fun _ ↦ ?_, ?_⟩
  · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
  · intro h0
    let ψ₀ := hermitePiSchwartz d 0
    have heval := congrArg (fun A : ContSesqForm Eucl ℂ (K →L[ℂ] K) ↦ A ψ₀ ψ₀) h0
    rw [weylForm_const (ContinuousLinearMap.id ℂ K), ContSesqForm.postcomp_apply,
      ContSesqForm.identityForm_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContSesqForm.zero_apply, inner_hermite_zero_self,
      one_smul] at heval
    obtain ⟨v, hv⟩ := exists_ne (0 : K)
    exact hv (by simpa using DFunLike.congr_fun heval v)

end NonVacuity

end TemperedDistribution
