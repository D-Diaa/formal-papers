/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.Fourier.LaplacianSymbol

import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Whole-Space Sobolev Space $H^2(E; \mathbb{C})$ and Weak Laplacian

On a finite-dimensional real inner product space $E$ equipped with its Borel $\sigma$-algebra and
Lebesgue measure `volume`, this module defines the whole-space Sobolev domain
`PaperLib.MeasureTheory.sobolevH2 E` ($H^2(E; \mathbb{C}) \subseteq L^2(E; \mathbb{C})$) via the
unitary angular-frequency Bochner–Plancherel equivalence `Lp.bochnerPlancherelEquiv E ℂ`, together
with the weak Laplacian `PaperLib.MeasureTheory.weakLaplacian E : sobolevH2 E →ₗ[ℂ] L²(E; ℂ)`.

We establish the Plancherel Dirichlet energy identity
`⟪weakLaplacian E ψ, ψ⟫_ℂ = -∫ p, (‖p‖ ^ 2 : ℂ) * ‖(Lp.bochnerPlancherelEquiv E ℂ ψ) p‖ ^ 2` and
dissipativity `(⟪weakLaplacian E ψ, ψ⟫_ℂ).re ≤ 0`, and prove compatibility with the classical
Schwartz Laplacian: every Schwartz function `φ : 𝓢(E, ℂ)` embeds into `sobolevH2 E` with
`weakLaplacian E ⟨φ.toLp 2 volume, _⟩ = (Δ φ).toLp 2 volume`. All declarations are proved
`sorry`-free under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.sobolevH2`: the whole-space Sobolev subspace $H^2(E; \mathbb{C})$ as a
  `Submodule ℂ (Lp ℂ 2 (volume : Measure E))`.
* `PaperLib.MeasureTheory.weakLaplacian`: the weak Laplacian
  `sobolevH2 E →ₗ[ℂ] Lp ℂ 2 (volume : Measure E)` acting on the angular Fourier side by
  multiplication with `-(‖p‖ ^ 2 : ℂ)`.

## Main results

* `PaperLib.MeasureTheory.mem_sobolevH2_iff`: Fourier characterization of membership in
  `sobolevH2 E`.
* `PaperLib.MeasureTheory.memLp_neg_norm_sq_bochnerPlancherel`: $L^2$-membership of
  `p ↦ -(‖p‖ ^ 2 : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ ψ) p` for `ψ : sobolevH2 E`.
* `PaperLib.MeasureTheory.bochnerPlancherel_weakLaplacian`: almost-everywhere action of
  `weakLaplacian E` under `Lp.bochnerPlancherelEquiv E ℂ`.
* `PaperLib.MeasureTheory.inner_weakLaplacian_eq_neg_integral`,
  `PaperLib.MeasureTheory.re_inner_weakLaplacian_nonpos`: Plancherel Dirichlet energy identity and
  nonpositivity of `Re ⟪weakLaplacian E ψ, ψ⟫_ℂ`.
* `PaperLib.MeasureTheory.schwartz_mem_sobolevH2`,
  `PaperLib.MeasureTheory.weakLaplacian_schwartz_eq_laplacian`: embedding of `𝓢(E, ℂ)` into
  `sobolevH2 E` and agreement of `weakLaplacian E` with the classical Schwartz Laplacian `Δ φ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  DOI `10.1007/978-3-642-61497-2`.
* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge University Press, 1995,
  DOI `10.1017/cbo9780511623721`.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, American Mathematical Society, 2009,
  DOI `10.1090/gsm/099`.
-/

public section
noncomputable section

open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace Laplacian SchwartzMap

namespace PaperLib.MeasureTheory

section Definitions

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Whole-space Sobolev space `H²(E; ℂ)` characterized on the angular Fourier side as those
`ψ ∈ L²(E; ℂ)` for which `p ↦ (‖p‖ ^ 2 : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ ψ) p` belongs to
`L²(E; ℂ)`. -/
def sobolevH2 : Submodule ℂ (Lp ℂ 2 (volume : Measure E)) where
  carrier :=
    {ψ : Lp ℂ 2 (volume : Measure E) |
      MemLp (fun p : E ↦ (‖p‖ ^ 2 : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ ψ) p) 2 volume}
  zero_mem' := (MemLp.zero (p := 2) (μ := (volume : Measure E))).ae_eq (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with p hp
    rw [map_zero, hp, Pi.zero_apply, mul_zero])
  add_mem' {ψ₁ ψ₂} h₁ h₂ := (h₁.add h₂).ae_eq (by
    filter_upwards [Lp.coeFn_add (Lp.bochnerPlancherelEquiv E ℂ ψ₁)
      (Lp.bochnerPlancherelEquiv E ℂ ψ₂)] with p hp
    rw [map_add, hp, Pi.add_apply, Pi.add_apply, mul_add])
  smul_mem' c {ψ} hψ := (hψ.const_smul c).ae_eq (by
    filter_upwards [Lp.coeFn_smul c (Lp.bochnerPlancherelEquiv E ℂ ψ)] with p hp
    simp only [map_smul, hp, Pi.smul_apply, smul_eq_mul]; ring)

end Definitions

section SobolevProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Membership in `sobolevH2 E` holds if and only if
`p ↦ (‖p‖ ^ 2 : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ ψ) p` belongs to `L²(E; ℂ)`. -/
@[simp, grind =]
theorem mem_sobolevH2_iff (ψ : Lp ℂ 2 (volume : Measure E)) :
    ψ ∈ sobolevH2 E ↔
      MemLp (fun p : E ↦ (‖p‖ ^ 2 : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ ψ) p) 2 volume :=
  Iff.rfl

/-- Multiplying the angular Bochner–Plancherel transform of an `H²(E; ℂ)` function by `-‖p‖²`
stays in `L²(E; ℂ)`. -/
theorem memLp_neg_norm_sq_bochnerPlancherel (ψ : sobolevH2 E) :
    MemLp (fun p : E ↦ -(‖p‖ ^ 2 : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p)
      2 volume :=
  (ψ.2.neg).ae_eq (.of_forall fun p ↦ by dsimp only [Pi.neg_apply]; ring)

end SobolevProperties

section WeakLaplacian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weak Laplacian `Δ : H²(E; ℂ) →ₗ[ℂ] L²(E; ℂ)` defined on the angular Fourier side by
multiplication with `-‖p‖²`. -/
def weakLaplacian : sobolevH2 E →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun ψ := (Lp.bochnerPlancherelEquiv E ℂ).symm
    ((memLp_neg_norm_sq_bochnerPlancherel ψ).toLp _)
  map_add' ψ₁ ψ₂ := by
    apply (Lp.bochnerPlancherelEquiv E ℂ).injective
    simp only [LinearIsometryEquiv.apply_symm_apply, map_add]
    refine Lp.ext ?_
    filter_upwards [(memLp_neg_norm_sq_bochnerPlancherel (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_neg_norm_sq_bochnerPlancherel ψ₁).toLp _)
        ((memLp_neg_norm_sq_bochnerPlancherel ψ₂).toLp _),
      (memLp_neg_norm_sq_bochnerPlancherel ψ₁).coeFn_toLp,
      (memLp_neg_norm_sq_bochnerPlancherel ψ₂).coeFn_toLp,
      Lp.coeFn_add (Lp.bochnerPlancherelEquiv E ℂ (ψ₁ : Lp ℂ 2 volume))
        (Lp.bochnerPlancherelEquiv E ℂ (ψ₂ : Lp ℂ 2 volume))] with p h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Submodule.coe_add, map_add, h5, Pi.add_apply]; ring
  map_smul' c ψ := by
    apply (Lp.bochnerPlancherelEquiv E ℂ).injective
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
    refine Lp.ext ?_
    filter_upwards [(memLp_neg_norm_sq_bochnerPlancherel (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_neg_norm_sq_bochnerPlancherel ψ).toLp _),
      (memLp_neg_norm_sq_bochnerPlancherel ψ).coeFn_toLp,
      Lp.coeFn_smul c (Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume))] with p h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Submodule.coe_smul, map_smul, h4,
      Pi.smul_apply, smul_eq_mul]; ring

end WeakLaplacian

section FourierAndEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Under `Lp.bochnerPlancherelEquiv E ℂ`, `weakLaplacian E ψ` acts almost everywhere by
multiplication with `-(‖p‖ ^ 2 : ℂ)`. -/
theorem bochnerPlancherel_weakLaplacian (ψ : sobolevH2 E) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ (weakLaplacian E ψ)) : E → ℂ) =ᵐ[volume]
      fun p : E ↦ -(‖p‖ ^ 2 : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p := by
  change (⇑((Lp.bochnerPlancherelEquiv E ℂ)
    ((Lp.bochnerPlancherelEquiv E ℂ).symm
      ((memLp_neg_norm_sq_bochnerPlancherel ψ).toLp _))) : E → ℂ) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_neg_norm_sq_bochnerPlancherel ψ).coeFn_toLp

/-- **Plancherel Dirichlet Energy Identity**: for `ψ ∈ sobolevH2 E`, the $L^2$ inner product
`⟪weakLaplacian E ψ, ψ⟫_ℂ` equals
`-∫ p : E, (‖p‖ ^ 2 : ℂ) * ‖(Lp.bochnerPlancherelEquiv E ℂ ψ) p‖ ^ 2`. -/
theorem inner_weakLaplacian_eq_neg_integral (ψ : sobolevH2 E) :
    ⟪weakLaplacian E ψ, (ψ : Lp ℂ 2 volume)⟫_ℂ =
      -∫ p : E, (‖p‖ ^ 2 : ℂ) *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p‖ ^ 2 := by
  let U := Lp.bochnerPlancherelEquiv E ℂ
  have hinner :
      ⟪U (weakLaplacian E ψ), U (ψ : Lp ℂ 2 volume)⟫_ℂ =
        ∫ p : E, -((‖p‖ ^ 2 : ℂ) * ‖(U (ψ : Lp ℂ 2 volume)) p‖ ^ 2) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [bochnerPlancherel_weakLaplacian ψ] with p hp
    rw [hp, RCLike.inner_apply, map_mul, map_neg, map_pow, Complex.conj_ofReal, neg_mul,
      mul_neg, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc ⟪weakLaplacian E ψ, (ψ : Lp ℂ 2 volume)⟫_ℂ
      = ⟪U (weakLaplacian E ψ), U (ψ : Lp ℂ 2 volume)⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ∫ p : E, -((‖p‖ ^ 2 : ℂ) * ‖(U (ψ : Lp ℂ 2 volume)) p‖ ^ 2) := hinner
    _ = -∫ p : E, (‖p‖ ^ 2 : ℂ) * ‖(U (ψ : Lp ℂ 2 volume)) p‖ ^ 2 := integral_neg _

/-- Dissipativity of the weak Laplacian: `(⟪weakLaplacian E ψ, ψ⟫_ℂ).re ≤ 0` for every
`ψ ∈ sobolevH2 E`. -/
theorem re_inner_weakLaplacian_nonpos (ψ : sobolevH2 E) :
    (⟪weakLaplacian E ψ, (ψ : Lp ℂ 2 volume)⟫_ℂ).re ≤ 0 := by
  have heq :
      (fun p : E ↦ (‖p‖ ^ 2 : ℂ) *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p‖ ^ 2) =
        fun p : E ↦ ((‖p‖ ^ 2 *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (ψ : Lp ℂ 2 volume)) p‖ ^ 2 : ℝ) : ℂ) := by
    ext p; push_cast; ring
  rw [inner_weakLaplacian_eq_neg_integral ψ, heq, integral_complex_ofReal, Complex.neg_re,
    Complex.ofReal_re, neg_nonpos]
  exact integral_nonneg fun p ↦ by positivity

end FourierAndEnergy

section SchwartzCompatibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma coeFn_bochnerPlancherelEquiv_schwartz (φ : 𝓢(E, ℂ)) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 (volume : Measure E))) : E → ℂ) =ᵐ[volume]
      fun p : E ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕 φ) ((2 * Real.pi)⁻¹ • p) := by
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  rw [LinearIsometryEquiv.congr_fun (Lp.bochnerPlancherelEquiv_def (E := E) (H := ℂ))
      (φ.toLp 2 volume), LinearIsometryEquiv.trans_apply]
  change (⇑(Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ _)
    (𝓕 (φ.toLp 2 volume))) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc ((𝓕 φ).toLp 2 volume),
    (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp ((𝓕 φ).coeFn_toLp 2 volume)]
    with p h1 h2
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]

private lemma schwartz_fourier_smul_fourierInv_apply (c : ℝ) (f : 𝓢(E, ℂ)) (x : E) :
    (𝓕 (c • 𝓕⁻ f)) x = (c : ℂ) * f x := by
  have hinv : 𝓕 (𝓕⁻ (f : E → ℂ)) = (f : E → ℂ) :=
    f.continuous.fourier_fourierInv_eq f.integrable (𝓕 f).integrable
  have hmap : 𝓕 (c • 𝓕⁻ f) = c • 𝓕 (𝓕⁻ f) := by simp
  rw [hmap, smul_apply, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hinv]
  simp only [Complex.real_smul]

private lemma coeFn_bochnerPlancherelEquiv_schwartz_laplacian (φ : 𝓢(E, ℂ)) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ ((Δ φ).toLp 2 (volume : Measure E))) : E → ℂ) =ᵐ[volume]
      fun p : E ↦
        -(‖p‖ ^ 2 : ℂ) * (Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 (volume : Measure E))) p := by
  filter_upwards [coeFn_bochnerPlancherelEquiv_schwartz φ,
    coeFn_bochnerPlancherelEquiv_schwartz (Δ φ)] with p hp hlap_p
  rw [hp, hlap_p, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    SchwartzMap.fourierMultiplierCLM_apply, schwartz_fourier_smul_fourierInv_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  simp only [Complex.real_smul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsc : -(2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ * ‖p‖) ^ 2 = -‖p‖ ^ 2 := by
    field_simp [hpi]
  have hscC : (((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((((2 * Real.pi)⁻¹ * ‖p‖) ^ 2 : ℝ) : ℂ)) =
      -((‖p‖ : ℂ) ^ 2) := by
    rw [← Complex.ofReal_pow]; exact_mod_cast hsc
  linear_combination
    ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (𝓕 φ) ((2 * Real.pi)⁻¹ • p)) * hscC

/-- Every Schwartz function `φ : 𝓢(E, ℂ)` belongs to `sobolevH2 E` via `φ.toLp 2 volume`. -/
theorem schwartz_mem_sobolevH2 (φ : 𝓢(E, ℂ)) :
    φ.toLp 2 (volume : Measure E) ∈ sobolevH2 E := by
  rw [mem_sobolevH2_iff]
  have hlap := Lp.memLp ((Lp.bochnerPlancherelEquiv E ℂ) ((Δ φ).toLp 2 (volume : Measure E)))
  refine hlap.neg.ae_eq ?_
  filter_upwards [coeFn_bochnerPlancherelEquiv_schwartz_laplacian φ] with p hp
  rw [Pi.neg_apply, hp]
  ring

/-- On a Schwartz function `φ : 𝓢(E, ℂ)`, `weakLaplacian E` coincides with the classical Schwartz
Laplacian `(Δ φ).toLp 2 volume`. -/
theorem weakLaplacian_schwartz_eq_laplacian (φ : 𝓢(E, ℂ)) :
    weakLaplacian E ⟨φ.toLp 2 (volume : Measure E), schwartz_mem_sobolevH2 φ⟩ =
      (Δ φ).toLp 2 (volume : Measure E) := by
  apply (Lp.bochnerPlancherelEquiv E ℂ).injective
  refine Lp.ext ?_
  filter_upwards [bochnerPlancherel_weakLaplacian
      ⟨φ.toLp 2 (volume : Measure E), schwartz_mem_sobolevH2 φ⟩,
    coeFn_bochnerPlancherelEquiv_schwartz_laplacian φ] with p h1 h2
  exact h1.trans h2.symm

end SchwartzCompatibility

end PaperLib.MeasureTheory
