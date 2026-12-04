/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Spectral.FeynmanHellmann
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite-Dimensional Reduced Resolvents and $C^2$ Simple-Eigenvalue Perturbation Branches

Finite-dimensional spectral existence of one- and two-vector reduced resolvents
(`LinearMap.IsSymmetric.HasReducedResolvent`, `LinearMap.IsSymmetric.HasTwoVecReducedResolvent`) for
self-adjoint operators on finite-dimensional complex Hilbert spaces, together with local $C^2$
real-parameter eigenvalue and unit-eigenvector branches (`ContDiffAt ℝ 2`) around any simple
eigenvalue via the real Banach-space implicit function theorem (`ContDiffAt.implicitFunction`),
paired with first- and second-order Feynman–Hellmann formulas and concrete witnesses.

## Main declarations

* `LinearMap.IsSymmetric.exists_hasReducedResolvent`: existence of `G^⊥(E₀)` for a simple
  eigenpair `(E₀, ψ)` of a self-adjoint operator on a finite-dimensional complex Hilbert space.
* `LinearMap.IsSymmetric.exists_hasTwoVecReducedResolvent`: existence of `G^{⊥⊥}(E₀)` for a
  simple eigenpair `(E₀, ψ)` and an orthogonal simple eigenpair `(mathcalE, Ψ)` (`mathcalE ≠ E₀`).
* `LinearMap.IsSymmetric.exists_contDiffAt_simpleEigenpair`: for a $C^2$ one-parameter family of
  self-adjoint operators `H : ℝ → E →L[ℂ] E` near `θ₀` on a finite-dimensional complex Hilbert
  space with simple unit eigenpair `(E₀, ψ₀)` at `θ₀`, there exist `C^2` branches `E_eig : ℝ → ℝ`
  and `ψ : ℝ → E` near `θ₀` with `E_eig θ₀ = E₀`, `ψ θ₀ = ψ₀`, `‖ψ θ‖ = 1`,
  `H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ`, simplicity and spectral isolation near `θ₀`,
  `ContDiffAt ℝ 2`, and the first- and second-order Feynman–Hellmann formulas at `θ₀`.
* `LinearMap.IsSymmetric.simpleEigenvalueC2_twoByTwo_witness`: concrete $2 \times 2$ Hermitian
  witness with off-diagonal perturbation.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace LinearMap

namespace IsSymmetric

section FiniteDimReducedResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma isSelfAdjoint_isSymmetric_coe [CompleteSpace E] {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) : (H : E →ₗ[ℂ] E).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH

/-- **Existence of One-Vector Reduced Resolvent in Finite Dimension**:
If `H` is self-adjoint on a finite-dimensional complex Hilbert space `E` and `ψ` spans the
`E₀`-eigenspace (`H ψ = (E₀ : ℂ) • ψ` and every `E₀`-eigenvector is a scalar multiple of `ψ`),
then a bounded reduced resolvent `R` satisfying `HasReducedResolvent H E₀ ψ R` exists. -/
theorem exists_hasReducedResolvent [FiniteDimensional ℂ E] {H : E →L[ℂ] E}
    (hH : (H : E →ₗ[ℂ] E).IsSymmetric) {E₀ : ℝ} {ψ : E}
    (hψ_eig : H ψ = (E₀ : ℂ) • ψ)
    (hsimp : ∀ v : E, H v = (E₀ : ℂ) • v → ∃ c : ℂ, v = c • ψ) :
    ∃ R : E →L[ℂ] E, HasReducedResolvent H E₀ ψ R := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let n : ℕ := Module.finrank ℂ E
  let b : OrthonormalBasis (Fin n) ℂ E := hH.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hH.eigenvalues rfl
  let coeff : Fin n → ℂ := fun i ↦
    if μ i = E₀ then 0 else ((μ i - E₀ : ℝ) : ℂ)⁻¹
  let Rlin : E →ₗ[ℂ] E :=
    ∑ i : Fin n, coeff i • (LinearMap.toSpanSingleton ℂ E (b i)).comp
      ((innerSL ℂ (b i)).toLinearMap)
  let R : E →L[ℂ] E := Rlin.toContinuousLinearMap
  have hR_repr : ∀ v : E, ∀ i : Fin n, b.repr (R v) i = coeff i * ⟪b i, v⟫_ℂ := by
    intro v i
    change (b.repr (Rlin v)).ofLp i = coeff i * ⟪b i, v⟫_ℂ
    simp only [Rlin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, map_sum, map_smul, ContinuousLinearMap.coe_coe,
      coe_innerSL_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    have hsum : (∑ x : Fin n, coeff x * (⟪b x, v⟫_ℂ * (b.repr (b x)).ofLp i)) =
        coeff i * (⟪b i, v⟫_ℂ * (b.repr (b i)).ofLp i) := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)
      rw [b.repr_self, PiLp.ofLp_single, Pi.single_eq_of_ne hji.symm, mul_zero, mul_zero]
    rw [hsum, b.repr_self, PiLp.ofLp_single, Pi.single_eq_same, mul_one]
  have hzero_coeff : ∀ v : E, ∀ i : Fin n, μ i = E₀ → ⟪ψ, v⟫_ℂ = 0 →
      ⟪b i, v⟫_ℂ = 0 := by
    intro v i hμ horth
    have hbi_eig : H (b i) = (E₀ : ℂ) • b i := by
      have h1 : H (b i) = ((μ i : ℝ) : ℂ) • b i := hH.apply_eigenvectorBasis rfl i
      rw [h1, hμ]
    obtain ⟨c, hc⟩ := hsimp (b i) hbi_eig
    rw [hc, inner_smul_left, horth, mul_zero]
  have hψ_vanish : ∀ i : Fin n, μ i ≠ E₀ → ⟪b i, ψ⟫_ℂ = 0 := by
    intro i hne
    have h1 : ((μ i : ℝ) : ℂ) * ⟪b i, ψ⟫_ℂ = ((E₀ : ℝ) : ℂ) * ⟪b i, ψ⟫_ℂ := by
      have hadj : ⟪H (b i), ψ⟫_ℂ = ⟪b i, H ψ⟫_ℂ := hH (b i) ψ
      have hbi_eig : H (b i) = ((μ i : ℝ) : ℂ) • b i := hH.apply_eigenvectorBasis rfl i
      rw [hbi_eig, hψ_eig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hadj
      exact hadj
    have hnz : ((μ i - E₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hsub : ((μ i - E₀ : ℝ) : ℂ) * ⟪b i, ψ⟫_ℂ = 0 := by
      push_cast; linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left hnz
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · apply b.repr.injective
    ext i
    rw [map_zero, PiLp.zero_apply, hR_repr]
    by_cases hμ : μ i = E₀
    · simp [coeff, hμ]
    · simp [hψ_vanish i hμ]
  · intro w
    have hψ_repr : ∀ i : Fin n, coeff i ≠ 0 → ⟪ψ, b i⟫_ℂ = 0 := by
      intro i hc
      have hne : μ i ≠ E₀ := fun heq ↦ hc (by simp [coeff, heq])
      rw [← inner_conj_symm, hψ_vanish i hne, map_zero]
    rw [← b.sum_repr (R w), inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_right]
    change (b.repr (R w)).ofLp i * ⟪ψ, b i⟫_ℂ = 0
    rw [hR_repr]
    by_cases hc : coeff i = 0
    · simp [hc]
    · rw [hψ_repr i hc, mul_zero]
  · intro w hw
    apply b.repr.injective
    ext i
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    have heig_repr : b.repr (H (R w)) i = (μ i : ℂ) * b.repr (R w) i :=
      hH.eigenvectorBasis_apply_self_apply rfl (R w) i
    rw [heig_repr, hR_repr, b.repr_apply_apply]
    by_cases hμ : μ i = E₀
    · rw [hzero_coeff w i hμ hw]
      simp [coeff, hμ]
    · have hnz : ((μ i - E₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hμ)
      simp only [coeff, hμ, ↓reduceIte]
      calc (μ i : ℂ) * (((μ i - E₀ : ℝ) : ℂ)⁻¹ * ⟪b i, w⟫_ℂ) - (E₀ : ℂ) *
            (((μ i - E₀ : ℝ) : ℂ)⁻¹ * ⟪b i, w⟫_ℂ)
          = (((μ i - E₀ : ℝ) : ℂ) * ((μ i - E₀ : ℝ) : ℂ)⁻¹) * ⟪b i, w⟫_ℂ := by
              push_cast; ring
        _ = ⟪b i, w⟫_ℂ := by rw [mul_inv_cancel₀ hnz, one_mul]
  · intro w hw
    apply b.repr.injective
    ext i
    have heig_repr : b.repr (H w) i = (μ i : ℂ) * b.repr w i :=
      hH.eigenvectorBasis_apply_self_apply rfl w i
    rw [b.repr_apply_apply, b.repr_apply_apply] at heig_repr
    rw [hR_repr, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_smul_right, heig_repr, b.repr_apply_apply]
    by_cases hμ : μ i = E₀
    · rw [hzero_coeff w i hμ hw]
      simp [coeff, hμ]
    · have hnz : ((μ i - E₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hμ)
      simp only [coeff, hμ, ↓reduceIte]
      calc ((μ i - E₀ : ℝ) : ℂ)⁻¹ * ((μ i : ℂ) * ⟪b i, w⟫_ℂ - (E₀ : ℂ) * ⟪b i, w⟫_ℂ)
          = (((μ i - E₀ : ℝ) : ℂ)⁻¹ * ((μ i - E₀ : ℝ) : ℂ)) * ⟪b i, w⟫_ℂ := by
              push_cast; ring
        _ = ⟪b i, w⟫_ℂ := by rw [inv_mul_cancel₀ hnz, one_mul]

/-- **Existence of Two-Vector Reduced Resolvent in Finite Dimension**:
If `H` is self-adjoint on a finite-dimensional complex Hilbert space `E`, `(E₀, ψ)` and
`(mathcalE, Ψ)` are simple eigenpairs (`mathcalE ≠ E₀`), then a two-vector reduced resolvent `R₂`
satisfying `HasTwoVecReducedResolvent H E₀ ψ Ψ R₂` exists. -/
theorem exists_hasTwoVecReducedResolvent [FiniteDimensional ℂ E] {H : E →L[ℂ] E}
    (hH : (H : E →ₗ[ℂ] E).IsSymmetric) {E₀ mathcalE : ℝ} {ψ Ψ : E}
    (hψ_eig : H ψ = (E₀ : ℂ) • ψ)
    (hΨ_eig : H Ψ = (mathcalE : ℂ) • Ψ)
    (hsimp_ψ : ∀ v : E, H v = (E₀ : ℂ) • v → ∃ c : ℂ, v = c • ψ)
    (hsimp_Ψ : ∀ v : E, H v = (mathcalE : ℂ) • v → ∃ c : ℂ, v = c • Ψ) :
    ∃ R₂ : E →L[ℂ] E, HasTwoVecReducedResolvent H E₀ ψ Ψ R₂ := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let n : ℕ := Module.finrank ℂ E
  let b : OrthonormalBasis (Fin n) ℂ E := hH.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hH.eigenvalues rfl
  let coeff : Fin n → ℂ := fun i ↦
    if μ i = E₀ ∨ μ i = mathcalE then 0 else ((μ i - E₀ : ℝ) : ℂ)⁻¹
  let Rlin : E →ₗ[ℂ] E :=
    ∑ i : Fin n, coeff i • (LinearMap.toSpanSingleton ℂ E (b i)).comp
      ((innerSL ℂ (b i)).toLinearMap)
  let R₂ : E →L[ℂ] E := Rlin.toContinuousLinearMap
  have hR_repr : ∀ v : E, ∀ i : Fin n, b.repr (R₂ v) i = coeff i * ⟪b i, v⟫_ℂ := by
    intro v i
    change (b.repr (Rlin v)).ofLp i = coeff i * ⟪b i, v⟫_ℂ
    simp only [Rlin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, map_sum, map_smul, ContinuousLinearMap.coe_coe,
      coe_innerSL_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    have hsum : (∑ x : Fin n, coeff x * (⟪b x, v⟫_ℂ * (b.repr (b x)).ofLp i)) =
        coeff i * (⟪b i, v⟫_ℂ * (b.repr (b i)).ofLp i) := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)
      rw [b.repr_self, PiLp.ofLp_single, Pi.single_eq_of_ne hji.symm, mul_zero, mul_zero]
    rw [hsum, b.repr_self, PiLp.ofLp_single, Pi.single_eq_same, mul_one]
  have horth_of_eig : ∀ (u : E) (μ₀ : ℝ), H u = (μ₀ : ℂ) • u →
      ∀ i : Fin n, μ i ≠ μ₀ → ⟪b i, u⟫_ℂ = 0 := by
    intro u μ₀ hu i hne
    have h1 : ((μ i : ℝ) : ℂ) * ⟪b i, u⟫_ℂ = ((μ₀ : ℝ) : ℂ) * ⟪b i, u⟫_ℂ := by
      have hadj : ⟪H (b i), u⟫_ℂ = ⟪b i, H u⟫_ℂ := hH (b i) u
      have hbi_eig : H (b i) = ((μ i : ℝ) : ℂ) • b i := hH.apply_eigenvectorBasis rfl i
      rw [hbi_eig, hu, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hadj
      exact hadj
    have hnz : ((μ i - μ₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hsub : ((μ i - μ₀ : ℝ) : ℂ) * ⟪b i, u⟫_ℂ = 0 := by push_cast; linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left hnz
  have hzero_coeff : ∀ v : E, ∀ i : Fin n, (μ i = E₀ ∨ μ i = mathcalE) →
      ⟪ψ, v⟫_ℂ = 0 → ⟪Ψ, v⟫_ℂ = 0 → ⟪b i, v⟫_ℂ = 0 := by
    intro v i hμ hwψ hwΨ
    rcases hμ with hμ | hμ
    · have hbi : H (b i) = (E₀ : ℂ) • b i := by
        have h1 : H (b i) = ((μ i : ℝ) : ℂ) • b i := hH.apply_eigenvectorBasis rfl i
        rw [h1, hμ]
      obtain ⟨c, hc⟩ := hsimp_ψ (b i) hbi
      rw [hc, inner_smul_left, hwψ, mul_zero]
    · have hbi : H (b i) = (mathcalE : ℂ) • b i := by
        have h1 : H (b i) = ((μ i : ℝ) : ℂ) • b i := hH.apply_eigenvectorBasis rfl i
        rw [h1, hμ]
      obtain ⟨c, hc⟩ := hsimp_Ψ (b i) hbi
      rw [hc, inner_smul_left, hwΨ, mul_zero]
  refine ⟨R₂, ?_, ?_, ?_, ?_, ?_⟩
  · apply b.repr.injective; ext i
    rw [map_zero, PiLp.zero_apply, hR_repr]
    by_cases hμ : μ i = E₀ ∨ μ i = mathcalE
    · simp [coeff, hμ]
    · have hne : μ i ≠ E₀ := fun h ↦ hμ (Or.inl h)
      simp [horth_of_eig ψ E₀ hψ_eig i hne]
  · apply b.repr.injective; ext i
    rw [map_zero, PiLp.zero_apply, hR_repr]
    by_cases hμ : μ i = E₀ ∨ μ i = mathcalE
    · simp [coeff, hμ]
    · have hne : μ i ≠ mathcalE := fun h ↦ hμ (Or.inr h)
      simp [horth_of_eig Ψ mathcalE hΨ_eig i hne]
  · intro w
    have horth_vanish : ∀ (u : E) (μ₀ : ℝ), H u = (μ₀ : ℂ) • u →
        ∀ i : Fin n, μ i ≠ μ₀ → ⟪u, b i⟫_ℂ = 0 := fun u μ₀ hu i hne ↦ by
      rw [← inner_conj_symm, horth_of_eig u μ₀ hu i hne, map_zero]
    constructor
    · rw [← b.sum_repr (R₂ w), inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_right]
      change (b.repr (R₂ w)).ofLp i * ⟪ψ, b i⟫_ℂ = 0
      rw [hR_repr]
      by_cases hμ : μ i = E₀ ∨ μ i = mathcalE
      · simp [coeff, hμ]
      · rw [horth_vanish ψ E₀ hψ_eig i (fun h ↦ hμ (Or.inl h)), mul_zero]
    · rw [← b.sum_repr (R₂ w), inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_right]
      change (b.repr (R₂ w)).ofLp i * ⟪Ψ, b i⟫_ℂ = 0
      rw [hR_repr]
      by_cases hμ : μ i = E₀ ∨ μ i = mathcalE
      · simp [coeff, hμ]
      · rw [horth_vanish Ψ mathcalE hΨ_eig i (fun h ↦ hμ (Or.inr h)), mul_zero]
  · intro w hwψ hwΨ
    apply b.repr.injective; ext i
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    have heig_repr : b.repr (H (R₂ w)) i = (μ i : ℂ) * b.repr (R₂ w) i :=
      hH.eigenvectorBasis_apply_self_apply rfl (R₂ w) i
    rw [heig_repr, hR_repr, b.repr_apply_apply]
    by_cases hμ : μ i = E₀ ∨ μ i = mathcalE
    · rw [hzero_coeff w i hμ hwψ hwΨ]
      simp [coeff, hμ]
    · have hne : μ i ≠ E₀ := fun h ↦ hμ (Or.inl h)
      have hnz : ((μ i - E₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
      simp only [coeff, hμ, ↓reduceIte]
      calc (μ i : ℂ) * (((μ i - E₀ : ℝ) : ℂ)⁻¹ * ⟪b i, w⟫_ℂ) - (E₀ : ℂ) *
            (((μ i - E₀ : ℝ) : ℂ)⁻¹ * ⟪b i, w⟫_ℂ)
          = (((μ i - E₀ : ℝ) : ℂ) * ((μ i - E₀ : ℝ) : ℂ)⁻¹) * ⟪b i, w⟫_ℂ := by
              push_cast; ring
        _ = ⟪b i, w⟫_ℂ := by rw [mul_inv_cancel₀ hnz, one_mul]
  · intro w hwψ hwΨ
    apply b.repr.injective; ext i
    have heig_repr : b.repr (H w) i = (μ i : ℂ) * b.repr w i :=
      hH.eigenvectorBasis_apply_self_apply rfl w i
    rw [b.repr_apply_apply, b.repr_apply_apply] at heig_repr
    rw [hR_repr, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_smul_right, heig_repr, b.repr_apply_apply]
    by_cases hμ : μ i = E₀ ∨ μ i = mathcalE
    · rw [hzero_coeff w i hμ hwψ hwΨ]
      simp [coeff, hμ]
    · have hne : μ i ≠ E₀ := fun h ↦ hμ (Or.inl h)
      have hnz : ((μ i - E₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
      simp only [coeff, hμ, ↓reduceIte]
      calc ((μ i - E₀ : ℝ) : ℂ)⁻¹ * ((μ i : ℂ) * ⟪b i, w⟫_ℂ - (E₀ : ℂ) * ⟪b i, w⟫_ℂ)
          = (((μ i - E₀ : ℝ) : ℂ)⁻¹ * ((μ i - E₀ : ℝ) : ℂ)) * ⟪b i, w⟫_ℂ := by
              push_cast; ring
        _ = ⟪b i, w⟫_ℂ := by rw [inv_mul_cancel₀ hnz, one_mul]

end FiniteDimReducedResolvent

section C2SimpleEigenvaluePerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma mem_span_of_orthogonalProjectionOnto_eq_zero [CompleteSpace E] {ψ₀ u : E}
    (hψ₀_norm : ‖ψ₀‖ = 1) (hP : ((ℂ ∙ ψ₀)ᗮ : Submodule ℂ E).orthogonalProjectionOnto u = 0) :
    u = ⟪ψ₀, u⟫_ℂ • ψ₀ := by
  have hu_mem : u ∈ (ℂ ∙ ψ₀) := by
    have hmem_orth : u ∈ ((ℂ ∙ ψ₀)ᗮ : Submodule ℂ E)ᗮ :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp hP
    have hcl : (ℂ ∙ ψ₀ : Submodule ℂ E).topologicalClosure = (ℂ ∙ ψ₀) :=
      (ℂ ∙ ψ₀ : Submodule ℂ E).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
    rw [Submodule.orthogonal_orthogonal_eq_closure, hcl] at hmem_orth
    exact hmem_orth
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_mem
  have h1 : ⟪ψ₀, c • ψ₀⟫_ℂ = c := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₀_norm]
    norm_num
  rw [h1]

private noncomputable def orthSubOp (H₀ : E →L[ℂ] E) (E₀ : ℝ) (ψ₀ : E) :
    ((ℂ ∙ ψ₀)ᗮ : Submodule ℂ E) →L[ℂ] ((ℂ ∙ ψ₀)ᗮ : Submodule ℂ E) :=
  let W : Submodule ℂ E := (ℂ ∙ ψ₀)ᗮ
  let P₀ : E →L[ℂ] W := W.orthogonalProjectionOnto
  { toLinearMap :=
      { toFun := fun w ↦ P₀ (H₀ (w : E) - (E₀ : ℂ) • (w : E))
        map_add' := fun w₁ w₂ ↦ by
          apply Subtype.ext
          have harg : H₀ ((w₁ + w₂ : W) : E) - (E₀ : ℂ) • ((w₁ + w₂ : W) : E) =
              (H₀ (w₁ : E) - (E₀ : ℂ) • (w₁ : E)) +
                (H₀ (w₂ : E) - (E₀ : ℂ) • (w₂ : E)) := by
            simp only [Submodule.coe_add, map_add, smul_add]; abel
          change (P₀ (H₀ ((w₁ + w₂ : W) : E) - (E₀ : ℂ) • ((w₁ + w₂ : W) : E)) : E) =
            (P₀ (H₀ (w₁ : E) - (E₀ : ℂ) • (w₁ : E)) : E) +
              (P₀ (H₀ (w₂ : E) - (E₀ : ℂ) • (w₂ : E)) : E)
          rw [harg, map_add, Submodule.coe_add]
        map_smul' := fun c w ↦ by
          apply Subtype.ext
          have harg : H₀ ((c • w : W) : E) - (E₀ : ℂ) • ((c • w : W) : E) =
              c • (H₀ (w : E) - (E₀ : ℂ) • (w : E)) := by
            simp only [SetLike.val_smul, map_smul, smul_sub, smul_comm c (E₀ : ℂ)]
          change (P₀ (H₀ ((c • w : W) : E) - (E₀ : ℂ) • ((c • w : W) : E)) : E) =
            c • (P₀ (H₀ (w : E) - (E₀ : ℂ) • (w : E)) : E)
          rw [harg, map_smul, SetLike.val_smul] }
    cont := (P₀.continuous.comp ((H₀.continuous.comp continuous_subtype_val).sub
      (continuous_const.smul continuous_subtype_val))) }

private lemma orthSubOp_apply (H₀ : E →L[ℂ] E) (E₀ : ℝ) (ψ₀ : E)
    (w : ((ℂ ∙ ψ₀)ᗮ : Submodule ℂ E)) :
    orthSubOp H₀ E₀ ψ₀ w =
      ((ℂ ∙ ψ₀)ᗮ : Submodule ℂ E).orthogonalProjectionOnto (H₀ (w : E) - (E₀ : ℂ) • (w : E)) :=
  rfl

private lemma isUnit_orthSubOp [FiniteDimensional ℂ E] {H₀ : E →L[ℂ] E}
    (hH₀ : (H₀ : E →ₗ[ℂ] E).IsSymmetric) {E₀ : ℝ} {ψ₀ : E}
    (hψ₀_norm : ‖ψ₀‖ = 1) (hψ₀_eig : H₀ ψ₀ = (E₀ : ℂ) • ψ₀)
    (hsimp : ∀ v : E, H₀ v = (E₀ : ℂ) • v → ∃ c : ℂ, v = c • ψ₀) :
    (orthSubOp H₀ E₀ ψ₀).IsInvertible := by
  let W : Submodule ℂ E := (ℂ ∙ ψ₀)ᗮ
  let P₀ : E →L[ℂ] W := W.orthogonalProjectionOnto
  let L₀ : W →L[ℂ] W := orthSubOp H₀ E₀ ψ₀
  have hL_inj : Function.Injective (L₀ : W →ₗ[ℂ] W) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_orth : (w : E) ∈ (ℂ ∙ ψ₀)ᗮ := w.2
    have hψ_w : ⟪ψ₀, (w : E)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hw_orth
    have hHw_orth : H₀ (w : E) - (E₀ : ℂ) • (w : E) ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hadj : ⟪ψ₀, H₀ (w : E)⟫_ℂ = ⟪H₀ ψ₀, (w : E)⟫_ℂ := (hH₀ ψ₀ (w : E)).symm
      rw [inner_sub_right, inner_smul_right, hadj, hψ₀_eig, inner_smul_left, Complex.conj_ofReal,
        hψ_w, mul_zero, sub_self]
    have hP₀_id : (P₀ (H₀ (w : E) - (E₀ : ℂ) • (w : E)) : E) =
        H₀ (w : E) - (E₀ : ℂ) • (w : E) := by
      have h1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨H₀ (w : E) - (E₀ : ℂ) • (w : E), hHw_orth⟩ : W)
      exact congrArg Subtype.val h1
    have hL_val : H₀ (w : E) - (E₀ : ℂ) • (w : E) = 0 := by
      rw [← hP₀_id]
      exact congrArg Subtype.val hw
    have hw_eig : H₀ (w : E) = (E₀ : ℂ) • (w : E) := sub_eq_zero.mp hL_val
    obtain ⟨c, hc⟩ := hsimp (w : E) hw_eig
    have hc0 : c = 0 := by
      have h1 : ⟪ψ₀, (w : E)⟫_ℂ = c * ⟪ψ₀, ψ₀⟫_ℂ := by rw [hc, inner_smul_right]
      have hnorm : ⟪ψ₀, ψ₀⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hψ₀_norm]; norm_num
      rw [hψ_w, hnorm, mul_one] at h1
      exact h1.symm
    apply Subtype.ext
    rw [hc, hc0, zero_smul, ZeroMemClass.coe_zero]
  have hL_surj : Function.Surjective (L₀ : W →ₗ[ℂ] W) :=
    LinearMap.injective_iff_surjective.mp hL_inj
  let e : W ≃ₗ[ℂ] W := LinearEquiv.ofBijective (L₀ : W →ₗ[ℂ] W) ⟨hL_inj, hL_surj⟩
  let ec : W ≃L[ℂ] W := e.toContinuousLinearEquiv
  have hec : (ec : W →L[ℂ] W) = orthSubOp H₀ E₀ ψ₀ := by ext w; rfl
  rw [← hec]
  exact ContinuousLinearMap.isInvertible_equiv

private lemma isInvertible_orthSubOp_prodMap [FiniteDimensional ℂ E]
    {H₀ : E →L[ℂ] E} (hH₀ : (H₀ : E →ₗ[ℂ] E).IsSymmetric) {E₀ : ℝ} {ψ₀ : E}
    (hψ₀_norm : ‖ψ₀‖ = 1) (hψ₀_eig : H₀ ψ₀ = (E₀ : ℂ) • ψ₀)
    (hsimp : ∀ v : E, H₀ v = (E₀ : ℂ) • v → ∃ c : ℂ, v = c • ψ₀) :
    ((orthSubOp H₀ E₀ ψ₀).restrictScalars ℝ |>.prodMap
      (-ContinuousLinearMap.id ℝ ℝ)).IsInvertible := by
  let W : Submodule ℂ E := (ℂ ∙ ψ₀)ᗮ
  let L₀ : W →L[ℂ] W := orthSubOp H₀ E₀ ψ₀
  have hL₀_inv : L₀.IsInvertible := isUnit_orthSubOp hH₀ hψ₀_norm hψ₀_eig hsimp
  let D₂ : W × ℝ →L[ℝ] W × ℝ := (L₀.restrictScalars ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  let D₂inv : W × ℝ →L[ℝ] W × ℝ :=
    (L₀.inverse.restrictScalars ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := D₂inv) ?_ ?_
  · apply ContinuousLinearMap.ext
    rintro ⟨w, r⟩
    refine Prod.ext ?_ ?_
    · change L₀ (L₀.inverse w) = w
      exact hL₀_inv.self_apply_inverse w
    · change -(-r) = r
      exact neg_neg r
  · apply ContinuousLinearMap.ext
    rintro ⟨w, r⟩
    refine Prod.ext ?_ ?_
    · change L₀.inverse (L₀ w) = w
      exact hL₀_inv.inverse_apply_self w
    · change -(-r) = r
      exact neg_neg r

end C2SimpleEigenvaluePerturbation

private noncomputable def cScalarToRealOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℂ →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ((c • ContinuousLinearMap.id ℂ E) : E →L[ℂ] E).restrictScalars ℝ
      map_add' := fun c₁ c₂ ↦ by ext x; simp [add_smul]
      map_smul' := fun r c ↦ by
        ext x
        change ((r • c) • x) = r • (c • x)
        rw [smul_assoc] }
    1
    fun c ↦ by
      rw [one_mul, ContinuousLinearMap.opNorm_le_iff (norm_nonneg c)]
      intro x
      simp only [ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_mk, AddHom.coe_mk,
        smul_apply, ContinuousLinearMap.id_apply, norm_smul]
      exact le_rfl

private noncomputable def opToRealCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.restrictScalars ℝ
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    1
    fun A ↦ by
      rw [one_mul, ContinuousLinearMap.opNorm_le_iff (norm_nonneg A)]
      intro v
      exact ContinuousLinearMap.le_opNorm A v

section SimpleEigenpairBranch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma hasDerivAt_deriv_of_contDiffAt_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {x₀ : ℝ} (hf : ContDiffAt ℝ 2 f x₀) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x₀) x₀ := by
  have h1 : ContDiffAt ℝ 1 (deriv f) x₀ := hf.derivWithin (m := 1) (by norm_num)
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ :=
    (h1.differentiableAt (by norm_num)).hasDerivAt
  have heq : deriv (deriv f) x₀ = iteratedDeriv 2 f x₀ := by
    have : deriv (deriv f) = iteratedDeriv 2 f := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact congrFun this x₀
  exact heq ▸ h2

/-- **Local $C^2$ Simple-Eigenpair Perturbation and Feynman–Hellmann Theorem**:
Let `E` be a finite-dimensional complex Hilbert space and `H : ℝ → E →L[ℂ] E` be a one-parameter
family of bounded linear operators that is symmetric near `θ₀` (`(H θ : E →ₗ[ℂ] E).IsSymmetric`,
i.e. self-adjoint) and $C^2$ at `θ₀` (`ContDiffAt ℝ 2 H θ₀`). Suppose `(E₀, ψ₀)` is a simple
unit eigenpair of `H θ₀`, i.e., `‖ψ₀‖ = 1`, `H θ₀ ψ₀ = (E₀ : ℂ) • ψ₀`, and every
`E₀`-eigenvector of `H θ₀` is a scalar multiple of `ψ₀`. Then there exist local $C^2$ branches
`E_eig : ℝ → ℝ` and `ψ : ℝ → E` at `θ₀` (`ContDiffAt ℝ 2`) and a radius `r₀ > 0` such that:
1. `E_eig θ₀ = E₀` and `ψ θ₀ = ψ₀`;
2. eventually near `θ₀`, `‖ψ θ‖ = 1`, `H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ`, `E_eig θ` is a simple
   eigenvalue of `H θ`, and any real eigenvalue `μ` of `H θ` in `(|μ - E₀| < r₀)` equals `E_eig θ`;
3. for any reduced resolvent `R` of `H θ₀` at `E₀` along `ψ₀` (which exists),
   `deriv E_eig θ₀ = RCLike.re ⟪ψ₀, deriv H θ₀ ψ₀⟫_ℂ` and
   `iteratedDeriv 2 E_eig θ₀ =
     RCLike.re ⟪ψ₀, iteratedDeriv 2 H θ₀ ψ₀⟫_ℂ -
       2 * RCLike.re ⟪deriv H θ₀ ψ₀, R (deriv H θ₀ ψ₀)⟫_ℂ`. -/
theorem exists_contDiffAt_simpleEigenpair [FiniteDimensional ℂ E]
    {H : ℝ → E →L[ℂ] E} {θ₀ : ℝ} {E₀ : ℝ} {ψ₀ : E}
    (hH_sa : ∀ᶠ θ in 𝓝 θ₀, (H θ : E →ₗ[ℂ] E).IsSymmetric)
    (hH_c2 : ContDiffAt ℝ 2 H θ₀)
    (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_eig : H θ₀ ψ₀ = (E₀ : ℂ) • ψ₀)
    (hsimp : ∀ v : E, H θ₀ v = (E₀ : ℂ) • v → ∃ c : ℂ, v = c • ψ₀) :
    ∃ (E_eig : ℝ → ℝ) (ψ : ℝ → E) (r₀ : ℝ),
      0 < r₀ ∧
      ContDiffAt ℝ 2 E_eig θ₀ ∧
      ContDiffAt ℝ 2 ψ θ₀ ∧
      E_eig θ₀ = E₀ ∧
      ψ θ₀ = ψ₀ ∧
      (∀ᶠ θ in 𝓝 θ₀,
        ‖ψ θ‖ = 1 ∧
        H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ ∧
        (∀ v : E, H θ v = (E_eig θ : ℂ) • v → ∃ c : ℂ, v = c • ψ θ) ∧
        (∀ (μ : ℝ) (v : E), v ≠ 0 → |μ - E₀| < r₀ → H θ v = (μ : ℂ) • v → μ = E_eig θ)) ∧
      (∀ {R : E →L[ℂ] E}, HasReducedResolvent (H θ₀) E₀ ψ₀ R →
        deriv E_eig θ₀ = RCLike.re ⟪ψ₀, deriv H θ₀ ψ₀⟫_ℂ ∧
        iteratedDeriv 2 E_eig θ₀ =
          RCLike.re ⟪ψ₀, iteratedDeriv 2 H θ₀ ψ₀⟫_ℂ -
            2 * RCLike.re ⟪deriv H θ₀ ψ₀, R (deriv H θ₀ ψ₀)⟫_ℂ) := by
  classical
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let W : Submodule ℂ E := (ℂ ∙ ψ₀)ᗮ
  let P₀ : E →L[ℂ] W := W.orthogonalProjectionOnto
  let P₀R : E →L[ℝ] W := P₀.restrictScalars ℝ
  let inclR : W →L[ℝ] E := (W.subtypeL : W →L[ℂ] E).restrictScalars ℝ
  have hH₀_sym : (H θ₀ : E →ₗ[ℂ] E).IsSymmetric := hH_sa.self_of_nhds
  have hH₀_sa : IsSelfAdjoint (H θ₀) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hH₀_sym
  let L₀ : W →L[ℂ] W := orthSubOp (H θ₀) E₀ ψ₀
  have hL₀_inv : L₀.IsInvertible := isUnit_orthSubOp hH₀_sym hψ₀_norm hψ₀_eig hsimp
  let ℓ_re : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ ψ₀).restrictScalars ℝ)
  let cToRealOp : ℝ →L[ℝ] (E →L[ℝ] E) := (cScalarToRealOp E).comp Complex.ofRealCLM
  let opToReal : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) := opToRealCLM E
  let resMap : ℝ × (W × ℝ) → E := fun p ↦
    (opToReal (H p.1) - cToRealOp p.2.2) (ψ₀ + inclR p.2.1)
  have hres_c2 : ContDiffAt ℝ (2 : ℕ∞ω) resMap (θ₀, (0, E₀)) := by
    have hH_fst : ContDiffAt ℝ (2 : ℕ∞ω) (fun p : ℝ × (W × ℝ) ↦ H p.1) (θ₀, (0, E₀)) :=
      hH_c2.comp (θ₀, (0, E₀)) contDiff_fst.contDiffAt
    have hop : ContDiffAt ℝ (2 : ℕ∞ω) (fun p : ℝ × (W × ℝ) ↦ opToReal (H p.1)) (θ₀, (0, E₀)) :=
      opToReal.contDiff.contDiffAt.comp _ hH_fst
    have hμ : ContDiffAt ℝ (2 : ℕ∞ω) (fun p : ℝ × (W × ℝ) ↦ cToRealOp p.2.2) (θ₀, (0, E₀)) :=
      cToRealOp.contDiff.contDiffAt.comp _ (contDiff_snd.snd.contDiffAt)
    have hv : ContDiffAt ℝ (2 : ℕ∞ω) (fun p : ℝ × (W × ℝ) ↦ ψ₀ + inclR p.2.1) (θ₀, (0, E₀)) :=
      contDiffAt_const.add (inclR.contDiff.contDiffAt.comp _ (contDiff_snd.fst.contDiffAt))
    exact (hop.sub hμ).clm_apply hv
  let G : ℝ × (W × ℝ) → W × ℝ := fun p ↦ (P₀R (resMap p), ℓ_re (resMap p))
  have hG_c2 : ContDiffAt ℝ (2 : ℕ∞ω) G (θ₀, (0, E₀)) :=
    (P₀R.contDiff.contDiffAt.comp _ hres_c2).prodMk (ℓ_re.contDiff.contDiffAt.comp _ hres_c2)
  have hG0 : G (θ₀, (0, E₀)) = (0, 0) := by
    have hres0 : resMap (θ₀, (0, E₀)) = 0 := by
      change H θ₀ (ψ₀ + ((0 : W) : E)) - (E₀ : ℂ) • (ψ₀ + ((0 : W) : E)) = 0
      rw [ZeroMemClass.coe_zero, add_zero, hψ₀_eig, sub_self]
    simp [G, hres0]
  let D₂ : W × ℝ →L[ℝ] W × ℝ := (L₀.restrictScalars ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  have hD₂_inv : D₂.IsInvertible :=
    isInvertible_orthSubOp_prodMap hH₀_sym hψ₀_norm hψ₀_eig hsimp
  have hfderiv_inr : fderiv ℝ G (θ₀, (0, E₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (W × ℝ) = D₂ := by
    have h1 : HasFDerivAt (fun q : W × ℝ ↦ G (θ₀, q))
        (fderiv ℝ G (θ₀, (0, E₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (W × ℝ)) (0, E₀) := by
      have hGdiff : DifferentiableAt ℝ G (θ₀, (0, E₀)) :=
        hG_c2.differentiableAt (by norm_num)
      have hinr : HasFDerivAt (fun q : W × ℝ ↦ (θ₀, q))
          (ContinuousLinearMap.inr ℝ ℝ (W × ℝ)) (0, E₀) := by
        have h0 : HasFDerivAt (fun _ : W × ℝ ↦ θ₀) (0 : W × ℝ →L[ℝ] ℝ) (0, E₀) :=
          hasFDerivAt_const θ₀ (0, E₀)
        exact h0.prodMk (hasFDerivAt_id (0, E₀))
      exact hGdiff.hasFDerivAt.comp (0, E₀) hinr
    have h2 : HasFDerivAt (fun q : W × ℝ ↦ G (θ₀, q)) D₂ (0, E₀) := by
      let A : W × ℝ →L[ℝ] E :=
        { toLinearMap :=
            { toFun := fun q ↦ (H θ₀ (q.1 : E) - (E₀ : ℂ) • (q.1 : E)) - (q.2 : ℂ) • ψ₀
              map_add' := fun q₁ q₂ ↦ by
                simp only [Prod.fst_add, Submodule.coe_add, map_add, smul_add, Prod.snd_add,
                  Complex.ofReal_add, add_smul]
                abel
              map_smul' := fun r q ↦ by
                simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
                change (H θ₀ ((r : ℂ) • (q.1 : E)) - (E₀ : ℂ) • ((r : ℂ) • (q.1 : E))) -
                    ((r : ℂ) * (q.2 : ℂ)) • ψ₀ =
                  (r : ℂ) • ((H θ₀ (q.1 : E) - (E₀ : ℂ) • (q.1 : E)) - (q.2 : ℂ) • ψ₀)
                rw [map_smul, smul_comm (E₀ : ℂ) (r : ℂ), ← smul_sub, ← smul_smul, ← smul_sub] }
          cont := (((H θ₀).continuous.comp continuous_subtype_val).comp continuous_fst).sub
            ((continuous_const.smul continuous_subtype_val).comp continuous_fst) |>.sub
            ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const) }
      have hres_diff : HasFDerivAt (fun q : W × ℝ ↦ resMap (θ₀, q)) A (0, E₀) := by
        have hdiff_sub : HasFDerivAt (fun q : W × ℝ ↦ opToReal (H θ₀) - cToRealOp q.2)
            (-(cToRealOp.comp (ContinuousLinearMap.snd ℝ W ℝ))) (0, E₀) :=
          (cToRealOp.hasFDerivAt.comp (0, E₀)
            (ContinuousLinearMap.snd ℝ W ℝ).hasFDerivAt).const_sub (opToReal (H θ₀))
        have hv_q : HasFDerivAt (fun q : W × ℝ ↦ ψ₀ + inclR q.1)
            (inclR.comp (ContinuousLinearMap.fst ℝ W ℝ)) (0, E₀) :=
          (inclR.hasFDerivAt.comp (0, E₀)
            (ContinuousLinearMap.fst ℝ W ℝ).hasFDerivAt).const_add ψ₀
        have hprod := hdiff_sub.clm_apply hv_q
        have hder_eq :
            (opToReal (H θ₀) - cToRealOp E₀).comp
                (inclR.comp (ContinuousLinearMap.fst ℝ W ℝ)) +
              (-(cToRealOp.comp (ContinuousLinearMap.snd ℝ W ℝ))).flip
                (ψ₀ + inclR 0) = A := by
          apply ContinuousLinearMap.ext
          rintro ⟨w, r⟩
          have h0 : inclR (0 : W) = 0 := map_zero inclR
          change (H θ₀ (w : E) - (E₀ : ℂ) • (w : E)) + -((r : ℂ) • (ψ₀ + inclR 0)) =
            (H θ₀ (w : E) - (E₀ : ℂ) • (w : E)) - (r : ℂ) • ψ₀
          rw [h0, add_zero]
          exact (sub_eq_add_neg _ _).symm
        rw [hder_eq] at hprod
        exact hprod
      have hG_diff' : HasFDerivAt (fun q : W × ℝ ↦ G (θ₀, q))
          ((P₀R.comp A).prod (ℓ_re.comp A)) (0, E₀) :=
        (P₀R.hasFDerivAt.comp (0, E₀) hres_diff).prodMk (ℓ_re.hasFDerivAt.comp (0, E₀) hres_diff)
      have hD₂_eq : (P₀R.comp A).prod (ℓ_re.comp A) = D₂ := by
        apply ContinuousLinearMap.ext
        rintro ⟨w, r⟩
        refine Prod.ext ?_ ?_
        · change P₀ (H θ₀ (w : E) - (E₀ : ℂ) • (w : E) - (r : ℂ) • ψ₀) =
            P₀ (H θ₀ (w : E) - (E₀ : ℂ) • (w : E))
          have hPψ : P₀ ((r : ℂ) • ψ₀) = 0 := by
            rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
            intro u hu
            have hu' : ⟪ψ₀, u⟫_ℂ = 0 :=
              (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hu
            rw [inner_smul_right, ← inner_conj_symm, hu', map_zero, mul_zero]
          rw [map_sub, hPψ, sub_zero]
        · change (⟪ψ₀, H θ₀ (w : E) - (E₀ : ℂ) • (w : E) - (r : ℂ) • ψ₀⟫_ℂ).re = -r
          have h1 : ⟪ψ₀, H θ₀ (w : E) - (E₀ : ℂ) • (w : E)⟫_ℂ = 0 := by
            have hadj : ⟪ψ₀, H θ₀ (w : E)⟫_ℂ = ⟪H θ₀ ψ₀, (w : E)⟫_ℂ := (hH₀_sym ψ₀ (w : E)).symm
            have hw1 : ⟪ψ₀, (w : E)⟫_ℂ = 0 :=
              (Submodule.mem_orthogonal_singleton_iff_inner_right).mp w.2
            rw [inner_sub_right, inner_smul_right, hadj, hψ₀_eig, inner_smul_left,
              Complex.conj_ofReal, hw1, mul_zero, sub_zero]
          rw [inner_sub_right, h1, zero_sub, inner_smul_right,
            inner_self_eq_norm_sq_to_K, hψ₀_norm]
          simp
      rw [hD₂_eq] at hG_diff'
      exact hG_diff'
    exact h1.unique h2
  have hinv : (fderiv ℝ G (θ₀, (0, E₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (W × ℝ)).IsInvertible := by
    rw [hfderiv_inr]; exact hD₂_inv
  let gpair : ℝ → W × ℝ := hG_c2.implicitFunction (by norm_num) hinv
  let wBranch : ℝ → W := fun θ ↦ (gpair θ).1
  let E_eig : ℝ → ℝ := fun θ ↦ (gpair θ).2
  let vBranch : ℝ → E := fun θ ↦ ψ₀ + (wBranch θ : E)
  let ψ : ℝ → E := fun θ ↦ (‖vBranch θ‖)⁻¹ • vBranch θ
  have hgpair_self : gpair θ₀ = (0, E₀) := hG_c2.implicitFunction_apply_self (by norm_num) hinv
  have hw0 : wBranch θ₀ = 0 := congrArg Prod.fst hgpair_self
  have hE0 : E_eig θ₀ = E₀ := congrArg Prod.snd hgpair_self
  have hv0 : vBranch θ₀ = ψ₀ := by simp [vBranch, hw0]
  have hv0_norm : ‖vBranch θ₀‖ = 1 := by rw [hv0, hψ₀_norm]
  have hv0_ne : vBranch θ₀ ≠ 0 := by rw [hv0]; exact fun h ↦ by simp [h] at hψ₀_norm
  have hψ0 : ψ θ₀ = ψ₀ := by simp [ψ, hv0, hψ₀_norm]
  have hgpair_c2 : ContDiffAt ℝ 2 gpair θ₀ :=
    hG_c2.contDiffAt_implicitFunction (by norm_num) hinv
  have hE_c2 : ContDiffAt ℝ 2 E_eig θ₀ := contDiffAt_snd.comp θ₀ hgpair_c2
  have hv_c2 : ContDiffAt ℝ 2 vBranch θ₀ :=
    contDiffAt_const.add ((inclR.contDiff.contDiffAt).comp θ₀ (contDiffAt_fst.comp θ₀ hgpair_c2))
  have hv_norm_c2 : ContDiffAt ℝ 2 (fun θ ↦ ‖vBranch θ‖) θ₀ :=
    ContDiffAt.norm ℂ hv_c2 hv0_ne
  have hψ_c2 : ContDiffAt ℝ 2 ψ θ₀ :=
    (hv_norm_c2.inv (by rw [hv0_norm]; exact one_ne_zero)).smul hv_c2
  have hG_ev : ∀ᶠ θ in 𝓝 θ₀, G (θ, gpair θ) = (0, 0) := by
    filter_upwards [hG_c2.eventually_apply_implicitFunction (by norm_num) hinv] with θ hθ
    exact hθ.trans hG0
  have heq_iff := hG_c2.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at heq_iff
  obtain ⟨U₁, hU₁, U₂, hU₂, hUprod⟩ := heq_iff
  obtain ⟨δ₂, hδ₂, hU₂_ball⟩ := Metric.mem_nhds_iff.mp hU₂
  let L₀inv : W →L[ℂ] W := L₀.inverse
  have hL₀_l : L₀inv * L₀ = 1 := hL₀_inv.inverse_comp_self
  let Cinv : ℝ := max 1 ‖L₀inv‖
  have hCinv_pos : 0 < Cinv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ₂_pos : 0 < δ₂ := hδ₂
  let η : ℝ := min (1 / 4) (δ₂ / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  let r₀ : ℝ := min (δ₂ / 2) (η / (4 * Cinv))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hH_cont : ContinuousAt H θ₀ := (hH_c2.continuousAt).comp continuousAt_id
  have hgpair_cont : ContinuousAt gpair θ₀ := hgpair_c2.continuousAt
  have hE_nhds : ∀ᶠ θ in 𝓝 θ₀, |E_eig θ - E₀| < r₀ / 2 := by
    have h1 := (hgpair_cont.snd).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < r₀ / 2))
    simpa [E_eig, hE0, Real.dist_eq] using h1
  have hH_nhds : ∀ᶠ θ in 𝓝 θ₀, ‖H θ - H θ₀‖ < r₀ := by
    have h1 := hH_cont.eventually (Metric.ball_mem_nhds _ hr₀_pos)
    simpa [dist_eq_norm] using h1
  have hv_ne0 : ∀ᶠ θ in 𝓝 θ₀, vBranch θ ≠ 0 :=
    hv_c2.continuousAt.eventually_ne hv0_ne
  have h_eig_v : ∀ᶠ θ in 𝓝 θ₀, H θ (vBranch θ) = (E_eig θ : ℂ) • vBranch θ := by
    filter_upwards [hH_sa, hG_ev] with θ hθ_sym hGθ
    let u : E := resMap (θ, gpair θ)
    have hP₀u : P₀ u = 0 := by
      have := congrArg Prod.fst hGθ
      simpa [G, P₀R] using this
    have hu_span : u = ⟪ψ₀, u⟫_ℂ • ψ₀ := mem_span_of_orthogonalProjectionOnto_eq_zero hψ₀_norm hP₀u
    have hv_orth : ⟪(wBranch θ : E), ψ₀⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (wBranch θ).2
    have hψ_self : ⟪ψ₀, ψ₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ₀_norm]; norm_num
    have hinner_v : ⟪vBranch θ, u⟫_ℂ = ⟪ψ₀, u⟫_ℂ := by
      calc ⟪vBranch θ, u⟫_ℂ = ⟪ψ₀ + (wBranch θ : E), ⟪ψ₀, u⟫_ℂ • ψ₀⟫_ℂ := by
            rw [← hu_span]
        _ = ⟪ψ₀, u⟫_ℂ * ⟪ψ₀ + (wBranch θ : E), ψ₀⟫_ℂ := inner_smul_right _ _ _
        _ = ⟪ψ₀, u⟫_ℂ * (⟪ψ₀, ψ₀⟫_ℂ + ⟪(wBranch θ : E), ψ₀⟫_ℂ) := by rw [inner_add_left]
        _ = ⟪ψ₀, u⟫_ℂ := by rw [hψ_self, hv_orth, add_zero, mul_one]
    have hu_eq : u = H θ (vBranch θ) - (E_eig θ : ℂ) • vBranch θ := by
      change (opToReal (H θ) - cToRealOp (E_eig θ)) (ψ₀ + inclR (wBranch θ)) =
        H θ (vBranch θ) - (E_eig θ : ℂ) • vBranch θ
      rfl
    have hre_self : (⟪vBranch θ, u⟫_ℂ).im = 0 := by
      have hadj : ⟪H θ (vBranch θ), vBranch θ⟫_ℂ = ⟪vBranch θ, H θ (vBranch θ)⟫_ℂ :=
        hθ_sym (vBranch θ) (vBranch θ)
      have hconj : starRingEnd ℂ ⟪vBranch θ, H θ (vBranch θ)⟫_ℂ =
        ⟪vBranch θ, H θ (vBranch θ)⟫_ℂ := by
        rw [inner_conj_symm]
        exact hadj
      have him1 : (⟪vBranch θ, H θ (vBranch θ)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
      have him2 : (⟪vBranch θ, (E_eig θ : ℂ) • vBranch θ⟫_ℂ).im = 0 := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, sq]
        simp [Complex.mul_im]
      rw [hu_eq, inner_sub_right, Complex.sub_im, him1, him2, sub_zero]
    have hre0 : (⟪ψ₀, u⟫_ℂ).re = 0 := by
      have := congrArg Prod.snd hGθ
      simpa [G, ℓ_re] using this
    have hc0 : ⟪ψ₀, u⟫_ℂ = 0 := Complex.ext hre0 (by rw [← hinner_v]; exact hre_self)
    rw [hu_span, hc0, zero_smul] at hu_eq
    exact sub_eq_zero.mp hu_eq.symm
  have hθ_main : ∀ᶠ θ in 𝓝 θ₀,
      ‖ψ θ‖ = 1 ∧
      H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ ∧
      (∀ v : E, H θ v = (E_eig θ : ℂ) • v → ∃ c : ℂ, v = c • ψ θ) ∧
      (∀ (μ : ℝ) (v : E), v ≠ 0 → |μ - E₀| < r₀ → H θ v = (μ : ℂ) • v → μ = E_eig θ) := by
    filter_upwards [hU₁, hH_sa, hE_nhds, hH_nhds, hv_ne0, h_eig_v] with
      θ hθU₁ hθ_sym hEθ hHθ hvne hveig
    have hψ_norm : ‖ψ θ‖ = 1 := by
      simp only [ψ, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)
    have hψ_eig : H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ := by
      dsimp only [ψ]
      rw [ContinuousLinearMap.map_smul_of_tower, hveig, smul_comm]
    have hisol_pair : ∀ (μ : ℝ) (v : E), v ≠ 0 → |μ - E₀| < r₀ → H θ v = (μ : ℂ) • v →
        μ = E_eig θ ∧ ∃ c : ℂ, v = c • ψ θ := by
      intro μ v hv_ne hμr hv_eig
      let c₀ : ℂ := ⟪ψ₀, v⟫_ℂ
      let w₀ : W := P₀ v
      have hw₀_val : (w₀ : E) = v - c₀ • ψ₀ := by
        have hu_P : P₀ (v - (w₀ : E)) = 0 := by
          apply Subtype.ext
          have hPidem : P₀ (w₀ : E) = w₀ := by
            simp [P₀]
          rw [map_sub, hPidem, sub_self, ZeroMemClass.coe_zero]
        have hspan := mem_span_of_orthogonalProjectionOnto_eq_zero hψ₀_norm hu_P
        have hw_orth : ⟪ψ₀, (w₀ : E)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_right).mp w₀.2
        have hinner : ⟪ψ₀, v - (w₀ : E)⟫_ℂ = c₀ := by
          rw [inner_sub_right, hw_orth, sub_zero]
        rw [hinner] at hspan
        calc (w₀ : E) = v - (v - (w₀ : E)) := by abel
          _ = v - c₀ • ψ₀ := by rw [← hspan]
      have hw₀_norm : ‖w₀‖ ≤ η * ‖v‖ := by
        have hL_eq : L₀ w₀ = P₀ ((H θ₀ - H θ) v + ((μ - E₀ : ℝ) : ℂ) • v) := by
          apply Subtype.ext
          have h1 : H θ₀ (w₀ : E) - (E₀ : ℂ) • (w₀ : E) =
              (H θ₀ v - (E₀ : ℂ) • v) - c₀ • (H θ₀ ψ₀ - (E₀ : ℂ) • ψ₀) := by
            rw [hw₀_val, map_sub, map_smul, smul_sub, smul_sub, smul_comm (E₀ : ℂ) c₀]
            abel
          have hψ_ker : H θ₀ ψ₀ - (E₀ : ℂ) • ψ₀ = 0 := sub_eq_zero.mpr hψ₀_eig
          rw [hψ_ker, smul_zero, sub_zero] at h1
          have h2 : H θ₀ v - (E₀ : ℂ) • v = (H θ₀ - H θ) v + ((μ - E₀ : ℝ) : ℂ) • v := by
            simp only [sub_apply, hv_eig, Complex.ofReal_sub]
            module
          change (P₀ (H θ₀ (w₀ : E) - (E₀ : ℂ) • (w₀ : E)) : E) = _
          rw [h1, h2]
        have hw_inv : w₀ = L₀inv (P₀ ((H θ₀ - H θ) v + ((μ - E₀ : ℝ) : ℂ) • v)) := by
          have := congrArg (fun x ↦ L₀inv x) hL_eq
          change (L₀inv * L₀) w₀ = _ at this
          rw [hL₀_l] at this
          exact this
        calc ‖w₀‖ = ‖L₀inv (P₀ ((H θ₀ - H θ) v + ((μ - E₀ : ℝ) : ℂ) • v))‖ := by rw [hw_inv]
          _ ≤ ‖L₀inv‖ * ‖P₀ ((H θ₀ - H θ) v + ((μ - E₀ : ℝ) : ℂ) • v)‖ := L₀inv.le_opNorm _
          _ ≤ Cinv * ‖(H θ₀ - H θ) v + ((μ - E₀ : ℝ) : ℂ) • v‖ := by
              refine mul_le_mul (le_max_right _ _) ?_ (norm_nonneg _) hCinv_pos.le
              exact le_trans (P₀.le_opNorm _) (by
                simpa [P₀] using mul_le_mul_of_nonneg_right
                  (Submodule.orthogonalProjectionOnto_norm_le (K := W)) (norm_nonneg _))
          _ ≤ Cinv * (‖H θ₀ - H θ‖ * ‖v‖ + |μ - E₀| * ‖v‖) := by
              refine mul_le_mul_of_nonneg_left ?_ hCinv_pos.le
              refine (norm_add_le _ _).trans (add_le_add ((H θ₀ - H θ).le_opNorm v) ?_)
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ Cinv * (2 * r₀ * ‖v‖) := by
              refine mul_le_mul_of_nonneg_left ?_ hCinv_pos.le
              have hnorm_symm : ‖H θ₀ - H θ‖ = ‖H θ - H θ₀‖ := norm_sub_rev _ _
              nlinarith [norm_nonneg v]
          _ ≤ η * ‖v‖ := by
              have h4 : Cinv * (2 * r₀) ≤ η := by
                have hr_le : r₀ ≤ η / (4 * Cinv) := min_le_right _ _
                calc Cinv * (2 * r₀) ≤ Cinv * (2 * (η / (4 * Cinv))) := by gcongr
                  _ = η / 2 := by field_simp [hCinv_pos.ne']; norm_num
                  _ ≤ η := by linarith
              nlinarith [norm_nonneg v]
      have hc₀_ne : c₀ ≠ 0 := by
        intro hc0
        have hv_eq_w : v = (w₀ : E) := by rw [hw₀_val, hc0, zero_smul, sub_zero]
        have hvn : ‖v‖ = ‖w₀‖ := by rw [hv_eq_w]; rfl
        have hη_lt : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        nlinarith
      let w' : W := c₀⁻¹ • w₀
      have hw'_val : (w' : E) = c₀⁻¹ • v - ψ₀ := by
        calc (w' : E) = c₀⁻¹ • (w₀ : E) := rfl
          _ = c₀⁻¹ • (v - c₀ • ψ₀) := by rw [hw₀_val]
          _ = c₀⁻¹ • v - ψ₀ := by rw [smul_sub, smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul]
      have hv_norm_sq : ‖v‖ ^ 2 = ‖c₀‖ ^ 2 + ‖(w₀ : E)‖ ^ 2 := by
        have horth : ⟪c₀ • ψ₀, (w₀ : E)⟫_ℂ = 0 := by
          rw [inner_smul_left,
            (Submodule.mem_orthogonal_singleton_iff_inner_right).mp w₀.2, mul_zero]
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c₀ • ψ₀) (w₀ : E) horth
        have hsum_v : c₀ • ψ₀ + (w₀ : E) = v := by rw [hw₀_val]; abel
        rw [hsum_v, norm_smul, hψ₀_norm, mul_one] at hpyth
        simpa only [sq] using hpyth
      have hw'_norm : ‖w'‖ < δ₂ / 2 := by
        have hw₀_le_quarter : ‖(w₀ : E)‖ ≤ (1 / 4 : ℝ) * ‖v‖ :=
          le_trans hw₀_norm (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
        have hw_sq : ‖(w₀ : E)‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖v‖ ^ 2 := by
          calc ‖(w₀ : E)‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖v‖) ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg (w₀ : E), norm_nonneg v]) hw₀_le_quarter
            _ = (1 / 16 : ℝ) * ‖v‖ ^ 2 := by ring
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
        have h_c_sq : (9 / 16 : ℝ) * ‖v‖ ^ 2 ≤ ‖c₀‖ ^ 2 := by linarith [hv_norm_sq, hw_sq]
        have h_c_lb : (3 / 4 : ℝ) * ‖v‖ ≤ ‖c₀‖ := by
          have hsq : ((3 / 4 : ℝ) * ‖v‖) ^ 2 ≤ ‖c₀‖ ^ 2 := by linarith [h_c_sq]
          exact le_of_sq_le_sq hsq (norm_nonneg c₀)
        have hw'_le : ‖w'‖ = ‖(w₀ : E)‖ / ‖c₀‖ := by
          change ‖c₀⁻¹ • w₀‖ = ‖w₀‖ / ‖c₀‖
          rw [norm_smul, norm_inv, div_eq_inv_mul]
        rw [hw'_le, div_lt_iff₀ (norm_pos_iff.mpr hc₀_ne)]
        have h1 : ‖(w₀ : E)‖ ≤ (δ₂ / 4) * ‖v‖ :=
          le_trans hw₀_norm (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
        have h2 : (δ₂ / 4) * ‖v‖ < (δ₂ / 2) * ((3 / 4 : ℝ) * ‖v‖) := by nlinarith
        have h3 : (δ₂ / 2) * ((3 / 4 : ℝ) * ‖v‖) ≤ (δ₂ / 2) * ‖c₀‖ :=
          mul_le_mul_of_nonneg_left h_c_lb (by positivity)
        linarith
      have hdist_prod : dist (w', μ) (0, E₀) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · simpa [dist_zero_right] using hw'_norm.trans (by linarith)
        · rw [Real.dist_eq]
          exact hμr.trans_le ((min_le_left (δ₂ / 2) _).trans (by linarith))
      have hG_sol : G (θ, (w', μ)) = (0, 0) := by
        have hres_zero : resMap (θ, (w', μ)) = 0 := by
          have hsum : ψ₀ + (w' : E) = c₀⁻¹ • v := by rw [hw'_val]; abel
          change H θ (ψ₀ + (w' : E)) - (μ : ℂ) • (ψ₀ + (w' : E)) = 0
          rw [hsum, map_smul, hv_eig, smul_comm, sub_self]
        simp [G, hres_zero]
      have hg_sol : gpair θ = (w', μ) :=
        (hUprod hθU₁ (hU₂_ball hdist_prod)).mp (hG_sol.trans hG0.symm)
      refine ⟨(congrArg Prod.snd hg_sol).symm, ?_⟩
      have hw_eq : wBranch θ = w' := congrArg Prod.fst hg_sol
      have hv_branch : vBranch θ = c₀⁻¹ • v := by
        dsimp [vBranch]
        rw [hw_eq, hw'_val]
        abel
      refine ⟨c₀ * (‖vBranch θ‖ : ℂ), ?_⟩
      dsimp only [ψ]
      rw [hv_branch]
      have hnorm_ne : ‖c₀⁻¹ • v‖ ≠ 0 := norm_ne_zero_iff.mpr (by rw [← hv_branch]; exact hvne)
      have hnorm_ℂ : (‖c₀⁻¹ • v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
      have hreal_eq : ‖c₀⁻¹ • v‖⁻¹ • (c₀⁻¹ • v) = (‖c₀⁻¹ • v‖ : ℂ)⁻¹ • (c₀⁻¹ • v) := by
        rw [← Complex.ofReal_inv, Complex.coe_smul]
      rw [hreal_eq]
      calc v = (c₀ * c₀⁻¹) • v := by rw [mul_inv_cancel₀ hc₀_ne, one_smul]
        _ = c₀ • (c₀⁻¹ • v) := (smul_smul c₀ c₀⁻¹ v).symm
        _ = ((c₀ * ↑‖c₀⁻¹ • v‖) * (↑‖c₀⁻¹ • v‖)⁻¹) • (c₀⁻¹ • v) := by
            rw [mul_assoc, mul_inv_cancel₀ hnorm_ℂ, mul_one]
        _ = (c₀ * ↑‖c₀⁻¹ • v‖) • ((‖c₀⁻¹ • v‖ : ℂ)⁻¹ • (c₀⁻¹ • v)) :=
            (smul_smul (c₀ * ↑‖c₀⁻¹ • v‖) ((‖c₀⁻¹ • v‖ : ℂ)⁻¹) (c₀⁻¹ • v)).symm
    refine ⟨hψ_norm, hψ_eig, fun v hv ↦ ?_,
      fun μ v hv_ne hμr hv_eig ↦ (hisol_pair μ v hv_ne hμr hv_eig).1⟩
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    · exact (hisol_pair (E_eig θ) v hv0 (hEθ.trans (half_lt_self hr₀_pos)) hv).2
  refine ⟨E_eig, ψ, r₀, hr₀_pos, hE_c2, hψ_c2, hE0, hψ0, hθ_main, ?_⟩
  intro R _
  have hH_ev_c2 : ∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ 2 H θ := hH_c2.eventually (by decide)
  have hE_ev_c2 : ∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ 2 E_eig θ := hE_c2.eventually (by decide)
  have hψ_ev_c2 : ∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ 2 ψ θ := hψ_c2.eventually (by decide)
  have hH_d : ∀ᶠ θ in 𝓝 θ₀, HasDerivAt H (deriv H θ) θ := by
    filter_upwards [hH_ev_c2] with θ hθ
    exact (hθ.differentiableAt (by norm_num)).hasDerivAt
  have hH'_d : HasDerivAt (deriv H) (iteratedDeriv 2 H θ₀) θ₀ :=
    hasDerivAt_deriv_of_contDiffAt_two hH_c2
  have hE_d : ∀ᶠ θ in 𝓝 θ₀, HasDerivAt E_eig (deriv E_eig θ) θ := by
    filter_upwards [hE_ev_c2] with θ hθ
    exact (hθ.differentiableAt (by norm_num)).hasDerivAt
  have hE'_d : HasDerivAt (deriv E_eig) (iteratedDeriv 2 E_eig θ₀) θ₀ :=
    hasDerivAt_deriv_of_contDiffAt_two hE_c2
  have hψ_d : ∀ᶠ θ in 𝓝 θ₀, HasDerivAt ψ (deriv ψ θ) θ := by
    filter_upwards [hψ_ev_c2] with θ hθ
    exact (hθ.differentiableAt (by norm_num)).hasDerivAt
  have hψ'_d : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ θ₀) θ₀ :=
    hasDerivAt_deriv_of_contDiffAt_two hψ_c2
  have hnorm_ev : ∀ᶠ θ in 𝓝 θ₀, ‖ψ θ‖ = 1 := by
    filter_upwards [hθ_main] with θ hθ; exact hθ.1
  have heig_ev : ∀ᶠ θ in 𝓝 θ₀, H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ := by
    filter_upwards [hθ_main] with θ hθ; exact hθ.2.1
  have hH_sa_clm : ∀ᶠ θ in 𝓝 θ₀, IsSelfAdjoint (H θ) := by
    filter_upwards [hH_sa] with θ hθ
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hθ
  have h1 := feynmanHellmann_first hH₀_sa hH_d.self_of_nhds hψ_d.self_of_nhds
    hE_d.self_of_nhds (by rw [hψ0]; exact hψ₀_norm) heig_ev
  have hR' : HasReducedResolvent (H θ₀) (E_eig θ₀) (ψ θ₀) R := by
    rwa [hE0, hψ0]
  have h2 := feynmanHellmann_second hH_sa_clm hH_d hH'_d hψ_d hψ'_d hE_d hE'_d hnorm_ev
    heig_ev hR'
  refine ⟨?_, ?_⟩
  · simpa [hψ0] using h1.2
  · simpa [hψ0] using h2.2

end SimpleEigenpairBranch

/-- **Concrete $2 \times 2$ Non-Diagonal $C^2$ Perturbation Witness**:
For the symmetric real-analytic family
$H(\theta) = \begin{pmatrix} 0 & \theta \\ \theta & 2 \end{pmatrix}$
on $\mathbb{C}^2$ at $\theta_0 = 0$ with $E_0 = 0$ and $\psi_0 = e_0$, there exist $C^2$ branches
$(E(\theta), \psi(\theta))$ satisfying $E'(0) = 0$ and $E''(0) = -1$ (computed from the second-order
Feynman–Hellmann formula with $H'(0) e_0 = e_1$ and $G^\perp(0) e_1 = \frac{1}{2} e_1$). -/
theorem simpleEigenvalueC2_twoByTwo_witness :
    let H : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun θ ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of ![![0, (θ : ℂ)], ![(θ : ℂ), 2]])
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
    ∃ (E_eig : ℝ → ℝ) (ψ : ℝ → EuclideanSpace ℂ (Fin 2)),
      ContDiffAt ℝ 2 E_eig 0 ∧
      ContDiffAt ℝ 2 ψ 0 ∧
      E_eig 0 = 0 ∧
      ψ 0 = ψ₀ ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ), ‖ψ θ‖ = 1 ∧ H θ (ψ θ) = (E_eig θ : ℂ) • ψ θ) ∧
      deriv E_eig 0 = 0 ∧
      iteratedDeriv 2 E_eig 0 = -1 := by
  intro H ψ₀
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, 2]]
  let V₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  let H₀c : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) A₀
  let V₁c : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) V₁
  have hH_eq : H = fun θ : ℝ ↦ H₀c + θ • V₁c := by
    ext θ v i
    have hMat : Matrix.of ![![0, (θ : ℂ)], ![(θ : ℂ), 2]] = A₀ + (θ : ℂ) • V₁ := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [A₀, V₁]
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of ![![0, (θ : ℂ)], ![(θ : ℂ), 2]]) v) i =
      ((H₀c + θ • V₁c) v) i
    rw [hMat, map_add, map_smul]
    rfl
  have hH_sa : ∀ᶠ θ in 𝓝 (0 : ℝ), ((H θ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 2)).IsSymmetric) := Filter.Eventually.of_forall fun θ ↦ by
    rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
      ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint]
    change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of ![![0, (θ : ℂ)], ![(θ : ℂ), 2]])) = _
    rw [← map_star]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hH_c2 : ContDiffAt ℝ 2 H 0 := by
    rw [hH_eq]
    exact contDiffAt_const.add (contDiffAt_id.smul_const V₁c)
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    change ‖EuclideanSpace.basisFun (Fin 2) ℂ 0‖ = 1
    exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  have hH₀_apply : ∀ v : EuclideanSpace ℂ (Fin 2),
      H 0 v = WithLp.toLp 2 ![0, 2 * v 1] := fun v ↦ by
    ext i
    have h1 : (H 0 v) i = (A₀ *ᵥ WithLp.ofLp v) i := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) A₀ v) i = _
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toLpLin_apply (p := 2) (q := 2)]
    rw [h1]
    fin_cases i <;> simp [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hψ₀_eig : H 0 ψ₀ = (0 : ℂ) • ψ₀ := by
    ext i; fin_cases i <;> simp [hH₀_apply, ψ₀, EuclideanSpace.basisFun_apply]
  have hsimp : ∀ v : EuclideanSpace ℂ (Fin 2), H 0 v = (0 : ℂ) • v → ∃ c : ℂ, v = c • ψ₀ := by
    intro v hv
    have hv1 : v 1 = 0 := by
      have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hv
      simp only [hH₀_apply, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_smul, PiLp.zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [ψ₀, EuclideanSpace.basisFun_apply, hv1]
  obtain ⟨E_eig, ψ, r₀, _, hE_c2, hψ_c2, hE0, hψ0, hθ_main, hFH⟩ :=
    exists_contDiffAt_simpleEigenpair hH_sa hH_c2 hψ₀_norm hψ₀_eig hsimp
  let R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![0, (2 : ℂ)⁻¹])
  have hR_apply : ∀ v : EuclideanSpace ℂ (Fin 2),
      R v = WithLp.toLp 2 ![0, (2 : ℂ)⁻¹ * v 1] := fun v ↦ by
    ext i
    have h1 : (R v) i = (Matrix.diagonal ![0, (2 : ℂ)⁻¹] *ᵥ WithLp.ofLp v) i := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![0, (2 : ℂ)⁻¹]) v) i = _
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toLpLin_apply (p := 2) (q := 2)]
    rw [h1]
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hR : HasReducedResolvent (H 0) 0 ψ₀ R := by
    refine ⟨?_, fun w ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · ext i; fin_cases i <;> simp [hR_apply, ψ₀, EuclideanSpace.basisFun_apply]
    · simp [PiLp.inner_apply, ψ₀, EuclideanSpace.basisFun_apply, hR_apply]
    · have hw0 : w 0 = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_two, ψ₀, EuclideanSpace.basisFun_apply] using hw
      ext i; fin_cases i
      · simp [hH₀_apply, hR_apply, hw0]
      · change ((H 0) (R w) - (0 : ℂ) • (R w)) 1 = w 1
        have hsub : (H 0) (R w) - (0 : ℂ) • (R w) = H 0 (R w) := by simp
        rw [hsub, hR_apply, hH₀_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
    · have hw0 : w 0 = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_two, ψ₀, EuclideanSpace.basisFun_apply] using hw
      ext i; fin_cases i
      · simp [hR_apply, hw0]
      · change (R ((H 0) w - (0 : ℂ) • w)) 1 = w 1
        have hsub : (H 0) w - (0 : ℂ) • w = H 0 w := by simp
        rw [hsub, hH₀_apply, hR_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
  obtain ⟨hE1, hE2⟩ := hFH hR
  have hderivH_eq : deriv H = fun _ : ℝ ↦ V₁c := by
    ext θ
    have hlin : HasDerivAt (fun t : ℝ ↦ H₀c + t • V₁c) V₁c θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • V₁c) ((1 : ℝ) • V₁c) θ :=
        (hasDerivAt_id θ).smul_const V₁c
      have h2 := h1.const_add H₀c
      rw [one_smul] at h2
      exact h2
    have hlin' : HasDerivAt H V₁c θ :=
      hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ congrFun hH_eq t)
    rw [hlin'.deriv]
  have hderivH : deriv H 0 = V₁c := congrFun hderivH_eq 0
  have hderiv2H : iteratedDeriv 2 H 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderivH_eq]
    simp
  have hV₁_eval : V₁c ψ₀ = EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
    ext i
    have h1 : (V₁c ψ₀) i = (V₁ *ᵥ WithLp.ofLp ψ₀) i := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) V₁ ψ₀) i = _
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toLpLin_apply (p := 2) (q := 2)]
    rw [h1]
    fin_cases i <;> simp [V₁, ψ₀, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
  have hE1_val : deriv E_eig 0 = 0 := by
    rw [hE1, hderivH, hV₁_eval]
    simp [ψ₀, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  have hE2_val : iteratedDeriv 2 E_eig 0 = -1 := by
    rw [hE2, hderiv2H, hderivH, hV₁_eval]
    have h1 : ⟪ψ₀, (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ψ₀⟫_ℂ = 0 := by
      simp
    have hR1 : R (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
        ((2 : ℂ)⁻¹) • EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
      ext i; fin_cases i <;> simp [hR_apply, EuclideanSpace.basisFun_apply]
    have h2 : RCLike.re ⟪EuclideanSpace.basisFun (Fin 2) ℂ 1,
        R (EuclideanSpace.basisFun (Fin 2) ℂ 1)⟫_ℂ = 1 / 2 := by
      rw [hR1, inner_smul_right]
      simp [EuclideanSpace.basisFun_apply]
    rw [h1, map_zero, zero_sub, h2]
    norm_num
  refine ⟨E_eig, ψ, hE_c2, hψ_c2, hE0, hψ0, ?_, hE1_val, hE2_val⟩
  filter_upwards [hθ_main] with θ hθ
  exact ⟨hθ.1, hθ.2.1⟩

end IsSymmetric

end LinearMap

end
end
