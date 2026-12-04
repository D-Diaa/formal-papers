/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum

/-!
# Rank-One and Multi-Center Krein Resolvent Formulas

This module formalizes Krein's resolvent perturbation theory at both the Hilbert-space operator
level and the integral-kernel level:

1. **Krein principal function, rank-one resolvent, and Green kernel**: `LinearPMap.kreinPrincipal`,
   the rank-one bounded perturbation `LinearPMap.kreinRankOneCLM` and `LinearPMap.kreinSubInv`,
   finite-rank and compactness of the resolvent difference, and the single-center kernel
   `LinearPMap.kreinGreenKernel` with conjugate-symmetry preservation.
2. **Pole cancellation, node persistence, residue wave function, and Weyl invariance**: exact
   algebraic Laurent pole cancellation (`LinearPMap.kreinGreenKernel_pole_cancel` and its
   multiplicative variant), removable-singularity limits and analytic continuation at active poles,
   pole persistence at nodal eigenvalues, simple-pole residue wave-function factorization at simple
   zeros of the Krein denominator, and Weyl invariance of the non-discrete essential spectrum and
   continuous spectrum (under no embedded eigenvalues) for finite-rank resolvent perturbations.
3. **Multi-center Schur complement equivalence**: the multi-center Krein matrix
   `LinearPMap.kreinMatrix`, the matrix kernel `LinearPMap.kreinMultiCenterMatrixKernel`, the
   recursive rank-one update `LinearPMap.kreinMultiCenterRec`, Schur-complement denominator
   nonvanishing, and the inductive equivalence `LinearPMap.kreinMultiCenterRec_eq_matrixKernel`.
4. **Concrete witnesses**: a two-level Green kernel on `Fin 2` (connected directly to
   `LinearPMap.diagTwoOp 1 3`) witnessing pole cancellation at `z = 1`, node persistence at
   `z = 3`, and the two-center recursive-vs-matrix identity, plus a rank-one self-adjoint
   perturbation of `LinearPMap.invSuccDiagPMap` on `ℓ²(ℕ, ℂ)` preserving the non-discrete
   spectrum.

## Main declarations

* `LinearPMap.kreinPrincipal`, `LinearPMap.kreinPrincipal_conj`: Krein principal function
  `α⁻¹ - q z`.
* `LinearPMap.kreinRankOneCLM`, `LinearPMap.kreinSubInv`,
  `LinearPMap.hasFiniteRange_kreinRankOneCLM_sub`,
  `LinearPMap.isCompactOperator_kreinRankOneCLM_sub`,
  `LinearPMap.hasFiniteRange_kreinSubInv_sub`, `LinearPMap.isCompactOperator_kreinSubInv_sub`:
  rank-one operator resolvent perturbation and finite-rank / compact difference theorems.
* `LinearPMap.kreinGreenKernel`, `LinearPMap.kreinGreenKernel_conj`,
  `LinearPMap.kreinGreenKernel_pole_cancel`, `LinearPMap.kreinGreenKernel_pole_cancel_mul`,
  `LinearPMap.tendsto_kreinGreenKernel_of_ne_zero`,
  `LinearPMap.exists_analyticAt_eq_kreinGreenKernel_of_ne_zero`,
  `LinearPMap.tendsto_sub_mul_kreinGreenKernel_of_eq_zero`,
  `LinearPMap.tendsto_sub_mul_kreinGreenKernel_at_root`,
  `LinearPMap.tendsto_sub_mul_kreinGreenKernel_at_root_wavefunction`: kernel-level pole
  cancellation, removable singularity, node persistence, and residue wave-function factorization.
* `IsSelfAdjoint.nonDiscreteSpectrum_eq_of_hasFiniteRange_subInv_sub`,
  `IsSelfAdjoint.realNonDiscreteSpectrum_eq_of_hasFiniteRange_subInv_sub`,
  `IsSelfAdjoint.nonDiscreteSpectrum_eq_of_hasFiniteRange_resolvent_sub`,
  `IsSelfAdjoint.realNonDiscreteSpectrum_eq_of_hasFiniteRange_resolvent_sub`,
  `IsSelfAdjoint.nonDiscreteSpectrum_eq_of_subInv_eq_kreinSubInv`,
  `IsSelfAdjoint.continuousSpectrum_eq_of_hasFiniteRange_subInv_sub`,
  `IsSelfAdjoint.realContinuousSpectrum_eq_of_hasFiniteRange_subInv_sub`: Weyl invariance under
  finite-rank resolvent perturbations.
* `LinearPMap.kreinMatrix`, `LinearPMap.kreinMultiCenterMatrixKernel`,
  `LinearPMap.kreinMultiCenterRec`, `LinearPMap.det_kreinMatrix_succ`,
  `LinearPMap.kreinMultiCenterRec_eq_matrixKernel`, `LinearPMap.kreinMultiCenterRec_denom_ne_zero`:
  multi-center recursive vs. matrix Krein formula.
* `LinearPMap.twoLevelGreenKernel`, `LinearPMap.tendsto_twoLevel_kreinGreenKernel_at_one`,
  `LinearPMap.tendsto_sub_mul_twoLevel_kreinGreenKernel_at_three`,
  `LinearPMap.twoLevel_kreinMultiCenterRec_eq_matrixKernel`,
  `LinearPMap.nonDiscreteSpectrum_invSuccRankOnePerturb`: concrete two-level and `ℓ²(ℕ, ℂ)`
  witnesses.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace LinearPMap Topology

namespace LinearPMap

/-! ### Krein principal function, rank-one operator resolvent, and Green kernel -/

section PrincipalAndOperator

/-- The **Krein principal function** `Φ(α, q, z) := α⁻¹ - q z`. -/
def kreinPrincipal (α : ℂ) (q : ℂ → ℂ) (z : ℂ) : ℂ := α⁻¹ - q z

/-- Definitional unfolding of `LinearPMap.kreinPrincipal`. -/
theorem kreinPrincipal_def (α : ℂ) (q : ℂ → ℂ) (z : ℂ) :
    kreinPrincipal α q z = α⁻¹ - q z := rfl

@[simp, grind =] theorem kreinPrincipal_apply (α : ℂ) (q : ℂ → ℂ) (z : ℂ) :
    kreinPrincipal α q z = α⁻¹ - q z := rfl

/-- Conjugate symmetry of `LinearPMap.kreinPrincipal` when `α` is real and `q` is conjugate
symmetric. -/
theorem kreinPrincipal_conj {α : ℂ} {q : ℂ → ℂ} {z : ℂ} (hα : α.im = 0)
    (hq : q (star z) = star (q z)) :
    kreinPrincipal α q (star z) = star (kreinPrincipal α q z) := by
  rw [kreinPrincipal_def, kreinPrincipal_def, hq, star_sub, star_inv₀,
    RCLike.star_def, Complex.conj_eq_iff_im.mpr hα]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **rank-one Krein resolvent perturbation** of a bounded operator `S₀ : H →L[ℂ] H`:
`ψ ↦ S₀ ψ + (⟪v z, ψ⟫_ℂ / kreinPrincipal α q z) • u z`. -/
def kreinRankOneCLM (S₀ : H →L[ℂ] H) (α : ℂ) (q : ℂ → ℂ) (u v : ℂ → H) (z : ℂ) :
    H →L[ℂ] H :=
  S₀ + (kreinPrincipal α q z)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℂ (v z)) (u z)

/-- Definitional unfolding of `LinearPMap.kreinRankOneCLM`. -/
theorem kreinRankOneCLM_def (S₀ : H →L[ℂ] H) (α : ℂ) (q : ℂ → ℂ) (u v : ℂ → H) (z : ℂ) :
    kreinRankOneCLM S₀ α q u v z =
      S₀ + (kreinPrincipal α q z)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℂ (v z)) (u z) := rfl

@[simp, grind =] theorem kreinRankOneCLM_apply (S₀ : H →L[ℂ] H) (α : ℂ) (q : ℂ → ℂ)
    (u v : ℂ → H) (z : ℂ) (ψ : H) :
    kreinRankOneCLM S₀ α q u v z ψ =
      S₀ ψ + (⟪v z, ψ⟫_ℂ / kreinPrincipal α q z) • u z := by
  rw [kreinRankOneCLM_def, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, div_eq_mul_inv, mul_comm]

/-- Specialization of `LinearPMap.kreinRankOneCLM` to the shifted inverse `T.subInv z` of a
partial linear map `T : H →ₗ.[ℂ] H`. -/
def kreinSubInv (T : H →ₗ.[ℂ] H) (α : ℂ) (q : ℂ → ℂ) (u v : ℂ → H) (z : ℂ) : H →L[ℂ] H :=
  kreinRankOneCLM (T.subInv z) α q u v z

/-- Definitional unfolding of `LinearPMap.kreinSubInv`. -/
theorem kreinSubInv_def (T : H →ₗ.[ℂ] H) (α : ℂ) (q : ℂ → ℂ) (u v : ℂ → H) (z : ℂ) :
    T.kreinSubInv α q u v z = kreinRankOneCLM (T.subInv z) α q u v z := rfl

@[simp, grind =] theorem kreinSubInv_apply (T : H →ₗ.[ℂ] H) (α : ℂ) (q : ℂ → ℂ)
    (u v : ℂ → H) (z : ℂ) (ψ : H) :
    T.kreinSubInv α q u v z ψ =
      T.subInv z ψ + (⟪v z, ψ⟫_ℂ / kreinPrincipal α q z) • u z := by
  rw [kreinSubInv_def, kreinRankOneCLM_apply]

/-- Subtracting `S₀` from `kreinRankOneCLM S₀ α q u v z` yields a finite-rank operator. -/
theorem hasFiniteRange_kreinRankOneCLM_sub (S₀ : H →L[ℂ] H) (α : ℂ) (q : ℂ → ℂ)
    (u v : ℂ → H) (z : ℂ) :
    (kreinRankOneCLM S₀ α q u v z - S₀ : H →ₗ[ℂ] H).HasFiniteRange := by
  have hle : LinearMap.range (kreinRankOneCLM S₀ α q u v z - S₀ : H →ₗ[ℂ] H) ≤
      Submodule.span ℂ {u z} := by
    rintro _ ⟨ψ, rfl⟩
    change kreinRankOneCLM S₀ α q u v z ψ - S₀ ψ ∈ Submodule.span ℂ {u z}
    rw [kreinRankOneCLM_apply, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hfin : FiniteDimensional ℂ
      (LinearMap.range (kreinRankOneCLM S₀ α q u v z - S₀ : H →ₗ[ℂ] H)) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp hfin

/-- Subtracting `S₀` from `kreinRankOneCLM S₀ α q u v z` yields a compact operator. -/
theorem isCompactOperator_kreinRankOneCLM_sub (S₀ : H →L[ℂ] H) (α : ℂ) (q : ℂ → ℂ)
    (u v : ℂ → H) (z : ℂ) :
    IsCompactOperator (kreinRankOneCLM S₀ α q u v z - S₀) :=
  LinearMap.HasFiniteRange.isCompactOperator (by
    simpa only [ContinuousLinearMap.toLinearMap_sub] using
      hasFiniteRange_kreinRankOneCLM_sub S₀ α q u v z)

/-- Subtracting `T.subInv z` from `T.kreinSubInv α q u v z` yields a finite-rank operator. -/
theorem hasFiniteRange_kreinSubInv_sub (T : H →ₗ.[ℂ] H) (α : ℂ) (q : ℂ → ℂ)
    (u v : ℂ → H) (z : ℂ) :
    (T.kreinSubInv α q u v z - T.subInv z : H →ₗ[ℂ] H).HasFiniteRange :=
  hasFiniteRange_kreinRankOneCLM_sub (T.subInv z) α q u v z

/-- Subtracting `T.subInv z` from `T.kreinSubInv α q u v z` yields a compact operator. -/
theorem isCompactOperator_kreinSubInv_sub (T : H →ₗ.[ℂ] H) (α : ℂ) (q : ℂ → ℂ)
    (u v : ℂ → H) (z : ℂ) :
    IsCompactOperator (T.kreinSubInv α q u v z - T.subInv z) :=
  isCompactOperator_kreinRankOneCLM_sub (T.subInv z) α q u v z

end PrincipalAndOperator

section GreenKernel

variable {X : Type*}

/-- The **single-center Krein Green's kernel** associated to an unperturbed kernel `G₀`, coupling
`α`, and center `a`: `G₀ x y z + G₀ x a z * G₀ a y z / (α⁻¹ - G₀ a a z)`. -/
def kreinGreenKernel (G₀ : X → X → ℂ → ℂ) (α : ℂ) (a : X) (x y : X) (z : ℂ) : ℂ :=
  G₀ x y z + G₀ x a z * G₀ a y z / (α⁻¹ - G₀ a a z)

/-- Definitional unfolding of `LinearPMap.kreinGreenKernel`. -/
theorem kreinGreenKernel_def (G₀ : X → X → ℂ → ℂ) (α : ℂ) (a x y : X) (z : ℂ) :
    kreinGreenKernel G₀ α a x y z =
      G₀ x y z + G₀ x a z * G₀ a y z / (α⁻¹ - G₀ a a z) := rfl

@[simp, grind =] theorem kreinGreenKernel_apply (G₀ : X → X → ℂ → ℂ) (α : ℂ) (a x y : X)
    (z : ℂ) :
    kreinGreenKernel G₀ α a x y z =
      G₀ x y z + G₀ x a z * G₀ a y z / (α⁻¹ - G₀ a a z) := rfl

/-- Conjugate symmetry of `LinearPMap.kreinGreenKernel` for real coupling `α` and conjugate
symmetric `G₀`. -/
theorem kreinGreenKernel_conj {G₀ : X → X → ℂ → ℂ} {α : ℂ} {a x y : X} {z : ℂ}
    (hG : ∀ u v, G₀ u v (star z) = star (G₀ v u z)) (hα : α.im = 0) :
    kreinGreenKernel G₀ α a x y (star z) = star (kreinGreenKernel G₀ α a y x z) := by
  have hα_star : star α = α := by
    rw [RCLike.star_def]
    exact Complex.conj_eq_iff_im.mpr hα
  rw [kreinGreenKernel_def, kreinGreenKernel_def, hG x y, hG x a, hG a y, hG a a,
    star_add, star_div₀, star_mul, star_sub, star_inv₀, hα_star, mul_comm (star (G₀ a x z))]

end GreenKernel

/-! ### Pole cancellation, node persistence, residue wave functions, and Weyl invariance -/

section PoleCancellation

variable {X : Type*}

private lemma mul_star_self_eq_normSq (w : ℂ) : w * star w = (‖w‖ ^ 2 : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- **Algebraic Laurent pole-cancellation identity** for the single-center Krein Green's kernel at
a simple unperturbed pole `E_k`. -/
theorem kreinGreenKernel_pole_cancel {G₀ g_reg : X → X → ℂ → ℂ} {φ : X → ℂ} {D : ℂ → ℂ}
    {α E_k z : ℂ} {a x y : X} (hz : z ≠ E_k)
    (hxy : G₀ x y z = φ x * star (φ y) / (E_k - z) + g_reg x y z)
    (hxa : G₀ x a z = φ x * star (φ a) / (E_k - z) + g_reg x a z)
    (hay : G₀ a y z = φ a * star (φ y) / (E_k - z) + g_reg a y z)
    (haa : α⁻¹ - G₀ a a z = D z - (‖φ a‖ ^ 2 : ℂ) / (E_k - z))
    (hden : (E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ) ≠ 0) :
    kreinGreenKernel G₀ α a x y z =
      g_reg x y z
      - D z * φ x * star (φ y) / ((‖φ a‖ ^ 2 : ℂ) - (E_k - z) * D z)
      + (E_k - z) * g_reg x a z * g_reg a y z / ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ))
      + (g_reg x a z * φ a * star (φ y) + g_reg a y z * φ x * star (φ a)) /
          ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ)) := by
  have hΔ : E_k - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hφa_sq : φ a * star (φ a) = (‖φ a‖ ^ 2 : ℂ) := mul_star_self_eq_normSq (φ a)
  rw [← hφa_sq] at haa hden
  have hden3 : D z - φ a * star (φ a) / (E_k - z) ≠ 0 := by
    intro h0
    apply hden
    have hmul := congrArg ((E_k - z) * ·) h0
    rw [mul_zero, mul_sub, mul_div_cancel₀ _ hΔ] at hmul
    exact hmul
  have hneg : (‖φ a‖ ^ 2 : ℂ) - (E_k - z) * D z = -((E_k - z) * D z - φ a * star (φ a)) := by
    rw [← hφa_sq]
    ring
  have hden_comm : (E_k - z) * D z - star (φ a) * φ a ≠ 0 := by
    rwa [mul_comm (star (φ a))]
  rw [kreinGreenKernel_def, hxy, hxa, hay, haa, hneg, div_neg, sub_neg_eq_add, ← hφa_sq]
  field_simp [hΔ, hden_comm, hden3]
  ring

/-- Multiplicative variant of `LinearPMap.kreinGreenKernel_pole_cancel` exhibiting the canceling
factor `1 - (1 - (E_k - z) / ‖φ a‖^2 * D z)⁻¹` when `φ a ≠ 0`. -/
theorem kreinGreenKernel_pole_cancel_mul {G₀ g_reg : X → X → ℂ → ℂ} {φ : X → ℂ} {D : ℂ → ℂ}
    {α E_k z : ℂ} {a x y : X} (hz : z ≠ E_k) (hφa : φ a ≠ 0)
    (hxy : G₀ x y z = φ x * star (φ y) / (E_k - z) + g_reg x y z)
    (hxa : G₀ x a z = φ x * star (φ a) / (E_k - z) + g_reg x a z)
    (hay : G₀ a y z = φ a * star (φ y) / (E_k - z) + g_reg a y z)
    (haa : α⁻¹ - G₀ a a z = D z - (‖φ a‖ ^ 2 : ℂ) / (E_k - z))
    (hden : (E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ) ≠ 0) :
    kreinGreenKernel G₀ α a x y z =
      g_reg x y z
      + (1 - (1 - (E_k - z) / (‖φ a‖ ^ 2 : ℂ) * D z)⁻¹) * (φ x * star (φ y) / (E_k - z))
      + (E_k - z) * g_reg x a z * g_reg a y z / ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ))
      + (g_reg x a z * φ a * star (φ y) + g_reg a y z * φ x * star (φ a)) /
          ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ)) := by
  rw [kreinGreenKernel_pole_cancel hz hxy hxa hay haa hden]
  set c : ℂ := (‖φ a‖ ^ 2 : ℂ)
  have hΔ : E_k - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hc : c ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφa))
  have hden' : c - (E_k - z) * D z ≠ 0 := by
    intro h0
    apply hden
    linear_combination -h0
  have h1 : 1 - (E_k - z) / c * D z = (c - (E_k - z) * D z) / c := by
    field_simp [hc]
  have h2 : 1 - c / (c - (E_k - z) * D z) = -((E_k - z) * D z) / (c - (E_k - z) * D z) := by
    rw [one_sub_div hden']
    ring
  have hcoef : - (D z * φ x * star (φ y) / (c - (E_k - z) * D z)) =
      (1 - (1 - (E_k - z) / c * D z)⁻¹) * (φ x * star (φ y) / (E_k - z)) := by
    rw [h1, inv_div, h2]
    field_simp [hΔ, hden']
  rw [sub_eq_add_neg, hcoef]

private lemma tendsto_sub_nhdsNE (c : ℂ) :
    Tendsto (fun z : ℂ ↦ c - z) (𝓝[≠] c) (𝓝 0) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ c - z) c := continuousAt_const.sub continuousAt_id
  simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_pole_denom_ne_zero {D : ℂ → ℂ} {E_k D₀ : ℂ} {c : ℂ}
    (hc : c ≠ 0) (hD : Tendsto D (𝓝[≠] E_k) (𝓝 D₀)) :
    ∀ᶠ z in 𝓝[≠] E_k, (E_k - z) * D z - c ≠ 0 := by
  have hlim : Tendsto (fun z ↦ (E_k - z) * D z - c) (𝓝[≠] E_k) (𝓝 (-c)) := by
    simpa only [zero_mul, zero_sub] using ((tendsto_sub_nhdsNE E_k).mul hD).sub tendsto_const_nhds
  exact hlim.eventually_ne (neg_ne_zero.mpr hc)

private lemma pole_limit_algebra (L_xy L_xa L_ay D₀ φx φy φa : ℂ) (hφa : φa ≠ 0) :
    L_xy - D₀ * φx * star φy / ((‖φa‖ ^ 2 : ℂ) - 0 * D₀) +
      0 * L_xa * L_ay / (0 * D₀ - (‖φa‖ ^ 2 : ℂ)) +
      (L_xa * φa * star φy + L_ay * φx * star φa) / (0 * D₀ - (‖φa‖ ^ 2 : ℂ)) =
      L_xy - (D₀ / (‖φa‖ ^ 2 : ℂ)) * φx * star φy -
        L_xa * star φy / star φa - L_ay * φx / φa := by
  have hφa_star : star φa ≠ 0 := star_ne_zero.mpr hφa
  have hsq : φa * star φa = (‖φa‖ ^ 2 : ℂ) := mul_star_self_eq_normSq φa
  rw [← hsq]
  field_simp [hφa, hφa_star]
  ring

/-- **Removable singularity limit** at an active simple pole `E_k` (`φ a ≠ 0`). -/
theorem tendsto_kreinGreenKernel_of_ne_zero {G₀ g_reg : X → X → ℂ → ℂ} {φ : X → ℂ}
    {D : ℂ → ℂ} {α E_k L_xy L_xa L_ay D₀ : ℂ} {a x y : X} (hφa : φ a ≠ 0)
    (hxy : ∀ᶠ z in 𝓝[≠] E_k, G₀ x y z = φ x * star (φ y) / (E_k - z) + g_reg x y z)
    (hxa : ∀ᶠ z in 𝓝[≠] E_k, G₀ x a z = φ x * star (φ a) / (E_k - z) + g_reg x a z)
    (hay : ∀ᶠ z in 𝓝[≠] E_k, G₀ a y z = φ a * star (φ y) / (E_k - z) + g_reg a y z)
    (haa : ∀ᶠ z in 𝓝[≠] E_k, α⁻¹ - G₀ a a z = D z - (‖φ a‖ ^ 2 : ℂ) / (E_k - z))
    (hL_xy : Tendsto (g_reg x y) (𝓝[≠] E_k) (𝓝 L_xy))
    (hL_xa : Tendsto (g_reg x a) (𝓝[≠] E_k) (𝓝 L_xa))
    (hL_ay : Tendsto (g_reg a y) (𝓝[≠] E_k) (𝓝 L_ay))
    (hD₀ : Tendsto D (𝓝[≠] E_k) (𝓝 D₀)) :
    Tendsto (kreinGreenKernel G₀ α a x y) (𝓝[≠] E_k)
      (𝓝 (L_xy - (D₀ / (‖φ a‖ ^ 2 : ℂ)) * φ x * star (φ y) -
        L_xa * star (φ y) / star (φ a) - L_ay * φ x / φ a)) := by
  have hnorm : (‖φ a‖ ^ 2 : ℂ) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφa))
  have hden := eventually_pole_denom_ne_zero hnorm hD₀
  have hne : ∀ᶠ z in 𝓝[≠] E_k, z ≠ E_k := eventually_mem_nhdsWithin
  have hev : (fun z ↦ g_reg x y z
      - D z * φ x * star (φ y) / ((‖φ a‖ ^ 2 : ℂ) - (E_k - z) * D z)
      + (E_k - z) * g_reg x a z * g_reg a y z / ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ))
      + (g_reg x a z * φ a * star (φ y) + g_reg a y z * φ x * star (φ a)) /
          ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ))) =ᶠ[𝓝[≠] E_k]
      kreinGreenKernel G₀ α a x y := by
    filter_upwards [hne, hxy, hxa, hay, haa, hden] with z hz h1 h2 h3 h4 hd
    exact (kreinGreenKernel_pole_cancel hz h1 h2 h3 h4 hd).symm
  have hΔ : Tendsto (fun z : ℂ ↦ E_k - z) (𝓝[≠] E_k) (𝓝 0) := tendsto_sub_nhdsNE E_k
  have ht1 : Tendsto (fun z ↦ D z * φ x * star (φ y) / ((‖φ a‖ ^ 2 : ℂ) - (E_k - z) * D z))
      (𝓝[≠] E_k) (𝓝 (D₀ * φ x * star (φ y) / ((‖φ a‖ ^ 2 : ℂ) - 0 * D₀))) :=
    ((hD₀.mul tendsto_const_nhds).mul tendsto_const_nhds).div
      (tendsto_const_nhds.sub (hΔ.mul hD₀)) (by simpa using hnorm)
  have ht2 : Tendsto
      (fun z ↦ (E_k - z) * g_reg x a z * g_reg a y z / ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ)))
      (𝓝[≠] E_k) (𝓝 (0 * L_xa * L_ay / (0 * D₀ - (‖φ a‖ ^ 2 : ℂ)))) :=
    ((hΔ.mul hL_xa).mul hL_ay).div ((hΔ.mul hD₀).sub tendsto_const_nhds) (by simpa using hnorm)
  have ht3 : Tendsto
      (fun z ↦ (g_reg x a z * φ a * star (φ y) + g_reg a y z * φ x * star (φ a)) /
        ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ)))
      (𝓝[≠] E_k)
      (𝓝 ((L_xa * φ a * star (φ y) + L_ay * φ x * star (φ a)) /
        (0 * D₀ - (‖φ a‖ ^ 2 : ℂ)))) :=
    (((hL_xa.mul tendsto_const_nhds).mul tendsto_const_nhds).add
      ((hL_ay.mul tendsto_const_nhds).mul tendsto_const_nhds)).div
      ((hΔ.mul hD₀).sub tendsto_const_nhds) (by simpa using hnorm)
  have hlim := (((hL_xy.sub ht1).add ht2).add ht3).congr' hev
  rwa [pole_limit_algebra L_xy L_xa L_ay D₀ (φ x) (φ y) (φ a) hφa] at hlim

/-- **Analytic removable singularity** at an active simple pole `E_k` (`φ a ≠ 0`). -/
theorem exists_analyticAt_eq_kreinGreenKernel_of_ne_zero {G₀ g_reg : X → X → ℂ → ℂ}
    {φ : X → ℂ} {D : ℂ → ℂ} {α E_k : ℂ} {a x y : X} (hφa : φ a ≠ 0)
    (hxy : ∀ᶠ z in 𝓝[≠] E_k, G₀ x y z = φ x * star (φ y) / (E_k - z) + g_reg x y z)
    (hxa : ∀ᶠ z in 𝓝[≠] E_k, G₀ x a z = φ x * star (φ a) / (E_k - z) + g_reg x a z)
    (hay : ∀ᶠ z in 𝓝[≠] E_k, G₀ a y z = φ a * star (φ y) / (E_k - z) + g_reg a y z)
    (haa : ∀ᶠ z in 𝓝[≠] E_k, α⁻¹ - G₀ a a z = D z - (‖φ a‖ ^ 2 : ℂ) / (E_k - z))
    (hA_xy : AnalyticAt ℂ (g_reg x y) E_k)
    (hA_xa : AnalyticAt ℂ (g_reg x a) E_k)
    (hA_ay : AnalyticAt ℂ (g_reg a y) E_k)
    (hA_D : AnalyticAt ℂ D E_k) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F E_k ∧
      (∀ᶠ z in 𝓝[≠] E_k, F z = kreinGreenKernel G₀ α a x y z) ∧
      F E_k = g_reg x y E_k - (D E_k / (‖φ a‖ ^ 2 : ℂ)) * φ x * star (φ y) -
        g_reg x a E_k * star (φ y) / star (φ a) - g_reg a y E_k * φ x / φ a := by
  let F : ℂ → ℂ := fun z ↦
    g_reg x y z
    - D z * φ x * star (φ y) / ((‖φ a‖ ^ 2 : ℂ) - (E_k - z) * D z)
    + (E_k - z) * g_reg x a z * g_reg a y z / ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ))
    + (g_reg x a z * φ a * star (φ y) + g_reg a y z * φ x * star (φ a)) /
        ((E_k - z) * D z - (‖φ a‖ ^ 2 : ℂ))
  have hnorm : (‖φ a‖ ^ 2 : ℂ) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφa))
  have hA_Δ : AnalyticAt ℂ (fun z ↦ E_k - z) E_k := analyticAt_const.sub analyticAt_id
  have hden1 : (‖φ a‖ ^ 2 : ℂ) - (E_k - E_k) * D E_k ≠ 0 := by simpa using hnorm
  have hden2 : (E_k - E_k) * D E_k - (‖φ a‖ ^ 2 : ℂ) ≠ 0 := by simpa using hnorm
  have hA_F : AnalyticAt ℂ F E_k := by
    refine (((hA_xy.sub (((hA_D.mul analyticAt_const).mul analyticAt_const).div
      (analyticAt_const.sub (hA_Δ.mul hA_D)) hden1)).add
      (((hA_Δ.mul hA_xa).mul hA_ay).div
      ((hA_Δ.mul hA_D).sub analyticAt_const) hden2)).add
      ((((hA_xa.mul analyticAt_const).mul analyticAt_const).add
      ((hA_ay.mul analyticAt_const).mul analyticAt_const)).div
      ((hA_Δ.mul hA_D).sub analyticAt_const) hden2))
  have hD_lim : Tendsto D (𝓝[≠] E_k) (𝓝 (D E_k)) :=
    hA_D.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden := eventually_pole_denom_ne_zero hnorm hD_lim
  have hne : ∀ᶠ z in 𝓝[≠] E_k, z ≠ E_k := eventually_mem_nhdsWithin
  have hev : ∀ᶠ z in 𝓝[≠] E_k, F z = kreinGreenKernel G₀ α a x y z := by
    filter_upwards [hne, hxy, hxa, hay, haa, hden] with z hz h1 h2 h3 h4 hd
    exact (kreinGreenKernel_pole_cancel hz h1 h2 h3 h4 hd).symm
  refine ⟨F, hA_F, hev, ?_⟩
  dsimp [F]
  rw [sub_self]
  exact pole_limit_algebra (g_reg x y E_k) (g_reg x a E_k) (g_reg a y E_k) (D E_k)
    (φ x) (φ y) (φ a) hφa

/-- **Node persistence**: if the unperturbed mode `φ` vanishes at center `a` (`φ a = 0`) and
`α⁻¹ - G₀ a a z` tends to a nonzero limit along `𝓝[≠] E_k`, then the simple pole at `E_k`
persists with unchanged residue `φ x * star (φ y)`. -/
theorem tendsto_sub_mul_kreinGreenKernel_of_eq_zero {G₀ g_reg : X → X → ℂ → ℂ} {φ : X → ℂ}
    {α E_k L_xy L_xa L_ay Φ₀ : ℂ} {a x y : X} (hφa : φ a = 0)
    (hxy : ∀ᶠ z in 𝓝[≠] E_k, G₀ x y z = φ x * star (φ y) / (E_k - z) + g_reg x y z)
    (hxa : ∀ᶠ z in 𝓝[≠] E_k, G₀ x a z = φ x * star (φ a) / (E_k - z) + g_reg x a z)
    (hay : ∀ᶠ z in 𝓝[≠] E_k, G₀ a y z = φ a * star (φ y) / (E_k - z) + g_reg a y z)
    (hL_xy : Tendsto (g_reg x y) (𝓝[≠] E_k) (𝓝 L_xy))
    (hL_xa : Tendsto (g_reg x a) (𝓝[≠] E_k) (𝓝 L_xa))
    (hL_ay : Tendsto (g_reg a y) (𝓝[≠] E_k) (𝓝 L_ay))
    (hΦ : Tendsto (fun z ↦ α⁻¹ - G₀ a a z) (𝓝[≠] E_k) (𝓝 Φ₀))
    (hΦ₀ : Φ₀ ≠ 0) :
    Tendsto (fun z ↦ (E_k - z) * kreinGreenKernel G₀ α a x y z) (𝓝[≠] E_k)
      (𝓝 (φ x * star (φ y))) := by
  have hne : ∀ᶠ z in 𝓝[≠] E_k, z ≠ E_k := eventually_mem_nhdsWithin
  have hev : (fun z ↦ φ x * star (φ y) + (E_k - z) * g_reg x y z +
      (E_k - z) * (g_reg x a z * g_reg a y z / (α⁻¹ - G₀ a a z))) =ᶠ[𝓝[≠] E_k]
      fun z ↦ (E_k - z) * kreinGreenKernel G₀ α a x y z := by
    filter_upwards [hne, hxy, hxa, hay] with z hz h1 h2 h3
    have hΔ : E_k - z ≠ 0 := sub_ne_zero.mpr hz.symm
    rw [kreinGreenKernel_def, h1, h2, h3, hφa, star_zero]
    simp only [mul_zero, zero_mul, zero_div, zero_add]
    rw [mul_add, mul_add, mul_div_cancel₀ _ hΔ, add_assoc]
  have hΔ : Tendsto (fun z : ℂ ↦ E_k - z) (𝓝[≠] E_k) (𝓝 0) := tendsto_sub_nhdsNE E_k
  have h1 : Tendsto (fun z ↦ φ x * star (φ y) + (E_k - z) * g_reg x y z) (𝓝[≠] E_k)
      (𝓝 (φ x * star (φ y))) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hΔ.mul hL_xy)
  have h2 : Tendsto (fun z ↦ (E_k - z) * (g_reg x a z * g_reg a y z / (α⁻¹ - G₀ a a z)))
      (𝓝[≠] E_k) (𝓝 0) := by
    have hdiv : Tendsto (fun z ↦ g_reg x a z * g_reg a y z / (α⁻¹ - G₀ a a z))
        (𝓝[≠] E_k) (𝓝 (L_xa * L_ay / Φ₀)) := (hL_xa.mul hL_ay).div hΦ hΦ₀
    simpa only [zero_mul] using hΔ.mul hdiv
  simpa only [add_zero] using (h1.add h2).congr' hev

/-- **Simple-pole residue at a root of `α⁻¹ - G₀ a a E_star = 0`**: when `G₀ a a E_star = α⁻¹`
with nonzero derivative `dG`, `(E_star - z) * kreinGreenKernel G₀ α a x y z` converges along
`𝓝[≠] E_star` to `G₀ x a E_star * G₀ a y E_star / dG`. -/
theorem tendsto_sub_mul_kreinGreenKernel_at_root {G₀ : X → X → ℂ → ℂ}
    {α E_star dG : ℂ} {a x y : X}
    (hroot : G₀ a a E_star = α⁻¹)
    (hderiv : HasDerivAt (fun z ↦ G₀ a a z) dG E_star)
    (hdG : dG ≠ 0)
    (hxy : ContinuousAt (G₀ x y) E_star)
    (hxa : ContinuousAt (G₀ x a) E_star)
    (hay : ContinuousAt (G₀ a y) E_star) :
    Tendsto (fun z ↦ (E_star - z) * kreinGreenKernel G₀ α a x y z) (𝓝[≠] E_star)
      (𝓝 (G₀ x a E_star * G₀ a y E_star / dG)) := by
  have hslope : Tendsto (fun z ↦ (α⁻¹ - G₀ a a z) / (E_star - z)) (𝓝[≠] E_star) (𝓝 dG) := by
    refine hderiv.tendsto_slope.congr fun z ↦ ?_
    rw [slope_def_field, hroot, ← neg_sub α⁻¹ (G₀ a a z), ← neg_sub E_star z, neg_div_neg_eq]
  have hinv : Tendsto (fun z ↦ (E_star - z) / (α⁻¹ - G₀ a a z)) (𝓝[≠] E_star) (𝓝 dG⁻¹) := by
    simpa only [inv_div] using hslope.inv₀ hdG
  have hΔ : Tendsto (fun z : ℂ ↦ E_star - z) (𝓝[≠] E_star) (𝓝 0) := tendsto_sub_nhdsNE E_star
  have h1 : Tendsto (fun z ↦ (E_star - z) * G₀ x y z) (𝓝[≠] E_star) (𝓝 0) := by
    simpa only [zero_mul] using hΔ.mul (hxy.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto
      (fun z ↦ (G₀ x a z * G₀ a y z) * ((E_star - z) / (α⁻¹ - G₀ a a z)))
      (𝓝[≠] E_star) (𝓝 (G₀ x a E_star * G₀ a y E_star * dG⁻¹)) :=
    ((hxa.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hay.tendsto.mono_left nhdsWithin_le_nhds)).mul hinv
  have heq : (fun z ↦ (E_star - z) * G₀ x y z +
      (G₀ x a z * G₀ a y z) * ((E_star - z) / (α⁻¹ - G₀ a a z))) =
      fun z ↦ (E_star - z) * kreinGreenKernel G₀ α a x y z := by
    funext z
    rw [kreinGreenKernel_def, mul_add]
    ring
  rw [← heq, div_eq_mul_inv]
  simpa only [zero_add] using h1.add h2

/-- **Residue wave-function factorization** at a simple zero `E_star` with positive real
derivative `dG_real > 0` and conjugate symmetry `G₀ a y E_star = star (G₀ y a E_star)`. -/
theorem tendsto_sub_mul_kreinGreenKernel_at_root_wavefunction {G₀ : X → X → ℂ → ℂ}
    {α E_star : ℂ} {dG_real : ℝ} {a x y : X}
    (hroot : G₀ a a E_star = α⁻¹)
    (hderiv : HasDerivAt (fun z ↦ G₀ a a z) (dG_real : ℂ) E_star)
    (hdG : 0 < dG_real)
    (hconj : G₀ a y E_star = star (G₀ y a E_star))
    (hxy : ContinuousAt (G₀ x y) E_star)
    (hxa : ContinuousAt (G₀ x a) E_star)
    (hay : ContinuousAt (G₀ a y) E_star) :
    let ψ : X → ℂ := fun u ↦ G₀ u a E_star / (Real.sqrt dG_real : ℂ)
    Tendsto (fun z ↦ (E_star - z) * kreinGreenKernel G₀ α a x y z) (𝓝[≠] E_star)
      (𝓝 (ψ x * star (ψ y))) := by
  intro ψ
  have hlim := tendsto_sub_mul_kreinGreenKernel_at_root hroot hderiv
    (Complex.ofReal_ne_zero.mpr hdG.ne') hxy hxa hay
  have hψ : ψ x * star (ψ y) = G₀ x a E_star * G₀ a y E_star / (dG_real : ℂ) := by
    dsimp [ψ]
    rw [map_div₀, Complex.conj_ofReal, ← RCLike.star_def, ← hconj,
      div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hdG.le]
  rwa [hψ]

end PoleCancellation

section WeylInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Weyl essential-spectrum invariance (`subInv` finite-rank form)**: if self-adjoint operators
`T₁` and `T₂` share a resolvent point `z` where `T₁.subInv z - T₂.subInv z` has finite rank, then
`T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum`. -/
theorem _root_.IsSelfAdjoint.nonDiscreteSpectrum_eq_of_hasFiniteRange_subInv_sub
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {z : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet)
    (hfin : (T₁.subInv z - T₂.subInv z : H →ₗ[ℂ] H).HasFiniteRange) :
    T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum :=
  hT₁.nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub hT₂ hz₁ hz₂
    (LinearMap.HasFiniteRange.isCompactOperator
      (by simpa only [ContinuousLinearMap.toLinearMap_sub] using hfin))

/-- **Weyl real essential-spectrum invariance (`subInv` finite-rank form)**. -/
theorem _root_.IsSelfAdjoint.realNonDiscreteSpectrum_eq_of_hasFiniteRange_subInv_sub
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {z : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet)
    (hfin : (T₁.subInv z - T₂.subInv z : H →ₗ[ℂ] H).HasFiniteRange) :
    T₁.realNonDiscreteSpectrum = T₂.realNonDiscreteSpectrum := by
  ext r
  simp only [mem_realNonDiscreteSpectrum_iff,
    hT₁.nonDiscreteSpectrum_eq_of_hasFiniteRange_subInv_sub hT₂ hz₁ hz₂ hfin]

/-- **Weyl essential-spectrum invariance (`resolvent` finite-rank form)**. -/
theorem _root_.IsSelfAdjoint.nonDiscreteSpectrum_eq_of_hasFiniteRange_resolvent_sub
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {z : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet)
    (hfin : (T₁.resolvent z - T₂.resolvent z : H →ₗ[ℂ] H).HasFiniteRange) :
    T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum :=
  hT₁.nonDiscreteSpectrum_eq_of_isCompactOperator_resolvent_sub hT₂ hz₁ hz₂
    (LinearMap.HasFiniteRange.isCompactOperator
      (by simpa only [ContinuousLinearMap.toLinearMap_sub] using hfin))

/-- **Weyl real essential-spectrum invariance (`resolvent` finite-rank form)**. -/
theorem _root_.IsSelfAdjoint.realNonDiscreteSpectrum_eq_of_hasFiniteRange_resolvent_sub
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {z : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet)
    (hfin : (T₁.resolvent z - T₂.resolvent z : H →ₗ[ℂ] H).HasFiniteRange) :
    T₁.realNonDiscreteSpectrum = T₂.realNonDiscreteSpectrum := by
  ext r
  simp only [mem_realNonDiscreteSpectrum_iff,
    hT₁.nonDiscreteSpectrum_eq_of_hasFiniteRange_resolvent_sub hT₂ hz₁ hz₂ hfin]

/-- **Weyl invariance for rank-one Krein resolvent perturbations**: if `T₁.subInv z` matches
`T₂.kreinSubInv α q u v z` at a shared resolvent point `z`, then
`T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum`. -/
theorem _root_.IsSelfAdjoint.nonDiscreteSpectrum_eq_of_subInv_eq_kreinSubInv
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    {α : ℂ} {q : ℂ → ℂ} {u v : ℂ → H} {z : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet)
    (heq : T₁.subInv z = T₂.kreinSubInv α q u v z) :
    T₁.nonDiscreteSpectrum = T₂.nonDiscreteSpectrum :=
  hT₁.nonDiscreteSpectrum_eq_of_hasFiniteRange_subInv_sub hT₂ hz₁ hz₂
    (heq ▸ hasFiniteRange_kreinSubInv_sub T₂ α q u v z)

/-- **Real Weyl invariance for rank-one Krein resolvent perturbations**. -/
theorem _root_.IsSelfAdjoint.realNonDiscreteSpectrum_eq_of_subInv_eq_kreinSubInv
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    {α : ℂ} {q : ℂ → ℂ} {u v : ℂ → H} {z : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet)
    (heq : T₁.subInv z = T₂.kreinSubInv α q u v z) :
    T₁.realNonDiscreteSpectrum = T₂.realNonDiscreteSpectrum := by
  ext r
  simp only [mem_realNonDiscreteSpectrum_iff,
    hT₁.nonDiscreteSpectrum_eq_of_subInv_eq_kreinSubInv hT₂ hz₁ hz₂ heq]

/-- For a self-adjoint operator with no embedded or infinite-multiplicity eigenvalues
(`T.discreteSpectrum = T.pointSpectrum`), `T.continuousSpectrum = T.nonDiscreteSpectrum`. -/
theorem _root_.IsSelfAdjoint.continuousSpectrum_eq_nonDiscreteSpectrum
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (hdisc : T.discreteSpectrum = T.pointSpectrum) :
    T.continuousSpectrum = T.nonDiscreteSpectrum := by
  ext z
  rw [hT.mem_continuousSpectrum_iff, mem_nonDiscreteSpectrum_iff, hdisc]

/-- **Continuous-spectrum invariance** under finite-rank `subInv` perturbations assuming no
embedded eigenvalues (`discreteSpectrum = pointSpectrum`). -/
theorem _root_.IsSelfAdjoint.continuousSpectrum_eq_of_hasFiniteRange_subInv_sub
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {z : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet)
    (hfin : (T₁.subInv z - T₂.subInv z : H →ₗ[ℂ] H).HasFiniteRange)
    (hdisc₁ : T₁.discreteSpectrum = T₁.pointSpectrum)
    (hdisc₂ : T₂.discreteSpectrum = T₂.pointSpectrum) :
    T₁.continuousSpectrum = T₂.continuousSpectrum := by
  rw [hT₁.continuousSpectrum_eq_nonDiscreteSpectrum hdisc₁,
    hT₂.continuousSpectrum_eq_nonDiscreteSpectrum hdisc₂]
  exact hT₁.nonDiscreteSpectrum_eq_of_hasFiniteRange_subInv_sub hT₂ hz₁ hz₂ hfin

/-- **Real continuous-spectrum invariance** under finite-rank `subInv` perturbations assuming no
embedded eigenvalues. -/
theorem _root_.IsSelfAdjoint.realContinuousSpectrum_eq_of_hasFiniteRange_subInv_sub
    {T₁ T₂ : H →ₗ.[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {z : ℂ}
    (hz₁ : z ∈ T₁.resolventSet) (hz₂ : z ∈ T₂.resolventSet)
    (hfin : (T₁.subInv z - T₂.subInv z : H →ₗ[ℂ] H).HasFiniteRange)
    (hdisc₁ : T₁.discreteSpectrum = T₁.pointSpectrum)
    (hdisc₂ : T₂.discreteSpectrum = T₂.pointSpectrum) :
    T₁.realContinuousSpectrum = T₂.realContinuousSpectrum := by
  ext r
  simp only [mem_realContinuousSpectrum_iff,
    hT₁.continuousSpectrum_eq_of_hasFiniteRange_subInv_sub hT₂ hz₁ hz₂ hfin hdisc₁ hdisc₂]

end WeylInvariance

/-! ### Multi-center recursive vs. matrix Krein formula -/

section MultiCenter

variable {X : Type*}

/-- The `N × N` **Krein matrix** `Φ_{ij} = α_i⁻¹ δ_{ij} - G₀ (a i) (a j)`. -/
def kreinMatrix {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ) (a : Fin N → X) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (if i = j then (α i)⁻¹ else 0) - G₀ (a i) (a j)

/-- Definitional unfolding of `LinearPMap.kreinMatrix`. -/
theorem kreinMatrix_def {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ) (a : Fin N → X) :
    kreinMatrix G₀ α a =
      Matrix.of fun i j ↦ (if i = j then (α i)⁻¹ else 0) - G₀ (a i) (a j) := rfl

@[simp, grind =] theorem kreinMatrix_apply {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ)
    (a : Fin N → X) (i j : Fin N) :
    kreinMatrix G₀ α a i j = (if i = j then (α i)⁻¹ else 0) - G₀ (a i) (a j) := rfl

/-- Diagonal entries of `LinearPMap.kreinMatrix`. -/
theorem kreinMatrix_apply_same {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ) (a : Fin N → X)
    (i : Fin N) :
    kreinMatrix G₀ α a i i = (α i)⁻¹ - G₀ (a i) (a i) := by
  simp

/-- Off-diagonal entries of `LinearPMap.kreinMatrix`. -/
theorem kreinMatrix_apply_of_ne {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ) (a : Fin N → X)
    {i j : Fin N} (hij : i ≠ j) :
    kreinMatrix G₀ α a i j = -G₀ (a i) (a j) := by
  simp [hij]

/-- The closed-form **multi-center matrix Krein kernel**:
`G₀ x y + ∑ i, ∑ j, G₀ x (a i) * (kreinMatrix G₀ α a)⁻¹ i j * G₀ (a j) y`. -/
def kreinMultiCenterMatrixKernel {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ) (a : Fin N → X)
    (x y : X) : ℂ :=
  G₀ x y + ∑ i : Fin N, ∑ j : Fin N, G₀ x (a i) * (kreinMatrix G₀ α a)⁻¹ i j * G₀ (a j) y

/-- Definitional unfolding of `LinearPMap.kreinMultiCenterMatrixKernel`. -/
theorem kreinMultiCenterMatrixKernel_def {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ)
    (a : Fin N → X) (x y : X) :
    kreinMultiCenterMatrixKernel G₀ α a x y =
      G₀ x y + ∑ i : Fin N, ∑ j : Fin N, G₀ x (a i) * (kreinMatrix G₀ α a)⁻¹ i j * G₀ (a j) y :=
  rfl

@[simp, grind =] theorem kreinMultiCenterMatrixKernel_apply {N : ℕ} (G₀ : X → X → ℂ)
    (α : Fin N → ℂ) (a : Fin N → X) (x y : X) :
    kreinMultiCenterMatrixKernel G₀ α a x y =
      G₀ x y + ∑ i : Fin N, ∑ j : Fin N, G₀ x (a i) * (kreinMatrix G₀ α a)⁻¹ i j * G₀ (a j) y :=
  rfl

/-- For `N = 0` centers, `LinearPMap.kreinMultiCenterMatrixKernel` reduces to `G₀`. -/
theorem kreinMultiCenterMatrixKernel_zero (G₀ : X → X → ℂ) (α : Fin 0 → ℂ) (a : Fin 0 → X)
    (x y : X) :
    kreinMultiCenterMatrixKernel G₀ α a x y = G₀ x y := by
  simp

/-- The **recursive `N`-center Krein Green's kernel**, applying successive rank-one updates at
centers `a 0, ..., a (N - 1)`. -/
def kreinMultiCenterRec :
    ∀ {N : ℕ}, (X → X → ℂ) → (Fin N → ℂ) → (Fin N → X) → X → X → ℂ
  | 0, G₀, _, _, x, y => G₀ x y
  | N + 1, G₀, α, a, x, y =>
    let G_prev := kreinMultiCenterRec G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)
    let c := a (Fin.last N)
    G_prev x y + G_prev x c * G_prev c y / ((α (Fin.last N))⁻¹ - G_prev c c)

@[simp, grind =] theorem kreinMultiCenterRec_zero (G₀ : X → X → ℂ) (α : Fin 0 → ℂ)
    (a : Fin 0 → X) (x y : X) :
    kreinMultiCenterRec G₀ α a x y = G₀ x y := rfl

@[simp, grind =] theorem kreinMultiCenterRec_succ {N : ℕ} (G₀ : X → X → ℂ)
    (α : Fin (N + 1) → ℂ) (a : Fin (N + 1) → X) (x y : X) :
    kreinMultiCenterRec G₀ α a x y =
      kreinMultiCenterRec G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc) x y +
        kreinMultiCenterRec G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc) x (a (Fin.last N)) *
          kreinMultiCenterRec G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc) (a (Fin.last N)) y /
          ((α (Fin.last N))⁻¹ -
            kreinMultiCenterRec G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc) (a (Fin.last N))
              (a (Fin.last N))) := rfl

private lemma fin_castAdd_one {N : ℕ} (i : Fin N) : Fin.castAdd 1 i = i.castSucc :=
  Fin.ext rfl

private lemma fin_natAdd_zero {N : ℕ} : Fin.natAdd N (0 : Fin 1) = Fin.last N :=
  Fin.ext (by simp)

private def kreinBlockB {N : ℕ} (G₀ : X → X → ℂ) (a : Fin (N + 1) → X) :
    Matrix (Fin N) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ -G₀ (a (Fin.castSucc i)) (a (Fin.last N))

private def kreinBlockC {N : ℕ} (G₀ : X → X → ℂ) (a : Fin (N + 1) → X) :
    Matrix (Fin 1) (Fin N) ℂ :=
  Matrix.of fun _ j ↦ -G₀ (a (Fin.last N)) (a (Fin.castSucc j))

private def kreinBlockD {N : ℕ} (G₀ : X → X → ℂ) (α : Fin (N + 1) → ℂ) (a : Fin (N + 1) → X) :
    Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ (α (Fin.last N))⁻¹ - G₀ (a (Fin.last N)) (a (Fin.last N))

private lemma kreinMatrix_submatrix_finSumFinEquiv {N : ℕ} (G₀ : X → X → ℂ)
    (α : Fin (N + 1) → ℂ) (a : Fin (N + 1) → X) :
    (kreinMatrix G₀ α a).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc))
        (kreinBlockB G₀ a) (kreinBlockC G₀ a) (kreinBlockD G₀ α a) := by
  ext u v
  rcases u with i | i <;> rcases v with j | j
  · simp [Matrix.submatrix_apply, finSumFinEquiv_apply_left, fin_castAdd_one]
  · rw [Fin.eq_zero j]
    simp [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      fin_castAdd_one, fin_natAdd_zero, Fin.castSucc_ne_last, kreinBlockB]
  · rw [Fin.eq_zero i]
    simp [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      fin_castAdd_one, fin_natAdd_zero, (Fin.castSucc_ne_last j).symm, kreinBlockC]
  · rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [Matrix.submatrix_apply, finSumFinEquiv_apply_right, fin_natAdd_zero, kreinBlockD]

private lemma schurComplement_zero_zero {N : ℕ} (G₀ : X → X → ℂ) (α : Fin (N + 1) → ℂ)
    (a : Fin (N + 1) → X) [Invertible (kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc))] :
    (kreinBlockD G₀ α a -
      kreinBlockC G₀ a * ⅟(kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)) *
        kreinBlockB G₀ a) 0 0 =
      (α (Fin.last N))⁻¹ -
        kreinMultiCenterMatrixKernel G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)
          (a (Fin.last N)) (a (Fin.last N)) := by
  rw [Matrix.invOf_eq_nonsing_inv, Matrix.sub_apply, Matrix.mul_apply,
    kreinMultiCenterMatrixKernel_def]
  simp only [kreinBlockD, kreinBlockC, kreinBlockB, Matrix.of_apply, Matrix.mul_apply, neg_mul,
    mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
  ring

/-- **Schur-complement determinant identity** for `kreinMatrix`: when the leading `N × N` minor
is invertible, `det Φ^{(N+1)}` equals `(det Φ^{(N)}) * (α_N⁻¹ - G_matrix^{(N)}(a_N, a_N))`. -/
theorem det_kreinMatrix_succ {N : ℕ} (G₀ : X → X → ℂ) (α : Fin (N + 1) → ℂ)
    (a : Fin (N + 1) → X)
    (hA : IsUnit (kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)).det) :
    (kreinMatrix G₀ α a).det =
      (kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)).det *
        ((α (Fin.last N))⁻¹ -
          kreinMultiCenterMatrixKernel G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)
            (a (Fin.last N)) (a (Fin.last N))) := by
  set A := kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)
  cases (A.isUnit_iff_isUnit_det.mpr hA).nonempty_invertible
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (kreinMatrix G₀ α a),
    kreinMatrix_submatrix_finSumFinEquiv,
    Matrix.det_fromBlocks₁₁ A (kreinBlockB G₀ a) (kreinBlockC G₀ a) (kreinBlockD G₀ α a),
    Matrix.det_unique (kreinBlockD G₀ α a - kreinBlockC G₀ a * ⅟A * kreinBlockB G₀ a),
    Fin.default_eq_zero, schurComplement_zero_zero G₀ α a]

private lemma kreinMultiCenterMatrixKernel_succ_step {N : ℕ} (G₀ : X → X → ℂ)
    (α : Fin (N + 1) → ℂ) (a : Fin (N + 1) → X)
    (hA : IsUnit (kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)).det)
    (hΦ : IsUnit (kreinMatrix G₀ α a).det) (x y : X) :
    kreinMultiCenterMatrixKernel G₀ α a x y =
      kreinMultiCenterMatrixKernel G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc) x y +
        kreinMultiCenterMatrixKernel G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc) x (a (Fin.last N)) *
          kreinMultiCenterMatrixKernel G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)
            (a (Fin.last N)) y /
          ((α (Fin.last N))⁻¹ -
            kreinMultiCenterMatrixKernel G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)
              (a (Fin.last N)) (a (Fin.last N))) := by
  let α' := α ∘ Fin.castSucc
  let a' := a ∘ Fin.castSucc
  let c := a (Fin.last N)
  set A := kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)
  let B := kreinBlockB G₀ a
  let C := kreinBlockC G₀ a
  let D := kreinBlockD G₀ α a
  cases (A.isUnit_iff_isUnit_det.mpr hA).nonempty_invertible
  cases ((kreinMatrix G₀ α a).isUnit_iff_isUnit_det.mpr hΦ).nonempty_invertible
  have hFB_ne : Nonempty (Invertible (Matrix.fromBlocks A B C D)) :=
    ⟨(Matrix.submatrixEquivInvertible (kreinMatrix G₀ α a) finSumFinEquiv finSumFinEquiv).copy
      (Matrix.fromBlocks A B C D) (kreinMatrix_submatrix_finSumFinEquiv G₀ α a).symm⟩
  cases hFB_ne
  let S : Matrix (Fin 1) (Fin 1) ℂ := D - C * ⅟A * B
  have hS_ne : Nonempty (Invertible S) := ⟨Matrix.invertibleOfFromBlocks₁₁Invertible A B C D⟩
  cases hS_ne
  have hs_eq : S 0 0 = (α (Fin.last N))⁻¹ - kreinMultiCenterMatrixKernel G₀ α' a' c c :=
    schurComplement_zero_zero G₀ α a
  have hs_inv : S⁻¹ 0 0 = (S 0 0)⁻¹ := by
    have hmul : (S⁻¹ * S) 0 0 = 1 := by
      rw [Matrix.nonsing_inv_mul S (Matrix.isUnit_det_of_invertible S), Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fintype.sum_unique] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hinv_blocks : (kreinMatrix G₀ α a)⁻¹.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) (-(A⁻¹ * B * S⁻¹))
        (-(S⁻¹ * C * A⁻¹)) S⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv (kreinMatrix G₀ α a) finSumFinEquiv finSumFinEquiv,
      kreinMatrix_submatrix_finSumFinEquiv G₀ α a, ← Matrix.invOf_eq_nonsing_inv,
      Matrix.invOf_fromBlocks₁₁_eq A B C D,
      show ⅟(D - C * ⅟A * B) = S⁻¹ from Matrix.invOf_eq_nonsing_inv S,
      Matrix.invOf_eq_nonsing_inv]
  have hinv_entry (u v : Fin N ⊕ Fin 1) :
      (kreinMatrix G₀ α a)⁻¹ (finSumFinEquiv u) (finSumFinEquiv v) =
        Matrix.fromBlocks (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) (-(A⁻¹ * B * S⁻¹))
          (-(S⁻¹ * C * A⁻¹)) S⁻¹ u v :=
    congrArg (fun M : Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℂ ↦ M u v) hinv_blocks
  have hsplit : ∑ p : Fin (N + 1), ∑ q : Fin (N + 1),
      G₀ x (a p) * (kreinMatrix G₀ α a)⁻¹ p q * G₀ (a q) y =
      ∑ u : Fin N ⊕ Fin 1, ∑ v : Fin N ⊕ Fin 1,
        G₀ x (a (finSumFinEquiv u)) *
          (kreinMatrix G₀ α a)⁻¹ (finSumFinEquiv u) (finSumFinEquiv v) *
          G₀ (a (finSumFinEquiv v)) y := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    exact Finset.sum_congr rfl fun u _ ↦ (Equiv.sum_comp finSumFinEquiv _).symm
  let U : ℂ := ∑ i : Fin N, ∑ p : Fin N, G₀ x (a' i) * A⁻¹ i p * G₀ (a' p) c
  let V : ℂ := ∑ q : Fin N, ∑ j : Fin N, G₀ c (a' q) * A⁻¹ q j * G₀ (a' j) y
  have h_inl_inl : ∑ i : Fin N, ∑ j : Fin N,
      G₀ x (a' i) * (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) i j * G₀ (a' j) y =
      (∑ i : Fin N, ∑ j : Fin N, G₀ x (a' i) * A⁻¹ i j * G₀ (a' j) y) +
        (S 0 0)⁻¹ * U * V := by
    have hterm (i j : Fin N) :
        G₀ x (a' i) * (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) i j * G₀ (a' j) y =
          G₀ x (a' i) * A⁻¹ i j * G₀ (a' j) y +
            ((S 0 0)⁻¹ * ∑ p : Fin N, G₀ x (a' i) * A⁻¹ i p * G₀ (a' p) c) *
              (∑ q : Fin N, G₀ c (a' q) * A⁻¹ q j * G₀ (a' j) y) := by
      have hblk : (A⁻¹ * B * S⁻¹ * C * A⁻¹) i j =
          ((A⁻¹ * B) * S⁻¹ * (C * A⁻¹)) i j := by
        simp only [Matrix.mul_assoc]
      rw [Matrix.add_apply, hblk, mul_add, add_mul]
      congr 1
      simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, hs_inv, B, C,
        kreinBlockB, kreinBlockC, Matrix.of_apply, mul_neg, neg_mul, Finset.sum_neg_distrib,
        neg_neg, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [a', c]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    calc
      ∑ i : Fin N, ∑ j : Fin N,
          ((S 0 0)⁻¹ * ∑ p : Fin N, G₀ x (a' i) * A⁻¹ i p * G₀ (a' p) c) *
            ∑ q : Fin N, G₀ c (a' q) * A⁻¹ q j * G₀ (a' j) y
          = ∑ i : Fin N, ((S 0 0)⁻¹ * ∑ p : Fin N, G₀ x (a' i) * A⁻¹ i p * G₀ (a' p) c) *
              ∑ j : Fin N, ∑ q : Fin N, G₀ c (a' q) * A⁻¹ q j * G₀ (a' j) y :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (S 0 0)⁻¹ * U * V := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun j q ↦ G₀ c (a' q) * A⁻¹ q j * G₀ (a' j) y)]
  have h_inl_inr : ∑ i : Fin N, G₀ x (a' i) * (-(A⁻¹ * B * S⁻¹)) i 0 * G₀ c y =
      (S 0 0)⁻¹ * U * G₀ c y := by
    have hterm (i : Fin N) :
        G₀ x (a' i) * (-(A⁻¹ * B * S⁻¹)) i 0 * G₀ c y =
          (S 0 0)⁻¹ * (∑ p : Fin N, G₀ x (a' i) * A⁻¹ i p * G₀ (a' p) c) * G₀ c y := by
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
        hs_inv, B, kreinBlockB, Matrix.of_apply, mul_neg, neg_mul, Finset.sum_neg_distrib,
        neg_neg, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [a', c]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  have h_inr_inl : ∑ j : Fin N, G₀ x c * (-(S⁻¹ * C * A⁻¹)) 0 j * G₀ (a' j) y =
      (S 0 0)⁻¹ * G₀ x c * V := by
    have hterm (j : Fin N) :
        G₀ x c * (-(S⁻¹ * C * A⁻¹)) 0 j * G₀ (a' j) y =
          ((S 0 0)⁻¹ * G₀ x c) * (∑ q : Fin N, G₀ c (a' q) * A⁻¹ q j * G₀ (a' j) y) := by
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
        hs_inv, C, kreinBlockC, Matrix.of_apply, mul_neg, neg_mul, Finset.sum_neg_distrib,
        neg_neg, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [a', c]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j q ↦ G₀ c (a' q) * A⁻¹ q j * G₀ (a' j) y)]
  rw [kreinMultiCenterMatrixKernel_def, hsplit]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    hinv_entry, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    fin_castAdd_one, fin_natAdd_zero, Finset.sum_add_distrib]
  have hsum :
      G₀ x y +
          (∑ i : Fin N, ∑ j : Fin N,
              G₀ x (a' i) * (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) i j * G₀ (a' j) y +
            ∑ j : Fin N, G₀ x c * (-(S⁻¹ * C * A⁻¹)) 0 j * G₀ (a' j) y +
            (∑ i : Fin N, G₀ x (a' i) * (-(A⁻¹ * B * S⁻¹)) i 0 * G₀ c y +
              G₀ x c * S⁻¹ 0 0 * G₀ c y)) =
        kreinMultiCenterMatrixKernel G₀ α' a' x y +
          kreinMultiCenterMatrixKernel G₀ α' a' x c *
            kreinMultiCenterMatrixKernel G₀ α' a' c y / ((α (Fin.last N))⁻¹ -
              kreinMultiCenterMatrixKernel G₀ α' a' c c) := by
    rw [h_inl_inl, h_inl_inr, h_inr_inl, hs_inv, kreinMultiCenterMatrixKernel_def,
      kreinMultiCenterMatrixKernel_def, kreinMultiCenterMatrixKernel_def, ← hs_eq]
    change G₀ x y +
        ((∑ i : Fin N, ∑ j : Fin N, G₀ x (a' i) * A⁻¹ i j * G₀ (a' j) y + (S 0 0)⁻¹ * U * V) +
          (S 0 0)⁻¹ * G₀ x c * V + ((S 0 0)⁻¹ * U * G₀ c y + G₀ x c * (S 0 0)⁻¹ * G₀ c y)) =
      G₀ x y + ∑ i : Fin N, ∑ j : Fin N, G₀ x (a' i) * A⁻¹ i j * G₀ (a' j) y +
        (G₀ x c + U) * (G₀ c y + V) / S 0 0
    rw [div_eq_mul_inv]
    ring
  exact hsum

private lemma castSucc_comp_castLE {m N : ℕ} (hm : m ≤ N) :
    Fin.castSucc ∘ Fin.castLE hm = Fin.castLE (hm.trans (Nat.le_succ N)) := rfl

private lemma castLE_le_succ {N : ℕ} : Fin.castLE (Nat.le_succ N) = Fin.castSucc :=
  funext fun _ ↦ Fin.ext rfl

private lemma castLE_refl {N : ℕ} : Fin.castLE (le_refl N) = id := by
  funext i
  exact Fin.ext rfl

/-- **Multi-center recursive vs. matrix Krein equivalence**: if every leading principal minor
`m ≤ N` of `kreinMatrix G₀ α a` is a unit, then `kreinMultiCenterRec` equals
`kreinMultiCenterMatrixKernel` everywhere. -/
theorem kreinMultiCenterRec_eq_matrixKernel :
    ∀ {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ) (a : Fin N → X),
      (∀ (m : ℕ) (hm : m ≤ N),
        IsUnit (kreinMatrix G₀ (α ∘ Fin.castLE hm) (a ∘ Fin.castLE hm)).det) →
      ∀ x y : X, kreinMultiCenterRec G₀ α a x y = kreinMultiCenterMatrixKernel G₀ α a x y
  | 0, G₀, α, a, _, x, y => by
    rw [kreinMultiCenterRec_zero, kreinMultiCenterMatrixKernel_zero]
  | N + 1, G₀, α, a, hdet, x, y => by
    have hdet' : ∀ (m : ℕ) (hm : m ≤ N),
        IsUnit (kreinMatrix G₀ ((α ∘ Fin.castSucc) ∘ Fin.castLE hm)
          ((a ∘ Fin.castSucc) ∘ Fin.castLE hm)).det := by
      intro m hm
      rw [Function.comp_assoc, Function.comp_assoc, castSucc_comp_castLE hm]
      exact hdet m (hm.trans (Nat.le_succ N))
    have ih := fun u v ↦
      kreinMultiCenterRec_eq_matrixKernel G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc) hdet' u v
    have hA : IsUnit (kreinMatrix G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)).det := by
      simpa only [castLE_le_succ] using hdet N (Nat.le_succ N)
    have hΦ : IsUnit (kreinMatrix G₀ α a).det := by
      simpa only [castLE_refl, Function.comp_id] using hdet (N + 1) le_rfl
    rw [kreinMultiCenterRec_succ, ih x y, ih x (a (Fin.last N)), ih (a (Fin.last N)) y,
      ih (a (Fin.last N)) (a (Fin.last N))]
    exact (kreinMultiCenterMatrixKernel_succ_step G₀ α a hA hΦ x y).symm

/-- **Schur-complement denominator nonvanishing at stage `k < N`**: under leading principal
minor invertibility up to `N`, every intermediate recursive denominator is nonzero. -/
theorem kreinMultiCenterRec_denom_ne_zero {N : ℕ} (G₀ : X → X → ℂ) (α : Fin N → ℂ)
    (a : Fin N → X)
    (hdet : ∀ (m : ℕ) (hm : m ≤ N),
      IsUnit (kreinMatrix G₀ (α ∘ Fin.castLE hm) (a ∘ Fin.castLE hm)).det)
    {k : ℕ} (hk : k < N) :
    (α ⟨k, hk⟩)⁻¹ -
      kreinMultiCenterRec G₀ (α ∘ Fin.castLE hk.le) (a ∘ Fin.castLE hk.le)
        (a ⟨k, hk⟩) (a ⟨k, hk⟩) ≠ 0 := by
  let αk := α ∘ Fin.castLE hk
  let ak := a ∘ Fin.castLE hk
  have hcast_α : αk ∘ Fin.castSucc = α ∘ Fin.castLE hk.le :=
    funext fun _ ↦ congrArg α (Fin.ext rfl)
  have hcast_a : ak ∘ Fin.castSucc = a ∘ Fin.castLE hk.le :=
    funext fun _ ↦ congrArg a (Fin.ext rfl)
  have hlast_α : αk (Fin.last k) = α ⟨k, hk⟩ := rfl
  have hlast_a : ak (Fin.last k) = a ⟨k, hk⟩ := rfl
  have hdet_prev : ∀ (m : ℕ) (hm : m ≤ k),
      IsUnit (kreinMatrix G₀ ((αk ∘ Fin.castSucc) ∘ Fin.castLE hm)
        ((ak ∘ Fin.castSucc) ∘ Fin.castLE hm)).det := by
    intro m hm
    rw [Function.comp_assoc, Function.comp_assoc, castSucc_comp_castLE hm, Function.comp_assoc,
      Function.comp_assoc]
    exact hdet m (hm.trans hk.le)
  have hrec := kreinMultiCenterRec_eq_matrixKernel G₀ (αk ∘ Fin.castSucc) (ak ∘ Fin.castSucc)
    hdet_prev (ak (Fin.last k)) (ak (Fin.last k))
  have hA : IsUnit (kreinMatrix G₀ (αk ∘ Fin.castSucc) (ak ∘ Fin.castSucc)).det := by
    rw [hcast_α, hcast_a]
    exact hdet k hk.le
  have hΦ : IsUnit (kreinMatrix G₀ αk ak).det := hdet (k + 1) hk
  have hmul := det_kreinMatrix_succ G₀ αk ak hA
  rw [← hlast_α, ← hlast_a, ← hcast_α, ← hcast_a, hrec]
  intro h0
  rw [h0, mul_zero] at hmul
  exact hΦ.ne_zero hmul

/-- **Final-stage Schur-complement denominator nonvanishing**: specialization of
`LinearPMap.kreinMultiCenterRec_denom_ne_zero` to the last center `Fin.last N`. -/
theorem kreinMultiCenterRec_last_denom_ne_zero {N : ℕ} (G₀ : X → X → ℂ)
    (α : Fin (N + 1) → ℂ) (a : Fin (N + 1) → X)
    (hdet : ∀ (m : ℕ) (hm : m ≤ N + 1),
      IsUnit (kreinMatrix G₀ (α ∘ Fin.castLE hm) (a ∘ Fin.castLE hm)).det) :
    (α (Fin.last N))⁻¹ -
      kreinMultiCenterRec G₀ (α ∘ Fin.castSucc) (a ∘ Fin.castSucc)
        (a (Fin.last N)) (a (Fin.last N)) ≠ 0 :=
  kreinMultiCenterRec_denom_ne_zero G₀ α a hdet (Nat.lt_succ_self N)

end MultiCenter

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- Active ground-state mode profile `φ₀ = ![1, 1]` on `Fin 2`. -/
def twoLevelModeZero : Fin 2 → ℂ := ![1, 1]

/-- Definitional unfolding of `LinearPMap.twoLevelModeZero`. -/
theorem twoLevelModeZero_def : twoLevelModeZero = ![1, 1] := rfl

@[simp, grind =] theorem twoLevelModeZero_apply (i : Fin 2) :
    twoLevelModeZero i = (![1, 1] : Fin 2 → ℂ) i := rfl

/-- Excited mode profile `φ₁ = ![0, 1]` on `Fin 2`, having a node at site `0`. -/
def twoLevelModeOne : Fin 2 → ℂ := ![0, 1]

/-- Definitional unfolding of `LinearPMap.twoLevelModeOne`. -/
theorem twoLevelModeOne_def : twoLevelModeOne = ![0, 1] := rfl

@[simp, grind =] theorem twoLevelModeOne_apply (i : Fin 2) :
    twoLevelModeOne i = (![0, 1] : Fin 2 → ℂ) i := rfl

/-- Concrete two-level spectral Green's kernel on `Fin 2` with eigenvalues `E₀ = 1` and
`E₁ = 3`. -/
def twoLevelGreenKernel (x y : Fin 2) (z : ℂ) : ℂ :=
  twoLevelModeZero x * star (twoLevelModeZero y) / (1 - z) +
    twoLevelModeOne x * star (twoLevelModeOne y) / (3 - z)

/-- Definitional unfolding of `LinearPMap.twoLevelGreenKernel`. -/
theorem twoLevelGreenKernel_def (x y : Fin 2) (z : ℂ) :
    twoLevelGreenKernel x y z =
      twoLevelModeZero x * star (twoLevelModeZero y) / (1 - z) +
        twoLevelModeOne x * star (twoLevelModeOne y) / (3 - z) := rfl

@[simp, grind =] theorem twoLevelGreenKernel_apply (x y : Fin 2) (z : ℂ) :
    twoLevelGreenKernel x y z =
      twoLevelModeZero x * star (twoLevelModeZero y) / (1 - z) +
        twoLevelModeOne x * star (twoLevelModeOne y) / (3 - z) := rfl

/-- Probe vectors `w₀ = (1, 0)` and `w₁ = (1, 1)` in `EuclideanSpace ℂ (Fin 2)` realizing
`twoLevelGreenKernel` as matrix elements of `((diagTwoOp 1 3).toLinearMap.toPMap ⊤).subInv z`. -/
def twoLevelProbeVec (x : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  if x = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![1, 1]

/-- Operator-kernel realization: `twoLevelGreenKernel x y z` equals the matrix element of the
shifted inverse of `diagTwoOp 1 3` on `EuclideanSpace ℂ (Fin 2)` for `z ∉ {1, 3}`. -/
theorem inner_subInv_diagTwoOp_eq_twoLevelGreenKernel {x y : Fin 2} {z : ℂ}
    (hz₁ : z ≠ 1) (hz₃ : z ≠ 3) :
    ⟪twoLevelProbeVec y,
        ((diagTwoOp 1 3).toLinearMap.toPMap ⊤).subInv z (twoLevelProbeVec x)⟫_ℂ =
      twoLevelGreenKernel x y z := by
  have hz_res : z ∈ ((diagTwoOp 1 3).toLinearMap.toPMap ⊤).resolventSet := by
    by_contra hnot
    have hmem : z ∈ ((diagTwoOp 1 3).toLinearMap.toPMap ⊤).spectrum :=
      (mem_spectrum_iff _ _).mpr hnot
    rw [spectrum_diagTwoOp] at hmem
    simp [hz₁, hz₃] at hmem
  rw [subInv_apply hz_res, resolvent_diagTwoOp hz₁ hz₃, inner_neg_right,
    PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;>
    simp [twoLevelProbeVec, twoLevelModeZero_apply, twoLevelModeOne_apply,
      twoLevelGreenKernel_apply, diagTwoOp_apply_zero, diagTwoOp_apply_one, inner] <;>
    simp only [← neg_sub 1 z, ← neg_sub 3 z, inv_neg] <;>
    ring

/-- **Positive witness (pole cancellation at `z = 1`)**: since mode `0` is active at center `0`,
the unperturbed simple pole of `twoLevelGreenKernel` at `z = 1` cancels under `α = 1`,
yielding a finite removable-singularity limit. -/
theorem tendsto_twoLevel_kreinGreenKernel_at_one (x y : Fin 2) :
    Tendsto (kreinGreenKernel twoLevelGreenKernel 1 0 x y) (𝓝[≠] 1)
      (𝓝 (twoLevelModeOne x * star (twoLevelModeOne y) / 2 -
        twoLevelModeZero x * star (twoLevelModeZero y))) := by
  let g_reg : Fin 2 → Fin 2 → ℂ → ℂ := fun u v z ↦
    twoLevelModeOne u * star (twoLevelModeOne v) / (3 - z)
  have hφ0 : twoLevelModeZero 0 ≠ 0 := by simp [twoLevelModeZero_apply]
  have hxy : ∀ᶠ z in 𝓝[≠] (1 : ℂ), twoLevelGreenKernel x y z =
      twoLevelModeZero x * star (twoLevelModeZero y) / (1 - z) + g_reg x y z :=
    Eventually.of_forall fun z ↦ rfl
  have hxa : ∀ᶠ z in 𝓝[≠] (1 : ℂ), twoLevelGreenKernel x 0 z =
      twoLevelModeZero x * star (twoLevelModeZero 0) / (1 - z) + g_reg x 0 z :=
    Eventually.of_forall fun z ↦ rfl
  have hay : ∀ᶠ z in 𝓝[≠] (1 : ℂ), twoLevelGreenKernel 0 y z =
      twoLevelModeZero 0 * star (twoLevelModeZero y) / (1 - z) + g_reg 0 y z :=
    Eventually.of_forall fun z ↦ rfl
  have haa : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (1 : ℂ)⁻¹ - twoLevelGreenKernel 0 0 z =
      (1 : ℂ) - (‖twoLevelModeZero 0‖ ^ 2 : ℂ) / (1 - z) :=
    Eventually.of_forall fun z ↦ by
      simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]
  have hL_xy : Tendsto (g_reg x y) (𝓝[≠] (1 : ℂ))
      (𝓝 (twoLevelModeOne x * star (twoLevelModeOne y) / 2)) := by
    have hcont : ContinuousAt (g_reg x y) 1 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa only [g_reg, show (3 : ℂ) - 1 = 2 by norm_num] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hL_xa : Tendsto (g_reg x 0) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    simp [g_reg]
  have hL_ay : Tendsto (g_reg 0 y) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    simp [g_reg]
  have hlim := tendsto_kreinGreenKernel_of_ne_zero (D := fun _ : ℂ ↦ (1 : ℂ)) hφ0 hxy hxa hay haa
    hL_xy hL_xa hL_ay tendsto_const_nhds
  have hnorm0 : ‖twoLevelModeZero 0‖ = 1 := by simp [twoLevelModeZero_apply]
  simpa [hnorm0] using hlim

/-- **Sharpness witness (node pole persistence at `z = 3`)**: because mode `1` has a node at
center `0` (`twoLevelModeOne 0 = 0`), the pole at `z = 3` persists with unchanged residue
`twoLevelModeOne x * star (twoLevelModeOne y)`. -/
theorem tendsto_sub_mul_twoLevel_kreinGreenKernel_at_three (x y : Fin 2) :
    Tendsto (fun z ↦ (3 - z) * kreinGreenKernel twoLevelGreenKernel 1 0 x y z) (𝓝[≠] 3)
      (𝓝 (twoLevelModeOne x * star (twoLevelModeOne y))) := by
  let g_reg : Fin 2 → Fin 2 → ℂ → ℂ := fun u v z ↦
    twoLevelModeZero u * star (twoLevelModeZero v) / (1 - z)
  have hφ0 : twoLevelModeOne 0 = 0 := by simp [twoLevelModeOne_apply]
  have hxy : ∀ᶠ z in 𝓝[≠] (3 : ℂ), twoLevelGreenKernel x y z =
      twoLevelModeOne x * star (twoLevelModeOne y) / (3 - z) + g_reg x y z :=
    Eventually.of_forall fun z ↦ by rw [twoLevelGreenKernel_def, add_comm]
  have hxa : ∀ᶠ z in 𝓝[≠] (3 : ℂ), twoLevelGreenKernel x 0 z =
      twoLevelModeOne x * star (twoLevelModeOne 0) / (3 - z) + g_reg x 0 z :=
    Eventually.of_forall fun z ↦ by rw [twoLevelGreenKernel_def, add_comm]
  have hay : ∀ᶠ z in 𝓝[≠] (3 : ℂ), twoLevelGreenKernel 0 y z =
      twoLevelModeOne 0 * star (twoLevelModeOne y) / (3 - z) + g_reg 0 y z :=
    Eventually.of_forall fun z ↦ by rw [twoLevelGreenKernel_def, add_comm]
  have hL (u v : Fin 2) : Tendsto (g_reg u v) (𝓝[≠] (3 : ℂ))
      (𝓝 (twoLevelModeZero u * star (twoLevelModeZero v) / (1 - 3))) :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  have hΦ : Tendsto (fun z ↦ (1 : ℂ)⁻¹ - twoLevelGreenKernel 0 0 z) (𝓝[≠] (3 : ℂ))
      (𝓝 ((1 : ℂ) - 1 / (1 - 3))) := by
    have hcont : ContinuousAt (fun z ↦ (1 : ℂ)⁻¹ - twoLevelGreenKernel 0 0 z) 3 := by
      have h00 : (fun z ↦ (1 : ℂ)⁻¹ - twoLevelGreenKernel 0 0 z) =
          fun z ↦ 1 - 1 / (1 - z) := by
        funext z
        simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]
      rw [h00]
      exact continuousAt_const.sub
        (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num))
    simpa only [inv_one, show twoLevelGreenKernel 0 0 3 = 1 / (1 - 3) by
      simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_sub_mul_kreinGreenKernel_of_eq_zero hφ0 hxy hxa hay (hL x y) (hL x 0) (hL 0 y) hΦ
    (by norm_num)

/-- Invertibility of every leading principal minor `m ≤ 2` for the concrete two-level,
two-center system at `z = 0` with couplings `α = 1/3` and centers `a = id`. -/
theorem isUnit_det_twoLevel_kreinMatrix (m : ℕ) (hm : m ≤ 2) :
    IsUnit (kreinMatrix (fun x y ↦ twoLevelGreenKernel x y 0)
      ((fun _ : Fin 2 ↦ (1 / 3 : ℂ)) ∘ Fin.castLE hm) (id ∘ Fin.castLE hm)).det := by
  have h00 : twoLevelGreenKernel 0 0 0 = 1 := by
    simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]
  have h01 : twoLevelGreenKernel 0 1 0 = 1 := by
    simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]
  have h10 : twoLevelGreenKernel 1 0 0 = 1 := by
    simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]
  have h11 : twoLevelGreenKernel 1 1 0 = 4 / 3 := by
    simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]; norm_num
  rcases Nat.le_succ_iff.mp hm with hm1 | rfl
  · rcases Nat.le_succ_iff.mp hm1 with hm0 | rfl
    · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
      rw [Matrix.det_isEmpty]
      exact isUnit_one
    · rw [Matrix.det_unique]
      simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]
      norm_num
  · rw [Matrix.det_fin_two]
    simp [twoLevelGreenKernel_apply, twoLevelModeZero_apply, twoLevelModeOne_apply]
    norm_num

/-- **Positive two-center witness (`N = 2`)**: the recursive rank-one Krein kernel coincides with
the `2 × 2` matrix Krein kernel on `twoLevelGreenKernel · · 0`. -/
theorem twoLevel_kreinMultiCenterRec_eq_matrixKernel (x y : Fin 2) :
    kreinMultiCenterRec (fun u v ↦ twoLevelGreenKernel u v 0) (fun _ ↦ (1 / 3 : ℂ)) id x y =
      kreinMultiCenterMatrixKernel (fun u v ↦ twoLevelGreenKernel u v 0) (fun _ ↦ (1 / 3 : ℂ))
        id x y :=
  kreinMultiCenterRec_eq_matrixKernel (fun u v ↦ twoLevelGreenKernel u v 0)
    (fun _ ↦ (1 / 3 : ℂ)) id isUnit_det_twoLevel_kreinMatrix x y

/-- Rank-one self-adjoint perturbation of `LinearPMap.invSuccDiagPMap` on `ℓ²(ℕ, ℂ)` by the
projection onto `lp.single 2 0 1` with real coupling `c : ℝ`. -/
def invSuccRankOnePerturb (c : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1
  let P := ContinuousLinearMap.smulRight (innerSL ℂ e₀) ((c : ℂ) • e₀)
  (invSuccDiagCLM + P).toLinearMap.toPMap ⊤

/-- `invSuccRankOnePerturb c` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_invSuccRankOnePerturb (c : ℝ) :
    IsSelfAdjoint (invSuccRankOnePerturb c) := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1
  let P := ContinuousLinearMap.smulRight (innerSL ℂ e₀) ((c : ℂ) • e₀)
  have hP : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    ext1 x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [P, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← inner_conj_symm y e₀]
    ring
  exact isSelfAdjoint_toPMap_top (isSelfAdjoint_invSuccDiagCLM.add hP)

/-- **Operator-level Weyl invariance witness on `ℓ²(ℕ, ℂ)`**: perturbing `invSuccDiagPMap` by
a rank-one operator preserves `nonDiscreteSpectrum`, so `0` remains in the essential spectrum. -/
theorem nonDiscreteSpectrum_invSuccRankOnePerturb (c : ℝ) :
    (invSuccRankOnePerturb c).nonDiscreteSpectrum = invSuccDiagPMap.nonDiscreteSpectrum ∧
      (0 : ℂ) ∈ (invSuccRankOnePerturb c).nonDiscreteSpectrum := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1
  let P := ContinuousLinearMap.smulRight (innerSL ℂ e₀) ((c : ℂ) • e₀)
  let T₁ := invSuccRankOnePerturb c
  have hT₁ : IsSelfAdjoint T₁ := isSelfAdjoint_invSuccRankOnePerturb c
  have hz₁ : Complex.I ∈ T₁.resolventSet := hT₁.I_mem_resolventSet
  have hz₂ : Complex.I ∈ invSuccDiagPMap.resolventSet :=
    isSelfAdjoint_invSuccDiagPMap.I_mem_resolventSet
  have hdiff : T₁.subInv Complex.I - invSuccDiagPMap.subInv Complex.I =
      -(T₁.resolvent Complex.I ∘L P ∘L invSuccDiagPMap.resolvent Complex.I) := by
    ext1 x
    rw [_root_.sub_apply, subInv_apply hz₁, subInv_apply hz₂, _root_.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hsmul : Complex.I • (T₁.resolvent Complex.I x - invSuccDiagPMap.resolvent Complex.I x) -
        T₁ ⟨T₁.resolvent Complex.I x - invSuccDiagPMap.resolvent Complex.I x, trivial⟩ =
        P (invSuccDiagPMap.resolvent Complex.I x) := by
      have h1 : Complex.I • T₁.resolvent Complex.I x -
          T₁ ⟨T₁.resolvent Complex.I x, resolvent_mem_domain hz₁ x⟩ = x :=
        smul_sub_apply_resolvent hz₁ x
      have h2 : Complex.I • invSuccDiagPMap.resolvent Complex.I x -
          invSuccDiagPMap ⟨invSuccDiagPMap.resolvent Complex.I x,
            resolvent_mem_domain hz₂ x⟩ = x :=
        smul_sub_apply_resolvent hz₂ x
      have hT1_eq (u : lp (fun _ : ℕ ↦ ℂ) 2) :
          T₁ ⟨u, trivial⟩ = invSuccDiagPMap ⟨u, trivial⟩ + P u := rfl
      have hsub_dom : (⟨T₁.resolvent Complex.I x - invSuccDiagPMap.resolvent Complex.I x,
          trivial⟩ : T₁.domain) =
          ⟨T₁.resolvent Complex.I x, trivial⟩ -
            ⟨invSuccDiagPMap.resolvent Complex.I x, trivial⟩ := rfl
      rw [hsub_dom, T₁.map_sub, hT1_eq (invSuccDiagPMap.resolvent Complex.I x), smul_sub]
      calc Complex.I • T₁.resolvent Complex.I x -
              Complex.I • invSuccDiagPMap.resolvent Complex.I x -
            (T₁ ⟨T₁.resolvent Complex.I x, trivial⟩ -
              (invSuccDiagPMap ⟨invSuccDiagPMap.resolvent Complex.I x, trivial⟩ +
                P (invSuccDiagPMap.resolvent Complex.I x)))
          = (Complex.I • T₁.resolvent Complex.I x -
              T₁ ⟨T₁.resolvent Complex.I x, resolvent_mem_domain hz₁ x⟩) -
            (Complex.I • invSuccDiagPMap.resolvent Complex.I x -
              invSuccDiagPMap ⟨invSuccDiagPMap.resolvent Complex.I x,
                resolvent_mem_domain hz₂ x⟩) +
            P (invSuccDiagPMap.resolvent Complex.I x) := by abel
        _ = P (invSuccDiagPMap.resolvent Complex.I x) := by rw [h1, h2, sub_self, zero_add]
    have hres := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ T₁.resolvent Complex.I v) hsmul
    rw [resolvent_smul_sub_apply hz₁ ⟨_, trivial⟩] at hres
    rw [← hres]
    module
  have hfin : (T₁.subInv Complex.I - invSuccDiagPMap.subInv Complex.I :
      lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).HasFiniteRange := by
    have hle : LinearMap.range (T₁.subInv Complex.I - invSuccDiagPMap.subInv Complex.I :
          lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≤
        Submodule.span ℂ {T₁.resolvent Complex.I ((c : ℂ) • e₀)} := by
      rintro _ ⟨ψ, rfl⟩
      have hpt := DFunLike.congr_fun hdiff ψ
      change (T₁.subInv Complex.I - invSuccDiagPMap.subInv Complex.I) ψ ∈
        Submodule.span ℂ {T₁.resolvent Complex.I ((c : ℂ) • e₀)}
      rw [hpt, _root_.neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      have hP_mem : P (invSuccDiagPMap.resolvent Complex.I ψ) =
          ⟪e₀, invSuccDiagPMap.resolvent Complex.I ψ⟫_ℂ • ((c : ℂ) • e₀) := rfl
      rw [hP_mem, _root_.map_smul (T₁.resolvent Complex.I) _ ((c : ℂ) • e₀)]
      exact Submodule.neg_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)
  have hspec := hT₁.nonDiscreteSpectrum_eq_of_hasFiniteRange_subInv_sub
    isSelfAdjoint_invSuccDiagPMap hz₁ hz₂ hfin
  exact ⟨hspec, hspec.symm ▸ zero_mem_nonDiscreteSpectrum_invSuccDiagPMap⟩

end Witnesses

end LinearPMap

end
