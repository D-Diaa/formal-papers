/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.FriedrichsBlock
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Perturbed Feshbach–Schur Expansions, Multiplication Self-Energies, and Weak Coupling Limits

Perturbative Feshbach–Schur theory for `H_λ = H₀ + λ V` along a normalized eigenvector `Ψ` of `H₀`
with zero first-order shift `⟪Ψ, V Ψ⟫_ℂ = 0`, concrete self-energy evaluations for unbounded
multiplication operators on `L²(μ, ℂ)` and diagonal operators on `ℓ²(ι, ℂ)`, and Davies' weak
coupling limit for Friedrichs Hamiltonians (both the upper-half-plane boundary limit of the
self-energy and the macroscopic van Hove dynamical limit `τ = t / λ²` to Markovian exponential
resonance decay).

## Main declarations

* `LinearPMap.perturbedOp`, `LinearPMap.isSelfAdjoint_perturbedOp`,
  `LinearPMap.starProjection_orthogonal_apply_of_inner_eq_zero`,
  `LinearPMap.norm_starProjection_orthogonal_apply_of_inner_eq_zero`,
  `LinearPMap.reducedSelfEnergy`, `LinearPMap.inner_neg_resolvent_perturbedOp`,
  `LinearPMap.norm_reducedSelfEnergy_sub_le`, `LinearPMap.isBigO_reducedSelfEnergy_sub`,
  `LinearPMap.inner_vacuum_neg_resolvent_friedrichsBlockOp_smul`: perturbed Feshbach–Schur
  expansion and uniform quantitative second-resolvent `O(|λ|)` remainder bound.
* `LinearPMap.integrable_friedrichsSelfEnergy_l2MultOp`,
  `LinearPMap.friedrichsSelfEnergy_l2MultOp`, `LinearPMap.friedrichsSelfEnergy_l2MultOp_ofReal`,
  `LinearPMap.summable_friedrichsSelfEnergy_lpDiagonalOp`,
  `LinearPMap.friedrichsSelfEnergy_lpDiagonalOp`: explicit integral and series formulas for
  `L²(μ, ℂ)` multiplication and `ℓ²(ι, ℂ)` diagonal reservoir operators.
* `LinearPMap.friedrichsCorrelation`, `LinearPMap.friedrichsResonanceShift`,
  `LinearPMap.friedrichsSelfEnergy_add_I_mul_eq_integral`,
  `LinearPMap.tendsto_friedrichsSelfEnergy_Ioi`, `LinearPMap.im_friedrichsResonanceShift_nonpos`,
  `LinearPMap.hasDerivAt_friedrichsSurvivalAmplitude`,
  `LinearPMap.tendsto_friedrichsWeakCoupling`: Davies' weak coupling boundary self-energy and
  macroscopic time-rescaled dynamical theorems.
* `LinearPMap.exists_l2_translation_friedrichsWeakCoupling_exp_decay`,
  `LinearPMap.exists_not_tendsto_friedrichsWeakCoupling_of_not_integrableOn`: continuous-spectrum
  Markovian decay benchmark on `L²(ℝ)` and correlation-integrability sharpness counterexample.

## References

* E. B. Davies, *Markovian master equations*, Comm. Math. Phys. 39 (1974), 91–110.
* E. B. Davies, *The harmonic oscillator in a heat bath*, Comm. Math. Phys. 33 (1973), 171–186.
* P. Exner, *Open Quantum Systems and Feynman Integrals*, D. Reidel (1985), Chapter 2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace LinearPMap

/-! ### 1. Perturbed Feshbach–Schur Expansion ($H_\lambda = H_0 + \lambda V$) -/

section PerturbedFeshbach

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Bounded linear perturbation `H₀ + ((lam : ℂ) • V).toLinearMap.toPMap ⊤` on `H₀.domain`. -/
def perturbedOp (H₀ : ℋ →ₗ.[ℂ] ℋ) (V : ℋ →L[ℂ] ℋ) (lam : ℝ) : ℋ →ₗ.[ℂ] ℋ :=
  H₀ + (((lam : ℂ) • V).toLinearMap.toPMap ⊤)

theorem perturbedOp_def (H₀ : ℋ →ₗ.[ℂ] ℋ) (V : ℋ →L[ℂ] ℋ) (lam : ℝ) :
    perturbedOp H₀ V lam = H₀ + (((lam : ℂ) • V).toLinearMap.toPMap ⊤) := rfl

@[simp, grind =] theorem mem_perturbedOp_domain_iff (H₀ : ℋ →ₗ.[ℂ] ℋ) (V : ℋ →L[ℂ] ℋ) (lam : ℝ)
    (x : ℋ) : x ∈ (perturbedOp H₀ V lam).domain ↔ x ∈ H₀.domain := by
  rw [perturbedOp_def, add_domain, LinearMap.toPMap_domain, inf_top_eq]

theorem perturbedOp_apply (H₀ : ℋ →ₗ.[ℂ] ℋ) (V : ℋ →L[ℂ] ℋ) (lam : ℝ) (Ψ : H₀.domain) :
    perturbedOp H₀ V lam ⟨(Ψ : ℋ), ⟨Ψ.2, trivial⟩⟩ = H₀ Ψ + (lam : ℂ) • V (Ψ : ℋ) := rfl

/-- `perturbedOp H₀ V lam` agrees with `((lam : ℂ) • V).toLinearMap +ᵥ H₀`. -/
theorem perturbedOp_eq_vadd (H₀ : ℋ →ₗ.[ℂ] ℋ) (V : ℋ →L[ℂ] ℋ) (lam : ℝ) :
    perturbedOp H₀ V lam = (((lam : ℂ) • V).toLinearMap) +ᵥ H₀ :=
  add_toPMap_top_eq_vadd H₀ (((lam : ℂ) • V).toLinearMap)

/-- If `‖Ψ‖ = 1` and `⟪Ψ, v⟫_ℂ = 0`, then `Submodule.starProjection (ℂ ∙ Ψ)ᗮ v = v`. -/
theorem starProjection_orthogonal_apply_of_inner_eq_zero {Ψ : ℋ} (hΨ : ‖Ψ‖ = 1) {v : ℋ}
    (hv : ⟪Ψ, v⟫_ℂ = 0) : Submodule.starProjection (ℂ ∙ Ψ)ᗮ v = v := by
  rw [starProjection_orthogonal_span_singleton_of_norm_eq_one hΨ, hv, zero_smul, sub_zero]

/-- If `‖Ψ‖ = 1` and `⟪Ψ, V Ψ⟫_ℂ = 0`, then `Submodule.starProjection (ℂ ∙ Ψ)ᗮ (V Ψ)` has norm
`‖V Ψ‖`. -/
theorem norm_starProjection_orthogonal_apply_of_inner_eq_zero {Ψ : ℋ} (hΨ : ‖Ψ‖ = 1)
    {V : ℋ →L[ℂ] ℋ} (hVΨ : ⟪Ψ, V Ψ⟫_ℂ = 0) :
    ‖Submodule.starProjection (ℂ ∙ Ψ)ᗮ (V Ψ)‖ = ‖V Ψ‖ := by
  rw [starProjection_orthogonal_apply_of_inner_eq_zero hΨ hVΨ]

/-- Subtype-valued counterpart of `norm_starProjection_orthogonal_apply_of_inner_eq_zero`. -/
theorem norm_orthogonalProjectionOnto_apply_of_inner_eq_zero {Ψ : ℋ} (hΨ : ‖Ψ‖ = 1)
    {V : ℋ →L[ℂ] ℋ} (hVΨ : ⟪Ψ, V Ψ⟫_ℂ = 0) :
    ‖(ℂ ∙ Ψ)ᗮ.orthogonalProjectionOnto (V Ψ)‖ = ‖V Ψ‖ :=
  norm_starProjection_orthogonal_apply_of_inner_eq_zero hΨ hVΨ

private theorem norm_orthogonalProjectionOnto_le (U : Submodule ℂ ℋ) [U.HasOrthogonalProjection]
    (x : ℋ) : ‖U.orthogonalProjectionOnto x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Submodule.norm_sq_eq_add_norm_sq_projection x U]
  change ‖U.starProjection x‖ ^ 2 ≤ ‖U.starProjection x‖ ^ 2 + ‖Uᗮ.starProjection x‖ ^ 2
  linarith [sq_nonneg ‖Uᗮ.starProjection x‖]

/-- Extracted reduced self-energy `σ(λ, z) = Σ_{P_⊥(V Ψ), (H_λ)_⊥}(z)` for `H_λ = H₀ + λ V`. -/
def reducedSelfEnergy (H₀ : ℋ →ₗ.[ℂ] ℋ) (Ψ : H₀.domain) (V : ℋ →L[ℂ] ℋ) (lam : ℝ) (z : ℂ) : ℂ :=
  friedrichsSelfEnergy ((ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (V (Ψ : ℋ)))
    ((perturbedOp H₀ V lam).orthogonalCompression ⟨(Ψ : ℋ), ⟨Ψ.2, trivial⟩⟩) z

theorem reducedSelfEnergy_def (H₀ : ℋ →ₗ.[ℂ] ℋ) (Ψ : H₀.domain) (V : ℋ →L[ℂ] ℋ) (lam : ℝ)
    (z : ℂ) :
    reducedSelfEnergy H₀ Ψ V lam z =
      friedrichsSelfEnergy ((ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (V (Ψ : ℋ)))
        ((perturbedOp H₀ V lam).orthogonalCompression ⟨(Ψ : ℋ), ⟨Ψ.2, trivial⟩⟩) z := rfl

@[simp, grind =] theorem orthogonalCompression_perturbedOp_zero (H₀ : ℋ →ₗ.[ℂ] ℋ) (Ψ : H₀.domain)
    (V : ℋ →L[ℂ] ℋ) :
    (perturbedOp H₀ V 0).orthogonalCompression ⟨(Ψ : ℋ), ⟨Ψ.2, trivial⟩⟩ =
      H₀.orthogonalCompression Ψ := by
  refine LinearPMap.ext (by ext φ; simp) fun φ hφ hφ' ↦ ?_
  change (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto
      (H₀ ⟨(φ : ℋ), hφ.1⟩ + ((0 : ℝ) : ℂ) • V (φ : ℋ)) =
    (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H₀ ⟨(φ : ℋ), hφ'⟩); simp

@[simp, grind =] theorem reducedSelfEnergy_zero (H₀ : ℋ →ₗ.[ℂ] ℋ) (Ψ : H₀.domain) (V : ℋ →L[ℂ] ℋ)
    (z : ℂ) :
    reducedSelfEnergy H₀ Ψ V 0 z =
      friedrichsSelfEnergy ((ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (V (Ψ : ℋ)))
        (H₀.orthogonalCompression Ψ) z := by
  rw [reducedSelfEnergy_def, orthogonalCompression_perturbedOp_zero]

section Complete

variable [CompleteSpace ℋ]

/-- For self-adjoint `H₀`, bounded self-adjoint `V`, and `lam : ℝ`, `perturbedOp H₀ V lam` is
self-adjoint. -/
theorem isSelfAdjoint_perturbedOp {H₀ : ℋ →ₗ.[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀) {V : ℋ →L[ℂ] ℋ}
    (hV : IsSelfAdjoint V) (lam : ℝ) : IsSelfAdjoint (perturbedOp H₀ V lam) := by
  have hlamV : IsSelfAdjoint ((lam : ℂ) • V) := by rw [IsSelfAdjoint, star_smul, hV.star_eq]; simp
  rw [perturbedOp_eq_vadd]; exact isSelfAdjoint_perturb_bounded hH₀ hlamV

/-- **Perturbed Feshbach–Schur resolvent expansion.** If `H₀` is self-adjoint, `Ψ : H₀.domain` has
`‖(Ψ : ℋ)‖ = 1` and `H₀ Ψ = (E₀ : ℂ) • (Ψ : ℋ)`, and `V : ℋ →L[ℂ] ℋ` is self-adjoint with
`⟪(Ψ : ℋ), V (Ψ : ℋ)⟫_ℂ = 0`, then for every `lam : ℝ` and nonreal `z : ℂ`,
`⟪Ψ, -((perturbedOp H₀ V lam).resolvent z Ψ)⟫_ℂ` equals
`((E₀ : ℂ) + ((lam ^ 2 : ℝ) : ℂ) * reducedSelfEnergy H₀ Ψ V lam z - z)⁻¹`. -/
theorem inner_neg_resolvent_perturbedOp {H₀ : ℋ →ₗ.[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (Ψ : H₀.domain) (hΨ : ‖(Ψ : ℋ)‖ = 1) {E₀ : ℝ} (hE₀ : H₀ Ψ = (E₀ : ℂ) • (Ψ : ℋ))
    {V : ℋ →L[ℂ] ℋ} (hV : IsSelfAdjoint V) (hVΨ : ⟪(Ψ : ℋ), V (Ψ : ℋ)⟫_ℂ = 0)
    (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ⟪(Ψ : ℋ), -((perturbedOp H₀ V lam).resolvent z (Ψ : ℋ))⟫_ℂ =
      ((E₀ : ℂ) + ((lam ^ 2 : ℝ) : ℂ) * reducedSelfEnergy H₀ Ψ V lam z - z)⁻¹ := by
  let Ψ_lam : (perturbedOp H₀ V lam).domain := ⟨(Ψ : ℋ), ⟨Ψ.2, trivial⟩⟩
  have happ : perturbedOp H₀ V lam Ψ_lam = (E₀ : ℂ) • (Ψ : ℋ) + (lam : ℂ) • V (Ψ : ℋ) := by
    change H₀ Ψ + (lam : ℂ) • V (Ψ : ℋ) = _; rw [hE₀]
  have hdiag : ⟪(Ψ : ℋ), perturbedOp H₀ V lam Ψ_lam⟫_ℂ = (E₀ : ℂ) := by
    rw [happ, inner_add_right, inner_smul_right, inner_smul_right, hVΨ,
      inner_self_eq_norm_sq_to_K, hΨ]; simp
  have hproj0 : (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (Ψ : ℋ) = 0 := by
    apply Subtype.ext; change Submodule.starProjection (ℂ ∙ (Ψ : ℋ))ᗮ (Ψ : ℋ) = 0
    rw [starProjection_orthogonal_span_singleton_of_norm_eq_one hΨ, inner_self_eq_norm_sq_to_K,
      hΨ]; simp
  have hoff : (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (perturbedOp H₀ V lam Ψ_lam) =
      (lam : ℂ) • (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (V (Ψ : ℋ)) := by
    rw [happ, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, hproj0, smul_zero, zero_add]
  have hmain := inner_neg_resolvent_eq_inv_orthogonalCompression
    (isSelfAdjoint_perturbedOp hH₀ hV lam) Ψ_lam hΨ hz
  change ⟪(Ψ : ℋ), -((perturbedOp H₀ V lam).resolvent z (Ψ : ℋ))⟫_ℂ = _ at hmain
  rw [hmain, hdiag, hoff, friedrichsSelfEnergy_real_smul_left, ← reducedSelfEnergy_def]

/-- **Quantitative second-resolvent bound on the reduced self-energy.** For self-adjoint `H₀`,
unit `Ψ : H₀.domain`, bounded self-adjoint `V`, any `lam : ℝ`, and nonreal `z : ℂ`, the difference
`reducedSelfEnergy H₀ Ψ V lam z - reducedSelfEnergy H₀ Ψ V 0 z` has norm bounded by
`|lam| * ‖V‖ * ‖V Ψ‖ ^ 2 / |z.im| ^ 2`. -/
theorem norm_reducedSelfEnergy_sub_le {H₀ : ℋ →ₗ.[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (Ψ : H₀.domain) (hΨ : ‖(Ψ : ℋ)‖ = 1) {V : ℋ →L[ℂ] ℋ} (hV : IsSelfAdjoint V)
    (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖reducedSelfEnergy H₀ Ψ V lam z - reducedSelfEnergy H₀ Ψ V 0 z‖ ≤
      |lam| * ‖V‖ * ‖V (Ψ : ℋ)‖ ^ 2 / |z.im| ^ 2 := by
  let K_lam := (perturbedOp H₀ V lam).orthogonalCompression ⟨(Ψ : ℋ), ⟨Ψ.2, trivial⟩⟩
  let K_0 := (perturbedOp H₀ V 0).orthogonalCompression ⟨(Ψ : ℋ), ⟨Ψ.2, trivial⟩⟩
  let h_V : (ℂ ∙ (Ψ : ℋ))ᗮ := (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (V (Ψ : ℋ))
  let V_perp : (ℂ ∙ (Ψ : ℋ))ᗮ →L[ℂ] (ℂ ∙ (Ψ : ℋ))ᗮ :=
    (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto.comp (V.comp (ℂ ∙ (Ψ : ℋ))ᗮ.subtypeL)
  have hK_lam : IsSelfAdjoint K_lam :=
    isSelfAdjoint_orthogonalCompression (isSelfAdjoint_perturbedOp hH₀ hV lam) _ hΨ
  have hK_0 : IsSelfAdjoint K_0 :=
    isSelfAdjoint_orthogonalCompression (isSelfAdjoint_perturbedOp hH₀ hV 0) _ hΨ
  have hz_lam := hK_lam.mem_resolventSet_of_im_ne_zero hz
  have hz_0 := hK_0.mem_resolventSet_of_im_ne_zero hz
  set w : (ℂ ∙ (Ψ : ℋ))ᗮ := K_lam.resolvent z h_V
  have hw_lam : w ∈ K_lam.domain := resolvent_mem_domain hz_lam h_V
  have hw_0 : w ∈ K_0.domain := hw_lam
  have hK_rel : K_lam ⟨w, hw_lam⟩ = K_0 ⟨w, hw_0⟩ + (lam : ℂ) • V_perp w := by
    change (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto
        (H₀ ⟨(w : ℋ), hw_lam.1⟩ + (lam : ℂ) • V (w : ℋ)) =
      (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (H₀ ⟨(w : ℋ), hw_0.1⟩ + ((0 : ℝ) : ℂ) • V (w : ℋ)) +
        (lam : ℂ) • (ℂ ∙ (Ψ : ℋ))ᗮ.orthogonalProjectionOnto (V (w : ℋ))
    simp [_root_.map_add]
  have h2nd : w - K_0.resolvent z h_V = (lam : ℂ) • K_0.resolvent z (V_perp w) := by
    have hinv := smul_sub_apply_resolvent hz_lam h_V
    change z • w - K_lam ⟨w, hw_lam⟩ = h_V at hinv
    have happ := congrArg (K_0.resolvent z)
      (show z • w - K_0 ⟨w, hw_0⟩ = h_V + (lam : ℂ) • V_perp w by rw [← hinv, hK_rel]; abel)
    rw [resolvent_smul_sub_apply hz_0 ⟨w, hw_0⟩, _root_.map_add, _root_.map_smul] at happ
    exact sub_eq_of_eq_add' happ
  have hdiff : reducedSelfEnergy H₀ Ψ V lam z - reducedSelfEnergy H₀ Ψ V 0 z =
      (lam : ℂ) * ⟪h_V, K_0.resolvent z (V_perp w)⟫_ℂ := by
    change ⟪h_V, w⟫_ℂ - ⟪h_V, K_0.resolvent z h_V⟫_ℂ = _
    rw [← inner_sub_right, h2nd, inner_smul_right]
  have hVp_le : ‖V_perp w‖ ≤ ‖V‖ * ‖w‖ :=
    (norm_orthogonalProjectionOnto_le _ (V (w : ℋ))).trans (V.le_opNorm (w : ℋ))
  have hhV_le : ‖h_V‖ ≤ ‖V (Ψ : ℋ)‖ := norm_orthogonalProjectionOnto_le _ (V (Ψ : ℋ))
  have hw_le : ‖w‖ ≤ |z.im|⁻¹ * ‖h_V‖ :=
    (K_lam.resolvent z).le_opNorm h_V |>.trans
      (mul_le_mul_of_nonneg_right (hK_lam.norm_resolvent_le hz) (norm_nonneg _))
  have hR0_le : ‖K_0.resolvent z (V_perp w)‖ ≤ |z.im|⁻¹ * (‖V‖ * (|z.im|⁻¹ * ‖h_V‖)) :=
    ((K_0.resolvent z).le_opNorm _).trans <|
      (mul_le_mul (hK_0.norm_resolvent_le hz) hVp_le (norm_nonneg _) (by positivity)).trans <|
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_le (norm_nonneg V)) (by positivity)
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |lam| * ‖⟪h_V, K_0.resolvent z (V_perp w)⟫_ℂ‖
      ≤ |lam| * (‖h_V‖ * ‖K_0.resolvent z (V_perp w)‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |lam| * (‖h_V‖ * (|z.im|⁻¹ * (‖V‖ * (|z.im|⁻¹ * ‖h_V‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR0_le (norm_nonneg _))
            (abs_nonneg _)
    _ = |lam| * ‖V‖ * ‖h_V‖ ^ 2 / |z.im| ^ 2 := by ring
    _ ≤ |lam| * ‖V‖ * ‖V (Ψ : ℋ)‖ ^ 2 / |z.im| ^ 2 := by gcongr

/-- As `lam → 0`, `reducedSelfEnergy H₀ Ψ V lam z - reducedSelfEnergy H₀ Ψ V 0 z = O(lam)`. -/
theorem isBigO_reducedSelfEnergy_sub {H₀ : ℋ →ₗ.[ℂ] ℋ} (hH₀ : IsSelfAdjoint H₀)
    (Ψ : H₀.domain) (hΨ : ‖(Ψ : ℋ)‖ = 1) {V : ℋ →L[ℂ] ℋ} (hV : IsSelfAdjoint V)
    {z : ℂ} (hz : z.im ≠ 0) :
    (fun lam : ℝ ↦ reducedSelfEnergy H₀ Ψ V lam z - reducedSelfEnergy H₀ Ψ V 0 z) =O[𝓝 0] id := by
  refine Asymptotics.IsBigO.of_bound (‖V‖ * ‖V (Ψ : ℋ)‖ ^ 2 / |z.im| ^ 2)
    (Eventually.of_forall fun lam ↦ ?_)
  simpa only [id_eq, Real.norm_eq_abs,
    show ‖V‖ * ‖V (Ψ : ℋ)‖ ^ 2 / |z.im| ^ 2 * |lam| =
      |lam| * ‖V‖ * ‖V (Ψ : ℋ)‖ ^ 2 / |z.im| ^ 2 by ring] using
    norm_reducedSelfEnergy_sub_le hH₀ Ψ hΨ hV lam hz

/-- Pure off-diagonal specialization on `friedrichsBlockOp E₀ ((lam : ℂ) • h) K₀`: the vacuum
negated-resolvent matrix element has exact quadratic coupling self-energy `lam^2 * Σ_{h, K₀}(z)`. -/
theorem inner_vacuum_neg_resolvent_friedrichsBlockOp_smul {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] {K₀ : 𝒦 →ₗ.[ℂ] 𝒦} (hK₀ : IsSelfAdjoint K₀)
    (E₀ : ℝ) (h : 𝒦) (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ⟪WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦)),
      -((friedrichsBlockOp E₀ ((lam : ℂ) • h) K₀).resolvent z
        (WithLp.toLp 2 ((1 : ℂ), (0 : 𝒦))))⟫_ℂ =
      ((E₀ : ℂ) + ((lam ^ 2 : ℝ) : ℂ) * friedrichsSelfEnergy h K₀ z - z)⁻¹ := by
  rw [inner_vacuum_neg_resolvent_friedrichsBlockOp_of_im_ne_zero hK₀ E₀ _ hz,
    friedrichsSelfEnergy_real_smul_left]

end Complete

end PerturbedFeshbach

/-! ### 2. Concrete $L^2(\mu, \mathbb{C})$ and $\ell^2(\iota, \mathbb{C})$ Self-Energy Formulas -/

section ConcreteModels

/-- Off the real axis, the `L²(μ, ℂ)` self-energy integrand `‖h x‖ ^ 2 / (z - ω x)` is
`μ`-integrable for every `AEMeasurable ω μ` and `h : Lp ℂ 2 μ`. -/
theorem integrable_friedrichsSelfEnergy_l2MultOp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ω : α → ℝ} (hω : AEMeasurable ω μ) (h : Lp ℂ 2 μ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x ↦ ((‖h x‖ ^ 2 : ℝ) : ℂ) / (z - (ω x : ℂ))) μ := by
  have hnorm_sq : Integrable (fun x ↦ ‖h x‖ ^ 2) μ := (Lp.memLp h).integrable_norm_pow two_ne_zero
  have hnum : AEStronglyMeasurable (fun x ↦ ((‖h x‖ ^ 2 : ℝ) : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable h).norm.pow 2)
  have hden : AEStronglyMeasurable (fun x ↦ (z - (ω x : ℂ))⁻¹) μ :=
    (aemeasurable_const.sub (Complex.continuous_ofReal.measurable.comp_aemeasurable
      hω)).inv.aestronglyMeasurable
  refine (hnorm_sq.const_mul |z.im|⁻¹).mono'
    ((hnum.mul hden).congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (abs_pos.mpr hz) (by simpa using Complex.abs_im_le_norm (z - (ω x : ℂ))))
    (sq_nonneg _)

/-- **Concrete $L^2(\mu, \mathbb{C})$ self-energy formula.** For `AEMeasurable ω μ`, `h : Lp ℂ 2 μ`,
and `z.im ≠ 0`, `friedrichsSelfEnergy h (l2MultOp μ (fun x ↦ (ω x : ℂ))) z` equals
`∫ x, ((‖h x‖ ^ 2 : ℝ) : ℂ) / (z - (ω x : ℂ)) ∂μ`. -/
theorem friedrichsSelfEnergy_l2MultOp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ω : α → ℝ} (hω : AEMeasurable ω μ) (h : Lp ℂ 2 μ) {z : ℂ} (hz : z.im ≠ 0) :
    friedrichsSelfEnergy h (MeasureTheory.l2MultOp μ (fun x ↦ (ω x : ℂ))) z =
      ∫ x, ((‖h x‖ ^ 2 : ℝ) : ℂ) / (z - (ω x : ℂ)) ∂μ := by
  have hωc : AEMeasurable (fun x ↦ (ω x : ℂ)) μ :=
    Complex.continuous_ofReal.measurable.comp_aemeasurable hω
  have hreal : ∀ᵐ x ∂μ, ((ω x : ℂ)).im = 0 := Eventually.of_forall fun _ ↦ Complex.ofReal_im _
  rw [friedrichsSelfEnergy_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.l2MultOp_resolvent_apply_ae hωc hreal hz h] with x hx
  rw [hx, RCLike.inner_apply]
  have hsq : starRingEnd ℂ (h x) * h x = ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [show (z - (ω x : ℂ))⁻¹ * h x * starRingEnd ℂ (h x) =
    (starRingEnd ℂ (h x) * h x) / (z - (ω x : ℂ)) by rw [div_eq_mul_inv]; ring, hsq]

/-- Real-valued `L²(μ)` coupling specialization of `friedrichsSelfEnergy_l2MultOp`. -/
theorem friedrichsSelfEnergy_l2MultOp_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ω : α → ℝ} (hω : AEMeasurable ω μ) {h_real : α → ℝ}
    (hh : MemLp (fun x ↦ (h_real x : ℂ)) 2 μ) {z : ℂ} (hz : z.im ≠ 0) :
    friedrichsSelfEnergy (hh.toLp (fun x ↦ (h_real x : ℂ)))
        (MeasureTheory.l2MultOp μ (fun x ↦ (ω x : ℂ))) z =
      ∫ x, ((h_real x ^ 2 : ℝ) : ℂ) / (z - (ω x : ℂ)) ∂μ := by
  rw [friedrichsSelfEnergy_l2MultOp hω _ hz]
  refine integral_congr_ae (hh.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Off the real axis, the discrete `ℓ²(ι, ℂ)` self-energy series `‖h i‖ ^ 2 / (z - ω i)` is
summable over any index type `ι`. -/
theorem summable_friedrichsSelfEnergy_lpDiagonalOp {ι : Type*} (ω : ι → ℝ)
    (h : lp (fun _ : ι ↦ ℂ) 2) {z : ℂ} (hz : z.im ≠ 0) :
    Summable fun i : ι ↦ ((‖h i‖ ^ 2 : ℝ) : ℂ) / (z - (ω i : ℂ)) := by
  have hℓp : Summable fun i : ι ↦ ‖h i‖ ^ 2 := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp h)
  refine Summable.of_norm_bounded (hℓp.mul_left |z.im|⁻¹) fun i ↦ ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (abs_pos.mpr hz) (by simpa using Complex.abs_im_le_norm (z - (ω i : ℂ))))
    (sq_nonneg _)

/-- **Concrete $\ell^2(\iota, \mathbb{C})$ diagonal self-energy formula.** Over an arbitrary index
type `ι`, for `ω : ι → ℝ`, `h : lp (fun _ : ι ↦ ℂ) 2`, and `z.im ≠ 0`,
`friedrichsSelfEnergy h (lpDiagonalOp (fun i ↦ (ω i : ℂ))) z` equals
`∑' i, ((‖h i‖ ^ 2 : ℝ) : ℂ) / (z - (ω i : ℂ))`. -/
theorem friedrichsSelfEnergy_lpDiagonalOp {ι : Type*} (ω : ι → ℝ)
    (h : lp (fun _ : ι ↦ ℂ) 2) {z : ℂ} (hz : z.im ≠ 0) :
    friedrichsSelfEnergy h (MeasureTheory.lpDiagonalOp (fun i ↦ (ω i : ℂ))) z =
      ∑' i : ι, ((‖h i‖ ^ 2 : ℝ) : ℂ) / (z - (ω i : ℂ)) := by
  have hreal : ∀ i : ι, ((ω i : ℂ)).im = 0 := fun _ ↦ Complex.ofReal_im _
  rw [friedrichsSelfEnergy_def, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [MeasureTheory.lpDiagonalOp_resolvent_apply hreal hz h i, RCLike.inner_apply]
  have hsq : starRingEnd ℂ (h i) * h i = ((‖h i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [show (z - (ω i : ℂ))⁻¹ * h i * starRingEnd ℂ (h i) =
    (starRingEnd ℂ (h i) * h i) / (z - (ω i : ℂ)) by rw [div_eq_mul_inv]; ring, hsq]

end ConcreteModels

/-! ### 3. Davies' Weak Coupling Limit for Friedrichs Hamiltonians -/

section WeakCoupling

open TauCeti.ProjValMeasure (pvmUnitaryGroup isUnitary_pvmUnitaryGroup resolventSymbol expISymbol)
open TauCeti.Semigroups (StronglyContinuousGroup)

variable {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]

/-- The Friedrichs reservoir correlation function
`g(s) = exp(i E₀ s) * ⟪h, pvmUnitaryGroup (K₀.realSpectralPVM hK₀) (-s) h⟫_ℂ`. -/
def friedrichsCorrelation (E₀ : ℝ) (h : 𝒦) (K₀ : 𝒦 →ₗ.[ℂ] 𝒦) (hK₀ : IsSelfAdjoint K₀) (s : ℝ) :
    ℂ :=
  Complex.exp (Complex.I * (E₀ : ℂ) * (s : ℂ)) *
    ⟪h, pvmUnitaryGroup (K₀.realSpectralPVM hK₀) (-s) h⟫_ℂ

theorem friedrichsCorrelation_def (E₀ : ℝ) (h : 𝒦) (K₀ : 𝒦 →ₗ.[ℂ] 𝒦) (hK₀ : IsSelfAdjoint K₀)
    (s : ℝ) :
    friedrichsCorrelation E₀ h K₀ hK₀ s =
      Complex.exp (Complex.I * (E₀ : ℂ) * (s : ℂ)) *
        ⟪h, pvmUnitaryGroup (K₀.realSpectralPVM hK₀) (-s) h⟫_ℂ := rfl

@[simp, grind =] theorem friedrichsCorrelation_zero (E₀ : ℝ) (h : 𝒦) (K₀ : 𝒦 →ₗ.[ℂ] 𝒦)
    (hK₀ : IsSelfAdjoint K₀) : friedrichsCorrelation E₀ h K₀ hK₀ 0 = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
  simp [friedrichsCorrelation_def, inner_self_eq_norm_sq_to_K]

/-- `friedrichsCorrelation E₀ h K₀ hK₀` is continuous on `ℝ`. -/
theorem continuous_friedrichsCorrelation (E₀ : ℝ) (h : 𝒦) (K₀ : 𝒦 →ₗ.[ℂ] 𝒦)
    (hK₀ : IsSelfAdjoint K₀) : Continuous (friedrichsCorrelation E₀ h K₀ hK₀) :=
  (Complex.continuous_exp.comp
    ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).mul
    (continuous_const.inner (((pvmUnitaryGroup (K₀.realSpectralPVM hK₀)).continuous_orbit h).comp
      continuous_neg))

/-- Uniform norm bound `‖friedrichsCorrelation E₀ h K₀ hK₀ s‖ ≤ ‖h‖ ^ 2`. -/
theorem norm_friedrichsCorrelation_le (E₀ : ℝ) (h : 𝒦) (K₀ : 𝒦 →ₗ.[ℂ] 𝒦)
    (hK₀ : IsSelfAdjoint K₀) (s : ℝ) : ‖friedrichsCorrelation E₀ h K₀ hK₀ s‖ ≤ ‖h‖ ^ 2 := by
  rw [friedrichsCorrelation_def, norm_mul, Complex.norm_exp,
    show (Complex.I * (E₀ : ℂ) * (s : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  exact (norm_inner_le_norm _ _).trans_eq
    (by rw [(isUnitary_pvmUnitaryGroup (K₀.realSpectralPVM hK₀)).norm_map, sq])

/-- The Friedrichs complex resonance level shift
`Σ⁺(E₀) = -i * ∫ s in Set.Ici 0, friedrichsCorrelation E₀ h K₀ hK₀ s`. -/
def friedrichsResonanceShift (E₀ : ℝ) (h : 𝒦) (K₀ : 𝒦 →ₗ.[ℂ] 𝒦) (hK₀ : IsSelfAdjoint K₀) : ℂ :=
  -Complex.I * ∫ s in Set.Ici (0 : ℝ), friedrichsCorrelation E₀ h K₀ hK₀ s

theorem friedrichsResonanceShift_def (E₀ : ℝ) (h : 𝒦) (K₀ : 𝒦 →ₗ.[ℂ] 𝒦)
    (hK₀ : IsSelfAdjoint K₀) :
    friedrichsResonanceShift E₀ h K₀ hK₀ =
      -Complex.I * ∫ s in Set.Ici (0 : ℝ), friedrichsCorrelation E₀ h K₀ hK₀ s := rfl

/-- **Laplace integral representation of the Friedrichs self-energy.** For every `ε > 0`,
`friedrichsSelfEnergy h K₀ (E₀ + i ε)` equals
`-i * ∫ s in Set.Ici 0, exp(-ε s) • friedrichsCorrelation E₀ h K₀ hK₀ s`. -/
theorem friedrichsSelfEnergy_add_I_mul_eq_integral (E₀ : ℝ) (h : 𝒦) {K₀ : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK₀ : IsSelfAdjoint K₀) {ε : ℝ} (hε : 0 < ε) :
    friedrichsSelfEnergy h K₀ ((E₀ : ℂ) + Complex.I * (ε : ℂ)) =
      -Complex.I * ∫ s in Set.Ici (0 : ℝ),
        Real.exp (-ε * s) • friedrichsCorrelation E₀ h K₀ hK₀ s := by
  set P := K₀.realSpectralPVM hK₀; set μ := P.diag h; set ν := volume.restrict (Set.Ici (0 : ℝ))
  have hz : ((E₀ : ℂ) + Complex.I * (ε : ℂ)).im ≠ 0 := by simp [hε.ne']
  have hSigma : friedrichsSelfEnergy h K₀ ((E₀ : ℂ) + Complex.I * (ε : ℂ)) =
      ∫ ω : ℝ, (((E₀ : ℂ) + Complex.I * (ε : ℂ)) - (ω : ℂ))⁻¹ ∂μ := by
    rw [friedrichsSelfEnergy_def, resolvent_eq_integral_realSpectralPVM hK₀ hz,
      ← P.integral_polarizedComplexMeasure_eq_inner_integral,
      P.integral_polarizedComplexMeasure_self]
    simp_rw [TauCeti.ProjValMeasure.resolventSymbol_apply]; rfl
  have hg_spec (s : ℝ) : friedrichsCorrelation E₀ h K₀ hK₀ s =
      ∫ ω : ℝ, Complex.exp (Complex.I * ((E₀ - ω : ℝ) : ℂ) * (s : ℂ)) ∂μ := by
    rw [friedrichsCorrelation_def, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply,
      ← P.integral_polarizedComplexMeasure_eq_inner_integral,
      P.integral_polarizedComplexMeasure_self, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [TauCeti.ProjValMeasure.expISymbol_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  let F : ℝ → ℝ → ℂ := fun s ω ↦
    Real.exp (-ε * s) • Complex.exp (Complex.I * ((E₀ - ω : ℝ) : ℂ) * (s : ℂ))
  have hF_int : Integrable (Function.uncurry F) (ν.prod μ) := by
    have hexp : Integrable (fun s : ℝ ↦ Real.exp (-ε * s)) ν :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).congr_set_ae Ioi_ae_eq_Ici.symm
    have hcont : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
    refine (hexp.mul_prod (integrable_const (1 : ℝ))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, F, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp, show (Complex.I * ((E₀ - p.2 : ℝ) : ℂ) * (p.1 : ℂ)).re = 0 by simp,
      Real.exp_zero, mul_one, le_refl]
  have hlaplace (ω : ℝ) :
      -Complex.I * ∫ s : ℝ, F s ω ∂ν = (((E₀ : ℂ) + Complex.I * (ε : ℂ)) - (ω : ℂ))⁻¹ := by
    set a : ℂ := -(ε : ℂ) + Complex.I * ((E₀ - ω : ℝ) : ℂ)
    have ha_re : a.re < 0 := by simp [a, hε]
    have ha_ne : a ≠ 0 := fun h0 ↦ ha_re.ne (by simp [h0])
    have hF_eq : (fun s : ℝ ↦ F s ω) = fun s : ℝ ↦ Complex.exp (a * (s : ℂ)) := funext fun s ↦ by
      simp only [F, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [a]; push_cast; ring
    rw [show ∫ s : ℝ, F s ω ∂ν = ∫ s : ℝ in Set.Ioi 0, F s ω from integral_Ici_eq_integral_Ioi,
      hF_eq, integral_exp_mul_complex_Ioi ha_re 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [show ((E₀ : ℂ) + Complex.I * (ε : ℂ)) - (ω : ℂ) = -Complex.I * a by
      simp only [a]; push_cast; linear_combination ((E₀ : ℂ) - (ω : ℂ)) * Complex.I_sq]
    field_simp [ha_ne]; linear_combination -Complex.I_sq
  rw [hSigma, integral_congr_ae (Eventually.of_forall fun ω ↦ (hlaplace ω).symm),
    integral_const_mul, ← integral_integral_swap hF_int]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [hg_spec s, ← integral_smul]

/-- **Upper-half-plane boundary limit of the Friedrichs self-energy.** When
`friedrichsCorrelation E₀ h K₀ hK₀` is integrable on `Set.Ici 0`, `Σ(E₀ + i ε)` converges as
`ε → 0⁺` to `friedrichsResonanceShift E₀ h K₀ hK₀`. -/
theorem tendsto_friedrichsSelfEnergy_Ioi {E₀ : ℝ} {h : 𝒦} {K₀ : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK₀ : IsSelfAdjoint K₀)
    (hg : IntegrableOn (friedrichsCorrelation E₀ h K₀ hK₀) (Set.Ici 0) volume) :
    Tendsto (fun ε : ℝ ↦ friedrichsSelfEnergy h K₀ ((E₀ : ℂ) + Complex.I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (friedrichsResonanceShift E₀ h K₀ hK₀)) := by
  have hint : Tendsto
      (fun ε : ℝ ↦ ∫ s in Set.Ici (0 : ℝ),
        Real.exp (-ε * s) • friedrichsCorrelation E₀ h K₀ hK₀ s)
      (𝓝[>] 0) (𝓝 (∫ s in Set.Ici (0 : ℝ), friedrichsCorrelation E₀ h K₀ hK₀ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ ‖friedrichsCorrelation E₀ h K₀ hK₀ s‖) ?_ ?_ hg.norm ?_
    · exact Eventually.of_forall fun _ ↦
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          (μ := volume.restrict (Set.Ici 0))).smul hg.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s _
      have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * s)) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ Real.exp (-ε * s)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa only [one_smul] using
        hexp.smul (tendsto_const_nhds (x := friedrichsCorrelation E₀ h K₀ hK₀ s))
  refine (hint.const_mul (-Complex.I)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (friedrichsSelfEnergy_add_I_mul_eq_integral E₀ h hK₀ hε).symm

/-- When `friedrichsCorrelation E₀ h K₀ hK₀` is integrable on `Set.Ici 0`, the complex resonance
shift has nonpositive imaginary part (`Im Σ⁺(E₀) ≤ 0`). -/
theorem im_friedrichsResonanceShift_nonpos {E₀ : ℝ} {h : 𝒦} {K₀ : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK₀ : IsSelfAdjoint K₀)
    (hg : IntegrableOn (friedrichsCorrelation E₀ h K₀ hK₀) (Set.Ici 0) volume) :
    (friedrichsResonanceShift E₀ h K₀ hK₀).im ≤ 0 := by
  refine le_of_tendsto ((Complex.continuous_im.tendsto _).comp
    (tendsto_friedrichsSelfEnergy_Ioi hK₀ hg)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact im_friedrichsSelfEnergy_nonpos_of_im_pos hK₀ h (by simpa using hε)

private theorem pvmUnitaryGroup_mem_domain_and_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : A.domain) (τ : ℝ) :
    ∃ hmem : pvmUnitaryGroup (A.realSpectralPVM hA) (-τ) (x : H) ∈ A.domain,
      HasDerivAt (fun s : ℝ ↦ pvmUnitaryGroup (A.realSpectralPVM hA) (-s) (x : H))
        ((-Complex.I) • A ⟨pvmUnitaryGroup (A.realSpectralPVM hA) (-τ) (x : H), hmem⟩) τ ∧
      HasDerivAt (fun s : ℝ ↦ pvmUnitaryGroup (A.realSpectralPVM hA) s (x : H))
        (Complex.I • pvmUnitaryGroup (A.realSpectralPVM hA) τ (A x)) τ := by
  set U := pvmUnitaryGroup (A.realSpectralPVM hA)
  have hU : U.IsUnitary := isUnitary_pvmUnitaryGroup _
  have hc := complexGenerator_pvmUnitaryGroup_realSpectralPVM hA
  have hdom_eq : (U.complexGenerator hU).domain = A.domain := by rw [hc, LinearPMap.smul_domain]
  have hxU : (x : H) ∈ U.domain := by
    rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hdom_eq]; exact x.2
  have hgen_val (y : H) (hyU : y ∈ U.domain) (hyA : y ∈ A.domain) :
      U.generator ⟨y, by rw [U.generator_domain]; exact hyU⟩ = Complex.I • A ⟨y, hyA⟩ := by
    have hyC : y ∈ (U.complexGenerator hU).domain := by
      rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]; exact hyU
    exact (U.complexGenerator_apply hU ⟨y, hyC⟩).symm.trans
      (by simpa only [LinearPMap.smul_apply] using LinearPMap.congr_fun hc hyC hyA)
  have hmemU : U (-τ) (x : H) ∈ U.domain := U.map_mem_domain ⟨(x : H), hxU⟩ (-τ)
  have hmemC : U (-τ) (x : H) ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]; exact hmemU
  have hmemA : U (-τ) (x : H) ∈ A.domain :=
    (Set.ext_iff.mp (congrArg SetLike.coe hdom_eq) _).mp hmemC
  have hd_pos := U.hasDerivAt ⟨(x : H), hxU⟩ τ
  rw [hgen_val (x : H) hxU x.2, hU.map_smul] at hd_pos
  have hd_neg := ((U.hasDerivAt ⟨(x : H), hxU⟩ (-τ)).scomp τ
    (hasDerivAt_neg τ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcomm := U.generator_map ⟨(x : H), hxU⟩ (-τ)
  rw [hgen_val (U (-τ) (x : H)) hmemU hmemA, hgen_val (x : H) hxU x.2] at hcomm
  refine ⟨hmemA, hd_neg.congr_deriv ?_, hd_pos⟩
  rw [neg_one_smul, hgen_val (x : H) hxU x.2, ← hcomm, ← _root_.neg_smul]

private theorem hasDerivAt_pvmUnitaryGroup_apply_curve {K₀ : 𝒦 →ₗ.[ℂ] 𝒦} (hK₀ : IsSelfAdjoint K₀)
    {φ : ℝ → 𝒦} {φ' : 𝒦} {τ : ℝ} (hdom : φ τ ∈ K₀.domain) (hd : HasDerivAt φ φ' τ) :
    HasDerivAt (fun s : ℝ ↦ pvmUnitaryGroup (K₀.realSpectralPVM hK₀) s (φ s))
      (pvmUnitaryGroup (K₀.realSpectralPVM hK₀) τ φ' +
        Complex.I • pvmUnitaryGroup (K₀.realSpectralPVM hK₀) τ (K₀ ⟨φ τ, hdom⟩)) τ := by
  set U₀ := pvmUnitaryGroup (K₀.realSpectralPVM hK₀)
  obtain ⟨_, _, hdU⟩ := pvmUnitaryGroup_mem_domain_and_hasDerivAt hK₀ ⟨φ τ, hdom⟩ τ
  change HasDerivAt (fun s : ℝ ↦ U₀ s (φ τ)) (Complex.I • U₀ τ (K₀ ⟨φ τ, hdom⟩)) τ at hdU
  rw [hasDerivAt_iff_tendsto_slope] at hd hdU ⊢
  have h1 : Tendsto (fun s : ℝ ↦ U₀ s (slope φ τ s)) (𝓝[≠] τ) (𝓝 (U₀ τ φ')) :=
    U₀.tendsto_apply nhdsWithin_le_nhds hd
  refine (h1.add hdU).congr fun s ↦ ?_
  simp only [slope_def_module]
  rw [(U₀ s).map_smul, (U₀ s).map_sub, ← smul_add, sub_add_sub_cancel (U₀ s (φ s))]

/-- Exact Volterra integro-differential equation for the interaction-picture survival amplitude
`a_λ(τ) = exp(i E₀ τ) * ⟪Ψ₀, U_λ(-τ) Ψ₀⟫_ℂ` of `friedrichsBlockOp E₀ ((lam : ℂ) • h) K₀`. -/
theorem hasDerivAt_friedrichsSurvivalAmplitude (E₀ : ℝ) (h : 𝒦) {K₀ : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK₀ : IsSelfAdjoint K₀) (lam : ℝ) (τ : ℝ) :
    let Ψ₀ : WithLp 2 (ℂ × 𝒦) := WithLp.toLp 2 (1, 0)
    let H_lam := friedrichsBlockOp E₀ ((lam : ℂ) • h) K₀
    let a : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (E₀ : ℂ) * (s : ℂ)) *
      ⟪Ψ₀, pvmUnitaryGroup (H_lam.realSpectralPVM
        (isSelfAdjoint_friedrichsBlockOp_iff.mpr hK₀)) (-s) Ψ₀⟫_ℂ
    HasDerivAt a
      (-((lam ^ 2 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..τ,
        a (τ - s) * friedrichsCorrelation E₀ h K₀ hK₀ s) τ := by
  intro Ψ₀ H_lam a
  have hH_lam : IsSelfAdjoint H_lam := isSelfAdjoint_friedrichsBlockOp_iff.mpr hK₀
  set U_lam := pvmUnitaryGroup (H_lam.realSpectralPVM hH_lam)
  set U₀ := pvmUnitaryGroup (K₀.realSpectralPVM hK₀)
  have hU₀ : U₀.IsUnitary := isUnitary_pvmUnitaryGroup _
  let ψ : ℝ → WithLp 2 (ℂ × 𝒦) := fun s ↦ U_lam (-s) Ψ₀
  let c : ℝ → ℂ := fun s ↦ (ψ s).fst
  let φ : ℝ → 𝒦 := fun s ↦ (ψ s).snd
  have hψ_step (s : ℝ) : ∃ hmem : φ s ∈ K₀.domain,
      HasDerivAt c (-Complex.I * ((E₀ : ℂ) * c s + (lam : ℂ) * ⟪h, φ s⟫_ℂ)) s ∧
      HasDerivAt φ ((-Complex.I * (lam : ℂ) * c s) • h - Complex.I • K₀ ⟨φ s, hmem⟩) s := by
    obtain ⟨hm, hd, _⟩ :=
      pvmUnitaryGroup_mem_domain_and_hasDerivAt hH_lam ⟨Ψ₀, K₀.domain.zero_mem⟩ s
    have hm' : φ s ∈ K₀.domain := hm
    refine ⟨hm', ?_, ?_⟩
    · refine ((((WithLp.fstL 2 ℂ ℂ 𝒦).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      change -Complex.I * ((E₀ : ℂ) * c s + ⟪(lam : ℂ) • h, φ s⟫_ℂ) = _
      rw [inner_smul_left, Complex.conj_ofReal]
    · refine ((((WithLp.sndL 2 ℂ ℂ 𝒦).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      change (-Complex.I) • (c s • ((lam : ℂ) • h) + K₀ ⟨φ s, hm'⟩) = _
      rw [smul_add, smul_smul, smul_smul, _root_.neg_smul, sub_eq_add_neg]; congr 2; ring
  have hw_deriv (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ U₀ r (φ r)) ((-Complex.I * (lam : ℂ) * c s) • U₀ s h) s := by
    obtain ⟨hm, _, hdφ⟩ := hψ_step s
    refine (hasDerivAt_pvmUnitaryGroup_apply_curve hK₀ hm hdφ).congr_deriv ?_
    change U₀ s ((-Complex.I * (lam : ℂ) * c s) • h - Complex.I • K₀ ⟨φ s, hm⟩) +
      Complex.I • U₀ s (K₀ ⟨φ s, hm⟩) = _
    rw [(U₀ s).map_sub, hU₀.map_smul, hU₀.map_smul, sub_add_cancel]
  have hc_cont : Continuous c :=
    Differentiable.continuous fun s ↦ (hψ_step s).choose_spec.1.differentiableAt
  have hf_cont : Continuous (fun r : ℝ ↦ (-Complex.I * (lam : ℂ) * c r) • U₀ r h) :=
    (continuous_const.mul hc_cont).smul (U₀.continuous_orbit h)
  have hw_ftc : U₀ τ (φ τ) = ∫ r in (0 : ℝ)..τ, (-Complex.I * (lam : ℂ) * c r) • U₀ r h := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hw_deriv r)
      (hf_cont.intervalIntegrable 0 τ)
    have h0 : U₀ 0 (φ 0) = 0 := by simp [φ, ψ, Ψ₀]
    rw [h0, sub_zero] at hftc; exact hftc.symm
  let L : 𝒦 →L[ℂ] ℂ := (innerSL ℂ h).comp ((K₀.realSpectralPVM hK₀).integral (expISymbol (-τ)))
  have hL_apply (x : 𝒦) : L x = ⟪h, U₀ (-τ) x⟫_ℂ := by
    rw [show U₀ (-τ) x = (K₀.realSpectralPVM hK₀).integral (expISymbol (-τ)) x from
      TauCeti.ProjValMeasure.pvmUnitaryGroup_apply ..]; rfl
  have hφ_tau : ⟪h, φ τ⟫_ℂ =
      ∫ r in (0 : ℝ)..τ, (-Complex.I * (lam : ℂ) * c r) * ⟪h, U₀ (-(τ - r)) h⟫_ℂ := by
    have hL_w : L (U₀ τ (φ τ)) = ⟪h, φ τ⟫_ℂ := by rw [hL_apply, U₀.map_neg_apply_map_apply]
    rw [← hL_w, hw_ftc, ← L.intervalIntegral_comp_comm (hf_cont.intervalIntegrable 0 τ)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, hL_apply, ← U₀.map_add_apply, show -τ + r = -(τ - r) by ring]
  have ha_eq (s : ℝ) : a s = Complex.exp (Complex.I * (E₀ : ℂ) * (s : ℂ)) * c s := by
    rw [show a s = Complex.exp (Complex.I * (E₀ : ℂ) * (s : ℂ)) * ⟪Ψ₀, ψ s⟫_ℂ from rfl]
    congr 1; rw [WithLp.prod_inner_apply]
    change ⟪(1 : ℂ), (ψ s).fst⟫_ℂ + ⟪(0 : 𝒦), (ψ s).snd⟫_ℂ = c s; simp [c]
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (E₀ : ℂ) * (s : ℂ)))
      (Complex.I * (E₀ : ℂ) * Complex.exp (Complex.I * (E₀ : ℂ) * (τ : ℂ))) τ := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (E₀ : ℂ) * (s : ℂ))
        (Complex.I * (E₀ : ℂ)) τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (Complex.I * (E₀ : ℂ))
    simpa [mul_comm] using hlin.cexp
  refine ((hexp_d.mul (hψ_step τ).choose_spec.1).congr_of_eventuallyEq
    (Eventually.of_forall ha_eq)).congr_deriv ?_
  have halg : Complex.I * (E₀ : ℂ) * Complex.exp (Complex.I * (E₀ : ℂ) * (τ : ℂ)) * c τ +
      Complex.exp (Complex.I * (E₀ : ℂ) * (τ : ℂ)) *
        (-Complex.I * ((E₀ : ℂ) * c τ + (lam : ℂ) * ⟪h, φ τ⟫_ℂ)) =
      -Complex.I * (lam : ℂ) * Complex.exp (Complex.I * (E₀ : ℂ) * (τ : ℂ)) * ⟪h, φ τ⟫_ℂ := by ring
  have hswap := intervalIntegral.integral_comp_sub_left
    (fun s ↦ a (τ - s) * friedrichsCorrelation E₀ h K₀ hK₀ s) τ (a := 0) (b := τ)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hswap
  rw [halg, hφ_tau, ← hswap, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [ha_eq r, friedrichsCorrelation_def,
    show Complex.exp (Complex.I * (E₀ : ℂ) * (τ : ℂ)) =
      Complex.exp (Complex.I * (E₀ : ℂ) * (r : ℂ)) *
        Complex.exp (Complex.I * (E₀ : ℂ) * ((τ - r : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  push_cast
  linear_combination
    (lam : ℂ) ^ 2 * Complex.exp (Complex.I * (E₀ : ℂ) * (r : ℂ)) * c r *
      Complex.exp (Complex.I * (E₀ : ℂ) * ((τ : ℂ) - (r : ℂ))) *
      ⟪h, U₀ (-(τ - r)) h⟫_ℂ * Complex.I_sq

/-- **Davies' weak coupling dynamical limit for Friedrichs Hamiltonians.** Under integrability of
`friedrichsCorrelation E₀ h K₀ hK₀` on `[0, ∞)`, for every macroscopic rescaled time `t ≥ 0`, the
interaction-picture survival amplitude of `friedrichsBlockOp E₀ ((lam : ℂ) • h) K₀` at time
`t / lam ^ 2` converges as `lam → 0` (`lam ≠ 0`) to
`exp(-i * t * friedrichsResonanceShift E₀ h K₀ hK₀)`. -/
theorem tendsto_friedrichsWeakCoupling {E₀ : ℝ} {h : 𝒦} {K₀ : 𝒦 →ₗ.[ℂ] 𝒦}
    (hK₀ : IsSelfAdjoint K₀)
    (hg : IntegrableOn (friedrichsCorrelation E₀ h K₀ hK₀) (Set.Ici 0) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    let Ψ₀ : WithLp 2 (ℂ × 𝒦) := WithLp.toLp 2 (1, 0)
    Tendsto
      (fun lam : ℝ ↦ Complex.exp (Complex.I * (E₀ : ℂ) * ((t / lam ^ 2 : ℝ) : ℂ)) *
        ⟪Ψ₀, pvmUnitaryGroup
          ((friedrichsBlockOp E₀ ((lam : ℂ) • h) K₀).realSpectralPVM
            (isSelfAdjoint_friedrichsBlockOp_iff.mpr hK₀)) (-(t / lam ^ 2)) Ψ₀⟫_ℂ)
      (𝓝[≠] 0)
      (𝓝 (Complex.exp (-Complex.I * (t : ℂ) * friedrichsResonanceShift E₀ h K₀ hK₀))) := by
  intro Ψ₀
  have hΨ₀_inner : ⟪Ψ₀, Ψ₀⟫_ℂ = 1 := by
    rw [WithLp.prod_inner_apply]; change ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ + ⟪(0 : 𝒦), (0 : 𝒦)⟫_ℂ = 1; simp
  have hΨ₀_norm : ‖Ψ₀‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Ψ₀]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact tendsto_const_nhds.congr fun _ ↦ by simp [zero_div, hΨ₀_norm]
  set g := friedrichsCorrelation E₀ h K₀ hK₀
  have hgn : IntegrableOn (fun s ↦ ‖g s‖) (Set.Ici 0) volume := hg.norm
  have hIoc_sub (r : ℝ) : Set.Ioc 0 r ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  set κ : ℂ := ∫ s in Set.Ici (0 : ℝ), g s
  set M : ℝ := ∫ s in Set.Ici (0 : ℝ), ‖g s‖
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hκ_exp : -Complex.I * (t : ℂ) * friedrichsResonanceShift E₀ h K₀ hK₀ = -(t : ℂ) * κ := by
    rw [friedrichsResonanceShift_def]; linear_combination (t : ℂ) * κ * Complex.I_sq
  have hκ_re : 0 ≤ κ.re := by
    have him := im_friedrichsResonanceShift_nonpos hK₀ hg
    rw [friedrichsResonanceShift_def] at him; change (-Complex.I * κ).im ≤ 0 at him
    simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
      Complex.I_im, zero_add] at him; linarith
  let a : ℝ → ℝ → ℂ := fun lam s ↦ Complex.exp (Complex.I * (E₀ : ℂ) * (s : ℂ)) *
    ⟪Ψ₀, pvmUnitaryGroup ((friedrichsBlockOp E₀ ((lam : ℂ) • h) K₀).realSpectralPVM
      (isSelfAdjoint_friedrichsBlockOp_iff.mpr hK₀)) (-s) Ψ₀⟫_ℂ
  let A : ℝ → ℝ → ℂ := fun lam u ↦ a lam (u / lam ^ 2)
  have ha_norm (lam s : ℝ) : ‖a lam s‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp, show (Complex.I * (E₀ : ℂ) * (s : ℂ)).re = 0 by simp,
      Real.exp_zero, one_mul]
    exact (norm_inner_le_norm _ _).trans_eq
      (by rw [(isUnitary_pvmUnitaryGroup _).norm_map, hΨ₀_norm, mul_one])
  have hA_zero (lam : ℝ) : A lam 0 = 1 := by
    dsimp only [A, a]
    rw [zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, neg_zero,
      StronglyContinuousGroup.map_zero_apply, hΨ₀_inner]
  have hA_norm (lam u : ℝ) : ‖A lam u‖ ≤ 1 := ha_norm lam (u / lam ^ 2)
  let A' : ℝ → ℝ → ℂ := fun lam u ↦ -∫ s in (0 : ℝ)..(u / lam ^ 2), A lam (u - lam ^ 2 * s) * g s
  have hA_deriv {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) : HasDerivAt (A lam) (A' lam u) u := by
    refine (((hasDerivAt_friedrichsSurvivalAmplitude E₀ h hK₀ lam (u / lam ^ 2)).scomp u
      ((hasDerivAt_id u).div_const (lam ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hlam2 : (lam ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hlam
    have hlam2C : ((lam ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam2
    have hsub (s : ℝ) : u / lam ^ 2 - s = (u - lam ^ 2 * s) / lam ^ 2 := by field_simp [hlam2]
    dsimp only [A', A, a, g, Ψ₀]; simp only [one_div, Complex.real_smul, Complex.ofReal_inv]
    simp_rw [hsub]; field_simp [hlam2C]
  have hA_cont {lam : ℝ} (hlam : lam ≠ 0) : Continuous (A lam) :=
    Differentiable.continuous fun x ↦ (hA_deriv hlam x).differentiableAt
  have hA'_cont {lam : ℝ} (hlam : lam ≠ 0) : Continuous (A' lam) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
      (((hA_cont hlam).comp (continuous_fst.sub (continuous_const.mul continuous_snd))).mul
        ((continuous_friedrichsCorrelation E₀ h K₀ hK₀).comp continuous_snd))
      (continuous_id.div_const _)).neg
  have hA'_bound {lam : ℝ} (hlam : lam ≠ 0) {u : ℝ} (hu : 0 ≤ u) : ‖A' lam u‖ ≤ M := by
    have hL : 0 ≤ u / lam ^ 2 := div_nonneg hu (sq_nonneg _)
    rw [show A' lam u = -∫ s in Set.Ioc 0 (u / lam ^ 2), A lam (u - lam ^ 2 * s) * g s by
      simp [A', intervalIntegral.integral_of_le hL], norm_neg]
    refine (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on ?_ (hgn.mono_set (hIoc_sub _)) measurableSet_Ioc fun s _ ↦ ?_).trans
        (setIntegral_mono_set hgn (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hx ↦ hx.1.le))
    · exact ((((hA_cont hlam).comp (by fun_prop)).mul
        (continuous_friedrichsCorrelation E₀ h K₀ hK₀)).norm).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hA_norm lam _)
  have hA_lip {lam : ℝ} (hlam : lam ≠ 0) {u s : ℝ} (hs0 : 0 ≤ s) (hsu : s ≤ u / lam ^ 2) :
      ‖A lam u - A lam (u - lam ^ 2 * s)‖ ≤ min 2 (M * lam ^ 2 * s) := by
    refine le_min ((norm_sub_le _ _).trans
      (by linarith [hA_norm lam u, hA_norm lam (u - lam ^ 2 * s)])) ?_
    have hv0 : 0 ≤ u - lam ^ 2 * s :=
      sub_nonneg.mpr ((le_div_iff₀' (sq_pos_of_ne_zero hlam)).mp hsu)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc 0 u)
      (f := A lam) (f' := A' lam) (C := M) (fun x _ ↦ (hA_deriv hlam x).hasDerivWithinAt)
      (fun x hx ↦ hA'_bound hlam hx.1) (convex_Icc 0 u)
      ⟨hv0, sub_le_self u (mul_nonneg (sq_nonneg _) hs0)⟩
      ⟨hv0.trans (sub_le_self u (mul_nonneg (sq_nonneg _) hs0)), le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg hs0, mul_assoc] using hmvt
  let R : ℝ → ℝ → ℂ := fun lam u ↦ A' lam u + κ * A lam u
  let θ : ℝ → ℝ → ℝ → ℝ := fun lam u s ↦ if s ≤ u / lam ^ 2 then min 2 (M * lam ^ 2 * s) else 1
  have hθ_meas (lam u : ℝ) : Measurable (θ lam u) :=
    Measurable.ite measurableSet_Iic (measurable_const.min (measurable_const.mul measurable_id))
      measurable_const
  have hθ_bounds {lam u s : ℝ} (hs : 0 ≤ s) : 0 ≤ θ lam u s ∧ θ lam u s ≤ 2 := by
    dsimp only [θ]; split_ifs
    · exact ⟨le_min (by positivity) (mul_nonneg (mul_nonneg hM_nonneg (sq_nonneg _)) hs),
        min_le_left _ _⟩
    · exact ⟨by positivity, by norm_num⟩
  have hR_bound {lam : ℝ} (hlam : lam ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
      ‖R lam u‖ ≤ ∫ s in Set.Ici (0 : ℝ), θ lam u s * ‖g s‖ := by
    set L := u / lam ^ 2; have hL : 0 ≤ L := div_nonneg hu (sq_nonneg _)
    have hκ_split : κ = (∫ s in Set.Ioc 0 L, g s) + ∫ s in Set.Ioi L, g s := by
      rw [show κ = ∫ s in Set.Ioi (0 : ℝ), g s from integral_Ici_eq_integral_Ioi,
        ← Set.Ioc_union_Ioi_eq_Ioi hL,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hg.mono_set (hIoc_sub L)) (hg.mono_set (Set.Ioi_subset_Ici hL))]
    have hint1 : IntegrableOn (fun s ↦ A lam (u - lam ^ 2 * s) * g s) (Set.Ioc 0 L) volume :=
      (((hA_cont hlam).comp (by fun_prop)).mul
        (continuous_friedrichsCorrelation E₀ h K₀ hK₀)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s ↦ A lam u * g s) (Set.Ioc 0 L) volume :=
      (hg.mono_set (hIoc_sub L)).const_mul (A lam u)
    have hR_eq : R lam u =
        (∫ s in Set.Ioc 0 L, (A lam u - A lam (u - lam ^ 2 * s)) * g s) +
          A lam u * ∫ s in Set.Ioi L, g s := by
      have hsub_int : (∫ s in Set.Ioc 0 L, (A lam u - A lam (u - lam ^ 2 * s)) * g s) =
          A lam u * (∫ s in Set.Ioc 0 L, g s) -
            ∫ s in Set.Ioc 0 L, A lam (u - lam ^ 2 * s) * g s := by
        simp_rw [sub_mul]; rw [integral_sub hint2 hint1, integral_const_mul]
      change -(∫ s in (0 : ℝ)..L, A lam (u - lam ^ 2 * s) * g s) + κ * A lam u = _
      rw [intervalIntegral.integral_of_le hL, hsub_int, hκ_split]; ring
    have hθ_int : IntegrableOn (fun s ↦ θ lam u s * ‖g s‖) (Set.Ioi 0) volume := by
      refine ((hgn.mono_set Set.Ioi_subset_Ici_self).const_mul 2).mono'
        ((hθ_meas lam u).aestronglyMeasurable.mul
          (hgn.mono_set Set.Ioi_subset_Ici_self).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (hθ_bounds hs.le).1 (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hθ_bounds hs.le).2 (norm_nonneg _)
    rw [hR_eq, integral_Ici_eq_integral_Ioi, ← Set.Ioc_union_Ioi_eq_Ioi hL,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hθ_int.mono_set Set.Ioc_subset_Ioi_self) (hθ_int.mono_set (Set.Ioi_subset_Ioi hL))]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_integral_le_integral_norm _).trans <|
        setIntegral_mono_on (((hint2.sub hint1).congr_fun
          (fun s _ ↦ (sub_mul ..).symm) measurableSet_Ioc).norm)
          (hθ_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs ↦ ?_
      have hθs : θ lam u s = min 2 (M * lam ^ 2 * s) := by
        dsimp only [θ]; split_ifs with h'
        · rfl
        · exact absurd hs.2 h'
      rw [norm_mul, hθs]
      exact mul_le_mul_of_nonneg_right (hA_lip hlam hs.1.le hs.2) (norm_nonneg _)
    · rw [norm_mul]
      refine (mul_le_mul (hA_norm lam u) (norm_integral_le_integral_norm _)
        (norm_nonneg _) zero_le_one).trans_eq ?_
      rw [one_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        have hθs : θ lam u s = 1 := by
          dsimp only [θ]; split_ifs with h'
          · exact absurd h' (not_le.mpr hs)
          · rfl
        rw [hθs, one_mul]
  have hR_2M {lam : ℝ} (hlam : lam ≠ 0) {u : ℝ} (hu : 0 ≤ u) : ‖R lam u‖ ≤ 2 * M := by
    calc ‖R lam u‖ ≤ ‖A' lam u‖ + ‖κ‖ * ‖A lam u‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ M + M * 1 := add_le_add (hA'_bound hlam hu)
            (mul_le_mul (norm_integral_le_integral_norm _) (hA_norm lam u)
              (norm_nonneg _) hM_nonneg)
      _ = 2 * M := by ring
  have hR_tendsto {u : ℝ} (hu : 0 < u) : Tendsto (fun lam : ℝ ↦ ‖R lam u‖) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hlam ↦ hR_bound hlam hu.le) ?_
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Set.Ici (0 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ 2 * ‖g s‖)
      (Eventually.of_forall fun lam ↦
        (hθ_meas lam u).aestronglyMeasurable.mul hgn.aestronglyMeasurable) ?_ (hgn.const_mul 2) ?_
    · refine Eventually.of_forall fun lam ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (hθ_bounds hs).1 (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hθ_bounds hs).2 (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s _
      have hsq0 : Tendsto (fun lam : ℝ ↦ lam ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hsmall : ∀ᶠ lam : ℝ in 𝓝[≠] 0, lam ^ 2 * s ≤ u := by
        have hmul0 : Tendsto (fun lam : ℝ ↦ lam ^ 2 * s) (𝓝[≠] 0) (𝓝 0) := by
          simpa using hsq0.mul_const s
        exact (hmul0.eventually (eventually_lt_nhds hu)).mono fun _ hlt ↦ hlt.le
      have hmin0 : Tendsto (fun lam : ℝ ↦ min 2 (M * lam ^ 2 * s)) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun lam : ℝ ↦ M * lam ^ 2 * s) (𝓝[≠] 0) (𝓝 0) := by
          simpa [mul_assoc] using (hsq0.const_mul M).mul_const s
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).min h1
      have hθ_lim : Tendsto (fun lam : ℝ ↦ θ lam u s) (𝓝[≠] 0) (𝓝 0) := by
        refine hmin0.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hsmall] with lam (hlam : lam ≠ 0) hle
        have hsL : s ≤ u / lam ^ 2 := (le_div_iff₀' (sq_pos_of_ne_zero hlam)).mpr hle
        dsimp only [θ]; split_ifs; rfl
      simpa using hθ_lim.mul_const ‖g s‖
  have hmain_int : Tendsto (fun lam : ℝ ↦ ∫ u in Set.Ioc 0 t, ‖R lam u‖) (𝓝[≠] 0) (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Set.Ioc 0 t, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * M) ?_ ?_
      (integrableOn_const measure_Ioc_lt_top.ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact ((hA'_cont hlam).add (continuous_const.mul (hA_cont hlam))).norm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hR_2M hlam hu.1.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hR_tendsto hu.1
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp hmain_int) ε hε] with lam
    (hlam : lam ≠ 0) hlt
  rw [dist_eq_norm, hκ_exp]; change ‖A lam t - Complex.exp (-(t : ℂ) * κ)‖ < ε
  let B : ℝ → ℂ := fun u ↦ Complex.exp (((u - t : ℝ) : ℂ) * κ) * A lam u
  have hB_deriv (u : ℝ) : HasDerivAt B (Complex.exp (((u - t : ℝ) : ℂ) * κ) * R lam u) u := by
    have hlin : HasDerivAt (fun v : ℝ ↦ ((v - t : ℝ) : ℂ) * κ) κ u :=
      ((((Complex.ofRealCLM.hasDerivAt (x := u - t)).scomp u
        ((hasDerivAt_id u).sub_const t)).mul_const κ).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hexp_u : HasDerivAt (fun v : ℝ ↦ Complex.exp (((v - t : ℝ) : ℂ) * κ))
        (κ * Complex.exp (((u - t : ℝ) : ℂ) * κ)) u := by simpa [mul_comm] using hlin.cexp
    exact (hexp_u.mul (hA_deriv hlam u)).congr_deriv (by simp only [R]; ring)
  have hR_cont : Continuous (R lam) := (hA'_cont hlam).add (continuous_const.mul (hA_cont hlam))
  have hB_cont : Continuous fun u : ℝ ↦ Complex.exp (((u - t : ℝ) : ℂ) * κ) * R lam u :=
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (((u - t : ℝ) : ℂ) * κ)).mul hR_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hB_deriv u)
    (hB_cont.intervalIntegrable 0 t)
  rw [show B t = A lam t by simp [B],
    show B 0 = Complex.exp (-(t : ℂ) * κ) by simp [B, hA_zero lam],
    intervalIntegral.integral_of_le ht_pos.le] at hftc
  have hdiff_le : ‖A lam t - Complex.exp (-(t : ℂ) * κ)‖ ≤ ∫ u in Set.Ioc 0 t, ‖R lam u‖ := by
    rw [← hftc]
    refine (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
      (hB_cont.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hR_cont.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun u hu ↦ ?_
    rw [norm_mul, Complex.norm_exp, show (((u - t : ℝ) : ℂ) * κ).re = (u - t) * κ.re by simp]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hκ_re))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hlt
  exact hdiff_le.trans_lt hlt

end WeakCoupling

/-! ### 4. Continuous-Spectrum Decay and Sharpness Benchmarks -/

section WeakCouplingBenchmarks

open TauCeti.ProjValMeasure (pvmUnitaryGroup isUnitary_pvmUnitaryGroup)
open TauCeti.Semigroups (StronglyContinuousGroup)

private def l2TranslationGroup : StronglyContinuousGroup (Lp ℂ 2 (volume : Measure ℝ)) where
  toFun s := (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x + s)
    (measurePreserving_add_right volume s)).toContinuousLinearMap.restrictScalars ℝ
  map_zero' := by
    ext f : 1; change Lp.compMeasurePreserving (fun x : ℝ ↦ x + 0) _ f = f
    simp_rw [show (fun x : ℝ ↦ x + (0 : ℝ)) = id from funext add_zero]
    exact Lp.compMeasurePreserving_id_apply f
  map_add' s t := by
    ext f : 1
    change Lp.compMeasurePreserving (fun x : ℝ ↦ x + (s + t)) _ f =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + s) _
        (Lp.compMeasurePreserving (fun x : ℝ ↦ x + t) _ f)
    have hfun : (fun x : ℝ ↦ x + (s + t)) = (fun x : ℝ ↦ x + t) ∘ fun x : ℝ ↦ x + s := by
      funext x; dsimp; ring
    simp only [hfun]
    exact Lp.compMeasurePreserving_comp_apply f
      (measurePreserving_add_right volume t) (measurePreserving_add_right volume s)
  continuousAt_zero' f := by
    let gC : ℝ → C(ℝ, ℝ) :=
      ContinuousMap.curry ⟨fun q : ℝ × ℝ ↦ q.2 + q.1, continuous_snd.add continuous_fst⟩
    have hcont : Continuous fun s : ℝ ↦
        Lp.compMeasurePreserving (gC s) (measurePreserving_add_right volume s) f :=
      continuous_const.compMeasurePreservingLp (ContinuousMap.curry _).continuous
        (fun s ↦ measurePreserving_add_right volume s) (by norm_num)
    change Tendsto (fun t ↦ Lp.compMeasurePreserving (gC t) _ f)
      (𝓝 0) (𝓝 (Lp.compMeasurePreserving (gC 0) _ f))
    exact hcont.tendsto 0

private theorem isUnitary_l2TranslationGroup : l2TranslationGroup.IsUnitary :=
  StronglyContinuousGroup.IsUnitary.intro fun s f g ↦
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x + s)
      (measurePreserving_add_right volume s)).inner_map_map f g

/-- **Infinite-dimensional continuous-spectrum Markovian decay benchmark.** On `L²(ℝ, ℂ)` with the
self-adjoint generator `K₀` of the translation group and indicator coupling `h = 1_{(0, 1]}`,
`friedrichsCorrelation 0 h K₀ hK₀` is compactly supported and integrable on `[0, ∞)` with
resonance shift `-i / 2`, so Davies' weak coupling limit converges to strict exponential decay
`exp(-t / 2)` for every `t ≥ 0`. -/
theorem exists_l2_translation_friedrichsWeakCoupling_exp_decay :
    ∃ (K₀ : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ))
      (hK₀ : IsSelfAdjoint K₀) (h : Lp ℂ 2 (volume : Measure ℝ)),
      ‖h‖ = 1 ∧
      IntegrableOn (friedrichsCorrelation 0 h K₀ hK₀) (Set.Ici 0) volume ∧
      friedrichsResonanceShift 0 h K₀ hK₀ = -Complex.I / 2 ∧
      ∀ t : ℝ, 0 ≤ t →
        let Ψ₀ : WithLp 2 (ℂ × Lp ℂ 2 (volume : Measure ℝ)) := WithLp.toLp 2 (1, 0)
        Tendsto
          (fun lam : ℝ ↦ ⟪Ψ₀, pvmUnitaryGroup
            ((friedrichsBlockOp 0 ((lam : ℂ) • h) K₀).realSpectralPVM
              (isSelfAdjoint_friedrichsBlockOp_iff.mpr hK₀)) (-(t / lam ^ 2)) Ψ₀⟫_ℂ)
          (𝓝[≠] 0) (𝓝 ((Real.exp (-t / 2) : ℝ) : ℂ)) := by
  let K₀ := l2TranslationGroup.stoneGenerator isUnitary_l2TranslationGroup
  have hK₀ : IsSelfAdjoint K₀ := l2TranslationGroup.isSelfAdjoint_stoneGenerator _
  have hgroup : pvmUnitaryGroup (K₀.realSpectralPVM hK₀) = l2TranslationGroup :=
    (eq_pvmUnitaryGroup_realSpectralPVM_of_complexGenerator_eq hK₀ isUnitary_l2TranslationGroup
      (l2TranslationGroup.complexGenerator_eq_I_smul_stoneGenerator _)).symm
  let h : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℂ)
  have hh_norm : ‖h‖ = 1 := by rw [norm_indicatorConstLp (by norm_num) (by norm_num)]; simp
  have hg_val {s : ℝ} (hs : 0 ≤ s) :
      friedrichsCorrelation 0 h K₀ hK₀ s =
        (Set.Icc (0 : ℝ) 1).indicator (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ)) s := by
    rw [friedrichsCorrelation_def, hgroup]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    change ⟪h, Lp.compMeasurePreserving (fun x : ℝ ↦ x + (-s))
      (measurePreserving_add_right volume (-s)) h⟫_ℂ = _
    rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_def]
    have hpre : (fun x : ℝ ↦ x + -s) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ioc s (1 + s) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hm_pre : MeasurableSet ((fun x : ℝ ↦ x + -s) ⁻¹' Set.Ioc (0 : ℝ) 1) :=
      measurableSet_Ioc.preimage (measurable_id.add_const (-s))
    have hfin_pre : volume ((fun x : ℝ ↦ x + -s) ⁻¹' Set.Ioc (0 : ℝ) 1) ≠ ∞ := by
      rw [(measurePreserving_add_right volume (-s)).measure_preimage
        measurableSet_Ioc.nullMeasurableSet]; exact measure_Ioc_lt_top.ne
    let h_shift : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hm_pre hfin_pre (1 : ℂ)
    have hh_ae : (h : ℝ → ℂ) =ᵐ[volume] (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) :=
      indicatorConstLp_coeFn
    have hhs_ae : (h_shift : ℝ → ℂ) =ᵐ[volume]
        ((fun x : ℝ ↦ x + -s) ⁻¹' Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) :=
      indicatorConstLp_coeFn
    have hae : (fun x : ℝ ↦ ⟪h x, h_shift x⟫_ℂ) =ᵐ[volume]
        (Set.Ioc 0 1 ∩ Set.Ioc s (1 + s)).indicator fun _ ↦ (1 : ℂ) := by
      filter_upwards [hh_ae, hhs_ae] with x hx1 hx2
      rw [hx1, hx2, hpre]
      by_cases h1 : x ∈ Set.Ioc (0 : ℝ) 1 <;> by_cases h2 : x ∈ Set.Ioc s (1 + s) <;> simp [h1, h2]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc),
      setIntegral_const, Complex.real_smul, mul_one, Set.Ioc_inter_Ioc, max_eq_right hs,
      min_eq_left (by linarith), Real.volume_real_Ioc]
    by_cases hs1 : s ≤ 1
    · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hs, hs1⟩), max_eq_left (by linarith)]
    · rw [Set.indicator_of_notMem (fun hmem ↦ hs1 (Set.mem_Icc.mp hmem).2),
        max_eq_right (by linarith), Complex.ofReal_zero]
  have hg_int : IntegrableOn (friedrichsCorrelation 0 h K₀ hK₀) (Set.Ici 0) volume :=
    (((by fun_prop : Continuous fun r : ℝ ↦ ((1 - r : ℝ) : ℂ)).continuousOn.integrableOn_Icc)
      |>.integrable_indicator measurableSet_Icc).integrableOn.congr_fun
      (fun _ hs ↦ (hg_val hs).symm) measurableSet_Ici
  have hshift : friedrichsResonanceShift 0 h K₀ hK₀ = -Complex.I / 2 := by
    rw [friedrichsResonanceShift_def,
      setIntegral_congr_fun measurableSet_Ici (fun _ hs ↦ hg_val hs),
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr Set.Icc_subset_Ici_self,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ ((r - r ^ 2 / 2 : ℝ) : ℂ)) (f' := fun r : ℝ ↦ ((1 - r : ℝ) : ℂ))
      (fun r _ ↦ ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).sub (((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring))))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply]))
      ((by fun_prop : Continuous fun r : ℝ ↦ ((1 - r : ℝ) : ℂ)).intervalIntegrable 0 1)
    rw [hftc]; norm_num; ring
  refine ⟨K₀, hK₀, h, hh_norm, hg_int, hshift, fun t ht ↦ ?_⟩
  intro Ψ₀
  have hdyn := tendsto_friedrichsWeakCoupling (E₀ := 0) (h := h) hK₀ hg_int ht
  rw [hshift, show -Complex.I * (t : ℂ) * (-Complex.I / 2) = ((-t / 2 : ℝ) : ℂ) by
    push_cast; linear_combination (t / 2 : ℂ) * Complex.I_sq, ← Complex.ofReal_exp] at hdyn
  exact hdyn.congr fun _ ↦ by
    rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]

/-- **Sharpness of correlation integrability in Davies' weak coupling theorem.** For the
single-mode reservoir `K₀ = 0` on `ℂ` with `E₀ = 0` and `h = 1`, `friedrichsCorrelation` is the
constant `1` (hence not integrable on `[0, ∞)`), and at macroscopic time `t = π` the rescaled
survival amplitude `cos(π / lam)` fails to converge as `lam → 0` (`lam ≠ 0`). -/
theorem exists_not_tendsto_friedrichsWeakCoupling_of_not_integrableOn :
    let K₀ : ℂ →ₗ.[ℂ] ℂ := (0 : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤
    let hK₀ : IsSelfAdjoint K₀ := isSelfAdjoint_toPMap_top (IsSelfAdjoint.zero _)
    let Ψ₀ : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
    ¬ IntegrableOn (friedrichsCorrelation 0 (1 : ℂ) K₀ hK₀) (Set.Ici 0) volume ∧
      ¬ ∃ L : ℂ, Tendsto
        (fun lam : ℝ ↦ ⟪Ψ₀, pvmUnitaryGroup
          ((friedrichsBlockOp 0 ((lam : ℂ) • (1 : ℂ)) K₀).realSpectralPVM
            (isSelfAdjoint_friedrichsBlockOp_iff.mpr hK₀)) (-(Real.pi / lam ^ 2)) Ψ₀⟫_ℂ)
        (𝓝[≠] 0) (𝓝 L) := by
  intro K₀ hK₀ Ψ₀
  let U_id : StronglyContinuousGroup ℂ := StronglyContinuousGroup.ofBounded (0 : ℂ →L[ℝ] ℂ)
  have hU_apply (t : ℝ) (x : ℂ) : U_id t x = x := by simp [U_id, NormedSpace.exp_zero]
  have hU_id : U_id.IsUnitary :=
    StronglyContinuousGroup.IsUnitary.intro fun t x y ↦ by rw [hU_apply, hU_apply]
  have hgen_id : U_id.complexGenerator hU_id = Complex.I • K₀ := by
    refine U_id.complexGenerator_eq_of_generator_eq_restrictScalars hU_id ?_
    rw [StronglyContinuousGroup.ofBounded_generator]
    have hdom : (⊤ : Submodule ℝ ℂ) = ((Complex.I • K₀).restrictScalars ℝ).domain := by
      ext x; rw [mem_restrictScalars_domain, LinearPMap.smul_domain]
      exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
    refine LinearPMap.ext hdom fun x _ _ ↦ ?_
    rw [restrictScalars_apply, LinearPMap.smul_apply]
    exact (smul_zero Complex.I).symm
  have hgroup : pvmUnitaryGroup (K₀.realSpectralPVM hK₀) = U_id :=
    (eq_pvmUnitaryGroup_realSpectralPVM_of_complexGenerator_eq hK₀ hU_id hgen_id).symm
  have hg_one (s : ℝ) : friedrichsCorrelation 0 (1 : ℂ) K₀ hK₀ s = 1 := by
    rw [friedrichsCorrelation_def, hgroup, hU_apply]; simp
  have hnot_int : ¬ IntegrableOn (friedrichsCorrelation 0 (1 : ℂ) K₀ hK₀) (Set.Ici 0) volume := by
    intro hint; have hfin := hint.2
    rw [HasFiniteIntegral, show (fun a : ℝ ↦ ‖friedrichsCorrelation 0 (1 : ℂ) K₀ hK₀ a‖ₑ) =
      fun _ ↦ 1 from funext fun s ↦ by rw [hg_one, eNorm_one]] at hfin
    simp [Real.volume_Ici] at hfin
  refine ⟨hnot_int, ?_⟩
  let f : ℝ → ℂ := fun lam ↦ ⟪Ψ₀, pvmUnitaryGroup
    ((friedrichsBlockOp 0 ((lam : ℂ) • (1 : ℂ)) K₀).realSpectralPVM
      (isSelfAdjoint_friedrichsBlockOp_iff.mpr hK₀)) (-(Real.pi / lam ^ 2)) Ψ₀⟫_ℂ
  have hf_cos (lam : ℝ) : f lam = (Real.cos (lam * (Real.pi / lam ^ 2)) : ℂ) := by
    let a : ℝ → ℂ := fun τ ↦ ⟪Ψ₀, pvmUnitaryGroup
      ((friedrichsBlockOp 0 ((lam : ℂ) • (1 : ℂ)) K₀).realSpectralPVM
        (isSelfAdjoint_friedrichsBlockOp_iff.mpr hK₀)) (-τ) Ψ₀⟫_ℂ
    have ha_ode (τ : ℝ) : HasDerivAt a (-((lam ^ 2 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..τ, a u) τ := by
      have hd' : HasDerivAt a _ τ :=
        (hasDerivAt_friedrichsSurvivalAmplitude 0 (1 : ℂ) hK₀ lam τ).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by
            dsimp only [a, Ψ₀]; symm
            rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul])
      refine hd'.congr_deriv ?_; dsimp only [Ψ₀]
      have hint_eq : (∫ s in (0 : ℝ)..τ,
          (Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * ((τ - s : ℝ) : ℂ)) * a (τ - s)) *
            friedrichsCorrelation 0 (1 : ℂ) K₀ hK₀ s) = ∫ s in (0 : ℝ)..τ, a (τ - s) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          rw [hg_one, mul_one, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      dsimp only [a, Ψ₀] at hint_eq; rw [hint_eq]
      have hswap := intervalIntegral.integral_comp_sub_left a τ (a := 0) (b := τ)
      simp only [sub_self, sub_zero] at hswap; exact congrArg (-((lam ^ 2 : ℝ) : ℂ) * ·) hswap
    have ha_cont : Continuous a := Differentiable.continuous fun τ ↦ (ha_ode τ).differentiableAt
    let x : ℝ → ℂ := fun τ ↦ a τ - (Real.cos (lam * τ) : ℂ)
    let y : ℝ → ℂ := fun τ ↦ (lam : ℂ) * (∫ u in (0 : ℝ)..τ, a u) - (Real.sin (lam * τ) : ℂ)
    have hx_d (τ : ℝ) : HasDerivAt x (-(lam : ℂ) * y τ) τ := by
      have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos (lam * s) : ℂ))
          (-((lam * Real.sin (lam * τ) : ℝ) : ℂ)) τ :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ
          (((Real.hasDerivAt_cos (lam * τ)).scomp τ
            ((hasDerivAt_id τ).const_mul lam)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp only [Complex.ofRealCLM_apply, smul_eq_mul]; push_cast; ring)
      exact ((ha_ode τ).sub hcos).congr_deriv (by simp only [y]; push_cast; ring)
    have hy_d (τ : ℝ) : HasDerivAt y ((lam : ℂ) * x τ) τ := by
      have hint_d := intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 τ)
        (ha_cont.stronglyMeasurableAtFilter volume (𝓝 τ)) ha_cont.continuousAt
      have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (lam * s) : ℂ))
          (((lam * Real.cos (lam * τ) : ℝ) : ℂ)) τ :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ
          (((Real.hasDerivAt_sin (lam * τ)).scomp τ
            ((hasDerivAt_id τ).const_mul lam)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp only [Complex.ofRealCLM_apply, smul_eq_mul]; push_cast; ring)
      exact ((hint_d.const_mul (lam : ℂ)).sub hsin).congr_deriv (by simp only [x]; push_cast; ring)
    let E : ℝ → ℝ := fun τ ↦ (x τ).re ^ 2 + (x τ).im ^ 2 + (y τ).re ^ 2 + (y τ).im ^ 2
    have hE_d (τ : ℝ) : HasDerivAt E 0 τ := by
      have hsq (q : ℝ → ℝ) (q' : ℝ) (hq : HasDerivAt q q' τ) :
          HasDerivAt (fun s ↦ q s ^ 2) (2 * q τ * q') τ :=
        ((hq.mul hq).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ sq (q s))).congr_deriv (by ring)
      refine (((((hsq _ _ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hx_d τ))).add
        (hsq _ _ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hx_d τ)))).add
        ((hsq _ _ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hy_d τ))).add
          (hsq _ _ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hy_d τ))))).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp [E]; ring))).congr_deriv ?_
      simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hE0 : E 0 = 0 := by
      have ha0 : a 0 = 1 := by
        dsimp only [a]
        rw [neg_zero, StronglyContinuousGroup.map_zero_apply, WithLp.prod_inner_apply]
        change ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ + ⟪(0 : ℂ), (0 : ℂ)⟫_ℂ = 1; simp
      simp [E, x, y, ha0]
    have h0 : E (Real.pi / lam ^ 2) = 0 := by
      rw [is_const_of_deriv_eq_zero (fun s ↦ (hE_d s).differentiableAt)
        (fun s ↦ (hE_d s).deriv) (Real.pi / lam ^ 2) 0, hE0]
    dsimp only [E] at h0
    have hx_zero : x (Real.pi / lam ^ 2) = 0 := Complex.ext
      (by rw [Complex.zero_re]; nlinarith [sq_nonneg (x (Real.pi / lam ^ 2)).re,
        sq_nonneg (x (Real.pi / lam ^ 2)).im, sq_nonneg (y (Real.pi / lam ^ 2)).re,
        sq_nonneg (y (Real.pi / lam ^ 2)).im])
      (by rw [Complex.zero_im]; nlinarith [sq_nonneg (x (Real.pi / lam ^ 2)).re,
        sq_nonneg (x (Real.pi / lam ^ 2)).im, sq_nonneg (y (Real.pi / lam ^ 2)).re,
        sq_nonneg (y (Real.pi / lam ^ 2)).im])
    exact sub_eq_zero.mp hx_zero
  rintro ⟨L, hL⟩
  let u₁ : ℕ → ℝ := fun n ↦ (2 * ((n : ℝ) + 1))⁻¹
  let u₂ : ℕ → ℝ := fun n ↦ (2 * ((n : ℝ) + 1) + 1)⁻¹
  have hu₁_lim : Tendsto u₁ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u₁
      (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity))
  have hu₂_lim : Tendsto u₂ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u₂
      (tendsto_inv_atTop_zero.comp ((Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity))
  have hf₁ : (f ∘ u₁) = fun _ ↦ (1 : ℂ) := funext fun n ↦ by
    dsimp only [Function.comp_apply]; rw [hf_cos]
    have hpos : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
    rw [show u₁ n * (Real.pi / u₁ n ^ 2) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      dsimp only [u₁]; push_cast; field_simp [hpos], Real.cos_nat_mul_two_pi, Complex.ofReal_one]
  have hf₂ : (f ∘ u₂) = fun _ ↦ (-1 : ℂ) := funext fun n ↦ by
    dsimp only [Function.comp_apply]; rw [hf_cos]
    have hpos : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
    rw [show u₂ n * (Real.pi / u₂ n ^ 2) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi by
      dsimp only [u₂]; push_cast; field_simp [hpos],
      Real.cos_add_pi, Real.cos_nat_mul_two_pi, Complex.ofReal_neg, Complex.ofReal_one]
  have hL1 : L = 1 := tendsto_nhds_unique (hL.comp hu₁_lim) (hf₁ ▸ tendsto_const_nhds)
  have hL2 : L = -1 := tendsto_nhds_unique (hL.comp hu₂_lim) (hf₂ ▸ tendsto_const_nhds)
  have h1m1 : (1 : ℂ) = -1 := hL1.symm.trans hL2
  norm_num at h1m1

end WeakCouplingBenchmarks

end LinearPMap
