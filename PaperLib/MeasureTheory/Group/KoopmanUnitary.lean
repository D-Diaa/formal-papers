/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import PaperLib.MeasureTheory.Group.QuasiInvariant

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Mackey--Zimmer Koopman Unitary Representations and Kernel Transport

This module constructs the Mackey--Zimmer quasi-regular Koopman unitary representation on
`Lp 𝕜 2 μ` associated to a measurable group action on a $\sigma$-finite quasi-invariant measure
space `(X, μ)`, establishes permanence of quasi-invariance and factorization of Radon--Nikodym
cocycles under diagonal product actions, and proves the unitary conjugation identity for
Hilbert--Schmidt integral operators under equivariant kernel transport. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a group `G` acting measurably on `(X, μ)` with `[SigmaFinite μ] [IsSMulQuasiInvariant G X μ]`,
the forward pushforward Jacobian
$$J_\mu(g, x) := \frac{d(g_\# \mu)}{d\mu}(x) = \omega_\mu(g^{-1}, x)$$
(`MeasureTheory.pushforwardJacobian μ g x`, valued in `ℝ`) is `μ`-almost everywhere strictly
positive and satisfies the forward chain cocycle law
$J_\mu(g_1 g_2, x) = J_\mu(g_1, x)\,J_\mu(g_2, g_1^{-1} \cdot x)$ almost everywhere together with
equivariant Lebesgue and Bochner change-of-variables formulas. Scaling precomposition along
`g⁻¹ • ·` by `Real.sqrt (pushforwardJacobian μ g x)` compensates measure distortion in `L²` norm,
producing the bundled linear isometric equivalence `MeasureTheory.koopmanUnitary 𝕜 μ g` on
`Lp 𝕜 2 μ` (`[RCLike 𝕜]`) satisfying the covariant group homomorphism laws
`koopmanUnitary 𝕜 μ 1 = .refl`, `koopmanUnitary 𝕜 μ (g₁ * g₂) f = koopmanUnitary 𝕜 μ g₁
(koopmanUnitary 𝕜 μ g₂ f)`, and
`(koopmanUnitary 𝕜 μ g).toLinearIsometry.toContinuousLinearMap.adjoint =
(koopmanUnitary 𝕜 μ g⁻¹).toLinearIsometry.toContinuousLinearMap`.

On the diagonal product `(X × X, μ.prod μ)`, transporting a Hilbert--Schmidt kernel
`K ∈ L²(μ.prod μ)` via
$$(g \cdot K)(x, y) := \sqrt{J_\mu(g, x)}\,\sqrt{J_\mu(g, y)}\,K(g^{-1} \cdot x, g^{-1} \cdot y)$$
(`MeasureTheory.transportedKernel μ g K`) coincides in `Lp 𝕜 2 (μ.prod μ)` with the diagonal
Koopman unitary action and intertwines the associated Hilbert--Schmidt integral operators:
$$T_{g \cdot K} = U_g \circ T_K \circ U_g^{-1}.$$
Concrete non-vacuity and separation witnesses are established on `(ℤ, intGeomMeasure)` under the
translation action of `Multiplicative ℤ`, where the measure is quasi-invariant without being
invariant, `pushforwardJacobian` takes value `2 ≠ 1`, `koopmanUnitary` is nontrivial, and
`transportedKernel` scales the origin rank-one projection kernel by `2` at `(1, 1)`.

## Main definitions

* `MeasureTheory.pushforwardJacobian`: the real-valued forward pushforward Jacobian
  `J_μ(g, x) = (smulRNCocycle μ g⁻¹ x).toReal`.
* `MeasureTheory.koopmanUnitary`: the Mackey--Zimmer quasi-regular Koopman unitary representation
  on `Lp 𝕜 2 μ` as a `LinearIsometryEquiv`.
* `MeasureTheory.transportedKernel`: equivariant Hilbert--Schmidt kernel transport scaled by
  `√(J_μ(g, x)) * √(J_μ(g, y))`.
* `MeasureTheory.intOriginProjKernel`: rank-one projection kernel supported at `(0, 0) ∈ ℤ × ℤ`.

## Main results

* `MeasureTheory.pushforwardJacobian_eq_toReal_rnDeriv`,
  `MeasureTheory.ofReal_pushforwardJacobian_ae`, `MeasureTheory.pushforwardJacobian_pos_ae`,
  `MeasureTheory.pushforwardJacobian_one_ae`, `MeasureTheory.pushforwardJacobian_of_invariant_ae`,
  `MeasureTheory.pushforwardJacobian_mul_ae`, `MeasureTheory.pushforwardJacobian_mul_inv_ae`,
  `MeasureTheory.pushforwardJacobian_comp_smul_mul_inv_ae`: the real-valued forward pushforward
  Jacobian and its cocycle and inversion calculus.
* `MeasureTheory.lintegral_ofReal_pushforwardJacobian_mul`,
  `MeasureTheory.integrable_pushforwardJacobian_smul_iff`,
  `MeasureTheory.integral_pushforwardJacobian_smul`: equivariant Lebesgue and Bochner
  change-of-variables formulas via `pushforwardJacobian`.
* `MeasureTheory.eLpNorm_sqrt_pushforwardJacobian_smul`,
  `MeasureTheory.memLp_two_sqrt_pushforwardJacobian_smul`, `MeasureTheory.coeFn_koopmanUnitary`,
  `MeasureTheory.inner_koopmanUnitary`, `MeasureTheory.koopmanUnitary_one`,
  `MeasureTheory.koopmanUnitary_mul_apply`, `MeasureTheory.koopmanUnitary_mul`,
  `MeasureTheory.koopmanUnitary_symm`, `MeasureTheory.koopmanUnitary_inv_apply_self`,
  `MeasureTheory.koopmanUnitary_apply_inv_self`, `MeasureTheory.adjoint_koopmanUnitary`,
  `MeasureTheory.coeFn_koopmanUnitary_of_invariant`: the Mackey--Zimmer Koopman unitary
  representation on `Lp 𝕜 2 μ`.
* `MeasureTheory.instMeasurableConstSMulProd`, `MeasureTheory.instIsSMulQuasiInvariantProd`,
  `MeasureTheory.smulRNCocycle_prod_ae`, `MeasureTheory.pushforwardJacobian_prod_ae`: diagonal
  product quasi-invariance and cocycle factorization.
* `MeasureTheory.eLpNorm_transportedKernel_eq`, `MeasureTheory.memLp_two_transportedKernel`,
  `MeasureTheory.toLp_transportedKernel`, `MeasureTheory.regularKernelCLM_transportedKernel`:
  equivariant Hilbert--Schmidt kernel transport and operator conjugation by `koopmanUnitary`.
* `MeasureTheory.not_smulInvariantMeasure_intGeomMeasure`,
  `MeasureTheory.pushforwardJacobian_intGeomMeasure_ofAdd_one_at_one`,
  `MeasureTheory.koopmanUnitary_intGeomMeasure_ofAdd_one_ne_refl`,
  `MeasureTheory.exists_koopmanUnitary_intGeomMeasure_ne_refl`,
  `MeasureTheory.memLp_two_intOriginProjKernel`,
  `MeasureTheory.transportedKernel_intOriginProjKernel_at_one`,
  `MeasureTheory.regularKernelCLM_intOriginProjKernel_ne_zero`,
  `MeasureTheory.regularKernelCLM_transportedKernel_intOriginProjKernel_ne_self`,
  `MeasureTheory.regularKernelCLM_transportedKernel_intOriginProjKernel`: concrete
  non-measure-preserving Koopman and kernel-conjugation witnesses on `(ℤ, intGeomMeasure)`.

## References

* G. W. Mackey, *Induced Representations of Locally Compact Groups I*, Annals of Mathematics
  55 (1952), 101–139, doi:10.2307/1969423.
* R. J. Zimmer, *Ergodic Theory and Semisimple Groups*, Monographs in Mathematics 81,
  Birkhäuser, Basel (1984), doi:10.1007/978-1-4684-9488-4.
* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs 11, Cambridge University Press, Cambridge (2008), doi:10.1017/cbo9780511542749.
-/

public section

open Function Set Filter
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Forward pushforward Jacobian and change-of-variables calculus -/

section PushforwardJacobianDefs

variable {G X : Type*} [Inv G] [SMul G X] [MeasurableSpace X]

/-- The real-valued forward pushforward Jacobian $J_\mu(g, x) = \frac{d(g_\# \mu)}{d\mu}(x)$
of a measure `μ : Measure X` under `g : G`, defined as `(smulRNCocycle μ g⁻¹ x).toReal`. -/
noncomputable def pushforwardJacobian (μ : Measure X) (g : G) (x : X) : ℝ :=
  (smulRNCocycle μ g⁻¹ x).toReal

/-- Pointwise evaluation of `MeasureTheory.pushforwardJacobian`. -/
@[simp, grind =]
theorem pushforwardJacobian_apply (μ : Measure X) (g : G) (x : X) :
    pushforwardJacobian μ g x = (smulRNCocycle μ g⁻¹ x).toReal := by
  rw [pushforwardJacobian]

/-- Definitional equation for `MeasureTheory.pushforwardJacobian`. -/
theorem pushforwardJacobian_def (μ : Measure X) (g : G) :
    pushforwardJacobian μ g = fun x ↦ (smulRNCocycle μ g⁻¹ x).toReal := by
  ext x
  exact pushforwardJacobian_apply μ g x

/-- `MeasureTheory.pushforwardJacobian μ g` is measurable on `X`. -/
@[fun_prop]
theorem measurable_pushforwardJacobian (μ : Measure X) (g : G) :
    Measurable (pushforwardJacobian μ g) := by
  rw [pushforwardJacobian_def]
  exact (measurable_smulRNCocycle μ g⁻¹).ennreal_toReal

/-- `MeasureTheory.pushforwardJacobian μ g x` is nonnegative everywhere. -/
theorem pushforwardJacobian_nonneg (μ : Measure X) (g : G) (x : X) :
    0 ≤ pushforwardJacobian μ g x := by
  rw [pushforwardJacobian_apply]
  exact ENNReal.toReal_nonneg

end PushforwardJacobianDefs

section InvolutiveInvJacobian

variable {G X : Type*} [InvolutiveInv G] [SMul G X] [MeasurableSpace X]

/-- `pushforwardJacobian μ g x` equals the `toReal` projection of the forward pushforward
Radon--Nikodym derivative `(Measure.map (g • ·) μ).rnDeriv μ x`. -/
theorem pushforwardJacobian_eq_toReal_rnDeriv (μ : Measure X) (g : G) (x : X) :
    pushforwardJacobian μ g x = ((Measure.map (g • ·) μ).rnDeriv μ x).toReal := by
  rw [pushforwardJacobian_apply, smulRNCocycle_apply, inv_inv]

end InvolutiveInvJacobian

section SigmaFiniteJacobian

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]

/-- Identity normalization: on a $\sigma$-finite space, `pushforwardJacobian μ 1 =ᵐ[μ] 1`. -/
theorem pushforwardJacobian_one_ae (μ : Measure X) [SigmaFinite μ] :
    pushforwardJacobian μ (1 : G) =ᵐ[μ] 1 :=
  (smulRNCocycle_one (G := G) μ).mono fun x hx ↦ by
    rw [pushforwardJacobian_apply μ (1 : G) x, inv_one, hx, Pi.one_apply, Pi.one_apply,
      ENNReal.toReal_one]

section MeasurableAction

variable [MeasurableConstSMul G X]

/-- On a $\sigma$-finite space with a measurable `G`-action, embedding `pushforwardJacobian μ g`
back into `ℝ≥0∞` via `ENNReal.ofReal` recovers `smulRNCocycle μ g⁻¹` `μ`-almost everywhere. -/
theorem ofReal_pushforwardJacobian_ae (μ : Measure X) [SigmaFinite μ] (g : G) :
    (fun x ↦ ENNReal.ofReal (pushforwardJacobian μ g x)) =ᵐ[μ] smulRNCocycle μ g⁻¹ :=
  (smulRNCocycle_ne_top_ae μ g⁻¹).mono fun x hx ↦ by
    dsimp only
    rw [pushforwardJacobian_apply μ g x, ENNReal.ofReal_toReal hx]

/-- For a `G`-invariant $\sigma$-finite measure `μ`, `pushforwardJacobian μ g =ᵐ[μ] 1`. -/
theorem pushforwardJacobian_of_invariant_ae (μ : Measure X) [SigmaFinite μ]
    [SMulInvariantMeasure G X μ] (g : G) :
    pushforwardJacobian μ g =ᵐ[μ] 1 :=
  ((smulInvariantMeasure_iff_smulRNCocycle_ae_eq_one (G := G) μ).mp inferInstance g⁻¹).mono
    fun x hx ↦ by
      rw [pushforwardJacobian_apply μ g x, hx, Pi.one_apply, Pi.one_apply, ENNReal.toReal_one]

end MeasurableAction

section QuasiInvariantJacobian

variable [MeasurableConstSMul G X] (μ : Measure X) [SigmaFinite μ] [IsSMulQuasiInvariant G X μ]

/-- Strict positivity: `0 < pushforwardJacobian μ g x` for `μ`-almost every `x : X`. -/
theorem pushforwardJacobian_pos_ae (g : G) :
    ∀ᵐ x ∂μ, 0 < pushforwardJacobian μ g x :=
  (smulRNCocycle_pos_and_lt_top_ae μ g⁻¹).mono fun x hx ↦ by
    rw [pushforwardJacobian_apply μ g x]
    exact ENNReal.toReal_pos hx.1.ne' hx.2.ne

/-- **Forward chain cocycle law** for `pushforwardJacobian`:
`pushforwardJacobian μ (g₁ * g₂) =ᵐ[μ] fun x ↦ pushforwardJacobian μ g₁ x *
pushforwardJacobian μ g₂ (g₁⁻¹ • x)`. -/
theorem pushforwardJacobian_mul_ae (g₁ g₂ : G) :
    pushforwardJacobian μ (g₁ * g₂) =ᵐ[μ]
      fun x ↦ pushforwardJacobian μ g₁ x * pushforwardJacobian μ g₂ (g₁⁻¹ • x) := by
  have hmul : smulRNCocycle μ (g₁ * g₂)⁻¹ =ᵐ[μ]
      fun x ↦ smulRNCocycle μ g₂⁻¹ (g₁⁻¹ • x) * smulRNCocycle μ g₁⁻¹ x := by
    simpa only [mul_inv_rev] using smulRNCocycle_mul μ g₂⁻¹ g₁⁻¹
  filter_upwards [hmul] with x hx
  simp only [pushforwardJacobian_apply, hx, ENNReal.toReal_mul, mul_comm]

/-- Forward inversion law:
`(fun x ↦ pushforwardJacobian μ g x * pushforwardJacobian μ g⁻¹ (g⁻¹ • x)) =ᵐ[μ] 1`. -/
theorem pushforwardJacobian_mul_inv_ae (g : G) :
    (fun x ↦ pushforwardJacobian μ g x * pushforwardJacobian μ g⁻¹ (g⁻¹ • x)) =ᵐ[μ] 1 := by
  refine (pushforwardJacobian_mul_ae μ g g⁻¹).symm.trans ?_
  simpa only [mul_inv_cancel] using pushforwardJacobian_one_ae (G := G) μ

/-- Translated inversion law:
`(fun y ↦ pushforwardJacobian μ g (g • y) * pushforwardJacobian μ g⁻¹ y) =ᵐ[μ] 1`. -/
theorem pushforwardJacobian_comp_smul_mul_inv_ae (g : G) :
    (fun y ↦ pushforwardJacobian μ g (g • y) * pushforwardJacobian μ g⁻¹ y) =ᵐ[μ] 1 := by
  have h := (pushforwardJacobian_mul_ae μ g⁻¹ g).symm.trans
    (by simpa only [inv_mul_cancel] using pushforwardJacobian_one_ae (G := G) μ)
  exact h.mono fun y hy ↦ by simpa only [inv_inv, mul_comm] using hy

/-- Equivariant lower Lebesgue change-of-variables formula via `pushforwardJacobian`: for any
`AEMeasurable` function `f : X → ℝ≥0∞`,
`∫⁻ x, ENNReal.ofReal (pushforwardJacobian μ g x) * f (g⁻¹ • x) ∂μ = ∫⁻ x, f x ∂μ`. -/
theorem lintegral_ofReal_pushforwardJacobian_mul (g : G) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (pushforwardJacobian μ g x) * f (g⁻¹ • x) ∂μ = ∫⁻ x, f x ∂μ := by
  have hf_inv : AEMeasurable (fun y ↦ f (g⁻¹ • y)) μ :=
    hf.comp_quasiMeasurePreserving (IsSMulQuasiInvariant.quasiMeasurePreserving_smul μ g⁻¹)
  have hcongr : (fun x ↦ ENNReal.ofReal (pushforwardJacobian μ g x) * f (g⁻¹ • x)) =ᵐ[μ]
      fun x ↦ smulRNCocycle μ g⁻¹ x * f (g⁻¹ • x) :=
    (ofReal_pushforwardJacobian_ae μ g).mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx]
  rw [lintegral_congr_ae hcongr, ← lintegral_comp_smul₀ μ hf_inv g]
  simp only [inv_smul_smul]

private theorem integrable_pushforwardJacobian_smul_of_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : G) {f : X → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ pushforwardJacobian μ g x • f (g⁻¹ • x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ pushforwardJacobian μ g x • f (g⁻¹ • x)) μ :=
    (measurable_pushforwardJacobian μ g).aestronglyMeasurable.smul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (IsSMulQuasiInvariant.quasiMeasurePreserving_smul μ g⁻¹))
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have henorm : (fun x ↦ ‖pushforwardJacobian μ g x • f (g⁻¹ • x)‖ₑ) =
      fun x ↦ ENNReal.ofReal (pushforwardJacobian μ g x) * ‖f (g⁻¹ • x)‖ₑ := funext fun x ↦ by
    rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (pushforwardJacobian_nonneg μ g x)]
  rw [henorm, lintegral_ofReal_pushforwardJacobian_mul μ g hf.aestronglyMeasurable.eNorm]
  exact hf.hasFiniteIntegral

/-- Bochner integrability equivalence under `pushforwardJacobian`-weighted translation:
`Integrable (fun x ↦ pushforwardJacobian μ g x • f (g⁻¹ • x)) μ ↔ Integrable f μ`. -/
theorem integrable_pushforwardJacobian_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : G) {f : X → E} :
    Integrable (fun x ↦ pushforwardJacobian μ g x • f (g⁻¹ • x)) μ ↔ Integrable f μ := by
  refine ⟨fun hJf ↦ ?_, integrable_pushforwardJacobian_smul_of_integrable μ g⟩
  have hback := integrable_pushforwardJacobian_smul_of_integrable μ g⁻¹ hJf
  refine hback.congr ?_
  filter_upwards [pushforwardJacobian_comp_smul_mul_inv_ae μ g] with y hy
  rw [inv_inv, inv_smul_smul, smul_smul, mul_comm, hy, Pi.one_apply, one_smul]

/-- Equivariant Bochner change-of-variables formula via `pushforwardJacobian`: for any real normed
space `E` and any function `f : X → E`,
`∫ x, pushforwardJacobian μ g x • f (g⁻¹ • x) ∂μ = ∫ x, f x ∂μ`. -/
theorem integral_pushforwardJacobian_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : G) (f : X → E) :
    ∫ x, pushforwardJacobian μ g x • f (g⁻¹ • x) ∂μ = ∫ x, f x ∂μ := by
  have h := integral_comp_smul_eq_nnreal_smul μ (fun y ↦ f (g⁻¹ • y)) g
  simp only [inv_smul_smul, smulNNRNCocycle_apply] at h
  simp only [pushforwardJacobian_apply]
  exact h.symm

end QuasiInvariantJacobian

end SigmaFiniteJacobian

/-! ### Section 2: Mackey--Zimmer Koopman unitary representation on `Lp 𝕜 2 μ` -/

section KoopmanMeasurability

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
  (μ : Measure X) [IsSMulQuasiInvariant G X μ]

private theorem aestronglyMeasurable_sqrt_pushforwardJacobian_smul_of {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : G) {f : X → E}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable
      (fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x)) μ :=
  (measurable_pushforwardJacobian μ g).sqrt.aestronglyMeasurable.smul
    (hf.comp_quasiMeasurePreserving (IsSMulQuasiInvariant.quasiMeasurePreserving_smul μ g⁻¹))

end KoopmanMeasurability

section KoopmanNorm

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
  (μ : Measure X) [SigmaFinite μ] [IsSMulQuasiInvariant G X μ]

private theorem aestronglyMeasurable_sqrt_pushforwardJacobian_smul_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : G) {f : X → E} :
    AEStronglyMeasurable
      (fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x)) μ ↔
      AEStronglyMeasurable f μ := by
  refine ⟨fun hTf ↦ ?_, aestronglyMeasurable_sqrt_pushforwardJacobian_smul_of μ g⟩
  refine (aestronglyMeasurable_sqrt_pushforwardJacobian_smul_of μ g⁻¹ hTf).congr ?_
  filter_upwards [pushforwardJacobian_comp_smul_mul_inv_ae μ g] with y hy
  rw [inv_inv, inv_smul_smul, smul_smul,
    ← Real.sqrt_mul (pushforwardJacobian_nonneg μ g⁻¹ y), mul_comm, hy, Pi.one_apply,
    Real.sqrt_one, one_smul]

/-- Scaling precomposition along `(g⁻¹ • ·)` by `Real.sqrt (pushforwardJacobian μ g x)` preserves
the extended `L²` seminorm `eLpNorm · 2 μ` for every `f : X → E`. -/
theorem eLpNorm_sqrt_pushforwardJacobian_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : G) (f : X → E) :
    eLpNorm (fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x)) 2 μ =
      eLpNorm f 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · have hTf : AEStronglyMeasurable
        (fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x)) μ :=
      aestronglyMeasurable_sqrt_pushforwardJacobian_smul_of μ g hf
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hTf,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf, h2]
    congr 1
    have hpt : (fun x ↦ ‖(Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x)‖ₑ ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal (pushforwardJacobian μ g x) * ‖f (g⁻¹ • x)‖ₑ ^ (2 : ℝ) := by
      ext x
      have hsq : ENNReal.ofReal (Real.sqrt (pushforwardJacobian μ g x)) ^ (2 : ℝ) =
          ENNReal.ofReal (pushforwardJacobian μ g x) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, Real.sq_sqrt (pushforwardJacobian_nonneg μ g x)]
      rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hsq]
    rw [hpt]
    exact lintegral_ofReal_pushforwardJacobian_mul μ g (hf.eNorm.pow_const (2 : ℝ))
  · have hTf : ¬ AEStronglyMeasurable
        (fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x)) μ :=
      fun h ↦ hf ((aestronglyMeasurable_sqrt_pushforwardJacobian_smul_iff μ g).mp h)
    rw [eLpNorm_of_not_aestronglyMeasurable hTf, eLpNorm_of_not_aestronglyMeasurable hf]

/-- Scaling precomposition along `(g⁻¹ • ·)` by `Real.sqrt (pushforwardJacobian μ g x)` preserves
`MemLp · 2 μ`. -/
theorem memLp_two_sqrt_pushforwardJacobian_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : G) {f : X → E} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x)) 2 μ := by
  rwa [memLp_iff, eLpNorm_sqrt_pushforwardJacobian_smul μ g f, ← memLp_iff]

end KoopmanNorm

section KoopmanUnitary

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

private noncomputable def koopmanUnitaryFun (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) (f : Lp 𝕜 2 μ) :
    Lp 𝕜 2 μ :=
  (memLp_two_sqrt_pushforwardJacobian_smul μ g (Lp.memLp f)).toLp
    (fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x))

private theorem coeFn_koopmanUnitaryFun {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) (f : Lp 𝕜 2 μ) :
    ⇑(koopmanUnitaryFun 𝕜 μ g f) =ᵐ[μ]
      fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x) :=
  MemLp.coeFn_toLp _

private theorem koopmanUnitaryFun_one {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (f : Lp 𝕜 2 μ) :
    koopmanUnitaryFun 𝕜 μ (1 : G) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_koopmanUnitaryFun μ (1 : G) f, pushforwardJacobian_one_ae (G := G) μ] with
    x hx h1
  rw [hx, h1, Pi.one_apply, Real.sqrt_one, inv_one, one_smul, one_smul]

private theorem koopmanUnitaryFun_mul {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g₁ g₂ : G) (f : Lp 𝕜 2 μ) :
    koopmanUnitaryFun 𝕜 μ (g₁ * g₂) f =
      koopmanUnitaryFun 𝕜 μ g₁ (koopmanUnitaryFun 𝕜 μ g₂ f) := by
  apply Lp.ext
  have h₂ := (coeFn_koopmanUnitaryFun μ g₂ f).comp_tendsto
    (IsSMulQuasiInvariant.tendsto_smul_ae g₁⁻¹)
  filter_upwards [coeFn_koopmanUnitaryFun μ (g₁ * g₂) f,
    coeFn_koopmanUnitaryFun μ g₁ (koopmanUnitaryFun 𝕜 μ g₂ f), h₂,
    pushforwardJacobian_mul_ae μ g₁ g₂] with x h12 h1 hx2 hjac
  dsimp only [Function.comp_def] at hx2
  rw [h12, h1, hx2, hjac, Real.sqrt_mul (pushforwardJacobian_nonneg μ g₁ x), mul_inv_rev,
    mul_smul, mul_smul]

/-- The **Mackey--Zimmer quasi-regular Koopman unitary operator** on `Lp 𝕜 2 μ` associated to
`g : G` acting measurably on a $\sigma$-finite `G`-quasi-invariant space `(X, μ)`, acting almost
everywhere by `(U_g f)(x) = √(J_μ(g, x)) • f(g⁻¹ • x)`. -/
noncomputable def koopmanUnitary (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toFun := koopmanUnitaryFun 𝕜 μ g
  invFun := koopmanUnitaryFun 𝕜 μ g⁻¹
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [coeFn_koopmanUnitaryFun μ g (f₁ + f₂),
      Lp.coeFn_add (koopmanUnitaryFun 𝕜 μ g f₁) (koopmanUnitaryFun 𝕜 μ g f₂),
      coeFn_koopmanUnitaryFun μ g f₁, coeFn_koopmanUnitaryFun μ g f₂,
      (Lp.coeFn_add f₁ f₂).comp_tendsto (IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹)] with
      x hsum hadd hf₁ hf₂ hpull
    dsimp only [Function.comp_def] at hpull
    rw [hsum, hadd, Pi.add_apply, hf₁, hf₂, hpull, Pi.add_apply, smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [coeFn_koopmanUnitaryFun μ g (c • f),
      Lp.coeFn_smul c (koopmanUnitaryFun 𝕜 μ g f), coeFn_koopmanUnitaryFun μ g f,
      (Lp.coeFn_smul c f).comp_tendsto (IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹)] with
      x hcf hsmul hf hpull
    dsimp only [Function.comp_def] at hpull
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hpull, Pi.smul_apply, smul_comm]
  left_inv f := by
    rw [← koopmanUnitaryFun_mul, inv_mul_cancel, koopmanUnitaryFun_one]
  right_inv f := by
    rw [← koopmanUnitaryFun_mul, mul_inv_cancel, koopmanUnitaryFun_one]
  norm_map' f := by
    change ‖koopmanUnitaryFun 𝕜 μ g f‖ = ‖f‖
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_koopmanUnitaryFun μ g f),
      eLpNorm_sqrt_pushforwardJacobian_smul, Lp.norm_def]

/-- Pointwise `μ`-almost-everywhere formula for `MeasureTheory.koopmanUnitary`:
`(koopmanUnitary 𝕜 μ g f) x = √(pushforwardJacobian μ g x) • f (g⁻¹ • x)`. -/
theorem coeFn_koopmanUnitary {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) (f : Lp 𝕜 2 μ) :
    ⇑(koopmanUnitary 𝕜 μ g f) =ᵐ[μ]
      fun x ↦ (Real.sqrt (pushforwardJacobian μ g x) : ℝ) • f (g⁻¹ • x) :=
  coeFn_koopmanUnitaryFun μ g f

/-- `MeasureTheory.koopmanUnitary` preserves the `L²` inner product. -/
theorem inner_koopmanUnitary {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) (f h : Lp 𝕜 2 μ) :
    ⟪koopmanUnitary 𝕜 μ g f, koopmanUnitary 𝕜 μ g h⟫_𝕜 = ⟪f, h⟫_𝕜 :=
  (koopmanUnitary 𝕜 μ g).inner_map_map f h

/-- Identity representation law: `koopmanUnitary 𝕜 μ 1` is the identity isometric equivalence. -/
@[simp]
theorem koopmanUnitary_one (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] :
    koopmanUnitary 𝕜 μ (1 : G) = LinearIsometryEquiv.refl 𝕜 (Lp 𝕜 2 μ) :=
  LinearIsometryEquiv.ext (koopmanUnitaryFun_one μ)

/-- Pointwise covariant group representation law for `MeasureTheory.koopmanUnitary`. -/
@[simp, grind =]
theorem koopmanUnitary_mul_apply {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g₁ g₂ : G) (f : Lp 𝕜 2 μ) :
    koopmanUnitary 𝕜 μ (g₁ * g₂) f = koopmanUnitary 𝕜 μ g₁ (koopmanUnitary 𝕜 μ g₂ f) :=
  koopmanUnitaryFun_mul μ g₁ g₂ f

/-- Bundled equivalence composition law for `MeasureTheory.koopmanUnitary`. -/
theorem koopmanUnitary_mul (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g₁ g₂ : G) :
    koopmanUnitary 𝕜 μ (g₁ * g₂) = (koopmanUnitary 𝕜 μ g₂).trans (koopmanUnitary 𝕜 μ g₁) :=
  LinearIsometryEquiv.ext (koopmanUnitary_mul_apply μ g₁ g₂)

/-- The inverse equivalence `(koopmanUnitary 𝕜 μ g).symm` is `koopmanUnitary 𝕜 μ g⁻¹`. -/
@[simp]
theorem koopmanUnitary_symm (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) :
    (koopmanUnitary 𝕜 μ g).symm = koopmanUnitary 𝕜 μ g⁻¹ := by
  ext f
  rw [koopmanUnitary, koopmanUnitary]
  rfl

/-- Left cancellation: `koopmanUnitary 𝕜 μ g⁻¹ (koopmanUnitary 𝕜 μ g f) = f`. -/
@[simp]
theorem koopmanUnitary_inv_apply_self {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) (f : Lp 𝕜 2 μ) :
    koopmanUnitary 𝕜 μ g⁻¹ (koopmanUnitary 𝕜 μ g f) = f := by
  rw [← koopmanUnitary_symm]
  exact (koopmanUnitary 𝕜 μ g).symm_apply_apply f

/-- Right cancellation: `koopmanUnitary 𝕜 μ g (koopmanUnitary 𝕜 μ g⁻¹ f) = f`. -/
@[simp]
theorem koopmanUnitary_apply_inv_self {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) (f : Lp 𝕜 2 μ) :
    koopmanUnitary 𝕜 μ g (koopmanUnitary 𝕜 μ g⁻¹ f) = f := by
  rw [← koopmanUnitary_symm]
  exact (koopmanUnitary 𝕜 μ g).apply_symm_apply f

/-- The Hilbert-space adjoint of `(koopmanUnitary 𝕜 μ g).toLinearIsometry.toContinuousLinearMap`
is `(koopmanUnitary 𝕜 μ g⁻¹).toLinearIsometry.toContinuousLinearMap`. -/
@[simp]
theorem adjoint_koopmanUnitary (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [IsSMulQuasiInvariant G X μ] (g : G) :
    (koopmanUnitary 𝕜 μ g).toLinearIsometry.toContinuousLinearMap.adjoint =
      (koopmanUnitary 𝕜 μ g⁻¹).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right 𝕜 fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪u, koopmanUnitary 𝕜 μ g v⟫_𝕜 = ⟪koopmanUnitary 𝕜 μ g⁻¹ u, v⟫_𝕜
  rw [← inner_koopmanUnitary μ g (koopmanUnitary 𝕜 μ g⁻¹ u) v, koopmanUnitary_apply_inv_self]

/-- When `μ` is `G`-invariant, `MeasureTheory.koopmanUnitary` reduces `μ`-almost everywhere to
unweighted precomposition `fun x ↦ f (g⁻¹ • x)`. -/
theorem coeFn_koopmanUnitary_of_invariant {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [SigmaFinite μ]
    [SMulInvariantMeasure G X μ] (g : G) (f : Lp 𝕜 2 μ) :
    ⇑(koopmanUnitary 𝕜 μ g f) =ᵐ[μ] fun x ↦ f (g⁻¹ • x) := by
  filter_upwards [coeFn_koopmanUnitary μ g f, pushforwardJacobian_of_invariant_ae μ g] with
    x hx hjac
  rw [hx, hjac, Pi.one_apply, Real.sqrt_one, one_smul]

end KoopmanUnitary

/-! ### Section 3: Diagonal product quasi-invariance and Hilbert--Schmidt kernel conjugation -/

section DiagonalProduct

/-- Coordinatewise scalar multiplication on `X × Y` has measurable constant translations whenever
each factor does. -/
@[to_additive instMeasurableConstVAddProd
  /-- Coordinatewise vector addition on `X × Y` has measurable constant translations
  whenever each factor does. -/]
scoped instance instMeasurableConstSMulProd {M X Y : Type*} [SMul M X] [SMul M Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableConstSMul M X] [MeasurableConstSMul M Y] :
    MeasurableConstSMul M (X × Y) where
  measurable_const_smul c :=
    (measurable_fst.const_smul c).prodMk (measurable_snd.const_smul c)

open scoped MeasureTheory

/-- Diagonal scalar multiplication on `(X × Y, μ.prod ν)` is `M`-quasi-invariant whenever `μ` and
`ν` (`[SFinite ν]`) are `M`-quasi-invariant with measurable constant translations. -/
@[to_additive instIsVAddQuasiInvariantProd
  /-- Diagonal vector addition on `(X × Y, μ.prod ν)` is `M`-quasi-invariant whenever `μ` and `ν`
  (`[SFinite ν]`) are `M`-quasi-invariant with measurable constant translations. -/]
instance instIsSMulQuasiInvariantProd {M X Y : Type*} [SMul M X] [SMul M Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableConstSMul M X] [MeasurableConstSMul M Y] {μ : Measure X}
    {ν : Measure Y} [SFinite ν] [IsSMulQuasiInvariant M X μ] [IsSMulQuasiInvariant M Y ν] :
    IsSMulQuasiInvariant M (X × Y) (μ.prod ν) where
  measure_preimage_smul_of_null c s hs h0 := by
    have hs_pre : MeasurableSet ((c • ·) ⁻¹' s) := hs.preimage (measurable_const_smul c)
    rw [Measure.prod_apply hs, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at h0
    have hshift : ∀ᵐ x ∂μ, ν (Prod.mk (c • x) ⁻¹' s) = 0 :=
      (IsSMulQuasiInvariant.tendsto_smul_ae c).eventually h0
    rw [Measure.prod_apply hs_pre, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs_pre)]
    exact hshift.mono fun x hx ↦
      IsSMulQuasiInvariant.measure_preimage_smul_of_null c (hs.preimage measurable_prodMk_left) hx

section ProdCocycle

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y] [MulAction G X]
  [MulAction G Y] [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
  (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
  [IsSMulQuasiInvariant G X μ] [IsSMulQuasiInvariant G Y ν]

/-- On a diagonal product `(X × Y, μ.prod ν)` of $\sigma$-finite `G`-quasi-invariant spaces, the
Radon--Nikodym action cocycle factors `(μ.prod ν)`-almost everywhere as the product of the factor
cocycles. -/
@[to_additive vaddRNCocycle_prod_ae
  /-- On a diagonal product `(X × Y, μ.prod ν)` of $\sigma$-finite `G`-quasi-invariant spaces
  under an additive group action, `vaddRNCocycle` factors almost everywhere as the product of the
  factor cocycles. -/]
theorem smulRNCocycle_prod_ae (g : G) :
    smulRNCocycle (μ.prod ν) g =ᵐ[μ.prod ν]
      fun z ↦ smulRNCocycle μ g z.1 * smulRNCocycle ν g z.2 := by
  have hmap : Measure.map (g⁻¹ • ·) (μ.prod ν) =
      (μ.prod ν).withDensity (fun z ↦ smulRNCocycle μ g z.1 * smulRNCocycle ν g z.2) := by
    change Measure.map (Prod.map (g⁻¹ • ·) (g⁻¹ • ·)) (μ.prod ν) = _
    rw [← Measure.map_prod_map μ ν (measurable_const_smul g⁻¹) (measurable_const_smul g⁻¹),
      ← withDensity_smulRNCocycle μ g, ← withDensity_smulRNCocycle ν g,
      prod_withDensity (measurable_smulRNCocycle μ g) (measurable_smulRNCocycle ν g)]
  rw [smulRNCocycle_def, hmap]
  exact Measure.rnDeriv_withDensity (μ.prod ν)
    (((measurable_smulRNCocycle μ g).comp measurable_fst).mul
      ((measurable_smulRNCocycle ν g).comp measurable_snd))

/-- Factorization of `pushforwardJacobian` on `(X × Y, μ.prod ν)`:
`pushforwardJacobian (μ.prod ν) g =ᵐ[μ.prod ν] fun z ↦ pushforwardJacobian μ g z.1 *
pushforwardJacobian ν g z.2`. -/
theorem pushforwardJacobian_prod_ae (g : G) :
    pushforwardJacobian (μ.prod ν) g =ᵐ[μ.prod ν]
      fun z ↦ pushforwardJacobian μ g z.1 * pushforwardJacobian ν g z.2 :=
  (smulRNCocycle_prod_ae μ ν g⁻¹).mono fun z hz ↦ by
    simp only [pushforwardJacobian_apply, hz, ENNReal.toReal_mul]

end ProdCocycle

end DiagonalProduct

section TransportedKernel

section TransportedKernelDefs

variable {G X 𝕜 : Type*} [Inv G] [SMul G X] [MeasurableSpace X] [SMul ℝ 𝕜]

/-- The equivariantly transported integral kernel
$(g \cdot K)(x, y) := \sqrt{J_\mu(g, x)}\,\sqrt{J_\mu(g, y)} \, K(g^{-1} \cdot x, g^{-1} \cdot y)$
associated to `K : X → X → 𝕜`, `μ : Measure X`, and `g : G`. -/
noncomputable def transportedKernel (μ : Measure X) (g : G) (K : X → X → 𝕜) (x y : X) : 𝕜 :=
  (Real.sqrt (pushforwardJacobian μ g x) * Real.sqrt (pushforwardJacobian μ g y)) •
    K (g⁻¹ • x) (g⁻¹ • y)

/-- Pointwise evaluation of `MeasureTheory.transportedKernel`. -/
@[simp, grind =]
theorem transportedKernel_apply (μ : Measure X) (g : G) (K : X → X → 𝕜) (x y : X) :
    transportedKernel μ g K x y =
      (Real.sqrt (pushforwardJacobian μ g x) * Real.sqrt (pushforwardJacobian μ g y)) •
        K (g⁻¹ • x) (g⁻¹ • y) := by
  rw [transportedKernel]

/-- Definitional equation for `MeasureTheory.transportedKernel`. -/
theorem transportedKernel_def (μ : Measure X) (g : G) (K : X → X → 𝕜) :
    transportedKernel μ g K = fun x y ↦
      (Real.sqrt (pushforwardJacobian μ g x) * Real.sqrt (pushforwardJacobian μ g y)) •
        K (g⁻¹ • x) (g⁻¹ • y) := by
  ext x y
  exact transportedKernel_apply μ g K x y

end TransportedKernelDefs

section TransportedKernelConjugation

variable {G X 𝕜 : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] (μ : Measure X) [SigmaFinite μ] [IsSMulQuasiInvariant G X μ]

private theorem uncurry_transportedKernel_ae_eq (g : G) (K : X → X → 𝕜) :
    uncurry (transportedKernel μ g K) =ᵐ[μ.prod μ]
      fun z ↦ (Real.sqrt (pushforwardJacobian (μ.prod μ) g z) : ℝ) • uncurry K (g⁻¹ • z) :=
  (pushforwardJacobian_prod_ae μ μ g).mono fun z hz ↦ by
    dsimp only at hz ⊢
    rw [uncurry_apply_pair, transportedKernel_apply, hz,
      Real.sqrt_mul (pushforwardJacobian_nonneg μ g z.1)]
    rfl

/-- Equivariant kernel transport preserves the Hilbert--Schmidt `L²(μ.prod μ)` extended norm. -/
theorem eLpNorm_transportedKernel_eq (g : G) (K : X → X → 𝕜) :
    eLpNorm (uncurry (transportedKernel μ g K)) 2 (μ.prod μ) =
      eLpNorm (uncurry K) 2 (μ.prod μ) := by
  rw [eLpNorm_congr_ae (uncurry_transportedKernel_ae_eq μ g K),
    eLpNorm_sqrt_pushforwardJacobian_smul]

/-- Equivariant kernel transport preserves Hilbert--Schmidt `MemLp · 2 (μ.prod μ)` membership. -/
theorem memLp_two_transportedKernel (g : G) {K : X → X → 𝕜}
    (hK : MemLp (uncurry K) 2 (μ.prod μ)) :
    MemLp (uncurry (transportedKernel μ g K)) 2 (μ.prod μ) :=
  (memLp_two_sqrt_pushforwardJacobian_smul (μ.prod μ) g hK).ae_eq
    (uncurry_transportedKernel_ae_eq μ g K).symm

/-- In `Lp 𝕜 2 (μ.prod μ)`, `transportedKernel μ g K` coincides with the diagonal Koopman unitary
image `koopmanUnitary 𝕜 (μ.prod μ) g (hK.toLp (uncurry K))`. -/
theorem toLp_transportedKernel (g : G) {K : X → X → 𝕜} (hK : MemLp (uncurry K) 2 (μ.prod μ)) :
    (memLp_two_transportedKernel μ g hK).toLp (uncurry (transportedKernel μ g K)) =
      koopmanUnitary 𝕜 (μ.prod μ) g (hK.toLp (uncurry K)) := by
  apply Lp.ext
  filter_upwards [(memLp_two_transportedKernel μ g hK).coeFn_toLp,
    coeFn_koopmanUnitary (μ.prod μ) g (hK.toLp (uncurry K)),
    hK.coeFn_toLp.comp_tendsto (IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹),
    uncurry_transportedKernel_ae_eq μ g K] with z hL hR hKpull htrans
  dsimp only [Function.comp_def] at hKpull
  rw [hL, hR, hKpull, htrans]

/-- **Hilbert--Schmidt integral operator conjugation identity**: for any `K ∈ L²(μ.prod μ)` on a
$\sigma$-finite `G`-quasi-invariant space `(X, μ)`, the integral operator with kernel
`transportedKernel μ g K` equals `U_g ∘L T_K ∘L U_g⁻¹`, where `U_g = koopmanUnitary 𝕜 μ g`. -/
theorem regularKernelCLM_transportedKernel (g : G) {K : X → X → 𝕜}
    (hK : MemLp (uncurry K) 2 (μ.prod μ)) :
    regularKernelCLM (transportedKernel μ g K) 2
      (isRegularKernelLp_two_of_memLp (memLp_two_transportedKernel μ g hK)) =
    (koopmanUnitary 𝕜 μ g).toLinearIsometry.toContinuousLinearMap ∘L
      regularKernelCLM K 2 (isRegularKernelLp_two_of_memLp hK) ∘L
      (koopmanUnitary 𝕜 μ g).symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ (regularKernelCLM_eq_iff _).mpr ?_
  rw [koopmanUnitary_symm]
  -- Step 1: express `w = U_{g⁻¹} u` and pullback `v = T_K w` along `g⁻¹ • ·`.
  let w : Lp 𝕜 2 μ := koopmanUnitary 𝕜 μ g⁻¹ u
  let v : Lp 𝕜 2 μ := regularKernelCLM K 2 (isRegularKernelLp_two_of_memLp hK) w
  have hw : ⇑w =ᵐ[μ] fun s ↦ (Real.sqrt (pushforwardJacobian μ g⁻¹ s) : ℝ) • u (g • s) := by
    simpa only [w, inv_inv] using coeFn_koopmanUnitary μ g⁻¹ u
  have hv_pull : (fun x ↦ v (g⁻¹ • x)) =ᵐ[μ]
      fun x ↦ ∫ s, K (g⁻¹ • x) s * w s ∂μ :=
    (coeFn_regularKernelCLM (isRegularKernelLp_two_of_memLp hK) w).comp_tendsto
      (IsSMulQuasiInvariant.tendsto_smul_ae g⁻¹)
  filter_upwards [coeFn_koopmanUnitary μ g v, hv_pull] with x hUv hvx
  change ∫ y, transportedKernel μ g K x y * u y ∂μ = (koopmanUnitary 𝕜 μ g v) x
  rw [hUv, hvx]
  -- Step 2: substitute `w` and change variables via `integral_pushforwardJacobian_smul`.
  have hw_congr : ∫ s, K (g⁻¹ • x) s * w s ∂μ =
      ∫ s, K (g⁻¹ • x) s * ((Real.sqrt (pushforwardJacobian μ g⁻¹ s) : ℝ) • u (g • s)) ∂μ :=
    integral_congr_ae (hw.mono fun s hs ↦ by dsimp only; rw [hs])
  rw [hw_congr, ← integral_pushforwardJacobian_smul μ g
    (fun s ↦ K (g⁻¹ • x) s * ((Real.sqrt (pushforwardJacobian μ g⁻¹ s) : ℝ) • u (g • s))),
    ← integral_smul]
  -- Step 3: simplify `J(g, y) * √J(g⁻¹, g⁻¹ • y) = √J(g, y)` almost everywhere.
  refine integral_congr_ae ?_
  filter_upwards [pushforwardJacobian_mul_inv_ae μ g] with y hy
  have hscalar : pushforwardJacobian μ g y * Real.sqrt (pushforwardJacobian μ g⁻¹ (g⁻¹ • y)) =
      Real.sqrt (pushforwardJacobian μ g y) := by
    calc
      pushforwardJacobian μ g y * Real.sqrt (pushforwardJacobian μ g⁻¹ (g⁻¹ • y))
        = (Real.sqrt (pushforwardJacobian μ g y) * Real.sqrt (pushforwardJacobian μ g y)) *
            Real.sqrt (pushforwardJacobian μ g⁻¹ (g⁻¹ • y)) := by
          rw [Real.mul_self_sqrt (pushforwardJacobian_nonneg μ g y)]
      _ = Real.sqrt (pushforwardJacobian μ g y) *
            Real.sqrt (pushforwardJacobian μ g y * pushforwardJacobian μ g⁻¹ (g⁻¹ • y)) := by
          rw [mul_assoc, ← Real.sqrt_mul (pushforwardJacobian_nonneg μ g y)]
      _ = Real.sqrt (pushforwardJacobian μ g y) := by
          rw [hy, Pi.one_apply, Real.sqrt_one, mul_one]
  rw [smul_inv_smul, mul_smul_comm, smul_smul, smul_smul, mul_assoc, hscalar,
    transportedKernel_apply, smul_mul_assoc]

end TransportedKernelConjugation

end TransportedKernel

/-! ### Section 4: Concrete non-measure-preserving Koopman & kernel witnesses on `ℤ` -/

section IntGeomWitnesses

/-- Transport `MeasurableConstVAdd M X` to `MeasurableConstSMul (Multiplicative M) X`. -/
local instance instMeasurableConstSMulMultiplicative {M X : Type*} [VAdd M X] [MeasurableSpace X]
    [MeasurableConstVAdd M X] :
    MeasurableConstSMul (Multiplicative M) X where
  measurable_const_smul c := measurable_const_vadd (Multiplicative.toAdd c)

/-- Transport `IsVAddQuasiInvariant M X μ` to `IsSMulQuasiInvariant (Multiplicative M) X μ`. -/
local instance instIsSMulQuasiInvariantMultiplicative {M X : Type*} [VAdd M X] [MeasurableSpace X]
    {μ : Measure X} [IsVAddQuasiInvariant M X μ] :
    IsSMulQuasiInvariant (Multiplicative M) X μ where
  measure_preimage_smul_of_null c _ hs h0 :=
    IsVAddQuasiInvariant.measure_preimage_vadd_of_null (Multiplicative.toAdd c) hs h0

/-- `intGeomMeasure` on `ℤ` is **not** invariant under the translation action of
`Multiplicative ℤ` (even though it is finite and `Multiplicative ℤ`-quasi-invariant). -/
theorem not_smulInvariantMeasure_intGeomMeasure :
    ¬ SMulInvariantMeasure (Multiplicative ℤ) ℤ intGeomMeasure := by
  intro hinv
  exact not_vaddInvariantMeasure_intGeomMeasure
    ⟨fun c s hs ↦ hinv.measure_preimage_smul (Multiplicative.ofAdd c) hs⟩

private theorem eq_of_ae_eq_intGeomMeasure {α : Type*} {f g : ℤ → α}
    (h : f =ᵐ[intGeomMeasure] g) (n : ℤ) :
    f n = g n := by
  by_contra hne
  have h0 : intGeomMeasure {x : ℤ | f x ≠ g x} = 0 := mem_ae_iff.mp h
  have hle : intGeomMeasure ({n} : Set ℤ) ≤ intGeomMeasure {x : ℤ | f x ≠ g x} :=
    measure_mono (singleton_subset_iff.mpr hne)
  rw [h0, intGeomMeasure_singleton] at hle
  exact (not_lt_of_ge hle) (intGeomWeight_pos n)

private noncomputable def intOriginIndicatorLp : Lp ℝ 2 intGeomMeasure :=
  indicatorConstLp 2 (measurableSet_singleton (0 : ℤ)) (measure_ne_top intGeomMeasure {0}) (1 : ℝ)

private theorem intOriginIndicatorLp_apply (n : ℤ) :
    intOriginIndicatorLp n = ({0} : Set ℤ).indicator (fun _ ↦ (1 : ℝ)) n :=
  eq_of_ae_eq_intGeomMeasure indicatorConstLp_coeFn n

private theorem ofAdd_one_inv_smul_one :
    (Multiplicative.ofAdd (1 : ℤ))⁻¹ • (1 : ℤ) = 0 := by
  change (-1 : ℤ) + 1 = 0
  omega

/-- At `n = 1`, the forward pushforward Jacobian of `intGeomMeasure` under translation by
`Multiplicative.ofAdd 1` equals `2` (in particular, `≠ 1`). -/
theorem pushforwardJacobian_intGeomMeasure_ofAdd_one_at_one :
    pushforwardJacobian intGeomMeasure (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ) = 2 := by
  let g₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hmap := congrArg (fun ν : Measure ℤ ↦ ν ({1} : Set ℤ))
    (map_smul_eq_withDensity_smulRNCocycle intGeomMeasure g₀)
  rw [Measure.map_apply (measurable_const_smul g₀) (measurableSet_singleton 1),
    withDensity_apply _ (measurableSet_singleton 1), Measure.restrict_singleton,
    intGeomMeasure_singleton 1, intGeomWeight_one, lintegral_smul_measure,
    lintegral_dirac] at hmap
  have hpre : (g₀ • ·) ⁻¹' ({1} : Set ℤ) = {0} := by
    ext x
    change (1 : ℤ) + x = 1 ↔ x = 0
    omega
  rw [hpre, intGeomMeasure_singleton 0, intGeomWeight_zero, smul_eq_mul] at hmap
  have hcoc : smulRNCocycle intGeomMeasure g₀⁻¹ 1 = 2 := by
    have h2 := congrArg (fun z : ℝ≥0∞ ↦ 2 * z) hmap
    rw [mul_one, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at h2
    exact h2.symm
  rw [pushforwardJacobian_apply, hcoc]
  norm_num

/-- For `g = Multiplicative.ofAdd 1`, the Koopman unitary `koopmanUnitary ℝ intGeomMeasure g` on
`Lp ℝ 2 intGeomMeasure` is genuinely distinct from the identity equivalence. -/
theorem koopmanUnitary_intGeomMeasure_ofAdd_one_ne_refl :
    koopmanUnitary ℝ intGeomMeasure (Multiplicative.ofAdd (1 : ℤ)) ≠
      LinearIsometryEquiv.refl ℝ (Lp ℝ 2 intGeomMeasure) := by
  intro heq
  have hU_apply :
      koopmanUnitary ℝ intGeomMeasure (Multiplicative.ofAdd (1 : ℤ)) intOriginIndicatorLp =
        intOriginIndicatorLp :=
    congrArg (fun e : Lp ℝ 2 intGeomMeasure ≃ₗᵢ[ℝ] Lp ℝ 2 intGeomMeasure ↦ e intOriginIndicatorLp)
      heq
  have hU_pt := eq_of_ae_eq_intGeomMeasure
    (coeFn_koopmanUnitary intGeomMeasure (Multiplicative.ofAdd (1 : ℤ)) intOriginIndicatorLp) 1
  rw [hU_apply, intOriginIndicatorLp_apply 1,
    pushforwardJacobian_intGeomMeasure_ofAdd_one_at_one, ofAdd_one_inv_smul_one,
    intOriginIndicatorLp_apply 0] at hU_pt
  simp only [mem_singleton_iff, one_ne_zero, not_false_eq_true, indicator_of_notMem,
    indicator_of_mem, smul_eq_mul, mul_one] at hU_pt
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Non-vacuity witness on `(ℤ, intGeomMeasure)`: there exists `g : Multiplicative ℤ` for which
`koopmanUnitary ℝ intGeomMeasure g` is not the identity operator on `Lp ℝ 2 intGeomMeasure`. -/
theorem exists_koopmanUnitary_intGeomMeasure_ne_refl :
    ∃ g : Multiplicative ℤ,
      koopmanUnitary ℝ intGeomMeasure g ≠ LinearIsometryEquiv.refl ℝ (Lp ℝ 2 intGeomMeasure) :=
  ⟨Multiplicative.ofAdd 1, koopmanUnitary_intGeomMeasure_ofAdd_one_ne_refl⟩

/-- The rank-one projection kernel supported on `(0, 0) ∈ ℤ × ℤ`, taking value `1` at `(0, 0)` and
`0` elsewhere. -/
def intOriginProjKernel (m n : ℤ) : ℝ :=
  if m = 0 ∧ n = 0 then 1 else 0

/-- Pointwise evaluation of `MeasureTheory.intOriginProjKernel`. -/
@[simp, grind =]
theorem intOriginProjKernel_apply (m n : ℤ) :
    intOriginProjKernel m n = if m = 0 ∧ n = 0 then 1 else 0 := by
  rw [intOriginProjKernel]

/-- Definitional equation for `MeasureTheory.intOriginProjKernel`. -/
theorem intOriginProjKernel_def :
    intOriginProjKernel = fun m n : ℤ ↦ if m = 0 ∧ n = 0 then (1 : ℝ) else 0 := by
  ext m n
  exact intOriginProjKernel_apply m n

/-- `intOriginProjKernel` belongs to `L²(intGeomMeasure.prod intGeomMeasure)`. -/
theorem memLp_two_intOriginProjKernel :
    MemLp (uncurry intOriginProjKernel) 2 (intGeomMeasure.prod intGeomMeasure) := by
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1 (ae_of_all _ fun z ↦ ?_)
  rw [uncurry_apply_pair, intOriginProjKernel_apply]
  split_ifs <;> norm_num

/-- Under `g = Multiplicative.ofAdd 1` on `(ℤ, intGeomMeasure)`, `transportedKernel` moves the
support of `intOriginProjKernel` to `(1, 1)` and scales its amplitude from `1` to
`(√2) * (√2) = 2`. -/
theorem transportedKernel_intOriginProjKernel_at_one :
    transportedKernel intGeomMeasure (Multiplicative.ofAdd (1 : ℤ)) intOriginProjKernel 1 1 =
      2 := by
  rw [transportedKernel_apply, pushforwardJacobian_intGeomMeasure_ofAdd_one_at_one,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), ofAdd_one_inv_smul_one,
    intOriginProjKernel_apply]
  simp

private theorem regularKernelCLM_intOriginProjKernel_apply_zero :
    (regularKernelCLM intOriginProjKernel 2
      (isRegularKernelLp_two_of_memLp memLp_two_intOriginProjKernel)
      intOriginIndicatorLp) 0 = 1 := by
  have hpt := eq_of_ae_eq_intGeomMeasure
    (coeFn_regularKernelCLM (isRegularKernelLp_two_of_memLp memLp_two_intOriginProjKernel)
      intOriginIndicatorLp) 0
  rw [hpt]
  have hind : (fun s : ℤ ↦ intOriginProjKernel 0 s * intOriginIndicatorLp s) =
      ({0} : Set ℤ).indicator (fun _ ↦ (1 : ℝ)) := by
    ext s
    rw [intOriginIndicatorLp_apply s, intOriginProjKernel_apply]
    by_cases hs : s = 0 <;> simp [hs]
  rw [hind, integral_indicator (measurableSet_singleton 0), Measure.restrict_singleton,
    intGeomMeasure_singleton 0, intGeomWeight_zero, one_smul, integral_dirac]

/-- The Hilbert--Schmidt integral operator of `intOriginProjKernel` on `Lp ℝ 2 intGeomMeasure` is
nonzero. -/
theorem regularKernelCLM_intOriginProjKernel_ne_zero :
    regularKernelCLM intOriginProjKernel 2
      (isRegularKernelLp_two_of_memLp memLp_two_intOriginProjKernel) ≠ 0 := by
  intro h0
  have hT0 : regularKernelCLM intOriginProjKernel 2
      (isRegularKernelLp_two_of_memLp memLp_two_intOriginProjKernel)
      intOriginIndicatorLp = 0 := by
    rw [h0, zero_apply]
  have hzero_pt : (regularKernelCLM intOriginProjKernel 2
      (isRegularKernelLp_two_of_memLp memLp_two_intOriginProjKernel)
      intOriginIndicatorLp) 0 = 0 := by
    rw [hT0]
    exact eq_of_ae_eq_intGeomMeasure (Lp.coeFn_zero ℝ 2 intGeomMeasure) 0
  linarith [regularKernelCLM_intOriginProjKernel_apply_zero]

/-- On `Lp ℝ 2 intGeomMeasure`, transporting `intOriginProjKernel` by `Multiplicative.ofAdd 1`
produces a genuinely distinct Hilbert--Schmidt integral operator (`T_{g • K} ≠ T_K`). -/
theorem regularKernelCLM_transportedKernel_intOriginProjKernel_ne_self :
    regularKernelCLM
      (transportedKernel intGeomMeasure (Multiplicative.ofAdd (1 : ℤ)) intOriginProjKernel) 2
      (isRegularKernelLp_two_of_memLp
        (memLp_two_transportedKernel intGeomMeasure (Multiplicative.ofAdd (1 : ℤ))
          memLp_two_intOriginProjKernel)) ≠
    regularKernelCLM intOriginProjKernel 2
      (isRegularKernelLp_two_of_memLp memLp_two_intOriginProjKernel) := by
  let g₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let T₀ := regularKernelCLM intOriginProjKernel 2
    (isRegularKernelLp_two_of_memLp memLp_two_intOriginProjKernel)
  let T₁ := regularKernelCLM (transportedKernel intGeomMeasure g₀ intOriginProjKernel) 2
    (isRegularKernelLp_two_of_memLp
      (memLp_two_transportedKernel intGeomMeasure g₀ memLp_two_intOriginProjKernel))
  have hT₁ : (T₁ intOriginIndicatorLp) 0 = 0 := by
    have hpt := eq_of_ae_eq_intGeomMeasure
      (coeFn_regularKernelCLM
        (isRegularKernelLp_two_of_memLp
          (memLp_two_transportedKernel intGeomMeasure g₀ memLp_two_intOriginProjKernel))
        intOriginIndicatorLp) 0
    rw [hpt]
    have hzero : (fun s : ℤ ↦
        transportedKernel intGeomMeasure g₀ intOriginProjKernel 0 s * intOriginIndicatorLp s) =
        0 := by
      ext s
      have h0 : g₀⁻¹ • (0 : ℤ) = -1 := by
        change (-1 : ℤ) + 0 = -1
        omega
      simp [transportedKernel_apply, h0, intOriginProjKernel_apply]
    rw [hzero, Pi.zero_def, integral_zero]
  intro heq
  have hval : (T₁ intOriginIndicatorLp) 0 = (T₀ intOriginIndicatorLp) 0 := by
    dsimp only [T₁, T₀, g₀]
    rw [heq]
  linarith [regularKernelCLM_intOriginProjKernel_apply_zero]

/-- Concrete non-vacuous Hilbert--Schmidt conjugation identity on `(ℤ, intGeomMeasure)` for
`intOriginProjKernel` and `g = Multiplicative.ofAdd 1`. -/
theorem regularKernelCLM_transportedKernel_intOriginProjKernel :
    let g₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    regularKernelCLM (transportedKernel intGeomMeasure g₀ intOriginProjKernel) 2
      (isRegularKernelLp_two_of_memLp
        (memLp_two_transportedKernel intGeomMeasure g₀ memLp_two_intOriginProjKernel)) =
    (koopmanUnitary ℝ intGeomMeasure g₀).toLinearIsometry.toContinuousLinearMap ∘L
      regularKernelCLM intOriginProjKernel 2
        (isRegularKernelLp_two_of_memLp memLp_two_intOriginProjKernel) ∘L
      (koopmanUnitary ℝ intGeomMeasure g₀).symm.toLinearIsometry.toContinuousLinearMap :=
  regularKernelCLM_transportedKernel intGeomMeasure (Multiplicative.ofAdd (1 : ℤ))
    memLp_two_intOriginProjKernel

end IntGeomWitnesses

end MeasureTheory
