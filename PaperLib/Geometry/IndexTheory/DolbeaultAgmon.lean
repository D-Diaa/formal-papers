/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultKernel
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# IMS Localization and Off-Diagonal Decay of the Dolbeault Resolvent Kernel

This module establishes superpolynomial off-diagonal decay of the Dolbeault resolvent
`R_{q, ε} = (I + ε Δ_q)⁻¹` and its Riesz kernel as `ε → 0⁺`:

1. **IMS / Agmon `L²` decay**: from the exact commutator identities for `[∂bar, φ]` and
   `[∂bar^*, φ]`, we derive the IMS energy lower bound
   `Re ⟨φ² α, Δ_q α⟩ ≥ -(1/2) ∫ ‖∇φ‖² |α|² dV`, hence for smooth real cutoffs `φ, ψ` with
   disjoint supports and any `m, L : ℕ`,
   `‖φ R_{q, ε}^m (ψ u)‖_{L²} ≤ C √ε ^ L ‖u‖_{L²}`.
2. **Off-diagonal elliptic lift**: combining the `L²` Agmon bound with single-chart elliptic
   regularity lifts `chartLocL2 χ (R_{q, ε}^m (ψ u))` to `H^{2k}` with norm
   `O(ε⁻¹ ^ k √ε ^ L ‖u‖)`.
3. **Off-diagonal kernel decay**: Sobolev embedding yields `‖resolventEvalOp y ∘ smulFunL2 ψ‖ =
   O(ε^N)` off `tsupport ψ`, hence `‖resolventEvalOp y ∘ resolventKernelOp x‖ = O(ε^N)` for
   `(x, y) ∈ A × B` with disjoint compact `A, B ⊆ M`, and consequently the integral of
   `kernelTraceIntegrand` over any compact set free of fixed points vanishes as `ε → 0⁺`.
-/

public section

noncomputable section

open Bundle Complex MeasureTheory Metric Module Filter Topology Set Manifold
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold SchwartzMap BesselPotentialSpace
  TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Part 1: IMS Identity and Agmon `L²` Off-Diagonal Decay -/

section AgmonL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem smulFunType_sq_eq {q : ℕ} (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α =
      smulFunType φ hφ (smulFunType φ hφ α) := by
  apply Subtype.ext; apply Subtype.ext; funext x
  simp only [coe_smulFunType, coe_smulFunForm, mul_smul]

omit [T2Space M] in
private theorem re_dolbeaultL2Inner_smulFunType_sq_delBar
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (dolbeaultL2Inner (0 + (q + 1))
        ((ofComplexManifold E M).delBarType 0 q
          (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α)).1
        ((ofComplexManifold E M).delBarType 0 q α).1).re =
      dolbeaultL2NormSq (0 + (q + 1))
          ((ofComplexManifold E M).delBarType 0 q (smulFunType φ hφ α)).1 -
        dolbeaultL2NormSq (0 + (q + 1))
          ((ofComplexManifold E M).delBarType 0 q (smulFunType φ hφ α) -
            smulFunType φ hφ ((ofComplexManifold E M).delBarType 0 q α)).1 := by
  let d := (ofComplexManifold E M).delBarType (F := ℂ) 0 q
  let u := smulFunType φ hφ (d α)
  let v := d (smulFunType φ hφ α) - u
  have huv : d (smulFunType φ hφ α) = u + v := by dsimp only [v]; abel
  have hcomm_φ :
      d (smulFunType φ hφ (smulFunType φ hφ α)) - smulFunType φ hφ (d (smulFunType φ hφ α)) =
        smulFunType φ hφ v := by
    apply Subtype.ext; apply Subtype.ext; funext x
    rw [delBarType_smulFunType_sub_apply hJ φ hφ (smulFunType φ hφ α) x,
      coe_smulFunType, coe_smulFunForm, coe_smulFunType, coe_smulFunForm,
      ← Complex.coe_smul, map_smul, Complex.coe_smul]
    congr 1
    exact (delBarType_smulFunType_sub_apply hJ φ hφ α x).symm
  have hsq_d :
      d (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α) =
        smulFunType φ hφ u + (2 : ℂ) • smulFunType φ hφ v := by
    have h1 : d (smulFunType φ hφ (smulFunType φ hφ α)) =
        smulFunType φ hφ (d (smulFunType φ hφ α)) + smulFunType φ hφ v := by
      rw [← hcomm_φ]; abel
    rw [smulFunType_sq_eq φ hφ, h1, huv, map_add, two_smul, add_assoc]
  have hinner_lhs :
      dolbeaultL2Inner (0 + (q + 1))
          (d (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α)).1 (d α).1 =
        dolbeaultL2Inner (0 + (q + 1)) u.1 u.1 +
          (2 : ℂ) * dolbeaultL2Inner (0 + (q + 1)) v.1 u.1 := by
    rw [hsq_d, Submodule.coe_add, Submodule.coe_smul_of_tower, dolbeaultL2Inner_add_left,
      dolbeaultL2Inner_smul_left]
    have h1 : dolbeaultL2Inner (0 + (q + 1)) (smulFunType φ hφ u).1 (d α).1 =
        dolbeaultL2Inner (0 + (q + 1)) u.1 u.1 := by
      rw [coe_smulFunType, dolbeaultL2Inner_smulFunForm_left, ← coe_smulFunType]
    have h2 : dolbeaultL2Inner (0 + (q + 1)) (smulFunType φ hφ v).1 (d α).1 =
        dolbeaultL2Inner (0 + (q + 1)) v.1 u.1 := by
      rw [coe_smulFunType, dolbeaultL2Inner_smulFunForm_left, ← coe_smulFunType]
    rw [h1, h2, map_ofNat (starRingEnd ℂ) 2]
  have hnorm_uv :
      dolbeaultL2NormSq (0 + (q + 1)) (u + v).1 =
        dolbeaultL2NormSq (0 + (q + 1)) u.1 +
          2 * (dolbeaultL2Inner (0 + (q + 1)) v.1 u.1).re +
          dolbeaultL2NormSq (0 + (q + 1)) v.1 := by
    have hre_self (γ : SmoothForm 𝓘(ℝ, E) M ℂ (0 + (q + 1))) :
        (dolbeaultL2Inner (0 + (q + 1)) γ γ).re = dolbeaultL2NormSq (0 + (q + 1)) γ := by
      rw [dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re]
    rw [← hre_self, Submodule.coe_add, dolbeaultL2Inner_add_left,
      dolbeaultL2Inner_add_right, dolbeaultL2Inner_add_right]
    have hconj : (dolbeaultL2Inner (0 + (q + 1)) u.1 v.1).re =
        (dolbeaultL2Inner (0 + (q + 1)) v.1 u.1).re := by
      rw [← dolbeaultL2Inner_conj_symm, Complex.conj_re]
    simp only [Complex.add_re, hconj, hre_self]
    ring
  change (dolbeaultL2Inner (0 + (q + 1))
      (d (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α)).1 (d α).1).re =
    dolbeaultL2NormSq (0 + (q + 1)) (d (smulFunType φ hφ α)).1 -
      dolbeaultL2NormSq (0 + (q + 1)) v.1
  rw [huv, hnorm_uv, hinner_lhs, Complex.add_re, Complex.mul_re,
    dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

private theorem re_dolbeaultL2Inner_smulFunType_sq_delBarAdj
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    (dolbeaultL2Inner (0 + q)
        (delBarAdj q (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α)).1
        (delBarAdj q α).1).re =
      dolbeaultL2NormSq (0 + q) (delBarAdj q (smulFunType φ hφ α)).1 -
        dolbeaultL2NormSq (0 + q)
          (delBarAdj q (smulFunType φ hφ α) - smulFunType φ hφ (delBarAdj q α)).1 := by
  let u := smulFunType φ hφ (delBarAdj q α)
  let v := delBarAdj q (smulFunType φ hφ α) - u
  have huv : delBarAdj q (smulFunType φ hφ α) = u + v := by dsimp only [v]; abel
  have hv_eq : v = -interiorZeroOneType hJ φ hφ q α := by
    dsimp only [v, u]
    rw [delBarAdj_smulFunType hJ]
    abel
  have hcomm_φ :
      delBarAdj q (smulFunType φ hφ (smulFunType φ hφ α)) -
          smulFunType φ hφ (delBarAdj q (smulFunType φ hφ α)) =
        smulFunType φ hφ v := by
    rw [delBarAdj_smulFunType hJ, hv_eq]
    apply Subtype.ext; apply Subtype.ext; funext x
    simp only [Submodule.coe_neg, Pi.neg_apply, sub_sub_cancel_left, coe_interiorZeroOneType,
      coe_smulFunType, coe_smulFunForm, ← Complex.coe_smul, map_smul, smul_neg]
  have hsq_d :
      delBarAdj q (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α) =
        smulFunType φ hφ u + (2 : ℂ) • smulFunType φ hφ v := by
    have h1 : delBarAdj q (smulFunType φ hφ (smulFunType φ hφ α)) =
        smulFunType φ hφ (delBarAdj q (smulFunType φ hφ α)) + smulFunType φ hφ v := by
      rw [← hcomm_φ]; abel
    rw [smulFunType_sq_eq φ hφ, h1, huv, map_add, two_smul, add_assoc]
  have hinner_lhs :
      dolbeaultL2Inner (0 + q)
          (delBarAdj q (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α)).1 (delBarAdj q α).1 =
        dolbeaultL2Inner (0 + q) u.1 u.1 + (2 : ℂ) * dolbeaultL2Inner (0 + q) v.1 u.1 := by
    rw [hsq_d, Submodule.coe_add, Submodule.coe_smul_of_tower, dolbeaultL2Inner_add_left,
      dolbeaultL2Inner_smul_left]
    have h1 : dolbeaultL2Inner (0 + q) (smulFunType φ hφ u).1 (delBarAdj q α).1 =
        dolbeaultL2Inner (0 + q) u.1 u.1 := by
      rw [coe_smulFunType, dolbeaultL2Inner_smulFunForm_left, ← coe_smulFunType]
    have h2 : dolbeaultL2Inner (0 + q) (smulFunType φ hφ v).1 (delBarAdj q α).1 =
        dolbeaultL2Inner (0 + q) v.1 u.1 := by
      rw [coe_smulFunType, dolbeaultL2Inner_smulFunForm_left, ← coe_smulFunType]
    rw [h1, h2, map_ofNat (starRingEnd ℂ) 2]
  have hnorm_uv :
      dolbeaultL2NormSq (0 + q) (u + v).1 =
        dolbeaultL2NormSq (0 + q) u.1 + 2 * (dolbeaultL2Inner (0 + q) v.1 u.1).re +
          dolbeaultL2NormSq (0 + q) v.1 := by
    have hre_self (γ : SmoothForm 𝓘(ℝ, E) M ℂ (0 + q)) :
        (dolbeaultL2Inner (0 + q) γ γ).re = dolbeaultL2NormSq (0 + q) γ := by
      rw [dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re]
    rw [← hre_self, Submodule.coe_add, dolbeaultL2Inner_add_left,
      dolbeaultL2Inner_add_right, dolbeaultL2Inner_add_right]
    have hconj : (dolbeaultL2Inner (0 + q) u.1 v.1).re = (dolbeaultL2Inner (0 + q) v.1 u.1).re := by
      rw [← dolbeaultL2Inner_conj_symm, Complex.conj_re]
    simp only [Complex.add_re, hconj, hre_self]
    ring
  change (dolbeaultL2Inner (0 + q)
      (delBarAdj q (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α)).1 (delBarAdj q α).1).re =
    dolbeaultL2NormSq (0 + q) (delBarAdj q (smulFunType φ hφ α)).1 -
      dolbeaultL2NormSq (0 + q) v.1
  rw [huv, hnorm_uv, hinner_lhs, Complex.add_re, Complex.mul_re,
    dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

/-- **IMS energy lower bound** for the Dolbeault Laplacian:
`Re ⟨φ² α, Δ_q α⟩ ≥ -(1/2) ∫_M ‖∇φ‖² |α|² dV`. -/
theorem re_dolbeaultL2Inner_smulFunType_sq_laplacian_ge
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    -(2 : ℝ)⁻¹ * ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 *
        hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x) ∂dolbeaultMeasure E M ≤
      (dolbeaultL2Inner (0 + q)
        (smulFunType (fun x ↦ φ x * φ x) (hφ.mul hφ) α).1
        (dolbeaultLaplacian q α).1).re := by
  cases q with
  | zero =>
    rw [dolbeaultL2Inner_dolbeaultLaplacian_zero hJ,
      re_dolbeaultL2Inner_smulFunType_sq_delBar hJ φ hφ α,
      dolbeaultL2NormSq_commutator_zero hJ φ hφ α]
    have hnn := dolbeaultL2NormSq_nonneg ((ofComplexManifold E M).delBarType 0 0
      (smulFunType φ hφ α)).1
    linarith
  | succ q =>
    rw [dolbeaultL2Inner_dolbeaultLaplacian_succ hJ, Complex.add_re,
      re_dolbeaultL2Inner_smulFunType_sq_delBar hJ φ hφ α,
      re_dolbeaultL2Inner_smulFunType_sq_delBarAdj hJ φ hφ α]
    have hcomm := dolbeaultL2NormSq_commutator_succ hJ φ hφ α
    have hnn1 := dolbeaultL2NormSq_nonneg ((ofComplexManifold E M).delBarType 0 (q + 1)
      (smulFunType φ hφ α)).1
    have hnn2 := dolbeaultL2NormSq_nonneg (delBarAdj q (smulFunType φ hφ α)).1
    linarith

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem mgradient_eq_zero_of_notMem_tsupport {φ : M → ℝ} {x : M} (hx : x ∉ tsupport φ) :
    Manifold.mgradient 𝓘(ℝ, E) φ x = 0 := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [Manifold.mgradient_eq_zero_iff, (notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq,
    mvfderiv_eq_zero_iff]
  exact mfderiv_const ..

/-- **Single-step Agmon `L²` inequality**: if `φ * ψ = 0` everywhere and `χ = 1` on `tsupport φ`,
then `‖φ R_{q, ε}(ψ u)‖ ≤ C √ε ‖χ R_{q, ε}(ψ u)‖` uniformly for `ε ∈ (0, 1]`. -/
private theorem exists_agmon_step
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (φ ψ χ : M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    (hdisj : ∀ x : M, φ x * ψ x = 0)
    (hχ_one : ∀ x ∈ tsupport φ, χ x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (u : DolbeaultL2 E M q),
      ‖smulFunL2 φ hφ q (dolbeaultResolvent hJ q ε hε (smulFunL2 ψ hψ q u))‖ ≤
        C * √ε * ‖smulFunL2 χ hχ q (dolbeaultResolvent hJ q ε hε (smulFunL2 ψ hψ q u))‖ := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  let _ : IsFiniteMeasure (dolbeaultMeasure E M) := isFiniteMeasure_dolbeaultMeasure
  have hgrad_cont : Continuous (fun x : M ↦ ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2) :=
    Manifold.continuous_norm_sq_mgradient (I := 𝓘(ℝ, E)) (hφ.of_le (by simp))
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hgrad_cont.continuousOn
  let Mgrad : ℝ := max M₀ 0
  have hMgrad_nn : 0 ≤ Mgrad := le_max_right _ _
  have hgrad_le (x : M) : ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 ≤ Mgrad := by
    have h1 := hM₀ x (mem_univ x)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  let C : ℝ := √Mgrad
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC_nn, fun ε hε hε1 u ↦ ?_⟩
  let R := dolbeaultResolvent hJ q ε hε
  refine (denseRange_embedL2 q).induction_on u
    (isClosed_le
      ((smulFunL2 φ hφ q).comp (R.comp (smulFunL2 ψ hψ q))).continuous.norm
      (continuous_const.mul
        ((smulFunL2 χ hχ q).comp (R.comp (smulFunL2 ψ hψ q))).continuous.norm))
    fun γ ↦ ?_
  let α := resolventPowSmooth hJ q ε hε hε1 1 (smulFunType ψ hψ γ)
  have hα_emb : embedL2 q α = R (smulFunL2 ψ hψ q (embedL2 q γ)) := by
    rw [embedL2_resolventPowSmooth, pow_one, smulFunL2_embedL2]
  have hα_pde : α + (ε : ℂ) • dolbeaultLaplacian q α = smulFunType ψ hψ γ := by
    apply embedL2_injective q
    apply dolbeaultResolvent_injective hJ q ε hε
    rw [dolbeaultResolvent_apply_add_smul_laplacian hJ q ε hε α, hα_emb, smulFunL2_embedL2]
  let φ2 : M → ℝ := fun x ↦ φ x * φ x
  have hφ2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ2 := hφ.mul hφ
  have horth : dolbeaultL2Inner (0 + q) (smulFunType φ2 hφ2 α).1 (smulFunType ψ hψ γ).1 = 0 := by
    rw [smulFunType_sq_eq φ hφ, coe_smulFunType, dolbeaultL2Inner_smulFunForm_left]
    have h0 : smulFunForm φ hφ (smulFunType ψ hψ γ).1 = 0 := by
      apply Subtype.ext; funext x
      simp only [coe_smulFunType, coe_smulFunForm, ← mul_smul, hdisj x, zero_smul]
      rfl
    rw [h0, dolbeaultL2Inner_zero_right]
  have hpde_re :
      dolbeaultL2NormSq (0 + q) (smulFunType φ hφ α).1 +
        ε * (dolbeaultL2Inner (0 + q) (smulFunType φ2 hφ2 α).1 (dolbeaultLaplacian q α).1).re =
        0 := by
    have h1 := congrArg (fun β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q ↦
      (dolbeaultL2Inner (0 + q) (smulFunType φ2 hφ2 α).1 β.1).re) hα_pde
    rw [horth, Complex.zero_re, Submodule.coe_add, Submodule.coe_smul_of_tower,
      dolbeaultL2Inner_add_right, dolbeaultL2Inner_smul_right, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    have hdiag : (dolbeaultL2Inner (0 + q) (smulFunType φ2 hφ2 α).1 α.1).re =
        dolbeaultL2NormSq (0 + q) (smulFunType φ hφ α).1 := by
      rw [smulFunType_sq_eq φ hφ, coe_smulFunType, dolbeaultL2Inner_smulFunForm_left,
        ← coe_smulFunType, dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re]
    rwa [hdiag] at h1
  have hims := re_dolbeaultL2Inner_smulFunType_sq_laplacian_ge hJ φ hφ α
  have hint_grad :
      ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 *
          hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x) ∂dolbeaultMeasure E M ≤
        Mgrad * dolbeaultL2NormSq (0 + q) (smulFunType χ hχ α).1 := by
    rw [dolbeaultL2NormSq_eq_integral, ← integral_const_mul]
    have hcont_α : Continuous (fun x : M ↦
        hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x)) := by
      have h1 := Complex.continuous_re.comp (continuous_hermitianFormInner α.1 α.1)
      refine h1.congr fun x ↦ ?_
      change (hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x) (α.1.1 x)).re = _
      rw [hermitianFormInner_self_eq_ofReal, Complex.ofReal_re]
    have hint1 : Integrable (fun x : M ↦ ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 *
        hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x)) (dolbeaultMeasure E M) :=
      (hgrad_cont.mul hcont_α).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x : M ↦ Mgrad *
        hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q)
          ((smulFunType χ hχ α).1.1 x)) (dolbeaultMeasure E M) :=
      (integrable_hermitianFormNormSq (smulFunType χ hχ α).1).const_mul Mgrad
    refine integral_mono hint1 hint2 fun x ↦ ?_
    by_cases hx : x ∈ tsupport φ
    · have hχx : χ x = 1 := hχ_one x hx
      have hform : hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q)
          ((smulFunType χ hχ α).1.1 x) =
          hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x) := by
        rw [coe_smulFunType, coe_smulFunForm, hχx, one_smul]
      rw [hform]
      exact mul_le_mul_of_nonneg_right (hgrad_le x) (hermitianFormNormSq_nonneg _)
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, norm_zero, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg hMgrad_nn (hermitianFormNormSq_nonneg _)
  have hsq_le :
      dolbeaultL2NormSq (0 + q) (smulFunType φ hφ α).1 ≤
        (C * √ε) ^ 2 * dolbeaultL2NormSq (0 + q) (smulFunType χ hχ α).1 := by
    have h1 : dolbeaultL2NormSq (0 + q) (smulFunType φ hφ α).1 ≤
        ε * ((2 : ℝ)⁻¹ * ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 *
          hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x)
          ∂dolbeaultMeasure E M) := by
      have hmul := mul_le_mul_of_nonneg_left hims hε.le
      linarith
    have h2 : ε * ((2 : ℝ)⁻¹ * ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 *
          hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x)
          ∂dolbeaultMeasure E M) ≤
        ε * (Mgrad * dolbeaultL2NormSq (0 + q) (smulFunType χ hχ α).1) := by
      have hint_nn : 0 ≤ ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 *
          hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x) ∂dolbeaultMeasure E M :=
        integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (hermitianFormNormSq_nonneg _)
      have hhalf : (2 : ℝ)⁻¹ * ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 *
            hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x)
            ∂dolbeaultMeasure E M ≤
          ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) φ x‖ ^ 2 *
            hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x)
            ∂dolbeaultMeasure E M := by linarith
      exact mul_le_mul_of_nonneg_left (hhalf.trans hint_grad) hε.le
    have hCsq : (C * √ε) ^ 2 = ε * Mgrad := by
      dsimp only [C]
      rw [mul_pow, Real.sq_sqrt hMgrad_nn, Real.sq_sqrt hε.le]
      ring
    rw [hCsq, mul_assoc]
    exact h1.trans h2
  rw [← hα_emb, smulFunL2_embedL2, smulFunL2_embedL2]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, embedL2_norm_sq, embedL2_norm_sq]
  exact hsq_le

/-- Iterated Agmon `L²` off-diagonal decay for a single resolvent `R_{q, ε}`. -/
private theorem exists_norm_smulFunL2_resolvent_smulFunL2_le
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) :
    ∀ (L : ℕ) (φ ψ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
      (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ),
      Disjoint (tsupport φ) (tsupport ψ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (u : DolbeaultL2 E M q),
        ‖smulFunL2 φ hφ q (dolbeaultResolvent hJ q ε hε (smulFunL2 ψ hψ q u))‖ ≤
          C * √ε ^ L * ‖u‖ := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  intro L
  induction L with
  | zero =>
    intro φ ψ hφ hψ _
    refine ⟨‖smulFunL2 φ hφ q‖ * ‖smulFunL2 ψ hψ q‖, by positivity, fun ε hε _ u ↦ ?_⟩
    rw [pow_zero, mul_one]
    calc ‖smulFunL2 φ hφ q (dolbeaultResolvent hJ q ε hε (smulFunL2 ψ hψ q u))‖
        ≤ ‖smulFunL2 φ hφ q‖ * ‖dolbeaultResolvent hJ q ε hε (smulFunL2 ψ hψ q u)‖ :=
          (smulFunL2 φ hφ q).le_opNorm _
      _ ≤ ‖smulFunL2 φ hφ q‖ * ‖smulFunL2 ψ hψ q u‖ :=
          mul_le_mul_of_nonneg_left (norm_dolbeaultResolvent_apply_le hJ q ε hε _) (norm_nonneg _)
      _ ≤ ‖smulFunL2 φ hφ q‖ * (‖smulFunL2 ψ hψ q‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((smulFunL2 ψ hψ q).le_opNorm u) (norm_nonneg _)
      _ = ‖smulFunL2 φ hφ q‖ * ‖smulFunL2 ψ hψ q‖ * ‖u‖ := by ring
  | succ L ih =>
    intro φ ψ hφ hψ hdisj
    obtain ⟨χ, hχ, hχ_one, -, hχ_sub, -⟩ :=
      (isClosed_tsupport φ).isCompact.exists_contMDiff_one_nhds_tsupport_subset
        (I := 𝓘(ℝ, E)) (isClosed_tsupport ψ).isOpen_compl hdisj.subset_compl_right
    have hφψ : ∀ x : M, φ x * ψ x = 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport φ
      · have hnot : x ∉ tsupport ψ := Set.disjoint_left.mp hdisj hx
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hχ_one' : ∀ x ∈ tsupport φ, χ x = 1 := fun x hx ↦
      (hχ_one.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    have hdisj_χ : Disjoint (tsupport χ) (tsupport ψ) :=
      Set.disjoint_left.mpr fun x hx ↦ hχ_sub hx
    obtain ⟨C₁, hC₁_nn, hstep⟩ := exists_agmon_step hJ q φ ψ χ hφ hψ hχ hφψ hχ_one'
    obtain ⟨C₂, hC₂_nn, hih⟩ := ih χ ψ hχ hψ hdisj_χ
    refine ⟨C₁ * C₂, mul_nonneg hC₁_nn hC₂_nn, fun ε hε hε1 u ↦ ?_⟩
    calc ‖smulFunL2 φ hφ q (dolbeaultResolvent hJ q ε hε (smulFunL2 ψ hψ q u))‖
        ≤ C₁ * √ε * ‖smulFunL2 χ hχ q (dolbeaultResolvent hJ q ε hε (smulFunL2 ψ hψ q u))‖ :=
          hstep ε hε hε1 u
      _ ≤ C₁ * √ε * (C₂ * √ε ^ L * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hih ε hε hε1 u) (mul_nonneg hC₁_nn (Real.sqrt_nonneg _))
      _ = (C₁ * C₂) * √ε ^ (L + 1) * ‖u‖ := by rw [pow_succ']; ring

/-- **Superpolynomial Agmon `L²` off-diagonal decay** for every resolvent power `R_{q, ε}^m`:
whenever `Disjoint (tsupport φ) (tsupport ψ)`, `‖φ R_{q, ε}^m (ψ u)‖ ≤ C √ε ^ L ‖u‖`. -/
theorem exists_norm_smulFunL2_resolventPow_smulFunL2_le
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) :
    ∀ (m L : ℕ) (φ ψ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
      (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ),
      Disjoint (tsupport φ) (tsupport ψ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (u : DolbeaultL2 E M q),
        ‖smulFunL2 φ hφ q ((dolbeaultResolvent hJ q ε hε ^ m) (smulFunL2 ψ hψ q u))‖ ≤
          C * √ε ^ L * ‖u‖ := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  intro m
  induction m with
  | zero =>
    intro L φ ψ hφ hψ hdisj
    refine ⟨0, le_rfl, fun ε hε _ u ↦ ?_⟩
    have hzero : smulFunL2 φ hφ q (smulFunL2 ψ hψ q u) = 0 := by
      have hmul : (fun x ↦ φ x * ψ x) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
        by_cases hx : x ∈ tsupport φ
        · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hdisj hx), mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      have hcomp := congrArg (fun T : DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q ↦ T u)
        (smulFunL2_mul hφ hψ q)
      change smulFunL2 (fun x ↦ φ x * ψ x) (hφ.mul hψ) q u =
        smulFunL2 φ hφ q (smulFunL2 ψ hψ q u) at hcomp
      rw [← hcomp]
      refine (denseRange_embedL2 q).induction_on u
        (isClosed_eq (smulFunL2 _ _ q).continuous continuous_const) fun α ↦ ?_
      rw [smulFunL2_embedL2]
      have hα0 : smulFunType (fun x ↦ φ x * ψ x) (hφ.mul hψ) α = 0 := by
        apply Subtype.ext; apply Subtype.ext; funext x
        simp only [coe_smulFunType, coe_smulFunForm, hmul, zero_smul]
        rfl
      rw [hα0, map_zero]
    simp only [pow_zero, one_apply_eq_self, hzero, norm_zero, zero_mul, le_refl]
  | succ m ih =>
    intro L φ ψ hφ hψ hdisj
    obtain ⟨χ, hχ, hχ_one, -, hχ_sub, -⟩ :=
      (isClosed_tsupport φ).isCompact.exists_contMDiff_one_nhds_tsupport_subset
        (I := 𝓘(ℝ, E)) (isClosed_tsupport ψ).isOpen_compl hdisj.subset_compl_right
    have hdisj_χ : Disjoint (tsupport χ) (tsupport ψ) :=
      Set.disjoint_left.mpr fun x hx ↦ hχ_sub hx
    let χ' : M → ℝ := fun x ↦ 1 - χ x
    have hχ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ' := contMDiff_const.sub hχ
    have hdisj_χ' : Disjoint (tsupport φ) (tsupport χ') := by
      obtain ⟨V, hV_open, hV_sub, hV_one⟩ := mem_nhdsSet_iff_exists.mp hχ_one
      refine Set.disjoint_left.mpr fun x hxφ hxχ' ↦ ?_
      have hnot : x ∉ tsupport χ' := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [hV_open.mem_nhds (hV_sub hxφ)] with y hy
        have hχy : χ y = 1 := hV_one hy
        simp [χ', hχy]
      exact hnot hxχ'
    obtain ⟨C₁, hC₁_nn, hih⟩ := ih L χ ψ hχ hψ hdisj_χ
    obtain ⟨C₂, hC₂_nn, hstep⟩ :=
      exists_norm_smulFunL2_resolvent_smulFunL2_le hJ q L φ χ' hφ hχ' hdisj_χ'
    refine ⟨‖smulFunL2 φ hφ q‖ * C₁ + C₂ * ‖smulFunL2 ψ hψ q‖, by positivity,
      fun ε hε hε1 u ↦ ?_⟩
    let R := dolbeaultResolvent hJ q ε hε
    let w := (R ^ m) (smulFunL2 ψ hψ q u)
    have hsplit : w = smulFunL2 χ hχ q w + smulFunL2 χ' hχ' q w := by
      have h1 : (fun x : M ↦ χ x + χ' x) = fun _ ↦ (1 : ℝ) := funext fun x ↦ by simp [χ']
      have hadd := smulFunL2_add hχ hχ' q
      have hone : smulFunL2 (fun x ↦ χ x + χ' x) (hχ.add hχ') q =
          ContinuousLinearMap.id ℂ (DolbeaultL2 E M q) := by
        convert smulFunL2_one (E := E) (M := M) q using 1
        refine dolbeaultL2_clm_ext fun β ↦ ?_
        rw [smulFunL2_embedL2, smulFunL2_embedL2]
        congr 1; apply Subtype.ext; apply Subtype.ext; funext x
        simp [coe_smulFunType, coe_smulFunForm, h1]
      have hw := congrArg (fun T : DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q ↦ T w)
        (hadd.symm.trans hone)
      simpa using hw.symm
    have hpow : (R ^ (m + 1)) (smulFunL2 ψ hψ q u) = R w := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [hpow, hsplit, map_add, map_add]
    have ht1 : ‖smulFunL2 φ hφ q (R (smulFunL2 χ hχ q w))‖ ≤
        ‖smulFunL2 φ hφ q‖ * C₁ * √ε ^ L * ‖u‖ := by
      calc ‖smulFunL2 φ hφ q (R (smulFunL2 χ hχ q w))‖
          ≤ ‖smulFunL2 φ hφ q‖ * ‖R (smulFunL2 χ hχ q w)‖ := (smulFunL2 φ hφ q).le_opNorm _
        _ ≤ ‖smulFunL2 φ hφ q‖ * ‖smulFunL2 χ hχ q w‖ :=
            mul_le_mul_of_nonneg_left (norm_dolbeaultResolvent_apply_le hJ q ε hε _) (norm_nonneg _)
        _ ≤ ‖smulFunL2 φ hφ q‖ * (C₁ * √ε ^ L * ‖u‖) :=
            mul_le_mul_of_nonneg_left (hih ε hε hε1 u) (norm_nonneg _)
        _ = ‖smulFunL2 φ hφ q‖ * C₁ * √ε ^ L * ‖u‖ := by ring
    have ht2 : ‖smulFunL2 φ hφ q (R (smulFunL2 χ' hχ' q w))‖ ≤
        C₂ * ‖smulFunL2 ψ hψ q‖ * √ε ^ L * ‖u‖ := by
      have hw_le : ‖w‖ ≤ ‖smulFunL2 ψ hψ q‖ * ‖u‖ :=
        (norm_dolbeaultResolvent_pow_apply_le hJ q ε hε m _).trans
          ((smulFunL2 ψ hψ q).le_opNorm u)
      calc ‖smulFunL2 φ hφ q (R (smulFunL2 χ' hχ' q w))‖
          ≤ C₂ * √ε ^ L * ‖w‖ := hstep ε hε hε1 w
        _ ≤ C₂ * √ε ^ L * (‖smulFunL2 ψ hψ q‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
        _ = C₂ * ‖smulFunL2 ψ hψ q‖ * √ε ^ L * ‖u‖ := by ring
    calc ‖smulFunL2 φ hφ q (R (smulFunL2 χ hχ q w)) +
            smulFunL2 φ hφ q (R (smulFunL2 χ' hχ' q w))‖
        ≤ ‖smulFunL2 φ hφ q (R (smulFunL2 χ hχ q w))‖ +
            ‖smulFunL2 φ hφ q (R (smulFunL2 χ' hχ' q w))‖ := norm_add_le _ _
      _ ≤ ‖smulFunL2 φ hφ q‖ * C₁ * √ε ^ L * ‖u‖ +
            C₂ * ‖smulFunL2 ψ hψ q‖ * √ε ^ L * ‖u‖ := add_le_add ht1 ht2
      _ = (‖smulFunL2 φ hφ q‖ * C₁ + C₂ * ‖smulFunL2 ψ hψ q‖) * √ε ^ L * ‖u‖ := by ring

end AgmonL2

/-! ### Part 2: Off-Diagonal Elliptic Lift and Kernel Decay -/

section OffDiagonalKernel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

private theorem exists_schwartz_one_nhds_tsupport_subset_open {n : ℕ}
    {K W : Set (CoordinateSpace (2 * n))} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ η : 𝓢(CoordinateSpace (2 * n), ℂ),
      HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ) ∧
      tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ W ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, η z = 1 := by
  obtain ⟨σ, hσ_cd, hσ_one, hσ_supp, hσ_sub, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, CoordinateSpace (2 * n))) hW hKW
  have hσ_diff : ContDiff ℝ ∞ σ := contMDiff_iff_contDiff.mp hσ_cd
  have hcs : HasCompactSupport (fun z ↦ (σ z : ℂ)) := hσ_supp.comp_left Complex.ofReal_zero
  let η : 𝓢(CoordinateSpace (2 * n), ℂ) :=
    hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hσ_diff)
  have hη_eq : (η : CoordinateSpace (2 * n) → ℂ) = fun z ↦ (σ z : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hη_supp_eq : tsupport (η : CoordinateSpace (2 * n) → ℂ) = tsupport σ := by
    rw [hη_eq, tsupport, tsupport]
    congr 1; ext z
    simp [Function.mem_support]
  refine ⟨η, hη_eq ▸ hcs, hη_supp_eq ▸ hσ_sub, fun y hy ↦ ?_⟩
  filter_upwards [hσ_one.filter_mono (nhds_le_nhdsSet hy)] with z hz
  simp [hη_eq, hz]

private theorem chartLocL2_smulFunL2_eq_of_eq_one {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {χ : 𝓢(CoordinateSpace (2 * n), ℂ)}
    (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
    (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    {θ : M → ℝ} (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (hθ_one : ∀ y ∈ tsupport (χ : CoordinateSpace (2 * n) → ℂ), θ (chartPt eE x₀ y) = 1)
    (u : DolbeaultL2 E M q) :
    chartLocL2 eE x₀ q χ hχ hχ_sub (smulFunL2 θ hθ q u) =
      chartLocL2 eE x₀ q χ hχ hχ_sub u := by
  refine (denseRange_embedL2 q).induction_on u
    (isClosed_eq
      ((chartLocL2 eE x₀ q χ hχ hχ_sub).comp (smulFunL2 θ hθ q)).continuous
      (chartLocL2 eE x₀ q χ hχ hχ_sub).continuous) fun α ↦ ?_
  rw [smulFunL2_embedL2, chartLocL2_embedL2, chartLocL2_embedL2]
  congr 1
  ext y
  rw [HasCompactSupport.toSchwartzMap_toFun, HasCompactSupport.toSchwartzMap_toFun]
  by_cases hy : y ∈ tsupport (χ : CoordinateSpace (2 * n) → ℂ)
  · rw [chartZeroQ_smulFunType eE x₀ θ hθ α (hχ_sub hy), hθ_one y hy,
      Complex.ofReal_one, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]

private theorem clm_add_smul {V W : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (T : V →L[ℂ] W) (a b : ℂ) (x y : V) :
    T (a • x + b • y) = a • T x + b • T y := by
  rw [T.map_add, T.map_smul, T.map_smul]

private theorem exists_chartLocL2_resolventPow_smulFunL2_lift_zero
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (m L : ℕ) (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ)
    (χ : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
    (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hdisj : Disjoint (chartPt eE x₀ '' tsupport (χ : CoordinateSpace (2 * n) → ℂ))
      (tsupport ψ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1) (u : DolbeaultL2 E M q),
        ∃ v : H^{2 * ((0 : ℕ) : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
          BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * ((0 : ℕ) : ℝ)) v =
            chartLocL2 eE x₀ q χ hχ hχ_sub
              ((dolbeaultResolvent hJ q ε hε ^ m) (smulFunL2 ψ hψ q u)) ∧
          ‖v‖ ≤ C * ε⁻¹ ^ 0 * √ε ^ L * ‖u‖ := by
  let K : Set M := chartPt eE x₀ '' tsupport (χ : CoordinateSpace (2 * n) → ℂ)
  have hK_comp : IsCompact K :=
    hχ.image_of_continuousOn ((contMDiffOn_chartPt eE x₀).continuousOn.mono hχ_sub)
  have hθ_ex : ∃ θ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ ∧
      (∀ᶠ x in 𝓝ˢ K, θ x = 1) ∧ tsupport θ ⊆ (tsupport ψ)ᶜ := by
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    obtain ⟨θ, hθ, hθ_one, -, hθ_sub, -⟩ :=
      hK_comp.exists_contMDiff_one_nhds_tsupport_subset
        (I := 𝓘(ℝ, E)) (isClosed_tsupport ψ).isOpen_compl hdisj.subset_compl_right
    exact ⟨θ, hθ, hθ_one, hθ_sub⟩
  obtain ⟨θ, hθ, hθ_one, hθ_sub⟩ := hθ_ex
  have hθ_disj : Disjoint (tsupport θ) (tsupport ψ) :=
    Set.disjoint_left.mpr fun x hx ↦ hθ_sub hx
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    exists_norm_smulFunL2_resolventPow_smulFunL2_le hJ q m L θ ψ hθ hψ hθ_disj
  let Loc := chartLocL2 eE x₀ q χ hχ hχ_sub
  refine ⟨‖Loc‖ * C₀, by positivity, fun ε hε hε1 u ↦ ?_⟩
  let w := (dolbeaultResolvent hJ q ε hε ^ m) (smulFunL2 ψ hψ q u)
  refine ⟨BesselPotentialSpace.inclusion (by simp : (2 * ((0 : ℕ) : ℝ)) ≤ 0) (Loc w), ?_, ?_⟩
  · rw [BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_self]
  · rw [pow_zero, mul_one]
    have hloc_eq : Loc w = Loc (smulFunL2 θ hθ q w) :=
      (chartLocL2_smulFunL2_eq_of_eq_one eE x₀ q hχ hχ_sub hθ
        (fun y hy ↦ by
          have hyK : chartPt eE x₀ y ∈ K := ⟨y, hy, rfl⟩
          exact (hθ_one.filter_mono (nhds_le_nhdsSet hyK)).self_of_nhds) w).symm
    calc ‖BesselPotentialSpace.inclusion (by simp : (2 * ((0 : ℕ) : ℝ)) ≤ 0) (Loc w)‖
        ≤ ‖Loc w‖ := BesselPotentialSpace.norm_inclusion_apply_le _ _
      _ = ‖Loc (smulFunL2 θ hθ q w)‖ := by rw [hloc_eq]
      _ ≤ ‖Loc‖ * ‖smulFunL2 θ hθ q w‖ := Loc.le_opNorm _
      _ ≤ ‖Loc‖ * (C₀ * √ε ^ L * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hC₀ ε hε hε1 u) (norm_nonneg _)
      _ = ‖Loc‖ * C₀ * √ε ^ L * ‖u‖ := by ring

private theorem exists_chartLocL2_resolventPow_smulFunL2_lift_step
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q k : ℕ)
    (ih : ∀ (m : ℕ), k ≤ m →
      ∀ (L : ℕ) (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ)
        (χ : 𝓢(CoordinateSpace (2 * n), ℂ))
        (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
        (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀),
        Disjoint (chartPt eE x₀ '' tsupport (χ : CoordinateSpace (2 * n) → ℂ)) (tsupport ψ) →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1) (u : DolbeaultL2 E M q),
            ∃ v : H^{2 * (k : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
              BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) v =
                chartLocL2 eE x₀ q χ hχ hχ_sub
                  ((dolbeaultResolvent hJ q ε hε ^ m) (smulFunL2 ψ hψ q u)) ∧
              ‖v‖ ≤ C * ε⁻¹ ^ k * √ε ^ L * ‖u‖)
    {m : ℕ} (hkm : k + 1 ≤ m) (L : ℕ) (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ)
    (χ : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
    (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hdisj : Disjoint (chartPt eE x₀ '' tsupport (χ : CoordinateSpace (2 * n) → ℂ))
      (tsupport ψ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1) (u : DolbeaultL2 E M q),
        ∃ v : H^{2 * ((k + 1 : ℕ) : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
          BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ)) v =
            chartLocL2 eE x₀ q χ hχ hχ_sub
              ((dolbeaultResolvent hJ q ε hε ^ m) (smulFunL2 ψ hψ q u)) ∧
          ‖v‖ ≤ C * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by
  have hm1 : ∃ m', m = m' + 1 ∧ k ≤ m' := ⟨m - 1, by omega, by omega⟩
  obtain ⟨m', rfl, hkm'⟩ := hm1
  let W : Set (CoordinateSpace (2 * n)) :=
    chartDomain eE x₀ ∩ chartPt eE x₀ ⁻¹' (tsupport ψ)ᶜ
  have hW_open : IsOpen W :=
    (contMDiffOn_chartPt eE x₀).continuousOn.isOpen_inter_preimage
      (isOpen_chartDomain eE x₀) (isClosed_tsupport ψ).isOpen_compl
  have hχ_W : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ W := fun y hy ↦
    ⟨hχ_sub hy, Set.disjoint_left.mp hdisj ⟨y, hy, rfl⟩⟩
  obtain ⟨ψc, hψc, hψc_W, hψc_one⟩ :=
    exists_schwartz_one_nhds_tsupport_subset_open hχ hW_open hχ_W
  obtain ⟨η, hη, hη_W, hη_one'⟩ :=
    exists_schwartz_one_nhds_tsupport_subset_open hψc hW_open hψc_W
  have hψc_sub : tsupport (ψc : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀ :=
    hψc_W.trans Set.inter_subset_left
  have hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀ :=
    hη_W.trans Set.inter_subset_left
  have hη_disj :
      Disjoint (chartPt eE x₀ '' tsupport (η : CoordinateSpace (2 * n) → ℂ)) (tsupport ψ) :=
    Set.disjoint_left.mpr fun _ ⟨y, hy, hyx⟩ hxψ ↦ (hη_W hy).2 (hyx ▸ hxψ)
  have hη_one : ∀ y ∈ tsupport (ψc : CoordinateSpace (2 * n) → ℂ), η y = 1 :=
    fun y hy ↦ (hη_one' y hy).self_of_nhds
  have hχη : ∀ y, χ y * η y = χ y := fun y ↦ by
    by_cases hy : y ∈ tsupport (χ : CoordinateSpace (2 * n) → ℂ)
    · have hyψc : y ∈ tsupport (ψc : CoordinateSpace (2 * n) → ℂ) :=
        subset_tsupport _ (by simp [(hψc_one y hy).self_of_nhds])
      rw [hη_one y hyψc, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨C₁, hC₁_nn, hih₁⟩ := ih m' hkm' L ψ hψ η hη hη_sub hη_disj
  obtain ⟨C₂, hC₂_nn, hih₂⟩ := ih (m' + 1) (by omega) L ψ hψ η hη hη_sub hη_disj
  let Kη : Set M := chartPt eE x₀ '' tsupport (η : CoordinateSpace (2 * n) → ℂ)
  have hKη_comp : IsCompact Kη :=
    hη.image_of_continuousOn ((contMDiffOn_chartPt eE x₀).continuousOn.mono hη_sub)
  have hθ_ex : ∃ θ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ ∧
      (∀ᶠ x in 𝓝ˢ Kη, θ x = 1) ∧ tsupport θ ⊆ (tsupport ψ)ᶜ := by
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    obtain ⟨θ, hθ, hθ_one, -, hθ_sub, -⟩ :=
      hKη_comp.exists_contMDiff_one_nhds_tsupport_subset
        (I := 𝓘(ℝ, E)) (isClosed_tsupport ψ).isOpen_compl hη_disj.subset_compl_right
    exact ⟨θ, hθ, hθ_one, hθ_sub⟩
  obtain ⟨θ, hθ, hθ_one, hθ_sub⟩ := hθ_ex
  have hθ_disj : Disjoint (tsupport θ) (tsupport ψ) :=
    Set.disjoint_left.mpr fun x hx ↦ hθ_sub hx
  obtain ⟨Cagm, hCagm_nn, hagm⟩ :=
    exists_norm_smulFunL2_resolventPow_smulFunL2_le hJ q (m' + 1) L θ ψ hθ hψ hθ_disj
  obtain ⟨Cell, hCell_nn, hCell⟩ := exists_chartLocL2_elliptic_lift hJ eE x₀ q
    hχ hχ_sub hψc hψc_sub hη hη_sub hη hη_sub hψc_one hη_one hη_one hχη
    (s := 2 * (k : ℝ)) (by positivity)
  let Loc := chartLocL2 eE x₀ q η hη hη_sub
  refine ⟨Cell * (C₁ + C₂ + ‖Loc‖ * Cagm), by positivity, fun ε hε hε1 u ↦ ?_⟩
  let R := dolbeaultResolvent hJ q ε hε
  let u₁ := (R ^ m') (smulFunL2 ψ hψ q u)
  let u₂ := (R ^ (m' + 1)) (smulFunL2 ψ hψ q u)
  have hu₂_eq : u₂ = R u₁ := by
    dsimp only [u₁, u₂]
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  let f₁ : DolbeaultL2 E M q := ((ε⁻¹ : ℝ) : ℂ) • u₁ + ((1 - ε⁻¹ : ℝ) : ℂ) • u₂
  obtain ⟨F₁, hF₁_eq, hF₁_norm⟩ := hih₁ ε hε hε1 u
  obtain ⟨F₂, hF₂_eq, hF₂_norm⟩ := hih₂ ε hε hε1 u
  let Fk : H^{2 * (k : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
    ((ε⁻¹ : ℝ) : ℂ) • F₁ + ((1 - ε⁻¹ : ℝ) : ℂ) • F₂
  have hFk_eq :
      BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) Fk =
        chartLocL2 eE x₀ q η hη hη_sub f₁ := by
    have hL : BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) Fk =
        ((ε⁻¹ : ℝ) : ℂ) •
          BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) F₁ +
        ((1 - ε⁻¹ : ℝ) : ℂ) •
          BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) F₂ :=
      BesselPotentialSpace.ext (by simp [Fk])
    have hR : chartLocL2 eE x₀ q η hη hη_sub f₁ =
        ((ε⁻¹ : ℝ) : ℂ) • chartLocL2 eE x₀ q η hη hη_sub u₁ +
        ((1 - ε⁻¹ : ℝ) : ℂ) • chartLocL2 eE x₀ q η hη hη_sub u₂ :=
      clm_add_smul (chartLocL2 eE x₀ q η hη hη_sub) ((ε⁻¹ : ℝ) : ℂ) ((1 - ε⁻¹ : ℝ) : ℂ) u₁ u₂
    rw [hL, hR]
    exact congrArg₂ (fun a b ↦ ((ε⁻¹ : ℝ) : ℂ) • a + ((1 - ε⁻¹ : ℝ) : ℂ) • b) hF₁_eq hF₂_eq
  have hweak : ∀ β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      ⟪embedL2 q (β + dolbeaultLaplacian q β), u₂⟫_ℂ = ⟪embedL2 q β, f₁⟫_ℂ := fun β ↦ by
    dsimp only [f₁]
    rw [hu₂_eq]
    exact dolbeaultResolvent_weak_unit_eq hJ q ε hε β u₁
  obtain ⟨v', hv'_eq, hv'_norm⟩ := hCell u₂ f₁ Fk hweak hFk_eq
  have hdeg : (2 * ((k + 1 : ℕ) : ℝ)) ≤ (2 * (k : ℝ)) + 2 := by push_cast; linarith
  refine ⟨BesselPotentialSpace.inclusion hdeg v', ?_, ?_⟩
  · rw [BesselPotentialSpace.inclusion_inclusion]
    exact hv'_eq
  · have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have hFk_bound : ‖Fk‖ ≤ (C₁ + C₂) * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by
      have h1 : ‖((ε⁻¹ : ℝ) : ℂ) • F₁‖ ≤ C₁ * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
        calc ε⁻¹ * ‖F₁‖ ≤ ε⁻¹ * (C₁ * ε⁻¹ ^ k * √ε ^ L * ‖u‖) :=
              mul_le_mul_of_nonneg_left hF₁_norm (inv_nonneg.mpr hε.le)
          _ = C₁ * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by rw [pow_succ']; ring
      have h2 : ‖((1 - ε⁻¹ : ℝ) : ℂ) • F₂‖ ≤ C₂ * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        calc -(1 - ε⁻¹) * ‖F₂‖ ≤ ε⁻¹ * ‖F₂‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ ≤ ε⁻¹ * (C₂ * ε⁻¹ ^ k * √ε ^ L * ‖u‖) :=
              mul_le_mul_of_nonneg_left hF₂_norm (inv_nonneg.mpr hε.le)
          _ = C₂ * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by rw [pow_succ']; ring
      calc ‖Fk‖ ≤ ‖((ε⁻¹ : ℝ) : ℂ) • F₁‖ + ‖((1 - ε⁻¹ : ℝ) : ℂ) • F₂‖ := norm_add_le _ _
        _ ≤ C₁ * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ + C₂ * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ :=
            add_le_add h1 h2
        _ = (C₁ + C₂) * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by ring
    have hLoc_bound : ‖Loc u₂‖ ≤ ‖Loc‖ * Cagm * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by
      have hloc_eq : Loc u₂ = Loc (smulFunL2 θ hθ q u₂) :=
        (chartLocL2_smulFunL2_eq_of_eq_one eE x₀ q hη hη_sub hθ
          (fun y hy ↦ by
            have hyK : chartPt eE x₀ y ∈ Kη := ⟨y, hy, rfl⟩
            exact (hθ_one.filter_mono (nhds_le_nhdsSet hyK)).self_of_nhds) u₂).symm
      have hpow_ge : 1 ≤ ε⁻¹ ^ (k + 1) := one_le_pow₀ hinv_ge
      calc ‖Loc u₂‖ = ‖Loc (smulFunL2 θ hθ q u₂)‖ := by rw [hloc_eq]
        _ ≤ ‖Loc‖ * ‖smulFunL2 θ hθ q u₂‖ := Loc.le_opNorm _
        _ ≤ ‖Loc‖ * (Cagm * √ε ^ L * ‖u‖) :=
            mul_le_mul_of_nonneg_left (hagm ε hε hε1 u) (norm_nonneg _)
        _ = ‖Loc‖ * Cagm * 1 * √ε ^ L * ‖u‖ := by ring
        _ ≤ ‖Loc‖ * Cagm * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by
            have hnn : 0 ≤ ‖Loc‖ * Cagm := mul_nonneg (norm_nonneg _) hCagm_nn
            have hnn2 : 0 ≤ √ε ^ L * ‖u‖ := by positivity
            calc ‖Loc‖ * Cagm * 1 * √ε ^ L * ‖u‖
                = (‖Loc‖ * Cagm * 1) * (√ε ^ L * ‖u‖) := by ring
              _ ≤ (‖Loc‖ * Cagm * ε⁻¹ ^ (k + 1)) * (√ε ^ L * ‖u‖) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_ge hnn) hnn2
              _ = ‖Loc‖ * Cagm * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by ring
    calc ‖BesselPotentialSpace.inclusion hdeg v'‖
        ≤ ‖v'‖ := BesselPotentialSpace.norm_inclusion_apply_le _ _
      _ ≤ Cell * (‖Fk‖ + ‖Loc u₂‖) := hv'_norm
      _ ≤ Cell * ((C₁ + C₂) * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ +
            ‖Loc‖ * Cagm * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hFk_bound hLoc_bound) hCell_nn
      _ = Cell * (C₁ + C₂ + ‖Loc‖ * Cagm) * ε⁻¹ ^ (k + 1) * √ε ^ L * ‖u‖ := by ring

private theorem exists_chartLocL2_resolventPow_smulFunL2_lift
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ) :
    ∀ (k : ℕ) (m : ℕ), k ≤ m →
      ∀ (L : ℕ) (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ)
        (χ : 𝓢(CoordinateSpace (2 * n), ℂ))
        (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
        (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀),
        Disjoint (chartPt eE x₀ '' tsupport (χ : CoordinateSpace (2 * n) → ℂ)) (tsupport ψ) →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1) (u : DolbeaultL2 E M q),
            ∃ v : H^{2 * (k : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
              BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) v =
                chartLocL2 eE x₀ q χ hχ hχ_sub
                  ((dolbeaultResolvent hJ q ε hε ^ m) (smulFunL2 ψ hψ q u)) ∧
              ‖v‖ ≤ C * ε⁻¹ ^ k * √ε ^ L * ‖u‖ := by
  intro k
  induction k with
  | zero =>
    intro m _ L ψ hψ χ hχ hχ_sub hdisj
    exact exists_chartLocL2_resolventPow_smulFunL2_lift_zero hJ eE x₀ q m L ψ hψ χ hχ hχ_sub hdisj
  | succ k ih =>
    intro m hkm L ψ hψ χ hχ hχ_sub hdisj
    exact exists_chartLocL2_resolventPow_smulFunL2_lift_step hJ eE x₀ q k ih hkm L ψ hψ
      χ hχ hχ_sub hdisj

/-- **Off-diagonal pointwise evaluation bound**: if compact `K` is disjoint from `tsupport ψ`,
then `‖resolventEvalOp x ∘ smulFunL2 ψ‖ ≤ C ε ^ N` uniformly for `x ∈ K` and `ε ∈ (0, 1]`. -/
theorem exists_resolventEvalOp_comp_smulFunL2_le
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) {K : Set M} (hK : IsCompact K) (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ)
    (hdisj : Disjoint K (tsupport ψ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M), x ∈ K →
      ‖resolventEvalOp hJ q ε hε hε1 x ∘L smulFunL2 ψ hψ q‖ ≤ C * ε ^ N := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  have hlocal (x₀ : M) (hx₀ : x₀ ∈ K) :
      ∃ U : Set M, U ∈ 𝓝 x₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M), x ∈ U →
          ‖resolventEvalOp hJ q ε hε hε1 x ∘L smulFunL2 ψ hψ q‖ ≤ C * ε ^ N := by
    let W : Set (CoordinateSpace (2 * n)) :=
      chartDomain eE x₀ ∩ chartPt eE x₀ ⁻¹' (tsupport ψ)ᶜ
    have hW_open : IsOpen W :=
      (contMDiffOn_chartPt eE x₀).continuousOn.isOpen_inter_preimage
        (isOpen_chartDomain eE x₀) (isClosed_tsupport ψ).isOpen_compl
    have hy₀_W : chartMap eE x₀ x₀ ∈ W :=
      ⟨chartMap_mem_chartDomain eE x₀ (mem_chart_source E x₀), by
        rw [mem_preimage, chartPt_chartMap eE x₀ (mem_chart_source E x₀)]
        exact Set.disjoint_left.mp hdisj hx₀⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open _ hy₀_W
    let r2 := r / 2
    have hr2_pos : 0 < r2 := half_pos hr_pos
    let Kc : Set (CoordinateSpace (2 * n)) := Metric.closedBall (chartMap eE x₀ x₀) r2
    have hKc_comp : IsCompact Kc := isCompact_closedBall _ _
    have hKc_W : Kc ⊆ W :=
      (Metric.closedBall_subset_ball (by dsimp only [r2]; linarith)).trans hr_sub
    have hKc_dom : Kc ⊆ chartDomain eE x₀ := hKc_W.trans Set.inter_subset_left
    obtain ⟨χ, hχ, hχ_W, hχ_one⟩ :=
      exists_schwartz_one_nhds_tsupport_subset_open hKc_comp hW_open hKc_W
    have hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀ :=
      hχ_W.trans Set.inter_subset_left
    have hχ_disj :
        Disjoint (chartPt eE x₀ '' tsupport (χ : CoordinateSpace (2 * n) → ℂ)) (tsupport ψ) :=
      Set.disjoint_left.mpr fun _ ⟨y, hy, hyx⟩ hxψ ↦ (hχ_W hy).2 (hyx ▸ hxψ)
    let L : ℕ := 2 * (n + 1 + N)
    obtain ⟨C₁, hC₁_nn, hlift⟩ :=
      exists_chartLocL2_resolventPow_smulFunL2_lift hJ eE x₀ q (n + 1) (n + 1) le_rfl L
        ψ hψ χ hχ hχ_sub hχ_disj
    have hdim : Module.finrank ℝ (CoordinateSpace (2 * n)) < 2 * (2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [finrank_euclideanSpace_fin]
      push_cast; linarith
    obtain ⟨CS, hCS_nn, hSob⟩ :=
      TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
        (E := CoordinateSpace (2 * n)) (F := ↥(zeroQSubmodule n q)) hdim
    obtain ⟨MH, hMH_nn, hMH⟩ := exists_chartMetricOp_upper_bound eE x₀ q hKc_comp hKc_dom
    obtain ⟨cvol, hcvol_pos, hcvol⟩ := exists_chartVolumeDensity_lower_bound eE x₀ hKc_comp hKc_dom
    let C : ℝ := √(MH / cvol) * CS * C₁
    have hC_nn : 0 ≤ C := by positivity
    let U : Set M := (chartAt E x₀).source ∩ chartMap eE x₀ ⁻¹' Metric.ball (chartMap eE x₀ x₀) r2
    have hU_nhds : U ∈ 𝓝 x₀ := by
      have hopen : IsOpen U :=
        (continuousOn_chartMap eE x₀).isOpen_inter_preimage
          (chartAt E x₀).open_source Metric.isOpen_ball
      exact hopen.mem_nhds ⟨mem_chart_source E x₀, Metric.mem_ball_self hr2_pos⟩
    refine ⟨U, hU_nhds, C, hC_nn, fun ε hε hε1 x hx ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    refine (denseRange_embedL2 q).induction_on u
      (isClosed_le ((resolventEvalOp hJ q ε hε hε1 x ∘L smulFunL2 ψ hψ q).continuous.norm)
        (continuous_const.mul continuous_norm)) fun α ↦ ?_
    change ‖resolventEvalOp hJ q ε hε hε1 x (smulFunL2 ψ hψ q (embedL2 q α))‖ ≤ _
    rw [smulFunL2_embedL2, resolventEvalOp_embedL2, zeroQFiber_norm_eq_sqrt, evalZeroQFiber_val]
    let β := resolventPowSmooth hJ q ε hε hε1 (n + 1) (smulFunType ψ hψ α)
    obtain ⟨v, hv_eq, hv_norm⟩ := hlift ε hε hε1 (embedL2 q α)
    have hv_eq' :
        BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ)) v =
          chartLocL2 eE x₀ q χ hχ hχ_sub (embedL2 q β) := by
      rw [hv_eq, embedL2_resolventPowSmooth, smulFunL2_embedL2]
    obtain ⟨hw, hw_eq⟩ := memSobolev_toLp_of_inclusion_eq (by positivity) hv_eq'
    have hae_norm : ∀ᵐ y ∂volume, ‖χ y • chartZeroQ eE x₀ β y‖ ≤ CS * ‖v‖ := by
      filter_upwards [hSob hw, chartLocL2_embedL2_toLp eE x₀ q χ hχ hχ_sub β] with y h1 h2
      rw [← h2, ← hw_eq]; exact h1
    have hcont_g : Continuous (fun y ↦ χ y • chartZeroQ eE x₀ β y) :=
      (contDiff_mul_chartZeroQ eE x₀ χ hχ_sub β).continuous
    have hle_everywhere :
        ∀ y : CoordinateSpace (2 * n), ‖χ y • chartZeroQ eE x₀ β y‖ ≤ CS * ‖v‖ := by
      intro y
      by_contra hlt
      push Not at hlt
      let S_gt := {z : CoordinateSpace (2 * n) | CS * ‖v‖ < ‖χ z • chartZeroQ eE x₀ β z‖}
      have hpos : 0 < volume S_gt := (isOpen_lt continuous_const hcont_g.norm).measure_pos volume
        ⟨y, hlt⟩
      have hzero : volume S_gt = 0 := by
        rw [ae_iff] at hae_norm
        exact measure_mono_null (fun z hz ↦ not_le.mpr hz) hae_norm
      exact hpos.ne' hzero
    let y := chartMap eE x₀ x
    have hyK : y ∈ Kc := Metric.ball_subset_closedBall hx.2
    have hyU : y ∈ chartDomain eE x₀ := hKc_dom hyK
    have hpt : chartPt eE x₀ y = x := chartPt_chartMap eE x₀ hx.1
    have hpow_simp : ε⁻¹ ^ (n + 1) * √ε ^ L = ε ^ N := by
      dsimp only [L]
      rw [pow_mul, Real.sq_sqrt hε.le, pow_add ε (n + 1) N, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hε.ne', one_pow, one_mul]
    have hnorm_cz : ‖chartZeroQ eE x₀ β y‖ ≤ CS * C₁ * ε ^ N * ‖embedL2 q α‖ := by
      have h1 := hle_everywhere y
      rw [(hχ_one y hyK).self_of_nhds, one_smul] at h1
      calc ‖chartZeroQ eE x₀ β y‖ ≤ CS * ‖v‖ := h1
        _ ≤ CS * (C₁ * ε⁻¹ ^ (n + 1) * √ε ^ L * ‖embedL2 q α‖) :=
            mul_le_mul_of_nonneg_left hv_norm hCS_nn
        _ = CS * C₁ * (ε⁻¹ ^ (n + 1) * √ε ^ L) * ‖embedL2 q α‖ := by ring
        _ = CS * C₁ * ε ^ N * ‖embedL2 q α‖ := by rw [hpow_simp]
    have hinner := inner_chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y) (chartZeroQ eE x₀ β y)
    dsimp only at hinner
    rw [chartLiftForm_chartZeroQ eE x₀ β hyU, hpt, hermitianFormInner_self_eq_ofReal] at hinner
    have hre :
        (⟪chartZeroQ eE x₀ β y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y)⟫_ℂ).re =
          (haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ x) *
            hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) := by
      rw [hinner, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hvol_le : cvol ≤ haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ x := by
      simpa [hpt] using hcvol y hyK
    have hsq_form : hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) ≤
        (MH / cvol) * ‖chartZeroQ eE x₀ β y‖ ^ 2 := by
      have hnn := hermitianFormNormSq_nonneg (V := TangentSpace 𝓘(ℝ, E) x) (k := 0 + q) (β.1.1 x)
      have h1 : cvol * hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) ≤
          MH * ‖chartZeroQ eE x₀ β y‖ ^ 2 := by
        calc cvol * hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x)
            ≤ (haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ x) *
                hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x) :=
              mul_le_mul_of_nonneg_right hvol_le hnn
          _ = (⟪chartZeroQ eE x₀ β y,
                chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y)⟫_ℂ).re := hre.symm
          _ ≤ MH * ‖chartZeroQ eE x₀ β y‖ ^ 2 := hMH y hyK _
      rw [div_mul_eq_mul_div, le_div_iff₀ hcvol_pos, mul_comm _ cvol]
      exact h1
    calc √(hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) x) (0 + q) (β.1.1 x))
        ≤ √((MH / cvol) * ‖chartZeroQ eE x₀ β y‖ ^ 2) := Real.sqrt_le_sqrt hsq_form
      _ = √(MH / cvol) * ‖chartZeroQ eE x₀ β y‖ := by
          rw [Real.sqrt_mul (div_nonneg hMH_nn hcvol_pos.le), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ √(MH / cvol) * (CS * C₁ * ε ^ N * ‖embedL2 q α‖) :=
          mul_le_mul_of_nonneg_left hnorm_cz (Real.sqrt_nonneg _)
      _ = C * ε ^ N * ‖embedL2 q α‖ := by dsimp only [C]; ring
  choose U hU_nhds C hC_nn hC_le using hlocal
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ U x hx) (fun x hx ↦ hU_nhds x hx)
  refine ⟨∑ p ∈ t, C p.1 p.2, Finset.sum_nonneg fun p _ ↦ hC_nn p.1 p.2, fun ε hε hε1 x hx ↦ ?_⟩
  obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp (ht hx)
  have h1 := hC_le p.1 p.2 ε hε hε1 x hxp
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun r _ ↦ hC_nn r.1 r.2) hpt) (pow_nonneg hε.le N))

/-- **Off-diagonal kernel decay**: for disjoint compact sets `A, B ⊆ M` and any `N : ℕ`,
`‖resolventEvalOp y ∘ resolventKernelOp x‖ ≤ C ε ^ N` uniformly for `x ∈ A`, `y ∈ B`,
`ε ∈ (0, 1]`. -/
theorem exists_resolventEvalOp_comp_resolventKernelOp_le_of_disjoint
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) {A B : Set M} (hA : IsCompact A) (hB : IsCompact B) (hdisj : Disjoint A B) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x y : M), x ∈ A → y ∈ B →
      ‖resolventEvalOp hJ q ε hε hε1 y ∘L resolventKernelOp hJ q ε hε hε1 x‖ ≤ C * ε ^ N := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let n := Module.finrank ℂ E
  obtain ⟨ψ, hψ, hψ_one, -, hψ_sub, -⟩ :=
    hA.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, E)) hB.isClosed.isOpen_compl hdisj.subset_compl_right
  have hdisj_B : Disjoint B (tsupport ψ) :=
    Set.disjoint_right.mpr fun x hx ↦ hψ_sub hx
  let ψ' : M → ℝ := fun x ↦ 1 - ψ x
  have hψ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ' := contMDiff_const.sub hψ
  have hdisj_A : Disjoint A (tsupport ψ') := by
    obtain ⟨V, hV_open, hV_sub, hV_one⟩ := mem_nhdsSet_iff_exists.mp hψ_one
    refine Set.disjoint_left.mpr fun x hxA hxψ' ↦ ?_
    have hnot : x ∉ tsupport ψ' := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hV_open.mem_nhds (hV_sub hxA)] with z hz
      have hψz : ψ z = 1 := hV_one hz
      simp [ψ', hψz]
    exact hnot hxψ'
  obtain ⟨CB, hCB_nn, hCB⟩ :=
    exists_resolventEvalOp_comp_smulFunL2_le hJ q hB ψ hψ hdisj_B (N + (n + 1))
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_resolventEvalOp_comp_smulFunL2_le hJ q hA ψ' hψ' hdisj_A (N + (n + 1))
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_resolventEvalOp_norm_bound hJ q
  refine ⟨(CB + CA) * C₀, by positivity, fun ε hε hε1 x y hxA hyB ↦ ?_⟩
  have hsplit :
      smulFunL2 ψ hψ q + smulFunL2 ψ' hψ' q = ContinuousLinearMap.id ℂ (DolbeaultL2 E M q) := by
    have h1 : (fun z : M ↦ ψ z + ψ' z) = fun _ ↦ (1 : ℝ) := funext fun z ↦ by simp [ψ']
    rw [← smulFunL2_add hψ hψ' q]
    convert smulFunL2_one (E := E) (M := M) q using 1
    refine dolbeaultL2_clm_ext fun α ↦ ?_
    rw [smulFunL2_embedL2, smulFunL2_embedL2]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext z
    simp [coe_smulFunType, coe_smulFunForm, h1]
  have hop_eq :
      resolventEvalOp hJ q ε hε hε1 y ∘L resolventKernelOp hJ q ε hε hε1 x =
        (resolventEvalOp hJ q ε hε hε1 y ∘L smulFunL2 ψ hψ q) ∘L
          resolventKernelOp hJ q ε hε hε1 x +
        resolventEvalOp hJ q ε hε hε1 y ∘L
          (smulFunL2 ψ' hψ' q ∘L resolventKernelOp hJ q ε hε hε1 x) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hmw : resolventKernelOp hJ q ε hε hε1 x w =
        smulFunL2 ψ hψ q (resolventKernelOp hJ q ε hε hε1 x w) +
          smulFunL2 ψ' hψ' q (resolventKernelOp hJ q ε hε hε1 x w) := by
      have h := congrArg (fun T : DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q ↦
        T (resolventKernelOp hJ q ε hε hε1 x w)) hsplit
      simpa using h.symm
    change resolventEvalOp hJ q ε hε hε1 y (resolventKernelOp hJ q ε hε hε1 x w) = _
    rw [hmw, map_add]
    rfl
  have hadj :
      (smulFunL2 ψ' hψ' q ∘L resolventKernelOp hJ q ε hε hε1 x).adjoint =
        resolventEvalOp hJ q ε hε hε1 x ∘L smulFunL2 ψ' hψ' q := by
    apply ContinuousLinearMap.ext
    intro u
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪smulFunL2 ψ' hψ' q (resolventKernelOp hJ q ε hε hε1 x w), u⟫_ℂ =
      ⟪w, resolventEvalOp hJ q ε hε hε1 x (smulFunL2 ψ' hψ' q u)⟫_ℂ
    rw [smulFunL2_inner_left, resolventKernelOp_inner_left]
  have hnorm_adj :
      ‖smulFunL2 ψ' hψ' q ∘L resolventKernelOp hJ q ε hε hε1 x‖ =
        ‖resolventEvalOp hJ q ε hε hε1 x ∘L smulFunL2 ψ' hψ' q‖ := by
    rw [← ContinuousLinearMap.adjoint.norm_map, hadj]
  have hpow_cancel : ε ^ (N + (n + 1)) * ε⁻¹ ^ (n + 1) = ε ^ N := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, mul_one]
  have ht1 :
      ‖(resolventEvalOp hJ q ε hε hε1 y ∘L smulFunL2 ψ hψ q) ∘L
          resolventKernelOp hJ q ε hε hε1 x‖ ≤ CB * C₀ * ε ^ N := by
    calc ‖(resolventEvalOp hJ q ε hε hε1 y ∘L smulFunL2 ψ hψ q) ∘L
            resolventKernelOp hJ q ε hε hε1 x‖
        ≤ ‖resolventEvalOp hJ q ε hε hε1 y ∘L smulFunL2 ψ hψ q‖ *
            ‖resolventKernelOp hJ q ε hε hε1 x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (CB * ε ^ (N + (n + 1))) * (C₀ * ε⁻¹ ^ (n + 1)) := by
          rw [norm_resolventKernelOp_eq]
          exact mul_le_mul (hCB ε hε hε1 y hyB) (hC₀ ε hε hε1 x) (norm_nonneg _) (by positivity)
      _ = CB * C₀ * (ε ^ (N + (n + 1)) * ε⁻¹ ^ (n + 1)) := by ring
      _ = CB * C₀ * ε ^ N := by rw [hpow_cancel]
  have ht2 :
      ‖resolventEvalOp hJ q ε hε hε1 y ∘L
          (smulFunL2 ψ' hψ' q ∘L resolventKernelOp hJ q ε hε hε1 x)‖ ≤ CA * C₀ * ε ^ N := by
    calc ‖resolventEvalOp hJ q ε hε hε1 y ∘L
            (smulFunL2 ψ' hψ' q ∘L resolventKernelOp hJ q ε hε hε1 x)‖
        ≤ ‖resolventEvalOp hJ q ε hε hε1 y‖ *
            ‖smulFunL2 ψ' hψ' q ∘L resolventKernelOp hJ q ε hε hε1 x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖resolventEvalOp hJ q ε hε hε1 y‖ *
            ‖resolventEvalOp hJ q ε hε hε1 x ∘L smulFunL2 ψ' hψ' q‖ := by rw [hnorm_adj]
      _ ≤ (C₀ * ε⁻¹ ^ (n + 1)) * (CA * ε ^ (N + (n + 1))) :=
          mul_le_mul (hC₀ ε hε hε1 y) (hCA ε hε hε1 x hxA) (norm_nonneg _) (by positivity)
      _ = CA * C₀ * (ε ^ (N + (n + 1)) * ε⁻¹ ^ (n + 1)) := by ring
      _ = CA * C₀ * ε ^ N := by rw [hpow_cancel]
  rw [hop_eq]
  calc ‖(resolventEvalOp hJ q ε hε hε1 y ∘L smulFunL2 ψ hψ q) ∘L
            resolventKernelOp hJ q ε hε hε1 x +
          resolventEvalOp hJ q ε hε hε1 y ∘L
            (smulFunL2 ψ' hψ' q ∘L resolventKernelOp hJ q ε hε hε1 x)‖
      ≤ CB * C₀ * ε ^ N + CA * C₀ * ε ^ N := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    _ = (CB + CA) * C₀ * ε ^ N := by ring

/-- **Uniform `O(ε^N)` bound for `kernelTraceIntegrand` away from fixed points**: on any compact
set `K ⊆ M` containing no fixed points of `f`, `‖kernelTraceIntegrand ... x‖ ≤ C ε ^ N`. -/
theorem exists_norm_kernelTraceIntegrand_le_of_no_fixedPt
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) {K : Set M} (hK : IsCompact K) (hno : ∀ x ∈ K, f x ≠ x) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M), x ∈ K →
      ‖kernelTraceIntegrand hJ hJf q ε hε hε1 x‖ ≤ C * ε ^ N := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_fiberPullback_norm_bound hf hJf q
  have hlocal (x₀ : M) (hx₀ : x₀ ∈ K) :
      ∃ A : Set M, A ∈ 𝓝 x₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M), x ∈ A →
          ‖resolventEvalOp hJ q ε hε hε1 (f x) ∘L resolventKernelOp hJ q ε hε hε1 x‖ ≤
            C * ε ^ N := by
    obtain ⟨U, V, hU_open, hV_open, hx₀U, hfx₀V, hUV_disj⟩ := t2_separation (hno x₀ hx₀).symm
    have hW_open : IsOpen (U ∩ f ⁻¹' V) := hU_open.inter (hV_open.preimage hf.continuous)
    obtain ⟨A, hA_comp, hxA_int, hA_sub⟩ := exists_compact_subset hW_open ⟨hx₀U, hfx₀V⟩
    have hA_nhds : A ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hxA_int
    have hB_comp : IsCompact (f '' A) := hA_comp.image hf.continuous
    have hAB_disj : Disjoint A (f '' A) := by
      refine Set.disjoint_left.mpr fun z hzA ⟨w, hwA, hwz⟩ ↦ ?_
      exact Set.disjoint_left.mp hUV_disj (hA_sub hzA).1 (hwz ▸ (hA_sub hwA).2)
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_resolventEvalOp_comp_resolventKernelOp_le_of_disjoint hJ q hA_comp hB_comp hAB_disj N
    exact ⟨A, hA_nhds, C, hC_nn, fun ε hε hε1 x hx ↦ hC ε hε hε1 x (f x) hx ⟨x, hx, rfl⟩⟩
  choose A hA_nhds C hC_nn hC_le using hlocal
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ A x hx) (fun x hx ↦ hA_nhds x hx)
  let d : ℝ := (Module.finrank ℂ ↥(zeroQSubmodule n q) : ℝ)
  let Ctot : ℝ := d * Mf * ∑ p ∈ t, C p.1 p.2
  have hCtot_nn : 0 ≤ Ctot :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ hC_nn p.1 p.2)
  refine ⟨Ctot, hCtot_nn, fun ε hε hε1 x hxK ↦ ?_⟩
  obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp (ht hxK)
  have hop : ‖resolventEvalOp hJ q ε hε hε1 (f x) ∘L resolventKernelOp hJ q ε hε hε1 x‖ ≤
      (∑ r ∈ t, C r.1 r.2) * ε ^ N :=
    (hC_le p.1 p.2 ε hε hε1 x hxp).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun r _ ↦ hC_nn r.1 r.2) hpt) (pow_nonneg hε.le N))
  calc ‖kernelTraceIntegrand hJ hJf q ε hε hε1 x‖
      ≤ (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) *
          ‖fiberPullback hJf q x ∘L
            (resolventEvalOp hJ q ε hε hε1 (f x) ∘L resolventKernelOp hJ q ε hε hε1 x)‖ :=
        norm_kernelTraceIntegrand_le hJ hJf q ε hε hε1 x
    _ = d * ‖fiberPullback hJf q x ∘L
          (resolventEvalOp hJ q ε hε hε1 (f x) ∘L resolventKernelOp hJ q ε hε hε1 x)‖ := by
        rw [finrank_zeroQFiber_eq eE q x]
    _ ≤ d * (‖fiberPullback hJf q x‖ *
          ‖resolventEvalOp hJ q ε hε hε1 (f x) ∘L resolventKernelOp hJ q ε hε hε1 x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
    _ ≤ d * (Mf * ((∑ r ∈ t, C r.1 r.2) * ε ^ N)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hMf x) hop (norm_nonneg _) (by positivity)) (by positivity)
    _ = Ctot * ε ^ N := by dsimp only [Ctot]; ring

/-- **Off-diagonal integral vanishing**: on any compact set `K ⊆ M` free of fixed points of `f`,
the integral of `kernelTraceIntegrand` over `K` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_kernelTraceIntegrand_zero_of_no_fixedPt
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) {K : Set M} (hK : IsCompact K) (hno : ∀ x ∈ K, f x ≠ x) :
    Tendsto
      (fun ε : ℝ ↦ if h : 0 < ε ∧ ε ≤ 1 then
        ∫ x in K, kernelTraceIntegrand hJ hJf q ε h.1 h.2 x ∂(dolbeaultMeasure E M)
      else 0)
      (𝓝[>] 0) (𝓝 0) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsFiniteMeasure (dolbeaultMeasure E M) := isFiniteMeasure_dolbeaultMeasure
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_kernelTraceIntegrand_le_of_no_fixedPt hJ hf hJf q hK hno 1
  have hlim : Tendsto (fun ε : ℝ ↦ (C * (dolbeaultMeasure E M).real K) * ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (C * (dolbeaultMeasure E M).real K) * ε) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (C * (dolbeaultMeasure E M).real K) * ε) (𝓝 0)
          (𝓝 ((C * (dolbeaultMeasure E M).real K) * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa only [mul_zero] using h0
    exact h1.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hcond : 0 < ε ∧ ε ≤ 1 := ⟨hε0, hε1.le⟩
  simp only [hcond]
  calc ‖∫ x in K, kernelTraceIntegrand hJ hJf q ε hε0 hε1.le x ∂(dolbeaultMeasure E M)‖
      ≤ ∫ x in K, ‖kernelTraceIntegrand hJ hJf q ε hε0 hε1.le x‖ ∂(dolbeaultMeasure E M) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _x in K, C * ε ∂(dolbeaultMeasure E M) := by
        refine setIntegral_mono_on
          (integrable_kernelTraceIntegrand hJ hf hJf q ε hε0 hε1.le).norm.integrableOn
          (integrable_const (C * ε)).integrableOn hK.measurableSet fun x hx ↦ ?_
        simpa [pow_one] using hC ε hε0 hε1.le x hx
    _ = C * (dolbeaultMeasure E M).real K * ε := by
        rw [setIntegral_const, smul_eq_mul]
        ring

end OffDiagonalKernel

end TauCeti
