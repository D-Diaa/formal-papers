/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation

import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Gaussian Conditional Mutual Information and Orthogonal Projection Continuity

This module establishes closed-form mutual and conditional mutual information formulas for scalar
and finite-dimensional inner-product Gaussian channels, measurable shift and sufficient-statistic
invariance of conditional mutual information, and continuity of orthogonal projection residual norms
via Gram matrices. All results are proved unconditionally under standard Lean axioms.

## Main results

* `InformationTheory.mutualInfoRV_gaussian_linear`,
  `InformationTheory.toReal_mutualInfoRV_gaussian_linear`: mutual information
  `I_P(X; c X + N) = 2⁻¹ * log (1 + c ^ 2 * vX / vN)` for independent centered real Gaussian
  variables.
* `InformationTheory.condMutualInfoRV_eq_mutualInfoRV_of_indepFun`,
  `InformationTheory.condMutualInfoRV_add_measurable_left`,
  `InformationTheory.condMutualInfoRV_add_measurable_right`,
  `InformationTheory.condMutualInfoRV_add_measurable_left_right`,
  `InformationTheory.condMutualInfoRV_eq_proj_of_indepFun`: invariance of conditional mutual
  information under independence from the conditioning variable, conditioning-measurable shifts, and
  sufficient-statistic projections.
* `InformationTheory.condMutualInfoRV_gaussian_affine_residual`,
  `InformationTheory.toReal_condMutualInfoRV_gaussian_affine_residual`,
  `InformationTheory.toReal_condMutualInfoRV_gaussian_inner_eq`: closed-form conditional mutual
  information for conditionally affine and finite-dimensional inner-product Gaussian observations.
* `InformationTheory.linearIndependent_of_upperTriangular`,
  `InformationTheory.tendsto_sq_norm_sub_orthogonalProjection`: upper-triangular inner-product
  linear independence and continuity of orthogonal projection residual norms.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `doi:10.1002/047174882x`, `ISBN 978-0-471-24195-9`, `Zbl 1140.94001`.
* C. E. Shannon, *A Mathematical Theory of Communication*, Bell System Technical Journal 27 (1948),
  no. 3, 379–423, `doi:10.1002/j.1538-7305.1948.tb01338.x`, `Zbl 1154.94303`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace

namespace InformationTheory

section ScalarGaussianChannel

private noncomputable def linearGaussianKernel (c : ℝ) (vN : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := gaussianReal (c * x) vN
  measurable' := by fun_prop

private instance instIsMarkovKernel_linearGaussianKernel (c : ℝ) (vN : ℝ≥0) :
    IsMarkovKernel (linearGaussianKernel c vN) :=
  ⟨fun x ↦ by dsimp [linearGaussianKernel]; infer_instance⟩

private lemma half_log_one_add_snr_nonneg {vX vN : ℝ≥0} (hvX : vX ≠ 0) (hvN : vN ≠ 0) (c : ℝ) :
    0 ≤ 2⁻¹ * Real.log (1 + c ^ 2 * (vX : ℝ) / (vN : ℝ)) := by
  have hvX_pos : (0 : ℝ) < (vX : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvX)
  have hvN_pos : (0 : ℝ) < (vN : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN)
  refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
  linarith [div_nonneg (mul_nonneg (sq_nonneg c) hvX_pos.le) hvN_pos.le]

private lemma map_prod_linear_eq_compProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X N : Ω → ℝ} {vX vN : ℝ≥0}
    (hind : IndepFun X N P)
    (hX : HasLaw X (gaussianReal 0 vX) P) (hN : HasLaw N (gaussianReal 0 vN) P) (c : ℝ) :
    (P.map fun ω ↦ (X ω, c * X ω + N ω)) =
      (gaussianReal 0 vX) ⊗ₘ (linearGaussianKernel c vN) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, c * p.1 + p.2)
  have hφ : Measurable φ := by fun_prop
  have hmap_φ : (P.map fun ω ↦ (X ω, c * X ω + N ω)) =
      (P.map fun ω ↦ (X ω, N ω)).map φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable
      (hX.aemeasurable.prodMk hN.aemeasurable)]
    rfl
  have hind_prod : P.map (fun ω ↦ (X ω, N ω)) =
      (gaussianReal 0 vX).prod (gaussianReal 0 vN) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable).1 hind,
      hX.map_eq, hN.map_eq]
  rw [hmap_φ, hind_prod]
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.prod_apply (hφ hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (φ ⁻¹' s) = (c * x + ·) ⁻¹' (Prod.mk x ⁻¹' s) := by ext y; rfl
  rw [hpre, ← Measure.map_apply (measurable_const_add (c * x)) (measurable_prodMk_left hs),
    gaussianReal_map_const_add (c * x), zero_add]
  rfl

private lemma comp_linearGaussianKernel_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℝ} {vX vN vY : ℝ≥0}
    (hind : IndepFun X N P)
    (hX : HasLaw X (gaussianReal 0 vX) P) (hN : HasLaw N (gaussianReal 0 vN) P) (c : ℝ)
    (hvY_val : (vY : ℝ) = c ^ 2 * (vX : ℝ) + (vN : ℝ)) :
    (linearGaussianKernel c vN) ∘ₘ (gaussianReal 0 vX) = gaussianReal 0 vY := by
  have hY_meas : AEMeasurable (fun ω ↦ c * X ω + N ω) P :=
    ((measurable_const_mul c).comp_aemeasurable hX.aemeasurable).add hN.aemeasurable
  have hsnd : ((gaussianReal 0 vX) ⊗ₘ (linearGaussianKernel c vN)).snd =
      P.map (fun ω ↦ c * X ω + N ω) := by
    rw [← map_prod_linear_eq_compProd hind hX hN c,
      Measure.snd_map_prodMk₀ hX.aemeasurable hY_meas]
  rw [← Measure.snd_compProd, hsnd]
  have hcX : HasLaw (fun ω ↦ c * X ω)
      (gaussianReal (c * 0) (NNReal.mk (c ^ 2) (sq_nonneg c) * vX)) P :=
    gaussianReal_const_mul hX c
  have hind_c : IndepFun (fun ω ↦ c * X ω) N P :=
    hind.comp (measurable_const_mul c) measurable_id
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind_c hcX hN
  rw [mul_zero, zero_add] at hsum
  refine hsum.trans ?_
  congr 1; ext; simp [hvY_val]

/-- **Exact scalar Gaussian mutual information**: if $X \sim \mathcal{N}(0, v_X)$ and
$N \sim \mathcal{N}(0, v_N)$ are independent real Gaussian random variables with $v_X, v_N > 0$,
then for every $c \in \mathbb{R}$,
$I_P(X; c X + N) = \frac{1}{2} \log(1 + c^2 v_X / v_N)$. -/
theorem mutualInfoRV_gaussian_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X N : Ω → ℝ} {vX vN : ℝ≥0}
    (hvX : vX ≠ 0) (hvN : vN ≠ 0) (hind : IndepFun X N P)
    (hX : HasLaw X (gaussianReal 0 vX) P) (hN : HasLaw N (gaussianReal 0 vN) P) (c : ℝ) :
    mutualInfoRV X (fun ω ↦ c * X ω + N ω) P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + c ^ 2 * (vX : ℝ) / (vN : ℝ))) := by
  -- Step 1: Disintegrate the joint law as a Gaussian kernel and identify the output variance `vY`.
  let vY : ℝ≥0 := NNReal.mk (c ^ 2) (sq_nonneg c) * vX + vN
  have hvY : vY ≠ 0 := add_ne_zero.mpr (Or.inr hvN)
  have hvN_pos : (0 : ℝ) < (vN : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN)
  have hvY_pos : (0 : ℝ) < (vY : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY)
  have hvY_val : (vY : ℝ) = c ^ 2 * (vX : ℝ) + (vN : ℝ) := by
    simp [vY]
  rw [mutualInfoRV_def, map_prod_linear_eq_compProd hind hX hN c, ← channelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv,
    comp_linearGaussianKernel_gaussianReal hind hX hN c hvY_val]
  -- Step 2: Evaluate the pointwise Gaussian KL integrand and pass from `lintegral` to `integral`.
  let f : ℝ → ℝ := fun x ↦
    2⁻¹ * (Real.log ((vY : ℝ) / (vN : ℝ)) + ((vN : ℝ) + (c * x - 0) ^ 2) / (vY : ℝ) - 1)
  have hpoint : ∀ x : ℝ,
      klDiv (linearGaussianKernel c vN x) (gaussianReal 0 vY) = ENNReal.ofReal (f x) := fun x ↦ by
    dsimp only [linearGaussianKernel, f]
    exact klDiv_gaussianReal (c * x) 0 hvN hvY
  rw [lintegral_congr hpoint]
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    have htr := toReal_klDiv_gaussianReal (c * x) 0 hvN hvY
    change (klDiv (gaussianReal (c * x) vN) (gaussianReal 0 vY)).toReal = f x at htr
    rw [← htr]
    exact ENNReal.toReal_nonneg
  have hquad_eq : (fun x : ℝ ↦ (c * x - 0) ^ 2) = fun x : ℝ ↦ c ^ 2 * x ^ 2 := by ext x; ring
  have hquad_int : Integrable (fun x : ℝ ↦ (c * x - 0) ^ 2) (gaussianReal 0 vX) := by
    rw [hquad_eq]
    exact (memLp_id_gaussianReal 2).integrable_sq.const_mul (c ^ 2)
  have hnum_int : Integrable (fun x : ℝ ↦ (vN : ℝ) + (c * x - 0) ^ 2) (gaussianReal 0 vX) :=
    (integrable_const _).add hquad_int
  have hf_int : Integrable f (gaussianReal 0 vX) :=
    (((integrable_const _).add (hnum_int.div_const _)).sub (integrable_const _)).const_mul 2⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn) (half_log_one_add_snr_nonneg hvX hvN c)]
  -- Step 3: Integrate the quadratic term using `E[X ^ 2] = vX` and simplify the SNR ratio.
  have hquad_val : ∫ x : ℝ, (c * x - 0) ^ 2 ∂(gaussianReal 0 vX) = c ^ 2 * (vX : ℝ) := by
    have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 vX) = (vX : ℝ) := by
      have h := integral_sub_sq_eq_variance_add_sq (P := gaussianReal 0 vX)
        (memLp_id_gaussianReal 2) 0
      simpa [variance_id_gaussianReal, integral_id_gaussianReal] using h
    rw [hquad_eq, integral_const_mul, hvar]
  have hint_val : ∫ x : ℝ, f x ∂(gaussianReal 0 vX) =
      2⁻¹ * (Real.log ((vY : ℝ) / (vN : ℝ)) +
        ((vN : ℝ) + c ^ 2 * (vX : ℝ)) / (vY : ℝ) - 1) := by
    dsimp only [f]
    rw [integral_const_mul,
      integral_sub (f := fun x ↦ Real.log ((vY : ℝ) / (vN : ℝ)) +
        ((vN : ℝ) + (c * x - 0) ^ 2) / (vY : ℝ)) (g := fun _ ↦ (1 : ℝ))
        ((integrable_const _).add (hnum_int.div_const _)) (integrable_const _),
      integral_add (f := fun _ ↦ Real.log ((vY : ℝ) / (vN : ℝ)))
        (g := fun x ↦ ((vN : ℝ) + (c * x - 0) ^ 2) / (vY : ℝ))
        (integrable_const _) (hnum_int.div_const _), integral_div,
      integral_add (f := fun _ ↦ (vN : ℝ)) (g := fun x ↦ (c * x - 0) ^ 2)
        (integrable_const _) hquad_int, integral_const, integral_const,
      integral_const, probReal_univ, smul_eq_mul, one_mul, one_smul, one_smul, hquad_val]
  rw [hint_val]
  have hquot_one : ((vN : ℝ) + c ^ 2 * (vX : ℝ)) / (vY : ℝ) = 1 := by
    rw [div_eq_one_iff_eq hvY_pos.ne', hvY_val]; ring
  have hratio : (vY : ℝ) / (vN : ℝ) = 1 + c ^ 2 * (vX : ℝ) / (vN : ℝ) := by
    rw [hvY_val, add_div, div_self hvN_pos.ne']; ring
  rw [hquot_one, hratio]; ring

/-- Real-valued scalar Gaussian mutual information in nats:
$(I_P(X; c X + N))_{\mathbb{R}} = \frac{1}{2} \log(1 + c^2 v_X / v_N)$. -/
theorem toReal_mutualInfoRV_gaussian_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X N : Ω → ℝ} {vX vN : ℝ≥0}
    (hvX : vX ≠ 0) (hvN : vN ≠ 0) (hind : IndepFun X N P)
    (hX : HasLaw X (gaussianReal 0 vX) P) (hN : HasLaw N (gaussianReal 0 vN) P) (c : ℝ) :
    (mutualInfoRV X (fun ω ↦ c * X ω + N ω) P).toReal =
      2⁻¹ * Real.log (1 + c ^ 2 * (vX : ℝ) / (vN : ℝ)) := by
  rw [mutualInfoRV_gaussian_linear hvX hvN hind hX hN c,
    ENNReal.toReal_ofReal (half_log_one_add_snr_nonneg hvX hvN c)]

end ScalarGaussianChannel

section ConditionalInvariance

/-- **Conditional mutual information under independence from the conditioning variable**: if
$(A, B)$ is independent of $C$ under $P$, then $I_P(A; B \mid C) = I_P(A; B)$. -/
theorem condMutualInfoRV_eq_mutualInfoRV_of_indepFun
    {Ω α β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hind : (fun ω ↦ (A ω, B ω)) ⟂ᵢ[P] C) :
    condMutualInfoRV A B C P = mutualInfoRV A B P := by
  let ρ : Measure (γ × (α × β)) := P.map fun ω ↦ (C ω, (A ω, B ω))
  let μAB : Measure (α × β) := P.map fun ω ↦ (A ω, B ω)
  have hm_ρ : AEMeasurable (fun ω ↦ (C ω, (A ω, B ω))) P := hC.prodMk (hA.prodMk hB)
  have : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.map_apply_of_aemeasurable hm_ρ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μAB := ⟨by
    rw [Measure.map_apply_of_aemeasurable (hA.prodMk hB) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcomp : ρ = ρ.fst ⊗ₘ Kernel.const γ μAB := by
    rw [Measure.fst_map_prodMk₀ hC (hA.prodMk hB), Measure.compProd_const]
    exact (indepFun_iff_map_prod_eq_prod_map_map hC (hA.prodMk hB)).1 hind.symm
  have hae := eq_condKernel_of_measure_eq_compProd (Kernel.const γ μAB) hcomp
  rw [condMutualInfoRV_def, mutualInfoRV_def]
  have hcongr : ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst =
      ∫⁻ z, mutualInfo (Kernel.const γ μAB z) ∂ρ.fst := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [← hz]
  rw [hcongr]
  simp_rw [Kernel.const_apply]
  rw [lintegral_const, measure_univ, mul_one]

/-- **Left measurable shift invariance**: adding a measurable function $f(C)$ of the
conditioning variable to the first argument leaves $I_P(A; B \mid C)$ unchanged. -/
theorem condMutualInfoRV_add_measurable_left
    {Ω β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {A : Ω → ℝ} {B : Ω → β} {C : Ω → γ} {f : γ → ℝ}
    (hf : Measurable f)
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    condMutualInfoRV (fun ω ↦ f (C ω) + A ω) B C P = condMutualInfoRV A B C P := by
  have hfCA : AEMeasurable (fun ω ↦ f (C ω) + A ω) P := (hf.comp_aemeasurable hC).add hA
  refine le_antisymm ?_ ?_
  · exact condMutualInfoRV_comp_left_le hA hB hC
      (f := fun p : ℝ × γ ↦ f p.2 + p.1) ((hf.comp measurable_snd).add measurable_fst)
  · have hback : (fun ω ↦ -f (C ω) + (f (C ω) + A ω)) = A := by
      ext ω; exact neg_add_cancel_left (f (C ω)) (A ω)
    have hle := condMutualInfoRV_comp_left_le hfCA hB hC
      (f := fun p : ℝ × γ ↦ -f p.2 + p.1) ((hf.comp measurable_snd).neg.add measurable_fst)
    rwa [hback] at hle

/-- **Right measurable shift invariance**: adding a measurable function $g(C)$ of the
conditioning variable to the second argument leaves $I_P(A; B \mid C)$ unchanged. -/
theorem condMutualInfoRV_add_measurable_right
    {Ω α γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace γ]
    {A : Ω → α} {B : Ω → ℝ} {C : Ω → γ} {g : γ → ℝ}
    (hg : Measurable g)
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    condMutualInfoRV A (fun ω ↦ g (C ω) + B ω) C P = condMutualInfoRV A B C P := by
  have hgCB : AEMeasurable (fun ω ↦ g (C ω) + B ω) P := (hg.comp_aemeasurable hC).add hB
  rw [condMutualInfoRV_comm hA hgCB hC,
    condMutualInfoRV_add_measurable_left hg hB hA hC,
    condMutualInfoRV_comm hB hA hC]

/-- **Two-sided measurable shift invariance**: for measurable $f, g : \gamma \to \mathbb{R}$,
$I_P(f(C) + A; g(C) + B \mid C) = I_P(A; B \mid C)$. -/
theorem condMutualInfoRV_add_measurable_left_right
    {Ω γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace γ]
    {A B : Ω → ℝ} {C : Ω → γ} {f g : γ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    condMutualInfoRV (fun ω ↦ f (C ω) + A ω) (fun ω ↦ g (C ω) + B ω) C P =
      condMutualInfoRV A B C P := by
  have hgCB : AEMeasurable (fun ω ↦ g (C ω) + B ω) P := (hg.comp_aemeasurable hC).add hB
  rw [condMutualInfoRV_add_measurable_left hf hA hgCB hC,
    condMutualInfoRV_add_measurable_right hg hA hB hC]

/-- **Master Gaussian conditional affine residual formula**: if $A = f(C) + E_A$ and
$B = g(C) + c E_A + E_B$ where $f, g$ are measurable, $(E_A, E_B) \perp_P C$, and
$E_A \sim \mathcal{N}(0, v_A)$, $E_B \sim \mathcal{N}(0, v_B)$ are independent with
$v_A, v_B > 0$, then
$I_P(A; B \mid C) = \frac{1}{2} \log(1 + c^2 v_A / v_B)$. -/
theorem condMutualInfoRV_gaussian_affine_residual
    {Ω γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace γ]
    {A B EA EB : Ω → ℝ} {C : Ω → γ} {f g : γ → ℝ} {c : ℝ} {vA vB : ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    (hC : AEMeasurable C P)
    (hvA : vA ≠ 0) (hvB : vB ≠ 0)
    (hEA : HasLaw EA (gaussianReal 0 vA) P) (hEB : HasLaw EB (gaussianReal 0 vB) P)
    (hind_noise : IndepFun EA EB P)
    (hind_cond : (fun ω ↦ (EA ω, EB ω)) ⟂ᵢ[P] C)
    (hA_eq : ∀ ω, A ω = f (C ω) + EA ω)
    (hB_eq : ∀ ω, B ω = g (C ω) + c * EA ω + EB ω) :
    condMutualInfoRV A B C P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + c ^ 2 * (vA : ℝ) / (vB : ℝ))) := by
  let Y : Ω → ℝ := fun ω ↦ c * EA ω + EB ω
  have hY : AEMeasurable Y P :=
    ((measurable_const_mul c).comp_aemeasurable hEA.aemeasurable).add hEB.aemeasurable
  have hA_fun : A = fun ω ↦ f (C ω) + EA ω := funext hA_eq
  have hB_fun : B = fun ω ↦ g (C ω) + Y ω := by
    ext ω; dsimp only [Y]; rw [hB_eq ω, add_assoc]
  have hind_pair : (fun ω ↦ (EA ω, Y ω)) ⟂ᵢ[P] C := by
    have hcomp : (fun ω ↦ (EA ω, Y ω)) =
        (fun p : ℝ × ℝ ↦ (p.1, c * p.1 + p.2)) ∘ (fun ω ↦ (EA ω, EB ω)) := rfl
    rw [hcomp]
    exact hind_cond.comp (by fun_prop) measurable_id
  rw [hA_fun, hB_fun, condMutualInfoRV_add_measurable_left_right hf hg hEA.aemeasurable hY hC,
    condMutualInfoRV_eq_mutualInfoRV_of_indepFun hEA.aemeasurable hY hC hind_pair]
  exact mutualInfoRV_gaussian_linear hvA hvB hind_noise hEA hEB c

/-- Real-valued Gaussian conditional affine residual formula in nats:
$(I_P(A; B \mid C))_{\mathbb{R}} = \frac{1}{2} \log(1 + c^2 v_A / v_B)$. -/
theorem toReal_condMutualInfoRV_gaussian_affine_residual
    {Ω γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace γ]
    {A B EA EB : Ω → ℝ} {C : Ω → γ} {f g : γ → ℝ} {c : ℝ} {vA vB : ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    (hC : AEMeasurable C P)
    (hvA : vA ≠ 0) (hvB : vB ≠ 0)
    (hEA : HasLaw EA (gaussianReal 0 vA) P) (hEB : HasLaw EB (gaussianReal 0 vB) P)
    (hind_noise : IndepFun EA EB P)
    (hind_cond : (fun ω ↦ (EA ω, EB ω)) ⟂ᵢ[P] C)
    (hA_eq : ∀ ω, A ω = f (C ω) + EA ω)
    (hB_eq : ∀ ω, B ω = g (C ω) + c * EA ω + EB ω) :
    (condMutualInfoRV A B C P).toReal =
      2⁻¹ * Real.log (1 + c ^ 2 * (vA : ℝ) / (vB : ℝ)) := by
  rw [condMutualInfoRV_gaussian_affine_residual hf hg hC hvA hvB hEA hEB hind_noise
    hind_cond hA_eq hB_eq, ENNReal.toReal_ofReal (half_log_one_add_snr_nonneg hvA hvB c)]

/-- **Sufficient-statistic projection equality for conditional mutual information**: if
$E_A = \psi(U, W)$ and $V = g(W) + E_A + E_B$ with $\psi, g$ measurable and
$E_B \perp_P (U, W)$, then $I_P(U; V \mid W) = I_P(E_A; V \mid W)$. -/
theorem condMutualInfoRV_eq_proj_of_indepFun
    {Ω α γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace γ]
    {U : Ω → α} {V EA EB : Ω → ℝ} {W : Ω → γ} {ψ : α × γ → ℝ} {g : γ → ℝ}
    (hψ : Measurable ψ) (hg : Measurable g)
    (hU : AEMeasurable U P) (hW : AEMeasurable W P)
    (hEA : AEMeasurable EA P) (hEB : AEMeasurable EB P)
    (hEA_eq : ∀ ω, EA ω = ψ (U ω, W ω))
    (hV_eq : ∀ ω, V ω = g (W ω) + EA ω + EB ω)
    (hind : IndepFun EB (fun ω ↦ (U ω, W ω)) P) :
    condMutualInfoRV U V W P = condMutualInfoRV EA V W P := by
  have hV : AEMeasurable V P := by
    rw [funext hV_eq]; exact ((hg.comp_aemeasurable hW).add hEA).add hEB
  refine le_antisymm ?_ ?_
  · let Z' : Ω → ℝ × γ := fun ω ↦ (EA ω, W ω)
    have hZ' : AEMeasurable Z' P := hEA.prodMk hW
    have hf' : Measurable (fun p : ℝ × γ ↦ g p.2 + p.1) :=
      (hg.comp measurable_snd).add measurable_fst
    have hind' : EB ⟂ᵢ[P] fun ω ↦ (U ω, Z' ω) := by
      have hcomp : (fun ω ↦ (U ω, Z' ω)) =
          (fun p : α × γ ↦ (p.1, (ψ p, p.2))) ∘ fun ω ↦ (U ω, W ω) := by
        ext ω <;> simp [Z', hEA_eq ω]
      rw [hcomp]
      exact hind.comp measurable_id (measurable_fst.prodMk (hψ.prodMk measurable_snd))
    have hmarkov : condMutualInfoRV V U Z' P = 0 := by
      rw [funext hV_eq, condMutualInfoRV_add_measurable_left hf' hEB hU hZ']
      exact condMutualInfoRV_eq_zero_of_indepFun hEB hU hZ' hind'
    rw [condMutualInfoRV_comm hU hV hW, condMutualInfoRV_comm hEA hV hW]
    exact condMutualInfoRV_le_of_condMutualInfoRV_eq_zero hV hEA hU hW hmarkov
  · rw [funext hEA_eq]; exact condMutualInfoRV_comp_left_le hU hV hW hψ

end ConditionalInvariance

section InnerProductGaussian

/-- **Gaussian inner-product conditional mutual information via orthogonal projections**:
for a centered isotropic Gaussian random vector $\Xi$ in a finite-dimensional real inner product
space $H$,
$(I_P((\langle u_i, \Xi \rangle)_i; \langle v, \Xi \rangle \mid (\langle w_r, \Xi
\rangle)_r))_{\mathbb{R}}
= \frac{1}{2} \log \frac{\|v - P_{K_W} v\|^2}{\|v - P_{K_{UW}} v\|^2}$
whenever $v \notin K_{UW} = \mathrm{span}(\{u_i\} \cup \{w_r\})$. -/
theorem toReal_condMutualInfoRV_gaussian_inner_eq
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Ξ : Ω → H}
    (hΞ_law : ∀ u : H, HasLaw (fun ω ↦ ⟪u, Ξ ω⟫) (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) P)
    (hΞ_indep : ∀ {a b : ℕ} (u : Fin a → H) (v : Fin b → H),
      (∀ i j, ⟪u i, v j⟫ = 0) →
      IndepFun (fun ω i ↦ ⟪u i, Ξ ω⟫) (fun ω j ↦ ⟪v j, Ξ ω⟫) P)
    {k m : ℕ} (u : Fin k → H) (v : H) (w : Fin m → H)
    (heB : v - (Submodule.span ℝ (Set.range u ∪ Set.range w)).starProjection v ≠ 0) :
    (condMutualInfoRV (fun ω i ↦ ⟪u i, Ξ ω⟫) (fun ω ↦ ⟪v, Ξ ω⟫)
      (fun ω r ↦ ⟪w r, Ξ ω⟫) P).toReal =
      2⁻¹ * Real.log
        (‖v - (Submodule.span ℝ (Set.range w)).starProjection v‖ ^ 2 /
         ‖v - (Submodule.span ℝ (Set.range u ∪ Set.range w)).starProjection v‖ ^ 2) := by
  -- Step 1: Orthogonal decomposition `v = vW + eA + eB` and Pythagorean residual norm identity.
  let KW := Submodule.span ℝ (Set.range w)
  let KUW := Submodule.span ℝ (Set.range u ∪ Set.range w)
  let vW : H := KW.starProjection v
  let vUW : H := KUW.starProjection v
  let eA : H := vUW - vW
  let eB : H := v - vUW
  have hKW_le : KW ≤ KUW := Submodule.span_mono Set.subset_union_right
  have heA_mem : eA ∈ KUW :=
    KUW.sub_mem (KUW.starProjection_apply_mem v) (hKW_le (KW.starProjection_apply_mem v))
  have heB_orth : eB ∈ KUWᗮ := KUW.sub_starProjection_mem_orthogonal v
  have hvW_orth : v - vW ∈ KWᗮ := KW.sub_starProjection_mem_orthogonal v
  have h_eB_eA : ⟪eB, eA⟫ = 0 := Submodule.inner_left_of_mem_orthogonal heA_mem heB_orth
  have h_w_eB : ∀ r : Fin m, ⟪w r, eB⟫ = 0 := fun r ↦
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Or.inr ⟨r, rfl⟩)) heB_orth
  have h_w_eA : ∀ r : Fin m, ⟪w r, eA⟫ = 0 := fun r ↦ by
    have h1 : ⟪w r, v - vW⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self r)) hvW_orth
    have heq : eA = (v - vW) - eB := by dsimp only [eA, eB]; abel
    rw [heq, inner_sub_right, h1, h_w_eB r, sub_zero]
  have hpyth : ‖v - vW‖ ^ 2 = ‖eA‖ ^ 2 + ‖eB‖ ^ 2 := by
    have hsplit : v - vW = eB + eA := by dsimp only [eA, eB]; abel
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero eB eA h_eB_eA
    rw [← hsplit, ← sq, ← sq, ← sq] at h; linarith
  -- Step 2: Express `⟪vW, Ξ⟫` and `⟪eA, Ξ⟫` as measurable linear functions of the observations.
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (KW.starProjection_apply_mem v)
  have hd_sum : ∑ r, d r • w r = vW := by simpa [Finsupp.sum_fintype] using hd
  have hrange : Set.range u ∪ Set.range w = Set.range (Fin.append u w) := by
    ext x; constructor
    · rintro (⟨i, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨Fin.castAdd m i, by simp⟩
      · exact ⟨Fin.natAdd k r, by simp⟩
    · rintro ⟨j, rfl⟩
      exact Fin.addCases (fun i ↦ Or.inl ⟨i, by simp⟩) (fun r ↦ Or.inr ⟨r, by simp⟩) j
  have heA_span : eA ∈ Submodule.span ℝ (Set.range (Fin.append u w)) := by
    rw [← hrange]; exact heA_mem
  obtain ⟨cd, hcd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp heA_span
  have hcd_sum : ∑ j : Fin (k + m), cd j • Fin.append u w j = eA := by
    simpa [Finsupp.sum_fintype] using hcd
  let g : (Fin m → ℝ) → ℝ := fun y ↦ ∑ r, d r * y r
  let ψ : (Fin k → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦
    (∑ i : Fin k, cd (Fin.castAdd m i) * p.1 i) +
      (∑ r : Fin m, cd (Fin.natAdd k r) * p.2 r)
  have hg : Measurable g := by fun_prop
  have hψ : Measurable ψ := by fun_prop
  have hEA_eq : ∀ ω, ⟪eA, Ξ ω⟫ = ψ ((fun i ↦ ⟪u i, Ξ ω⟫), (fun r ↦ ⟪w r, Ξ ω⟫)) := fun ω ↦ by
    rw [← hcd_sum, sum_inner, Fin.sum_univ_add]
    simp only [ψ, Fin.append_left, Fin.append_right, inner_smul_left, RCLike.conj_to_real]
  have hV_eq : ∀ ω, ⟪v, Ξ ω⟫ = g (fun r ↦ ⟪w r, Ξ ω⟫) + ⟪eA, Ξ ω⟫ + ⟪eB, Ξ ω⟫ := fun ω ↦ by
    have hv_split : v = vW + eA + eB := by dsimp only [eA, eB]; abel
    have hvW_inner : ⟪vW, Ξ ω⟫ = g (fun r ↦ ⟪w r, Ξ ω⟫) := by
      rw [← hd_sum, sum_inner]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]
    conv_lhs => rw [hv_split]
    rw [inner_add_left, inner_add_left, hvW_inner]
  -- Step 3: Reduce to the scalar sufficient statistic `⟪eA, Ξ⟫` via independence of `⟪eB, Ξ⟫`.
  have hU_meas : AEMeasurable (fun ω i ↦ ⟪u i, Ξ ω⟫) P :=
    AEMeasurable.of_eval fun i ↦ (hΞ_law (u i)).aemeasurable
  have hW_meas : AEMeasurable (fun ω r ↦ ⟪w r, Ξ ω⟫) P :=
    AEMeasurable.of_eval fun r ↦ (hΞ_law (w r)).aemeasurable
  have hind_EB_UW :
      IndepFun (fun ω ↦ ⟪eB, Ξ ω⟫)
        (fun ω ↦ ((fun i ↦ ⟪u i, Ξ ω⟫), (fun r ↦ ⟪w r, Ξ ω⟫))) P := by
    have h0 := hΞ_indep (fun _ : Fin 1 ↦ eB) (Fin.append u w) fun _ j ↦ by
      rw [real_inner_comm]
      refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) j
      · simpa using Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Or.inl ⟨i, rfl⟩)) heB_orth
      · simpa using h_w_eB r
    have hcomp := h0.comp (measurable_pi_apply 0)
      ((Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd m i)).prodMk
        (Measurable.of_eval fun r ↦ measurable_pi_apply (Fin.natAdd k r)))
    have hleft : ((fun f : Fin 1 → ℝ ↦ f 0) ∘ fun ω (_ : Fin 1) ↦ ⟪eB, Ξ ω⟫) =
        fun ω ↦ ⟪eB, Ξ ω⟫ := rfl
    have hright : ((fun a : Fin (k + m) → ℝ ↦
        (fun i ↦ a (Fin.castAdd m i), fun r ↦ a (Fin.natAdd k r))) ∘
        fun ω j ↦ ⟪Fin.append u w j, Ξ ω⟫) =
        fun ω ↦ ((fun i ↦ ⟪u i, Ξ ω⟫), (fun r ↦ ⟪w r, Ξ ω⟫)) := by
      ext ω : 1
      simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
    rwa [hleft, hright] at hcomp
  rw [condMutualInfoRV_eq_proj_of_indepFun hψ hg hU_meas hW_meas
    (hΞ_law eA).aemeasurable (hΞ_law eB).aemeasurable hEA_eq hV_eq hind_EB_UW]
  -- Step 4: Evaluate the scalar Gaussian conditional mutual information (`eA = 0` vs `eA ≠ 0`).
  have heB_norm_ne : ‖eB‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr heB)
  by_cases heA : eA = 0
  · have hzero : (fun ω ↦ ⟪eA, Ξ ω⟫) = fun _ : Ω ↦ (0 : ℝ) := by ext ω; simp [heA]
    rw [hzero, condMutualInfoRV_eq_zero_of_indepFun aemeasurable_const
      (hΞ_law v).aemeasurable hW_meas (indepFun_const_left 0 _), ENNReal.toReal_zero]
    have hratio : ‖v - vW‖ ^ 2 / ‖v - vUW‖ ^ 2 = 1 := by
      change ‖v - vW‖ ^ 2 / ‖eB‖ ^ 2 = 1
      rw [hpyth, heA, norm_zero]
      simp [heB_norm_ne]
    rw [hratio, Real.log_one, mul_zero]
  · let vA : ℝ≥0 := ⟨‖eA‖ ^ 2, sq_nonneg _⟩
    let vB : ℝ≥0 := ⟨‖eB‖ ^ 2, sq_nonneg _⟩
    have hvA : vA ≠ 0 := fun h ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr heA) (congrArg NNReal.toReal h)
    have hvB : vB ≠ 0 := fun h ↦ heB_norm_ne (congrArg NNReal.toReal h)
    have hind_noise : IndepFun (fun ω ↦ ⟪eA, Ξ ω⟫) (fun ω ↦ ⟪eB, Ξ ω⟫) P := by
      have h0 := hΞ_indep (fun _ : Fin 1 ↦ eA) (fun _ : Fin 1 ↦ eB) fun _ _ ↦ by
        rw [real_inner_comm]; exact h_eB_eA
      exact h0.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
    have hind_pair : (fun ω ↦ (⟪eA, Ξ ω⟫, ⟪eB, Ξ ω⟫)) ⟂ᵢ[P] (fun ω r ↦ ⟪w r, Ξ ω⟫) := by
      have h0 := hΞ_indep ![eA, eB] w fun i r ↦ by
        fin_cases i
        · simpa [real_inner_comm] using h_w_eA r
        · simpa [real_inner_comm] using h_w_eB r
      exact h0.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) measurable_id
    have hV_eq' : ∀ ω, ⟪v, Ξ ω⟫ = g (fun r ↦ ⟪w r, Ξ ω⟫) + 1 * ⟪eA, Ξ ω⟫ + ⟪eB, Ξ ω⟫ :=
      fun ω ↦ by rw [one_mul]; exact hV_eq ω
    rw [toReal_condMutualInfoRV_gaussian_affine_residual measurable_const hg hW_meas hvA hvB
      (hΞ_law eA) (hΞ_law eB) hind_noise hind_pair (fun ω ↦ (zero_add _).symm) hV_eq']
    congr 1
    change Real.log (1 + 1 ^ 2 * ‖eA‖ ^ 2 / ‖eB‖ ^ 2) = Real.log (‖v - vW‖ ^ 2 / ‖eB‖ ^ 2)
    congr 1
    rw [hpyth, one_pow, one_mul, one_add_div heB_norm_ne, add_comm]

end InnerProductGaussian

section GramProjectionContinuity

/-- **Upper-triangular inner-product linear independence**: if $\langle f_j, g_m \rangle = 0$
for all $j < m$ and $\langle f_m, g_m \rangle \ne 0$ for all $m$, then $(f_m)_{m < M}$ is
linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_of_upperTriangular
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : ℕ} {f g : Fin M → H}
    (h_upper : ∀ j m : Fin M, j < m → ⟪f j, g m⟫ = 0)
    (h_diag : ∀ m : Fin M, ⟪f m, g m⟫ ≠ 0) :
    LinearIndependent ℝ f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let S : Finset (Fin M) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨m, hm⟩ := hne; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  let m := S.max' hS
  have hm_mem : c m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hinner : ⟪∑ j, c j • f j, g m⟫ = 0 := by rw [hc, inner_zero_left]
  rw [sum_inner] at hinner
  have hsum_single : ∑ j : Fin M, ⟪c j • f j, g m⟫ = ⟪c m • f m, g m⟫ := by
    refine Finset.sum_eq_single m (fun j _ hjm ↦ ?_) (fun h ↦ absurd (Finset.mem_univ m) h)
    rw [inner_smul_left, RCLike.conj_to_real]
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · rw [h_upper j m hlt, mul_zero]
    · have hj_not : j ∉ S := fun hjS ↦ not_lt_of_ge (Finset.le_max' S j hjS) hgt
      have hcj : c j = 0 := Classical.not_not.mp fun h ↦
        hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      rw [hcj, zero_mul]
  rw [hsum_single, inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at hinner
  exact Or.elim hinner hm_mem (h_diag m)

/-- **Continuity of orthogonal projection residual norm** at $\alpha = 0$ when the spanning
vectors $(w_r(\alpha))_{r < m}$ are continuous at $0$ and linearly independent at $\alpha = 0$. -/
theorem tendsto_sq_norm_sub_orthogonalProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ℕ} {w : ℝ → Fin m → H} {v : ℝ → H}
    (hw : ∀ r, ContinuousAt (fun α ↦ w α r) 0)
    (hv : ContinuousAt v 0)
    (hind : LinearIndependent ℝ (w 0)) :
    Filter.Tendsto
      (fun α ↦ ‖v α - (Submodule.span ℝ (Set.range (w α))).starProjection (v α)‖ ^ 2)
      (𝓝 0)
      (𝓝 (‖v 0 - (Submodule.span ℝ (Set.range (w 0))).starProjection (v 0)‖ ^ 2)) := by
  -- Step 1: Form the Gram matrix `G(α)` and establish its continuity and invertibility at `0`.
  let G : ℝ → Matrix (Fin m) (Fin m) ℝ := fun α r s ↦ ⟪w α r, w α s⟫
  have hrow : ∀ (α : ℝ) (y : Fin m → ℝ) (r : Fin m),
      ∑ s, ⟪w α r, y s • w α s⟫ = (G α *ᵥ y) r := fun α y r ↦ by
    simp only [G, Matrix.mulVec, dotProduct, inner_smul_right]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hG_cont : ContinuousAt G 0 :=
    continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun s ↦ (hw r).inner (hw s)
  have hdet0 : (G 0).det ≠ 0 := by
    intro hdet_zero
    obtain ⟨x, hx_ne, hx_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
    have hnorm_sq : ‖∑ r, x r • w 0 r‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, inner_sum, hrow, hx_mul, Pi.zero_apply, mul_zero]
    have hsum_zero : ∑ r, x r • w 0 r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    exact hx_ne (funext (Fintype.linearIndependent_iff.mp hind x hsum_zero))
  have hdet_cont : ContinuousAt (fun α ↦ (G α).det) 0 :=
    ((Continuous.matrix_det continuous_id).continuousAt).comp hG_cont
  -- Step 2: Identify the orthogonal projection via Cramer's rule wherever `det G(α) ≠ 0`.
  let c : ℝ → Fin m → ℝ := fun α ↦ (G α).det⁻¹ • ((G α).adjugate *ᵥ fun s ↦ ⟪w α s, v α⟫)
  let p : ℝ → H := fun α ↦ ∑ r, c α r • w α r
  have hproj_of_det : ∀ α, (G α).det ≠ 0 →
      (Submodule.span ℝ (Set.range (w α))).starProjection (v α) = p α := by
    intro α hdet
    let K := Submodule.span ℝ (Set.range (w α))
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (K.sum_mem fun r _ ↦ K.smul_mem (c α r) (Submodule.subset_span ⟨r, rfl⟩)) ?_
    intro y hy
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    have hGc : G α *ᵥ c α = fun s ↦ ⟪w α s, v α⟫ := by
      dsimp only [c]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hasum : (a.sum fun i x ↦ x • w α i) = ∑ r : Fin m, a r • w α r :=
      Finsupp.sum_fintype a (fun i x ↦ x • w α i) (fun _ ↦ zero_smul _ _)
    rw [hasum, sum_inner]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_sum, hrow, hGc, sub_self,
      mul_zero]
  -- Step 3: Deduce continuity of `p` at `0` and transfer the limit to `starProjection`.
  have hp_cont : ContinuousAt p 0 := by
    have hadj : ContinuousAt (fun α ↦ (G α).adjugate) 0 :=
      ((Continuous.matrix_adjugate continuous_id).continuousAt).comp hG_cont
    have hb : ContinuousAt (fun α s ↦ ⟪w α s, v α⟫) 0 :=
      continuousAt_pi.mpr fun s ↦ (hw s).inner hv
    have : ContinuousAt c 0 := by
      refine (hdet_cont.inv₀ hdet0).smul (continuousAt_pi.mpr fun r ↦ ?_)
      have : ∀ s : Fin m, ContinuousAt (fun α ↦ (G α).adjugate r s * ⟪w α s, v α⟫) 0 := fun s ↦
        (continuousAt_pi.mp (continuousAt_pi.mp hadj r) s).mul (continuousAt_pi.mp hb s)
      fun_prop
    fun_prop
  have hlim : Filter.Tendsto (fun α ↦ ‖v α - p α‖ ^ 2) (𝓝 0) (𝓝 (‖v 0 - p 0‖ ^ 2)) :=
    ((hv.sub hp_cont).norm.pow 2).tendsto
  rw [hproj_of_det 0 hdet0]
  refine hlim.congr' ?_
  filter_upwards [hdet_cont.eventually_ne hdet0] with α hdet
  rw [hproj_of_det α hdet]

end GramProjectionContinuity

end InformationTheory
