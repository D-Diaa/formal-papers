/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.ConvolutionOperators
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Godement's Square-Root Theorem and Unimodular Single-Vector Realization in `A(G)`

Building on `PaperLib.TopologicalGroup.FourierAlgebra.ConvolutionOperators`, this module proves
Godement's square-root theorem for finite sums of compactly supported positive-definite
coefficients, the Powers–Størmer inequality in `L²(G, μ)`, and the unimodular single-vector
realization theorem for `ℓ²`-series of diagonal coefficients in
`PaperLib.TopologicalGroup.FourierAlgebra G μ` under standard Lean axioms (without assuming
`SecondCountableTopology G` or `SigmaFinite μ`).

## Main results

- `PaperLib.TopologicalGroup.FourierAlgebra.exists_cc_sum_coeff_eq`: Godement's square-root
  theorem and Powers–Størmer inequality for finite `C_c(G, ℂ)` positive-definite sums.
- `PaperLib.TopologicalGroup.FourierAlgebra.exists_coeff_eq_tsum_of_isMulRightInvariant`: every
  `ℓ²`-series `∑' n, coeff μ (ξ n) (ξ n)` in `A(G)` is realized by a single vector
  `η : Lp ℂ 2 μ` with `∀ g, coeff μ η η g = ∑' n, coeff μ (ξ n) (ξ n) g`.

## References

- R. Godement, *Les fonctions de type positif et la théorie des groupes*, Trans. Amer. Math. Soc.
  **63** (1948), 1–84, Théorème 17, doi:10.1090/s0002-9947-1948-0023243-1.
- P. Eymard, *L'algèbre de Fourier d'un groupe localement compact*, Bull. Soc. Math. France **92**
  (1964), 181–236, §3, doi:10.24033/bsmf.1607.
- R. T. Powers and E. Størmer, *Free states of the canonical anticommutation relations*, Comm.
  Math. Phys. **16** (1970), 1–33, Lemma 4.1, doi:10.1007/BF01645492.
- E. Kaniuth and A. T.-M. Lau, *Fourier and Fourier-Stieltjes Algebras on Locally Compact Groups*,
  Mathematical Surveys and Monographs, vol. 231, Amer. Math. Soc., 2018, §2.3,
  doi:10.1090/surv/231.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib.TopologicalGroup.FourierAlgebra

/-! ### Section 1: Positive-definite `C_c` coefficients and operator positivity -/

section PositiveDefiniteCc

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

private noncomputable def ccCoeffSelf (h : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun g := coeff μ (ccToLp μ h) (ccToLp μ h) g
  continuous_toFun := (coeff μ (ccToLp μ h) (ccToLp μ h)).toC0.continuous
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (h.hasCompactSupport.mul h.hasCompactSupport.inv) fun g hg ↦ ?_
    by_contra hnot; apply hg; rw [cc_leftRegularCoeff_eq_integral]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : h x = 0
    · simp [hx]
    · have hgx : h (g⁻¹ * x) = 0 := by
        by_contra hne
        exact hnot ⟨x, subset_tsupport _ hx, (g⁻¹ * x)⁻¹,
          Set.mem_inv.mpr (by simpa using subset_tsupport _ hne), by group⟩
      simp [hgx]

omit [T2Space G] in
private theorem ccCoeffSelf_apply (h : C_c(G, ℂ)) (g : G) :
    ccCoeffSelf μ h g = coeff μ (ccToLp μ h) (ccToLp μ h) g := by rfl

private theorem integral_ccCoeffSelf_mul_ccCoeffSelf [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (h k : C_c(G, ℂ)) :
    ∫ y, ccCoeffSelf μ h y * ccCoeffSelf μ k y ∂μ =
      ∫ u, ((‖∫ x, h x * k (x * u) ∂μ‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  have hrew1 : (fun y : G ↦ ccCoeffSelf μ h y * ccCoeffSelf μ k y) =
      fun y : G ↦ (∫ x, starRingEnd ℂ (h x) * h (y⁻¹ * x) ∂μ) *
        (∫ v, starRingEnd ℂ (k v) * k (y⁻¹ * v) ∂μ) := funext fun y ↦ by
    rw [ccCoeffSelf_apply, ccCoeffSelf_apply, cc_leftRegularCoeff_eq_integral,
      cc_leftRegularCoeff_eq_integral]
  rw [hrew1]
  have hinv_eq : ∫ y, (∫ x, starRingEnd ℂ (h x) * h (y⁻¹ * x) ∂μ) *
      (∫ v, starRingEnd ℂ (k v) * k (y⁻¹ * v) ∂μ) ∂μ =
      ∫ w, (∫ x, starRingEnd ℂ (h x) * h (w * x) ∂μ) *
        (∫ v, starRingEnd ℂ (k v) * k (w * v) ∂μ) ∂μ := by
    simpa [inv_inv] using MeasureTheory.integral_inv_eq_self
      (fun w : G ↦ (∫ x, starRingEnd ℂ (h x) * h (w * x) ∂μ) *
        (∫ v, starRingEnd ℂ (k v) * k (w * v) ∂μ)) μ
  rw [hinv_eq]
  have hinv_simp : ∫ w, (∫ x, starRingEnd ℂ (h x) * h (w * x) ∂μ) *
      (∫ v, starRingEnd ℂ (k v) * k (w * v) ∂μ) ∂μ =
      ∫ w, ∫ x, starRingEnd ℂ (h x) * h (w * x) *
        (∫ v, starRingEnd ℂ (k v) * k (w * v) ∂μ) ∂μ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by simp_rw [← integral_mul_const])
  rw [hinv_simp]
  let Kw : Set G := tsupport (h : G → ℂ) * (tsupport (h : G → ℂ))⁻¹
  let F₁ : G → G → ℂ := fun w x ↦
    starRingEnd ℂ (h x) * h (w * x) * (∫ v, starRingEnd ℂ (k v) * k (w * v) ∂μ)
  have hcont_k : Continuous (fun w : G ↦ ∫ v, starRingEnd ℂ (k v) * k (w * v) ∂μ) :=
    continuous_integral_of_compact_support μ k.hasCompactSupport
      ((Complex.continuous_conj.comp (k.continuous.comp continuous_snd)).mul
        (k.continuous.comp (continuous_fst.mul continuous_snd)))
      fun _ _ hv ↦ by simp [image_eq_zero_of_notMem_tsupport hv]
  have hF₁_cont : Continuous (Function.uncurry F₁) :=
    ((Complex.continuous_conj.comp (h.continuous.comp continuous_snd)).mul
      (h.continuous.comp (continuous_fst.mul continuous_snd))).mul (hcont_k.comp continuous_fst)
  have hF₁_supp : ∀ w x, w ∉ Kw ∨ x ∉ tsupport (h : G → ℂ) → F₁ w x = 0 := by
    rintro w x (hw | hx)
    · by_cases hx0 : h x = 0
      · simp [F₁, hx0]
      · have hwx0 : h (w * x) = 0 := by
          by_contra hne; exact hw ⟨w * x, subset_tsupport _ hne, x⁻¹,
            Set.mem_inv.mpr (by simpa using subset_tsupport _ hx0), by group⟩
        simp [F₁, hwx0]
    · simp [F₁, image_eq_zero_of_notMem_tsupport hx]
  rw [integral_integral_swap_of_compact_support μ μ
    (h.hasCompactSupport.mul h.hasCompactSupport.inv) h.hasCompactSupport hF₁_cont hF₁_supp]
  let Ku : Set G := (tsupport (h : G → ℂ))⁻¹ * tsupport (k : G → ℂ)
  let H : G → G → G → ℂ := fun x z u ↦
    (starRingEnd ℂ (h x) * starRingEnd ℂ (k (x * u))) * (h z * k (z * u))
  have hsub_x : ∀ x : G, ∫ w, F₁ w x ∂μ = ∫ z, ∫ u, H x z u ∂μ ∂μ := fun x ↦ by
    have hmr := MeasureTheory.integral_mul_right_eq_self
      (fun w : G ↦ starRingEnd ℂ (h x) * h w *
        (∫ v, starRingEnd ℂ (k v) * k (w * x⁻¹ * v) ∂μ)) x (μ := μ)
    have hstep1 : ∫ w, F₁ w x ∂μ =
        ∫ z, starRingEnd ℂ (h x) * h z * (∫ v, starRingEnd ℂ (k v) * k (z * x⁻¹ * v) ∂μ) ∂μ := by
      rw [← hmr]; exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp [F₁, mul_assoc])
    rw [hstep1]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hml := MeasureTheory.integral_mul_left_eq_self
      (fun v : G ↦ starRingEnd ℂ (k v) * k (z * x⁻¹ * v)) x (μ := μ)
    have hstep2 : ∫ v, starRingEnd ℂ (k v) * k (z * x⁻¹ * v) ∂μ =
        ∫ u, starRingEnd ℂ (k (x * u)) * k (z * u) ∂μ := by
      rw [← hml]; exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [mul_assoc])
    dsimp only; rw [hstep2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp only [H]; ring)
  have hswap_zu (x : G) : ∫ z, ∫ u, H x z u ∂μ ∂μ = ∫ u, ∫ z, H x z u ∂μ ∂μ := by
    refine integral_integral_swap_of_compact_support μ μ h.hasCompactSupport
      (h.hasCompactSupport.inv.mul k.hasCompactSupport) ?_ ?_
    · exact (continuous_const.mul (Complex.continuous_conj.comp
        (k.continuous.comp ((continuous_const_mul x).comp continuous_snd)))).mul
        ((h.continuous.comp continuous_fst).mul
          (k.continuous.comp (continuous_fst.mul continuous_snd)))
    · rintro z u (hz | hu)
      · simp [H, image_eq_zero_of_notMem_tsupport hz]
      · by_cases hx0 : h x = 0
        · simp [H, hx0]
        · have hkxu : k (x * u) = 0 := by
            by_contra hne; exact hu ⟨x⁻¹, Set.mem_inv.mpr (by simpa using subset_tsupport _ hx0),
              x * u, subset_tsupport _ hne, by simp⟩
          simp [H, hkxu]
  simp_rw [hsub_x, hswap_zu]
  let G₂ : G → G → ℂ := fun x u ↦ ∫ z, H x z u ∂μ
  have hG₂_cont : Continuous (Function.uncurry G₂) := by
    refine continuous_integral_of_compact_support μ h.hasCompactSupport ?_ fun _ z hz ↦ ?_
    · exact ((Complex.continuous_conj.comp
          (h.continuous.comp (continuous_fst.comp continuous_fst))).mul
        (Complex.continuous_conj.comp (k.continuous.comp
          ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst))))).mul
        ((h.continuous.comp continuous_snd).mul
          (k.continuous.comp (continuous_snd.mul (continuous_snd.comp continuous_fst))))
    · simp [H, image_eq_zero_of_notMem_tsupport hz]
  have hG₂_supp : ∀ x u, x ∉ tsupport (h : G → ℂ) ∨ u ∉ Ku → G₂ x u = 0 := by
    rintro x u (hx | hu)
    · simp [G₂, H, image_eq_zero_of_notMem_tsupport hx]
    · by_cases hx0 : h x = 0
      · simp [G₂, H, hx0]
      · have hkxu : k (x * u) = 0 := by
          by_contra hne; exact hu ⟨x⁻¹, Set.mem_inv.mpr (by simpa using subset_tsupport _ hx0),
            x * u, subset_tsupport _ hne, by simp⟩
        simp [G₂, H, hkxu]
  change ∫ x, ∫ u, G₂ x u ∂μ ∂μ = _
  rw [integral_integral_swap_of_compact_support μ μ h.hasCompactSupport
    (h.hasCompactSupport.inv.mul k.hasCompactSupport) hG₂_cont hG₂_supp]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only [G₂, H]
  have h1 : ∀ x : G, ∫ z, (starRingEnd ℂ (h x) * starRingEnd ℂ (k (x * u))) * (h z * k (z * u)) ∂μ =
      starRingEnd ℂ (h x * k (x * u)) * ∫ z, h z * k (z * u) ∂μ := fun x ↦ by
    rw [← map_mul, integral_const_mul]
  simp_rw [h1, integral_mul_const]
  have hc : ∫ a, starRingEnd ℂ (h a * k (a * u)) ∂μ = starRingEnd ℂ (∫ a, h a * k (a * u) ∂μ) :=
    integral_conj
  rw [hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private theorem leftConvOp_ccCoeffSelf_nonneg [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (h : C_c(G, ℂ)) : 0 ≤ leftConvOp μ (ccCoeffSelf μ h) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hcc : ∀ k : C_c(G, ℂ),
      (⟪ccToLp μ k, leftConvOp μ (ccCoeffSelf μ h) (ccToLp μ k)⟫_ℂ).im = 0 ∧
      0 ≤ (⟪ccToLp μ k, leftConvOp μ (ccCoeffSelf μ h) (ccToLp μ k)⟫_ℂ).re := fun k ↦ by
    have hpair : ⟪ccToLp μ k, leftConvOp μ (ccCoeffSelf μ h) (ccToLp μ k)⟫_ℂ =
        ∫ y, ccCoeffSelf μ h y * ccCoeffSelf μ k y ∂μ := by
      rw [inner_leftConvOp]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [← coeff_apply, ← ccCoeffSelf_apply])
    rw [hpair, integral_ccCoeffSelf_mul_ccCoeffSelf]
    have hint_r : Integrable (fun u ↦ ‖∫ x, h x * k (x * u) ∂μ‖ ^ 2) μ := by
      have hc : Continuous (fun u : G ↦ ∫ x, h x * k (x * u) ∂μ) :=
        continuous_integral_of_compact_support μ h.hasCompactSupport
          ((h.continuous.comp continuous_snd).mul
            (k.continuous.comp (continuous_snd.mul continuous_fst)))
          fun _ _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      refine (hc.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (h.hasCompactSupport.inv.mul k.hasCompactSupport) fun u hu ↦ ?_)
      by_contra hnot; apply hu
      have hz : ∫ x, h x * k (x * u) ∂μ = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
        by_cases hx0 : h x = 0
        · simp [hx0]
        · have hkxu : k (x * u) = 0 := by
            by_contra hne; exact hnot ⟨x⁻¹, Set.mem_inv.mpr (by simpa using subset_tsupport _ hx0),
              x * u, subset_tsupport _ hne, by simp⟩
          simp [hkxu])
      simp [hz]
    have hcoe : ∫ u, ((‖∫ x, h x * k (x * u) ∂μ‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ((∫ u, ‖∫ x, h x * k (x * u) ∂μ‖ ^ 2 ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_r
    rw [hcoe]; exact ⟨Complex.ofReal_im _, integral_nonneg fun _ ↦ sq_nonneg _⟩
  intro ξ
  let Φ : Lp ℂ 2 μ → ℂ := fun η ↦ ⟪η, leftConvOp μ (ccCoeffSelf μ h) η⟫_ℂ
  have hΦ : Continuous Φ := continuous_id.inner (leftConvOp μ (ccCoeffSelf μ h)).continuous
  have hseq : Tendsto (fun n : ℕ ↦ ccToLp μ (exists_cc_norm_sub_lt (μ := μ) ξ
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose) atTop (𝓝 ξ) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm, dist_eq_norm]
    exact (exists_cc_norm_sub_lt (μ := μ) ξ
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose_spec.trans_le
      ((div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)
  have him : (⟪ξ, leftConvOp μ (ccCoeffSelf μ h) ξ⟫_ℂ).im = 0 :=
    (isClosed_eq Complex.continuous_im continuous_const |>.preimage hΦ).mem_of_tendsto hseq
      (Eventually.of_forall fun _ ↦ (hcc _).1)
  have hre : 0 ≤ (⟪ξ, leftConvOp μ (ccCoeffSelf μ h) ξ⟫_ℂ).re :=
    (isClosed_le continuous_const Complex.continuous_re |>.preimage hΦ).mem_of_tendsto hseq
      (Eventually.of_forall fun _ ↦ (hcc _).2)
  have hflip : ⟪leftConvOp μ (ccCoeffSelf μ h) ξ, ξ⟫_ℂ =
      starRingEnd ℂ ⟪ξ, leftConvOp μ (ccCoeffSelf μ h) ξ⟫_ℂ := (inner_conj_symm _ _).symm
  exact ⟨Complex.ext rfl (by simpa using (by rw [hflip, Complex.conj_im, him, neg_zero] :
    0 = (⟪leftConvOp μ (ccCoeffSelf μ h) ξ, ξ⟫_ℂ).im)),
    by simpa using (by rw [hflip, Complex.conj_re]; exact hre :
      0 ≤ (⟪leftConvOp μ (ccCoeffSelf μ h) ξ, ξ⟫_ℂ).re)⟩

end PositiveDefiniteCc

/-! ### Section 2: Closure algebra `ℬ` and functional-calculus helpers -/

section ClosureAlgebra

private lemma commute_cfc_of_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U A : H →L[ℂ] H} (hU : U * A = A * U) (hA : IsSelfAdjoint A)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-‖A‖) ‖A‖)) :
    U * cfc φ A = cfc φ A * U := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact Subsingleton.elim _ _
  have hspec : spectrum ℝ A ⊆ Set.Icc (-‖A‖) ‖A‖ := fun t ht ↦ by
    have h1 := spectrum.subset_closedBall_norm A ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1; exact abs_le.mp h1
  have hpow : ∀ n : ℕ, U * A ^ n = A ^ n * U := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hU, ← mul_assoc]
  have hcomm_p : ∀ p : Polynomial ℝ,
      U * Polynomial.aeval A p = Polynomial.aeval A p * U := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp' hq' => simp only [map_add, mul_add, add_mul, hp', hq']
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        mul_smul_comm, one_mul, hpow n]
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg _)))
  rw [zero_add]; let δ : ℝ := ε / (2 * (‖U‖ + 1))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖A‖) ‖A‖ φ hφ δ (by positivity)
  have hdiff : ‖cfc φ A - Polynomial.aeval A p‖ ≤ δ := by
    rw [← cfc_polynomial p A hA, ← cfc_sub (R := ℝ) φ (fun x ↦ Polynomial.eval x p) A
      (hφ.mono hspec) p.continuous.continuousOn]
    exact norm_cfc_le (by positivity) fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp t (hspec ht)).le
  have hsplit : U * cfc φ A - cfc φ A * U =
      U * (cfc φ A - Polynomial.aeval A p) - (cfc φ A - Polynomial.aeval A p) * U := by
    rw [mul_sub, sub_mul, hcomm_p p]; abel
  calc ‖U * cfc φ A - cfc φ A * U‖
      ≤ ‖U * (cfc φ A - Polynomial.aeval A p)‖ + ‖(cfc φ A - Polynomial.aeval A p) * U‖ := by
        rw [hsplit]; exact norm_sub_le _ _
    _ ≤ ‖U‖ * ‖cfc φ A - Polynomial.aeval A p‖ + ‖cfc φ A - Polynomial.aeval A p‖ * ‖U‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ‖U‖ * δ + δ * ‖U‖ := by gcongr
    _ < ε := by
        have h2 : 2 * ‖U‖ * δ < ε := by
          dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (‖U‖ + 1))]
          nlinarith [norm_nonneg U]
        linarith

private lemma tendsto_cfc_of_closure_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    {v : H} (hv : v ∈ (LinearMap.range X.toLinearMap).topologicalClosure)
    (F : ℝ → ℝ → ℝ) (hF_cont : ∀ ε : ℝ, 0 < ε → ContinuousOn (F ε) (spectrum ℝ X))
    (hF_bd : ∀ ε : ℝ, 0 < ε → ∀ t ∈ spectrum ℝ X, ‖F ε t - 1‖ ≤ 1)
    (hF_rate : ∃ C : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 ≤ C ε) ∧ Tendsto C (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ t ∈ spectrum ℝ X, ‖t * (F ε t - 1)‖ ≤ C ε) :
    Tendsto (fun ε : ℝ ↦ cfc (F ε) X v) (𝓝[>] 0) (𝓝 v) := by
  rcases hF_rate with ⟨C, hC0, hC_lim, hC_bd⟩; rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  have hv_cl : v ∈ closure ((LinearMap.range X.toLinearMap : Submodule ℂ H) : Set H) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hv_cl (δ / 3) (by positivity)
  have hw' : ‖v - X w‖ < δ / 3 := by rwa [dist_eq_norm] at hw
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hC_lim (δ / (3 * (‖w‖ + 1)))
    (by positivity)
  refine ⟨r₀, hr₀_pos, fun {ε} hε_pos hε_lt ↦ ?_⟩; have hεp : 0 < ε := Set.mem_Ioi.mp hε_pos
  have hnorm_sub1 : ‖cfc (fun t ↦ F ε t - 1) X‖ ≤ 1 := norm_cfc_le zero_le_one (hF_bd ε hεp)
  have hmul : cfc (fun t ↦ F ε t - 1) X (X w) = cfc (fun t ↦ t * (F ε t - 1)) X w := by
    have hXid : X = cfc id X := (cfc_id ℝ X hX).symm
    calc cfc (fun t ↦ F ε t - 1) X (X w)
        = (cfc (fun t ↦ F ε t - 1) X * cfc id X) w := by rw [← hXid]; rfl
      _ = cfc (fun t ↦ (F ε t - 1) * id t) X w := by
          rw [← cfc_mul (R := ℝ) (fun t ↦ F ε t - 1) id X
            ((hF_cont ε hεp).sub continuousOn_const) continuousOn_id]
      _ = cfc (fun t ↦ t * (F ε t - 1)) X w := by
          congr 1; exact cfc_congr fun t _ ↦ by simp [mul_comm]
  have hnorm_xw : ‖cfc (fun t ↦ F ε t - 1) X (X w)‖ ≤ C ε * ‖w‖ := by
    rw [hmul]; exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (norm_cfc_le (hC0 ε hεp) (hC_bd ε hεp)) (norm_nonneg w))
  have hsub_eq : cfc (F ε) X v - v = cfc (fun t ↦ F ε t - 1) X v := by
    rw [cfc_sub (R := ℝ) (F ε) (fun _ ↦ 1) X (hF_cont ε hεp) continuousOn_const,
      cfc_const_one ℝ X hX]; rfl
  rw [dist_eq_norm, hsub_eq, show cfc (fun t ↦ F ε t - 1) X v =
    cfc (fun t ↦ F ε t - 1) X (v - X w) + cfc (fun t ↦ F ε t - 1) X (X w) from by
      rw [← map_add, sub_add_cancel]]
  have h1 : ‖cfc (fun t ↦ F ε t - 1) X (v - X w)‖ < δ / 3 :=
    (ContinuousLinearMap.le_opNorm _ _).trans_lt (by nlinarith [norm_nonneg (v - X w)])
  have hC_lt : |C ε| < δ / (3 * (‖w‖ + 1)) := by
    simpa [Real.dist_eq, sub_zero] using hr₀ hε_pos hε_lt
  have h2 : ‖cfc (fun t ↦ F ε t - 1) X (X w)‖ < δ / 3 := hnorm_xw.trans_lt (by
    calc C ε * ‖w‖ ≤ |C ε| * ‖w‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |C ε| * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (δ / (3 * (‖w‖ + 1))) * (‖w‖ + 1) := mul_lt_mul_of_pos_right hC_lt (by positivity)
      _ = δ / 3 := by field_simp [(by positivity : ‖w‖ + 1 ≠ 0)])
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem isPositive_smul_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {c : ℝ} {T : H →L[ℂ] H} (hc : 0 ≤ c) (hT : 0 ≤ T) :
    ((c • T : H →L[ℂ] H)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  have hp := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT)
  intro x; have hx := hp x
  have hsmul : ⟪(c • T) x, x⟫_ℂ = (c : ℂ) * ⟪T x, x⟫_ℂ := by
    rw [smul_apply, ← IsScalarTower.algebraMap_smul ℂ c (T x), inner_smul_left]; simp
  refine ⟨?_, ?_⟩
  · rw [hsmul, ← hx.1, ← Complex.ofReal_mul]; simp
  · change 0 ≤ (⟪(c • T) x, x⟫_ℂ).re
    rw [hsmul, ← hx.1, ← Complex.ofReal_mul, Complex.ofReal_re]; exact mul_nonneg hc hx.2

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

private noncomputable def godementB : Set ((Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ) :=
  closure {(leftConvOp μ h, ccToLp μ h) | h : C_c(G, ℂ)}

private theorem mem_godementB_add {X Y : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v w : Lp ℂ 2 μ}
    (hX : (X, v) ∈ godementB μ) (hY : (Y, w) ∈ godementB μ) :
    (X + Y, v + w) ∈ godementB μ := by
  let S := {(leftConvOp μ h, ccToLp μ h) | h : C_c(G, ℂ)}
  have hadd_S : ∀ p ∈ S, ∀ q ∈ S, p + q ∈ S := by
    rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
    refine ⟨h₁ + h₂, Prod.ext (leftConvOp_add μ h₁ h₂) (Lp.ext ?_)⟩
    filter_upwards [ccToLp_coeFn μ (h₁ + h₂), Lp.coeFn_add (ccToLp μ h₁) (ccToLp μ h₂),
      ccToLp_coeFn μ h₁, ccToLp_coeFn μ h₂] with x ha hb hc hd
    change ((ccToLp μ (h₁ + h₂) : Lp ℂ 2 μ) : G → ℂ) x =
      ((ccToLp μ h₁ + ccToLp μ h₂ : Lp ℂ 2 μ) : G → ℂ) x
    rw [ha, hb, Pi.add_apply, hc, hd]; rfl
  let F1 : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ →
      (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ := fun p ↦ p + (Y, w)
  have hsub1 : S ⊆ F1 ⁻¹' godementB μ := fun p hp ↦ by
    let F2 : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ →
        (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ := fun q ↦ p + q
    have hsub2 : S ⊆ F2 ⁻¹' godementB μ := fun q hq ↦ subset_closure (hadd_S p hp q hq)
    exact closure_minimal hsub2 (isClosed_closure.preimage
      (continuous_const.add continuous_id : Continuous F2)) hY
  exact closure_minimal hsub1 (isClosed_closure.preimage
    (continuous_id.add continuous_const : Continuous F1)) hX

private theorem mem_godementB_smul {X : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (c : ℂ) (hX : (X, v) ∈ godementB μ) : (c • X, c • v) ∈ godementB μ := by
  refine closure_minimal ?_ (isClosed_closure.preimage (continuous_const_smul c)) hX
  rintro _ ⟨h, rfl⟩
  refine subset_closure ⟨c • h, Prod.ext (leftConvOp_smul μ c h) (Lp.ext ?_)⟩
  filter_upwards [ccToLp_coeFn μ (c • h), Lp.coeFn_smul c (ccToLp μ h), ccToLp_coeFn μ h]
    with x ha hb hc
  change ((ccToLp μ (c • h) : Lp ℂ 2 μ) : G → ℂ) x = ((c • ccToLp μ h : Lp ℂ 2 μ) : G → ℂ) x
  rw [ha, hb, Pi.smul_apply, smul_eq_mul, hc]; rfl

private theorem mem_godementB_sub {X Y : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v w : Lp ℂ 2 μ}
    (hX : (X, v) ∈ godementB μ) (hY : (Y, w) ∈ godementB μ) :
    (X - Y, v - w) ∈ godementB μ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ Y, ← neg_one_smul ℂ w]
  exact mem_godementB_add μ hX (mem_godementB_smul μ (-1) hY)

private theorem rightConvOp_eq_apply_of_mem_godementB [T2Space G] [μ.IsMulRightInvariant]
    [μ.IsInvInvariant] {X : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (hX : (X, v) ∈ godementB μ) (k : C_c(G, ℂ)) :
    X (ccToLp μ k) = rightConvOp μ k v := by
  let F : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ → Lp ℂ 2 μ :=
    fun p ↦ p.1 (ccToLp μ k) - rightConvOp μ k p.2
  have hF : Continuous F :=
    ((continuous_eval_const (ccToLp μ k)).comp continuous_fst).sub
      ((rightConvOp μ k).continuous.comp continuous_snd)
  exact sub_eq_zero.mp ((closure_minimal (by
    rintro _ ⟨h, rfl⟩; change leftConvOp μ h (ccToLp μ k) - rightConvOp μ k (ccToLp μ h) = 0
    rw [leftConvOp_ccToLp, rightConvOp_ccToLp, sub_self])
    ((isClosed_singleton (x := (0 : Lp ℂ 2 μ))).preimage hF)) hX)

private theorem mem_godementB_adjoint [μ.IsInvInvariant]
    {X : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v : Lp ℂ 2 μ} (hX : (X, v) ∈ godementB μ) :
    (X.adjoint, invConj μ v) ∈ godementB μ := by
  let Φ : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ :=
    fun p ↦ (p.1.adjoint, invConj μ p.2)
  have hΦ : Continuous Φ :=
    (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).prodMk
      ((continuous_invConj μ).comp continuous_snd)
  refine (closure_minimal (fun p hp ↦ ?_) (isClosed_closure.preimage hΦ)) hX
  rcases hp with ⟨h, rfl⟩
  refine subset_closure ⟨ccStar h, Prod.ext (leftConvOp_adjoint μ h).symm (Lp.ext ?_)⟩
  have h1 := coeFn_invConj μ (ccToLp μ h)
  have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp (ccToLp_coeFn μ h)
  filter_upwards [h1, h2, ccToLp_coeFn μ (ccStar h)] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2; rw [hx3, hx1, hx2, ccStar_apply]

private theorem invConj_eq_self_of_mem_godementB [T2Space G] [μ.IsMulRightInvariant]
    [μ.IsInvInvariant] {X : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (hX : (X, v) ∈ godementB μ) (hsa : IsSelfAdjoint X) : invConj μ v = v := by
  have hadj : (X, invConj μ v) ∈ godementB μ := by
    have h := mem_godementB_adjoint μ hX; rwa [show X.adjoint = X from hsa.star_eq] at h
  have h0 : ((0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ), v - invConj μ v) ∈ godementB μ := by
    simpa [sub_self] using mem_godementB_sub μ hX hadj
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (norm_nonneg _)))
  rw [zero_add]
  obtain ⟨U, hU, hconv⟩ := exists_nhds_rightConvOp_norm_sub_lt μ (v - invConj μ v) hε
  obtain ⟨e, he_nn, he_symm, he_int, he_supp⟩ := exists_approxId_nhds μ U hU
  have heq : rightConvOp μ e (v - invConj μ v) = 0 := by
    rw [← rightConvOp_eq_apply_of_mem_godementB μ h0 e]; simp
  simpa [heq, norm_neg] using hconv e he_nn he_symm he_int he_supp

private theorem apply_eq_invConj_adjoint_of_mem_godementB [T2Space G] [μ.IsInvInvariant]
    {X Y : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v w : Lp ℂ 2 μ}
    (hX : (X, v) ∈ godementB μ) (hY : (Y, w) ∈ godementB μ) :
    X w = invConj μ (Y.adjoint (invConj μ v)) := by
  let S := {(leftConvOp μ h, ccToLp μ h) | h : C_c(G, ℂ)}
  have hS : ∀ h₁ h₂ : C_c(G, ℂ),
      leftConvOp μ h₁ (ccToLp μ h₂) =
        invConj μ ((leftConvOp μ h₂).adjoint (invConj μ (ccToLp μ h₁))) := fun h₁ h₂ ↦ by
    rw [leftConvOp_ccToLp, leftConvOp_adjoint]
    have hinv1 : invConj μ (ccToLp μ h₁) = ccToLp μ (ccStar h₁) := by
      refine Lp.ext ?_
      have ha := coeFn_invConj μ (ccToLp μ h₁)
      have hb := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
        (ccToLp_coeFn μ h₁)
      filter_upwards [ha, hb, ccToLp_coeFn μ (ccStar h₁)] with x hx1 hx2 hx3
      simp only [Function.comp_apply] at hx2; rw [hx3, hx1, hx2, ccStar_apply]
    rw [hinv1, leftConvOp_ccToLp]; refine Lp.ext ?_
    have ha := coeFn_invConj μ (ccToLp μ (ccConv μ (ccStar h₂) (ccStar h₁)))
    have hb := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
      (ccToLp_coeFn μ (ccConv μ (ccStar h₂) (ccStar h₁)))
    filter_upwards [ccToLp_coeFn μ (ccConv μ h₁ h₂), ha, hb] with x hx1 hx2 hx3
    simp only [Function.comp_apply] at hx3
    rw [hx1, hx2, hx3, ccConv_apply, ccConv_apply, ← integral_conj]
    calc ∫ y, h₁ y * h₂ (y⁻¹ * x) ∂μ
        = ∫ y, h₂ y⁻¹ * h₁ (x * y) ∂μ := by
          rw [← MeasureTheory.integral_mul_left_eq_self
            (fun u : G ↦ h₁ u * h₂ (u⁻¹ * x)) x (μ := μ)]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ by
            simp [mul_inv_rev, mul_assoc, mul_comm])
      _ = ∫ y, starRingEnd ℂ (ccStar h₂ y * ccStar h₁ (y⁻¹ * x⁻¹)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only
            simp only [map_mul, ccStar_apply, starRingEnd_self_apply, mul_inv_rev, inv_inv])
  let F : ((Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ) →
      ((Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ) → Lp ℂ 2 μ :=
    fun p q ↦ p.1 q.2 - invConj μ (q.1.adjoint (invConj μ p.2))
  have hF1 (q : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ) : Continuous (fun p ↦ F p q) :=
    ((continuous_eval_const q.2).comp continuous_fst).sub
      ((continuous_invConj μ).comp (q.1.adjoint.continuous.comp
        ((continuous_invConj μ).comp continuous_snd)))
  have hF2 (p : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × Lp ℂ 2 μ) : Continuous (fun q ↦ F p q) :=
    (p.1.continuous.comp continuous_snd).sub
      ((continuous_invConj μ).comp ((continuous_eval_const (invConj μ p.2)).comp
        (ContinuousLinearMap.adjoint.continuous.comp continuous_fst)))
  have hgen : S ⊆ {p | F p (Y, w) = 0} := by
    rintro _ ⟨h₁, rfl⟩
    exact (closure_minimal (by rintro _ ⟨h₂, rfl⟩; exact sub_eq_zero.mpr (hS h₁ h₂))
      ((isClosed_singleton (x := (0 : Lp ℂ 2 μ))).preimage
        (hF2 (leftConvOp μ h₁, ccToLp μ h₁)))) hY
  exact sub_eq_zero.mp ((closure_minimal hgen
    ((isClosed_singleton (x := (0 : Lp ℂ 2 μ))).preimage (hF1 (Y, w)))) hX)

private theorem mem_godementB_cfc_mul [T2Space G] {X : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (hX : (X, v) ∈ godementB μ) (hsa : IsSelfAdjoint X) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc (-‖X‖) ‖X‖)) :
    (cfc (fun t ↦ t * ψ t) X, cfc ψ X v) ∈ godementB μ := by
  rcases subsingleton_or_nontrivial (Lp ℂ 2 μ) with _ | _
  · have h1 : cfc (fun t ↦ t * ψ t) X = X := Subsingleton.elim _ _
    have h2 : cfc ψ X v = v := Subsingleton.elim _ _; rwa [h1, h2]
  have hmul : ∀ (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (a b : Lp ℂ 2 μ),
      (A, a) ∈ godementB μ → (B, b) ∈ godementB μ → (A * B, A b) ∈ godementB μ := by
    intro A B a b hA hB
    have hstep (h₁ : C_c(G, ℂ)) : (leftConvOp μ h₁ * B, leftConvOp μ h₁ b) ∈ godementB μ :=
      closure_minimal (by
        rintro _ ⟨h₂, rfl⟩; exact subset_closure ⟨ccConv μ h₁ h₂,
          Prod.ext (leftConvOp_comp_leftConvOp μ h₁ h₂).symm (leftConvOp_ccToLp μ h₁ h₂).symm⟩)
        (isClosed_closure.preimage (((ContinuousLinearMap.mul ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
          (leftConvOp μ h₁)).continuous.comp continuous_fst).prodMk
          ((leftConvOp μ h₁).continuous.comp continuous_snd))) hB
    exact closure_minimal (by rintro _ ⟨h₁, rfl⟩; exact hstep h₁) (isClosed_closure.preimage
      ((((ContinuousLinearMap.mul ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).flip B).continuous.comp
        continuous_fst).prodMk ((continuous_eval_const b).comp continuous_fst))) hA
  have hpow : ∀ n : ℕ, (X ^ (n + 1), (X ^ n) v) ∈ godementB μ := fun n ↦ by
    induction n with
    | zero => simpa using hX
    | succ n ih => simpa [pow_succ'] using hmul X (X ^ (n + 1)) v ((X ^ n) v) hX ih
  have hpoly : ∀ p : Polynomial ℝ,
      (X * Polynomial.aeval X p, Polynomial.aeval X p v) ∈ godementB μ := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa [map_add, mul_add, add_apply] using mem_godementB_add μ hp hq
    | monomial n a =>
      have h2 := mem_godementB_smul μ (a : ℂ) (hpow n)
      have hL : X * Polynomial.aeval X (Polynomial.monomial n a) = (a : ℂ) • X ^ (n + 1) := by
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          mul_smul_comm, ← pow_succ']
        ext ξ; rw [smul_apply, smul_apply, ← IsScalarTower.algebraMap_smul ℂ a ((X ^ (n + 1)) ξ)]
        rfl
      have hR : (Polynomial.aeval X (Polynomial.monomial n a)) v = (a : ℂ) • (X ^ n) v := by
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          smul_apply, ← IsScalarTower.algebraMap_smul ℂ a ((X ^ n) v)]; rfl
      rwa [hL, hR]
  have hspec : spectrum ℝ X ⊆ Set.Icc (-‖X‖) ‖X‖ := fun t ht ↦ by
    have h1 := spectrum.subset_closedBall_norm X ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1; exact abs_le.mp h1
  have hmul_cfc : cfc (fun t ↦ t * ψ t) X = X * cfc ψ X := by
    conv_rhs => lhs; rw [← cfc_id ℝ X hsa]
    exact cfc_mul (R := ℝ) id ψ X continuousOn_id (hψ.mono hspec)
  have hcl : IsClosed (godementB μ) := isClosed_closure
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε; let δ : ℝ := ε / ((‖X‖ + 1) * (‖v‖ + 1) + 1)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖X‖) ‖X‖ ψ hψ δ (by positivity)
  have hnorm_p : ‖cfc ψ X - Polynomial.aeval X p‖ ≤ δ := by
    rw [← cfc_polynomial p X hsa, ← cfc_sub (R := ℝ) ψ (fun x ↦ Polynomial.eval x p) X
      (hψ.mono hspec) p.continuous.continuousOn]
    exact norm_cfc_le (by positivity) fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp t (hspec ht)).le
  refine ⟨(X * Polynomial.aeval X p, Polynomial.aeval X p v), hpoly p, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, hmul_cfc, ← mul_sub, ← sub_apply]
  have hden1 : ‖X‖ < (‖X‖ + 1) * (‖v‖ + 1) + 1 := by nlinarith [norm_nonneg X, norm_nonneg v]
  have hden2 : ‖v‖ < (‖X‖ + 1) * (‖v‖ + 1) + 1 := by nlinarith [norm_nonneg X, norm_nonneg v]
  have hδp : 0 < δ := by dsimp only [δ]; positivity
  have hεeq : ((‖X‖ + 1) * (‖v‖ + 1) + 1) * δ = ε := by
    dsimp only [δ]; field_simp [(by positivity : (‖X‖ + 1) * (‖v‖ + 1) + 1 ≠ 0)]
  exact ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hnorm_p (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right hden1 hδp).trans_eq hεeq)),
    ((cfc ψ X - Polynomial.aeval X p).le_opNorm v).trans_lt
      ((mul_le_mul_of_nonneg_right hnorm_p (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left hden2 hδp).trans_eq (by rw [mul_comm, hεeq])))⟩

private theorem mem_closure_range_of_mem_godementB [T2Space G] [μ.IsMulRightInvariant]
    [μ.IsInvInvariant] {X : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (hX : (X, v) ∈ godementB μ) (hsa : IsSelfAdjoint X) :
    v ∈ (LinearMap.range X.toLinearMap).topologicalClosure := by
  let K : Submodule ℂ (Lp ℂ 2 μ) := (LinearMap.range X.toLinearMap).topologicalClosure
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hperp : ∀ z ∈ Kᗮ, ⟪z, v⟫_ℂ = 0 := fun z hz ↦ by
    have hXz : X z = 0 := by
      have h_all : ∀ u : Lp ℂ 2 μ, ⟪u, X z⟫_ℂ = 0 := fun u ↦ by
        have hadj : ⟪X u, z⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal K z).mp hz (X u) (Submodule.le_topologicalClosure _ ⟨u, rfl⟩)
        rwa [← ContinuousLinearMap.adjoint_inner_right, show X.adjoint = X from hsa.star_eq] at hadj
      exact (inner_self_eq_zero (𝕜 := ℂ)).mp (h_all (X z))
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg _))
    rw [zero_add]
    obtain ⟨U, hU, hconv⟩ := exists_nhds_rightConvOp_norm_sub_lt μ z
      (div_pos hε (by positivity : 0 < ‖v‖ + 1))
    obtain ⟨e, he_nn, he_symm, he_int, he_supp⟩ := exists_approxId_nhds μ U hU
    have h0 : ⟪rightConvOp μ e z, v⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, rightConvOp_adjoint,
        ← rightConvOp_eq_apply_of_mem_godementB μ hX (ccStar e),
        ← ContinuousLinearMap.adjoint_inner_left, show X.adjoint = X from hsa.star_eq, hXz,
        inner_zero_left]
    calc ‖⟪z, v⟫_ℂ‖ = ‖⟪z - rightConvOp μ e z, v⟫_ℂ‖ := by rw [inner_sub_left, h0, sub_zero]
      _ ≤ ‖z - rightConvOp μ e z‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ (ε / (‖v‖ + 1)) * ‖v‖ := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right
            (hconv e he_nn he_symm he_int he_supp).le (norm_nonneg _)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  change v ∈ K; rw [← Submodule.orthogonal_orthogonal K]
  exact (Submodule.mem_orthogonal Kᗮ v).mpr hperp

private theorem mem_closure_leftConvOp_of_mem_godementB {X : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {v : Lp ℂ 2 μ} (hX : (X, v) ∈ godementB μ) :
    X ∈ closure (Set.range (leftConvOp μ)) :=
  (closure_minimal (by rintro _ ⟨h, rfl⟩; exact subset_closure ⟨h, rfl⟩)
    (isClosed_closure.preimage continuous_fst)) hX

private theorem conjOp_mem_closure_leftConvOp {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ closure (Set.range (leftConvOp μ))) :
    conjOp μ T ∈ closure (Set.range (leftConvOp μ)) :=
  (closure_minimal
    (by rintro _ ⟨h, rfl⟩; exact subset_closure ⟨ccConj h, (conjOp_leftConvOp μ h).symm⟩)
    (isClosed_closure.preimage (continuous_conjOp μ))) hT

end ClosureAlgebra

/-! ### Section 3: Godement square-root construction for finite `C_c` sums -/

section GodementSqrt

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

private structure GodementWitness [μ.IsInvInvariant] (q : C_c(G, ℂ)) where
  vec : Lp ℂ 2 μ
  invConj_eq : invConj μ vec = vec
  coeff_eq : ∀ x : G, coeff μ (conjLp vec) (conjLp vec) x = q x
  approx_op : ℝ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  approx_vec : ℝ → Lp ℂ 2 μ
  approx_mem : ∀ δ : ℝ, 0 < δ → (approx_op δ, approx_vec δ) ∈ godementB μ
  approx_nonneg : ∀ δ : ℝ, 0 < δ → 0 ≤ approx_op δ
  approx_sa : ∀ δ : ℝ, 0 < δ → IsSelfAdjoint (approx_op δ)
  approx_invConj : ∀ δ : ℝ, 0 < δ → invConj μ (approx_vec δ) = approx_vec δ
  approx_tendsto : Tendsto approx_vec (𝓝[>] 0) (𝓝 vec)

omit [LocallyCompactSpace G] [μ.Regular] in
private lemma cc_approxId_conv_bound (q : C_c(G, ℂ)) {δ : ℝ} (x : G) (e₁' e₂' : C_c(G, ℂ))
    (ha1 : ∀ y, 0 ≤ (e₁' y).re ∧ (e₁' y).im = 0) (hc1 : ∫ y, (e₁' y).re ∂μ = 1)
    (hd1 : ∀ y ∈ tsupport (e₁' : G → ℂ), ‖q (y * x) - q x‖ < δ)
    (hconv_pt : ∀ z : G, ‖ccConv μ q e₂' z - q z‖ ≤ δ) :
    ‖(∫ y, ((e₁' y).re : ℂ) * ccConv μ q e₂' (y * x) ∂μ) - q x‖ ≤ 2 * δ := by
  have hsupp : ∀ {f : G → ℂ}, (∀ y, y ∉ tsupport (e₁' : G → ℂ) → f y = 0) → Continuous f →
      Integrable f μ := fun h0 hc ↦
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      e₁'.hasCompactSupport fun y hy ↦ by by_contra hmem; exact hy (h0 y hmem))
  have hsuppr : ∀ {f : G → ℝ}, (∀ y, y ∉ tsupport (e₁' : G → ℂ) → f y = 0) → Continuous f →
      Integrable f μ := fun h0 hc ↦
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      e₁'.hasCompactSupport fun y hy ↦ by by_contra hmem; exact hy (h0 y hmem))
  have hint_re : Integrable (fun y ↦ (e₁' y).re) μ := hsuppr
    (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
    (Complex.continuous_re.comp e₁'.continuous)
  have hqx : q x = ∫ y, ((e₁' y).re : ℂ) * q x ∂μ := by
    rw [integral_mul_const]
    have he1 : ∫ y, ((e₁' y).re : ℂ) ∂μ = 1 := by
      change ∫ y, Complex.ofRealCLM (e₁' y).re ∂μ = 1
      rw [Complex.ofRealCLM.integral_comp_comm hint_re]
      change ((∫ y, (e₁' y).re ∂μ : ℝ) : ℂ) = 1; rw [hc1]; simp
    rw [he1, one_mul]
  have hint_a : Integrable (fun y ↦ ((e₁' y).re : ℂ) * ccConv μ q e₂' (y * x)) μ :=
    hsupp (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
      ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp e₁'.continuous)).mul
        ((ccConv μ q e₂').continuous.comp (continuous_mul_const x)))
  have hint_b : Integrable (fun y ↦ ((e₁' y).re : ℂ) * q x) μ :=
    hsupp (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
      ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp e₁'.continuous)).mul
        continuous_const)
  rw [hqx, ← integral_sub hint_a hint_b]
  calc ‖∫ y, (((e₁' y).re : ℂ) * ccConv μ q e₂' (y * x) - ((e₁' y).re : ℂ) * q x) ∂μ‖
      ≤ ∫ y, ‖((e₁' y).re : ℂ) * ccConv μ q e₂' (y * x) - ((e₁' y).re : ℂ) * q x‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ y, (e₁' y).re * ‖ccConv μ q e₂' (y * x) - q x‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha1 y).1])
    _ ≤ ∫ y, (e₁' y).re * (2 * δ) ∂μ := integral_mono
        (hsuppr (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
          ((Complex.continuous_re.comp e₁'.continuous).mul
            (((ccConv μ q e₂').continuous.comp (continuous_mul_const x)).sub
              continuous_const).norm))
        (hsuppr (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
          ((Complex.continuous_re.comp e₁'.continuous).mul continuous_const)) fun y ↦ by
        by_cases hy : y ∈ tsupport (e₁' : G → ℂ)
        · have hq_bd : ‖q (y * x) - q x‖ < δ := hd1 y hy
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans' (by
            rw [show ccConv μ q e₂' (y * x) - q x = (ccConv μ q e₂' (y * x) - q (y * x)) +
              (q (y * x) - q x) from by ring_nf]) |>.trans (by linarith [hconv_pt (y * x)]))
            (ha1 y).1
        · simp [image_eq_zero_of_notMem_tsupport hy]
    _ = 2 * δ := by rw [integral_mul_const, hc1, one_mul]

private theorem exists_godementWitness [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {ι : Type*} (s : Finset ι) (f : ι → C_c(G, ℂ)) :
    Nonempty (GodementWitness μ (∑ i ∈ s, ccCoeffSelf μ (f i))) := by
  classical
  let q : C_c(G, ℂ) := ∑ i ∈ s, ccCoeffSelf μ (f i)
  let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := leftConvOp μ q
  have hA_nn : 0 ≤ A := by
    rw [show A = ∑ i ∈ s, leftConvOp μ (ccCoeffSelf μ (f i)) from leftConvOp_sum μ s _]
    exact Finset.sum_nonneg fun i _ ↦ leftConvOp_ccCoeffSelf_nonneg μ (f i)
  have hA_sa : IsSelfAdjoint A := .of_nonneg hA_nn
  let S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := cfc (Real.sqrt : ℝ → ℝ) A
  have hS_nn : 0 ≤ S := cfc_nonneg fun t _ ↦ Real.sqrt_nonneg t
  have hS_sa : IsSelfAdjoint S := IsSelfAdjoint.cfc
  have hSS : S * S = A := by
    rw [← cfc_mul (R := ℝ) Real.sqrt Real.sqrt A Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    exact (cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA_nn ht)).trans
      (cfc_id ℝ A hA_sa)
  have hS_apply (ξ : Lp ℂ 2 μ) : S (S ξ) = A ξ :=
    congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) hSS
  have hcauchy_mod : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (1 : G), ∀ e₁ e₂ : C_c(G, ℂ),
      (∀ x, 0 ≤ (e₁ x).re ∧ (e₁ x).im = 0) → (∀ x, e₁ x⁻¹ = e₁ x) →
      ∫ x, (e₁ x).re ∂μ = 1 → tsupport (e₁ : G → ℂ) ⊆ V →
      (∀ x, 0 ≤ (e₂ x).re ∧ (e₂ x).im = 0) → (∀ x, e₂ x⁻¹ = e₂ x) →
      ∫ x, (e₂ x).re ∂μ = 1 → tsupport (e₂ : G → ℂ) ⊆ V →
      ‖S (ccToLp μ e₁) - S (ccToLp μ e₂)‖ < ε := by
    intro ε hε; let δ : ℝ := ε ^ 2 / 9; have hδ_pos : 0 < δ := by positivity
    obtain ⟨V₁, hV₁_open, h1V₁, -, hV₁_unif⟩ := exists_open_nhds_one_left_unif q hδ_pos
    have hV₂ : {x : G | ‖q x - q 1‖ < δ} ∈ 𝓝 (1 : G) :=
      (isOpen_lt (q.continuous.sub continuous_const).norm continuous_const).mem_nhds
        (by simp [hδ_pos])
    refine ⟨V₁ ∩ {x : G | ‖q x - q 1‖ < δ}, Filter.inter_mem (hV₁_open.mem_nhds h1V₁) hV₂,
      fun e₁ e₂ h1a h1b h1c h1d h2a h2b h2c h2d ↦ ?_⟩
    have hpair_bd (e₁' e₂' : C_c(G, ℂ)) (ha1 : ∀ x, 0 ≤ (e₁' x).re ∧ (e₁' x).im = 0)
        (hc1 : ∫ x, (e₁' x).re ∂μ = 1) (hd1 : tsupport (e₁' : G → ℂ) ⊆ V₁ ∩ {x | ‖q x - q 1‖ < δ})
        (ha2 : ∀ x, 0 ≤ (e₂' x).re ∧ (e₂' x).im = 0) (hb2 : ∀ x, e₂' x⁻¹ = e₂' x)
        (hc2 : ∫ x, (e₂' x).re ∂μ = 1) (hd2 : tsupport (e₂' : G → ℂ) ⊆ V₁ ∩ {x | ‖q x - q 1‖ < δ}) :
        ‖⟪ccToLp μ e₁', A (ccToLp μ e₂')⟫_ℂ - q 1‖ ≤ 2 * δ := by
      have hconv_pt (z : G) : ‖ccConv μ q e₂' z - q z‖ ≤ δ :=
        ccConv_sub_norm_le_of_approxId μ q e₂' ha2 hb2 hc2 (hd2.trans Set.inter_subset_left)
          (fun a b hab ↦ (hV₁_unif a b hab).le) z
      have hinner : ⟪ccToLp μ e₁', A (ccToLp μ e₂')⟫_ℂ =
          ∫ x, ((e₁' x).re : ℂ) * ccConv μ q e₂' (x * 1) ∂μ := by
        change ⟪ccToLp μ e₁', leftConvOp μ q (ccToLp μ e₂')⟫_ℂ = _
        rw [leftConvOp_ccToLp, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ccToLp_coeFn μ e₁', ccToLp_coeFn μ (ccConv μ q e₂')] with x hx1 hx2
        have hconj : starRingEnd ℂ (e₁' x) = ((e₁' x).re : ℂ) :=
          Complex.ext (by simp) (by simp [(ha1 x).2])
        rw [hx1, hx2, RCLike.inner_apply, hconj, mul_comm, mul_one]
      rw [hinner]
      exact cc_approxId_conv_bound μ q 1 e₁' e₂' ha1 hc1
        (fun y hy ↦ by simpa using (hd1 hy).2) hconv_pt
    have hsq : ‖S (ccToLp μ e₁) - S (ccToLp μ e₂)‖ ^ 2 ≤ 8 * δ := by
      let ξdiff : Lp ℂ 2 μ := ccToLp μ e₁ - ccToLp μ e₂
      have hnorm_sq : ‖S ξdiff‖ ^ 2 = (⟪ξdiff, A ξdiff⟫_ℂ).re := by
        have h1 : ((‖S ξdiff‖ ^ 2 : ℝ) : ℂ) = ⟪S ξdiff, S ξdiff⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        have h2 : ⟪S ξdiff, S ξdiff⟫_ℂ = ⟪ξdiff, A ξdiff⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, show S.adjoint = S from hS_sa.star_eq,
            hS_apply ξdiff]
        simpa only [Complex.ofReal_re] using congrArg Complex.re (h1.trans h2)
      rw [← map_sub, hnorm_sq]
      have hexp : ⟪ξdiff, A ξdiff⟫_ℂ =
          (⟪ccToLp μ e₁, A (ccToLp μ e₁)⟫_ℂ - q 1) - (⟪ccToLp μ e₁, A (ccToLp μ e₂)⟫_ℂ - q 1) -
          (⟪ccToLp μ e₂, A (ccToLp μ e₁)⟫_ℂ - q 1) + (⟪ccToLp μ e₂, A (ccToLp μ e₂)⟫_ℂ - q 1) := by
        dsimp only [ξdiff]; simp only [map_sub, inner_sub_left, inner_sub_right]; ring
      rw [hexp]
      calc ((⟪ccToLp μ e₁, A (ccToLp μ e₁)⟫_ℂ - q 1) - (⟪ccToLp μ e₁, A (ccToLp μ e₂)⟫_ℂ - q 1) -
            (⟪ccToLp μ e₂, A (ccToLp μ e₁)⟫_ℂ - q 1) + (⟪ccToLp μ e₂, A (ccToLp μ e₂)⟫_ℂ - q 1)).re
          ≤ ‖(⟪ccToLp μ e₁, A (ccToLp μ e₁)⟫_ℂ - q 1) - (⟪ccToLp μ e₁, A (ccToLp μ e₂)⟫_ℂ - q 1) -
            (⟪ccToLp μ e₂, A (ccToLp μ e₁)⟫_ℂ - q 1) + (⟪ccToLp μ e₂, A (ccToLp μ e₂)⟫_ℂ - q 1)‖ :=
              Complex.re_le_norm _
        _ ≤ ‖⟪ccToLp μ e₁, A (ccToLp μ e₁)⟫_ℂ - q 1‖ + ‖⟪ccToLp μ e₁, A (ccToLp μ e₂)⟫_ℂ - q 1‖ +
            ‖⟪ccToLp μ e₂, A (ccToLp μ e₁)⟫_ℂ - q 1‖ +
            ‖⟪ccToLp μ e₂, A (ccToLp μ e₂)⟫_ℂ - q 1‖ := by
              calc _ ≤ ‖(⟪ccToLp μ e₁, A (ccToLp μ e₁)⟫_ℂ - q 1) -
                    (⟪ccToLp μ e₁, A (ccToLp μ e₂)⟫_ℂ - q 1) -
                    (⟪ccToLp μ e₂, A (ccToLp μ e₁)⟫_ℂ - q 1)‖ +
                  ‖⟪ccToLp μ e₂, A (ccToLp μ e₂)⟫_ℂ - q 1‖ := norm_add_le _ _
                _ ≤ ‖(⟪ccToLp μ e₁, A (ccToLp μ e₁)⟫_ℂ - q 1) -
                      (⟪ccToLp μ e₁, A (ccToLp μ e₂)⟫_ℂ - q 1)‖ +
                    ‖⟪ccToLp μ e₂, A (ccToLp μ e₁)⟫_ℂ - q 1‖ +
                    ‖⟪ccToLp μ e₂, A (ccToLp μ e₂)⟫_ℂ - q 1‖ := by gcongr; exact norm_sub_le _ _
                _ ≤ _ := by gcongr; exact norm_sub_le _ _
        _ ≤ 2 * δ + 2 * δ + 2 * δ + 2 * δ := by
            gcongr
            · exact hpair_bd e₁ e₁ h1a h1c h1d h1a h1b h1c h1d
            · exact hpair_bd e₁ e₂ h1a h1c h1d h2a h2b h2c h2d
            · exact hpair_bd e₂ e₁ h2a h2c h2d h1a h1b h1c h1d
            · exact hpair_bd e₂ e₂ h2a h2c h2d h2a h2b h2c h2d
        _ = 8 * δ := by ring
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hsq.trans_lt (by
      have h8 : 8 * δ < ε ^ 2 := by dsimp only [δ]; linarith [sq_pos_of_pos hε]
      exact h8))
  let Vseq (n : ℕ) : Set G := (hcauchy_mod ((1 / 2 : ℝ) ^ n) (by positivity)).choose
  have hVseq (n : ℕ) := (hcauchy_mod ((1 / 2 : ℝ) ^ n) (by positivity)).choose_spec
  let U : ℕ → Set G := Nat.rec (Vseq 0) (fun n prev ↦ prev ∩ Vseq (n + 1))
  have hU_mem (n : ℕ) : U n ∈ 𝓝 (1 : G) := by
    induction n with
    | zero => exact (hVseq 0).1
    | succ n ih => exact Filter.inter_mem ih (hVseq (n + 1)).1
  have hU_sub_V : ∀ m n : ℕ, n ≤ m → U m ⊆ Vseq n := by
    intro m n hnm; induction hnm with
    | refl => cases n <;> [exact Subset.rfl; exact Set.inter_subset_right]
    | step _ ih => exact Set.inter_subset_left.trans ih
  let e_seq (n : ℕ) : C_c(G, ℂ) := (exists_approxId_nhds μ (U n) (hU_mem n)).choose
  have he_seq (n : ℕ) := (exists_approxId_nhds μ (U n) (hU_mem n)).choose_spec
  have hcauchy : CauchySeq (fun n : ℕ ↦ S (ccToLp μ (e_seq n))) := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n ↦ ?_
    rw [dist_eq_norm, one_mul]
    exact ((hVseq n).2 (e_seq n) (e_seq (n + 1)) (he_seq n).1 (he_seq n).2.1 (he_seq n).2.2.1
      ((he_seq n).2.2.2.trans (hU_sub_V n n le_rfl)) (he_seq (n + 1)).1 (he_seq (n + 1)).2.1
      (he_seq (n + 1)).2.2.1
      ((he_seq (n + 1)).2.2.2.trans (hU_sub_V (n + 1) n (Nat.le_succ n)))).le
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_net : ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 (1 : G), ∀ e' : C_c(G, ℂ),
      (∀ x, 0 ≤ (e' x).re ∧ (e' x).im = 0) → (∀ x, e' x⁻¹ = e' x) →
      ∫ x, (e' x).re ∂μ = 1 → tsupport (e' : G → ℂ) ⊆ W → ‖S (ccToLp μ e') - g‖ < ε := by
    intro ε hε; obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let m : ℕ := max n N
    have hm1 : ‖S (ccToLp μ (e_seq m)) - g‖ < ε / 2 := by
      simpa [dist_eq_norm] using hn m (le_max_left n N)
    have hm2 : (1 / 2 : ℝ) ^ m < ε / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right n N)).trans_lt hN
    refine ⟨U m, hU_mem m, fun e' ha hb hc hd ↦ ?_⟩
    have hdiff : ‖S (ccToLp μ e') - S (ccToLp μ (e_seq m))‖ < (1 / 2 : ℝ) ^ m :=
      (hVseq m).2 e' (e_seq m) ha hb hc (hd.trans (hU_sub_V m m le_rfl))
        (he_seq m).1 (he_seq m).2.1 (he_seq m).2.2.1 ((he_seq m).2.2.2.trans (hU_sub_V m m le_rfl))
    calc ‖S (ccToLp μ e') - g‖ ≤ ‖S (ccToLp μ e') - S (ccToLp μ (e_seq m))‖ +
          ‖S (ccToLp μ (e_seq m)) - g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  have hS_closure : g ∈ (LinearMap.range S.toLinearMap).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hg_lim
      (Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _ ⟨ccToLp μ (e_seq n), rfl⟩)
  have hSg : S g = ccToLp μ q := by
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (norm_nonneg _)))
    rw [zero_add]
    obtain ⟨W₁, hW₁, hgW₁⟩ := hg_net (ε / (2 * (‖S‖ + 1))) (by positivity)
    obtain ⟨W₂, hW₂, hconv⟩ := exists_nhds_ccConv_norm_sub_lt μ q (half_pos hε)
    obtain ⟨e', ha, hb, hc, hd⟩ := exists_approxId_nhds μ (W₁ ∩ W₂) (Filter.inter_mem hW₁ hW₂)
    have h1 : ‖S (g - S (ccToLp μ e'))‖ < ε / 2 := by
      have hlt := hgW₁ e' ha hb hc (hd.trans Set.inter_subset_left); rw [norm_sub_rev] at hlt
      calc ‖S (g - S (ccToLp μ e'))‖ ≤ ‖S‖ * ‖g - S (ccToLp μ e')‖ := S.le_opNorm _
        _ ≤ ‖S‖ * (ε / (2 * (‖S‖ + 1))) := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
        _ < ε / 2 := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg S]
    have h2 : ‖S (S (ccToLp μ e')) - ccToLp μ q‖ < ε / 2 := by
      rw [hS_apply]; change ‖leftConvOp μ q (ccToLp μ e') - ccToLp μ q‖ < ε / 2
      rw [leftConvOp_ccToLp]; exact hconv e' ha hb hc (hd.trans Set.inter_subset_right)
    have hsplit :
        S g - ccToLp μ q = S (g - S (ccToLp μ e')) + (S (S (ccToLp μ e')) - ccToLp μ q) := by
      rw [map_sub]; abel
    rw [hsplit]; exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  have hcomm_R (x : G) : (rightRegular μ x).toLinearIsometry.toContinuousLinearMap * S =
      S * (rightRegular μ x).toLinearIsometry.toContinuousLinearMap :=
    commute_cfc_of_commute (ContinuousLinearMap.ext fun ξ ↦ rightRegular_comp_leftConvOp μ x q ξ)
      hA_sa Real.continuous_sqrt.continuousOn
  have hrho_g (x : G) : ⟪g, rightRegular μ x g⟫_ℂ = q x := by
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (norm_nonneg _)))
    rw [zero_add]; let δ := ε / (2 * (‖g‖ + 1) + 4); have hδ_pos : 0 < δ := by positivity
    obtain ⟨W₁, hW₁, hgW₁⟩ := hg_net (min 1 δ) (lt_min one_pos hδ_pos)
    obtain ⟨V₁, hV₁_open, h1V₁, -, hV₁_unif⟩ := exists_open_nhds_one_left_unif q hδ_pos
    have hW₂ : {y : G | ‖q (y * x) - q x‖ < δ} ∈ 𝓝 (1 : G) :=
      (isOpen_lt ((q.continuous.comp (continuous_mul_const x)).sub continuous_const).norm
        continuous_const).mem_nhds (by simp [hδ_pos])
    obtain ⟨e', ha, hb, hc, hd⟩ := exists_approxId_nhds μ (W₁ ∩ (V₁ ∩ {y | ‖q (y * x) - q x‖ < δ}))
      (Filter.inter_mem hW₁ (Filter.inter_mem (hV₁_open.mem_nhds h1V₁) hW₂))
    let g' := S (ccToLp μ e')
    have hg'_norm : ‖g' - g‖ < min 1 δ := hgW₁ e' ha hb hc (hd.trans Set.inter_subset_left)
    have hg'_le : ‖g'‖ ≤ ‖g‖ + 1 := by
      linarith [norm_sub_norm_le g' g, hg'_norm.trans_le (min_le_left _ _)]
    have hdiff_g : ‖⟪g, rightRegular μ x g⟫_ℂ - ⟪g', rightRegular μ x g'⟫_ℂ‖ ≤
        (2 * ‖g‖ + 1) * δ := by
      rw [show ⟪g, rightRegular μ x g⟫_ℂ - ⟪g', rightRegular μ x g'⟫_ℂ =
        ⟪g - g', rightRegular μ x g⟫_ℂ + ⟪g', rightRegular μ x (g - g')⟫_ℂ from by
          rw [inner_sub_left, map_sub, inner_sub_right]; ring]
      have h1 : ‖⟪g - g', rightRegular μ x g⟫_ℂ‖ ≤ ‖g - g'‖ * ‖g‖ :=
        (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
      have h2 : ‖⟪g', rightRegular μ x (g - g')⟫_ℂ‖ ≤ ‖g'‖ * ‖g - g'‖ :=
        (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
      have hgg' : ‖g - g'‖ ≤ δ := by rw [norm_sub_rev]; exact hg'_norm.le.trans (min_le_right _ _)
      calc ‖⟪g - g', rightRegular μ x g⟫_ℂ + ⟪g', rightRegular μ x (g - g')⟫_ℂ‖
          ≤ ‖g - g'‖ * ‖g‖ + ‖g'‖ * ‖g - g'‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ δ * ‖g‖ + (‖g‖ + 1) * δ := by gcongr
        _ = (2 * ‖g‖ + 1) * δ := by ring
    have hg'_eq :
        ⟪g', rightRegular μ x g'⟫_ℂ = ∫ y, ((e' y).re : ℂ) * ccConv μ q e' (y * x) ∂μ := by
      have hcomm_apply :
          rightRegular μ x (S (ccToLp μ e')) = S (rightRegular μ x (ccToLp μ e')) :=
        congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T (ccToLp μ e')) (hcomm_R x)
      have h1 :
          ⟪g', rightRegular μ x g'⟫_ℂ = ⟪ccToLp μ e', rightRegular μ x (A (ccToLp μ e'))⟫_ℂ := by
        dsimp only [g']; rw [hcomm_apply, ← ContinuousLinearMap.adjoint_inner_right,
          show S.adjoint = S from hS_sa.star_eq, hS_apply]
        exact congrArg (⟪ccToLp μ e', ·⟫_ℂ) (rightRegular_comp_leftConvOp μ x q (ccToLp μ e')).symm
      rw [h1]; change ⟪ccToLp μ e', rightRegular μ x (leftConvOp μ q (ccToLp μ e'))⟫_ℂ = _
      rw [leftConvOp_ccToLp, L2.inner_def]
      have hshift :=
        (MeasureTheory.measurePreserving_mul_right μ x).quasiMeasurePreserving.ae_eq_comp
          (ccToLp_coeFn μ (ccConv μ q e'))
      refine integral_congr_ae ?_
      filter_upwards [ccToLp_coeFn μ e', coeFn_rightRegular μ x (ccToLp μ (ccConv μ q e')),
        hshift] with y hy1 hy2 hy3
      simp only [Function.comp_apply] at hy3
      have hconj : starRingEnd ℂ (e' y) = ((e' y).re : ℂ) :=
        Complex.ext (by simp) (by simp [(ha y).2])
      rw [hy1, hy2.trans hy3, RCLike.inner_apply, hconj, mul_comm]
    have hdiff_q : ‖⟪g', rightRegular μ x g'⟫_ℂ - q x‖ ≤ 2 * δ := by
      rw [hg'_eq]
      exact cc_approxId_conv_bound μ q x e' e' ha hc (fun y hy ↦ (hd hy).2.2) fun z ↦
        ccConv_sub_norm_le_of_approxId μ q e' ha hb hc
          (hd.trans (Set.inter_subset_right.trans Set.inter_subset_left))
          (fun a b hab ↦ (hV₁_unif a b hab).le) z
    calc ‖⟪g, rightRegular μ x g⟫_ℂ - q x‖
        ≤ ‖⟪g, rightRegular μ x g⟫_ℂ - ⟪g', rightRegular μ x g'⟫_ℂ‖ +
            ‖⟪g', rightRegular μ x g'⟫_ℂ - q x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (2 * ‖g‖ + 1) * δ + 2 * δ := add_le_add hdiff_g hdiff_q
      _ < ε := by
          dsimp only [δ]; rw [show (2 * ‖g‖ + 1) * (ε / (2 * (‖g‖ + 1) + 4)) +
            2 * (ε / (2 * (‖g‖ + 1) + 4)) = ε * (2 * ‖g‖ + 3) / (2 * ‖g‖ + 6) from by ring]
          rw [div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg g]
  let S_op (δ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := cfc (fun t : ℝ ↦ t / Real.sqrt (max t 0 + δ)) A
  let g_vec (δ : ℝ) : Lp ℂ 2 μ := (cfc (fun t : ℝ ↦ (Real.sqrt (max t 0 + δ))⁻¹) A) (ccToLp μ q)
  have hAq_mem : (A, ccToLp μ q) ∈ godementB μ := subset_closure ⟨q, rfl⟩
  have hψ_cont (δ : ℝ) (hδ : 0 < δ) : Continuous (fun t : ℝ ↦ (Real.sqrt (max t 0 + δ))⁻¹) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add
        continuous_const)).continuousAt).inv₀
        (Real.sqrt_ne_zero'.mpr (by change 0 < max t 0 + δ; linarith [le_max_right t 0]))
  have hS_mem (δ : ℝ) (hδ : 0 < δ) : (S_op δ, g_vec δ) ∈ godementB μ := by
    have hmul : S_op δ = cfc (fun t : ℝ ↦ t * (Real.sqrt (max t 0 + δ))⁻¹) A :=
      cfc_congr fun t _ ↦ by rw [div_eq_mul_inv]
    rw [hmul]; exact mem_godementB_cfc_mul μ hAq_mem hA_sa (hψ_cont δ hδ).continuousOn
  have hS_nn' (δ : ℝ) (_ : 0 < δ) : 0 ≤ S_op δ :=
    cfc_nonneg fun t ht ↦ div_nonneg (spectrum_nonneg_of_nonneg hA_nn ht) (Real.sqrt_nonneg _)
  have hS_sa' (δ : ℝ) (_ : 0 < δ) : IsSelfAdjoint (S_op δ) := IsSelfAdjoint.cfc
  have hg_invConj (δ : ℝ) (hδ : 0 < δ) : invConj μ (g_vec δ) = g_vec δ :=
    invConj_eq_self_of_mem_godementB μ (hS_mem δ hδ) (hS_sa' δ hδ)
  have hg_tend : Tendsto g_vec (𝓝[>] 0) (𝓝 g) := by
    have hcont_s (δ : ℝ) (hδ : 0 < δ) : Continuous (fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + δ)) :=
      continuous_iff_continuousAt.mpr fun s ↦ continuousAt_id.div
        (Real.continuous_sqrt.continuousAt.comp
          ((continuous_pow 2).continuousAt.add continuousAt_const))
        (Real.sqrt_ne_zero'.mpr (by positivity))
    have heq : ∀ δ : ℝ, 0 < δ → g_vec δ = cfc (fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + δ)) S g := by
      intro δ hδ; dsimp only [g_vec]; rw [← hSg]
      have hmul : cfc (fun t : ℝ ↦ (Real.sqrt (max t 0 + δ))⁻¹) A * S =
          cfc (fun t : ℝ ↦ Real.sqrt t / Real.sqrt (t + δ)) A := by
        rw [← cfc_mul (R := ℝ) (fun t ↦ (Real.sqrt (max t 0 + δ))⁻¹) Real.sqrt A
          (hψ_cont δ hδ).continuousOn Real.continuous_sqrt.continuousOn]
        exact cfc_congr fun t ht ↦ by
          rw [max_eq_left (spectrum_nonneg_of_nonneg hA_nn ht), mul_comm, div_eq_mul_inv]
      have hcomp : cfc (fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + δ)) S =
          cfc ((fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + δ)) ∘ Real.sqrt) A :=
        (cfc_comp (R := ℝ) (fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + δ)) Real.sqrt A hA_sa
          (hcont_s δ hδ).continuousOn Real.continuous_sqrt.continuousOn).symm
      have hcongr : cfc (fun t : ℝ ↦ Real.sqrt t / Real.sqrt (t + δ)) A =
          cfc ((fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + δ)) ∘ Real.sqrt) A :=
        cfc_congr fun t ht ↦ by
          simp only [Function.comp_apply, Real.sq_sqrt (spectrum_nonneg_of_nonneg hA_nn ht)]
      change (cfc (fun t : ℝ ↦ (Real.sqrt (max t 0 + δ))⁻¹) A * S) g = _
      rw [hmul, hcongr, ← hcomp]
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun δ hδ ↦ (heq δ hδ).symm) ?_
    refine tendsto_cfc_of_closure_range hS_sa hS_closure
      (fun δ s ↦ s / Real.sqrt (s ^ 2 + δ)) (fun δ hδ ↦ (hcont_s δ hδ).continuousOn) ?_ ?_
    · intro δ hδ s hs
      have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg hS_nn hs
      have hden : 0 < Real.sqrt (s ^ 2 + δ) := Real.sqrt_pos.mpr (by positivity)
      have hle : s ≤ Real.sqrt (s ^ 2 + δ) :=
        (Real.sqrt_sq hs0).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      rw [Real.norm_eq_abs, abs_le]
      have h0 : 0 ≤ s / Real.sqrt (s ^ 2 + δ) := div_nonneg hs0 hden.le
      have h1 : s / Real.sqrt (s ^ 2 + δ) ≤ 1 := (div_le_one hden).mpr hle
      constructor <;> linarith
    · refine ⟨Real.sqrt, fun _ _ ↦ Real.sqrt_nonneg _,
        by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        fun δ hδ s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg hS_nn hs
      have hden : 0 < Real.sqrt (s ^ 2 + δ) := Real.sqrt_pos.mpr (by positivity)
      have hle : s ≤ Real.sqrt (s ^ 2 + δ) :=
        (Real.sqrt_sq hs0).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      have hdiff : Real.sqrt (s ^ 2 + δ) - s ≤ Real.sqrt δ := by
        have hm : 0 ≤ 2 * s * Real.sqrt δ :=
          mul_nonneg (mul_nonneg zero_le_two hs0) (Real.sqrt_nonneg δ)
        have hsq : s ^ 2 + δ ≤ (s + Real.sqrt δ) ^ 2 := by nlinarith [Real.sq_sqrt hδ.le, hm]
        linarith [Real.sqrt_le_sqrt hsq, Real.sqrt_sq (by positivity : 0 ≤ s + Real.sqrt δ)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0,
        show |s / Real.sqrt (s ^ 2 + δ) - 1| = 1 - s / Real.sqrt (s ^ 2 + δ) from
          (abs_of_nonpos (sub_nonpos.mpr ((div_le_one hden).mpr hle))).trans (by ring)]
      have halg : s * (1 - s / Real.sqrt (s ^ 2 + δ)) =
          (s / Real.sqrt (s ^ 2 + δ)) * (Real.sqrt (s ^ 2 + δ) - s) := by field_simp [hden.ne']
      rw [halg]
      exact (mul_le_mul ((div_le_one hden).mpr hle) hdiff (sub_nonneg.mpr hle) zero_le_one).trans_eq
        (one_mul _)
  have hg_inv : invConj μ g = g :=
    tendsto_nhds_unique ((continuous_invConj μ).continuousAt.tendsto.comp hg_tend)
      (hg_tend.congr' (eventually_nhdsWithin_of_forall fun δ hδ ↦ (hg_invConj δ hδ).symm))
  have hinv_eq_conj : invLp μ g = conjLp g := invLp_eq_conjLp_of_invConj_eq μ hg_inv
  have hcoeff : ∀ x : G, coeff μ (conjLp g) (conjLp g) x = q x := fun x ↦ by
    rw [coeff_apply, ← hinv_eq_conj, ← invLp_rightRegular μ x g, (invLp μ).inner_map_map, hrho_g x]
  exact ⟨⟨g, hg_inv, hcoeff, S_op, g_vec, hS_mem, hS_nn', hS_sa', hg_invConj, hg_tend⟩⟩

end GodementSqrt

/-! ### Section 4: Powers–Størmer inequality for finite `C_c` sums -/

section PowersStormer

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

private lemma powers_stormer_inner_re [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {D P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {d p : Lp ℂ 2 μ}
    (hDd : (D, d) ∈ godementB μ) (hPp : (P, p) ∈ godementB μ) (hD_sa : IsSelfAdjoint D)
    (hp_inv : invConj μ p = p) {q : ℝ → ℝ} (hq_cont : Continuous q)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (⟪cfc q D d, P (cfc q D d)⟫_ℂ).re =
        s * (⟪d, cfc (fun t ↦ q t * (s * t * q t)) D p⟫_ℂ).re ∧
      ⟪cfc q D d, D (cfc q D d)⟫_ℂ = ⟪d, cfc (fun t ↦ t * q t ^ 2) D d⟫_ℂ := by
  let ψ (t : ℝ) : ℝ := s * t * q t
  have hψ_cont : Continuous ψ := (continuous_const.mul continuous_id).mul hq_cont
  have hX_mem : (cfc ψ D, cfc (fun t ↦ s * q t) D d) ∈ godementB μ := by
    have h := mem_godementB_cfc_mul μ hDd hD_sa (ψ := fun t ↦ s * q t)
      (continuous_const.mul hq_cont).continuousOn
    rwa [show cfc (fun t ↦ t * (s * q t)) D = cfc ψ D from
      cfc_congr fun t _ ↦ by dsimp only [ψ]; ring] at h
  have hv_eq : cfc (fun t ↦ s * q t) D d = s • cfc q D d := by
    rw [cfc_const_mul s q D hq_cont.continuousOn]; rfl
  have hv_inv : invConj μ (cfc q D d) = cfc q D d := by
    have h := invConj_eq_self_of_mem_godementB μ hX_mem IsSelfAdjoint.cfc
    rw [hv_eq] at h
    rcases hs with rfl | rfl
    · simpa using h
    · have h1 := h
      rw [← IsScalarTower.algebraMap_smul ℂ (-1 : ℝ) (cfc q D d), Complex.coe_algebraMap,
        Complex.ofReal_neg, Complex.ofReal_one, invConj_smul, map_neg, map_one, neg_one_smul,
        neg_one_smul] at h1
      exact neg_inj.mp h1
  have hPv : P (cfc q D d) = s • invConj μ (cfc ψ D p) := by
    have h := apply_eq_invConj_adjoint_of_mem_godementB μ hPp hX_mem
    rw [show (cfc ψ D).adjoint = cfc ψ D from (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc ψ D)).star_eq,
      hp_inv, hv_eq] at h
    rcases hs with rfl | rfl
    · simpa using h
    · have h1 := h
      rw [← IsScalarTower.algebraMap_smul ℂ (-1 : ℝ) (cfc q D d), Complex.coe_algebraMap,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, map_neg] at h1
      rw [← IsScalarTower.algebraMap_smul ℂ (-1 : ℝ) (invConj μ (cfc ψ D p)),
        Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
      exact neg_eq_iff_eq_neg.mp h1
  have hmul_P : cfc q D * cfc ψ D = cfc (fun t ↦ q t * ψ t) D :=
    (cfc_mul (R := ℝ) q ψ D hq_cont.continuousOn hψ_cont.continuousOn).symm
  have hreP : (⟪cfc q D d, P (cfc q D d)⟫_ℂ).re = s * (⟪d, cfc (fun t ↦ q t * ψ t) D p⟫_ℂ).re := by
    rw [hPv, ← IsScalarTower.algebraMap_smul ℂ s (invConj μ (cfc ψ D p)), inner_smul_right,
      Complex.coe_algebraMap, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    congr 1; nth_rw 1 [← hv_inv]; rw [inner_invConj]
    calc (⟪cfc ψ D p, cfc q D d⟫_ℂ).re
        = (⟪(cfc q D).adjoint (cfc ψ D p), d⟫_ℂ).re := by
            rw [← ContinuousLinearMap.adjoint_inner_left]
      _ = (⟪cfc (fun t ↦ q t * ψ t) D p, d⟫_ℂ).re := by
          rw [show (cfc q D).adjoint = cfc q D from
            (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc q D)).star_eq]
          change (⟪(cfc q D * cfc ψ D) p, d⟫_ℂ).re = _; rw [hmul_P]
      _ = (⟪d, cfc (fun t ↦ q t * ψ t) D p⟫_ℂ).re := by
          rw [← inner_conj_symm]; exact Complex.conj_re _
  have hm1 : D * cfc q D = cfc (fun t ↦ t * q t) D := by
    conv_lhs => lhs; rw [← cfc_id ℝ D hD_sa]
    exact (cfc_mul (R := ℝ) id q D continuousOn_id hq_cont.continuousOn).symm
  have hm2 : cfc q D * cfc (fun t ↦ t * q t) D = cfc (fun t ↦ t * q t ^ 2) D := by
    rw [← cfc_mul (R := ℝ) q (fun t ↦ t * q t) D hq_cont.continuousOn
      (continuous_id.mul hq_cont).continuousOn]
    exact cfc_congr fun t _ ↦ by ring
  have hD_eq : ⟪cfc q D d, D (cfc q D d)⟫_ℂ = ⟪d, cfc (fun t ↦ t * q t ^ 2) D d⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      show (cfc q D).adjoint = cfc q D from (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc q D)).star_eq]
    change ⟪d, (cfc q D * (D * cfc q D)) d⟫_ℂ = _; rw [hm1, hm2]
  exact ⟨hreP, hD_eq⟩

private lemma powers_stormer_upper [μ.IsInvInvariant]
    {q₁ q₂ : C_c(G, ℂ)} (w₁ : GodementWitness μ q₁) (w₂ : GodementWitness μ q₂)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (⟪w₁.approx_vec δ - w₂.approx_vec δ,
      cfc (fun t : ℝ ↦ t * |t| / (t ^ 2 + ε)) (w₁.approx_op δ - w₂.approx_op δ)
        (w₁.approx_vec δ + w₂.approx_vec δ)⟫_ℂ).re ≤
      ‖coeff μ (conjLp w₁.vec) (conjLp w₁.vec) - coeff μ (conjLp w₂.vec) (conjLp w₂.vec)‖ +
        ((‖w₁.approx_vec δ‖ + ‖w₁.vec‖) * ‖w₁.approx_vec δ - w₁.vec‖ +
          (‖w₂.approx_vec δ‖ + ‖w₂.vec‖) * ‖w₂.approx_vec δ - w₂.vec‖) := by
  let D := w₁.approx_op δ - w₂.approx_op δ; let d := w₁.approx_vec δ - w₂.approx_vec δ
  let p := w₁.approx_vec δ + w₂.approx_vec δ; let Vε := cfc (fun t : ℝ ↦ t * |t| / (t ^ 2 + ε)) D
  have hDd : (D, d) ∈ godementB μ := mem_godementB_sub μ (w₁.approx_mem δ hδ) (w₂.approx_mem δ hδ)
  have hD_sa : IsSelfAdjoint D := isSelfAdjoint_iff.mpr
    ((map_sub ContinuousLinearMap.adjoint (w₁.approx_op δ) (w₂.approx_op δ)).trans
      (congrArg₂ (· - ·) (w₁.approx_sa δ hδ).star_eq (w₂.approx_sa δ hδ).star_eq))
  have hV_norm : ‖Vε‖ ≤ 1 := norm_cfc_le zero_le_one fun t _ ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + ε),
      div_le_one (by positivity), abs_mul, abs_abs, ← sq, sq_abs]; linarith
  have hV_sa : IsSelfAdjoint Vε := IsSelfAdjoint.cfc
  have hV_mem : Vε ∈ closure (Set.range (leftConvOp μ)) := by
    let χ (t : ℝ) : ℝ := |t| / (t ^ 2 + ε)
    have hχ_cont : Continuous χ := continuous_abs.div ((continuous_pow 2).add continuous_const)
      fun t ↦ by positivity
    have hmem := mem_godementB_cfc_mul μ hDd hD_sa hχ_cont.continuousOn
    rw [show cfc (fun t ↦ t * χ t) D = Vε from cfc_congr fun t _ ↦ by dsimp only [χ]; ring] at hmem
    exact mem_closure_leftConvOp_of_mem_godementB μ hmem
  let a₁ := w₁.approx_vec δ; let a₂ := w₂.approx_vec δ
  have hexp : ⟪d, Vε p⟫_ℂ = ⟪a₁, Vε a₁⟫_ℂ - ⟪a₂, Vε a₂⟫_ℂ +
      (⟪a₁, Vε a₂⟫_ℂ - ⟪a₂, Vε a₁⟫_ℂ) := by
    dsimp only [d, p, a₁, a₂]; simp only [map_add, inner_add_right, inner_sub_left]; ring
  have him_cross : (⟪a₁, Vε a₂⟫_ℂ - ⟪a₂, Vε a₁⟫_ℂ).re = 0 := by
    have hflip : ⟪a₂, Vε a₁⟫_ℂ = starRingEnd ℂ ⟪a₁, Vε a₂⟫_ℂ := by
      rw [inner_conj_symm (Vε a₂) a₁, ← ContinuousLinearMap.adjoint_inner_right,
        show Vε.adjoint = Vε from hV_sa.star_eq]
    rw [hflip, Complex.sub_re, Complex.conj_re, sub_self]
  have hdiff_i (x y : Lp ℂ 2 μ) : ‖⟪x, Vε x⟫_ℂ - ⟪y, Vε y⟫_ℂ‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
    rw [show ⟪x, Vε x⟫_ℂ - ⟪y, Vε y⟫_ℂ = ⟪x - y, Vε x⟫_ℂ + ⟪y, Vε (x - y)⟫_ℂ from by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring]
    have hV_op (z : Lp ℂ 2 μ) : ‖Vε z‖ ≤ ‖z‖ :=
      (Vε.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hV_norm)
    calc ‖⟪x - y, Vε x⟫_ℂ + ⟪y, Vε (x - y)⟫_ℂ‖
        ≤ ‖⟪x - y, Vε x⟫_ℂ‖ + ‖⟪y, Vε (x - y)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ * ‖x‖ + ‖y‖ * ‖x - y‖ := add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hV_op x) (norm_nonneg _)))
          ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hV_op (x - y)) (norm_nonneg _)))
      _ = (‖x‖ + ‖y‖) * ‖x - y‖ := by ring
  have hmain : ‖⟪w₁.vec, Vε w₁.vec⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ‖ ≤
      ‖coeff μ (conjLp w₁.vec) (conjLp w₁.vec) - coeff μ (conjLp w₂.vec) (conjLp w₂.vec)‖ := by
    have h1 : ⟪conjLp w₁.vec, conjOp μ Vε (conjLp w₁.vec)⟫_ℂ = ⟪Vε w₁.vec, w₁.vec⟫_ℂ := by
      rw [conjOp_apply, inner_conjLp, conjLp_conjLp]
    have h2 : ⟪conjLp w₂.vec, conjOp μ Vε (conjLp w₂.vec)⟫_ℂ = ⟪Vε w₂.vec, w₂.vec⟫_ℂ := by
      rw [conjOp_apply, inner_conjLp, conjLp_conjLp]
    rw [show ‖⟪w₁.vec, Vε w₁.vec⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ‖ =
        ‖⟪conjLp w₁.vec, conjOp μ Vε (conjLp w₁.vec)⟫_ℂ -
          ⟪conjLp w₂.vec, conjOp μ Vε (conjLp w₂.vec)⟫_ℂ‖ from by
        rw [h1, h2, ← inner_conj_symm w₁.vec, ← inner_conj_symm w₂.vec, ← map_sub,
          RCLike.norm_conj]]
    refine (norm_inner_sub_inner_le_of_mem_closure μ (conjOp_mem_closure_leftConvOp μ hV_mem)
      (conjLp w₁.vec) (conjLp w₂.vec)).trans ?_
    rw [norm_conjOp]; exact mul_le_of_le_one_left (norm_nonneg _) hV_norm
  have htri : ‖⟪a₁, Vε a₁⟫_ℂ - ⟪a₂, Vε a₂⟫_ℂ‖ ≤
      ‖⟪w₁.vec, Vε w₁.vec⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ‖ +
      ((‖a₁‖ + ‖w₁.vec‖) * ‖a₁ - w₁.vec‖ + (‖a₂‖ + ‖w₂.vec‖) * ‖a₂ - w₂.vec‖) := by
    calc ‖⟪a₁, Vε a₁⟫_ℂ - ⟪a₂, Vε a₂⟫_ℂ‖
        = ‖(⟪a₁, Vε a₁⟫_ℂ - ⟪w₁.vec, Vε w₁.vec⟫_ℂ) +
            (⟪w₁.vec, Vε w₁.vec⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ) -
            (⟪a₂, Vε a₂⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ)‖ := by ring_nf
      _ ≤ ‖⟪a₁, Vε a₁⟫_ℂ - ⟪w₁.vec, Vε w₁.vec⟫_ℂ‖ +
            ‖⟪w₁.vec, Vε w₁.vec⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ‖ +
            ‖⟪a₂, Vε a₂⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ‖ := by
              calc _ ≤ ‖(⟪a₁, Vε a₁⟫_ℂ - ⟪w₁.vec, Vε w₁.vec⟫_ℂ) +
                      (⟪w₁.vec, Vε w₁.vec⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ)‖ +
                    ‖⟪a₂, Vε a₂⟫_ℂ - ⟪w₂.vec, Vε w₂.vec⟫_ℂ‖ := norm_sub_le _ _
                _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith [hdiff_i a₁ w₁.vec, hdiff_i a₂ w₂.vec]
  calc (⟪d, Vε p⟫_ℂ).re
      = (⟪a₁, Vε a₁⟫_ℂ - ⟪a₂, Vε a₂⟫_ℂ).re := by rw [hexp, Complex.add_re, him_cross, add_zero]
    _ ≤ ‖⟪a₁, Vε a₁⟫_ℂ - ⟪a₂, Vε a₂⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ _ := by linarith

private theorem powers_stormer_step [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {q₁ q₂ : C_c(G, ℂ)} (w₁ : GodementWitness μ q₁) (w₂ : GodementWitness μ q₂)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (⟪w₁.approx_vec δ - w₂.approx_vec δ,
      cfc (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + ε)) (w₁.approx_op δ - w₂.approx_op δ)
        (w₁.approx_vec δ - w₂.approx_vec δ)⟫_ℂ).re ≤
      ‖coeff μ (conjLp w₁.vec) (conjLp w₁.vec) - coeff μ (conjLp w₂.vec) (conjLp w₂.vec)‖ +
        ((‖w₁.approx_vec δ‖ + ‖w₁.vec‖) * ‖w₁.approx_vec δ - w₁.vec‖ +
          (‖w₂.approx_vec δ‖ + ‖w₂.vec‖) * ‖w₂.approx_vec δ - w₂.vec‖) := by
  let D := w₁.approx_op δ - w₂.approx_op δ; let P := w₁.approx_op δ + w₂.approx_op δ
  let d := w₁.approx_vec δ - w₂.approx_vec δ; let p := w₁.approx_vec δ + w₂.approx_vec δ
  have hDd : (D, d) ∈ godementB μ := mem_godementB_sub μ (w₁.approx_mem δ hδ) (w₂.approx_mem δ hδ)
  have hPp : (P, p) ∈ godementB μ := mem_godementB_add μ (w₁.approx_mem δ hδ) (w₂.approx_mem δ hδ)
  have hD_sa : IsSelfAdjoint D := isSelfAdjoint_iff.mpr
    ((map_sub ContinuousLinearMap.adjoint (w₁.approx_op δ) (w₂.approx_op δ)).trans
      (congrArg₂ (· - ·) (w₁.approx_sa δ hδ).star_eq (w₂.approx_sa δ hδ).star_eq))
  have hp_inv : invConj μ p = p := by
    dsimp only [p]; rw [invConj_add, w₁.approx_invConj δ hδ, w₂.approx_invConj δ hδ]
  have hD_le_P : D ≤ P := by
    rw [ContinuousLinearMap.le_def]
    have : P - D = (2 : ℝ) • w₂.approx_op δ := by dsimp only [P, D]; module
    rw [this]; exact isPositive_smul_of_nonneg (by norm_num) (w₂.approx_nonneg δ hδ)
  have hnegD_le_P : -D ≤ P := by
    rw [ContinuousLinearMap.le_def, sub_neg_eq_add]
    have : P + D = (2 : ℝ) • w₁.approx_op δ := by dsimp only [P, D]; module
    rw [this]; exact isPositive_smul_of_nonneg (by norm_num) (w₁.approx_nonneg δ hδ)
  let qp (t : ℝ) : ℝ := Real.sqrt (max t 0) / Real.sqrt (t ^ 2 + ε)
  let qm (t : ℝ) : ℝ := Real.sqrt (max (-t) 0) / Real.sqrt (t ^ 2 + ε)
  have hden_cont : Continuous (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε)) :=
    Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)
  have hqp_cont : Continuous qp := (Real.continuous_sqrt.comp
    (continuous_id.max continuous_const)).div hden_cont fun t ↦ by positivity
  have hqm_cont : Continuous qm := (Real.continuous_sqrt.comp
    (continuous_neg.max continuous_const)).div hden_cont fun t ↦ by positivity
  obtain ⟨hre_p, hDp⟩ := powers_stormer_inner_re μ hDd hPp hD_sa hp_inv hqp_cont (Or.inl rfl)
  obtain ⟨hre_m, hDm⟩ := powers_stormer_inner_re μ hDd hPp hD_sa hp_inv hqm_cont (Or.inr rfl)
  let vp := cfc qp D d; let vm := cfc qm D d
  have hpos_p : (⟪vp, D vp⟫_ℂ).re ≤ (⟪vp, P vp⟫_ℂ).re := by
    have h : 0 ≤ (⟪vp, (P - D) vp⟫_ℂ).re :=
      (ContinuousLinearMap.le_def.mp hD_le_P).re_inner_nonneg_right vp
    have hsub : (⟪vp, (P - D) vp⟫_ℂ).re = (⟪vp, P vp⟫_ℂ).re - (⟪vp, D vp⟫_ℂ).re := by
      simp [sub_apply, inner_sub_right]
    linarith
  have hpos_m : -(⟪vm, D vm⟫_ℂ).re ≤ (⟪vm, P vm⟫_ℂ).re := by
    have h : 0 ≤ (⟪vm, (P - -D) vm⟫_ℂ).re :=
      (ContinuousLinearMap.le_def.mp hnegD_le_P).re_inner_nonneg_right vm
    have hadd : (⟪vm, (P - -D) vm⟫_ℂ).re = (⟪vm, P vm⟫_ℂ).re + (⟪vm, D vm⟫_ℂ).re := by
      simp [sub_neg_eq_add, add_apply, inner_add_right]
    linarith
  have hV_eq : (⟪vp, P vp⟫_ℂ).re + (⟪vm, P vm⟫_ℂ).re =
      (⟪d, cfc (fun t : ℝ ↦ t * |t| / (t ^ 2 + ε)) D p⟫_ℂ).re := by
    rw [hre_p, hre_m, one_mul, neg_one_mul, ← sub_eq_add_neg, ← Complex.sub_re, ← inner_sub_right]
    have hsub : cfc (fun t ↦ qp t * (1 * t * qp t)) D - cfc (fun t ↦ qm t * (-1 * t * qm t)) D =
        cfc (fun t : ℝ ↦ t * |t| / (t ^ 2 + ε)) D := by
      rw [← cfc_sub (R := ℝ) (fun t ↦ qp t * (1 * t * qp t)) (fun t ↦ qm t * (-1 * t * qm t)) D
        (hqp_cont.mul ((continuous_const.mul continuous_id).mul hqp_cont)).continuousOn
        (hqm_cont.mul ((continuous_const.mul continuous_id).mul hqm_cont)).continuousOn]
      refine cfc_congr fun t _ ↦ ?_; dsimp only [qp, qm]
      have hsq_p := Real.sq_sqrt (le_max_right t 0)
      have hsq_m := Real.sq_sqrt (le_max_right (-t) 0)
      have hsq_d := Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ε)
      have h1 : (Real.sqrt (max t 0) / Real.sqrt (t ^ 2 + ε)) *
          (1 * t * (Real.sqrt (max t 0) / Real.sqrt (t ^ 2 + ε))) -
          (Real.sqrt (max (-t) 0) / Real.sqrt (t ^ 2 + ε)) *
          (-1 * t * (Real.sqrt (max (-t) 0) / Real.sqrt (t ^ 2 + ε))) =
          (t * max t 0 + t * max (-t) 0) / (t ^ 2 + ε) := by
        rw [show (Real.sqrt (max t 0) / Real.sqrt (t ^ 2 + ε)) *
            (1 * t * (Real.sqrt (max t 0) / Real.sqrt (t ^ 2 + ε))) =
            t * (Real.sqrt (max t 0) ^ 2) / (Real.sqrt (t ^ 2 + ε) ^ 2) from by ring,
          show (Real.sqrt (max (-t) 0) / Real.sqrt (t ^ 2 + ε)) *
            (-1 * t * (Real.sqrt (max (-t) 0) / Real.sqrt (t ^ 2 + ε))) =
            -(t * (Real.sqrt (max (-t) 0) ^ 2) / (Real.sqrt (t ^ 2 + ε) ^ 2)) from by ring,
          hsq_p, hsq_m, hsq_d]; ring
      rw [h1]; by_cases ht : 0 ≤ t
      · rw [max_eq_left ht, max_eq_right (by linarith), abs_of_nonneg ht]; ring
      · push Not at ht; rw [max_eq_right ht.le, max_eq_left (by linarith), abs_of_neg ht]; ring
    have hsub_p := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T p) hsub
    rw [sub_apply] at hsub_p; rw [hsub_p]
  have heq_low : (⟪d, cfc (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + ε)) D d⟫_ℂ).re =
      (⟪vp, D vp⟫_ℂ).re - (⟪vm, D vm⟫_ℂ).re := by
    rw [hDp, hDm, ← Complex.sub_re, ← inner_sub_right]
    have hsub : cfc (fun t ↦ t * qp t ^ 2) D - cfc (fun t ↦ t * qm t ^ 2) D =
        cfc (fun t ↦ t ^ 2 / (t ^ 2 + ε)) D := by
      rw [← cfc_sub (R := ℝ) (fun t ↦ t * qp t ^ 2) (fun t ↦ t * qm t ^ 2) D
        (continuous_id.mul (hqp_cont.pow 2)).continuousOn
        (continuous_id.mul (hqm_cont.pow 2)).continuousOn]
      refine cfc_congr fun t _ ↦ ?_; dsimp only [qp, qm]
      rw [div_pow, div_pow, Real.sq_sqrt (le_max_right t 0),
        Real.sq_sqrt (le_max_right (-t) 0), Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ε)]
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht, max_eq_right (by linarith)]; ring
      · push Not at ht; rw [max_eq_right ht.le, max_eq_left (by linarith)]; ring
    have hsub_d := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T d) hsub
    rw [sub_apply] at hsub_d; rw [hsub_d]
  have hlow : (⟪d, cfc (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + ε)) D d⟫_ℂ).re ≤
      (⟪d, cfc (fun t : ℝ ↦ t * |t| / (t ^ 2 + ε)) D p⟫_ℂ).re := by linarith
  exact hlow.trans (powers_stormer_upper μ w₁ w₂ hδ hε)

private theorem norm_sub_sq_le_of_godementWitness [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    {q₁ q₂ : C_c(G, ℂ)} (w₁ : GodementWitness μ q₁) (w₂ : GodementWitness μ q₂) :
    ‖w₁.vec - w₂.vec‖ ^ 2 ≤
      ‖coeff μ (conjLp w₁.vec) (conjLp w₁.vec) - coeff μ (conjLp w₂.vec) (conjLp w₂.vec)‖ := by
  let u₁ := coeff μ (conjLp w₁.vec) (conjLp w₁.vec)
  let u₂ := coeff μ (conjLp w₂.vec) (conjLp w₂.vec)
  have hδ_bd : ∀ δ : ℝ, 0 < δ → ‖w₁.approx_vec δ - w₂.approx_vec δ‖ ^ 2 ≤
      ‖u₁ - u₂‖ + ((‖w₁.approx_vec δ‖ + ‖w₁.vec‖) * ‖w₁.approx_vec δ - w₁.vec‖ +
        (‖w₂.approx_vec δ‖ + ‖w₂.vec‖) * ‖w₂.approx_vec δ - w₂.vec‖) := by
    intro δ hδ
    let D := w₁.approx_op δ - w₂.approx_op δ; let d := w₁.approx_vec δ - w₂.approx_vec δ
    have hDd : (D, d) ∈ godementB μ := mem_godementB_sub μ (w₁.approx_mem δ hδ) (w₂.approx_mem δ hδ)
    have hD_sa : IsSelfAdjoint D := isSelfAdjoint_iff.mpr
      ((map_sub ContinuousLinearMap.adjoint (w₁.approx_op δ) (w₂.approx_op δ)).trans
        (congrArg₂ (· - ·) (w₁.approx_sa δ hδ).star_eq (w₂.approx_sa δ hδ).star_eq))
    have hd_cl : d ∈ (LinearMap.range D.toLinearMap).topologicalClosure :=
      mem_closure_range_of_mem_godementB μ hDd hD_sa
    have htend_ε : Tendsto (fun ε : ℝ ↦ (⟪d, cfc (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + ε)) D d⟫_ℂ).re)
        (𝓝[>] 0) (𝓝 (‖d‖ ^ 2)) := by
      have hcont_f : ∀ ε : ℝ, 0 < ε →
          ContinuousOn (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + ε)) (spectrum ℝ D) := fun ε hε ↦
        (continuous_iff_continuousAt.mpr fun t ↦ ((continuous_pow 2).continuousAt).div
          (((continuous_pow 2).continuousAt).add continuousAt_const)
          (ne_of_gt (by positivity : 0 < t ^ 2 + ε))).continuousOn
      have hvec := tendsto_cfc_of_closure_range hD_sa hd_cl (fun ε t ↦ t ^ 2 / (t ^ 2 + ε)) hcont_f
        (fun ε hε t _ ↦ by
          rw [Real.norm_eq_abs, abs_le]; have hd0 : 0 < t ^ 2 + ε := by positivity
          constructor <;> linarith [(div_le_one hd0).mpr (by linarith : t ^ 2 ≤ t ^ 2 + ε),
            div_nonneg (sq_nonneg t) hd0.le])
        ⟨fun ε ↦ Real.sqrt ε / 2, fun _ _ ↦ div_nonneg (Real.sqrt_nonneg _) (by norm_num),
          by simpa using
            ((Real.continuous_sqrt.tendsto 0).div_const 2).mono_left nhdsWithin_le_nhds,
          fun ε hε t _ ↦ by
            rw [Real.norm_eq_abs]; have hd0 : 0 < t ^ 2 + ε := by positivity
            have hsub : t * (t ^ 2 / (t ^ 2 + ε) - 1) = -ε * t / (t ^ 2 + ε) := by
              field_simp [hd0.ne']; ring
            rw [hsub, abs_div, abs_of_pos hd0, div_le_iff₀ hd0, abs_mul, abs_neg, abs_of_pos hε]
            have ham : 2 * (|t| * Real.sqrt ε) ≤ t ^ 2 + ε := by
              nlinarith [sq_nonneg (|t| - Real.sqrt ε), sq_abs t, Real.sq_sqrt hε.le]
            have hsq : ε * |t| = (Real.sqrt ε / 2) * (2 * (|t| * Real.sqrt ε)) := by
              conv_lhs => lhs; rw [← Real.sq_sqrt hε.le]
              ring
            exact hsq.le.trans (mul_le_mul_of_nonneg_left ham
              (div_nonneg (Real.sqrt_nonneg _) (by norm_num)))⟩
      have h1 := (Complex.continuous_re.comp
        ((continuous_const (y := d)).inner continuous_id)).continuousAt.tendsto.comp hvec
      have hdd : (Complex.re ∘ fun t : Lp ℂ 2 μ ↦ ⟪d, id t⟫_ℂ) d = ‖d‖ ^ 2 := by
        rw [Function.comp_apply, id_eq, inner_self_eq_norm_sq_to_K]; norm_cast
      rwa [hdd] at h1
    exact le_of_tendsto htend_ε (eventually_nhdsWithin_of_forall fun ε hε ↦ by
      change (⟪d, cfc (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + ε)) D d⟫_ℂ).re ≤ _
      exact powers_stormer_step μ w₁ w₂ hδ hε)
  have htend_L : Tendsto (fun δ : ℝ ↦ ‖w₁.approx_vec δ - w₂.approx_vec δ‖ ^ 2) (𝓝[>] 0)
      (𝓝 (‖w₁.vec - w₂.vec‖ ^ 2)) :=
    (continuous_norm.pow 2).continuousAt.tendsto.comp (w₁.approx_tendsto.sub w₂.approx_tendsto)
  have htend_R : Tendsto (fun δ : ℝ ↦ ‖u₁ - u₂‖ +
      ((‖w₁.approx_vec δ‖ + ‖w₁.vec‖) * ‖w₁.approx_vec δ - w₁.vec‖ +
        (‖w₂.approx_vec δ‖ + ‖w₂.vec‖) * ‖w₂.approx_vec δ - w₂.vec‖)) (𝓝[>] 0) (𝓝 ‖u₁ - u₂‖) := by
    have ht1 := (w₁.approx_tendsto.norm.add (tendsto_const_nhds (x := ‖w₁.vec‖))).mul
      (w₁.approx_tendsto.sub (tendsto_const_nhds (x := w₁.vec))).norm
    have ht2 := (w₂.approx_tendsto.norm.add (tendsto_const_nhds (x := ‖w₂.vec‖))).mul
      (w₂.approx_tendsto.sub (tendsto_const_nhds (x := w₂.vec))).norm
    simpa using (tendsto_const_nhds (x := ‖u₁ - u₂‖)).add (ht1.add ht2)
  exact le_of_tendsto_of_tendsto htend_L htend_R (eventually_nhdsWithin_of_forall hδ_bd)

omit [T2Space G] in
private theorem coeff_conjLp_godementWitness [μ.IsInvInvariant]
    {ι : Type*} (t : Finset ι) (f : ι → C_c(G, ℂ))
    (w : GodementWitness μ (∑ i ∈ t, ccCoeffSelf μ (f i))) :
    coeff μ (conjLp w.vec) (conjLp w.vec) =
      ∑ i ∈ t, coeff μ (ccToLp μ (f i)) (ccToLp μ (f i)) := by
  classical
  ext g
  have heval : (∑ i ∈ t, coeff μ (ccToLp μ (f i)) (ccToLp μ (f i))).toC0 g =
      ∑ i ∈ t, (coeff μ (ccToLp μ (f i)) (ccToLp μ (f i))).toC0 g := by
    simpa only [evalCLM_apply] using
      map_sum (evalCLM μ g) (fun i ↦ coeff μ (ccToLp μ (f i)) (ccToLp μ (f i))) t
  have hsum_cc : ∀ t' : Finset ι,
      (∑ i ∈ t', ccCoeffSelf μ (f i)) g = ∑ i ∈ t', ccCoeffSelf μ (f i) g := fun t' ↦ by
    induction t' using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, CompactlySupportedContinuousMap.coe_add,
        Pi.add_apply, ih]
  change (coeff μ (conjLp w.vec) (conjLp w.vec)).toC0 g =
    (∑ i ∈ t, coeff μ (ccToLp μ (f i)) (ccToLp μ (f i))).toC0 g
  rw [show (coeff μ (conjLp w.vec) (conjLp w.vec)).toC0 g =
    coeff μ (conjLp w.vec) (conjLp w.vec) g from rfl, w.coeff_eq g, heval, hsum_cc t]
  exact Finset.sum_congr rfl fun i _ ↦ ccCoeffSelf_apply μ (f i) g

/-- **Godement square-root and Powers–Størmer inequality for finite `C_c` sums**: for any two
finite families `(f₁ i)_{i ∈ s₁}` and `(f₂ j)_{j ∈ s₂}` in `C_c(G, ℂ)`, there exist `g₁, g₂` in
`Lp ℂ 2 μ` realizing `∑ i ∈ s₁, coeff μ (ccToLp μ (f₁ i)) (ccToLp μ (f₁ i))` and
`∑ j ∈ s₂, coeff μ (ccToLp μ (f₂ j)) (ccToLp μ (f₂ j))` with `‖g₁ - g₂‖ ^ 2 ≤ ‖u₁ - u₂‖`. -/
theorem exists_cc_sum_coeff_eq [μ.IsMulRightInvariant]
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (f₁ : ι₁ → C_c(G, ℂ))
    (s₂ : Finset ι₂) (f₂ : ι₂ → C_c(G, ℂ)) :
    ∃ g₁ g₂ : Lp ℂ 2 μ,
      coeff μ g₁ g₁ = ∑ i ∈ s₁, coeff μ (ccToLp μ (f₁ i)) (ccToLp μ (f₁ i)) ∧
      coeff μ g₂ g₂ = ∑ j ∈ s₂, coeff μ (ccToLp μ (f₂ j)) (ccToLp μ (f₂ j)) ∧
      ‖g₁ - g₂‖ ^ 2 ≤
        ‖(∑ i ∈ s₁, coeff μ (ccToLp μ (f₁ i)) (ccToLp μ (f₁ i))) -
          ∑ j ∈ s₂, coeff μ (ccToLp μ (f₂ j)) (ccToLp μ (f₂ j))‖ := by
  have : μ.IsInvInvariant := isInvInvariant_of_isMulRightInvariant μ
  obtain ⟨w₁⟩ := exists_godementWitness μ s₁ f₁
  obtain ⟨w₂⟩ := exists_godementWitness μ s₂ f₂
  have hu₁ := coeff_conjLp_godementWitness μ s₁ f₁ w₁
  have hu₂ := coeff_conjLp_godementWitness μ s₂ f₂ w₂
  refine ⟨conjLp w₁.vec, conjLp w₂.vec, hu₁, hu₂, ?_⟩
  rw [← conjLp_sub, norm_conjLp, ← hu₁, ← hu₂]
  exact norm_sub_sq_le_of_godementWitness μ w₁ w₂

/-! ### Section 5: Unimodular single-vector realization of `ℓ²`-series in `A(G)` -/

/-- **Unimodular single-vector realization theorem**: for any locally compact Hausdorff Borel group
`G` with regular unimodular Haar measure `μ` (`μ.IsMulRightInvariant`) and any `ℓ²`-sequence
`ξ : lp (fun _ : ℕ ↦ Lp ℂ 2 μ) 2`, there exists a single vector `η : Lp ℂ 2 μ` whose diagonal
coefficient realizes the pointwise sum:
`∀ g : G, coeff μ η η g = ∑' n : ℕ, coeff μ (ξ n) (ξ n) g`. -/
theorem exists_coeff_eq_tsum_of_isMulRightInvariant [μ.IsMulRightInvariant]
    (ξ : lp (fun _ : ℕ ↦ Lp ℂ 2 μ) 2) :
    ∃ η : Lp ℂ 2 μ, ∀ g : G,
      FourierAlgebra.coeff μ η η g = ∑' n : ℕ, FourierAlgebra.coeff μ (ξ n) (ξ n) g := by
  have : μ.IsInvInvariant := isInvInvariant_of_isMulRightInvariant μ
  have hsumm_lp : Summable (fun n : ℕ ↦ ‖ξ n‖ ^ 2) := by
    simpa using (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) ξ).summable
  have hsumm_coeff : Summable (fun n : ℕ ↦ coeff μ (ξ n) (ξ n)) :=
    Summable.of_norm_bounded hsumm_lp fun n ↦ by simpa [sq] using norm_coeff_le (ξ n) (ξ n)
  let u : FourierAlgebra G μ := ∑' n : ℕ, coeff μ (ξ n) (ξ n)
  have hu_eval (g : G) : u g = ∑' n : ℕ, coeff μ (ξ n) (ξ n) g := by
    simpa [evalCLM_apply, u] using
      (hsumm_coeff.hasSum.map (evalCLM μ g) (evalCLM μ g).continuous).tsum_eq.symm
  have htend_nat : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coeff μ (ξ n) (ξ n)) atTop (𝓝 u) :=
    hsumm_coeff.hasSum.tendsto_sum_nat
  have happrox : ∀ k : ℕ, ∃ (N : ℕ) (f : ℕ → C_c(G, ℂ)),
      ‖(∑ n ∈ Finset.range N, coeff μ (ccToLp μ (f n)) (ccToLp μ (f n))) - u‖ <
        (1 / 4 : ℝ) ^ k := by
    intro k
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_nat ((1 / 4 : ℝ) ^ k / 2) (by positivity)
    have hN_bd : ‖(∑ n ∈ Finset.range N, coeff μ (ξ n) (ξ n)) - u‖ < (1 / 4 : ℝ) ^ k / 2 := by
      simpa [dist_eq_norm] using hN N le_rfl
    have hcc (n : ℕ) : ∃ fn : C_c(G, ℂ),
        ‖coeff μ (ccToLp μ fn) (ccToLp μ fn) - coeff μ (ξ n) (ξ n)‖ <
          (1 / 4 : ℝ) ^ k / (2 * ((N : ℝ) + 1)) := by
      have hc := (continuous_coeff (μ := μ)).continuousAt (x := (ξ n, ξ n))
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨r, hr_pos, hr⟩ := hc ((1 / 4 : ℝ) ^ k / (2 * ((N : ℝ) + 1))) (by positivity)
      obtain ⟨fn, hfn⟩ := exists_cc_norm_sub_lt (μ := μ) (ξ n) hr_pos; refine ⟨fn, ?_⟩
      have hdist : dist (ccToLp μ fn, ccToLp μ fn) (ξ n, ξ n) < r := by
        rw [Prod.dist_eq, max_lt_iff, dist_comm, dist_eq_norm]; exact ⟨hfn, hfn⟩
      simpa [dist_eq_norm] using hr hdist
    choose f hf using hcc; refine ⟨N, f, ?_⟩
    by_cases hN0 : N = 0
    · subst hN0; simpa using hN_bd.trans (half_lt_self (by positivity))
    have hsum_diff : ‖(∑ n ∈ Finset.range N, coeff μ (ccToLp μ (f n)) (ccToLp μ (f n))) -
        ∑ n ∈ Finset.range N, coeff μ (ξ n) (ξ n)‖ < (1 / 4 : ℝ) ^ k / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ n ∈ Finset.range N,
              (coeff μ (ccToLp μ (f n)) (ccToLp μ (f n)) - coeff μ (ξ n) (ξ n))‖
          ≤ ∑ n ∈ Finset.range N,
              ‖coeff μ (ccToLp μ (f n)) (ccToLp μ (f n)) - coeff μ (ξ n) (ξ n)‖ :=
            norm_sum_le _ _
        _ < ∑ _n ∈ Finset.range N, (1 / 4 : ℝ) ^ k / (2 * ((N : ℝ) + 1)) :=
            Finset.sum_lt_sum (fun n _ ↦ (hf n).le)
              ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0), hf 0⟩
        _ = ((N : ℝ) / ((N : ℝ) + 1)) * ((1 / 4 : ℝ) ^ k / 2) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
        _ ≤ 1 * ((1 / 4 : ℝ) ^ k / 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
              (by positivity)
        _ = (1 / 4 : ℝ) ^ k / 2 := one_mul _
    calc ‖(∑ n ∈ Finset.range N, coeff μ (ccToLp μ (f n)) (ccToLp μ (f n))) - u‖
        ≤ ‖(∑ n ∈ Finset.range N, coeff μ (ccToLp μ (f n)) (ccToLp μ (f n))) -
              ∑ n ∈ Finset.range N, coeff μ (ξ n) (ξ n)‖ +
            ‖(∑ n ∈ Finset.range N, coeff μ (ξ n) (ξ n)) - u‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < (1 / 4 : ℝ) ^ k := by linarith
  let Nseq (k : ℕ) : ℕ := (happrox k).choose
  let fseq (k : ℕ) : ℕ → C_c(G, ℂ) := (happrox k).choose_spec.choose
  have hfseq (k : ℕ) :
      ‖(∑ n ∈ Finset.range (Nseq k), coeff μ (ccToLp μ (fseq k n)) (ccToLp μ (fseq k n))) - u‖ <
        (1 / 4 : ℝ) ^ k := (happrox k).choose_spec.choose_spec
  let wseq (k : ℕ) : GodementWitness μ (∑ n ∈ Finset.range (Nseq k), ccCoeffSelf μ (fseq k n)) :=
    Classical.choice (exists_godementWitness μ (Finset.range (Nseq k)) (fseq k))
  let gseq (k : ℕ) : Lp ℂ 2 μ := conjLp (wseq k).vec
  have hgseq_coeff (k : ℕ) : coeff μ (gseq k) (gseq k) =
      ∑ n ∈ Finset.range (Nseq k), coeff μ (ccToLp μ (fseq k n)) (ccToLp μ (fseq k n)) :=
    coeff_conjLp_godementWitness μ (Finset.range (Nseq k)) (fseq k) (wseq k)
  have hcauchy_g : CauchySeq gseq := by
    refine cauchySeq_of_le_geometric (1 / 2) (Real.sqrt 2) (by norm_num) fun k ↦ ?_
    rw [dist_eq_norm]
    have hsq : ‖gseq k - gseq (k + 1)‖ ^ 2 ≤
        ‖coeff μ (gseq k) (gseq k) - coeff μ (gseq (k + 1)) (gseq (k + 1))‖ := by
      dsimp only [gseq]; rw [← conjLp_sub, norm_conjLp]
      exact norm_sub_sq_le_of_godementWitness μ (wseq k) (wseq (k + 1))
    have hu_diff : ‖coeff μ (gseq k) (gseq k) - coeff μ (gseq (k + 1)) (gseq (k + 1))‖ ≤
        2 * (1 / 4 : ℝ) ^ k := by
      rw [hgseq_coeff k, hgseq_coeff (k + 1)]
      have hpow : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ k := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) k]
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (∑ n ∈ Finset.range (Nseq k), coeff μ (ccToLp μ (fseq k n)) (ccToLp μ (fseq k n))) u
        (∑ n ∈ Finset.range (Nseq (k + 1)),
          coeff μ (ccToLp μ (fseq (k + 1) n)) (ccToLp μ (fseq (k + 1) n)))
      rw [norm_sub_rev u] at htri; linarith [hfseq k, hfseq (k + 1)]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans (hu_diff.trans_eq ?_))
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  obtain ⟨η, hη_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_g
  have hcoeff_lim : Tendsto (fun k : ℕ ↦ coeff μ (gseq k) (gseq k)) atTop (𝓝 (coeff μ η η)) :=
    ((continuous_coeff (μ := μ)).continuousAt (x := (η, η))).tendsto.comp
      (hη_lim.prodMk_nhds hη_lim)
  have hu_lim : Tendsto (fun k : ℕ ↦ coeff μ (gseq k) (gseq k)) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
    refine ⟨K, fun k hk ↦ ?_⟩; rw [dist_eq_norm, hgseq_coeff k]
    exact (hfseq k).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt hK)
  exact ⟨η, fun g ↦ by rw [tendsto_nhds_unique hcoeff_lim hu_lim, hu_eval g]⟩
end PowersStormer

/-! ### Section 6: Non-vacuity witness -/
private example :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular) (_ : μ.IsMulRightInvariant),
      Nonempty G :=
  ⟨Multiplicative ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Measure.haar, inferInstance, inferInstance, inferInstance, ⟨1⟩⟩
end PaperLib.TopologicalGroup.FourierAlgebra
