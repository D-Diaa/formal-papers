/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothAutomorphicConv

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Cuspidal Gårding Extensions, $L^2$ Parseval Norms, and Pointwise Hecke Eigenvalues

Cuspidality (`parabolicConstantTerm = 0`) of extended Gårding convolutions `adelicExtendedConv`
across all of $H$, the $L^2(\mu_Q)$ Parseval norm identity $\int_Q \|F_{\Phi, x}\|^2 \,
\mathrm{d}\mu_Q = C \|\pi(\Phi) x\|^2$, $\iota$-compatibility when $\pi(\Phi) x \in W$, and
pointwise universal spherical Hecke eigenvalue identities across all of $H$.

## Main declarations

- `parabolicConstantTerm_adelicExtendedConv_eq_zero`,
  `integral_normSq_smoothAutomorphicConv`,
  `integral_normSq_adelicExtendedConv`,
  `adelicExtendedConv_eq_iota_of_mem`,
  `pointwise_sphericalHecke_adelicExtendedConv`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm

open BoundedContinuousFunction Complex Filter Function IsDedekindDomain Matrix
open MeasureTheory hiding RightCosetQuotient
open NumberField Set TopologicalSpace Topology ValuativeRel TauCeti
open scoped BigOperators ComplexConjugate ENNReal InnerProduct InnerProductSpace
open scoped MatrixGroups NNReal NumberField Pointwise RestrictedProduct WithZero

namespace PaperLib

open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothCuspidal

/-! ### 1. Cuspidality of Extended Convolutions on All of $H$ -/

section SmoothConv

private def tsupportMeasure {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (μG : Measure G) (Φ : G → ℂ) : Measure ↥(tsupport Φ) :=
  (μG.restrict (tsupport Φ)).comap Subtype.val

private lemma isFiniteMeasure_tsupportMeasure {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    {Φ : G → ℂ} (hΦ_supp : HasCompactSupport Φ) :
    IsFiniteMeasure (tsupportMeasure μG Φ) := by
  have hK_meas : MeasurableSet (tsupport Φ) := hΦ_supp.isClosed.measurableSet
  have hmeas_emb := MeasurableEmbedding.subtype_coe hK_meas
  refine ⟨by
    rw [tsupportMeasure, hmeas_emb.comap_apply,
      Measure.restrict_apply (hmeas_emb.measurableSet_image' .univ),
      Set.image_univ, Subtype.range_coe, Set.inter_self]
    exact hΦ_supp.measure_lt_top⟩

private lemma integral_eq_tsupportMeasure {G E : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μG : Measure G) {Φ : G → ℂ} (hΦ_supp : HasCompactSupport Φ) (f : G → E)
    (h0 : ∀ h ∉ tsupport Φ, f h = 0) :
    (∫ h : G, f h ∂μG) = ∫ y : ↥(tsupport Φ), f y.1 ∂(tsupportMeasure μG Φ) := by
  have hK_meas : MeasurableSet (tsupport Φ) := hΦ_supp.isClosed.measurableSet
  have hmeas_emb := MeasurableEmbedding.subtype_coe hK_meas
  have hmap : Measure.map Subtype.val (tsupportMeasure μG Φ) = μG.restrict (tsupport Φ) := by
    rw [tsupportMeasure, hmeas_emb.map_comap, Subtype.range_coe,
      Measure.restrict_restrict hK_meas, Set.inter_self]
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm, ← hmap, hmeas_emb.integral_map]

private lemma integrable_smul_of_hasCompactSupport {G E : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {Φ : G → ℂ} (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ)
    {f : G → E} (hf_cont : Continuous f) :
    Integrable (fun h ↦ Φ h • f h) μG :=
  (hΦ_cont.smul hf_cont).integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hΦ_supp isClosed_closure
      (closure_mono fun _ hh ↦ Function.mem_support.mpr fun h0 ↦ hh (by simp [h0])))

private lemma continuous_integral_of_dominated {Y X E : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Y → X → E} (hg_int : ∀ y, Integrable (g y) μ)
    {dom : X → ℝ} (hdom_int : Integrable dom μ) (hdom_nn : ∀ x, 0 ≤ dom x)
    {c : Y → Y → ℝ} (hc_cont : ∀ y₀, Tendsto (fun y ↦ c y y₀) (𝓝 y₀) (𝓝 0))
    (hc_nn : ∀ y y₀, 0 ≤ c y y₀)
    (hbound : ∀ y₀, ∃ r > 0, ∀ y, dist y y₀ < r → ∀ x, ‖g y x - g y₀ x‖ ≤ c y y₀ * dom x) :
    Continuous (fun y ↦ ∫ x, g y x ∂μ) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let K_den : ℝ := (∫ x, dom x ∂μ) + 1
  have hK_pos : 0 < K_den := by
    have hnn : 0 ≤ ∫ x, dom x ∂μ := integral_nonneg hdom_nn
    linarith
  obtain ⟨r₁, hr₁, hlt_c⟩ := Metric.tendsto_nhds_nhds.mp (hc_cont y₀) (ε / K_den)
    (div_pos hε hK_pos)
  obtain ⟨r₂, hr₂, hb_r⟩ := hbound y₀
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, ← integral_sub (hg_int y) (hg_int y₀)]
  have hc_lt : c y y₀ < ε / K_den := by
    have hd := hlt_c (hy.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hc_nn y y₀)] at hd
  calc ‖∫ x, (g y x - g y₀ x) ∂μ‖
      ≤ ∫ x, c y y₀ * dom x ∂μ :=
        norm_integral_le_of_norm_le (hdom_int.const_mul _)
          (Eventually.of_forall (hb_r y (hy.trans_le (min_le_right _ _))))
    _ = c y y₀ * (∫ x, dom x ∂μ) := integral_const_mul _ _
    _ ≤ c y y₀ * K_den := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (hc_nn y y₀)
    _ < (ε / K_den) * K_den := mul_lt_mul_of_pos_right hc_lt hK_pos
    _ = ε := div_mul_cancel₀ ε hK_pos.ne'

end SmoothConv

/-! ### 2. Adelic Cuspidality, $L^2(\mu_Q)$ Parseval Norms, and Spherical Hecke Eigenvalues -/

section AdelicRealization

private lemma integral_sesq_on_submodule {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Q_sub : Subgroup G)
    [MeasurableSpace (RightCosetQuotient Q_sub)]
    (μQ : Measure (RightCosetQuotient Q_sub))
    {W : Submodule ℂ H} (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ}
    (hinv_sq : ∀ u : W, IsLeftSubgroupInvariant Q_sub (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)))
    (hint_sq : ∀ u : W, Integrable (leftCosetEval Q_sub (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ z, leftCosetEval Q_sub (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) z ∂μQ) =
      C * ‖u.1‖ ^ 2)
    (u₁ u₂ : W) :
    IsLeftSubgroupInvariant Q_sub (fun g ↦ starRingEnd ℂ (ι u₁ g) * ι u₂ g) ∧
    Integrable (leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u₁ g) * ι u₂ g)) μQ ∧
    (∫ z, leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u₁ g) * ι u₂ g) z ∂μQ) =
      (C : ℂ) * ⟪u₁.1, u₂.1⟫_ℂ := by
  have hpol_c (a b : ℂ) : starRingEnd ℂ a * b =
      (4⁻¹ : ℂ) * (((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * (((‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) -
          ((‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ))) := by
    simp_rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ext
    · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num
      ring
    · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num
      ring
  have hpol_H (x y : H) : ⟪x, y⟫_ℂ =
      (4⁻¹ : ℂ) * (((‖x + y‖ ^ 2 : ℝ) : ℂ) - ((‖x - y‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * (((‖x + Complex.I • y‖ ^ 2 : ℝ) : ℂ) -
          ((‖x - Complex.I • y‖ ^ 2 : ℝ) : ℂ))) := by
    have hnorm_c (v : H) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ :=
      (Complex.ofReal_pow ‖v‖ 2).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
    rw [hnorm_c, hnorm_c, hnorm_c, hnorm_c]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination ((⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ) / 2) * Complex.I_sq
  let f1 := fun g ↦ (‖ι (u₁ + u₂) g‖ ^ 2 : ℝ)
  let f2 := fun g ↦ (‖ι (u₁ - u₂) g‖ ^ 2 : ℝ)
  let f3 := fun g ↦ (‖ι (u₁ + Complex.I • u₂) g‖ ^ 2 : ℝ)
  let f4 := fun g ↦ (‖ι (u₁ - Complex.I • u₂) g‖ ^ 2 : ℝ)
  have hfun_eq (g : G) : starRingEnd ℂ (ι u₁ g) * ι u₂ g =
      (4⁻¹ : ℂ) * (((f1 g : ℂ) - (f2 g : ℂ)) - Complex.I * ((f3 g : ℂ) - (f4 g : ℂ))) := by
    dsimp only [f1, f2, f3, f4]
    simp only [map_add, map_sub, LinearMap.map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    exact hpol_c (ι u₁ g) (ι u₂ g)
  have hinv : IsLeftSubgroupInvariant Q_sub (fun g ↦ starRingEnd ℂ (ι u₁ g) * ι u₂ g) :=
    fun h hh g ↦ by
      have hsq (u : W) : ‖ι u (h * g)‖ ^ 2 = ‖ι u g‖ ^ 2 := hinv_sq u h hh g
      dsimp only
      rw [hfun_eq (h * g), hfun_eq g]
      dsimp only [f1, f2, f3, f4]
      rw [hsq (u₁ + u₂), hsq (u₁ - u₂), hsq (u₁ + Complex.I • u₂), hsq (u₁ - Complex.I • u₂)]
  have hlce_eq : leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u₁ g) * ι u₂ g) =
      fun z ↦ (4⁻¹ : ℂ) * ((((leftCosetEval Q_sub f1 z : ℝ) : ℂ) -
        ((leftCosetEval Q_sub f2 z : ℝ) : ℂ)) -
        Complex.I * (((leftCosetEval Q_sub f3 z : ℝ) : ℂ) -
          ((leftCosetEval Q_sub f4 z : ℝ) : ℂ))) :=
    funext fun z ↦ Quotient.inductionOn z fun g ↦ by
      rw [leftCosetEval_mk hinv, leftCosetEval_mk (hinv_sq _), leftCosetEval_mk (hinv_sq _),
        leftCosetEval_mk (hinv_sq _), leftCosetEval_mk (hinv_sq _), hfun_eq g]
  have hint1 : Integrable (fun z ↦ ((leftCosetEval Q_sub f1 z : ℝ) : ℂ)) μQ :=
    Complex.ofRealCLM.integrable_comp (hint_sq (u₁ + u₂))
  have hint2 : Integrable (fun z ↦ ((leftCosetEval Q_sub f2 z : ℝ) : ℂ)) μQ :=
    Complex.ofRealCLM.integrable_comp (hint_sq (u₁ - u₂))
  have hint3 : Integrable (fun z ↦ ((leftCosetEval Q_sub f3 z : ℝ) : ℂ)) μQ :=
    Complex.ofRealCLM.integrable_comp (hint_sq (u₁ + Complex.I • u₂))
  have hint4 : Integrable (fun z ↦ ((leftCosetEval Q_sub f4 z : ℝ) : ℂ)) μQ :=
    Complex.ofRealCLM.integrable_comp (hint_sq (u₁ - Complex.I • u₂))
  have hint12 : Integrable (fun z ↦ ((leftCosetEval Q_sub f1 z : ℝ) : ℂ) -
      ((leftCosetEval Q_sub f2 z : ℝ) : ℂ)) μQ := hint1.sub hint2
  have hint34 : Integrable (fun z ↦ Complex.I * (((leftCosetEval Q_sub f3 z : ℝ) : ℂ) -
      ((leftCosetEval Q_sub f4 z : ℝ) : ℂ))) μQ := (hint3.sub hint4).const_mul Complex.I
  have hint_tot : Integrable
      (leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u₁ g) * ι u₂ g)) μQ := by
    rw [hlce_eq]
    exact (hint12.sub hint34).const_mul (4⁻¹ : ℂ)
  refine ⟨hinv, hint_tot, ?_⟩
  have hi1 : (∫ z, ((leftCosetEval Q_sub f1 z : ℝ) : ℂ) ∂μQ) =
      ((∫ z, leftCosetEval Q_sub f1 z ∂μQ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hint_sq (u₁ + u₂))
  have hi2 : (∫ z, ((leftCosetEval Q_sub f2 z : ℝ) : ℂ) ∂μQ) =
      ((∫ z, leftCosetEval Q_sub f2 z ∂μQ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hint_sq (u₁ - u₂))
  have hi3 : (∫ z, ((leftCosetEval Q_sub f3 z : ℝ) : ℂ) ∂μQ) =
      ((∫ z, leftCosetEval Q_sub f3 z ∂μQ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hint_sq (u₁ + Complex.I • u₂))
  have hi4 : (∫ z, ((leftCosetEval Q_sub f4 z : ℝ) : ℂ) ∂μQ) =
      ((∫ z, leftCosetEval Q_sub f4 z ∂μQ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hint_sq (u₁ - Complex.I • u₂))
  rw [hlce_eq]
  simp_rw [integral_const_mul, integral_sub hint12 hint34, integral_const_mul,
    integral_sub hint1 hint2, integral_sub hint3 hint4, hi1, hi2, hi3, hi4]
  dsimp only [f1, f2, f3, f4]
  rw [hl2_sq (u₁ + u₂), hl2_sq (u₁ - u₂), hl2_sq (u₁ + Complex.I • u₂),
    hl2_sq (u₁ - Complex.I • u₂), hpol_H u₁.1 u₂.1]
  push_cast
  ring

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
  [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
  (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
  {W : Submodule ℂ H}

/-- Cuspidality (`parabolicConstantTerm = 0`) of `adelicExtendedConv` for **all** $x \in H$. -/
theorem parabolicConstantTerm_adelicExtendedConv_eq_zero (hW_dense : Dense (W : Set H))
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (hι_cont : ∀ w : W, Continuous (ι w))
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    {P : ParabolicBlockPartition n}
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))]
    [BorelSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))]
    (μU : Measure (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)))
    [IsFiniteMeasure μU]
    (hcusp : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      parabolicConstantTerm (𝓞 F) F P μU (ι w) g = 0)
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    parabolicConstantTerm (𝓞 F) F P μU
      (adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x) g = 0 := by
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  let F_ext := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  have hF_γ (y : H) (γ : GL (Fin n) F) (g' : GL (Fin n) (AdeleRing (𝓞 F) F)) :
      F_ext y (rationalGLHom (𝓞 F) F n γ * g') = F_ext y g' :=
    hd.induction_on y
      (isClosed_eq ((BoundedContinuousFunction.evalCLM ℂ _).continuous.comp F_ext.continuous)
        ((BoundedContinuousFunction.evalCLM ℂ g').continuous.comp F_ext.continuous)) fun w ↦ by
      change F_ext w.1 (rationalGLHom (𝓞 F) F n γ * g') = F_ext w.1 g'
      dsimp only [F_ext]
      rw [adelicExtendedConv_coe_mem, adelicExtendedConv_coe_mem]
      simp_rw [smoothAutomorphicConv_apply, mul_assoc, hγ w γ]
  have hct_int (y : H) : Integrable (parabolicConstantTermIntegrand (𝓞 F) F P (F_ext y) g) μU := by
    have hcont_i : Continuous (parabolicConstantTermIntegrand (𝓞 F) F P (F_ext y) g) :=
      isQuotientMap_quotient_mk'.continuous_iff.mpr (by
        change Continuous fun u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ↦
          parabolicConstantTermIntegrand (𝓞 F) F P (F_ext y) g
            (Quotient.mk (QuotientGroup.rightRel (rationalUnipotentSubgroup (𝓞 F) F P)) u)
        simp_rw [parabolicConstantTermIntegrand_mk P (hF_γ y) g]
        exact (F_ext y).continuous.comp (continuous_subtype_val.mul continuous_const))
    exact Integrable.of_bound hcont_i.aestronglyMeasurable ‖F_ext y‖
      (Eventually.of_forall fun z ↦ Quotient.inductionOn z fun u ↦ by
        change ‖parabolicConstantTermIntegrand (𝓞 F) F P (F_ext y) g (Quotient.mk _ u)‖ ≤ _
        rw [parabolicConstantTermIntegrand_mk P (hF_γ y) g u]
        exact (F_ext y).norm_coe_le_norm _)
  have hct_cont : Continuous (fun y : H ↦ parabolicConstantTerm (𝓞 F) F P μU (F_ext y) g) :=
    continuous_integral_of_dominated hct_int (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one)
      (c := fun y y₀ ↦ ‖F_ext y - F_ext y₀‖)
      (fun y₀ ↦ Continuous.tendsto'
        (show Continuous fun y : H ↦ ‖F_ext y - F_ext y₀‖ from
          continuous_norm.comp (F_ext.continuous.sub continuous_const))
        y₀ 0 (by simp))
      (fun _ _ ↦ norm_nonneg _)
      (fun y₀ ↦ ⟨1, zero_lt_one, fun y _ z ↦ Quotient.inductionOn z fun u ↦ by
        change ‖parabolicConstantTermIntegrand _ _ _ (F_ext y) g (Quotient.mk _ u) -
          parabolicConstantTermIntegrand _ _ _ (F_ext y₀) g (Quotient.mk _ u)‖ ≤ _
        rw [parabolicConstantTermIntegrand_mk P (hF_γ y) g u,
          parabolicConstantTermIntegrand_mk P (hF_γ y₀) g u, mul_one]
        exact (F_ext y - F_ext y₀).norm_coe_le_norm (u.1 * g)⟩)
  refine hd.induction_on x (isClosed_eq hct_cont continuous_const) fun w ↦ ?_
  change parabolicConstantTerm (𝓞 F) F P μU (F_ext w.1) g = 0
  rw [show (F_ext w.1 : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) = smoothAutomorphicConv μG ι Φ w from
    funext (adelicExtendedConv_coe_mem μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound w)]
  exact parabolicConstantTerm_smoothAutomorphicConv_eq_zero μG ι hι_cont hγ μU hcusp Φ hΦ_cont
    hΦ_supp w g

end AdelicRealization

private lemma integrable_sum_leftMul_smul {G Q_cos E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (Φ : G → ℂ) (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ)
    (rep : Q_cos → G) (f : G → E) (hf : Continuous f) (s : Finset Q_cos) :
    Integrable (fun h ↦ (∑ q ∈ s, Φ ((rep q)⁻¹ * h)) • f h) μG ∧
    (∫ h, (∑ q ∈ s, Φ ((rep q)⁻¹ * h)) • f h ∂μG) =
      ∑ q ∈ s, ∫ h, Φ ((rep q)⁻¹ * h) • f h ∂μG := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hq_int := integrable_smul_of_hasCompactSupport
      (hΦ_cont.comp (continuous_const_mul (rep q)⁻¹))
      (by simpa only [Function.comp_def, Homeomorph.coe_mulLeft] using
        hΦ_supp.comp_homeomorph (Homeomorph.mulLeft (rep q)⁻¹)) hf (μG := μG)
    simp_rw [Finset.sum_insert hqs, add_smul]
    exact ⟨hq_int.add ih.1, (integral_add hq_int ih.1).trans (congrArg _ ih.2)⟩

section AdelicParsevalHecke

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
  [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
  (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]

/-- **$L^2(\mu_Q)$ Norm Identity for `smoothAutomorphicConv` on $W$**: by polarization and Fubini on
$Q \times \mathrm{tsupport}(\Phi)^2$, $\int_Q \|\mathrm{smoothAutomorphicConv}\ \Phi\ w\|^2 \,
\mathrm{d}\mu_Q = C \cdot \|\pi(\Phi) w.1\|^2$ without assuming $\pi(\Phi) w.1 \in W$. -/
theorem integral_normSq_smoothAutomorphicConv
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F} (hω : ω.shift = 0)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    (hι_cont : ∀ w : W, Continuous (ι w))
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    (hz : ∀ (w : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι w g)
    {C : ℝ}
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ) (w : W) :
    Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ))) μQ ∧
    (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ)) q ∂μQ) =
      C * ‖adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp w.1‖ ^ 2 := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let Q_sub := QuotientHaar.projectiveQuotientSubgroup F n
  let Q := RightCosetQuotient Q_sub
  have : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    QuotientHaar.secondCountableTopology_adelicGL F n
  have : SecondCountableTopology
      (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)) :=
    QuotientHaar.secondCountableTopology_rightCosetQuotient Q_sub
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  have hinv_sq (u : W) : IsLeftSubgroupInvariant Q_sub (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) :=
    isLeftInv_normSq_of_equivariant hω (hγ u) (hz u)
  obtain ⟨sec, hsec⟩ := @MeasureTheory.exists_isBorelRightInverse_of_isOpenMap G Q
    _ (QuotientHaar.polishSpace_adelicGL F n) _ inferInstance
    _ (t2Space_projectiveQuotient F n).t1Space _ inferInstance
    (Quotient.mk (QuotientGroup.rightRel Q_sub))
    continuous_quot_mk (QuotientHaar.isOpenMap_rightCosetMk Q_sub) Quotient.mk_surjective
  let Y := ↥(tsupport Φ)
  have : CompactSpace ↥(tsupport Φ) := isCompact_iff_compactSpace.mp hΦ_supp
  have : SecondCountableTopology ↥(tsupport Φ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let ν : Measure Y := tsupportMeasure μG Φ
  have : IsFiniteMeasure ν := isFiniteMeasure_tsupportMeasure μG hΦ_supp
  obtain ⟨MΦ, hMΦ⟩ := (isCompact_univ (X := ↥(tsupport Φ))).exists_bound_of_continuousOn
    (hΦ_cont.comp (continuous_subtype_val : Continuous (Subtype.val : Y → G))).continuousOn
  let F3 : Q × (Y × Y) → ℂ := fun p ↦
    starRingEnd ℂ (Φ p.2.1.1) * Φ p.2.2.1 *
      (starRingEnd ℂ (ι w (sec p.1 * p.2.1.1)) * ι w (sec p.1 * p.2.2.1))
  have hF3_meas : Measurable F3 := by
    have hm_mul1 : Measurable (fun p : Q × (Y × Y) ↦ sec p.1 * p.2.1.1) :=
      (hsec.measurable.comp measurable_fst).mul
        (continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd))
    have hm_mul2 : Measurable (fun p : Q × (Y × Y) ↦ sec p.1 * p.2.2.1) :=
      (hsec.measurable.comp measurable_fst).mul
        (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd))
    exact (((Complex.continuous_conj.comp hΦ_cont).measurable.comp
        (continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd))).mul
      (hΦ_cont.measurable.comp
        (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)))).mul
      (((Complex.continuous_conj.comp (hι_cont w)).measurable.comp hm_mul1).mul
        ((hι_cont w).measurable.comp hm_mul2))
  have hsec_eval {α : Type} [Zero α] {fn : G → α} (hfn : IsLeftSubgroupInvariant Q_sub fn)
      (q : Q) : leftCosetEval Q_sub fn q = fn (sec q) := by
    conv_lhs => rw [← hsec.apply_eq q]
    exact leftCosetEval_mk hfn (sec q)
  have hF3_int : Integrable F3 (μQ.prod (ν.prod ν)) := by
    refine (integrable_prod_iff' hF3_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun yy ↦ ?_, ?_⟩
    · let u₁ : W := ⟨π yy.1.1 w.1, hW_inv yy.1.1 w⟩
      let u₂ : W := ⟨π yy.2.1 w.1, hW_inv yy.2.1 w⟩
      obtain ⟨hinv12, hint12, _⟩ := integral_sesq_on_submodule Q_sub μQ ι hinv_sq hint_sq hl2_sq
        u₁ u₂
      have heq_q : (fun q : Q ↦ F3 (q, yy)) = fun q : Q ↦
          (starRingEnd ℂ (Φ yy.1.1) * Φ yy.2.1) *
            leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u₁ g) * ι u₂ g) q :=
        funext fun q ↦ by
          rw [hsec_eval hinv12 q]
          dsimp only [F3, u₁, u₂]
          rw [hι_eqv w yy.1.1 (sec q) (hW_inv yy.1.1 w),
            hι_eqv w yy.2.1 (sec q) (hW_inv yy.2.1 w)]
      rw [heq_q]
      exact hint12.const_mul _
    · refine Integrable.of_bound
        ((hF3_meas.norm.aestronglyMeasurable
          (μ := μQ.prod (ν.prod ν))).prod_swap.integral_prod_right')
        (max MΦ 0 ^ 2 * (|C| * ‖w.1‖ ^ 2)) (Eventually.of_forall fun yy ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      let u₁ : W := ⟨π yy.1.1 w.1, hW_inv yy.1.1 w⟩
      let u₂ : W := ⟨π yy.2.1 w.1, hW_inv yy.2.1 w⟩
      have hM1 : ‖Φ yy.1.1‖ ≤ max MΦ 0 := (hMΦ yy.1 (Set.mem_univ _)).trans (le_max_left _ _)
      have hM2 : ‖Φ yy.2.1‖ ≤ max MΦ 0 := (hMΦ yy.2 (Set.mem_univ _)).trans (le_max_left _ _)
      have hM12 : ‖starRingEnd ℂ (Φ yy.1.1) * Φ yy.2.1‖ ≤ max MΦ 0 ^ 2 := by
        rw [norm_mul, RCLike.norm_conj, sq]
        exact mul_le_mul hM1 hM2 (norm_nonneg _) (le_max_right _ _)
      have hdom : Integrable (fun q : Q ↦ max MΦ 0 ^ 2 *
          ((leftCosetEval Q_sub (fun g ↦ (‖ι u₁ g‖ ^ 2 : ℝ)) q +
            leftCosetEval Q_sub (fun g ↦ (‖ι u₂ g‖ ^ 2 : ℝ)) q) / 2)) μQ :=
        (((hint_sq u₁).add (hint_sq u₂)).div_const 2).const_mul (max MΦ 0 ^ 2)
      have hpt_dom (q : Q) : ‖F3 (q, yy)‖ ≤ max MΦ 0 ^ 2 *
          ((leftCosetEval Q_sub (fun g ↦ (‖ι u₁ g‖ ^ 2 : ℝ)) q +
            leftCosetEval Q_sub (fun g ↦ (‖ι u₂ g‖ ^ 2 : ℝ)) q) / 2) := by
        dsimp only [F3]
        rw [norm_mul, norm_mul (starRingEnd ℂ (ι w _)), RCLike.norm_conj,
          hsec_eval (hinv_sq u₁) q, hsec_eval (hinv_sq u₂) q]
        dsimp only [u₁, u₂]
        rw [hι_eqv w yy.1.1 (sec q) (hW_inv yy.1.1 w),
          hι_eqv w yy.2.1 (sec q) (hW_inv yy.2.1 w)]
        have hamgm : ‖ι w (sec q * yy.1.1)‖ * ‖ι w (sec q * yy.2.1)‖ ≤
            (‖ι w (sec q * yy.1.1)‖ ^ 2 + ‖ι w (sec q * yy.2.1)‖ ^ 2) / 2 := by
          linarith [sq_nonneg (‖ι w (sec q * yy.1.1)‖ - ‖ι w (sec q * yy.2.1)‖)]
        exact mul_le_mul hM12 hamgm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
      have hfib_int : Integrable (fun q : Q ↦ ‖F3 (q, yy)‖) μQ :=
        hdom.mono'
          (hF3_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hpt_dom q)
      calc (∫ q : Q, ‖F3 (q, yy)‖ ∂μQ)
          ≤ ∫ q : Q, max MΦ 0 ^ 2 *
              ((leftCosetEval Q_sub (fun g ↦ (‖ι u₁ g‖ ^ 2 : ℝ)) q +
                leftCosetEval Q_sub (fun g ↦ (‖ι u₂ g‖ ^ 2 : ℝ)) q) / 2) ∂μQ :=
            integral_mono_ae hfib_int hdom (Eventually.of_forall hpt_dom)
        _ = max MΦ 0 ^ 2 * (C * ‖w.1‖ ^ 2) := by
            rw [integral_const_mul, integral_div, integral_add (hint_sq u₁) (hint_sq u₂),
              hl2_sq u₁, hl2_sq u₂]
            dsimp only [u₁, u₂]
            rw [hu.norm_map, hu.norm_map]
            ring
        _ ≤ max MΦ 0 ^ 2 * (|C| * ‖w.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)) (sq_nonneg _)
  have hsm_eqv := smoothAutomorphicConv_automorphic_equivariant μG ι hγ hz Φ w
  have hinv_sm : IsLeftSubgroupInvariant Q_sub
      (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ)) :=
    isLeftInv_normSq_of_equivariant hω hsm_eqv.1 hsm_eqv.2
  have hsm_ν (g : G) : smoothAutomorphicConv μG ι Φ w g =
      ∫ y : Y, Φ y.1 * ι w (g * y.1) ∂ν := by
    rw [smoothAutomorphicConv_apply]
    exact integral_eq_tsupportMeasure μG hΦ_supp (fun h ↦ Φ h * ι w (g * h)) fun h hh ↦ by
      rw [image_eq_zero_of_notMem_tsupport (f := Φ) hh, zero_mul]
  have hslice_q (q : Q) :
      ((leftCosetEval Q_sub (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ)) q : ℝ) : ℂ) =
        ∫ yy : Y × Y, F3 (q, yy) ∂(ν.prod ν) := by
    rw [hsec_eval hinv_sm q, hsm_ν (sec q)]
    let fy : Y → ℂ := fun y ↦ Φ y.1 * ι w (sec q * y.1)
    have hfy_cont : Continuous fy :=
      (hΦ_cont.comp continuous_subtype_val).mul
        ((hι_cont w).comp (continuous_const.mul continuous_subtype_val))
    have hprod_fy : Integrable (fun yy : Y × Y ↦ starRingEnd ℂ (fy yy.1) * fy yy.2) (ν.prod ν) :=
      ((Complex.continuous_conj.comp hfy_cont).comp continuous_fst |>.mul
        (hfy_cont.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnorm_c : ((‖∫ y : Y, fy y ∂ν‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (∫ y : Y, fy y ∂ν) * (∫ y : Y, fy y ∂ν) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hF3_eq : (fun yy : Y × Y ↦ F3 (q, yy)) =
        fun yy ↦ starRingEnd ℂ (fy yy.1) * fy yy.2 :=
      funext fun yy ↦ by
        dsimp only [fy, F3]
        rw [map_mul]
        ring
    rw [hF3_eq, integral_prod _ hprod_fy, hnorm_c, ← integral_conj, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y₁ ↦ (integral_const_mul _ _).symm)
  have hint_sm_c : Integrable (fun q : Q ↦
      ((leftCosetEval Q_sub (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ)) q : ℝ) : ℂ))
      μQ := by
    rw [funext hslice_q]
    exact hF3_int.integral_prod_left
  have hint_sm : Integrable (leftCosetEval Q_sub
      (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ))) μQ :=
    (Complex.reCLM.integrable_comp hint_sm_c).congr
      (Eventually.of_forall fun _ ↦ Complex.ofReal_re _)
  refine ⟨hint_sm, ?_⟩
  have hc_int : (∫ q : Q,
      ((leftCosetEval Q_sub (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ)) q : ℝ) : ℂ)
      ∂μQ) = (C : ℂ) * ((‖adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp w.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [funext hslice_q, ← integral_prod F3 hF3_int, integral_prod_symm F3 hF3_int]
    have hslice_yy (yy : Y × Y) :
        (∫ q : Q, F3 (q, yy) ∂μQ) =
          starRingEnd ℂ (Φ yy.1.1) * Φ yy.2.1 * ((C : ℂ) * ⟪π yy.1.1 w.1, π yy.2.1 w.1⟫_ℂ) := by
      let u₁ : W := ⟨π yy.1.1 w.1, hW_inv yy.1.1 w⟩
      let u₂ : W := ⟨π yy.2.1 w.1, hW_inv yy.2.1 w⟩
      obtain ⟨hinv12, _, heq12⟩ := integral_sesq_on_submodule Q_sub μQ ι hinv_sq hint_sq hl2_sq
        u₁ u₂
      have heq_q : (fun q : Q ↦ F3 (q, yy)) = fun q : Q ↦
          (starRingEnd ℂ (Φ yy.1.1) * Φ yy.2.1) *
            leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u₁ g) * ι u₂ g) q :=
        funext fun q ↦ by
          rw [hsec_eval hinv12 q]
          dsimp only [F3, u₁, u₂]
          rw [hι_eqv w yy.1.1 (sec q) (hW_inv yy.1.1 w),
            hι_eqv w yy.2.1 (sec q) (hW_inv yy.2.1 w)]
      rw [heq_q, integral_const_mul, heq12]
    rw [integral_congr_ae (Eventually.of_forall hslice_yy)]
    let vec_y : Y → H := fun y ↦ Φ y.1 • π y.1 w.1
    have hvec_cont : Continuous vec_y :=
      (hΦ_cont.comp continuous_subtype_val).smul ((hcont w.1).comp continuous_subtype_val)
    have hvec_int : Integrable vec_y ν :=
      hvec_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace vec_y)
    have hconv_ν : adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp w.1 = ∫ y : Y, vec_y y ∂ν := by
      rw [adelicConvOp_apply]
      exact integral_eq_tsupportMeasure μG hΦ_supp (fun h ↦ Φ h • π h w.1) fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport (f := Φ) hh, zero_smul]
    have hprod_inner : Integrable (fun yy : Y × Y ↦
        (C : ℂ) * ⟪vec_y yy.1, vec_y yy.2⟫_ℂ) (ν.prod ν) :=
      (continuous_const.mul ((hvec_cont.comp continuous_fst).inner
        (hvec_cont.comp continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrew_yy : (fun yy : Y × Y ↦
        starRingEnd ℂ (Φ yy.1.1) * Φ yy.2.1 * ((C : ℂ) * ⟪π yy.1.1 w.1, π yy.2.1 w.1⟫_ℂ)) =
        fun yy : Y × Y ↦ (C : ℂ) * ⟪vec_y yy.1, vec_y yy.2⟫_ℂ :=
      funext fun yy ↦ by
        dsimp only [vec_y]
        rw [inner_smul_left, inner_smul_right]
        ring
    have hnorm_inner : (((‖∫ y : Y, vec_y y ∂ν‖ ^ 2 : ℝ) : ℂ)) =
        ⟪∫ y : Y, vec_y y ∂ν, ∫ y : Y, vec_y y ∂ν⟫_ℂ :=
      (Complex.ofReal_pow ‖∫ y : Y, vec_y y ∂ν‖ 2).trans
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∫ y : Y, vec_y y ∂ν)).symm
    rw [hrew_yy, integral_prod _ hprod_inner, hconv_ν, hnorm_inner]
    simp_rw [integral_const_mul]
    congr 1
    have hinner_left : ⟪∫ y : Y, vec_y y ∂ν, ∫ y : Y, vec_y y ∂ν⟫_ℂ =
        ∫ y₁ : Y, ⟪vec_y y₁, ∫ y₂ : Y, vec_y y₂ ∂ν⟫_ℂ ∂ν := by
      have hc := (Complex.conjCLE.toContinuousLinearMap.comp
        ((innerSL ℂ (∫ y₂ : Y, vec_y y₂ ∂ν)).restrictScalars ℝ)).integral_comp_comm hvec_int
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
        inner_conj_symm] using hc.symm
    rw [hinner_left]
    refine integral_congr_ae (Eventually.of_forall fun y₁ ↦ ?_)
    simpa only [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply] using
      ((innerSL ℂ (vec_y y₁)).restrictScalars ℝ).integral_comp_comm hvec_int
  have hc_real : (∫ q : Q, ((leftCosetEval Q_sub
      (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ)) q : ℝ) : ℂ) ∂μQ) =
      ((∫ q : Q, leftCosetEval Q_sub
        (fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ)) q ∂μQ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_sm
  exact Complex.ofReal_injective (hc_real.symm.trans (hc_int.trans (Complex.ofReal_mul _ _).symm))

/-- **$L^2(\mu_Q)$ Parseval Norm Identity for `adelicExtendedConv` on All of $H$**: for every
$x \in H$, $\int_Q \|F_{\Phi, x}\|^2 \, \mathrm{d}\mu_Q = C \cdot \|\pi(\Phi) x\|^2$. -/
theorem integral_normSq_adelicExtendedConv
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F} (hω : ω.shift = 0)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    (hι_cont : ∀ w : W, Continuous (ι w))
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    (hz : ∀ (w : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι w g)
    {C : ℝ}
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (hW_dense : Dense (W : Set H))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (x : H) :
    Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g‖ ^ 2 : ℝ)))
      μQ ∧
    (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g‖ ^ 2 : ℝ))
      q ∂μQ) = C * ‖adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x‖ ^ 2 := by
  let Q_sub := QuotientHaar.projectiveQuotientSubgroup F n
  let F_ext := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  have hinv_y (y : H) : IsLeftSubgroupInvariant Q_sub (fun g ↦ (‖F_ext y g‖ ^ 2 : ℝ)) := by
    have heqv := adelicExtendedConv_automorphic_equivariant μG hW_dense ι hι_cont hγ hz Φ hΦ_cont
      hΦ_supp hbound y
    exact isLeftInv_normSq_of_equivariant hω heqv.1 heqv.2
  have hint_y (y : H) :
      Integrable (leftCosetEval Q_sub (fun g ↦ (‖F_ext y g‖ ^ 2 : ℝ))) μQ := by
    have hcont_q : Continuous (leftCosetEval Q_sub (fun g ↦ (‖F_ext y g‖ ^ 2 : ℝ))) :=
      isQuotientMap_quotient_mk'.continuous_iff.mpr (by
        change Continuous fun g ↦
          leftCosetEval Q_sub (fun g' ↦ (‖F_ext y g'‖ ^ 2 : ℝ))
            (Quotient.mk (QuotientGroup.rightRel Q_sub) g)
        simp_rw [leftCosetEval_mk (hinv_y y)]
        exact (continuous_norm.comp (F_ext y).continuous).pow 2)
    exact Integrable.of_bound hcont_q.aestronglyMeasurable (‖F_ext y‖ ^ 2)
      (Eventually.of_forall fun q ↦ Quotient.inductionOn q fun g ↦ by
        change ‖leftCosetEval Q_sub (fun g' ↦ (‖F_ext y g'‖ ^ 2 : ℝ)) (Quotient.mk _ g)‖ ≤ _
        rw [leftCosetEval_mk (hinv_y y), Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((F_ext y).norm_coe_le_norm g) 2)
  refine ⟨hint_y x, ?_⟩
  have hcont_int : Continuous (fun y : H ↦
      ∫ q, leftCosetEval Q_sub (fun g ↦ (‖F_ext y g‖ ^ 2 : ℝ)) q ∂μQ) :=
    continuous_integral_of_dominated hint_y (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one)
      (c := fun y y₀ ↦ ‖F_ext y - F_ext y₀‖ * (‖F_ext y‖ + ‖F_ext y₀‖))
      (fun y₀ ↦ by
        have ht : Tendsto (fun y : H ↦ ‖F_ext y - F_ext y₀‖ * (‖F_ext y‖ + ‖F_ext y₀‖))
            (𝓝 y₀) (𝓝 (‖F_ext y₀ - F_ext y₀‖ * (‖F_ext y₀‖ + ‖F_ext y₀‖))) :=
          ((continuous_norm.comp (F_ext.continuous.sub continuous_const)).mul
            ((continuous_norm.comp F_ext.continuous).add continuous_const)).tendsto y₀
        simpa [sub_self] using ht)
      (fun _ _ ↦ by positivity)
      (fun y₀ ↦ ⟨1, zero_lt_one, fun y _ q ↦ Quotient.inductionOn q fun g ↦ by
        change ‖leftCosetEval Q_sub _ (Quotient.mk _ g) -
          leftCosetEval Q_sub _ (Quotient.mk _ g)‖ ≤ _
        rw [leftCosetEval_mk (hinv_y y), leftCosetEval_mk (hinv_y y₀), mul_one, Real.norm_eq_abs,
          show ‖F_ext y g‖ ^ 2 - ‖F_ext y₀ g‖ ^ 2 =
            (‖F_ext y g‖ - ‖F_ext y₀ g‖) * (‖F_ext y g‖ + ‖F_ext y₀ g‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul
          ((abs_norm_sub_norm_le _ _).trans ((F_ext y - F_ext y₀).norm_coe_le_norm g))
          (add_le_add ((F_ext y).norm_coe_le_norm g) ((F_ext y₀).norm_coe_le_norm g))
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)⟩)
  have hcont_rhs : Continuous (fun y : H ↦
      C * ‖adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp y‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp
      (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).continuous).pow 2)
  refine hd.induction_on x (isClosed_eq hcont_int hcont_rhs) fun w ↦ ?_
  change (∫ q, leftCosetEval Q_sub (fun g ↦ (‖F_ext w.1 g‖ ^ 2 : ℝ)) q ∂μQ) = _
  rw [show (fun g ↦ (‖F_ext w.1 g‖ ^ 2 : ℝ)) =
      fun g ↦ (‖smoothAutomorphicConv μG ι Φ w g‖ ^ 2 : ℝ) from
    funext fun g ↦ by rw [adelicExtendedConv_coe_mem]]
  exact (integral_normSq_smoothAutomorphicConv μG hω π hunit hcont μQ hW_inv ι hι_eqv hι_cont hγ hz
    hint_sq hl2_sq Φ hΦ_cont hΦ_supp w).2

private lemma integral_conj_iota_mul_adelicExtendedConv
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F} (hω : ω.shift = 0)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    (hι_cont : ∀ w : W, Continuous (ι w))
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    (hz : ∀ (w : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι w g)
    {C : ℝ}
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (hW_dense : Dense (W : Set H))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (u : W) (x : H) :
    IsLeftSubgroupInvariant (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ starRingEnd ℂ (ι u g) *
        adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g) ∧
    Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ starRingEnd ℂ (ι u g) *
        adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g)) μQ ∧
    (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ starRingEnd ℂ (ι u g) *
        adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g) q ∂μQ) =
      (C : ℂ) * ⟪u.1, adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x⟫_ℂ := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let Q_sub := QuotientHaar.projectiveQuotientSubgroup F n
  let Q := RightCosetQuotient Q_sub
  let F_ext := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  have : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    QuotientHaar.secondCountableTopology_adelicGL F n
  have : SecondCountableTopology
      (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)) :=
    QuotientHaar.secondCountableTopology_rightCosetQuotient Q_sub
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  have hinv_sq (v : W) : IsLeftSubgroupInvariant Q_sub (fun g ↦ (‖ι v g‖ ^ 2 : ℝ)) :=
    isLeftInv_normSq_of_equivariant hω (hγ v) (hz v)
  have hinv_pair (y : H) : IsLeftSubgroupInvariant Q_sub
      (fun g ↦ starRingEnd ℂ (ι u g) * F_ext y g) := by
    have heqv := adelicExtendedConv_automorphic_equivariant μG hW_dense ι hι_cont hγ hz Φ hΦ_cont
      hΦ_supp hbound y
    dsimp only [Q_sub]
    rw [QuotientHaar.projectiveQuotientSubgroup_def]
    refine IsLeftSubgroupInvariant.sup ?_ ?_
    · rintro _ ⟨z, rfl⟩ g
      dsimp only [F_ext]
      have h1 : starRingEnd ℂ (ω (QuotientGroup.mk z) : ℂ) * (ω (QuotientGroup.mk z) : ℂ) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          TauCeti.GlobalNumberFields.HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero,
          one_pow, Complex.ofReal_one]
      rw [hz u z g, heqv.2 z g, map_mul]
      linear_combination (starRingEnd ℂ (ι u g) *
        adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound y g) * h1
    · rintro _ ⟨γ, rfl⟩ g
      dsimp only
      rw [hγ u γ g, heqv.1 γ g]
  let dom_u : Q → ℝ := fun q ↦ (leftCosetEval Q_sub (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q + 1) / 2
  have hdom_u_int : Integrable dom_u μQ := ((hint_sq u).add (integrable_const 1)).div_const 2
  have hdom_u_nn (q : Q) : 0 ≤ dom_u q := Quotient.inductionOn q fun g ↦ by
    dsimp only [dom_u]
    rw [leftCosetEval_mk (hinv_sq u)]
    positivity
  have hint_pair (y : H) : Integrable
      (leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u g) * F_ext y g)) μQ := by
    have hcont_q : Continuous (leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u g) * F_ext y g)) :=
      isQuotientMap_quotient_mk'.continuous_iff.mpr (by
        change Continuous fun g ↦
          leftCosetEval Q_sub (fun g' ↦ starRingEnd ℂ (ι u g') * F_ext y g')
            (Quotient.mk (QuotientGroup.rightRel Q_sub) g)
        simp_rw [leftCosetEval_mk (hinv_pair y)]
        exact (Complex.continuous_conj.comp (hι_cont u)).mul (F_ext y).continuous)
    refine (hdom_u_int.const_mul ‖F_ext y‖).mono' hcont_q.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ Quotient.inductionOn q fun g ↦ ?_)
    change ‖leftCosetEval Q_sub _ (Quotient.mk _ g)‖ ≤ ‖F_ext y‖ * dom_u (Quotient.mk _ g)
    dsimp only [dom_u]
    rw [leftCosetEval_mk (hinv_pair y), leftCosetEval_mk (hinv_sq u), norm_mul, RCLike.norm_conj,
      mul_comm ‖ι u g‖]
    have ham : ‖ι u g‖ ≤ (‖ι u g‖ ^ 2 + 1) / 2 := by linarith [sq_nonneg (‖ι u g‖ - 1)]
    exact mul_le_mul ((F_ext y).norm_coe_le_norm g) ham (norm_nonneg _) (norm_nonneg _)
  refine ⟨hinv_pair x, hint_pair x, ?_⟩
  have hcont_lhs : Continuous (fun y : H ↦
      ∫ q, leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u g) * F_ext y g) q ∂μQ) :=
    continuous_integral_of_dominated hint_pair hdom_u_int hdom_u_nn
      (c := fun y y₀ ↦ ‖F_ext y - F_ext y₀‖)
      (fun y₀ ↦ Continuous.tendsto'
        (show Continuous fun y : H ↦ ‖F_ext y - F_ext y₀‖ from
          continuous_norm.comp (F_ext.continuous.sub continuous_const))
        y₀ 0 (by simp))
      (fun _ _ ↦ norm_nonneg _)
      (fun y₀ ↦ ⟨1, zero_lt_one, fun y _ q ↦ Quotient.inductionOn q fun g ↦ by
        change ‖leftCosetEval Q_sub _ (Quotient.mk _ g) -
          leftCosetEval Q_sub _ (Quotient.mk _ g)‖ ≤ ‖F_ext y - F_ext y₀‖ * dom_u _
        dsimp only [dom_u]
        rw [leftCosetEval_mk (hinv_pair y), leftCosetEval_mk (hinv_pair y₀),
          leftCosetEval_mk (hinv_sq u), ← mul_sub, norm_mul, RCLike.norm_conj, mul_comm ‖ι u g‖]
        have ham : ‖ι u g‖ ≤ (‖ι u g‖ ^ 2 + 1) / 2 := by linarith [sq_nonneg (‖ι u g‖ - 1)]
        exact mul_le_mul ((F_ext y - F_ext y₀).norm_coe_le_norm g) ham
          (norm_nonneg _) (norm_nonneg _)⟩)
  have hcont_rhs : Continuous (fun y : H ↦
      (C : ℂ) * ⟪u.1, adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp y⟫_ℂ) :=
    continuous_const.mul ((innerSL ℂ u.1).continuous.comp
      (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).continuous)
  refine hd.induction_on x (isClosed_eq hcont_lhs hcont_rhs) fun w ↦ ?_
  change (∫ q, leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u g) * F_ext w.1 g) q ∂μQ) = _
  obtain ⟨sec, hsec⟩ := @MeasureTheory.exists_isBorelRightInverse_of_isOpenMap G Q
    _ (QuotientHaar.polishSpace_adelicGL F n) _ inferInstance
    _ (t2Space_projectiveQuotient F n).t1Space _ inferInstance
    (Quotient.mk (QuotientGroup.rightRel Q_sub))
    continuous_quot_mk (QuotientHaar.isOpenMap_rightCosetMk Q_sub) Quotient.mk_surjective
  have hsec_eval {α : Type} [Zero α] {fn : G → α} (hfn : IsLeftSubgroupInvariant Q_sub fn)
      (q : Q) : leftCosetEval Q_sub fn q = fn (sec q) := by
    conv_lhs => rw [← hsec.apply_eq q]
    exact leftCosetEval_mk hfn (sec q)
  let Y := ↥(tsupport Φ)
  have : CompactSpace ↥(tsupport Φ) := isCompact_iff_compactSpace.mp hΦ_supp
  have : SecondCountableTopology ↥(tsupport Φ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let ν : Measure Y := tsupportMeasure μG Φ
  have : IsFiniteMeasure ν := isFiniteMeasure_tsupportMeasure μG hΦ_supp
  obtain ⟨MΦ, hMΦ⟩ := (isCompact_univ (X := ↥(tsupport Φ))).exists_bound_of_continuousOn
    (hΦ_cont.comp (continuous_subtype_val : Continuous (Subtype.val : Y → G))).continuousOn
  let F2 : Q × Y → ℂ := fun p ↦ Φ p.2.1 * (starRingEnd ℂ (ι u (sec p.1)) * ι w (sec p.1 * p.2.1))
  have hF2_meas : Measurable F2 :=
    (hΦ_cont.measurable.comp (continuous_subtype_val.measurable.comp measurable_snd)).mul
      (((Complex.continuous_conj.comp (hι_cont u)).measurable.comp
        (hsec.measurable.comp measurable_fst)).mul
        ((hι_cont w).measurable.comp ((hsec.measurable.comp measurable_fst).mul
          (continuous_subtype_val.measurable.comp measurable_snd))))
  have hF2_int : Integrable F2 (μQ.prod ν) := by
    refine (integrable_prod_iff' hF2_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · let w_y : W := ⟨π y.1 w.1, hW_inv y.1 w⟩
      obtain ⟨hinv_uw, hint_uw, _⟩ := integral_sesq_on_submodule Q_sub μQ ι hinv_sq hint_sq hl2_sq
        u w_y
      have heq_q : (fun q : Q ↦ F2 (q, y)) = fun q ↦
          Φ y.1 * leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u g) * ι w_y g) q :=
        funext fun q ↦ by
          rw [hsec_eval hinv_uw q]
          dsimp only [F2, w_y]
          rw [hι_eqv w y.1 (sec q) (hW_inv y.1 w)]
      rw [heq_q]
      exact hint_uw.const_mul _
    · refine Integrable.of_bound
        ((hF2_meas.norm.aestronglyMeasurable (μ := μQ.prod ν)).prod_swap.integral_prod_right')
        (max MΦ 0 * (|C| * (‖u.1‖ ^ 2 + ‖w.1‖ ^ 2) / 2)) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      let w_y : W := ⟨π y.1 w.1, hW_inv y.1 w⟩
      have hMy : ‖Φ y.1‖ ≤ max MΦ 0 := (hMΦ y (Set.mem_univ _)).trans (le_max_left _ _)
      have hdom : Integrable (fun q : Q ↦ max MΦ 0 *
          ((leftCosetEval Q_sub (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q +
            leftCosetEval Q_sub (fun g ↦ (‖ι w_y g‖ ^ 2 : ℝ)) q) / 2)) μQ :=
        (((hint_sq u).add (hint_sq w_y)).div_const 2).const_mul (max MΦ 0)
      have hpt (q : Q) : ‖F2 (q, y)‖ ≤ max MΦ 0 *
          ((leftCosetEval Q_sub (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q +
            leftCosetEval Q_sub (fun g ↦ (‖ι w_y g‖ ^ 2 : ℝ)) q) / 2) := by
        dsimp only [F2]
        rw [norm_mul, norm_mul, RCLike.norm_conj, hsec_eval (hinv_sq u) q,
          hsec_eval (hinv_sq w_y) q]
        dsimp only [w_y]
        rw [hι_eqv w y.1 (sec q) (hW_inv y.1 w)]
        have ham : ‖ι u (sec q)‖ * ‖ι w (sec q * y.1)‖ ≤
            (‖ι u (sec q)‖ ^ 2 + ‖ι w (sec q * y.1)‖ ^ 2) / 2 := by
          linarith [sq_nonneg (‖ι u (sec q)‖ - ‖ι w (sec q * y.1)‖)]
        exact mul_le_mul hMy ham (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
      have hfib : Integrable (fun q : Q ↦ ‖F2 (q, y)‖) μQ :=
        hdom.mono'
          (hF2_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hpt q)
      calc (∫ q : Q, ‖F2 (q, y)‖ ∂μQ)
          ≤ ∫ q : Q, max MΦ 0 *
              ((leftCosetEval Q_sub (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q +
                leftCosetEval Q_sub (fun g ↦ (‖ι w_y g‖ ^ 2 : ℝ)) q) / 2) ∂μQ :=
            integral_mono_ae hfib hdom (Eventually.of_forall hpt)
        _ = max MΦ 0 * (C * (‖u.1‖ ^ 2 + ‖w.1‖ ^ 2) / 2) := by
            rw [integral_const_mul, integral_div, integral_add (hint_sq u) (hint_sq w_y),
              hl2_sq u, hl2_sq w_y]
            dsimp only [w_y]
            rw [hu.norm_map]
            ring
        _ ≤ max MΦ 0 * (|C| * (‖u.1‖ ^ 2 + ‖w.1‖ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) zero_le_two)
              (le_max_right _ _)
  have hslice_q2 (q : Q) :
      leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u g) * F_ext w.1 g) q =
        ∫ y : Y, F2 (q, y) ∂ν := by
    rw [hsec_eval (hinv_pair w.1) q]
    dsimp only [F_ext]
    rw [adelicExtendedConv_coe_mem, smoothAutomorphicConv_apply,
      integral_eq_tsupportMeasure μG hΦ_supp _ fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport (f := Φ) hh, zero_mul],
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [F2]
      ring)
  rw [funext hslice_q2, ← integral_prod F2 hF2_int, integral_prod_symm F2 hF2_int]
  have hslice_y2 (y : Y) :
      (∫ q : Q, F2 (q, y) ∂μQ) = (C : ℂ) * ⟪u.1, Φ y.1 • π y.1 w.1⟫_ℂ := by
    let w_y : W := ⟨π y.1 w.1, hW_inv y.1 w⟩
    obtain ⟨hinv_uw, _, heq_uw⟩ := integral_sesq_on_submodule Q_sub μQ ι hinv_sq hint_sq hl2_sq
      u w_y
    have heq_q : (fun q : Q ↦ F2 (q, y)) = fun q ↦
        Φ y.1 * leftCosetEval Q_sub (fun g ↦ starRingEnd ℂ (ι u g) * ι w_y g) q :=
      funext fun q ↦ by
        rw [hsec_eval hinv_uw q]
        dsimp only [F2, w_y]
        rw [hι_eqv w y.1 (sec q) (hW_inv y.1 w)]
    rw [heq_q, integral_const_mul, heq_uw, inner_smul_right]
    dsimp only [w_y]
    ring
  rw [integral_congr_ae (Eventually.of_forall hslice_y2), integral_const_mul]
  congr 1
  let vec_y : Y → H := fun y ↦ Φ y.1 • π y.1 w.1
  have hvec_int : Integrable vec_y ν :=
    ((hΦ_cont.comp continuous_subtype_val).smul
      ((hcont w.1).comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace vec_y)
  have hconv_ν : adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp w.1 = ∫ y : Y, vec_y y ∂ν := by
    rw [adelicConvOp_apply]
    exact integral_eq_tsupportMeasure μG hΦ_supp (fun h ↦ Φ h • π h w.1) fun h hh ↦ by
      rw [image_eq_zero_of_notMem_tsupport (f := Φ) hh, zero_smul]
  change _ = ⟪u.1, adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp w.1⟫_ℂ
  rw [hconv_ν]
  simpa only [vec_y, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply] using
    ((innerSL ℂ u.1).restrictScalars ℝ).integral_comp_comm hvec_int

/-- **$\iota$-Compatibility of `adelicExtendedConv`**: whenever $\pi(\Phi) x \in W$ and $\mu_Q$ is
positive on nonempty open sets, $F_{\Phi, x}$ agrees identically with $\iota \langle \pi(\Phi) x,
\dots \rangle$ on all of $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem adelicExtendedConv_eq_iota_of_mem
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F} (hω : ω.shift = 0)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] [Measure.IsOpenPosMeasure μQ] {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    (hι_cont : ∀ w : W, Continuous (ι w))
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    (hz : ∀ (w : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι w g)
    {C : ℝ}
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (hW_dense : Dense (W : Set H))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    (x : H) (hmem : adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x ∈ W)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g =
      ι ⟨adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x, hmem⟩ g := by
  let Q_sub := QuotientHaar.projectiveQuotientSubgroup F n
  let u₀ : W := ⟨adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x, hmem⟩
  let F_x := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x
  let diff : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ := fun g' ↦ F_x g' - ι u₀ g'
  have heqv_F := adelicExtendedConv_automorphic_equivariant μG hW_dense ι hι_cont hγ hz Φ hΦ_cont
    hΦ_supp hbound x
  have hinv_diff : IsLeftSubgroupInvariant Q_sub (fun g' ↦ (‖diff g'‖ ^ 2 : ℝ)) :=
    isLeftInv_normSq_of_equivariant hω
      (fun γ g' ↦ by
        dsimp only [diff, F_x]
        rw [heqv_F.1 γ g', hγ u₀ γ g'])
      (fun z g' ↦ by
        dsimp only [diff, F_x]
        rw [heqv_F.2 z g', hz u₀ z g']
        ring)
  obtain ⟨hint_F, hl2_F⟩ := integral_normSq_adelicExtendedConv μG hω π hunit hcont μQ hW_inv ι
    hι_eqv hι_cont hγ hz hint_sq hl2_sq hW_dense Φ hΦ_cont hΦ_supp hbound x
  change Integrable (leftCosetEval Q_sub (fun g' ↦ (‖F_x g'‖ ^ 2 : ℝ))) μQ at hint_F
  change (∫ q, leftCosetEval Q_sub (fun g' ↦ (‖F_x g'‖ ^ 2 : ℝ)) q ∂μQ) = _ at hl2_F
  obtain ⟨hinv_pair, hint_pair, hl2_pair⟩ := integral_conj_iota_mul_adelicExtendedConv μG hω π
    hunit hcont μQ hW_inv ι hι_eqv hι_cont hγ hz hint_sq hl2_sq hW_dense Φ hΦ_cont hΦ_supp
    hbound u₀ x
  have hinv_F : IsLeftSubgroupInvariant Q_sub (fun g' ↦ (‖F_x g'‖ ^ 2 : ℝ)) :=
    isLeftInv_normSq_of_equivariant hω heqv_F.1 heqv_F.2
  have hinv_u₀ : IsLeftSubgroupInvariant Q_sub (fun g' ↦ (‖ι u₀ g'‖ ^ 2 : ℝ)) :=
    isLeftInv_normSq_of_equivariant hω (hγ u₀) (hz u₀)
  have hnorm_sub (a b : ℂ) :
      (‖a - b‖ ^ 2 : ℝ) = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (starRingEnd ℂ b * a).re := by
    simp_rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hlce_eq : leftCosetEval Q_sub (fun g' ↦ (‖diff g'‖ ^ 2 : ℝ)) = fun q ↦
      leftCosetEval Q_sub (fun g' ↦ (‖F_x g'‖ ^ 2 : ℝ)) q +
        leftCosetEval Q_sub (fun g' ↦ (‖ι u₀ g'‖ ^ 2 : ℝ)) q -
        2 * (leftCosetEval Q_sub (fun g' ↦ starRingEnd ℂ (ι u₀ g') * F_x g') q).re :=
    funext fun q ↦ Quotient.inductionOn q fun g' ↦ by
      rw [leftCosetEval_mk hinv_diff, leftCosetEval_mk hinv_F, leftCosetEval_mk hinv_u₀,
        leftCosetEval_mk hinv_pair]
      exact hnorm_sub (F_x g') (ι u₀ g')
  have hint_re : Integrable (fun q ↦
      (leftCosetEval Q_sub (fun g' ↦ starRingEnd ℂ (ι u₀ g') * F_x g') q).re) μQ :=
    Complex.reCLM.integrable_comp hint_pair
  have hint_u₀ : Integrable (leftCosetEval Q_sub (fun g' ↦ (‖ι u₀ g'‖ ^ 2 : ℝ))) μQ := hint_sq u₀
  have hint_sum12 : Integrable (fun q ↦
      leftCosetEval Q_sub (fun g' ↦ (‖F_x g'‖ ^ 2 : ℝ)) q +
        leftCosetEval Q_sub (fun g' ↦ (‖ι u₀ g'‖ ^ 2 : ℝ)) q) μQ := hint_F.add hint_u₀
  have hint_re2 : Integrable (fun q ↦
      2 * (leftCosetEval Q_sub (fun g' ↦ starRingEnd ℂ (ι u₀ g') * F_x g') q).re) μQ :=
    hint_re.const_mul 2
  have hint_diff : Integrable (leftCosetEval Q_sub (fun g' ↦ (‖diff g'‖ ^ 2 : ℝ))) μQ := by
    rw [hlce_eq]
    exact hint_sum12.sub hint_re2
  have hzero_int : (∫ q, leftCosetEval Q_sub (fun g' ↦ (‖diff g'‖ ^ 2 : ℝ)) q ∂μQ) = 0 := by
    rw [hlce_eq, integral_sub hint_sum12 hint_re2, integral_add hint_F hint_u₀, integral_const_mul]
    have hre_int : (∫ q,
        (leftCosetEval Q_sub (fun g' ↦ starRingEnd ℂ (ι u₀ g') * F_x g') q).re ∂μQ) =
        ((∫ q, leftCosetEval Q_sub (fun g' ↦ starRingEnd ℂ (ι u₀ g') * F_x g') q ∂μQ)).re :=
      Complex.reCLM.integral_comp_comm hint_pair
    rw [hre_int, hl2_F, hl2_sq u₀, hl2_pair]
    dsimp only [u₀]
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x)]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  exact sub_eq_zero.mp (eq_zero_of_integral_normSq_eq_zero Q_sub μQ
    (F_x.continuous.sub (hι_cont u₀)) hinv_diff hint_diff hzero_int g)

/-- **Pointwise Universal Spherical Hecke Eigenvalue Identity for `adelicExtendedConv`**: when
$\Phi$ is left-$K_v$-invariant, the extended Gårding convolution $F_{\Phi, x}$ satisfies the exact
spherical Hecke coset eigenvalue formula at every $g \in \mathrm{GL}_n(\mathbb{A}_F)$ and for
**every** $x \in H$, without assuming $\pi(\Phi) x \in W$. -/
theorem pointwise_sphericalHecke_adelicExtendedConv [μG.IsMulLeftInvariant]
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F} (hω : ω.shift = 0)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] [Measure.IsOpenPosMeasure μQ] {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    (hι_cont : ∀ w : W, Continuous (ι w))
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    (hz : ∀ (w : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι w g)
    {C : ℝ}
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (hW_dense : Dense (W : Set H))
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hscalar : ∀ (y : H)
      (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) y = y)
      (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n,
        ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
            sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
          (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
            (sphericalCosetTerm π (glOfAdicCompletion F n v) y hinv ϖ (k.1 + 1)) =
            (((Ideal.absNorm v.asIdeal : ℂ) ^
              ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
              MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • y)
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    (hΦ_left : ∀ k₀ ∈ localHyperspecialSubgroup F n v, ∀ h,
      Φ ((glOfAdicCompletion F n v k₀)⁻¹ * h) = Φ h)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖)
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (k : Fin n)
    [Fintype (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ (k.1 + 1))]
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Finset.univ.sum (sphericalCosetFun
      (adelicExtendedConv_right_hyperspecial_invariant μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp
        hΦ_left hbound x) ϖ (k.1 + 1) g) =
      (((Ideal.absNorm v.asIdeal : ℂ) ^
        ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
          (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) *
        adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x g := by
  let Q_cos := localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ (k.1 + 1)
  let rep : Q_cos → GL (Fin n) (AdeleRing (𝓞 F) F) :=
    fun q ↦ glOfAdicCompletion F n v
      ((Quotient.out q).1 * fundamentalCoweightDiag (n := n) ϖ (k.1 + 1))
  let eigVal : ℂ := ((Ideal.absNorm v.asIdeal : ℂ) ^
    ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
    MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ)) (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))
  let Ψ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ :=
    fun h ↦ (∑ q : Q_cos, Φ ((rep q)⁻¹ * h)) - eigVal * Φ h
  have hcont_sum : ∀ s : Finset Q_cos,
      Continuous (fun h : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ ∑ q ∈ s, Φ ((rep q)⁻¹ * h)) :=
    fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert q s hqs ih =>
        simp_rw [Finset.sum_insert hqs]
        exact (hΦ_cont.comp (continuous_const_mul (rep q)⁻¹)).add ih
  have hΨ_cont : Continuous Ψ := (hcont_sum Finset.univ).sub (continuous_const.mul hΦ_cont)
  have hΨ_supp : HasCompactSupport Ψ := by
    let K_big : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      (⋃ q ∈ (Finset.univ : Finset Q_cos), Homeomorph.mulLeft (rep q) '' tsupport Φ) ∪ tsupport Φ
    have hK_big_comp : IsCompact K_big :=
      (Finset.univ.finite_toSet.isCompact_biUnion fun q _ ↦
        hΦ_supp.image (Homeomorph.mulLeft (rep q)).continuous).union hΦ_supp
    refine HasCompactSupport.of_support_subset_isCompact hK_big_comp fun h hh ↦ ?_
    by_contra hnot
    refine hh ?_
    dsimp only [Ψ]
    have h0_Φ : Φ h = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hnot (Or.inr ht)
    have h0_sum : (∑ q : Q_cos, Φ ((rep q)⁻¹ * h)) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ image_eq_zero_of_notMem_tsupport fun ht ↦
        hnot (Or.inl (Set.mem_biUnion hq ⟨(rep q)⁻¹ * h, ht, mul_inv_cancel_left (rep q) h⟩))
    rw [h0_sum, h0_Φ, mul_zero, sub_zero]
  have hΨ_sm (w : W) (g' : GL (Fin n) (AdeleRing (𝓞 F) F)) :
      smoothAutomorphicConv μG ι Ψ w g' =
        (∑ q : Q_cos, smoothAutomorphicConv μG ι Φ w (g' * rep q)) -
          eigVal * smoothAutomorphicConv μG ι Φ w g' := by
    have hf_cont : Continuous (fun h ↦ ι w (g' * h)) := (hι_cont w).comp (continuous_const_mul g')
    obtain ⟨hint_s, heq_s⟩ := integrable_sum_leftMul_smul μG Φ hΦ_cont hΦ_supp rep
      (fun h ↦ ι w (g' * h)) hf_cont Finset.univ
    have hint_e : Integrable (fun h ↦ (eigVal * Φ h) * ι w (g' * h)) μG :=
      integrable_smul_of_hasCompactSupport (continuous_const.mul hΦ_cont)
        (IsCompact.of_isClosed_subset hΦ_supp isClosed_closure
          (closure_mono fun _ hh ↦ Function.mem_support.mpr fun h0 ↦ hh (by simp [h0])))
        hf_cont (μG := μG)
    rw [smoothAutomorphicConv_apply]
    dsimp only [Ψ]
    simp_rw [sub_mul, ← smul_eq_mul (a := ∑ q : Q_cos, Φ ((rep q)⁻¹ * _))]
    rw [integral_sub hint_s hint_e, heq_s]
    congr 1
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [smul_eq_mul]
      exact (smoothAutomorphicConv_apply μG ι (fun h ↦ Φ ((rep q)⁻¹ * h)) w g').symm.trans
        (smoothAutomorphicConv_mul_right μG ι Φ w g' (rep q)).symm
    · rw [smoothAutomorphicConv_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  let BΨ : ℝ := ((Fintype.card Q_cos : ℝ) + ‖eigVal‖) * max B 0
  have hbound_Ψ (w : W) (g' : GL (Fin n) (AdeleRing (𝓞 F) F)) :
      ‖smoothAutomorphicConv μG ι Ψ w g'‖ ≤ BΨ * ‖w.1‖ := by
    rw [hΨ_sm w g']
    have h1 : ‖∑ q : Q_cos, smoothAutomorphicConv μG ι Φ w (g' * rep q)‖ ≤
        (Fintype.card Q_cos : ℝ) * (max B 0 * ‖w.1‖) := by
      calc ‖∑ q : Q_cos, smoothAutomorphicConv μG ι Φ w (g' * rep q)‖
          ≤ ∑ q : Q_cos, ‖smoothAutomorphicConv μG ι Φ w (g' * rep q)‖ := norm_sum_le _ _
        _ ≤ ∑ _q : Q_cos, max B 0 * ‖w.1‖ := Finset.sum_le_sum fun q _ ↦
            (hbound w (g' * rep q)).trans
              (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg w.1))
        _ = (Fintype.card Q_cos : ℝ) * (max B 0 * ‖w.1‖) := by simp
    have h2 : ‖eigVal * smoothAutomorphicConv μG ι Φ w g'‖ ≤
        ‖eigVal‖ * (max B 0 * ‖w.1‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hbound w g').trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg w.1)))
        (norm_nonneg _)
    calc ‖(∑ q : Q_cos, smoothAutomorphicConv μG ι Φ w (g' * rep q)) -
            eigVal * smoothAutomorphicConv μG ι Φ w g'‖
        ≤ ‖∑ q : Q_cos, smoothAutomorphicConv μG ι Φ w (g' * rep q)‖ +
            ‖eigVal * smoothAutomorphicConv μG ι Φ w g'‖ := norm_sub_le _ _
      _ ≤ (Fintype.card Q_cos : ℝ) * (max B 0 * ‖w.1‖) + ‖eigVal‖ * (max B 0 * ‖w.1‖) :=
          add_le_add h1 h2
      _ = BΨ * ‖w.1‖ := by
          dsimp only [BΨ]
          ring
  have hΨ_op : adelicConvOp μG π hunit hcont Ψ hΨ_cont hΨ_supp x = 0 := by
    let y₀ := adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp x
    have hy₀_inv := adelicConvOp_hyperspecial_fixed_of_leftInv μG π hunit hcont Φ hΦ_cont hΦ_supp
      hΦ_left x
    obtain ⟨hfin, heig⟩ := hscalar y₀ hy₀_inv ϖ hϖ k
    rw [Subsingleton.elim (@Fintype.ofFinite _ hfin) ‹_›] at heig
    have hsum_op : (∑ q : Q_cos, π (rep q) y₀) = eigVal • y₀ :=
      (Finset.sum_congr rfl fun q _ ↦ (by
        conv_rhs => rw [← Quotient.out_eq q]
        exact (sphericalCosetTerm_mk π (glOfAdicCompletion F n v) y₀ hy₀_inv ϖ (k.1 + 1)
          (Quotient.out q)).symm)).trans heig
    obtain ⟨hint_s, heq_s⟩ := integrable_sum_leftMul_smul μG Φ hΦ_cont hΦ_supp rep
      (fun h ↦ π h x) (hcont x) Finset.univ
    have hint_e : Integrable (fun h ↦ (eigVal * Φ h) • π h x) μG :=
      integrable_smul_of_hasCompactSupport ((continuous_const (y := eigVal)).mul hΦ_cont)
        (IsCompact.of_isClosed_subset hΦ_supp isClosed_closure
          (closure_mono fun _ hh ↦ Function.mem_support.mpr fun h0 ↦ hh (by simp [h0])))
        (hcont x) (μG := μG)
    rw [adelicConvOp_apply]
    dsimp only [Ψ]
    simp_rw [sub_smul]
    rw [integral_sub hint_s hint_e, heq_s]
    have h1 : (∑ q : Q_cos, ∫ h, Φ ((rep q)⁻¹ * h) • π h x ∂μG) = ∑ q : Q_cos, π (rep q) y₀ :=
      Finset.sum_congr rfl fun q _ ↦
        (adelicConvOp_apply μG π hunit hcont (fun h ↦ Φ ((rep q)⁻¹ * h))
          (hΦ_cont.comp (continuous_const_mul (rep q)⁻¹))
          (by simpa only [Function.comp_def, Homeomorph.coe_mulLeft] using
            hΦ_supp.comp_homeomorph (Homeomorph.mulLeft (rep q)⁻¹)) x).symm.trans
          (map_adelicConvOp_eq_leftShift μG π hunit hcont Φ hΦ_cont hΦ_supp (rep q) x).symm
    have h2 : (∫ h, (eigVal * Φ h) • π h x ∂μG) = eigVal • y₀ := by
      simp_rw [mul_smul]
      exact (integral_smul eigVal (fun h ↦ Φ h • π h x)).trans
        (congrArg (eigVal • ·) (adelicConvOp_apply μG π hunit hcont Φ hΦ_cont hΦ_supp x).symm)
    rw [h1, h2, hsum_op, sub_self]
  obtain ⟨hint_ΨQ, hl2_ΨQ⟩ := integral_normSq_adelicExtendedConv μG hω π hunit hcont μQ hW_inv ι
    hι_eqv hι_cont hγ hz hint_sq hl2_sq hW_dense Ψ hΨ_cont hΨ_supp hbound_Ψ x
  rw [hΨ_op, norm_zero, sq, mul_zero, mul_zero] at hl2_ΨQ
  have heqv_Ψ := adelicExtendedConv_automorphic_equivariant μG hW_dense ι hι_cont hγ hz Ψ hΨ_cont
    hΨ_supp hbound_Ψ x
  have hΨ_zero : adelicExtendedConv μG hW_dense ι hι_cont Ψ hΨ_cont hΨ_supp hbound_Ψ x g = 0 :=
    eq_zero_of_integral_normSq_eq_zero (QuotientHaar.projectiveQuotientSubgroup F n) μQ
      (adelicExtendedConv μG hW_dense ι hι_cont Ψ hΨ_cont hΨ_supp hbound_Ψ x).continuous
      (isLeftInv_normSq_of_equivariant hω heqv_Ψ.1 heqv_Ψ.2) hint_ΨQ hl2_ΨQ g
  let F_Φ := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  let F_Ψ := adelicExtendedConv μG hW_dense ι hι_cont Ψ hΨ_cont hΨ_supp hbound_Ψ
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  have hrel : F_Ψ x g = (∑ q : Q_cos, F_Φ x (g * rep q)) - eigVal * F_Φ x g := by
    have hcont_r : Continuous
        (fun y : H ↦ (∑ q : Q_cos, F_Φ y (g * rep q)) - eigVal * F_Φ y g) := by
      have hsum_c : ∀ s : Finset Q_cos, Continuous (fun y : H ↦ ∑ q ∈ s, F_Φ y (g * rep q)) :=
        fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert q s hqs ih =>
            simp_rw [Finset.sum_insert hqs]
            exact (((BoundedContinuousFunction.evalCLM ℂ (g * rep q)).continuous.comp
              F_Φ.continuous)).add ih
      exact (hsum_c Finset.univ).sub
        (continuous_const.mul ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp
          F_Φ.continuous))
    refine hd.induction_on x
      (isClosed_eq ((BoundedContinuousFunction.evalCLM ℂ g).continuous.comp F_Ψ.continuous)
        hcont_r) fun w ↦ ?_
    change F_Ψ w.1 g = (∑ q : Q_cos, F_Φ w.1 (g * rep q)) - eigVal * F_Φ w.1 g
    dsimp only [F_Ψ, F_Φ]
    simp_rw [adelicExtendedConv_coe_mem]
    exact hΨ_sm w g
  have hsum_eq : (∑ q : Q_cos, F_Φ x (g * rep q)) = eigVal * F_Φ x g :=
    sub_eq_zero.mp (hrel.symm.trans hΨ_zero)
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans hsum_eq
  conv_lhs => rw [← Quotient.out_eq q]
  exact sphericalCosetFun_mk _ ϖ (k.1 + 1) g (Quotient.out q)

end AdelicParsevalHecke

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothCuspidal

end PaperLib
