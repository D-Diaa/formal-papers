/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.Probability.EmpiricalProcess.UniformStability

import PaperLib.InformationTheory.FDivergence.MutualInformation
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Mutual Information Data Processing, Xu–Raginsky Decoupling, and Generalization Bounds

This module establishes Markov-kernel and Markov-chain data-processing inequalities for Shannon
mutual information, the Xu–Raginsky decoupling lemma for functions whose centered conditional
slices have sub-Gaussian moment-generating functions, and expected empirical-risk generalization
bounds for i.i.d. samples under bounded loss functions.

## Main results

* `InformationTheory.mutualInfo_parallelComp_le`, `InformationTheory.mutualInfo_kernel_fst_le`,
  `InformationTheory.mutualInfo_kernel_snd_le`: two-sided and coordinate-wise Markov-kernel
  data-processing inequalities for `InformationTheory.mutualInfo`.
* `InformationTheory.mutualInfoRV_le_of_condMutualInfoRV_eq_zero`: Markov-chain data-processing
  inequality $I_P(X; Z) \le I_P(X; Y)$ when $I_P(X; Z \mid Y) = 0$ on standard Borel spaces.
* `InformationTheory.ofReal_sq_integral_sub_le_of_hasSubgaussianMGF`: Xu–Raginsky sub-Gaussian
  decoupling inequality bounding the squared expectation discrepancy between a joint probability
  measure and its marginal product via `InformationTheory.mutualInfo`.
* `InformationTheory.ofReal_sq_integral_empiricalRisk_sub_le`,
  `InformationTheory.abs_integral_empiricalRisk_sub_le_sqrt_mutualInfo_of_mem_Icc`,
  `InformationTheory.abs_integral_empiricalRisk_sub_le_sqrt_mutualInfo`,
  `InformationTheory.abs_integral_empiricalRisk_sub_le_sqrt_two_div_mutualInfo`,
  `InformationTheory.abs_integral_empiricalRisk_sub_le_sqrt_mutualInfoRV_of_mem_Icc`,
  `InformationTheory.abs_integral_empiricalRisk_sub_le_sqrt_mutualInfoRV`: i.i.d. bounded-loss
  empirical-risk generalization bounds in joint-measure and random-variable form.

## References

* A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning
  algorithms*, Adv. Neural Inf. Process. Syst. (NeurIPS) 30 (2017),
  doi:10.48550/arxiv.1705.07809.
* D. Russo and J. Zou, *How Much Does Your Data Exploration Overfit? Controlling Bias via
  Information Usage*, IEEE Trans. Inform. Theory **66** (2020), no. 1, 302–323,
  doi:10.1109/tit.2019.2945779.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford University Press, 2013,
  doi:10.1093/acprof:oso/9780199535255.001.0001.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.

## Tags

mutual information, data processing inequality, Xu-Raginsky decoupling, generalization bound,
sub-Gaussian, Donsker-Varadhan
-/

public section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace InformationTheory

/-! ### Markov-kernel and Markov-chain data-processing inequalities -/

section DataProcessing

variable {α β γ δ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSpace Ω]

/-- **Two-sided Markov-kernel data-processing inequality** for mutual information: pushing a joint
probability measure `ρ` forward through a parallel product `κ₁ ∥ₖ κ₂` of Markov kernels cannot
increase `mutualInfo`. -/
theorem mutualInfo_parallelComp_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (κ₁ : Kernel α γ) [IsMarkovKernel κ₁] (κ₂ : Kernel β δ) [IsMarkovKernel κ₂] :
    mutualInfo ((κ₁ ∥ₖ κ₂) ∘ₘ ρ) ≤ mutualInfo ρ := by
  rw [← fMutualInfo_mul_log, ← fMutualInfo_mul_log]
  exact fMutualInfo_parallelComp_le
    (Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))
    (by simp) ρ κ₁ κ₂

/-- **Left-coordinate Markov-kernel data-processing inequality** for mutual information. -/
theorem mutualInfo_kernel_fst_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (κ : Kernel α γ) [IsMarkovKernel κ] :
    mutualInfo ((κ ∥ₖ Kernel.id) ∘ₘ ρ) ≤ mutualInfo ρ :=
  mutualInfo_parallelComp_le ρ κ Kernel.id

/-- **Right-coordinate Markov-kernel data-processing inequality** for mutual information. -/
theorem mutualInfo_kernel_snd_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (κ : Kernel β δ) [IsMarkovKernel κ] :
    mutualInfo ((Kernel.id ∥ₖ κ) ∘ₘ ρ) ≤ mutualInfo ρ :=
  mutualInfo_parallelComp_le ρ Kernel.id κ

/-- **Markov-chain data-processing inequality** for random-variable mutual information on standard
Borel nonempty codomains: if $I_P(X; Z \mid Y) = 0$, then $I_P(X; Z) \le I_P(X; Y)$. -/
theorem mutualInfoRV_le_of_condMutualInfoRV_eq_zero
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hmarkov : condMutualInfoRV X Z Y P = 0) :
    mutualInfoRV X Z P ≤ mutualInfoRV X Y P := by
  have hproj : mutualInfoRV X Z P ≤ mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P :=
    mutualInfoRV_comp_le hX (hZ.prodMk hY) measurable_id measurable_fst
  rw [mutualInfoRV_prod_right_eq_add hX hZ hY, hmarkov, add_zero] at hproj
  exact hproj

end DataProcessing

/-! ### Xu–Raginsky sub-Gaussian decoupling inequality -/

section Decoupling

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma integrable_exp_mul_sub_prod
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {f : α × β → ℝ} (hf : Measurable f) {c : ℝ≥0}
    (hsg : ∀ b : β, HasSubgaussianMGF (fun a ↦ f (a, b) - ∫ a', f (a', b) ∂ρ.fst) c ρ.fst)
    (t : ℝ) :
    Integrable (fun p : α × β ↦ Real.exp (t * (f p - ∫ a', f (a', p.2) ∂ρ.fst)))
      (ρ.fst.prod ρ.snd) ∧
      ∫ p : α × β, Real.exp (t * (f p - ∫ a', f (a', p.2) ∂ρ.fst)) ∂(ρ.fst.prod ρ.snd) ≤
        Real.exp ((c : ℝ) * t ^ 2 / 2) := by
  let m : β → ℝ := fun b ↦ ∫ a', f (a', b) ∂ρ.fst
  let g : α × β → ℝ := fun p ↦ Real.exp (t * (f p - m p.2))
  have hm_sm : StronglyMeasurable m := hf.stronglyMeasurable.integral_prod_left'
  have hg_sm : StronglyMeasurable g :=
    (measurable_const.mul (hf.sub (hm_sm.measurable.comp measurable_snd))).exp.stronglyMeasurable
  have hg_slice : ∀ b : β, Integrable (fun a ↦ g (a, b)) ρ.fst :=
    fun b ↦ (hsg b).integrable_exp_mul t
  have hg_norm_le : ∀ b : β,
      ∫ a, ‖g (a, b)‖ ∂ρ.fst ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := by
    intro b
    have hpos : ∀ a, ‖g (a, b)‖ = g (a, b) :=
      fun a ↦ Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hpos]
    exact (hsg b).mgf_le t
  have hg_norm_int : Integrable (fun b ↦ ∫ a, ‖g (a, b)‖ ∂ρ.fst) ρ.snd := by
    refine .of_bound (hg_sm.norm.integral_prod_left' (μ := ρ.fst)).aestronglyMeasurable
      (Real.exp ((c : ℝ) * t ^ 2 / 2)) (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hg_norm_le b
  have hg_int : Integrable g (ρ.fst.prod ρ.snd) :=
    (integrable_prod_iff' hg_sm.aestronglyMeasurable).mpr ⟨ae_of_all _ hg_slice, hg_norm_int⟩
  refine ⟨hg_int, ?_⟩
  rw [integral_prod_symm _ hg_int]
  calc
    ∫ b, ∫ a, g (a, b) ∂ρ.fst ∂ρ.snd
        ≤ ∫ _ : β, Real.exp ((c : ℝ) * t ^ 2 / 2) ∂ρ.snd := by
      refine integral_mono ?_ (integrable_const _) (fun b ↦ ?_)
      · refine hg_norm_int.congr (ae_of_all _ fun b ↦ ?_)
        exact integral_congr_ae (ae_of_all _ fun a ↦ Real.norm_of_nonneg (Real.exp_nonneg _))
      · exact (hsg b).mgf_le t
    _ = Real.exp ((c : ℝ) * t ^ 2 / 2) := by simp

private lemma abs_le_sqrt_toReal_of_ofReal_sq_le {Δ C : ℝ} {μ : ℝ≥0∞} (hC : 0 ≤ C)
    (hμ : μ ≠ ⊤) (hle : ENNReal.ofReal (Δ ^ 2) ≤ ENNReal.ofReal C * μ) :
    |Δ| ≤ Real.sqrt (C * μ.toReal) := by
  have hrhs_nonneg : 0 ≤ C * μ.toReal := mul_nonneg hC ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hμ, ← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff hrhs_nonneg] at hle
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- **Xu–Raginsky decoupling lemma** (extended-nonnegative squared form): if `f : α × β → ℝ` is
measurable and integrable under both a joint probability measure `ρ` and the marginal product
`ρ.fst.prod ρ.snd`, and every centered `α`-slice `a ↦ f (a, b) - ∫ a', f (a', b) ∂ρ.fst` has
`c`-sub-Gaussian moment-generating function under `ρ.fst`, then
`(∫ f dρ - ∫ f d(ρ.fst × ρ.snd)) ^ 2 ≤ 2 * c * mutualInfo ρ` whenever `0 < c ∨ mutualInfo ρ ≠ ⊤`.
The guard `0 < c ∨ mutualInfo ρ ≠ ⊤` excludes the `0 * ⊤ = 0` degeneracy in `ℝ≥0∞`. -/
theorem ofReal_sq_integral_sub_le_of_hasSubgaussianMGF (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] {f : α × β → ℝ} (hf : Measurable f)
    (hInt₁ : Integrable f ρ) (hInt₂ : Integrable f (ρ.fst.prod ρ.snd)) {c : ℝ≥0}
    (hsg : ∀ b : β, HasSubgaussianMGF (fun a ↦ f (a, b) - ∫ a', f (a', b) ∂ρ.fst) c ρ.fst)
    (hc : 0 < c ∨ mutualInfo ρ ≠ ⊤) :
    ENNReal.ofReal ((∫ p, f p ∂ρ - ∫ p, f p ∂(ρ.fst.prod ρ.snd)) ^ 2) ≤
      2 * (c : ℝ≥0∞) * mutualInfo ρ := by
  by_cases hfin : mutualInfo ρ = ⊤
  · -- Step 1: When `mutualInfo ρ = ⊤`, `0 < c` forces `2 * c * ⊤ = ⊤`.
    have hc_pos : 0 < c := hc.resolve_right (not_not.mpr hfin)
    have h2c : (2 : ℝ≥0∞) * (c : ℝ≥0∞) ≠ 0 := by
      simp [hc_pos.ne']
    rw [hfin, ENNReal.mul_top h2c]
    exact le_top
  · -- Step 2: Apply Donsker–Varadhan to `t * (f x y - m y)` against the slice sub-Gaussian bound.
    let m : β → ℝ := fun b ↦ ∫ a', f (a', b) ∂ρ.fst
    let g : α × β → ℝ := fun p ↦ f p - m p.2
    let Δ : ℝ := ∫ p, f p ∂ρ - ∫ p, f p ∂(ρ.fst.prod ρ.snd)
    have hm_sm : StronglyMeasurable m := hf.stronglyMeasurable.integral_prod_left'
    have hm_int_snd : Integrable m ρ.snd := hInt₂.integral_prod_right
    have hm_int_rho : Integrable (fun p : α × β ↦ m p.2) ρ :=
      (integrable_map_measure hm_sm.aestronglyMeasurable measurable_snd.aemeasurable).mp hm_int_snd
    have hg_int_rho : Integrable g ρ := hInt₁.sub hm_int_rho
    have hm_int_eq : ∫ p : α × β, m p.2 ∂ρ = ∫ p : α × β, f p ∂(ρ.fst.prod ρ.snd) := by
      calc
        ∫ p : α × β, m p.2 ∂ρ = ∫ b, m b ∂ρ.snd := by
          rw [Measure.snd, integral_map measurable_snd.aemeasurable hm_sm.aestronglyMeasurable]
        _ = ∫ p : α × β, f p ∂(ρ.fst.prod ρ.snd) := (integral_prod_symm f hInt₂).symm
    have hg_int_val : ∫ p, g p ∂ρ = Δ := by
      rw [integral_sub hInt₁ hm_int_rho, hm_int_eq]
    have hdv_bound : ∀ t : ℝ, t * Δ - (c : ℝ) * t ^ 2 / 2 ≤ (mutualInfo ρ).toReal := by
      intro t
      obtain ⟨hexp_int, hexp_le⟩ := integrable_exp_mul_sub_prod ρ hf hsg t
      have hexp_pos : 0 < ∫ p : α × β, Real.exp (t * g p) ∂(ρ.fst.prod ρ.snd) :=
        integral_exp_pos hexp_int
      have hdv_enn :
          ENNReal.ofReal
              (∫ p, t * g p ∂ρ - Real.log (∫ p, Real.exp (t * g p) ∂(ρ.fst.prod ρ.snd))) ≤
            mutualInfo ρ := by
        rw [mutualInfo_def]
        exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
          (hg_int_rho.const_mul t) hexp_int
      have hdv_real :
          ∫ p, t * g p ∂ρ - Real.log (∫ p, Real.exp (t * g p) ∂(ρ.fst.prod ρ.snd)) ≤
            (mutualInfo ρ).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hfin).mp hdv_enn
      have hlog_le :
          Real.log (∫ p, Real.exp (t * g p) ∂(ρ.fst.prod ρ.snd)) ≤ (c : ℝ) * t ^ 2 / 2 := by
        calc
          Real.log (∫ p, Real.exp (t * g p) ∂(ρ.fst.prod ρ.snd))
              ≤ Real.log (Real.exp ((c : ℝ) * t ^ 2 / 2)) :=
            Real.log_le_log hexp_pos hexp_le
          _ = (c : ℝ) * t ^ 2 / 2 := Real.log_exp _
      have htg_eq : ∫ p, t * g p ∂ρ = t * Δ := by
        rw [integral_const_mul, hg_int_val]
      linarith
    -- Step 3: Optimize the quadratic in `t` (`c = 0` forces `Δ = 0`; `c > 0` uses `t = Δ / c`).
    rcases eq_or_ne c 0 with rfl | hc0
    · have hΔ0 : Δ = 0 := by
        by_contra hne
        have hbad := hdv_bound (((mutualInfo ρ).toReal + 1) / Δ)
        have hmul : (((mutualInfo ρ).toReal + 1) / Δ) * Δ = (mutualInfo ρ).toReal + 1 :=
          div_mul_cancel₀ _ hne
        simp only [NNReal.coe_zero, zero_mul, zero_div, sub_zero] at hbad
        linarith
      simp [Δ, hΔ0]
    · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
      have hquad := hdv_bound (Δ / (c : ℝ))
      have hcalc : (Δ / (c : ℝ)) * Δ - (c : ℝ) * (Δ / (c : ℝ)) ^ 2 / 2 =
          Δ ^ 2 / (2 * (c : ℝ)) := by
        field_simp
        ring
      rw [hcalc, div_le_iff₀ (mul_pos two_pos hc_pos)] at hquad
      have hsq : Δ ^ 2 ≤ 2 * (c : ℝ) * (mutualInfo ρ).toReal := by linarith
      calc
        ENNReal.ofReal (Δ ^ 2)
            ≤ ENNReal.ofReal (2 * (c : ℝ) * (mutualInfo ρ).toReal) :=
          ENNReal.ofReal_le_ofReal hsq
        _ = 2 * (c : ℝ≥0∞) * mutualInfo ρ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hfin]

end Decoupling

/-! ### I.i.d. bounded-loss empirical-risk generalization bounds -/

section BoundedLossGeneralization

private lemma le_of_forall_mem_Icc {Z H : Type*} [Nonempty Z] [Nonempty H]
    {ℓ : H → Z → ℝ} {a b : ℝ} (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b) : a ≤ b := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  obtain ⟨w₀⟩ := ‹Nonempty H›
  exact (hbd w₀ z₀).1.trans (hbd w₀ z₀).2

private lemma measurable_empiricalRisk_prod {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    {m : ℕ} {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (fun p : (Fin m → Z) × H ↦ empiricalRisk ℓ p.2 p.1) := by
  have heq : (fun p : (Fin m → Z) × H ↦ empiricalRisk ℓ p.2 p.1) =
      fun p ↦ ((Fintype.card (Fin m) : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, ℓ p.2 (p.1 i) := by
    ext p
    exact empiricalRisk_apply ℓ p.2 p.1
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

private lemma empiricalRisk_mem_Icc {Z H : Type*} {m : ℕ} (hm : 0 < m)
    {ℓ : H → Z → ℝ} {a b : ℝ} (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b) (w : H) (s : Fin m → Z) :
    empiricalRisk ℓ w s ∈ Set.Icc a b := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [empiricalRisk_apply, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · have hsum : (m : ℝ) * a ≤ ∑ i : Fin m, ℓ w (s i) := by
      calc
        (m : ℝ) * a = ∑ _ : Fin m, a := by simp
        _ ≤ ∑ i : Fin m, ℓ w (s i) := Finset.sum_le_sum fun i _ ↦ (hbd w (s i)).1
    calc
      a = (m : ℝ)⁻¹ * ((m : ℝ) * a) := by
        rw [← mul_assoc, inv_mul_cancel₀ hm_real.ne', one_mul]
      _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ℓ w (s i) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_real.le)
  · have hsum : ∑ i : Fin m, ℓ w (s i) ≤ (m : ℝ) * b := by
      calc
        ∑ i : Fin m, ℓ w (s i) ≤ ∑ _ : Fin m, b := Finset.sum_le_sum fun i _ ↦ (hbd w (s i)).2
        _ = (m : ℝ) * b := by simp
    calc
      (m : ℝ)⁻¹ * ∑ i : Fin m, ℓ w (s i) ≤ (m : ℝ)⁻¹ * ((m : ℝ) * b) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_real.le)
      _ = b := by rw [← mul_assoc, inv_mul_cancel₀ hm_real.ne', one_mul]

private lemma norm_le_max_abs_of_mem_Icc {x a b : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖x‖ ≤ max |a| |b| := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hx.1),
    hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

private lemma stronglyMeasurable_populationRisk {Z H : Type*}
    [MeasurableSpace Z] [MeasurableSpace H] (ν : Measure Z) [SFinite ν] {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) :
    StronglyMeasurable (populationRisk ν ℓ) := by
  simpa [populationRisk_def] using hℓ.stronglyMeasurable.integral_prod_right

private lemma integrable_loss_of_mem_Icc {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    (ν : Measure Z) [IsFiniteMeasure ν] {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {a b : ℝ} (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b)
    (w : H) :
    Integrable (ℓ w) ν :=
  .of_bound (hℓ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (max |a| |b|) (ae_of_all _ fun z ↦ norm_le_max_abs_of_mem_Icc (hbd w z))

private lemma hasSubgaussianMGF_empiricalRisk_sub_populationRisk {Z H : Type*}
    [MeasurableSpace Z] [MeasurableSpace H] {m : ℕ} (hm : 0 < m)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) {a b : ℝ}
    (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b) (w : H) :
    HasSubgaussianMGF
      (fun s : Fin m → Z ↦
        empiricalRisk ℓ w s - ∫ s', empiricalRisk ℓ w s' ∂(Measure.pi fun _ : Fin m ↦ ν))
      ((‖b - a‖₊ / 2) ^ 2 / (m : ℝ≥0)) (Measure.pi fun _ : Fin m ↦ ν) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let piMeas : Measure (Fin m → Z) := Measure.pi fun _ : Fin m ↦ ν
  have hℓw_meas : Measurable (ℓ w) := hℓ.comp (measurable_const.prodMk measurable_id)
  have hℓw_int : Integrable (ℓ w) ν := integrable_loss_of_mem_Icc ν hℓ hbd w
  have hint_eq : ∫ s', empiricalRisk ℓ w s' ∂piMeas = ∫ z, ℓ w z ∂ν := by
    simp_rw [empiricalRisk_eq_empiricalExpectation]
    exact integral_empiricalExpectation_pi hℓw_int
  have hsingle : HasSubgaussianMGF (fun z ↦ ℓ w z - ∫ z', ℓ w z' ∂ν)
      ((‖b - a‖₊ / 2) ^ 2) ν :=
    hasSubgaussianMGF_of_mem_Icc hℓw_meas.aemeasurable (ae_of_all _ fun z ↦ hbd w z)
  have hcoord : ∀ i : Fin m,
      HasSubgaussianMGF (fun s : Fin m → Z ↦ ℓ w (s i) - ∫ z', ℓ w z' ∂ν)
        ((‖b - a‖₊ / 2) ^ 2) piMeas := fun i ↦
    HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
      (by rwa [(measurePreserving_eval (fun _ : Fin m ↦ ν) i).map_eq])
  have hind : iIndepFun (fun (i : Fin m) (s : Fin m → Z) ↦ ℓ w (s i) - ∫ z', ℓ w z' ∂ν) piMeas :=
    iIndepFun_pi fun _ ↦ (hℓw_meas.sub measurable_const).aemeasurable
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ)
    (c := fun _ : Fin m ↦ (‖b - a‖₊ / 2) ^ 2) (fun i _ ↦ hcoord i)
  have hscaled := hsum.const_mul ((m : ℝ)⁻¹)
  have hscaled' :
      HasSubgaussianMGF (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (ℓ w (ω i) - ∫ z', ℓ w z' ∂ν))
        ((‖b - a‖₊ / 2) ^ 2 / (m : ℝ≥0)) piMeas := by
    convert hscaled using 2
    apply NNReal.coe_injective
    change (((‖b - a‖₊ / 2) ^ 2 / (m : ℝ≥0) : ℝ≥0) : ℝ) =
      ((NNReal.mk (((m : ℝ)⁻¹) ^ 2) (sq_nonneg ((m : ℝ)⁻¹)) *
        ∑ _ : Fin m, (‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_mul,
      NNReal.coe_mk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine hscaled'.congr (ae_of_all _ fun s ↦ ?_)
  dsimp only
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [hint_eq, empiricalRisk_apply, Fintype.card_fin, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]

/-- **Xu–Raginsky bounded-loss generalization bound** (extended-nonnegative squared form): for an
i.i.d. sample of size `m > 0` from `ν`, a joint probability law `ρ` on `(Fin m → Z) × H` with
first marginal `Measure.pi (fun _ : Fin m ↦ ν)`, and a jointly measurable loss `ℓ : H → Z → ℝ`
bounded in `Set.Icc a b`,
`ENNReal.ofReal ((∫ p, populationRisk ν ℓ p.2 ∂ρ - ∫ p, empiricalRisk ℓ p.2 p.1 ∂ρ) ^ 2) ≤`
`ENNReal.ofReal ((b - a) ^ 2 / (2 * (m : ℝ))) * mutualInfo ρ`. -/
theorem ofReal_sq_integral_empiricalRisk_sub_le {Z H : Type*}
    [MeasurableSpace Z] [MeasurableSpace H] {m : ℕ} (hm : 0 < m)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (ρ : Measure ((Fin m → Z) × H)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi (fun _ : Fin m ↦ ν))
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {a b : ℝ} (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b) :
    ENNReal.ofReal
        ((∫ p, populationRisk ν ℓ p.2 ∂ρ - ∫ p, empiricalRisk ℓ p.2 p.1 ∂ρ) ^ 2) ≤
      ENNReal.ofReal ((b - a) ^ 2 / (2 * (m : ℝ))) * mutualInfo ρ := by
  have : Nonempty Z := Measure.nonempty_of_neZero ν
  have : Nonempty ((Fin m → Z) × H) := Measure.nonempty_of_neZero ρ
  have : Nonempty H := ⟨(Classical.arbitrary ((Fin m → Z) × H)).2⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hab : a ≤ b := le_of_forall_mem_Icc hbd
  rcases hab.eq_or_lt with rfl | hab_lt
  · -- Step 1: Degenerate case `a = b`, where `ℓ` is constant and both risks equal `a`.
    have hℓ_const : ∀ w z, ℓ w z = a := fun w z ↦ le_antisymm (hbd w z).2 (hbd w z).1
    have hpop : ∀ w : H, populationRisk ν ℓ w = a := fun w ↦ by
      rw [populationRisk_apply]
      simp [hℓ_const]
    have hemp : ∀ p : (Fin m → Z) × H, empiricalRisk ℓ p.2 p.1 = a := fun p ↦ by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      rw [empiricalRisk_apply, Fintype.card_fin]
      simp [hℓ_const, ← mul_assoc, inv_mul_cancel₀ hm_ne]
    simp_rw [hpop, hemp]
    simp
  · -- Step 2: Non-degenerate case `a < b`; verify integrability and slice sub-Gaussianity.
    let f : (Fin m → Z) × H → ℝ := fun p ↦ empiricalRisk ℓ p.2 p.1
    have hf_meas : Measurable f := measurable_empiricalRisk_prod hℓ
    have hf_bound : ∀ p : (Fin m → Z) × H, ‖f p‖ ≤ max |a| |b| := fun p ↦
      norm_le_max_abs_of_mem_Icc (empiricalRisk_mem_Icc hm hbd p.2 p.1)
    have hInt₁ : Integrable f ρ :=
      .of_bound hf_meas.aestronglyMeasurable (max |a| |b|) (ae_of_all _ hf_bound)
    have hInt₂ : Integrable f (ρ.fst.prod ρ.snd) :=
      .of_bound hf_meas.aestronglyMeasurable (max |a| |b|) (ae_of_all _ hf_bound)
    let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2 / (m : ℝ≥0)
    have hc_pos : 0 < c := by
      have hba : 0 < ‖b - a‖₊ := by
        rw [← NNReal.coe_pos, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab_lt)]
        exact sub_pos.mpr hab_lt
      positivity
    have hsg : ∀ w : H,
        HasSubgaussianMGF (fun s ↦ f (s, w) - ∫ s', f (s', w) ∂ρ.fst) c ρ.fst := by
      intro w
      rw [hfst]
      exact hasSubgaussianMGF_empiricalRisk_sub_populationRisk hm ν hℓ hbd w
    -- Step 3: Apply Xu–Raginsky decoupling and identify the product integral with `populationRisk`.
    have hdec := ofReal_sq_integral_sub_le_of_hasSubgaussianMGF ρ hf_meas hInt₁ hInt₂ hsg
      (Or.inl hc_pos)
    have hpop_sm : StronglyMeasurable (populationRisk ν ℓ) :=
      stronglyMeasurable_populationRisk ν hℓ
    have hprod_eq :
        ∫ p, f p ∂(ρ.fst.prod ρ.snd) = ∫ p, populationRisk ν ℓ p.2 ∂ρ := by
      rw [integral_prod_symm _ hInt₂]
      have hslice : ∀ w : H, ∫ s, f (s, w) ∂ρ.fst = populationRisk ν ℓ w := by
        intro w
        rw [hfst, populationRisk_apply]
        dsimp [f]
        simp_rw [empiricalRisk_eq_empiricalExpectation]
        exact integral_empiricalExpectation_pi (integrable_loss_of_mem_Icc ν hℓ hbd w)
      simp_rw [hslice]
      rw [Measure.snd, integral_map measurable_snd.aemeasurable hpop_sm.aestronglyMeasurable]
    have h2c_eq :
        (2 : ℝ≥0∞) * (c : ℝ≥0∞) = ENNReal.ofReal ((b - a) ^ 2 / (2 * (m : ℝ))) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hc_real : 2 * (c : ℝ) = (b - a) ^ 2 / (2 * (m : ℝ)) := by
        simp only [c, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
          coe_nnNorm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab_lt)]
        field_simp
      rw [← hc_real, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_coe_nnreal]
    rw [hprod_eq, sub_sq_comm] at hdec
    rwa [← h2c_eq]

/-- **Xu–Raginsky bounded-loss generalization bound** (square-root real form for losses taking
values in `Set.Icc a b`): under finite mutual information `mutualInfo ρ ≠ ⊤`,
`|∫ p, populationRisk ν ℓ p.2 ∂ρ - ∫ p, empiricalRisk ℓ p.2 p.1 ∂ρ| ≤`
`√((b - a) ^ 2 / (2 * m) * (mutualInfo ρ).toReal)`. -/
theorem abs_integral_empiricalRisk_sub_le_sqrt_mutualInfo_of_mem_Icc {Z H : Type*}
    [MeasurableSpace Z] [MeasurableSpace H] {m : ℕ} (hm : 0 < m)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (ρ : Measure ((Fin m → Z) × H)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi (fun _ : Fin m ↦ ν))
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {a b : ℝ} (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b)
    (hfin : mutualInfo ρ ≠ ⊤) :
    |∫ p, populationRisk ν ℓ p.2 ∂ρ - ∫ p, empiricalRisk ℓ p.2 p.1 ∂ρ| ≤
      Real.sqrt ((b - a) ^ 2 / (2 * (m : ℝ)) * (mutualInfo ρ).toReal) :=
  abs_le_sqrt_toReal_of_ofReal_sq_le (by positivity) hfin
    (ofReal_sq_integral_empiricalRisk_sub_le hm ν ρ hfst hℓ hbd)

/-- **Xu–Raginsky bounded-loss generalization bound** for `[0, 1]`-valued losses:
`|∫ p, populationRisk ν ℓ p.2 ∂ρ - ∫ p, empiricalRisk ℓ p.2 p.1 ∂ρ| ≤`
`√(1 / (2 * m) * (mutualInfo ρ).toReal)`. -/
theorem abs_integral_empiricalRisk_sub_le_sqrt_mutualInfo {Z H : Type*}
    [MeasurableSpace Z] [MeasurableSpace H] {m : ℕ} (hm : 0 < m)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (ρ : Measure ((Fin m → Z) × H)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi (fun _ : Fin m ↦ ν))
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hbd : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hfin : mutualInfo ρ ≠ ⊤) :
    |∫ p, populationRisk ν ℓ p.2 ∂ρ - ∫ p, empiricalRisk ℓ p.2 p.1 ∂ρ| ≤
      Real.sqrt (1 / (2 * (m : ℝ)) * (mutualInfo ρ).toReal) := by
  simpa using abs_integral_empiricalRisk_sub_le_sqrt_mutualInfo_of_mem_Icc hm ν ρ hfst hℓ hbd hfin

/-- **Weakened `√(2 / m · I)` generalization corollary** for `[0, 1]`-valued losses. -/
theorem abs_integral_empiricalRisk_sub_le_sqrt_two_div_mutualInfo {Z H : Type*}
    [MeasurableSpace Z] [MeasurableSpace H] {m : ℕ} (hm : 0 < m)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (ρ : Measure ((Fin m → Z) × H)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi (fun _ : Fin m ↦ ν))
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hbd : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hfin : mutualInfo ρ ≠ ⊤) :
    |∫ p, populationRisk ν ℓ p.2 ∂ρ - ∫ p, empiricalRisk ℓ p.2 p.1 ∂ρ| ≤
      Real.sqrt (2 / (m : ℝ) * (mutualInfo ρ).toReal) := by
  refine (abs_integral_empiricalRisk_sub_le_sqrt_mutualInfo hm ν ρ hfst hℓ hbd hfin).trans ?_
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_le_div_iff₀ (by positivity) hm_pos]
  linarith

/-- **Random-variable form of the Xu–Raginsky bounded-loss generalization bound** for losses
taking values in `Set.Icc a b`: for an i.i.d. sample `S : Ω → Fin m → Z` with law
`Measure.pi (fun _ : Fin m ↦ ν)` and a hypothesis `W : Ω → H` on `(Ω, P)` with
`mutualInfoRV S W P ≠ ⊤`,
`|∫ ω, populationRisk ν ℓ (W ω) ∂P - ∫ ω, empiricalRisk ℓ (W ω) (S ω) ∂P| ≤`
`√((b - a) ^ 2 / (2 * m) * (mutualInfoRV S W P).toReal)`. -/
theorem abs_integral_empiricalRisk_sub_le_sqrt_mutualInfoRV_of_mem_Icc {Ω Z H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace H]
    {m : ℕ} (hm : 0 < m) (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    {S : Ω → (Fin m → Z)} {W : Ω → H} (hS : AEMeasurable S P) (hW : AEMeasurable W P)
    (hS_law : P.map S = Measure.pi (fun _ : Fin m ↦ ν))
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {a b : ℝ} (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b)
    (hfin : mutualInfoRV S W P ≠ ⊤) :
    |∫ ω, populationRisk ν ℓ (W ω) ∂P - ∫ ω, empiricalRisk ℓ (W ω) (S ω) ∂P| ≤
      Real.sqrt ((b - a) ^ 2 / (2 * (m : ℝ)) * (mutualInfoRV S W P).toReal) := by
  let ρ : Measure ((Fin m → Z) × H) := P.map fun ω ↦ (S ω, W ω)
  have hSW : AEMeasurable (fun ω ↦ (S ω, W ω)) P := hS.prodMk hW
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hSW MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfst : ρ.fst = Measure.pi (fun _ : Fin m ↦ ν) := by
    rw [Measure.fst_map_prodMk₀ hS hW, hS_law]
  have hpop_sm : StronglyMeasurable (fun p : (Fin m → Z) × H ↦ populationRisk ν ℓ p.2) :=
    (stronglyMeasurable_populationRisk ν hℓ).comp_measurable measurable_snd
  have hemp_sm : StronglyMeasurable (fun p : (Fin m → Z) × H ↦ empiricalRisk ℓ p.2 p.1) :=
    (measurable_empiricalRisk_prod hℓ).stronglyMeasurable
  have hpop_int :
      ∫ ω, populationRisk ν ℓ (W ω) ∂P = ∫ p, populationRisk ν ℓ p.2 ∂ρ :=
    (integral_map hSW hpop_sm.aestronglyMeasurable).symm
  have hemp_int :
      ∫ ω, empiricalRisk ℓ (W ω) (S ω) ∂P = ∫ p, empiricalRisk ℓ p.2 p.1 ∂ρ :=
    (integral_map hSW hemp_sm.aestronglyMeasurable).symm
  rw [hpop_int, hemp_int, mutualInfoRV_def]
  exact abs_integral_empiricalRisk_sub_le_sqrt_mutualInfo_of_mem_Icc hm ν ρ hfst hℓ hbd
    (mutualInfoRV_def S W P ▸ hfin)

/-- **Random-variable form of the Xu–Raginsky bounded-loss generalization bound** for `[0, 1]`
losses. -/
theorem abs_integral_empiricalRisk_sub_le_sqrt_mutualInfoRV {Ω Z H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace H]
    {m : ℕ} (hm : 0 < m) (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    {S : Ω → (Fin m → Z)} {W : Ω → H} (hS : AEMeasurable S P) (hW : AEMeasurable W P)
    (hS_law : P.map S = Measure.pi (fun _ : Fin m ↦ ν))
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hbd : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    (hfin : mutualInfoRV S W P ≠ ⊤) :
    |∫ ω, populationRisk ν ℓ (W ω) ∂P - ∫ ω, empiricalRisk ℓ (W ω) (S ω) ∂P| ≤
      Real.sqrt (1 / (2 * (m : ℝ)) * (mutualInfoRV S W P).toReal) := by
  simpa using abs_integral_empiricalRisk_sub_le_sqrt_mutualInfoRV_of_mem_Icc
    hm P ν hS hW hS_law hℓ hbd hfin

end BoundedLossGeneralization

end InformationTheory
