/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Asymptotic.TwoSample.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.TwoSample.Cairoli
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Moments.Chebyshev

/-!
# Two-Sample $U$-Statistics: Fixed-Ratio Central Limit Theorem

Two-sample Hoeffding $U$-statistic central limit theorem under fixed sample allocation ratio
$m_i / (m_i + n_i) \to \lambda \in (0, 1)$, together with nondegenerate and strictly degenerate
uniform-measure examples on $(\mathbb{R}, \mathrm{Unif}([0, 1]))$, proved under standard Lean
axioms.

## Main results

* `PaperLib.Statistics.Asymptotic.tendstoInDistribution_twoSampleUStat`:
  $\sqrt{m_i + n_i}\,(U_{m_i, n_i}(h; X, Y) - \Delta) \xrightarrow{d}
  \mathcal{N}(0, \mathrm{Var}(\varphi_1) / \lambda + \mathrm{Var}(\varphi_2) / (1 - \lambda))$.

## References

* [A. W. van der Vaart, *Asymptotic Statistics*][van_der_vaart_1998_asymptotic] (1998),
  Cambridge University Press, Chapter 12 (Section 12.1, Two-Sample $U$-Statistics),
  doi:10.1017/CBO9780511802256, ISBN 978-0-521-78450-4.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Springer Nature Switzerland, Chapters 4--5, doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61871-1.

## Tags

two-sample U-statistic, central limit theorem, Hajek projection, Hoeffding decomposition
-/

public section

open Filter MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.Statistics.Asymptotic

/-! ### 1. Subsequence Characteristic-Function CLT and Linear Hájek Limit -/

section HajekCLT

private lemma memLp_invSqrt_sum_pi {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] {g : γ → ℝ} (hg2 : MemLp g 2 ρ) (k : ℕ) :
    MemLp (fun x : Fin k → γ ↦ (√(k : ℝ))⁻¹ * ∑ j : Fin k, g (x j)) 2
      (Measure.pi fun _ : Fin k ↦ ρ) :=
  (memLp_finsetSum (Finset.univ : Finset (Fin k)) fun j _ ↦
    hg2.comp_measurePreserving (measurePreserving_eval _ j)).const_mul _

private lemma tendsto_charFun_pi_inv_sqrt_sum {γ : Type*} [MeasurableSpace γ]
    (ρ : Measure γ) [IsProbabilityMeasure ρ] {g : γ → ℝ} (hg2 : MemLp g 2 ρ)
    (hg0 : ∫ z, g z ∂ρ = 0) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (s : ℝ) :
    Tendsto (fun i ↦ charFun ((Measure.pi fun _ : Fin (k i) ↦ ρ).map
        (fun x : Fin (k i) → γ ↦ (√(k i : ℝ))⁻¹ * ∑ j : Fin (k i), g (x j))) s)
      atTop (𝓝 (charFun (gaussianReal 0 Var[g; ρ].toNNReal) s)) := by
  have hcf_pow (n : ℕ) :
      charFun ((Measure.pi fun _ : Fin n ↦ ρ).map
          (fun x : Fin n → γ ↦ (√(n : ℝ))⁻¹ * ∑ j : Fin n, g (x j))) s =
        (charFun (ρ.map g) ((√(n : ℝ))⁻¹ * s)) ^ n := by
    let Pn := Measure.pi fun _ : Fin n ↦ ρ
    have hae (j : Fin n) : AEMeasurable (fun x : Fin n → γ ↦ g (x j)) Pn :=
      hg2.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval _ j).quasiMeasurePreserving
    have hmap_j (j : Fin n) : Pn.map (fun x : Fin n → γ ↦ g (x j)) = ρ.map g := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ ρ) j
      change Pn.map (g ∘ Function.eval j) = ρ.map g
      rw [← AEMeasurable.map_map_of_aemeasurable (hmp.map_eq.symm ▸ hg2.aemeasurable)
        hmp.measurable.aemeasurable, hmp.map_eq]
    rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hae j),
      ((iIndepFun_pi fun _ ↦ hg2.aemeasurable).congr fun _ ↦ .rfl).restrict Finset.univ
        |>.charFun_map_fun_finsetSum_eq_prod (fun j _ ↦ hae j)]
    simp only [hmap_j, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply]
  simp_rw [hcf_pow]
  rcases eq_or_ne Var[g; ρ] 0 with hv | hv
  · have hg_ae0 : g =ᵐ[ρ] fun _ ↦ 0 :=
      (ae_eq_integral_of_variance_eq_zero hg2 hv).mono fun z hz ↦ hz.trans hg0
    rw [show ρ.map g = Measure.dirac 0 from by
      rw [Measure.map_congr hg_ae0, Measure.map_const, measure_univ, one_smul], hv,
      Real.toNNReal_zero, show charFun (gaussianReal 0 (0 : ℝ≥0)) s = 1 by simp]
    simp_rw [show ∀ n : ℕ, charFun (Measure.dirac (0 : ℝ)) ((√(n : ℝ))⁻¹ * s) ^ n = 1 from
      fun n ↦ by simp [charFun_dirac]]
    exact tendsto_const_nhds
  · have hv_pos : 0 < Var[g; ρ] := lt_of_le_of_ne (variance_nonneg _ _) hv.symm
    let v := Var[g; ρ]
    let g₀ : γ → ℝ := fun z ↦ (√v)⁻¹ * g z
    have hg₀_aem : AEMeasurable g₀ ρ := hg2.aemeasurable.const_mul _
    have h0 : ∫ z, g₀ z ∂ρ = 0 := by simp [g₀, integral_const_mul, hg0]
    have h1 : ∫ z, (g₀ z) ^ 2 ∂ρ = 1 := by
      have hv_eq : Var[g; ρ] = ∫ z, g z ^ 2 ∂ρ := by
        rw [variance_eq_integral hg2.aemeasurable, hg0]; simp
      rw [show (∫ z, (g₀ z) ^ 2 ∂ρ) = (√v ^ 2)⁻¹ * ∫ z, g z ^ 2 ∂ρ by
        simp_rw [g₀, mul_pow, integral_const_mul, inv_pow], Real.sq_sqrt hv_pos.le,
        ← hv_eq, inv_mul_cancel₀ hv]
    simp_rw [show ∀ n : ℕ, charFun (ρ.map g) ((√(n : ℝ))⁻¹ * s) =
      charFun (ρ.map g₀) ((√(n : ℝ))⁻¹ * (√v * s)) from fun n ↦ by
      rw [show g = fun z ↦ √v * g₀ z from funext fun z ↦
        (mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr hv_pos) (g z)).symm,
        charFun_map_mul_comp hg₀_aem]; congr 1; ring]
    have hlim_eq : Complex.exp (-((√v * s : ℝ) : ℂ) ^ 2 / 2) =
        charFun (gaussianReal 0 Var[g; ρ].toNNReal) s := by
      rw [charFun_gaussianReal, Real.coe_toNNReal _ hv_pos.le]; congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      rw [show ((√v * s : ℝ) : ℂ) ^ 2 = ((√v ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 by push_cast; ring,
        Real.sq_sqrt hv_pos.le]; ring
    simpa only [Function.comp_def, hlim_eq] using
      (tendsto_charFun_inv_sqrt_mul_pow hg₀_aem h0 h1 (√v * s)).comp hk

private lemma integral_sq_inv_sqrt_sum_pi {γ : Type*} [MeasurableSpace γ]
    (ρ : Measure γ) [IsProbabilityMeasure ρ] {g : γ → ℝ} (hg2 : MemLp g 2 ρ)
    (hg0 : ∫ z, g z ∂ρ = 0) {k : ℕ} (hk : 0 < (k : ℝ)) :
    ∫ x : Fin k → γ, ((√(k : ℝ))⁻¹ * ∑ j : Fin k, g (x j)) ^ 2
        ∂(Measure.pi fun _ : Fin k ↦ ρ) = Var[g; ρ] := by
  let Pπ := Measure.pi fun _ : Fin k ↦ ρ
  have hm_sum : MemLp (fun x : Fin k → γ ↦ (√(k : ℝ))⁻¹ * ∑ j : Fin k, g (x j)) 2 Pπ :=
    memLp_invSqrt_sum_pi ρ hg2 k
  have hmean : ∫ x : Fin k → γ, (√(k : ℝ))⁻¹ * ∑ j : Fin k, g (x j) ∂Pπ = 0 := by
    rw [integral_const_mul, integral_finsetSum (f := fun (j : Fin k) (x : Fin k → γ) ↦ g (x j))
      Finset.univ fun j _ ↦
      (measurePreserving_eval _ j).integrable_comp_of_integrable (hg2.integrable one_le_two)]
    simp_rw [integral_comp_eval (μ := fun _ : Fin k ↦ ρ) hg2.aestronglyMeasurable, hg0]; simp
  have hvar_sum : Var[fun x : Fin k → γ ↦ (√(k : ℝ))⁻¹ * ∑ j : Fin k, g (x j); Pπ] =
      ∫ x : Fin k → γ, ((√(k : ℝ))⁻¹ * ∑ j : Fin k, g (x j)) ^ 2 ∂Pπ := by
    rw [variance_eq_integral hm_sum.aemeasurable, hmean]; simp
  rw [← hvar_sum, show (fun x : Fin k → γ ↦ (√(k : ℝ))⁻¹ * ∑ j : Fin k, g (x j)) =
      fun x ↦ (√(k : ℝ))⁻¹ * (∑ j : Fin k, fun ω : Fin k → γ ↦ g (ω j)) x from
      funext fun _ ↦ by simp only [Finset.sum_apply],
    variance_const_mul, variance_sum_pi (fun _ : Fin k ↦ hg2), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hk.le]
  field_simp [hk.ne']

private lemma tendstoInDistribution_twoSampleHajek {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g₁ : α → ℝ} {g₂ : β → ℝ} (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 ν)
    (hg₁0 : ∫ x, g₁ x ∂μ = 0) (hg₂0 : ∫ y, g₂ y ∂ν = 0)
    {m n : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) (hn_top : Tendsto n atTop atTop)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    TendstoInDistribution
      (fun (i : ℕ) (p : (Fin (m i) → α) × (Fin (n i) → β)) ↦
        (√lam)⁻¹ * ((√(m i : ℝ))⁻¹ * ∑ k : Fin (m i), g₁ (p.1 k)) +
          (√(1 - lam))⁻¹ * ((√(n i : ℝ))⁻¹ * ∑ ℓ : Fin (n i), g₂ (p.2 ℓ)))
      atTop (id : ℝ → ℝ)
      (fun i ↦ (Measure.pi fun _ : Fin (m i) ↦ μ).prod (Measure.pi fun _ : Fin (n i) ↦ ν))
      (gaussianReal 0 (NNReal.mk (Var[g₁; μ] / lam + Var[g₂; ν] / (1 - lam))
        (add_nonneg (div_nonneg (variance_nonneg _ _) hlam0.le)
          (div_nonneg (variance_nonneg _ _) (sub_pos.mpr hlam1).le)))) := by
  let c₁ := (√lam)⁻¹
  let c₂ := (√(1 - lam))⁻¹
  let P (i : ℕ) := (Measure.pi fun _ : Fin (m i) ↦ μ).prod (Measure.pi fun _ : Fin (n i) ↦ ν)
  let aFun (i : ℕ) (x : Fin (m i) → α) := (√(m i : ℝ))⁻¹ * ∑ k : Fin (m i), g₁ (x k)
  let bFun (i : ℕ) (y : Fin (n i) → β) := (√(n i : ℝ))⁻¹ * ∑ ℓ : Fin (n i), g₂ (y ℓ)
  have haFun_aem (i : ℕ) : AEMeasurable (aFun i) (Measure.pi fun _ : Fin (m i) ↦ μ) :=
    (memLp_invSqrt_sum_pi μ hg₁ (m i)).aemeasurable
  have hbFun_aem (i : ℕ) : AEMeasurable (bFun i) (Measure.pi fun _ : Fin (n i) ↦ ν) :=
    (memLp_invSqrt_sum_pi ν hg₂ (n i)).aemeasurable
  have hL_aem (i : ℕ) : AEMeasurable (fun p : (Fin (m i) → α) × (Fin (n i) → β) ↦
      c₁ * aFun i p.1 + c₂ * bFun i p.2) (P i) :=
    (((haFun_aem i).comp_quasiMeasurePreserving
      measurePreserving_fst.quasiMeasurePreserving).const_mul c₁).add
      (((hbFun_aem i).comp_quasiMeasurePreserving
        measurePreserving_snd.quasiMeasurePreserving).const_mul c₂)
  refine TendstoInDistribution.of_tendsto_charFun hL_aem aemeasurable_id fun t ↦ ?_
  have hexp_asm (s : ℝ) (ρ : Measure ℝ) :
      AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)) ρ :=
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).aestronglyMeasurable
  have hcf_prod (i : ℕ) : charFun ((P i).map (fun p ↦ c₁ * aFun i p.1 + c₂ * bFun i p.2)) t =
      charFun ((Measure.pi fun _ : Fin (m i) ↦ μ).map (aFun i)) (c₁ * t) *
        charFun ((Measure.pi fun _ : Fin (n i) ↦ ν).map (bFun i)) (c₂ * t) := by
    rw [charFun_apply_real, integral_map (hL_aem i) (hexp_asm t _),
      show (fun p : (Fin (m i) → α) × (Fin (n i) → β) ↦
        Complex.exp ((t : ℂ) * ((c₁ * aFun i p.1 + c₂ * bFun i p.2 : ℝ) : ℂ) * Complex.I)) =
        fun p ↦ Complex.exp (((c₁ * t : ℝ) : ℂ) * (aFun i p.1 : ℂ) * Complex.I) *
          Complex.exp (((c₂ * t : ℝ) : ℂ) * (bFun i p.2 : ℂ) * Complex.I) from funext fun p ↦ by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
      integral_prod_mul
        (f := fun x ↦ Complex.exp (((c₁ * t : ℝ) : ℂ) * (aFun i x : ℂ) * Complex.I))
        (g := fun y ↦ Complex.exp (((c₂ * t : ℝ) : ℂ) * (bFun i y : ℂ) * Complex.I)),
      charFun_apply_real, charFun_apply_real, integral_map (haFun_aem i) (hexp_asm (c₁ * t) _),
      integral_map (hbFun_aem i) (hexp_asm (c₂ * t) _)]
  have hlim_prod : Tendsto (fun i ↦
      charFun ((P i).map (fun p ↦ c₁ * aFun i p.1 + c₂ * bFun i p.2)) t) atTop
      (𝓝 (charFun (gaussianReal 0 Var[g₁; μ].toNNReal) (c₁ * t) *
        charFun (gaussianReal 0 Var[g₂; ν].toNNReal) (c₂ * t))) := by
    simp_rw [hcf_prod]
    exact (tendsto_charFun_pi_inv_sqrt_sum μ hg₁ hg₁0 hm_top (c₁ * t)).mul
      (tendsto_charFun_pi_inv_sqrt_sum ν hg₂ hg₂0 hn_top (c₂ * t))
  have hcf_id :
      charFun (gaussianReal 0 Var[g₁; μ].toNNReal) (c₁ * t) *
          charFun (gaussianReal 0 Var[g₂; ν].toNNReal) (c₂ * t) =
        charFun (Measure.map id (gaussianReal 0 (NNReal.mk
          (Var[g₁; μ] / lam + Var[g₂; ν] / (1 - lam))
          (add_nonneg (div_nonneg (variance_nonneg _ _) hlam0.le)
            (div_nonneg (variance_nonneg _ _) (sub_pos.mpr hlam1).le))))) t := by
    rw [Measure.map_id, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
      ← Complex.exp_add]; congr 1
    simp only [NNReal.coe_mk, Real.coe_toNNReal _ (variance_nonneg _ _), div_eq_mul_inv]
    rw [show ((c₁ * t : ℝ) : ℂ) ^ 2 = ((c₁ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 by push_cast; ring,
      show ((c₂ * t : ℝ) : ℂ) ^ 2 = ((c₂ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 by push_cast; ring,
      show c₁ ^ 2 = lam⁻¹ by simp [c₁, Real.sq_sqrt hlam0.le],
      show c₂ ^ 2 = (1 - lam)⁻¹ by simp [c₂, Real.sq_sqrt (sub_pos.mpr hlam1).le]]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul]; ring
  rwa [hcf_id] at hlim_prod

end HajekCLT

/-! ### 2. Two-Sample $U$-Statistic Central Limit Theorem -/

section TwoSampleUStatCLT

private lemma sq_add3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma tendsto_integral_sq_twoSampleUStat_sub_hajek {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : α → β → ℝ} (hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν))
    {m n : ℕ → ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hratio : Tendsto (fun i ↦ (m i : ℝ) / ((m i : ℝ) + (n i : ℝ))) atTop (𝓝 lam))
    (hratio_c : Tendsto (fun i ↦ (n i : ℝ) / ((m i : ℝ) + (n i : ℝ))) atTop (𝓝 (1 - lam)))
    (hm_real : Tendsto (fun i ↦ (m i : ℝ)) atTop atTop)
    (hn_real : Tendsto (fun i ↦ (n i : ℝ)) atTop atTop) :
    Tendsto (fun i ↦ ∫ p : (Fin (m i) → α) × (Fin (n i) → β),
        (√((m i : ℝ) + (n i : ℝ)) * (twoSampleUStat h p.1 p.2 - twoSampleUStatMean μ ν h) -
          ((√lam)⁻¹ * ((√(m i : ℝ))⁻¹ * ∑ k : Fin (m i), twoSampleProjLeft μ ν h (p.1 k)) +
            (√(1 - lam))⁻¹ *
              ((√(n i : ℝ))⁻¹ * ∑ ℓ : Fin (n i), twoSampleProjRight μ ν h (p.2 ℓ)))) ^ 2
        ∂((Measure.pi fun _ : Fin (m i) ↦ μ).prod (Measure.pi fun _ : Fin (n i) ↦ ν)))
      atTop (𝓝 0) := by
  let φ₁ := twoSampleProjLeft μ ν h
  let φ₂ := twoSampleProjRight μ ν h
  have hh_int := hh2.integrable one_le_two
  have hφ₁_mem := memLp_two_twoSampleProjLeft μ ν hh2
  have hφ₂_mem := memLp_two_twoSampleProjRight μ ν hh2
  let P (i : ℕ) := (Measure.pi fun _ : Fin (m i) ↦ μ).prod (Measure.pi fun _ : Fin (n i) ↦ ν)
  let c₁ := (√lam)⁻¹
  let c₂ := (√(1 - lam))⁻¹
  let c₁_seq (i : ℕ) := √(((m i : ℝ) + (n i : ℝ)) / (m i : ℝ))
  let c₂_seq (i : ℕ) := √(((m i : ℝ) + (n i : ℝ)) / (n i : ℝ))
  let A (i : ℕ) (p : (Fin (m i) → α) × (Fin (n i) → β)) :=
    (√(m i : ℝ))⁻¹ * ∑ k : Fin (m i), φ₁ (p.1 k)
  let B (i : ℕ) (p : (Fin (m i) → α) × (Fin (n i) → β)) :=
    (√(n i : ℝ))⁻¹ * ∑ ℓ : Fin (n i), φ₂ (p.2 ℓ)
  let U_norm (i : ℕ) (p : (Fin (m i) → α) × (Fin (n i) → β)) :=
    √((m i : ℝ) + (n i : ℝ)) * (twoSampleUStat h p.1 p.2 - twoSampleUStatMean μ ν h)
  have hA_mem (i : ℕ) : MemLp (A i) 2 (P i) :=
    (memLp_invSqrt_sum_pi μ hφ₁_mem (m i)).comp_measurePreserving measurePreserving_fst
  have hB_mem (i : ℕ) : MemLp (B i) 2 (P i) :=
    (memLp_invSqrt_sum_pi ν hφ₂_mem (n i)).comp_measurePreserving measurePreserving_snd
  have hL_mem (i : ℕ) : MemLp (fun p ↦ c₁ * A i p + c₂ * B i p) 2 (P i) :=
    ((hA_mem i).const_mul c₁).add ((hB_mem i).const_mul c₂)
  have hU_mem (i : ℕ) : MemLp (U_norm i) 2 (P i) :=
    ((memLp_twoSampleUStat μ ν hh2).sub (memLp_const _)).const_mul _
  have hc1_lim : Tendsto c₁_seq atTop (𝓝 c₁) := by
    simpa only [c₁_seq, c₁, Real.sqrt_inv] using
      ((hratio.inv₀ hlam0.ne').congr' (.of_forall fun i ↦ by rw [inv_div])).sqrt
  have hc2_lim : Tendsto c₂_seq atTop (𝓝 c₂) := by
    simpa only [c₂_seq, c₂, Real.sqrt_inv] using
      ((hratio_c.inv₀ (sub_pos.mpr hlam1).ne').congr' (.of_forall fun i ↦ by rw [inv_div])).sqrt
  have hrem_rate : Tendsto (fun i ↦ ((m i : ℝ) + (n i : ℝ)) / ((m i : ℝ) * (n i : ℝ)))
      atTop (𝓝 0) := by
    have h_inv : Tendsto (fun i ↦ (n i : ℝ)⁻¹ + (m i : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hn_real).add (tendsto_inv_atTop_zero.comp hm_real)
    refine h_inv.congr' ?_
    filter_upwards [hm_real.eventually_gt_atTop 0, hn_real.eventually_gt_atTop 0] with i hm0 hn0
    field_simp [hm0.ne', hn0.ne']
  let varW := Var[fun q : α × β ↦ h q.1 q.2; μ.prod ν] - Var[φ₁; μ] - Var[φ₂; ν]
  have hbound_lim : Tendsto (fun i ↦
      3 * (((((m i : ℝ) + (n i : ℝ)) / ((m i : ℝ) * (n i : ℝ))) * varW) +
        (c₁_seq i - c₁) ^ 2 * Var[φ₁; μ] + (c₂_seq i - c₂) ^ 2 * Var[φ₂; ν])) atTop (𝓝 0) := by
    simpa only [zero_mul, sub_self, zero_pow two_ne_zero, add_zero, mul_zero] using
      (((hrem_rate.mul_const varW).add (((hc1_lim.sub_const c₁).pow 2).mul_const
        Var[φ₁; μ])).add (((hc2_lim.sub_const c₂).pow 2).mul_const Var[φ₂; ν])).const_mul 3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_ hbound_lim
  filter_upwards [hm_real.eventually_ge_atTop 1, hn_real.eventually_ge_atTop 1] with i hm1 hn1
  have hm_pos : (0 : ℝ) < m i := by linarith
  have hn_pos : (0 : ℝ) < n i := by linarith
  have hmul_inv (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : √b * a⁻¹ = √(b / a) * (√a)⁻¹ := by
    rw [Real.sqrt_div hb, div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt ha.le]
  have h_diff_eq (p : (Fin (m i) → α) × (Fin (n i) → β)) :
      U_norm i p - (c₁ * A i p + c₂ * B i p) =
        √((m i : ℝ) + (n i : ℝ)) * twoSampleUStatRemainder μ ν h p.1 p.2 +
          (c₁_seq i - c₁) * A i p + (c₂_seq i - c₂) * B i p := by
    have h_hajek : √((m i : ℝ) + (n i : ℝ)) * twoSampleHajekProj μ ν h p.1 p.2 =
        c₁_seq i * A i p + c₂_seq i * B i p := by
      simp only [twoSampleHajekProj_def, c₁_seq, c₂_seq, A, B, mul_add, ← mul_assoc]
      rw [hmul_inv (m i : ℝ) ((m i : ℝ) + (n i : ℝ)) hm_pos (add_nonneg hm_pos.le hn_pos.le),
        hmul_inv (n i : ℝ) ((m i : ℝ) + (n i : ℝ)) hn_pos (add_nonneg hm_pos.le hn_pos.le)]
    simp only [U_norm, twoSampleUStatRemainder_def]; linarith [h_hajek]
  have hA_sq : ∫ p, (A i p) ^ 2 ∂(P i) = Var[φ₁; μ] :=
    (measurePreserving_fst.hasLaw.integral_comp
      ((memLp_invSqrt_sum_pi μ hφ₁_mem (m i)).aestronglyMeasurable.pow 2)).trans
      (integral_sq_inv_sqrt_sum_pi μ hφ₁_mem (integral_twoSampleProjLeft μ ν hh_int) hm_pos)
  have hB_sq : ∫ p, (B i p) ^ 2 ∂(P i) = Var[φ₂; ν] :=
    (measurePreserving_snd.hasLaw.integral_comp
      ((memLp_invSqrt_sum_pi ν hφ₂_mem (n i)).aestronglyMeasurable.pow 2)).trans
      (integral_sq_inv_sqrt_sum_pi ν hφ₂_mem (integral_twoSampleProjRight μ ν hh_int) hn_pos)
  have hR_mem : MemLp (fun p : (Fin (m i) → α) × (Fin (n i) → β) ↦
      twoSampleUStatRemainder μ ν h p.1 p.2) 2 (P i) := by
    simp_rw [twoSampleUStatRemainder_def, twoSampleHajekProj_def]
    exact ((memLp_twoSampleUStat μ ν hh2).sub (memLp_const _)).sub
      (((memLp_finsetSum (Finset.univ : Finset (Fin (m i))) fun k _ ↦
        hφ₁_mem.comp_measurePreserving
          ((measurePreserving_eval _ k).comp measurePreserving_fst)).const_mul _).add
        ((memLp_finsetSum (Finset.univ : Finset (Fin (n i))) fun ℓ _ ↦
          hφ₂_mem.comp_measurePreserving
            ((measurePreserving_eval _ ℓ).comp measurePreserving_snd)).const_mul _))
  let f1 (p : (Fin (m i) → α) × (Fin (n i) → β)) :=
    (√((m i : ℝ) + (n i : ℝ)) * twoSampleUStatRemainder μ ν h p.1 p.2) ^ 2
  let f2 (p : (Fin (m i) → α) × (Fin (n i) → β)) := ((c₁_seq i - c₁) * A i p) ^ 2
  let f3 (p : (Fin (m i) → α) × (Fin (n i) → β)) := ((c₂_seq i - c₂) * B i p) ^ 2
  have hf1 : Integrable f1 (P i) := (hR_mem.const_mul _).integrable_sq
  have hf2 : Integrable f2 (P i) := ((hA_mem i).const_mul _).integrable_sq
  have hf3 : Integrable f3 (P i) := ((hB_mem i).const_mul _).integrable_sq
  have hf12 : Integrable (fun p ↦ f1 p + f2 p) (P i) := hf1.add hf2
  have hf123 : Integrable (fun p ↦ f1 p + f2 p + f3 p) (P i) := hf12.add hf3
  have hR_sq : ∫ p, f1 p ∂(P i) =
      (((m i : ℝ) + (n i : ℝ)) / ((m i : ℝ) * (n i : ℝ))) * varW := by
    simp_rw [f1, mul_pow, Real.sq_sqrt (add_nonneg hm_pos.le hn_pos.le), integral_const_mul]
    rw [integral_sq_twoSampleUStatRemainder_eq (by exact_mod_cast hm1) (by exact_mod_cast hn1)
      μ ν hh2]; ring
  calc ∫ p, (U_norm i p - (c₁ * A i p + c₂ * B i p)) ^ 2 ∂(P i)
      ≤ ∫ p, 3 * (f1 p + f2 p + f3 p) ∂(P i) := by
        refine integral_mono (((hU_mem i).sub (hL_mem i)).integrable_sq) (hf123.const_mul 3)
          fun p ↦ ?_
        rw [h_diff_eq p]; exact sq_add3_le _ _ _
    _ = 3 * ((((m i : ℝ) + (n i : ℝ)) / ((m i : ℝ) * (n i : ℝ))) * varW +
          (c₁_seq i - c₁) ^ 2 * Var[φ₁; μ] + (c₂_seq i - c₂) ^ 2 * Var[φ₂; ν]) := by
        rw [integral_const_mul, integral_add hf12 hf3, integral_add hf1 hf2, hR_sq]
        simp_rw [f2, f3, mul_pow, integral_const_mul, hA_sq, hB_sq]

/-- **Two-sample Hoeffding $U$-statistic central limit theorem**: under independent samples
with $m_i + n_i \to \infty$ and $m_i / (m_i + n_i) \to \lambda \in (0, 1)$,
$\sqrt{m_i + n_i}\,(U_{m_i, n_i}(h; X, Y) - \Delta) \xrightarrow{d}
\mathcal{N}(0, \mathrm{Var}(\varphi_1)/\lambda + \mathrm{Var}(\varphi_2)/(1 - \lambda))$. -/
theorem tendstoInDistribution_twoSampleUStat
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : α → β → ℝ} (hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν))
    {m n : ℕ → ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hmn : Tendsto (fun i ↦ m i + n i) atTop atTop)
    (hratio : Tendsto (fun i ↦ (m i : ℝ) / ((m i : ℝ) + (n i : ℝ))) atTop (𝓝 lam)) :
    TendstoInDistribution
      (fun (i : ℕ) (p : (Fin (m i) → α) × (Fin (n i) → β)) ↦
        √((m i : ℝ) + (n i : ℝ)) * (twoSampleUStat h p.1 p.2 - twoSampleUStatMean μ ν h))
      atTop (id : ℝ → ℝ)
      (fun i ↦ (Measure.pi fun _ : Fin (m i) ↦ μ).prod (Measure.pi fun _ : Fin (n i) ↦ ν))
      (gaussianReal 0 (NNReal.mk
        (Var[twoSampleProjLeft μ ν h; μ] / lam + Var[twoSampleProjRight μ ν h; ν] / (1 - lam))
        (add_nonneg (div_nonneg (variance_nonneg _ _) hlam0.le)
          (div_nonneg (variance_nonneg _ _) (sub_pos.mpr hlam1).le)))) := by
  let φ₁ := twoSampleProjLeft μ ν h
  let φ₂ := twoSampleProjRight μ ν h
  have hh_int := hh2.integrable one_le_two
  have hφ₁_mem := memLp_two_twoSampleProjLeft μ ν hh2
  have hφ₂_mem := memLp_two_twoSampleProjRight μ ν hh2
  let P (i : ℕ) := (Measure.pi fun _ : Fin (m i) ↦ μ).prod (Measure.pi fun _ : Fin (n i) ↦ ν)
  -- Step 1: Establish divergence of individual sample sizes `m i → ∞` and `n i → ∞`.
  have hmn_real : Tendsto (fun i ↦ (m i : ℝ) + (n i : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hmn
  have hratio_c : Tendsto (fun i ↦ (n i : ℝ) / ((m i : ℝ) + (n i : ℝ))) atTop (𝓝 (1 - lam)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).congr'
      (by filter_upwards [hmn_real.eventually_gt_atTop 0] with i hi; field_simp [hi.ne']; ring)
  have hm_real : Tendsto (fun i ↦ (m i : ℝ)) atTop atTop :=
    (hmn_real.atTop_mul_pos hlam0 hratio).congr'
      (by filter_upwards [hmn_real.eventually_gt_atTop 0] with i hi; field_simp [hi.ne'])
  have hn_real : Tendsto (fun i ↦ (n i : ℝ)) atTop atTop :=
    (hmn_real.atTop_mul_pos (sub_pos.mpr hlam1) hratio_c).congr'
      (by filter_upwards [hmn_real.eventually_gt_atTop 0] with i hi; field_simp [hi.ne'])
  -- Step 2: Reduce to the linear Hájek approximation via Slutsky perturbation and Chebyshev.
  let c₁ := (√lam)⁻¹
  let c₂ := (√(1 - lam))⁻¹
  let L (i : ℕ) (p : (Fin (m i) → α) × (Fin (n i) → β)) :=
    c₁ * ((√(m i : ℝ))⁻¹ * ∑ k : Fin (m i), φ₁ (p.1 k)) +
      c₂ * ((√(n i : ℝ))⁻¹ * ∑ ℓ : Fin (n i), φ₂ (p.2 ℓ))
  let U_norm (i : ℕ) (p : (Fin (m i) → α) × (Fin (n i) → β)) :=
    √((m i : ℝ) + (n i : ℝ)) * (twoSampleUStat h p.1 p.2 - twoSampleUStatMean μ ν h)
  have hL_mem (i : ℕ) : MemLp (L i) 2 (P i) :=
    (((memLp_invSqrt_sum_pi μ hφ₁_mem (m i)).comp_measurePreserving
      measurePreserving_fst).const_mul c₁).add
      (((memLp_invSqrt_sum_pi ν hφ₂_mem (n i)).comp_measurePreserving
        measurePreserving_snd).const_mul c₂)
  have hU_mem (i : ℕ) : MemLp (U_norm i) 2 (P i) :=
    ((memLp_twoSampleUStat μ ν hh2).sub (memLp_const _)).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_twoSampleHajek μ ν hφ₁_mem hφ₂_mem
      (integral_twoSampleProjLeft μ ν hh_int) (integral_twoSampleProjRight μ ν hh_int)
      ((tendsto_natCast_atTop_iff (R := ℝ)).mp hm_real)
      ((tendsto_natCast_atTop_iff (R := ℝ)).mp hn_real) hlam0 hlam1)
    (fun i ↦ (hU_mem i).aemeasurable) fun ε hε ↦ ?_
  -- Step 3: Conclude convergence in probability from `L²` convergence of `U_norm - L`.
  have hL2_diff := tendsto_integral_sq_twoSampleUStat_sub_hajek μ ν hh2 hlam0 hlam1
    hratio hratio_c hm_real hn_real
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
    (by simpa only [zero_div] using hL2_diff.div_const (ε ^ 2))
  have hmem_d := (hU_mem i).sub (hL_mem i)
  refine ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) ?_
  simpa only [Real.dist_eq, Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
    TauCeti.meas_ge_le_integral_norm_sq_div_sq
      ((memLp_two_iff_integrable_sq_norm hmem_d.aestronglyMeasurable).mp hmem_d) hε

end TwoSampleUStatCLT

/-! ### 3. Nondegenerate and Strictly Degenerate Uniform-Measure Examples -/

section UniformExamples

private lemma integral_id_stdUniform :
    ∫ x : ℝ, x ∂TauCeti.Probability.uniformMeasure 0 1 = 1 / 2 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]; norm_num

private lemma integral_sub_half_stdUniform :
    ∫ x : ℝ, (x - 1 / 2) ∂TauCeti.Probability.uniformMeasure 0 1 = 0 := by
  rw [integral_sub ((memLp_of_bounded (a := (0 : ℝ)) (b := 1)
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx)
      aestronglyMeasurable_id 2).integrable one_le_two) (integrable_const _),
    integral_id_stdUniform, integral_const, probReal_univ, one_smul]; norm_num

private lemma integral_sub_half_sq_stdUniform :
    ∫ x : ℝ, (x - 1 / 2) ^ 2 ∂TauCeti.Probability.uniformMeasure 0 1 = 1 / 12 := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (1 / 2), integral_pow]
  norm_num

private lemma memLp_prod_stdUniform_of_bound {h : ℝ → ℝ → ℝ}
    (hm : Measurable fun q : ℝ × ℝ ↦ h q.1 q.2) (a b : ℝ)
    (hab : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, h x y ∈ Set.Icc a b) :
    MemLp (fun q : ℝ × ℝ ↦ h q.1 q.2) 2
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)) := by
  refine memLp_of_bounded (a := a) (b := b) ?_ hm.aestronglyMeasurable 2
  have hae : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Set.Icc (0 : ℝ) 1 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae,
    measurePreserving_snd.quasiMeasurePreserving.ae hae] with q h1 h2
  exact hab q.1 h1 q.2 h2

private lemma variance_centered_prod_stdUniform {h : ℝ → ℝ → ℝ}
    (hh2 : MemLp (fun q : ℝ × ℝ ↦ h q.1 q.2) 2
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)))
    (hW : ∀ x y : ℝ, twoSampleDegenerateKernel (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) h x y = (x - 1 / 2) * (y - 1 / 2)) :
    Var[fun q : ℝ × ℝ ↦ twoSampleDegenerateKernel (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 1) h q.1 q.2;
      (TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)] = 1 / 144 := by
  rw [variance_eq_integral (memLp_two_twoSampleDegenerateKernel _ _ hh2).aemeasurable,
    integral_twoSampleDegenerateKernel _ _ (hh2.integrable one_le_two)]
  simp_rw [sub_zero, hW, mul_pow, integral_prod_mul (f := fun x : ℝ ↦ (x - 1 / 2) ^ 2)
    (g := fun y : ℝ ↦ (y - 1 / 2) ^ 2), integral_sub_half_sq_stdUniform]; norm_num

-- Nondegenerate kernel `h(x, y) = x * y` on `(ℝ, uniformMeasure 0 1)` with strictly positive
-- first-order projection variances `1 / 48` and ANOVA residual variance `1 / 144`.
example :
    Nontrivial ℝ ∧ ∃ (μ ν : Measure ℝ) (h : ℝ → ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      MemLp (fun q : ℝ × ℝ ↦ h q.1 q.2) 2 (μ.prod ν) ∧
      0 < Var[twoSampleProjLeft μ ν h; μ] ∧
      0 < Var[twoSampleProjRight μ ν h; ν] ∧
      0 < Var[fun q : ℝ × ℝ ↦ twoSampleDegenerateKernel μ ν h q.1 q.2; μ.prod ν] := by
  let u := TauCeti.Probability.uniformMeasure 0 1
  let h : ℝ → ℝ → ℝ := fun x y ↦ x * y
  have hh2 : MemLp (fun q : ℝ × ℝ ↦ h q.1 q.2) 2 (u.prod u) :=
    memLp_prod_stdUniform_of_bound (h := h) (measurable_fst.mul measurable_snd) 0 1
      fun x hx y hy ↦ ⟨mul_nonneg hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
  have hmean : twoSampleUStatMean u u h = 1 / 4 := by
    rw [twoSampleUStatMean_def, integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
      integral_id_stdUniform]; norm_num
  have hproj1 (x : ℝ) : twoSampleProjLeft u u h x = (1 / 2 : ℝ) * (x - 1 / 2) := by
    rw [twoSampleProjLeft_def, hmean]; dsimp only [h]
    rw [integral_const_mul, integral_id_stdUniform]; ring
  have hproj2 (y : ℝ) : twoSampleProjRight u u h y = (1 / 2 : ℝ) * (y - 1 / 2) := by
    rw [twoSampleProjRight_def, hmean]; dsimp only [h]
    rw [integral_mul_const, integral_id_stdUniform]; ring
  have hW (x y : ℝ) : twoSampleDegenerateKernel u u h x y = (x - 1 / 2) * (y - 1 / 2) := by
    rw [twoSampleDegenerateKernel_def, hmean, hproj1 x, hproj2 y]; dsimp only [h]; ring
  have hvar1 : Var[twoSampleProjLeft u u h; u] = 1 / 48 := by
    rw [variance_eq_integral (memLp_two_twoSampleProjLeft _ _ hh2).aemeasurable,
      integral_twoSampleProjLeft _ _ (hh2.integrable one_le_two)]
    simp_rw [sub_zero, hproj1, mul_pow, integral_const_mul]
    rw [integral_sub_half_sq_stdUniform]; norm_num
  have hvar2 : Var[twoSampleProjRight u u h; u] = 1 / 48 := by
    rw [variance_eq_integral (memLp_two_twoSampleProjRight _ _ hh2).aemeasurable,
      integral_twoSampleProjRight _ _ (hh2.integrable one_le_two)]
    simp_rw [sub_zero, hproj2, mul_pow, integral_const_mul]
    rw [integral_sub_half_sq_stdUniform]; norm_num
  have hvarW := variance_centered_prod_stdUniform hh2 hW
  exact ⟨inferInstance, u, u, h, inferInstance, inferInstance, hh2,
    by linarith, by linarith, by linarith⟩

-- Strictly degenerate kernel `h(x, y) = (x - 1 / 2) * (y - 1 / 2)` on `(ℝ, uniformMeasure 0 1)`
-- with identically vanishing first-order projections and ANOVA residual variance `1 / 144 > 0`.
example :
    Nontrivial ℝ ∧ ∃ (μ ν : Measure ℝ) (h : ℝ → ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      MemLp (fun q : ℝ × ℝ ↦ h q.1 q.2) 2 (μ.prod ν) ∧
      (∀ x, twoSampleProjLeft μ ν h x = 0) ∧
      (∀ y, twoSampleProjRight μ ν h y = 0) ∧
      Var[twoSampleProjLeft μ ν h; μ] = 0 ∧
      Var[twoSampleProjRight μ ν h; ν] = 0 ∧
      0 < Var[fun q : ℝ × ℝ ↦ twoSampleDegenerateKernel μ ν h q.1 q.2; μ.prod ν] := by
  let u := TauCeti.Probability.uniformMeasure 0 1
  let h : ℝ → ℝ → ℝ := fun x y ↦ (x - 1 / 2) * (y - 1 / 2)
  have hh2 : MemLp (fun q : ℝ × ℝ ↦ h q.1 q.2) 2 (u.prod u) :=
    memLp_prod_stdUniform_of_bound (h := h)
      ((measurable_fst.sub measurable_const).mul (measurable_snd.sub measurable_const)) (-1) 1
      fun x hx y hy ↦ by
        dsimp only [h]
        exact ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
  have hmean : twoSampleUStatMean u u h = 0 := by
    rw [twoSampleUStatMean_def, integral_prod_mul (f := fun x : ℝ ↦ x - 1 / 2)
      (g := fun y : ℝ ↦ y - 1 / 2), integral_sub_half_stdUniform, mul_zero]
  have hproj1 (x : ℝ) : twoSampleProjLeft u u h x = 0 := by
    rw [twoSampleProjLeft_def, hmean, sub_zero]; dsimp only [h]
    rw [integral_const_mul, integral_sub_half_stdUniform, mul_zero]
  have hproj2 (y : ℝ) : twoSampleProjRight u u h y = 0 := by
    rw [twoSampleProjRight_def, hmean, sub_zero]; dsimp only [h]
    rw [integral_mul_const, integral_sub_half_stdUniform, zero_mul]
  have hvar1 : Var[twoSampleProjLeft u u h; u] = 0 := by
    rw [variance_eq_integral (memLp_two_twoSampleProjLeft _ _ hh2).aemeasurable]
    simp only [hproj1, integral_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  have hvar2 : Var[twoSampleProjRight u u h; u] = 0 := by
    rw [variance_eq_integral (memLp_two_twoSampleProjRight _ _ hh2).aemeasurable]
    simp only [hproj2, integral_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  have hW (x y : ℝ) : twoSampleDegenerateKernel u u h x y = (x - 1 / 2) * (y - 1 / 2) := by
    rw [twoSampleDegenerateKernel_def, hmean, hproj1 x, hproj2 y]; simp [h]
  have hvarW := variance_centered_prod_stdUniform hh2 hW
  exact ⟨inferInstance, u, u, h, inferInstance, inferInstance, hh2,
    hproj1, hproj2, hvar1, hvar2, by linarith⟩

end UniformExamples

end PaperLib.Statistics.Asymptotic
