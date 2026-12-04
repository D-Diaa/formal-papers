/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.CauchyRectangle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Scalar Helffer–Sjöstrand Representation and Higher-Order Cauchy Differentiation

This module establishes planar `L¹(ℂ)` integrability of `∂̄ f̃_{n-1}(z) * (z - λ)⁻¹ ^ (p + 1)`
for decay-class symbols `f ∈ S^{ρ, n}(ℝ)` (`ρ < 0`, `p + 2 ≤ n`) and proves the scalar
Helffer–Sjöstrand representation theorem (`p = 0`) together with its higher-order differentiated
extension for all `p + 2 ≤ n`.

## Main declarations

* **Planar Cauchy-kernel integrability:**
  `LinearPMap.integrable_dbarAlmostAnalyticExt_mul_sub_inv_pow`.
* **Scalar Helffer–Sjöstrand representation (`p = 0` and general `p + 2 ≤ n`):**
  `LinearPMap.helfferSjostrand_scalar_zero`,
  `LinearPMap.helfferSjostrand_scalar_iteratedDeriv`.

## References

* B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de
  Harper*, in *Schrödinger Operators*, Lecture Notes in Phys. 345, Springer (1989), 118–197.
* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Studies in Advanced
  Mathematics 42, Cambridge University Press (1995), Chapter 2.
* M. Dimassi and J. Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, London Math.
  Soc. Lecture Note Ser. 268, Cambridge University Press (1999), Chapter 8.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff BigOperators

namespace LinearPMap

section ScalarRepresentation

/-- `z ↦ ∂̄ f̃(z) * (z - λ)⁻¹ ^ (p + 1)` is integrable on `ℂ` for every `λ : ℝ` whenever
`p + 2 ≤ n` and `ρ < 0`. -/
theorem integrable_dbarAlmostAnalyticExt_mul_sub_inv_pow {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) (lam : ℝ) :
    Integrable (fun z : ℂ ↦
      dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (lam : ℂ))⁻¹ ^ (p + 1)) := by
  have hmaj := integrable_dbarAlmostAnalyticExt_mul_abs_im_inv_pow hf hρ hχ hp
  have hm_cont : ContinuousOn
      (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (lam : ℂ))⁻¹ ^ (p + 1))
      {z : ℂ | z.im ≠ 0} :=
    (((continuous_dbarAlmostAnalyticExt (hf.contDiff.of_le (by exact_mod_cast (by omega :
      (n - 1 + 1 : ℕ) ≤ n))) hχ).comp
        (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn).mul
      (((continuous_id.sub continuous_const).continuousOn (s := {z : ℂ | z.im ≠ 0}).inv₀
        fun z hz h0 ↦ hz (by
          have him := congrArg Complex.im h0
          simpa only [Pi.sub_apply, id_eq, Complex.sub_im, Complex.ofReal_im, sub_zero,
            Complex.zero_im] using him)).pow
        (p + 1))
  have hae_im : ∀ᵐ z : ℂ ∂volume, z ∈ {z : ℂ | z.im ≠ 0} :=
    ae_iff.mpr (by simpa using Complex.volume_setOf_im_eq 0)
  have haes : AEStronglyMeasurable
      (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (lam : ℂ))⁻¹ ^ (p + 1))
      volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_im]
    exact hm_cont.aestronglyMeasurable (isOpen_ne.preimage Complex.continuous_im).measurableSet
  refine hmaj.mono' haes ?_
  filter_upwards [hae_im] with z hz
  change z.im ≠ 0 at hz
  rw [norm_mul, norm_pow, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have him : |z.im| ≤ ‖z - (lam : ℂ)‖ := by simpa using Complex.abs_im_le_norm (z - (lam : ℂ))
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (abs_pos.mpr hz) him) (p + 1)

private lemma helfferSjostrand_horiz_strip_tendsto {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) {R lam : ℝ} (hR : max |lam| 1 < R) :
    Tendsto (fun ε : ℝ ↦
        I * ∫ x in (-R)..R,
          (almostAnalyticExt f χ (n - 1) x (-ε) *
              (((x : ℂ) + ((-ε : ℝ) : ℂ) * I) - (lam : ℂ))⁻¹ -
            almostAnalyticExt f χ (n - 1) x ε *
              (((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ))⁻¹))
      (𝓝[>] 0) (𝓝 (-2 * (Real.pi : ℂ) * (f lam : ℂ))) := by
  set q : ℕ := n - 1
  have hqn : q + 1 = n := by omega
  have hf_sm : ContDiff ℝ (q + 1 : ℕ) f := hqn ▸ hf.contDiff
  obtain ⟨δ, _, _, hδ, _, _, hinner, _, _⟩ := hχ.exists_params
  obtain ⟨C, hC0, hC⟩ := hf.exists_uniform_bound
  have hR_pos : 0 < R := lt_of_le_of_lt (le_trans zero_le_one (le_max_right |lam| 1)) hR
  have hAB : -R ≤ R := by linarith
  have hlam_in : lam ∈ Ioo (-R) R := abs_lt.mp (lt_of_le_of_lt (le_max_left |lam| 1) hR)
  let H : ℝ → ℝ → ℂ := fun x y ↦
    almostAnalyticExt f χ q x y * (((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹
  obtain ⟨L_R, hLR0, hLR⟩ : ∃ L_R : ℝ, 0 ≤ L_R ∧
      ∀ x ∈ Icc (-R) R, |f x - f lam| ≤ L_R * |x - lam| := by
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv (k := 1) (by omega)).continuousOn
    let C_lip : NNReal := ⟨max L 0, le_max_right _ _⟩
    refine ⟨max L 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hlip := (convex_Icc (-R) R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := deriv f) (C := C_lip)
      (fun y _ ↦
        (hf.contDiff.differentiable (by exact_mod_cast (by omega : n ≠ 0))
          y).hasDerivAt.hasDerivWithinAt)
      fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, ← iteratedDeriv_one, Real.norm_eq_abs]
        exact (hL y hy).trans (le_max_left _ _)
    have hdist := hlip.dist_le_mul x hx lam (Ioo_subset_Icc_self hlam_in)
    rw [Real.dist_eq, Real.dist_eq] at hdist
    exact hdist
  have hCR : ∀ x : ℝ, ∀ k ≤ q, |iteratedDeriv k f x| ≤ C := fun x k hk ↦ by
    have hnz : ρ - (k : ℝ) ≤ 0 := by linarith
    have hpow : realBracket x ^ (ρ - (k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_realBracket x) hnz
    exact (hC k (by omega) x).trans ((mul_le_mul_of_nonneg_left hpow hC0).trans_eq (mul_one C))
  set K_rem : ℝ := ∑ k ∈ Finset.Ico 1 (q + 1), C / (Nat.factorial k : ℝ)
  have hpoiss_lim : Tendsto (fun ε : ℝ ↦
      -2 * (f lam : ℂ) * ((Real.arctan ((R - lam) / ε) - Real.arctan ((-R - lam) / ε) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-2 * (Real.pi : ℂ) * (f lam : ℂ))) := by
    have htop := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Tendsto.const_mul_atTop (r := R - lam) (by linarith [hlam_in.2]) tendsto_inv_nhdsGT_zero)
    have hbot := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (Tendsto.const_mul_atTop_of_neg (show -R - lam < 0 by linarith [hlam_in.1])
        tendsto_inv_nhdsGT_zero)
    have hsub : Tendsto (fun ε : ℝ ↦ Real.arctan ((R - lam) / ε) - Real.arctan ((-R - lam) / ε))
        (𝓝[>] 0) (𝓝 Real.pi) := by
      convert htop.sub hbot using 2
      · dsimp; simp only [div_eq_mul_inv]
      · ring
    simpa [mul_comm (Real.pi : ℂ) (f lam : ℂ), mul_assoc] using
      (tendsto_const_nhds (x := -2 * (f lam : ℂ))).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hsub)
  have hsq_lim : Tendsto (fun ε : ℝ ↦ (2 * (L_R + K_rem) * (R - -R + 2)) * √ε)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := 2 * (L_R + K_rem) * (R - -R + 2))).mul
      ((Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    rwa [Real.sqrt_zero, mul_zero] at h0
  have hrem_zero : Tendsto (fun ε : ℝ ↦
      (I * ∫ x in (-R)..R, (H x (-ε) - H x ε)) -
        (-2 * (f lam : ℂ) *
          ((Real.arctan ((R - lam) / ε) - Real.arctan ((-R - lam) / ε) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsq_lim
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεδ : ε ≤ δ := (hε.2.trans_le (min_le_left _ _)).le
    have hε1 : ε ≤ 1 := (hε.2.trans_le (min_le_right _ _)).le
    have hχ1 : ∀ x : ℝ, χ (ε / realBracket x) = 1 ∧ χ (-ε / realBracket x) = 1 := fun x ↦ by
      have hb1 : |ε / realBracket x| ≤ δ := by
        rw [abs_div, abs_of_pos hε0, abs_of_pos (realBracket_pos x)]
        exact (div_le_self hε0.le (one_le_realBracket x)).trans hεδ
      exact ⟨(hinner _ hb1).1, (hinner _ (by simpa [neg_div, abs_neg] using hb1)).1⟩
    have hMain_eq : -2 * (f lam : ℂ) *
        ((Real.arctan ((R - lam) / ε) - Real.arctan ((-R - lam) / ε) : ℝ) : ℂ) =
        ∫ x in (-R)..R, I * (f lam : ℂ) *
          ((((x : ℂ) + ((-ε : ℝ) : ℂ) * I) - (lam : ℂ))⁻¹ -
            (((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ))⁻¹) := by
      rw [← integral_poisson_eq_arctan_sub hε0, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      set w1 : ℂ := ((x : ℂ) + ((-ε : ℝ) : ℂ) * I) - (lam : ℂ)
      set w2 : ℂ := ((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)
      have hw1 : w1 ≠ 0 := fun h0 ↦ hε0.ne' (by simpa [w1] using congrArg Complex.im h0)
      have hw2 : w2 ≠ 0 := fun h0 ↦ hε0.ne' (by simpa [w2] using congrArg Complex.im h0)
      have hw12 : w1 * w2 = (((x - lam : ℝ) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
        simp only [w1, w2]; push_cast
        linear_combination -(ε : ℂ) ^ 2 * Complex.I_sq
      have hsubw : w1⁻¹ - w2⁻¹ = (2 * (ε : ℂ) * I) / (w1 * w2) := by
        field_simp [hw1, hw2]; simp only [w1, w2]; push_cast; ring
      push_cast; rw [hsubw, hw12]; push_cast
      linear_combination -2 * (f lam : ℂ) * (ε : ℂ) *
        ((((x : ℂ) - (lam : ℂ)) ^ 2 + (ε : ℂ) ^ 2)⁻¹) * Complex.I_sq
    have hcontH (y₀ : ℝ) (hy₀ : y₀ ≠ 0) : Continuous (fun x ↦ H x y₀) :=
      ((continuous_almostAnalyticExt hf_sm hχ).comp (continuous_id.prodMk continuous_const)).mul
        (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀
          fun x h0 ↦ hy₀ (by simpa using congrArg Complex.im h0))
    have hcontM : Continuous (fun x : ℝ ↦ I * (f lam : ℂ) *
        ((((x : ℂ) + ((-ε : ℝ) : ℂ) * I) - (lam : ℂ))⁻¹ -
          (((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ))⁻¹)) :=
      continuous_const.mul
        ((((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀
          fun x h0 ↦ hε0.ne' (by simpa using congrArg Complex.im h0)).sub
          (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀
            fun x h0 ↦ hε0.ne' (by simpa using congrArg Complex.im h0)))
    have hcontDiff : Continuous (fun x ↦ I * (H x (-ε) - H x ε)) := by
      simpa only [Pi.sub_apply] using
        Continuous.const_mul ((hcontH (-ε) (neg_ne_zero.mpr hε0.ne')).sub (hcontH ε hε0.ne')) I
    rw [hMain_eq, ← intervalIntegral.integral_const_mul I (fun x ↦ H x (-ε) - H x ε),
      ← intervalIntegral.integral_sub
        (hcontDiff.intervalIntegrable _ _)
        (hcontM.intervalIntegrable _ _)]
    have hdiff_pt : ∀ x ∈ Icc (-R) R,
        ‖I * (H x (-ε) - H x ε) - I * (f lam : ℂ) *
            ((((x : ℂ) + ((-ε : ℝ) : ℂ) * I) - (lam : ℂ))⁻¹ -
              (((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ))⁻¹)‖ ≤
          (2 * (L_R + K_rem)) * (ε / ‖((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)‖) := fun x hx ↦ by
      set z1 : ℂ := ((x : ℂ) + ((-ε : ℝ) : ℂ) * I) - (lam : ℂ)
      set z2 : ℂ := ((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)
      have hz_norm : ‖z1‖ = ‖z2‖ := by
        rw [show z1 = starRingEnd ℂ z2 by apply Complex.ext <;> simp [z1, z2], Complex.norm_conj]
      have hz_ne1 : z1 ≠ 0 := fun h0 ↦ hε0.ne' (by simpa [z1] using congrArg Complex.im h0)
      have hz_ne2 : z2 ≠ 0 := fun h0 ↦ hε0.ne' (by simpa [z2] using congrArg Complex.im h0)
      let rem (y₀ : ℝ) : ℂ := ∑ k ∈ Finset.Ico 1 (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((y₀ : ℂ) * I) ^ k / (Nat.factorial k : ℂ)
      have hrem_bd (y₀ : ℝ) (hy₀ : |y₀| ≤ ε) : ‖rem y₀‖ ≤ K_rem * ε := by
        refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk1, hkq⟩ := Finset.mem_Ico.mp hk
        rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs]
        have hpow_le : |y₀| ^ k ≤ ε := (pow_le_pow_left₀ (abs_nonneg y₀) hy₀ k).trans
          ((pow_le_pow_of_le_one hε0.le hε1 hk1).trans_eq (pow_one ε))
        have := hCR x k (Nat.lt_succ_iff.mp hkq)
        calc |iteratedDeriv k f x| * |y₀| ^ k / (Nat.factorial k : ℝ)
            ≤ C * ε / (Nat.factorial k : ℝ) := by gcongr
          _ = C / (Nat.factorial k : ℝ) * ε := by ring
      have hsplit_ext (y₀ : ℝ) (hχy : χ (y₀ / realBracket x) = 1) :
          almostAnalyticExt f χ q x y₀ = (f x : ℂ) + rem y₀ := by
        rw [almostAnalyticExt_def, hχy, Complex.ofReal_one, one_mul, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos q)]; simp [rem]
      have h_id : I * (H x (-ε) - H x ε) - I * (f lam : ℂ) * (z1⁻¹ - z2⁻¹) =
          I * (((f x - f lam : ℝ) : ℂ) * (z1⁻¹ - z2⁻¹) +
            (rem (-ε) * z1⁻¹ - rem ε * z2⁻¹)) := by
        simp only [H, hsplit_ext (-ε) (hχ1 x).2, hsplit_ext ε (hχ1 x).1, z1, z2]; push_cast; ring
      have hsub_z : z1⁻¹ - z2⁻¹ = 2 * ε * I / (z1 * z2) := by
        field_simp [hz_ne1, hz_ne2]; simp only [z1, z2]; push_cast; ring
      have hdiff_1 : ‖((f x - f lam : ℝ) : ℂ) * (z1⁻¹ - z2⁻¹)‖ ≤ 2 * L_R * (ε / ‖z2‖) := by
        rw [hsub_z, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_I, mul_one, norm_mul, hz_norm]
        have hre_le : |x - lam| ≤ ‖z2‖ := by simpa [z2] using Complex.abs_re_le_norm z2
        have hz2_pos : 0 < ‖z2‖ := norm_pos_iff.mpr hz_ne2
        calc |f x - f lam| * (2 * ε / (‖z2‖ * ‖z2‖))
            ≤ (L_R * |x - lam|) * (2 * ε / (‖z2‖ * ‖z2‖)) := by gcongr; exact hLR x hx
          _ ≤ (L_R * ‖z2‖) * (2 * ε / (‖z2‖ * ‖z2‖)) := by gcongr
          _ = 2 * L_R * (ε / ‖z2‖) := by field_simp [hz2_pos.ne']
      have hdiff_2 : ‖rem (-ε) * z1⁻¹ - rem ε * z2⁻¹‖ ≤ 2 * K_rem * (ε / ‖z2‖) := by
        calc ‖rem (-ε) * z1⁻¹ - rem ε * z2⁻¹‖
            ≤ ‖rem (-ε)‖ * ‖z1‖⁻¹ + ‖rem ε‖ * ‖z2‖⁻¹ := by
              simpa [norm_mul, norm_inv] using norm_sub_le (rem (-ε) * z1⁻¹) (rem ε * z2⁻¹)
          _ ≤ (K_rem * ε) * ‖z2‖⁻¹ + (K_rem * ε) * ‖z2‖⁻¹ := by
              rw [hz_norm]; gcongr
              · exact hrem_bd (-ε) (by rw [abs_neg, abs_of_pos hε0])
              · exact hrem_bd ε (by rw [abs_of_pos hε0])
          _ = 2 * K_rem * (ε / ‖z2‖) := by rw [div_eq_mul_inv]; ring
      rw [h_id, norm_mul, Complex.norm_I, one_mul]
      exact (norm_add_le _ _).trans (by linarith)
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun x ↦ I * (H x (-ε) - H x ε) - I * (f lam : ℂ) *
        ((((x : ℂ) + ((-ε : ℝ) : ℂ) * I) - (lam : ℂ))⁻¹ -
          (((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ))⁻¹))
      (g := fun x ↦ (2 * (L_R + K_rem)) * (ε / ‖((x : ℂ) + (ε : ℂ) * I) - (lam : ℂ)‖))
      hAB (Eventually.of_forall fun x hx ↦ hdiff_pt x (Ioc_subset_Icc_self hx))
      (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.div
        (continuous_norm.comp (((Complex.continuous_ofReal.add continuous_const).sub
          continuous_const)))
        fun x h0 ↦ norm_ne_zero_iff.mpr
          (fun h' ↦ hε0.ne' (by simpa using congrArg Complex.im h')) h0)) _ _)
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    have h2LK : 0 ≤ 2 * (L_R + K_rem) :=
      mul_nonneg zero_le_two
        (add_nonneg hLR0 (Finset.sum_nonneg fun k _ ↦ div_nonneg hC0 (Nat.cast_nonneg _)))
    exact hnorm_le.trans ((mul_le_mul_of_nonneg_left
      (integral_eps_div_norm_sub_le (lam := lam) hAB hε0) h2LK).trans_eq (by ring))
  simpa [H, q] using hrem_zero.add hpoiss_lim

private lemma helfferSjostrand_rect_limit_fixed_R {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) {Rχ R lam : ℝ} (hRχ1 : 1 ≤ Rχ)
    (houter : ∀ t, Rχ ≤ |t| → χ t = 0 ∧ deriv χ t = 0) (hR : max |lam| 1 < R) :
    ∫ y in (-(Rχ * realBracket R + 1))..(Rχ * realBracket R + 1),
        ∫ x in (-R)..R,
          2 * dbarAlmostAnalyticExt f χ (n - 1) x y *
            (((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹ =
      (∫ y in (-(Rχ * realBracket R + 1))..(Rχ * realBracket R + 1),
          (almostAnalyticExt f χ (n - 1) R y *
              (((R : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹ -
            almostAnalyticExt f χ (n - 1) (-R) y *
              ((((-R : ℝ) : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹)) -
        2 * (Real.pi : ℂ) * (f lam : ℂ) := by
  set q : ℕ := n - 1
  have hqn : q + 1 = n := by omega
  have hf_sm : ContDiff ℝ (q + 1 : ℕ) f := hqn ▸ hf.contDiff
  obtain ⟨R_w, K_w, _, hKw, hout_w, hbd_w⟩ :=
    norm_dbarAlmostAnalyticExt_mul_abs_inv_pow_le hf hχ (p := 0) hn
  let G : ℝ × ℝ → ℂ := fun p ↦
    2 * dbarAlmostAnalyticExt f χ q p.1 p.2 * (((p.1 : ℂ) + (p.2 : ℂ) * I) - (lam : ℂ))⁻¹
  have hG_int_C : Integrable (fun z : ℂ ↦
      2 * dbarAlmostAnalyticExt f χ q z.re z.im * (z - (lam : ℂ))⁻¹) := by
    simpa [mul_assoc, q] using
      (integrable_dbarAlmostAnalyticExt_mul_sub_inv_pow hf hρ hχ (p := 0) hn lam).const_mul 2
  have hG_int_prod : Integrable G :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (g := G)).mp
      (by simpa [G, Function.comp_def] using hG_int_C)
  let H : ℝ → ℝ → ℂ := fun x y ↦
    almostAnalyticExt f χ q x y * (((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹
  set Y : ℝ := Rχ * realBracket R + 1
  have hRχ0 : 0 ≤ Rχ := zero_le_one.trans hRχ1
  have hY_pos : 0 < Y :=
    add_pos_of_nonneg_of_pos (mul_nonneg hRχ0 (realBracket_pos R).le) zero_lt_one
  have hR_pos : 0 < R := lt_of_le_of_lt (le_trans zero_le_one (le_max_right |lam| 1)) hR
  have hAB : -R ≤ R := by linarith
  have htop_zero : ∀ x ∈ Icc (-R) R, H x Y = 0 ∧ H x (-Y) = 0 := fun x hx ↦ by
    have hbx := realBracket_le_of_abs_le (abs_le.mpr hx)
    have hRY1 : Rχ ≤ |Y / realBracket x| := by
      rw [abs_div, abs_of_pos (realBracket_pos x), le_div_iff₀ (realBracket_pos x),
        abs_of_pos hY_pos]
      nlinarith [one_le_realBracket x]
    have hRY2 : Rχ ≤ |(-Y) / realBracket x| := by rw [neg_div, abs_neg]; exact hRY1
    simp only [H, almostAnalyticExt_def, (houter _ hRY1).1, (houter _ hRY2).1,
      Complex.ofReal_zero, zero_mul, and_self]
  have hrow_bd : ∀ y ∈ Icc (-Y) Y, y ≠ 0 → ‖∫ x in (-R)..R, G (x, y)‖ ≤
      (R - -R) * (2 * K_w) := fun y _ hy0 ↦ by
    rw [intervalIntegral.integral_of_le hAB]
    have hnt := norm_integral_le_of_norm_le
      (integrableOn_const (s := Ioc (-R) R) (C := 2 * K_w)
        (hs := (measure_Ioc_lt_top (μ := volume)).ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun x _ ↦ by
        by_cases hwy : |y| ≤ R_w * realBracket x
        · have h1 : ‖dbarAlmostAnalyticExt f χ q x y‖ * |y|⁻¹ ≤
              K_w * realBracket x ^ (ρ - (0 : ℕ) - 2) := by
            simpa [q] using hbd_w x y hy0 hwy
          have him : |y| ≤ ‖((x : ℂ) + (y : ℂ) * I) - (lam : ℂ)‖ := by
            simpa using Complex.abs_im_le_norm (((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))
          have hinv : ‖(((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹‖ ≤ |y|⁻¹ := by
            rw [norm_inv]; exact inv_anti₀ (abs_pos.mpr hy0) him
          have hpow : realBracket x ^ (ρ - (0 : ℕ) - 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (one_le_realBracket x) (by linarith)
          calc ‖G (x, y)‖
              = 2 * (‖dbarAlmostAnalyticExt f χ q x y‖ *
                  ‖(((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹‖) := by
                simp only [G, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
            _ ≤ 2 * (‖dbarAlmostAnalyticExt f χ q x y‖ * |y|⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinv (norm_nonneg _)) zero_le_two
            _ ≤ 2 * (K_w * realBracket x ^ (ρ - (0 : ℕ) - 2)) :=
                mul_le_mul_of_nonneg_left h1 zero_le_two
            _ ≤ 2 * K_w :=
                mul_le_mul_of_nonneg_left
                  ((mul_le_mul_of_nonneg_left hpow hKw).trans_eq (mul_one K_w)) zero_le_two
        · rw [show G (x, y) = 0 by
            simp [G, show q = n - 1 from rfl, hout_w x y (not_le.mp hwy).le], norm_zero]
          exact mul_nonneg zero_le_two hKw)
    rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hAB] at hnt
  have hL_int : IntervalIntegrable (fun y ↦ ∫ x in (-R)..R, G (x, y)) volume (-Y) Y := by
    have hm : AEStronglyMeasurable (fun y ↦ ∫ x in (-R)..R, G (x, y))
        (volume.restrict (Ioc (-Y) Y)) := by
      have hG_int_R : Integrable G
          ((volume.restrict (Ioc (-R) R)).prod (volume.restrict (Ioc (-Y) Y))) :=
        hG_int_prod.mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      simp_rw [intervalIntegral.integral_of_le hAB]
      exact hG_int_R.swap.integral_prod_left.aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Integrable.of_bound hm ((R - -R) * (2 * K_w)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ 0} = 0))] with y hy hy0
    exact hrow_bd y (Ioc_subset_Icc_self hy) hy0
  have hside_cont : ContinuousOn (fun y ↦ H R y - H (-R) y) (Icc (-Y) Y) := by
    have hne_side : ∀ x : ℝ, |x| = R → ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) - (lam : ℂ) ≠ 0 := by
      intro x hx y h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, Complex.zero_re] at hre
      have : R = |lam| := by rw [← hx]; congr 1; linarith
      linarith [lt_of_le_of_lt (le_max_left |lam| 1) hR]
    have hc (x : ℝ) (hx : |x| = R) : Continuous (fun y ↦ H x y) :=
      ((continuous_almostAnalyticExt hf_sm hχ).comp (continuous_const.prodMk continuous_id)).mul
        (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const).inv₀ (hne_side x hx))
    exact ((hc R (abs_of_pos hR_pos)).sub
      (hc (-R) (by rw [abs_neg, abs_of_pos hR_pos]))).continuousOn
  obtain ⟨M_s, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn hside_cont
  have hlim_LHS := tendsto_punctured_intervalIntegral hY_pos
    (by positivity : 0 ≤ (R - -R) * (2 * K_w)) hL_int
    ((ae_restrict_mem measurableSet_Ioc |>.and (ae_restrict_of_ae (ae_iff.mpr
      (by simp : volume {y : ℝ | ¬ y ≠ 0} = 0)))).mono fun y ⟨hy, hy0⟩ ↦
      hrow_bd y (Ioc_subset_Icc_self hy) hy0)
  have hlim_side := tendsto_punctured_intervalIntegral hY_pos
    ((norm_nonneg (H R 0 - H (-R) 0)).trans (hMs 0 ⟨by linarith, by linarith⟩))
    (hside_cont.intervalIntegrable_of_Icc (by linarith))
    ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ hMs y (Ioc_subset_Icc_self hy))
  have hrect_id (ε : ℝ) (hε0 : 0 < ε) (hεY : ε < Y) :
      (∫ y in (-Y)..(-ε), ∫ x in (-R)..R, G (x, y)) +
          (∫ y in ε..Y, ∫ x in (-R)..R, G (x, y)) =
        ((∫ y in (-Y)..(-ε), (H R y - H (-R) y)) +
          (∫ y in ε..Y, (H R y - H (-R) y))) +
          I * ∫ x in (-R)..R, (H x (-ε) - H x ε) := by
    have hup := helfferSjostrand_rectangle_sub_inv hf_sm hχ hAB hεY.le
      (fun y hy ↦ (hε0.trans_le hy.1).ne') lam
    have hlo := helfferSjostrand_rectangle_sub_inv hf_sm hχ hAB (by linarith : -Y ≤ -ε)
      (fun y hy ↦ (by linarith [hy.2] : y < 0).ne) lam
    have hup_zero : ∫ x in (-R)..R, (H x Y - H x ε) = -∫ x in (-R)..R, H x ε :=
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hAB] at hx; rw [(htop_zero x hx).1, zero_sub]).trans
        intervalIntegral.integral_neg
    have hlo_zero : ∫ x in (-R)..R, (H x (-ε) - H x (-Y)) = ∫ x in (-R)..R, H x (-ε) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hAB] at hx; rw [(htop_zero x hx).2, sub_zero]
    have hcH (y₀ : ℝ) (hy₀ : y₀ ≠ 0) : Continuous (fun x ↦ H x y₀) :=
      ((continuous_almostAnalyticExt hf_sm hχ).comp (continuous_id.prodMk continuous_const)).mul
        (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀
          fun x h0 ↦ hy₀ (by simpa using congrArg Complex.im h0))
    have hsplit := intervalIntegral.integral_sub
      ((hcH (-ε) (neg_ne_zero.mpr hε0.ne')).intervalIntegrable (μ := volume) (-R) R)
      ((hcH ε hε0.ne').intervalIntegrable (μ := volume) (-R) R)
    dsimp only [G, H] at hsplit ⊢
    rw [hlo, hup, hlo_zero, hup_zero, hsplit]; ring
  have hLHS_eq := hlim_LHS.congr' (Filter.eventually_of_mem (U := Ioo 0 Y) (Ioo_mem_nhdsGT hY_pos)
    fun ε hε ↦ hrect_id ε hε.1 hε.2)
  have hlim_horiz := helfferSjostrand_horiz_strip_tendsto hf hρ hn hχ hR
  simpa [G, H, q, sub_eq_add_neg] using tendsto_nhds_unique hLHS_eq (hlim_side.add hlim_horiz)

private lemma helfferSjostrand_side_tendsto_zero {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    {Rχ Mχ : ℝ} (hRχ1 : 1 ≤ Rχ) (hMχ : 0 ≤ Mχ)
    (houter : ∀ t, Rχ ≤ |t| → χ t = 0 ∧ deriv χ t = 0)
    (hMbd : ∀ t, |χ t| ≤ Mχ ∧ |deriv χ t| ≤ Mχ) (lam : ℝ) :
    Tendsto (fun N : ℕ ↦
        ∫ y in (-(Rχ * realBracket N + 1))..(Rχ * realBracket N + 1),
          (almostAnalyticExt f χ (n - 1) (N : ℝ) y *
              (((N : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹ -
            almostAnalyticExt f χ (n - 1) (-(N : ℝ)) y *
              (((-(N : ℝ) : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹))
      atTop (𝓝 0) := by
  set q : ℕ := n - 1
  have hqn : q + 1 = n := by omega
  obtain ⟨C, hC0, hC⟩ := hf.exists_uniform_bound
  let YN : ℕ → ℝ := fun N ↦ Rχ * realBracket N + 1
  let H : ℝ → ℝ → ℂ := fun x y ↦
    almostAnalyticExt f χ q x y * (((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹
  let C_ext : ℝ := ∑ k ∈ Finset.range (q + 1), C * Rχ ^ k / (Nat.factorial k : ℝ)
  have hCext0 : 0 ≤ C_ext := Finset.sum_nonneg fun k _ ↦ by positivity
  have hbr_atTop : Tendsto (fun N : ℕ ↦ realBracket N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using abs_le_realBracket (N : ℝ))
      tendsto_natCast_atTop_atTop
  have hrpow_zero : Tendsto (fun N : ℕ ↦ realBracket N ^ ρ) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (neg_pos.mpr hρ)).comp hbr_atTop
    simpa [Function.comp_def, neg_neg] using h1
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_const_nhds.mul hrpow_zero :
    Tendsto (fun N : ℕ ↦ 16 * Rχ * Mχ * C_ext * realBracket N ^ ρ) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * |lam| + 2))] with N hN
  have hN_ge : 2 * |lam| + 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN_pos : (0 : ℝ) < N := by linarith [abs_nonneg lam]
  have hC_nonneg : 0 ≤ Mχ * C_ext * realBracket N ^ ρ :=
    mul_nonneg (mul_nonneg hMχ hCext0) (Real.rpow_nonneg (realBracket_pos N).le _)
  let S : Set ℝ := Icc (-(Rχ * realBracket N)) (Rχ * realBracket N)
  have hH_bd (x : ℝ) (hx : |x| = N) (y : ℝ) : ‖H x y‖ ≤
      S.indicator (fun _ ↦ Mχ * C_ext * realBracket N ^ ρ) y * ((N : ℝ) / 2)⁻¹ := by
    have hbx_eq : realBracket x = realBracket N := by
      rw [realBracket_def, realBracket_def, ← sq_abs x, hx]
    by_cases hy : y ∈ S
    · have hy' : |y| ≤ Rχ * realBracket N := abs_le.mpr hy
      rw [Set.indicator_of_mem hy]
      have hden : ((N : ℝ) / 2) ≤ ‖((x : ℂ) + (y : ℂ) * I) - (lam : ℂ)‖ := by
        have hre : |x - lam| ≤ ‖((x : ℂ) + (y : ℂ) * I) - (lam : ℂ)‖ := by
          simpa using Complex.abs_re_le_norm (((x : ℂ) + (y : ℂ) * I) - (lam : ℂ))
        linarith [abs_sub_abs_le_abs_sub x lam]
      have hsum := norm_taylorSum_le (q := q)
        (fun k hk ↦ by rw [← hbx_eq]; exact hC k (by omega) x) (realBracket_pos N) hy'
      have hft_bd : ‖almostAnalyticExt f χ q x y‖ ≤ Mχ * C_ext * realBracket N ^ ρ := by
        rw [almostAnalyticExt_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |χ (y / realBracket x)| * ‖∑ k ∈ Finset.range (q + 1), _‖
            ≤ Mχ * (C_ext * realBracket N ^ ρ) := mul_le_mul (hMbd _).1 hsum (norm_nonneg _) hMχ
          _ = _ := by ring
      rw [norm_mul, norm_inv]
      exact mul_le_mul hft_bd (inv_anti₀ (by linarith) hden) (inv_nonneg.mpr (norm_nonneg _))
        hC_nonneg
    · have hrat : Rχ ≤ |y / realBracket x| := by
        rw [abs_div, abs_of_pos (realBracket_pos x), le_div_iff₀ (realBracket_pos x), hbx_eq]
        exact (not_le.mp fun h ↦ hy (abs_le.mp h)).le
      simp [H, almostAnalyticExt_def, (houter _ hrat).1, hy]
  have hY_nonneg : -(YN N) ≤ YN N := by
    have hbr := realBracket_pos (N : ℝ)
    have hRχ0 : 0 ≤ Rχ := zero_le_one.trans hRχ1
    nlinarith
  rw [intervalIntegral.integral_of_le hY_nonneg]
  have hMaj_int : Integrable
      (fun y ↦ 2 * S.indicator (fun _ ↦ Mχ * C_ext * realBracket N ^ ρ) y * ((N : ℝ) / 2)⁻¹)
      (volume.restrict (Ioc (-(YN N)) (YN N))) :=
    (((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator
      measurableSet_Icc).const_mul 2).mul_const ((N : ℝ) / 2)⁻¹
  have hnorm_s := norm_integral_le_of_norm_le (f := fun y ↦ H (N : ℝ) y - H (-(N : ℝ)) y)
    hMaj_int ((ae_restrict_mem measurableSet_Ioc).mono fun y _ ↦ (norm_sub_le _ _).trans (by
      have h1 := hH_bd (N : ℝ) (abs_of_pos hN_pos) y
      have h2 := hH_bd (-(N : ℝ)) (by rw [abs_neg, abs_of_pos hN_pos]) y; linarith))
  simp only [H, Complex.ofReal_neg] at hnorm_s ⊢
  refine hnorm_s.trans ?_
  rw [integral_mul_const, integral_const_mul]
  have hind_int : ∫ y in Ioc (-(YN N)) (YN N),
      S.indicator (fun _ ↦ Mχ * C_ext * realBracket N ^ ρ) y ≤
      2 * Rχ * realBracket N * (Mχ * C_ext * realBracket N ^ ρ) := by
    calc _ ≤ ∫ y, S.indicator (fun _ ↦ Mχ * C_ext * realBracket N ^ ρ) y :=
          setIntegral_le_integral
            ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
              measurableSet_Icc)
            (.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hC_nonneg) y)
      _ = 2 * Rχ * realBracket N * (Mχ * C_ext * realBracket N ^ ρ) := by
          have hbr := realBracket_pos (N : ℝ)
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by nlinarith)]; ring
  have hinv_le : ((N : ℝ) / 2)⁻¹ ≤ 4 / realBracket N := by
    have hbr_le : realBracket N ≤ 2 * (N : ℝ) :=
      (realBracket_le_one_add_abs (N : ℝ)).trans
        (by rw [abs_of_pos hN_pos]; linarith [abs_nonneg lam])
    rw [inv_div, show (2 : ℝ) / (N : ℝ) = 4 / (2 * (N : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (realBracket_pos N) hbr_le
  have hRHS_nonneg : 0 ≤ 2 * Rχ * realBracket N * (Mχ * C_ext * realBracket N ^ ρ) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hRχ1))
      (realBracket_pos N).le) hC_nonneg
  calc 2 * (∫ y in Ioc (-(YN N)) (YN N), _) * ((N : ℝ) / 2)⁻¹
      ≤ 2 * (2 * Rχ * realBracket N * (Mχ * C_ext * realBracket N ^ ρ)) * (4 / realBracket N) :=
        by gcongr
    _ = 16 * Rχ * Mχ * C_ext * realBracket N ^ ρ := by
        field_simp [(realBracket_pos (N : ℝ)).ne']; ring

/-- **Scalar Helffer–Sjöstrand representation (`p = 0`)**: for `f ∈ S^{ρ, n}` with `ρ < 0`,
`2 ≤ n`, any admissible cutoff `χ`, and every `λ : ℝ`,
`-(π⁻¹ : ℂ) * ∫ z : ℂ, ∂̄ f̃(z) * (z - λ)⁻¹ = f λ`. -/
theorem helfferSjostrand_scalar_zero {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hn : 2 ≤ n)
    (hχ : IsHelfferSjostrandCutoff χ) (lam : ℝ) :
    -(Real.pi⁻¹ : ℂ) *
        ∫ z : ℂ, dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (lam : ℂ))⁻¹ =
      (f lam : ℂ) := by
  set q : ℕ := n - 1
  obtain ⟨_, Rχ, Mχ, _, hRχ1, hMχ, _, houter, hMbd⟩ := hχ.exists_params
  let G : ℝ × ℝ → ℂ := fun p ↦
    2 * dbarAlmostAnalyticExt f χ q p.1 p.2 * (((p.1 : ℂ) + (p.2 : ℂ) * I) - (lam : ℂ))⁻¹
  have hG_int_C : Integrable (fun z : ℂ ↦
      2 * dbarAlmostAnalyticExt f χ q z.re z.im * (z - (lam : ℂ))⁻¹) := by
    simpa [mul_assoc, q] using
      (integrable_dbarAlmostAnalyticExt_mul_sub_inv_pow hf hρ hχ (p := 0) hn lam).const_mul 2
  have hG_int_prod : Integrable G :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (g := G)).mp
      (by simpa [G, Function.comp_def] using hG_int_C)
  let YN : ℕ → ℝ := fun N ↦ Rχ * realBracket N + 1
  have hLHS_N : Tendsto (fun N : ℕ ↦
      ∫ y in (-(YN N))..(YN N), ∫ x in (-(N : ℝ))..(N : ℝ), G (x, y)) atTop
      (𝓝 (∫ p : ℝ × ℝ, G p)) := by
    let rectN : ℕ → Set (ℝ × ℝ) := fun N ↦ Ioc (-(N : ℝ)) N ×ˢ Ioc (-(YN N)) (YN N)
    have hrect_eq : ∀ N : ℕ,
        (∫ y in (-(YN N))..(YN N), ∫ x in (-(N : ℝ))..(N : ℝ), G (x, y)) =
          ∫ p : ℝ × ℝ, (rectN N).indicator G p := fun N ↦ by
      have hY_nonneg : -(YN N) ≤ YN N := by
        have hbr := realBracket_pos (N : ℝ)
        have hRχ0 : 0 ≤ Rχ := zero_le_one.trans hRχ1
        nlinarith
      have hN_nonneg : -(N : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hG_sub : Integrable G
          ((volume.restrict (Ioc (-(N : ℝ)) N)).prod (volume.restrict (Ioc (-(YN N)) (YN N)))) :=
        hG_int_prod.mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      rw [intervalIntegral.integral_of_le hY_nonneg]
      simp_rw [intervalIntegral.integral_of_le hN_nonneg]
      rw [← integral_prod_symm _ hG_sub,
        Measure.prod_restrict, ← Measure.volume_eq_prod,
        integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    simp_rw [hrect_eq]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖G p‖)
      (fun N ↦ hG_int_prod.aestronglyMeasurable.indicator
        (measurableSet_Ioc.prod measurableSet_Ioc))
      hG_int_prod.norm (fun N ↦ Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ rectN N <;> simp [hp])
      (Eventually.of_forall fun p ↦ ?_)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (|p.1| + 1) (|p.2| + 1))
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
    have hp1 : p.1 ∈ Ioc (-(N : ℝ)) N := by
      have h1 : |p.1| < (N : ℝ) := by
        linarith [(le_max_left (|p.1| + 1) (|p.2| + 1)).trans (hN₀.trans (Nat.cast_le.mpr hN))]
      rw [abs_lt] at h1
      exact ⟨h1.1, h1.2.le⟩
    have hp2 : p.2 ∈ Ioc (-(YN N)) (YN N) := by
      have h2 : |p.2| < (N : ℝ) := by
        linarith [(le_max_right (|p.1| + 1) (|p.2| + 1)).trans (hN₀.trans (Nat.cast_le.mpr hN))]
      rw [abs_lt] at h2
      have hYN : (N : ℝ) + 1 ≤ YN N := by
        have hbr1 := one_le_realBracket (N : ℝ)
        have hbr2 := abs_le_realBracket (N : ℝ)
        rw [abs_of_nonneg (Nat.cast_nonneg N)] at hbr2; nlinarith
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    rw [Set.indicator_of_mem (show p ∈ rectN N from ⟨hp1, hp2⟩)]
  have hLHS_ev : ∀ᶠ N : ℕ in atTop,
      ∫ y in (-(YN N))..(YN N), ∫ x in (-(N : ℝ))..(N : ℝ), G (x, y) =
        (∫ y in (-(YN N))..(YN N),
          (almostAnalyticExt f χ q (N : ℝ) y * (((N : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹ -
            almostAnalyticExt f χ q (-(N : ℝ)) y *
              (((-(N : ℝ) : ℂ) + (y : ℂ) * I) - (lam : ℂ))⁻¹)) -
          2 * (Real.pi : ℂ) * (f lam : ℂ) :=
    (eventually_gt_atTop (Nat.ceil (max |lam| 1))).mono fun N hN ↦ by
      simpa [G, YN, q] using helfferSjostrand_rect_limit_fixed_R hf hρ hn hχ hRχ1 houter
        (lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hN))
  have hside_N_zero := helfferSjostrand_side_tendsto_zero hf hρ hn hRχ1 hMχ houter hMbd lam
  have hlim_eq : ∫ p : ℝ × ℝ, G p = -2 * (Real.pi : ℂ) * (f lam : ℂ) := by
    simpa [zero_sub] using tendsto_nhds_unique (hLHS_N.congr' hLHS_ev)
      (hside_N_zero.sub (tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * (f lam : ℂ))))
  have hG_C : ∫ z : ℂ, dbarAlmostAnalyticExt f χ q z.re z.im * (z - (lam : ℂ))⁻¹ =
      -(Real.pi : ℂ) * (f lam : ℂ) := by
    have h2 : 2 * ∫ z : ℂ, dbarAlmostAnalyticExt f χ q z.re z.im * (z - (lam : ℂ))⁻¹ =
        ∫ p : ℝ × ℝ, G p := by
      rw [← integral_const_mul, ← Complex.volume_preserving_equiv_real_prod.integral_comp'
        (g := G)]
      congr 1; ext z; simp [G, mul_assoc]
    exact mul_left_cancel₀ two_ne_zero (by rw [h2, hlim_eq]; ring)
  rw [hG_C]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- **Scalar Higher-Order Helffer–Sjöstrand Representation**: for `f ∈ S^{ρ, n}` with `ρ < 0`,
`χ` admissible, `p + 2 ≤ n`, and every `λ : ℝ`:
`-(π⁻¹ : ℂ) * ∫ z : ℂ, ∂̄ f̃(z) * (z - λ)⁻¹ ^ (p + 1) = (p!⁻¹ : ℂ) * f^(p)(λ)`. -/
theorem helfferSjostrand_scalar_iteratedDeriv {f χ : ℝ → ℝ} {ρ : ℝ} {n : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    {p : ℕ} (hp : p + 2 ≤ n) (lam : ℝ) :
    -(Real.pi⁻¹ : ℂ) *
        ∫ z : ℂ, dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (lam : ℂ))⁻¹ ^ (p + 1) =
      ((Nat.factorial p : ℝ)⁻¹ : ℂ) * ((iteratedDeriv p f lam : ℝ) : ℂ) := by
  induction p generalizing lam with
  | zero => simpa using helfferSjostrand_scalar_zero hf hρ (by omega) hχ lam
  | succ k ih =>
    have hk_le : k + 2 ≤ n := by omega
    let F : ℝ → ℂ → ℂ := fun t z ↦
      dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (t : ℂ))⁻¹ ^ (k + 1)
    let F' : ℝ → ℂ → ℂ := fun t z ↦
      ((k + 1 : ℕ) : ℂ) * dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (t : ℂ))⁻¹ ^ (k + 2)
    let bound : ℂ → ℝ := fun z ↦
      ((k + 1 : ℕ) : ℝ) * ‖dbarAlmostAnalyticExt f χ (n - 1) z.re z.im‖ * |z.im|⁻¹ ^ (k + 2)
    have hae_im : ∀ᵐ z : ℂ ∂volume, z ∈ {z : ℂ | z.im ≠ 0} :=
      ae_iff.mpr (by simpa using Complex.volume_setOf_im_eq 0)
    have hF_meas : ∀ᶠ t in 𝓝 lam, AEStronglyMeasurable (F t) volume := Eventually.of_forall fun t ↦
      (integrable_dbarAlmostAnalyticExt_mul_sub_inv_pow hf hρ hχ hk_le t).aestronglyMeasurable
    have h_bound : ∀ᵐ z : ℂ ∂volume, ∀ t ∈ (univ : Set ℝ), ‖F' t z‖ ≤ bound z :=
      hae_im.mono fun z hz t _ ↦ by
        change z.im ≠ 0 at hz
        have him : |z.im| ≤ ‖z - (t : ℂ)‖ := by simpa using Complex.abs_im_le_norm (z - (t : ℂ))
        have hinv : ‖(z - (t : ℂ))⁻¹‖ ≤ |z.im|⁻¹ := by
          rw [norm_inv]; exact inv_anti₀ (abs_pos.mpr hz) him
        rw [show ‖F' t z‖ = ((k + 1 : ℕ) : ℝ) * ‖dbarAlmostAnalyticExt f χ (n - 1) z.re z.im‖ *
            ‖(z - (t : ℂ))⁻¹‖ ^ (k + 2) by
          simp only [F', norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinv _) (by positivity)
    have h_diff : ∀ᵐ z : ℂ ∂volume, ∀ t ∈ (univ : Set ℝ), HasDerivAt (fun s ↦ F s z) (F' t z) t :=
      hae_im.mono fun z hz t _ ↦ by
        change z.im ≠ 0 at hz
        have hzne : z - (t : ℂ) ≠ 0 := fun h0 ↦ hz (by simpa using congrArg Complex.im h0)
        have hsub : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1) t := by
          simpa using (hasDerivAt_const t z).fun_sub (hasDerivAt_id t).ofReal_comp
        have hinv : HasDerivAt (fun s : ℝ ↦ (z - (s : ℂ))⁻¹) ((z - (t : ℂ))⁻¹ ^ 2) t := by
          convert hsub.inv hzne using 1; field_simp [hzne]
        have hpow : HasDerivAt (fun s : ℝ ↦ (z - (s : ℂ))⁻¹ ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (z - (t : ℂ))⁻¹ ^ (k + 2)) t := by
          refine (hinv.pow (k + 1)).congr_deriv ?_
          rw [Nat.add_sub_cancel]; ring
        simpa [F, F', mul_assoc, mul_left_comm] using
          hpow.const_mul (dbarAlmostAnalyticExt f χ (n - 1) z.re z.im)
    have hbound_int : Integrable bound volume := by
      simpa [bound, mul_assoc] using
        (integrable_dbarAlmostAnalyticExt_mul_abs_im_inv_pow hf hρ hχ hp).const_mul
          ((k + 1 : ℕ) : ℝ)
    have hderiv_R := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
      hF_meas (integrable_dbarAlmostAnalyticExt_mul_sub_inv_pow hf hρ hχ hk_le lam)
      (by simpa [F', mul_assoc] using
        ((integrable_dbarAlmostAnalyticExt_mul_sub_inv_pow hf hρ hχ hp lam).const_mul
          ((k + 1 : ℕ) : ℂ)).aestronglyMeasurable)
      h_bound hbound_int h_diff).2.const_mul (-(Real.pi⁻¹ : ℂ))
    have hderiv_L :=
      (hasDerivAt_ofReal_iteratedDeriv hf.contDiff (by omega : k < n) lam).const_mul
        ((Nat.factorial k : ℝ)⁻¹ : ℂ)
    rw [show (fun t : ℝ ↦ -(Real.pi⁻¹ : ℂ) * ∫ z : ℂ, F t z) =
        fun t : ℝ ↦ ((Nat.factorial k : ℝ)⁻¹ : ℂ) * ((iteratedDeriv k f t : ℝ) : ℂ)
      from funext (fun t ↦ ih hk_le t)] at hderiv_R
    have heq := hderiv_R.unique hderiv_L
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hrew : ∫ z : ℂ, F' lam z = ((k + 1 : ℕ) : ℂ) *
        ∫ z : ℂ, dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (lam : ℂ))⁻¹ ^ (k + 2) := by
      simp only [F', mul_assoc]; rw [integral_const_mul]
    rw [hrew] at heq
    have hres := congrArg (fun w : ℂ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * w) heq
    have hlhs : ((k + 1 : ℕ) : ℂ)⁻¹ *
        (-(Real.pi⁻¹ : ℂ) * (((k + 1 : ℕ) : ℂ) *
          ∫ z : ℂ, dbarAlmostAnalyticExt f χ (n - 1) z.re z.im *
            (z - (lam : ℂ))⁻¹ ^ (k + 2))) =
        -(Real.pi⁻¹ : ℂ) *
          ∫ z : ℂ, dbarAlmostAnalyticExt f χ (n - 1) z.re z.im * (z - (lam : ℂ))⁻¹ ^ (k + 2) := by
      field_simp [hk1]
    have hrhs : ((k + 1 : ℕ) : ℂ)⁻¹ *
        (((Nat.factorial k : ℝ)⁻¹ : ℂ) * ((iteratedDeriv (k + 1) f lam : ℝ) : ℂ)) =
        ((Nat.factorial (k + 1) : ℝ)⁻¹ : ℂ) * ((iteratedDeriv (k + 1) f lam : ℝ) : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; rw [mul_inv]; ring
    simpa only [hlhs, hrhs] using hres

end ScalarRepresentation
end LinearPMap
end
