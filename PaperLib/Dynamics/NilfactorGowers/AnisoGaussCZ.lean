module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussL2

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Anisotropic Calderón–Zygmund Weak $(1, 1)$ Estimates

This module establishes uniform weak-type $(1, 1)$ estimates for both:
- the anisotropic Gaussian–dyadic square function `anisoGaussDyadicSq d f`, and
- the Rademacher-signed finite-scale operator `signedGaussDyadicOp d K ε f` (uniformly in the
  scale cutoff `K` and bounded signs `|ε k| ≤ 1`).

## Proof architecture
1. Split $f = (f - E_0 f) + E_0 f$. The fine part $f - E_0 f$ has zero mean on every unit box
   and satisfies $E_k(f - E_0 f) = 0$ for all $k \ge 0$, so `AnisoGaussDecay` yields a direct
   strong-type $(1, 1)$ bound on $\sum_{k \ge 0} |G_k(f - E_0 f)|$.
2. Apply an anisotropic level-$k \ge 0$ Calderón–Zygmund decomposition to the unit-box-constant
   function $f_0 = E_0 f$ at height $t > 0$. The good part $g$ satisfies $\|g\|_\infty \le
   2^{\mathrm{anisoDim}(d)} t$ everywhere and is bounded via the strong $(2, 2)$ estimates of
   `AnisoGaussL2`; the bad part $b = \sum_{Q \in \mathcal{C}} b_Q$ vanishes under $E_k$ off
   $\Omega^* = \bigcup_{Q \in \mathcal{C}} \widetilde{Q}$, and its Gaussian averages are summed
   over $k < r$ via `AnisoGaussTail` and over $k \ge r$ via `AnisoGaussDecay`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.ContinuousPolyVar

section Helpers

/-- $\ell^2 \le \ell^1$ for `ℝ≥0∞`-valued series. -/
private lemma rpow_two_tsum_half_le_tsum (a : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, a k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ∑' k : ℕ, a k := by
  have hsq : ∀ x y : ℝ≥0∞, x ^ (2 : ℝ) + y ^ (2 : ℝ) ≤ (x + y) ^ (2 : ℝ) := fun x y ↦ by
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two, sq, sq, sq,
      add_mul, mul_add, mul_add]
    exact add_le_add le_self_add le_add_self
  have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, a k ^ (2 : ℝ) ≤ (∑ k ∈ s, a k) ^ (2 : ℝ) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, Finset.sum_insert hks]
      exact (add_le_add le_rfl ih).trans (hsq _ _)
  have hsq_tsum : ∑' k : ℕ, a k ^ (2 : ℝ) ≤ (∑' k : ℕ, a k) ^ (2 : ℝ) := by
    rw [tsum_eq_iSup_sum]
    exact iSup_le fun s ↦ (hfin s).trans
      (ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num))
  calc (∑' k : ℕ, a k ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ((∑' k : ℕ, a k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_tsum (by norm_num)
    _ = ∑' k : ℕ, a k := by rw [← ENNReal.rpow_mul]; norm_num

private lemma anisoGaussKernel_nonneg_aux (d k : ℕ) (y : Fin d → ℝ) :
    0 ≤ anisoGaussKernel d k y := by
  rw [anisoGaussKernel_eq_anisoGaussKernelZ]
  exact anisoGaussKernelZ_nonneg d (k : ℤ) y

private lemma norm_anisoGaussKernel_le_aux (d k : ℕ) (y : Fin d → ℝ) :
    ‖anisoGaussKernel d k y‖ ≤ ∏ j : Fin d, (anisoScale j k)⁻¹ := by
  rw [Real.norm_of_nonneg (anisoGaussKernel_nonneg_aux d k y), anisoGaussKernel_def,
    Finset.prod_mul_distrib]
  have h1 : ∏ j : Fin d, (2 : ℝ) ^ (-(k * (j.1 + 1) : ℤ)) = ∏ j : Fin d, (anisoScale j k)⁻¹ := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [anisoScale_def, mul_comm (j.1 + 1) k,
      show (-(k * (j.1 + 1) : ℤ)) = -((k * (j.1 + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  have h2_each : ∀ j : Fin d,
      0 ≤ Real.exp (-Real.pi * (y j / (2 : ℝ) ^ (k * (j.1 + 1))) ^ 2) ∧
      Real.exp (-Real.pi * (y j / (2 : ℝ) ^ (k * (j.1 + 1))) ^ 2) ≤ 1 := fun j ↦
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (by nlinarith [Real.pi_pos, sq_nonneg (y j / (2 : ℝ) ^ (k * (j.1 + 1)))])⟩
  have h2 : ∏ j : Fin d, Real.exp (-Real.pi * (y j / (2 : ℝ) ^ (k * (j.1 + 1))) ^ 2) ≤ 1 := by
    classical
    have hgen : ∀ s : Finset (Fin d),
        ∏ j ∈ s, Real.exp (-Real.pi * (y j / (2 : ℝ) ^ (k * (j.1 + 1))) ^ 2) ≤ 1 := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert j s hjs ih =>
        rw [Finset.prod_insert hjs]
        nlinarith [h2_each j, ih, Finset.prod_nonneg fun i (_ : i ∈ s) ↦ (h2_each i).1]
    exact hgen Finset.univ
  have hpos : 0 ≤ ∏ j : Fin d, (anisoScale j k)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (anisoScale_pos j k).le
  rw [h1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hpos

private lemma measurable_anisoGaussKernel_aux (d k : ℕ) :
    Measurable (anisoGaussKernel d k) := by
  have heq : anisoGaussKernel d k = anisoGaussKernelZ d (k : ℤ) :=
    funext (anisoGaussKernel_eq_anisoGaussKernelZ d k)
  rw [heq]
  exact (continuous_anisoGaussKernelZ d (k : ℤ)).measurable

/-- For `1 ≤ p < ∞`, the Gaussian kernel times any shifted $L^p$ function is integrable at every
point `x : Fin d → ℝ`. -/
public theorem integrable_anisoGaussKernel_mul_of_memLp {d k : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {f : (Fin d → ℝ) → ℂ} (hf : Measurable f)
    (hfLp : MemLp f p volume) (x : Fin d → ℝ) :
    Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k y : ℂ) * f (x + y)) volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hKm : Measurable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k y : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_anisoGaussKernel_aux d k)
  have hfm : Measurable (fun y : Fin d → ℝ ↦ f (x + y)) := hf.comp (measurable_const_add x)
  have hshift_eLp : eLpNorm (fun y : Fin d → ℝ ↦ f (x + y)) p volume = eLpNorm f p volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hfm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable]
    congr 1
    exact lintegral_add_left_eq_self (fun y ↦ ‖f y‖ₑ ^ p.toReal) x
  have hshift_Lp : MemLp (fun y : Fin d → ℝ ↦ f (x + y)) p volume := by
    rw [memLp_iff, hshift_eLp]; exact hfLp.eLpNorm_lt_top
  refine ⟨(hKm.mul hfm).aestronglyMeasurable, ?_⟩
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
  · let M : ℝ := ∏ j : Fin d, (anisoScale j k)⁻¹
    have h1 : ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ) * f (x + y)‖ₑ ≤
        ENNReal.ofReal M * ∫⁻ y : Fin d → ℝ, ‖f (x + y)‖ₑ := by
      rw [← lintegral_const_mul _ hfm.eNorm]
      refine lintegral_mono fun y ↦ ?_
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (norm_anisoGaussKernel_le_aux d k y)) _
    have hfi : ∫⁻ y : Fin d → ℝ, ‖f (x + y)‖ₑ < ⊤ :=
      (memLp_one_iff_integrable.mp hshift_Lp).2
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfi)
  · let pr : ℝ := p.toReal
    have hpr1 : 1 < pr := by
      have := ENNReal.toReal_strict_mono hpt hp_gt1
      simpa using this
    have hpr0 : 0 < pr := by linarith
    let qr : ℝ := pr / (pr - 1)
    have hqr_pos : 0 < qr := div_pos hpr0 (sub_pos.mpr hpr1)
    have hconj : pr.HolderConjugate qr := by
      rw [Real.holderConjugate_iff]
      refine ⟨hpr1, ?_⟩
      dsimp [qr]; field_simp [(sub_pos.mpr hpr1).ne']; ring
    have hK_int : ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ)‖ₑ ^ qr < ⊤ := by
      let M : ℝ := ∏ j : Fin d, (anisoScale j k)⁻¹
      have hM0 : 0 ≤ M := Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (anisoScale_pos j k).le
      have hKzm : Measurable (fun y : Fin d → ℝ ↦ (anisoGaussKernelZ d (k : ℤ) y : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (continuous_anisoGaussKernelZ d (k : ℤ)).measurable
      have hle : ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ)‖ₑ ^ qr ≤
          ENNReal.ofReal (M ^ (qr - 1)) *
            ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d (k : ℤ) y : ℂ)‖ₑ := by
        rw [← lintegral_const_mul _ hKzm.eNorm]
        refine lintegral_mono fun y ↦ ?_
        have hnn := anisoGaussKernel_nonneg_aux d k y
        have hKy : ‖(anisoGaussKernel d k y : ℂ)‖ₑ = ENNReal.ofReal (anisoGaussKernel d k y) := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn]
        have hKz : ‖(anisoGaussKernelZ d (k : ℤ) y : ℂ)‖ₑ =
            ENNReal.ofReal (anisoGaussKernel d k y) := by
          rw [← anisoGaussKernel_eq_anisoGaussKernelZ, hKy]
        rw [hKy, hKz, ENNReal.ofReal_rpow_of_nonneg hnn hqr_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hM0 _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hleM : anisoGaussKernel d k y ≤ M := by
          have := norm_anisoGaussKernel_le_aux d k y
          rwa [Real.norm_of_nonneg hnn] at this
        have hqr1 : 1 < qr := by rw [one_lt_div (sub_pos.mpr hpr1)]; linarith
        have hqr_eq : (qr - 1) + 1 = qr := by ring
        calc anisoGaussKernel d k y ^ qr
            = anisoGaussKernel d k y ^ (qr - 1) * anisoGaussKernel d k y := by
              conv_lhs => rw [← hqr_eq]
              exact Real.rpow_add_one' hnn (by linarith)
          _ ≤ M ^ (qr - 1) * anisoGaussKernel d k y :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hnn hleM (by linarith)) hnn
      rw [lintegral_enorm_anisoGaussKernelZ, mul_one] at hle
      exact hle.trans_lt ENNReal.ofReal_lt_top
    have hf_int : ∫⁻ y : Fin d → ℝ, ‖f (x + y)‖ₑ ^ pr < ⊤ := by
      have hlt := hshift_Lp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hfm.aestronglyMeasurable] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr0)).mp hlt
    have hhold : ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ) * f (x + y)‖ₑ ≤
        (∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ)‖ₑ ^ qr) ^ (1 / qr) *
          (∫⁻ y : Fin d → ℝ, ‖f (x + y)‖ₑ ^ pr) ^ (1 / pr) := by
      have hmul_eq : (fun y : Fin d → ℝ ↦ ‖(anisoGaussKernel d k y : ℂ) * f (x + y)‖ₑ) =
          fun y ↦ ‖(anisoGaussKernel d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ := by
        ext y; exact eNorm_mul _ _
      rw [hmul_eq]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm
        hKm.eNorm.aemeasurable hfm.eNorm.aemeasurable
    exact hhold.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK_int.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf_int.ne))

/-- Pointwise additivity of `anisoGaussAvg d k` for $f_1 \in L^{p_1}$ and $f_2 \in L^{p_2}$
with $1 \le p_1, p_2 < \infty$. -/
public theorem anisoGaussAvg_add_of_memLp {d k : ℕ} {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp₁t : p₁ ≠ ⊤) (hp₂ : 1 ≤ p₂) (hp₂t : p₂ ≠ ⊤)
    {f₁ f₂ : (Fin d → ℝ) → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h1 : MemLp f₁ p₁ volume) (h2 : MemLp f₂ p₂ volume) (x : Fin d → ℝ) :
    anisoGaussAvg d k (fun y ↦ f₁ y + f₂ y) x =
      anisoGaussAvg d k f₁ x + anisoGaussAvg d k f₂ x := by
  simp only [anisoGaussAvg_def]
  have hi1 := integrable_anisoGaussKernel_mul_of_memLp (k := k) hp₁ hp₁t hf₁ h1 x
  have hi2 := integrable_anisoGaussKernel_mul_of_memLp (k := k) hp₂ hp₂t hf₂ h2 x
  have hadd := integral_add hi1 hi2
  simpa only [mul_add] using hadd

/-- Subadditivity of `anisoGaussDyadicSq` for a sum `f = f₁ + f₂` with `f₁ ∈ L^{p₁}`,
`f₂ ∈ L^{p₂}` (`1 ≤ p₁, p₂ < ∞`). -/
public theorem anisoGaussDyadicSq_add_le_of_memLp {d : ℕ} {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp₁t : p₁ ≠ ⊤) (hp₂ : 1 ≤ p₂) (hp₂t : p₂ ≠ ⊤)
    {f₁ f₂ : (Fin d → ℝ) → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h1 : MemLp f₁ p₁ volume) (h2 : MemLp f₂ p₂ volume) (x : Fin d → ℝ) :
    anisoGaussDyadicSq d (fun y ↦ f₁ y + f₂ y) x ≤
      anisoGaussDyadicSq d f₁ x + anisoGaussDyadicSq d f₂ x := by
  let a : ℕ → ℝ≥0∞ := fun k ↦ ‖anisoGaussAvg d k f₁ x - anisoDyadicAvg d k f₁ x‖ₑ
  let b : ℕ → ℝ≥0∞ := fun k ↦ ‖anisoGaussAvg d k f₂ x - anisoDyadicAvg d k f₂ x‖ₑ
  have hpt : ∀ k : ℕ, ‖anisoGaussAvg d k (fun y ↦ f₁ y + f₂ y) x -
      anisoDyadicAvg d k (fun y ↦ f₁ y + f₂ y) x‖ₑ ≤ a k + b k := fun k ↦ by
    have hG := anisoGaussAvg_add_of_memLp (k := k) hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ h1 h2 x
    have hE : anisoDyadicAvg d k (fun y ↦ f₁ y + f₂ y) x =
        anisoDyadicAvg d k f₁ x + anisoDyadicAvg d k f₂ x :=
      anisoDyadicAvg_add (d := d) (k := k)
        (fun m ↦ integrableOn_anisoBox_of_memLp m hp₁ h1)
        (fun m ↦ integrableOn_anisoBox_of_memLp m hp₂ h2) x
    rw [hG, hE, show anisoGaussAvg d k f₁ x + anisoGaussAvg d k f₂ x -
        (anisoDyadicAvg d k f₁ x + anisoDyadicAvg d k f₂ x) =
      (anisoGaussAvg d k f₁ x - anisoDyadicAvg d k f₁ x) +
        (anisoGaussAvg d k f₂ x - anisoDyadicAvg d k f₂ x) by ring]
    exact eNorm_add_le _ _
  have hfin : ∀ s : Finset ℕ,
      (∑ k ∈ s, (a k + b k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        (∑ k ∈ s, a k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑ k ∈ s, b k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro s
    have hlp := ENNReal.Lp_add_le s a b (by norm_num : (1 : ℝ) ≤ 2)
    simpa only [one_div] using hlp
  have htsum : (∑' k : ℕ, (a k + b k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∑' k : ℕ, a k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑' k : ℕ, b k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_nonneg (by norm_num)]
    refine iSup_le fun s ↦ (hfin s).trans (add_le_add ?_ ?_)
    · exact ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num)
    · exact ENNReal.rpow_le_rpow (sum_le_tsum s) (by norm_num)
  calc anisoGaussDyadicSq d (fun y ↦ f₁ y + f₂ y) x
      ≤ (∑' k : ℕ, (a k + b k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦
          ENNReal.rpow_le_rpow (hpt k) (by norm_num)) (by norm_num)
    _ ≤ anisoGaussDyadicSq d f₁ x + anisoGaussDyadicSq d f₂ x := htsum

/-- Pointwise triangle inequality for `anisoGaussAvg` applied to a countable $L^1$ series
`b_tot y = ∑' i, b i y`. -/
private lemma enorm_anisoGaussAvg_tsum_le {d k : ℕ} {ι : Type*} [Countable ι]
    {b_tot : (Fin d → ℝ) → ℂ} {b : ι → (Fin d → ℝ) → ℂ}
    (hb : ∀ i, Measurable (b i)) (hsum_pt : ∀ y, b_tot y = ∑' i, b i y)
    (hsum_l1 : ∑' i, ∫⁻ y : Fin d → ℝ, ‖b i y‖ₑ ≠ ⊤) (x : Fin d → ℝ) :
    ‖anisoGaussAvg d k b_tot x‖ₑ ≤ ∑' i, ‖anisoGaussAvg d k (b i) x‖ₑ := by
  let M : ℝ := ∏ j : Fin d, (anisoScale j k)⁻¹
  have hKm : Measurable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k y : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_anisoGaussKernel_aux d k)
  have hterm_l1 : ∀ i, ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ) * b i (x + y)‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ y : Fin d → ℝ, ‖b i y‖ₑ := fun i ↦ by
    calc ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ) * b i (x + y)‖ₑ
        ≤ ∫⁻ y : Fin d → ℝ, ENNReal.ofReal M * ‖b i (x + y)‖ₑ := by
          refine lintegral_mono fun y ↦ ?_
          rw [eNorm_mul, ← ofReal_norm, Complex.norm_real]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (norm_anisoGaussKernel_le_aux d k y)) _
      _ = ENNReal.ofReal M * ∫⁻ y : Fin d → ℝ, ‖b i (x + y)‖ₑ :=
          lintegral_const_mul _ ((hb i).comp (measurable_const_add x)).eNorm
      _ = ENNReal.ofReal M * ∫⁻ y : Fin d → ℝ, ‖b i y‖ₑ := by
          congr 1
          exact lintegral_add_left_eq_self (fun y ↦ ‖b i y‖ₑ) x
  have htsum_ne : ∑' i, ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ) * b i (x + y)‖ₑ ≠ ⊤ := by
    have hle : ∑' i, ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ) * b i (x + y)‖ₑ ≤
        ENNReal.ofReal M * ∑' i, ∫⁻ y : Fin d → ℝ, ‖b i y‖ₑ := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hterm_l1
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum_l1.lt_top)).ne
  have hG_eq : anisoGaussAvg d k b_tot x = ∑' i, anisoGaussAvg d k (b i) x := by
    simp only [anisoGaussAvg_def]
    have hpt : ∀ y, (anisoGaussKernel d k y : ℂ) * b_tot (x + y) =
        ∑' i, (anisoGaussKernel d k y : ℂ) * b i (x + y) := fun y ↦ by
      rw [hsum_pt (x + y), tsum_mul_left]
    simp_rw [hpt]
    exact integral_tsum
      (fun i ↦ (hKm.mul ((hb i).comp (measurable_const_add x))).aestronglyMeasurable) htsum_ne
  have hsum_norm_ne : ∑' i, ‖anisoGaussAvg d k (b i) x‖ₑ ≠ ⊤ := by
    have hle : ∑' i, ‖anisoGaussAvg d k (b i) x‖ₑ ≤
        ∑' i, ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ) * b i (x + y)‖ₑ :=
      tsum_le_tsum fun i ↦ eNorm_integral_le_lintegral_eNorm _
    exact (hle.trans_lt htsum_ne.lt_top).ne
  have hsumm_nn : Summable fun i ↦ ‖anisoGaussAvg d k (b i) x‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [eNorm_eq_nnNorm] using hsum_norm_ne)
  have hsumm : Summable fun i ↦ ‖anisoGaussAvg d k (b i) x‖ := NNReal.summable_coe.mpr hsumm_nn
  rw [hG_eq, ← ofReal_norm]
  calc ENNReal.ofReal ‖∑' i, anisoGaussAvg d k (b i) x‖
      ≤ ENNReal.ofReal (∑' i, ‖anisoGaussAvg d k (b i) x‖) :=
        ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsumm)
    _ = ∑' i, ‖anisoGaussAvg d k (b i) x‖ₑ := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm]
        simp only [ofReal_norm]

private lemma lintegral_enorm_anisoDyadicAvg_le {d k : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) :
    ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d k f x‖ₑ ≤ ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ := by
  have h := eLpNorm_anisoDyadicAvg_le d k le_rfl hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
      (measurable_anisoDyadicAvg d k f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
      hf.aestronglyMeasurable] at h
  simpa only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] using h

end Helpers

/-! ### 1. Strong $(1, 1)$ Bound on the Unit-Box Fine Part $f - E_0 f$ -/

section FinePart

/-- Strong $(1, 1)$ bound for $\sum_{k \ge 0} |G_k(f - E_0 f)|$: since $f - E_0 f$ has zero mean
on every unit box $Q_{0, m}$ and $E_k(f - E_0 f) = 0$ for all $k \ge 0$, `AnisoGaussDecay`
gives exponential decay $2^{-k}$ in $L^1(\mathbb{R}^d)$. -/
private lemma lintegral_tsum_anisoGaussAvg_fine_le {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) (hf1 : Integrable f volume) :
    let f_fine : (Fin d → ℝ) → ℂ := fun x ↦ f x - anisoDyadicAvg d 0 f x
    (∀ k x, anisoDyadicAvg d k f_fine x = 0) ∧
    ∫⁻ x : Fin d → ℝ, ∑' k : ℕ, ‖anisoGaussAvg d k f_fine x‖ₑ ≤
      ENNReal.ofReal (24 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d) *
        ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ := by
  intro f_fine
  have hf_mem1 : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf1
  have hE0_int : Integrable (anisoDyadicAvg d 0 f) volume :=
    memLp_one_iff_integrable.mp (memLp_anisoDyadicAvg d 0 le_rfl hf hf_mem1)
  have hfine_meas : Measurable f_fine := hf.sub (measurable_anisoDyadicAvg d 0 f)
  have hfine_int : Integrable f_fine volume := hf1.sub hE0_int
  have hfine_l1 : ∫⁻ x : Fin d → ℝ, ‖f_fine x‖ₑ ≤ 2 * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ := by
    calc ∫⁻ x : Fin d → ℝ, ‖f_fine x‖ₑ
        ≤ ∫⁻ x : Fin d → ℝ, (‖f x‖ₑ + ‖anisoDyadicAvg d 0 f x‖ₑ) :=
          lintegral_mono fun _ ↦ eNorm_sub_le
      _ = (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ) + ∫⁻ x : Fin d → ℝ, ‖anisoDyadicAvg d 0 f x‖ₑ :=
          lintegral_add_left hf.eNorm _
      _ ≤ (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ) + ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ :=
          add_le_add le_rfl (lintegral_enorm_anisoDyadicAvg_le hf)
      _ = 2 * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ := by rw [two_mul]
  have hEk_zero : ∀ k x, anisoDyadicAvg d k f_fine x = 0 := fun k x ↦ by
    rw [anisoDyadicAvg_def, setAverage_eq]
    have hsub := integral_sub
      (hf1.integrableOn (s := anisoBox d k (anisoBoxIndex d k x)))
      (hE0_int.integrableOn (s := anisoBox d k (anisoBoxIndex d k x)))
    change (volume.real (anisoBox d k (anisoBoxIndex d k x)))⁻¹ •
      ∫ y in anisoBox d k (anisoBoxIndex d k x), (f y - anisoDyadicAvg d 0 f y) = 0
    rw [hsub, setIntegral_anisoDyadicAvg_of_le (k₁ := 0) (k₂ := k) (Nat.zero_le k)
      (fun _ ↦ hf1.integrableOn) _, sub_self, smul_zero]
  refine ⟨hEk_zero, ?_⟩
  let bm : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun m ↦ (anisoBox d 0 m).indicator f_fine
  have hbm_meas : ∀ m, Measurable (bm m) := fun m ↦
    hfine_meas.indicator (measurableSet_anisoBox d 0 m)
  have hbm_pt : ∀ y, f_fine y = ∑' m : Fin d → ℤ, bm m y := fun y ↦ by
    rw [tsum_eq_single (anisoBoxIndex d 0 y) (fun m hm ↦
      Set.indicator_of_notMem (fun hy ↦ hm (mem_anisoBox_iff.mp hy).symm) _)]
    exact (Set.indicator_of_mem (mem_anisoBox_self d 0 y) _).symm
  have hbm_l1 : ∑' m : Fin d → ℤ, ∫⁻ y : Fin d → ℝ, ‖bm m y‖ₑ =
      ∫⁻ y : Fin d → ℝ, ‖f_fine y‖ₑ := by
    have hterm : ∀ m : Fin d → ℤ, ∫⁻ y : Fin d → ℝ, ‖bm m y‖ₑ =
        ∫⁻ y in anisoBox d 0 m, ‖f_fine y‖ₑ := fun m ↦ by
      rw [← lintegral_indicator (measurableSet_anisoBox d 0 m)]
      exact lintegral_congr fun y ↦ by by_cases hy : y ∈ anisoBox d 0 m <;> simp [bm, hy]
    simp_rw [hterm]
    rw [← lintegral_iUnion (fun m ↦ measurableSet_anisoBox d 0 m) (pairwiseDisjoint_anisoBox d 0),
      iUnion_anisoBox, Measure.restrict_univ]
  have hbm_int : ∀ m, Integrable (bm m) volume := fun m ↦
    hfine_int.indicator (measurableSet_anisoBox d 0 m)
  have hbm_zero : ∀ m, ∫ y in anisoBox d 0 m, bm m y = 0 := fun m ↦ by
    have hcongr : ∫ y in anisoBox d 0 m, bm m y = ∫ y in anisoBox d 0 m, f_fine y :=
      setIntegral_congr_fun (measurableSet_anisoBox d 0 m) fun y hy ↦
        Set.indicator_of_mem hy _
    rw [hcongr]
    have hsub := integral_sub (hf1.integrableOn (s := anisoBox d 0 m))
      (hE0_int.integrableOn (s := anisoBox d 0 m))
    change ∫ y in anisoBox d 0 m, (f y - anisoDyadicAvg d 0 f y) = 0
    rw [hsub, setIntegral_anisoDyadicAvg_of_le (k₁ := 0) (k₂ := 0) le_rfl
      (fun _ ↦ hf1.integrableOn) m, sub_self]
  let C1 : ℝ := 6 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hk_bound : ∀ k : ℕ, ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k f_fine x‖ₑ ≤
      ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(k : ℤ))) * ∫⁻ y : Fin d → ℝ, ‖f_fine y‖ₑ := fun k ↦ by
    have hpt := fun x ↦ enorm_anisoGaussAvg_tsum_le (k := k) hbm_meas hbm_pt
      (by rw [hbm_l1]; exact hfine_int.2.ne) x
    calc ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k f_fine x‖ₑ
        ≤ ∫⁻ x : Fin d → ℝ, ∑' m : Fin d → ℤ, ‖anisoGaussAvg d k (bm m) x‖ₑ :=
          lintegral_mono hpt
      _ = ∑' m : Fin d → ℤ, ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k (bm m) x‖ₑ :=
          lintegral_tsum fun m ↦ (measurable_anisoGaussAvg d k (hbm_meas m)).eNorm.aemeasurable
      _ ≤ ∑' m : Fin d → ℤ,
            ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(k : ℤ))) * ∫⁻ y : Fin d → ℝ, ‖bm m y‖ₑ := by
          refine tsum_le_tsum fun m ↦ ?_
          have hdec := lintegral_enorm_anisoGaussAvg_le_of_box_mean_zero (r := 0) (k := k)
            (Nat.zero_le k) (hbm_int m)
            (fun y hy ↦ Set.indicator_of_notMem hy _) (hbm_zero m)
          simpa only [Nat.cast_zero, sub_zero] using hdec
      _ = ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(k : ℤ))) * ∫⁻ y : Fin d → ℝ, ‖f_fine y‖ₑ := by
          rw [ENNReal.tsum_mul_left, hbm_l1]
  have hgeom : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ≤ ENNReal.ofReal 2 := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
      congr 1; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc ∫⁻ x : Fin d → ℝ, ∑' k : ℕ, ‖anisoGaussAvg d k f_fine x‖ₑ
      = ∑' k : ℕ, ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k f_fine x‖ₑ :=
        lintegral_tsum fun k ↦ (measurable_anisoGaussAvg d k hfine_meas).eNorm.aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(k : ℤ))) *
          ∫⁻ y : Fin d → ℝ, ‖f_fine y‖ₑ := tsum_le_tsum hk_bound
    _ = (∑' k : ℕ, ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(k : ℤ)))) *
          ∫⁻ y : Fin d → ℝ, ‖f_fine y‖ₑ := ENNReal.tsum_mul_right
    _ = (ENNReal.ofReal C1 * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)))) *
          ∫⁻ y : Fin d → ℝ, ‖f_fine y‖ₑ := by
        congr 1
        simp_rw [ENNReal.ofReal_mul hC1_nn]
        exact ENNReal.tsum_mul_left
    _ ≤ (ENNReal.ofReal C1 * ENNReal.ofReal 2) * (2 * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ) :=
        mul_le_mul' (mul_le_mul_right hgeom _) hfine_l1
    _ = ENNReal.ofReal (24 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d) *
          ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
          ← ENNReal.ofReal_mul hC1_nn, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [C1]; ring

end FinePart

/-! ### 2. Anisotropic Level-$k \ge 0$ Calderón–Zygmund Decomposition -/

section AnisoCZ

/-- Maximal anisotropic dyadic boxes of level $k \ge 0$ where $\fint_Q \|f_0\| > t$. -/
private def czBoxes (d : ℕ) (f₀ : (Fin d → ℝ) → ℂ) (t : ℝ) : Set (ℕ × (Fin d → ℤ)) :=
  {q | ENNReal.ofReal t < ⨍⁻ x in anisoBox d q.1 q.2, ‖f₀ x‖ₑ ∂volume ∧
    ∀ k m, q.1 < k → anisoBox d q.1 q.2 ⊆ anisoBox d k m →
      ⨍⁻ x in anisoBox d k m, ‖f₀ x‖ₑ ∂volume ≤ ENNReal.ofReal t}

private lemma pairwiseDisjoint_czBoxes (d : ℕ) (f₀ : (Fin d → ℝ) → ℂ) (t : ℝ) :
    (czBoxes d f₀ t).PairwiseDisjoint (fun q ↦ anisoBox d q.1 q.2) := by
  intro q₁ hq₁ q₂ hq₂ hne
  rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
  · rcases anisoBox_subset_or_disjoint hlt.le q₁.2 q₂.2 with hsub | hdisj
    · exact absurd (hq₂.1.trans_le (hq₁.2 q₂.1 q₂.2 hlt hsub)) (lt_irrefl _)
    · exact hdisj
  · have hm : q₁.2 ≠ q₂.2 := fun h ↦ hne (Prod.ext heq h)
    change Disjoint (anisoBox d q₁.1 q₁.2) (anisoBox d q₂.1 q₂.2)
    rw [heq]
    exact pairwiseDisjoint_anisoBox d q₂.1 hm
  · rcases anisoBox_subset_or_disjoint hgt.le q₂.2 q₁.2 with hsub | hdisj
    · exact absurd (hq₁.1.trans_le (hq₂.2 q₁.1 q₁.2 hgt hsub)) (lt_irrefl _)
    · exact hdisj.symm

private lemma exists_mem_czBoxes {d : ℕ} (hd : 1 ≤ d) {f₀ : (Fin d → ℝ) → ℂ}
    (hf1 : ∫⁻ x, ‖f₀ x‖ₑ ≠ ⊤) {t : ℝ} (ht : 0 < t) {k : ℕ} {m : Fin d → ℤ}
    (havg : ENNReal.ofReal t < ⨍⁻ x in anisoBox d k m, ‖f₀ x‖ₑ ∂volume) :
    ∃ q ∈ czBoxes d f₀ t, anisoBox d k m ⊆ anisoBox d q.1 q.2 := by
  classical
  let x₀ : Fin d → ℝ := anisoBoxCorner d k m
  have hx₀ : x₀ ∈ anisoBox d k m := anisoBoxCorner_mem d k m
  have hbound : ∃ N : ℕ, ∀ k', N ≤ k' →
      ⨍⁻ x in anisoBox d k' (anisoBoxIndex d k' x₀), ‖f₀ x‖ₑ ∂volume ≤ ENNReal.ofReal t := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ x, ‖f₀ x‖ₑ).toReal / t)
    refine ⟨N, fun k' hk' ↦ ?_⟩
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (Or.inl (volume_anisoBox_pos d _ _).ne')
      (Or.inl (volume_anisoBox_ne_top d _ _))]
    calc ∫⁻ x in anisoBox d k' (anisoBoxIndex d k' x₀), ‖f₀ x‖ₑ
        ≤ ∫⁻ x, ‖f₀ x‖ₑ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫⁻ x, ‖f₀ x‖ₑ).toReal := (ENNReal.ofReal_toReal hf1).symm
      _ ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (anisoDim d * k')) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hdim : 1 ≤ anisoDim d := anisoDim_pos hd
          have h2k : (N : ℝ) ≤ (2 : ℝ) ^ (anisoDim d * k') := by
            have h1 : (N : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
            have h2 : (k' : ℝ) ≤ (anisoDim d * k' : ℕ) := by
              exact_mod_cast Nat.le_mul_of_pos_left k' hdim
            have h3 : ((anisoDim d * k' : ℕ) : ℝ) < (2 : ℝ) ^ (anisoDim d * k') := by
              exact_mod_cast Nat.lt_two_pow_self
            linarith
          have hdiv : (∫⁻ x, ‖f₀ x‖ₑ).toReal < t * (N : ℝ) := by
            rwa [div_lt_iff₀ ht, mul_comm] at hN
          nlinarith
      _ = ENNReal.ofReal t * volume (anisoBox d k' (anisoBoxIndex d k' x₀)) := by
          rw [volume_anisoBox, ENNReal.ofReal_mul ht.le]
  obtain ⟨N, hN⟩ := hbound
  let S : Finset ℕ := (Finset.range (max (k + 1) N)).filter fun k' ↦
    ENNReal.ofReal t < ⨍⁻ x in anisoBox d k' (anisoBoxIndex d k' x₀), ‖f₀ x‖ₑ ∂volume
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by rwa [mem_anisoBox_iff.mp hx₀]⟩
  let kMax := S.max' ⟨k, hkS⟩
  have hkMax_gt := (Finset.mem_filter.mp (Finset.max'_mem S ⟨k, hkS⟩)).2
  have hk_le : k ≤ kMax := Finset.le_max' S k hkS
  refine ⟨(kMax, anisoBoxIndex d kMax x₀), ⟨hkMax_gt, fun k' m' hk' hsub ↦ ?_⟩,
    anisoBox_subset_of_le hk_le hx₀ (mem_anisoBox_self d kMax x₀)⟩
  have hx₀' : x₀ ∈ anisoBox d k' m' := hsub (mem_anisoBox_self d kMax x₀)
  rw [← mem_anisoBox_iff.mp hx₀']
  by_contra hgt
  push Not at hgt
  have hk'ltN : k' < N := by
    by_contra hge
    exact (not_le_of_gt hgt) (hN k' (le_of_not_gt hge))
  have hk'S : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
  have := Finset.le_max' S k' hk'S
  omega

/-- Scale-summed off-support $L^1$ bound for a single mean-zero bad piece supported on
`anisoBox d r m`, combining `AnisoGaussTail` ($k < r$) and `AnisoGaussDecay` ($k \ge r$). -/
private lemma tsum_lintegral_bad_piece_le {d r : ℕ} {m : Fin d → ℤ}
    {S : Set (Fin d → ℝ)} (hS : S ⊆ (dilAnisoBox d r m)ᶜ)
    {u : (Fin d → ℝ) → ℂ} (hu_meas : Measurable u) (hu_int : Integrable u volume)
    (hu_supp : ∀ y, y ∉ anisoBox d r m → u y = 0) (hu_zero : ∫ y in anisoBox d r m, u y = 0) :
    ∑' k : ℕ, ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ ≤
      ENNReal.ofReal (2 * (d : ℝ) +
          12 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d) *
        ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
  let C1 : ℝ := 6 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hlt_bound : ∀ k : ℕ, k < r →
      ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ ≤
        ENNReal.ofReal (2 * (d : ℝ) * (2 : ℝ) ^ (-(r - k : ℤ))) *
          ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := fun k hkr ↦
    (lintegral_mono_set hS).trans (lintegral_anisoGaussAvg_tail_le hkr m hu_meas hu_supp)
  have hge_bound : ∀ k : ℕ, r ≤ k →
      ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ ≤
        ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(k - r : ℤ))) *
          ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := fun k hrk ↦
    (setLIntegral_le_lintegral _ _).trans
      (lintegral_enorm_anisoGaussAvg_le_of_box_mean_zero hrk hu_int hu_supp hu_zero)
  have hgeom_lt : ∑ k ∈ Finset.range r, ENNReal.ofReal ((2 : ℝ) ^ (-(r - k : ℤ))) ≤
      ENNReal.ofReal 1 := by
    have hle : ∑ k ∈ Finset.range r, (2 : ℝ) ^ (-(r - k : ℤ)) ≤ 1 := by
      have hrew : ∀ k ∈ Finset.range r,
          (2 : ℝ) ^ (-(r - k : ℤ)) = (1 / 2 : ℝ) ^ (r - k) := fun k hk ↦ by
        have hkr : k < r := Finset.mem_range.mp hk
        rw [show -(r - k : ℤ) = -((r - k : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [Finset.sum_congr rfl hrew]
      have hbij : ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ (r - k) =
          ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ (j + 1) := by
        refine Finset.sum_bij (fun k _ ↦ r - 1 - k)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
          (fun j hj ↦ ⟨r - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun k hk ↦ by congr 1; have := Finset.mem_range.mp hk; omega)
      rw [hbij]
      simp_rw [pow_succ, ← Finset.sum_mul]
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
        show ((1 / 2 : ℝ) ^ r - 1) / (1 / 2 - 1) * (1 / 2) = 1 - (1 / 2 : ℝ) ^ r by ring]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
      linarith
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ zpow_nonneg (by norm_num) _]
    exact ENNReal.ofReal_le_ofReal hle
  have hgeom_ge : ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) ≤ ENNReal.ofReal 2 := by
    have hterm : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := fun j ↦ by
      congr 1; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsplit_le : ∑' k : ℕ, ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ ≤
      (∑ k ∈ Finset.range r, ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ) +
        ∑' j : ℕ, ∫⁻ x in S, ‖anisoGaussAvg d (j + r) u x‖ₑ := by
    classical
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let g : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ
    have hpart : ∑ k ∈ s, g k =
        (∑ k ∈ s.filter (· < r), g k) + ∑ k ∈ s.filter (fun k ↦ ¬ k < r), g k :=
      (Finset.sum_filter_add_sum_filter_not s (· < r) g).symm
    rw [hpart]
    refine add_le_add
      (Finset.sum_le_sum_of_subset fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) ?_
    have himg : ∑ k ∈ s.filter (fun k ↦ ¬ k < r), g k =
        ∑ j ∈ (s.filter (fun k ↦ ¬ k < r)).image (· - r), g (j + r) := by
      rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        omega)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := (Finset.mem_filter.mp hk).2
      congr 1; omega
    rw [himg]
    exact sum_le_tsum _
  have hpart1 : ∑ k ∈ Finset.range r, ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ ≤
      ENNReal.ofReal (2 * (d : ℝ)) * ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
    calc ∑ k ∈ Finset.range r, ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ
        ≤ ∑ k ∈ Finset.range r,
            ENNReal.ofReal (2 * (d : ℝ) * (2 : ℝ) ^ (-(r - k : ℤ))) *
              ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ :=
          Finset.sum_le_sum fun k hk ↦ hlt_bound k (Finset.mem_range.mp hk)
      _ = (ENNReal.ofReal (2 * (d : ℝ)) *
            ∑ k ∈ Finset.range r, ENNReal.ofReal ((2 : ℝ) ^ (-(r - k : ℤ)))) *
            ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ (ENNReal.ofReal (2 * (d : ℝ)) * ENNReal.ofReal 1) * ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ :=
          mul_le_mul_left (mul_le_mul_right hgeom_lt _) _
      _ = ENNReal.ofReal (2 * (d : ℝ)) * ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
          rw [ENNReal.ofReal_one, mul_one]
  have hpart2 : ∑' j : ℕ, ∫⁻ x in S, ‖anisoGaussAvg d (j + r) u x‖ₑ ≤
      ENNReal.ofReal (2 * C1) * ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
    calc ∑' j : ℕ, ∫⁻ x in S, ‖anisoGaussAvg d (j + r) u x‖ₑ
        ≤ ∑' j : ℕ, ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(j : ℤ))) *
            ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
          refine tsum_le_tsum fun j ↦ ?_
          have h := hge_bound (j + r) (Nat.le_add_left r j)
          simpa only [Nat.cast_add, add_sub_cancel_right] using h
      _ = (ENNReal.ofReal C1 * ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))) *
            ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
          rw [ENNReal.tsum_mul_right]; congr 1
          simp_rw [ENNReal.ofReal_mul hC1_nn]; exact ENNReal.tsum_mul_left
      _ ≤ (ENNReal.ofReal C1 * ENNReal.ofReal 2) * ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ :=
          mul_le_mul_left (mul_le_mul_right hgeom_ge _) _
      _ = ENNReal.ofReal (2 * C1) * ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
          rw [← ENNReal.ofReal_mul hC1_nn, mul_comm C1 2]
  calc ∑' k : ℕ, ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ
      ≤ (∑ k ∈ Finset.range r, ∫⁻ x in S, ‖anisoGaussAvg d k u x‖ₑ) +
          ∑' j : ℕ, ∫⁻ x in S, ‖anisoGaussAvg d (j + r) u x‖ₑ := hsplit_le
    _ ≤ (ENNReal.ofReal (2 * (d : ℝ)) * ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ) +
          (ENNReal.ofReal (2 * C1) * ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (2 * (d : ℝ) +
          12 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d) *
          ∫⁻ y : Fin d → ℝ, ‖u y‖ₑ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; dsimp [C1]; ring

/-- Full anisotropic Calderón–Zygmund decomposition for a unit-box-constant $L^1$ function $f_0$. -/
private lemma exists_anisoCZ_decomp_of_unit_const {d : ℕ} (hd : 1 ≤ d)
    {f₀ : (Fin d → ℝ) → ℂ} (hf₀ : Measurable f₀) (hf₀1 : Integrable f₀ volume)
    (hconst0 : ∀ m : Fin d → ℤ, ∀ x ∈ anisoBox d 0 m, ∀ y ∈ anisoBox d 0 m, f₀ x = f₀ y)
    {t : ℝ} (ht : 0 < t) :
    ∃ (Ωstar : Set (Fin d → ℝ)) (g b : (Fin d → ℝ) → ℂ),
      MeasurableSet Ωstar ∧ Measurable g ∧ Measurable b ∧
      (∀ x, f₀ x = g x + b x) ∧
      ENNReal.ofReal t * volume Ωstar ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * ∫⁻ x, ‖f₀ x‖ₑ ∧
      (∀ x, ‖g x‖ ≤ (2 : ℝ) ^ anisoDim d * t) ∧
      ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f₀ x‖ₑ ∧
      Integrable b volume ∧
      (∀ x ∉ Ωstar, ∀ k : ℕ, anisoDyadicAvg d k b x = 0) ∧
      ∫⁻ x in Ωstarᶜ, ∑' k : ℕ, ‖anisoGaussAvg d k b x‖ₑ ≤
        ENNReal.ofReal (4 * (d : ℝ) +
          24 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d) *
            ∫⁻ x, ‖f₀ x‖ₑ := by
  classical
  let 𝒞 := czBoxes d f₀ t
  let Ω : Set (Fin d → ℝ) := ⋃ q ∈ 𝒞, anisoBox d q.1 q.2
  let Ωstar : Set (Fin d → ℝ) := ⋃ q ∈ 𝒞, dilAnisoBox d q.1 q.2
  have hΩ_meas : MeasurableSet Ω :=
    MeasurableSet.biUnion (Set.to_countable 𝒞) fun q _ ↦ measurableSet_anisoBox d q.1 q.2
  have hΩstar_meas : MeasurableSet Ωstar :=
    MeasurableSet.biUnion (Set.to_countable 𝒞) fun q _ ↦ measurableSet_dilAnisoBox d q.1 q.2
  have hΩ_sub : Ω ⊆ Ωstar := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨q, hq, hxq⟩
    exact Set.mem_iUnion₂.mpr ⟨q, hq, anisoBox_subset_dilAnisoBox d q.1 q.2 hxq⟩
  have hΩstar_vol : ENNReal.ofReal t * volume Ωstar ≤
      ENNReal.ofReal ((3 : ℝ) ^ d) * ∫⁻ x, ‖f₀ x‖ₑ := by
    calc ENNReal.ofReal t * volume Ωstar
        ≤ ENNReal.ofReal t * ∑' q : 𝒞, volume (dilAnisoBox d q.1.1 q.1.2) := by
          refine mul_le_mul_right ?_ _
          rw [show Ωstar = ⋃ q : 𝒞, dilAnisoBox d q.1.1 q.1.2 by ext x; simp [Ωstar]]
          exact measure_iUnion_le _
      _ = ENNReal.ofReal ((3 : ℝ) ^ d) *
            ∑' q : 𝒞, ENNReal.ofReal t * volume (anisoBox d q.1.1 q.1.2) := by
          simp_rw [volume_dilAnisoBox, ENNReal.tsum_mul_left]
          rw [← mul_assoc, mul_comm (ENNReal.ofReal t), mul_assoc]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * ∑' q : 𝒞, ∫⁻ x in anisoBox d q.1.1 q.1.2, ‖f₀ x‖ₑ := by
          refine mul_le_mul_right (tsum_le_tsum fun q ↦ ?_) _
          have hlt := q.2.1
          rw [setLAverage_eq] at hlt
          exact ((ENNReal.lt_div_iff_mul_lt (.inl (volume_anisoBox_pos d _ _).ne')
            (.inl (volume_anisoBox_ne_top d _ _))).mp hlt).le
      _ = ENNReal.ofReal ((3 : ℝ) ^ d) * ∫⁻ x in Ω, ‖f₀ x‖ₑ := by
          congr 1
          rw [lintegral_biUnion (Set.to_countable 𝒞) (fun q _ ↦ measurableSet_anisoBox d q.1 q.2)
            (pairwiseDisjoint_czBoxes d f₀ t)]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * ∫⁻ x, ‖f₀ x‖ₑ :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  let g : (Fin d → ℝ) → ℂ := fun x ↦
    if h : ∃ q ∈ 𝒞, x ∈ anisoBox d q.1 q.2 then
      ⨍ y in anisoBox d (Classical.choose h).1 (Classical.choose h).2, f₀ y
    else f₀ x
  let b : (Fin d → ℝ) → ℂ := fun x ↦ f₀ x - g x
  have hg_on_Q : ∀ q ∈ 𝒞, ∀ x ∈ anisoBox d q.1 q.2, g x = ⨍ y in anisoBox d q.1 q.2, f₀ y := by
    intro q hq x hx
    have hex : ∃ q' ∈ 𝒞, x ∈ anisoBox d q'.1 q'.2 := ⟨q, hq, hx⟩
    simp only [g, hex, ↓reduceDIte]
    obtain ⟨hq', hx'⟩ := Classical.choose_spec hex
    have hEq : Classical.choose hex = q := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_czBoxes d f₀ t hq' hq hne) hx' hx
    rw [hEq]
  have hg_off : ∀ x ∉ Ω, g x = f₀ x := fun x hx ↦ by
    have hno : ¬ ∃ q ∈ 𝒞, x ∈ anisoBox d q.1 q.2 := fun ⟨q, hq, hxq⟩ ↦
      hx (Set.mem_biUnion hq hxq)
    simp only [g, hno, ↓reduceDIte]
  have hg_meas : Measurable g := by
    intro S hS
    have hpre : g ⁻¹' S =
        (Ωᶜ ∩ f₀ ⁻¹' S) ∪
          ⋃ q ∈ 𝒞, if (⨍ y in anisoBox d q.1 q.2, f₀ y) ∈ S then anisoBox d q.1 q.2 else ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion, exists_prop]
      by_cases hx : x ∈ Ω
      · obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
        rw [hg_on_Q q hq x hxq]
        constructor
        · intro hmem; exact Or.inr ⟨q, hq, by simpa only [hmem, ↓reduceIte] using hxq⟩
        · rintro (⟨hno, _⟩ | ⟨q', hq', hxq'⟩)
          · exact (hno hx).elim
          · split_ifs at hxq' with hmem
            · have hEq : q' = q := by
                by_contra hne
                exact Set.disjoint_left.mp (pairwiseDisjoint_czBoxes d f₀ t hq' hq hne) hxq' hxq
              rwa [← hEq]
            · exact hxq'.elim
      · rw [hg_off x hx]
        constructor
        · intro hmem; exact Or.inl ⟨hx, hmem⟩
        · rintro (⟨_, hmem⟩ | ⟨q', hq', hxq'⟩)
          · exact hmem
          · split_ifs at hxq' with _
            · exact (hx (Set.mem_biUnion hq' hxq')).elim
            · exact hxq'.elim
    rw [hpre]
    refine (hΩ_meas.compl.inter (hf₀ hS)).union
      (MeasurableSet.biUnion (Set.to_countable 𝒞) fun q _ ↦ ?_)
    split_ifs
    · exact measurableSet_anisoBox d q.1 q.2
    · exact MeasurableSet.empty
  have hb_meas : Measurable b := hf₀.sub hg_meas
  have havg_enorm : ∀ (k : ℕ) (m : Fin d → ℤ),
      ‖⨍ y in anisoBox d k m, f₀ y‖ₑ ≤ ⨍⁻ y in anisoBox d k m, ‖f₀ y‖ₑ ∂volume := fun k m ↦ by
    rw [setAverage_eq, setLAverage_eq, eNorm_smul, Measure.real_def,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos
        (ENNReal.toReal_pos (volume_anisoBox_pos d k m).ne' (volume_anisoBox_ne_top d k m)),
      ENNReal.ofReal_toReal (volume_anisoBox_ne_top d k m), ENNReal.div_eq_inv_mul]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  have hg_l1 : ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f₀ x‖ₑ := by
    rw [← lintegral_add_compl (fun x ↦ ‖g x‖ₑ) hΩ_meas,
      ← lintegral_add_compl (fun x ↦ ‖f₀ x‖ₑ) hΩ_meas]
    refine add_le_add ?_ (le_of_eq (setLIntegral_congr_fun hΩ_meas.compl
      fun x hx ↦ by rw [hg_off x hx]))
    rw [lintegral_biUnion (Set.to_countable 𝒞) (fun q _ ↦ measurableSet_anisoBox d q.1 q.2)
      (pairwiseDisjoint_czBoxes d f₀ t),
      lintegral_biUnion (Set.to_countable 𝒞) (fun q _ ↦ measurableSet_anisoBox d q.1 q.2)
      (pairwiseDisjoint_czBoxes d f₀ t)]
    refine tsum_le_tsum fun q ↦ ?_
    rw [setLIntegral_congr_fun (measurableSet_anisoBox d q.1.1 q.1.2)
      (fun x hx ↦ by rw [hg_on_Q q.1 q.2 x hx]), setLIntegral_const]
    calc ‖⨍ y in anisoBox d q.1.1 q.1.2, f₀ y‖ₑ * volume (anisoBox d q.1.1 q.1.2)
        ≤ (⨍⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ ∂volume) * volume (anisoBox d q.1.1 q.1.2) :=
          mul_le_mul_left (havg_enorm q.1.1 q.1.2) _
      _ = ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ := by
          rw [setLAverage_eq, ENNReal.div_mul_cancel (volume_anisoBox_pos d _ _).ne'
            (volume_anisoBox_ne_top d _ _)]
  have hg_int : Integrable g volume := ⟨hg_meas.aestronglyMeasurable, hg_l1.trans_lt hf₀1.2⟩
  have hb_int : Integrable b volume := hf₀1.sub hg_int
  have hg_bound : ∀ x, ‖g x‖ ≤ (2 : ℝ) ^ anisoDim d * t := by
    intro x
    by_cases hx : x ∈ Ω
    · obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
      rw [hg_on_Q q hq x hxq]
      let pIdx := anisoBoxIndex d (q.1 + 1) x
      have hsubp : anisoBox d q.1 q.2 ⊆ anisoBox d (q.1 + 1) pIdx :=
        anisoBox_subset_of_le (Nat.le_succ q.1) hxq (mem_anisoBox_self d (q.1 + 1) x)
      have hp_le := hq.2 (q.1 + 1) pIdx (Nat.lt_succ_self q.1) hsubp
      rw [setLAverage_eq] at hp_le
      have hvol_ratio : volume (anisoBox d (q.1 + 1) pIdx) =
          ENNReal.ofReal ((2 : ℝ) ^ anisoDim d) * volume (anisoBox d q.1 q.2) := by
        rw [volume_anisoBox, volume_anisoBox, mul_add, mul_one, pow_add,
          ENNReal.ofReal_mul (by positivity), mul_comm]
      have hnorm_e : ‖⨍ y in anisoBox d q.1 q.2, f₀ y‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) := by
        refine (havg_enorm q.1 q.2).trans ?_
        rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (Or.inl (volume_anisoBox_pos d q.1 q.2).ne')
          (Or.inl (volume_anisoBox_ne_top d q.1 q.2))]
        calc ∫⁻ y in anisoBox d q.1 q.2, ‖f₀ y‖ₑ
            ≤ ∫⁻ y in anisoBox d (q.1 + 1) pIdx, ‖f₀ y‖ₑ := lintegral_mono_set hsubp
          _ ≤ ENNReal.ofReal t * volume (anisoBox d (q.1 + 1) pIdx) := by
              rwa [ENNReal.div_le_iff_le_mul (Or.inl (volume_anisoBox_pos d (q.1 + 1) pIdx).ne')
                (Or.inl (volume_anisoBox_ne_top d (q.1 + 1) pIdx))] at hp_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * volume (anisoBox d q.1 q.2) := by
              rw [hvol_ratio, ENNReal.ofReal_mul (by positivity)]; ring
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hnorm_e
    · rw [hg_off x hx]
      have hQ0_le : ⨍⁻ y in anisoBox d 0 (anisoBoxIndex d 0 x), ‖f₀ y‖ₑ ∂volume ≤
          ENNReal.ofReal t := by
        by_contra hgt
        push Not at hgt
        obtain ⟨q, hq, hsub⟩ := exists_mem_czBoxes hd hf₀1.2.ne ht hgt
        exact hx (Set.mem_iUnion₂.mpr ⟨q, hq, hsub (mem_anisoBox_self d 0 x)⟩)
      have hval : ⨍⁻ y in anisoBox d 0 (anisoBoxIndex d 0 x), ‖f₀ y‖ₑ ∂volume = ‖f₀ x‖ₑ := by
        rw [setLAverage_eq, setLIntegral_congr_fun (measurableSet_anisoBox d 0 _)
          (fun y hy ↦ by rw [hconst0 (anisoBoxIndex d 0 x) y hy x (mem_anisoBox_self d 0 x)]),
          setLIntegral_const, mul_div_assoc,
          ENNReal.div_self (volume_anisoBox_pos d 0 _).ne' (volume_anisoBox_ne_top d 0 _), mul_one]
      rw [hval, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ht.le] at hQ0_le
      calc ‖f₀ x‖ ≤ t := hQ0_le
        _ = 1 * t := (one_mul t).symm
        _ ≤ (2 : ℝ) ^ anisoDim d * t :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) ht.le
  -- Decompose `b = ∑' q : 𝒞, bq q`.
  let bq : 𝒞 → (Fin d → ℝ) → ℂ := fun q ↦ (anisoBox d q.1.1 q.1.2).indicator b
  have hbq_meas : ∀ q : 𝒞, Measurable (bq q) := fun q ↦
    hb_meas.indicator (measurableSet_anisoBox d q.1.1 q.1.2)
  have hbq_int : ∀ q : 𝒞, Integrable (bq q) volume := fun q ↦
    hb_int.indicator (measurableSet_anisoBox d q.1.1 q.1.2)
  have hbq_pt : ∀ y, b y = ∑' q : 𝒞, bq q y := fun y ↦ by
    by_cases hy : y ∈ Ω
    · obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
      rw [tsum_eq_single (⟨q, hq⟩ : 𝒞) (fun q' hne ↦ by
        have hdisj := pairwiseDisjoint_czBoxes d f₀ t q'.2 hq (fun h ↦ hne (Subtype.ext h))
        exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hyq) _)]
      exact (Set.indicator_of_mem hyq b).symm
    · have hb0 : b y = 0 := by simp [b, hg_off y hy]
      have h0 : ∀ q : 𝒞, bq q y = 0 := fun q ↦
        Set.indicator_of_notMem (fun hyq ↦ hy (Set.mem_biUnion q.2 hyq)) _
      simp [hb0, h0]
  have hbq_l1_le : ∀ q : 𝒞, ∫⁻ y : Fin d → ℝ, ‖bq q y‖ₑ ≤
      2 * ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ := fun q ↦ by
    have heq : ∫⁻ y : Fin d → ℝ, ‖bq q y‖ₑ = ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖b y‖ₑ := by
      rw [← lintegral_indicator (measurableSet_anisoBox d q.1.1 q.1.2)]
      exact lintegral_congr fun y ↦ by
        by_cases hy : y ∈ anisoBox d q.1.1 q.1.2 <;> simp [bq, hy]
    rw [heq]
    calc ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖b y‖ₑ
        ≤ ∫⁻ y in anisoBox d q.1.1 q.1.2, (‖f₀ y‖ₑ + ‖g y‖ₑ) :=
          setLIntegral_mono' (measurableSet_anisoBox d q.1.1 q.1.2) fun _ _ ↦ eNorm_sub_le
      _ = (∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ) +
            ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖g y‖ₑ := lintegral_add_left hf₀.eNorm _
      _ ≤ (∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ) +
            ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ := by
          refine add_le_add le_rfl ?_
          rw [setLIntegral_congr_fun (measurableSet_anisoBox d q.1.1 q.1.2)
            (fun y hy ↦ by rw [hg_on_Q q.1 q.2 y hy]), setLIntegral_const]
          calc ‖⨍ y in anisoBox d q.1.1 q.1.2, f₀ y‖ₑ * volume (anisoBox d q.1.1 q.1.2)
              ≤ (⨍⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ ∂volume) *
                  volume (anisoBox d q.1.1 q.1.2) :=
                mul_le_mul_left (havg_enorm q.1.1 q.1.2) _
            _ = ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ := by
                rw [setLAverage_eq, ENNReal.div_mul_cancel (volume_anisoBox_pos d _ _).ne'
                  (volume_anisoBox_ne_top d _ _)]
      _ = 2 * ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ := by rw [two_mul]
  have hbq_sum_l1 : ∑' q : 𝒞, ∫⁻ y : Fin d → ℝ, ‖bq q y‖ₑ ≤ 2 * ∫⁻ x, ‖f₀ x‖ₑ := by
    calc ∑' q : 𝒞, ∫⁻ y : Fin d → ℝ, ‖bq q y‖ₑ
        ≤ ∑' q : 𝒞, 2 * ∫⁻ y in anisoBox d q.1.1 q.1.2, ‖f₀ y‖ₑ :=
          tsum_le_tsum hbq_l1_le
      _ = 2 * ∫⁻ x in Ω, ‖f₀ x‖ₑ := by
          rw [ENNReal.tsum_mul_left, lintegral_biUnion (Set.to_countable 𝒞)
            (fun q _ ↦ measurableSet_anisoBox d q.1 q.2) (pairwiseDisjoint_czBoxes d f₀ t)]
      _ ≤ 2 * ∫⁻ x, ‖f₀ x‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  have hbq_sum_ne : ∑' q : 𝒞, ∫⁻ y : Fin d → ℝ, ‖bq q y‖ₑ ≠ ⊤ :=
    (hbq_sum_l1.trans_lt (ENNReal.mul_lt_top (by norm_num) hf₀1.2)).ne
  have hbq_zero : ∀ q : 𝒞, ∫ y in anisoBox d q.1.1 q.1.2, bq q y = 0 := fun q ↦ by
    have hcongr : ∫ y in anisoBox d q.1.1 q.1.2, bq q y =
        ∫ y in anisoBox d q.1.1 q.1.2, (f₀ y - ⨍ z in anisoBox d q.1.1 q.1.2, f₀ z) :=
      setIntegral_congr_fun (measurableSet_anisoBox d q.1.1 q.1.2) fun y hy ↦ by
        simp [bq, b, hy, hg_on_Q q.1 q.2 y hy]
    have hconst_int : IntegrableOn (fun _ : Fin d → ℝ ↦ ⨍ z in anisoBox d q.1.1 q.1.2, f₀ z)
        (anisoBox d q.1.1 q.1.2) volume :=
      integrableOn_const (volume_anisoBox_ne_top d _ _)
    rw [hcongr, integral_sub hf₀1.integrableOn hconst_int, setIntegral_const, setAverage_eq,
      smul_smul, Measure.real_def,
      mul_inv_cancel₀ (ENNReal.toReal_pos (volume_anisoBox_pos d _ _).ne'
        (volume_anisoBox_ne_top d _ _)).ne', one_smul, sub_self]
  -- `E_k b x = 0` for all `x ∉ Ωstar` via `integral_tsum` of `bq q` on `Q`.
  have hEb_zero : ∀ x ∉ Ωstar, ∀ k : ℕ, anisoDyadicAvg d k b x = 0 := by
    intro x hx k
    have hxΩ : x ∉ Ω := fun h ↦ hx (hΩ_sub h)
    rw [anisoDyadicAvg_def, setAverage_eq]
    suffices h : ∫ y in anisoBox d k (anisoBoxIndex d k x), b y = 0 by rw [h, smul_zero]
    let Q := anisoBox d k (anisoBoxIndex d k x)
    have hsum_Q : ∑' q : 𝒞, ∫⁻ y in Q, ‖bq q y‖ₑ ≠ ⊤ :=
      ((tsum_le_tsum fun q ↦ setLIntegral_le_lintegral Q _).trans_lt hbq_sum_ne.lt_top).ne
    have hint_eq : ∫ y in Q, b y = ∑' q : 𝒞, ∫ y in Q, bq q y := by
      simp_rw [hbq_pt]
      exact integral_tsum (fun q ↦ (hbq_meas q).aestronglyMeasurable) hsum_Q
    rw [hint_eq]
    have hzero_term : ∀ q : 𝒞, ∫ y in Q, bq q y = 0 := fun q ↦ by
      rcases le_total q.1.1 k with hle | hle
      · rcases anisoBox_subset_or_disjoint hle q.1.2 (anisoBoxIndex d k x) with hsub | hdisj
        · dsimp only [Q]
          rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_anisoBox d k _) hsub
            (fun y hy ↦ Set.indicator_of_notMem hy.2 _)]
          exact hbq_zero q
        · exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
            Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hy) _
      · rcases anisoBox_subset_or_disjoint hle (anisoBoxIndex d k x) q.1.2 with hsub | hdisj
        · exact (hxΩ (Set.mem_iUnion₂.mpr ⟨q.1, q.2, hsub (mem_anisoBox_self d k x)⟩)).elim
        · exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
            Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hy) _
    simp [hzero_term]
  let Cpiece : ℝ := 2 * (d : ℝ) + 12 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d
  have hbad_l1 : ∫⁻ x in Ωstarᶜ, ∑' k : ℕ, ‖anisoGaussAvg d k b x‖ₑ ≤
      ENNReal.ofReal (4 * (d : ℝ) +
        24 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d) * ∫⁻ x, ‖f₀ x‖ₑ := by
    calc ∫⁻ x in Ωstarᶜ, ∑' k : ℕ, ‖anisoGaussAvg d k b x‖ₑ
        = ∑' k : ℕ, ∫⁻ x in Ωstarᶜ, ‖anisoGaussAvg d k b x‖ₑ :=
          lintegral_tsum fun k ↦ (measurable_anisoGaussAvg d k hb_meas).eNorm.aemeasurable
      _ ≤ ∑' k : ℕ, ∫⁻ x in Ωstarᶜ, ∑' q : 𝒞, ‖anisoGaussAvg d k (bq q) x‖ₑ :=
          tsum_le_tsum fun k ↦ setLIntegral_mono' hΩstar_meas.compl fun x _ ↦
            enorm_anisoGaussAvg_tsum_le hbq_meas hbq_pt hbq_sum_ne x
      _ = ∑' k : ℕ, ∑' q : 𝒞, ∫⁻ x in Ωstarᶜ, ‖anisoGaussAvg d k (bq q) x‖ₑ :=
          tsum_congr fun k ↦
            lintegral_tsum fun q ↦ (measurable_anisoGaussAvg d k (hbq_meas q)).eNorm.aemeasurable
      _ = ∑' q : 𝒞, ∑' k : ℕ, ∫⁻ x in Ωstarᶜ, ‖anisoGaussAvg d k (bq q) x‖ₑ := tsum_comm
      _ ≤ ∑' q : 𝒞, ENNReal.ofReal Cpiece * ∫⁻ y : Fin d → ℝ, ‖bq q y‖ₑ :=
          tsum_le_tsum fun q ↦ tsum_lintegral_bad_piece_le
            (Set.compl_subset_compl.mpr fun x hx ↦ Set.mem_iUnion₂.mpr ⟨q.1, q.2, hx⟩)
            (hbq_meas q) (hbq_int q) (fun y hy ↦ Set.indicator_of_notMem hy _) (hbq_zero q)
      _ = ENNReal.ofReal Cpiece * ∑' q : 𝒞, ∫⁻ y : Fin d → ℝ, ‖bq q y‖ₑ :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal Cpiece * (2 * ∫⁻ x, ‖f₀ x‖ₑ) :=
          mul_le_mul_right hbq_sum_l1 _
      _ = ENNReal.ofReal (4 * (d : ℝ) +
            24 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d) * ∫⁻ x, ‖f₀ x‖ₑ := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
            ← ENNReal.ofReal_mul (by dsimp [Cpiece]; positivity)]
          congr 2; dsimp [Cpiece]; ring
  exact ⟨Ωstar, g, b, hΩstar_meas, hg_meas, hb_meas, fun x ↦ by simp [b],
    hΩstar_vol, hg_bound, hg_l1, hb_int, hEb_zero, hbad_l1⟩

end AnisoCZ

/-! ### 3. Weak-Type $(1, 1)$ Estimates -/

section WeakTypeOne

private lemma ennreal_le_of_mul_le_mul_left {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (h : a * b ≤ a * c) : b ≤ c := by
  calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
    _ ≤ a⁻¹ * (a * c) := mul_le_mul_right h _
    _ = c := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- Abstract anisotropic Calderón–Zygmund weak-type $(1, 1)$ machine: any subadditive operator `U`
that is strong $(2, 2)$ with constant `C2` and dominated pointwise by $\sum_{k \ge 0} |G_k u|$
whenever $E_k u(x) = 0$ for all $k$ satisfies weak-type $(1, 1)$ with constant depending only on
`d` and `C2`. -/
private lemma weakType_one_of_l2_and_tsum {d : ℕ} (hd : 1 ≤ d) {C2 : ℝ} (hC2_pos : 0 < C2)
    (U : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ≥0∞)
    (hU_meas : ∀ u, Measurable u → Measurable (U u))
    (hU_add : ∀ u₁ u₂, Measurable u₁ → Measurable u₂ → Integrable u₁ volume → Integrable u₂ volume →
      ∀ x, U (fun y ↦ u₁ y + u₂ y) x ≤ U u₁ x + U u₂ x)
    (hU_tsum : ∀ u, Measurable u → ∀ x, (∀ k : ℕ, anisoDyadicAvg d k u x = 0) →
      U u x ≤ ∑' k : ℕ, ‖anisoGaussAvg d k u x‖ₑ)
    (hU_l2 : ∀ u, Measurable u → MemLp u 2 volume →
      ∫⁻ x : Fin d → ℝ, U u x ^ (2 : ℝ) ≤ ENNReal.ofReal C2 * ∫⁻ x : Fin d → ℝ, ‖u x‖ₑ ^ (2 : ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hf1 : Integrable f volume)
    {t : ℝ} (ht : 0 < t) :
    let Cf : ℝ := 24 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d
    let Cb : ℝ := 4 * (d : ℝ) + Cf
    ENNReal.ofReal t * volume {x : Fin d → ℝ | ENNReal.ofReal t < U f x} ≤
      ENNReal.ofReal (3 * Cf + (3 : ℝ) ^ d + 9 * C2 * (2 : ℝ) ^ anisoDim d + 3 * Cb) *
        ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ := by
  intro Cf Cb
  have hf_mem1 : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf1
  let f₀ : (Fin d → ℝ) → ℂ := anisoDyadicAvg d 0 f
  let f_fine : (Fin d → ℝ) → ℂ := fun x ↦ f x - f₀ x
  have hf₀_meas : Measurable f₀ := measurable_anisoDyadicAvg d 0 f
  have hf₀_int : Integrable f₀ volume :=
    memLp_one_iff_integrable.mp (memLp_anisoDyadicAvg d 0 le_rfl hf hf_mem1)
  have hf₀_l1 : ∫⁻ x, ‖f₀ x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := lintegral_enorm_anisoDyadicAvg_le hf
  have hfine_meas : Measurable f_fine := hf.sub hf₀_meas
  have hfine_int : Integrable f_fine volume := hf1.sub hf₀_int
  obtain ⟨hEf_zero, hfine_sum⟩ := lintegral_tsum_anisoGaussAvg_fine_le hf hf1
  obtain ⟨Ωstar, g, b, hΩstar_meas, hg_meas, hb_meas, hf₀_eq, hΩstar_vol, hg_bound, hg_l1,
    hb_int, hEb_zero, hbad_sum⟩ :=
    exists_anisoCZ_decomp_of_unit_const hd hf₀_meas hf₀_int
      (fun m _ hx _ hy ↦ anisoDyadicAvg_const_on_box d 0 f m hx hy) ht
  have hg_int : Integrable g volume := ⟨hg_meas.aestronglyMeasurable, hg_l1.trans_lt hf₀_int.2⟩
  have hg_l2 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ := by
    calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ‖g x‖ₑ := by
          refine lintegral_mono fun x ↦ ?_
          rw [ENNReal.rpow_two, sq]
          exact mul_le_mul_left
            (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hg_bound x)) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖g x‖ₑ :=
          lintegral_const_mul _ hg_meas.eNorm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ :=
          mul_le_mul_right (hg_l1.trans hf₀_l1) _
  have hg_mem2 : MemLp g 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg_meas.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (hg_l2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf1.2)).ne
  have hpt_sub : ∀ x, U f x ≤ U f_fine x + U g x + U b x := fun x ↦ by
    have hf_eq1 : f = fun y ↦ f_fine y + f₀ y := funext fun y ↦ by simp [f_fine]
    have hf₀_eq' : f₀ = fun y ↦ g y + b y := funext hf₀_eq
    calc U f x = U (fun y ↦ f_fine y + f₀ y) x := by rw [← hf_eq1]
      _ ≤ U f_fine x + U f₀ x := hU_add f_fine f₀ hfine_meas hf₀_meas hfine_int hf₀_int x
      _ = U f_fine x + U (fun y ↦ g y + b y) x := by rw [← hf₀_eq']
      _ ≤ U f_fine x + (U g x + U b x) :=
          add_le_add le_rfl (hU_add g b hg_meas hb_meas hg_int hb_int x)
      _ = U f_fine x + U g x + U b x := (add_assoc _ _ _).symm
  let E_fine : Set (Fin d → ℝ) := {x | ENNReal.ofReal (t / 3) < U f_fine x}
  let E_g : Set (Fin d → ℝ) := {x | ENNReal.ofReal (t / 3) < U g x}
  let E_b : Set (Fin d → ℝ) := Ωstarᶜ ∩ {x | ENNReal.ofReal (t / 3) < U b x}
  have hcover : {x | ENNReal.ofReal t < U f x} ⊆ E_fine ∪ Ωstar ∪ E_g ∪ E_b := by
    intro x hx
    by_cases hΩ : x ∈ Ωstar
    · exact Or.inl (Or.inl (Or.inr hΩ))
    · by_contra hno
      have h1 : U f_fine x ≤ ENNReal.ofReal (t / 3) :=
        not_lt.mp fun h ↦ hno (Or.inl (Or.inl (Or.inl h)))
      have h2 : U g x ≤ ENNReal.ofReal (t / 3) :=
        not_lt.mp fun h ↦ hno (Or.inl (Or.inr h))
      have h3 : U b x ≤ ENNReal.ofReal (t / 3) :=
        not_lt.mp fun h ↦ hno (Or.inr ⟨hΩ, h⟩)
      have htot : U f x ≤ ENNReal.ofReal t :=
        (hpt_sub x).trans ((add_le_add (add_le_add h1 h2) h3).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring))
      exact (not_le_of_gt hx) htot
  have hm_fine : ENNReal.ofReal t * volume E_fine ≤ ENNReal.ofReal (3 * Cf) * ∫⁻ x, ‖f x‖ₑ := by
    have hmark : ENNReal.ofReal (t / 3) * volume E_fine ≤ ∫⁻ x, U f_fine x := by
      have h := mul_meas_ge_le_lintegral₀ (μ := volume) (hU_meas f_fine hfine_meas).aemeasurable
        (ENNReal.ofReal (t / 3))
      exact (mul_le_mul_right (measure_mono fun x hx ↦
        show ENNReal.ofReal (t / 3) ≤ U f_fine x from le_of_lt hx) _).trans h
    calc ENNReal.ofReal t * volume E_fine
        = ENNReal.ofReal 3 * (ENNReal.ofReal (t / 3) * volume E_fine) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
      _ ≤ ENNReal.ofReal 3 * ∫⁻ x, U f_fine x := mul_le_mul_right hmark _
      _ ≤ ENNReal.ofReal 3 * ∫⁻ x, ∑' k : ℕ, ‖anisoGaussAvg d k f_fine x‖ₑ :=
          mul_le_mul_right
            (lintegral_mono fun x ↦ hU_tsum f_fine hfine_meas x (fun k ↦ hEf_zero k x)) _
      _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal Cf * ∫⁻ x, ‖f x‖ₑ) :=
          mul_le_mul_right hfine_sum _
      _ = ENNReal.ofReal (3 * Cf) * ∫⁻ x, ‖f x‖ₑ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  have hm_g : ENNReal.ofReal t * volume E_g ≤
      ENNReal.ofReal (9 * C2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ := by
    have hcheb : ENNReal.ofReal ((t / 3) ^ 2) * volume E_g ≤ ∫⁻ x, U g x ^ (2 : ℝ) := by
      have h := mul_meas_ge_le_lintegral₀ (μ := volume)
        ((hU_meas g hg_meas).pow_const (2 : ℝ)).aemeasurable (ENNReal.ofReal ((t / 3) ^ 2))
      refine (mul_le_mul_right (measure_mono fun x hx ↦ ?_) _).trans h
      rw [show ENNReal.ofReal ((t / 3) ^ 2) = ENNReal.ofReal (t / 3) ^ (2 : ℝ) by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.rpow_two]]
      exact ENNReal.rpow_le_rpow (le_of_lt hx) (by norm_num)
    have hl2_g := (hcheb.trans (hU_l2 g hg_meas hg_mem2)).trans (mul_le_mul_right hg_l2 _)
    have hmul : ENNReal.ofReal (t / 9) * (ENNReal.ofReal t * volume E_g) ≤
        ENNReal.ofReal (t / 9) *
          (ENNReal.ofReal (9 * C2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ) := by
      calc ENNReal.ofReal (t / 9) * (ENNReal.ofReal t * volume E_g)
          = ENNReal.ofReal ((t / 3) ^ 2) * volume E_g := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
        _ ≤ ENNReal.ofReal C2 * (ENNReal.ofReal ((2 : ℝ) ^ anisoDim d * t) * ∫⁻ x, ‖f x‖ₑ) :=
            hl2_g
        _ = ENNReal.ofReal (t / 9) *
              (ENNReal.ofReal (9 * C2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC2_pos.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top hmul
  have hm_b : ENNReal.ofReal t * volume E_b ≤ ENNReal.ofReal (3 * Cb) * ∫⁻ x, ‖f x‖ₑ := by
    have hmark : ENNReal.ofReal (t / 3) * volume E_b ≤ ∫⁻ x in Ωstarᶜ, U b x := by
      have h := mul_meas_ge_le_lintegral₀ (μ := volume.restrict Ωstarᶜ)
        (hU_meas b hb_meas).aemeasurable (ENNReal.ofReal (t / 3))
      have hmeas_eq : volume E_b ≤ volume.restrict Ωstarᶜ
          {x | ENNReal.ofReal (t / 3) ≤ U b x} := by
        rw [Measure.restrict_apply' hΩstar_meas.compl]
        exact measure_mono fun x hx ↦ ⟨le_of_lt (by simpa [E_b] using hx.2), hx.1⟩
      exact (mul_le_mul_right hmeas_eq _).trans h
    calc ENNReal.ofReal t * volume E_b
        = ENNReal.ofReal 3 * (ENNReal.ofReal (t / 3) * volume E_b) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
      _ ≤ ENNReal.ofReal 3 * ∫⁻ x in Ωstarᶜ, U b x := mul_le_mul_right hmark _
      _ ≤ ENNReal.ofReal 3 * ∫⁻ x in Ωstarᶜ, ∑' k : ℕ, ‖anisoGaussAvg d k b x‖ₑ :=
          mul_le_mul_right (setLIntegral_mono' hΩstar_meas.compl fun x hx ↦
            hU_tsum b hb_meas x (hEb_zero x hx)) _
      _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal Cb * ∫⁻ x, ‖f₀ x‖ₑ) :=
          mul_le_mul_right hbad_sum _
      _ ≤ ENNReal.ofReal (3 * Cb) * ∫⁻ x, ‖f x‖ₑ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          exact mul_le_mul_right hf₀_l1 _
  have hm_Ω : ENNReal.ofReal t * volume Ωstar ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * ∫⁻ x, ‖f x‖ₑ :=
    hΩstar_vol.trans (mul_le_mul_right hf₀_l1 _)
  have hunion : volume {x | ENNReal.ofReal t < U f x} ≤
      volume E_fine + volume Ωstar + volume E_g + volume E_b :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  calc ENNReal.ofReal t * volume {x | ENNReal.ofReal t < U f x}
      ≤ ENNReal.ofReal t * (volume E_fine + volume Ωstar + volume E_g + volume E_b) :=
        mul_le_mul_right hunion _
    _ = ENNReal.ofReal t * volume E_fine + ENNReal.ofReal t * volume Ωstar +
          ENNReal.ofReal t * volume E_g + ENNReal.ofReal t * volume E_b := by
        simp only [mul_add]
    _ ≤ (ENNReal.ofReal (3 * Cf) * ∫⁻ x, ‖f x‖ₑ) +
          (ENNReal.ofReal ((3 : ℝ) ^ d) * ∫⁻ x, ‖f x‖ₑ) +
          (ENNReal.ofReal (9 * C2 * (2 : ℝ) ^ anisoDim d) * ∫⁻ x, ‖f x‖ₑ) +
          (ENNReal.ofReal (3 * Cb) * ∫⁻ x, ‖f x‖ₑ) :=
        add_le_add (add_le_add (add_le_add hm_fine hm_Ω) hm_g) hm_b
    _ = ENNReal.ofReal (3 * Cf + (3 : ℝ) ^ d + 9 * C2 * (2 : ℝ) ^ anisoDim d + 3 * Cb) *
          ∫⁻ x, ‖f x‖ₑ := by
        simp only [← add_mul]
        congr 1
        rw [← ENNReal.ofReal_add (by dsimp [Cf]; positivity) (by positivity),
          ← ENNReal.ofReal_add (by dsimp [Cf]; positivity) (by positivity),
          ← ENNReal.ofReal_add (by dsimp [Cf]; positivity) (by dsimp [Cb, Cf]; positivity)]

/-- **Weak-type $(1, 1)$ inequality** for the anisotropic Gaussian–dyadic square function
`anisoGaussDyadicSq`. -/
public theorem exists_weakType_one_anisoGaussDyadicSq (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f → Integrable f volume →
      ∀ {t : ℝ}, 0 < t →
        ENNReal.ofReal t * volume {x : Fin d → ℝ | ENNReal.ofReal t < anisoGaussDyadicSq d f x} ≤
          ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ := by
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_lintegral_anisoGaussDyadicSq_sq_le d
  let Cf : ℝ := 24 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d
  let Cb : ℝ := 4 * (d : ℝ) + Cf
  let C : ℝ := 3 * Cf + (3 : ℝ) ^ d + 9 * C2 * (2 : ℝ) ^ anisoDim d + 3 * Cb
  have hC_pos : 0 < C := by
    have : 0 < (3 : ℝ) ^ d := by positivity
    have : 0 ≤ Cf := by dsimp [Cf]; positivity
    have : 0 ≤ Cb := by dsimp [Cb]; positivity
    have : 0 ≤ 9 * C2 * (2 : ℝ) ^ anisoDim d := by positivity
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun {f} hf hf1 {t} ht ↦ weakType_one_of_l2_and_tsum hd hC2_pos
    (anisoGaussDyadicSq d)
    (fun _ hu ↦ measurable_anisoGaussDyadicSq d hu)
    (fun _ _ hu₁ hu₂ h1 h2 x ↦ anisoGaussDyadicSq_add_le_of_memLp le_rfl ENNReal.one_ne_top
      le_rfl ENNReal.one_ne_top hu₁ hu₂
      (memLp_one_iff_integrable.mpr h1) (memLp_one_iff_integrable.mpr h2) x)
    (fun u _ x hEu ↦ by
      rw [anisoGaussDyadicSq_def]; simp_rw [hEu, sub_zero]; exact rpow_two_tsum_half_le_tsum _)
    (fun _ hu hu2 ↦ hC2 hu hu2) hf hf1 ht⟩

/-- **Uniform weak-type $(1, 1)$ inequality** for the Rademacher-signed finite-scale operator
`signedGaussDyadicOp d K ε`, with constant independent of cutoff `K` and signs `|ε k| ≤ 1`. -/
public theorem exists_weakType_one_signedGaussDyadicOp (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (ε : Fin (K + 1) → ℝ), (∀ k, |ε k| ≤ 1) →
      ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f → Integrable f volume →
        ∀ {t : ℝ}, 0 < t →
          ENNReal.ofReal t *
              volume {x : Fin d → ℝ | ENNReal.ofReal t < ‖signedGaussDyadicOp d K ε f x‖ₑ} ≤
            ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ := by
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_lintegral_signedGaussDyadicOp_sq_le d
  let Cf : ℝ := 24 * (d : ℝ) * (Real.sqrt 2 * Real.exp (2 * Real.pi)) ^ d
  let Cb : ℝ := 4 * (d : ℝ) + Cf
  let C : ℝ := 3 * Cf + (3 : ℝ) ^ d + 9 * C2 * (2 : ℝ) ^ anisoDim d + 3 * Cb
  have hC_pos : 0 < C := by
    have : 0 < (3 : ℝ) ^ d := by positivity
    have : 0 ≤ Cf := by dsimp [Cf]; positivity
    have : 0 ≤ Cb := by dsimp [Cb]; positivity
    have : 0 ≤ 9 * C2 * (2 : ℝ) ^ anisoDim d := by positivity
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun K ε hε {f} hf hf1 {t} ht ↦ weakType_one_of_l2_and_tsum hd hC2_pos
    (fun u x ↦ ‖signedGaussDyadicOp d K ε u x‖ₑ)
    (fun _ hu ↦ (measurable_signedGaussDyadicOp d K ε hu).eNorm)
    (fun u₁ u₂ hu₁ hu₂ h1 h2 x ↦ by
      have hadd : signedGaussDyadicOp d K ε (fun y ↦ u₁ y + u₂ y) x =
          signedGaussDyadicOp d K ε u₁ x + signedGaussDyadicOp d K ε u₂ x := by
        simp only [signedGaussDyadicOp_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hG := anisoGaussAvg_add_of_memLp (k := k.1) le_rfl ENNReal.one_ne_top le_rfl
          ENNReal.one_ne_top hu₁ hu₂
          (memLp_one_iff_integrable.mpr h1) (memLp_one_iff_integrable.mpr h2) x
        have hE : anisoDyadicAvg d k.1 (fun y ↦ u₁ y + u₂ y) x =
            anisoDyadicAvg d k.1 u₁ x + anisoDyadicAvg d k.1 u₂ x :=
          anisoDyadicAvg_add (d := d) (k := k.1)
            (fun _ ↦ h1.integrableOn) (fun _ ↦ h2.integrableOn) x
        rw [hG, hE]; ring
      rw [hadd]; exact eNorm_add_le _ _)
    (fun u _ x hEu ↦ by
      rw [signedGaussDyadicOp_def]
      calc ‖∑ k : Fin (K + 1), (ε k : ℂ) * (anisoGaussAvg d k.1 u x - anisoDyadicAvg d k.1 u x)‖ₑ
          ≤ ∑ k : Fin (K + 1), ‖(ε k : ℂ) * (anisoGaussAvg d k.1 u x - 0)‖ₑ := by
            simp_rw [hEu]; exact eNorm_sum_le _ _
        _ ≤ ∑ k : Fin (K + 1), ‖anisoGaussAvg d k.1 u x‖ₑ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [sub_zero, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            calc ENNReal.ofReal |ε k| * ‖anisoGaussAvg d k.1 u x‖ₑ
                ≤ ENNReal.ofReal 1 * ‖anisoGaussAvg d k.1 u x‖ₑ :=
                  mul_le_mul_left (ENNReal.ofReal_le_ofReal (hε k)) _
              _ = ‖anisoGaussAvg d k.1 u x‖ₑ := by rw [ENNReal.ofReal_one, one_mul]
        _ = ∑ k ∈ Finset.range (K + 1), ‖anisoGaussAvg d k u x‖ₑ :=
            Fin.sum_univ_eq_sum_range (fun k ↦ ‖anisoGaussAvg d k u x‖ₑ) (K + 1)
        _ ≤ ∑' k : ℕ, ‖anisoGaussAvg d k u x‖ₑ := sum_le_tsum _)
    (fun _ hu hu2 ↦ hC2 K ε hε hu hu2) hf hf1 ht⟩

end WeakTypeOne

end MeasureTheory.ContinuousPolyVar
