module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Błocki's Sharp Twisted Weight, Exact Curvature Identity, and Planar Cutoff Integral

This module develops the one-variable calculus, multivariate radial Levi identity, closed-form
$C^\infty$ cutoff, sharp planar integral estimate, and logarithmic-pole vanishing criterion
underlying Błocki's sharp constant $\pi R^2$ proof of the Ohsawa–Takegoshi $L^2$ extension theorem.

For $s \in (0, 1)$, Błocki's auxiliary weight and twisting functions are
$$G(s) = -\log(1 - s), \qquad \tau(s) = \frac{-\log s}{1 - s} - 1, \qquad
A(s) = \frac{1 - s + s \log s}{s(1 - s)}.$$
They satisfy $\tau(s) > 0$, $A(s) > 0$, $\tau(s) + A(s) = (1 - s) / s$, and the exact algebraic
cancellation identity
$$\tau(s)\,\mathcal{L}_{G \circ s_\varepsilon}(z)(v, v) -
  \mathcal{L}_{\tau \circ s_\varepsilon}(z)(v, v) -
  A(s)^{-1} \bigl|\langle \partial(\tau \circ s_\varepsilon)(z), v \rangle\bigr|^2
  = \frac{\varepsilon^2}{(\|z_{j_0}\|^2 + \varepsilon^2)^2} \|v_{j_0}\|^2$$
for $s_\varepsilon(z) = \|z_{j_0}\|^2 + \varepsilon^2 \in (0, 1)$.

## Main definitions

* `PaperLib.SeveralComplexVariables.blockiG`, `PaperLib.SeveralComplexVariables.blockiTau`,
  `PaperLib.SeveralComplexVariables.blockiA`: Błocki's auxiliary weight $G$, twist $\tau$, and
  Young-coupling function $A$ on $(0, 1)$.
* `PaperLib.SeveralComplexVariables.blockiCutoff`: closed-form $C^\infty$ radial cutoff
  $\chi_{\eta, \varepsilon}(w) = \zeta(\|w\|^2 / \eta^2) \varepsilon^2 / (\|w\|^2 + \varepsilon^2)$.

## Main results

* `PaperLib.SeveralComplexVariables.blockiTau_pos`,
  `PaperLib.SeveralComplexVariables.blockiA_pos`,
  `PaperLib.SeveralComplexVariables.blockiTau_add_blockiA`: positivity and sum identity on $(0, 1)$.
* `PaperLib.SeveralComplexVariables.blocki_twisted_levi_lower_bound`: exact twisted
  Bochner–Kodaira–Morrey–Kohn curvature lower bound with
  $\varepsilon^2 / (\|z_{j_0}\|^2 + \varepsilon^2)^2$.
* `PaperLib.SeveralComplexVariables.exists_blockiCutoff_energy_bound`: sharp $\pi(1 + C_0 \eta)$
  planar cutoff energy bound.
* `PaperLib.SeveralComplexVariables.eq_zero_of_continuousOn_integrable_inv_norm_sq`: vanishing at
  the origin of any continuous function in $L^2(\mathrm{ball}(0, r), \|w\|^{-2} dA)$.

## References

* Z. Błocki, *Suita conjecture and the Ohsawa–Takegoshi extension theorem*, Invent. Math. **193**
  (2013), 149–158.
* B.-Y. Chen, *A simple proof of the Ohsawa–Takegoshi extension theorem*, arXiv:1105.2430 (2011).
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace PaperLib.SeveralComplexVariables

/-! ### 1. Błocki's One-Variable Functions on `(0, 1)` -/

section OneVarWeight

/-- Auxiliary radial weight $G(s) = -\log(1 - s)$ on $(0, 1)$. -/
def blockiG (s : ℝ) : ℝ := -Real.log (1 - s)

theorem blockiG_def (s : ℝ) : blockiG s = -Real.log (1 - s) := by rfl

/-- Błocki's twisting function $\tau(s) = (-\log s) / (1 - s) - 1$ on $(0, 1)$. -/
def blockiTau (s : ℝ) : ℝ := -Real.log s / (1 - s) - 1

/-- Błocki's Young-coupling function $A(s) = (1 - s + s \log s) / (s (1 - s))$ on $(0, 1)$. -/
def blockiA (s : ℝ) : ℝ := (1 - s + s * Real.log s) / (s * (1 - s))

theorem blockiTau_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < blockiTau s := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hlog : Real.log s < s - 1 := Real.log_lt_sub_one_of_pos hs.1 hs.2.ne
  rw [blockiTau, sub_pos, one_lt_div h1]
  linarith

theorem blockiA_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < blockiA s := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hinv_pos : 0 < s⁻¹ := inv_pos.mpr hs.1
  have hinv_ne : s⁻¹ ≠ 1 := inv_ne_one.mpr hs.2.ne
  have hlog := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne
  rw [Real.log_inv] at hlog
  have hmul : s * (-Real.log s) < s * (s⁻¹ - 1) := mul_lt_mul_of_pos_left hlog hs.1
  have hrhs : s * (s⁻¹ - 1) = 1 - s := by field_simp [hs.1.ne']
  rw [hrhs] at hmul
  exact div_pos (by linarith) (mul_pos hs.1 h1)

theorem blockiTau_add_blockiA {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    blockiTau s + blockiA s = (1 - s) / s := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  dsimp only [blockiTau, blockiA]
  field_simp [hs0, h1s]
  ring

theorem contDiffOn_blockiG : ContDiffOn ℝ 2 blockiG (Ioo (0 : ℝ) 1) :=
  ((contDiffOn_const.sub contDiffOn_id).log
    fun _ (hs : _ ∈ Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr hs.2).ne').neg

theorem contDiffOn_blockiTau : ContDiffOn ℝ 2 blockiTau (Ioo (0 : ℝ) 1) := by
  have hlog : ContDiffOn ℝ 2 (fun s : ℝ ↦ -Real.log s) (Ioo (0 : ℝ) 1) :=
    (contDiffOn_id.log fun _ (hs : _ ∈ Ioo (0 : ℝ) 1) ↦ hs.1.ne').neg
  exact (hlog.div (contDiffOn_const.sub contDiffOn_id)
    fun _ (hs : _ ∈ Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr hs.2).ne').sub contDiffOn_const

theorem continuousOn_blockiA : ContinuousOn blockiA (Ioo (0 : ℝ) 1) := by
  have hnum : ContinuousOn (fun s : ℝ ↦ 1 - s + s * Real.log s) (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).add
      (continuousOn_id.mul (Real.continuousOn_log.mono fun _ hs ↦ hs.1.ne'))
  have hden : ContinuousOn (fun s : ℝ ↦ s * (1 - s)) (Ioo (0 : ℝ) 1) :=
    continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  exact hnum.div hden fun _ hs ↦ mul_ne_zero hs.1.ne' (sub_pos.mpr hs.2).ne'

theorem hasDerivAt_blockiG {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt blockiG (1 - s)⁻¹ s := by
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
  have h := (hsub.log h1s).neg
  refine h.congr_deriv ?_
  field_simp [h1s]

theorem iteratedDeriv_two_blockiG {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 blockiG s = ((1 - s) ^ 2)⁻¹ := by
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hev : deriv blockiG =ᶠ[𝓝 s] fun t : ℝ ↦ (1 - t)⁻¹ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun t ht ↦ (hasDerivAt_blockiG ht).deriv
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
  have hinv : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) (((1 - s) ^ 2)⁻¹) s :=
    (hsub.inv h1s).congr_deriv (by simp [div_eq_mul_inv])
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hinv.deriv]

theorem hasDerivAt_blockiTau {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt blockiTau (-blockiA s / (1 - s)) s := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-s⁻¹) s := (Real.hasDerivAt_log hs0).neg
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
  have hq : HasDerivAt blockiTau _ s := (hnum.div hden h1s).sub_const (1 : ℝ)
  refine hq.congr_deriv ?_
  dsimp only [blockiA]
  field_simp [hs0, h1s]
  ring

theorem blockiK0_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    blockiTau s * (1 - s)⁻¹ - deriv blockiTau s = s⁻¹ := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  rw [(hasDerivAt_blockiTau hs).deriv]
  dsimp only [blockiTau, blockiA]
  field_simp [hs0, h1s]
  ring

theorem blockiK2_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    blockiTau s * ((1 - s) ^ 2)⁻¹ - iteratedDeriv 2 blockiTau s -
      (deriv blockiTau s) ^ 2 / blockiA s = -(s ^ 2)⁻¹ := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hApos : 0 < blockiA s := blockiA_pos hs
  have hdtau_eq : deriv blockiTau s = -blockiA s / (1 - s) := (hasDerivAt_blockiTau hs).deriv
  have hsq_term : (deriv blockiTau s) ^ 2 / blockiA s = -deriv blockiTau s / (1 - s) := by
    rw [hdtau_eq]
    field_simp [hApos.ne', h1s]
  have htau_d : HasDerivAt blockiTau (deriv blockiTau s) s := (hasDerivAt_blockiTau hs).deriv ▸
    hasDerivAt_blockiTau hs
  have hdtau_diff : DifferentiableAt ℝ (deriv blockiTau) s :=
    ((contDiffOn_blockiTau.deriv_of_isOpen isOpen_Ioo
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hs)
  have hLHS_deriv : HasDerivAt (fun t : ℝ ↦ blockiTau t * (1 - t)⁻¹ - deriv blockiTau t)
      (deriv blockiTau s * (1 - s)⁻¹ + blockiTau s * ((1 - s) ^ 2)⁻¹ -
        iteratedDeriv 2 blockiTau s) s := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) (((1 - s) ^ 2)⁻¹) s :=
      (((hasDerivAt_id s).const_sub (1 : ℝ)).inv h1s).congr_deriv (by simp [div_eq_mul_inv])
    have hmul := htau_d.mul hinv
    have hd2 : HasDerivAt (deriv blockiTau) (iteratedDeriv 2 blockiTau s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdtau_diff.hasDerivAt
    exact hmul.sub hd2
  have hRHS_deriv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(s ^ 2)⁻¹) s :=
    ((hasDerivAt_id s).inv hs0).congr_deriv (by simp [div_eq_mul_inv])
  have hev : (fun t : ℝ ↦ blockiTau t * (1 - t)⁻¹ - deriv blockiTau t) =ᶠ[𝓝 s]
      fun t : ℝ ↦ t⁻¹ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun t ht ↦ blockiK0_eq ht
  have heq := (hLHS_deriv.congr_of_eventuallyEq hev.symm).unique hRHS_deriv
  rw [hsq_term]
  field_simp [h1s] at heq ⊢
  linarith

end OneVarWeight

/-! ### 2. Multivariate Coordinate-Radial Levi and Wirtinger Identities -/

section RadialLevi

private lemma hasFDerivAt_coordNormSq_add {ι : Type*} [Finite ι] (ε : ℝ) (j₀ : ι) (z : ι → ℂ) :
    HasFDerivAt (fun y : ι → ℂ ↦ ‖y j₀‖ ^ 2 + ε ^ 2)
      ((2 • innerSL ℝ (z j₀)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j₀)) z := by
  have : Fintype ι := Fintype.ofFinite ι
  let pR : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j₀
  have h1 : HasFDerivAt (fun y : ι → ℂ ↦ ‖y j₀‖ ^ 2) ((2 • innerSL ℝ (z j₀)).comp pR) z :=
    HasFDerivAt.comp (g := fun w : ℂ ↦ ‖w‖ ^ 2) z
      (hasStrictFDerivAt_norm_sq (z j₀)).hasFDerivAt pR.hasFDerivAt
  simpa using h1.add_const (ε ^ 2)

private lemma fderiv_coordNormSq_add_apply {ι : Type*} [Finite ι] (ε : ℝ) (j₀ : ι)
    (z v : ι → ℂ) :
    fderiv ℝ (fun y : ι → ℂ ↦ ‖y j₀‖ ^ 2 + ε ^ 2) z v = 2 * (conj (z j₀) * v j₀).re := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [(hasFDerivAt_coordNormSq_add ε j₀ z).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    ContinuousLinearMap.proj_apply, Complex.inner, mul_re, conj_re, conj_im]
  ring

private lemma re_leviForm_coordNormSq_add {ι : Type*} [Fintype ι] (ε : ℝ) (j₀ : ι) (z v : ι → ℂ) :
    (TauCeti.leviForm (fun y : ι → ℂ ↦ ‖y j₀‖ ^ 2 + ε ^ 2) z v v).re = ‖v j₀‖ ^ 2 := by
  let pC : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j₀
  have hcomp : (fun y : ι → ℂ ↦ ‖y j₀‖ ^ 2 + ε ^ 2) =
      ((fun w : ℂ ↦ ‖w‖ ^ 2) ∘ pC) + fun _ ↦ ε ^ 2 := rfl
  have hc2_1 : ContDiffAt ℝ 2 ((fun w : ℂ ↦ ‖w‖ ^ 2) ∘ pC) z :=
    (contDiff_norm_sq ℂ).contDiffAt.comp z (pC.restrictScalars ℝ).contDiff.contDiffAt
  have hadd := TauCeti.leviForm_add hc2_1 (contDiffAt_const (c := ε ^ 2))
  have hconst : TauCeti.leviForm (fun _ : ι → ℂ ↦ ε ^ 2) z v v = 0 := by
    have h := TauCeti.leviForm_re_eq_zero (g := fun _ : ι → ℂ ↦ ((ε ^ 2 : ℝ) : ℂ)) (x := z)
      contDiffAt_const
    have hfun : (fun _ : ι → ℂ ↦ (((ε ^ 2 : ℝ) : ℂ)).re) = fun _ ↦ ε ^ 2 := by
      ext; rw [Complex.ofReal_re]
    rw [hfun] at h
    exact congrArg (fun L ↦ L v v) h
  rw [hcomp, hadd, LinearMap.add_apply, LinearMap.add_apply, hconst, add_zero,
    TauCeti.leviForm_comp_apply (contDiff_norm_sq ℂ).contDiffAt (pC.contDiff (n := 2)).contDiffAt,
    pC.fderiv, TauCeti.leviForm_norm_sq]
  simp [pC, ← Complex.ofReal_pow]

theorem re_leviForm_comp_coordNormSq_add {ι : Type*} [Fintype ι] {H : ℝ → ℝ} {ε : ℝ} {j₀ : ι}
    {z : ι → ℂ} (hH : ContDiffAt ℝ 2 H (‖z j₀‖ ^ 2 + ε ^ 2)) (v : ι → ℂ) :
    (TauCeti.leviForm (fun y : ι → ℂ ↦ H (‖y j₀‖ ^ 2 + ε ^ 2)) z v v).re =
      (iteratedDeriv 2 H (‖z j₀‖ ^ 2 + ε ^ 2) * ‖z j₀‖ ^ 2 +
        deriv H (‖z j₀‖ ^ 2 + ε ^ 2)) * ‖v j₀‖ ^ 2 := by
  set s : (ι → ℂ) → ℝ := fun y ↦ ‖y j₀‖ ^ 2 + ε ^ 2
  have hHs : ContDiffAt ℝ 2 H (s z) := hH
  have hs_c2 : ContDiffAt ℝ 2 s z :=
    (((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : ι ↦ ℂ) j₀)).add
      contDiff_const).contDiffAt
  have h1 : fderiv ℝ s z v = 2 * (conj (z j₀) * v j₀).re := fderiv_coordNormSq_add_apply ε j₀ z v
  have h2 : fderiv ℝ s z (I • v) = -2 * (conj (z j₀) * v j₀).im := by
    rw [fderiv_coordNormSq_add_apply]
    simp [Pi.smul_apply, smul_eq_mul, mul_comm I (v j₀), ← mul_assoc]
    ring
  have hsq : (fderiv ℝ s z v ^ 2 + fderiv ℝ s z (I • v) ^ 2) / 4 = ‖z j₀‖ ^ 2 * ‖v j₀‖ ^ 2 := by
    rw [h1, h2]
    have hnorm : (conj (z j₀) * v j₀).re ^ 2 + (conj (z j₀) * v j₀).im ^ 2 =
        ‖z j₀‖ ^ 2 * ‖v j₀‖ ^ 2 := by
      have hns := Complex.normSq_apply (conj (z j₀) * v j₀)
      rw [Complex.normSq_eq_norm_sq, norm_mul, norm_conj, mul_pow] at hns
      nlinarith
    linarith
  have hlevi_s : (fderiv ℝ (fderiv ℝ s) z v v + fderiv ℝ (fderiv ℝ s) z (I • v) (I • v)) / 4 =
      ‖v j₀‖ ^ 2 := by
    rw [← TauCeti.re_leviForm_apply, re_leviForm_coordNormSq_add]
  change (TauCeti.leviForm (H ∘ s) z v v).re = _
  rw [TauCeti.re_leviForm_apply,
    TauCeti.fderiv_fderiv_scalar_comp_apply hHs hs_c2,
    TauCeti.fderiv_fderiv_scalar_comp_apply hHs hs_c2]
  simp only [smul_eq_mul]
  linear_combination
    iteratedDeriv 2 H (s z) * hsq + deriv H (s z) * hlevi_s

theorem wirtingerDeriv_comp_coordNormSq_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ → ℝ} {ε : ℝ} {j₀ j : ι} {z : ι → ℂ}
    (hH : DifferentiableAt ℝ H (‖z j₀‖ ^ 2 + ε ^ 2)) :
    TauCeti.wirtingerDeriv (fun y : ι → ℂ ↦ (H (‖y j₀‖ ^ 2 + ε ^ 2) : ℂ)) z (Pi.single j 1) =
      if j = j₀ then ((deriv H (‖z j₀‖ ^ 2 + ε ^ 2) : ℝ) : ℂ) * conj (z j₀) else 0 := by
  set s : (ι → ℂ) → ℝ := fun y ↦ ‖y j₀‖ ^ 2 + ε ^ 2
  have hs_fd : HasFDerivAt (H ∘ s) (deriv H (s z) • fderiv ℝ s z) z :=
    hH.hasDerivAt.comp_hasFDerivAt z
      (hasFDerivAt_coordNormSq_add ε j₀ z).differentiableAt.hasFDerivAt
  have hC_fd : HasFDerivAt (fun y : ι → ℂ ↦ (H (s y) : ℂ))
      (ofRealCLM.comp (deriv H (s z) • fderiv ℝ s z)) z :=
    ofRealCLM.hasFDerivAt.comp z hs_fd
  rw [TauCeti.wirtingerDeriv_apply, hC_fd.fderiv]
  simp only [s, ContinuousLinearMap.comp_apply, smul_apply, ofRealCLM_apply,
    smul_eq_mul, fderiv_coordNormSq_add_apply]
  by_cases hj : j = j₀
  · subst hj
    simp only [↓reduceIte, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  · simp only [hj, ↓reduceIte, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hj), smul_eq_mul]
    simp

theorem re_leviForm_log_coordNormSq_add_nonneg {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (j₀ : ι) (z v : ι → ℂ) :
    0 ≤ (TauCeti.leviForm (fun y : ι → ℂ ↦ Real.log (‖y j₀‖ ^ 2 + δ ^ 2)) z v v).re := by
  set s : ℝ := ‖z j₀‖ ^ 2 + δ ^ 2
  have hs_pos : 0 < s := by positivity
  have hlog_c2 : ContDiffAt ℝ 2 Real.log s := (Real.contDiffAt_log.mpr hs_pos.ne').of_le le_top
  rw [re_leviForm_comp_coordNormSq_add hlog_c2]
  have hd1 : deriv Real.log s = s⁻¹ := Real.deriv_log s
  have hd2 : iteratedDeriv 2 Real.log s = -(s ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv Real.log =ᶠ[𝓝 s] fun t : ℝ ↦ t⁻¹ :=
      Filter.mem_of_superset (isOpen_ne.mem_nhds hs_pos.ne') fun t _ ↦ Real.deriv_log t
    rw [hev.deriv_eq, deriv_inv]
  rw [hd1, hd2]
  have halg : -(s ^ 2)⁻¹ * ‖z j₀‖ ^ 2 + s⁻¹ = δ ^ 2 / s ^ 2 := by
    field_simp [hs_pos.ne']
    dsimp only [s]; ring
  rw [halg]
  positivity

/-- **Błocki's exact twisted Bochner–Kodaira curvature lower bound**:
for `Φ(z) = φ(z) + log(‖z j₀‖² + δ²) + blockiG(‖z j₀‖² + ε²)`, `τ(z) = blockiTau(‖z j₀‖² + ε²)`,
and `A(z) = blockiA(‖z j₀‖² + ε²)` with `φ` smooth plurisubharmonic at `z` and
`‖z j₀‖² + ε² < 1`, the twisted curvature operator satisfies the sharp lower bound
`ε² / (‖z j₀‖² + ε²)² * ‖v j₀‖²` in direction `j₀`. -/
theorem blocki_twisted_levi_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → ℂ) → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (j₀ : ι) {z : ι → ℂ} (hz_lt : ‖z j₀‖ ^ 2 + ε ^ 2 < 1)
    (hφ_c2 : ContDiffAt ℝ 2 φ z) (v : ι → ℂ) (hφ_psh : 0 ≤ (TauCeti.leviForm φ z v v).re) :
    ε ^ 2 / (‖z j₀‖ ^ 2 + ε ^ 2) ^ 2 * ‖v j₀‖ ^ 2 +
        (blockiA (‖z j₀‖ ^ 2 + ε ^ 2))⁻¹ *
          ‖∑ j : ι, TauCeti.wirtingerDeriv
              (fun y : ι → ℂ ↦ (blockiTau (‖y j₀‖ ^ 2 + ε ^ 2) : ℂ)) z (Pi.single j 1) * v j‖ ^ 2 ≤
      blockiTau (‖z j₀‖ ^ 2 + ε ^ 2) *
          (TauCeti.leviForm (fun y : ι → ℂ ↦
            φ y + Real.log (‖y j₀‖ ^ 2 + δ ^ 2) + blockiG (‖y j₀‖ ^ 2 + ε ^ 2)) z v v).re -
        (TauCeti.leviForm (fun y : ι → ℂ ↦ blockiTau (‖y j₀‖ ^ 2 + ε ^ 2)) z v v).re := by
  set s : ℝ := ‖z j₀‖ ^ 2 + ε ^ 2
  have hs_pos : 0 < s := by positivity
  have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs_pos, hz_lt⟩
  have hτ_pos : 0 < blockiTau s := blockiTau_pos hs_mem
  have hA_pos : 0 < blockiA s := blockiA_pos hs_mem
  have hG_c2 : ContDiffAt ℝ 2 blockiG s :=
    contDiffOn_blockiG.contDiffAt (isOpen_Ioo.mem_nhds hs_mem)
  have hτ_c2 : ContDiffAt ℝ 2 blockiTau s :=
    contDiffOn_blockiTau.contDiffAt (isOpen_Ioo.mem_nhds hs_mem)
  have hcoord_c2 : ContDiffAt ℝ 2 (fun y : ι → ℂ ↦ ‖y j₀‖ ^ 2 + ε ^ 2) z :=
    (((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : ι ↦ ℂ) j₀)).add
      contDiff_const).contDiffAt
  have hlog_c2 : ContDiffAt ℝ 2 (fun y : ι → ℂ ↦ Real.log (‖y j₀‖ ^ 2 + δ ^ 2)) z := by
    have hsδ : 0 < ‖z j₀‖ ^ 2 + δ ^ 2 := by positivity
    have hcd : ContDiffAt ℝ 2 (fun y : ι → ℂ ↦ ‖y j₀‖ ^ 2 + δ ^ 2) z :=
      (((contDiff_norm_sq ℂ).comp (contDiff_apply ℝ (fun _ : ι ↦ ℂ) j₀)).add
        contDiff_const).contDiffAt
    exact ((Real.contDiffAt_log.mpr hsδ.ne').of_le le_top).comp z hcd
  have hGcomp_c2 : ContDiffAt ℝ 2 (fun y : ι → ℂ ↦ blockiG (‖y j₀‖ ^ 2 + ε ^ 2)) z := by
    change ContDiffAt ℝ 2 (blockiG ∘ fun y : ι → ℂ ↦ ‖y j₀‖ ^ 2 + ε ^ 2) z
    exact hG_c2.comp z hcoord_c2
  have hΦ_split :
      (TauCeti.leviForm (fun y : ι → ℂ ↦
          φ y + Real.log (‖y j₀‖ ^ 2 + δ ^ 2) + blockiG (‖y j₀‖ ^ 2 + ε ^ 2)) z v v).re =
        (TauCeti.leviForm φ z v v).re +
          (TauCeti.leviForm (fun y : ι → ℂ ↦ Real.log (‖y j₀‖ ^ 2 + δ ^ 2)) z v v).re +
          (TauCeti.leviForm (fun y : ι → ℂ ↦ blockiG (‖y j₀‖ ^ 2 + ε ^ 2)) z v v).re := by
    have h1 := TauCeti.leviForm_add (f := φ + fun y ↦ Real.log (‖y j₀‖ ^ 2 + δ ^ 2))
      (hφ_c2.add hlog_c2) hGcomp_c2
    have h2 := TauCeti.leviForm_add hφ_c2 hlog_c2
    change ((TauCeti.leviForm ((φ + fun y ↦ Real.log (‖y j₀‖ ^ 2 + δ ^ 2)) +
      fun y ↦ blockiG (‖y j₀‖ ^ 2 + ε ^ 2)) z) v v).re = _
    rw [h1, LinearMap.add_apply, LinearMap.add_apply, h2, LinearMap.add_apply,
      LinearMap.add_apply, Complex.add_re, Complex.add_re]
  have hsum_dτ :
      ‖∑ j : ι, TauCeti.wirtingerDeriv
          (fun y : ι → ℂ ↦ (blockiTau (‖y j₀‖ ^ 2 + ε ^ 2) : ℂ)) z (Pi.single j 1) * v j‖ ^ 2 =
        (deriv blockiTau s) ^ 2 * ‖z j₀‖ ^ 2 * ‖v j₀‖ ^ 2 := by
    have hterm (j : ι) :=
      wirtingerDeriv_comp_coordNormSq_add (H := blockiTau) (ε := ε) (j₀ := j₀) (j := j) (z := z)
        (hτ_c2.differentiableAt (by norm_num))
    simp_rw [hterm]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp only [↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_conj, mul_pow,
      sq_abs]
    rfl
  have hG_levi :
      (TauCeti.leviForm (fun y : ι → ℂ ↦ blockiG (‖y j₀‖ ^ 2 + ε ^ 2)) z v v).re =
        (((1 - s) ^ 2)⁻¹ * ‖z j₀‖ ^ 2 + (1 - s)⁻¹) * ‖v j₀‖ ^ 2 := by
    rw [re_leviForm_comp_coordNormSq_add hG_c2, (hasDerivAt_blockiG hs_mem).deriv,
      iteratedDeriv_two_blockiG hs_mem]
  have hτ_levi :
      (TauCeti.leviForm (fun y : ι → ℂ ↦ blockiTau (‖y j₀‖ ^ 2 + ε ^ 2)) z v v).re =
        (iteratedDeriv 2 blockiTau s * ‖z j₀‖ ^ 2 + deriv blockiTau s) * ‖v j₀‖ ^ 2 :=
    re_leviForm_comp_coordNormSq_add hτ_c2 v
  have hK0 := blockiK0_eq hs_mem
  have hK2 := blockiK2_eq hs_mem
  have hcancel :
      blockiTau s * (((1 - s) ^ 2)⁻¹ * ‖z j₀‖ ^ 2 + (1 - s)⁻¹) -
          (iteratedDeriv 2 blockiTau s * ‖z j₀‖ ^ 2 + deriv blockiTau s) -
          (blockiA s)⁻¹ * ((deriv blockiTau s) ^ 2 * ‖z j₀‖ ^ 2) =
        ε ^ 2 / s ^ 2 := by
    have hsplit :
        blockiTau s * (((1 - s) ^ 2)⁻¹ * ‖z j₀‖ ^ 2 + (1 - s)⁻¹) -
            (iteratedDeriv 2 blockiTau s * ‖z j₀‖ ^ 2 + deriv blockiTau s) -
            (blockiA s)⁻¹ * ((deriv blockiTau s) ^ 2 * ‖z j₀‖ ^ 2) =
          (blockiTau s * ((1 - s) ^ 2)⁻¹ - iteratedDeriv 2 blockiTau s -
              (deriv blockiTau s) ^ 2 / blockiA s) * ‖z j₀‖ ^ 2 +
            (blockiTau s * (1 - s)⁻¹ - deriv blockiTau s) := by
      rw [div_eq_mul_inv]; ring
    rw [hsplit, hK2, hK0]
    field_simp [hs_pos.ne']
    dsimp only [s]; ring
  rw [hΦ_split, hG_levi, hτ_levi, hsum_dτ]
  have hlog_nn :
      0 ≤ (TauCeti.leviForm (fun y : ι → ℂ ↦ Real.log (‖y j₀‖ ^ 2 + δ ^ 2)) z v v).re :=
    re_leviForm_log_coordNormSq_add_nonneg hδ j₀ z v
  have hpos_drop :
      0 ≤ blockiTau s * ((TauCeti.leviForm φ z v v).re +
        (TauCeti.leviForm (fun y : ι → ℂ ↦ Real.log (‖y j₀‖ ^ 2 + δ ^ 2)) z v v).re) :=
    mul_nonneg hτ_pos.le (add_nonneg hφ_psh hlog_nn)
  have hlin :
      ε ^ 2 / s ^ 2 * ‖v j₀‖ ^ 2 +
          (blockiA s)⁻¹ * ((deriv blockiTau s) ^ 2 * ‖z j₀‖ ^ 2 * ‖v j₀‖ ^ 2) =
        blockiTau s * ((((1 - s) ^ 2)⁻¹ * ‖z j₀‖ ^ 2 + (1 - s)⁻¹) * ‖v j₀‖ ^ 2) -
          (iteratedDeriv 2 blockiTau s * ‖z j₀‖ ^ 2 + deriv blockiTau s) * ‖v j₀‖ ^ 2 := by
    linear_combination -‖v j₀‖ ^ 2 * hcancel
  linarith

end RadialLevi

/-! ### 3. Closed-Form $C^\infty$ Cutoff and Sharp $\pi$ Planar Integral Bound -/

section PlanarCutoff

/-- Fixed smooth bump function on `ℝ` equal to `1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. -/
def blockiUnitBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Closed-form $C^\infty$ radial cutoff on `ℂ` adapted to Błocki's curvature peak
$\varepsilon^2 / (\|w\|^2 + \varepsilon^2)^2$:
`blockiCutoff η ε w = blockiUnitBump (‖w‖ ^ 2 / η ^ 2) * (ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2))`. -/
def blockiCutoff (η ε : ℝ) (w : ℂ) : ℝ :=
  blockiUnitBump (‖w‖ ^ 2 / η ^ 2) * (ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2))

theorem blockiCutoff_nonneg {η ε : ℝ} (w : ℂ) : 0 ≤ blockiCutoff η ε w :=
  mul_nonneg blockiUnitBump.nonneg (div_nonneg (sq_nonneg _) (by positivity))

theorem blockiCutoff_le_one {η ε : ℝ} (w : ℂ) : blockiCutoff η ε w ≤ 1 := by
  have h1 : blockiUnitBump (‖w‖ ^ 2 / η ^ 2) ≤ 1 := blockiUnitBump.le_one
  have h2 : ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ≤ 1 := by
    rcases eq_or_lt_of_le (sq_nonneg ε) with h0 | hpos
    · rw [← h0, zero_div]; norm_num
    · exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg ‖w‖])
  exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (by positivity)) h1).trans h2

@[simp]
theorem blockiCutoff_zero {η ε : ℝ} (hε : 0 < ε) : blockiCutoff η ε 0 = 1 := by
  have h0 : blockiUnitBump 0 = 1 := blockiUnitBump.one_of_mem_closedBall (by simp [blockiUnitBump])
  simp [blockiCutoff, h0, hε.ne']

theorem blockiCutoff_eq_zero_of_le {η ε : ℝ} (hη : 0 < η) {w : ℂ} (hw : η ≤ ‖w‖) :
    blockiCutoff η ε w = 0 := by
  have hge : (1 : ℝ) ≤ ‖w‖ ^ 2 / η ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hη)]
    exact pow_le_pow_left₀ hη.le hw 2
  have hnot : ‖w‖ ^ 2 / η ^ 2 ∉ ball (0 : ℝ) blockiUnitBump.rOut := by
    simp only [mem_ball_zero_iff, Real.norm_eq_abs, blockiUnitBump, not_lt]
    exact hge.trans (le_abs_self _)
  rw [blockiCutoff, blockiUnitBump.zero_of_le_dist (by
    simpa [mem_ball, not_lt] using hnot), zero_mul]

theorem contDiff_blockiCutoff {η ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (blockiCutoff η ε) := by
  have h1 : ContDiff ℝ ∞ (fun w : ℂ ↦ blockiUnitBump (‖w‖ ^ 2 / η ^ 2)) :=
    blockiUnitBump.contDiff.comp ((contDiff_norm_sq ℂ).div_const (η ^ 2))
  have h2 : ContDiff ℝ ∞ (fun w : ℂ ↦ ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2)) :=
    contDiff_const.div ((contDiff_norm_sq ℂ).add contDiff_const) fun w ↦ by positivity
  exact h1.mul h2

/-- Exact value of the planar Poisson/Bergman integral
$\int_{\mathbb{C}} \frac{\varepsilon^2}{(\|w\|^2 + \varepsilon^2)^2} \, dA(w) = \pi$. -/
theorem integral_blocki_poisson_kernel_eq_pi {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun w : ℂ ↦ ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) volume ∧
      ∫ w : ℂ, ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2 ∂volume = Real.pi := by
  let g : ℝ → ℝ := fun r ↦ r * (ε ^ 2 / (r ^ 2 + ε ^ 2) ^ 2)
  let G : ℝ → ℝ := fun r ↦ -(ε ^ 2 / (2 * (r ^ 2 + ε ^ 2)))
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (g r) r := fun r ↦ by
    have hden : 2 * (r ^ 2 + ε ^ 2) ≠ 0 := by positivity
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * (t ^ 2 + ε ^ 2)) (4 * r) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
      convert hsq.const_mul (2 : ℝ) using 1; ring
    have hq : HasDerivAt G _ r := ((hasDerivAt_const r (ε ^ 2)).div hd hden).neg
    refine hq.congr_deriv ?_
    dsimp only [g]
    field_simp [hden]
    ring
  have hG_lim : Tendsto G atTop (𝓝 (0 : ℝ)) := by
    have hden : Tendsto (fun r : ℝ ↦ 2 * (r ^ 2 + ε ^ 2)) atTop atTop :=
      (Filter.Tendsto.atTop_add (tendsto_pow_atTop two_ne_zero) tendsto_const_nhds).const_mul_atTop
        zero_lt_two
    simpa [G] using (tendsto_const_nhds.div_atTop hden).neg
  have hg_int_Ioi : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hG_deriv 0).continuousAt.continuousWithinAt
      (fun r _ ↦ hG_deriv r) (fun r (hr : 0 < r) ↦ by dsimp [g]; positivity) hG_lim
  have hg_val : ∫ r in Ioi (0 : ℝ), g r = 1 / 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg (hG_deriv 0).continuousAt.continuousWithinAt
      (fun r _ ↦ hG_deriv r) (fun r (hr : 0 < r) ↦ by dsimp [g]; positivity) hG_lim
    rw [h]
    dsimp only [G]
    field_simp [hε.ne']
    ring
  have hpolar_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • (ε ^ 2 / (‖Complex.polarCoord.symm p‖ ^ 2 + ε ^ 2) ^ 2))
        polarCoord.target volume := by
    have heq : EqOn (fun p : ℝ × ℝ ↦ p.1 • (ε ^ 2 / (‖Complex.polarCoord.symm p‖ ^ 2 + ε ^ 2) ^ 2))
        (fun p : ℝ × ℝ ↦ g p.1 * (1 : ℝ)) polarCoord.target := fun p hp ↦ by
      have hp1 : 0 < p.1 := hp.1
      simp [Complex.polarCoord_symm_apply, abs_of_pos hp1, g]
    have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 * (1 : ℝ))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hg_int_Ioi.mul_prod h1
    change IntegrableOn _ (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume)
    exact hprod_int.congr_fun (fun p hp ↦ (heq hp).symm)
      (measurableSet_Ioi.prod measurableSet_Ioo)
  have hmeas_f : AEStronglyMeasurable (fun w : ℂ ↦ ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) volume := by
    have hcont : Continuous fun w : ℂ ↦ ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2 := by
      have hden : ∀ w : ℂ, (‖w‖ ^ 2 + ε ^ 2) ^ 2 ≠ 0 := fun w ↦ by positivity
      fun_prop (disch := exact hden)
    exact hcont.aestronglyMeasurable
  have hint_C : Integrable (fun w : ℂ ↦ ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) volume := by
    refine ⟨hmeas_f, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcomp := Complex.lintegral_comp_polarCoord_symm
      (fun w : ℂ ↦ ‖ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2‖ₑ)
    rw [← hcomp]
    have hle : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • ‖ε ^ 2 / (‖Complex.polarCoord.symm p‖ ^ 2 + ε ^ 2) ^ 2‖ₑ ∂volume =
        ∫⁻ p in polarCoord.target,
          ‖p.1 • (ε ^ 2 / (‖Complex.polarCoord.symm p‖ ^ 2 + ε ^ 2) ^ 2)‖ₑ ∂volume := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hp1 : 0 < p.1 := hp.1
      rw [smul_eq_mul, smul_eq_mul, eNorm_mul, Real.eNorm_eq_ofReal hp1.le]
    rw [hle]
    exact hasFiniteIntegral_iff_eNorm.mp hpolar_int.2
  refine ⟨hint_C, ?_⟩
  rw [← Complex.integral_comp_polarCoord_symm]
  have hcongr : ∫ p in polarCoord.target,
        p.1 • (ε ^ 2 / (‖Complex.polarCoord.symm p‖ ^ 2 + ε ^ 2) ^ 2) ∂volume =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g p.1 * (1 : ℝ) ∂(volume.prod volume) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hp.1
    simp [Complex.polarCoord_symm_apply, abs_of_pos hp1, g]
  rw [hcongr,
    setIntegral_prod_mul g (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi),
    hg_val, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  ring

/-- Universal sharp planar energy bound for `blockiCutoff η (η ^ 2)`:
there exists `C₀ > 0` such that for all `η ∈ (0, 1/2)` (setting `ε = η ^ 2`) and all `δ ∈ (0, ε)`,
the Błocki curvature-weighted `∂̄`-energy of `blockiCutoff η ε` on `ball 0 η` is bounded by
`Real.pi * (1 + C₀ * η)`. -/
theorem exists_blockiCutoff_energy_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {η δ : ℝ}, 0 < η → η < 1 / 2 → 0 < δ → δ < η ^ 2 →
      let ε := η ^ 2
      IntegrableOn (fun w : ℂ ↦
          ‖TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1‖ ^ 2 *
            ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
            ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δ ^ 2)))
        (ball (0 : ℂ) η) volume ∧
      ∫ w in ball (0 : ℂ) η,
          ‖TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1‖ ^ 2 *
            ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
            ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δ ^ 2)) ∂volume ≤
        Real.pi * (1 + C₀ * η) := by
  have hderiv_cont : Continuous (deriv blockiUnitBump) :=
    (blockiUnitBump.contDiff (n := (1 : ℕ))).continuous_deriv le_rfl
  obtain ⟨Mb_raw, hMb_raw⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hderiv_cont.continuousOn
  let Mb : ℝ := max 1 Mb_raw
  have hMb_pos : 0 < Mb := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMb_bound : ∀ t : ℝ, |deriv blockiUnitBump t| ≤ Mb := fun t ↦ by
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · exact (Real.norm_eq_abs _ ▸ hMb_raw t ht).trans (le_max_right _ _)
    · have hnot : t ∉ closedBall (0 : ℝ) blockiUnitBump.rOut := by
        simpa [blockiUnitBump, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le, mem_Icc] using ht
      have hev : (blockiUnitBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ 0 :=
        Filter.mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hnot) fun y hy ↦
          blockiUnitBump.zero_of_le_dist (le_of_lt (by simpa [mem_closedBall, not_le] using hy))
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact hMb_pos.le
  refine ⟨1 + 2 * Mb ^ 2, by positivity, fun {η δ} hη hη_half hδ _ ↦ ?_⟩
  intro ε
  have hε : 0 < ε := sq_pos_of_pos hη
  let H : ℝ → ℝ := fun u ↦ blockiUnitBump (u / η ^ 2) * (ε ^ 2 / (u + ε ^ 2))
  have hH_deriv (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt H
        (deriv blockiUnitBump (u / η ^ 2) / η ^ 2 * (ε ^ 2 / (u + ε ^ 2)) -
          blockiUnitBump (u / η ^ 2) * (ε ^ 2 / (u + ε ^ 2) ^ 2)) u := by
    have hden : u + ε ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ blockiUnitBump (t / η ^ 2))
        (deriv blockiUnitBump (u / η ^ 2) / η ^ 2) u := by
      have hd1 :=
        ((blockiUnitBump.contDiff (n := (1 : ℕ))).differentiable one_ne_zero (u / η ^ 2)).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ ↦ t / η ^ 2) (1 / η ^ 2) u := (hasDerivAt_id u).div_const _
      have hcomp1 := HasDerivAt.comp (h₂ := (blockiUnitBump : ℝ → ℝ))
        (h := fun t : ℝ ↦ t / η ^ 2) u hd1 hd2
      exact hcomp1.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ ε ^ 2 / (t + ε ^ 2)) (-(ε ^ 2 / (u + ε ^ 2) ^ 2)) u := by
      have hd := (hasDerivAt_const u (ε ^ 2)).div ((hasDerivAt_id u).add_const (ε ^ 2)) hden
      exact hd.congr_deriv (by simp only [id_eq]; field_simp [hden]; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hdbar_eq (w : ℂ) :
      TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1 =
        ((deriv H (‖w‖ ^ 2) : ℝ) : ℂ) * w := by
    have hH_d : DifferentiableAt ℝ H (‖w‖ ^ 2) :=
      (hH_deriv (‖w‖ ^ 2) (sq_nonneg _)).differentiableAt
    have hnsq : HasFDerivAt (fun y : ℂ ↦ ‖y‖ ^ 2) (2 • innerSL ℝ w) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    have hcomp_real : HasFDerivAt (H ∘ fun y : ℂ ↦ ‖y‖ ^ 2)
        (deriv H (‖w‖ ^ 2) • (2 • innerSL ℝ w)) w :=
      hH_d.hasDerivAt.comp_hasFDerivAt w hnsq
    have hcomp : HasFDerivAt (ofRealCLM ∘ (H ∘ fun y : ℂ ↦ ‖y‖ ^ 2))
        (ofRealCLM.comp (deriv H (‖w‖ ^ 2) • (2 • innerSL ℝ w))) w :=
      ofRealCLM.hasFDerivAt.comp w hcomp_real
    change TauCeti.conjWirtingerDeriv (ofRealCLM ∘ (H ∘ fun y : ℂ ↦ ‖y‖ ^ 2)) w 1 = _
    rw [TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ofRealCLM_apply,
      innerSL_apply_apply, Complex.inner, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  have hcont_dbar : Continuous fun w : ℂ ↦
      TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1 := by
    have hsm : ContDiff ℝ 1 (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) :=
      (ofRealCLM.contDiff.comp (contDiff_blockiCutoff hε)).of_le (by simp)
    have hfd := hsm.continuous_fderiv one_ne_zero
    simp only [TauCeti.conjWirtingerDeriv_apply]
    exact (((hfd.clm_apply continuous_const).add
      ((hfd.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)
  have hcont_int : Continuous fun w : ℂ ↦
      ‖TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1‖ ^ 2 *
        ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
        ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δ ^ 2)) := by
    have hden1 : ∀ w : ℂ, ‖w‖ ^ 2 + δ ^ 2 ≠ 0 := fun w ↦ by positivity
    fun_prop (disch := exact hden1)
  have hint_ball : IntegrableOn (fun w : ℂ ↦
      ‖TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1‖ ^ 2 *
        ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
        ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δ ^ 2))) (ball (0 : ℂ) η) volume :=
    (hcont_int.continuousOn.integrableOn_compact (isCompact_closedBall 0 η)).mono_set
      ball_subset_closedBall
  refine ⟨hint_ball, ?_⟩
  have hpt : ∀ w ∈ ball (0 : ℂ) η,
      ‖TauCeti.conjWirtingerDeriv (fun y : ℂ ↦ (blockiCutoff η ε y : ℂ)) w 1‖ ^ 2 *
          ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
          ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δ ^ 2)) ≤
        (1 + η) * (ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) + (1 + η⁻¹) * Mb ^ 2 := by
    intro w hw
    have hw_lt : ‖w‖ < η := mem_ball_zero_iff.mp hw
    have h1sub_le : 1 - (‖w‖ ^ 2 + ε ^ 2) ≤ 1 := by linarith [sq_nonneg ‖w‖, sq_nonneg ε]
    have h1sub_nn : 0 ≤ 1 - (‖w‖ ^ 2 + ε ^ 2) := by
      have hsq : ‖w‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (hw_lt.trans hη_half) (norm_nonneg w) two_ne_zero
      have hεsq : ε ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        dsimp only [ε]
        have : η ^ 2 < (1 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hη_half hη.le two_ne_zero
        nlinarith
      nlinarith
    have hfrac_le : ‖w‖ ^ 2 / (‖w‖ ^ 2 + δ ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [sq_nonneg δ])
    have hdH := (hH_deriv (‖w‖ ^ 2) (sq_nonneg _)).deriv
    set a : ℝ := blockiUnitBump (‖w‖ ^ 2 / η ^ 2) * (ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2)
    set b : ℝ := deriv blockiUnitBump (‖w‖ ^ 2 / η ^ 2) / η ^ 2 * (ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2))
    have hyoung : (b - a) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := by
      have hdiff : (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 - (b - a) ^ 2 =
          η⁻¹ * (η * a + b) ^ 2 := by field_simp [hη.ne']; ring
      have : 0 ≤ η⁻¹ * (η * a + b) ^ 2 := by positivity
      linarith
    have ha_le : a ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) ≤ ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2 := by
      have hbu : blockiUnitBump (‖w‖ ^ 2 / η ^ 2) ^ 2 ≤ 1 := by
        nlinarith [blockiUnitBump.nonneg (x := ‖w‖ ^ 2 / η ^ 2),
          blockiUnitBump.le_one (x := ‖w‖ ^ 2 / η ^ 2)]
      have halg : a ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) =
          blockiUnitBump (‖w‖ ^ 2 / η ^ 2) ^ 2 * (ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) := by
        dsimp only [a]; field_simp [hε.ne', (show ‖w‖ ^ 2 + ε ^ 2 ≠ 0 by positivity)]
      rw [halg]
      exact mul_le_of_le_one_left (by positivity) hbu
    have hb_le : b ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) ≤ Mb ^ 2 := by
      have halg : b ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) =
          (deriv blockiUnitBump (‖w‖ ^ 2 / η ^ 2)) ^ 2 := by
        dsimp only [b, ε]
        field_simp [hη.ne', (show ‖w‖ ^ 2 + (η ^ 2) ^ 2 ≠ 0 by positivity)]
      rw [halg, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMb_bound _) 2
    rw [hdbar_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hdH]
    have hrew : (b - a) ^ 2 * ‖w‖ ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) *
          ((1 - (‖w‖ ^ 2 + ε ^ 2)) / (‖w‖ ^ 2 + δ ^ 2)) =
        ((b - a) ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2)) *
          ((‖w‖ ^ 2 / (‖w‖ ^ 2 + δ ^ 2)) * (1 - (‖w‖ ^ 2 + ε ^ 2))) := by ring
    rw [hrew]
    have hprod_le1 : (‖w‖ ^ 2 / (‖w‖ ^ 2 + δ ^ 2)) * (1 - (‖w‖ ^ 2 + ε ^ 2)) ≤ 1 :=
      (mul_le_of_le_one_left h1sub_nn hfrac_le).trans h1sub_le
    calc ((b - a) ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2)) *
            ((‖w‖ ^ 2 / (‖w‖ ^ 2 + δ ^ 2)) * (1 - (‖w‖ ^ 2 + ε ^ 2)))
        ≤ (b - a) ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) :=
          mul_le_of_le_one_right (by positivity) hprod_le1
      _ ≤ ((1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2) * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hyoung (by positivity)
      _ = (1 + η) * (a ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2)) +
            (1 + η⁻¹) * (b ^ 2 * ((‖w‖ ^ 2 + ε ^ 2) ^ 2 / ε ^ 2)) := by ring
      _ ≤ (1 + η) * (ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) + (1 + η⁻¹) * Mb ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left ha_le (by positivity))
            (mul_le_mul_of_nonneg_left hb_le (by positivity))
  obtain ⟨hpois_int, hpois_eq⟩ := integral_blocki_poisson_kernel_eq_pi hε
  have hball_lt : (volume : Measure ℂ) (ball (0 : ℂ) η) < ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
  have hdom1 : IntegrableOn (fun w : ℂ ↦ (1 + η) * (ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2))
      (ball (0 : ℂ) η) volume :=
    (hpois_int.const_mul (1 + η)).integrableOn
  have hdom2 : IntegrableOn (fun _ : ℂ ↦ (1 + η⁻¹) * Mb ^ 2) (ball (0 : ℂ) η) volume :=
    integrableOn_const hball_lt.ne
  have hmono := setIntegral_mono_on hint_ball (hdom1.add hdom2) measurableSet_ball hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hdom1 hdom2, integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
  have hvol : volume.real (ball (0 : ℂ) η) = Real.pi * η ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hη.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  have hsub_pois : ∫ w in ball (0 : ℂ) η, ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2 ∂volume ≤ Real.pi := by
    rw [← hpois_eq]
    exact setIntegral_le_integral hpois_int (ae_of_all _ fun w ↦ by positivity)
  have htail : Real.pi * η ^ 2 * ((1 + η⁻¹) * Mb ^ 2) ≤ Real.pi * (2 * Mb ^ 2 * η) := by
    have h1 : η ^ 2 * (1 + η⁻¹) = η ^ 2 + η := by field_simp [hη.ne']
    have h2 : η ^ 2 + η ≤ 2 * η := by nlinarith
    have h3 : η ^ 2 * ((1 + η⁻¹) * Mb ^ 2) ≤ 2 * Mb ^ 2 * η := by
      calc η ^ 2 * ((1 + η⁻¹) * Mb ^ 2) = (η ^ 2 * (1 + η⁻¹)) * Mb ^ 2 := by ring
        _ = (η ^ 2 + η) * Mb ^ 2 := by rw [h1]
        _ ≤ (2 * η) * Mb ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg Mb)
        _ = 2 * Mb ^ 2 * η := by ring
    calc Real.pi * η ^ 2 * ((1 + η⁻¹) * Mb ^ 2)
        = Real.pi * (η ^ 2 * ((1 + η⁻¹) * Mb ^ 2)) := by ring
      _ ≤ Real.pi * (2 * Mb ^ 2 * η) := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
  rw [hvol] at hmono
  have h1 : (1 + η) * ∫ w in ball (0 : ℂ) η, ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2 ∂volume ≤
      (1 + η) * Real.pi := mul_le_mul_of_nonneg_left hsub_pois (by positivity)
  linarith

end PlanarCutoff

/-! ### 4. Logarithmic-Pole Vanishing Criterion -/

section PoleVanishing

/-- **Singularity forcing at the origin**: if `h : ℂ → ℂ` is continuous on `ball 0 r` (`0 < r`)
and `‖h w‖ ^ 2 / ‖w‖ ^ 2` is integrable on `ball 0 r`, then `h 0 = 0`. -/
theorem eq_zero_of_continuousOn_integrable_inv_norm_sq {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn h (ball (0 : ℂ) r))
    (hint : IntegrableOn (fun w : ℂ ↦ ‖h w‖ ^ 2 / ‖w‖ ^ 2) (ball (0 : ℂ) r) volume) :
    h 0 = 0 := by
  by_contra h0
  have hpos : 0 < ‖h 0‖ := norm_pos_iff.mpr h0
  have hca : ContinuousAt h 0 := hcont.continuousAt (ball_mem_nhds 0 hr)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hca (‖h 0‖ / 2) (half_pos hpos)
  let r₀ : ℝ := min r r₁
  have hr₀_pos : 0 < r₀ := lt_min hr hr₁_pos
  have hr₀_le_r : r₀ ≤ r := min_le_left _ _
  have hr₀_le_r₁ : r₀ ≤ r₁ := min_le_right _ _
  have hlow : ∀ w ∈ ball (0 : ℂ) r₀, (‖h 0‖ / 2) ^ 2 ≤ ‖h w‖ ^ 2 := fun w hw ↦ by
    have hd : dist (h w) (h 0) < ‖h 0‖ / 2 :=
      hr₁ (lt_of_lt_of_le (mem_ball.mp hw) hr₀_le_r₁)
    rw [dist_eq_norm] at hd
    have hnorm : ‖h 0‖ / 2 ≤ ‖h w‖ := by
      have htri := norm_sub_norm_le (h 0) (h w)
      rw [norm_sub_rev] at htri
      linarith
    exact pow_le_pow_left₀ (half_pos hpos).le hnorm 2
  let A (k : ℕ) : Set ℂ := ball (0 : ℂ) (r₀ / (2 : ℝ) ^ k) \ ball (0 : ℂ) (r₀ / (2 : ℝ) ^ (k + 1))
  have hA_meas (k : ℕ) : MeasurableSet (A k) := measurableSet_ball.diff measurableSet_ball
  have hA_sub (k : ℕ) : A k ⊆ ball (0 : ℂ) r₀ := fun w hw ↦ by
    have hle : r₀ / (2 : ℝ) ^ k ≤ r₀ := div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))
    exact ball_subset_ball hle hw.1
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun w hwi hwj ↦ ?_
    have hle : r₀ / (2 : ℝ) ^ j ≤ r₀ / (2 : ℝ) ^ (i + 1) :=
      div_le_div_of_nonneg_left hr₀_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt)
    exact hwi.2 (ball_subset_ball hle hwj.1)
  have hA_vol (k : ℕ) : volume.real (A k) = 3 / 4 * Real.pi * (r₀ / (2 : ℝ) ^ k) ^ 2 := by
    have hsub : ball (0 : ℂ) (r₀ / (2 : ℝ) ^ (k + 1)) ⊆ ball (0 : ℂ) (r₀ / (2 : ℝ) ^ k) :=
      ball_subset_ball (div_le_div_of_nonneg_left hr₀_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k)))
    have hfin : (volume : Measure ℂ) (ball (0 : ℂ) (r₀ / (2 : ℝ) ^ k)) ≠ ⊤ := by
      rw [Complex.volume_ball]
      exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne
    have hdiff := measureReal_sdiff (μ := volume) hsub measurableSet_ball hfin
    have hv (ρ : ℝ) (hρ : 0 ≤ ρ) : volume.real (ball (0 : ℂ) ρ) = Real.pi * ρ ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    dsimp only [A]
    rw [hdiff, hv _ (by positivity), hv _ (by positivity), pow_succ]
    ring
  have hA_int (k : ℕ) :
      (‖h 0‖ / 2) ^ 2 * (3 / 4 * Real.pi) ≤
        ∫ w in A k, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume := by
    have hrad_pos : 0 < r₀ / (2 : ℝ) ^ k := by positivity
    have hint_k : IntegrableOn (fun w : ℂ ↦ ‖h w‖ ^ 2 / ‖w‖ ^ 2) (A k) volume :=
      hint.mono_set ((hA_sub k).trans (ball_subset_ball hr₀_le_r))
    have hA_lt : (volume : Measure ℂ) (A k) < ⊤ :=
      (measure_mono (hA_sub k)).trans_lt (by
        rw [Complex.volume_ball]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)
    have hconst : IntegrableOn (fun _ : ℂ ↦ (‖h 0‖ / 2) ^ 2 / (r₀ / (2 : ℝ) ^ k) ^ 2)
        (A k) volume := integrableOn_const hA_lt.ne
    have hmono := setIntegral_mono_on hconst hint_k (hA_meas k) fun w hw ↦ by
      have hw_pos : 0 < ‖w‖ := by
        have hge : r₀ / (2 : ℝ) ^ (k + 1) ≤ ‖w‖ := by
          simpa [mem_ball_zero_iff, not_lt] using hw.2
        exact lt_of_lt_of_le (by positivity) hge
      have hw_lt : ‖w‖ < r₀ / (2 : ℝ) ^ k := mem_ball_zero_iff.mp hw.1
      exact div_le_div₀ (by positivity) (hlow w (hA_sub k hw)) (sq_pos_of_pos hw_pos)
        (pow_le_pow_left₀ hw_pos.le hw_lt.le 2)
    rw [setIntegral_const, smul_eq_mul, hA_vol k] at hmono
    have heq : 3 / 4 * Real.pi * (r₀ / (2 : ℝ) ^ k) ^ 2 *
          ((‖h 0‖ / 2) ^ 2 / (r₀ / (2 : ℝ) ^ k) ^ 2) =
        (‖h 0‖ / 2) ^ 2 * (3 / 4 * Real.pi) := by
      field_simp [hrad_pos.ne']
    linarith
  have hsum_le (N : ℕ) :
      (N : ℝ) * ((‖h 0‖ / 2) ^ 2 * (3 / 4 * Real.pi)) ≤
        ∫ w in ball (0 : ℂ) r, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume := by
    have hU_sub : (⋃ k ∈ Finset.range N, A k) ⊆ ball (0 : ℂ) r :=
      iUnion₂_subset fun k _ ↦ (hA_sub k).trans (ball_subset_ball hr₀_le_r)
    have hsum_eq :
        ∫ w in ⋃ k ∈ Finset.range N, A k, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume =
          ∑ k ∈ Finset.range N, ∫ w in A k, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume :=
      integral_biUnion_finset (Finset.range N) (fun k _ ↦ hA_meas k)
        (fun i _ j _ hij ↦ hA_disj hij)
        (fun k _ ↦ hint.mono_set ((hA_sub k).trans (ball_subset_ball hr₀_le_r)))
    have hmono_U :
        ∫ w in ⋃ k ∈ Finset.range N, A k, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume ≤
          ∫ w in ball (0 : ℂ) r, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume :=
      setIntegral_mono_set hint (ae_of_all _ fun w ↦ by positivity) (Eventually.of_forall hU_sub)
    calc (N : ℝ) * ((‖h 0‖ / 2) ^ 2 * (3 / 4 * Real.pi))
        = ∑ _k ∈ Finset.range N, (‖h 0‖ / 2) ^ 2 * (3 / 4 * Real.pi) := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫ w in A k, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume :=
          Finset.sum_le_sum fun k _ ↦ hA_int k
      _ = ∫ w in ⋃ k ∈ Finset.range N, A k, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume := hsum_eq.symm
      _ ≤ ∫ w in ball (0 : ℂ) r, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume := hmono_U
  have hc_pos : 0 < (‖h 0‖ / 2) ^ 2 * (3 / 4 * Real.pi) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ w in ball (0 : ℂ) r, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume) /
    ((‖h 0‖ / 2) ^ 2 * (3 / 4 * Real.pi)))
  have hlt : ∫ w in ball (0 : ℂ) r, ‖h w‖ ^ 2 / ‖w‖ ^ 2 ∂volume <
      (N : ℝ) * ((‖h 0‖ / 2) ^ 2 * (3 / 4 * Real.pi)) := (div_lt_iff₀ hc_pos).mp hN
  linarith [hsum_le N]

end PoleVanishing

end PaperLib.SeveralComplexVariables
