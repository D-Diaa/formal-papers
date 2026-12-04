/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.OneDimSlab
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Isotropic Slab Transfer Contraction and Weighted Characteristic Energy Identity

Isotropic angular transfer operator (`slabIsotropicAvg`), exact integral transfer norm bound
(`slabTransferNorm`) and contraction ratio (`slabContractionConst`), one-dimensional $L^2([0, B])$
velocity-averaging smoothing, sharp symmetric bilinear and quadratic $L^2([0, B])$ contraction
inequalities, incoming flux-$L^2$ to spatial-$L^2$ trace smoothing, and the exponentially weighted
characteristic energy identity on a specular slab $[0, B] \times [-1, 1]$.

## Main declarations

* Isotropic transfer operator & exact constants: `slabIsotropicAvg`, `slabTransferNorm`,
  `slabContractionConst`, `one_sub_exp_le_slabTransferNorm`, `slabTransferNorm_le_one_sub`,
  `slabTransferNorm_pos`, `slabTransferNorm_lt_one`, `integral_one_add_exp_eq`,
  `slabContractionConst_eq_div`, `slabContractionConst_pos`,
  `slabContractionConst_lt_slabTransferNorm`, `slabContractionConst_lt_one`.
* Velocity-averaging smoothing & $L^2$ contractions: `continuousOn_slabIsotropicAvg`,
  `memLp_slabIsotropicAvg`, `integral_mul_slabIsotropicAvg_le`, `integral_sq_slabIsotropicAvg_le`,
  `integral_sq_le_slabContractionConst_mul`.
* Flux-$L^2$ trace smoothing, weighted energy identity & witnesses:
  `memLp_slabAngleAvg_slabMildSol_zero`, `integral_sq_slabAngleAvg_slabMildSol_zero_le`,
  `slabMildSol_weighted_energy_eq`, `slabContractionConst_one_witness`,
  `unbounded_flux_l2_witness`.
-/

public section
noncomputable section

namespace KineticTransport

open Filter MeasureTheory Set Topology

/-! ### 1. Isotropic angular transfer operator and exact integral contraction constants -/

section IsotropicConstants

private theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (C : ℝ) (hf : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  (integrable_const (|C|)).mono' hf (hb.mono fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact hx.trans (le_abs_self C))

/-- Normalized isotropic slab angular transfer operator
$(\mathcal{K}_B u)(x) = \frac{1}{2}\langle \Psi_B[0, (s, \mu) \mapsto u(s)](x, \cdot) \rangle$. -/
def slabIsotropicAvg (B : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * slabAngleAvg (slabMildSol B 0 (fun s _ ↦ u s) x)

theorem slabIsotropicAvg_def (B : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    slabIsotropicAvg B u x = (1 / 2) * slabAngleAvg (slabMildSol B 0 (fun s _ ↦ u s) x) := by
  rw [slabIsotropicAvg]

/-- Unnormalized angular average of a zero-boundary isotropic mild solution in terms of
`slabIsotropicAvg`. -/
theorem slabAngleAvg_slabMildSol_zero_eq (B : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    slabAngleAvg (slabMildSol B 0 (fun s _ ↦ u s) x) = 2 * slabIsotropicAvg B u x := by
  rw [slabIsotropicAvg_def]; ring

@[simp, grind =]
theorem slabIsotropicAvg_zero (B x : ℝ) : slabIsotropicAvg B 0 x = 0 := by
  rw [slabIsotropicAvg_def, show slabMildSol B 0 (fun s _ ↦ (0 : ℝ → ℝ) s) x = 0 by
    ext μ; exact slabMildSol_zero_data B x μ, slabAngleAvg_zero, mul_zero]

@[simp]
theorem slabIsotropicAvg_const_mul (B c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    slabIsotropicAvg B (fun s ↦ c * u s) x = c * slabIsotropicAvg B u x := by
  rw [slabIsotropicAvg_def, slabIsotropicAvg_def]
  have heq : slabMildSol B 0 (fun s _ ↦ c * u s) x =
      fun μ ↦ c * slabMildSol B 0 (fun s _ ↦ u s) x μ := by
    ext μ
    simpa [Pi.zero_def, mul_zero] using slabMildSol_const_mul B c (fun _ ↦ 0) (fun s _ ↦ u s) x μ
  rw [heq, slabAngleAvg_const_mul]; ring

/-- Exact isotropic slab transfer norm bound $c(B) = \int_0^1 (1 - e^{-B/\mu})\,d\mu$. -/
def slabTransferNorm (B : ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, (1 - Real.exp (-B / μ))

theorem slabTransferNorm_def (B : ℝ) :
    slabTransferNorm B = ∫ μ in (0 : ℝ)..1, (1 - Real.exp (-B / μ)) := by
  rw [slabTransferNorm]

/-- Exact isotropic slab contraction constant
$\kappa(B) = \frac{\int_0^1 (1 - e^{-B/\mu})\,d\mu}{\int_0^1 (1 + e^{-B/\mu})\,d\mu}$. -/
def slabContractionConst (B : ℝ) : ℝ :=
  (∫ μ in (0 : ℝ)..1, (1 - Real.exp (-B / μ))) /
    ∫ μ in (0 : ℝ)..1, (1 + Real.exp (-B / μ))

theorem slabContractionConst_def (B : ℝ) :
    slabContractionConst B =
      (∫ μ in (0 : ℝ)..1, (1 - Real.exp (-B / μ))) /
        ∫ μ in (0 : ℝ)..1, (1 + Real.exp (-B / μ)) := by
  rw [slabContractionConst]

@[simp, grind =]
theorem slabTransferNorm_zero : slabTransferNorm 0 = 0 := by
  simp [slabTransferNorm_def]

@[simp, grind =]
theorem slabContractionConst_zero : slabContractionConst 0 = 0 := by
  simp [slabContractionConst_def]

private theorem integrableOn_exp_neg_div {B : ℝ} (hB : 0 ≤ B) :
    IntegrableOn (fun μ : ℝ ↦ Real.exp (-B / μ)) (Ioo 0 1) volume := by
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
  exact integrable_of_bdd 1
    (Real.measurable_exp.comp (measurable_const.div measurable_id)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun μ hμ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.1.le))

private theorem intervalIntegrable_exp_neg_div {B : ℝ} (hB : 0 ≤ B) :
    IntervalIntegrable (fun μ : ℝ ↦ Real.exp (-B / μ)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (integrableOn_exp_neg_div hB)

/-- Interval integrability of $\mu \mapsto 1 - e^{-B/\mu}$ on $[0, 1]$ for $B \ge 0$. -/
theorem intervalIntegrable_one_sub_exp {B : ℝ} (hB : 0 ≤ B) :
    IntervalIntegrable (fun μ : ℝ ↦ 1 - Real.exp (-B / μ)) volume 0 1 :=
  intervalIntegrable_const.sub (intervalIntegrable_exp_neg_div hB)

/-- Interval integrability of $\mu \mapsto 1 + e^{-B/\mu}$ on $[0, 1]$ for $B \ge 0$. -/
theorem intervalIntegrable_one_add_exp {B : ℝ} (hB : 0 ≤ B) :
    IntervalIntegrable (fun μ : ℝ ↦ 1 + Real.exp (-B / μ)) volume 0 1 :=
  intervalIntegrable_const.add (intervalIntegrable_exp_neg_div hB)

/-- Lower bound $1 - e^{-B} \le c(B)$ for $B \ge 0$. -/
theorem one_sub_exp_le_slabTransferNorm {B : ℝ} (hB : 0 ≤ B) :
    1 - Real.exp (-B) ≤ slabTransferNorm B := by
  rw [slabTransferNorm_def]
  have hconst : (1 - Real.exp (-B) : ℝ) = ∫ _ in (0 : ℝ)..1, (1 - Real.exp (-B)) := by
    simp [intervalIntegral.integral_const]
  rw [hconst, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_one_sub_exp hB))
    measurableSet_Ioc fun μ hμ ↦ ?_
  have hle : -B / μ ≤ -B := by
    rw [div_le_iff₀ hμ.1]
    nlinarith [hμ.2]
  linarith [Real.exp_le_exp.mpr hle]

/-- Nonnegativity $0 \le c(B)$ for $B \ge 0$. -/
theorem slabTransferNorm_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ slabTransferNorm B := by
  have he : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [one_sub_exp_le_slabTransferNorm hB]

/-- Strict positivity $0 < c(B)$ for $B > 0$. -/
theorem slabTransferNorm_pos {B : ℝ} (hB : 0 < B) : 0 < slabTransferNorm B := by
  have he : Real.exp (-B) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith [one_sub_exp_le_slabTransferNorm hB.le]

/-- Elementary upper bound $c(B) \le 1 - \frac{1}{2}e^{-2B}$ for $B \ge 0$. -/
theorem slabTransferNorm_le_one_sub {B : ℝ} (hB : 0 ≤ B) :
    slabTransferNorm B ≤ 1 - (1 / 2) * Real.exp (-2 * B) := by
  have hexp_int := integrableOn_exp_neg_div hB
  rw [slabTransferNorm_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,
    integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hexp_int, setIntegral_const,
    Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, one_smul]
  have hsub_half : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left (by norm_num)
  have hlower : (1 / 2) * Real.exp (-2 * B) ≤ ∫ ν in Ioo (0 : ℝ) 1, Real.exp (-B / ν) := by
    calc
      (1 / 2) * Real.exp (-2 * B) = ∫ _ in Ioo (1 / 2 : ℝ) 1, Real.exp (-2 * B) := by
        rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
          max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]; ring
      _ ≤ ∫ ν in Ioo (1 / 2 : ℝ) 1, Real.exp (-B / ν) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hexp_int.mono_set hsub_half) measurableSet_Ioo fun ν hν ↦ Real.exp_le_exp.mpr (by
            have hdiv : B / ν ≤ 2 * B :=
              (div_le_iff₀ (by linarith [hν.1])).mpr (by nlinarith [hν.1])
            simpa [neg_div] using neg_le_neg hdiv)
      _ ≤ ∫ ν in Ioo (0 : ℝ) 1, Real.exp (-B / ν) :=
        setIntegral_mono_set hexp_int (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Filter.Eventually.of_forall hsub_half)
  linarith

/-- Strict sub-unity bound $c(B) < 1$ for $B \ge 0$. -/
theorem slabTransferNorm_lt_one {B : ℝ} (hB : 0 ≤ B) : slabTransferNorm B < 1 := by
  linarith [slabTransferNorm_le_one_sub hB, Real.exp_pos (-2 * B)]

/-- Exact denominator identity $\int_0^1 (1 + e^{-B/\mu})\,d\mu = 2 - c(B)$ for $B \ge 0$. -/
theorem integral_one_add_exp_eq {B : ℝ} (hB : 0 ≤ B) :
    (∫ μ in (0 : ℝ)..1, (1 + Real.exp (-B / μ))) = 2 - slabTransferNorm B := by
  have hsum := intervalIntegral.integral_add (intervalIntegrable_one_sub_exp hB)
    (intervalIntegrable_one_add_exp hB)
  have h2 : (∫ μ in (0 : ℝ)..1, (1 - Real.exp (-B / μ) + (1 + Real.exp (-B / μ)))) = 2 := by
    rw [show (fun μ : ℝ ↦ 1 - Real.exp (-B / μ) + (1 + Real.exp (-B / μ))) = fun _ ↦ (2 : ℝ) by
      ext; ring]
    simp [intervalIntegral.integral_const]
  rw [← slabTransferNorm_def, h2] at hsum
  linarith

/-- Exact rational identity $\kappa(B) = c(B) / (2 - c(B))$ for $B \ge 0$. -/
theorem slabContractionConst_eq_div {B : ℝ} (hB : 0 ≤ B) :
    slabContractionConst B = slabTransferNorm B / (2 - slabTransferNorm B) := by
  rw [slabContractionConst_def, ← slabTransferNorm_def, integral_one_add_exp_eq hB]

/-- Nonnegativity $0 \le \kappa(B)$ for $B \ge 0$. -/
theorem slabContractionConst_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ slabContractionConst B := by
  rw [slabContractionConst_eq_div hB]
  exact div_nonneg (slabTransferNorm_nonneg hB) (by linarith [slabTransferNorm_lt_one hB])

/-- Strict positivity $0 < \kappa(B)$ for $B > 0$. -/
theorem slabContractionConst_pos {B : ℝ} (hB : 0 < B) : 0 < slabContractionConst B := by
  rw [slabContractionConst_eq_div hB.le]
  exact div_pos (slabTransferNorm_pos hB) (by linarith [slabTransferNorm_lt_one hB.le])

/-- Comparison $\kappa(B) \le c(B)$ for $B \ge 0$. -/
theorem slabContractionConst_le_slabTransferNorm {B : ℝ} (hB : 0 ≤ B) :
    slabContractionConst B ≤ slabTransferNorm B := by
  rw [slabContractionConst_eq_div hB]
  exact div_le_self (slabTransferNorm_nonneg hB) (by linarith [slabTransferNorm_lt_one hB])

/-- Strict comparison $\kappa(B) < c(B)$ for $B > 0$. -/
theorem slabContractionConst_lt_slabTransferNorm {B : ℝ} (hB : 0 < B) :
    slabContractionConst B < slabTransferNorm B := by
  rw [slabContractionConst_eq_div hB.le]
  exact div_lt_self (slabTransferNorm_pos hB) (by linarith [slabTransferNorm_lt_one hB.le])

/-- Strict sub-unity bound $\kappa(B) < 1$ for $B \ge 0$. -/
theorem slabContractionConst_lt_one {B : ℝ} (hB : 0 ≤ B) : slabContractionConst B < 1 :=
  (slabContractionConst_le_slabTransferNorm hB).trans_lt (slabTransferNorm_lt_one hB)

end IsotropicConstants

/-! ### 2. $L^2([0, B])$ velocity-averaging continuity and bilinear/quadratic contractions -/

section IsotropicContraction

private theorem integral_exp_sub_div_slab (a b c z μ : ℝ) :
    ∫ s in a..b, c * ((-1 / μ) * Real.exp ((z - s) / μ)) =
      c * (Real.exp ((z - b) / μ) - Real.exp ((z - a) / μ)) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t ↦ c * Real.exp ((z - t) / μ))
        (c * ((-1 / μ) * Real.exp ((z - s) / μ))) s := by
    intro s _
    exact ((((hasDerivAt_const s z).sub (hasDerivAt_id s)).div_const μ).exp.const_mul c).congr_deriv
      (by dsimp; ring)
  have hint : IntervalIntegrable (fun s ↦ c * ((-1 / μ) * Real.exp ((z - s) / μ))) volume a b :=
    (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).div_const μ)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

private theorem integrableOn_inv_sqrt_abs :
    IntegrableOn (fun μ : ℝ ↦ 1 / Real.sqrt |μ|) (Ioo (-1) 1) volume := by
  have hp : IntervalIntegrable (fun μ : ℝ ↦ |μ| ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).congr
      fun μ hμ ↦ by rw [uIoc_of_le zero_le_one] at hμ; rw [abs_of_pos hμ.1]
  have hn : IntervalIntegrable (fun μ : ℝ ↦ |μ| ^ (-(1 / 2 : ℝ))) volume (-1) 0 := by
    simpa [abs_neg] using (IntervalIntegrable.iff_comp_neg (by simp)).mp hp.symm
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
    (hn.trans hp)).congr_fun (fun μ _ ↦ ?_) measurableSet_Ioo
  dsimp; rw [one_div, Real.sqrt_eq_rpow, show (-2⁻¹ : ℝ) = -(1 / 2) by norm_num,
    Real.rpow_neg (abs_nonneg μ), ← one_div]

private theorem integral_exp_two_div_le {a b c sgn ν : ℝ} (hab : a ≤ b) (hν : 0 < ν)
    (hsgn : sgn = 1 ∨ sgn = -1) (hd : ∀ s ∈ Icc a b, 0 ≤ c + sgn * s) :
    ∫ s in a..b, (1 / (2 * ν)) * Real.exp (-2 * (c + sgn * s) / ν) ≤ 1 / 4 := by
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt
      (fun t ↦ (-sgn / 4) * Real.exp (-2 * (c + sgn * t) / ν))
      ((1 / (2 * ν)) * Real.exp (-2 * (c + sgn * s) / ν)) s := by
    intro s _
    have hd1 : HasDerivAt (fun t ↦ -2 * (c + sgn * t) / ν) (-2 * sgn / ν) s := by
      simpa using ((((hasDerivAt_id s).const_mul sgn).const_add c).const_mul (-2)).div_const ν
    refine (hd1.exp.const_mul (-sgn / 4)).congr_deriv ?_
    rcases hsgn with rfl | rfl <;> field_simp [hν.ne'] <;> ring
  have hint : IntervalIntegrable
      (fun s ↦ (1 / (2 * ν)) * Real.exp (-2 * (c + sgn * s) / ν)) volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_const.add (continuous_const.mul continuous_id)).const_mul (-2)).div_const
        ν)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rcases hsgn with rfl | rfl
  · have he : Real.exp (-2 * (c + 1 * a) / ν) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hd a ⟨le_rfl, hab⟩])
        hν.le)
    linarith [Real.exp_pos (-2 * (c + 1 * b) / ν)]
  · have he : Real.exp (-2 * (c + -1 * b) / ν) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hd b ⟨hab, le_rfl⟩])
        hν.le)
    linarith [Real.exp_pos (-2 * (c + -1 * a) / ν)]

private theorem abs_slabMildSol_isotropic_le_inv_sqrt {B x μ : ℝ} {u : ℝ → ℝ}
    (hx : x ∈ Icc 0 B) (hμ : μ ≠ 0) (hu2 : IntegrableOn (fun s ↦ (u s) ^ 2) (Icc 0 B) volume) :
    |slabMildSol B 0 (fun s _ ↦ u s) x μ| ≤
      ((∫ s in Icc 0 B, (u s) ^ 2) + 1) * (1 / Real.sqrt |μ|) := by
  have hE_nonneg : 0 ≤ ∫ s in Icc 0 B, (u s) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hbranch : ∀ (a b c sgn ν : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 B) (hν : 0 < ν)
      (hsgn : sgn = 1 ∨ sgn = -1) (hd : ∀ s ∈ Icc a b, 0 ≤ c + sgn * s),
      |∫ s in a..b, (1 / ν) * u s * Real.exp (-(c + sgn * s) / ν)| ≤
        ((1 / 2) * (∫ s in Icc 0 B, (u s) ^ 2) + 1 / 4) * (1 / Real.sqrt ν) := by
    intro a b c sgn ν hab hsub hν hsgn hd
    let k : ℝ → ℝ := fun s ↦ (1 / (2 * ν)) * Real.exp (-2 * (c + sgn * s) / ν)
    have hk_int : IntervalIntegrable k volume a b :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.add (continuous_const.mul continuous_id)).const_mul (-2)).div_const
          ν)))).intervalIntegrable a b
    have hu_ab : IntervalIntegrable (fun s ↦ (u s) ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hu2.mono_set hsub)
    calc
      |∫ s in a..b, (1 / ν) * u s * Real.exp (-(c + sgn * s) / ν)|
        ≤ ∫ s in a..b, ‖(1 / ν) * u s * Real.exp (-(c + sgn * s) / ν)‖ := by
          rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, (1 / Real.sqrt ν) * ((1 / 2) * (u s) ^ 2 + k s) := by
          by_cases hint : IntervalIntegrable
              (fun s ↦ ‖(1 / ν) * u s * Real.exp (-(c + sgn * s) / ν)‖) volume a b
          · refine intervalIntegral.integral_mono_on hab hint
              (((hu_ab.const_mul (1 / 2)).add hk_int).const_mul _) fun s _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hν),
              abs_of_pos (Real.exp_pos _)]
            have hsq_rt : (Real.exp (-(c + sgn * s) / ν) / Real.sqrt ν) ^ 2 = 2 * k s := by
              dsimp [k]; rw [div_pow, Real.sq_sqrt hν.le, ← Real.exp_nat_mul]; ring_nf
            have hyoung : |u s| * (Real.exp (-(c + sgn * s) / ν) / Real.sqrt ν) ≤
                (1 / 2) * (u s) ^ 2 + k s := by
              have h0 := sq_nonneg (|u s| - Real.exp (-(c + sgn * s) / ν) / Real.sqrt ν)
              rw [sub_sq, sq_abs, hsq_rt, mul_assoc 2] at h0; linarith
            have hid : (1 / ν) * |u s| * Real.exp (-(c + sgn * s) / ν) =
                (1 / Real.sqrt ν) *
                  (|u s| * (Real.exp (-(c + sgn * s) / ν) / Real.sqrt ν)) := by
              field_simp [hν.ne', (Real.sqrt_pos.mpr hν).ne']; rw [Real.sq_sqrt hν.le]; ring
            rw [hid]
            exact mul_le_mul_of_nonneg_left hyoung (one_div_nonneg.mpr (Real.sqrt_nonneg ν))
          · rw [intervalIntegral.integral_undef hint]
            exact intervalIntegral.integral_nonneg hab fun s _ ↦ mul_nonneg
              (one_div_nonneg.mpr (Real.sqrt_nonneg ν))
              (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
                (mul_nonneg (by positivity) (Real.exp_pos _).le))
      _ = ((1 / 2) * (∫ s in a..b, (u s) ^ 2) + ∫ s in a..b, k s) * (1 / Real.sqrt ν) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (hu_ab.const_mul (1 / 2)) hk_int,
            intervalIntegral.integral_const_mul, mul_comm]
      _ ≤ ((1 / 2) * (∫ s in Icc 0 B, (u s) ^ 2) + 1 / 4) * (1 / Real.sqrt ν) := by
          have hu_le : ∫ s in a..b, (u s) ^ 2 ≤ ∫ s in Icc 0 B, (u s) ^ 2 := by
            rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
            exact setIntegral_mono_set hu2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Filter.Eventually.of_forall hsub)
          have hk_le : ∫ s in a..b, k s ≤ 1 / 4 := integral_exp_two_div_le hab hν hsgn hd
          exact mul_le_mul_of_nonneg_right (by linarith) (one_div_nonneg.mpr (Real.sqrt_nonneg ν))
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · have hν : 0 < -μ := neg_pos.mpr hneg
    rw [slabMildSol_of_neg hneg, abs_of_neg hneg]; simp only [Pi.zero_apply, zero_mul, zero_add]
    have hb1 := hbranch 0 B (2 * B - x) (-1) (-μ) (hx.1.trans hx.2) Subset.rfl hν (Or.inr rfl)
      fun s hs ↦ by linarith [hx.2, hs.2]
    have hb2 := hbranch x B (-x) 1 (-μ) hx.2 (Icc_subset_Icc_left hx.1) hν (Or.inl rfl)
      fun s hs ↦ by linarith [hs.1]
    have hr1 : (∫ s in (0 : ℝ)..B, (-1 / μ) * u s * Real.exp ((2 * B - x - s) / μ)) =
        ∫ s in (0 : ℝ)..B, (1 / -μ) * u s * Real.exp (-((2 * B - x) + -1 * s) / -μ) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show -1 / μ = 1 / -μ by ring,
          show (2 * B - x - s) / μ = -((2 * B - x) + -1 * s) / -μ by ring]
    have hr2 : (∫ s in x..B, (-1 / μ) * u s * Real.exp ((s - x) / μ)) =
        ∫ s in x..B, (1 / -μ) * u s * Real.exp (-(-x + 1 * s) / -μ) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show -1 / μ = 1 / -μ by ring, show (s - x) / μ = -(-x + 1 * s) / -μ by ring]
    rw [hr1, hr2]
    exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (one_div_nonneg.mpr (Real.sqrt_nonneg _))))
  · rw [slabMildSol_of_pos hpos, abs_of_pos hpos]; simp only [Pi.zero_apply, zero_mul, zero_add]
    have hb := hbranch 0 x x (-1) μ hx.1 (Icc_subset_Icc_right hx.2) hpos (Or.inr rfl)
      fun s hs ↦ by linarith [hs.2]
    have hr : (∫ s in (0 : ℝ)..x, (1 / μ) * u s * Real.exp (-(x - s) / μ)) =
        ∫ s in (0 : ℝ)..x, (1 / μ) * u s * Real.exp (-(x + -1 * s) / μ) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [show -(x - s) / μ = -(x + -1 * s) / μ by ring]
    rw [hr]; exact hb.trans (mul_le_mul_of_nonneg_right (by linarith)
      (one_div_nonneg.mpr (Real.sqrt_nonneg μ)))

private theorem aestronglyMeasurable_isotropic_src {B : ℝ} {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 B))) :
    AEStronglyMeasurable (Function.uncurry fun s (_ : ℝ) ↦ u s)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc (-1) 1))) :=
  hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst

/-- One-dimensional $L^2$ velocity-averaging smoothing: if $u \in L^2([0, B])$, then
`slabIsotropicAvg B u` is continuous on `Icc 0 B`. -/
theorem continuousOn_slabIsotropicAvg {B : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc 0 B))) :
    ContinuousOn (slabIsotropicAvg B u) (Icc 0 B) := by
  by_cases hB : 0 ≤ B
  · have : Fact (volume (Icc 0 B) < ⊤) := ⟨measure_Icc_lt_top⟩
    have hu_l1 : IntegrableOn u (Icc 0 B) volume := hu.integrable one_le_two
    have hu_sq : IntegrableOn (fun s ↦ (u s) ^ 2) (Icc 0 B) volume := hu.integrable_sq
    have hae0 : ∀ᵐ μ : ℝ ∂volume, μ ≠ 0 := ae_iff.mpr (by simp)
    have hdom : ContinuousOn
        (fun x ↦ ∫ μ in Ioo (-1 : ℝ) 1, slabMildSol B 0 (fun s _ ↦ u s) x μ) (Icc 0 B) := by
      refine continuousOn_of_dominated
        (fun x hx ↦ aestronglyMeasurable_slabMildSol hx aestronglyMeasurable_zero
          (aestronglyMeasurable_isotropic_src hu.aestronglyMeasurable)) ?_
        (integrableOn_inv_sqrt_abs.const_mul ((∫ s in Icc 0 B, (u s) ^ 2) + 1)) ?_
      · intro x hx
        filter_upwards [ae_restrict_of_ae hae0] with μ hμ0
        rw [Real.norm_eq_abs]; exact abs_slabMildSol_isotropic_le_inv_sqrt hx hμ0 hu_sq
      · filter_upwards [ae_restrict_of_ae hae0] with μ hμ0
        exact continuousOn_slabMildSol_x_of_integrableOn hμ0 hu_l1
    exact ((continuousOn_const (c := (1 / 2 : ℝ))).mul hdom).congr fun x _ ↦ by
      dsimp; rw [slabIsotropicAvg_def, slabAngleAvg_eq_setIntegral_Ioo]
  · rw [Icc_eq_empty hB]; exact continuousOn_empty _

/-- `slabIsotropicAvg B` maps $L^2([0, B])$ into $L^2([0, B])$. -/
theorem memLp_slabIsotropicAvg {B : ℝ} {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc 0 B))) :
    MemLp (slabIsotropicAvg B u) 2 (volume.restrict (Icc 0 B)) := by
  have : Fact (volume (Icc 0 B) < ⊤) := ⟨measure_Icc_lt_top⟩
  have hw_cont : ContinuousOn (slabIsotropicAvg B u) (Icc 0 B) := continuousOn_slabIsotropicAvg hu
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  exact (memLp_two_iff_integrable_sq (hw_cont.aestronglyMeasurable measurableSet_Icc)).mpr
    (integrable_of_bdd (Mw ^ 2) ((hw_cont.pow 2).aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
        rw [abs_pow]; have hle := hMw x hx; rw [Real.norm_eq_abs] at hle
        nlinarith [abs_nonneg (slabIsotropicAvg B u x)]))

private theorem slabMildSol_isotropic_sym_sum {B x ν : ℝ} {u : ℝ → ℝ}
    (hx : x ∈ Icc 0 B) (hν : 0 < ν) (hu : IntegrableOn u (Icc 0 B) volume) :
    (1 / 2) * (slabMildSol B 0 (fun s _ ↦ u s) x ν + slabMildSol B 0 (fun s _ ↦ u s) x (-ν)) =
      ∫ s in Icc 0 B,
        ((1 / (2 * ν)) * (Real.exp (-|x - s| / ν) + Real.exp (-(2 * B - x - s) / ν))) * u s := by
  have hu_int : IntervalIntegrable u volume 0 B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hx.1.trans hx.2)).mpr hu
  have hint_abs : IntervalIntegrable (fun s ↦ u s * ((1 / ν) * Real.exp (-|x - s| / ν)))
      volume 0 B :=
    hu_int.mul_continuousOn (continuousOn_const.mul (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).abs.neg).div_const ν)).continuousOn)
  have hint_ref : IntervalIntegrable
      (fun s ↦ u s * ((1 / ν) * Real.exp (-(2 * B - x - s) / ν))) volume 0 B :=
    hu_int.mul_continuousOn (continuousOn_const.mul (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).neg).div_const ν)).continuousOn)
  have hsub1 : uIcc 0 x ⊆ uIcc 0 B :=
    uIcc_subset_uIcc_left (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx)
  have hsub2 : uIcc x B ⊆ uIcc 0 B :=
    uIcc_subset_uIcc_right (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx)
  rw [slabMildSol_of_pos hν, slabMildSol_of_neg (neg_lt_zero.mpr hν)]
  simp only [Pi.zero_apply, zero_mul, zero_add]
  have hp1 : (∫ s in (0 : ℝ)..x, (1 / ν) * u s * Real.exp (-(x - s) / ν)) =
      ∫ s in (0 : ℝ)..x, u s * ((1 / ν) * Real.exp (-|x - s| / ν)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; ring
  have hp2 : (∫ s in x..B, (-1 / -ν) * u s * Real.exp ((s - x) / -ν)) =
      ∫ s in x..B, u s * ((1 / ν) * Real.exp (-|x - s| / ν)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub,
        show -1 / -ν = 1 / ν by ring, show (s - x) / -ν = -(s - x) / ν by ring]; ring
  have hp3 : (∫ s in (0 : ℝ)..B, (-1 / -ν) * u s * Real.exp ((2 * B - x - s) / -ν)) =
      ∫ s in (0 : ℝ)..B, u s * ((1 / ν) * Real.exp (-(2 * B - x - s) / ν)) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [show -1 / -ν = 1 / ν by ring, show (2 * B - x - s) / -ν = -(2 * B - x - s) / ν by ring]
      ring
  rw [hp1, hp2, hp3]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint_abs.mono_set hsub1) (hint_abs.mono_set hsub2)
  have hcomb : (1 / 2) * ((∫ s in (0 : ℝ)..x, u s * ((1 / ν) * Real.exp (-|x - s| / ν))) +
      ((∫ s in (0 : ℝ)..B, u s * ((1 / ν) * Real.exp (-(2 * B - x - s) / ν))) +
        ∫ s in x..B, u s * ((1 / ν) * Real.exp (-|x - s| / ν)))) =
      (1 / 2) * ((∫ s in (0 : ℝ)..B, u s * ((1 / ν) * Real.exp (-|x - s| / ν))) +
        ∫ s in (0 : ℝ)..B, u s * ((1 / ν) * Real.exp (-(2 * B - x - s) / ν))) := by linarith
  rw [hcomb, ← intervalIntegral.integral_add hint_abs hint_ref,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (hx.1.trans hx.2),
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring

private theorem integral_isotropic_kernel_le {B x ν : ℝ} (hx : x ∈ Icc 0 B) (hν : 0 < ν) :
    ∫ s in Icc 0 B,
      (1 / (2 * ν)) * (Real.exp (-|x - s| / ν) + Real.exp (-(2 * B - x - s) / ν)) ≤
      1 - Real.exp (-B / ν) := by
  have heq : (1 / 2) * (slabMildSol B 0 (fun _ _ ↦ (1 : ℝ)) x ν +
      slabMildSol B 0 (fun _ _ ↦ (1 : ℝ)) x (-ν)) =
      ∫ s in Icc 0 B,
        (1 / (2 * ν)) * (Real.exp (-|x - s| / ν) + Real.exp (-(2 * B - x - s) / ν)) :=
    (slabMildSol_isotropic_sym_sum (u := fun _ ↦ (1 : ℝ)) hx hν
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).trans
      (setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_one _)
  rw [← heq, slabMildSol_of_pos hν, slabMildSol_of_neg (neg_lt_zero.mpr hν)]
  simp only [Pi.zero_apply, zero_mul, zero_add, mul_one]
  have h1 : (∫ s in (0 : ℝ)..x, (1 / ν) * Real.exp (-(x - s) / ν)) = 1 - Real.exp (-x / ν) := by
    rw [show (fun s ↦ (1 / ν) * Real.exp (-(x - s) / ν)) =
        fun s ↦ (1 : ℝ) * ((-1 / (-ν)) * Real.exp ((x - s) / (-ν))) by
          ext s; rw [show -(x - s) / ν = (x - s) / (-ν) by ring]; ring,
      integral_exp_sub_div_slab, sub_self, zero_div, Real.exp_zero,
      show (x - 0) / (-ν) = -x / ν by ring]; ring
  have h2 : (∫ s in (0 : ℝ)..B, (-1 / -ν) * Real.exp ((2 * B - x - s) / -ν)) =
      Real.exp (-(B - x) / ν) - Real.exp (-(2 * B - x) / ν) := by
    rw [show (fun s ↦ (-1 / -ν) * Real.exp ((2 * B - x - s) / -ν)) =
        fun s ↦ (1 : ℝ) * ((-1 / (-ν)) * Real.exp (((2 * B - x) - s) / (-ν))) by
          ext s; rw [show (2 * B - x - s) / -ν = ((2 * B - x) - s) / (-ν) by ring]; ring,
      integral_exp_sub_div_slab, show ((2 * B - x) - B) / (-ν) = -(B - x) / ν by ring,
      show ((2 * B - x) - 0) / (-ν) = -(2 * B - x) / ν by ring]; ring
  have h3 : (∫ s in x..B, (-1 / -ν) * Real.exp ((s - x) / -ν)) =
      1 - Real.exp (-(B - x) / ν) := by
    rw [show (fun s ↦ (-1 / -ν) * Real.exp ((s - x) / -ν)) =
        fun s ↦ (-1 : ℝ) * ((-1 / ν) * Real.exp ((x - s) / ν)) by
          ext s; rw [show (s - x) / -ν = (x - s) / ν by ring]; ring,
      integral_exp_sub_div_slab, sub_self, zero_div, Real.exp_zero,
      show (x - B) / ν = -(B - x) / ν by ring]; ring
  rw [h1, h2, h3]
  have hsq := sq_nonneg (Real.exp (-x / (2 * ν)) - Real.exp (-(2 * B - x) / (2 * ν)))
  have ha : Real.exp (-x / (2 * ν)) ^ 2 = Real.exp (-x / ν) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hb : Real.exp (-(2 * B - x) / (2 * ν)) ^ 2 = Real.exp (-(2 * B - x) / ν) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hab : Real.exp (-x / (2 * ν)) * Real.exp (-(2 * B - x) / (2 * ν)) = Real.exp (-B / ν) := by
    rw [← Real.exp_add]; congr 1; field_simp [hν.ne']; ring
  rw [sub_sq, ha, hb, mul_assoc 2, hab] at hsq; linarith

/-- Sharp symmetric bilinear contraction inequality for `slabIsotropicAvg` on $L^2([0, B])$ with
exact integral constant `slabTransferNorm B`. -/
theorem integral_mul_slabIsotropicAvg_le {B : ℝ} {u v : ℝ → ℝ} (hB : 0 ≤ B)
    (hu : MemLp u 2 (volume.restrict (Icc 0 B)))
    (hv : MemLp v 2 (volume.restrict (Icc 0 B))) :
    ∫ x in Icc 0 B, v x * slabIsotropicAvg B u x ≤
      slabTransferNorm B *
        ((1 / 2) * ((∫ x in Icc 0 B, (u x) ^ 2) + ∫ x in Icc 0 B, (v x) ^ 2)) := by
  have : Fact (volume (Icc 0 B) < ⊤) := ⟨measure_Icc_lt_top⟩
  have hu_l1 : IntegrableOn u (Icc 0 B) volume := hu.integrable one_le_two
  have hv_l1 : IntegrableOn v (Icc 0 B) volume := hv.integrable one_le_two
  have hu_sq : IntegrableOn (fun x ↦ (u x) ^ 2) (Icc 0 B) volume := hu.integrable_sq
  have hv_sq : IntegrableOn (fun x ↦ (v x) ^ 2) (Icc 0 B) volume := hv.integrable_sq
  set E : ℝ := (1 / 2) * ((∫ x in Icc 0 B, (u x) ^ 2) + ∫ x in Icc 0 B, (v x) ^ 2)
  let F : ℝ → ℝ → ℝ := fun x μ ↦ (1 / 2) * v x * slabMildSol B 0 (fun s _ ↦ u s) x μ
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    refine ((hv_l1.norm.const_mul ((1 / 2) * ((∫ s in Icc 0 B, (u s) ^ 2) + 1))).smul_prod
      integrableOn_inv_sqrt_abs).mono' ?_ ?_
    · exact ((aestronglyMeasurable_const.mul (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).mul (aestronglyMeasurable_uncurry_slabMildSol
        aestronglyMeasurable_zero (aestronglyMeasurable_isotropic_src hu.aestronglyMeasurable)))
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (ae_iff.mpr (by simp) :
          ∀ᵐ μ : ℝ ∂volume, μ ≠ 0))] with p hp1 hp2
      dsimp [Function.uncurry, F]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hb := abs_slabMildSol_isotropic_le_inv_sqrt hp1 hp2 hu_sq
      calc
        1 / 2 * |v p.1| * |slabMildSol B 0 (fun s _ ↦ u s) p.1 p.2|
          ≤ 1 / 2 * |v p.1| * (((∫ s in Icc 0 B, u s ^ 2) + 1) * (1 / Real.sqrt |p.2|)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (1 / 2 * ((∫ s in Icc 0 B, u s ^ 2) + 1) * |v p.1|) * (1 / Real.sqrt |p.2|) := by ring
  have hswap : (∫ x in Icc 0 B, v x * slabIsotropicAvg B u x) =
      ∫ μ in Ioo (-1 : ℝ) 1, ∫ x in Icc 0 B, F x μ := by
    rw [show (∫ x in Icc 0 B, v x * slabIsotropicAvg B u x) =
        ∫ x in Icc 0 B, ∫ μ in Ioo (-1 : ℝ) 1, F x μ from
      setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
        rw [slabIsotropicAvg_def, slabAngleAvg_eq_setIntegral_Ioo]
        dsimp [F]; rw [show v x * (1 / 2 * ∫ μ in Ioo (-1 : ℝ) 1,
          slabMildSol B 0 (fun s _ ↦ u s) x μ) =
          ((1 / 2) * v x) * ∫ μ in Ioo (-1 : ℝ) 1, slabMildSol B 0 (fun s _ ↦ u s) x μ by ring,
          ← integral_const_mul]]
    exact integral_integral_swap hF_int
  have hG_ii : IntervalIntegrable (fun μ ↦ ∫ x in Icc 0 B, F x μ) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hF_int.integral_prod_right
  have hG_pos : IntegrableOn (fun ν ↦ ∫ x in Icc 0 B, F x ν) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (hG_ii.mono_set (uIcc_subset_uIcc_right (by norm_num)))
  have hG_neg : IntegrableOn (fun ν ↦ ∫ x in Icc 0 B, F x (-ν)) (Ioo 0 1) volume := by
    have hm : IntervalIntegrable (fun ν ↦ ∫ x in Icc 0 B, F x ν) volume (-1) 0 :=
      hG_ii.mono_set (uIcc_subset_uIcc_left (by norm_num))
    have hi : IntervalIntegrable (fun ν ↦ ∫ x in Icc 0 B, F x (-ν)) volume 0 1 := by
      simpa using (IntervalIntegrable.iff_comp_neg (by simp)).mp hm.symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi
  have hfold : (∫ μ in Ioo (-1 : ℝ) 1, ∫ x in Icc 0 B, F x μ) =
      ∫ ν in Ioo (0 : ℝ) 1, ((∫ x in Icc 0 B, F x ν) + ∫ x in Icc 0 B, F x (-ν)) := by
    have heq := slabAngleAvg_eq_neg_add_pos hG_ii
    rw [slabAngleAvg_eq_setIntegral_Ioo, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_add hG_neg hG_pos] at heq
    exact heq.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ add_comm _ _))
  have hfiber : ∀ ν ∈ Ioo (0 : ℝ) 1,
      ((∫ x in Icc 0 B, F x ν) + ∫ x in Icc 0 B, F x (-ν)) ≤ (1 - Real.exp (-B / ν)) * E := by
    intro ν hν; have hν_pos : 0 < ν := hν.1
    let K : ℝ → ℝ → ℝ := fun x s ↦
      (1 / (2 * ν)) * (Real.exp (-|x - s| / ν) + Real.exp (-(2 * B - x - s) / ν))
    have hK_cont : Continuous (Function.uncurry K) :=
      continuous_const.mul ((Real.continuous_exp.comp
        (((continuous_fst.sub continuous_snd).abs.neg).div_const ν)).add
        (Real.continuous_exp.comp
          ((((continuous_const.sub continuous_fst).sub continuous_snd).neg).div_const ν)))
    have hK_nonneg : ∀ x s, 0 ≤ K x s := fun x s ↦
      mul_nonneg (by positivity) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hK_le : ∀ x ∈ Icc 0 B, ∀ s ∈ Icc 0 B, K x s ≤ 1 / ν := fun x hx s hs ↦ by
      have he1 : Real.exp (-|x - s| / ν) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hν_pos.le)
      have he2 : Real.exp (-(2 * B - x - s) / ν) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2, hs.2]) hν_pos.le)
      exact (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity)).trans_eq (by ring)
    have hFn_int : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        IntegrableOn (fun x ↦ F x (sgn * ν)) (Icc 0 B) volume := fun sgn hsgn ↦ by
      have hsnz : sgn * ν ≠ 0 := by rcases hsgn with rfl | rfl <;> simp [hν_pos.ne']
      refine (hv_l1.norm.const_mul
        ((1 / 2) * (((∫ s in Icc 0 B, u s ^ 2) + 1) * (1 / Real.sqrt ν)))).mono'
        ((aestronglyMeasurable_const.mul hv.aestronglyMeasurable).mul
          ((continuousOn_slabMildSol_x_of_integrableOn hsnz hu_l1).aestronglyMeasurable
            measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have habs : |sgn * ν| = ν := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hν_pos]
      dsimp [F]; simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hb := abs_slabMildSol_isotropic_le_inv_sqrt hx hsnz hu_sq; rw [habs] at hb
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
    have hsum_eq : ((∫ x in Icc 0 B, F x ν) + ∫ x in Icc 0 B, F x (-ν)) =
        ∫ x in Icc 0 B, ∫ s in Icc 0 B, v x * K x s * u s := by
      have hi1 := hFn_int 1 (Or.inl rfl); simp only [one_mul] at hi1
      have hi2 := hFn_int (-1) (Or.inr rfl); simp only [neg_one_mul] at hi2
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [show F x ν + F x (-ν) = v x * ((1 / 2) * (slabMildSol B 0 (fun s _ ↦ u s) x ν +
          slabMildSol B 0 (fun s _ ↦ u s) x (-ν))) by dsimp [F]; ring,
        slabMildSol_isotropic_sym_sum hx hν_pos hu_l1, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
    have hprod_lhs : IntegrableOn (fun p : ℝ × ℝ ↦ v p.1 * K p.1 p.2 * u p.2)
        (Icc 0 B ×ˢ Icc 0 B) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      refine ((hv_l1.norm.const_mul (1 / ν)).smul_prod hu_l1.norm).mono'
        (((hv.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul hK_cont.aestronglyMeasurable).mul
          (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p hp1 hp2
      simp only [Real.norm_eq_abs, abs_mul, smul_eq_mul, abs_of_nonneg (hK_nonneg p.1 p.2)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK_le p.1 hp1 p.2 hp2) (abs_nonneg _))
        (abs_nonneg _)).trans_eq (by ring)
    have hsq_prod : ∀ {w : ℝ → ℝ}, IntegrableOn (fun x ↦ (w x) ^ 2) (Icc 0 B) volume →
        IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * (w p.1) ^ 2)
          (Icc 0 B ×ˢ Icc 0 B) (volume.prod volume) ∧
        ∫ x in Icc 0 B, (w x) ^ 2 * (∫ s in Icc 0 B, K x s) ≤
          (1 - Real.exp (-B / ν)) * ∫ x in Icc 0 B, (w x) ^ 2 := by
      intro w hw_sq
      have hp : IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * (w p.1) ^ 2)
          (Icc 0 B ×ˢ Icc 0 B) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        refine (hw_sq.smul_prod (integrableOn_const (hs := measure_Icc_lt_top.ne)
            (C := 1 / ν))).mono' (hK_cont.aestronglyMeasurable.mul
            (hw_sq.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)) ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p hp1 hp2
        simp only [Real.norm_eq_abs, abs_mul, smul_eq_mul, abs_of_nonneg (hK_nonneg p.1 p.2),
          abs_pow]
        exact (mul_le_mul_of_nonneg_right (hK_le p.1 hp1 p.2 hp2) (sq_nonneg _)).trans_eq
          (by rw [sq_abs]; ring)
      refine ⟨hp, ?_⟩
      rw [← integral_const_mul]
      have hp' : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 * (w p.1) ^ 2)
          ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc 0 B))) := by
        rwa [IntegrableOn, ← Measure.prod_restrict] at hp
      have hint_w : IntegrableOn (fun x ↦ (w x) ^ 2 * ∫ s in Icc 0 B, K x s) (Icc 0 B) volume :=
        (show IntegrableOn (fun x ↦ ∫ s in Icc 0 B, K x s * (w x) ^ 2) (Icc 0 B) volume from
          hp'.integral_prod_left).congr_fun (fun x _ ↦ by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring) measurableSet_Icc
      exact setIntegral_mono_on hint_w (hw_sq.const_mul _) measurableSet_Icc fun x hx ↦ by
        nlinarith [integral_isotropic_kernel_le hx hν_pos, sq_nonneg (w x)]
    have hpu := hsq_prod hu_sq; have hpv := hsq_prod hv_sq
    have hpu_swap : IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * (u p.2) ^ 2)
        (Icc 0 B ×ˢ Icc 0 B) (volume.prod volume) := by
      have hp' : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 * (u p.1) ^ 2)
          ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc 0 B))) := by
        have hp0 := hpu.1; rwa [IntegrableOn, ← Measure.prod_restrict] at hp0
      have hs : IntegrableOn (fun p : ℝ × ℝ ↦ K p.2 p.1 * (u p.2) ^ 2)
          (Icc 0 B ×ˢ Icc 0 B) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]; exact hp'.swap
      exact hs.congr_fun (fun p _ ↦ by
        dsimp [K]; rw [abs_sub_comm p.2 p.1, show 2 * B - p.2 - p.1 = 2 * B - p.1 - p.2 by ring])
        (measurableSet_Icc.prod measurableSet_Icc)
    rw [hsum_eq, ← setIntegral_prod _ hprod_lhs]
    have hle_prod : ∫ p in Icc 0 B ×ˢ Icc 0 B, v p.1 * K p.1 p.2 * u p.2 ∂(volume.prod volume) ≤
        ∫ p in Icc 0 B ×ˢ Icc 0 B,
          (1 / 2) * (K p.1 p.2 * (u p.2) ^ 2 + K p.1 p.2 * (v p.1) ^ 2) ∂(volume.prod volume) :=
      setIntegral_mono_on hprod_lhs ((hpu_swap.add hpv.1).const_mul (1 / 2))
        (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ by
          nlinarith [sq_nonneg (u p.2 - v p.1), hK_nonneg p.1 p.2]
    have hrhs_eq : (∫ p in Icc 0 B ×ˢ Icc 0 B,
          (1 / 2) * (K p.1 p.2 * (u p.2) ^ 2 + K p.1 p.2 * (v p.1) ^ 2) ∂(volume.prod volume)) =
        (1 / 2) * ((∫ s in Icc 0 B, (u s) ^ 2 * ∫ x in Icc 0 B, K s x) +
          ∫ x in Icc 0 B, (v x) ^ 2 * ∫ s in Icc 0 B, K x s) := by
      rw [integral_const_mul, integral_add hpu_swap hpv.1, setIntegral_prod _ hpv.1]
      congr 1; congr 1
      · have hpu' := hpu_swap; rw [IntegrableOn, ← Measure.prod_restrict] at hpu'
        rw [← Measure.prod_restrict, integral_prod_symm _ hpu']
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
          dsimp [K]; rw [abs_sub_comm x s, show 2 * B - x - s = 2 * B - s - x by ring]; ring
      · exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
    have hcomb_le : (1 / 2) * ((∫ s in Icc 0 B, (u s) ^ 2 * ∫ x in Icc 0 B, K s x) +
        ∫ x in Icc 0 B, (v x) ^ 2 * ∫ s in Icc 0 B, K x s) ≤ (1 - Real.exp (-B / ν)) * E := by
      dsimp [E]; linarith [hpu.2, hpv.2]
    exact hle_prod.trans (hrhs_eq.le.trans hcomb_le)
  rw [hswap, hfold, slabTransferNorm_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
  exact setIntegral_mono_on (hG_pos.add hG_neg)
    (((integrableOn_const (hs := measure_Ioo_lt_top.ne)).sub
      (integrableOn_exp_neg_div hB)).mul_const E)
    measurableSet_Ioo hfiber

/-- Strict $L^2([0, B])$ contraction bound for `slabIsotropicAvg` with exact squared transfer norm
`(slabTransferNorm B) ^ 2`. -/
theorem integral_sq_slabIsotropicAvg_le {B : ℝ} {u : ℝ → ℝ} (hB : 0 ≤ B)
    (hu : MemLp u 2 (volume.restrict (Icc 0 B))) :
    ∫ x in Icc 0 B, (slabIsotropicAvg B u x) ^ 2 ≤
      (slabTransferNorm B) ^ 2 * ∫ x in Icc 0 B, (u x) ^ 2 := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · simp
  · let w : ℝ → ℝ := slabIsotropicAvg B u
    have hw_l2 : MemLp w 2 (volume.restrict (Icc 0 B)) := memLp_slabIsotropicAvg hu
    set c : ℝ := slabTransferNorm B
    have hc_pos : 0 < c := slabTransferNorm_pos hB_pos
    have hbil := integral_mul_slabIsotropicAvg_le hB_pos.le hu (hw_l2.const_mul (1 / c))
    change ∫ x in Icc 0 B, ((1 / c) * w x) * w x ≤
      c * ((1 / 2) * ((∫ x in Icc 0 B, (u x) ^ 2) + ∫ x in Icc 0 B, ((1 / c) * w x) ^ 2)) at hbil
    have hlhs : (∫ x in Icc 0 B, ((1 / c) * w x) * w x) = (1 / c) * ∫ x in Icc 0 B, (w x) ^ 2 := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
    have hrhs : (∫ x in Icc 0 B, ((1 / c) * w x) ^ 2) =
        (1 / c ^ 2) * ∫ x in Icc 0 B, (w x) ^ 2 := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
    rw [hlhs, hrhs] at hbil
    have hmul := mul_le_mul_of_nonneg_left hbil (by positivity : 0 ≤ 2 * c)
    have hs1 : (2 * c) * ((1 / c) * ∫ x in Icc 0 B, (w x) ^ 2) =
        2 * ∫ x in Icc 0 B, (w x) ^ 2 := by field_simp [hc_pos.ne']
    have hs2 : (2 * c) * (c * ((1 / 2) * ((∫ x in Icc 0 B, (u x) ^ 2) +
        (1 / c ^ 2) * ∫ x in Icc 0 B, (w x) ^ 2))) =
        c ^ 2 * (∫ x in Icc 0 B, (u x) ^ 2) + ∫ x in Icc 0 B, (w x) ^ 2 := by
      field_simp [hc_pos.ne']
    linarith

/-- Coercive fixed-point step contraction: if $u, v \in L^2([0, B])$ satisfy
$\int_0^B v(x)^2\,dx \le \int_0^B v(x)\,(\mathcal{K}_B u)(x)\,dx$, then
$\int_0^B v(x)^2\,dx \le \kappa(B) \int_0^B u(x)^2\,dx$. -/
theorem integral_sq_le_slabContractionConst_mul {B : ℝ} {u v : ℝ → ℝ} (hB : 0 ≤ B)
    (hu : MemLp u 2 (volume.restrict (Icc 0 B)))
    (hv : MemLp v 2 (volume.restrict (Icc 0 B)))
    (hcoerc : ∫ x in Icc 0 B, (v x) ^ 2 ≤ ∫ x in Icc 0 B, v x * slabIsotropicAvg B u x) :
    ∫ x in Icc 0 B, (v x) ^ 2 ≤ slabContractionConst B * ∫ x in Icc 0 B, (u x) ^ 2 := by
  have hbil := integral_mul_slabIsotropicAvg_le hB hu hv
  set c : ℝ := slabTransferNorm B
  have hden : 0 < 2 - c := by linarith [slabTransferNorm_lt_one hB]
  have hlin : (2 - c) * ∫ x in Icc 0 B, (v x) ^ 2 ≤ c * ∫ x in Icc 0 B, (u x) ^ 2 := by linarith
  rw [slabContractionConst_eq_div hB, div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm]
  exact hlin

end IsotropicContraction

/-! ### 3. Incoming flux-$L^2$ trace smoothing, weighted energy identity, and witnesses -/

section FluxTraceAndWeightedEnergy

private theorem integrableOn_abs_mul_sq_Ioo {ψ_b : ℝ → ℝ}
    (hψ_flux : IntegrableOn (fun μ ↦ μ * (ψ_b μ) ^ 2) (Ioc 0 1) volume) :
    IntegrableOn (fun μ ↦ |μ| * (ψ_b |μ|) ^ 2) (Ioo (-1) 1) volume ∧
      (∫ μ in Ioo (-1 : ℝ) 1, |μ| * (ψ_b |μ|) ^ 2) =
        2 * ∫ μ in Ioc (0 : ℝ) 1, μ * (ψ_b μ) ^ 2 := by
  have hi_pos : IntervalIntegrable (fun μ ↦ |μ| * (ψ_b |μ|) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hψ_flux.congr_fun (fun μ hμ ↦ by rw [abs_of_pos hμ.1]) measurableSet_Ioc)
  have hi_neg : IntervalIntegrable (fun μ ↦ |μ| * (ψ_b |μ|) ^ 2) volume (-1) 0 := by
    simpa [abs_neg] using (IntervalIntegrable.iff_comp_neg (by simp)).mp hi_pos.symm
  have hi_all : IntervalIntegrable (fun μ ↦ |μ| * (ψ_b |μ|) ^ 2) volume (-1) 1 :=
    hi_neg.trans hi_pos
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi_all, ?_⟩
  rw [← slabAngleAvg_eq_setIntegral_Ioo, slabAngleAvg_eq_neg_add_pos hi_all]
  have heq : (∫ μ in (0 : ℝ)..1, |μ| * (ψ_b |μ|) ^ 2) =
      ∫ μ in Ioc (0 : ℝ) 1, μ * (ψ_b μ) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun μ hμ ↦ by rw [abs_of_pos hμ.1]
  simpa [abs_neg, two_mul] using congrArg₂ (· + ·) heq heq

private theorem exp_two_reflected_le {B x ν : ℝ} (hB : 0 < B) (hν : 0 < ν) (hx : x ≤ B) :
    Real.exp (2 * ((2 * B - x) / (-ν))) ≤ ν / (2 * B) := by
  have h1 : 2 * ((2 * B - x) / (-ν)) ≤ -(2 * B / ν) := by
    rw [show 2 * ((2 * B - x) / (-ν)) = -(2 * (2 * B - x) / ν) by ring]
    exact neg_le_neg ((div_le_div_iff_of_pos_right hν).mpr (by linarith))
  have h2 : (2 * B / ν) * Real.exp (-(2 * B / ν)) ≤ 1 := by
    have hexp := Real.add_one_le_exp (2 * B / ν)
    have hmul := mul_le_mul_of_nonneg_right
      ((by linarith : 2 * B / ν ≤ 2 * B / ν + 1).trans hexp) (Real.exp_pos (-(2 * B / ν))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have h3 : Real.exp (-(2 * B / ν)) ≤ ν / (2 * B) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      Real.exp (-(2 * B / ν)) * (2 * B)
        = ν * ((2 * B / ν) * Real.exp (-(2 * B / ν))) := by field_simp [hν.ne']
      _ ≤ ν * 1 := mul_le_mul_of_nonneg_left h2 hν.le
      _ = ν := mul_one ν
  exact (Real.exp_le_exp.mpr h1).trans h3

private theorem integrable_sq_slabMildSol_zero {B : ℝ} {ψ_b : ℝ → ℝ} (hB : 0 < B)
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_flux : IntegrableOn (fun μ ↦ μ * (ψ_b μ) ^ 2) (Ioc 0 1) volume) :
    Integrable (fun p : ℝ × ℝ ↦ (slabMildSol B ψ_b (fun _ _ ↦ 0) p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) ∧
    (∫ p, (slabMildSol B ψ_b (fun _ _ ↦ 0) p.1 p.2) ^ 2
        ∂((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))) ≤
      ∫ μ in Ioc (0 : ℝ) 1, μ * (ψ_b μ) ^ 2 := by
  let ψ₀ : ℝ → ℝ → ℝ := slabMildSol B ψ_b (fun _ _ ↦ 0)
  have hmeas_sq : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (ψ₀ p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    (aestronglyMeasurable_uncurry_slabMildSol hψ_meas aestronglyMeasurable_zero).pow 2
  have hfiber : ∀ μ ∈ Ioo (-1 : ℝ) 1, μ ≠ 0 →
      IntegrableOn (fun x ↦ (ψ₀ x μ) ^ 2) (Icc 0 B) volume ∧
        (∫ x in Icc 0 B, (ψ₀ x μ) ^ 2) ≤ (1 / 2) * (|μ| * (ψ_b |μ|) ^ 2) := by
    intro μ hμ hμ0
    have hcont : ContinuousOn (fun x ↦ (ψ₀ x μ) ^ 2) (Icc 0 B) :=
      (continuousOn_slabMildSol_x_of_integrableOn hμ0 integrableOn_zero).pow 2
    refine ⟨hcont.integrableOn_Icc, ?_⟩
    rcases lt_or_gt_of_ne hμ0 with hneg | hpos
    · have hν : 0 < -μ := neg_pos.mpr hneg
      have hle_pt : ∀ x ∈ Icc 0 B, (ψ₀ x μ) ^ 2 ≤ (1 / (2 * B)) * (|μ| * (ψ_b |μ|) ^ 2) := by
        intro x hx
        dsimp [ψ₀]
        rw [slabMildSol_of_neg hneg, abs_of_neg hneg]
        simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero]
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
        calc
          (ψ_b (-μ)) ^ 2 * Real.exp (2 * ((2 * B - x) / μ))
            ≤ (ψ_b (-μ)) ^ 2 * ((-μ) / (2 * B)) :=
              mul_le_mul_of_nonneg_left (by simpa using exp_two_reflected_le hB hν hx.2)
                (sq_nonneg _)
          _ = (1 / (2 * B)) * (-μ * (ψ_b (-μ)) ^ 2) := by ring
      calc
        (∫ x in Icc 0 B, (ψ₀ x μ) ^ 2)
          ≤ ∫ _ in Icc 0 B, (1 / (2 * B)) * (|μ| * (ψ_b |μ|) ^ 2) :=
            setIntegral_mono_on hcont.integrableOn_Icc
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hle_pt
        _ = (1 / 2) * (|μ| * (ψ_b |μ|) ^ 2) := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le hB.le, sub_zero, smul_eq_mul]
            field_simp [hB.ne']
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB.le]
      have heq : (∫ x in (0 : ℝ)..B, (ψ₀ x μ) ^ 2) =
          (ψ_b μ) ^ 2 * ∫ x in (0 : ℝ)..B, Real.exp (-2 * x / μ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [ψ₀]; rw [slabMildSol_of_pos hpos]
        simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero]
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
      have hexp_le : (∫ x in (0 : ℝ)..B, Real.exp (-2 * x / μ)) ≤ μ / 2 := by
        have hrew : (∫ x in (0 : ℝ)..B, Real.exp (-2 * x / μ)) =
            (2 * μ) * ∫ x in (0 : ℝ)..B, (1 / (2 * μ)) * Real.exp (-2 * (0 + 1 * x) / μ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [zero_add, one_mul]; field_simp [hpos.ne']
        have hb := integral_exp_two_div_le (a := 0) (b := B) (c := 0) (sgn := 1) hB.le hpos
          (Or.inl rfl) (fun s hs ↦ by linarith [hs.1])
        rw [hrew]
        nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * μ)]
      rw [heq, abs_of_pos hpos]
      nlinarith [mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (ψ_b μ))]
  have hae0 : ∀ᵐ μ : ℝ ∂(volume.restrict (Ioo (-1 : ℝ) 1)), μ ∈ Ioo (-1 : ℝ) 1 ∧ μ ≠ 0 :=
    (ae_restrict_mem measurableSet_Ioo).and
      (ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ μ : ℝ ∂volume, μ ≠ 0))
  have hflux_Ioo := integrableOn_abs_mul_sq_Ioo hψ_flux
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ (ψ₀ p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    rw [integrable_prod_iff' hmeas_sq]
    refine ⟨hae0.mono fun μ hμ ↦ (hfiber μ hμ.1 hμ.2).1, ?_⟩
    refine (hflux_Ioo.1.const_mul (1 / 2)).mono' hmeas_sq.prod_swap.norm.integral_prod_right' ?_
    filter_upwards [hae0] with μ hμ
    have hnn : 0 ≤ ∫ x in Icc 0 B, ‖(ψ₀ x μ) ^ 2‖ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simpa [Real.norm_eq_abs, sq_abs] using (hfiber μ hμ.1 hμ.2).2
  refine ⟨hint_prod, ?_⟩
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  have hle_int : (∫ μ in Ioo (-1 : ℝ) 1, ∫ x in Icc 0 B, (ψ₀ x μ) ^ 2) ≤
      ∫ μ in Ioo (-1 : ℝ) 1, (1 / 2) * (|μ| * (ψ_b |μ|) ^ 2) :=
    integral_mono_ae hint_prod.integral_prod_right (hflux_Ioo.1.const_mul (1 / 2))
      (hae0.mono fun μ hμ ↦ (hfiber μ hμ.1 hμ.2).2)
  exact hle_int.trans_eq (by rw [integral_const_mul, hflux_Ioo.2]; ring)

/-- Incoming flux-$L^2$ to spatial-$L^2$ trace smoothing: if $B > 0$ and incoming data $\psi_b$ is
measurable on $(0, 1]$ with $\int_0^1 \mu\,\psi_b(\mu)^2\,d\mu < \infty$, then
$x \mapsto \langle \Psi_B[\psi_b, 0](x, \cdot) \rangle$ belongs to $L^2([0, B])$. -/
theorem memLp_slabAngleAvg_slabMildSol_zero {B : ℝ} {ψ_b : ℝ → ℝ} (hB : 0 < B)
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_flux : IntegrableOn (fun μ ↦ μ * (ψ_b μ) ^ 2) (Ioc 0 1) volume) :
    MemLp (fun x ↦ slabAngleAvg (slabMildSol B ψ_b (fun _ _ ↦ 0) x)) 2
      (volume.restrict (Icc 0 B)) := by
  have : Fact (volume (Icc 0 B) < ⊤) := ⟨measure_Icc_lt_top⟩
  have : Fact (volume (Ioo (-1 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
  let ψ₀ : ℝ → ℝ → ℝ := slabMildSol B ψ_b (fun _ _ ↦ 0)
  have hsq := integrable_sq_slabMildSol_zero hB hψ_meas hψ_flux
  have hψ₀_l2 : MemLp (fun p : ℝ × ℝ ↦ ψ₀ p.1 p.2) 2
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_uncurry_slabMildSol hψ_meas aestronglyMeasurable_zero)).mpr hsq.1
  have hψ₀_l1 : Integrable (fun p : ℝ × ℝ ↦ ψ₀ p.1 p.2)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    hψ₀_l2.integrable one_le_two
  have havg_meas : AEStronglyMeasurable (fun x ↦ slabAngleAvg (ψ₀ x))
      (volume.restrict (Icc 0 B)) :=
    hψ₀_l1.aestronglyMeasurable.integral_prod_right'.congr
      (Filter.Eventually.of_forall fun x ↦ (slabAngleAvg_eq_setIntegral_Ioo (ψ₀ x)).symm)
  refine (memLp_two_iff_integrable_sq havg_meas).mpr ?_
  refine (hsq.1.integral_prod_left.const_mul 2).mono' (havg_meas.pow 2) ?_
  filter_upwards [hψ₀_l1.prod_right_ae, hsq.1.prod_right_ae] with x hx1 hx2
  have hi1 : IntervalIntegrable (ψ₀ x) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hx1
  have hi2 : IntervalIntegrable (fun μ ↦ (ψ₀ x μ) ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hx2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← slabAngleAvg_eq_setIntegral_Ioo]
  exact sq_slabAngleAvg_le hi1 hi2

/-- Quantitative $L^2([0, B])$ bound for the angular average of the source-free mild solution:
$\int_0^B \langle \Psi_B[\psi_b, 0](x, \cdot) \rangle^2\,dx \le
2 \int_0^1 \mu\,\psi_b(\mu)^2\,d\mu$. -/
theorem integral_sq_slabAngleAvg_slabMildSol_zero_le {B : ℝ} {ψ_b : ℝ → ℝ} (hB : 0 < B)
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_flux : IntegrableOn (fun μ ↦ μ * (ψ_b μ) ^ 2) (Ioc 0 1) volume) :
    ∫ x in Icc 0 B, (slabAngleAvg (slabMildSol B ψ_b (fun _ _ ↦ 0) x)) ^ 2 ≤
      2 * ∫ μ in Ioc (0 : ℝ) 1, μ * (ψ_b μ) ^ 2 := by
  have : Fact (volume (Icc 0 B) < ⊤) := ⟨measure_Icc_lt_top⟩
  have : Fact (volume (Ioo (-1 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
  let ψ₀ : ℝ → ℝ → ℝ := slabMildSol B ψ_b (fun _ _ ↦ 0)
  have hsq := integrable_sq_slabMildSol_zero hB hψ_meas hψ_flux
  have hψ₀_l1 : Integrable (fun p : ℝ × ℝ ↦ ψ₀ p.1 p.2)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    ((memLp_two_iff_integrable_sq
      (aestronglyMeasurable_uncurry_slabMildSol hψ_meas aestronglyMeasurable_zero)).mpr
        hsq.1).integrable one_le_two
  have havg_sq : IntegrableOn (fun x ↦ (slabAngleAvg (ψ₀ x)) ^ 2) (Icc 0 B) volume :=
    (memLp_slabAngleAvg_slabMildSol_zero hB hψ_meas hψ_flux).integrable_sq
  have hle1 : (∫ x in Icc 0 B, (slabAngleAvg (ψ₀ x)) ^ 2) ≤
      ∫ x in Icc 0 B, 2 * ∫ μ in Ioo (-1 : ℝ) 1, (ψ₀ x μ) ^ 2 := by
    refine integral_mono_ae havg_sq (hsq.1.integral_prod_left.const_mul 2) ?_
    filter_upwards [hψ₀_l1.prod_right_ae, hsq.1.prod_right_ae] with x hx1 hx2
    rw [← slabAngleAvg_eq_setIntegral_Ioo]
    exact sq_slabAngleAvg_le
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hx1)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hx2)
  have heq : (∫ x in Icc 0 B, 2 * ∫ μ in Ioo (-1 : ℝ) 1, (ψ₀ x μ) ^ 2) =
      2 * ∫ p, (ψ₀ p.1 p.2) ^ 2
        ∂((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    rw [integral_const_mul, MeasureTheory.integral_prod _ hsq.1]
  exact hle1.trans (heq.le.trans (mul_le_mul_of_nonneg_left hsq.2 zero_le_two))

private theorem integrableOn_mul_sq_slabMildSol_trace {B x₀ : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hx₀ : x₀ ∈ Icc 0 B)
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_flux : IntegrableOn (fun μ ↦ μ * (ψ_b μ) ^ 2) (Ioc 0 1) volume)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc (-1) 1)) :
    IntegrableOn (fun μ ↦ μ * (slabMildSol B ψ_b h x₀ μ) ^ 2) (Ioo (-1) 1) volume := by
  have : Fact (volume (Ioo (-1 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  have hh_meas : AEStronglyMeasurable (Function.uncurry h)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc (-1) 1))) := by
    rw [Measure.prod_restrict]
    exact hh.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have hflux_Ioo := (integrableOn_abs_mul_sq_Ioo hψ_flux).1
  refine ((hflux_Ioo.const_mul 2).add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 2 * M₂ ^ 2))).mono'
    (measurable_id.aestronglyMeasurable.mul
      ((aestronglyMeasurable_slabMildSol hx₀ hψ_meas hh_meas).pow 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ μ : ℝ ∂volume, μ ≠ 0)] with μ hμ hμ0
  have hψh_le : |slabMildSol B 0 h x₀ μ| ≤ |M₂| :=
    abs_slabMildSol_le hx₀ hμ (abs_nonneg M₂) (fun _ _ ↦ by simp [abs_nonneg])
      ((hh.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
        fun s hs ↦ ⟨hs, ⟨hμ.1.le, hμ.2.le⟩⟩).intervalIntegrable_of_Icc (hx₀.1.trans hx₀.2))
      ((hh.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
        fun s hs ↦ ⟨hs, ⟨by linarith [hμ.2], by linarith [hμ.1]⟩⟩).intervalIntegrable_of_Icc
        (hx₀.1.trans hx₀.2))
      fun s hs ↦ ⟨(hM₂ (s, μ) ⟨hs, ⟨hμ.1.le, hμ.2.le⟩⟩).trans (le_abs_self M₂),
        (hM₂ (s, -μ) ⟨hs, ⟨by linarith [hμ.2], by linarith [hμ.1]⟩⟩).trans (le_abs_self M₂)⟩
  have hψ₀_le : |μ| * (slabMildSol B ψ_b (fun _ _ ↦ 0) x₀ μ) ^ 2 ≤ |μ| * (ψ_b |μ|) ^ 2 := by
    rcases lt_or_gt_of_ne hμ0 with hneg | hpos
    · rw [slabMildSol_of_neg hneg]
      simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero, mul_pow]
      have he : Real.exp ((2 * B - x₀) / μ) ^ 2 ≤ 1 := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (div_nonpos_of_nonneg_of_nonpos (by linarith [hx₀.1, hx₀.2]) hneg.le))
      rw [abs_of_neg hneg]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) he) (by linarith)
    · rw [slabMildSol_of_pos hpos]
      simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero, mul_pow]
      have he : Real.exp (-x₀ / μ) ^ 2 ≤ 1 := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hx₀.1]) hpos.le))
      rw [abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) he) hpos.le
  have hμ1 : |μ| ≤ 1 := abs_le.mpr ⟨hμ.1.le, hμ.2.le⟩
  have hsq_sum : (slabMildSol B ψ_b h x₀ μ) ^ 2 ≤
      2 * (slabMildSol B ψ_b (fun _ _ ↦ 0) x₀ μ) ^ 2 + 2 * M₂ ^ 2 := by
    rw [slabMildSol_eq_add]
    have h2 : (slabMildSol B 0 h x₀ μ) ^ 2 ≤ M₂ ^ 2 := by
      simpa using sq_le_sq.mpr hψh_le
    nlinarith [sq_nonneg (slabMildSol B ψ_b (fun _ _ ↦ 0) x₀ μ - slabMildSol B 0 h x₀ μ)]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
  dsimp only [Pi.add_apply]
  nlinarith [abs_nonneg μ]

/-- Exponentially weighted characteristic energy identity on `[0, B] × [-1, 1]` for arbitrary
spatial weight parameter $\alpha \in \mathbb{R}$, measurable incoming boundary data $\psi_b$ with
finite incoming flux energy $\int_0^1 \mu\,\psi_b(\mu)^2\,d\mu < \infty$, and continuous source
$h$: the specular boundary flux at $x = B$ cancels identically. -/
theorem slabMildSol_weighted_energy_eq {B : ℝ} (α : ℝ) {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hB : 0 < B) (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_flux : IntegrableOn (fun μ ↦ μ * (ψ_b μ) ^ 2) (Ioc 0 1) volume)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc (-1) 1)) :
    (∫ x in (0 : ℝ)..B, Real.exp (2 * α * x) *
        slabAngleAvg (fun μ ↦ (1 - α * μ) * (slabMildSol B ψ_b h x μ) ^ 2)) +
      (1 / 2) * (∫ μ in (0 : ℝ)..1, μ * (slabMildSol B ψ_b h 0 (-μ)) ^ 2) =
      (1 / 2) * (∫ μ in (0 : ℝ)..1, μ * (ψ_b μ) ^ 2) +
        ∫ x in (0 : ℝ)..B, Real.exp (2 * α * x) *
          slabAngleAvg (fun μ ↦ h x μ * slabMildSol B ψ_b h x μ) := by
  have : Fact (volume (Icc 0 B) < ⊤) := ⟨measure_Icc_lt_top⟩
  have : Fact (volume (Ioo (-1 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
  let ψ : ℝ → ℝ → ℝ := slabMildSol B ψ_b h
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  have hh_meas : AEStronglyMeasurable (Function.uncurry h)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc (-1) 1))) := by
    rw [Measure.prod_restrict]
    exact hh.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have hψ_joint := aestronglyMeasurable_uncurry_slabMildSol hψ_meas hh_meas
  have hψ₀_l2 : MemLp (fun p : ℝ × ℝ ↦ slabMildSol B ψ_b (fun _ _ ↦ 0) p.1 p.2) 2
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_uncurry_slabMildSol hψ_meas aestronglyMeasurable_zero)).mpr
      (integrable_sq_slabMildSol_zero hB hψ_meas hψ_flux).1
  have hψh_l2 : MemLp (fun p : ℝ × ℝ ↦ slabMildSol B 0 h p.1 p.2) 2
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    have hm := aestronglyMeasurable_uncurry_slabMildSol aestronglyMeasurable_zero hh_meas
    refine (memLp_two_iff_integrable_sq hm).mpr (integrable_of_bdd (M₂ ^ 2) (hm.pow 2) ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hp1 hp2
    have hb : |slabMildSol B 0 h p.1 p.2| ≤ |M₂| :=
      abs_slabMildSol_le hp1 hp2 (abs_nonneg M₂) (fun _ _ ↦ by simp [abs_nonneg])
        ((hh.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
          fun s hs ↦ ⟨hs, ⟨hp2.1.le, hp2.2.le⟩⟩).intervalIntegrable_of_Icc hB.le)
        ((hh.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
          fun s hs ↦ ⟨hs, ⟨by linarith [hp2.2], by linarith [hp2.1]⟩⟩).intervalIntegrable_of_Icc
          hB.le)
        fun s hs ↦ ⟨(hM₂ (s, p.2) ⟨hs, ⟨hp2.1.le, hp2.2.le⟩⟩).trans (le_abs_self M₂),
          (hM₂ (s, -p.2) ⟨hs, ⟨by linarith [hp2.2], by linarith [hp2.1]⟩⟩).trans (le_abs_self M₂)⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa using sq_le_sq.mpr hb
  have hψ_l2 : MemLp (fun p : ℝ × ℝ ↦ ψ p.1 p.2) 2
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    rw [show (fun p : ℝ × ℝ ↦ ψ p.1 p.2) =
      (fun p ↦ slabMildSol B ψ_b (fun _ _ ↦ 0) p.1 p.2) + fun p ↦ slabMildSol B 0 h p.1 p.2 by
        ext p; exact slabMildSol_eq_add B ψ_b h p.1 p.2]
    exact hψ₀_l2.add hψh_l2
  have hψ_sq_int : Integrable (fun p : ℝ × ℝ ↦ (ψ p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := hψ_l2.integrable_sq
  have hψ_l1_int : Integrable (fun p : ℝ × ℝ ↦ ψ p.1 p.2)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    hψ_l2.integrable one_le_two
  have hfiber_ode : ∀ μ ∈ Ioo (-1 : ℝ) 1, μ ≠ 0 →
      (∫ x in Icc 0 B, Real.exp (2 * α * x) * ((1 - α * μ) * (ψ x μ) ^ 2)) +
        ((1 / 2) * μ * Real.exp (2 * α * B) * (ψ B μ) ^ 2 - (1 / 2) * μ * (ψ 0 μ) ^ 2) =
        ∫ x in Icc 0 B, Real.exp (2 * α * x) * (h x μ * ψ x μ) := by
    intro μ hμ hμ0
    have hh_μ : ContinuousOn (fun s ↦ h s μ) (Icc 0 B) :=
      hh.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
        fun s hs ↦ ⟨hs, ⟨hμ.1.le, hμ.2.le⟩⟩
    have hψ_cont : ContinuousOn (fun x ↦ ψ x μ) (Icc 0 B) :=
      (contDiffOn_slabMildSol hB hμ0 hh_μ).continuousOn
    have hexp_c : ContinuousOn (fun x ↦ Real.exp (2 * α * x)) (Icc 0 B) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    let W : ℝ → ℝ := fun x ↦ (1 / 2) * μ * Real.exp (2 * α * x) * (ψ x μ) ^ 2
    let dW : ℝ → ℝ := fun x ↦
      Real.exp (2 * α * x) * (h x μ * ψ x μ) - Real.exp (2 * α * x) * ((1 - α * μ) * (ψ x μ) ^ 2)
    have hW_deriv : ∀ x ∈ Ioo 0 B, HasDerivAt W (dW x) x := fun x hx ↦ by
      have hd_ψ := hasDerivAt_slabMildSol (ψ_b := ψ_b) hB hμ0 hh_μ hx
      have hd_exp : HasDerivAt (fun y ↦ Real.exp (2 * α * y))
          (2 * α * Real.exp (2 * α * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 * α)).exp
      have hd_sq : HasDerivAt (fun y ↦ (ψ y μ) ^ 2)
          (2 * ψ x μ * ((-1 / μ) * ψ x μ + (1 / μ) * h x μ)) x :=
        (hd_ψ.pow 2).congr_deriv (by simp [pow_one]; ring)
      exact ((hd_exp.const_mul ((1 / 2) * μ)).mul hd_sq).congr_deriv
        (by dsimp [dW, ψ]; field_simp [hμ0]; ring)
    have hint1 : IntervalIntegrable (fun x ↦ Real.exp (2 * α * x) * (h x μ * ψ x μ)) volume 0 B :=
      (hexp_c.mul (hh_μ.mul hψ_cont)).intervalIntegrable_of_Icc hB.le
    have hint2 : IntervalIntegrable
        (fun x ↦ Real.exp (2 * α * x) * ((1 - α * μ) * (ψ x μ) ^ 2)) volume 0 B :=
      (hexp_c.mul (continuousOn_const.mul (hψ_cont.pow 2))).intervalIntegrable_of_Icc hB.le
    have hW_cont : ContinuousOn W (Icc 0 B) :=
      (continuousOn_const.mul hexp_c).mul (hψ_cont.pow 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB.le
      hW_cont hW_deriv (hint1.sub hint2)
    dsimp only [dW] at hftc
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_of_le hB.le,
      intervalIntegral.integral_of_le hB.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc] at hftc
    dsimp [W] at hftc; rw [mul_zero, Real.exp_zero, mul_one] at hftc; linarith
  obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn :
      ContinuousOn (fun x ↦ Real.exp (2 * α * x)) (Icc 0 B))
  have hswap_int : ∀ (F : ℝ → ℝ → ℝ),
      Integrable (Function.uncurry F)
        ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) →
      IntegrableOn (fun μ ↦ ∫ x in Icc 0 B, Real.exp (2 * α * x) * F x μ)
        (Ioo (-1 : ℝ) 1) volume ∧
        (∫ x in (0 : ℝ)..B, Real.exp (2 * α * x) * slabAngleAvg (fun μ ↦ F x μ)) =
          ∫ μ in Ioo (-1 : ℝ) 1, ∫ x in Icc 0 B, Real.exp (2 * α * x) * F x μ := by
    intro F hFi
    have hEF : Integrable (fun p : ℝ × ℝ ↦ Real.exp (2 * α * p.1) * F p.1 p.2)
        ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
      refine (hFi.norm.const_mul (|Me|)).mono'
        (((Real.measurable_exp.comp ((measurable_const (a := 2 * α)).mul
          measurable_fst)).aestronglyMeasurable).mul hFi.aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
        with p hp1
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have he := hMe p.1 hp1; rw [Real.norm_eq_abs] at he
      exact mul_le_mul_of_nonneg_right (he.trans (le_abs_self Me)) (abs_nonneg _)
    refine ⟨hEF.integral_prod_right, ?_⟩
    rw [intervalIntegral.integral_of_le hB.le, ← integral_Icc_eq_integral_Ioc,
      show (∫ x in Icc 0 B, Real.exp (2 * α * x) * slabAngleAvg (fun μ ↦ F x μ)) =
        ∫ x in Icc 0 B, ∫ μ in Ioo (-1 : ℝ) 1, Real.exp (2 * α * x) * F x μ from
        setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
          rw [slabAngleAvg_eq_setIntegral_Ioo, ← integral_const_mul],
      integral_integral_swap hEF]
  have hF1 := hswap_int (fun x μ ↦ (1 - α * μ) * (ψ x μ) ^ 2) (by
    refine (hψ_sq_int.const_mul (1 + |α|)).mono'
      ((((measurable_const (a := (1 : ℝ))).sub ((measurable_const (a := α)).mul
        measurable_snd)).aestronglyMeasurable).mul (hψ_joint.pow 2)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp2
    dsimp [Function.uncurry]
    rw [abs_mul, abs_pow, sq_abs]
    have hμ1 : |p.2| ≤ 1 := abs_le.mpr ⟨hp2.1.le, hp2.2.le⟩
    have h1 : |1 - α * p.2| ≤ 1 + |α| :=
      (abs_sub _ _).trans (by simp [abs_mul]; nlinarith [abs_nonneg α])
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  have hF2 := hswap_int (fun x μ ↦ h x μ * ψ x μ) (by
    refine (hψ_l1_int.norm.const_mul (|M₂|)).mono'
      ((hh_meas.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))).mul hψ_joint) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hp1 hp2
    dsimp [Function.uncurry]
    rw [abs_mul]
    have hm := hM₂ (p.1, p.2) ⟨hp1, ⟨hp2.1.le, hp2.2.le⟩⟩; rw [Real.norm_eq_abs] at hm
    exact mul_le_mul_of_nonneg_right (hm.trans (le_abs_self M₂)) (abs_nonneg _))
  rw [hF1.2, hF2.2]
  have hspec_zero :
      ∫ μ in Ioo (-1 : ℝ) 1, (1 / 2) * μ * Real.exp (2 * α * B) * (ψ B μ) ^ 2 = 0 := by
    rw [show (∫ μ in Ioo (-1 : ℝ) 1, (1 / 2) * μ * Real.exp (2 * α * B) * (ψ B μ) ^ 2) =
        ((1 / 2) * Real.exp (2 * α * B)) * slabFlux (fun μ ↦ (ψ B μ) ^ 2) by
      rw [slabFlux_eq_setIntegral_Ioo, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
      slabFlux_eq_zero_of_even fun μ _ ↦ by dsimp [ψ]; rw [slabMildSol_specular B ψ_b h (-μ),
        neg_neg], mul_zero]
  have hbnd_B : IntegrableOn
      (fun μ ↦ (1 / 2) * μ * Real.exp (2 * α * B) * (ψ B μ) ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    (show IntegrableOn (fun μ ↦ ((1 / 2) * Real.exp (2 * α * B)) * (μ * (ψ B μ) ^ 2))
        (Ioo (-1 : ℝ) 1) volume from
      (integrableOn_mul_sq_slabMildSol_trace ⟨hB.le, le_rfl⟩ hψ_meas hψ_flux hh).const_mul
        ((1 / 2) * Real.exp (2 * α * B))).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo
  have hbnd_0_flux : IntervalIntegrable (fun μ ↦ μ * (ψ 0 μ) ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (integrableOn_mul_sq_slabMildSol_trace ⟨le_rfl, hB.le⟩ hψ_meas hψ_flux hh)
  have hbnd_0 : IntegrableOn (fun μ ↦ (1 / 2) * μ * (ψ 0 μ) ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
      (hbnd_0_flux.const_mul (1 / 2))).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo
  have hint_int : (∫ μ in Ioo (-1 : ℝ) 1,
        ∫ x in Icc 0 B, Real.exp (2 * α * x) * (h x μ * ψ x μ)) =
      (∫ μ in Ioo (-1 : ℝ) 1,
        ∫ x in Icc 0 B, Real.exp (2 * α * x) * ((1 - α * μ) * (ψ x μ) ^ 2)) +
      (∫ μ in Ioo (-1 : ℝ) 1, (1 / 2) * μ * Real.exp (2 * α * B) * (ψ B μ) ^ 2) -
      ∫ μ in Ioo (-1 : ℝ) 1, (1 / 2) * μ * (ψ 0 μ) ^ 2 := by
    have hcomb := (integral_sub (hF1.1.add hbnd_B) hbnd_0).symm
    dsimp only [Pi.add_apply] at hcomb
    rw [integral_add hF1.1 hbnd_B] at hcomb
    refine (integral_congr_ae ?_).trans hcomb.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ μ : ℝ ∂volume, μ ≠ 0)] with μ hμ hμ0
    linarith [hfiber_ode μ hμ hμ0]
  have hbnd_0_split : (∫ μ in Ioo (-1 : ℝ) 1, (1 / 2) * μ * (ψ 0 μ) ^ 2) =
      (1 / 2) * (∫ μ in (0 : ℝ)..1, μ * (ψ_b μ) ^ 2) -
        (1 / 2) * ∫ μ in (0 : ℝ)..1, μ * (ψ 0 (-μ)) ^ 2 := by
    rw [show (∫ μ in Ioo (-1 : ℝ) 1, (1 / 2) * μ * (ψ 0 μ) ^ 2) =
        (1 / 2) * slabFlux (fun μ ↦ (ψ 0 μ) ^ 2) by
      rw [slabFlux_eq_setIntegral_Ioo, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
      slabFlux_eq_pos_sub_neg hbnd_0_flux]
    have hpos_tr : (∫ μ in (0 : ℝ)..1, μ * (ψ 0 μ) ^ 2) = ∫ μ in (0 : ℝ)..1, μ * (ψ_b μ) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun μ hμ ↦ by
        dsimp [ψ]; rw [slabMildSol_zero_left hμ.1]
    rw [hpos_tr]; ring
  rw [hint_int, hspec_zero, hbnd_0_split]; ring

/-- Concrete non-vacuity witness at thickness $B = 1$:
$0 < \kappa(1) < c(1) < 1$. -/
theorem slabContractionConst_one_witness :
    0 < slabContractionConst 1 ∧ slabContractionConst 1 < slabTransferNorm 1 ∧
      slabTransferNorm 1 < 1 :=
  ⟨slabContractionConst_pos one_pos, slabContractionConst_lt_slabTransferNorm one_pos,
    slabTransferNorm_lt_one zero_le_one⟩

/-- Sharpness witness beyond bounded incoming boundary data: the singular profile
$\psi_b(\mu) = \mu^{-1/2}$ on $(0, 1]$ is measurable and has finite incoming flux energy
$\int_0^1 \mu\,\psi_b(\mu)^2\,d\mu = 1 < \infty$ (hence produces an $L^2([0, B])$ angular average
and satisfies `slabMildSol_weighted_energy_eq`), yet is unbounded on $(0, 1]$. -/
theorem unbounded_flux_l2_witness :
    AEStronglyMeasurable (fun μ : ℝ ↦ 1 / Real.sqrt μ) (volume.restrict (Ioc 0 1)) ∧
      IntegrableOn (fun μ ↦ μ * (1 / Real.sqrt μ) ^ 2) (Ioc 0 1) volume ∧
      (¬ ∃ M : ℝ, ∀ μ ∈ Ioc (0 : ℝ) 1, |1 / Real.sqrt μ| ≤ M) := by
  refine ⟨((measurable_const (a := (1 : ℝ))).div
      Real.continuous_sqrt.measurable).aestronglyMeasurable, ?_, ?_⟩
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).congr_fun
      (fun μ hμ ↦ ?_) measurableSet_Ioc
    rw [div_pow, one_pow, Real.sq_sqrt hμ.1.le, mul_one_div_cancel hμ.1.ne']
  · rintro ⟨M, hM⟩
    set K : ℝ := max M 1
    have hK1 : 1 ≤ K := le_max_right M 1
    have hKM : M ≤ K := le_max_left M 1
    have hKpos : 0 < K + 1 := by linarith
    let μ₀ : ℝ := 1 / (K + 1) ^ 2
    have hμ₀_mem : μ₀ ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity)⟩
    have hval : |1 / Real.sqrt μ₀| = K + 1 := by
      dsimp [μ₀]
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hKpos.le,
        one_div_one_div, abs_of_pos hKpos]
    have hle := hM μ₀ hμ₀_mem
    rw [hval] at hle
    linarith

end FluxTraceAndWeightedEnergy

end KineticTransport

end
end
