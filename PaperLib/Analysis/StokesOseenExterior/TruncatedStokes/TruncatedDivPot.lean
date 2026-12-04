module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceReflection
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedNeumannH1
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import all PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# Compactly Supported Newtonian Divergence Potential on $\mathbb{R}^3$ and $\mathbb{R}^3_+$

Defines the normalized 3D Newtonian divergence kernel $K(z) = (\omega_2 \|z\|^3)^{-1} z$ and
potential `newtonDivPot g = K * g`, proving whole-space $L^q$ + distributional divergence
(`newtonDivPot_props_wholeSpace`), half-space even-extension $L^q$ + zero normal trace
(`newtonDivPot_evenExtHs_props`), and the dual $W^{-1,q}$ bound
(`newtonDivPot_dual_bound_wholeSpace`).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace SchwartzMap

/-! ### Section 1: Kernel Definitions, Integrability, and $L^q$ Estimates -/

/-- Surface area of the unit sphere $S^2 \subset \mathbb{R}^3$ in the `toSphere` measure. -/
noncomputable def sphereArea3 : ℝ := (volume : Measure Euclid3).toSphere.real Set.univ

/-- Normalized 3D Newtonian divergence kernel $K(z) = (\omega_2 \|z\|^3)^{-1} z$ (with $K(0)=0$). -/
noncomputable def newtonDivKernel (z : Euclid3) : Euclid3 := (sphereArea3 * ‖z‖ ^ 3)⁻¹ • z

/-- Newtonian divergence potential $G(x) = (K * g)(x) = \int_{\mathbb{R}^3} K(x - y) g(y)\,dy$. -/
noncomputable def newtonDivPot (g : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ ∫ y : Euclid3, (newtonDivKernel (x - y) j : ℂ) * g y

@[simp] lemma newtonDivKernel_apply (z : Euclid3) (j : Fin 3) :
    newtonDivKernel z j = (sphereArea3 * ‖z‖ ^ 3)⁻¹ * z j := rfl
@[simp] lemma newtonDivKernel_zero : newtonDivKernel 0 = 0 := by simp [newtonDivKernel]
@[simp] lemma newtonDivPot_apply (g : Euclid3 → ℂ) (x : Euclid3) (j : Fin 3) :
    newtonDivPot g x j = ∫ y : Euclid3, (newtonDivKernel (x - y) j : ℂ) * g y := rfl

section KernelAndWholeSpace

private abbrev E3 := Euclid3
private abbrev K := newtonDivKernel
private abbrev ω₂ := sphereArea3
private abbrev dR := partialDerivReal
private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q
private abbrev qConj (q : ℝ) : ℝ := q / (q - 1)
private abbrev e3 (j : Fin 3) : E3 := EuclideanSpace.single j (1 : ℝ)

private lemma ofReal_q_gt_one_dp {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq
private lemma finrank_E3 : Module.finrank ℝ E3 = 3 := by simp [E3, Euclid3]
private lemma basis_decomp (v : E3) : v = ∑ k : Fin 3, v k • e3 k := by
  ext i; simp only [Fin.sum_univ_three]; fin_cases i <;> simp [e3]
private lemma exists_tsupport_ball_pos {E : Type*} [Zero E] {f : E3 → E}
    (hf : HasCompactSupport f) : ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ ball (0 : E3) R := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_ball (0 : E3)
  exact ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right R 1),
    hR.trans (ball_subset_ball (le_max_left R 1))⟩
private lemma rpow_div_conj_mul_self {q : ℝ} (hq : 1 < q) (a : ℝ≥0∞) :
    a ^ (q / qConj q) * a = a ^ q := by
  have hexp : q / qConj q + 1 = q := by
    dsimp only [qConj]; field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring
  have h := ENNReal.rpow_add_of_nonneg (x := a) (q / qConj q) 1
    (by dsimp only [qConj]; positivity) zero_le_one
  rw [hexp, ENNReal.rpow_one] at h; exact h.symm
private lemma add_notMem_of_ball {s : Set E3} {A R : ℝ} (hs : s ⊆ ball 0 R) {y z : E3}
    (hy : ‖y‖ ≤ A) (hz : z ∉ ball (0 : E3) (A + R)) : y + z ∉ s := fun hm ↦ by
  have h1 : ‖y + z‖ < R := by simpa [mem_ball_zero_iff] using hs hm
  have h2 : A + R ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
  have h3 : ‖z‖ ≤ ‖y + z‖ + ‖y‖ := by simpa [add_sub_cancel_left] using norm_sub_le (y + z) y
  linarith
private lemma ω₂_pos : 0 < ω₂ := by
  rw [ω₂, sphereArea3, Measure.toSphere_real_apply_univ, finrank_E3]
  have : 0 < (volume : Measure E3).real (ball (0 : E3) 1) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne' measure_ball_lt_top.ne
  positivity
private lemma norm_K (z : E3) : ‖K z‖ = ω₂⁻¹ * (‖z‖ ^ 2)⁻¹ := by
  rw [K, newtonDivKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (mul_nonneg ω₂_pos.le (pow_nonneg (norm_nonneg z) 3)))]
  by_cases hz : z = 0
  · simp [hz]
  · field_simp [ω₂_pos.ne', (norm_pos_iff.mpr hz).ne']
private lemma abs_K_coord_le (z : E3) (j : Fin 3) : |K z j| ≤ ‖K z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (K z) j
private lemma K_neg (z : E3) : K (-z) = -K z := by simp [K, newtonDivKernel]
private lemma measurable_K : Measurable K :=
  ((measurable_const.mul (continuous_norm.measurable.pow_const 3)).inv).smul measurable_id
private lemma integrableOn_norm_K_ball (R : ℝ) :
    IntegrableOn (fun z : E3 ↦ ‖K z‖) (ball (0 : E3) R) volume := by
  rw [show (fun z : E3 ↦ ‖K z‖) = fun z ↦ (fun r : ℝ ↦ ω₂⁻¹ * (r ^ 2)⁻¹) ‖z‖ from funext norm_K,
    integrableOn_fun_norm_addHaar (f := fun r : ℝ ↦ ω₂⁻¹ * (r ^ 2)⁻¹) volume, finrank_E3]
  exact (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := ω₂⁻¹)).congr_fun
    (fun y hy ↦ by simp only [smul_eq_mul]; field_simp [ne_of_gt hy.1]) measurableSet_Ioo
private lemma integrableOn_inv_norm_ball (R : ℝ) :
    IntegrableOn (fun z : E3 ↦ (ω₂ * ‖z‖)⁻¹) (ball (0 : E3) R) volume := by
  rw [integrableOn_fun_norm_addHaar (f := fun r : ℝ ↦ (ω₂ * r)⁻¹) volume, finrank_E3]
  have hint : IntegrableOn (fun y : ℝ ↦ ω₂⁻¹ * y) (Ioo 0 R) volume :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc (a := 0) (b := max R 0))
      |>.mono_set fun y hy ↦ ⟨hy.1.le, hy.2.le.trans (le_max_left R 0)⟩
  exact hint.congr_fun (fun y hy ↦ by
    simp only [smul_eq_mul]; field_simp [ne_of_gt hy.1, ω₂_pos.ne']) measurableSet_Ioo
private lemma integrableOn_inv_cube_compl {q R : ℝ} (hq : 1 < q) (hR : 0 < R) :
    IntegrableOn (fun x : E3 ↦ ((‖x‖ ^ 3)⁻¹) ^ q) (ball (0 : E3) R)ᶜ volume := by
  let f : ℝ → ℝ := (Ici R).indicator fun t ↦ ((t ^ 3)⁻¹) ^ q
  have hind : (ball (0 : E3) R)ᶜ.indicator (fun x : E3 ↦ ((‖x‖ ^ 3)⁻¹) ^ q) = fun x ↦ f ‖x‖ :=
    funext fun x ↦ by
      by_cases hx : x ∈ ball (0 : E3) R
      · simp [f, hx, not_le.mpr (by simpa [mem_ball_zero_iff] using hx : ‖x‖ < R)]
      · simp [f, hx, (by simpa [mem_ball_zero_iff] using hx : R ≤ ‖x‖)]
  rw [← integrable_indicator_iff measurableSet_ball.compl, hind, integrable_fun_norm_addHaar volume,
    finrank_E3]
  refine (((integrable_indicator_iff measurableSet_Ici).mpr
    ((integrableOn_Ioi_rpow_of_lt (by linarith : 2 - 3 * q < -1) hR).congr_set_ae
      Ioi_ae_eq_Ici.symm)).integrableOn).congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  by_cases hge : R ≤ y
  · have hypos : 0 < y := hy; simp only [f, indicator_of_mem (mem_Ici.mpr hge), smul_eq_mul]
    rw [← Real.rpow_natCast y 3, ← Real.rpow_neg hypos.le, ← Real.rpow_mul hypos.le,
      ← Real.rpow_natCast y 2, ← Real.rpow_add hypos]; congr 1; push_cast; ring
  · simp [f, hge]
private lemma norm_K_sub_le {R₀ : ℝ} (hR₀ : 0 < R₀) {x y : E3}
    (hx : x ∉ ball (0 : E3) (2 * R₀)) (hy : y ∈ ball (0 : E3) R₀) :
    ‖K (x - y) - K x‖ ≤ 48 * ω₂⁻¹ * R₀ * (‖x‖ ^ 3)⁻¹ := by
  have hbx : 2 * R₀ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
  have hby : ‖y‖ < R₀ := by simpa [mem_ball_zero_iff] using hy
  set a := ‖x - y‖; set b := ‖x‖
  have hb_pos : 0 < b := by linarith
  have ha_ge : b / 2 ≤ a := by linarith [norm_le_norm_sub_add x y]
  have ha_pos : 0 < a := by linarith
  have ha_le : a ≤ 3 * b / 2 := by linarith [norm_sub_le x y]
  have hab : |b - a| ≤ R₀ := le_trans
    (by simpa [a, b, sub_sub_cancel] using abs_norm_sub_norm_le x (x - y)) hby.le
  rw [show K (x - y) - K x = ω₂⁻¹ • ((-(a ^ 3)⁻¹) • y + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • x) by
    ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, K, newtonDivKernel_apply,
      smul_eq_mul, a, b, mul_inv_rev]; ring,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ω₂_pos)]
  have htri : ‖(-(a ^ 3)⁻¹) • y + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • x‖ ≤
      (a ^ 3)⁻¹ * ‖y‖ + |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b := by
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_of_pos (inv_pos.mpr (pow_pos ha_pos 3))]
  have h1 : (a ^ 3)⁻¹ * ‖y‖ ≤ 8 * R₀ * (b ^ 3)⁻¹ :=
    (mul_le_mul (inv_anti₀ (pow_pos (by linarith) 3) (pow_le_pow_left₀ (by linarith) ha_ge 3))
      hby.le (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hb_pos.ne']; ring)
  have h2 : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b ≤ 40 * R₀ * (b ^ 3)⁻¹ := by
    have hden : b ^ 3 / 8 * b ^ 3 ≤ a ^ 3 * b ^ 3 := mul_le_mul_of_nonneg_right
      (by linarith [pow_le_pow_left₀ (by linarith : 0 ≤ b / 2) ha_ge 3,
        show (b / 2) ^ 3 = b ^ 3 / 8 by ring]) (pow_nonneg hb_pos.le 3)
    rw [show (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = (b - a) * (b ^ 2 + b * a + a ^ 2) / (a ^ 3 * b ^ 3) by
        field_simp [ha_pos.ne', hb_pos.ne']; ring, abs_div, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ b ^ 2 + b * a + a ^ 2),
      abs_of_pos (mul_pos (pow_pos ha_pos 3) (pow_pos hb_pos 3))]
    calc |b - a| * (b ^ 2 + b * a + a ^ 2) / (a ^ 3 * b ^ 3) * b
        ≤ R₀ * (5 * b ^ 2) / (b ^ 3 / 8 * b ^ 3) * b := by gcongr; nlinarith
      _ = 40 * R₀ * (b ^ 3)⁻¹ := by field_simp [hb_pos.ne']; ring
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖(-(a ^ 3)⁻¹) • y + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • x‖ ≤
    48 * R₀ * (b ^ 3)⁻¹) (inv_nonneg.mpr ω₂_pos.le)).trans_eq (by ring)
private lemma norm_toLp_le_sum_dp (v : Fin 3 → ℂ) : ‖WithLp.toLp 2 v‖ ≤ ∑ j : Fin 3, ‖v j‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun j : Fin 3 ↦ ‖v j‖) (fun _ _ ↦ norm_nonneg _)
private lemma asm_toLp_dp {μ : Measure E3} {f : Fin 3 → E3 → ℂ}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) μ := by
  let e (j : Fin 3) : Vec3C := PiLp.single (p := 2) (β := fun _ : Fin 3 ↦ ℂ) j (1 : ℂ)
  exact ((((hf 0).smul_const (e 0)).add ((hf 1).smul_const (e 1))).add
    ((hf 2).smul_const (e 2))).congr
    (Eventually.of_forall fun x ↦ by ext j; fin_cases j <;> simp [e])
private lemma memLp_coord_dp {p : ℝ≥0∞} {μ : Measure E3} {f : E3 → Vec3C}
    (hf : MemLp f p μ) (j : Fin 3) : MemLp (fun x ↦ f x j) p μ :=
  (EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hf
private lemma lpNorm_mono_measure_dp {p : ℝ≥0∞} {μ ν : Measure E3} (h : μ ≤ ν)
    {f : E3 → Vec3C} (hf : MemLp f p ν) : lpNorm f p μ ≤ lpNorm f p ν := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ h)
private lemma lpNorm_toLp_le_sum_dp {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure E3}
    {f : Fin 3 → E3 → ℂ} (hf : ∀ j, MemLp (f j) p μ) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) p μ ≤ ∑ j : Fin 3, lpNorm (f j) p μ := by
  have hsum : eLpNorm (fun x ↦ ∑ j : Fin 3, ‖f j x‖) p μ ≤ ∑ j : Fin 3, eLpNorm (f j) p μ := by
    rw [show (fun x ↦ ∑ j : Fin 3, ‖f j x‖) = ∑ j : Fin 3, fun x ↦ ‖f j x‖ from
      funext fun x ↦ (Finset.sum_apply x Finset.univ (fun j x ↦ ‖f j x‖)).symm]
    exact (eLpNorm_sum_le hp).trans_eq (Finset.sum_congr rfl fun j _ ↦
      eLpNorm_norm (f j) (hf j).aestronglyMeasurable)
  have h1 := (eLpNorm_mono (asm_toLp_dp fun j ↦ (hf j).aestronglyMeasurable)
    fun x ↦ by rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
               exact norm_toLp_le_sum_dp _).trans hsum
  rw [← toReal_eLpNorm]
  refine (ENNReal.toReal_mono
    (ENNReal.sum_lt_top.mpr fun j _ ↦ (hf j).eLpNorm_lt_top).ne h1).trans_eq ?_
  rw [ENNReal.toReal_sum fun j _ ↦ (hf j).eLpNorm_lt_top.ne]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [toReal_eLpNorm]
private lemma integrable_of_memLp_supp_ball {q R₀ : ℝ} (hq : 1 < q) {g : E3 → ℂ}
    (hg : MemLp g (pQ q) volume) (hsupp : ∀ x : E3, x ∉ ball (0 : E3) R₀ → g x = 0) :
    Integrable g volume ∧
      ∫ y : E3, ‖g y‖ ≤ (volume (ball (0 : E3) R₀)).toReal ^ (1 / qConj q) *
        lpNorm g (pQ q) volume := by
  have hind : MemLp ((ball (0 : E3) R₀).indicator fun _ ↦ (1 : ℂ)) (pQ (qConj q)) volume :=
    memLp_indicator_const (pQ (qConj q)) measurableSet_ball.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_ball_lt_top.ne)
  have hmul : (fun y ↦ g y * (ball (0 : E3) R₀).indicator (fun _ ↦ (1 : ℂ)) y) = g :=
    funext fun y ↦ by by_cases hy : y ∈ ball (0 : E3) R₀ <;> simp [hy, hsupp]
  refine ⟨hmul ▸ (norm_integral_mul_le_lpNorm_mul hq hg hind).1, ?_⟩
  have hnm : MemLp (fun y : E3 ↦ (‖g y‖ : ℂ)) (pQ q) volume := Complex.ofRealCLM.comp_memLp' hg.norm
  have hbd := (norm_integral_mul_le_lpNorm_mul hq hnm hind).2
  have hmn : (fun y ↦ (‖g y‖ : ℂ) * (ball (0 : E3) R₀).indicator (fun _ ↦ (1 : ℂ)) y) =
      fun y ↦ (‖g y‖ : ℂ) := funext fun y ↦ by by_cases h : y ∈ ball (0 : E3) R₀ <;> simp [h, hsupp]
  have hcomp : ∫ y : E3, (‖g y‖ : ℂ) = ((∫ y : E3, ‖g y‖ : ℝ) : ℂ) := integral_ofReal
  rw [hmn, hcomp, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hbd
  have hlp1 : lpNorm (fun y : E3 ↦ (‖g y‖ : ℂ)) (pQ q) volume = lpNorm g (pQ q) volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hnm.aestronglyMeasurable
      hg.aestronglyMeasurable (Eventually.of_forall fun _ ↦ by simp))
  have hlp2 : lpNorm ((ball (0 : E3) R₀).indicator fun _ ↦ (1 : ℂ)) (pQ (qConj q)) volume =
      (volume (ball (0 : E3) R₀)).toReal ^ (1 / qConj q) := by
    have hq'0 : 0 < qConj q := div_pos (by linarith) (by linarith)
    rw [← toReal_eLpNorm, eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr hq'0).ne' ENNReal.ofReal_ne_top, eNorm_one, one_mul,
      ENNReal.toReal_ofReal hq'0.le, ENNReal.toReal_rpow]
  rwa [hlp1, hlp2, mul_comm] at hbd
private lemma asm_newtonDivPot {g : E3 → ℂ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (newtonDivPot g) volume :=
  asm_toLp_dp fun j ↦ ((Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp
      (measurable_K.comp (continuous_fst.sub continuous_snd).measurable))).aestronglyMeasurable.mul
    hg.comp_snd).integral_prod_right'

private lemma eLpNorm_newtonDivPot_near_le {q R₀ : ℝ} (hq : 1 < q) {g : E3 → ℂ}
    (hg : MemLp g (pQ q) volume) (hsupp : ∀ x : E3, x ∉ ball (0 : E3) R₀ → g x = 0) :
    eLpNorm (newtonDivPot g) (pQ q) (volume.restrict (ball (0 : E3) (2 * R₀))) ≤
      ENNReal.ofReal (3 * ∫ z in ball (0 : E3) (3 * R₀), ‖K z‖) * eLpNorm g (pQ q) volume := by
  obtain ⟨hrc, _, hq'⟩ := holderConjugate_of_one_lt hq
  have hq0 : 0 < q := by linarith
  have hq'0 : 0 < qConj q := by linarith
  have hpq_ne0 : pQ q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  let K₀ : E3 → ℝ≥0∞ := (ball (0 : E3) (3 * R₀)).indicator fun w ↦ ‖K w‖ₑ
  have hK₀_m : Measurable K₀ := (measurable_K.eNorm).indicator measurableSet_ball
  let I₀ : ℝ≥0∞ := ∫⁻ z : E3, K₀ z
  have hI₀_eq : I₀ = ENNReal.ofReal (∫ z in ball (0 : E3) (3 * R₀), ‖K z‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_K_ball (3 * R₀))
      (Eventually.of_forall fun _ ↦ norm_nonneg _), ← lintegral_indicator measurableSet_ball]
    exact lintegral_congr fun z ↦ by
      by_cases hz : z ∈ ball (0 : E3) (3 * R₀) <;> simp [K₀, hz, ofReal_norm]
  have hI₀_lt : I₀ < ⊤ := hI₀_eq ▸ ENNReal.ofReal_lt_top
  have hpt (x : E3) (hx : x ∈ ball (0 : E3) (2 * R₀)) :
      ‖newtonDivPot g x‖ₑ ≤
        3 * (I₀ ^ (1 / qConj q) * (∫⁻ y : E3, K₀ (x - y) * ‖g y‖ₑ ^ q) ^ (1 / q)) := by
    have h1 : ‖newtonDivPot g x‖ₑ ≤ 3 * ∫⁻ y : E3, K₀ (x - y) * ‖g y‖ₑ := by
      calc ‖newtonDivPot g x‖ₑ ≤ ∑ j : Fin 3, ‖newtonDivPot g x j‖ₑ := by
            simp_rw [← ofReal_norm]; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
            exact ENNReal.ofReal_le_ofReal (norm_toLp_le_sum_dp _)
        _ ≤ ∑ _j : Fin 3, ∫⁻ y : E3, K₀ (x - y) * ‖g y‖ₑ :=
            Finset.sum_le_sum fun j _ ↦ (eNorm_integral_le_lintegral_eNorm _).trans
              (lintegral_mono fun y ↦ by
                by_cases hy : y ∈ ball (0 : E3) R₀
                · have hxy : x - y ∈ ball (0 : E3) (3 * R₀) := by
                    rw [mem_ball_zero_iff] at hx hy ⊢; linarith [norm_sub_le x y]
                  dsimp only [K₀]; rw [eNorm_mul, indicator_of_mem hxy]; gcongr
                  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
                  exact ENNReal.ofReal_le_ofReal (abs_K_coord_le (x - y) j)
                · simp [hsupp y hy])
        _ = 3 * ∫⁻ y : E3, K₀ (x - y) * ‖g y‖ₑ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_cast
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show (fun y : E3 ↦ K₀ (x - y) * ‖g y‖ₑ) =
        fun y ↦ K₀ (x - y) ^ (1 / qConj q) * (K₀ (x - y) ^ (1 / q) * ‖g y‖ₑ) from funext fun y ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / qConj q) (1 / q) (by positivity)
        (by positivity), add_comm, one_div, one_div, hrc.inv_add_inv_eq_one, ENNReal.rpow_one]]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrc.symm
      ((hK₀_m.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
      ((((hK₀_m.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable).mul
        hg.aestronglyMeasurable.eNorm)).trans_eq ?_
    congr 1
    · congr 1; exact (lintegral_congr fun y ↦ by
        dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]).trans
        ((Measure.measurePreserving_sub_left volume x).lintegral_comp_emb
          (Homeomorph.subLeft x).measurableEmbedding K₀)
    · congr 1; exact lintegral_congr fun y ↦ by
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq_ne0 ENNReal.ofReal_ne_top
      (asm_newtonDivPot hg.aestronglyMeasurable).restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq_ne0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have hlint : ∫⁻ x in ball (0 : E3) (2 * R₀), ‖newtonDivPot g x‖ₑ ^ q ≤
      (3 * I₀) ^ q * ∫⁻ y : E3, ‖g y‖ₑ ^ q := by
    have h1 : ∫⁻ x in ball (0 : E3) (2 * R₀), ‖newtonDivPot g x‖ₑ ^ q ≤
        ∫⁻ x : E3, (3 ^ q * I₀ ^ (q / qConj q)) * ∫⁻ y : E3, K₀ (x - y) * ‖g y‖ₑ ^ q :=
      (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
        (ENNReal.rpow_le_rpow (hpt x hx) hq0.le).trans_eq (by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
            one_div_mul_eq_div, mul_assoc]))).trans (setLIntegral_le_lintegral _ _)
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le
        (by simp)) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hI₀_lt.ne)),
      lintegral_lintegral_swap ((hK₀_m.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
        ((hg.aestronglyMeasurable.comp_snd).eNorm.pow_const q))]
    simp_rw [show ∀ y : E3, ∫⁻ x : E3, K₀ (x - y) * ‖g y‖ₑ ^ q = I₀ * ‖g y‖ₑ ^ q from
      fun y ↦ by rw [lintegral_mul_const' _ _ (by finiteness), lintegral_sub_right_eq_self K₀ y]]
    rw [lintegral_const_mul' _ _ hI₀_lt.ne, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      mul_assoc, mul_assoc (3 ^ q), ← mul_assoc (I₀ ^ (q / qConj q)),
      rpow_div_conj_mul_self hq I₀, ← mul_assoc]
  refine (ENNReal.rpow_le_rpow hlint (by positivity : (0 : ℝ) ≤ 1 / q)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one, hI₀_eq,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]

private lemma eLpNorm_newtonDivPot_far_le {q R₀ : ℝ} (hq : 1 < q) (hR₀ : 0 < R₀) {g : E3 → ℂ}
    (hg : MemLp g (pQ q) volume) (hsupp : ∀ x : E3, x ∉ ball (0 : E3) R₀ → g x = 0)
    (hmean : ∫ y : E3, g y = 0) :
    let Cfar : ℝ := 144 * ω₂⁻¹ * R₀ * (volume (ball (0 : E3) R₀)).toReal ^ (1 / qConj q) *
      (∫ x in (ball (0 : E3) (2 * R₀))ᶜ, ((‖x‖ ^ 3)⁻¹) ^ q) ^ (1 / q)
    eLpNorm (newtonDivPot g) (pQ q) (volume.restrict (ball (0 : E3) (2 * R₀))ᶜ) ≤
      ENNReal.ofReal Cfar * eLpNorm g (pQ q) volume := by
  intro Cfar
  have hq0 : 0 < q := by linarith
  have hpq_ne0 : pQ q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  obtain ⟨hg_int, hg_L1⟩ := integrable_of_memLp_supp_ball hq hg hsupp
  let M : ℝ := 144 * ω₂⁻¹ * R₀ * (volume (ball (0 : E3) R₀)).toReal ^ (1 / qConj q) *
    lpNorm g (pQ q) volume
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ lpNorm g (pQ q) volume := ENNReal.toReal_nonneg
    have : 0 ≤ ω₂⁻¹ := inv_nonneg.mpr ω₂_pos.le; positivity
  have hpt (x : E3) (hx : x ∉ ball (0 : E3) (2 * R₀)) : ‖newtonDivPot g x‖ ≤ M * (‖x‖ ^ 3)⁻¹ := by
    have hcoord (j : Fin 3) :
        ‖newtonDivPot g x j‖ ≤ 48 * ω₂⁻¹ * R₀ * (‖x‖ ^ 3)⁻¹ * ∫ y : E3, ‖g y‖ := by
      have hint_K : Integrable (fun y : E3 ↦ (K (x - y) j : ℂ) * g y) volume :=
        (hg_int.norm.const_mul (ω₂⁻¹ * (R₀ ^ 2)⁻¹)).mono'
          ((Complex.continuous_ofReal.measurable.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp
              (measurable_K.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable.mul
            hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
            by_cases hy : y ∈ ball (0 : E3) R₀
            · have hge : R₀ ≤ ‖x - y‖ := by
                have hbx : 2 * R₀ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
                have hby : ‖y‖ < R₀ := by simpa [mem_ball_zero_iff] using hy
                linarith [norm_le_norm_sub_add x y]
              rw [norm_mul, Complex.norm_real]
              refine mul_le_mul_of_nonneg_right
                ((abs_K_coord_le (x - y) j).trans ?_) (norm_nonneg _)
              rw [norm_K]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hR₀ 2)
                (pow_le_pow_left₀ hR₀.le hge 2)) (inv_nonneg.mpr ω₂_pos.le)
            · simp [hsupp y hy])
      rw [show newtonDivPot g x j = ∫ y : E3, ((K (x - y) j : ℂ) - (K x j : ℂ)) * g y by
        rw [newtonDivPot_apply, ← sub_zero (∫ y, _), ← show ∫ y : E3, (K x j : ℂ) * g y = 0 by
          rw [integral_const_mul, hmean, mul_zero], ← integral_sub hint_K (hg_int.const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        ((hint_K.sub (hg_int.const_mul _)).congr (Eventually.of_forall fun y ↦ by
          simp only [Pi.sub_apply]; ring)).norm (hg_int.norm.const_mul _) fun y ↦ by
            by_cases hy : y ∈ ball (0 : E3) R₀
            · rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
              have hle : |K (x - y) j - K x j| ≤ ‖K (x - y) - K x‖ := by
                simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
                  PiLp.norm_apply_le (K (x - y) - K x) j
              exact mul_le_mul_of_nonneg_right (hle.trans (norm_K_sub_le hR₀ hx hy)) (norm_nonneg _)
            · simp [hsupp y hy]).trans_eq (integral_const_mul _ _))
    have hsum : ‖newtonDivPot g x‖ ≤ 144 * ω₂⁻¹ * R₀ * (‖x‖ ^ 3)⁻¹ * ∫ y : E3, ‖g y‖ :=
      (norm_toLp_le_sum_dp _).trans
        ((Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq (by simp; ring))
    have hnn : 0 ≤ 144 * ω₂⁻¹ * R₀ * (‖x‖ ^ 3)⁻¹ := by have := inv_nonneg.mpr ω₂_pos.le; positivity
    exact (hsum.trans (mul_le_mul_of_nonneg_left hg_L1 hnn)).trans_eq (by dsimp only [M]; ring)
  have hIfar_nn : 0 ≤ ∫ x in (ball (0 : E3) (2 * R₀))ᶜ, ((‖x‖ ^ 3)⁻¹) ^ q :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq_ne0 ENNReal.ofReal_ne_top
    (asm_newtonDivPot hg.aestronglyMeasurable).restrict, ENNReal.toReal_ofReal hq0.le]
  have hlint : ∫⁻ x in (ball (0 : E3) (2 * R₀))ᶜ, ‖newtonDivPot g x‖ₑ ^ q ≤
      ENNReal.ofReal M ^ q *
        ENNReal.ofReal (∫ x in (ball (0 : E3) (2 * R₀))ᶜ, ((‖x‖ ^ 3)⁻¹) ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal
        (integrableOn_inv_cube_compl hq (by linarith : 0 < 2 * R₀))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _),
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_ball.compl).mono fun x hx ↦
      (ENNReal.rpow_le_rpow (ofReal_norm (newtonDivPot g x) ▸ ENNReal.ofReal_le_ofReal (hpt x hx))
        hq0.le).trans_eq (by rw [ENNReal.ofReal_mul hM_nn, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]))
  refine (ENNReal.rpow_le_rpow hlint (by positivity : (0 : ℝ) ≤ 1 / q)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hIfar_nn (by positivity : (0 : ℝ) ≤ 1 / q),
    ← ENNReal.ofReal_mul hM_nn,
    show M * (∫ x in (ball (0 : E3) (2 * R₀))ᶜ, ((‖x‖ ^ 3)⁻¹) ^ q) ^ (1 / q) =
      Cfar * lpNorm g (pQ q) volume by dsimp only [M, Cfar]; ring,
    ENNReal.ofReal_mul (by have := ω₂_pos.le; positivity), ← toReal_eLpNorm,
    ENNReal.ofReal_toReal hg.eLpNorm_ne_top]

/-! ### Section 2: Radial FTC Identity and Whole-Space Distributional Divergence -/

private lemma integrable_K_mul_cc {η : E3 → ℝ} (hη_cs : HasCompactSupport η)
    (hη_cont : Continuous η) (y : E3) (j : Fin 3) :
    Integrable (fun z : E3 ↦ K z j * η (y + z)) volume := by
  obtain ⟨R, _, hR⟩ := exists_tsupport_ball_pos hη_cs
  obtain ⟨M, hM⟩ := hη_cs.exists_bound_of_continuous hη_cont
  refine ((integrable_indicator_iff measurableSet_ball).mpr
    ((integrableOn_norm_K_ball (‖y‖ + R)).const_mul (max M 0))).mono'
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp
      measurable_K).aestronglyMeasurable.mul
      (hη_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ ball (0 : E3) (‖y‖ + R)
  · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
    exact mul_le_mul (abs_K_coord_le z j)
      (by simpa only [Real.norm_eq_abs] using (hM (y + z)).trans (le_max_left M 0))
      (abs_nonneg _) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport (add_notMem_of_ball hR le_rfl hz), mul_zero,
      norm_zero, indicator_of_notMem hz]
private lemma integral_E3_sphere_radial {F : E3 → ℝ} (hF : Integrable F volume) :
    ∫ z : E3, F z = ∫ u : sphere (0 : E3) 1,
      (∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • u.1)) ∂(volume : Measure E3).toSphere := by
  let e := homeomorphUnitSphereProd E3
  have hmp2 : MeasurePreserving e (volume.comap Subtype.val)
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    simpa [finrank_E3] using (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hinv (z : ({(0 : E3)}ᶜ : Set E3)) : (e z).2.1 • (e z).1.1 = z.1 := by
    simp only [e, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe, smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.2), one_smul]
  have hstep1 : ∫ z : E3, F z = ∫ p : sphere (0 : E3) 1 × Ioi (0 : ℝ), F (p.2.1 • p.1.1)
      ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure E3)) (a := (0 : E3)),
      ← integral_subtype_comap (measurableSet_singleton _).compl F]
    exact (integral_congr_ae (Eventually.of_forall fun z ↦ congrArg F (hinv z).symm)).trans
      (hmp2.integral_comp (Homeomorph.measurableEmbedding e) fun p ↦ F (p.2.1 • p.1.1))
  have hint : Integrable (fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) ↦ F (p.2.1 • p.1.1))
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp2.integrable_comp_emb (Homeomorph.measurableEmbedding e)]
    exact ((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hF.integrableOn).congr (Eventually.of_forall fun z ↦ congrArg F (hinv z).symm)
  rw [hstep1, integral_prod _ hint]; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const 2).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi fun a : ℝ ↦ Real.toNNReal (a ^ 2) • F (a • u.1)]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
private lemma radial_K_dot_grad {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : E3)
    (u : sphere (0 : E3) 1) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (∑ j : Fin 3, K (r • u.1) j * dR j φ (y + r • u.1)) =
      ω₂⁻¹ * deriv (fun s : ℝ ↦ φ (y + s • u.1)) r := by
  have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hhd : HasDerivAt (fun s : ℝ ↦ φ (y + s • u.1)) (fderiv ℝ φ (y + r • u.1) u.1) r :=
    (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_id r).smul_const u.1).const_add y)
  have hK_r : K (r • u.1) = (ω₂ * r ^ 2)⁻¹ • u.1 := by
    rw [K, newtonDivKernel, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu1, mul_one, smul_smul]
    congr 1; field_simp [ω₂_pos.ne', hr.ne']
  have hfd : fderiv ℝ φ (y + r • u.1) u.1 = ∑ j : Fin 3, u.1 j * dR j φ (y + r • u.1) := by
    conv_lhs => arg 2; rw [basis_decomp u.1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, dR, partialDerivReal_apply]
  rw [hhd.deriv, hfd]; simp_rw [hK_r, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  field_simp [ω₂_pos.ne', hr.ne']
private lemma continuous_ray_deriv {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (y v : E3) :
    Continuous (deriv fun s : ℝ ↦ φ (y + s • v)) := by
  have hhd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ φ (y + s • v)) (fderiv ℝ φ (y + t • v) v) t :=
    (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add y)
  exact (((hφ.continuous_fderiv (by simp)).comp (continuous_const.add
    (continuous_id.smul continuous_const))).clm_apply continuous_const).congr
    fun t ↦ (hhd t).deriv.symm
private lemma integral_ray_deriv_eq_sub {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (y v : E3)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ r in Ioc a b, deriv (fun s : ℝ ↦ φ (y + s • v)) r = φ (y + b • v) - φ (y + a • v) := by
  have hhd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ φ (y + s • v)) (fderiv ℝ φ (y + t • v) v) t :=
    (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add y)
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hhd t).deriv ▸ hhd t)
    ((continuous_ray_deriv hφ y v).intervalIntegrable a b)
private lemma ray_eq_zero_of_ball {η : E3 → ℝ} {R : ℝ} (hR0 : 0 < R)
    (hR : tsupport η ⊆ ball (0 : E3) R) (y : E3) (u : sphere (0 : E3) 1) :
    (∀ t ≥ ‖y‖ + R + 1, η (y + t • u.1) = 0) ∧
    (∀ r > ‖y‖ + R + 1, deriv (fun s : ℝ ↦ η (y + s • u.1)) r = 0) := by
  have h0 (t : ℝ) (ht : ‖y‖ + R + 1 ≤ t) : η (y + t • u.1) = 0 :=
    image_eq_zero_of_notMem_tsupport (add_notMem_of_ball hR le_rfl (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [norm_nonneg y]),
        mem_sphere_zero_iff_norm.mp u.2, mul_one]; linarith))
  exact ⟨h0, fun r hr ↦ by
    have hev : (fun s : ℝ ↦ η (y + s • u.1)) =ᶠ[𝓝 r] 0 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; exact h0 s hs.le
    rw [hev.deriv_eq]; simp⟩
private lemma integral_K_dot_grad {φ : E3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    (y : E3) : ∫ z : E3, (∑ j : Fin 3, K z j * dR j φ (y + z)) = -φ y := by
  obtain ⟨Rφ, hRφ0, hRφ⟩ := exists_tsupport_ball_pos hφ.1
  rw [integral_E3_sphere_radial (integrable_finsetSum Finset.univ fun j _ ↦
    integrable_K_mul_cc (hφ.partialDerivReal j).1 (hφ.partialDerivReal j).2.1.continuous y j)]
  have hinner (u : sphere (0 : E3) 1) :
      ∫ r in Ioi (0 : ℝ), r ^ 2 * (∑ j : Fin 3, K (r • u.1) j * dR j φ (y + r • u.1)) =
        ω₂⁻¹ * (-φ y) := by
    obtain ⟨hz, hdz⟩ := ray_eq_zero_of_ball hRφ0 hRφ y u
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ radial_K_dot_grad hφ.2.1 y u hr,
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s := Ioc (0 : ℝ) (‖y‖ + Rφ + 1))
        measurableSet_Ioi.nullMeasurableSet (fun _ h ↦ h.1) (Eventually.of_forall fun r hr ↦ by
          simp [hdz r (lt_of_not_ge fun hle ↦ hr.2 ⟨hr.1, hle⟩)]),
      integral_const_mul, integral_ray_deriv_eq_sub hφ.2.1 y u.1 (by positivity), hz _ le_rfl]; simp
  simp_rw [hinner]
  rw [integral_const, smul_eq_mul, ← sphereArea3, ← mul_assoc, mul_inv_cancel₀ ω₂_pos.ne', one_mul]
private lemma integrable_prod_K_mul {q R₀ : ℝ} (hq : 1 < q) {g : E3 → ℂ}
    (hg : MemLp g (pQ q) volume) (hsupp : ∀ x : E3, x ∉ ball (0 : E3) R₀ → g x = 0)
    {η : E3 → ℂ} (hη_cs : HasCompactSupport η) (hη_cont : Continuous η) (j : Fin 3) :
    Integrable (fun p : E3 × E3 ↦ (K (p.1 - p.2) j : ℂ) * g p.2 * η p.1) (volume.prod volume) := by
  obtain ⟨hg_int, _⟩ := integrable_of_memLp_supp_ball hq hg hsupp
  obtain ⟨Rη, _, hRη⟩ := exists_tsupport_ball_pos hη_cs
  obtain ⟨M, hM⟩ := hη_cs.exists_bound_of_continuous hη_cont
  have hmeas : AEStronglyMeasurable (fun p : E3 × E3 ↦ (K (p.1 - p.2) j : ℂ) * g p.2 * η p.1)
      (volume.prod volume) :=
    (((Complex.continuous_ofReal.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp (measurable_K.comp
        (continuous_fst.sub continuous_snd).measurable))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable.comp_snd).mul (hη_cont.comp continuous_fst).aestronglyMeasurable)
  refine ⟨hmeas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
  let I_K : ℝ≥0∞ := ∫⁻ z in ball (0 : E3) (Rη + R₀), ‖K z‖ₑ
  have hI_K_lt : I_K < ⊤ := by
    simpa [HasFiniteIntegral, I_K] using (integrableOn_norm_K_ball (Rη + R₀)).2
  have hle : ∫⁻ y : E3, ∫⁻ x : E3, ‖(K (x - y) j : ℂ) * g y * η x‖ₑ ≤
      ENNReal.ofReal M * I_K * ∫⁻ y : E3, ‖g y‖ₑ := by
    calc ∫⁻ y : E3, ∫⁻ x : E3, ‖(K (x - y) j : ℂ) * g y * η x‖ₑ
        ≤ ∫⁻ y : E3, ENNReal.ofReal M * I_K * ‖g y‖ₑ := lintegral_mono fun y ↦ by
          by_cases hy : y ∈ ball (0 : E3) R₀
          · refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal M * ‖g y‖ₑ *
              (ball (0 : E3) (Rη + R₀)).indicator (fun z ↦ ‖K z‖ₑ) (x - y)) fun x ↦ ?_).trans ?_
            · dsimp only
              by_cases hx : x ∈ ball (0 : E3) Rη
              · have hxy : x - y ∈ ball (0 : E3) (Rη + R₀) := by
                  rw [mem_ball_zero_iff] at hx hy ⊢; linarith [norm_sub_le x y]
                rw [indicator_of_mem hxy, eNorm_mul, eNorm_mul]
                have hK_le : ‖(K (x - y) j : ℂ)‖ₑ ≤ ‖K (x - y)‖ₑ := by
                  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
                  exact ENNReal.ofReal_le_ofReal (abs_K_coord_le (x - y) j)
                have hη_le : ‖η x‖ₑ ≤ ENNReal.ofReal M :=
                  ofReal_norm (η x) ▸ ENNReal.ofReal_le_ofReal (hM x)
                calc ‖(K (x - y) j : ℂ)‖ₑ * ‖g y‖ₑ * ‖η x‖ₑ
                    ≤ ‖K (x - y)‖ₑ * ‖g y‖ₑ * ENNReal.ofReal M := by gcongr
                  _ = ENNReal.ofReal M * ‖g y‖ₑ * ‖K (x - y)‖ₑ := by ring
              · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hRη hm)]
            · rw [lintegral_const_mul' _ _ (by finiteness), lintegral_sub_right_eq_self _ y,
                lintegral_indicator measurableSet_ball]; ring_nf; rfl
          · simp [hsupp y hy]
      _ = ENNReal.ofReal M * I_K * ∫⁻ y : E3, ‖g y‖ₑ :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_K_lt.ne)
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_K_lt)
    hg_int.hasFiniteIntegral)
private lemma hasDistributionalDiv_wholeSpace {q R₀ : ℝ} (hq : 1 < q) {g : E3 → ℂ}
    (hg : MemLp g (pQ q) volume) (hsupp : ∀ x : E3, x ∉ ball (0 : E3) R₀ → g x = 0) :
    HasDistributionalDiv Set.univ (newtonDivPot g) g := by
  intro φ hφ; rw [setIntegral_univ, setIntegral_univ]
  have hint_prod (j : Fin 3) :
      Integrable (fun p : E3 × E3 ↦ (K (p.1 - p.2) j : ℂ) * g p.2 * (dR j φ p.1 : ℂ))
        (volume.prod volume) := integrable_prod_K_mul hq hg hsupp
    ((hφ.partialDerivReal j).1.comp_left Complex.ofReal_zero)
    (Complex.continuous_ofReal.comp (hφ.partialDerivReal j).2.1.continuous) j
  have hinner (j : Fin 3) (y : E3) :
      ∫ x : E3, (K (x - y) j : ℂ) * g y * (dR j φ x : ℂ) =
        g y * ((∫ z : E3, K z j * dR j φ (y + z) : ℝ) : ℂ) := by
    rw [show (fun x : E3 ↦ (K (x - y) j : ℂ) * g y * (dR j φ x : ℂ)) =
        fun x ↦ g y * ((K (x - y) j * dR j φ x : ℝ) : ℂ) from
          funext fun _ ↦ by rw [Complex.ofReal_mul]; ring,
      integral_const_mul]; congr 1
    rw [show ∫ a : E3, ((K (a - y) j * dR j φ a : ℝ) : ℂ) =
        ((∫ a : E3, K (a - y) j * dR j φ a : ℝ) : ℂ) from integral_ofReal]; congr 1
    simpa [add_sub_cancel_left] using (integral_add_left_eq_self
      (fun z : E3 ↦ K (z - y) j * dR j φ z) y).symm
  have hcoord (j : Fin 3) : ∫ x : E3, newtonDivPot g x j * (dR j φ x : ℂ) =
      ∫ y : E3, g y * ((∫ z : E3, K z j * dR j φ (y + z) : ℝ) : ℂ) := by
    rw [show ∫ x : E3, newtonDivPot g x j * (dR j φ x : ℂ) =
        ∫ x : E3, ∫ y : E3, (K (x - y) j : ℂ) * g y * (dR j φ x : ℂ) from
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [newtonDivPot_apply, ← integral_mul_const]),
      integral_integral_swap (hint_prod j)]
    exact integral_congr_ae (Eventually.of_forall (hinner j))
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_prod j).integral_prod_left.congr
    (Eventually.of_forall fun x ↦ by dsimp only; rw [newtonDivPot_apply, ← integral_mul_const])]
  simp_rw [hcoord]
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    (hint_prod j).integral_prod_right.congr (Eventually.of_forall (hinner j)), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← integral_finsetSum Finset.univ fun j _ ↦
      integrable_K_mul_cc (hφ.partialDerivReal j).1 (hφ.partialDerivReal j).2.1.continuous y j,
    integral_K_dot_grad hφ y, Complex.ofReal_neg, mul_neg]

/-- Whole-space $L^q(\mathbb{R}^3)$ boundedness and distributional divergence for `newtonDivPot`. -/
theorem newtonDivPot_props_wholeSpace {q R₀ : ℝ} (hq : 1 < q) (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Euclid3 → ℂ),
      MemLp g (ENNReal.ofReal q) (volume : Measure Euclid3) →
      (∀ x : Euclid3, x ∉ ball 0 R₀ → g x = 0) →
      ∫ x : Euclid3, g x = 0 →
      MemLp (newtonDivPot g) (ENNReal.ofReal q) (volume : Measure Euclid3) ∧
      lpNorm (newtonDivPot g) (ENNReal.ofReal q) volume ≤
        C * lpNorm g (ENNReal.ofReal q) volume ∧
      HasDistributionalDiv Set.univ (newtonDivPot g) g := by
  let Cnear : ℝ := 3 * ∫ z in ball (0 : E3) (3 * R₀), ‖K z‖
  let Cfar : ℝ := 144 * ω₂⁻¹ * R₀ * (volume (ball (0 : E3) R₀)).toReal ^ (1 / qConj q) *
    (∫ x in (ball (0 : E3) (2 * R₀))ᶜ, ((‖x‖ ^ 3)⁻¹) ^ q) ^ (1 / q)
  have hCn : 0 ≤ Cnear := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hCf : 0 ≤ Cfar := by
    have := inv_nonneg.mpr ω₂_pos.le
    have : 0 ≤ ∫ x in (ball (0 : E3) (2 * R₀))ᶜ, ((‖x‖ ^ 3)⁻¹) ^ q :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    positivity
  refine ⟨Cnear + Cfar + 1, by linarith, fun g hg hsupp hmean ↦ ?_⟩
  let B2 : Set E3 := ball (0 : E3) (2 * R₀); let G := newtonDivPot g
  have hel : eLpNorm G (pQ q) volume ≤ ENNReal.ofReal (Cnear + Cfar) * eLpNorm g (pQ q) volume := by
    rw [show G = B2.indicator G + B2ᶜ.indicator G from
      funext fun x ↦ by ext j; by_cases hx : x ∈ B2 <;> simp [hx]]
    calc eLpNorm (B2.indicator G + B2ᶜ.indicator G) (pQ q) volume
        ≤ eLpNorm (B2.indicator G) (pQ q) volume + eLpNorm (B2ᶜ.indicator G) (pQ q) volume :=
          eLpNorm_add_le (ofReal_q_gt_one_dp hq).le
      _ = eLpNorm G (pQ q) (volume.restrict B2) + eLpNorm G (pQ q) (volume.restrict B2ᶜ) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
            eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.compl.nullMeasurableSet]
      _ ≤ ENNReal.ofReal Cnear * eLpNorm g (pQ q) volume +
            ENNReal.ofReal Cfar * eLpNorm g (pQ q) volume :=
          add_le_add (eLpNorm_newtonDivPot_near_le hq hg hsupp)
            (eLpNorm_newtonDivPot_far_le hq hR₀ hg hsupp hmean)
      _ = ENNReal.ofReal (Cnear + Cfar) * eLpNorm g (pQ q) volume := by
          rw [← add_mul, ← ENNReal.ofReal_add hCn hCf]
  refine ⟨memLp_iff.mpr (hel.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)),
    ?_, hasDistributionalDiv_wholeSpace hq hg hsupp⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hel
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg hCn hCf)] at h1
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm g (pQ q) volume)]

end KernelAndWholeSpace

/-! ### Section 3: Half-Space Reflection and Zero Normal Trace -/

section HalfSpaceZeroTrace

private abbrev H3 := halfSpace3
private abbrev rH := reflectHs3

private lemma evenExtHs_apply_dp (f : E3 → ℂ) (x : E3) :
    evenExtHs f x = if 0 < x 2 then f x else f (rH x) := rfl
private lemma volume_hyperplane_zero_dp : (volume : Measure E3) {x : E3 | x 2 = 0} = 0 :=
  Measure.addHaar_submodule volume
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).toLinearMap) fun htop ↦ by
      have h1 : (e3 2) 2 = 0 := by
        change e3 2 ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).toLinearMap
        rw [htop]; exact Submodule.mem_top
      simp [e3] at h1
private lemma ae_coord2_ne_zero_dp : ∀ᵐ x : E3 ∂volume, x 2 ≠ 0 := by
  rw [ae_iff]; simpa using volume_hyperplane_zero_dp
private lemma integral_univ_eq_hs_add_ref {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E3 → E} (hf : Integrable f (volume : Measure E3)) :
    ∫ x : E3, f x = (∫ x in H3, f x) + ∫ x in H3, f (rH x) := by
  let hsNeg : Set E3 := {x : E3 | x 2 < 0}
  have hmeasNeg : MeasurableSet hsNeg :=
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const).measurableSet
  have hunion : (H3 ∪ hsNeg : Set E3) =ᵐ[volume] Set.univ := by
    rw [ae_eq_set]; exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_halfSpace3_iff, hsNeg,
        mem_ofPred_eq, not_or, not_lt] at hx
      exact le_antisymm hx.1 hx.2) volume_hyperplane_zero_dp⟩
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion, setIntegral_union
    (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr ((mem_halfSpace3_iff x).mp h1).le h2)
    hmeasNeg hf.integrableOn hf.integrableOn]
  congr 1
  have hmp : MeasurePreserving rH (volume.restrict H3) (volume.restrict hsNeg) := by
    simpa [show rH ⁻¹' hsNeg = H3 by
      ext x; simp [H3, rH, hsNeg, mem_halfSpace3_iff, reflectHs3_apply]] using
      rH.measurePreserving.restrict_preimage hmeasNeg
  exact (hmp.integral_comp' (f := rH.toHomeomorph.toMeasurableEquiv) (g := f)).symm
private lemma K_rH (z : E3) (j : Fin 3) :
    K (rH z) j = (if j = 2 then (-1 : ℝ) else 1) * K z j := by
  rw [K, newtonDivKernel_apply, newtonDivKernel_apply, rH.norm_map, reflectHs3_apply]
  fin_cases j <;> simp
private lemma dR_comp_rH {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : Fin 3) (x : E3) :
    dR k (φ ∘ rH) x = (if k = 2 then (-1 : ℝ) else 1) * dR k φ (rH x) := by
  have hc := (hφ.differentiable (by simp) (rH x)).hasFDerivAt.comp x
    rH.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [dR, partialDerivReal_apply, partialDerivReal_apply, hc.fderiv, ContinuousLinearMap.comp_apply]
  have he : rH (e3 k) = (if k = 2 then (-1 : ℝ) else 1) • e3 k := by
    ext j; fin_cases k <;> fin_cases j <;> simp [e3, rH, reflectHs3_apply]
  change (fderiv ℝ φ (rH x)) (rH (e3 k)) = _; rw [he, map_smul, smul_eq_mul]

private lemma integral_K_dot_grad_hs {φ : E3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    {y : E3} (hy : y ∈ H3) :
    ∫ x in H3, (∑ j : Fin 3, (K (x - y) j + K (x - rH y) j) * dR j φ x) = -φ y := by
  have hy0 : 0 < y 2 := (mem_halfSpace3_iff y).mp hy
  let ψ : E3 → ℝ := φ ∘ rH
  have hψ : IsSmoothCompactSupportedOn Set.univ ψ :=
    ⟨hφ.1.comp_homeomorph rH.toHomeomorph, hφ.2.1.comp rH.toContinuousLinearEquiv.contDiff,
      subset_univ _⟩
  obtain ⟨Rφ, hRφ0, hRφ⟩ := exists_tsupport_ball_pos hφ.1
  have hRψ : tsupport ψ ⊆ ball (0 : E3) Rφ := fun x hx ↦ by
    simpa [mem_ball_zero_iff, rH.norm_map] using
      hRφ (tsupport_comp_subset_preimage φ rH.continuous hx)
  let S : Set E3 := {z : E3 | 0 < (y + z) 2}
  have hS_m : MeasurableSet S := (isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      (continuous_const.add continuous_id))).measurableSet
  let F₁ (z : E3) : ℝ := ∑ j : Fin 3, K z j * dR j φ (y + z)
  let F₂ (z : E3) : ℝ := ∑ j : Fin 3, K z j * dR j ψ (y + z)
  let F (z : E3) : ℝ := S.indicator F₁ z + Sᶜ.indicator F₂ z
  have hF_in {z : E3} (hz : z ∈ S) : F z = F₁ z := by
    simp [F, indicator_of_mem hz, indicator_of_notMem (by simp [hz] : z ∉ Sᶜ)]
  have hF_out {z : E3} (hz : z ∉ S) : F z = F₂ z := by
    simp [F, indicator_of_notMem hz, indicator_of_mem (show z ∈ Sᶜ from hz)]
  have hF_int : Integrable F volume :=
    ((integrable_finsetSum Finset.univ fun j _ ↦ integrable_K_mul_cc
      (hφ.partialDerivReal j).1 (hφ.partialDerivReal j).2.1.continuous y j).indicator hS_m).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ integrable_K_mul_cc
        (hψ.partialDerivReal j).1 (hψ.partialDerivReal j).2.1.continuous y j).indicator hS_m.compl)
  have hF_eval : ∫ z : E3, F z = -φ y := by
    rw [integral_E3_sphere_radial hF_int]
    have hinner (u : sphere (0 : E3) 1) :
        ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • u.1) = ω₂⁻¹ * (-φ y) := by
      obtain ⟨hφz, hφdz⟩ := ray_eq_zero_of_ball hRφ0 hRφ y u
      obtain ⟨hψz, hψdz⟩ := ray_eq_zero_of_ball hRφ0 hRψ y u
      by_cases hu2 : 0 ≤ u.1 2
      · have hF_pos (r : ℝ) (hr : 0 < r) :
            r ^ 2 * F (r • u.1) = ω₂⁻¹ * deriv (fun s : ℝ ↦ φ (y + s • u.1)) r := by
          rw [hF_in (by change 0 < y 2 + r * u.1 2; nlinarith)]
          exact radial_K_dot_grad hφ.2.1 y u hr
        rw [setIntegral_congr_fun measurableSet_Ioi hF_pos,
          setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s := Ioc (0 : ℝ) (‖y‖ + Rφ + 1))
            measurableSet_Ioi.nullMeasurableSet (fun _ h ↦ h.1) (Eventually.of_forall fun r hr ↦ by
              simp [hφdz r (lt_of_not_ge fun hle ↦ hr.2 ⟨hr.1, hle⟩)]),
          integral_const_mul, integral_ray_deriv_eq_sub hφ.2.1 y u.1 (by positivity),
          hφz _ le_rfl]; simp
      · push Not at hu2
        let r₀ : ℝ := -y 2 / u.1 2
        have hr₀_pos : 0 < r₀ := div_pos_of_neg_of_neg (by linarith) hu2
        let T : ℝ := max (‖y‖ + Rφ + 1) (r₀ + 1)
        have hr₀_lt : r₀ < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hpos_lt (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) r₀) :
            r ^ 2 * F (r • u.1) = ω₂⁻¹ * deriv (fun s : ℝ ↦ φ (y + s • u.1)) r := by
          rw [hF_in (by change 0 < y 2 + r * u.1 2
                        have := (lt_div_iff_of_neg hu2).mp hr.2; linarith)]
          exact radial_K_dot_grad hφ.2.1 y u hr.1
        have hneg_gt (r : ℝ) (hr : r₀ < r) :
            r ^ 2 * F (r • u.1) = ω₂⁻¹ * deriv (fun s : ℝ ↦ ψ (y + s • u.1)) r := by
          rw [hF_out (by change ¬(0 < y 2 + r * u.1 2)
                         have := (div_lt_iff_of_neg hu2).mp hr; linarith)]
          exact radial_K_dot_grad hψ.2.1 y u (hr₀_pos.trans hr)
        have hion {η : E3 → ℝ} (hη : ContDiff ℝ ∞ η) {a b : ℝ} (heq : ∀ r ∈ Ioo a b,
            r ^ 2 * F (r • u.1) = ω₂⁻¹ * deriv (fun s : ℝ ↦ η (y + s • u.1)) r) :
            IntegrableOn (fun r : ℝ ↦ r ^ 2 * F (r • u.1)) (Ioc a b) volume :=
          (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp ((continuous_const.mul
            (continuous_ray_deriv hη y u.1)).integrableOn_Ioc.mono_set
              Ioo_subset_Ioc_self |>.congr_fun (fun r hr ↦ (heq r hr).symm) measurableSet_Ioo)
        rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s := Ioc (0 : ℝ) T)
            measurableSet_Ioi.nullMeasurableSet (fun _ h ↦ h.1) (Eventually.of_forall fun r hr ↦ by
              have hgt : T < r := lt_of_not_ge fun hle ↦ hr.2 ⟨hr.1, hle⟩
              rw [hneg_gt r (hr₀_lt.trans hgt), hψdz r ((le_max_left _ _).trans_lt hgt), mul_zero]),
          ← Ioc_union_Ioc_eq_Ioc hr₀_pos.le hr₀_lt.le,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
            measurableSet_Ioc (hion hφ.2.1 hpos_lt) (hion hψ.2.1 fun r hr ↦ hneg_gt r hr.1),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          setIntegral_congr_fun measurableSet_Ioo hpos_lt,
          setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hneg_gt r hr.1,
          setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
          integral_const_mul, integral_const_mul, integral_ray_deriv_eq_sub hφ.2.1 y u.1 hr₀_pos.le,
          integral_ray_deriv_eq_sub hψ.2.1 y u.1 hr₀_lt.le, hψz T (le_max_left _ _)]
        have h2 : (y + r₀ • u.1) 2 = 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, r₀]; field_simp [hu2.ne]; ring
        have hfix : rH (y + r₀ • u.1) = y + r₀ • u.1 := by
          ext j; simp only [rH, reflectHs3_apply]; split_ifs with h; · subst h; linarith [h2]
          · rfl
        simp [ψ, hfix]; ring
    simp_rw [hinner]
    rw [integral_const, smul_eq_mul, ← sphereArea3, ← mul_assoc,
      mul_inv_cancel₀ ω₂_pos.ne', one_mul]
  rw [← hF_eval, ← integral_sub_right_eq_self F y,
    integral_univ_eq_hs_add_ref (hF_int.comp_sub_right y)]
  have h1 : ∫ x in H3, F (x - y) = ∫ x in H3, ∑ j : Fin 3, K (x - y) j * dR j φ x :=
    setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ by
      rw [hF_in (by simpa [S] using (mem_halfSpace3_iff x).mp hx)]; simp [F₁]
  have h2 : ∫ x in H3, F (rH x - y) = ∫ x in H3, ∑ j : Fin 3, K (x - rH y) j * dR j φ x :=
    setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ by
      rw [hF_out (by
        simp only [S, mem_ofPred_eq, add_sub_cancel, rH, reflectHs3_apply, ↓reduceIte, not_lt]
        linarith [(mem_halfSpace3_iff x).mp hx])]
      simp only [F₂, add_sub_cancel]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show rH x - y = rH (x - rH y) by rw [map_sub, reflectHs3_invol], K_rH,
        dR_comp_rH hφ.2.1 j, reflectHs3_invol]; fin_cases j <;> simp
  have hi (w : E3) : IntegrableOn (fun x : E3 ↦ ∑ j : Fin 3, K (x - w) j * dR j φ x) H3 volume :=
    (integrable_finsetSum Finset.univ fun j _ ↦ ((integrable_K_mul_cc (hφ.partialDerivReal j).1
      (hφ.partialDerivReal j).2.1.continuous w j).comp_sub_right w).congr
      (Eventually.of_forall fun x ↦ by simp)).integrableOn
  rw [h1, h2, ← integral_add (hi y) (hi (rH y))]
  exact setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Half-space $L^q(\mathbb{R}^3_+)$ boundedness and zero normal trace divergence for
`newtonDivPot (evenExtHs g)`. -/
theorem newtonDivPot_evenExtHs_props {q R₀ : ℝ} (hq : 1 < q) (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Euclid3 → ℂ),
      MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3) →
      (∀ x ∈ halfSpace3, x ∉ ball 0 R₀ → g x = 0) →
      ∫ x in halfSpace3, g x = 0 →
      MemLp (newtonDivPot (evenExtHs g)) (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
      lpNorm (newtonDivPot (evenExtHs g)) (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
        C * lpNorm g (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
      HasDivWithZeroNormalTraceOnHalfSpace (newtonDivPot (evenExtHs g)) g := by
  obtain ⟨C₁, hC₁_pos, hwhole⟩ := newtonDivPot_props_wholeSpace hq hR₀
  refine ⟨2 * C₁, by positivity, fun g hg hsupp hmean ↦ ?_⟩
  obtain ⟨hge_mem, hge_norm⟩ := memLp_evenExtHs hq hg
  let ge₀ : E3 → ℂ := (ball (0 : E3) R₀).indicator (evenExtHs g)
  have hge₀_hs (x : E3) (hx : x ∈ H3) : ge₀ x = g x := by
    by_cases hB : x ∈ ball (0 : E3) R₀
    · simp [ge₀, hB, evenExtHs_of_pos g ((mem_halfSpace3_iff x).mp hx)]
    · simp [ge₀, hB, hsupp x hx hB]
  have hge₀_ref (x : E3) (hx : x ∈ H3) : ge₀ (rH x) = g x := by
    have hRB : rH x ∈ ball (0 : E3) R₀ ↔ x ∈ ball (0 : E3) R₀ := by simp [rH.norm_map]
    by_cases hB : x ∈ ball (0 : E3) R₀
    · simp [ge₀, hRB.mpr hB, evenExtHs_apply_dp, rH, reflectHs3_apply, reflectHs3_invol,
        not_lt.mpr (neg_nonpos.mpr ((mem_halfSpace3_iff x).mp hx).le)]
    · simp [ge₀, mt hRB.mp hB, hsupp x hx hB]
  have hae_ge : ge₀ =ᵐ[volume] evenExtHs g := ae_coord2_ne_zero_dp.mono fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have h1 := hge₀_ref (rH x) (by rw [mem_halfSpace3_iff, rH, reflectHs3_apply]; simp [hlt])
      rw [reflectHs3_invol] at h1; rw [h1, evenExtHs_apply_dp]; simp [not_lt.mpr hlt.le]
    · rw [hge₀_hs x ((mem_halfSpace3_iff x).mpr hgt), evenExtHs_of_pos g hgt]
  have hge₀_mem : MemLp ge₀ (pQ q) volume := hge_mem.ae_eq hae_ge.symm
  have hge₀_supp : ∀ x : E3, x ∉ ball (0 : E3) R₀ → ge₀ x = 0 := fun _ hx ↦ indicator_of_notMem hx _
  have hge₀_mean : ∫ x : E3, ge₀ x = 0 := by
    rw [integral_univ_eq_hs_add_ref (integrable_of_memLp_supp_ball hq hge₀_mem hge₀_supp).1,
      setIntegral_congr_fun measurableSet_halfSpace3 hge₀_hs,
      setIntegral_congr_fun measurableSet_halfSpace3 hge₀_ref, hmean, add_zero]
  have hpot_eq : newtonDivPot (evenExtHs g) = newtonDivPot ge₀ := funext fun x ↦ by
    ext j; exact integral_congr_ae (hae_ge.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  obtain ⟨hG_mem, hG_norm, _⟩ := hwhole ge₀ hge₀_mem hge₀_supp hge₀_mean
  rw [← hpot_eq] at hG_mem hG_norm
  have hG_hs_norm : lpNorm (newtonDivPot (evenExtHs g)) (pQ q) (volume.restrict H3) ≤
      2 * C₁ * lpNorm g (pQ q) (volume.restrict H3) := by
    rw [show lpNorm ge₀ (pQ q) volume = lpNorm (evenExtHs g) (pQ q) volume by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae hae_ge]] at hG_norm
    calc lpNorm (newtonDivPot (evenExtHs g)) (pQ q) (volume.restrict H3)
        ≤ lpNorm (newtonDivPot (evenExtHs g)) (pQ q) volume :=
          lpNorm_mono_measure_dp Measure.restrict_le_self hG_mem
      _ ≤ C₁ * lpNorm (evenExtHs g) (pQ q) volume := hG_norm
      _ ≤ C₁ * (2 * lpNorm g (pQ q) (volume.restrict H3)) :=
          mul_le_mul_of_nonneg_left hge_norm hC₁_pos.le
      _ = 2 * C₁ * lpNorm g (pQ q) (volume.restrict H3) := by ring
  refine ⟨hG_mem.mono_measure Measure.restrict_le_self, hG_hs_norm, fun φ hφ ↦ ?_⟩
  have hint_prod (j : Fin 3) :
      Integrable (fun p : E3 × E3 ↦ (K (p.1 - p.2) j : ℂ) * ge₀ p.2 * (dR j φ p.1 : ℂ))
        ((volume.restrict H3).prod volume) :=
    (integrable_prod_K_mul hq hge₀_mem hge₀_supp
      ((hφ.partialDerivReal j).1.comp_left Complex.ofReal_zero)
      (Complex.continuous_ofReal.comp (hφ.partialDerivReal j).2.1.continuous) j).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hi_real (j : Fin 3) (w : E3) :
      IntegrableOn (fun x : E3 ↦ K (x - w) j * dR j φ x) H3 volume :=
    (((integrable_K_mul_cc (hφ.partialDerivReal j).1
      (hφ.partialDerivReal j).2.1.continuous w j).comp_sub_right w).congr
      (Eventually.of_forall fun x ↦ by simp)).integrableOn
  have hcomb (j : Fin 3) (y : E3) (hy : y ∈ H3) :
      (∫ x in H3, (K (x - y) j : ℂ) * ge₀ y * (dR j φ x : ℂ)) +
        (∫ x in H3, (K (x - rH y) j : ℂ) * ge₀ (rH y) * (dR j φ x : ℂ)) =
        g y * ((∫ x in H3, (K (x - y) j + K (x - rH y) j) * dR j φ x : ℝ) : ℂ) := by
    have hpull (w : E3) : ∫ x in H3, (K (x - w) j : ℂ) * g y * (dR j φ x : ℂ) =
        g y * ((∫ x in H3, K (x - w) j * dR j φ x : ℝ) : ℂ) := by
      rw [show (fun x : E3 ↦ (K (x - w) j : ℂ) * g y * (dR j φ x : ℂ)) =
          fun x ↦ g y * ((K (x - w) j * dR j φ x : ℝ) : ℂ) from
            funext fun _ ↦ by rw [Complex.ofReal_mul]; ring,
        integral_const_mul]; congr 1; exact integral_ofReal
    rw [hge₀_hs y hy, hge₀_ref y hy, hpull y, hpull (rH y), ← mul_add, ← Complex.ofReal_add,
      ← integral_add (hi_real j y) (hi_real j (rH y))]
    congr 2; exact setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ by ring
  have h1_int (j : Fin 3) : IntegrableOn (fun y : E3 ↦
      ∫ x in H3, (K (x - y) j : ℂ) * ge₀ y * (dR j φ x : ℂ)) H3 volume :=
    (hint_prod j).integral_prod_right.integrableOn
  have h2_int (j : Fin 3) : IntegrableOn (fun y : E3 ↦
      ∫ x in H3, (K (x - rH y) j : ℂ) * ge₀ (rH y) * (dR j φ x : ℂ)) H3 volume :=
    ((rH.measurePreserving.integrable_comp_emb rH.toHomeomorph.measurableEmbedding).mpr
      (hint_prod j).integral_prod_right).integrableOn
  have hcoord (j : Fin 3) : ∫ x in H3, newtonDivPot ge₀ x j * (dR j φ x : ℂ) =
      ∫ y in H3, g y * ((∫ x in H3, (K (x - y) j + K (x - rH y) j) * dR j φ x : ℝ) : ℂ) := by
    rw [show ∫ x in H3, newtonDivPot ge₀ x j * (dR j φ x : ℂ) =
        ∫ x in H3, ∫ y : E3, (K (x - y) j : ℂ) * ge₀ y * (dR j φ x : ℂ) from
        setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ by
          rw [newtonDivPot_apply, ← integral_mul_const],
      integral_integral_swap (hint_prod j),
      integral_univ_eq_hs_add_ref (hint_prod j).integral_prod_right,
      ← integral_add (h1_int j) (h2_int j)]
    exact setIntegral_congr_fun measurableSet_halfSpace3 (hcomb j)
  rw [hpot_eq, integral_finsetSum Finset.univ fun j _ ↦ (hint_prod j).integral_prod_left.congr
    (Eventually.of_forall fun x ↦ by dsimp only; rw [newtonDivPot_apply, ← integral_mul_const])]
  simp_rw [hcoord]
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    ((h1_int j).add (h2_int j)).congr_fun (hcomb j) measurableSet_halfSpace3, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_halfSpace3 fun y hy ↦ ?_
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← integral_finsetSum Finset.univ fun j _ ↦
      ((hi_real j y).add (hi_real j (rH y))).congr_fun (fun _ _ ↦ by simp; ring)
        measurableSet_halfSpace3,
    integral_K_dot_grad_hs hφ hy, Complex.ofReal_neg, mul_neg]

end HalfSpaceZeroTrace

/-! ### Section 4: Dual $W^{-1,q}$ Estimate via Riesz–Hessian and Poincaré–Wirtinger -/

section DualBoundWholeSpace

private lemma integral_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E3 → E} (hcs : HasCompactSupport f) (hcd : ContDiff ℝ 1 f) (v : E3) :
    ∫ x : E3, fderiv ℝ f x v = 0 := by
  obtain ⟨R, _, hR'⟩ := exists_tsupport_ball_pos hcs
  have hcd_fd : Continuous (fderiv ℝ f) := hcd.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous hcd_fd
  let bd : E3 → ℝ := (ball (0 : E3) (R + ‖v‖)).indicator fun _ ↦ M * ‖v‖
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E3))
    (F := fun (t : ℝ) (x : E3) ↦ f (x + t • v))
    (F' := fun (t : ℝ) (x : E3) ↦ fderiv ℝ f (x + t • v) v)
    (bound := bd) (x₀ := (0 : ℝ)) (ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t ↦
      (hcd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa using hcd.continuous.integrable_of_hasCompactSupport hcs)
    ((hcd_fd.comp (continuous_id.add continuous_const)).clm_apply
      continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun x t ht ↦ by
      have ht1 : ‖t‖ < 1 := by simpa [mem_ball_zero_iff] using ht
      dsimp only [bd]; by_cases hx : x ∈ ball (0 : E3) (R + ‖v‖)
      · rw [indicator_of_mem hx]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
      · have hnot : x + t • v ∉ tsupport (fderiv ℝ f) := fun hm ↦ by
          have h1 : ‖x + t • v‖ < R := by
            simpa [mem_ball_zero_iff] using hR' (tsupport_fderiv_subset ℝ hm)
          have h2 : R + ‖v‖ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
          have h3 : ‖x‖ ≤ ‖x + t • v‖ + ‖t • v‖ := by
            simpa [add_sub_cancel_right] using norm_sub_le (x + t • v) (t • v)
          rw [norm_smul] at h3; nlinarith [norm_nonneg v]
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_apply, norm_zero, indicator_of_notMem hx])
    ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne))
    (Eventually.of_forall fun x t _ ↦
      (hcd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const v).const_add x))).2
  have h0 : HasDerivAt (fun t : ℝ ↦ ∫ x : E3, f (x + t • v)) 0 0 :=
    (funext fun t : ℝ ↦ integral_add_right_eq_self (μ := (volume : Measure E3)) f (t • v)) ▸
      hasDerivAt_const (0 : ℝ) (∫ x : E3, f x)
  simpa using hd_int.unique h0
private lemma dR_comm_dp {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (a b : Fin 3) :
    dR a (dR b φ) = dR b (dR a φ) := by
  rw [dR, ← multiIndexPartialDeriv_unitMultiIndex, ← multiIndexPartialDeriv_unitMultiIndex,
    ← multiIndexPartialDeriv_add _ _ hφ, add_comm, multiIndexPartialDeriv_add _ _ hφ,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]

private lemma newtonFundSol_ibp {η : E3 → ℝ} (hη : IsSmoothCompactSupportedOn Set.univ η)
    (w : E3) (k : Fin 3) :
    ∫ z : E3, (-(ω₂ * ‖z‖)⁻¹) * dR k η (w + z) = -∫ z : E3, K z k * η (w + z) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1); let u (n : ℕ) (z : E3) : ℝ := ‖z‖ ^ 2 + (ε n) ^ 2
  have hu_pos (n : ℕ) (z : E3) : 0 < u n z := by
    have : 0 < (ε n) ^ 2 := by dsimp only [ε]; positivity
    dsimp only [u]; positivity
  let Ereg (n : ℕ) (z : E3) : ℝ := -(ω₂ * Real.sqrt (u n z))⁻¹
  let Kreg (n : ℕ) (z : E3) : ℝ := (ω₂ * Real.sqrt (u n z) ^ 3)⁻¹ * z k
  have hu_cd (n : ℕ) : ContDiff ℝ ∞ (u n) := (contDiff_norm_sq ℝ).add contDiff_const
  have hE_cd (n : ℕ) : ContDiff ℝ 1 (Ereg n) :=
    (((contDiff_const.mul ((hu_cd n).sqrt fun z ↦ (hu_pos n z).ne')).inv
      fun z ↦ ne_of_gt (mul_pos ω₂_pos (Real.sqrt_pos.mpr (hu_pos n z)))).neg).of_le (by simp)
  have hE_fd (n : ℕ) (z : E3) : fderiv ℝ (Ereg n) z (e3 k) = Kreg n z := by
    have hsq_pos : 0 < Real.sqrt (u n z) := Real.sqrt_pos.mpr (hu_pos n z)
    have houter : HasDerivAt (fun t : ℝ ↦ -(ω₂ * Real.sqrt t)⁻¹)
        (2 * ω₂ * Real.sqrt (u n z) ^ 3)⁻¹ (u n z) := by
      convert (((Real.hasDerivAt_sqrt (hu_pos n z).ne').const_mul ω₂).inv
        (mul_pos ω₂_pos hsq_pos).ne').neg using 1
      field_simp [ω₂_pos.ne', hsq_pos.ne']
    have hu_fd : fderiv ℝ (u n) z (e3 k) = 2 * z k := by
      have hfg : HasFDerivAt (u n) (fderiv ℝ (fun x : E3 ↦ ⟪x, x⟫_ℝ) z) z := by
        rw [show u n = fun x : E3 ↦ ⟪x, x⟫_ℝ + (ε n) ^ 2 from funext fun x ↦ by simp [u]]
        exact (differentiableAt_id.inner ℝ differentiableAt_id).hasFDerivAt.add_const ((ε n) ^ 2)
      rw [hfg.fderiv, fderiv_inner_apply (𝕜 := ℝ) (f := fun x : E3 ↦ x) (g := fun x : E3 ↦ x)
          differentiableAt_id differentiableAt_id, fderiv_fun_id, ContinuousLinearMap.id_apply,
        real_inner_comm (e3 k) z, ← two_mul]
      congr 1; rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases k <;> simp [e3]
    have hcomp := houter.comp_hasFDerivAt z ((hu_cd n).differentiable (by simp) z).hasFDerivAt
    change (fderiv ℝ ((fun t : ℝ ↦ -(ω₂ * Real.sqrt t)⁻¹) ∘ u n) z) (e3 k) = Kreg n z
    rw [hcomp.fderiv, smul_apply, smul_eq_mul, hu_fd]
    dsimp only [Kreg]; field_simp [ω₂_pos.ne', hsq_pos.ne']
  have hpair (n : ℕ) : ∫ z : E3, (Kreg n z * η (w + z) + Ereg n z * dR k η (w + z)) = 0 := by
    have h0 := integral_fderiv_eq_zero
      ((hη.1.comp_homeomorph (Homeomorph.addLeft w)).mul_left (f := Ereg n))
      ((hE_cd n).mul ((hη.2.1.comp (contDiff_const.add contDiff_id)).of_le (by simp))) (e3 k)
    refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).symm.trans h0
    have hfd := ((hE_cd n).differentiable one_ne_zero z).hasFDerivAt.fun_mul
      ((hη.2.1.differentiable (by simp) (w + z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_add w))
    change (fderiv ℝ (fun x ↦ Ereg n x * (η ∘ (w + ·)) x) z) (e3 k) = _
    rw [hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← partialDerivReal_apply,
      hE_fd n z]
    dsimp only [Function.comp_apply]; ring
  obtain ⟨R', _, hR'⟩ := exists_tsupport_ball_pos hη.1
  have hηk := hη.partialDerivReal k
  have hsub_pk : tsupport (dR k η) ⊆ ball (0 : E3) R' :=
    (closure_mono fun x hx ↦ Function.mem_support.mpr fun h0 ↦ Function.mem_support.mp hx
      (by rw [dR, partialDerivReal_apply, h0]; simp)).trans ((tsupport_fderiv_subset ℝ).trans hR')
  obtain ⟨M0, hM0⟩ := hη.1.exists_bound_of_continuous hη.2.1.continuous
  obtain ⟨M1, hM1⟩ := hηk.1.exists_bound_of_continuous hηk.2.1.continuous
  have hne0 : ∀ᵐ z : E3 ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have hsqrt_tend (z : E3) : Tendsto (fun n : ℕ ↦ Real.sqrt (u n z)) atTop (𝓝 ‖z‖) := by
    have hu_t : Tendsto (fun n : ℕ ↦ u n z) atTop (𝓝 (‖z‖ ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
    have h2 := (Real.continuous_sqrt.tendsto _).comp hu_t
    rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg z)] at h2
  have hsq_ge (n : ℕ) (z : E3) : ‖z‖ ≤ Real.sqrt (u n z) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (by dsimp only [u]; linarith [sq_nonneg (ε n)])
  let Bw : Set E3 := ball (0 : E3) (‖w‖ + R')
  let bdE : E3 → ℝ := Bw.indicator fun z ↦ max M1 0 * (ω₂ * ‖z‖)⁻¹
  have hbdE_int : Integrable bdE volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((integrableOn_inv_norm_ball (‖w‖ + R')).const_mul _)
  have hbdE_le (z : E3) : ‖(-(ω₂ * ‖z‖)⁻¹) * dR k η (w + z)‖ ≤ bdE z := by
    dsimp only [bdE]; by_cases hB : z ∈ Bw
    · rw [indicator_of_mem hB, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr (mul_nonneg ω₂_pos.le (norm_nonneg z))), mul_comm (max M1 0)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using (hM1 (w + z)).trans (le_max_left M1 0))
        (by have := ω₂_pos.le; positivity)
    · rw [image_eq_zero_of_notMem_tsupport (add_notMem_of_ball hsub_pk le_rfl hB), mul_zero,
        norm_zero, indicator_of_notMem hB]
  have htend : Tendsto (fun n : ℕ ↦ ∫ z : E3, (Kreg n z * η (w + z) + Ereg n z * dR k η (w + z)))
      atTop (𝓝 (∫ z : E3, (K z k * η (w + z) + (-(ω₂ * ‖z‖)⁻¹) * dR k η (w + z)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ Bw.indicator (fun z ↦ max M0 0 * ‖K z‖) z + bdE z) (fun n ↦
      ((((hE_cd n).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.congr (hE_fd n)
        |>.mul (hη.2.1.continuous.comp (continuous_const.add continuous_id))).add
        ((hE_cd n).continuous.mul
          (hηk.2.1.continuous.comp (continuous_const.add continuous_id)))).aestronglyMeasurable)
      (((integrable_indicator_iff measurableSet_ball).mpr
        ((integrableOn_norm_K_ball (‖w‖ + R')).const_mul _)).add hbdE_int)
      (fun n ↦ hne0.mono fun z hz ↦ ?_) (hne0.mono fun z hz ↦ ?_)
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hB : z ∈ Bw
        · rw [indicator_of_mem hB, Real.norm_eq_abs, abs_mul, mul_comm (max M0 0)]
          have hK_le : |Kreg n z| ≤ ‖K z‖ := by
            dsimp only [Kreg]; rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ω₂_pos
              (pow_pos (Real.sqrt_pos.mpr (hu_pos n z)) 3))), norm_K]
            exact (mul_le_mul (inv_anti₀ (mul_pos ω₂_pos (pow_pos hnz 3))
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg z) (hsq_ge n z) 3) ω₂_pos.le))
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k) (abs_nonneg _)
              (by have := ω₂_pos.le; positivity)).trans_eq (by field_simp [ω₂_pos.ne', hnz.ne'])
          exact mul_le_mul hK_le
            (by simpa only [Real.norm_eq_abs] using (hM0 (w + z)).trans (le_max_left M0 0))
            (abs_nonneg _) (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport (add_notMem_of_ball hR' le_rfl hB), mul_zero,
            norm_zero, indicator_of_notMem hB]
      · refine (le_trans ?_ (hbdE_le z)); rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); dsimp only [Ereg]
        rw [abs_neg, abs_neg, abs_of_pos (inv_pos.mpr (mul_pos ω₂_pos
            (Real.sqrt_pos.mpr (hu_pos n z)))), abs_of_pos (inv_pos.mpr (mul_pos ω₂_pos hnz))]
        exact inv_anti₀ (mul_pos ω₂_pos hnz) (mul_le_mul_of_nonneg_left (hsq_ge n z) ω₂_pos.le)
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h1 := ((tendsto_const_nhds.mul ((hsqrt_tend z).pow 3)).inv₀
        (mul_pos ω₂_pos (pow_pos hnz 3)).ne').mul (tendsto_const_nhds (x := z k))
      have h2 := ((tendsto_const_nhds.mul (hsqrt_tend z)).inv₀ (mul_pos ω₂_pos hnz).ne').neg
      exact (h1.mul tendsto_const_nhds).add (h2.mul tendsto_const_nhds)
  have hsum0 := tendsto_nhds_unique htend (by simpa only [hpair] using tendsto_const_nhds)
  have hE_int : Integrable (fun z : E3 ↦ (-(ω₂ * ‖z‖)⁻¹) * dR k η (w + z)) volume :=
    hbdE_int.mono'
      (((measurable_const.mul continuous_norm.measurable).inv.neg).aestronglyMeasurable.mul
        (hηk.2.1.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall hbdE_le)
  rw [integral_add (integrable_K_mul_cc hη.1 hη.2.1.continuous w k) hE_int] at hsum0; linarith
private lemma integral_K_laplacian {χ : E3 → ℝ} (hχ : IsSmoothCompactSupportedOn Set.univ χ)
    (w : E3) (j : Fin 3) : ∑ k : Fin 3, ∫ z : E3, K z j * dR k (dR k χ) (w + z) = -dR j χ w := by
  have hterm (k : Fin 3) :
      ∫ z : E3, K z j * dR k (dR k χ) (w + z) = ∫ z : E3, K z k * dR k (dR j χ) (w + z) := by
    have h1 := newtonFundSol_ibp ((hχ.partialDerivReal k).partialDerivReal k) w j
    have h2 := newtonFundSol_ibp ((hχ.partialDerivReal j).partialDerivReal k) w k
    rw [dR_comm_dp (hχ.partialDerivReal k).2.1 j k, dR_comm_dp hχ.2.1 j k] at h1; linarith
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun k _ ↦
    integrable_K_mul_cc ((hχ.partialDerivReal j).partialDerivReal k).1
      ((hχ.partialDerivReal j).partialDerivReal k).2.1.continuous w k]
  exact integral_K_dot_grad (hχ.partialDerivReal j) w

private lemma contDiff_one_dualPot {ψ : E3 → ℂ} (hψ_cs : HasCompactSupport ψ)
    (hψ_cd : ContDiff ℝ ∞ ψ) (j : Fin 3) :
    let Φ (y : E3) : ℂ := ∫ z : E3, (K z j : ℂ) * ψ (y + z)
    ContDiff ℝ 1 Φ ∧ ∀ (y : E3) (m : Fin 3),
      fderiv ℝ Φ y (e3 m) = ∫ z : E3, (K z j : ℂ) * fderiv ℝ ψ (y + z) (e3 m) := by
  intro Φ; obtain ⟨R', _, hR'⟩ := exists_tsupport_ball_pos hψ_cs
  have hfd_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv (by simp)
  obtain ⟨M0, hM0⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
  obtain ⟨M1, hM1⟩ := (hψ_cs.fderiv ℝ).exists_bound_of_continuous hfd_cont
  let M0' := max M0 0; let M1' := max M1 0
  let F (y z : E3) : ℂ := (K z j : ℂ) * ψ (y + z)
  let F' (y z : E3) : E3 →L[ℝ] ℂ := (K z j : ℂ) • fderiv ℝ ψ (y + z)
  have hK_m : AEStronglyMeasurable (fun z : E3 ↦ (K z j : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ)
      j).measurable.comp measurable_K)).aestronglyMeasurable
  have hF_m (y : E3) : AEStronglyMeasurable (F y) volume :=
    hK_m.mul (hψ_cd.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hF'_m (y : E3) : AEStronglyMeasurable (F' y) volume :=
    hK_m.smul (hfd_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hloc (y₀ : E3) : HasFDerivAt Φ (∫ z : E3, F' y₀ z) y₀ ∧
      Integrable (F' y₀) volume ∧ ContinuousAt (fun y ↦ ∫ z : E3, F' y z) y₀ := by
    let Rloc : ℝ := ‖y₀‖ + 1 + R'; let Br := ball (0 : E3) Rloc
    let bd (C : ℝ) : E3 → ℝ := Br.indicator fun z ↦ C * ‖K z‖
    have hbd_int (C : ℝ) : Integrable (bd C) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        ((integrableOn_norm_K_ball Rloc).const_mul _)
    have hnot_ts (y z : E3) (hy : y ∈ ball y₀ 1) (hz : z ∉ Br) : y + z ∉ tsupport ψ :=
      add_notMem_of_ball hR' (by
        have : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        linarith [norm_le_norm_sub_add y y₀]) hz
    have hF_int : Integrable (F y₀) volume :=
      (hbd_int M0').mono' (hF_m y₀) (Eventually.of_forall fun z ↦ by
        dsimp only [F, bd]; by_cases hz : z ∈ Br
        · rw [indicator_of_mem hz, norm_mul, Complex.norm_real, mul_comm M0']
          exact mul_le_mul (abs_K_coord_le z j) ((hM0 _).trans (le_max_left _ _))
            (norm_nonneg _) (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport (hnot_ts y₀ z (mem_ball_self one_pos) hz),
            mul_zero, norm_zero, indicator_of_notMem hz])
    have hF'_bd (y : E3) (hy : y ∈ ball y₀ 1) (z : E3) : ‖F' y z‖ ≤ bd M1' z := by
      dsimp only [F', bd]; by_cases hz : z ∈ Br
      · rw [indicator_of_mem hz, norm_smul, Complex.norm_real, mul_comm M1']
        exact mul_le_mul (abs_K_coord_le z j) ((hM1 _).trans (le_max_left _ _))
          (norm_nonneg _) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport
            (fun hm ↦ hnot_ts y z hy hz (tsupport_fderiv_subset _ hm)),
          smul_zero, norm_zero, indicator_of_notMem hz]
    exact ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') (bound := bd M1')
        (ball_mem_nhds y₀ one_pos) (Eventually.of_forall hF_m) hF_int (hF'_m y₀)
        (Eventually.of_forall fun z y hy ↦ hF'_bd y hy z) (hbd_int M1')
        (Eventually.of_forall fun z y _ ↦ (((hψ_cd.differentiable (by simp) _).hasFDerivAt.comp y
          ((hasFDerivAt_id y).add_const z)).const_mul (K z j : ℂ))),
      (hbd_int M1').mono' (hF'_m y₀) (Eventually.of_forall (hF'_bd y₀ (mem_ball_self one_pos))),
      continuousAt_of_dominated (Eventually.of_forall hF'_m)
        (Filter.eventually_of_mem (ball_mem_nhds y₀ one_pos) fun y hy ↦
          Eventually.of_forall (hF'_bd y hy)) (hbd_int M1')
        (Eventually.of_forall fun z ↦ by dsimp only [F']; fun_prop)⟩
  have hfd_eq (y : E3) : fderiv ℝ Φ y = ∫ z : E3, F' y z := (hloc y).1.fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun y ↦ (hloc y).1.differentiableAt,
    continuous_iff_continuousAt.mpr fun y ↦
      (hloc y).2.2.congr (Eventually.of_forall fun x ↦ (hfd_eq x).symm)⟩, fun y m ↦ ?_⟩
  rw [hfd_eq y]
  simpa [F'] using ((ContinuousLinearMap.apply ℝ ℂ (e3 m)).integral_comp_comm (hloc y).2.1).symm

private lemma fderiv_dualPot_ae_eq_neg_rieszHess {q' : ℝ} (hq' : 1 < q') [Fact (1 ≤ pQ q')]
    {ψ : E3 → ℂ} (hψ_cs : HasCompactSupport ψ) (hψ_cd : ContDiff ℝ ∞ ψ) (j m : Fin 3) :
    let Φ (y : E3) : ℂ := ∫ z : E3, (K z j : ℂ) * ψ (y + z)
    let hψ_mem : MemLp ψ (pQ q') volume := hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs
    (fun y ↦ fderiv ℝ Φ y (e3 m)) =ᵐ[volume] fun y ↦ -(wholeSpaceRieszHess
      (ofReal_q_gt_one_dp hq') ENNReal.ofReal_ne_top m j (hψ_mem.toLp ψ) y) := by
  intro Φ hψ_mem; have hΦ := contDiff_one_dualPot hψ_cs hψ_cd j
  let dψ (w : E3) : ℂ := fderiv ℝ ψ w (e3 m)
  have hdψ_cs : HasCompactSupport dψ :=
    HasCompactSupport.comp_left (g := fun L : E3 →L[ℝ] ℂ ↦ L (e3 m)) (hψ_cs.fderiv ℝ) (by simp)
  have hdψ_cont : Continuous dψ := (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ_mem : MemLp dψ (pQ q') volume := hdψ_cont.memLp_of_hasCompactSupport hdψ_cs
  obtain ⟨R', hR'0, hR'⟩ := exists_tsupport_ball_pos hdψ_cs
  have hdψ_supp (x : E3) (hx : x ∉ ball (0 : E3) R') : dψ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR' hm)
  have hdψ_mean : ∫ x : E3, dψ x = 0 := integral_fderiv_eq_zero hψ_cs (hψ_cd.of_le (by simp)) (e3 m)
  have hdΦ_neg (y : E3) : fderiv ℝ Φ y (e3 m) = -newtonDivPot dψ y j := by
    rw [hΦ.2 y m, newtonDivPot_apply, ← integral_neg,
      show (fun z ↦ (K z j : ℂ) * dψ (y + z)) = fun z ↦ (K (y + z - y) j : ℂ) * dψ (y + z) from
        funext fun z ↦ by simp [add_sub_cancel_left],
      integral_add_left_eq_self (fun w : E3 ↦ (K (w - y) j : ℂ) * dψ w) y]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    have hneg : K (w - y) j = -K (y - w) j := by rw [← neg_sub y w, K_neg]; rfl
    dsimp only; rw [hneg, Complex.ofReal_neg, neg_mul]
  obtain ⟨_, _, hwhole⟩ := newtonDivPot_props_wholeSpace hq' hR'0
  have hdΦ_mem : MemLp (fun y ↦ fderiv ℝ Φ y (e3 m)) (pQ q') volume := by
    rw [show (fun y ↦ fderiv ℝ Φ y (e3 m)) = fun y ↦ -newtonDivPot dψ y j from funext hdΦ_neg]
    exact (memLp_coord_dp (hwhole dψ hdψ_mem hdψ_supp hdψ_mean).1 j).neg
  let Rop := wholeSpaceRieszHess (ofReal_q_gt_one_dp hq') ENNReal.ofReal_ne_top
  let Rmj := Rop m j (hψ_mem.toLp ψ)
  have hharm : ∀ χ : E3 → ℝ, IsSmoothCompactSupportedOn Set.univ χ →
      ∫ y : E3, (fderiv ℝ Φ y (e3 m) + Rmj y) * ∑ k : Fin 3,
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) χ y : ℂ) = 0 := by
    intro χ hχ
    have hχj := hχ.partialDerivReal j
    have hχ2 (k : Fin 3) := (hχ.partialDerivReal k).partialDerivReal k
    let Δχ (y : E3) : ℂ := ∑ k : Fin 3,
      (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) χ y : ℂ)
    have hΔχ_eq (y : E3) : Δχ y = ∑ k : Fin 3, (dR k (dR k χ) y : ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [multiIndexPartialDeriv_add _ _ hχ.2.1, multiIndexPartialDeriv_unitMultiIndex,
          multiIndexPartialDeriv_unitMultiIndex]
    have hΔχ_sum : Δχ =
        fun y ↦ (dR 0 (dR 0 χ) y : ℂ) + (dR 1 (dR 1 χ) y : ℂ) + (dR 2 (dR 2 χ) y : ℂ) :=
      funext fun y ↦ by rw [hΔχ_eq, Fin.sum_univ_three, add_assoc]
    have hΔχ_cs : HasCompactSupport Δχ := hΔχ_sum ▸
      ((((hχ2 0).1.comp_left Complex.ofReal_zero).add
        ((hχ2 1).1.comp_left Complex.ofReal_zero)).add ((hχ2 2).1.comp_left Complex.ofReal_zero))
    have hΔχ_cont : Continuous Δχ := hΔχ_sum ▸
      ((Complex.continuous_ofReal.comp (hχ2 0).2.1.continuous).add
        (Complex.continuous_ofReal.comp (hχ2 1).2.1.continuous)).add
        (Complex.continuous_ofReal.comp (hχ2 2).2.1.continuous)
    have hΔχ_mem : MemLp Δχ (pQ (qConj q')) volume := hΔχ_cont.memLp_of_hasCompactSupport hΔχ_cs
    rw [show ∫ y : E3, (fderiv ℝ Φ y (e3 m) + Rmj y) * Δχ y =
        (∫ y : E3, fderiv ℝ Φ y (e3 m) * Δχ y) + ∫ y : E3, Rmj y * Δχ y by
      simp_rw [add_mul]; exact integral_add (norm_integral_mul_le_lpNorm_mul hq' hdΦ_mem hΔχ_mem).1
        (norm_integral_mul_le_lpNorm_mul hq' (Lp.memLp Rmj) hΔχ_mem).1]
    have hterm1 : ∫ y : E3, fderiv ℝ Φ y (e3 m) * Δχ y =
        -∫ w : E3, ψ w * (dR m (dR j χ) w : ℂ) := by
      rw [show ∫ y : E3, fderiv ℝ Φ y (e3 m) * Δχ y =
          -∫ y : E3, ∫ w : E3, (K (y - w) j : ℂ) * dψ w * Δχ y by
          rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only; rw [hdΦ_neg y, neg_mul, newtonDivPot_apply, ← integral_mul_const]),
        integral_integral_swap (integrable_prod_K_mul hq' hdψ_mem hdψ_supp hΔχ_cs hΔχ_cont j)]
      have hinner (w : E3) :
          ∫ y : E3, (K (y - w) j : ℂ) * dψ w * Δχ y = dψ w * (-(dR j χ w : ℂ)) := by
        rw [show (fun y : E3 ↦ (K (y - w) j : ℂ) * dψ w * Δχ y) =
            fun y ↦ dψ w * ((K (y - w) j : ℂ) * Δχ y) from funext fun _ ↦ by ring,
          integral_const_mul]; congr 1
        have htr := (integral_add_left_eq_self (μ := (volume : Measure E3))
          (fun z : E3 ↦ (K (z - w) j : ℂ) * Δχ z) w).symm
        simp_rw [add_sub_cancel_left] at htr; rw [htr]; simp_rw [hΔχ_eq, Finset.mul_sum]
        rw [integral_finsetSum Finset.univ fun k _ ↦ by
          simpa only [← Complex.ofReal_mul, Complex.ofRealCLM_apply] using
            Complex.ofRealCLM.integrable_comp
              (integrable_K_mul_cc (hχ2 k).1 (hχ2 k).2.1.continuous w j)]
        have hco (k : Fin 3) : ∫ z : E3, (K z j : ℂ) * (dR k (dR k χ) (w + z) : ℂ) =
            ((∫ z : E3, K z j * dR k (dR k χ) (w + z) : ℝ) : ℂ) := by
          simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
        simp_rw [hco]; rw [← Complex.ofReal_sum, integral_K_laplacian hχ w j, Complex.ofReal_neg]
      simp_rw [hinner, mul_neg, integral_neg, neg_neg]
      have h0 := integral_fderiv_eq_zero (hψ_cs.mul_right (f' := fun w ↦ (dR j χ w : ℂ)))
        ((hψ_cd.mul (Complex.ofRealCLM.contDiff.comp hχj.2.1)).of_le (by simp)) (e3 m)
      have hpr (w : E3) : fderiv ℝ (fun x ↦ ψ x * (dR j χ x : ℂ)) w (e3 m) =
          dψ w * (dR j χ w : ℂ) + ψ w * (dR m (dR j χ) w : ℂ) := by
        have hfd := (hψ_cd.differentiable (by simp) w).hasFDerivAt.fun_mul
          (Complex.ofRealCLM.hasFDerivAt.comp w (hχj.2.1.differentiable (by simp) w).hasFDerivAt)
        change (fderiv ℝ (fun x ↦ ψ x * (Complex.ofRealCLM ∘ dR j χ) x) w) (e3 m) = _
        rw [hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ← partialDerivReal_apply]
        dsimp only [dψ, Function.comp_apply, Complex.ofRealCLM_apply]; ring
      change ∫ x : E3, fderiv ℝ (fun w ↦ ψ w * (dR j χ w : ℂ)) x (e3 m) = 0 at h0
      simp_rw [hpr] at h0
      have hi1 : Integrable (fun w : E3 ↦ dψ w * (dR j χ w : ℂ)) volume :=
        (hdψ_cont.mul (Complex.continuous_ofReal.comp
          hχj.2.1.continuous)).integrable_of_hasCompactSupport hdψ_cs.mul_right
      have hi2 : Integrable (fun w : E3 ↦ ψ w * (dR m (dR j χ) w : ℂ)) volume :=
        (hψ_cd.continuous.mul (Complex.continuous_ofReal.comp
          (hχj.partialDerivReal m).2.1.continuous)).integrable_of_hasCompactSupport hψ_cs.mul_right
      rw [integral_add hi1 hi2] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hterm2 : ∫ y : E3, Rmj y * Δχ y = ∫ w : E3, ψ w * (dR m (dR j χ) w : ℂ) := by
      simp_rw [hΔχ_eq, Finset.mul_sum]
      have hki (k : Fin 3) : Integrable (fun y : E3 ↦ Rmj y * (dR k (dR k χ) y : ℂ)) volume :=
        (norm_integral_mul_le_lpNorm_mul hq' (Lp.memLp Rmj)
          ((Complex.continuous_ofReal.comp (hχ2 k).2.1.continuous).memLp_of_hasCompactSupport
            ((hχ2 k).1.comp_left Complex.ofReal_zero))).1
      rw [integral_finsetSum Finset.univ fun k _ ↦ hki k]
      simp_rw [show ∀ k : Fin 3, ∫ y : E3, Rmj y * (dR k (dR k χ) y : ℂ) =
          ∫ y : E3, Rop k j (hψ_mem.toLp ψ) y * (dR k (dR m χ) y : ℂ) from fun k ↦ by
        simpa only [dR_comm_dp hχ.2.1 m k] using
          integral_wholeSpaceRieszHess_curl_eq hq' m k j (hψ_mem.toLp ψ) (hχ.partialDerivReal k)]
      rw [integral_sum_wholeSpaceRieszHess_mul_partialDeriv hq' j (hψ_mem.toLp ψ)
          (hχ.partialDerivReal m),
        show partialDerivReal j (partialDerivReal m χ) = dR m (dR j χ) from dR_comm_dp hχ.2.1 j m]
      exact integral_congr_ae (hψ_mem.coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw])
    rw [hterm1, hterm2, neg_add_cancel]
  exact (ae_eq_zero_of_harmonic_memLp hq' (hdΦ_mem.add (Lp.memLp Rmj)) hharm).mono fun y hy ↦
    eq_neg_of_add_eq_zero_left hy

private lemma poincare_wirtinger_ball_c1 {q' R₀ : ℝ} (hq' : 1 < q') (hR₀ : 0 < R₀)
    {Φ : E3 → ℂ} (hΦ : ContDiff ℝ 1 Φ) :
    let B : Set E3 := ball (0 : E3) R₀
    let c : ℂ := ⨍ w in B, Φ w ∂volume
    let DΦ (y : E3) : Vec3C := WithLp.toLp 2 fun k : Fin 3 ↦ fderiv ℝ Φ y (e3 k)
    let Cpw : ℝ := 3 * ((volume : Measure E3).real (ball 0 1) * diam B ^ 4 /
      (volume : Measure E3).real B)
    lpNorm (fun y ↦ Φ y - c) (pQ q') (volume.restrict B) ≤
      Cpw * lpNorm DΦ (pQ q') (volume.restrict B) := by
  intro B c DΦ Cpw
  have hpw := TauCeti.eLpNorm_sub_setAverage_le_of_convex (convex_ball (0 : E3) R₀)
    isBounded_ball hΦ.contDiffOn Subset.rfl
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hR₀⟩).ne'
    (ofReal_q_gt_one_dp hq').le ENNReal.ofReal_ne_top; rw [finrank_E3] at hpw
  have hop (y : E3) : ‖fderiv ℝ Φ y‖ ≤ 3 * ‖DΦ y‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      conv_lhs => arg 1; arg 2; rw [basis_decomp v]
      rw [map_sum]
      calc ‖∑ k : Fin 3, fderiv ℝ Φ y (v k • e3 k)‖
          ≤ ∑ k : Fin 3, ‖fderiv ℝ Φ y (v k • e3 k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin 3, ‖v‖ * ‖DΦ y‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k)
              (PiLp.norm_apply_le (DΦ y) k) (norm_nonneg _) (norm_nonneg _)
        _ = 3 * ‖DΦ y‖ * ‖v‖ := by simp; ring
  have hDΦ_cont : Continuous DΦ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
    (continuous_pi fun k ↦ (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hDΦ_mem : MemLp DΦ (pQ q') (volume.restrict B) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) R₀).exists_bound_of_continuousOn
      hDΦ_cont.continuousOn
    have hBr : (volume.restrict B) Set.univ ≠ ⊤ := by
      simpa [Measure.restrict_apply_univ] using measure_ball_lt_top.ne
    exact (eLpNorm_le_of_ae_bound hDΦ_cont.aestronglyMeasurable ((ae_restrict_mem
      measurableSet_ball).mono fun y hy ↦ hM y (ball_subset_closedBall hy))).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hBr) ENNReal.ofReal_lt_top)
  have hfd_le : eLpNorm (fderiv ℝ Φ) (pQ q') (volume.restrict B) ≤
      ENNReal.ofReal 3 * eLpNorm DΦ (pQ q') (volume.restrict B) := by
    rw [show ENNReal.ofReal 3 * eLpNorm DΦ (pQ q') (volume.restrict B) =
        eLpNorm (fun y ↦ (3 : ℝ) * ‖DΦ y‖) (pQ q') (volume.restrict B) by
      rw [show (fun y ↦ (3 : ℝ) * ‖DΦ y‖) = (3 : ℝ) • fun y ↦ ‖DΦ y‖ from rfl, eLpNorm_const_smul,
        eLpNorm_norm _ hDΦ_cont.aestronglyMeasurable, ← ofReal_norm,
        Real.norm_of_nonneg (by norm_num)]]
    exact eLpNorm_mono (hΦ.continuous_fderiv one_ne_zero).aestronglyMeasurable fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hop y
  have htot : eLpNorm (fun y ↦ Φ y - c) (pQ q') (volume.restrict B) ≤
      ENNReal.ofReal Cpw * eLpNorm DΦ (pQ q') (volume.restrict B) := by
    refine hpw.trans ((mul_le_mul_of_nonneg_left hfd_le (by positivity)).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm _ (3 : ℝ)]
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDΦ_mem.eLpNorm_ne_top) htot
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr

private lemma exists_cc_approx_memLp {q' : ℝ} [Fact (1 ≤ pQ q')]
    {h : E3 → ℂ} (hh : MemLp h (pQ q') volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : E3 → ℂ, HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ ∧
      lpNorm (fun x ↦ h x - ψ x) (pQ q') volume < ε := by
  let T := SchwartzMap.toLpCLM ℝ ℂ (pQ q') (volume : Measure E3)
  obtain ⟨_, ⟨η, rfl⟩, hη_dist⟩ := Metric.mem_closure_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := E3) (F := ℂ) (p := pQ q')
      ENNReal.ofReal_ne_top (hh.toLp h)) (ε / 2) (by linarith)
  obtain ⟨ψ, hψ_in, hψ_cs⟩ :=
    (SchwartzMap.dense_hasCompactSupport (E := E3) (F := ℂ)).inter_open_nonempty
      (T ⁻¹' Metric.ball (T η) (ε / 2)) (isOpen_ball.preimage T.continuous)
      ⟨η, mem_ball_self (by linarith)⟩
  refine ⟨ψ, hψ_cs, ψ.smooth ⊤, ?_⟩
  have hdist : ‖hh.toLp h - ψ.toLp (pQ q') volume‖ < ε := by
    have h2 : dist (T η) (T ψ) < ε / 2 := by simpa [dist_comm] using hψ_in
    simpa [dist_eq_norm, T, SchwartzMap.toLpCLM_apply] using
      (dist_triangle (hh.toLp h) (T η) (T ψ)).trans_lt (by linarith)
  rwa [show lpNorm (fun x ↦ h x - ψ x) (pQ q') volume = ‖hh.toLp h - ψ.toLp (pQ q') volume‖ by
    rw [Lp.norm_def, ← toReal_eLpNorm]; congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, ψ.coeFn_toLp (pQ q') volume,
      Lp.coeFn_sub (hh.toLp h) (ψ.toLp (pQ q') volume)] with x hx1 hx2 hx3
    rw [hx3, Pi.sub_apply, hx1, hx2]]

/-- Dual $W^{-1,q}$ estimate for `newtonDivPot g` of a compactly supported zero-mean $g \in L^q$. -/
theorem newtonDivPot_dual_bound_wholeSpace {q R₀ : ℝ} (hq : 1 < q) (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Euclid3 → ℂ) (B : ℝ), 0 ≤ B →
      MemLp g (ENNReal.ofReal q) (volume : Measure Euclid3) →
      (∀ x : Euclid3, x ∉ ball 0 R₀ → g x = 0) →
      ∫ x : Euclid3, g x = 0 →
      (∀ (φ : Euclid3 → ℂ), ContDiff ℝ 1 φ →
        ‖∫ y : Euclid3, g y * φ y‖ ≤
          B * (lpNorm φ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (ball 0 R₀)) +
            lpNorm (fun y ↦ WithLp.toLp 2 fun k : Fin 3 ↦
              fderiv ℝ φ y (EuclideanSpace.single k (1 : ℝ)))
              (ENNReal.ofReal (q / (q - 1))) (volume.restrict (ball 0 R₀)))) →
      lpNorm (newtonDivPot g) (ENNReal.ofReal q) volume ≤ C * B := by
  obtain ⟨_, _, hq'⟩ := holderConjugate_of_one_lt hq
  have hp' : (1 : ℝ≥0∞) < pQ (qConj q) := ofReal_q_gt_one_dp hq'
  have : Fact (1 ≤ pQ (qConj q)) := ⟨hp'.le⟩
  obtain ⟨C_R, hCR_pos, _, hRiesz_bd⟩ := exists_wholeSpaceRes_opNorm_le hp' ENNReal.ofReal_ne_top
  obtain ⟨_, _, hwhole⟩ := newtonDivPot_props_wholeSpace hq hR₀
  let B0 : Set E3 := ball (0 : E3) R₀
  let Cpw : ℝ := 3 * ((volume : Measure E3).real (ball 0 1) * diam B0 ^ 4 /
    (volume : Measure E3).real B0)
  have hCpw_nn : 0 ≤ Cpw := by positivity
  let C_coord : ℝ := (Cpw + 1) * (3 * C_R)
  refine ⟨3 * C_coord, by positivity, fun g B hB hg hsupp hmean hdual ↦ ?_⟩
  obtain ⟨hG_mem, _, _⟩ := hwhole g hg hsupp hmean
  obtain ⟨hg_int, _⟩ := integrable_of_memLp_supp_ball hq hg hsupp
  let p' : ℝ≥0∞ := pQ (qConj q)
  have hcoord (j : Fin 3) : lpNorm (fun x ↦ newtonDivPot g x j) (pQ q) volume ≤ C_coord * B := by
    let v (x : E3) : ℂ := newtonDivPot g x j
    have hv : MemLp v (pQ q) volume := memLp_coord_dp hG_mem j
    have htest (ψ : E3 → ℂ) (hψ_cs : HasCompactSupport ψ) (hψ_cd : ContDiff ℝ ∞ ψ) :
        ‖∫ x : E3, v x * ψ x‖ ≤ C_coord * B * lpNorm ψ p' volume := by
      let Φ (y : E3) : ℂ := ∫ z : E3, (K z j : ℂ) * ψ (y + z)
      have hΦ := contDiff_one_dualPot hψ_cs hψ_cd j
      let c : ℂ := ⨍ w in B0, Φ w ∂volume
      have hpair : ∫ x : E3, v x * ψ x = ∫ y : E3, g y * (Φ y - c) := by
        have h2 : ∫ x : E3, v x * ψ x = ∫ y : E3, g y * Φ y := by
          rw [show ∫ x : E3, v x * ψ x = ∫ x : E3, ∫ y : E3, (K (x - y) j : ℂ) * g y * ψ x from
              integral_congr_ae (Eventually.of_forall fun x ↦ by
                dsimp only [v]; rw [newtonDivPot_apply, ← integral_mul_const]),
            integral_integral_swap (integrable_prod_K_mul hq hg hsupp hψ_cs hψ_cd.continuous j)]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
          rw [show (fun x : E3 ↦ (K (x - y) j : ℂ) * g y * ψ x) =
              fun x ↦ g y * ((K (x - y) j : ℂ) * ψ x) from funext fun _ ↦ by ring,
            integral_const_mul]; congr 1
          simpa [Φ, add_sub_cancel_left] using (integral_add_left_eq_self
            (fun x : E3 ↦ (K (x - y) j : ℂ) * ψ x) y).symm
        have hgΦ : Integrable (fun y : E3 ↦ g y * Φ y) volume := by
          obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) R₀).exists_bound_of_continuousOn
            hΦ.1.continuous.continuousOn
          refine (hg_int.norm.const_mul (max M 0)).mono'
            (hg.aestronglyMeasurable.mul hΦ.1.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ B0
          · rw [norm_mul, mul_comm (max M 0)]
            exact mul_le_mul_of_nonneg_left ((hM y (ball_subset_closedBall hy)).trans
              (le_max_left M 0)) (norm_nonneg _)
          · simp [hsupp y hy]
        rw [h2, show ∫ y : E3, g y * (Φ y - c) = (∫ y : E3, g y * Φ y) - (∫ y : E3, g y) * c by
          simp_rw [mul_sub]; rw [integral_sub hgΦ (hg_int.mul_const c), integral_mul_const],
          hmean, zero_mul, sub_zero]
      have hψ_mem : MemLp ψ p' volume := hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs
      have hgrad (m : Fin 3) : lpNorm (fun y ↦ fderiv ℝ Φ y (e3 m)) p' volume ≤
          C_R * lpNorm ψ p' volume := by
        rw [← toReal_eLpNorm,
          eLpNorm_congr_ae (fderiv_dualPot_ae_eq_neg_rieszHess hq' hψ_cs hψ_cd j m),
          show (fun y ↦ -(wholeSpaceRieszHess hp' ENNReal.ofReal_ne_top m j (hψ_mem.toLp ψ) y)) =
            -(wholeSpaceRieszHess hp' ENNReal.ofReal_ne_top m j (hψ_mem.toLp ψ)) from rfl,
          eLpNorm_neg, ← Lp.norm_def]
        have hle := (wholeSpaceRieszHess hp' ENNReal.ofReal_ne_top m j).le_opNorm (hψ_mem.toLp ψ)
        rw [show ‖hψ_mem.toLp ψ‖ = lpNorm ψ p' volume by
          rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae hψ_mem.coeFn_toLp]] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (hRiesz_bd m j) ENNReal.toReal_nonneg)
      let DΦ (y : E3) : Vec3C := WithLp.toLp 2 fun k : Fin 3 ↦ fderiv ℝ Φ y (e3 k)
      have hDΦ_mem (k : Fin 3) : MemLp (fun y ↦ fderiv ℝ Φ y (e3 k)) p' volume :=
        (Lp.memLp _).neg.ae_eq (fderiv_dualPot_ae_eq_neg_rieszHess hq' hψ_cs hψ_cd j k).symm
      have hDΦ_bd : lpNorm DΦ p' (volume.restrict B0) ≤ 3 * C_R * lpNorm ψ p' volume := by
        have hmem_D : MemLp DΦ p' volume :=
          (memLp_finsetSum Finset.univ fun k _ ↦ (hDΦ_mem k).norm).mono'
            (asm_toLp_dp fun k ↦ (hDΦ_mem k).aestronglyMeasurable)
            (Eventually.of_forall fun y ↦ norm_toLp_le_sum_dp _)
        calc lpNorm DΦ p' (volume.restrict B0)
            ≤ lpNorm DΦ p' volume := lpNorm_mono_measure_dp Measure.restrict_le_self hmem_D
          _ ≤ ∑ k : Fin 3, lpNorm (fun y ↦ fderiv ℝ Φ y (e3 k)) p' volume :=
              lpNorm_toLp_le_sum_dp hp'.le hDΦ_mem
          _ ≤ ∑ _k : Fin 3, C_R * lpNorm ψ p' volume := Finset.sum_le_sum fun k _ ↦ hgrad k
          _ = 3 * C_R * lpNorm ψ p' volume := by simp; ring
      have hpw := poincare_wirtinger_ball_c1 hq' hR₀ hΦ.1
      have hd_app := hdual (fun y ↦ Φ y - c) (hΦ.1.sub contDiff_const)
      simp_rw [show ∀ (y : E3) (k : Fin 3), fderiv ℝ (fun x ↦ Φ x - c) y (e3 k) =
          fderiv ℝ Φ y (e3 k) from fun y k ↦ by
        rw [((hΦ.1.differentiable one_ne_zero y).hasFDerivAt.sub_const c).fderiv]] at hd_app
      rw [hpair]
      calc ‖∫ y : E3, g y * (Φ y - c)‖
          ≤ B * (lpNorm (fun y ↦ Φ y - c) p' (volume.restrict B0) +
              lpNorm DΦ p' (volume.restrict B0)) := hd_app
        _ ≤ B * ((Cpw + 1) * lpNorm DΦ p' (volume.restrict B0)) := by gcongr; linarith
        _ ≤ B * ((Cpw + 1) * (3 * C_R * lpNorm ψ p' volume)) := by gcongr
        _ = C_coord * B * lpNorm ψ p' volume := by dsimp only [C_coord]; ring
    refine lpNorm_le_of_dual_bound hq (by positivity) hv ?_
    let h := dualWitness q v; have hh : MemLp h p' volume := (dualWitness_props hq hv).1
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let Kδ : ℝ := lpNorm v (pQ q) volume + C_coord * B + 1
    have hKδ : 0 < Kδ := by have : 0 ≤ lpNorm v (pQ q) volume := ENNReal.toReal_nonneg; positivity
    obtain ⟨ψ, hψ_cs, hψ_cd, hψ_cl⟩ := exists_cc_approx_memLp hh (div_pos hδ hKδ)
    have hψ_mem : MemLp ψ p' volume := hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs
    have hdiff_mem : MemLp (fun x ↦ h x - ψ x) p' volume := hh.sub hψ_mem
    have hsplit : ∫ x : E3, v x * h x =
        (∫ x : E3, v x * (h x - ψ x)) + ∫ x : E3, v x * ψ x := by
      rw [← integral_add (norm_integral_mul_le_lpNorm_mul hq hv hdiff_mem).1
        (norm_integral_mul_le_lpNorm_mul hq hv hψ_mem).1]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hψ_norm : lpNorm ψ p' volume ≤
        lpNorm h p' volume + lpNorm (fun x ↦ h x - ψ x) p' volume := by
      conv_lhs => rw [show ψ = h - (fun x ↦ h x - ψ x) from funext fun x ↦ by simp]
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
        ← ENNReal.toReal_add hh.eLpNorm_ne_top hdiff_mem.eLpNorm_ne_top]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hh.eLpNorm_ne_top, hdiff_mem.eLpNorm_ne_top⟩)
        (eLpNorm_sub_le hp'.le)
    calc ‖∫ x : E3, v x * h x‖
        ≤ ‖∫ x : E3, v x * (h x - ψ x)‖ + ‖∫ x : E3, v x * ψ x‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ lpNorm v (pQ q) volume * lpNorm (fun x ↦ h x - ψ x) p' volume +
            C_coord * B * lpNorm ψ p' volume :=
          add_le_add (norm_integral_mul_le_lpNorm_mul hq hv hdiff_mem).2 (htest ψ hψ_cs hψ_cd)
      _ ≤ lpNorm v (pQ q) volume * (δ / Kδ) + C_coord * B * (lpNorm h p' volume + δ / Kδ) :=
          add_le_add (mul_le_mul_of_nonneg_left hψ_cl.le ENNReal.toReal_nonneg)
            (mul_le_mul_of_nonneg_left (hψ_norm.trans (by linarith)) (by positivity))
      _ ≤ C_coord * B * lpNorm h p' volume + δ := by
          have : (lpNorm v (pQ q) volume + C_coord * B) * (δ / Kδ) ≤ δ := by
            rw [mul_div_assoc', div_le_iff₀ hKδ]
            nlinarith [show lpNorm v (pQ q) volume + C_coord * B ≤ Kδ by dsimp only [Kδ]; linarith]
          linarith
  exact (lpNorm_toLp_le_sum_dp (ofReal_q_gt_one_dp hq).le fun j ↦ memLp_coord_dp hG_mem j).trans
    ((Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq (by simp; ring))

end DualBoundWholeSpace

end TauCeti.PDE
