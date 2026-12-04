module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovEntropy
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kružkov Doubling of Variables and Positive-Part Entropy Inequality

Constructs smooth unit-mass mollifiers, smooth cutoff ramps, and $L^1$ translation continuity,
and establishes Kružkov's doubling-of-variables positive-part entropy inequality
for multidimensional scalar conservation laws.

## Main declarations

- Mollifiers, ramps, and $L^1$ translation: `exists_unit_mollifier`, `exists_smooth_ramp`,
  `tendsto_integral_norm_comp_sub`.
- Positive-part Kružkov flux and Lipschitz bounds: `kruzkovPosFlux`,
  `norm_sub_le_of_contDiff_Icc`, `norm_kruzkovPosFlux_le`, `norm_kruzkovPosFlux_sub_le`.
- Doubling of variables: `kruzkov_doubling_pos_ineq`.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace MeasureTheory

/-! ### Section 1: Smooth Mollifiers, Cutoff Ramps, and $L^1$ Translation Continuity -/

section MollifiersAndTranslation

/-- Existence of a non-negative smooth unit-mass mollifier supported in $\overline{B}(0, r)$. -/
theorem exists_unit_mollifier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      tsupport ρ ⊆ Metric.closedBall 0 r ∧ ∫ x : E, ρ x = 1 := by
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
  have hb_cd : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hI : 0 < ∫ x : E, b x :=
    integral_pos_of_integrable_nonneg_ne_zero hb_cd.continuous
      (hb_cd.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
      (fun _ ↦ b.nonneg) (by linarith)
  refine ⟨fun x ↦ (∫ y : E, b y)⁻¹ * b x, contDiff_const.mul hb_cd, b.hasCompactSupport.mul_left,
    fun x ↦ mul_nonneg (inv_nonneg.mpr hI.le) b.nonneg, ?_, ?_⟩
  · refine (tsupport_mul_subset_right (f := fun _ : E ↦ (∫ y : E, b y)⁻¹) (g := b)).trans ?_
    rw [b.tsupport_eq]
  · rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

/-- Existence of a smooth non-decreasing ramp $\alpha \in C^\infty(\mathbb{R})$ with
$\alpha(s) = 0$ for $s \le 0$, $\alpha(s) = 1$ for $s \ge 1$, and $0 \le \alpha \le 1$. -/
theorem exists_smooth_ramp :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, 0 ≤ deriv α s) ∧
      (∀ s ≤ 0, α s = 0) ∧ (∀ s ≥ 1, α s = 1) ∧ (∀ s, 0 ≤ α s ∧ α s ≤ 1) ∧
      tsupport (deriv α) ⊆ Set.Ioo (0 : ℝ) 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by positivity, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb0 : b (1 / 2) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hI : 0 < ∫ t : ℝ, b t :=
    integral_pos_of_integrable_nonneg_ne_zero hb_cd.continuous
      (hb_cd.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
      (fun _ ↦ b.nonneg) (by rw [hb0]; exact one_ne_zero)
  let ρ : ℝ → ℝ := fun t ↦ (∫ s : ℝ, b s)⁻¹ * b t
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_const.mul hb_cd
  have hρ_nn : ∀ t, 0 ≤ ρ t := fun t ↦ mul_nonneg (inv_nonneg.mpr hI.le) b.nonneg
  have hρ_one : ∫ t : ℝ, ρ t = 1 := by
    change ∫ t : ℝ, (∫ s : ℝ, b s)⁻¹ * b t = 1
    rw [integral_const_mul, inv_mul_cancel₀ hI.ne']
  have hρ_ts : tsupport ρ ⊆ Set.Ioo (0 : ℝ) 1 := by
    refine (tsupport_mul_subset_right (f := fun _ : ℝ ↦ (∫ s : ℝ, b s)⁻¹) (g := b)).trans ?_
    rw [b.tsupport_eq]; intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    change |t - 1 / 2| ≤ 1 / 4 at ht
    exact ⟨by linarith only [(abs_le.mp ht).1], by linarith only [(abs_le.mp ht).2]⟩
  let α : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, ρ t
  have hderiv : ∀ s : ℝ, HasDerivAt α (ρ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hρ_cd.continuous.intervalIntegrable 0 s)
      hρ_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hρ_cd.continuous.continuousAt
  have hderiv_eq : deriv α = ρ := funext fun s ↦ (hderiv s).deriv
  have hα_cd : ContDiff ℝ ∞ α :=
    contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hderiv s).differentiableAt, hderiv_eq ▸ hρ_cd⟩
  have hα_mono : Monotone α := monotone_of_deriv_nonneg (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ by rw [hderiv_eq]; exact hρ_nn s)
  have hα0 : ∀ s ≤ 0, α s = 0 := fun s hs ↦ by
    dsimp only [α]
    rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_ge hs] at ht
    exact eq_zero_of_notMem_tsupport fun hm ↦ (hρ_ts hm).1.not_ge ht.2
  have hα1 : ∀ s ≥ 1, α s = 1 := fun s hs ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hρ_cd.continuous.intervalIntegrable (μ := volume) 0 1)
      (hρ_cd.continuous.intervalIntegrable (μ := volume) 1 s)
    have h1s : ∫ t in (1 : ℝ)..s, ρ t = 0 := by
      rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hs] at ht
      exact eq_zero_of_notMem_tsupport fun hm ↦ (hρ_ts hm).2.not_ge ht.1
    have h01 : ∫ t in (0 : ℝ)..1, ρ t = 1 := by
      have hout : ∀ t ∉ Set.Ioc (0 : ℝ) 1, ρ t = 0 := fun t ht ↦
        eq_zero_of_notMem_tsupport fun hm ↦ ht ⟨(hρ_ts hm).1, (hρ_ts hm).2.le⟩
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_eq_integral_of_forall_compl_eq_zero hout, hρ_one]
    change ∫ t in (0 : ℝ)..s, ρ t = 1
    rw [← hsplit, h01, h1s, add_zero]
  refine ⟨α, hα_cd, fun s ↦ by rw [hderiv_eq]; exact hρ_nn s, hα0, hα1, fun s ↦ ?_,
    hderiv_eq ▸ hρ_ts⟩
  rcases le_total s 0 with h0 | h0
  · rw [hα0 s h0]; exact ⟨le_rfl, zero_le_one⟩
  · rcases le_total s 1 with h1 | h1
    · exact ⟨hα0 0 le_rfl ▸ hα_mono h0, hα1 1 le_rfl ▸ hα_mono h1⟩
    · rw [hα1 s h1]; exact ⟨zero_le_one, le_rfl⟩

/-- Continuity of translation in $L^1(E, \mu)$ for an additive Haar measure $\mu$ on a
finite-dimensional normed real vector space. -/
theorem tendsto_integral_norm_comp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : Integrable f μ) :
    Filter.Tendsto (fun h : E ↦ ∫ x : E, ‖f (x - h) - f x‖ ∂μ) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨g, hg_cs, hg_l1, hg_cont, hg_int⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (div_pos hε four_pos)
  obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : E)
  let V : ℝ := max (μ (Metric.closedBall (0 : E) (max R 0 + 1))).toReal 1
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have huc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc ((ε / 4) / V) (div_pos (div_pos hε four_pos) hV_pos)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh ⊢
  have hh1 : ‖h‖ < 1 := hh.trans_le (min_le_right _ _)
  have hhδ : ‖h‖ < δ₀ := hh.trans_le (min_le_left _ _)
  have hnn : 0 ≤ ∫ x : E, ‖f (x - h) - f x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have hfg_sub : ∫ x : E, ‖f (x - h) - g (x - h)‖ ∂μ = ∫ x : E, ‖f x - g x‖ ∂μ :=
    integral_sub_right_eq_self (fun x ↦ ‖f x - g x‖) h
  have htri : ∫ x : E, ‖f (x - h) - f x‖ ∂μ ≤
      (∫ x : E, ‖f (x - h) - g (x - h)‖ ∂μ) + (∫ x : E, ‖g (x - h) - g x‖ ∂μ) +
        ∫ x : E, ‖g x - f x‖ ∂μ := by
    have h1 : Integrable (fun x : E ↦ ‖f (x - h) - g (x - h)‖) μ :=
      (hf.sub hg_int).norm.comp_sub_right h
    have h2 : Integrable (fun x : E ↦ ‖g (x - h) - g x‖) μ :=
      ((hg_int.comp_sub_right h).sub hg_int).norm
    have h3 : Integrable (fun x : E ↦ ‖g x - f x‖) μ := (hg_int.sub hf).norm
    have h12 : Integrable (fun x : E ↦ ‖f (x - h) - g (x - h)‖ + ‖g (x - h) - g x‖) μ :=
      h1.add h2
    have hle : ∀ x : E, ‖f (x - h) - f x‖ ≤
        ‖f (x - h) - g (x - h)‖ + ‖g (x - h) - g x‖ + ‖g x - f x‖ := fun x ↦ by
      calc ‖f (x - h) - f x‖
          = ‖(f (x - h) - g (x - h)) + (g (x - h) - g x) + (g x - f x)‖ := by ring_nf
        _ ≤ ‖(f (x - h) - g (x - h)) + (g (x - h) - g x)‖ + ‖g x - f x‖ := norm_add_le _ _
        _ ≤ ‖f (x - h) - g (x - h)‖ + ‖g (x - h) - g x‖ + ‖g x - f x‖ :=
            add_le_add (norm_add_le _ _) le_rfl
    calc ∫ x : E, ‖f (x - h) - f x‖ ∂μ
        ≤ ∫ x : E, (‖f (x - h) - g (x - h)‖ + ‖g (x - h) - g x‖ + ‖g x - f x‖) ∂μ :=
          integral_mono ((hf.comp_sub_right h).sub hf).norm (h12.add h3) hle
      _ = _ := by rw [integral_add h12 h3, integral_add h1 h2]
  have hg_diff : ∫ x : E, ‖g (x - h) - g x‖ ∂μ ≤ ε / 4 := by
    let B : Set E := Metric.closedBall (0 : E) (max R 0 + 1)
    have hout : ∀ x ∉ B, ‖g (x - h) - g x‖ = 0 := fun x hx ↦ by
      have hx1 : g x = 0 := eq_zero_of_notMem_tsupport fun hm ↦ hx
        (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0]) (hR hm))
      have hx2 : g (x - h) = 0 := eq_zero_of_notMem_tsupport fun hm ↦ hx (by
        have hmr := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hmr ⊢
        have htr := norm_sub_le (x - h) (-h)
        rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htr
        linarith [le_max_left R 0])
      simp [hx1, hx2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have hpt : ∀ x ∈ B, ‖g (x - h) - g x‖ ≤ (ε / 4) / V := fun x _ ↦ by
      have hd := hδ₀ (a := x - h) (b := x) (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hhδ)
      rw [dist_eq_norm] at hd; exact hd.le
    calc ∫ x in B, ‖g (x - h) - g x‖ ∂μ
        ≤ ∫ _x in B, (ε / 4) / V ∂μ :=
          setIntegral_mono_on (((hg_int.comp_sub_right h).sub hg_int).norm.integrableOn)
            (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall hpt
      _ = μ.real B * ((ε / 4) / V) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ V * ((ε / 4) / V) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (div_nonneg (div_nonneg hε.le four_pos.le) hV_pos.le)
      _ = ε / 4 := mul_div_cancel₀ _ hV_pos.ne'
  have hgf_eq : ∫ x : E, ‖g x - f x‖ ∂μ = ∫ x : E, ‖f x - g x‖ ∂μ := by
    congr 1; ext x; exact norm_sub_rev (g x) (f x)
  linarith

end MollifiersAndTranslation

/-! ### Section 2: Positive-Part Kružkov Flux and Half-Kružkov Inequalities -/

section HalfKruzkov

variable {d : ℕ}

/-- Positive-part Kružkov flux $q_+(a, b) = F(\max(a, b)) - F(b)$, equal to $F(a) - F(b)$ for
$a > b$ and $0$ for $a \le b$. -/
def kruzkovPosFlux (F : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : EuclideanSpace ℝ (Fin d) :=
  F (max a b) - F b

/-- Evaluation formula for the positive-part Kružkov flux `kruzkovPosFlux`. -/
@[simp]
lemma kruzkovPosFlux_apply (F : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    kruzkovPosFlux F a b = F (max a b) - F b := rfl

private lemma kruzkovPosFlux_eq_half_add (F : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    kruzkovPosFlux F a b = (1 / 2 : ℝ) • (kruzkovVectorFlux F b a + (F a - F b)) := by
  simp only [kruzkovPosFlux_apply, kruzkovVectorFlux_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [max_eq_right h.le, sub_self, Real.sign_of_neg (sub_neg.mpr h), neg_one_smul,
      neg_add_cancel, smul_zero]
  · simp
  · rw [max_eq_left h.le, Real.sign_of_pos (sub_pos.mpr h), one_smul, ← two_smul ℝ, smul_smul]
    norm_num

private lemma kruzkovPosFlux_swap_eq_half_sub (F : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    kruzkovPosFlux F b a = (1 / 2 : ℝ) • (kruzkovVectorFlux F b a - (F a - F b)) := by
  simp only [kruzkovPosFlux_apply, kruzkovVectorFlux_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [max_eq_left h.le, Real.sign_of_neg (sub_neg.mpr h), neg_one_smul,
      show -(F a - F b) - (F a - F b) = (2 : ℝ) • (F b - F a) by rw [two_smul]; abel,
      smul_smul]; norm_num
  · simp
  · rw [max_eq_right h.le, sub_self, Real.sign_of_pos (sub_pos.mpr h), one_smul, sub_self,
      smul_zero]

private lemma max_sub_zero_eq_half_add (a b : ℝ) :
    max (a - b) 0 = (|a - b| + (a - b)) / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma max_sub_zero_swap_eq_half_sub (a b : ℝ) :
    max (b - a) 0 = (|a - b| - (a - b)) / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Mean-value Lipschitz bound on $[-B, B]$ for a $C^1$ flux $F$. -/
theorem norm_sub_le_of_contDiff_Icc {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    ‖F a - F b‖ ≤ sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B) * |a - b| := by
  have hbdd : BddAbove ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B) :=
    (isCompact_Icc (a := -B) (b := B)).bddAbove_image (hF.continuous_deriv le_rfl).norm.continuousOn
  have hM : ∀ s ∈ Set.Icc (-B) B, ‖deriv F s‖ ≤
      sSup ((fun r : ℝ ↦ ‖deriv F r‖) '' Set.Icc (-B) B) :=
    fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ hF.differentiable one_ne_zero s) hM (convex_Icc (-B) B)
    (abs_le.mp hb) (abs_le.mp ha)

/-- Speed bound $\|q_+(a, b)\| \le M \max(a - b, 0)$ for $|a|, |b| \le B$. -/
theorem norm_kruzkovPosFlux_le {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    ‖kruzkovPosFlux F a b‖ ≤
      sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B) * max (a - b) 0 := by
  have hmax : |max a b| ≤ B := by
    rw [abs_le] at ha hb ⊢
    exact ⟨le_max_of_le_left ha.1, max_le ha.2 hb.2⟩
  have hsub : |max a b - b| = max (a - b) 0 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right a b))]
    rcases le_total a b with h | h
    · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  rw [kruzkovPosFlux_apply, ← hsub]
  exact norm_sub_le_of_contDiff_Icc hF hmax hb

/-- Lipschitz bound $\|q_+(a, b_1) - q_+(a, b_2)\| \le M |b_1 - b_2|$
for $|a|, |b_1|, |b_2| \le B$. -/
theorem norm_kruzkovPosFlux_sub_le {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : 0 ≤ B) {a b₁ b₂ : ℝ} (ha : |a| ≤ B) (hb₁ : |b₁| ≤ B) (hb₂ : |b₂| ≤ B) :
    ‖kruzkovPosFlux F a b₁ - kruzkovPosFlux F a b₂‖ ≤
      sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B) * |b₁ - b₂| := by
  let M := sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B)
  have hM_nn : 0 ≤ M := by
    have hbdd := (isCompact_Icc (a := -B) (b := B)).bddAbove_image
      (hF.continuous_deriv le_rfl).norm.continuousOn
    exact (norm_nonneg (deriv F 0)).trans (le_csSup hbdd ⟨0, ⟨by linarith, hB⟩, rfl⟩)
  simp only [kruzkovPosFlux_apply]
  rcases le_total a b₁ with h1 | h1 <;> rcases le_total a b₂ with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2, sub_self, sub_self, sub_self, norm_zero]
    exact mul_nonneg hM_nn (abs_nonneg _)
  · rw [max_eq_right h1, max_eq_left h2, sub_self, zero_sub, norm_neg]
    calc ‖F a - F b₂‖ ≤ M * |a - b₂| := norm_sub_le_of_contDiff_Icc hF ha hb₂
      _ ≤ M * |b₁ - b₂| := mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (by linarith)]; linarith) hM_nn
  · rw [max_eq_left h1, max_eq_right h2, sub_self, sub_zero]
    calc ‖F a - F b₁‖ ≤ M * |a - b₁| := norm_sub_le_of_contDiff_Icc hF ha hb₁
      _ ≤ M * |b₁ - b₂| := mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (by linarith)]; linarith) hM_nn
  · rw [max_eq_left h1, max_eq_left h2, sub_sub_sub_cancel_left]
    simpa [abs_sub_comm] using norm_sub_le_of_contDiff_Icc hF hb₂ hb₁

private lemma fderiv_x_eq_comp_inr {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h1 : ContDiff ℝ 1 φ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 =
      (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
  ((h1.differentiable one_ne_zero p).hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

private lemma continuous_fderiv_x_clm {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h1 : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    |>.continuous.comp (h1.continuous_fderiv one_ne_zero)

private lemma continuous_deriv_t_of_contDiff {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun t ↦ φ (t, p.2)) p.1) := by
  have : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun t ↦ φ (t, p.2)) p.1) =
      fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv h1)
  rw [this]; fun_prop

private lemma integral_fderiv_x_smoothCompactTest_eq_zero {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn D φ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ p in D, fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 v = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hfnx : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 v) =
      fun p ↦ fderiv ℝ φ p (0, v) := funext fun p ↦ by
    rw [fderiv_x_eq_comp_inr h1 p]; rfl
  have h0_out : ∀ p ∉ tsupport φ, fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 v = 0 := fun p hnp ↦ by
    rw [congrFun hfnx p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp
  have hix : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 v) volume :=
    Continuous.integrable_of_hasCompactSupport (by rw [hfnx]; fun_prop)
      (HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport.isCompact
        fun p hp ↦ Classical.byContradiction fun hnp ↦ hp (h0_out p hnp))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp ↦ h0_out p fun hm ↦ hp (hφ.tsupport_subset hm)),
    Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hslice : ∀ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ (fun y ↦ φ (t, y)) x v = 0 :=
    fun t ↦ integral_fderiv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact
        (hφ.hasCompactSupport.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩) v
  simp [hslice]

private lemma integrableOn_mul_deriv_t_of_ae_bound {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : AEStronglyMeasurable g (volume.restrict D))
    {C : ℝ} (hg_b : ∀ᵐ p ∂volume.restrict D, ‖g p‖ ≤ C)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    IntegrableOn (fun p ↦ g p * deriv (fun t ↦ φ (t, p.2)) p.1) D volume := by
  have hd_int := (integrable_deriv_t_smoothCompactTest hφ).integrableOn (s := D)
  refine (hd_int.norm.const_mul (max C 0)).mono (hg_m.mul hd_int.aestronglyMeasurable) ?_
  filter_upwards [hg_b] with p hp
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hp.trans (le_max_left C 0)) (norm_nonneg _)

private lemma aestronglyMeasurable_clm_apply {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : α → E →L[ℝ] ℝ} {g : α → E}
    (hL : AEStronglyMeasurable L μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun a ↦ L a (g a)) μ :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable (hL.prodMk hg)

private lemma integrableOn_fderiv_x_of_ae_bound {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_m : AEStronglyMeasurable g (volume.restrict D))
    {C : ℝ} (hg_b : ∀ᵐ p ∂volume.restrict D, ‖g p‖ ≤ C)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    IntegrableOn (fun p ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (g p)) D volume := by
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hcont := continuous_fderiv_x_clm h1
  have hcs : HasCompactSupport (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖(fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))‖) :=
    HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport.isCompact fun p hp ↦
      Classical.byContradiction fun hnp ↦ hp (by simp [fderiv_eq_zero_of_notMem_tsupport hnp])
  have hint_norm : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖(fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))‖) D volume :=
    (hcont.norm.integrable_of_hasCompactSupport hcs).integrableOn
  have hm : AEStronglyMeasurable
      (fun p ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (g p)) (volume.restrict D) := by
    simp_rw [fderiv_x_eq_comp_inr h1]
    exact aestronglyMeasurable_clm_apply hcont.aestronglyMeasurable hg_m
  refine (hint_norm.const_mul (max C 0)).mono hm ?_
  filter_upwards [hg_b] with p hp
  rw [fderiv_x_eq_comp_inr h1 p,
    Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg _)), mul_comm]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (hp.trans (le_max_left C 0)) (norm_nonneg _))

private lemma weak_eq_of_kruzkov_bound {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : SatisfiesKruzkovEntropyOn D F u)
    {B : ℝ} (hub : ∀ᵐ p ∂volume.restrict D, |u p| ≤ B)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsNonnegSmoothCompactTestOn D φ) :
    ∫ p in D, (u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p))) = 0 := by
  have hφs := hφ.isSmoothCompactTestOn
  have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable
  have hFu_m := hu.locallyIntegrableOn_flux.aestronglyMeasurable
  obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hFu_b : ∀ᵐ p ∂volume.restrict D, ‖F (u p)‖ ≤ CF :=
    hub.mono fun p hp ↦ hCF (u p) (abs_le.mp hp)
  have hi_ut := integrableOn_mul_deriv_t_of_ae_bound hu_m (hub.mono fun _ h ↦ h) hφs
  have hi_ux := integrableOn_fderiv_x_of_ae_bound hFu_m hFu_b hφs
  have hi_u : IntegrableOn (fun p ↦ u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p))) D volume := hi_ut.add hi_ux
  have hi_dt := (integrable_deriv_t_smoothCompactTest hφs).integrableOn (s := D)
  have h_pos : 0 ≤ ∫ p in D, (u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p))) := by
    have h1 := hu.entropy_ineq (-B) hφ
    have hcongr : (fun p ↦ |u p - (-B)| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovVectorFlux F (-B) (u p))) =ᵐ[volume.restrict D]
        fun p ↦ (u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p))) +
          (B * deriv (fun t ↦ φ (t, p.2)) p.1 -
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (-B))) := by
      filter_upwards [hub] with p hp
      have hge : 0 ≤ u p - (-B) := by linarith [(abs_le.mp hp).1]
      have hkf : kruzkovVectorFlux F (-B) (u p) = F (u p) - F (-B) := by
        rw [kruzkovVectorFlux_apply]
        rcases eq_or_lt_of_le hge with heq | hlt
        · have : u p = -B := by linarith
          simp [this]
        · rw [Real.sign_of_pos hlt, one_smul]
      rw [abs_of_nonneg hge, hkf, map_sub]; ring
    have hi_c : IntegrableOn (fun p ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (-B))) D volume :=
      integrableOn_fderiv_x_of_ae_bound aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun _ ↦ le_rfl) hφs (g := fun _ ↦ F (-B))
    have hi_tail : IntegrableOn (fun p ↦ B * deriv (fun t ↦ φ (t, p.2)) p.1 -
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (-B))) D volume := (hi_dt.const_mul B).sub hi_c
    rw [integral_congr_ae hcongr, integral_add hi_u hi_tail,
      integral_sub (hi_dt.const_mul B) hi_c, integral_const_mul,
      integral_deriv_t_smoothCompactTest_eq_zero hφs,
      integral_fderiv_x_smoothCompactTest_eq_zero hφs, mul_zero, sub_zero, add_zero] at h1
    exact h1
  have h_neg : 0 ≤ -∫ p in D, (u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p))) := by
    have h2 := hu.entropy_ineq B hφ
    have hcongr : (fun p ↦ |u p - B| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovVectorFlux F B (u p))) =ᵐ[volume.restrict D]
        fun p ↦ -(u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p))) +
          (B * deriv (fun t ↦ φ (t, p.2)) p.1 +
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F B)) := by
      filter_upwards [hub] with p hp
      have hle : u p - B ≤ 0 := by linarith [(abs_le.mp hp).2]
      have hkf : kruzkovVectorFlux F B (u p) = F B - F (u p) := by
        rw [kruzkovVectorFlux_apply]
        rcases eq_or_lt_of_le hle with heq | hlt
        · have : u p = B := by linarith
          simp [this]
        · rw [Real.sign_of_neg hlt, neg_one_smul, neg_sub]
      rw [abs_of_nonpos hle, hkf, map_sub]; ring
    have hi_c : IntegrableOn (fun p ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F B)) D volume :=
      integrableOn_fderiv_x_of_ae_bound aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun _ ↦ le_rfl) hφs (g := fun _ ↦ F B)
    have hi_u_neg : IntegrableOn (fun p ↦ -(u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p)))) D volume := hi_u.neg
    have hi_tail : IntegrableOn (fun p ↦ B * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F B)) D volume := (hi_dt.const_mul B).add hi_c
    rw [integral_congr_ae hcongr, integral_add hi_u_neg hi_tail, integral_neg,
      integral_add (hi_dt.const_mul B) hi_c, integral_const_mul,
      integral_deriv_t_smoothCompactTest_eq_zero hφs,
      integral_fderiv_x_smoothCompactTest_eq_zero hφs, mul_zero, add_zero, add_zero] at h2
    exact h2
  linarith

private lemma half_kruzkov_signed_ineq {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : SatisfiesKruzkovEntropyOn D F u)
    {B : ℝ} (hub : ∀ᵐ p ∂volume.restrict D, |u p| ≤ B) (k : ℝ) (s : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsNonnegSmoothCompactTestOn D φ) :
    0 ≤ ∫ p in D, ((1 / 2 : ℝ) * ((|u p - k| + s * (u p - k)) * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
        (kruzkovVectorFlux F k (u p) + s • (F (u p) - F k)))) := by
  have hφs := hφ.isSmoothCompactTestOn
  have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable
  obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hFu_b : ∀ᵐ p ∂volume.restrict D, ‖F (u p)‖ ≤ CF :=
    hub.mono fun p hp ↦ hCF (u p) (abs_le.mp hp)
  have h1 := hu.entropy_ineq k hφ
  have h2 := weak_eq_of_kruzkov_bound hF hu hub hφ
  have hkf_m : AEStronglyMeasurable (fun p ↦ kruzkovVectorFlux F k (u p)) (volume.restrict D) := by
    have hcont : Continuous (fun r : ℝ ↦ kruzkovVectorFlux F k r) := by
      have : (fun r : ℝ ↦ kruzkovVectorFlux F k r) =
          fun r ↦ kruzkovPosFlux F r k + kruzkovPosFlux F k r := funext fun r ↦ by
        rw [kruzkovPosFlux_eq_half_add, kruzkovPosFlux_swap_eq_half_sub, ← smul_add,
          add_add_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
      rw [this]
      exact ((hF.continuous.comp (continuous_id.max continuous_const)).sub continuous_const).add
        ((hF.continuous.comp (continuous_const.max continuous_id)).sub hF.continuous)
    exact hcont.comp_aestronglyMeasurable hu_m
  have hkf_b : ∀ᵐ p ∂volume.restrict D, ‖kruzkovVectorFlux F k (u p)‖ ≤ CF + ‖F k‖ := by
    filter_upwards [hFu_b] with p hp
    rw [kruzkovVectorFlux_apply, norm_smul]
    have hsn : ‖Real.sign (u p - k)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; rcases lt_trichotomy (u p - k) 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    exact (mul_le_mul hsn ((norm_sub_le _ _).trans (add_le_add hp le_rfl)) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have habs_m : AEStronglyMeasurable (fun p ↦ |u p - k|) (volume.restrict D) :=
    (hu_m.sub aestronglyMeasurable_const).norm
  have habs_b : ∀ᵐ p ∂volume.restrict D, ‖|u p - k|‖ ≤ B + |k| :=
    hub.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub (u p) k).trans (add_le_add hp le_rfl)
  have hi_k1 : IntegrableOn (fun p ↦ |u p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovVectorFlux F k (u p))) D volume :=
    (integrableOn_mul_deriv_t_of_ae_bound habs_m habs_b hφs).add
      (integrableOn_fderiv_x_of_ae_bound hkf_m hkf_b hφs)
  have hsub_m : AEStronglyMeasurable (fun p ↦ u p - k) (volume.restrict D) :=
    hu_m.sub aestronglyMeasurable_const
  have hsub_b : ∀ᵐ p ∂volume.restrict D, ‖u p - k‖ ≤ B + |k| :=
    hub.mono fun p hp ↦ (abs_sub (u p) k).trans (add_le_add hp le_rfl)
  have hFsub_m : AEStronglyMeasurable (fun p ↦ F (u p) - F k) (volume.restrict D) :=
    hu.locallyIntegrableOn_flux.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hFsub_b : ∀ᵐ p ∂volume.restrict D, ‖F (u p) - F k‖ ≤ CF + ‖F k‖ :=
    hFu_b.mono fun p hp ↦ (norm_sub_le _ _).trans (add_le_add hp le_rfl)
  have hi_k2 : IntegrableOn (fun p ↦ (u p - k) * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p) - F k)) D volume :=
    (integrableOn_mul_deriv_t_of_ae_bound hsub_m hsub_b hφs).add
      (integrableOn_fderiv_x_of_ae_bound hFsub_m hFsub_b hφs)
  have h2' : ∫ p in D, ((u p - k) * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p) - F k)) = 0 := by
    have hsplit : (fun p ↦ (u p - k) * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p) - F k)) =
        fun p ↦ (u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p))) -
          (k * deriv (fun t ↦ φ (t, p.2)) p.1 + fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F k)) :=
      funext fun p ↦ by rw [map_sub]; ring
    have hi_a : IntegrableOn (fun p ↦ u p * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p))) D volume :=
      (integrableOn_mul_deriv_t_of_ae_bound hu_m (hub.mono fun _ h ↦ h) hφs).add
        (integrableOn_fderiv_x_of_ae_bound
          hu.locallyIntegrableOn_flux.aestronglyMeasurable hFu_b hφs)
    have hi_dtk : IntegrableOn (fun p ↦ k * deriv (fun t ↦ φ (t, p.2)) p.1) D volume :=
      (integrable_deriv_t_smoothCompactTest hφs).integrableOn.const_mul k
    have hi_c : IntegrableOn (fun p ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F k)) D volume :=
      integrableOn_fderiv_x_of_ae_bound aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun _ ↦ le_rfl) hφs (g := fun _ ↦ F k)
    have hi_b : IntegrableOn (fun p ↦ k * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F k)) D volume := hi_dtk.add hi_c
    rw [hsplit, integral_sub hi_a hi_b, h2, integral_add hi_dtk hi_c,
      integral_const_mul, integral_deriv_t_smoothCompactTest_eq_zero hφs,
      integral_fderiv_x_smoothCompactTest_eq_zero hφs]; ring
  have hrew : (fun p ↦ (1 / 2 : ℝ) * ((|u p - k| + s * (u p - k)) *
        deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
          (kruzkovVectorFlux F k (u p) + s • (F (u p) - F k)))) =
      fun p ↦ (1 / 2 : ℝ) * ((|u p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovVectorFlux F k (u p))) +
        s * ((u p - k) * deriv (fun t ↦ φ (t, p.2)) p.1 +
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (F (u p) - F k))) := funext fun p ↦ by
    rw [map_add, map_smul, smul_eq_mul]; ring
  rw [hrew, integral_const_mul, integral_add hi_k1 (hi_k2.const_mul s), integral_const_mul, h2',
    mul_zero, add_zero]
  exact mul_nonneg (by positivity) h1

private lemma half_kruzkov_pos_ineq {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : SatisfiesKruzkovEntropyOn D F u)
    {B : ℝ} (hub : ∀ᵐ p ∂volume.restrict D, |u p| ≤ B) (k : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsNonnegSmoothCompactTestOn D φ) :
    0 ≤ ∫ p in D, (max (u p - k) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) k)) := by
  have h := half_kruzkov_signed_ineq hF hu hub k 1 hφ
  refine h.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
  dsimp only
  rw [max_sub_zero_eq_half_add, kruzkovPosFlux_eq_half_add, map_smul, smul_eq_mul, one_smul]; ring

private lemma half_kruzkov_neg_ineq {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : SatisfiesKruzkovEntropyOn D F v)
    {B : ℝ} (hvb : ∀ᵐ p ∂volume.restrict D, |v p| ≤ B) (k : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsNonnegSmoothCompactTestOn D φ) :
    0 ≤ ∫ p in D, (max (k - v p) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F k (v p))) := by
  have h := half_kruzkov_signed_ineq hF hv hvb k (-1) hφ
  refine h.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
  dsimp only
  rw [max_sub_zero_swap_eq_half_sub, kruzkovPosFlux_swap_eq_half_sub, map_smul, smul_eq_mul,
    neg_one_smul, ← sub_eq_add_neg]; ring

end HalfKruzkov

/-! ### Section 3: Kružkov Doubling of Variables -/

section DoublingOfVariables

variable {d : ℕ}

private lemma measurePreserving_sub_right_prod (r : ℝ × EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p - r) volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_sub_right (volume.prod volume) r

private lemma measurePreserving_sub_left_prod (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ p - q) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (volume.measurePreserving_sub_left p.1).prod (volume.measurePreserving_sub_left p.2)

private lemma integral_sub_left_prod_eq_self (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∫ q, f (p - q) = ∫ q, f q := by
  let e : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun q ↦ p - q
      invFun := fun q ↦ p - q
      left_inv := fun q ↦ sub_sub_cancel p q
      right_inv := fun q ↦ sub_sub_cancel p q
      measurable_toFun := (continuous_const.sub continuous_id).measurable
      measurable_invFun := (continuous_const.sub continuous_id).measurable }
  exact (measurePreserving_sub_left_prod p).integral_comp e.measurableEmbedding f

private lemma ae_abs_indicator_le {D : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict D, |v p| ≤ B) :
    ∀ᵐ p ∂volume, |Set.indicator D v p| ≤ B := by
  rw [ae_iff]
  have hsub : {p | ¬ |Set.indicator D v p| ≤ B} ⊆ {p | ¬ |v p| ≤ B} ∩ D := fun p hp ↦ by
    by_cases hpD : p ∈ D
    · exact ⟨by simpa [Set.indicator_of_mem hpD] using hp, hpD⟩
    · exfalso; apply hp; simp [Set.indicator_of_notMem hpD, hB]
  exact measure_mono_null hsub (by rw [← Measure.restrict_apply' hD]; exact ae_iff.mp hvb)

private lemma doubling_pos_entropy_ineq_step
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F u)
    (hv : SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F v)
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p| ≤ B)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {δ₀ : ℝ} (hφ_min : ∀ p ∈ tsupport φ, 2 * δ₀ < p.1)
    {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ)
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_ts : tsupport ρ ⊆ Metric.closedBall 0 δ₀)
    {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ_cd : ContDiff ℝ ∞ κ) (hκ_cs : HasCompactSupport κ)
    (hκ_nn : ∀ x, 0 ≤ κ x) (hκ_ts : tsupport κ ⊆ Metric.closedBall 0 1) :
    0 ≤ ∫ r : ℝ × EuclideanSpace ℝ (Fin d), (ρ r.1 * κ r.2) *
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        (max (u p - Set.indicator (Set.Ioi (0 : ℝ) ×ˢ Set.univ) v (p - r)) 0 *
            deriv (fun t ↦ φ (t, p.2)) p.1 +
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
            (kruzkovPosFlux F (u p)
              (Set.indicator (Set.Ioi (0 : ℝ) ×ˢ Set.univ) v (p - r)))) := by
  let D : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hφs := hφ.isSmoothCompactTestOn
  have hφ1 : ContDiff ℝ 1 φ := hφs.contDiff.of_le (by simp)
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  have hκ1 : ContDiff ℝ 1 κ := hκ_cd.of_le (by simp)
  let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) → (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p q ↦ φ p * ρ (p.1 - q.1) * κ (p.2 - q.2)
  have hΦ_test_p : ∀ q, IsNonnegSmoothCompactTestOn D (fun p ↦ Φ p q) := fun q ↦
    ⟨⟨((hφs.contDiff.mul (hρ_cd.comp (contDiff_fst.sub contDiff_const))).mul
        (hκ_cd.comp (contDiff_snd.sub contDiff_const))),
      HasCompactSupport.of_support_subset_isCompact hφs.hasCompactSupport.isCompact fun p hp ↦
        subset_tsupport φ fun h0 ↦ Function.mem_support.mp hp (by simp [Φ, h0]),
      fun p hp ↦ hφs.tsupport_subset (closure_minimal
        (fun p' hp' ↦ subset_tsupport φ fun h0 ↦ Function.mem_support.mp hp' (by simp [Φ, h0]))
        (isClosed_tsupport φ) hp)⟩,
      fun p ↦ mul_nonneg (mul_nonneg (hφ.nonneg p) (hρ_nn _)) (hκ_nn _)⟩
  have hΦ_test_q : ∀ p, IsNonnegSmoothCompactTestOn D (fun q ↦ Φ p q) := fun p ↦ by
    refine ⟨⟨((contDiff_const.mul (hρ_cd.comp (contDiff_const.sub contDiff_fst))).mul
        (hκ_cd.comp (contDiff_const.sub contDiff_snd))),
      HasCompactSupport.of_support_subset_isCompact
        ((ProperSpace.isCompact_closedBall p.1 δ₀).prod (ProperSpace.isCompact_closedBall p.2 1))
        fun q hq ↦ ?_,
      fun q hq ↦ ?_⟩,
      fun q ↦ mul_nonneg (mul_nonneg (hφ.nonneg p) (hρ_nn _)) (hκ_nn _)⟩
    · have hρm : p.1 - q.1 ∈ Function.support ρ := fun h0 ↦
        Function.mem_support.mp hq (by simp [Φ, h0])
      have hκm : p.2 - q.2 ∈ Function.support κ := fun h0 ↦
        Function.mem_support.mp hq (by simp [Φ, h0])
      have hρq := hρ_ts (subset_tsupport ρ hρm)
      have hκq := hκ_ts (subset_tsupport κ hκm)
      rw [Metric.mem_closedBall, dist_zero_right] at hρq hκq
      exact ⟨by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hρq,
        by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hκq⟩
    · by_cases hp : p ∈ tsupport φ
      · have hsub : tsupport (fun q ↦ Φ p q) ⊆ Metric.closedBall p.1 δ₀ ×ˢ Set.univ :=
          closure_minimal (fun q' hq' ↦ by
            have hρm : p.1 - q'.1 ∈ Function.support ρ := fun h0 ↦
              Function.mem_support.mp hq' (by simp [Φ, h0])
            have hρq := hρ_ts (subset_tsupport ρ hρm)
            rw [Metric.mem_closedBall, dist_zero_right] at hρq
            exact ⟨by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hρq, trivial⟩)
            (Metric.isClosed_closedBall.prod isClosed_univ)
        have hq1 := (hsub hq).1
        rw [Metric.mem_closedBall, Real.dist_eq] at hq1
        exact ⟨Set.mem_Ioi.mpr
          (by linarith [hφ_min p hp, (abs_le.mp hq1).1, abs_nonneg (q.1 - p.1)]), trivial⟩
      · have h0 : (fun q ↦ Φ p q) = 0 := funext fun q ↦ by
          simp [Φ, eq_zero_of_notMem_tsupport hp]
        rw [h0, tsupport_zero] at hq; exact hq.elim
  have hdt_p : ∀ p q : ℝ × EuclideanSpace ℝ (Fin d), deriv (fun t ↦ Φ (t, p.2) q) p.1 =
      deriv (fun t ↦ φ (t, p.2)) p.1 * ρ (p.1 - q.1) * κ (p.2 - q.2) +
        φ p * deriv ρ (p.1 - q.1) * κ (p.2 - q.2) := fun p q ↦ by
    have hd1 : HasDerivAt (fun t ↦ φ (t, p.2)) (deriv (fun t ↦ φ (t, p.2)) p.1) p.1 :=
      ((hφ1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1).hasDerivAt
    have hd2 : HasDerivAt (fun t ↦ ρ (t - q.1)) (deriv ρ (p.1 - q.1)) p.1 := by
      have hc := (hρ1.differentiable one_ne_zero (p.1 - q.1)).hasDerivAt.comp p.1
        ((hasDerivAt_id p.1).sub_const q.1)
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    convert ((hd1.mul hd2).mul_const (κ (p.2 - q.2))).deriv using 1; ring
  have hdt_q : ∀ p q : ℝ × EuclideanSpace ℝ (Fin d), deriv (fun s ↦ Φ p (s, q.2)) q.1 =
      -(φ p * deriv ρ (p.1 - q.1) * κ (p.2 - q.2)) := fun p q ↦ by
    have hd2 : HasDerivAt (fun s ↦ ρ (p.1 - s)) (-deriv ρ (p.1 - q.1)) q.1 := by
      have hc := (hρ1.differentiable one_ne_zero (p.1 - q.1)).hasDerivAt.comp q.1
        ((hasDerivAt_const q.1 p.1).sub (hasDerivAt_id q.1))
      simpa only [Function.comp_def, id_eq, zero_sub, mul_neg, mul_one] using hc
    convert ((hd2.const_mul (φ p)).mul_const (κ (p.2 - q.2))).deriv using 1; ring
  have hdx_p : ∀ (p q : ℝ × EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (fun x ↦ Φ (p.1, x) q) p.2 w =
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 w * ρ (p.1 - q.1) * κ (p.2 - q.2) +
          φ p * ρ (p.1 - q.1) * fderiv ℝ κ (p.2 - q.2) w := fun p q w ↦ by
    have hf1 : HasFDerivAt (fun x ↦ φ (p.1, x)) (fderiv ℝ (fun x ↦ φ (p.1, x)) p.2) p.2 :=
      ((hφ1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2).hasFDerivAt
    have hf2 : HasFDerivAt (fun x ↦ κ (x - q.2)) (fderiv ℝ κ (p.2 - q.2)) p.2 := by
      have hc := (hκ1.differentiable one_ne_zero (p.2 - q.2)).hasFDerivAt.comp p.2
        ((hasFDerivAt_id p.2).sub_const q.2)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hc
    have heq := DFunLike.congr_fun ((hf1.mul_const (ρ (p.1 - q.1))).mul hf2).fderiv w
    change fderiv ℝ (fun x ↦ Φ (p.1, x) q) p.2 w = _ at heq
    simp only [add_apply, smul_apply, smul_eq_mul] at heq
    linarith
  have hdx_q : ∀ (p q : ℝ × EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (fun y ↦ Φ p (q.1, y)) q.2 w =
        -(φ p * ρ (p.1 - q.1) * fderiv ℝ κ (p.2 - q.2) w) := fun p q w ↦ by
    have hf2 : HasFDerivAt (fun y ↦ κ (p.2 - y)) (-(fderiv ℝ κ (p.2 - q.2))) q.2 := by
      have hc := (hκ1.differentiable one_ne_zero (p.2 - q.2)).hasFDerivAt.comp q.2
        ((hasFDerivAt_const p.2 q.2).sub (hasFDerivAt_id q.2))
      simpa only [Function.comp_def, id_eq, zero_sub, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.comp_id] using hc
    have heq := DFunLike.congr_fun (hf2.const_mul (φ p * ρ (p.1 - q.1))).fderiv w
    change fderiv ℝ (fun y ↦ Φ p (q.1, y)) q.2 w = _ at heq
    simp only [smul_apply, neg_apply, smul_eq_mul] at heq
    linarith
  let μD := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict D
  let H₁ : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun pq ↦ max (u pq.1 - v pq.2) 0 * deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1 +
      fderiv ℝ (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2 (kruzkovPosFlux F (u pq.1) (v pq.2))
  let H₂ : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun pq ↦ max (u pq.1 - v pq.2) 0 * deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1 +
      fderiv ℝ (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2 (kruzkovPosFlux F (u pq.1) (v pq.2))
  obtain ⟨Rφ, hRφ⟩ := hφs.hasCompactSupport.isCompact.isBounded.subset_closedBall
    (0 : ℝ × EuclideanSpace ℝ (Fin d))
  let K : Set ((ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d))) :=
    Metric.closedBall 0 (max Rφ 0) ×ˢ Metric.closedBall 0 (max Rφ 0 + max δ₀ 1)
  have hK_comp : IsCompact K :=
    (ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _)
  have hK_zero : ∀ pq ∉ K,
      deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1 = 0 ∧
      deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1 = 0 ∧
      (∀ w, fderiv ℝ (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2 w = 0) ∧
      (∀ w, fderiv ℝ (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2 w = 0) := fun pq hpq ↦ by
    have hnot : pq.1 ∉ tsupport φ ∨ pq.1.1 - pq.2.1 ∉ tsupport ρ ∨
        pq.1.2 - pq.2.2 ∉ tsupport κ := by
      by_contra hall; push Not at hall
      apply hpq
      have h1 : pq.1 ∈ Metric.closedBall 0 (max Rφ 0) :=
        Metric.closedBall_subset_closedBall (le_max_left Rφ 0) (hRφ hall.1)
      have h2ρ : |pq.1.1 - pq.2.1| ≤ δ₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hρ_ts hall.2.1
      have h2κ : ‖pq.1.2 - pq.2.2‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hκ_ts hall.2.2
      have hdiff : ‖pq.1 - pq.2‖ ≤ max δ₀ 1 := by
        rw [Prod.norm_def]
        exact max_le (h2ρ.trans (le_max_left _ _)) (h2κ.trans (le_max_right _ _))
      refine ⟨h1, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      have htri := norm_sub_le pq.1 (pq.1 - pq.2)
      rw [sub_sub_cancel] at htri; linarith
    rcases hnot with h1 | h2 | h3
    · have hf0 := eq_zero_of_notMem_tsupport h1
      have hfd0 := fderiv_eq_zero_of_notMem_tsupport h1
      have hdt0 : deriv (fun t ↦ φ (t, pq.1.2)) pq.1.1 = 0 := by
        rw [deriv_fst_eq_fderiv hφ1 pq.1, hfd0]; simp
      have hdx0 : ∀ w, fderiv ℝ (fun x ↦ φ (pq.1.1, x)) pq.1.2 w = 0 := fun w ↦ by
        rw [fderiv_x_eq_comp_inr hφ1 pq.1, hfd0]; simp
      exact ⟨by simp [hdt_p, hf0, hdt0], by simp [hdt_q, hf0],
        fun w ↦ by simp [hdx_p, hf0, hdx0 w], fun w ↦ by simp [hdx_q, hf0]⟩
    · exact ⟨by simp [hdt_p, eq_zero_of_notMem_tsupport h2, deriv_eq_zero_of_notMem_tsupport h2],
        by simp [hdt_q, deriv_eq_zero_of_notMem_tsupport h2],
        fun w ↦ by simp [hdx_p, eq_zero_of_notMem_tsupport h2],
        fun w ↦ by simp [hdx_q, eq_zero_of_notMem_tsupport h2]⟩
    · exact ⟨by simp [hdt_p, eq_zero_of_notMem_tsupport h3],
        by simp [hdt_q, eq_zero_of_notMem_tsupport h3],
        fun w ↦ by
          simp [hdx_p, eq_zero_of_notMem_tsupport h3, fderiv_eq_zero_of_notMem_tsupport h3],
        fun w ↦ by simp [hdx_q, fderiv_eq_zero_of_notMem_tsupport h3]⟩
  have hdt_φ_cont := continuous_deriv_t_of_contDiff hφ1
  have hdx_φ_cont := continuous_fderiv_x_clm hφ1
  have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable.comp_fst (ν := μD)
  have hv_m := hv.locallyIntegrableOn.aestronglyMeasurable.comp_snd (μ := μD)
  have huv_b : ∀ᵐ pq ∂μD.prod μD, |u pq.1| ≤ B ∧ |v pq.2| ≤ B :=
    (Measure.quasiMeasurePreserving_fst.ae hub).and (Measure.quasiMeasurePreserving_snd.ae hvb)
  obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hpos_m : AEStronglyMeasurable (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) ↦ kruzkovPosFlux F (u pq.1) (v pq.2)) (μD.prod μD) :=
    ((hF.continuous.comp (continuous_fst.max continuous_snd)).sub
      (hF.continuous.comp continuous_snd)).comp_aestronglyMeasurable (hu_m.prodMk hv_m)
  have hpos_b : ∀ᵐ pq ∂μD.prod μD, ‖kruzkovPosFlux F (u pq.1) (v pq.2)‖ ≤ 2 * max CF 0 := by
    filter_upwards [huv_b] with pq ⟨hp, hq⟩
    have hmax : |max (u pq.1) (v pq.2)| ≤ B := by
      rw [abs_le] at hp hq ⊢; exact ⟨le_max_of_le_left hp.1, max_le hp.2 hq.2⟩
    rw [kruzkovPosFlux_apply]
    exact (norm_sub_le _ _).trans
      ((add_le_add ((hCF _ (abs_le.mp hmax)).trans (le_max_left _ _))
        ((hCF _ (abs_le.mp hq)).trans (le_max_left _ _))).trans_eq (two_mul _).symm)
  have hmax_m : AEStronglyMeasurable (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) ↦ max (u pq.1 - v pq.2) 0) (μD.prod μD) :=
    (hu_m.sub hv_m).sup aestronglyMeasurable_const
  have hmax_b : ∀ᵐ pq ∂μD.prod μD, ‖max (u pq.1 - v pq.2) 0‖ ≤ 2 * B := by
    filter_upwards [huv_b] with pq ⟨hp, hq⟩
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(abs_le.mp hp).2, (abs_le.mp hq).1]) (by linarith)
  have hcA : Continuous (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) ↦ deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1) := by
    simp_rw [hdt_p]
    exact ((hdt_φ_cont.comp continuous_fst).mul
      (hρ_cd.continuous.comp ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)))).mul
      (hκ_cd.continuous.comp ((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)))
      |>.add (((hφs.contDiff.continuous.comp continuous_fst).mul
        ((hρ1.continuous_deriv le_rfl).comp ((continuous_fst.comp continuous_fst).sub
          (continuous_fst.comp continuous_snd)))).mul
        (hκ_cd.continuous.comp ((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd))))
  have hcB : Continuous (fun pq : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) ↦ deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1) := by
    simp_rw [hdt_q]
    exact (((hφs.contDiff.continuous.comp continuous_fst).mul
      ((hρ1.continuous_deriv le_rfl).comp ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)))).mul
      (hκ_cd.continuous.comp ((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)))).neg
  let clmC : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun pq ↦
    (ρ (pq.1.1 - pq.2.1) * κ (pq.1.2 - pq.2.2)) •
      ((fderiv ℝ φ pq.1).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) +
    (φ pq.1 * ρ (pq.1.1 - pq.2.1)) • fderiv ℝ κ (pq.1.2 - pq.2.2)
  let clmD : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun pq ↦
    (-(φ pq.1 * ρ (pq.1.1 - pq.2.1))) • fderiv ℝ κ (pq.1.2 - pq.2.2)
  have hcC : Continuous clmC :=
    (((hρ_cd.continuous.comp ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd))).mul
      (hκ_cd.continuous.comp ((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)))).smul (hdx_φ_cont.comp continuous_fst)).add
    (((hφs.contDiff.continuous.comp continuous_fst).mul
      (hρ_cd.continuous.comp ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)))).smul
      ((hκ1.continuous_fderiv one_ne_zero).comp ((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd))))
  have hcD : Continuous clmD :=
    (((hφs.contDiff.continuous.comp continuous_fst).mul
      (hρ_cd.continuous.comp ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)))).neg).smul
      ((hκ1.continuous_fderiv one_ne_zero).comp ((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)))
  have hclmC_eq : ∀ pq w,
      fderiv ℝ (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2 w = clmC pq w := fun pq w ↦ by
    rw [hdx_p, add_apply, smul_apply, smul_apply, ← fderiv_x_eq_comp_inr hφ1 pq.1,
      smul_eq_mul, smul_eq_mul]
    ring
  have hclmD_eq : ∀ pq w,
      fderiv ℝ (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2 w = clmD pq w := fun pq w ↦ by
    rw [hdx_q, smul_apply, smul_eq_mul]; ring
  have hK_fin : (μD.prod μD) K ≠ (∞ : ℝ≥0∞) := by
    have hle : (μD.prod μD) K ≤ (volume : Measure ((ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)))) K := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self K
    exact (hle.trans_lt hK_comp.measure_lt_top).ne
  obtain ⟨cA, hcA_b⟩ := hK_comp.exists_bound_of_continuousOn hcA.continuousOn
  obtain ⟨cB, hcB_b⟩ := hK_comp.exists_bound_of_continuousOn hcB.continuousOn
  obtain ⟨cC, hcC_b⟩ := hK_comp.exists_bound_of_continuousOn hcC.continuousOn
  obtain ⟨cD, hcD_b⟩ := hK_comp.exists_bound_of_continuousOn hcD.continuousOn
  let C₁ := max (max (max cA cB) (max cC cD)) 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hdom : Integrable (Set.indicator K (fun _ ↦ (2 * B + 2 * max CF 0) * C₁)) (μD.prod μD) :=
    (integrableOn_const hK_fin).integrable_indicator hK_comp.measurableSet
  have hH₁_int : Integrable H₁ (μD.prod μD) := by
    have hm : AEStronglyMeasurable H₁ (μD.prod μD) := by
      have : H₁ = fun pq ↦ max (u pq.1 - v pq.2) 0 * deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1 +
          clmC pq (kruzkovPosFlux F (u pq.1) (v pq.2)) := funext fun pq ↦ by simp [H₁, hclmC_eq]
      rw [this]
      exact (hmax_m.mul hcA.aestronglyMeasurable).add
        (aestronglyMeasurable_clm_apply hcC.aestronglyMeasurable hpos_m)
    refine hdom.mono hm ?_
    filter_upwards [hmax_b, hpos_b] with pq hm hp
    by_cases hmem : pq ∈ K
    · have hdom_nn : 0 ≤ (2 * B + 2 * max CF 0) * C₁ :=
        mul_nonneg (add_nonneg (mul_nonneg zero_le_two hB)
          (mul_nonneg zero_le_two (le_max_right CF 0))) hC₁_nn
      rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hdom_nn]
      have h1 : ‖max (u pq.1 - v pq.2) 0 * deriv (fun t ↦ Φ (t, pq.1.2) pq.2) pq.1.1‖ ≤
          2 * B * C₁ := by
        rw [norm_mul]
        exact mul_le_mul hm ((hcA_b pq hmem).trans ((le_max_left cA cB).trans
          ((le_max_left _ _).trans (le_max_left _ _)))) (norm_nonneg _) (by positivity)
      have h2 : ‖fderiv ℝ (fun x ↦ Φ (pq.1.1, x) pq.2) pq.1.2
          (kruzkovPosFlux F (u pq.1) (v pq.2))‖ ≤ 2 * max CF 0 * C₁ := by
        rw [hclmC_eq]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul ((hcC_b pq hmem).trans ((le_max_left cC cD).trans
            ((le_max_right _ _).trans (le_max_left _ _)))) hp (norm_nonneg _)
            (le_max_right _ _)).trans_eq (mul_comm _ _))
      dsimp only [H₁]
      exact (norm_add_le _ _).trans (by linarith)
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      simp [H₁, (hK_zero pq hmem).1, (hK_zero pq hmem).2.2.1]
  have hH₂_int : Integrable H₂ (μD.prod μD) := by
    have hm : AEStronglyMeasurable H₂ (μD.prod μD) := by
      have : H₂ = fun pq ↦ max (u pq.1 - v pq.2) 0 * deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1 +
          clmD pq (kruzkovPosFlux F (u pq.1) (v pq.2)) := funext fun pq ↦ by simp [H₂, hclmD_eq]
      rw [this]
      exact (hmax_m.mul hcB.aestronglyMeasurable).add
        (aestronglyMeasurable_clm_apply hcD.aestronglyMeasurable hpos_m)
    refine hdom.mono hm ?_
    filter_upwards [hmax_b, hpos_b] with pq hm hp
    by_cases hmem : pq ∈ K
    · have hdom_nn : 0 ≤ (2 * B + 2 * max CF 0) * C₁ :=
        mul_nonneg (add_nonneg (mul_nonneg zero_le_two hB)
          (mul_nonneg zero_le_two (le_max_right CF 0))) hC₁_nn
      rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hdom_nn]
      have h1 : ‖max (u pq.1 - v pq.2) 0 * deriv (fun s ↦ Φ pq.1 (s, pq.2.2)) pq.2.1‖ ≤
          2 * B * C₁ := by
        rw [norm_mul]
        exact mul_le_mul hm ((hcB_b pq hmem).trans ((le_max_right cA cB).trans
          ((le_max_left _ _).trans (le_max_left _ _)))) (norm_nonneg _) (by positivity)
      have h2 : ‖fderiv ℝ (fun y ↦ Φ pq.1 (pq.2.1, y)) pq.2.2
          (kruzkovPosFlux F (u pq.1) (v pq.2))‖ ≤ 2 * max CF 0 * C₁ := by
        rw [hclmD_eq]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul ((hcD_b pq hmem).trans ((le_max_right cC cD).trans
            ((le_max_right _ _).trans (le_max_left _ _)))) hp (norm_nonneg _)
            (le_max_right _ _)).trans_eq (mul_comm _ _))
      dsimp only [H₂]
      exact (norm_add_le _ _).trans (by linarith)
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      simp [H₂, (hK_zero pq hmem).2.1, (hK_zero pq hmem).2.2.2]
  have hint1_nn : 0 ≤ ∫ pq, H₁ pq ∂μD.prod μD := by
    rw [integral_prod_symm _ hH₁_int]
    exact integral_nonneg fun q ↦ half_kruzkov_pos_ineq hF hu hub (v q) (hΦ_test_p q)
  have hint2_nn : 0 ≤ ∫ pq, H₂ pq ∂μD.prod μD := by
    rw [integral_prod _ hH₂_int]
    exact integral_nonneg fun p ↦ half_kruzkov_neg_ineq hF hv hvb (u p) (hΦ_test_q p)
  have hsum_nn : 0 ≤ ∫ pq, (H₁ pq + H₂ pq) ∂μD.prod μD := by
    rw [integral_add hH₁_int hH₂_int]; linarith
  let v_ext : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator D v
  let G : (ℝ × EuclideanSpace ℝ (Fin d)) → (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p q ↦ (ρ (p.1 - q.1) * κ (p.2 - q.2)) *
      (max (u p - v_ext q) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext q)))
  have hH₁₂_int : Integrable (fun pq ↦ H₁ pq + H₂ pq) (μD.prod μD) := hH₁_int.add hH₂_int
  rw [integral_prod _ hH₁₂_int] at hsum_nn
  have hinner_eq : ∀ p, ∫ q, (H₁ (p, q) + H₂ (p, q)) ∂μD = ∫ q, G p q := fun p ↦ by
    dsimp only [μD]
    have hcongr : ∫ q in D, (H₁ (p, q) + H₂ (p, q)) = ∫ q in D, G p q :=
      setIntegral_congr_fun hD_meas fun q hq ↦ by
        simp only [H₁, H₂, G, v_ext, Set.indicator_of_mem hq, hdt_p, hdt_q, hdx_p, hdx_q]; ring
    rw [hcongr]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
    by_cases hp : p ∈ tsupport φ
    · by_cases hρ : p.1 - q.1 ∈ tsupport ρ
      · exfalso
        have hρb := hρ_ts hρ
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hρb
        exact hq ⟨Set.mem_Ioi.mpr
          (by linarith [hφ_min p hp, (abs_le.mp hρb).2, abs_nonneg (p.1 - q.1)]), trivial⟩
      · simp [G, eq_zero_of_notMem_tsupport hρ]
    · have hfd0 := fderiv_eq_zero_of_notMem_tsupport hp
      have hdt0 : deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
        rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
      have hdx0 : fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext q)) = 0 := by
        rw [fderiv_x_eq_comp_inr hφ1 p, hfd0]; simp
      simp only [G, hdt0, hdx0, mul_zero, add_zero]
  simp_rw [hinner_eq] at hsum_nn
  -- Integrability of (p, r) ↦ G p (p - r) on μD × volume for Fubini
  have hmp_sub : MeasurePreserving (fun pr : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) ↦ (pr.1, pr.1 - pr.2)) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product continuous_sub.measurable
      (Filter.Eventually.of_forall fun p ↦ (measurePreserving_sub_left_prod p).map_eq)
  have hqmp_sub : QuasiMeasurePreserving
      (fun pr : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦ pr.1 - pr.2)
      (μD.prod volume) volume :=
    (Measure.quasiMeasurePreserving_snd.comp hmp_sub.quasiMeasurePreserving).mono_left
      (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous
  have hG_int : Integrable (fun pr : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin d)) ↦ G pr.1 (pr.1 - pr.2)) (μD.prod volume) := by
    let Kpr := tsupport φ ×ˢ (Metric.closedBall (0 : ℝ) δ₀ ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hKpr_comp : IsCompact Kpr :=
      hφs.hasCompactSupport.isCompact.prod
        ((ProperSpace.isCompact_closedBall 0 δ₀).prod (ProperSpace.isCompact_closedBall 0 1))
    have hKpr_fin : (μD.prod volume) Kpr ≠ (∞ : ℝ≥0∞) := by
      have hle : (μD.prod volume) Kpr ≤ (volume : Measure ((ℝ × EuclideanSpace ℝ (Fin d)) ×
          (ℝ × EuclideanSpace ℝ (Fin d)))) Kpr := by
        rw [Measure.volume_eq_prod]; exact Measure.prod_mono Measure.restrict_le_self le_rfl _
      exact (hle.trans_lt hKpr_comp.measure_lt_top).ne
    have hsub_m : AEStronglyMeasurable
        (fun pr : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
          v_ext (pr.1 - pr.2)) (μD.prod volume) :=
      ((aestronglyMeasurable_indicator_iff hD_meas).mpr
        hv.locallyIntegrableOn.aestronglyMeasurable).comp_quasiMeasurePreserving hqmp_sub
    have hu_m' := hu.locallyIntegrableOn.aestronglyMeasurable.comp_fst
      (ν := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))))
    have hG_m : AEStronglyMeasurable (fun pr : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) ↦ G pr.1 (pr.1 - pr.2)) (μD.prod volume) := by
      have heq : (fun pr : (ℝ × EuclideanSpace ℝ (Fin d)) ×
          (ℝ × EuclideanSpace ℝ (Fin d)) ↦ G pr.1 (pr.1 - pr.2)) =
          fun pr ↦ (ρ pr.2.1 * κ pr.2.2) *
            (max (u pr.1 - v_ext (pr.1 - pr.2)) 0 * deriv (fun t ↦ φ (t, pr.1.2)) pr.1.1 +
              ((fderiv ℝ φ pr.1).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
                (kruzkovPosFlux F (u pr.1) (v_ext (pr.1 - pr.2)))) := funext fun pr ↦ by
        simp [G, fderiv_x_eq_comp_inr hφ1]
      rw [heq]
      exact (((hρ_cd.continuous.comp (continuous_fst.comp continuous_snd)).mul
          (hκ_cd.continuous.comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable).mul
        ((((hu_m'.sub hsub_m).sup aestronglyMeasurable_const).mul
          (hdt_φ_cont.comp continuous_fst).aestronglyMeasurable).add
          (aestronglyMeasurable_clm_apply
            (hdx_φ_cont.comp continuous_fst).aestronglyMeasurable
            (((hF.continuous.comp (continuous_fst.max continuous_snd)).sub
              (hF.continuous.comp continuous_snd)).comp_aestronglyMeasurable
                (hu_m'.prodMk hsub_m))))
    have huv_b' : ∀ᵐ pr ∂μD.prod volume, |u pr.1| ≤ B ∧ |v_ext (pr.1 - pr.2)| ≤ B :=
      (Measure.quasiMeasurePreserving_fst.ae hub).and
        (hqmp_sub.ae (ae_abs_indicator_le hD_meas hB hvb))
    obtain ⟨Cρ, hCρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
    obtain ⟨Cκ, hCκ⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
    obtain ⟨Cdt, hCdt⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdt_φ_cont.continuousOn
    obtain ⟨Cdx, hCdx⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdx_φ_cont.continuousOn
    let M2 := max Cρ 0 * max Cκ 0 * (2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0)
    have hM2_nn : 0 ≤ M2 := by positivity
    refine ((integrableOn_const (C := M2) hKpr_fin).integrable_indicator
      hKpr_comp.measurableSet).mono hG_m ?_
    filter_upwards [huv_b'] with pr ⟨hp, hq⟩
    by_cases hmem : pr ∈ Kpr
    · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hM2_nn]
      simp only [G, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]
      rw [norm_mul]
      have h1 : ‖ρ pr.2.1 * κ pr.2.2‖ ≤ max Cρ 0 * max Cκ 0 := by
        rw [norm_mul]
        exact mul_le_mul ((hCρ pr.2.1).trans (le_max_left _ _))
          ((hCκ pr.2.2).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      have h2 : ‖max (u pr.1 - v_ext (pr.1 - pr.2)) 0 * deriv (fun t ↦ φ (t, pr.1.2)) pr.1.1‖ ≤
          2 * B * max Cdt 0 := by
        rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        exact mul_le_mul (max_le (by linarith [(abs_le.mp hp).2, (abs_le.mp hq).1]) (by linarith))
          ((hCdt pr.1 hmem.1).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      have hmax : |max (u pr.1) (v_ext (pr.1 - pr.2))| ≤ B := by
        rw [abs_le] at hp hq ⊢; exact ⟨le_max_of_le_left hp.1, max_le hp.2 hq.2⟩
      have h3 : ‖fderiv ℝ (fun x ↦ φ (pr.1.1, x)) pr.1.2
          (kruzkovPosFlux F (u pr.1) (v_ext (pr.1 - pr.2)))‖ ≤ 2 * max CF 0 * max Cdx 0 := by
        rw [fderiv_x_eq_comp_inr hφ1 pr.1]
        have hpf : ‖kruzkovPosFlux F (u pr.1) (v_ext (pr.1 - pr.2))‖ ≤ 2 * max CF 0 := by
          rw [kruzkovPosFlux_apply]
          exact (norm_sub_le _ _).trans
            ((add_le_add ((hCF _ (abs_le.mp hmax)).trans (le_max_left _ _))
              ((hCF _ (abs_le.mp hq)).trans (le_max_left _ _))).trans_eq (two_mul _).symm)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul ((hCdx pr.1 hmem.1).trans (le_max_left _ _)) hpf (norm_nonneg _)
            (le_max_right _ _)).trans_eq (mul_comm _ _))
      exact mul_le_mul h1 ((norm_add_le _ _).trans (add_le_add h2 h3))
        (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      have hnot : pr.1 ∉ tsupport φ ∨ pr.2.1 ∉ tsupport ρ ∨ pr.2.2 ∉ tsupport κ := by
        by_contra hall; push Not at hall
        exact hmem ⟨hall.1, hρ_ts hall.2.1, hκ_ts hall.2.2⟩
      rcases hnot with h1 | h2 | h3
      · have hfd0 := fderiv_eq_zero_of_notMem_tsupport h1
        have hdt0 : deriv (fun t ↦ φ (t, pr.1.2)) pr.1.1 = 0 := by
          rw [deriv_fst_eq_fderiv hφ1 pr.1, hfd0]; simp
        have hdx0 : fderiv ℝ (fun x ↦ φ (pr.1.1, x)) pr.1.2
            (kruzkovPosFlux F (u pr.1) (v_ext (pr.1 - pr.2))) = 0 := by
          rw [fderiv_x_eq_comp_inr hφ1 pr.1, hfd0]; simp
        simp only [G, hdt0, hdx0, mul_zero, add_zero, norm_zero, le_rfl]
      · simp only [G, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel,
          eq_zero_of_notMem_tsupport h2, zero_mul, norm_zero, le_rfl]
      · simp only [G, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel,
          eq_zero_of_notMem_tsupport h3, mul_zero, zero_mul, norm_zero, le_rfl]
  have hsub_eq : ∫ p in D, ∫ q, G p q = ∫ r, ∫ p in D, G p (p - r) := by
    have h1 : ∀ p, ∫ q, G p q = ∫ r, G p (p - r) := fun p ↦
      (integral_sub_left_prod_eq_self (fun q ↦ G p q) p).symm
    simp_rw [h1]
    rw [← integral_prod _ hG_int, integral_prod_symm _ hG_int]
  rw [hsub_eq] at hsum_nn
  refine hsum_nn.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_))
  simp only [G, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel, integral_const_mul]; rfl

/-- **Kružkov doubling-of-variables positive-part entropy inequality**: for a $C^1$ flux $F$ and
two a.e. uniformly bounded Kružkov entropy solutions $u, v$ on $(0, \infty) \times \mathbb{R}^d$,
the positive difference $(u - v)_+$ satisfies the distributional entropy inequality with flux
`kruzkovPosFlux F u v`. -/
theorem kruzkov_doubling_pos_ineq {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F u)
    (hv : SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F v)
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p| ≤ B)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      (max (u p - v p) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v p))) := by
  let D : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hφs := hφ.isSmoothCompactTestOn
  have hφ1 : ContDiff ℝ 1 φ := hφs.contDiff.of_le (by simp)
  by_cases hemp : (tsupport φ).Nonempty
  · obtain ⟨p₀, hp₀, hp₀_min⟩ := hφs.hasCompactSupport.isCompact.exists_isMinOn hemp
      continuous_fst.continuousOn
    have hp₀_pos : 0 < p₀.1 := (hφs.tsupport_subset hp₀).1
    let δ₀ : ℝ := min (p₀.1 / 3) 1
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) zero_lt_one
    have hφ_min : ∀ p ∈ tsupport φ, 2 * δ₀ < p.1 := fun p hp ↦ by
      have hle : δ₀ ≤ p₀.1 / 3 := min_le_left _ _
      have hmin : p₀.1 ≤ p.1 := hp₀_min hp
      linarith
    let v_ext : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator D v
    have hv_ext_b : ∀ᵐ x ∂volume, |v_ext x| ≤ B := ae_abs_indicator_le hD_meas hB hvb
    obtain ⟨Rφ, hRφ⟩ := hφs.hasCompactSupport.isCompact.isBounded.subset_closedBall
      (0 : ℝ × EuclideanSpace ℝ (Fin d))
    let K' : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
      D ∩ Metric.closedBall 0 (max Rφ 0 + 2)
    let vK : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator K' v
    have hvK_int : Integrable vK volume := by
      have hK'_fin : volume K' ≠ (∞ : ℝ≥0∞) :=
        ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
      have hv_on : IntegrableOn v K' volume := by
        refine Integrable.mono (integrableOn_const (C := B) hK'_fin)
          (hv.locallyIntegrableOn.aestronglyMeasurable.mono_set Set.inter_subset_left) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hvb] with p hp
        simpa [Real.norm_of_nonneg hB] using hp
      exact hv_on.integrable_indicator (hD_meas.inter measurableSet_closedBall)
    let I : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
      ∫ p in D, (max (u p - v_ext (p - r)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext (p - r))))
    have hI0 : I 0 = ∫ p in D, (max (u p - v p) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v p))) :=
      setIntegral_congr_fun hD_meas fun p hp ↦ by simp [v_ext, Set.indicator_of_mem hp]
    rw [← hI0]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hdt_φ_cont := continuous_deriv_t_of_contDiff hφ1
    have hdx_φ_cont := continuous_fderiv_x_clm hφ1
    obtain ⟨Cdt, hCdt⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdt_φ_cont.continuousOn
    obtain ⟨Cdx, hCdx⟩ :=
      hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn hdx_φ_cont.continuousOn
    obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    let MF := sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B)
    have hMF_nn : 0 ≤ MF := by
      have hbdd := (isCompact_Icc (a := -B) (b := B)).bddAbove_image
        (hF.continuous_deriv le_rfl).norm.continuousOn
      exact (norm_nonneg (deriv F 0)).trans (le_csSup hbdd ⟨0, ⟨by linarith, hB⟩, rfl⟩)
    let Ctot := max Cdt 0 + max Cdx 0 * MF + 1
    have hCtot_pos : 0 < Ctot := by positivity
    have htend : Filter.Tendsto
        (fun h : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ p, ‖vK (p - h) - vK p‖)
        (nhds 0) (nhds 0) := by
      simp_rw [Measure.volume_eq_prod]
      exact tendsto_integral_norm_comp_sub
        (Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin d)) ▸ hvK_int)
    rw [Metric.tendsto_nhds_nhds] at htend
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htend (η / Ctot) (div_pos hη hCtot_pos)
    let δ : ℝ := min δ₀ (min (δ₁ / 2) 1)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (by positivity) zero_lt_one)
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_lt_δ₁ : δ < δ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_ts, hρ_one⟩ := exists_unit_mollifier (E := ℝ) hδ_pos
    obtain ⟨κ, hκ_cd, hκ_cs, hκ_nn, hκ_ts, hκ_one⟩ :=
      exists_unit_mollifier (E := EuclideanSpace ℝ (Fin d)) hδ_pos
    have hstep := doubling_pos_entropy_ineq_step hF hu hv hB hub hvb hφ hφ_min
      hρ_cd hρ_cs hρ_nn (hρ_ts.trans (Metric.closedBall_subset_closedBall hδ_le_δ₀))
      hκ_cd hκ_cs hκ_nn (hκ_ts.trans (Metric.closedBall_subset_closedBall hδ_le_1))
    have hIntI : ∀ s : ℝ × EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun p ↦ max (u p - v_ext (p - s)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext (p - s)))) D volume :=
      fun s ↦ by
        have hvs_m : AEStronglyMeasurable (fun p ↦ v_ext (p - s)) (volume.restrict D) :=
          (((aestronglyMeasurable_indicator_iff hD_meas).mpr
            hv.locallyIntegrableOn.aestronglyMeasurable).comp_quasiMeasurePreserving
            (measurePreserving_sub_right_prod s).quasiMeasurePreserving).mono_measure
              Measure.restrict_le_self
        have hvs_b : ∀ᵐ p ∂volume.restrict D, |v_ext (p - s)| ≤ B :=
          ae_restrict_of_ae
            ((measurePreserving_sub_right_prod s).quasiMeasurePreserving.ae hv_ext_b)
        have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable
        have hmax_m : AEStronglyMeasurable (fun p ↦ max (u p - v_ext (p - s)) 0)
            (volume.restrict D) :=
          (hu_m.sub hvs_m).sup aestronglyMeasurable_const
        have hpos_m : AEStronglyMeasurable (fun p ↦ kruzkovPosFlux F (u p) (v_ext (p - s)))
            (volume.restrict D) :=
          ((hF.continuous.comp (continuous_fst.max continuous_snd)).sub
            (hF.continuous.comp continuous_snd)).comp_aestronglyMeasurable (hu_m.prodMk hvs_m)
        refine (integrableOn_mul_deriv_t_of_ae_bound (C := 2 * B) hmax_m
          ((hub.and hvs_b).mono fun p ⟨hp, hq⟩ ↦ by
            rw [Real.norm_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith [(abs_le.mp hp).2, (abs_le.mp hq).1]) (by linarith)) hφs).add
          (integrableOn_fderiv_x_of_ae_bound (C := 2 * max CF 0) hpos_m
            ((hub.and hvs_b).mono fun p ⟨hp, hq⟩ ↦ by
              have hmax : |max (u p) (v_ext (p - s))| ≤ B := by
                rw [abs_le] at hp hq ⊢; exact ⟨le_max_of_le_left hp.1, max_le hp.2 hq.2⟩
              rw [kruzkovPosFlux_apply]
              exact (norm_sub_le _ _).trans
                ((add_le_add ((hCF _ (abs_le.mp hmax)).trans (le_max_left _ _))
                  ((hCF _ (abs_le.mp hq)).trans (le_max_left _ _))).trans_eq
                  (two_mul _).symm)) hφs)
    have hI_le : ∀ r : ℝ × EuclideanSpace ℝ (Fin d), |r.1| ≤ δ → ‖r.2‖ ≤ δ → I r ≤ I 0 + η := by
      intro r hr1 hr2
      have hr_norm : ‖r‖ < δ₁ := by
        rw [Prod.norm_def]; exact max_lt (hr1.trans_lt hδ_lt_δ₁) (hr2.trans_lt hδ_lt_δ₁)
      have htr := hδ₁ (x := r) (by simpa [dist_zero_right] using hr_norm)
      rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
      have hvr_b : ∀ᵐ p ∂volume.restrict D, |v_ext (p - r)| ≤ B :=
        ae_restrict_of_ae
          ((measurePreserving_sub_right_prod r).quasiMeasurePreserving.ae hv_ext_b)
      have hvK_sub : Integrable (fun p ↦ vK (p - r)) volume := by
        rw [Measure.volume_eq_prod]
        exact (Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin d)) ▸ hvK_int).comp_sub_right r
      have hdiff_le : I r - I 0 ≤ Ctot * ∫ p, ‖vK (p - r) - vK p‖ := by
        dsimp only [I]
        rw [← integral_sub (hIntI r) (hIntI 0)]
        have hdom_int : IntegrableOn (fun p ↦ Ctot * ‖vK (p - r) - vK p‖) D volume :=
          ((hvK_sub.sub hvK_int).norm.const_mul Ctot).integrableOn
        have hpt : (fun p ↦ (max (u p - v_ext (p - r)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext (p - r)))) -
            (max (u p - v_ext (p - 0)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext (p - 0)))))
            ≤ᵐ[volume.restrict D] fun p ↦ Ctot * ‖vK (p - r) - vK p‖ := by
          filter_upwards [hub, hvb, hvr_b, ae_restrict_mem hD_meas] with p hp hq hqr hpD
          by_cases hpφ : p ∈ tsupport φ
          · have hpK : p ∈ K' := ⟨hpD, Metric.closedBall_subset_closedBall
                (by linarith [le_max_left Rφ 0]) (hRφ hpφ)⟩
            have hprD : p - r ∈ D := ⟨Set.mem_Ioi.mpr (by
                rw [Prod.fst_sub]
                have h2 : r.1 ≤ δ₀ := (le_abs_self r.1).trans (hr1.trans hδ_le_δ₀)
                linarith [hφ_min p hpφ]), trivial⟩
            have hprK : p - r ∈ K' := ⟨hprD, by
              have h1 := hRφ hpφ; rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
              have hr_le : ‖r‖ ≤ 1 := by
                rw [Prod.norm_def]; exact max_le (hr1.trans hδ_le_1) (hr2.trans hδ_le_1)
              exact (norm_sub_le p r).trans (by linarith [le_max_left Rφ 0])⟩
            have hv0_eq : v_ext (p - 0) = vK p := by
              simp [v_ext, vK, Set.indicator_of_mem hpD, Set.indicator_of_mem hpK]
            have hvr_eq : v_ext (p - r) = vK (p - r) := by
              simp [v_ext, vK, Set.indicator_of_mem hprD, Set.indicator_of_mem hprK]
            have hdt_term : |(max (u p - v_ext (p - r)) 0 - max (u p - v_ext (p - 0)) 0) *
                deriv (fun t ↦ φ (t, p.2)) p.1| ≤ max Cdt 0 * |v_ext (p - r) - v_ext (p - 0)| := by
              rw [abs_mul, mul_comm]
              refine mul_le_mul ((hCdt p hpφ).trans (le_max_left _ _)) ?_ (abs_nonneg _)
                (le_max_right _ _)
              have hml : |max (u p - v_ext (p - r)) 0 - max (u p - v_ext (p - 0)) 0| ≤
                  |(u p - v_ext (p - r)) - (u p - v_ext (p - 0))| := by
                rcases le_total (u p - v_ext (p - r)) 0 with hx | hx <;>
                  rcases le_total (u p - v_ext (p - 0)) 0 with hy | hy
                · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
                · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
                    abs_of_nonpos (by linarith)]; linarith
                · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
                    abs_of_nonneg (by linarith)]; linarith
                · rw [max_eq_left hx, max_eq_left hy]
              exact hml.trans_eq (by
                rw [show u p - v_ext (p - r) - (u p - v_ext (p - 0)) =
                  -(v_ext (p - r) - v_ext (p - 0)) by ring, abs_neg])
            have hdx_term : |fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
                (kruzkovPosFlux F (u p) (v_ext (p - r)) -
                  kruzkovPosFlux F (u p) (v_ext (p - 0)))| ≤
                max Cdx 0 * MF * |v_ext (p - r) - v_ext (p - 0)| := by
              rw [fderiv_x_eq_comp_inr hφ1 p, ← Real.norm_eq_abs]
              have hq0 : |v_ext (p - 0)| ≤ B := by simpa [v_ext, Set.indicator_of_mem hpD] using hq
              calc ‖_‖ ≤ ‖_‖ * ‖kruzkovPosFlux F (u p) (v_ext (p - r)) -
                    kruzkovPosFlux F (u p) (v_ext (p - 0))‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ max Cdx 0 * (MF * |v_ext (p - r) - v_ext (p - 0)|) :=
                    mul_le_mul ((hCdx p hpφ).trans (le_max_left _ _))
                      (norm_kruzkovPosFlux_sub_le hF hB hp hqr hq0) (norm_nonneg _)
                      (le_max_right _ _)
                _ = max Cdx 0 * MF * |v_ext (p - r) - v_ext (p - 0)| := by ring
            have hrew : (max (u p - v_ext (p - r)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
                fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext (p - r)))) -
              (max (u p - v_ext (p - 0)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
                fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext (p - 0)))) =
              (max (u p - v_ext (p - r)) 0 - max (u p - v_ext (p - 0)) 0) *
                deriv (fun t ↦ φ (t, p.2)) p.1 +
              fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
                (kruzkovPosFlux F (u p) (v_ext (p - r)) -
                  kruzkovPosFlux F (u p) (v_ext (p - 0))) := by rw [map_sub]; ring
            rw [hrew]
            calc _ ≤ |(max (u p - v_ext (p - r)) 0 - max (u p - v_ext (p - 0)) 0) *
                  deriv (fun t ↦ φ (t, p.2)) p.1| +
                |fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
                  (kruzkovPosFlux F (u p) (v_ext (p - r)) -
                    kruzkovPosFlux F (u p) (v_ext (p - 0)))| :=
                add_le_add (le_abs_self _) (le_abs_self _)
              _ ≤ (max Cdt 0 + max Cdx 0 * MF) * |v_ext (p - r) - v_ext (p - 0)| := by linarith
              _ ≤ Ctot * ‖vK (p - r) - vK p‖ := by
                rw [hvr_eq, hv0_eq, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (by dsimp only [Ctot]; linarith) (abs_nonneg _)
          · have hfd0 := fderiv_eq_zero_of_notMem_tsupport hpφ
            have hdt0 : deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
              rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
            have hdx0 : ∀ w, fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 w = 0 := fun w ↦ by
              rw [fderiv_x_eq_comp_inr hφ1 p, hfd0]; simp
            simp only [hdt0, hdx0, mul_zero, add_zero, sub_self]
            exact mul_nonneg hCtot_pos.le (norm_nonneg _)
        calc ∫ p in D, _ ≤ ∫ p in D, Ctot * ‖vK (p - r) - vK p‖ :=
              integral_mono_ae ((hIntI r).sub (hIntI 0)) hdom_int hpt
          _ ≤ ∫ p, Ctot * ‖vK (p - r) - vK p‖ :=
              setIntegral_le_integral ((hvK_sub.sub hvK_int).norm.const_mul Ctot)
                (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hCtot_pos.le (norm_nonneg _))
          _ = Ctot * ∫ p, ‖vK (p - r) - vK p‖ := integral_const_mul _ _
      have hlt : Ctot * ∫ p, ‖vK (p - r) - vK p‖ < η :=
        (mul_lt_mul_of_pos_left htr hCtot_pos).trans_eq (mul_div_cancel₀ η hCtot_pos.ne')
      linarith
    have hprod_int : Integrable (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ ρ r.1 * κ r.2) volume := by
      rw [Measure.volume_eq_prod]
      exact (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs).mul_prod
        (hκ_cd.continuous.integrable_of_hasCompactSupport hκ_cs)
    have hprod_one : ∫ r : ℝ × EuclideanSpace ℝ (Fin d), ρ r.1 * κ r.2 = 1 := by
      rw [Measure.volume_eq_prod, integral_prod_mul, hρ_one, hκ_one, mul_one]
    have hI_bdd : ∃ M_I : ℝ, ∀ r : ℝ × EuclideanSpace ℝ (Fin d), |I r| ≤ M_I := by
      let Vφ := volume.real (tsupport φ)
      refine ⟨(2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0) * Vφ, fun r ↦ ?_⟩
      dsimp only [I]
      have hvr_b : ∀ᵐ p ∂volume.restrict D, |v_ext (p - r)| ≤ B :=
        ae_restrict_of_ae
          ((measurePreserving_sub_right_prod r).quasiMeasurePreserving.ae hv_ext_b)
      have hpt : ∀ᵐ p ∂volume.restrict D,
          ‖max (u p - v_ext (p - r)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext (p - r)))‖ ≤
          Set.indicator (tsupport φ) (fun _ ↦ 2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0) p := by
        filter_upwards [hub, hvr_b] with p hp hq
        by_cases hpφ : p ∈ tsupport φ
        · rw [Set.indicator_of_mem hpφ]
          have h1 : ‖max (u p - v_ext (p - r)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1‖ ≤
              2 * B * max Cdt 0 := by
            rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
            exact mul_le_mul
              (max_le (by linarith [(abs_le.mp hp).2, (abs_le.mp hq).1]) (by linarith))
              ((hCdt p hpφ).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
          have hmax : |max (u p) (v_ext (p - r))| ≤ B := by
            rw [abs_le] at hp hq ⊢; exact ⟨le_max_of_le_left hp.1, max_le hp.2 hq.2⟩
          have h2 : ‖fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
              (kruzkovPosFlux F (u p) (v_ext (p - r)))‖ ≤ 2 * max CF 0 * max Cdx 0 := by
            rw [fderiv_x_eq_comp_inr hφ1 p]
            have hpf : ‖kruzkovPosFlux F (u p) (v_ext (p - r))‖ ≤ 2 * max CF 0 := by
              rw [kruzkovPosFlux_apply]
              exact (norm_sub_le _ _).trans
                ((add_le_add ((hCF _ (abs_le.mp hmax)).trans (le_max_left _ _))
                  ((hCF _ (abs_le.mp hq)).trans (le_max_left _ _))).trans_eq
                  (two_mul _).symm)
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              ((mul_le_mul ((hCdx p hpφ).trans (le_max_left _ _)) hpf (norm_nonneg _)
                (le_max_right _ _)).trans_eq (mul_comm _ _))
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
        · rw [Set.indicator_of_notMem hpφ]
          have hfd0 := fderiv_eq_zero_of_notMem_tsupport hpφ
          have hdt0 : deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
            rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
          have hdx0 : fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
              (kruzkovPosFlux F (u p) (v_ext (p - r))) = 0 := by
            rw [fderiv_x_eq_comp_inr hφ1 p, hfd0]; simp
          simp only [hdt0, hdx0, mul_zero, add_zero, norm_zero, le_rfl]
      have hdom_φ : IntegrableOn (Set.indicator (tsupport φ)
          (fun _ ↦ 2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0)) D volume :=
        ((integrableOn_const hφs.hasCompactSupport.isCompact.measure_lt_top.ne).integrable_indicator
          (isClosed_tsupport φ).measurableSet).integrableOn
      rw [← Real.norm_eq_abs]
      calc ‖∫ p in D, _‖ ≤ ∫ p in D, ‖_‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p in D, Set.indicator (tsupport φ)
              (fun _ ↦ 2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0) p :=
            integral_mono_ae (hIntI r).norm hdom_φ hpt
        _ ≤ ∫ p, Set.indicator (tsupport φ)
              (fun _ ↦ 2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0) p :=
            setIntegral_le_integral
              ((integrableOn_const
                  hφs.hasCompactSupport.isCompact.measure_lt_top.ne).integrable_indicator
                (isClosed_tsupport φ).measurableSet)
              (Filter.Eventually.of_forall fun p ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) p)
        _ = (2 * B * max Cdt 0 + 2 * max CF 0 * max Cdx 0) * Vφ := by
            rw [integral_indicator (isClosed_tsupport φ).measurableSet, setIntegral_const,
              smul_eq_mul, mul_comm]
    obtain ⟨M_I, hM_I⟩ := hI_bdd
    have hLHS_int : Integrable
        (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ (ρ r.1 * κ r.2) * I r) volume := by
      have hI_meas : AEStronglyMeasurable (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (ρ r.1 * κ r.2) * I r) volume := by
        have hmp : MeasurePreserving (fun rp : (ℝ × EuclideanSpace ℝ (Fin d)) ×
            (ℝ × EuclideanSpace ℝ (Fin d)) ↦ (rp.2 - rp.1, rp.2))
            (volume.prod volume) (volume.prod volume) := by
          let μP : Measure (ℝ × EuclideanSpace ℝ (Fin d)) := volume
          have h1 := (MeasurePreserving.id μP).skew_product
            (g := fun (p r : ℝ × EuclideanSpace ℝ (Fin d)) ↦ p - r) continuous_sub.measurable
            (Filter.Eventually.of_forall fun p ↦ (measurePreserving_sub_left_prod p).map_eq)
          have h2 := Measure.measurePreserving_swap (μ := μP) (ν := μP)
          exact (h2.comp h1).comp h2
        have hqmp : QuasiMeasurePreserving
            (fun rp : (ℝ × EuclideanSpace ℝ (Fin d)) ×
              (ℝ × EuclideanSpace ℝ (Fin d)) ↦ rp.2 - rp.1)
            (volume.prod (volume.restrict D)) volume :=
          (Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving).mono_left
            (Measure.prod_mono le_rfl Measure.restrict_le_self).absolutelyContinuous
        have hvr_m : AEStronglyMeasurable
            (fun rp : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
              v_ext (rp.2 - rp.1)) (volume.prod (volume.restrict D)) :=
          ((aestronglyMeasurable_indicator_iff hD_meas).mpr
            hv.locallyIntegrableOn.aestronglyMeasurable).comp_quasiMeasurePreserving hqmp
        have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable.comp_snd
          (μ := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))))
        have hG_m : AEStronglyMeasurable (fun rp : (ℝ × EuclideanSpace ℝ (Fin d)) ×
            (ℝ × EuclideanSpace ℝ (Fin d)) ↦ (ρ rp.1.1 * κ rp.1.2) *
              (max (u rp.2 - v_ext (rp.2 - rp.1)) 0 * deriv (fun t ↦ φ (t, rp.2.2)) rp.2.1 +
                fderiv ℝ (fun x ↦ φ (rp.2.1, x)) rp.2.2
                  (kruzkovPosFlux F (u rp.2) (v_ext (rp.2 - rp.1)))))
            (volume.prod (volume.restrict D)) := by
          simp_rw [fderiv_x_eq_comp_inr hφ1]
          exact (((hρ_cd.continuous.comp (continuous_fst.comp continuous_fst)).mul
              (hκ_cd.continuous.comp
                (continuous_snd.comp continuous_fst))).aestronglyMeasurable).mul
            ((((hu_m.sub hvr_m).sup aestronglyMeasurable_const).mul
              (hdt_φ_cont.comp continuous_snd).aestronglyMeasurable).add
              (aestronglyMeasurable_clm_apply
                (hdx_φ_cont.comp continuous_snd).aestronglyMeasurable
                (((hF.continuous.comp (continuous_fst.max continuous_snd)).sub
                  (hF.continuous.comp continuous_snd)).comp_aestronglyMeasurable
                    (hu_m.prodMk hvr_m))))
        have heq : (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ (ρ r.1 * κ r.2) * I r) =
            fun r ↦ ∫ p in D, (ρ r.1 * κ r.2) *
              (max (u p - v_ext (p - r)) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
                fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v_ext (p - r)))) :=
          funext fun r ↦ by rw [integral_const_mul]
        rw [heq]; exact hG_m.integral_prod_right'
      refine (hprod_int.const_mul (max M_I 0)).mono hI_meas (Filter.Eventually.of_forall fun r ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hρ_nn r.1) (hκ_nn r.2)),
        Real.norm_of_nonneg (mul_nonneg (le_max_right M_I 0) (mul_nonneg (hρ_nn r.1) (hκ_nn r.2))),
        mul_comm (max M_I 0)]
      exact mul_le_mul_of_nonneg_left ((hM_I r).trans (le_max_left _ _))
        (mul_nonneg (hρ_nn r.1) (hκ_nn r.2))
    have hupper : ∫ r : ℝ × EuclideanSpace ℝ (Fin d), (ρ r.1 * κ r.2) * I r ≤
        ∫ r : ℝ × EuclideanSpace ℝ (Fin d), (ρ r.1 * κ r.2) * (I 0 + η) := by
      refine integral_mono hLHS_int (hprod_int.mul_const (I 0 + η)) fun r ↦ ?_
      by_cases hr : r.1 ∈ tsupport ρ ∧ r.2 ∈ tsupport κ
      · exact mul_le_mul_of_nonneg_left
          (hI_le r (by simpa [Metric.mem_closedBall, dist_zero_right] using hρ_ts hr.1)
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hκ_ts hr.2))
          (mul_nonneg (hρ_nn r.1) (hκ_nn r.2))
      · rw [not_and_or] at hr
        rcases hr with h1 | h2
        · simp [eq_zero_of_notMem_tsupport h1]
        · simp [eq_zero_of_notMem_tsupport h2]
    rw [integral_mul_const, hprod_one, one_mul] at hupper
    exact hstep.trans hupper
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ p, max (u p - v p) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v p)) = 0 := fun p ↦ by
      have hfd0 := fderiv_eq_zero_of_notMem_tsupport (g := φ) (x := p) (by simp [hemp])
      have hdt0 : deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
        rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
      have hdx0 : fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovPosFlux F (u p) (v p)) = 0 := by
        rw [fderiv_x_eq_comp_inr hφ1 p, hfd0]; simp
      simp only [hdt0, hdx0, mul_zero, add_zero]
    simp only [hzero, integral_zero, le_rfl]

end DoublingOfVariables

end MeasureTheory
