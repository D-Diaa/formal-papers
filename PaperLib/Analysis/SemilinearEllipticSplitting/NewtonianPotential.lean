module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Holder
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Newtonian Potential Integrability, Distributional Poisson Equation, and Hölder Estimates

Analytic estimates for the Newtonian potential $G_N \star g$ in dimensions $N \ge 3$ and the
planar Newtonian potential $G_2 \star g$ on $\mathbb{C}$ with $L^r$ compactly supported sources.

## Main declarations

* `TauCeti.integral_norm_rpow_compl_closedBall`: exact exterior radial integral of $\|x\|^s$
  outside a closed ball for $s < -\dim E$.
* `TauCeti.integrableOn_abs_log_norm_rpow_closedBall`: integrability of $|\log \|z\||^q$ on any
  closed disc in $\mathbb{C}$ for $q > 0$.
* `TauCeti.locallyIntegrable_convolution_of_hasCompactSupport`: local integrability of $K \star g$
  for locally integrable $K$ and integrable compactly supported $g$.
* `TauCeti.integral_laplacian_mul_newtonianKernel_convolution_of_integrable`: distributional
  Poisson identity $-\Delta (G_n \star g) = g$ for $n \ge 3$ and integrable compactly supported
  $g$.
* `TauCeti.integral_laplacian_mul_planarNewtonianKernel_convolution_of_integrable`: distributional
  Poisson identity $-\Delta (G_2 \star g) = g$ on $\mathbb{C}$ for integrable compactly supported
  $g$.
* `TauCeti.memLp_newtonianKernel_convolution`: Hardy–Littlewood–Sobolev $L^{nr/(n-2r)}$ estimate
  for $G_n \star g$ when $n \ge 3$ and $1 < r < n / 2$.
* `TauCeti.exists_holder_bound_newtonianKernel_convolution`: global $\alpha$-Hölder estimate for
  $G_n \star g$ when $n \ge 3$, $0 < \alpha < 1$, and $g \in L^{n/(2-\alpha)}(\mathbb{R}^n)$ has
  compact support.
* `TauCeti.exists_holder_bound_planarNewtonianKernel_convolution`: global $\alpha$-Hölder estimate
  for $G_2 \star g$ on $\mathbb{C}$ when $0 < \alpha < 1$ and $g \in L^{2/(2-\alpha)}(\mathbb{C})$
  has compact support.
-/

public section
noncomputable section

namespace TauCeti

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Convolution ENNReal NNReal

/-! ### Elementary real inequalities and Hölder bounds -/

private lemma rpow_add_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hm : 0 ≤ max a b := le_max_of_le_left ha
  have h1 : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ q ≤ (2 * max a b) ^ q :=
    Real.rpow_le_rpow (add_nonneg ha hb) h1 hq
  rw [Real.mul_rpow (by positivity) hm] at h2
  have h3 : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left hba]
      linarith [Real.rpow_nonneg hb q]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private lemma abs_log_rpow_le {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    |Real.log t| ^ q ≤ q ^ q * (t + t⁻¹) := by
  have hinv : 0 < q⁻¹ := inv_pos.mpr hq
  have h1 : Real.log t ≤ q * t ^ q⁻¹ := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht q⁻¹)
    rw [Real.log_rpow ht] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hq.le
    rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at hmul
    linarith
  have h2 : -Real.log t ≤ q * (t⁻¹) ^ q⁻¹ := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr ht) q⁻¹)
    rw [Real.log_rpow (inv_pos.mpr ht), Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hq.le
    rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at hmul
    linarith
  have hmax_nonneg : 0 ≤ max (t ^ q⁻¹) ((t⁻¹) ^ q⁻¹) :=
    le_max_of_le_left (Real.rpow_nonneg ht.le _)
  have habs : |Real.log t| ≤ q * max (t ^ q⁻¹) ((t⁻¹) ^ q⁻¹) := by
    rw [abs_le]
    refine ⟨?_, h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hq.le)⟩
    have h2' : -Real.log t ≤ q * max (t ^ q⁻¹) ((t⁻¹) ^ q⁻¹) :=
      h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hq.le)
    linarith
  calc
    |Real.log t| ^ q ≤ (q * max (t ^ q⁻¹) ((t⁻¹) ^ q⁻¹)) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) habs hq.le
    _ = q ^ q * (max (t ^ q⁻¹) ((t⁻¹) ^ q⁻¹)) ^ q :=
      Real.mul_rpow hq.le hmax_nonneg
    _ ≤ q ^ q * (t + t⁻¹) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total (t ^ q⁻¹) ((t⁻¹) ^ q⁻¹) with hle | hle
      · rw [max_eq_right hle, ← Real.rpow_mul (inv_nonneg.mpr ht.le),
          inv_mul_cancel₀ hq.ne', Real.rpow_one]
        linarith
      · rw [max_eq_left hle, ← Real.rpow_mul ht.le,
          inv_mul_cancel₀ hq.ne', Real.rpow_one]
        linarith [inv_pos.mpr ht]

private lemma abs_rpow_sub_rpow_le {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a ^ (2 - (n : ℝ)) - b ^ (2 - (n : ℝ))| ≤
      ((n : ℝ) - 2) * (min a b) ^ (1 - (n : ℝ)) * |a - b| := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have haux : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      |u ^ (2 - (n : ℝ)) - v ^ (2 - (n : ℝ))| ≤
        ((n : ℝ) - 2) * u ^ (1 - (n : ℝ)) * |u - v| := by
    intro u v hu huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 - (n : ℝ))) (Icc u v) := fun t ht ↦
      (Real.continuousAt_rpow_const t (2 - (n : ℝ))
        (Or.inl (hu.trans_le ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo u v,
        HasDerivAt (fun s : ℝ ↦ s ^ (2 - (n : ℝ)))
          ((2 - (n : ℝ)) * t ^ (1 - (n : ℝ))) t := fun t ht ↦ by
      have h := Real.hasDerivAt_rpow_const (p := 2 - (n : ℝ)) (Or.inl (hu.trans ht.1).ne')
      have hexp : 2 - (n : ℝ) - 1 = 1 - (n : ℝ) := by ring
      rwa [hexp] at h
    obtain ⟨c, ⟨huc, hcv⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (2 - (n : ℝ)))
      (fun t ↦ (2 - (n : ℝ)) * t ^ (1 - (n : ℝ))) hlt hcont hderiv
    have hsub : v ^ (2 - (n : ℝ)) - u ^ (2 - (n : ℝ)) =
        (2 - (n : ℝ)) * c ^ (1 - (n : ℝ)) * (v - u) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      exact ((eq_div_iff hne).mp hc).symm
    have hsub' : |u ^ (2 - (n : ℝ)) - v ^ (2 - (n : ℝ))| =
        ((n : ℝ) - 2) * c ^ (1 - (n : ℝ)) * |u - v| := by
      rw [abs_sub_comm (u ^ (2 - (n : ℝ))), hsub, abs_mul, abs_mul, abs_sub_comm v u]
      have h1 : |2 - (n : ℝ)| = (n : ℝ) - 2 := by
        rw [abs_of_neg (by linarith)]; ring
      have h2 : |c ^ (1 - (n : ℝ))| = c ^ (1 - (n : ℝ)) :=
        abs_of_pos (Real.rpow_pos_of_pos (hu.trans huc) _)
      rw [h1, h2]
    rw [hsub']
    have hpow : c ^ (1 - (n : ℝ)) ≤ u ^ (1 - (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hu huc.le (by linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by linarith)) (abs_nonneg _)
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact haux ha hab
  · rw [min_eq_right hba, abs_sub_comm, abs_sub_comm a b]
    exact haux hb hba

private lemma integrable_mul_of_memLp_of_lintegral_rpow_lt_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ} (hpq : p.HolderConjugate q)
    {k g : α → ℝ} (hk : AEStronglyMeasurable k μ)
    (hkl : ∫⁻ y, ‖k y‖ₑ ^ q ∂μ < ⊤) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun y ↦ k y * g y) μ := by
  refine ⟨hk.mul hg.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmul : (∫⁻ y, ‖k y * g y‖ₑ ∂μ) = ∫⁻ y, (fun a ↦ ‖k a‖ₑ) y * (fun a ↦ ‖g a‖ₑ) y ∂μ := by
    refine lintegral_congr fun y ↦ ?_
    rw [eNorm_mul]
  rw [hmul]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm hk.eNorm
    hg.aestronglyMeasurable.eNorm
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hg_lt : (∫⁻ y, ‖g y‖ₑ ^ p ∂μ) ^ (1 / p) < ⊤ := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hpq.nonneg] at he
    rw [← he]
    exact hg.eLpNorm_lt_top
  have hk_lt : (∫⁻ y, ‖k y‖ₑ ^ q ∂μ) ^ (1 / q) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity [hpq.symm.nonneg]) hkl.ne
  exact hholder.trans_lt (ENNReal.mul_lt_top hk_lt hg_lt)

private lemma abs_integral_mul_le_of_lintegral_rpow_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ} (hpq : p.HolderConjugate q)
    {k g : α → ℝ} (hk : AEStronglyMeasurable k μ)
    {A : ℝ} (hA : 0 ≤ A) (hkl : ∫⁻ y, ‖k y‖ₑ ^ q ∂μ ≤ ENNReal.ofReal A)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    |∫ y, k y * g y ∂μ| ≤ A ^ (1 / q) * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have heLp : (∫⁻ y, ‖g y‖ₑ ^ p ∂μ) ^ (1 / p) = eLpNorm g (ENNReal.ofReal p) μ := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hpq.nonneg] at he
    exact he.symm
  have h1 : ‖∫ y, k y * g y ∂μ‖ₑ ≤
      ENNReal.ofReal (A ^ (1 / q)) * eLpNorm g (ENNReal.ofReal p) μ := by
    calc
      ‖∫ y, k y * g y ∂μ‖ₑ ≤ ∫⁻ y, ‖k y * g y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, (fun a ↦ ‖k a‖ₑ) y * (fun a ↦ ‖g a‖ₑ) y ∂μ :=
        lintegral_congr fun y ↦ eNorm_mul (k y) (g y)
      _ ≤ (∫⁻ y, ‖k y‖ₑ ^ q ∂μ) ^ (1 / q) * (∫⁻ y, ‖g y‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm hk.eNorm hg.aestronglyMeasurable.eNorm
      _ ≤ (ENNReal.ofReal A) ^ (1 / q) * eLpNorm g (ENNReal.ofReal p) μ := by
        rw [heLp]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hkl (by positivity [hpq.symm.nonneg])) _
      _ = ENNReal.ofReal (A ^ (1 / q)) * eLpNorm g (ENNReal.ofReal p) μ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hA (by positivity [hpq.symm.nonneg])]
  have hrhs_ne : ENNReal.ofReal (A ^ (1 / q)) * eLpNorm g (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_lt_top.ne
  have h2 := ENNReal.toReal_mono hrhs_ne h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hA _)] at h2
  simpa only [toReal_eNorm, Real.norm_eq_abs] using h2

/-! ### Exterior radial integral and planar logarithmic $L^q$ integrability -/

/-- The exact exterior integral of `x ↦ ‖x‖ ^ s` outside `closedBall 0 R` for `s < -dim E`
and `0 < R`. -/
theorem integral_norm_rpow_compl_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s R : ℝ}
    (hs : s < -(Module.finrank ℝ E : ℝ)) (hR : 0 < R) :
    ∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ s ∂μ =
      (Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) *
        (-(R ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s))) := by
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  let f : ℝ → ℝ := (Ioi R).indicator (fun r ↦ r ^ s)
  have hconv : ∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ s ∂μ = ∫ x : E, f ‖x‖ ∂μ := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [f, Set.indicator, mem_closedBall, not_le]
  have hradial : ∫ x : E, f ‖x‖ ∂μ =
      d • μ.real (ball (0 : E) 1) • ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r :=
    integral_fun_norm_addHaar μ f
  have heq : EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
      ((Ioi R).indicator (fun r ↦ r ^ ((d : ℝ) - 1 + s))) (Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases h : R < r
    · have hrmem : r ∈ Ioi R := h
      simp only [f, indicator_of_mem hrmem, smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr0]
    · simp [f, h]
  have hrad_int : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      -(R ^ ((d : ℝ) + s) / ((d : ℝ) + s)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt (by dsimp [d]; linarith) hR]
    have hexp : (d : ℝ) - 1 + s + 1 = (d : ℝ) + s := by ring
    rw [hexp, neg_div]
  rw [hconv, hradial, hrad_int]
  simp only [nsmul_eq_mul, smul_eq_mul]
  dsimp [d]
  ring

/-- For every `q > 0` and `R : ℝ`, the function `z ↦ |log ‖z‖| ^ q` is integrable on the closed
disc `closedBall (0 : ℂ) R`. -/
theorem integrableOn_abs_log_norm_rpow_closedBall {q : ℝ} (hq : 0 < q) (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ |Real.log ‖z‖| ^ q) (closedBall (0 : ℂ) R) volume := by
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) (max R 0 + 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hz
    linarith [le_max_left R 0]
  have h1 : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (1 : ℝ)) (ball (0 : ℂ) (max R 0 + 1)) volume :=
    integrableOn_norm_rpow_ball (by rw [Complex.finrank_real_complex]; norm_num)
  have h2 : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-1 : ℝ)) (ball (0 : ℂ) (max R 0 + 1)) volume :=
    integrableOn_norm_rpow_ball (by rw [Complex.finrank_real_complex]; norm_num)
  have hdom : IntegrableOn (fun z : ℂ ↦ q ^ q * (‖z‖ ^ (1 : ℝ) + ‖z‖ ^ (-1 : ℝ)))
      (closedBall (0 : ℂ) R) volume :=
    ((h1.add h2).const_mul (q ^ q)).mono_measure (Measure.restrict_mono hsub le_rfl)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow hq.ne']
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simpa only [Real.rpow_one, Real.rpow_neg_one] using abs_log_rpow_le hzpos hq

/-! ### Local integrability and distributional Poisson identity for convolutions -/

/-- Convolution of a locally integrable scalar kernel `K` with an integrable compactly supported
function `g` is locally integrable. -/
theorem locallyIntegrable_convolution_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K g : E → ℝ}
    (hK : LocallyIntegrable K μ) (hg : Integrable g μ) (hgc : HasCompactSupport g) :
    LocallyIntegrable (K ⋆[lsmul ℝ ℝ, μ] g) μ := by
  rw [locallyIntegrable_iff]
  intro S hS
  obtain ⟨r, hr⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : E)
  let K₁ : E → ℝ := (closedBall (0 : E) (r + R)).indicator K
  have hK₁ : Integrable K₁ μ :=
    (hK.integrableOn_isCompact (isCompact_closedBall (0 : E) (r + R))).integrable_indicator
      measurableSet_closedBall
  have hconv : Integrable (K₁ ⋆[lsmul ℝ ℝ, μ] g) μ := hK₁.integrable_convolution (lsmul ℝ ℝ) hg
  refine hconv.integrableOn.congr_fun (fun x hx ↦ ?_) hS.measurableSet
  rw [convolution_def, convolution_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simpa only [lsmul_apply] using
    indicator_kernel_smul_sub_eq ((subset_tsupport g).trans hr) (hR hx) z

/-- **Distributional Poisson identity for the Newtonian potential ($n \ge 3$).** For an integrable
compactly supported source `g` on `ℝⁿ` (`n ≥ 3`) and any `C²` compactly supported test function
`φ`, `∫ Δφ · (Gₙ ⋆ g) = -∫ φ · g`. -/
theorem integral_laplacian_mul_newtonianKernel_convolution_of_integrable {n : ℕ} (hn : 3 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g) (hgc : HasCompactSupport g)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, Δ φ x * (newtonianKernel n ⋆ g) x = -∫ x, φ x * g x := by
  rw [integral_mul_convolution_eq_integral_mul_integral_left_comp_sub hφ.continuous_laplacian
    hφc.laplacian (locallyIntegrable_newtonianKernel n) hg hgc, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [integral_laplacian_mul_newtonianKernel_sub (by omega : n ≠ 2) (by omega : n ≠ 0) hφ
    hφc t]
  ring

/-- **Distributional Poisson identity for the planar Newtonian potential.** For an integrable
compactly supported source `g` on `ℂ` and any `C²` compactly supported test function `φ`,
`∫ Δφ · (G₂ ⋆ g) = -∫ φ · g`. -/
theorem integral_laplacian_mul_planarNewtonianKernel_convolution_of_integrable
    {g : ℂ → ℝ} (hg : Integrable g) (hgc : HasCompactSupport g)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, Δ φ x * (planarNewtonianKernel ⋆ g) x = -∫ x, φ x * g x := by
  rw [integral_mul_convolution_eq_integral_mul_integral_left_comp_sub hφ.continuous_laplacian
    hφc.laplacian locallyIntegrable_planarNewtonianKernel hg hgc, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [integral_laplacian_mul_planarNewtonianKernel_sub hφ hφc t]
  ring

/-! ### Subcritical Hardy–Littlewood–Sobolev $L^q$ bound ($n \ge 3$, $1 < r < n / 2$) -/

/-- **Hardy–Littlewood–Sobolev regularity of the Newtonian potential.** For `n ≥ 3`,
`1 < r < n / 2`, and `g ∈ L^r(ℝⁿ)`, the Newtonian potential `Gₙ ⋆ g` belongs to
`L^{n r / (n - 2 r)}(ℝⁿ)`. -/
theorem memLp_newtonianKernel_convolution {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 1 < r)
    (hrn : r < (n : ℝ) / 2) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g (ENNReal.ofReal r) volume) :
    MemLp (newtonianKernel n ⋆ g)
      (ENNReal.ofReal ((n : ℝ) * r / ((n : ℝ) - 2 * r))) volume := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 2 * r := by linarith
  have hrpos : 0 < r := by linarith
  let q : ℝ := (n : ℝ) * r / ((n : ℝ) - 2 * r)
  have hqpos : 0 < q := div_pos (mul_pos (by linarith) hrpos) hden
  let p₀ : ℝ≥0 := r.toNNReal
  let q₀ : ℝ≥0 := q.toNNReal
  have hp₀_val : (p₀ : ℝ) = r := Real.coe_toNNReal r hrpos.le
  have hq₀_val : (q₀ : ℝ) = q := Real.coe_toNNReal q hqpos.le
  have hp₀_gt : (1 : ℝ≥0) < p₀ := by
    exact_mod_cast (show (1 : ℝ) < p₀ by rwa [hp₀_val])
  have hpq : (q₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - 2 / Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [hp₀_val, hq₀_val, finrank_euclideanSpace_fin]
    dsimp [q]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp
  obtain ⟨C, hC⟩ := exists_eLpNorm_integral_norm_sub_rpow_smul_le (E := EuclideanSpace ℝ (Fin n))
    (G := ℝ) (μ := volume) (α := 2) (by norm_num) hp₀_gt hpq
  let I : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ∫ y, ‖x - y‖ ^ (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) • g y
  have hI_memLp : MemLp I (ENNReal.ofReal q) volume := by
    have hq_eq : ENNReal.ofReal q = (q₀ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hqpos.le]
      congr 1
      ext
      exact hq₀_val.symm
    have hp_eq : ENNReal.ofReal r = (p₀ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hrpos.le]
      congr 1
      ext
      exact hp₀_val.symm
    rw [MemLp, hq_eq]
    have hle := hC g
    rw [← hp_eq] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)
  let c : ℝ := ((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hfun : newtonianKernel n ⋆ g = fun x ↦ c * I x := by
    funext x
    rw [convolution_lsmul_swap]
    dsimp [I, c]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [newtonianKernel_def, finrank_euclideanSpace_fin, mul_assoc]
  rw [hfun]
  exact hI_memLp.const_mul c

/-! ### Supercritical global $\alpha$-Hölder estimates ($n \ge 3$ and $n = 2$) -/

private lemma holderConjugate_div_two_sub {d α : ℝ} (hd : 2 ≤ d) (hα0 : 0 < α) (hα1 : α < 1) :
    (d / (2 - α)).HolderConjugate ((d / (2 - α)) / (d / (2 - α) - 1)) := by
  have hp1 : 1 < d / (2 - α) := by
    rw [one_lt_div (by linarith)]
    linarith
  rw [Real.holderConjugate_iff]
  refine ⟨hp1, ?_⟩
  set p : ℝ := d / (2 - α)
  have hp0 : p ≠ 0 := by linarith
  have hp1' : p - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma integrable_newtonianKernel_sub_mul {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g (ENNReal.ofReal ((n : ℝ) / (2 - α))) volume) (hgc : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ newtonianKernel n (x - y) * g y) volume := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let p : ℝ := (n : ℝ) / (2 - α)
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div_two_sub (by linarith) hα0 hα1
  have hqpos : 0 < q := hpq.symm.pos
  have hexp : -(n : ℝ) < (2 - (n : ℝ)) * q := by
    have hqeq : (n : ℝ) / q = (n : ℝ) - 2 + α := by
      have h1 : 1 / q = 1 - 1 / p := by
        have := hpq.inv_add_inv_eq_one
        simp only [one_div]; linarith
      have h2 : 1 / p = (2 - α) / (n : ℝ) := by dsimp [p]; field_simp
      rw [div_eq_mul_inv, ← one_div, h1, h2]
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have hval : (n : ℝ) + (2 - (n : ℝ)) * q = q * α := by
      have hq0 : q ≠ 0 := hqpos.ne'
      have : (n : ℝ) = q * ((n : ℝ) - 2 + α) := by
        calc (n : ℝ) = q * ((n : ℝ) / q) := by field_simp
          _ = q * ((n : ℝ) - 2 + α) := by rw [hqeq]
      linarith
    have : 0 < q * α := mul_pos hqpos hα0
    linarith
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let M : ℝ := ‖x‖ + max R 0 + 1
  have hM : 0 ≤ M := by positivity
  let k : EuclideanSpace ℝ (Fin n) → ℝ :=
    (closedBall x M).indicator (fun y ↦ newtonianKernel n (x - y))
  have hkeq : (fun y ↦ k y * g y) = fun y ↦ newtonianKernel n (x - y) * g y := by
    funext y
    by_cases hy : g y = 0
    · simp [hy]
    · have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport g hy))
      have hymem : y ∈ closedBall x M := by
        rw [mem_closedBall, dist_eq_norm]
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ ≤ R + ‖x‖ := add_le_add_left hyR _
          _ ≤ M := by dsimp [M]; linarith [le_max_left R 0]
      simp [k, hymem]
  rw [← hkeq]
  let c : ℝ := ((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hc : 0 ≤ c :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (volume_real_unitBall_pos n).le)
  have hkm : Measurable k := by
    have hGm : Measurable (newtonianKernel n) := by
      have hdef : newtonianKernel n = fun z ↦ c * ‖z‖ ^ (2 - (n : ℝ)) :=
        funext (newtonianKernel_def n)
      rw [hdef]
      fun_prop
    exact (hGm.comp (measurable_const.sub measurable_id)).indicator measurableSet_closedBall
  refine integrable_mul_of_memLp_of_lintegral_rpow_lt_top hpq hkm.aestronglyMeasurable ?_ hg
  have hkl : ∫⁻ y, ‖k y‖ₑ ^ q ≤
      ENNReal.ofReal (c ^ q) * ∫⁻ y in closedBall x M, ‖x - y‖ₑ ^ ((2 - (n : ℝ)) * q) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    have hset : ∫⁻ y, ‖k y‖ₑ ^ q = ∫⁻ y in closedBall x M, ‖newtonianKernel n (x - y)‖ₑ ^ q := by
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ closedBall x M
      · simp [k, hy]
      · simp [k, hy, ENNReal.zero_rpow_of_pos hqpos]
    rw [hset]
    refine setLIntegral_mono_ae (by fun_prop) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy _
    have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    rw [newtonianKernel_def, Real.eNorm_of_nonneg (mul_nonneg hc (Real.rpow_nonneg hxy.le _)),
      ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ hqpos.le,
      ENNReal.ofReal_rpow_of_nonneg hc hqpos.le, ← ENNReal.ofReal_rpow_of_pos hxy,
      ← ENNReal.rpow_mul, ofReal_norm]
  refine hkl.trans_lt ?_
  rw [setLIntegral_closedBall_enorm_sub_rpow (by rw [finrank_euclideanSpace_fin]; exact hexp) hM x]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Global $\alpha$-Hölder bound for the Newtonian potential ($n \ge 3$).** If `n ≥ 3`,
`0 < α < 1`, and `g ∈ L^{n/(2-α)}(ℝⁿ)` has compact support, then `Gₙ ⋆ g` is globally
`α`-Hölder on `ℝⁿ`. -/
theorem exists_holder_bound_newtonianKernel_convolution {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g (ENNReal.ofReal ((n : ℝ) / (2 - α))) volume) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n),
      |(newtonianKernel n ⋆ g) x₁ - (newtonianKernel n ⋆ g) x₂| ≤ C * ‖x₁ - x₂‖ ^ α := by
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let p : ℝ := (n : ℝ) / (2 - α)
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div_two_sub (by linarith) hα0 hα1
  have hqpos : 0 < q := hpq.symm.pos
  have hnq_eq : (n : ℝ) / q = (n : ℝ) - 2 + α := by
    have h1 : 1 / q = 1 - 1 / p := by
      have := hpq.inv_add_inv_eq_one
      simp only [one_div]; linarith
    have h2 : 1 / p = (2 - α) / (n : ℝ) := by dsimp [p]; field_simp
    rw [div_eq_mul_inv, ← one_div, h1, h2]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hnear_exp_eq : (n : ℝ) + (2 - (n : ℝ)) * q = q * α := by
    have hq0 : q ≠ 0 := hqpos.ne'
    have : (n : ℝ) = q * ((n : ℝ) - 2 + α) := by
      calc (n : ℝ) = q * ((n : ℝ) / q) := by field_simp
        _ = q * ((n : ℝ) - 2 + α) := by rw [hnq_eq]
    linarith
  have hfar_exp_eq : (n : ℝ) + (1 - (n : ℝ)) * q = q * (α - 1) := by
    linarith
  have hnear_pos : 0 < (n : ℝ) + (2 - (n : ℝ)) * q := by
    rw [hnear_exp_eq]; exact mul_pos hqpos hα0
  have hfar_neg : (n : ℝ) + (1 - (n : ℝ)) * q < 0 := by
    rw [hfar_exp_eq]; exact mul_neg_of_pos_of_neg hqpos (by linarith)
  let c : ℝ := ((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hc : 0 ≤ c :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (volume_real_unitBall_pos n).le)
  let ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := volume_real_unitBall_pos n
  let C_near : ℝ := 2 ^ q * ((n : ℝ) * ω *
    (2 ^ (q * α) / (q * α) + 3 ^ (q * α) / (q * α)))
  let C_far : ℝ := (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q *
    ((n : ℝ) * ω * (-(2 ^ (q * (α - 1)) / (q * (α - 1)))))
  have hC_near : 0 ≤ C_near := by
    dsimp [C_near]
    have : 0 < q * α := mul_pos hqpos hα0
    positivity
  have hC_far : 0 ≤ C_far := by
    dsimp [C_far]
    have hqα1 : q * (α - 1) < 0 := mul_neg_of_pos_of_neg hqpos (by linarith)
    have hfrac : 0 ≤ -(2 ^ (q * (α - 1)) / (q * (α - 1))) := by
      have : 2 ^ (q * (α - 1)) / (q * (α - 1)) < 0 := div_neg_of_pos_of_neg (by positivity) hqα1
      linarith
    have h1 : 0 ≤ (n : ℝ) - 2 := by linarith
    positivity
  let Kconst : ℝ := c * (C_near + C_far) ^ (1 / q) * (eLpNorm g (ENNReal.ofReal p) volume).toReal
  refine ⟨Kconst, by positivity, fun x₁ x₂ ↦ ?_⟩
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · simp [Real.zero_rpow hα0.ne']
  set d : ℝ := ‖x₁ - x₂‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hint₁ : Integrable (fun y ↦ newtonianKernel n (x₁ - y) * g y) volume :=
    integrable_newtonianKernel_sub_mul hn hα0 hα1 hg hgc x₁
  have hint₂ : Integrable (fun y ↦ newtonianKernel n (x₂ - y) * g y) volume :=
    integrable_newtonianKernel_sub_mul hn hα0 hα1 hg hgc x₂
  let k₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ‖x₁ - y‖ ^ (2 - (n : ℝ)) - ‖x₂ - y‖ ^ (2 - (n : ℝ))
  have hdiff_eq : (newtonianKernel n ⋆ g) x₁ - (newtonianKernel n ⋆ g) x₂ =
      c * ∫ y, k₀ y * g y := by
    rw [convolution_lsmul_swap, convolution_lsmul_swap]
    simp only [smul_eq_mul]
    rw [← integral_sub hint₁ hint₂, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [k₀, newtonianKernel_def, c]
    ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg hc]
  -- Bound the L^q norm of `k₀` by splitting into `closedBall x₁ (2d)` and its complement.
  have hA_near : ∫⁻ y in closedBall x₁ (2 * d), ‖k₀ y‖ₑ ^ q ≤
      ENNReal.ofReal (C_near * d ^ (q * α)) := by
    have hpt : ∀ᵐ y ∂volume.restrict (closedBall x₁ (2 * d)),
        ‖k₀ y‖ₑ ^ q ≤ ENNReal.ofReal (2 ^ q) *
          (‖x₁ - y‖ₑ ^ ((2 - (n : ℝ)) * q) + ‖x₂ - y‖ₑ ^ ((2 - (n : ℝ)) * q)) := by
      have hnull : volume ({x₁, x₂} : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
        (Set.toFinite _).measure_zero volume
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with y hy
      have hy₁ : 0 < ‖x₁ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (by simp [h]))
      have hy₂ : 0 < ‖x₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (by simp [h]))
      have habs : |k₀ y| ≤ ‖x₁ - y‖ ^ (2 - (n : ℝ)) + ‖x₂ - y‖ ^ (2 - (n : ℝ)) := by
        dsimp [k₀]
        calc |‖x₁ - y‖ ^ (2 - (n : ℝ)) - ‖x₂ - y‖ ^ (2 - (n : ℝ))|
            ≤ |‖x₁ - y‖ ^ (2 - (n : ℝ))| + |‖x₂ - y‖ ^ (2 - (n : ℝ))| := abs_sub _ _
          _ = ‖x₁ - y‖ ^ (2 - (n : ℝ)) + ‖x₂ - y‖ ^ (2 - (n : ℝ)) := by
            rw [abs_of_pos (Real.rpow_pos_of_pos hy₁ _), abs_of_pos (Real.rpow_pos_of_pos hy₂ _)]
      have hpow : |k₀ y| ^ q ≤ 2 ^ q *
          (‖x₁ - y‖ ^ ((2 - (n : ℝ)) * q) + ‖x₂ - y‖ ^ ((2 - (n : ℝ)) * q)) := by
        calc |k₀ y| ^ q ≤ (‖x₁ - y‖ ^ (2 - (n : ℝ)) + ‖x₂ - y‖ ^ (2 - (n : ℝ))) ^ q :=
              Real.rpow_le_rpow (abs_nonneg _) habs hqpos.le
          _ ≤ 2 ^ q * ((‖x₁ - y‖ ^ (2 - (n : ℝ))) ^ q + (‖x₂ - y‖ ^ (2 - (n : ℝ))) ^ q) :=
              rpow_add_le_two_rpow (Real.rpow_nonneg hy₁.le _) (Real.rpow_nonneg hy₂.le _) hqpos.le
          _ = 2 ^ q * (‖x₁ - y‖ ^ ((2 - (n : ℝ)) * q) + ‖x₂ - y‖ ^ ((2 - (n : ℝ)) * q)) := by
              rw [← Real.rpow_mul hy₁.le, ← Real.rpow_mul hy₂.le]
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le]
      refine (ENNReal.ofReal_le_ofReal hpow).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (Real.rpow_nonneg hy₁.le _) (Real.rpow_nonneg hy₂.le _),
        ← ENNReal.ofReal_rpow_of_pos hy₁, ← ENNReal.ofReal_rpow_of_pos hy₂, ofReal_norm,
        ofReal_norm]
    have hsub₂ : closedBall x₁ (2 * d) ⊆ closedBall x₂ (3 * d) := by
      intro y hy
      rw [mem_closedBall] at hy ⊢
      have hd' : dist x₁ x₂ = d := dist_eq_norm x₁ x₂
      linarith [dist_triangle y x₁ x₂]
    calc
      ∫⁻ y in closedBall x₁ (2 * d), ‖k₀ y‖ₑ ^ q
          ≤ ∫⁻ y in closedBall x₁ (2 * d), ENNReal.ofReal (2 ^ q) *
              (‖x₁ - y‖ₑ ^ ((2 - (n : ℝ)) * q) + ‖x₂ - y‖ₑ ^ ((2 - (n : ℝ)) * q)) :=
            lintegral_mono_ae hpt
      _ = ENNReal.ofReal (2 ^ q) *
            ((∫⁻ y in closedBall x₁ (2 * d), ‖x₁ - y‖ₑ ^ ((2 - (n : ℝ)) * q)) +
             (∫⁻ y in closedBall x₁ (2 * d), ‖x₂ - y‖ₑ ^ ((2 - (n : ℝ)) * q))) := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
      _ ≤ ENNReal.ofReal (2 ^ q) *
            ((∫⁻ y in closedBall x₁ (2 * d), ‖x₁ - y‖ₑ ^ ((2 - (n : ℝ)) * q)) +
             (∫⁻ y in closedBall x₂ (3 * d), ‖x₂ - y‖ₑ ^ ((2 - (n : ℝ)) * q))) := by
            gcongr
      _ = ENNReal.ofReal (C_near * d ^ (q * α)) := by
            have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (2 - (n : ℝ)) * q := by
              rw [finrank_euclideanSpace_fin]; linarith
            rw [setLIntegral_closedBall_enorm_sub_rpow hs (by positivity) x₁,
              setLIntegral_closedBall_enorm_sub_rpow hs (by positivity) x₂,
              finrank_euclideanSpace_fin, hnear_exp_eq]
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.mul_rpow (by positivity) hd.le, Real.mul_rpow (by positivity) hd.le]
            dsimp [C_near, ω]
            ring
  have hA_far : ∫⁻ y in (closedBall x₁ (2 * d))ᶜ, ‖k₀ y‖ₑ ^ q ≤
      ENNReal.ofReal (C_far * d ^ (q * α)) := by
    have hpt : ∀ y ∈ (closedBall x₁ (2 * d))ᶜ,
        ‖k₀ y‖ₑ ^ q ≤ ENNReal.ofReal ((((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q) *
          ENNReal.ofReal (‖x₁ - y‖ ^ ((1 - (n : ℝ)) * q)) := by
      intro y hy
      have hgt : 2 * d < ‖x₁ - y‖ := by
        rw [mem_compl_iff, mem_closedBall, not_le, dist_comm, dist_eq_norm] at hy
        exact hy
      have hy₁ : 0 < ‖x₁ - y‖ := by linarith
      have hy₂_ge : ‖x₁ - y‖ / 2 ≤ ‖x₂ - y‖ := by
        have htri : ‖x₁ - y‖ - ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ := by
          have := norm_sub_le (x₁ - x₂) (x₂ - y)
          have heq : (x₁ - x₂) + (x₂ - y) = x₁ - y := by abel
          have := norm_add_le (x₁ - x₂) (x₂ - y)
          rw [heq] at this
          linarith
        linarith
      have hy₂ : 0 < ‖x₂ - y‖ := by linarith
      have hmin : ‖x₁ - y‖ / 2 ≤ min ‖x₁ - y‖ ‖x₂ - y‖ := le_min (by linarith) hy₂_ge
      have hdiff_norm : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ d := by
        have h1 := abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
        have heq : (x₁ - y) - (x₂ - y) = x₁ - x₂ := by abel
        rwa [heq] at h1
      have hmvt := abs_rpow_sub_rpow_le hn hy₁ hy₂
      have hpow_min : (min ‖x₁ - y‖ ‖x₂ - y‖) ^ (1 - (n : ℝ)) ≤
          2 ^ ((n : ℝ) - 1) * ‖x₁ - y‖ ^ (1 - (n : ℝ)) := by
        calc (min ‖x₁ - y‖ ‖x₂ - y‖) ^ (1 - (n : ℝ))
            ≤ (‖x₁ - y‖ / 2) ^ (1 - (n : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by linarith)
          _ = ‖x₁ - y‖ ^ (1 - (n : ℝ)) / 2 ^ (1 - (n : ℝ)) :=
              Real.div_rpow hy₁.le (by positivity) _
          _ = 2 ^ ((n : ℝ) - 1) * ‖x₁ - y‖ ^ (1 - (n : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_comm]
              congr 2; ring
      have habs : |k₀ y| ≤ ((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1) * d * ‖x₁ - y‖ ^ (1 - (n : ℝ)) := by
        have hn2 : 0 ≤ (n : ℝ) - 2 := by linarith
        calc |k₀ y| ≤ ((n : ℝ) - 2) * (min ‖x₁ - y‖ ‖x₂ - y‖) ^ (1 - (n : ℝ)) *
              |‖x₁ - y‖ - ‖x₂ - y‖| := hmvt
          _ ≤ ((n : ℝ) - 2) * (2 ^ ((n : ℝ) - 1) * ‖x₁ - y‖ ^ (1 - (n : ℝ))) * d := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_min hn2) hdiff_norm
                (abs_nonneg _) (by positivity)
          _ = ((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1) * d * ‖x₁ - y‖ ^ (1 - (n : ℝ)) := by ring
      have hpow : |k₀ y| ^ q ≤ (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q *
          ‖x₁ - y‖ ^ ((1 - (n : ℝ)) * q) := by
        calc |k₀ y| ^ q
            ≤ (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1) * d * ‖x₁ - y‖ ^ (1 - (n : ℝ))) ^ q :=
              Real.rpow_le_rpow (abs_nonneg _) habs hqpos.le
          _ = (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q *
                (‖x₁ - y‖ ^ (1 - (n : ℝ))) ^ q := by
              have h1 : 0 ≤ ((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1) := by
                have : 0 ≤ (n : ℝ) - 2 := by linarith
                positivity
              rw [Real.mul_rpow (mul_nonneg h1 hd.le) (Real.rpow_nonneg hy₁.le _),
                Real.mul_rpow h1 hd.le]
          _ = (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q *
                ‖x₁ - y‖ ^ ((1 - (n : ℝ)) * q) := by
              rw [← Real.rpow_mul hy₁.le]
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le]
      refine (ENNReal.ofReal_le_ofReal hpow).trans ?_
      have h1 : 0 ≤ (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q := by
        have : 0 ≤ (n : ℝ) - 2 := by linarith
        positivity
      rw [ENNReal.ofReal_mul h1]
    have htrans : ∫⁻ y in (closedBall x₁ (2 * d))ᶜ,
          ENNReal.ofReal (‖x₁ - y‖ ^ ((1 - (n : ℝ)) * q)) =
        ∫⁻ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * d))ᶜ,
          ENNReal.ofReal (‖z‖ ^ ((1 - (n : ℝ)) * q)) := by
      have hpre : (fun y ↦ x₁ - y) ⁻¹' (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * d))ᶜ =
          (closedBall x₁ (2 * d))ᶜ := by
        ext y
        simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
      rw [← hpre]
      exact ((volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_sub_left
        x₁).setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft x₁).measurableEmbedding
        (fun z ↦ ENNReal.ofReal (‖z‖ ^ ((1 - (n : ℝ)) * q))) _
    have hint_ext : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦
        ‖z‖ ^ ((1 - (n : ℝ)) * q)) (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * d))ᶜ volume :=
      (integrableOn_norm_rpow_compl_closedBall_iff (by positivity : 0 < 2 * d)).mpr
        (by rw [finrank_euclideanSpace_fin]; linarith)
    calc
      ∫⁻ y in (closedBall x₁ (2 * d))ᶜ, ‖k₀ y‖ₑ ^ q
          ≤ ∫⁻ y in (closedBall x₁ (2 * d))ᶜ,
              ENNReal.ofReal ((((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q) *
                ENNReal.ofReal (‖x₁ - y‖ ^ ((1 - (n : ℝ)) * q)) :=
            setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hpt)
      _ = ENNReal.ofReal ((((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q) *
            ∫⁻ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * d))ᶜ,
              ENNReal.ofReal (‖z‖ ^ ((1 - (n : ℝ)) * q)) := by
            rw [lintegral_const_mul _ (by fun_prop), htrans]
      _ = ENNReal.ofReal ((((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q) *
            ENNReal.ofReal (∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * d))ᶜ,
              ‖z‖ ^ ((1 - (n : ℝ)) * q)) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_ext
              (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
      _ = ENNReal.ofReal (C_far * d ^ (q * α)) := by
            rw [integral_norm_rpow_compl_closedBall (by rw [finrank_euclideanSpace_fin]; linarith)
              (by positivity : 0 < 2 * d), finrank_euclideanSpace_fin, hfar_exp_eq]
            have h1 : 0 ≤ (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q := by
              have : 0 ≤ (n : ℝ) - 2 := by linarith
              positivity
            rw [← ENNReal.ofReal_mul h1]
            congr 1
            rw [Real.mul_rpow (by positivity) hd.le]
            have hd_pow : d ^ q * d ^ (q * (α - 1)) = d ^ (q * α) := by
              rw [← Real.rpow_add hd]
              congr 1; ring
            dsimp [C_far]
            change (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q *
                ((n : ℝ) * ω *
                  -(2 ^ (q * (α - 1)) * d ^ (q * (α - 1)) / (q * (α - 1)))) =
              (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q *
                ((n : ℝ) * ω * -(2 ^ (q * (α - 1)) / (q * (α - 1)))) * d ^ (q * α)
            calc
              (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q * d ^ q *
                  ((n : ℝ) * ω *
                    -(2 ^ (q * (α - 1)) * d ^ (q * (α - 1)) / (q * (α - 1))))
                  = (((n : ℝ) - 2) * 2 ^ ((n : ℝ) - 1)) ^ q *
                      ((n : ℝ) * ω *
                        -(2 ^ (q * (α - 1)) / (q * (α - 1)))) * (d ^ q * d ^ (q * (α - 1))) := by
                    ring
              _ = _ := by rw [hd_pow]
  have htot : ∫⁻ y, ‖k₀ y‖ₑ ^ q ≤ ENNReal.ofReal ((C_near + C_far) * d ^ (q * α)) := by
    rw [← lintegral_add_compl _ measurableSet_closedBall (s := closedBall x₁ (2 * d))]
    refine (add_le_add hA_near hA_far).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hk₀_meas : AEStronglyMeasurable k₀ volume :=
    (by fun_prop : Measurable k₀).aestronglyMeasurable
  have hbound := abs_integral_mul_le_of_lintegral_rpow_le hpq hk₀_meas
    (by positivity : 0 ≤ (C_near + C_far) * d ^ (q * α)) htot hg
  have hrpow : ((C_near + C_far) * d ^ (q * α)) ^ (1 / q) = (C_near + C_far) ^ (1 / q) * d ^ α := by
    rw [Real.mul_rpow (add_nonneg hC_near hC_far) (Real.rpow_nonneg hd.le _),
      ← Real.rpow_mul hd.le]
    congr 2
    field_simp [hqpos.ne']
  rw [hrpow] at hbound
  calc
    c * |∫ y, k₀ y * g y| ≤ c * ((C_near + C_far) ^ (1 / q) * d ^ α *
        (eLpNorm g (ENNReal.ofReal p) volume).toReal) :=
      mul_le_mul_of_nonneg_left hbound hc
    _ = Kconst * d ^ α := by dsimp [Kconst]; ring

private lemma integrable_planarNewtonianKernel_sub_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {g : ℂ → ℝ} (hg : MemLp g (ENNReal.ofReal (2 / (2 - α))) volume)
    (hgc : HasCompactSupport g) (x : ℂ) :
    Integrable (fun y ↦ planarNewtonianKernel (x - y) * g y) volume := by
  let p : ℝ := 2 / (2 - α)
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div_two_sub le_rfl hα0 hα1
  have hqpos : 0 < q := hpq.symm.pos
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let M : ℝ := ‖x‖ + max R 0 + 1
  let k : ℂ → ℝ := (closedBall x M).indicator (fun y ↦ planarNewtonianKernel (x - y))
  have hkeq : (fun y ↦ k y * g y) = fun y ↦ planarNewtonianKernel (x - y) * g y := by
    funext y
    by_cases hy : g y = 0
    · simp [hy]
    · have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport g hy))
      have hymem : y ∈ closedBall x M := by
        rw [mem_closedBall, dist_eq_norm]
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ ≤ R + ‖x‖ := add_le_add_left hyR _
          _ ≤ M := by dsimp [M]; linarith [le_max_left R 0]
      simp [k, hymem]
  rw [← hkeq]
  have hkm : Measurable k := by
    have hGm : Measurable planarNewtonianKernel := by
      have hdef : planarNewtonianKernel = fun z ↦ -(2 * Real.pi)⁻¹ * Real.log ‖z‖ :=
        funext planarNewtonianKernel_def
      rw [hdef]
      fun_prop
    exact (hGm.comp (measurable_const.sub measurable_id)).indicator measurableSet_closedBall
  refine integrable_mul_of_memLp_of_lintegral_rpow_lt_top hpq hkm.aestronglyMeasurable ?_ hg
  have hset : ∫⁻ y, ‖k y‖ₑ ^ q = ∫⁻ y in closedBall x M, ‖planarNewtonianKernel (x - y)‖ₑ ^ q := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ closedBall x M
    · simp [k, hy]
    · simp [k, hy, ENNReal.zero_rpow_of_pos hqpos]
  rw [hset]
  have htrans : ∫⁻ y in closedBall x M, ‖planarNewtonianKernel (x - y)‖ₑ ^ q =
      ∫⁻ z in closedBall (0 : ℂ) M, ‖planarNewtonianKernel z‖ₑ ^ q := by
    have hpre : (fun y : ℂ ↦ x - y) ⁻¹' closedBall (0 : ℂ) M = closedBall x M := by
      ext y
      simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
    rw [← hpre]
    exact ((volume : Measure ℂ).measurePreserving_sub_left x).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun z ↦ ‖planarNewtonianKernel z‖ₑ ^ q) _
  rw [htrans]
  have hlog_int : IntegrableOn (fun z : ℂ ↦ |Real.log ‖z‖| ^ q) (closedBall (0 : ℂ) M) volume :=
    integrableOn_abs_log_norm_rpow_closedBall hqpos M
  have hrew : (∫⁻ z in closedBall (0 : ℂ) M, ‖planarNewtonianKernel z‖ₑ ^ q) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ q) *
        ∫⁻ z in closedBall (0 : ℂ) M, ENNReal.ofReal (|Real.log ‖z‖| ^ q) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, planarNewtonianKernel_def, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hqpos.le,
      Real.mul_rpow (by positivity) (abs_nonneg _),
      ENNReal.ofReal_mul (by positivity)]
  rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hlog_int
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Global $\alpha$-Hölder bound for the planar Newtonian potential.** If `0 < α < 1` and
`g ∈ L^{2/(2-α)}(ℂ)` has compact support, then `G₂ ⋆ g` is globally `α`-Hölder on `ℂ`. -/
theorem exists_holder_bound_planarNewtonianKernel_convolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {g : ℂ → ℝ} (hg : MemLp g (ENNReal.ofReal (2 / (2 - α))) volume)
    (hgc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₁ x₂ : ℂ,
      |(planarNewtonianKernel ⋆ g) x₁ - (planarNewtonianKernel ⋆ g) x₂| ≤ C * ‖x₁ - x₂‖ ^ α := by
  let p : ℝ := 2 / (2 - α)
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div_two_sub le_rfl hα0 hα1
  have hq_val : q = 2 / α := by
    have h1 : 1 / q = 1 - 1 / p := by
      have := hpq.inv_add_inv_eq_one
      simp only [one_div]; linarith
    have h2 : 1 / p = (2 - α) / 2 := by dsimp [p]; field_simp
    have h3 : 1 / q = α / 2 := by linarith
    have hq0 : q ≠ 0 := hpq.symm.pos.ne'
    have hα0' : α ≠ 0 := hα0.ne'
    field_simp at h3 ⊢
    linarith
  have hqpos : 0 < q := hpq.symm.pos
  have hqgt2 : 2 < q := by
    rw [hq_val, lt_div_iff₀ hα0]
    linarith
  let Ilog : ℝ := ∫ w in closedBall (0 : ℂ) 3, |Real.log ‖w‖| ^ q
  have hIlog_nonneg : 0 ≤ Ilog :=
    setIntegral_nonneg measurableSet_closedBall fun w _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let C_near : ℝ := 2 * (Real.pi⁻¹) ^ q * Ilog
  let C_far : ℝ := (Real.pi⁻¹) ^ q * (2 * Real.pi * (-(2 ^ (2 - q) / (2 - q))))
  have hC_near : 0 ≤ C_near := by dsimp [C_near]; positivity
  have hC_far : 0 ≤ C_far := by
    dsimp [C_far]
    have hfrac : 0 ≤ -(2 ^ (2 - q) / (2 - q)) := by
      have : 2 ^ (2 - q) / (2 - q) < 0 := div_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
    positivity
  let Kconst : ℝ := (C_near + C_far) ^ (1 / q) * (eLpNorm g (ENNReal.ofReal p) volume).toReal
  refine ⟨Kconst, by positivity, fun x₁ x₂ ↦ ?_⟩
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · simp [Real.zero_rpow hα0.ne']
  set d : ℝ := ‖x₁ - x₂‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hint₁ : Integrable (fun y ↦ planarNewtonianKernel (x₁ - y) * g y) volume :=
    integrable_planarNewtonianKernel_sub_mul hα0 hα1 hg hgc x₁
  have hint₂ : Integrable (fun y ↦ planarNewtonianKernel (x₂ - y) * g y) volume :=
    integrable_planarNewtonianKernel_sub_mul hα0 hα1 hg hgc x₂
  let k : ℂ → ℝ := fun y ↦ planarNewtonianKernel (x₁ - y) - planarNewtonianKernel (x₂ - y)
  have hdiff_eq : (planarNewtonianKernel ⋆ g) x₁ - (planarNewtonianKernel ⋆ g) x₂ =
      ∫ y, k y * g y := by
    rw [convolution_lsmul_swap, convolution_lsmul_swap]
    simp only [smul_eq_mul]
    rw [← integral_sub hint₁ hint₂]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp [k]; ring
  rw [hdiff_eq]
  -- Rescaled logarithmic integral on a ball of radius `3d` around any center `c`.
  have hlog_ball : ∀ c : ℂ,
      ∫⁻ y in closedBall c (3 * d), ENNReal.ofReal (|Real.log (‖c - y‖ / d)| ^ q) =
        ENNReal.ofReal (Ilog * d ^ 2) := by
    intro c
    have htrans : ∫⁻ y in closedBall c (3 * d), ENNReal.ofReal (|Real.log (‖c - y‖ / d)| ^ q) =
        ∫⁻ z in closedBall (0 : ℂ) (3 * d), ENNReal.ofReal (|Real.log (‖z‖ / d)| ^ q) := by
      have hpre : (fun y : ℂ ↦ c - y) ⁻¹' closedBall (0 : ℂ) (3 * d) = closedBall c (3 * d) := by
        ext y; simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
      rw [← hpre]
      exact ((volume : Measure ℂ).measurePreserving_sub_left c).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.subLeft c).measurableEmbedding
        (fun z ↦ ENNReal.ofReal (|Real.log (‖z‖ / d)| ^ q)) _
    rw [htrans]
    have hscale_fun : (closedBall (0 : ℂ) (3 * d)).indicator
        (fun z : ℂ ↦ |Real.log (‖z‖ / d)| ^ q) =
        fun z : ℂ ↦ (closedBall (0 : ℂ) 3).indicator
          (fun w : ℂ ↦ |Real.log ‖w‖| ^ q) (d⁻¹ • z) := by
      funext z
      have hmem : d⁻¹ • z ∈ closedBall (0 : ℂ) 3 ↔ z ∈ closedBall (0 : ℂ) (3 * d) := by
        rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd, mul_comm d 3]
      have hnorm : ‖d⁻¹ • z‖ = ‖z‖ / d := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_eq_div]
      by_cases hz : z ∈ closedBall (0 : ℂ) (3 * d)
      · rw [indicator_of_mem hz, indicator_of_mem (hmem.mpr hz), hnorm]
      · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mp hz)]
    have hint_3 : Integrable ((closedBall (0 : ℂ) 3).indicator
        (fun w : ℂ ↦ |Real.log ‖w‖| ^ q)) volume :=
      (integrableOn_abs_log_norm_rpow_closedBall hqpos 3).integrable_indicator
        measurableSet_closedBall
    have hint_3d : IntegrableOn (fun z : ℂ ↦ |Real.log (‖z‖ / d)| ^ q)
        (closedBall (0 : ℂ) (3 * d)) volume := by
      rw [← integrable_indicator_iff measurableSet_closedBall, hscale_fun]
      exact hint_3.comp_smul (inv_ne_zero hd.ne')
    rw [← ofReal_integral_eq_lintegral_ofReal hint_3d
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← integral_indicator measurableSet_closedBall, hscale_fun,
      Measure.integral_comp_inv_smul volume _ d, Complex.finrank_real_complex,
      abs_of_pos (pow_pos hd 2), smul_eq_mul, integral_indicator measurableSet_closedBall]
    congr 1; dsimp [Ilog]; ring
  have hA_near : ∫⁻ y in closedBall x₁ (2 * d), ‖k y‖ₑ ^ q ≤
      ENNReal.ofReal (C_near * d ^ 2) := by
    have hpt : ∀ᵐ y ∂volume.restrict (closedBall x₁ (2 * d)),
        ‖k y‖ₑ ^ q ≤ ENNReal.ofReal ((Real.pi⁻¹) ^ q) *
          (ENNReal.ofReal (|Real.log (‖x₁ - y‖ / d)| ^ q) +
           ENNReal.ofReal (|Real.log (‖x₂ - y‖ / d)| ^ q)) := by
      have hnull : volume ({x₁, x₂} : Set ℂ) = 0 := (Set.toFinite _).measure_zero volume
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with y hy
      have hy₁ : 0 < ‖x₁ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (by simp [h]))
      have hy₂ : 0 < ‖x₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (by simp [h]))
      have hkeq' : k y = -(2 * Real.pi)⁻¹ *
          (Real.log (‖x₁ - y‖ / d) - Real.log (‖x₂ - y‖ / d)) := by
        dsimp [k]
        rw [planarNewtonianKernel_def, planarNewtonianKernel_def,
          Real.log_div hy₁.ne' hd.ne', Real.log_div hy₂.ne' hd.ne']
        ring
      have habs : |k y| ≤ (2 * Real.pi)⁻¹ *
          (|Real.log (‖x₁ - y‖ / d)| + |Real.log (‖x₂ - y‖ / d)|) := by
        rw [hkeq', abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      have hpow : |k y| ^ q ≤ (Real.pi⁻¹) ^ q *
          (|Real.log (‖x₁ - y‖ / d)| ^ q + |Real.log (‖x₂ - y‖ / d)| ^ q) := by
        calc |k y| ^ q
            ≤ ((2 * Real.pi)⁻¹ *
                (|Real.log (‖x₁ - y‖ / d)| + |Real.log (‖x₂ - y‖ / d)|)) ^ q :=
              Real.rpow_le_rpow (abs_nonneg _) habs hqpos.le
          _ = (2 * Real.pi)⁻¹ ^ q *
                (|Real.log (‖x₁ - y‖ / d)| + |Real.log (‖x₂ - y‖ / d)|) ^ q :=
              Real.mul_rpow (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ (2 * Real.pi)⁻¹ ^ q * (2 ^ q *
                (|Real.log (‖x₁ - y‖ / d)| ^ q + |Real.log (‖x₂ - y‖ / d)| ^ q)) :=
              mul_le_mul_of_nonneg_left
                (rpow_add_le_two_rpow (abs_nonneg _) (abs_nonneg _) hqpos.le) (by positivity)
          _ = (Real.pi⁻¹) ^ q *
                (|Real.log (‖x₁ - y‖ / d)| ^ q + |Real.log (‖x₂ - y‖ / d)| ^ q) := by
              rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
              have h2pi : (2 * Real.pi)⁻¹ * 2 = Real.pi⁻¹ := by field_simp
              rw [h2pi]
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le]
      refine (ENNReal.ofReal_le_ofReal hpow).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    have hsub₁ : closedBall x₁ (2 * d) ⊆ closedBall x₁ (3 * d) :=
      closedBall_subset_closedBall (by linarith)
    have hsub₂ : closedBall x₁ (2 * d) ⊆ closedBall x₂ (3 * d) := by
      intro y hy
      rw [mem_closedBall] at hy ⊢
      have hd' : dist x₁ x₂ = d := dist_eq_norm x₁ x₂
      linarith [dist_triangle y x₁ x₂]
    calc
      ∫⁻ y in closedBall x₁ (2 * d), ‖k y‖ₑ ^ q
          ≤ ∫⁻ y in closedBall x₁ (2 * d), ENNReal.ofReal ((Real.pi⁻¹) ^ q) *
              (ENNReal.ofReal (|Real.log (‖x₁ - y‖ / d)| ^ q) +
               ENNReal.ofReal (|Real.log (‖x₂ - y‖ / d)| ^ q)) :=
            lintegral_mono_ae hpt
      _ = ENNReal.ofReal ((Real.pi⁻¹) ^ q) *
            ((∫⁻ y in closedBall x₁ (2 * d), ENNReal.ofReal (|Real.log (‖x₁ - y‖ / d)| ^ q)) +
             (∫⁻ y in closedBall x₁ (2 * d), ENNReal.ofReal (|Real.log (‖x₂ - y‖ / d)| ^ q))) := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
      _ ≤ ENNReal.ofReal ((Real.pi⁻¹) ^ q) *
            ((∫⁻ y in closedBall x₁ (3 * d), ENNReal.ofReal (|Real.log (‖x₁ - y‖ / d)| ^ q)) +
             (∫⁻ y in closedBall x₂ (3 * d), ENNReal.ofReal (|Real.log (‖x₂ - y‖ / d)| ^ q))) := by
            gcongr
      _ = ENNReal.ofReal (C_near * d ^ 2) := by
            rw [hlog_ball x₁, hlog_ball x₂,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [C_near]; ring
  have hA_far : ∫⁻ y in (closedBall x₁ (2 * d))ᶜ, ‖k y‖ₑ ^ q ≤
      ENNReal.ofReal (C_far * d ^ 2) := by
    have hpt : ∀ y ∈ (closedBall x₁ (2 * d))ᶜ,
        ‖k y‖ₑ ^ q ≤ ENNReal.ofReal ((Real.pi⁻¹) ^ q * d ^ q) *
          ENNReal.ofReal (‖x₁ - y‖ ^ (-q)) := by
      intro y hy
      have hgt : 2 * d < ‖x₁ - y‖ := by
        rw [mem_compl_iff, mem_closedBall, not_le, dist_comm, dist_eq_norm] at hy
        exact hy
      have hy₁ : 0 < ‖x₁ - y‖ := by linarith
      have habs : |k y| ≤ Real.pi⁻¹ * (d / ‖x₁ - y‖) := by
        have hsub_eq : (x₁ - y) - (x₁ - x₂) = x₂ - y := by abel
        have h1 := abs_planarNewtonianKernel_sub_sub_le (z := x₁ - y) (y := x₁ - x₂) (R := d)
          le_rfl hgt.le hy₁
        rw [hsub_eq, abs_sub_comm] at h1
        exact h1
      have hpow : |k y| ^ q ≤ (Real.pi⁻¹) ^ q * d ^ q * ‖x₁ - y‖ ^ (-q) := by
        calc |k y| ^ q
            ≤ (Real.pi⁻¹ * (d / ‖x₁ - y‖)) ^ q :=
              Real.rpow_le_rpow (abs_nonneg _) habs hqpos.le
          _ = (Real.pi⁻¹) ^ q * (d / ‖x₁ - y‖) ^ q :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (Real.pi⁻¹) ^ q * (d ^ q / ‖x₁ - y‖ ^ q) := by
              rw [Real.div_rpow hd.le hy₁.le]
          _ = (Real.pi⁻¹) ^ q * d ^ q * ‖x₁ - y‖ ^ (-q) := by
              rw [Real.rpow_neg hy₁.le, div_eq_mul_inv, mul_assoc]
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le]
      refine (ENNReal.ofReal_le_ofReal hpow).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
    have htrans : ∫⁻ y in (closedBall x₁ (2 * d))ᶜ, ENNReal.ofReal (‖x₁ - y‖ ^ (-q)) =
        ∫⁻ z in (closedBall (0 : ℂ) (2 * d))ᶜ, ENNReal.ofReal (‖z‖ ^ (-q)) := by
      have hpre : (fun y : ℂ ↦ x₁ - y) ⁻¹' (closedBall (0 : ℂ) (2 * d))ᶜ =
          (closedBall x₁ (2 * d))ᶜ := by
        ext y; simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
      rw [← hpre]
      exact ((volume : Measure ℂ).measurePreserving_sub_left x₁).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.subLeft x₁).measurableEmbedding
        (fun z ↦ ENNReal.ofReal (‖z‖ ^ (-q))) _
    have hint_ext : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-q))
        (closedBall (0 : ℂ) (2 * d))ᶜ volume :=
      (integrableOn_norm_rpow_compl_closedBall_iff (by positivity : 0 < 2 * d)).mpr
        (by rw [Complex.finrank_real_complex]; norm_num; linarith)
    calc
      ∫⁻ y in (closedBall x₁ (2 * d))ᶜ, ‖k y‖ₑ ^ q
          ≤ ∫⁻ y in (closedBall x₁ (2 * d))ᶜ,
              ENNReal.ofReal ((Real.pi⁻¹) ^ q * d ^ q) *
                ENNReal.ofReal (‖x₁ - y‖ ^ (-q)) :=
            setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hpt)
      _ = ENNReal.ofReal ((Real.pi⁻¹) ^ q * d ^ q) *
            ∫⁻ z in (closedBall (0 : ℂ) (2 * d))ᶜ, ENNReal.ofReal (‖z‖ ^ (-q)) := by
            rw [lintegral_const_mul _ (by fun_prop), htrans]
      _ = ENNReal.ofReal ((Real.pi⁻¹) ^ q * d ^ q) *
            ENNReal.ofReal (∫ z in (closedBall (0 : ℂ) (2 * d))ᶜ, ‖z‖ ^ (-q)) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_ext
              (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
      _ = ENNReal.ofReal (C_far * d ^ 2) := by
            rw [integral_norm_rpow_compl_closedBall
              (by rw [Complex.finrank_real_complex]; norm_num; linarith)
              (by positivity : 0 < 2 * d), Complex.finrank_real_complex]
            have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by simp [Measure.real]
            rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hexp : (2 : ℝ) + -q = 2 - q := by ring
            rw [Nat.cast_ofNat, hexp, Real.mul_rpow (by positivity) hd.le]
            have hd_pow : d ^ q * d ^ (2 - q) = d ^ 2 := by
              rw [← Real.rpow_add hd, add_sub_cancel, Real.rpow_two]
            dsimp [C_far]
            calc
              (Real.pi⁻¹) ^ q * d ^ q * (2 * Real.pi * -(2 ^ (2 - q) * d ^ (2 - q) / (2 - q)))
                  = (Real.pi⁻¹) ^ q * (2 * Real.pi * -(2 ^ (2 - q) / (2 - q))) *
                      (d ^ q * d ^ (2 - q)) := by ring
              _ = _ := by rw [hd_pow]
  have htot : ∫⁻ y, ‖k y‖ₑ ^ q ≤ ENNReal.ofReal ((C_near + C_far) * d ^ 2) := by
    rw [← lintegral_add_compl _ measurableSet_closedBall (s := closedBall x₁ (2 * d))]
    refine (add_le_add hA_near hA_far).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hk_meas : AEStronglyMeasurable k volume := by
    have hGm : Measurable planarNewtonianKernel := by
      have hdef : planarNewtonianKernel = fun z ↦ -(2 * Real.pi)⁻¹ * Real.log ‖z‖ :=
        funext planarNewtonianKernel_def
      rw [hdef]
      fun_prop
    exact ((hGm.comp (measurable_const.sub measurable_id)).sub
      (hGm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hbound := abs_integral_mul_le_of_lintegral_rpow_le hpq hk_meas
    (by positivity : 0 ≤ (C_near + C_far) * d ^ 2) htot hg
  have hrpow : ((C_near + C_far) * d ^ 2) ^ (1 / q) = (C_near + C_far) ^ (1 / q) * d ^ α := by
    rw [Real.mul_rpow (add_nonneg hC_near hC_far) (sq_nonneg d),
      ← Real.rpow_two d, ← Real.rpow_mul hd.le]
    congr 2
    rw [hq_val]
    field_simp [hα0.ne']
  rw [hrpow] at hbound
  calc
    |∫ y, k y * g y| ≤ (C_near + C_far) ^ (1 / q) * d ^ α *
        (eLpNorm g (ENNReal.ofReal p) volume).toReal := hbound
    _ = Kconst * d ^ α := by dsimp [Kconst]; ring

end TauCeti
