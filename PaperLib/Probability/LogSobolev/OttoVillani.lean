module

public import PaperLib.InformationTheory.KullbackLeibler.Talagrand
public import PaperLib.Probability.LogSobolev.Herbst

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.MeasureTheory.OptimalTransport.PowerHopfLax
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.OttoReznikoffCore
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous

/-!
# The Otto–Villani Theorem: Log-Sobolev Inequalities Imply `T₂`

This module formalizes the Otto–Villani theorem: on any finite-dimensional real Borel normed space
`E`, every probability measure `μ` satisfying a logarithmic Sobolev inequality
`MeasureTheory.Measure.LogSobolevInequality μ C` (`C : ℝ≥0`) satisfies Talagrand's quadratic
transportation–entropy inequality `InformationTheory.HasQuadraticTransportEntropy μ C`, i.e.,
`TauCeti.wassersteinEDist 2 ν μ ^ 2 ≤ 2 * C * InformationTheory.klDiv ν μ` for every Borel
probability measure `ν` with finite Kullback–Leibler divergence `klDiv ν μ ≠ ⊤` (and
unconditionally when `0 < C`).

The proof proceeds in two cases:
1. **Degenerate constant `C = 0`**: `LogSobolevInequality.hasTransportEntropy` (`Herbst.lean`)
   gives `W₁(ν, μ) = 0` whenever `klDiv ν μ ≠ ⊤`, whence `ν = μ` and `W₂(ν, μ) = 0`.
2. **Positive constant `0 < C`**: Kantorovich duality for the lower-semicontinuous quadratic cost
   `edist ^ 2`
   (`TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous`) reduces
   the bound to dual-feasible bounded continuous pairs `f + g ≤ dist · · ^ 2`. Setting
   `φ := -g / (2 * C)` and evolving `φ` by the quadratic Hopf–Lax semigroup `Q_a φ`
   (`TauCeti.metricHopfLaxReal 2 a φ`), compact argmin localization, upper semicontinuity of the
   maximal displacement `hlDplus φ a`, mollified spatial gradient bounds via
   `HasCompactSupport.fderiv_convolution_left_apply_le`, and the logarithmic Sobolev inequality
   show that `Λ(t) = t⁻¹ log ∫ exp (t Q_{C t} φ) dμ` satisfies the right Dini nonpositivity
   condition, yielding `log ∫ exp (Q_C φ) dμ ≤ ∫ φ dμ` and closing via Donsker–Varadhan duality
   (`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`).

As consequences and witnesses, we establish the quadratic Wasserstein bound for Lipschitz-tilted
measures `μ.tilted ψ`, prove that the symmetric Rademacher measure fails
`HasQuadraticTransportEntropy` for every `c : ℝ≥0` despite satisfying `T₁(1)`, and package a joint
`T₂` vs. `T₁` separation witness alongside the sharp standard Gaussian `T₂(1)` law.

## Main declarations

* `MeasureTheory.Measure.LogSobolevInequality.hasQuadraticTransportEntropy`,
  `MeasureTheory.Measure.LogSobolevInequality.hasQuadraticTransportEntropy_of_nonneg`:
  the Otto–Villani theorem `LSI(C) ⟹ T₂(C)`.
* `MeasureTheory.Measure.LogSobolevInequality.wassersteinEDist_two_sq_le_klDiv`,
  `MeasureTheory.Measure.LogSobolevInequality.wassersteinEDist_two_sq_le_klDiv_of_pos`:
  explicit `W₂(ν, μ)² ≤ 2 C klDiv ν μ` bounds.
* `MeasureTheory.Measure.LogSobolevInequality.wassersteinEDist_two_tilted_le`:
  quadratic Wasserstein tilt bound `W₂(μ.tilted ψ, μ) ≤ C L` for `L`-Lipschitz `ψ`.
* `MeasureTheory.Measure.not_hasQuadraticTransportEntropy_rademacherMeasure`,
  `MeasureTheory.Measure.exists_hasTransportEntropy_and_not_hasQuadraticTransportEntropy`:
  failure of `T₂` for the Rademacher law and strict `T₁` vs. `T₂` separation alongside sharp
  Gaussian `T₂(1)`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-! ### Part 1: Elementary analysis helpers and quadratic Hopf–Lax semigroup estimates -/

section AnalysisHelpers

private lemma exp_neg_le_one_sub_add_sq_half {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r) ≤ 1 - r + r ^ 2 / 2 := by
  let F : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hF_deriv (u : ℝ) : HasDerivAt F (-1 + u + Real.exp (-u)) u := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + u) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
        ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
      ((hasDerivAt_id u).neg.exp).congr_deriv (by simp)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hF_mono : Monotone F := monotone_of_deriv_nonneg
    (fun u ↦ (hF_deriv u).differentiableAt) fun u ↦ by
      rw [(hF_deriv u).deriv]
      linarith [Real.add_one_le_exp (-u)]
  have h0 : F 0 = 0 := by simp [F]
  have hle : 0 ≤ F r := h0 ▸ hF_mono hr
  dsimp only [F] at hle
  linarith

private lemma le_of_continuousOn_of_eventually_sub_le {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hdini : ∀ t ∈ Ico a b, ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, f (t + h) - f t ≤ ε * h) :
    f b ≤ f a := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact le_rfl
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra! hgt
  let ε' : ℝ := ε / (b - a)
  have hε' : 0 < ε' := div_pos hε (sub_pos.mpr hab')
  let g : ℝ → ℝ := fun x ↦ f x - f a - ε' * (x - a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hf.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hgb : 0 < g b := by
    dsimp [g, ε']
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab').ne']
    linarith
  let T : Set ℝ := {x ∈ Icc a b | 0 < g x}
  have hbT : b ∈ T := ⟨⟨hab'.le, le_rfl⟩, hgb⟩
  have hT_bdd : BddBelow T := ⟨a, fun _ hx ↦ hx.1.1⟩
  let c : ℝ := sInf T
  have hac : a ≤ c := le_csInf ⟨b, hbT⟩ fun _ hx ↦ hx.1.1
  have hcb : c ≤ b := csInf_le hT_bdd hbT
  have hgc : g c ≤ 0 := by
    rcases hac.eq_or_lt with hca | hac'
    · rw [← hca]; simp [g]
    · have hc_mem : c ∈ closure (Ico a c) := by
        rw [closure_Ico hac'.ne]; exact ⟨hac'.le, le_rfl⟩
      have hne : (𝓝[Ico a c] c).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hc_mem
      have hsub : Ico a c ⊆ Icc a b := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hcb)
      have htend : Tendsto g (𝓝[Ico a c] c) (𝓝 (g c)) :=
        (hg_cont c ⟨hac, hcb⟩).mono hsub
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
      by_contra! hx_pos
      have hxT : x ∈ T := ⟨hsub hx, hx_pos⟩
      exact (csInf_le hT_bdd hxT).not_gt hx.2
  have hcb' : c < b := lt_of_le_of_ne hcb fun heq ↦ by rw [heq] at hgc; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hdini c ⟨hac, hcb'⟩ (ε' / 2) (half_pos hε'))
  have hlow : ∀ x ∈ T, c + δ ≤ x := by
    intro x hx
    have hcx : c ≤ x := csInf_le hT_bdd hx
    have hne : x ≠ c := fun heq ↦ by rw [heq] at hx; linarith [hx.2]
    have hcx' : c < x := lt_of_le_of_ne hcx hne.symm
    by_contra! hlt
    have hmem : x - c ∈ ball (0 : ℝ) δ ∩ Ioi 0 := by
      refine ⟨?_, sub_pos.mpr hcx'⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hcx')]
      exact sub_lt_iff_lt_add'.mpr hlt
    have hf_sub : f (c + (x - c)) - f c ≤ (ε' / 2) * (x - c) := hδ hmem
    rw [add_sub_cancel] at hf_sub
    have hgx : g x < 0 := by
      have : g x - g c = f x - f c - ε' * (x - c) := by dsimp [g]; ring
      nlinarith [sub_pos.mpr hcx']
    exact hgx.not_gt hx.2
  have hle_sInf : c + δ ≤ c := le_csInf ⟨b, hbT⟩ hlow
  linarith

end AnalysisHelpers

section HopfLaxBasic

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def hl (φ : E → ℝ) (a : ℝ) (x : E) : ℝ :=
  TauCeti.metricHopfLaxReal 2 a φ x

private lemma hl_eq_iInf {φ : E → ℝ} {a : ℝ} (ha : 0 < a) (x : E) :
    hl φ a x = ⨅ y : E, (φ y + dist x y ^ 2 / (2 * a)) := by
  rw [hl, TauCeti.metricHopfLaxReal_of_pos ha]
  exact iInf_congr fun y ↦ by simp [show (2 : ℝ) - 1 = 1 by norm_num]

private lemma hl_bddBelow {φ : E → ℝ} {M : ℝ} (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x : E) :
    BddBelow (range fun y : E ↦ φ y + dist x y ^ 2 / (2 * a)) :=
  ⟨-M, forall_mem_range.2 fun y ↦ by
    have hy : -M ≤ φ y := (abs_le.mp (hM y)).1
    have hnn : 0 ≤ dist x y ^ 2 / (2 * a) := by positivity
    linarith⟩

private lemma hl_le {φ : E → ℝ} {M : ℝ} (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x y : E) :
    hl φ a x ≤ φ y + dist x y ^ 2 / (2 * a) := by
  rw [hl_eq_iInf ha]; exact ciInf_le (hl_bddBelow hM ha x) y

private lemma hl_le_self {φ : E → ℝ} {M : ℝ} (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x : E) :
    hl φ a x ≤ φ x := by
  simpa using hl_le hM ha x x

private lemma abs_hl_le {φ : E → ℝ} {M : ℝ} (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x : E) :
    |hl φ a x| ≤ M := by
  refine abs_le.mpr ⟨?_, (hl_le_self hM ha x).trans (abs_le.mp (hM x)).2⟩
  rw [hl_eq_iInf ha]
  refine le_ciInf fun y ↦ ?_
  have hy : -M ≤ φ y := (abs_le.mp (hM y)).1
  have hnn : 0 ≤ dist x y ^ 2 / (2 * a) := by positivity
  linarith

private noncomputable def hlArgmin (φ : E → ℝ) (a : ℝ) (x : E) : Set E :=
  {y : E | φ y + dist x y ^ 2 / (2 * a) = hl φ a x}

private noncomputable def hlDplus (φ : E → ℝ) (a : ℝ) (x : E) : ℝ :=
  sSup ((fun y ↦ dist x y) '' hlArgmin φ a x)

private lemma hlArgmin_subset_closedBall {φ : E → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    {a : ℝ} (ha : 0 < a) (x : E) :
    hlArgmin φ a x ⊆ closedBall x (√(4 * a * M)) := by
  intro y hy
  rw [mem_closedBall, dist_comm]
  by_contra! hgt
  have hsq : 4 * a * M < dist x y ^ 2 := by
    have h1 := Real.sq_sqrt (by positivity : 0 ≤ 4 * a * M)
    nlinarith [Real.sqrt_nonneg (4 * a * M)]
  have hdiv : 2 * M < dist x y ^ 2 / (2 * a) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hy_low : -M ≤ φ y := (abs_le.mp (hM y)).1
  have hx_up : φ x ≤ M := (abs_le.mp (hM x)).2
  have hle : hl φ a x ≤ M := (hl_le_self hM ha x).trans hx_up
  have heq : φ y + dist x y ^ 2 / (2 * a) = hl φ a x := hy
  linarith

end HopfLaxBasic

section HopfLaxProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma hlArgmin_nonempty {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x : E) :
    (hlArgmin φ a x).Nonempty := by
  let R : ℝ := √(4 * a * M)
  let F : E → ℝ := fun y ↦ φ y + dist x y ^ 2 / (2 * a)
  have hF_cont : Continuous F := hφ.add (((continuous_const.dist continuous_id).pow 2).div_const _)
  have hx_mem : x ∈ closedBall x R := mem_closedBall_self (Real.sqrt_nonneg _)
  have hcomp : IsCompact (closedBall x R) := isCompact_closedBall x R
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hcomp.exists_isMinOn ⟨x, hx_mem⟩ hF_cont.continuousOn
  have hmin_all : ∀ y : E, F y₀ ≤ F y := fun y ↦ by
    by_cases hy : y ∈ closedBall x R
    · exact hy₀_min hy
    · have hgt : R < dist x y := by simpa [mem_closedBall, dist_comm] using hy
      have hsq : 4 * a * M < dist x y ^ 2 := by
        have h1 := Real.sq_sqrt (by positivity : 0 ≤ 4 * a * M)
        nlinarith [Real.sqrt_nonneg (4 * a * M)]
      have hdiv : 2 * M < dist x y ^ 2 / (2 * a) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hFy₀_le : F y₀ ≤ M := (hy₀_min hx_mem).trans (by
        simpa [F] using (abs_le.mp (hM x)).2)
      have hy_low : -M ≤ φ y := (abs_le.mp (hM y)).1
      dsimp only [F] at hFy₀_le ⊢
      linarith
  refine ⟨y₀, le_antisymm ?_ ?_⟩
  · rw [hl_eq_iInf ha]; exact le_ciInf hmin_all
  · exact hl_le hM ha x y₀

private lemma hlArgmin_isCompact {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x : E) :
    IsCompact (hlArgmin φ a x) := by
  have hcl : IsClosed (hlArgmin φ a x) :=
    isClosed_eq (hφ.add (((continuous_const.dist continuous_id).pow 2).div_const _))
      continuous_const
  exact (isCompact_closedBall x (√(4 * a * M))).of_isClosed_subset hcl
    (hlArgmin_subset_closedBall hM0 hM ha x)

private lemma exists_mem_hlArgmin_dist_eq_hlDplus {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x : E) :
    ∃ y ∈ hlArgmin φ a x, dist x y = hlDplus φ a x := by
  have hcomp : IsCompact ((fun y ↦ dist x y) '' hlArgmin φ a x) :=
    (hlArgmin_isCompact hφ hM0 hM ha x).image (continuous_const.dist continuous_id)
  have hne : ((fun y ↦ dist x y) '' hlArgmin φ a x).Nonempty :=
    (hlArgmin_nonempty hφ hM0 hM ha x).image _
  obtain ⟨y, hy_mem, hy_eq⟩ := hcomp.sSup_mem hne
  exact ⟨y, hy_mem, hy_eq⟩

private lemma hlDplus_nonneg {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x : E) : 0 ≤ hlDplus φ a x := by
  obtain ⟨y, -, hy⟩ := exists_mem_hlArgmin_dist_eq_hlDplus hφ hM0 hM ha x
  exact hy ▸ dist_nonneg

private lemma hlDplus_le {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (x : E) :
    hlDplus φ a x ≤ √(4 * a * M) := by
  obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_hlArgmin_dist_eq_hlDplus hφ hM0 hM ha x
  rw [← hy_eq, dist_comm]
  exact hlArgmin_subset_closedBall hM0 hM ha x hy_mem

private lemma dist_le_hlDplus {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) {x y : E} (hy : y ∈ hlArgmin φ a x) :
    dist x y ≤ hlDplus φ a x := by
  have hcomp : IsCompact ((fun z ↦ dist x z) '' hlArgmin φ a x) :=
    (hlArgmin_isCompact hφ hM0 hM ha x).image (continuous_const.dist continuous_id)
  exact le_csSup hcomp.bddAbove (mem_image_of_mem _ hy)

private lemma exists_lipschitzWith_hl {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ≥0, LipschitzWith L (hl φ a) := by
  let R : ℝ := √(4 * a * M)
  let L0 : ℝ := max ((2 * R + 1) / (2 * a)) (2 * M)
  have hL0 : 0 ≤ L0 := le_max_of_le_right (by positivity)
  refine ⟨⟨L0, hL0⟩, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  have hone (u v : E) : hl φ a u - hl φ a v ≤ L0 * dist u v := by
    by_cases hduv : dist u v ≤ 1
    · obtain ⟨y, hy⟩ := hlArgmin_nonempty hφ hM0 hM ha v
      have hy_dist : dist v y ≤ R := by
        simpa [mem_closedBall, dist_comm] using hlArgmin_subset_closedBall hM0 hM ha v hy
      have hu_le : hl φ a u ≤ φ y + dist u y ^ 2 / (2 * a) := hl_le hM ha u y
      have hv_eq : φ y + dist v y ^ 2 / (2 * a) = hl φ a v := hy
      have hdiff :
          hl φ a u - hl φ a v ≤ (dist u y + dist v y) * (dist u y - dist v y) / (2 * a) := by
        have heq : dist u y ^ 2 / (2 * a) - dist v y ^ 2 / (2 * a) =
            (dist u y + dist v y) * (dist u y - dist v y) / (2 * a) := by
          rw [← sub_div]; ring
        linarith
      have hsum : dist u y + dist v y ≤ 2 * R + 1 := by
        have htri : dist u y ≤ dist u v + dist v y := dist_triangle u v y
        linarith
      have hsub : dist u y - dist v y ≤ dist u v := by linarith [dist_triangle u v y]
      have hnum : (dist u y + dist v y) * (dist u y - dist v y) ≤ (2 * R + 1) * dist u v := by
        by_cases hpos : 0 ≤ dist u y - dist v y
        · exact mul_le_mul hsum hsub hpos (by positivity)
        · have hneg : (dist u y + dist v y) * (dist u y - dist v y) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (add_nonneg dist_nonneg dist_nonneg) (le_of_not_ge hpos)
          exact hneg.trans (by positivity)
      calc hl φ a u - hl φ a v
          ≤ (dist u y + dist v y) * (dist u y - dist v y) / (2 * a) := hdiff
        _ ≤ ((2 * R + 1) * dist u v) / (2 * a) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = ((2 * R + 1) / (2 * a)) * dist u v := by ring
        _ ≤ L0 * dist u v := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · push Not at hduv
      have hu_up := (abs_le.mp (abs_hl_le hM ha u)).2
      have hv_low := (abs_le.mp (abs_hl_le hM ha v)).1
      calc hl φ a u - hl φ a v ≤ 2 * M := by linarith
        _ = (2 * M) * 1 := (mul_one _).symm
        _ ≤ (2 * M) * dist u v := mul_le_mul_of_nonneg_left hduv.le (by positivity)
        _ ≤ L0 * dist u v := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hone x₁ x₂⟩
  have h2 := hone x₂ x₁
  rw [dist_comm] at h2
  change -(L0 * dist x₁ x₂) ≤ hl φ a x₁ - hl φ a x₂
  linarith

private lemma upperSemicontinuous_hlDplus {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) :
    UpperSemicontinuous (hlDplus φ a) := by
  intro x₀ θ hθ
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ x : E, dist x x₀ < 1 / ((n : ℝ) + 1) ∧ θ ≤ hlDplus φ a x := by
    intro n
    have hnot' : ¬ ∀ x : E, dist x x₀ < 1 / ((n : ℝ) + 1) → hlDplus φ a x < θ := fun h ↦
      hnot (Metric.eventually_nhds_iff.mpr ⟨1 / ((n : ℝ) + 1), by positivity, h⟩)
    push Not at hnot'
    exact hnot'
  choose xs hxs_dist hxs_ge using hseq
  choose ys hys_mem hys_dist using fun n ↦ exists_mem_hlArgmin_dist_eq_hlDplus hφ hM0 hM ha (xs n)
  let R' : ℝ := √(4 * a * M) + 1
  have hys_ball (n : ℕ) : ys n ∈ closedBall x₀ R' := by
    rw [mem_closedBall]
    have h1 : dist (ys n) (xs n) ≤ √(4 * a * M) := by
      rw [dist_comm, hys_dist n]; exact hlDplus_le hφ hM0 hM ha (xs n)
    have h2 : dist (xs n) x₀ ≤ 1 :=
      (hxs_dist n).le.trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by positivity))
    exact (dist_triangle (ys n) (xs n) x₀).trans (add_le_add h1 h2)
  obtain ⟨y_star, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall x₀ R').tendsto_subseq hys_ball
  have hxs_tend : Tendsto xs atTop (𝓝 x₀) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hxs_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hxs_sub : Tendsto (xs ∘ ψ) atTop (𝓝 x₀) := hxs_tend.comp hψ_mono.tendsto_atTop
  obtain ⟨_, hhl_lip⟩ := exists_lipschitzWith_hl hφ hM0 hM ha
  have hLHS : Tendsto (fun k ↦ φ (ys (ψ k)) + dist (xs (ψ k)) (ys (ψ k)) ^ 2 / (2 * a)) atTop
      (𝓝 (φ y_star + dist x₀ y_star ^ 2 / (2 * a))) :=
    (hφ.tendsto y_star |>.comp hψ_lim).add
      (((hxs_sub.dist hψ_lim).pow 2).div_const _)
  have hRHS : Tendsto (fun k ↦ hl φ a (xs (ψ k))) atTop (𝓝 (hl φ a x₀)) :=
    hhl_lip.continuous.tendsto x₀ |>.comp hxs_sub
  have heq_seq : (fun k ↦ φ (ys (ψ k)) + dist (xs (ψ k)) (ys (ψ k)) ^ 2 / (2 * a)) =
      fun k ↦ hl φ a (xs (ψ k)) := funext fun k ↦ hys_mem (ψ k)
  have hy_star_mem : y_star ∈ hlArgmin φ a x₀ :=
    tendsto_nhds_unique (heq_seq ▸ hLHS) hRHS
  have hdist_lim : Tendsto (fun k ↦ dist (xs (ψ k)) (ys (ψ k))) atTop (𝓝 (dist x₀ y_star)) :=
    hxs_sub.dist hψ_lim
  have hθ_le : θ ≤ dist x₀ y_star :=
    ge_of_tendsto hdist_lim (.of_forall fun k ↦ (hxs_ge (ψ k)).trans (hys_dist (ψ k)).symm.le)
  have hle_D : dist x₀ y_star ≤ hlDplus φ a x₀ := dist_le_hlDplus hφ hM0 hM ha hy_star_mem
  linarith

private lemma hl_sub_le_time {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : E) :
    hl φ b x - hl φ a x ≤ -((b - a) / (2 * a * b)) * hlDplus φ a x ^ 2 := by
  obtain ⟨y, hy_mem, hy_dist⟩ := exists_mem_hlArgmin_dist_eq_hlDplus hφ hM0 hM ha x
  have hb : 0 < b := ha.trans hab
  have hle : hl φ b x ≤ φ y + dist x y ^ 2 / (2 * b) := hl_le hM hb x y
  have heq : φ y + dist x y ^ 2 / (2 * a) = hl φ a x := hy_mem
  have halg : dist x y ^ 2 / (2 * b) - dist x y ^ 2 / (2 * a) =
      -((b - a) / (2 * a * b)) * hlDplus φ a x ^ 2 := by
    rw [hy_dist]
    field_simp [ha.ne', hb.ne']
    ring
  linarith

private lemma abs_hl_sub_le_time {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : E) :
    |hl φ b x - hl φ a x| ≤ 2 * M * (b - a) / a := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hb : 0 < b := ha.trans hab'
  have hup : hl φ b x - hl φ a x ≤ 0 := by
    refine (hl_sub_le_time hφ hM0 hM ha hab' x).trans ?_
    have hnn : 0 ≤ (b - a) / (2 * a * b) * hlDplus φ a x ^ 2 := by
      have : 0 ≤ b - a := sub_nonneg.mpr hab
      positivity
    linarith
  obtain ⟨z, hz_mem, hz_dist⟩ := exists_mem_hlArgmin_dist_eq_hlDplus hφ hM0 hM hb x
  have hza : hl φ a x ≤ φ z + dist x z ^ 2 / (2 * a) := hl_le hM ha x z
  have hzb : φ z + dist x z ^ 2 / (2 * b) = hl φ b x := hz_mem
  have hlow1 : hl φ a x - hl φ b x ≤ (b - a) / (2 * a * b) * dist x z ^ 2 := by
    have halg : dist x z ^ 2 / (2 * a) - dist x z ^ 2 / (2 * b) =
        (b - a) / (2 * a * b) * dist x z ^ 2 := by
      field_simp [ha.ne', hb.ne']
    linarith
  have hz_sq : dist x z ^ 2 ≤ 4 * b * M := by
    have h1 : dist x z ≤ √(4 * b * M) := hz_dist.symm ▸ hlDplus_le hφ hM0 hM hb x
    have h2 : dist x z ^ 2 ≤ (√(4 * b * M)) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hlow2 : (b - a) / (2 * a * b) * dist x z ^ 2 ≤ 2 * M * (b - a) / a := by
    calc (b - a) / (2 * a * b) * dist x z ^ 2
        ≤ (b - a) / (2 * a * b) * (4 * b * M) :=
          mul_le_mul_of_nonneg_left hz_sq (by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)
      _ = 2 * M * (b - a) / a := by field_simp [ha.ne', hb.ne']; ring
  rw [abs_le]
  refine ⟨by linarith, hup.trans (by positivity)⟩

private lemma abs_hl_sub_le_of_le {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a₀ a b : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hb : a₀ ≤ b) (x : E) :
    |hl φ b x - hl φ a x| ≤ (2 * M / a₀) * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    refine (abs_hl_sub_le_time hφ hM0 hM (ha₀.trans_le ha) hab x).trans ?_
    calc 2 * M * (b - a) / a = (2 * M / a) * (b - a) := by ring
      _ ≤ (2 * M / a₀) * (b - a) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) ha₀ ha)
          (sub_nonneg.mpr hab)
  · rw [abs_sub_comm (hl φ b x), abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hba)]
    refine (abs_hl_sub_le_time hφ hM0 hM (ha₀.trans_le hb) hba x).trans ?_
    calc 2 * M * (a - b) / b = (2 * M / b) * (a - b) := by ring
      _ ≤ (2 * M / a₀) * (a - b) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) ha₀ hb)
          (sub_nonneg.mpr hba)

private lemma hl_spatial_diff_le {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) {a : ℝ} (ha : 0 < a) (y d : E) {s : ℝ} (hs : 0 < s) :
    hl φ a (y + s • d) - hl φ a y ≤
      s * (‖d‖ * hlDplus φ a y / a) + s ^ 2 * (‖d‖ ^ 2 / (2 * a)) := by
  obtain ⟨y_star, hy_mem, hy_dist⟩ := exists_mem_hlArgmin_dist_eq_hlDplus hφ hM0 hM ha y
  have hle : hl φ a (y + s • d) ≤ φ y_star + dist (y + s • d) y_star ^ 2 / (2 * a) :=
    hl_le hM ha (y + s • d) y_star
  have heq : φ y_star + dist y y_star ^ 2 / (2 * a) = hl φ a y := hy_mem
  have htri : dist (y + s • d) y_star ≤ s * ‖d‖ + dist y y_star := by
    calc dist (y + s • d) y_star ≤ dist (y + s • d) y + dist y y_star := dist_triangle _ _ _
      _ = s * ‖d‖ + dist y y_star := by
        simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
  have hsq : dist (y + s • d) y_star ^ 2 ≤
      dist y y_star ^ 2 + 2 * s * ‖d‖ * dist y y_star + s ^ 2 * ‖d‖ ^ 2 := by
    calc dist (y + s • d) y_star ^ 2 ≤ (s * ‖d‖ + dist y y_star) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg htri 2
      _ = dist y y_star ^ 2 + 2 * s * ‖d‖ * dist y y_star + s ^ 2 * ‖d‖ ^ 2 := by ring
  have hcalc : (dist (y + s • d) y_star ^ 2 - dist y y_star ^ 2) / (2 * a) ≤
      s * (‖d‖ * hlDplus φ a y / a) + s ^ 2 * (‖d‖ ^ 2 / (2 * a)) := by
    rw [hy_dist] at hsq
    have hnum : dist (y + s • d) y_star ^ 2 - dist y y_star ^ 2 ≤
        2 * s * ‖d‖ * hlDplus φ a y + s ^ 2 * ‖d‖ ^ 2 := by
      rw [hy_dist]
      linarith
    calc (dist (y + s • d) y_star ^ 2 - dist y y_star ^ 2) / (2 * a)
        ≤ (2 * s * ‖d‖ * hlDplus φ a y + s ^ 2 * ‖d‖ ^ 2) / (2 * a) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = s * (‖d‖ * hlDplus φ a y / a) + s ^ 2 * (‖d‖ ^ 2 / (2 * a)) := by
          field_simp [ha.ne']
  have hdiv_sub : (dist (y + s • d) y_star ^ 2 - dist y y_star ^ 2) / (2 * a) =
      dist (y + s • d) y_star ^ 2 / (2 * a) - dist y y_star ^ 2 / (2 * a) :=
    sub_div _ _ _
  linarith

end HopfLaxProperties

/-! ### Part 2: Mollified gradient bound and logarithmic Sobolev passage -/

section MollificationLSI

private lemma norm_fderiv_mollified_hl_eventually_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    {a : ℝ} (ha : 0 < a) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖fderiv ℝ (((ContDiffBump.shrinking (c := (0 : E)) zero_lt_one n).normed
        (Measure.addHaar : Measure E)) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] hl φ a) x‖ ≤
        (hlDplus φ a x + ε) / a := by
  have husc := upperSemicontinuous_hlDplus hφ hM0 hM ha x (hlDplus φ a x + ε) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp husc
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hinv_tend.eventually (gt_mem_nhds hδ_pos)] with n hn
  let ρ : ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one n
  let μH : Measure E := Measure.addHaar
  obtain ⟨_, hhl_lip⟩ := exists_lipschitzWith_hl hφ hM0 hM ha
  let w : E → ℝ := ρ.normed μH ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μH] hl φ a
  have hw_bound : ∀ d : E, ‖d‖ ≤ 1 → fderiv ℝ w x d ≤ (hlDplus φ a x + ε) / a := by
    intro d hd
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    refine HasCompactSupport.fderiv_convolution_left_apply_le (μ := μH)
      (u := hl φ a) ρ.hasCompactSupport_normed (ρ.contDiff_normed (n := 1))
      ρ.nonneg_normed ρ.integral_normed hhl_lip.continuous.locallyIntegrable ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < η * (2 * a))] with s hs z hz
    rw [ρ.support_normed_eq, mem_ball, dist_zero_right, ContDiffBump.rOut_shrinking] at hz
    have hzx_dist : dist (x - z) x < δ := by
      simpa [dist_eq_norm] using hz.trans hn
    have hD_le : hlDplus φ a (x - z) ≤ hlDplus φ a x + ε := (hδ hzx_dist).le
    have hsp := hl_spatial_diff_le hφ hM0 hM ha (x - z) d hs.1
    have hterm1 : ‖d‖ * hlDplus φ a (x - z) / a ≤ (hlDplus φ a x + ε) / a := by
      refine div_le_div_of_nonneg_right ?_ ha.le
      calc ‖d‖ * hlDplus φ a (x - z) ≤ 1 * (hlDplus φ a x + ε) :=
            mul_le_mul hd hD_le (hlDplus_nonneg hφ hM0 hM ha (x - z)) zero_le_one
        _ = hlDplus φ a x + ε := one_mul _
    have hterm2 : s * (‖d‖ ^ 2 / (2 * a)) ≤ η := by
      have hd2 : ‖d‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg d]
      calc s * (‖d‖ ^ 2 / (2 * a)) ≤ (η * (2 * a)) * (1 / (2 * a)) :=
            mul_le_mul hs.2.le (div_le_div_of_nonneg_right hd2 (by positivity))
              (by positivity) (by positivity)
        _ = η := by field_simp [ha.ne']
    nlinarith [hs.1]
  have hB_nonneg : 0 ≤ (hlDplus φ a x + ε) / a := by
    have := hlDplus_nonneg hφ hM0 hM ha x
    positivity
  refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ w x) hB_nonneg fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hup : fderiv ℝ w x u ≤ (hlDplus φ a x + ε) / a := hw_bound u hu_norm.le
  have hdn : -fderiv ℝ w x u ≤ (hlDplus φ a x + ε) / a := by
    simpa only [map_neg] using hw_bound (-u) (by simpa [norm_neg] using hu_norm.le)
  have habs : ‖fderiv ℝ w x u‖ ≤ (hlDplus φ a x + ε) / a := by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hup⟩
  have hscale : fderiv ℝ w x v = ‖v‖ • fderiv ℝ w x u := by
    dsimp only [u]
    rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  rw [hscale, norm_smul, Real.norm_of_nonneg (norm_nonneg v), mul_comm]
  exact mul_le_mul_of_nonneg_right habs (norm_nonneg v)

private lemma entropy_exp_mul_hl_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ≥0} (hLSI : μ.LogSobolevInequality C)
    {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    μ.entropy (fun x ↦ Real.exp (t * hl φ a x)) ≤
      (C : ℝ) * t ^ 2 / (2 * a ^ 2) *
        ∫ x, hlDplus φ a x ^ 2 * Real.exp (t * hl φ a x) ∂μ := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_hl hφ hM0 hM ha
  let μH : Measure E := Measure.addHaar
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ ContDiffBump.shrinking zero_lt_one n
  let w : ℕ → E → ℝ := fun n ↦ (ρ n).normed μH ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μH] hl φ a
  have hw_smooth (n : ℕ) : ContDiff ℝ ∞ (w n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      hL.continuous.locallyIntegrable
  have hw_lip (n : ℕ) : LipschitzWith L (w n) := hL.normed_convolution (ρ n)
  have hw_fderiv_le (n : ℕ) (x : E) : ‖fderiv ℝ (w n) x‖ ≤ (L : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (hw_lip n)
  have hw_abs_le (n : ℕ) (x : E) : |w n x| ≤ M := abs_le.mpr <|
    (ρ n).normed_convolution_mem_Icc (μ := μH) hL.continuous.locallyIntegrable
      (fun y ↦ abs_le.mp (abs_hl_le hM ha y)) x
  have hw_tend (x : E) : Tendsto (fun n ↦ w n x) atTop (𝓝 (hl φ a x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hL.continuous x
  let G : ℕ → E → ℝ := fun n x ↦ max (hlDplus φ a x / a) ‖fderiv ℝ (w n) x‖
  have hD_meas : Measurable (hlDplus φ a) := (upperSemicontinuous_hlDplus hφ hM0 hM ha).measurable
  have hG_meas (n : ℕ) : Measurable (G n) :=
    (hD_meas.div_const a).max ((hw_smooth n).continuous_fderiv (by simp)).norm.measurable
  let B_G : ℝ := max (√(4 * a * M) / a) (L : ℝ)
  have hB_G : 0 ≤ B_G := le_max_of_le_right L.coe_nonneg
  have hG_bdd (n : ℕ) (x : E) : ‖G n x‖ ≤ B_G := by
    have hnn : 0 ≤ G n x := le_max_of_le_right (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact max_le (le_trans (div_le_div_of_nonneg_right (hlDplus_le hφ hM0 hM ha x) ha.le)
      (le_max_left _ _)) ((hw_fderiv_le n x).trans (le_max_right _ _))
  have hG_tend (x : E) : Tendsto (fun n ↦ G n x) atTop (𝓝 (hlDplus φ a x / a)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := norm_fderiv_mollified_hl_eventually_le hφ hM0 hM ha x (ε := (ε / 2) * a)
      (mul_pos (half_pos hε) ha)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : ‖fderiv ℝ (w n) x‖ ≤ hlDplus φ a x / a + ε / 2 := by
      have h2 := hN n hn
      rwa [add_div, mul_div_cancel_right₀ _ ha.ne'] at h2
    have hlow : hlDplus φ a x / a ≤ G n x := le_max_left _ _
    have hup : G n x ≤ hlDplus φ a x / a + ε / 2 := max_le (by linarith) h1
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ Real.exp (t * w n x)) ≤
        (C : ℝ) * t ^ 2 / 2 * ∫ x, G n x ^ 2 * Real.exp (t * w n x) ∂μ := by
    let fn : E → ℝ := fun x ↦ Real.exp (t * w n x / 2)
    have hfn_smooth : ContDiff ℝ ∞ fn := by
      dsimp [fn]
      exact ((contDiff_const.mul (hw_smooth n)).div_const 2).exp
    have hfn_sq (x : E) : fn x ^ 2 = Real.exp (t * w n x) := by
      dsimp [fn]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hfn_deriv (x : E) :
        ‖fderiv ℝ fn x‖ ≤ (t / 2) * G n x * Real.exp (t * w n x / 2) := by
      have hwd : DifferentiableAt ℝ (w n) x := (hw_smooth n).differentiable (by simp) x
      have heq : fn = fun y ↦ Real.exp (((t / 2 : ℝ) • w n) y) := by
        ext y; simp only [fn, Pi.smul_apply, smul_eq_mul]; congr 1; ring
      rw [heq, fderiv_exp (hwd.const_smul _), fderiv_const_smul hwd, norm_smul, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
        show ((t / 2 : ℝ) • w n) x = t * w n x / 2 by
          simp only [Pi.smul_apply, smul_eq_mul]; ring]
      have h1 : ‖fderiv ℝ (w n) x‖ ≤ G n x := le_max_right _ _
      calc Real.exp (t * w n x / 2) * (t / 2 * ‖fderiv ℝ (w n) x‖)
          ≤ Real.exp (t * w n x / 2) * (t / 2 * G n x) := by gcongr
        _ = t / 2 * G n x * Real.exp (t * w n x / 2) := by ring
    have hfn_mem : MemLp (fun x ↦ ‖fderiv ℝ fn x‖) 2 μ := by
      refine MemLp.of_bound (hfn_smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable
        ((t / 2) * B_G * Real.exp (t * M / 2)) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (hfn_deriv x).trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (by positivity))
      · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
          rw [← Real.norm_eq_abs]; exact hG_bdd n x)) (by positivity)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_le.mp (hw_abs_le n x)).2 ht.le) zero_le_two
    have hfn2_int : Integrable (fun x ↦ fn x ^ 2) μ := by
      refine Integrable.of_bound ((hfn_smooth.continuous.pow 2).aestronglyMeasurable)
        (Real.exp (t * M)) (.of_forall fun x ↦ ?_)
      rw [hfn_sq, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hw_abs_le n x)).2 ht.le)
    have hfn2log_int : Integrable (fun x ↦ fn x ^ 2 * Real.log (fn x ^ 2)) μ := by
      have heq (x : E) : fn x ^ 2 * Real.log (fn x ^ 2) = t * w n x * Real.exp (t * w n x) := by
        rw [hfn_sq, Real.log_exp]; ring
      simp_rw [heq]
      refine Integrable.of_bound
        ((((hw_smooth n).continuous.const_mul t).mul
          (Real.continuous_exp.comp ((hw_smooth n).continuous.const_mul t))).aestronglyMeasurable)
        (t * M * Real.exp (t * M)) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_abs_le n x) ht.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hw_abs_le n x)).2 ht.le))
        (Real.exp_pos _).le (by positivity)
    have hlsi := hLSI.apply fn hfn_smooth hfn_mem hfn2_int hfn2log_int
    simp_rw [hfn_sq] at hlsi
    have hgrad_int : Integrable (fun x ↦ G n x ^ 2 * Real.exp (t * w n x)) μ := by
      refine Integrable.of_bound
        (Measurable.aestronglyMeasurable
          (((hG_meas n).pow_const 2).mul
            (Real.continuous_exp.comp ((hw_smooth n).continuous.const_mul t)).measurable))
        (B_G ^ 2 * Real.exp (t * M)) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hG_sq : G n x ^ 2 ≤ B_G ^ 2 := by
        have h := hG_bdd n x
        rw [Real.norm_of_nonneg (le_max_of_le_right (norm_nonneg _))] at h
        exact pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) h 2
      exact mul_le_mul hG_sq
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hw_abs_le n x)).2 ht.le))
        (Real.exp_pos _).le (sq_nonneg _)
    have hgrad_le : ∫ x, ‖fderiv ℝ fn x‖ ^ 2 ∂μ ≤
        t ^ 2 / 4 * ∫ x, G n x ^ 2 * Real.exp (t * w n x) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono hfn_mem.integrable_sq (hgrad_int.const_mul (t ^ 2 / 4)) fun x ↦ ?_
      calc ‖fderiv ℝ fn x‖ ^ 2
          ≤ ((t / 2) * G n x * Real.exp (t * w n x / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hfn_deriv x) 2
        _ = t ^ 2 / 4 * (G n x ^ 2 * (Real.exp (t * w n x / 2) * Real.exp (t * w n x / 2))) := by
            ring
        _ = t ^ 2 / 4 * (G n x ^ 2 * Real.exp (t * w n x)) := by
            rw [← Real.exp_add, add_halves]
    calc μ.entropy (fun x ↦ Real.exp (t * w n x))
        ≤ 2 * (C : ℝ) * ∫ x, ‖fderiv ℝ fn x‖ ^ 2 ∂μ := hlsi
      _ ≤ 2 * (C : ℝ) * (t ^ 2 / 4 * ∫ x, G n x ^ 2 * Real.exp (t * w n x) ∂μ) := by
          gcongr
      _ = (C : ℝ) * t ^ 2 / 2 * ∫ x, G n x ^ 2 * Real.exp (t * w n x) ∂μ := by ring
  have hlim_Z : Tendsto (fun n ↦ ∫ x, Real.exp (t * w n x) ∂μ) atTop
      (𝓝 (∫ x, Real.exp (t * hl φ a x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (t * M))
      (fun n ↦ Continuous.aestronglyMeasurable
        (Real.continuous_exp.comp ((hw_smooth n).continuous.const_mul t)))
      (integrable_const _) (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hw_abs_le n x)).2 ht.le))
      (.of_forall fun x ↦ (Real.continuous_exp.tendsto _).comp ((hw_tend x).const_mul t))
  have hlim_log : Tendsto (fun n ↦ ∫ x, Real.exp (t * w n x) * Real.log (Real.exp (t * w n x)) ∂μ)
      atTop (𝓝 (∫ x, Real.exp (t * hl φ a x) * Real.log (Real.exp (t * hl φ a x)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (t * M) * (t * M))
      (fun n ↦ ?_) (integrable_const _) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · exact ((Real.continuous_exp.comp ((hw_smooth n).continuous.const_mul t)).mul
        ((hw_smooth n).continuous.const_mul t)).aestronglyMeasurable.congr
        (.of_forall fun x ↦ by simp [Real.log_exp])
    · rw [Real.log_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_pos ht]
      exact mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hw_abs_le n x)).2 ht.le))
        (mul_le_mul_of_nonneg_left (hw_abs_le n x) ht.le) (by positivity) (Real.exp_pos _).le
    · simp_rw [Real.log_exp]
      exact ((Real.continuous_exp.tendsto _).comp ((hw_tend x).const_mul t)).mul
        ((hw_tend x).const_mul t)
  have hlim_ent : Tendsto (fun n ↦ μ.entropy (fun x ↦ Real.exp (t * w n x))) atTop
      (𝓝 (μ.entropy (fun x ↦ Real.exp (t * hl φ a x)))) := by
    simp_rw [Measure.entropy_def]
    exact hlim_log.sub (continuous_mul_log.continuousAt.tendsto.comp hlim_Z)
  have hlim_rhs : Tendsto
      (fun n ↦ (C : ℝ) * t ^ 2 / 2 * ∫ x, G n x ^ 2 * Real.exp (t * w n x) ∂μ) atTop
      (𝓝 ((C : ℝ) * t ^ 2 / 2 * ∫ x, (hlDplus φ a x / a) ^ 2 * Real.exp (t * hl φ a x) ∂μ)) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
      (fun _ ↦ B_G ^ 2 * Real.exp (t * M)) (fun n ↦ ?_) (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_))
    · exact Measurable.aestronglyMeasurable
        (((hG_meas n).pow_const 2).mul
          (Real.continuous_exp.comp ((hw_smooth n).continuous.const_mul t)).measurable)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hG_sq : G n x ^ 2 ≤ B_G ^ 2 := by
        have h := hG_bdd n x
        rw [Real.norm_of_nonneg (le_max_of_le_right (norm_nonneg _))] at h
        exact pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) h 2
      exact mul_le_mul hG_sq
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hw_abs_le n x)).2 ht.le))
        (Real.exp_pos _).le (sq_nonneg _)
    · exact ((hG_tend x).pow 2).mul
        ((Real.continuous_exp.tendsto _).comp ((hw_tend x).const_mul t))
  have hfin := le_of_tendsto_of_tendsto' hlim_ent hlim_rhs hstep
  have hint_eq : (C : ℝ) * t ^ 2 / 2 * ∫ x, (hlDplus φ a x / a) ^ 2 * Real.exp (t * hl φ a x) ∂μ =
      (C : ℝ) * t ^ 2 / (2 * a ^ 2) * ∫ x, hlDplus φ a x ^ 2 * Real.exp (t * hl φ a x) ∂μ := by
    have hfun : (fun x ↦ (hlDplus φ a x / a) ^ 2 * Real.exp (t * hl φ a x)) =
        fun x ↦ a ^ (-2 : ℤ) * (hlDplus φ a x ^ 2 * Real.exp (t * hl φ a x)) := by
      ext x; rw [zpow_neg, zpow_two, div_pow]; ring
    rw [hfun, integral_const_mul, ← mul_assoc, zpow_neg, zpow_two]
    congr 1; field_simp [ha.ne']
  linarith [hint_eq]

end MollificationLSI

/-! ### Part 3: The Hamilton–Jacobi entropy-dissipation estimate and Otto–Villani theorem -/

section OttoVillaniCore

private lemma log_integral_exp_hl_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ≥0} (hLSI : μ.LogSobolevInequality C)
    (hC : 0 < (C : ℝ)) {φ : E → ℝ} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |φ y| ≤ M) :
    Real.log (∫ x, Real.exp (hl φ C x) ∂μ) ≤ ∫ x, φ x ∂μ := by
  let Z : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (t * hl φ ((C : ℝ) * t) x) ∂μ
  let Λ : ℝ → ℝ := fun t ↦ t⁻¹ * Real.log (Z t)
  have hhl_cont (t : ℝ) (ht : 0 < t) : Continuous (hl φ ((C : ℝ) * t)) :=
    (exists_lipschitzWith_hl hφ hM0 hM (mul_pos hC ht)).choose_spec.continuous
  have hZ_int {t : ℝ} (ht : 0 < t) :
      Integrable (fun x ↦ Real.exp (t * hl φ ((C : ℝ) * t) x)) μ :=
    Integrable.of_bound
      (Real.continuous_exp.comp ((hhl_cont t ht).const_mul t)).aestronglyMeasurable
      (Real.exp (t * M)) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (abs_le.mp (abs_hl_le hM (mul_pos hC ht) x)).2 ht.le))
  have hZ_pos {t : ℝ} (ht : 0 < t) : 0 < Z t := integral_exp_pos (hZ_int ht)
  have hΛ_cont : ContinuousOn Λ (Ioi 0) := by
    intro t₀ ht₀
    have ht₀' : 0 < t₀ := mem_Ioi.mp ht₀
    have hZ_cont : ContinuousAt Z t₀ := by
      refine continuousAt_of_dominated (bound := fun _ ↦ Real.exp ((t₀ + 1) * M))
        (F := fun t x ↦ Real.exp (t * hl φ ((C : ℝ) * t) x)) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhds (half_lt_self ht₀') (lt_add_one t₀)] with t ht
        exact (Real.continuous_exp.comp
          ((hhl_cont t ((half_pos ht₀').trans ht.1)).const_mul t)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhds (half_lt_self ht₀') (lt_add_one t₀)] with t ht
        refine .of_forall fun x ↦ ?_
        have htpos : 0 < t := (half_pos ht₀').trans ht.1
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by
          calc t * hl φ ((C : ℝ) * t) x ≤ t * M :=
                mul_le_mul_of_nonneg_left (abs_le.mp (abs_hl_le hM (mul_pos hC htpos) x)).2 htpos.le
            _ ≤ (t₀ + 1) * M := mul_le_mul_of_nonneg_right ht.2.le hM0)
      · refine .of_forall fun x ↦ (Real.continuous_exp.continuousAt).comp ?_
        refine continuousAt_id.mul (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
        let K_t : ℝ := (2 * M / ((C : ℝ) * (t₀ / 2))) * (C : ℝ) + 1
        have hK_t : 0 < K_t := by positivity
        refine ⟨min (t₀ / 2) (ε / K_t), lt_min (half_pos ht₀') (div_pos hε hK_t), fun {t} ht ↦ ?_⟩
        rw [Real.dist_eq] at ht ⊢
        have ht_ge : t₀ / 2 ≤ t := by linarith [(abs_lt.mp (ht.trans_le (min_le_left _ _))).1]
        have hlip := abs_hl_sub_le_of_le hφ hM0 hM (mul_pos hC (half_pos ht₀'))
          (mul_le_mul_of_nonneg_left (half_lt_self ht₀').le hC.le)
          (mul_le_mul_of_nonneg_left ht_ge hC.le) x
        have hlt_eps : (2 * M / ((C : ℝ) * (t₀ / 2))) * ((C : ℝ) * |t - t₀|) < ε := by
          have h1 : |t - t₀| < ε / K_t := ht.trans_le (min_le_right _ _)
          calc (2 * M / ((C : ℝ) * (t₀ / 2))) * ((C : ℝ) * |t - t₀|)
              = ((2 * M / ((C : ℝ) * (t₀ / 2))) * (C : ℝ)) * |t - t₀| := by ring
            _ ≤ K_t * |t - t₀| :=
                mul_le_mul_of_nonneg_right (by dsimp [K_t]; linarith) (abs_nonneg _)
            _ < K_t * (ε / K_t) := mul_lt_mul_of_pos_left h1 hK_t
            _ = ε := mul_div_cancel₀ _ hK_t.ne'
        calc |hl φ ((C : ℝ) * t) x - hl φ ((C : ℝ) * t₀) x|
            ≤ (2 * M / ((C : ℝ) * (t₀ / 2))) * |(C : ℝ) * t - (C : ℝ) * t₀| := hlip
          _ = (2 * M / ((C : ℝ) * (t₀ / 2))) * ((C : ℝ) * |t - t₀|) := by
              rw [← mul_sub, abs_mul, abs_of_pos hC]
          _ < ε := hlt_eps
    exact ((continuousAt_inv₀ ht₀'.ne').mul (hZ_cont.log (hZ_pos ht₀').ne')).continuousWithinAt
  have hdini_pos : ∀ t : ℝ, 0 < t → ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, Λ (t + h) - Λ t ≤ ε * h := by
    intro t ht ε hε
    let g : E → ℝ := hl φ ((C : ℝ) * t)
    let q : E → ℝ := fun x ↦ hlDplus φ ((C : ℝ) * t) x ^ 2
    let Zt : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (s * g x) ∂μ
    have hg_cont : Continuous g := hhl_cont t ht
    have hg_bdd (x : E) : |g x| ≤ M := abs_hl_le hM (mul_pos hC ht) x
    have hq_meas : Measurable q :=
      ((upperSemicontinuous_hlDplus hφ hM0 hM (mul_pos hC ht)).measurable).pow_const 2
    have hq_nonneg (x : E) : 0 ≤ q x := sq_nonneg _
    have hq_bdd (x : E) : q x ≤ 4 * (C : ℝ) * t * M := by
      have h1 := hlDplus_le hφ hM0 hM (mul_pos hC ht) x
      have h2 := pow_le_pow_left₀ (hlDplus_nonneg hφ hM0 hM (mul_pos hC ht) x) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith
    have hZt_int (s : ℝ) : Integrable (fun x ↦ Real.exp (s * g x)) μ :=
      integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hg_cont.measurable.aemeasurable
        (.of_forall fun x ↦ abs_le.mp (hg_bdd x))
    have hZt_pos (s : ℝ) : 0 < Zt s := integral_exp_pos (hZt_int s)
    have hZt_t : Zt t = Z t := rfl
    have hmem_exp (s : ℝ) : s ∈ interior (integrableExpSet g μ) := by
      simp [integrableExpSet, hZt_int]
    have hlogZt_deriv : HasDerivAt (fun s ↦ Real.log (Zt s))
        ((∫ x, g x * Real.exp (t * g x) ∂μ) / Zt t) t :=
      (hasDerivAt_mgf (hmem_exp t)).log (hZt_pos t).ne'
    let L2 : ℝ := μ.entropy (fun x ↦ Real.exp (t * g x)) / (t ^ 2 * Z t)
    have hΛg_deriv : HasDerivAt (fun s ↦ s⁻¹ * Real.log (Zt s)) L2 t := by
      have hprod := (hasDerivAt_inv ht.ne').mul hlogZt_deriv
      refine hprod.congr_deriv ?_
      have heq_ent : t * ∫ x, g x * Real.exp (t * g x) ∂μ - Z t * Real.log (Z t) =
          μ.entropy (fun x ↦ Real.exp (t * g x)) := by
        rw [Measure.entropy_def, ← hZt_t, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.log_exp]; ring
      have hZt_ne : Z t ≠ 0 := (hZ_pos ht).ne'
      dsimp only [L2]
      rw [← heq_ent, hZt_t]
      field_simp [ht.ne', hZt_ne]
      ring
    let B : ℝ → ℝ := fun h ↦ ((t + h)⁻¹ * Real.log (Zt (t + h)) - t⁻¹ * Real.log (Zt t)) / h
    have ht_add_nhds : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝 t) := by
      have h1 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add tendsto_id
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 L2) := by
      have ht_add : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_add_nhds
          (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by
            simp only [mem_compl_iff, mem_singleton_iff]; linarith)
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hΛg_deriv).comp ht_add
      exact hsl.congr fun h ↦ by simp [B, slope_def_field]
    let I1 : ℝ → ℝ := fun h ↦ ∫ x, q x * Real.exp ((t + h) * g x) ∂μ
    let I2 : ℝ → ℝ := fun h ↦ ∫ x, q x ^ 2 * Real.exp ((t + h) * g x) ∂μ
    have hZt_cont_add : Tendsto (fun h ↦ Zt (t + h)) (𝓝[>] 0) (𝓝 (Z t)) := by
      have hcont : ContinuousAt Zt t := (hasDerivAt_mgf (hmem_exp t)).continuousAt
      exact hcont.tendsto.comp ht_add_nhds
    have hI1_int (h : ℝ) : Integrable (fun x ↦ q x * Real.exp ((t + h) * g x)) μ :=
      Integrable.of_bound
        (Measurable.aestronglyMeasurable
          (hq_meas.mul (Real.continuous_exp.comp (hg_cont.const_mul (t + h))).measurable))
        (4 * (C : ℝ) * t * M * Real.exp (|t + h| * M)) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nonneg x),
            abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul (hq_bdd x) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          calc (t + h) * g x ≤ |t + h| * |g x| := by rw [← abs_mul]; exact le_abs_self _
            _ ≤ |t + h| * M := mul_le_mul_of_nonneg_left (hg_bdd x) (abs_nonneg _))
    have hI2_int (h : ℝ) : Integrable (fun x ↦ q x ^ 2 * Real.exp ((t + h) * g x)) μ :=
      Integrable.of_bound
        (Measurable.aestronglyMeasurable
          ((hq_meas.pow_const 2).mul
            (Real.continuous_exp.comp (hg_cont.const_mul (t + h))).measurable))
        ((4 * (C : ℝ) * t * M) ^ 2 * Real.exp (|t + h| * M)) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul (pow_le_pow_left₀ (hq_nonneg x) (hq_bdd x) 2)
            (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (sq_nonneg _)
          calc (t + h) * g x ≤ |t + h| * |g x| := by rw [← abs_mul]; exact le_abs_self _
            _ ≤ |t + h| * M := mul_le_mul_of_nonneg_left (hg_bdd x) (abs_nonneg _))
    have hI1_tend : Tendsto I1 (𝓝[>] 0) (𝓝 (∫ x, q x * Real.exp (t * g x) ∂μ)) := by
      have hcont : ContinuousAt I1 0 := by
        refine continuousAt_of_dominated
          (bound := fun _ ↦ 4 * (C : ℝ) * t * M * Real.exp ((t + 1) * M))
          (F := fun h x ↦ q x * Real.exp ((t + h) * g x)) ?_ ?_ (integrable_const _) ?_
        · exact .of_forall fun h ↦ (hI1_int h).aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhds (by linarith : -(t / 2) < 0) zero_lt_one] with h hh
          refine .of_forall fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nonneg x),
            abs_of_pos (Real.exp_pos _)]
          have hth : 0 < t + h := by linarith [hh.1]
          refine mul_le_mul (hq_bdd x) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          calc (t + h) * g x ≤ (t + h) * M :=
                mul_le_mul_of_nonneg_left (abs_le.mp (hg_bdd x)).2 hth.le
            _ ≤ (t + 1) * M := mul_le_mul_of_nonneg_right (by linarith [hh.2]) hM0
        · refine .of_forall fun x ↦ continuousAt_const.mul
            ((Real.continuous_exp.continuousAt).comp
              ((continuousAt_const.add continuousAt_id).mul continuousAt_const))
      simpa [I1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    let Q2 : ℝ := (4 * (C : ℝ) * t * M) ^ 2 * Real.exp ((t + 1) * M)
    have hQ2 : 0 ≤ Q2 := by positivity
    have hI2_bdd : ∀ h ∈ Ioo (0 : ℝ) 1, 0 ≤ I2 h ∧ I2 h ≤ Q2 := by
      intro h hh
      have hth : 0 < t + h := by linarith [hh.1]
      refine ⟨integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le, ?_⟩
      calc I2 h ≤ ∫ _, Q2 ∂μ := integral_mono (hI2_int h) (integrable_const _) fun x ↦ by
            refine mul_le_mul (pow_le_pow_left₀ (hq_nonneg x) (hq_bdd x) 2)
              (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (sq_nonneg _)
            calc (t + h) * g x ≤ (t + h) * M :=
                  mul_le_mul_of_nonneg_left (abs_le.mp (hg_bdd x)).2 hth.le
              _ ≤ (t + 1) * M := mul_le_mul_of_nonneg_right (by linarith [hh.2]) hM0
        _ = Q2 := by simp
    have hhI2_tend : Tendsto (fun h ↦ h * I2 h) (𝓝[>] 0) (𝓝 0) := by
      have hQ2_tend : Tendsto (fun h : ℝ ↦ h * Q2) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun h : ℝ ↦ h * Q2) (𝓝 0) (𝓝 (0 * Q2)) :=
          (continuous_id.mul continuous_const).tendsto 0
        simpa using h1.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦
          mul_nonneg hh.1.le (hI2_bdd h hh).1)
        (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦
          mul_le_mul_of_nonneg_left (hI2_bdd h hh).2 hh.1.le) hQ2_tend
    let R_bound : ℝ → ℝ := fun h ↦
      B h - I1 h / (2 * (C : ℝ) * t * (t + h) * Zt (t + h)) +
        h * I2 h / (8 * (C : ℝ) ^ 2 * t ^ 2 * (t + h) * Zt (t + h))
    have hstep : ∀ h ∈ Ioo (0 : ℝ) 1, (Λ (t + h) - Λ t) / h ≤ R_bound h := by
      intro h hh
      have hh0 : 0 < h := hh.1
      have hth : 0 < t + h := by linarith
      have hZth_pos : 0 < Z (t + h) := hZ_pos hth
      have hZtth_pos : 0 < Zt (t + h) := hZt_pos (t + h)
      have hpt (x : E) : Real.exp ((t + h) * hl φ ((C : ℝ) * (t + h)) x) ≤
          Real.exp ((t + h) * g x) -
            (h / (2 * (C : ℝ) * t)) * (q x * Real.exp ((t + h) * g x)) +
            (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * (q x ^ 2 * Real.exp ((t + h) * g x)) := by
        have htime := hl_sub_le_time hφ hM0 hM (mul_pos hC ht)
          (mul_lt_mul_of_pos_left (lt_add_of_pos_right t hh0) hC) x
        have halg : (C : ℝ) * (t + h) - (C : ℝ) * t = (C : ℝ) * h := by ring
        have hlin : (t + h) * hl φ ((C : ℝ) * (t + h)) x ≤
            (t + h) * g x - (h / (2 * (C : ℝ) * t)) * q x := by
          have h1 := mul_le_mul_of_nonneg_left htime hth.le
          have h2 : (t + h) * (-(((C : ℝ) * (t + h) - (C : ℝ) * t) /
              (2 * ((C : ℝ) * t) * ((C : ℝ) * (t + h)))) * q x) =
              -(h / (2 * (C : ℝ) * t)) * q x := by
            field_simp [hC.ne', ht.ne', hth.ne']
            ring
          dsimp only [g, q] at *
          linarith
        have hexp_mul := Real.exp_le_exp.mpr hlin
        rw [sub_eq_add_neg, Real.exp_add] at hexp_mul
        have hr_nn : 0 ≤ (h / (2 * (C : ℝ) * t)) * q x := by positivity
        have hexp_r := exp_neg_le_one_sub_add_sq_half hr_nn
        have hsq_eq : ((h / (2 * (C : ℝ) * t)) * q x) ^ 2 / 2 =
            (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * q x ^ 2 := by ring
        rw [hsq_eq] at hexp_r
        calc Real.exp ((t + h) * hl φ ((C : ℝ) * (t + h)) x)
            ≤ Real.exp ((t + h) * g x) * Real.exp (-((h / (2 * (C : ℝ) * t)) * q x)) := hexp_mul
          _ ≤ Real.exp ((t + h) * g x) * (1 - (h / (2 * (C : ℝ) * t)) * q x +
                (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * q x ^ 2) :=
              mul_le_mul_of_nonneg_left hexp_r (Real.exp_pos _).le
          _ = Real.exp ((t + h) * g x) -
                (h / (2 * (C : ℝ) * t)) * (q x * Real.exp ((t + h) * g x)) +
                (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * (q x ^ 2 * Real.exp ((t + h) * g x)) := by
              ring
      have hZ_ineq : Z (t + h) ≤
          Zt (t + h) - (h / (2 * (C : ℝ) * t)) * I1 h +
            (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * I2 h := by
        have hint_sub : Integrable (fun x ↦ Real.exp ((t + h) * g x) -
            (h / (2 * (C : ℝ) * t)) * (q x * Real.exp ((t + h) * g x))) μ :=
          (hZt_int (t + h)).sub ((hI1_int h).const_mul _)
        have hint_rhs : Integrable (fun x ↦ Real.exp ((t + h) * g x) -
            (h / (2 * (C : ℝ) * t)) * (q x * Real.exp ((t + h) * g x)) +
            (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * (q x ^ 2 * Real.exp ((t + h) * g x))) μ :=
          hint_sub.add ((hI2_int h).const_mul _)
        calc Z (t + h)
            ≤ ∫ x, (Real.exp ((t + h) * g x) -
                (h / (2 * (C : ℝ) * t)) * (q x * Real.exp ((t + h) * g x)) +
                (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * (q x ^ 2 * Real.exp ((t + h) * g x))) ∂μ :=
              integral_mono (hZ_int hth) hint_rhs hpt
          _ = Zt (t + h) - (h / (2 * (C : ℝ) * t)) * I1 h +
                (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * I2 h := by
              rw [integral_add hint_sub ((hI2_int h).const_mul _),
                integral_sub (hZt_int (t + h)) ((hI1_int h).const_mul _),
                integral_const_mul, integral_const_mul]
      have hlog_ineq : Real.log (Z (t + h)) - Real.log (Zt (t + h)) ≤
          (-(h / (2 * (C : ℝ) * t)) * I1 h + (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * I2 h) /
            Zt (t + h) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hZth_pos hZtth_pos)
        rw [Real.log_div hZth_pos.ne' hZtth_pos.ne'] at h1
        have h2 : Z (t + h) / Zt (t + h) - 1 ≤
            (-(h / (2 * (C : ℝ) * t)) * I1 h + (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * I2 h) /
              Zt (t + h) := by
          rw [div_sub_one hZtth_pos.ne']
          refine div_le_div_of_nonneg_right ?_ hZtth_pos.le
          linarith
        exact h1.trans h2
      have hΛ_ineq : Λ (t + h) - Λ t ≤
          ((t + h)⁻¹ * Real.log (Zt (t + h)) - t⁻¹ * Real.log (Zt t)) +
            (t + h)⁻¹ * ((-(h / (2 * (C : ℝ) * t)) * I1 h +
              (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * I2 h) / Zt (t + h)) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_ineq (inv_nonneg.mpr hth.le)
        have hΛ_eq : Λ (t + h) = (t + h)⁻¹ * Real.log (Z (t + h)) := rfl
        have hΛt_eq : Λ t = t⁻¹ * Real.log (Zt t) := rfl
        rw [hΛ_eq, hΛt_eq]
        linarith
      calc (Λ (t + h) - Λ t) / h
          ≤ (((t + h)⁻¹ * Real.log (Zt (t + h)) - t⁻¹ * Real.log (Zt t)) +
              (t + h)⁻¹ * ((-(h / (2 * (C : ℝ) * t)) * I1 h +
                (h ^ 2 / (8 * (C : ℝ) ^ 2 * t ^ 2)) * I2 h) / Zt (t + h))) / h :=
            div_le_div_of_nonneg_right hΛ_ineq hh0.le
        _ = R_bound h := by
            dsimp only [R_bound, B]
            field_simp [hh0.ne', hC.ne', ht.ne', hth.ne', hZtth_pos.ne']
            ring
    let L_lim : ℝ := L2 - (∫ x, q x * Real.exp (t * g x) ∂μ) /
        (2 * (C : ℝ) * t ^ 2 * Z t) + 0
    have hR_tend : Tendsto R_bound (𝓝[>] 0) (𝓝 L_lim) := by
      have hden1 : Tendsto (fun h : ℝ ↦ 2 * (C : ℝ) * t * (t + h) * Zt (t + h))
          (𝓝[>] 0) (𝓝 (2 * (C : ℝ) * t ^ 2 * Z t)) := by
        rw [show 2 * (C : ℝ) * t ^ 2 * Z t = 2 * (C : ℝ) * t * t * Z t by ring]
        exact (tendsto_const_nhds.mul ht_add_nhds).mul hZt_cont_add
      have hden1_ne : 2 * (C : ℝ) * t ^ 2 * Z t ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hC.ne') (sq_pos_of_pos ht).ne')
          (hZ_pos ht).ne'
      have hterm2 : Tendsto (fun h ↦ I1 h / (2 * (C : ℝ) * t * (t + h) * Zt (t + h)))
          (𝓝[>] 0) (𝓝 ((∫ x, q x * Real.exp (t * g x) ∂μ) / (2 * (C : ℝ) * t ^ 2 * Z t))) :=
        hI1_tend.div hden1 hden1_ne
      have hden2 : Tendsto (fun h : ℝ ↦ 8 * (C : ℝ) ^ 2 * t ^ 2 * (t + h) * Zt (t + h))
          (𝓝[>] 0) (𝓝 (8 * (C : ℝ) ^ 2 * t ^ 3 * Z t)) := by
        rw [show 8 * (C : ℝ) ^ 2 * t ^ 3 * Z t = 8 * (C : ℝ) ^ 2 * t ^ 2 * t * Z t by ring]
        exact (tendsto_const_nhds.mul ht_add_nhds).mul hZt_cont_add
      have hden2_ne : 8 * (C : ℝ) ^ 2 * t ^ 3 * Z t ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sq_pos_of_pos hC).ne')
          (pow_pos ht 3).ne') (hZ_pos ht).ne'
      have hterm3 : Tendsto (fun h ↦ h * I2 h / (8 * (C : ℝ) ^ 2 * t ^ 2 * (t + h) * Zt (t + h)))
          (𝓝[>] 0) (𝓝 0) := by
        have h := hhI2_tend.div hden2 hden2_ne
        rw [zero_div] at h
        exact h
      exact (hB_tend.sub hterm2).add hterm3
    have hL_le : L_lim ≤ 0 := by
      have hent := entropy_exp_mul_hl_le hLSI hφ hM0 hM (mul_pos hC ht) ht
      have hcoef : (C : ℝ) * t ^ 2 / (2 * ((C : ℝ) * t) ^ 2) = 1 / (2 * (C : ℝ)) := by
        field_simp [hC.ne', ht.ne']
      rw [hcoef] at hent
      have hden_pos : 0 < t ^ 2 * Z t := mul_pos (sq_pos_of_pos ht) (hZ_pos ht)
      have hden2_pos : 0 < 2 * (C : ℝ) * t ^ 2 * Z t :=
        mul_pos (mul_pos (mul_pos two_pos hC) (sq_pos_of_pos ht)) (hZ_pos ht)
      have hL2_le : L2 ≤ (∫ x, q x * Real.exp (t * g x) ∂μ) / (2 * (C : ℝ) * t ^ 2 * Z t) := by
        dsimp only [L2]
        rw [div_le_div_iff₀ hden_pos hden2_pos]
        have hent' : μ.entropy (fun x ↦ Real.exp (t * g x)) * (2 * (C : ℝ)) ≤
            ∫ x, q x * Real.exp (t * g x) ∂μ := by
          have hmul := mul_le_mul_of_nonneg_right hent (mul_pos two_pos hC).le
          have hsimp : 1 / (2 * (C : ℝ)) *
              (∫ x, hlDplus φ ((C : ℝ) * t) x ^ 2 * Real.exp (t * hl φ ((C : ℝ) * t) x) ∂μ) *
              (2 * (C : ℝ)) =
              ∫ x, q x * Real.exp (t * g x) ∂μ := by
            dsimp only [g, q]; field_simp [hC.ne']
          linarith
        nlinarith [hden_pos]
      dsimp only [L_lim]
      linarith
    have hlt_eps : ∀ᶠ h in 𝓝[>] 0, R_bound h < ε :=
      hR_tend.eventually (gt_mem_nhds (lt_of_le_of_lt hL_le hε))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlt_eps] with h hh hR
    have hdiv_lt : (Λ (t + h) - Λ t) / h < ε := (hstep h hh).trans_lt hR
    exact (div_lt_iff₀ hh.1).mp hdiv_lt |>.le
  have hΛ_mono : ∀ δ ∈ Ioo (0 : ℝ) 1, Λ 1 ≤ Λ δ := by
    intro δ hδ
    refine le_of_continuousOn_of_eventually_sub_le hδ.2.le
      (hΛ_cont.mono fun t ht ↦ hδ.1.trans_le ht.1) fun t ht ε hε ↦ ?_
    exact hdini_pos t (hδ.1.trans_le ht.1) ε hε
  let Z₀ : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (s * φ x) ∂μ
  have hZ₀_int (s : ℝ) : Integrable (fun x ↦ Real.exp (s * φ x)) μ :=
    integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hφ.measurable.aemeasurable
      (.of_forall fun x ↦ abs_le.mp (hM x))
  have hZ₀_pos (s : ℝ) : 0 < Z₀ s := integral_exp_pos (hZ₀_int s)
  have hZ₀_0 : Z₀ 0 = 1 := by simp [Z₀]
  have hmem₀ : (0 : ℝ) ∈ interior (integrableExpSet φ μ) := by
    simp [integrableExpSet, hZ₀_int]
  have hlogZ₀_deriv : HasDerivAt (fun s ↦ Real.log (Z₀ s)) (∫ x, φ x ∂μ) 0 :=
    ((hasDerivAt_mgf hmem₀).log (hZ₀_pos 0).ne').congr_deriv (by simp)
  have hZ₀_tend : Tendsto (fun δ : ℝ ↦ δ⁻¹ * Real.log (Z₀ δ)) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂μ)) := by
    have hmono : Tendsto (slope (fun s ↦ Real.log (Z₀ s)) 0) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂μ)) :=
      (hasDerivAt_iff_tendsto_slope.mp hlogZ₀_deriv).mono_left
        (nhdsWithin_mono 0 fun u (hu : 0 < u) ↦ ne_of_gt hu)
    exact hmono.congr fun u ↦ by simp [slope_def_field, hZ₀_0, div_eq_inv_mul]
  have hΛ_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Λ 1 ≤ δ⁻¹ * Real.log (Z₀ δ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hZ_le : Z δ ≤ Z₀ δ := integral_mono (hZ_int hδ.1) (hZ₀_int δ) fun x ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl_le_self hM (mul_pos hC hδ.1) x) hδ.1.le)
    have hlog_le : Real.log (Z δ) ≤ Real.log (Z₀ δ) := Real.log_le_log (hZ_pos hδ.1) hZ_le
    exact (hΛ_mono δ hδ).trans (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hδ.1.le))
  have hfin : Λ 1 ≤ ∫ x, φ x ∂μ := ge_of_tendsto hZ₀_tend hΛ_ev
  simpa [Λ, Z] using hfin

end OttoVillaniCore

/-! ### Part 4: The Otto–Villani theorem (`LSI(C) → T₂(C)`) and Lipschitz-tilt `W₂` bound -/

section OttoVillaniMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **The Otto–Villani theorem (`LSI(C) ⟹ T₂(C)`).** On any finite-dimensional real Borel normed
space `E`, every probability measure `μ` satisfying a logarithmic Sobolev inequality
`LogSobolevInequality μ C` (`C : ℝ≥0`) satisfies Talagrand's quadratic transportation–entropy
inequality `InformationTheory.HasQuadraticTransportEntropy μ C`. -/
theorem LogSobolevInequality.hasQuadraticTransportEntropy
    {C : ℝ≥0} (hLSI : μ.LogSobolevInequality C) :
    InformationTheory.HasQuadraticTransportEntropy μ C := by
  rw [InformationTheory.hasQuadraticTransportEntropy_iff]
  intro ν hν hkl
  have := hν
  rcases eq_zero_or_pos C with rfl | hC
  · have hT1 : InformationTheory.HasTransportEntropy μ 0 := hLSI.hasTransportEntropy
    have hw1_sq : TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ 0 := by
      simpa using hT1.wassersteinEDist_sq_le ν hkl
    have hw1 : TauCeti.wassersteinEDist 1 ν μ = 0 :=
      sq_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hw1_sq)
    have hEq : ν = μ :=
      (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top ν μ).mp hw1
    rw [hEq, TauCeti.wassersteinEDist_self]; simp
  · have hC_pos : 0 < (C : ℝ) := NNReal.coe_pos.mpr hC
    let c : E × E → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ 2
    have hc_lsc : LowerSemicontinuous c :=
      ((ENNReal.continuous_pow 2).comp continuous_edist).lowerSemicontinuous
    have hW_eq : TauCeti.wassersteinEDist 2 ν μ ^ 2 = TauCeti.transportCost c ν μ := by
      simpa [c, ENNReal.rpow_two] using
        TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
          ENNReal.ofNat_ne_top ν μ
    have hLUB :=
      TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
        (μ := ν) (ν := μ) hc_lsc
    rw [hW_eq]
    refine hLUB.2 ?_
    rintro r ⟨f, g, hfeas, rfl⟩
    have hc_ofReal : (fun z : E × E ↦ (c z : EReal)) =
        fun z ↦ (ENNReal.ofReal (dist z.1 z.2 ^ 2) : EReal) := by
      ext z; simp [c, edist_dist, ENNReal.ofReal_pow dist_nonneg]
    have hfg : ∀ x y : E, f x + g y ≤ dist x y ^ 2 :=
      (TauCeti.dualFeasible_ofReal_iff (fun z ↦ sq_nonneg (dist z.1 z.2)) f g).mp
        (hc_ofReal ▸ hfeas)
    let φ : E → ℝ := fun y ↦ -g y / (2 * (C : ℝ))
    let M : ℝ := ‖g‖ / (2 * (C : ℝ))
    have hM0 : 0 ≤ M := by positivity
    have hφ : Continuous φ := g.continuous.neg.div_const _
    have hM (y : E) : |φ y| ≤ M := by
      dsimp only [φ, M]
      rw [abs_div, abs_neg, abs_of_pos (mul_pos two_pos hC_pos)]
      refine div_le_div_of_nonneg_right ?_ (mul_pos two_pos hC_pos).le
      simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm y
    have hlog_hl := log_integral_exp_hl_le hLSI hC_pos hφ hM0 hM
    have hhl_cont : Continuous (hl φ (C : ℝ)) :=
      (exists_lipschitzWith_hl hφ hM0 hM hC_pos).choose_spec.continuous
    have hhl_int_ν : Integrable (hl φ (C : ℝ)) ν :=
      Integrable.of_bound hhl_cont.aestronglyMeasurable M (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_hl_le hM hC_pos x)
    have hhl_exp_int : Integrable (fun x ↦ Real.exp (hl φ (C : ℝ) x)) μ :=
      Integrable.of_bound (Real.continuous_exp.comp hhl_cont).aestronglyMeasurable
        (Real.exp M) (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (abs_le.mp (abs_hl_le hM hC_pos x)).2)
    have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hhl_int_ν hhl_exp_int)
    have hf_le_hl (x : E) : f x / (2 * (C : ℝ)) ≤ hl φ (C : ℝ) x := by
      rw [hl_eq_iInf hC_pos]
      refine le_ciInf fun y ↦ ?_
      have hxy := hfg x y
      have hdiv := div_le_div_of_nonneg_right hxy (mul_pos two_pos hC_pos).le
      rw [add_div] at hdiv
      dsimp only [φ]
      rw [neg_div]
      linarith
    have hf_int_ν : Integrable f ν := f.integrable ν
    have hg_int_μ : Integrable g μ := g.integrable μ
    have hf_int_le : (∫ x, f x ∂ν) / (2 * (C : ℝ)) ≤ ∫ x, hl φ (C : ℝ) x ∂ν := by
      rw [← integral_div]
      exact integral_mono (hf_int_ν.div_const _) hhl_int_ν hf_le_hl
    have hφ_int_eq : ∫ y, φ y ∂μ = -(∫ y, g y ∂μ) / (2 * (C : ℝ)) := by
      simp only [φ, integral_div, integral_neg]
    have hdual_le : TauCeti.kantorovichDualValue ν μ f g ≤
        2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := by
      rw [TauCeti.kantorovichDualValue_def]
      have hsum_le : (∫ x, f x ∂ν) / (2 * (C : ℝ)) + (∫ y, g y ∂μ) / (2 * (C : ℝ)) ≤
          (InformationTheory.klDiv ν μ).toReal := by
        rw [neg_div] at hφ_int_eq
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_pos two_pos hC_pos).le
      calc ∫ x, f x ∂ν + ∫ y, g y ∂μ
          = 2 * (C : ℝ) * ((∫ x, f x ∂ν) / (2 * (C : ℝ)) + (∫ y, g y ∂μ) / (2 * (C : ℝ))) := by
              field_simp [hC_pos.ne']
        _ ≤ 2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal := hmul
    calc ENNReal.ofReal (TauCeti.kantorovichDualValue ν μ f g)
        ≤ ENNReal.ofReal (2 * (C : ℝ) * (InformationTheory.klDiv ν μ).toReal) :=
          ENNReal.ofReal_le_ofReal hdual_le
      _ = 2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ := by
          rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two hC_pos.le),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal hkl]

/-- **The Otto–Villani theorem (`LSI(C) ⟹ T₂(C)`) for nonnegative real constants `C ≥ 0`.** -/
theorem LogSobolevInequality.hasQuadraticTransportEntropy_of_nonneg
    {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) :
    InformationTheory.HasQuadraticTransportEntropy μ ⟨C, hC⟩ :=
  LogSobolevInequality.hasQuadraticTransportEntropy (C := ⟨C, hC⟩) hLSI

/-- **Quadratic `W₂`–KL bound under a logarithmic Sobolev inequality.** Under
`LogSobolevInequality μ C` (`C : ℝ≥0`), every Borel probability measure `ν` with
`InformationTheory.klDiv ν μ ≠ ⊤` satisfies
`TauCeti.wassersteinEDist 2 ν μ ^ 2 ≤ 2 * C * InformationTheory.klDiv ν μ`. -/
theorem LogSobolevInequality.wassersteinEDist_two_sq_le_klDiv
    {C : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {ν : Measure E} (hν : IsProbabilityMeasure ν)
    (hkl : InformationTheory.klDiv ν μ ≠ ⊤) :
    TauCeti.wassersteinEDist 2 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ :=
  have := hν
  hLSI.hasQuadraticTransportEntropy.wassersteinEDist_sq_le ν hkl

/-- **Unconditional quadratic `W₂`–KL bound for positive log-Sobolev constant.** When `0 < C`,
`LogSobolevInequality μ C` implies
`TauCeti.wassersteinEDist 2 ν μ ^ 2 ≤ 2 * C * InformationTheory.klDiv ν μ` for every Borel
probability measure `ν` on `E`, including when `InformationTheory.klDiv ν μ = ⊤`. -/
theorem LogSobolevInequality.wassersteinEDist_two_sq_le_klDiv_of_pos
    {C : ℝ≥0} (hLSI : μ.LogSobolevInequality C) (hC : 0 < C) {ν : Measure E}
    (hν : IsProbabilityMeasure ν) :
    TauCeti.wassersteinEDist 2 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * InformationTheory.klDiv ν μ :=
  have := hν
  hLSI.hasQuadraticTransportEntropy.wassersteinEDist_sq_le_of_pos hC ν

/-- **Lipschitz-tilt `W₂` Wasserstein bound.** If `μ` satisfies `LogSobolevInequality μ C` (`0 ≤ C`)
and `ψ : E → ℝ` is `L`-Lipschitz, then
`TauCeti.wassersteinEDist 2 (μ.tilted ψ) μ ≤ ENNReal.ofReal (C * L)`. -/
theorem LogSobolevInequality.wassersteinEDist_two_tilted_le
    {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) {L : ℝ≥0} {ψ : E → ℝ}
    (hψ : LipschitzWith L ψ) :
    TauCeti.wassersteinEDist 2 (μ.tilted ψ) μ ≤ ENNReal.ofReal (C * (L : ℝ)) := by
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hLSI' : μ.LogSobolevInequality C' := hLSI
  have hexp : Integrable (fun y ↦ Real.exp (ψ y)) μ := by
    simpa using hLSI'.integrable_exp_mul_of_lipschitzWith hψ 1
  have hprob : IsProbabilityMeasure (μ.tilted ψ) := isProbabilityMeasure_tilted hexp
  have hkl := hLSI.klDiv_tilted_le hC hψ
  have hkl_ne : InformationTheory.klDiv (μ.tilted ψ) μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hw2 := hLSI'.wassersteinEDist_two_sq_le_klDiv hprob hkl_ne
  have hsq :
      TauCeti.wassersteinEDist 2 (μ.tilted ψ) μ ^ 2 ≤ ENNReal.ofReal (C * (L : ℝ)) ^ 2 := by
    calc TauCeti.wassersteinEDist 2 (μ.tilted ψ) μ ^ 2
        ≤ 2 * (C' : ℝ≥0∞) * InformationTheory.klDiv (μ.tilted ψ) μ := hw2
      _ ≤ 2 * (C' : ℝ≥0∞) * ENNReal.ofReal (C * (L : ℝ) ^ 2 / 2) :=
          mul_le_mul_right hkl _
      _ = ENNReal.ofReal (2 * C * (C * (L : ℝ) ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_coe_nnreal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
          rfl
      _ = ENNReal.ofReal ((C * (L : ℝ)) ^ 2) := by congr 1; ring
      _ = ENNReal.ofReal (C * (L : ℝ)) ^ 2 := ENNReal.ofReal_pow (by positivity) 2
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_two] at hsq
  exact (ENNReal.rpow_le_rpow_iff zero_lt_two).mp hsq

end OttoVillaniMain

/-! ### Part 5: Domain-authentic `T₁` vs. `T₂` separation and Gaussian sharpness witnesses -/

section SeparationWitnesses

/-- The symmetric Rademacher probability measure `(1 / 2) • δ₁ + (1 / 2) • δ₋₁` on `ℝ` fails
Talagrand's quadratic transportation–entropy inequality `HasQuadraticTransportEntropy` for every
constant `c : ℝ≥0`. -/
theorem not_hasQuadraticTransportEntropy_rademacherMeasure (c : ℝ≥0) :
    ¬ InformationTheory.HasQuadraticTransportEntropy InformationTheory.rademacherMeasure c := by
  intro hT2
  let ε : ℝ := 1 / (4 * (c : ℝ) + 4)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [c.coe_nonneg]
  have hhalf_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.ofReal_coe_nnreal]; rfl
  let p : ℝ≥0 := ⟨2⁻¹ + ε, by linarith⟩
  let q : ℝ≥0 := ⟨2⁻¹ - ε, by linarith⟩
  let ν : Measure ℝ := p • Measure.dirac 1 + q • Measure.dirac (-1)
  have hpq_one : (p : ℝ≥0∞) + (q : ℝ≥0∞) = 1 := by
    have hpq : p + q = 1 := by ext; change (2⁻¹ + ε) + (2⁻¹ - ε) = 1; linarith
    rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    exact hpq_one⟩
  have hν_one : ν {1} = ENNReal.ofReal (2⁻¹ + ε) := by
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (mem_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_notMem (show (-1 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ) by
        rw [mem_singleton_iff]; norm_num),
      ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.smul_def, smul_eq_mul, mul_zero, add_zero,
      ← ENNReal.ofReal_coe_nnreal]
    rfl
  have hrad_compl : InformationTheory.rademacherMeasure ({(1 : ℝ), -1}ᶜ) = 0 := by
    rw [InformationTheory.rademacherMeasure_apply
      ((measurableSet_singleton (-1 : ℝ)).insert 1).compl]
    simp
  have hW_ge : ENNReal.ofReal (4 * ε) ≤
      TauCeti.wassersteinEDist 2 ν InformationTheory.rademacherMeasure ^ 2 := by
    have hbridge := TauCeti.wassersteinEDist_rpow_eq_transportCost (X := ℝ) measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top ν InformationTheory.rademacherMeasure
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hbridge
    rw [hbridge]
    refine TauCeti.le_transportCost fun γ hγ ↦ ?_
    have hsub : ({(1 : ℝ)} ×ˢ (univ : Set ℝ)) ⊆
        (univ ×ˢ {(1 : ℝ)}) ∪ {((1 : ℝ), (-1 : ℝ))} ∪ (univ ×ˢ ({(1 : ℝ), -1}ᶜ)) := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, -⟩ := mem_prod.mp hxy
      rw [mem_singleton_iff] at hx; subst hx
      by_cases hy1 : y = 1
      · exact Or.inl (Or.inl (mem_prod.mpr ⟨mem_univ _, hy1⟩))
      · by_cases hy2 : y = -1
        · exact Or.inl (Or.inr (by simp [hy2]))
        · exact Or.inr (mem_prod.mpr ⟨mem_univ _, by simp [hy1, hy2]⟩)
    have hγ_le := (measure_mono (μ := γ) hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
    have hfst1 : γ ({(1 : ℝ)} ×ˢ univ) = ν {1} := by
      rw [← hγ.fst_eq, Measure.fst_apply (measurableSet_singleton 1)]; congr 1; ext ⟨x, y⟩; simp
    have hsnd1 : γ (univ ×ˢ {(1 : ℝ)}) = InformationTheory.rademacherMeasure {1} := by
      rw [← hγ.snd_eq, Measure.snd_apply (measurableSet_singleton 1)]; congr 1; ext ⟨x, y⟩; simp
    have hsnd_c : γ (univ ×ˢ ({(1 : ℝ), -1}ᶜ)) = 0 := by
      rw [← hrad_compl, ← hγ.snd_eq,
        Measure.snd_apply ((measurableSet_singleton (-1 : ℝ)).insert 1).compl]
      congr 1; ext ⟨x, y⟩; simp
    rw [hfst1, hν_one, hsnd1, InformationTheory.rademacherMeasure_singleton_one, hsnd_c,
      add_zero, ENNReal.ofReal_add (by norm_num) hε_pos.le, ← hhalf_eq] at hγ_le
    have hγ_atom : ENNReal.ofReal ε ≤ γ {((1 : ℝ), (-1 : ℝ))} :=
      (ENNReal.add_le_add_iff_left (ENNReal.inv_ne_top.mpr two_ne_zero)).mp hγ_le
    have hint_le : (4 : ℝ≥0∞) * γ {((1 : ℝ), (-1 : ℝ))} ≤
        ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ 2 ∂γ := by
      have hed : edist (1 : ℝ) (-1) ^ 2 = 4 := by
        rw [edist_dist, Real.dist_eq, show |(1 : ℝ) - (-1)| = 2 by norm_num, ENNReal.ofReal_ofNat]
        norm_num
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' (measurableSet_singleton _) fun z hz ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [mem_singleton_iff] at hz; rw [hz, hed]
    calc ENNReal.ofReal (4 * ε)
        = (4 : ℝ≥0∞) * ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat]
      _ ≤ (4 : ℝ≥0∞) * γ {((1 : ℝ), (-1 : ℝ))} := mul_le_mul_right hγ_atom 4
      _ ≤ ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ 2 ∂γ := hint_le
  let g : ℝ → ℝ := fun x ↦ if x = 1 then 1 + 2 * ε else 1 - 2 * ε
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hg_nonneg (x : ℝ) : 0 ≤ g x := by dsimp [g]; split_ifs <;> linarith
  have hg1 : g 1 = 1 + 2 * ε := by simp [g]
  have hg2 : g (-1) = 1 - 2 * ε := by simp [g, show (-1 : ℝ) ≠ 1 by norm_num]
  have hν_eq : ν =
      InformationTheory.rademacherMeasure.withDensity fun x ↦ ENNReal.ofReal (g x) := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, InformationTheory.rademacherMeasure_def,
      lintegral_add_measure]
    simp_rw [ENNReal.smul_def, lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_dirac' _ (hg_meas.ennreal_ofReal.indicator hs),
      lintegral_dirac' _ (hg_meas.ennreal_ofReal.indicator hs),
      ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    have hp_eq : (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (g 1) = (p : ℝ≥0∞) := by
      rw [hhalf_eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ← ENNReal.ofReal_coe_nnreal, hg1]
      congr 1; change 2⁻¹ * (1 + 2 * ε) = 2⁻¹ + ε; linarith
    have hq_eq : (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (g (-1)) = (q : ℝ≥0∞) := by
      rw [hhalf_eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ← ENNReal.ofReal_coe_nnreal, hg2]
      congr 1; change 2⁻¹ * (1 - 2 * ε) = 2⁻¹ - ε; linarith
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ hs, ENNReal.smul_def, smul_eq_mul]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s <;> simp [h1, h2, hp_eq, hq_eq]
  have hkl_eq : InformationTheory.klDiv ν InformationTheory.rademacherMeasure =
      ENNReal.ofReal (2⁻¹ * InformationTheory.klFun (1 + 2 * ε) +
        2⁻¹ * InformationTheory.klFun (1 - 2 * ε)) := by
    have hac : ν ≪ InformationTheory.rademacherMeasure := by
      rw [hν_eq]; exact withDensity_absolutelyContinuous _ _
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
    have hrn : ν.rnDeriv InformationTheory.rademacherMeasure =ᵐ[
        InformationTheory.rademacherMeasure]
        fun x ↦ ENNReal.ofReal (g x) := by
      rw [hν_eq]; exact Measure.rnDeriv_withDensity _ hg_meas.ennreal_ofReal
    have hcongr : (fun x ↦ ENNReal.ofReal (InformationTheory.klFun (ν.rnDeriv
        InformationTheory.rademacherMeasure x).toReal)) =ᵐ[InformationTheory.rademacherMeasure]
        fun x ↦ ENNReal.ofReal (InformationTheory.klFun (g x)) :=
      hrn.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, ENNReal.toReal_ofReal (hg_nonneg x)]
    rw [lintegral_congr_ae hcongr, InformationTheory.rademacherMeasure_def,
      lintegral_add_measure]
    simp_rw [ENNReal.smul_def, lintegral_smul_measure, smul_eq_mul]
    have hklg_meas : Measurable fun a ↦ ENNReal.ofReal (InformationTheory.klFun (g a)) :=
      (InformationTheory.continuous_klFun.measurable.comp hg_meas).ennreal_ofReal
    rw [lintegral_dirac' _ hklg_meas, lintegral_dirac' _ hklg_meas, hg1, hg2,
      show ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [← ENNReal.ofReal_coe_nnreal]; rfl,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add
        (mul_nonneg (by norm_num) (InformationTheory.klFun_nonneg (by linarith)))
        (mul_nonneg (by norm_num) (InformationTheory.klFun_nonneg (by linarith)))]
  have hkl_le : InformationTheory.klDiv ν InformationTheory.rademacherMeasure ≤
      ENNReal.ofReal (4 * ε ^ 2) := by
    rw [hkl_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * ε)
    have hlog2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - 2 * ε)
    have hkl1 : InformationTheory.klFun (1 + 2 * ε) =
        (1 + 2 * ε) * Real.log (1 + 2 * ε) - 2 * ε := by rw [InformationTheory.klFun_apply]; ring
    have hkl2 : InformationTheory.klFun (1 - 2 * ε) =
        (1 - 2 * ε) * Real.log (1 - 2 * ε) + 2 * ε := by rw [InformationTheory.klFun_apply]; ring
    nlinarith
  have hkl_ne : InformationTheory.klDiv ν InformationTheory.rademacherMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hineq := (hW_ge.trans (hT2.wassersteinEDist_sq_le ν hkl_ne)).trans
    (mul_le_mul_right hkl_le _)
  have hrhs_eq : 2 * (c : ℝ≥0∞) * ENNReal.ofReal (4 * ε ^ 2) =
      ENNReal.ofReal (8 * (c : ℝ) * ε ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hrhs_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
  have hdiv : 1 ≤ 2 * (c : ℝ) * ε :=
    le_of_mul_le_mul_left (by linarith : 4 * ε * 1 ≤ 4 * ε * (2 * (c : ℝ) * ε)) (by positivity)
  have hlt : 2 * (c : ℝ) * ε < 1 := by
    dsimp [ε]; rw [mul_one_div, div_lt_one (by positivity)]; linarith [c.coe_nonneg]
  linarith

/-- **Strict separation between `T₁` and `T₂` on `ℝ`, with sharp Gaussian `T₂(1)` witness.**
On `ℝ`, `gaussianReal 0 1` satisfies both `LogSobolevInequality 1` and sharp `T₂(1)`
(`¬ HasQuadraticTransportEntropy (gaussianReal 0 1) c` for `c < 1`), whereas
`InformationTheory.rademacherMeasure` satisfies `HasTransportEntropy 1` yet fails
`HasQuadraticTransportEntropy c` for every `c : ℝ≥0`. -/
theorem exists_hasTransportEntropy_and_not_hasQuadraticTransportEntropy :
    (LogSobolevInequality (gaussianReal 0 1) 1 ∧
      InformationTheory.HasQuadraticTransportEntropy (gaussianReal 0 1) 1 ∧
      (∀ c : ℝ≥0, c < 1 → ¬ InformationTheory.HasQuadraticTransportEntropy (gaussianReal 0 1) c)) ∧
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ InformationTheory.HasTransportEntropy μ 1 ∧
      (∀ c : ℝ≥0, ¬ InformationTheory.HasQuadraticTransportEntropy μ c) :=
  ⟨⟨logSobolevInequality_gaussianReal_zero_one,
      LogSobolevInequality.hasQuadraticTransportEntropy (C := 1)
        logSobolevInequality_gaussianReal_zero_one,
      fun c hc ↦ by
        rw [InformationTheory.hasQuadraticTransportEntropy_gaussianReal_iff]
        exact not_le_of_gt hc⟩,
    InformationTheory.rademacherMeasure, inferInstance,
    InformationTheory.hasTransportEntropy_rademacherMeasure,
    not_hasQuadraticTransportEntropy_rademacherMeasure⟩

end SeparationWitnesses

end MeasureTheory.Measure
