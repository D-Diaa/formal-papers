/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DirichletClosure
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# Strictly Positive $W^{-1,p'}_+$ Submeasure Extraction

For $N \ge 1$, $1 < p$, and a bounded open set $\Omega \subseteq \mathbb{R}^N$, any finite nonzero
$p$-capacity diffuse Borel measure $\sigma$ on $\Omega$ ($0 < \sigma(\Omega) < \infty$) admits a
strictly positive $p$-capacity diffuse submeasure $\nu \le \sigma|_\Omega$ belonging to
$W^{-1,p'}_+(\Omega)$ in distributional divergence form $\nu = -\mathrm{div}\,g$ with
$g \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$.

## Main declarations

* `TauCeti.PDE.exists_pos_w1pDual_submeasure`: extracts a strictly positive $p$-capacity diffuse
  submeasure $\nu \le \sigma|_\Omega$ with $\nu|_\Omega = \nu$, $\nu \le \sigma$, and
  `HasDivergenceRepOn p Ω ν 0 g` for any finite nonzero $p$-capacity diffuse measure $\sigma$ on a
  bounded open set $\Omega$.
* `TauCeti.PDE.exists_pos_w1pDual_submeasure_volume_unitBall`: concrete non-vacuity witness
  extracting a strictly positive $W^{-1,p'}_+$ submeasure below Lebesgue measure on the unit ball
  `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Scalar Penalty and Clamping Calculus -/

section ScalarPenalty

private def penaltyFun (t : ℝ) : ℝ := max (1 - t) 0 ^ 2 / 2

private lemma penaltyFun_nonneg (t : ℝ) : 0 ≤ penaltyFun t := by dsimp only [penaltyFun]; positivity

private lemma penaltyFun_le_half_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) : penaltyFun t ≤ 1 / 2 := by
  dsimp only [penaltyFun]
  nlinarith [max_le (by linarith : 1 - t ≤ 1) zero_le_one, le_max_right (1 - t) 0]

private lemma hasDerivAt_penaltyFun (t : ℝ) : HasDerivAt penaltyFun (-max (1 - t) 0) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos two_pos hc)] with h hh
  have hlt : |h| < 2 * c := by simpa [Real.dist_eq] using hh
  have herr : |penaltyFun (t + h) - penaltyFun t - h * (-max (1 - t) 0)| ≤ h ^ 2 / 2 := by
    dsimp only [penaltyFun]
    rcases le_total t 1 with ht1 | ht1 <;> rcases le_total (t + h) 1 with hth1 | hth1
    · rw [max_eq_left (sub_nonneg.mpr ht1), max_eq_left (sub_nonneg.mpr hth1),
        show (1 - (t + h)) ^ 2 / 2 - (1 - t) ^ 2 / 2 - h * -(1 - t) = h ^ 2 / 2 by ring,
        abs_of_nonneg (by positivity)]
    · rw [max_eq_left (sub_nonneg.mpr ht1), max_eq_right (sub_nonpos.mpr hth1), abs_le]
      exact ⟨by nlinarith [sq_nonneg (1 - t), sq_nonneg h], by nlinarith⟩
    · rw [max_eq_right (sub_nonpos.mpr ht1), max_eq_left (sub_nonneg.mpr hth1), abs_le]
      exact ⟨by nlinarith [sq_nonneg (1 - (t + h)), sq_nonneg h], by nlinarith⟩
    · rw [max_eq_right (sub_nonpos.mpr ht1), max_eq_right (sub_nonpos.mpr hth1),
        show (0 : ℝ) ^ 2 / 2 - 0 ^ 2 / 2 - h * -0 = 0 by ring, abs_zero]
      positivity
  simp only [smul_eq_mul, Real.norm_eq_abs]
  exact herr.trans (by rw [← sq_abs]; nlinarith [abs_nonneg h])

private lemma continuous_penaltyFun : Continuous penaltyFun :=
  Differentiable.continuous fun t ↦ (hasDerivAt_penaltyFun t).differentiableAt

private lemma convexOn_penaltyFun : ConvexOn ℝ univ penaltyFun := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [penaltyFun, smul_eq_mul]
  have hm : max (1 - (a * x + b * y)) 0 ≤ a * max (1 - x) 0 + b * max (1 - y) 0 := by
    rw [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by linear_combination -hab]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hid : a * max (1 - x) 0 ^ 2 + b * max (1 - y) 0 ^ 2 -
      (a * max (1 - x) 0 + b * max (1 - y) 0) ^ 2 =
      a * b * (max (1 - x) 0 - max (1 - y) 0) ^ 2 := by
    linear_combination -(a * max (1 - x) 0 ^ 2 + b * max (1 - y) 0 ^ 2) * hab
  nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2,
    sq_nonneg (max (1 - x) 0 - max (1 - y) 0), mul_nonneg ha hb]

private def clamp01 (t : ℝ) : ℝ := min 1 (max t 0)

private lemma clamp01_eq_sub_posPart (t : ℝ) : clamp01 t = max t 0 - max (max t 0 - 1) 0 := by
  dsimp only [clamp01]
  rcases le_total (max t 0) 1 with hle | hge
  · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_zero]
  · rw [min_eq_left hge, max_eq_left (sub_nonneg.mpr hge)]; ring

private lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_min zero_le_one (le_max_right t 0)

private lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := min_le_left 1 (max t 0)

private lemma clamp01_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : clamp01 t = t := by
  dsimp only [clamp01]; rw [max_eq_left ht0, min_eq_right ht1]

private lemma penaltyFun_clamp01_le (t : ℝ) : penaltyFun (clamp01 t) ≤ penaltyFun t := by
  dsimp only [penaltyFun, clamp01]
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [max_eq_right ht0.le, min_eq_right zero_le_one, sub_zero, max_eq_left zero_le_one]
    nlinarith [le_trans (by linarith : (1 : ℝ) ≤ 1 - t) (le_max_left (1 - t) 0)]
  · simp
  · rw [max_eq_left ht0.le]
    rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1]
    · rw [min_eq_left ht1, sub_self, max_self, max_eq_right (sub_nonpos.mpr ht1)]

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.min (continuous_id.max continuous_const)

end ScalarPenalty

/-! ### 2. Quasi-Continuous Representative and Clamping on $W_0^{1,p}(\Omega)$ -/

section QuasiContinuousRep

private lemma hasWeakDirichletGrad_clamp01 {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    HasWeakDirichletGrad p Ω (fun x ↦ clamp01 (w x))
      (Ω.indicator fun x ↦ if 0 < w x ∧ w x ≤ 1 then gw x else 0) := by
  have hpos := hw.posPartAbove hp hΩ hΩb le_rfl
  simp only [sub_zero] at hpos
  have hdiff := hpos.sub hp hΩ (hpos.posPartAbove hp hΩ hΩb zero_le_one)
  rw [show ((fun x ↦ max (w x) 0) - fun x ↦ max (max (w x) 0 - 1) 0) = fun x ↦ clamp01 (w x) from
    funext fun x ↦ (clamp01_eq_sub_posPart (w x)).symm] at hdiff
  refine hdiff.congr_grad hp hΩ ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  simp only [indicator_of_mem hx, Pi.sub_apply]
  by_cases hw0 : 0 < w x
  · rw [ite_eq_left hw0, max_eq_left hw0.le]
    by_cases hw1 : w x ≤ 1
    · rw [ite_eq_right (not_lt.mpr hw1), sub_zero, ite_eq_left ⟨hw0, hw1⟩]
    · push Not at hw1; rw [ite_eq_left hw1, sub_self, ite_eq_right fun h ↦ hw1.not_ge h.2]
  · rw [ite_eq_right hw0, max_eq_right (le_of_not_gt hw0), ite_eq_right (by norm_num), sub_self,
      ite_eq_right fun h ↦ hw0 h.1]

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

private abbrev W1pOn (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω) :=
  W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)

private abbrev W1p0On (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω) :=
  W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)

variable [NeZero N]

private def qRep (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (u : W1p0On p hΩ) : EuclideanSpace ℝ (Fin N) → ℝ :=
  Classical.choose (exists_hasWeakDirichletGrad_of_w1p0 hp hΩ hΩb u)

private lemma measurable_qRep (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (u : W1p0On p hΩ) : Measurable (qRep hp hΩ hΩb u) :=
  (Classical.choose_spec (exists_hasWeakDirichletGrad_of_w1p0 hp hΩ hΩb u)).1

private lemma qRep_ae_eq_value (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (u : W1p0On p hΩ) :
    qRep hp hΩ hΩb u =ᵐ[volume.restrict Ω]
      (W1p.value (u : W1pOn p hΩ) : EuclideanSpace ℝ (Fin N) → ℝ) :=
  (Classical.choose_spec (exists_hasWeakDirichletGrad_of_w1p0 hp hΩ hΩb u)).2.1

private lemma hasWeakDirichletGrad_qRep (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (u : W1p0On p hΩ) :
    HasWeakDirichletGrad p Ω (qRep hp hΩ hΩb u)
      (Ω.indicator
        (W1p.gradient (u : W1pOn p hΩ) : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) :=
  (Classical.choose_spec (exists_hasWeakDirichletGrad_of_w1p0 hp hΩ hΩb u)).2.2

private lemma qRep_ae_eq_of_hasWeakDirichletGrad (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : W1p0On p hΩ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw)
    (hval : w =ᵐ[volume.restrict Ω]
      (W1p.value (u : W1pOn p hΩ) : EuclideanSpace ℝ (Fin N) → ℝ))
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) :
    qRep hp hΩ hΩb u =ᵐ[ν.restrict Ω] w :=
  (ae_eq_of_ae_eq hp hΩ hΩb (hasWeakDirichletGrad_qRep hp hΩ hΩb u) hw
    ((qRep_ae_eq_value hp hΩ hΩb u).trans hval.symm)).2 ν ‹_› hν

private lemma qRep_add_ae (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (u v : W1p0On p hΩ) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (ν.restrict Ω)] (hν : IsPCapDiffuseOn p Ω ν) :
    qRep hp hΩ hΩb (u + v) =ᵐ[ν.restrict Ω] qRep hp hΩ hΩb u + qRep hp hΩ hΩb v := by
  refine qRep_ae_eq_of_hasWeakDirichletGrad hp hΩ hΩb
    ((hasWeakDirichletGrad_qRep hp hΩ hΩb u).add' hp hΩ (hasWeakDirichletGrad_qRep hp hΩ hΩb v))
    ?_ hν
  rw [show W1p.value ((u + v : W1p0On p hΩ) : W1pOn p hΩ) =
      W1p.value (u : W1pOn p hΩ) + W1p.value (v : W1pOn p hΩ) by
    rw [Submodule.coe_add, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]]
  filter_upwards [qRep_ae_eq_value hp hΩ hΩb u, qRep_ae_eq_value hp hΩ hΩb v,
    Lp.coeFn_add (W1p.value (u : W1pOn p hΩ)) (W1p.value (v : W1pOn p hΩ))] with x hu hv_x hadd
  rw [hadd, Pi.add_apply, Pi.add_apply, hu, hv_x]

private lemma qRep_smul_ae (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (c : ℝ) (u : W1p0On p hΩ)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) :
    qRep hp hΩ hΩb (c • u) =ᵐ[ν.restrict Ω] c • qRep hp hΩ hΩb u := by
  refine qRep_ae_eq_of_hasWeakDirichletGrad hp hΩ hΩb
    ((hasWeakDirichletGrad_qRep hp hΩ hΩb u).smul' hp hΩ c) ?_ hν
  rw [show W1p.value ((c • u : W1p0On p hΩ) : W1pOn p hΩ) = c • W1p.value (u : W1pOn p hΩ) by
    rw [Submodule.coe_smul_of_tower, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]]
  filter_upwards [qRep_ae_eq_value hp hΩ hΩb u,
    Lp.coeFn_smul c (W1p.value (u : W1pOn p hΩ))] with x hu hsmul
  rw [hsmul, Pi.smul_apply, Pi.smul_apply, hu]

private lemma qRep_sum_smul_ae (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → W1p0On p hΩ)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) :
    qRep hp hΩ hΩb (∑ i ∈ s, c i • u i) =ᵐ[ν.restrict Ω]
      fun x ↦ ∑ i ∈ s, c i * qRep hp hΩ hΩb (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine (qRep_ae_eq_of_hasWeakDirichletGrad hp hΩ hΩb (hasWeakDirichletGrad_zero p Ω) ?_
      hν).mono fun _ hx ↦ by simpa using hx
    rw [show W1p.value ((0 : W1p0On p hΩ) : W1pOn p hΩ) = 0 by
      rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]]
    exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume.restrict Ω)).symm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [qRep_add_ae hp hΩ hΩb (c a • u a) (∑ i ∈ s, c i • u i) hν,
      qRep_smul_ae hp hΩ hΩb (c a) (u a) hν, ih] with x hadd hsmul hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_insert ha]

private lemma qRep_mem_Icc_ae_of_value_mem_Icc (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : W1p0On p hΩ}
    (hu0 : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value (u : W1pOn p hΩ) x)
    (hu1 : ∀ᵐ x ∂volume.restrict Ω, W1p.value (u : W1pOn p hΩ) x ≤ 1)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) :
    ∀ᵐ x ∂ν.restrict Ω, 0 ≤ qRep hp hΩ hΩb u x ∧ qRep hp hΩ hΩb u x ≤ 1 := by
  have hcl := hasWeakDirichletGrad_clamp01 hp hΩ hΩb (hasWeakDirichletGrad_qRep hp hΩ hΩb u)
  have hval : (fun x ↦ clamp01 (qRep hp hΩ hΩb u x)) =ᵐ[volume.restrict Ω]
      (W1p.value (u : W1pOn p hΩ) : EuclideanSpace ℝ (Fin N) → ℝ) := by
    filter_upwards [qRep_ae_eq_value hp hΩ hΩb u, hu0, hu1] with x hq h0 h1
    rw [hq, clamp01_eq_self h0 h1]
  filter_upwards [qRep_ae_eq_of_hasWeakDirichletGrad hp hΩ hΩb hcl hval hν] with x hx
  exact ⟨hx.symm ▸ clamp01_nonneg _, hx.symm ▸ clamp01_le_one _⟩

end QuasiContinuousRep

/-! ### 3. Variational Minimization on the Clamped Convex Set -/

section PenalizedVariational

private def unitClampSet {N : ℕ} (p : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) [Fact (1 ≤ ENNReal.ofReal p)] : Set (W1p0On p hΩ) :=
  {u | (∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value (u : W1pOn p hΩ) x) ∧
    (∀ᵐ x ∂volume.restrict Ω, W1p.value (u : W1pOn p hΩ) x ≤ 1)}

private lemma zero_mem_unitClampSet {N : ℕ} (p : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) [Fact (1 ≤ ENNReal.ofReal p)] : (0 : W1p0On p hΩ) ∈ unitClampSet p hΩ := by
  have hv0 : W1p.value ((0 : W1p0On p hΩ) : W1pOn p hΩ) = 0 := by
    rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hz := Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume.restrict Ω)
  exact ⟨hv0 ▸ hz.mono fun _ hx ↦ hx.ge, hv0 ▸ hz.mono fun _ hx ↦ hx.le.trans zero_le_one⟩

private lemma isClosed_unitClampSet {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω) : IsClosed (unitClampSet p hΩ) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  rw [← isSeqClosed_iff_isClosed]; intro seq u hseq hlim
  have hval_lim : Tendsto (fun k ↦ W1p.value (seq k : W1pOn p hΩ))
      atTop (𝓝 (W1p.value (u : W1pOn p hΩ))) := by
    simpa only [Function.comp_def, W1p0.valueL_apply] using
      ((W1p0.valueL (mu := volume) (Omega := ⟨Ω, hΩ⟩)
        (p := ENNReal.ofReal p)).continuous.tendsto u).comp hlim
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hval_lim)).exists_seq_tendsto_ae
  exact ⟨(hae.and (ae_all_iff.mpr fun k ↦ (hseq (ns k)).1)).mono fun _ h ↦ ge_of_tendsto' h.1 h.2,
    (hae.and (ae_all_iff.mpr fun k ↦ (hseq (ns k)).2)).mono fun _ h ↦ le_of_tendsto' h.1 h.2⟩

private lemma convex_unitClampSet {N : ℕ} (p : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) [Fact (1 ≤ ENNReal.ofReal p)] : Convex ℝ (unitClampSet p hΩ) := by
  intro u hu v hv a b ha hb hab
  let uW : W1pOn p hΩ := u
  let vW : W1pOn p hΩ := v
  have hval :
      (W1p.value ((a • u + b • v : W1p0On p hΩ) : W1pOn p hΩ) : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict Ω] fun x ↦ a * W1p.value uW x + b * W1p.value vW x := by
    rw [show W1p.value ((a • u + b • v : W1p0On p hΩ) : W1pOn p hΩ) =
        a • W1p.value uW + b • W1p.value vW by
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        ← W1p.valueL_apply, map_add, map_smul, map_smul, W1p.valueL_apply, W1p.valueL_apply]]
    filter_upwards [Lp.coeFn_add (a • W1p.value uW) (b • W1p.value vW),
      Lp.coeFn_smul a (W1p.value uW), Lp.coeFn_smul b (W1p.value vW)] with x hadd hsa hsb
    rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · filter_upwards [hval, hu.1, hv.1] with x hx h0u h0v
    rw [hx]; exact add_nonneg (mul_nonneg ha h0u) (mul_nonneg hb h0v)
  · filter_upwards [hval, hu.2, hv.2] with x hx h1u h1v
    rw [hx]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1u ha)
      (mul_le_mul_of_nonneg_left h1v hb)).trans_eq (by linear_combination hab)

private lemma integral_finset_sum_le_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : α → ℝ} {g : ι → α → ℝ}
    (hf : Integrable f μ) (hg : ∀ i ∈ s, Integrable (g i) μ)
    (hle : ∀ᵐ x ∂μ, f x ≤ ∑ i ∈ s, g i x) :
    (∫ x, f x ∂μ) ≤ ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  have hsum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (g i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, g i x) μ ∧
      (∫ x, ∑ i ∈ t, g i x ∂μ) = ∑ i ∈ t, ∫ x, g i x ∂μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      obtain ⟨hint_t, heq_t⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have ha_int := ht a (Finset.mem_insert_self a t)
      simp only [Finset.sum_insert ha]
      exact ⟨ha_int.add hint_t, (integral_add ha_int hint_t).trans (congrArg _ heq_t)⟩
  exact (integral_mono_ae hf (hsum s hg).1 hle).trans_eq (hsum s hg).2

private lemma exists_mazur_limit_unitClampSet {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω) {uSeq : ℕ → W1p0On p hΩ}
    (huK : ∀ n, uSeq n ∈ unitClampSet p hΩ) (hu_bdd : Bornology.IsBounded (Set.range uSeq)) :
    ∃ (u₀ : W1p0On p hΩ) (ψ : ℕ → ℕ) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      u₀ ∈ unitClampSet p hΩ ∧ StrictMono ψ ∧
      (∀ n i, i ∈ s n → 0 ≤ w n i) ∧ (∀ n, ∑ i ∈ s n, w n i = 1) ∧
      (∀ n, (∑ i ∈ s n, w n i • uSeq (ψ (n + i))) ∈ unitClampSet p hΩ) ∧
      Tendsto (fun n ↦ ∑ i ∈ s n, w n i • uSeq (ψ (n + i))) atTop (𝓝 u₀) := by
  have hweak_ex := W1p0.exists_subseq_tendsto_toWeakSpace
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top hu_bdd
  let u₀ := hweak_ex.choose
  let ψ := hweak_ex.choose_spec.choose
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1p0On p hΩ) (uSeq (ψ n)))
      atTop (𝓝 (toWeakSpace ℝ (W1p0On p hΩ) u₀)) := hweak_ex.choose_spec.choose_spec.2
  have hmazur := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak (𝕜 := ℝ) (E := W1p0On p hΩ) hweak
  let s := hmazur.choose
  let w := hmazur.choose_spec.choose
  have hw_nn : ∀ n i, i ∈ s n → 0 ≤ w n i := hmazur.choose_spec.choose_spec.1
  have hw_sum : ∀ n, ∑ i ∈ s n, w n i = 1 := hmazur.choose_spec.choose_spec.2.1
  have hstrong : Tendsto (fun n ↦ ∑ i ∈ s n, w n i • uSeq (ψ (n + i))) atTop (𝓝 u₀) :=
    hmazur.choose_spec.choose_spec.2.2
  have hzK : ∀ n, (∑ i ∈ s n, w n i • uSeq (ψ (n + i))) ∈ unitClampSet p hΩ := fun n ↦
    (convex_unitClampSet p hΩ).sum_mem (hw_nn n) (hw_sum n) fun i _ ↦ huK (ψ (n + i))
  exact ⟨u₀, ψ, s, w,
    (isClosed_unitClampSet hp hΩ).mem_of_tendsto hstrong (Eventually.of_forall hzK),
    hweak_ex.choose_spec.choose_spec.1, hw_nn, hw_sum, hzK, hstrong⟩

variable {N : ℕ} [NeZero N] {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

private def penalizedFunctional (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (σ : Measure (EuclideanSpace ℝ (Fin N))) (u : W1p0On p hΩ) : ℝ :=
  pDirichletEnergy (u : W1pOn p hΩ) + ∫ x in Ω, penaltyFun (qRep hp hΩ hΩb u x) ∂σ

private lemma integrable_penaltyFun_qRep_of_mem_unitClampSet (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {σ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (σ.restrict Ω)]
    (hσ : IsPCapDiffuseOn p Ω σ) {u : W1p0On p hΩ} (hu : u ∈ unitClampSet p hΩ) :
    Integrable (fun x ↦ penaltyFun (qRep hp hΩ hΩb u x)) (σ.restrict Ω) := by
  refine Integrable.of_bound
    (continuous_penaltyFun.measurable.comp (measurable_qRep hp hΩ hΩb u)).aestronglyMeasurable
    (1 / 2) ?_
  filter_upwards [qRep_mem_Icc_ae_of_value_mem_Icc hp hΩ hΩb hu.1 hu.2 hσ] with x hx
  rw [Real.norm_of_nonneg (penaltyFun_nonneg _)]; exact penaltyFun_le_half_of_nonneg hx.1

private lemma penalizedFunctional_sum_smul_le (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (σ.restrict Ω)] (hσ : IsPCapDiffuseOn p Ω σ) {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (u : ι → W1p0On p hΩ) (hu : ∀ i ∈ s, u i ∈ unitClampSet p hΩ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    penalizedFunctional hp hΩ hΩb σ (∑ i ∈ s, w i • u i) ≤
      ∑ i ∈ s, w i * penalizedFunctional hp hΩ hΩb σ (u i) := by
  have hE : pDirichletEnergy ((∑ i ∈ s, w i • u i : W1p0On p hΩ) : W1pOn p hΩ) ≤
      ∑ i ∈ s, w i * pDirichletEnergy (u i : W1pOn p hΩ) := by
    rw [show ((∑ i ∈ s, w i • u i : W1p0On p hΩ) : W1pOn p hΩ) =
        ∑ i ∈ s, w i • (u i : W1pOn p hΩ) by simp only [Submodule.coe_sum, Submodule.coe_smul]]
    simpa only [smul_eq_mul] using
      (convexOn_univ_pDirichletEnergy (m := volume) (Ω := ⟨Ω, hΩ⟩)
        (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top).map_sum_le hw hsum
        fun i _ ↦ mem_univ (u i : W1pOn p hΩ)
  have hint_lhs := integrable_penaltyFun_qRep_of_mem_unitClampSet hp hΩ hΩb hσ
    ((convex_unitClampSet p hΩ).sum_mem hw hsum hu)
  have hint_rhs : ∀ i ∈ s, Integrable (fun x ↦ w i * penaltyFun (qRep hp hΩ hΩb (u i) x))
      (σ.restrict Ω) := fun i hi ↦
    (integrable_penaltyFun_qRep_of_mem_unitClampSet hp hΩ hΩb hσ (hu i hi)).const_mul (w i)
  have hI : (∫ x in Ω, penaltyFun (qRep hp hΩ hΩb (∑ i ∈ s, w i • u i) x) ∂σ) ≤
      ∑ i ∈ s, w i * ∫ x in Ω, penaltyFun (qRep hp hΩ hΩb (u i) x) ∂σ := by
    have hpt : ∀ᵐ x ∂σ.restrict Ω, penaltyFun (qRep hp hΩ hΩb (∑ i ∈ s, w i • u i) x) ≤
        ∑ i ∈ s, w i * penaltyFun (qRep hp hΩ hΩb (u i) x) := by
      filter_upwards [qRep_sum_smul_ae hp hΩ hΩb s w u hσ] with x hx
      rw [hx]
      simpa only [smul_eq_mul] using
        convexOn_penaltyFun.map_sum_le hw hsum fun i _ ↦ mem_univ (qRep hp hΩ hΩb (u i) x)
    exact (integral_finset_sum_le_aux s hint_lhs hint_rhs hpt).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) _)
  dsimp only [penalizedFunctional]
  simpa only [mul_add, Finset.sum_add_distrib] using add_le_add hE hI

private lemma exists_supportsPPoincare_of_isBounded (p : ℝ) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C_P : ℝ, SupportsPPoincare volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p) C_P := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
    exact ⟨2 * (max R 0 + 1), supportsPPoincare_of_subset_ball (by positivity)
      (hR.trans (Metric.closedBall_subset_ball (by linarith [le_max_left R 0])))⟩

private lemma exists_subseq_tendsto_penalizedFunctional (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {σ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (σ.restrict Ω)]
    (hσ : IsPCapDiffuseOn p Ω σ) {zSeq : ℕ → W1p0On p hΩ} {u₀ : W1p0On p hΩ}
    (hzK : ∀ n, zSeq n ∈ unitClampSet p hΩ) (hstrong : Tendsto zSeq atTop (𝓝 u₀)) :
    ∃ α : ℕ → ℕ, StrictMono α ∧
      Tendsto (fun k ↦ penalizedFunctional hp hΩ hΩb σ (zSeq (α k))) atTop
        (𝓝 (penalizedFunctional hp hΩ hΩb σ u₀)) := by
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  have hg_lp : Tendsto (fun n ↦ W1p0.gradientL (zSeq n)) atTop (𝓝 (W1p0.gradientL u₀)) :=
    ((W1p0.gradientL (mu := volume) (Omega := ⟨Ω, hΩ⟩) (p := pE)).continuous.tendsto u₀).comp
      hstrong
  have hgrad_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦
      Ω.indicator (W1p.gradient (zSeq n : W1pOn p hΩ)) x -
      Ω.indicator (W1p.gradient (u₀ : W1pOn p hΩ)) x) pE (volume.restrict Ω)) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hg_lp).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have hx' : x ∈ Ω := hx
    rw [Pi.sub_apply, W1p0.gradientL_apply, W1p0.gradientL_apply,
      indicator_of_mem hx', indicator_of_mem hx']
  obtain ⟨α, hα_mono, hα_ae⟩ := exists_subseq_ae_tendsto_of_hasWeakDirichletGrad hp hΩ hΩb
    (fun n ↦ hasWeakDirichletGrad_qRep hp hΩ hΩb (zSeq n))
    (hasWeakDirichletGrad_qRep hp hΩ hΩb u₀) hgrad_tend
  have hE_tend : Tendsto (fun k ↦ pDirichletEnergy (zSeq (α k) : W1pOn p hΩ))
      atTop (𝓝 (pDirichletEnergy (u₀ : W1pOn p hΩ))) := by
    have hgrad_norm : Tendsto (fun k ↦ ‖W1p.gradient (zSeq (α k) : W1pOn p hΩ)‖)
        atTop (𝓝 ‖W1p.gradient (u₀ : W1pOn p hΩ)‖) := by
      simpa only [Function.comp_def, W1p0.gradientL_apply] using
        (continuous_norm.tendsto _).comp (hg_lp.comp hα_mono.tendsto_atTop)
    simpa only [pDirichletEnergy_def] using
      (hgrad_norm.rpow_const (Or.inr ENNReal.toReal_nonneg)).div_const pE.toReal
  have hI_tend : Tendsto (fun k ↦ ∫ x in Ω, penaltyFun (qRep hp hΩ hΩb (zSeq (α k)) x) ∂σ)
      atTop (𝓝 (∫ x in Ω, penaltyFun (qRep hp hΩ hΩb u₀ x) ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ))
      (fun k ↦ (continuous_penaltyFun.measurable.comp
        (measurable_qRep hp hΩ hΩb (zSeq (α k)))).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ?_) ?_
    · filter_upwards [qRep_mem_Icc_ae_of_value_mem_Icc hp hΩ hΩb
        (hzK (α k)).1 (hzK (α k)).2 hσ] with x hx
      rw [Real.norm_of_nonneg (penaltyFun_nonneg _)]; exact penaltyFun_le_half_of_nonneg hx.1
    · filter_upwards [hα_ae σ ‹_› hσ] with x hx
      exact continuous_penaltyFun.continuousAt.tendsto.comp hx
  exact ⟨α, hα_mono, hE_tend.add hI_tend⟩

private lemma exists_minimizing_seq_unitClampSet (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : Measure (EuclideanSpace ℝ (Fin N))} :
    ∃ (uSeq : ℕ → W1p0On p hΩ) (m : ℝ),
      (∀ v ∈ unitClampSet p hΩ, m ≤ penalizedFunctional hp hΩ hΩb σ v) ∧
      (∀ n, uSeq n ∈ unitClampSet p hΩ) ∧ Bornology.IsBounded (Set.range uSeq) ∧
      Tendsto (fun n ↦ penalizedFunctional hp hΩ hΩb σ (uSeq n)) atTop (𝓝 m) := by
  let J := penalizedFunctional hp hΩ hΩb σ
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h0K : (0 : W1p0On p hΩ) ∈ unitClampSet p hΩ := zero_mem_unitClampSet p hΩ
  have hbdd_below : BddBelow (J '' unitClampSet p hΩ) := ⟨0, by
    rintro _ ⟨v, -, rfl⟩
    exact add_nonneg (pDirichletEnergy_nonneg _) (integral_nonneg fun _ ↦ penaltyFun_nonneg _)⟩
  let m := sInf (J '' unitClampSet p hΩ)
  have hm_le : ∀ v ∈ unitClampSet p hΩ, m ≤ J v := fun v hv ↦ csInf_le hbdd_below ⟨v, hv, rfl⟩
  have hmin_seq : ∀ n : ℕ, ∃ u : W1p0On p hΩ,
      u ∈ unitClampSet p hΩ ∧ J u < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hne : (J '' unitClampSet p hΩ).Nonempty := ⟨J 0, 0, h0K, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨u, hu, hlt⟩
  let uSeq : ℕ → W1p0On p hΩ := fun n ↦ (hmin_seq n).choose
  have huK : ∀ n, uSeq n ∈ unitClampSet p hΩ := fun n ↦ (hmin_seq n).choose_spec.1
  have huJ : ∀ n, J (uSeq n) < m + 1 / ((n : ℝ) + 1) := fun n ↦ (hmin_seq n).choose_spec.2
  have hJ_tend : Tendsto (fun n ↦ J (uSeq n)) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ hm_le (uSeq n) (huK n)) (fun n ↦ (huJ n).le)
  obtain ⟨C_P, hP⟩ := exists_supportsPPoincare_of_isBounded p hΩ hΩb
  have hCP : 0 ≤ C_P := (supportsPPoincare_iff.mp hP).1
  refine ⟨uSeq, m, hm_le, huK,
    isBounded_iff_forall_norm_le.mpr ⟨(1 + C_P) * (p * (J 0 + 1)) ^ (1 / p), ?_⟩, hJ_tend⟩
  rintro _ ⟨n, rfl⟩
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hEn : pDirichletEnergy (uSeq n : W1pOn p hΩ) ≤ J 0 + 1 := by
    have hnn : 0 ≤ ∫ x in Ω, penaltyFun (qRep hp hΩ hΩb (uSeq n) x) ∂σ :=
      integral_nonneg fun _ ↦ penaltyFun_nonneg _
    have hJn : J (uSeq n) ≤ J 0 + 1 := by linarith [huJ n, hm_le 0 h0K]
    dsimp only [J, penalizedFunctional] at hJn ⊢; linarith
  rw [pDirichletEnergy_def, ENNReal.toReal_ofReal hp_pos.le, div_le_iff₀ hp_pos] at hEn
  have hgrad_le : ‖W1p.gradient (uSeq n : W1pOn p hΩ)‖ ≤ (p * (J 0 + 1)) ^ (1 / p) := by
    rw [show ‖W1p.gradient (uSeq n : W1pOn p hΩ)‖ =
        (‖W1p.gradient (uSeq n : W1pOn p hΩ)‖ ^ p) ^ (1 / p) by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  exact (Submodule.norm_coe (uSeq n)).symm.trans_le
    ((hP.norm_le_one_add_mul_norm_gradient (uSeq n).2).trans
      (mul_le_mul_of_nonneg_left hgrad_le (by linarith)))

private lemma exists_minimizer_of_minimizing_seq (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (σ.restrict Ω)] (hσ : IsPCapDiffuseOn p Ω σ) {uSeq : ℕ → W1p0On p hΩ} {m : ℝ}
    (hm_le : ∀ v ∈ unitClampSet p hΩ, m ≤ penalizedFunctional hp hΩ hΩb σ v)
    (huK : ∀ n, uSeq n ∈ unitClampSet p hΩ) (hu_bdd : Bornology.IsBounded (Set.range uSeq))
    (hJ_tend : Tendsto (fun n ↦ penalizedFunctional hp hΩ hΩb σ (uSeq n)) atTop (𝓝 m)) :
    ∃ u₀ ∈ unitClampSet p hΩ, ∀ v ∈ unitClampSet p hΩ,
      penalizedFunctional hp hΩ hΩb σ u₀ ≤ penalizedFunctional hp hΩ hΩb σ v := by
  have hml := exists_mazur_limit_unitClampSet hp hΩ huK hu_bdd
  let u₀ := hml.choose
  let ψ := hml.choose_spec.choose
  let s := hml.choose_spec.choose_spec.choose
  let w := hml.choose_spec.choose_spec.choose_spec.choose
  have hspec := hml.choose_spec.choose_spec.choose_spec.choose_spec
  let zSeq : ℕ → W1p0On p hΩ := fun n ↦ ∑ i ∈ s n, w n i • uSeq (ψ (n + i))
  have hJz_upper : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      penalizedFunctional hp hΩ hΩb σ (zSeq n) ≤ m + ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hJ_tend.comp hspec.2.1.tendsto_atTop).eventually (gt_mem_nhds (lt_add_of_pos_right m hε)))
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    calc penalizedFunctional hp hΩ hΩb σ (zSeq n)
        ≤ ∑ i ∈ s n, w n i * penalizedFunctional hp hΩ hΩb σ (uSeq (ψ (n + i))) :=
          penalizedFunctional_sum_smul_le hp hΩ hΩb hσ (s n) (fun i ↦ uSeq (ψ (n + i)))
            (fun i _ ↦ huK _) (hspec.2.2.1 n) (hspec.2.2.2.1 n)
      _ ≤ ∑ i ∈ s n, w n i * (m + ε) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (hN₀ (n + i) (hn.trans (Nat.le_add_right n i))).le (hspec.2.2.1 n i hi)
      _ = m + ε := by rw [← Finset.sum_mul, hspec.2.2.2.1 n, one_mul]
  obtain ⟨α, hα_mono, hJ_sub_tend⟩ :=
    exists_subseq_tendsto_penalizedFunctional hp hΩ hΩb hσ hspec.2.2.2.2.1 hspec.2.2.2.2.2
  have hJu₀_le_m : penalizedFunctional hp hΩ hΩb σ u₀ ≤ m :=
    le_of_forall_pos_le_add fun ε hε ↦
      le_of_tendsto hJ_sub_tend ((hJz_upper ε hε).filter_mono hα_mono.tendsto_atTop)
  exact ⟨u₀, hspec.1, fun v hv ↦ hJu₀_le_m.trans (hm_le v hv)⟩

private lemma exists_minimizer_unitClampSet (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (σ.restrict Ω)] (hσ : IsPCapDiffuseOn p Ω σ) :
    ∃ u₀ ∈ unitClampSet p hΩ, ∀ v ∈ unitClampSet p hΩ,
      penalizedFunctional hp hΩ hΩb σ u₀ ≤ penalizedFunctional hp hΩ hΩb σ v := by
  have hseq := exists_minimizing_seq_unitClampSet hp hΩ hΩb (σ := σ)
  exact exists_minimizer_of_minimizing_seq hp hΩ hΩb hσ
    hseq.choose_spec.choose_spec.1 hseq.choose_spec.choose_spec.2.1
    hseq.choose_spec.choose_spec.2.2.1 hseq.choose_spec.choose_spec.2.2.2

private lemma exists_clamped_le (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (σ.restrict Ω)] (hσ : IsPCapDiffuseOn p Ω σ) (v : W1p0On p hΩ)
    (hint : Integrable (fun x ↦ penaltyFun (qRep hp hΩ hΩb v x)) (σ.restrict Ω)) :
    ∃ vClamp ∈ unitClampSet p hΩ,
      penalizedFunctional hp hΩ hΩb σ vClamp ≤ penalizedFunctional hp hΩ hΩb σ v := by
  have hpE_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpE_0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have hcl_wdg := hasWeakDirichletGrad_clamp01 hp hΩ hΩb (hasWeakDirichletGrad_qRep hp hΩ hΩb v)
  obtain ⟨vClamp, hvClamp_val, hvClamp_grad⟩ := toW1p0_of_hasWeakDirichletGrad hp hΩ hΩb hcl_wdg
  have hvClampK : vClamp ∈ unitClampSet p hΩ :=
    ⟨hvClamp_val.mono fun _ hx ↦ hx.symm ▸ clamp01_nonneg _,
      hvClamp_val.mono fun _ hx ↦ hx.symm ▸ clamp01_le_one _⟩
  have hE_le : pDirichletEnergy (vClamp : W1pOn p hΩ) ≤ pDirichletEnergy (v : W1pOn p hΩ) := by
    rw [pDirichletEnergy_eq_integral hpE_top, pDirichletEnergy_eq_integral hpE_top]
    refine div_le_div_of_nonneg_right (integral_mono_ae
      ((Lp.memLp (W1p.gradient (vClamp : W1pOn p hΩ))).integrable_norm_rpow hpE_0 hpE_top)
      ((Lp.memLp (W1p.gradient (v : W1pOn p hΩ))).integrable_norm_rpow hpE_0 hpE_top) ?_)
      ENNReal.toReal_nonneg
    filter_upwards [hvClamp_grad, ae_restrict_mem hΩ.measurableSet] with x hgx hxΩ
    have hxΩ' : x ∈ Ω := hxΩ
    rw [hgx, indicator_of_mem hxΩ']
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ ENNReal.toReal_nonneg
    by_cases hc : 0 < qRep hp hΩ hΩb v x ∧ qRep hp hΩ hΩb v x ≤ 1
    · rw [ite_eq_left hc, indicator_of_mem hxΩ']
    · rw [ite_eq_right hc, norm_zero]; exact norm_nonneg _
  have hI_le : (∫ x in Ω, penaltyFun (qRep hp hΩ hΩb vClamp x) ∂σ) ≤
      ∫ x in Ω, penaltyFun (qRep hp hΩ hΩb v x) ∂σ := by
    refine integral_mono_ae
      (integrable_penaltyFun_qRep_of_mem_unitClampSet hp hΩ hΩb hσ hvClampK) hint ?_
    filter_upwards [qRep_ae_eq_of_hasWeakDirichletGrad hp hΩ hΩb hcl_wdg hvClamp_val.symm hσ]
      with x hx
    exact hx ▸ penaltyFun_clamp01_le _
  exact ⟨vClamp, hvClampK, add_le_add hE_le hI_le⟩

end PenalizedVariational

/-! ### 4. Euler–Lagrange Equation and Strictly Positive $W^{-1,p'}_+$ Submeasure Extraction -/

section SubmeasureExtraction

variable {N : ℕ} [NeZero N] {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

private lemma deriv_zero_of_forall_le {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hmin : ∀ t : ℝ, f 0 ≤ f t) : d = 0 := by
  have hnonneg : ∀ {g : ℝ → ℝ} {c : ℝ},
      HasDerivAt g c 0 → (∀ t : ℝ, 0 < t → g 0 ≤ g t) → 0 ≤ c :=
    fun {g c} hg hgmin ↦ ge_of_tendsto hg.tendsto_slope_zero_right <| by
      rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun t (ht : 0 < t) ↦ ?_
      rw [zero_add, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hgmin t ht))
  have hd_neg : HasDerivAt (fun t : ℝ ↦ f (-t)) (-d) 0 := by
    have hd0 : HasDerivAt f d (-(0 : ℝ)) := by simpa only [neg_zero] using hd
    have hc := hd0.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
    rwa [mul_neg, mul_one] at hc
  have hmin_neg : ∀ t : ℝ, 0 < t → (fun s : ℝ ↦ f (-s)) 0 ≤ (fun s : ℝ ↦ f (-s)) t :=
    fun t _ ↦ by simpa only [neg_zero] using hmin (-t)
  linarith [hnonneg hd fun t _ ↦ hmin t, hnonneg hd_neg hmin_neg]

omit [NeZero N] in
private lemma hasDerivAt_integral_penaltyFun_line
    {σ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (σ.restrict Ω)]
    {uRep φ : EuclideanSpace ℝ (Fin N) → ℝ} (huRep_m : Measurable uRep)
    (huRep_0 : ∀ᵐ x ∂σ.restrict Ω, 0 ≤ uRep x) (hφ_cont : Continuous φ)
    {M : ℝ} (hM0 : 0 ≤ M) (hφM : ∀ x, |φ x| ≤ M) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in Ω, penaltyFun (uRep x + t * φ x) ∂σ)
      (∫ x in Ω, -max (1 - uRep x) 0 * φ x ∂σ) 0 := by
  let F : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ penaltyFun (uRep x + t * φ x)
  let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ -max (1 - (uRep x + t * φ x)) 0 * φ x
  have hF_m : ∀ t : ℝ, Measurable (F t) := fun t ↦
    continuous_penaltyFun.measurable.comp (huRep_m.add (measurable_const.mul hφ_cont.measurable))
  have hF_int : Integrable (F 0) (σ.restrict Ω) := by
    refine Integrable.of_bound (hF_m 0).aestronglyMeasurable (1 / 2) ?_
    filter_upwards [huRep_0] with x hx
    simp only [F, zero_mul, add_zero, Real.norm_of_nonneg (penaltyFun_nonneg _)]
    exact penaltyFun_le_half_of_nonneg hx
  have hF'0_meas : AEStronglyMeasurable (F' 0) (σ.restrict Ω) := by
    have hm1 : Measurable fun x ↦ 1 - (uRep x + (0 : ℝ) * φ x) :=
      measurable_const.sub (huRep_m.add (measurable_const.mul hφ_cont.measurable))
    exact ((hm1.max measurable_const).neg.mul hφ_cont.measurable).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂σ.restrict Ω, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ (1 + M) * M := by
    filter_upwards [huRep_0] with x hx t ht
    have htφ : |t * φ x| ≤ M := by
      rw [abs_mul]
      exact (mul_le_mul (mem_ball_zero_iff.mp ht).le (hφM x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul M)
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le (by linarith [(abs_le.mp htφ).1]) (by linarith))
      (hφM x) (abs_nonneg _) (by linarith)
  have hdiff : ∀ᵐ x ∂σ.restrict Ω, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have hin := ((hasDerivAt_id' t).mul_const (φ x)).const_add (uRep x)
      rw [one_mul] at hin
      exact (hasDerivAt_penaltyFun (uRep x + t * φ x)).comp t hin
  simpa only [F, F', zero_mul, add_zero] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun t ↦ (hF_m t).aestronglyMeasurable)
      hF_int hF'0_meas hbound (integrable_const _) hdiff).2

omit [NeZero N] in
private lemma pLaplacePairing_congr_gradient_right (hp : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (u w : W1pOn p hΩ) {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : (W1p.gradient w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict Ω] g) :
    pLaplacePairing u w = ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient u x), g x⟫_ℝ ∂volume := by
  have hdef := pLaplacePairing_def u w
  simp only [Opens.coe_mk, ENNReal.toReal_ofReal hp.le] at hdef
  exact hdef.trans (integral_congr_ae (hg.mono fun _ hx ↦ congrArg (⟪_, ·⟫_ℝ) hx))

private lemma euler_lagrange_minimizer_perturbation (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (σ.restrict Ω)] (hσ : IsPCapDiffuseOn p Ω σ) {u₀ φW : W1p0On p hΩ}
    (hu₀K : u₀ ∈ unitClampSet p hΩ) (hmin : ∀ v ∈ unitClampSet p hΩ,
      penalizedFunctional hp hΩ hΩb σ u₀ ≤ penalizedFunctional hp hΩ hΩb σ v)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_grad :
      (W1p.gradient (φW : W1pOn p hΩ) : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        =ᵐ[volume.restrict Ω] gradient φ)
    (hqφ : qRep hp hΩ hΩb φW =ᵐ[σ.restrict Ω] φ) :
    ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x), gradient φ x⟫_ℝ ∂volume =
      ∫ x in Ω, max (1 - qRep hp hΩ hΩb u₀ x) 0 * φ x ∂σ := by
  obtain ⟨M₀, hM₀⟩ := hφ_supp.exists_bound_of_continuous hφ_cd.continuous
  have hφM : ∀ x, |φ x| ≤ max M₀ 0 := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  have hu₀_Icc := qRep_mem_Icc_ae_of_value_mem_Icc hp hΩ hΩb hu₀K.1 hu₀K.2 hσ
  have hvt_qRep : ∀ t : ℝ, qRep hp hΩ hΩb (u₀ + t • φW) =ᵐ[σ.restrict Ω]
      fun x ↦ qRep hp hΩ hΩb u₀ x + t * φ x := fun t ↦ by
    filter_upwards [qRep_add_ae hp hΩ hΩb u₀ (t • φW) hσ,
      qRep_smul_ae hp hΩ hΩb t φW hσ, hqφ] with x hadd hsm hφx
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hφx]
  have hvt_int : ∀ t : ℝ, Integrable (fun x ↦ penaltyFun (qRep hp hΩ hΩb (u₀ + t • φW) x))
      (σ.restrict Ω) := fun t ↦ by
    refine Integrable.of_bound
      (continuous_penaltyFun.measurable.comp
        (measurable_qRep hp hΩ hΩb (u₀ + t • φW))).aestronglyMeasurable
      ((1 + |t| * max M₀ 0) ^ 2 / 2) ?_
    filter_upwards [hvt_qRep t, hu₀_Icc] with x hx hx0
    rw [hx, Real.norm_of_nonneg (penaltyFun_nonneg _)]; dsimp only [penaltyFun]
    have htφ : |t * φ x| ≤ |t| * max M₀ 0 :=
      (abs_mul t (φ x)).trans_le (mul_le_mul_of_nonneg_left (hφM x) (abs_nonneg t))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [hx0.1, (abs_le.mp htφ).1]) (by positivity)) 2) (by norm_num)
  have hL_eq : ∀ t : ℝ,
      pDirichletEnergy ((u₀ : W1pOn p hΩ) + t • (φW : W1pOn p hΩ)) +
        (∫ x in Ω, penaltyFun (qRep hp hΩ hΩb u₀ x + t * φ x) ∂σ) =
      penalizedFunctional hp hΩ hΩb σ (u₀ + t • φW) := fun t ↦ by
    dsimp only [penalizedFunctional]
    rw [(Submodule.coe_add u₀ (t • φW)).trans
      (congrArg ((u₀ : W1pOn p hΩ) + ·) (Submodule.coe_smul t φW))]
    exact congrArg _ (integral_congr_ae ((hvt_qRep t).mono fun _ hx ↦ congrArg penaltyFun hx.symm))
  have hL_min : ∀ t : ℝ,
      pDirichletEnergy ((u₀ : W1pOn p hΩ) + (0 : ℝ) • (φW : W1pOn p hΩ)) +
        (∫ x in Ω, penaltyFun (qRep hp hΩ hΩb u₀ x + (0 : ℝ) * φ x) ∂σ) ≤
      pDirichletEnergy ((u₀ : W1pOn p hΩ) + t • (φW : W1pOn p hΩ)) +
        ∫ x in Ω, penaltyFun (qRep hp hΩ hΩb u₀ x + t * φ x) ∂σ := fun t ↦ by
    rw [hL_eq 0, zero_smul, add_zero, hL_eq t]
    have hcl := exists_clamped_le hp hΩ hΩb hσ (u₀ + t • φW) (hvt_int t)
    exact (hmin hcl.choose hcl.choose_spec.1).trans hcl.choose_spec.2
  have hdE := hasDerivAt_pDirichletEnergy_line (ENNReal.one_lt_ofReal.mpr hp)
    ENNReal.ofReal_ne_top (u₀ : W1pOn p hΩ) (φW : W1pOn p hΩ)
  have hdI := hasDerivAt_integral_penaltyFun_line (σ := σ) (measurable_qRep hp hΩ hΩb u₀)
    (hu₀_Icc.mono fun _ hx ↦ hx.1) hφ_cd.continuous (le_max_right M₀ 0) hφM
  have hd_zero := deriv_zero_of_forall_le (hdE.add hdI) hL_min
  have hpair_eq := pLaplacePairing_congr_gradient_right (zero_lt_one.trans hp) hΩ
    (u₀ : W1pOn p hΩ) (φW : W1pOn p hΩ) hφ_grad
  have hint_neg : (∫ x in Ω, -max (1 - qRep hp hΩ hΩb u₀ x) 0 * φ x ∂σ) =
      -∫ x in Ω, max (1 - qRep hp hΩ hΩb u₀ x) 0 * φ x ∂σ := by
    simpa only [neg_mul] using
      integral_neg (fun x ↦ max (1 - qRep hp hΩ hΩb u₀ x) 0 * φ x) (μ := σ.restrict Ω)
  linarith

omit [NeZero N] in
private lemma memLp_indicator_pLaplaceVec_gradient (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (u : W1pOn p hΩ) :
    MemLp (Ω.indicator fun x ↦ pLaplaceVec p (W1p.gradient u x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hhc : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    ENNReal.holderConjugate_iff.mpr <| by
      rw [← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_inv_of_pos (div_pos hp_pos (sub_pos.mpr hp)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
      rw [show p⁻¹ + (p / (p - 1))⁻¹ = 1 by field_simp; ring, ENNReal.ofReal_one]
  have hmem := memLp_pLaplaceVec_gradient (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top u
  rw [ENNReal.toReal_ofReal hp_pos.le, hhc.conjExponent_eq] at hmem
  exact hmem.ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm

private lemma gradient_zero_of_pairing_testFunction_zero (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (u₀ : W1p0On p hΩ)
    (htest : ∀ ψ : 𝓓(⟨Ω, hΩ⟩, ℝ), ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x),
        gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂volume = 0) :
    (W1p.gradient (u₀ : W1pOn p hΩ) : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict Ω] 0 := by
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set g := Ω.indicator fun x ↦ pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x)
  have hg_lp := memLp_indicator_pLaplaceVec_gradient hp hΩ (u₀ : W1pOn p hΩ)
  set gu := Ω.indicator (W1p.gradient (u₀ : W1pOn p hΩ))
  have hgu_lp : MemLp gu pE (volume.restrict Ω) :=
    (Lp.memLp (W1p.gradient (u₀ : W1pOn p hΩ))).ae_eq
      (indicator_ae_eq_restrict hΩ.measurableSet _).symm
  obtain ⟨ψSeq, -, hψ_grad, -⟩ := exists_testFunctionSeq_of_hasWeakDirichletGrad hp.le hΩ hΩb
    (hasWeakDirichletGrad_qRep hp hΩ hΩb u₀)
  have hgψ_lp : ∀ j,
      MemLp (gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ)) pE (volume.restrict Ω) :=
    fun j ↦ (((ψSeq j).contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      (((ψSeq j).hasCompactSupport.fderiv ℝ).comp_left (map_zero _))).restrict Ω
  have hpair_zero : ∫ x in Ω, ⟪g x, gu x⟫_ℝ ∂volume = 0 := by
    have hto0 : Tendsto (fun j ↦
        (eLpNorm (fun x ↦ gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x - gu x)
          pE (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hψ_grad
    have hprod0 : Tendsto (fun j ↦
        (eLpNorm (fun x ↦ gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x - gu x)
          pE (volume.restrict Ω)).toReal *
        (eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        hto0.mul_const (eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal
    have hdiff_tend : Tendsto (fun j ↦
        (∫ x in Ω, ⟪g x, gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂volume) -
        ∫ x in Ω, ⟪g x, gu x⟫_ℝ ∂volume) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j ↦ ?_) hprod0
      rw [← integral_sub ((integrable_inner_of_memLp hp (hgψ_lp j) hg_lp).congr
            (Eventually.of_forall fun _ ↦ real_inner_comm _ _))
          ((integrable_inner_of_memLp hp hgu_lp hg_lp).congr
            (Eventually.of_forall fun _ ↦ real_inner_comm _ _)),
        show (fun x ↦
          ⟪g x, gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ - ⟪g x, gu x⟫_ℝ) =
          fun x ↦ ⟪gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x - gu x, g x⟫_ℝ from
          funext fun _ ↦ by rw [← inner_sub_right, real_inner_comm], Real.norm_eq_abs]
      exact abs_integral_inner_le_eLpNorm_mul hp ((hgψ_lp j).sub hgu_lp) hg_lp
    have hj_zero : ∀ j,
        ∫ x in Ω, ⟪g x, gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂volume = 0 :=
      fun j ↦ (integral_congr_ae <| (ae_restrict_mem hΩ.measurableSet).mono fun x (hxΩ : x ∈ Ω) ↦ by
        dsimp only [g]; rw [indicator_of_mem hxΩ]).trans (htest (ψSeq j))
    simp only [hj_zero, zero_sub] at hdiff_tend
    exact tendsto_nhds_unique tendsto_const_nhds
      (by simpa only [Function.comp_def, neg_neg, neg_zero] using
            (continuous_neg.tendsto (0 : ℝ)).comp hdiff_tend)
  have hnorm_int_zero : ∫ x in Ω, ‖W1p.gradient (u₀ : W1pOn p hΩ) x‖ ^ p ∂volume = 0 :=
    (integral_congr_ae <| (ae_restrict_mem hΩ.measurableSet).mono fun x (hxΩ : x ∈ Ω) ↦ by
      dsimp only [g, gu]; rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ,
        inner_pLaplaceVec_self hp]).symm.trans hpair_zero
  have hrpow_int : Integrable (fun x ↦ ‖W1p.gradient (u₀ : W1pOn p hΩ) x‖ ^ p)
      (volume.restrict Ω) := by
    simpa only [Opens.coe_mk, ENNReal.toReal_ofReal hp_pos.le] using
      (Lp.memLp (W1p.gradient (u₀ : W1pOn p hΩ))).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hrpow_int).mp hnorm_int_zero]
    with x hx
  change W1p.gradient (u₀ : W1pOn p hΩ) x = 0
  by_contra hne; exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p).ne' hx

private lemma submeasureWeight_props (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (σ.restrict Ω)] (hσ : IsPCapDiffuseOn p Ω σ)
    {u₀ : W1p0On p hΩ} (hu₀K : u₀ ∈ unitClampSet p hΩ) :
    let w := Ω.indicator fun x ↦ clamp01 (1 - qRep hp hΩ hΩb u₀ x)
    Measurable w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧
      (w =ᵐ[σ.restrict Ω] fun x ↦ max (1 - qRep hp hΩ hΩb u₀ x) 0) := by
  intro w
  refine ⟨(continuous_clamp01.measurable.comp
      (measurable_const.sub (measurable_qRep hp hΩ hΩb u₀))).indicator hΩ.measurableSet,
    fun x ↦ indicator_nonneg (fun _ _ ↦ clamp01_nonneg _) x, fun x ↦ ?_, ?_⟩
  · dsimp only [w]
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]; exact clamp01_le_one _
    · rw [indicator_of_notMem hx]; exact zero_le_one
  · filter_upwards [ae_restrict_mem hΩ.measurableSet,
      qRep_mem_Icc_ae_of_value_mem_Icc hp hΩ hΩb hu₀K.1 hu₀K.2 hσ] with x (hxΩ : x ∈ Ω) hx
    dsimp only [w]
    rw [indicator_of_mem hxΩ, clamp01_eq_self (by linarith [hx.2]) (by linarith [hx.1]),
      max_eq_left (by linarith [hx.2])]

private lemma hasDivergenceRepOn_submeasure (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {σ : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (σ.restrict Ω)] (hσ : IsPCapDiffuseOn p Ω σ) {u₀ : W1p0On p hΩ}
    (hu₀K : u₀ ∈ unitClampSet p hΩ) (hmin : ∀ v ∈ unitClampSet p hΩ,
      penalizedFunctional hp hΩ hΩb σ u₀ ≤ penalizedFunctional hp hΩ hΩb σ v) :
    let w := Ω.indicator fun x ↦ clamp01 (1 - qRep hp hΩ hΩb u₀ x)
    HasDivergenceRepOn p Ω ((σ.withDensity fun x ↦ ENNReal.ofReal (w x)).restrict Ω) 0
      (Ω.indicator fun x ↦ pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x)) := by
  intro w
  obtain ⟨hwm, hw0, -, hw_ae⟩ := submeasureWeight_props hp hΩ hΩb hσ hu₀K
  set ν := (σ.withDensity fun x ↦ ENNReal.ofReal (w x)).restrict Ω
  set g := Ω.indicator fun x ↦ pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x)
  refine hasDivergenceRepOn_iff.mpr ⟨integrableOn_zero,
    memLp_indicator_pLaplaceVec_gradient hp hΩ (u₀ : W1pOn p hΩ), fun φ hφ_cd hφ_supp hφ_tsub ↦ ?_⟩
  have hν_eval : ∫ x in Ω, φ x ∂ν = ∫ x in Ω, max (1 - qRep hp hΩ hΩb u₀ x) 0 * φ x ∂σ := by
    have hνr : ν.restrict Ω = ν := by
      dsimp only [ν]; rw [Measure.restrict_restrict hΩ.measurableSet, inter_self]
    change ∫ x, φ x ∂(ν.restrict Ω) = _
    rw [hνr]; dsimp only [ν]
    rw [restrict_withDensity hΩ.measurableSet,
      integral_withDensity_eq_integral_toReal_smul₀ hwm.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hw_ae.mono fun x hx ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hw0 x), hx])
  have hfderiv_eq : ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume =
      ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x), gradient φ x⟫_ℝ ∂volume :=
    integral_congr_ae <| (ae_restrict_mem hΩ.measurableSet).mono fun x (hxΩ : x ∈ Ω) ↦ by
      change (fderiv ℝ φ x) (g x) =
        ⟪pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x), gradient φ x⟫_ℝ
      dsimp only [g]
      rw [indicator_of_mem hxΩ, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  have hφ_wdg := hasWeakDirichletGrad_of_contDiff_one hp hφ_cd hφ_supp hφ_tsub
  have hφ_ex := toW1p0_of_hasWeakDirichletGrad hp hΩ hΩb hφ_wdg
  rw [hν_eval, hfderiv_eq, euler_lagrange_minimizer_perturbation hp hΩ hΩb hσ hu₀K hmin hφ_cd
    hφ_supp hφ_ex.choose_spec.2
    (qRep_ae_eq_of_hasWeakDirichletGrad hp hΩ hΩb hφ_wdg hφ_ex.choose_spec.1.symm hσ)]; simp

end SubmeasureExtraction

/-- **Boccardo–Gallouët–Orsina / Dal Maso–Murat–Orsina–Prignet $W^{-1,p'}_+$ submeasure
extraction**: for $N \ge 1$, $1 < p$, and a bounded open set $\Omega \subseteq \mathbb{R}^N$, any
finite nonzero $p$-capacity diffuse Borel measure $\sigma$ on $\Omega$ ($0 < \sigma(\Omega) < \top$)
admits a strictly positive $p$-capacity diffuse submeasure $\nu \le \sigma|_\Omega$ satisfying
$\nu \le \sigma$, $\nu|_\Omega = \nu$, $0 < \nu(\Omega)$, and $\nu = -\mathrm{div}\,g$ on $\Omega$
(`HasDivergenceRepOn p Ω ν 0 g`) with $g \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$. -/
theorem exists_pos_w1pDual_submeasure {N : ℕ} [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {σ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hσ_diff : IsPCapDiffuseOn p Ω σ) (hσ_pos : 0 < σ Ω) (hσ_lt : σ Ω < ⊤) :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin N)))
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      ν ≤ σ ∧ ν ≤ σ.restrict Ω ∧ ν.restrict Ω = ν ∧ 0 < ν Ω ∧
      IsPCapDiffuseOn p Ω ν ∧ HasDivergenceRepOn p Ω ν 0 g := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have : IsFiniteMeasure (σ.restrict Ω) := isFiniteMeasure_restrict.mpr hσ_lt.ne
  have hmin_ex := exists_minimizer_unitClampSet hp hΩ hΩb hσ_diff
  let u₀ := hmin_ex.choose
  have hu₀K : u₀ ∈ unitClampSet p hΩ := hmin_ex.choose_spec.1
  have hmin := hmin_ex.choose_spec.2
  obtain ⟨hwm, hw0, hw1, hw_ae⟩ := submeasureWeight_props hp hΩ hΩb hσ_diff hu₀K
  let w := Ω.indicator fun x ↦ clamp01 (1 - qRep hp hΩ hΩb u₀ x)
  let ν := (σ.withDensity fun x ↦ ENNReal.ofReal (w x)).restrict Ω
  let g := Ω.indicator fun x ↦ pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x)
  have hν_le_restr : ν ≤ σ.restrict Ω := Measure.le_iff.mpr fun A hAm ↦ by
    dsimp only [ν]
    rw [Measure.restrict_apply hAm, Measure.restrict_apply hAm,
      withDensity_apply _ (hAm.inter hΩ.measurableSet)]
    exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hw1 x)).trans_eq (by simp)
  have hν_restr : ν.restrict Ω = ν := by
    dsimp only [ν]; rw [Measure.restrict_restrict hΩ.measurableSet, inter_self]
  have hν_pos : 0 < ν Ω := by
    rw [pos_iff_ne_zero]; intro hν0
    have hl_zero : ∫⁻ x in Ω, ENNReal.ofReal (w x) ∂σ = 0 := by
      have h1 : ν Ω = ∫⁻ x in Ω, ENNReal.ofReal (w x) ∂σ := by
        dsimp only [ν]; rw [Measure.restrict_apply hΩ.measurableSet, inter_self,
          withDensity_apply _ hΩ.measurableSet]
      exact h1 ▸ hν0
    have hw_zero_ae : w =ᵐ[σ.restrict Ω] 0 :=
      ((lintegral_eq_zero_iff hwm.ennreal_ofReal).mp hl_zero).mono fun x hx ↦
        le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hw0 x)
    have hmax_zero_ae : (fun x ↦ max (1 - qRep hp hΩ hΩb u₀ x) 0) =ᵐ[σ.restrict Ω] 0 :=
      hw_ae.symm.trans hw_zero_ae
    have htest : ∀ ψ : 𝓓(⟨Ω, hΩ⟩, ℝ), ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient (u₀ : W1pOn p hΩ) x),
        gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ ∂volume = 0 := fun ψ ↦ by
      have hψ_cd : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :=
        ψ.contDiff.of_le (by simp)
      have hψ_wdg := hasWeakDirichletGrad_of_contDiff_one hp hψ_cd ψ.hasCompactSupport
        ψ.tsupport_subset
      have hψ_ex := toW1p0_of_hasWeakDirichletGrad hp hΩ hΩb hψ_wdg
      rw [euler_lagrange_minimizer_perturbation hp hΩ hΩb hσ_diff hu₀K hmin hψ_cd
        ψ.hasCompactSupport hψ_ex.choose_spec.2
        (qRep_ae_eq_of_hasWeakDirichletGrad hp hΩ hΩb hψ_wdg hψ_ex.choose_spec.1.symm hσ_diff)]
      have hzero_int : (fun x ↦ max (1 - qRep hp hΩ hΩb u₀ x) 0 * ψ x) =ᵐ[σ.restrict Ω]
          fun _ ↦ (0 : ℝ) :=
        hmax_zero_ae.mono fun x (hx : max (1 - qRep hp hΩ hΩb u₀ x) 0 = 0) ↦ by
          dsimp only; rw [hx, zero_mul]
      rw [integral_congr_ae hzero_int, integral_zero]
    have hgrad0 := gradient_zero_of_pairing_testFunction_zero hp hΩ hΩb u₀ htest
    have hwdg0 : HasWeakDirichletGrad p Ω (qRep hp hΩ hΩb u₀) 0 := by
      have h := (hasWeakDirichletGrad_qRep hp hΩ hΩb u₀).congr_grad hp hΩ
        ((indicator_ae_eq_restrict hΩ.measurableSet _).trans hgrad0)
      rwa [indicator_zero'] at h
    have hq0 := ae_eq_zero_of_hasWeakDirichletGrad_zero hp.le hΩ hΩb hwdg0 hσ_diff
    have hofReal_one : (fun x ↦ ENNReal.ofReal (w x)) =ᵐ[σ.restrict Ω] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hq0, ae_restrict_mem hΩ.measurableSet] with x hqx (hxΩ : x ∈ Ω)
      dsimp only [w]; dsimp only [Pi.zero_apply] at hqx
      rw [indicator_of_mem hxΩ, hqx, sub_zero, clamp01_eq_self zero_le_one le_rfl,
        ENNReal.ofReal_one]
    exact hσ_pos.ne' ((by simp : σ Ω = ∫⁻ _ in Ω, (1 : ℝ≥0∞) ∂σ).trans
      ((lintegral_congr_ae hofReal_one).symm.trans hl_zero))
  exact ⟨ν, g, hν_le_restr.trans Measure.restrict_le_self, hν_le_restr, hν_restr, hν_pos,
    isPCapDiffuseOn_restrict (isPCapDiffuseOn_withDensity hσ_diff _),
    hasDivergenceRepOn_submeasure hp hΩ hΩb hσ_diff hu₀K hmin⟩

/-- Concrete non-vacuity witness for `exists_pos_w1pDual_submeasure`: for $N \ge 1$ and $1 < p$,
Lebesgue measure on the unit ball $B_1(0) \subseteq \mathbb{R}^N$ admits a strictly positive
$p$-capacity diffuse submeasure $\nu \le \mathrm{volume}|_{B_1(0)}$ in $W^{-1,p'}_+(B_1(0))$. -/
theorem exists_pos_w1pDual_submeasure_volume_unitBall {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin N)))
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      ν ≤ volume ∧ ν ≤ volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ∧
      ν.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) = ν ∧
      0 < ν (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ∧
      IsPCapDiffuseOn p (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ν ∧
      HasDivergenceRepOn p (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ν 0 g :=
  exists_pos_w1pDual_submeasure hp isOpen_ball Metric.isBounded_ball
    (isPCapDiffuseOn_volume_of_isBounded hp.le Metric.isBounded_ball)
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) one_pos)
    Metric.isBounded_ball.measure_lt_top

end TauCeti.PDE
