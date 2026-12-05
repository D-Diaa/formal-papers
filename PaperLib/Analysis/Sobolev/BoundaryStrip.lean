/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale

import PaperLib.Analysis.Convolution.BoundaryHolder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Boundary Strips, Regularized Boundary Distance, and Weighted L² Duality

Geometric, pointwise-weight, and Hilbert/Banach duality foundations for boundary strips
$S_h(\Omega) = \{x \in \Omega : \delta_\Omega(x) < h\}$ and regularized boundary distances
$\widetilde{\delta}_{\Omega, h}(x) = h + \delta_\Omega(x)$ built on `Metric.boundaryDist`.

## Main declarations

* `Metric.regBoundaryDist`, `Metric.regBoundaryDist_pos_of_pos`,
  `Metric.lipschitzWith_one_regBoundaryDist`, `Metric.continuous_regBoundaryDist_rpow`,
  `Metric.measurable_regBoundaryDist_rpow`, `Metric.boundaryStrip`, `Metric.mem_boundaryStrip_iff`,
  `IsOpen.boundaryStrip`, `Metric.measurableSet_boundaryStrip`, `Metric.boundaryStrip_univ`,
  `Metric.boundaryStrip_add_subset`, `Metric.closure_boundaryStrip_inter_subset`,
  `Metric.boundaryDist_eq_infDist_frontier`, `Metric.boundaryDist_le_diam_of_isBounded`.
* `Metric.boundaryDist_rpow_le_regBoundaryDist_rpow`,
  `Metric.regBoundaryDist_rpow_le_boundaryDist_rpow`, `Metric.regBoundaryDist_rpow_sub_le`,
  `Metric.regBoundaryDist_rpow_neg_half_sub_le`, `Metric.regBoundaryDist_rpow_neg_half_le`,
  `Metric.regBoundaryDist_rpow_le_of_mem_boundaryStrip`,
  `Metric.rpow_le_regBoundaryDist_rpow_of_mem_sdiff_boundaryStrip`.
* `MeasureTheory.lpWeightedMul`, `MeasureTheory.norm_lpWeightedMul_apply_le_of_ae_abs_le`,
  `MeasureTheory.norm_lpWeightedMul_le_of_ae_abs_le`,
  `MeasureTheory.integral_norm_smul_sq_le_of_ae_abs_le`, `MeasureTheory.integrable_weighted_mul`,
  `MeasureTheory.abs_integral_weighted_mul_le`, `MeasureTheory.weightedDualFunctional`,
  `MeasureTheory.norm_weightedDualFunctional_le`, `MeasureTheory.weightedInvDualFunctional`,
  `MeasureTheory.norm_weightedInvDualFunctional_le`, `MeasureTheory.stripDualFunctional`,
  `MeasureTheory.norm_stripDualFunctional_le`, `MeasureTheory.stripBoundaryDistDualFunctional`,
  `MeasureTheory.norm_stripBoundaryDistDualFunctional_le`,
  `MeasureTheory.memLp_and_sqrt_integral_sq_regBoundaryDist_rpow_sub_le`,
  `MeasureTheory.regBoundaryDistDualFunctional`,
  `MeasureTheory.norm_regBoundaryDistDualFunctional_le`.
* `Metric.boundaryDist_unitSquareOpens`, `Metric.not_subset_boundaryStrip_ball_of_lt`,
  `Metric.exists_not_subset_boundaryStrip_of_le`,
  `Metric.not_closure_inter_subset_boundaryStrip_ball_of_le`,
  `MeasureTheory.exists_nontrivial_stripDualFunctional_unitBall`.
-/

@[expose] public section
noncomputable section

/-! ### Section 1: Regularized boundary distance and boundary strips -/

namespace Metric
open Bornology MeasureTheory Set TopologicalSpace Topology
open scoped NNReal

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- The **regularized boundary distance** $\widetilde{\delta}_{s, h}(x) = h + \delta_s(x)$
relative to $s \subseteq X$ at scale $h \in \mathbb{R}$. -/
def regBoundaryDist (s : Set X) (h : ℝ) (x : X) : ℝ := h + boundaryDist s x

lemma regBoundaryDist_def (s : Set X) (h : ℝ) :
    regBoundaryDist s h = fun x ↦ h + boundaryDist s x := rfl

@[simp, grind =] lemma regBoundaryDist_apply (s : Set X) (h : ℝ) (x : X) :
    regBoundaryDist s h x = h + boundaryDist s x := rfl

@[grind =] lemma regBoundaryDist_zero (s : Set X) (x : X) :
    regBoundaryDist s 0 x = boundaryDist s x := by simp

@[grind =] lemma regBoundaryDist_univ (h : ℝ) (x : X) :
    regBoundaryDist (Set.univ : Set X) h x = h := by simp

@[grind =] lemma regBoundaryDist_empty (h : ℝ) (x : X) :
    regBoundaryDist (∅ : Set X) h x = h := by simp

lemma regBoundaryDist_eq_of_notMem {s : Set X} (h : ℝ) {x : X} (hx : x ∉ s) :
    regBoundaryDist s h x = h := by
  rw [regBoundaryDist_apply, boundaryDist_eq_zero_of_notMem hx, add_zero]

lemma regBoundaryDist_pos_of_pos (s : Set X) {h : ℝ} (hh : 0 < h) (x : X) :
    0 < regBoundaryDist s h x := add_pos_of_pos_of_nonneg hh (boundaryDist_nonneg s x)

lemma regBoundaryDist_nonneg_of_nonneg (s : Set X) {h : ℝ} (hh : 0 ≤ h) (x : X) :
    0 ≤ regBoundaryDist s h x := add_nonneg hh (boundaryDist_nonneg s x)

lemma le_regBoundaryDist (s : Set X) (h : ℝ) (x : X) : h ≤ regBoundaryDist s h x :=
  le_add_of_nonneg_right (boundaryDist_nonneg s x)

lemma boundaryDist_le_regBoundaryDist_of_nonneg (s : Set X) {h : ℝ} (hh : 0 ≤ h) (x : X) :
    boundaryDist s x ≤ regBoundaryDist s h x := le_add_of_nonneg_left hh

/-- The regularized boundary distance $x \mapsto \widetilde{\delta}_{s, h}(x)$ is $1$-Lipschitz. -/
lemma lipschitzWith_one_regBoundaryDist (s : Set X) (h : ℝ) :
    LipschitzWith 1 (regBoundaryDist s h) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [regBoundaryDist_apply, Real.dist_eq, add_sub_add_left_eq_sub, NNReal.coe_one,
      one_mul] using abs_boundaryDist_sub_le s x y

@[continuity, fun_prop]
lemma continuous_regBoundaryDist (s : Set X) (h : ℝ) : Continuous (regBoundaryDist s h) :=
  (lipschitzWith_one_regBoundaryDist s h).continuous

@[continuity, fun_prop]
lemma continuous_regBoundaryDist_rpow (s : Set X) {h : ℝ} (hh : 0 < h) (p : ℝ) :
    Continuous fun x ↦ regBoundaryDist s h x ^ p :=
  (continuous_regBoundaryDist s h).rpow continuous_const fun x ↦
    Or.inl (regBoundaryDist_pos_of_pos s hh x).ne'

@[continuity, fun_prop]
lemma continuous_rpow_regBoundaryDist (s : Set X) {h : ℝ} (hh : 0 < h) (x : X) :
    Continuous fun p : ℝ ↦ regBoundaryDist s h x ^ p :=
  continuous_const.rpow continuous_id fun _ ↦ Or.inl (regBoundaryDist_pos_of_pos s hh x).ne'

lemma measurable_boundaryDist_rpow [MeasurableSpace X] [OpensMeasurableSpace X]
    (s : Set X) (p : ℝ) : Measurable fun x ↦ boundaryDist s x ^ p :=
  (continuous_boundaryDist s).measurable.pow_const p

lemma measurable_regBoundaryDist_rpow [MeasurableSpace X] [OpensMeasurableSpace X]
    (s : Set X) (h p : ℝ) : Measurable fun x ↦ regBoundaryDist s h x ^ p :=
  (continuous_regBoundaryDist s h).measurable.pow_const p

/-- The **boundary strip** $S_h(s) = \{x \in s : \delta_s(x) < h\}$ of width $h$ in $s$. -/
def boundaryStrip (s : Set X) (h : ℝ) : Set X := {x ∈ s | boundaryDist s x < h}

lemma boundaryStrip_def (s : Set X) (h : ℝ) :
    boundaryStrip s h = {x ∈ s | boundaryDist s x < h} := rfl

@[simp, grind =] lemma mem_boundaryStrip_iff {s : Set X} {h : ℝ} {x : X} :
    x ∈ boundaryStrip s h ↔ x ∈ s ∧ boundaryDist s x < h := Iff.rfl

lemma boundaryStrip_subset (s : Set X) (h : ℝ) : boundaryStrip s h ⊆ s := fun _ hx ↦ hx.1

lemma boundaryStrip_mono_right (s : Set X) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    boundaryStrip s h₁ ⊆ boundaryStrip s h₂ := fun _ hx ↦ ⟨hx.1, hx.2.trans_le hh⟩

lemma boundaryStrip_eq_empty_of_nonpos (s : Set X) {h : ℝ} (hh : h ≤ 0) :
    boundaryStrip s h = ∅ := by
  ext x; simp only [mem_boundaryStrip_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun _ ↦ hh.trans (boundaryDist_nonneg s x)

@[simp, grind =] lemma boundaryStrip_zero (s : Set X) : boundaryStrip s 0 = ∅ :=
  boundaryStrip_eq_empty_of_nonpos s le_rfl

@[simp, grind =] lemma boundaryStrip_empty (h : ℝ) :
    boundaryStrip (∅ : Set X) h = ∅ := by ext x; simp

/-- Because `Metric.boundaryDist Set.univ x = 0` by totalization of `Metric.infDist`,
`Metric.boundaryStrip Set.univ h` is `Set.univ` for $h > 0$ and `∅` for $h \le 0$. -/
lemma boundaryStrip_univ (h : ℝ) :
    boundaryStrip (Set.univ : Set X) h = if 0 < h then Set.univ else ∅ := by
  by_cases hh : 0 < h <;> ext x <;> simp [hh]

@[simp, grind =] lemma boundaryStrip_univ_of_pos {h : ℝ} (hh : 0 < h) :
    boundaryStrip (Set.univ : Set X) h = Set.univ := by ext x; simp [hh]

/-- Every boundary strip $S_h(s)$ of an open set $s$ is open. -/
theorem _root_.IsOpen.boundaryStrip {s : Set X} (hs : IsOpen s) (h : ℝ) :
    IsOpen (Metric.boundaryStrip s h) := by
  rw [show Metric.boundaryStrip s h = s ∩ boundaryDist s ⁻¹' Iio h by ext x; simp]
  exact hs.inter (isOpen_Iio.preimage (continuous_boundaryDist s))

/-- Every boundary strip $S_h(s)$ of a measurable set $s$ is measurable. -/
theorem measurableSet_boundaryStrip [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : MeasurableSet s) (h : ℝ) : MeasurableSet (boundaryStrip s h) := by
  rw [show boundaryStrip s h = s ∩ boundaryDist s ⁻¹' Iio h by ext x; simp]
  exact hs.inter (measurableSet_Iio.preimage (continuous_boundaryDist s).measurable)

lemma regBoundaryDist_le_of_mem_boundaryStrip {s : Set X} {c h : ℝ} {x : X}
    (hx : x ∈ boundaryStrip s (c * h)) : regBoundaryDist s h x ≤ (c + 1) * h := by
  rw [regBoundaryDist_apply]; linarith [(mem_boundaryStrip_iff.mp hx).2]

lemma le_boundaryDist_of_mem_sdiff_boundaryStrip {s : Set X} {r : ℝ} {x : X}
    (hx : x ∈ s \ boundaryStrip s r) : r ≤ boundaryDist s x := by
  rcases hx with ⟨hxs, hnx⟩; rw [mem_boundaryStrip_iff, not_and, not_lt] at hnx; exact hnx hxs

lemma le_regBoundaryDist_of_mem_sdiff_boundaryStrip {s : Set X} {r h : ℝ} (hh : 0 ≤ h)
    {x : X} (hx : x ∈ s \ boundaryStrip s r) : r ≤ regBoundaryDist s h x :=
  (le_add_of_nonneg_left hh).trans
    (add_le_add_right (le_boundaryDist_of_mem_sdiff_boundaryStrip hx) h)

/-- **Strip widening inclusion**: if $h \le D' - D$, then $S_{D + h}(s) \subseteq S_{D'}(s)$. -/
theorem boundaryStrip_add_subset (s : Set X) {D D' h : ℝ} (hh : h ≤ D' - D) :
    boundaryStrip s (D + h) ⊆ boundaryStrip s D' := boundaryStrip_mono_right s (by linarith)

/-- **Strict closed-collar strip widening**: if $h < D' - D$, then
$\overline{S_{D + h}(s)} \cap s \subseteq S_{D'}(s)$. -/
theorem closure_boundaryStrip_inter_subset (s : Set X) {D D' h : ℝ} (hh : h < D' - D) :
    closure (boundaryStrip s (D + h)) ∩ s ⊆ boundaryStrip s D' := fun _ ⟨hxcl, hxs⟩ ↦ by
  have hcl : closure (boundaryStrip s (D + h)) ⊆ {y : X | boundaryDist s y ≤ D + h} :=
    closure_minimal (fun _ hy ↦ (mem_boundaryStrip_iff.mp hy).2.le)
      (isClosed_le (continuous_boundaryDist s) continuous_const)
  exact mem_boundaryStrip_iff.mpr ⟨hxs, (hcl hxcl).trans_lt (by linarith)⟩
end PseudoMetric

/-- On a real seminormed space $E$, $\delta_\Omega(x) = \mathrm{infDist}(x, \partial\Omega)$
for $\Omega \neq E$ and $x \in \Omega$. -/
theorem boundaryDist_eq_infDist_frontier {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : Ω ≠ Set.univ) {x : E} (hx : x ∈ Ω) :
    boundaryDist Ω x = infDist x (frontier Ω) := infDist_compl_eq_infDist_frontier hΩ hx

/-- On any bounded subset $s$ of a real normed space $E$, $\delta_s(x) \le \mathrm{diam}(s)$
for all $x \in s$. -/
theorem boundaryDist_le_diam_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsBounded s) {x : E} (hx : x ∈ s) : boundaryDist s x ≤ diam s := by
  by_cases hsub : Subsingleton E
  · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    rw [huniv, boundaryDist_univ]; exact diam_nonneg
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht_pos : 0 < (diam s + ε) / ‖v‖ :=
      div_pos (add_pos_of_nonneg_of_pos diam_nonneg hε) (norm_pos_iff.mpr hv)
    have hxz : dist x (x + ((diam s + ε) / ‖v‖) • v) = diam s + ε := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    exact (boundaryDist_le_dist_of_notMem fun hzs ↦ by
      linarith [dist_le_diam_of_mem hs hx hzs]).trans_eq hxz

/-! ### Section 2: Weighted power comparisons on domains and strips -/

section WeightedPowers
variable {X : Type*} [PseudoMetricSpace X]

lemma boundaryDist_rpow_le_regBoundaryDist_rpow (s : Set X) {h p : ℝ} (hh : 0 ≤ h)
    (hp : 0 ≤ p) (x : X) : boundaryDist s x ^ p ≤ regBoundaryDist s h x ^ p :=
  Real.rpow_le_rpow (boundaryDist_nonneg s x) (boundaryDist_le_regBoundaryDist_of_nonneg s hh x) hp

lemma regBoundaryDist_rpow_le_boundaryDist_rpow {s : Set X} {h p : ℝ} {x : X}
    (hd : 0 < boundaryDist s x) (hh : 0 ≤ h) (hp : p ≤ 0) :
    regBoundaryDist s h x ^ p ≤ boundaryDist s x ^ p :=
  Real.rpow_le_rpow_of_nonpos hd (boundaryDist_le_regBoundaryDist_of_nonneg s hh x) hp

lemma regBoundaryDist_rpow_le_boundaryDist_rpow_of_isOpen {s : Set X} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {h p : ℝ} (hh : 0 ≤ h) (hp : p ≤ 0) {x : X} (hx : x ∈ s) :
    regBoundaryDist s h x ^ p ≤ boundaryDist s x ^ p :=
  regBoundaryDist_rpow_le_boundaryDist_rpow (boundaryDist_pos_of_isOpen hs hne hx) hh hp

lemma regBoundaryDist_rpow_le_rpow_of_nonpos (s : Set X) {h p : ℝ} (hh : 0 < h) (hp : p ≤ 0)
    (x : X) : regBoundaryDist s h x ^ p ≤ h ^ p :=
  Real.rpow_le_rpow_of_nonpos hh (le_regBoundaryDist s h x) hp

/-- **Exponent-shifting bound**: for $h > 0$, $b \ge 0$, and $a \in \mathbb{R}$,
$\widetilde{\delta}_{s, h}(x)^{a - b} \le h^{-b} \widetilde{\delta}_{s, h}(x)^a$. -/
theorem regBoundaryDist_rpow_sub_le (s : Set X) {h a b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (x : X) :
    regBoundaryDist s h x ^ (a - b) ≤ h ^ (-b) * regBoundaryDist s h x ^ a := by
  have hpos : 0 < regBoundaryDist s h x := regBoundaryDist_pos_of_pos s hh x
  rw [sub_eq_neg_add, Real.rpow_add hpos]
  exact mul_le_mul_of_nonneg_right
    (regBoundaryDist_rpow_le_rpow_of_nonpos s hh (neg_nonpos.mpr hb) x)
    (Real.rpow_nonneg hpos.le a)

lemma regBoundaryDist_rpow_neg_half_sub_le (s : Set X) {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (x : X) : regBoundaryDist s h x ^ (-(1 / 2 : ℝ) - ε) ≤
      h ^ (-ε) * regBoundaryDist s h x ^ (-(1 / 2 : ℝ)) :=
  regBoundaryDist_rpow_sub_le s hh hε x

lemma regBoundaryDist_rpow_neg_half_le (s : Set X) {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (x : X) : regBoundaryDist s h x ^ (-(1 / 2 : ℝ)) ≤
      h ^ (-ε) * regBoundaryDist s h x ^ (-(1 / 2 : ℝ) + ε) := by
  simpa only [add_sub_cancel_right] using
    regBoundaryDist_rpow_sub_le s (a := -(1 / 2 : ℝ) + ε) hh hε x

lemma boundaryDist_rpow_le_of_mem_boundaryStrip {s : Set X} {r a : ℝ} {x : X}
    (hx : x ∈ boundaryStrip s r) (ha : 0 ≤ a) : boundaryDist s x ^ a ≤ r ^ a :=
  Real.rpow_le_rpow (boundaryDist_nonneg s x) (mem_boundaryStrip_iff.mp hx).2.le ha

lemma regBoundaryDist_rpow_le_of_mem_boundaryStrip {s : Set X} {c h a : ℝ} (hh : 0 ≤ h)
    {x : X} (hx : x ∈ boundaryStrip s (c * h)) (ha : 0 ≤ a) :
    regBoundaryDist s h x ^ a ≤ ((c + 1) * h) ^ a :=
  Real.rpow_le_rpow (regBoundaryDist_nonneg_of_nonneg s hh x)
    (regBoundaryDist_le_of_mem_boundaryStrip hx) ha

lemma rpow_le_regBoundaryDist_rpow_of_mem_sdiff_boundaryStrip {s : Set X} {r h a : ℝ}
    (hr : 0 ≤ r) (hh : 0 ≤ h) {x : X} (hx : x ∈ s \ boundaryStrip s r) (ha : 0 ≤ a) :
    r ^ a ≤ regBoundaryDist s h x ^ a :=
  Real.rpow_le_rpow hr (le_regBoundaryDist_of_mem_sdiff_boundaryStrip hh hx) ha

lemma regBoundaryDist_rpow_le_of_mem_sdiff_boundaryStrip {s : Set X} {r h a : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) {x : X} (hx : x ∈ s \ boundaryStrip s r) (ha : a ≤ 0) :
    regBoundaryDist s h x ^ a ≤ r ^ a :=
  Real.rpow_le_rpow_of_nonpos hr (le_regBoundaryDist_of_mem_sdiff_boundaryStrip hh hx) ha

lemma regBoundaryDist_rpow_le_add_diam_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsBounded s) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p)
    {x : E} (hx : x ∈ s) : regBoundaryDist s h x ^ p ≤ (h + diam s) ^ p :=
  Real.rpow_le_rpow (regBoundaryDist_nonneg_of_nonneg s hh x)
    (add_le_add_right (boundaryDist_le_diam_of_isBounded hs hx) h) hp
end WeightedPowers

end Metric

/-! ### Section 3: Weighted L² multiplication and strip-duality operator bounds -/

namespace MeasureTheory
open Metric Set
open scoped ENNReal

section WeightedLpOps
variable {α F : Type*} [MeasurableSpace α]

section NormedF
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise multiplication on `Lp F p ν` by $w \in L^\infty(\nu)$ as a bounded linear
operator `Lp F p ν →L[ℝ] Lp F p ν`. -/
def lpWeightedMul (ν : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : α → ℝ}
    (hw : MemLp w ∞ ν) : Lp F p ν →L[ℝ] Lp F p ν :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).holderL ν ∞ p p (hw.toLp w)

section WeightedMul
variable {ν : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : α → ℝ} (hw : MemLp w ∞ ν)

lemma lpWeightedMul_ae (f : Lp F p ν) :
    lpWeightedMul ν p hw f =ᵐ[ν] fun x ↦ w x • f x := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).coeFn_holder
    (r := p) (hw.toLp w) f
  filter_upwards [h1, hw.coeFn_toLp] with x hx hwx; simpa [lpWeightedMul, hwx] using hx

/-- Norm bound `‖lpWeightedMul ν p hw f‖ ≤ M * ‖f‖` when $|w| \le M$ $\nu$-a.e. -/
theorem norm_lpWeightedMul_apply_le_of_ae_abs_le {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ᵐ x ∂ν, |w x| ≤ M) (f : Lp F p ν) : ‖lpWeightedMul ν p hw f‖ ≤ M * ‖f‖ := by
  have hsmul : ∀ᵐ x ∂ν, ‖lpWeightedMul ν p hw f x‖ ≤ ‖(M • f : Lp F p ν) x‖ := by
    filter_upwards [lpWeightedMul_ae hw f, hwM, Lp.coeFn_smul M f] with x hx hwx hsm
    rw [hx, norm_smul, Real.norm_eq_abs, hsm, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hwx (norm_nonneg _)
  exact (Lp.norm_le_norm_of_ae_le hsmul).trans_eq
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM])

/-- Operator-norm bound `‖lpWeightedMul ν p hw‖ ≤ M` when $|w| \le M$ $\nu$-a.e. -/
theorem norm_lpWeightedMul_le_of_ae_abs_le {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ᵐ x ∂ν, |w x| ≤ M) : ‖lpWeightedMul (F := F) ν p hw‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (norm_lpWeightedMul_apply_le_of_ae_abs_le hw hM hwM)
end WeightedMul

private lemma memLp_smul_of_ae_abs_le {ν : Measure α} {p : ℝ≥0∞} {w : α → ℝ} {f : α → F}
    (hw : AEStronglyMeasurable w ν) {M : ℝ} (hwM : ∀ᵐ x ∂ν, |w x| ≤ M) (hf : MemLp f p ν) :
    MemLp (fun x ↦ w x • f x) p ν := (memLp_top_of_bound hw M hwM).smul hf

/-- Weighted $L^2$ integral bound: if $|w| \le M$ $\nu$-a.e. ($M \ge 0$), then
$\int \|w(x) \cdot f(x)\|^2\,d\nu \le M^2 \|f\|_{L^2(\nu)}^2$. -/
theorem integral_norm_smul_sq_le_of_ae_abs_le {ν : Measure α} {w : α → ℝ}
    (hw : AEStronglyMeasurable w ν) {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ᵐ x ∂ν, |w x| ≤ M)
    (f : Lp F 2 ν) : ∫ x, ‖w x • f x‖ ^ 2 ∂ν ≤ M ^ 2 * ‖f‖ ^ 2 := by
  have hle : ∀ᵐ x ∂ν, ‖w x • f x‖ ^ 2 ≤ M ^ 2 * ‖f x‖ ^ 2 :=
    hwM.mono fun x hwx ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (w x)]) hwx) (sq_nonneg _)
  calc ∫ x, ‖w x • f x‖ ^ 2 ∂ν
      ≤ ∫ x, M ^ 2 * ‖f x‖ ^ 2 ∂ν := integral_mono_ae
        ((memLp_smul_of_ae_abs_le hw hwM (Lp.memLp f)).integrable_norm_pow two_ne_zero)
        (((Lp.memLp f).integrable_norm_pow two_ne_zero).const_mul (M ^ 2)) hle
    _ = M ^ 2 * ‖f‖ ^ 2 := by rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
end NormedF

/-- Weighted product integrability in $L^2(\nu)$ under an a.e. $L^\infty$ bound on $w$. -/
lemma integrable_weighted_mul {ν : Measure α} {w : α → ℝ}
    (hw : AEStronglyMeasurable w ν) {M : ℝ} (hwM : ∀ᵐ x ∂ν, |w x| ≤ M) (f g : Lp ℝ 2 ν) :
    Integrable (fun x ↦ w x * f x * g x) ν :=
  (memLp_smul_of_ae_abs_le hw hwM (Lp.memLp f)).integrable_mul (Lp.memLp g)

/-- **Weighted $L^2$ Cauchy--Schwarz inequality**: if $|w| \le M$ $\nu$-a.e. ($M \ge 0$), then
$|\int w(x) f(x) g(x)\,d\nu| \le M \|f\|_{L^2(\nu)} \|g\|_{L^2(\nu)}$. -/
theorem abs_integral_weighted_mul_le {ν : Measure α} {w : α → ℝ}
    (hw : AEStronglyMeasurable w ν) {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ᵐ x ∂ν, |w x| ≤ M)
    (f g : Lp ℝ 2 ν) : |∫ x, w x * f x * g x ∂ν| ≤ M * ‖f‖ * ‖g‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_smul_of_ae_abs_le hw hwM (Lp.memLp f)) (Lp.memLp g)
  have hwf : ∫ x, (w x * f x) ^ 2 ∂ν ≤ M ^ 2 * ‖f‖ ^ 2 := by
    simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs] using
      integral_norm_smul_sq_le_of_ae_abs_le hw hM hwM f
  have hg : ∫ x, g x ^ 2 ∂ν = ‖g‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq g
  rw [hg] at hcs
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt
    (hcs.trans ((mul_le_mul_of_nonneg_right hwf (sq_nonneg _)).trans_eq (by ring)))).trans_eq
    (Real.sqrt_sq (by positivity)))
end WeightedLpOps

section WeightedDuality
variable {α X : Type*} [MeasurableSpace α] {ν : Measure α}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

lemma abs_integral_weighted_mul_le_of_eq (ι : X →L[ℝ] Lp ℝ 2 ν) (f₁ w v : α → ℝ)
    (hf₁ : MemLp f₁ 2 ν) (hv_eq : v =ᵐ[ν] fun x ↦ f₁ x * w x)
    (hw_mem : ∀ z : X, MemLp (fun x ↦ w x * ι z x) 2 ν) {C_w : ℝ}
    (hw_bd : ∀ z : X, √(∫ x, (w x * ι z x) ^ 2 ∂ν) ≤ C_w * ‖z‖) (z : X) :
    |∫ x, v x * ι z x ∂ν| ≤ C_w * √(∫ x, f₁ x ^ 2 ∂ν) * ‖z‖ := by
  have heq : ∫ x, v x * ι z x ∂ν = ∫ x, f₁ x * (w x * ι z x) ∂ν :=
    integral_congr_ae (hv_eq.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_assoc])
  have hsqrt : |∫ x, f₁ x * (w x * ι z x) ∂ν| ≤
      √(∫ x, f₁ x ^ 2 ∂ν) * √(∫ x, (w x * ι z x) ^ 2 ∂ν) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf₁ (hw_mem z))
  calc |∫ x, v x * ι z x ∂ν| = |∫ x, f₁ x * (w x * ι z x) ∂ν| := by rw [heq]
    _ ≤ √(∫ x, f₁ x ^ 2 ∂ν) * √(∫ x, (w x * ι z x) ^ 2 ∂ν) := hsqrt
    _ ≤ √(∫ x, f₁ x ^ 2 ∂ν) * (C_w * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hw_bd z) (Real.sqrt_nonneg _)
    _ = C_w * √(∫ x, f₁ x ^ 2 ∂ν) * ‖z‖ := by ring

section WeightedDual
variable (ι : X →L[ℝ] Lp ℝ 2 ν) (f₁ w v : α → ℝ) (hf₁ : MemLp f₁ 2 ν)
  (hv_eq : v =ᵐ[ν] fun x ↦ f₁ x * w x)
  (hw_mem : ∀ z : X, MemLp (fun x ↦ w x * ι z x) 2 ν) {C_w : ℝ}
  (hw_bd : ∀ z : X, √(∫ x, (w x * ι z x) ^ 2 ∂ν) ≤ C_w * ‖z‖)

/-- **Weighted $L^2$-duality functional**: given $\iota : X \to L^2(\nu)$ with
$\|w \cdot \iota z\|_{L^2(\nu)} \le C_w \|z\|_X$ and $v = f_1 w$ $\nu$-a.e. ($f_1 \in L^2(\nu)$),
$z \mapsto \int v(x) (\iota z)(x)\,d\nu$ belongs to `StrongDual ℝ X`. -/
def weightedDualFunctional : StrongDual ℝ X :=
  have hint (z : X) : Integrable (fun x ↦ v x * ι z x) ν :=
    (hf₁.integrable_mul (hw_mem z)).congr (hv_eq.symm.mono fun x hx ↦ by
      dsimp only at hx; rw [Pi.mul_apply, ← mul_assoc, hx])
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∫ x, v x * ι z x ∂ν
      map_add' := fun z₁ z₂ ↦ by
        rw [← integral_add (hint z₁) (hint z₂)]
        have hadd : (ι (z₁ + z₂) : α → ℝ) =ᵐ[ν] fun x ↦ ι z₁ x + ι z₂ x := by
          rw [map_add]; exact Lp.coeFn_add (ι z₁) (ι z₂)
        exact integral_congr_ae (hadd.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_add])
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        have hsm : (ι (c • z) : α → ℝ) =ᵐ[ν] fun x ↦ c * ι z x := by
          rw [map_smul]; exact Lp.coeFn_smul c (ι z)
        exact integral_congr_ae (hsm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring) }
    (C_w * √(∫ x, f₁ x ^ 2 ∂ν)) fun z ↦ (Real.norm_eq_abs _).trans_le
      (abs_integral_weighted_mul_le_of_eq ι f₁ w v hf₁ hv_eq hw_mem hw_bd z)

@[simp] lemma weightedDualFunctional_apply (z : X) :
    weightedDualFunctional ι f₁ w v hf₁ hv_eq hw_mem hw_bd z = ∫ x, v x * ι z x ∂ν := rfl

/-- Dual-norm estimate for `MeasureTheory.weightedDualFunctional`. -/
theorem norm_weightedDualFunctional_le (hCw : 0 ≤ C_w) :
    ‖weightedDualFunctional ι f₁ w v hf₁ hv_eq hw_mem hw_bd‖ ≤ C_w * √(∫ x, f₁ x ^ 2 ∂ν) :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCw (Real.sqrt_nonneg _)) fun z ↦ by
    rw [weightedDualFunctional_apply, Real.norm_eq_abs]
    exact abs_integral_weighted_mul_le_of_eq ι f₁ w v hf₁ hv_eq hw_mem hw_bd z
end WeightedDual

section WeightedInvDual
variable (ι : X →L[ℝ] Lp ℝ 2 ν) (w v : α → ℝ) (hv_zero : ∀ᵐ x ∂ν, w x = 0 → v x = 0)
  (hinv_mem : MemLp (fun x ↦ (w x)⁻¹ * v x) 2 ν)
  (hw_mem : ∀ z : X, MemLp (fun x ↦ w x * ι z x) 2 ν) {C_w : ℝ}
  (hw_bd : ∀ z : X, √(∫ x, (w x * ι z x) ^ 2 ∂ν) ≤ C_w * ‖z‖)

/-- Inverse-weight specialization of `MeasureTheory.weightedDualFunctional` when
$w^{-1} v \in L^2(\nu)$ and $v = 0$ a.e. on $\{w = 0\}$. -/
def weightedInvDualFunctional : StrongDual ℝ X :=
  weightedDualFunctional ι (fun x ↦ (w x)⁻¹ * v x) w v hinv_mem
    (hv_zero.mono fun x hx ↦ by
      dsimp only; by_cases hwx : w x = 0
      · rw [hx hwx, hwx, mul_zero]
      · rw [mul_right_comm, inv_mul_cancel₀ hwx, one_mul]) hw_mem hw_bd

@[simp] lemma weightedInvDualFunctional_apply (z : X) :
    weightedInvDualFunctional ι w v hv_zero hinv_mem hw_mem hw_bd z =
      ∫ x, v x * ι z x ∂ν := rfl

/-- Dual-norm estimate for `MeasureTheory.weightedInvDualFunctional`. -/
theorem norm_weightedInvDualFunctional_le (hCw : 0 ≤ C_w) :
    ‖weightedInvDualFunctional ι w v hv_zero hinv_mem hw_mem hw_bd‖ ≤
      C_w * √(∫ x, ((w x)⁻¹ * v x) ^ 2 ∂ν) :=
  norm_weightedDualFunctional_le ι (fun x ↦ (w x)⁻¹ * v x) w v hinv_mem _ hw_mem hw_bd hCw
end WeightedInvDual

/-- $L^2$-membership and norm estimate for $w^{-1} v$ when $v \in L^2(\nu)$ vanishes a.e.
outside $S$ and $|w^{-1}| \le M$ a.e. on $S$. -/
lemma memLp_and_sqrt_integral_inv_mul_of_supp {ν : Measure α} {w : α → ℝ} {S : Set α}
    (v : Lp ℝ 2 ν) (hv_supp : ∀ᵐ x ∂ν, x ∉ S → v x = 0)
    (hw_meas : AEStronglyMeasurable w ν) {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ᵐ x ∂ν, x ∈ S → |(w x)⁻¹| ≤ M) :
    MemLp (fun x ↦ (w x)⁻¹ * v x) 2 ν ∧ √(∫ x, ((w x)⁻¹ * v x) ^ 2 ∂ν) ≤ M * ‖v‖ := by
  classical
  have hle_abs : ∀ᵐ x ∂ν, |(w x)⁻¹ * v x| ≤ M * |v x| := by
    filter_upwards [hv_supp, hwM] with x hvx hMx
    by_cases hxS : x ∈ S
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMx hxS) (abs_nonneg _)
    · rw [hvx hxS, mul_zero, abs_zero, mul_zero]
  have hmem : MemLp (fun x ↦ (w x)⁻¹ * v x) 2 ν := ((Lp.memLp v).norm.const_mul M).mono'
    (hw_meas.aemeasurable.inv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (hle_abs.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
  have hint_sq : ∫ x, ((w x)⁻¹ * v x) ^ 2 ∂ν ≤ M ^ 2 * ‖v‖ ^ 2 := by
    have hnorm : ∫ x, v x ^ 2 ∂ν = ‖v‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq v
    calc ∫ x, ((w x)⁻¹ * v x) ^ 2 ∂ν
        ≤ ∫ x, M ^ 2 * v x ^ 2 ∂ν := integral_mono_ae
          (by simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow two_ne_zero)
          (by simpa only [Real.norm_eq_abs, sq_abs] using
            ((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul (M ^ 2))
          (hle_abs.mono fun x hx ↦ by
            simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
      _ = M ^ 2 * ‖v‖ ^ 2 := by rw [integral_const_mul, hnorm]
  exact ⟨hmem, (Real.sqrt_le_sqrt hint_sq).trans_eq
    (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hM (norm_nonneg _))])⟩

section StripDual
variable (ι : X →L[ℝ] Lp ℝ 2 ν) (w : α → ℝ) (S : Set α) (v : Lp ℝ 2 ν)
  (hv_supp : ∀ᵐ x ∂ν, x ∉ S → v x = 0) (hw_ne : ∀ᵐ x ∂ν, x ∈ S → w x ≠ 0)
  (hw_meas : AEStronglyMeasurable w ν) (M : ℝ) (hM : 0 ≤ M)
  (hwM : ∀ᵐ x ∂ν, x ∈ S → |(w x)⁻¹| ≤ M)
  (hw_mem : ∀ z : X, MemLp (fun x ↦ w x * ι z x) 2 ν) {C_w : ℝ}
  (hw_bd : ∀ z : X, √(∫ x, (w x * ι z x) ^ 2 ∂ν) ≤ C_w * ‖z‖)

/-- **Strip-supported Cauchy--Schwarz duality bound**: for $v \in L^2(\nu)$ vanishing a.e. outside
$S \subseteq \alpha$ where $w \neq 0$ and $|w^{-1}| \le M$, and $\iota : X \to L^2(\nu)$ with
$\|w \cdot \iota z\|_{L^2(\nu)} \le C_w \|z\|_X$, $z \mapsto \int v (\iota z)\,d\nu$ lies in
`StrongDual ℝ X`. -/
def stripDualFunctional : StrongDual ℝ X :=
  weightedInvDualFunctional ι w v
    (by filter_upwards [hv_supp, hw_ne] with _ hvx hwx hw0; exact hvx fun hxS ↦ hwx hxS hw0)
    (memLp_and_sqrt_integral_inv_mul_of_supp v hv_supp hw_meas hM hwM).1 hw_mem hw_bd

@[simp] lemma stripDualFunctional_apply (z : X) :
    stripDualFunctional ι w S v hv_supp hw_ne hw_meas M hM hwM hw_mem hw_bd z =
      ∫ x, v x * ι z x ∂ν := rfl

/-- **Dual-norm estimate for strip-supported functionals**:
$\|\ell\|_{X^*} \le C_w M \|v\|_{L^2(\nu)}$. -/
theorem norm_stripDualFunctional_le (hCw : 0 ≤ C_w) :
    ‖stripDualFunctional ι w S v hv_supp hw_ne hw_meas M hM hwM hw_mem hw_bd‖ ≤
      C_w * M * ‖v‖ :=
  (norm_weightedInvDualFunctional_le ι w v _ _ hw_mem hw_bd hCw).trans
    ((mul_le_mul_of_nonneg_left
      (memLp_and_sqrt_integral_inv_mul_of_supp v hv_supp hw_meas hM hwM).2 hCw).trans_eq
      (mul_assoc _ _ _).symm)
end StripDual

end WeightedDuality

section DomainStripDuality
variable {E X : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

lemma ae_boundaryDist_le_of_notMem_boundaryStrip {μ : Measure E} {Ω : Set E} {h : ℝ}
    {v : E → ℝ} (hv : ∀ᵐ x ∂(μ.restrict Ω), x ∉ boundaryStrip Ω h → v x = 0) :
    ∀ᵐ x ∂(μ.restrict Ω), v x ≠ 0 → boundaryDist Ω x ≤ h :=
  hv.mono fun _ hx hne ↦ (mem_boundaryStrip_iff.mp (by_contra fun hn ↦ hne (hx hn))).2.le

section OpensMeasurable
variable [OpensMeasurableSpace E] {μ : Measure E} {Ω : Set E}

section StripBoundaryDistDual
variable (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) (ι : X →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
  {ε h C_w : ℝ} (hε : ε ≤ 1 / 2) (hh : 0 < h)
  (hw_mem : ∀ z : X,
    MemLp (fun x ↦ boundaryDist Ω x ^ (-(1 / 2 - ε)) * ι z x) 2 (μ.restrict Ω))
  (hw_bd : ∀ z : X, √(∫ x in Ω,
    (boundaryDist Ω x ^ (-(1 / 2 - ε)) * ι z x) ^ 2 ∂μ) ≤ C_w * ‖z‖)
  (v : Lp ℝ 2 (μ.restrict Ω))
  (hv_supp : ∀ᵐ x ∂(μ.restrict Ω), v x ≠ 0 → boundaryDist Ω x ≤ h)

/-- **Boundary-distance strip-duality bound**: on an open proper set $\Omega \subsetneq E$, if
$\|\delta_\Omega^{-(1/2 - \varepsilon)} \iota z\|_{L^2(\Omega)} \le C_w \|z\|_X$ ($\varepsilon \le
1/2$) and $\delta_\Omega \le h$ a.e. on $\{v \neq 0\}$, then $z \mapsto \int_\Omega v\,(\iota z)
\,d\mu$ lies in `StrongDual ℝ X` with norm $\le C_w h^{1/2 - \varepsilon} \|v\|_{L^2(\Omega)}$. -/
def stripBoundaryDistDualFunctional : StrongDual ℝ X :=
  stripDualFunctional ι (fun x ↦ boundaryDist Ω x ^ (-(1 / 2 - ε)))
    {y ∈ Ω | boundaryDist Ω y ≤ h} v
    (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet, hv_supp] with _ hxΩ hvx hnx
      exact by_contra fun hne0 ↦ hnx ⟨hxΩ, hvx hne0⟩)
    (ae_of_all _ fun _ hx ↦
      (Real.rpow_pos_of_pos (boundaryDist_pos_of_isOpen hΩ hne hx.1) _).ne')
    (measurable_boundaryDist_rpow Ω (-(1 / 2 - ε))).aestronglyMeasurable
    (h ^ (1 / 2 - ε)) (Real.rpow_nonneg hh.le _)
    (ae_of_all _ fun x hx ↦ by
      rw [← Real.rpow_neg (boundaryDist_nonneg Ω x), neg_neg,
        abs_of_nonneg (Real.rpow_nonneg (boundaryDist_nonneg Ω x) _)]
      exact Real.rpow_le_rpow (boundaryDist_nonneg Ω x) hx.2 (sub_nonneg.mpr hε))
    hw_mem hw_bd

@[simp] lemma stripBoundaryDistDualFunctional_apply (z : X) :
    stripBoundaryDistDualFunctional hΩ hne ι hε hh hw_mem hw_bd v hv_supp z =
      ∫ x in Ω, v x * ι z x ∂μ := rfl

/-- Dual-norm estimate for `MeasureTheory.stripBoundaryDistDualFunctional`. -/
theorem norm_stripBoundaryDistDualFunctional_le (hCw : 0 ≤ C_w) :
    ‖stripBoundaryDistDualFunctional hΩ hne ι hε hh hw_mem hw_bd v hv_supp‖ ≤
      C_w * h ^ (1 / 2 - ε) * ‖v‖ :=
  norm_stripDualFunctional_le ι (fun x ↦ boundaryDist Ω x ^ (-(1 / 2 - ε)))
    {y ∈ Ω | boundaryDist Ω y ≤ h} v _ _ _ (h ^ (1 / 2 - ε))
    (Real.rpow_nonneg hh.le _) _ hw_mem hw_bd hCw
end StripBoundaryDistDual

/-- Exponent-shifting helper in $L^2(\Omega, \mu)$ for regularized boundary distances: for
$h > 0$ and $b \ge 0$, $\|\widetilde{\delta}_{\Omega, h}^a f\|_{L^2(\Omega)} \le C_w$ implies
$\|\widetilde{\delta}_{\Omega, h}^{a - b} f\|_{L^2(\Omega)} \le h^{-b} C_w$. -/
theorem memLp_and_sqrt_integral_sq_regBoundaryDist_rpow_sub_le {h a b C_w : ℝ} (hh : 0 < h)
    (hb : 0 ≤ b) {f : E → ℝ}
    (hf : MemLp (fun x ↦ regBoundaryDist Ω h x ^ a * f x) 2 (μ.restrict Ω))
    (hbd : √(∫ x in Ω, (regBoundaryDist Ω h x ^ a * f x) ^ 2 ∂μ) ≤ C_w) :
    MemLp (fun x ↦ regBoundaryDist Ω h x ^ (a - b) * f x) 2 (μ.restrict Ω) ∧
      √(∫ x in Ω, (regBoundaryDist Ω h x ^ (a - b) * f x) ^ 2 ∂μ) ≤ h ^ (-b) * C_w := by
  have hb_meas := (measurable_regBoundaryDist_rpow Ω h (-b)).aestronglyMeasurable
    (μ := μ.restrict Ω)
  have hb_bd : ∀ᵐ x ∂(μ.restrict Ω), |regBoundaryDist Ω h x ^ (-b)| ≤ h ^ (-b) :=
    ae_of_all _ fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (regBoundaryDist_nonneg_of_nonneg Ω hh.le x) _)]
      exact regBoundaryDist_rpow_le_rpow_of_nonpos Ω hh (neg_nonpos.mpr hb) x
  have hrew (x : E) : regBoundaryDist Ω h x ^ (a - b) * f x =
      regBoundaryDist Ω h x ^ (-b) * (regBoundaryDist Ω h x ^ a * f x) := by
    rw [← mul_assoc, ← Real.rpow_add (regBoundaryDist_pos_of_pos Ω hh x), neg_add_eq_sub]
  simp_rw [hrew]
  have hM : 0 ≤ h ^ (-b) := Real.rpow_nonneg hh.le _
  have hsq : ∫ x in Ω, (regBoundaryDist Ω h x ^ (-b) *
      (regBoundaryDist Ω h x ^ a * f x)) ^ 2 ∂μ ≤ (h ^ (-b)) ^ 2 * ‖hf.toLp _‖ ^ 2 := by
    refine (integral_congr_ae ?_).trans_le
      (integral_norm_smul_sq_le_of_ae_abs_le hb_meas hM hb_bd (hf.toLp _))
    filter_upwards [hf.coeFn_toLp] with x hx
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, hx]
  have hnorm_le : ‖hf.toLp _‖ ≤ C_w := by
    have hsq' :
        ‖hf.toLp _‖ ^ 2 = ∫ x in Ω, (regBoundaryDist Ω h x ^ a * f x) ^ 2 ∂μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hf.norm_toLp_sq
    rw [← Real.sqrt_sq (norm_nonneg (hf.toLp _)), hsq']; exact hbd
  exact ⟨memLp_smul_of_ae_abs_le hb_meas hb_bd hf, ((Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hM (norm_nonneg _))])).trans
    (mul_le_mul_of_nonneg_left hnorm_le hM)⟩

lemma memLp_regBoundaryDist_rpow_mul_of_nonpos {h p : ℝ} (hh : 0 < h) (hp : p ≤ 0)
    {v : E → ℝ} (hv : MemLp v 2 (μ.restrict Ω)) :
    MemLp (fun x ↦ regBoundaryDist Ω h x ^ p * v x) 2 (μ.restrict Ω) :=
  memLp_smul_of_ae_abs_le (measurable_regBoundaryDist_rpow Ω h p).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (regBoundaryDist_nonneg_of_nonneg Ω hh.le x) _)]
      exact regBoundaryDist_rpow_le_rpow_of_nonpos Ω hh hp x) hv
end OpensMeasurable

section RegBoundaryDistDual
variable {μ : Measure E} {Ω : Set E} (ι : X →L[ℝ] Lp ℝ 2 (μ.restrict Ω)) {h p C_w : ℝ}
  (hh : 0 < h) (v : E → ℝ)
  (hv_mem : MemLp (fun x ↦ regBoundaryDist Ω h x ^ p * v x) 2 (μ.restrict Ω))
  (hw_mem : ∀ z : X, MemLp (fun x ↦ regBoundaryDist Ω h x ^ p * ι z x) 2 (μ.restrict Ω))
  (hw_bd :
    ∀ z : X, √(∫ x in Ω, (regBoundaryDist Ω h x ^ p * ι z x) ^ 2 ∂μ) ≤ C_w * ‖z‖)

/-- **Regularized-distance weighted $L^2$-duality functional**: for $h > 0$, $p \in \mathbb{R}$,
$\|\widetilde{\delta}_{\Omega, h}^p \iota z\|_{L^2(\Omega)} \le C_w \|z\|_X$, and
$\widetilde{\delta}_{\Omega, h}^p v \in L^2(\Omega)$,
$z \mapsto \int_\Omega \widetilde{\delta}_{\Omega, h}(x)^{2p} v(x) (\iota z)(x)\,d\mu$ lies in
`StrongDual ℝ X`. -/
def regBoundaryDistDualFunctional : StrongDual ℝ X :=
  weightedDualFunctional ι (fun x ↦ regBoundaryDist Ω h x ^ p * v x)
    (fun x ↦ regBoundaryDist Ω h x ^ p) (fun x ↦ regBoundaryDist Ω h x ^ (2 * p) * v x)
    hv_mem (ae_of_all _ fun x ↦ by
      dsimp only; rw [two_mul, Real.rpow_add (regBoundaryDist_pos_of_pos Ω hh x)]; ring)
    hw_mem hw_bd

@[simp] lemma regBoundaryDistDualFunctional_apply (z : X) :
    regBoundaryDistDualFunctional ι hh v hv_mem hw_mem hw_bd z =
      ∫ x in Ω, (regBoundaryDist Ω h x ^ (2 * p) * v x) * ι z x ∂μ := rfl

/-- Dual-norm estimate for `MeasureTheory.regBoundaryDistDualFunctional`. -/
theorem norm_regBoundaryDistDualFunctional_le (hCw : 0 ≤ C_w) :
    ‖regBoundaryDistDualFunctional ι hh v hv_mem hw_mem hw_bd‖ ≤
      C_w * √(∫ x in Ω, (regBoundaryDist Ω h x ^ p * v x) ^ 2 ∂μ) :=
  norm_weightedDualFunctional_le ι (fun x ↦ regBoundaryDist Ω h x ^ p * v x)
    (fun x ↦ regBoundaryDist Ω h x ^ p) (fun x ↦ regBoundaryDist Ω h x ^ (2 * p) * v x)
    hv_mem _ hw_mem hw_bd hCw
end RegBoundaryDistDual

end DomainStripDuality
end MeasureTheory

/-! ### Section 4: Concrete nontrivial witnesses and strip-widening counterexamples -/

namespace Metric
open PaperLib Set TauCeti

private lemma abs_fst_sub_le_dist_prodL2 (x z : WithLp 2 (ℝ × ℝ)) :
    |x.fst - z.fst| ≤ dist x z := by
  have h1 : ‖(x - z).fst‖ ^ 2 ≤ ‖(x - z).fst‖ ^ 2 + ‖(x - z).snd‖ ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  rw [← WithLp.prod_norm_sq_eq_of_L2 (x - z), ← dist_eq_norm] at h1
  exact (abs_le_of_sq_le_sq' (by simpa [Real.norm_eq_abs, sq_abs] using h1) dist_nonneg).2

private lemma abs_snd_sub_le_dist_prodL2 (x z : WithLp 2 (ℝ × ℝ)) :
    |x.snd - z.snd| ≤ dist x z := by
  have h1 : ‖(x - z).snd‖ ^ 2 ≤ ‖(x - z).fst‖ ^ 2 + ‖(x - z).snd‖ ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  rw [← WithLp.prod_norm_sq_eq_of_L2 (x - z), ← dist_eq_norm] at h1
  exact (abs_le_of_sq_le_sq' (by simpa [Real.norm_eq_abs, sq_abs] using h1) dist_nonneg).2

/-- **Boundary distance on the open unit square $(0, 1)^2$**:
$\delta_{(0,1)^2}(x) = \min(\min(x_1, 1 - x_1), \min(x_2, 1 - x_2))$. -/
theorem boundaryDist_unitSquareOpens {x : WithLp 2 (ℝ × ℝ)}
    (hx : x ∈ (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) :
    boundaryDist (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) x =
      min (min x.fst (1 - x.fst)) (min x.snd (1 - x.snd)) := by
  rw [unitSquareOpens_coe, mem_openRect_iff] at hx
  rcases hx with ⟨hx0, hx1, hy0, hy1⟩
  have hfst (a : ℝ) : dist x (WithLp.toLp 2 (a, x.snd)) = |x.fst - a| := by
    rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hsnd (b : ℝ) : dist x (WithLp.toLp 2 (x.fst, b)) = |x.snd - b| := by
    rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  refine le_antisymm (le_min (le_min ?_ ?_) (le_min ?_ ?_)) ?_
  · exact (boundaryDist_le_dist_of_notMem (by simp [unitSquareOpens_coe, mem_openRect_iff] :
      WithLp.toLp 2 ((0 : ℝ), x.snd) ∉ (unitSquareOpens : Set _))).trans_eq
      (by rw [hfst, sub_zero, abs_of_pos hx0])
  · exact (boundaryDist_le_dist_of_notMem (by simp [unitSquareOpens_coe, mem_openRect_iff] :
      WithLp.toLp 2 ((1 : ℝ), x.snd) ∉ (unitSquareOpens : Set _))).trans_eq
      (by rw [hfst, abs_sub_comm, abs_of_pos (sub_pos.mpr hx1)])
  · exact (boundaryDist_le_dist_of_notMem (by simp [unitSquareOpens_coe, mem_openRect_iff] :
      WithLp.toLp 2 (x.fst, (0 : ℝ)) ∉ (unitSquareOpens : Set _))).trans_eq
      (by rw [hsnd, sub_zero, abs_of_pos hy0])
  · exact (boundaryDist_le_dist_of_notMem (by simp [unitSquareOpens_coe, mem_openRect_iff] :
      WithLp.toLp 2 (x.fst, (1 : ℝ)) ∉ (unitSquareOpens : Set _))).trans_eq
      (by rw [hsnd, abs_sub_comm, abs_of_pos (sub_pos.mpr hy1)])
  · rw [boundaryDist_def, le_infDist
      ⟨WithLp.toLp 2 (0, 0), by simp [unitSquareOpens_coe, mem_openRect_iff]⟩]
    intro z hz; rw [mem_compl_iff, unitSquareOpens_coe, mem_openRect_iff] at hz; push Not at hz
    obtain ⟨hfx₁, hfx₂⟩ := abs_le.mp (abs_fst_sub_le_dist_prodL2 x z)
    obtain ⟨hfy₁, hfy₂⟩ := abs_le.mp (abs_snd_sub_le_dist_prodL2 x z)
    by_cases h1 : z.fst ≤ 0
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
    · by_cases h2 : 1 ≤ z.fst
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
      · by_cases h3 : z.snd ≤ 0
        · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
        · have h4 : 1 ≤ z.snd := hz (lt_of_not_ge h1) (lt_of_not_ge h2) (lt_of_not_ge h3)
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))

/-- Positive and negative strip-membership witnesses on `PaperLib.unitSquareOpens`. -/
theorem exists_mem_and_notMem_boundaryStrip_unitSquareOpens :
    (∃ x, x ∈ boundaryStrip (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (1 / 2) ∧
        0 < boundaryDist (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) x) ∧
      (∃ x ∈ (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))),
        x ∉ boundaryStrip (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (1 / 2)) := by
  let p₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1 / 4, 1 / 2)
  let p₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1 / 2, 1 / 2)
  have hm1 : p₁ ∈ (unitSquareOpens : Set _) := by
    simp [p₁, unitSquareOpens_coe, mem_openRect_iff]; norm_num
  have hm2 : p₂ ∈ (unitSquareOpens : Set _) := by
    simp [p₂, unitSquareOpens_coe, mem_openRect_iff]; norm_num
  have hd1 : boundaryDist (unitSquareOpens : Set _) p₁ = 1 / 4 := by
    rw [boundaryDist_unitSquareOpens hm1]; norm_num [p₁]
  have hd2 : boundaryDist (unitSquareOpens : Set _) p₂ = 1 / 2 := by
    rw [boundaryDist_unitSquareOpens hm2]; norm_num [p₂]
  refine ⟨⟨p₁, mem_boundaryStrip_iff.mpr ⟨hm1, by linarith⟩, by linarith⟩,
    ⟨p₂, hm2, fun h ↦ by linarith [(mem_boundaryStrip_iff.mp h).2]⟩⟩

/-- Positive and negative strip-membership witnesses on $B(0, 1) \subset \mathbb{R}^2$. -/
theorem exists_mem_and_notMem_boundaryStrip_unitBall :
    (∃ x : EuclideanSpace ℝ (Fin 2),
        x ∈ boundaryStrip (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) ∧
          0 < boundaryDist (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) x) ∧
      (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        x ∉ boundaryStrip (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2)) := by
  let p : EuclideanSpace ℝ (Fin 2) := !₂[3 / 4, 0]
  have hp_norm : ‖p‖ = 3 / 4 := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    congr 1; norm_num [p]
  have hpd : boundaryDist (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) p = 1 / 4 := by
    rw [boundaryDist_unitBall (by linarith), hp_norm]; norm_num
  have h0d : boundaryDist (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 1 := by
    rw [boundaryDist_unitBall (by simp), norm_zero, sub_zero]
  refine ⟨⟨p, mem_boundaryStrip_iff.mpr ⟨by rw [mem_ball_zero_iff, hp_norm]; norm_num,
      by linarith⟩, by linarith⟩,
    ⟨0, mem_ball_self zero_lt_one, fun h ↦ by linarith [(mem_boundaryStrip_iff.mp h).2]⟩⟩

private lemma exists_unitBall_point_boundaryDist_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) :
    ∃ u : E, ‖u‖ = 1 ∧ (1 - r) • u ∈ ball (0 : E) 1 ∧
      boundaryDist (ball (0 : E) 1) ((1 - r) • u) = r := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hx_norm : ‖(1 - r) • u‖ = 1 - r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr_lt), hu, mul_one]
  exact ⟨u, hu, by rw [mem_ball_zero_iff, hx_norm]; linarith,
    by rw [boundaryDist_unitBall (by linarith), hx_norm]; ring⟩

/-- **Sharpness of strip-widening inclusion on open balls**: for $0 < D' < 1$ and $h > D' - D$,
$S_{D + h}(B(0, 1)) \not\subseteq S_{D'}(B(0, 1))$. -/
theorem not_subset_boundaryStrip_ball_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {D D' h : ℝ} (hD'_pos : 0 < D') (hD'_lt : D' < 1)
    (hh : D' - D < h) :
    ¬ (boundaryStrip (ball (0 : E) 1) (D + h) ⊆ boundaryStrip (ball (0 : E) 1) D') := by
  intro hsub
  obtain ⟨u, _, hx_ball, hxd⟩ := exists_unitBall_point_boundaryDist_eq (E := E) hD'_pos hD'_lt
  exact absurd (mem_boundaryStrip_iff.mp
    (hsub (mem_boundaryStrip_iff.mpr ⟨hx_ball, by linarith⟩))).2 (by linarith)

/-- **Explicit counterexample for missing $h < D' - D$ hypothesis** on `PaperLib.unitSquareOpens`:
there exist $0 < D < D'$ and $h > 0$ with $D' - D \le h$ and
$S_{D + h}(\Omega) \not\subseteq S_{D'}(\Omega)$. -/
theorem exists_not_subset_boundaryStrip_of_le :
    ∃ D D' h : ℝ, 0 < D ∧ D < D' ∧ 0 < h ∧ D' - D ≤ h ∧
      ¬ (boundaryStrip (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (D + h) ⊆
          boundaryStrip (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) D') := by
  refine ⟨1 / 8, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    fun hsub ↦ ?_⟩
  let x : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1 / 4, 1 / 2)
  have hm : x ∈ (unitSquareOpens : Set _) := by
    simp [x, unitSquareOpens_coe, mem_openRect_iff]; norm_num
  have hxd : boundaryDist (unitSquareOpens : Set _) x = 1 / 4 := by
    rw [boundaryDist_unitSquareOpens hm]; norm_num [x]
  exact absurd (mem_boundaryStrip_iff.mp
    (hsub (mem_boundaryStrip_iff.mpr ⟨hm, by linarith⟩))).2 (by linarith)

/-- **Closed-collar boundary sharpness**: for $0 < D' < 1$ and all $h \ge D' - D$ (including
equality $h = D' - D$), $\overline{S_{D + h}(B(0, 1))} \cap B(0, 1) \not\subseteq
S_{D'}(B(0, 1))$. -/
theorem not_closure_inter_subset_boundaryStrip_ball_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {D D' h : ℝ} (hD'_pos : 0 < D') (hD'_lt : D' < 1)
    (hh : D' - D ≤ h) :
    ¬ (closure (boundaryStrip (ball (0 : E) 1) (D + h)) ∩ ball (0 : E) 1 ⊆
        boundaryStrip (ball (0 : E) 1) D') := by
  intro hsub
  obtain ⟨u, hu, hx_ball, hxd⟩ := exists_unitBall_point_boundaryDist_eq (E := E) hD'_pos hD'_lt
  have hx_cl : (1 - D') • u ∈ closure (boundaryStrip (ball (0 : E) 1) (D + h)) := by
    rw [Metric.mem_closure_iff]; intro δ hδ
    let r : ℝ := min (δ / 2) (D' / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hD'_pos)
    have hr_lt : r < D' := (min_le_right _ _).trans_lt (half_lt_self hD'_pos)
    have hy_norm : ‖(1 - (D' - r)) • u‖ = 1 - (D' - r) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
    have hy_ball : (1 - (D' - r)) • u ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, hy_norm]; linarith
    have hyd : boundaryDist (ball (0 : E) 1) ((1 - (D' - r)) • u) = D' - r := by
      rw [boundaryDist_unitBall (by linarith), hy_norm]; ring
    refine ⟨(1 - (D' - r)) • u, mem_boundaryStrip_iff.mpr ⟨hy_ball, by linarith⟩, ?_⟩
    rw [dist_eq_norm, ← sub_smul, show 1 - D' - (1 - (D' - r)) = -r by ring,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos, hu, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact absurd (mem_boundaryStrip_iff.mp (hsub ⟨hx_cl, hx_ball⟩)).2 (by linarith)

end Metric

namespace MeasureTheory
open Metric Set

/-- **Active Hilbertian witness of `MeasureTheory.stripDualFunctional`**: on $B(0, 1) \subset
\mathbb{R}^2$ with weight $\widetilde{\delta}_{\Omega, 1/2}^{-1/2}$ and strip $S_{1/2}(\Omega)$,
$v = \mathbf{1}_S \in L^2(\Omega)$ induces a nonzero $\ell \in (L^2(\Omega))^*$ with
$\|\ell\| \le \sqrt{2}\|v\|_{L^2(\Omega)}$. -/
theorem exists_nontrivial_stripDualFunctional_unitBall :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    ∃ (v : Lp ℝ 2 (volume.restrict Ω)) (ℓ : StrongDual ℝ (Lp ℝ 2 (volume.restrict Ω))),
      v ≠ 0 ∧ 0 < ‖ℓ‖ ∧ ‖ℓ‖ ≤ √2 * ‖v‖ ∧ 0 < ℓ v := by
  intro Ω
  let S : Set (EuclideanSpace ℝ (Fin 2)) := boundaryStrip Ω (1 / 2)
  have hS_meas : MeasurableSet S := measurableSet_boundaryStrip isOpen_ball.measurableSet (1 / 2)
  have hS_sub : S ⊆ Ω := boundaryStrip_subset Ω (1 / 2)
  have hS_pos : 0 < (volume.restrict Ω) S := by
    obtain ⟨⟨x, hx, _⟩, _⟩ := exists_mem_and_notMem_boundaryStrip_unitBall
    rw [Measure.restrict_apply hS_meas, inter_eq_left.mpr hS_sub]
    exact (isOpen_ball.boundaryStrip (1 / 2)).measure_pos volume ⟨x, hx⟩
  have hS_ne_top : (volume.restrict Ω) S ≠ ⊤ := by
    rw [Measure.restrict_apply hS_meas, inter_eq_left.mpr hS_sub]
    exact (Metric.isBounded_ball.subset hS_sub).measure_lt_top.ne
  let v : Lp ℝ 2 (volume.restrict Ω) := indicatorConstLp 2 hS_meas hS_ne_top (1 : ℝ)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hpos : 0 < ‖v‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_eq_abs, abs_one,
        one_mul, measureReal_def]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hS_pos.ne' hS_ne_top) _
    rw [h0, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hv_supp : ∀ᵐ x ∂(volume.restrict Ω), x ∉ S → v x = 0 := by
    filter_upwards [indicatorConstLp_coeFn (μ := volume.restrict Ω) (p := 2)
      (hs := hS_meas) (hμs := hS_ne_top) (c := (1 : ℝ))] with x hx hnx
    rw [hx, indicator_of_notMem hnx]
  let w : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ regBoundaryDist Ω (1 / 2) x ^ (-(1 / 2 : ℝ))
  have hw_meas : AEStronglyMeasurable w (volume.restrict Ω) :=
    (measurable_regBoundaryDist_rpow Ω (1 / 2) (-(1 / 2 : ℝ))).aestronglyMeasurable
  have hw_bound : ∀ x, |w x| ≤ √2 := fun x ↦ by
    change |regBoundaryDist Ω (1 / 2) x ^ (-(1 / 2 : ℝ))| ≤ √2
    rw [abs_of_nonneg (Real.rpow_nonneg (regBoundaryDist_nonneg_of_nonneg Ω (by norm_num) x) _)]
    refine (regBoundaryDist_rpow_le_rpow_of_nonpos Ω (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-(1 / 2 : ℝ)) ≤ 0) x).trans_eq ?_
    rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow, ← Real.inv_rpow (by norm_num), one_div,
      inv_inv]
  have hw_ne : ∀ᵐ x ∂(volume.restrict Ω), x ∈ S → w x ≠ 0 := ae_of_all _ fun x _ ↦
    (Real.rpow_pos_of_pos (regBoundaryDist_pos_of_pos Ω (by norm_num) x) _).ne'
  have hwM : ∀ᵐ x ∂(volume.restrict Ω), x ∈ S → |(w x)⁻¹| ≤ 1 :=
    ae_of_all _ fun x hx ↦ by
      change |(regBoundaryDist Ω (1 / 2) x ^ (-(1 / 2 : ℝ)))⁻¹| ≤ 1
      rw [← Real.rpow_neg (regBoundaryDist_nonneg_of_nonneg Ω (by norm_num) x), neg_neg,
        abs_of_nonneg (Real.rpow_nonneg (regBoundaryDist_nonneg_of_nonneg Ω (by norm_num) x) _)]
      exact (regBoundaryDist_rpow_le_of_mem_boundaryStrip (c := 1) (h := 1 / 2) (a := 1 / 2)
        (by norm_num) (by simpa only [S, one_mul] using hx) (by norm_num)).trans_eq (by norm_num)
  let ι := ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict Ω))
  have hw_mem : ∀ z : Lp ℝ 2 (volume.restrict Ω),
      MemLp (fun x ↦ w x * ι z x) 2 (volume.restrict Ω) :=
    fun z ↦ memLp_smul_of_ae_abs_le hw_meas (ae_of_all _ hw_bound) (Lp.memLp z)
  have hw_bd : ∀ z : Lp ℝ 2 (volume.restrict Ω),
      √(∫ x in Ω, (w x * ι z x) ^ 2 ∂volume) ≤ √2 * ‖z‖ := fun z ↦ by
    have hsq : ∫ x in Ω, (w x * ι z x) ^ 2 ∂volume ≤ √2 ^ 2 * ‖z‖ ^ 2 := by
      simpa only [ι, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] using
        integral_norm_smul_sq_le_of_ae_abs_le hw_meas (Real.sqrt_nonneg 2)
          (ae_of_all _ hw_bound) z
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg z))])
  let ℓ := stripDualFunctional ι w S v hv_supp hw_ne hw_meas 1 zero_le_one hwM hw_mem hw_bd
  have hℓv : ℓ v = ‖v‖ ^ 2 := by
    dsimp only [ℓ]; rw [stripDualFunctional_apply]
    simpa only [ι, ContinuousLinearMap.id_apply, ← sq, Real.norm_eq_abs, sq_abs] using
      Lp.integral_norm_sq_eq_norm_sq v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hℓ_pos : 0 < ‖ℓ‖ := by
    by_contra hle
    have h1 := ℓ.le_opNorm v
    rw [hℓv, le_antisymm (not_lt.mp hle) (norm_nonneg _), zero_mul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at h1
    nlinarith [sq_pos_of_pos hv_pos]
  have hℓ_norm : ‖ℓ‖ ≤ √2 * ‖v‖ := by
    simpa only [mul_one] using norm_stripDualFunctional_le ι w S v hv_supp hw_ne hw_meas 1
      zero_le_one hwM hw_mem hw_bd (Real.sqrt_nonneg 2)
  exact ⟨v, ℓ, hv_ne, hℓ_pos, hℓ_norm, by rw [hℓv]; exact sq_pos_of_pos hv_pos⟩

end MeasureTheory
end
