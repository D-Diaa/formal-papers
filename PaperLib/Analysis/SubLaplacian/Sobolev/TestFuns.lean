/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SubLaplacian.Sobolev.ChainRule
public import PaperLib.Analysis.SubLaplacian.Sobolev.WeakForm

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Picone and Caccioppoli Test Functions in $\mathring{S}_X^{1,p}(\Omega)$

This file constructs the explicit nonlinear test functions in
`SubLaplacian.horizSobolevZero` needed for the Picone lower bound / simplicity theorem and
for the $q = p$ and $q > p - 1$ Caccioppoli inequalities, and characterizes weak solutions in
terms of weak supersolutions and subsolutions:

* `SubLaplacian.exists_bounds_on_tsupport_of_continuousOn_pos`.
* `SubLaplacian.horizSobolevZero.piconeTestFun`:
  $\lvert w\rvert^p / (v_{\mathrm{val}} + \varepsilon)^{p-1} \in \mathring{S}_X^{1,p}(\Omega)$.
* `SubLaplacian.horizSobolevZero.caccioppoliPhiPowTestFun`:
  $v_{\mathrm{val}}\varphi^p \in \mathring{S}_X^{1,p}(\Omega)$.
* `SubLaplacian.horizSobolevZero.caccioppoliPowerTestFun`:
  $v_{\mathrm{val}}^{q - p + 1}\varphi^p \in \mathring{S}_X^{1,p}(\Omega)$.
* `SubLaplacian.isWeakPSubLaplaceSol_iff_supersol_and_subsol`.

## Main declarations

* `SubLaplacian.exists_bounds_on_tsupport_of_continuousOn_pos`.
* `SubLaplacian.horizSobolevZero.piconeTestFun`,
  `SubLaplacian.horizSobolevZero.caccioppoliPhiPowTestFun`,
  `SubLaplacian.horizSobolevZero.caccioppoliPowerTestFun`.
* `SubLaplacian.isWeakPSubLaplaceSol_iff_supersol_and_subsol`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

namespace SubLaplacian

section SpecificTestFuns

private def piconeScalarCutoff (p ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t + ε / 2) / (ε / 4)) * (t + ε) ^ (1 - p)

private lemma contDiff_piconeScalarCutoff {p ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (piconeScalarCutoff p ε) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (-ε / 2) with ht | ht
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    have hnonpos : (s + ε / 2) / (ε / 4) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [piconeScalarCutoff, Real.smoothTransition.zero_of_nonpos hnonpos, zero_mul]
  · have ht_ne : t + ε ≠ 0 := by linarith
    have hlin1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ (s + ε / 2) / (ε / 4)) t :=
      (contDiffAt_id.add contDiffAt_const).div_const (ε / 4)
    have hlin2 : ContDiffAt ℝ 1 (fun s : ℝ ↦ s + ε) t := contDiffAt_id.add contDiffAt_const
    have hs : ContDiffAt ℝ 1 (fun s : ℝ ↦ Real.smoothTransition ((s + ε / 2) / (ε / 4))) t :=
      Real.smoothTransition.contDiffAt.comp t hlin1
    exact hs.mul (hlin2.rpow_const_of_ne ht_ne)

private lemma piconeScalarCutoff_of_nonneg {p ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    piconeScalarCutoff p ε t = (t + ε) ^ (1 - p) := by
  have h1 : 1 ≤ (t + ε / 2) / (ε / 4) := (one_le_div (by positivity)).mpr (by linarith)
  rw [piconeScalarCutoff, Real.smoothTransition.one_of_one_le h1, one_mul]

private lemma deriv_piconeScalarCutoff_of_nonneg {p ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    deriv (piconeScalarCutoff p ε) t = (1 - p) * (t + ε) ^ (-p) := by
  have hev : piconeScalarCutoff p ε =ᶠ[𝓝 t] fun s ↦ (s + ε) ^ (1 - p) := by
    filter_upwards [lt_mem_nhds (by linarith : -ε / 4 < t)] with s hs
    have h1 : 1 ≤ (s + ε / 2) / (ε / 4) := (one_le_div (by positivity)).mpr (by linarith)
    rw [piconeScalarCutoff, Real.smoothTransition.one_of_one_le h1, one_mul]
  rw [hev.deriv_eq]
  have hpos : 0 < t + ε := by linarith
  have hd : HasDerivAt (fun s : ℝ ↦ (s + ε) ^ (1 - p)) ((1 - p) * (t + ε) ^ (-p)) t := by
    have hbase : HasDerivAt (fun s : ℝ ↦ s + ε) 1 t := (hasDerivAt_id t).add_const ε
    have hpow := (Real.hasDerivAt_rpow_const (x := t + ε) (p := 1 - p) (Or.inl hpos.ne')).comp t
      hbase
    simpa only [Function.comp_def, show (1 - p) - 1 = -p by ring, mul_one] using hpow
  exact hd.deriv

private lemma exists_abs_deriv_piconeScalarCutoff_le {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ t, |deriv (piconeScalarCutoff p ε) t| ≤ B := by
  have hcont : Continuous (deriv (piconeScalarCutoff p ε)) :=
    (contDiff_one_iff_deriv.mp (contDiff_piconeScalarCutoff hε)).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-ε / 2) 0))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by linarith, le_rfl⟩)
  refine ⟨max C (|1 - p| * ε ^ (-p)), fun t ↦ ?_⟩
  rcases lt_or_ge t (-ε / 2) with ht | ht
  · have hev : piconeScalarCutoff p ε =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      rw [piconeScalarCutoff, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact hC0.trans (le_max_left _ _)
  · rcases le_or_gt t 0 with ht' | ht'
    · have hbd := hC t ⟨ht, ht'⟩
      rw [Real.norm_eq_abs] at hbd
      exact hbd.trans (le_max_left _ _)
    · rw [deriv_piconeScalarCutoff_of_nonneg hε ht'.le, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      have hpow : (t + ε) ^ (-p) ≤ ε ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hε (by linarith) (neg_nonpos.mpr hp.le)
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans (le_max_right _ _)

private def twoSidedCutoff (f : ℝ → ℝ) (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) * Real.smoothTransition ((d - t) / (d - c)) * f t

private lemma twoSidedCutoff_eq_zero_of_le (f : ℝ → ℝ) {a b c d t : ℝ} (hab : a < b)
    (ht : t ≤ a) : twoSidedCutoff f a b c d t = 0 := by
  rw [twoSidedCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le), zero_mul, zero_mul]

private lemma twoSidedCutoff_eq_zero_of_ge (f : ℝ → ℝ) {a b c d t : ℝ} (hcd : c < d)
    (ht : d ≤ t) : twoSidedCutoff f a b c d t = 0 := by
  rw [twoSidedCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hcd).le), mul_zero, zero_mul]

private lemma twoSidedCutoff_eq_of_mem (f : ℝ → ℝ) {a b c d t : ℝ} (hab : a < b)
    (hcd : c < d) (htb : b ≤ t) (htc : t ≤ c) :
    twoSidedCutoff f a b c d t = f t := by
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 1 ≤ (d - t) / (d - c) := (one_le_div (by linarith)).mpr (by linarith)
  rw [twoSidedCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2, one_mul, one_mul]

private lemma contDiff_twoSidedCutoff {f : ℝ → ℝ} (a b c d : ℝ) (hab : a < b) (_hbc : b ≤ c)
    (hcd : c < d) (hf : ContDiffOn ℝ 1 f (Set.Ioo (a / 2) (d + 1))) (ha0 : 0 < a) :
    ContDiff ℝ 1 (twoSidedCutoff f a b c d) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t a with ht | ht
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    exact twoSidedCutoff_eq_zero_of_le f hab hs.le
  · rcases lt_or_ge d t with ht' | ht'
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht'] with s hs
      exact twoSidedCutoff_eq_zero_of_ge f hcd hs.le
    · have hmem : t ∈ Set.Ioo (a / 2) (d + 1) := ⟨by linarith, by linarith⟩
      have hlin1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ (s - a) / (b - a)) t :=
        (contDiffAt_id.sub contDiffAt_const).div_const (b - a)
      have hlin2 : ContDiffAt ℝ 1 (fun s : ℝ ↦ (d - s) / (d - c)) t :=
        (contDiffAt_const.sub contDiffAt_id).div_const (d - c)
      exact ((Real.smoothTransition.contDiffAt.comp t hlin1).mul
        (Real.smoothTransition.contDiffAt.comp t hlin2)).mul
        (hf.contDiffAt (isOpen_Ioo.mem_nhds hmem))

private lemma exists_abs_deriv_twoSidedCutoff_le {f : ℝ → ℝ} (a b c d : ℝ)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hf : ContDiffOn ℝ 1 f (Set.Ioo (a / 2) (d + 1))) (ha0 : 0 < a) :
    ∃ B : ℝ, ∀ t, |deriv (twoSidedCutoff f a b c d) t| ≤ B := by
  have hcont : Continuous (deriv (twoSidedCutoff f a b c d)) :=
    (contDiff_one_iff_deriv.mp (contDiff_twoSidedCutoff a b c d hab hbc hcd hf ha0)).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc a d))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨le_rfl, by linarith⟩)
  refine ⟨C, fun t ↦ ?_⟩
  rcases lt_or_ge t a with ht | ht
  · have hev : twoSidedCutoff f a b c d =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact twoSidedCutoff_eq_zero_of_le f hab hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact hC0
  · rcases lt_or_ge d t with ht' | ht'
    · have hev : twoSidedCutoff f a b c d =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [lt_mem_nhds ht'] with s hs
        exact twoSidedCutoff_eq_zero_of_ge f hcd hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact hC0
    · simpa only [Real.norm_eq_abs] using hC t ⟨ht, ht'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- Local positivity and boundedness on the compact support `tsupport φ` of any continuous
strictly positive function on `Ω`. -/
theorem exists_bounds_on_tsupport_of_continuousOn_pos {u φ : M → ℝ}
    (hu_cont : ContinuousOn u (Ω : Set M)) (hu_pos : ∀ x ∈ (Ω : Set M), 0 < u x)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M)) :
    ∃ c M₀ : ℝ, 0 < c ∧ c ≤ M₀ ∧ ∀ x ∈ tsupport φ, c ≤ u x ∧ u x ≤ M₀ := by
  rcases eq_empty_or_nonempty (tsupport φ) with hemp | hne
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun x hx ↦ by rw [hemp] at hx; simp at hx⟩
  · have hc : IsCompact (tsupport φ) := hφc.isCompact
    have hcont : ContinuousOn u (tsupport φ) := hu_cont.mono hφs
    obtain ⟨x_min, hx_min, hmin⟩ := hc.exists_isMinOn hne hcont
    obtain ⟨x_max, hx_max, hmax⟩ := hc.exists_isMaxOn hne hcont
    exact ⟨u x_min, u x_max, hu_pos x_min (hφs hx_min), hmin hx_max,
      fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

private lemma toReal_gt_one {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) : (1 : ℝ) < p.toReal := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1

/-- **Picone admissible test function** $\lvert w\rvert^p / (v_{\mathrm{val}} + \varepsilon)^{p-1}
\in \mathring{S}_X^{1,p}(\Omega)$ for $1 < p < \infty$, $w \in C_c^1(\Omega)$,
$v \in S_X^{1,p}(\Omega)$, and $\varepsilon > 0$. -/
def horizSobolevZero.piconeTestFun [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ (Ω : Set M))
    (v : horizSobolev I μ Ω X p) {ε : ℝ} (hε : 0 < ε) :
    horizSobolevZero I μ Ω X p :=
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  let ψ : M → ℝ := fun x ↦ |w x| ^ p.toReal
  have hψ : ContMDiff I 𝓘(ℝ) 1 ψ := contMDiff_abs_rpow hp_gt hw
  have hψc : HasCompactSupport ψ := hasCompactSupport_abs_rpow hp_pos hwc
  have hψs : tsupport ψ ⊆ (Ω : Set M) := (tsupport_abs_rpow_subset hp_pos w).trans hws
  horizSobolevZero.compCutoff hX hp_top v hψ hψc hψs (contDiff_piconeScalarCutoff hε)
    (exists_abs_deriv_piconeScalarCutoff_le hp_pos hε).choose_spec

theorem horizSobolevZero.value_piconeTestFun_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ (Ω : Set M))
    (v : horizSobolev I μ Ω X p) (hv : ∀ᵐ x ∂μ.restrict (Ω : Set M), 0 ≤ horizSobolev.value v x)
    {ε : ℝ} (hε : 0 < ε) :
    (horizSobolevZero.value (horizSobolevZero.piconeTestFun hX hp1 hp_top hw hwc hws v hε) :
        M → ℝ) =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ |w x| ^ p.toReal / (horizSobolev.value v x + ε) ^ (p.toReal - 1) := by
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  filter_upwards [horizSobolevZero.value_compCutoff_ae hX hp_top v
    (contMDiff_abs_rpow hp_gt hw) (hasCompactSupport_abs_rpow hp_pos hwc)
    ((tsupport_abs_rpow_subset hp_pos w).trans hws)
    (contDiff_piconeScalarCutoff hε)
    (exists_abs_deriv_piconeScalarCutoff_le hp_pos hε).choose_spec, hv] with x hx hvx
  rw [horizSobolevZero.piconeTestFun, hx, piconeScalarCutoff_of_nonneg hε hvx,
    show 1 - p.toReal = -(p.toReal - 1) by ring, Real.rpow_neg (by linarith),
    div_eq_mul_inv, mul_comm]

theorem horizSobolevZero.value_piconeTestFun_nonneg_ae [IsManifold I 1 M]
    [IsFiniteMeasureOnCompacts μ] (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ (Ω : Set M))
    (v : horizSobolev I μ Ω X p) (hv : ∀ᵐ x ∂μ.restrict (Ω : Set M), 0 ≤ horizSobolev.value v x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      0 ≤ horizSobolevZero.value
        (horizSobolevZero.piconeTestFun hX hp1 hp_top hw hwc hws v hε) x := by
  filter_upwards [horizSobolevZero.value_piconeTestFun_ae hX hp1 hp_top hw hwc hws v hv hε,
    hv] with x hx hvx
  rw [hx]
  positivity

theorem horizSobolevZero.grad_piconeTestFun_ae [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ (Ω : Set M))
    (v : horizSobolev I μ Ω X p) (hv : ∀ᵐ x ∂μ.restrict (Ω : Set M), 0 ≤ horizSobolev.value v x)
    {ε : ℝ} (hε : 0 < ε) :
    (horizSobolevZero.grad (horizSobolevZero.piconeTestFun hX hp1 hp_top hw hwc hws v hε) :
        M → EuclideanSpace ℝ (Fin N)) =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦
        ((1 - p.toReal) * |w x| ^ p.toReal * (horizSobolev.value v x + ε) ^ (-p.toReal)) •
          horizSobolev.grad v x +
        (p.toReal * |w x| ^ (p.toReal - 2) * w x / (horizSobolev.value v x + ε) ^ (p.toReal - 1)) •
          horizGradAt I X w x := by
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  filter_upwards [horizSobolevZero.grad_compCutoff_ae hX hp_top v
    (contMDiff_abs_rpow hp_gt hw) (hasCompactSupport_abs_rpow hp_pos hwc)
    ((tsupport_abs_rpow_subset hp_pos w).trans hws)
    (contDiff_piconeScalarCutoff hε)
    (exists_abs_deriv_piconeScalarCutoff_le hp_pos hε).choose_spec, hv] with x hx hvx
  have hrp : (horizSobolev.value v x + ε) ^ (1 - p.toReal) =
      ((horizSobolev.value v x + ε) ^ (p.toReal - 1))⁻¹ := by
    rw [show 1 - p.toReal = -(p.toReal - 1) by ring, Real.rpow_neg (by linarith)]
  rw [horizSobolevZero.piconeTestFun, hx, deriv_piconeScalarCutoff_of_nonneg hε hvx,
    piconeScalarCutoff_of_nonneg hε hvx, hrp, horizGradAt_abs_rpow hp_gt hw x, smul_smul,
    div_eq_mul_inv]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- **Diagonal Caccioppoli test function** $\eta = v_{\mathrm{val}} \varphi^p \in
\mathring{S}_X^{1,p}(\Omega)$ for $1 < p < \infty$, $v \in S_X^{1,p}(\Omega)$, and
$0 \le \varphi \in C_c^1(\Omega)$. -/
def horizSobolevZero.caccioppoliPhiPowTestFun [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (v : horizSobolev I μ Ω X p) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M)) :
    horizSobolevZero I μ Ω X p :=
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  horizSobolevZero.compCutoff hX hp_top v
    (contMDiff_rpow_of_nonneg hp_gt hφ hφ0)
    (hasCompactSupport_rpow_of_nonneg hp_pos hφc)
    ((tsupport_rpow_subset hp_pos φ).trans hφs)
    contDiff_id (B := 1) fun t ↦ by simp

theorem horizSobolevZero.value_caccioppoliPhiPowTestFun_ae [IsManifold I 1 M]
    [IsFiniteMeasureOnCompacts μ] (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (v : horizSobolev I μ Ω X p) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M)) :
    (horizSobolevZero.value
      (horizSobolevZero.caccioppoliPhiPowTestFun hX hp1 hp_top v hφ hφ0 hφc hφs) : M → ℝ)
      =ᵐ[μ.restrict (Ω : Set M)] fun x ↦ horizSobolev.value v x * φ x ^ p.toReal := by
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  filter_upwards [horizSobolevZero.value_compCutoff_ae hX hp_top v
    (contMDiff_rpow_of_nonneg hp_gt hφ hφ0) (hasCompactSupport_rpow_of_nonneg hp_pos hφc)
    ((tsupport_rpow_subset hp_pos φ).trans hφs) contDiff_id (B := 1)
    (fun t ↦ by simp)] with x hx
  rw [horizSobolevZero.caccioppoliPhiPowTestFun]
  exact hx

theorem horizSobolevZero.grad_caccioppoliPhiPowTestFun_ae [IsManifold I 1 M]
    [IsFiniteMeasureOnCompacts μ] (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (v : horizSobolev I μ Ω X p) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M)) :
    (horizSobolevZero.grad
      (horizSobolevZero.caccioppoliPhiPowTestFun hX hp1 hp_top v hφ hφ0 hφc hφs) :
        M → EuclideanSpace ℝ (Fin N))
      =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ (φ x ^ p.toReal) • horizSobolev.grad v x +
        (p.toReal * horizSobolev.value v x * φ x ^ (p.toReal - 1)) • horizGradAt I X φ x := by
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  filter_upwards [horizSobolevZero.grad_compCutoff_ae hX hp_top v
    (contMDiff_rpow_of_nonneg hp_gt hφ hφ0) (hasCompactSupport_rpow_of_nonneg hp_pos hφc)
    ((tsupport_rpow_subset hp_pos φ).trans hφs) contDiff_id (B := 1)
    (fun t ↦ by simp)] with x hx
  rw [horizSobolevZero.caccioppoliPhiPowTestFun, hx, deriv_id, one_mul, id_eq,
    horizGradAt_rpow_of_nonneg hp_gt hφ hφ0 x, smul_smul]
  congr 2
  ring

private lemma contDiffOn_rpow_power (q r c M₀ : ℝ) (hc : 0 < c) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ (q - r + 1)) (Set.Ioo ((c / 3) / 2) ((M₀ + 2) + 1)) :=
  fun x ht ↦
    (Real.contDiffAt_rpow_const_of_ne (by linarith [ht.1] : x ≠ 0)).contDiffWithinAt

/-- **General power Caccioppoli test function** $\psi = v_{\mathrm{val}}^{q-p+1} \varphi^p \in
\mathring{S}_X^{1,p}(\Omega)$ for $1 < p < \infty$, $q \in \mathbb{R}$, $0 \le \varphi \in
C_c^1(\Omega)$, and $0 < c \le v_{\mathrm{val}} \le M_0$ a.e. on $\mathrm{supp}(\varphi)$. -/
def horizSobolevZero.caccioppoliPowerTestFun [IsManifold I 1 M] [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (v : horizSobolev I μ Ω X p) (q : ℝ) {c M₀ : ℝ} (hc : 0 < c) (hcM : c ≤ M₀)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M)) :
    horizSobolevZero I μ Ω X p :=
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hF_cd :=
    contDiff_twoSidedCutoff (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2)
      (by linarith) (by linarith) (by linarith) (contDiffOn_rpow_power q p.toReal c M₀ hc)
      (by linarith)
  let hex := exists_abs_deriv_twoSidedCutoff_le (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2)
    (by linarith) (by linarith) (by linarith) (contDiffOn_rpow_power q p.toReal c M₀ hc)
    (by linarith)
  horizSobolevZero.compCutoff hX hp_top v
    (contMDiff_rpow_of_nonneg hp_gt hφ hφ0)
    (hasCompactSupport_rpow_of_nonneg hp_pos hφc)
    ((tsupport_rpow_subset hp_pos φ).trans hφs)
    hF_cd hex.choose_spec

theorem horizSobolevZero.value_caccioppoliPowerTestFun_ae [IsManifold I 1 M]
    [IsFiniteMeasureOnCompacts μ] (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (v : horizSobolev I μ Ω X p) (q : ℝ) {c M₀ : ℝ} (hc : 0 < c)
    (hcM : c ≤ M₀) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M))
    (hv_bd : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      x ∈ tsupport φ → c ≤ horizSobolev.value v x ∧ horizSobolev.value v x ≤ M₀) :
    (horizSobolevZero.value
      (horizSobolevZero.caccioppoliPowerTestFun hX hp1 hp_top v q hc hcM hφ hφ0 hφc hφs) :
        M → ℝ)
      =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ horizSobolev.value v x ^ (q - p.toReal + 1) * φ x ^ p.toReal := by
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hF_cd :=
    contDiff_twoSidedCutoff (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2)
      (by linarith) (by linarith) (by linarith) (contDiffOn_rpow_power q p.toReal c M₀ hc)
      (by linarith)
  let hex := exists_abs_deriv_twoSidedCutoff_le (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2)
    (by linarith) (by linarith) (by linarith) (contDiffOn_rpow_power q p.toReal c M₀ hc)
    (by linarith)
  filter_upwards [horizSobolevZero.value_compCutoff_ae hX hp_top v
    (contMDiff_rpow_of_nonneg hp_gt hφ hφ0) (hasCompactSupport_rpow_of_nonneg hp_pos hφc)
    ((tsupport_rpow_subset hp_pos φ).trans hφs) hF_cd hex.choose_spec, hv_bd] with x hx hbx
  rw [horizSobolevZero.caccioppoliPowerTestFun, hx]
  by_cases hxt : x ∈ tsupport φ
  · obtain ⟨hlo, hhi⟩ := hbx hxt
    rw [twoSidedCutoff_eq_of_mem _ (by linarith) (by linarith) (by linarith) (by linarith)]
  · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hxt
    simp [hφx, Real.zero_rpow hp_pos.ne']

theorem horizSobolevZero.value_caccioppoliPowerTestFun_nonneg_ae [IsManifold I 1 M]
    [IsFiniteMeasureOnCompacts μ] (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (v : horizSobolev I μ Ω X p) (q : ℝ) {c M₀ : ℝ} (hc : 0 < c)
    (hcM : c ≤ M₀) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M))
    (hv_bd : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      x ∈ tsupport φ → c ≤ horizSobolev.value v x ∧ horizSobolev.value v x ≤ M₀) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      0 ≤ horizSobolevZero.value
        (horizSobolevZero.caccioppoliPowerTestFun hX hp1 hp_top v q hc hcM hφ hφ0 hφc hφs) x := by
  filter_upwards [horizSobolevZero.value_caccioppoliPowerTestFun_ae hX hp1 hp_top v q hc hcM hφ hφ0
    hφc hφs hv_bd, hv_bd] with x hx hbx
  rw [hx]
  by_cases hxt : x ∈ tsupport φ
  · exact mul_nonneg (Real.rpow_nonneg (hc.le.trans (hbx hxt).1) _)
      (Real.rpow_nonneg (hφ0 x) _)
  · simp [image_eq_zero_of_notMem_tsupport hxt,
      Real.zero_rpow (zero_lt_one.trans (toReal_gt_one hp1 hp_top)).ne']

theorem horizSobolevZero.grad_caccioppoliPowerTestFun_ae [IsManifold I 1 M]
    [IsFiniteMeasureOnCompacts μ] (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (v : horizSobolev I μ Ω X p) (q : ℝ) {c M₀ : ℝ} (hc : 0 < c)
    (hcM : c ≤ M₀) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M))
    (hv_bd : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      x ∈ tsupport φ → c ≤ horizSobolev.value v x ∧ horizSobolev.value v x ≤ M₀) :
    (horizSobolevZero.grad
      (horizSobolevZero.caccioppoliPowerTestFun hX hp1 hp_top v q hc hcM hφ hφ0 hφc hφs) :
        M → EuclideanSpace ℝ (Fin N))
      =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦
        ((q - p.toReal + 1) * horizSobolev.value v x ^ (q - p.toReal) * φ x ^ p.toReal) •
          horizSobolev.grad v x +
        (p.toReal * horizSobolev.value v x ^ (q - p.toReal + 1) * φ x ^ (p.toReal - 1)) •
          horizGradAt I X φ x := by
  have hp_gt : (1 : ℝ) < p.toReal := toReal_gt_one hp1 hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hF_cd :=
    contDiff_twoSidedCutoff (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2)
      (by linarith) (by linarith) (by linarith) (contDiffOn_rpow_power q p.toReal c M₀ hc)
      (by linarith)
  let hex := exists_abs_deriv_twoSidedCutoff_le (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2)
    (by linarith) (by linarith) (by linarith) (contDiffOn_rpow_power q p.toReal c M₀ hc)
    (by linarith)
  filter_upwards [horizSobolevZero.grad_compCutoff_ae hX hp_top v
    (contMDiff_rpow_of_nonneg hp_gt hφ hφ0) (hasCompactSupport_rpow_of_nonneg hp_pos hφc)
    ((tsupport_rpow_subset hp_pos φ).trans hφs) hF_cd hex.choose_spec, hv_bd] with x hx hbx
  rw [horizSobolevZero.caccioppoliPowerTestFun, hx, horizGradAt_rpow_of_nonneg hp_gt hφ hφ0 x,
    smul_smul]
  by_cases hxt : x ∈ tsupport φ
  · obtain ⟨hlo, hhi⟩ := hbx hxt
    have hval_eq : twoSidedCutoff (fun t : ℝ ↦ t ^ (q - p.toReal + 1))
        (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2) (horizSobolev.value v x) =
        horizSobolev.value v x ^ (q - p.toReal + 1) :=
      twoSidedCutoff_eq_of_mem _ (by linarith) (by linarith) (by linarith) (by linarith)
    have hderiv_eq : deriv (twoSidedCutoff (fun t : ℝ ↦ t ^ (q - p.toReal + 1))
          (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2)) (horizSobolev.value v x) =
        (q - p.toReal + 1) * horizSobolev.value v x ^ (q - p.toReal) := by
      have hev : twoSidedCutoff (fun t : ℝ ↦ t ^ (q - p.toReal + 1))
            (c / 3) (2 * c / 3) (M₀ + 1) (M₀ + 2)
          =ᶠ[𝓝 (horizSobolev.value v x)] fun t : ℝ ↦ t ^ (q - p.toReal + 1) := by
        filter_upwards [Ioo_mem_nhds (by linarith : 2 * c / 3 < horizSobolev.value v x)
          (by linarith : horizSobolev.value v x < M₀ + 1)] with s hs
        exact twoSidedCutoff_eq_of_mem _ (by linarith) (by linarith) hs.1.le hs.2.le
      rw [hev.deriv_eq]
      have hpos : 0 < horizSobolev.value v x := by linarith
      simpa [show q - p.toReal + 1 - 1 = q - p.toReal by ring] using
        (Real.hasDerivAt_rpow_const (x := horizSobolev.value v x) (p := q - p.toReal + 1)
          (Or.inl hpos.ne')).deriv
    rw [hval_eq, hderiv_eq]
    congr 2
    ring
  · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hxt
    have hgx : horizGradAt I X φ x = 0 := horizGradAt_eq_zero_of_notMem_tsupport hxt
    simp [hφx, hgx, Real.zero_rpow hp_pos.ne']

@[simp]
theorem horizSobolevZero.caccioppoliPhiPowTestFun_zero_right [IsManifold I 1 M]
    [IsFiniteMeasureOnCompacts μ] (hX : ∀ k, Continuous (T% (X k))) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ (Ω : Set M)) :
    horizSobolevZero.caccioppoliPhiPowTestFun hX hp1 hp_top (0 : horizSobolev I μ Ω X p)
      hφ hφ0 hφc hφs = 0 := by
  have hv0 : horizSobolevZero.value (0 : horizSobolevZero I μ Ω X p) = 0 := by
    rw [← horizSobolevZero.valueL_apply, map_zero]
  have hg0 : horizSobolevZero.grad (0 : horizSobolevZero I μ Ω X p) = 0 := by
    rw [← horizSobolevZero.gradL_apply, map_zero]
  apply horizSobolevZero.ext <;> apply Lp.ext
  · filter_upwards [horizSobolevZero.value_caccioppoliPhiPowTestFun_ae hX hp1 hp_top
      (0 : horizSobolev I μ Ω X p) hφ hφ0 hφc hφs,
      Lp.coeFn_zero ℝ p (μ.restrict (Ω : Set M)),
      show (horizSobolev.value (0 : horizSobolev I μ Ω X p) : M → ℝ) =ᵐ[μ.restrict (Ω : Set M)]
        0 from by
          rw [← horizSobolev.valueL_apply, map_zero]
          exact Lp.coeFn_zero ℝ p _] with x hx1 hx2 hx3
    rw [hx1, hx3, hv0, hx2]
    simp
  · filter_upwards [horizSobolevZero.grad_caccioppoliPhiPowTestFun_ae hX hp1 hp_top
      (0 : horizSobolev I μ Ω X p) hφ hφ0 hφc hφs,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)),
      show (horizSobolev.value (0 : horizSobolev I μ Ω X p) : M → ℝ) =ᵐ[μ.restrict (Ω : Set M)]
        0 from by
          rw [← horizSobolev.valueL_apply, map_zero]
          exact Lp.coeFn_zero ℝ p _,
      show (horizSobolev.grad (0 : horizSobolev I μ Ω X p) : M → EuclideanSpace ℝ (Fin N))
        =ᵐ[μ.restrict (Ω : Set M)] 0 from by
          rw [← horizSobolev.gradL_apply, map_zero]
          exact Lp.coeFn_zero _ p _] with x hx1 hx2 hx3 hx4
    rw [hx1, hx3, hx4, hg0, hx2]
    simp

end SpecificTestFuns

section WeakSolEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Over Riemannian volume with $C^1$ vector fields, any $u \in \mathring{S}_X^{1,p}(\Omega)$
decomposes as $u = u^+ - u^-$ in $\mathring{S}_X^{1,p}(\Omega)$. -/
@[simp]
theorem horizSobolevZero.posPart_sub_negPart
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k))) (hp_top : p ≠ ∞)
    (u : horizSobolevZero I (TauCeti.riemannianVolume I M) Ω X p) :
    horizSobolevZero.posPart (fun k ↦ (hX k).continuous) hp_top u -
      horizSobolevZero.negPart (fun k ↦ (hX k).continuous) hp_top u = u := by
  apply horizSobolevZero.toHorizSobolev_injective
  apply horizSobolev.valueL_injective hX
  rw [horizSobolev.valueL_apply, horizSobolev.valueL_apply,
    horizSobolevZero.value_toHorizSobolev, horizSobolevZero.value_toHorizSobolev,
    ← horizSobolevZero.valueL_apply, map_sub, horizSobolevZero.valueL_apply,
    horizSobolevZero.valueL_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub
      (horizSobolevZero.value (horizSobolevZero.posPart (fun k ↦ (hX k).continuous) hp_top u))
      (horizSobolevZero.value (horizSobolevZero.negPart (fun k ↦ (hX k).continuous) hp_top u)),
    horizSobolevZero.value_posPart_ae (fun k ↦ (hX k).continuous) hp_top u,
    horizSobolevZero.value_negPart_ae (fun k ↦ (hX k).continuous) hp_top u] with x hsub hpos hneg
  rw [hsub, Pi.sub_apply, hpos, hneg]
  rcases le_total (horizSobolevZero.value u x) 0 with hx | hx <;> simp [hx]

/-- Over Riemannian volume with $C^1$ vector fields and $1 < p < \infty$, an element
$u \in \mathring{S}_X^{1,p}(\Omega)$ is a weak $p$-sub-Laplacian solution iff it is both a weak
supersolution and a weak subsolution. -/
theorem isWeakPSubLaplaceSol_iff_supersol_and_subsol
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k))) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {lam : ℝ} {u : horizSobolevZero I (TauCeti.riemannianVolume I M) Ω X p} :
    IsWeakPSubLaplaceSol lam u ↔
      IsWeakPSubLaplaceSupersol lam (horizSobolevZero.toHorizSobolev u) ∧
      IsWeakPSubLaplaceSubsol lam (horizSobolevZero.toHorizSobolev u) := by
  refine ⟨fun h ↦ ⟨h.toSupersol, h.toSubsol⟩, fun ⟨hsup, hsub⟩ ↦
    (isWeakPSubLaplaceSol_iff lam u).mpr fun φ ↦ ?_⟩
  let φ_pos := horizSobolevZero.posPart (fun k ↦ (hX k).continuous) hp_top φ
  let φ_neg := horizSobolevZero.negPart (fun k ↦ (hX k).continuous) hp_top φ
  have hsup_pos := (isWeakPSubLaplaceSupersol_iff lam _).mp hsup φ_pos
    (horizSobolevZero.value_posPart_nonneg_ae (fun k ↦ (hX k).continuous) hp_top φ)
  have hsub_pos := (isWeakPSubLaplaceSubsol_iff lam _).mp hsub φ_pos
    (horizSobolevZero.value_posPart_nonneg_ae (fun k ↦ (hX k).continuous) hp_top φ)
  have hsup_neg := (isWeakPSubLaplaceSupersol_iff lam _).mp hsup φ_neg
    (horizSobolevZero.value_negPart_nonneg_ae (fun k ↦ (hX k).continuous) hp_top φ)
  have hsub_neg := (isWeakPSubLaplaceSubsol_iff lam _).mp hsub φ_neg
    (horizSobolevZero.value_negPart_nonneg_ae (fun k ↦ (hX k).continuous) hp_top φ)
  have heq_pos : weakSubLaplaceForm (horizSobolevZero.toHorizSobolev u)
      (horizSobolevZero.toHorizSobolev φ_pos) =
      lam * ∫ x in Ω, (|horizSobolevZero.value u x| ^ (p.toReal - 2) *
        horizSobolevZero.value u x) * horizSobolevZero.value φ_pos x
        ∂TauCeti.riemannianVolume I M := by
    simpa only [horizSobolevZero.value_toHorizSobolev] using le_antisymm hsub_pos hsup_pos
  have heq_neg : weakSubLaplaceForm (horizSobolevZero.toHorizSobolev u)
      (horizSobolevZero.toHorizSobolev φ_neg) =
      lam * ∫ x in Ω, (|horizSobolevZero.value u x| ^ (p.toReal - 2) *
        horizSobolevZero.value u x) * horizSobolevZero.value φ_neg x
        ∂TauCeti.riemannianVolume I M := by
    simpa only [horizSobolevZero.value_toHorizSobolev] using le_antisymm hsub_neg hsup_neg
  have hdecomp : φ = φ_pos - φ_neg := (horizSobolevZero.posPart_sub_negPart hX hp_top φ).symm
  have hto_sub : horizSobolevZero.toHorizSobolev φ =
      horizSobolevZero.toHorizSobolev φ_pos - horizSobolevZero.toHorizSobolev φ_neg := by
    rw [hdecomp, ← horizSobolevZero.toHorizSobolevL_apply, map_sub,
      horizSobolevZero.toHorizSobolevL_apply, horizSobolevZero.toHorizSobolevL_apply]
  have hint_pos := integrable_signedPow_horizSobolev_value_mul hp1 hp_top
    (horizSobolevZero.toHorizSobolev u) φ_pos
  have hint_neg := integrable_signedPow_horizSobolev_value_mul hp1 hp_top
    (horizSobolevZero.toHorizSobolev u) φ_neg
  have hval_sub : (horizSobolevZero.value φ : M → ℝ) =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω]
      fun x ↦ horizSobolevZero.value φ_pos x - horizSobolevZero.value φ_neg x := by
    have hv : horizSobolevZero.value φ =
        horizSobolevZero.value φ_pos - horizSobolevZero.value φ_neg := by
      rw [hdecomp, ← horizSobolevZero.valueL_apply, map_sub, horizSobolevZero.valueL_apply,
        horizSobolevZero.valueL_apply]
    rw [hv]
    exact Lp.coeFn_sub _ _
  have hint_sub : ∫ x in Ω, (|horizSobolevZero.value u x| ^ (p.toReal - 2) *
      horizSobolevZero.value u x) * horizSobolevZero.value φ x ∂TauCeti.riemannianVolume I M =
      (∫ x in Ω, (|horizSobolevZero.value u x| ^ (p.toReal - 2) *
        horizSobolevZero.value u x) * horizSobolevZero.value φ_pos x
          ∂TauCeti.riemannianVolume I M) -
      ∫ x in Ω, (|horizSobolevZero.value u x| ^ (p.toReal - 2) *
        horizSobolevZero.value u x) * horizSobolevZero.value φ_neg x
          ∂TauCeti.riemannianVolume I M := by
    rw [← integral_sub
      (by simpa only [horizSobolevZero.value_toHorizSobolev] using hint_pos)
      (by simpa only [horizSobolevZero.value_toHorizSobolev] using hint_neg)]
    refine integral_congr_ae (hval_sub.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
    ring
  rw [hto_sub, weakSubLaplaceForm_sub_right hp1 hp_top, heq_pos, heq_neg, hint_sub]
  ring

end WeakSolEquiv

end SubLaplacian

end
