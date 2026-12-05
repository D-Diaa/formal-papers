/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Flow-Tube Topology and Horizontal Slice Exit Measures

Planar flow-tube boundary localization and horizontal-slice measure machinery on
$D^+ = \{z \in B(i, 1) \mid \mathrm{Re}\, z > 0\} \subset \mathbb{C}$, parameterized by arbitrary
scales $0 < r < \delta \le 1/2$: corner-box geometry (`cornerBox`, `openSquare`, `closedSquare`,
`cornerArcBottom`, `cornerEdgeRight`, `cornerEdgeTop`, `cornerEdgeLeft`,
`frontier_cornerBox_subset`, `volume_cornerBox_lt`), half-disk flows and non-exiting flow tubes
(`IsHalfDiskFlow`, `nonExitingTube`, `isOpen_nonExitingTube`, `volume_nonExitingTube_lt`),
boundary localization and segment classification (`frontier_nonExitingTube_subset`,
`image_cornerEdgeTop_inter_closure_nonExitingTube_eq_empty`, `image_cornerArcBottom_subset`,
`axis_segment_subset_image_cornerEdgeLeft`, `exists_rightHalfBall_subset_nonExitingTube`,
`frontier_nonExitingTube_diff_subset`), horizontal slice exit and Fubini–Markov bounds (`sliceExit`,
`sliceExit_mem_frontier`, `lowerSemicontinuousOn_sliceExit`, `lintegral_sliceExit_le_volume`,
`measure_sliceExit_lt_ge`, `sliceExit_mem_image_cornerEdgeRight`), and non-vacuity / sharpness
witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace PlanarEuler

/-! ### Private Helpers -/

private lemma dist_I_sq (z : ℂ) : dist z Complex.I ^ 2 = z.re ^ 2 + (z.im - 1) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]

private lemma mem_ball_I_iff (z : ℂ) : z ∈ ball Complex.I 1 ↔ z.re ^ 2 + (z.im - 1) ^ 2 < 1 := by
  rw [mem_ball, ← sq_lt_sq₀ dist_nonneg zero_le_one, one_pow, dist_I_sq]

private lemma mem_closedBall_I_iff (z : ℂ) :
    z ∈ closedBall Complex.I 1 ↔ z.re ^ 2 + (z.im - 1) ^ 2 ≤ 1 := by
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg zero_le_one, one_pow, dist_I_sq]

private lemma mem_sphere_I_iff (z : ℂ) :
    z ∈ sphere Complex.I 1 ↔ z.re ^ 2 + (z.im - 1) ^ 2 = 1 := by
  rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, dist_I_sq]

private lemma im_pos_of_mem_ball_I {z : ℂ} (hz : z ∈ ball Complex.I 1) : 0 < z.im := by
  rw [mem_ball_I_iff] at hz; nlinarith [sq_nonneg z.re]

private lemma dist_mk_same_im (a b β : ℝ) : dist (⟨a, β⟩ : ℂ) ⟨b, β⟩ = |a - b| := by
  rw [Complex.dist_eq, show (⟨a, β⟩ : ℂ) - ⟨b, β⟩ = ((a - b : ℝ) : ℂ) from
    Complex.ext (by simp) (by simp), Complex.norm_real, Real.norm_eq_abs]

private lemma norm_sub_axis_le (x₁ β β₀ : ℝ) : ‖(⟨x₁, β⟩ : ℂ) - ⟨0, β₀⟩‖ ≤ |x₁| + |β - β₀| := by
  rw [show (⟨x₁, β⟩ : ℂ) - ⟨0, β₀⟩ = (x₁ : ℂ) + ((β - β₀ : ℝ) : ℂ) * Complex.I by
    apply Complex.ext <;> simp]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]

private lemma isOpen_rect (a b c d : ℝ) :
    IsOpen {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} := by
  rw [show {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} =
      Complex.equivRealProdCLM ⁻¹' (Ioo a b ×ˢ Ioo c d) by ext z; simp [and_assoc]]
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous

private lemma isOpen_re_lt_im_Ioo (a b : ℝ) : IsOpen {w : ℂ | w.re < a ∧ 0 < w.im ∧ w.im < b} :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

private lemma volume_rect {a b c d : ℝ} (hab : a ≤ b) :
    volume {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [show {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d) by ext z; simp [and_assoc],
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma hasDerivAt_re {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun u ↦ (f u).re) d.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_im {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun u ↦ (f u).im) d.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma continuous_mk_prod : Continuous (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous

private lemma not_hasDerivAt_neg_of_max_left {f : ℝ → ℝ} {a b τ c : ℝ}
    (hτ : a < τ) (hτb : τ ≤ b) (hd : HasDerivAt f c τ) (hc : c < 0)
    (hmax : ∀ t ∈ Icc a b, f t ≤ f τ) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hd.tendsto_slope_zero_left.eventually (Iio_mem_nhds hc))
  set m : ℝ := min (ε / 2) ((τ - a) / 2); have hm : 0 < m := lt_min (by positivity) (by linarith)
  have hslope : (-m)⁻¹ * (f (τ + -m) - f τ) < 0 := hball ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hm]
    exact (min_le_left _ _).trans_lt (by linarith), neg_lt_zero.mpr hm⟩
  have hle := hmax (τ + -m) ⟨by linarith [min_le_right (ε / 2) ((τ - a) / 2)], by linarith⟩
  linarith [mul_nonneg_of_nonpos_of_nonpos
    (inv_nonpos.mpr (neg_lt_zero.mpr hm).le) (sub_nonpos.mpr hle)]

private lemma not_hasDerivAt_pos_of_max_right {f : ℝ → ℝ} {a b τ c : ℝ}
    (haτ : a ≤ τ) (hτ : τ < b) (hd : HasDerivAt f c τ) (hc : 0 < c)
    (hmax : ∀ t ∈ Icc a b, f t ≤ f τ) : False := by
  have hd' : HasDerivAt f c (- -τ) := by simpa using hd
  exact not_hasDerivAt_neg_of_max_left (neg_lt_neg hτ) (neg_le_neg haτ)
    (by simpa [Function.comp_def, mul_neg_one] using hd'.comp (-τ) (hasDerivAt_neg (-τ)))
    (neg_lt_zero.mpr hc) fun t ht ↦ by
      simpa using hmax (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma exists_first_hit {f : ℝ → ℝ} {a b c : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (ha : f a < c) (hex : ∃ t ∈ Icc a b, c ≤ f t) :
    ∃ t₁ ∈ Ioc a b, f t₁ = c ∧ ∀ t ∈ Icc a t₁, f t ≤ c := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' Ici c
  have hS_ne : S.Nonempty := by obtain ⟨t, ht, hge⟩ := hex; exact ⟨t, ht, hge⟩
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t₁, ht₁S, ht₁_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
  have ha_lt : a < t₁ := lt_of_le_of_ne ht₁S.1.1 fun h ↦ by have : c ≤ f a := h ▸ ht₁S.2; linarith
  have hlt_Ico : ∀ t ∈ Ico a t₁, f t < c := fun t ht ↦ by_contra fun hge ↦
    not_le_of_gt ht.2 (ht₁_min ⟨⟨ht.1, ht.2.le.trans ht₁S.1.2⟩, not_lt.mp hge⟩)
  have ht₁_eq : f t₁ = c := le_antisymm (by_contra fun hgt ↦ by
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ha_lt.le
      (hcont.mono (Icc_subset_Icc_right ht₁S.1.2)) ⟨ha.le, (not_le.mp hgt).le⟩
    linarith [le_antisymm hu.2 (ht₁_min ⟨⟨hu.1, hu.2.trans ht₁S.1.2⟩, hfu.ge⟩) ▸ hfu,
      not_le.mp hgt]) ht₁S.2
  exact ⟨t₁, ⟨ha_lt, ht₁S.1.2⟩, ht₁_eq, fun t ht ↦
    ht.2.lt_or_eq.elim (fun hlt ↦ (hlt_Ico t ⟨ht.1, hlt⟩).le) fun heq ↦ heq ▸ ht₁_eq.le⟩

private lemma no_downward_crossing {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (ha : c < f a) (hb : f b ≤ c)
    (hpos : ∀ t ∈ Ioc a b, f t = c → ∃ d > 0, HasDerivAt f d t) : False := by
  obtain ⟨t₁, ht₁, hneg_eq, hneg_le⟩ := exists_first_hit hcont.neg (neg_lt_neg ha)
    ⟨b, ⟨hab, le_rfl⟩, neg_le_neg hb⟩
  obtain ⟨d, hd_pos, hd⟩ := hpos t₁ ht₁ (neg_inj.mp hneg_eq)
  exact not_hasDerivAt_neg_of_max_left ht₁.1 le_rfl hd.neg (neg_lt_zero.mpr hd_pos)
    fun t ht ↦ (hneg_le t ht).trans_eq hneg_eq.symm

/-! ## 1. Corner-Box Geometry -/

section Geometry

/-- The corner box $(0, r)^2 \cap B(i, 1)$ inside the open right half-disk. -/
def cornerBox (r : ℝ) : Set ℂ :=
  {z ∈ ball Complex.I 1 | 0 < z.re ∧ z.re < r ∧ 0 < z.im ∧ z.im < r}

theorem cornerBox_def (r : ℝ) :
    cornerBox r = {z ∈ ball Complex.I 1 | 0 < z.re ∧ z.re < r ∧ 0 < z.im ∧ z.im < r} := rfl

@[simp, grind =] theorem mem_cornerBox {r : ℝ} {z : ℂ} :
    z ∈ cornerBox r ↔ z ∈ ball Complex.I 1 ∧ 0 < z.re ∧ z.re < r ∧ 0 < z.im ∧ z.im < r := Iff.rfl

/-- The open reference square $(0, \delta)^2 \subset \mathbb{C}$. -/
def openSquare (δ : ℝ) : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < δ ∧ 0 < z.im ∧ z.im < δ}

theorem openSquare_def (δ : ℝ) :
    openSquare δ = {z : ℂ | 0 < z.re ∧ z.re < δ ∧ 0 < z.im ∧ z.im < δ} := rfl

@[simp, grind =] theorem mem_openSquare {δ : ℝ} {z : ℂ} :
    z ∈ openSquare δ ↔ 0 < z.re ∧ z.re < δ ∧ 0 < z.im ∧ z.im < δ := Iff.rfl

/-- The closed reference square $[0, \delta]^2 \subset \mathbb{C}$. -/
def closedSquare (δ : ℝ) : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ ∧ 0 ≤ z.im ∧ z.im ≤ δ}

theorem closedSquare_def (δ : ℝ) :
    closedSquare δ = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ ∧ 0 ≤ z.im ∧ z.im ≤ δ} := rfl

@[simp, grind =] theorem mem_closedSquare {δ : ℝ} {z : ℂ} :
    z ∈ closedSquare δ ↔ 0 ≤ z.re ∧ z.re ≤ δ ∧ 0 ≤ z.im ∧ z.im ≤ δ := Iff.rfl

/-- The lower circular boundary arc $R_1$ of `PlanarEuler.cornerBox r` along $\partial B(i, 1)$. -/
def cornerArcBottom (r : ℝ) : Set ℂ :=
  {z ∈ sphere Complex.I 1 | 0 ≤ z.re ∧ z.re ≤ r ∧ z.im ≤ 1}

theorem cornerArcBottom_def (r : ℝ) :
    cornerArcBottom r = {z ∈ sphere Complex.I 1 | 0 ≤ z.re ∧ z.re ≤ r ∧ z.im ≤ 1} := rfl

@[simp, grind =] theorem mem_cornerArcBottom {r : ℝ} {z : ℂ} :
    z ∈ cornerArcBottom r ↔ z ∈ sphere Complex.I 1 ∧ 0 ≤ z.re ∧ z.re ≤ r ∧ z.im ≤ 1 := Iff.rfl

/-- The right vertical boundary edge $R_2$ of `PlanarEuler.cornerBox r`. -/
def cornerEdgeRight (r : ℝ) : Set ℂ :=
  {z ∈ closedBall Complex.I 1 | z.re = r ∧ 1 - Real.sqrt (1 - r ^ 2) ≤ z.im ∧ z.im ≤ r}

theorem cornerEdgeRight_def (r : ℝ) :
    cornerEdgeRight r =
      {z ∈ closedBall Complex.I 1 | z.re = r ∧ 1 - Real.sqrt (1 - r ^ 2) ≤ z.im ∧ z.im ≤ r} := rfl

@[simp, grind =] theorem mem_cornerEdgeRight {r : ℝ} {z : ℂ} :
    z ∈ cornerEdgeRight r ↔
      z ∈ closedBall Complex.I 1 ∧ z.re = r ∧ 1 - Real.sqrt (1 - r ^ 2) ≤ z.im ∧ z.im ≤ r :=
  Iff.rfl

/-- The top horizontal boundary edge $R_3$ of `PlanarEuler.cornerBox r`. -/
def cornerEdgeTop (r : ℝ) : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ r ∧ z.im = r}

theorem cornerEdgeTop_def (r : ℝ) :
    cornerEdgeTop r = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ r ∧ z.im = r} := rfl

@[simp, grind =] theorem mem_cornerEdgeTop {r : ℝ} {z : ℂ} :
    z ∈ cornerEdgeTop r ↔ 0 ≤ z.re ∧ z.re ≤ r ∧ z.im = r := Iff.rfl

/-- The left vertical boundary edge $R_4$ of `PlanarEuler.cornerBox r` along the symmetry axis. -/
def cornerEdgeLeft (r : ℝ) : Set ℂ := {z : ℂ | z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ r}

theorem cornerEdgeLeft_def (r : ℝ) :
    cornerEdgeLeft r = {z : ℂ | z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ r} := rfl

@[simp, grind =] theorem mem_cornerEdgeLeft {r : ℝ} {z : ℂ} :
    z ∈ cornerEdgeLeft r ↔ z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ r := Iff.rfl

/-- Quadratic bound on the circular arc height: $1 - \sqrt{1 - r^2} \le r^2$ for $0 \le r \le 1$. -/
theorem one_sub_sqrt_le_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - Real.sqrt (1 - r ^ 2) ≤ r ^ 2 := by
  have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
  linarith [(Real.sqrt_sq h1).symm.trans_le
    (Real.sqrt_le_sqrt (by nlinarith : (1 - r ^ 2) ^ 2 ≤ 1 - r ^ 2))]

/-- Linear bound on the circular arc height: $1 - \sqrt{1 - r^2} \le r$ for $0 \le r \le 1$. -/
theorem one_sub_sqrt_le_self {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - Real.sqrt (1 - r ^ 2) ≤ r := (one_sub_sqrt_le_sq hr0 hr1).trans (by nlinarith)

theorem isOpen_openSquare (δ : ℝ) : IsOpen (openSquare δ) := isOpen_rect 0 δ 0 δ

theorem isOpen_cornerBox (r : ℝ) : IsOpen (cornerBox r) := by
  rw [show cornerBox r = ball Complex.I 1 ∩ openSquare r by ext z; simp]
  exact isOpen_ball.inter (isOpen_openSquare r)

theorem isClosed_closedSquare (δ : ℝ) : IsClosed (closedSquare δ) := by
  rw [show closedSquare δ = Complex.equivRealProdCLM ⁻¹' (Icc 0 δ ×ˢ Icc 0 δ) by
    ext z; simp only [closedSquare, mem_preimage, mem_prod, mem_Icc,
      Complex.equivRealProdCLM_apply, mem_ofPred_eq]; tauto]
  exact (isClosed_Icc.prod isClosed_Icc).preimage Complex.equivRealProdCLM.continuous

theorem isClosed_cornerArcBottom (r : ℝ) : IsClosed (cornerArcBottom r) := by
  rw [show cornerArcBottom r = sphere Complex.I 1 ∩
      Complex.equivRealProdCLM ⁻¹' (Icc 0 r ×ˢ Iic 1) by ext z; simp [and_assoc]]
  exact isClosed_sphere.inter
    ((isClosed_Icc.prod isClosed_Iic).preimage Complex.equivRealProdCLM.continuous)

theorem cornerBox_subset_openSquare {r δ : ℝ} (h : r ≤ δ) : cornerBox r ⊆ openSquare δ :=
  fun _ hz ↦ ⟨hz.2.1, hz.2.2.1.trans_le h, hz.2.2.2.1, hz.2.2.2.2.trans_le h⟩

theorem openSquare_subset_closedSquare (δ : ℝ) : openSquare δ ⊆ closedSquare δ :=
  fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

theorem closure_openSquare_subset (δ : ℝ) : closure (openSquare δ) ⊆ closedSquare δ :=
  closure_minimal (openSquare_subset_closedSquare δ) (isClosed_closedSquare δ)

theorem closure_cornerBox_subset (r : ℝ) :
    closure (cornerBox r) ⊆ closedBall Complex.I 1 ∩ closedSquare r :=
  closure_minimal (fun _ hz ↦ ⟨ball_subset_closedBall hz.1,
    openSquare_subset_closedSquare r (cornerBox_subset_openSquare le_rfl hz)⟩)
    (isClosed_closedBall.inter (isClosed_closedSquare r))

/-- For `r ≤ 1`, `frontier (cornerBox r)` is covered by the four boundary segments. -/
theorem frontier_cornerBox_subset {r : ℝ} (hr1 : r ≤ 1) :
    frontier (cornerBox r) ⊆
      cornerArcBottom r ∪ cornerEdgeRight r ∪ cornerEdgeTop r ∪ cornerEdgeLeft r := by
  intro z hz; rw [(isOpen_cornerBox r).frontier_eq] at hz
  obtain ⟨hball_cl, hre0, hrer, him0, himr⟩ := closure_cornerBox_subset r hz.1
  by_cases hsphere : z ∈ sphere Complex.I 1
  · exact Or.inl (Or.inl (Or.inl ⟨hsphere, hre0, hrer, himr.trans hr1⟩))
  have hball : z ∈ ball Complex.I 1 :=
    lt_of_le_of_ne (mem_closedBall.mp hball_cl) (mem_sphere.not.mp hsphere)
  by_cases hre_eq0 : z.re = 0; · exact Or.inr ⟨hre_eq0, him0, himr⟩
  by_cases hre_eqr : z.re = r
  · refine Or.inl (Or.inl (Or.inr ⟨hball_cl, hre_eqr, ?_, himr⟩))
    have hsq := (mem_closedBall_I_iff z).mp hball_cl; rw [hre_eqr] at hsq
    linarith [(Real.sqrt_sq (by linarith : 0 ≤ 1 - z.im)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith : (1 - z.im) ^ 2 ≤ 1 - r ^ 2))]
  by_cases him_eqr : z.im = r; · exact Or.inl (Or.inr ⟨hre0, hrer, him_eqr⟩)
  exact False.elim (hz.2 ⟨hball, lt_of_le_of_ne hre0 (Ne.symm hre_eq0),
    lt_of_le_of_ne hrer hre_eqr, im_pos_of_mem_ball_I hball, lt_of_le_of_ne himr him_eqr⟩)

/-- Exact two-dimensional Lebesgue measure of `PlanarEuler.openSquare δ`. -/
theorem volume_openSquare {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (openSquare δ) = ENNReal.ofReal (δ ^ 2) := by
  simpa [openSquare, sq] using volume_rect (a := 0) (b := δ) (c := 0) (d := δ) hδ

/-- For every `r > 0`, `PlanarEuler.cornerBox r` has strictly smaller area than $r^2$. -/
theorem volume_cornerBox_lt {r : ℝ} (hr : 0 < r) :
    volume (cornerBox r) < ENNReal.ofReal (r ^ 2) := by
  set ε : ℝ := min (r / 2) (r ^ 2 / 16); have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let W : Set ℂ := {z : ℂ | r / 2 < z.re ∧ z.re < r ∧ 0 < z.im ∧ z.im < ε}
  have hW_pos : 0 < volume W := (isOpen_rect (r / 2) r 0 ε).measure_pos volume
    ⟨⟨3 * r / 4, ε / 2⟩, by dsimp [W]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  have hdisj : Disjoint (cornerBox r) W := disjoint_left.mpr fun z hzB hzW ↦ by
    nlinarith [(mem_ball_I_iff z).mp hzB.1, hzW.1,
      hzW.2.2.2.trans_le (min_le_right (r / 2) (r ^ 2 / 16)), sq_nonneg z.im]
  have hle : volume (cornerBox r) + volume W ≤ ENNReal.ofReal (r ^ 2) := by
    rw [← measure_union hdisj (isOpen_rect (r / 2) r 0 ε).measurableSet, ← volume_openSquare hr.le]
    exact measure_mono (union_subset (cornerBox_subset_openSquare le_rfl) fun _ hz ↦
      ⟨by linarith [hz.1], hz.2.1, hz.2.2.1,
        hz.2.2.2.trans_le ((min_le_left _ _).trans (by linarith))⟩)
  exact lt_of_lt_of_le (ENNReal.lt_add_right
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hle)) hW_pos.ne') hle

end Geometry

/-! ## 2. Half-Disk Flows and Non-Exiting Flow Tubes -/

section FlowTube

/-- A jointly continuous flow `Φ` on `[0, s] × closedBall Complex.I 1` with `Φ 0 = id` whose time
slices fix `0` and preserve the closed disk, interior ball, boundary circle, `{z | 0 < z.re}`, and
`{z | z.re = 0}`, with `Φ s` a bijection of the closed disk preserving `{z | 0 < z.re}` both ways.
-/
def IsHalfDiskFlow (Φ : ℝ → ℂ → ℂ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ContinuousOn (fun p : ℝ × ℂ ↦ Φ p.1 p.2) (Icc 0 s ×ˢ closedBall Complex.I 1) ∧
  (∀ x ∈ closedBall Complex.I 1, Φ 0 x = x) ∧
  (∀ τ ∈ Icc 0 s, Φ τ 0 = 0 ∧ MapsTo (Φ τ) (closedBall Complex.I 1) (closedBall Complex.I 1) ∧
    MapsTo (Φ τ) (ball Complex.I 1) (ball Complex.I 1) ∧
    MapsTo (Φ τ) (sphere Complex.I 1) (sphere Complex.I 1) ∧
    (∀ x ∈ closedBall Complex.I 1, 0 < x.re → 0 < (Φ τ x).re) ∧
    (∀ x ∈ closedBall Complex.I 1, x.re = 0 → (Φ τ x).re = 0)) ∧
  BijOn (Φ s) (closedBall Complex.I 1) (closedBall Complex.I 1) ∧
  (∀ x ∈ closedBall Complex.I 1, 0 < (Φ s x).re ↔ 0 < x.re)

@[grind =] theorem isHalfDiskFlow_iff {Φ : ℝ → ℂ → ℂ} {s : ℝ} :
    IsHalfDiskFlow Φ s ↔ 0 ≤ s ∧
      ContinuousOn (fun p : ℝ × ℂ ↦ Φ p.1 p.2) (Icc 0 s ×ˢ closedBall Complex.I 1) ∧
      (∀ x ∈ closedBall Complex.I 1, Φ 0 x = x) ∧
      (∀ τ ∈ Icc 0 s, Φ τ 0 = 0 ∧ MapsTo (Φ τ) (closedBall Complex.I 1) (closedBall Complex.I 1) ∧
        MapsTo (Φ τ) (ball Complex.I 1) (ball Complex.I 1) ∧
        MapsTo (Φ τ) (sphere Complex.I 1) (sphere Complex.I 1) ∧
        (∀ x ∈ closedBall Complex.I 1, 0 < x.re → 0 < (Φ τ x).re) ∧
        (∀ x ∈ closedBall Complex.I 1, x.re = 0 → (Φ τ x).re = 0)) ∧
      BijOn (Φ s) (closedBall Complex.I 1) (closedBall Complex.I 1) ∧
      (∀ x ∈ closedBall Complex.I 1, 0 < (Φ s x).re ↔ 0 < x.re) := Iff.rfl

private lemma IsHalfDiskFlow.continuousOn_slice {Φ : ℝ → ℂ → ℂ} {s τ : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hτ : τ ∈ Icc 0 s) : ContinuousOn (Φ τ) (closedBall Complex.I 1) :=
  hΦ.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hτ, hx⟩

private lemma IsHalfDiskFlow.continuousOn_traj {Φ : ℝ → ℂ → ℂ} {s : ℝ} {x : ℂ}
    (hΦ : IsHalfDiskFlow Φ s) (hx : x ∈ closedBall Complex.I 1) :
    ContinuousOn (fun τ ↦ Φ τ x) (Icc 0 s) :=
  hΦ.2.1.comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hx⟩

private lemma IsHalfDiskFlow.nonneg_re {Φ : ℝ → ℂ → ℂ} {s τ : ℝ} {x : ℂ}
    (hΦ : IsHalfDiskFlow Φ s) (hτ : τ ∈ Icc 0 s) (hx : x ∈ closedBall Complex.I 1)
    (hre : 0 ≤ x.re) : 0 ≤ (Φ τ x).re :=
  hre.lt_or_eq.elim (fun h ↦ ((hΦ.2.2.2.1 τ hτ).2.2.2.2.1 x hx h).le) fun h ↦ by
    rw [(hΦ.2.2.2.1 τ hτ).2.2.2.2.2 x hx h.symm]

private noncomputable def IsHalfDiskFlow.homeomorph {Φ : ℝ → ℂ → ℂ} {s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) : closedBall (Complex.I : ℂ) 1 ≃ₜ closedBall (Complex.I : ℂ) 1 := by
  have hcont : Continuous hΦ.2.2.2.2.1.equiv := Continuous.subtype_mk
    ((hΦ.continuousOn_slice ⟨hΦ.1, le_rfl⟩).comp_continuous continuous_subtype_val fun x ↦ x.2) _
  have : CompactSpace (closedBall (Complex.I : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall Complex.I 1)
  exact hcont.homeoOfEquivCompactToT2

private lemma IsHalfDiskFlow.tube_nhds {Φ : ℝ → ℂ → ℂ} {s : ℝ} {x₀ : ℂ} {W : Set ℂ}
    (hΦ : IsHalfDiskFlow Φ s) (hx₀ : x₀ ∈ closedBall Complex.I 1) (hW : IsOpen W)
    (hstay : ∀ τ ∈ Icc 0 s, Φ τ x₀ ∈ W) : ∃ U : Set ℂ, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U ∩ closedBall Complex.I 1, ∀ τ ∈ Icc 0 s, Φ τ x ∈ W := by
  have hmem : (fun p : ℝ × ℂ ↦ Φ p.1 p.2) ⁻¹' W ∈
      𝓝ˢ[Icc 0 s ×ˢ closedBall Complex.I 1] (Icc 0 s ×ˢ {x₀}) :=
    mem_nhdsSetWithin_iff_forall.mpr fun ⟨τ, x⟩ ⟨hτ, hx⟩ ↦ by
      rcases mem_singleton_iff.mp hx with rfl
      exact hΦ.2.1 (τ, x) ⟨hτ, hx₀⟩ (hW.mem_nhds (hstay τ hτ))
  obtain ⟨u, hu, hprod⟩ := generalized_tube_lemma_right isCompact_Icc isCompact_singleton hmem
  rw [nhdsSetWithin_singleton, mem_nhdsWithin] at hu
  obtain ⟨U, hU_open, hx₀U, hU_sub⟩ := hu
  exact ⟨U, hU_open, hx₀U, fun x hx τ hτ ↦ hprod (show (τ, x) ∈ _ from ⟨hτ, hU_sub hx⟩)⟩

private lemma IsHalfDiskFlow.preimage_mem_closure {Φ : ℝ → ℂ → ℂ} {s : ℝ} {A : Set ℂ} {x : ℂ}
    (hΦ : IsHalfDiskFlow Φ s) (hA : A ⊆ closedBall Complex.I 1)
    (hx : x ∈ closedBall Complex.I 1) (hz : Φ s x ∈ closure (Φ s '' A)) : x ∈ closure A := by
  let e := hΦ.homeomorph; let K := closedBall (Complex.I : ℂ) 1; let A' : Set K := (↑) ⁻¹' A
  have hcl_sub : (⟨Φ s x, (hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).2.1 hx⟩ : K) ∈ closure (e '' A') :=
    Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨_, ⟨y, hyA, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz ε hε
      exact ⟨e ⟨y, hA hyA⟩, ⟨⟨y, hA hyA⟩, hyA, rfl⟩, hdist⟩
  have hcl_x : (⟨x, hx⟩ : K) ∈ closure A' := by
    have h2 : e.symm '' (e '' A') = A' := Equiv.symm_image_image e.toEquiv A'
    have h3 : e.symm ⟨Φ s x, (hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).2.1 hx⟩ ∈
        e.symm '' closure (e '' A') := ⟨_, hcl_sub, rfl⟩
    rw [e.symm.image_closure, h2, show e.symm ⟨Φ s x, _⟩ = ⟨x, hx⟩ from e.symm_apply_eq.mpr rfl]
      at h3
    exact h3
  exact Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl_x ε hε; exact ⟨y.1, hy, hdist⟩

/-- The **non-exiting flow tube** $\tilde{U}_T^s$: the image at time `s` of points in
`PlanarEuler.cornerBox r` whose trajectories stay inside `PlanarEuler.openSquare δ` on `[0, s]`. -/
def nonExitingTube (Φ : ℝ → ℂ → ℂ) (r δ s : ℝ) : Set ℂ :=
  {z | ∃ x ∈ cornerBox r, Φ s x = z ∧ ∀ τ ∈ Icc 0 s, Φ τ x ∈ openSquare δ}

theorem nonExitingTube_def (Φ : ℝ → ℂ → ℂ) (r δ s : ℝ) :
    nonExitingTube Φ r δ s =
      {z | ∃ x ∈ cornerBox r, Φ s x = z ∧ ∀ τ ∈ Icc 0 s, Φ τ x ∈ openSquare δ} := rfl

@[simp, grind =] theorem mem_nonExitingTube {Φ : ℝ → ℂ → ℂ} {r δ s : ℝ} {z : ℂ} :
    z ∈ nonExitingTube Φ r δ s ↔
      ∃ x ∈ cornerBox r, Φ s x = z ∧ ∀ τ ∈ Icc 0 s, Φ τ x ∈ openSquare δ := Iff.rfl

theorem nonExitingTube_subset_openSquare {Φ : ℝ → ℂ → ℂ} {r δ s : ℝ} (hs : 0 ≤ s) :
    nonExitingTube Φ r δ s ⊆ openSquare δ := by rintro _ ⟨_, _, rfl, h⟩; exact h s ⟨hs, le_rfl⟩

theorem nonExitingTube_subset_image {Φ : ℝ → ℂ → ℂ} {r δ s : ℝ} :
    nonExitingTube Φ r δ s ⊆ Φ s '' cornerBox r := by rintro _ ⟨x, hx, rfl, _⟩; exact ⟨x, hx, rfl⟩

private lemma IsHalfDiskFlow.closure_nonExitingTube_stay {Φ : ℝ → ℂ → ℂ} {r δ s : ℝ} {x : ℂ}
    (hΦ : IsHalfDiskFlow Φ s) (hxK : x ∈ closedBall Complex.I 1)
    (hz_cl : Φ s x ∈ closure (nonExitingTube Φ r δ s)) :
    x ∈ closure (cornerBox r) ∧ ∀ τ ∈ Icc 0 s, Φ τ x ∈ closedSquare δ := by
  let A : Set ℂ := {y ∈ cornerBox r | ∀ τ ∈ Icc 0 s, Φ τ y ∈ openSquare δ}
  have hA_sub : A ⊆ closedBall Complex.I 1 := fun _ hy ↦ ball_subset_closedBall hy.1.1
  have hx_clA : x ∈ closure A := hΦ.preimage_mem_closure hA_sub hxK (by
    rwa [show Φ s '' A = nonExitingTube Φ r δ s by
      ext w; exact ⟨by rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨y, h1, rfl, h2⟩,
        by rintro ⟨y, h1, rfl, h2⟩; exact ⟨y, ⟨h1, h2⟩, rfl⟩⟩])
  refine ⟨closure_mono (fun (_ : ℂ) (hy : _ ∈ A) ↦ hy.1) hx_clA, fun τ hτ ↦ closure_minimal
    (by rintro _ ⟨y, hy, rfl⟩; exact openSquare_subset_closedSquare δ (hy.2 τ hτ))
    (isClosed_closedSquare δ)
    (((hΦ.continuousOn_slice hτ x hxK).mono hA_sub).mem_closure_image hx_clA)⟩

/-- Under `PlanarEuler.IsHalfDiskFlow Φ s`, the non-exiting flow tube is open in `ℂ`. -/
theorem isOpen_nonExitingTube {Φ : ℝ → ℂ → ℂ} {r δ s : ℝ} (hΦ : IsHalfDiskFlow Φ s) :
    IsOpen (nonExitingTube Φ r δ s) := by
  let K := closedBall (Complex.I : ℂ) 1
  let A : Set ℂ := {x ∈ cornerBox r | ∀ τ ∈ Icc 0 s, Φ τ x ∈ openSquare δ}
  have hA_open : IsOpen A := isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦ by
    obtain ⟨U, hU, hx₀U, hstay⟩ :=
      hΦ.tube_nhds (ball_subset_closedBall hx₀.1.1) (isOpen_openSquare δ) hx₀.2
    exact ⟨U ∩ cornerBox r, fun x ⟨h1, h2⟩ ↦ ⟨h2, hstay x ⟨h1, ball_subset_closedBall h2.1⟩⟩,
      hU.inter (isOpen_cornerBox r), ⟨hx₀U, hx₀.1⟩⟩
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
    (hΦ.homeomorph.isOpenMap _ (hA_open.preimage continuous_subtype_val))
  rw [show nonExitingTube Φ r δ s = V ∩ ball Complex.I 1 by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨x, hxB, rfl, hstay⟩
      have hm : hΦ.homeomorph ⟨x, ball_subset_closedBall hxB.1⟩ ∈
          hΦ.homeomorph '' (((↑) : K → ℂ) ⁻¹' A) := ⟨⟨x, _⟩, ⟨hxB, hstay⟩, rfl⟩
      rw [← hV_eq] at hm; exact ⟨hm, (hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).2.2.1 hxB.1⟩
    · rintro ⟨hzV, hzB⟩
      have hm : (⟨z, ball_subset_closedBall hzB⟩ : K) ∈ ((↑) : K → ℂ) ⁻¹' V := hzV
      rw [hV_eq] at hm; obtain ⟨⟨x, _⟩, ⟨hxB, hstay⟩, hx_eq⟩ := hm
      exact ⟨x, hxB, congrArg Subtype.val hx_eq, hstay⟩]
  exact hV_open.inter isOpen_ball

/-- If `Φ s` preserves the area of `PlanarEuler.cornerBox r`, then the non-exiting flow tube has
area strictly less than $r^2$. -/
theorem volume_nonExitingTube_lt {Φ : ℝ → ℂ → ℂ} {r δ s : ℝ} (hr : 0 < r)
    (hvol : volume (Φ s '' cornerBox r) = volume (cornerBox r)) :
    volume (nonExitingTube Φ r δ s) < ENNReal.ofReal (r ^ 2) :=
  (measure_mono nonExitingTube_subset_image).trans_lt (by rw [hvol]; exact volume_cornerBox_lt hr)

end FlowTube

/-! ## 3. Boundary Localization and Segment Classification -/

section BoundaryLocalization

private lemma IsHalfDiskFlow.axis_no_downward {Φ v : ℝ → ℂ → ℂ} {δ s τ c : ℝ} {x : ℂ}
    (hΦ : IsHalfDiskFlow Φ s) (hxK : x ∈ closedBall Complex.I 1) (hx_re : x.re = 0)
    (hτ : τ ∈ Icc 0 s)
    (hODE : ∀ y ∈ closedBall Complex.I 1, ∀ t ∈ Icc 0 s,
      HasDerivAt (fun u ↦ Φ u y) (v t (Φ t y)) t)
    (haxis : ∀ t ∈ Icc 0 s, ∀ y ∈ Ioo 0 (2 * δ), 0 < (v t ⟨0, y⟩).im)
    (hc : c ∈ Ioo 0 (2 * δ)) (h1 : c < (Φ τ x).im) (h2 : (Φ s x).im ≤ c) : False :=
  no_downward_crossing (c := c) hτ.2
    (show ContinuousOn (fun u ↦ (Φ u x).im) (Icc τ s) from
      Complex.continuous_im.comp_continuousOn
        ((hΦ.continuousOn_traj hxK).mono (Icc_subset_Icc_left hτ.1)))
    h1 h2 fun u hu hu_eq ↦ by
      have hu_cc : u ∈ Icc 0 s := ⟨hτ.1.trans hu.1.le, hu.2⟩
      have hΦ_eq : Φ u x = ⟨0, c⟩ :=
        Complex.ext ((hΦ.2.2.2.1 u hu_cc).2.2.2.2.2 x hxK hx_re) hu_eq
      exact ⟨(v u ⟨0, c⟩).im, haxis u hu_cc c hc,
        by simpa [hΦ_eq] using hasDerivAt_im (hODE x hxK u hu_cc)⟩

/-- **Boundary localization theorem**: under inward horizontal velocity on $\{x_1 = \delta\}$ and
upward vertical velocity on $\{x_2 = \delta\}$, every boundary point of the non-exiting tube lies
either in $\Phi_s(\partial V_r)$ or on $[0, \delta] \times \{\delta\}$. -/
theorem frontier_nonExitingTube_subset {Φ v : ℝ → ℂ → ℂ} {r δ s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hrδ : r < δ)
    (hODE : ∀ x ∈ closedBall Complex.I 1, ∀ τ ∈ Icc 0 s,
      HasDerivAt (fun t ↦ Φ t x) (v τ (Φ τ x)) τ)
    (hright : ∀ τ ∈ Icc 0 s, ∀ z : ℂ, z.re = δ → 0 < z.im → z.im ≤ δ → (v τ z).re < 0)
    (htop : ∀ τ ∈ Icc 0 s, ∀ z : ℂ, 0 < z.re → z.re ≤ δ → z.im = δ → 0 < (v τ z).im) :
    frontier (nonExitingTube Φ r δ s) ⊆
      (Φ s '' frontier (cornerBox r)) ∪ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ ∧ z.im = δ} := by
  intro z hz; rw [(isOpen_nonExitingTube hΦ).frontier_eq] at hz; obtain ⟨hz_cl, hz_not⟩ := hz
  have hsubK : nonExitingTube Φ r δ s ⊆ closedBall Complex.I 1 := by
    rintro _ ⟨y, hy, rfl, _⟩; exact (hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).2.1 (ball_subset_closedBall hy.1)
  obtain ⟨x, hxK, hΦsx⟩ := hΦ.2.2.2.2.1.2.2 (closure_minimal hsubK isClosed_closedBall hz_cl)
  obtain ⟨hx_clB, hstay_cl⟩ := hΦ.closure_nonExitingTube_stay hxK (by rwa [hΦsx])
  by_cases hxB : x ∈ cornerBox r
  · right
    have hex : ∃ τ ∈ Icc 0 s, Φ τ x ∉ openSquare δ := by
      by_contra hall; push Not at hall; exact hz_not ⟨x, hxB, hΦsx, hall⟩
    obtain ⟨τ, hτ, hnot_open⟩ := hex; have hclτ := hstay_cl τ hτ
    have hre_pos : 0 < (Φ τ x).re := (hΦ.2.2.2.1 τ hτ).2.2.2.2.1 x hxK hxB.2.1
    have him_pos : 0 < (Φ τ x).im := im_pos_of_mem_ball_I ((hΦ.2.2.2.1 τ hτ).2.2.1 hxB.1)
    have hnot_re : (Φ τ x).re < δ := by_contra fun hge ↦ by
      have heq : (Φ τ x).re = δ := le_antisymm hclτ.2.1 (not_lt.mp hge)
      have hτ_pos : 0 < τ := hτ.1.lt_or_eq.resolve_right fun h0 ↦ by
        subst h0; rw [hΦ.2.2.1 x hxK] at heq; linarith [hxB.2.2.1]
      exact not_hasDerivAt_neg_of_max_left hτ_pos hτ.2 (hasDerivAt_re (hODE x hxK τ hτ))
        (hright τ hτ (Φ τ x) heq him_pos hclτ.2.2.2)
        fun t ht ↦ by rw [heq]; exact (hstay_cl t ht).2.1
    have him_eq : (Φ τ x).im = δ := by_contra fun hne ↦
      hnot_open ⟨hre_pos, hnot_re, him_pos, lt_of_le_of_ne hclτ.2.2.2 hne⟩
    have hτ_eq_s : τ = s := by_contra fun hne ↦
      not_hasDerivAt_pos_of_max_right hτ.1 (lt_of_le_of_ne hτ.2 hne)
        (hasDerivAt_im (hODE x hxK τ hτ)) (htop τ hτ (Φ τ x) hre_pos hclτ.2.1 him_eq)
        fun t ht ↦ by rw [him_eq]; exact (hstay_cl t ht).2.2.2
    subst hτ_eq_s; rw [hΦsx] at hclτ him_eq; exact ⟨hclτ.1, hclτ.2.1, him_eq⟩
  · left; exact ⟨x, by rw [(isOpen_cornerBox r).frontier_eq]; exact ⟨hx_clB, hxB⟩, hΦsx⟩

/-- **Top edge elimination**: if every trajectory from `cornerEdgeTop r` crosses above height `δ`
on `[0, s)`, its time-`s` image is disjoint from `closure (nonExitingTube Φ r δ s)`. -/
theorem image_cornerEdgeTop_inter_closure_nonExitingTube_eq_empty {Φ : ℝ → ℂ → ℂ} {r δ s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (htop_exit : ∀ x ∈ cornerEdgeTop r, ∃ τ ∈ Ico 0 s, δ < (Φ τ x).im) :
    (Φ s '' cornerEdgeTop r) ∩ closure (nonExitingTube Φ r δ s) = ∅ := by
  ext z; simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨x, hx, rfl⟩ hz_cl
  obtain ⟨τ, hτ, hgt⟩ := htop_exit x hx
  linarith [((hΦ.closure_nonExitingTube_stay
    (by rw [mem_closedBall_I_iff, hx.2.2]; nlinarith [hx.1, hx.2.1]) hz_cl).2 τ
    ⟨hτ.1, hτ.2.le⟩).2.2.2]

/-- **Bottom arc invariance**: if the horizontal velocity is nonpositive along
`PlanarEuler.cornerArcBottom r` on `[0, s]`, then `Φ s` maps `cornerArcBottom r` into itself. -/
theorem image_cornerArcBottom_subset {Φ v : ℝ → ℂ → ℂ} {r s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hr0 : 0 < r) (hr1 : r < 1)
    (hODE : ∀ x ∈ closedBall Complex.I 1, ∀ τ ∈ Icc 0 s,
      HasDerivAt (fun t ↦ Φ t x) (v τ (Φ τ x)) τ)
    (harc : ∀ τ ∈ Icc 0 s, ∀ z ∈ cornerArcBottom r, (v τ z).re ≤ 0) :
    Φ s '' cornerArcBottom r ⊆ cornerArcBottom r := by
  have hstrict : ∀ x ∈ cornerArcBottom r, x.re < r → Φ s x ∈ cornerArcBottom r := by
    intro x hx hx_lt
    have hxK : x ∈ closedBall Complex.I 1 := sphere_subset_closedBall hx.1
    have hcont_t := hΦ.continuousOn_traj hxK
    have him_lt1 : ∀ τ₀ ∈ Icc 0 s, (∀ t ∈ Icc 0 τ₀, (Φ t x).re ≤ r) →
        ∀ t ∈ Icc 0 τ₀, (Φ t x).im < 1 := fun τ₀ hτ₀ hle_r t ht ↦ by
      have hne1 : ∀ u ∈ Icc 0 τ₀, (Φ u x).im ≠ 1 := fun u hu heq1 ↦ by
        have hsq := (mem_sphere_I_iff (Φ u x)).mp
          ((hΦ.2.2.2.1 u ⟨hu.1, hu.2.trans hτ₀.2⟩).2.2.2.1 hx.1)
        rw [heq1] at hsq
        nlinarith [hΦ.nonneg_re ⟨hu.1, hu.2.trans hτ₀.2⟩ hxK hx.2.1, hle_r u hu]
      by_contra hge1
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht.1
        (Complex.continuous_im.comp_continuousOn
          (hcont_t.mono (Icc_subset_Icc_right (ht.2.trans hτ₀.2))))
        ⟨by dsimp; rw [hΦ.2.2.1 x hxK]; exact hx.2.2.2, not_lt.mp hge1⟩
      exact hne1 u ⟨hu.1, hu.2.trans ht.2⟩ hu_eq
    have hre_le_all : ∀ t ∈ Icc 0 s, (Φ t x).re ≤ r := by
      by_contra hall; push Not at hall
      have hcont_re : ContinuousOn (fun t ↦ (Φ t x).re) (Icc 0 s) :=
        Complex.continuous_re.comp_continuousOn hcont_t
      obtain ⟨τ₀, hτ₀, hτ₀_eq, hre_le_τ₀⟩ := exists_first_hit hcont_re
        (by rw [hΦ.2.2.1 x hxK]; exact hx_lt)
        (by obtain ⟨t, ht, hgt⟩ := hall; exact ⟨t, ht, hgt.le⟩)
      have hanti : AntitoneOn (fun t ↦ (Φ t x).re) (Icc 0 τ₀) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 τ₀) (hcont_re.mono (Icc_subset_Icc_right hτ₀.2))
          (fun t ht ↦ have ht0 := interior_subset ht
            (hasDerivAt_re (hODE x hxK t ⟨ht0.1, ht0.2.trans hτ₀.2⟩))
              |>.differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht0 : t ∈ Icc 0 τ₀ := interior_subset ht
            have ht_cc : t ∈ Icc 0 s := ⟨ht0.1, ht0.2.trans hτ₀.2⟩
            rw [(hasDerivAt_re (hODE x hxK t ht_cc)).deriv]
            exact harc t ht_cc (Φ t x) ⟨(hΦ.2.2.2.1 t ht_cc).2.2.2.1 hx.1,
              hΦ.nonneg_re ht_cc hxK hx.2.1, hre_le_τ₀ t ht0,
              (him_lt1 τ₀ ⟨hτ₀.1.le, hτ₀.2⟩ hre_le_τ₀ t ht0).le⟩)
      have hle0 : (Φ τ₀ x).re ≤ (Φ 0 x).re := hanti ⟨le_rfl, hτ₀.1.le⟩ ⟨hτ₀.1.le, le_rfl⟩ hτ₀.1.le
      rw [hΦ.2.2.1 x hxK, hτ₀_eq] at hle0; linarith
    exact ⟨(hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).2.2.2.1 hx.1, hΦ.nonneg_re ⟨hΦ.1, le_rfl⟩ hxK hx.2.1,
      hre_le_all s ⟨hΦ.1, le_rfl⟩, (him_lt1 s ⟨hΦ.1, le_rfl⟩ hre_le_all s ⟨hΦ.1, le_rfl⟩).le⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases hx.2.2.1.lt_or_eq with hx_lt | hx_eq
  · exact hstrict x hx hx_lt
  · let g : ℝ → ℂ := fun u ↦ ⟨u, 1 - Real.sqrt (1 - u ^ 2)⟩
    have hg_cont : Continuous g := continuous_mk_prod.comp (continuous_id.prodMk
      (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))))
    have hgr : g r = x := Complex.ext hx_eq.symm <| by
      have hsq := (mem_sphere_I_iff x).mp hx.1; rw [hx_eq] at hsq
      have h2 : 1 - x.im = Real.sqrt (1 - r ^ 2) := by
        rw [← Real.sqrt_sq (by linarith [hx.2.2.2] : 0 ≤ 1 - x.im)]; congr 1; linarith
      dsimp [g]; linarith
    have hg_sub : g '' Ico 0 r ⊆ {y ∈ cornerArcBottom r | y.re < r} := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨⟨(mem_sphere_I_iff _).mpr ?_, hu.1, hu.2.le, by simp [g]⟩, hu.2⟩
      simp only [g, sub_sub_cancel_left, neg_sq,
        Real.sq_sqrt (by nlinarith [hu.1, hu.2] : 0 ≤ 1 - u ^ 2), add_sub_cancel]
    exact closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hstrict y hy.1 hy.2)
      (isClosed_cornerArcBottom r)
      (((hΦ.continuousOn_slice ⟨hΦ.1, le_rfl⟩ x (sphere_subset_closedBall hx.1)).mono
        fun (_ : ℂ) (hy : _ ∈ {y ∈ cornerArcBottom r | y.re < r}) ↦
          sphere_subset_closedBall hy.1.1).mem_closure_image <|
        closure_mono hg_sub <| hgr ▸ hg_cont.continuousWithinAt.mem_closure_image
          (by rw [closure_Ico hr0.ne]; exact ⟨hr0.le, le_rfl⟩))

/-- If the vertical velocity on the symmetry axis is strictly positive on `(0, 2 * δ)` and the
trajectory from `(0, r)` exceeds height `δ` at some `τ₀ ∈ [0, s)`, then `(Φ s ⟨0, r⟩).im > δ`. -/
theorem axis_lt_im_of_exists_lt_im {Φ v : ℝ → ℂ → ℂ} {r δ s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 0 < δ)
    (hODE : ∀ x ∈ closedBall Complex.I 1, ∀ τ ∈ Icc 0 s,
      HasDerivAt (fun t ↦ Φ t x) (v τ (Φ τ x)) τ)
    (haxis : ∀ τ ∈ Icc 0 s, ∀ y ∈ Ioo 0 (2 * δ), 0 < (v τ ⟨0, y⟩).im)
    (hcross : ∃ τ₀ ∈ Ico 0 s, δ < (Φ τ₀ ⟨0, r⟩).im) : δ < (Φ s ⟨0, r⟩).im := by
  obtain ⟨τ₀, hτ₀, hgt⟩ := hcross
  by_contra hle; set c : ℝ := min (((Φ τ₀ ⟨0, r⟩).im + δ) / 2) (3 * δ / 2)
  have hc_gt : δ < c := lt_min (by linarith) (by linarith)
  exact hΦ.axis_no_downward (by rw [mem_closedBall_I_iff]; dsimp; nlinarith) rfl ⟨hτ₀.1, hτ₀.2.le⟩
    hODE haxis ⟨hδ.trans hc_gt, (min_le_right _ _).trans_lt (by linarith)⟩
    ((min_le_left _ _).trans_lt (by linarith)) ((not_lt.mp hle).trans hc_gt.le)

/-- **Left axis coverage**: if `(Φ s ⟨0, r⟩).im ≥ δ`, then `Φ s '' cornerEdgeLeft r` covers
`{0} × [0, δ]`. -/
theorem axis_segment_subset_image_cornerEdgeLeft {Φ : ℝ → ℂ → ℂ} {r δ s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hreach : δ ≤ (Φ s ⟨0, r⟩).im) :
    {z : ℂ | z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ δ} ⊆ Φ s '' cornerEdgeLeft r := by
  rintro z ⟨hz_re, hz_im0, hz_imδ⟩
  have hg_cont : ContinuousOn (fun y ↦ (Φ s ⟨0, y⟩).im) (Icc 0 r) :=
    Complex.continuous_im.comp_continuousOn ((hΦ.continuousOn_slice ⟨hΦ.1, le_rfl⟩).comp
      (continuous_mk_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ by rw [mem_closedBall_I_iff]; dsimp; nlinarith [hy.1, hy.2])
  obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hr0 hg_cont
    ⟨by simpa [show (⟨0, 0⟩ : ℂ) = 0 from Complex.ext rfl rfl,
      (hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).1] using hz_im0, hz_imδ.trans hreach⟩
  exact ⟨⟨0, y⟩, ⟨rfl, hy.1, hy.2⟩, Complex.ext (by
    rw [hz_re]; exact (hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).2.2.2.2.2 ⟨0, y⟩
      (by rw [mem_closedBall_I_iff]; dsimp; nlinarith [hy.1, hy.2]) rfl) hgy⟩

/-- **Left axis interior strip**: under upward axis velocity on `(0, 2 * δ)` and axis reach
`δ ≤ (Φ s ⟨0, r⟩).im`, every `(0, β)` with `β ∈ (0, δ)` admits a right half-ball inside
`PlanarEuler.nonExitingTube Φ r δ s`. -/
theorem exists_rightHalfBall_subset_nonExitingTube {Φ v : ℝ → ℂ → ℂ} {r δ s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hODE : ∀ x ∈ closedBall Complex.I 1, ∀ τ ∈ Icc 0 s,
      HasDerivAt (fun t ↦ Φ t x) (v τ (Φ τ x)) τ)
    (haxis : ∀ τ ∈ Icc 0 s, ∀ y ∈ Ioo 0 (2 * δ), 0 < (v τ ⟨0, y⟩).im)
    (hreach : δ ≤ (Φ s ⟨0, r⟩).im) :
    ∀ β ∈ Ioo 0 δ, ∃ ε > 0, {z : ℂ | 0 < z.re ∧ ‖z - ⟨0, β⟩‖ < ε} ⊆ nonExitingTube Φ r δ s := by
  intro β hβ
  obtain ⟨x₀, hx₀_left, hx₀_eq⟩ := axis_segment_subset_image_cornerEdgeLeft hΦ hr0.le hr1 hreach
    (show (⟨0, β⟩ : ℂ) ∈ _ from ⟨rfl, hβ.1.le, hβ.2.le⟩)
  have hx₀_re : x₀.re = 0 := hx₀_left.1
  have hx₀_im_pos : 0 < x₀.im := hx₀_left.2.1.lt_or_eq.resolve_right fun h0 ↦ by
    rw [show x₀ = 0 from Complex.ext hx₀_re h0.symm, (hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).1] at hx₀_eq
    have him := congrArg Complex.im hx₀_eq; simp only [Complex.zero_im] at him; linarith [hβ.1]
  have hx₀_im_lt : x₀.im < r := hx₀_left.2.2.lt_or_eq.resolve_right fun hr ↦ by
    rw [show x₀ = ⟨0, r⟩ from Complex.ext hx₀_re hr] at hx₀_eq
    have him := congrArg Complex.im hx₀_eq; dsimp at him; linarith [hβ.2]
  have hx₀_ball : x₀ ∈ ball Complex.I 1 := by rw [mem_ball_I_iff, hx₀_re]; nlinarith
  have hx₀K : x₀ ∈ closedBall Complex.I 1 := ball_subset_closedBall hx₀_ball
  obtain ⟨U₀, hU₀_open, hx₀U₀, hU₀_stay⟩ := hΦ.tube_nhds hx₀K (isOpen_re_lt_im_Ioo δ δ) fun τ hτ ↦
    ⟨by rw [(hΦ.2.2.2.1 τ hτ).2.2.2.2.2 x₀ hx₀K hx₀_re]; exact hδ0,
     im_pos_of_mem_ball_I ((hΦ.2.2.2.1 τ hτ).2.2.1 hx₀_ball), by_contra fun hge ↦
      hΦ.axis_no_downward (c := (β + δ) / 2) hx₀K hx₀_re hτ hODE haxis
        ⟨by linarith [hβ.1, hβ.2], by linarith [hβ.2]⟩
        (by linarith [not_lt.mp hge, hβ.2]) (by rw [hx₀_eq]; dsimp; linarith [hβ.2])⟩
  have hβ_ball : (⟨0, β⟩ : ℂ) ∈ ball Complex.I 1 := by
    rw [mem_ball_I_iff]; dsimp; nlinarith [hβ.1, hβ.2]
  have hβK : (⟨0, β⟩ : ℂ) ∈ closedBall Complex.I 1 := ball_subset_closedBall hβ_ball
  obtain ⟨ε₁, hε₁, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (⟨0, β⟩ : ℂ) hβ_ball
  let e := hΦ.homeomorph; let W₁ : Set ℂ := ball Complex.I 1 ∩ {w | w.re < r ∧ 0 < w.im ∧ w.im < r}
  obtain ⟨ε₂, hε₂, hball_inv⟩ := Metric.mem_nhds_iff.mp
    ((continuous_subtype_val.comp e.symm.continuous).continuousAt
      (x := ⟨⟨0, β⟩, hβK⟩) <| by
        change W₁ ∩ U₀ ∈ 𝓝 (e.symm ⟨⟨0, β⟩, hβK⟩ : ℂ)
        rw [show (e.symm ⟨⟨0, β⟩, hβK⟩ : ℂ) = x₀ by
          rw [← show e ⟨x₀, hx₀K⟩ = ⟨⟨0, β⟩, hβK⟩ from Subtype.ext hx₀_eq, e.symm_apply_apply]]
        exact ((isOpen_ball.inter (isOpen_re_lt_im_Ioo r r)).inter hU₀_open).mem_nhds
          ⟨⟨hx₀_ball, by rw [hx₀_re]; exact hr0, hx₀_im_pos, hx₀_im_lt⟩, hx₀U₀⟩)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z ⟨hz_re, hz_norm⟩ ↦ ?_⟩
  have hzK : z ∈ closedBall Complex.I 1 := ball_subset_closedBall (hball_sub (mem_ball.mpr
    (by rw [Complex.dist_eq]; exact hz_norm.trans_le (min_le_left _ _))))
  let x : ℂ := (e.symm ⟨z, hzK⟩ : ℂ); have hxK : x ∈ closedBall Complex.I 1 := (e.symm ⟨z, hzK⟩).2
  have hΦsx : Φ s x = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzK⟩)
  have hx_mem : x ∈ W₁ ∩ U₀ := hball_inv (show dist (⟨z, hzK⟩ : closedBall (Complex.I : ℂ) 1)
    ⟨⟨0, β⟩, hβK⟩ < ε₂ from by
      rw [Subtype.dist_eq, Complex.dist_eq]; exact hz_norm.trans_le (min_le_right _ _))
  have hx_re : 0 < x.re := (hΦ.2.2.2.2.2 x hxK).mp (by rwa [hΦsx])
  exact ⟨x, ⟨hx_mem.1.1, hx_re, hx_mem.1.2.1, hx_mem.1.2.2.1, hx_mem.1.2.2.2⟩, hΦsx,
    fun τ hτ ↦ have hW₂ := hU₀_stay x ⟨hx_mem.2, hxK⟩ τ hτ
      ⟨(hΦ.2.2.2.1 τ hτ).2.2.2.2.1 x hxK hx_re, hW₂.1, hW₂.2.1, hW₂.2.2⟩⟩

/-- **Boundary-to-right-edge reduction**: every point of `frontier (nonExitingTube Φ r δ s)`
outside `cornerArcBottom r`, `{0} × [0, δ]`, and `[0, δ] × {δ}` lies in
`Φ s '' cornerEdgeRight r`. -/
theorem frontier_nonExitingTube_diff_subset {Φ v : ℝ → ℂ → ℂ} {r δ s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hr0 : 0 < r) (hrδ : r < δ) (hδ1 : δ ≤ 1 / 2)
    (hODE : ∀ x ∈ closedBall Complex.I 1, ∀ τ ∈ Icc 0 s,
      HasDerivAt (fun t ↦ Φ t x) (v τ (Φ τ x)) τ)
    (hright : ∀ τ ∈ Icc 0 s, ∀ z : ℂ, z.re = δ → 0 < z.im → z.im ≤ δ → (v τ z).re < 0)
    (htop : ∀ τ ∈ Icc 0 s, ∀ z : ℂ, 0 < z.re → z.re ≤ δ → z.im = δ → 0 < (v τ z).im)
    (htop_exit : ∀ x ∈ cornerEdgeTop r, ∃ τ ∈ Ico 0 s, δ < (Φ τ x).im)
    (harc : ∀ τ ∈ Icc 0 s, ∀ z ∈ cornerArcBottom r, (v τ z).re ≤ 0) :
    frontier (nonExitingTube Φ r δ s) \
      (cornerArcBottom r ∪ {z : ℂ | z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ δ} ∪
        {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ ∧ z.im = δ}) ⊆
      Φ s '' cornerEdgeRight r := by
  intro z ⟨hz_fr, hz_not⟩
  rcases frontier_nonExitingTube_subset hΦ hrδ hODE hright htop hz_fr with ⟨x, hx_fr, rfl⟩ | htop_m
  · have hr1 : r < 1 := by linarith
    rcases frontier_cornerBox_subset hr1.le hx_fr with ((hx_arc | hx_right) | hx_top) | hx_left
    · exact False.elim (hz_not (Or.inl (Or.inl
        (image_cornerArcBottom_subset hΦ hr0 hr1 hODE harc ⟨x, hx_arc, rfl⟩))))
    · exact ⟨x, hx_right, rfl⟩
    · exact False.elim <| by
        have h := image_cornerEdgeTop_inter_closure_nonExitingTube_eq_empty hΦ hr0.le hr1.le
          htop_exit
        have hm : Φ s x ∈ (Φ s '' cornerEdgeTop r) ∩ closure (nonExitingTube Φ r δ s) :=
          ⟨⟨x, hx_top, rfl⟩, frontier_subset_closure hz_fr⟩
        rwa [h] at hm
    · have hcl := closure_openSquare_subset δ (closure_mono (nonExitingTube_subset_openSquare hΦ.1)
        (frontier_subset_closure hz_fr))
      exact False.elim (hz_not (Or.inl (Or.inr
        ⟨(hΦ.2.2.2.1 s ⟨hΦ.1, le_rfl⟩).2.2.2.2.2 x
          (by rw [mem_closedBall_I_iff, hx_left.1]; nlinarith [hx_left.2.1, hx_left.2.2]) hx_left.1,
          hcl.2.2.1, hcl.2.2.2⟩)))
  · exact False.elim (hz_not (Or.inr htop_m))

end BoundaryLocalization

/-! ## 4. Horizontal Slice Exit Map and Fubini–Markov Measure Bound -/

section SliceExit

/-- The horizontal slice exit abscissa $\alpha^\beta$ of `U ⊆ openSquare δ` at height `β`. -/
noncomputable def sliceExit (U : Set ℂ) (δ β : ℝ) : ℝ :=
  sSup {α ∈ Icc 0 δ | ∀ x₁ ∈ Ioo 0 α, (⟨x₁, β⟩ : ℂ) ∈ U}

theorem sliceExit_def (U : Set ℂ) (δ β : ℝ) :
    sliceExit U δ β = sSup {α ∈ Icc 0 δ | ∀ x₁ ∈ Ioo 0 α, (⟨x₁, β⟩ : ℂ) ∈ U} := rfl

private lemma bddAbove_sliceExitSet (U : Set ℂ) (δ β : ℝ) :
    BddAbove {α ∈ Icc 0 δ | ∀ x₁ ∈ Ioo 0 α, (⟨x₁, β⟩ : ℂ) ∈ U} := ⟨δ, fun _ h ↦ h.1.2⟩

theorem sliceExit_nonneg (U : Set ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) : 0 ≤ sliceExit U δ β :=
  le_csSup (bddAbove_sliceExitSet U δ β) ⟨⟨le_rfl, hδ⟩, fun _ hx ↦ by linarith [hx.1, hx.2]⟩

theorem sliceExit_le (U : Set ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) : sliceExit U δ β ≤ δ :=
  csSup_le ⟨0, ⟨le_rfl, hδ⟩, fun _ hx ↦ by linarith [hx.1, hx.2]⟩ fun _ h ↦ h.1.2

theorem sliceExit_eq_zero_of_not_mem_Ioo {U : Set ℂ} {δ β : ℝ}
    (hU_sub : U ⊆ openSquare δ) (hβ : β ∉ Ioo 0 δ) : sliceExit U δ β = 0 := by
  let S := {α ∈ Icc 0 δ | ∀ x₁ ∈ Ioo 0 α, (⟨x₁, β⟩ : ℂ) ∈ U}; change sSup S = 0
  by_cases hne : S.Nonempty
  · refine le_antisymm (csSup_le hne fun α hα ↦ by_contra fun hpos ↦ ?_)
      (le_csSup (bddAbove_sliceExitSet U δ β)
        ⟨⟨le_rfl, hne.some_mem.1.1.trans hne.some_mem.1.2⟩, fun _ hx ↦ by linarith [hx.1, hx.2]⟩)
    have hsq := hU_sub (hα.2 (α / 2) ⟨by linarith [not_le.mp hpos], by linarith [not_le.mp hpos]⟩)
    exact hβ ⟨hsq.2.2.1, hsq.2.2.2⟩
  · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Every horizontal segment point strictly left of `PlanarEuler.sliceExit U δ β` lies in `U`. -/
theorem mem_of_lt_sliceExit {U : Set ℂ} {δ β : ℝ} :
    ∀ x₁ ∈ Ioo 0 (sliceExit U δ β), (⟨x₁, β⟩ : ℂ) ∈ U := fun x₁ hx₁ ↦ by
  let S := {α ∈ Icc 0 δ | ∀ x ∈ Ioo 0 α, (⟨x, β⟩ : ℂ) ∈ U}
  have hS_ne : S.Nonempty := by_contra fun hemp ↦ by
    have : sliceExit U δ β = 0 :=
      (not_nonempty_iff_eq_empty.mp hemp ▸ Real.sSup_empty : sSup S = 0)
    linarith [hx₁.1, hx₁.2]
  obtain ⟨α, hα, hx₁α⟩ := (lt_csSup_iff (bddAbove_sliceExitSet U δ β) hS_ne).mp hx₁.2
  exact hα.2 x₁ ⟨hx₁.1, hx₁α⟩

/-- Positivity and upper bound for `PlanarEuler.sliceExit` given a right half-ball at `(0, β)`. -/
theorem sliceExit_pos {U : Set ℂ} {δ β : ℝ} (hβ : β ∈ Ioo 0 δ)
    (hstrip : ∃ ε > 0, {z : ℂ | 0 < z.re ∧ ‖z - ⟨0, β⟩‖ < ε} ⊆ U) :
    0 < sliceExit U δ β ∧ sliceExit U δ β ≤ δ := by
  have hδ : 0 < δ := hβ.1.trans hβ.2; obtain ⟨ε, hε, hsub⟩ := hstrip
  refine ⟨(lt_min hε hδ).trans_le (le_csSup (bddAbove_sliceExitSet U δ β)
    ⟨⟨(lt_min hε hδ).le, min_le_right _ _⟩, fun x₁ hx₁ ↦ hsub ⟨hx₁.1, ?_⟩⟩), sliceExit_le U hδ.le β⟩
  rw [← Complex.dist_eq, dist_mk_same_im, sub_zero, abs_of_pos hx₁.1]
  exact hx₁.2.trans_le (min_le_left _ _)

/-- For open `U ⊆ openSquare δ` with a right half-ball at `(0, β)`, `(sliceExit U δ β, β)` lies
on `frontier U`. -/
theorem sliceExit_mem_frontier {U : Set ℂ} {δ β : ℝ} (hU : IsOpen U) (hU_sub : U ⊆ openSquare δ)
    (hβ : β ∈ Ioo 0 δ) (hstrip : ∃ ε > 0, {z : ℂ | 0 < z.re ∧ ‖z - ⟨0, β⟩‖ < ε} ⊆ U) :
    (⟨sliceExit U δ β, β⟩ : ℂ) ∈ frontier U := by
  rw [hU.frontier_eq]; obtain ⟨ha_pos, _⟩ := sliceExit_pos hβ hstrip; set a := sliceExit U δ β
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun ha_mem ↦ ?_⟩
  · set x₁ := max (a / 2) (a - ε / 2); have hx₁_lt : x₁ < a := max_lt (by linarith) (by linarith)
    refine ⟨⟨x₁, β⟩, mem_of_lt_sliceExit x₁
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hx₁_lt⟩,
      by rw [dist_mk_same_im, abs_of_nonneg (sub_nonneg.mpr hx₁_lt.le)]
         linarith [le_max_right (a / 2) (a - ε / 2)]⟩
  · obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU ⟨a, β⟩ ha_mem
    set a' := min (a + η / 2) δ; have ha_lt' : a < a' := lt_min (by linarith) (hU_sub ha_mem).2.1
    linarith [show a' ≤ a from le_csSup (bddAbove_sliceExitSet U δ β)
      ⟨⟨ha_pos.le.trans ha_lt'.le, min_le_right _ _⟩, fun x₁ hx₁ ↦
        (lt_or_ge x₁ a).elim (fun hlt ↦ mem_of_lt_sliceExit x₁ ⟨hx₁.1, hlt⟩) fun hge ↦
          hball (mem_ball.mpr (by rw [dist_mk_same_im, abs_of_nonneg (sub_nonneg.mpr hge)]
                                  linarith [hx₁.2.trans_le (min_le_left (a + η / 2) δ)]))⟩]

section SliceMeasure

variable {U : Set ℂ} {δ : ℝ} (hU : IsOpen U) (hU_sub : U ⊆ openSquare δ)
  (hstrip : ∀ β ∈ Ioo 0 δ, ∃ ε > 0, {z : ℂ | 0 < z.re ∧ ‖z - ⟨0, β⟩‖ < ε} ⊆ U)
include hU hU_sub hstrip

/-- Lower semicontinuity of `PlanarEuler.sliceExit U δ` on `ℝ`. -/
theorem lowerSemicontinuous_sliceExit : LowerSemicontinuous (sliceExit U δ) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro c; rw [Metric.isOpen_iff]; intro β₀ hβ₀
  change c < sliceExit U δ β₀ at hβ₀
  by_cases hδ : δ ≤ 0
  · exact ⟨1, one_pos, fun β _ ↦ by
      simpa [fun y ↦ sliceExit_eq_zero_of_not_mem_Ioo hU_sub
        (show y ∉ Ioo 0 δ from fun h ↦ by linarith [h.1, h.2])] using hβ₀⟩
  have hδ_pos : 0 < δ := not_le.mp hδ
  by_cases hc : c < 0
  · exact ⟨1, one_pos, fun β _ ↦ hc.trans_le (sliceExit_nonneg U hδ_pos.le β)⟩
  have hβ₀_Ioo : β₀ ∈ Ioo 0 δ := by_contra fun hnot ↦ by
    rw [sliceExit_eq_zero_of_not_mem_Ioo hU_sub hnot] at hβ₀; linarith [not_lt.mp hc]
  obtain ⟨ε₀, hε₀, hball₀⟩ := hstrip β₀ hβ₀_Ioo
  set a : ℝ := (c + sliceExit U δ β₀) / 2 with ha_def
  have hc_lt_a : c < a := by linarith
  have ha_lt : a < sliceExit U δ β₀ := by linarith
  set m : ℝ := min (ε₀ / 2) (a / 2)
  have hm_pos : 0 < m := lt_min (by positivity) (by linarith [not_lt.mp hc])
  obtain ⟨u, v, _, hv_open, hu_sub, hv_sub, huv_sub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hU.preimage continuous_mk_prod)
      (by rintro ⟨x₁, β⟩ ⟨hx₁, hβ_eq⟩; rcases mem_singleton_iff.mp hβ_eq with rfl
          exact mem_of_lt_sliceExit x₁ ⟨hm_pos.trans_le hx₁.1, hx₁.2.trans_lt ha_lt⟩)
  obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.isOpen_iff.mp hv_open β₀ (hv_sub rfl)
  refine ⟨min (ε₀ / 2) η₁, lt_min (by positivity) hη₁, fun β hβ_dist ↦
    hc_lt_a.trans_le (le_csSup (bddAbove_sliceExitSet U δ β)
      ⟨⟨((not_lt.mp hc).trans_lt hc_lt_a).le, ha_lt.le.trans (sliceExit_le U hδ_pos.le β₀)⟩,
        fun x₁ hx₁ ↦ ?_⟩)⟩
  by_cases hle : x₁ ≤ m
  · have hβ_lt1 : |β - β₀| < ε₀ / 2 := by
      rw [← Real.dist_eq]; exact (mem_ball.mp hβ_dist).trans_le (min_le_left _ _)
    refine hball₀ ⟨hx₁.1, (norm_sub_axis_le x₁ β β₀).trans_lt ?_⟩
    rw [abs_of_pos hx₁.1]; linarith [hle.trans (min_le_left (ε₀ / 2) (a / 2))]
  · exact huv_sub (show (x₁, β) ∈ u ×ˢ v from ⟨hu_sub ⟨(not_le.mp hle).le, hx₁.2.le⟩,
      hη₁_sub (mem_ball.mpr ((mem_ball.mp hβ_dist).trans_le (min_le_right _ _)))⟩)

/-- Lower semicontinuity of `PlanarEuler.sliceExit U δ` on `Set.Ioo 0 δ`. -/
theorem lowerSemicontinuousOn_sliceExit : LowerSemicontinuousOn (sliceExit U δ) (Ioo 0 δ) :=
  (lowerSemicontinuous_sliceExit hU hU_sub hstrip).lowerSemicontinuousOn (Ioo 0 δ)

/-- Borel measurability of `PlanarEuler.sliceExit U δ`. -/
theorem measurable_sliceExit : Measurable (sliceExit U δ) :=
  (lowerSemicontinuous_sliceExit hU hU_sub hstrip).measurable

/-- **Fubini–Tonelli integral bound**: the integral of `PlanarEuler.sliceExit U δ` over `(0, δ)`
is at most the two-dimensional Lebesgue measure of `U`. -/
theorem lintegral_sliceExit_le_volume :
    ∫⁻ β in Ioo 0 δ, ENNReal.ofReal (sliceExit U δ β) ≤ volume U := by
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioo 0 δ ∧ 0 < p.1 ∧ p.1 < sliceExit U δ p.2}
  have hE_meas : MeasurableSet E := (measurableSet_Ioo.preimage measurable_snd).inter
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst
      ((measurable_sliceExit hU hU_sub hstrip).comp measurable_snd)))
  have hvol_E : volume E ≤ volume U :=
    (measure_mono fun ⟨x₁, _⟩ ⟨_, h1, h2⟩ ↦ mem_of_lt_sliceExit x₁ ⟨h1, h2⟩).trans_eq
      (Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
        hU.measurableSet.nullMeasurableSet)
  rw [← show volume E = ∫⁻ β in Ioo 0 δ, ENNReal.ofReal (sliceExit U δ β) by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hE_meas,
      ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext β; by_cases hβ : β ∈ Ioo 0 δ
    · rw [show (fun x₁ ↦ (x₁, β)) ⁻¹' E = Ioo 0 (sliceExit U δ β) by
        ext x₁; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hβ, h⟩⟩, Real.volume_Ioo, sub_zero,
        indicator_of_mem hβ]
    · rw [show (fun x₁ ↦ (x₁, β)) ⁻¹' E = ∅ by ext x₁; exact ⟨fun h ↦ hβ h.1, False.elim⟩,
        measure_empty, indicator_of_notMem hβ]]
  exact hvol_E

/-- **Markov slice measure lower bound**: if `volume U < ENNReal.ofReal (r ^ 2)` with `0 < r`, then
`volume {β ∈ Ioo 0 δ | sliceExit U δ β < r} ≥ ENNReal.ofReal (δ - r)`. -/
theorem measure_sliceExit_lt_ge {r : ℝ} (hr : 0 < r) (hvol : volume U < ENNReal.ofReal (r ^ 2)) :
    ENNReal.ofReal (δ - r) ≤ volume {β ∈ Ioo 0 δ | sliceExit U δ β < r} := by
  by_cases hδr : δ ≤ r
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hδr)]; exact zero_le
  have hrδ : r < δ := not_le.mp hδr
  let A : Set ℝ := {β ∈ Ioo 0 δ | sliceExit U δ β < r}
  let B : Set ℝ := {β ∈ Ioo 0 δ | r ≤ sliceExit U δ β}
  have hB_meas : MeasurableSet B := measurableSet_Ioo.inter
    (measurableSet_le measurable_const (measurable_sliceExit hU hU_sub hstrip))
  have hdisj : Disjoint A B := disjoint_left.mpr fun _ hA hB ↦ not_le_of_gt hA.2 hB.2
  have hsum : volume A + volume B = ENNReal.ofReal δ := by
    rw [← measure_union hdisj hB_meas,
      (by ext β; exact ⟨by rintro (h | h) <;> exact h.1,
        fun h ↦ (lt_or_ge (sliceExit U δ β) r).imp (fun hlt ↦ ⟨h, hlt⟩) (fun hge ↦ ⟨h, hge⟩)⟩ :
        A ∪ B = Ioo 0 δ), Real.volume_Ioo, sub_zero]
  have hmul : ENNReal.ofReal r * volume B < ENNReal.ofReal r * ENNReal.ofReal r := calc
    ENNReal.ofReal r * volume B = ∫⁻ _ in B, ENNReal.ofReal r := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ β in B, ENNReal.ofReal (sliceExit U δ β) :=
        setLIntegral_mono' hB_meas fun _ hβ ↦ ENNReal.ofReal_le_ofReal hβ.2
    _ ≤ ∫⁻ β in Ioo 0 δ, ENNReal.ofReal (sliceExit U δ β) := lintegral_mono_set fun _ h ↦ h.1
    _ ≤ volume U := lintegral_sliceExit_le_volume hU hU_sub hstrip
    _ < ENNReal.ofReal (r ^ 2) := hvol
    _ = ENNReal.ofReal r * ENNReal.ofReal r := by rw [sq, ENNReal.ofReal_mul hr.le]
  have hB_lt : volume B < ENNReal.ofReal r :=
    by_contra fun hge ↦ (not_le_of_gt hmul) (mul_le_mul' le_rfl (not_lt.mp hge))
  exact (ENNReal.add_le_add_iff_right (ne_top_of_lt (hB_lt.trans ENNReal.ofReal_lt_top))).mp <| calc
    ENNReal.ofReal (δ - r) + volume B ≤ ENNReal.ofReal (δ - r) + ENNReal.ofReal r :=
      add_le_add le_rfl hB_lt.le
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hrδ.le) hr.le, sub_add_cancel]
    _ = volume A + volume B := hsum.symm

end SliceMeasure

section CombinedExit

variable {Φ v : ℝ → ℂ → ℂ} {r δ s : ℝ}
  (hΦ : IsHalfDiskFlow Φ s) (hr0 : 0 < r) (hrδ : r < δ) (hδ1 : δ ≤ 1 / 2)
  (hODE : ∀ x ∈ closedBall Complex.I 1, ∀ τ ∈ Icc 0 s,
    HasDerivAt (fun t ↦ Φ t x) (v τ (Φ τ x)) τ)
  (hright : ∀ τ ∈ Icc 0 s, ∀ z : ℂ, z.re = δ → 0 < z.im → z.im ≤ δ → (v τ z).re < 0)
  (htop : ∀ τ ∈ Icc 0 s, ∀ z : ℂ, 0 < z.re → z.re ≤ δ → z.im = δ → 0 < (v τ z).im)
  (htop_exit : ∀ x ∈ cornerEdgeTop r, ∃ τ ∈ Ico 0 s, δ < (Φ τ x).im)
  (harc : ∀ τ ∈ Icc 0 s, ∀ z ∈ cornerArcBottom r, (v τ z).re ≤ 0)
  (haxis : ∀ τ ∈ Icc 0 s, ∀ y ∈ Ioo 0 (2 * δ), 0 < (v τ ⟨0, y⟩).im)
  (hreach : δ ≤ (Φ s ⟨0, r⟩).im)
include hΦ hr0 hrδ hδ1 hODE hright htop htop_exit harc haxis hreach

/-- **Combined flow-tube exit theorem**: for every $\beta \in (1 - \sqrt{1 - r^2}, \delta)$, the
horizontal exit point of `nonExitingTube Φ r δ s` lies in `Φ s '' cornerEdgeRight r`. -/
theorem sliceExit_mem_image_cornerEdgeRight
    {β : ℝ} (hβ : β ∈ Ioo (1 - Real.sqrt (1 - r ^ 2)) δ) :
    (⟨sliceExit (nonExitingTube Φ r δ s) δ β, β⟩ : ℂ) ∈ Φ s '' cornerEdgeRight r := by
  have hsqrt_lt : Real.sqrt (1 - r ^ 2) < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith
  have hβ_Ioo : β ∈ Ioo 0 δ := ⟨by linarith [hβ.1], hβ.2⟩
  have hstrip := exists_rightHalfBall_subset_nonExitingTube hΦ hr0 (by linarith) (hr0.trans hrδ)
    (by linarith) hODE haxis hreach β hβ_Ioo
  refine frontier_nonExitingTube_diff_subset hΦ hr0 hrδ hδ1 hODE hright htop htop_exit harc
    ⟨sliceExit_mem_frontier (isOpen_nonExitingTube hΦ) (nonExitingTube_subset_openSquare hΦ.1)
      hβ_Ioo hstrip, ?_⟩
  rintro ((harc_m | hleft_m) | htop_m)
  · have hsq := (mem_sphere_I_iff (⟨sliceExit (nonExitingTube Φ r δ s) δ β, β⟩ : ℂ)).mp harc_m.1
    dsimp at hsq
    linarith [(Real.sqrt_le_sqrt (by nlinarith [harc_m.2.1, harc_m.2.2.1] :
      1 - r ^ 2 ≤ (1 - β) ^ 2)).trans_eq (Real.sqrt_sq (by linarith [harc_m.2.2.2])), hβ.1]
  · exact (sliceExit_pos hβ_Ioo hstrip).1.ne' hleft_m.1
  · exact hβ.2.ne htop_m.2.2

/-- Specialization of `PlanarEuler.sliceExit_mem_image_cornerEdgeRight` to `β ∈ Set.Ioo r δ`. -/
theorem sliceExit_mem_image_cornerEdgeRight_of_mem_Ioo {β : ℝ} (hβ : β ∈ Ioo r δ) :
    (⟨sliceExit (nonExitingTube Φ r δ s) δ β, β⟩ : ℂ) ∈ Φ s '' cornerEdgeRight r :=
  sliceExit_mem_image_cornerEdgeRight hΦ hr0 hrδ hδ1 hODE hright htop htop_exit harc haxis hreach
    ⟨(one_sub_sqrt_le_self hr0.le (by linarith)).trans_lt hβ.1, hβ.2⟩

end CombinedExit

/-- Combined volume and Markov lower bound for `PlanarEuler.nonExitingTube Φ r δ s`. -/
theorem measure_sliceExit_nonExitingTube_lt_ge {Φ v : ℝ → ℂ → ℂ} {r δ s : ℝ}
    (hΦ : IsHalfDiskFlow Φ s) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hODE : ∀ x ∈ closedBall Complex.I 1, ∀ τ ∈ Icc 0 s,
      HasDerivAt (fun t ↦ Φ t x) (v τ (Φ τ x)) τ)
    (haxis : ∀ τ ∈ Icc 0 s, ∀ y ∈ Ioo 0 (2 * δ), 0 < (v τ ⟨0, y⟩).im)
    (hreach : δ ≤ (Φ s ⟨0, r⟩).im)
    (hvol : volume (Φ s '' cornerBox r) = volume (cornerBox r)) :
    ENNReal.ofReal (δ - r) ≤
      volume {β ∈ Ioo 0 δ | sliceExit (nonExitingTube Φ r δ s) δ β < r} :=
  measure_sliceExit_lt_ge (isOpen_nonExitingTube hΦ) (nonExitingTube_subset_openSquare hΦ.1)
    (exists_rightHalfBall_subset_nonExitingTube hΦ hr0 hr1 hδ0 hδ1 hODE haxis hreach) hr0
    (volume_nonExitingTube_lt hr0 hvol)

end SliceExit

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: the stationary identity flow satisfies `PlanarEuler.IsHalfDiskFlow`. -/
theorem isHalfDiskFlow_id {s : ℝ} (hs : 0 ≤ s) : IsHalfDiskFlow (fun _ z ↦ z) s :=
  ⟨hs, continuousOn_snd, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨rfl, mapsTo_id _, mapsTo_id _, mapsTo_id _, fun _ _ h ↦ h, fun _ _ h ↦ h⟩,
    bijOn_id _, fun _ _ ↦ Iff.rfl⟩

/-- Non-tautology witness: the constant zero map is not a half-disk flow. -/
theorem not_isHalfDiskFlow_const_zero : ¬ IsHalfDiskFlow (fun _ _ ↦ (0 : ℂ)) 1 := fun h ↦
  Complex.I_ne_zero (h.2.2.1 Complex.I (mem_closedBall_self zero_le_one)).symm

/-- Exact slice exit value on the rectangular open strip `(0, r / 2) × (0, δ)`. -/
theorem sliceExit_rect_witness {r δ β : ℝ} (hr : 0 < r) (hrδ : r / 2 ≤ δ) (hβ : β ∈ Ioo 0 δ) :
    sliceExit {z : ℂ | 0 < z.re ∧ z.re < r / 2 ∧ 0 < z.im ∧ z.im < δ} δ β = r / 2 := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < r / 2 ∧ 0 < z.im ∧ z.im < δ}
  have hmem : r / 2 ∈ {α ∈ Icc 0 δ | ∀ x₁ ∈ Ioo 0 α, (⟨x₁, β⟩ : ℂ) ∈ U} :=
    ⟨⟨by positivity, hrδ⟩, fun _ hx₁ ↦ ⟨hx₁.1, hx₁.2, hβ.1, hβ.2⟩⟩
  exact le_antisymm (csSup_le ⟨r / 2, hmem⟩ fun α hα ↦ by_contra fun hgt ↦ by
    linarith [(hα.2 (r / 2) ⟨by positivity, not_le.mp hgt⟩).2.1])
    (le_csSup (bddAbove_sliceExitSet U δ β) hmem)

/-- Positive witness demonstrating `PlanarEuler.measure_sliceExit_lt_ge` on `(0, r / 2) × (0, δ)`
when `0 < r < δ < 2 * r`. -/
theorem measure_sliceExit_rect_witness {r δ : ℝ} (hr : 0 < r) (hrδ : r < δ) (hδ2r : δ < 2 * r) :
    ENNReal.ofReal (δ - r) ≤
      volume {β ∈ Ioo 0 δ |
        sliceExit {z : ℂ | 0 < z.re ∧ z.re < r / 2 ∧ 0 < z.im ∧ z.im < δ} δ β < r} :=
  measure_sliceExit_lt_ge (isOpen_rect 0 (r / 2) 0 δ)
    (fun _ hz ↦ ⟨hz.1, hz.2.1.trans (by linarith), hz.2.2.1, hz.2.2.2⟩)
    (fun β hβ ↦ ⟨min (r / 2) (min β (δ - β)),
      lt_min (by positivity) (lt_min hβ.1 (sub_pos.mpr hβ.2)), fun z ⟨hz_re, hz_norm⟩ ↦ by
        have hre : z.re ≤ ‖z - ⟨0, β⟩‖ := by
          simpa [abs_of_pos hz_re] using Complex.abs_re_le_norm (z - ⟨0, β⟩)
        have him : |z.im - β| ≤ ‖z - ⟨0, β⟩‖ := by simpa using Complex.abs_im_le_norm (z - ⟨0, β⟩)
        have h1 := abs_lt.mp
          (him.trans_lt (hz_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
        have h2 := abs_lt.mp
          (him.trans_lt (hz_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
        exact ⟨hz_re, hre.trans_lt (hz_norm.trans_le (min_le_left _ _)),
          by linarith [h1.1], by linarith [h2.2]⟩⟩)
    hr (by
      rw [volume_rect (by positivity : (0 : ℝ) ≤ r / 2)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith))

/-- On `PlanarEuler.openSquare δ`, the horizontal slice exit equals `δ` on `(0, δ)`. -/
theorem sliceExit_openSquare {δ β : ℝ} (hβ : β ∈ Ioo 0 δ) : sliceExit (openSquare δ) δ β = δ :=
  le_antisymm (sliceExit_le (openSquare δ) (hβ.1.trans hβ.2).le β)
    (le_csSup (bddAbove_sliceExitSet (openSquare δ) δ β)
      ⟨⟨(hβ.1.trans hβ.2).le, le_rfl⟩, fun _ hx₁ ↦ ⟨hx₁.1, hx₁.2, hβ.1, hβ.2⟩⟩)

/-- Sharpness witness: dropping `volume U < ENNReal.ofReal (r ^ 2)` breaks the Markov lower bound,
since for `U = openSquare δ` and `r ≤ δ` no slice exits strictly before `r`. -/
theorem sliceExit_openSquare_lt_eq_empty {r δ : ℝ} (hrδ : r ≤ δ) :
    {β ∈ Ioo 0 δ | sliceExit (openSquare δ) δ β < r} = ∅ := by
  ext β
  exact ⟨fun ⟨hβ, hlt⟩ ↦ not_lt_of_ge hrδ (by rwa [sliceExit_openSquare hβ] at hlt), False.elim⟩

end Witnesses

end PlanarEuler
