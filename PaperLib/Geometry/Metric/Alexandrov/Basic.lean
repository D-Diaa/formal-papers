module

public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.ComparisonAngle.CBBZero
public import PaperLib.Geometry.Metric.HopfRinow
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Constant-Curvature Comparison Geometry and Alexandrov Spaces

Constant-curvature-$k$ comparison cosines and angles (`Metric.comparisonCosK`,
`Metric.comparisonAngleK`), curvature monotonicity and hyperbolic-vs-Euclidean ball comparison,
Alexandrov curvature bounded below (`Metric.IsCBB`), geodesic triangle comparison and hinge
monotonicity for $k \le 0$, Alexandrov spaces (`Metric.IsAlexandrovSpace`,
`Metric.IsAlexandrovSpaceOfDim`) with Hopf–Rinow properness and rescaling, and canonical witnesses.

## Main declarations

- `Metric.comparisonCosK`, `Metric.comparisonAngleK`, `Metric.cosh_mul_dist_eq_of_comparisonAngleK`,
  `Metric.cos_mul_dist_eq_of_comparisonAngleK`, `Metric.comparisonAngleK_of_dist_eq_mul`,
  `Metric.comparisonAngleK_mono_k`, `Metric.sin_comparisonAngle_div_two_le_of_neg`,
  `Metric.comparisonAngle_le_mul_comparisonAngleK_of_neg`.
- `Metric.IsCBB`, `Metric.isCBB_zero_iff_isCBBZeroSpace`, `Metric.IsCBB.mono`,
  `Metric.IsCBB.of_dist_eq_mul`, `Metric.IsCBB.le_sinh_mul_cosh_dist`, `Metric.IsCBB.le_dist_sq`,
  `Metric.IsCBB.comparisonCosK_mono`, `Metric.IsCBB.comparisonAngleK_anti`.
- `Metric.IsAlexandrovSpace`, `Metric.IsAlexandrovSpaceOfDim`,
  `Metric.IsAlexandrovSpace.properSpace`, `Metric.IsAlexandrovSpace.isGeodesicSpace`,
  `Metric.IsAlexandrovSpaceOfDim.exists_rescale_neg_one`,
  `Metric.isAlexandrovSpaceOfDim_euclideanSpace_of_nonpos`, `Metric.not_isCBB_real_prod`.
-/

public section

universe u
open Filter Set
open scoped Topology ENNReal

namespace Metric

/-! ### Private Model-Space and Rescaling Helpers -/

section Helpers

private structure RescaledCarrier (X : Type u) where val : X

@[instance_reducible]
private def rescaledPseudoMetric {X : Type u} [PseudoMetricSpace X] {c : ℝ} (hc : 0 < c) :
    PseudoMetricSpace (RescaledCarrier X) where
  dist a b := c * dist a.val b.val
  dist_self _ := by simp
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle _ _ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle ..) hc.le

@[instance_reducible]
private def rescaledMetric {X : Type u} [MetricSpace X] {c : ℝ} (hc : 0 < c) :
    MetricSpace (RescaledCarrier X) :=
  { rescaledPseudoMetric hc with
    eq_of_dist_eq_zero := fun {a b} hab ↦ by
      cases a; cases b; congr 1; exact dist_eq_zero.1 ((mul_eq_zero.1 hab).resolve_left hc.ne') }

private lemma mono_Icc {f f' : ℝ → ℝ} (a b : ℝ) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Ioo a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ (hd t).deriv.symm ▸ hp t (by rwa [interior_Icc] at ht)

private lemma anti_Icc {f f' : ℝ → ℝ} (a b : ℝ) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Ioo a b, f' t ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ (hd t).deriv.symm ▸ hp t (by rwa [interior_Icc] at ht)

private noncomputable def modelSin (k t : ℝ) : ℝ :=
  if k < 0 then Real.sinh (Real.sqrt (-k) * t) / Real.sqrt (-k)
  else if k = 0 then t else Real.sin (Real.sqrt k * t) / Real.sqrt k

private noncomputable def modelCos (k t : ℝ) : ℝ :=
  if k < 0 then Real.cosh (Real.sqrt (-k) * t)
  else if k = 0 then 1 else Real.cos (Real.sqrt k * t)

private lemma sin_mul_pos_of_dom {k a : ℝ} (hk : 0 < k) (ha : 0 < a)
    (ha' : a < Real.pi / Real.sqrt k) : 0 < Real.sin (Real.sqrt k * a) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos (Real.sqrt_pos.2 hk) ha)
    (by rw [mul_comm]; exact (lt_div_iff₀ (Real.sqrt_pos.2 hk)).1 ha')

private lemma modelSin_pos {k t : ℝ} (ht : 0 < t)
    (hdom : 0 < k → t < Real.pi / Real.sqrt k) : 0 < modelSin k t := by
  unfold modelSin; split_ifs with hn hz
  · exact div_pos (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hn)) ht))
      (Real.sqrt_pos.2 (neg_pos.2 hn))
  · exact ht
  · have hk := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hz)
    exact div_pos (sin_mul_pos_of_dom hk ht (hdom hk)) (Real.sqrt_pos.2 hk)

private lemma hasDerivAt_modelSin (k t : ℝ) : HasDerivAt (modelSin k) (modelCos k t) t := by
  unfold modelSin modelCos; split_ifs with hn hz
  · simpa [(Real.sqrt_pos.2 (neg_pos.2 hn)).ne', mul_comm] using
      ((Real.hasDerivAt_sinh (Real.sqrt (-k) * t)).comp t
        ((hasDerivAt_id' t).const_mul (Real.sqrt (-k)))).div_const (Real.sqrt (-k))
  · exact hasDerivAt_id' t
  · simpa [(Real.sqrt_pos.2 (lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hz))).ne', mul_comm] using
      ((Real.hasDerivAt_sin (Real.sqrt k * t)).comp t
        ((hasDerivAt_id' t).const_mul (Real.sqrt k))).div_const (Real.sqrt k)

private lemma hasDerivAt_modelCos (k t : ℝ) : HasDerivAt (modelCos k) (-k * modelSin k t) t := by
  unfold modelSin modelCos; split_ifs with hn hz
  · simpa only [Function.comp_def, show Real.sinh (Real.sqrt (-k) * t) * (Real.sqrt (-k) * 1) =
        -k * (Real.sinh (Real.sqrt (-k) * t) / Real.sqrt (-k)) by
        field_simp [(Real.sqrt_pos.2 (neg_pos.2 hn)).ne']; rw [Real.sq_sqrt (neg_pos.2 hn).le]
        ring] using (Real.hasDerivAt_cosh (Real.sqrt (-k) * t)).comp t
          ((hasDerivAt_id' t).const_mul (Real.sqrt (-k)))
  · simp [hz, hasDerivAt_const]
  · have hk := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hz)
    simpa only [Function.comp_def, neg_mul, show -(Real.sin (Real.sqrt k * t) * (Real.sqrt k * 1)) =
        -k * (Real.sin (Real.sqrt k * t) / Real.sqrt k) by
        field_simp [(Real.sqrt_pos.2 hk).ne']; rw [Real.sq_sqrt hk.le]; ring] using
      (Real.hasDerivAt_cos (Real.sqrt k * t)).comp t ((hasDerivAt_id' t).const_mul (Real.sqrt k))

private lemma modelCos_add (k a b : ℝ) :
    modelCos k (a + b) = modelCos k a * modelCos k b - k * modelSin k a * modelSin k b := by
  unfold modelSin modelCos; split_ifs with hn hz
  · rw [mul_add, Real.cosh_add]; field_simp [(Real.sqrt_pos.2 (neg_pos.2 hn)).ne']
    rw [Real.sq_sqrt (neg_pos.2 hn).le]; ring
  · simp [hz]
  · have hk := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hz)
    rw [mul_add, Real.cos_add]; field_simp [(Real.sqrt_pos.2 hk).ne']; rw [Real.sq_sqrt hk.le]; ring

private lemma modelCos_abs_sub (k a b : ℝ) :
    modelCos k |a - b| = modelCos k a * modelCos k b + k * modelSin k a * modelSin k b := by
  have hcn t : modelCos k (-t) = modelCos k t := by unfold modelCos; split_ifs <;> simp
  have hsn t : modelSin k (-t) = -modelSin k t := by unfold modelSin; split_ifs <;> simp [neg_div]
  have habs : modelCos k |a - b| = modelCos k (a + -b) := by
    rcases le_total 0 (a - b) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h, hcn]] <;>
      rw [sub_eq_add_neg]
  rw [habs, modelCos_add, hcn, hsn]; ring

private lemma monotoneOn_modelSin_div {k₁ k₂ b : ℝ} (h12 : k₁ ≤ k₂)
    (hdom : 0 < k₂ → b ≤ Real.pi / Real.sqrt k₂) :
    MonotoneOn (fun t ↦ modelSin k₁ t / modelSin k₂ t) (Ioo 0 b) := by
  have hp2 {t} (ht : t ∈ Ioo (0 : ℝ) b) := modelSin_pos ht.1 fun hk₂ ↦ ht.2.trans_le (hdom hk₂)
  have hp1 {t} (ht : t ∈ Ioo (0 : ℝ) b) := modelSin_pos (k := k₁) ht.1 fun hk₁ ↦ ht.2.trans_le <|
    (hdom (hk₁.trans_le h12)).trans (div_le_div_of_nonneg_left Real.pi_pos.le
      (Real.sqrt_pos.2 hk₁) (Real.sqrt_le_sqrt h12))
  let g t := modelCos k₁ t * modelSin k₂ t - modelSin k₁ t * modelCos k₂ t
  have hgd t : HasDerivAt g ((k₂ - k₁) * modelSin k₁ t * modelSin k₂ t) t := by
    convert ((hasDerivAt_modelCos k₁ t).fun_mul (hasDerivAt_modelSin k₂ t)).fun_sub
      ((hasDerivAt_modelSin k₁ t).fun_mul (hasDerivAt_modelCos k₂ t)) using 1; ring
  have hd {t} (ht : t ∈ Ioo (0 : ℝ) b) :
      HasDerivAt (fun u ↦ modelSin k₁ u / modelSin k₂ u) (g t / modelSin k₂ t ^ 2) t := by
    simpa [g] using (hasDerivAt_modelSin k₁ t).fun_div (hasDerivAt_modelSin k₂ t) (hp2 ht).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 b)
    (fun _ ht ↦ (hd ht).continuousAt.continuousWithinAt)
    (fun _ ht ↦ (hd (by rwa [interior_Ioo] at ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioo] at ht; rw [(hd ht).deriv]; refine div_nonneg ?_ (sq_nonneg _)
  have h0 : g 0 = 0 := by unfold g modelSin modelCos; split_ifs <;> simp
  linarith [mono_Icc 0 t hgd (fun u hu ↦ mul_nonneg (mul_nonneg (sub_nonneg.2 h12)
    (hp1 ⟨hu.1, hu.2.trans ht.2⟩).le) (hp2 ⟨hu.1, hu.2.trans ht.2⟩).le)
    (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1.le]

private noncomputable def realCosK (k a b c : ℝ) : ℝ :=
  if k = 0 then (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
  else (modelCos k c - modelCos k a * modelCos k b) / (k * modelSin k a * modelSin k b)

private lemma hasDerivAt_realCosK {k a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdom : 0 < k → a < Real.pi / Real.sqrt k ∧ b < Real.pi / Real.sqrt k) :
    HasDerivAt (fun c ↦ realCosK k a b c) (-(modelSin k t / (modelSin k a * modelSin k b))) t := by
  unfold realCosK; split_ifs with hk
  · subst hk; unfold modelSin; simp only [lt_self_iff_false, ↓reduceIte]
    convert ((hasDerivAt_const t (a ^ 2 + b ^ 2)).fun_sub (hasDerivAt_pow 2 t)).div_const
      (2 * a * b) using 1; field_simp [ha.ne', hb.ne']; ring
  · convert ((hasDerivAt_modelCos k t).fun_sub (hasDerivAt_const t _)).div_const _ using 1
    field_simp [hk, (modelSin_pos ha fun h ↦ (hdom h).1).ne',
      (modelSin_pos hb fun h ↦ (hdom h).2).ne']; ring

private lemma realCosK_endpoints {k a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdom : 0 < k → a < Real.pi / Real.sqrt k ∧ b < Real.pi / Real.sqrt k) :
    realCosK k a b |a - b| = 1 ∧ realCosK k a b (a + b) = -1 := by
  have hsa := (modelSin_pos ha fun h ↦ (hdom h).1).ne'
  have hsb := (modelSin_pos hb fun h ↦ (hdom h).2).ne'
  constructor <;> (unfold realCosK; split_ifs with hk)
  · rw [sq_abs]; field_simp [ha.ne', hb.ne']; ring
  · rw [modelCos_abs_sub]; field_simp [hk, hsa, hsb]; ring
  · field_simp [ha.ne', hb.ne']; ring
  · rw [modelCos_add]; field_simp [hk, hsa, hsb]; ring

private noncomputable def cHiVal (k a b : ℝ) : ℝ :=
  if 0 < k then min (a + b) (2 * Real.pi / Real.sqrt k - (a + b)) else a + b

private lemma cHiVal_spec {k a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc2 : c ≤ a + b)
    (hdom : 0 < k → a < Real.pi / Real.sqrt k ∧ b < Real.pi / Real.sqrt k ∧
      a + b + c ≤ 2 * Real.pi / Real.sqrt k) :
    c ≤ cHiVal k a b ∧ cHiVal k a b ≤ a + b ∧ (0 < k → cHiVal k a b ≤ Real.pi / Real.sqrt k ∧
      a + b + cHiVal k a b ≤ 2 * Real.pi / Real.sqrt k) ∧ realCosK k a b (cHiVal k a b) = -1 := by
  have hd : 0 < k → a < Real.pi / Real.sqrt k ∧ b < Real.pi / Real.sqrt k :=
    fun hk ↦ ⟨(hdom hk).1, (hdom hk).2.1⟩
  unfold cHiVal; split_ifs with hk
  · refine ⟨le_min hc2 (by linarith [(hdom hk).2.2]), min_le_left _ _, fun _ ↦
      ⟨min_le_iff.2 (by rw [mul_div_assoc]; rcases le_total (a + b) (Real.pi / Real.sqrt k)
        with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]),
       by linarith [min_le_right (a + b) (2 * Real.pi / Real.sqrt k - (a + b))]⟩, ?_⟩
    rcases le_total (a + b) (2 * Real.pi / Real.sqrt k - (a + b)) with h | h
    · rw [min_eq_left h]; exact (realCosK_endpoints ha hb hd).2
    · rw [min_eq_right h, ← (realCosK_endpoints ha hb hd).2]; unfold realCosK modelCos
      simp only [hk.ne', not_lt.2 hk.le, ↓reduceIte]
      rw [show Real.sqrt k * (2 * Real.pi / Real.sqrt k - (a + b)) =
          2 * Real.pi - Real.sqrt k * (a + b) by field_simp [(Real.sqrt_pos.2 hk).ne'],
        Real.cos_two_pi_sub]
  · exact ⟨hc2, le_rfl, fun h ↦ absurd h hk, (realCosK_endpoints ha hb hd).2⟩

private lemma realCosK_mem_Icc {k a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc1 : |a - b| ≤ c)
    (hc2 : c ≤ a + b) (hdom : 0 < k → a < Real.pi / Real.sqrt k ∧ b < Real.pi / Real.sqrt k ∧
      a + b + c ≤ 2 * Real.pi / Real.sqrt k) : realCosK k a b c ∈ Icc (-1 : ℝ) 1 := by
  have hd : 0 < k → a < Real.pi / Real.sqrt k ∧ b < Real.pi / Real.sqrt k :=
    fun hk ↦ ⟨(hdom hk).1, (hdom hk).2.1⟩
  obtain ⟨hc_hi, _, hcHi_dom, hcHi_val⟩ := cHiVal_spec ha hb hc2 hdom
  have hanti := anti_Icc |a - b| (cHiVal k a b) (fun _ ↦ hasDerivAt_realCosK ha hb hd) fun _ ht ↦
    neg_nonpos.2 (div_nonneg (modelSin_pos ((abs_nonneg _).trans_lt ht.1)
      fun hk ↦ ht.2.trans_le (hcHi_dom hk).1).le (mul_pos
        (modelSin_pos ha fun hk ↦ (hd hk).1) (modelSin_pos hb fun hk ↦ (hd hk).2)).le)
  exact ⟨hcHi_val ▸ hanti ⟨hc1, hc_hi⟩ ⟨hc1.trans hc_hi, le_rfl⟩ hc_hi,
    (realCosK_endpoints ha hb hd).1 ▸ hanti ⟨le_rfl, hc1.trans hc_hi⟩ ⟨hc1, hc_hi⟩ hc1⟩

private lemma realCosK_anti_k {k₁ k₂ a b c : ℝ} (h12 : k₁ ≤ k₂) (ha : 0 < a) (hb : 0 < b)
    (hc1 : |a - b| ≤ c) (hc2 : c ≤ a + b)
    (hdom : 0 < k₂ → a < Real.pi / Real.sqrt k₂ ∧ b < Real.pi / Real.sqrt k₂ ∧
      a + b + c ≤ 2 * Real.pi / Real.sqrt k₂) : realCosK k₂ a b c ≤ realCosK k₁ a b c := by
  rcases eq_or_lt_of_le h12 with rfl | h12_lt; · exact le_rfl
  have hd2 : 0 < k₂ → a < Real.pi / Real.sqrt k₂ ∧ b < Real.pi / Real.sqrt k₂ :=
    fun hk₂ ↦ ⟨(hdom hk₂).1, (hdom hk₂).2.1⟩
  have hd1 : 0 < k₁ → a < Real.pi / Real.sqrt k₁ ∧ b < Real.pi / Real.sqrt k₁ := fun hk₁ ↦
    have hl := div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.2 hk₁)
      (Real.sqrt_le_sqrt h12)
    ⟨(hdom (hk₁.trans h12_lt)).1.trans_le hl, (hdom (hk₁.trans h12_lt)).2.1.trans_le hl⟩
  obtain ⟨hc_hi, hcHi_le, hcHi_dom2, hcHi_val2⟩ := cHiVal_spec ha hb hc2 hdom
  set cHi := cHiVal k₂ a b; let f t := realCosK k₁ a b t - realCosK k₂ a b t
  suffices hf : 0 ≤ f c from sub_nonneg.1 hf
  have hf_lo : f |a - b| = 0 := by
    simp only [f, (realCosK_endpoints ha hb hd1).1, (realCosK_endpoints ha hb hd2).1, sub_self]
  have hf_hi : 0 ≤ f cHi := sub_nonneg.2 <| hcHi_val2.symm ▸ (realCosK_mem_Icc ha hb
    (hc1.trans hc_hi) hcHi_le fun hk₁ ↦ ⟨(hd1 hk₁).1, (hd1 hk₁).2,
      (hcHi_dom2 (hk₁.trans h12_lt)).2.trans (div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.2 hk₁) (Real.sqrt_le_sqrt h12))⟩).1
  rcases eq_or_lt_of_le hc1 with rfl | hc1'; · linarith
  rcases eq_or_lt_of_le hc_hi with rfl | hc2'; · exact hf_hi
  have hc0 : 0 < c := (abs_nonneg _).trans_lt hc1'
  have hS1 := mul_pos (modelSin_pos ha fun h ↦ (hd1 h).1) (modelSin_pos hb fun h ↦ (hd1 h).2)
  have hS2 := mul_pos (modelSin_pos ha fun h ↦ (hd2 h).1) (modelSin_pos hb fun h ↦ (hd2 h).2)
  have hd t : HasDerivAt f (modelSin k₂ t / (modelSin k₂ a * modelSin k₂ b) -
      modelSin k₁ t / (modelSin k₁ a * modelSin k₁ b)) t := by
    convert (hasDerivAt_realCosK ha hb hd1 (t := t)).fun_sub
      (hasDerivAt_realCosK ha hb hd2 (t := t)) using 1; ring
  have hmono := monotoneOn_modelSin_div h12 fun hk₂ ↦ (hcHi_dom2 hk₂).1
  have hfac {t} (ht : t ∈ Ioo (0 : ℝ) cHi) : 0 < modelSin k₂ t ∧
      modelSin k₂ t / (modelSin k₂ a * modelSin k₂ b) -
        modelSin k₁ t / (modelSin k₁ a * modelSin k₁ b) = modelSin k₂ t *
        (1 / (modelSin k₂ a * modelSin k₂ b) -
          modelSin k₁ t / modelSin k₂ t / (modelSin k₁ a * modelSin k₁ b)) :=
    let hSt := modelSin_pos ht.1 fun hk₂ ↦ ht.2.trans_le (hcHi_dom2 hk₂).1
    ⟨hSt, by field_simp [hSt.ne', hS1.ne', hS2.ne']⟩
  rcases le_or_gt (modelSin k₁ c / modelSin k₂ c / (modelSin k₁ a * modelSin k₁ b))
      (1 / (modelSin k₂ a * modelSin k₂ b)) with hsign | hsign
  · linarith [mono_Icc |a - b| c hd (fun t ht ↦
      have htI : t ∈ Ioo 0 cHi := ⟨(abs_nonneg _).trans_lt ht.1, ht.2.trans hc2'⟩
      (hfac htI).2.symm ▸ mul_nonneg (hfac htI).1.le (sub_nonneg.2
        ((div_le_div_of_nonneg_right (hmono htI ⟨hc0, hc2'⟩ ht.2.le) hS1.le).trans hsign)))
      (left_mem_Icc.2 hc1) (right_mem_Icc.2 hc1) hc1]
  · linarith [anti_Icc c cHi hd (fun t ht ↦
      have htI : t ∈ Ioo 0 cHi := ⟨hc0.trans ht.1, ht.2⟩
      (hfac htI).2.symm ▸ mul_nonpos_of_nonneg_of_nonpos (hfac htI).1.le (sub_nonpos.2
        (hsign.le.trans (div_le_div_of_nonneg_right (hmono ⟨hc0, hc2'⟩ htI ht.1.le) hS1.le))))
      (left_mem_Icc.2 hc_hi) (right_mem_Icc.2 hc_hi) hc_hi]

private lemma sinh_div_self_le_of_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.sinh u / u ≤ Real.sinh v / v := by
  simpa [modelSin] using monotoneOn_modelSin_div (k₁ := -1) (k₂ := 0) (b := v + 1)
    (by norm_num) (by norm_num) ⟨hu, by linarith⟩ ⟨hu.trans_le huv, by linarith⟩ huv

private lemma one_le_sinh_div_self {u : ℝ} (hu : 0 < u) : 1 ≤ Real.sinh u / u :=
  (one_le_div hu).2 (by simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone hu.le)

end Helpers

/-! ### Constant-Curvature Comparison Cosine and Comparison Angle -/

section ComparisonAngleK

variable {X : Type*} [PseudoMetricSpace X]

/-- Constant-curvature-$k$ comparison cosine at $p$ between $x$ and $y$. -/
noncomputable def comparisonCosK (k : ℝ) (p x y : X) : ℝ :=
  if k < 0 then (Real.cosh (Real.sqrt (-k) * dist p x) * Real.cosh (Real.sqrt (-k) * dist p y) -
      Real.cosh (Real.sqrt (-k) * dist x y)) /
    (Real.sinh (Real.sqrt (-k) * dist p x) * Real.sinh (Real.sqrt (-k) * dist p y))
  else if k = 0 then comparisonCos p x y
  else (Real.cos (Real.sqrt k * dist x y) -
      Real.cos (Real.sqrt k * dist p x) * Real.cos (Real.sqrt k * dist p y)) /
    (Real.sin (Real.sqrt k * dist p x) * Real.sin (Real.sqrt k * dist p y))

lemma comparisonCosK_def (k : ℝ) (p x y : X) : comparisonCosK k p x y =
    if k < 0 then (Real.cosh (Real.sqrt (-k) * dist p x) * Real.cosh (Real.sqrt (-k) * dist p y) -
        Real.cosh (Real.sqrt (-k) * dist x y)) /
      (Real.sinh (Real.sqrt (-k) * dist p x) * Real.sinh (Real.sqrt (-k) * dist p y))
    else if k = 0 then comparisonCos p x y
    else (Real.cos (Real.sqrt k * dist x y) -
        Real.cos (Real.sqrt k * dist p x) * Real.cos (Real.sqrt k * dist p y)) /
      (Real.sin (Real.sqrt k * dist p x) * Real.sin (Real.sqrt k * dist p y)) := by rfl

/-- Constant-curvature-$k$ comparison angle $\tilde{\angle}_k(x p y) \in [0, \pi]$. -/
noncomputable def comparisonAngleK (k : ℝ) (p x y : X) : ℝ := Real.arccos (comparisonCosK k p x y)

lemma comparisonAngleK_def (k : ℝ) (p x y : X) :
    comparisonAngleK k p x y = Real.arccos (comparisonCosK k p x y) := by rfl

private lemma comparisonCosK_eq_realCosK (k : ℝ) (p x y : X) :
    comparisonCosK k p x y = realCosK k (dist p x) (dist p y) (dist x y) := by
  rw [comparisonCosK_def]; unfold realCosK modelCos modelSin
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [hk, hk.ne, ↓reduceIte]
    rw [show k * (Real.sinh _ / Real.sqrt (-k)) * (Real.sinh _ / Real.sqrt (-k)) =
        -(Real.sinh (Real.sqrt (-k) * dist p x) * Real.sinh (Real.sqrt (-k) * dist p y)) by
      field_simp [(Real.sqrt_pos.2 (neg_pos.2 hk)).ne']; rw [Real.sq_sqrt (neg_pos.2 hk).le]; ring,
      div_neg, ← neg_div, neg_sub]
  · simp [comparisonCos_def]
  · simp only [not_lt.2 hk.le, hk.ne', ↓reduceIte]
    rw [show k * (Real.sin _ / Real.sqrt k) * (Real.sin _ / Real.sqrt k) =
        Real.sin (Real.sqrt k * dist p x) * Real.sin (Real.sqrt k * dist p y) by
      field_simp [(Real.sqrt_pos.2 hk).ne']; rw [Real.sq_sqrt hk.le]]

@[simp, grind =] lemma comparisonCosK_zero (p x y : X) :
    comparisonCosK 0 p x y = comparisonCos p x y := by simp [comparisonCosK_def]

@[simp, grind =] lemma comparisonAngleK_zero (p x y : X) :
    comparisonAngleK 0 p x y = comparisonAngle p x y := by
  simp [comparisonAngleK_def, comparisonAngle_def]

@[simp, grind =] lemma comparisonCosK_neg_one (p x y : X) :
    comparisonCosK (-1) p x y = hypComparisonCos p x y := by
  rw [comparisonCosK_def, hypComparisonCos_def]; norm_num

@[simp, grind =] lemma comparisonAngleK_neg_one (p x y : X) :
    comparisonAngleK (-1) p x y = hypComparisonAngle p x y := by
  simp [comparisonAngleK_def, hypComparisonAngle_def]

lemma comparisonCosK_of_neg {k : ℝ} (hk : k < 0) (p x y : X) :
    comparisonCosK k p x y = (Real.cosh (Real.sqrt (-k) * dist p x) *
      Real.cosh (Real.sqrt (-k) * dist p y) - Real.cosh (Real.sqrt (-k) * dist x y)) /
      (Real.sinh (Real.sqrt (-k) * dist p x) * Real.sinh (Real.sqrt (-k) * dist p y)) := by
  rw [comparisonCosK_def]; simp only [hk, ↓reduceIte]

lemma comparisonCosK_comm (k : ℝ) (p x y : X) :
    comparisonCosK k p x y = comparisonCosK k p y x := by
  rw [comparisonCosK_def, comparisonCosK_def]; split_ifs
  · rw [dist_comm x y]; ring
  · exact comparisonCos_comm p x y
  · rw [dist_comm x y]; ring

lemma comparisonAngleK_comm (k : ℝ) (p x y : X) :
    comparisonAngleK k p x y = comparisonAngleK k p y x := by
  rw [comparisonAngleK_def, comparisonAngleK_def, comparisonCosK_comm]

private lemma comparisonCosK_eq_zero_of_dist_left (k : ℝ) {p x y : X} (hx : dist p x = 0) :
    comparisonCosK k p x y = 0 := by
  rw [comparisonCosK_def, hx]; split_ifs <;> simp [comparisonCos_def, hx]

@[simp, grind =] lemma comparisonCosK_left_self (k : ℝ) (p y : X) : comparisonCosK k p p y = 0 :=
  comparisonCosK_eq_zero_of_dist_left k (dist_self p)

@[simp, grind =] lemma comparisonCosK_right_self (k : ℝ) (p x : X) :
    comparisonCosK k p x p = 0 := by rw [comparisonCosK_comm]; exact comparisonCosK_left_self k p x

@[simp, grind =] lemma comparisonAngleK_left_self (k : ℝ) (p y : X) :
    comparisonAngleK k p p y = Real.pi / 2 := by simp [comparisonAngleK_def]

@[simp, grind =] lemma comparisonAngleK_right_self (k : ℝ) (p x : X) :
    comparisonAngleK k p x p = Real.pi / 2 := by simp [comparisonAngleK_def]

lemma comparisonAngleK_nonneg (k : ℝ) (p x y : X) : 0 ≤ comparisonAngleK k p x y :=
  Real.arccos_nonneg _

lemma comparisonAngleK_le_pi (k : ℝ) (p x y : X) : comparisonAngleK k p x y ≤ Real.pi :=
  Real.arccos_le_pi _

lemma comparisonCosK_mem_Icc {k : ℝ} (p x y : X)
    (hdom : 0 < k → dist p x < Real.pi / Real.sqrt k ∧ dist p y < Real.pi / Real.sqrt k ∧
      dist p x + dist p y + dist x y ≤ 2 * Real.pi / Real.sqrt k) :
    comparisonCosK k p x y ∈ Icc (-1 : ℝ) 1 := by
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x)) with hpx | hpx
  · rw [comparisonCosK_eq_zero_of_dist_left k hpx.symm]; norm_num
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := y)) with hpy | hpy
  · rw [comparisonCosK_comm, comparisonCosK_eq_zero_of_dist_left k hpy.symm]; norm_num
  rw [comparisonCosK_eq_realCosK]; exact realCosK_mem_Icc hpx hpy
    (by simpa only [dist_comm x p, dist_comm y p] using abs_dist_sub_le x y p)
    (by simpa only [dist_comm x p] using dist_triangle x p y) hdom

lemma comparisonCosK_mem_Icc_of_nonpos {k : ℝ} (hk : k ≤ 0) (p x y : X) :
    comparisonCosK k p x y ∈ Icc (-1 : ℝ) 1 :=
  comparisonCosK_mem_Icc p x y fun h ↦ absurd h (not_lt.2 hk)

lemma cos_comparisonAngleK_of_nonpos {k : ℝ} (hk : k ≤ 0) (p x y : X) :
    Real.cos (comparisonAngleK k p x y) = comparisonCosK k p x y :=
  Real.cos_arccos (comparisonCosK_mem_Icc_of_nonpos hk p x y).1
    (comparisonCosK_mem_Icc_of_nonpos hk p x y).2

lemma cos_comparisonAngleK_of_pos {k : ℝ} {p x y : X}
    (hx : dist p x < Real.pi / Real.sqrt k) (hy : dist p y < Real.pi / Real.sqrt k)
    (hperi : dist p x + dist p y + dist x y ≤ 2 * Real.pi / Real.sqrt k) :
    Real.cos (comparisonAngleK k p x y) = comparisonCosK k p x y :=
  Real.cos_arccos (comparisonCosK_mem_Icc p x y fun _ ↦ ⟨hx, hy, hperi⟩).1
    (comparisonCosK_mem_Icc p x y fun _ ↦ ⟨hx, hy, hperi⟩).2

/-- Hyperbolic law of cosines for `Metric.comparisonAngleK` at $k < 0$. -/
theorem cosh_mul_dist_eq_of_comparisonAngleK {k : ℝ} (hk : k < 0) (p x y : X) :
    Real.cosh (Real.sqrt (-k) * dist x y) =
      Real.cosh (Real.sqrt (-k) * dist p x) * Real.cosh (Real.sqrt (-k) * dist p y) -
        Real.sinh (Real.sqrt (-k) * dist p x) * Real.sinh (Real.sqrt (-k) * dist p y) *
          Real.cos (comparisonAngleK k p x y) := by
  let m := rescaledPseudoMetric (X := X) (Real.sqrt_pos.2 (neg_pos.2 hk))
  have h := @cosh_dist_eq_of_hypComparisonAngle (RescaledCarrier X) m ⟨p⟩ ⟨x⟩ ⟨y⟩
  rw [show @hypComparisonAngle (RescaledCarrier X) m ⟨p⟩ ⟨x⟩ ⟨y⟩ = comparisonAngleK k p x y by
    rw [hypComparisonAngle_def, hypComparisonCos_def, comparisonAngleK_def,
      comparisonCosK_of_neg hk]; rfl] at h; exact h

/-- Spherical law of cosines for `Metric.comparisonAngleK` at $k > 0$. -/
theorem cos_mul_dist_eq_of_comparisonAngleK {k : ℝ} (hk : 0 < k) {p x y : X}
    (hx : dist p x < Real.pi / Real.sqrt k) (hy : dist p y < Real.pi / Real.sqrt k)
    (hperi : dist p x + dist p y + dist x y ≤ 2 * Real.pi / Real.sqrt k) :
    Real.cos (Real.sqrt k * dist x y) =
      Real.cos (Real.sqrt k * dist p x) * Real.cos (Real.sqrt k * dist p y) +
        Real.sin (Real.sqrt k * dist p x) * Real.sin (Real.sqrt k * dist p y) *
          Real.cos (comparisonAngleK k p x y) := by
  rw [cos_comparisonAngleK_of_pos hx hy hperi, comparisonCosK_def]
  simp only [not_lt.2 hk.le, hk.ne', ↓reduceIte]
  have h0 {u v : X} (hu : 0 = dist p u) : dist u v = dist p v := le_antisymm
    (by simpa [dist_comm u p, ← hu] using dist_triangle u p v)
    (by simpa [← hu] using dist_triangle p u v)
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x)) with hpx | hpx; · simp [← hpx, h0 hpx]
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := y)) with hpy | hpy
  · rw [dist_comm x y, h0 hpy]; simp [← hpy]
  field_simp [(sin_mul_pos_of_dom hk hpx hx).ne', (sin_mul_pos_of_dom hk hpy hy).ne']; ring

/-- Metric rescaling: $\cos \tilde{\angle}_k(f(x) f(p) f(y)) = \cos \tilde{\angle}_{c^2 k}(x p y)$.
-/
theorem comparisonCosK_of_dist_eq_mul {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} {c : ℝ}
    (hc : 0 < c) (hf : ∀ u v : X, dist (f u) (f v) = c * dist u v) (k : ℝ) (p x y : X) :
    comparisonCosK k (f p) (f x) (f y) = comparisonCosK (c ^ 2 * k) p x y := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc; rw [comparisonCosK_def, comparisonCosK_def]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hsq : Real.sqrt (-(c ^ 2 * k)) = Real.sqrt (-k) * c := by
      rw [show -(c ^ 2 * k) = (-k) * c ^ 2 by ring, Real.sqrt_mul (neg_pos.2 hk).le,
        Real.sqrt_sq hc.le]
    simp only [hk, mul_neg_of_pos_of_neg hc2 hk, ↓reduceIte, hf, hsq, mul_assoc]
  · simp only [mul_zero, lt_self_iff_false, ↓reduceIte, comparisonCos_def, hf]; field_simp [hc2.ne']
  · have hck := mul_pos hc2 hk
    have hsq : Real.sqrt (c ^ 2 * k) = Real.sqrt k * c := by
      rw [mul_comm, Real.sqrt_mul hk.le, Real.sqrt_sq hc.le]
    simp only [not_lt.2 hk.le, hk.ne', not_lt.2 hck.le, hck.ne', ↓reduceIte, hf, hsq, mul_assoc]

theorem comparisonAngleK_of_dist_eq_mul {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} {c : ℝ}
    (hc : 0 < c) (hf : ∀ u v : X, dist (f u) (f v) = c * dist u v) (k : ℝ) (p x y : X) :
    comparisonAngleK k (f p) (f x) (f y) = comparisonAngleK (c ^ 2 * k) p x y := by
  rw [comparisonAngleK_def, comparisonAngleK_def, comparisonCosK_of_dist_eq_mul hc hf]

/-- Curvature antitonicity of `Metric.comparisonCosK` across all $k_1 \le k_2 \in \mathbb{R}$. -/
theorem comparisonCosK_anti_k {k₁ k₂ : ℝ} (h12 : k₁ ≤ k₂) (p x y : X)
    (hdom : 0 < k₂ → dist p x < Real.pi / Real.sqrt k₂ ∧ dist p y < Real.pi / Real.sqrt k₂ ∧
      dist p x + dist p y + dist x y ≤ 2 * Real.pi / Real.sqrt k₂) :
    comparisonCosK k₂ p x y ≤ comparisonCosK k₁ p x y := by
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x)) with hpx | hpx
  · simp [comparisonCosK_eq_zero_of_dist_left _ hpx.symm]
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := y)) with hpy | hpy
  · rw [comparisonCosK_comm, comparisonCosK_comm k₁]
    simp [comparisonCosK_eq_zero_of_dist_left _ hpy.symm]
  rw [comparisonCosK_eq_realCosK, comparisonCosK_eq_realCosK]; exact realCosK_anti_k h12 hpx hpy
    (by simpa only [dist_comm x p, dist_comm y p] using abs_dist_sub_le x y p)
    (by simpa only [dist_comm x p] using dist_triangle x p y) hdom

/-- Curvature monotonicity of `Metric.comparisonAngleK` across all $k_1 \le k_2 \in \mathbb{R}$. -/
theorem comparisonAngleK_mono_k {k₁ k₂ : ℝ} (h12 : k₁ ≤ k₂) (p x y : X)
    (hdom : 0 < k₂ → dist p x < Real.pi / Real.sqrt k₂ ∧ dist p y < Real.pi / Real.sqrt k₂ ∧
      dist p x + dist p y + dist x y ≤ 2 * Real.pi / Real.sqrt k₂) :
    comparisonAngleK k₁ p x y ≤ comparisonAngleK k₂ p x y :=
  Real.arccos_le_arccos (comparisonCosK_anti_k h12 p x y hdom)

theorem comparisonAngleK_mono_k_of_nonpos {k₁ k₂ : ℝ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ 0) (p x y : X) :
    comparisonAngleK k₁ p x y ≤ comparisonAngleK k₂ p x y :=
  comparisonAngleK_mono_k h12 p x y fun h ↦ absurd h (not_lt.2 hk₂)

theorem comparisonAngleK_le_comparisonAngle_of_nonpos {k : ℝ} (hk : k ≤ 0) (p x y : X) :
    comparisonAngleK k p x y ≤ comparisonAngle p x y := by
  simpa using comparisonAngleK_mono_k_of_nonpos hk le_rfl p x y

/-- Quantitative half-angle comparison between Euclidean and hyperbolic ($k < 0$) comparison angles
on $\overline{B}(p, R)$. -/
theorem sin_comparisonAngle_div_two_le_of_neg {k R : ℝ} (hk : k < 0) (hR : 0 < R) {p x y : X}
    (hx : dist p x ≤ R) (hy : dist p y ≤ R) : Real.sin (comparisonAngle p x y / 2) ≤
      (Real.sinh (Real.sqrt (-k) * R) / (Real.sqrt (-k) * R)) *
        Real.sin (comparisonAngleK k p x y / 2) := by
  set r := Real.sqrt (-k); have hr := Real.sqrt_pos.2 (neg_pos.2 hk)
  set C := Real.sinh (r * R) / (r * R); have hC1 := one_le_sinh_div_self (mul_pos hr hR)
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have hsn {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (x := θ / 2) (by linarith) (by linarith [Real.pi_pos])
  have hdeg (h1 : comparisonCosK k p x y = 0) (h2 : comparisonCos p x y = 0) :
      Real.sin (comparisonAngle p x y / 2) ≤ C * Real.sin (comparisonAngleK k p x y / 2) := by
    have := hsn (comparisonAngleK_nonneg k p x y) (comparisonAngleK_le_pi k p x y)
    rw [show comparisonAngle p x y = comparisonAngleK k p x y by
      rw [comparisonAngle_def, comparisonAngleK_def, h1, h2]]; nlinarith
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x)) with hpx | hpx
  · exact hdeg (comparisonCosK_eq_zero_of_dist_left k hpx.symm) (by simp [comparisonCos_def, ← hpx])
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := y)) with hpy | hpy
  · exact hdeg (by rw [comparisonCosK_comm]; exact comparisonCosK_eq_zero_of_dist_left k hpy.symm)
      (by simp [comparisonCos_def, ← hpy])
  let m := rescaledPseudoMetric (X := X) hr
  have h1sub := @one_sub_comparisonCos_mul_le_one_sub_hypComparisonCos (RescaledCarrier X) m
    ⟨p⟩ ⟨x⟩ ⟨y⟩ (mul_pos hr hpx) (mul_pos hr hpy)
  rw [show @comparisonCos (RescaledCarrier X) m ⟨p⟩ ⟨x⟩ ⟨y⟩ = comparisonCos p x y by
        simpa using @comparisonCosK_of_dist_eq_mul X _ (RescaledCarrier X) m RescaledCarrier.mk r hr
          (fun _ _ ↦ rfl) 0 p x y,
      show @hypComparisonCos (RescaledCarrier X) m ⟨p⟩ ⟨x⟩ ⟨y⟩ = comparisonCosK k p x y by
        rw [hypComparisonCos_def, comparisonCosK_of_neg hk]; rfl] at h1sub
  have hinv {u : ℝ} (hu : 0 < u) (hle : u ≤ r * R) : 1 / C ≤ u / Real.sinh u := by
    rw [div_le_div_iff₀ hC0 (Real.sinh_pos_iff.2 hu), one_mul, mul_comm]
    exact (div_le_iff₀ hu).1 (sinh_div_self_le_of_le hu hle)
  have hhalf θ : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hstep := (mul_le_mul_of_nonneg_right (mul_le_mul
    (hinv (mul_pos hr hpx) (mul_le_mul_of_nonneg_left hx hr.le))
    (hinv (mul_pos hr hpy) (mul_le_mul_of_nonneg_left hy hr.le)) (by positivity) (by positivity))
    (by linarith [comparisonCos_le_one p x y])).trans h1sub
  rw [← cos_comparisonAngle, ← cos_comparisonAngleK_of_nonpos hk.le, hhalf, hhalf] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg C)
  rw [show C ^ 2 * (1 / C * (1 / C) * (2 * Real.sin (comparisonAngle p x y / 2) ^ 2)) =
    2 * Real.sin (comparisonAngle p x y / 2) ^ 2 by field_simp [hC0.ne']] at hmul
  exact (sq_le_sq₀ (hsn (comparisonAngle_nonneg p x y) (comparisonAngle_le_pi p x y))
    (mul_nonneg hC0.le (hsn (comparisonAngleK_nonneg k p x y) (comparisonAngleK_le_pi k p x y)))).1
    (by nlinarith [mul_pow C (Real.sin (comparisonAngleK k p x y / 2)) 2])

/-- Quantitative linear comparison between Euclidean and hyperbolic ($k < 0$) comparison angles
on $\overline{B}(p, R)$. -/
theorem comparisonAngle_le_mul_comparisonAngleK_of_neg {k R : ℝ} (hk : k < 0) (hR : 0 < R)
    {p x y : X} (hx : dist p x ≤ R) (hy : dist p y ≤ R) : comparisonAngle p x y ≤
      (Real.pi / 2) * (Real.sinh (Real.sqrt (-k) * R) / (Real.sqrt (-k) * R)) *
        comparisonAngleK k p x y := by
  have hlo : comparisonAngle p x y / Real.pi ≤ Real.sin (comparisonAngle p x y / 2) := by
    simpa [show 2 / Real.pi * (comparisonAngle p x y / 2) = comparisonAngle p x y / Real.pi by ring]
      using Real.mul_le_sin (div_nonneg (comparisonAngle_nonneg p x y) zero_le_two)
        (div_le_div_of_nonneg_right (comparisonAngle_le_pi p x y) zero_le_two)
  have hrR := mul_pos (Real.sqrt_pos.2 (neg_pos.2 hk)) hR
  have := mul_le_mul_of_nonneg_left (hlo.trans <| (sin_comparisonAngle_div_two_le_of_neg hk hR hx
    hy).trans <| mul_le_mul_of_nonneg_left (Real.sin_le (div_nonneg
      (comparisonAngleK_nonneg k p x y) zero_le_two))
      (div_nonneg (Real.sinh_nonneg_iff.2 hrR.le) hrR.le)) Real.pi_pos.le
  rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at this; linarith

end ComparisonAngleK

/-! ### Metric-Space Alignment and Continuity for `comparisonAngleK` -/

section MetricSpaceComparisonK

variable {X : Type*} [MetricSpace X]

theorem comparisonCosK_eq_neg_one_iff_of_nonpos {k : ℝ} (hk : k ≤ 0) {p x y : X}
    (hx : x ≠ p) (hy : y ≠ p) : comparisonCosK k p x y = -1 ↔ dist x y = dist x p + dist p y := by
  rcases eq_or_lt_of_le hk with rfl | hk_neg; · simpa using comparisonCos_eq_neg_one_iff hx hy
  have hr := Real.sqrt_pos.2 (neg_pos.2 hk_neg); let m := rescaledMetric (X := X) hr
  have hiff := @hypComparisonCos_eq_neg_one_iff (RescaledCarrier X) m ⟨p⟩ ⟨x⟩ ⟨y⟩
    (fun h ↦ hx (congrArg RescaledCarrier.val h)) (fun h ↦ hy (congrArg RescaledCarrier.val h))
  rw [show @hypComparisonCos (RescaledCarrier X) m.toPseudoMetricSpace ⟨p⟩ ⟨x⟩ ⟨y⟩ =
    comparisonCosK k p x y by rw [hypComparisonCos_def, comparisonCosK_of_neg hk_neg]; rfl] at hiff
  change comparisonCosK k p x y = -1 ↔
    Real.sqrt (-k) * dist x y = Real.sqrt (-k) * dist x p + Real.sqrt (-k) * dist p y at hiff
  rwa [← mul_add, mul_right_inj' hr.ne'] at hiff

theorem comparisonAngleK_eq_pi_iff_of_nonpos {k : ℝ} (hk : k ≤ 0) {p x y : X}
    (hx : x ≠ p) (hy : y ≠ p) :
    comparisonAngleK k p x y = Real.pi ↔ dist x y = dist x p + dist p y := by
  rw [comparisonAngleK_def, Real.arccos_eq_pi, ← comparisonCosK_eq_neg_one_iff_of_nonpos hk hx hy]
  exact ⟨fun h ↦ le_antisymm h (comparisonCosK_mem_Icc_of_nonpos hk p x y).1, fun h ↦ h.le⟩

theorem continuousAt_comparisonCosK {k : ℝ} {p x y : X} (hx : x ≠ p) (hy : y ≠ p)
    (hdom : 0 < k → dist p x < Real.pi / Real.sqrt k ∧ dist p y < Real.pi / Real.sqrt k) :
    ContinuousAt (fun q : X × X × X ↦ comparisonCosK k q.1 q.2.1 q.2.2) (p, x, y) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [comparisonCosK_of_neg hk]; have hr := Real.sqrt_pos.2 (neg_pos.2 hk)
    fun_prop (disch := exact (mul_pos (Real.sinh_pos_iff.2 (mul_pos hr (dist_pos.2 hx.symm)))
      (Real.sinh_pos_iff.2 (mul_pos hr (dist_pos.2 hy.symm)))).ne')
  · simp only [comparisonCosK_zero]; exact continuousAt_comparisonCos hx hy
  · simp only [comparisonCosK_def, not_lt.2 hk.le, hk.ne', ↓reduceIte]
    fun_prop (disch := exact (mul_pos (sin_mul_pos_of_dom hk (dist_pos.2 hx.symm) (hdom hk).1)
      (sin_mul_pos_of_dom hk (dist_pos.2 hy.symm) (hdom hk).2)).ne')

theorem continuousAt_comparisonAngleK {k : ℝ} {p x y : X} (hx : x ≠ p) (hy : y ≠ p)
    (hdom : 0 < k → dist p x < Real.pi / Real.sqrt k ∧ dist p y < Real.pi / Real.sqrt k) :
    ContinuousAt (fun q : X × X × X ↦ comparisonAngleK k q.1 q.2.1 q.2.2) (p, x, y) :=
  Real.continuous_arccos.continuousAt.comp (continuousAt_comparisonCosK hx hy hdom)

end MetricSpaceComparisonK

/-! ### Alexandrov Curvature Bounded Below (`IsCBB`) -/

section CBB

/-- A metric space $X$ has *Alexandrov curvature bounded below by $k \in \mathbb{R}$*
($\mathrm{CBB}(k)$) if for $k > 0$ every triangle has perimeter at most $2 \pi / \sqrt{k}$ and
every quadruple $(p; a, b, c)$ with $a, b, c \ne p$ (and $d(p, a), d(p, b), d(p, c) <
\pi / \sqrt{k}$ when $k > 0$) satisfies
$\tilde{\angle}_k(a p b) + \tilde{\angle}_k(b p c) + \tilde{\angle}_k(c p a) \le 2\pi$. -/
def IsCBB (k : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  (0 < k → ∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * Real.pi / Real.sqrt k) ∧
  ∀ p a b c : X, a ≠ p → b ≠ p → c ≠ p →
    (0 < k → dist p a < Real.pi / Real.sqrt k ∧ dist p b < Real.pi / Real.sqrt k ∧
      dist p c < Real.pi / Real.sqrt k) →
    comparisonAngleK k p a b + comparisonAngleK k p b c + comparisonAngleK k p c a ≤ 2 * Real.pi

variable {X : Type*} [MetricSpace X]

@[simp, grind =] lemma isCBB_iff {k : ℝ} : IsCBB k X ↔
    (0 < k → ∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * Real.pi / Real.sqrt k) ∧
      ∀ p a b c : X, a ≠ p → b ≠ p → c ≠ p → (0 < k → dist p a < Real.pi / Real.sqrt k ∧
        dist p b < Real.pi / Real.sqrt k ∧ dist p c < Real.pi / Real.sqrt k) →
        comparisonAngleK k p a b + comparisonAngleK k p b c + comparisonAngleK k p c a ≤
          2 * Real.pi := by rfl

lemma IsCBB.dist_le_pi_div_sqrt {k : ℝ} (h : IsCBB k X) (hk : 0 < k) (x y : X) :
    dist x y ≤ Real.pi / Real.sqrt k := by
  have hp := h.1 hk x y y; rw [dist_self, add_zero, dist_comm y x, mul_div_assoc] at hp; linarith

theorem isCBB_iff_of_nonpos {k : ℝ} (hk : k ≤ 0) : IsCBB k X ↔
    ∀ p a b c : X, a ≠ p → b ≠ p → c ≠ p →
      comparisonAngleK k p a b + comparisonAngleK k p b c + comparisonAngleK k p c a ≤
        2 * Real.pi :=
  ⟨fun ⟨_, hs⟩ p a b c ha hb hc ↦ hs p a b c ha hb hc fun h ↦ absurd h (not_lt.2 hk),
    fun hs ↦ ⟨fun h ↦ absurd h (not_lt.2 hk), fun p a b c ha hb hc _ ↦ hs p a b c ha hb hc⟩⟩

theorem isCBB_zero_iff : IsCBB 0 X ↔ ∀ p a b c : X, a ≠ p → b ≠ p → c ≠ p →
    comparisonAngle p a b + comparisonAngle p b c + comparisonAngle p c a ≤ 2 * Real.pi := by simp

/-- In any geodesic metric space, `Metric.IsCBB 0 X` is equivalent to `TauCeti.IsCBBZeroSpace X`. -/
theorem isCBB_zero_iff_isCBBZeroSpace [TauCeti.IsGeodesicSpace X] :
    IsCBB 0 X ↔ TauCeti.IsCBBZeroSpace X :=
  isCBB_zero_iff.trans TauCeti.isCBBZeroSpace_iff_comparisonAngle_sum_le.symm

/-- Curvature monotonicity of `Metric.IsCBB` for $k_1 \le k_2 \le 0$. -/
theorem IsCBB.mono_of_nonpos {k₁ k₂ : ℝ} (h : IsCBB k₂ X) (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ 0) :
    IsCBB k₁ X := (isCBB_iff_of_nonpos (h12.trans hk₂)).2 fun p a b c ha hb hc ↦ by
  linarith [(isCBB_iff_of_nonpos hk₂).1 h p a b c ha hb hc,
    comparisonAngleK_mono_k_of_nonpos h12 hk₂ p a b,
    comparisonAngleK_mono_k_of_nonpos h12 hk₂ p b c,
    comparisonAngleK_mono_k_of_nonpos h12 hk₂ p c a]

/-- Curvature monotonicity of `Metric.IsCBB` in geodesic spaces for all $k_1 \le k_2$. -/
theorem IsCBB.mono [TauCeti.IsGeodesicSpace X] {k₁ k₂ : ℝ} (h : IsCBB k₂ X) (h12 : k₁ ≤ k₂) :
    IsCBB k₁ X := by
  rcases le_or_gt k₂ 0 with hk₂ | hk₂; · exact h.mono_of_nonpos h12 hk₂
  refine isCBB_iff.2 ⟨fun hk₁ x y z ↦ (h.1 hk₂ x y z).trans (div_le_div_of_nonneg_left
    (by positivity) (Real.sqrt_pos.2 hk₁) (Real.sqrt_le_sqrt h12)), fun p a b c ha hb hc hdom1 ↦ ?_⟩
  obtain ⟨γa, hγa⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p a
  obtain ⟨γb, hγb⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p b
  obtain ⟨γc, hγc⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p c
  have hlim {u v : X} {γ σ : ℝ → X} (hu : u ≠ p) (hv : v ≠ p)
      (hγ : TauCeti.IsGeodesicSegment γ p u) (hσ : TauCeti.IsGeodesicSegment σ p v)
      (hd : 0 < k₁ → dist p u < Real.pi / Real.sqrt k₁ ∧ dist p v < Real.pi / Real.sqrt k₁) :
      Tendsto (fun t ↦ comparisonAngleK k₁ p (γ t) (σ t)) (𝓝[<] 1)
        (𝓝 (comparisonAngleK k₁ p u v)) :=
    let ht {w} {τ : ℝ → X} (hτ : TauCeti.IsGeodesicSegment τ p w) : Tendsto τ (𝓝[<] 1) (𝓝 w) :=
      (hτ.target ▸ (hτ.continuousOn.continuousWithinAt (right_mem_Icc.2 zero_le_one)).tendsto)
        |>.mono_left (nhdsWithin_le_iff.2
          (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
    ((continuousAt_comparisonAngleK hu hv hd).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ((ht hγ).prodMk_nhds (ht hσ)))).congr fun _ ↦ rfl
  have _ : Filter.NeBot (𝓝[<] (1 : ℝ)) := nhdsWithin_Iio_neBot le_rfl
  refine le_of_tendsto (((hlim ha hb hγa hγb fun hk₁ ↦ ⟨(hdom1 hk₁).1, (hdom1 hk₁).2.1⟩).add
    (hlim hb hc hγb hγc fun hk₁ ↦ ⟨(hdom1 hk₁).2.1, (hdom1 hk₁).2.2⟩)).add
    (hlim hc ha hγc hγa fun hk₁ ↦ ⟨(hdom1 hk₁).2.2, (hdom1 hk₁).1⟩)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have hpt {u : X} {γ : ℝ → X} (hu : u ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p u) :
      γ t ≠ p ∧ dist p (γ t) < Real.pi / Real.sqrt k₂ := by
    have hdu := dist_pos.2 hu.symm; have hdt := hγ.dist_source_apply (Ioo_subset_Icc_self ht)
    exact ⟨fun e ↦ (mul_pos ht.1 hdu).ne (by rwa [e, dist_self] at hdt),
      (hdt.trans_lt (by nlinarith [ht.2])).trans_le (h.dist_le_pi_div_sqrt hk₂ p u)⟩
  obtain ⟨ha', haL⟩ := hpt ha hγa; obtain ⟨hb', hbL⟩ := hpt hb hγb; obtain ⟨hc', hcL⟩ := hpt hc hγc
  have hmk {u v : X} (hu : dist p u < Real.pi / Real.sqrt k₂)
      (hv : dist p v < Real.pi / Real.sqrt k₂) := comparisonAngleK_mono_k h12 p u v fun _ ↦
    ⟨hu, hv, by have hp := h.1 hk₂ p u v; rw [dist_comm v p] at hp; linarith⟩
  linarith [h.2 p _ _ _ ha' hb' hc' fun _ ↦ ⟨haL, hbL, hcL⟩, hmk haL hbL, hmk hbL hcL, hmk hcL haL]

/-- Rescaling of `Metric.IsCBB` under a $c$-similitude ($c > 0$): $k \mapsto k / c^2$. -/
theorem IsCBB.of_dist_eq_mul {Y : Type*} [MetricSpace Y] {k c : ℝ} (hc : 0 < c)
    (e : X ≃ Y) (he : ∀ u v : X, dist (e u) (e v) = c * dist u v) (h : IsCBB k X) :
    IsCBB (k / c ^ 2) Y := by
  have hc2 := sq_pos_of_pos hc; have hkc : c ^ 2 * (k / c ^ 2) = k := by field_simp
  have he_inv u v : dist u v = c * dist (e.symm u) (e.symm v) := by
    simpa using he (e.symm u) (e.symm v)
  refine isCBB_iff.2 ⟨fun hk' x y z ↦ ?_, fun p a b c' ha hb hc' hdom' ↦ ?_⟩
  · have hk : 0 < k := hkc ▸ mul_pos hc2 hk'
    rw [he_inv x y, he_inv y z, he_inv z x, Real.sqrt_div hk.le, Real.sqrt_sq hc.le,
      div_div_eq_mul_div, ← mul_add, ← mul_add]
    have := mul_le_mul_of_nonneg_left (h.1 hk (e.symm x) (e.symm y) (e.symm z)) hc.le
    linarith [show c * (2 * Real.pi / Real.sqrt k) = 2 * Real.pi * c / Real.sqrt k by ring]
  · have hang u v : comparisonAngleK (k / c ^ 2) p u v =
        comparisonAngleK k (e.symm p) (e.symm u) (e.symm v) := by
      have h1 := comparisonAngleK_of_dist_eq_mul hc he (k / c ^ 2) (e.symm p) (e.symm u) (e.symm v)
      simp only [Equiv.apply_symm_apply, hkc] at h1; exact h1
    rw [hang a b, hang b c', hang c' a]
    refine h.2 _ _ _ _ (e.symm.injective.ne ha) (e.symm.injective.ne hb) (e.symm.injective.ne hc')
      fun hk ↦ ?_
    obtain ⟨ha1, hb1, hc1⟩ := hdom' (div_pos hk hc2)
    have hlt {u : Y} (hu : dist p u < Real.pi / Real.sqrt (k / c ^ 2)) :
        dist (e.symm p) (e.symm u) < Real.pi / Real.sqrt k := by
      rw [he_inv p u, Real.sqrt_div hk.le, Real.sqrt_sq hc.le, div_div_eq_mul_div,
        mul_comm Real.pi c, mul_div_assoc] at hu; exact (mul_lt_mul_iff_right₀ hc).1 hu
    exact ⟨hlt ha1, hlt hb1, hlt hc1⟩

end CBB

/-! ### Geodesic Triangle Comparison and Hinge Monotonicity in $\mathrm{CBB}(k)$ ($k \le 0$) -/

section GeodesicComparison

variable {X : Type*} [MetricSpace X]

/-- Midpoint hyperbolic CN inequality in a $\mathrm{CBB}(k)$ space ($k < 0$). -/
theorem IsCBB.le_two_mul_cosh_mul_cosh_of_dist_eq_half {k : ℝ} (hk : k < 0) (h : IsCBB k X)
    {x y m : X} (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) (z : X) :
    Real.cosh (Real.sqrt (-k) * dist z x) + Real.cosh (Real.sqrt (-k) * dist z y) ≤
      2 * Real.cosh (Real.sqrt (-k) * (dist x y / 2)) * Real.cosh (Real.sqrt (-k) * dist z m) := by
  by_cases hxy : x = y
  · subst hxy; rw [dist_self, zero_div, dist_eq_zero] at hx; subst hx; simp; linarith
  by_cases hzm : z = m
  · subst hzm; rw [dist_self, mul_zero, Real.cosh_zero, mul_one, dist_comm z x, hx, hy]; linarith
  have hℓ : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
  have hxm : x ≠ m := fun e ↦ hℓ.ne' (by rw [← hx, e, dist_self])
  have hym : y ≠ m := fun e ↦ hℓ.ne' (by rw [← hy, e, dist_self])
  have hpi : comparisonAngleK k m x y = Real.pi := by
    rw [comparisonAngleK_eq_pi_iff_of_nonpos hk.le hxm hym, hx, hy]; ring
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (comparisonAngleK_nonneg k m z x)
    (sub_le_self _ (comparisonAngleK_nonneg k m y z))
    (by linarith [(isCBB_iff_of_nonpos hk.le).1 h m x y z hxm hym hzm])
  rw [Real.cos_pi_sub, comparisonAngleK_comm k m z x, cos_comparisonAngleK_of_nonpos hk.le,
    cos_comparisonAngleK_of_nonpos hk.le] at hcos
  have hadd : 0 ≤ comparisonCosK k m x z + comparisonCosK k m y z := by linarith
  have hden := mul_pos (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hk)) hℓ))
    (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hk)) (dist_pos.2 (Ne.symm hzm))))
  rw [comparisonCosK_of_neg hk, comparisonCosK_of_neg hk, dist_comm m x, hx, hy, ← add_div] at hadd
  have hnum := ((div_nonneg_iff.1 hadd).resolve_right fun h' ↦ absurd h'.2 (not_le.2 hden)).1
  rw [dist_comm x z, dist_comm y z, dist_comm m z] at hnum; linarith

/-- **Point-on-side hyperbolic triangle comparison in a $\mathrm{CBB}(k)$ space ($k < 0$).** -/
theorem IsCBB.le_sinh_mul_cosh_dist {k : ℝ} (hk : k < 0) (h : IsCBB k X) {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sinh ((1 - t) * (Real.sqrt (-k) * dist x y)) * Real.cosh (Real.sqrt (-k) * dist z x) +
        Real.sinh (t * (Real.sqrt (-k) * dist x y)) * Real.cosh (Real.sqrt (-k) * dist z y) ≤
      Real.sinh (Real.sqrt (-k) * dist x y) * Real.cosh (Real.sqrt (-k) * dist z (γ t)) := by
  set r := Real.sqrt (-k); have hr := Real.sqrt_pos.2 (neg_pos.2 hk); set L := dist x y
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hL0 | hL
  · change (0 : ℝ) = L at hL0; simp [← hL0]
  set rL := r * L; have hrL : 0 < rL := mul_pos hr hL
  let g u := Real.sinh ((1 - u) * rL) * Real.cosh (r * dist z x) +
    Real.sinh (u * rL) * Real.cosh (r * dist z y) - Real.sinh rL * Real.cosh (r * dist z (γ u))
  suffices hg : g t ≤ 0 from sub_nonpos.1 hg
  have hgc : ContinuousOn g (Icc 0 1) := by
    have : ContinuousOn (fun u ↦ dist z (γ u)) (Icc 0 1) :=
      (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
    fun_prop (disch := assumption)
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hgc
  suffices hu₀_le : g u₀ ≤ 0 from (hmax ht).trans hu₀_le
  by_contra! hpos
  have hδ : 0 < min u₀ (1 - u₀) := lt_min
    (lt_of_le_of_ne hu₀.1 fun e ↦ by simp [g, hγ.source, ← e] at hpos)
    (sub_pos.2 (lt_of_le_of_ne hu₀.2 fun e ↦ by simp [g, hγ.target, e] at hpos))
  set δ := min u₀ (1 - u₀)
  have haI : u₀ - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [min_le_left u₀ (1 - u₀)], by linarith [hu₀.2]⟩
  have hbI : u₀ + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu₀.1], by linarith [min_le_right u₀ (1 - u₀)]⟩
  have hcbb := h.le_two_mul_cosh_mul_cosh_of_dist_eq_half hk
    (hγ.dist_apply_apply_midpoint haI hbI) (hγ.dist_apply_midpoint_apply haI hbI) z
  rw [show midpoint ℝ (u₀ - δ) (u₀ + δ) = u₀ by
        rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring,
      hγ.dist_eq _ haI _ hbI, show u₀ - δ - (u₀ + δ) = -(2 * δ) by ring, abs_neg,
      abs_of_pos (by positivity), show r * (2 * δ * L / 2) = δ * rL by dsimp only [rL]; ring]
    at hcbb
  have hid w : 2 * Real.cosh (δ * rL) * Real.sinh (w * rL) =
      Real.sinh ((w - δ) * rL) + Real.sinh ((w + δ) * rL) := by
    rw [sub_mul, add_mul, Real.sinh_sub, Real.sinh_add]; ring
  have hid1 := hid (1 - u₀)
  rw [show 1 - u₀ - δ = 1 - (u₀ + δ) by ring, show 1 - u₀ + δ = 1 - (u₀ - δ) by ring] at hid1
  have hlin : 2 * Real.cosh (δ * rL) * g u₀ - (g (u₀ - δ) + g (u₀ + δ)) =
      Real.sinh rL * (Real.cosh (r * dist z (γ (u₀ - δ))) + Real.cosh (r * dist z (γ (u₀ + δ))) -
        2 * Real.cosh (δ * rL) * Real.cosh (r * dist z (γ u₀))) := by
    dsimp only [g]
    linear_combination Real.cosh (r * dist z x) * hid1 + Real.cosh (r * dist z y) * hid u₀
  have hga : g (u₀ - δ) ≤ g u₀ := hmax haI; have hgb : g (u₀ + δ) ≤ g u₀ := hmax hbI
  linarith [mul_lt_mul_of_pos_right (Real.one_lt_cosh.2 (mul_pos hδ hrL).ne') hpos,
    mul_nonpos_of_nonneg_of_nonpos (Real.sinh_pos_iff.2 hrL).le (sub_nonpos.2 (hcbb :
      Real.cosh (r * dist z (γ (u₀ - δ))) + Real.cosh (r * dist z (γ (u₀ + δ))) ≤
        2 * Real.cosh (δ * rL) * Real.cosh (r * dist z (γ u₀))))]

/-- Point-on-side Euclidean triangle comparison in a $\mathrm{CBB}(0)$ geodesic space. -/
theorem IsCBB.le_dist_sq [TauCeti.IsGeodesicSpace X] (h : IsCBB 0 X) {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 ≤ dist z (γ t) ^ 2 :=
  have := isCBB_zero_iff_isCBBZeroSpace.1 h; hγ.le_dist_sq z ht

private lemma comparisonCosK_mono_left_of_neg {k : ℝ} (hk : k < 0) (h : IsCBB k X)
    {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y)
    {s s' t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') : comparisonCosK k p (γ s) (σ t) ≤ comparisonCosK k p (γ s') (σ t) := by
  have hsI := Ioc_subset_Icc_self hs; have hs'I := Ioc_subset_Icc_self hs'
  have htI := Ioc_subset_Icc_self ht; set q := s / s'
  have hqs : q * s' = s := div_mul_cancel₀ s hs'.1.ne'
  have hτ := hγ.comp_lineMap (left_mem_Icc.2 zero_le_one) hs'I; rw [hγ.source] at hτ
  set r := Real.sqrt (-k); have hr := Real.sqrt_pos.2 (neg_pos.2 hk)
  have hcbb := h.le_sinh_mul_cosh_dist hk hτ (σ t)
    ⟨(div_pos hs.1 hs'.1).le, (div_le_one hs'.1).2 hss'⟩
  have hqr : q * (r * (s' * dist p x)) = r * (s * dist p x) := by
    rw [show q * (r * (s' * dist p x)) = r * (q * s' * dist p x) by ring, hqs]
  rw [show AffineMap.lineMap (0 : ℝ) s' q = s by rw [AffineMap.lineMap_apply_ring', ← hqs]; ring,
    dist_comm (σ t) (γ s), dist_comm (σ t) p, dist_comm (σ t) (γ s'), hγ.dist_source_apply hs'I,
    hσ.dist_source_apply htI, sub_mul, one_mul, hqr, Real.sinh_sub] at hcbb
  have hsh_b := Real.sinh_pos_iff.2 (mul_pos hr (mul_pos ht.1 (dist_pos.2 hy.symm)))
  rw [comparisonCosK_of_neg hk, comparisonCosK_of_neg hk, hγ.dist_source_apply hsI,
    hγ.dist_source_apply hs'I, hσ.dist_source_apply htI,
    div_le_div_iff₀ (mul_pos (Real.sinh_pos_iff.2 (mul_pos hr (mul_pos hs.1 (dist_pos.2 hx.symm))))
      hsh_b) (mul_pos (Real.sinh_pos_iff.2 (mul_pos hr (mul_pos hs'.1 (dist_pos.2 hx.symm))))
      hsh_b)]
  nlinarith

theorem IsCBB.comparisonCosK_mono [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (h : IsCBB k X)
    {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t t' : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1) (hss' : s ≤ s') (htt' : t ≤ t') :
    comparisonCosK k p (γ s) (σ t) ≤ comparisonCosK k p (γ s') (σ t') := by
  rcases eq_or_lt_of_le hk with rfl | hk_neg
  · have := isCBB_zero_iff_isCBBZeroSpace.1 h
    simpa using comparisonCos_mono_of_isCBBZeroSpace hx hy hγ hσ hs hs' ht ht' hss' htt'
  · exact (comparisonCosK_mono_left_of_neg hk_neg h hx hy hγ hσ hs hs' ht hss').trans <| by
      rw [comparisonCosK_comm, comparisonCosK_comm k p (γ s')]
      exact comparisonCosK_mono_left_of_neg hk_neg h hy hx hσ hγ ht ht' hs' htt'

/-- **Hinge monotonicity in a $\mathrm{CBB}(k)$ geodesic space ($k \le 0$).** -/
theorem IsCBB.comparisonAngleK_anti [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (h : IsCBB k X)
    {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t t' : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1) (hss' : s ≤ s') (htt' : t ≤ t') :
    comparisonAngleK k p (γ s') (σ t') ≤ comparisonAngleK k p (γ s) (σ t) :=
  Real.arccos_le_arccos (h.comparisonCosK_mono hk hx hy hγ hσ hs hs' ht ht' hss' htt')

end GeodesicComparison

/-! ### Alexandrov Spaces and Finite-Dimensional Alexandrov Spaces -/

section AlexandrovSpaces

/-- An *Alexandrov space of curvature bounded below by $k \in \mathbb{R}$*: a complete, locally
compact length space with Alexandrov curvature bounded below by $k$. -/
def IsAlexandrovSpace (k : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  CompleteSpace X ∧ LocallyCompactSpace X ∧ TauCeti.IsLengthSpace X ∧ IsCBB k X

/-- An *$n$-dimensional Alexandrov space of curvature bounded below by $k$*: an Alexandrov space of
curvature $\ge k$ whose Hausdorff dimension `dimH (Set.univ : Set X)` equals $n$. -/
def IsAlexandrovSpaceOfDim (k : ℝ) (n : ℕ) (X : Type*) [MetricSpace X] : Prop :=
  IsAlexandrovSpace k X ∧ dimH (Set.univ : Set X) = (n : ℝ≥0∞)

variable {X : Type u} [MetricSpace X]

@[simp, grind =] lemma isAlexandrovSpace_iff {k : ℝ} : IsAlexandrovSpace k X ↔
    CompleteSpace X ∧ LocallyCompactSpace X ∧ TauCeti.IsLengthSpace X ∧ IsCBB k X := by rfl

theorem IsAlexandrovSpace.properSpace {k : ℝ} (h : IsAlexandrovSpace k X) : ProperSpace X :=
  have := h.1; have := h.2.1; have := h.2.2.1
  TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace

theorem IsAlexandrovSpace.isGeodesicSpace {k : ℝ} (h : IsAlexandrovSpace k X) :
    TauCeti.IsGeodesicSpace X :=
  have := h.properSpace; have := h.2.2.1; TauCeti.IsLengthSpace.isGeodesicSpace_of_properSpace

theorem IsAlexandrovSpace.mono {k₁ k₂ : ℝ} (h : IsAlexandrovSpace k₂ X) (h12 : k₁ ≤ k₂) :
    IsAlexandrovSpace k₁ X := have := h.isGeodesicSpace; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono h12⟩

private lemma lipschitzWith_of_dist_eq_mul {Y : Type*} [MetricSpace Y] {c : ℝ} (hc : 0 < c)
    (e : X ≃ Y) (he : ∀ u v : X, dist (e u) (e v) = c * dist u v) :
    LipschitzWith c.toNNReal e ∧ LipschitzWith c⁻¹.toNNReal e.symm :=
  ⟨LipschitzWith.of_dist_le_mul fun u v ↦ by rw [he, Real.coe_toNNReal c hc.le],
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      have h := he (e.symm u) (e.symm v); simp only [Equiv.apply_symm_apply] at h
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), h, ← mul_assoc, inv_mul_cancel₀ hc.ne',
        one_mul]⟩

/-- Rescaling an Alexandrov space by $c > 0$ scales its curvature bound as $k \mapsto k / c^2$. -/
theorem IsAlexandrovSpace.of_dist_eq_mul {Y : Type*} [MetricSpace Y] {k c : ℝ} (hc : 0 < c)
    (e : X ≃ Y) (he : ∀ u v : X, dist (e u) (e v) = c * dist u v)
    (h : IsAlexandrovSpace k X) : IsAlexandrovSpace (k / c ^ 2) Y := by
  have := h.1; have := h.2.1; have := h.2.2.1
  obtain ⟨he_lip, he_symm_lip⟩ := lipschitzWith_of_dist_eq_mul hc e he
  let ue : X ≃ᵤ Y := ⟨e, he_lip.uniformContinuous, he_symm_lip.uniformContinuous⟩
  have hcomp : CompleteSpace Y := ue.completeSpace_iff.1 ‹CompleteSpace X›
  refine ⟨hcomp, ue.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace, ?_,
    h.2.2.2.of_dist_eq_mul hc e he⟩
  rw [TauCeti.isLengthSpace_iff_exists_isApproxMidpoint]; intro y₁ y₂ ε hε
  obtain ⟨m, hm⟩ := (TauCeti.isLengthSpace_iff_exists_isApproxMidpoint.1 ‹_›)
    (e.symm y₁) (e.symm y₂) (ε / c) (div_pos hε hc)
  have hstep {u v : Y} (h1 : dist (e.symm u) (e.symm v) ≤
      dist (e.symm y₁) (e.symm y₂) / 2 + ε / c) : dist u v ≤ dist y₁ y₂ / 2 + ε := by
    rw [show dist u v = c * dist (e.symm u) (e.symm v) by simpa using he (e.symm u) (e.symm v),
      show dist y₁ y₂ = c * dist (e.symm y₁) (e.symm y₂) by simpa using he (e.symm y₁) (e.symm y₂)]
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rw [mul_add, mul_div_cancel₀ _ hc.ne'] at this; linarith
  exact ⟨e m, isApproxMidpoint_iff.2 ⟨hstep (by simpa using hm.dist_left_le),
    hstep (by simpa using hm.dist_right_le)⟩⟩

@[simp, grind =] lemma isAlexandrovSpaceOfDim_iff {k : ℝ} {n : ℕ} :
    IsAlexandrovSpaceOfDim k n X ↔ IsAlexandrovSpace k X ∧ dimH (Set.univ : Set X) = (n : ℝ≥0∞) :=
  by rfl

theorem IsAlexandrovSpaceOfDim.mono {k₁ k₂ : ℝ} {n : ℕ}
    (h : IsAlexandrovSpaceOfDim k₂ n X) (h12 : k₁ ≤ k₂) : IsAlexandrovSpaceOfDim k₁ n X :=
  ⟨h.1.mono h12, h.2⟩

theorem IsAlexandrovSpaceOfDim.of_dist_eq_mul {Y : Type*} [MetricSpace Y] {k c : ℝ} {n : ℕ}
    (hc : 0 < c) (e : X ≃ Y) (he : ∀ u v : X, dist (e u) (e v) = c * dist u v)
    (h : IsAlexandrovSpaceOfDim k n X) : IsAlexandrovSpaceOfDim (k / c ^ 2) n Y := by
  obtain ⟨he_lip, he_symm_lip⟩ := lipschitzWith_of_dist_eq_mul hc e he
  exact ⟨h.1.of_dist_eq_mul hc e he, (le_antisymm
    (by simpa [e.range_eq_univ] using he_lip.dimH_image_le Set.univ)
    (by simpa [e.symm.range_eq_univ] using he_symm_lip.dimH_image_le Set.univ)).trans h.2⟩

theorem IsAlexandrovSpaceOfDim.exists_rescale {k c : ℝ} {n : ℕ} (hc : 0 < c)
    (h : IsAlexandrovSpaceOfDim k n X) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (e : X ≃ Y),
      (∀ u v : X, dist (e u) (e v) = c * dist u v) ∧ IsAlexandrovSpaceOfDim (k / c ^ 2) n Y :=
  let e : X ≃ RescaledCarrier X :=
    ⟨RescaledCarrier.mk, RescaledCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  ⟨RescaledCarrier X, rescaledMetric hc, e, fun _ _ ↦ rfl,
    @IsAlexandrovSpaceOfDim.of_dist_eq_mul X _ (RescaledCarrier X) (rescaledMetric hc) k c n hc e
      (fun _ _ ↦ rfl) h⟩

/-- Curvature normalization for $k < 0$: rescaling by $\sqrt{-k}$ yields curvature $\ge -1$. -/
theorem IsAlexandrovSpaceOfDim.exists_rescale_neg_one {k : ℝ} {n : ℕ} (hk : k < 0)
    (h : IsAlexandrovSpaceOfDim k n X) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (e : X ≃ Y),
      (∀ u v : X, dist (e u) (e v) = Real.sqrt (-k) * dist u v) ∧
        IsAlexandrovSpaceOfDim (-1) n Y := by
  obtain ⟨Y, inst, e, he, hY⟩ := h.exists_rescale (Real.sqrt_pos.2 (neg_pos.2 hk))
  rw [show k / Real.sqrt (-k) ^ 2 = -1 by rw [Real.sq_sqrt (neg_pos.2 hk).le]; field_simp [hk.ne]]
    at hY
  exact ⟨Y, inst, e, he, hY⟩

end AlexandrovSpaces

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

theorem isCBB_euclideanSpace_of_nonpos {k : ℝ} (hk : k ≤ 0) (n : ℕ) :
    IsCBB k (EuclideanSpace ℝ (Fin n)) :=
  (isCBB_zero_iff_isCBBZeroSpace.2 inferInstance).mono_of_nonpos hk le_rfl

theorem isAlexandrovSpaceOfDim_euclideanSpace_of_nonpos {k : ℝ} (hk : k ≤ 0) (n : ℕ) :
    IsAlexandrovSpaceOfDim k n (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, isCBB_euclideanSpace_of_nonpos hk n⟩, by
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]⟩

theorem isAlexandrovSpaceOfDim_real_of_nonpos {k : ℝ} (hk : k ≤ 0) :
    IsAlexandrovSpaceOfDim k 1 ℝ :=
  ⟨⟨inferInstance, inferInstance, inferInstance,
    (isCBB_zero_iff_isCBBZeroSpace.2 inferInstance).mono_of_nonpos hk le_rfl⟩, by
    simpa using Real.dimH_univ⟩

/-- Negative witness: $\mathbb{R} \times \mathbb{R}$ with its supremum metric fails `Metric.IsCBB k`
for every $k \in \mathbb{R}$. -/
theorem not_isCBB_real_prod (k : ℝ) : ¬ IsCBB k (ℝ × ℝ) := by
  intro h; rcases le_or_gt k 0 with hk | hk
  · have hpi (u v : ℝ × ℝ) (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0))
        (hd : dist u v = dist u (0, 0) + dist (0, 0) v) : comparisonAngleK k (0, 0) u v = Real.pi :=
      (comparisonAngleK_eq_pi_iff_of_nonpos hk hu hv).2 hd
    have hsum := (isCBB_iff_of_nonpos hk).1 h (0, 0) (1, 1) (1, -1) (-1, 0)
      (by simp) (by simp) (by simp)
    rw [hpi (1, 1) (1, -1) (by simp) (by simp) (by norm_num [Prod.dist_eq, Real.dist_eq]),
      hpi (1, -1) (-1, 0) (by simp) (by simp) (by norm_num [Prod.dist_eq, Real.dist_eq]),
      hpi (-1, 0) (1, 1) (by simp) (by simp) (by norm_num [Prod.dist_eq, Real.dist_eq])] at hsum
    linarith [Real.pi_pos]
  · set R := Real.pi / Real.sqrt k + 1; have hR : 0 < R := by positivity
    have : dist ((0 : ℝ), (0 : ℝ)) (R, 0) = R := by
      simp [Prod.dist_eq, Real.dist_eq, abs_of_pos hR, hR.le]
    linarith [h.dist_le_pi_div_sqrt hk (0, 0) (R, 0)]

/-- Sharpness witness: positive-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` ($n > 0$)
is not $\mathrm{CBB}(k)$ for any $k > 0$. -/
theorem not_isCBB_euclideanSpace_of_pos {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    ¬ IsCBB k (EuclideanSpace ℝ (Fin n)) := by
  intro h; set R := Real.pi / Real.sqrt k + 1; have hR : 0 < R := by positivity
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have : dist (0 : EuclideanSpace ℝ (Fin n)) (R • e₀) = R := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hR.le]; simp [e₀]
  linarith [h.dist_le_pi_div_sqrt hk 0 (R • e₀)]

end Witnesses

end Metric

end
