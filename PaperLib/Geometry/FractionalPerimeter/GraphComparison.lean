module

public import PaperLib.Geometry.FractionalPerimeter.GraphBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# A Priori `L^∞` Bounds and Comparison for Nonlocal Minimal Graphs

This module derives a priori uniform upper and lower `L^∞` bounds on `(a, b)` for two-dimensional
locally `s`-minimal continuous graphs via De Giorgi level-set truncation, together with the
subgraph comparison principle `u₁ ≤ u₂` under dominated exterior data `w₁ ≤ w₂`.

## Main declarations

* `MeasureTheory.bddAbove_image_Ioo_of_isFractionalLocallyAlmostMinimal`: uniform upper bound on
  `u '' Ioo a b` via two-step De Giorgi level-set truncation.
* `MeasureTheory.bddBelow_image_Ioo_of_isFractionalLocallyAlmostMinimal`: uniform lower bound on
  `u '' Ioo a b` by vertical reflection symmetry.
* `MeasureTheory.le_of_isFractionalLocallyAlmostMinimal_subgraph`: global comparison principle
  for locally `0`-almost minimal continuous graphs on `(a, b) × ℝ`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Auxiliary subgraph and slice estimates on `(0, 1)` -/

section DeGiorgiHelpers

private lemma measurable_ofLp_fst' :
    Measurable (fun x : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp x).1) :=
  measurable_fst.comp (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurable

private lemma measurable_ofLp_snd' :
    Measurable (fun x : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp x).2) :=
  measurable_snd.comp (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurable

private lemma measurableSet_subgraph' {u : ℝ → ℝ} (hu : Measurable u) :
    MeasurableSet {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1} :=
  measurableSet_lt measurable_ofLp_snd' (hu.comp measurable_ofLp_fst')

private lemma measurable_piecewise_Ioo' {a b : ℝ} {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Ioo a b)) (hw : Continuous w) (hagree : ∀ x ∉ Ioo a b, u x = w x) :
    Measurable u := by
  have hpiece : u = (Ioo a b).piecewise u w := by
    funext x
    by_cases hx : x ∈ Ioo a b <;> simp [Set.piecewise, hx, hagree]
  rw [hpiece]
  exact hu.measurable_piecewise hw.continuousOn measurableSet_Ioo

private lemma isBounded_withLp_rect {a b c d : ℝ} :
    Bornology.IsBounded ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo a b ×ˢ Ioo c d)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (ℝ × ℝ))]
  refine ⟨max |a| |b| + max |c| |d| + 1, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  have hx1 : |(WithLp.ofLp x).1| ≤ max |a| |b| := by
    rcases hx.1 with ⟨h1, h2⟩
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hx2 : |(WithLp.ofLp x).2| ≤ max |c| |d| := by
    rcases hx.2 with ⟨h1, h2⟩
    exact abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |d|],
      by linarith [le_abs_self d, le_max_right |c| |d|]⟩
  have hsq : ‖x‖ ^ 2 ≤ (max |a| |b| + max |c| |d| + 1) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (WithLp.ofLp x).1, abs_nonneg (WithLp.ofLp x).2]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma isOpen_withLp_rect {a b c d : ℝ} :
    IsOpen ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo a b ×ˢ Ioo c d)) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous

private lemma inv_ofReal_rpow_eq_ofReal_neg' {r e : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal r)⁻¹ ^ e = ENNReal.ofReal (r ^ (-e)) := by
  rw [← ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr),
    Real.inv_rpow hr.le, Real.rpow_neg hr.le]

private lemma finrank_withLp2' : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

private def levelSet (u : ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | y < u x}

private def levelArea (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  (volume (levelSet u y)).toReal

private lemma isOpen_levelSet {u : ℝ → ℝ} (hu : ContinuousOn u (Ioo 0 1)) (y : ℝ) :
    IsOpen (levelSet u y) :=
  hu.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi

private lemma measurableSet_levelSet {u : ℝ → ℝ} (hu : ContinuousOn u (Ioo 0 1)) (y : ℝ) :
    MeasurableSet (levelSet u y) :=
  (isOpen_levelSet hu y).measurableSet

private lemma levelSet_antitone {u : ℝ → ℝ} {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    levelSet u y₂ ⊆ levelSet u y₁ := fun _ ⟨hx, hxu⟩ ↦ ⟨hx, hy.trans_lt hxu⟩

private lemma volume_levelSet_le_one (u : ℝ → ℝ) (y : ℝ) :
    volume (levelSet u y) ≤ 1 := by
  refine (measure_mono (show levelSet u y ⊆ Ioo (0 : ℝ) 1 from fun _ hx ↦ hx.1)).trans_eq ?_
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private lemma levelArea_nonneg (u : ℝ → ℝ) (y : ℝ) : 0 ≤ levelArea u y :=
  ENNReal.toReal_nonneg

private lemma levelArea_le_one (u : ℝ → ℝ) (y : ℝ) : levelArea u y ≤ 1 := by
  rw [levelArea, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (volume_levelSet_le_one u y)

private lemma ofReal_levelArea (u : ℝ → ℝ) (y : ℝ) :
    ENNReal.ofReal (levelArea u y) = volume (levelSet u y) :=
  ENNReal.ofReal_toReal ((volume_levelSet_le_one u y).trans_lt ENNReal.one_lt_top).ne

private lemma levelArea_antitone {u : ℝ → ℝ} {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    levelArea u y₂ ≤ levelArea u y₁ :=
  ENNReal.toReal_mono ((volume_levelSet_le_one u y₁).trans_lt ENNReal.one_lt_top).ne
    (measure_mono (levelSet_antitone hy))

private lemma measurable_volume_levelSet {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable fun y : ℝ ↦ volume (levelSet u y) := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 < u p.1}
  have hBm : MeasurableSet B :=
    (measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_lt measurable_snd
      (hu.comp measurable_fst))
  have heq : (fun y ↦ volume (levelSet u y)) = fun y ↦ volume ((fun x ↦ (x, y)) ⁻¹' B) := by
    ext y; simp [levelSet, B]
  rw [heq]
  exact measurable_measure_prodMk_right hBm

private lemma measurable_levelArea {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (levelArea u) :=
  (measurable_volume_levelSet hu).ennreal_toReal

private def truncSlab (u : ℝ → ℝ) (M H : ℝ) : Set (WithLp 2 (ℝ × ℝ)) :=
  WithLp.ofLp ⁻¹' {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ M < p.2 ∧ p.2 < u p.1 ∧ p.2 < M + H}

private lemma measurableSet_truncSlab {u : ℝ → ℝ} (hu : Measurable u) (M H : ℝ) :
    MeasurableSet (truncSlab u M H) := by
  refine MeasurableSet.preimage ?_ (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurable
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_Ioi.preimage measurable_snd).inter
      ((measurableSet_lt measurable_snd (hu.comp measurable_fst)).inter
        (measurableSet_Iio.preimage measurable_snd)))

private lemma volume_truncSlab_eq {u : ℝ → ℝ} (hu : Measurable u) (M H : ℝ) :
    volume (truncSlab u M H) = ∫⁻ y in Ioo M (M + H), ENNReal.ofReal (levelArea u y) := by
  let Φ : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
  have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ M < p.2 ∧ p.2 < u p.1 ∧ p.2 < M + H}
  have hBm : MeasurableSet B :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage measurable_snd).inter
        ((measurableSet_lt measurable_snd (hu.comp measurable_fst)).inter
          (measurableSet_Iio.preimage measurable_snd)))
  have hpre : truncSlab u M H = Φ ⁻¹' B := rfl
  rw [hpre, hΦ.measure_preimage hBm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hBm, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Ioo M (M + H)
  · rw [indicator_of_mem hy, ofReal_levelArea]
    congr 1; ext x
    simp only [mem_preimage, mem_ofPred_eq, B, levelSet, mem_Ioo]
    exact ⟨fun ⟨hx, _, hxu, _⟩ ↦ ⟨hx, hxu⟩, fun ⟨hx, hxu⟩ ↦ ⟨hx, hy.1, hxu, hy.2⟩⟩
  · rw [indicator_of_notMem hy]
    have hsec : (fun x ↦ (x, y)) ⁻¹' B = ∅ := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, B, mem_empty_iff_false, iff_false]
      rintro ⟨_, h1, _, h2⟩; exact hy ⟨h1, h2⟩
    rw [hsec, measure_empty]

private lemma volume_truncSlab_le {u : ℝ → ℝ} (hu : Measurable u) (M : ℝ) {H : ℝ} (_hH : 0 ≤ H) :
    volume (truncSlab u M H) ≤ ENNReal.ofReal H := by
  rw [volume_truncSlab_eq hu M H]
  calc
    ∫⁻ y in Ioo M (M + H), ENNReal.ofReal (levelArea u y)
        ≤ ∫⁻ _ in Ioo M (M + H), (1 : ℝ≥0∞) := by
          refine setLIntegral_mono' measurableSet_Ioo fun y _ ↦ ?_
          rw [ofReal_levelArea]
          exact volume_levelSet_le_one u y
    _ = ENNReal.ofReal H := by
          rw [setLIntegral_const, Real.volume_Ioo, show M + H - M = H by ring, one_mul]

private lemma volume_truncSlab_ge_mul {u : ℝ → ℝ} (hu : Measurable u) (M : ℝ) {H : ℝ} (hH : 0 < H) :
    ENNReal.ofReal (H * levelArea u (M + H)) ≤ volume (truncSlab u M H) := by
  rw [volume_truncSlab_eq hu M H, ENNReal.ofReal_mul hH.le]
  calc
    ENNReal.ofReal H * ENNReal.ofReal (levelArea u (M + H))
        = ∫⁻ _ in Ioo M (M + H), ENNReal.ofReal (levelArea u (M + H)) := by
          rw [setLIntegral_const, Real.volume_Ioo, show M + H - M = H by ring, mul_comm]
    _ ≤ ∫⁻ y in Ioo M (M + H), ENNReal.ofReal (levelArea u y) :=
          setLIntegral_mono' measurableSet_Ioo fun y hy ↦
            ENNReal.ofReal_le_ofReal (levelArea_antitone hy.2.le)

private lemma volume_truncSlab_le_lintegral_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : ℝ → ℝ} (hu : Measurable u) (M H : ℝ) :
    volume (truncSlab u M H) ≤
      ∫⁻ y in Ioo M (M + H), ENNReal.ofReal ((levelArea u y) ^ (1 - s)) := by
  rw [volume_truncSlab_eq hu M H]
  refine setLIntegral_mono' measurableSet_Ioo fun y _ ↦ ENNReal.ofReal_le_ofReal ?_
  have h0 := levelArea_nonneg u y
  have h1 := levelArea_le_one u y
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · rw [← hzero, Real.zero_rpow (by linarith)]
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 (by linarith : 1 - s ≤ 1)

private lemma nonlocalInteraction_truncSlab_above_le {s R M H : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hR : 2 ≤ R) {u w : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ioo 0 1)) (hw_cont : Continuous w)
    (hagree : ∀ x ∉ Ioo 0 1, u x = w x)
    (hmin : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1})
    {M₀ : ℝ} (hw_bd : ∀ x ∈ Icc (-R) R, w x ≤ M₀) (hM : M₀ + 1 ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : volume (levelSet u (M + H)) ≤ ENNReal.ofReal δ) :
    nonlocalInteraction s (truncSlab u M H)
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ ≤
      ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) * volume (truncSlab u M H) +
        ENNReal.ofReal ((2 * R) / (s * (1 + s)) +
          (2 + 2 / (1 + s)) / (s * (1 - s)) + (2 * R) / (1 + s)) * volume (levelSet u M) +
        ENNReal.ofReal (((2 + 2 / (1 + s)) / (s * (1 - s)) + 1 / (s * (1 + s))) *
          δ ^ (1 - s)) := by
  have hu_meas : Measurable u := measurable_piecewise_Ioo' hu_cont hw_cont hagree
  let E : Set (WithLp 2 (ℝ × ℝ)) :=
    {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}
  let K : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ Ioo (M - 1) (M + H + 1))
  have hK_sub : K ⊆ WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ) := fun _ hx ↦ ⟨hx.1, mem_univ _⟩
  have hminK := hmin.2.2 K isOpen_withLp_rect isBounded_withLp_rect hK_sub
  rw [isFractionalAlmostMinimalOn_iff_supersol_and_subsol s 0
    isOpen_withLp_rect.measurableSet.nullMeasurableSet] at hminK
  have hA_sub : truncSlab u M H ⊆ E ∩ K := fun x hx ↦
    ⟨hx.2.2.1, hx.1, by linarith [hx.2.1], by linarith [hx.2.2.2]⟩
  have hsub := hminK.2.2.2.2 (truncSlab u M H)
    (measurableSet_truncSlab hu_meas M H).nullMeasurableSet hA_sub
  rw [ENNReal.ofReal_zero, zero_mul, add_zero] at hsub
  let F₁ : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' ((Icc (-R) R)ᶜ ×ˢ univ)
  let F₂ : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (Icc (-R) R ×ˢ Iic M)
  let F₃ : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (levelSet u (M + H) ×ˢ Ici (M + H))
  have hcover : E \ truncSlab u M H ⊆ F₁ ∪ F₂ ∪ F₃ := by
    rintro p ⟨hpE, hpA⟩
    have hy : (WithLp.ofLp p).2 < u (WithLp.ofLp p).1 := hpE
    by_cases hxR : (WithLp.ofLp p).1 ∈ Icc (-R) R
    · by_cases hxIoo : (WithLp.ofLp p).1 ∈ Ioo (0 : ℝ) 1
      · by_cases hyM : (WithLp.ofLp p).2 ≤ M
        · exact Or.inl (Or.inr ⟨hxR, hyM⟩)
        · have hyH : M + H ≤ (WithLp.ofLp p).2 := by
            by_contra hlt
            exact hpA ⟨hxIoo, not_le.mp hyM, hy, not_le.mp hlt⟩
          exact Or.inr ⟨⟨hxIoo, hyH.trans_lt hy⟩, hyH⟩
      · have hwx : u (WithLp.ofLp p).1 = w (WithLp.ofLp p).1 := hagree _ hxIoo
        have hyM : (WithLp.ofLp p).2 ≤ M := by linarith [hw_bd _ hxR]
        exact Or.inl (Or.inr ⟨hxR, hyM⟩)
    · exact Or.inl (Or.inl ⟨hxR, mem_univ _⟩)
  have h1 : nonlocalInteraction s (truncSlab u M H) F₁ ≤
      ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) *
        volume (truncSlab u M H) :=
    nonlocalInteraction_box_far_le hs0 hR (measurableSet_truncSlab hu_meas M H)
      (fun _ hx ↦ ⟨hx.1, mem_univ _⟩)
  have h2 : nonlocalInteraction s (truncSlab u M H) F₂ ≤
      ENNReal.ofReal ((2 * R) / (s * (1 + s)) +
        (2 + 2 / (1 + s)) / (s * (1 - s)) + (2 * R) / (1 + s)) *
        volume (levelSet u M) := by
    have hA2 : truncSlab u M H ⊆ WithLp.ofLp ⁻¹' (levelSet u M ×ˢ Ioi M) := fun p hp ↦
      ⟨⟨hp.1, hp.2.1.trans hp.2.2.1⟩, hp.2.1⟩
    have hst := nonlocalInteraction_strip_slab_le (M := M) hs0 hs1 (by linarith : -R ≤ R)
      (measurableSet_levelSet hu_cont M)
    have hrhs : R - -R = 2 * R := by ring
    rw [hrhs] at hst
    exact (nonlocalInteraction_mono hA2 Subset.rfl).trans hst
  have h3 : nonlocalInteraction s (truncSlab u M H) F₃ ≤
      ENNReal.ofReal (((2 + 2 / (1 + s)) / (s * (1 - s)) + 1 / (s * (1 + s))) *
        δ ^ (1 - s)) := by
    have hA3 : truncSlab u M H ⊆ WithLp.ofLp ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Iio (M + H)) := fun _ hp ↦
      ⟨hp.1, hp.2.2.2⟩
    exact (nonlocalInteraction_mono hA3 Subset.rfl).trans
      (nonlocalInteraction_top_slice_le hs0 hs1 hδ0 (measurableSet_levelSet hu_cont (M + H)) hδ_le)
  have htot : nonlocalInteraction s (truncSlab u M H) (E \ truncSlab u M H) ≤
      nonlocalInteraction s (truncSlab u M H) F₁ + nonlocalInteraction s (truncSlab u M H) F₂ +
        nonlocalInteraction s (truncSlab u M H) F₃ :=
    (nonlocalInteraction_mono Subset.rfl hcover).trans
      ((nonlocalInteraction_union_right _ _ _ _).trans
        (add_le_add_left (nonlocalInteraction_union_right _ _ _ _) _))
  exact hsub.trans (htot.trans (add_le_add (add_le_add h1 h2) h3))

private lemma nonlocalInteraction_truncSlab_below_ge_step1 {s M₀ M H : ℝ} (hs0 : 0 < s)
    {u w : ℝ → ℝ} (hu_meas : Measurable u) (hagree : ∀ x ∉ Ioo 0 1, u x = w x)
    (hw_bd : ∀ x ∈ Icc (-1 : ℝ) 0, w x ≤ M₀) (hM : M₀ + 1 ≤ M) :
    ENNReal.ofReal (5 ^ (-(2 + s) / 2)) * volume (truncSlab u M H) ≤
      nonlocalInteraction s (truncSlab u M H)
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ := by
  let E : Set (WithLp 2 (ℝ × ℝ)) :=
    {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}
  rw [nonlocalInteraction_comm, nonlocalInteraction_def]
  simp_rw [finrank_withLp2', Nat.cast_ofNat]
  have hpt : ∀ p ∈ truncSlab u M H,
      ENNReal.ofReal (5 ^ (-(2 + s) / 2)) ≤
        ∫⁻ q in Eᶜ, (ENNReal.ofReal ‖q - p‖)⁻¹ ^ (2 + s) := by
    intro p hp
    let px : ℝ := (WithLp.ofLp p).1
    let py : ℝ := (WithLp.ofLp p).2
    let Q : Set (WithLp 2 (ℝ × ℝ)) :=
      WithLp.ofLp ⁻¹' (Ioo (-1 : ℝ) 0 ×ˢ Ioo (py - 1) py)
    have hQ_sub : Q ⊆ Eᶜ := by
      intro q hq hqE
      have hqx_out : (WithLp.ofLp q).1 ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt.mpr hq.1.2.le h.1
      have hux : u (WithLp.ofLp q).1 ≤ M₀ := by
        rw [hagree _ hqx_out]
        exact hw_bd _ ⟨hq.1.1.le, hq.1.2.le⟩
      have hpy : M < py := hp.2.1
      have hqy : M₀ < (WithLp.ofLp q).2 := by linarith [hq.2.1]
      exact not_lt.mpr (hux.trans hqy.le) hqE
    have hvolQ : volume Q = 1 := by
      let Φ : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
      have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
      have hm : MeasurableSet (Ioo (-1 : ℝ) 0 ×ˢ Ioo (py - 1) py) :=
        measurableSet_Ioo.prod measurableSet_Ioo
      change volume (Φ ⁻¹' (Ioo (-1 : ℝ) 0 ×ˢ Ioo (py - 1) py)) = 1
      rw [hΦ.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioo, show (0 : ℝ) - -1 = 1 by ring,
        show py - (py - 1) = 1 by ring, ENNReal.ofReal_one, one_mul]
    have hkern : ∀ q ∈ Q,
        ENNReal.ofReal (5 ^ (-(2 + s) / 2)) ≤ (ENNReal.ofReal ‖q - p‖)⁻¹ ^ (2 + s) := by
      intro q hq
      have hdx : |(WithLp.ofLp q).1 - px| ≤ 2 := abs_le.mpr
        ⟨by linarith [hq.1.1, hp.1.2], by linarith [hq.1.2, hp.1.1]⟩
      have hdy : |(WithLp.ofLp q).2 - py| ≤ 1 := abs_le.mpr
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      have hnorm : ‖q - p‖ ≤ √5 := by
        have hsq : ‖q - p‖ ^ 2 ≤ (√5) ^ 2 := by
          have hsub : q - p = WithLp.toLp 2
              ((WithLp.ofLp q).1 - px, (WithLp.ofLp q).2 - py) := by
            apply WithLp.ofLp_injective; ext <;> rfl
          rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
          change ‖(WithLp.ofLp q).1 - px‖ ^ 2 + ‖(WithLp.ofLp q).2 - py‖ ^ 2 ≤ _
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
          have h1 : ((WithLp.ofLp q).1 - px) ^ 2 ≤ 4 := by
            calc
              ((WithLp.ofLp q).1 - px) ^ 2 = |(WithLp.ofLp q).1 - px| ^ 2 := (sq_abs _).symm
              _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdx 2
              _ = 4 := by norm_num
          have h2 : ((WithLp.ofLp q).2 - py) ^ 2 ≤ 1 := by
            calc
              ((WithLp.ofLp q).2 - py) ^ 2 = |(WithLp.ofLp q).2 - py| ^ 2 := (sq_abs _).symm
              _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdy 2
              _ = 1 := by norm_num
          linarith
        exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 5)
      have hnorm_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr fun h ↦ by
        have h1 : (WithLp.ofLp q).1 = px := by
          rw [← sub_eq_zero]
          exact congrArg (·.1) (congrArg WithLp.ofLp h)
        linarith [hq.1.2, hp.1.1]
      rw [inv_ofReal_rpow_eq_ofReal_neg' hnorm_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        (5 : ℝ) ^ (-(2 + s) / 2) = (√5) ^ (-(2 + s)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ ‖q - p‖ ^ (-(2 + s)) :=
            Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm (by linarith)
    calc
      ENNReal.ofReal (5 ^ (-(2 + s) / 2))
          = ∫⁻ _ in Q, ENNReal.ofReal (5 ^ (-(2 + s) / 2)) := by
            rw [setLIntegral_const, hvolQ, mul_one]
      _ ≤ ∫⁻ q in Q, (ENNReal.ofReal ‖q - p‖)⁻¹ ^ (2 + s) :=
            setLIntegral_mono' isOpen_withLp_rect.measurableSet fun q hq ↦ hkern q hq
      _ ≤ ∫⁻ q in Eᶜ, (ENNReal.ofReal ‖q - p‖)⁻¹ ^ (2 + s) :=
            lintegral_mono_set hQ_sub
  calc
    ENNReal.ofReal (5 ^ (-(2 + s) / 2)) * volume (truncSlab u M H)
        = ∫⁻ _ in truncSlab u M H, ENNReal.ofReal (5 ^ (-(2 + s) / 2)) := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ p in truncSlab u M H, ∫⁻ q in Eᶜ, (ENNReal.ofReal ‖q - p‖)⁻¹ ^ (2 + s) :=
          setLIntegral_mono' (measurableSet_truncSlab hu_meas M H) hpt

private lemma nonlocalInteraction_truncSlab_below_ge_iso {s M H : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_cont : ContinuousOn u (Ioo 0 1))
    (hM_le : levelArea u M ≤ 1 / 4) :
    ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2)) *
        ∫⁻ y in Ioo M (M + H), ENNReal.ofReal ((levelArea u y) ^ (1 - s)) ≤
      nonlocalInteraction s (truncSlab u M H)
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ := by
  let B : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ M < p.2 ∧ p.2 < u p.1 ∧ p.2 < M + H}
  let E' : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < u q.1}
  have hBm : MeasurableSet B :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage measurable_snd).inter
        ((measurableSet_lt measurable_snd (hu_meas.comp measurable_fst)).inter
          (measurableSet_Iio.preimage measurable_snd)))
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ∫⁻ q in E'ᶜ, (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s)
  have hkern : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ENNReal.ofReal √((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2))⁻¹ ^ (2 + s) :=
    ((Real.continuous_sqrt.measurable.comp
      (((measurable_fst.fst.sub measurable_snd.fst).pow_const 2).add
        ((measurable_fst.snd.sub measurable_snd.snd).pow_const 2))).ennreal_ofReal.inv).pow_const
      (2 + s)
  have hF_meas : Measurable F := hkern.lintegral_prod_right'
  have heq_nl :
      nonlocalInteraction s (truncSlab u M H)
          {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ =
        ∫⁻ p in B, F p := by
    have hEc :
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ =
          (WithLp.ofLp (p := 2)) ⁻¹' E'ᶜ := rfl
    have hB : truncSlab u M H = (WithLp.ofLp (p := 2)) ⁻¹' B := rfl
    rw [nonlocalInteraction_comm, hEc, hB, nonlocalInteraction_withLp_eq]
    refine lintegral_congr fun p ↦ lintegral_congr fun q ↦ ?_
    ring_nf
  have heq_slice :
      ∫⁻ p in B, F p = ∫⁻ y in Ioo M (M + H), ∫⁻ x in levelSet u y, F (x, y) := by
    rw [← lintegral_indicator hBm, Measure.volume_eq_prod,
      lintegral_prod_symm _ (hF_meas.indicator hBm).aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Ioo M (M + H)
    · rw [indicator_of_mem hy, ← lintegral_indicator (measurableSet_levelSet hu_cont y)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ levelSet u y
      · have hxy : (x, y) ∈ B := ⟨hx.1, hy.1, hx.2, hy.2⟩
        rw [indicator_of_mem hx, indicator_of_mem hxy]
      · have hnot : (x, y) ∉ B := fun h ↦ hx ⟨h.1, h.2.2.1⟩
        rw [indicator_of_notMem hx, indicator_of_notMem hnot]
    · rw [indicator_of_notMem hy]
      have h0 : ∀ x : ℝ, B.indicator F (x, y) = 0 := fun x ↦
        indicator_of_notMem (fun h ↦ by dsimp only [B] at h; exact hy ⟨h.2.1, h.2.2.2⟩) _
      simp [h0]
  rw [heq_nl, heq_slice]
  have hy_pt : ∀ y ∈ Ioo M (M + H),
      ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2)) * ENNReal.ofReal ((levelArea u y) ^ (1 - s)) ≤
        ∫⁻ x in levelSet u y, F (x, y) := by
    intro y hy
    rcases eq_or_lt_of_le (levelArea_nonneg u y) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · let μ : ℝ := levelArea u y
      have hμ_le : μ ≤ 1 / 4 := (levelArea_antitone hy.1.le).trans hM_le
      have hx_pt : ∀ x ∈ levelSet u y,
          ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2) * μ ^ (-s)) ≤ F (x, y) := by
        intro x hx
        let Ty : Set ℝ := Ioo (0 : ℝ) 1 \ levelSet u y
        let Ix : Set ℝ := Ty ∩ Ioo (x - 2 * μ) (x + 2 * μ)
        have hIxm : MeasurableSet Ix :=
          (measurableSet_Ioo.diff (measurableSet_levelSet hu_cont y)).inter measurableSet_Ioo
        have hvol_Ix : ENNReal.ofReal μ ≤ volume Ix := by
          let J : Set ℝ := Ioo (0 : ℝ) 1 ∩ Ioo (x - 2 * μ) (x + 2 * μ)
          have hJ_ge : ENNReal.ofReal (2 * μ) ≤ volume J := by
            rcases le_or_gt x (1 / 2) with hx_lo | hx_hi
            · have hsub : Ioo x (x + 2 * μ) ⊆ J := fun t ht ↦
                ⟨⟨hx.1.1.trans ht.1, ht.2.trans_le (by linarith)⟩,
                  ⟨by linarith [ht.1], ht.2⟩⟩
              refine (le_of_eq ?_).trans (measure_mono hsub)
              rw [Real.volume_Ioo, show x + 2 * μ - x = 2 * μ by ring]
            · have hsub : Ioo (x - 2 * μ) x ⊆ J := fun t ht ↦
                ⟨⟨(by linarith : (0 : ℝ) < x - 2 * μ).trans ht.1, ht.2.trans hx.1.2⟩,
                  ⟨ht.1, by linarith [ht.2]⟩⟩
              refine (le_of_eq ?_).trans (measure_mono hsub)
              rw [Real.volume_Ioo, show x - (x - 2 * μ) = 2 * μ by ring]
          have hJ_cov : J ⊆ levelSet u y ∪ Ix := fun t ⟨ht1, ht2⟩ ↦ by
            by_cases htm : t ∈ levelSet u y
            · exact Or.inl htm
            · exact Or.inr ⟨⟨ht1, htm⟩, ht2⟩
          have hadd : ENNReal.ofReal μ + ENNReal.ofReal μ ≤ ENNReal.ofReal μ + volume Ix := by
            calc
              ENNReal.ofReal μ + ENNReal.ofReal μ
                  = ENNReal.ofReal (2 * μ) := by
                    rw [← ENNReal.ofReal_add hpos.le hpos.le, two_mul]
              _ ≤ volume J := hJ_ge
              _ ≤ volume (levelSet u y) + volume Ix :=
                    (measure_mono hJ_cov).trans (measure_union_le _ _)
              _ = ENNReal.ofReal μ + volume Ix := by rw [← ofReal_levelArea]
          exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hadd
        let Bxy : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Ix ∧ y < q.2 ∧ q.2 < y + |x - q.1|}
        have hBxym : MeasurableSet Bxy :=
          (hIxm.preimage measurable_fst).inter ((measurableSet_Ioi.preimage measurable_snd).inter
            (measurableSet_lt measurable_snd
              (measurable_const.add (continuous_abs.measurable.comp
                (measurable_const.sub measurable_fst)))))
        have hBxy_sub : Bxy ⊆ E'ᶜ := by
          intro q hq hqE
          have hnot : q.1 ∉ levelSet u y := hq.1.1.2
          have hu_le : u q.1 ≤ y := not_lt.mp fun hlt ↦ hnot ⟨hq.1.1.1, hlt⟩
          exact not_lt.mpr (hu_le.trans hq.2.1.le) hqE
        let g : ℝ × ℝ → ℝ≥0∞ := fun q ↦
          (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s)
        have hg_meas : Measurable g :=
          ((Real.continuous_sqrt.measurable.comp
            (((measurable_const.sub measurable_fst).pow_const 2).add
              ((measurable_const.sub measurable_snd).pow_const 2))).ennreal_ofReal.inv).pow_const
            (2 + s)
        have hF_ge : ∫⁻ x' in Ix, ∫⁻ y' in Ioo y (y + |x - x'|), g (x', y') ≤ F (x, y) := by
          refine le_trans (le_of_eq ?_) (lintegral_mono_set hBxy_sub)
          rw [← lintegral_indicator hBxym, Measure.volume_eq_prod,
            lintegral_prod _ (hg_meas.indicator hBxym).aemeasurable, ← lintegral_indicator hIxm]
          refine lintegral_congr fun x' ↦ ?_
          by_cases hx' : x' ∈ Ix
          · rw [indicator_of_mem hx', ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun y' ↦ ?_
            by_cases hy' : y' ∈ Ioo y (y + |x - x'|)
            · have hxy' : (x', y') ∈ Bxy := ⟨hx', hy'.1, hy'.2⟩
              rw [indicator_of_mem hy', indicator_of_mem hxy']
            · have hnot : (x', y') ∉ Bxy := fun h ↦ hy' ⟨h.2.1, h.2.2⟩
              rw [indicator_of_notMem hy', indicator_of_notMem hnot]
          · rw [indicator_of_notMem hx']
            have h0 : ∀ y' : ℝ, Bxy.indicator g (x', y') = 0 := fun y' ↦
              indicator_of_notMem (fun h ↦ by dsimp only [Bxy] at h; exact hx' h.1) _
            simp [h0]
        have hx'_ge : ∀ x' ∈ Ix,
            ENNReal.ofReal (2 ^ (-(2 + s) / 2) * (2 * μ) ^ (-(1 + s))) ≤
              ∫⁻ y' in Ioo y (y + |x - x'|), g (x', y') := by
          intro x' hx'
          have hne : x ≠ x' := fun h ↦ hx'.1.2 (h ▸ hx)
          have hdx_pos : 0 < |x - x'| := abs_pos.mpr (sub_ne_zero.mpr hne)
          have hdx_lt : |x - x'| < 2 * μ := abs_lt.mpr
            ⟨by linarith [hx'.2.2], by linarith [hx'.2.1]⟩
          have hy'_pt : ∀ y' ∈ Ioo y (y + |x - x'|),
              ENNReal.ofReal (2 ^ (-(2 + s) / 2) * |x - x'| ^ (-(2 + s))) ≤ g (x', y') := by
            intro y' hy'
            have hdy_lt : |y - y'| ≤ |x - x'| := abs_le.mpr
              ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
            have hnorm_pos : 0 < √((x - x') ^ 2 + (y - y') ^ 2) :=
              Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
                (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (sq_nonneg _))
            have hnorm_le : √((x - x') ^ 2 + (y - y') ^ 2) ≤ √2 * |x - x'| := by
              refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
              have h1 : (y - y') ^ 2 ≤ (x - x') ^ 2 := by
                rw [← sq_abs (y - y'), ← sq_abs (x - x')]
                nlinarith [abs_nonneg (y - y'), hdy_lt]
              rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
              linarith
            dsimp only [g]
            rw [inv_ofReal_rpow_eq_ofReal_neg' hnorm_pos]
            refine ENNReal.ofReal_le_ofReal ?_
            have hrpow :=
              Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le (by linarith : -(2 + s) ≤ 0)
            refine le_trans (le_of_eq ?_) hrpow
            rw [Real.mul_rpow (Real.sqrt_nonneg 2) hdx_pos.le, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (by norm_num)]
            congr 2; ring
          calc
            ENNReal.ofReal (2 ^ (-(2 + s) / 2) * (2 * μ) ^ (-(1 + s)))
                ≤ ENNReal.ofReal (2 ^ (-(2 + s) / 2) * |x - x'| ^ (-(1 + s))) := by
                  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
                  exact Real.rpow_le_rpow_of_nonpos hdx_pos hdx_lt.le (by linarith)
            _ = ENNReal.ofReal (2 ^ (-(2 + s) / 2) * |x - x'| ^ (-(2 + s))) *
                  ENNReal.ofReal |x - x'| := by
                  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
                  congr 2
                  calc
                    |x - x'| ^ (-(1 + s)) = |x - x'| ^ (-(2 + s) + 1) := by congr 1; ring
                    _ = |x - x'| ^ (-(2 + s)) * |x - x'| ^ (1 : ℝ) := Real.rpow_add hdx_pos _ _
                    _ = |x - x'| ^ (-(2 + s)) * |x - x'| := by rw [Real.rpow_one]
            _ = ∫⁻ _ in Ioo y (y + |x - x'|),
                  ENNReal.ofReal (2 ^ (-(2 + s) / 2) * |x - x'| ^ (-(2 + s))) := by
                  rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left]
            _ ≤ ∫⁻ y' in Ioo y (y + |x - x'|), g (x', y') :=
                  setLIntegral_mono' measurableSet_Ioo hy'_pt
        calc
          ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2) * μ ^ (-s))
              = ENNReal.ofReal (2 ^ (-(2 + s) / 2) * (2 * μ) ^ (-(1 + s))) * ENNReal.ofReal μ := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [Real.mul_rpow (by norm_num) hpos.le,
                  show μ ^ (-s) = μ ^ (-(1 + s)) * μ ^ (1 : ℝ) by
                    rw [← Real.rpow_add hpos]; congr 1; ring,
                  Real.rpow_one]
                have h2s : (2 : ℝ) ^ (-(4 + 3 * s) / 2) =
                    2 ^ (-(2 + s) / 2) * 2 ^ (-(1 + s)) := by
                  rw [← Real.rpow_add (by norm_num)]; congr 1; ring
                rw [h2s]; ring
          _ ≤ ENNReal.ofReal (2 ^ (-(2 + s) / 2) * (2 * μ) ^ (-(1 + s))) * volume Ix := by
                gcongr
          _ = ∫⁻ _ in Ix, ENNReal.ofReal (2 ^ (-(2 + s) / 2) * (2 * μ) ^ (-(1 + s))) := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ x' in Ix, ∫⁻ y' in Ioo y (y + |x - x'|), g (x', y') :=
                setLIntegral_mono' hIxm hx'_ge
          _ ≤ F (x, y) := hF_ge
      calc
        ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2)) * ENNReal.ofReal (μ ^ (1 - s))
            = ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2) * μ ^ (-s)) * ENNReal.ofReal μ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hpos, Real.rpow_one, mul_assoc]
          _ = ∫⁻ _ in levelSet u y, ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2) * μ ^ (-s)) := by
              rw [setLIntegral_const, ← ofReal_levelArea]
          _ ≤ ∫⁻ x in levelSet u y, F (x, y) :=
              setLIntegral_mono' (measurableSet_levelSet hu_cont y) hx_pt
  have hm_pow : Measurable fun y : ℝ ↦ ENNReal.ofReal ((levelArea u y) ^ (1 - s)) :=
    ((measurable_levelArea hu_meas).pow_const (1 - s)).ennreal_ofReal
  calc
    ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2)) *
        ∫⁻ y in Ioo M (M + H), ENNReal.ofReal ((levelArea u y) ^ (1 - s))
        = ∫⁻ y in Ioo M (M + H),
            ENNReal.ofReal (2 ^ (-(4 + 3 * s) / 2)) *
              ENNReal.ofReal ((levelArea u y) ^ (1 - s)) := by
          rw [lintegral_const_mul _ hm_pow]
    _ ≤ ∫⁻ y in Ioo M (M + H), ∫⁻ x in levelSet u y, F (x, y) :=
          setLIntegral_mono' measurableSet_Ioo hy_pt

private lemma bddAbove_Ioo_zero_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {u w : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ioo 0 1)) (hw_cont : Continuous w)
    (hagree : ∀ x ∉ Ioo 0 1, u x = w x)
    (hmin : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}) :
    BddAbove (u '' Ioo 0 1) := by
  have hu_meas : Measurable u := measurable_piecewise_Ioo' hu_cont hw_cont hagree
  let c₁ : ℝ := 5 ^ (-(2 + s) / 2)
  let c₂ : ℝ := 2 ^ (-(4 + 3 * s) / 2)
  let cmin : ℝ := min c₁ c₂
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hcmin : 0 < cmin := lt_min hc₁ hc₂
  let C_f0 : ℝ := 2 * (2 + 2 / (1 + s)) / s
  have hC_f0 : 0 < C_f0 := by positivity
  obtain ⟨R, hR2, hR_far⟩ : ∃ R : ℝ, 2 ≤ R ∧ C_f0 * (R - 1) ^ (-s) ≤ cmin / 2 := by
    let T : ℝ := (2 * C_f0 / cmin) ^ (1 / s)
    refine ⟨max 2 (T + 2), le_max_left _ _, ?_⟩
    have hR1 : T + 1 ≤ max 2 (T + 2) - 1 := by linarith [le_max_right 2 (T + 2)]
    have hTpos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
    have hle_inv : (max 2 (T + 2) - 1) ^ (-s) ≤ T ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hTpos (by linarith) (by linarith)
    have hTs : T ^ (-s) = cmin / (2 * C_f0) := by
      dsimp only [T]
      rw [← Real.rpow_mul (by positivity), show (1 / s) * (-s) = -1 by field_simp,
        Real.rpow_neg_one, inv_div]
    calc
      C_f0 * (max 2 (T + 2) - 1) ^ (-s) ≤ C_f0 * T ^ (-s) :=
          mul_le_mul_of_nonneg_left hle_inv hC_f0.le
      _ = cmin / 2 := by rw [hTs]; field_simp
  have hw_bdd : BddAbove (w '' Icc (-R) R) := (isCompact_Icc.image hw_cont).bddAbove
  obtain ⟨M₀', hM₀'⟩ := hw_bdd
  let M₀ : ℝ := max 0 M₀'
  have hw_bd : ∀ x ∈ Icc (-R) R, w x ≤ M₀ := fun x hx ↦ (hM₀' ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  have hw_bd1 : ∀ x ∈ Icc (-1 : ℝ) 0, w x ≤ M₀ := fun x hx ↦
    hw_bd x ⟨by linarith [hx.1, hR2], by linarith [hx.2, hR2]⟩
  let C_slab : ℝ := (2 * R) / (s * (1 + s)) + (2 + 2 / (1 + s)) / (s * (1 - s)) + (2 * R) / (1 + s)
  let C_top : ℝ := (2 + 2 / (1 + s)) / (s * (1 - s)) + 1 / (s * (1 + s))
  have hC_slab : 0 < C_slab := by positivity
  have hC_top : 0 < C_top := by positivity
  have hfar_c1 : 2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s) ≤ c₁ / 2 :=
    hR_far.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have hfar_c2 : 2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s) ≤ c₂ / 2 :=
    hR_far.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have h_step1_tail : ∀ H : ℝ, 0 < H →
      levelArea u (M₀ + 1 + H) ≤ 2 * (C_slab + C_top) / (c₁ * H) := by
    intro H hH
    have hvol_le : volume (levelSet u (M₀ + 1 + H)) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact volume_levelSet_le_one u _
    have hup := nonlocalInteraction_truncSlab_above_le hs0 hs1 hR2 hu_cont hw_cont hagree hmin
      hw_bd (le_refl (M₀ + 1)) zero_lt_one hvol_le
    have hlo := nonlocalInteraction_truncSlab_below_ge_step1 (H := H) hs0 hu_meas hagree hw_bd1
      (le_refl (M₀ + 1))
    have hcomb := hlo.trans hup
    have hR_mono :
        ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) *
            volume (truncSlab u (M₀ + 1) H) ≤
          ENNReal.ofReal (c₁ / 2) * volume (truncSlab u (M₀ + 1) H) := by gcongr
    have hV_fin : volume (truncSlab u (M₀ + 1) H) < ⊤ :=
      (volume_truncSlab_le hu_meas _ hH.le).trans_lt ENNReal.ofReal_lt_top
    have hsplit_c1 : ENNReal.ofReal c₁ * volume (truncSlab u (M₀ + 1) H) =
        ENNReal.ofReal (c₁ / 2) * volume (truncSlab u (M₀ + 1) H) +
          ENNReal.ofReal (c₁ / 2) * volume (truncSlab u (M₀ + 1) H) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have h_diff : ENNReal.ofReal (c₁ / 2) * volume (truncSlab u (M₀ + 1) H) ≤
        ENNReal.ofReal C_slab * volume (levelSet u (M₀ + 1)) +
          ENNReal.ofReal (C_top * 1 ^ (1 - s)) := by
      refine ENNReal.le_of_add_le_add_left
        (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := c₁ / 2)) hV_fin).ne ?_
      calc
        ENNReal.ofReal (c₁ / 2) * volume (truncSlab u (M₀ + 1) H) +
            ENNReal.ofReal (c₁ / 2) * volume (truncSlab u (M₀ + 1) H)
            = ENNReal.ofReal c₁ * volume (truncSlab u (M₀ + 1) H) := hsplit_c1.symm
        _ ≤ ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) *
                volume (truncSlab u (M₀ + 1) H) +
              ENNReal.ofReal C_slab * volume (levelSet u (M₀ + 1)) +
              ENNReal.ofReal (C_top * 1 ^ (1 - s)) := hcomb
        _ ≤ ENNReal.ofReal (c₁ / 2) * volume (truncSlab u (M₀ + 1) H) +
              (ENNReal.ofReal C_slab * volume (levelSet u (M₀ + 1)) +
                ENNReal.ofReal (C_top * 1 ^ (1 - s))) := by
              rw [add_assoc]; exact add_le_add_left hR_mono _
    have h_final : ENNReal.ofReal (c₁ / 2 * (H * levelArea u (M₀ + 1 + H))) ≤
        ENNReal.ofReal (C_slab + C_top) := by
      calc
        ENNReal.ofReal (c₁ / 2 * (H * levelArea u (M₀ + 1 + H)))
            = ENNReal.ofReal (c₁ / 2) * ENNReal.ofReal (H * levelArea u (M₀ + 1 + H)) :=
              ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (c₁ / 2) * volume (truncSlab u (M₀ + 1) H) := by
              gcongr; exact volume_truncSlab_ge_mul hu_meas _ hH
        _ ≤ ENNReal.ofReal C_slab * volume (levelSet u (M₀ + 1)) +
              ENNReal.ofReal (C_top * 1 ^ (1 - s)) := h_diff
        _ ≤ ENNReal.ofReal C_slab * 1 + ENNReal.ofReal (C_top * 1) := by
              rw [Real.one_rpow]
              gcongr; exact volume_levelSet_le_one u _
        _ = ENNReal.ofReal (C_slab + C_top) := by
              rw [mul_one, mul_one, ← ENNReal.ofReal_add hC_slab.le hC_top.le]
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_final
    have hcH : 0 < c₁ * H := mul_pos hc₁ hH
    rw [le_div_iff₀ hcH]
    linarith
  let M_init : ℝ := M₀ + 1 + max 1 (8 * (C_slab + C_top) / c₁)
  have hM_init_ge : M₀ + 1 ≤ M_init := by
    have : (1 : ℝ) ≤ max 1 (8 * (C_slab + C_top) / c₁) := le_max_left _ _
    linarith
  have hM_init_area : levelArea u M_init ≤ 1 / 4 := by
    let H₀ : ℝ := max 1 (8 * (C_slab + C_top) / c₁)
    have hH₀ : 0 < H₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hH₀_ge : 8 * (C_slab + C_top) / c₁ ≤ H₀ := le_max_right _ _
    have h1 := h_step1_tail H₀ hH₀
    have h2 : 2 * (C_slab + C_top) / (c₁ * H₀) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (mul_pos hc₁ hH₀) (by norm_num)]
      rw [div_le_iff₀ hc₁] at hH₀_ge
      linarith
    exact h1.trans h2
  have h_decay_step : ∀ M h₀ : ℝ, M₀ + 1 ≤ M → levelArea u M ≤ 1 / 4 → 0 < h₀ →
      c₂ / 2 * (h₀ * (levelArea u (M + h₀)) ^ (1 - s)) ≤ C_slab * levelArea u M := by
    intro M h₀ hM_ge hM_area hh₀
    have h_eps : ∀ ε : ℝ, 0 < ε →
        c₂ / 2 * (h₀ * (levelArea u (M + h₀)) ^ (1 - s)) ≤ C_slab * levelArea u M + ε := by
      intro ε hε
      let η : ℝ := (ε / C_top) ^ (1 / (1 - s))
      have hη : 0 < η := Real.rpow_pos_of_pos (div_pos hε hC_top) _
      let H : ℝ := max h₀ (max (1 / η) (2 * (C_slab + C_top) / (c₁ * η)))
      have hH_ge : h₀ ≤ H := le_max_left _ _
      have hH : 0 < H := hh₀.trans_le hH_ge
      have hH_inv : H⁻¹ ≤ η := by
        have h1 : 1 / η ≤ H := (le_max_left _ _).trans (le_max_right _ _)
        exact (inv_le_comm₀ hH hη).mpr (by simpa [one_div] using h1)
      have hH_tail : levelArea u (M + H) ≤ η := by
        have hstep1 := h_step1_tail H hH
        have hmono : levelArea u (M + H) ≤ levelArea u (M₀ + 1 + H) :=
          levelArea_antitone (by linarith)
        have h2 : 2 * (C_slab + C_top) / (c₁ * η) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
        have h3 : 2 * (C_slab + C_top) / (c₁ * H) ≤ η := by
          rw [div_le_iff₀ (mul_pos hc₁ hH)]
          rw [div_le_iff₀ (mul_pos hc₁ hη)] at h2
          linarith
        exact hmono.trans (hstep1.trans h3)
      let δ : ℝ := max (levelArea u (M + H)) (H⁻¹)
      have hδ0 : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hH) (le_max_right _ _)
      have hδ_le : δ ≤ η := max_le hH_tail hH_inv
      have hvol_le : volume (levelSet u (M + H)) ≤ ENNReal.ofReal δ := by
        rw [← ofReal_levelArea]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      have hup := nonlocalInteraction_truncSlab_above_le hs0 hs1 hR2 hu_cont hw_cont hagree hmin
        hw_bd hM_ge hδ0 hvol_le
      have hlo :=
        nonlocalInteraction_truncSlab_below_ge_iso (H := H) hs0 hs1 hu_meas hu_cont hM_area
      have hcomb := hlo.trans hup
      let I : ℝ≥0∞ := ∫⁻ y in Ioo M (M + H), ENNReal.ofReal ((levelArea u y) ^ (1 - s))
      have hI_fin : I < ⊤ := by
        calc
          I ≤ ∫⁻ _ in Ioo M (M + H), (1 : ℝ≥0∞) := by
                refine setLIntegral_mono' measurableSet_Ioo fun y _ ↦ ?_
                rw [← ENNReal.ofReal_one]
                refine ENNReal.ofReal_le_ofReal ?_
                have h0 := levelArea_nonneg u y
                have h1 := levelArea_le_one u y
                exact Real.rpow_le_one h0 h1 (by linarith)
          _ = ENNReal.ofReal H := by
                rw [setLIntegral_const, Real.volume_Ioo, show M + H - M = H by ring, one_mul]
          _ < ⊤ := ENNReal.ofReal_lt_top
      have hV_le_I : volume (truncSlab u M H) ≤ I :=
        volume_truncSlab_le_lintegral_rpow hs0 hs1 hu_meas M H
      have hsplit_c2 : ENNReal.ofReal c₂ * I =
          ENNReal.ofReal (c₂ / 2) * I + ENNReal.ofReal (c₂ / 2) * I := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      have hfar_le : ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) *
          volume (truncSlab u M H) ≤ ENNReal.ofReal (c₂ / 2) * I := by
        gcongr
      have h_diff : ENNReal.ofReal (c₂ / 2) * I ≤
          ENNReal.ofReal C_slab * volume (levelSet u M) + ENNReal.ofReal (C_top * δ ^ (1 - s)) := by
        refine ENNReal.le_of_add_le_add_left
          (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := c₂ / 2)) hI_fin).ne ?_
        calc
          ENNReal.ofReal (c₂ / 2) * I + ENNReal.ofReal (c₂ / 2) * I
              = ENNReal.ofReal c₂ * I := hsplit_c2.symm
          _ ≤ ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) *
                  volume (truncSlab u M H) +
                ENNReal.ofReal C_slab * volume (levelSet u M) +
                ENNReal.ofReal (C_top * δ ^ (1 - s)) := hcomb
          _ ≤ ENNReal.ofReal (c₂ / 2) * I +
                (ENNReal.ofReal C_slab * volume (levelSet u M) +
                  ENNReal.ofReal (C_top * δ ^ (1 - s))) := by
                rw [add_assoc]; exact add_le_add_left hfar_le _
      have hI_ge : ENNReal.ofReal (h₀ * (levelArea u (M + h₀)) ^ (1 - s)) ≤ I := by
        calc
          ENNReal.ofReal (h₀ * (levelArea u (M + h₀)) ^ (1 - s))
              = ENNReal.ofReal h₀ * ENNReal.ofReal ((levelArea u (M + h₀)) ^ (1 - s)) :=
                ENNReal.ofReal_mul hh₀.le
          _ = ∫⁻ _ in Ioo M (M + h₀), ENNReal.ofReal ((levelArea u (M + h₀)) ^ (1 - s)) := by
                rw [setLIntegral_const, Real.volume_Ioo, show M + h₀ - M = h₀ by ring, mul_comm]
          _ ≤ ∫⁻ y in Ioo M (M + h₀), ENNReal.ofReal ((levelArea u y) ^ (1 - s)) := by
                refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
                exact Real.rpow_le_rpow (levelArea_nonneg u _) (levelArea_antitone hy.2.le)
                  (by linarith)
          _ ≤ I := lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))
      have hC_top_δ : C_top * δ ^ (1 - s) ≤ ε := by
        have hr : δ ^ (1 - s) ≤ η ^ (1 - s) :=
          Real.rpow_le_rpow hδ0.le hδ_le (by linarith)
        have hηs : η ^ (1 - s) = ε / C_top := by
          dsimp only [η]
          rw [← Real.rpow_mul (by positivity), show (1 / (1 - s)) * (1 - s) = 1 by field_simp,
            Real.rpow_one]
        calc
          C_top * δ ^ (1 - s) ≤ C_top * η ^ (1 - s) :=
              mul_le_mul_of_nonneg_left hr hC_top.le
          _ = ε := by rw [hηs]; field_simp
      have h_final : ENNReal.ofReal (c₂ / 2 * (h₀ * (levelArea u (M + h₀)) ^ (1 - s))) ≤
          ENNReal.ofReal (C_slab * levelArea u M + ε) := by
        calc
          ENNReal.ofReal (c₂ / 2 * (h₀ * (levelArea u (M + h₀)) ^ (1 - s)))
              = ENNReal.ofReal (c₂ / 2) * ENNReal.ofReal (h₀ * (levelArea u (M + h₀)) ^ (1 - s)) :=
                ENNReal.ofReal_mul (by positivity)
          _ ≤ ENNReal.ofReal (c₂ / 2) * I := by gcongr
          _ ≤ ENNReal.ofReal C_slab * ENNReal.ofReal (levelArea u M) +
                ENNReal.ofReal (C_top * δ ^ (1 - s)) := by
                rwa [ofReal_levelArea]
          _ ≤ ENNReal.ofReal (C_slab * levelArea u M) + ENNReal.ofReal ε := by
                rw [← ENNReal.ofReal_mul hC_slab.le]
                exact add_le_add_right (ENNReal.ofReal_le_ofReal hC_top_δ) _
          _ = ENNReal.ofReal (C_slab * levelArea u M + ε) :=
                (ENNReal.ofReal_add (mul_nonneg hC_slab.le (levelArea_nonneg u M)) hε.le).symm
      exact (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (mul_nonneg hC_slab.le (levelArea_nonneg u M)) hε.le)).mp h_final
    exact le_of_forall_pos_lt_add fun ε hε ↦ (h_eps (ε / 2) (half_pos hε)).trans_lt (by linarith)
  let r₀ : ℝ := levelArea u M_init
  have hr₀ : 0 ≤ r₀ := levelArea_nonneg u M_init
  let C_step : ℝ := 2 ^ (2 - s) * C_slab / c₂
  have hC_step : 0 < C_step := by positivity
  let M_seq : ℕ → ℝ := Nat.rec M_init (fun k Mk ↦ Mk + C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s)
  have hM_seq_ge : ∀ k : ℕ, M_init ≤ M_seq k := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have : 0 ≤ C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s :=
        mul_nonneg hC_step.le (Real.rpow_nonneg (mul_nonneg hr₀ (by positivity)) _)
      exact ih.trans (le_add_of_nonneg_right this)
  have h_ind : ∀ k : ℕ, levelArea u (M_seq k) ≤ r₀ * (2⁻¹ : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp [M_seq, r₀]
    | succ k ih =>
      have hk_le_quarter : levelArea u (M_seq k) ≤ 1 / 4 :=
        (levelArea_antitone (hM_seq_ge k)).trans hM_init_area
      have h_nonneg : 0 ≤ r₀ * (2⁻¹ : ℝ) ^ k := mul_nonneg hr₀ (by positivity)
      by_cases h_half : levelArea u (M_seq (k + 1)) ≤ r₀ * (2⁻¹ : ℝ) ^ (k + 1)
      · exact h_half
      · exfalso
        push Not at h_half
        have hpos_rk : 0 < r₀ * (2⁻¹ : ℝ) ^ k := by
          have : 0 ≤ r₀ * (2⁻¹ : ℝ) ^ (k + 1) := mul_nonneg hr₀ (by positivity)
          have : 0 < levelArea u (M_seq (k + 1)) := this.trans_lt h_half
          have hle_k : levelArea u (M_seq (k + 1)) ≤ levelArea u (M_seq k) :=
            levelArea_antitone (le_add_of_nonneg_right
              (mul_nonneg hC_step.le (Real.rpow_nonneg h_nonneg _)))
          exact (this.trans_le hle_k).trans_le ih
        have hh₀ : 0 < C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s :=
          mul_pos hC_step (Real.rpow_pos_of_pos hpos_rk _)
        have hstep := h_decay_step (M_seq k) (C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s)
          (hM_init_ge.trans (hM_seq_ge k)) hk_le_quarter hh₀
        have hM_succ : M_seq (k + 1) = M_seq k + C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s := rfl
        rw [← hM_succ] at hstep
        have hpow_lt : ((r₀ * (2⁻¹ : ℝ) ^ k) / 2) ^ (1 - s) <
            (levelArea u (M_seq (k + 1))) ^ (1 - s) := by
          refine Real.rpow_lt_rpow (by positivity) ?_ (by linarith)
          simpa [pow_succ, div_eq_mul_inv, mul_assoc] using h_half
        have h_lhs_eq :
            c₂ / 2 * (C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s *
              ((r₀ * (2⁻¹ : ℝ) ^ k) / 2) ^ (1 - s)) =
              C_slab * (r₀ * (2⁻¹ : ℝ) ^ k) := by
          have hpow_s : (r₀ * (2⁻¹ : ℝ) ^ k) ^ s * ((r₀ * (2⁻¹ : ℝ) ^ k) / 2) ^ (1 - s) =
              2 ^ (-(1 - s)) * (r₀ * (2⁻¹ : ℝ) ^ k) := by
            rw [Real.div_rpow hpos_rk.le zero_le_two, mul_div_assoc',
              ← Real.rpow_add hpos_rk, show s + (1 - s) = 1 by ring, Real.rpow_one,
              div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
            ring
          rw [mul_assoc, hpow_s]
          dsimp only [C_step]
          have h2 : (2 : ℝ) ^ (2 - s) * 2 ^ (-(1 - s)) = 2 := by
            rw [← Real.rpow_add (by norm_num), show 2 - s + -(1 - s) = 1 by ring, Real.rpow_one]
          calc
            c₂ / 2 * (2 ^ (2 - s) * C_slab / c₂ * (2 ^ (-(1 - s)) * (r₀ * (2⁻¹ : ℝ) ^ k)))
                = C_slab * (r₀ * (2⁻¹ : ℝ) ^ k) * ((2 ^ (2 - s) * 2 ^ (-(1 - s))) / 2) *
                    (c₂ / c₂) := by ring
            _ = C_slab * (r₀ * (2⁻¹ : ℝ) ^ k) := by rw [h2, div_self hc₂.ne']; simp
        have h_strict : C_slab * (r₀ * (2⁻¹ : ℝ) ^ k) < C_slab * levelArea u (M_seq k) := by
          calc
            C_slab * (r₀ * (2⁻¹ : ℝ) ^ k)
                = c₂ / 2 * (C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s *
                    ((r₀ * (2⁻¹ : ℝ) ^ k) / 2) ^ (1 - s)) := h_lhs_eq.symm
            _ < c₂ / 2 * (C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s *
                    (levelArea u (M_seq (k + 1))) ^ (1 - s)) := by
                  gcongr
            _ ≤ C_slab * levelArea u (M_seq k) := hstep
        have h_contr : r₀ * (2⁻¹ : ℝ) ^ k < levelArea u (M_seq k) :=
          (mul_lt_mul_iff_right₀ hC_slab).mp h_strict
        linarith
  let q : ℝ := (2⁻¹ : ℝ) ^ s
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs0
  let M_inf : ℝ := M_init + C_step * r₀ ^ s / (1 - q)
  have hM_seq_le : ∀ k : ℕ, M_seq k ≤ M_init + C_step * r₀ ^ s * ∑ i ∈ Finset.range k, q ^ i := by
    intro k; induction k with
    | zero => simp [M_seq]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc]
      have hterm : (r₀ * (2⁻¹ : ℝ) ^ k) ^ s = r₀ ^ s * q ^ k := by
        rw [Real.mul_rpow hr₀ (by positivity)]
        congr 1
        dsimp only [q]
        rw [← Real.rpow_natCast (2⁻¹ : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ s) k, ← Real.rpow_mul (by norm_num), mul_comm s k]
      change M_seq k + C_step * (r₀ * (2⁻¹ : ℝ) ^ k) ^ s ≤ _
      rw [hterm]
      linarith
  have hM_le_inf : ∀ k : ℕ, M_seq k ≤ M_inf := fun k ↦ by
    have hsum : ∑ i ∈ Finset.range k, q ^ i ≤ (1 - q)⁻¹ := by
      have hg := geom_sum_mul_neg q k
      have hpos : 0 < 1 - q := sub_pos.mpr hq1
      rw [← one_div, le_div_iff₀ hpos]
      have hpow_nonneg : 0 ≤ q ^ k := pow_nonneg hq0.le k
      linarith
    have hcoeff : 0 ≤ C_step * r₀ ^ s :=
      mul_nonneg hC_step.le (Real.rpow_nonneg hr₀ _)
    calc
      M_seq k ≤ M_init + C_step * r₀ ^ s * ∑ i ∈ Finset.range k, q ^ i := hM_seq_le k
      _ ≤ M_init + C_step * r₀ ^ s * (1 - q)⁻¹ := by gcongr
      _ = M_inf := by simp [M_inf, div_eq_mul_inv]
  have harea_zero : levelArea u M_inf = 0 := by
    have hle_k : ∀ k : ℕ, levelArea u M_inf ≤ r₀ * (2⁻¹ : ℝ) ^ k := fun k ↦
      (levelArea_antitone (hM_le_inf k)).trans (h_ind k)
    have htend : Tendsto (fun k : ℕ ↦ r₀ * (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_k)) (levelArea_nonneg _ _)
  have hvol_zero : volume (levelSet u M_inf) = 0 := by
    rw [← ofReal_levelArea, harea_zero, ENNReal.ofReal_zero]
  have hempty : levelSet u M_inf = ∅ :=
    (isOpen_levelSet hu_cont M_inf).eq_empty_of_measure_zero hvol_zero
  refine ⟨M_inf, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hlt
  have hmem : x ∈ levelSet u M_inf := ⟨hx, not_le.mp hlt⟩
  rw [hempty] at hmem
  exact hmem

end DeGiorgiHelpers

/-! ### A priori `L^∞` bounds and comparison on `(a, b)` -/

section BoundsAndComparison

/-- Any locally `0`-almost minimal continuous graph on `(a, b) × ℝ` with continuous exterior data
is bounded above on `(a, b)`. -/
theorem bddAbove_image_Ioo_of_isFractionalLocallyAlmostMinimal {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b) {u w : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ioo a b)) (hw_cont : Continuous w)
    (hagree : ∀ x ∉ Ioo a b, u x = w x)
    (hmin : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}) :
    BddAbove (u '' Ioo a b) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let u' : ℝ → ℝ := fun x ↦ L⁻¹ * u (a + L * x)
  let w' : ℝ → ℝ := fun x ↦ L⁻¹ * w (a + L * x)
  have hu'_cont : ContinuousOn u' (Ioo 0 1) := by
    refine continuousOn_const.mul
      (hu_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ a + L * x).continuousOn ?_)
    intro x hx
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hw'_cont : Continuous w' :=
    continuous_const.mul (hw_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ a + L * x))
  have hagree' : ∀ x ∉ Ioo 0 1, u' x = w' x := fun x hx ↦ by
    dsimp only [u', w']
    rw [hagree _ fun hmem ↦ hx ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩]
  have hmin' : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u' (WithLp.ofLp x).1} := by
    simpa [L, u'] using isFractionalLocallyAlmostMinimal_subgraph_rescale hab hmin
  obtain ⟨M, hM⟩ := bddAbove_Ioo_zero_one hs0 hs1 hu'_cont hw'_cont hagree' hmin'
  refine ⟨L * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let x' : ℝ := L⁻¹ * (x - a)
  have hx' : x' ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos (inv_pos.mpr hL) (sub_pos.mpr hx.1), ?_⟩
    rw [inv_mul_lt_iff₀ hL]
    linarith [hx.2]
  have hux' : u' x' ≤ M := hM ⟨x', hx', rfl⟩
  have hxeq : a + L * x' = x := by
    dsimp only [x']
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    ring
  have hmul := mul_le_mul_of_nonneg_left hux' hL.le
  dsimp only [u'] at hmul
  rwa [hxeq, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul

/-- Any locally `0`-almost minimal continuous graph on `(a, b) × ℝ` with continuous exterior data
is bounded below on `(a, b)`. -/
theorem bddBelow_image_Ioo_of_isFractionalLocallyAlmostMinimal {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b) {u w : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ioo a b)) (hw_cont : Continuous w)
    (hagree : ∀ x ∉ Ioo a b, u x = w x)
    (hmin : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}) :
    BddBelow (u '' Ioo a b) := by
  have hu_meas : Measurable u := measurable_piecewise_Ioo' hu_cont hw_cont hagree
  have hmin_neg := isFractionalLocallyAlmostMinimal_subgraph_neg hu_meas hmin
  obtain ⟨M, hM⟩ := bddAbove_image_Ioo_of_isFractionalLocallyAlmostMinimal hs0 hs1 hab
    hu_cont.neg hw_cont.neg (fun x hx ↦ by simp [hagree x hx]) hmin_neg
  refine ⟨-M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hle : -u x ≤ M := hM ⟨x, hx, rfl⟩
  linarith

private lemma nonlocalInteraction_lt_top_of_subset_compl_K {s : ℝ}
    {E K A : Set (WithLp 2 (ℝ × ℝ))} (hPer : fractionalPerimeter s E K < ⊤)
    (hA : A ⊆ E ∩ K) :
    nonlocalInteraction s A Eᶜ < ⊤ :=
  (nonlocalInteraction_mono hA Subset.rfl).trans_lt (le_self_add.trans_lt hPer)

/-- Comparison principle for two-dimensional locally `0`-almost minimal continuous graphs on
`(a, b) × ℝ`: if `u₁` and `u₂` agree outside `(a, b)` with continuous data satisfying `w₁ ≤ w₂`,
then `u₁ ≤ u₂` everywhere. -/
theorem le_of_isFractionalLocallyAlmostMinimal_subgraph {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b) {u₁ u₂ w₁ w₂ : ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Ioo a b)) (hu₂_cont : ContinuousOn u₂ (Ioo a b))
    (hw₁_cont : Continuous w₁) (hw₂_cont : Continuous w₂)
    (hagree₁ : ∀ x ∉ Ioo a b, u₁ x = w₁ x) (hagree₂ : ∀ x ∉ Ioo a b, u₂ x = w₂ x)
    (hw_le : ∀ x, w₁ x ≤ w₂ x)
    (hmin₁ : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u₁ (WithLp.ofLp x).1})
    (hmin₂ : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u₂ (WithLp.ofLp x).1}) :
    ∀ x, u₁ x ≤ u₂ x := by
  have hu₁_meas : Measurable u₁ := measurable_piecewise_Ioo' hu₁_cont hw₁_cont hagree₁
  have hu₂_meas : Measurable u₂ := measurable_piecewise_Ioo' hu₂_cont hw₂_cont hagree₂
  obtain ⟨M₁u, hM₁u⟩ := bddAbove_image_Ioo_of_isFractionalLocallyAlmostMinimal hs0 hs1 hab
    hu₁_cont hw₁_cont hagree₁ hmin₁
  obtain ⟨M₁l, hM₁l⟩ := bddBelow_image_Ioo_of_isFractionalLocallyAlmostMinimal hs0 hs1 hab
    hu₁_cont hw₁_cont hagree₁ hmin₁
  obtain ⟨M₂u, hM₂u⟩ := bddAbove_image_Ioo_of_isFractionalLocallyAlmostMinimal hs0 hs1 hab
    hu₂_cont hw₂_cont hagree₂ hmin₂
  obtain ⟨M₂l, hM₂l⟩ := bddBelow_image_Ioo_of_isFractionalLocallyAlmostMinimal hs0 hs1 hab
    hu₂_cont hw₂_cont hagree₂ hmin₂
  let M : ℝ := max (max (max M₁u (-M₁l)) (max M₂u (-M₂l))) 1
  have hbd₁ : ∀ x ∈ Ioo a b, -M ≤ u₁ x ∧ u₁ x ≤ M := fun x hx ↦
    ⟨by linarith [hM₁l ⟨x, hx, rfl⟩, le_max_right M₁u (-M₁l),
      le_max_left (max M₁u (-M₁l)) (max M₂u (-M₂l)),
      le_max_left (max (max M₁u (-M₁l)) (max M₂u (-M₂l))) 1],
      (hM₁u ⟨x, hx, rfl⟩).trans ((le_max_left M₁u (-M₁l)).trans
        ((le_max_left _ _).trans (le_max_left _ 1)))⟩
  have hbd₂ : ∀ x ∈ Ioo a b, -M ≤ u₂ x ∧ u₂ x ≤ M := fun x hx ↦
    ⟨by linarith [hM₂l ⟨x, hx, rfl⟩, le_max_right M₂u (-M₂l),
      le_max_right (max M₁u (-M₁l)) (max M₂u (-M₂l)),
      le_max_left (max (max M₁u (-M₁l)) (max M₂u (-M₂l))) 1],
      (hM₂u ⟨x, hx, rfl⟩).trans ((le_max_left M₂u (-M₂l)).trans
        ((le_max_right _ _).trans (le_max_left _ 1)))⟩
  have h_eps : ∀ ε : ℝ, 0 < ε → ∀ x, u₁ x ≤ u₂ x + ε := by
    intro ε hε
    let E₁ : Set (WithLp 2 (ℝ × ℝ)) :=
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u₁ (WithLp.ofLp x).1}
    let u₂ε : ℝ → ℝ := fun x ↦ u₂ x + ε
    let E₂ : Set (WithLp 2 (ℝ × ℝ)) :=
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u₂ (WithLp.ofLp x).1}
    let E₂ε : Set (WithLp 2 (ℝ × ℝ)) :=
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u₂ε (WithLp.ofLp x).1}
    have hE₁_null : NullMeasurableSet E₁ volume :=
      (measurableSet_subgraph' hu₁_meas).nullMeasurableSet
    have hE₂ε_null : NullMeasurableSet E₂ε volume :=
      (measurableSet_subgraph' (hu₂_meas.add measurable_const)).nullMeasurableSet
    let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, -ε)
    have hdom_v : (· + v) ⁻¹' (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ)) =
        WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ) := by
      ext x
      have h1 : (WithLp.ofLp (x + v)).1 = (WithLp.ofLp x).1 := add_zero _
      simp only [mem_preimage, mem_prod, mem_Ioo, mem_univ, and_true, h1]
    have hE_v : (· + v) ⁻¹' E₂ = E₂ε := by
      ext x
      change (WithLp.ofLp x).2 + (-ε) < u₂ ((WithLp.ofLp x).1 + 0) ↔
        (WithLp.ofLp x).2 < u₂ (WithLp.ofLp x).1 + ε
      rw [add_zero]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hmin₂ε : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ)) E₂ε := by
      have h := hmin₂.preimage_addRight v
      rw [hdom_v, hE_v] at h
      exact h
    let K : Set (WithLp 2 (ℝ × ℝ)) :=
      WithLp.ofLp ⁻¹' (Ioo a b ×ˢ Ioo (-M - 1) (M + ε + 1))
    have hK_open : IsOpen K := isOpen_withLp_rect
    have hK_null : NullMeasurableSet K volume := hK_open.measurableSet.nullMeasurableSet
    have hK_sub : K ⊆ WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ) := fun _ hx ↦ ⟨hx.1, mem_univ _⟩
    have hminK₁ := hmin₁.2.2 K hK_open isBounded_withLp_rect hK_sub
    have hminK₂ := hmin₂ε.2.2 K hK_open isBounded_withLp_rect hK_sub
    rw [isFractionalAlmostMinimalOn_iff_supersol_and_subsol s 0 hK_null] at hminK₁ hminK₂
    let A : Set (WithLp 2 (ℝ × ℝ)) := E₁ \ E₂ε
    have hA_null : NullMeasurableSet A volume := hE₁_null.diff hE₂ε_null
    have hA_K : A ⊆ K := by
      rintro p ⟨hp1, hp2⟩
      have h1 : (WithLp.ofLp p).2 < u₁ (WithLp.ofLp p).1 := hp1
      have h2 : u₂ (WithLp.ofLp p).1 + ε ≤ (WithLp.ofLp p).2 := not_lt.mp hp2
      have hxIoo : (WithLp.ofLp p).1 ∈ Ioo a b := by
        by_contra hnot
        rw [hagree₁ _ hnot] at h1
        rw [hagree₂ _ hnot] at h2
        linarith [hw_le (WithLp.ofLp p).1]
      exact ⟨hxIoo, by linarith [(hbd₂ _ hxIoo).1], by linarith [(hbd₁ _ hxIoo).2]⟩
    have hsub₁ := hminK₁.2.2.2.2 A hA_null (subset_inter (fun _ h ↦ h.1) hA_K)
    have hsup₂ := hminK₂.2.2.1.2 A hA_null (subset_inter (fun _ h ↦ h.2) hA_K)
    rw [ENNReal.ofReal_zero, zero_mul, add_zero] at hsub₁ hsup₂
    have hsplit₁ : E₁ᶜ = (E₁ᶜ ∩ E₂εᶜ) ∪ (E₂ε \ E₁) := by
      ext p; simp only [mem_union, mem_inter_iff, Set.mem_sdiff, mem_compl_iff]; tauto
    have hd₁ : Disjoint (E₁ᶜ ∩ E₂εᶜ) (E₂ε \ E₁) := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.1
    have hsplit₂ : E₂ε = (E₁ ∩ E₂ε) ∪ (E₂ε \ E₁) := by
      ext p; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    have hd₂ : Disjoint (E₁ ∩ E₂ε) (E₂ε \ E₁) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
    have hdiff₁ : E₁ \ A = E₁ ∩ E₂ε := by
      ext p; simp only [A, Set.mem_sdiff, mem_inter_iff]; tauto
    have hdiff₂ : E₂εᶜ \ A = E₁ᶜ ∩ E₂εᶜ := by
      ext p; simp only [A, Set.mem_sdiff, mem_compl_iff, mem_inter_iff]; tauto
    have hL₁_eq : nonlocalInteraction s A E₁ᶜ =
        nonlocalInteraction s A (E₁ᶜ ∩ E₂εᶜ) + nonlocalInteraction s A (E₂ε \ E₁) := by
      conv_lhs => rhs; rw [hsplit₁]
      exact nonlocalInteraction_disjoint_union_right s A (hE₂ε_null.diff hE₁_null) hd₁.aedisjoint
    have hL₂_eq : nonlocalInteraction s A E₂ε =
        nonlocalInteraction s A (E₁ ∩ E₂ε) + nonlocalInteraction s A (E₂ε \ E₁) := by
      conv_lhs => rhs; rw [hsplit₂]
      exact nonlocalInteraction_disjoint_union_right s A (hE₂ε_null.diff hE₁_null) hd₂.aedisjoint
    have hfin₁ : nonlocalInteraction s A (E₁ᶜ ∩ E₂εᶜ) < ⊤ :=
      (nonlocalInteraction_mono Subset.rfl inter_subset_left).trans_lt
        (nonlocalInteraction_lt_top_of_subset_compl_K hminK₁.2.1
          (subset_inter (fun _ h ↦ h.1) hA_K))
    have hfin₂ : nonlocalInteraction s A (E₁ ∩ E₂ε) < ⊤ := by
      have hPer_c : fractionalPerimeter s E₂εᶜ K < ⊤ := by
        rw [fractionalPerimeter_compl s hE₂ε_null hK_null]
        exact hminK₂.2.1
      have hlt := nonlocalInteraction_lt_top_of_subset_compl_K hPer_c
        (subset_inter (show A ⊆ E₂εᶜ from fun _ h ↦ h.2) hA_K)
      rw [compl_compl] at hlt
      exact (nonlocalInteraction_mono Subset.rfl inter_subset_right).trans_lt hlt
    have hsum := add_le_add hsub₁ hsup₂
    rw [hdiff₁, hdiff₂, hL₁_eq, hL₂_eq] at hsum
    have hsum' : (nonlocalInteraction s A (E₁ᶜ ∩ E₂εᶜ) + nonlocalInteraction s A (E₁ ∩ E₂ε)) +
        (nonlocalInteraction s A (E₂ε \ E₁) + nonlocalInteraction s A (E₂ε \ E₁)) ≤
        (nonlocalInteraction s A (E₁ᶜ ∩ E₂εᶜ) + nonlocalInteraction s A (E₁ ∩ E₂ε)) + 0 := by
      calc
        _ = (nonlocalInteraction s A (E₁ᶜ ∩ E₂εᶜ) + nonlocalInteraction s A (E₂ε \ E₁)) +
              (nonlocalInteraction s A (E₁ ∩ E₂ε) + nonlocalInteraction s A (E₂ε \ E₁)) := by abel
        _ ≤ nonlocalInteraction s A (E₁ ∩ E₂ε) + nonlocalInteraction s A (E₁ᶜ ∩ E₂εᶜ) := hsum
        _ = (nonlocalInteraction s A (E₁ᶜ ∩ E₂εᶜ) + nonlocalInteraction s A (E₁ ∩ E₂ε)) + 0 := by
              abel
    have hzero_sum :=
      ENNReal.le_of_add_le_add_left (ENNReal.add_ne_top.2 ⟨hfin₁.ne, hfin₂.ne⟩) hsum'
    have hzero : nonlocalInteraction s A (E₂ε \ E₁) = 0 :=
      le_antisymm (le_self_add.trans hzero_sum) bot_le
    let xm : ℝ := a - 1 / 2
    obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp (hw₁_cont.continuousAt (x := xm))
      (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousAt_iff.mp (hw₂_cont.continuousAt (x := xm))
      (ε / 4) (by positivity)
    let δ : ℝ := min (min δ₁ δ₂) (1 / 4)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
    let ylo : ℝ := w₁ xm + ε / 4
    let yhi : ℝ := w₁ xm + 3 * ε / 4
    let Rext : Set (WithLp 2 (ℝ × ℝ)) :=
      WithLp.ofLp ⁻¹' (Ioo (xm - δ) (xm + δ) ×ˢ Ioo ylo yhi)
    have hRext_sub : Rext ⊆ E₂ε \ E₁ := by
      intro q hq
      have hdx : dist (WithLp.ofLp q).1 xm < δ := abs_lt.mpr
        ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have hq_out : (WithLp.ofLp q).1 ∉ Ioo a b := fun h ↦ by
        have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
        have hq1 := hq.1.2
        dsimp only [xm] at hq1
        linarith [h.1, hq1, hδ4]
      have hw₁_lt : u₁ (WithLp.ofLp q).1 < ylo := by
        rw [hagree₁ _ hq_out]
        have hd := hcont₁ (hdx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        rw [Real.dist_eq] at hd
        dsimp only [ylo]
        linarith [(abs_lt.mp hd).2]
      have hw₂_gt : yhi < u₂ε (WithLp.ofLp q).1 := by
        dsimp only [u₂ε]
        rw [hagree₂ _ hq_out]
        have hd := hcont₂ (hdx.trans_le ((min_le_right _ _).trans' (min_le_left _ _)))
        rw [Real.dist_eq] at hd
        dsimp only [yhi]
        linarith [(abs_lt.mp hd).1, hw_le xm]
      exact ⟨hq.2.2.trans hw₂_gt, not_lt.mpr (hw₁_lt.le.trans hq.2.1.le)⟩
    have hRext_vol : 0 < volume Rext := by
      let Φ : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
      have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
      have hm : MeasurableSet (Ioo (xm - δ) (xm + δ) ×ˢ Ioo ylo yhi) :=
        measurableSet_Ioo.prod measurableSet_Ioo
      change 0 < volume (Φ ⁻¹' (Ioo (xm - δ) (xm + δ) ×ˢ Ioo ylo yhi))
      rw [hΦ.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioo]
      have hy_pos : 0 < yhi - ylo := by dsimp only [ylo, yhi]; linarith
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne'
        (ENNReal.ofReal_pos.2 hy_pos).ne'
    obtain ⟨RK, hRK⟩ :=
      (isBounded_withLp_rect (a := a) (b := b) (c := -M - 1) (d := M + ε + 1)).subset_ball
        (0 : WithLp 2 (ℝ × ℝ))
    obtain ⟨RR, hRR⟩ :=
      (isBounded_withLp_rect (a := xm - δ) (b := xm + δ) (c := ylo) (d := yhi)).subset_ball
        (0 : WithLp 2 (ℝ × ℝ))
    let D : ℝ := max RK 1 + max RR 1
    have hD : 0 < D := by positivity
    have hnl_lb : ENNReal.ofReal (D ^ (-(2 + s))) * volume A * volume Rext ≤
        nonlocalInteraction s A Rext := by
      rw [nonlocalInteraction_def]
      simp_rw [finrank_withLp2', Nat.cast_ofNat]
      have hpt : ∀ q ∈ Rext, ENNReal.ofReal (D ^ (-(2 + s))) * volume A ≤
          ∫⁻ p in A, (ENNReal.ofReal ‖p - q‖)⁻¹ ^ (2 + s) := by
        intro q hq
        rw [← setLIntegral_const]
        refine setLIntegral_mono_ae' (measurableSet_subgraph' hu₁_meas |>.diff
          (measurableSet_subgraph' (hu₂_meas.add measurable_const))) (ae_of_all _ fun p hp ↦ ?_)
        have hne : p ≠ q := fun heq ↦ by
          have hp1 := (hA_K hp).1.1
          have hq1 := hq.1.2
          have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
          dsimp only [xm] at hq1
          rw [heq] at hp1
          linarith
        have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hle : ‖p - q‖ ≤ D := by
          have hpK : ‖p‖ < RK := mem_ball_zero_iff.mp (hRK (hA_K hp))
          have hqR : ‖q‖ < RR := mem_ball_zero_iff.mp (hRR hq)
          exact (norm_sub_le p q).trans (by linarith [le_max_left RK 1, le_max_left RR 1])
        rw [inv_ofReal_rpow_eq_ofReal_neg' hpos]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith))
      calc
        ENNReal.ofReal (D ^ (-(2 + s))) * volume A * volume Rext
            = ∫⁻ _ in Rext, ENNReal.ofReal (D ^ (-(2 + s))) * volume A := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ q in Rext, ∫⁻ p in A, (ENNReal.ofReal ‖p - q‖)⁻¹ ^ (2 + s) :=
              setLIntegral_mono' isOpen_withLp_rect.measurableSet hpt
    have hprod_zero : ENNReal.ofReal (D ^ (-(2 + s))) * volume A * volume Rext = 0 :=
      le_antisymm (hnl_lb.trans ((nonlocalInteraction_mono Subset.rfl hRext_sub).trans hzero.le))
        bot_le
    have hc_ne : ENNReal.ofReal (D ^ (-(2 + s))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hD _)).ne'
    have hvolA_zero : volume A = 0 := by
      rcases mul_eq_zero.mp hprod_zero with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact False.elim (hc_ne h1a)
        · exact h1b
      · exact False.elim (hRext_vol.ne' h2)
    intro x
    by_cases hx : x ∈ Ioo a b
    · by_contra hgt
      push Not at hgt
      have hdiff_pos : 0 < (u₁ x - u₂ε x) / 3 := by dsimp only [u₂ε]; linarith
      obtain ⟨η₁, hη₁, hc₁⟩ := Metric.continuousWithinAt_iff.mp
        (hu₁_cont x hx) ((u₁ x - u₂ε x) / 3) hdiff_pos
      obtain ⟨η₂, hη₂, hc₂⟩ := Metric.continuousWithinAt_iff.mp
        ((hu₂_cont.add (continuousOn_const (c := ε))) x hx) ((u₁ x - u₂ε x) / 3) hdiff_pos
      let η : ℝ := min (min η₁ η₂) (min (x - a) (b - x))
      have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
      let y₀ : ℝ := u₂ε x + (u₁ x - u₂ε x) / 3
      let y₁ : ℝ := u₁ x - (u₁ x - u₂ε x) / 3
      let B₀ : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (Ioo (x - η) (x + η) ×ˢ Ioo y₀ y₁)
      have hB₀_sub : B₀ ⊆ A := by
        intro p hp
        have hp_Ioo : (WithLp.ofLp p).1 ∈ Ioo a b := by
          have h1 := hp.1.1
          have h2 := hp.1.2
          dsimp only [η] at h1 h2
          exact ⟨by linarith [min_le_left (x - a) (b - x),
                min_le_right (min η₁ η₂) (min (x - a) (b - x))],
            by linarith [min_le_right (x - a) (b - x),
                min_le_right (min η₁ η₂) (min (x - a) (b - x))]⟩
        have hdx : dist (WithLp.ofLp p).1 x < η := abs_lt.mpr
          ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        have hd₁ := hc₁ hp_Ioo (hdx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hd₂ := hc₂ hp_Ioo (hdx.trans_le ((min_le_right _ _).trans' (min_le_left _ _)))
        rw [Real.dist_eq] at hd₁ hd₂
        simp only [Pi.add_apply] at hd₂
        have hy1_lt : y₁ < u₁ (WithLp.ofLp p).1 := by
          dsimp only [y₁]; linarith [(abs_lt.mp hd₁).1]
        have hu2_le : u₂ε (WithLp.ofLp p).1 ≤ y₀ := by
          change u₂ (WithLp.ofLp p).1 + ε ≤ y₀
          dsimp only [y₀, u₂ε]; linarith [(abs_lt.mp hd₂).2]
        exact ⟨hp.2.2.trans hy1_lt, not_lt.mpr (hu2_le.trans hp.2.1.le)⟩
      have hB₀_pos : 0 < volume B₀ := by
        let Φ : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
        have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
        have hm : MeasurableSet (Ioo (x - η) (x + η) ×ˢ Ioo y₀ y₁) :=
          measurableSet_Ioo.prod measurableSet_Ioo
        change 0 < volume (Φ ⁻¹' (Ioo (x - η) (x + η) ×ˢ Ioo y₀ y₁))
        rw [hΦ.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioo, Real.volume_Ioo]
        have hy_pos : 0 < y₁ - y₀ := by dsimp only [y₀, y₁]; linarith
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne'
          (ENNReal.ofReal_pos.2 hy_pos).ne'
      have hzero_B₀ := measure_mono_null hB₀_sub hvolA_zero
      exact hB₀_pos.ne' hzero_B₀
    · rw [hagree₁ _ hx, hagree₂ _ hx]
      linarith [hw_le x]
  intro x
  exact le_of_forall_pos_lt_add fun ε hε ↦ (h_eps (ε / 2) (half_pos hε) x).trans_lt (by linarith)

end BoundsAndComparison

end MeasureTheory

end
