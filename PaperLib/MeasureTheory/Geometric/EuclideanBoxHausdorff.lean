module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Box Volume and One-Dimensional Hausdorff Measure

Under standard Lean axioms, this module establishes exact Lebesgue volume formulas for coordinate
boxes in `EuclideanSpace ℝ (Fin 2)` and one-dimensional Euclidean Hausdorff measure `μHE[1]`
identities for singletons, homotheties, axis-aligned segments, and open-box boundaries:

1. **Product and open-box Lebesgue volume**: `MeasureTheory.volume_coord_box_euc2` and
   `MeasureTheory.volume_open_box_euc2`.
2. **Singleton nullity and homothety scaling**:
   `MeasureTheory.euclideanHausdorffMeasure_one_singleton` and
   `MeasureTheory.euclideanHausdorffMeasure_homothety`.
3. **Axis-aligned segments and open-box perimeter**:
   `MeasureTheory.euclideanHausdorffMeasure_one_segment_axis` and
   `MeasureTheory.euclideanHausdorffMeasure_one_frontier_open_box`.

## Main declarations

* `MeasureTheory.volume_coord_box_euc2`, `MeasureTheory.volume_open_box_euc2`.
* `MeasureTheory.euclideanHausdorffMeasure_one_singleton`,
  `MeasureTheory.euclideanHausdorffMeasure_homothety`.
* `MeasureTheory.euclideanHausdorffMeasure_one_segment_axis`,
  `MeasureTheory.euclideanHausdorffMeasure_one_frontier_open_box`.
-/

public section

namespace MeasureTheory

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Pointwise Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def vec2 (x y : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma vec2_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := rfl

@[simp]
private lemma vec2_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := rfl

/-- Product Lebesgue volume of an axis-aligned measurable box in `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_coord_box_euc2 (s₀ s₁ : Set ℝ) (hs₀ : MeasurableSet s₀)
    (hs₁ : MeasurableSet s₁) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x | x.ofLp 0 ∈ s₀ ∧ x.ofLp 1 ∈ s₁} =
      volume s₀ * volume s₁ := by
  let rect : Set (Fin 2 → ℝ) := univ.pi fun i ↦ if i = 0 then s₀ else s₁
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
      {x : Euc 2 | x.ofLp 0 ∈ s₀ ∧ x.ofLp 1 ∈ s₁} := by
    ext x
    simp [rect, Fin.forall_fin_two]
  have hm : MeasurableSet rect := MeasurableSet.univ_pi fun i ↦ by split_ifs <;> assumption
  rw [← hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
  rw [Measure.pi_pi]
  simp [Fin.prod_univ_two]

/-- Lebesgue volume of an open coordinate box `(a₀, b₀) × (a₁, b₁)` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_open_box_euc2 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {x | x.ofLp 0 ∈ Set.Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Set.Ioo a₁ b₁} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  have h0_nn : 0 ≤ b₀ - a₀ := sub_nonneg.mpr h₀
  have h1_nn : 0 ≤ b₁ - a₁ := sub_nonneg.mpr h₁
  rw [volume_coord_box_euc2 _ _ measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo,
    Real.volume_Ioo, ENNReal.ofReal_eq_coe_nnreal h0_nn, ENNReal.ofReal_eq_coe_nnreal h1_nn,
    ← ENNReal.coe_mul, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg h0_nn h1_nn)]
  congr 1

/-- Every singleton in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) has zero one-dimensional Euclidean
Hausdorff measure. -/
theorem euclideanHausdorffMeasure_one_singleton {d : ℕ} [NeZero d]
    (p : EuclideanSpace ℝ (Fin d)) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) {p} = 0 := by
  let ι : ℝ → Euc d := fun t ↦ p + EuclideanSpace.single (0 : Fin d) t
  have hiso : Isometry ι := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq]
    simp only [ι, add_sub_add_left_eq_sub, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
  have himg : {p} = ι '' Set.Icc (0 : ℝ) 0 := by
    ext x
    simp only [mem_singleton_iff, mem_image, mem_Icc]
    refine ⟨fun h ↦ ⟨0, ⟨le_rfl, le_rfl⟩, ?_⟩, fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
    · ext i
      simp [ι, h]
    · have ht : t = 0 := le_antisymm ht1 ht0
      subst ht
      ext i
      simp [ι, ← htx]
  rw [himg, hiso.euclideanHausdorffMeasure_image,
    show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc, sub_self,
    ENNReal.ofReal_zero]

/-- Scaling law for `k`-dimensional Euclidean Hausdorff measure under positive homotheties
`x ↦ p₀ + c • x` in `EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanHausdorffMeasure_homothety {d : ℕ} (k : ℕ)
    {p₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    (μHE[k] : Measure (EuclideanSpace ℝ (Fin d))) ((fun x ↦ p₀ + c • x) '' S) =
      ENNReal.ofReal (c ^ k) * (μHE[k] : Measure (EuclideanSpace ℝ (Fin d))) S := by
  have himg : (fun x ↦ p₀ + c • x) '' S = (fun x ↦ p₀ + x) '' (c • S) := by
    ext y
    simp only [mem_image, mem_smul_set]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩, hy⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩⟩
  rw [himg, (isometry_add_left p₀).euclideanHausdorffMeasure_image,
    Measure.euclideanHausdorffMeasure_smul₀ k hc.ne' S, ENNReal.smul_def, smul_eq_mul]
  congr 1
  rw [← Real.toNNReal_eq_nnNorm_of_nonneg hc.le, ← Real.toNNReal_pow hc.le k]
  rfl

/-- One-dimensional Euclidean Hausdorff measure of a closed axis-aligned segment of length `b - a`
(`a ≤ b`) in `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanHausdorffMeasure_one_segment_axis {a b c : ℝ} (hab : a ≤ b)
    (isVert : Bool) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (if isVert then {x | x.ofLp 0 = c ∧ x.ofLp 1 ∈ Set.Icc a b}
        else {x | x.ofLp 0 ∈ Set.Icc a b ∧ x.ofLp 1 = c}) =
      ENNReal.ofReal (b - a) := by
  let ι : ℝ → Euc 2 := fun t ↦ if isVert then vec2 c t else vec2 t c
  have hiso : Isometry ι := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq]
    cases isVert <;>
      simp only [ι, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_two, WithLp.ofLp_sub,
        Pi.sub_apply, vec2_zero, vec2_one, sub_self, Real.norm_eq_abs, sq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] <;>
      exact Real.sqrt_sq_eq_abs (s - t)
  have himg : (if isVert then {x : Euc 2 | x.ofLp 0 = c ∧ x.ofLp 1 ∈ Set.Icc a b}
      else {x : Euc 2 | x.ofLp 0 ∈ Set.Icc a b ∧ x.ofLp 1 = c}) = ι '' Set.Icc a b := by
    ext x
    cases isVert
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_image, mem_Icc, ι]
      refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨x.ofLp 0, hx0, ?_⟩, fun ⟨t, ht, htx⟩ ↦ ?_⟩
      · ext k
        fin_cases k <;> simp [hx1]
      · simp [← htx, ht]
    · simp only [↓reduceIte, mem_ofPred_eq, mem_image, mem_Icc, ι]
      refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨x.ofLp 1, hx1, ?_⟩, fun ⟨t, ht, htx⟩ ↦ ?_⟩
      · ext k
        fin_cases k <;> simp [hx0]
      · simp [← htx, ht]
  rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hab), himg,
    hiso.euclideanHausdorffMeasure_image,
    show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hab)]

private lemma frontier_open_box_euc2 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    frontier {x : Euc 2 | x.ofLp 0 ∈ Set.Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Set.Ioo a₁ b₁} =
      ({x : Euc 2 | x.ofLp 0 ∈ Set.Icc a₀ b₀ ∧ x.ofLp 1 = a₁} ∪
       {x : Euc 2 | x.ofLp 0 ∈ Set.Icc a₀ b₀ ∧ x.ofLp 1 = b₁}) ∪
      ({x : Euc 2 | x.ofLp 0 = a₀ ∧ x.ofLp 1 ∈ Set.Icc a₁ b₁} ∪
       {x : Euc 2 | x.ofLp 0 = b₀ ∧ x.ofLp 1 ∈ Set.Icc a₁ b₁}) := by
  let φ : Euc 2 ≃ₜ ℝ × ℝ :=
    { toFun := fun x ↦ (x.ofLp 0, x.ofLp 1)
      invFun := fun p ↦ vec2 p.1 p.2
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      continuous_toFun :=
        (PiLp.continuous_apply 2 _ (0 : Fin 2)).prodMk
          (PiLp.continuous_apply 2 _ (1 : Fin 2))
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd) }
  have hpre : {x : Euc 2 | x.ofLp 0 ∈ Set.Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Set.Ioo a₁ b₁} =
      φ ⁻¹' (Set.Ioo a₀ b₀ ×ˢ Set.Ioo a₁ b₁) := rfl
  rw [hpre, ← φ.preimage_frontier, frontier_prod_eq, closure_Ioo h₀.ne, frontier_Ioo h₀,
    closure_Ioo h₁.ne, frontier_Ioo h₁]
  ext x
  simp only [φ, mem_preimage, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  tauto

private lemma measurableSet_horiz_segment (a b c : ℝ) :
    MeasurableSet {x : Euc 2 | x.ofLp 0 ∈ Set.Icc a b ∧ x.ofLp 1 = c} :=
  ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))).measurableSet

private lemma measurableSet_vert_segment (a b c : ℝ) :
    MeasurableSet {x : Euc 2 | x.ofLp 0 = c ∧ x.ofLp 1 ∈ Set.Icc a b} :=
  ((isClosed_singleton.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))).measurableSet

/-- One-dimensional Euclidean Hausdorff measure of the topological boundary `frontier` of a
nonempty open coordinate box `(a₀, b₀) × (a₁, b₁)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanHausdorffMeasure_one_frontier_open_box {a₀ b₀ a₁ b₁ : ℝ}
    (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (frontier {x | x.ofLp 0 ∈ Set.Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Set.Ioo a₁ b₁}) =
      ENNReal.ofReal (2 * ((b₀ - a₀) + (b₁ - a₁))) := by
  let bot : Set (Euc 2) := {x | x.ofLp 0 ∈ Set.Icc a₀ b₀ ∧ x.ofLp 1 = a₁}
  let top : Set (Euc 2) := {x | x.ofLp 0 ∈ Set.Icc a₀ b₀ ∧ x.ofLp 1 = b₁}
  let left : Set (Euc 2) := {x | x.ofLp 0 = a₀ ∧ x.ofLp 1 ∈ Set.Icc a₁ b₁}
  let right : Set (Euc 2) := {x | x.ofLp 0 = b₀ ∧ x.ofLp 1 ∈ Set.Icc a₁ b₁}
  have hbot : (μHE[1] : Measure (Euc 2)) bot = ENNReal.ofReal (b₀ - a₀) := by
    simpa [bot] using euclideanHausdorffMeasure_one_segment_axis (c := a₁) h₀.le false
  have htop : (μHE[1] : Measure (Euc 2)) top = ENNReal.ofReal (b₀ - a₀) := by
    simpa [top] using euclideanHausdorffMeasure_one_segment_axis (c := b₁) h₀.le false
  have hleft : (μHE[1] : Measure (Euc 2)) left = ENNReal.ofReal (b₁ - a₁) := by
    simpa [left] using euclideanHausdorffMeasure_one_segment_axis (c := a₀) h₁.le true
  have hright : (μHE[1] : Measure (Euc 2)) right = ENNReal.ofReal (b₁ - a₁) := by
    simpa [right] using euclideanHausdorffMeasure_one_segment_axis (c := b₀) h₁.le true
  have hbt : AEDisjoint (μHE[1] : Measure (Euc 2)) bot top := by
    rw [AEDisjoint, show bot ∩ top = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ h₁.ne (hx1.2.symm.trans hx2.2)]
    simp
  have hlr : AEDisjoint (μHE[1] : Measure (Euc 2)) left right := by
    rw [AEDisjoint, show left ∩ right = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ h₀.ne (hx1.1.symm.trans hx2.1)]
    simp
  have hcorners : (μHE[1] : Measure (Euc 2))
      ({vec2 a₀ a₁, vec2 a₀ b₁, vec2 b₀ a₁, vec2 b₀ b₁} : Set (Euc 2)) = 0 :=
    measure_union_null (euclideanHausdorffMeasure_one_singleton _)
      (measure_union_null (euclideanHausdorffMeasure_one_singleton _)
        (measure_union_null (euclideanHausdorffMeasure_one_singleton _)
          (euclideanHausdorffMeasure_one_singleton _)))
  have hbtlr : AEDisjoint (μHE[1] : Measure (Euc 2)) (bot ∪ top) (left ∪ right) := by
    refine measure_mono_null (fun x ⟨hxbt, hxlr⟩ ↦ ?_) hcorners
    have hx0 : x.ofLp 0 = a₀ ∨ x.ofLp 0 = b₀ := hxlr.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
    have hx1 : x.ofLp 1 = a₁ ∨ x.ofLp 1 = b₁ := hxbt.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
    · left; ext k; fin_cases k <;> simp [h0, h1]
    · right; left; ext k; fin_cases k <;> simp [h0, h1]
    · right; right; left; ext k; fin_cases k <;> simp [h0, h1]
    · right; right; right; ext k; fin_cases k <;> simp [h0, h1]
  have hm_top : NullMeasurableSet top (μHE[1] : Measure (Euc 2)) :=
    (measurableSet_horiz_segment a₀ b₀ b₁).nullMeasurableSet
  have hm_right : NullMeasurableSet right (μHE[1] : Measure (Euc 2)) :=
    (measurableSet_vert_segment a₁ b₁ b₀).nullMeasurableSet
  have hm_lr : NullMeasurableSet (left ∪ right) (μHE[1] : Measure (Euc 2)) :=
    ((measurableSet_vert_segment a₁ b₁ a₀).union
      (measurableSet_vert_segment a₁ b₁ b₀)).nullMeasurableSet
  rw [frontier_open_box_euc2 h₀ h₁]
  change (μHE[1] : Measure (Euc 2)) ((bot ∪ top) ∪ (left ∪ right)) = _
  rw [measure_union₀ hm_lr hbtlr, measure_union₀ hm_top hbt, measure_union₀ hm_right hlr,
    hbot, htop, hleft, hright,
    ← ENNReal.ofReal_add (sub_nonneg.mpr h₀.le) (sub_nonneg.mpr h₀.le),
    ← ENNReal.ofReal_add (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₁.le),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf

end MeasureTheory
