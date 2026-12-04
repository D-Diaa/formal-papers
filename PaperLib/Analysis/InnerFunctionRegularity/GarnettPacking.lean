module

public import PaperLib.Analysis.InnerFunctionRegularity.DyadicBoxGrid

import PaperLib.Analysis.InnerFunctionRegularity.GarnettDichotomy
import PaperLib.Analysis.InnerFunctionRegularity.PolarGreenEnergy
import PaperLib.Analysis.InnerFunctionRegularity.PolarOscillation
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Garnett Stopping-Time Coloring and Dyadic Carleson Packing

Formalizes the oscillation and stopping-time coloring predicates on `Complex.GarnettDyadicBox`,
the modulus transition bounds on top halves, the oscillation-heavy Carleson packing theorem
`Complex.garnettOsc_width_sum_le`, and the full Carleson packing theorem
`Complex.garnettPacking_width_sum_le` under standard Lean axioms.

## Main declarations

- `Complex.garnettDyadicOsc`, `Complex.garnettDyadicInAt`, `Complex.garnettDyadicIn`,
  `Complex.isGarnettTransBox`
- `Complex.garnettDyadicIn_true_norm_lt`, `Complex.garnettDyadicIn_false_norm_gt`,
  `Complex.garnettDyadicIn_flip_true_norm_le`, `Complex.garnettDyadicIn_flip_false_norm_ge`
- `Complex.garnettOsc_width_sum_le`
- `Complex.garnettPacking_width_sum_le`
-/

public section

namespace Complex

open MeasureTheory Metric Real Set Filter Topology
open scoped ENNReal

/-! ### 1. Oscillation, Stopping-Time Coloring, and Transition Predicates -/

/-- A dyadic box `b` is oscillation-heavy for `f` at scale `ε` if `‖f‖` varies by at least
`ε / 16` on `b.topHalf`. -/
@[expose] def garnettDyadicOsc (f : ℂ → ℂ) (ε : ℝ) (b : GarnettDyadicBox) : Prop :=
  ∃ z₁ ∈ b.topHalf, ∃ z₂ ∈ b.topHalf, ε / 16 ≤ |‖f z₁‖ - ‖f z₂‖|

lemma garnettDyadicOsc_def (f : ℂ → ℂ) (ε : ℝ) (b : GarnettDyadicBox) :
    garnettDyadicOsc f ε b ↔
      ∃ z₁ ∈ b.topHalf, ∃ z₂ ∈ b.topHalf, ε / 16 ≤ |‖f z₁‖ - ‖f z₂‖| := Iff.rfl

@[simp]
lemma garnettDyadicOsc_iff {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox} :
    garnettDyadicOsc f ε b ↔
      ∃ z₁ ∈ b.topHalf, ∃ z₂ ∈ b.topHalf, ε / 16 ≤ |‖f z₁‖ - ‖f z₂‖| := Iff.rfl

/-- Recursive stopping-time coloring `garnettDyadicInAt` at depth `d` and index `m`. -/
@[expose] noncomputable def garnettDyadicInAt (f : ℂ → ℂ) (ε : ℝ) :
    ∀ d m : ℕ, m < 32 * 2 ^ d → Bool
  | 0, m, hm =>
    let _ := Classical.propDecidable
    let b : GarnettDyadicBox := ⟨0, m, hm⟩
    if garnettDyadicOsc f ε b then false
    else if ‖f b.center‖ ≤ 3 * ε / 16 then true
    else if 9 * ε / 16 ≤ ‖f b.center‖ then false
    else false
  | d' + 1, m, hm =>
    let _ := Classical.propDecidable
    let b : GarnettDyadicBox := ⟨d' + 1, m, hm⟩
    if garnettDyadicOsc f ε b then false
    else if ‖f b.center‖ ≤ 3 * ε / 16 then true
    else if 9 * ε / 16 ≤ ‖f b.center‖ then false
    else
      let p := b.parent (Nat.zero_lt_succ d')
      if garnettDyadicOsc f ε p then false else garnettDyadicInAt f ε d' p.idx p.idx_lt

/-- Stopping-time sublevel coloring `garnettDyadicIn f ε b : Bool` on a dyadic box `b`. -/
@[expose] noncomputable def garnettDyadicIn (f : ℂ → ℂ) (ε : ℝ) (b : GarnettDyadicBox) : Bool :=
  garnettDyadicInAt f ε b.depth b.idx b.idx_lt

lemma garnettDyadicIn_def (f : ℂ → ℂ) (ε : ℝ) (b : GarnettDyadicBox) :
    garnettDyadicIn f ε b = garnettDyadicInAt f ε b.depth b.idx b.idx_lt := rfl

lemma garnettDyadicIn_of_osc {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hosc : garnettDyadicOsc f ε b) : garnettDyadicIn f ε b = false := by
  rcases b with ⟨_ | d', m, hm⟩ <;>
    simp only [garnettDyadicIn, garnettDyadicInAt] <;>
    rw [ite_eq_left hosc]

lemma garnettDyadicIn_of_le {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hnosc : ¬ garnettDyadicOsc f ε b) (hle : ‖f b.center‖ ≤ 3 * ε / 16) :
    garnettDyadicIn f ε b = true := by
  rcases b with ⟨_ | d', m, hm⟩ <;>
    simp only [garnettDyadicIn, garnettDyadicInAt] <;>
    rw [ite_eq_right hnosc, ite_eq_left hle]

lemma garnettDyadicIn_of_ge {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hnosc : ¬ garnettDyadicOsc f ε b) (hgt : 3 * ε / 16 < ‖f b.center‖)
    (hge : 9 * ε / 16 ≤ ‖f b.center‖) :
    garnettDyadicIn f ε b = false := by
  rcases b with ⟨_ | d', m, hm⟩ <;>
    simp only [garnettDyadicIn, garnettDyadicInAt] <;>
    rw [ite_eq_right hnosc, ite_eq_right hgt.not_ge, ite_eq_left hge]

lemma garnettDyadicIn_zero_of_gt {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hb : b.depth = 0) (hgt : 3 * ε / 16 < ‖f b.center‖) :
    garnettDyadicIn f ε b = false := by
  rcases b with ⟨_ | d', m, hm⟩
  · by_cases hosc : garnettDyadicOsc f ε ⟨0, m, hm⟩
    · exact garnettDyadicIn_of_osc hosc
    · simp only [garnettDyadicIn, garnettDyadicInAt]
      rw [ite_eq_right hosc, ite_eq_right hgt.not_ge]
      split_ifs <;> rfl
  · simp at hb

lemma garnettDyadicIn_pos_of_parent_osc {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hb : 0 < b.depth) (hnosc : ¬ garnettDyadicOsc f ε b)
    (hgt : 3 * ε / 16 < ‖f b.center‖) (hlt : ‖f b.center‖ < 9 * ε / 16)
    (hposc : garnettDyadicOsc f ε (b.parent hb)) :
    garnettDyadicIn f ε b = false := by
  rcases b with ⟨_ | d', m, hm⟩
  · exact absurd hb (Nat.lt_irrefl 0)
  · simp only [garnettDyadicIn, garnettDyadicInAt]
    rw [ite_eq_right hnosc, ite_eq_right hgt.not_ge, ite_eq_right hlt.not_ge]
    exact ite_eq_left hposc

lemma garnettDyadicIn_pos_of_parent_not_osc {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hb : 0 < b.depth) (hnosc : ¬ garnettDyadicOsc f ε b)
    (hgt : 3 * ε / 16 < ‖f b.center‖) (hlt : ‖f b.center‖ < 9 * ε / 16)
    (hpnosc : ¬ garnettDyadicOsc f ε (b.parent hb)) :
    garnettDyadicIn f ε b = garnettDyadicIn f ε (b.parent hb) := by
  rcases b with ⟨_ | d', m, hm⟩
  · exact absurd hb (Nat.lt_irrefl 0)
  · simp only [garnettDyadicIn, garnettDyadicInAt]
    rw [ite_eq_right hnosc, ite_eq_right hgt.not_ge, ite_eq_right hlt.not_ge,
      ite_eq_right hpnosc]
    rfl

/-- Transition box predicate: `b` has positive depth, is non-oscillatory, and either its parent
is oscillatory or `b` and its parent have opposite stopping-time colors. -/
@[expose] def isGarnettTransBox (f : ℂ → ℂ) (ε : ℝ) (b : GarnettDyadicBox) : Prop :=
  ∃ hb : 0 < b.depth, ¬ garnettDyadicOsc f ε b ∧
    (garnettDyadicOsc f ε (b.parent hb) ∨ garnettDyadicIn f ε b ≠ garnettDyadicIn f ε (b.parent hb))

lemma isGarnettTransBox_def (f : ℂ → ℂ) (ε : ℝ) (b : GarnettDyadicBox) :
    isGarnettTransBox f ε b ↔
      ∃ hb : 0 < b.depth, ¬ garnettDyadicOsc f ε b ∧
        (garnettDyadicOsc f ε (b.parent hb) ∨
          garnettDyadicIn f ε b ≠ garnettDyadicIn f ε (b.parent hb)) := Iff.rfl

@[simp]
lemma isGarnettTransBox_iff {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox} :
    isGarnettTransBox f ε b ↔
      ∃ hb : 0 < b.depth, ¬ garnettDyadicOsc f ε b ∧
        (garnettDyadicOsc f ε (b.parent hb) ∨
          garnettDyadicIn f ε b ≠ garnettDyadicIn f ε (b.parent hb)) := Iff.rfl

/-! ### 2. Modulus and Transition Bounds on Top Halves -/

private lemma norm_sub_center_lt_of_not_osc {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hnosc : ¬ garnettDyadicOsc f ε b) {z : ℂ} (hz : z ∈ b.topHalf) :
    |‖f z‖ - ‖f b.center‖| < ε / 16 := by
  by_contra! hge
  exact hnosc ⟨z, hz, b.center, b.center_mem_topHalf, hge⟩

/-- If `b` is non-oscillatory and colored `true`, then `‖f z‖ < 5 * ε / 8` on `b.topHalf`. -/
lemma garnettDyadicIn_true_norm_lt {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hnosc : ¬ garnettDyadicOsc f ε b) (hin : garnettDyadicIn f ε b = true) (_hε : 0 < ε) :
    ∀ z ∈ b.topHalf, ‖f z‖ < 5 * ε / 8 := by
  have hctr : ‖f b.center‖ < 9 * ε / 16 := by
    by_contra! hge
    have hgt : 3 * ε / 16 < ‖f b.center‖ := by linarith
    have hfalse := garnettDyadicIn_of_ge hnosc hgt hge
    rw [hin] at hfalse
    exact Bool.noConfusion hfalse
  intro z hz
  have hdiff := (abs_lt.mp (norm_sub_center_lt_of_not_osc hnosc hz)).2
  linarith

/-- If `b` is non-oscillatory and colored `false`, then `ε / 8 < ‖f z‖` on `b.topHalf`. -/
lemma garnettDyadicIn_false_norm_gt {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hnosc : ¬ garnettDyadicOsc f ε b) (hin : garnettDyadicIn f ε b = false) (_hε : 0 < ε) :
    ∀ z ∈ b.topHalf, ε / 8 < ‖f z‖ := by
  have hctr : 3 * ε / 16 < ‖f b.center‖ := by
    by_contra! hle
    have htrue := garnettDyadicIn_of_le hnosc hle
    rw [hin] at htrue
    exact Bool.noConfusion htrue
  intro z hz
  have hdiff := (abs_lt.mp (norm_sub_center_lt_of_not_osc hnosc hz)).1
  linarith

/-- At a non-oscillatory `false → true` parent-to-child flip, `‖f z‖ ≤ ε / 4` on `b.topHalf`. -/
lemma garnettDyadicIn_flip_true_norm_le {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hb : 0 < b.depth) (hnosc : ¬ garnettDyadicOsc f ε b)
    (hpnosc : ¬ garnettDyadicOsc f ε (b.parent hb))
    (hpin : garnettDyadicIn f ε (b.parent hb) = false)
    (hin : garnettDyadicIn f ε b = true) :
    ∀ z ∈ b.topHalf, ‖f z‖ ≤ ε / 4 := by
  have hctr : ‖f b.center‖ ≤ 3 * ε / 16 := by
    by_contra! hgt
    have hfalse : garnettDyadicIn f ε b = false := by
      by_cases hge : 9 * ε / 16 ≤ ‖f b.center‖
      · exact garnettDyadicIn_of_ge hnosc hgt hge
      · exact (garnettDyadicIn_pos_of_parent_not_osc hb hnosc hgt (not_le.mp hge) hpnosc).trans
          hpin
    rw [hin] at hfalse
    exact Bool.noConfusion hfalse
  intro z hz
  have hdiff := (abs_lt.mp (norm_sub_center_lt_of_not_osc hnosc hz)).2
  linarith

/-- At a non-oscillatory `true → false` parent-to-child flip, `ε / 2 ≤ ‖f z‖` on `b.topHalf`. -/
lemma garnettDyadicIn_flip_false_norm_ge {f : ℂ → ℂ} {ε : ℝ} {b : GarnettDyadicBox}
    (hb : 0 < b.depth) (hnosc : ¬ garnettDyadicOsc f ε b)
    (hpnosc : ¬ garnettDyadicOsc f ε (b.parent hb))
    (hpin : garnettDyadicIn f ε (b.parent hb) = true)
    (hin : garnettDyadicIn f ε b = false) :
    ∀ z ∈ b.topHalf, ε / 2 ≤ ‖f z‖ := by
  have hctr : 9 * ε / 16 ≤ ‖f b.center‖ := by
    by_contra! hlt
    have htrue : garnettDyadicIn f ε b = true := by
      by_cases hle : ‖f b.center‖ ≤ 3 * ε / 16
      · exact garnettDyadicIn_of_le hnosc hle
      · exact (garnettDyadicIn_pos_of_parent_not_osc hb hnosc (not_le.mp hle) hlt hpnosc).trans
          hpin
    rw [hin] at htrue
    exact Bool.noConfusion htrue
  intro z hz
  have hdiff := (abs_lt.mp (norm_sub_center_lt_of_not_osc hnosc hz)).1
  linarith

/-! ### 3. Bounded-Overlap Integrals and Oscillation-Heavy Packing -/

private lemma measurable_open_indicator_of_continuousOn {s : Set ℂ} {g : ℂ → ℝ≥0∞}
    (hs : IsOpen s) (hg : ContinuousOn g s) : Measurable (s.indicator g) :=
  measurable_of_isOpen fun u hu ↦ by
    rw [show s.indicator g ⁻¹' u =
        (s ∩ g ⁻¹' u) ∪ (sᶜ ∩ (fun _ : ℂ ↦ (0 : ℝ≥0∞)) ⁻¹' u) by
      ext x; by_cases hx : x ∈ s <;> simp [hx]]
    exact (hg.isOpen_inter_preimage hs hu).measurableSet.union
      (hs.measurableSet.compl.inter (measurable_const hu.measurableSet))

private noncomputable def lpIntegrand (f : ℂ → ℂ) : ℂ → ℝ≥0∞ :=
  (ball (0 : ℂ) 1).indicator fun z ↦ ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2)

private lemma measurable_lpIntegrand {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) : Measurable (lpIntegrand f) := by
  refine measurable_open_indicator_of_continuousOn isOpen_ball
    (ENNReal.continuous_ofReal.comp_continuousOn ?_)
  exact (continuousOn_const.sub continuous_norm.continuousOn).mul
    ((continuous_norm.comp_continuousOn
      ((DifferentiableOn.deriv hf isOpen_ball).continuousOn)).pow 2)

private lemma setLIntegral_lpIntegrand_eq {f : ℂ → ℂ} {s : Set ℂ}
    (hs_meas : MeasurableSet s) (hs : s ⊆ ball (0 : ℂ) 1) :
    (∫⁻ z in s, lpIntegrand f z) =
      ∫⁻ z in s, ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) :=
  setLIntegral_congr_fun hs_meas fun _ hz ↦ Set.indicator_of_mem (hs hz) _

private lemma lintegral_finset_sum_meas {ι : Type*} (F : Finset ι)
    (f : ι → ℂ → ℝ≥0∞) (hf : ∀ i ∈ F, Measurable (f i)) :
    (∫⁻ z, ∑ i ∈ F, f i z) = ∑ i ∈ F, ∫⁻ z, f i z := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert i s his ih =>
    have hfun : (fun z ↦ ∑ j ∈ insert i s, f j z) =
        fun z ↦ f i z + ∑ j ∈ s, f j z := funext fun z ↦ Finset.sum_insert his
    rw [hfun, Finset.sum_insert his,
      lintegral_add_left (hf i (Finset.mem_insert_self _ _)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith [ih]

private lemma finset_sum_lintegral_le_of_overlap {ι : Type*} (F : Finset ι)
    (U : ι → Set ℂ) (V : Set ℂ) (N : ℕ)
    (hU_meas : ∀ i ∈ F, MeasurableSet (U i)) (hV_meas : MeasurableSet V)
    (hUV : ∀ i ∈ F, U i ⊆ V)
    (hcard : ∀ z ∈ V, ∃ B : Finset ι, B.card ≤ N ∧ ∀ i ∈ F, z ∈ U i → i ∈ B)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∑ i ∈ F, ∫⁻ z in U i, g z ≤ (N : ℝ≥0∞) * ∫⁻ z in V, g z := by
  classical
  have hL : ∑ i ∈ F, ∫⁻ z in U i, g z = ∫⁻ z, ∑ i ∈ F, (U i).indicator g z := by
    rw [lintegral_finset_sum_meas F _ fun i hi ↦ hg.indicator (hU_meas i hi)]
    exact Finset.sum_congr rfl fun i hi ↦ (lintegral_indicator (hU_meas i hi) g).symm
  have hR : (N : ℝ≥0∞) * ∫⁻ z in V, g z = ∫⁻ z, (N : ℝ≥0∞) * V.indicator g z := by
    rw [← lintegral_indicator hV_meas, ← lintegral_const_mul _ (hg.indicator hV_meas)]
  rw [hL, hR]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ V
  · rw [Set.indicator_of_mem hz]
    obtain ⟨B, hBcard, hBmem⟩ := hcard z hz
    have hsub_B : F.filter (fun i ↦ z ∈ U i) ⊆ B := fun i hi ↦
      hBmem i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    have hcard_le : (F.filter fun i ↦ z ∈ U i).card ≤ N :=
      (Finset.card_le_card hsub_B).trans hBcard
    have hsum : ∑ i ∈ F, (U i).indicator g z =
        ((F.filter fun i ↦ z ∈ U i).card : ℝ≥0∞) * g z := by
      have hind : ∀ i, (U i).indicator g z = if z ∈ U i then g z else 0 := fun i ↦ by
        by_cases hzi : z ∈ U i <;> simp [hzi]
      simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    gcongr
  · have hzero : ∀ i ∈ F, (U i).indicator g z = 0 := fun i hi ↦
      Set.indicator_of_notMem (fun hzi ↦ hz (hUV i hi hzi)) _
    rw [Finset.sum_eq_zero hzero]
    exact bot_le

private lemma diskHyperbolicNbhd_mono {A B : Set ℂ} (hAB : A ⊆ B) (δ : ℝ) :
    diskHyperbolicNbhd A δ ⊆ diskHyperbolicNbhd B δ :=
  fun _ ⟨hw, z, hz, hρ⟩ ↦ ⟨hw, z, hAB hz, hρ⟩

private lemma finset_sum_lintegral_topHalf_le_mul (a : GarnettDyadicBox)
    (F : Finset GarnettDyadicBox) (hF : ∀ b ∈ F, a.Contains b)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∑ b ∈ F, ∫⁻ z in diskHyperbolicNbhd b.topHalf (1 / 4), g z ≤
      56 * ∫⁻ z in diskHyperbolicNbhd a.square (1 / 4), g z := by
  have ha_meas : MeasurableSet (diskHyperbolicNbhd a.square (1 / 4)) :=
    measurableSet_diskHyperbolicNbhd a.square_subset_ball (1 / 4)
  have hb_meas : ∀ b ∈ F, MeasurableSet (diskHyperbolicNbhd b.topHalf (1 / 4)) := fun b _ ↦
    measurableSet_diskHyperbolicNbhd (b.topHalf_subset_square.trans b.square_subset_ball) (1 / 4)
  have hsub : ∀ b ∈ F,
      diskHyperbolicNbhd b.topHalf (1 / 4) ⊆ diskHyperbolicNbhd a.square (1 / 4) := fun b hb ↦
    diskHyperbolicNbhd_mono
      (b.topHalf_subset_square.trans (GarnettDyadicBox.contains_square_subset (hF b hb))) (1 / 4)
  have hcard : ∀ z ∈ diskHyperbolicNbhd a.square (1 / 4),
      ∃ B : Finset GarnettDyadicBox, B.card ≤ 56 ∧
        ∀ b ∈ F, z ∈ diskHyperbolicNbhd b.topHalf (1 / 4) → b ∈ B := fun z hz ↦ by
    obtain ⟨B, hBcard, hBmem⟩ :=
      garnettDyadicBox_topHalf_boundedOverlap (diskHyperbolicNbhd_subset_ball _ _ hz)
    exact ⟨B, hBcard, fun b _ hzb ↦ hBmem b hzb⟩
  simpa using finset_sum_lintegral_le_of_overlap F
    (fun b ↦ diskHyperbolicNbhd b.topHalf (1 / 4))
    (diskHyperbolicNbhd a.square (1 / 4)) 56 hb_meas ha_meas hsub hcard hg

/-- **Oscillation-heavy dyadic Carleson packing**: for any $\varepsilon \in (0, 1)$, there exists
$C > 0$ depending only on $\varepsilon$ such that for every bounded holomorphic $f$ on $\mathbb{D}$
with $\|f\| \le 1$, every dyadic box $a$, and every finite family $F$ of oscillation-heavy
descendants of $a$, $\sum_{b \in F} b.\mathrm{width} \le C \, a.\mathrm{width}$. -/
theorem garnettOsc_width_sum_le {ε : ℝ} (hε₀ : 0 < ε) (_hε₁ : ε < 1) :
    ∃ C > (0 : ℝ), ∀ {f : ℂ → ℂ},
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) → (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ∀ (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox),
        (∀ b ∈ F, a.Contains b ∧ garnettDyadicOsc f ε b) →
        ∑ b ∈ F, b.width ≤ C * a.width := by
  obtain ⟨C_nbhd, hC_nbhd_pos, hC_nbhd⟩ := diskHyperbolicNbhd_garnettCarlesonSquare_energy_le
  set c_osc : ℝ := Real.pi * ε ^ 2 / 256000
  have hc_osc_pos : 0 < c_osc := by positivity
  refine ⟨56 * C_nbhd / c_osc, by positivity, fun {f} hf hb a F hF ↦ ?_⟩
  have hmeas := measurable_lpIntegrand hf
  have hbox_le : ∀ b ∈ F, ENNReal.ofReal (c_osc * b.width) ≤
      ∫⁻ z in diskHyperbolicNbhd b.topHalf (1 / 4), lpIntegrand f z := fun b hbF ↦ by
    obtain ⟨z₁, hz₁, z₂, hz₂, hosc⟩ := (hF b hbF).2
    have hr_ar : b.radHi - b.radLo ≤ 2 * (1 - b.radHi) := by
      rw [b.radHi_def, b.radLo_def]; linarith [b.width_pos]
    have hθ_ar : b.angleRight - b.angleLeft ≤ 2 * (1 - b.radHi) := by
      rw [b.angleRight_eq_angleLeft_add_width, b.radHi_def]; linarith
    have hθ_le : b.angleLeft ≤ b.angleRight := by
      rw [b.angleRight_eq_angleLeft_add_width]; linarith [b.width_pos]
    have henergy := oscillationEnergy_garnettPolarBox_ge_of_aspectRatio hf b.radLo_pos
      b.radLo_lt_radHi.le b.radHi_lt_one hθ_le
      (by positivity : 0 ≤ ε / 16) (by norm_num : (0 : ℝ) < 2) hr_ar hθ_ar
      (b.topHalf_eq_garnettPolarBox ▸ hz₁) (b.topHalf_eq_garnettPolarBox ▸ hz₂) hosc
    rw [← b.topHalf_eq_garnettPolarBox, b.angleRight_eq_angleLeft_add_width,
      add_sub_cancel_left] at henergy
    have hconst : Real.pi / (125 * (2 : ℝ) ^ 3) * (ε / 16) ^ 2 * b.width = c_osc * b.width := by
      dsimp [c_osc]; ring
    rw [hconst] at henergy
    refine henergy.trans_eq ?_
    exact (setLIntegral_lpIntegrand_eq
      (measurableSet_diskHyperbolicNbhd
        (b.topHalf_subset_square.trans b.square_subset_ball) (1 / 4))
      (diskHyperbolicNbhd_subset_ball _ _)).symm
  have hsum_le : ENNReal.ofReal (c_osc * ∑ b ∈ F, b.width) ≤
      ENNReal.ofReal (56 * C_nbhd * a.width) := by
    calc ENNReal.ofReal (c_osc * ∑ b ∈ F, b.width)
        = ENNReal.ofReal (∑ b ∈ F, c_osc * b.width) := by rw [Finset.mul_sum]
      _ = ∑ b ∈ F, ENNReal.ofReal (c_osc * b.width) :=
          ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg hc_osc_pos.le b.width_pos.le
      _ ≤ ∑ b ∈ F, ∫⁻ z in diskHyperbolicNbhd b.topHalf (1 / 4), lpIntegrand f z :=
          Finset.sum_le_sum hbox_le
      _ ≤ 56 * ∫⁻ z in diskHyperbolicNbhd a.square (1 / 4), lpIntegrand f z :=
          finset_sum_lintegral_topHalf_le_mul a F (fun b hbF ↦ (hF b hbF).1) hmeas
      _ ≤ 56 * ENNReal.ofReal (C_nbhd * a.width) := by
          gcongr
          rw [setLIntegral_lpIntegrand_eq
            (measurableSet_diskHyperbolicNbhd a.square_subset_ball (1 / 4))
            (diskHyperbolicNbhd_subset_ball _ _), a.square_def]
          exact hC_nbhd hf hb a.angleLeft a.width_pos a.width_lt_quarter.le
      _ = ENNReal.ofReal (56 * C_nbhd * a.width) := by
          rw [show (56 : ℝ≥0∞) = ENNReal.ofReal 56 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hreal : c_osc * ∑ b ∈ F, b.width ≤ 56 * C_nbhd * a.width :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) hC_nbhd_pos.le)
      a.width_pos.le)).mp hsum_le
  calc ∑ b ∈ F, b.width ≤ (56 * C_nbhd * a.width) / c_osc := (le_div_iff₀ hc_osc_pos).mpr
        (by linarith)
    _ = (56 * C_nbhd / c_osc) * a.width := by ring

/-! ### 4. Combined Dyadic Carleson Packing Theorem -/

private lemma contains_comparable_of_common_descendant {p₁ p₂ c : GarnettDyadicBox}
    (h₁ : p₁.Contains c) (h₂ : p₂.Contains c) : p₁.Contains p₂ ∨ p₂.Contains p₁ := by
  by_contra! hnot
  have hdisj := GarnettDyadicBox.disjoint_Ioo_of_not_contains hnot.1 hnot.2
  obtain ⟨_, hl₁, hr₁⟩ := GarnettDyadicBox.contains_iff_angle_subset.mp h₁
  obtain ⟨_, hl₂, hr₂⟩ := GarnettDyadicBox.contains_iff_angle_subset.mp h₂
  have hc_lt : c.angleLeft < c.angleRight := by
    rw [c.angleRight_eq_angleLeft_add_width]; linarith [c.width_pos]
  let m : ℝ := (c.angleLeft + c.angleRight) / 2
  have hm₁ : m ∈ Ioo p₁.angleLeft p₁.angleRight :=
    ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm₂ : m ∈ Ioo p₂.angleLeft p₂.angleRight :=
    ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  exact Set.disjoint_left.mp hdisj hm₁ hm₂

private lemma child_width_le_half_of_strict_contains {p q : GarnettDyadicBox}
    (hpq : p.Contains q) (hne : p ≠ q) : q.width ≤ p.width / 2 := by
  have hlt : p.depth < q.depth := lt_of_le_of_ne hpq.1 fun hd ↦ by
    have := hpq.2
    rw [hd, Nat.sub_self, pow_zero, Nat.div_one] at this
    exact hne (GarnettDyadicBox.ext hd this.symm)
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (q.depth - p.depth) := by
    have : 1 ≤ q.depth - p.depth := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (q.depth - p.depth) := pow_le_pow_right₀ one_le_two this
  have hw := GarnettDyadicBox.width_eq_pow_mul p q hpq.1
  nlinarith [q.width_pos]

private lemma mem_children_of_parent {a b : GarnettDyadicBox} (hb : 0 < b.depth)
    (hpar : b.parent hb = a) : b = a.leftChild ∨ b = a.rightChild := by
  subst hpar
  rcases Nat.even_or_odd b.idx with ⟨m, hm⟩ | ⟨m, hm⟩
  · left; apply GarnettDyadicBox.ext <;> simp <;> omega
  · right; apply GarnettDyadicBox.ext <;> simp <;> omega

private lemma exists_stopAncestor_of_mem {T : Finset GarnettDyadicBox}
    {p b : GarnettDyadicBox} (hpb : p.Contains b) (hne : b ≠ p) (hbT : b ∈ T) :
    ∃ q ∈ T, p.Contains q ∧ q ≠ p ∧ q.Contains b ∧
      ∀ r ∈ T, p.Contains r → r ≠ p → r.Contains q → r = q := by
  let S := T.filter fun r ↦ p.Contains r ∧ r ≠ p ∧ r.Contains b
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hbT, hpb, hne, GarnettDyadicBox.contains_refl b⟩
  obtain ⟨q, hqS, hqmin⟩ := Finset.exists_min_image S GarnettDyadicBox.depth ⟨b, hbS⟩
  obtain ⟨hqT, hpq, hqne, hqb⟩ := Finset.mem_filter.mp hqS
  refine ⟨q, hqT, hpq, hqne, hqb, fun r hrT hpr hrne hrq ↦ ?_⟩
  have hrS : r ∈ S := Finset.mem_filter.mpr
    ⟨hrT, hpr, hrne, GarnettDyadicBox.contains_trans hrq hqb⟩
  exact GarnettDyadicBox.contains_antisymm hrq ⟨hqmin r hrS, by
    have hd : q.depth = r.depth := le_antisymm (hqmin r hrS) hrq.1
    have hidx := hrq.2
    simpa [hd] using hidx.symm⟩

private lemma garnettDyadicIn_parent_eq_of_chain {f : ℂ → ℂ} {ε : ℝ}
    {a : GarnettDyadicBox} {D : ℕ} {T : Finset GarnettDyadicBox}
    (hT_def : ∀ b, b ∈ T ↔ b ∈ GarnettDyadicBox.descendantsUpTo a D ∧
      (garnettDyadicOsc f ε b ∨ ∃ hb : 0 < b.depth, ¬ garnettDyadicOsc f ε b ∧
        ¬ garnettDyadicOsc f ε (b.parent hb) ∧
        garnettDyadicIn f ε b ≠ garnettDyadicIn f ε (b.parent hb)))
    {p q : GarnettDyadicBox} (hpT : p ∈ T) (hpnosc : ¬ garnettDyadicOsc f ε p)
    (hpq : p.Contains q) (hqne : q ≠ p) (hqT : q ∈ T)
    (hqmin : ∀ r ∈ T, p.Contains r → r ≠ p → r.Contains q → r = q)
    {hq : 0 < q.depth} :
    garnettDyadicIn f ε (q.parent hq) = garnettDyadicIn f ε p := by
  have ha_p : a.Contains p :=
    (GarnettDyadicBox.mem_descendantsUpTo_iff.mp ((hT_def p).mp hpT).1).2
  have hqD : q.depth ≤ D :=
    (GarnettDyadicBox.mem_descendantsUpTo_iff.mp ((hT_def q).mp hqT).1).1
  have hnot_osc : ∀ r : GarnettDyadicBox, p.Contains r → r.Contains q → r ≠ q →
      ¬ garnettDyadicOsc f ε r := fun r hpr hrq hrne hrosc ↦ by
    by_cases hrp : r = p
    · exact hpnosc (hrp ▸ hrosc)
    · have hrT : r ∈ T := (hT_def r).mpr ⟨GarnettDyadicBox.mem_descendantsUpTo_iff.mpr
        ⟨hrq.1.trans hqD, GarnettDyadicBox.contains_trans ha_p hpr⟩, Or.inl hrosc⟩
      exact hrne (hqmin r hrT hpr hrp hrq)
  have hchain : ∀ k : ℕ, ∀ r : GarnettDyadicBox,
      r.depth - p.depth = k → p.Contains r → r.Contains q → r ≠ q →
      garnettDyadicIn f ε r = garnettDyadicIn f ε p := by
    intro k
    induction k with
    | zero =>
      intro r hk hpr _ _
      have hd : p.depth = r.depth := by have := hpr.1; omega
      have heq : p = r := GarnettDyadicBox.ext hd (by simpa [hd] using hpr.2.symm)
      rw [heq]
    | succ k ih =>
      intro r hk hpr hrq hrne
      have hrp : r ≠ p := fun heq ↦ by subst heq; omega
      have hrpos : 0 < r.depth := by have := hpr.1; omega
      let r' := r.parent hrpos
      have hpr' : p.Contains r' := by
        obtain ⟨hrpos', hmem⟩ := GarnettDyadicBox.contains_parent_of_strict hpr (Ne.symm hrp)
        exact hmem
      have hr'q : r'.Contains q :=
        GarnettDyadicBox.contains_trans (GarnettDyadicBox.parent_contains hrpos) hrq
      have hr'ne : r' ≠ q := fun heq ↦ by
        have h1 : r'.depth < r.depth := by
          have : r'.depth = r.depth - 1 := rfl
          omega
        have h2 := hrq.1
        rw [heq] at h1; omega
      have ih_eq : garnettDyadicIn f ε r' = garnettDyadicIn f ε p :=
        ih r' (by have : r'.depth = r.depth - 1 := rfl; have := hpr.1; omega) hpr' hr'q hr'ne
      have hr_nosc : ¬ garnettDyadicOsc f ε r := hnot_osc r hpr hrq hrne
      have hr'_nosc : ¬ garnettDyadicOsc f ε r' := hnot_osc r' hpr' hr'q hr'ne
      have hr_notT : r ∉ T := fun hrT ↦ hrne (hqmin r hrT hpr hrp hrq)
      have hr_desc : r ∈ GarnettDyadicBox.descendantsUpTo a D :=
        GarnettDyadicBox.mem_descendantsUpTo_iff.mpr
          ⟨hrq.1.trans hqD, GarnettDyadicBox.contains_trans ha_p hpr⟩
      have heq_in : garnettDyadicIn f ε r = garnettDyadicIn f ε r' := by
        by_contra hne_in
        exact hr_notT ((hT_def r).mpr ⟨hr_desc, Or.inr ⟨hrpos, hr_nosc, hr'_nosc, hne_in⟩⟩)
      exact heq_in.trans ih_eq
  have hp_par : p.Contains (q.parent hq) := by
    obtain ⟨_, hmem⟩ := GarnettDyadicBox.contains_parent_of_strict hpq hqne.symm
    exact hmem
  have hpar_q : (q.parent hq).Contains q := GarnettDyadicBox.parent_contains hq
  have hpar_ne : q.parent hq ≠ q := fun heq ↦ by
    have h1 := congrArg GarnettDyadicBox.depth heq
    rw [GarnettDyadicBox.parent_depth] at h1; omega
  exact hchain ((q.parent hq).depth - p.depth) (q.parent hq) rfl hp_par hpar_q hpar_ne

/-- **Combined dyadic Carleson packing theorem**: for any $\varepsilon \in (0, 1)$, there exists
$C > 0$ depending only on $\varepsilon$ such that for every bounded holomorphic $f$ on $\mathbb{D}$
with $\|f\| \le 1$, every dyadic box $a$, and every finite family $F$ of descendants of $a$ that are
either oscillation-heavy or stopping-time transition boxes,
$\sum_{b \in F} b.\mathrm{width} \le C \, a.\mathrm{width}$. -/
theorem garnettPacking_width_sum_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > (0 : ℝ), ∀ {f : ℂ → ℂ},
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) → (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ∀ (a : GarnettDyadicBox) (F : Finset GarnettDyadicBox),
        (∀ b ∈ F, a.Contains b ∧ (garnettDyadicOsc f ε b ∨ isGarnettTransBox f ε b)) →
        ∑ b ∈ F, b.width ≤ C * a.width := by
  obtain ⟨C_osc, hC_osc_pos, hC_osc⟩ := garnettOsc_width_sum_le hε₀ hε₁
  obtain ⟨C_nbhd, hC_nbhd_pos, hC_nbhd⟩ := diskHyperbolicNbhd_garnettCarlesonSquare_energy_le
  obtain ⟨c_down, hc_down_pos, hc_down⟩ := garnett_stopping_dichotomy
  obtain ⟨c_up, hc_up_pos, hc_up⟩ := garnett_stopping_dichotomy_up
  set c_dich : ℝ := min c_down c_up
  have hc_dich_pos : 0 < c_dich := lt_min hc_down_pos hc_up_pos
  set η₀ : ℝ := min (ε ^ 2 / 32) (c_dich * ε ^ 4 / (2 * C_nbhd))
  have hη₀_pos : 0 < η₀ := by positivity
  set C_T : ℝ := C_osc + C_osc / η₀ + 32 / ε ^ 2 + 112 * C_nbhd / (c_dich * ε ^ 4)
  refine ⟨C_osc + (1 + C_osc) + C_T, by positivity, fun {f} hf hb a F hF ↦ ?_⟩
  classical
  let isFlip (b : GarnettDyadicBox) : Prop :=
    ∃ hb : 0 < b.depth, ¬ garnettDyadicOsc f ε b ∧ ¬ garnettDyadicOsc f ε (b.parent hb) ∧
      garnettDyadicIn f ε b ≠ garnettDyadicIn f ε (b.parent hb)
  let F_osc := F.filter fun b ↦ garnettDyadicOsc f ε b
  let F_oscChild := F.filter fun b ↦
    ∃ hb : 0 < b.depth, ¬ garnettDyadicOsc f ε b ∧ garnettDyadicOsc f ε (b.parent hb)
  let F_flip := F.filter isFlip
  have hF_sub : F ⊆ F_osc ∪ F_oscChild ∪ F_flip := fun b hbF ↦ by
    rcases (hF b hbF).2 with hosc | htrans
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hbF, hosc⟩))
    · obtain ⟨hpos, hnosc, hpar | hflip⟩ := htrans
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hbF, hpos, hnosc, hpar⟩))
      · by_cases hposc : garnettDyadicOsc f ε (b.parent hpos)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hbF, hpos, hnosc, hposc⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hbF, hpos, hnosc, hposc, hflip⟩)
  have hF_osc_le : ∑ b ∈ F_osc, b.width ≤ C_osc * a.width :=
    hC_osc hf hb a F_osc fun b hbF ↦
      ⟨(hF b (Finset.mem_filter.mp hbF).1).1, (Finset.mem_filter.mp hbF).2⟩
  have hF_oscChild_le : ∑ b ∈ F_oscChild, b.width ≤ (1 + C_osc) * a.width := by
    let F' := F_oscChild.erase a
    let oscParents := F'.image fun b ↦ if hb : 0 < b.depth then b.parent hb else a
    have hpar_osc : ∀ p ∈ oscParents, a.Contains p ∧ garnettDyadicOsc f ε p := fun p hp ↦ by
      obtain ⟨b, hbF', rfl⟩ := Finset.mem_image.mp hp
      have hbFC := (Finset.mem_erase.mp hbF').2
      have hne := (Finset.mem_erase.mp hbF').1
      have ha_b := (hF b (Finset.mem_filter.mp hbFC).1).1
      obtain ⟨hbpos', _, hposc⟩ := (Finset.mem_filter.mp hbFC).2
      obtain ⟨hbpos, ha_par⟩ := GarnettDyadicBox.contains_parent_of_strict ha_b (Ne.symm hne)
      simp only [hbpos, ↓reduceDIte]
      exact ⟨ha_par, hposc⟩
    have hF'_sub : F' ⊆ oscParents.biUnion fun p ↦ ({p.leftChild, p.rightChild} : Finset _) :=
      fun b hbF' ↦ by
        have hbFC := (Finset.mem_erase.mp hbF').2
        obtain ⟨hbpos, _, _⟩ := (Finset.mem_filter.mp hbFC).2
        refine Finset.mem_biUnion.mpr ⟨b.parent hbpos, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨b, hbF', by simp only [hbpos, ↓reduceDIte]⟩
        · rcases mem_children_of_parent hbpos rfl with h | h
          · exact Finset.mem_insert.mpr (Or.inl h)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
    have hF'_le : ∑ b ∈ F', b.width ≤ C_osc * a.width := by
      calc ∑ b ∈ F', b.width
          ≤ ∑ b ∈ oscParents.biUnion fun p ↦ ({p.leftChild, p.rightChild} : Finset _),
              b.width := Finset.sum_le_sum_of_subset_of_nonneg hF'_sub fun _ _ _ ↦
                GarnettDyadicBox.width_pos _ |>.le
        _ ≤ ∑ p ∈ oscParents, ∑ c ∈ ({p.leftChild, p.rightChild} : Finset _), c.width :=
            finset_sum_biUnion_le _ _ _ fun _ ↦ GarnettDyadicBox.width_pos _ |>.le
        _ = ∑ p ∈ oscParents, p.width := Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.sum_pair (fun h ↦ by
              have := congrArg GarnettDyadicBox.idx h
              simp at this)]
            exact p.children_width_add
        _ ≤ C_osc * a.width := hC_osc hf hb a oscParents hpar_osc
    have h_ins : F_oscChild ⊆ insert a F' := fun x hx ↦
      if hxa : x = a then hxa ▸ Finset.mem_insert_self _ _
      else Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxa, hx⟩)
    calc ∑ b ∈ F_oscChild, b.width
        ≤ ∑ b ∈ insert a F', b.width :=
          Finset.sum_le_sum_of_subset_of_nonneg h_ins fun _ _ _ ↦
            GarnettDyadicBox.width_pos _ |>.le
      _ = a.width + ∑ b ∈ F', b.width := by rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      _ ≤ a.width + C_osc * a.width := by linarith [hF'_le]
      _ = (1 + C_osc) * a.width := by ring
  set D : ℕ := max a.depth (F_flip.sup GarnettDyadicBox.depth)
  let T : Finset GarnettDyadicBox :=
    (GarnettDyadicBox.descendantsUpTo a D).filter fun b ↦ garnettDyadicOsc f ε b ∨ isFlip b
  have hT_def : ∀ b, b ∈ T ↔ b ∈ GarnettDyadicBox.descendantsUpTo a D ∧
      (garnettDyadicOsc f ε b ∨ isFlip b) := fun b ↦ Finset.mem_filter
  have hF_flip_sub : F_flip ⊆ T := fun b hbF ↦ by
    obtain ⟨hbF', hflip⟩ := Finset.mem_filter.mp hbF
    exact Finset.mem_filter.mpr ⟨GarnettDyadicBox.mem_descendantsUpTo_iff.mpr
      ⟨(Finset.le_sup (f := GarnettDyadicBox.depth) hbF).trans (le_max_right _ _),
        (hF b hbF').1⟩, Or.inr hflip⟩
  let stopSet (p : GarnettDyadicBox) : Finset GarnettDyadicBox :=
    T.filter fun q ↦ p.Contains q ∧ q ≠ p ∧ ∀ r ∈ T, p.Contains r → r ≠ p → r.Contains q → r = q
  let stopOsc (p : GarnettDyadicBox) : Finset GarnettDyadicBox :=
    (stopSet p).filter fun q ↦ garnettDyadicOsc f ε q
  let stopFlip (p : GarnettDyadicBox) : Finset GarnettDyadicBox :=
    (stopSet p).filter fun q ↦ ¬ garnettDyadicOsc f ε q
  have hstop_split : ∀ p, ∑ q ∈ stopSet p, q.width =
      (∑ q ∈ stopOsc p, q.width) + ∑ q ∈ stopFlip p, q.width := fun p ↦
    (Finset.sum_filter_add_sum_filter_not (stopSet p) (fun q ↦ garnettDyadicOsc f ε q)
      GarnettDyadicBox.width).symm
  have hstop_width_le : ∀ p, ∑ q ∈ stopSet p, q.width ≤ p.width := fun p ↦ by
    refine GarnettDyadicBox.pairwise_disjoint_width_sum_le p (stopSet p)
      (fun q hq ↦ (Finset.mem_filter.mp hq).2.1) ?_
    intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨hq₁T, hpq₁, hq₁ne, hmin₁⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂T, hpq₂, hq₂ne, hmin₂⟩ := Finset.mem_filter.mp hq₂
    exact GarnettDyadicBox.disjoint_Ioo_of_not_contains
      (fun h12 ↦ hne (hmin₂ q₁ hq₁T hpq₁ hq₁ne h12))
      (fun h21 ↦ hne.symm (hmin₁ q₂ hq₂T hpq₂ hq₂ne h21))
  let T_roots := T.filter fun p ↦ ∀ q ∈ T, q.Contains p → q = p
  have hT_roots_le : ∑ p ∈ T_roots, p.width ≤ a.width := by
    refine GarnettDyadicBox.pairwise_disjoint_width_sum_le a T_roots
      (fun p hp ↦ (GarnettDyadicBox.mem_descendantsUpTo_iff.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2) ?_
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨hp₁T, hmin₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂T, hmin₂⟩ := Finset.mem_filter.mp hp₂
    exact GarnettDyadicBox.disjoint_Ioo_of_not_contains
      (fun h12 ↦ hne (hmin₂ p₁ hp₁T h12))
      (fun h21 ↦ hne.symm (hmin₁ p₂ hp₂T h21))
  have hstop_disj : Set.PairwiseDisjoint (T : Set GarnettDyadicBox) stopSet :=
    fun p₁ hp₁ p₂ hp₂ hne ↦ Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
      obtain ⟨_, hpq₁, hq₁ne, hmin₁⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨_, hpq₂, hq₂ne, hmin₂⟩ := Finset.mem_filter.mp hq₂
      rcases contains_comparable_of_common_descendant hpq₁ hpq₂ with h12 | h21
      · exact hq₂ne.symm (hmin₁ p₂ hp₂ h12 hne.symm hpq₂)
      · exact hq₁ne.symm (hmin₂ p₁ hp₁ h21 hne hpq₁)
  have hT_eq_union : T = T_roots ∪ T.biUnion stopSet := by
    ext q
    refine ⟨fun hqT ↦ ?_, fun hq ↦ ?_⟩
    · by_cases hroot : ∀ p ∈ T, p.Contains q → p = q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, hroot⟩)
      · push Not at hroot
        obtain ⟨p₀, hp₀T, hp₀q, hp₀ne⟩ := hroot
        let anc := T.filter fun p ↦ p.Contains q ∧ p ≠ q
        have hp₀anc : p₀ ∈ anc := Finset.mem_filter.mpr ⟨hp₀T, hp₀q, hp₀ne⟩
        obtain ⟨p, hp_anc, hpmax⟩ := Finset.exists_max_image anc GarnettDyadicBox.depth ⟨p₀, hp₀anc⟩
        obtain ⟨hpT, hpq, hpne⟩ := Finset.mem_filter.mp hp_anc
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpT, ?_⟩)
        refine Finset.mem_filter.mpr ⟨hqT, hpq, hpne.symm, fun r hrT hpr hrne hrq ↦ ?_⟩
        by_contra hrqne
        have hr_anc : r ∈ anc := Finset.mem_filter.mpr ⟨hrT, hrq, hrqne⟩
        have hle := hpmax r hr_anc
        have hd : r.depth = p.depth := le_antisymm hle hpr.1
        exact hrne (GarnettDyadicBox.ext hd (by simpa [hd] using hpr.2))
    · rcases Finset.mem_union.mp hq with hqr | hqb
      · exact (Finset.mem_filter.mp hqr).1
      · obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hqb
        exact (Finset.mem_filter.mp hqp).1
  have hT_disj_root_stop : Disjoint T_roots (T.biUnion stopSet) :=
    Finset.disjoint_left.mpr fun q hqr hqb ↦ by
      obtain ⟨_, hmin⟩ := Finset.mem_filter.mp hqr
      obtain ⟨p, hpT, hqp⟩ := Finset.mem_biUnion.mp hqb
      obtain ⟨_, hpq, hqne, _⟩ := Finset.mem_filter.mp hqp
      exact hqne.symm (hmin p hpT hpq)
  have hT_tel : ∑ p ∈ T, (p.width - ∑ q ∈ stopSet p, q.width) = ∑ p ∈ T_roots, p.width := by
    have hsum_eq : ∑ q ∈ T, q.width =
        (∑ q ∈ T_roots, q.width) + ∑ p ∈ T, ∑ q ∈ stopSet p, q.width := by
      conv_lhs =>
        rw [hT_eq_union, Finset.sum_union hT_disj_root_stop, Finset.sum_biUnion hstop_disj]
    rw [Finset.sum_sub_distrib, hsum_eq, add_sub_cancel_right]
  let T_osc := T.filter fun p ↦ garnettDyadicOsc f ε p
  let T_nosc := T.filter fun p ↦ ¬ garnettDyadicOsc f ε p
  let T_oscStop := T_nosc.filter fun p ↦ η₀ * p.width ≤ ∑ q ∈ stopOsc p, q.width
  let T_gap := T_nosc.filter fun p ↦
    ∑ q ∈ stopOsc p, q.width < η₀ * p.width ∧
      ∑ q ∈ stopFlip p, q.width < (1 - ε ^ 2 / 16) * p.width
  let T_dich := T_nosc.filter fun p ↦
    ∑ q ∈ stopOsc p, q.width < η₀ * p.width ∧
      (1 - ε ^ 2 / 16) * p.width ≤ ∑ q ∈ stopFlip p, q.width
  have hT_cover : T ⊆ T_osc ∪ T_oscStop ∪ T_gap ∪ T_dich := fun p hpT ↦ by
    by_cases hosc : garnettDyadicOsc f ε p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, hosc⟩)))
    · have hp_nosc : p ∈ T_nosc := Finset.mem_filter.mpr ⟨hpT, hosc⟩
      by_cases h1 : η₀ * p.width ≤ ∑ q ∈ stopOsc p, q.width
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_nosc, h1⟩)))
      · push Not at h1
        by_cases h2 : ∑ q ∈ stopFlip p, q.width < (1 - ε ^ 2 / 16) * p.width
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp_nosc, h1, h2⟩))
        · push Not at h2
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_nosc, h1, h2⟩)
  have hT_osc_le : ∑ p ∈ T_osc, p.width ≤ C_osc * a.width :=
    hC_osc hf hb a T_osc fun p hp ↦
      ⟨(GarnettDyadicBox.mem_descendantsUpTo_iff.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2,
       (Finset.mem_filter.mp hp).2⟩
  have hT_oscStop_le : ∑ p ∈ T_oscStop, p.width ≤ (C_osc / η₀) * a.width := by
    have h1 : ∑ p ∈ T_oscStop, p.width ≤
        (1 / η₀) * ∑ p ∈ T_oscStop, ∑ q ∈ stopOsc p, q.width := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hge := (Finset.mem_filter.mp hp).2
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη₀_pos]
      linarith
    have hstopOsc_disj : Set.PairwiseDisjoint (T_oscStop : Set GarnettDyadicBox) stopOsc :=
      fun p₁ hp₁ p₂ hp₂ hne ↦ Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦
        Finset.disjoint_left.mp (hstop_disj
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1 hne)
          (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₂).1
    have hsub_osc : T_oscStop.biUnion stopOsc ⊆ T_osc := fun q hq ↦ by
      obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqs, hqosc⟩ := Finset.mem_filter.mp hqp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqs).1, hqosc⟩
    calc ∑ p ∈ T_oscStop, p.width
        ≤ (1 / η₀) * ∑ p ∈ T_oscStop, ∑ q ∈ stopOsc p, q.width := h1
      _ = (1 / η₀) * ∑ q ∈ T_oscStop.biUnion stopOsc, q.width := by
          rw [Finset.sum_biUnion hstopOsc_disj]
      _ ≤ (1 / η₀) * ∑ q ∈ T_osc, q.width :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_osc fun _ _ _ ↦
              GarnettDyadicBox.width_pos _ |>.le) (by positivity)
      _ ≤ (1 / η₀) * (C_osc * a.width) := mul_le_mul_of_nonneg_left hT_osc_le (by positivity)
      _ = (C_osc / η₀) * a.width := by ring
  have hT_gap_le : ∑ p ∈ T_gap, p.width ≤ (32 / ε ^ 2) * a.width := by
    have h1 : ∑ p ∈ T_gap, p.width ≤
        (32 / ε ^ 2) * ∑ p ∈ T_gap, (p.width - ∑ q ∈ stopSet p, q.width) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨_, hosc_lt, hflip_lt⟩ := Finset.mem_filter.mp hp
      have hη_le : η₀ ≤ ε ^ 2 / 32 := min_le_left _ _
      have hsum_lt : ∑ q ∈ stopSet p, q.width < (1 - ε ^ 2 / 32) * p.width := by
        rw [hstop_split]
        nlinarith [p.width_pos]
      have hsub_ge : (ε ^ 2 / 32) * p.width ≤ p.width - ∑ q ∈ stopSet p, q.width := by linarith
      calc p.width = (32 / ε ^ 2) * ((ε ^ 2 / 32) * p.width) := by field_simp [hε₀.ne']
        _ ≤ (32 / ε ^ 2) * (p.width - ∑ q ∈ stopSet p, q.width) :=
            mul_le_mul_of_nonneg_left hsub_ge (by positivity)
    have hsub : T_gap ⊆ T := fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    calc ∑ p ∈ T_gap, p.width
        ≤ (32 / ε ^ 2) * ∑ p ∈ T_gap, (p.width - ∑ q ∈ stopSet p, q.width) := h1
      _ ≤ (32 / ε ^ 2) * ∑ p ∈ T, (p.width - ∑ q ∈ stopSet p, q.width) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
              sub_nonneg.mpr (hstop_width_le p)) (by positivity)
      _ = (32 / ε ^ 2) * ∑ p ∈ T_roots, p.width := by rw [hT_tel]
      _ ≤ (32 / ε ^ 2) * a.width := mul_le_mul_of_nonneg_left hT_roots_le (by positivity)
  have hT_dich_le : ∑ p ∈ T_dich, p.width ≤ (112 * C_nbhd / (c_dich * ε ^ 4)) * a.width := by
    let Region (p : GarnettDyadicBox) : Set GarnettDyadicBox :=
      {c | p.Contains c ∧ ∀ q ∈ stopSet p, ¬ q.Contains c}
    let W (p : GarnettDyadicBox) : Set ℂ :=
      ⋃ c ∈ Region p, diskHyperbolicNbhd c.topHalf (1 / 4)
    have hW_eq : ∀ p, W p = diskHyperbolicNbhd (⋃ c ∈ Region p, c.topHalf) (1 / 4) := fun p ↦
      (diskHyperbolicNbhd_biUnion (Region p) GarnettDyadicBox.topHalf (1 / 4)).symm
    have hW_meas : ∀ p, MeasurableSet (W p) := fun p ↦ by
      rw [hW_eq]
      exact measurableSet_diskHyperbolicNbhd
        (Set.iUnion₂_subset fun c _ ↦ c.topHalf_subset_square.trans c.square_subset_ball) (1 / 4)
    have hW_sub : ∀ p ∈ T_dich, W p ⊆ diskHyperbolicNbhd a.square (1 / 4) := fun p hp ↦ by
      have hpT := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have ha_p := (GarnettDyadicBox.mem_descendantsUpTo_iff.mp ((hT_def p).mp hpT).1).2
      rw [hW_eq]
      refine diskHyperbolicNbhd_mono (Set.iUnion₂_subset fun c hc ↦ ?_) (1 / 4)
      exact c.topHalf_subset_square.trans
        (GarnettDyadicBox.contains_square_subset (GarnettDyadicBox.contains_trans ha_p hc.1))
    have hReg_disj : ∀ p₁ ∈ T_dich, ∀ p₂ ∈ T_dich, p₁ ≠ p₂ →
        Disjoint (Region p₁) (Region p₂) := fun p₁ hp₁ p₂ hp₂ hne ↦ by
      rw [Set.disjoint_left]
      intro c hc₁ hc₂
      have hp₁T := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
      have hp₂T := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
      rcases contains_comparable_of_common_descendant hc₁.1 hc₂.1 with h12 | h21
      · obtain ⟨q, hqT, hp₁q, hqne, hqp₂, hmin⟩ :=
          exists_stopAncestor_of_mem h12 hne.symm hp₂T
        have hqstop : q ∈ stopSet p₁ := Finset.mem_filter.mpr ⟨hqT, hp₁q, hqne, hmin⟩
        exact hc₁.2 q hqstop (GarnettDyadicBox.contains_trans hqp₂ hc₂.1)
      · obtain ⟨q, hqT, hp₂q, hqne, hqp₁, hmin⟩ :=
          exists_stopAncestor_of_mem h21 hne hp₁T
        have hqstop : q ∈ stopSet p₂ := Finset.mem_filter.mpr ⟨hqT, hp₂q, hqne, hmin⟩
        exact hc₂.2 q hqstop (GarnettDyadicBox.contains_trans hqp₁ hc₁.1)
    have hW_card : ∀ z ∈ diskHyperbolicNbhd a.square (1 / 4),
        (T_dich.filter fun p ↦ z ∈ W p).card ≤ 56 := fun z hz ↦ by
      obtain ⟨B, hBcard, hBmem⟩ :=
        garnettDyadicBox_topHalf_boundedOverlap (diskHyperbolicNbhd_subset_ball _ _ hz)
      let Pz := T_dich.filter fun p ↦ z ∈ W p
      have hchoose : ∀ p ∈ Pz, ∃ c ∈ Region p, z ∈ diskHyperbolicNbhd c.topHalf (1 / 4) :=
        fun p hp ↦
          let ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (Finset.mem_filter.mp hp).2
          ⟨c, hc, hzc⟩
      let witness : GarnettDyadicBox → GarnettDyadicBox := fun p ↦
        if hp : p ∈ Pz then Classical.choose (hchoose p hp) else a
      refine (Finset.card_le_card_of_injOn witness ?_ ?_).trans hBcard
      · intro p hp
        dsimp only [witness]
        split_ifs with hp'
        · exact hBmem _ (Classical.choose_spec (hchoose p hp')).2
        · exact absurd (Finset.mem_coe.mp hp) hp'
      · intro p₁ hp₁ p₂ hp₂ heq
        by_contra hne
        have hp₁D := (Finset.mem_filter.mp hp₁).1
        have hp₂D := (Finset.mem_filter.mp hp₂).1
        dsimp only [witness] at heq
        split_ifs at heq with h1 h2
        · have hs₁ := (Classical.choose_spec (hchoose p₁ h1)).1
          have hs₂ := (Classical.choose_spec (hchoose p₂ h2)).1
          exact Set.disjoint_left.mp (hReg_disj p₁ hp₁D p₂ hp₂D hne) hs₁ (heq ▸ hs₂)
        · exact absurd (Finset.mem_coe.mp hp₂) h2
        · exact absurd (Finset.mem_coe.mp hp₁) h1
        · exact absurd (Finset.mem_coe.mp hp₁) h1
    have hp_energy : ∀ p ∈ T_dich,
        ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) ≤ ∫⁻ z in W p, lpIntegrand f z :=
      fun p hp ↦ by
      obtain ⟨hp_nosc, hosc_lt, hflip_ge⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpT, hpnosc⟩ := Finset.mem_filter.mp hp_nosc
      have hp_flip : isFlip p := by
        rcases ((hT_def p).mp hpT).2 with hosc | hflip
        · exact absurd hosc hpnosc
        · exact hflip
      obtain ⟨hp_pos, _, hp_par_nosc, hp_ne_in⟩ := hp_flip
      have hsub_q : ∀ q ∈ stopFlip p, q.width ≤ p.width / 2 ∧
          p.angleLeft ≤ q.angleLeft ∧ q.angleLeft + q.width ≤ p.angleLeft + p.width :=
        fun q hq ↦ by
          obtain ⟨hqstop, _⟩ := Finset.mem_filter.mp hq
          obtain ⟨_, hpq, hqne, _⟩ := Finset.mem_filter.mp hqstop
          obtain ⟨_, hl, hr⟩ := GarnettDyadicBox.contains_iff_angle_subset.mp hpq
          rw [q.angleRight_eq_angleLeft_add_width, p.angleRight_eq_angleLeft_add_width] at hr
          exact ⟨child_width_le_half_of_strict_contains hpq hqne.symm, hl, hr⟩
      have hdisj_q : ∀ q₁ ∈ stopFlip p, ∀ q₂ ∈ stopFlip p, q₁ ≠ q₂ →
          Disjoint (Ioo q₁.angleLeft (q₁.angleLeft + q₁.width))
            (Ioo q₂.angleLeft (q₂.angleLeft + q₂.width)) := fun q₁ hq₁ q₂ hq₂ hne ↦ by
        obtain ⟨_, hpq₁, hq₁ne, hmin₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1
        obtain ⟨_, hpq₂, hq₂ne, hmin₂⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1
        have hq₁T := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1
        have hq₂T := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1
        rw [← q₁.angleRight_eq_angleLeft_add_width, ← q₂.angleRight_eq_angleLeft_add_width]
        exact GarnettDyadicBox.disjoint_Ioo_of_not_contains
          (fun h12 ↦ hne (hmin₂ q₁ hq₁T hpq₁ hq₁ne h12))
          (fun h21 ↦ hne.symm (hmin₁ q₂ hq₂T hpq₂ hq₂ne h21))
      have hdich : ENNReal.ofReal (c_dich * ε ^ 4 * p.width) ≤
          ∫⁻ z in diskHyperbolicNbhd (p.square \ ⋃ q ∈ stopFlip p, q.square) (1 / 4),
            lpIntegrand f z := by
        have hrew : (∫⁻ z in diskHyperbolicNbhd (p.square \ ⋃ q ∈ stopFlip p, q.square) (1 / 4),
            lpIntegrand f z) =
            ∫⁻ z in diskHyperbolicNbhd (garnettCarlesonSquare p.angleLeft p.width \
              ⋃ q ∈ stopFlip p, garnettCarlesonSquare q.angleLeft q.width) (1 / 4),
              ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) := by
          have hsub_ball : p.square \ ⋃ q ∈ stopFlip p, q.square ⊆ ball (0 : ℂ) 1 :=
            Set.sdiff_subset.trans p.square_subset_ball
          rw [setLIntegral_lpIntegrand_eq
            (measurableSet_diskHyperbolicNbhd hsub_ball (1 / 4))
            (diskHyperbolicNbhd_subset_ball _ _)]
          rfl
        rw [hrew]
        cases hin_p : garnettDyadicIn f ε p
        · have hpin : garnettDyadicIn f ε (p.parent hp_pos) = true := by
            cases h : garnettDyadicIn f ε (p.parent hp_pos)
            · exact absurd (hin_p.trans h.symm) hp_ne_in
            · rfl
          have htop : ∀ z ∈ garnettCarlesonTopHalf p.angleLeft p.width, ε / 2 ≤ ‖f z‖ :=
            fun z hz ↦ garnettDyadicIn_flip_false_norm_ge hp_pos hpnosc hp_par_nosc hpin hin_p z
              (by rw [p.topHalf_def]; exact hz)
          have hbot : ∀ q ∈ stopFlip p, ∀ z ∈ garnettCarlesonTopHalf q.angleLeft q.width,
              ‖f z‖ ≤ ε / 4 := fun q hq z hz ↦ by
            obtain ⟨hqstop, hqnosc⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqT, hpq, hqne, hqmin⟩ := Finset.mem_filter.mp hqstop
            have hqflip : isFlip q := by
              rcases ((hT_def q).mp hqT).2 with hosc | hflip
              · exact absurd hosc hqnosc
              · exact hflip
            obtain ⟨hqpos, _, hqpar_nosc, hqne_in⟩ := hqflip
            have hpar_eq : garnettDyadicIn f ε (q.parent hqpos) = false :=
              (garnettDyadicIn_parent_eq_of_chain hT_def hpT hpnosc hpq hqne hqT hqmin).trans
                hin_p
            have hqin : garnettDyadicIn f ε q = true := by
              cases h : garnettDyadicIn f ε q
              · exact absurd (hpar_eq.trans h.symm) hqne_in.symm
              · rfl
            exact garnettDyadicIn_flip_true_norm_le hqpos hqnosc hqpar_nosc hpar_eq hqin z
              (by rw [q.topHalf_def]; exact hz)
          have hd := hc_down hf hb p.width_pos p.width_lt_quarter.le hε₀ hε₁.le htop
            (stopFlip p) GarnettDyadicBox.angleLeft GarnettDyadicBox.width
            (fun q hq ↦ ⟨q.width_pos, (hsub_q q hq).1, (hsub_q q hq).2.1, (hsub_q q hq).2.2⟩)
            hdisj_q hbot hflip_ge
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) hd
          have hc_le : c_dich ≤ c_down := min_le_left _ _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by positivity))
            p.width_pos.le
        · have hpin : garnettDyadicIn f ε (p.parent hp_pos) = false := by
            cases h : garnettDyadicIn f ε (p.parent hp_pos)
            · rfl
            · exact absurd (hin_p.trans h.symm) hp_ne_in
          have htop : ∀ z ∈ garnettCarlesonTopHalf p.angleLeft p.width, ‖f z‖ ≤ ε / 4 :=
            fun z hz ↦ garnettDyadicIn_flip_true_norm_le hp_pos hpnosc hp_par_nosc hpin hin_p z
              (by rw [p.topHalf_def]; exact hz)
          have hbot : ∀ q ∈ stopFlip p, ∀ z ∈ garnettCarlesonTopHalf q.angleLeft q.width,
              ε / 2 ≤ ‖f z‖ := fun q hq z hz ↦ by
            obtain ⟨hqstop, hqnosc⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqT, hpq, hqne, hqmin⟩ := Finset.mem_filter.mp hqstop
            have hqflip : isFlip q := by
              rcases ((hT_def q).mp hqT).2 with hosc | hflip
              · exact absurd hosc hqnosc
              · exact hflip
            obtain ⟨hqpos, _, hqpar_nosc, hqne_in⟩ := hqflip
            have hpar_eq : garnettDyadicIn f ε (q.parent hqpos) = true :=
              (garnettDyadicIn_parent_eq_of_chain hT_def hpT hpnosc hpq hqne hqT hqmin).trans
                hin_p
            have hqin : garnettDyadicIn f ε q = false := by
              cases h : garnettDyadicIn f ε q
              · rfl
              · exact absurd (hpar_eq.trans h.symm) hqne_in.symm
            exact garnettDyadicIn_flip_false_norm_ge hqpos hqnosc hqpar_nosc hpar_eq hqin z
              (by rw [q.topHalf_def]; exact hz)
          have hd := hc_up hf hb p.width_pos p.width_lt_quarter.le hε₀ hε₁.le htop
            (stopFlip p) GarnettDyadicBox.angleLeft GarnettDyadicBox.width
            (fun q hq ↦ ⟨q.width_pos, (hsub_q q hq).1, (hsub_q q hq).2.1, (hsub_q q hq).2.2⟩)
            hdisj_q hbot hflip_ge
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) hd
          have hc_le : c_dich ≤ c_up := min_le_right _ _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by positivity))
            p.width_pos.le
      have hcov : p.square \ ⋃ q ∈ stopFlip p, q.square ⊆
          (⋃ c ∈ Region p, c.topHalf) ∪ (⋃ q ∈ stopOsc p, q.square) := by
        intro z ⟨hzp, hznot⟩
        obtain ⟨c, hpc, hzc⟩ := GarnettDyadicBox.exists_descendant_topHalf_of_mem_square hzp
        by_cases hhit : ∃ q ∈ stopSet p, q.Contains c
        · obtain ⟨q, hqstop, hqc⟩ := hhit
          have hz_q : z ∈ q.square :=
            GarnettDyadicBox.contains_square_subset hqc (c.topHalf_subset_square hzc)
          right
          by_cases hqosc : garnettDyadicOsc f ε q
          · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hqstop, hqosc⟩) hz_q
          · exact absurd (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hqstop, hqosc⟩) hz_q) hznot
        · push Not at hhit
          exact Or.inl (Set.mem_biUnion ⟨hpc, hhit⟩ hzc)
      have hnbhd_cov : diskHyperbolicNbhd (p.square \ ⋃ q ∈ stopFlip p, q.square) (1 / 4) ⊆
          W p ∪ ⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4) := by
        refine (diskHyperbolicNbhd_mono hcov (1 / 4)).trans ?_
        rw [diskHyperbolicNbhd_union, ← hW_eq p]
        rintro w (hw | ⟨hw, z, hz, hρ⟩)
        · exact Or.inl hw
        · obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp hz
          exact Or.inr (Set.mem_biUnion hq ⟨hw, z, hzq, hρ⟩)
      have hmeas_lp := measurable_lpIntegrand hf
      have hU_meas : MeasurableSet
          (⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4)) :=
        (isOpen_biUnion fun q _ ↦
          isOpen_diskHyperbolicNbhd q.square_subset_ball (1 / 4)).measurableSet
      have hU_osc_le : (∫⁻ z in ⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4),
          lpIntegrand f z) ≤ ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) := by
        have hpt : ∀ z, (⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4)).indicator
            (lpIntegrand f) z ≤
            ∑ q ∈ stopOsc p, (diskHyperbolicNbhd q.square (1 / 4)).indicator (lpIntegrand f) z := by
          intro z
          by_cases hz : z ∈ ⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4)
          · obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp hz
            rw [Set.indicator_of_mem hz]
            calc lpIntegrand f z = (diskHyperbolicNbhd q.square (1 / 4)).indicator
                  (lpIntegrand f) z := (Set.indicator_of_mem hzq _).symm
              _ ≤ ∑ r ∈ stopOsc p,
                  (diskHyperbolicNbhd r.square (1 / 4)).indicator (lpIntegrand f) z :=
                  Finset.single_le_sum
                    (f := fun r : GarnettDyadicBox ↦
                      (diskHyperbolicNbhd r.square (1 / 4)).indicator (lpIntegrand f) z)
                    (fun _ _ ↦ bot_le) hq
          · rw [Set.indicator_of_notMem hz]; exact bot_le
        calc (∫⁻ z in ⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4), lpIntegrand f z)
            = ∫⁻ z, (⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4)).indicator
                (lpIntegrand f) z := (lintegral_indicator hU_meas _).symm
          _ ≤ ∫⁻ z, ∑ q ∈ stopOsc p,
                (diskHyperbolicNbhd q.square (1 / 4)).indicator (lpIntegrand f) z :=
              lintegral_mono hpt
          _ = ∑ q ∈ stopOsc p, ∫⁻ z in diskHyperbolicNbhd q.square (1 / 4), lpIntegrand f z := by
              rw [lintegral_finset_sum_meas _ _ fun q _ ↦ hmeas_lp.indicator
                (measurableSet_diskHyperbolicNbhd q.square_subset_ball (1 / 4))]
              exact Finset.sum_congr rfl fun q _ ↦
                lintegral_indicator
                  (measurableSet_diskHyperbolicNbhd q.square_subset_ball (1 / 4)) _
          _ ≤ ∑ q ∈ stopOsc p, ENNReal.ofReal (C_nbhd * q.width) := Finset.sum_le_sum fun q _ ↦ by
              rw [setLIntegral_lpIntegrand_eq
                (measurableSet_diskHyperbolicNbhd q.square_subset_ball (1 / 4))
                (diskHyperbolicNbhd_subset_ball _ _), q.square_def]
              exact hC_nbhd hf hb q.angleLeft q.width_pos q.width_lt_quarter.le
          _ = ENNReal.ofReal (C_nbhd * ∑ q ∈ stopOsc p, q.width) := by
              rw [Finset.mul_sum]
              exact (ENNReal.ofReal_sum_of_nonneg fun q _ ↦
                mul_nonneg hC_nbhd_pos.le q.width_pos.le).symm
          _ ≤ ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hη_le : η₀ ≤ c_dich * ε ^ 4 / (2 * C_nbhd) := min_le_right _ _
              calc C_nbhd * ∑ q ∈ stopOsc p, q.width
                  ≤ C_nbhd * (η₀ * p.width) := mul_le_mul_of_nonneg_left hosc_lt.le
                    hC_nbhd_pos.le
                _ ≤ C_nbhd * ((c_dich * ε ^ 4 / (2 * C_nbhd)) * p.width) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hη_le p.width_pos.le) hC_nbhd_pos.le
                _ = (c_dich * ε ^ 4 / 2) * p.width := by
                    field_simp [hC_nbhd_pos.ne']
      have hunion_le : (∫⁻ z in W p ∪ ⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4),
          lpIntegrand f z) ≤ (∫⁻ z in W p, lpIntegrand f z) +
            ∫⁻ z in ⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4), lpIntegrand f z := by
        let U := ⋃ q ∈ stopOsc p, diskHyperbolicNbhd q.square (1 / 4)
        rw [← lintegral_indicator ((hW_meas p).union hU_meas),
          ← lintegral_indicator (hW_meas p), ← lintegral_indicator hU_meas,
          ← lintegral_add_left (hmeas_lp.indicator (hW_meas p))]
        refine lintegral_mono fun z ↦ ?_
        by_cases h1 : z ∈ W p
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_union_left U h1)]
          exact le_add_of_le_of_nonneg le_rfl bot_le
        · by_cases h2 : z ∈ U
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
              Set.indicator_of_mem (Set.mem_union_right (W p) h2), zero_add]
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (show z ∉ W p ∪ U from fun h ↦ h.elim h1 h2), zero_add]
      have hadd : ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) +
          ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) ≤
          (∫⁻ z in W p, lpIntegrand f z) +
            ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) := by
        have hpos_half : 0 ≤ (c_dich * ε ^ 4 / 2) * p.width :=
          mul_nonneg (by positivity) p.width_pos.le
        have hhalf : ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) +
            ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) =
            ENNReal.ofReal (c_dich * ε ^ 4 * p.width) := by
          rw [← ENNReal.ofReal_add hpos_half hpos_half]
          congr 1; ring
        rw [hhalf]
        refine hdich.trans ((lintegral_mono_set hnbhd_cov).trans (hunion_le.trans ?_))
        gcongr
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd
    have hmeas_lp := measurable_lpIntegrand hf
    have ha_meas : MeasurableSet (diskHyperbolicNbhd a.square (1 / 4)) :=
      measurableSet_diskHyperbolicNbhd a.square_subset_ball (1 / 4)
    have hsum_dich : ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * ∑ p ∈ T_dich, p.width) ≤
        ENNReal.ofReal (56 * C_nbhd * a.width) := by
      calc ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * ∑ p ∈ T_dich, p.width)
          = ENNReal.ofReal (∑ p ∈ T_dich, (c_dich * ε ^ 4 / 2) * p.width) := by
              rw [Finset.mul_sum]
        _ = ∑ p ∈ T_dich, ENNReal.ofReal ((c_dich * ε ^ 4 / 2) * p.width) :=
              ENNReal.ofReal_sum_of_nonneg fun p _ ↦
                mul_nonneg (by positivity) p.width_pos.le
        _ ≤ ∑ p ∈ T_dich, ∫⁻ z in W p, lpIntegrand f z := Finset.sum_le_sum hp_energy
        _ ≤ 56 * ∫⁻ z in diskHyperbolicNbhd a.square (1 / 4), lpIntegrand f z := by
              simpa using finset_sum_lintegral_le_of_overlap T_dich W
                (diskHyperbolicNbhd a.square (1 / 4)) 56 (fun p _ ↦ hW_meas p) ha_meas hW_sub
                (fun z hz ↦ ⟨T_dich.filter fun p ↦ z ∈ W p, hW_card z hz,
                  fun _ hp hzp ↦ Finset.mem_filter.mpr ⟨hp, hzp⟩⟩)
                hmeas_lp
        _ ≤ 56 * ENNReal.ofReal (C_nbhd * a.width) := by
              gcongr
              rw [setLIntegral_lpIntegrand_eq ha_meas (diskHyperbolicNbhd_subset_ball _ _),
                a.square_def]
              exact hC_nbhd hf hb a.angleLeft a.width_pos a.width_lt_quarter.le
        _ = ENNReal.ofReal (56 * C_nbhd * a.width) := by
              rw [show (56 : ℝ≥0∞) = ENNReal.ofReal 56 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) a.width_pos.le)).mp hsum_dich
    have hdiv_pos : 0 < c_dich * ε ^ 4 / 2 := by positivity
    calc ∑ p ∈ T_dich, p.width ≤ (56 * C_nbhd * a.width) / (c_dich * ε ^ 4 / 2) :=
          (le_div_iff₀ hdiv_pos).mpr (by linarith)
      _ = (112 * C_nbhd / (c_dich * ε ^ 4)) * a.width := by ring
  have hsum_union : ∀ (A B : Finset GarnettDyadicBox),
      ∑ p ∈ A ∪ B, p.width ≤ (∑ p ∈ A, p.width) + ∑ p ∈ B, p.width := fun A B ↦ by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := GarnettDyadicBox.width)
    have hnn : 0 ≤ ∑ p ∈ A ∩ B, p.width :=
      Finset.sum_nonneg fun p _ ↦ p.width_pos.le
    linarith
  have hT_le : ∑ p ∈ T, p.width ≤ C_T * a.width := by
    calc ∑ p ∈ T, p.width
        ≤ ∑ p ∈ T_osc ∪ T_oscStop ∪ T_gap ∪ T_dich, p.width :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_cover fun _ _ _ ↦
            GarnettDyadicBox.width_pos _ |>.le
      _ ≤ (∑ p ∈ T_osc, p.width) + (∑ p ∈ T_oscStop, p.width) +
            (∑ p ∈ T_gap, p.width) + (∑ p ∈ T_dich, p.width) := by
          linarith [hsum_union (T_osc ∪ T_oscStop ∪ T_gap) T_dich,
            hsum_union (T_osc ∪ T_oscStop) T_gap, hsum_union T_osc T_oscStop]
      _ ≤ C_osc * a.width + (C_osc / η₀) * a.width +
            (32 / ε ^ 2) * a.width + (112 * C_nbhd / (c_dich * ε ^ 4)) * a.width := by
          gcongr
      _ = C_T * a.width := by dsimp [C_T]; ring
  calc ∑ b ∈ F, b.width
      ≤ ∑ b ∈ F_osc ∪ F_oscChild ∪ F_flip, b.width :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦
          GarnettDyadicBox.width_pos _ |>.le
    _ ≤ (∑ b ∈ F_osc, b.width) + (∑ b ∈ F_oscChild, b.width) + (∑ b ∈ F_flip, b.width) := by
        linarith [hsum_union (F_osc ∪ F_oscChild) F_flip, hsum_union F_osc F_oscChild]
    _ ≤ C_osc * a.width + (1 + C_osc) * a.width + C_T * a.width := by
        have hF_flip_le : ∑ b ∈ F_flip, b.width ≤ ∑ p ∈ T, p.width :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_flip_sub fun _ _ _ ↦
            GarnettDyadicBox.width_pos _ |>.le
        gcongr; exact hF_flip_le.trans hT_le
    _ = (C_osc + (1 + C_osc) + C_T) * a.width := by ring

end Complex

