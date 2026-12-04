module

public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Interval.Set.Disjoint

/-!
# One-Dimensional Riesz Rearrangement Inequality

Unconditional proof under standard Lean axioms of the 1D Riesz rearrangement inequality on `(ℝ,
volume)` via center
contraction (Lieb–Loss §3.7; Brascamp–Lieb–Luttinger) and layer cake:

1. **Single-interval monotonicity**: For `r, s, ρ ≥ 0`, the triple convolution of `(z - r, z + r)`,
   `(-s, s)`, and `(-ρ, ρ)` is even in `z` and antitone in `|z|`.
2. **Finite disjoint open-interval unions**: Scaling centers toward `0` by the largest adjacent
   collision factor `t ∈ (0, 1)` preserves disjointness and measure while increasing the triple
   integral and merging an adjacent pair, closing by strong induction.
3. **Null-measurable sets & functions**: Outer regularity, rational exhaustion, `L¹` continuity,
   and three-function layer cake yield `MeasureTheory.lintegral_indicator_riesz_1d` and
   `MeasureTheory.lintegral_riesz_1d`, together with strict-inequality and equality witnesses.

## Main declarations

* `MeasureTheory.setOf_lt_schwarzRearrangement_real`, `MeasureTheory.lintegral_indicator_riesz_1d`,
  `MeasureTheory.lintegral_riesz_1d`, `MeasureTheory.exists_lintegral_indicator_riesz_1d_strict`,
  `MeasureTheory.exists_pos_lintegral_indicator_riesz_1d_eq`,
  `MeasureTheory.exists_lintegral_riesz_1d_strict`.
-/

public noncomputable section

open Set Metric Filter Topology
open scoped ENNReal symmDiff

namespace MeasureTheory

/-! ### Triple Convolution Functional and Single-Interval Monotonicity -/

private abbrev rieszTriple (A B C : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y

private lemma rieszTriple_congr_ae {A₁ A₂ B₁ B₂ C₁ C₂ : Set ℝ}
    (hA : A₁ =ᵐ[volume] A₂) (hB : B₁ =ᵐ[volume] B₂) (hC : C₁ =ᵐ[volume] C₂) :
    rieszTriple A₁ B₁ C₁ = rieszTriple A₂ B₂ C₂ := by
  have hind : ∀ {S₁ S₂ : Set ℝ}, S₁ =ᵐ[volume] S₂ →
      S₁.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume] S₂.indicator 1 := fun {S₁ S₂} hS ↦
    hS.mono fun z hz ↦ by by_cases h : z ∈ S₁ <;> simp [h, ← hz]
  refine lintegral_congr_ae ?_; filter_upwards [hind hA] with x hAx
  refine lintegral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
    x).quasiMeasurePreserving.ae_eq_comp (hind hB), hind hC] with y hyB hyC
  simp only [Function.comp_apply] at hyB; rw [hAx, hyB, hyC]

private lemma rieszTriple_eq_setLIntegral (A B C : Set ℝ) (hA : MeasurableSet A) :
    rieszTriple A B C = ∫⁻ x in A, ∫⁻ y : ℝ, B.indicator 1 (x - y) * C.indicator 1 y := by
  rw [← lintegral_indicator hA]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]

private lemma rieszTriple_mono {A₁ A₂ B₁ B₂ C₁ C₂ : Set ℝ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    rieszTriple A₁ B₁ C₁ ≤ rieszTriple A₂ B₂ C₂ :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦
    mul_le_mul' (mul_le_mul' (Set.indicator_le_indicator_of_subset hA (fun _ ↦ zero_le) x)
      (Set.indicator_le_indicator_of_subset hB (fun _ ↦ zero_le) (x - y)))
      (Set.indicator_le_indicator_of_subset hC (fun _ ↦ zero_le) y)

private lemma rieszTriple_symm_swap {A B C : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszTriple A B C = rieszTriple C (Neg.neg ⁻¹' B) A := by
  have hm : Measurable fun p : ℝ × ℝ ↦ A.indicator (1 : ℝ → ℝ≥0∞) p.1 *
      B.indicator 1 (p.1 - p.2) * C.indicator 1 p.2 :=
    (((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd))).mul
      ((measurable_const.indicator hC).comp measurable_snd)
  rw [rieszTriple, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  rw [show B.indicator (1 : ℝ → ℝ≥0∞) (x - y) = (Neg.neg ⁻¹' B).indicator 1 (y - x) by
    rw [← neg_sub y x]; rfl]; ring

private lemma rieszTriple_symm_mid {A B C : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszTriple A B C = rieszTriple B A (Neg.neg ⁻¹' C) := by
  have hsh : rieszTriple A B C = ∫⁻ x : ℝ, ∫⁻ u : ℝ, B.indicator (1 : ℝ → ℝ≥0∞) u *
      A.indicator 1 x * (Neg.neg ⁻¹' C).indicator 1 (u - x) := by
    refine lintegral_congr fun x ↦ ?_; rw [← lintegral_sub_left_eq_self _ x]
    refine lintegral_congr fun u ↦ ?_
    rw [sub_sub_cancel, show C.indicator (1 : ℝ → ℝ≥0∞) (x - u) =
      (Neg.neg ⁻¹' C).indicator 1 (u - x) by rw [← neg_sub u x]; rfl]; ring
  have hm : Measurable fun p : ℝ × ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) p.2 *
      A.indicator 1 p.1 * (Neg.neg ⁻¹' C).indicator 1 (p.2 - p.1) :=
    (((measurable_const.indicator hB).comp measurable_snd).mul
      ((measurable_const.indicator hA).comp measurable_fst)).mul
      ((measurable_const.indicator (measurable_neg hC)).comp (measurable_snd.sub measurable_fst))
  rw [hsh, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun u ↦ ?_; rw [← lintegral_sub_left_eq_self _ u]
  exact lintegral_congr fun y ↦ by rw [sub_sub_cancel]

private lemma rieszTriple_univ_right {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    rieszTriple A B univ = volume A * volume B := by
  rw [rieszTriple_eq_setLIntegral _ _ _ hA]
  simp_rw [Set.indicator_univ, Pi.one_apply, mul_one,
    lintegral_sub_left_eq_self (B.indicator (1 : ℝ → ℝ≥0∞)), lintegral_indicator_one hB,
    setLIntegral_const, mul_comm]

private lemma rieszTriple_univ_left {B C : Set ℝ} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszTriple univ B C = volume B * volume C := by
  rw [rieszTriple_symm_swap MeasurableSet.univ hB hC, rieszTriple_univ_right hC (measurable_neg hB),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage hB.nullMeasurableSet,
    mul_comm]

private lemma rieszTriple_univ_mid {A C : Set ℝ} (hA : MeasurableSet A) (hC : MeasurableSet C) :
    rieszTriple A univ C = volume A * volume C := by
  rw [rieszTriple_symm_mid hA MeasurableSet.univ hC, rieszTriple_univ_left hA (measurable_neg hC),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage hC.nullMeasurableSet]

private lemma inner_Ioo_conv (s ρ x : ℝ) :
    (∫⁻ y : ℝ, (Ioo (-s) s).indicator (1 : ℝ → ℝ≥0∞) (x - y) * (Ioo (-ρ) ρ).indicator 1 y) =
      ENNReal.ofReal (min (min (2 * s) (2 * ρ)) (s + ρ - |x|)) := by
  have hfun : (fun y : ℝ ↦ (Ioo (-s) s).indicator (1 : ℝ → ℝ≥0∞) (x - y) *
        (Ioo (-ρ) ρ).indicator 1 y) = (Ioo (x - s) (x + s) ∩ Ioo (-ρ) ρ).indicator 1 := by
    ext y
    have hm : (-s < x - y ∧ x - y < s) ↔ (x - s < y ∧ y < x + s) :=
      ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp only [Set.indicator, Pi.one_apply, mem_inter_iff, mem_Ioo, hm]; split_ifs <;> simp_all
  rw [hfun, lintegral_indicator_one (measurableSet_Ioo.inter measurableSet_Ioo),
    Ioo_inter_Ioo, Real.volume_Ioo]
  congr 1; change min (x + s) ρ - max (x - s) (-ρ) = min (min (2 * s) (2 * ρ)) (s + ρ - |x|)
  rw [sub_eq_add_neg, ← min_neg_neg, min_add, add_min, add_min, neg_neg,
    show x + s + -(x - s) = 2 * s by ring, show ρ + ρ = 2 * ρ by ring,
    show ρ + -(x - s) = s + ρ + -x by ring, show x + s + ρ = s + ρ + x by ring,
    show min (min (2 * s) (s + ρ + x)) (min (s + ρ + -x) (2 * ρ)) =
      min (min (2 * s) (2 * ρ)) (min (s + ρ + -x) (s + ρ + x)) by ac_rfl,
    ← add_min, show min (-x) x = -|x| by rw [abs_eq_max_neg, ← min_neg_neg, neg_neg, min_comm],
    ← sub_eq_add_neg]

private lemma Ioo_ae_eq_union_Ioo {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    (Ioo a b : Set ℝ) =ᵐ[volume] Ioo a m ∪ Ioo m b :=
  MeasureTheory.ae_eq_set.2 ⟨measure_mono_null (t := {m}) (fun _ ⟨⟨h1, h2⟩, hnot⟩ ↦ by
    simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
    exact le_antisymm (hnot.2.resolve_right (not_le.2 h2)) (hnot.1.resolve_left (not_le.2 h1)))
    (measure_singleton _), by
    rw [Set.sdiff_eq_empty.2 (union_subset (Ioo_subset_Ioo_right hmb) (Ioo_subset_Ioo_left ham)),
      measure_empty]⟩

private lemma rieszTriple_Ioo_center_scale_le {c₁ c₂ c₃ r₁ r₂ r₃ t : ℝ}
    (hr₁ : 0 ≤ r₁) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rieszTriple (Ioo (c₁ - r₁) (c₁ + r₁)) (Ioo (c₂ - r₂) (c₂ + r₂))
        (Ioo (c₃ - r₃) (c₃ + r₃)) ≤
      rieszTriple (Ioo (t * c₁ - r₁) (t * c₁ + r₁))
        (Ioo (t * c₂ - r₂) (t * c₂ + r₂)) (Ioo (t * c₃ - r₃) (t * c₃ + r₃)) := by
  have hIoo : ∀ u d a b : ℝ, u + d ∈ Ioo a b ↔ u ∈ Ioo (a - d) (b - d) := fun _ _ _ _ ↦ by
    simp only [mem_Ioo]; constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
  have hshift : ∀ a₁ a₂ a₃ : ℝ,
      rieszTriple (Ioo (a₁ - r₁) (a₁ + r₁)) (Ioo (a₂ - r₂) (a₂ + r₂)) (Ioo (a₃ - r₃) (a₃ + r₃)) =
        rieszTriple (Ioo ((a₁ - a₂ - a₃) - r₁) ((a₁ - a₂ - a₃) + r₁))
          (Ioo (-r₂) r₂) (Ioo (-r₃) r₃) := fun a₁ a₂ a₃ ↦ by
    rw [rieszTriple, ← lintegral_add_right_eq_self _ (a₂ + a₃)]
    refine lintegral_congr fun x ↦ ?_; rw [← lintegral_add_right_eq_self _ a₃]
    refine lintegral_congr fun y ↦ ?_
    have h2 : x + (a₂ + a₃) - (y + a₃) ∈ Ioo (a₂ - r₂) (a₂ + r₂) ↔ x - y ∈ Ioo (-r₂) r₂ := by
      rw [show x + (a₂ + a₃) - (y + a₃) = (x - y) + a₂ by ring, hIoo]; ring_nf
    simp only [Set.indicator, Pi.one_apply, hIoo, h2]; ring_nf
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (min (min (2 * r₂) (2 * r₃)) (r₂ + r₃ - |x|))
  have hcmp : ∀ a b L : ℝ, a ≤ b → 0 ≤ a + b →
      ∫⁻ x in Ioo b (b + L), g x ≤ ∫⁻ x in Ioo a (a + L), g x := fun a b L hab hsum ↦ by
    have htr : ∀ c : ℝ, ∫⁻ x in Ioo c (c + L), g x = ∫⁻ u in Ioo 0 L, g (c + u) := fun c ↦ by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_add_left_eq_self (fun x ↦ (Ioo c (c + L)).indicator g x) c]
      exact lintegral_congr fun u ↦ by
        simp only [Set.indicator, add_comm c u, hIoo u c, sub_self, add_sub_cancel_left]
    rw [htr, htr]
    refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (sub_le_sub_left ?_ _))
    rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ b + u), abs_le]
    exact ⟨by linarith [hu.1], by linarith⟩
  have heq_abs : ∀ z : ℝ, ∫⁻ x in Ioo (z - r₁) (z + r₁), g x =
      ∫⁻ x in Ioo (|z| - r₁) (|z| + r₁), g x := fun z ↦ by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_neg_eq_self]
      exact lintegral_congr fun x ↦ by
        have hm : -x ∈ Ioo (z - r₁) (z + r₁) ↔ x ∈ Ioo (-z - r₁) (-z + r₁) := by
          simp only [mem_Ioo]; constructor <;> intro ⟨u, v⟩ <;> constructor <;> linarith
        simp only [Set.indicator, g, hm, abs_neg]
  rw [hshift c₁ c₂ c₃, hshift (t * c₁) (t * c₂) (t * c₃),
    rieszTriple_eq_setLIntegral _ _ _ measurableSet_Ioo,
    rieszTriple_eq_setLIntegral _ _ _ measurableSet_Ioo]
  simp_rw [inner_Ioo_conv]; change (∫⁻ x in Ioo _ _, g x) ≤ ∫⁻ x in Ioo _ _, g x
  rw [heq_abs (c₁ - c₂ - c₃), heq_abs (t * c₁ - t * c₂ - t * c₃)]
  set z₁ := |t * c₁ - t * c₂ - t * c₃|; set z₂ := |c₁ - c₂ - c₃|
  have hz₁ : 0 ≤ z₁ := abs_nonneg _
  have hz : z₁ ≤ z₂ := by
    rw [show z₁ = t * z₂ by
      simp only [z₁, z₂, show t * c₁ - t * c₂ - t * c₃ = t * (c₁ - c₂ - c₃) by ring,
        abs_mul, abs_of_nonneg ht0]]
    exact mul_le_of_le_one_left (abs_nonneg _) ht1
  have hd : ∀ {u v w : ℝ}, Disjoint (Ioo u v) (Ioo v w) := fun {_ _ _} ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ (h1.2.trans h2.1).false
  rcases le_or_gt (z₂ - r₁) (z₁ + r₁) with hlap | hdisj
  · rw [setLIntegral_congr (Ioo_ae_eq_union_Ioo (by linarith) hlap),
      lintegral_union measurableSet_Ioo hd,
      setLIntegral_congr (Ioo_ae_eq_union_Ioo hlap (by linarith)),
      lintegral_union measurableSet_Ioo hd, add_comm (∫⁻ x in Ioo (z₂ - r₁) (z₁ + r₁), g x)]
    exact add_le_add_left (by
      simpa [add_assoc, sub_eq_add_neg, add_comm, add_left_comm] using
        hcmp (z₁ - r₁) (z₁ + r₁) (z₂ - z₁) (by linarith) (by linarith)) _
  · simpa [two_mul, add_assoc, sub_eq_add_neg, add_comm, add_left_comm] using
      hcmp (z₁ - r₁) (z₂ - r₁) (2 * r₁) (by linarith) (by linarith)

/-! ### Finite Disjoint Unions of Open Intervals and Center Contraction -/

private def unionIoo : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: L => Ioo p.1 p.2 ∪ unionIoo L

private lemma measurableSet_unionIoo (L : List (ℝ × ℝ)) : MeasurableSet (unionIoo L) := by
  induction L with | nil => exact .empty | cons _ _ ih => exact measurableSet_Ioo.union ih

private def IsDisjIoo (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧ L.Pairwise (fun p q ↦ p.2 ≤ q.1)

private def IsStrictDisjIoo (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧ L.Pairwise (fun p q ↦ p.2 < q.1)

private lemma IsDisjIoo.disjoint_head {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (h : IsDisjIoo (p :: L)) : Disjoint (Ioo p.1 p.2) (unionIoo L) := by
  have hmem : ∀ {M : List (ℝ × ℝ)} {x : ℝ}, x ∈ unionIoo M → ∃ q ∈ M, x ∈ Ioo q.1 q.2 := by
    intro M x; induction M with
    | nil => exact False.elim
    | cons q M ih => rintro (hx | hx); · exact ⟨q, List.mem_cons_self, hx⟩
                     · obtain ⟨r, hr, hxr⟩ := ih hx; exact ⟨r, List.mem_cons_of_mem _ hr, hxr⟩
  exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ by
    obtain ⟨q, hq, hxq⟩ := hmem hx2
    exact (hx1.2.trans_le (((List.pairwise_cons.1 h.2).1 q hq).trans hxq.1.le)).false

private lemma volume_unionIoo {L : List (ℝ × ℝ)} (h : IsDisjIoo L) :
    volume (unionIoo L) = (L.map fun p ↦ ENNReal.ofReal (p.2 - p.1)).sum := by
  induction L with
  | nil => simp [unionIoo]
  | cons p L ih =>
    rw [unionIoo, measure_union h.disjoint_head (measurableSet_unionIoo L), Real.volume_Ioo,
      ih ⟨fun q hq ↦ h.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.1 h.2).2⟩,
      List.map_cons, List.sum_cons]

private lemma rieszTriple_union_left {A₁ A₂ B C : Set ℝ}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂) :
    rieszTriple (A₁ ∪ A₂) B C = rieszTriple A₁ B C + rieszTriple A₂ B C := by
  rw [rieszTriple_eq_setLIntegral _ _ _ (hA₁.union hA₂), rieszTriple_eq_setLIntegral _ _ _ hA₁,
    rieszTriple_eq_setLIntegral _ _ _ hA₂, lintegral_union hA₂ hdisj]

private lemma rieszTriple_union_mid {A B₁ B₂ C : Set ℝ}
    (hA : MeasurableSet A) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hC : MeasurableSet C) (hdisj : Disjoint B₁ B₂) :
    rieszTriple A (B₁ ∪ B₂) C = rieszTriple A B₁ C + rieszTriple A B₂ C := by
  rw [rieszTriple_symm_mid hA (hB₁.union hB₂) hC, rieszTriple_union_left hB₁ hB₂ hdisj,
    ← rieszTriple_symm_mid hA hB₁ hC, ← rieszTriple_symm_mid hA hB₂ hC]

private lemma rieszTriple_union_right {A B C₁ C₂ : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC₁ : MeasurableSet C₁)
    (hC₂ : MeasurableSet C₂) (hdisj : Disjoint C₁ C₂) :
    rieszTriple A B (C₁ ∪ C₂) = rieszTriple A B C₁ + rieszTriple A B C₂ := by
  rw [rieszTriple_symm_swap hA hB (hC₁.union hC₂), rieszTriple_union_left hC₁ hC₂ hdisj,
    ← rieszTriple_symm_swap hA hB hC₁, ← rieszTriple_symm_swap hA hB hC₂]

private def scaleIoo (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (t * ((p.1 + p.2) / 2) - (p.2 - p.1) / 2, t * ((p.1 + p.2) / 2) + (p.2 - p.1) / 2)

private lemma rieszTriple_unionIoo_scale_le {LA LB LC : List (ℝ × ℝ)} {t : ℝ}
    (hA : IsDisjIoo LA) (hB : IsDisjIoo LB) (hC : IsDisjIoo LC)
    (hAs : IsDisjIoo (LA.map (scaleIoo t))) (hBs : IsDisjIoo (LB.map (scaleIoo t)))
    (hCs : IsDisjIoo (LC.map (scaleIoo t))) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rieszTriple (unionIoo LA) (unionIoo LB) (unionIoo LC) ≤
      rieszTriple (unionIoo (LA.map (scaleIoo t)))
        (unionIoo (LB.map (scaleIoo t))) (unionIoo (LC.map (scaleIoo t))) := by
  have tail : ∀ {p : ℝ × ℝ} {L : List (ℝ × ℝ)}, IsDisjIoo (p :: L) → IsDisjIoo L := fun h ↦
    ⟨fun q hq ↦ h.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.1 h.2).2⟩
  have hcr : ∀ u : ℝ × ℝ, Ioo u.1 u.2 =
      Ioo ((u.1 + u.2) / 2 - (u.2 - u.1) / 2) ((u.1 + u.2) / 2 + (u.2 - u.1) / 2) :=
    fun _ ↦ by ring_nf
  induction LA with
  | nil => simp [unionIoo, rieszTriple]
  | cons p LA ihA =>
    rw [List.map_cons, unionIoo, unionIoo,
      rieszTriple_union_left measurableSet_Ioo (measurableSet_unionIoo LA) hA.disjoint_head,
      rieszTriple_union_left measurableSet_Ioo (measurableSet_unionIoo _) hAs.disjoint_head]
    refine add_le_add ?_ (ihA (tail hA) (tail hAs)); clear ihA
    induction LB with
    | nil => simp [unionIoo, rieszTriple]
    | cons q LB ihB =>
      rw [List.map_cons, unionIoo, unionIoo,
        rieszTriple_union_mid measurableSet_Ioo measurableSet_Ioo (measurableSet_unionIoo LB)
          (measurableSet_unionIoo LC) hB.disjoint_head,
        rieszTriple_union_mid measurableSet_Ioo measurableSet_Ioo (measurableSet_unionIoo _)
          (measurableSet_unionIoo _) hBs.disjoint_head]
      refine add_le_add ?_ (ihB (tail hB) (tail hBs)); clear ihB
      induction LC with
      | nil => simp [unionIoo, rieszTriple]
      | cons r LC ihC =>
        rw [List.map_cons, unionIoo, unionIoo,
          rieszTriple_union_right measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
            (measurableSet_unionIoo LC) hC.disjoint_head,
          rieszTriple_union_right measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
            (measurableSet_unionIoo _) hCs.disjoint_head]
        refine add_le_add ?_ (ihC (tail hC) (tail hCs))
        rw [hcr p, hcr q, hcr r]
        exact rieszTriple_Ioo_center_scale_le (by linarith [hA.1 p List.mem_cons_self]) ht0 ht1

private def mergeTouching : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p :: q :: L =>
    if p.2 = q.1 then mergeTouching ((p.1, q.2) :: L) else p :: mergeTouching (q :: L)
termination_by L => L.length

private lemma mergeTouching_spec {L : List (ℝ × ℝ)} (h : IsDisjIoo L) :
    (mergeTouching L).length ≤ L.length ∧ IsStrictDisjIoo (mergeTouching L) ∧
      unionIoo (mergeTouching L) =ᵐ[volume] unionIoo L ∧
      ∀ c : ℝ, (∀ q ∈ L, c < q.1) → ∀ r ∈ mergeTouching L, c < r.1 := by
  match L with
  | [] => simp [mergeTouching, IsStrictDisjIoo]
  | [p] =>
    exact ⟨by simp [mergeTouching], ⟨by simpa [mergeTouching] using h.1, by simp [mergeTouching]⟩,
      by simp [mergeTouching], fun _ hc ↦ by simpa [mergeTouching] using hc⟩
  | p :: q :: L =>
    have hp := h.1 p List.mem_cons_self; have hp_le := (List.pairwise_cons.1 h.2).1
    have hq := h.1 q (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [mergeTouching]; split_ifs with heq
    · have hm : IsDisjIoo ((p.1, q.2) :: L) :=
        ⟨fun r hr ↦ (List.mem_cons.1 hr).elim
            (· ▸ hp.trans ((hp_le q List.mem_cons_self).trans_lt hq))
            (fun hr' ↦ h.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))),
          List.pairwise_cons.2 (List.pairwise_cons.1 (List.pairwise_cons.1 h.2).2)⟩
      obtain ⟨hlen, hs, hae, hgt⟩ := mergeTouching_spec hm
      refine ⟨hlen.trans (by simp), hs, hae.trans ?_, fun c hc ↦
        hgt c fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hc p List.mem_cons_self)
          (fun hr' ↦ hc r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr')))⟩
      simp only [unionIoo]; rw [← union_assoc]
      exact EventuallyEqSet.union
        (heq ▸ Ioo_ae_eq_union_Ioo hp.le (heq ▸ hq.le)) EventuallyEqSet.rfl
    · have htail : IsDisjIoo (q :: L) :=
        ⟨fun r hr ↦ h.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.1 h.2).2⟩
      obtain ⟨hlen, hrec, hae, hgt⟩ := mergeTouching_spec htail
      have hq_le := (List.pairwise_cons.1 htail.2).1
      have hp_lt : ∀ s ∈ q :: L, p.2 < s.1 := fun s hs ↦ (List.mem_cons.1 hs).elim
        (· ▸ lt_of_le_of_ne (hp_le q List.mem_cons_self) heq)
        (fun hs' ↦ (hp_le q List.mem_cons_self).trans_lt (hq.trans_le (hq_le s hs')))
      exact ⟨Nat.add_le_add_right hlen 1,
        ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hp) (hrec.1 r),
          List.pairwise_cons.2 ⟨hgt p.2 hp_lt, hrec.2⟩⟩,
        EventuallyEqSet.union EventuallyEqSet.rfl hae,
        fun c hc r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hc p List.mem_cons_self)
          (hgt c (fun s hs ↦ hc s (List.mem_cons_of_mem _ hs)) r)⟩
termination_by L.length

private def collisionTimes : List (ℝ × ℝ) → List ℝ
  | [] | [_] => []
  | p :: q :: L =>
    ((p.2 - p.1) + (q.2 - q.1)) / ((q.1 + q.2) - (p.1 + p.2)) :: collisionTimes (q :: L)

private lemma collisionTimes_mem_Ioo {L : List (ℝ × ℝ)} (h : IsStrictDisjIoo L)
    {t : ℝ} (ht : t ∈ collisionTimes L) : 0 < t ∧ t < 1 := by
  match L with
  | [] | [_] => cases ht
  | p :: q :: L =>
    rcases List.mem_cons.1 ht with rfl | ht
    · have hp := h.1 p List.mem_cons_self
      have hq := h.1 q (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpq := (List.pairwise_cons.1 h.2).1 q List.mem_cons_self
      have hnum : 0 < (p.2 - p.1) + (q.2 - q.1) := by linarith
      have hden : (p.2 - p.1) + (q.2 - q.1) < (q.1 + q.2) - (p.1 + p.2) := by linarith
      exact ⟨div_pos hnum (hnum.trans hden), (div_lt_one (hnum.trans hden)).2 hden⟩
    · exact collisionTimes_mem_Ioo
        ⟨fun r hr ↦ h.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.1 h.2).2⟩ ht

private lemma scaleIoo_spec {L : List (ℝ × ℝ)} (h : IsStrictDisjIoo L) {t : ℝ}
    (ht : ∀ s ∈ collisionTimes L, s ≤ t) :
    IsDisjIoo (L.map (scaleIoo t)) ∧
      (t ∈ collisionTimes L → (mergeTouching (L.map (scaleIoo t))).length < L.length) := by
  match L with
  | [] => exact ⟨⟨by simp, List.Pairwise.nil⟩, by simp [collisionTimes]⟩
  | [p] =>
    exact ⟨⟨fun r hr ↦ by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr
      rw [hr]; simp only [scaleIoo]; linarith [h.1 p List.mem_cons_self],
      List.pairwise_singleton _ _⟩, by simp [collisionTimes]⟩
  | p :: q :: L =>
    have htail : IsStrictDisjIoo (q :: L) :=
      ⟨fun r hr ↦ h.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.1 h.2).2⟩
    obtain ⟨hrec, hlt⟩ := scaleIoo_spec htail fun s hs ↦ ht s (by simp [collisionTimes, hs])
    have hp := h.1 p List.mem_cons_self
    have hq := h.1 q (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpq := (List.pairwise_cons.1 h.2).1 q List.mem_cons_self
    have hmul : (p.2 - p.1) + (q.2 - q.1) ≤ t * ((q.1 + q.2) - (p.1 + p.2)) :=
      (div_le_iff₀ (by linarith)).1 (ht _ (by simp [collisionTimes]))
    have hstep : (scaleIoo t p).2 ≤ (scaleIoo t q).1 := by simp only [scaleIoo]; linarith
    have hps : (scaleIoo t p).1 < (scaleIoo t p).2 := by simp only [scaleIoo]; linarith
    have hqs : (scaleIoo t q).1 < (scaleIoo t q).2 := by simp only [scaleIoo]; linarith
    have hdisj : IsDisjIoo ((p :: q :: L).map (scaleIoo t)) := by
      simp only [List.map_cons] at hrec ⊢
      exact ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hps) (hrec.1 r),
        List.pairwise_cons.2 ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hstep) fun hr' ↦
          hstep.trans (hqs.le.trans ((List.pairwise_cons.1 hrec.2).1 r hr')), hrec.2⟩⟩
    refine ⟨hdisj, fun hmem ↦ ?_⟩
    simp only [List.map_cons, mergeTouching]; split_ifs with heq
    · have hm : IsDisjIoo (((scaleIoo t p).1, (scaleIoo t q).2) :: L.map (scaleIoo t)) :=
        ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ by linarith)
            (fun hr' ↦ hrec.1 r (List.mem_cons_of_mem _ hr')),
          List.pairwise_cons.2 (List.pairwise_cons.1 (List.pairwise_cons.1 hdisj.2).2)⟩
      exact (mergeTouching_spec hm).1.trans_lt (by simp)
    · rcases List.mem_cons.1 hmem with rfl | hmem
      · exfalso; apply heq
        have hden : (q.1 + q.2) - (p.1 + p.2) ≠ 0 := by linarith
        simp only [scaleIoo]; field_simp [hden]; ring
      · exact Nat.add_lt_add_right (hlt hmem) 1

private lemma eball_zero_half_ofReal (r : ℝ) (hr : 0 ≤ r) :
    eball (0 : ℝ) (ENNReal.ofReal r / 2) = Ioo (-(r / 2)) (r / 2) := by
  rw [show ENNReal.ofReal r / 2 = ENNReal.ofReal (r / 2) by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat],
    ENNReal.ofReal_eq_coe_nnreal (by linarith), Metric.eball_coe, Real.ball_eq_Ioo]; simp

private lemma volume_eball_half (r : ℝ≥0∞) : volume (eball (0 : ℝ) (r / 2)) = r := by
  rw [Real.volume_eball, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma rieszTriple_unionIoo_le {LA LB LC : List (ℝ × ℝ)}
    (hA : IsStrictDisjIoo LA) (hB : IsStrictDisjIoo LB) (hC : IsStrictDisjIoo LC) :
    rieszTriple (unionIoo LA) (unionIoo LB) (unionIoo LC) ≤
      rieszTriple (eball (0 : ℝ) (volume (unionIoo LA) / 2))
        (eball (0 : ℝ) (volume (unionIoo LB) / 2))
        (eball (0 : ℝ) (volume (unionIoo LC) / 2)) := by
  induction hlen : LA.length + LB.length + LC.length using Nat.strong_induction_on
      generalizing LA LB LC with
  | ind n ih =>
    by_cases hempty : LA = [] ∨ LB = [] ∨ LC = []
    · rcases hempty with rfl | rfl | rfl <;> simp [unionIoo, rieszTriple]
    push Not at hempty; rcases hempty with ⟨hAne, hBne, hCne⟩
    by_cases hsingle : LA.length ≤ 1 ∧ LB.length ≤ 1 ∧ LC.length ≤ 1
    · match LA, LB, LC with
      | [p], [q], [r] =>
        have h1 : ∀ {u : ℝ × ℝ}, u.1 < u.2 →
            eball (0 : ℝ) (volume (unionIoo [u]) / 2) = unionIoo ([u].map (scaleIoo 0)) ∧
              IsDisjIoo ([u].map (scaleIoo 0)) := fun {u} hu ↦
          ⟨by simp only [unionIoo, union_empty, Real.volume_Ioo, List.map_cons, List.map_nil,
                scaleIoo, zero_mul, zero_sub, zero_add]
              exact eball_zero_half_ofReal (u.2 - u.1) (by linarith),
           (scaleIoo_spec ⟨by simpa using hu, List.pairwise_singleton _ _⟩
             (by simp [collisionTimes])).1⟩
        rw [(h1 (hA.1 p List.mem_cons_self)).1, (h1 (hB.1 q List.mem_cons_self)).1,
          (h1 (hC.1 r List.mem_cons_self)).1]
        exact rieszTriple_unionIoo_scale_le ⟨hA.1, hA.2.imp le_of_lt⟩ ⟨hB.1, hB.2.imp le_of_lt⟩
          ⟨hC.1, hC.2.imp le_of_lt⟩ (h1 (hA.1 p List.mem_cons_self)).2
          (h1 (hB.1 q List.mem_cons_self)).2 (h1 (hC.1 r List.mem_cons_self)).2 le_rfl zero_le_one
      | [], _, _ | _, [], _ | _, _, [] => simp_all
      | _ :: _ :: _, _, _ | _, _ :: _ :: _, _ | _, _, _ :: _ :: _ => simp at hsingle
    · set times := collisionTimes LA ++ collisionTimes LB ++ collisionTimes LC
      have hne : times ≠ [] := fun h ↦ by
        have hct : ∀ {L : List (ℝ × ℝ)}, collisionTimes L = [] → L.length ≤ 1 := fun {L} hc ↦ by
          match L with | [] | [_] => simp | _ :: _ :: _ => simp [collisionTimes] at hc
        simp only [times, List.append_eq_nil_iff] at h
        exact hsingle ⟨hct h.1.1, hct h.1.2, hct h.2⟩
      have hneF : times.toFinset.Nonempty := (List.toFinset_nonempty_iff times).2 hne
      set t := times.toFinset.max' hneF
      have ht_mem : t ∈ collisionTimes LA ∨ t ∈ collisionTimes LB ∨ t ∈ collisionTimes LC := by
        have hm : t ∈ times := List.mem_toFinset.1 (Finset.max'_mem _ hneF)
        simpa [times, or_assoc] using hm
      have ht_max : ∀ s ∈ times, s ≤ t := fun s hs ↦ Finset.le_max' _ s (List.mem_toFinset.2 hs)
      have ht_Ioo : 0 < t ∧ t < 1 := ht_mem.elim (collisionTimes_mem_Ioo hA) fun h ↦
        h.elim (collisionTimes_mem_Ioo hB) (collisionTimes_mem_Ioo hC)
      obtain ⟨hAs, hAlt⟩ := scaleIoo_spec hA fun s hs ↦ ht_max s (by simp [times, hs])
      obtain ⟨hBs, hBlt⟩ := scaleIoo_spec hB fun s hs ↦ ht_max s (by simp [times, hs])
      obtain ⟨hCs, hClt⟩ := scaleIoo_spec hC fun s hs ↦ ht_max s (by simp [times, hs])
      obtain ⟨hAle, hAs', hAae, -⟩ := mergeTouching_spec hAs
      obtain ⟨hBle, hBs', hBae, -⟩ := mergeTouching_spec hBs
      obtain ⟨hCle, hCs', hCae, -⟩ := mergeTouching_spec hCs
      have hlen_lt : (mergeTouching (LA.map (scaleIoo t))).length +
          (mergeTouching (LB.map (scaleIoo t))).length +
          (mergeTouching (LC.map (scaleIoo t))).length < n := by
        rw [List.length_map] at hAle hBle hCle
        rcases ht_mem with h | h | h
        · have := hAlt h; omega
        · have := hBlt h; omega
        · have := hClt h; omega
      have hvol_eq : ∀ {L : List (ℝ × ℝ)}, IsStrictDisjIoo L → IsDisjIoo (L.map (scaleIoo t)) →
          volume (unionIoo (mergeTouching (L.map (scaleIoo t)))) = volume (unionIoo L) :=
        fun hL hLs ↦ by
          rw [measure_congr (mergeTouching_spec hLs).2.2.1, volume_unionIoo hLs,
            volume_unionIoo ⟨hL.1, hL.2.imp le_of_lt⟩, List.map_map]
          congr 1; exact List.map_congr_left fun _ _ ↦ by
            simp only [Function.comp, scaleIoo]; ring_nf
      exact ((rieszTriple_unionIoo_scale_le ⟨hA.1, hA.2.imp le_of_lt⟩ ⟨hB.1, hB.2.imp le_of_lt⟩
          ⟨hC.1, hC.2.imp le_of_lt⟩ hAs hBs hCs ht_Ioo.1.le ht_Ioo.2.le).trans_eq
        (rieszTriple_congr_ae hAae hBae hCae).symm).trans <|
        (ih _ hlen_lt hAs' hBs' hCs' rfl).trans_eq (by
          rw [hvol_eq hA hAs, hvol_eq hB hBs, hvol_eq hC hCs])

/-! ### Approximation of Null-Measurable Sets by Finite Disjoint Unions of Open Intervals -/

private def insertIoo (a b : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(a, b)]
  | p :: L =>
    if b < p.1 then (a, b) :: p :: L
    else if p.2 < a then p :: insertIoo a b L
    else insertIoo (min a p.1) (max b p.2) L

private lemma insertIoo_spec {a b : ℝ} (hab : a < b) {L : List (ℝ × ℝ)} (hL : IsStrictDisjIoo L) :
    IsStrictDisjIoo (insertIoo a b L) ∧
      unionIoo (insertIoo a b L) =ᵐ[volume] Ioo a b ∪ unionIoo L ∧
      ∀ c : ℝ, c < a → (∀ q ∈ L, c < q.1) → ∀ r ∈ insertIoo a b L, c < r.1 := by
  induction L generalizing a b with
  | nil =>
    exact ⟨⟨by simpa [insertIoo] using hab, List.pairwise_singleton _ _⟩,
      by simp [insertIoo, unionIoo], fun _ hc _ ↦ by simpa [insertIoo] using hc⟩
  | cons p L ih =>
    have htail : IsStrictDisjIoo L :=
      ⟨fun q hq ↦ hL.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.1 hL.2).2⟩
    simp only [insertIoo]; split_ifs with h1 h2
    · exact ⟨⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hab) (hL.1 r),
        List.pairwise_cons.2 ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ h1) fun hr' ↦
          h1.trans ((hL.1 p List.mem_cons_self).trans ((List.pairwise_cons.1 hL.2).1 r hr')),
          hL.2⟩⟩, EventuallyEqSet.rfl,
        fun _ hc hM r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hc) (hM r)⟩
    · obtain ⟨hrec, hae, hgt⟩ := ih hab htail
      exact ⟨⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hL.1 p List.mem_cons_self) (hrec.1 r),
          List.pairwise_cons.2 ⟨hgt p.2 h2 (List.pairwise_cons.1 hL.2).1, hrec.2⟩⟩,
        (EventuallyEqSet.union EventuallyEqSet.rfl hae).trans (by simp [unionIoo, union_left_comm]),
        fun c hc hM r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hM p List.mem_cons_self)
          (hgt c hc (fun q hq ↦ hM q (List.mem_cons_of_mem _ hq)) r)⟩
    · obtain ⟨hrec, hae, hgt⟩ :=
        ih ((min_le_left a p.1).trans_lt (hab.trans_le (le_max_left b p.2))) htail
      refine ⟨hrec, hae.trans ?_, fun c hc hM ↦ hgt c (lt_min hc (hM p List.mem_cons_self))
        (fun q hq ↦ hM q (List.mem_cons_of_mem _ hq))⟩
      simp only [unionIoo]; rw [← union_assoc]
      refine EventuallyEqSet.union (MeasureTheory.ae_eq_set.2 ⟨?_, ?_⟩) EventuallyEqSet.rfl
      · refine measure_mono_null (t := ({b, p.2} : Set ℝ)) (fun x ⟨⟨hx1, hx2⟩, hnot⟩ ↦ ?_)
          ((Set.toFinite _).measure_zero volume)
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        rcases lt_or_ge a x with hax | hxa
        · have hbx := hnot.1.resolve_left (not_le.2 hax)
          rcases lt_or_ge p.1 x with hpx | hxp
          · exact absurd (max_le hbx (hnot.2.resolve_left (not_le.2 hpx))) (not_le.2 hx2)
          · exact Or.inl (le_antisymm (hxp.trans (not_lt.1 h1)) hbx)
        · exact Or.inr (le_antisymm (hxa.trans (not_lt.1 h2))
            (hnot.2.resolve_left (not_le.2 ((min_lt_iff.1 hx1).resolve_left (not_lt.2 hxa)))))
      · rw [Set.sdiff_eq_empty.2 (union_subset (Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _))
          (Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _))), measure_empty]

private lemma exists_strictDisjIoo_symmDiff_lt {A : Set ℝ} (hA : MeasurableSet A)
    (hAfin : volume A ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : List (ℝ × ℝ), IsStrictDisjIoo L ∧ volume (A ∆ unionIoo L) < ε := by
  have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩
  obtain ⟨U, hAU, hUopen, hUfin, hUdiff⟩ := hA.exists_isOpen_sdiff_lt hAfin hε2
  let P : Set (ℚ × ℚ) := {q | q.1 < q.2 ∧ Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ q ∈ P, Ioo (q.1 : ℝ) (q.2 : ℝ) := by
    ext x; simp only [mem_iUnion, exists_prop, P, mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨_, hsub⟩, hxq⟩ ↦ hsub hxq⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUopen x hx; rw [Real.ball_eq_Ioo] at hball
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self x hδ)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    exact ⟨(q₁, q₂), ⟨Rat.cast_lt.1 (hq₁b.trans hq₂a),
      (Ioo_subset_Ioo hq₁a.le hq₂b.le).trans hball⟩, hq₁b, hq₂a⟩
  rcases eq_empty_or_nonempty P with hPempty | hPne
  · exact ⟨[], ⟨by simp, List.Pairwise.nil⟩, by
      simpa [subset_empty_iff.1 ((by rw [hU_eq, hPempty]; simp : U = ∅) ▸ hAU), unionIoo] using hε⟩
  · obtain ⟨e, he⟩ := (Set.to_countable P).exists_eq_range hPne
    let S : ℕ → Set ℝ := fun n ↦ ⋃ k ∈ Finset.range n, Ioo ((e k).1 : ℝ) ((e k).2 : ℝ)
    have hS_mono : Monotone S := fun _ _ hmn ↦ biUnion_subset_biUnion_left fun _ hk ↦
      Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le hmn)
    have hS_union : ⋃ n, S n = U := by
      rw [hU_eq, he]; ext x; simp only [S, mem_iUnion, Finset.mem_range, exists_prop, mem_range]
      exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨e k, ⟨k, rfl⟩, h⟩,
        fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩
    obtain ⟨n, hn⟩ : ∃ n, volume (U \ S n) < ε / 2 := by
      rcases eq_or_ne (volume U) 0 with hU0 | hUpos
      · exact ⟨0, (measure_mono sdiff_subset).trans_lt (hU0.symm ▸ pos_iff_ne_zero.2 hε2)⟩
      · obtain ⟨n, hn⟩ := lt_iSup_iff.1 (by
          rw [← hS_mono.measure_iUnion, hS_union]
          exact ENNReal.sub_lt_self hUfin.ne hUpos hε2 : volume U - ε / 2 < ⨆ n, volume (S n))
        have hsub : S n ⊆ U := hS_union ▸ subset_iUnion S n
        have hfin : volume (S n) ≠ ∞ := ((measure_mono hsub).trans_lt hUfin).ne
        refine ⟨n, ?_⟩
        rw [measure_sdiff hsub (MeasurableSet.biUnion (Finset.range n).countable_toSet
            fun _ _ ↦ measurableSet_Ioo).nullMeasurableSet hfin,
          ENNReal.sub_lt_iff_lt_right hfin (measure_mono hsub)]
        rcases le_or_gt (ε / 2) (volume U) with hle | hgt
        · rwa [ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top hUfin.ne hle) hle, add_comm] at hn
        · exact hgt.trans_le (le_add_right le_rfl)
    have hSlist : ∀ m, ∃ L, IsStrictDisjIoo L ∧ unionIoo L =ᵐ[volume] S m := fun m ↦ by
      induction m with
      | zero => exact ⟨[], ⟨by simp, List.Pairwise.nil⟩, by simp [S, unionIoo]⟩
      | succ k ih =>
        obtain ⟨L, hL, hLae⟩ := ih
        obtain ⟨hs, hae, -⟩ := insertIoo_spec
          (Rat.cast_lt.2 ((he ▸ mem_range_self k : e k ∈ P).1)) hL
        exact ⟨insertIoo (e k).1 (e k).2 L, hs, by
          simp only [S, Finset.range_add_one, Finset.set_biUnion_insert]
          exact hae.trans (EventuallyEqSet.union EventuallyEqSet.rfl hLae)⟩
    obtain ⟨L, hLs, hLae⟩ := hSlist n
    have hsub : S n ⊆ U := hS_union ▸ subset_iUnion S n
    refine ⟨L, hLs, ((measure_symmDiff_le A U (unionIoo L)).trans
      (add_le_add_right (measure_symmDiff_le U (S n) (unionIoo L)) _)).trans_lt ?_⟩
    rw [measure_symmDiff_eq_zero_iff.2 hLae.symm, add_zero, symmDiff_def,
      Set.sdiff_eq_empty.2 hAU, empty_union, symmDiff_def, Set.sdiff_eq_empty.2 hsub, union_empty]
    exact (ENNReal.add_lt_add hUdiff hn).trans_eq (ENNReal.add_halves ε)

/-! ### `L¹` Continuity and Set-Level 1D Riesz Rearrangement Inequality -/

private lemma rieszTriple_le_add_symmDiff {A₁ A₂ B₁ B₂ C₁ C₂ : Set ℝ}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂) :
    rieszTriple A₁ B₁ C₁ ≤
      rieszTriple A₂ B₂ C₂ + volume (A₁ ∆ A₂) * volume B₁ +
        volume (B₁ ∆ B₂) * volume A₂ + volume (C₁ ∆ C₂) * volume A₂ := by
  have hsub : ∀ {X Y : Set ℝ}, X ⊆ Y ∪ (X \ Y) := fun {_ Y} x hx ↦ by
    by_cases h : x ∈ Y <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
  have h1 := (rieszTriple_mono (B₁ := B₁) (C₁ := C₁) hsub Subset.rfl Subset.rfl).trans <|
    (rieszTriple_union_left hA₂ (hA₁.diff hA₂) disjoint_sdiff_self_right).trans_le <|
      add_le_add_right ((rieszTriple_mono Subset.rfl Subset.rfl (subset_univ _)).trans_eq
        (rieszTriple_univ_right (hA₁.diff hA₂) hB₁)) _
  have h2 := (rieszTriple_mono (A₁ := A₂) (C₁ := C₁) Subset.rfl hsub Subset.rfl).trans <|
    (rieszTriple_union_mid hA₂ hB₂ (hB₁.diff hB₂) hC₁ disjoint_sdiff_self_right).trans_le <|
      (add_le_add_right ((rieszTriple_mono Subset.rfl Subset.rfl (subset_univ _)).trans_eq
        (rieszTriple_univ_right hA₂ (hB₁.diff hB₂))) _).trans_eq (by rw [mul_comm])
  have h3 := (rieszTriple_mono (A₁ := A₂) (B₁ := B₂) Subset.rfl Subset.rfl hsub).trans <|
    (rieszTriple_union_right hA₂ hB₂ hC₂ (hC₁.diff hC₂) disjoint_sdiff_self_right).trans_le <|
      (add_le_add_right ((rieszTriple_mono Subset.rfl (subset_univ _) Subset.rfl).trans_eq
        (rieszTriple_univ_mid hA₂ (hC₁.diff hC₂))) _).trans_eq (by rw [mul_comm])
  exact (h1.trans (add_le_add_left (h2.trans (add_le_add_left h3 _)) _)).trans <| by
    rw [show ((rieszTriple A₂ B₂ C₂ + volume (C₁ \ C₂) * volume A₂) +
        volume (B₁ \ B₂) * volume A₂) + volume (A₁ \ A₂) * volume B₁ =
      rieszTriple A₂ B₂ C₂ + volume (A₁ \ A₂) * volume B₁ +
        volume (B₁ \ B₂) * volume A₂ + volume (C₁ \ C₂) * volume A₂ by ac_rfl]
    gcongr <;> exact subset_union_left

private lemma rieszTriple_measurable_finite {A B C : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAfin : volume A ≠ ∞) (hBfin : volume B ≠ ∞) (hCfin : volume C ≠ ∞) :
    rieszTriple A B C ≤
      rieszTriple (eball (0 : ℝ) (volume A / 2))
        (eball (0 : ℝ) (volume B / 2)) (eball (0 : ℝ) (volume C / 2)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set M : ℝ≥0∞ := volume A + volume B + volume C + 1
  have hMfin : M ≠ ∞ := by simp [M, hAfin, hBfin, hCfin]
  set δ : ℝ≥0∞ := min 1 ((ε : ℝ≥0∞) / (9 * M))
  have hδpos : 0 < δ := lt_min zero_lt_one <|
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMfin)
  obtain ⟨LA, hLA, hAδ⟩ := exists_strictDisjIoo_symmDiff_lt hA hAfin hδpos
  obtain ⟨LB, hLB, hBδ⟩ := exists_strictDisjIoo_symmDiff_lt hB hBfin hδpos
  obtain ⟨LC, hLC, hCδ⟩ := exists_strictDisjIoo_symmDiff_lt hC hCfin hδpos
  let A' := unionIoo LA; let B' := unionIoo LB; let C' := unionIoo LC
  let As := eball (0 : ℝ) (volume A / 2); let Bs := eball (0 : ℝ) (volume B / 2)
  let Cs := eball (0 : ℝ) (volume C / 2); let A's := eball (0 : ℝ) (volume A' / 2)
  let B's := eball (0 : ℝ) (volume B' / 2); let C's := eball (0 : ℝ) (volume C' / 2)
  have hvol_le : ∀ {S S' : Set ℝ}, volume (S ∆ S') ≤ δ → volume S' ≤ volume S + 1 :=
    fun {S _} hSδ ↦ ((measure_mono fun x hx ↦ by
        by_cases h : x ∈ S <;> [exact Or.inl h; exact Or.inr (Or.inr ⟨hx, h⟩)]).trans
      (measure_union_le _ _)).trans (add_le_add_right (hSδ.trans (min_le_left _ _)) _)
  have hA'vol : volume A' ≤ M :=
    (hvol_le hAδ.le).trans (add_le_add_left (le_add_right (le_add_right le_rfl)) _)
  have hBvol : volume B ≤ M :=
    (le_add_left le_rfl).trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
  have hB'svol : volume B's ≤ M := volume_eball_half _ ▸ (hvol_le hBδ.le).trans
    (add_le_add_left ((le_add_left le_rfl).trans (le_add_right le_rfl)) _)
  have hAsvol : volume As ≤ M := volume_eball_half _ ▸
    (le_add_right le_rfl).trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
  have hball_d : ∀ {S S' : Set ℝ}, volume (S ∆ S') < δ →
      volume (eball (0 : ℝ) (volume S' / 2) ∆ eball (0 : ℝ) (volume S / 2)) ≤ 2 * δ :=
    fun {S S'} h ↦ by
      have hle_c : ∀ {r₁ r₂ : ℝ≥0∞}, r₁ ≤ r₂ →
          volume (eball (0 : ℝ) (r₁ / 2) ∆ eball (0 : ℝ) (r₂ / 2)) ≤ r₂ - r₁ := fun {r₁ _} hle ↦ by
        have hsub := Metric.eball_subset_eball (x := (0 : ℝ)) (ENNReal.div_le_div_right hle 2)
        rw [symmDiff_def, Set.sdiff_eq_empty.2 hsub, empty_union]
        rcases eq_or_ne r₁ ∞ with rfl | hr₁; · simp [top_unique hle]
        rw [measure_sdiff hsub measurableSet_eball.nullMeasurableSet
          (by rw [volume_eball_half]; exact hr₁), volume_eball_half, volume_eball_half]
      have hbd : volume (eball (0 : ℝ) (volume S' / 2) ∆ eball (0 : ℝ) (volume S / 2)) ≤
          (volume S' - volume S) + (volume S - volume S') := by
        rcases le_total (volume S') (volume S) with hle | hle
        · exact (hle_c hle).trans (le_add_left le_rfl)
        · rw [symmDiff_comm]; exact (hle_c hle).trans (le_add_right le_rfl)
      exact hbd.trans <| (add_le_add le_measure_sdiff le_measure_sdiff).trans <|
        (add_le_add (measure_mono subset_union_right) (measure_mono subset_union_left)).trans <| by
          rw [← two_mul]; exact mul_le_mul_right h.le 2
  have hAd := hball_d hAδ; have hBd := hball_d hBδ; have hCd := hball_d hCδ
  have h1 : rieszTriple A B C ≤ rieszTriple A' B' C' + 3 * (δ * M) :=
    (rieszTriple_le_add_symmDiff hA (measurableSet_unionIoo LA) hB (measurableSet_unionIoo LB)
      hC (measurableSet_unionIoo LC)).trans <|
      (by gcongr : _ ≤ rieszTriple A' B' C' + δ * M + δ * M + δ * M).trans_eq (by ring)
  have h3 : rieszTriple A's B's C's ≤ rieszTriple As Bs Cs + 6 * (δ * M) :=
    (rieszTriple_le_add_symmDiff measurableSet_eball measurableSet_eball measurableSet_eball
      measurableSet_eball measurableSet_eball measurableSet_eball).trans <|
      (by gcongr : _ ≤ rieszTriple As Bs Cs + 2 * δ * M + 2 * δ * M + 2 * δ * M).trans_eq (by ring)
  have h9 : 9 * (δ * M) ≤ (ε : ℝ≥0∞) := by
    rw [show 9 * (δ * M) = δ * (9 * M) by ring]
    exact (mul_le_mul_left (min_le_right _ _) _).trans_eq
      (ENNReal.div_mul_cancel (mul_ne_zero (by norm_num) (by positivity))
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMfin))
  exact (h1.trans (add_le_add_left (rieszTriple_unionIoo_le hLA hLB hLC) _)).trans <|
    (add_le_add_left h3 _).trans <| by
      rw [show rieszTriple As Bs Cs + 6 * (δ * M) + 3 * (δ * M) =
        rieszTriple As Bs Cs + 9 * (δ * M) by ring]; exact add_le_add_right h9 _

/-- **One-dimensional Riesz rearrangement inequality for sets.** For any three null-measurable
subsets `A, B, C ⊆ ℝ`, replacing each set by the centered open extended ball
`Metric.eball (0 : ℝ) (volume S / 2)` of the same Lebesgue measure can only increase the triple
convolution integral. Holds unconditionally, including infinite-measure sets. -/
theorem lintegral_indicator_riesz_1d {A B C : Set ℝ}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hC : NullMeasurableSet C volume) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, (eball (0 : ℝ) (volume A / 2)).indicator 1 x *
        (eball (0 : ℝ) (volume B / 2)).indicator 1 (x - y) *
        (eball (0 : ℝ) (volume C / 2)).indicator 1 y := by
  obtain ⟨A₀, -, hA₀m, hA₀eq⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨B₀, -, hB₀m, hB₀eq⟩ := hB.exists_measurable_subset_ae_eq
  obtain ⟨C₀, -, hC₀m, hC₀eq⟩ := hC.exists_measurable_subset_ae_eq
  have htop : eball (0 : ℝ) (∞ / 2) = univ := by
    rw [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, Metric.eball_top]
  change rieszTriple A B C ≤ rieszTriple _ _ _
  rw [← rieszTriple_congr_ae hA₀eq hB₀eq hC₀eq,
    ← measure_congr hA₀eq, ← measure_congr hB₀eq, ← measure_congr hC₀eq]
  rcases eq_or_ne (volume A₀) ∞ with h | hAfin
  · rw [h, htop, rieszTriple_univ_left measurableSet_eball measurableSet_eball,
      volume_eball_half, volume_eball_half]
    exact (rieszTriple_mono (subset_univ _) Subset.rfl Subset.rfl).trans_eq
      (rieszTriple_univ_left hB₀m hC₀m)
  rcases eq_or_ne (volume B₀) ∞ with h | hBfin
  · rw [h, htop, rieszTriple_univ_mid measurableSet_eball measurableSet_eball,
      volume_eball_half, volume_eball_half]
    exact (rieszTriple_mono Subset.rfl (subset_univ _) Subset.rfl).trans_eq
      (rieszTriple_univ_mid hA₀m hC₀m)
  rcases eq_or_ne (volume C₀) ∞ with h | hCfin
  · rw [h, htop, rieszTriple_univ_right measurableSet_eball measurableSet_eball,
      volume_eball_half, volume_eball_half]
    exact (rieszTriple_mono Subset.rfl Subset.rfl (subset_univ _)).trans_eq
      (rieszTriple_univ_right hA₀m hB₀m)
  exact rieszTriple_measurable_finite hA₀m hB₀m hC₀m hAfin hBfin hCfin

/-! ### Functional One-Dimensional Riesz Rearrangement Inequality via Layer Cake -/

/-- On `(ℝ, volume)`, every strict superlevel set
`{x | t < TauCeti.schwarzRearrangement volume f x}` is the centered open extended ball
`Metric.eball (0 : ℝ) (volume {y | t < f y} / 2)`. -/
theorem setOf_lt_schwarzRearrangement_real (f : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    {x : ℝ | t < TauCeti.schwarzRearrangement volume f x} =
      eball (0 : ℝ) (volume {y : ℝ | t < f y} / 2) := by
  ext x
  rw [mem_ofPred_eq, TauCeti.lt_schwarzRearrangement_iff, Real.volume_ball, mem_eball,
    edist_zero_right, show ENNReal.ofReal (2 * ‖x‖) = 2 * ‖x‖ₑ by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Real.eNorm_eq_ofReal_abs,
        Real.norm_eq_abs]]
  rcases eq_or_ne (volume {y : ℝ | t < f y}) ∞ with htop | _
  · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    exact ⟨fun _ ↦ eNorm_lt_top, fun _ ↦ ENNReal.mul_lt_top ENNReal.ofNat_lt_top eNorm_lt_top⟩
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]

private lemma lintegral_triple_eq_layerCake {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        rieszTriple {x | ENNReal.ofReal r < f x}
          {z | ENNReal.ofReal s < g z} {y | ENNReal.ofReal t < h y} := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ind : ℝ≥0∞ → ℝ → ℝ≥0∞ := fun a u ↦ ({v : ℝ | ENNReal.ofReal v < a}).indicator 1 u
  have hm_ic : ∀ {α : Type} [MeasurableSpace α] {u : α → ℝ} {v : α → ℝ≥0∞},
      Measurable u → Measurable v → Measurable fun a ↦ ind (v a) (u a) := fun {_ _ u v} hu hv ↦ by
    rw [show (fun a ↦ ind (v a) (u a)) = {a | ENNReal.ofReal (u a) < v a}.indicator 1 from
      funext fun a ↦ by simp only [ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]]
    exact measurable_const.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp hu) hv)
  have hmi : ∀ a : ℝ≥0∞, Measurable (ind a) :=
    fun _ ↦ hm_ic (u := id) measurable_id measurable_const
  have hlayer : ∀ a : ℝ≥0∞, a = ∫⁻ r, ind a r ∂μI := fun a ↦ by
    have hm := measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := a))
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
    rcases eq_or_ne a ∞ with rfl | ha
    · rw [show {u : ℝ | ENNReal.ofReal u < ∞} ∩ Ioi (0 : ℝ) = Ioi 0 by ext; simp, Real.volume_Ioi]
    · rw [show {u : ℝ | ENNReal.ofReal u < a} ∩ Ioi (0 : ℝ) = Ioo 0 a.toReal by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).2 h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]
  let F : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ind (f q.1.1) q.2.1 * ind (g (q.1.1 - q.1.2)) q.2.2.1 * ind (h q.1.2) q.2.2.2
  have hFm : Measurable F :=
    ((hm_ic (measurable_fst.comp measurable_snd) (hf.comp (measurable_fst.comp measurable_fst))).mul
      (hm_ic (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (hg.comp ((measurable_fst.comp measurable_fst).sub
          (measurable_snd.comp measurable_fst))))).mul
      (hm_ic (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hh.comp (measurable_snd.comp measurable_fst)))
  let νxy : Measure (ℝ × ℝ) := volume.prod volume
  have hpoint : ∀ xy : ℝ × ℝ, f xy.1 * g (xy.1 - xy.2) * h xy.2 =
      ∫⁻ rst : ℝ × ℝ × ℝ, F (xy, rst) ∂(μI.prod (μI.prod μI)) := fun ⟨x, y⟩ ↦ by
    have hmr : Measurable fun rst ↦ F ((x, y), rst) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmr.aemeasurable]
    simp_rw [show ∀ r : ℝ, (∫⁻ st : ℝ × ℝ, F ((x, y), (r, st)) ∂(μI.prod μI)) =
      ∫⁻ s, ∫⁻ t, F ((x, y), (r, s, t)) ∂μI ∂μI from fun _ ↦
        lintegral_prod _ (hmr.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    rw [mul_assoc, hlayer (f x), hlayer (g (x - y)), hlayer (h y), ← lintegral_mul_const _ (hmi _)]
    refine lintegral_congr fun _ ↦ ?_
    rw [← lintegral_mul_const _ (hmi _), ← lintegral_const_mul _ ((hmi _).mul_const _)]
    exact lintegral_congr fun _ ↦ by rw [← mul_assoc, ← lintegral_const_mul _ (hmi _)]
  have hLHS : (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y) =
      ∫⁻ xy : ℝ × ℝ, f xy.1 * g (xy.1 - xy.2) * h xy.2 ∂νxy :=
    (lintegral_prod _ (((hf.comp measurable_fst).mul
      (hg.comp (measurable_fst.sub measurable_snd))).mul
      (hh.comp measurable_snd)).aemeasurable).symm
  have hInt : Measurable fun rst ↦ ∫⁻ xy : ℝ × ℝ, F (xy, rst) ∂νxy :=
    Measurable.lintegral_prod_right' (hFm.comp measurable_swap)
  rw [hLHS, lintegral_congr hpoint, lintegral_lintegral_swap hFm.aemeasurable,
    lintegral_prod _ hInt.aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  have hmr : Measurable fun st : ℝ × ℝ ↦ ∫⁻ xy : ℝ × ℝ, F (xy, (r, st)) ∂νxy :=
    hInt.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hmr.aemeasurable]; refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
  have hmxy : Measurable fun xy : ℝ × ℝ ↦ F (xy, (r, s, t)) :=
    hFm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod _ hmxy.aemeasurable]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
    simp only [F, ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]

/-- **One-dimensional Riesz rearrangement inequality for functions.** For any three nonnegative
a.e.-measurable functions `f, g, h : ℝ → ℝ≥0∞`, replacing each function by its symmetric
decreasing (Schwarz) rearrangement can only increase the triple convolution integral. -/
theorem lintegral_riesz_1d {f g h : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) (hh : AEMeasurable h volume) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, TauCeti.schwarzRearrangement volume f x *
        TauCeti.schwarzRearrangement volume g (x - y) *
        TauCeti.schwarzRearrangement volume h y := by
  let F := hf.mk f; let G := hg.mk g; let H := hh.mk h
  have hLHS : (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, F x * G (x - y) * H y := by
    refine lintegral_congr_ae ?_; filter_upwards [hf.ae_eq_mk] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
      x).quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk, hh.ae_eq_mk] with y hyG hyH
    simp only [Function.comp_apply] at hyG; rw [hx, hyG, hyH]
  rw [hLHS, TauCeti.schwarzRearrangement_congr_ae volume hf.ae_eq_mk,
    TauCeti.schwarzRearrangement_congr_ae volume hg.ae_eq_mk,
    TauCeti.schwarzRearrangement_congr_ae volume hh.ae_eq_mk,
    lintegral_triple_eq_layerCake hf.measurable_mk hg.measurable_mk hh.measurable_mk,
    lintegral_triple_eq_layerCake (TauCeti.measurable_schwarzRearrangement volume F)
      (TauCeti.measurable_schwarzRearrangement volume G)
      (TauCeti.measurable_schwarzRearrangement volume H)]
  refine setLIntegral_mono' measurableSet_Ioi fun r _ ↦
    setLIntegral_mono' measurableSet_Ioi fun s _ ↦ setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  rw [setOf_lt_schwarzRearrangement_real F, setOf_lt_schwarzRearrangement_real G,
    setOf_lt_schwarzRearrangement_real H]
  exact lintegral_indicator_riesz_1d
    (measurableSet_lt measurable_const hf.measurable_mk).nullMeasurableSet
    (measurableSet_lt measurable_const hg.measurable_mk).nullMeasurableSet
    (measurableSet_lt measurable_const hh.measurable_mk).nullMeasurableSet

/-! ### Sharpness and Non-Vacuity Witnesses -/

private lemma rieszTriple_Ioo_symm_pos {r : ℝ} (hr : 0 < r) :
    0 < rieszTriple (Ioo (-r) r) (Ioo (-r) r) (Ioo (-r) r) := by
  rw [rieszTriple_eq_setLIntegral _ _ _ measurableSet_Ioo]; simp_rw [inner_Ioo_conv]
  refine lt_of_lt_of_le ?_ (lintegral_mono_set (Ioo_subset_Ioo (a₁ := -(r / 2)) (b₁ := r / 2)
    (by linarith) (by linarith)))
  refine lt_of_lt_of_le (b := ∫⁻ _ in Ioo (-(r / 2)) (r / 2), ENNReal.ofReal r) ?_
    (setLIntegral_mono' measurableSet_Ioo fun x hx ↦
      ENNReal.ofReal_le_ofReal (le_min (le_min (by linarith) (by linarith)) (by
        have : |x| ≤ r / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩; linarith)))
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hr).ne' (ENNReal.ofReal_pos.2 (by linarith)).ne'

/-- **Strict-inequality witness for the 1D set Riesz rearrangement inequality**: for `A = (2, 3)`
and `B = C = (0, 1)`, the original triple integral is `0`, while the rearranged triple integral is
strictly positive. -/
theorem exists_lintegral_indicator_riesz_1d_strict :
    ∃ A B C : Set ℝ, NullMeasurableSet A volume ∧ NullMeasurableSet B volume ∧
      NullMeasurableSet C volume ∧
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y) <
        ∫⁻ x : ℝ, ∫⁻ y : ℝ, (eball (0 : ℝ) (volume A / 2)).indicator 1 x *
          (eball (0 : ℝ) (volume B / 2)).indicator 1 (x - y) *
          (eball (0 : ℝ) (volume C / 2)).indicator 1 y := by
  refine ⟨Ioo 2 3, Ioo 0 1, Ioo 0 1, measurableSet_Ioo.nullMeasurableSet,
    measurableSet_Ioo.nullMeasurableSet, measurableSet_Ioo.nullMeasurableSet, ?_⟩
  have h0 : ∀ x y : ℝ, (Ioo (2 : ℝ) 3).indicator (1 : ℝ → ℝ≥0∞) x *
      (Ioo (0 : ℝ) 1).indicator 1 (x - y) * (Ioo (0 : ℝ) 1).indicator 1 y = 0 := fun x y ↦ by
    by_cases hx : x ∈ Ioo (2 : ℝ) 3
    · by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · simp [show x - y ∉ Ioo (0 : ℝ) 1 from fun h ↦ by linarith [hx.1, hy.2, h.2]]
      · simp [hy]
    · simp [hx]
  change rieszTriple _ _ _ < rieszTriple _ _ _
  rw [show rieszTriple (Ioo (2 : ℝ) 3) (Ioo 0 1) (Ioo 0 1) = 0 by simp [rieszTriple, h0],
    show volume (Ioo (2 : ℝ) 3) = 1 by rw [Real.volume_Ioo]; norm_num,
    show volume (Ioo (0 : ℝ) 1) = 1 by rw [Real.volume_Ioo]; norm_num,
    show eball (0 : ℝ) ((1 : ℝ≥0∞) / 2) = Ioo (-(1 / 2 : ℝ)) (1 / 2) by
      simpa using eball_zero_half_ofReal 1 zero_le_one]
  exact rieszTriple_Ioo_symm_pos (by norm_num)

/-- **Positive equality witness for the 1D set Riesz rearrangement inequality**: centered intervals
`A = B = C = (-1, 1)` coincide with their own rearrangements and achieve positive equality. -/
theorem exists_pos_lintegral_indicator_riesz_1d_eq :
    ∃ A B C : Set ℝ, NullMeasurableSet A volume ∧ NullMeasurableSet B volume ∧
      NullMeasurableSet C volume ∧
      0 < (∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y) ∧
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y) =
        ∫⁻ x : ℝ, ∫⁻ y : ℝ, (eball (0 : ℝ) (volume A / 2)).indicator 1 x *
          (eball (0 : ℝ) (volume B / 2)).indicator 1 (x - y) *
          (eball (0 : ℝ) (volume C / 2)).indicator 1 y := by
  have heq : eball (0 : ℝ) (volume (Ioo (-1 : ℝ) 1) / 2) = Ioo (-1 : ℝ) 1 := by
    rw [Real.volume_Ioo]; have h := eball_zero_half_ofReal 2 (by norm_num); norm_num at h ⊢; exact h
  refine ⟨Ioo (-1) 1, Ioo (-1) 1, Ioo (-1) 1, measurableSet_Ioo.nullMeasurableSet,
    measurableSet_Ioo.nullMeasurableSet, measurableSet_Ioo.nullMeasurableSet,
    rieszTriple_Ioo_symm_pos zero_lt_one, by rw [heq]⟩

/-- **Strict-inequality witness for the 1D functional Riesz rearrangement inequality**: indicators
of `A = (2, 3)` and `B = C = (0, 1)` achieve strict inequality. -/
theorem exists_lintegral_riesz_1d_strict :
    ∃ f g h : ℝ → ℝ≥0∞, AEMeasurable f volume ∧ AEMeasurable g volume ∧ AEMeasurable h volume ∧
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y) <
        ∫⁻ x : ℝ, ∫⁻ y : ℝ, TauCeti.schwarzRearrangement volume f x *
          TauCeti.schwarzRearrangement volume g (x - y) *
          TauCeti.schwarzRearrangement volume h y := by
  obtain ⟨A, B, C, hA, hB, hC, hlt⟩ := exists_lintegral_indicator_riesz_1d_strict
  refine ⟨A.indicator 1, B.indicator 1, C.indicator 1, aemeasurable_const.indicator₀ hA,
    aemeasurable_const.indicator₀ hB, aemeasurable_const.indicator₀ hC, ?_⟩
  have hrearr : ∀ S : Set ℝ,
      TauCeti.schwarzRearrangement volume (S.indicator (1 : ℝ → ℝ≥0∞)) =
        (eball (0 : ℝ) (volume S / 2)).indicator 1 := fun S ↦ by
    have h0 : {y : ℝ | (0 : ℝ≥0∞) < S.indicator (1 : ℝ → ℝ≥0∞) y} = S := by
      ext y; by_cases hy : y ∈ S <;> simp [hy]
    have h := setOf_lt_schwarzRearrangement_real (S.indicator (1 : ℝ → ℝ≥0∞)) 0
    rw [h0, TauCeti.setOf_lt_schwarzRearrangement, h0] at h
    exact (TauCeti.schwarzRearrangement_indicator volume S 1).trans (h ▸ rfl)
  simpa only [hrearr] using hlt

end MeasureTheory
