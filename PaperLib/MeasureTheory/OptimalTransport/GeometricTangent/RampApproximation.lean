module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Open-Interval and Piecewise-Affine Ramp Approximations on `ℝ`

Provides finite open-interval approximations of Borel sets on `ℝ` and constructs bounded
piecewise-affine ramp approximations (`piecewiseRamp`) of `L²` functions with respect to atomless
finite Borel measures, preserving monotone separation across a prescribed finite set of knots.

## Main declarations

- `MeasureTheory.exists_finset_Ioo_approx_of_measurableSet`: approximates any measurable subset of
  `ℝ` in symmetric-difference measure by a finite union of open intervals.
- `MeasureTheory.exists_piecewiseRamp_approx_of_simpleFunc`: approximates a real simple function in
  `L²` wrt an atomless finite Borel measure by a bounded measurable function whose graph off a
  finite knot set `T` (containing any given `F : Finset ℝ`) gives a monotone support after small
  positive scaling, jointly with arbitrary bounded velocities on `T`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- Every measurable subset `E ⊆ ℝ` is arbitrarily close in symmetric difference wrt any finite
Borel measure `ν` to a finite union of bounded open intervals `Ioo (a i) (b i)`. -/
theorem exists_finset_Ioo_approx_of_measurableSet (ν : Measure ℝ) [IsFiniteMeasure ν]
    {E : Set ℝ} (hE : MeasurableSet E) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (N : ℕ) (a b : Fin N → ℝ), (∀ i, a i < b i) ∧
      ν (symmDiff E (⋃ i, Ioo (a i) (b i))) < δ := by
  obtain ⟨U, hEU, hUo, _, hUE⟩ :=
    hE.exists_isOpen_sdiff_lt (measure_ne_top ν E) (ENNReal.half_pos hδ.ne').ne'
  let I := {q : ℚ × ℚ // (q.1 : ℝ) < q.2 ∧ Ioo (q.1 : ℝ) q.2 ⊆ U}
  rcases isEmpty_or_nonempty I with hI | hIne
  · have hU0 : U = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.1 hUo x hx
      obtain ⟨p, _, hp2⟩ := exists_rat_btwn (sub_lt_self x hr0)
      obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hr0)
      exact hI.false ⟨(p, q), hp2.trans hq1, fun y hy ↦ hrU (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩
    rw [hU0] at hEU
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simpa [subset_empty_iff.1 hEU]⟩
  · have _ := hIne
    obtain ⟨q, hq⟩ := exists_surjective_nat I
    have hUcov : U = ⋃ n : ℕ, Ioo ((q n).1.1 : ℝ) (q n).1.2 := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.1 hUo x hx
        obtain ⟨p, _, hp2⟩ := exists_rat_btwn (sub_lt_self x hr0)
        obtain ⟨q', hq1, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hr0)
        have hsub : Ioo (p : ℝ) q' ⊆ U := fun y hy ↦ hrU (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        obtain ⟨n, hn⟩ := hq ⟨(p, q'), hp2.trans hq1, hsub⟩
        exact mem_iUnion.2 ⟨n, by simpa [hn] using ⟨hp2, hq1⟩⟩
      · obtain ⟨n, hnx⟩ := mem_iUnion.1 hx
        exact (q n).2.2 hnx
    let V : ℕ → Set ℝ := fun N ↦ ⋃ i : Fin N, Ioo ((q i.1).1.1 : ℝ) (q i.1).1.2
    have hVmono : Monotone V := monotone_nat_of_le_succ fun N x hx ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i.castSucc, hi⟩
    have hVcov : (⋃ N : ℕ, V N) = U := by
      rw [hUcov]; ext x; simp only [V, mem_iUnion]
      exact ⟨fun ⟨_, i, hi⟩ ↦ ⟨i.1, hi⟩, fun ⟨n, hn⟩ ↦ ⟨n + 1, ⟨n, Nat.lt_succ_self n⟩, hn⟩⟩
    have hanti : Antitone fun N : ℕ ↦ U \ V N := fun _ _ h ↦ sdiff_subset_sdiff_right (hVmono h)
    have hinter : (⋂ N : ℕ, U \ V N) = ∅ := by
      rw [← Set.sdiff_iUnion, hVcov, Set.sdiff_self]
    have htend : Tendsto (fun N : ℕ ↦ ν (U \ V N)) atTop (𝓝 0) := by
      have hm : ∀ N, NullMeasurableSet (U \ V N) ν := fun N ↦
        (hUo.measurableSet.diff (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)).nullMeasurableSet
      have ht := tendsto_measure_iInter_atTop hm hanti ⟨0, measure_ne_top ν _⟩
      rwa [hinter, measure_empty] at ht
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne'))).exists
    refine ⟨N, fun i ↦ ((q i.1).1.1 : ℝ), fun i ↦ ((q i.1).1.2 : ℝ), fun i ↦ (q i.1).2.1, ?_⟩
    have hsymm : symmDiff E (V N) ⊆ (U \ E) ∪ (U \ V N) := fun x hx ↦ by
      rcases hx with ⟨hxE, hxV⟩ | ⟨hxV, hxE⟩
      · exact Or.inr ⟨hEU hxE, hxV⟩
      · have hxU : x ∈ U := by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hxV
          exact (q i.1).2.2 hi
        exact Or.inl ⟨hxU, hxE⟩
    calc
      ν (symmDiff E (V N)) ≤ ν ((U \ E) ∪ (U \ V N)) := measure_mono hsymm
      _ ≤ ν (U \ E) + ν (U \ V N) := measure_union_le _ _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add hUE hN
      _ = δ := ENNReal.add_halves _

/-! ### 1. Piecewise-affine ramps and knot-count bookkeeping -/

private def rampCell (a b c R η x : ℝ) : ℝ :=
  if x < a + η then R + (c - R) * ((x - a) / η)
  else if x ≤ b - η then c
  else c + (-R - c) * ((x - (b - η)) / η)

private def rampLeft (a R η x : ℝ) : ℝ :=
  if x ≤ a - η then 0 else -R * ((x - (a - η)) / η)

private def rampRight (b R η x : ℝ) : ℝ :=
  if b + η ≤ x then 0 else R * (1 - (x - b) / η)

private def knotCountLt {k : ℕ} (t : Fin k ↪o ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ t j < x).card

private def knotCountLe {k : ℕ} (t : Fin k ↪o ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ t j ≤ x).card

private def piecewiseRamp {k : ℕ} (hk : 0 < k) (t : Fin k ↪o ℝ) (c : Fin (k + 1) → ℝ)
    (R η x : ℝ) : ℝ :=
  let m := knotCountLt t x
  if hm0 : m = 0 then rampLeft (t ⟨0, hk⟩) R η x
  else if m = k then rampRight (t ⟨k - 1, Nat.sub_lt hk one_pos⟩) R η x
  else if hmlt : m < k then
    rampCell (t ⟨m - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos) hmlt⟩)
      (t ⟨m, hmlt⟩) (c ⟨m, Nat.lt_succ_of_lt hmlt⟩) R η x
  else 0

private lemma measurable_knotCountLt {k : ℕ} (t : Fin k ↪o ℝ) :
    Measurable (knotCountLt t) := by
  have heq : knotCountLt t = fun x : ℝ ↦ ∑ j : Fin k, if t j < x then (1 : ℕ) else 0 := by
    ext x; simp only [knotCountLt, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private lemma card_downwardClosed_eq {k : ℕ} {P : Fin k → Prop} [DecidablePred P]
    (hdown : ∀ ⦃i j : Fin k⦄, i ≤ j → P j → P i) (j : Fin k) :
    P j ↔ j.1 < (Finset.univ.filter P).card := by
  let S := Finset.univ.filter P
  have hsub : S ⊆ Finset.univ.filter fun i : Fin k ↦ i.1 < S.card := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hle : S.card ≤ a.1 := not_lt.1 hge
    have hinj : (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ a.1) ⊆ S := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hdown hi.2 ha.2⟩
    have hcard : (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ a.1).card = a.1 + 1 := by
      have himg : (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ a.1) =
          (Finset.range (a.1 + 1)).attach.image fun n ↦
            ⟨n.1, Nat.lt_of_lt_of_le (Finset.mem_range.1 n.2) a.2⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨i.1, Nat.lt_succ_of_le h, Fin.ext rfl⟩,
          fun ⟨n, hn, hni⟩ ↦ by subst hni; exact Nat.lt_succ_iff.1 hn⟩
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hle' := (hcard ▸ Finset.card_le_card hinj : a.1 + 1 ≤ S.card)
    omega
  have hcard_eq : (Finset.univ.filter fun i : Fin k ↦ i.1 < S.card).card = S.card := by
    have hle_k : S.card ≤ k := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)
    have himg : (Finset.univ.filter fun i : Fin k ↦ i.1 < S.card) =
        (Finset.range S.card).attach.image fun n ↦
          ⟨n.1, Nat.lt_of_lt_of_le (Finset.mem_range.1 n.2) hle_k⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨n, hn, hni⟩ ↦ by subst hni; exact hn⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.le
  have hj := Finset.ext_iff.1 heq j
  simpa [S] using hj

private lemma lt_knotCountLt_iff {k : ℕ} (t : Fin k ↪o ℝ) {x : ℝ} (j : Fin k) :
    j.1 < knotCountLt t x ↔ t j < x :=
  (card_downwardClosed_eq (fun _ _ hij hj ↦ lt_of_le_of_lt (t.monotone hij) hj) j).symm

private lemma lt_knotCountLe_iff {k : ℕ} (t : Fin k ↪o ℝ) {x : ℝ} (j : Fin k) :
    j.1 < knotCountLe t x ↔ t j ≤ x :=
  (card_downwardClosed_eq (fun _ _ hij hj ↦ le_trans (t.monotone hij) hj) j).symm

private lemma knotCountLt_le_card {k : ℕ} (t : Fin k ↪o ℝ) (x : ℝ) : knotCountLt t x ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)

private lemma knotCountLe_le_card {k : ℕ} (t : Fin k ↪o ℝ) (x : ℝ) : knotCountLe t x ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)

private lemma knotCountLt_le_knotCountLe {k : ℕ} (t : Fin k ↪o ℝ) (x : ℝ) :
    knotCountLt t x ≤ knotCountLe t x :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h ↦ le_of_lt h)

private lemma knotCount_mono {k : ℕ} (t : Fin k ↪o ℝ) {x y : ℝ} (hxy : x ≤ y) :
    knotCountLt t x ≤ knotCountLt t y ∧ knotCountLe t x ≤ knotCountLe t y :=
  ⟨Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h ↦ lt_of_lt_of_le h hxy),
   Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h ↦ le_trans h hxy)⟩

private lemma knotCount_at_knot {k : ℕ} (t : Fin k ↪o ℝ) (j : Fin k) :
    knotCountLt t (t j) = j.1 ∧ knotCountLe t (t j) = j.1 + 1 := by
  have h1 : knotCountLt t (t j) = j.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj' : (⟨knotCountLt t (t j), hlt.trans j.2⟩ : Fin k) < j := hlt
      exact lt_irrefl (knotCountLt t (t j)) ((lt_knotCountLt_iff t _).2 (t.strictMono hj'))
    · exact lt_irrefl (t j) ((lt_knotCountLt_iff t j).1 hgt)
  have h2 : knotCountLe t (t j) = j.1 + 1 := by
    have hge : j.1 + 1 ≤ knotCountLe t (t j) := (lt_knotCountLe_iff t j).2 le_rfl
    refine le_antisymm (not_lt.1 fun hgt ↦ ?_) hge
    have hk : j.1 + 1 < k := hgt.trans_le (knotCountLe_le_card t (t j))
    exact (t.strictMono (Nat.lt_succ_self j.1 : j < ⟨j.1 + 1, hk⟩)).not_ge
      ((lt_knotCountLe_iff t ⟨j.1 + 1, hk⟩).1 hgt)
  exact ⟨h1, h2⟩

private lemma knotCountLt_eq_knotCountLe_of_notMem {k : ℕ} (t : Fin k ↪o ℝ) {x : ℝ}
    (hx : x ∉ range t) : knotCountLt t x = knotCountLe t x := by
  dsimp only [knotCountLt, knotCountLe]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hx ⟨j, heq⟩⟩

private lemma measurable_piecewiseRamp {k : ℕ} (hk : 0 < k) (t : Fin k ↪o ℝ)
    (c : Fin (k + 1) → ℝ) (R η : ℝ) : Measurable (piecewiseRamp hk t c R η) := by
  let F : ℕ → ℝ → ℝ := fun m x ↦
    if hm0 : m = 0 then rampLeft (t ⟨0, hk⟩) R η x
    else if m = k then rampRight (t ⟨k - 1, Nat.sub_lt hk one_pos⟩) R η x
    else if hmlt : m < k then
      rampCell (t ⟨m - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos) hmlt⟩)
        (t ⟨m, hmlt⟩) (c ⟨m, Nat.lt_succ_of_lt hmlt⟩) R η x
    else 0
  have hcell_m : ∀ (a b c₀ : ℝ), Measurable (rampCell a b c₀ R η) := fun a b c₀ ↦ by
    unfold rampCell
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
      (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        (by fun_prop))
  have hF_m : ∀ m : ℕ, Measurable (F m) := fun m ↦ by
    dsimp only [F]; split_ifs
    · unfold rampLeft
      exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        (by fun_prop)
    · unfold rampRight
      exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        (by fun_prop)
    · exact hcell_m _ _ _
    · exact measurable_const
  have heq : piecewiseRamp hk t c R η = fun x ↦
      ∑ m ∈ Finset.range (k + 1), if knotCountLt t x = m then F m x else 0 := by
    ext x
    have hmem : knotCountLt t x ∈ Finset.range (k + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (knotCountLt_le_card t x))
    rw [Finset.sum_eq_single (knotCountLt t x)
      (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ absurd hmem hnot)]
    simp only [↓reduceIte]
    rfl
  rw [heq]
  exact Finset.measurable_sum _ fun m _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_knotCountLt t) measurable_const) (hF_m m)
      measurable_const

private lemma rampLeft_props (a R η ε x : ℝ) (hR : 0 ≤ R) (hη : 0 < η)
    (hεR : ε * (2 * R) < η) (hx : x < a) :
    |rampLeft a R η x| ≤ R ∧ x + ε * rampLeft a R η x ≤ a - ε * R := by
  unfold rampLeft
  split_ifs with h
  · refine ⟨by simpa using hR, ?_⟩
    have : ε * R < η := by nlinarith
    linarith
  · have ha : a - η < x := lt_of_not_ge h
    have hs0 : 0 ≤ (x - (a - η)) / η := div_nonneg (sub_nonneg.2 ha.le) hη.le
    have hs1 : (x - (a - η)) / η ≤ 1 := (div_le_one hη).2 (by linarith)
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_neg, abs_of_nonneg hR, abs_of_nonneg hs0]
      nlinarith
    · have hslope : 0 ≤ 1 - ε * R / η := by
        rw [sub_nonneg, div_le_one hη]; nlinarith
      have hlin : 0 ≤ (a - x) * (1 - ε * R / η) := mul_nonneg (sub_nonneg.2 hx.le) hslope
      have hid : a - ε * R - (x + ε * (-R * ((x - (a - η)) / η))) =
          (a - x) * (1 - ε * R / η) := by field_simp [hη.ne']; ring
      linarith

private lemma rampRight_props (b R η ε x : ℝ) (hR : 0 ≤ R) (hη : 0 < η)
    (hεR : ε * (2 * R) < η) (hx : b < x) :
    |rampRight b R η x| ≤ R ∧ b + ε * R ≤ x + ε * rampRight b R η x := by
  unfold rampRight
  split_ifs with h
  · refine ⟨by simpa using hR, ?_⟩
    have : ε * R < η := by nlinarith
    linarith
  · have hb : x < b + η := lt_of_not_ge h
    have hs0 : 0 ≤ 1 - (x - b) / η := sub_nonneg.2 ((div_le_one hη).2 (by linarith))
    have hs1 : 1 - (x - b) / η ≤ 1 := sub_le_self 1 (div_nonneg (sub_nonneg.2 hx.le) hη.le)
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hR, abs_of_nonneg hs0]
      nlinarith
    · have hslope : 0 ≤ 1 - ε * R / η := by
        rw [sub_nonneg, div_le_one hη]; nlinarith
      have hlin : 0 ≤ (x - b) * (1 - ε * R / η) := mul_nonneg (sub_nonneg.2 hx.le) hslope
      have hid : x + ε * (R * (1 - (x - b) / η)) - (b + ε * R) =
          (x - b) * (1 - ε * R / η) := by field_simp [hη.ne']; ring
      linarith

private lemma rampLeft_mono {a R η ε x₁ x₂ : ℝ} (hη : 0 < η)
    (hεR : ε * (2 * R) < η) (hx : x₁ ≤ x₂) :
    x₁ + ε * rampLeft a R η x₁ ≤ x₂ + ε * rampLeft a R η x₂ := by
  have h1 : 0 ≤ 1 - ε * R / η := by rw [sub_nonneg, div_le_one hη]; nlinarith
  unfold rampLeft
  rcases le_or_gt x₁ (a - η) with h₁ | h₁ <;> rcases le_or_gt x₂ (a - η) with h₂ | h₂
  · simp only [h₁, h₂, ↓reduceIte]; linarith
  · simp only [h₁, h₂.not_ge, ↓reduceIte]
    have hdx : 0 ≤ (x₂ - (a - η)) * (1 - ε * R / η) := mul_nonneg (sub_nonneg.2 h₂.le) h1
    have hid : x₂ + ε * (-R * ((x₂ - (a - η)) / η)) - (a - η) =
        (x₂ - (a - η)) * (1 - ε * R / η) := by field_simp [hη.ne']; ring
    linarith
  · linarith
  · simp only [h₁.not_ge, h₂.not_ge, ↓reduceIte]
    have hdx : 0 ≤ (x₂ - x₁) * (1 - ε * R / η) := mul_nonneg (sub_nonneg.2 hx) h1
    have hid : (x₂ + ε * (-R * ((x₂ - (a - η)) / η))) -
        (x₁ + ε * (-R * ((x₁ - (a - η)) / η))) =
        (x₂ - x₁) * (1 - ε * R / η) := by field_simp [hη.ne']; ring
    linarith

private lemma rampRight_mono {b R η ε x₁ x₂ : ℝ} (hη : 0 < η)
    (hεR : ε * (2 * R) < η) (hx : x₁ ≤ x₂) :
    x₁ + ε * rampRight b R η x₁ ≤ x₂ + ε * rampRight b R η x₂ := by
  have h1 : 0 ≤ 1 - ε * R / η := by rw [sub_nonneg, div_le_one hη]; nlinarith
  unfold rampRight
  rcases le_or_gt (b + η) x₁ with h₁ | h₁ <;> rcases le_or_gt (b + η) x₂ with h₂ | h₂
  · simp only [h₁, h₂, ↓reduceIte]; linarith
  · linarith
  · simp only [h₁.not_ge, h₂, ↓reduceIte]
    have hdx : 0 ≤ (b + η - x₁) * (1 - ε * R / η) := mul_nonneg (sub_nonneg.2 h₁.le) h1
    have hid : (b + η) - (x₁ + ε * (R * (1 - (x₁ - b) / η))) =
        (b + η - x₁) * (1 - ε * R / η) := by field_simp [hη.ne']; ring
    linarith
  · simp only [h₁.not_ge, h₂.not_ge, ↓reduceIte]
    have hdx : 0 ≤ (x₂ - x₁) * (1 - ε * R / η) := mul_nonneg (sub_nonneg.2 hx) h1
    have hid : (x₂ + ε * (R * (1 - (x₂ - b) / η))) -
        (x₁ + ε * (R * (1 - (x₁ - b) / η))) =
        (x₂ - x₁) * (1 - ε * R / η) := by field_simp [hη.ne']; ring
    linarith

private lemma rampCell_props {a b c R η ε x : ℝ} (hR : 0 ≤ R) (hc : |c| ≤ R) (hη : 0 < η)
    (h2η : 2 * η < b - a) (hε : 0 ≤ ε) (hεR : ε * (2 * R) < η) (ha : a < x) (hb : x < b) :
    |rampCell a b c R η x| ≤ R ∧
      a + ε * R ≤ x + ε * rampCell a b c R η x ∧
      x + ε * rampCell a b c R η x ≤ b - ε * R := by
  have hcb := abs_le.1 hc
  have hm1 : 0 ≤ 1 + ε * (c - R) / η := by
    rw [← div_self hη.ne', ← add_div]; exact div_nonneg (by nlinarith) hη.le
  have hm2 : 0 ≤ 1 + ε * (-R - c) / η := by
    rw [← div_self hη.ne', ← add_div]; exact div_nonneg (by nlinarith) hη.le
  have hleft_mono : ∀ u v, u ≤ v →
      u + ε * (R + (c - R) * ((u - a) / η)) ≤ v + ε * (R + (c - R) * ((v - a) / η)) :=
    fun u v huv ↦ by
      have h0 : 0 ≤ (v - u) * (1 + ε * (c - R) / η) := mul_nonneg (sub_nonneg.2 huv) hm1
      have hid : (v + ε * (R + (c - R) * ((v - a) / η))) -
          (u + ε * (R + (c - R) * ((u - a) / η))) =
          (v - u) * (1 + ε * (c - R) / η) := by field_simp [hη.ne']; ring
      linarith
  have hright_mono : ∀ u v, u ≤ v →
      u + ε * (c + (-R - c) * ((u - (b - η)) / η)) ≤
        v + ε * (c + (-R - c) * ((v - (b - η)) / η)) := fun u v huv ↦ by
    have h0 : 0 ≤ (v - u) * (1 + ε * (-R - c) / η) := mul_nonneg (sub_nonneg.2 huv) hm2
    have hid : (v + ε * (c + (-R - c) * ((v - (b - η)) / η))) -
        (u + ε * (c + (-R - c) * ((u - (b - η)) / η))) =
        (v - u) * (1 + ε * (-R - c) / η) := by field_simp [hη.ne']; ring
    linarith
  have hga_eq : a + η + ε * (R + (c - R) * ((a + η - a) / η)) = a + η + ε * c := by
    field_simp [hη.ne']; ring
  have hgb_eq : b - η + ε * (c + (-R - c) * ((b - η - (b - η)) / η)) = b - η + ε * c := by
    simp
  have hg0 : a + ε * (R + (c - R) * ((a - a) / η)) = a + ε * R := by simp
  have hg1 : b + ε * (c + (-R - c) * ((b - (b - η)) / η)) = b - ε * R := by
    have : (b - (b - η)) / η = 1 := by field_simp [hη.ne']; ring
    rw [this]; ring
  have hl_end := hleft_mono a (a + η) (by linarith)
  have hr_end := hright_mono (b - η) b (by linarith)
  unfold rampCell
  split_ifs with h1 h2
  · have hs0 : 0 ≤ (x - a) / η := div_nonneg (sub_nonneg.2 ha.le) hη.le
    have hs1 : (x - a) / η ≤ 1 := (div_le_one hη).2 (by linarith)
    have habs : |R + (c - R) * ((x - a) / η)| ≤ R := by
      rw [show R + (c - R) * ((x - a) / η) = (1 - (x - a) / η) * R + ((x - a) / η) * c by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1), abs_of_nonneg hR, abs_of_nonneg hs0]
      nlinarith
    have hla := hleft_mono a x ha.le
    have hlb := hleft_mono x (a + η) h1.le
    exact ⟨habs, by linarith, by linarith⟩
  · have hx1 : a + η ≤ x := le_of_not_gt h1
    exact ⟨hc, by linarith, by linarith⟩
  · have hx1 : b - η < x := lt_of_not_ge h2
    have hs0 : 0 ≤ (x - (b - η)) / η := div_nonneg (sub_nonneg.2 hx1.le) hη.le
    have hs1 : (x - (b - η)) / η ≤ 1 := (div_le_one hη).2 (by linarith)
    have habs : |c + (-R - c) * ((x - (b - η)) / η)| ≤ R := by
      rw [show c + (-R - c) * ((x - (b - η)) / η) =
          (1 - (x - (b - η)) / η) * c + ((x - (b - η)) / η) * (-R) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1), abs_of_nonneg hs0, abs_neg,
        abs_of_nonneg hR]
      nlinarith
    have hrb := hright_mono (b - η) x hx1.le
    have hrb2 := hright_mono x b hb.le
    exact ⟨habs, by linarith, by linarith⟩

private lemma rampCell_mono {a b c R η ε x₁ x₂ : ℝ} (hc : |c| ≤ R) (hη : 0 < η)
    (h2η : 2 * η < b - a) (hε : 0 ≤ ε) (hεR : ε * (2 * R) < η) (hx : x₁ ≤ x₂) :
    x₁ + ε * rampCell a b c R η x₁ ≤ x₂ + ε * rampCell a b c R η x₂ := by
  have hcb := abs_le.1 hc
  have hm1 : 0 ≤ 1 + ε * (c - R) / η := by
    rw [← div_self hη.ne', ← add_div]; exact div_nonneg (by nlinarith) hη.le
  have hm2 : 0 ≤ 1 + ε * (-R - c) / η := by
    rw [← div_self hη.ne', ← add_div]; exact div_nonneg (by nlinarith) hη.le
  have hleft_mono : ∀ u v, u ≤ v →
      u + ε * (R + (c - R) * ((u - a) / η)) ≤ v + ε * (R + (c - R) * ((v - a) / η)) :=
    fun u v huv ↦ by
      have h0 : 0 ≤ (v - u) * (1 + ε * (c - R) / η) := mul_nonneg (sub_nonneg.2 huv) hm1
      have hid : (v + ε * (R + (c - R) * ((v - a) / η))) -
          (u + ε * (R + (c - R) * ((u - a) / η))) =
          (v - u) * (1 + ε * (c - R) / η) := by field_simp [hη.ne']; ring
      linarith
  have hright_mono : ∀ u v, u ≤ v →
      u + ε * (c + (-R - c) * ((u - (b - η)) / η)) ≤
        v + ε * (c + (-R - c) * ((v - (b - η)) / η)) := fun u v huv ↦ by
    have h0 : 0 ≤ (v - u) * (1 + ε * (-R - c) / η) := mul_nonneg (sub_nonneg.2 huv) hm2
    have hid : (v + ε * (c + (-R - c) * ((v - (b - η)) / η))) -
        (u + ε * (c + (-R - c) * ((u - (b - η)) / η))) =
        (v - u) * (1 + ε * (-R - c) / η) := by field_simp [hη.ne']; ring
    linarith
  have hga_eq : a + η + ε * (R + (c - R) * ((a + η - a) / η)) = a + η + ε * c := by
    field_simp [hη.ne']; ring
  have hgb_eq : b - η + ε * (c + (-R - c) * ((b - η - (b - η)) / η)) = b - η + ε * c := by
    simp
  unfold rampCell
  rcases lt_or_ge x₁ (a + η) with hx1a | hx1a <;> rcases lt_or_ge x₂ (a + η) with hx2a | hx2a
  · simp only [hx1a, hx2a, ↓reduceIte]; exact hleft_mono x₁ x₂ hx
  · simp only [hx1a, hx2a.not_gt, ↓reduceIte]
    have hl := hleft_mono x₁ (a + η) hx1a.le
    split_ifs with hx2b
    · linarith
    · have hr := hright_mono (b - η) x₂ (lt_of_not_ge hx2b).le
      linarith
  · exact absurd (hx.trans_lt hx2a) (not_lt.2 hx1a)
  · simp only [hx1a.not_gt, hx2a.not_gt, ↓reduceIte]
    rcases le_or_gt x₁ (b - η) with hx1b | hx1b <;> rcases le_or_gt x₂ (b - η) with hx2b | hx2b
    · simp only [hx1b, hx2b, ↓reduceIte]; linarith
    · simp only [hx1b, hx2b.not_ge, ↓reduceIte]
      have hr := hright_mono (b - η) x₂ hx2b.le
      linarith
    · exact absurd (hx.trans hx2b) (not_le.2 hx1b)
    · simp only [hx1b.not_ge, hx2b.not_ge, ↓reduceIte]; exact hright_mono x₁ x₂ hx

private lemma piecewiseRamp_abs_le {k : ℕ} (hk : 0 < k) (t : Fin k ↪o ℝ) (c : Fin (k + 1) → ℝ)
    {R η : ℝ} (hR : 0 ≤ R) (hc : ∀ i, |c i| ≤ R) (hη : 0 < η)
    (h2η : ∀ (j : ℕ) (hj : j + 1 < k), 2 * η < t ⟨j + 1, hj⟩ - t ⟨j, Nat.lt_of_succ_lt hj⟩)
    {x : ℝ} (hx : x ∉ range t) : |piecewiseRamp hk t c R η x| ≤ R := by
  let ε := η / (2 * R + 1)
  have hε : 0 ≤ ε := (div_pos hη (by positivity)).le
  have hεR : ε * (2 * R) < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * R + 1)]; nlinarith
  dsimp only [piecewiseRamp]
  split_ifs with hm0 hmk hmlt
  · have hx0 : x < t ⟨0, hk⟩ := by
      refine lt_of_le_of_ne (not_lt.1 fun hgt ↦ ?_) (fun heq ↦ hx ⟨⟨0, hk⟩, heq.symm⟩)
      have h0 : 0 < knotCountLt t x := (lt_knotCountLt_iff t ⟨0, hk⟩).2 hgt
      omega
    exact (rampLeft_props (t ⟨0, hk⟩) R η ε x hR hη hεR hx0).1
  · have hxk : t ⟨k - 1, Nat.sub_lt hk one_pos⟩ < x :=
      (lt_knotCountLt_iff t ⟨k - 1, Nat.sub_lt hk one_pos⟩).1 (by omega)
    exact (rampRight_props (t ⟨k - 1, Nat.sub_lt hk one_pos⟩) R η ε x hR hη hεR hxk).1
  · have hmpos : 0 < knotCountLt t x := Nat.pos_of_ne_zero hm0
    have hxa : t ⟨knotCountLt t x - 1,
        Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ < x :=
      (lt_knotCountLt_iff t ⟨knotCountLt t x - 1, _⟩).1 (Nat.sub_lt hmpos one_pos)
    have hxb : x < t ⟨knotCountLt t x, hmlt⟩ :=
      lt_of_le_of_ne (not_lt.1 fun hgt ↦ lt_irrefl (knotCountLt t x)
        ((lt_knotCountLt_iff t ⟨knotCountLt t x, hmlt⟩).2 hgt))
        (fun heq ↦ hx ⟨⟨knotCountLt t x, hmlt⟩, heq.symm⟩)
    have hgap : 2 * η < t ⟨knotCountLt t x, hmlt⟩ -
        t ⟨knotCountLt t x - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ := by
      convert h2η (knotCountLt t x - 1) (by omega) using 3; ext; simp; omega
    exact (rampCell_props hR (hc _) hη hgap hε hεR hxa hxb).1
  · exact absurd (knotCountLt_le_card t x) (by omega)

private lemma piecewiseRamp_eq_of_notMem_nhd {k : ℕ} (hk : 0 < k) (t : Fin k ↪o ℝ)
    (c : Fin (k + 1) → ℝ) (hc0 : c 0 = 0) (hck : c ⟨k, Nat.lt_succ_self k⟩ = 0)
    (R η : ℝ) (hη : 0 < η) {x : ℝ} (hx : x ∉ ⋃ j : Fin k, Icc (t j - η) (t j + η)) :
    piecewiseRamp hk t c R η x =
      c ⟨knotCountLt t x, Nat.lt_succ_of_le (knotCountLt_le_card t x)⟩ := by
  have hdist : ∀ j : Fin k, x < t j - η ∨ t j + η < x := fun j ↦ by
    have hnot : x ∉ Icc (t j - η) (t j + η) := fun hm ↦ hx (mem_iUnion.2 ⟨j, hm⟩)
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    exact hnot
  dsimp only [piecewiseRamp]
  split_ifs with hm0 hmk hmlt
  · have hx0 : x < t ⟨0, hk⟩ - η := (hdist ⟨0, hk⟩).resolve_right fun hgt ↦ by
      have : 0 < knotCountLt t x := (lt_knotCountLt_iff t ⟨0, hk⟩).2 (by linarith)
      omega
    have hfin0 :
        (⟨knotCountLt t x, Nat.lt_succ_of_le (knotCountLt_le_card t x)⟩ : Fin (k + 1)) = 0 :=
      Fin.ext hm0
    simp only [hfin0, hc0, rampLeft, hx0.le, ↓reduceIte]
  · have hxk : t ⟨k - 1, Nat.sub_lt hk one_pos⟩ + η < x :=
      (hdist ⟨k - 1, Nat.sub_lt hk one_pos⟩).resolve_left fun hlt ↦ by
        have hlt_x : t ⟨k - 1, Nat.sub_lt hk one_pos⟩ < x :=
          (lt_knotCountLt_iff t ⟨k - 1, Nat.sub_lt hk one_pos⟩).1 (by omega)
        linarith
    have hfink : (⟨knotCountLt t x, Nat.lt_succ_of_le (knotCountLt_le_card t x)⟩ : Fin (k + 1)) =
        ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hmk
    simp only [hfink, hck, rampRight, hxk.le, ↓reduceIte]
  · have hmpos : 0 < knotCountLt t x := Nat.pos_of_ne_zero hm0
    let j₁ : Fin k := ⟨knotCountLt t x - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩
    have hlt_x : t j₁ < x := (lt_knotCountLt_iff t j₁).1 (Nat.sub_lt hmpos one_pos)
    have ha : t j₁ + η < x := (hdist j₁).resolve_left fun hlt ↦ by linarith
    have hb : x < t ⟨knotCountLt t x, hmlt⟩ - η :=
      (hdist ⟨knotCountLt t x, hmlt⟩).resolve_right fun hgt ↦
        lt_irrefl (knotCountLt t x) ((lt_knotCountLt_iff t ⟨knotCountLt t x, hmlt⟩).2 (by linarith))
    dsimp only [j₁] at ha
    simp only [rampCell, not_lt.2 ha.le, hb.le, ↓reduceIte]
  · exact absurd (knotCountLt_le_card t x) (by omega)

private lemma piecewiseRamp_support_monotone {k : ℕ} (hk : 0 < k) (t : Fin k ↪o ℝ)
    (c : Fin (k + 1) → ℝ) {R η ε : ℝ} (hR : 0 ≤ R) (hc : ∀ i, |c i| ≤ R) (hη : 0 < η)
    (h2η : ∀ (j : ℕ) (hj : j + 1 < k), 2 * η < t ⟨j + 1, hj⟩ - t ⟨j, Nat.lt_of_succ_lt hj⟩)
    (hε : 0 < ε) (hεR : ε * (2 * R) < η) :
    let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | ∃ x v : ℝ,
      ((x ∈ range t ∧ |v| ≤ R) ∨ (x ∉ range t ∧ v = piecewiseRamp hk t c R η x)) ∧
        z = (x, x + ε * v)}
    ∀ ⦃p q : ℝ × ℝ⦄, p ∈ S → q ∈ S → p.1 < q.1 → p.2 ≤ q.2 := by
  intro S p q hp hq hpq
  rcases hp with ⟨x₁, v₁, hv₁, rfl⟩
  rcases hq with ⟨x₂, v₂, hv₂, rfl⟩
  dsimp only at hpq ⊢
  let b : ℝ → ℕ := fun x ↦ knotCountLt t x + knotCountLe t x
  let sep : ℕ → ℝ := fun n ↦
    if n % 2 = 0 then
      if hn : n / 2 < k then t ⟨n / 2, hn⟩ - ε * R else 0
    else
      if hn : n / 2 < k then t ⟨n / 2, hn⟩ + ε * R else 0
  have hsep_succ : ∀ n, n + 1 < 2 * k → sep n ≤ sep (n + 1) := fun n hn ↦ by
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have hj : j < k := by omega
      have hdiv1 : (2 * j) / 2 = j := by omega
      have hdiv2 : (2 * j + 1) / 2 = j := by omega
      simp only [sep, Nat.mul_mod_right, ↓reduceIte, hdiv1, hdiv2, hj, ↓reduceDIte,
        show (2 * j + 1) % 2 ≠ 0 by omega]
      linarith [mul_nonneg hε.le hR]
    · have hj1 : j + 1 < k := by omega
      have hj : j < k := Nat.lt_of_succ_lt hj1
      have hdiv1 : (2 * j + 1) / 2 = j := by omega
      have hdiv2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp only [sep, show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * j + 1 + 1) % 2 = 0 by omega, hdiv1, hdiv2, hj, hj1, ↓reduceDIte]
      have hgap := h2η j hj1
      linarith
  have hsep_mono : ∀ ⦃m n⦄, m ≤ n → n < 2 * k → sep m ≤ sep n := by
    intro m n hmn hn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact (ih (Nat.lt_of_succ_lt hn)).trans (hsep_succ _ hn)
  have hbound : ∀ x v : ℝ,
      ((x ∈ range t ∧ |v| ≤ R) ∨ (x ∉ range t ∧ v = piecewiseRamp hk t c R η x)) →
      b x ≤ 2 * k ∧ (0 < b x → sep (b x - 1) ≤ x + ε * v) ∧
        (b x < 2 * k → x + ε * v ≤ sep (b x)) := by
    intro x v hxv
    rcases hxv with ⟨⟨j, rfl⟩, hv⟩ | ⟨hxr, rfl⟩
    · have hk_at := knotCount_at_knot t j
      have hb : b (t j) = 2 * j.1 + 1 := by simp only [b, hk_at.1, hk_at.2]; ring
      have hvb := abs_le.1 hv
      have hj2 := j.2
      refine ⟨by omega, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · have hdiv : (2 * j.1) / 2 = j.1 := by omega
        simp only [hb, Nat.add_sub_cancel, sep, Nat.mul_mod_right, ↓reduceIte, hdiv, hj2,
          ↓reduceDIte]
        nlinarith
      · have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
        simp only [hb, sep, show (2 * j.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte, hdiv, hj2,
          ↓reduceDIte]
        nlinarith
    · have hlt_le := knotCountLt_eq_knotCountLe_of_notMem t hxr
      set m := knotCountLt t x
      have hb : b x = 2 * m := by simp only [b, ← hlt_le]; ring
      have hmle : m ≤ k := knotCountLt_le_card t x
      refine ⟨by omega, fun hpos ↦ ?_, fun hlt2k ↦ ?_⟩
      · rw [hb] at hpos
        have hm0 : m ≠ 0 := by omega
        dsimp only [piecewiseRamp]
        by_cases hmk : m = k
        · have hmk' : knotCountLt t x = k := hmk
          simp only [hmk', hk.ne', ↓reduceDIte, ↓reduceIte]
          have hxk : t ⟨k - 1, Nat.sub_lt hk one_pos⟩ < x :=
            (lt_knotCountLt_iff t ⟨k - 1, Nat.sub_lt hk one_pos⟩).1 (by omega)
          have hdiv : (2 * m - 1) / 2 = k - 1 := by omega
          simp only [hb, sep, show (2 * m - 1) % 2 ≠ 0 by omega, ↓reduceIte, hdiv,
            Nat.sub_lt hk one_pos, ↓reduceDIte]
          exact (rampRight_props _ R η ε x hR hη hεR hxk).2
        · have hmlt : m < k := lt_of_le_of_ne hmle hmk
          have hm0' : knotCountLt t x ≠ 0 := hm0
          have hmk' : knotCountLt t x ≠ k := hmk
          have hmlt' : knotCountLt t x < k := hmlt
          simp only [hm0', hmk', hmlt', ↓reduceDIte, ↓reduceIte]
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          have hxa : t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ < x :=
            (lt_knotCountLt_iff t ⟨m - 1, _⟩).1 (Nat.sub_lt hmpos one_pos)
          have hxb : x < t ⟨m, hmlt⟩ :=
            lt_of_le_of_ne (not_lt.1 fun hgt ↦ lt_irrefl m ((lt_knotCountLt_iff t ⟨m, hmlt⟩).2 hgt))
              fun heq ↦ hxr ⟨⟨m, hmlt⟩, heq.symm⟩
          have hm1 : (⟨(m - 1) + 1, by omega⟩ : Fin k) = ⟨m, hmlt⟩ := Fin.ext (by dsimp; omega)
          have hm0'' : (⟨m - 1, by omega⟩ : Fin k) =
              ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ := rfl
          have hgap : 2 * η < t ⟨m, hmlt⟩ -
              t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ :=
            hm1 ▸ hm0'' ▸ h2η (m - 1) (by omega)
          have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
          have hm1k : m - 1 < k := by omega
          simp only [hb, sep, show (2 * m - 1) % 2 ≠ 0 by omega, ↓reduceIte, hdiv, hm1k,
            ↓reduceDIte]
          exact (rampCell_props hR (hc _) hη hgap hε.le hεR hxa hxb).2.1
      · rw [hb] at hlt2k
        have hmk : m ≠ k := by omega
        dsimp only [piecewiseRamp]
        by_cases h0 : m = 0
        · have h0' : knotCountLt t x = 0 := h0
          simp only [h0', ↓reduceDIte]
          have hx0 : x < t ⟨0, hk⟩ :=
            lt_of_le_of_ne (not_lt.1 fun hgt ↦ by
              have : 0 < m := (lt_knotCountLt_iff t ⟨0, hk⟩).2 hgt; omega)
              fun heq ↦ hxr ⟨⟨0, hk⟩, heq.symm⟩
          have hdiv : (2 * m) / 2 = 0 := by omega
          simp only [hb, sep, Nat.mul_mod_right, ↓reduceIte, hdiv, hk, ↓reduceDIte]
          exact (rampLeft_props (t ⟨0, hk⟩) R η ε x hR hη hεR hx0).2
        · have hmlt : m < k := lt_of_le_of_ne hmle hmk
          have h0' : knotCountLt t x ≠ 0 := h0
          have hmk' : knotCountLt t x ≠ k := hmk
          have hmlt' : knotCountLt t x < k := hmlt
          simp only [h0', hmk', hmlt', ↓reduceDIte, ↓reduceIte]
          have hmpos : 0 < m := Nat.pos_of_ne_zero h0
          have hxa : t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ < x :=
            (lt_knotCountLt_iff t ⟨m - 1, _⟩).1 (Nat.sub_lt hmpos one_pos)
          have hxb : x < t ⟨m, hmlt⟩ :=
            lt_of_le_of_ne (not_lt.1 fun hgt ↦ lt_irrefl m ((lt_knotCountLt_iff t ⟨m, hmlt⟩).2 hgt))
              fun heq ↦ hxr ⟨⟨m, hmlt⟩, heq.symm⟩
          have hm1 : (⟨(m - 1) + 1, by omega⟩ : Fin k) = ⟨m, hmlt⟩ := Fin.ext (by dsimp; omega)
          have hm0'' : (⟨m - 1, by omega⟩ : Fin k) =
              ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ := rfl
          have hgap : 2 * η < t ⟨m, hmlt⟩ -
              t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ :=
            hm1 ▸ hm0'' ▸ h2η (m - 1) (by omega)
          have hdiv : (2 * m) / 2 = m := by omega
          simp only [hb, sep, Nat.mul_mod_right, ↓reduceIte, hdiv, hmlt, ↓reduceDIte]
          exact (rampCell_props hR (hc _) hη hgap hε.le hεR hxa hxb).2.2
  have hb_mono : b x₁ ≤ b x₂ := by
    have hcm := knotCount_mono t hpq.le
    exact Nat.add_le_add hcm.1 hcm.2
  rcases hb_mono.eq_or_lt with hbeq | hblt
  · have hcm := knotCount_mono t hpq.le
    have h12 := knotCountLt_le_knotCountLe t x₁
    have h22 := knotCountLt_le_knotCountLe t x₂
    have hbeq' : knotCountLt t x₁ + knotCountLe t x₁ = knotCountLt t x₂ + knotCountLe t x₂ := hbeq
    have hlt_eq : knotCountLt t x₁ = knotCountLt t x₂ := by omega
    have hle_eq : knotCountLe t x₁ = knotCountLe t x₂ := by omega
    have hx₁_not : x₁ ∉ range t := by
      rintro ⟨j, hj⟩
      have h1 := knotCount_at_knot t j
      have hlt_j : j.1 < knotCountLt t x₂ := (lt_knotCountLt_iff t j).2 (hj.symm ▸ hpq)
      rw [← hj] at hlt_eq hle_eq
      omega
    have hx₂_not : x₂ ∉ range t := by
      rintro ⟨j, hj⟩
      have h1 := knotCount_at_knot t j
      have hnot : ¬ j.1 < knotCountLe t x₁ := by
        rw [lt_knotCountLe_iff]; exact not_le.2 (hj.symm ▸ hpq)
      rw [← hj] at hle_eq
      omega
    rcases hv₁ with ⟨hx1t, _⟩ | ⟨_, rfl⟩; · exact absurd hx1t hx₁_not
    rcases hv₂ with ⟨hx2t, _⟩ | ⟨_, rfl⟩; · exact absurd hx2t hx₂_not
    unfold piecewiseRamp
    set m := knotCountLt t x₁
    have hm2 : knotCountLt t x₂ = m := hlt_eq.symm
    simp only [hm2]
    split_ifs with hm0 hmk hmlt
    · exact rampLeft_mono hη hεR hpq.le
    · exact rampRight_mono hη hεR hpq.le
    · have hgap : 2 * η < t ⟨m, hmlt⟩ -
          t ⟨m - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos) hmlt⟩ := by
        convert h2η (m - 1) (by omega) using 3; ext; simp; omega
      exact rampCell_mono (hc _) hη hgap hε.le hεR hpq.le
    · exact absurd (knotCountLt_le_card t x₁) (by omega)
  · obtain ⟨_, _, hu1⟩ := hbound x₁ v₁ hv₁
    obtain ⟨hb2_le, hl2, _⟩ := hbound x₂ v₂ hv₂
    have hb1_lt : b x₁ < 2 * k := lt_of_lt_of_le hblt hb2_le
    have hb2_pos : 0 < b x₂ := lt_of_le_of_lt (Nat.zero_le _) hblt
    have hb2_sub_lt : b x₂ - 1 < 2 * k := by omega
    exact (hu1 hb1_lt).trans ((hsep_mono (by omega) hb2_sub_lt).trans (hl2 hb2_pos))

/-! ### 2. `L²` piecewise-affine ramp approximation of real simple functions -/

private lemma exists_sApprox_of_simpleFunc (ν : Measure ℝ) [IsFiniteMeasure ν]
    (s : SimpleFunc ℝ ℝ) (F : Finset ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hRM : (∑ r ∈ s.range.erase 0, |r|) ≤ R) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδne : δ ≠ ∞) :
    ∃ (T : Finset ℝ) (k : ℕ) (t : Fin k ↪o ℝ) (c : Fin (k + 1) → ℝ)
      (s_approx : ℝ → ℝ), 0 < k ∧
      (F : Set ℝ) ⊆ T ∧ range t = (T : Set ℝ) ∧ (∀ i, |c i| ≤ R) ∧
      c 0 = 0 ∧ c ⟨k, Nat.lt_succ_self k⟩ = 0 ∧ Measurable s_approx ∧
      (∀ x, |s_approx x| ≤ R) ∧
      (∀ x ∉ (T : Set ℝ),
        s_approx x = c ⟨knotCountLt t x, Nat.lt_succ_of_le (knotCountLt_le_card t x)⟩) ∧
      eLpNorm (s_approx - ⇑s) 2 ν ≤ δ := by
  let B := s.range.erase 0
  let M := ∑ r ∈ B, |r|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δset : ℝ≥0∞ := (δ / (ENNReal.ofReal (2 * R) * ((B.card : ℝ≥0∞) + 1) + 1)) ^ (2 : ℝ)
  have hδset_pos : 0 < δset := by
    refine ENNReal.rpow_pos (ENNReal.div_pos hδ.ne' ?_) (ENNReal.div_ne_top hδne ?_)
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩), ENNReal.one_ne_top⟩
    · exact (zero_lt_one.trans_le le_add_self).ne'
  classical
  have happrox : ∀ r : B, ∃ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i < b i) ∧
      ν (symmDiff (s ⁻¹' {r.1}) (⋃ i, Ioo (a i) (b i))) < δset := fun r ↦
    exists_finset_Ioo_approx_of_measurableSet ν (s.measurableSet_preimage {r.1}) hδset_pos
  choose nr ar br _ hsym_r using happrox
  let V : ℝ → Set ℝ := fun r ↦ if hr : r ∈ B then ⋃ i : Fin (nr ⟨r, hr⟩),
    Ioo (ar ⟨r, hr⟩ i) (br ⟨r, hr⟩ i) else ∅
  have hVm : ∀ r, MeasurableSet (V r) := fun r ↦ by
    dsimp only [V]; split_ifs
    · exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
    · exact MeasurableSet.empty
  let s_approx : ℝ → ℝ := fun x ↦ ∑ r ∈ B, if x ∈ V r then r else 0
  have hs_approx_m : Measurable s_approx :=
    Finset.measurable_sum _ fun r _ ↦ Measurable.ite (hVm r) measurable_const measurable_const
  have hs_approx_le : ∀ x : ℝ, |s_approx x| ≤ M := fun x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ by
      split_ifs
      · exact le_rfl
      · simp)
  have hs_le : ∀ x : ℝ, |s x| ≤ M := fun x ↦ by
    by_cases hx0 : s x = 0
    · simp [hx0, hM0]
    · exact Finset.single_le_sum (fun r _ ↦ abs_nonneg r)
        (Finset.mem_erase.2 ⟨hx0, SimpleFunc.mem_range_self s x⟩)
  let D_U : Set ℝ := ⋃ r : B, symmDiff (s ⁻¹' {r.1}) (V r.1)
  have hD_U_m : MeasurableSet D_U := MeasurableSet.iUnion fun r ↦
    (s.measurableSet_preimage {r.1}).symmDiff (hVm r.1)
  have hs_agree : ∀ x, x ∉ D_U → s_approx x = s x := fun x hx ↦ by
    have hmem_iff : ∀ r : B, x ∈ V r.1 ↔ s x = r.1 := fun r ↦ by
      have hnot : x ∉ symmDiff (s ⁻¹' {r.1}) (V r.1) := fun hm ↦ hx (mem_iUnion.2 ⟨r, hm⟩)
      simp only [mem_symmDiff, mem_preimage, mem_singleton_iff, not_or, not_and, not_not] at hnot
      exact ⟨fun hv ↦ hnot.2 hv, fun hs ↦ hnot.1 hs⟩
    by_cases hx0 : s x = 0
    · rw [hx0]; simp only [s_approx]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hnotV : x ∉ V r := fun hv ↦
        (Finset.mem_erase.1 hr).1 (((hmem_iff ⟨r, hr⟩).1 hv).symm.trans hx0)
      simp only [hnotV, ↓reduceIte]
    · have hxB : s x ∈ B := Finset.mem_erase.2 ⟨hx0, SimpleFunc.mem_range_self s x⟩
      simp only [s_approx]
      rw [Finset.sum_eq_single (s x) (fun r hr hne ↦ by
          have hnotV : x ∉ V r := fun hv ↦ hne ((hmem_iff ⟨r, hr⟩).1 hv).symm
          simp only [hnotV, ↓reduceIte])
        (fun hnot ↦ absurd hxB hnot)]
      have hV : x ∈ V (s x) := (hmem_iff ⟨s x, hxB⟩).2 rfl
      simp only [hV, ↓reduceIte]
  have hs_diff_lp : eLpNorm (s_approx - ⇑s) 2 ν ≤ δ := by
    have hbd : ∀ x : ℝ,
        ‖(s_approx - ⇑s) x‖ₑ ≤ ‖D_U.indicator (fun _ ↦ ENNReal.ofReal (2 * R)) x‖ₑ :=
      fun x ↦ by
        by_cases hx : x ∈ D_U
        · simp only [indicator_of_mem hx, Pi.sub_apply, eNorm_eq_self]
          rw [Real.eNorm_eq_ofReal_abs]
          have hle : |s_approx x - s x| ≤ |s_approx x| + |s x| := by
            simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (s_approx x) 0 (s x)
          exact ENNReal.ofReal_le_ofReal (hle.trans (by linarith [hs_approx_le x, hs_le x, hRM]))
        · simp only [indicator_of_notMem hx, Pi.sub_apply, hs_agree x hx, sub_self, eNorm_zero,
            le_refl]
    refine (eLpNorm_mono_eNorm (hs_approx_m.sub s.measurable).aestronglyMeasurable hbd).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hD_U_m.nullMeasurableSet,
      eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [Measure.restrict_apply_univ, eNorm_eq_self, ENNReal.toReal_ofNat, one_div]
    have hDU_le : ν D_U ≤ (B.card : ℝ≥0∞) * δset := by
      refine (measure_iUnion_le _).trans ?_
      calc ∑' r : B, ν (symmDiff (s ⁻¹' {r.1}) (V r.1))
          = ∑ r : B, ν (symmDiff (s ⁻¹' {r.1}) (V r.1)) := tsum_fintype _
        _ ≤ ∑ _r : B, δset := Finset.sum_le_sum fun r _ ↦ by
              simp only [V, r.2, ↓reduceDIte]; exact (hsym_r r).le
        _ = (B.card : ℝ≥0∞) * δset := by simp
    have hsq : ((B.card : ℝ≥0∞) * δset) ^ (2 : ℝ)⁻¹ ≤
        ((B.card : ℝ≥0∞) + 1) * (δ / (ENNReal.ofReal (2 * R) * ((B.card : ℝ≥0∞) + 1) + 1)) := by
      have hcard_le : (B.card : ℝ≥0∞) ≤ ((B.card : ℝ≥0∞) + 1) ^ (2 : ℝ) := by
        rw [ENNReal.rpow_two]; have : (B.card : ℝ) ≤ ((B.card : ℝ) + 1) ^ 2 := by nlinarith
        exact_mod_cast this
      calc ((B.card : ℝ≥0∞) * δset) ^ (2 : ℝ)⁻¹
          ≤ (((B.card : ℝ≥0∞) + 1) ^ (2 : ℝ) * δset) ^ (2 : ℝ)⁻¹ := by gcongr
        _ = ((B.card : ℝ≥0∞) + 1) *
              (δ / (ENNReal.ofReal (2 * R) * ((B.card : ℝ≥0∞) + 1) + 1)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
            simp only [δset, ← ENNReal.rpow_mul, mul_inv_cancel₀ (two_ne_zero (α := ℝ)),
              ENNReal.rpow_one]
    calc ENNReal.ofReal (2 * R) * ν D_U ^ (2 : ℝ)⁻¹
        ≤ ENNReal.ofReal (2 * R) * ((B.card : ℝ≥0∞) * δset) ^ (2 : ℝ)⁻¹ := by gcongr
      _ ≤ ENNReal.ofReal (2 * R) * (((B.card : ℝ≥0∞) + 1) *
            (δ / (ENNReal.ofReal (2 * R) * ((B.card : ℝ≥0∞) + 1) + 1))) := by gcongr
      _ = (ENNReal.ofReal (2 * R) * ((B.card : ℝ≥0∞) + 1)) /
            (ENNReal.ofReal (2 * R) * ((B.card : ℝ≥0∞) + 1) + 1) * δ := by
          rw [← mul_assoc, mul_div_assoc', ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          ac_rfl
      _ ≤ 1 * δ := by gcongr; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
      _ = δ := one_mul δ
  let endpts : Finset ℝ := B.attach.biUnion fun r ↦
    Finset.univ.image (ar r) ∪ Finset.univ.image (br r)
  let T : Finset ℝ := insert 0 (F ∪ endpts)
  let k := T.card
  have hk : 0 < k := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  let t : Fin k ↪o ℝ := T.orderEmbOfFin rfl
  have hT_eq : range t = (T : Set ℝ) := by simp [t]
  let c : Fin (k + 1) → ℝ := fun m ↦
    if hm : 0 < m.1 ∧ m.1 < k then
      s_approx ((t ⟨m.1 - 1, Nat.lt_trans (Nat.sub_lt hm.1 one_pos) hm.2⟩ + t ⟨m.1, hm.2⟩) / 2)
    else 0
  have hc_abs : ∀ m, |c m| ≤ R := fun m ↦ by
    dsimp only [c]; split_ifs
    · exact (hs_approx_le _).trans hRM
    · simpa using hR
  have hc0 : c 0 = 0 := by simp [c]
  have hck : c ⟨k, Nat.lt_succ_self k⟩ = 0 := by simp [c]
  have hs_step : ∀ x, x ∉ (T : Set ℝ) →
      s_approx x = c ⟨knotCountLt t x, Nat.lt_succ_of_le (knotCountLt_le_card t x)⟩ := by
    intro x hxT
    have hx_not : x ∉ range t := hT_eq ▸ hxT
    set m := knotCountLt t x
    have hmle : m ≤ k := knotCountLt_le_card t x
    have hend_mem : ∀ r : B, ∀ i : Fin (nr r), ar r i ∈ range t ∧ br r i ∈ range t := fun r i ↦ by
      rw [hT_eq]
      refine ⟨Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨r, Finset.mem_attach _ _, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))),
        Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨r, Finset.mem_attach _ _, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)))⟩
    rcases eq_or_ne m 0 with hm0 | hm0
    · have hx0 : x < t ⟨0, hk⟩ := lt_of_le_of_ne (not_lt.1 fun hgt ↦ by
        have : 0 < m := (lt_knotCountLt_iff t ⟨0, hk⟩).2 hgt; omega)
        fun heq ↦ hx_not ⟨⟨0, hk⟩, heq.symm⟩
      have hs0 : s_approx x = 0 := Finset.sum_eq_zero fun r hr ↦ by
        simp only [V, hr, ↓reduceDIte]
        have hnot : x ∉ ⋃ i, Ioo (ar ⟨r, hr⟩ i) (br ⟨r, hr⟩ i) := fun hv ↦ by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hv
          obtain ⟨j, hj⟩ := (hend_mem ⟨r, hr⟩ i).1
          have : t ⟨0, hk⟩ ≤ t j := t.monotone (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
          linarith [hi.1]
        simp only [hnot, ↓reduceIte]
      rw [hs0, show (⟨m, Nat.lt_succ_of_le hmle⟩ : Fin (k + 1)) = 0 from Fin.ext hm0, hc0]
    · rcases eq_or_ne m k with hmk | hmk
      · have hxk : t ⟨k - 1, Nat.sub_lt hk one_pos⟩ < x :=
          (lt_knotCountLt_iff t ⟨k - 1, Nat.sub_lt hk one_pos⟩).1 (by omega)
        have hsk : s_approx x = 0 := Finset.sum_eq_zero fun r hr ↦ by
          simp only [V, hr, ↓reduceDIte]
          have hnot : x ∉ ⋃ i, Ioo (ar ⟨r, hr⟩ i) (br ⟨r, hr⟩ i) := fun hv ↦ by
            obtain ⟨i, hi⟩ := mem_iUnion.1 hv
            obtain ⟨j, hj⟩ := (hend_mem ⟨r, hr⟩ i).2
            have : t j ≤ t ⟨k - 1, Nat.sub_lt hk one_pos⟩ :=
              t.monotone (Fin.le_iff_val_le_val.2 (Nat.le_pred_of_lt j.2))
            linarith [hi.2]
          simp only [hnot, ↓reduceIte]
        rw [hsk, show (⟨m, Nat.lt_succ_of_le hmle⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ from Fin.ext hmk, hck]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hmlt : m < k := lt_of_le_of_ne hmle hmk
        have hxa : t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ < x :=
          (lt_knotCountLt_iff t ⟨m - 1, _⟩).1 (Nat.sub_lt hmpos one_pos)
        have hxb : x < t ⟨m, hmlt⟩ := lt_of_le_of_ne (not_lt.1 fun hgt ↦
          lt_irrefl m ((lt_knotCountLt_iff t ⟨m, hmlt⟩).2 hgt))
          fun heq ↦ hx_not ⟨⟨m, hmlt⟩, heq.symm⟩
        let mid := (t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ + t ⟨m, hmlt⟩) / 2
        have hmid_a : t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ < mid := by
          dsimp only [mid]; linarith
        have hmid_b : mid < t ⟨m, hmlt⟩ := by dsimp only [mid]; linarith
        have hc_mid : c ⟨m, Nat.lt_succ_of_le hmle⟩ = s_approx mid := by
          simp only [c, hmpos, hmlt, and_self, ↓reduceDIte]; rfl
        rw [hc_mid]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have heq_iff : x ∈ V r ↔ mid ∈ V r := by
          dsimp only [V]; simp only [hr, ↓reduceDIte, mem_iUnion, mem_Ioo]
          refine exists_congr fun i ↦ and_congr ?_ ?_
          · obtain ⟨j, hj⟩ := (hend_mem ⟨r, hr⟩ i).1
            rw [← hj]
            rcases lt_or_ge j.1 m with hjlt | hjge
            · have hle : t j ≤ t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ :=
                t.monotone (Fin.le_iff_val_le_val.2 (by dsimp; omega))
              exact ⟨fun _ ↦ hle.trans_lt hmid_a, fun _ ↦ hle.trans_lt hxa⟩
            · have hle : t ⟨m, hmlt⟩ ≤ t j := t.monotone (Fin.le_iff_val_le_val.2 hjge)
              exact ⟨fun h ↦ absurd (hxb.trans_le hle) (not_lt.2 h.le),
                fun h ↦ absurd (hmid_b.trans_le hle) (not_lt.2 h.le)⟩
          · obtain ⟨j, hj⟩ := (hend_mem ⟨r, hr⟩ i).2
            rw [← hj]
            rcases lt_or_ge j.1 m with hjlt | hjge
            · have hle : t j ≤ t ⟨m - 1, Nat.lt_trans (Nat.sub_lt hmpos one_pos) hmlt⟩ :=
                t.monotone (Fin.le_iff_val_le_val.2 (by dsimp; omega))
              exact ⟨fun h ↦ absurd (hle.trans_lt hxa) (not_lt.2 h.le),
                fun h ↦ absurd (hle.trans_lt hmid_a) (not_lt.2 h.le)⟩
            · have hle : t ⟨m, hmlt⟩ ≤ t j := t.monotone (Fin.le_iff_val_le_val.2 hjge)
              exact ⟨fun _ ↦ hmid_b.trans_le hle, fun _ ↦ hxb.trans_le hle⟩
        simp only [heq_iff]
  refine ⟨T, k, t, c, s_approx, hk,
    fun _ hxF ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hxF),
    hT_eq, hc_abs, hc0, hck, hs_approx_m, fun x ↦ (hs_approx_le x).trans hRM, hs_step, hs_diff_lp⟩

/-- Given a finite atomless Borel measure `ν` on `ℝ`, a simple function `s`, a finite knot set
`F`, and a velocity cap `R ≥ ∑ r ∈ s.range.erase 0, |r|`, constructs a bounded measurable
piecewise-affine ramp `g` within `2 * δ` of `s` in `L²(ν)` whose extension `x ↦ x + ε v` is
monotone across both `g` off `T` and arbitrary `|v| ≤ R` on `T` for all small `ε > 0`. -/
theorem exists_piecewiseRamp_approx_of_simpleFunc (ν : Measure ℝ) [IsFiniteMeasure ν]
    [NullSingletonClass ν] (s : SimpleFunc ℝ ℝ) (F : Finset ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hRM : (∑ r ∈ s.range.erase 0, |r|) ≤ R) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδne : δ ≠ ∞) :
    ∃ (T : Finset ℝ) (k : ℕ) (t : Fin k ↪o ℝ) (η : ℝ) (g : ℝ → ℝ), 0 < k ∧
      (F : Set ℝ) ⊆ T ∧ range t = (T : Set ℝ) ∧ 0 < η ∧ Measurable g ∧
      (∀ x ∉ (T : Set ℝ), |g x| ≤ R) ∧ eLpNorm (⇑s - g) 2 ν < 2 * δ ∧
      ∀ {ε : ℝ}, 0 < ε → ε * (2 * R) < η →
        let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | ∃ x v : ℝ,
          ((x ∈ (T : Set ℝ) ∧ |v| ≤ R) ∨ (x ∉ (T : Set ℝ) ∧ v = g x)) ∧ z = (x, x + ε * v)}
        ∀ ⦃p q : ℝ × ℝ⦄, p ∈ S → q ∈ S → p.1 < q.1 → p.2 ≤ q.2 := by
  obtain ⟨T, k, t, c, s_approx, hk, hFT, hTeq, hc_abs, hc0, hck, hs_m, hs_le, hs_step, hs_lp⟩ :=
    exists_sApprox_of_simpleFunc ν s F hR hRM hδ hδne
  let dmin : ℝ := if hk1 : k ≤ 1 then 1 else
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.sub_pos_of_lt (lt_of_not_ge hk1)⟩⟩)
      fun j : Fin (k - 1) ↦ t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩
  have hdmin_pos : 0 < dmin := by
    dsimp only [dmin]; split_ifs with hk1
    · exact zero_lt_one
    · rw [Finset.lt_inf'_iff]
      intro j _; exact sub_pos.2 (t.strictMono (by simp [Fin.lt_def]))
  let Z : ℕ → Set ℝ := fun n ↦ ⋃ j : Fin k,
    Icc (t j - dmin / (4 * ((n : ℝ) + 1))) (t j + dmin / (4 * ((n : ℝ) + 1)))
  have hZ_anti : Antitone Z := fun m n hmn ↦ iUnion_mono fun j ↦ by
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hdiv : dmin / (4 * ((n : ℝ) + 1)) ≤ dmin / (4 * ((m : ℝ) + 1)) :=
      div_le_div_of_nonneg_left hdmin_pos.le (by positivity) (by linarith)
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hZ_inter : (⋂ n : ℕ, Z n) = range t := by
    refine Subset.antisymm (fun x hx ↦ ?_) (subset_iInter fun n ↦ by
      rintro x ⟨j, rfl⟩
      exact mem_iUnion.2 ⟨j, sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩)
    by_contra hxr
    have hpos : ∀ j : Fin k, ∃ N : ℕ, dmin / (4 * ((N : ℝ) + 1)) < |x - t j| := fun j ↦ by
      have hne : |x - t j| > 0 := abs_pos.2 (sub_ne_zero.2 fun h ↦ hxr ⟨j, h.symm⟩)
      have h4pos : (0 : ℝ) < dmin / 4 := div_pos hdmin_pos (by norm_num)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hne h4pos)
      refine ⟨N, ?_⟩
      rw [one_div] at hN
      have hmul : ((N : ℝ) + 1)⁻¹ * (dmin / 4) < |x - t j| := (lt_div_iff₀ h4pos).1 hN
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      have hid : dmin / (4 * ((N : ℝ) + 1)) = ((N : ℝ) + 1)⁻¹ * (dmin / 4) := by field_simp [hN1]
      linarith
    choose N_j hN_j using hpos
    obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_iInter.1 hx (Finset.univ.sup N_j))
    have hleN : dmin / (4 * (((Finset.univ.sup N_j : ℕ) : ℝ) + 1)) ≤
        dmin / (4 * ((N_j j : ℝ) + 1)) :=
      div_le_div_of_nonneg_left hdmin_pos.le (by positivity) (by
        have : N_j j ≤ Finset.univ.sup N_j := Finset.le_sup (Finset.mem_univ j)
        have : (N_j j : ℝ) ≤ ((Finset.univ.sup N_j : ℕ) : ℝ) := by exact_mod_cast this
        linarith)
    have hlt := hleN.trans_lt (hN_j j)
    rw [mem_Icc] at hj
    exact hlt.not_ge (abs_le.2 ⟨by linarith [hj.1], by linarith [hj.2]⟩)
  have hZ_tend : Tendsto (fun n : ℕ ↦ ν (Z n)) atTop (𝓝 0) := by
    have hm : ∀ n : ℕ, NullMeasurableSet (Z n) ν := fun n ↦
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).nullMeasurableSet
    have ht := tendsto_measure_iInter_atTop hm hZ_anti ⟨0, measure_ne_top _ _⟩
    have hnull : ν (range t) = 0 := (finite_range t).measure_zero _
    rwa [hZ_inter, hnull] at ht
  have hZ_mul_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * R) * (ν (Z n)) ^ (2 : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have ht_pow : Tendsto (fun n : ℕ ↦ (ν (Z n)) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
      have ht0 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0).comp hZ_tend
      rwa [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)] at ht0
    rw [← mul_zero (ENNReal.ofReal (2 * R))]
    exact ENNReal.Tendsto.const_mul ht_pow (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨Nη, hNη⟩ := (hZ_mul_tend.eventually (gt_mem_nhds hδ)).exists
  let η : ℝ := dmin / (4 * ((Nη : ℝ) + 1))
  have hη : 0 < η := div_pos hdmin_pos (by positivity)
  have h2η : ∀ (j : ℕ) (hj : j + 1 < k),
      2 * η < t ⟨j + 1, hj⟩ - t ⟨j, Nat.lt_of_succ_lt hj⟩ := fun j hj ↦ by
    have hk1 : ¬ k ≤ 1 := by omega
    have hj' : (⟨j, Nat.lt_sub_of_add_lt hj⟩ : Fin (k - 1)) ∈ Finset.univ := Finset.mem_univ _
    have hinf : dmin ≤ t ⟨j + 1, hj⟩ - t ⟨j, Nat.lt_of_succ_lt hj⟩ := by
      dsimp only [dmin]; simp only [hk1, ↓reduceDIte]
      exact Finset.inf'_le (fun l : Fin (k - 1) ↦ t ⟨l.1 + 1, by omega⟩ - t ⟨l.1, by omega⟩) hj'
    have : 2 * η ≤ dmin / 2 := by
      dsimp only [η]
      have h1 : (1 : ℝ) ≤ (Nη : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Nη]
      calc 2 * (dmin / (4 * ((Nη : ℝ) + 1))) = (dmin / 2) / ((Nη : ℝ) + 1) := by
            field_simp; ring
        _ ≤ (dmin / 2) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h1
        _ = dmin / 2 := div_one _
    linarith
  let g := piecewiseRamp hk t c R η
  have hgm : Measurable g := measurable_piecewiseRamp hk t c R η
  have hg_abs : ∀ x ∉ (T : Set ℝ), |g x| ≤ R := fun x hx ↦
    piecewiseRamp_abs_le hk t c hR hc_abs hη h2η (hTeq ▸ hx)
  have hg_diff_lp : eLpNorm (g - s_approx) 2 ν < δ := by
    have hbd : ∀ᵐ x ∂ν,
        ‖(g - s_approx) x‖ₑ ≤ ‖(Z Nη).indicator (fun _ ↦ ENNReal.ofReal (2 * R)) x‖ₑ := by
      have hT_null : ν (T : Set ℝ) = 0 := T.finite_toSet.measure_zero _
      have hT_ae : ∀ᵐ x ∂ν, x ∉ (T : Set ℝ) := compl_mem_ae_iff.2 hT_null
      refine hT_ae.mono fun x hxT ↦ ?_
      by_cases hxZ : x ∈ Z Nη
      · simp only [indicator_of_mem hxZ, Pi.sub_apply, eNorm_eq_self]
        rw [Real.eNorm_eq_ofReal_abs]
        have hle : |g x - s_approx x| ≤ |g x| + |s_approx x| := by
          simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (g x) 0 (s_approx x)
        exact ENNReal.ofReal_le_ofReal (hle.trans (by linarith [hg_abs x hxT, hs_le x]))
      · have hgx : g x = s_approx x := by
          dsimp only [g]
          rw [piecewiseRamp_eq_of_notMem_nhd hk t c hc0 hck R η hη hxZ, hs_step x hxT]
        simp [hgx, indicator_of_notMem hxZ]
    refine (eLpNorm_mono_eNorm_ae (hgm.sub hs_m).aestronglyMeasurable hbd).trans_lt ?_
    have hZm : MeasurableSet (Z Nη) := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hZm.nullMeasurableSet,
      eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top]
    simpa [Measure.restrict_apply_univ, eNorm_eq_self, ENNReal.toReal_ofNat, one_div] using hNη
  have hsg_lp : eLpNorm (⇑s - g) 2 ν < 2 * δ := by
    have heq1 : eLpNorm (⇑s - g) 2 ν = eLpNorm (g - ⇑s) 2 ν := by rw [← eLpNorm_neg, neg_sub]
    rw [heq1]
    have hadd' : eLpNorm (g - ⇑s) 2 ν ≤
        eLpNorm (g - s_approx) 2 ν + eLpNorm (s_approx - ⇑s) 2 ν := by
      simpa only [sub_add_sub_cancel] using
        eLpNorm_add_le (f := g - s_approx) (g := s_approx - ⇑s) one_le_two
    calc eLpNorm (g - ⇑s) 2 ν
        ≤ eLpNorm (g - s_approx) 2 ν + eLpNorm (s_approx - ⇑s) 2 ν := hadd'
      _ < δ + δ := (add_le_add le_rfl hs_lp).trans_lt (ENNReal.add_lt_add_right hδne hg_diff_lp)
      _ = 2 * δ := (two_mul δ).symm
  refine ⟨T, k, t, η, g, hk, hFT, hTeq, hη, hgm, hg_abs, hsg_lp, fun {ε} hε hεR ↦ ?_⟩
  simpa only [hTeq] using piecewiseRamp_support_monotone hk t c hR hc_abs hη h2η hε hεR

end MeasureTheory
