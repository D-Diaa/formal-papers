module

public import PaperLib.NumberTheory.Farey.ContinuedFractionStats

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Farey–Gauss Equidistribution Bridge and Characteristic-Function Limits

This module establishes the asymptotic equidistribution bridge between Farey sequences
$\mathcal{F}_Q = \mathrm{Rat.fareyFinset}\,Q$ and Lebesgue integrals on $[0, 1]$ for:

1. Bounded functions `H : ℝ → ℂ` that are continuous on every level-`k` open
   continued-fraction cylinder (`Rat.tendsto_sum_fareyFinset_div_integral_of_piecewiseContinuous`);
2. Continuous functions on `[0, 1]` and bounded continuous functions on `(0, 1]`
   (`Rat.tendsto_sum_fareyFinset_div_integral_of_continuousOn`,
   `Rat.tendsto_sum_fareyFinset_div_integral_of_continuousOn_Ioc`);
3. Functions of the first `k` partial quotients `(a_1(x), …, a_k(x))` and the `k`-th
   Gauss-map iterate `T^k(x)` (`Rat.tendsto_sum_fareyFinset_prefixDigits_tail_div_integral`,
   `Rat.tendsto_sum_fareyFinset_prefixDigits_div_integral`);
4. Joint functions of the Gauss-map orbit `(x, Tx, …, T^{k-1} x)` (`[BD1, Thm 3.1]`
   joint distribution of `[1/Tx, 1/x]`, etc.) and their characteristic functions
   (`Rat.tendsto_sum_fareyFinset_gaussMap_tuple_div_integral`,
   `Rat.tendsto_charFun_fareyFinset_prefixDigits_tail`).
-/

@[expose] public section

open scoped Finset

namespace Rat

/-! ### Farey–Gauss Equidistribution Bridge -/

section EquidistributionBridge

private lemma tendsto_inv_sq_atTop (c : ℝ) :
    Filter.Tendsto (fun Q : ℕ ↦ c / (Q : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  have hp : Filter.Tendsto (fun Q : ℕ ↦ (Q : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max b 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : (max b 1 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith [le_max_right b 1]
    have hnb : b ≤ (n : ℝ) := by
      have : (max b 1 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith [le_max_left b 1]
    nlinarith
  simpa using (tendsto_const_nhds (x := c)).div_atTop hp

/-- Weyl open-subinterval equidistribution for Farey fractions: for `0 ≤ a ≤ b ≤ 1`,
`#((fareyFinset Q).filter fun r ↦ a < (r : ℝ) ∧ (r : ℝ) < b) / #(fareyFinset Q) → b - a`. -/
lemma tendsto_card_fareyFinset_filter_Ioo_div {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun Q : ℕ ↦
        (#((fareyFinset Q).filter fun r : ℚ ↦ a < (r : ℝ) ∧ (r : ℝ) < b) : ℝ) /
          (#(fareyFinset Q) : ℝ))
      Filter.atTop (nhds (b - a)) := by
  have hIcc := tendsto_card_fareyFinset_filter_Icc_div ha hab hb
  have hinv_card : Filter.Tendsto (fun Q : ℕ ↦ (2 : ℝ) / (#(fareyFinset Q) : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_inv_sq_atTop 8)
    filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    have hF := quarter_sq_le_card_fareyFinset hQ
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    calc (2 : ℝ) / (#(fareyFinset Q) : ℝ)
        ≤ 2 / ((Q : ℝ) ^ 2 / 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hF
      _ = 8 / (Q : ℝ) ^ 2 := by ring
  have hdiff : ∀ Q : ℕ,
      (#((fareyFinset Q).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) : ℝ) /
          (#(fareyFinset Q) : ℝ) -
        (#((fareyFinset Q).filter fun r : ℚ ↦ a < (r : ℝ) ∧ (r : ℝ) < b) : ℝ) /
          (#(fareyFinset Q) : ℝ) ≤
      (2 : ℝ) / (#(fareyFinset Q) : ℝ) := by
    intro Q
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsub : ((fareyFinset Q).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) ⊆
        ((fareyFinset Q).filter fun r : ℚ ↦ a < (r : ℝ) ∧ (r : ℝ) < b) ∪
          (((fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) = a) ∪
            ((fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) = b)) := by
      intro r hr; rw [Finset.mem_filter] at hr
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases eq_or_lt_of_le hr.2.1 with ha' | ha'
      · exact Or.inr (Or.inl ⟨hr.1, ha'.symm⟩)
      · rcases eq_or_lt_of_le hr.2.2 with hb' | hb'
        · exact Or.inr (Or.inr ⟨hr.1, hb'⟩)
        · exact Or.inl ⟨hr.1, ha', hb'⟩
    have hc1 : (#((fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) = a)) ≤ 1 :=
      Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ ↦
        Rat.cast_injective ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
    have hc2 : (#((fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) = b)) ≤ 1 :=
      Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ ↦
        Rat.cast_injective ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
    have hle := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _) |>.trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have hleR : ((#((fareyFinset Q).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) : ℕ) : ℝ) ≤
        (#((fareyFinset Q).filter fun r : ℚ ↦ a < (r : ℝ) ∧ (r : ℝ) < b) : ℝ) + 2 := by
      exact_mod_cast (hle.trans (by omega))
    linarith
  have hle_diag : ∀ Q : ℕ,
      (#((fareyFinset Q).filter fun r : ℚ ↦ a < (r : ℝ) ∧ (r : ℝ) < b) : ℝ) /
          (#(fareyFinset Q) : ℝ) ≤
        (#((fareyFinset Q).filter fun r : ℚ ↦ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b) : ℝ) /
          (#(fareyFinset Q) : ℝ) := by
    intro Q
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun r hr ↦ ?_))
      (Nat.cast_nonneg _)
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.1.le, hr.2.2.le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hIcc.sub hinv_card) hIcc ?_ hle_diag
  intro Q; linarith [hdiff Q]

private noncomputable def padWord (k : ℕ) (w : Fin k → ℕ) : ℕ → ℕ :=
  fun j ↦ if h : 1 ≤ j ∧ j ≤ k then w ⟨j - 1, by omega⟩ else 1

private lemma padWord_valid {k : ℕ} (w : Fin k → ℕ) (hw : ∀ j, 1 ≤ w j) :
    ∀ j, 1 ≤ j → j ≤ k → 1 ≤ padWord k w j := by
  intro j h1 hk; simp only [padWord, h1, hk, and_self, ↓reduceDIte]; exact hw _

private lemma padWord_snoc_eq {k : ℕ} (w : Fin k → ℕ) (b : ℕ) :
    ∀ j, 1 ≤ j → j ≤ k → padWord (k + 1) (Fin.snoc w b) j = padWord k w j := by
  intro j h1 hk
  simp only [padWord, h1, hk, and_self, ↓reduceDIte, show j ≤ k + 1 by omega]
  have hlt : j - 1 < k := by omega
  simp [Fin.snoc, hlt]

private lemma padWord_snoc_last {k : ℕ} (w : Fin k → ℕ) (b : ℕ) :
    padWord (k + 1) (Fin.snoc w b) (k + 1) = b := by
  simp only [padWord, show 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 by omega]
  simp [Fin.snoc]

private lemma mem_Ioo_zero_one_subset_union_openCylinder (k : ℕ) :
    Set.Ioo (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ) ⊆
      ⋃ w : {w : Fin k → ℕ // ∀ j, 1 ≤ w j},
        GenContFract.openCylinder (padWord k w.1) k := by
  intro x ⟨hx, hx_irrat⟩
  have hirr : Irrational x := fun ⟨q, hq⟩ ↦ hx_irrat ⟨q, hq⟩
  have hd := (GenContFract.irrational_iff_forall_one_le_cfDigit
    (Set.Ioo_subset_Ico_self hx)).mp hirr
  let w : Fin k → ℕ := fun j ↦ GenContFract.cfDigit x (j.1 + 1)
  have hw : ∀ j, 1 ≤ w j := fun j ↦ hd (j.1 + 1) (by omega)
  refine Set.mem_iUnion.mpr ⟨⟨w, hw⟩,
    (GenContFract.mem_openCylinder_iff_of_irrational (Set.Ioo_subset_Ico_self hx) hirr
      (padWord_valid w hw)).mpr fun j hj1 hjk ↦ ?_⟩
  simp only [padWord, hj1, hjk, and_self, ↓reduceDIte, w]
  congr 1; omega

private lemma intervalIntegrable_of_piecewiseContinuous {k : ℕ} {H : ℝ → ℂ} {M : ℝ}
    (hM : ∀ x, ‖H x‖ ≤ M)
    (hcont : ∀ a : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) →
      ContinuousOn H (GenContFract.openCylinder a k)) :
    IntervalIntegrable H MeasureTheory.volume 0 1 := by
  let W := {w : Fin k → ℕ // ∀ j, 1 ≤ w j}
  let U : Set ℝ := ⋃ w : W, GenContFract.openCylinder (padWord k w.1) k
  have hopen_cyl : ∀ w : W, IsOpen (GenContFract.openCylinder (padWord k w.1) k) :=
    fun w ↦ GenContFract.isOpen_openCylinder _ _
  have hopenU : IsOpen U := isOpen_iUnion hopen_cyl
  have hcontU : ContinuousOn H U := by
    intro x hx
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hx
    have hcw := hcont (padWord k w.1) (padWord_valid w.1 w.2) x hw
    exact (hcw.continuousAt ((hopen_cyl w).mem_nhds hw)).continuousWithinAt
  have haeU : MeasureTheory.AEStronglyMeasurable H (MeasureTheory.volume.restrict U) :=
    hcontU.aestronglyMeasurable hopenU.measurableSet
  have hnull : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 \ U) = 0 := by
    have hsub : Set.Ioc (0 : ℝ) 1 \ U ⊆ Set.range (Rat.cast : ℚ → ℝ) ∪ {1} := by
      intro x ⟨hx, hxU⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · exact Or.inr rfl
      · exact Or.inl (by
          by_contra hnot
          exact hxU (mem_Ioo_zero_one_subset_union_openCylinder k ⟨⟨hx.1, hx1⟩, hnot⟩))
    have hcnt : (Set.range (Rat.cast : ℚ → ℝ) ∪ {1}).Countable :=
      (Set.countable_range _).union (Set.countable_singleton _)
    exact MeasureTheory.measure_mono_null hsub (hcnt.measure_zero MeasureTheory.volume)
  have hae : MeasureTheory.AEStronglyMeasurable H
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    have hle : MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) ≤
        MeasureTheory.volume.restrict (U ∪ (Set.Ioc 0 1 \ U)) :=
      MeasureTheory.Measure.restrict_mono (fun x hx ↦ by
        by_cases hxU : x ∈ U <;> [exact Or.inl hxU; exact Or.inr ⟨hx, hxU⟩]) le_rfl
    have heq : MeasureTheory.volume.restrict (U ∪ (Set.Ioc 0 1 \ U)) =
        MeasureTheory.volume.restrict U := by
      rw [MeasureTheory.Measure.restrict_union₀
        (Disjoint.aedisjoint (Disjoint.symm disjoint_sdiff_self_left))
        (MeasureTheory.NullMeasurableSet.of_null hnull),
        MeasureTheory.Measure.restrict_eq_zero.mpr hnull, add_zero]
    exact haeU.mono_measure (hle.trans_eq heq)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hintM : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioc 0 1) MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (hs := by simp)
  exact hintM.mono' hae (Filter.Eventually.of_forall fun x ↦ by
    have h0 : 0 ≤ M := le_trans (norm_nonneg (H 0)) (hM 0)
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hM x)

private lemma cylinderParamEval_image_Ioo {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) :
    (GenContFract.cylinderParamEval a k) '' Set.Ioo u v =
      Set.Ioo (min (GenContFract.cylinderParamEval a k u) (GenContFract.cylinderParamEval a k v))
        (max (GenContFract.cylinderParamEval a k u) (GenContFract.cylinderParamEval a k v)) := by
  have hcont := GenContFract.continuousOn_cylinderParamEval ha
  rcases Nat.even_or_odd k with he | ho
  · have hmono := GenContFract.strictMonoOn_cylinderParamEval_of_even ha he
    have hlt : GenContFract.cylinderParamEval a k u < GenContFract.cylinderParamEval a k v :=
      hmono hu0 (hu0.trans huv.le) huv
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    ext y; constructor
    · rintro ⟨t, ⟨hut, htv⟩, rfl⟩
      exact ⟨hmono hu0 (hu0.trans hut.le) hut,
        hmono (hu0.trans hut.le) (hu0.trans huv.le) htv⟩
    · rintro ⟨hy1, hy2⟩
      have himg : Set.Icc (GenContFract.cylinderParamEval a k u)
            (GenContFract.cylinderParamEval a k v) ⊆
          GenContFract.cylinderParamEval a k '' Set.Icc u v :=
        intermediate_value_Icc huv.le (hcont.mono fun t ht ↦ le_trans hu0 ht.1)
      obtain ⟨t, htIcc, rfl⟩ := himg ⟨hy1.le, hy2.le⟩
      have hut : u < t := lt_of_le_of_ne htIcc.1 fun h ↦ by subst h; exact (lt_irrefl _ hy1)
      have htv : t < v := lt_of_le_of_ne htIcc.2 fun h ↦ by subst h; exact (lt_irrefl _ hy2)
      exact ⟨t, ⟨hut, htv⟩, rfl⟩
  · have hanti := GenContFract.strictAntiOn_cylinderParamEval_of_odd ha ho
    have hlt : GenContFract.cylinderParamEval a k v < GenContFract.cylinderParamEval a k u :=
      hanti hu0 (hu0.trans huv.le) huv
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    ext y; constructor
    · rintro ⟨t, ⟨hut, htv⟩, rfl⟩
      exact ⟨hanti (hu0.trans hut.le) (hu0.trans huv.le) htv,
        hanti hu0 (hu0.trans hut.le) hut⟩
    · rintro ⟨hy1, hy2⟩
      have himg : Set.Icc (GenContFract.cylinderParamEval a k v)
            (GenContFract.cylinderParamEval a k u) ⊆
          GenContFract.cylinderParamEval a k '' Set.Icc u v :=
        intermediate_value_Icc' huv.le (hcont.mono fun t ht ↦ le_trans hu0 ht.1)
      obtain ⟨t, htIcc, rfl⟩ := himg ⟨hy1.le, hy2.le⟩
      have hut : u < t := lt_of_le_of_ne htIcc.1 fun h ↦ by subst h; exact (lt_irrefl _ hy2)
      have htv : t < v := lt_of_le_of_ne htIcc.2 fun h ↦ by subst h; exact (lt_irrefl _ hy1)
      exact ⟨t, ⟨hut, htv⟩, rfl⟩

private lemma cylinderParamEval_abs_sub_one_le {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    |GenContFract.cylinderParamEval a k δ - GenContFract.cylinderParamEval a k 0| +
      |GenContFract.cylinderParamEval a k 1 - GenContFract.cylinderParamEval a k (1 - δ)| ≤
      3 * δ * MeasureTheory.volume.real (GenContFract.openCylinder a k) := by
  have hq : (0 : ℝ) < (GenContFract.cfDenSeq a k : ℝ) :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ (GenContFract.cfDenPrev a k : ℝ) := Nat.cast_nonneg _
  have hvol : MeasureTheory.volume.real (GenContFract.openCylinder a k) =
      1 / ((GenContFract.cfDenSeq a k : ℝ) *
        ((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ))) := by
    rw [MeasureTheory.measureReal_def, GenContFract.volume_openCylinder ha,
      ENNReal.toReal_ofReal (by positivity)]
  have hsub1 := GenContFract.cylinderParamEval_sub ha le_rfl hδ0
  have hsub2 := GenContFract.cylinderParamEval_sub ha (by linarith : 0 ≤ 1 - δ) zero_le_one
  have habs1 : |GenContFract.cylinderParamEval a k δ - GenContFract.cylinderParamEval a k 0| =
      δ / (((GenContFract.cfDenSeq a k : ℝ) + δ * (GenContFract.cfDenPrev a k : ℝ)) *
        (GenContFract.cfDenSeq a k : ℝ)) := by
    rw [hsub1, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, sub_zero,
      abs_of_nonneg hδ0, abs_of_pos (mul_pos (by positivity) (by positivity))]
    simp
  have habs2 : |GenContFract.cylinderParamEval a k 1 - GenContFract.cylinderParamEval a k (1 - δ)| =
      δ / (((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ)) *
        ((GenContFract.cfDenSeq a k : ℝ) + (1 - δ) * (GenContFract.cfDenPrev a k : ℝ))) := by
    rw [hsub2, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      show (1 : ℝ) - (1 - δ) = δ by ring, abs_of_nonneg hδ0,
      abs_of_pos (mul_pos (by positivity) (by positivity))]
    simp
  have h1_le : |GenContFract.cylinderParamEval a k δ - GenContFract.cylinderParamEval a k 0| ≤
      2 * δ * MeasureTheory.volume.real (GenContFract.openCylinder a k) := by
    rw [habs1, hvol]
    have hBA : (GenContFract.cfDenPrev a k : ℝ) ≤ (GenContFract.cfDenSeq a k : ℝ) :=
      Nat.cast_le.mpr (GenContFract.cfDenPrev_le_cfDenSeq ha)
    have hden : (GenContFract.cfDenSeq a k : ℝ) *
        ((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ)) ≤
        2 * (((GenContFract.cfDenSeq a k : ℝ) + δ * (GenContFract.cfDenPrev a k : ℝ)) *
          (GenContFract.cfDenSeq a k : ℝ)) := by
      have : 0 ≤ δ * (GenContFract.cfDenPrev a k : ℝ) * (GenContFract.cfDenSeq a k : ℝ) := by
        positivity
      nlinarith
    rw [show 2 * δ * (1 / ((GenContFract.cfDenSeq a k : ℝ) *
        ((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ)))) =
        (2 * δ) / ((GenContFract.cfDenSeq a k : ℝ) *
          ((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ))) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2_le : |GenContFract.cylinderParamEval a k 1 - GenContFract.cylinderParamEval a k (1 - δ)| ≤
      δ * MeasureTheory.volume.real (GenContFract.openCylinder a k) := by
    rw [habs2, hvol]
    have hden : (GenContFract.cfDenSeq a k : ℝ) *
        ((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ)) ≤
        ((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ)) *
          ((GenContFract.cfDenSeq a k : ℝ) + (1 - δ) * (GenContFract.cfDenPrev a k : ℝ)) := by
      have : 0 ≤ (1 - δ) * (GenContFract.cfDenPrev a k : ℝ) := mul_nonneg (by linarith) hqp
      nlinarith
    rw [show δ * (1 / ((GenContFract.cfDenSeq a k : ℝ) *
        ((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ)))) =
        δ / ((GenContFract.cfDenSeq a k : ℝ) *
          ((GenContFract.cfDenSeq a k : ℝ) + (GenContFract.cfDenPrev a k : ℝ))) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private lemma sum_volume_openCylinder_box_ge (k B : ℕ) (hB : 1 ≤ B) :
    1 - 2 * (k : ℝ) / ((B : ℝ) + 1) ≤
      ∑ w ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 B),
        MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) := by
  induction k with
  | zero =>
    have h1 : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 B) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_singleton, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h j ↦ Fin.elim0 j⟩
    rw [h1, Finset.sum_singleton]
    simp [MeasureTheory.measureReal_def, GenContFract.openCylinder_zero]
  | succ k ih =>
    let S_k := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 B
    let S_k1 := Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 1 B
    have hbij : ∑ w' ∈ S_k1, MeasureTheory.volume.real
          (GenContFract.openCylinder (padWord (k + 1) w') (k + 1)) =
        ∑ p ∈ S_k ×ˢ Finset.Icc 1 B, MeasureTheory.volume.real
          (GenContFract.openCylinder (padWord (k + 1) (Fin.snoc p.1 p.2)) (k + 1)) := by
      refine (Finset.sum_bij (fun (p : (Fin k → ℕ) × ℕ) _ ↦ Fin.snoc p.1 p.2)
        (fun p hp ↦ by
          rw [Finset.mem_product, Fintype.mem_piFinset] at hp
          rw [Fintype.mem_piFinset]
          intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa using hp.2
          · simpa using hp.1 i)
        (fun p₁ _ p₂ _ heq ↦ by
          have h1 : p₁.1 = p₂.1 := funext fun i ↦ by
            simpa using congrFun heq i.castSucc
          have h2 : p₁.2 = p₂.2 := by
            simpa using congrFun heq (Fin.last k)
          exact Prod.ext h1 h2)
        (fun w' hw' ↦ by
          rw [Fintype.mem_piFinset] at hw'
          refine ⟨(Fin.init w', w' (Fin.last k)), Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mpr fun i ↦ hw' i.castSucc, hw' (Fin.last k)⟩,
            Fin.snoc_init_self w'⟩)
        fun _ _ ↦ rfl).symm
    rw [hbij, Finset.sum_product]
    have hstep : ∀ w ∈ S_k,
        (1 - 2 / ((B : ℝ) + 1)) *
          MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) ≤
        ∑ b ∈ Finset.Icc 1 B, MeasureTheory.volume.real
          (GenContFract.openCylinder (padWord (k + 1) (Fin.snoc w b)) (k + 1)) := by
      intro w hw
      have hw1 : ∀ j, 1 ≤ w j := fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw j)).1
      have ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ padWord k w j := padWord_valid w hw1
      set qk : ℝ := (GenContFract.cfDenSeq (padWord k w) k : ℝ)
      set qk1 : ℝ := (GenContFract.cfDenPrev (padWord k w) k : ℝ)
      have hqk_pos : 0 < qk := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos ha)
      have hqk1_nn : 0 ≤ qk1 := Nat.cast_nonneg _
      have hBA : qk1 ≤ qk := Nat.cast_le.mpr (GenContFract.cfDenPrev_le_cfDenSeq ha)
      have hvol_w : MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) =
          1 / (qk * (qk + qk1)) := by
        rw [MeasureTheory.measureReal_def, GenContFract.volume_openCylinder ha,
          ENNReal.toReal_ofReal (by positivity)]
      have hterm : ∀ b ∈ Finset.Icc 1 B,
          MeasureTheory.volume.real
            (GenContFract.openCylinder (padWord (k + 1) (Fin.snoc w b)) (k + 1)) =
          1 / qk * (1 / ((b : ℝ) * qk + qk1) - 1 / (((b + 1 : ℕ) : ℝ) * qk + qk1)) := by
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have ha' : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ padWord (k + 1) (Fin.snoc w b) j :=
          padWord_valid _ (Fin.lastCases (by simpa using hb1) (fun i ↦ by simpa using hw1 i))
        have hcongr := padWord_snoc_eq w b
        have hqk'_eq : (GenContFract.cfDenSeq (padWord (k + 1) (Fin.snoc w b)) (k + 1) : ℝ) =
            (b : ℝ) * qk + qk1 := by
          rw [GenContFract.cfDenSeq_succ_eq_mul_add_prev, padWord_snoc_last,
            GenContFract.cfDenSeq_congr hcongr,
            GenContFract.cfDenPrev_congr (fun j h1 hj ↦ hcongr j h1 (by omega))]
          push_cast [qk, qk1]; ring
        have hqp'_eq : (GenContFract.cfDenPrev (padWord (k + 1) (Fin.snoc w b)) (k + 1) : ℝ) =
            qk := by
          rw [GenContFract.cfDenPrev_succ, GenContFract.cfDenSeq_congr hcongr]
        rw [MeasureTheory.measureReal_def, GenContFract.volume_openCylinder ha',
          ENNReal.toReal_ofReal (by positivity), hqk'_eq, hqp'_eq]
        have h1 : 0 < (b : ℝ) * qk + qk1 := by positivity
        have h2 : 0 < ((b + 1 : ℕ) : ℝ) * qk + qk1 := by positivity
        push_cast; field_simp [hqk_pos.ne', h1.ne', h2.ne']; ring
      have htele : ∑ b ∈ Finset.Icc 1 B,
          (1 / ((b : ℝ) * qk + qk1) - 1 / (((b + 1 : ℕ) : ℝ) * qk + qk1)) =
          1 / (qk + qk1) - 1 / (((B + 1 : ℕ) : ℝ) * qk + qk1) := by
        have hIcc : Finset.Icc 1 B = (Finset.range B).image (fun m ↦ m + 1) := by
          ext b; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨b - 1, by omega, by omega⟩
          · rintro ⟨m, hm, hmb⟩; rw [← hmb]; exact ⟨by omega, by omega⟩
        rw [hIcc, Finset.sum_image fun _ _ _ _ h ↦ by omega]
        simpa using Finset.sum_range_sub'
          (fun m ↦ 1 / (((m + 1 : ℕ) : ℝ) * qk + qk1)) B
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htele, mul_sub, hvol_w]
      have hmul_eq : (1 / qk) * (1 / (qk + qk1)) = 1 / (qk * (qk + qk1)) := by
        field_simp [hqk_pos.ne', (add_pos_of_pos_of_nonneg hqk_pos hqk1_nn).ne']
      have htail_le : (1 / qk) * (1 / (((B + 1 : ℕ) : ℝ) * qk + qk1)) ≤
          (2 / ((B : ℝ) + 1)) * (1 / (qk * (qk + qk1))) := by
        have hden : ((B : ℝ) + 1) * (qk * (qk + qk1)) ≤
            2 * (qk * (((B + 1 : ℕ) : ℝ) * qk + qk1)) := by
          push_cast
          have : 0 ≤ (B : ℝ) * qk ^ 2 := by positivity
          nlinarith
        push_cast
        rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 1 * 1 * (((B : ℝ) + 1) * (qk * (qk + qk1))) ≤
            2 * 1 * (qk * (((B : ℝ) + 1) * qk + qk1)) := by
          push_cast at hden ⊢; linarith
        exact h1
      linarith
    have hsum_step : (1 - 2 / ((B : ℝ) + 1)) *
          ∑ w ∈ S_k, MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) ≤
        ∑ w ∈ S_k, ∑ b ∈ Finset.Icc 1 B, MeasureTheory.volume.real
          (GenContFract.openCylinder (padWord (k + 1) (Fin.snoc w b)) (k + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
    have hcoeff : 0 ≤ 1 - 2 / ((B : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast (by omega : 2 ≤ B + 1)
    have hprod : 1 - 2 * ((k + 1 : ℕ) : ℝ) / ((B : ℝ) + 1) ≤
        (1 - 2 / ((B : ℝ) + 1)) * (1 - 2 * (k : ℝ) / ((B : ℝ) + 1)) := by
      have hnn : 0 ≤ (2 / ((B : ℝ) + 1)) * (2 * (k : ℝ) / ((B : ℝ) + 1)) := by positivity
      push_cast; linarith [show (1 - 2 / ((B : ℝ) + 1)) * (1 - 2 * (k : ℝ) / ((B : ℝ) + 1)) =
        1 - 2 * ((k : ℝ) + 1) / ((B : ℝ) + 1) +
          (2 / ((B : ℝ) + 1)) * (2 * (k : ℝ) / ((B : ℝ) + 1)) by ring]
    exact hprod.trans ((mul_le_mul_of_nonneg_left ih hcoeff).trans hsum_step)

private lemma piecewiseContinuous_partition_approx {k : ℕ} (H : ℝ → ℂ) {M ε : ℝ}
    (hM : ∀ x, ‖H x‖ ≤ M) (hMpos : 0 < M) (hε : 0 < ε)
    (hcont : ∀ a : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) →
      ContinuousOn H (GenContFract.openCylinder a k)) :
    ∃ (P : Finset ((Fin k → ℕ) × ℕ)) (aEnd bEnd : (Fin k → ℕ) × ℕ → ℝ)
        (val : (Fin k → ℕ) × ℕ → ℂ),
      (∀ p ∈ P, 0 ≤ aEnd p ∧ aEnd p ≤ bEnd p ∧ bEnd p ≤ 1) ∧
      (∀ p ∈ P, Set.Ioo (aEnd p) (bEnd p) ⊆ Set.Ioo 0 1) ∧
      (P : Set ((Fin k → ℕ) × ℕ)).PairwiseDisjoint (fun p ↦ Set.Ioo (aEnd p) (bEnd p)) ∧
      (∀ p ∈ P, ‖val p‖ ≤ M) ∧
      (∀ p ∈ P, ∀ x ∈ Set.Ioo (aEnd p) (bEnd p), ‖H x - val p‖ < ε / 10) ∧
      1 - ε / (5 * M) < ∑ p ∈ P, (bEnd p - aEnd p) ∧
      ∑ p ∈ P, (bEnd p - aEnd p) ≤ 1 ∧
      ‖(∫ x in (0 : ℝ)..1, H x) -
          ∑ p ∈ P, ((bEnd p - aEnd p : ℝ) : ℂ) * val p‖ ≤
        ε / 10 + M * (1 - ∑ p ∈ P, (bEnd p - aEnd p)) := by
  have hintH := intervalIntegrable_of_piecewiseContinuous hM hcont
  obtain ⟨B, hB1, hB_bnd⟩ : ∃ B : ℕ, 1 ≤ B ∧ 2 * (k : ℝ) / ((B : ℝ) + 1) < ε / (10 * M) := by
    obtain ⟨B, hB⟩ := exists_nat_gt (2 * (k : ℝ) * (10 * M) / ε)
    refine ⟨max B 1, le_max_right _ _, ?_⟩
    have hB' : 2 * (k : ℝ) * (10 * M) / ε < ((max B 1 : ℕ) : ℝ) + 1 := by
      have : (B : ℝ) ≤ (max B 1 : ℕ) := by exact_mod_cast le_max_left B 1
      linarith
    have hB'' : 2 * (k : ℝ) * (10 * M) < (((max B 1 : ℕ) : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).mp hB'
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  set δ : ℝ := min (1 / 8 : ℝ) (ε / (40 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_bnd : 3 * δ < ε / (10 * M) := by
    have h1 : δ ≤ ε / (40 * M) := min_le_right _ _
    have h4 : ε / (10 * M) = 4 * (ε / (40 * M)) := by ring
    linarith [show 0 < ε / (40 * M) by positivity]
  let S_B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 B
  have hS_ne : S_B.Nonempty := ⟨fun _ ↦ 1, Fintype.mem_piFinset.mpr fun _ ↦
    Finset.mem_Icc.mpr ⟨le_rfl, hB1⟩⟩
  have huc : ∀ w ∈ S_B, UniformContinuousOn
      (fun t ↦ H (GenContFract.cylinderParamEval (padWord k w) k t)) (Set.Icc δ (1 - δ)) := by
    intro w hw
    have hw1 : ∀ j, 1 ≤ w j := fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw j)).1
    have ha := padWord_valid w hw1
    have hcomp : ContinuousOn (fun t ↦ H (GenContFract.cylinderParamEval (padWord k w) k t))
        (Set.Icc δ (1 - δ)) := by
      refine (hcont (padWord k w) ha).comp
        ((GenContFract.continuousOn_cylinderParamEval ha).mono fun t ht ↦ hδ_pos.le.trans ht.1)
        fun t ht ↦ ?_
      rw [GenContFract.openCylinder_eq_image ha]
      exact ⟨t, ⟨hδ_pos.trans_le ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩, rfl⟩
    exact isCompact_Icc.uniformContinuousOn_of_continuous hcomp
  have hex_eta : ∀ w ∈ S_B, ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Icc δ (1 - δ), ∀ t' ∈ Set.Icc δ (1 - δ),
      |t - t'| < η →
        ‖H (GenContFract.cylinderParamEval (padWord k w) k t) -
          H (GenContFract.cylinderParamEval (padWord k w) k t')‖ < ε / 10 := by
    intro w hw
    obtain ⟨η, hη, huc_w⟩ := Metric.uniformContinuousOn_iff.mp (huc w hw) (ε / 10) (by positivity)
    exact ⟨η, hη, fun t ht t' ht' htt' ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using
        huc_w t ht t' ht' (by simpa [Real.dist_eq] using htt')⟩
  choose ηf hη_pos hη_spec using fun w (hw : w ∈ S_B) ↦ hex_eta w hw
  set η_min : ℝ := S_B.inf' hS_ne (fun w ↦ if hw : w ∈ S_B then ηf w hw else 1)
  have hη_min_pos : 0 < η_min := (Finset.lt_inf'_iff hS_ne).mpr fun w hw ↦ by
    simp only [hw, ↓reduceDIte]; exact hη_pos w hw
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((1 - 2 * δ) / η_min)
  set N1 : ℕ := max N 1
  have hN1_pos : 0 < N1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hstep_lt : (1 - 2 * δ) / (N1 : ℝ) < η_min := by
    have h1 : (N : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast le_max_left N 1
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN1_pos)]
    have := (div_lt_iff₀ hη_min_pos).mp hN_gt
    nlinarith
  let t : ℕ → ℝ := fun m ↦ δ + (m : ℝ) * ((1 - 2 * δ) / (N1 : ℝ))
  have ht_mem : ∀ m ≤ N1, t m ∈ Set.Icc δ (1 - δ) := fun m hm ↦ by
    have h12 : 0 ≤ 1 - 2 * δ := by linarith
    refine ⟨?_, ?_⟩
    · dsimp [t]
      exact le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg h12 (Nat.cast_nonneg _)))
    dsimp [t]
    have hmR : (m : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hm
    have hnn : 0 ≤ (1 - 2 * δ) / (N1 : ℝ) := by
      have : 0 ≤ 1 - 2 * δ := by linarith
      positivity
    calc δ + (m : ℝ) * ((1 - 2 * δ) / (N1 : ℝ))
        ≤ δ + (N1 : ℝ) * ((1 - 2 * δ) / (N1 : ℝ)) := by gcongr
      _ = 1 - δ := by field_simp [(Nat.cast_pos (α := ℝ).mpr hN1_pos).ne']; ring
  let P : Finset ((Fin k → ℕ) × ℕ) := S_B ×ˢ Finset.range N1
  let aEnd : (Fin k → ℕ) × ℕ → ℝ := fun p ↦
    min (GenContFract.cylinderParamEval (padWord k p.1) k (t p.2))
      (GenContFract.cylinderParamEval (padWord k p.1) k (t (p.2 + 1)))
  let bEnd : (Fin k → ℕ) × ℕ → ℝ := fun p ↦
    max (GenContFract.cylinderParamEval (padWord k p.1) k (t p.2))
      (GenContFract.cylinderParamEval (padWord k p.1) k (t (p.2 + 1)))
  let val : (Fin k → ℕ) × ℕ → ℂ := fun p ↦
    H (GenContFract.cylinderParamEval (padWord k p.1) k (t p.2))
  let J : (Fin k → ℕ) × ℕ → Set ℝ := fun p ↦ Set.Ioo (aEnd p) (bEnd p)
  have hJ_eq_img : ∀ p ∈ P, J p =
      (GenContFract.cylinderParamEval (padWord k p.1) k) '' Set.Ioo (t p.2) (t (p.2 + 1)) := by
    intro p hp
    have hw := (Finset.mem_product.mp hp).1
    have hm := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have ha := padWord_valid p.1 fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw j)).1
    have hlt : t p.2 < t (p.2 + 1) := by
      dsimp [t]; push_cast
      have : 0 < (1 - 2 * δ) / (N1 : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN1_pos)
      linarith
    exact (cylinderParamEval_image_Ioo ha (hδ_pos.le.trans (ht_mem p.2 hm.le).1) hlt).symm
  have hJ_sub_cyl : ∀ p ∈ P, J p ⊆ GenContFract.openCylinder (padWord k p.1) k := by
    intro p hp; rw [hJ_eq_img p hp]
    have hw := (Finset.mem_product.mp hp).1
    have hm := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have ha := padWord_valid p.1 fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw j)).1
    rw [GenContFract.openCylinder_eq_image ha]
    rintro x ⟨s, ⟨hs1, hs2⟩, rfl⟩
    exact ⟨s, ⟨(hδ_pos.trans_le (ht_mem p.2 hm.le).1).trans hs1,
      lt_of_lt_of_le hs2 ((ht_mem (p.2 + 1) hm).2.trans (by linarith))⟩, rfl⟩
  have hJ_sub_Ioo : ∀ p ∈ P, J p ⊆ Set.Ioo 0 1 := fun p hp ↦
    (hJ_sub_cyl p hp).trans (GenContFract.openCylinder_subset_Ioo_zero_one
      (padWord_valid p.1 fun j ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1 j)).1))
  have ha_le_b : ∀ p ∈ P, 0 ≤ aEnd p ∧ aEnd p ≤ bEnd p ∧ bEnd p ≤ 1 := by
    intro p hp
    have hw := (Finset.mem_product.mp hp).1
    have hm := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have ha := padWord_valid p.1 fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw j)).1
    have h1 : GenContFract.cylinderParamEval (padWord k p.1) k (t p.2) ∈
        GenContFract.openCylinder (padWord k p.1) k := by
      rw [GenContFract.openCylinder_eq_image ha]
      exact ⟨t p.2, ⟨hδ_pos.trans_le (ht_mem p.2 hm.le).1,
        lt_of_le_of_lt (ht_mem p.2 hm.le).2 (by linarith)⟩, rfl⟩
    have h2 : GenContFract.cylinderParamEval (padWord k p.1) k (t (p.2 + 1)) ∈
        GenContFract.openCylinder (padWord k p.1) k := by
      rw [GenContFract.openCylinder_eq_image ha]
      exact ⟨t (p.2 + 1), ⟨hδ_pos.trans_le (ht_mem (p.2 + 1) hm).1,
        lt_of_le_of_lt (ht_mem (p.2 + 1) hm).2 (by linarith)⟩, rfl⟩
    have h1' := GenContFract.openCylinder_subset_Ioo_zero_one ha h1
    have h2' := GenContFract.openCylinder_subset_Ioo_zero_one ha h2
    exact ⟨le_min h1'.1.le h2'.1.le, min_le_max, max_le h1'.2.le h2'.2.le⟩
  have hdisj : (P : Set ((Fin k → ℕ) × ℕ)).PairwiseDisjoint J := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    by_cases hw_eq : p₁.1 = p₂.1
    · have hm_ne : p₁.2 ≠ p₂.2 := fun hm ↦ hne (Prod.ext hw_eq hm)
      rw [hJ_eq_img p₁ hp₁] at hx₁
      rw [hJ_eq_img p₂ hp₂, ← hw_eq] at hx₂
      rcases hx₁ with ⟨s₁, hs₁, rfl⟩
      rcases hx₂ with ⟨s₂, hs₂, heq⟩
      have hw1 := (Finset.mem_product.mp hp₁).1
      have ha1 := padWord_valid p₁.1 fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw1 j)).1
      have hm1 := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
      have hm2 := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
      have hs1_nn : 0 ≤ s₁ := (hδ_pos.le.trans (ht_mem p₁.2 hm1.le).1).trans hs₁.1.le
      have hs2_nn : 0 ≤ s₂ := (hδ_pos.le.trans (ht_mem p₂.2 hm2.le).1).trans hs₂.1.le
      have hs_eq : s₁ = s₂ := GenContFract.injOn_cylinderParamEval ha1 hs1_nn hs2_nn heq.symm
      rw [← hs_eq] at hs₂
      have hdisj_t : Disjoint (Set.Ioo (t p₁.2) (t (p₁.2 + 1)))
          (Set.Ioo (t p₂.2) (t (p₂.2 + 1))) := by
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · rw [Set.disjoint_left]; intro y hy₁ hy₂
          have hle : ((p₁.2 + 1 : ℕ) : ℝ) ≤ (p₂.2 : ℝ) := by exact_mod_cast hlt
          have hnn : 0 ≤ (1 - 2 * δ) / (N1 : ℝ) :=
            (div_pos (by linarith) (Nat.cast_pos.mpr hN1_pos)).le
          have hmul := mul_le_mul_of_nonneg_right hle hnn
          dsimp [t] at hy₁ hy₂
          linarith [hy₁.2, hy₂.1]
        · rw [Set.disjoint_left]; intro y hy₁ hy₂
          have hle : ((p₂.2 + 1 : ℕ) : ℝ) ≤ (p₁.2 : ℝ) := by exact_mod_cast hgt
          have hnn : 0 ≤ (1 - 2 * δ) / (N1 : ℝ) :=
            (div_pos (by linarith) (Nat.cast_pos.mpr hN1_pos)).le
          have hmul := mul_le_mul_of_nonneg_right hle hnn
          dsimp [t] at hy₁ hy₂
          linarith [hy₁.1, hy₂.2]
      exact (Set.disjoint_left.mp hdisj_t) hs₁ hs₂
    · have h1 := hJ_sub_cyl p₁ hp₁ hx₁
      have h2 := hJ_sub_cyl p₂ hp₂ hx₂
      have hw1 := (Finset.mem_product.mp hp₁).1
      have hw2 := (Finset.mem_product.mp hp₂).1
      have ha1 := padWord_valid p₁.1 fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw1 j)).1
      have ha2 := padWord_valid p₂.1 fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw2 j)).1
      have hd_ne : ∃ j, 1 ≤ j ∧ j ≤ k ∧ padWord k p₁.1 j ≠ padWord k p₂.1 j := by
        by_contra hnot; push Not at hnot
        apply hw_eq; ext j
        have h := hnot (j.1 + 1) (by omega) j.2
        simpa [padWord, show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ k by omega] using h
      obtain ⟨j, hj1, hjk, hjne⟩ := hd_ne
      exact Set.disjoint_left.mp
        (GenContFract.disjoint_openCylinder_of_exists_ne ha1 ha2 ⟨j, hj1, hjk, hjne⟩) h1 h2
  have hosc : ∀ p ∈ P, ∀ x ∈ J p, ‖H x - val p‖ < ε / 10 := by
    intro p hp x hx
    rw [hJ_eq_img p hp] at hx
    rcases hx with ⟨s, ⟨hs1, hs2⟩, rfl⟩
    have hw := (Finset.mem_product.mp hp).1
    have hm := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hs_mem : s ∈ Set.Icc δ (1 - δ) :=
      ⟨(ht_mem p.2 hm.le).1.trans hs1.le, hs2.le.trans (ht_mem (p.2 + 1) hm).2⟩
    have hη_le : η_min ≤ ηf p.1 hw := by
      have h := Finset.inf'_le (f := fun w ↦ if hw : w ∈ S_B then ηf w hw else 1) hw
      simpa [hw] using h
    have hdiff_s : |s - t p.2| < ηf p.1 hw := by
      have ht_diff : t (p.2 + 1) - t p.2 = (1 - 2 * δ) / (N1 : ℝ) := by
        dsimp [t]; push_cast; ring
      rw [abs_of_pos (sub_pos.mpr hs1)]
      exact (sub_lt_sub_right hs2 _).trans (ht_diff ▸ hstep_lt.trans_le hη_le)
    exact hη_spec p.1 hw s hs_mem (t p.2) (ht_mem p.2 hm.le) hdiff_s
  have hlen_sum : 1 - (2 * (k : ℝ) / ((B : ℝ) + 1) + 3 * δ) ≤
      ∑ p ∈ P, (bEnd p - aEnd p) := by
    have hprod_sum : ∑ p ∈ P, (bEnd p - aEnd p) =
        ∑ w ∈ S_B, ∑ m ∈ Finset.range N1, (bEnd (w, m) - aEnd (w, m)) := by
      rw [Finset.sum_product]
    have hper_w : ∀ w ∈ S_B,
        MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) -
          3 * δ * MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) ≤
        ∑ m ∈ Finset.range N1, (bEnd (w, m) - aEnd (w, m)) := by
      intro w hw
      have hw1 : ∀ j, 1 ≤ w j := fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw j)).1
      have ha := padWord_valid w hw1
      have hvol_eq : MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) =
          |GenContFract.cylinderParamEval (padWord k w) k 1 -
            GenContFract.cylinderParamEval (padWord k w) k 0| := by
        have hq : (0 : ℝ) < (GenContFract.cfDenSeq (padWord k w) k : ℝ) :=
          Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos ha)
        have hqp : (0 : ℝ) ≤ (GenContFract.cfDenPrev (padWord k w) k : ℝ) := Nat.cast_nonneg _
        rw [MeasureTheory.measureReal_def, GenContFract.volume_openCylinder ha,
          ENNReal.toReal_ofReal (by positivity),
          ← abs_neg (GenContFract.cylinderParamEval (padWord k w) k 1 -
            GenContFract.cylinderParamEval (padWord k w) k 0),
          neg_sub, GenContFract.cylinderParamEval_sub ha zero_le_one le_rfl, abs_div,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          show (0 : ℝ) - 1 = -1 by norm_num, abs_neg, abs_one,
          abs_mul, zero_mul, one_mul, add_zero,
          abs_of_pos hq, abs_of_pos (add_pos_of_pos_of_nonneg hq hqp)]
      have htele_w : ∑ m ∈ Finset.range N1, (bEnd (w, m) - aEnd (w, m)) =
          |GenContFract.cylinderParamEval (padWord k w) k (1 - δ) -
            GenContFract.cylinderParamEval (padWord k w) k δ| := by
        rcases Nat.even_or_odd k with he | ho
        · have hmono := GenContFract.strictMonoOn_cylinderParamEval_of_even ha he
          have hterm : ∀ m ∈ Finset.range N1,
              bEnd (w, m) - aEnd (w, m) =
                GenContFract.cylinderParamEval (padWord k w) k (t (m + 1)) -
                  GenContFract.cylinderParamEval (padWord k w) k (t m) := fun m hm ↦ by
            have hm' := Finset.mem_range.mp hm
            have hlt : GenContFract.cylinderParamEval (padWord k w) k (t m) <
                GenContFract.cylinderParamEval (padWord k w) k (t (m + 1)) :=
              hmono (hδ_pos.le.trans (ht_mem m hm'.le).1) (hδ_pos.le.trans (ht_mem (m + 1) hm').1)
                (by dsimp [t]; push_cast
                    have : 0 < (1 - 2 * δ) / (N1 : ℝ) :=
                      div_pos (by linarith) (Nat.cast_pos.mpr hN1_pos)
                    linarith)
            dsimp [aEnd, bEnd]; rw [max_eq_right hlt.le, min_eq_left hlt.le]
          rw [Finset.sum_congr rfl hterm,
            Finset.sum_range_sub (fun m ↦ GenContFract.cylinderParamEval (padWord k w) k (t m)) N1]
          have ht0 : t 0 = δ := by simp [t]
          have htN : t N1 = 1 - δ := by
            dsimp [t]; field_simp [(Nat.cast_pos (α := ℝ).mpr hN1_pos).ne']; ring
          rw [ht0, htN, abs_of_nonneg (sub_nonneg.mpr (hmono.monotoneOn hδ_pos.le
            (by linarith : 0 ≤ 1 - δ) (by linarith)))]
        · have hanti := GenContFract.strictAntiOn_cylinderParamEval_of_odd ha ho
          have hterm : ∀ m ∈ Finset.range N1,
              bEnd (w, m) - aEnd (w, m) =
                GenContFract.cylinderParamEval (padWord k w) k (t m) -
                  GenContFract.cylinderParamEval (padWord k w) k (t (m + 1)) := fun m hm ↦ by
            have hm' := Finset.mem_range.mp hm
            have hlt : GenContFract.cylinderParamEval (padWord k w) k (t (m + 1)) <
                GenContFract.cylinderParamEval (padWord k w) k (t m) :=
              hanti (hδ_pos.le.trans (ht_mem m hm'.le).1) (hδ_pos.le.trans (ht_mem (m + 1) hm').1)
                (by dsimp [t]; push_cast
                    have : 0 < (1 - 2 * δ) / (N1 : ℝ) :=
                      div_pos (by linarith) (Nat.cast_pos.mpr hN1_pos)
                    linarith)
            dsimp [aEnd, bEnd]; rw [max_eq_left hlt.le, min_eq_right hlt.le]
          rw [Finset.sum_congr rfl hterm,
            Finset.sum_range_sub' (fun m ↦ GenContFract.cylinderParamEval (padWord k w) k (t m)) N1]
          have ht0 : t 0 = δ := by simp [t]
          have htN : t N1 = 1 - δ := by
            dsimp [t]; field_simp [(Nat.cast_pos (α := ℝ).mpr hN1_pos).ne']; ring
          rw [ht0, htN, abs_of_nonpos (sub_nonpos.mpr (hanti.antitoneOn hδ_pos.le
            (by linarith : 0 ≤ 1 - δ) (by linarith))), neg_sub]
      have hcol := cylinderParamEval_abs_sub_one_le ha hδ_pos.le (by linarith)
      have htri1 := abs_sub_le (GenContFract.cylinderParamEval (padWord k w) k 1)
        (GenContFract.cylinderParamEval (padWord k w) k (1 - δ))
        (GenContFract.cylinderParamEval (padWord k w) k 0)
      have htri2 := abs_sub_le (GenContFract.cylinderParamEval (padWord k w) k (1 - δ))
        (GenContFract.cylinderParamEval (padWord k w) k δ)
        (GenContFract.cylinderParamEval (padWord k w) k 0)
      rw [hvol_eq] at hcol
      rw [htele_w, hvol_eq]; linarith
    have hbox := sum_volume_openCylinder_box_ge k B hB1
    have hvol_sum_le : ∑ w ∈ S_B,
        MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) ≤ 1 := by
      refine sum_volume_real_openCylinder_le_one S_B
        (fun w hw ↦ padWord_valid w fun j ↦
          (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw j)).1)
        (fun w₁ hw₁ w₂ hw₂ hne ↦ by
          have ha1 := padWord_valid w₁ fun j ↦
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw₁ j)).1
          have ha2 := padWord_valid w₂ fun j ↦
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw₂ j)).1
          have hd_ne : ∃ j, 1 ≤ j ∧ j ≤ k ∧ padWord k w₁ j ≠ padWord k w₂ j := by
            by_contra hnot; push Not at hnot
            apply hne; ext j
            simpa [padWord, show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ k by omega] using
              hnot (j.1 + 1) (by omega) j.2
          obtain ⟨j, hj1, hjk, hjne⟩ := hd_ne
          exact GenContFract.disjoint_openCylinder_of_exists_ne ha1 ha2 ⟨j, hj1, hjk, hjne⟩)
    rw [hprod_sum]
    calc 1 - (2 * (k : ℝ) / ((B : ℝ) + 1) + 3 * δ)
        = (1 - 2 * (k : ℝ) / ((B : ℝ) + 1)) - 3 * δ * 1 := by ring
      _ ≤ (∑ w ∈ S_B, MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k)) -
            3 * δ * (∑ w ∈ S_B,
              MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k)) := by
          gcongr
      _ = ∑ w ∈ S_B, (MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k) -
            3 * δ * MeasureTheory.volume.real (GenContFract.openCylinder (padWord k w) k)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ w ∈ S_B, ∑ m ∈ Finset.range N1, (bEnd (w, m) - aEnd (w, m)) :=
          Finset.sum_le_sum hper_w
  have hlen_sum_le_one : ∑ p ∈ P, (bEnd p - aEnd p) ≤ 1 := by
    have hvol_J : ∀ p ∈ P, MeasureTheory.volume.real (J p) = bEnd p - aEnd p := fun p hp ↦ by
      rw [MeasureTheory.measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ha_le_b p hp).2.1)]
    rw [← Finset.sum_congr rfl fun p hp ↦ hvol_J p hp]
    have hsum_enn : ∑ p ∈ P, MeasureTheory.volume (J p) =
        MeasureTheory.volume (⋃ p ∈ P, J p) :=
      (MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo).symm
    have hfin : ∀ p ∈ P, MeasureTheory.volume (J p) ≠ ⊤ := fun p _ ↦ by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    calc ∑ p ∈ P, MeasureTheory.volume.real (J p)
        = (∑ p ∈ P, MeasureTheory.volume (J p)).toReal := by
          simp only [MeasureTheory.measureReal_def]; exact (ENNReal.toReal_sum hfin).symm
      _ = (MeasureTheory.volume (⋃ p ∈ P, J p)).toReal := by rw [hsum_enn]
      _ ≤ (MeasureTheory.volume (Set.Ioo (0 : ℝ) 1)).toReal :=
          ENNReal.toReal_mono (by simp) (MeasureTheory.measure_mono (Set.iUnion₂_subset hJ_sub_Ioo))
      _ = 1 := by simp
  have hint_err : ‖(∫ x in (0 : ℝ)..1, H x) -
        ∑ p ∈ P, ((bEnd p - aEnd p : ℝ) : ℂ) * val p‖ ≤
      ε / 10 + M * (1 - ∑ p ∈ P, (bEnd p - aEnd p)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hintOn : MeasureTheory.IntegrableOn H (Set.Ioc 0 1) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hintH
    let UJ : Set ℝ := ⋃ p ∈ P, J p
    have hUJ_sub : UJ ⊆ Set.Ioc 0 1 := Set.iUnion₂_subset fun p hp ↦
      (hJ_sub_Ioo p hp).trans Set.Ioo_subset_Ioc_self
    have hUJ_meas : MeasurableSet UJ :=
      Finset.measurableSet_biUnion P fun _ _ ↦ measurableSet_Ioo
    have hsplit_int : ∫ x in Set.Ioc (0 : ℝ) 1, H x =
        (∫ x in UJ, H x) + (∫ x in Set.Ioc (0 : ℝ) 1 \ UJ, H x) := by
      have huni : UJ ∪ (Set.Ioc 0 1 \ UJ) = Set.Ioc 0 1 := Set.union_sdiff_cancel hUJ_sub
      have heq := MeasureTheory.setIntegral_union (Disjoint.symm disjoint_sdiff_self_left)
        (measurableSet_Ioc.diff hUJ_meas) (hintOn.mono_set hUJ_sub)
        (hintOn.mono_set Set.sdiff_subset)
      rw [huni] at heq; exact heq
    have hUJ_int : ∫ x in UJ, H x = ∑ p ∈ P, ∫ x in J p, H x :=
      MeasureTheory.integral_biUnion_finset P (fun _ _ ↦ measurableSet_Ioo) hdisj
        fun p hp ↦ hintOn.mono_set ((hJ_sub_Ioo p hp).trans Set.Ioo_subset_Ioc_self)
    have hJ_const : ∀ p ∈ P, ((bEnd p - aEnd p : ℝ) : ℂ) * val p =
        ∫ _x in J p, val p := fun p hp ↦ by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ha_le_b p hp).2.1), Complex.real_smul]
    have hdiff_in : ‖(∫ x in UJ, H x) -
          ∑ p ∈ P, ((bEnd p - aEnd p : ℝ) : ℂ) * val p‖ ≤ ε / 10 := by
      rw [hUJ_int, Finset.sum_congr rfl hJ_const, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ p ∈ P, ‖(∫ x in J p, H x) - ∫ _x in J p, val p‖ ≤
          (ε / 10) * (bEnd p - aEnd p) := fun p hp ↦ by
        have hint_p : MeasureTheory.IntegrableOn H (J p) MeasureTheory.volume :=
          hintOn.mono_set ((hJ_sub_Ioo p hp).trans Set.Ioo_subset_Ioc_self)
        have hint_c : MeasureTheory.IntegrableOn (fun _ ↦ val p) (J p) MeasureTheory.volume :=
          MeasureTheory.integrableOn_const (hs := by rw [Real.volume_Ioo]; simp)
        rw [← MeasureTheory.integral_sub hint_p hint_c]
        have hbn := MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (hs := by rw [Real.volume_Ioo]; simp) (fun x hx ↦ (hosc p hp x hx).le)
        rw [MeasureTheory.measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (ha_le_b p hp).2.1)] at hbn
        exact hbn
      calc ∑ p ∈ P, ‖(∫ x in J p, H x) - ∫ _x in J p, val p‖
          ≤ ∑ p ∈ P, (ε / 10) * (bEnd p - aEnd p) := Finset.sum_le_sum hterm
        _ = (ε / 10) * ∑ p ∈ P, (bEnd p - aEnd p) := by rw [← Finset.mul_sum]
        _ ≤ (ε / 10) * 1 := mul_le_mul_of_nonneg_left hlen_sum_le_one (by positivity)
        _ = ε / 10 := mul_one _
    have hdiff_out : ‖∫ x in Set.Ioc (0 : ℝ) 1 \ UJ, H x‖ ≤
        M * (1 - ∑ p ∈ P, (bEnd p - aEnd p)) := by
      have hvol_out : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) 1 \ UJ) =
          1 - ∑ p ∈ P, (bEnd p - aEnd p) := by
        have hUJ_ne_top : MeasureTheory.volume UJ ≠ ⊤ :=
          ((MeasureTheory.measure_mono hUJ_sub).trans_lt (by simp [Real.volume_Ioc])).ne
        have h1 : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 \ UJ) =
            MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) - MeasureTheory.volume UJ :=
          MeasureTheory.measure_sdiff hUJ_sub hUJ_meas.nullMeasurableSet hUJ_ne_top
        have hUJ_vol : MeasureTheory.volume UJ = ∑ p ∈ P, MeasureTheory.volume (J p) :=
          MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo
        have hfin : ∀ p ∈ P, MeasureTheory.volume (J p) ≠ ⊤ := fun p _ ↦ by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        rw [MeasureTheory.measureReal_def, h1, ENNReal.toReal_sub_of_le
          (MeasureTheory.measure_mono hUJ_sub) (by simp), hUJ_vol, ENNReal.toReal_sum hfin,
          Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
        refine congrArg (1 - ·) (Finset.sum_congr rfl fun p hp ↦ ?_)
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (ha_le_b p hp).2.1)]
      have hbn := MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := M)
        (f := H) (s := Set.Ioc (0 : ℝ) 1 \ UJ)
        ((MeasureTheory.measure_mono Set.sdiff_subset).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
        (fun x _ ↦ hM x)
      rwa [hvol_out] at hbn
    rw [hsplit_int, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add hdiff_in hdiff_out)
  refine ⟨P, aEnd, bEnd, val, ha_le_b, hJ_sub_Ioo, hdisj, fun p _ ↦ hM _, hosc, ?_,
    hlen_sum_le_one, hint_err⟩
  have hsum5 : ε / (5 * M) = ε / (10 * M) + ε / (10 * M) := by ring
  linarith [hB_bnd, hδ_bnd, hsum5]

/-- **Master Farey–Gauss equidistribution theorem**: for any `k : ℕ`, any `M : ℝ`, and any
function `H : ℝ → ℂ` bounded by `‖H x‖ ≤ M` that is continuous on every level-`k` open
continued-fraction cylinder,
`((∑ r ∈ fareyFinset Q, H (r : ℝ)) / #(fareyFinset Q)) → ∫ x in 0..1, H x` as `Q → ∞`. -/
theorem tendsto_sum_fareyFinset_div_integral_of_piecewiseContinuous {k : ℕ}
    (H : ℝ → ℂ) {M : ℝ} (hM : ∀ x, ‖H x‖ ≤ M)
    (hcont : ∀ a : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) →
      ContinuousOn H (GenContFract.openCylinder a k)) :
    Filter.Tendsto
      (fun Q : ℕ ↦ (∑ r ∈ fareyFinset Q, H (r : ℝ)) / ((fareyFinset Q).card : ℂ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, H x)) := by
  classical
  rcases le_or_gt M 0 with hM0 | hMpos
  · have hH0 : ∀ x, H x = 0 := fun x ↦ norm_le_zero_iff.mp ((hM x).trans hM0)
    simp only [hH0, Finset.sum_const_zero, zero_div, intervalIntegral.integral_zero]
    exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, aEnd, bEnd, val, ha_le_b, _, hdisj, hval_M, hosc, hlen_lb, _, hint_err⟩ :=
    piecewiseContinuous_partition_approx H hM hMpos hε hcont
  let Rsum : ℂ := ∑ p ∈ P, ((bEnd p - aEnd p : ℝ) : ℂ) * val p
  have hQ_lim : ∀ p ∈ P, ∃ Qp : ℕ, ∀ Q ≥ Qp,
      |(#((fareyFinset Q).filter fun r : ℚ ↦ aEnd p < (r : ℝ) ∧ (r : ℝ) < bEnd p) : ℝ) /
          (#(fareyFinset Q) : ℝ) - (bEnd p - aEnd p)| <
        ε / (10 * M * ((P.card : ℝ) + 1)) := fun p hp ↦
    Metric.tendsto_atTop.mp
      (tendsto_card_fareyFinset_filter_Ioo_div (ha_le_b p hp).1 (ha_le_b p hp).2.1
        (ha_le_b p hp).2.2)
      (ε / (10 * M * ((P.card : ℝ) + 1))) (by positivity)
  choose Qp hQp using fun p (hp : p ∈ P) ↦ hQ_lim p hp
  set Q₀ : ℕ := max 1 (P.sup fun p ↦ if hp : p ∈ P then Qp p hp else 0)
  refine ⟨Q₀, fun Q hQ ↦ ?_⟩
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hF_pos : (0 : ℝ) < ((fareyFinset Q).card : ℝ) :=
    lt_of_lt_of_le (by positivity) (quarter_sq_le_card_fareyFinset hQ1)
  have hp_close : ∀ p ∈ P,
      |(#((fareyFinset Q).filter fun r : ℚ ↦ aEnd p < (r : ℝ) ∧ (r : ℝ) < bEnd p) : ℝ) /
          (#(fareyFinset Q) : ℝ) - (bEnd p - aEnd p)| <
        ε / (10 * M * ((P.card : ℝ) + 1)) := fun p hp ↦ by
    have hsup : Qp p hp ≤ P.sup (fun q ↦ if hq : q ∈ P then Qp q hq else 0) := by
      simpa [hp] using Finset.le_sup (f := fun q ↦ if hq : q ∈ P then Qp q hq else 0) hp
    exact hQp p hp Q ((hsup.trans (le_max_right _ _)).trans hQ)
  let Fp : (Fin k → ℕ) × ℕ → Finset ℚ := fun p ↦
    (fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) ∈ Set.Ioo (aEnd p) (bEnd p)
  have hFp_disj : (P : Set ((Fin k → ℕ) × ℕ)).PairwiseDisjoint Fp := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    exact Set.disjoint_left.mp (hdisj hp₁ hp₂ hne)
      (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
  let U_F : Finset ℚ := P.biUnion Fp
  have hU_sub : U_F ⊆ fareyFinset Q :=
    Finset.biUnion_subset.mpr fun p _ ↦ Finset.filter_subset _ _
  have hsum_split : (∑ r ∈ fareyFinset Q, H (r : ℝ)) / ((fareyFinset Q).card : ℂ) =
      (∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) +
      (∑ r ∈ fareyFinset Q \ U_F, H (r : ℝ)) / ((fareyFinset Q).card : ℂ) := by
    rw [← Finset.sum_sdiff hU_sub, add_div, add_comm]
    congr 1
    rw [Finset.sum_biUnion hFp_disj, Finset.sum_div]
  have hFp_err : ∀ p ∈ P,
      ‖(∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ) -
        ((Fp p).card : ℂ) / ((fareyFinset Q).card : ℂ) * val p‖ ≤
        (ε / 10) * (((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ)) := by
    intro p hp
    have hmul : ((Fp p).card : ℂ) / ((fareyFinset Q).card : ℂ) * val p =
        (∑ _r ∈ Fp p, val p) / ((fareyFinset Q).card : ℂ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
    rw [hmul, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    calc ‖∑ r ∈ Fp p, (H (r : ℝ) - val p)‖ / ((fareyFinset Q).card : ℝ)
        ≤ (∑ r ∈ Fp p, ‖H (r : ℝ) - val p‖) / ((fareyFinset Q).card : ℝ) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
      _ ≤ (∑ _r ∈ Fp p, (ε / 10 : ℝ)) / ((fareyFinset Q).card : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r hr ↦ ?_) (Nat.cast_nonneg _)
          exact (hosc p hp (r : ℝ) (Finset.mem_filter.mp hr).2).le
      _ = (ε / 10) * (((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc, mul_comm]
  have hsum_F_le : (∑ p ∈ P, ((Fp p).card : ℝ)) ≤ ((fareyFinset Q).card : ℝ) := by
    have : (∑ p ∈ P, (Fp p).card) = U_F.card := (Finset.card_biUnion hFp_disj).symm
    exact_mod_cast this ▸ Finset.card_le_card hU_sub
  have hP_F_close : ‖(∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) - Rsum‖ ≤
      ε / 10 + ε / 10 := by
    let R_F : ℂ := ∑ p ∈ P, ((Fp p).card : ℂ) / ((fareyFinset Q).card : ℂ) * val p
    have h1 : ‖(∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) - R_F‖ ≤
        ε / 10 := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ P, ‖(∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ) -
              ((Fp p).card : ℂ) / ((fareyFinset Q).card : ℂ) * val p‖
          ≤ ∑ p ∈ P, (ε / 10) * (((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ)) :=
            Finset.sum_le_sum hFp_err
        _ = (ε / 10) * ((∑ p ∈ P, ((Fp p).card : ℝ)) / ((fareyFinset Q).card : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
        _ ≤ (ε / 10) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hF_pos).mpr hsum_F_le) (by positivity)
        _ = ε / 10 := mul_one _
    have h2 : ‖R_F - Rsum‖ ≤ ε / 10 := by
      dsimp only [R_F, Rsum]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have ht2 : ∀ p ∈ P,
          ‖((Fp p).card : ℂ) / ((fareyFinset Q).card : ℂ) * val p -
            ((bEnd p - aEnd p : ℝ) : ℂ) * val p‖ ≤ ε / (10 * ((P.card : ℝ) + 1)) := by
        intro p hp
        rw [← sub_mul, norm_mul,
          show ((Fp p).card : ℂ) / ((fareyFinset Q).card : ℂ) - ((bEnd p - aEnd p : ℝ) : ℂ) =
            ((((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ) - (bEnd p - aEnd p) : ℝ) : ℂ) by
              push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
        have hF_abs : |((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ) - (bEnd p - aEnd p)| <
            ε / (10 * M * ((P.card : ℝ) + 1)) := by
          simpa [Fp, Set.mem_Ioo] using hp_close p hp
        calc |((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ) - (bEnd p - aEnd p)| * ‖val p‖
            ≤ (ε / (10 * M * ((P.card : ℝ) + 1))) * M :=
              mul_le_mul hF_abs.le (hval_M p hp) (norm_nonneg _) (by positivity)
          _ = ε / (10 * ((P.card : ℝ) + 1)) := by field_simp [hMpos.ne']
      calc ∑ p ∈ P, ‖_‖ ≤ ∑ _p ∈ P, (ε / (10 * ((P.card : ℝ) + 1))) := Finset.sum_le_sum ht2
        _ = (P.card : ℝ) * (ε / (10 * ((P.card : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (ε / 10) * ((P.card : ℝ) / ((P.card : ℝ) + 1)) := by
            field_simp
        _ ≤ (ε / 10) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = ε / 10 := mul_one _
    have htri := norm_add_le
      ((∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) - R_F) (R_F - Rsum)
    have heq : ((∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) - R_F) +
        (R_F - Rsum) =
        (∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) - Rsum := by ring
    rw [heq] at htri; linarith
  have hcomp_F_le : ‖(∑ r ∈ fareyFinset Q \ U_F, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)‖ ≤
      M * (1 - ∑ p ∈ P, (bEnd p - aEnd p)) + ε / 10 := by
    have hcard_sdiff : ((fareyFinset Q \ U_F).card : ℝ) / ((fareyFinset Q).card : ℝ) =
        1 - ∑ p ∈ P, ((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ) := by
      have hcR : ((fareyFinset Q \ U_F).card : ℝ) + (U_F.card : ℝ) =
          ((fareyFinset Q).card : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hU_sub
      have hU_eq : (U_F.card : ℝ) = ∑ p ∈ P, ((Fp p).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion hFp_disj
      rw [← Finset.sum_div, ← hU_eq, eq_sub_iff_add_eq, ← add_div, hcR, div_self hF_pos.ne']
    have hsum_close : ∑ p ∈ P, (bEnd p - aEnd p) -
        ∑ p ∈ P, ((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ) ≤ ε / (10 * M) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ p ∈ P, ((bEnd p - aEnd p) - ((Fp p).card : ℝ) / ((fareyFinset Q).card : ℝ))
          ≤ ∑ _p ∈ P, (ε / (10 * M * ((P.card : ℝ) + 1))) :=
            Finset.sum_le_sum fun p hp ↦ (le_abs_self _).trans (by
              rw [abs_sub_comm]; simpa [Fp, Set.mem_Ioo] using (hp_close p hp).le)
        _ = (P.card : ℝ) * (ε / (10 * M * ((P.card : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (ε / (10 * M)) * ((P.card : ℝ) / ((P.card : ℝ) + 1)) := by
            field_simp
        _ ≤ (ε / (10 * M)) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = ε / (10 * M) := mul_one _
    have hMeps : M * (ε / (10 * M)) = ε / 10 := by field_simp [hMpos.ne']
    rw [norm_div, Complex.norm_natCast]
    calc ‖∑ r ∈ fareyFinset Q \ U_F, H (r : ℝ)‖ / ((fareyFinset Q).card : ℝ)
        ≤ (∑ _r ∈ fareyFinset Q \ U_F, M) / ((fareyFinset Q).card : ℝ) :=
          div_le_div_of_nonneg_right
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ hM (r : ℝ)))
            (Nat.cast_nonneg _)
      _ = M * (((fareyFinset Q \ U_F).card : ℝ) / ((fareyFinset Q).card : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc, mul_comm]
      _ ≤ M * (1 - ∑ p ∈ P, (bEnd p - aEnd p) + ε / (10 * M)) := by
          rw [hcard_sdiff]
          exact mul_le_mul_of_nonneg_left (by linarith) hMpos.le
      _ = M * (1 - ∑ p ∈ P, (bEnd p - aEnd p)) + ε / 10 := by rw [mul_add, hMeps]
  have hcomp_small : M * (1 - ∑ p ∈ P, (bEnd p - aEnd p)) < ε / 5 := by
    calc M * (1 - ∑ p ∈ P, (bEnd p - aEnd p))
        < M * (ε / (5 * M)) := mul_lt_mul_of_pos_left (by linarith) hMpos
      _ = ε / 5 := by field_simp [hMpos.ne']
  rw [Complex.dist_eq, hsum_split]
  have hrewrite : ((∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) +
        (∑ r ∈ fareyFinset Q \ U_F, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) -
      ∫ x in (0 : ℝ)..1, H x =
      (((∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) - Rsum) +
        (∑ r ∈ fareyFinset Q \ U_F, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) -
      ((∫ x in (0 : ℝ)..1, H x) - Rsum) := by ring
  rw [hrewrite]
  calc ‖(((∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) - Rsum) +
          (∑ r ∈ fareyFinset Q \ U_F, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) -
        ((∫ x in (0 : ℝ)..1, H x) - Rsum)‖
      ≤ ‖(∑ p ∈ P, (∑ r ∈ Fp p, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)) - Rsum‖ +
          ‖(∑ r ∈ fareyFinset Q \ U_F, H (r : ℝ)) / ((fareyFinset Q).card : ℂ)‖ +
          ‖(∫ x in (0 : ℝ)..1, H x) - Rsum‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (ε / 10 + ε / 10) + (M * (1 - ∑ p ∈ P, (bEnd p - aEnd p)) + ε / 10) +
          (ε / 10 + M * (1 - ∑ p ∈ P, (bEnd p - aEnd p))) :=
        add_le_add (add_le_add hP_F_close hcomp_F_le) hint_err
    _ < (ε / 10 + ε / 10) + (ε / 5 + ε / 10) + (ε / 10 + ε / 5) := by linarith
    _ = ε * (4 / 5) := by ring
    _ < ε := by linarith

/-- **Farey–Weyl equidistribution for continuous functions on `[0, 1]`**:
`((∑ r ∈ fareyFinset Q, f (r : ℝ)) / #(fareyFinset Q)) → ∫ x in 0..1, f x`. -/
theorem tendsto_sum_fareyFinset_div_integral_of_continuousOn (f : ℝ → ℂ)
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    Filter.Tendsto
      (fun Q : ℕ ↦ (∑ r ∈ fareyFinset Q, f (r : ℝ)) / ((fareyFinset Q).card : ℂ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) (hf.norm)
  let M : ℝ := ‖f x₀‖
  let H : ℝ → ℂ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then f x else 0
  have hM : ∀ x, ‖H x‖ ≤ M := fun x ↦ by
    dsimp [H]
    split_ifs with hx
    · exact hx₀ hx
    · rw [norm_zero]; exact norm_nonneg (f x₀)
  have ht := tendsto_sum_fareyFinset_div_integral_of_piecewiseContinuous (k := 0) H hM
    fun a _ ↦ by
      rw [GenContFract.openCylinder_zero]
      exact (hf.mono Set.Ioo_subset_Icc_self).congr fun x hx ↦ by
        simp [H, hx.1.le, hx.2.le]
  have hsum_eq : ∀ Q : ℕ, ∑ r ∈ fareyFinset Q, H (r : ℝ) = ∑ r ∈ fareyFinset Q, f (r : ℝ) :=
    fun Q ↦ Finset.sum_congr rfl fun r hr ↦ by
      have hrI := (mem_fareyFinset.mp hr).1
      have h0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrI.1
      have h1 : (r : ℝ) ≤ 1 := by exact_mod_cast hrI.2
      simp [H, h0, h1]
  have hint_eq : ∫ x in (0 : ℝ)..1, H x = ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    simp [H, (Set.Ioc_subset_Icc_self hx).1, (Set.Ioc_subset_Icc_self hx).2]
  simpa only [hsum_eq, hint_eq] using ht

/-- **Farey–Weyl equidistribution for bounded functions continuous on `(0, 1]`**:
`((∑ r ∈ fareyFinset Q, f (r : ℝ)) / #(fareyFinset Q)) → ∫ x in 0..1, f x`. -/
theorem tendsto_sum_fareyFinset_div_integral_of_continuousOn_Ioc (f : ℝ → ℂ) {M : ℝ}
    (hM : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖f x‖ ≤ M) (hf : ContinuousOn f (Set.Ioc 0 1)) :
    Filter.Tendsto
      (fun Q : ℕ ↦ (∑ r ∈ fareyFinset Q, f (r : ℝ)) / ((fareyFinset Q).card : ℂ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  let H : ℝ → ℂ := fun x ↦ if x ∈ Set.Ioc (0 : ℝ) 1 then f x else 0
  have hM' : ∀ x, ‖H x‖ ≤ max M 0 := fun x ↦ by
    dsimp [H]; split_ifs with hx
    · exact (hM x hx).trans (le_max_left _ _)
    · simp
  have ht := tendsto_sum_fareyFinset_div_integral_of_piecewiseContinuous (k := 0) H hM'
    fun a _ ↦ by
      rw [GenContFract.openCylinder_zero]
      exact (hf.mono Set.Ioo_subset_Ioc_self).congr fun x hx ↦ by
        simp [H, hx.1, hx.2.le]
  have hint_eq : ∫ x in (0 : ℝ)..1, H x = ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      simp [H, hx.1, hx.2]
  rw [hint_eq] at ht
  have hdiff : Filter.Tendsto (fun Q : ℕ ↦
      (∑ r ∈ fareyFinset Q, f (r : ℝ)) / ((fareyFinset Q).card : ℂ) -
        (∑ r ∈ fareyFinset Q, H (r : ℝ)) / ((fareyFinset Q).card : ℂ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_inv_sq_atTop (4 * ‖f 0‖))
    filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    have hF := quarter_sq_le_card_fareyFinset hQ
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hsum_norm : ‖∑ r ∈ fareyFinset Q, (f (r : ℝ) - H (r : ℝ))‖ ≤ ‖f 0‖ := by
      have hterm : ∀ r ∈ fareyFinset Q, f (r : ℝ) - H (r : ℝ) =
          if r = 0 then f 0 else 0 := fun r hr ↦ by
        have hrI := (mem_fareyFinset.mp hr).1
        rcases eq_or_lt_of_le hrI.1 with rfl | hrpos
        · simp [H]
        · have hx : (r : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
            ⟨by exact_mod_cast hrpos, by exact_mod_cast hrI.2⟩
          change f (r : ℝ) - (if (r : ℝ) ∈ Set.Ioc (0 : ℝ) 1 then f (r : ℝ) else 0) =
            if r = 0 then f 0 else 0
          simp only [hx, ↓reduceIte, sub_self, hrpos.ne', ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> simp
    calc ‖∑ r ∈ fareyFinset Q, (f (r : ℝ) - H (r : ℝ))‖ / ((fareyFinset Q).card : ℝ)
        ≤ ‖f 0‖ / ((Q : ℝ) ^ 2 / 4) := div_le_div₀ (norm_nonneg _) hsum_norm (by positivity) hF
      _ = 4 * ‖f 0‖ / (Q : ℝ) ^ 2 := by ring
  simpa using ht.add hdiff

private lemma continuousOn_gaussMap_iterate_openCylinder {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) :
    ∀ m ≤ k, ContinuousOn (GenContFract.gaussMap^[m]) (GenContFract.openCylinder a k) ∧
      ∀ x ∈ GenContFract.openCylinder a k, 0 < GenContFract.gaussMap^[m] x ∧
        GenContFract.gaussMap^[m] x < 1 := by
  intro m hm
  induction m with
  | zero =>
    exact ⟨continuousOn_id, fun x hx ↦
      GenContFract.openCylinder_subset_Ioo_zero_one ha hx⟩
  | succ m ih =>
    obtain ⟨hcm, hbm⟩ := ih (by omega)
    have hdig_eq : ∀ x ∈ GenContFract.openCylinder a k,
        GenContFract.gaussMap (GenContFract.gaussMap^[m] x) =
          (GenContFract.gaussMap^[m] x)⁻¹ - (a (m + 1) : ℝ) := fun x hx ↦ by
      have hdigit : GenContFract.cfDigit x (m + 1) = a (m + 1) :=
        (GenContFract.cfDigit_eq_of_mem_openCylinder ha hx).2 (m + 1) (by omega) hm
      have hfl : ⌊(GenContFract.gaussMap^[m] x)⁻¹⌋ = (a (m + 1) : ℤ) := by
        have hg : GenContFract.gaussDigit (GenContFract.gaussMap^[m] x) =
            (a (m + 1) : ℤ) := by
          have h1 : (GenContFract.cfDigit x (m + 1) : ℤ) =
              GenContFract.gaussDigit (GenContFract.gaussMap^[m] x) := by
            rw [GenContFract.cfDigit_succ, Int.toNat_of_nonneg]
            rw [GenContFract.gaussDigit_eq_floor_inv]
            exact Int.floor_nonneg.mpr (inv_nonneg.mpr (hbm x hx).1.le)
          linarith [show (GenContFract.cfDigit x (m + 1) : ℤ) = (a (m + 1) : ℤ) by
            exact_mod_cast hdigit]
        simpa [GenContFract.gaussDigit_eq_floor_inv] using hg
      rw [GenContFract.gaussMap_eq_fract_inv, Int.fract, hfl, Int.cast_natCast]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have hinv : ContinuousOn (fun x ↦ (GenContFract.gaussMap^[m] x)⁻¹ - (a (m + 1) : ℝ))
          (GenContFract.openCylinder a k) :=
        (hcm.inv₀ fun x hx ↦ (hbm x hx).1.ne').sub continuousOn_const
      refine hinv.congr fun x hx ↦ ?_
      rw [Function.iterate_succ_apply', hdig_eq x hx]
    · have hx_pos : (0 : ℝ) < GenContFract.gaussMap^[k] x := by
        rw [GenContFract.openCylinder_eq_image ha] at hx
        obtain ⟨t, ht, htx⟩ := hx
        rw [← htx, (GenContFract.cfDigit_eq_of_cylinderParamEval ha ht.1.le ht.2
          (Or.inr (Or.inl ht.1))).1]
        exact ht.1
      have hpos : 0 < GenContFract.gaussMap^[m + 1] x := by
        by_contra hle
        have hgm_mem := GenContFract.iterate_gaussMap_mem_Ico
          (Set.Ioo_subset_Ico_self (GenContFract.openCylinder_subset_Ioo_zero_one ha hx)) (m + 1)
        have h0 : GenContFract.gaussMap^[m + 1] x = 0 := le_antisymm (not_lt.mp hle) hgm_mem.1
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
        have h0k : GenContFract.gaussMap^[k] x = 0 := by
          have hk_eq : k = d + (m + 1) := by omega
          rw [hk_eq, Function.iterate_add_apply, h0]
          clear hk_eq hd
          induction d with
          | zero => rfl
          | succ d ihd => rw [Function.iterate_succ_apply', ihd, GenContFract.gaussMap_zero]
        linarith
      have hgm_mem := GenContFract.iterate_gaussMap_mem_Ico
        (Set.Ioo_subset_Ico_self (GenContFract.openCylinder_subset_Ioo_zero_one ha hx)) (m + 1)
      exact ⟨hpos, hgm_mem.2⟩

/-- **Farey–Gauss equidistribution for prefix partial quotients and tail**:
for any `k : ℕ` and bounded `φ : (Fin k → ℕ) → ℝ → ℂ` with `ContinuousOn (φ w) (Set.Ioo 0 1)`,
`((∑ r ∈ fareyFinset Q, φ (a_1(r), …, a_k(r)) (T^k(r))) / #(fareyFinset Q)) →
  ∫ x in 0..1, φ (a_1(x), …, a_k(x)) (T^k(x))`. -/
theorem tendsto_sum_fareyFinset_prefixDigits_tail_div_integral {k : ℕ}
    (φ : (Fin k → ℕ) → ℝ → ℂ) {M : ℝ} (hM : ∀ w y, ‖φ w y‖ ≤ M)
    (hcont : ∀ w, ContinuousOn (φ w) (Set.Ioo 0 1)) :
    Filter.Tendsto
      (fun Q : ℕ ↦
        (∑ r ∈ fareyFinset Q,
          φ (fun j ↦ GenContFract.cfDigit (r : ℝ) (j.1 + 1)) (GenContFract.gaussMap^[k] (r : ℝ))) /
        ((fareyFinset Q).card : ℂ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1,
        φ (fun j ↦ GenContFract.cfDigit x (j.1 + 1)) (GenContFract.gaussMap^[k] x))) := by
  let H : ℝ → ℂ := fun x ↦
    φ (fun j ↦ GenContFract.cfDigit x (j.1 + 1)) (GenContFract.gaussMap^[k] x)
  have hM' : ∀ x, ‖H x‖ ≤ M := fun x ↦ hM _ _
  have hcontH : ∀ a : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) →
      ContinuousOn H (GenContFract.openCylinder a k) := fun a ha ↦ by
    let w₀ : Fin k → ℕ := fun j ↦ a (j.1 + 1)
    have hgm := continuousOn_gaussMap_iterate_openCylinder ha k le_rfl
    have hcomp : ContinuousOn (fun x ↦ φ w₀ (GenContFract.gaussMap^[k] x))
        (GenContFract.openCylinder a k) :=
      (hcont w₀).comp hgm.1 fun x hx ↦ hgm.2 x hx
    refine hcomp.congr fun x hx ↦ ?_
    have hdig : (fun j : Fin k ↦ GenContFract.cfDigit x (j.1 + 1)) = w₀ := funext fun j ↦
      (GenContFract.cfDigit_eq_of_mem_openCylinder ha hx).2 (j.1 + 1) (by omega) j.2
    dsimp [H]; rw [hdig]
  exact tendsto_sum_fareyFinset_div_integral_of_piecewiseContinuous H hM' hcontH

/-- **Farey–Gauss equidistribution for finite prefix partial quotients**:
for any `k : ℕ` and bounded `ψ : (Fin k → ℕ) → ℂ`,
`((∑ r ∈ fareyFinset Q, ψ (a_1(r), …, a_k(r))) / #(fareyFinset Q)) →
  ∫ x in 0..1, ψ (a_1(x), …, a_k(x))`. -/
theorem tendsto_sum_fareyFinset_prefixDigits_div_integral {k : ℕ}
    (ψ : (Fin k → ℕ) → ℂ) {M : ℝ} (hM : ∀ w, ‖ψ w‖ ≤ M) :
    Filter.Tendsto
      (fun Q : ℕ ↦
        (∑ r ∈ fareyFinset Q, ψ (fun j ↦ GenContFract.cfDigit (r : ℝ) (j.1 + 1))) /
          ((fareyFinset Q).card : ℂ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1,
        ψ (fun j ↦ GenContFract.cfDigit x (j.1 + 1)))) :=
  tendsto_sum_fareyFinset_prefixDigits_tail_div_integral (fun w _ ↦ ψ w)
    (fun w _ ↦ hM w) (fun _ ↦ continuousOn_const)

/-- **Joint Gauss-orbit equidistribution** (`[BD1, Thm 3.1]` observable bridge, e.g.,
`[1 / Tx, 1 / x]`): for any `k : ℕ` and bounded `G : (Fin k → ℝ) → ℂ` continuous on `(0, 1)^k`,
`((∑ r ∈ fareyFinset Q, G (fun j ↦ T^j(r))) / #(fareyFinset Q)) →
  ∫ x in 0..1, G (fun j ↦ T^j(x))`. -/
theorem tendsto_sum_fareyFinset_gaussMap_tuple_div_integral {k : ℕ}
    (G : (Fin k → ℝ) → ℂ) {M : ℝ} (hM : ∀ z, ‖G z‖ ≤ M)
    (hcont : ContinuousOn G (Set.pi Set.univ fun _ ↦ Set.Ioo 0 1)) :
    Filter.Tendsto
      (fun Q : ℕ ↦
        (∑ r ∈ fareyFinset Q, G (fun j : Fin k ↦ GenContFract.gaussMap^[j.1] (r : ℝ))) /
          ((fareyFinset Q).card : ℂ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1,
        G (fun j : Fin k ↦ GenContFract.gaussMap^[j.1] x))) := by
  let H : ℝ → ℂ := fun x ↦ G (fun j : Fin k ↦ GenContFract.gaussMap^[j.1] x)
  refine tendsto_sum_fareyFinset_div_integral_of_piecewiseContinuous (k := k) H
    (fun x ↦ hM _) fun a ha ↦ ?_
  have hcoord : ContinuousOn (fun x : ℝ ↦ fun j : Fin k ↦ GenContFract.gaussMap^[j.1] x)
      (GenContFract.openCylinder a k) :=
    continuousOn_pi.mpr fun j ↦ (continuousOn_gaussMap_iterate_openCylinder ha j.1 j.2.le).1
  refine hcont.comp hcoord fun x hx j _ ↦
    (continuousOn_gaussMap_iterate_openCylinder ha j.1 j.2.le).2 x hx

/-- **Characteristic-function convergence on Farey sequences** (`[BD1, Thm 3.1]` bridge):
for any real-valued `f : (Fin k → ℕ) → ℝ → ℝ` with `ContinuousOn (f w) (Set.Ioo 0 1)` for every
prefix word `w`, the empirical characteristic function
`(1 / #F_Q) ∑_{r ∈ F_Q} exp (i * t * f (a_1(r), …, a_k(r)) (T^k(r)))` converges to the
Lebesgue integral `∫ x in 0..1, exp (i * t * f (a_1(x), …, a_k(x)) (T^k(x)))`. -/
theorem tendsto_charFun_fareyFinset_prefixDigits_tail {k : ℕ}
    (f : (Fin k → ℕ) → ℝ → ℝ) (hcont : ∀ w, ContinuousOn (f w) (Set.Ioo 0 1)) (t : ℝ) :
    Filter.Tendsto
      (fun Q : ℕ ↦
        (∑ r ∈ fareyFinset Q, Complex.exp (Complex.I * (t : ℂ) *
          (f (fun j ↦ GenContFract.cfDigit (r : ℝ) (j.1 + 1))
            (GenContFract.gaussMap^[k] (r : ℝ)) : ℂ))) /
          ((fareyFinset Q).card : ℂ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1,
        Complex.exp (Complex.I * (t : ℂ) *
          (f (fun j ↦ GenContFract.cfDigit x (j.1 + 1)) (GenContFract.gaussMap^[k] x) : ℂ)))) := by
  let φ : (Fin k → ℕ) → ℝ → ℂ := fun w y ↦
    Complex.exp (Complex.I * (t : ℂ) * (f w y : ℂ))
  have hM : ∀ w y, ‖φ w y‖ ≤ 1 := fun w y ↦ by
    dsimp [φ]
    rw [show Complex.I * (t : ℂ) * (f w y : ℂ) = ((t * f w y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hcont_φ : ∀ w, ContinuousOn (φ w) (Set.Ioo 0 1) := fun w ↦
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hcont w)))
  exact tendsto_sum_fareyFinset_prefixDigits_tail_div_integral φ hM hcont_φ

end EquidistributionBridge

end Rat
