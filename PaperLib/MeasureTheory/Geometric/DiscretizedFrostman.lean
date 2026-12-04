module

public import PaperLib.Analysis.TwoEndsFurstenberg.TwoEnds
public import PaperLib.MeasureTheory.Geometric.OneLipschitzContent
public import PaperLib.Topology.MetricSpace.Doubling

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discretized Frostman Extraction and Uniform Thinning in Doubling Spaces

This module develops discretized Frostman extraction and uniform thinning for finite point
configurations in doubling metric spaces (`Metric.IsDoublingWith`), bridging covering/packing
geometry, Hausdorff content (`MeasureTheory.hausdorffContent`), Katz--Tao non-concentration
(`Metric.IsKatzTaoSet`), and discretized Frostman non-concentration
(`Metric.IsFrostmanFiniteSet`).

## Main declarations

- `Metric.IsSeparated.{coveringNumber_eq_encard, packingNumber_eq_encard}` and
  `Metric.IsDoublingWith.{one_le_of_nonempty, exists_finite_maximal_isSeparated,
  encard_inter_closedBall_le_of_isSeparated, finite_inter_closedBall_of_isSeparated,
  ncard_inter_closedBall_le_of_isSeparated, coveringNumber_inter_closedBall_le_of_isSeparated}`:
  separated covering/packing equalities and doubling multiscale ball bounds.
- `MeasureTheory.exists_isFrostmanFiniteSet_{of_hausdorffContent_pos,
  of_hausdorffContent_pos_of_le_one, of_le_hausdorffContent}` and
  `Metric.IsFrostmanFiniteSet.{exists_subset_card_eq, exists_subset_card_eq_of_one_le}`:
  Orponen discretized Frostman extraction and uniform thinning in doubling spaces.
- Euclidean specializations and positive/negative sharpness witnesses under `MeasureTheory`
  and `Metric` (detailed by source label below).
-/

public section

open Filter Set
open scoped ENNReal NNReal

namespace Metric

/-! ### Covering Numbers and Maximal Separated Nets in Doubling Spaces -/

section SeparatedAndDoubling

/-- In any extended pseudometric space, the internal `δ`-covering number of a `δ`-separated
set `S` equals its cardinality `S.encard`. -/
theorem IsSeparated.coveringNumber_eq_encard {X : Type*} [PseudoEMetricSpace X]
    {δ : ℝ≥0} {S : Set X} (hS : IsSeparated (δ : ℝ≥0∞) S) :
    coveringNumber δ S = S.encard := by
  refine le_antisymm (coveringNumber_le_encard_self S) ?_
  refine le_iInf fun C ↦ le_iInf fun hCS ↦ le_iInf fun hC_cov ↦ encard_le_encard fun x hxS ↦ ?_
  obtain ⟨y, hyC, hxy⟩ := hC_cov hxS
  by_cases hne : x = y
  · exact hne ▸ hyC
  · exact absurd hxy (not_le_of_gt (hS hxS (hCS hyC) hne))

/-- In any extended pseudometric space, the `δ`-packing number of a `δ`-separated set `S`
equals its cardinality `S.encard`. -/
theorem IsSeparated.packingNumber_eq_encard {X : Type*} [PseudoEMetricSpace X]
    {δ : ℝ≥0} {S : Set X} (hS : IsSeparated (δ : ℝ≥0∞) S) :
    packingNumber δ S = S.encard :=
  le_antisymm (packingNumber_le_encard_self S) (hS.encard_le_packingNumber Subset.rfl)

/-- Every nonempty pseudometric space that is doubling with constant `N` satisfies `1 ≤ N`. -/
theorem IsDoublingWith.one_le_of_nonempty {X : Type*} [PseudoMetricSpace X]
    {N : ℕ} (hN : IsDoublingWith N X) [Nonempty X] :
    1 ≤ N := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨s, hs_card, hs_cov⟩ := hN x zero_lt_one
  rcases mem_iUnion₂.mp (hs_cov (mem_closedBall_self zero_le_one)) with ⟨y, hy, _⟩
  exact Nat.succ_le_of_lt ((Finset.card_pos.mpr ⟨y, hy⟩).trans_le hs_card)

/-- In a doubling pseudometric space `IsDoublingWith N X`, every bounded subset `A` and positive
scale `δ > 0` admit a finite maximal `δ`-separated subset `P ⊆ A`, which is automatically an
internal `δ`-cover of `A`. -/
theorem IsDoublingWith.exists_finite_maximal_isSeparated {X : Type*} [PseudoMetricSpace X]
    {N : ℕ} (hN : IsDoublingWith N X) {A : Set X} (hA : Bornology.IsBounded A)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ P : Set X, P.Finite ∧ P ⊆ A ∧ IsSeparated (δ : ℝ≥0∞) P ∧
      Maximal (fun S ↦ S ⊆ A ∧ IsSeparated (δ : ℝ≥0∞) S) P ∧ IsCover δ A P := by
  have : IsDoubling X := hN.isDoubling
  obtain ⟨C, -, hC_fin, hC_cov⟩ := exists_finite_isCover_of_totallyBounded (half_pos hδ).ne'
    (IsBounded.totallyBounded_of_isDoubling hA)
  have h_ext_lt : externalCoveringNumber (δ / 2) A < ⊤ :=
    (hC_cov.externalCoveringNumber_le_encard).trans_lt (Set.encard_lt_top_iff.mpr hC_fin)
  have h_eq : 2 * (δ / 2) = δ := by ext; push_cast; ring
  have h_pack_ne : packingNumber δ A ≠ ⊤ := by
    rw [← h_eq]
    exact ((packingNumber_two_mul_le_externalCoveringNumber (δ / 2) A).trans_lt h_ext_lt).ne
  let P : Set X := maximalSeparatedSet δ A
  have hP_fin : P.Finite := Set.encard_ne_top_iff.mp
    (by rw [encard_maximalSeparatedSet h_pack_ne]; exact h_pack_ne)
  have hP_cov : IsCover δ A P := isCover_maximalSeparatedSet h_pack_ne
  refine ⟨P, hP_fin, maximalSeparatedSet_subset, isSeparated_maximalSeparatedSet,
    ⟨⟨maximalSeparatedSet_subset, isSeparated_maximalSeparatedSet⟩,
      fun Q ⟨hQA, hQ_sep⟩ hPQ x hxQ ↦ ?_⟩, hP_cov⟩
  obtain ⟨y, hyP, hxy⟩ := hP_cov (hQA hxQ)
  by_cases hne : x = y
  · exact hne ▸ hyP
  · exact absurd hxy (not_le_of_gt (hQ_sep hxQ (hPQ hyP) hne))

/-- If `X` is metric doubling with constant `N` and `P` is `δ`-separated with `δ > 0`, then for
any `x : X`, `r : ℝ`, and `k : ℕ` with `2 * r ≤ 2 ^ k * δ`, at most `N ^ k` points of `P` lie
in `closedBall x r`. -/
theorem IsDoublingWith.encard_inter_closedBall_le_of_isSeparated {X : Type*}
    [PseudoMetricSpace X] {N : ℕ} (hN : IsDoublingWith N X) {δ : ℝ≥0} (_hδ : 0 < δ)
    {P : Set X} (hP : IsSeparated (δ : ℝ≥0∞) P) (x : X) {r : ℝ} {k : ℕ}
    (hk : 2 * r ≤ 2 ^ k * (δ : ℝ)) :
    (P ∩ closedBall x r).encard ≤ N ^ k := by
  classical
  have : Nonempty X := ⟨x⟩; have hN1 : 1 ≤ N := hN.one_le_of_nonempty
  rcases le_or_gt r 0 with hr0 | hr_pos
  · have hsub : (P ∩ closedBall x r).Subsingleton := fun p₁ hp₁ p₂ hp₂ ↦ by
      by_contra hne
      have hd : dist p₁ p₂ ≤ 0 := (dist_triangle_right p₁ p₂ x).trans
        (add_nonpos ((mem_closedBall.mp hp₁.2).trans hr0) ((mem_closedBall.mp hp₂.2).trans hr0))
      have hed : edist p₁ p₂ ≤ (δ : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hd.trans (NNReal.coe_nonneg δ))
      exact absurd hed (not_le_of_gt (hP hp₁.1 hp₂.1 hne))
    exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans
      (by exact_mod_cast Nat.one_le_pow k N hN1)
  · obtain ⟨s, hs_card, hs_cov⟩ := hN.exists_finset_cover_pow k x hr_pos
    let f : X → X := fun p ↦
      if hp : p ∈ closedBall x r then (mem_iUnion₂.mp (hs_cov hp)).choose else x
    have hf_maps : MapsTo f (P ∩ closedBall x r) (s : Set X) := fun p hp ↦ by
      dsimp only [f]; split_ifs with hpc
      · exact (mem_iUnion₂.mp (hs_cov hpc)).choose_spec.1
      · exact absurd hp.2 hpc
    have hf_inj : InjOn f (P ∩ closedBall x r) := fun p₁ hp₁ p₂ hp₂ hfeq ↦ by
      by_contra hne
      have hdist : ∀ p ∈ closedBall x r, dist p (f p) ≤ r / 2 ^ k := fun p hp ↦ by
        dsimp only [f]; rw [dite_eq_left hp]
        exact mem_closedBall.mp (mem_iUnion₂.mp (hs_cov hp)).choose_spec.2
      have hd : dist p₁ p₂ ≤ (δ : ℝ) :=
        calc dist p₁ p₂ ≤ dist p₁ (f p₁) + dist p₂ (f p₂) := by
                rw [hfeq]; exact dist_triangle_right p₁ p₂ (f p₂)
          _ ≤ r / 2 ^ k + r / 2 ^ k := add_le_add (hdist p₁ hp₁.2) (hdist p₂ hp₂.2)
          _ = (2 * r) / 2 ^ k := by ring
          _ ≤ (δ : ℝ) := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr
              (by simpa [mul_comm] using hk)
      have hed : edist p₁ p₂ ≤ (δ : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hd
      exact absurd hed (not_le_of_gt (hP hp₁.1 hp₂.1 hne))
    exact (Set.encard_le_encard_of_injOn hf_maps hf_inj).trans
      (by rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr hs_card)

/-- If `X` is doubling with constant `N` and `P` is `δ`-separated with `δ > 0`, then `P` has
finite intersection with every closed ball `closedBall x r`. -/
theorem IsDoublingWith.finite_inter_closedBall_of_isSeparated {X : Type*}
    [PseudoMetricSpace X] {N : ℕ} (hN : IsDoublingWith N X) {δ : ℝ≥0} (hδ : 0 < δ)
    {P : Set X} (hP : IsSeparated (δ : ℝ≥0∞) P) (x : X) (r : ℝ) :
    (P ∩ closedBall x r).Finite := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((2 * r) / (δ : ℝ)) one_lt_two
  have hk' : 2 * r ≤ 2 ^ k * (δ : ℝ) := ((div_lt_iff₀ (NNReal.coe_pos.mpr hδ)).mp hk).le
  exact Set.encard_lt_top_iff.mp
    ((hN.encard_inter_closedBall_le_of_isSeparated hδ hP x hk').trans_lt (ENat.natCast_lt_top _))

/-- Doubling `ncard` bound for a `δ`-separated subset inside `closedBall x r`. -/
theorem IsDoublingWith.ncard_inter_closedBall_le_of_isSeparated {X : Type*}
    [PseudoMetricSpace X] {N : ℕ} (hN : IsDoublingWith N X) {δ : ℝ≥0} (hδ : 0 < δ)
    {P : Set X} (hP : IsSeparated (δ : ℝ≥0∞) P) (x : X) {r : ℝ} {k : ℕ}
    (hk : 2 * r ≤ 2 ^ k * (δ : ℝ)) :
    (P ∩ closedBall x r).ncard ≤ N ^ k :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp
    (hN.encard_inter_closedBall_le_of_isSeparated hδ hP x hk)).2

/-- Doubling internal covering-number bound for a `δ`-separated subset inside `closedBall x r`. -/
theorem IsDoublingWith.coveringNumber_inter_closedBall_le_of_isSeparated {X : Type*}
    [PseudoMetricSpace X] {N : ℕ} (hN : IsDoublingWith N X) {δ : ℝ≥0} (hδ : 0 < δ)
    {P : Set X} (hP : IsSeparated (δ : ℝ≥0∞) P) (x : X) {r : ℝ} {k : ℕ}
    (hk : 2 * r ≤ 2 ^ k * (δ : ℝ)) :
    coveringNumber δ (P ∩ closedBall x r) ≤ N ^ k := by
  rw [(hP.subset inter_subset_left).coveringNumber_eq_encard]
  exact hN.encard_inter_closedBall_le_of_isSeparated hδ hP x hk

end SeparatedAndDoubling

end Metric

/-! ### Private Tree Hierarchy, Push-Down Weights, and Prefix-Sum Rounding -/

section NetTreeAndRounding

private lemma take_add_one_getElem {α : Type*} :
    ∀ (L : List α) (k : ℕ) (hk : k < L.length), L.take (k + 1) = L.take k ++ [L[k]]
  | _ :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => by
    rw [List.take_succ_cons, take_add_one_getElem xs k (Nat.lt_of_succ_lt_succ hk)]
    rfl

private lemma getElem_mem_infix_iff {α : Type*} {s sub t : List α}
    (hnodup : (s ++ sub ++ t).Nodup) {i : ℕ} (hi : i < (s ++ sub ++ t).length) :
    (s ++ sub ++ t)[i] ∈ sub ↔ s.length ≤ i ∧ i < s.length + sub.length := by
  have hdisj1 : s.Disjoint (sub ++ t) := List.disjoint_iff_ne.mpr
    (List.nodup_append.mp (by simpa [List.append_assoc] using hnodup)).2.2
  have hdisj2 : (s ++ sub).Disjoint t :=
    List.disjoint_iff_ne.mpr (List.nodup_append.mp hnodup).2.2
  by_cases his : i < s.length
  · rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_left his]
    exact ⟨fun hm ↦ False.elim (hdisj1 (List.getElem_mem _) (List.mem_append_left t hm)),
      fun ⟨h, _⟩ ↦ by omega⟩
  · have his' : s.length ≤ i := Nat.le_of_not_lt his
    by_cases hisub : i < s.length + sub.length
    · rw [List.getElem_append_left (by simp [List.length_append]; omega),
        List.getElem_append_right his']
      exact ⟨fun _ ↦ ⟨his', hisub⟩, fun _ ↦ List.getElem_mem _⟩
    · have hi1 : (s ++ sub).length ≤ i := by simp [List.length_append]; omega
      rw [List.getElem_append_right hi1]
      exact ⟨fun hm ↦ False.elim (hdisj2 (List.mem_append_right s hm) (List.getElem_mem _)),
        fun ⟨_, h⟩ ↦ by omega⟩

private lemma sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (w : α → ℝ) :
    ∀ (L : List α), L.Nodup → (L.map w).sum = ∑ x ∈ L.toFinset, w x
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (mt List.mem_toFinset.mp h.1), sum_map_eq_sum_toFinset w xs h.2]

private lemma prefixSum_filter_card {α : Type*} (L : List α) (w : α → ℝ)
    (hw0 : ∀ x ∈ L, 0 ≤ w x) (hw1 : ∀ x ∈ L, w x ≤ 1) :
    ∀ b a : ℕ, a ≤ b → b ≤ L.length →
      (((Finset.Ico a b).filter fun i ↦
        ⌊((L.take i).map w).sum⌋ < ⌊((L.take (i + 1)).map w).sum⌋).card : ℤ) =
        ⌊((L.take b).map w).sum⌋ - ⌊((L.take a).map w).sum⌋
  | 0, a, hab, _ => by
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; rw [ha0]; simp
  | b + 1, a, hab, hb => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have ih := prefixSum_filter_card L w hw0 hw1 b a (by omega) (by omega)
      have hsum : ((L.take (b + 1)).map w).sum = ((L.take b).map w).sum + w L[b] := by
        rw [take_add_one_getElem L b (by omega), List.map_append, List.sum_append]; simp
      have hfl_le : ⌊((L.take b).map w).sum⌋ ≤ ⌊((L.take (b + 1)).map w).sum⌋ :=
        Int.floor_mono (by rw [hsum]; linarith [hw0 L[b] (List.getElem_mem _)])
      have hfl_ub : ⌊((L.take (b + 1)).map w).sum⌋ ≤ ⌊((L.take b).map w).sum⌋ + 1 := by
        rw [← Int.floor_add_one]
        exact Int.floor_mono (by rw [hsum]; linarith [hw1 L[b] (List.getElem_mem _)])
      have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.filter_insert]
      split_ifs with hjump
      · have hnot : b ∉ (Finset.Ico a b).filter (fun i ↦
            ⌊((L.take i).map w).sum⌋ < ⌊((L.take (i + 1)).map w).sum⌋) := fun h ↦ by
          have := (Finset.mem_filter.mp h).1; simp at this
        rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, ih]; omega
      · rw [ih]; omega

private lemma exists_finset_prefixSum_rounding {α : Type*} [DecidableEq α]
    (L : List α) (hL : L.Nodup) (w : α → ℝ) (hw0 : ∀ x ∈ L, 0 ≤ w x) (hw1 : ∀ x ∈ L, w x ≤ 1) :
    ∃ P' : Finset α, P' ⊆ L.toFinset ∧ (P'.card : ℤ) = ⌊(L.map w).sum⌋ ∧
      ∀ sub : List α, sub <:+: L →
        ⌊(sub.map w).sum⌋ ≤ ((P' ∩ sub.toFinset).card : ℤ) ∧
        ((P' ∩ sub.toFinset).card : ℤ) ≤ ⌈(sub.map w).sum⌉ := by
  let S : ℕ → ℝ := fun k ↦ ((L.take k).map w).sum
  let idx : Finset (Fin L.length) := Finset.univ.filter fun i ↦ ⌊S i.1⌋ < ⌊S (i.1 + 1)⌋
  let P' : Finset α := idx.image fun i ↦ L[i.1]
  have hinj : ∀ i₁ i₂ : Fin L.length, L[i₁.1] = L[i₂.1] → i₁ = i₂ := fun i₁ i₂ h ↦
    Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL (by simpa using h)))
  refine ⟨P', fun x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact List.mem_toFinset.mpr (List.getElem_mem _)
  · have hidx : idx.card =
        ((Finset.Ico 0 L.length).filter fun i ↦ ⌊S i⌋ < ⌊S (i + 1)⌋).card :=
      Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.2⟩, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ by
          obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
          exact ⟨⟨j, (Finset.mem_Ico.mp hj1).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩,
            rfl⟩)
    rw [Finset.card_image_of_injective idx fun i₁ i₂ h ↦ hinj i₁ i₂ h, hidx]
    simpa [S] using prefixSum_filter_card L w hw0 hw1 L.length 0 (Nat.zero_le _) le_rfl
  · rintro sub ⟨s, t, rfl⟩
    let a := s.length; let b := s.length + sub.length
    have hb : b ≤ (s ++ sub ++ t).length := by simp [b, List.length_append]
    have hcard_inter : (P' ∩ sub.toFinset).card =
        ((Finset.Ico a b).filter fun i ↦ ⌊S i⌋ < ⌊S (i + 1)⌋).card := by
      refine Finset.card_bij
        (fun x hx ↦ ((Finset.mem_image.mp (Finset.mem_inter.mp hx).1).choose).1)
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun j hj ↦ ?_)
      · have hxP := (Finset.mem_inter.mp hx).1
        have hxS := List.mem_toFinset.mp (Finset.mem_inter.mp hx).2
        let i := (Finset.mem_image.mp hxP).choose
        have hi := (Finset.mem_image.mp hxP).choose_spec
        have hmem := (getElem_mem_infix_iff hL i.2).mp (hi.2.symm ▸ hxS)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hmem, (Finset.mem_filter.mp hi.1).2⟩
      · have h₁ := (Finset.mem_image.mp (Finset.mem_inter.mp hx₁).1).choose_spec.2
        have h₂ := (Finset.mem_image.mp (Finset.mem_inter.mp hx₂).1).choose_spec.2
        exact h₁.symm.trans ((congrArg (fun k : Fin (s ++ sub ++ t).length ↦
          (s ++ sub ++ t)[k.1]) (Fin.ext h)).trans h₂)
      · obtain ⟨hjIco, hjjump⟩ := Finset.mem_filter.mp hj
        obtain ⟨hja, hjb⟩ := Finset.mem_Ico.mp hjIco
        have hjL : j < (s ++ sub ++ t).length := lt_of_lt_of_le hjb hb
        let jfin : Fin (s ++ sub ++ t).length := ⟨j, hjL⟩
        have hxP : (s ++ sub ++ t)[j]'hjL ∈ P' := Finset.mem_image.mpr
          ⟨jfin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjjump⟩, rfl⟩
        have hxS : (s ++ sub ++ t)[j]'hjL ∈ sub.toFinset :=
          List.mem_toFinset.mpr ((getElem_mem_infix_iff hL hjL).mpr ⟨hja, hjb⟩)
        exact ⟨_, Finset.mem_inter.mpr ⟨hxP, hxS⟩,
          congrArg Fin.val (hinj _ jfin (Finset.mem_image.mp hxP).choose_spec.2)⟩
    have htel := prefixSum_filter_card (s ++ sub ++ t) w hw0 hw1 b a (Nat.le_add_right _ _) hb
    have htake_a : (s ++ sub ++ t).take a = s := by
      rw [List.append_assoc]; exact List.take_left' rfl
    have htake_b : (s ++ sub ++ t).take b = s ++ sub :=
      List.take_left' (by simp [b, List.length_append])
    have hsum_diff : S b - S a = (sub.map w).sum := by
      dsimp [S]; rw [htake_a, htake_b, List.map_append, List.sum_append, add_sub_cancel_left]
    rw [hcard_inter, htel, ← hsum_diff]
    change ⌊S b - S a⌋ ≤ ⌊S b⌋ - ⌊S a⌋ ∧ ⌊S b⌋ - ⌊S a⌋ ≤ ⌈S b - S a⌉
    refine ⟨le_sub_right_of_add_le (Int.le_floor.mpr ?_), ?_⟩
    · push_cast; linarith [Int.floor_le (S a), Int.floor_le (S b - S a)]
    · have hlt : ((⌊S b⌋ : ℤ) : ℝ) < (((⌊S a⌋ + ⌈S b - S a⌉ + 1 : ℤ)) : ℝ) := by
        push_cast
        linarith [Int.lt_floor_add_one (S a), Int.le_ceil (S b - S a), Int.floor_le (S b)]
      have hlt' : ⌊S b⌋ < ⌊S a⌋ + ⌈S b - S a⌉ + 1 := by exact_mod_cast hlt
      omega

private noncomputable def maxSepFinset {X : Type*} [PseudoMetricSpace X]
    (T : Finset X) (ρ : ℝ≥0) : Finset X := by
  classical
  let ℱ := T.powerset.filter fun U : Finset X ↦ Metric.IsSeparated (ρ : ℝ≥0∞) (U : Set X)
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset T), by simp [Metric.IsSeparated]⟩⟩
  exact (Finset.exists_max_image ℱ Finset.card hne).choose

private lemma maxSepFinset_spec {X : Type*} [PseudoMetricSpace X] (T : Finset X) (ρ : ℝ≥0) :
    maxSepFinset T ρ ⊆ T ∧ Metric.IsSeparated (ρ : ℝ≥0∞) (maxSepFinset T ρ : Set X) ∧
      ∀ V ⊆ T, Metric.IsSeparated (ρ : ℝ≥0∞) (V : Set X) → V.card ≤ (maxSepFinset T ρ).card := by
  classical
  let ℱ := T.powerset.filter fun U : Finset X ↦ Metric.IsSeparated (ρ : ℝ≥0∞) (U : Set X)
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset T), by simp [Metric.IsSeparated]⟩⟩
  have hspec := (Finset.exists_max_image ℱ Finset.card hne).choose_spec
  have hmem := Finset.mem_filter.mp hspec.1
  exact ⟨Finset.mem_powerset.mp hmem.1, hmem.2, fun V hVT hVs ↦
    hspec.2 V (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hVT, hVs⟩)⟩

private lemma isCover_maxSepFinset {X : Type*} [PseudoMetricSpace X] (T : Finset X) (ρ : ℝ≥0) :
    Metric.IsCover ρ (T : Set X) (maxSepFinset T ρ : Set X) := by
  classical
  obtain ⟨hsub, hsep, hmax⟩ := maxSepFinset_spec T ρ
  intro x hxT; by_contra! hfar
  have hxU : x ∉ maxSepFinset T ρ := fun hx ↦ (hfar x hx) (by simp)
  have hins : Metric.IsSeparated (ρ : ℝ≥0∞)
      ((insert x (maxSepFinset T ρ) : Finset X) : Set X) := by
    rw [Finset.coe_insert]
    exact (Metric.isSeparated_insert_of_notMem hxU).mpr
      ⟨hsep, fun y hyU ↦ lt_of_not_ge (hfar y hyU)⟩
  have hle := hmax (insert x (maxSepFinset T ρ)) (Finset.insert_subset_iff.mpr ⟨hxT, hsub⟩) hins
  rw [Finset.card_insert_of_notMem hxU] at hle; omega

private noncomputable def netLevel {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) : ℕ → Finset X
  | 0 => C₀
  | k + 1 => maxSepFinset (netLevel C₀ δ k) (Real.toNNReal (2 ^ (k + 1) * δ))

private lemma netLevel_subset_base {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) : ∀ k, netLevel C₀ δ k ⊆ C₀
  | 0 => Subset.rfl
  | k + 1 => (maxSepFinset_spec _ _).1.trans (netLevel_subset_base C₀ δ k)

private lemma netLevel_nonempty {X : Type*} [PseudoMetricSpace X]
    {C₀ : Finset X} (hC₀ : C₀.Nonempty) (δ : ℝ) : ∀ k, (netLevel C₀ δ k).Nonempty
  | 0 => hC₀
  | k + 1 => let ⟨_, hx⟩ := netLevel_nonempty hC₀ δ k
    ⟨_, (isCover_maxSepFinset (netLevel C₀ δ k) _ hx).choose_spec.1⟩

private lemma isSeparated_netLevel {X : Type*} [PseudoMetricSpace X]
    {C₀ : Finset X} (δ : ℝ) (hC₀ : Metric.IsSeparated (Real.toNNReal δ : ℝ≥0∞) (C₀ : Set X)) :
    ∀ k, Metric.IsSeparated (Real.toNNReal (2 ^ k * δ) : ℝ≥0∞) (netLevel C₀ δ k : Set X)
  | 0 => by simpa [netLevel] using hC₀
  | k + 1 => (maxSepFinset_spec _ _).2.1

private noncomputable def netParent {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) (k : ℕ) (x : X) : X := by
  classical
  exact if hx : x ∈ netLevel C₀ δ k then
    (isCover_maxSepFinset (netLevel C₀ δ k) (Real.toNNReal (2 ^ (k + 1) * δ)) hx).choose
  else x

private lemma netParent_mem {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) {k : ℕ} {x : X} (hx : x ∈ netLevel C₀ δ k) :
    netParent C₀ δ k x ∈ netLevel C₀ δ (k + 1) := by
  dsimp only [netParent]; split_ifs; exact (isCover_maxSepFinset _ _ hx).choose_spec.1

private lemma dist_netParent_le {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ} {x : X} (hx : x ∈ netLevel C₀ δ k) :
    dist x (netParent C₀ δ k x) ≤ 2 ^ (k + 1) * δ := by
  have hed : edist x (netParent C₀ δ k x) ≤ (Real.toNNReal (2 ^ (k + 1) * δ) : ℝ≥0∞) := by
    dsimp only [netParent]; rw [dite_eq_left hx]; exact (isCover_maxSepFinset _ _ hx).choose_spec.2
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
  exact ((ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)).mp hed).trans_eq
    (Real.coe_toNNReal _ (by positivity))

private noncomputable def netAnc {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) (k : ℕ) : ℕ → X → X
  | 0, x => x
  | d + 1, x => netParent C₀ δ (k + d) (netAnc C₀ δ k d x)

private lemma netAnc_mem {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) {k : ℕ} {x : X} (hx : x ∈ netLevel C₀ δ k) :
    ∀ d, netAnc C₀ δ k d x ∈ netLevel C₀ δ (k + d)
  | 0 => hx
  | d + 1 => netParent_mem C₀ δ (netAnc_mem C₀ δ hx d)

private lemma netAnc_add {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) (k d₁ : ℕ) :
    ∀ d₂ x, netAnc C₀ δ k (d₁ + d₂) x = netAnc C₀ δ (k + d₁) d₂ (netAnc C₀ δ k d₁ x)
  | 0, _ => rfl
  | d₂ + 1, x => by
    change netParent C₀ δ (k + (d₁ + d₂)) (netAnc C₀ δ k (d₁ + d₂) x) =
      netParent C₀ δ (k + d₁ + d₂) (netAnc C₀ δ (k + d₁) d₂ (netAnc C₀ δ k d₁ x))
    rw [netAnc_add C₀ δ k d₁ d₂ x, add_assoc]

private lemma netAnc_comp_le {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) {j k : ℕ} (hjk : j ≤ k) (x : X) :
    netAnc C₀ δ 0 k x = netAnc C₀ δ j (k - j) (netAnc C₀ δ 0 j x) := by
  nth_rw 1 [← Nat.add_sub_of_le hjk]; simpa using netAnc_add C₀ δ 0 j (k - j) x

private lemma dist_netAnc_le {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ} {x : X} (hx : x ∈ netLevel C₀ δ k) :
    ∀ d, dist x (netAnc C₀ δ k d x) ≤ (2 ^ (k + d + 1) - 2 ^ (k + 1)) * δ
  | 0 => by simp [netAnc]
  | d + 1 => by
    have ih := dist_netAnc_le C₀ hδ hx d
    have hstep := dist_netParent_le C₀ hδ (netAnc_mem C₀ δ hx d)
    have hpow : (2 : ℝ) ^ (k + (d + 1) + 1) = 2 * 2 ^ (k + d + 1) := by
      rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by omega, pow_succ']
    exact ((dist_triangle _ _ _).trans (add_le_add ih hstep)).trans_eq (by rw [hpow]; ring)

private lemma netLevel_eq_singleton_of_diam_le {X : Type*} [PseudoMetricSpace X]
    {C₀ : Finset X} (hC₀ : C₀.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hC₀_sep : Metric.IsSeparated (Real.toNNReal δ : ℝ≥0∞) (C₀ : Set X))
    {m : ℕ} (hdiam : ∀ x ∈ C₀, ∀ y ∈ C₀, dist x y ≤ 2 ^ m * δ) :
    ∃ root ∈ netLevel C₀ δ m, netLevel C₀ δ m = {root} := by
  obtain ⟨root, hroot⟩ := netLevel_nonempty hC₀ δ m
  refine ⟨root, hroot, Finset.eq_singleton_iff_unique_mem.mpr ⟨hroot, fun y hy ↦ ?_⟩⟩
  by_contra hne
  have hsep := isSeparated_netLevel δ hC₀_sep m hy hroot hne
  have hd := hdiam y (netLevel_subset_base C₀ δ m hy) root (netLevel_subset_base C₀ δ m hroot)
  have hed : edist y root ≤ (Real.toNNReal (2 ^ m * δ) : ℝ≥0∞) := by
    rwa [edist_dist, ENNReal.coe_nnreal_eq, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _),
      Real.coe_toNNReal _ (by positivity)]
  exact absurd hed (not_le_of_gt hsep)

private noncomputable def dfsList {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) : ℕ → X → List X
  | 0, u => [u]
  | k + 1, u => by
    classical
    exact ((netLevel C₀ δ k).filter fun z ↦ netParent C₀ δ k z = u).toList.flatMap
      (dfsList C₀ δ k)

private lemma mem_dfsList_anc {X : Type*} [PseudoMetricSpace X] (C₀ : Finset X) (δ : ℝ) :
    ∀ k u z, z ∈ dfsList C₀ δ k u → netAnc C₀ δ 0 k z = u
  | 0, u, z, hz => by simpa [dfsList, netAnc] using hz
  | k + 1, u, z, hz => by
    classical
    simp only [dfsList, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter] at hz
    rcases hz with ⟨w, ⟨_, hpw⟩, hzw⟩
    rw [netAnc, Nat.zero_add, mem_dfsList_anc C₀ δ k w z hzw, hpw]

private lemma mem_dfsList_iff {X : Type*} [PseudoMetricSpace X] (C₀ : Finset X) (δ : ℝ) :
    ∀ k u, u ∈ netLevel C₀ δ k → ∀ z, z ∈ dfsList C₀ δ k u ↔ z ∈ C₀ ∧ netAnc C₀ δ 0 k z = u
  | 0, u, hu, z => by
    simp only [dfsList, List.mem_singleton, netAnc]
    exact ⟨fun hz ↦ ⟨hz ▸ hu, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
  | k + 1, u, _, z => by
    classical
    simp only [dfsList, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hw, hpw⟩, hz⟩
      obtain ⟨hz0, hanc⟩ := (mem_dfsList_iff C₀ δ k w hw z).mp hz
      exact ⟨hz0, by rw [netAnc, Nat.zero_add, hanc, hpw]⟩
    · rintro ⟨hz0, hanc⟩
      have hmemk : netAnc C₀ δ 0 k z ∈ netLevel C₀ δ k := by
        simpa using netAnc_mem C₀ δ (k := 0) hz0 k
      exact ⟨netAnc C₀ δ 0 k z, ⟨hmemk, by simpa [netAnc] using hanc⟩,
        (mem_dfsList_iff C₀ δ k _ hmemk z).mpr ⟨hz0, rfl⟩⟩

private lemma nodup_dfsList {X : Type*} [PseudoMetricSpace X] (C₀ : Finset X) (δ : ℝ) :
    ∀ k u, u ∈ netLevel C₀ δ k → (dfsList C₀ δ k u).Nodup
  | 0, _, _ => by simp [dfsList]
  | k + 1, u, _ => by
    classical
    rw [dfsList, List.nodup_flatMap]
    refine ⟨fun w hw ↦ nodup_dfsList C₀ δ k w (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).1,
      (Finset.nodup_toList _).imp fun {w₁ w₂} hne ↦ ?_⟩
    rw [Function.onFun, List.disjoint_left]; intro z hz₁ hz₂
    exact hne ((mem_dfsList_anc C₀ δ k w₁ z hz₁).symm.trans (mem_dfsList_anc C₀ δ k w₂ z hz₂))

private lemma dfsList_infix_of_add {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) (k : ℕ) :
    ∀ d u, u ∈ netLevel C₀ δ k →
      dfsList C₀ δ k u <:+: dfsList C₀ δ (k + d) (netAnc C₀ δ k d u)
  | 0, _, _ => by simp [netAnc]
  | d + 1, u, hu => by
    classical
    have hmem : netAnc C₀ δ k d u ∈
        ((netLevel C₀ δ (k + d)).filter fun z ↦
          netParent C₀ δ (k + d) z = netAnc C₀ δ k (d + 1) u).toList := by
      rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨netAnc_mem C₀ δ hu d, rfl⟩
    exact (dfsList_infix_of_add C₀ δ k d u hu).trans
      (List.infix_flatMap_of_mem hmem (dfsList C₀ δ (k + d)))

private lemma dfsList_infix_of_le {X : Type*} [PseudoMetricSpace X]
    (C₀ : Finset X) (δ : ℝ) {k m : ℕ} (hkm : k ≤ m) {u root : X}
    (hu : u ∈ netLevel C₀ δ k) (hroot : netLevel C₀ δ m = {root}) :
    dfsList C₀ δ k u <:+: dfsList C₀ δ m root := by
  have hm : m = k + (m - k) := (Nat.add_sub_of_le hkm).symm
  have hanc_mem : netAnc C₀ δ k (m - k) u ∈ netLevel C₀ δ m := by
    simpa [← hm] using netAnc_mem C₀ δ hu (m - k)
  rw [hroot, Finset.mem_singleton] at hanc_mem
  have hinf := dfsList_infix_of_add C₀ δ k (m - k) u hu
  rwa [← hm, hanc_mem] at hinf

private noncomputable def netCell {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) (δ : ℝ) (k : ℕ) (u : X) : Finset X :=
  C₀.filter fun z ↦ netAnc C₀ δ 0 k z = u

private lemma dfsList_toFinset_eq_netCell {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) (δ : ℝ) {k : ℕ} {u : X} (hu : u ∈ netLevel C₀ δ k) :
    (dfsList C₀ δ k u).toFinset = netCell C₀ δ k u := by
  ext z; rw [List.mem_toFinset, mem_dfsList_iff C₀ δ k u hu, netCell, Finset.mem_filter]

private lemma netCell_top_eq_base {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) (δ : ℝ) {m : ℕ} {root : X} (hroot : netLevel C₀ δ m = {root}) :
    netCell C₀ δ m root = C₀ := by
  ext z; rw [netCell, Finset.mem_filter, and_iff_left_iff_imp]; intro hz
  have hmem : netAnc C₀ δ 0 m z ∈ netLevel C₀ δ m := by simpa using netAnc_mem C₀ δ (k := 0) hz m
  rwa [hroot, Finset.mem_singleton] at hmem

private noncomputable def pushStep {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) (δ s : ℝ) (k : ℕ) (w : X → ℝ) (z : X) : ℝ :=
  let u := netAnc C₀ δ 0 k z
  let S := ∑ q ∈ netCell C₀ δ k u, w q
  if (2 ^ k * δ) ^ s < S then w z * ((2 ^ k * δ) ^ s / S) else w z

private noncomputable def pushDown {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) (δ s : ℝ) : ℕ → X → ℝ
  | 0 => fun _ ↦ δ ^ s
  | j + 1 => pushStep C₀ δ s (j + 1) (pushDown C₀ δ s j)

private lemma pushDown_pos {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) {δ s : ℝ} (hδ : 0 < δ) : ∀ j z, 0 < pushDown C₀ δ s j z
  | 0, _ => Real.rpow_pos_of_pos hδ s
  | j + 1, z => by
    dsimp only [pushDown, pushStep]; split_ifs with hlt
    · have hpow : 0 < (2 ^ (j + 1) * δ) ^ s := Real.rpow_pos_of_pos (by positivity) s
      exact mul_pos (pushDown_pos C₀ hδ j z) (div_pos hpow (hpow.trans hlt))
    · exact pushDown_pos C₀ hδ j z

private lemma pushDown_succ_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) {δ s : ℝ} (hδ : 0 < δ) (j : ℕ) (z : X) :
    pushDown C₀ δ s (j + 1) z ≤ pushDown C₀ δ s j z := by
  dsimp only [pushDown, pushStep]; split_ifs with hlt
  · have hS : 0 < ∑ q ∈ netCell C₀ δ (j + 1) (netAnc C₀ δ 0 (j + 1) z), pushDown C₀ δ s j q :=
      lt_trans (Real.rpow_pos_of_pos (by positivity) s) hlt
    exact mul_le_of_le_one_right (pushDown_pos C₀ hδ j z).le ((div_le_one hS).mpr hlt.le)
  · exact le_rfl

private lemma pushDown_le_init {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) {δ s : ℝ} (hδ : 0 < δ) : ∀ j z, pushDown C₀ δ s j z ≤ δ ^ s
  | 0, _ => le_rfl
  | j + 1, z => (pushDown_succ_le C₀ hδ j z).trans (pushDown_le_init C₀ hδ j z)

private lemma pushDown_sum_cell_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) {δ s : ℝ} (hδ : 0 < δ) :
    ∀ j k, k ≤ j → ∀ u, ∑ q ∈ netCell C₀ δ k u, pushDown C₀ δ s j q ≤ (2 ^ k * δ) ^ s
  | 0, k, hk, u => by
    rcases Nat.eq_zero_of_le_zero hk with rfl
    by_cases hu : u ∈ C₀
    · have h0 : netCell C₀ δ 0 u = {u} := by
        ext q; simp only [netCell, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by subst h; exact ⟨hu, rfl⟩⟩
      rw [h0]; simp [pushDown]
    · have hemp : netCell C₀ δ 0 u = ∅ := by
        ext q; simp only [netCell, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hq, rfl⟩; exact hu hq
      rw [hemp]; simp [Real.rpow_nonneg hδ.le]
  | j + 1, k, hk, u => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · let S := ∑ q' ∈ netCell C₀ δ (j + 1) u, pushDown C₀ δ s j q'
      have hcongr : ∑ q ∈ netCell C₀ δ (j + 1) u, pushDown C₀ δ s (j + 1) q =
          ∑ q ∈ netCell C₀ δ (j + 1) u,
            if (2 ^ (j + 1) * δ) ^ s < S then pushDown C₀ δ s j q * ((2 ^ (j + 1) * δ) ^ s / S)
            else pushDown C₀ δ s j q := Finset.sum_congr rfl fun q hq ↦ by
        simp [pushDown, pushStep, (Finset.mem_filter.mp hq).2, S]
      rw [hcongr]
      by_cases hS : (2 ^ (j + 1) * δ) ^ s < S
      · simp only [hS, ↓reduceIte, ← Finset.sum_mul]
        rw [mul_div_cancel₀ _ (lt_trans (Real.rpow_pos_of_pos (by positivity) s) hS).ne']
      · simp only [hS, ↓reduceIte]; exact le_of_not_gt hS
    · exact (Finset.sum_le_sum fun q _ ↦ pushDown_succ_le C₀ hδ j q).trans
        (pushDown_sum_cell_le C₀ hδ j k (Nat.lt_succ_iff.mp hlt) u)

private lemma pushDown_exists_tight {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (C₀ : Finset X) {δ s : ℝ} (hδ : 0 < δ) :
    ∀ j, ∀ z ∈ C₀, ∃ k ≤ j,
      ∑ q ∈ netCell C₀ δ k (netAnc C₀ δ 0 k z), pushDown C₀ δ s j q = (2 ^ k * δ) ^ s
  | 0, z, hz => ⟨0, le_rfl, by
      have h0 : netCell C₀ δ 0 z = {z} := by
        ext q; simp only [netCell, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by subst h; exact ⟨hz, rfl⟩⟩
      change ∑ q ∈ netCell C₀ δ 0 z, pushDown C₀ δ s 0 q = (2 ^ 0 * δ) ^ s
      rw [h0]; simp [pushDown]⟩
  | j + 1, z, hz => by
    let v := netAnc C₀ δ 0 (j + 1) z
    let S := ∑ q ∈ netCell C₀ δ (j + 1) v, pushDown C₀ δ s j q
    by_cases hS : (2 ^ (j + 1) * δ) ^ s < S
    · refine ⟨j + 1, le_rfl, ?_⟩
      have hcongr : ∑ q ∈ netCell C₀ δ (j + 1) v, pushDown C₀ δ s (j + 1) q =
          ∑ q ∈ netCell C₀ δ (j + 1) v, pushDown C₀ δ s j q * ((2 ^ (j + 1) * δ) ^ s / S) :=
        Finset.sum_congr rfl fun q hq ↦ by
          simp [pushDown, pushStep, (Finset.mem_filter.mp hq).2, v, S, hS]
      rw [hcongr, ← Finset.sum_mul]
      exact mul_div_cancel₀ _ (lt_trans (Real.rpow_pos_of_pos (by positivity) s) hS).ne'
    · obtain ⟨k, hk, htight⟩ := pushDown_exists_tight C₀ hδ j z hz
      refine ⟨k, hk.trans (Nat.le_succ j), ?_⟩
      have hcongr : ∑ q ∈ netCell C₀ δ k (netAnc C₀ δ 0 k z), pushDown C₀ δ s (j + 1) q =
          ∑ q ∈ netCell C₀ δ k (netAnc C₀ δ 0 k z), pushDown C₀ δ s j q :=
        Finset.sum_congr rfl fun q hq ↦ by
          have hqv : netAnc C₀ δ 0 (j + 1) q = v := by
            rw [netAnc_comp_le C₀ δ (hk.trans (Nat.le_succ j)) q, (Finset.mem_filter.mp hq).2,
              ← netAnc_comp_le C₀ δ (hk.trans (Nat.le_succ j)) z]
          simp [pushDown, pushStep, hqv, v, S, hS]
      rwa [hcongr]

private lemma ediam_closedBall_le_ofReal {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) :=
  Metric.ediam_le fun a ha b hb ↦ by
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ((dist_triangle_right a b x).trans ?_)
    rw [Metric.mem_closedBall] at ha hb; linarith

private lemma hausdorffContent_le_of_pushDown {X : Type*} [MetricSpace X] [DecidableEq X]
    {A : Set X} {C₀ : Finset X} {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hcov : Metric.IsCover (Real.toNNReal δ) A (C₀ : Set X)) (m : ℕ) :
    (MeasureTheory.hausdorffContent s A).toReal ≤ 4 ^ s * ∑ z ∈ C₀, pushDown C₀ δ s m z := by
  let w := pushDown C₀ δ s m
  let tightLevels (z : X) : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦
    ∑ q ∈ netCell C₀ δ k (netAnc C₀ δ 0 k z), w q = (2 ^ k * δ) ^ s
  have htight_ne : ∀ z ∈ C₀, (tightLevels z).Nonempty := fun z hz ↦ by
    obtain ⟨k, hk, hsum⟩ := pushDown_exists_tight C₀ hδ m z hz
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hsum⟩⟩
  let kMax (z : X) : ℕ := if h : (tightLevels z).Nonempty then (tightLevels z).max' h else 0
  have hkMax_mem : ∀ z ∈ C₀, kMax z ∈ tightLevels z := fun z hz ↦ by
    dsimp only [kMax]; rw [dite_eq_left (htight_ne z hz)]; exact Finset.max'_mem _ _
  have hkMax_le : ∀ z ∈ C₀, ∀ k ∈ tightLevels z, k ≤ kMax z := fun z hz k hk ↦ by
    dsimp only [kMax]; rw [dite_eq_left (htight_ne z hz)]; exact Finset.le_max' _ k hk
  let ℱ : Finset (ℕ × X) := C₀.image fun z ↦ (kMax z, netAnc C₀ δ 0 (kMax z) z)
  have hℱ_tight : ∀ p ∈ ℱ, ∑ q ∈ netCell C₀ δ p.1 p.2, w q = (2 ^ p.1 * δ) ^ s := fun p hp ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp (hkMax_mem z hz)).2
  have hℱ_disj : (ℱ : Set (ℕ × X)).PairwiseDisjoint fun p ↦ netCell C₀ δ p.1 p.2 := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (netCell C₀ δ p₁.1 p₁.2) (netCell C₀ δ p₂.1 p₂.2)
    rw [Finset.disjoint_left]; intro q hq₁ hq₂
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hp₂
    have hq1_anc := (Finset.mem_filter.mp hq₁).2; have hq2_anc := (Finset.mem_filter.mp hq₂).2
    have hsame : ∀ a ∈ C₀, ∀ b ∈ C₀, netAnc C₀ δ 0 (kMax a) q = netAnc C₀ δ 0 (kMax a) a →
        netAnc C₀ δ 0 (kMax b) q = netAnc C₀ δ 0 (kMax b) b →
        kMax a ≤ kMax b → kMax a = kMax b := fun a ha b hb hqa hqb hle ↦ by
      have hanc_eq : netAnc C₀ δ 0 (kMax b) a = netAnc C₀ δ 0 (kMax b) b := by
        rw [netAnc_comp_le C₀ δ hle a, ← hqa, ← netAnc_comp_le C₀ δ hle q, hqb]
      exact le_antisymm hle (hkMax_le a ha (kMax b)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Finset.mem_range.mp (Finset.mem_filter.mp (hkMax_mem b hb)).1),
          by rw [hanc_eq]; exact (Finset.mem_filter.mp (hkMax_mem b hb)).2⟩))
    have hk_eq : kMax z₁ = kMax z₂ := by
      rcases le_total (kMax z₁) (kMax z₂) with h | h
      · exact hsame z₁ hz₁ z₂ hz₂ hq1_anc hq2_anc h
      · exact (hsame z₂ hz₂ z₁ hz₁ hq2_anc hq1_anc h).symm
    exact hne (Prod.ext hk_eq (by rw [← hq1_anc, hk_eq, hq2_anc]))
  have hbiUnion : ℱ.biUnion (fun p ↦ netCell C₀ δ p.1 p.2) = C₀ := by
    ext q; simp only [Finset.mem_biUnion, netCell, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hq, _⟩ ↦ hq,
      fun hq ↦ ⟨(kMax q, netAnc C₀ δ 0 (kMax q) q), Finset.mem_image_of_mem _ hq, hq, rfl⟩⟩
  have hsum_eq : ∑ z ∈ C₀, w z = ∑ p ∈ ℱ, (2 ^ p.1 * δ) ^ s := by
    rw [← hbiUnion, Finset.sum_biUnion hℱ_disj]; exact Finset.sum_congr rfl hℱ_tight
  have hA_cov : A ⊆ ⋃ p ∈ ℱ, Metric.closedBall p.2 (2 * (2 ^ p.1 * δ)) := fun a ha ↦ by
    obtain ⟨z, hz, haz⟩ := hcov ha
    have haz' : dist a z ≤ δ := by
      have hed : edist a z ≤ (Real.toNNReal δ : ℝ≥0∞) := haz
      rwa [edist_dist, ENNReal.coe_nnreal_eq, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _),
        Real.coe_toNNReal _ hδ.le] at hed
    refine mem_iUnion₂.mpr ⟨(kMax z, netAnc C₀ δ 0 (kMax z) z), Finset.mem_image_of_mem _ hz, ?_⟩
    dsimp only; rw [Metric.mem_closedBall]
    have hdz := dist_netAnc_le C₀ hδ.le (k := 0) hz (kMax z)
    simp only [zero_add, pow_one] at hdz
    have hpow : (2 : ℝ) ^ (kMax z + 1) = 2 * 2 ^ (kMax z) := pow_succ' 2 (kMax z)
    rw [hpow] at hdz
    exact (dist_triangle a z _).trans (by linarith)
  have hH_le : MeasureTheory.hausdorffContent s A ≤
      ENNReal.ofReal (4 ^ s * ∑ p ∈ ℱ, (2 ^ p.1 * δ) ^ s) := by
    refine (MeasureTheory.hausdorffContent_le_sum_finset s hA_cov).trans ?_
    have hterm : ∀ p ∈ ℱ,
        (⨆ _ : (Metric.closedBall p.2 (2 * (2 ^ p.1 * δ))).Nonempty,
          Metric.ediam (Metric.closedBall p.2 (2 * (2 ^ p.1 * δ))) ^ s) ≤
        ENNReal.ofReal (4 ^ s * (2 ^ p.1 * δ) ^ s) := fun p _ ↦ iSup_le fun _ ↦ by
      have hdiam : Metric.ediam (Metric.closedBall p.2 (2 * (2 ^ p.1 * δ))) ≤
          ENNReal.ofReal (4 * (2 ^ p.1 * δ)) :=
        (ediam_closedBall_le_ofReal p.2 (2 * (2 ^ p.1 * δ))).trans_eq (by congr 1; ring)
      refine (ENNReal.rpow_le_rpow hdiam hs).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, Real.mul_rpow (by positivity)
        (by positivity)]
    calc ∑ p ∈ ℱ, _ ≤ ∑ p ∈ ℱ, ENNReal.ofReal (4 ^ s * (2 ^ p.1 * δ) ^ s) :=
            Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (4 ^ s * ∑ p ∈ ℱ, (2 ^ p.1 * δ) ^ s) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum]
  rw [hsum_eq]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hH_le

private lemma exists_dyadic_level_btwn {δ r : ℝ} (_hδ : 0 < δ) {m : ℕ}
    (hdr : δ ≤ r) (hrm : r < 2 ^ m * δ) :
    ∃ l < m, 2 ^ l * δ ≤ r ∧ r < 2 ^ (l + 1) * δ := by
  have hm_pos : 0 < m := by
    by_contra hm0; obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm0; simp at hrm; linarith
  have hm1 : m - 1 + 1 = m := by omega
  have hex : ∃ k : ℕ, r < 2 ^ (k + 1) * δ := ⟨m - 1, by rwa [hm1]⟩
  let l := Nat.find hex
  have hl_lt : r < 2 ^ (l + 1) * δ := Nat.find_spec hex
  have hl_m : l < m := by
    by_contra hml; push Not at hml
    have hmin := Nat.find_min hex (lt_of_lt_of_le (Nat.sub_lt hm_pos zero_lt_one) hml)
    rw [hm1] at hmin; exact hmin hrm
  have hl_ge : 2 ^ l * δ ≤ r := by
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · simpa [hl0] using hdr
    · have hl1 : l - 1 + 1 = l := by omega
      have hmin := Nat.find_min hex (Nat.sub_lt hlpos zero_lt_one)
      push Not at hmin; rwa [hl1] at hmin
  exact ⟨l, hl_m, hl_ge, hl_lt⟩

private lemma hausdorffContent_closedBall_le {X : Type*} [MetricSpace X]
    (x₀ : X) (R : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    MeasureTheory.hausdorffContent s (Metric.closedBall x₀ R) ≤ (ENNReal.ofReal (2 * R)) ^ s := by
  refine (MeasureTheory.hausdorffContent_le_sum_finset s (I := ({0} : Finset ℕ))
    (U := fun _ ↦ Metric.closedBall x₀ R) (fun x hx ↦ mem_iUnion₂.mpr ⟨0, by simp, hx⟩)).trans ?_
  simp only [Finset.sum_singleton]
  exact iSup_le fun _ ↦ ENNReal.rpow_le_rpow (ediam_closedBall_le_ofReal x₀ R) hs

private lemma exists_netTree_rounding_subset {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {N : ℕ} (hN : Metric.IsDoublingWith N X) {δ : ℝ} (hδ : 0 < δ)
    (Pfin C₀ : Finset X) (hC₀_ne : C₀.Nonempty)
    (hC₀_sep : Metric.IsSeparated (Real.toNNReal δ : ℝ≥0∞) (C₀ : Set X))
    {m : ℕ} (hdiam : ∀ x ∈ C₀, ∀ y ∈ C₀, dist x y ≤ 2 ^ m * δ)
    (c₀ : X → X) (hc₀_mem : ∀ p ∈ Pfin, c₀ p ∈ C₀) (hc₀_dist : ∀ p ∈ Pfin, dist p (c₀ p) ≤ δ)
    (v : X → ℝ) (hv0 : ∀ p ∈ Pfin, 0 ≤ v p) (hv1 : ∀ p ∈ Pfin, v p ≤ 1) :
    ∃ P' : Finset X, P' ⊆ Pfin ∧ (P'.card : ℤ) = ⌊∑ p ∈ Pfin, v p⌋ ∧
      ∀ x : X, ∀ r : ℝ, δ ≤ r → r < 2 ^ m * δ →
        ∃ l < m, 2 ^ l * δ ≤ r ∧ r < 2 ^ (l + 1) * δ ∧
        ∃ ℱ : Finset X, ℱ.card ≤ N ^ 3 ∧ (∀ u ∈ ℱ, u ∈ netLevel C₀ δ l) ∧
          ((P'.filter fun p ↦ dist p x ≤ r).card : ℝ) ≤
            ∑ u ∈ ℱ, ((∑ p ∈ Pfin.filter fun p ↦ netAnc C₀ δ 0 l (c₀ p) = u, v p) + 1) ∧
          (∀ u ∈ ℱ, ∀ p ∈ Pfin, netAnc C₀ δ 0 l (c₀ p) = u → dist p x ≤ 5 * r) := by
  obtain ⟨root, _, hroot⟩ := netLevel_eq_singleton_of_diam_le hC₀_ne hδ hC₀_sep hdiam
  let fiber : X → List X := fun z ↦ (Pfin.filter fun p ↦ c₀ p = z).toList
  let L : List X := (dfsList C₀ δ m root).flatMap fiber
  have hL_C₀_nodup := nodup_dfsList C₀ δ m root (by rw [hroot]; simp)
  have hL_C₀_toFinset : (dfsList C₀ δ m root).toFinset = C₀ := by
    rw [dfsList_toFinset_eq_netCell C₀ δ (by rw [hroot]; simp), netCell_top_eq_base C₀ δ hroot]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ ↦ Finset.nodup_toList _, hL_C₀_nodup.imp fun {z₁ z₂} hne ↦ ?_⟩
    rw [Function.onFun, List.disjoint_left]; intro p hp₁ hp₂
    simp only [fiber, Finset.mem_toList, Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hL_toFinset : L.toFinset = Pfin := by
    ext p; simp only [L, List.mem_toFinset, List.mem_flatMap, fiber, Finset.mem_toList,
      Finset.mem_filter]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
      fun hp ↦ ⟨c₀ p, List.mem_toFinset.mp (by rw [hL_C₀_toFinset]; exact hc₀_mem p hp),
        hp, rfl⟩⟩
  have hL_sum : (L.map v).sum = ∑ p ∈ Pfin, v p := by
    rw [sum_map_eq_sum_toFinset v L hL_nodup, hL_toFinset]
  obtain ⟨P', hP'_sub_L, hP'_card, hP'_infix⟩ := exists_finset_prefixSum_rounding L hL_nodup v
    (fun p hp ↦ hv0 p (hL_toFinset ▸ List.mem_toFinset.mpr hp))
    (fun p hp ↦ hv1 p (hL_toFinset ▸ List.mem_toFinset.mpr hp))
  have hP'_sub : P' ⊆ Pfin := hL_toFinset ▸ hP'_sub_L
  refine ⟨P', hP'_sub, hL_sum ▸ hP'_card, fun x r hr hrm ↦ ?_⟩
  obtain ⟨l, hl_m, hl_ge, hl_lt⟩ := exists_dyadic_level_btwn hδ hr hrm
  refine ⟨l, hl_m, hl_ge, hl_lt, ?_⟩
  let sub : X → List X := fun u ↦ (dfsList C₀ δ l u).flatMap fiber
  have hsub_toFinset : ∀ u ∈ netLevel C₀ δ l,
      (sub u).toFinset = Pfin.filter fun p ↦ netAnc C₀ δ 0 l (c₀ p) = u := fun u hu ↦ by
    ext p; simp only [sub, List.mem_toFinset, List.mem_flatMap, fiber, Finset.mem_toList,
      Finset.mem_filter]
    exact ⟨fun ⟨z, hz, hp, hcz⟩ ↦ ⟨hp, hcz.symm ▸ ((mem_dfsList_iff C₀ δ l u hu z).mp hz).2⟩,
      fun ⟨hp, hanc⟩ ↦ ⟨c₀ p, (mem_dfsList_iff C₀ δ l u hu (c₀ p)).mpr ⟨hc₀_mem p hp, hanc⟩,
        hp, rfl⟩⟩
  have hsub_dist : ∀ u ∈ netLevel C₀ δ l, ∀ p ∈ Pfin,
      netAnc C₀ δ 0 l (c₀ p) = u → dist p u ≤ 2 * (2 ^ l * δ) := fun u _ p hp hanc ↦ by
    have hd2 := dist_netAnc_le C₀ hδ.le (k := 0) (hc₀_mem p hp) l
    rw [hanc] at hd2; simp only [zero_add, pow_one] at hd2
    rw [pow_succ'] at hd2
    exact (dist_triangle p (c₀ p) u).trans (by linarith [hc₀_dist p hp, hδ.le])
  let ℱ : Finset X := (netLevel C₀ δ l).filter fun u ↦
    ∃ p ∈ P', netAnc C₀ δ 0 l (c₀ p) = u ∧ dist p x ≤ r
  have hpowl : (2 : ℝ) ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
  have hrl_lt : r ≤ 2 * (2 ^ l * δ) := by rw [hpowl] at hl_lt; linarith
  have hrl_ge : 2 * (2 ^ l * δ) ≤ 2 * r := by linarith
  have hℱ_sub : (ℱ : Set X) ⊆ (netLevel C₀ δ l : Set X) ∩
      Metric.closedBall x (4 * (2 ^ l * δ)) := fun u hu ↦ by
    obtain ⟨hu_lvl, p, hpP', hanc, hpx⟩ := Finset.mem_filter.mp hu
    exact ⟨hu_lvl, Metric.mem_closedBall.mpr ((dist_triangle_left u x p).trans
      (by linarith [hsub_dist u hu_lvl p (hP'_sub hpP') hanc]))⟩
  have hℱ_card : ℱ.card ≤ N ^ 3 := by
    have hk3 : 2 * (4 * (2 ^ l * δ)) ≤ 2 ^ 3 * (Real.toNNReal (2 ^ l * δ) : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]; ring_nf; exact le_rfl
    have hbound := hN.ncard_inter_closedBall_le_of_isSeparated
      (Real.toNNReal_pos.mpr (by positivity)) (isSeparated_netLevel δ hC₀_sep l) x hk3
    have hfin := hN.finite_inter_closedBall_of_isSeparated
      (Real.toNNReal_pos.mpr (by positivity)) (isSeparated_netLevel δ hC₀_sep l) x
      (4 * (2 ^ l * δ))
    rw [← ncard_coe_finset ℱ]; exact (ncard_le_ncard hℱ_sub hfin).trans hbound
  have hcov_ball : (P'.filter fun p ↦ dist p x ≤ r) ⊆
      ℱ.biUnion fun u ↦ P' ∩ (sub u).toFinset := fun p hp ↦ by
    obtain ⟨hpP', hpx⟩ := Finset.mem_filter.mp hp
    have hu_lvl : netAnc C₀ δ 0 l (c₀ p) ∈ netLevel C₀ δ l := by
      simpa using netAnc_mem C₀ δ (k := 0) (hc₀_mem p (hP'_sub hpP')) l
    refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hu_lvl, p, hpP', rfl, hpx⟩,
      Finset.mem_inter.mpr ⟨hpP', ?_⟩⟩
    rw [hsub_toFinset _ hu_lvl, Finset.mem_filter]; exact ⟨hP'_sub hpP', rfl⟩
  have hcell_bound : ∀ u ∈ ℱ, ((P' ∩ (sub u).toFinset).card : ℝ) ≤
      (∑ p ∈ Pfin.filter fun p ↦ netAnc C₀ δ 0 l (c₀ p) = u, v p) + 1 := fun u hu ↦ by
    have hu_lvl := (Finset.mem_filter.mp hu).1
    have hinf : sub u <:+: L := (dfsList_infix_of_le C₀ δ hl_m.le hu_lvl hroot).flatMap fiber
    have hle_r : ((P' ∩ (sub u).toFinset).card : ℝ) ≤ (⌈((sub u).map v).sum⌉ : ℝ) := by
      exact_mod_cast (hP'_infix (sub u) hinf).2
    refine hle_r.trans ((Int.ceil_lt_add_one _).le.trans_eq ?_)
    rw [sum_map_eq_sum_toFinset v (sub u) (hL_nodup.sublist hinf.sublist), hsub_toFinset u hu_lvl]
  refine ⟨ℱ, hℱ_card, fun u hu ↦ (Finset.mem_filter.mp hu).1, ?_, fun u hu p hp hanc ↦ ?_⟩
  · calc ((P'.filter fun p ↦ dist p x ≤ r).card : ℝ)
        ≤ ((ℱ.biUnion fun u ↦ P' ∩ (sub u).toFinset).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcov_ball
      _ ≤ ∑ u ∈ ℱ, ((P' ∩ (sub u).toFinset).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum hcell_bound
  · obtain ⟨hu_lvl, q, hqP', hq_anc, hqx⟩ := Finset.mem_filter.mp hu
    have hpu : dist p u ≤ 2 * r := (hsub_dist u hu_lvl p hp hanc).trans hrl_ge
    have hqu : dist q u ≤ 2 * r := (hsub_dist u hu_lvl q (hP'_sub hqP') hq_anc).trans hrl_ge
    exact (dist_triangle p q x).trans (by linarith [dist_triangle_right p q u])

private lemma exists_isFrostmanFiniteSet_core {X : Type*} [MetricSpace X] {N : ℕ}
    (hN : Metric.IsDoublingWith N X) (x₀ : X) {R : ℝ} (_hR : 0 < R) {A : Set X}
    (hA : A ⊆ Metric.closedBall x₀ R) {s : ℝ} (hs : 0 ≤ s)
    (hH : 0 < MeasureTheory.hausdorffContent s A) {δ M₀ cap : ℝ} (hδ : 0 < δ)
    (hM₀ : 4 ≤ M₀) (hcap_pos : 0 < cap) (hδ_cap : δ ^ s ≤ cap)
    (hH_cap : (MeasureTheory.hausdorffContent s A).toReal ≤ M₀ ^ s * cap) :
    ∃ P : Set X, P.Finite ∧ P ⊆ A ∧ Metric.IsSeparated (Real.toNNReal δ) P ∧
      Metric.IsKatzTaoSet δ s (2 * (N : ℝ) ^ 3) P ∧
      Metric.IsFrostmanFiniteSet δ s
        (4 * (N : ℝ) ^ 3 * M₀ ^ s / (MeasureTheory.hausdorffContent s A).toReal) P ∧
      (MeasureTheory.hausdorffContent s A).toReal /
        (4 * (N : ℝ) ^ 3 * M₀ ^ s) * δ ^ (-s) ≤ (P.ncard : ℝ) ∧
      (P.ncard : ℝ) ≤ cap * δ ^ (-s) := by
  classical
  have hAne : A.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, MeasureTheory.hausdorffContent_empty]
      at hH; exact (lt_irrefl 0 hH).elim
  obtain ⟨a₀, ha₀⟩ := hAne; have : Nonempty X := ⟨a₀⟩; have hN1 : 1 ≤ N := hN.one_le_of_nonempty
  have hH_top : MeasureTheory.hausdorffContent s A ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top)
      ((MeasureTheory.hausdorffContent_mono s hA).trans (hausdorffContent_closedBall_le x₀ R hs))
  set H : ℝ := (MeasureTheory.hausdorffContent s A).toReal
  have hH_pos : 0 < H := ENNReal.toReal_pos hH.ne' hH_top
  obtain ⟨P₀, hP₀_fin, hP₀_sub, hP₀_sep, _, hP₀_cov⟩ := hN.exists_finite_maximal_isSeparated
    (Metric.isBounded_closedBall.subset hA) (Real.toNNReal_pos.mpr hδ)
  let C₀ : Finset X := hP₀_fin.toFinset
  have hC₀_coe : (C₀ : Set X) = P₀ := hP₀_fin.coe_toFinset
  have hC₀_ne : C₀.Nonempty := let ⟨z, hz, _⟩ := hP₀_cov ha₀; ⟨z, hP₀_fin.mem_toFinset.mpr hz⟩
  have hC₀_sep : Metric.IsSeparated (Real.toNNReal δ : ℝ≥0∞) (C₀ : Set X) := by rwa [hC₀_coe]
  obtain ⟨m, hm_lt⟩ := pow_unbounded_of_one_lt ((2 * R) / δ) one_lt_two
  have hm_rad : 2 * R ≤ 2 ^ m * δ := ((div_lt_iff₀ hδ).mp hm_lt).le
  have hdiam : ∀ x ∈ C₀, ∀ y ∈ C₀, dist x y ≤ 2 ^ m * δ := fun x hx y hy ↦
    (dist_triangle_right x y x₀).trans (by
      linarith [Metric.mem_closedBall.mp (hA (hP₀_sub (hC₀_coe ▸ Finset.mem_coe.mpr hx))),
        Metric.mem_closedBall.mp (hA (hP₀_sub (hC₀_coe ▸ Finset.mem_coe.mpr hy)))])
  let w_m := pushDown C₀ δ s m
  let W_m : ℝ := ∑ z ∈ C₀, w_m z
  have hW_m_pos : 0 < W_m := Finset.sum_pos (fun z _ ↦ pushDown_pos C₀ hδ m z) hC₀_ne
  have hH_Wm := hausdorffContent_le_of_pushDown hδ hs (hC₀_coe ▸ hP₀_cov) m
  have hM0s_pos : 0 < M₀ ^ s := Real.rpow_pos_of_pos (by linarith) s
  have hH_M0_Wm : H ≤ M₀ ^ s * W_m :=
    hH_Wm.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hM₀ hs) hW_m_pos.le)
  let w : X → ℝ := fun z ↦ if cap < W_m then w_m z * (cap / W_m) else w_m z
  have hw_pos : ∀ z, 0 < w z := fun z ↦ by
    dsimp only [w]; split_ifs
    · exact mul_pos (pushDown_pos C₀ hδ m z) (div_pos hcap_pos hW_m_pos)
    · exact pushDown_pos C₀ hδ m z
  have hw_le_wm : ∀ z, w z ≤ w_m z := fun z ↦ by
    dsimp only [w]; split_ifs with hlt
    · exact mul_le_of_le_one_right (pushDown_pos C₀ hδ m z).le ((div_le_one hW_m_pos).mpr hlt.le)
    · exact le_rfl
  let W : ℝ := ∑ z ∈ C₀, w z
  have hW_le_cap : W ≤ cap := by
    dsimp only [W, w]; split_ifs with hlt
    · rw [← Finset.sum_mul]; exact (mul_div_cancel₀ _ hW_m_pos.ne').le
    · exact le_of_not_gt hlt
  have hW_le_Wm : W ≤ W_m := Finset.sum_le_sum fun z _ ↦ hw_le_wm z
  have hWm_le_rm : W_m ≤ (2 ^ m * δ) ^ s := by
    obtain ⟨root, _, hroot⟩ := netLevel_eq_singleton_of_diam_le hC₀_ne hδ hC₀_sep hdiam
    simpa [netCell_top_eq_base C₀ δ hroot] using pushDown_sum_cell_le C₀ hδ m m le_rfl root
  have hH_W : H ≤ M₀ ^ s * W := by
    dsimp only [W, w]; split_ifs
    · rw [← Finset.sum_mul, mul_div_cancel₀ _ hW_m_pos.ne']; exact hH_cap
    · exact hH_M0_Wm
  let v : X → ℝ := fun z ↦ w z * δ ^ (-s)
  have hδs_pos : 0 < δ ^ s := Real.rpow_pos_of_pos hδ s
  have hδns_pos : 0 < δ ^ (-s) := Real.rpow_pos_of_pos hδ (-s)
  have hδ_mul : δ ^ s * δ ^ (-s) = 1 := by
    rw [Real.rpow_neg hδ.le, mul_inv_cancel₀ hδs_pos.ne']
  have hv0 : ∀ z, 0 ≤ v z := fun z ↦ mul_nonneg (hw_pos z).le hδns_pos.le
  have hv1 : ∀ z, v z ≤ 1 := fun z ↦
    (mul_le_mul_of_nonneg_right ((hw_le_wm z).trans (pushDown_le_init C₀ hδ m z))
      hδns_pos.le).trans_eq hδ_mul
  have hsum_v : ∑ z ∈ C₀, v z = W * δ ^ (-s) := (Finset.sum_mul C₀ w (δ ^ (-s))).symm
  have hN3_ge : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast Nat.one_le_pow 3 N hN1
  by_cases hsmall : ∑ z ∈ C₀, v z < 1
  · obtain ⟨z₀, hz₀⟩ := hC₀_ne
    have hW_lt : W * δ ^ (-s) < 1 := hsum_v ▸ hsmall
    have hH_lt : H * δ ^ (-s) ≤ M₀ ^ s := by
      have := mul_le_mul_of_nonneg_right hH_W hδns_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hW_lt.le hM0s_pos.le]
    have h1 : ∀ x r, (({z₀} ∩ Metric.closedBall x r).ncard : ℝ) ≤ 1 := fun x r ↦ by
      exact_mod_cast (ncard_le_ncard inter_subset_left (finite_singleton z₀)).trans_eq
        (ncard_singleton z₀)
    refine ⟨{z₀}, finite_singleton z₀, singleton_subset_iff.mpr (hP₀_sub (hC₀_coe ▸ hz₀)),
      Metric.IsSeparated.singleton, ⟨finite_singleton z₀, fun x r hr ↦ ?_⟩,
      ⟨finite_singleton z₀, fun x r hr ↦ ?_⟩, ?_, ?_⟩
    · have hrpow : 1 ≤ (r / δ) ^ s := Real.one_le_rpow ((one_le_div hδ).mpr hr) hs
      exact (h1 x r).trans (by nlinarith)
    · rw [ncard_singleton, Nat.cast_one, mul_one]
      have hδns_le : δ ^ (-s) ≤ M₀ ^ s / H := (le_div_iff₀ hH_pos).mpr (by linarith)
      have h_ub : 1 ≤ 4 * (N : ℝ) ^ 3 * M₀ ^ s / H * r ^ s := by
        calc (1 : ℝ) = δ ^ (-s) * δ ^ s := by rw [mul_comm, hδ_mul]
          _ ≤ (M₀ ^ s / H) * r ^ s :=
              mul_le_mul hδns_le (Real.rpow_le_rpow hδ.le hr hs) hδs_pos.le (by positivity)
          _ ≤ (4 * (N : ℝ) ^ 3 * M₀ ^ s / H) * r ^ s := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by nlinarith [hN3_ge, hM0s_pos]) hH_pos.le)
              (Real.rpow_nonneg (hδ.le.trans hr) s)
      exact (h1 x r).trans h_ub
    · rw [ncard_singleton, Nat.cast_one]
      calc H / (4 * (N : ℝ) ^ 3 * M₀ ^ s) * δ ^ (-s)
          ≤ H / M₀ ^ s * δ ^ (-s) := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hH_pos.le hM0s_pos (by nlinarith [hN3_ge, hM0s_pos]))
              hδns_pos.le
        _ = (H * δ ^ (-s)) / M₀ ^ s := by ring
        _ ≤ M₀ ^ s / M₀ ^ s := div_le_div_of_nonneg_right hH_lt hM0s_pos.le
        _ = 1 := div_self hM0s_pos.ne'
    · rw [ncard_singleton, Nat.cast_one]
      exact hδ_mul.symm.trans_le (mul_le_mul_of_nonneg_right hδ_cap hδns_pos.le)
  · push Not at hsmall
    obtain ⟨P_fin, hP_sub_C₀, hP_card, hP_round⟩ := exists_netTree_rounding_subset hN hδ C₀ C₀
      hC₀_ne hC₀_sep hdiam id (fun _ h ↦ h) (fun _ _ ↦ (dist_self _).le.trans hδ.le) v
      (fun z _ ↦ hv0 z) (fun z _ ↦ hv1 z)
    have hP_card_real : (P_fin.card : ℝ) = (⌊∑ z ∈ C₀, v z⌋ : ℝ) := by
      have : ((P_fin.card : ℤ) : ℝ) = ((⌊∑ z ∈ C₀, v z⌋ : ℤ) : ℝ) := congrArg Int.cast hP_card
      exact_mod_cast this
    have hP_ncard_real : ((P_fin : Set X).ncard : ℝ) = (P_fin.card : ℝ) := by
      exact_mod_cast ncard_coe_finset P_fin
    have hP_lb_H : H / (2 * M₀ ^ s) * δ ^ (-s) ≤ (P_fin.card : ℝ) := by
      have hfl : ∑ z ∈ C₀, v z / 2 ≤ (P_fin.card : ℝ) := by
        rw [hP_card_real]; rcases lt_or_ge (∑ z ∈ C₀, v z) 2 with h2 | h2
        · have hf1 : ⌊∑ z ∈ C₀, v z⌋ = 1 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; exact hsmall, by norm_num; exact h2⟩
          rw [hf1, ← Finset.sum_div]; norm_num; linarith
        · rw [← Finset.sum_div]; linarith [Int.sub_one_lt_floor (∑ z ∈ C₀, v z)]
      have hdiv : H / M₀ ^ s ≤ W := (div_le_iff₀ hM0s_pos).mpr (by linarith)
      calc H / (2 * M₀ ^ s) * δ ^ (-s) = (1 / 2 : ℝ) * ((H / M₀ ^ s) * δ ^ (-s)) := by ring
        _ ≤ (1 / 2 : ℝ) * (W * δ ^ (-s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hδns_pos.le) (by norm_num)
        _ = ∑ z ∈ C₀, v z / 2 := by rw [← Finset.sum_div, hsum_v]; ring
        _ ≤ (P_fin.card : ℝ) := hfl
    have hKT : Metric.IsKatzTaoSet δ s (2 * (N : ℝ) ^ 3) (P_fin : Set X) := by
      refine ⟨P_fin.finite_toSet, fun x r hr ↦ ?_⟩
      by_cases hrm : 2 ^ m * δ ≤ r
      · have h1 : (((P_fin : Set X) ∩ Metric.closedBall x r).ncard : ℝ) ≤ (P_fin.card : ℝ) := by
          rw [← ncard_coe_finset P_fin]
          exact_mod_cast ncard_le_ncard inter_subset_left P_fin.finite_toSet
        have h2 : (P_fin.card : ℝ) ≤ ∑ z ∈ C₀, v z := by rw [hP_card_real]; exact Int.floor_le _
        have h3 : ∑ z ∈ C₀, v z ≤ (r / δ) ^ s := by
          calc ∑ z ∈ C₀, v z = W * δ ^ (-s) := hsum_v
            _ ≤ W_m * δ ^ (-s) := mul_le_mul_of_nonneg_right hW_le_Wm hδns_pos.le
            _ ≤ (2 ^ m * δ) ^ s * δ ^ (-s) := mul_le_mul_of_nonneg_right hWm_le_rm hδns_pos.le
            _ = (2 ^ m * δ / δ) ^ s := by
                rw [Real.rpow_neg hδ.le, Real.div_rpow (by positivity) hδ.le, div_eq_mul_inv]
            _ ≤ (r / δ) ^ s :=
                Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hrm hδ.le) hs
        exact h1.trans (h2.trans (h3.trans (by
          nlinarith [Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hδ.le) s])))
      · push Not at hrm
        obtain ⟨l, hl_m, hl_ge, _, ℱ, hℱ_card, _, hball_sum, _⟩ := hP_round x r hr hrm
        have hcell_bound : ∀ u ∈ ℱ,
            ((∑ p ∈ C₀.filter fun p ↦ netAnc C₀ δ 0 l p = u, v p) + 1) ≤
              2 * (r / δ) ^ s := fun u _ ↦ by
          have hcell_w : ∑ z ∈ netCell C₀ δ l u, w z ≤ (2 ^ l * δ) ^ s :=
            (Finset.sum_le_sum fun z _ ↦ hw_le_wm z).trans
              (pushDown_sum_cell_le C₀ hδ m l hl_m.le u)
          have hsum_sub : (∑ p ∈ C₀.filter fun p ↦ netAnc C₀ δ 0 l p = u, v p) ≤
              (2 ^ l : ℝ) ^ s := by
            change ∑ z ∈ netCell C₀ δ l u, w z * δ ^ (-s) ≤ _; rw [← Finset.sum_mul]
            calc (∑ z ∈ netCell C₀ δ l u, w z) * δ ^ (-s)
                ≤ (2 ^ l * δ) ^ s * δ ^ (-s) := mul_le_mul_of_nonneg_right hcell_w hδns_pos.le
              _ = (2 ^ l : ℝ) ^ s := by
                  rw [Real.mul_rpow (by positivity) hδ.le, mul_assoc, hδ_mul, mul_one]
          have h1_le : (1 : ℝ) ≤ (2 ^ l : ℝ) ^ s :=
            Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow l 2 (by norm_num)) hs
          have h2l_le : (2 ^ l : ℝ) ^ s ≤ (r / δ) ^ s :=
            Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hδ).mpr hl_ge) hs
          linarith
        have hncard_eq : ((P_fin : Set X) ∩ Metric.closedBall x r).ncard =
            (P_fin.filter fun p ↦ dist p x ≤ r).card := by
          rw [← ncard_coe_finset (P_fin.filter fun p ↦ dist p x ≤ r)]
          exact congrArg Set.ncard (by ext p; simp [Metric.mem_closedBall])
        rw [hncard_eq]
        calc ((P_fin.filter fun p ↦ dist p x ≤ r).card : ℝ) ≤ _ := hball_sum
          _ ≤ ∑ _u ∈ ℱ, 2 * (r / δ) ^ s := Finset.sum_le_sum hcell_bound
          _ = (ℱ.card : ℝ) * (2 * (r / δ) ^ s) := by simp
          _ ≤ (N : ℝ) ^ 3 * (2 * (r / δ) ^ s) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast hℱ_card)
              (mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hδ.le) s))
          _ = 2 * (N : ℝ) ^ 3 * (r / δ) ^ s := by ring
    refine ⟨(P_fin : Set X), P_fin.finite_toSet,
      fun x hx ↦ hP₀_sub (hC₀_coe ▸ hP_sub_C₀ hx), hP₀_sep.subset (hC₀_coe ▸ hP_sub_C₀),
      hKT, ?_, ?_, ?_⟩
    · have hFrost := hKT.isFrostmanFiniteSet hδ (by positivity) (by positivity)
        (hP_ncard_real ▸ hP_lb_H)
      have hconst : 2 * (N : ℝ) ^ 3 / (H / (2 * M₀ ^ s) * δ ^ (-s) * δ ^ s) =
          4 * (N : ℝ) ^ 3 * M₀ ^ s / H := by
        rw [mul_assoc (H / (2 * M₀ ^ s)), mul_comm (δ ^ (-s)) (δ ^ s), hδ_mul, mul_one]
        field_simp [hH_pos.ne', hM0s_pos.ne']; ring
      exact hconst ▸ hFrost
    · rw [hP_ncard_real]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hH_pos.le (by positivity)
        (by nlinarith [hN3_ge, hM0s_pos])) hδns_pos.le).trans hP_lb_H
    · rw [hP_ncard_real, hP_card_real]
      exact (Int.floor_le _).trans (hsum_v.symm ▸ mul_le_mul_of_nonneg_right hW_le_cap hδns_pos.le)

end NetTreeAndRounding

/-! ### Orponen Discretized Frostman Extraction -/

namespace MeasureTheory

/-- **Orponen Discretized Frostman Extraction** in a doubling metric space: if `A` lies in
`closedBall x₀ R` (`0 < R`), `0 ≤ s`, `0 < hausdorffContent s A`, and `0 < δ ≤ R`, then there
exists a finite `δ`-separated subset `P ⊆ A` that is both a Katz--Tao `(δ, s, 2 N^3)`-set and
a discretized Frostman `(δ, s, 4 N^3 4^s / (hausdorffContent s A).toReal)`-set, with cardinality
`(hausdorffContent s A).toReal / (4 N^3 4^s) * δ ^ (-s) ≤ #P ≤ (R / δ) ^ s`. -/
theorem exists_isFrostmanFiniteSet_of_hausdorffContent_pos {X : Type*} [MetricSpace X]
    {N : ℕ} (hN : Metric.IsDoublingWith N X) (x₀ : X) {R : ℝ} (hR : 0 < R)
    {A : Set X} (hA : A ⊆ Metric.closedBall x₀ R) {s : ℝ} (hs : 0 ≤ s)
    (hH : 0 < hausdorffContent s A) {δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∃ P : Set X, P.Finite ∧ P ⊆ A ∧
      Metric.IsSeparated (Real.toNNReal δ) P ∧
      Metric.IsKatzTaoSet δ s (2 * (N : ℝ) ^ 3) P ∧
      Metric.IsFrostmanFiniteSet δ s
        (4 * (N : ℝ) ^ 3 * (4 : ℝ) ^ s / (hausdorffContent s A).toReal) P ∧
      (hausdorffContent s A).toReal /
        (4 * (N : ℝ) ^ 3 * (4 : ℝ) ^ s) * δ ^ (-s) ≤ (P.ncard : ℝ) ∧
      (P.ncard : ℝ) ≤ (R / δ) ^ s := by
  have hH_ub : (hausdorffContent s A).toReal ≤ (4 : ℝ) ^ s * R ^ s := by
    have h1 := (hausdorffContent_mono s hA).trans (hausdorffContent_closedBall_le x₀ R hs)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs] at h1
    have h2 : (hausdorffContent s A).toReal ≤ (2 * R) ^ s :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    exact (h2.trans (Real.rpow_le_rpow (by positivity) (by linarith) hs)).trans_eq
      (Real.mul_rpow (by norm_num) hR.le)
  obtain ⟨P, hP_fin, hP_sub, hP_sep, hKT, hFrost, hlb, hub⟩ :=
    exists_isFrostmanFiniteSet_core hN x₀ hR hA hs hH hδ le_rfl (Real.rpow_pos_of_pos hR s)
      (Real.rpow_le_rpow hδ.le hδR hs) hH_ub
  refine ⟨P, hP_fin, hP_sub, hP_sep, hKT, hFrost, hlb, ?_⟩
  rwa [Real.div_rpow hR.le hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le]

/-- **Unit-Scale Orponen Discretized Frostman Extraction**: for `0 < δ ≤ 1` and bounded
`A ⊆ closedBall x₀ R` (`0 < R`), the extracted `δ`-separated Frostman set satisfies
`#P ≤ δ ^ (-s)` with explicit constant `C₀ = 4 N^3 (max 4 (2 R)) ^ s` (which simplifies to
`4 N^3 4^s` whenever `R ≤ 2`). -/
theorem exists_isFrostmanFiniteSet_of_hausdorffContent_pos_of_le_one {X : Type*} [MetricSpace X]
    {N : ℕ} (hN : Metric.IsDoublingWith N X) (x₀ : X) {R : ℝ} (hR : 0 < R)
    {A : Set X} (hA : A ⊆ Metric.closedBall x₀ R) {s : ℝ} (hs : 0 ≤ s)
    (hH : 0 < hausdorffContent s A) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ P : Set X, P.Finite ∧ P ⊆ A ∧
      Metric.IsSeparated (Real.toNNReal δ) P ∧
      Metric.IsKatzTaoSet δ s (2 * (N : ℝ) ^ 3) P ∧
      Metric.IsFrostmanFiniteSet δ s
        (4 * (N : ℝ) ^ 3 * (max 4 (2 * R)) ^ s / (hausdorffContent s A).toReal) P ∧
      (hausdorffContent s A).toReal /
        (4 * (N : ℝ) ^ 3 * (max 4 (2 * R)) ^ s) * δ ^ (-s) ≤ (P.ncard : ℝ) ∧
      (P.ncard : ℝ) ≤ δ ^ (-s) := by
  have hH_ub : (hausdorffContent s A).toReal ≤ (max 4 (2 * R)) ^ s * 1 := by
    have h1 := (hausdorffContent_mono s hA).trans (hausdorffContent_closedBall_le x₀ R hs)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs] at h1
    have h2 : (hausdorffContent s A).toReal ≤ (2 * R) ^ s :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    rw [mul_one]
    exact h2.trans (Real.rpow_le_rpow (by positivity) (le_max_right 4 (2 * R)) hs)
  obtain ⟨P, hP_fin, hP_sub, hP_sep, hKT, hFrost, hlb, hub⟩ :=
    exists_isFrostmanFiniteSet_core hN x₀ hR hA hs hH hδ (le_max_left 4 (2 * R)) zero_lt_one
      (Real.rpow_le_one hδ.le hδ1 hs) hH_ub
  exact ⟨P, hP_fin, hP_sub, hP_sep, hKT, hFrost, hlb, by simpa using hub⟩

/-- Lower-bounded content corollary of Orponen's extraction: if
`0 < κ ≤ (hausdorffContent s A).toReal` and `0 < δ ≤ R`, then `A` admits a finite `δ`-separated
discretized Frostman `(δ, s, 4 N^3 4^s / κ)`-subset `P` with
`κ / (4 N^3 4^s) * δ ^ (-s) ≤ #P ≤ (R / δ) ^ s`. -/
theorem exists_isFrostmanFiniteSet_of_le_hausdorffContent {X : Type*} [MetricSpace X]
    {N : ℕ} (hN : Metric.IsDoublingWith N X) (x₀ : X) {R : ℝ} (hR : 0 < R)
    {A : Set X} (hA : A ⊆ Metric.closedBall x₀ R) {s : ℝ} (hs : 0 ≤ s)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ (hausdorffContent s A).toReal)
    {δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∃ P : Set X, P.Finite ∧ P ⊆ A ∧
      Metric.IsSeparated (Real.toNNReal δ) P ∧
      Metric.IsKatzTaoSet δ s (2 * (N : ℝ) ^ 3) P ∧
      Metric.IsFrostmanFiniteSet δ s (4 * (N : ℝ) ^ 3 * (4 : ℝ) ^ s / κ) P ∧
      κ / (4 * (N : ℝ) ^ 3 * (4 : ℝ) ^ s) * δ ^ (-s) ≤ (P.ncard : ℝ) ∧
      (P.ncard : ℝ) ≤ (R / δ) ^ s := by
  have hH : 0 < hausdorffContent s A := by
    by_contra h0
    have h0' : hausdorffContent s A = 0 := le_antisymm (not_lt.mp h0) bot_le
    rw [h0', ENNReal.toReal_zero] at hκ; linarith
  obtain ⟨P, hP_fin, hP_sub, hP_sep, hKT, hFrost, hlb, hub⟩ :=
    exists_isFrostmanFiniteSet_of_hausdorffContent_pos hN x₀ hR hA hs hH hδ hδR
  refine ⟨P, hP_fin, hP_sub, hP_sep, hKT, hFrost.mono_const hδ.le ?_, ?_, hub⟩
  · exact div_le_div_of_nonneg_left (by positivity) hκ0 hκ
  · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκ (by positivity))
      (Real.rpow_nonneg hδ.le (-s))).trans hlb

end MeasureTheory

/-! ### Uniform Thinning of Discretized Frostman Sets -/

namespace Metric

/-- **Uniform Thinning Theorem**: in a doubling pseudometric space `IsDoublingWith N X`, any
discretized Frostman `(δ, s, C)`-set `P` with `0 < δ`, `0 ≤ s`, and `0 < M ≤ #P` admits a
subset `P' ⊆ P` of exact cardinality `#P' = M` that is a discretized Frostman
`(δ, s, 5^s C + N^3 / (M δ^s))`-set. -/
theorem IsFrostmanFiniteSet.exists_subset_card_eq {X : Type*} [PseudoMetricSpace X]
    {N : ℕ} (hN : IsDoublingWith N X) {δ s C : ℝ} {P : Set X}
    (hP : IsFrostmanFiniteSet δ s C P) (hδ : 0 < δ) (hs : 0 ≤ s) {M : ℕ}
    (hM0 : 0 < M) (hMP : M ≤ P.ncard) :
    ∃ P' ⊆ P, P'.ncard = M ∧
      IsFrostmanFiniteSet δ s (5 ^ s * C + (N : ℝ) ^ 3 / ((M : ℝ) * δ ^ s)) P' := by
  classical
  let Pfin : Finset X := hP.finite.toFinset
  have hP_coe : (Pfin : Set X) = P := hP.finite.coe_toFinset
  have hP_card_eq : Pfin.card = P.ncard := by rw [← ncard_coe_finset Pfin, hP_coe]
  have hP_ne : P.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x₀, hx₀⟩ := Finset.coe_nonempty.mp (by rwa [hP_coe])
  have : Nonempty X := ⟨x₀⟩
  let C₀ : Finset X := maxSepFinset Pfin (Real.toNNReal δ)
  have hC₀_sub : C₀ ⊆ Pfin := (maxSepFinset_spec Pfin (Real.toNNReal δ)).1
  have hC₀_sep : IsSeparated (Real.toNNReal δ : ℝ≥0∞) (C₀ : Set X) :=
    (maxSepFinset_spec Pfin (Real.toNNReal δ)).2.1
  have hC₀_cov := isCover_maxSepFinset Pfin (Real.toNNReal δ)
  have hC₀_ne : C₀.Nonempty := let ⟨z, hz, _⟩ := hC₀_cov hx₀; ⟨z, hz⟩
  let R : ℝ := max δ (diam P)
  obtain ⟨m, hm_lt⟩ := pow_unbounded_of_one_lt ((2 * R) / δ) one_lt_two
  have hm_R : R ≤ 2 ^ m * δ := by
    have : 2 * R ≤ 2 ^ m * δ := ((div_lt_iff₀ hδ).mp hm_lt).le
    have hR_pos : 0 < R := lt_of_lt_of_le hδ (le_max_left _ _)
    linarith
  have hdiam_C₀ : ∀ x ∈ C₀, ∀ y ∈ C₀, dist x y ≤ 2 ^ m * δ := fun x hx y hy ↦
    (dist_le_diam_of_mem hP.finite.isBounded (hP_coe ▸ hC₀_sub hx)
      (hP_coe ▸ hC₀_sub hy)).trans ((le_max_right δ _).trans hm_R)
  let c₀ : X → X := fun p ↦ if hp : p ∈ Pfin then (hC₀_cov hp).choose else x₀
  have hc₀_mem : ∀ p ∈ Pfin, c₀ p ∈ C₀ := fun p hp ↦ by
    dsimp only [c₀]; split_ifs; exact (hC₀_cov hp).choose_spec.1
  have hc₀_dist : ∀ p ∈ Pfin, dist p (c₀ p) ≤ δ := fun p hp ↦ by
    have hed : edist p (c₀ p) ≤ (Real.toNNReal δ : ℝ≥0∞) := by
      dsimp only [c₀]; rw [dite_eq_left hp]; exact (hC₀_cov hp).choose_spec.2
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
    exact ((ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)).mp hed).trans_eq
      (Real.coe_toNNReal _ hδ.le)
  let v : X → ℝ := fun _ ↦ (M : ℝ) / (P.ncard : ℝ)
  have hv0 : ∀ p ∈ Pfin, 0 ≤ v p := fun _ _ ↦ by positivity
  have hv1 : ∀ p ∈ Pfin, v p ≤ 1 := fun _ _ ↦
    (div_le_one (by exact_mod_cast (show 0 < P.ncard by omega))).mpr (by exact_mod_cast hMP)
  obtain ⟨P'_fin, hP'_sub, hP'_card, hP'_round⟩ := exists_netTree_rounding_subset hN hδ Pfin C₀
    hC₀_ne hC₀_sep hdiam_C₀ c₀ hc₀_mem hc₀_dist v hv0 hv1
  have hP'_sum : ∑ p ∈ Pfin, v p = (M : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hP_card_eq,
      mul_div_cancel₀ _ (by exact_mod_cast (show P.ncard ≠ 0 by omega))]
  have hP'_card_eq : P'_fin.card = M :=
    Int.ofNat.inj (hP'_card.trans (by rw [hP'_sum, Int.floor_natCast]; rfl))
  refine ⟨(P'_fin : Set X), fun x hx ↦ hP_coe ▸ hP'_sub hx, ?_, P'_fin.finite_toSet, ?_⟩
  · rw [ncard_coe_finset, hP'_card_eq]
  · intro x r hr; rw [ncard_coe_finset, hP'_card_eq]
    by_cases hrm : 2 ^ m * δ ≤ r
    · have hP_in_ball : P ⊆ closedBall x₀ r := fun y hy ↦
        mem_closedBall.mpr ((dist_le_diam_of_mem hP.finite.isBounded hy (hP_coe ▸ hx₀)).trans
          ((le_max_right δ _).trans (hm_R.trans hrm)))
      have h1 : (P.ncard : ℝ) ≤ C * r ^ s * (P.ncard : ℝ) := by
        have h' := hP.ncard_inter_closedBall_le x₀ ((le_mul_of_one_le_left hδ.le
          (by exact_mod_cast Nat.one_le_pow m 2 (by norm_num))).trans hrm)
        rwa [inter_eq_left.mpr hP_in_ball] at h'
      have h1_le : 1 ≤ C * r ^ s := by
        have hPpos : (0 : ℝ) < (P.ncard : ℝ) := by exact_mod_cast (show 0 < P.ncard by omega)
        nlinarith
      have hC_pos : 0 < C := pos_of_mul_pos_left (zero_lt_one.trans_le h1_le)
        (Real.rpow_pos_of_pos (hδ.trans_le hr) s).le
      have hcard_le : (((P'_fin : Set X) ∩ closedBall x r).ncard : ℝ) ≤ (M : ℝ) := by
        rw [← hP'_card_eq, ← ncard_coe_finset P'_fin]
        exact_mod_cast ncard_le_ncard inter_subset_left P'_fin.finite_toSet
      have h5 : 1 ≤ (5 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs
      have hC_le : C * r ^ s ≤ (5 ^ s * C + (N : ℝ) ^ 3 / ((M : ℝ) * δ ^ s)) * r ^ s :=
        mul_le_mul_of_nonneg_right
          (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ 3 / ((M : ℝ) * δ ^ s) by positivity])
          (Real.rpow_nonneg (hδ.le.trans hr) s)
      exact hcard_le.trans ((le_mul_of_one_le_left (Nat.cast_nonneg M) h1_le).trans
        (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg M)))
    · push Not at hrm
      obtain ⟨l, _, _, _, ℱ, hℱ_card, _, hball_sum, hcell_in⟩ := hP'_round x r hr hrm
      let cell : X → Finset X := fun u ↦ Pfin.filter fun p ↦ netAnc C₀ δ 0 l (c₀ p) = u
      have hsub_disj : (ℱ : Set X).PairwiseDisjoint cell := fun u₁ _ u₂ _ hne ↦
        Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      have hsub_in_5r : (ℱ.biUnion cell : Set X) ⊆ P ∩ closedBall x (5 * r) := fun q hq ↦ by
        rw [Finset.mem_coe, Finset.mem_biUnion] at hq
        rcases hq with ⟨u, hu, hqu⟩; obtain ⟨hqPfin, hanc⟩ := Finset.mem_filter.mp hqu
        exact ⟨hP_coe ▸ hqPfin, mem_closedBall.mpr (hcell_in u hu q hqPfin hanc)⟩
      have hsum_cells : ∑ u ∈ ℱ, ((cell u).card : ℝ) ≤ 5 ^ s * C * r ^ s * (P.ncard : ℝ) := by
        have hnc_le : ((ℱ.biUnion cell).card : ℝ) ≤ ((P ∩ closedBall x (5 * r)).ncard : ℝ) := by
          rw [← ncard_coe_finset]
          exact_mod_cast ncard_le_ncard hsub_in_5r (hP.finite.subset inter_subset_left)
        calc ∑ u ∈ ℱ, ((cell u).card : ℝ) = ((ℱ.biUnion cell).card : ℝ) := by
              exact_mod_cast (Finset.card_biUnion hsub_disj).symm
          _ ≤ ((P ∩ closedBall x (5 * r)).ncard : ℝ) := hnc_le
          _ ≤ C * (5 * r) ^ s * (P.ncard : ℝ) := hP.ncard_inter_closedBall_le x (by linarith)
          _ = 5 ^ s * C * r ^ s * (P.ncard : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (hδ.le.trans hr)]; ring
      have hℱ_bound : (ℱ.card : ℝ) ≤ ((N : ℝ) ^ 3 / ((M : ℝ) * δ ^ s)) * r ^ s * (M : ℝ) := by
        have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
        have hδs_ne : δ ^ s ≠ 0 := (Real.rpow_pos_of_pos hδ s).ne'
        have h1_le : (1 : ℝ) ≤ r ^ s / δ ^ s :=
          (Real.div_rpow (hδ.le.trans hr) hδ.le s).symm ▸
            Real.one_le_rpow ((one_le_div hδ).mpr hr) hs
        calc (ℱ.card : ℝ) ≤ (N : ℝ) ^ 3 * (r ^ s / δ ^ s) :=
              (show (ℱ.card : ℝ) ≤ (N : ℝ) ^ 3 by exact_mod_cast hℱ_card).trans
                (le_mul_of_one_le_right (by positivity) h1_le)
          _ = ((N : ℝ) ^ 3 / ((M : ℝ) * δ ^ s)) * r ^ s * (M : ℝ) := by field_simp [hM_ne, hδs_ne]
      have hncard_eq : (((P'_fin : Set X) ∩ closedBall x r).ncard : ℝ) =
          ((P'_fin.filter fun p ↦ dist p x ≤ r).card : ℝ) := by
        rw [← ncard_coe_finset (P'_fin.filter fun p ↦ dist p x ≤ r)]
        exact congrArg (fun S : Set X ↦ (S.ncard : ℝ)) (by ext p; simp [Metric.mem_closedBall])
      have hsum_split : ∑ u ∈ ℱ, ((∑ _p ∈ cell u, (M : ℝ) / (P.ncard : ℝ)) + 1) =
          ((M : ℝ) / (P.ncard : ℝ)) * (∑ u ∈ ℱ, ((cell u).card : ℝ)) + (ℱ.card : ℝ) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
      rw [hncard_eq]
      calc ((P'_fin.filter fun p ↦ dist p x ≤ r).card : ℝ)
          ≤ ∑ u ∈ ℱ, ((∑ _p ∈ cell u, (M : ℝ) / (P.ncard : ℝ)) + 1) := hball_sum
        _ = ((M : ℝ) / (P.ncard : ℝ)) * (∑ u ∈ ℱ, ((cell u).card : ℝ)) + (ℱ.card : ℝ) :=
            hsum_split
        _ ≤ ((M : ℝ) / (P.ncard : ℝ)) * (5 ^ s * C * r ^ s * (P.ncard : ℝ)) +
              ((N : ℝ) ^ 3 / ((M : ℝ) * δ ^ s)) * r ^ s * (M : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hsum_cells (by positivity)) hℱ_bound
        _ = (5 ^ s * C + (N : ℝ) ^ 3 / ((M : ℝ) * δ ^ s)) * r ^ s * (M : ℝ) := by
            have hPne : (P.ncard : ℝ) ≠ 0 := by exact_mod_cast (show P.ncard ≠ 0 by omega)
            field_simp [hPne]

/-- Regime `1 ≤ M δ^s` of uniform thinning: when the target cardinality satisfies
`1 ≤ (M : ℝ) * δ ^ s`, the thinned subset `P' ⊆ P` with `#P' = M` is a discretized Frostman
`(δ, s, 5^s C + N^3)`-set with constant independent of `δ` and `M`. -/
theorem IsFrostmanFiniteSet.exists_subset_card_eq_of_one_le {X : Type*} [PseudoMetricSpace X]
    {N : ℕ} (hN : IsDoublingWith N X) {δ s C : ℝ} {P : Set X}
    (hP : IsFrostmanFiniteSet δ s C P) (hδ : 0 < δ) (hs : 0 ≤ s) {M : ℕ}
    (hM0 : 0 < M) (hMP : M ≤ P.ncard) (hMδ : (1 : ℝ) ≤ (M : ℝ) * δ ^ s) :
    ∃ P' ⊆ P, P'.ncard = M ∧ IsFrostmanFiniteSet δ s (5 ^ s * C + (N : ℝ) ^ 3) P' := by
  obtain ⟨P', hP'P, hcard, hFrost⟩ := hP.exists_subset_card_eq hN hδ hs hM0 hMP
  exact ⟨P', hP'P, hcard, hFrost.mono_const hδ.le
    (by linarith [div_le_self (show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity) hMδ])⟩

end Metric

/-! ### Euclidean Specializations and Nontrivial Positive and Negative Witnesses -/

namespace MeasureTheory

/-- For any `s > 0` and any point `x` in an extended metric space, `{x}` has zero
`s`-dimensional Hausdorff content. -/
theorem hausdorffContent_singleton_of_pos {X : Type*} [EMetricSpace X] {s : ℝ}
    (hs : 0 < s) (x : X) : hausdorffContent s ({x} : Set X) = 0 := nonpos_iff_eq_zero.mp <| by
  simpa [ENNReal.zero_rpow_of_pos hs] using hausdorffContent_le_sum_finset s
    (I := ({0} : Finset ℕ)) (U := fun _ ↦ ({x} : Set X))
    (fun y hy ↦ mem_iUnion₂.mpr ⟨0, by simp, hy⟩)

private lemma volume_le_ediam_real (U : Set ℝ) :
    MeasureTheory.volume U ≤ ⨆ _ : U.Nonempty, Metric.ediam U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [iSup_pos hne]
    by_cases htop : Metric.ediam U = ⊤
    · rw [htop]; exact le_top
    · have hbdd : Bornology.IsBounded U := Metric.isBounded_iff_ediam_ne_top.mpr htop
      have hsub : U ⊆ Icc (sInf U) (sSup U) := fun x hx ↦
        ⟨csInf_le hbdd.bddBelow hx, le_csSup hbdd.bddAbove hx⟩
      have hle_diam : sSup U - sInf U ≤ Metric.diam U := by
        have h1 : ∀ x ∈ U, sSup U - Metric.diam U ≤ x := fun x hx ↦ by
          have h2 : sSup U ≤ x + Metric.diam U := csSup_le hne fun y hy ↦ by
            have hd := Metric.dist_le_diam_of_mem hbdd hy hx
            rw [Real.dist_eq] at hd; linarith [(abs_le.mp hd).2]
          linarith
        linarith [le_csInf hne h1]
      calc MeasureTheory.volume U
          ≤ MeasureTheory.volume (Icc (sInf U) (sSup U)) := measure_mono hsub
        _ = ENNReal.ofReal (sSup U - sInf U) := Real.volume_Icc
        _ ≤ ENNReal.ofReal (Metric.diam U) := ENNReal.ofReal_le_ofReal hle_diam
        _ = Metric.ediam U := by rw [Metric.diam, ENNReal.ofReal_toReal htop]

/-- On `ℝ`, the `1`-dimensional Hausdorff content of `Icc a b` is at least
`ENNReal.ofReal (b - a)`. -/
theorem ofReal_le_hausdorffContent_one_Icc (a b : ℝ) :
    ENNReal.ofReal (b - a) ≤ hausdorffContent 1 (Icc a b) := by
  rw [← Real.volume_Icc, hausdorffContent_def]
  refine le_iInf₂ fun t ht ↦ ?_
  calc MeasureTheory.volume (Icc a b)
      ≤ MeasureTheory.volume (⋃ n, t n) := measure_mono ht
    _ ≤ ∑' n, MeasureTheory.volume (t n) := measure_iUnion_le t
    _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ) :=
        tsum_le_tsum fun n ↦ by simpa using volume_le_ediam_real (t n)

/-- **Euclidean Orponen Discretized Frostman Extraction**: on `EuclideanSpace ℝ (Fin d)`, there
exists `C₀ > 0` depending only on `(d, s)` such that every bounded subset `A ⊆ closedBall x₀ R`
(`0 < R`) with `0 < hausdorffContent s A` (`0 ≤ s`) and every scale `0 < δ ≤ R` admits a finite
`δ`-separated Frostman `(δ, s, C₀ / (hausdorffContent s A).toReal)`-subset `P ⊆ A` with
`(hausdorffContent s A).toReal / C₀ * δ ^ (-s) ≤ #P ≤ (R / δ) ^ s`. -/
theorem exists_isFrostmanFiniteSet_euclidean_of_hausdorffContent_pos (d : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A ⊆ Metric.closedBall x₀ R)
    {s : ℝ} (hs : 0 ≤ s) (hH : 0 < hausdorffContent s A) {δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∃ C₀ > 0, ∃ P : Set (EuclideanSpace ℝ (Fin d)), P.Finite ∧ P ⊆ A ∧
      Metric.IsSeparated (Real.toNNReal δ) P ∧
      Metric.IsFrostmanFiniteSet δ s (C₀ / (hausdorffContent s A).toReal) P ∧
      (hausdorffContent s A).toReal / C₀ * δ ^ (-s) ≤ (P.ncard : ℝ) ∧
      (P.ncard : ℝ) ≤ (R / δ) ^ s := by
  obtain ⟨N, hN⟩ := Metric.IsDoubling.exists_isDoublingWith (X := EuclideanSpace ℝ (Fin d))
  have : 0 < (N : ℝ) := by exact_mod_cast hN.one_le_of_nonempty
  obtain ⟨P, hP_fin, hP_sub, hP_sep, _, hFrost, hlb, hub⟩ :=
    exists_isFrostmanFiniteSet_of_hausdorffContent_pos hN x₀ hR hA hs hH hδ hδR
  exact ⟨4 * (N : ℝ) ^ 3 * (4 : ℝ) ^ s, by positivity, P, hP_fin, hP_sub, hP_sep, hFrost, hlb,
    hub⟩

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: the compact unit interval
`A = {x | x 0 ∈ [0, 1]}` satisfies `1 ≤ hausdorffContent 1 A` and hence admits a finite
`δ`-separated discretized Frostman subset for every `0 < δ ≤ 1` with `#P ≤ δ ^ (-1)` and
`1 / C₀ * δ ^ (-1) ≤ #P`. -/
theorem exists_isFrostmanFiniteSet_unitInterval_euclideanOne {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    (1 : ℝ≥0∞) ≤ hausdorffContent 1 A ∧
      ∃ C₀ > 0, ∃ P : Set (EuclideanSpace ℝ (Fin 1)), P.Finite ∧ P ⊆ A ∧
        Metric.IsSeparated (Real.toNNReal δ) P ∧
        Metric.IsFrostmanFiniteSet δ 1 (C₀ / (hausdorffContent 1 A).toReal) P ∧
        (hausdorffContent 1 A).toReal / C₀ * δ ^ (-(1 : ℝ)) ≤ (P.ncard : ℝ) ∧
        (P.ncard : ℝ) ≤ δ ^ (-(1 : ℝ)) := by
  intro A
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hg_lip : LipschitzOnWith 1 g A := (LipschitzWith.of_dist_le_mul
    fun x y : EuclideanSpace ℝ (Fin 1) ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, PiLp.norm_eq_of_L2]
      simp [g, Real.sqrt_sq_eq_abs]).lipschitzOnWith
  have hg_img : g '' A = Icc (0 : ℝ) 1 := by
    ext t; simp only [mem_image, Set.mem_ofPred_eq, A, g]
    exact ⟨fun ⟨x, hx, hxt⟩ ↦ hxt ▸ hx, fun ht ↦ ⟨WithLp.toLp 2 (fun _ ↦ t), ht, rfl⟩⟩
  have h1_le : (1 : ℝ≥0∞) ≤ hausdorffContent 1 A := by
    have hIcc : (1 : ℝ≥0∞) ≤ hausdorffContent 1 (Icc (0 : ℝ) 1) := by
      simpa using ofReal_le_hausdorffContent_one_Icc 0 1
    have hmap := hausdorffContent_image_le hg_lip zero_le_one
    rw [hg_img, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hmap; exact hIcc.trans hmap
  have hA_ball : A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simpa [Fin.sum_univ_one] using abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨C₀, hC₀_pos, P, hP_fin, hP_sub, hP_sep, hFrost, hlb, hub⟩ :=
    exists_isFrostmanFiniteSet_euclidean_of_hausdorffContent_pos 1 0 zero_lt_one hA_ball
      zero_le_one (zero_lt_one.trans_le h1_le) hδ hδ1
  refine ⟨h1_le, C₀, hC₀_pos, P, hP_fin, hP_sub, hP_sep, hFrost, hlb, hub.trans_eq ?_⟩
  rw [one_div, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]

/-- Negative witness on `EuclideanSpace ℝ (Fin 1)`: the singleton `{0}` has zero
`1`-dimensional Hausdorff content. -/
theorem hausdorffContent_singleton_zero_euclideanOne :
    hausdorffContent 1 ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) = 0 :=
  hausdorffContent_singleton_of_pos zero_lt_one 0

end MeasureTheory

namespace Metric

/-- **Euclidean Uniform Thinning**: on `EuclideanSpace ℝ (Fin d)`, any discretized Frostman
`(δ, s, C)`-set `P` with `0 < δ`, `0 ≤ s`, and `0 < M ≤ #P` admits a subset `P' ⊆ P` of exact
cardinality `M` that is a discretized Frostman `(δ, s, C')`-set, with `C'` depending only on
`(d, s, C)` whenever `1 ≤ M δ^s`. -/
theorem IsFrostmanFiniteSet.exists_subset_card_eq_euclidean (d : ℕ) {δ s C : ℝ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsFrostmanFiniteSet δ s C P)
    (hδ : 0 < δ) (hs : 0 ≤ s) {M : ℕ} (hM0 : 0 < M) (hMP : M ≤ P.ncard) :
    ∃ K_d : ℕ, 1 ≤ K_d ∧ ∃ P' ⊆ P, P'.ncard = M ∧
      IsFrostmanFiniteSet δ s (5 ^ s * C + (K_d : ℝ) / ((M : ℝ) * δ ^ s)) P' := by
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := EuclideanSpace ℝ (Fin d))
  obtain ⟨P', hP'P, hcard, hFrost⟩ := hP.exists_subset_card_eq hN hδ hs hM0 hMP
  exact ⟨N ^ 3, Nat.one_le_pow 3 N hN.one_le_of_nonempty, P', hP'P, hcard,
    by push_cast; exact hFrost⟩

/-- Quantitative cardinality lower bound / sharpness necessity for discretized Frostman sets:
every nonempty discretized Frostman `(δ, s, C)`-set satisfies `1 ≤ C δ^s (#P)`. -/
theorem IsFrostmanFiniteSet.one_le_const_mul_rpow_mul_ncard {X : Type*} [PseudoMetricSpace X]
    {δ s C : ℝ} {P : Set X} (hP : IsFrostmanFiniteSet δ s C P) (hne : P.Nonempty)
    (hδ : 0 ≤ δ) : 1 ≤ C * δ ^ s * (P.ncard : ℝ) := by
  obtain ⟨x, hx⟩ := hne
  have h1 : (1 : ℝ) ≤ ((P ∩ closedBall x δ).ncard : ℝ) := by
    exact_mod_cast (ncard_pos (hP.finite.subset inter_subset_left)).mpr
      ⟨x, hx, mem_closedBall_self hδ⟩
  exact h1.trans (hP.ncard_inter_closedBall_le x le_rfl)

/-- Small-cardinality sharpness obstruction: if `P` is nonempty and `C * (#P) * δ^s < 1`, then
`P` cannot be a discretized Frostman `(δ, s, C)`-set (showing the sharpness of the `1 / (M δ^s)`
threshold in uniform thinning). -/
theorem not_isFrostmanFiniteSet_of_const_mul_ncard_lt_one {X : Type*} [PseudoMetricSpace X]
    {δ s C : ℝ} (hδ : 0 ≤ δ) {P : Set X} (hne : P.Nonempty)
    (hlt : C * δ ^ s * (P.ncard : ℝ) < 1) : ¬ IsFrostmanFiniteSet δ s C P := fun hP ↦
  not_lt_of_ge (hP.one_le_const_mul_rpow_mul_ncard hne hδ) hlt

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 1)`: the clustered three-point set
`{0, e / 10, e}` (where `e 0 = 1`) fails to be a discretized Frostman `(1 / 4, 1, 2)`-set,
while `{0}` fails to be a discretized Frostman `(1 / 4, 1, 2)`-set by the small-`M` bound
`2 * (1 / 4) * 1 < 1`. -/
theorem not_isFrostmanFiniteSet_clustered_euclideanOne :
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    ¬ IsFrostmanFiniteSet (1 / 4) 1 2 ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) ∧
      ¬ IsFrostmanFiniteSet (1 / 4) 1 2 ({0, (1 / 10 : ℝ) • e, e} : Set _) := by
  intro e
  constructor
  · refine not_isFrostmanFiniteSet_of_const_mul_ncard_lt_one (by norm_num) (singleton_nonempty _) ?_
    rw [ncard_singleton, Real.rpow_one, Nat.cast_one]; norm_num
  · intro hF
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {0, (1 / 10 : ℝ) • e, e}
    have h0c : ∀ x y : EuclideanSpace ℝ (Fin 1), x 0 ≠ y 0 → x ≠ y := fun _ _ hxy h ↦ hxy (h ▸ rfl)
    have h0e := h0c 0 ((1 / 10 : ℝ) • e) (by simp [e])
    have h01 := h0c 0 e (by simp [e])
    have he1 := h0c ((1 / 10 : ℝ) • e) e (by simp [e])
    have hS3 : S.ncard = 3 := by
      have hnot : (0 : EuclideanSpace ℝ (Fin 1)) ∉ ({(1 / 10 : ℝ) • e, e} : Set _) := by
        rintro (h | h) <;> [exact h0e h; exact h01 h]
      rw [ncard_insert_of_notMem hnot ((finite_singleton e).insert _), ncard_pair he1]
    have hsub : ({0, (1 / 10 : ℝ) • e} : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        S ∩ closedBall 0 (1 / 4) := by
      rintro y (rfl | rfl)
      · exact ⟨Or.inl rfl, mem_closedBall_self (by norm_num)⟩
      · exact ⟨Or.inr (Or.inl rfl), by
          rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
            PiLp.norm_eq_of_L2]; simp [e]; norm_num⟩
    have h2 : (2 : ℝ) ≤ ((S ∩ closedBall 0 (1 / 4)).ncard : ℝ) := by
      exact_mod_cast (ncard_pair h0e).symm.trans_le
        (ncard_le_ncard hsub (hF.finite.subset inter_subset_left))
    have hub := hF.ncard_inter_closedBall_le 0 le_rfl
    rw [hS3] at hub; norm_num at hub; linarith

end Metric
