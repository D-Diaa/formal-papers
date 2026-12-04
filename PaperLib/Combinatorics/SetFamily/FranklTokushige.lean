module

public import PaperLib.Combinatorics.SetFamily.FranklCrossIntersecting

import PaperLib.Combinatorics.SetFamily.HiltonMilner

/-!
# The Frankl–Tokushige Nonempty Unequal-Uniformity Cross-Intersecting Sum Theorem

This module proves the 1992 Frankl–Tokushige extension of Hilton and Milner's cross-intersecting
sum theorem to nonempty families of unequal uniformities `1 ≤ ℓ ≤ k` with `k + ℓ ≤ n`, together
with singleton-family attainment and `[Nontrivial]` non-intersecting and boundary-sharpness
witnesses:

1. **The 1992 Frankl–Tokushige nonempty cross-intersecting sum theorem**:
   for `1 ≤ ℓ ≤ k` and `k + ℓ ≤ Fintype.card α`, if `ℱ` (`k`-uniform) and `𝒢` (`ℓ`-uniform) are
   nonempty cross-intersecting families on a finite ground type `α` (without any intra-family
   intersection assumption on `ℱ` or `𝒢`), then
   `#ℱ + #𝒢 ≤ (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1`.
2. **Singleton-family attainment and `[Nontrivial]` sharpness witnesses**:
   for any `ℓ`-subset `G₀`, taking `ℱ₀ = {F ∈ univ.powersetCard k | ¬ Disjoint F G₀}` and
   `𝒢₀ = {G₀}` attains the exact upper bound; on `Fin 6` (`k = 3`, `ℓ = 2`), the non-intersecting
   pair `𝒢 = {{0, 1}, {2, 3}}` satisfies all hypotheses while failing `Set.Intersecting`, whereas
   dropping `𝒢.Nonempty` allows `#ℱ + #𝒢 = 20 > 17`.

## Main declarations

- `Finset.card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting_fin`,
  `Finset.card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting`,
  `Finset.card_add_card_le_choose_sub_add_one_of_sized_of_crossIntersecting_coe`: the 1992
  Frankl–Tokushige nonempty unequal-uniformity cross-intersecting sum theorem on `Fin n`, on
  `[Fintype α] [DecidableEq α]`, and in `[DecidableEq α]`-free `Set α` image form.
- `Finset.extremal_singleton_sized_crossIntersecting`,
  `Finset.extremal_singleton_sized_crossIntersecting_fin`,
  `Finset.exists_frankl_tokushige_sum_attainment`: attainment of the Frankl–Tokushige bound when
  `𝒢` consists of a single `ℓ`-subset.
- `Finset.exists_non_intersecting_frankl_tokushige_witness_fin_six`,
  `Finset.exists_counterexample_without_nonempty_fin_six`: `[Nontrivial]` non-intersecting active
  witness and `Nonempty`-sharpness counterexample on `Fin 6`.
-/

public section

namespace Finset

/-! ### 1. The 1992 Frankl–Tokushige nonempty cross-intersecting sum theorem -/

section FranklTokushigeSum

private lemma choose_eq_choose_pred_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega, show k = (k - 1) + 1 by omega,
    Nat.choose_succ_succ]
  rw [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega]

private lemma choose_sub_add_le_choose_pred_add_one {n k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hkn : k < n) : (n - r).choose (k - r) + r ≤ (n - 1).choose (k - 1) + 1 := by
  induction r with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have ih' := ih hm (Nat.le_of_succ_le hrk)
      have hpasc : (n - m).choose (k - m) =
          (n - (m + 1)).choose (k - (m + 1)) + (n - (m + 1)).choose (k - m) := by
        simpa [show n - m - 1 = n - (m + 1) by omega, show k - m - 1 = k - (m + 1) by omega] using
          choose_eq_choose_pred_add (n := n - m) (k := k - m) (by omega) (by omega)
      have hpos : 1 ≤ (n - (m + 1)).choose (k - m) := Nat.choose_pos (by omega)
      omega

private lemma frankl_tokushige_ell_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    {ℱ 𝒢 : Finset (Finset (Fin n))} (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized 1)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ n.choose k - (n - 1).choose k + 1 := by
  obtain ⟨hU_card, hU_sub⟩ := card_biUnion_and_subset_of_sized_one_crossIntersecting h𝒢 hcross
  set U := 𝒢.biUnion id
  obtain ⟨F₀, hF₀⟩ := hℱne
  have hUr : 1 ≤ #U := hU_card ▸ h𝒢ne.card_pos
  have hUk : #U ≤ k := (card_le_card (hU_sub F₀ hF₀)).trans_eq (hℱ hF₀)
  let f : Finset (Fin n) → Finset (Fin n) := fun F ↦ F \ U
  have hinj : Set.InjOn f (ℱ : Set (Finset (Fin n))) := fun F₁ hF₁ F₂ hF₂ heq ↦ by
    dsimp only [f] at heq
    rw [← union_sdiff_of_subset (hU_sub F₁ hF₁), ← union_sdiff_of_subset (hU_sub F₂ hF₂), heq]
  have himg : ℱ.image f ⊆ ((univ : Finset (Fin n)) \ U).powersetCard (k - #U) := fun E hE ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hE
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ F) Subset.rfl,
      by rw [card_sdiff_of_subset (hU_sub F hF), hℱ hF]⟩
  have hℱ_le : #ℱ ≤ (n - #U).choose (k - #U) := by
    calc #ℱ = #(ℱ.image f) := (card_image_of_injOn hinj).symm
      _ ≤ #(((univ : Finset (Fin n)) \ U).powersetCard (k - #U)) := card_le_card himg
      _ = (n - #U).choose (k - #U) := by
        rw [card_powersetCard, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
  have hstep := choose_sub_add_le_choose_pred_add_one hUr hUk (by omega : k < n)
  have hpasc := choose_eq_choose_pred_add (n := n) (k := k) (by omega) hk
  omega

private lemma choose_le_choose_of_le_half_row {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction hab using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le hb)).trans ih

private lemma choose_pred_add_choose_sub_le :
    ∀ {m ℓ k : ℕ}, 2 ≤ ℓ → ℓ < k → k + ℓ ≤ m →
      m.choose (ℓ - 1) + (m - ℓ).choose (k - 1) ≤ m.choose (k - 1)
  | 0, _, _, hℓ, _, hm => by omega
  | m + 1, ℓ, k, hℓ, hℓk, hm => by
    rcases eq_or_lt_of_le hm with hbase | hgt
    · have hsub : m + 1 - ℓ = k := by omega
      have hk_ch : k.choose (k - 1) = k := by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
          Nat.choose_one_right]
      rw [hsub, hk_ch]
      have hℓ_le_km1 : (m + 1).choose ℓ ≤ (m + 1).choose (k - 1) := by
        have hsym : (m + 1).choose (k - 1) = (m + 1).choose (ℓ + 1) := by
          rw [← Nat.choose_symm (by omega : k - 1 ≤ m + 1)]; congr 1; omega
        rw [hsym]
        rcases eq_or_lt_of_le (show ℓ + 1 ≤ k by omega) with rfl | hlt_k
        · exact le_of_eq (by rw [← Nat.choose_symm (by omega : ℓ ≤ m + 1)]; congr 1)
        · exact Nat.choose_le_succ_of_lt_half_left (by omega)
      refine le_trans ?_ hℓ_le_km1
      have habs : (m + 1).choose ℓ * ℓ = (m + 1).choose (ℓ - 1) * (k + 1) := by
        have h := Nat.choose_succ_right_eq (m + 1) (ℓ - 1)
        rwa [show ℓ - 1 + 1 = ℓ by omega, show m + 1 - (ℓ - 1) = k + 1 by omega] at h
      rcases eq_or_lt_of_le hℓ with rfl | hℓ3
      · have h1 : (m + 1).choose 1 = k + 2 := by rw [Nat.choose_one_right]; omega
        rw [show 2 - 1 = 1 from rfl, h1] at habs ⊢
        refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < 2)
        have hk3 : 3 * (k + 1) ≤ k * (k + 1) := Nat.mul_le_mul_right (k + 1) hℓk
        have hmul : (k + 2) * (k + 1) = k * (k + 1) + 2 * (k + 1) := add_mul k 2 (k + 1)
        omega
      · have h2le : (m + 1).choose 2 ≤ (m + 1).choose (ℓ - 1) :=
          choose_le_choose_of_le_half_row (by omega) (by omega)
        have h2eq : (m + 1).choose 2 * 2 = (m + 1) * m := by
          simpa [Nat.choose_two_right] using
            Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd
        have hkl : k * ℓ ≤ (m + 1).choose (ℓ - 1) * (k + 1 - ℓ) := by
          have hkl1 : k * ℓ ≤ (m + 1).choose 2 := by
            refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < 2)
            have hkm : k * ℓ ≤ k * m := Nat.mul_le_mul_left k (by omega)
            have hlm : k * ℓ ≤ ℓ * m := by
              rw [mul_comm k ℓ]; exact Nat.mul_le_mul_left ℓ (by omega)
            have hsum_mul : (m + 1) * m = k * m + ℓ * m := by rw [← hbase, add_mul]
            omega
          have hkl2 : k * ℓ ≤ (m + 1).choose (ℓ - 1) := hkl1.trans h2le
          calc k * ℓ = k * ℓ * 1 := (mul_one _).symm
            _ ≤ (m + 1).choose (ℓ - 1) * (k + 1 - ℓ) := Nat.mul_le_mul hkl2 (by omega)
        have hsplit : (m + 1).choose (ℓ - 1) * (k + 1) =
            (m + 1).choose (ℓ - 1) * ℓ + (m + 1).choose (ℓ - 1) * (k + 1 - ℓ) := by
          rw [← mul_add, show ℓ + (k + 1 - ℓ) = k + 1 by omega]
        refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < ℓ)
        rw [add_mul, habs, hsplit]
        exact Nat.add_le_add_left hkl _
    · have hp1 : (m + 1).choose (ℓ - 1) = m.choose (ℓ - 2) + m.choose (ℓ - 1) := by
        simpa [show ℓ - 1 - 1 = ℓ - 2 by omega] using
          choose_eq_choose_pred_add (n := m + 1) (k := ℓ - 1) (by omega) (by omega)
      have hp2 : (m + 1 - ℓ).choose (k - 1) = (m - ℓ).choose (k - 2) + (m - ℓ).choose (k - 1) := by
        simpa [show m + 1 - ℓ - 1 = m - ℓ by omega, show k - 1 - 1 = k - 2 by omega] using
          choose_eq_choose_pred_add (n := m + 1 - ℓ) (k := k - 1) (by omega) (by omega)
      have hp3 : (m + 1).choose (k - 1) = m.choose (k - 2) + m.choose (k - 1) := by
        simpa [show k - 1 - 1 = k - 2 by omega] using
          choose_eq_choose_pred_add (n := m + 1) (k := k - 1) (by omega) (by omega)
      have ih_main := choose_pred_add_choose_sub_le hℓ hℓk (by omega : k + ℓ ≤ m)
      have hrem : m.choose (ℓ - 2) + (m - ℓ).choose (k - 2) ≤ m.choose (k - 2) := by
        rcases eq_or_lt_of_le hℓ with rfl | hℓ3
        · rw [show 2 - 2 = 0 from rfl, Nat.choose_zero_right]
          have hp4 : m.choose (k - 2) = (m - 1).choose (k - 3) + (m - 1).choose (k - 2) := by
            simpa [show k - 2 - 1 = k - 3 by omega] using
              choose_eq_choose_pred_add (n := m) (k := k - 2) (by omega) (by omega)
          have hpos : 1 ≤ (m - 1).choose (k - 3) := Nat.choose_pos (by omega)
          have hmono : (m - 2).choose (k - 2) ≤ (m - 1).choose (k - 2) :=
            Nat.choose_le_choose _ (by omega)
          omega
        · have ih_sub := choose_pred_add_choose_sub_le (m := m) (ℓ := ℓ - 1) (k := k - 1)
            (by omega) (by omega) (by omega)
          have hmono : (m - ℓ).choose (k - 2) ≤ (m - (ℓ - 1)).choose (k - 2) :=
            Nat.choose_le_choose _ (by omega)
          rw [show ℓ - 1 - 1 = ℓ - 2 by omega, show k - 1 - 1 = k - 2 by omega] at ih_sub
          omega
      omega

/-- **The 1992 Frankl–Tokushige nonempty cross-intersecting sum theorem** on `Fin n`: for `1 ≤ ℓ`,
`ℓ ≤ k`, and `k + ℓ ≤ n`, if `ℱ` (`k`-uniform) and `𝒢` (`ℓ`-uniform) are nonempty
cross-intersecting families on `Fin n`, then `#ℱ + #𝒢 ≤ n.choose k - (n - ℓ).choose k + 1`. -/
theorem card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting_fin :
    ∀ {n k ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ k → k + ℓ ≤ n →
      ∀ {ℱ 𝒢 : Finset (Finset (Fin n))}, ℱ.Nonempty → 𝒢.Nonempty →
        (ℱ : Set (Finset (Fin n))).Sized k → (𝒢 : Set (Finset (Fin n))).Sized ℓ →
        Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n))) →
        #ℱ + #𝒢 ≤ n.choose k - (n - ℓ).choose k + 1 := by
  intro n
  induction n with
  | zero => intro k ℓ hℓ _ hsum; omega
  | succ m ih =>
    intro k ℓ hℓ hℓk hsum ℱ 𝒢 hℱne h𝒢ne hℱ h𝒢 hcross
    let P : Finset (Finset (Fin (m + 1))) → Finset (Finset (Fin (m + 1))) → Prop := fun 𝒜 ℬ ↦
      (𝒜 : Set (Finset (Fin (m + 1)))).Sized k ∧
      (ℬ : Set (Finset (Fin (m + 1)))).Sized ℓ ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin (m + 1)))) (ℬ : Set (Finset (Fin (m + 1))))
    obtain ⟨ℱ', 𝒢', hlcF, hlcG, hcardF, hcardG, hℱ', h𝒢', hcross'⟩ :=
      exists_pair_isLeftCompressed_of_invariant (P := P) ⟨hℱ, h𝒢, hcross⟩
        fun 𝒜 ℬ i j hij ⟨h1, h2, h3⟩ ↦ ⟨h1.coordShift, h2.coordShift, h3.coordShift hij.ne⟩
    have hℱ'ne : ℱ'.Nonempty := card_pos.mp (hcardF ▸ hℱne.card_pos)
    have h𝒢'ne : 𝒢'.Nonempty := card_pos.mp (hcardG ▸ h𝒢ne.card_pos)
    rw [← hcardF, ← hcardG]
    rcases eq_or_lt_of_le hsum with hbase | hgt
    · have h1 : (m + 1 - ℓ).choose k = 1 := by rw [show m + 1 - ℓ = k by omega, Nat.choose_self]
      have hpos : 1 ≤ (m + 1).choose k := Nat.choose_pos (by omega)
      have h87 := card_add_card_le_choose_of_sized_crossIntersecting_fin hℓk hsum hℱ' h𝒢' hcross'
      omega
    · rcases eq_or_lt_of_le hℓ with rfl | hℓ2
      · exact frankl_tokushige_ell_one hℓk hsum hℱ'ne h𝒢'ne hℱ' h𝒢' hcross'
      · rcases eq_or_lt_of_le hℓk with rfl | hℓk_lt
        · exact card_add_card_le_of_sized_crossIntersecting_fin hℓ (by omega) hℱ'ne h𝒢'ne hℱ' h𝒢'
            hcross'
        · have hℱ0_ne : (finTraceNotMemLast ℱ').Nonempty :=
            ⟨finInitialSegment m k, mem_finTraceNotMemLast.mpr
              (by rw [map_castSuccEmb_finInitialSegment (by omega)]
                  exact finInitialSegment_mem_of_isLeftCompressed_sized hlcF hℱ'ne hℱ')⟩
          have h𝒢0_ne : (finTraceNotMemLast 𝒢').Nonempty :=
            ⟨finInitialSegment m ℓ, mem_finTraceNotMemLast.mpr
              (by rw [map_castSuccEmb_finInitialSegment (by omega)]
                  exact finInitialSegment_mem_of_isLeftCompressed_sized hlcG h𝒢'ne h𝒢')⟩
          have ih0 := ih hℓ hℓk (by omega : k + ℓ ≤ m) hℱ0_ne h𝒢0_ne
            (sized_finTraceNotMemLast hℱ') (sized_finTraceNotMemLast h𝒢')
            (crossIntersecting_finTraceNotMemLast hcross')
          have h1_bound : #(finTraceMemLast ℱ') + #(finTraceMemLast 𝒢') +
              (m - ℓ).choose (k - 1) ≤ m.choose (k - 1) := by
            rcases eq_empty_or_nonempty (finTraceMemLast ℱ') with hℱ1_emp | hℱ1_ne
            · rw [hℱ1_emp, card_empty, zero_add]
              have h𝒢1_le : #(finTraceMemLast 𝒢') ≤ m.choose (ℓ - 1) := by
                simpa [Fintype.card_fin] using (sized_finTraceMemLast h𝒢').card_le
              exact (Nat.add_le_add_right h𝒢1_le _).trans
                (choose_pred_add_choose_sub_le hℓ2 hℓk_lt (by omega))
            · rcases eq_empty_or_nonempty (finTraceMemLast 𝒢') with h𝒢1_emp | h𝒢1_ne
              · rw [h𝒢1_emp, card_empty, add_zero]
                have hI_mem : (finInitialSegment m ℓ).map Fin.castSuccEmb ∈ 𝒢' := by
                  rw [map_castSuccEmb_finInitialSegment (by omega)]
                  exact finInitialSegment_mem_of_isLeftCompressed_sized hlcG h𝒢'ne h𝒢'
                have hdisj_fam : Disjoint (finTraceMemLast ℱ')
                    (((finInitialSegment m ℓ)ᶜ).powersetCard (k - 1)) :=
                  disjoint_left.mpr fun E hE hEc ↦ by
                    have hE' := mem_finTraceMemLast.mp hE
                    have hnd := hcross' hE' hI_mem
                    refine hnd (disjoint_insert_left.mpr ⟨by simp, ?_⟩)
                    rw [disjoint_map]
                    exact disjoint_compl_left.mono_left (mem_powersetCard.mp hEc).1
                have hunion_sub : finTraceMemLast ℱ' ∪
                    ((finInitialSegment m ℓ)ᶜ).powersetCard (k - 1) ⊆
                    (univ : Finset (Fin m)).powersetCard (k - 1) :=
                  union_subset
                    (fun E hE ↦ mem_powersetCard.mpr
                      ⟨subset_univ E, sized_finTraceMemLast hℱ' hE⟩)
                    (powersetCard_mono (subset_univ _))
                have hle := (card_union_of_disjoint hdisj_fam).symm.trans_le
                  (card_le_card hunion_sub)
                rwa [card_powersetCard, card_compl, Fintype.card_fin,
                  card_finInitialSegment_of_le (by omega), card_powersetCard, card_univ,
                  Fintype.card_fin] at hle
              · have ih1 := ih (by omega : 1 ≤ ℓ - 1) (by omega : ℓ - 1 ≤ k - 1)
                  (by omega : (k - 1) + (ℓ - 1) ≤ m) hℱ1_ne h𝒢1_ne
                  (sized_finTraceMemLast hℱ') (sized_finTraceMemLast h𝒢')
                  (crossIntersecting_finTraceMemLast_of_isLeftCompressed hsum hlcF hℱ' h𝒢'
                    hcross')
                have hp_sub : (m - (ℓ - 1)).choose (k - 1) =
                    (m - ℓ).choose (k - 2) + (m - ℓ).choose (k - 1) := by
                  simpa [show m - (ℓ - 1) - 1 = m - ℓ by omega,
                    show k - 1 - 1 = k - 2 by omega] using
                    choose_eq_choose_pred_add (n := m - (ℓ - 1)) (k := k - 1) (by omega) (by omega)
                have hpos : 1 ≤ (m - ℓ).choose (k - 2) := Nat.choose_pos (by omega)
                have hle_ch : (m - (ℓ - 1)).choose (k - 1) ≤ m.choose (k - 1) :=
                  Nat.choose_le_choose _ (Nat.sub_le _ _)
                omega
          have htot := card_add_card_le_of_finTrace_le ih0 le_rfl
          have hp_tot : (m + 1).choose k = m.choose (k - 1) + m.choose k := by
            simpa using choose_eq_choose_pred_add (n := m + 1) (k := k) (by omega) (by omega)
          have hp_sub : (m + 1 - ℓ).choose k = (m - ℓ).choose (k - 1) + (m - ℓ).choose k := by
            simpa [show m + 1 - ℓ - 1 = m - ℓ by omega] using
              choose_eq_choose_pred_add (n := m + 1 - ℓ) (k := k) (by omega) (by omega)
          have hle_m : (m - ℓ).choose k ≤ m.choose k := Nat.choose_le_choose k (Nat.sub_le m ℓ)
          omega

/-- **The 1992 Frankl–Tokushige nonempty cross-intersecting sum theorem**: on any finite ground
type `α`, for `1 ≤ ℓ`, `ℓ ≤ k`, and `k + ℓ ≤ Fintype.card α`, if `ℱ` (`k`-uniform) and `𝒢`
(`ℓ`-uniform) are nonempty cross-intersecting families, then
`#ℱ + #𝒢 ≤ (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1`. -/
theorem card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting {α : Type*}
    [Fintype α] [DecidableEq α] {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hsum : k + ℓ ≤ Fintype.card α) {ℱ 𝒢 : Finset (Finset α)} (hℱne : ℱ.Nonempty)
    (h𝒢ne : 𝒢.Nonempty) (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1 := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  set ℱ' : Finset (Finset (Fin n)) := ℱ.map e.finsetCongr.toEmbedding
  set 𝒢' : Finset (Finset (Fin n)) := 𝒢.map e.finsetCongr.toEmbedding
  have hℱ' : (ℱ' : Set (Finset (Fin n))).Sized k := fun F' hF' ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'; simpa [Equiv.finsetCongr_apply] using hℱ hF
  have h𝒢' : (𝒢' : Set (Finset (Fin n))).Sized ℓ := fun G' hG' ↦ by
    obtain ⟨G, hG, rfl⟩ := mem_map.mp hG'; simpa [Equiv.finsetCongr_apply] using h𝒢 hG
  have hcross' : Set.CrossIntersecting (ℱ' : Set (Finset (Fin n))) (𝒢' : Set (Finset (Fin n))) :=
    fun F' hF' G' hG' hdisj ↦ by
      obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'; obtain ⟨G, hG, rfl⟩ := mem_map.mp hG'
      simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
      exact hcross hF hG hdisj
  obtain ⟨F₀, hF₀⟩ := hℱne; obtain ⟨G₀, hG₀⟩ := h𝒢ne
  have hbound := card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting_fin hℓ hℓk hsum
    ⟨_, mem_map_of_mem _ hF₀⟩ ⟨_, mem_map_of_mem _ hG₀⟩ hℱ' h𝒢' hcross'
  rwa [card_map, card_map] at hbound

/-- `[DecidableEq α]`-free version of
`card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting` via coerced `Set α` images. -/
theorem card_add_card_le_choose_sub_add_one_of_sized_of_crossIntersecting_coe {α : Type*}
    [Fintype α] {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ Fintype.card α)
    {ℱ 𝒢 : Finset (Finset α)} (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (((↑) : Finset α → Set α) '' (ℱ : Set (Finset α)))
      (((↑) : Finset α → Set α) '' (𝒢 : Set (Finset α)))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1 := by
  classical
  exact card_add_card_le_choose_sub_add_one_of_sized_crossIntersecting hℓ hℓk hsum hℱne h𝒢ne hℱ h𝒢
    (crossIntersecting_image_coe.mp hcross)

end FranklTokushigeSum

/-! ### 2. Singleton-family attainment and `[Nontrivial]` sharpness witnesses -/

section AttainmentAndSharpness

/-- **Singleton-family attainment** of the Frankl–Tokushige bound: for `1 ≤ ℓ`, `ℓ ≤ k`,
`k + ℓ ≤ Fintype.card α`, and any `G₀ : Finset α` with `#G₀ = ℓ`, taking
`ℱ₀ = {F ∈ univ.powersetCard k | ¬ Disjoint F G₀}` and `𝒢₀ = {G₀}` yields nonempty `k`-uniform and
`ℓ`-uniform cross-intersecting families satisfying
`#ℱ₀ + #𝒢₀ = (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1`. -/
theorem extremal_singleton_sized_crossIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ Fintype.card α) {G₀ : Finset α}
    (hG₀ : #G₀ = ℓ) :
    let ℱ₀ := ((univ : Finset α).powersetCard k).filter fun F ↦ ¬ Disjoint F G₀
    let 𝒢₀ : Finset (Finset α) := {G₀}
    ℱ₀.Nonempty ∧ 𝒢₀.Nonempty ∧ (ℱ₀ : Set (Finset α)).Sized k ∧ (𝒢₀ : Set (Finset α)).Sized ℓ ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset α)) (𝒢₀ : Set (Finset α)) ∧
      #ℱ₀ + #𝒢₀ = (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1 := by
  dsimp only
  let ℱ₀ := ((univ : Finset α).powersetCard k).filter fun F ↦ ¬ Disjoint F G₀
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset α).powersetCard k)
    (fun F ↦ ¬ Disjoint F G₀)
  have hcompl_eq : (((univ : Finset α).powersetCard k).filter fun F ↦ ¬ ¬ Disjoint F G₀) =
      G₀ᶜ.powersetCard k := by
    ext F
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, not_not,
      subset_compl_iff_disjoint_right, and_comm]
  rw [hcompl_eq, card_powersetCard, card_compl, hG₀, card_powersetCard, card_univ] at hpart
  have hlt_ch : (Fintype.card α - ℓ).choose k < (Fintype.card α).choose k := by
    have hp : (Fintype.card α - ℓ + 1).choose k =
        (Fintype.card α - ℓ).choose (k - 1) + (Fintype.card α - ℓ).choose k := by
      simpa using choose_eq_choose_pred_add (n := Fintype.card α - ℓ + 1) (k := k)
        (by omega) (by omega)
    have hpos : 1 ≤ (Fintype.card α - ℓ).choose (k - 1) := Nat.choose_pos (by omega)
    have hmono : (Fintype.card α - ℓ + 1).choose k ≤ (Fintype.card α).choose k :=
      Nat.choose_le_choose k (by omega)
    omega
  refine ⟨card_pos.mp (by omega), singleton_nonempty G₀,
    fun _F hF ↦ (mem_powersetCard.mp (mem_filter.mp hF).1).2,
    fun _G hG ↦ by rw [mem_coe, mem_singleton] at hG; exact hG ▸ hG₀,
    fun _F hF _G hG ↦ by rw [mem_coe, mem_singleton] at hG; exact hG ▸ (mem_filter.mp hF).2,
    by rw [card_singleton]; omega⟩

/-- Specialization of `extremal_singleton_sized_crossIntersecting` to `G₀ = finInitialSegment n ℓ`
on `Fin n`. -/
theorem extremal_singleton_sized_crossIntersecting_fin {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hsum : k + ℓ ≤ n) :
    let G₀ := finInitialSegment n ℓ
    let ℱ₀ := ((univ : Finset (Fin n)).powersetCard k).filter fun F ↦ ¬ Disjoint F G₀
    let 𝒢₀ : Finset (Finset (Fin n)) := {G₀}
    ℱ₀.Nonempty ∧ 𝒢₀.Nonempty ∧
      (ℱ₀ : Set (Finset (Fin n))).Sized k ∧ (𝒢₀ : Set (Finset (Fin n))).Sized ℓ ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset (Fin n))) (𝒢₀ : Set (Finset (Fin n))) ∧
      #ℱ₀ + #𝒢₀ = n.choose k - (n - ℓ).choose k + 1 := by
  simpa [Fintype.card_fin] using extremal_singleton_sized_crossIntersecting hℓ hℓk
    (by simpa using hsum) (card_finInitialSegment_of_le (by omega))

/-- Existential attainment of the Frankl–Tokushige nonempty cross-intersecting sum bound over any
finite ground type `α` with `1 ≤ ℓ`, `ℓ ≤ k`, and `k + ℓ ≤ Fintype.card α` by taking `𝒢` to be a
singleton family `{G₀}`. -/
theorem exists_frankl_tokushige_sum_attainment {α : Type*} [Fintype α] [DecidableEq α] {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ Fintype.card α) :
    ∃ (G₀ : Finset α) (ℱ₀ : Finset (Finset α)),
      #G₀ = ℓ ∧ ℱ₀.Nonempty ∧ ({G₀} : Finset (Finset α)).Nonempty ∧
      (ℱ₀ : Set (Finset α)).Sized k ∧ (({G₀} : Finset (Finset α)) : Set (Finset α)).Sized ℓ ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset α)) (({G₀} : Finset (Finset α)) : Set (Finset α)) ∧
      #ℱ₀ + #({G₀} : Finset (Finset α)) =
        (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1 := by
  obtain ⟨G₀, -, hG₀⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by rw [card_univ]; omega : ℓ ≤ #(univ : Finset α))
  exact ⟨G₀, _, hG₀, extremal_singleton_sized_crossIntersecting hℓ hℓk hsum hG₀⟩

/-- Concrete `[Nontrivial]` non-intersecting active witness on `Fin 6` (`k = 3`, `ℓ = 2`):
`𝒢 = {{0, 1}, {2, 3}}` is nonempty and `2`-uniform yet **not** `Set.Intersecting`, and
`ℱ = {F ∈ univ.powersetCard 3 | ¬ Disjoint F {0, 1} ∧ ¬ Disjoint F {2, 3}}` is nonempty,
`3`-uniform, and cross-intersecting with `𝒢`, satisfying `#ℱ + #𝒢 = 14 ≤ 17 = 6.choose 3 -
4.choose 3 + 1`. -/
theorem exists_non_intersecting_frankl_tokushige_witness_fin_six :
    let ℱ : Finset (Finset (Fin 6)) :=
      ((univ : Finset (Fin 6)).powersetCard 3).filter
        fun F ↦ ¬ Disjoint F {0, 1} ∧ ¬ Disjoint F {2, 3}
    let 𝒢 : Finset (Finset (Fin 6)) := {{0, 1}, {2, 3}}
    Nontrivial (Fin 6) ∧ ℱ.Nonempty ∧ 𝒢.Nonempty ∧
      (ℱ : Set (Finset (Fin 6))).Sized 3 ∧ (𝒢 : Set (Finset (Fin 6))).Sized 2 ∧
      ¬ (𝒢 : Set (Finset (Fin 6))).Intersecting ∧
      Set.CrossIntersecting (ℱ : Set (Finset (Fin 6))) (𝒢 : Set (Finset (Fin 6))) ∧
      #ℱ + #𝒢 = 14 ∧ #ℱ + #𝒢 ≤ (6 : ℕ).choose 3 - (6 - 2).choose 3 + 1 := by
  dsimp only
  let ℱ : Finset (Finset (Fin 6)) :=
    ((univ : Finset (Fin 6)).powersetCard 3).filter
      fun F ↦ ¬ Disjoint F {0, 1} ∧ ¬ Disjoint F {2, 3}
  let 𝒢 : Finset (Finset (Fin 6)) := {{0, 1}, {2, 3}}
  refine ⟨inferInstance, ⟨{0, 2, 4}, by decide⟩, ⟨{0, 1}, by decide⟩,
    fun _F hF ↦ (mem_powersetCard.mp (mem_filter.mp hF).1).2,
    fun G hG ↦ by
      rcases mem_insert.mp hG with rfl | hG'
      · decide
      · rw [mem_singleton.mp hG']; decide,
    fun hint ↦ hint (show ({0, 1} : Finset (Fin 6)) ∈ 𝒢 by decide)
      (show ({2, 3} : Finset (Fin 6)) ∈ 𝒢 by decide) (by decide),
    fun F hF G hG ↦ by
      rcases mem_insert.mp hG with rfl | hG'
      · exact (mem_filter.mp hF).2.1
      · rw [mem_singleton.mp hG']; exact (mem_filter.mp hF).2.2,
    by decide, by decide⟩

/-- `[Nontrivial]` hypothesis-sharpness counterexample on `Fin 6` (`k = 3`, `ℓ = 2`): omitting
`𝒢.Nonempty` allows `ℱ = univ.powersetCard 3` (`#ℱ = 20`) and `𝒢 = ∅` to satisfy uniformity and
cross-intersection while `#ℱ + #𝒢 = 20 > 17 = 6.choose 3 - 4.choose 3 + 1`. -/
theorem exists_counterexample_without_nonempty_fin_six :
    let ℱ : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 3
    let 𝒢 : Finset (Finset (Fin 6)) := ∅
    Nontrivial (Fin 6) ∧ ℱ.Nonempty ∧ ¬ 𝒢.Nonempty ∧
      (ℱ : Set (Finset (Fin 6))).Sized 3 ∧ (𝒢 : Set (Finset (Fin 6))).Sized 2 ∧
      Set.CrossIntersecting (ℱ : Set (Finset (Fin 6))) (𝒢 : Set (Finset (Fin 6))) ∧
      (6 : ℕ).choose 3 - (6 - 2).choose 3 + 1 < #ℱ + #𝒢 := by
  dsimp only
  exact ⟨inferInstance, ⟨{0, 1, 2}, by decide⟩, by simp, Set.sized_powersetCard univ 3,
    by simp [Set.Sized], by simp, by decide⟩

end AttainmentAndSharpness

end Finset

end
