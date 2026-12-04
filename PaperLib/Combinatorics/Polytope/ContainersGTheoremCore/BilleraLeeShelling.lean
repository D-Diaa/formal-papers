/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.BilleraLeeIdeal

/-!
# Billera--Lee Shelling, Boundary $h$-Vector, and Face-Vector Realization

This module completes the Billera--Lee combinatorial ball construction and shelling on top of
`PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.BilleraLeeIdeal`, working
strictly under standard Lean axioms without invoking any megatheorem pillar:

1. **Billera--Lee shelling order**: Ordering `billeraLeeOrderIdeal d f` by degree and then
   lexicographic order (`CombPolytope.billeraLeeLt`) yields a shelling in which each facet
   `billeraLeeFacet d m e` meets the union of earlier facets in the exact union of its `e.degree`
   codimension-$1$ faces obtained by removing vertices from `CombPolytope.billeraLeeRestriction`.
2. **Exact boundary $h$-vector and $f$-vector**: Tracking boundary ridges and faces across the
   shelling yields the McMullen--Walkup boundary polynomial identity for the combinatorial boundary
   `CombPolytope.billeraLeeBoundaryCombPolytope d f`, proving that its $h$-vector agrees with
   `CombPolytope.mcmullenG d f` and its face vector satisfies
   `((billeraLeeBoundaryCombPolytope d f).fVector j : ℤ) = f j` for all $j \le d$.
3. **Non-degenerate concrete witnesses**: Explicit verification on the $3$-cube ($d = 3, g_1 = 2$)
   and $4$-cube ($d = 4, g_1 = 3$).

## Main declarations

* `CombPolytope.billeraLeeLt`, `CombPolytope.billeraLeeLt_irrefl`,
  `CombPolytope.billeraLeeLt_trans`, `CombPolytope.billeraLeeLt_trichotomous`,
  `CombPolytope.billeraLeeRestriction`, `CombPolytope.mem_billeraLeeRestriction_iff`,
  `CombPolytope.billeraLeeRestriction_subset_facet`, `CombPolytope.card_billeraLeeRestriction`,
  `CombPolytope.billeraLee_shelling_inter`, `CombPolytope.billeraLee_shelling_ridge`
* `CombPolytope.billeraLeeFacets`, `CombPolytope.simplicialBallFaces`,
  `CombPolytope.simplicialBoundaryRidges`, `CombPolytope.simplicialBoundaryFaces`,
  `CombPolytope.billeraLeeBallFaces`, `CombPolytope.billeraLeeBoundaryRidges`,
  `CombPolytope.billeraLeeBoundaryFaces`, `CombPolytope.billeraLeeBoundaryCombPolytope`,
  `CombPolytope.isDownwardClosed_billeraLeeBoundaryCombPolytope`,
  `CombPolytope.pure_billeraLeeBoundaryCombPolytope`,
  `CombPolytope.empty_mem_billeraLeeBoundaryCombPolytope`,
  `CombPolytope.hPoly_billeraLeeBoundaryCombPolytope`,
  `CombPolytope.hVector_billeraLeeBoundaryCombPolytope`,
  `CombPolytope.fVector_billeraLeeBoundaryCombPolytope`
* `CombPolytope.isMcMullenFVector_cubeCombPolytope_three`,
  `CombPolytope.billeraLee_witness_cube_three`, `CombPolytope.billeraLee_witness_cube_four`
-/

public section

namespace PaperLib.CombPolytope
open PaperLib _root_.CombPolytope

open Finset

private lemma degree_eq_sum_univ {m : ℕ} (e : Fin m →₀ ℕ) : e.degree = ∑ a : Fin m, e a := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (subset_univ _) fun _ _ ha ↦ by simpa using ha

private lemma card_fin_lt {k c : ℕ} (hc : c ≤ k) :
    (Finset.univ.filter fun j : Fin k ↦ j.val < c).card = c := by
  have hmap : (Finset.univ.filter fun j : Fin k ↦ j.val < c).map
      ⟨Fin.val, Fin.val_injective⟩ = range c := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_range]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hc⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]

/-! ### 1. Billera--Lee shelling order and boundary-link property -/

section Shelling

/-- The Billera--Lee strict shelling order on exponent vectors: ordered first by total degree,
then by `toLex`. -/
def billeraLeeLt {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) : Prop :=
  e₁.degree < e₂.degree ∨ (e₁.degree = e₂.degree ∧ toLex e₁ < toLex e₂)

/-- Definitional unfolding of `CombPolytope.billeraLeeLt`. -/
theorem billeraLeeLt_def {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) :
    billeraLeeLt e₁ e₂ =
      (e₁.degree < e₂.degree ∨ (e₁.degree = e₂.degree ∧ toLex e₁ < toLex e₂)) := by
  rfl

/-- `billeraLeeLt` is irreflexive. -/
theorem billeraLeeLt_irrefl {m : ℕ} (e : Fin m →₀ ℕ) : ¬ billeraLeeLt e e := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- `billeraLeeLt` is transitive. -/
theorem billeraLeeLt_trans {m : ℕ} {e₁ e₂ e₃ : Fin m →₀ ℕ}
    (h12 : billeraLeeLt e₁ e₂) (h23 : billeraLeeLt e₂ e₃) : billeraLeeLt e₁ e₃ := by
  rcases h12 with h1 | ⟨hd1, hl1⟩ <;> rcases h23 with h2 | ⟨hd2, hl2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (hd2 ▸ h1)
  · exact Or.inl (hd1.symm ▸ h2)
  · exact Or.inr ⟨hd1.trans hd2, hl1.trans hl2⟩

/-- `billeraLeeLt` is trichotomous (total strict order). -/
theorem billeraLeeLt_trichotomous {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) :
    billeraLeeLt e₁ e₂ ∨ e₁ = e₂ ∨ billeraLeeLt e₂ e₁ := by
  rcases lt_trichotomy e₁.degree e₂.degree with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (toLex e₁) (toLex e₂) with hl | hl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inl (toLex.injective hl))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hl⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private lemma billeraLeeLt_zero_iff {m : ℕ} (e : Fin m →₀ ℕ) : billeraLeeLt 0 e ↔ e ≠ 0 := by
  refine ⟨fun h he ↦ billeraLeeLt_irrefl 0 (he ▸ h), fun hne ↦ Or.inl ?_⟩
  rw [map_zero, degree_eq_sum_univ]
  by_contra h0
  exact hne (by ext a; exact Finset.sum_eq_zero_iff.mp (by omega) a (mem_univ a))

private lemma exists_max_billeraLeeLt {m : ℕ} {T : Finset (Fin m →₀ ℕ)} (hTne : T.Nonempty) :
    ∃ e ∈ T, ∀ e' ∈ T, e' ≠ e → billeraLeeLt e' e := by
  induction T using Finset.induction_on with
  | empty => exact absurd rfl hTne.ne_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, mem_singleton_self a, fun e' he' hne ↦ absurd (mem_singleton.mp he') hne⟩
    · obtain ⟨b, hb, hmax⟩ := ih hsne
      rcases billeraLeeLt_trichotomous a b with hab | rfl | hba
      · refine ⟨b, mem_insert_of_mem hb, fun e' he' hne ↦ ?_⟩
        rcases mem_insert.mp he' with rfl | he's
        · exact hab
        · exact hmax e' he's hne
      · exact absurd hb ha
      · refine ⟨a, mem_insert_self a s, fun e' he' hne ↦ ?_⟩
        rcases mem_insert.mp he' with rfl | he's
        · exact absurd rfl hne
        · rcases eq_or_ne e' b with rfl | hneb
          · exact hba
          · exact billeraLeeLt_trans (hmax e' he's hneb) hba

/-- The shelling restriction face `R(e) ⊆ billeraLeeFacet d m e`: the left endpoints `p_j(e)` of
all pairs with `j < e.degree` (equivalently `billeraLeeRank e j < m`). -/
def billeraLeeRestriction (d m : ℕ) (e : Fin m →₀ ℕ) : Finset (Fin (m + d + 1)) :=
  (Finset.univ.filter fun j : Fin (d / 2) ↦ j.val < e.degree).image fun j ↦
    ⟨billeraLeePairLeft d m e j.val,
      Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e j))⟩

/-- Membership characterization for `CombPolytope.billeraLeeRestriction`. -/
theorem mem_billeraLeeRestriction_iff {d m : ℕ} {e : Fin m →₀ ℕ} {x : Fin (m + d + 1)} :
    x ∈ billeraLeeRestriction d m e ↔
      ∃ j : Fin (d / 2), j.val < e.degree ∧ x.val = billeraLeePairLeft d m e j.val := by
  simp only [billeraLeeRestriction, mem_image, mem_filter, mem_univ, true_and, Fin.ext_iff]
  exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨j, hj, hxj.symm⟩, fun ⟨j, hj, hxj⟩ ↦ ⟨j, hj, hxj.symm⟩⟩

/-- `billeraLeeRestriction d m e` is a subset of `billeraLeeFacet d m e`. -/
theorem billeraLeeRestriction_subset_facet (d m : ℕ) (e : Fin m →₀ ℕ) :
    billeraLeeRestriction d m e ⊆ billeraLeeFacet d m e := fun _ hx ↦
  let ⟨j, _, hxj⟩ := mem_billeraLeeRestriction_iff.mp hx
  mem_billeraLeeFacet_iff.mpr (Or.inl ⟨j, Or.inl hxj⟩)

/-- For `e.degree ≤ d / 2`, the restriction face `billeraLeeRestriction d m e` has cardinality
`e.degree`. -/
theorem card_billeraLeeRestriction {d m : ℕ} {e : Fin m →₀ ℕ} (he : e.degree ≤ d / 2) :
    (billeraLeeRestriction d m e).card = e.degree := by
  rw [billeraLeeRestriction, Finset.card_image_of_injective, card_fin_lt he]
  intro j₁ j₂ h
  have hv := congrArg Fin.val h; dsimp only at hv
  rw [billeraLeePairLeft_def, billeraLeePairLeft_def] at hv
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · have := monotone_billeraLeeRank e (Fin.le_def.mp hlt.le); have : j₁.val < j₂.val := hlt; omega
  · exact heq
  · have := monotone_billeraLeeRank e (Fin.le_def.mp hgt.le); have : j₂.val < j₁.val := hgt; omega

private lemma exists_rank_lt_of_billeraLeeLt {m k : ℕ} {e₁ e₂ : Fin m →₀ ℕ}
    (he₂ : e₂.degree ≤ k) (hlt : billeraLeeLt e₁ e₂) :
    ∃ j : Fin k, billeraLeeRank e₂ j.val < billeraLeeRank e₁ j.val := by
  rcases hlt with hdeg | ⟨hdeg, hlex⟩
  · refine ⟨⟨e₁.degree, lt_of_lt_of_le hdeg he₂⟩, ?_⟩
    dsimp only
    have h1 := (billeraLeeRank_eq_m_iff e₁ e₁.degree).mpr le_rfl
    have h2 := (billeraLeeRank_lt_m_iff e₂ e₁.degree).mpr hdeg; omega
  · rw [Finsupp.Lex.lt_iff] at hlex; obtain ⟨a, ha_eq, ha_lt⟩ := hlex
    simp only [ofLex_toLex] at ha_eq ha_lt
    let c_prev := ∑ b ∈ Finset.univ.filter (· < a), e₁ b
    have hprev_eq : ∑ b ∈ Finset.univ.filter (· < a), e₂ b = c_prev :=
      Finset.sum_congr rfl fun b hb ↦ (ha_eq b (mem_filter.mp hb).2).symm
    have hpart : Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· < a)) := by
      ext b; simp [le_iff_eq_or_lt]
    have hexp₁ : billeraLeePrefixSum e₁ a = c_prev + e₁ a := by
      rw [billeraLeePrefixSum_def, hpart, Finset.sum_insert (by simp), add_comm]
    have hexp₂ : billeraLeePrefixSum e₂ a = c_prev + e₂ a := by
      rw [billeraLeePrefixSum_def, hpart, Finset.sum_insert (by simp), hprev_eq, add_comm]
    let jval := c_prev + e₁ a
    have hj_lt : jval < k :=
      lt_of_lt_of_le (by omega : jval < billeraLeePrefixSum e₂ a)
        ((billeraLeePrefixSum_le_degree e₂ a).trans he₂)
    refine ⟨⟨jval, hj_lt⟩, ?_⟩
    dsimp only
    have h1 := (billeraLeePrefixSum_le_iff_lt_billeraLeeRank e₁ a jval).mp (by omega)
    have h2 : ¬(a.val < billeraLeeRank e₂ jval) := by
      rw [← billeraLeePrefixSum_le_iff_lt_billeraLeeRank]; omega
    omega

/-- **Billera--Lee shelling intersection property**: for any earlier exponent vector `e' ≺ e`
with `e.degree ≤ d / 2`, some restriction vertex `v ∈ billeraLeeRestriction d m e` lies
outside `billeraLeeFacet d m e'`, so `F(e) ∩ F(e') ⊆ F(e) \ {v}`. -/
theorem billeraLee_shelling_inter {d m : ℕ} {e' e : Fin m →₀ ℕ}
    (he : e.degree ≤ d / 2) (hlt : billeraLeeLt e' e) :
    ∃ v ∈ billeraLeeRestriction d m e, v ∉ billeraLeeFacet d m e' := by
  obtain ⟨j₀, hj₀⟩ := exists_rank_lt_of_billeraLeeLt he hlt
  let S := Finset.univ.filter fun j : Fin (d / 2) ↦
    billeraLeeRank e j.val < billeraLeeRank e' j.val
  have hSne : S.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ j₀, hj₀⟩⟩
  let j := S.min' hSne
  have hj_lt : billeraLeeRank e j.val < billeraLeeRank e' j.val :=
    (mem_filter.mp (min'_mem S hSne)).2
  have hmin : ∀ r : Fin (d / 2), r < j → billeraLeeRank e' r.val ≤ billeraLeeRank e r.val :=
    fun r hr ↦ by
      by_contra h; exact (not_lt.mpr (min'_le S r (mem_filter.mpr ⟨mem_univ r, by omega⟩))) hr
  have hje := (billeraLeeRank_lt_m_iff e j.val).mp
    (lt_of_lt_of_le hj_lt (billeraLeeRank_le e' j.val))
  let v : Fin (m + d + 1) :=
    ⟨billeraLeePairLeft d m e j.val,
      Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e j))⟩
  refine ⟨v, mem_billeraLeeRestriction_iff.mpr ⟨j, hje, rfl⟩, fun hv ↦ ?_⟩
  have hlt_v := billeraLeePairLeft_succ_lt d m e j
  rcases mem_billeraLeeFacet_iff.mp hv with ⟨r, hr⟩ | hlast | ⟨_, h0⟩
  · rcases le_or_gt j r with hjr | hrj
    · have := monotone_billeraLeeRank e' (Fin.le_def.mp hjr)
      have : j.val ≤ r.val := hjr; simp only [v, billeraLeePairLeft_def] at hr; omega
    · have := hmin r hrj; have := monotone_billeraLeeRank e (Fin.le_def.mp hrj.le)
      have : r.val < j.val := hrj; simp only [v, billeraLeePairLeft_def] at hr; omega
  · dsimp [v] at hlast; omega
  · dsimp [v] at h0; rw [billeraLeePairLeft_def] at h0; omega

private lemma mem_orderIdeal_and_le_of_rank_le {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (he : e ∈ billeraLeeOrderIdeal d f)
    {q : Fin (d / 2) → ℕ} (hq_mono : Monotone q)
    (hq_le : ∀ j : Fin (d / 2), q j ≤ billeraLeeG d f 1)
    (hge : ∀ j : Fin (d / 2), billeraLeeRank e j.val ≤ q j) :
    billeraLeeRankToExp q ∈ billeraLeeOrderIdeal d f ∧
      (billeraLeeRankToExp q = e ∨ billeraLeeLt (billeraLeeRankToExp q) e) := by
  let m := billeraLeeG d f 1
  let e' : Fin m →₀ ℕ := billeraLeeRankToExp (m := m) q
  have he_deg := degree_le_of_mem_billeraLeeOrderIdeal hf he
  have he'_deg : e'.degree ≤ d / 2 := degree_billeraLeeRankToExp_le q
  have hdeg_le : e'.degree ≤ e.degree := by
    rw [degree_billeraLeeRankToExp]
    have hsub : Finset.univ.filter (fun j : Fin (d / 2) ↦ q j < m) ⊆
        Finset.univ.filter (fun j : Fin (d / 2) ↦ j.val < e.degree) := fun j hj ↦
      mem_filter.mpr ⟨mem_univ j,
        (billeraLeeRank_lt_m_iff e j.val).mp (lt_of_le_of_lt (hge j) (mem_filter.mp hj).2)⟩
    exact (Finset.card_le_card hsub).trans (card_fin_lt he_deg).le
  let q_cut : Fin (d / 2) → ℕ := fun j ↦ if j.val < e'.degree then billeraLeeRank e j.val else m
  let e_cut : Fin m →₀ ℕ := billeraLeeRankToExp (m := m) q_cut
  have hq_cut_mono : Monotone q_cut := fun j₁ j₂ h12 ↦ by
    dsimp only [q_cut]; split_ifs with h1 h2
    · exact monotone_billeraLeeRank e (Fin.le_def.mp h12)
    · exact billeraLeeRank_le e j₁.val
    · have : j₁.val ≤ j₂.val := h12; omega
    · exact le_rfl
  have hq_cut_le : ∀ j : Fin (d / 2), q_cut j ≤ m := fun j ↦ by
    dsimp only [q_cut]; split_ifs
    · exact billeraLeeRank_le e j.val
    · exact le_rfl
  have he_cut_le : e_cut ≤ e := fun a ↦ by
    conv_rhs => rw [← billeraLeeRankToExp_billeraLeeRank (k := d / 2) he_deg]
    rw [billeraLeeRankToExp_apply, billeraLeeRankToExp_apply]
    refine Finset.card_le_card fun j hj ↦ ?_
    have hqeq := (mem_filter.mp hj).2; dsimp only [q_cut] at hqeq
    split_ifs at hqeq
    · exact mem_filter.mpr ⟨mem_univ j, hqeq⟩
    · exact absurd hqeq (ne_of_gt a.isLt)
  have he_cut_mem := billeraLeeOrderIdeal_of_le hf he_cut_le he
  have he_cut_deg : e_cut.degree = e'.degree := by
    rw [degree_billeraLeeRankToExp]
    have hfilt : Finset.univ.filter (fun j : Fin (d / 2) ↦ q_cut j < m) =
        Finset.univ.filter (fun j : Fin (d / 2) ↦ j.val < e'.degree) := by
      ext j; simp only [mem_filter, mem_univ, true_and, q_cut]; split_ifs with hlt
      · simp only [hlt, iff_true]
        exact (billeraLeeRank_lt_m_iff e j.val).mpr (lt_of_lt_of_le hlt hdeg_le)
      · simp [hlt]
    rw [hfilt, card_fin_lt he'_deg]
  have hlex_cut : toLex e' ≤ toLex e_cut := by
    by_contra hgt
    obtain ⟨j, hj⟩ := exists_rank_lt_of_billeraLeeLt (k := d / 2) he'_deg
      (Or.inr ⟨he_cut_deg, not_le.mp hgt⟩)
    rw [billeraLeeRank_billeraLeeRankToExp hq_mono hq_le j,
      billeraLeeRank_billeraLeeRankToExp hq_cut_mono hq_cut_le j] at hj
    dsimp only [q_cut] at hj; split_ifs at hj with hlt
    · exact not_lt.mpr (hge j) hj
    · have hqm : q j = m := by
        rw [← billeraLeeRank_billeraLeeRankToExp (m := m) hq_mono hq_le j]
        exact (billeraLeeRank_eq_m_iff e' j.val).mpr (not_lt.mp hlt)
      omega
  refine ⟨billeraLeeOrderIdeal_lex_downward hf he_cut_deg.symm he_cut_mem hlex_cut, ?_⟩
  rcases eq_or_lt_of_le hdeg_le with hd_eq | hd_lt
  · have hcut_eq : e_cut = e := by
      conv_rhs => rw [← billeraLeeRankToExp_billeraLeeRank (k := d / 2) he_deg]
      dsimp only [e_cut]; congr 1; funext j
      dsimp only [q_cut]; split_ifs
      · rfl
      · exact ((billeraLeeRank_eq_m_iff e j.val).mpr (by omega)).symm
    rw [hcut_eq] at hlex_cut
    rcases eq_or_lt_of_le hlex_cut with hl | hl
    · exact Or.inl (toLex.injective hl)
    · exact Or.inr (Or.inr ⟨hd_eq, hl⟩)
  · exact Or.inr (Or.inl hd_lt)

private lemma shift_right_run {d m : ℕ} {e : Fin m →₀ ℕ}
    (j : Fin (d / 2)) (hj : billeraLeeRank e j.val < m) :
    ∃ q' : Fin (d / 2) → ℕ,
      Monotone q' ∧ (∀ r, q' r ≤ m) ∧
      (∀ r, billeraLeeRank e r.val ≤ q' r ∧ q' r ≤ billeraLeeRank e r.val + 1) ∧
      q' j = billeraLeeRank e j.val + 1 ∧
      billeraLeeFacet d m e \
        {⟨billeraLeePairLeft d m e j.val,
          Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e j))⟩} ⊆
        billeraLeeFacet d m (billeraLeeRankToExp q') := by
  let a := billeraLeeRank e j.val
  let q' : Fin (d / 2) → ℕ := fun r ↦
    if j ≤ r ∧ billeraLeeRank e r.val = a then a + 1 else billeraLeeRank e r.val
  have hq'_mono : Monotone q' := fun r₁ r₂ h12 ↦ by
    dsimp only [q']; have := monotone_billeraLeeRank e (Fin.le_def.mp h12)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have : billeraLeeRank e r₂.val ≠ a := fun h ↦ h2 ⟨h1.1.trans h12, h⟩; omega
    · omega
    · exact this
  have hq'_le : ∀ r, q' r ≤ m := fun r ↦ by
    dsimp only [q']; split_ifs
    · omega
    · exact billeraLeeRank_le e r.val
  refine ⟨q', hq'_mono, hq'_le, fun r ↦ by dsimp only [q']; split_ifs <;> omega,
    by simp [q', a], ?_⟩
  intro x hx; obtain ⟨hxF, hxne⟩ := mem_sdiff.mp hx; rw [mem_singleton] at hxne
  have hxne_val : x.val ≠ billeraLeePairLeft d m e j.val := fun hv ↦ hxne (Fin.ext hv)
  rcases mem_billeraLeeFacet_iff.mp hxF with ⟨r, hxr⟩ | hlast | h0
  · refine mem_billeraLeeFacet_iff.mpr (Or.inl ?_)
    have hrk := billeraLeeRank_billeraLeeRankToExp (m := m) hq'_mono hq'_le
    by_cases hcond : j ≤ r ∧ billeraLeeRank e r.val = a
    · rcases hxr with hleft | hright
      · have hjr_lt : j < r := lt_of_le_of_ne hcond.1 fun h ↦ hxne_val (h ▸ hleft)
        let rprev : Fin (d / 2) := ⟨r.val - 1, by omega⟩
        have hrprev_ge : j ≤ rprev := by
          rw [Fin.le_def]; have : j.val < r.val := hjr_lt; dsimp [rprev]; omega
        have hrprev_eq : billeraLeeRank e rprev.val = a := by
          have := monotone_billeraLeeRank e (Fin.le_def.mp hrprev_ge)
          have := monotone_billeraLeeRank e (show rprev.val ≤ r.val by dsimp [rprev]; omega); omega
        refine ⟨rprev, Or.inr ?_⟩
        rw [hleft, billeraLeePairLeft_def, billeraLeePairLeft_def, hrk rprev]
        simp only [q', hrprev_ge, hrprev_eq, and_self, ↓reduceIte, rprev]
        have : j.val < r.val := hjr_lt; omega
      · refine ⟨r, Or.inl ?_⟩
        rw [hright, billeraLeePairLeft_def, billeraLeePairLeft_def, hrk r]
        have ha : billeraLeeRank e r.val = a := hcond.2
        simp only [q', hcond.1, ha, and_self, ↓reduceIte]; omega
    · refine ⟨r, ?_⟩
      rwa [billeraLeePairLeft_def, hrk r, show q' r = billeraLeeRank e r.val by simp [q', hcond],
        ← billeraLeePairLeft_def]
  · exact mem_billeraLeeFacet_iff.mpr (Or.inr (Or.inl hlast))
  · exact mem_billeraLeeFacet_iff.mpr (Or.inr (Or.inr h0))

/-- **Billera--Lee shelling ridge property**: for every `e ∈ billeraLeeOrderIdeal d f` and every
restriction vertex `v ∈ billeraLeeRestriction d m e`, there exists an earlier
`e' ∈ billeraLeeOrderIdeal d f` (`billeraLeeLt e' e`) containing the ridge
`billeraLeeFacet d m e \ {v}`. -/
theorem billeraLee_shelling_ridge {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (he : e ∈ billeraLeeOrderIdeal d f)
    {v : Fin (billeraLeeG d f 1 + d + 1)}
    (hv : v ∈ billeraLeeRestriction d (billeraLeeG d f 1) e) :
    ∃ e' ∈ billeraLeeOrderIdeal d f, billeraLeeLt e' e ∧
      billeraLeeFacet d (billeraLeeG d f 1) e \ {v} ⊆
        billeraLeeFacet d (billeraLeeG d f 1) e' := by
  obtain ⟨j, hje, hv_val⟩ := mem_billeraLeeRestriction_iff.mp hv
  obtain ⟨q', hq'_mono, hq'_le, hq'_bds, hq'_j, hsub⟩ :=
    shift_right_run j ((billeraLeeRank_lt_m_iff e j.val).mpr hje)
  obtain ⟨he'_mem, he'_ord⟩ := mem_orderIdeal_and_le_of_rank_le hf he hq'_mono hq'_le
    (fun r ↦ (hq'_bds r).1)
  have hne : billeraLeeRankToExp q' ≠ e := fun h ↦ by
    have := billeraLeeRank_billeraLeeRankToExp (m := billeraLeeG d f 1) hq'_mono hq'_le j
    rw [h] at this; omega
  have hv_eq : v = ⟨billeraLeePairLeft d (billeraLeeG d f 1) e j.val,
      Nat.lt_trans (Nat.lt_succ_self _)
        (Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d (billeraLeeG d f 1) e j))⟩ :=
    Fin.ext hv_val
  exact ⟨billeraLeeRankToExp q', he'_mem, he'_ord.resolve_left hne, hv_eq.symm ▸ hsub⟩

private lemma shift_left_run {d m : ℕ} {e' : Fin m →₀ ℕ}
    (r : Fin (d / 2)) (hr : 1 ≤ billeraLeeRank e' r.val) :
    ∃ q'' : Fin (d / 2) → ℕ,
      Monotone q'' ∧ (∀ t, q'' t ≤ m) ∧
      (∀ t, q'' t = if t ≤ r ∧ billeraLeeRank e' t.val = billeraLeeRank e' r.val
        then billeraLeeRank e' r.val - 1 else billeraLeeRank e' t.val) ∧
      billeraLeeFacet d m e' \
        {⟨billeraLeePairLeft d m e' r.val + 1,
          Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e' r)⟩} ⊆
        billeraLeeFacet d m (billeraLeeRankToExp q'') := by
  let a := billeraLeeRank e' r.val
  let q'' : Fin (d / 2) → ℕ := fun t ↦
    if t ≤ r ∧ billeraLeeRank e' t.val = a then a - 1 else billeraLeeRank e' t.val
  have hq''_mono : Monotone q'' := fun t₁ t₂ h12 ↦ by
    dsimp only [q'']; have := monotone_billeraLeeRank e' (Fin.le_def.mp h12)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · have : billeraLeeRank e' t₁.val ≠ a := fun h ↦ h1 ⟨h12.trans h2.1, h⟩; omega
    · exact this
  have hq''_le : ∀ t, q'' t ≤ m := fun t ↦ by
    dsimp only [q'']; split_ifs
    · have := billeraLeeRank_le e' r.val; omega
    · exact billeraLeeRank_le e' t.val
  refine ⟨q'', hq''_mono, hq''_le, fun _ ↦ rfl, ?_⟩
  intro x hx; obtain ⟨hxF, hxne⟩ := mem_sdiff.mp hx; rw [mem_singleton] at hxne
  have hxne_val : x.val ≠ billeraLeePairLeft d m e' r.val + 1 := fun hv ↦ hxne (Fin.ext hv)
  rcases mem_billeraLeeFacet_iff.mp hxF with ⟨t, hxt⟩ | hlast | h0
  · refine mem_billeraLeeFacet_iff.mpr (Or.inl ?_)
    have hrk := billeraLeeRank_billeraLeeRankToExp (m := m) hq''_mono hq''_le
    by_cases hcond : t ≤ r ∧ billeraLeeRank e' t.val = a
    · rcases hxt with hleft | hright
      · refine ⟨t, Or.inr ?_⟩
        rw [hleft, billeraLeePairLeft_def, billeraLeePairLeft_def, hrk t]
        have ha : billeraLeeRank e' t.val = a := hcond.2
        simp only [q'', hcond.1, ha, and_self, ↓reduceIte]; omega
      · have htr_lt : t < r := lt_of_le_of_ne hcond.1 fun h ↦ hxne_val (h ▸ hright)
        let tnext : Fin (d / 2) := ⟨t.val + 1, by omega⟩
        have htnext_le : tnext ≤ r := by
          rw [Fin.le_def]; have : t.val < r.val := htr_lt; dsimp [tnext]; omega
        have htnext_eq : billeraLeeRank e' tnext.val = a := by
          have := monotone_billeraLeeRank e' (show t.val ≤ tnext.val by dsimp [tnext]; omega)
          have := monotone_billeraLeeRank e' (Fin.le_def.mp htnext_le); omega
        refine ⟨tnext, Or.inl ?_⟩
        rw [hright, billeraLeePairLeft_def, billeraLeePairLeft_def, hrk tnext]
        simp only [q'', htnext_le, htnext_eq, and_self, ↓reduceIte, tnext]; omega
    · refine ⟨t, ?_⟩
      rwa [billeraLeePairLeft_def, hrk t, show q'' t = billeraLeeRank e' t.val by simp [q'', hcond],
        ← billeraLeePairLeft_def]
  · exact mem_billeraLeeFacet_iff.mpr (Or.inr (Or.inl hlast))
  · exact mem_billeraLeeFacet_iff.mpr (Or.inr (Or.inr h0))

private lemma boundary_link_ridge_partner {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {e e' : Fin (billeraLeeG d f 1) →₀ ℕ}
    (he : e ∈ billeraLeeOrderIdeal d f)
    (hS : billeraLeeFacet d (billeraLeeG d f 1) e \
      billeraLeeRestriction d (billeraLeeG d f 1) e ⊆
      billeraLeeFacet d (billeraLeeG d f 1) e')
    {w : Fin (billeraLeeG d f 1 + d + 1)}
    (hwF' : w ∈ billeraLeeFacet d (billeraLeeG d f 1) e')
    (hwS : w ∉ billeraLeeFacet d (billeraLeeG d f 1) e \
      billeraLeeRestriction d (billeraLeeG d f 1) e) :
    ∃ e'' ∈ billeraLeeOrderIdeal d f, (e'' = e ∨ billeraLeeLt e'' e) ∧ e'' ≠ e' ∧
      billeraLeeFacet d (billeraLeeG d f 1) e' \ {w} ⊆
        billeraLeeFacet d (billeraLeeG d f 1) e'' := by
  let m := billeraLeeG d f 1
  have hS_right : ∀ j : Fin (d / 2),
      (⟨billeraLeePairLeft d m e j.val + 1,
        Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e j)⟩ : Fin (m + d + 1)) ∈
        billeraLeeFacet d m e \ billeraLeeRestriction d m e := fun j ↦ by
    refine mem_sdiff.mpr ⟨mem_billeraLeeFacet_iff.mpr (Or.inl ⟨j, Or.inr rfl⟩), fun hr ↦ ?_⟩
    obtain ⟨t, _, ht⟩ := mem_billeraLeeRestriction_iff.mp hr
    dsimp only at ht; rw [billeraLeePairLeft_def, billeraLeePairLeft_def] at ht
    rcases lt_trichotomy j t with hlt' | rfl | hgt'
    · have := monotone_billeraLeeRank e (Fin.le_def.mp hlt'.le); have : j.val < t.val := hlt'; omega
    · omega
    · have := monotone_billeraLeeRank e (Fin.le_def.mp hgt'.le); have : t.val < j.val := hgt'; omega
  have hbds := billeraLeeRank_bounds_of_right_endpoints_mem fun j ↦ hS (hS_right j)
  have hlast_S : Fin.last (m + d) ∈ billeraLeeFacet d m e \ billeraLeeRestriction d m e :=
    mem_sdiff.mpr ⟨mem_billeraLeeFacet_iff.mpr (Or.inr (Or.inl rfl)), fun hr ↦ by
      obtain ⟨t, _, ht⟩ := mem_billeraLeeRestriction_iff.mp hr
      have := billeraLeePairLeft_succ_lt d m e t; simp only [Fin.val_last] at ht; omega⟩
  have hzero_S : d % 2 = 1 → (0 : Fin (m + d + 1)) ∈
      billeraLeeFacet d m e \ billeraLeeRestriction d m e := fun hodd ↦
    mem_sdiff.mpr ⟨mem_billeraLeeFacet_iff.mpr (Or.inr (Or.inr ⟨hodd, rfl⟩)), fun hr ↦ by
      obtain ⟨t, _, ht⟩ := mem_billeraLeeRestriction_iff.mp hr
      simp only [Fin.val_zero, billeraLeePairLeft_def] at ht; omega⟩
  rcases mem_billeraLeeFacet_iff.mp hwF' with ⟨r, hwr⟩ | hlast | ⟨hodd, h0⟩
  · have hbr := hbds r
    rcases (by omega : billeraLeeRank e' r.val = billeraLeeRank e r.val ∨
        billeraLeeRank e' r.val = billeraLeeRank e r.val + 1) with heq | hsucc
    · have hw_left : w.val = billeraLeePairLeft d m e' r.val := hwr.resolve_right fun hr ↦ hwS <| by
        have hw_eq : w = ⟨billeraLeePairLeft d m e r.val + 1,
            Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e r)⟩ := by
          ext; dsimp only; rw [hr, billeraLeePairLeft_def, billeraLeePairLeft_def, heq]
        exact hw_eq ▸ hS_right r
      have hr_lt_m : billeraLeeRank e' r.val < m := by
        by_contra hge
        have hrm : billeraLeeRank e r.val = m := by have := billeraLeeRank_le e r.val; omega
        refine hwS (mem_sdiff.mpr ⟨mem_billeraLeeFacet_iff.mpr
          (Or.inl ⟨r, Or.inl (by rw [hw_left, billeraLeePairLeft_def, billeraLeePairLeft_def,
            heq])⟩),
          fun hres ↦ ?_⟩)
        obtain ⟨t, hte, htval⟩ := mem_billeraLeeRestriction_iff.mp hres
        rw [hw_left, billeraLeePairLeft_def, billeraLeePairLeft_def, heq] at htval
        have htm := (billeraLeeRank_lt_m_iff e t.val).mpr hte
        rcases lt_trichotomy t r with htr | rfl | hrt
        · have : t.val < r.val := htr; omega
        · omega
        · have := monotone_billeraLeeRank e (Fin.le_def.mp hrt.le)
          have : r.val < t.val := hrt; omega
      obtain ⟨q'', hq''_mono, hq''_le, hq''_bds, hq''_r, hsub⟩ := shift_right_run r hr_lt_m
      obtain ⟨he''_mem, he''_ord⟩ := mem_orderIdeal_and_le_of_rank_le hf he hq''_mono hq''_le
        (fun t ↦ (hbds t).1.trans (hq''_bds t).1)
      have hne : billeraLeeRankToExp q'' ≠ e' := fun h ↦ by
        have := billeraLeeRank_billeraLeeRankToExp (m := m) hq''_mono hq''_le r
        rw [h] at this; omega
      have hw_eq : w = ⟨billeraLeePairLeft d m e' r.val,
          Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e' r))⟩ :=
        Fin.ext hw_left
      exact ⟨billeraLeeRankToExp q'', he''_mem, he''_ord, hne, hw_eq.symm ▸ hsub⟩
    · have hw_right : w.val = billeraLeePairLeft d m e' r.val + 1 :=
        hwr.resolve_left fun hl ↦ hwS <| by
          have hw_eq : w = ⟨billeraLeePairLeft d m e r.val + 1,
              Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e r)⟩ := by
            ext; dsimp only; rw [hl, billeraLeePairLeft_def, billeraLeePairLeft_def, hsucc]; omega
          exact hw_eq ▸ hS_right r
      obtain ⟨q'', hq''_mono, hq''_le, hq''_eq, hsub⟩ :=
        shift_left_run (d := d) (m := m) (e' := e') r (by rw [hsucc]; omega)
      have hge_e : ∀ t : Fin (d / 2), billeraLeeRank e t.val ≤ q'' t := fun t ↦ by
        rw [hq''_eq t]; split_ifs with hcond
        · have := monotone_billeraLeeRank e (Fin.le_def.mp hcond.1); omega
        · exact (hbds t).1
      obtain ⟨he''_mem, he''_ord⟩ := mem_orderIdeal_and_le_of_rank_le hf he hq''_mono hq''_le hge_e
      have hne : billeraLeeRankToExp q'' ≠ e' := fun h ↦ by
        have h1 := billeraLeeRank_billeraLeeRankToExp (m := m) hq''_mono hq''_le r
        have h2 := hq''_eq r; rw [h] at h1
        simp only [le_refl, and_self, ↓reduceIte] at h2; omega
      have hw_eq : w = ⟨billeraLeePairLeft d m e' r.val + 1,
          Nat.lt_succ_of_lt (billeraLeePairLeft_succ_lt d m e' r)⟩ :=
        Fin.ext hw_right
      exact ⟨billeraLeeRankToExp q'', he''_mem, he''_ord, hne, hw_eq.symm ▸ hsub⟩
  · have hw_last : w = Fin.last (m + d) := Fin.ext (hlast.trans (Fin.val_last (m + d)).symm)
    exact absurd (hw_last ▸ hlast_S) hwS
  · have hw_zero : w = 0 := Fin.ext (h0.trans (Fin.val_zero _).symm)
    exact absurd (hw_zero ▸ hzero_S hodd) hwS

end Shelling

/-! ### 2. Boundary simplicial complex, McMullen--Walkup `h`-polynomial, and exact `f`-vector -/

section BoundaryFVector

/-- The family of `(d + 1)`-element Billera--Lee facets attached to `(d, f)`. -/
noncomputable def billeraLeeFacets (d : ℕ) (f : ℕ → ℤ) :
    Finset (Finset (Fin (billeraLeeG d f 1 + d + 1))) :=
  (billeraLeeOrderIdeal d f).image (billeraLeeFacet d (billeraLeeG d f 1))

/-- Downward closure of a facet family `ℱ`. -/
def simplicialBallFaces {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ℱ.biUnion Finset.powerset

/-- Boundary ridges of a facet family `ℱ` in dimension `d`: `d`-element faces contained in a
unique facet of `ℱ`. -/
def simplicialBoundaryRidges {n : ℕ} (d : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  (simplicialBallFaces ℱ).filter fun G ↦ G.card = d ∧ (ℱ.filter fun F ↦ G ⊆ F).card = 1

/-- Combinatorial boundary of a facet family `ℱ` in dimension `d`: downward closure of its
boundary ridges. -/
def simplicialBoundaryFaces {n : ℕ} (d : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  (simplicialBoundaryRidges d ℱ).biUnion Finset.powerset

/-- All faces of the Billera--Lee simplicial `d`-ball attached to `(d, f)`. -/
noncomputable def billeraLeeBallFaces (d : ℕ) (f : ℕ → ℤ) :
    Finset (Finset (Fin (billeraLeeG d f 1 + d + 1))) :=
  simplicialBallFaces (billeraLeeFacets d f)

/-- Boundary ridges (`d`-element faces in a unique facet) of the Billera--Lee `d`-ball. -/
noncomputable def billeraLeeBoundaryRidges (d : ℕ) (f : ℕ → ℤ) :
    Finset (Finset (Fin (billeraLeeG d f 1 + d + 1))) :=
  simplicialBoundaryRidges d (billeraLeeFacets d f)

/-- All faces of the combinatorial boundary `∂ℬ` of the Billera--Lee `d`-ball. -/
noncomputable def billeraLeeBoundaryFaces (d : ℕ) (f : ℕ → ℤ) :
    Finset (Finset (Fin (billeraLeeG d f 1 + d + 1))) :=
  simplicialBoundaryFaces d (billeraLeeFacets d f)

/-- The combinatorial boundary `∂ℬ` packaged as a `CombPolytope` of dimension `d`. -/
noncomputable def billeraLeeBoundaryCombPolytope (d : ℕ) (f : ℕ → ℤ) :
    CombPolytope (Fin (billeraLeeG d f 1 + d + 1)) :=
  ⟨d, billeraLeeBoundaryFaces d f⟩

/-- Definitional unfolding of `CombPolytope.billeraLeeBoundaryCombPolytope`. -/
theorem billeraLeeBoundaryCombPolytope_def (d : ℕ) (f : ℕ → ℤ) :
    billeraLeeBoundaryCombPolytope d f = ⟨d, billeraLeeBoundaryFaces d f⟩ := by rfl

/-- The dimension of `billeraLeeBoundaryCombPolytope d f` is `d`. -/
@[simp]
theorem dim_billeraLeeBoundaryCombPolytope (d : ℕ) (f : ℕ → ℤ) :
    (billeraLeeBoundaryCombPolytope d f).dim = d := by rfl

/-- The nerve of `billeraLeeBoundaryCombPolytope d f` is `billeraLeeBoundaryFaces d f`. -/
@[simp]
theorem nerve_billeraLeeBoundaryCombPolytope (d : ℕ) (f : ℕ → ℤ) :
    (billeraLeeBoundaryCombPolytope d f).nerve = billeraLeeBoundaryFaces d f := by rfl

/-- The nerve of `billeraLeeBoundaryCombPolytope d f` is downward closed. -/
theorem isDownwardClosed_billeraLeeBoundaryCombPolytope (d : ℕ) (f : ℕ → ℤ) :
    (billeraLeeBoundaryCombPolytope d f).IsDownwardClosed :=
  CombPolytope.isDownwardClosed_iff.mpr fun _ _ hσ hτσ ↦ by
    simp only [nerve_billeraLeeBoundaryCombPolytope, billeraLeeBoundaryFaces,
      simplicialBoundaryFaces, mem_biUnion, mem_powerset] at hσ ⊢
    obtain ⟨G, hG, hσG⟩ := hσ; exact ⟨G, hG, hτσ.trans hσG⟩

/-- Every face of `billeraLeeBoundaryCombPolytope d f` extends to a `d`-element boundary ridge. -/
theorem pure_billeraLeeBoundaryCombPolytope (d : ℕ) (f : ℕ → ℤ) :
    ∀ ⦃σ : Finset (Fin (billeraLeeG d f 1 + d + 1))⦄,
      σ ∈ (billeraLeeBoundaryCombPolytope d f).nerve →
      ∃ τ ∈ (billeraLeeBoundaryCombPolytope d f).nerve, σ ⊆ τ ∧ τ.card = d := fun _ hσ ↦ by
  simp only [nerve_billeraLeeBoundaryCombPolytope, billeraLeeBoundaryFaces,
    simplicialBoundaryFaces, mem_biUnion, mem_powerset] at hσ ⊢
  obtain ⟨G, hG, hσG⟩ := hσ
  exact ⟨G, ⟨G, hG, Subset.rfl⟩, hσG, (mem_filter.mp hG).2.1⟩

private lemma poly_sum_interval_step {α : Type*} [DecidableEq α] {F A : Finset α}
    (hAF : A ⊆ F) {d : ℕ} (hF : F.card = d + 1) :
    (Polynomial.X - 1 : Polynomial ℤ) *
      ∑ σ ∈ F.powerset.filter (fun σ ↦ A ⊆ σ ∧ σ ≠ F),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card) =
      Polynomial.X ^ (F.card - A.card) - 1 := by
  let S := F \ A
  have hbij : ∑ σ ∈ F.powerset.filter (fun σ ↦ A ⊆ σ ∧ σ ≠ F),
      (Polynomial.X - 1 : Polynomial ℤ) ^ (d + 1 - σ.card) =
      ∑ τ ∈ S.powerset.erase S, (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card) := by
    refine Finset.sum_bij (fun σ _ ↦ σ \ A) ?_ ?_ ?_ ?_
    · intro σ hσ; obtain ⟨hσF, hAσ, hne⟩ := mem_filter.mp hσ
      refine mem_erase.mpr ⟨fun heq ↦ hne ?_,
        mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp hσF) Subset.rfl)⟩
      rw [← Finset.sdiff_union_of_subset hAσ, heq, Finset.sdiff_union_of_subset hAF]
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      rw [← Finset.sdiff_union_of_subset (mem_filter.mp hσ₁).2.1, heq,
        Finset.sdiff_union_of_subset (mem_filter.mp hσ₂).2.1]
    · intro τ hτ; obtain ⟨hne, hτS⟩ := mem_erase.mp hτ; have hτS' := mem_powerset.mp hτS
      have hdisj : Disjoint τ A := Disjoint.mono_left hτS' Finset.sdiff_disjoint
      refine ⟨τ ∪ A, mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hτS'.trans sdiff_subset) hAF),
        subset_union_right, fun heq ↦ hne (by rw [← Finset.union_sdiff_cancel_right hdisj, heq])⟩,
        Finset.union_sdiff_cancel_right hdisj⟩
    · intro σ hσ; obtain ⟨hσF, hAσ, _⟩ := mem_filter.mp hσ
      have := Finset.card_le_card (mem_powerset.mp hσF)
      have := Finset.card_sdiff_of_subset hAσ
      have := Finset.card_le_card hAσ
      have hScard : S.card = F.card - A.card := Finset.card_sdiff_of_subset hAF
      congr 1; omega
  rw [Finset.mul_sum]
  have hpow : ∑ σ ∈ F.powerset.filter (fun σ ↦ A ⊆ σ ∧ σ ≠ F),
      (Polynomial.X - 1 : Polynomial ℤ) * (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card) =
      ∑ σ ∈ F.powerset.filter (fun σ ↦ A ⊆ σ ∧ σ ≠ F),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (d + 1 - σ.card) :=
    Finset.sum_congr rfl fun σ hσ ↦ by
      obtain ⟨hσF, _, hne⟩ := mem_filter.mp hσ
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hσF, hne⟩)
      rw [← pow_succ', show d - σ.card + 1 = d + 1 - σ.card by omega]
  rw [hpow, hbij]
  have hfull : ∑ τ ∈ S.powerset, (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card) =
      Polynomial.X ^ S.card := by
    have hgrp := Finset.sum_fiberwise_of_maps_to (s := S.powerset) (t := range (S.card + 1))
      (g := Finset.card) (f := fun τ ↦ (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card))
      fun τ hτ ↦ mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (mem_powerset.mp hτ)))
    rw [← hgrp]
    have hbin := ((Commute.all (1 : Polynomial ℤ) (Polynomial.X - 1)).add_pow S.card)
    simp only [one_pow, one_mul, add_sub_cancel] at hbin; rw [hbin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : (S.powerset.filter fun τ ↦ τ.card = k).card = S.card.choose k := by
      rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    trans ∑ _τ ∈ S.powerset.filter (fun τ ↦ τ.card = k),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - k)
    · exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]
    · rw [Finset.sum_const, hc, nsmul_eq_mul]; ring
  rw [← Finset.add_sum_erase _ _ (mem_powerset.mpr Subset.rfl), Nat.sub_self, pow_zero] at hfull
  rw [← Finset.card_sdiff_of_subset hAF]; linear_combination hfull

private lemma poly_X_sub_one_mul_sum_Icc {a b : ℕ} (hab : a ≤ b) :
    (Polynomial.X - 1 : Polynomial ℤ) *
      (∑ i ∈ Finset.Icc a b, (Polynomial.X : Polynomial ℤ) ^ i) =
      Polynomial.X ^ (b + 1) - Polynomial.X ^ a := by
  induction b, hab using Nat.le_induction with
  | base => simp [Finset.Icc_self]; ring
  | succ k hak ih => rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hak), mul_add, ih]; ring

private lemma poly_step_diff {α : Type*} [DecidableEq α] {F R : Finset α}
    (hRF : R ⊆ F) {d : ℕ} (hF : F.card = d + 1) (hR : R.card ≤ d / 2) :
    (∑ σ ∈ F.powerset.filter (fun σ ↦ R ⊆ σ ∧ σ ≠ F),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card)) -
      (∑ σ ∈ F.powerset.filter (fun σ ↦ F \ R ⊆ σ ∧ σ ≠ F),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card)) =
      ∑ i ∈ Finset.Icc R.card (d - R.card), (Polynomial.X : Polynomial ℤ) ^ i := by
  have hne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := fun h ↦ by
    have := congrArg (fun p : Polynomial ℤ ↦ p.eval 0) h; simp at this
  apply mul_left_cancel₀ hne
  rw [mul_sub, poly_sum_interval_step hRF hF, poly_sum_interval_step Finset.sdiff_subset hF,
    poly_X_sub_one_mul_sum_Icc (by omega)]
  have := Finset.card_sdiff_of_subset hRF; have := Finset.card_le_card hRF
  rw [show F.card - R.card = d - R.card + 1 by omega, show F.card - (F \ R).card = R.card by omega]
  ring

private lemma boundaryFaces_singleton {n d : ℕ} {F : Finset (Fin n)} (hF : F.card = d + 1) :
    simplicialBoundaryFaces d {F} = F.powerset.erase F := by
  ext σ
  simp only [simplicialBoundaryFaces, simplicialBoundaryRidges, simplicialBallFaces,
    mem_biUnion, mem_filter, mem_singleton, mem_powerset, mem_erase]
  constructor
  · rintro ⟨G, ⟨⟨_, rfl, hGF⟩, hGcard, _⟩, hσG⟩
    exact ⟨fun h ↦ by have := h ▸ Finset.card_le_card hσG; omega, hσG.trans hGF⟩
  · rintro ⟨hne, hσF⟩
    obtain ⟨v, hvF, hvσ⟩ : ∃ v ∈ F, v ∉ σ := by
      by_contra h; push Not at h; exact hne (Subset.antisymm hσF h)
    refine ⟨F.erase v, ⟨⟨F, rfl, erase_subset v F⟩, ?_, ?_⟩, subset_erase.mpr ⟨hσF, hvσ⟩⟩
    · rw [Finset.card_erase_of_mem hvF, hF]; omega
    · simp only [Finset.filter_singleton, erase_subset v F, ↓reduceIte, card_singleton]

private lemma facets_insert_erase_eq {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ)} (hTM : T ⊆ billeraLeeOrderIdeal d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (heT : e ∈ T) :
    billeraLeeFacet d (billeraLeeG d f 1) e ∉
        (T.erase e).image (billeraLeeFacet d (billeraLeeG d f 1)) ∧
      T.image (billeraLeeFacet d (billeraLeeG d f 1)) =
        insert (billeraLeeFacet d (billeraLeeG d f 1) e)
          ((T.erase e).image (billeraLeeFacet d (billeraLeeG d f 1))) := by
  let m := billeraLeeG d f 1
  have he_deg := degree_le_of_mem_billeraLeeOrderIdeal hf (hTM heT)
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨e', he'T', heq⟩ := mem_image.mp h
    obtain ⟨hne, he'T⟩ := mem_erase.mp he'T'
    exact hne (billeraLeeFacet_injOn d m
      (degree_le_of_mem_billeraLeeOrderIdeal hf (hTM he'T)) he_deg heq)
  · ext G; simp only [mem_image, mem_insert, mem_erase]
    refine ⟨fun ⟨x, hxT, h⟩ ↦ (eq_or_ne x e).elim (fun hxe ↦ Or.inl (hxe ▸ h.symm))
      (fun hne ↦ Or.inr ⟨x, ⟨hne, hxT⟩, h⟩),
      fun h ↦ h.elim (fun hG ↦ ⟨e, heT, hG.symm⟩) (fun ⟨x, ⟨_, hxT⟩, h⟩ ↦ ⟨x, hxT, h⟩)⟩

private lemma ridge_erase_mem_prev_of_mem_restriction {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f)
    {T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ)} (hTM : T ⊆ billeraLeeOrderIdeal d f)
    (hTdown : ∀ x ∈ T, ∀ y ∈ billeraLeeOrderIdeal d f, billeraLeeLt y x → y ∈ T)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (heT : e ∈ T)
    {v : Fin (billeraLeeG d f 1 + d + 1)}
    (hv : v ∈ billeraLeeRestriction d (billeraLeeG d f 1) e) :
    (billeraLeeFacet d (billeraLeeG d f 1) e).erase v ∈
      simplicialBoundaryRidges d ((T.erase e).image (billeraLeeFacet d (billeraLeeG d f 1))) := by
  let m := billeraLeeG d f 1
  let ℱ := T.image (billeraLeeFacet d m)
  let ℱ' := (T.erase e).image (billeraLeeFacet d m)
  let F := billeraLeeFacet d m e
  obtain ⟨hF_not_ℱ', hℱ_eq⟩ := facets_insert_erase_eq hf hTM heT
  change F ∉ ℱ' at hF_not_ℱ'
  change ℱ = insert F ℱ' at hℱ_eq
  have hℱ_card : ∀ G ∈ ℱ, G.card = d + 1 := fun G hG ↦ by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hG; exact card_billeraLeeFacet d m x
  have hℱ_gale : ∀ G ∈ ℱ, IsGaleEvenSubset G := fun G hG ↦ by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hG; exact isGaleEvenSubset_billeraLeeFacet d m x
  obtain ⟨e', he'M, he'lt, hsub⟩ := billeraLee_shelling_ridge hf (hTM heT) hv
  have he'T' : e' ∈ T.erase e := mem_erase.mpr
    ⟨fun h ↦ billeraLeeLt_irrefl e (h ▸ he'lt), hTdown e heT e' he'M he'lt⟩
  have hF'mem : billeraLeeFacet d m e' ∈ ℱ' := mem_image.mpr ⟨e', he'T', rfl⟩
  have hsub' : F.erase v ⊆ billeraLeeFacet d m e' :=
    (show F.erase v = F \ {v} by ext x; simp [and_comm]) ▸ hsub
  have hGcard : (F.erase v).card = d := by
    rw [Finset.card_erase_of_mem (billeraLeeRestriction_subset_facet d m e hv),
      card_billeraLeeFacet]; omega
  have hle2 := card_filter_isGaleEvenSubset_supset_le_two hℱ_card hℱ_gale hGcard
  have hfilt : ℱ.filter (F.erase v ⊆ ·) = insert F (ℱ'.filter (F.erase v ⊆ ·)) := by
    rw [hℱ_eq, Finset.filter_insert,
      ite_eq_left_iff.mpr fun h ↦ absurd (erase_subset v F) h]
  rw [hfilt, Finset.card_insert_of_notMem (fun h ↦ hF_not_ℱ' (mem_filter.mp h).1)] at hle2
  have hge1 : 1 ≤ (ℱ'.filter (F.erase v ⊆ ·)).card :=
    Finset.card_pos.mpr ⟨billeraLeeFacet d m e', mem_filter.mpr ⟨hF'mem, hsub'⟩⟩
  have hcard1 : (ℱ'.filter (F.erase v ⊆ ·)).card = 1 := by omega
  refine mem_filter.mpr ⟨?_, hGcard, hcard1⟩
  exact mem_biUnion.mpr ⟨billeraLeeFacet d m e', hF'mem, mem_powerset.mpr hsub'⟩

private lemma ridge_erase_mem_curr_of_mem_sdiff {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f)
    {T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ)} (hTM : T ⊆ billeraLeeOrderIdeal d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (heT : e ∈ T)
    (he_max : ∀ e' ∈ T, e' ≠ e → billeraLeeLt e' e)
    {v : Fin (billeraLeeG d f 1 + d + 1)}
    (hv : v ∈ billeraLeeFacet d (billeraLeeG d f 1) e \
      billeraLeeRestriction d (billeraLeeG d f 1) e) :
    (billeraLeeFacet d (billeraLeeG d f 1) e).erase v ∈
      simplicialBoundaryRidges d (T.image (billeraLeeFacet d (billeraLeeG d f 1))) := by
  let m := billeraLeeG d f 1
  let ℱ := T.image (billeraLeeFacet d m)
  let ℱ' := (T.erase e).image (billeraLeeFacet d m)
  let F := billeraLeeFacet d m e
  have he_deg := degree_le_of_mem_billeraLeeOrderIdeal hf (hTM heT)
  have hℱ_eq := (facets_insert_erase_eq hf hTM heT).2
  have hvF := (mem_sdiff.mp hv).1; have hvR := (mem_sdiff.mp hv).2
  have hGcard : (F.erase v).card = d := by
    rw [Finset.card_erase_of_mem hvF, card_billeraLeeFacet]; omega
  have hno' : ℱ'.filter (F.erase v ⊆ ·) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro F' hF' hsub
    obtain ⟨e', he'T', rfl⟩ := mem_image.mp hF'; obtain ⟨hne, he'T⟩ := mem_erase.mp he'T'
    obtain ⟨u, huR, huF'⟩ := billeraLee_shelling_inter he_deg (he_max e' he'T hne)
    exact huF' (hsub (mem_erase.mpr
      ⟨fun h ↦ hvR (h ▸ huR), billeraLeeRestriction_subset_facet d m e huR⟩))
  have hfilt : ℱ.filter (F.erase v ⊆ ·) = {F} := by
    rw [show ℱ = insert F ℱ' from hℱ_eq, Finset.filter_insert,
      ite_eq_left_iff.mpr fun h ↦ absurd (erase_subset v F) h, hno', insert_empty_eq]
  refine mem_filter.mpr ⟨?_, hGcard, by rw [hfilt, card_singleton]⟩
  exact mem_biUnion.mpr ⟨F, hℱ_eq ▸ mem_insert_self F ℱ', mem_powerset.mpr (erase_subset v F)⟩

private abbrev shellingAddedFaces (d m : ℕ) (e : Fin m →₀ ℕ) :
    Finset (Finset (Fin (m + d + 1))) :=
  (billeraLeeFacet d m e).powerset.filter fun σ ↦
    billeraLeeRestriction d m e ⊆ σ ∧ σ ≠ billeraLeeFacet d m e

private abbrev shellingRemovedFaces (d m : ℕ) (e : Fin m →₀ ℕ) :
    Finset (Finset (Fin (m + d + 1))) :=
  (billeraLeeFacet d m e).powerset.filter fun σ ↦
    billeraLeeFacet d m e \ billeraLeeRestriction d m e ⊆ σ ∧ σ ≠ billeraLeeFacet d m e

private lemma boundaryFaces_shelling_disjoint_added {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f)
    {T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ)} (hTM : T ⊆ billeraLeeOrderIdeal d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (heT : e ∈ T)
    (he_max : ∀ e' ∈ T, e' ≠ e → billeraLeeLt e' e) :
    Disjoint
      (simplicialBoundaryFaces d ((T.erase e).image (billeraLeeFacet d (billeraLeeG d f 1))))
      (shellingAddedFaces d (billeraLeeG d f 1) e) := by
  have he_deg := degree_le_of_mem_billeraLeeOrderIdeal hf (hTM heT)
  rw [Finset.disjoint_left]; intro σ hσ1 hσ2
  rw [simplicialBoundaryFaces, mem_biUnion] at hσ1
  obtain ⟨G, hG, hσG⟩ := hσ1
  rw [simplicialBoundaryRidges, mem_filter] at hG
  rw [simplicialBallFaces, mem_biUnion] at hG
  obtain ⟨⟨F', hF', hGF'⟩, _, _⟩ := hG
  obtain ⟨e', he'T', rfl⟩ := mem_image.mp hF'; obtain ⟨hne, he'T⟩ := mem_erase.mp he'T'
  obtain ⟨u, huR, huF'⟩ := billeraLee_shelling_inter he_deg (he_max e' he'T hne)
  exact huF' ((mem_powerset.mp hGF') ((mem_powerset.mp hσG) ((mem_filter.mp hσ2).2.1 huR)))

private lemma boundaryFaces_shelling_removed_subset {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f)
    {T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ)} (hTM : T ⊆ billeraLeeOrderIdeal d f)
    (hTdown : ∀ x ∈ T, ∀ y ∈ billeraLeeOrderIdeal d f, billeraLeeLt y x → y ∈ T)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (heT : e ∈ T) :
    shellingRemovedFaces d (billeraLeeG d f 1) e ⊆
      simplicialBoundaryFaces d ((T.erase e).image (billeraLeeFacet d (billeraLeeG d f 1))) := by
  intro σ hσ; obtain ⟨hσF, hSσ, hne⟩ := mem_filter.mp hσ
  obtain ⟨v, hvF, hvσ⟩ : ∃ v ∈ billeraLeeFacet d (billeraLeeG d f 1) e, v ∉ σ := by
    by_contra h; push Not at h; exact hne (Subset.antisymm (mem_powerset.mp hσF) h)
  have hvR : v ∈ billeraLeeRestriction d (billeraLeeG d f 1) e := by
    by_contra hvR'; exact hvσ (hSσ (mem_sdiff.mpr ⟨hvF, hvR'⟩))
  rw [simplicialBoundaryFaces, mem_biUnion]
  exact ⟨(billeraLeeFacet d (billeraLeeG d f 1) e).erase v,
    ridge_erase_mem_prev_of_mem_restriction hf hTM hTdown heT hvR,
    mem_powerset.mpr (subset_erase.mpr ⟨mem_powerset.mp hσF, hvσ⟩)⟩

private lemma boundaryFaces_shelling_step_subset {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f)
    {T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ)} (hTM : T ⊆ billeraLeeOrderIdeal d f)
    (hTdown : ∀ x ∈ T, ∀ y ∈ billeraLeeOrderIdeal d f, billeraLeeLt y x → y ∈ T)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (heT : e ∈ T) :
    simplicialBoundaryFaces d (T.image (billeraLeeFacet d (billeraLeeG d f 1))) ⊆
      (simplicialBoundaryFaces d ((T.erase e).image (billeraLeeFacet d (billeraLeeG d f 1))) \
        shellingRemovedFaces d (billeraLeeG d f 1) e) ∪
      shellingAddedFaces d (billeraLeeG d f 1) e := by
  let m := billeraLeeG d f 1
  let ℱ := T.image (billeraLeeFacet d m); let ℱ' := (T.erase e).image (billeraLeeFacet d m)
  let F := billeraLeeFacet d m e; let R := billeraLeeRestriction d m e; let S := F \ R
  have heM := hTM heT; have hFcard : F.card = d + 1 := card_billeraLeeFacet d m e
  obtain ⟨hF_not_ℱ', hℱ_eq⟩ := facets_insert_erase_eq hf hTM heT
  change F ∉ ℱ' at hF_not_ℱ'
  change ℱ = insert F ℱ' at hℱ_eq
  intro σ hσ; rw [mem_union, mem_sdiff]
  rw [simplicialBoundaryFaces, mem_biUnion] at hσ
  obtain ⟨G, hG, hσG⟩ := hσ
  have hσG' := mem_powerset.mp hσG
  rw [simplicialBoundaryRidges, mem_filter] at hG
  obtain ⟨_, hGcard, hG1⟩ := hG
  change (ℱ.filter (G ⊆ ·)).card = 1 at hG1
  by_cases hGF : G ⊆ F
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hGF, hFcard, hGcard]; omega)
    have hvFG : v ∈ F \ G := hv.symm ▸ mem_singleton_self v
    have hvF := (mem_sdiff.mp hvFG).1; have hvG := (mem_sdiff.mp hvFG).2
    have hGeq : G = F.erase v := by
      ext x; simp only [mem_erase]
      refine ⟨fun hx ↦ ⟨fun h ↦ hvG (h ▸ hx), hGF hx⟩, fun ⟨hne, hxF⟩ ↦ ?_⟩
      by_contra hxG; exact hne (mem_singleton.mp (hv ▸ mem_sdiff.mpr ⟨hxF, hxG⟩))
    have hvS : v ∈ S := mem_sdiff.mpr ⟨hvF, fun hvR ↦ by
      have hrr := ridge_erase_mem_prev_of_mem_restriction hf hTM hTdown heT hvR
      rw [simplicialBoundaryRidges, mem_filter] at hrr
      rw [simplicialBallFaces, mem_biUnion] at hrr
      obtain ⟨⟨F', hF', hsub⟩, _, _⟩ := hrr
      change F' ∈ ℱ' at hF'
      have hFF' : F ≠ F' := fun h ↦ hF_not_ℱ' (h ▸ hF')
      have h2 : 2 ≤ (ℱ.filter (G ⊆ ·)).card :=
        (Finset.card_pair hFF').symm.le.trans (Finset.card_le_card
          fun X hX ↦ by
            rcases mem_insert.mp hX with rfl | hX'
            · exact mem_filter.mpr ⟨hℱ_eq ▸ mem_insert_self F ℱ', hGF⟩
            · rw [mem_singleton.mp hX']
              exact mem_filter.mpr
                ⟨hℱ_eq ▸ mem_insert_of_mem hF', hGeq ▸ mem_powerset.mp hsub⟩)
      omega⟩
    have hσF := hσG'.trans hGF; have hσne : σ ≠ F := fun h ↦ hvG (hσG' (h ▸ hvF))
    by_cases hRσ : R ⊆ σ
    · exact Or.inr (mem_filter.mpr ⟨mem_powerset.mpr hσF, hRσ, hσne⟩)
    · refine Or.inl ⟨?_, fun hrem ↦ hvG (hσG' ((mem_filter.mp hrem).2.1 hvS))⟩
      obtain ⟨u, huR, huσ⟩ : ∃ u ∈ R, u ∉ σ := by by_contra h; push Not at h; exact hRσ h
      rw [simplicialBoundaryFaces, mem_biUnion]
      exact ⟨F.erase u, ridge_erase_mem_prev_of_mem_restriction hf hTM hTdown heT huR,
        mem_powerset.mpr (subset_erase.mpr ⟨hσF, huσ⟩)⟩
  · have hfilt : ℱ.filter (G ⊆ ·) = ℱ'.filter (G ⊆ ·) := by
      rw [show ℱ = insert F ℱ' from hℱ_eq, Finset.filter_insert,
        ite_eq_right_iff.mpr fun h ↦ absurd h hGF]
    have hG1' : (ℱ'.filter (G ⊆ ·)).card = 1 := hfilt ▸ hG1
    obtain ⟨F', hF'mem⟩ := Finset.card_eq_one.mp hG1'
    obtain ⟨hF'ℱ', hGF'⟩ := mem_filter.mp (hF'mem.symm ▸ mem_singleton_self F')
    refine Or.inl ⟨?_, fun hrem ↦ ?_⟩
    · rw [simplicialBoundaryFaces, mem_biUnion]
      refine ⟨G, mem_filter.mpr ⟨?_, hGcard, hG1'⟩, hσG⟩
      exact mem_biUnion.mpr ⟨F', hF'ℱ', mem_powerset.mpr hGF'⟩
    · have hSσ := (mem_filter.mp hrem).2.1
      obtain ⟨e', he'T', rfl⟩ := mem_image.mp hF'ℱ'; obtain ⟨_, he'T⟩ := mem_erase.mp he'T'
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hGF', card_billeraLeeFacet, hGcard]; omega)
      have hwFG : w ∈ billeraLeeFacet d m e' \ G := hw.symm ▸ mem_singleton_self w
      have hwF' := (mem_sdiff.mp hwFG).1; have hwG := (mem_sdiff.mp hwFG).2
      have hGeq' : G = billeraLeeFacet d m e' \ {w} := by
        ext x; simp only [mem_sdiff, mem_singleton]
        refine ⟨fun hx ↦ ⟨hGF' hx, fun h ↦ hwG (h ▸ hx)⟩, fun ⟨hxF', hxw⟩ ↦ ?_⟩
        by_contra hxG; exact hxw (mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hxF', hxG⟩))
      obtain ⟨e'', he''M, he''_ord, he''_ne, hGsub''⟩ := boundary_link_ridge_partner hf heM
        (hSσ.trans (hσG'.trans hGF')) hwF' (fun h ↦ hwG (hσG' (hSσ h)))
      rcases he''_ord with rfl | he''lt
      · exact hGF (hGeq'.symm ▸ hGsub'')
      · have he''T' : e'' ∈ T.erase e := mem_erase.mpr
          ⟨fun h ↦ billeraLeeLt_irrefl e (h ▸ he''lt), hTdown e heT e'' he''M he''lt⟩
        have hF''in : billeraLeeFacet d m e'' ∈ ℱ'.filter (G ⊆ ·) :=
          mem_filter.mpr ⟨mem_image.mpr ⟨e'', he''T', rfl⟩, hGeq'.symm ▸ hGsub''⟩
        rw [hF'mem, mem_singleton] at hF''in
        exact he''_ne (billeraLeeFacet_injOn d m
          (degree_le_of_mem_billeraLeeOrderIdeal hf he''M)
          (degree_le_of_mem_billeraLeeOrderIdeal hf (hTM he'T)) hF''in)

private lemma boundaryFaces_shelling_step_supset {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f)
    {T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ)} (hTM : T ⊆ billeraLeeOrderIdeal d f)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (heT : e ∈ T)
    (he_max : ∀ e' ∈ T, e' ≠ e → billeraLeeLt e' e) :
    (simplicialBoundaryFaces d ((T.erase e).image (billeraLeeFacet d (billeraLeeG d f 1))) \
      shellingRemovedFaces d (billeraLeeG d f 1) e) ∪
    shellingAddedFaces d (billeraLeeG d f 1) e ⊆
      simplicialBoundaryFaces d (T.image (billeraLeeFacet d (billeraLeeG d f 1))) := by
  let m := billeraLeeG d f 1
  let ℱ := T.image (billeraLeeFacet d m); let ℱ' := (T.erase e).image (billeraLeeFacet d m)
  let F := billeraLeeFacet d m e; let R := billeraLeeRestriction d m e; let S := F \ R
  have hFcard : F.card = d + 1 := card_billeraLeeFacet d m e
  have hℱ_eq := (facets_insert_erase_eq hf hTM heT).2
  intro σ hσ; rw [mem_union, mem_sdiff] at hσ
  rcases hσ with ⟨hσ', hnot_rem⟩ | hσ_add
  · rw [simplicialBoundaryFaces, mem_biUnion] at hσ'
    obtain ⟨G, hG, hσG⟩ := hσ'
    have hσG' := mem_powerset.mp hσG
    rw [simplicialBoundaryRidges, mem_filter] at hG
    obtain ⟨hGball, hGcard, hG1'⟩ := hG
    by_cases hGF : G ⊆ F
    · have hσF := hσG'.trans hGF
      have hσne : σ ≠ F := fun h ↦ by have := Finset.card_le_card (h ▸ hσG'); omega
      have hnotS : ¬(S ⊆ σ) := fun hSσ ↦
        hnot_rem (mem_filter.mpr ⟨mem_powerset.mpr hσF, hSσ, hσne⟩)
      obtain ⟨v, hvS, hvσ⟩ : ∃ v ∈ S, v ∉ σ := by by_contra h; push Not at h; exact hnotS h
      rw [simplicialBoundaryFaces, mem_biUnion]
      exact ⟨F.erase v, ridge_erase_mem_curr_of_mem_sdiff hf hTM heT he_max hvS,
        mem_powerset.mpr (subset_erase.mpr ⟨hσF, hvσ⟩)⟩
    · rw [simplicialBallFaces, mem_biUnion] at hGball
      obtain ⟨F', hF', hGF'⟩ := hGball
      have hfilt : ℱ.filter (G ⊆ ·) = ℱ'.filter (G ⊆ ·) := by
        rw [show ℱ = insert F ℱ' from hℱ_eq, Finset.filter_insert,
          ite_eq_right_iff.mpr fun h ↦ absurd h hGF]
      rw [simplicialBoundaryFaces, mem_biUnion]
      refine ⟨G, mem_filter.mpr ⟨?_, hGcard, hfilt.symm ▸ hG1'⟩, hσG⟩
      exact mem_biUnion.mpr ⟨F', hℱ_eq ▸ mem_insert_of_mem hF', hGF'⟩
  · obtain ⟨hσF, hRσ, hσne⟩ := mem_filter.mp hσ_add
    obtain ⟨v, hvF, hvσ⟩ : ∃ v ∈ F, v ∉ σ := by
      by_contra h; push Not at h; exact hσne (Subset.antisymm (mem_powerset.mp hσF) h)
    rw [simplicialBoundaryFaces, mem_biUnion]
    exact ⟨F.erase v,
      ridge_erase_mem_curr_of_mem_sdiff hf hTM heT he_max
        (mem_sdiff.mpr ⟨hvF, fun h ↦ hvσ (hRσ h)⟩),
      mem_powerset.mpr (subset_erase.mpr ⟨mem_powerset.mp hσF, hvσ⟩)⟩

private lemma boundaryFaces_shelling_step {d : ℕ} {f : ℕ → ℤ} (hf : IsMcMullenFVector d f)
    {T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ)} (hTM : T ⊆ billeraLeeOrderIdeal d f)
    (hTdown : ∀ x ∈ T, ∀ y ∈ billeraLeeOrderIdeal d f, billeraLeeLt y x → y ∈ T)
    {e : Fin (billeraLeeG d f 1) →₀ ℕ} (heT : e ∈ T)
    (he_max : ∀ e' ∈ T, e' ≠ e → billeraLeeLt e' e) :
    let m := billeraLeeG d f 1
    Disjoint (simplicialBoundaryFaces d ((T.erase e).image (billeraLeeFacet d m)))
        (shellingAddedFaces d m e) ∧
      shellingRemovedFaces d m e ⊆
        simplicialBoundaryFaces d ((T.erase e).image (billeraLeeFacet d m)) ∧
      simplicialBoundaryFaces d (T.image (billeraLeeFacet d m)) =
        (simplicialBoundaryFaces d ((T.erase e).image (billeraLeeFacet d m)) \
          shellingRemovedFaces d m e) ∪ shellingAddedFaces d m e :=
  ⟨boundaryFaces_shelling_disjoint_added hf hTM heT he_max,
    boundaryFaces_shelling_removed_subset hf hTM hTdown heT,
    Subset.antisymm (boundaryFaces_shelling_step_subset hf hTM hTdown heT)
      (boundaryFaces_shelling_step_supset hf hTM heT he_max)⟩

private lemma hPoly_billeraLee_prefix {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f) :
    ∀ T : Finset (Fin (billeraLeeG d f 1) →₀ ℕ),
      T ⊆ billeraLeeOrderIdeal d f →
      (∀ e ∈ T, ∀ e' ∈ billeraLeeOrderIdeal d f, billeraLeeLt e' e → e' ∈ T) →
      T.Nonempty →
      ∑ σ ∈ simplicialBoundaryFaces d (T.image (billeraLeeFacet d (billeraLeeG d f 1))),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card) =
        ∑ e ∈ T, ∑ i ∈ Finset.Icc e.degree (d - e.degree), (Polynomial.X : Polynomial ℤ) ^ i := by
  let m := billeraLeeG d f 1; let M := billeraLeeOrderIdeal d f
  intro T; induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | _ N ih =>
    intro hTM hTdown hTne
    obtain ⟨e, heT, he_max⟩ := exists_max_billeraLeeLt hTne
    have heM := hTM heT; have he_deg := degree_le_of_mem_billeraLeeOrderIdeal hf heM
    let T' := T.erase e; let F := billeraLeeFacet d m e
    have hFcard : F.card = d + 1 := card_billeraLeeFacet d m e
    rcases T'.eq_empty_or_nonempty with hT'0 | hT'ne
    · have hTe : T = {e} := by
        ext x; simp only [mem_singleton]
        refine ⟨fun hx ↦ by
          by_contra hne; exact notMem_empty x (hT'0 ▸ mem_erase.mpr ⟨hne, hx⟩),
          fun hx ↦ hx ▸ heT⟩
      have he0 : e = 0 := by
        by_contra hne
        have h0T := hTdown e heT 0 (zero_mem_billeraLeeOrderIdeal d f)
          ((billeraLeeLt_zero_iff e).mpr hne)
        rw [hTe, mem_singleton] at h0T; exact hne h0T.symm
      rw [hTe, Finset.image_singleton, boundaryFaces_singleton hFcard, Finset.sum_singleton]
      have hdeg0 : e.degree = 0 := by rw [he0, map_zero]
      rw [hdeg0, Nat.sub_zero]
      have hstep := poly_step_diff (R :=
        (∅ : Finset (Fin (m + d + 1)))) (empty_subset F) hFcard (by simp)
      have hf1 : F.powerset.filter (fun σ ↦ (∅ : Finset _) ⊆ σ ∧ σ ≠ F) = F.powerset.erase F := by
        ext σ; simp [and_comm]
      have hf2 : F.powerset.filter (fun σ ↦ F \ ∅ ⊆ σ ∧ σ ≠ F) = ∅ := by
        ext σ; simp only [sdiff_empty, mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
        exact fun h1 h2 hne ↦ hne (Subset.antisymm h1 h2)
      rw [hf1, hf2, Finset.sum_empty, sub_zero, card_empty, Nat.sub_zero] at hstep; exact hstep
    · have hT'down : ∀ x ∈ T', ∀ y ∈ M, billeraLeeLt y x → y ∈ T' := fun x hx y hy hyx ↦ by
        obtain ⟨hne, hxT⟩ := mem_erase.mp hx
        refine mem_erase.mpr ⟨?_, hTdown x hxT y hy hyx⟩
        rintro rfl
        exact billeraLeeLt_irrefl y (billeraLeeLt_trans hyx (he_max x hxT hne))
      have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
      have hih := ih T'.card (by rw [← hcard, Finset.card_erase_of_mem heT]; omega)
        T' rfl ((erase_subset e T).trans hTM) hT'down hT'ne
      obtain ⟨hdisj, hsub_rem, hbd_step⟩ := boundaryFaces_shelling_step hf hTM hTdown heT he_max
      have hRcard : (billeraLeeRestriction d m e).card = e.degree :=
        card_billeraLeeRestriction he_deg
      have hdiff := poly_step_diff (billeraLeeRestriction_subset_facet d m e) hFcard
        (hRcard.symm ▸ he_deg)
      rw [hRcard] at hdiff
      have hsum_step :
          ∑ σ ∈ simplicialBoundaryFaces d (T.image (billeraLeeFacet d m)),
            (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card) =
          (∑ σ ∈ simplicialBoundaryFaces d (T'.image (billeraLeeFacet d m)),
            (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card)) +
          ((∑ σ ∈ F.powerset.filter (fun σ ↦ billeraLeeRestriction d m e ⊆ σ ∧ σ ≠ F),
            (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card)) -
           (∑ σ ∈ F.powerset.filter (fun σ ↦ F \ billeraLeeRestriction d m e ⊆ σ ∧ σ ≠ F),
            (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card))) := by
        rw [hbd_step, Finset.sum_union (Disjoint.mono_left sdiff_subset hdisj)]
        have hsdiff := Finset.sum_sdiff hsub_rem
          (f := fun σ ↦ (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card))
        linear_combination hsdiff
      rw [hsum_step, hih, hdiff, ← Finset.add_sum_erase _ _ heT, add_comm]

/-- The empty face belongs to the nerve of `billeraLeeBoundaryCombPolytope d f` whenever
`hf : IsMcMullenFVector d f`. -/
theorem empty_mem_billeraLeeBoundaryCombPolytope {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f) :
    ∅ ∈ (billeraLeeBoundaryCombPolytope d f).nerve := by
  have hpoly := hPoly_billeraLee_prefix hf (billeraLeeOrderIdeal d f) Subset.rfl
    (fun _ _ _ hy _ ↦ hy) ⟨0, zero_mem_billeraLeeOrderIdeal d f⟩
  have hne : (billeraLeeBoundaryCombPolytope d f).nerve.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    change simplicialBoundaryFaces d ((billeraLeeOrderIdeal d f).image _) = ∅ at hemp
    rw [hemp, Finset.sum_empty] at hpoly
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hpoly
    simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
    have hterm0 : (∑ i ∈ Finset.Icc (0 : Fin (billeraLeeG d f 1) →₀ ℕ).degree
        (d - (0 : Fin (billeraLeeG d f 1) →₀ ℕ).degree),
        ((Polynomial.X : Polynomial ℤ) ^ i).coeff 0) = 1 := by
      rw [map_zero, Nat.sub_zero,
        Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [Polynomial.coeff_X_pow, hi.symm])
          (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩) h)]; simp
    have hnonneg : ∀ e ∈ billeraLeeOrderIdeal d f, (0 : ℤ) ≤
        ∑ i ∈ Finset.Icc e.degree (d - e.degree), ((Polynomial.X : Polynomial ℤ) ^ i).coeff 0 :=
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
    have := Finset.single_le_sum hnonneg (zero_mem_billeraLeeOrderIdeal d f); linarith
  obtain ⟨σ, hσ⟩ := hne
  exact (CombPolytope.isDownwardClosed_iff.mp
    (isDownwardClosed_billeraLeeBoundaryCombPolytope d f)) hσ (empty_subset σ)

/-- **McMullen--Walkup / Billera--Lee `h`-polynomial theorem**: for `hf : IsMcMullenFVector d f`,
the `h`-polynomial of `billeraLeeBoundaryCombPolytope d f` is
`∑ i ∈ range (d + 1), C (mcmullenG d f i) * X ^ i`. -/
theorem hPoly_billeraLeeBoundaryCombPolytope {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f) :
    (billeraLeeBoundaryCombPolytope d f).hPoly =
      ∑ i ∈ range (d + 1), Polynomial.C (mcmullenG d f i) * Polynomial.X ^ i := by
  have hcard : ∀ σ ∈ (billeraLeeBoundaryCombPolytope d f).nerve,
      σ.card ≤ (billeraLeeBoundaryCombPolytope d f).dim := fun σ hσ ↦ by
    obtain ⟨τ, _, hστ, hτ⟩ := pure_billeraLeeBoundaryCombPolytope d f hσ
    rw [dim_billeraLeeBoundaryCombPolytope]
    exact (Finset.card_le_card hστ).trans hτ.le
  rw [CombPolytope.hPoly_eq_sum_nerve hcard, dim_billeraLeeBoundaryCombPolytope,
    nerve_billeraLeeBoundaryCombPolytope]
  have hprefix := hPoly_billeraLee_prefix hf (billeraLeeOrderIdeal d f) Subset.rfl
    (fun _ _ _ hy _ ↦ hy) ⟨0, zero_mem_billeraLeeOrderIdeal d f⟩
  change ∑ σ ∈ simplicialBoundaryFaces d (billeraLeeFacets d f),
      (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card) = _
  rw [billeraLeeFacets, hprefix]; ext i
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
  by_cases hi : i ≤ d
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
      (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) h)]
    simp only [↓reduceIte]
    have hinner : ∀ e ∈ billeraLeeOrderIdeal d f,
        (∑ j ∈ Finset.Icc e.degree (d - e.degree), if i = j then (1 : ℤ) else 0) =
          if e.degree ≤ min i (d - i) then 1 else 0 := fun e he ↦ by
      have hed := degree_le_of_mem_billeraLeeOrderIdeal hf he
      by_cases hmem : i ∈ Finset.Icc e.degree (d - e.degree)
      · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun h ↦ absurd hmem h)]
        have hle : e.degree ≤ min i (d - i) := by rw [Finset.mem_Icc] at hmem; omega
        simp only [↓reduceIte, hle]
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          rw [ite_eq_right_iff]; rintro rfl; exact absurd hj hmem]
        have hnot : ¬(e.degree ≤ min i (d - i)) := by rw [Finset.mem_Icc] at hmem; omega
        simp only [hnot, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    set k := min i (d - i); have hk_le : k ≤ d / 2 := by omega
    have hpart : (∑ e ∈ billeraLeeOrderIdeal d f, if e.degree ≤ k then (1 : ℤ) else 0) =
        ∑ j ∈ range (k + 1), (billeraLeeG d f j : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hgrp := Finset.card_eq_sum_card_fiberwise
        (s := (billeraLeeOrderIdeal d f).filter fun e ↦ e.degree ≤ k)
        (t := range (k + 1)) (f := Finsupp.degree)
        fun e he ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp he).2)
      rw [hgrp, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hfilt : ((billeraLeeOrderIdeal d f).filter fun e ↦ e.degree ≤ k).filter
          (fun e ↦ e.degree = j) = (billeraLeeOrderIdeal d f).filter (fun e ↦ e.degree = j) := by
        ext e; simp only [mem_filter]; exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hj_le⟩, h2⟩⟩
      rw [hfilt, card_filter_degree_billeraLeeOrderIdeal hf (hj_le.trans hk_le)]
    rw [hpart, sum_billeraLeeG_eq_mcmullenG hf hk_le]
    dsimp only [k]
    by_cases hid : i ≤ d - i
    · rw [min_eq_left hid]
    · rw [min_eq_right (by omega), ← hf.symm_all hi]
  · trans (0 : ℤ)
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [ite_eq_right_iff]; omega
    · exact (Finset.sum_eq_zero fun j hj ↦ by
        have := mem_range.mp hj; rw [ite_eq_right_iff]; omega).symm

/-- **Billera--Lee exact `h`-vector theorem**: for `hf : IsMcMullenFVector d f` and every
`i ≤ d`, `(billeraLeeBoundaryCombPolytope d f).hVector i = mcmullenG d f i`. -/
theorem hVector_billeraLeeBoundaryCombPolytope {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f) {i : ℕ} (hi : i ≤ d) :
    (billeraLeeBoundaryCombPolytope d f).hVector i = mcmullenG d f i := by
  rw [CombPolytope.hVector_def, hPoly_billeraLeeBoundaryCombPolytope hf,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) h)]
  simp only [↓reduceIte]

/-- **Billera--Lee exact boundary `f`-vector theorem**: for `hf : IsMcMullenFVector d f` and
every `j ≤ d`, the combinatorial boundary `billeraLeeBoundaryCombPolytope d f` realizes `f`
exactly: `((billeraLeeBoundaryCombPolytope d f).fVector j : ℤ) = f j`. -/
theorem fVector_billeraLeeBoundaryCombPolytope {d : ℕ} {f : ℕ → ℤ}
    (hf : IsMcMullenFVector d f) {j : ℕ} (hj : j ≤ d) :
    ((billeraLeeBoundaryCombPolytope d f).fVector j : ℤ) = f j := by
  let P := billeraLeeBoundaryCombPolytope d f
  rw [CombPolytope.f_eq_sum_mcmullenG d (fun k ↦ (P.fVector k : ℤ)) hj,
    CombPolytope.f_eq_sum_mcmullenG d f hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hm := CombPolytope.mcmullenG_fVector_eq_hVector P i
  rw [dim_billeraLeeBoundaryCombPolytope] at hm
  rw [hm, hVector_billeraLeeBoundaryCombPolytope hf (Nat.lt_succ_iff.mp (mem_range.mp hi))]

end BoundaryFVector

/-! ### 3. Non-degenerate concrete witnesses (`d = 3` and `d = 4`) -/

section Witnesses

/-- The $3$-cube face vector `(8, 12, 6, 1)` satisfies `CombPolytope.IsMcMullenFVector 3`. -/
theorem isMcMullenFVector_cubeCombPolytope_three :
    IsMcMullenFVector 3 (fun k ↦ ((cubeCombPolytope 3).fVector k : ℤ)) := by
  have hg : ∀ i, mcmullenG 3 (fun k ↦ ((cubeCombPolytope 3).fVector k : ℤ)) i =
      (cubeCombPolytope 3).hVector i := fun i ↦ by
    have hm := mcmullenG_fVector_eq_hVector (cubeCombPolytope 3) i
    rwa [dim_cubeCombPolytope] at hm
  have hh_val : ∀ i, (cubeCombPolytope 3).hVector i = ((3 : ℕ).choose i : ℤ) := fun i ↦ by
    rw [hVector_def, hPoly_cubeCombPolytope, add_comm (Polynomial.X : Polynomial ℤ) 1,
      Polynomial.coeff_one_add_X_pow]
  have hf_val : ∀ k ≤ 3, ((cubeCombPolytope 3).fVector k : ℤ) =
      ∑ i ∈ range 4, (i.choose k : ℤ) * ((3 : ℕ).choose i : ℤ) := fun k hk ↦ by
    rw [f_eq_sum_mcmullenG 3 (fun j ↦ ((cubeCombPolytope 3).fVector j : ℤ)) hk]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i, hh_val i]
  refine ⟨by rw [hf_val 3 le_rfl]; decide, fun k hk ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i h1 hi ↦ by omega⟩
  · interval_cases k <;> [rw [hf_val 0 (by omega)]; rw [hf_val 1 (by omega)];
      rw [hf_val 2 (by omega)]] <;> decide
  · rw [hg i, hg (3 - i), hh_val i, hh_val (3 - i)]; interval_cases i <;> decide
  · rw [hg i, hg (i + 1), hh_val i, hh_val (i + 1)]; interval_cases i; decide

/-- Non-degenerate `d = 3` witness on the $3$-cube (`g_1 = 2`, `n = 6` vertices, `3` Gale-even
facets): `billeraLeeBoundaryCombPolytope` realizes the $3$-cube face vector `(8, 12, 6, 1)`
and every facet is Gale-even of cardinality `4`. -/
theorem billeraLee_witness_cube_three :
    let f : ℕ → ℤ := fun k ↦ ((cubeCombPolytope 3).fVector k : ℤ)
    billeraLeeG 3 f 1 = 2 ∧
      (∀ F ∈ billeraLeeFacets 3 f, F.card = 4 ∧ IsGaleEvenSubset F) ∧
      ∀ j ≤ 3, ((billeraLeeBoundaryCombPolytope 3 f).fVector j : ℤ) = f j := by
  intro f
  have hf := isMcMullenFVector_cubeCombPolytope_three
  have hg1 : billeraLeeG 3 f 1 = 2 := by
    have h1 : mcmullenG 3 f 1 = 3 := by
      have hm := mcmullenG_fVector_eq_hVector (cubeCombPolytope 3) 1
      rw [dim_cubeCombPolytope] at hm
      change mcmullenG 3 f 1 = (cubeCombPolytope 3).hVector 1 at hm
      rw [hm, hVector_def, hPoly_cubeCombPolytope, add_comm (Polynomial.X : Polynomial ℤ) 1,
        Polynomial.coeff_one_add_X_pow]; decide
    rw [billeraLeeG_def, ite_eq_right_iff.mpr (by omega), h1, hf.g_zero_eq_one]; decide
  refine ⟨hg1, fun F hF ↦ ?_, fun j hj ↦ fVector_billeraLeeBoundaryCombPolytope hf hj⟩
  obtain ⟨e, _, rfl⟩ := mem_image.mp hF
  exact ⟨card_billeraLeeFacet 3 (billeraLeeG 3 f 1) e,
    isGaleEvenSubset_billeraLeeFacet 3 (billeraLeeG 3 f 1) e⟩

/-- Non-degenerate `d = 4` witness on the $4$-cube (`g_1 = 3, g_2 = 2`, `n = 8` vertices,
degree-$2$ Macaulay ideal of cardinality `6`): `billeraLeeBoundaryCombPolytope` realizes the
$4$-cube face vector `(16, 32, 24, 8, 1)` and every facet is Gale-even of cardinality `5`. -/
theorem billeraLee_witness_cube_four :
    let f : ℕ → ℤ := fun k ↦ ((cubeCombPolytope 4).fVector k : ℤ)
    billeraLeeG 4 f 1 = 3 ∧ billeraLeeG 4 f 2 = 2 ∧
      (∀ F ∈ billeraLeeFacets 4 f, F.card = 5 ∧ IsGaleEvenSubset F) ∧
      ∀ j ≤ 4, ((billeraLeeBoundaryCombPolytope 4 f).fVector j : ℤ) = f j := by
  intro f
  have hf := isMcMullenFVector_cubeCombPolytope_four
  have hh : ∀ i, mcmullenG 4 f i = ((4 : ℕ).choose i : ℤ) := fun i ↦ by
    have hm := mcmullenG_fVector_eq_hVector (cubeCombPolytope 4) i
    rw [dim_cubeCombPolytope] at hm
    change mcmullenG 4 f i = (cubeCombPolytope 4).hVector i at hm
    rw [hm, hVector_def, hPoly_cubeCombPolytope, add_comm (Polynomial.X : Polynomial ℤ) 1,
      Polynomial.coeff_one_add_X_pow]
  have hg1 : billeraLeeG 4 f 1 = 3 := by
    rw [billeraLeeG_def, ite_eq_right_iff.mpr (by omega), hh 1, hh 0]; decide
  have hg2 : billeraLeeG 4 f 2 = 2 := by
    rw [billeraLeeG_def, ite_eq_right_iff.mpr (by omega), hh 2, hh 1]; decide
  refine ⟨hg1, hg2, fun F hF ↦ ?_, fun j hj ↦ fVector_billeraLeeBoundaryCombPolytope hf hj⟩
  obtain ⟨e, _, rfl⟩ := mem_image.mp hF
  exact ⟨card_billeraLeeFacet 4 (billeraLeeG 4 f 1) e,
    isGaleEvenSubset_billeraLeeFacet 4 (billeraLeeG 4 f 1) e⟩

end Witnesses

end PaperLib.CombPolytope
