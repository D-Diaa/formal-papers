/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.AbstractPolytope.RankTwo

/-!
# Simplices and Polygons as Regular Abstract Polytopes

This module constructs two foundational infinite families of regular abstract polytopes under
standard Lean axioms:

1. **The $n$-Simplex**: `(Finset (Fin (n + 1)), ⊆)` as a regular abstract $n$-polytope.
2. **The Abstract $p$-Gon and Apeirogon** (`p = 0` or `2 ≤ p`):
   `PaperLib.AbstractPolytope.PolygonPoset p`, a concrete rank-$2$ abstract polytope with
   `polygonOrder (PolygonPoset p) = p` for `2 ≤ p`.

## Main definitions

- `PaperLib.AbstractPolytope.instIsAbstractPolytopeFinset`: `IsAbstractPolytope` instance on
  `(Finset (Fin (n + 1)), ⊆)`.
- `PaperLib.AbstractPolytope.PolygonPoset`: face poset of the abstract $p$-gon (`2 ≤ p`) and
  apeirogon (`p = 0`).
- `PaperLib.AbstractPolytope.PolygonPoset.leRel`,
  `PaperLib.AbstractPolytope.PolygonPoset.rawRank`,
  `PaperLib.AbstractPolytope.PolygonPoset.stdFlag`: incidence relation, rank function, and
  standard flags on `PolygonPoset p`.

## Main results

- `PaperLib.AbstractPolytope.simplex_isRegular`: the $n$-simplex is a regular abstract
  $n$-polytope.
- `PaperLib.AbstractPolytope.PolygonPoset.isAbstractPolytope`: `PolygonPoset p` is an
  abstract $2$-polytope whenever `p = 0` or `2 ≤ p`.
- `PaperLib.AbstractPolytope.PolygonPoset.polygonOrder_eq`: for `2 ≤ p`, `PolygonPoset p`
  has polygon order `p`.

## References

* P. McMullen and E. Schulte, *Abstract Regular Polytopes*, Encyclopedia of Mathematics and
  its Applications **92**, Cambridge University Press (2002), Ch. 1B, 2A.
-/

public section

namespace PaperLib.AbstractPolytope

section Simplex

private lemma finset_chain_card_mem {n : ℕ} {C : Set (Finset (Fin (n + 1)))}
    (hC : IsMaxChain (· ≤ ·) C) {t : ℕ} (ht : t ≤ n + 1) : ∃ s ∈ C, s.card = t := by
  induction t with
  | zero => refine ⟨⊥, hC.bot_mem, by simp⟩
  | succ t ih =>
    obtain ⟨s, hsC, hscard⟩ := ih (by omega)
    by_contra hnone
    push Not at hnone
    have hne_univ : s ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      simp [hscard] at hc
      omega
    classical
    have : Fintype (Finset (Fin (n + 1))) := inferInstance
    let S : Finset (Finset (Fin (n + 1))) := Finset.univ.filter (fun u ↦ u ∈ C ∧ s ⊂ u)
    have hne_above : S.Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.top_mem,
        Finset.ssubset_univ_iff.mpr hne_univ⟩⟩
    obtain ⟨u₀, hu₀S, hmin⟩ := S.exists_min_image Finset.card hne_above
    rw [Finset.mem_filter] at hu₀S
    have hu₀C : u₀ ∈ C := hu₀S.2.1
    have hsu₀ : s ⊂ u₀ := hu₀S.2.2
    have hcard_lt : t + 1 < u₀.card := by
      have := Finset.card_lt_card hsu₀
      have hne : u₀.card ≠ t + 1 := fun heq ↦ hnone u₀ hu₀C heq
      omega
    obtain ⟨y, hyu₀, hys⟩ := Finset.exists_of_ssubset hsu₀
    have hsub_u₀ : insert y s ⊂ u₀ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hyu₀ hsu₀.1, ?_⟩
      intro heq
      have hc := congrArg Finset.card heq
      rw [Finset.card_insert_of_notMem hys, hscard] at hc
      omega
    have hchain_ins : IsChain (· ≤ ·) (insert (insert y s) C) := by
      refine hC.1.insert ?_
      intro b hbC _
      rcases hC.1.total hsC hbC with hsb | hbs
      · by_cases heq : s = b
        · subst heq; exact Or.inr (Finset.subset_insert y s)
        · have hss : s ⊂ b := hsb.lt_of_ne heq
          have huc : u₀.card ≤ b.card :=
            hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbC, hss⟩)
          have hbu₀ : u₀ ≤ b := by
            rcases hC.1.total hu₀C hbC with hub | hbu
            · exact hub
            · have := Finset.card_le_card hbu
              have heqcard : u₀.card = b.card := le_antisymm huc this
              exact (Finset.eq_of_subset_of_card_le hbu heqcard.le).symm.le
          exact Or.inl (hsub_u₀.1.trans hbu₀)
      · exact Or.inr (hbs.trans (Finset.subset_insert y s))
    have hC_eq := hC.2 hchain_ins (Set.subset_insert _ _)
    have hins_mem : insert y s ∈ C := hC_eq ▸ Set.mem_insert _ _
    exact hnone (insert y s) hins_mem (by rw [Finset.card_insert_of_notMem hys, hscard])

private lemma finset_flag_swap_down {n : ℕ} (Φ Ψ : Flag (Finset (Fin (n + 1))))
    {Λ : Flag (Finset (Fin (n + 1)))} {k r : ℕ} (hkr : k < r) (hr : r ≤ n + 1)
    (hΛ_sub : (Φ.1 ∩ Ψ.1) ⊆ Λ.1)
    {t : Finset (Fin (n + 1))} (htΛ : t ∈ Λ.1) (htcard : t.card = k)
    {a : Fin (n + 1)} (hat : a ∉ t) (haΨ : ∀ u ∈ Ψ.1, k + 1 ≤ u.card → a ∈ u)
    (hΛ_r : ∀ u ∈ Λ.1, u.card = r → a ∈ u)
    (hΛ_not : ∀ u ∈ Λ.1, k + 1 ≤ u.card → u.card < r → a ∉ u) :
    ∃ Λ' : Flag (Finset (Fin (n + 1))),
      Relation.ReflTransGen
        (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₁.1 ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₂.1) Λ Λ' ∧
      (∀ u ∈ Λ.1, u.card ≤ k → u ∈ Λ'.1) ∧
      (insert a t ∈ Λ'.1) := by
  induction r using Nat.strong_induction_on generalizing Λ with
  | ind r ih =>
    by_cases hkr1 : r = k + 1
    · obtain ⟨u, huΛ, hucard⟩ := finset_chain_card_mem Λ.2 hr
      have htu : t ⊆ u := by
        rcases Λ.le_or_le htΛ huΛ with h | h
        · exact h
        · have := Finset.card_le_card h; omega
      have hau : a ∈ u := hΛ_r u huΛ hucard
      have heq : insert a t = u := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hau htu)
        (by rw [Finset.card_insert_of_notMem hat, htcard, hucard, hkr1])
      exact ⟨Λ, Relation.ReflTransGen.refl, fun _ hu _ ↦ hu, heq ▸ huΛ⟩
    · have hk1r : k + 1 < r := by omega
      obtain ⟨u₀, hu₀Λ, hu₀card⟩ := finset_chain_card_mem Λ.2 (show r - 2 ≤ n + 1 by omega)
      obtain ⟨u₁, hu₁Λ, hu₁card⟩ := finset_chain_card_mem Λ.2 (show r - 1 ≤ n + 1 by omega)
      obtain ⟨u₂, hu₂Λ, hu₂card⟩ := finset_chain_card_mem Λ.2 hr
      have ha_u₁ : a ∉ u₁ := hΛ_not u₁ hu₁Λ (by omega) (by omega)
      have ha_u₂ : a ∈ u₂ := hΛ_r u₂ hu₂Λ hu₂card
      have hu₀₁ : u₀ ⊆ u₁ := by
        rcases Λ.le_or_le hu₀Λ hu₁Λ with h | h
        · exact h
        · have := Finset.card_le_card h; omega
      have hu₁₂ : u₁ ⊆ u₂ := by
        rcases Λ.le_or_le hu₁Λ hu₂Λ with h | h
        · exact h
        · have := Finset.card_le_card h; omega
      have ha_u₀ : a ∉ u₀ := fun h ↦ ha_u₁ (hu₀₁ h)
      let u₁' : Finset (Fin (n + 1)) := insert a u₀
      have hu₁'card : u₁'.card = r - 1 := by
        rw [Finset.card_insert_of_notMem ha_u₀, hu₀card]; omega
      have hu₀_sub_u₁' : u₀ ⊆ u₁' := Finset.subset_insert a u₀
      have hu₁'_sub_u₂ : u₁' ⊆ u₂ := Finset.insert_subset ha_u₂ (hu₀₁.trans hu₁₂)
      have hu₁'_ne : u₁' ≠ u₁ := fun heq ↦ ha_u₁ (heq ▸ Finset.mem_insert_self a u₀)
      let S : Set (Finset (Fin (n + 1))) := insert u₁' (Λ.1 \ {u₁})
      have hS_chain : IsChain (· ≤ ·) S := by
        refine (Λ.isChain.diff).insert ?_
        intro b ⟨hbΛ, hbne⟩ _
        by_cases hlt : b.card < r - 1
        · have hbu₀ : b ≤ u₀ := by
            rcases Λ.le_or_le hbΛ hu₀Λ with h | h
            · exact h
            · have := Finset.card_le_card h
              exact (Finset.eq_of_subset_of_card_le h (by omega)).symm.le
          exact Or.inr (hbu₀.trans hu₀_sub_u₁')
        · have hgt : r - 1 < b.card := by
            have hne_c : b.card ≠ r - 1 := by
              intro hc
              apply hbne
              rcases Λ.le_or_le hbΛ hu₁Λ with h | h
              · exact Finset.eq_of_subset_of_card_le h (by omega)
              · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
            omega
          have hu₂b : u₂ ≤ b := by
            rcases Λ.le_or_le hu₂Λ hbΛ with h | h
            · exact h
            · have := Finset.card_le_card h
              exact (Finset.eq_of_subset_of_card_le h (by omega)).symm.le
          exact Or.inl (hu₁'_sub_u₂.trans hu₂b)
      have hS_max : IsMaxChain (· ≤ ·) S := by
        refine ⟨hS_chain, fun T hT hST ↦ Set.Subset.antisymm hST fun x hxT ↦ ?_⟩
        by_cases hrx : x.card = r - 1
        · have hu₁'T : u₁' ∈ T := hST (Set.mem_insert _ _)
          rcases hT.total hxT hu₁'T with hle | hle
          · have heq : x = u₁' := Finset.eq_of_subset_of_card_le hle (by omega)
            rw [heq]; exact Set.mem_insert _ _
          · have heq : u₁' = x := Finset.eq_of_subset_of_card_le hle (by omega)
            rw [← heq]; exact Set.mem_insert _ _
        · obtain ⟨y, hyΛ, hycard⟩ := finset_chain_card_mem Λ.2 (by simpa using x.card_le_univ)
          have hy_ne : y ≠ u₁ := fun heq ↦ by rw [heq, hu₁card] at hycard; exact hrx hycard.symm
          have hyT : y ∈ T := hST (Set.mem_insert_of_mem _ ⟨hyΛ, hy_ne⟩)
          rcases hT.total hxT hyT with hle | hle
          · have heq : x = y := Finset.eq_of_subset_of_card_le hle (by omega)
            rw [heq]; exact Set.mem_insert_of_mem _ ⟨hyΛ, hy_ne⟩
          · have heq : y = x := Finset.eq_of_subset_of_card_le hle (by omega)
            rw [← heq]; exact Set.mem_insert_of_mem _ ⟨hyΛ, hy_ne⟩
      let Λ₁ : Flag (Finset (Fin (n + 1))) := ⟨S, hS_max⟩
      have hu₁_not_Ψ : u₁ ∉ Ψ.1 := fun hu₁Ψ ↦ ha_u₁ (haΨ u₁ hu₁Ψ (by omega))
      have hadj : Adjacent Λ Λ₁ := by
        refine ⟨u₁, hu₁Λ, u₁', Set.mem_insert _ _, hu₁'_ne.symm, ?_⟩
        ext x
        simp only [Λ₁, S, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨hxΛ, hxne⟩
          refine ⟨Or.inr ⟨hxΛ, hxne⟩, fun heq ↦ ?_⟩
          have hc := congrArg Finset.card heq
          rw [hu₁'card] at hc
          rcases Λ.le_or_le hxΛ hu₁Λ with h | h
          · exact hxne (Finset.eq_of_subset_of_card_le h (by omega))
          · exact hxne (Finset.eq_of_subset_of_card_le h (by omega)).symm
        · rintro ⟨rfl | ⟨hxΛ, hxne⟩, hxne'⟩
          · exact absurd rfl hxne'
          · exact ⟨hxΛ, hxne⟩
      have hΛ₁_sub : (Φ.1 ∩ Ψ.1) ⊆ Λ₁.1 := by
        intro x hx
        have hxΛ : x ∈ Λ.1 := hΛ_sub hx
        have hxne : x ≠ u₁ := fun heq ↦ hu₁_not_Ψ (heq ▸ hx.2)
        exact Set.mem_insert_of_mem _ ⟨hxΛ, hxne⟩
      have htΛ₁ : t ∈ Λ₁.1 := by
        have htne : t ≠ u₁ := fun heq ↦ by rw [heq, hu₁card] at htcard; omega
        exact Set.mem_insert_of_mem _ ⟨htΛ, htne⟩
      have hΛ₁_r1 : ∀ u ∈ Λ₁.1, u.card = r - 1 → a ∈ u := by
        intro u hu hucard
        rcases hu with rfl | ⟨huΛ, hune⟩
        · exact Finset.mem_insert_self a u₀
        · exfalso
          apply hune
          rcases Λ.le_or_le huΛ hu₁Λ with h | h
          · exact Finset.eq_of_subset_of_card_le h (by omega)
          · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
      have hΛ₁_not : ∀ u ∈ Λ₁.1, k + 1 ≤ u.card → u.card < r - 1 → a ∉ u := by
        intro u hu hlo hhi
        rcases hu with rfl | ⟨huΛ, _⟩
        · omega
        · exact hΛ_not u huΛ hlo (by omega)
      obtain ⟨Λ', hreach', hpres', hins⟩ := ih (r - 1) (by omega) (by omega) (by omega)
        hΛ₁_sub htΛ₁ hΛ₁_r1 hΛ₁_not
      refine ⟨Λ', Relation.ReflTransGen.head ⟨hadj, hΛ_sub, hΛ₁_sub⟩ hreach', ?_, hins⟩
      intro u huΛ hle
      have hune : u ≠ u₁ := fun heq ↦ by
        have := congrArg Finset.card heq
        rw [hu₁card] at this
        omega
      exact hpres' u (Set.mem_insert_of_mem _ ⟨huΛ, hune⟩) hle

private lemma finset_flag_sfc_aux {n : ℕ} (Φ Ψ : Flag (Finset (Fin (n + 1)))) :
    ∀ k : ℕ, k ≤ n + 1 → ∃ Λ : Flag (Finset (Fin (n + 1))),
      Relation.ReflTransGen
        (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₁.1 ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₂.1) Φ Λ ∧
      (∀ s ∈ Λ.1, s.card ≤ k → s ∈ Ψ.1) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨Φ, Relation.ReflTransGen.refl, ?_⟩
    intro s _ hcard
    have h0 : s = ⊥ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [h0]
    exact Ψ.2.bot_mem
  | succ k ih =>
    obtain ⟨Λ₀, hreach, hmatch⟩ := ih (by omega)
    obtain ⟨s, hsΨ, hscard⟩ := finset_chain_card_mem Ψ.2 hk
    have hΛ₀_sub : (Φ.1 ∩ Ψ.1) ⊆ Λ₀.1 := by
      have hkey : ∀ {Λ : Flag (Finset (Fin (n + 1)))},
          Relation.ReflTransGen
            (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₁.1 ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₂.1) Φ Λ →
          (Φ.1 ∩ Ψ.1) ⊆ Λ.1 := by
        intro Λ h
        induction h with
        | refl => exact Set.inter_subset_left
        | tail _ hstep _ => exact hstep.2.2
      exact hkey hreach
    by_cases hsΛ₀ : s ∈ Λ₀.1
    · refine ⟨Λ₀, hreach, ?_⟩
      intro u huΛ₀ hucard
      rcases lt_or_eq_of_le hucard with hlt | heq
      · exact hmatch u huΛ₀ (by omega)
      · have heq' : u = s := by
          rcases Λ₀.le_or_le huΛ₀ hsΛ₀ with h1 | h2
          · exact Finset.eq_of_subset_of_card_le h1 (by omega)
          · exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
        rwa [heq']
    · obtain ⟨t, htΛ₀, htcard⟩ := finset_chain_card_mem Λ₀.2 (show k ≤ n + 1 by omega)
      have htΨ : t ∈ Ψ.1 := hmatch t htΛ₀ (by omega)
      have hts : t ⊂ s := by
        rcases Ψ.le_or_le htΨ hsΨ with h | h
        · exact h.lt_of_ne fun heq ↦ by have := congrArg Finset.card heq; omega
        · have := Finset.card_le_card h; omega
      obtain ⟨a, has, hat⟩ := Finset.exists_of_ssubset hts
      have hs_eq : insert a t = s := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset has hts.1) (by rw [Finset.card_insert_of_notMem hat, htcard, hscard])
      have haΨ : ∀ u ∈ Ψ.1, k + 1 ≤ u.card → a ∈ u := by
        intro u huΨ hucard
        have hsu : s ≤ u := by
          rcases Ψ.le_or_le hsΨ huΨ with h | h
          · exact h
          · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm.le
        exact hsu has
      have hex_r : ∃ r : ℕ, k < r ∧ r ≤ n + 1 ∧ ∃ u ∈ Λ₀.1, u.card = r ∧ a ∈ u := by
        refine ⟨n + 1, by omega, le_rfl, Finset.univ, Λ₀.2.top_mem, by simp, Finset.mem_univ a⟩
      classical
      let r := Nat.find hex_r
      have hr_spec := Nat.find_spec hex_r
      have hkr : k < r := hr_spec.1
      have hr_le : r ≤ n + 1 := hr_spec.2.1
      have hΛ₀_r : ∀ u ∈ Λ₀.1, u.card = r → a ∈ u := by
        obtain ⟨u₀, hu₀Λ, hu₀card, hau₀⟩ := hr_spec.2.2
        intro u huΛ hucard
        have heq : u = u₀ := by
          rcases Λ₀.le_or_le huΛ hu₀Λ with h | h
          · exact Finset.eq_of_subset_of_card_le h (by omega)
          · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
        rwa [heq]
      have hΛ₀_not : ∀ u ∈ Λ₀.1, k + 1 ≤ u.card → u.card < r → a ∉ u := by
        intro u huΛ hlo hlt hau
        have hmin := Nat.find_min hex_r hlt
        exact hmin ⟨by omega, by omega, u, huΛ, rfl, hau⟩
      obtain ⟨Λ', hreach', hpres', hins⟩ := finset_flag_swap_down Φ Ψ hkr hr_le hΛ₀_sub htΛ₀
        htcard hat haΨ hΛ₀_r hΛ₀_not
      refine ⟨Λ', hreach.trans hreach', ?_⟩
      intro u huΛ' hucard
      rcases lt_or_eq_of_le hucard with hlt | heq
      · obtain ⟨w, hwΛ₀, hwcard⟩ := finset_chain_card_mem Λ₀.2 (show u.card ≤ n + 1 by omega)
        have hwΛ' : w ∈ Λ'.1 := hpres' w hwΛ₀ (by omega)
        have huw : u = w := by
          rcases Λ'.le_or_le huΛ' hwΛ' with h | h
          · exact Finset.eq_of_subset_of_card_le h (by omega)
          · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
        rw [huw]
        exact hmatch w hwΛ₀ (by omega)
      · rw [hs_eq] at hins
        have hus : u = s := by
          rcases Λ'.le_or_le huΛ' hins with h | h
          · exact Finset.eq_of_subset_of_card_le h (by omega)
          · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
        rwa [hus]

private lemma finset_exists_rank_mem {n : ℕ} {C : Set (Finset (Fin (n + 1)))}
    (hC : IsMaxChain (· ≤ ·) C) {k : ℤ} (hk1 : -1 ≤ k) (hk2 : k ≤ n) :
    ∃ s ∈ C, (s.card : ℤ) - 1 = k := by
  let m : ℕ := (k + 1).toNat
  have hm_le : m ≤ n + 1 := by omega
  obtain ⟨s, hsC, hscard⟩ := finset_chain_card_mem hC hm_le
  exact ⟨s, hsC, by omega⟩

/-- The $n$-simplex `(Finset (Fin (n + 1)), ⊆)` is an abstract $n$-polytope. -/
instance instIsAbstractPolytopeFinset (n : ℕ) :
    IsAbstractPolytope (Finset (Fin (n + 1))) n where
  exists_rank := by
    refine ⟨fun s ↦ (s.card : ℤ) - 1, ?_, ?_, fun _ hC _ hk1 hk2 ↦
      finset_exists_rank_mem hC hk1 hk2⟩
    · intro a b hab
      have hlt : a.card < b.card := Finset.card_lt_card hab
      dsimp only
      omega
    · intro s
      have hle : s.card ≤ n + 1 := by simpa using s.card_le_univ
      dsimp only
      omega
  diamond := by
    intro F G hFG ⟨H, hFH, hHG⟩
    have hcard : G.card = F.card + 2 := by
      have h1 : F ⊂ H := hFH.lt
      have h2 : H ⊂ G := hHG.lt
      have hno1 : ¬ ∃ z, F ⊂ z ∧ z ⊂ H := fun ⟨z, hz1, hz2⟩ ↦ hFH.2 hz1 hz2
      have hno2 : ¬ ∃ z, H ⊂ z ∧ z ⊂ G := fun ⟨z, hz1, hz2⟩ ↦ hHG.2 hz1 hz2
      have hc1 : H.card = F.card + 1 := by
        obtain ⟨a, haH, haF⟩ := Finset.exists_of_ssubset h1
        have hsub : insert a F ⊆ H := Finset.insert_subset haH h1.1
        have heq : insert a F = H := by
          by_contra hne
          exact hno1 ⟨insert a F, Finset.ssubset_insert haF, hsub.ssubset_of_ne hne⟩
        rw [← heq, Finset.card_insert_of_notMem haF]
      have hc2 : G.card = H.card + 1 := by
        obtain ⟨b, hbG, hbH⟩ := Finset.exists_of_ssubset h2
        have hsub : insert b H ⊆ G := Finset.insert_subset hbG h2.1
        have heq : insert b H = G := by
          by_contra hne
          exact hno2 ⟨insert b H, Finset.ssubset_insert hbH, hsub.ssubset_of_ne hne⟩
        rw [← heq, Finset.card_insert_of_notMem hbH]
      omega
    have hdiff_card : (G \ F).card = 2 := by
      rw [Finset.card_sdiff_of_subset hFG.1, hcard]; omega
    obtain ⟨a, b, hab, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
    have ha_diff : a ∈ G \ F := by rw [hdiff_eq]; simp
    have hb_diff : b ∈ G \ F := by rw [hdiff_eq]; simp
    have haG : a ∈ G := (Finset.mem_sdiff.mp ha_diff).1
    have haF : a ∉ F := (Finset.mem_sdiff.mp ha_diff).2
    have hbG : b ∈ G := (Finset.mem_sdiff.mp hb_diff).1
    have hbF : b ∉ F := (Finset.mem_sdiff.mp hb_diff).2
    refine ⟨insert a F, insert b F, ?_, ?_⟩
    · intro heq
      have ha_in : a ∈ insert b F := heq ▸ Finset.mem_insert_self a F
      rw [Finset.mem_insert] at ha_in
      rcases ha_in with rfl | ha'
      · exact hab rfl
      · exact haF ha'
    · intro K
      constructor
      · rintro ⟨hFK, hKG⟩
        have hcK : K.card = F.card + 1 := by
          have := Finset.card_lt_card hFK
          have := Finset.card_lt_card hKG
          omega
        obtain ⟨x, hxK, hxF⟩ := Finset.exists_of_ssubset hFK
        have hKx : K = insert x F := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hxK hFK.1) (by rw [Finset.card_insert_of_notMem hxF, hcK])).symm
        have hx_diff : x ∈ G \ F := Finset.mem_sdiff.mpr ⟨hKG.1 hxK, hxF⟩
        rw [hdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hx_diff
        rcases hx_diff with rfl | rfl
        · exact Or.inl hKx
        · exact Or.inr hKx
      · rintro (rfl | rfl)
        · refine ⟨Finset.ssubset_insert haF, ?_⟩
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset haG hFG.1, fun heq ↦ ?_⟩
          have hc := congrArg Finset.card heq
          rw [Finset.card_insert_of_notMem haF, hcard] at hc
          omega
        · refine ⟨Finset.ssubset_insert hbF, ?_⟩
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hbG hFG.1, fun heq ↦ ?_⟩
          have hc := congrArg Finset.card heq
          rw [Finset.card_insert_of_notMem hbF, hcard] at hc
          omega
  stronglyFlagConnected := by
    intro Φ Ψ
    obtain ⟨Λ, hreach, hmatch⟩ := finset_flag_sfc_aux Φ Ψ (n + 1) le_rfl
    have heq : Λ = Ψ := by
      ext s
      constructor
      · intro hs
        exact hmatch s hs (by simpa using s.card_le_univ)
      · intro hs
        obtain ⟨u, hu, hcard⟩ := finset_chain_card_mem Λ.2 (by simpa using s.card_le_univ)
        have huΨ := hmatch u hu (by rw [hcard]; simpa using s.card_le_univ)
        rcases Ψ.le_or_le huΨ hs with h1 | h2
        · have heqs := Finset.eq_of_subset_of_card_le h1 (by omega)
          rwa [← heqs]
        · have heqs := Finset.eq_of_subset_of_card_le h2 (by omega)
          rwa [heqs]
    rwa [heq] at hreach

/-- The $n$-simplex is a regular abstract $n$-polytope. -/
theorem simplex_isRegular (n : ℕ) : IsRegular (Finset (Fin (n + 1))) := by
  have hrank : ∀ s : Finset (Fin (n + 1)),
      rank (Finset (Fin (n + 1))) s = (s.card : ℤ) - 1 := by
    have huniq : (fun s : Finset (Fin (n + 1)) ↦ (s.card : ℤ) - 1) =
        rank (Finset (Fin (n + 1))) := by
      apply rank_unique (P := Finset (Fin (n + 1))) (n := n)
      · intro a b hab
        have := Finset.card_lt_card hab
        dsimp only; omega
      · intro s
        have := s.card_le_univ
        simp only [Fintype.card_fin] at this
        omega
      · exact fun _ hC _ hk1 hk2 ↦ finset_exists_rank_mem hC hk1 hk2
    exact congrFun huniq.symm
  have hfilter_card : ∀ k : ℕ, k ≤ n + 1 →
      (Finset.univ.filter (fun y : Fin (n + 1) ↦ y.val < k)).card = k := by
    intro k hk
    have heq_set : Finset.univ.filter (fun y : Fin (n + 1) ↦ y.val < k) =
        Finset.image (fun i : Fin k ↦ ⟨i.val, by omega⟩) Finset.univ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      constructor
      · intro hz; exact ⟨⟨z.val, hz⟩, rfl⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩; exact hv
    rw [heq_set, Finset.card_image_of_injective _ (fun a b h ↦ by
      cases a; cases b; simp only [Fin.mk.injEq] at h; subst h; rfl),
      Finset.card_univ, Fintype.card_fin]
  let Φ₀ : Flag (Finset (Fin (n + 1))) := by
    refine ⟨{s | ∃ k : ℕ, k ≤ n + 1 ∧
        s = Finset.univ.filter (fun x : Fin (n + 1) ↦ x.val < k)},
      ?_, ?_⟩
    · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _
      rcases le_total a b with hab | hba
      · exact Or.inl fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
      · exact Or.inr fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
    · intro T hT hsub
      apply Set.Subset.antisymm hsub
      intro x hxT
      have hxle : x.card ≤ n + 1 := by simpa using x.card_le_univ
      have hmem : Finset.univ.filter (fun y : Fin (n + 1) ↦ y.val < x.card) ∈ T :=
        hsub ⟨x.card, hxle, rfl⟩
      have hcf := hfilter_card x.card hxle
      rcases hT.total hxT hmem with h1 | h2
      · have heq := Finset.eq_of_subset_of_card_le h1 (by omega)
        exact ⟨x.card, hxle, heq⟩
      · have heq := Finset.eq_of_subset_of_card_le h2 (by omega)
        exact ⟨x.card, hxle, heq.symm⟩
  have hface_spec : ∀ j : Fin n,
      Φ₀.face j = Finset.univ.filter (fun x : Fin (n + 1) ↦ x.val < j.val + 1) := by
    intro j
    have hcard_j : (Φ₀.face j).card = j.val + 1 := by
      have := Φ₀.rank_face j
      rw [hrank] at this
      omega
    rcases Φ₀.face_mem j with ⟨k, hk, heq⟩
    rw [heq] at hcard_j ⊢
    rw [hfilter_card k hk] at hcard_j
    rw [hcard_j]
  apply isRegular_of_forall_adj_sameFlagOrbit Φ₀
  intro i
  let σ : Equiv.Perm (Fin (n + 1)) :=
    Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  let g : Aut (Finset (Fin (n + 1))) :=
    ⟨⟨⟨Finset.map σ.toEmbedding, Finset.map σ.symm.toEmbedding,
      fun s ↦ by simp [Finset.map_map], fun s ↦ by simp [Finset.map_map]⟩,
      fun {a b} ↦ by simp⟩⟩
  refine ⟨g, ?_⟩
  apply Flag.adj_unique
  · intro j hji
    have hj_mem : Φ₀.face j ∈ (actFlag Φ₀ g).1 := by
      have hfix : actFace (Φ₀.face j) g = Φ₀.face j := by
        rw [hface_spec j]
        change Finset.map σ.toEmbedding (Finset.univ.filter _) = _
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hij : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        constructor
        · rintro ⟨y, hy, rfl⟩
          dsimp [σ]
          rw [Equiv.swap_apply_def]
          split_ifs with h1 h2
          · subst h1; dsimp at hy ⊢; omega
          · subst h2; dsimp at hy ⊢; omega
          · exact hy
        · intro hx
          refine ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩
          dsimp [σ]
          rw [Equiv.swap_apply_def]
          split_ifs with h1 h2
          · subst h1; dsimp at hx ⊢; omega
          · subst h2; dsimp at hx ⊢; omega
          · exact hx
      rw [← hfix]
      exact actFace_mem_actFlag (Φ₀.face_mem j) g
    exact (actFlag Φ₀ g).face_eq_of_mem hj_mem (Φ₀.rank_face j)
  · intro heq
    rw [face_actFlag] at heq
    have hmem : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ∈ actFace (Φ₀.face i) g := by
      change (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ∈
        Finset.map σ.toEmbedding (Φ₀.face i)
      rw [Finset.mem_map]
      refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
      · rw [hface_spec i]; simp
      · simp [σ]
    rw [heq, hface_spec i] at hmem
    simp at hmem

end Simplex

section Polygon

/-- The face poset of the abstract $p$-gon (for $p = 0$, the infinite apeirogon over `ZMod 0 = ℤ`;
for $p \ge 2$, the finite $p$-gon over `ZMod p`). -/
inductive PolygonPoset (p : ℕ) : Type
  /-- The unique least face of rank `-1`. -/
  | bot : PolygonPoset p
  /-- A vertex (rank `0` face) indexed by `ZMod p`. -/
  | vertex : ZMod p → PolygonPoset p
  /-- An edge (rank `1` face) indexed by `ZMod p`. -/
  | edge : ZMod p → PolygonPoset p
  /-- The unique greatest face of rank `2`. -/
  | top : PolygonPoset p
  deriving DecidableEq

namespace PolygonPoset

variable {p : ℕ}

/-- Incidence relation on `PolygonPoset p`: vertex `i` lies on edges `i` and `i - 1`. -/
@[expose] def leRel : PolygonPoset p → PolygonPoset p → Prop
  | .bot, _ => True
  | _, .top => True
  | .vertex i, .vertex j => i = j
  | .edge i, .edge j => i = j
  | .vertex i, .edge j => i = j ∨ i = j + 1
  | _, _ => False

instance instPartialOrder : PartialOrder (PolygonPoset p) where
  le := leRel
  le_refl x := by cases x <;> simp [leRel]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [leRel] at hab hbc ⊢
    · exact hab.trans hbc
    · rcases hbc with rfl | rfl
      · left; exact hab
      · right; exact hab
    · rcases hab with rfl | rfl
      · left; exact hbc
      · right; rw [hbc]
    · exact hab.trans hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [leRel] at hab hba
    · rfl
    · subst hab; rfl
    · subst hab; rfl
    · rfl

instance instBoundedOrder : BoundedOrder (PolygonPoset p) where
  bot := .bot
  bot_le x := by cases x <;> trivial
  top := .top
  le_top x := by cases x <;> trivial

/-- Standard rank function on `PolygonPoset p`. -/
@[expose] def rawRank : PolygonPoset p → ℤ
  | .bot => -1
  | .vertex _ => 0
  | .edge _ => 1
  | .top => 2

@[simp]
theorem rawRank_bot : rawRank (.bot : PolygonPoset p) = -1 := rfl

@[simp]
theorem rawRank_vertex (i : ZMod p) : rawRank (.vertex i : PolygonPoset p) = 0 := rfl

@[simp]
theorem rawRank_edge (i : ZMod p) : rawRank (.edge i : PolygonPoset p) = 1 := rfl

@[simp]
theorem rawRank_top : rawRank (.top : PolygonPoset p) = 2 := rfl

/-- `rawRank` is strictly monotone on `PolygonPoset p`. -/
theorem rawRank_strictMono : StrictMono (rawRank (p := p)) := by
  intro a b hab
  have hle : leRel a b := hab.le
  have hne : a ≠ b := hab.ne
  cases a <;> cases b <;> simp only [leRel, rawRank] at hle ⊢
  · exact absurd rfl hne
  · omega
  · omega
  · omega
  · exact absurd (congrArg vertex hle) hne
  · omega
  · omega
  · exact absurd (congrArg edge hle) hne
  · omega
  · exact absurd rfl hne

/-- The flag `{⊥, vertex (if b then i + 1 else i), edge i, ⊤}` of `PolygonPoset p`. -/
@[expose] def stdFlag (i : ZMod p) (b : Bool) : Flag (PolygonPoset p) where
  val := {.bot, .vertex (if b then i + 1 else i), .edge i, .top}
  property := by
    have hchain : IsChain (· ≤ ·)
        ({.bot, .vertex (if b then i + 1 else i), .edge i, .top} : Set (PolygonPoset p)) := by
      rintro x hx y hy hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals
        try exact absurd rfl hne
        try (left; exact bot_le)
        try (right; exact bot_le)
        try (left; exact le_top)
        try (right; exact le_top)
      · left; cases b <;> simp [(· ≤ ·), leRel]
      · right; cases b <;> simp [(· ≤ ·), leRel]
    refine ⟨hchain, fun T hT hsub ↦ Set.Subset.antisymm hsub fun x hxT ↦ ?_⟩
    cases x with
    | bot => simp
    | top => simp
    | vertex v =>
      have hv_mem : PolygonPoset.vertex (if b then i + 1 else i) ∈ T := hsub (by simp)
      rcases hT.total hxT hv_mem with h1 | h2
      · change v = _ at h1; subst h1; simp
      · change _ = v at h2; subst h2; simp
    | edge e =>
      have he_mem : PolygonPoset.edge i ∈ T := hsub (by simp)
      rcases hT.total hxT he_mem with h1 | h2
      · change e = i at h1; subst h1; simp
      · change i = e at h2; subst h2; simp

private lemma eq_stdFlag_of_flag (Φ : Flag (PolygonPoset p)) :
    ∃ (i : ZMod p) (b : Bool), Φ = stdFlag i b := by
  have hex_e : ∃ i : ZMod p, .edge i ∈ Φ.1 := by
    by_contra hno_e
    push Not at hno_e
    by_cases hex_v : ∃ v : ZMod p, .vertex v ∈ Φ.1
    · obtain ⟨v, hv⟩ := hex_v
      have hsub : Φ.1 ⊆ (stdFlag v false).1 := by
        intro x hx
        cases x with
        | bot => simp [stdFlag]
        | top => simp [stdFlag]
        | edge e => exact absurd hx (hno_e e)
        | vertex w =>
          rcases Φ.le_or_le hx hv with h1 | h2
          · change w = v at h1; subst h1; simp [stdFlag]
          · change v = w at h2; subst h2; simp [stdFlag]
      have heq := Φ.2.2 (stdFlag v false).isChain hsub
      have hin : PolygonPoset.edge v ∈ Φ.1 := heq ▸ by simp [stdFlag]
      exact hno_e v hin
    · push Not at hex_v
      have hsub : Φ.1 ⊆ (stdFlag 0 false).1 := by
        intro x hx
        cases x with
        | bot => simp [stdFlag]
        | top => simp [stdFlag]
        | edge e => exact absurd hx (hno_e e)
        | vertex w => exact absurd hx (hex_v w)
      have heq := Φ.2.2 (stdFlag 0 false).isChain hsub
      have hin : PolygonPoset.edge 0 ∈ Φ.1 := heq ▸ by simp [stdFlag]
      exact hno_e 0 hin
  obtain ⟨i, hi⟩ := hex_e
  have hex_v : ∃ v : ZMod p, .vertex v ∈ Φ.1 := by
    by_contra hno_v
    push Not at hno_v
    have hsub : Φ.1 ⊆ (stdFlag i false).1 := by
      intro x hx
      cases x with
      | bot => simp [stdFlag]
      | top => simp [stdFlag]
      | vertex w => exact absurd hx (hno_v w)
      | edge e =>
        rcases Φ.le_or_le hx hi with h1 | h2
        · change e = i at h1; subst h1; simp [stdFlag]
        · change i = e at h2; subst h2; simp [stdFlag]
    have heq := Φ.2.2 (stdFlag i false).isChain hsub
    have hin : PolygonPoset.vertex i ∈ Φ.1 := heq ▸ by simp [stdFlag]
    exact hno_v i hin
  obtain ⟨v, hv⟩ := hex_v
  have hvi : PolygonPoset.vertex v ≤ PolygonPoset.edge i := by
    rcases Φ.le_or_le hv hi with h1 | h2
    · exact h1
    · exfalso; exact h2
  change v = i ∨ v = i + 1 at hvi
  rcases hvi with hv_eq | hv_eq
  · subst hv_eq
    refine ⟨v, false, ?_⟩
    apply Flag.ext
    exact Φ.2.2 (stdFlag v false).isChain (by
      intro x hx
      cases x with
      | bot => simp [stdFlag]
      | top => simp [stdFlag]
      | vertex w =>
        rcases Φ.le_or_le hx hv with h1 | h2
        · change w = v at h1; subst h1; simp [stdFlag]
        · change v = w at h2; subst h2; simp [stdFlag]
      | edge e =>
        rcases Φ.le_or_le hx hi with h1 | h2
        · change e = v at h1; subst h1; simp [stdFlag]
        · change v = e at h2; subst h2; simp [stdFlag])
  · subst hv_eq
    refine ⟨i, true, ?_⟩
    apply Flag.ext
    exact Φ.2.2 (stdFlag i true).isChain (by
      intro x hx
      cases x with
      | bot => simp [stdFlag]
      | top => simp [stdFlag]
      | vertex w =>
        rcases Φ.le_or_le hx hv with h1 | h2
        · change w = i + 1 at h1; subst h1; simp [stdFlag]
        · change i + 1 = w at h2; subst h2; simp [stdFlag]
      | edge e =>
        rcases Φ.le_or_le hx hi with h1 | h2
        · change e = i at h1; subst h1; simp [stdFlag]
        · change i = e at h2; subst h2; simp [stdFlag])

private lemma one_ne_zero_zmod (hp : p = 0 ∨ 2 ≤ p) : (1 : ZMod p) ≠ 0 := by
  rcases hp with rfl | hp2
  · decide
  · have : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero

private lemma stdFlag_exists_rank_mem {C : Set (PolygonPoset p)}
    (hC : IsMaxChain (· ≤ ·) C) {k : ℤ} (hk1 : -1 ≤ k) (hk2 : k ≤ 2) :
    ∃ x ∈ C, rawRank x = k := by
  obtain ⟨i, b, heq⟩ := eq_stdFlag_of_flag ⟨C, hC⟩
  have hC_eq : C = (stdFlag i b).1 := congrArg Subtype.val heq
  rw [hC_eq]
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact ⟨.bot, by simp [stdFlag], rfl⟩
  · exact ⟨.vertex (if b then i + 1 else i), by simp [stdFlag], rfl⟩
  · exact ⟨.edge i, by simp [stdFlag], rfl⟩
  · exact ⟨.top, by simp [stdFlag], rfl⟩

private lemma stdFlag_adj_bool (hp : p = 0 ∨ 2 ≤ p) (i : ZMod p) :
    Adjacent (stdFlag i false) (stdFlag i true) := by
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero_zmod hp
  have hne_i : i ≠ i + 1 := fun h ↦ h10 (by
    have := congrArg (fun z ↦ z - i) h; simpa using this.symm)
  refine ⟨.vertex i, by simp [stdFlag], .vertex (i + 1), by simp [stdFlag],
    fun h ↦ by injection h with h'; exact hne_i h', ?_⟩
  ext x
  simp only [stdFlag, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | bot => simp
  | top => simp
  | edge e => simp
  | vertex v =>
    simp only [reduceCtorEq, false_or, or_false, vertex.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact absurd rfl h
    · rintro ⟨rfl, h⟩; exact absurd rfl h

private lemma stdFlag_adj_succ (hp : p = 0 ∨ 2 ≤ p) (i : ZMod p) :
    Adjacent (stdFlag i true) (stdFlag (i + 1) false) := by
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero_zmod hp
  have hne_i : i ≠ i + 1 := fun h ↦ h10 (by
    have := congrArg (fun z ↦ z - i) h; simpa using this.symm)
  refine ⟨.edge i, by simp [stdFlag], .edge (i + 1), by simp [stdFlag],
    fun h ↦ by injection h with h'; exact hne_i h', ?_⟩
  ext x
  simp only [stdFlag, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | bot => simp
  | top => simp
  | vertex v => simp
  | edge e =>
    simp only [reduceCtorEq, false_or, or_false, edge.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact absurd rfl h
    · rintro ⟨rfl, h⟩; exact absurd rfl h

/-- `PolygonPoset p` is an abstract $2$-polytope whenever `p = 0` (apeirogon) or `2 ≤ p`
($p$-gon). -/
theorem isAbstractPolytope (hp : p = 0 ∨ 2 ≤ p) : IsAbstractPolytope (PolygonPoset p) 2 where
  exists_rank := by
    refine ⟨rawRank, rawRank_strictMono, ?_, fun _ hC _ hk1 hk2 ↦
      stdFlag_exists_rank_mem hC hk1 hk2⟩
    intro x; cases x <;> simp [rawRank]
  diamond := by
    intro F G hFG ⟨H, hFH, hHG⟩
    have h1 := rawRank_strictMono hFH.lt
    have h2 := rawRank_strictMono hHG.lt
    have hF_le : -1 ≤ rawRank F := by cases F <;> simp [rawRank]
    have hG_le : rawRank G ≤ 2 := by cases G <;> simp [rawRank]
    have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero_zmod hp
    have hr : (rawRank F = -1 ∧ rawRank G = 1) ∨ (rawRank F = 0 ∧ rawRank G = 2) := by
      by_cases hrF : rawRank F = -1
      · have hrG : rawRank G = 1 := by
          by_contra hne
          have hrG2 : rawRank G = 2 := by omega
          have hGs : G = .top := by cases G <;> simp [rawRank] at hrG2 ⊢
          have hFs : F = .bot := by cases F <;> simp [rawRank] at hrF ⊢
          subst hFs hGs
          cases H with
          | bot => simp [rawRank] at h1
          | top => simp [rawRank] at h2
          | vertex v =>
            exact hHG.2 (c := .edge v)
              (lt_of_le_of_ne (Or.inl rfl) (by rintro ⟨⟩))
              (lt_of_le_of_ne trivial (by rintro ⟨⟩))
          | edge e =>
            exact hFH.2 (c := .vertex e)
              (lt_of_le_of_ne trivial (by rintro ⟨⟩))
              (lt_of_le_of_ne (Or.inl rfl) (by rintro ⟨⟩))
        exact Or.inl ⟨hrF, hrG⟩
      · exact Or.inr ⟨by omega, by omega⟩
    rcases hr with ⟨hrF, hrG⟩ | ⟨hrF, hrG⟩
    · have hFb : F = .bot := by cases F <;> simp [rawRank] at hrF ⊢
      subst hFb
      cases G with
      | edge j =>
        refine ⟨.vertex j, .vertex (j + 1), ?_, ?_⟩
        · intro heq
          injection heq with hjeq
          have h01 : (0 : ZMod p) = 1 := by
            have := congrArg (fun z ↦ z - j) hjeq
            simpa using this
          exact h10 h01.symm
        · intro K
          constructor
          · rintro ⟨hFK, hKG⟩
            cases K with
            | bot => exact absurd rfl hFK.ne
            | top => exact absurd hKG.le (by simp [(· ≤ ·), leRel])
            | edge e =>
              have hle : e = j := hKG.le
              exact absurd (congrArg PolygonPoset.edge hle) hKG.ne
            | vertex v =>
              rcases (show v = j ∨ v = j + 1 from hKG.le) with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨lt_of_le_of_ne trivial (by rintro ⟨⟩),
                lt_of_le_of_ne (Or.inl rfl) (by rintro ⟨⟩)⟩
            · exact ⟨lt_of_le_of_ne trivial (by rintro ⟨⟩),
                lt_of_le_of_ne (Or.inr rfl) (by rintro ⟨⟩)⟩
      | _ => simp [rawRank] at hrG
    · have hGt : G = .top := by cases G <;> simp [rawRank] at hrG ⊢
      subst hGt
      cases F with
      | vertex v =>
        refine ⟨.edge v, .edge (v - 1), ?_, ?_⟩
        · intro heq
          injection heq with hveq
          have h01 : (0 : ZMod p) = 1 := by
            have := congrArg (fun z ↦ v - z) hveq
            simpa using this
          exact h10 h01.symm
        · intro K
          constructor
          · rintro ⟨hFK, hKG⟩
            cases K with
            | bot => exact absurd hFK.le (by simp [(· ≤ ·), leRel])
            | top => exact absurd rfl hKG.ne
            | vertex w =>
              have hle : v = w := hFK.le
              exact absurd (congrArg PolygonPoset.vertex hle) hFK.ne
            | edge e =>
              rcases (show v = e ∨ v = e + 1 from hFK.le) with rfl | hve
              · exact Or.inl rfl
              · right
                apply congrArg PolygonPoset.edge
                rw [hve]
                ring
          · rintro (rfl | rfl)
            · exact ⟨lt_of_le_of_ne (Or.inl rfl) (by rintro ⟨⟩),
                lt_of_le_of_ne trivial (by rintro ⟨⟩)⟩
            · exact ⟨lt_of_le_of_ne (Or.inr (by ring)) (by rintro ⟨⟩),
                lt_of_le_of_ne trivial (by rintro ⟨⟩)⟩
      | _ => simp [rawRank] at hrF
  stronglyFlagConnected := by
    intro Φ Ψ
    obtain ⟨i₁, b₁, rfl⟩ := eq_stdFlag_of_flag Φ
    obtain ⟨i₂, b₂, rfl⟩ := eq_stdFlag_of_flag Ψ
    have hadj0 := stdFlag_adj_bool hp
    have hadj1 := stdFlag_adj_succ hp
    by_cases heq_flag : stdFlag i₁ b₁ = stdFlag i₂ b₂
    · rw [heq_flag]
    · by_cases he_eq : i₁ = i₂
      · subst he_eq
        cases b₁ <;> cases b₂
        · exact absurd rfl heq_flag
        · exact Relation.ReflTransGen.single
            ⟨hadj0 i₁, Set.inter_subset_left, Set.inter_subset_right⟩
        · exact Relation.ReflTransGen.single
            ⟨(hadj0 i₁).symm, Set.inter_subset_left, Set.inter_subset_right⟩
        · exact absurd rfl heq_flag
      · by_cases hv_eq : (if b₁ then i₁ + 1 else i₁) = (if b₂ then i₂ + 1 else i₂)
        · cases b₁ <;> cases b₂
          · dsimp at hv_eq
            exact absurd hv_eq he_eq
          · dsimp at hv_eq
            subst hv_eq
            exact Relation.ReflTransGen.single
              ⟨(hadj1 i₂).symm, Set.inter_subset_left, Set.inter_subset_right⟩
          · dsimp at hv_eq
            subst hv_eq
            exact Relation.ReflTransGen.single
              ⟨hadj1 i₁, Set.inter_subset_left, Set.inter_subset_right⟩
          · dsimp at hv_eq
            exact absurd (add_right_cancel hv_eq) he_eq
        · have hinter : (stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1 = {.bot, .top} := by
            ext x
            simp only [stdFlag, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            cases x with
            | bot => simp
            | top => simp
            | vertex v =>
              simp only [reduceCtorEq, false_or, or_false, vertex.injEq]
              exact ⟨fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hv_eq, False.elim⟩
            | edge e =>
              simp only [reduceCtorEq, false_or, or_false, edge.injEq]
              exact ⟨fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) he_eq, False.elim⟩
          have hsub_any : ∀ (i : ZMod p) (b : Bool),
              (stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1 ⊆ (stdFlag i b).1 := by
            intro i b
            rw [hinter]
            rintro x (rfl | rfl) <;> simp [stdFlag]
          have hstep_fwd : ∀ i : ZMod p,
              Relation.ReflTransGen
                (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
                  ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₁.1 ∧
                  ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₂.1)
                (stdFlag i false) (stdFlag (i + 1) false) := by
            intro i
            exact Relation.ReflTransGen.head ⟨hadj0 i, hsub_any i false, hsub_any i true⟩
              (Relation.ReflTransGen.single ⟨hadj1 i, hsub_any i true, hsub_any (i + 1) false⟩)
          have hstep_bwd : ∀ i : ZMod p,
              Relation.ReflTransGen
                (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
                  ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₁.1 ∧
                  ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₂.1)
                (stdFlag i false) (stdFlag (i - 1) false) := by
            intro i
            have hadj_rev : Adjacent (stdFlag i false) (stdFlag (i - 1) true) := by
              have := (hadj1 (i - 1)).symm
              rwa [sub_add_cancel] at this
            exact Relation.ReflTransGen.head
              ⟨hadj_rev, hsub_any i false, hsub_any (i - 1) true⟩
              (Relation.ReflTransGen.single
                ⟨(hadj0 (i - 1)).symm, hsub_any (i - 1) true, hsub_any (i - 1) false⟩)
          have hwalk_nat : ∀ (i : ZMod p) (m : ℕ),
              Relation.ReflTransGen
                (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
                  ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₁.1 ∧
                  ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₂.1)
                (stdFlag i false) (stdFlag (i + m) false) := by
            intro i m
            induction m with
            | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
            | succ m ihm =>
              rw [Nat.cast_succ, ← add_assoc]
              exact ihm.trans (hstep_fwd (i + m))
          have hwalk_int : ∀ (i : ZMod p) (k : ℤ),
              Relation.ReflTransGen
                (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
                  ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₁.1 ∧
                  ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₂.1)
                (stdFlag i false) (stdFlag (i + k) false) := by
            intro i k
            cases k with
            | ofNat m => simpa using hwalk_nat i m
            | negSucc m =>
              have hneg : ∀ t : ℕ,
                  Relation.ReflTransGen
                    (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
                      ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₁.1 ∧
                      ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₂.1)
                    (stdFlag i false) (stdFlag (i - t) false) := by
                intro t
                induction t with
                | zero => simp only [Nat.cast_zero, sub_zero]; exact Relation.ReflTransGen.refl
                | succ t iht =>
                  have hsub' : i - ((t + 1 : ℕ) : ZMod p) = i - t - 1 := by push_cast; ring
                  rw [hsub']
                  exact iht.trans (hstep_bwd (i - t))
              simpa [Int.negSucc_eq, sub_eq_add_neg] using hneg (m + 1)
          have hex_int : ∃ k : ℤ, i₁ + (k : ZMod p) = i₂ := by
            rcases hp with rfl | hp2
            · exact ⟨i₂ - i₁, add_sub_cancel i₁ i₂⟩
            · have : NeZero p := ⟨by omega⟩
              exact ⟨(i₂ - i₁).val, by rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]⟩
          obtain ⟨k, hk⟩ := hex_int
          have h1 : Relation.ReflTransGen
              (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
                ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₁.1 ∧
                ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₂.1)
              (stdFlag i₁ b₁) (stdFlag i₁ false) := by
            cases b₁
            · exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single
                ⟨(hadj0 i₁).symm, hsub_any i₁ true, hsub_any i₁ false⟩
          have h2 : Relation.ReflTransGen
              (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧
                ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₁.1 ∧
                ((stdFlag i₁ b₁).1 ∩ (stdFlag i₂ b₂).1) ⊆ Λ₂.1)
              (stdFlag i₂ false) (stdFlag i₂ b₂) := by
            cases b₂
            · exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single
                ⟨hadj0 i₂, hsub_any i₂ false, hsub_any i₂ true⟩
          exact h1.trans ((hk ▸ hwalk_int i₁ k).trans h2)

/-- For `2 ≤ p`, `PolygonPoset p` has `polygonOrder = p`. -/
theorem polygonOrder_eq (hp : 2 ≤ p) :
    have : IsAbstractPolytope (PolygonPoset p) 2 := isAbstractPolytope (Or.inr hp)
    polygonOrder (PolygonPoset p) = p := by
  have : IsAbstractPolytope (PolygonPoset p) 2 := isAbstractPolytope (Or.inr hp)
  have hrank : rank (PolygonPoset p) = rawRank := by
    symm
    apply rank_unique (P := PolygonPoset p) (n := 2) rawRank_strictMono
    · intro x; cases x <;> simp
    · exact fun _ hC _ hk1 hk2 ↦ stdFlag_exists_rank_mem hC hk1 hk2
  have hset :
      {v : PolygonPoset p | rank (PolygonPoset p) v = 0} = Set.range PolygonPoset.vertex := by
    ext x
    rw [hrank]
    cases x <;> simp
  dsimp only
  rw [polygonOrder_def, hset, Function.Injective.encard_range (fun a b h ↦ by injection h)]
  have : NeZero p := ⟨by omega⟩
  rw [ENat.card_eq_coe_fintype_card, ZMod.card]

end PolygonPoset

end Polygon

end PaperLib.AbstractPolytope
