module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CrossWheelGlue

/-!
# Boundary-Edge Uncontraction Step for Non-Crossing Outer Cycles

This module implements Case 5 (`SimpleGraph.exists_map_of_contractBoundary`): given a simple
connected planar combinatorial map `M'` of the boundary-edge contraction `G / xv` (where
`x = C[0]` and `v ∉ C`) in an internally 4-connected non-crossing graph with no nontrivial
4-separation, we show that no `G`-neighbor of `x` lies strictly between the minimum and maximum
`σ`-indices of `G`-neighbors of `v` around `x`, and apply `exists_uncontract_boundary_edge` to
lift `M'` to a simple planar map of `G` with outer face cycle `C`.
-/

@[expose] public section

namespace SimpleGraph

universe u

open CombMap

/-! ### Section 1: Elementary Walk and Encard Helpers -/

private lemma encard_triple_le {α : Type*} (a b c : α) :
    ({a, b, c} : Set α).encard ≤ 3 := by
  have hbc : ({b, c} : Set α).encard ≤ 2 := by
    calc ({b, c} : Set α).encard ≤ ({c} : Set α).encard + 1 := Set.encard_insert_le {c} b
      _ = 2 := by rw [Set.encard_singleton]; norm_num
  calc ({a, b, c} : Set α).encard ≤ ({b, c} : Set α).encard + 1 :=
        Set.encard_insert_le {b, c} a
    _ ≤ 2 + 1 := by gcongr
    _ = 3 := by norm_num

private lemma encard_four_eq {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set α).encard = 4 := by
  rw [Set.encard_insert_of_notMem (by simp [hab, hac, had]),
    Set.encard_insert_of_notMem (by simp [hbc, hbd]),
    Set.encard_insert_of_notMem (by simp [hcd]),
    Set.encard_singleton]
  norm_num

/-- If a 4-element subset `{a, b, c, d}` contains a set `S` with `4 ≤ S.encard`, then
`S = {a, b, c, d}`. -/
private lemma eq_four_of_subset_of_encard_ge {α : Type*} {S : Set α} {a b c d : α}
    (hsub : S ⊆ {a, b, c, d}) (h4 : 4 ≤ S.encard)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    S = {a, b, c, d} := by
  have hfin : ({a, b, c, d} : Set α).Finite := by simp
  have hcard : ({a, b, c, d} : Set α).encard = 4 := encard_four_eq hab hac had hbc hbd hcd
  have heq_card : S.encard = ({a, b, c, d} : Set α).encard :=
    le_antisymm (Set.encard_le_encard hsub) (hcard ▸ h4)
  exact Set.Finite.eq_of_subset_of_encard_le' hfin hsub heq_card.ge

/-- In a simple path `p` starting at `s` and ending at `t`, if `w ∈ p.support` with `w ≠ s` and
`w ≠ t` has only `s` as neighbor in the ambient graph, we reach a contradiction. -/
private lemma path_not_mem_of_unique_neighbor {V : Type*} {H : SimpleGraph V} {s t w : V}
    (p : H.Walk s t) (hp : p.IsPath) (hws : w ≠ s) (hwt : w ≠ t)
    (hN : ∀ z : V, H.Adj w z → z = s) : w ∉ p.support := by
  classical
  intro hw
  let q := p.dropUntil w hw
  cases hq_def : q with
  | nil => exact hwt rfl
  | @cons _ z _ hwz r =>
    have hzs : z = s := hN z hwz
    have hs_in_qtail : s ∈ q.support.tail := by
      rw [← hzs, hq_def, Walk.support_cons, List.tail_cons]
      exact r.start_mem_support
    have htake := p.take_spec hw
    have hsupp_eq : p.support = (p.takeUntil w hw).support ++ q.support.tail := by
      have h1 := Walk.support_append (p.takeUntil w hw) q
      rw [htake] at h1
      exact h1
    have hnodup : p.support.Nodup := hp.support_nodup
    rw [hsupp_eq] at hnodup
    have hdisj := (List.nodup_append.mp hnodup).2.2
    exact hdisj s (p.takeUntil w hw).start_mem_support s hs_in_qtail rfl

/-- If `w ≠ t` has neighbors only in `{a, b}` in `H`, then `w` cannot lie on a walk ending at `t`
that avoids both `a` and `b`. -/
private lemma path_not_mem_of_two_neighbors_avoid_both {V : Type*} {H : SimpleGraph V}
    {s t w a b : V} (p : H.Walk s t) (hwt : w ≠ t)
    (ha : a ∉ p.support) (hb : b ∉ p.support)
    (hN : ∀ z : V, H.Adj w z → z = a ∨ z = b) : w ∉ p.support := by
  classical
  intro hw
  cases hq : p.dropUntil w hw with
  | nil => exact hwt rfl
  | @cons _ z _ hwz _ =>
    have hz_mem : z ∈ p.support := by
      have h1 : z ∈ (p.dropUntil w hw).support := by rw [hq]; simp
      exact Walk.support_dropUntil_subset_support p hw h1
    rcases hN z hwz with rfl | rfl
    · exact ha hz_mem
    · exact hb hz_mem

/-! ### Section 2: Pocket Analysis Helpers for Boundary-Edge Contraction -/

/-- Lift a `≤ 3`-separation `(A', B')` of the contracted graph `M'.toSimpleGraph` (containing `x'`
in the separator and three distinct vertices `u₁, u₂, u₃ ∈ B' \ {x'}`) back to `G` and deduce via
`hno4` that exactly one of `{u₁, u₂, u₃}` lies in `B' \ A'` with exact `G`-neighborhood of size 4.
-/
private lemma contractBoundary_pocket {U : Type u}
    {G : SimpleGraph U} {C : List U}
    (hC : G.HasCycle C) (h4C : 4 ≤ C.length)
    (hdeg4 : ∀ v : U, v ∉ C → 4 ≤ (G.neighborSet v).encard)
    (hno4 : ∀ A B : Set U, G.IsSeparation A B → (∀ u ∈ C, u ∈ A) → (A \ B).Nonempty →
      (A ∩ B).encard ≤ 4 → (B \ A).encard ≤ 1)
    {x v : U} (hv : v ∉ C) (hxv : G.Adj x v)
    {H' : SimpleGraph {u : U // u ≠ v}}
    (hG_to_H' : ∀ a b : {u : U // u ≠ v}, G.Adj a.1 b.1 → H'.Adj a b)
    {u₁ u₂ u₃ : {u : U // u ≠ v}}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (h1x : u₁ ≠ ⟨x, hxv.ne⟩) (h2x : u₂ ≠ ⟨x, hxv.ne⟩) (h3x : u₃ ≠ ⟨x, hxv.ne⟩)
    {A' B' : Set {u : U // u ≠ v}} (hsep' : H'.IsSeparation A' B')
    (hC'A : ∀ u ∈ C.pmap (fun u (hu : u ≠ v) ↦ (⟨u, hu⟩ : {u : U // u ≠ v}))
      (fun _ hu h ↦ hv (h ▸ hu)), u ∈ A')
    (hx'in : (⟨x, hxv.ne⟩ : {u : U // u ≠ v}) ∈ A' ∩ B')
    (hu1B : u₁ ∈ B') (hu2B : u₂ ∈ B') (hu3B : u₃ ∈ B')
    (hAB'3 : (A' ∩ B').encard ≤ 3) :
    (u₁ ∈ B' \ A' ∧ G.neighborSet u₁.1 = {v, x, u₂.1, u₃.1}) ∨
    (u₂ ∈ B' \ A' ∧ G.neighborSet u₂.1 = {v, x, u₁.1, u₃.1}) ∨
    (u₃ ∈ B' \ A' ∧ G.neighborSet u₃.1 = {v, x, u₁.1, u₂.1}) := by
  classical
  let U' := {u : U // u ≠ v}
  let x' : U' := ⟨x, hxv.ne⟩
  let A : Set U := Subtype.val '' A' ∪ {v}
  let B : Set U := Subtype.val '' B' ∪ {v}
  have hsep : G.IsSeparation A B := by
    refine ⟨?_, ?_⟩
    · ext z
      simp only [A, B, Set.mem_union, Set.mem_image, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      by_cases hzv : z = v
      · exact Or.inl (Or.inr hzv)
      · rcases (hsep'.1.symm ▸ Set.mem_univ (⟨z, hzv⟩ : U')) with hA | hB
        · exact Or.inl (Or.inl ⟨⟨z, hzv⟩, hA, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨z, hzv⟩, hB, rfl⟩)
    · intro p hp q hq hadj
      have hpv : p ≠ v := fun h ↦ hp.2 (Or.inr h)
      have hqv : q ≠ v := fun h ↦ hq.2 (Or.inr h)
      obtain ⟨p', hp'A, hp'eq⟩ := hp.1.resolve_right hpv
      obtain ⟨q', hq'B, hq'eq⟩ := hq.1.resolve_right hqv
      have hp'nB : p' ∉ B' := fun h ↦ hp.2 (Or.inl ⟨p', h, hp'eq⟩)
      have hq'nA : q' ∉ A' := fun h ↦ hq.2 (Or.inl ⟨q', h, hq'eq⟩)
      exact hsep'.2 ⟨hp'A, hp'nB⟩ ⟨hq'B, hq'nA⟩ (hG_to_H' p' q' (hp'eq ▸ hq'eq ▸ hadj))
  have hCA : ∀ u ∈ C, u ∈ A := fun u hu ↦
    Or.inl ⟨⟨u, fun h ↦ hv (h ▸ hu)⟩, hC'A _ (List.mem_pmap.mpr ⟨u, hu, rfl⟩), rfl⟩
  have hAB_eq : A ∩ B = Subtype.val '' (A' ∩ B') ∪ {v} := by
    ext z
    simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a', ha', rfl⟩ | rfl, ⟨b', hb', hba⟩ | hzv⟩
      · exact Or.inl ⟨a', ⟨ha', Subtype.ext hba ▸ hb'⟩, rfl⟩
      · exact Or.inr hzv
      · exact Or.inr rfl
      · exact Or.inr rfl
    · rintro (⟨a', ⟨ha', hb'⟩, rfl⟩ | rfl)
      · exact ⟨Or.inl ⟨a', ha', rfl⟩, Or.inl ⟨a', hb', rfl⟩⟩
      · exact ⟨Or.inr rfl, Or.inr rfl⟩
  have hAB4 : (A ∩ B).encard ≤ 4 := by
    rw [hAB_eq]
    calc (Subtype.val '' (A' ∩ B') ∪ {v}).encard
        ≤ (Subtype.val '' (A' ∩ B')).encard + ({v} : Set U).encard := Set.encard_union_le _ _
      _ ≤ (A' ∩ B').encard + 1 := by
          rw [Set.encard_singleton]; gcongr; exact Set.encard_image_le _ _
      _ ≤ 3 + 1 := by gcongr
      _ = 4 := by norm_num
  have hAB_ne : (A \ B).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hC_sub : {u : U | u ∈ C} ⊆ Subtype.val '' (A' ∩ B') := fun u hu ↦ by
      have huA : u ∈ A := hCA u hu
      have huB : u ∈ B := by
        by_contra hunB; exact Set.eq_empty_iff_forall_notMem.mp hempty u ⟨huA, hunB⟩
      have hin : u ∈ A ∩ B := ⟨huA, huB⟩
      rw [hAB_eq] at hin
      exact hin.resolve_right (fun h ↦ hv (h ▸ hu))
    have hC_card : (4 : ℕ∞) ≤ ({u : U | u ∈ C}).encard := by
      have h1 : ({u : U | u ∈ C}).encard = (C.toFinset : Set U).encard := by
        congr 1; ext u; simp
      rw [h1, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hC.2.1]
      exact_mod_cast h4C
    have hle : (4 : ℕ∞) ≤ 3 := calc
      (4 : ℕ∞) ≤ ({u : U | u ∈ C}).encard := hC_card
      _ ≤ (Subtype.val '' (A' ∩ B')).encard := Set.encard_le_encard hC_sub
      _ ≤ (A' ∩ B').encard := Set.encard_image_le _ _
      _ ≤ 3 := hAB'3
    exact absurd hle (by decide)
  have hBA1 : (B \ A).encard ≤ 1 := hno4 A B hsep hCA hAB_ne hAB4
  have hBA'_eq : Subtype.val '' (B' \ A') = B \ A := by
    ext z
    simp only [A, B, Set.mem_image, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z', ⟨hz'B, hz'nA⟩, rfl⟩
      exact ⟨Or.inl ⟨z', hz'B, rfl⟩, fun h ↦ h.elim (fun ⟨a', ha', heq⟩ ↦
        hz'nA (Subtype.ext heq ▸ ha')) z'.2⟩
    · rintro ⟨⟨z', hz'B, rfl⟩ | rfl, hnot⟩
      · exact ⟨z', ⟨hz'B, fun h ↦ hnot (Or.inl ⟨z', h, rfl⟩)⟩, rfl⟩
      · exact (hnot (Or.inr rfl)).elim
  have hBA'1 : (B' \ A').encard ≤ 1 := by
    rwa [← Subtype.val_injective.encard_image, hBA'_eq]
  have hBA'_sub : (B' \ A').Subsingleton := Set.encard_le_one_iff_subsingleton.mp hBA'1
  have hnot_all_in : ¬ (u₁ ∈ A' ∧ u₂ ∈ A' ∧ u₃ ∈ A') := by
    rintro ⟨h1A, h2A, h3A⟩
    have h4sub : ({x', u₁, u₂, u₃} : Set U') ⊆ A' ∩ B' := by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hx'in
      · exact ⟨h1A, hu1B⟩
      · exact ⟨h2A, hu2B⟩
      · exact ⟨h3A, hu3B⟩
    have h4le : (4 : ℕ∞) ≤ 3 := calc
      (4 : ℕ∞) = ({x', u₁, u₂, u₃} : Set U').encard :=
        (encard_four_eq h1x.symm h2x.symm h3x.symm h12 h13 h23).symm
      _ ≤ (A' ∩ B').encard := Set.encard_le_encard h4sub
      _ ≤ 3 := hAB'3
    exact absurd h4le (by decide)
  have hdeg_eq : ∀ {w t₁ t₂ : U'}, w ∈ B' \ A' → t₁ ∈ A' ∩ B' → t₂ ∈ A' ∩ B' →
      t₁ ≠ t₂ → t₁ ≠ x' → t₂ ≠ x' →
      G.neighborSet w.1 = {v, x, t₁.1, t₂.1} := by
    intro w t₁ t₂ hw ht₁ ht₂ ht12 ht1x ht2x
    have hAB'_eq : A' ∩ B' = {x', t₁, t₂} := by
      have hsub : ({x', t₁, t₂} : Set U') ⊆ A' ∩ B' := by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hx'in
        · exact ht₁
        · exact ht₂
      have hfin : (A' ∩ B').Finite := Set.finite_of_encard_le_coe hAB'3
      have hcard3 : ({x', t₁, t₂} : Set U').encard = 3 := by
        rw [Set.encard_insert_of_notMem (by simp [ht1x.symm, ht2x.symm]),
          Set.encard_insert_of_notMem (by simp [ht12]), Set.encard_singleton]; norm_num
      exact (Set.Finite.eq_of_subset_of_encard_le' hfin hsub (hcard3 ▸ hAB'3)).symm
    have hw_nC : w.1 ∉ C := fun h ↦ hw.2 (hC'A w (List.mem_pmap.mpr ⟨w.1, h, rfl⟩))
    have hN_sub : G.neighborSet w.1 ⊆ {v, x, t₁.1, t₂.1} := fun y hwy ↦ by
      by_cases hyv : y = v
      · exact Or.inl hyv
      · let y' : U' := ⟨y, hyv⟩
        have hadj' : H'.Adj w y' := hG_to_H' w y' hwy
        have hy'A : y' ∈ A' := by
          by_contra hy'nA
          have hy'B : y' ∈ B' := (hsep'.1.symm ▸ Set.mem_univ y').resolve_left hy'nA
          exact hadj'.ne (hBA'_sub hw ⟨hy'B, hy'nA⟩)
        have hy'B : y' ∈ B' := by
          by_contra hy'nB
          exact hsep'.2 ⟨hy'A, hy'nB⟩ hw hadj'.symm
        have hy'in : y' ∈ A' ∩ B' := ⟨hy'A, hy'B⟩
        rw [hAB'_eq] at hy'in
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy'in
        rcases hy'in with h | h | h
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
    exact eq_four_of_subset_of_encard_ge hN_sub (hdeg4 w.1 hw_nC)
      hxv.ne.symm t₁.2.symm t₂.2.symm
      (fun h ↦ ht1x (Subtype.ext h.symm)) (fun h ↦ ht2x (Subtype.ext h.symm))
      (fun h ↦ ht12 (Subtype.ext h))
  by_cases h1A : u₁ ∈ A'
  · by_cases h2A : u₂ ∈ A'
    · have h3nA : u₃ ∉ A' := fun h3A ↦ hnot_all_in ⟨h1A, h2A, h3A⟩
      exact Or.inr (Or.inr ⟨⟨hu3B, h3nA⟩,
        hdeg_eq ⟨hu3B, h3nA⟩ ⟨h1A, hu1B⟩ ⟨h2A, hu2B⟩ h12 h1x h2x⟩)
    · have h3A : u₃ ∈ A' := by
        by_contra h3nA
        exact h23 (hBA'_sub ⟨hu2B, h2A⟩ ⟨hu3B, h3nA⟩)
      exact Or.inr (Or.inl ⟨⟨hu2B, h2A⟩,
        hdeg_eq ⟨hu2B, h2A⟩ ⟨h1A, hu1B⟩ ⟨h3A, hu3B⟩ h13 h1x h3x⟩)
  · have h2A : u₂ ∈ A' := by
      by_contra h2nA; exact h12 (hBA'_sub ⟨hu1B, h1A⟩ ⟨hu2B, h2nA⟩)
    have h3A : u₃ ∈ A' := by
      by_contra h3nA; exact h13 (hBA'_sub ⟨hu1B, h1A⟩ ⟨hu3B, h3nA⟩)
    exact Or.inl ⟨⟨hu1B, h1A⟩,
      hdeg_eq ⟨hu1B, h1A⟩ ⟨h2A, hu2B⟩ ⟨h3A, hu3B⟩ h23 h2x h3x⟩

/-- Rule out an endpoint pocket (`w_end = nt a` or `w_end = nt b`) using
`jordan_triangle_encloses_between` and `InternalFourConn`. -/
private lemma contractBoundary_no_end_pocket {U : Type u} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {C : List U}
    (h4 : G.InternalFourConn C) {x v : U} (hv : v ∉ C) (hxv : G.Adj x v)
    {D' : Type} [Fintype D'] [DecidableEq D']
    (M' : CombMap {u : U // u ≠ v} D') [Nonempty D']
    (hP' : M'.IsPlanar) (hS' : M'.IsSimple) (hconn' : M'.toSimpleGraph.Connected)
    (hno' : ∀ u, ∃ d : D', M'.src d = u)
    (hG_to_M' : ∀ a b : {u : U // u ≠ v}, G.Adj a.1 b.1 → M'.toSimpleGraph.Adj a b)
    {d_out : D'}
    (hfc : M'.IsFaceCycleAt (C.pmap (fun u (hu : u ≠ v) ↦ (⟨u, hu⟩ : {u : U // u ≠ v}))
      (fun _ hu h ↦ hv (h ▸ hu))) d_out)
    (hx'_src : M'.src d_out = ⟨x, hxv.ne⟩)
    {deg a m b : ℕ}
    (hmin : ∀ t, 0 < t → t < deg → (M'.σ ^ t) d_out ≠ d_out)
    (ha_lt : a < deg) (ham : a < m) (hmb : m < b) (hb_lt : b < deg)
    {w_end w_other : {u : U // u ≠ v}}
    (hor : (w_end = M'.tgt ((M'.σ ^ a) d_out) ∧ w_other = M'.tgt ((M'.σ ^ b) d_out)) ∨
      (w_end = M'.tgt ((M'.σ ^ b) d_out) ∧ w_other = M'.tgt ((M'.σ ^ a) d_out)))
    (hwend_nC : w_end.1 ∉ C)
    (hN_end : G.neighborSet w_end.1 =
      {v, x, (M'.tgt ((M'.σ ^ m) d_out)).1, w_other.1}) : False := by
  classical
  let U' := {u : U // u ≠ v}
  let x' : U' := ⟨x, hxv.ne⟩
  let nt : ℕ → U' := fun t ↦ M'.tgt ((M'.σ ^ t) d_out)
  have hnt_ne_x' : ∀ t, nt t ≠ x' := fun t h ↦
    hS'.1 ((M'.σ ^ t) d_out) (by rw [M'.src_σ_pow, hx'_src]; exact h.symm)
  have hnt_inj : ∀ {t₁ t₂}, t₁ < deg → t₂ < deg → nt t₁ = nt t₂ → t₁ = t₂ :=
    fun h₁ h₂ hEq ↦ M'.tgt_σ_pow_injective hS' d_out hmin h₁ h₂ hEq
  have hwe_wo : G.Adj w_end.1 w_other.1 := by
    change w_other.1 ∈ G.neighborSet w_end.1
    rw [hN_end]; simp
  have hab_adj : M'.toSimpleGraph.Adj (nt a) (nt b) := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hG_to_M' _ _ hwe_wo
    · exact (hG_to_M' _ _ hwe_wo).symm
  have henclose := M'.jordan_triangle_encloses_between hconn' hP' hS' hno' hfc
    hmin ham hmb hb_lt hab_adj
  let S₃ : Set U := {x, v, w_other.1}
  have hntm_nS3 : (nt m).1 ∉ S₃ := by
    simp only [S₃, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · exact hnt_ne_x' m (Subtype.ext h)
    · exact (nt m).2 h
    · rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact absurd (hnt_inj (by omega) hb_lt (Subtype.ext h)) (by omega)
      · exact absurd (hnt_inj (by omega) ha_lt (Subtype.ext h)) (by omega)
  let R : Set U := {u : U | ∃ (hu : u ∉ S₃),
    (G.induce S₃ᶜ).Reachable ⟨(nt m).1, hntm_nS3⟩ ⟨u, hu⟩}
  have hntm_R : (nt m).1 ∈ R := ⟨hntm_nS3, .refl _⟩
  have hC_nR : ∀ c ∈ C, c ∉ R := fun c hcC ⟨hcS3, hreach⟩ ↦ by
    obtain ⟨p_raw⟩ := hreach
    let p := p_raw.toPath.1
    have hp_path : p.IsPath := p_raw.toPath.2
    have hwe_nS3 : w_end.1 ∉ S₃ := by
      simp only [S₃, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h | h)
      · rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hnt_ne_x' a (Subtype.ext h)
        · exact hnt_ne_x' b (Subtype.ext h)
      · exact w_end.2 h
      · exact hwe_wo.ne h
    have hwe_ne_m : (⟨w_end.1, hwe_nS3⟩ : ↥(S₃ᶜ)) ≠ ⟨(nt m).1, hntm_nS3⟩ := fun h ↦ by
      have hv' := congrArg Subtype.val h
      rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd (hnt_inj ha_lt (by omega) (Subtype.ext hv')) (by omega)
      · exact absurd (hnt_inj hb_lt (by omega) (Subtype.ext hv')) (by omega)
    have hwe_ne_c : (⟨w_end.1, hwe_nS3⟩ : ↥(S₃ᶜ)) ≠ ⟨c, hcS3⟩ := fun h ↦
      hwend_nC (congrArg Subtype.val h ▸ hcC)
    have hwe_nmem : (⟨w_end.1, hwe_nS3⟩ : ↥(S₃ᶜ)) ∉ p.support := by
      refine path_not_mem_of_unique_neighbor p hp_path hwe_ne_m hwe_ne_c fun z hz ↦ ?_
      have hzm : z.1 ∈ G.neighborSet w_end.1 := hz
      rw [hN_end] at hzm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzm
      rcases hzm with h | h | h | h
      · exact absurd (Or.inr (Or.inl h)) z.2
      · exact absurd (Or.inl h) z.2
      · exact Subtype.ext h
      · exact absurd (Or.inr (Or.inr h)) z.2
    have hcv : c ≠ v := fun h ↦ hv (h ▸ hcC)
    obtain ⟨q, hq_supp⟩ := walk_lift_edges
      (fun z : ↥(S₃ᶜ) ↦ (⟨z.1, fun h ↦ z.2 (Or.inr (Or.inl h))⟩ : U')) p
      (fun u w huw ↦ hG_to_M' _ _ (p.adj_of_mem_edges huw))
    have hq_nx : M'.src d_out ∉ q.support := by
      rw [hx'_src, hq_supp, List.mem_map]
      rintro ⟨z, _, hz⟩
      exact z.2 (Or.inl (congrArg (Subtype.val : U' → U) hz))
    have hcC' : (⟨c, hcv⟩ : U') ∈ C.pmap (fun u (hu : u ≠ v) ↦ (⟨u, hu⟩ : U'))
        (fun _ hu h ↦ hv (h ▸ hu)) := List.mem_pmap.mpr ⟨c, hcC, rfl⟩
    rcases henclose ⟨c, hcv⟩ hcC' q hq_nx with hma | hmb'
    · rw [hq_supp, List.mem_map] at hma
      obtain ⟨z, hz_mem, hza⟩ := hma
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hz_eq : z = ⟨(nt a).1, hwe_nS3⟩ := Subtype.ext (congrArg (Subtype.val : U' → U) hza)
        exact hwe_nmem (hz_eq ▸ hz_mem)
      · exact z.2 (Or.inr (Or.inr (congrArg (Subtype.val : U' → U) hza)))
    · rw [hq_supp, List.mem_map] at hmb'
      obtain ⟨z, hz_mem, hzb⟩ := hmb'
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact z.2 (Or.inr (Or.inr (congrArg (Subtype.val : U' → U) hzb)))
      · have hz_eq : z = ⟨(nt b).1, hwe_nS3⟩ := Subtype.ext (congrArg (Subtype.val : U' → U) hzb)
        exact hwe_nmem (hz_eq ▸ hz_mem)
  have hsepR : G.IsSeparation Rᶜ (R ∪ S₃) := by
    refine ⟨by ext z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
               exact (Classical.em (z ∈ R)).symm.imp id Or.inl,
      fun p hp q hq hadj ↦ ?_⟩
    have hqR : q ∈ R := hq.1.resolve_right fun h ↦ hq.2 (fun hR ↦ hR.1 h)
    have hpS3 : p ∉ S₃ := fun h ↦ hp.2 (Or.inr h)
    obtain ⟨hqS3, hreach⟩ := hqR
    exact hp.1 ⟨hpS3, hreach.trans
      (show (G.induce S₃ᶜ).Adj ⟨q, hqS3⟩ ⟨p, hpS3⟩ from hadj.symm).reachable⟩
  have hinter_le : (Rᶜ ∩ (R ∪ S₃)).encard ≤ 3 := by
    have hsub : Rᶜ ∩ (R ∪ S₃) ⊆ S₃ := fun z ⟨h1, h2⟩ ↦ h2.resolve_left h1
    exact (Set.encard_le_encard hsub).trans (encard_triple_le x v w_other.1)
  have hemp := h4 Rᶜ (R ∪ S₃) hsepR hC_nR hinter_le
  have hmem : (nt m).1 ∈ (R ∪ S₃) \ Rᶜ := ⟨Or.inl hntm_R, fun h ↦ h hntm_R⟩
  rw [hemp] at hmem; exact hmem.elim

/-- Rule out a middle pocket (`w = nt m` with `N_G(nt m) = {v, x, nt a, nt b}`): either `v` has
no other neighbor (contradicting `InternalFourConn`), or a 4th neighbor `nt s` triggers
`menger_three_to_cycle`, yielding either a crossing pair on `C` or a 4-separation with
`2 ≤ |B₃ \ A₃|` contradicting `hno4`. -/
private lemma contractBoundary_mid_pocket {U : Type u} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {C : List U}
    (hC : G.HasCycle C) (h4C : 4 ≤ C.length) (hnc : G.NoCrossCycle C)
    (h4 : G.InternalFourConn C)
    (hno4 : ∀ A B : Set U, G.IsSeparation A B → (∀ u ∈ C, u ∈ A) → (A \ B).Nonempty →
      (A ∩ B).encard ≤ 4 → (B \ A).encard ≤ 1)
    {x v : U} (hx0 : C.get ⟨0, by omega⟩ = x) (hv : v ∉ C) (hxv : G.Adj x v)
    {D' : Type} [Fintype D'] [DecidableEq D']
    (M' : CombMap {u : U // u ≠ v} D') [Nonempty D']
    (hP' : M'.IsPlanar) (hS' : M'.IsSimple) (hconn' : M'.toSimpleGraph.Connected)
    (hno' : ∀ u, ∃ d : D', M'.src d = u)
    (hG_to_M' : ∀ a b : {u : U // u ≠ v}, G.Adj a.1 b.1 → M'.toSimpleGraph.Adj a b)
    (hM'_adj_cases : ∀ a b : {u : U // u ≠ v}, M'.toSimpleGraph.Adj a b →
      G.Adj a.1 b.1 ∨ (a = ⟨x, hxv.ne⟩ ∧ G.Adj v b.1) ∨ (b = ⟨x, hxv.ne⟩ ∧ G.Adj v a.1))
    {d_out : D'}
    (h3' : 3 ≤ (C.pmap (fun u (hu : u ≠ v) ↦ (⟨u, hu⟩ : {u : U // u ≠ v}))
      (fun _ hu h ↦ hv (h ▸ hu))).length)
    (hnd' : (C.pmap (fun u (hu : u ≠ v) ↦ (⟨u, hu⟩ : {u : U // u ≠ v}))
      (fun _ hu h ↦ hv (h ▸ hu))).Nodup)
    (hfc : M'.IsFaceCycleAt (C.pmap (fun u (hu : u ≠ v) ↦ (⟨u, hu⟩ : {u : U // u ≠ v}))
      (fun _ hu h ↦ hv (h ▸ hu))) d_out)
    (hx'_src : M'.src d_out = ⟨x, hxv.ne⟩)
    {deg a m b : ℕ}
    (hdeg_pos : 0 < deg) (hpow_deg : (M'.σ ^ deg) d_out = d_out)
    (hmin : ∀ t, 0 < t → t < deg → (M'.σ ^ t) d_out ≠ d_out)
    (hV_idx : ∀ (y : U) (hvy : G.Adj v y), y ≠ x →
      ∃ t < deg, M'.tgt ((M'.σ ^ t) d_out) = ⟨y, fun h ↦ G.loopless.irrefl v (h ▸ hvy)⟩)
    (hlo : ∀ t < a, ¬ G.Adj v (M'.tgt ((M'.σ ^ t) d_out)).1)
    (hhi : ∀ t, b < t → t < deg → ¬ G.Adj v (M'.tgt ((M'.σ ^ t) d_out)).1)
    (ha_lt : a < deg) (ham : a < m) (hmb : m < b) (hb_lt : b < deg)
    (hntm_nC : (M'.tgt ((M'.σ ^ m) d_out)).1 ∉ C)
    (hN_m : G.neighborSet (M'.tgt ((M'.σ ^ m) d_out)).1 =
      {v, x, (M'.tgt ((M'.σ ^ a) d_out)).1, (M'.tgt ((M'.σ ^ b) d_out)).1}) : False := by
  classical
  let U' := {u : U // u ≠ v}
  let C' : List U' := C.pmap (fun u hu ↦ ⟨u, hu⟩) (fun _ hu h ↦ hv (h ▸ hu))
  have hpos : 0 < C.length := by omega
  have hC'_len : C'.length = C.length := List.length_pmap
  have hC'_get : ∀ i : Fin C'.length, (C'.get i).1 = C.get ⟨i.1, hC'_len ▸ i.2⟩ := fun i ↦ by
    simp [C', List.get_eq_getElem]
  let x' : U' := ⟨x, hxv.ne⟩
  have hC'0 : C'.get ⟨0, by omega⟩ = x' := Subtype.ext ((hC'_get ⟨0, by omega⟩).trans hx0)
  let nt : ℕ → U' := fun t ↦ M'.tgt ((M'.σ ^ t) d_out)
  have hnt_ne_x' : ∀ t, nt t ≠ x' := fun t h ↦
    hS'.1 ((M'.σ ^ t) d_out) (by rw [M'.src_σ_pow, hx'_src]; exact h.symm)
  have hnt_inj : ∀ {t₁ t₂}, t₁ < deg → t₂ < deg → nt t₁ = nt t₂ → t₁ = t₂ :=
    fun h₁ h₂ hEq ↦ M'.tgt_σ_pow_injective hS' d_out hmin h₁ h₂ hEq
  have hne_am : nt a ≠ nt m := fun h ↦ absurd (hnt_inj ha_lt (by omega) h) (by omega)
  have hne_ab : nt a ≠ nt b := fun h ↦ absurd (hnt_inj ha_lt hb_lt h) (by omega)
  have hne_mb : nt m ≠ nt b := fun h ↦ absurd (hnt_inj (by omega) hb_lt h) (by omega)
  let Gx' := M'.toSimpleGraph.induce {u : U' | u ≠ x'}
  have hwalk_to_M' : ∀ {s t : {u : U' // u ≠ x'}} (P : Gx'.Walk s t),
      ∃ q : M'.toSimpleGraph.Walk s.1 t.1,
        q.support = P.support.map Subtype.val ∧ (P.IsPath → q.IsPath) := fun {s t} P ↦ by
    let q : M'.toSimpleGraph.Walk s.1 t.1 := P.map (Embedding.induce {u : U' | u ≠ x'}).toHom
    have hq_s : q.support = P.support.map Subtype.val := Walk.support_map _ P
    exact ⟨q, hq_s, fun hP ↦
      (Walk.isPath_def q).mpr (hq_s ▸ hP.support_nodup.map Subtype.val_injective)⟩
  have hwalk_to_G : ∀ {s t : {u : U' // u ≠ x'}} (P : Gx'.Walk s t),
      ∃ q : G.Walk s.1.1 t.1.1, q.support = P.support.map (fun z ↦ z.1.1) := fun P ↦ by
    refine walk_lift_edges (fun z : {u : U' // u ≠ x'} ↦ z.1.1) P fun u w huw ↦ ?_
    rcases hM'_adj_cases u.1 w.1 (P.adj_of_mem_edges huw) with hG | ⟨hux, _⟩ | ⟨hwx, _⟩
    · exact hG
    · exact absurd hux u.2
    · exact absurd hwx w.2
  have hma : G.Adj (nt m).1 (nt a).1 := by
    change (nt a).1 ∈ G.neighborSet (nt m).1; rw [hN_m]; simp [nt]
  have hmb_adj : G.Adj (nt m).1 (nt b).1 := by
    change (nt b).1 ∈ G.neighborSet (nt m).1; rw [hN_m]; simp [nt]
  by_cases hv_extra : ∃ y : U, G.Adj v y ∧ y ∉ ({x, (nt a).1, (nt m).1, (nt b).1} : Set U)
  · obtain ⟨y, hvy, hy_not⟩ := hv_extra
    have hy_not' : y ≠ x ∧ y ≠ (nt a).1 ∧ y ≠ (nt m).1 ∧ y ≠ (nt b).1 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hy_not
    obtain ⟨s, hs_lt, hnts⟩ := hV_idx y hvy hy_not'.1
    have hvs : G.Adj v (nt s).1 := by
      change G.Adj v (M'.tgt ((M'.σ ^ s) d_out)).1; rw [hnts]; exact hvy
    have hsa : s ≠ a := fun h ↦ hy_not'.2.1 (congrArg Subtype.val (hnts.symm.trans (congrArg nt h)))
    have hsm : s ≠ m := fun h ↦
      hy_not'.2.2.1 (congrArg Subtype.val (hnts.symm.trans (congrArg nt h)))
    have hsb : s ≠ b := fun h ↦
      hy_not'.2.2.2 (congrArg Subtype.val (hnts.symm.trans (congrArg nt h)))
    have has : a < s := by
      by_contra hle; push Not at hle
      exact hlo s (lt_of_le_of_ne hle hsa) hvs
    have hsb_lt : s < b := by
      by_contra hle; push Not at hle
      exact hhi s (lt_of_le_of_ne hle hsb.symm) hs_lt hvs
    have hne_as : nt a ≠ nt s := fun h ↦ hsa (hnt_inj hs_lt ha_lt h.symm)
    have hne_sb : nt s ≠ nt b := fun h ↦ hsb (hnt_inj hs_lt hb_lt h)
    have hne_ms : nt m ≠ nt s := fun h ↦ hsm (hnt_inj hs_lt (by omega) h.symm)
    rcases menger_three_to_cycle M'.toSimpleGraph (C := C') x' (nt a) (nt s) (nt b)
        hne_as hne_ab hne_sb (hnt_ne_x' a) (hnt_ne_x' s) (hnt_ne_x' b) with
      ⟨ta, ts, tb, Pa, Ps, Pb, hta, hts, htb, hPa, hPs, hPb, hPa_int, hPs_int, hPb_int,
        hd_as, _, hd_sb⟩ |
      ⟨A₂', B₂', hsep₂', hC'A₂, hx'in₂, haB₂, hsB₂, hbB₂, hAB₂'3⟩
    · obtain ⟨ia, hia⟩ := List.mem_iff_get.mp hta
      obtain ⟨is_, his⟩ := List.mem_iff_get.mp hts
      obtain ⟨ib, hib⟩ := List.mem_iff_get.mp htb
      have hia_pos : 0 < ia.1 := Nat.pos_of_ne_zero fun h0 ↦
        ta.2 (hia.symm.trans ((congrArg C'.get (Fin.ext h0)).trans hC'0))
      have his_pos : 0 < is_.1 := Nat.pos_of_ne_zero fun h0 ↦
        ts.2 (his.symm.trans ((congrArg C'.get (Fin.ext h0)).trans hC'0))
      have hib_pos : 0 < ib.1 := Nat.pos_of_ne_zero fun h0 ↦
        tb.2 (hib.symm.trans ((congrArg C'.get (Fin.ext h0)).trans hC'0))
      obtain ⟨qa, hqa_s, hqa_p⟩ := hwalk_to_M' Pa
      obtain ⟨qs, hqs_s, hqs_p⟩ := hwalk_to_M' Ps
      obtain ⟨qb, hqb_s, _⟩ := hwalk_to_M' Pb
      have hlt_as : ia.1 < is_.1 :=
        M'.jordan_order_of_two_paths hconn' hP' hS' hno' h3' hnd' hfc hdeg_pos hpow_deg hmin
          has hs_lt hia_pos his_pos (qa.copy rfl hia.symm) (qs.copy rfl his.symm)
          (by rw [Walk.isPath_def, Walk.support_copy]; exact (hqa_p hPa).support_nodup)
          (fun u h1 h2 ↦ by
            rw [Walk.support_copy, hqa_s, List.mem_map] at h1
            rw [Walk.support_copy, hqs_s, List.mem_map] at h2
            obtain ⟨z1, hz1, rfl⟩ := h1; obtain ⟨z2, hz2, hEq⟩ := h2
            exact hd_as hz1 (Subtype.ext hEq ▸ hz2))
          (by rw [Walk.support_copy, hC'0, hqa_s, List.mem_map]
              rintro ⟨z, _, hz⟩; exact z.2 hz)
          (by rw [Walk.support_copy, hC'0, hqs_s, List.mem_map]
              rintro ⟨z, _, hz⟩; exact z.2 hz)
          (fun u hu hne ↦ by
            rw [Walk.support_copy, hqa_s, List.mem_map] at hu
            obtain ⟨z, hz, rfl⟩ := hu
            exact hPa_int z hz fun h ↦ hne ((congrArg Subtype.val h).trans hia.symm))
          (fun u hu hne ↦ by
            rw [Walk.support_copy, hqs_s, List.mem_map] at hu
            obtain ⟨z, hz, rfl⟩ := hu
            exact hPs_int z hz fun h ↦ hne ((congrArg Subtype.val h).trans his.symm))
      have hlt_sb : is_.1 < ib.1 :=
        M'.jordan_order_of_two_paths hconn' hP' hS' hno' h3' hnd' hfc hdeg_pos hpow_deg hmin
          hsb_lt hb_lt his_pos hib_pos (qs.copy rfl his.symm) (qb.copy rfl hib.symm)
          (by rw [Walk.isPath_def, Walk.support_copy]; exact (hqs_p hPs).support_nodup)
          (fun u h1 h2 ↦ by
            rw [Walk.support_copy, hqs_s, List.mem_map] at h1
            rw [Walk.support_copy, hqb_s, List.mem_map] at h2
            obtain ⟨z1, hz1, rfl⟩ := h1; obtain ⟨z2, hz2, hEq⟩ := h2
            exact hd_sb hz1 (Subtype.ext hEq ▸ hz2))
          (by rw [Walk.support_copy, hC'0, hqs_s, List.mem_map]
              rintro ⟨z, _, hz⟩; exact z.2 hz)
          (by rw [Walk.support_copy, hC'0, hqb_s, List.mem_map]
              rintro ⟨z, _, hz⟩; exact z.2 hz)
          (fun u hu hne ↦ by
            rw [Walk.support_copy, hqs_s, List.mem_map] at hu
            obtain ⟨z, hz, rfl⟩ := hu
            exact hPs_int z hz fun h ↦ hne ((congrArg Subtype.val h).trans his.symm))
          (fun u hu hne ↦ by
            rw [Walk.support_copy, hqb_s, List.mem_map] at hu
            obtain ⟨z, hz, rfl⟩ := hu
            exact hPb_int z hz fun h ↦ hne ((congrArg Subtype.val h).trans hib.symm))
      let ma' : {u : U' // u ≠ x'} := ⟨nt m, hnt_ne_x' m⟩
      let a' : {u : U' // u ≠ x'} := ⟨nt a, hnt_ne_x' a⟩
      let b' : {u : U' // u ≠ x'} := ⟨nt b, hnt_ne_x' b⟩
      have hN_Gx : ∀ z : {u : U' // u ≠ x'}, Gx'.Adj ma' z → z = a' ∨ z = b' := fun z hz ↦ by
        rcases hM'_adj_cases (nt m) z.1 hz with hG | ⟨hmx, _⟩ | ⟨hzx, _⟩
        · have hmem : z.1.1 ∈ G.neighborSet (nt m).1 := hG
          rw [hN_m] at hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h | h | h | h
          · exact absurd h z.1.2
          · exact absurd (Subtype.ext h) z.2
          · exact Or.inl (Subtype.ext (Subtype.ext h))
          · exact Or.inr (Subtype.ext (Subtype.ext h))
        · exact absurd hmx (hnt_ne_x' m)
        · exact absurd hzx z.2
      have htsC : ts.1.1 ∈ C := by
        have h1 := hC'_get is_
        rw [his] at h1
        rw [h1]
        exact List.get_mem C _
      have hm_nPs : ma' ∉ Ps.support :=
        path_not_mem_of_two_neighbors_avoid_both Ps
          (fun h ↦ hntm_nC (congrArg (fun z : {u : U' // u ≠ x'} ↦ z.1.1) h ▸ htsC))
          (fun h ↦ hd_as Pa.start_mem_support h)
          (fun h ↦ hd_sb h Pb.start_mem_support) hN_Gx
      obtain ⟨Ga, hGa_s⟩ := hwalk_to_G Pa
      obtain ⟨Gs, hGs_s⟩ := hwalk_to_G Ps
      obtain ⟨Gb, hGb_s⟩ := hwalk_to_G Pb
      let w1 : G.Walk x ts.1.1 := .cons hxv (.cons hvs Gs)
      let w2 : G.Walk ta.1.1 tb.1.1 :=
        Ga.reverse.append (.cons hma.symm (.cons hmb_adj Gb))
      have hdisj_w : w1.support.Disjoint w2.support := by
        intro z hz1 hz2
        have hz1' : z = x ∨ z = v ∨ z ∈ Gs.support := by simpa [w1] using hz1
        have hz2' : z ∈ Ga.support ∨ z = (nt m).1 ∨ z ∈ Gb.support := by
          simp only [w2, Walk.support_append, Walk.support_reverse, Walk.support_cons,
            List.tail_cons, List.mem_append, List.mem_reverse, List.mem_cons] at hz2
          rcases hz2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        rcases hz1' with rfl | rfl | hzs
        · rcases hz2' with hza | hxm_eq | hzb
          · rw [hGa_s, List.mem_map] at hza
            obtain ⟨u, _, hu⟩ := hza; exact u.2 (Subtype.ext hu)
          · exact hnt_ne_x' m (Subtype.ext hxm_eq.symm)
          · rw [hGb_s, List.mem_map] at hzb
            obtain ⟨u, _, hu⟩ := hzb; exact u.2 (Subtype.ext hu)
        · rcases hz2' with hza | hvm_eq | hzb
          · rw [hGa_s, List.mem_map] at hza
            obtain ⟨u, _, hu⟩ := hza; exact u.1.2 hu
          · exact (nt m).2 hvm_eq.symm
          · rw [hGb_s, List.mem_map] at hzb
            obtain ⟨u, _, hu⟩ := hzb; exact u.1.2 hu
        · rw [hGs_s, List.mem_map] at hzs
          obtain ⟨u, huPs, rfl⟩ := hzs
          rcases hz2' with hza | hum | hzb
          · rw [hGa_s, List.mem_map] at hza
            obtain ⟨u', hu'Pa, hEq⟩ := hza
            have hu_eq : u' = u := Subtype.ext (Subtype.ext hEq)
            exact hd_as (hu_eq ▸ hu'Pa) huPs
          · exact hm_nPs ((Subtype.ext (Subtype.ext hum) : u = ma') ▸ huPs)
          · rw [hGb_s, List.mem_map] at hzb
            obtain ⟨u', hu'Pb, hEq⟩ := hzb
            have hu_eq : u' = u := Subtype.ext (Subtype.ext hEq)
            exact hd_sb huPs (hu_eq ▸ hu'Pb)
      exact noCross_contra_of_disjoint_walks hnc
        (j₁ := ⟨0, hpos⟩) (j₂ := ⟨ia.1, hC'_len ▸ ia.2⟩)
        (j₃ := ⟨is_.1, hC'_len ▸ is_.2⟩) (j₄ := ⟨ib.1, hC'_len ▸ ib.2⟩)
        (Fin.lt_def.mpr hia_pos) (Fin.lt_def.mpr hlt_as) (Fin.lt_def.mpr hlt_sb)
        hx0.symm (by rw [← hia, hC'_get ia]) (by rw [← his, hC'_get is_])
        (by rw [← hib, hC'_get ib]) w1 w2 hdisj_w
    · let A₂ : Set U := Subtype.val '' A₂' ∪ {v}
      let B₂ : Set U := Subtype.val '' B₂' ∪ {v}
      let A₃ : Set U := A₂ \ {(nt m).1}
      let B₃ : Set U := B₂ ∪ {(nt m).1}
      have hsep₂ : G.IsSeparation A₂ B₂ := by
        refine ⟨?_, ?_⟩
        · ext z
          simp only [A₂, B₂, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
            Set.mem_univ, iff_true]
          by_cases hzv : z = v
          · exact Or.inl (Or.inr hzv)
          · rcases (hsep₂'.1.symm ▸ Set.mem_univ (⟨z, hzv⟩ : U')) with hA | hB
            · exact Or.inl (Or.inl ⟨⟨z, hzv⟩, hA, rfl⟩)
            · exact Or.inr (Or.inl ⟨⟨z, hzv⟩, hB, rfl⟩)
        · intro p hp q hq hadj
          have hpv : p ≠ v := fun h ↦ hp.2 (Or.inr h)
          have hqv : q ≠ v := fun h ↦ hq.2 (Or.inr h)
          obtain ⟨p', hp'A, hp'eq⟩ := hp.1.resolve_right hpv
          obtain ⟨q', hq'B, hq'eq⟩ := hq.1.resolve_right hqv
          have hp'nB : p' ∉ B₂' := fun h ↦ hp.2 (Or.inl ⟨p', h, hp'eq⟩)
          have hq'nA : q' ∉ A₂' := fun h ↦ hq.2 (Or.inl ⟨q', h, hq'eq⟩)
          exact hsep₂'.2 ⟨hp'A, hp'nB⟩ ⟨hq'B, hq'nA⟩
            (hG_to_M' p' q' (hp'eq ▸ hq'eq ▸ hadj))
      have hsep₃ : G.IsSeparation A₃ B₃ := by
        refine ⟨?_, ?_⟩
        · ext z
          simp only [A₃, B₃, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
            Set.mem_univ, iff_true]
          by_cases hzm : z = (nt m).1
          · exact Or.inr (Or.inr hzm)
          · rcases (hsep₂.1.symm ▸ Set.mem_univ z) with hA | hB
            · exact Or.inl ⟨hA, hzm⟩
            · exact Or.inr (Or.inl hB)
        · intro p hp q hq hadj
          have hp₂ : p ∈ A₂ \ B₂ := ⟨hp.1.1, fun h ↦ hp.2 (Or.inl h)⟩
          have hm_contra : q = (nt m).1 → False := by
            rintro rfl
            have hp_in : p ∈ G.neighborSet (nt m).1 := hadj.symm
            rw [hN_m] at hp_in
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_in
            rcases hp_in with rfl | rfl | rfl | rfl
            · exact hp₂.2 (Or.inr rfl)
            · exact hp₂.2 (Or.inl ⟨x', hx'in₂.2, rfl⟩)
            · exact hp₂.2 (Or.inl ⟨nt a, haB₂, rfl⟩)
            · exact hp₂.2 (Or.inl ⟨nt b, hbB₂, rfl⟩)
          rcases hq.1 with hqB₂ | hqm
          · by_cases hq_eq : q = (nt m).1
            · exact hm_contra hq_eq
            · exact hsep₂.2 hp₂ ⟨hqB₂, fun hA ↦ hq.2 ⟨hA, hq_eq⟩⟩ hadj
          · exact hm_contra hqm
      have hCA₃ : ∀ u ∈ C, u ∈ A₃ := fun u hu ↦
        ⟨Or.inl ⟨⟨u, fun h ↦ hv (h ▸ hu)⟩, hC'A₂ _ (List.mem_pmap.mpr ⟨u, hu, rfl⟩), rfl⟩,
          fun h ↦ hntm_nC (h ▸ hu)⟩
      have hAB₂_eq : A₂ ∩ B₂ = Subtype.val '' (A₂' ∩ B₂') ∪ {v} := by
        ext z
        simp only [A₂, B₂, Set.mem_inter_iff, Set.mem_union, Set.mem_image,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨a', ha', rfl⟩ | rfl, ⟨b', hb', hba⟩ | hzv⟩
          · exact Or.inl ⟨a', ⟨ha', Subtype.ext hba ▸ hb'⟩, rfl⟩
          · exact Or.inr hzv
          · exact Or.inr rfl
          · exact Or.inr rfl
        · rintro (⟨a', ⟨ha', hb'⟩, rfl⟩ | rfl)
          · exact ⟨Or.inl ⟨a', ha', rfl⟩, Or.inl ⟨a', hb', rfl⟩⟩
          · exact ⟨Or.inr rfl, Or.inr rfl⟩
      have hAB₃_sub : A₃ ∩ B₃ ⊆ A₂ ∩ B₂ := fun z ⟨⟨hzA, hzm⟩, hzB⟩ ↦
        ⟨hzA, hzB.resolve_right hzm⟩
      have hAB₃_card : (A₃ ∩ B₃).encard ≤ 4 := by
        calc (A₃ ∩ B₃).encard ≤ (A₂ ∩ B₂).encard := Set.encard_le_encard hAB₃_sub
          _ = (Subtype.val '' (A₂' ∩ B₂') ∪ {v}).encard := by rw [hAB₂_eq]
          _ ≤ (Subtype.val '' (A₂' ∩ B₂')).encard + ({v} : Set U).encard :=
              Set.encard_union_le _ _
          _ ≤ (A₂' ∩ B₂').encard + 1 := by
              rw [Set.encard_singleton]; gcongr; exact Set.encard_image_le _ _
          _ ≤ 3 + 1 := by gcongr
          _ = 4 := by norm_num
      have hA₃_ne : (A₃ \ B₃).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hC_sub : {u : U | u ∈ C} ⊆ Subtype.val '' (A₂' ∩ B₂') := fun u hu ↦ by
          have huA₃ : u ∈ A₃ := hCA₃ u hu
          have huB₃ : u ∈ B₃ := by
            by_contra hunB
            exact Set.eq_empty_iff_forall_notMem.mp hempty u ⟨huA₃, hunB⟩
          have hin : u ∈ A₂ ∩ B₂ := hAB₃_sub ⟨huA₃, huB₃⟩
          rw [hAB₂_eq] at hin
          exact hin.resolve_right (fun h ↦ hv (h ▸ hu))
        have hC_card : (4 : ℕ∞) ≤ ({u : U | u ∈ C}).encard := by
          have h1 : ({u : U | u ∈ C}).encard = (C.toFinset : Set U).encard := by
            congr 1; ext u; simp
          rw [h1, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hC.2.1]
          exact_mod_cast h4C
        have hle : (4 : ℕ∞) ≤ 3 := calc
          (4 : ℕ∞) ≤ ({u : U | u ∈ C}).encard := hC_card
          _ ≤ (Subtype.val '' (A₂' ∩ B₂')).encard := Set.encard_le_encard hC_sub
          _ ≤ (A₂' ∩ B₂').encard := Set.encard_image_le _ _
          _ ≤ 3 := hAB₂'3
        exact absurd hle (by decide)
      have hex_u : ∃ u : U', (u = nt a ∨ u = nt s ∨ u = nt b) ∧ u ∈ B₂' \ A₂' := by
        by_contra hnone; push Not at hnone
        have h4sub : ({x', nt a, nt s, nt b} : Set U') ⊆ A₂' ∩ B₂' := by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hx'in₂
          · exact ⟨by by_contra h; exact hnone (nt a) (Or.inl rfl) ⟨haB₂, h⟩, haB₂⟩
          · exact ⟨by by_contra h; exact hnone (nt s) (Or.inr (Or.inl rfl)) ⟨hsB₂, h⟩, hsB₂⟩
          · exact ⟨by by_contra h; exact hnone (nt b) (Or.inr (Or.inr rfl)) ⟨hbB₂, h⟩, hbB₂⟩
        have h4le : (4 : ℕ∞) ≤ 3 := calc
          (4 : ℕ∞) = ({x', nt a, nt s, nt b} : Set U').encard :=
            (encard_four_eq (hnt_ne_x' a).symm (hnt_ne_x' s).symm (hnt_ne_x' b).symm
              hne_as hne_ab hne_sb).symm
          _ ≤ (A₂' ∩ B₂').encard := Set.encard_le_encard h4sub
          _ ≤ 3 := hAB₂'3
        exact absurd h4le (by decide)
      obtain ⟨u, hu_or, hu_diff⟩ := hex_u
      have hu_ne_m : u.1 ≠ (nt m).1 := fun h ↦ by
        have h' : u = nt m := Subtype.ext h
        rcases hu_or with rfl | rfl | rfl
        · exact hne_am h'
        · exact hne_ms h'.symm
        · exact hne_mb h'.symm
      have htwo_sub : ({(nt m).1, u.1} : Set U) ⊆ B₃ \ A₃ := by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨Or.inr rfl, fun h ↦ h.2 rfl⟩
        · exact ⟨Or.inl (Or.inl ⟨u, hu_diff.1, rfl⟩), fun h ↦
            h.1.elim (fun ⟨a', ha', heq⟩ ↦ hu_diff.2 (Subtype.ext heq ▸ ha')) u.2⟩
      have hBA₃_ge2 : (2 : ℕ∞) ≤ (B₃ \ A₃).encard := calc
        (2 : ℕ∞) = ({(nt m).1, u.1} : Set U).encard :=
          (Set.encard_pair hu_ne_m.symm).symm
        _ ≤ (B₃ \ A₃).encard := Set.encard_le_encard htwo_sub
      exact absurd (hBA₃_ge2.trans (hno4 A₃ B₃ hsep₃ hCA₃ hA₃_ne hAB₃_card)) (by decide)
  · push Not at hv_extra
    let K : Set U := {v, (nt m).1}
    let S₃ : Set U := {x, (nt a).1, (nt b).1}
    have hsepK : G.IsSeparation Kᶜ (K ∪ S₃) := by
      refine ⟨by ext z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
                 exact (Classical.em (z ∈ K)).symm.imp id Or.inl,
        fun p hp q hq hadj ↦ ?_⟩
      have hqK : q ∈ K := hq.1.resolve_right fun h ↦ hq.2 (fun hK ↦ by
        simp only [K, S₃, Set.mem_insert_iff, Set.mem_singleton_iff] at h hK
        rcases hK with rfl | rfl
        · rcases h with h1 | h2 | h3
          · exact hxv.ne h1.symm
          · exact (nt a).2 h2.symm
          · exact (nt b).2 h3.symm
        · rcases h with h1 | h2 | h3
          · exact hnt_ne_x' m (Subtype.ext h1)
          · exact hne_am (Subtype.ext h2.symm)
          · exact hne_mb (Subtype.ext h3))
      simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at hqK
      rcases hqK with rfl | rfl
      · have hp_in := hv_extra p hadj.symm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_in
        rcases hp_in with rfl | rfl | rfl | rfl
        · exact hp.2 (Or.inr (Or.inl rfl))
        · exact hp.2 (Or.inr (Or.inr (Or.inl rfl)))
        · exact hp.1 (Or.inr rfl)
        · exact hp.2 (Or.inr (Or.inr (Or.inr rfl)))
      · have hp_in : p ∈ G.neighborSet (nt m).1 := hadj.symm
        rw [hN_m] at hp_in
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_in
        rcases hp_in with rfl | rfl | rfl | rfl
        · exact hp.1 (Or.inl rfl)
        · exact hp.2 (Or.inr (Or.inl rfl))
        · exact hp.2 (Or.inr (Or.inr (Or.inl rfl)))
        · exact hp.2 (Or.inr (Or.inr (Or.inr rfl)))
    have hCK : ∀ u ∈ C, u ∈ Kᶜ := fun u hu hK ↦ by
      simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at hK
      exact hK.elim (fun h ↦ hv (h ▸ hu)) (fun h ↦ hntm_nC (h ▸ hu))
    have hS₃_card : (Kᶜ ∩ (K ∪ S₃)).encard ≤ 3 :=
      (Set.encard_le_encard
        (show Kᶜ ∩ (K ∪ S₃) ⊆ S₃ from fun z ⟨h1, h2⟩ ↦ h2.resolve_left h1)).trans
        (encard_triple_le x (nt a).1 (nt b).1)
    have hemp := h4 Kᶜ (K ∪ S₃) hsepK hCK hS₃_card
    have hv_mem : v ∈ (K ∪ S₃) \ Kᶜ := ⟨Or.inl (Or.inl rfl), fun h ↦ h (Or.inl rfl)⟩
    rw [hemp] at hv_mem; exact hv_mem.elim

/-! ### Section 3: Boundary-Edge Uncontraction Theorem -/

/-- **Case 5 (`exists_map_of_contractBoundary`)**: lift a simple planar map `M'` of the
boundary-edge contraction `G / xv` (with `x = C[0]`, `v ∉ C`, `G.Adj x v`) back to a simple
planar map `M` of `G` with outer face cycle `C`. -/
theorem exists_map_of_contractBoundary {U : Type u} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {C : List U}
    (hC : G.HasCycle C) (h4C : 4 ≤ C.length) (hnc : G.NoCrossCycle C)
    (h4 : G.InternalFourConn C)
    (hdeg4 : ∀ v : U, v ∉ C → 4 ≤ (G.neighborSet v).encard)
    (hno4 : ∀ A B : Set U, G.IsSeparation A B → (∀ u ∈ C, u ∈ A) → (A \ B).Nonempty →
      (A ∩ B).encard ≤ 4 → (B \ A).encard ≤ 1)
    {x v : U} (hx0 : C.get ⟨0, by omega⟩ = x) (hv : v ∉ C) (hxv : G.Adj x v)
    {D' : Type} [Fintype D'] [DecidableEq D']
    (M' : CombMap {u : U // u ≠ v} D')
    (hP' : M'.IsPlanar) (hS' : M'.IsSimple) (hconn' : M'.toSimpleGraph.Connected)
    (hG' : M'.toSimpleGraph = SimpleGraph.fromRel (fun a b : {u : U // u ≠ v} ↦
      G.Adj a.1 b.1 ∨ (a.1 = x ∧ G.Adj v b.1) ∨ (b.1 = x ∧ G.Adj v a.1)))
    (hF' : M'.HasFaceCycle (C.pmap (fun u hu ↦ ⟨u, hu⟩) (fun _ hu h ↦ hv (h ▸ hu)))) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap U D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph = G ∧ M.HasFaceCycle C := by
  classical
  let U' := {u : U // u ≠ v}
  let C' : List U' := C.pmap (fun u hu ↦ ⟨u, hu⟩) (fun _ hu h ↦ hv (h ▸ hu))
  have hpos : 0 < C.length := by omega
  have hC'_len : C'.length = C.length := List.length_pmap
  have h3' : 3 ≤ C'.length := by omega
  have hnd' : C'.Nodup := List.Nodup.pmap (fun a _ b _ h ↦ congrArg Subtype.val h) hC.2.1
  have hC'_get : ∀ i : Fin C'.length, (C'.get i).1 = C.get ⟨i.1, hC'_len ▸ i.2⟩ := fun i ↦ by
    simp [C', List.get_eq_getElem]
  let x' : U' := ⟨x, hxv.ne⟩
  have hC'0 : C'.get ⟨0, by omega⟩ = x' := Subtype.ext ((hC'_get ⟨0, by omega⟩).trans hx0)
  have hG_to_M' : ∀ a b : U', G.Adj a.1 b.1 → M'.toSimpleGraph.Adj a b := fun a b hab ↦ by
    rw [hG']; exact ⟨fun h ↦ hab.ne (congrArg Subtype.val h), Or.inl (Or.inl hab)⟩
  have hM'_adj_cases : ∀ a b : U', M'.toSimpleGraph.Adj a b →
      G.Adj a.1 b.1 ∨ (a = x' ∧ G.Adj v b.1) ∨ (b = x' ∧ G.Adj v a.1) := fun a b hab ↦ by
    rw [hG'] at hab
    rcases hab.2 with (h | ⟨ha, hvb⟩ | ⟨hb, hva⟩) | (h | ⟨hb, hva⟩ | ⟨ha, hvb⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Subtype.ext ha, hvb⟩)
    · exact Or.inr (Or.inr ⟨Subtype.ext hb, hva⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨Subtype.ext hb, hva⟩)
    · exact Or.inr (Or.inl ⟨Subtype.ext ha, hvb⟩)
  obtain ⟨d_out, hfc⟩ := hF'
  change M'.IsFaceCycleAt C' d_out at hfc
  let _ : Nonempty D' := ⟨d_out⟩
  have hno' := M'.noIsolated_of_faceCycle hconn' h3' hnd'
  have hx'_src : M'.src d_out = x' := by
    have h0 := hfc.src_pow ⟨0, by omega⟩
    rw [pow_zero, Equiv.Perm.one_apply] at h0
    exact h0.trans hC'0
  obtain ⟨deg, hdeg_pos, hpow_deg, hmin, hall_x⟩ := M'.exists_sigma_period d_out
  let nt : ℕ → U' := fun t ↦ M'.tgt ((M'.σ ^ t) d_out)
  have hnt_adj : ∀ t, M'.toSimpleGraph.Adj x' (nt t) := fun t ↦
    ⟨by rw [← hx'_src, ← M'.src_σ_pow t d_out]; exact hS'.1 _,
      (M'.σ ^ t) d_out, (M'.src_σ_pow t d_out).trans hx'_src, rfl⟩
  have hnt_ne_x' : ∀ t, nt t ≠ x' := fun t ↦ (hnt_adj t).ne.symm
  have hnt_inj : ∀ {t₁ t₂}, t₁ < deg → t₂ < deg → nt t₁ = nt t₂ → t₁ = t₂ :=
    fun h₁ h₂ hEq ↦ M'.tgt_σ_pow_injective hS' d_out hmin h₁ h₂ hEq
  let adjX : U' → Prop := fun u ↦ G.Adj x u.1
  let adjV : U' → Prop := fun u ↦ G.Adj v u.1
  have hcov : ∀ t < deg, adjX (nt t) ∨ adjV (nt t) := fun t _ ↦ by
    rcases hM'_adj_cases x' (nt t) (hnt_adj t) with hG | ⟨_, hV⟩ | ⟨hbad, _⟩
    · exact Or.inl hG
    · exact Or.inr hV
    · exact absurd hbad (hnt_ne_x' t)
  have hx0_adj : adjX (M'.tgt d_out) := by
    have ht0 : M'.tgt d_out = C'.get ⟨1, by omega⟩ := by
      simpa [pow_zero, Nat.mod_eq_of_lt (show 1 < C'.length by omega)] using
        hfc.tgt_pow (by omega) ⟨0, by omega⟩
    dsimp only [adjX]
    rw [ht0, hC'_get ⟨1, by omega⟩, ← hx0]
    simpa [Nat.mod_eq_of_lt (show 1 < C.length by omega)] using hC.2.2 ⟨0, hpos⟩
  have hlast_eq : (M'.σ ^ (deg - 1)) d_out = M'.α ((M'.φ ^ (C'.length - 1)) d_out) := by
    apply M'.σ.injective
    have h1 : M'.σ ((M'.σ ^ (deg - 1)) d_out) = d_out := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hpow_deg]
    have h2 : M'.σ (M'.α ((M'.φ ^ (C'.length - 1)) d_out)) = d_out := by
      rw [← M'.φ_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
        show C'.length - 1 + 1 = C'.length by omega, hfc.1]
    exact h1.trans h2.symm
  have hxlast_adj : adjX (M'.tgt ((M'.σ ^ (deg - 1)) d_out)) := by
    have hlt : M'.tgt ((M'.σ ^ (deg - 1)) d_out) = C'.get ⟨C'.length - 1, by omega⟩ := by
      rw [hlast_eq, M'.tgt_α, hfc.src_pow ⟨C'.length - 1, by omega⟩]
    dsimp only [adjX]
    rw [hlt, hC'_get ⟨C'.length - 1, by omega⟩, ← hx0]
    have hstep := hC.2.2 ⟨C.length - 1, by omega⟩
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    have hget0 : C.get ⟨(C.length - 1 + 1) % C.length, Nat.mod_lt _ hpos⟩ =
        C.get ⟨0, hpos⟩ := by
      congr 1; exact Fin.ext hmod
    rw [hget0] at hstep
    have hget_last : C.get ⟨C'.length - 1, by omega⟩ = C.get ⟨C.length - 1, by omega⟩ := by
      congr 1; exact Fin.ext (by simp [hC'_len])
    rw [hget_last]
    exact hstep.symm
  let Vset : Finset ℕ := (Finset.range deg).filter (fun t ↦ adjV (nt t))
  have hV_idx : ∀ (y : U) (hvy : G.Adj v y), y ≠ x →
      ∃ t < deg, nt t = ⟨y, fun h ↦ G.loopless.irrefl v (h ▸ hvy)⟩ := by
    intro y hvy hyx
    let y' : U' := ⟨y, hvy.ne.symm⟩
    have hadj : M'.toSimpleGraph.Adj x' y' := by
      rw [hG']
      exact ⟨fun h ↦ hyx (congrArg Subtype.val h).symm, Or.inl (Or.inr (Or.inl ⟨rfl, hvy⟩))⟩
    obtain ⟨d, hds, hdt⟩ := M'.exists_dart_of_adj hadj
    obtain ⟨t, ht, rfl⟩ := (hall_x d).mp (hds.trans hx'_src.symm)
    exact ⟨t, ht, hdt⟩
  have hVset_card : 3 ≤ Vset.card := by
    let Nvx : Finset U := Finset.univ.filter (fun y : U ↦ G.Adj v y ∧ y ≠ x)
    have hNvx_ge : 3 ≤ Nvx.card := by
      have hsub : G.neighborSet v ⊆ (Nvx : Set U) ∪ {x} := fun y hy ↦ by
        by_cases hyx : y = x
        · exact Or.inr hyx
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hyx⟩)
      have hle : (4 : ℕ∞) ≤ (Nvx.card : ℕ∞) + 1 := calc
        (4 : ℕ∞) ≤ (G.neighborSet v).encard := hdeg4 v hv
        _ ≤ ((Nvx : Set U) ∪ {x}).encard := Set.encard_le_encard hsub
        _ ≤ (Nvx : Set U).encard + ({x} : Set U).encard := Set.encard_union_le _ _
        _ = (Nvx.card : ℕ∞) + 1 := by
            rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_singleton]
      have hnat : 4 ≤ Nvx.card + 1 := by exact_mod_cast hle
      omega
    have hinj : Nvx.card ≤ Vset.card := by
      let f : Nvx → Vset := fun y ↦
        let hy := Finset.mem_filter.mp y.2
        let t := Classical.choose (hV_idx y.1 hy.2.1 hy.2.2)
        have ht := Classical.choose_spec (hV_idx y.1 hy.2.1 hy.2.2)
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht.1, by
          dsimp only [adjV]; rw [ht.2]; exact hy.2.1⟩⟩
      have hf_inj : Function.Injective f := fun y₁ y₂ hEq ↦ by
        have ht_eq : (f y₁).1 = (f y₂).1 := congrArg Subtype.val hEq
        have h1 := (Classical.choose_spec (hV_idx y₁.1 (Finset.mem_filter.mp y₁.2).2.1
          (Finset.mem_filter.mp y₁.2).2.2)).2
        have h2 := (Classical.choose_spec (hV_idx y₂.1 (Finset.mem_filter.mp y₂.2).2.1
          (Finset.mem_filter.mp y₂.2).2.2)).2
        have hnt_eq : nt (f y₁).1 = nt (f y₂).1 := congrArg nt ht_eq
        rw [h1, h2] at hnt_eq
        exact Subtype.ext (congrArg (Subtype.val : U' → U) hnt_eq)
      have hc := Fintype.card_le_of_injective f hf_inj
      simpa using hc
    omega
  have hVset_ne : Vset.Nonempty := Finset.card_pos.mp (by omega)
  let a : ℕ := Vset.min' hVset_ne
  let b : ℕ := Vset.max' hVset_ne
  have ha_mem : a ∈ Vset := Finset.min'_mem Vset hVset_ne
  have hb_mem : b ∈ Vset := Finset.max'_mem Vset hVset_ne
  have ha_lt : a < deg := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
  have hb_lt : b < deg := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
  have hva : adjV (nt a) := (Finset.mem_filter.mp ha_mem).2
  have hvb : adjV (nt b) := (Finset.mem_filter.mp hb_mem).2
  have hlo : ∀ t < a, ¬ adjV (nt t) := fun t ht hvt ↦ by
    have hmem : t ∈ Vset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hvt⟩
    have := Finset.min'_le Vset t hmem
    omega
  have hhi : ∀ t, b < t → t < deg → ¬ adjV (nt t) := fun t hbt ht hvt ↦ by
    have hmem : t ∈ Vset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hvt⟩
    have := Finset.le_max' Vset t hmem
    omega
  have hab : a + 2 ≤ b := by
    have hsub : Vset ⊆ Finset.Icc a b := fun t ht ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le Vset t ht, Finset.le_max' Vset t ht⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    have hab_le : a ≤ b := Finset.min'_le Vset b hb_mem
    omega
  let Gx' := M'.toSimpleGraph.induce {u : U' | u ≠ x'}
  have hwalk_to_M' : ∀ {s t : {u : U' // u ≠ x'}} (P : Gx'.Walk s t),
      ∃ q : M'.toSimpleGraph.Walk s.1 t.1,
        q.support = P.support.map Subtype.val ∧ (P.IsPath → q.IsPath) := fun {s t} P ↦ by
    let q : M'.toSimpleGraph.Walk s.1 t.1 := P.map (Embedding.induce {u : U' | u ≠ x'}).toHom
    have hq_s : q.support = P.support.map Subtype.val := Walk.support_map _ P
    exact ⟨q, hq_s, fun hP ↦
      (Walk.isPath_def q).mpr (hq_s ▸ hP.support_nodup.map Subtype.val_injective)⟩
  have hwalk_to_G : ∀ {s t : {u : U' // u ≠ x'}} (P : Gx'.Walk s t),
      ∃ q : G.Walk s.1.1 t.1.1, q.support = P.support.map (fun z ↦ z.1.1) := fun P ↦ by
    refine walk_lift_edges (fun z : {u : U' // u ≠ x'} ↦ z.1.1) P fun u w huw ↦ ?_
    rcases hM'_adj_cases u.1 w.1 (P.adj_of_mem_edges huw) with hG | ⟨hux, _⟩ | ⟨hwx, _⟩
    · exact hG
    · exact absurd hux u.2
    · exact absurd hwx w.2
  have hmid : ∀ m, a < m → m < b → ¬ adjX (nt m) := by
    intro m ham hmb hxm
    have hne_am : nt a ≠ nt m := fun h ↦ absurd (hnt_inj ha_lt (by omega) h) (by omega)
    have hne_ab : nt a ≠ nt b := fun h ↦ absurd (hnt_inj ha_lt hb_lt h) (by omega)
    have hne_mb : nt m ≠ nt b := fun h ↦ absurd (hnt_inj (by omega) hb_lt h) (by omega)
    rcases menger_three_to_cycle M'.toSimpleGraph (C := C') x' (nt a) (nt m) (nt b)
        hne_am hne_ab hne_mb (hnt_ne_x' a) (hnt_ne_x' m) (hnt_ne_x' b) with
      ⟨ta, tm, tb, Pa, Pm, Pb, hta, htm, htb, hPa, hPm, hPb, hPa_int, hPm_int, hPb_int,
        hd_am, _, hd_mb⟩ |
      ⟨A', B', hsep', hC'A, hx'in, haB, hmB, hbB, hAB'3⟩
    · obtain ⟨ia, hia⟩ := List.mem_iff_get.mp hta
      obtain ⟨im, him⟩ := List.mem_iff_get.mp htm
      obtain ⟨ib, hib⟩ := List.mem_iff_get.mp htb
      have hia_pos : 0 < ia.1 := Nat.pos_of_ne_zero fun h0 ↦
        ta.2 (hia.symm.trans ((congrArg C'.get (Fin.ext h0)).trans hC'0))
      have him_pos : 0 < im.1 := Nat.pos_of_ne_zero fun h0 ↦
        tm.2 (him.symm.trans ((congrArg C'.get (Fin.ext h0)).trans hC'0))
      have hib_pos : 0 < ib.1 := Nat.pos_of_ne_zero fun h0 ↦
        tb.2 (hib.symm.trans ((congrArg C'.get (Fin.ext h0)).trans hC'0))
      obtain ⟨qa, hqa_s, hqa_p⟩ := hwalk_to_M' Pa
      obtain ⟨qm, hqm_s, hqm_p⟩ := hwalk_to_M' Pm
      obtain ⟨qb, hqb_s, _⟩ := hwalk_to_M' Pb
      have hlt_am : ia.1 < im.1 :=
        M'.jordan_order_of_two_paths hconn' hP' hS' hno' h3' hnd' hfc hdeg_pos hpow_deg hmin
          ham (by omega) hia_pos him_pos (qa.copy rfl hia.symm) (qm.copy rfl him.symm)
          (by rw [Walk.isPath_def, Walk.support_copy]; exact (hqa_p hPa).support_nodup)
          (fun u h1 h2 ↦ by
            rw [Walk.support_copy, hqa_s, List.mem_map] at h1
            rw [Walk.support_copy, hqm_s, List.mem_map] at h2
            obtain ⟨z1, hz1, rfl⟩ := h1; obtain ⟨z2, hz2, hEq⟩ := h2
            exact hd_am hz1 (Subtype.ext hEq ▸ hz2))
          (by rw [Walk.support_copy, hC'0, hqa_s, List.mem_map]
              rintro ⟨z, _, hz⟩; exact z.2 hz)
          (by rw [Walk.support_copy, hC'0, hqm_s, List.mem_map]
              rintro ⟨z, _, hz⟩; exact z.2 hz)
          (fun u hu hne ↦ by
            rw [Walk.support_copy, hqa_s, List.mem_map] at hu
            obtain ⟨z, hz, rfl⟩ := hu
            exact hPa_int z hz fun h ↦ hne ((congrArg Subtype.val h).trans hia.symm))
          (fun u hu hne ↦ by
            rw [Walk.support_copy, hqm_s, List.mem_map] at hu
            obtain ⟨z, hz, rfl⟩ := hu
            exact hPm_int z hz fun h ↦ hne ((congrArg Subtype.val h).trans him.symm))
      have hlt_mb : im.1 < ib.1 :=
        M'.jordan_order_of_two_paths hconn' hP' hS' hno' h3' hnd' hfc hdeg_pos hpow_deg hmin
          hmb hb_lt him_pos hib_pos (qm.copy rfl him.symm) (qb.copy rfl hib.symm)
          (by rw [Walk.isPath_def, Walk.support_copy]; exact (hqm_p hPm).support_nodup)
          (fun u h1 h2 ↦ by
            rw [Walk.support_copy, hqm_s, List.mem_map] at h1
            rw [Walk.support_copy, hqb_s, List.mem_map] at h2
            obtain ⟨z1, hz1, rfl⟩ := h1; obtain ⟨z2, hz2, hEq⟩ := h2
            exact hd_mb hz1 (Subtype.ext hEq ▸ hz2))
          (by rw [Walk.support_copy, hC'0, hqm_s, List.mem_map]
              rintro ⟨z, _, hz⟩; exact z.2 hz)
          (by rw [Walk.support_copy, hC'0, hqb_s, List.mem_map]
              rintro ⟨z, _, hz⟩; exact z.2 hz)
          (fun u hu hne ↦ by
            rw [Walk.support_copy, hqm_s, List.mem_map] at hu
            obtain ⟨z, hz, rfl⟩ := hu
            exact hPm_int z hz fun h ↦ hne ((congrArg Subtype.val h).trans him.symm))
          (fun u hu hne ↦ by
            rw [Walk.support_copy, hqb_s, List.mem_map] at hu
            obtain ⟨z, hz, rfl⟩ := hu
            exact hPb_int z hz fun h ↦ hne ((congrArg Subtype.val h).trans hib.symm))
      obtain ⟨Ga, hGa_s⟩ := hwalk_to_G Pa
      obtain ⟨Gm, hGm_s⟩ := hwalk_to_G Pm
      obtain ⟨Gb, hGb_s⟩ := hwalk_to_G Pb
      let w1 : G.Walk x tm.1.1 := .cons hxm Gm
      let w2 : G.Walk ta.1.1 tb.1.1 := Ga.reverse.append (.cons hva.symm (.cons hvb Gb))
      have hdisj_w : w1.support.Disjoint w2.support := by
        intro z hz1 hz2
        have hz1' : z = x ∨ z ∈ Gm.support := by simpa [w1] using hz1
        have hz2' : z ∈ Ga.support ∨ z = v ∨ z ∈ Gb.support := by
          simp only [w2, Walk.support_append, Walk.support_reverse, Walk.support_cons,
            List.tail_cons, List.mem_append, List.mem_reverse, List.mem_cons] at hz2
          rcases hz2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        rcases hz1' with rfl | hzm
        · rcases hz2' with hza | hxv_eq | hzb
          · rw [hGa_s, List.mem_map] at hza
            obtain ⟨u, _, hu⟩ := hza; exact u.2 (Subtype.ext hu)
          · exact hxv.ne hxv_eq
          · rw [hGb_s, List.mem_map] at hzb
            obtain ⟨u, _, hu⟩ := hzb; exact u.2 (Subtype.ext hu)
        · rw [hGm_s, List.mem_map] at hzm
          obtain ⟨u, huPm, rfl⟩ := hzm
          rcases hz2' with hza | huv | hzb
          · rw [hGa_s, List.mem_map] at hza
            obtain ⟨u', hu'Pa, hEq⟩ := hza
            have hu_eq : u' = u := Subtype.ext (Subtype.ext hEq)
            exact hd_am (hu_eq ▸ hu'Pa) huPm
          · exact u.1.2 huv
          · rw [hGb_s, List.mem_map] at hzb
            obtain ⟨u', hu'Pb, hEq⟩ := hzb
            have hu_eq : u' = u := Subtype.ext (Subtype.ext hEq)
            exact hd_mb huPm (hu_eq ▸ hu'Pb)
      exact noCross_contra_of_disjoint_walks hnc
        (j₁ := ⟨0, hpos⟩) (j₂ := ⟨ia.1, hC'_len ▸ ia.2⟩)
        (j₃ := ⟨im.1, hC'_len ▸ im.2⟩) (j₄ := ⟨ib.1, hC'_len ▸ ib.2⟩)
        (Fin.lt_def.mpr hia_pos) (Fin.lt_def.mpr hlt_am) (Fin.lt_def.mpr hlt_mb)
        hx0.symm (by rw [← hia, hC'_get ia]) (by rw [← him, hC'_get im])
        (by rw [← hib, hC'_get ib]) w1 w2 hdisj_w
    · rcases contractBoundary_pocket hC h4C hdeg4 hno4 hv hxv hG_to_M'
          hne_am hne_ab hne_mb (hnt_ne_x' a) (hnt_ne_x' m) (hnt_ne_x' b)
          hsep' hC'A hx'in haB hmB hbB hAB'3 with
        ⟨ha_diff, hN_a⟩ | ⟨hm_diff, hN_m⟩ | ⟨hb_diff, hN_b⟩
      · exact contractBoundary_no_end_pocket h4 hv hxv M' hP' hS' hconn' hno' hG_to_M'
          hfc hx'_src hmin ha_lt ham hmb hb_lt (Or.inl ⟨rfl, rfl⟩)
          (fun h ↦ ha_diff.2 (hC'A _ (List.mem_pmap.mpr ⟨_, h, rfl⟩))) hN_a
      · exact contractBoundary_mid_pocket hC h4C hnc h4 hno4 hx0 hv hxv M' hP' hS' hconn' hno'
          hG_to_M' hM'_adj_cases h3' hnd' hfc hx'_src hdeg_pos hpow_deg hmin hV_idx hlo hhi
          ha_lt ham hmb hb_lt
          (fun h ↦ hm_diff.2 (hC'A _ (List.mem_pmap.mpr ⟨_, h, rfl⟩))) hN_m
      · exact contractBoundary_no_end_pocket h4 hv hxv M' hP' hS' hconn' hno' hG_to_M'
          hfc hx'_src hmin ha_lt ham hmb hb_lt (Or.inr ⟨rfl, rfl⟩)
          (fun h ↦ hb_diff.2 (hC'A _ (List.mem_pmap.mpr ⟨_, h, rfl⟩)))
          (by rw [hN_b, Set.pair_comm (nt a).1 (nt m).1])
  obtain ⟨D_opt, _, _, M_opt, hP_opt, hS_opt, _, hF_opt, hadj_opt⟩ :=
    M'.exists_uncontract_boundary_edge hP' hS' hconn' h3' hnd' hfc
      hdeg_pos hpow_deg hmin hall_x adjX adjV hcov hx0_adj hxlast_adj hab hb_lt hva hvb hlo hhi
      hmid
  let e : Option U' ≃ U :=
    { toFun := fun o ↦ match o with | none => v | some u => u.1
      invFun := fun u ↦ if h : u = v then none else some ⟨u, h⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some u => simp [u.2]
      right_inv := fun u ↦ by
        by_cases h : u = v <;> simp [h] }
  have hadj_e : ∀ u w : Option U', M_opt.toSimpleGraph.Adj u w ↔ G.Adj (e u) (e w) := by
    intro u w
    rw [hadj_opt, hx'_src]
    cases u with
    | none =>
      cases w with
      | none => simp [e]
      | some w' =>
        simp only [e, adjV]
        constructor
        · rintro (rfl | ⟨_, hvw⟩)
          · exact hxv.symm
          · exact hvw
        · intro hvw
          by_cases hwx : w' = x'
          · exact Or.inl hwx
          · refine Or.inr ⟨?_, hvw⟩
            rw [hG']; exact ⟨fun h ↦ hwx h.symm, Or.inl (Or.inr (Or.inl ⟨rfl, hvw⟩))⟩
    | some u' =>
      cases w with
      | none =>
        simp only [e, adjV]
        constructor
        · rintro (rfl | ⟨_, hvu⟩)
          · exact hxv
          · exact hvu.symm
        · intro huv
          by_cases hux : u' = x'
          · exact Or.inl hux
          · refine Or.inr ⟨?_, huv.symm⟩
            rw [hG']; exact ⟨fun h ↦ hux h.symm, Or.inl (Or.inr (Or.inl ⟨rfl, huv.symm⟩))⟩
      | some w' =>
        simp only [e, adjX]
        constructor
        · rintro ⟨hm, h1, h2⟩
          rcases hM'_adj_cases u' w' hm with hG | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hG
          · exact h1 rfl
          · exact (h2 rfl).symm
        · intro hG
          refine ⟨hG_to_M' u' w' hG, fun hu ↦ ?_, fun hw ↦ ?_⟩
          · rw [hu] at hG; exact hG
          · rw [hw] at hG; exact hG.symm
  have hC_map : (C'.map some).map e = C := by
    rw [List.map_map]
    refine List.ext_get (by simp [C']) fun i h1 h2 ↦ ?_
    simp [e, C']
  exact exists_map_reindex M_opt hP_opt hS_opt e hadj_e hF_opt hC_map

end SimpleGraph
