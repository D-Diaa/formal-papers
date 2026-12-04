module

public import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.OneEndedStructure

/-!
# 4-Spoke Ring Barrier and Iterative Clique Reduction

This module proves the finite graph reduction theorem needed to extract two vertex-disjoint
crossing paths `(v₁ -- v₃, v₂ -- v₄)` inside the interior `H` of a tile bounded by a cycle `C_out`:

Suppose `H` is a finite graph with four distinct terminals `T = {v₁, v₂, v₃, v₄} ⊆ C_out`, a
non-Wagner-planar core `B₀` disjoint from `C_out`, a quasi-$4$-connectedness condition for
`(≤ 3)`-separations keeping `C_out` on one side (`hint_q4`), and a **4-Spoke Ring Barrier**
(`hbarrier`: for every separator `S` of size `≤ 3`, a connected set `R ⊆ V \ S` hitting `T`
separates `B₀` from `C_out`).

Then EITHER:
1. `H` contains two vertex-disjoint simple paths `p₁ : v₁ → v₃` and `p₂ : v₂ → v₄`, OR
2. Iteratively replacing connected `(≤ 3)`-pieces disjoint from `T ∪ B₀` by cliques on their
   boundaries yields a finite graph `H'` on a subset `U ⊆ V` containing `T` and `B₀` such that
   `¬ H'.IsWagnerPlanar`, `H'` has no disjoint `(v₁ -- v₃, v₂ -- v₄)` paths, and every
   `(≤ 3)`-separation `(A, B)` of `H'` with `T ⊆ A` satisfies `(B \ A).Subsingleton`.

Combining case (2) with Thomassen's finite 4-terminal planarity theorem immediately eliminates
case (2) and yields the crossing paths `(p₁, p₂)` in `H`.

## Main declarations

* `SimpleGraph.exists_twoDisjointPaths_or_reduced_nonPlanar`
-/

@[expose] public section

namespace SimpleGraph

universe u

section RingBarrier

/-- A walk in a graph whose vertices stay inside `U` cannot cross a separation `(A, B)` if it
avoids `A ∩ B`. -/
private lemma walk_mem_sdiff_of_disjoint_inter {V : Type u} {G : SimpleGraph V}
    {A B : Set V} (hsep : G.IsSeparation A B) {a b : V} (p : G.Walk a b)
    (ha : a ∈ A \ B) (havoid : ∀ z ∈ p.support, z ∉ A ∩ B) : b ∈ A \ B := by
  induction p with
  | nil => exact ha
  | @cons a x b hax tail ih =>
    apply ih
    · have hx_not : x ∉ A ∩ B := havoid x (by simp)
      have hx_un : x ∈ A ∪ B := hsep.1 ▸ Set.mem_univ x
      rcases hx_un with hxA | hxB
      · exact ⟨hxA, fun hxB ↦ hx_not ⟨hxA, hxB⟩⟩
      · by_cases hxA : x ∈ A
        · exact (hx_not ⟨hxA, hxB⟩).elim
        · exact (hsep.2 ha ⟨hxB, hxA⟩ hax).elim
    · intro z hz; exact havoid z (by simp [hz])

/-- Deleting a nonempty connected set `K` with boundary `N` (`|N| ≤ 3`) and adding a clique on `N`
preserves the absence of two vertex-disjoint paths `(w₁ -- w₃, w₂ -- w₄)`. -/
private lemma lift_twoDisjointPaths_of_cliqueReduction {U : Type u}
    (H : SimpleGraph U) (K N : Set U)
    (hK_conn : (H.induce K).Connected) (_hK_disj : Disjoint K N)
    (hN_card : N.encard ≤ 3) (hN_adj : ∀ x ∈ N, ∃ y ∈ K, H.Adj x y)
    (w₁ w₂ w₃ w₄ : {x : U // x ∉ K})
    (H_new : SimpleGraph {x : U // x ∉ K})
    (hH_new : ∀ x y : {x : U // x ∉ K},
      H_new.Adj x y ↔ H.Adj x.1 y.1 ∨ (x ≠ y ∧ x.1 ∈ N ∧ y.1 ∈ N))
    (p₁ : H_new.Walk w₁ w₃) (p₂ : H_new.Walk w₂ w₄)
    (_hp₁ : p₁.IsPath) (_hp₂ : p₂.IsPath) (hdisj : p₁.support.Disjoint p₂.support) :
    ∃ (q₁ : H.Walk w₁.1 w₃.1) (q₂ : H.Walk w₂.1 w₄.1),
      q₁.IsPath ∧ q₂.IsPath ∧ q₁.support.Disjoint q₂.support := by
  classical
  have hmem_append : ∀ {u v w : U} {p : H.Walk u v} {q : H.Walk v w} {z : U},
      z ∈ (p.append q).support → z ∈ p.support ∨ z ∈ q.support := by
    intro u v w p q z hz
    induction p with
    | nil => exact .inr hz
    | @cons a c b hac tail ih =>
      simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact .inl (by simp)
      · exact (ih hz').imp (fun h ↦ by simp [h]) id
  -- Step 1: Any walk whose support meets `N` in at most 1 vertex lifts edge-by-edge to `H`.
  have hlift_direct : ∀ {a b : {x : U // x ∉ K}} (p : H_new.Walk a b),
      ({x : U | x ∈ N ∧ ∃ h : x ∉ K, (⟨x, h⟩ : {x : U // x ∉ K}) ∈ p.support}).Subsingleton →
      ∃ q : H.Walk a.1 b.1, q.support = p.support.map Subtype.val := by
    intro a b p hsub
    induction p with
    | nil => exact ⟨.nil, rfl⟩
    | @cons a x b hax tail ih =>
      have hadj : H.Adj a.1 x.1 := by
        rcases (hH_new a x).mp hax with hH | ⟨hne, haN, hxN⟩
        · exact hH
        · have heq : a.1 = x.1 := hsub ⟨haN, a.2, by simp⟩ ⟨hxN, x.2, by simp⟩
          exact (hne (Subtype.ext heq)).elim
      have hsub_tail : ({z : U | z ∈ N ∧ ∃ h : z ∉ K,
          (⟨z, h⟩ : {x : U // x ∉ K}) ∈ tail.support}).Subsingleton :=
        hsub.anti fun z ⟨hzN, hzK, hz⟩ ↦ ⟨hzN, hzK, by simp [hz]⟩
      obtain ⟨q', hq'⟩ := ih hsub_tail
      exact ⟨.cons hadj q', by simp [hq']⟩
  -- Step 2: Prefix of any walk in `H_new` up to its first hit on `N` lifts edge-by-edge to `H`.
  have hprefix_N : ∀ {a b : {x : U // x ∉ K}} (p : H_new.Walk a b),
      (∃ u ∈ p.support, u.1 ∈ N) →
      ∃ u : {x : U // x ∉ K}, u.1 ∈ N ∧ u ∈ p.support ∧
        ∃ q : H.Walk a.1 u.1,
          ∀ z ∈ q.support, ∃ h : z ∉ K, (⟨z, h⟩ : {x : U // x ∉ K}) ∈ p.support := by
    intro a b p hex
    induction p with
    | nil =>
      obtain ⟨u, hu, huN⟩ := hex
      simp only [Walk.support_nil, List.mem_singleton] at hu
      subst hu
      exact ⟨u, huN, by simp, .nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ⟨u.2, by simp⟩⟩
    | @cons a x b hax tail ih =>
      by_cases haN : a.1 ∈ N
      · exact ⟨a, haN, by simp, .nil, fun z hz ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ⟨a.2, by simp⟩⟩
      · have hadj : H.Adj a.1 x.1 := by
          rcases (hH_new a x).mp hax with hH | ⟨_, haN', _⟩
          · exact hH
          · exact (haN haN').elim
        have hex_tail : ∃ u ∈ tail.support, u.1 ∈ N := by
          obtain ⟨u, hu, huN⟩ := hex
          simp only [Walk.support_cons, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact (haN huN).elim
          · exact ⟨u, hu', huN⟩
        obtain ⟨u, huN, hu_mem, q', hq'⟩ := ih hex_tail
        refine ⟨u, huN, by simp [hu_mem], .cons hadj q', fun z hz ↦ ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨a.2, by simp⟩
        · obtain ⟨h, hz_mem⟩ := hq' z hz'
          exact ⟨h, by simp [hz_mem]⟩
  -- Step 3: Any walk in `H_new` lifts to a simple path in `H` staying inside `p.support ∪ K`.
  have hlift_via_K : ∀ {a b : {x : U // x ∉ K}} (p : H_new.Walk a b),
      ∃ q : H.Walk a.1 b.1, q.IsPath ∧
        ∀ z ∈ q.support, z ∈ K ∨ ∃ h : z ∉ K, (⟨z, h⟩ : {x : U // x ∉ K}) ∈ p.support := by
    intro a b p
    by_cases hex : ∃ u ∈ p.support, u.1 ∈ N
    · obtain ⟨u, huN, -, q₁, hq₁⟩ := hprefix_N p hex
      have hex_rev : ∃ v ∈ p.reverse.support, v.1 ∈ N := by
        obtain ⟨x, hx, hxN⟩ := hex
        exact ⟨x, by rwa [Walk.support_reverse, List.mem_reverse], hxN⟩
      obtain ⟨v, hvN, -, q₂_rev, hq₂_rev⟩ := hprefix_N p.reverse hex_rev
      obtain ⟨ku, hkuK, huku⟩ := hN_adj u.1 huN
      obtain ⟨kv, hkvK, hvkv⟩ := hN_adj v.1 hvN
      obtain ⟨pK⟩ := hK_conn.preconnected ⟨ku, hkuK⟩ ⟨kv, hkvK⟩
      let qK : H.Walk ku kv := pK.map ⟨Subtype.val, fun h ↦ h⟩
      have hqK_sub : ∀ z ∈ qK.support, z ∈ K := by
        intro z hz
        simp only [qK, Walk.support_map, List.mem_map] at hz
        obtain ⟨w, -, rfl⟩ := hz
        exact w.2
      let q_mid : H.Walk u.1 v.1 := Walk.cons huku (qK.append (Walk.cons hvkv.symm .nil))
      let q_full : H.Walk a.1 b.1 := q₁.append (q_mid.append q₂_rev.reverse)
      refine ⟨q_full.bypass, q_full.bypass_isPath, fun z hz ↦ ?_⟩
      have hz_full := Walk.support_bypass_subset_support q_full hz
      rcases hmem_append hz_full with hz₁ | hz_rest
      · exact .inr (hq₁ z hz₁)
      · rcases hmem_append hz_rest with hz_mid | hz₂
        · simp only [q_mid, Walk.support_cons, List.mem_cons] at hz_mid
          rcases hz_mid with rfl | hz_mid'
          · exact .inr (hq₁ u.1 q₁.end_mem_support)
          · rcases hmem_append hz_mid' with hzK | hzv
            · exact .inl (hqK_sub z hzK)
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hzv
              rcases hzv with rfl | rfl
              · exact .inl hkvK
              · have h_end := hq₂_rev v.1 q₂_rev.end_mem_support
                obtain ⟨h, hv_rev⟩ := h_end
                rw [Walk.support_reverse, List.mem_reverse] at hv_rev
                exact .inr ⟨h, hv_rev⟩
        · rw [Walk.support_reverse, List.mem_reverse] at hz₂
          obtain ⟨h, hz_rev⟩ := hq₂_rev z hz₂
          rw [Walk.support_reverse, List.mem_reverse] at hz_rev
          exact .inr ⟨h, hz_rev⟩
    · have hsub : ({x : U | x ∈ N ∧ ∃ h : x ∉ K,
          (⟨x, h⟩ : {x : U // x ∉ K}) ∈ p.support}).Subsingleton := by
        intro x ⟨hxN, hxK, hx⟩
        exact (hex ⟨⟨x, hxK⟩, hx, hxN⟩).elim
      obtain ⟨q, hq⟩ := hlift_direct p hsub
      refine ⟨q.bypass, q.bypass_isPath, fun z hz ↦ ?_⟩
      have hz' := Walk.support_bypass_subset_support q hz
      rw [hq, List.mem_map] at hz'
      obtain ⟨w, hw, rfl⟩ := hz'
      exact .inr ⟨w.2, hw⟩
  -- Step 4: Since `|N| ≤ 3` and `p₁, p₂` are disjoint, at least one of `p₁, p₂` hits `N` at most
  -- once.
  let M₁ : Set U := {x : U | x ∈ N ∧ ∃ h : x ∉ K, (⟨x, h⟩ : {x : U // x ∉ K}) ∈ p₁.support}
  let M₂ : Set U := {x : U | x ∈ N ∧ ∃ h : x ∉ K, (⟨x, h⟩ : {x : U // x ∉ K}) ∈ p₂.support}
  have hM_disj : Disjoint M₁ M₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1, hx1⟩ ⟨_, h2, hx2⟩
    exact hdisj hx1 hx2
  have hor : M₁.Subsingleton ∨ M₂.Subsingleton := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨a, ha, b, hb, hab⟩, ⟨c, hc, d, hd, hcd⟩⟩ := hnot
    have hac : a ≠ c := fun h ↦ Set.disjoint_left.mp hM_disj ha (h ▸ hc)
    have had : a ≠ d := fun h ↦ Set.disjoint_left.mp hM_disj ha (h ▸ hd)
    have hbc : b ≠ c := fun h ↦ Set.disjoint_left.mp hM_disj hb (h ▸ hc)
    have hbd : b ≠ d := fun h ↦ Set.disjoint_left.mp hM_disj hb (h ▸ hd)
    let F : Finset U := {a, b, c, d}
    have hF_card : F.card = 4 := by
      simp [F, hab, hac, had, hbc, hbd, hcd]
    have hF_sub : (F : Set U) ⊆ N := by
      intro x hx
      simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha.1
      · exact hb.1
      · exact hc.1
      · exact hd.1
    have h4 : (4 : ℕ∞) ≤ N.encard := by
      calc (4 : ℕ∞) = (F.card : ℕ∞) := by rw [hF_card]; norm_num
        _ = (F : Set U).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
        _ ≤ N.encard := Set.encard_le_encard hF_sub
    exact absurd (h4.trans hN_card) (by decide)
  rcases hor with hM₁ | hM₂
  · obtain ⟨q₁, hq₁⟩ := hlift_direct p₁ hM₁
    obtain ⟨q₂, hq₂_path, hq₂_sub⟩ := hlift_via_K p₂
    refine ⟨q₁.bypass, q₂, q₁.bypass_isPath, hq₂_path, ?_⟩
    intro z hz₁ hz₂
    have hz₁' := Walk.support_bypass_subset_support q₁ hz₁
    rw [hq₁, List.mem_map] at hz₁'
    obtain ⟨w, hw₁, rfl⟩ := hz₁'
    rcases hq₂_sub w.1 hz₂ with hwK | ⟨h2, hw₂⟩
    · exact w.2 hwK
    · exact hdisj hw₁ hw₂
  · obtain ⟨q₂, hq₂⟩ := hlift_direct p₂ hM₂
    obtain ⟨q₁, hq₁_path, hq₁_sub⟩ := hlift_via_K p₁
    refine ⟨q₁, q₂.bypass, hq₁_path, q₂.bypass_isPath, ?_⟩
    intro z hz₁ hz₂
    have hz₂' := Walk.support_bypass_subset_support q₂ hz₂
    rw [hq₂, List.mem_map] at hz₂'
    obtain ⟨w, hw₂, rfl⟩ := hz₂'
    rcases hq₁_sub w.1 hz₁ with hwK | ⟨h1, hw₁⟩
    · exact w.2 hwK
    · exact hdisj hw₁ hw₂

/-- **4-Spoke Ring Barrier Reduction**: given a finite graph `H` with four distinct terminals
`T = {v₁, v₂, v₃, v₄} ⊆ C_out`, a non-Wagner-planar core `B₀` disjoint from `C_out`, interior
quasi-$4$-connectedness `hint_q4`, and the 4-spoke ring barrier `hbarrier`, either `H` contains
two vertex-disjoint simple paths `(v₁ -- v₃, v₂ -- v₄)` or `H` reduces to a finite non-Wagner-planar
graph `H'` on a subset `U ⊆ V` containing `T` that has no disjoint `(v₁ -- v₃, v₂ -- v₄)` paths
and satisfies the finite `(≤ 3)`-separation condition `hno3` for `T`. -/
theorem exists_twoDisjointPaths_or_reduced_nonPlanar
    {V : Type u} [Finite V]
    (H : SimpleGraph V) (v₁ v₂ v₃ v₄ : V)
    (B₀ C_out : Set V)
    (hB₀_np : ¬ (H.induce B₀).IsWagnerPlanar)
    (_hT_sub : ({v₁, v₂, v₃, v₄} : Set V) ⊆ C_out)
    (_hdisj_B₀ : Disjoint B₀ C_out)
    (hint_q4 : ∀ A B : Set V, H.IsSeparation A B →
      C_out ⊆ A → (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton)
    (hbarrier : ∀ S : Set V, S.encard ≤ 3 →
      ∃ R : Set V, Disjoint R S ∧ (H.induce R).Connected ∧
        (R ∩ ({v₁, v₂, v₃, v₄} : Set V)).Nonempty ∧
        ∀ ⦃a b : V⦄ (p : H.Walk a b), a ∈ B₀ → b ∈ C_out →
          ∃ z ∈ p.support, z ∈ R) :
    (∃ (p₁ : H.Walk v₁ v₃) (p₂ : H.Walk v₂ v₄),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support) ∨
    ∃ (U : Finset V) (H' : SimpleGraph U) (w₁ w₂ w₃ w₄ : U),
      w₁.1 = v₁ ∧ w₂.1 = v₂ ∧ w₃.1 = v₃ ∧ w₄.1 = v₄ ∧
      ¬ H'.IsWagnerPlanar ∧
      (¬ ∃ (p₁ : H'.Walk w₁ w₃) (p₂ : H'.Walk w₂ w₄),
        p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support) ∧
      (∀ A B : Set U, H'.IsSeparation A B →
        w₁ ∈ A → w₂ ∈ A → w₃ ∈ A → w₄ ∈ A →
        (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hcross : ∃ (p₁ : H.Walk v₁ v₃) (p₂ : H.Walk v₂ v₄),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support
  · exact .inl hcross
  right
  -- Strong induction on `U.card` maintaining the 3 invariants!
  suffices hred : ∀ n : ℕ, ∀ (U : Finset V) (H' : SimpleGraph U)
      (w₁ w₂ w₃ w₄ : U), U.card = n →
      w₁.1 = v₁ → w₂.1 = v₂ → w₃.1 = v₃ → w₄.1 = v₄ →
      (B₀ ⊆ (U : Set V)) →
      (∀ x y : U, x.1 ∈ B₀ → y.1 ∈ B₀ → H.Adj x.1 y.1 → H'.Adj x y) →
      (¬ ∃ (p₁ : H'.Walk w₁ w₃) (p₂ : H'.Walk w₂ w₄),
        p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support) →
      (∀ A' B' : Set U, H'.IsSeparation A' B' →
        w₁ ∈ A' → w₂ ∈ A' → w₃ ∈ A' → w₄ ∈ A' →
        (A' ∩ B').encard ≤ 3 →
        ∃ A B : Set V, H.IsSeparation A B ∧
          A ∩ B = Subtype.val '' (A' ∩ B') ∧
          Subtype.val '' A' ⊆ A ∧ Subtype.val '' B' ⊆ B ∧
          ∀ x y : {u : U // u ∈ B' \ A'},
            (H'.induce (B' \ A')).Reachable x y →
            ∀ (hx : x.1.1 ∈ B \ A) (hy : y.1.1 ∈ B \ A),
              (H.induce (B \ A)).Reachable ⟨x.1.1, hx⟩ ⟨y.1.1, hy⟩) →
      ∃ (U₀ : Finset V) (H₀ : SimpleGraph U₀) (u₁ u₂ u₃ u₄ : U₀),
        u₁.1 = v₁ ∧ u₂.1 = v₂ ∧ u₃.1 = v₃ ∧ u₄.1 = v₄ ∧
        ¬ H₀.IsWagnerPlanar ∧
        (¬ ∃ (p₁ : H₀.Walk u₁ u₃) (p₂ : H₀.Walk u₂ u₄),
          p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support) ∧
        (∀ A B : Set U₀, H₀.IsSeparation A B →
          u₁ ∈ A → u₂ ∈ A → u₃ ∈ A → u₄ ∈ A →
          (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton) by
    let Uinit : Finset V := Finset.univ
    let Hinit : SimpleGraph Uinit := H.induce (Uinit : Set V)
    refine hred Uinit.card Uinit Hinit
      ⟨v₁, Finset.mem_univ _⟩ ⟨v₂, Finset.mem_univ _⟩
      ⟨v₃, Finset.mem_univ _⟩ ⟨v₄, Finset.mem_univ _⟩
      rfl rfl rfl rfl rfl (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ h) ?_ ?_
    · rintro ⟨p₁, p₂, hp₁, hp₂, hdisj⟩
      let q₁ : H.Walk v₁ v₃ := p₁.map ⟨Subtype.val, fun h ↦ h⟩
      let q₂ : H.Walk v₂ v₄ := p₂.map ⟨Subtype.val, fun h ↦ h⟩
      refine hcross ⟨q₁, q₂, ?_, ?_, ?_⟩
      · refine Walk.IsPath.mk' ?_
        rw [Walk.support_map]
        exact hp₁.support_nodup.map Subtype.val_injective
      · refine Walk.IsPath.mk' ?_
        rw [Walk.support_map]
        exact hp₂.support_nodup.map Subtype.val_injective
      · intro z hz₁ hz₂
        rw [Walk.support_map, List.mem_map] at hz₁ hz₂
        obtain ⟨x, hx, rfl⟩ := hz₁
        obtain ⟨y, hy, hxy⟩ := hz₂
        exact hdisj hx (Subtype.ext hxy.symm ▸ hy)
    · intro A' B' hsep' _ _ _ _ _
      refine ⟨Subtype.val '' A', Subtype.val '' B', ?_, ?_, Set.Subset.rfl, Set.Subset.rfl, ?_⟩
      · refine ⟨?_, ?_⟩
        · ext z
          simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
          have hmem : (⟨z, Finset.mem_univ z⟩ : Uinit) ∈ A' ∪ B' := hsep'.1 ▸ Set.mem_univ _
          rcases hmem with hA | hB
          · exact .inl ⟨_, hA, rfl⟩
          · exact .inr ⟨_, hB, rfl⟩
        · rintro x ⟨⟨x', hx'A, rfl⟩, hx'notB⟩ y ⟨⟨y', hy'B, rfl⟩, hy'notA⟩ hadj
          exact hsep'.2 ⟨hx'A, fun h ↦ hx'notB ⟨x', h, rfl⟩⟩
            ⟨hy'B, fun h ↦ hy'notA ⟨y', h, rfl⟩⟩ hadj
      · exact (Set.image_inter Subtype.val_injective).symm
      · have hlift_walk : ∀ {x y : {u : Uinit // u ∈ B' \ A'}}
            (p : (Hinit.induce (B' \ A')).Walk x y)
            (hx : x.1.1 ∈ Subtype.val '' B' \ Subtype.val '' A')
            (hy : y.1.1 ∈ Subtype.val '' B' \ Subtype.val '' A'),
            (H.induce (Subtype.val '' B' \ Subtype.val '' A')).Walk
              ⟨x.1.1, hx⟩ ⟨y.1.1, hy⟩ := by
          intro x y p
          induction p with
          | nil => intro _ _; exact .nil
          | @cons a c b hac tail ih =>
            intro hx hy
            have hc : c.1.1 ∈ Subtype.val '' B' \ Subtype.val '' A' := by
              refine ⟨⟨c.1, c.2.1, rfl⟩, ?_⟩
              rintro ⟨w, hwA, hw_eq⟩
              exact c.2.2 (Subtype.ext hw_eq ▸ hwA)
            have hac' : (H.induce (Subtype.val '' B' \ Subtype.val '' A')).Adj
                ⟨a.1.1, hx⟩ ⟨c.1.1, hc⟩ := hac
            exact .cons hac' (ih hc hy)
        intro x y ⟨p⟩ hx hy
        exact ⟨hlift_walk p hx hy⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U H' w₁ w₂ w₃ w₄ hcard hw₁ hw₂ hw₃ hw₄ hB₀_sub hB₀_adj hnocross hlift
    by_cases hno3 : ∀ A' B' : Set U, H'.IsSeparation A' B' →
        w₁ ∈ A' → w₂ ∈ A' → w₃ ∈ A' → w₄ ∈ A' →
        (A' ∩ B').encard ≤ 3 → (B' \ A').Subsingleton
    · -- Base case: `H'` already satisfies `hno3` and contains `H.induce B₀` as a minor!
      have hnp' : ¬ H'.IsWagnerPlanar := by
        have hmin : IsMinor (H.induce B₀) H' := by
          refine ⟨fun b ↦ {⟨b.1, hB₀_sub b.2⟩}, fun b ↦ ⟨_, rfl⟩, fun b ↦ ?_,
            fun b₁ b₂ hne ↦ ?_, fun b₁ b₂ hadj ↦ ?_⟩
          · refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨⟨b.1, hB₀_sub b.2⟩, rfl⟩⟩⟩
            rw [Set.mem_singleton_iff] at hx hy
            subst hx; subst hy; rfl
          · change Disjoint ({⟨b₁.1, hB₀_sub b₁.2⟩} : Set U) {⟨b₂.1, hB₀_sub b₂.2⟩}
            rw [Set.disjoint_singleton]
            intro h; exact hne (Subtype.ext (congrArg (fun x : U ↦ x.1) h))
          · exact ⟨⟨b₁.1, hB₀_sub b₁.2⟩, rfl, ⟨b₂.1, hB₀_sub b₂.2⟩, rfl,
              hB₀_adj _ _ b₁.2 b₂.2 hadj⟩
        intro hwp'
        exact hB₀_np ⟨fun hk5 ↦ hwp'.1 (hk5.trans hmin), fun hk33 ↦ hwp'.2 (hk33.trans hmin)⟩
      exact ⟨U, H', w₁, w₂, w₃, w₄, hw₁, hw₂, hw₃, hw₄, hnp', hnocross, hno3⟩
    · -- Reduction step: find a `(≤ 3)`-separation `(A', B')` with nontrivial `B' \ A'`.
      push Not at hno3
      obtain ⟨A', B', hsep', hw₁A, hw₂A, hw₃A, hw₄A, hcard3', hnot_sub⟩ := hno3
      obtain ⟨A, B, hsep, hAB_eq, hA_sub, hB_sub, hreach_lift⟩ :=
        hlift A' B' hsep' hw₁A hw₂A hw₃A hw₄A hcard3'
      have hS_card : (A ∩ B).encard ≤ 3 := by
        rw [hAB_eq]
        exact (Set.encard_image_le _ _).trans hcard3'
      -- Note that every `u ∈ B' \ A'` has `u.1 ∈ B \ A`.
      have hBA_map : ∀ {u : U}, u ∈ B' \ A' → u.1 ∈ B \ A := fun {u} hu ↦ by
        refine ⟨hB_sub ⟨u, hu.1, rfl⟩, fun huA ↦ ?_⟩
        have huS : u.1 ∈ A ∩ B := ⟨huA, hB_sub ⟨u, hu.1, rfl⟩⟩
        rw [hAB_eq] at huS
        obtain ⟨z, hz, hz_eq⟩ := huS
        exact hu.2 (Subtype.ext hz_eq ▸ hz.1)
      -- Claim: Some connected component `K` of `H'[B' \ A']` is disjoint from `B₀`!
      have hex_comp : ∃ x₀ : {u : U // u ∈ B' \ A'},
          let K : Set U := {u : U | ∃ hu : u ∈ B' \ A',
            (H'.induce (B' \ A')).Reachable x₀ ⟨u, hu⟩}
          Disjoint (Subtype.val '' K) B₀ := by
        by_contra hall
        push Not at hall
        -- Then EVERY vertex in `B' \ A'` reaches some `b₀ ∈ B₀` inside `H'[B' \ A']`, hence
        -- inside `H[B \ A]`! Let `W` be the union of components of `H[B \ A]` meeting `B' \ A'`.
        let W : Set V := {z : V | ∃ hz : z ∈ B \ A, ∃ u : {u : U // u ∈ B' \ A'},
          (H.induce (B \ A)).Reachable ⟨u.1.1, hBA_map u.2⟩ ⟨z, hz⟩}
        have hW_sub : W ⊆ B \ A := fun _ ⟨hz, _⟩ ↦ hz
        have hW_disj_Cout : Disjoint W C_out := by
          rw [Set.disjoint_left]
          intro z ⟨hzBA, u, hreach_uz⟩ hzC
          -- `u`'s component in `H'[B' \ A']` meets `B₀` at some `b`.
          obtain ⟨v, ⟨b, ⟨hbBA, hreach_ub⟩, rfl⟩, hbB₀⟩ := Set.not_disjoint_iff.mp (hall u)
          have hreach_bu : (H.induce (B \ A)).Reachable ⟨b.1, hBA_map hbBA⟩ ⟨u.1.1, hBA_map u.2⟩ :=
            hreach_lift ⟨b, hbBA⟩ u hreach_ub.symm (hBA_map hbBA) (hBA_map u.2)
          obtain ⟨pBA⟩ := hreach_bu.trans hreach_uz
          let pH : H.Walk b.1 z := pBA.map ⟨Subtype.val, fun h ↦ h⟩
          obtain ⟨R, hR_disj, hR_conn, ⟨t, htR, htT⟩, hR_hit⟩ := hbarrier (A ∩ B) hS_card
          obtain ⟨r, hr_supp, hrR⟩ := hR_hit pH hbB₀ hzC
          have hr_BA : r ∈ B \ A := by
            simp only [pH, Walk.support_map, List.mem_map] at hr_supp
            obtain ⟨w, -, rfl⟩ := hr_supp
            exact w.2
          have htA : t ∈ A \ B := by
            have ht_in_A : t ∈ A := by
              rcases htT with rfl | rfl | rfl | rfl
              · exact hA_sub ⟨w₁, hw₁A, hw₁⟩
              · exact hA_sub ⟨w₂, hw₂A, hw₂⟩
              · exact hA_sub ⟨w₃, hw₃A, hw₃⟩
              · exact hA_sub ⟨w₄, hw₄A, hw₄⟩
            exact ⟨ht_in_A, fun htB ↦ Set.disjoint_left.mp hR_disj htR ⟨ht_in_A, htB⟩⟩
          obtain ⟨pR⟩ := hR_conn.preconnected ⟨t, htR⟩ ⟨r, hrR⟩
          let pRH : H.Walk t r := pR.map ⟨Subtype.val, fun h ↦ h⟩
          have hrA : r ∈ A \ B := walk_mem_sdiff_of_disjoint_inter hsep pRH htA fun x hx ↦ by
            simp only [pRH, Walk.support_map, List.mem_map] at hx
            obtain ⟨y, -, rfl⟩ := hx
            exact Set.disjoint_left.mp hR_disj y.2
          exact hr_BA.2 hrA.1
        -- Form the separation `(Wᶜ, W ∪ (A ∩ B))` of `H` keeping `C_out ⊆ Wᶜ`!
        have hsepW : H.IsSeparation Wᶜ (W ∪ (A ∩ B)) := by
          refine ⟨by ext z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
                     tauto, ?_⟩
          rintro x ⟨hxW, hx_not⟩ y ⟨_, hy_not⟩ hxy
          have hyW : y ∈ W := not_not.mp hy_not
          obtain ⟨hyBA, u, hreach_uy⟩ := hyW
          have hx_notS : x ∉ A ∩ B := fun hxS ↦ hx_not (.inr hxS)
          have hxBA : x ∈ B \ A := by
            have hx_un : x ∈ A ∪ B := hsep.1 ▸ Set.mem_univ x
            rcases hx_un with hxA | hxB
            · have hxAB : x ∈ A \ B := ⟨hxA, fun hxB ↦ hx_notS ⟨hxA, hxB⟩⟩
              exact (hsep.2 hxAB hyBA hxy).elim
            · exact ⟨hxB, fun hxA ↦ hx_notS ⟨hxA, hxB⟩⟩
          exact hxW ⟨hxBA, u, hreach_uy.trans (Adj.reachable (G := H.induce (B \ A)) hxy.symm)⟩
        have hW_inter : Wᶜ ∩ (W ∪ (A ∩ B)) = A ∩ B := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
          constructor
          · rintro ⟨hzW, hzW' | hzS⟩
            · exact (hzW hzW').elim
            · exact hzS
          · intro hzS
            exact ⟨fun hzW ↦ (hW_sub hzW).2 hzS.1, .inr hzS⟩
        have hW_subsing : ((W ∪ (A ∩ B)) \ Wᶜ).Subsingleton :=
          hint_q4 Wᶜ (W ∪ (A ∩ B)) hsepW (Set.disjoint_right.mp hW_disj_Cout)
            (by rw [hW_inter]; exact hS_card)
        have hBA_sub_W : Subtype.val '' (B' \ A') ⊆ (W ∪ (A ∩ B)) \ Wᶜ := by
          rintro _ ⟨u, hu, rfl⟩
          have huW : u.1 ∈ W := ⟨hBA_map hu, ⟨u, hu⟩, Reachable.refl _⟩
          exact ⟨.inl huW, not_not.mpr huW⟩
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hnot_sub
        exact hne (Subtype.ext (hW_subsing (hBA_sub_W ⟨u₁, hu₁, rfl⟩) (hBA_sub_W ⟨u₂, hu₂, rfl⟩)))
      -- Extract the component `K` and its boundary `N ⊆ A' ∩ B'`.
      obtain ⟨x₀, hK_disj_B₀⟩ := hex_comp
      let K : Set U := {u : U | ∃ hu : u ∈ B' \ A', (H'.induce (B' \ A')).Reachable x₀ ⟨u, hu⟩}
      have hx₀K : x₀.1 ∈ K := ⟨x₀.2, Reachable.refl _⟩
      have hK_sub_BA : K ⊆ B' \ A' := fun _ ⟨hu, _⟩ ↦ hu
      have hK_conn : (H'.induce K).Connected := by
        refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨x₀.1, hx₀K⟩⟩⟩
        obtain ⟨huBA, hru⟩ := u.2
        obtain ⟨hvBA, hrv⟩ := v.2
        have hstep : ∀ {a b : {u : U // u ∈ B' \ A'}} (p : (H'.induce (B' \ A')).Walk a b),
            (H'.induce (B' \ A')).Reachable x₀ a →
            ∀ (haK : a.1 ∈ K) (hbK : b.1 ∈ K),
              (H'.induce K).Reachable ⟨a.1, haK⟩ ⟨b.1, hbK⟩ := by
          intro a b p
          induction p with
          | nil => intro _ _ _; rfl
          | @cons a c b hac tail ih =>
            intro hra haK hbK
            have hrc : (H'.induce (B' \ A')).Reachable x₀ c :=
              hra.trans (Adj.reachable (G := H'.induce (B' \ A')) hac)
            have hcK : c.1 ∈ K := ⟨c.2, hrc⟩
            have hacK : (H'.induce K).Adj ⟨a.1, haK⟩ ⟨c.1, hcK⟩ := hac
            exact (Adj.reachable hacK).trans (ih hrc hcK hbK)
        obtain ⟨pu⟩ := hru
        obtain ⟨pv⟩ := hrv
        exact (hstep pu (Reachable.refl _) hx₀K u.2).symm.trans
          (hstep pv (Reachable.refl _) hx₀K v.2)
      let N : Set U := {u : U | u ∉ K ∧ ∃ k ∈ K, H'.Adj u k}
      have hN_sub_S : N ⊆ A' ∩ B' := by
        rintro u ⟨huK, k, ⟨hkBA, hrk⟩, huk⟩
        by_cases huA : u ∈ A'
        · refine ⟨huA, ?_⟩
          by_contra huB
          exact hsep'.2 ⟨huA, huB⟩ hkBA huk
        · have huB : u ∈ B' := (hsep'.1 ▸ Set.mem_univ u).resolve_left huA
          have huBA : u ∈ B' \ A' := ⟨huB, huA⟩
          exact (huK ⟨huBA, hrk.trans (Adj.reachable (G := H'.induce (B' \ A')) huk.symm)⟩).elim
      have hN_card : N.encard ≤ 3 := (Set.encard_le_encard hN_sub_S).trans hcard3'
      have hK_disj_N : Disjoint K N := Set.disjoint_left.mpr fun _ hxK hxN ↦ hxN.1 hxK
      -- Build the strictly smaller vertex finset `U_new := U.filter (· ∉ K)` and reduced graph!
      let U_new : Finset V := U.filter fun v ↦ ¬ ∃ hv : v ∈ U, (⟨v, hv⟩ : U) ∈ K
      have hU_new_sub : U_new ⊆ U := Finset.filter_subset _ _
      have hU_new_lt : U_new.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU_new_sub, fun heq ↦ ?_⟩)
        have hx₀_in : x₀.1.1 ∈ U_new := by rw [heq]; exact x₀.1.2
        exact (Finset.mem_filter.mp hx₀_in).2 ⟨x₀.1.2, hx₀K⟩
      have hmem_Unew : ∀ u : U, u ∉ K → u.1 ∈ U_new := fun u huK ↦
        Finset.mem_filter.mpr ⟨u.2, fun ⟨_, huK'⟩ ↦ huK huK'⟩
      have hnotK_of_Unew : ∀ x : U_new, (⟨x.1, hU_new_sub x.2⟩ : U) ∉ K := fun x hxK ↦
        (Finset.mem_filter.mp x.2).2 ⟨hU_new_sub x.2, hxK⟩
      let emb : U_new ↪ {u : U // u ∉ K} :=
        ⟨fun x ↦ ⟨⟨x.1, hU_new_sub x.2⟩, hnotK_of_Unew x⟩,
          fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)⟩
      let toU : U_new → U := fun x ↦ ⟨x.1, hU_new_sub x.2⟩
      let H_new : SimpleGraph U_new :=
        { Adj := fun x y ↦ H'.Adj (toU x) (toU y) ∨ (x ≠ y ∧ toU x ∈ N ∧ toU y ∈ N)
          symm := ⟨fun _ _ h ↦ h.elim (fun h' ↦ .inl h'.symm)
            (fun ⟨hne, hx, hy⟩ ↦ .inr ⟨hne.symm, hy, hx⟩)⟩
          loopless := ⟨fun x h ↦ h.elim (H'.loopless.irrefl _) (fun ⟨hne, _⟩ ↦ hne rfl)⟩ }
      have hw_notK : ∀ w : U, w ∈ A' → w ∉ K := fun w hwA hwK ↦ (hK_sub_BA hwK).2 hwA
      let u₁ : U_new := ⟨w₁.1, hmem_Unew w₁ (hw_notK w₁ hw₁A)⟩
      let u₂ : U_new := ⟨w₂.1, hmem_Unew w₂ (hw_notK w₂ hw₂A)⟩
      let u₃ : U_new := ⟨w₃.1, hmem_Unew w₃ (hw_notK w₃ hw₃A)⟩
      let u₄ : U_new := ⟨w₄.1, hmem_Unew w₄ (hw_notK w₄ hw₄A)⟩
      have hB₀_sub_new : B₀ ⊆ (U_new : Set V) := fun b hbB₀ ↦
        hmem_Unew ⟨b, hB₀_sub hbB₀⟩ fun hbK ↦
          Set.disjoint_left.mp hK_disj_B₀ ⟨⟨b, hB₀_sub hbB₀⟩, hbK, rfl⟩ hbB₀
      -- Check Invariant 2 (`hnocross_new`) via `lift_twoDisjointPaths_of_cliqueReduction`.
      have hnocross_new : ¬ ∃ (p₁ : H_new.Walk u₁ u₃) (p₂ : H_new.Walk u₂ u₄),
          p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support := by
        rintro ⟨p₁, p₂, hp₁, hp₂, hdisj⟩
        let H_sub : SimpleGraph {u : U // u ∉ K} :=
          { Adj := fun x y ↦ H'.Adj x.1 y.1 ∨ (x ≠ y ∧ x.1 ∈ N ∧ y.1 ∈ N)
            symm := ⟨fun _ _ h ↦ h.elim (fun h' ↦ .inl h'.symm)
              (fun ⟨hne, hx, hy⟩ ↦ .inr ⟨hne.symm, hy, hx⟩)⟩
            loopless := ⟨fun x h ↦ h.elim (H'.loopless.irrefl _) (fun ⟨hne, _⟩ ↦ hne rfl)⟩ }
        let hom : H_new →g H_sub :=
          { toFun := emb
            map_rel' := fun {x y} h ↦ h.elim .inl (fun ⟨hne, hx, hy⟩ ↦
              .inr ⟨fun heq ↦ hne (emb.injective heq), hx, hy⟩) }
        have hlift_p := lift_twoDisjointPaths_of_cliqueReduction H' K N hK_conn hK_disj_N hN_card
          (fun x hxN ↦ hxN.2) (emb u₁) (emb u₂) (emb u₃) (emb u₄) H_sub (fun _ _ ↦ Iff.rfl)
          (p₁.map hom) (p₂.map hom)
          (Walk.IsPath.mk' (by rw [Walk.support_map]; exact hp₁.support_nodup.map emb.injective))
          (Walk.IsPath.mk' (by rw [Walk.support_map]; exact hp₂.support_nodup.map emb.injective))
          (by
            intro z hz₁ hz₂
            rw [Walk.support_map, List.mem_map] at hz₁ hz₂
            obtain ⟨x, hx, rfl⟩ := hz₁
            obtain ⟨y, hy, hxy⟩ := hz₂
            exact hdisj hx (emb.injective hxy.symm ▸ hy))
        exact hnocross hlift_p
      -- Check Invariant 3 (`hlift_new`): lift `(≤ 3)`-separations of `H_new` to `H'`, then to `H`.
      have hlift_new : ∀ A'' B'' : Set U_new, H_new.IsSeparation A'' B'' →
          u₁ ∈ A'' → u₂ ∈ A'' → u₃ ∈ A'' → u₄ ∈ A'' →
          (A'' ∩ B'').encard ≤ 3 →
          ∃ A₀ B₀' : Set V, H.IsSeparation A₀ B₀' ∧
            A₀ ∩ B₀' = Subtype.val '' (A'' ∩ B'') ∧
            Subtype.val '' A'' ⊆ A₀ ∧ Subtype.val '' B'' ⊆ B₀' ∧
            ∀ x y : {u : U_new // u ∈ B'' \ A''},
              (H_new.induce (B'' \ A'')).Reachable x y →
              ∀ (hx : x.1.1 ∈ B₀' \ A₀) (hy : y.1.1 ∈ B₀' \ A₀),
                (H.induce (B₀' \ A₀)).Reachable ⟨x.1.1, hx⟩ ⟨y.1.1, hy⟩ := by
        intro A'' B'' hsep'' hu₁A hu₂A hu₃A hu₄A hcard3''
        have htoU_inj : Function.Injective toU :=
          fun x y h ↦ Subtype.ext (congrArg (fun z : U ↦ z.1) h)
        -- Since `N` is a clique in `H_new`, either `N ⊆ toU '' A''` or `N ⊆ toU '' B''`.
        have hN_side : N ⊆ toU '' A'' ∨ N ⊆ toU '' B'' := by
          by_contra hnot
          push Not at hnot
          simp only [Set.not_subset] at hnot
          obtain ⟨⟨x, hxN, hxNotA⟩, ⟨y, hyN, hyNotB⟩⟩ := hnot
          have hxK : x ∉ K := Set.disjoint_right.mp hK_disj_N hxN
          have hyK : y ∉ K := Set.disjoint_right.mp hK_disj_N hyN
          let x' : U_new := ⟨x.1, hmem_Unew x hxK⟩
          let y' : U_new := ⟨y.1, hmem_Unew y hyK⟩
          have hx'_notA : x' ∉ A'' := fun h ↦ hxNotA ⟨x', h, Subtype.ext rfl⟩
          have hy'_notB : y' ∉ B'' := fun h ↦ hyNotB ⟨y', h, Subtype.ext rfl⟩
          have hx'_B : x' ∈ B'' := (hsep''.1 ▸ Set.mem_univ x').resolve_left hx'_notA
          have hy'_A : y' ∈ A'' := (hsep''.1 ▸ Set.mem_univ y').resolve_right hy'_notB
          have hne_xy : y' ≠ x' := fun h ↦ hx'_notA (h ▸ hy'_A)
          exact hsep''.2 ⟨hy'_A, hy'_notB⟩ ⟨hx'_B, hx'_notA⟩ (.inr ⟨hne_xy, hyN, hxN⟩)
        -- Lift `(A'', B'')` to `(A₁, B₁)` in `H'` putting `K` on the side containing `N`!
        let A₁ : Set U := if N ⊆ toU '' A'' then toU '' A'' ∪ K else toU '' A''
        let B₁ : Set U := if N ⊆ toU '' A'' then toU '' B'' else toU '' B'' ∪ K
        have hK_disj_img : ∀ S : Set U_new, Disjoint K (toU '' S) := fun S ↦
          Set.disjoint_left.mpr fun z hzK ⟨x, _, hzx⟩ ↦ by subst hzx; exact hnotK_of_Unew x hzK
        have hAB₁_eq : A₁ ∩ B₁ = toU '' (A'' ∩ B'') := by
          ext z
          dsimp only [A₁, B₁]
          by_cases hNA : N ⊆ toU '' A''
          · rw [ite_eq_left hNA, ite_eq_left hNA]
            constructor
            · rintro ⟨(⟨x, hxA, rfl⟩ | hzK), ⟨y, hyB, hyx⟩⟩
              · exact ⟨x, ⟨hxA, htoU_inj hyx ▸ hyB⟩, rfl⟩
              · exact (Set.disjoint_left.mp (hK_disj_img B'') hzK ⟨y, hyB, hyx⟩).elim
            · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
              exact ⟨.inl ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
          · rw [ite_eq_right hNA, ite_eq_right hNA]
            constructor
            · rintro ⟨⟨x, hxA, rfl⟩, (⟨y, hyB, hyx⟩ | hzK)⟩
              · exact ⟨x, ⟨hxA, htoU_inj hyx ▸ hyB⟩, rfl⟩
              · exact (Set.disjoint_left.mp (hK_disj_img A'') hzK ⟨x, hxA, rfl⟩).elim
            · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
              exact ⟨⟨x, hxA, rfl⟩, .inl ⟨x, hxB, rfl⟩⟩
        have hsep₁ : H'.IsSeparation A₁ B₁ := by
          refine ⟨?_, ?_⟩
          · ext z
            simp only [Set.mem_union, Set.mem_univ, iff_true]
            by_cases hzK : z ∈ K
            · dsimp only [A₁, B₁]
              by_cases hNA : N ⊆ toU '' A''
              · rw [ite_eq_left hNA, ite_eq_left hNA]; exact .inl (.inr hzK)
              · rw [ite_eq_right hNA, ite_eq_right hNA]; exact .inr (.inr hzK)
            · let z' : U_new := ⟨z.1, hmem_Unew z hzK⟩
              have hmem : z' ∈ A'' ∪ B'' := hsep''.1 ▸ Set.mem_univ z'
              dsimp only [A₁, B₁]
              by_cases hNA : N ⊆ toU '' A''
              · rw [ite_eq_left hNA, ite_eq_left hNA]
                exact hmem.elim (fun h ↦ .inl (.inl ⟨z', h, Subtype.ext rfl⟩))
                  (fun h ↦ .inr ⟨z', h, Subtype.ext rfl⟩)
              · rw [ite_eq_right hNA, ite_eq_right hNA]
                exact hmem.elim (fun h ↦ .inl ⟨z', h, Subtype.ext rfl⟩)
                  (fun h ↦ .inr (.inl ⟨z', h, Subtype.ext rfl⟩))
          · rintro x ⟨hxA₁, hxNotB₁⟩ y ⟨hyB₁, hyNotA₁⟩ hxy
            by_cases hNA : N ⊆ toU '' A''
            · simp only [A₁, B₁, ite_eq_left hNA] at hxA₁ hxNotB₁ hyB₁ hyNotA₁
              obtain ⟨y', hy'B, rfl⟩ := hyB₁
              rcases hxA₁ with ⟨x', hx'A, rfl⟩ | hxK
              · exact hsep''.2 ⟨hx'A, fun h ↦ hxNotB₁ ⟨x', h, rfl⟩⟩
                  ⟨hy'B, fun h ↦ hyNotA₁ (.inl ⟨y', h, rfl⟩)⟩ (.inl hxy)
              · have hyN : toU y' ∈ N := ⟨hnotK_of_Unew y', x, hxK, hxy.symm⟩
                exact hyNotA₁ (.inl (hNA hyN))
            · have hNB : N ⊆ toU '' B'' := hN_side.resolve_left hNA
              simp only [A₁, B₁, ite_eq_right hNA] at hxA₁ hxNotB₁ hyB₁ hyNotA₁
              obtain ⟨x', hx'A, rfl⟩ := hxA₁
              rcases hyB₁ with ⟨y', hy'B, rfl⟩ | hyK
              · exact hsep''.2 ⟨hx'A, fun h ↦ hxNotB₁ (.inl ⟨x', h, rfl⟩)⟩
                  ⟨hy'B, fun h ↦ hyNotA₁ ⟨y', h, rfl⟩⟩ (.inl hxy)
              · have hxN : toU x' ∈ N := ⟨hnotK_of_Unew x', y, hyK, hxy⟩
                exact hxNotB₁ (.inl (hNB hxN))
        have hwA₁ : ∀ w : U, ∀ u : U_new, toU u = w → u ∈ A'' → w ∈ A₁ := fun w u huw huA ↦ by
          dsimp only [A₁]; split_ifs
          · exact .inl ⟨u, huA, huw⟩
          · exact ⟨u, huA, huw⟩
        have hcard3₁ : (A₁ ∩ B₁).encard ≤ 3 := by
          rw [hAB₁_eq]; exact (Set.encard_image_le _ _).trans hcard3''
        obtain ⟨A₀, B₀', hsep₀, hAB₀_eq, hA₀_sub, hB₀_sub', hreach₀⟩ :=
          hlift A₁ B₁ hsep₁
            (hwA₁ w₁ u₁ (Subtype.ext rfl) hu₁A)
            (hwA₁ w₂ u₂ (Subtype.ext rfl) hu₂A)
            (hwA₁ w₃ u₃ (Subtype.ext rfl) hu₃A)
            (hwA₁ w₄ u₄ (Subtype.ext rfl) hu₄A) hcard3₁
        have hval_comp : ∀ S : Set U_new, Subtype.val '' (toU '' S) = Subtype.val '' S := by
          intro S; ext v
          simp only [Set.mem_image, toU]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hU_new_sub x.2⟩, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨A₀, B₀', hsep₀, ?_, ?_, ?_, ?_⟩
        · rw [hAB₀_eq, hAB₁_eq, hval_comp]
        · rintro v ⟨x, hxA, rfl⟩
          exact hA₀_sub ⟨toU x, hwA₁ (toU x) x rfl hxA, rfl⟩
        · rintro v ⟨x, hxB, rfl⟩
          have hxB₁ : toU x ∈ B₁ := by
            dsimp only [B₁]; split_ifs
            · exact ⟨x, hxB, rfl⟩
            · exact .inl ⟨x, hxB, rfl⟩
          exact hB₀_sub' ⟨toU x, hxB₁, rfl⟩
        · -- Lift reachability from `H_new[B'' \ A'']` to `H'[B₁ \ A₁]`, then to `H[B₀' \ A₀]`!
          have hmem_BA₁ : ∀ {z : U_new}, z ∈ B'' \ A'' → toU z ∈ B₁ \ A₁ := fun {z} hz ↦ by
            have hzB₁ : toU z ∈ B₁ := by
              dsimp only [B₁]; split_ifs
              · exact ⟨z, hz.1, rfl⟩
              · exact .inl ⟨z, hz.1, rfl⟩
            refine ⟨hzB₁, fun hzA₁ ↦ ?_⟩
            have hzS : toU z ∈ A₁ ∩ B₁ := ⟨hzA₁, hzB₁⟩
            rw [hAB₁_eq] at hzS
            obtain ⟨w, hw, hwz⟩ := hzS
            exact hz.2 (htoU_inj hwz ▸ hw.1)
          have hreach₁ : ∀ {x y : {u : U_new // u ∈ B'' \ A''}},
              (H_new.induce (B'' \ A'')).Reachable x y →
              (H'.induce (B₁ \ A₁)).Reachable
                ⟨toU x.1, hmem_BA₁ x.2⟩ ⟨toU y.1, hmem_BA₁ y.2⟩ := by
            intro x y hreach
            obtain ⟨p⟩ := hreach
            induction p with
            | nil => rfl
            | @cons a c b hac tail ih =>
              have hstep : (H'.induce (B₁ \ A₁)).Reachable
                  ⟨toU a.1, hmem_BA₁ a.2⟩ ⟨toU c.1, hmem_BA₁ c.2⟩ := by
                rcases hac with hH' | ⟨_, haN, hcN⟩
                · have hadj : (H'.induce (B₁ \ A₁)).Adj
                      ⟨toU a.1, hmem_BA₁ a.2⟩ ⟨toU c.1, hmem_BA₁ c.2⟩ := hH'
                  exact Adj.reachable hadj
                · -- Clique edge in `B'' \ A''`: forces `¬ (N ⊆ toU '' A'')`, so `K ⊆ B₁ \ A₁`!
                  have hnotNA : ¬ (N ⊆ toU '' A'') := fun hNA ↦ by
                    obtain ⟨w, hwA, hwa⟩ := hNA haN
                    have hwa' : w = a.1 := htoU_inj hwa
                    exact a.2.2 (hwa' ▸ hwA)
                  have hK_sub_BA₁ : K ⊆ B₁ \ A₁ := fun k hkK ↦ by
                    dsimp only [A₁, B₁]
                    rw [ite_eq_right hnotNA, ite_eq_right hnotNA]
                    exact ⟨.inr hkK, Set.disjoint_left.mp (hK_disj_img A'') hkK⟩
                  obtain ⟨ka, hkaK, haka⟩ := haN.2
                  obtain ⟨kc, hkcK, hckc⟩ := hcN.2
                  obtain ⟨pK⟩ := hK_conn.preconnected ⟨ka, hkaK⟩ ⟨kc, hkcK⟩
                  have hpK_reach : (H'.induce (B₁ \ A₁)).Reachable
                      ⟨ka, hK_sub_BA₁ hkaK⟩ ⟨kc, hK_sub_BA₁ hkcK⟩ :=
                    ⟨pK.map (H'.induceHomOfLE hK_sub_BA₁).toHom⟩
                  have hadj1 : (H'.induce (B₁ \ A₁)).Adj
                      ⟨toU a.1, hmem_BA₁ a.2⟩ ⟨ka, hK_sub_BA₁ hkaK⟩ := haka
                  have hadj2 : (H'.induce (B₁ \ A₁)).Adj
                      ⟨kc, hK_sub_BA₁ hkcK⟩ ⟨toU c.1, hmem_BA₁ c.2⟩ := hckc.symm
                  exact ((Adj.reachable hadj1).trans hpK_reach).trans (Adj.reachable hadj2)
              exact hstep.trans ih
          intro x y hreach hx hy
          exact hreach₀ ⟨toU x.1, hmem_BA₁ x.2⟩ ⟨toU y.1, hmem_BA₁ y.2⟩ (hreach₁ hreach) hx hy
      -- Recurse on `(U_new, H_new)` with strictly smaller cardinality!
      exact ih U_new.card hU_new_lt U_new H_new u₁ u₂ u₃ u₄ rfl hw₁ hw₂ hw₃ hw₄
        hB₀_sub_new (fun x y hx hy hadj ↦ .inl (hB₀_adj (toU x) (toU y) hx hy hadj))
        hnocross_new hlift_new

end RingBarrier

end SimpleGraph
