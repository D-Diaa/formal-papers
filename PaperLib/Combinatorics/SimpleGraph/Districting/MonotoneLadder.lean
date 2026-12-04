module

public import PaperLib.Combinatorics.SimpleGraph.Districting.Locking

/-!
# Monotone Ladder Lock Theorem and Concrete ReCom Witnesses

This module develops the tail-cut separation lemmas (`SimpleGraph.tail_subset_of_connected_cut`,
`SimpleGraph.tails_force_opposite_sides`), the monotone-ladder prefix dichotomy
(`SimpleGraph.monotoneLadder_prefix_dichotomy`) and Monotone Ladder Lock Theorem
(`SimpleGraph.IsMonotoneLadder`, `SimpleGraph.IsMonotoneLadder.unique_balanced_partition`), and
concrete `[Nontrivial]` witnesses on `cycleGraph 4`, `pathGraph 4`, `cycleGraph 6`, and a
`6`-vertex non-tree monotone ladder (`SimpleGraph.bowtieLadderGraph`).

## Main declarations

- `SimpleGraph.tail_subset_of_connected_cut`, `SimpleGraph.tails_force_opposite_sides`,
  `SimpleGraph.monotoneLadder_prefix_dichotomy`, `SimpleGraph.IsMonotoneLadder`,
  `SimpleGraph.isMonotoneLadder_def`, `SimpleGraph.isMonotoneLadder_iff`,
  `SimpleGraph.IsMonotoneLadder.unique_balanced_partition`
- `SimpleGraph.nontrivial_districting_cycleGraph_four`,
  `SimpleGraph.connected_reComMetagraph_cycleGraph_four`,
  `SimpleGraph.isMonotoneLadder_pathGraph_four`,
  `SimpleGraph.isLockedDistricting_pathGraph_four`,
  `SimpleGraph.isLockedDistricting_cycleGraph_six`,
  `SimpleGraph.not_connected_reComMetagraph_cycleGraph_six`,
  `SimpleGraph.bowtieLadderGraph`, `SimpleGraph.bowtieLadderGraph_def`,
  `SimpleGraph.bowtieLadderGraph_adj`, `SimpleGraph.isMonotoneLadder_bowtieLadderGraph`,
  `SimpleGraph.bowtieLadderGraph_unique_balanced_partition`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Monotone Ladder Lock Theorem -/

section MonotoneLadder

variable {V : Type*}

/-- If `Tail ⊆ U` attaches to `U \ Tail` only at `p ∉ C`, and `C ⊆ U` induces a connected
subgraph with `Tail.card < C.card`, then `Tail` is disjoint from `C`. -/
theorem tail_subset_of_connected_cut {G : SimpleGraph V} {U Tail C : Finset V}
    (hCU : C ⊆ U) (hC : (G.induce (C : Set V)).Connected) (hlt : Tail.card < C.card)
    {p : V} (hpC : p ∉ C)
    (hattach : ∀ t ∈ Tail, ∀ y ∈ U, y ∉ Tail → G.Adj t y → y = p) :
    Disjoint Tail C := by
  rw [Finset.disjoint_left]
  intro t htTail htC
  have hex : ∃ y ∈ C, y ∉ Tail := by
    by_contra hno; push Not at hno; exact hlt.not_ge (Finset.card_le_card hno)
  obtain ⟨y, hyC, hyTail⟩ := hex
  obtain ⟨w⟩ := hC ⟨t, htC⟩ ⟨y, hyC⟩
  obtain ⟨d, -, hd₁, hd₂⟩ := w.exists_boundary_dart {z | z.1 ∈ Tail} htTail hyTail
  exact hpC ((hattach d.fst.1 hd₁ d.snd.1 (hCU d.snd.2) hd₂ d.adj) ▸ d.snd.2)

/-- Two tails attaching at distinct vertices `p ∉ TailP`, `q ∉ TailQ` with
`TailP.card + 1 + TailQ.card + 1 ≥ m + 1` force `p` and `q` (together with their respective tails)
onto opposite sides of any balanced connected `2`-partition of `U`. -/
theorem tails_force_opposite_sides [DecidableEq V] {G : SimpleGraph V}
    {U TailP TailQ C₁ C₂ : Finset V} {p q : V} {m : ℕ}
    (hTU₁ : TailP ⊆ U) (hTU₂ : TailQ ⊆ U)
    (hdisj_pq : Disjoint (insert p TailP) (insert q TailQ))
    (hdisjC : Disjoint C₁ C₂) (hunionC : C₁ ∪ C₂ = U)
    (hC₁ : (G.induce (C₁ : Set V)).Connected) (hC₂ : (G.induce (C₂ : Set V)).Connected)
    (hc₁ : C₁.card = m) (hc₂ : C₂.card = m) (hpU : p ∈ U) (hqU : q ∈ U)
    (hp_not : p ∉ TailP) (hq_not : q ∉ TailQ)
    (hTailP : ∀ t ∈ TailP, ∀ y ∈ U, y ∉ TailP → G.Adj t y → y = p)
    (hTailQ : ∀ t ∈ TailQ, ∀ y ∈ U, y ∉ TailQ → G.Adj t y → y = q)
    (hltP : TailP.card < m) (hltQ : TailQ.card < m)
    (hsum : m + 1 ≤ TailP.card + 1 + TailQ.card + 1) :
    (p ∈ C₁ ∧ q ∈ C₂ ∧ TailP ⊆ C₁ ∧ TailQ ⊆ C₂) ∨
      (p ∈ C₂ ∧ q ∈ C₁ ∧ TailP ⊆ C₂ ∧ TailQ ⊆ C₁) := by
  have htail_sub : ∀ {Tail C_a C_b : Finset V} {r : V},
      Tail ⊆ U → Disjoint C_a C_b → C_a ∪ C_b = U → (G.induce (C_b : Set V)).Connected →
      Tail.card < C_b.card → (∀ t ∈ Tail, ∀ y ∈ U, y ∉ Tail → G.Adj t y → y = r) →
      r ∈ C_a → Tail ⊆ C_a := fun hTU hdisjAB hunionAB hCb hlt hatt hrA ↦ by
    have hdisjTC := tail_subset_of_connected_cut (hunionAB ▸ Finset.subset_union_right) hCb hlt
      (Finset.disjoint_left.mp hdisjAB hrA) hatt
    exact fun t ht ↦ (Finset.mem_union.mp (hunionAB ▸ hTU ht)).resolve_right
      (Finset.disjoint_left.mp hdisjTC ht)
  have hno_both : ∀ {C_a C_b : Finset V}, Disjoint C_a C_b → C_a ∪ C_b = U →
      (G.induce (C_b : Set V)).Connected → C_a.card = m → C_b.card = m →
      p ∈ C_a → q ∈ C_a → False := fun {C_a _} hdisjAB hunionAB hCb hca hcb hpA hqA ↦ by
    have hPsub := htail_sub hTU₁ hdisjAB hunionAB hCb (hcb.symm ▸ hltP) hTailP hpA
    have hQsub := htail_sub hTU₂ hdisjAB hunionAB hCb (hcb.symm ▸ hltQ) hTailQ hqA
    have hunion_sub : insert p TailP ∪ insert q TailQ ⊆ C_a :=
      Finset.union_subset (Finset.insert_subset hpA hPsub) (Finset.insert_subset hqA hQsub)
    have hcard := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_pq, Finset.card_insert_of_notMem hp_not,
      Finset.card_insert_of_notMem hq_not, hca] at hcard
    omega
  rcases Finset.mem_union.mp (hunionC ▸ hpU) with hp₁ | hp₂ <;>
    rcases Finset.mem_union.mp (hunionC ▸ hqU) with hq₁ | hq₂
  · exact (hno_both hdisjC hunionC hC₂ hc₁ hc₂ hp₁ hq₁).elim
  · exact .inl ⟨hp₁, hq₂,
      htail_sub hTU₁ hdisjC hunionC hC₂ (hc₂.symm ▸ hltP) hTailP hp₁,
      htail_sub hTU₂ hdisjC.symm (Finset.union_comm C₁ C₂ ▸ hunionC) hC₁
        (hc₁.symm ▸ hltQ) hTailQ hq₂⟩
  · exact .inr ⟨hp₂, hq₁,
      htail_sub hTU₁ hdisjC.symm (Finset.union_comm C₁ C₂ ▸ hunionC) hC₁
        (hc₁.symm ▸ hltP) hTailP hp₂,
      htail_sub hTU₂ hdisjC hunionC hC₂ (hc₂.symm ▸ hltQ) hTailQ hq₁⟩
  · exact (hno_both hdisjC.symm (Finset.union_comm C₁ C₂ ▸ hunionC) hC₁ hc₂ hc₁ hp₂ hq₂).elim

private lemma exists_mem_support_of_le_of_nonjumping {G : SimpleGraph V} {L : List V}
    (hL : L ≠ []) (hnd : L.Nodup)
    (hnj : ∀ i j : Fin L.length, G.Adj L[i] L[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1)
    {k : Fin L.length} {w : G.Walk (L.head hL) L[k]} (hw : ∀ z ∈ w.support, z ∈ L)
    {m : Fin L.length} (hm : m ≤ k) : L[m] ∈ w.support := by
  by_contra hm_not
  have h0m : 0 < m.1 := Nat.pos_of_ne_zero fun h ↦ hm_not (by
    have hm0 : m = ⟨0, List.length_pos_of_ne_nil hL⟩ := Fin.ext h
    rw [hm0]; simpa [List.head_eq_getElem] using w.start_mem_support)
  have hmk : m.1 < k.1 := lt_of_le_of_ne hm fun h ↦ hm_not (by
    have heq : L[m] = L[k] := by congr 1; exact Fin.ext h
    rw [heq]; exact w.end_mem_support)
  let S : Set V := {z : V | ∃ i : Fin L.length, i < m ∧ z = L[i]}
  have hstart : L.head hL ∈ S := ⟨⟨0, List.length_pos_of_ne_nil hL⟩, h0m, List.head_eq_getElem hL⟩
  have hend : L[k] ∉ S := by
    rintro ⟨i, him, heq⟩
    have hki : k.1 = i.1 := (hnd.getElem_inj_iff).mp heq
    exact (Nat.lt_of_lt_of_le him hm).ne hki.symm
  obtain ⟨d, hd_mem, hd₁, hd₂⟩ := w.exists_boundary_dart S hstart hend
  obtain ⟨i, him, hdi⟩ := hd₁
  obtain ⟨j, hj_lt, hdj⟩ :=
    List.mem_iff_getElem.mp (hw d.snd (w.dart_snd_mem_support_of_mem_darts hd_mem))
  have hmj : m.1 ≤ j := not_lt.mp fun hjm ↦ hd₂ ⟨⟨j, hj_lt⟩, hjm, hdj.symm⟩
  have hne_mj : j ≠ m.1 := fun h ↦ hm_not (by
    have heq : d.snd = L[m] := by rw [← hdj]; congr 1
    rw [← heq]; exact w.dart_snd_mem_support_of_mem_darts hd_mem)
  have hstep := hnj i ⟨j, hj_lt⟩ (hdi ▸ hdj ▸ d.adj)
  have hjm : (m.1 : ℤ) < (j : ℤ) := by exact_mod_cast lt_of_le_of_ne hmj hne_mj.symm
  have him' : (i.1 : ℤ) < (m.1 : ℤ) := by exact_mod_cast him
  change (i.1 : ℤ) - (j : ℤ) ≤ 1 ∧ (j : ℤ) - (i.1 : ℤ) ≤ 1 at hstep
  omega

private lemma exists_first_exit_walk {G : SimpleGraph V} {C A : Finset V} {x y : V}
    (hxC : x ∈ C) (hxA : x ∈ A) (hyC : y ∈ C) (hyA : y ∉ A)
    (w : (G.induce (C : Set V)).Walk ⟨x, hxC⟩ ⟨y, hyC⟩) :
    ∃ a ∈ A, ∃ _ : a ∈ C, ∃ b ∈ C, b ∉ A ∧ G.Adj a b ∧
      ∃ p : G.Walk x a, ∀ z ∈ p.support, z ∈ A ∧ z ∈ C := by
  suffices key : ∀ {u v : ↥(C : Set V)} (q : (G.induce (C : Set V)).Walk u v),
      u.1 ∈ A → v.1 ∉ A → ∃ a ∈ A, ∃ _ : a ∈ C, ∃ b ∈ C, b ∉ A ∧ G.Adj a b ∧
        ∃ p : G.Walk u.1 a, ∀ z ∈ p.support, z ∈ A ∧ z ∈ C from
    key w hxA hyA
  intro u v q
  induction q with
  | nil => intro hu hv; exact absurd hu hv
  | @cons u v z huv q ih =>
    intro huA hzA
    by_cases hvA : v.1 ∈ A
    · obtain ⟨a, haA, haC, b, hbC, hbA, hab, p, hp⟩ := ih hvA hzA
      exact ⟨a, haA, haC, b, hbC, hbA, hab, Walk.cons huv p, fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨huA, u.2⟩
        · exact hp w hw⟩
    · exact ⟨u.1, huA, u.2, v.1, v.2, hvA, huv, .nil, fun w hw ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ ⟨huA, u.2⟩⟩

/-- Prefix dichotomy for a monotone ladder: in any connected `2`-partition `(C₁, C₂)` of
`P.toFinset ∪ Q.toFinset ∪ Rest` separating `P.head` from `Q.head`, where `P` and `Q` have no
jumping edges, cross-edges between `P` and `Q` are monotone, and `Rest` only attaches at
`P.getLast` and `Q.getLast`, either all of `P` lies in `C₁` or all of `Q` lies in `C₂`. -/
theorem monotoneLadder_prefix_dichotomy [DecidableEq V] {G : SimpleGraph V}
    {P Q : List V} (hPnd : P.Nodup) (hQnd : Q.Nodup) (hP : P ≠ []) (hQ : Q ≠ [])
    (hdisjPQ : Disjoint P.toFinset Q.toFinset)
    {Rest C₁ C₂ : Finset V} (hdisjC : Disjoint C₁ C₂)
    (hunion : C₁ ∪ C₂ = P.toFinset ∪ Q.toFinset ∪ Rest)
    (hC₁ : (G.induce (C₁ : Set V)).Connected) (hC₂ : (G.induce (C₂ : Set V)).Connected)
    (hheadP : P.head hP ∈ C₁) (hheadQ : Q.head hQ ∈ C₂)
    (hnjP : ∀ i j : Fin P.length, G.Adj P[i] P[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1)
    (hnjQ : ∀ i j : Fin Q.length, G.Adj Q[i] Q[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1)
    (hmono : ∀ i₁ i₂ : Fin P.length, ∀ j₁ j₂ : Fin Q.length,
      i₁ < i₂ → G.Adj P[i₁] Q[j₁] → G.Adj P[i₂] Q[j₂] → j₁ ≤ j₂)
    (hRestP : ∀ x ∈ Rest, ∀ y ∈ P.toFinset, G.Adj x y → y = P.getLast hP)
    (hRestQ : ∀ x ∈ Rest, ∀ y ∈ Q.toFinset, G.Adj x y → y = Q.getLast hQ) :
    (∀ x ∈ P, x ∈ C₁) ∨ (∀ x ∈ Q, x ∈ C₂) := by
  by_contra hno
  rw [not_or] at hno
  push Not at hno
  obtain ⟨⟨xP, hxP, hxPC₁⟩, ⟨xQ, hxQ, hxQC₂⟩⟩ := hno
  have hxPC₂ : xP ∈ C₂ := (Finset.mem_union.mp (hunion ▸ Finset.mem_union_left Rest
    (Finset.mem_union_left Q.toFinset (List.mem_toFinset.mpr hxP)))).resolve_left hxPC₁
  have hxQC₁ : xQ ∈ C₁ := (Finset.mem_union.mp (hunion ▸ Finset.mem_union_left Rest
    (Finset.mem_union_right P.toFinset (List.mem_toFinset.mpr hxQ)))).resolve_right hxQC₂
  have hxQ_notP : xQ ∉ P.toFinset :=
    Finset.disjoint_right.mp hdisjPQ (List.mem_toFinset.mpr hxQ)
  have hxP_notQ : xP ∉ Q.toFinset :=
    Finset.disjoint_left.mp hdisjPQ (List.mem_toFinset.mpr hxP)
  obtain ⟨w₁⟩ := hC₁ ⟨P.head hP, hheadP⟩ ⟨xQ, hxQC₁⟩
  obtain ⟨a₁, ha₁P, _, b₁, hb₁C₁, hb₁P, hadj₁, p₁, hp₁⟩ :=
    exists_first_exit_walk hheadP (List.mem_toFinset.mpr (List.head_mem hP)) hxQC₁ hxQ_notP w₁
  obtain ⟨i₁_nat, hi₁_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha₁P)
  let i₁ : Fin P.length := ⟨i₁_nat, hi₁_lt⟩
  have hprefP : ∀ i : Fin P.length, i ≤ i₁ → P[i] ∈ C₁ := fun i hi ↦
    (hp₁ P[i] (exists_mem_support_of_le_of_nonjumping hP hPnd hnjP
      (fun z hz ↦ List.mem_toFinset.mp (hp₁ z hz).1) hi)).2
  have hb₁QR : b₁ ∈ Q.toFinset ∪ Rest := by
    have hb₁U : b₁ ∈ P.toFinset ∪ Q.toFinset ∪ Rest := hunion ▸ Finset.mem_union_left C₂ hb₁C₁
    rcases Finset.mem_union.mp hb₁U with hb₁PQ | hb₁R
    · exact Finset.mem_union_left Rest ((Finset.mem_union.mp hb₁PQ).resolve_left hb₁P)
    · exact Finset.mem_union_right Q.toFinset hb₁R
  have hb₁Q : b₁ ∈ Q.toFinset := (Finset.mem_union.mp hb₁QR).resolve_right fun hb₁R ↦ by
    have hlast : P[i₁] = P.getLast hP := hRestP b₁ hb₁R P[i₁] ha₁P hadj₁.symm
    have heq : i₁.1 = P.length - 1 := by
      rw [List.getLast_eq_getElem] at hlast
      exact hPnd.getElem_inj_iff.mp hlast
    exact hxPC₁ (by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxP
      exact hprefP ⟨k, hk⟩ (by change k ≤ i₁.1; omega))
  obtain ⟨j₁_nat, hj₁_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₁Q)
  let j₁ : Fin Q.length := ⟨j₁_nat, hj₁_lt⟩
  obtain ⟨w₂⟩ := hC₂ ⟨Q.head hQ, hheadQ⟩ ⟨xP, hxPC₂⟩
  obtain ⟨a₂, ha₂Q, _, b₂, hb₂C₂, hb₂Q, hadj₂, p₂, hp₂⟩ :=
    exists_first_exit_walk hheadQ (List.mem_toFinset.mpr (List.head_mem hQ)) hxPC₂ hxP_notQ w₂
  obtain ⟨j₂_nat, hj₂_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha₂Q)
  let j₂ : Fin Q.length := ⟨j₂_nat, hj₂_lt⟩
  have hprefQ : ∀ j : Fin Q.length, j ≤ j₂ → Q[j] ∈ C₂ := fun j hj ↦
    (hp₂ Q[j] (exists_mem_support_of_le_of_nonjumping hQ hQnd hnjQ
      (fun z hz ↦ List.mem_toFinset.mp (hp₂ z hz).1) hj)).2
  have hb₂PR : b₂ ∈ P.toFinset ∪ Rest := by
    have hb₂U : b₂ ∈ P.toFinset ∪ Q.toFinset ∪ Rest := hunion ▸ Finset.mem_union_right C₁ hb₂C₂
    rcases Finset.mem_union.mp hb₂U with hb₂PQ | hb₂R
    · exact Finset.mem_union_left Rest ((Finset.mem_union.mp hb₂PQ).resolve_right hb₂Q)
    · exact Finset.mem_union_right P.toFinset hb₂R
  have hb₂P : b₂ ∈ P.toFinset := (Finset.mem_union.mp hb₂PR).resolve_right fun hb₂R ↦ by
    have hlast : Q[j₂] = Q.getLast hQ := hRestQ b₂ hb₂R Q[j₂] ha₂Q hadj₂.symm
    have heq : j₂.1 = Q.length - 1 := by
      rw [List.getLast_eq_getElem] at hlast
      exact hQnd.getElem_inj_iff.mp hlast
    exact hxQC₂ (by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxQ
      exact hprefQ ⟨k, hk⟩ (by change k ≤ j₂.1; omega))
  obtain ⟨i₂_nat, hi₂_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₂P)
  let i₂ : Fin P.length := ⟨i₂_nat, hi₂_lt⟩
  have hi₁₂ : i₁ < i₂ := lt_of_not_ge fun hle ↦
    Finset.disjoint_left.mp hdisjC (hprefP i₂ hle) hb₂C₂
  have hj₂₁ : j₂ < j₁ := lt_of_not_ge fun hle ↦
    Finset.disjoint_left.mp hdisjC hb₁C₁ (hprefQ j₁ hle)
  exact (not_le_of_gt hj₂₁) (hmono i₁ i₂ j₁ j₂ hi₁₂ hadj₁ hadj₂.symm)

/-- A *monotone ladder* decomposition of `U` of block size `m` consists of pairwise disjoint
parts `TailP, P.toFinset, Q.toFinset, TailQ` covering `U`, where `P, Q` are nonempty duplicate-free
lists without jumping edges, cross-edges between `P` and `Q` are monotone, `TailP` attaches only
at `P.head` and `TailQ` attaches only at `Q.head`, `TailP.card + P.length = m`,
`TailQ.card + Q.length = m`, and `TailP.card + 1 + TailQ.card + 1 ≥ m + 1`. -/
def IsMonotoneLadder [DecidableEq V] (G : SimpleGraph V) (U TailP TailQ : Finset V)
    (P Q : List V) (m : ℕ) : Prop :=
  U = TailP ∪ P.toFinset ∪ Q.toFinset ∪ TailQ ∧
  Disjoint TailP P.toFinset ∧ Disjoint TailP Q.toFinset ∧ Disjoint TailP TailQ ∧
  Disjoint P.toFinset Q.toFinset ∧ Disjoint P.toFinset TailQ ∧ Disjoint Q.toFinset TailQ ∧
  P.Nodup ∧ Q.Nodup ∧
  ∃ (hP : P ≠ []) (hQ : Q ≠ []),
    (∀ x ∈ TailP, ∀ y ∈ U, y ∉ TailP → G.Adj x y → y = P.head hP) ∧
    (∀ x ∈ TailQ, ∀ y ∈ U, y ∉ TailQ → G.Adj x y → y = Q.head hQ) ∧
    (∀ i j : Fin P.length, G.Adj P[i] P[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1) ∧
    (∀ i j : Fin Q.length, G.Adj Q[i] Q[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1) ∧
    (∀ i₁ i₂ : Fin P.length, ∀ j₁ j₂ : Fin Q.length,
      i₁ < i₂ → G.Adj P[i₁] Q[j₁] → G.Adj P[i₂] Q[j₂] → j₁ ≤ j₂) ∧
    TailP.card + P.length = m ∧ TailQ.card + Q.length = m ∧
    m + 1 ≤ TailP.card + 1 + TailQ.card + 1

/-- Definitional expansion of `SimpleGraph.IsMonotoneLadder`. -/
theorem isMonotoneLadder_def [DecidableEq V] (G : SimpleGraph V) (U TailP TailQ : Finset V)
    (P Q : List V) (m : ℕ) :
    G.IsMonotoneLadder U TailP TailQ P Q m =
      (U = TailP ∪ P.toFinset ∪ Q.toFinset ∪ TailQ ∧
        Disjoint TailP P.toFinset ∧ Disjoint TailP Q.toFinset ∧ Disjoint TailP TailQ ∧
        Disjoint P.toFinset Q.toFinset ∧ Disjoint P.toFinset TailQ ∧ Disjoint Q.toFinset TailQ ∧
        P.Nodup ∧ Q.Nodup ∧
        ∃ (hP : P ≠ []) (hQ : Q ≠ []),
          (∀ x ∈ TailP, ∀ y ∈ U, y ∉ TailP → G.Adj x y → y = P.head hP) ∧
          (∀ x ∈ TailQ, ∀ y ∈ U, y ∉ TailQ → G.Adj x y → y = Q.head hQ) ∧
          (∀ i j : Fin P.length, G.Adj P[i] P[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1) ∧
          (∀ i j : Fin Q.length, G.Adj Q[i] Q[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1) ∧
          (∀ i₁ i₂ : Fin P.length, ∀ j₁ j₂ : Fin Q.length,
            i₁ < i₂ → G.Adj P[i₁] Q[j₁] → G.Adj P[i₂] Q[j₂] → j₁ ≤ j₂) ∧
          TailP.card + P.length = m ∧ TailQ.card + Q.length = m ∧
          m + 1 ≤ TailP.card + 1 + TailQ.card + 1) := rfl

@[simp, grind =]
theorem isMonotoneLadder_iff [DecidableEq V] {G : SimpleGraph V} {U TailP TailQ : Finset V}
    {P Q : List V} {m : ℕ} :
    G.IsMonotoneLadder U TailP TailQ P Q m ↔
      (U = TailP ∪ P.toFinset ∪ Q.toFinset ∪ TailQ ∧
        Disjoint TailP P.toFinset ∧ Disjoint TailP Q.toFinset ∧ Disjoint TailP TailQ ∧
        Disjoint P.toFinset Q.toFinset ∧ Disjoint P.toFinset TailQ ∧ Disjoint Q.toFinset TailQ ∧
        P.Nodup ∧ Q.Nodup ∧
        ∃ (hP : P ≠ []) (hQ : Q ≠ []),
          (∀ x ∈ TailP, ∀ y ∈ U, y ∉ TailP → G.Adj x y → y = P.head hP) ∧
          (∀ x ∈ TailQ, ∀ y ∈ U, y ∉ TailQ → G.Adj x y → y = Q.head hQ) ∧
          (∀ i j : Fin P.length, G.Adj P[i] P[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1) ∧
          (∀ i j : Fin Q.length, G.Adj Q[i] Q[j] → (i : ℤ) - j ≤ 1 ∧ (j : ℤ) - i ≤ 1) ∧
          (∀ i₁ i₂ : Fin P.length, ∀ j₁ j₂ : Fin Q.length,
            i₁ < i₂ → G.Adj P[i₁] Q[j₁] → G.Adj P[i₂] Q[j₂] → j₁ ≤ j₂) ∧
          TailP.card + P.length = m ∧ TailQ.card + Q.length = m ∧
          m + 1 ≤ TailP.card + 1 + TailQ.card + 1) :=
  Iff.rfl

private lemma connected_sdiff_tail_of_attach [DecidableEq V] {G : SimpleGraph V}
    {U Tail C : Finset V} (hCU : C ⊆ U) (hC : (G.induce (C : Set V)).Connected)
    {p : V} (hpC : p ∈ C) (hpT : p ∉ Tail)
    (hattach : ∀ t ∈ Tail, ∀ y ∈ U, y ∉ Tail → G.Adj t y → y = p) :
    (G.induce ((C \ Tail : Finset V) : Set V)).Connected := by
  have hpCT : p ∈ C \ Tail := Finset.mem_sdiff.mpr ⟨hpC, hpT⟩
  refine connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨p, hpCT⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨w⟩ := hC ⟨p, hpC⟩ ⟨x, (Finset.mem_sdiff.mp hx).1⟩
  suffices key : ∀ {a b : ↥(C : Set V)} (q : (G.induce (C : Set V)).Walk a b)
      (hbT : b.1 ∉ Tail),
        (∀ ha : a.1 ∈ C \ Tail,
          (G.induce ((C \ Tail : Finset V) : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1,
            Finset.mem_sdiff.mpr ⟨b.2, hbT⟩⟩ ∨
          (G.induce ((C \ Tail : Finset V) : Set V)).Reachable ⟨p, hpCT⟩ ⟨b.1,
            Finset.mem_sdiff.mpr ⟨b.2, hbT⟩⟩) ∧
        (a.1 ∈ Tail →
          (G.induce ((C \ Tail : Finset V) : Set V)).Reachable ⟨p, hpCT⟩ ⟨b.1,
            Finset.mem_sdiff.mpr ⟨b.2, hbT⟩⟩) by
    have hres := key w (Finset.mem_sdiff.mp hx).2
    exact (hres.1 hpCT).elim id id
  intro a b q
  induction q with
  | nil => intro hbT; exact ⟨fun _ ↦ .inl .rfl, fun haT ↦ absurd haT hbT⟩
  | @cons a c b hac q ih =>
    intro hbT
    obtain ⟨ih₁, ih₂⟩ := ih hbT
    by_cases hcT : c.1 ∈ Tail
    · exact ⟨fun _ ↦ .inr (ih₂ hcT), fun _ ↦ ih₂ hcT⟩
    · have hcCT : c.1 ∈ C \ Tail := Finset.mem_sdiff.mpr ⟨c.2, hcT⟩
      rcases ih₁ hcCT with hcb | hpb
      · refine ⟨fun ha ↦ .inl ?_, fun haT ↦ ?_⟩
        · exact (show (G.induce ((C \ Tail : Finset V) : Set V)).Adj ⟨a.1, ha⟩ ⟨c.1, hcCT⟩ from
            hac).reachable.trans hcb
        · have hcp : c.1 = p := hattach a.1 haT c.1 (hCU c.2) hcT hac
          exact (show (⟨p, hpCT⟩ : ↥((C \ Tail : Finset V) : Set V)) = ⟨c.1, hcCT⟩ from
            Subtype.ext hcp.symm) ▸ hcb
      · exact ⟨fun _ ↦ .inr hpb, fun _ ↦ hpb⟩

/-- **Monotone Ladder Lock Theorem**: any monotone ladder `U = TailP ∪ P ∪ Q ∪ TailQ` admits a
unique balanced connected `2`-partition into parts of size `m`, namely `{TailP ∪ P, TailQ ∪ Q}`. -/
theorem IsMonotoneLadder.unique_balanced_partition [DecidableEq V] {G : SimpleGraph V}
    {U TailP TailQ : Finset V} {P Q : List V} {m : ℕ}
    (hL : G.IsMonotoneLadder U TailP TailQ P Q m)
    {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂) (hunion : C₁ ∪ C₂ = U)
    (hC₁ : (G.induce (C₁ : Set V)).Connected) (hC₂ : (G.induce (C₂ : Set V)).Connected)
    (hcard₁ : C₁.card = m) (hcard₂ : C₂.card = m) :
    (C₁ = TailP ∪ P.toFinset ∧ C₂ = TailQ ∪ Q.toFinset) ∨
      (C₁ = TailQ ∪ Q.toFinset ∧ C₂ = TailP ∪ P.toFinset) := by
  rcases hL with ⟨hU, hTP, hTQ, hTT, hPQ, hPT, hQT, hPnd, hQnd, hP, hQ,
    hTailP, hTailQ, hnjP, hnjQ, hmono, hmP, hmQ, hsum⟩
  have hPhead_mem : P.head hP ∈ P.toFinset := List.mem_toFinset.mpr (List.head_mem hP)
  have hQhead_mem : Q.head hQ ∈ Q.toFinset := List.mem_toFinset.mpr (List.head_mem hQ)
  have hTU₁ : TailP ⊆ U := hU ▸ Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hTU₂ : TailQ ⊆ U := hU ▸ Finset.subset_union_right
  have hpU : P.head hP ∈ U := hU ▸ Finset.mem_union_left TailQ
    (Finset.mem_union_left Q.toFinset (Finset.mem_union_right TailP hPhead_mem))
  have hqU : Q.head hQ ∈ U := hU ▸ Finset.mem_union_left TailQ
    (Finset.mem_union_right _ hQhead_mem)
  have hp_not : P.head hP ∉ TailP := Finset.disjoint_right.mp hTP hPhead_mem
  have hq_not : Q.head hQ ∉ TailQ := Finset.disjoint_left.mp hQT hQhead_mem
  have hdisj_pq : Disjoint (insert (P.head hP) TailP) (insert (Q.head hQ) TailQ) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
      rcases Finset.mem_insert.mp hx₂ with hx₂ | hx₂
    · exact Finset.disjoint_left.mp hPQ hPhead_mem (hx₂ ▸ hQhead_mem)
    · exact Finset.disjoint_left.mp hPT hPhead_mem hx₂
    · exact Finset.disjoint_left.mp hTQ hx₁ (hx₂ ▸ hQhead_mem)
    · exact Finset.disjoint_left.mp hTT hx₁ hx₂
  have hltP : TailP.card < m := by have := List.length_pos_of_ne_nil hP; omega
  have hltQ : TailQ.card < m := by have := List.length_pos_of_ne_nil hQ; omega
  have hsolve : ∀ {A B : Finset V}, Disjoint A B → A ∪ B = U →
      (G.induce (A : Set V)).Connected → (G.induce (B : Set V)).Connected →
      A.card = m → B.card = m → P.head hP ∈ A → Q.head hQ ∈ B →
      TailP ⊆ A → TailQ ⊆ B → A = TailP ∪ P.toFinset ∧ B = TailQ ∪ Q.toFinset := by
    intro A B hdisjAB hunionAB hA hB hcA hcB hpA hqB hPA hQB
    have hA' : (G.induce ((A \ TailP : Finset V) : Set V)).Connected :=
      connected_sdiff_tail_of_attach (hunionAB ▸ Finset.subset_union_left) hA hpA hp_not hTailP
    have hB' : (G.induce ((B \ TailQ : Finset V) : Set V)).Connected :=
      connected_sdiff_tail_of_attach (hunionAB ▸ Finset.subset_union_right) hB hqB hq_not hTailQ
    have hdisj' : Disjoint (A \ TailP) (B \ TailQ) :=
      hdisjAB.mono Finset.sdiff_subset Finset.sdiff_subset
    have hunion' : (A \ TailP) ∪ (B \ TailQ) = P.toFinset ∪ Q.toFinset ∪ ∅ := by
      rw [Finset.union_empty]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨hxA, hxTP⟩ | ⟨hxB, hxTQ⟩)
        · have hxU : x ∈ TailP ∪ P.toFinset ∪ Q.toFinset ∪ TailQ :=
            hU ▸ hunionAB ▸ Finset.mem_union_left B hxA
          simp only [Finset.mem_union] at hxU
          rcases hxU with ((hxTP' | hxP) | hxQ) | hxTQ
          · exact (hxTP hxTP').elim
          · exact .inl hxP
          · exact .inr hxQ
          · exact (Finset.disjoint_left.mp hdisjAB hxA (hQB hxTQ)).elim
        · have hxU : x ∈ TailP ∪ P.toFinset ∪ Q.toFinset ∪ TailQ :=
            hU ▸ hunionAB ▸ Finset.mem_union_right A hxB
          simp only [Finset.mem_union] at hxU
          rcases hxU with ((hxTP | hxP) | hxQ) | hxTQ'
          · exact (Finset.disjoint_left.mp hdisjAB (hPA hxTP) hxB).elim
          · exact .inl hxP
          · exact .inr hxQ
          · exact (hxTQ hxTQ').elim
      · rintro (hxP | hxQ)
        · have hxU : x ∈ A ∪ B := hunionAB ▸ hU ▸ Finset.mem_union_left TailQ
            (Finset.mem_union_left Q.toFinset (Finset.mem_union_right TailP hxP))
          rcases Finset.mem_union.mp hxU with hxA | hxB
          · exact .inl ⟨hxA, Finset.disjoint_right.mp hTP hxP⟩
          · exact .inr ⟨hxB, Finset.disjoint_left.mp hPT hxP⟩
        · have hxU : x ∈ A ∪ B := hunionAB ▸ hU ▸ Finset.mem_union_left TailQ
            (Finset.mem_union_right _ hxQ)
          rcases Finset.mem_union.mp hxU with hxA | hxB
          · exact .inl ⟨hxA, Finset.disjoint_right.mp hTQ hxQ⟩
          · exact .inr ⟨hxB, Finset.disjoint_left.mp hQT hxQ⟩
    have hdic := monotoneLadder_prefix_dichotomy hPnd hQnd hP hQ hPQ hdisj' hunion' hA' hB'
      (Finset.mem_sdiff.mpr ⟨hpA, hp_not⟩) (Finset.mem_sdiff.mpr ⟨hqB, hq_not⟩)
      hnjP hnjQ hmono (by simp) (by simp)
    have hcompl₁ : ∀ {X Y : Finset V}, Disjoint X Y → X ∪ Y = U →
        X = TailP ∪ P.toFinset → Y = TailQ ∪ Q.toFinset := fun hXY hXYU hX ↦ by
      rw [← Finset.union_sdiff_cancel_left hXY, hXYU, hU, hX]
      ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨((hz | hz) | hz) | hz, hnot⟩
        · exact (hnot (.inl hz)).elim
        · exact (hnot (.inr hz)).elim
        · exact .inr hz
        · exact .inl hz
      · rintro (hz | hz)
        · exact ⟨.inr hz, fun h ↦ h.elim (Finset.disjoint_right.mp hTT hz)
            (Finset.disjoint_right.mp hPT hz)⟩
        · exact ⟨.inl (.inr hz), fun h ↦ h.elim (Finset.disjoint_right.mp hTQ hz)
            (Finset.disjoint_right.mp hPQ hz)⟩
    have hcompl₂ : ∀ {X Y : Finset V}, Disjoint X Y → X ∪ Y = U →
        Y = TailQ ∪ Q.toFinset → X = TailP ∪ P.toFinset := fun hXY hXYU hY ↦ by
      rw [← Finset.union_sdiff_cancel_right hXY, hXYU, hU, hY]
      ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨((hz | hz) | hz) | hz, hnot⟩
        · exact .inl hz
        · exact .inr hz
        · exact (hnot (.inr hz)).elim
        · exact (hnot (.inl hz)).elim
      · rintro (hz | hz)
        · exact ⟨.inl (.inl (.inl hz)), fun h ↦ h.elim (Finset.disjoint_left.mp hTT hz)
            (Finset.disjoint_left.mp hTQ hz)⟩
        · exact ⟨.inl (.inl (.inr hz)), fun h ↦ h.elim (Finset.disjoint_left.mp hPT hz)
            (Finset.disjoint_left.mp hPQ hz)⟩
    rcases hdic with hPall | hQall
    · have hAeq : A = TailP ∪ P.toFinset := (Finset.eq_of_subset_of_card_le
        (Finset.union_subset hPA fun x hx ↦
          (Finset.mem_sdiff.mp (hPall x (List.mem_toFinset.mp hx))).1)
        (by
          rw [Finset.card_union_of_disjoint hTP, List.toFinset_card_of_nodup hPnd, hmP, hcA])
        ).symm
      exact ⟨hAeq, hcompl₁ hdisjAB hunionAB hAeq⟩
    · have hBeq : B = TailQ ∪ Q.toFinset := (Finset.eq_of_subset_of_card_le
        (Finset.union_subset hQB fun x hx ↦
          (Finset.mem_sdiff.mp (hQall x (List.mem_toFinset.mp hx))).1)
        (by
          rw [Finset.card_union_of_disjoint hQT.symm, List.toFinset_card_of_nodup hQnd, hmQ, hcB])
        ).symm
      exact ⟨hcompl₂ hdisjAB hunionAB hBeq, hBeq⟩
  rcases tails_force_opposite_sides hTU₁ hTU₂ hdisj_pq hdisj hunion hC₁ hC₂ hcard₁ hcard₂
      hpU hqU hp_not hq_not hTailP hTailQ hltP hltQ hsum with
    ⟨hp₁, hq₂, hTP₁, hTQ₂⟩ | ⟨hp₂, hq₁, hTP₂, hTQ₁⟩
  · exact .inl (hsolve hdisj hunion hC₁ hC₂ hcard₁ hcard₂ hp₁ hq₂ hTP₁ hTQ₂)
  · have hres := hsolve hdisj.symm (Finset.union_comm C₁ C₂ ▸ hunion) hC₂ hC₁ hcard₂ hcard₁
      hp₂ hq₁ hTP₂ hTQ₁
    exact .inr ⟨hres.2, hres.1⟩

end MonotoneLadder

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private def mkPairPartition {n : ℕ} (parts : Finset (Finset (Fin n)))
    (hex : ∀ a : Fin n, ∃ t ∈ parts, a ∈ t)
    (huniq : ∀ a : Fin n, ∀ t₁ ∈ parts, ∀ t₂ ∈ parts, a ∈ t₁ → a ∈ t₂ → t₁ = t₂)
    (hbot : ∅ ∉ parts) : Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ let ⟨t, ht, hat⟩ := hex a
      ⟨t, ⟨ht, hat⟩, fun y ⟨hy, hay⟩ ↦ huniq a y hy t ht hay hat⟩)
    hbot

/-- On `cycleGraph 4`, the `2`-districting space is nontrivial (with `{0, 1}, {2, 3}` and
`{1, 2}, {3, 0}`). -/
theorem nontrivial_districting_cycleGraph_four :
    Nontrivial {P : Finpartition (Finset.univ : Finset (Fin 4)) //
      (cycleGraph 4).IsDistricting Finset.univ 2 P} := by
  let P₀ : Finpartition (Finset.univ : Finset (Fin 4)) := mkPairPartition
    {{0, 1}, {2, 3}} (by decide) (by decide) (by decide)
  let P₁ : Finpartition (Finset.univ : Finset (Fin 4)) := mkPairPartition
    {{1, 2}, {3, 0}} (by decide) (by decide) (by decide)
  have hP₀ : (cycleGraph 4).IsDistricting Finset.univ 2 P₀ := by
    rw [isDistricting_two_iff]
    intro D hD
    simp only [P₀, mkPairPartition, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨2, 3, by decide, rfl⟩
  have hP₁ : (cycleGraph 4).IsDistricting Finset.univ 2 P₁ := by
    rw [isDistricting_two_iff]
    intro D hD
    simp only [P₁, mkPairPartition, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact ⟨1, 2, by decide, rfl⟩
    · exact ⟨3, 0, by decide, rfl⟩
  have hne : (⟨P₀, hP₀⟩ : {P : Finpartition (Finset.univ : Finset (Fin 4)) //
      (cycleGraph 4).IsDistricting Finset.univ 2 P}) ≠ ⟨P₁, hP₁⟩ := by
    intro h
    have hmem : ({0, 1} : Finset (Fin 4)) ∈ P₁.parts := by
      have h0 : ({0, 1} : Finset (Fin 4)) ∈ P₀.parts := by simp [P₀, mkPairPartition]
      rwa [congrArg (fun X ↦ X.1.parts) h] at h0
    simp only [P₁, mkPairPartition, Finpartition.ofExistsUnique_parts] at hmem
    revert hmem; decide
  exact ⟨⟨⟨P₀, hP₀⟩, ⟨P₁, hP₁⟩, hne⟩⟩

/-- The `2`-districting ReCom metagraph on `cycleGraph 4` is connected and nontrivial. -/
theorem connected_reComMetagraph_cycleGraph_four :
    ((cycleGraph 4).reComMetagraph Finset.univ 2).Connected := by
  have : Nontrivial {P : Finpartition (Finset.univ : Finset (Fin 4)) //
      (cycleGraph 4).IsDistricting Finset.univ 2 P} := nontrivial_districting_cycleGraph_four
  exact connected_reComMetagraph_two_districts (by decide) inferInstance

/-- `pathGraph 4` realizes a monotone ladder with tails `{0}, {3}` and inner paths `[1], [2]`. -/
theorem isMonotoneLadder_pathGraph_four :
    (pathGraph 4).IsMonotoneLadder Finset.univ {0} {3} [1] [2] 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, List.cons_ne_nil 1 [], List.cons_ne_nil 2 [], ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide⟩
  · intro x hx y _ hy hadj
    fin_cases x <;> fin_cases y <;> revert hx hy hadj <;> decide
  · intro x hx y _ hy hadj
    fin_cases x <;> fin_cases y <;> revert hx hy hadj <;> decide
  · intro i j _; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl; simp
  · intro i j _; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl; simp
  · intro i₁ i₂ j₁ j₂ hi₁₂
    rcases Fin.eq_zero i₁ with rfl; rcases Fin.eq_zero i₂ with rfl
    exact absurd hi₁₂ (lt_irrefl _)

private lemma pair_eq_pair_cases {n : ℕ} {u v x y : Fin n} (hxy : x ≠ y)
    (h : ({u, v} : Finset (Fin n)) = {x, y}) : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hx : u = x ∨ v = x := by
    have hm : x ∈ ({u, v} : Finset (Fin n)) := h.symm ▸ Finset.mem_insert_self x {y}
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact .inl h1.symm
    · exact .inr (Finset.mem_singleton.mp h2).symm
  have hy : u = y ∨ v = y := by
    have hm : y ∈ ({u, v} : Finset (Fin n)) :=
      h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact .inl h1.symm
    · exact .inr (Finset.mem_singleton.mp h2).symm
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact (hxy rfl).elim

/-- The canonical pairing `{{0, 1}, {2, 3}}` is a locked `2`-districting of `pathGraph 4`. -/
theorem isLockedDistricting_pathGraph_four :
    ∃ P : {P : Finpartition (Finset.univ : Finset (Fin 4)) //
      (pathGraph 4).IsDistricting Finset.univ 2 P},
      (pathGraph 4).IsLockedDistricting Finset.univ 2 P := by
  let P₀ : Finpartition (Finset.univ : Finset (Fin 4)) := mkPairPartition
    {{0, 1}, {2, 3}} (by decide) (by decide) (by decide)
  have hP₀ : (pathGraph 4).IsDistricting Finset.univ 2 P₀ := by
    rw [isDistricting_two_iff]
    intro D hD
    simp only [P₀, mkPairPartition, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨2, 3, by decide, rfl⟩
  refine ⟨⟨P₀, hP₀⟩, ?_⟩
  rw [isLockedDistricting_iff_forall_not_adj]
  intro Q hadj
  obtain ⟨_, a, b, c, d, hab, hcd, hne, hac, hbd, _⟩ := reComMetagraph_two_adj_iff.mp hadj
  simp only [P₀, mkPairPartition, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
    Finset.mem_singleton] at hab hcd
  rcases hab with hab | hab <;> rcases hcd with hcd | hcd
  · exact hne (hab.trans hcd.symm)
  · rcases pair_eq_pair_cases (by decide) hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_eq_pair_cases (by decide) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert hac hbd <;> decide
  · rcases pair_eq_pair_cases (by decide) hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_eq_pair_cases (by decide) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert hac hbd <;> decide
  · exact hne (hab.trans hcd.symm)

private lemma no_cross_swap_cycle6 {a b c d : Fin 6}
    (hab : ({a, b} : Finset (Fin 6)) ∈ ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))))
    (hcd : ({c, d} : Finset (Fin 6)) ∈ ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))))
    (hne : ({a, b} : Finset (Fin 6)) ≠ {c, d})
    (hac : (cycleGraph 6).Adj a c) (hbd : (cycleGraph 6).Adj b d) : False := by
  rcases Finset.mem_insert.mp hab with hab | hab
  · rcases Finset.mem_insert.mp hcd with hcd | hcd
    · exact hne (hab.trans hcd.symm)
    · rcases Finset.mem_insert.mp hcd with hcd | hcd
      · rcases pair_eq_pair_cases (by decide) hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases pair_eq_pair_cases (by decide) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert hac hbd <;> decide
      · rw [Finset.mem_singleton] at hcd
        rcases pair_eq_pair_cases (by decide) hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases pair_eq_pair_cases (by decide) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert hac hbd <;> decide
  · rcases Finset.mem_insert.mp hab with hab | hab
    · rcases Finset.mem_insert.mp hcd with hcd | hcd
      · rcases pair_eq_pair_cases (by decide) hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases pair_eq_pair_cases (by decide) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert hac hbd <;> decide
      · rcases Finset.mem_insert.mp hcd with hcd | hcd
        · exact hne (hab.trans hcd.symm)
        · rw [Finset.mem_singleton] at hcd
          rcases pair_eq_pair_cases (by decide) hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases pair_eq_pair_cases (by decide) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            revert hac hbd <;> decide
    · rw [Finset.mem_singleton] at hab
      rcases Finset.mem_insert.mp hcd with hcd | hcd
      · rcases pair_eq_pair_cases (by decide) hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases pair_eq_pair_cases (by decide) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert hac hbd <;> decide
      · rcases Finset.mem_insert.mp hcd with hcd | hcd
        · rcases pair_eq_pair_cases (by decide) hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases pair_eq_pair_cases (by decide) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            revert hac hbd <;> decide
        · rw [Finset.mem_singleton] at hcd; exact hne (hab.trans hcd.symm)

/-- On `cycleGraph 6`, the pairing `{{0, 1}, {2, 3}, {4, 5}}` is locked while `{{1, 2}, {3, 4},
{5, 0}}` is a distinct `2`-districting, so `(cycleGraph 6).reComMetagraph Finset.univ 2` is not
connected. -/
theorem isLockedDistricting_cycleGraph_six :
    ∃ P : {P : Finpartition (Finset.univ : Finset (Fin 6)) //
      (cycleGraph 6).IsDistricting Finset.univ 2 P},
      (cycleGraph 6).IsLockedDistricting Finset.univ 2 P ∧
      ∃ Q, Q ≠ P := by
  let P₁ : Finpartition (Finset.univ : Finset (Fin 6)) := mkPairPartition
    {{0, 1}, {2, 3}, {4, 5}} (by decide) (by decide) (by decide)
  let P₂ : Finpartition (Finset.univ : Finset (Fin 6)) := mkPairPartition
    {{1, 2}, {3, 4}, {5, 0}} (by decide) (by decide) (by decide)
  have hP₁ : (cycleGraph 6).IsDistricting Finset.univ 2 P₁ := by
    rw [isDistricting_two_iff]
    intro D hD
    simp only [P₁, mkPairPartition, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨2, 3, by decide, rfl⟩
    · exact ⟨4, 5, by decide, rfl⟩
  have hP₂ : (cycleGraph 6).IsDistricting Finset.univ 2 P₂ := by
    rw [isDistricting_two_iff]
    intro D hD
    simp only [P₂, mkPairPartition, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact ⟨1, 2, by decide, rfl⟩
    · exact ⟨3, 4, by decide, rfl⟩
    · exact ⟨5, 0, by decide, rfl⟩
  have hlock : (cycleGraph 6).IsLockedDistricting Finset.univ 2 ⟨P₁, hP₁⟩ := by
    rw [isLockedDistricting_iff_forall_not_adj]
    intro Q hadj
    obtain ⟨_, a, b, c, d, hab, hcd, hne, hac, hbd, _⟩ := reComMetagraph_two_adj_iff.mp hadj
    simp only [P₁, mkPairPartition, Finpartition.ofExistsUnique_parts] at hab hcd
    exact no_cross_swap_cycle6 hab hcd hne hac hbd
  have hne : (⟨P₂, hP₂⟩ : {P : Finpartition (Finset.univ : Finset (Fin 6)) //
      (cycleGraph 6).IsDistricting Finset.univ 2 P}) ≠ ⟨P₁, hP₁⟩ := by
    intro h
    have hmem : ({1, 2} : Finset (Fin 6)) ∈ P₁.parts := by
      have h0 : ({1, 2} : Finset (Fin 6)) ∈ P₂.parts := by simp [P₂, mkPairPartition]
      rwa [congrArg (fun X ↦ X.1.parts) h] at h0
    simp only [P₁, mkPairPartition, Finpartition.ofExistsUnique_parts] at hmem
    revert hmem; decide
  exact ⟨⟨P₁, hP₁⟩, hlock, ⟨P₂, hP₂⟩, hne⟩

/-- The `2`-districting ReCom metagraph on `cycleGraph 6` is disconnected. -/
theorem not_connected_reComMetagraph_cycleGraph_six :
    ¬ ((cycleGraph 6).reComMetagraph Finset.univ 2).Connected := by
  obtain ⟨P, hlock, hne⟩ := isLockedDistricting_cycleGraph_six
  exact hlock.not_connected hne

/-- A `6`-vertex non-tree monotone ladder graph: a `4`-cycle `{1, 2, 3, 4}` (with diagonal
`{1, 3}`) together with two pendant tails `{0} ~ {1}` and `{5} ~ {4}`. -/
def bowtieLadderGraph : SimpleGraph (Fin 6) where
  Adj x y :=
    ((x == 0 && y == 1) || (x == 1 && y == 0) ||
     (x == 1 && y == 2) || (x == 2 && y == 1) ||
     (x == 1 && y == 4) || (x == 4 && y == 1) ||
     (x == 1 && y == 3) || (x == 3 && y == 1) ||
     (x == 2 && y == 3) || (x == 3 && y == 2) ||
     (x == 4 && y == 3) || (x == 3 && y == 4) ||
     (x == 4 && y == 5) || (x == 5 && y == 4)) = true
  symm := ⟨fun x y h ↦ (by decide : ∀ a b : Fin 6,
    ((a == 0 && b == 1) || (a == 1 && b == 0) ||
     (a == 1 && b == 2) || (a == 2 && b == 1) ||
     (a == 1 && b == 4) || (a == 4 && b == 1) ||
     (a == 1 && b == 3) || (a == 3 && b == 1) ||
     (a == 2 && b == 3) || (a == 3 && b == 2) ||
     (a == 4 && b == 3) || (a == 3 && b == 4) ||
     (a == 4 && b == 5) || (a == 5 && b == 4)) = true →
    ((b == 0 && a == 1) || (b == 1 && a == 0) ||
     (b == 1 && a == 2) || (b == 2 && a == 1) ||
     (b == 1 && a == 4) || (b == 4 && a == 1) ||
     (b == 1 && a == 3) || (b == 3 && a == 1) ||
     (b == 2 && a == 3) || (b == 3 && a == 2) ||
     (b == 4 && a == 3) || (b == 3 && a == 4) ||
     (b == 4 && a == 5) || (b == 5 && a == 4)) = true) x y h⟩
  loopless := ⟨fun x h ↦ (by decide : ∀ a : Fin 6,
    ((a == 0 && a == 1) || (a == 1 && a == 0) ||
     (a == 1 && a == 2) || (a == 2 && a == 1) ||
     (a == 1 && a == 4) || (a == 4 && a == 1) ||
     (a == 1 && a == 3) || (a == 3 && a == 1) ||
     (a == 2 && a == 3) || (a == 3 && a == 2) ||
     (a == 4 && a == 3) || (a == 3 && a == 4) ||
     (a == 4 && a == 5) || (a == 5 && a == 4)) ≠ true) x h⟩

instance : DecidableRel bowtieLadderGraph.Adj := fun x y ↦
  inferInstanceAs (Decidable ((((x == 0 && y == 1) || (x == 1 && y == 0) ||
     (x == 1 && y == 2) || (x == 2 && y == 1) ||
     (x == 1 && y == 4) || (x == 4 && y == 1) ||
     (x == 1 && y == 3) || (x == 3 && y == 1) ||
     (x == 2 && y == 3) || (x == 3 && y == 2) ||
     (x == 4 && y == 3) || (x == 3 && y == 4) ||
     (x == 4 && y == 5) || (x == 5 && y == 4)) = true)))

/-- Definitional characterization of adjacency in `SimpleGraph.bowtieLadderGraph`. -/
theorem bowtieLadderGraph_def (x y : Fin 6) :
    bowtieLadderGraph.Adj x y =
      (((x == 0 && y == 1) || (x == 1 && y == 0) ||
        (x == 1 && y == 2) || (x == 2 && y == 1) ||
        (x == 1 && y == 4) || (x == 4 && y == 1) ||
        (x == 1 && y == 3) || (x == 3 && y == 1) ||
        (x == 2 && y == 3) || (x == 3 && y == 2) ||
        (x == 4 && y == 3) || (x == 3 && y == 4) ||
        (x == 4 && y == 5) || (x == 5 && y == 4)) = true) := rfl

@[simp, grind =]
theorem bowtieLadderGraph_adj {x y : Fin 6} :
    bowtieLadderGraph.Adj x y ↔
      ((x == 0 && y == 1) || (x == 1 && y == 0) ||
       (x == 1 && y == 2) || (x == 2 && y == 1) ||
       (x == 1 && y == 4) || (x == 4 && y == 1) ||
       (x == 1 && y == 3) || (x == 3 && y == 1) ||
       (x == 2 && y == 3) || (x == 3 && y == 2) ||
       (x == 4 && y == 3) || (x == 3 && y == 4) ||
       (x == 4 && y == 5) || (x == 5 && y == 4)) = true :=
  Iff.rfl

/-- `SimpleGraph.bowtieLadderGraph` realizes a monotone ladder of block size `3` with tails
`{0}, {5}` and paths `[1, 2], [4, 3]`. -/
theorem isMonotoneLadder_bowtieLadderGraph :
    bowtieLadderGraph.IsMonotoneLadder Finset.univ {0} {5} [1, 2] [4, 3] 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, List.cons_ne_nil 1 [2], List.cons_ne_nil 4 [3], ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide⟩
  · exact (by decide : ∀ x ∈ ({0} : Finset (Fin 6)), ∀ y ∈ (Finset.univ : Finset (Fin 6)),
      y ∉ ({0} : Finset (Fin 6)) → bowtieLadderGraph.Adj x y → y = 1)
  · exact (by decide : ∀ x ∈ ({5} : Finset (Fin 6)), ∀ y ∈ (Finset.univ : Finset (Fin 6)),
      y ∉ ({5} : Finset (Fin 6)) → bowtieLadderGraph.Adj x y → y = 4)
  · intro i j _; fin_cases i <;> fin_cases j <;> decide
  · intro i j _; fin_cases i <;> fin_cases j <;> decide
  · exact (by decide : ∀ i₁ i₂ : Fin [1, 2].length, ∀ j₁ j₂ : Fin [4, 3].length,
      i₁ < i₂ → bowtieLadderGraph.Adj [1, 2][i₁] [4, 3][j₁] →
      bowtieLadderGraph.Adj [1, 2][i₂] [4, 3][j₂] → j₁ ≤ j₂)

/-- By the Monotone Ladder Lock Theorem, `SimpleGraph.bowtieLadderGraph` has a unique balanced
connected `2`-partition of size `3`, namely `{{0, 1, 2}, {5, 4, 3}}`. -/
theorem bowtieLadderGraph_unique_balanced_partition {C₁ C₂ : Finset (Fin 6)}
    (hdisj : Disjoint C₁ C₂) (hunion : C₁ ∪ C₂ = Finset.univ)
    (hC₁ : (bowtieLadderGraph.induce (C₁ : Set (Fin 6))).Connected)
    (hC₂ : (bowtieLadderGraph.induce (C₂ : Set (Fin 6))).Connected)
    (hcard₁ : C₁.card = 3) (hcard₂ : C₂.card = 3) :
    (C₁ = {0, 1, 2} ∧ C₂ = {5, 4, 3}) ∨ (C₁ = {5, 4, 3} ∧ C₂ = {0, 1, 2}) := by
  have hres := isMonotoneLadder_bowtieLadderGraph.unique_balanced_partition hdisj hunion hC₁ hC₂
    hcard₁ hcard₂
  have h1 : ({0} : Finset (Fin 6)) ∪ ([1, 2] : List (Fin 6)).toFinset = {0, 1, 2} := by decide
  have h2 : ({5} : Finset (Fin 6)) ∪ ([4, 3] : List (Fin 6)).toFinset = {5, 4, 3} := by decide
  rwa [h1, h2] at hres

end Witnesses

end SimpleGraph
