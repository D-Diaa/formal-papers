module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.OneEndedStructure
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Three-Vertex-Connectivity of One-Ended Vertex-Transitive Graphs

This module proves that every locally finite, vertex-transitive, one-ended simple graph is
$3$-vertex-connected via Watkins' atom argument (`isVertexConnected_two_of_isOneEnded` and
`isVertexConnected_three_of_isOneEnded`).

## Main declarations

* `SimpleGraph.exists_finite_component_of_not_preconnected`
* `SimpleGraph.not_isVertexConnected_two_of_regular_two`
* `SimpleGraph.isVertexConnected_two_of_isOneEnded`
* `SimpleGraph.isVertexConnected_three_of_isOneEnded`
-/

@[expose] public section

namespace SimpleGraph

universe u

section ThreeConnectivity

variable {V : Type u}

/-- In a one-ended locally finite graph, if deleting a finite set `S` disconnects `G`, then `G - S`
has a finite nonempty component. -/
theorem exists_finite_component_of_not_preconnected {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {S : Set V} (hS : S.Finite)
    (hnot : ¬ (G.induce Sᶜ).Preconnected) :
    ∃ C : G.ComponentCompl S, (C : Set V).Finite ∧ (C : Set V).Nonempty := by
  classical
  have hconn_U : (G.induce (uniqueInfiniteComp G h1 S hS)).Connected :=
    uniqueInfiniteComp_connected h1 hS
  obtain ⟨u, huU⟩ := (uniqueInfiniteComp_infinite h1 hS).nonempty
  by_contra hno
  push Not at hno
  apply hnot
  rintro ⟨x, hxS⟩ ⟨y, hyS⟩
  have hmemU : ∀ (z : V) (hzS : z ∉ S), z ∈ uniqueInfiniteComp G h1 S hS := fun z hzS ↦ by
    let C : G.ComponentCompl S := G.componentComplMk hzS
    have hC_ne : (C : Set V).Nonempty := ⟨z, G.componentComplMk_mem hzS⟩
    have hC_inf : (C : Set V).Infinite := fun hfin ↦ hC_ne.ne_empty (hno C hfin)
    have hCU := componentCompl_eq_uniqueInfiniteComp_of_infinite h1 hS C hC_inf
    exact hCU ▸ G.componentComplMk_mem hzS
  have hxU := hmemU x hxS
  have hyU := hmemU y hyS
  exact ConnectedComponent.exact (hxU.2.trans hyU.2.symm)

/-- In a connected locally finite infinite graph, a $2$-regular graph cannot be
$2$-vertex-connected. -/
theorem not_isVertexConnected_two_of_regular_two {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) [Infinite V] (hreg : ∀ v, G.degree v = 2) :
    ¬ G.IsVertexConnected 2 := by
  classical
  intro h2
  obtain ⟨v₀⟩ := hconn.nonempty
  have hcard2 : (G.neighborFinset v₀).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, hreg v₀]
  obtain ⟨u₁, u₂, hne, hset⟩ := Finset.card_eq_two.mp hcard2
  have hu₁ : G.Adj v₀ u₁ := (mem_neighborFinset G v₀ u₁).mp (by rw [hset]; simp)
  have hu₂ : G.Adj v₀ u₂ := (mem_neighborFinset G v₀ u₂).mp (by rw [hset]; simp)
  have hpre2 := (isVertexConnected_iff.mp h2).2 (by simp : ({v₀} : Set V).encard < 2)
  have hreach := hpre2 ⟨u₁, hu₁.ne.symm⟩ ⟨u₂, hu₂.ne.symm⟩
  obtain ⟨p⟩ := hreach
  let q := p.bypass
  have hq_path : q.IsPath := p.bypass_isPath
  let C : Set V := insert v₀ {x | ∃ y ∈ q.support, y.1 = x}
  have hC_fin : C.Finite := (q.support.finite_toSet.image Subtype.val).insert v₀
  -- Every vertex in `C` has at least 2 distinct neighbors in `C`, hence all neighbors lie in `C`.
  have hC_closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := by
    intro x hx
    have htwo : ∃ a b : V, a ≠ b ∧ a ∈ C ∧ b ∈ C ∧ G.Adj x a ∧ G.Adj x b := by
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨z, hz, rfl⟩
      · exact ⟨u₁, u₂, hne, .inr ⟨⟨u₁, hu₁.ne.symm⟩, Walk.start_mem_support q, rfl⟩,
          .inr ⟨⟨u₂, hu₂.ne.symm⟩, Walk.end_mem_support q, rfl⟩, hu₁, hu₂⟩
      · let ι : G.induce ({v₀} : Set V)ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
        let qG : G.Walk u₁ u₂ := q.map ι
        have hqG_path : qG.IsPath := hq_path.map Subtype.val_injective
        have hzG : z.1 ∈ qG.support := by
          dsimp only [qG]
          rw [Walk.support_map]
          exact List.mem_map_of_mem hz
        have hidx : ∃ i : ℕ, ∃ hi : i ≤ qG.length, qG.getVert i = z.1 := by
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hzG
          rw [Walk.length_support] at hi
          refine ⟨i, Nat.lt_succ_iff.mp hi, ?_⟩
          rw [Walk.getVert_eq_support_getElem qG (Nat.lt_succ_iff.mp hi)]
          exact heq
        obtain ⟨i, hi, hzi⟩ := hidx
        rw [← hzi]
        have hget_mem : ∀ j ≤ qG.length, qG.getVert j ∈ C := fun j _ ↦ by
          have hj : qG.getVert j ∈ (q.map ι).support := Walk.getVert_mem_support qG j
          rw [Walk.support_map] at hj
          obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hj
          exact .inr ⟨w, hw, hweq⟩
        have hqG_pos : 0 < qG.length := by
          cases qG with
          | nil => exact absurd rfl hne
          | cons _ _ => simp
        by_cases hi0 : i = 0
        · subst hi0
          refine ⟨v₀, qG.getVert 1, ?_, Set.mem_insert _ _, hget_mem 1 hqG_pos, ?_, ?_⟩
          · intro heq
            have h1 : qG.getVert 1 ∈ (q.map ι).support := Walk.getVert_mem_support qG 1
            rw [← heq, Walk.support_map] at h1
            obtain ⟨w, -, hw⟩ := List.mem_map.mp h1
            exact w.2 (Set.mem_singleton_iff.mpr hw)
          · simpa using hu₁.symm
          · exact qG.adj_getVert_succ hqG_pos
        · by_cases hil : i = qG.length
          · subst hil
            refine ⟨v₀, qG.getVert (qG.length - 1), ?_, Set.mem_insert _ _,
              hget_mem _ (Nat.sub_le _ _), ?_, ?_⟩
            · intro heq
              have h1 : qG.getVert (qG.length - 1) ∈ (q.map ι).support :=
                Walk.getVert_mem_support qG (qG.length - 1)
              rw [← heq, Walk.support_map] at h1
              obtain ⟨w, -, hw⟩ := List.mem_map.mp h1
              exact w.2 (Set.mem_singleton_iff.mpr hw)
            · simpa using hu₂.symm
            · have hsub : qG.length - 1 + 1 = qG.length := by omega
              simpa [hsub] using (qG.adj_getVert_succ (by omega : qG.length - 1 < qG.length)).symm
          · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
            have hi_lt : i < qG.length := lt_of_le_of_ne hi hil
            refine ⟨qG.getVert (i - 1), qG.getVert (i + 1), ?_,
              hget_mem (i - 1) (by omega), hget_mem (i + 1) (by omega), ?_,
              qG.adj_getVert_succ hi_lt⟩
            · intro heq
              have hnodup := hqG_path.support_nodup
              rw [Walk.getVert_eq_support_getElem qG (by omega),
                Walk.getVert_eq_support_getElem qG (by omega)] at heq
              have := (List.Nodup.getElem_inj_iff hnodup).mp heq
              omega
            · have hsub : i - 1 + 1 = i := by omega
              simpa [hsub] using (qG.adj_getVert_succ (by omega : i - 1 < qG.length)).symm
    obtain ⟨a, b, hab, haC, hbC, hxa, hxb⟩ := htwo
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset x := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl <;> assumption
    have heq : ({a, b} : Finset V) = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [G.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hab])
    intro y hxy
    have hy : y ∈ ({a, b} : Finset V) := heq ▸ (mem_neighborFinset G x y).mpr hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hC_univ : C = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨p⟩ := hconn.preconnected v₀ x
    suffices ∀ {a b : V} (w : G.Walk a b), a ∈ C → b ∈ C from this p (Set.mem_insert v₀ _)
    intro a b w
    induction w with
    | nil => exact id
    | cons h _ ih => intro ha; exact ih (hC_closed _ ha _ h)
  exact Set.infinite_univ (hC_univ ▸ hC_fin)

/-- Every locally finite, vertex-transitive, one-ended simple graph is $2$-vertex-connected. -/
theorem isVertexConnected_two_of_isOneEnded {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded) : G.IsVertexConnected 2 := by
  classical
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  let _ : Infinite V := infinite_of_isOneEnded h1
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_top_of_infinite]; exact le_top, fun S hS ↦ ?_⟩
  by_contra hnot
  have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (hS.trans (ENat.natCast_lt_top 2))
  have hS_card : S.ncard < 2 := by
    rw [← ENat.natCast_lt_natCast, hS_fin.cast_ncard_eq]; exact hS
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    apply hnot
    rintro ⟨x, _⟩ ⟨y, _⟩
    obtain ⟨p⟩ := hconn.preconnected x y
    exact ⟨p.induce _ fun _ _ ↦ Set.notMem_empty _⟩
  have hS_eq1 : S.ncard = 1 := by
    have hpos : 0 < S.ncard := (Set.ncard_pos hS_fin).mpr hS_ne
    omega
  -- Choose a cut vertex `s₀` and finite component `A` of `G - {s₀}` minimizing `A.ncard`.
  let P : ℕ → Prop := fun m ↦ ∃ (s : V) (C : G.ComponentCompl ({s} : Set V)),
    (C : Set V).Finite ∧ (C : Set V).Nonempty ∧ (C : Set V).ncard = m
  have hexP : ∃ m, P m := by
    obtain ⟨s, rfl⟩ := Set.ncard_eq_one.mp hS_eq1
    obtain ⟨C, hCfin, hCne⟩ := exists_finite_component_of_not_preconnected h1 hS_fin hnot
    exact ⟨(C : Set V).ncard, s, C, hCfin, hCne, rfl⟩
  let m₀ := Nat.find hexP
  obtain ⟨s₀, C₀, hC₀_fin, hC₀_ne, hC₀_card⟩ := Nat.find_spec hexP
  let A : Set V := (C₀ : Set V)
  have hA_card : A.ncard = m₀ := hC₀_card
  obtain ⟨a, haA⟩ := hC₀_ne
  obtain ⟨e, he⟩ := hvt s₀ a
  -- Transport `C₀` along `e` to a finite component `B` of `G - {a}` of the same size `m₀`.
  let B : Set V := e '' A
  have hB_fin : B.Finite := hC₀_fin.image e
  have hB_card : B.ncard = m₀ := by
    rw [Set.ncard_image_of_injective _ e.injective]; exact hA_card
  have hB_disj_a : a ∉ B := by
    rintro ⟨x, hxA, hxa⟩
    have hxs : x = s₀ := e.injective (hxa.trans he.symm)
    exact hxA.1 (Set.mem_singleton_iff.mpr hxs)
  -- Every edge out of `B` lands in `{a}`, and `B` has a neighbor at `a` (since `G` is connected).
  have hB_closed : ∀ b ∈ B, ∀ y, G.Adj b y → y ∈ B ∨ y = a := by
    rintro _ ⟨x, hxA, rfl⟩ y hxy
    have h1' : G.Adj x (e.symm y) := by simpa using e.symm.map_rel_iff.mpr hxy
    by_cases hy : e.symm y = s₀
    · right; rw [← e.apply_symm_apply y, hy, he]
    · left; refine ⟨e.symm y, mem_componentCompl_of_adj hxA hy h1', e.apply_symm_apply y⟩
  have hB_conn : (G.induce B).Connected := by
    have hA_conn := connected_induce_componentCompl C₀
    let mapB : G.induce A →g G.induce B :=
      { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
        map_rel' := fun {x y} h ↦ e.map_rel_iff.mpr h }
    refine (connected_iff _).mpr ⟨fun ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ ↦ ?_,
      let ⟨⟨x, hx⟩⟩ := hA_conn.nonempty; ⟨⟨e x, x, hx, rfl⟩⟩⟩
    obtain ⟨p⟩ := hA_conn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨p.map mapB⟩
  have hB_adj_a : ∃ b ∈ B, G.Adj b a := by
    have hb₀ : e a ∈ B := ⟨a, haA, rfl⟩
    obtain ⟨p⟩ := hconn.preconnected (e a) a
    suffices ∀ {u v : V} (q : G.Walk u v), u ∈ B → v = a → ∃ b ∈ B, G.Adj b a from
      this p hb₀ rfl
    intro u v q
    induction q with
    | nil => intro hu h; exact (hB_disj_a (h ▸ hu)).elim
    | @cons u x v hux tail ih =>
      intro hu hv
      rcases hB_closed u hu x hux with hxB | rfl
      · exact ih hxB hv
      · exact ⟨u, hu, hux⟩
  -- `s₀ ∉ B`: otherwise the infinite component `U` of `G - {s₀}` (avoiding `a`) lies inside `B`.
  have hs₀_notB : s₀ ∉ B := by
    intro hs₀B
    let U := uniqueInfiniteComp G h1 {s₀} (Set.finite_singleton s₀)
    have ha_notU : a ∉ U := by
      intro haU
      have hCU : (C₀ : Set V) = U := by
        ext z; exact ⟨fun hz ↦ ⟨hz.1, hz.2.trans (haA.2.symm.trans haU.2)⟩,
          fun hz ↦ ⟨hz.1, hz.2.trans (haU.2.symm.trans haA.2)⟩⟩
      exact (uniqueInfiniteComp_infinite h1 (Set.finite_singleton s₀))
        (show U.Finite from hCU ▸ hC₀_fin)
    have hex_u : ∃ u ∈ U, G.Adj s₀ u := by
      obtain ⟨u₀, hu₀⟩ := (uniqueInfiniteComp_infinite h1 (Set.finite_singleton s₀)).nonempty
      obtain ⟨p⟩ := hconn.preconnected u₀ s₀
      suffices ∀ {x y : V} (q : G.Walk x y), x ∈ U → y = s₀ → ∃ u ∈ U, G.Adj s₀ u from
        this p hu₀ rfl
      intro x y q
      induction q with
      | nil => intro hx h; exact (hx.1 (Set.mem_singleton_iff.mpr h)).elim
      | @cons x z y hxz tail ih =>
        intro hx hy
        by_cases hzs : z = s₀
        · exact ⟨x, hx, hzs ▸ hxz.symm⟩
        · exact ih (mem_componentCompl_of_adj hx hzs hxz) hy
    obtain ⟨u₁, hu₁U, hs₀u₁⟩ := hex_u
    have hu₁B : u₁ ∈ B := (hB_closed s₀ hs₀B u₁ hs₀u₁).resolve_right fun h ↦ ha_notU (h ▸ hu₁U)
    have hUB : U ⊆ B := by
      intro x hxU
      obtain ⟨p⟩ := (uniqueInfiniteComp_connected h1 (Set.finite_singleton s₀)).preconnected
        ⟨u₁, hu₁U⟩ ⟨x, hxU⟩
      suffices ∀ {y z : U} (q : (G.induce U).Walk y z), y.1 ∈ B → z.1 ∈ B from this p hu₁B
      intro y z q
      induction q with
      | nil => exact id
      | @cons y w z hyw tail ih =>
        intro hyB
        exact ih ((hB_closed y.1 hyB w.1 hyw).resolve_right fun h ↦ ha_notU (h ▸ w.2))
    exact (uniqueInfiniteComp_infinite h1 (Set.finite_singleton s₀)) (hB_fin.subset hUB)
  -- `B` avoids `s₀`, is connected, and meets `a ∈ A`, so `B ⊆ A \ {a}`, contradicting `|B|=|A|`.
  obtain ⟨b₁, hb₁B, hb₁a⟩ := hB_adj_a
  have hb₁A : b₁ ∈ A := mem_componentCompl_of_adj haA
    (fun h ↦ hs₀_notB (Set.mem_singleton_iff.mp h ▸ hb₁B)) hb₁a.symm
  have hB_sub : B ⊆ A \ {a} := by
    intro x hxB
    refine ⟨?_, fun h ↦ hB_disj_a (Set.mem_singleton_iff.mp h ▸ hxB)⟩
    obtain ⟨p⟩ := hB_conn.preconnected ⟨b₁, hb₁B⟩ ⟨x, hxB⟩
    suffices ∀ {y z : B} (q : (G.induce B).Walk y z), y.1 ∈ A → z.1 ∈ A from this p hb₁A
    intro y z q
    induction q with
    | nil => exact id
    | @cons y w z hyw tail ih =>
      intro hyA
      exact ih (mem_componentCompl_of_adj hyA
        (fun h ↦ hs₀_notB (Set.mem_singleton_iff.mp h ▸ w.2)) hyw)
  have hlt : B.ncard < A.ncard := by
    have h1' := Set.ncard_le_ncard hB_sub (hC₀_fin.sdiff)
    have h2' : (A \ {a}).ncard + 1 = A.ncard := by
      have h := Set.ncard_insert_of_notMem (a := a) (s := A \ {a}) (by simp) (hC₀_fin.sdiff)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem haA] at h
      exact h.symm
    omega
  omega

/-- Auxiliary: if `G` is $2$-vertex-connected, finite `C` has `N_G(C) ⊆ S` with `S.ncard ≤ 2`, and
`C` is disjoint from `S`, then `S.ncard = 2` and `m₀ ≤ C.ncard`. -/
private lemma card_ge_of_boundary_le_two {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (h1 : G.IsOneEnded) {m₀ : ℕ}
    (hmin : ∀ (S : Set V) (_ : S.Finite), S.ncard = 2 →
      ∀ (C : G.ComponentCompl S), (C : Set V).Finite → (C : Set V).Nonempty →
        m₀ ≤ (C : Set V).ncard)
    {C S : Set V} (hC_fin : C.Finite) (hC_ne : C.Nonempty) (hS_fin : S.Finite)
    (hS_card : S.ncard ≤ 2) (hdisj : Disjoint C S)
    (hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S) :
    S.ncard = 2 ∧ m₀ ≤ C.ncard := by
  classical
  let _ : Infinite V := infinite_of_isOneEnded h1
  obtain ⟨x₀, hx₀C⟩ := hC_ne
  have hx₀S : x₀ ∉ S := Set.disjoint_left.mp hdisj hx₀C
  let K : G.ComponentCompl S := G.componentComplMk hx₀S
  have hK_sub : (K : Set V) ⊆ C := by
    intro y hyK
    obtain ⟨p⟩ := ConnectedComponent.exact hyK.2
    suffices ∀ {a b : (Sᶜ : Set V)} (q : (G.induce Sᶜ).Walk a b), b.1 ∈ C → a.1 ∈ C from
      this p hx₀C
    intro a b q
    induction q with
    | nil => exact id
    | @cons u v z huv tail ih =>
      intro hzC
      have hvC := ih hzC
      exact (hclosed v.1 hvC u.1 huv.symm).resolve_right u.2
  have hK_fin : (K : Set V).Finite := hC_fin.subset hK_sub
  have hS_eq2 : S.ncard = 2 := by
    by_contra hne2
    have hlt2 : S.encard < 2 := by
      rw [← hS_fin.cast_ncard_eq]; exact_mod_cast (by omega : S.ncard < 2)
    obtain ⟨u, hu⟩ := (Set.infinite_univ.sdiff (hC_fin.union hS_fin)).nonempty
    have huS : u ∉ S := fun h ↦ hu.2 (.inr h)
    have huC : u ∉ C := fun h ↦ hu.2 (.inl h)
    have hreach := (isVertexConnected_iff.mp h2).2 hlt2 ⟨u, huS⟩ ⟨x₀, hx₀S⟩
    have huK : u ∈ (K : Set V) := ⟨huS, ConnectedComponent.sound hreach⟩
    exact huC (hK_sub huK)
  exact ⟨hS_eq2, (hmin S hS_fin hS_eq2 K hK_fin ⟨x₀, G.componentComplMk_mem hx₀S⟩).trans
    (Set.ncard_le_ncard hK_sub hC_fin)⟩

/-- **3-Vertex-Connectivity**: every locally finite, vertex-transitive, one-ended simple graph is
$3$-vertex-connected. -/
theorem isVertexConnected_three_of_isOneEnded {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded) : G.IsVertexConnected 3 := by
  classical
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_isOneEnded hvt h1
  let _ : Infinite V := infinite_of_isOneEnded h1
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_top_of_infinite]; exact le_top, fun S₀ hS₀ ↦ ?_⟩
  by_contra hnot
  have hS₀_fin : S₀.Finite := Set.encard_lt_top_iff.mp (hS₀.trans (ENat.natCast_lt_top 3))
  have hS₀_card : S₀.ncard = 2 := by
    have hlt3 : S₀.ncard < 3 := by
      rw [← ENat.natCast_lt_natCast, hS₀_fin.cast_ncard_eq]; exact hS₀
    by_contra hne2
    have hlt2 : S₀.encard < 2 := by
      rw [← hS₀_fin.cast_ncard_eq]; exact_mod_cast (by omega : S₀.ncard < 2)
    exact hnot ((isVertexConnected_iff.mp h2).2 hlt2)
  -- Pick a 2-cut `S` and finite nonempty component `A` of `G - S` minimizing `A.ncard`.
  let P : ℕ → Prop := fun m ↦ ∃ (S : Set V) (_ : S.Finite), S.ncard = 2 ∧
    ∃ (C : G.ComponentCompl S), (C : Set V).Finite ∧ (C : Set V).Nonempty ∧ (C : Set V).ncard = m
  have hexP : ∃ m, P m := by
    obtain ⟨C, hCfin, hCne⟩ := exists_finite_component_of_not_preconnected h1 hS₀_fin hnot
    exact ⟨(C : Set V).ncard, S₀, hS₀_fin, hS₀_card, C, hCfin, hCne, rfl⟩
  let m₀ := Nat.find hexP
  have hmin : ∀ (S : Set V) (hS : S.Finite), S.ncard = 2 →
      ∀ (C : G.ComponentCompl S), (C : Set V).Finite → (C : Set V).Nonempty →
        m₀ ≤ (C : Set V).ncard := fun S hS hSc C hCf hCn ↦
    Nat.find_min' hexP ⟨S, hS, hSc, C, hCf, hCn, rfl⟩
  obtain ⟨S, hS_fin, hS_card, C₀, hA_fin, hA_ne, hC₀_card⟩ := Nat.find_spec hexP
  let A : Set V := (C₀ : Set V)
  have hA_card : A.ncard = m₀ := hC₀_card
  have hA_fin' : A.Finite := hA_fin
  have hA_ne' : A.Nonempty := hA_ne
  have hA_disj_S : Disjoint A S := by
    rw [Set.disjoint_left]; intro x hxA hxS; exact hxA.1 hxS
  have hA_closed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S := fun x hx y hxy ↦
    if hyS : y ∈ S then .inr hyS else .inl (mem_componentCompl_of_adj hx hyS hxy)
  -- Every `s ∈ S` has a neighbor in `A` and a neighbor in `Abar := (A ∪ S)ᶜ`.
  let Abar : Set V := (A ∪ S)ᶜ
  have hS_adj_Abar : ∀ s ∈ S, ∃ z ∈ Abar, G.Adj s z := by
    intro s hs
    by_contra hno
    push Not at hno
    let S' := S \ {s}
    have hS'_card : S'.ncard = 1 := by
      have h := Set.ncard_insert_of_notMem (a := s) (s := S') (fun h ↦ h.2 rfl) (hS_fin.sdiff)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs] at h
      omega
    have hS'_lt2 : S'.encard < 2 := by
      rw [← hS_fin.sdiff.cast_ncard_eq, hS'_card]; norm_num
    obtain ⟨z, hz⟩ := (Set.infinite_univ.sdiff (hA_fin'.union hS_fin)).nonempty
    have hzS' : z ∉ S' := fun h ↦ hz.2 (.inr h.1)
    have hsS' : s ∉ S' := fun h ↦ h.2 rfl
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hS'_lt2 ⟨s, hsS'⟩ ⟨z, hzS'⟩
    suffices ∀ {u v : (S'ᶜ : Set V)} (q : (G.induce S'ᶜ).Walk u v),
        u.1 ∈ A ∪ {s} → v.1 ∈ A ∪ {s} from by
      rcases this p (.inr rfl) with hzA | hzs
      · exact hz.2 (.inl hzA)
      · exact hz.2 (.inr ((show z = s from Set.mem_singleton_iff.mp hzs) ▸ hs))
    intro u v q
    induction q with
    | nil => exact id
    | @cons u w v huw tail ih =>
      intro hu
      apply ih
      rcases hu with huA | hus
      · rcases hA_closed u.1 huA w.1 huw with hwA | hwS
        · exact .inl hwA
        · by_cases hws : w.1 = s
          · exact .inr hws
          · exact (w.2 ⟨hwS, hws⟩).elim
      · have hus' : u.1 = s := hus
        by_cases hwA : w.1 ∈ A
        · exact .inl hwA
        · by_cases hwS : w.1 ∈ S
          · by_cases hws : w.1 = s
            · exact .inr hws
            · exact (w.2 ⟨hwS, hws⟩).elim
          · exact (hno w.1 (fun h ↦ h.elim hwA hwS) (hus' ▸ huw)).elim
  have hS_adj_A : ∀ s ∈ S, ∃ x ∈ A, G.Adj s x := by
    intro s hs
    by_contra hno
    push Not at hno
    let S' := S \ {s}
    have hS'_card : S'.ncard = 1 := by
      have h := Set.ncard_insert_of_notMem (a := s) (s := S') (fun h ↦ h.2 rfl) (hS_fin.sdiff)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs] at h
      omega
    have hclosed' : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S' := by
      intro x hx y hxy
      rcases hA_closed x hx y hxy with hyA | hyS
      · exact .inl hyA
      · refine .inr ⟨hyS, fun hys ↦ hno x hx (Set.mem_singleton_iff.mp hys ▸ hxy.symm)⟩
    have hcard : S'.ncard = 2 :=
      (card_ge_of_boundary_le_two h2 h1 hmin hA_fin' hA_ne' hS_fin.sdiff (by rw [hS'_card]; omega)
        (hA_disj_S.mono_right Set.sdiff_subset) hclosed').1
    rw [hS'_card] at hcard; omega
  -- Case 1: `m₀ = 1` implies 2-regularity, contradicting 2-vertex-connectivity.
  by_cases hm1 : m₀ = 1
  · obtain ⟨a, haA_eq⟩ := Set.ncard_eq_one.mp (hA_card.trans hm1)
    have hNa : G.neighborSet a = S := by
      ext y
      constructor
      · intro hay
        have ha : a ∈ A := haA_eq ▸ Set.mem_singleton a
        rcases hA_closed a ha y hay with hyA | hyS
        · exact (hay.ne (haA_eq ▸ hyA).symm).elim
        · exact hyS
      · intro hyS
        obtain ⟨x, hxA, hyx⟩ := hS_adj_A y hyS
        have hxa : x = a := Set.mem_singleton_iff.mp (haA_eq ▸ hxA)
        exact hxa ▸ hyx.symm
    have hdeg_a : G.degree a = 2 := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      have hns : (G.neighborFinset a : Set V) = S := by
        rw [← hNa]; ext y; simp
      rw [hns, hS_card]
    have hreg : ∀ v, G.degree v = 2 := fun v ↦
      (degree_eq_of_isVertexTransitive hvt v a).trans hdeg_a
    exact not_isVertexConnected_two_of_regular_two hconn hreg h2
  -- Case 2: `m₀ ≥ 2`.
  have hm2 : 2 ≤ m₀ := by
    have hpos : 0 < m₀ := hA_card ▸ (Set.ncard_pos hA_fin').mpr hA_ne'
    omega
  obtain ⟨s₁, hs₁S⟩ : S.Nonempty := (Set.ncard_pos hS_fin).mp (by omega)
  obtain ⟨a₀, ha₀A⟩ := hA_ne'
  obtain ⟨e, he⟩ := hvt s₁ a₀
  let T : Set V := e '' S
  let B : Set V := e '' A
  let Bbar : Set V := (B ∪ T)ᶜ
  have hT_fin : T.Finite := hS_fin.image e
  have hT_card : T.ncard = 2 := by rw [Set.ncard_image_of_injective _ e.injective]; exact hS_card
  have hB_fin : B.Finite := hA_fin'.image e
  have hB_card : B.ncard = m₀ := by rw [Set.ncard_image_of_injective _ e.injective]; exact hA_card
  have ha₀T : a₀ ∈ T := ⟨s₁, hs₁S, he⟩
  have hB_disj_T : Disjoint B T := Set.disjoint_image_of_injective e.injective hA_disj_S
  have hB_closed : ∀ x ∈ B, ∀ y, G.Adj x y → y ∈ B ∨ y ∈ T := by
    rintro _ ⟨x, hxA, rfl⟩ y hxy
    have h1' : G.Adj x (e.symm y) := by simpa using e.symm.map_rel_iff.mpr hxy
    rcases hA_closed x hxA (e.symm y) h1' with hyA | hyS
    · exact .inl ⟨e.symm y, hyA, e.apply_symm_apply y⟩
    · exact .inr ⟨e.symm y, hyS, e.apply_symm_apply y⟩
  have hT_adj_B : ∀ t ∈ T, ∃ b ∈ B, G.Adj t b := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨x, hxA, hsx⟩ := hS_adj_A s hs
    exact ⟨e x, ⟨x, hxA, rfl⟩, e.map_rel_iff.mpr hsx⟩
  -- 3-way partition identities for `S`, `T`, `A`, `B`.
  have hpartS : (S ∩ B).ncard + (S ∩ T).ncard + (S ∩ Bbar).ncard = 2 := by
    have hdisj1 : Disjoint (S ∩ B) (S ∩ T) :=
      hB_disj_T.mono Set.inter_subset_right Set.inter_subset_right
    have hdisj2 : Disjoint ((S ∩ B) ∪ (S ∩ T)) (S ∩ Bbar) := by
      rw [Set.disjoint_left]; rintro x (⟨_, h⟩ | ⟨_, h⟩) ⟨_, hbar⟩
      · exact hbar (.inl h)
      · exact hbar (.inr h)
    have hun : ((S ∩ B) ∪ (S ∩ T)) ∪ (S ∩ Bbar) = S := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Bbar, Set.mem_compl_iff]
      tauto
    rw [← Set.ncard_union_eq hdisj1 (hS_fin.subset Set.inter_subset_left)
      (hS_fin.subset Set.inter_subset_left),
      ← Set.ncard_union_eq hdisj2 ((hS_fin.subset Set.inter_subset_left).union
        (hS_fin.subset Set.inter_subset_left)) (hS_fin.subset Set.inter_subset_left),
      hun, hS_card]
  have hpartT : (T ∩ A).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard = 2 := by
    have hST : T ∩ S = S ∩ T := Set.inter_comm T S
    have hdisj1 : Disjoint (T ∩ A) (T ∩ S) :=
      hA_disj_S.mono Set.inter_subset_right Set.inter_subset_right
    have hdisj2 : Disjoint ((T ∩ A) ∪ (T ∩ S)) (T ∩ Abar) := by
      rw [Set.disjoint_left]; rintro x (⟨_, h⟩ | ⟨_, h⟩) ⟨_, hbar⟩
      · exact hbar (.inl h)
      · exact hbar (.inr h)
    have hun : ((T ∩ A) ∪ (T ∩ S)) ∪ (T ∩ Abar) = T := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Abar, Set.mem_compl_iff]
      tauto
    rw [← hST, ← Set.ncard_union_eq hdisj1 (hT_fin.subset Set.inter_subset_left)
      (hT_fin.subset Set.inter_subset_left),
      ← Set.ncard_union_eq hdisj2 ((hT_fin.subset Set.inter_subset_left).union
        (hT_fin.subset Set.inter_subset_left)) (hT_fin.subset Set.inter_subset_left),
      hun, hT_card]
  have hpartB : (A ∩ B).ncard + (S ∩ B).ncard + (Abar ∩ B).ncard = m₀ := by
    have hdisj1 : Disjoint (A ∩ B) (S ∩ B) :=
      hA_disj_S.mono Set.inter_subset_left Set.inter_subset_left
    have hdisj2 : Disjoint ((A ∩ B) ∪ (S ∩ B)) (Abar ∩ B) := by
      rw [Set.disjoint_left]; rintro x (⟨h, _⟩ | ⟨h, _⟩) ⟨hbar, _⟩
      · exact hbar (.inl h)
      · exact hbar (.inr h)
    have hun : ((A ∩ B) ∪ (S ∩ B)) ∪ (Abar ∩ B) = B := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Abar, Set.mem_compl_iff]
      tauto
    rw [← Set.ncard_union_eq hdisj1 (hB_fin.subset Set.inter_subset_right)
      (hB_fin.subset Set.inter_subset_right),
      ← Set.ncard_union_eq hdisj2 ((hB_fin.subset Set.inter_subset_right).union
        (hB_fin.subset Set.inter_subset_right)) (hB_fin.subset Set.inter_subset_right),
      hun, hB_card]
  have hpartA : (A ∩ B).ncard + (T ∩ A).ncard + (A ∩ Bbar).ncard = m₀ := by
    have hdisj1 : Disjoint (A ∩ B) (T ∩ A) :=
      hB_disj_T.mono Set.inter_subset_right Set.inter_subset_left
    have hdisj2 : Disjoint ((A ∩ B) ∪ (T ∩ A)) (A ∩ Bbar) := by
      rw [Set.disjoint_left]; rintro x (⟨_, h⟩ | ⟨h, _⟩) ⟨_, hbar⟩
      · exact hbar (.inl h)
      · exact hbar (.inr h)
    have hun : ((A ∩ B) ∪ (T ∩ A)) ∪ (A ∩ Bbar) = A := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Bbar, Set.mem_compl_iff]
      tauto
    rw [← Set.ncard_union_eq hdisj1 (hA_fin'.subset Set.inter_subset_left)
      (hT_fin.subset Set.inter_subset_left),
      ← Set.ncard_union_eq hdisj2 ((hA_fin'.subset Set.inter_subset_left).union
        (hT_fin.subset Set.inter_subset_left)) (hA_fin'.subset Set.inter_subset_left),
      hun, hA_card]
  -- Any corner strictly smaller than `m₀` cannot have boundary size `≤ 2`.
  have hcorner_AB : (A ∩ B).Nonempty → 3 ≤ (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ A).ncard := by
    intro hne
    let Bd := (S ∩ B) ∪ (S ∩ T) ∪ (T ∩ A)
    have hBd_fin : Bd.Finite :=
      ((hS_fin.subset Set.inter_subset_left).union (hS_fin.subset Set.inter_subset_left)).union
        (hT_fin.subset Set.inter_subset_left)
    have hBd_le : Bd.ncard ≤ (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ A).ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    have hdisj : Disjoint (A ∩ B) Bd := by
      rw [Set.disjoint_left]
      rintro x ⟨hxA, hxB⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
      · exact Set.disjoint_left.mp hA_disj_S hxA hxS
      · exact Set.disjoint_left.mp hA_disj_S hxA hxS
      · exact Set.disjoint_left.mp hB_disj_T hxB hxT
    have hcl : ∀ x ∈ A ∩ B, ∀ y, G.Adj x y → y ∈ A ∩ B ∨ y ∈ Bd := by
      intro x ⟨hxA, hxB⟩ y hxy
      rcases hA_closed x hxA y hxy with hyA | hyS <;>
        rcases hB_closed x hxB y hxy with hyB | hyT
      · exact .inl ⟨hyA, hyB⟩
      · exact .inr (.inr ⟨hyT, hyA⟩)
      · exact .inr (.inl (.inl ⟨hyS, hyB⟩))
      · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
    by_contra hlt
    have hge := (card_ge_of_boundary_le_two h2 h1 hmin (hA_fin'.subset Set.inter_subset_left) hne
      hBd_fin (by omega) hdisj hcl).2
    have hta_pos : 0 < (T ∩ A).ncard :=
      (Set.ncard_pos (hT_fin.subset Set.inter_subset_left)).mpr ⟨a₀, ha₀T, ha₀A⟩
    omega
  have hcorner_ABbar : (A ∩ Bbar).Nonempty →
      3 ≤ (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ A).ncard := by
    intro hne
    let Bd := (S ∩ Bbar) ∪ (S ∩ T) ∪ (T ∩ A)
    have hBd_fin : Bd.Finite :=
      ((hS_fin.subset Set.inter_subset_left).union (hS_fin.subset Set.inter_subset_left)).union
        (hT_fin.subset Set.inter_subset_left)
    have hBd_le : Bd.ncard ≤ (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ A).ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    have hdisj : Disjoint (A ∩ Bbar) Bd := by
      rw [Set.disjoint_left]
      rintro x ⟨hxA, hxBb⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
      · exact Set.disjoint_left.mp hA_disj_S hxA hxS
      · exact Set.disjoint_left.mp hA_disj_S hxA hxS
      · exact hxBb (.inr hxT)
    have hcl : ∀ x ∈ A ∩ Bbar, ∀ y, G.Adj x y → y ∈ A ∩ Bbar ∨ y ∈ Bd := by
      intro x ⟨hxA, hxBb⟩ y hxy
      rcases hA_closed x hxA y hxy with hyA | hyS
      · by_cases hyB : y ∈ B
        · rcases hB_closed y hyB x hxy.symm with hxB | hxT
          · exact (hxBb (.inl hxB)).elim
          · exact (hxBb (.inr hxT)).elim
        · by_cases hyT : y ∈ T
          · exact .inr (.inr ⟨hyT, hyA⟩)
          · exact .inl ⟨hyA, fun h ↦ h.elim hyB hyT⟩
      · by_cases hyB : y ∈ B
        · rcases hB_closed y hyB x hxy.symm with hxB | hxT
          · exact (hxBb (.inl hxB)).elim
          · exact (hxBb (.inr hxT)).elim
        · by_cases hyT : y ∈ T
          · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
          · exact .inr (.inl (.inl ⟨hyS, fun h ↦ h.elim hyB hyT⟩))
    by_contra hlt
    have hge := (card_ge_of_boundary_le_two h2 h1 hmin (hA_fin'.subset Set.inter_subset_left) hne
      hBd_fin (by omega) hdisj hcl).2
    have hta_pos : 0 < (T ∩ A).ncard :=
      (Set.ncard_pos (hT_fin.subset Set.inter_subset_left)).mpr ⟨a₀, ha₀T, ha₀A⟩
    omega
  have hcorner_AbarB_empty : (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard < 2 →
      Abar ∩ B = ∅ := by
    intro hlt
    by_contra hne
    have hne' : (Abar ∩ B).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    let Bd := (S ∩ B) ∪ (S ∩ T) ∪ (T ∩ Abar)
    have hBd_fin : Bd.Finite :=
      ((hS_fin.subset Set.inter_subset_left).union (hS_fin.subset Set.inter_subset_left)).union
        (hT_fin.subset Set.inter_subset_left)
    have hBd_le : Bd.ncard ≤ (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    have hdisj : Disjoint (Abar ∩ B) Bd := by
      rw [Set.disjoint_left]
      rintro x ⟨hxAb, hxB⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
      · exact hxAb (.inr hxS)
      · exact hxAb (.inr hxS)
      · exact Set.disjoint_left.mp hB_disj_T hxB hxT
    have hcl : ∀ x ∈ Abar ∩ B, ∀ y, G.Adj x y → y ∈ Abar ∩ B ∨ y ∈ Bd := by
      intro x ⟨hxAb, hxB⟩ y hxy
      rcases hB_closed x hxB y hxy with hyB | hyT
      · by_cases hyA : y ∈ A
        · rcases hA_closed y hyA x hxy.symm with hxA | hxS
          · exact (hxAb (.inl hxA)).elim
          · exact (hxAb (.inr hxS)).elim
        · by_cases hyS : y ∈ S
          · exact .inr (.inl (.inl ⟨hyS, hyB⟩))
          · exact .inl ⟨fun h ↦ h.elim hyA hyS, hyB⟩
      · by_cases hyA : y ∈ A
        · rcases hA_closed y hyA x hxy.symm with hxA | hxS
          · exact (hxAb (.inl hxA)).elim
          · exact (hxAb (.inr hxS)).elim
        · by_cases hyS : y ∈ S
          · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
          · exact .inr (.inr ⟨hyT, fun h ↦ h.elim hyA hyS⟩)
    have hcard := (card_ge_of_boundary_le_two h2 h1 hmin (hB_fin.subset Set.inter_subset_right)
      hne' hBd_fin (by omega) hdisj hcl).1
    omega
  have hcontra_SB : (S ∩ B).Nonempty → Abar ∩ B = ∅ → T ∩ Abar = ∅ → False := by
    rintro ⟨s, hsS, hsB⟩ hAbB hTAb
    obtain ⟨z, hzAb, hsz⟩ := hS_adj_Abar s hsS
    rcases hB_closed s hsB z hsz with hzB | hzT
    · exact (Set.eq_empty_iff_forall_notMem.mp hAbB) z ⟨hzAb, hzB⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp hTAb) z ⟨hzT, hzAb⟩
  have hta_pos : 1 ≤ (T ∩ A).ncard :=
    Nat.one_le_iff_ne_zero.mpr
      ((Set.ncard_pos (hT_fin.subset Set.inter_subset_left)).mpr ⟨a₀, ha₀T, ha₀A⟩).ne'
  have hta_le2 : (T ∩ A).ncard ≤ 2 := by omega
  rcases eq_or_lt_of_le hta_le2 with hta2 | hta_lt2
  · have hST0 : (S ∩ T).ncard = 0 := by omega
    have hTAb0 : (T ∩ Abar).ncard = 0 := by omega
    have hTAb_emp : T ∩ Abar = ∅ :=
      (Set.ncard_eq_zero (hT_fin.subset Set.inter_subset_left)).mp hTAb0
    by_cases hSB0 : (S ∩ B).ncard = 0
    · have hAbB_emp : Abar ∩ B = ∅ := hcorner_AbarB_empty (by omega)
      have hAbB0 : (Abar ∩ B).ncard = 0 := by rw [hAbB_emp]; simp
      omega
    · by_cases hSB1 : (S ∩ B).ncard = 1
      · have hAbB_emp : Abar ∩ B = ∅ := hcorner_AbarB_empty (by omega)
        have hSB_ne : (S ∩ B).Nonempty :=
          (Set.ncard_pos (hS_fin.subset Set.inter_subset_left)).mp (by omega)
        exact hcontra_SB hSB_ne hAbB_emp hTAb_emp
      · have hSB2 : (S ∩ B).ncard = 2 := by omega
        have hSBbar0 : (S ∩ Bbar).ncard = 0 := by omega
        have hABbar_emp : A ∩ Bbar = ∅ := by
          by_contra hne
          have := hcorner_ABbar (Set.nonempty_iff_ne_empty.mpr hne)
          omega
        have hABbar0 : (A ∩ Bbar).ncard = 0 := by rw [hABbar_emp]; simp
        have hAbB0 : (Abar ∩ B).ncard = 0 := by omega
        have hAbB_emp : Abar ∩ B = ∅ :=
          (Set.ncard_eq_zero (hB_fin.subset Set.inter_subset_right)).mp hAbB0
        have hSB_ne : (S ∩ B).Nonempty :=
          (Set.ncard_pos (hS_fin.subset Set.inter_subset_left)).mp (by omega)
        exact hcontra_SB hSB_ne hAbB_emp hTAb_emp
  · have hta1 : (T ∩ A).ncard = 1 := by omega
    by_cases hAB_ne : (A ∩ B).Nonempty
    · have h1' := hcorner_AB hAB_ne
      by_cases hABbar_ne : (A ∩ Bbar).Nonempty
      · have h2' := hcorner_ABbar hABbar_ne
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hABbar_ne
        have hABbar0 : (A ∩ Bbar).ncard = 0 := by rw [hABbar_ne]; simp
        have hAB_eq : (A ∩ B).ncard = m₀ - 1 := by omega
        have hSB_le1 : (S ∩ B).ncard ≤ 1 := by omega
        have hST1 : (S ∩ T).ncard = 1 := by omega
        have hSB1 : (S ∩ B).ncard = 1 := by omega
        have hTAb0 : (T ∩ Abar).ncard = 0 := by omega
        have hAbB0 : (Abar ∩ B).ncard = 0 := by omega
        have hAbB_emp : Abar ∩ B = ∅ :=
          (Set.ncard_eq_zero (hB_fin.subset Set.inter_subset_right)).mp hAbB0
        have hTAb_emp : T ∩ Abar = ∅ :=
          (Set.ncard_eq_zero (hT_fin.subset Set.inter_subset_left)).mp hTAb0
        have hSB_ne : (S ∩ B).Nonempty :=
          (Set.ncard_pos (hS_fin.subset Set.inter_subset_left)).mp (by omega)
        exact hcontra_SB hSB_ne hAbB_emp hTAb_emp
    · rw [Set.not_nonempty_iff_eq_empty] at hAB_ne
      have hAB0 : (A ∩ B).ncard = 0 := by rw [hAB_ne]; simp
      have hABbar_ne : (A ∩ Bbar).Nonempty :=
        (Set.ncard_pos (hA_fin'.subset Set.inter_subset_left)).mp (by omega)
      have h2' := hcorner_ABbar hABbar_ne
      have hSB0 : (S ∩ B).ncard = 0 := by omega
      have hSB_emp : S ∩ B = ∅ :=
        (Set.ncard_eq_zero (hS_fin.subset Set.inter_subset_left)).mp hSB0
      obtain ⟨b, hbB, ha₀b⟩ := hT_adj_B a₀ ha₀T
      rcases hA_closed a₀ ha₀A b ha₀b with hbA | hbS
      · exact (Set.eq_empty_iff_forall_notMem.mp hAB_ne) b ⟨hbA, hbB⟩
      · exact (Set.eq_empty_iff_forall_notMem.mp hSB_emp) b ⟨hbS, hbB⟩

end ThreeConnectivity

end SimpleGraph
