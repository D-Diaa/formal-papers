module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.OneEndedStructure
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.InfiniteMenger

/-!
# Lifting Arbitrarily Large Finite Clique Minors to an Infinite Clique Minor

Pure-proof under standard Lean axioms that every locally finite, vertex-transitive, one-ended
simple graph containing
$K_m$ as a minor for every $m \in \mathbb{N}$ contains $K_\infty$ as a minor
(`SimpleGraph.hasInfiniteCliqueMinor_of_forall_hasCliqueMinor`).

## Main declarations

* `SimpleGraph.hasInfiniteCliqueMinor_of_forall_hasCliqueMinor`: a locally finite,
  vertex-transitive, one-ended simple graph with finite $K_m$-minors for all $m : \mathbb{N}$
  has an infinite clique minor $K_\infty$.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. General Graph Connectivity Helpers and Finite Clique-Minor Trimming -/

section HelpersAndTrimming

variable {V : Type u}

/-- Union of two connected induced subgraphs joined by an edge is connected. -/
private lemma connected_induce_union_of_adj {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    {u v : V} (hu : u ∈ S₁) (hv : v ∈ S₂) (huv : G.Adj u v) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  let ι₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) := (G.induceHomOfLE Set.subset_union_left).toHom
  let ι₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) := (G.induceHomOfLE Set.subset_union_right).toHom
  have hedge : (G.induce (S₁ ∪ S₂)).Reachable ⟨u, .inl hu⟩ ⟨v, .inr hv⟩ :=
    Adj.reachable huv
  have hreach_u : ∀ x : (S₁ ∪ S₂ : Set V),
      (G.induce (S₁ ∪ S₂)).Reachable ⟨u, .inl hu⟩ x := by
    rintro ⟨x, hx | hx⟩
    · exact (h₁.preconnected ⟨u, hu⟩ ⟨x, hx⟩).map ι₁
    · exact hedge.trans ((h₂.preconnected ⟨v, hv⟩ ⟨x, hx⟩).map ι₂)
  refine (connected_iff _).mpr ⟨fun x y ↦ (hreach_u x).symm.trans (hreach_u y), ⟨⟨u, .inl hu⟩⟩⟩

/-- Union of two connected induced subgraphs sharing a vertex is connected. -/
private lemma connected_induce_union_of_inter {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    {u : V} (hu₁ : u ∈ S₁) (hu₂ : u ∈ S₂) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  let ι₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) := (G.induceHomOfLE Set.subset_union_left).toHom
  let ι₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) := (G.induceHomOfLE Set.subset_union_right).toHom
  have hreach_u : ∀ x : (S₁ ∪ S₂ : Set V),
      (G.induce (S₁ ∪ S₂)).Reachable ⟨u, .inl hu₁⟩ x := by
    rintro ⟨x, hx | hx⟩
    · exact (h₁.preconnected ⟨u, hu₁⟩ ⟨x, hx⟩).map ι₁
    · exact (h₂.preconnected ⟨u, hu₂⟩ ⟨x, hx⟩).map ι₂
  refine (connected_iff _).mpr ⟨fun x y ↦ (hreach_u x).symm.trans (hreach_u y), ⟨⟨u, .inl hu₁⟩⟩⟩

/-- The support of any walk induces a connected subgraph. -/
private lemma connected_induce_walk_support {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    (G.induce {z : V | z ∈ w.support}).Connected := by
  classical
  have hreach : ∀ x : ({z : V | z ∈ w.support} : Set V),
      (G.induce {z : V | z ∈ w.support}).Reachable ⟨a, w.start_mem_support⟩ x := by
    rintro ⟨x, hx⟩
    refine ⟨(w.takeUntil x hx).induce {z : V | z ∈ w.support} fun z hz ↦ ?_⟩
    exact Walk.support_takeUntil_subset_support w hx hz
  refine (connected_iff _).mpr ⟨fun x y ↦ (hreach x).symm.trans (hreach y),
    ⟨⟨a, w.start_mem_support⟩⟩⟩

/-- Every finite prefix of a ray induces a connected subgraph. -/
private lemma connected_induce_ray_prefix {G : SimpleGraph V} (r : G.Ray) (m : ℕ) :
    (G.induce {v : V | ∃ t ≤ m, r.1 t = v}).Connected := by
  have h0 : ∀ t (ht : t ≤ m),
      (G.induce {v : V | ∃ s ≤ m, r.1 s = v}).Reachable
        ⟨r.1 0, 0, Nat.zero_le m, rfl⟩ ⟨r.1 t, t, ht, rfl⟩ := by
    intro t
    induction t with
    | zero => intro _; exact .refl _
    | succ t ih =>
      intro ht
      exact (ih (Nat.le_of_succ_le ht)).trans (Adj.reachable (r.adj t))
  refine (connected_iff _).mpr ⟨?_, ⟨⟨r.1 0, 0, Nat.zero_le m, rfl⟩⟩⟩
  rintro ⟨_, t₁, ht₁, rfl⟩ ⟨_, t₂, ht₂, rfl⟩
  exact (h0 t₁ ht₁).symm.trans (h0 t₂ ht₂)

/-- Every non-increasing `ℕ`-valued sequence stabilizes. -/
private lemma exists_stabilize_of_antitone_nat {f : ℕ → ℕ} (hf : ∀ m, f (m + 1) ≤ f m) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, f m = f m₀ := by
  have hle_all : ∀ {a b : ℕ}, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact (hf k).trans ih
  have hmem : sInf (Set.range f) ∈ Set.range f := Nat.sInf_mem ⟨f 0, 0, rfl⟩
  obtain ⟨m₀, hm₀⟩ := hmem
  refine ⟨m₀, fun m hm ↦ le_antisymm (hle_all hm) ?_⟩
  rw [hm₀]
  exact Nat.sInf_le ⟨m, rfl⟩

/-- Extract `N` pairwise disjoint, finite, nonempty, connected, pairwise adjacent branch sets
disjoint from a finite set `F` out of a `K_m`-minor with `F.ncard + N ≤ m`. -/
private lemma exists_finite_cliqueMinor_disjoint {G : SimpleGraph V} {m N : ℕ}
    (hkm : G.HasCliqueMinor m) {F : Set V} (hF : F.Finite) (hm : F.ncard + N ≤ m) :
    ∃ C : Fin N → Set V,
      (∀ r, (C r).Finite) ∧
      (∀ r, (C r).Nonempty) ∧
      (∀ r, (G.induce (C r)).Connected) ∧
      (∀ r, Disjoint (C r) F) ∧
      Pairwise (fun r s ↦ Disjoint (C r) (C s)) ∧
      (∀ r s, r ≠ s → ∃ x ∈ C r, ∃ y ∈ C s, G.Adj x y) := by
  classical
  rw [hasCliqueMinor_iff, isMinor_iff] at hkm
  obtain ⟨B, hB⟩ := hkm
  let bad : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ Disjoint (B i) F
  have hbad_wit : ∀ i ∈ bad, ∃ v, v ∈ B i ∧ v ∈ F := fun i hi ↦
    Set.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
  let fBad : bad → hF.toFinset := fun i ↦
    ⟨(hbad_wit i.1 i.2).choose, hF.mem_toFinset.mpr (hbad_wit i.1 i.2).choose_spec.2⟩
  have hfBad_inj : Function.Injective fBad := by
    intro i j hij
    by_contra hne
    have hval : (hbad_wit i.1 i.2).choose = (hbad_wit j.1 j.2).choose := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hB.disjoint (Subtype.coe_ne_coe.mpr hne))
      (hbad_wit i.1 i.2).choose_spec.1 (hval ▸ (hbad_wit j.1 j.2).choose_spec.1)
  have hbad_le : bad.card ≤ F.ncard := by
    have hle := Fintype.card_le_of_injective fBad hfBad_inj
    simpa [Set.ncard_eq_toFinset_card F hF] using hle
  let good : Finset (Fin m) := Finset.univ \ bad
  have hgood_sum : good.card + bad.card = m := by
    have hu : good ∪ bad = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ bad)
    have hd : Disjoint good bad := Finset.sdiff_disjoint
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have hgood_ge : N ≤ good.card := by omega
  let eGood := good.equivFin
  let emb : Fin N → Fin m := fun r ↦ (eGood.symm ⟨r.1, lt_of_lt_of_le r.2 hgood_ge⟩).1
  have hemb_inj : Function.Injective emb := by
    intro r s hrs
    have hsub := eGood.symm.injective (Subtype.ext hrs)
    exact Fin.ext (by simpa using congrArg (Fin.val : Fin good.card → ℕ) hsub)
  have hemb_disj : ∀ r : Fin N, Disjoint (B (emb r)) F := by
    intro r
    have hmem : emb r ∈ good := (eGood.symm ⟨r.1, lt_of_lt_of_le r.2 hgood_ge⟩).2
    have hnot : emb r ∉ bad := (Finset.mem_sdiff.mp hmem).2
    simpa [bad] using hnot
  let B' : Fin N → Set V := fun r ↦ B (emb r)
  have hB'_adj : ∀ r s : Fin N, r ≠ s → ∃ x ∈ B' r, ∃ y ∈ B' s, G.Adj x y :=
    fun r s hrs ↦ hB.exists_adj (hemb_inj.ne hrs)
  let u₀ : Fin N → V := fun r ↦ (hB.nonempty (emb r)).choose
  have hu₀_mem : ∀ r, u₀ r ∈ B' r := fun r ↦ (hB.nonempty (emb r)).choose_spec
  let T : Fin N → Set V := fun r ↦
    {u₀ r} ∪
      (⋃ s : {s : Fin N // r ≠ s}, {(hB'_adj r s.1 s.2).choose}) ∪
      (⋃ s : {s : Fin N // s ≠ r}, {(hB'_adj s.1 r s.2).choose_spec.2.choose})
  have hT_fin : ∀ r, (T r).Finite := fun r ↦
    ((Set.finite_singleton _).union (Set.finite_iUnion fun _ ↦ Set.finite_singleton _)).union
      (Set.finite_iUnion fun _ ↦ Set.finite_singleton _)
  have hT_sub : ∀ r, T r ⊆ B' r := by
    intro r v hv
    rcases hv with (rfl | hv1) | hv2
    · exact hu₀_mem r
    · rcases Set.mem_iUnion.mp hv1 with ⟨s, hs⟩
      rw [Set.mem_singleton_iff.mp hs]
      exact (hB'_adj r s.1 s.2).choose_spec.1
    · rcases Set.mem_iUnion.mp hv2 with ⟨s, hs⟩
      rw [Set.mem_singleton_iff.mp hs]
      exact (hB'_adj s.1 r s.2).choose_spec.2.choose_spec.1
  let walkOf (r : Fin N) (v : (hT_fin r).toFinset) :
      (G.induce (B' r)).Walk ⟨u₀ r, hu₀_mem r⟩ ⟨v.1, hT_sub r ((hT_fin r).mem_toFinset.mp v.2)⟩ :=
    ((hB.connected (emb r)).preconnected ⟨u₀ r, hu₀_mem r⟩
      ⟨v.1, hT_sub r ((hT_fin r).mem_toFinset.mp v.2)⟩).some
  let C : Fin N → Set V := fun r ↦
    ⋃ v : (hT_fin r).toFinset, {z : V | ∃ a ∈ (walkOf r v).support, a.1 = z}
  have hC_sub : ∀ r, C r ⊆ B' r := by
    intro r z hz
    rcases Set.mem_iUnion.mp hz with ⟨v, a, -, rfl⟩
    exact a.2
  have hT_sub_C : ∀ r, T r ⊆ C r := by
    intro r v hv
    let v' : (hT_fin r).toFinset := ⟨v, (hT_fin r).mem_toFinset.mpr hv⟩
    exact Set.mem_iUnion.mpr ⟨v', ⟨v, hT_sub r hv⟩, (walkOf r v').end_mem_support, rfl⟩
  have hu₀_C : ∀ r, u₀ r ∈ C r := fun r ↦ hT_sub_C r (.inl (.inl rfl))
  refine ⟨C, ?_, fun r ↦ ⟨u₀ r, hu₀_C r⟩, ?_, fun r ↦ (hemb_disj r).mono_left (hC_sub r),
    fun r s hrs ↦ (hB.disjoint (hemb_inj.ne hrs)).mono (hC_sub r) (hC_sub s), ?_⟩
  · intro r
    refine Set.finite_iUnion fun v ↦ ?_
    have heq : {z : V | ∃ a ∈ (walkOf r v).support, a.1 = z} =
        Subtype.val '' {a | a ∈ (walkOf r v).support} := by ext z; simp
    rw [heq]
    exact (walkOf r v).support.finite_toSet.image Subtype.val
  · intro r
    have hreach : ∀ x : C r, (G.induce (C r)).Reachable ⟨u₀ r, hu₀_C r⟩ x := by
      rintro ⟨z, hz⟩
      rcases Set.mem_iUnion.mp hz with ⟨v, a, ha_supp, rfl⟩
      let q := (walkOf r v).takeUntil a ha_supp
      refine ⟨(q.map (Embedding.induce (B' r)).toHom).induce (C r) fun y hy ↦ ?_⟩
      rw [Walk.support_map] at hy
      rcases List.mem_map.mp hy with ⟨c, hc_q, rfl⟩
      exact Set.mem_iUnion.mpr ⟨v, c, Walk.support_takeUntil_subset_support _ ha_supp hc_q, rfl⟩
    exact (connected_iff _).mpr
      ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨⟨u₀ r, hu₀_C r⟩⟩⟩
  · intro r s hrs
    have hxT : (hB'_adj r s hrs).choose ∈ T r :=
      .inl (.inr (Set.mem_iUnion.mpr ⟨⟨s, hrs⟩, rfl⟩))
    have hyT : (hB'_adj r s hrs).choose_spec.2.choose ∈ T s :=
      .inr (Set.mem_iUnion.mpr ⟨⟨r, hrs⟩, rfl⟩)
    exact ⟨_, hT_sub_C r hxT, _, hT_sub_C s hyT, (hB'_adj r s hrs).choose_spec.2.choose_spec.2⟩

end HelpersAndTrimming

/-! ### 2. Concentric Layers and Call 1 (Ray-Extended $K_q$-Minor) -/

section CallOne

variable {V : Type u}

/-- Concentric expansion layers around a base set `D₀` in `G`. -/
private def expandLayer (G : SimpleGraph V) (D₀ : Set V) : ℕ → Set V
  | 0 => D₀
  | m + 1 => expandLayer G D₀ m ∪ ⋃ x ∈ expandLayer G D₀ m, G.neighborSet x

private lemma expandLayer_finite {G : SimpleGraph V} [G.LocallyFinite] {D₀ : Set V}
    (hD₀ : D₀.Finite) : ∀ m, (expandLayer G D₀ m).Finite
  | 0 => hD₀
  | m + 1 =>
    (expandLayer_finite hD₀ m).union ((expandLayer_finite hD₀ m).biUnion fun x _ ↦ by
      rw [← coe_neighborFinset]; exact (G.neighborFinset x).finite_toSet)

private lemma expandLayer_mono {G : SimpleGraph V} {D₀ : Set V} {m n : ℕ} (h : m ≤ n) :
    expandLayer G D₀ m ⊆ expandLayer G D₀ n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private lemma adj_mem_expandLayer_succ {G : SimpleGraph V} {D₀ : Set V} {m : ℕ} {x y : V}
    (hx : x ∈ expandLayer G D₀ m) (hxy : G.Adj x y) : y ∈ expandLayer G D₀ (m + 1) :=
  .inr (Set.mem_biUnion hx hxy)

/-- The `m`-th concentric shell outside `D₀`. -/
private def layerShell (G : SimpleGraph V) (D₀ : Set V) (m : ℕ) : Set V :=
  expandLayer G D₀ (m + 1) \ expandLayer G D₀ m

private lemma layerShell_finite {G : SimpleGraph V} [G.LocallyFinite] {D₀ : Set V}
    (hD₀ : D₀.Finite) (m : ℕ) : (layerShell G D₀ m).Finite :=
  (expandLayer_finite hD₀ (m + 1)).sdiff

/-- Predicate on `ContractVert` asserting contracted vertices lie at layer `0` and ordinary
vertices lie in `expandLayer G D₀ m`. -/
private def inLayer {ι : Type*} (G : SimpleGraph V) (F D₀ : Set V) (C : ι → Set V)
    (J : Finset ι) (m : ℕ) : ContractVert F C J → Prop
  | .inr _ => True
  | .inl x => x.1 ∈ expandLayer G D₀ m

private lemma inLayer_step {ι : Type*} {G : SimpleGraph V} {F D₀ : Set V} {C : ι → Set V}
    {J : Finset ι} (hCD : ∀ r ∈ J, C r ⊆ D₀) {m : ℕ} {a b : ContractVert F C J}
    (ha : inLayer G F D₀ C J m a) (hab : (contractGraph G F C J).Adj a b) :
    inLayer G F D₀ C J (m + 1) b := by
  cases a with
  | inr r =>
    cases b with
    | inr _ => trivial
    | inl y =>
      rw [contractGraph_adj_inr_inl] at hab
      rcases hab with ⟨z, hzC, hzy⟩
      exact adj_mem_expandLayer_succ
        (expandLayer_mono (Nat.zero_le m) (hCD r.1 r.2 hzC)) hzy
  | inl x =>
    cases b with
    | inr _ => trivial
    | inl y =>
      rw [contractGraph_adj_inl_inl] at hab
      exact adj_mem_expandLayer_succ ha hab

private lemma walk_crosses_layerShell {ι : Type*} {G : SimpleGraph V} {F D₀ : Set V}
    {C : ι → Set V} {J : Finset ι} (hCD : ∀ r ∈ J, C r ⊆ D₀) {m : ℕ}
    {a b : ContractVert F C J} (p : (contractGraph G F C J).Walk a b)
    (ha : inLayer G F D₀ C J m a) (hb : ¬ inLayer G F D₀ C J m b) :
    ∃ y : OrdVert F C J, Sum.inl y ∈ p.support ∧ y.1 ∈ layerShell G D₀ m := by
  induction p with
  | @nil u => exact (hb ha).elim
  | @cons u c v huc tail ih =>
    by_cases hc : inLayer G F D₀ C J m c
    · obtain ⟨y, hy_supp, hy_sh⟩ := ih hc hb
      exact ⟨y, List.mem_cons_of_mem u hy_supp, hy_sh⟩
    · cases c with
      | inr _ => exact (hc trivial).elim
      | inl y =>
        refine ⟨y, List.mem_cons_of_mem u (Walk.start_mem_support tail),
          inLayer_step hCD ha huc, hc⟩

private lemma walk_end_inLayer {ι : Type*} {G : SimpleGraph V} {F D₀ : Set V} {C : ι → Set V}
    {J : Finset ι} (hCD : ∀ r ∈ J, C r ⊆ D₀) {a b : ContractVert F C J}
    (p : (contractGraph G F C J).Walk a b) {m : ℕ} (ha : inLayer G F D₀ C J m a) :
    inLayer G F D₀ C J (m + p.length) b := by
  induction p generalizing m with
  | nil => simpa using ha
  | @cons u c v huc tail ih =>
    have hc := inLayer_step hCD ha huc
    simpa [Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih hc

/-- A walk in `G` from inside `expandLayer G D₀ m` to outside it first exits on `layerShell`. -/
private lemma walk_first_exit_expandLayer {G : SimpleGraph V} {D₀ U : Set V} {m : ℕ}
    {u v : V} (w : G.Walk u v) (hu : u ∈ expandLayer G D₀ m) (hv : v ∉ expandLayer G D₀ m)
    (hwU : ∀ y ∈ w.support, y ∈ U) :
    ∃ a ∈ layerShell G D₀ m, ∃ rW : G.Walk u a, ∀ y ∈ rW.support, y ∈ U := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons u c v huc tail ih =>
    by_cases hc : c ∈ expandLayer G D₀ m
    · obtain ⟨a, haL, rW, hrW⟩ :=
        ih hc hv fun y hy ↦ hwU y (List.mem_cons_of_mem u hy)
      refine ⟨a, haL, Walk.cons huc rW, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hwU y (Walk.cons huc tail).start_mem_support
      · exact hrW y hy'
    · refine ⟨c, ⟨adj_mem_expandLayer_succ hu huc, hc⟩, Walk.cons huc .nil, fun y hy ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hwU y (Walk.cons huc tail).start_mem_support
      · exact hwU y (List.mem_cons_of_mem u (Walk.start_mem_support tail))

private lemma sep_layerShell_mono {ι : Type*} {G : SimpleGraph V} {F D₀ : Set V}
    {C : ι → Set V} {J : Finset ι} (hCD : ∀ r ∈ J, C r ⊆ D₀) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {S : Set (ContractVert F C J)}
    (hsep : (contractGraph G F C J).IsSetSeparator (contractBase F C J)
      (liftSet F C J (layerShell G D₀ m₁)) S) :
    (contractGraph G F C J).IsSetSeparator (contractBase F C J)
      (liftSet F C J (layerShell G D₀ m₂)) S := by
  classical
  rw [isSetSeparator_iff] at hsep ⊢
  intro b hb a ha p
  have hbL : inLayer G F D₀ C J m₁ b := by
    rw [mem_contractBase_iff] at hb; rcases hb with ⟨r, rfl⟩; trivial
  have ha_notL : ¬ inLayer G F D₀ C J m₁ a := by
    rw [mem_liftSet_iff] at ha; rcases ha with ⟨x, rfl, hx⟩
    exact fun h ↦ hx.2 (expandLayer_mono hle h)
  obtain ⟨y, hy_supp, hy_sh⟩ := walk_crosses_layerShell hCD p hbL ha_notL
  obtain ⟨v, hv_take, hvS⟩ :=
    hsep b hb (.inl y) ((mem_liftSet_iff).mpr ⟨y, rfl, hy_sh⟩) (p.takeUntil (.inl y) hy_supp)
  exact ⟨v, Walk.support_takeUntil_subset_support p hy_supp hv_take, hvS⟩

private lemma minSepCard_layerShell_anti {ι : Type*} {G : SimpleGraph V} {F D₀ : Set V}
    {C : ι → Set V} {J : Finset ι} (hCD : ∀ r ∈ J, C r ⊆ D₀) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    (contractGraph G F C J).minSepCard (contractBase F C J)
      (liftSet F C J (layerShell G D₀ m₂)) ≤
    (contractGraph G F C J).minSepCard (contractBase F C J)
      (liftSet F C J (layerShell G D₀ m₁)) := by
  obtain ⟨S, hS_fin, hS_card, hS_sep⟩ :=
    exists_setSeparator_ncard_eq_minSepCard (H := contractGraph G F C J)
      (B := liftSet F C J (layerShell G D₀ m₁)) (contractBase_finite F C J)
  exact hS_card ▸ minSepCard_le_ncard hS_fin (sep_layerShell_mono hCD hle hS_sep)

/-- Single drop step for Call 1: given `J` with `q - (d + 1) ≤ κ(J, m)` for all `m`, some `m_bad`
with `κ(J, m_bad) < q`, and enough indices in `J`, removing at most `q` indices yields `J' ⊆ J`
with `q - d ≤ κ(J', m)` for all `m`. -/
private lemma call1_drop_step {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (h1 : G.IsOneEnded)
    {F' : Set V} (hF' : F'.Finite) {q M₀ N d : ℕ}
    (hM₀ : ∀ S : Set V, (hS : S.Finite) → S.ncard ≤ F'.ncard + q →
      (S ∪ uniqueInfiniteComp G h1 S hS)ᶜ.ncard ≤ M₀)
    {C₀ : Fin N → Set V}
    (hC₀_fin : ∀ r, (C₀ r).Finite)
    (hC₀_ne : ∀ r, (C₀ r).Nonempty)
    (hC₀_conn : ∀ r, (G.induce (C₀ r)).Connected)
    (hC₀_disjF' : ∀ r, Disjoint (C₀ r) F')
    (hC₀_pair : Pairwise fun r s ↦ Disjoint (C₀ r) (C₀ s))
    (hC₀_adj : ∀ r s, r ≠ s → ∃ x ∈ C₀ r, ∃ y ∈ C₀ s, G.Adj x y)
    {J : Finset (Fin N)}
    (hmin : ∀ m, q - (d + 1) ≤ (contractGraph G F' C₀ J).minSepCard
      (contractBase F' C₀ J) (liftSet F' C₀ J (layerShell G (F' ∪ ⋃ r : Fin N, C₀ r) m)))
    (hbad : ∃ m, (contractGraph G F' C₀ J).minSepCard
      (contractBase F' C₀ J) (liftSet F' C₀ J (layerShell G (F' ∪ ⋃ r : Fin N, C₀ r) m)) < q)
    (hcard : M₀ + (d + 1) * q + q + 1 ≤ J.card) :
    ∃ J' : Finset (Fin N), M₀ + d * q + q + 1 ≤ J'.card ∧
      ∀ m, q - d ≤ (contractGraph G F' C₀ J').minSepCard
        (contractBase F' C₀ J') (liftSet F' C₀ J' (layerShell G (F' ∪ ⋃ r : Fin N, C₀ r) m)) := by
  classical
  let D₀ : Set V := F' ∪ ⋃ r : Fin N, C₀ r
  have hD₀_fin : D₀.Finite := hF'.union (Set.finite_iUnion hC₀_fin)
  have hCD : ∀ r : Fin N, C₀ r ⊆ D₀ := fun r _ hx ↦ .inr (Set.mem_iUnion.mpr ⟨r, hx⟩)
  let L : ℕ → Set V := layerShell G D₀
  have hL_fin : ∀ m, (L m).Finite := layerShell_finite hD₀_fin
  have hL_sub : ∀ m, ∀ a ∈ L m, a ∉ F' ∧ ∀ r ∈ J, a ∉ C₀ r := by
    intro m a ha
    have ha_notD : a ∉ D₀ := fun h ↦ ha.2 (expandLayer_mono (Nat.zero_le m) h)
    exact ⟨fun h ↦ ha_notD (.inl h), fun r _ h ↦ ha_notD (hCD r h)⟩
  let κf : ℕ → ℕ := fun m ↦
    (contractGraph G F' C₀ J).minSepCard (contractBase F' C₀ J) (liftSet F' C₀ J (L m))
  obtain ⟨m_bad, hm_bad⟩ := hbad
  change κf m_bad < q at hm_bad
  obtain ⟨m₀, hm₀_stab⟩ := exists_stabilize_of_antitone_nat (f := κf) fun m ↦
    minSepCard_layerShell_anti (fun r _ ↦ hCD r) (Nat.le_succ m)
  let κ₀ : ℕ := κf m₀
  have hκ₀_lt : κ₀ < q := by
    have hle : κf (max m₀ m_bad) ≤ κf m_bad :=
      minSepCard_layerShell_anti (fun r _ ↦ hCD r) (le_max_right m₀ m_bad)
    have heq : κf (max m₀ m_bad) = κ₀ := hm₀_stab _ (le_max_left m₀ m_bad)
    omega
  have hκ₀_ge : q - (d + 1) ≤ κ₀ := hmin m₀
  have hexX : ∀ m : ℕ, ∃ X : Set (ContractVert F' C₀ J),
      X.Finite ∧ X.ncard = κf m ∧
      (contractGraph G F' C₀ J).IsSetSeparator (contractBase F' C₀ J) (liftSet F' C₀ J (L m)) X ∧
      ∀ S : Set (ContractVert F' C₀ J), S.Finite → S.ncard = κf m →
        (contractGraph G F' C₀ J).IsSetSeparator (contractBase F' C₀ J) (liftSet F' C₀ J (L m)) S →
        (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) X ⊆
          (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) S :=
    fun m ↦ exists_minLeftReach_minSeparator (contractBase_finite F' C₀ J)
      (liftSet_finite F' C₀ J (hL_fin m))
  let Xm (m : ℕ) := (hexX m).choose
  have hXm_spec (m : ℕ) := (hexX m).choose_spec
  have hLR_fin : ∀ m,
      ((contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) (Xm m)).Finite := by
    intro m
    have hsub : (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) (Xm m) ⊆
        contractBase F' C₀ J ∪ liftSet F' C₀ J (expandLayer G D₀ m) := by
      intro v hv
      rw [mem_leftReach_iff] at hv
      obtain ⟨b, hbB, p, hp⟩ := hv
      cases v with
      | inr r => exact .inl ((mem_contractBase_iff).mpr ⟨r, rfl⟩)
      | inl x =>
        refine .inr ((mem_liftSet_iff).mpr ⟨x, rfl, ?_⟩)
        by_contra hx_not
        have hbL : inLayer G F' D₀ C₀ J m b := by
          rw [mem_contractBase_iff] at hbB; rcases hbB with ⟨r, rfl⟩; trivial
        obtain ⟨y, hy_supp, hy_sh⟩ := walk_crosses_layerShell (fun r _ ↦ hCD r) p hbL hx_not
        obtain ⟨w, hw_take, hwX⟩ :=
          (hXm_spec m).2.2.1 b hbB (.inl y) ((mem_liftSet_iff).mpr ⟨y, rfl, hy_sh⟩)
            (p.takeUntil (.inl y) hy_supp)
        exact hp w (Walk.support_takeUntil_subset_support p hy_supp hw_take) hwX
    exact ((contractBase_finite F' C₀ J).union
      (liftSet_finite F' C₀ J (expandLayer_finite hD₀_fin m))).subset hsub
  have hLR_anti : ∀ t : ℕ,
      (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) (Xm (m₀ + (t + 1))) ⊆
        (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) (Xm (m₀ + t)) := by
    intro t
    have hcard_eq : (Xm (m₀ + t)).ncard = κf (m₀ + (t + 1)) := by
      rw [(hXm_spec (m₀ + t)).2.1, hm₀_stab (m₀ + t) (by omega),
        hm₀_stab (m₀ + (t + 1)) (by omega)]
    have hsep' := sep_layerShell_mono (fun r _ ↦ hCD r)
      (show m₀ + t ≤ m₀ + (t + 1) by omega) (hXm_spec (m₀ + t)).2.2.1
    exact (hXm_spec (m₀ + (t + 1))).2.2.2 (Xm (m₀ + t)) (hXm_spec (m₀ + t)).1 hcard_eq hsep'
  have hLR_anti_le : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) (Xm (m₀ + t₂)) ⊆
        (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) (Xm (m₀ + t₁)) := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hLR_anti k).trans ih
  let lrCard : ℕ → ℕ := fun t ↦
    ((contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) (Xm (m₀ + t))).ncard
  obtain ⟨t₀, ht₀_stab⟩ := exists_stabilize_of_antitone_nat (f := lrCard) fun t ↦
    Set.ncard_le_ncard (hLR_anti t) (hLR_fin (m₀ + t))
  let mstar : ℕ := m₀ + t₀
  let Xstar : Set (ContractVert F' C₀ J) := Xm mstar
  have hXstar_min : ∀ m ≥ mstar,
      ∀ S : Set (ContractVert F' C₀ J), S.Finite → S.ncard = κf m →
        (contractGraph G F' C₀ J).IsSetSeparator (contractBase F' C₀ J) (liftSet F' C₀ J (L m)) S →
        (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) Xstar ⊆
          (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) S := by
    intro m hm S hS_fin hS_card hS_sep
    obtain ⟨t, rfl⟩ : ∃ t, m = m₀ + t := ⟨m - m₀, by omega⟩
    have ht : t₀ ≤ t := by omega
    have heq_lr : (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) (Xm (m₀ + t)) =
        (contractGraph G F' C₀ J).leftReach (contractBase F' C₀ J) Xstar :=
      Set.eq_of_subset_of_ncard_le (hLR_anti_le ht) (ht₀_stab t ht).ge (hLR_fin mstar)
    rw [← heq_lr]
    exact (hXm_spec (m₀ + t)).2.2.2 S hS_fin hS_card hS_sep
  let I : Finset (Fin N) :=
    J.filter fun r ↦ ∃ hr : r ∈ J, (Sum.inr ⟨r, hr⟩ : ContractVert F' C₀ J) ∈ Xstar
  let J' : Finset (Fin N) := J \ I
  have hsub_J' : J' ⊆ J := Finset.sdiff_subset
  have hJ'_notX : ∀ r ∈ J', ∀ hr : r ∈ J, (Sum.inr ⟨r, hr⟩ : ContractVert F' C₀ J) ∉ Xstar := by
    intro r hrJ' hrJ hin
    exact (Finset.mem_sdiff.mp hrJ').2 (Finset.mem_filter.mpr ⟨hrJ, hrJ, hin⟩)
  have hI_le : I.card ≤ κ₀ := by
    have h1' : I.card ≤ Xstar.ncard :=
      card_le_ncard_of_mem_inr (hXm_spec mstar).1 fun r hrI ↦ (Finset.mem_filter.mp hrI).2
    have h2' : Xstar.ncard = κ₀ := (hXm_spec mstar).2.1.trans (hm₀_stab mstar (by omega))
    omega
  have hJ'_sum : J'.card + I.card = J.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ J)]
  have hJ'_ge : M₀ + d * q + q + 1 ≤ J'.card := by
    have hmul : (d + 1) * q = d * q + q := Nat.succ_mul d q
    omega
  refine ⟨J', hJ'_ge, fun m ↦ ?_⟩
  let m' : ℕ := max m mstar
  have hle_m : (contractGraph G F' C₀ J').minSepCard
      (contractBase F' C₀ J') (liftSet F' C₀ J' (L m')) ≤
      (contractGraph G F' C₀ J').minSepCard
      (contractBase F' C₀ J') (liftSet F' C₀ J' (L m)) :=
    minSepCard_layerShell_anti (fun r _ ↦ hCD r) (le_max_left m mstar)
  suffices κ₀ + 1 ≤ (contractGraph G F' C₀ J').minSepCard
      (contractBase F' C₀ J') (liftSet F' C₀ J' (L m')) by
    change q - d ≤ (contractGraph G F' C₀ J').minSepCard
      (contractBase F' C₀ J') (liftSet F' C₀ J' (L m))
    omega
  by_contra hlt
  push Not at hlt
  have hκm'_eq : κf m' = κ₀ := hm₀_stab m' (by omega)
  obtain ⟨Y, hY_fin, hY_card, hY_sep⟩ :=
    exists_setSeparator_ncard_eq_minSepCard (H := contractGraph G F' C₀ J')
      (B := liftSet F' C₀ J' (L m')) (contractBase_finite F' C₀ J')
  have hY_le : Y.ncard ≤ κf m' := by omega
  have hJ'_gt : κf m' < J'.card := by omega
  obtain ⟨YV, hYV_fin, hYV_le, -, hYV_disjC, hYV_sep⟩ :=
    oneStepDrop_sep_in_G hC₀_conn hC₀_disjF' hC₀_pair hC₀_adj
      (hL_sub m') (hXstar_min m' (le_max_right m mstar)) hsub_J' hJ'_notX hJ'_gt
      hY_fin hY_le hY_sep
  change YV.ncard ≤ κf m' at hYV_le
  let S : Set V := F' ∪ YV
  have hS_fin : S.Finite := hF'.union hYV_fin
  have hS_card : S.ncard ≤ F'.ncard + q := by
    have hu := Set.ncard_union_le F' YV
    change (F' ∪ YV).ncard ≤ F'.ncard + q
    omega
  let U := uniqueInfiniteComp G h1 S hS_fin
  have hcut_le : (S ∪ U)ᶜ.ncard ≤ M₀ := hM₀ S hS_fin hS_card
  have hcut_fin : (S ∪ U)ᶜ.Finite := finite_compl_union_uniqueInfiniteComp hconn h1 hS_fin
  have hex_r : ∃ r ∈ J', ∃ x ∈ C₀ r, x ∈ U := by
    by_contra hno
    push Not at hno
    let pick : J' → hcut_fin.toFinset := fun r ↦
      let x := (hC₀_ne r.1).choose
      have hxC : x ∈ C₀ r.1 := (hC₀_ne r.1).choose_spec
      have hx_notF' : x ∉ F' := Set.disjoint_left.mp (hC₀_disjF' r.1) hxC
      have hx_notYV : x ∉ YV := Set.disjoint_right.mp (hYV_disjC r.1 r.2) hxC
      have hx_notU : x ∉ U := fun h ↦ hno r.1 r.2 x hxC h
      ⟨x, hcut_fin.mem_toFinset.mpr fun h ↦
        h.elim (fun hS ↦ hS.elim hx_notF' hx_notYV) hx_notU⟩
    have hpick_inj : Function.Injective pick := by
      intro r₁ r₂ heq
      by_contra hne
      have hval : (hC₀_ne r₁.1).choose = (hC₀_ne r₂.1).choose := congrArg Subtype.val heq
      exact Set.disjoint_left.mp (hC₀_pair (Subtype.coe_ne_coe.mpr hne))
        (hC₀_ne r₁.1).choose_spec (hval ▸ (hC₀_ne r₂.1).choose_spec)
    have hle := Fintype.card_le_of_injective pick hpick_inj
    rw [Fintype.card_coe, Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hcut_fin] at hle
    omega
  obtain ⟨r, hrJ', x, hxC, hxU⟩ := hex_r
  obtain ⟨z, hzU, hz_notL⟩ := ((uniqueInfiniteComp_infinite h1 hS_fin).sdiff
    (expandLayer_finite (G := G) hD₀_fin m')).nonempty
  obtain ⟨pU⟩ := (uniqueInfiniteComp_connected h1 hS_fin).preconnected ⟨x, hxU⟩ ⟨z, hzU⟩
  let ιU : G.induce U →g G := { toFun := Subtype.val, map_rel' := id }
  let qG : G.Walk x z := pU.map ιU
  have hqG_U : ∀ v ∈ qG.support, v ∈ U := by
    intro v hv
    rw [Walk.support_map] at hv
    rcases List.mem_map.mp hv with ⟨y, -, rfl⟩
    exact y.2
  obtain ⟨a, haL, rW, hrW_U⟩ :=
    walk_first_exit_expandLayer qG (expandLayer_mono (Nat.zero_le m') (hCD r hxC)) hz_notL hqG_U
  obtain ⟨w, hw_supp, hwS⟩ := hYV_sep r hrJ' x hxC a haL rW
  exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hS_fin) hwS (hrW_U w hw_supp)

/-- **Call 1 (Ray-Extended $K_q$-Minor in `G - F'`)**: for any finite set `F'` and `q : ℕ`, there
exist `q` pairwise disjoint, finite, nonempty, connected, pairwise adjacent branch sets `C r` in
`G - F'` together with `q` pairwise disjoint rays `T r` in `G - F'` such that `T r 0 ∈ C r` and
`T r t ∉ C s` for all `t ≥ 1` and all `r, s`. -/
private lemma exists_ray_extended_cliqueMinor {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded)
    (hkm : ∀ m : ℕ, G.HasCliqueMinor m) (F' : Set V) (hF' : F'.Finite) (q : ℕ) :
    ∃ (C : Fin q → Set V) (T : Fin q → G.Ray),
      (∀ r, (C r).Finite) ∧
      (∀ r, (C r).Nonempty) ∧
      (∀ r, (G.induce (C r)).Connected) ∧
      (∀ r, Disjoint (C r) F') ∧
      Pairwise (fun r s ↦ Disjoint (C r) (C s)) ∧
      (∀ r s, r ≠ s → ∃ x ∈ C r, ∃ y ∈ C s, G.Adj x y) ∧
      (∀ r t, (T r).1 t ∉ F') ∧
      Pairwise (fun r s ↦ Disjoint (Set.range (T r).1) (Set.range (T s).1)) ∧
      (∀ r, (T r).1 0 ∈ C r) ∧
      (∀ r s, ∀ t ≥ 1, (T r).1 t ∉ C s) := by
  classical
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  obtain ⟨M₀, hM₀⟩ := exists_bounded_cutoff_of_isOneEnded hvt h1 (F'.ncard + q)
  let N : ℕ := M₀ + q * q + q + 2
  obtain ⟨C₀, hC₀_fin, hC₀_ne, hC₀_conn, hC₀_disjF', hC₀_pair, hC₀_adj⟩ :=
    exists_finite_cliqueMinor_disjoint (hkm (F'.ncard + N)) hF' le_rfl
  let D₀ : Set V := F' ∪ ⋃ r : Fin N, C₀ r
  have hD₀_fin : D₀.Finite := hF'.union (Set.finite_iUnion hC₀_fin)
  have hCD : ∀ r : Fin N, C₀ r ⊆ D₀ := fun r _ hx ↦ .inr (Set.mem_iUnion.mpr ⟨r, hx⟩)
  let L : ℕ → Set V := layerShell G D₀
  have hL_fin : ∀ m, (L m).Finite := layerShell_finite hD₀_fin
  have hdrop : ∀ d (J : Finset (Fin N)),
      (∀ m, q - d ≤ (contractGraph G F' C₀ J).minSepCard
        (contractBase F' C₀ J) (liftSet F' C₀ J (L m))) →
      M₀ + d * q + q + 1 ≤ J.card →
      ∃ Jf : Finset (Fin N), q ≤ Jf.card ∧
        ∀ m, q ≤ (contractGraph G F' C₀ Jf).minSepCard
          (contractBase F' C₀ Jf) (liftSet F' C₀ Jf (L m)) := by
    intro d
    induction d with
    | zero =>
      intro J hmin hcard
      exact ⟨J, by omega, fun m ↦ by simpa using hmin m⟩
    | succ d ih =>
      intro J hmin hcard
      by_cases hall : ∀ m, q ≤ (contractGraph G F' C₀ J).minSepCard
          (contractBase F' C₀ J) (liftSet F' C₀ J (L m))
      · exact ⟨J, by omega, hall⟩
      · push Not at hall
        obtain ⟨J', hJ'_card, hJ'_min⟩ :=
          call1_drop_step hconn h1 hF' hM₀ hC₀_fin hC₀_ne hC₀_conn hC₀_disjF' hC₀_pair hC₀_adj
            hmin hall hcard
        exact ih J' hJ'_min hJ'_card
  obtain ⟨Jf, -, hJf_min⟩ := hdrop q Finset.univ (fun _ ↦ by simp) (by simp [N])
  have hex_paths : ∀ m : ℕ,
      ∃ (a b : Fin q → ContractVert F' C₀ Jf)
        (P : ∀ i, (contractGraph G F' C₀ Jf).Walk (a i) (b i)),
        (∀ i, a i ∈ contractBase F' C₀ Jf) ∧
        (∀ i, b i ∈ liftSet F' C₀ Jf (L m)) ∧
        (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i →
          v ∉ contractBase F' C₀ Jf ∧ v ∉ liftSet F' C₀ Jf (L m)) ∧
        Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := fun m ↦
    hasDisjointPaths_iff.mp <|
      (hasDisjointPaths_iff_le_minSepCard (contractBase_finite F' C₀ Jf)
        (liftSet_finite F' C₀ Jf (hL_fin m)) q).mpr (hJf_min m)
  let aP (m : ℕ) := (hex_paths m).choose
  let bP (m : ℕ) := (hex_paths m).choose_spec.choose
  let PP (m : ℕ) := (hex_paths m).choose_spec.choose_spec.choose
  have hPspec (m : ℕ) := (hex_paths m).choose_spec.choose_spec.choose_spec
  obtain ⟨hLF⟩ := nonempty_locallyFinite_contractGraph G F' C₀ Jf fun r _ ↦ hC₀_fin r
  let _ : (contractGraph G F' C₀ Jf).LocallyFinite := hLF
  have hPlen : ∀ m j, m + 1 ≤ (PP m j).length := by
    intro m j
    by_contra hlt
    push Not at hlt
    have haL : inLayer G F' D₀ C₀ Jf 0 (aP m j) := by
      have haB := (hPspec m).1 j
      rw [mem_contractBase_iff] at haB
      rcases haB with ⟨r, hr⟩
      change inLayer G F' D₀ C₀ Jf 0 ((hex_paths m).choose j)
      rw [← hr]; trivial
    have hbL := walk_end_inLayer (fun r _ ↦ hCD r) (PP m j) haL
    rw [Nat.zero_add] at hbL
    have hbM := (hPspec m).2.1 j
    rw [mem_liftSet_iff] at hbM
    rcases hbM with ⟨x, hx_eq, hxL⟩
    have hbL' : inLayer G F' D₀ C₀ Jf (PP m j).length (.inl x) := hx_eq ▸ hbL
    exact hxL.2 (expandLayer_mono (Nat.lt_succ_iff.mp hlt) hbL')
  have hPnoB : ∀ m j, ∀ v ∈ (PP m j).support, v ≠ aP m j → v ∉ contractBase F' C₀ Jf := by
    intro m j v hv hva
    by_cases hvb : v = bP m j
    · subst hvb
      have hbM := (hPspec m).2.1 j
      rw [mem_liftSet_iff] at hbM
      rcases hbM with ⟨x, hx_eq, -⟩
      rw [mem_contractBase_iff]
      rintro ⟨r, hr⟩
      exact Sum.inr_ne_inl (hr.trans hx_eq)
    · exact ((hPspec m).2.2.2.1 j v hv hva hvb).1
  obtain ⟨Q, hQ_start, hQ_tail, hQ_disj⟩ :=
    exists_disjoint_rays_from_finite_base (contractBase_finite F' C₀ Jf) q aP bP PP
      (fun m j ↦ (hPspec m).1 j) (fun m j ↦ (hPspec m).2.2.1 j) hPlen hPnoB
      (fun m ↦ (hPspec m).2.2.2.2)
  have hQ_inr : ∀ j : Fin q, ∃ r : {r : Fin N // r ∈ Jf}, Sum.inr r = (Q j).1 0 :=
    fun j ↦ (mem_contractBase_iff).mp (hQ_start j)
  let sIdx (j : Fin q) : {r : Fin N // r ∈ Jf} := (hQ_inr j).choose
  have hsIdx_eq (j : Fin q) : (Q j).1 0 = Sum.inr (sIdx j) := (hQ_inr j).choose_spec.symm
  have hsIdx_inj : Function.Injective (fun j ↦ (sIdx j).1) := by
    intro i j hij
    by_contra hne
    have heq : (Q i).1 0 = (Q j).1 0 := by
      rw [hsIdx_eq i, hsIdx_eq j]
      exact congrArg Sum.inr (Subtype.ext hij)
    exact Set.disjoint_left.mp (hQ_disj hne) ⟨0, rfl⟩ ⟨0, heq.symm⟩
  have hQ_inl : ∀ j (t : ℕ), ∃ x : OrdVert F' C₀ Jf, (Q j).1 (t + 1) = Sum.inl x := by
    intro j t
    cases h : (Q j).1 (t + 1) with
    | inl x => exact ⟨x, rfl⟩
    | inr r =>
      exact (hQ_tail j (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
        ((mem_contractBase_iff).mpr ⟨r, h.symm⟩)).elim
  let wVert (j : Fin q) (t : ℕ) : OrdVert F' C₀ Jf := (hQ_inl j t).choose
  have hwVert_eq (j : Fin q) (t : ℕ) : (Q j).1 (t + 1) = Sum.inl (wVert j t) :=
    (hQ_inl j t).choose_spec
  have hfirst_adj : ∀ j : Fin q, ∃ x ∈ C₀ (sIdx j).1, G.Adj x (wVert j 0).1 := by
    intro j
    have hadj := (Q j).adj 0
    rw [hsIdx_eq j, hwVert_eq j 0, contractGraph_adj_inr_inl] at hadj
    exact hadj
  let Tfun (j : Fin q) : ℕ → V
    | 0 => (hfirst_adj j).choose
    | t + 1 => (wVert j t).1
  have hT_ray : ∀ j : Fin q, G.IsRay (Tfun j) := by
    intro j
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ ht
      cases t₁ with
      | zero =>
        cases t₂ with
        | zero => rfl
        | succ t₂ =>
          dsimp only [Tfun] at ht
          have hmem : (wVert j t₂).1 ∈ C₀ (sIdx j).1 := ht ▸ (hfirst_adj j).choose_spec.1
          exact ((wVert j t₂).2.2 (sIdx j).1 (sIdx j).2 hmem).elim
      | succ t₁ =>
        cases t₂ with
        | zero =>
          dsimp only [Tfun] at ht
          have hmem : (wVert j t₁).1 ∈ C₀ (sIdx j).1 := ht.symm ▸ (hfirst_adj j).choose_spec.1
          exact ((wVert j t₁).2.2 (sIdx j).1 (sIdx j).2 hmem).elim
        | succ t₂ =>
          dsimp only [Tfun] at ht
          have hQeq : (Q j).1 (t₁ + 1) = (Q j).1 (t₂ + 1) := by
            rw [hwVert_eq j t₁, hwVert_eq j t₂]
            exact congrArg Sum.inl (Subtype.ext ht)
          exact (Q j).injective hQeq
    · intro t
      cases t with
      | zero => exact (hfirst_adj j).choose_spec.2
      | succ t =>
        have hadj := (Q j).adj (t + 1)
        rw [hwVert_eq j t, hwVert_eq j (t + 1), contractGraph_adj_inl_inl] at hadj
        exact hadj
  refine ⟨fun j ↦ C₀ (sIdx j).1, fun j ↦ ⟨Tfun j, hT_ray j⟩,
    fun j ↦ hC₀_fin (sIdx j).1,
    fun j ↦ hC₀_ne (sIdx j).1,
    fun j ↦ hC₀_conn (sIdx j).1,
    fun j ↦ hC₀_disjF' (sIdx j).1,
    fun i j hij ↦ hC₀_pair (hsIdx_inj.ne hij),
    fun i j hij ↦ hC₀_adj _ _ (hsIdx_inj.ne hij),
    ?_, ?_, ?_, ?_⟩
  · intro j t
    cases t with
    | zero => exact Set.disjoint_left.mp (hC₀_disjF' (sIdx j).1) (hfirst_adj j).choose_spec.1
    | succ t => exact (wVert j t).2.1
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, heq⟩
    cases t₁ with
    | zero =>
      cases t₂ with
      | zero =>
        dsimp only [Tfun] at heq
        exact Set.disjoint_left.mp (hC₀_pair (hsIdx_inj.ne hij))
          (hfirst_adj i).choose_spec.1 (heq ▸ (hfirst_adj j).choose_spec.1)
      | succ t₂ =>
        dsimp only [Tfun] at heq
        exact (wVert j t₂).2.2 (sIdx i).1 (sIdx i).2 (heq ▸ (hfirst_adj i).choose_spec.1)
    | succ t₁ =>
      cases t₂ with
      | zero =>
        dsimp only [Tfun] at heq
        exact (wVert i t₁).2.2 (sIdx j).1 (sIdx j).2 (heq.symm ▸ (hfirst_adj j).choose_spec.1)
      | succ t₂ =>
        dsimp only [Tfun] at heq
        have hQeq : (Q i).1 (t₁ + 1) = (Q j).1 (t₂ + 1) := by
          rw [hwVert_eq i t₁, hwVert_eq j t₂]
          exact congrArg Sum.inl (Subtype.ext heq.symm)
        exact Set.disjoint_left.mp (hQ_disj hij) ⟨t₁ + 1, rfl⟩ ⟨t₂ + 1, hQeq.symm⟩
  · intro j
    exact (hfirst_adj j).choose_spec.1
  · intro i j t ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact (wVert i t').2.2 (sIdx j).1 (sIdx j).2

end CallOne

/-! ### 3. Call 2, Inductive Stage Construction, and Main Theorem -/

section StageConstruction

variable {V : Type u}

/-- Finite stage `k` of the inductive $K_\infty$-minor construction: `k` finite, nonempty,
connected, pairwise disjoint, pairwise adjacent branch sets `B i` together with `k` pairwise
disjoint rays `R i` starting in `B i` and thereafter avoiding `⋃ j, B j`. -/
private structure CliqueStage (G : SimpleGraph V) (k : ℕ) where
  B : Fin k → Set V
  R : Fin k → G.Ray
  B_fin : ∀ i, (B i).Finite
  B_ne : ∀ i, (B i).Nonempty
  B_conn : ∀ i, (G.induce (B i)).Connected
  B_disj : Pairwise fun i j ↦ Disjoint (B i) (B j)
  B_adj : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y
  R_disj : Pairwise fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)
  R_start : ∀ i, (R i).1 0 ∈ B i
  R_tail_disj : ∀ i j, ∀ t ≥ 1, (R i).1 t ∉ B j

private def stageZero (G : SimpleGraph V) : CliqueStage G 0 where
  B := Fin.elim0
  R := Fin.elim0
  B_fin i := i.elim0
  B_ne i := i.elim0
  B_conn i := i.elim0
  B_disj i := i.elim0
  B_adj i := i.elim0
  R_disj i := i.elim0
  R_start i := i.elim0
  R_tail_disj i := i.elim0

/-- Single drop step for Call 2: if `κ(J) < k`, dropping indices of the canonical min-reach
separator strictly increases connectivity in `H_{J'}` against `liftSet A`. -/
private lemma call2_drop_step {G : SimpleGraph V} [G.LocallyFinite] (h1 : G.IsOneEnded)
    {k q d : ℕ} (st : CliqueStage G k)
    {Chat : Fin q → Set V}
    (hChat_inf : ∀ r, (Chat r).Infinite)
    (hChat_conn : ∀ r, (G.induce (Chat r)).Connected)
    (hChat_disjFk : ∀ r, Disjoint (Chat r) (⋃ i : Fin k, st.B i))
    (hChat_pair : Pairwise fun r s ↦ Disjoint (Chat r) (Chat s))
    (hChat_adj : ∀ r s, r ≠ s → ∃ x ∈ Chat r, ∃ y ∈ Chat s, G.Adj x y)
    {J : Finset (Fin q)}
    (hA_sub : ∀ x ∈ Set.range (fun i : Fin k ↦ (st.R i).1 1),
      x ∉ (⋃ i : Fin k, st.B i) ∧ ∀ r ∈ J, x ∉ Chat r)
    (hmin : k - (d + 1) ≤ (contractGraph G (⋃ i : Fin k, st.B i) Chat J).minSepCard
      (contractBase (⋃ i : Fin k, st.B i) Chat J)
      (liftSet (⋃ i : Fin k, st.B i) Chat J (Set.range fun i : Fin k ↦ (st.R i).1 1)))
    (hlt_k : (contractGraph G (⋃ i : Fin k, st.B i) Chat J).minSepCard
      (contractBase (⋃ i : Fin k, st.B i) Chat J)
      (liftSet (⋃ i : Fin k, st.B i) Chat J (Set.range fun i : Fin k ↦ (st.R i).1 1)) < k)
    (hcard : (d + 1) * k + k + 2 ≤ J.card) :
    ∃ J' : Finset (Fin q), J' ⊆ J ∧ d * k + k + 2 ≤ J'.card ∧
      k - d ≤ (contractGraph G (⋃ i : Fin k, st.B i) Chat J').minSepCard
        (contractBase (⋃ i : Fin k, st.B i) Chat J')
        (liftSet (⋃ i : Fin k, st.B i) Chat J' (Set.range fun i : Fin k ↦ (st.R i).1 1)) := by
  classical
  let Fk : Set V := ⋃ i : Fin k, st.B i
  have hFk_fin : Fk.Finite := Set.finite_iUnion st.B_fin
  let a : Fin k → V := fun i ↦ (st.R i).1 1
  let A : Set V := Set.range a
  have hA_fin : A.Finite := Set.finite_range a
  let κ := (contractGraph G Fk Chat J).minSepCard (contractBase Fk Chat J) (liftSet Fk Chat J A)
  change k - (d + 1) ≤ κ at hmin
  change κ < k at hlt_k
  obtain ⟨Xstar, hX_fin, hX_card, _, hX_min⟩ :=
    exists_minLeftReach_minSeparator (H := contractGraph G Fk Chat J)
      (contractBase_finite Fk Chat J) (liftSet_finite Fk Chat J hA_fin)
  let I : Finset (Fin q) :=
    J.filter fun r ↦ ∃ hr : r ∈ J, (Sum.inr ⟨r, hr⟩ : ContractVert Fk Chat J) ∈ Xstar
  let J' : Finset (Fin q) := J \ I
  have hsub_J' : J' ⊆ J := Finset.sdiff_subset
  have hJ'_notX : ∀ r ∈ J', ∀ hr : r ∈ J, (Sum.inr ⟨r, hr⟩ : ContractVert Fk Chat J) ∉ Xstar := by
    intro r hrJ' hrJ hin
    exact (Finset.mem_sdiff.mp hrJ').2 (Finset.mem_filter.mpr ⟨hrJ, hrJ, hin⟩)
  have hI_le : I.card ≤ κ := by
    have h1' : I.card ≤ Xstar.ncard :=
      card_le_ncard_of_mem_inr hX_fin fun r hrI ↦ (Finset.mem_filter.mp hrI).2
    exact h1'.trans hX_card.le
  have hJ'_sum : J'.card + I.card = J.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ J)]
  have hJ'_ge : d * k + k + 2 ≤ J'.card := by
    have hmul : (d + 1) * k = d * k + k := Nat.succ_mul d k
    omega
  have hJ'_inc : κ + 1 ≤ (contractGraph G Fk Chat J').minSepCard
      (contractBase Fk Chat J') (liftSet Fk Chat J' A) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨Y, hY_fin, hY_card, hY_sep⟩ :=
      exists_setSeparator_ncard_eq_minSepCard (H := contractGraph G Fk Chat J')
        (B := liftSet Fk Chat J' A) (contractBase_finite Fk Chat J')
    have hY_le : Y.ncard ≤ κ := by omega
    have hJ'_gt : κ < J'.card := by omega
    obtain ⟨YV, hYV_fin, hYV_le, -, hYV_disjC, hYV_sep⟩ :=
      oneStepDrop_sep_in_G hChat_conn hChat_disjFk hChat_pair hChat_adj
        hA_sub hX_min hsub_J' hJ'_notX hJ'_gt hY_fin hY_le hY_sep
    change YV.ncard ≤ κ at hYV_le
    let S : Set V := Fk ∪ YV
    have hS_fin : S.Finite := hFk_fin.union hYV_fin
    let U := uniqueInfiniteComp G h1 S hS_fin
    let tailRay : Fin k → G.Ray := fun i ↦
      ⟨fun t ↦ (st.R i).1 (t + 1),
        fun t₁ t₂ h ↦ Nat.succ.inj ((st.R i).injective h),
        fun t ↦ (st.R i).adj (t + 1)⟩
    have hex_i : ∃ i : Fin k, Disjoint (Set.range (tailRay i).1) YV := by
      by_contra hall
      push Not at hall
      have hwit : ∀ i : Fin k, ∃ v, v ∈ Set.range (tailRay i).1 ∧ v ∈ YV :=
        fun i ↦ Set.not_disjoint_iff.mp (hall i)
      let f : Fin k → hYV_fin.toFinset := fun i ↦
        ⟨(hwit i).choose, hYV_fin.mem_toFinset.mpr (hwit i).choose_spec.2⟩
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ heq
        by_contra hne
        have hval := congrArg Subtype.val heq
        rcases (hwit i₁).choose_spec.1 with ⟨t₁, ht₁⟩
        rcases (hwit i₂).choose_spec.1 with ⟨t₂, ht₂⟩
        exact Set.disjoint_left.mp (st.R_disj hne)
          ⟨t₁ + 1, ht₁⟩ ⟨t₂ + 1, ht₂.trans hval.symm⟩
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card YV hYV_fin] at hle
      omega
    obtain ⟨i₀, hi₀_disj⟩ := hex_i
    have htail_disjS : Disjoint (Set.range (tailRay i₀).1) S := by
      rw [Set.disjoint_union_right]
      refine ⟨?_, hi₀_disj⟩
      rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ hmem
      rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
      exact st.R_tail_disj i₀ j (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) hj
    have htail_sub_U : Set.range (tailRay i₀).1 ⊆ U :=
      subset_uniqueInfiniteComp_of_infinite_connected h1 hS_fin htail_disjS
        (tailRay i₀).connected_induce_range
        (Set.infinite_range_of_injective (tailRay i₀).injective)
    have ha_mem_U : a i₀ ∈ U := htail_sub_U ⟨0, rfl⟩
    obtain ⟨r₀, hr₀J'⟩ : J'.Nonempty := Finset.card_pos.mp (by omega)
    have hChat_disjS : Disjoint (Chat r₀) S := by
      rw [Set.disjoint_union_right]
      exact ⟨hChat_disjFk r₀, (hYV_disjC r₀ hr₀J').symm⟩
    have hChat_sub_U : Chat r₀ ⊆ U :=
      subset_uniqueInfiniteComp_of_infinite_connected h1 hS_fin hChat_disjS
        (hChat_conn r₀) (hChat_inf r₀)
    obtain ⟨x₀, hx₀C⟩ := (hChat_inf r₀).nonempty
    obtain ⟨pU⟩ :=
      (uniqueInfiniteComp_connected h1 hS_fin).preconnected ⟨x₀, hChat_sub_U hx₀C⟩
        ⟨a i₀, ha_mem_U⟩
    let ιU : G.induce U →g G := { toFun := Subtype.val, map_rel' := id }
    let qG : G.Walk x₀ (a i₀) := pU.map ιU
    obtain ⟨w, hw_supp, hwS⟩ := hYV_sep r₀ hr₀J' x₀ hx₀C (a i₀) ⟨i₀, rfl⟩ qG
    rw [Walk.support_map] at hw_supp
    rcases List.mem_map.mp hw_supp with ⟨y, -, rfl⟩
    exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hS_fin) hwS y.2
  refine ⟨J', hsub_J', hJ'_ge, ?_⟩
  change k - d ≤ (contractGraph G Fk Chat J').minSepCard
    (contractBase Fk Chat J') (liftSet Fk Chat J' A)
  omega

/-- Assemble `CliqueStage G (k + 1)` from stage `k`, the ray-extended $K_q$-minor `(C, T)`,
and the extracted connector walks `WOf` and fresh index `rNew`. -/
private noncomputable def buildNextStage {G : SimpleGraph V} {k q : ℕ} (st : CliqueStage G k)
    {C : Fin q → Set V} {T : Fin q → G.Ray}
    (hC_fin : ∀ r, (C r).Finite) (hC_ne : ∀ r, (C r).Nonempty)
    (hC_conn : ∀ r, (G.induce (C r)).Connected)
    (hC_adj : ∀ r s, r ≠ s → ∃ x ∈ C r, ∃ y ∈ C s, G.Adj x y)
    (hT_notFk : ∀ r t, (T r).1 t ∉ ⋃ i : Fin k, st.B i)
    (hT_pair : Pairwise fun r s ↦ Disjoint (Set.range (T r).1) (Set.range (T s).1))
    (hT_start : ∀ r, (T r).1 0 ∈ C r)
    (hT_tail : ∀ r s, ∀ t ≥ 1, (T r).1 t ∉ C s)
    (hChat_disjFk : ∀ r, Disjoint (C r ∪ Set.range (T r).1) (⋃ i : Fin k, st.B i))
    (hChat_pair : Pairwise fun r s ↦
      Disjoint (C r ∪ Set.range (T r).1) (C s ∪ Set.range (T s).1))
    {Jf : Finset (Fin q)} {rOf : Fin k → {r : Fin q // r ∈ Jf}}
    {xOf wOf : Fin k → V} (WOf : ∀ i : Fin k, G.Walk (xOf i) ((st.R i).1 1))
    (hwOf_Chat : ∀ i, wOf i ∈ C (rOf i).1 ∪ Set.range (T (rOf i).1).1)
    (hwx_adj : ∀ i, G.Adj (wOf i) (xOf i))
    (hW_notFk : ∀ i z, z ∈ (WOf i).support → z ∉ ⋃ j : Fin k, st.B j)
    (hW_notChat : ∀ i z, z ∈ (WOf i).support → ∀ r ∈ Jf, z ∉ C r ∪ Set.range (T r).1)
    (hW_pair : Pairwise fun i₁ i₂ : Fin k ↦
      Disjoint {v : V | v ∈ (WOf i₁).support} {v : V | v ∈ (WOf i₂).support})
    (hrOf_inj : Function.Injective fun i ↦ (rOf i).1)
    {rNew : Fin q} (hrNew_Jf : rNew ∈ Jf) (hrNew_fresh : ∀ i : Fin k, (rOf i).1 ≠ rNew) :
    { st' : CliqueStage G (k + 1) // ∀ i : Fin k, st.B i ⊆ st'.B i.castSucc } := by
  classical
  let Chat : Fin q → Set V := fun r ↦ C r ∪ Set.range (T r).1
  let rAll : Fin (k + 1) → Fin q := Fin.snoc (fun i ↦ (rOf i).1) rNew
  have hrAll_Jf : ∀ p : Fin (k + 1), rAll p ∈ Jf := fun p ↦ by
    induction p using Fin.lastCases with
    | last => simpa [rAll] using hrNew_Jf
    | cast i => simp [rAll]
  have hrAll_inj : Function.Injective rAll := by
    intro p₁ p₂ hp
    induction p₁ using Fin.lastCases with
    | last =>
      induction p₂ using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [rAll, Fin.snoc_last, Fin.snoc_castSucc] at hp
        exact (hrNew_fresh j hp.symm).elim
    | cast i =>
      induction p₂ using Fin.lastCases with
      | last =>
        simp only [rAll, Fin.snoc_last, Fin.snoc_castSucc] at hp
        exact (hrNew_fresh i hp).elim
      | cast j =>
        simp only [rAll, Fin.snoc_castSucc] at hp
        exact congrArg Fin.castSucc (hrOf_inj hp)
  let mOf (i : Fin k) : ℕ :=
    if h : ∃ t : ℕ, (T (rOf i).1).1 t = wOf i then h.choose else 0
  let pref (i : Fin k) : Set V := {v : V | ∃ t ≤ mOf i, (T (rOf i).1).1 t = v}
  have hpref_fin : ∀ i, (pref i).Finite := fun i ↦ by
    have heq : pref i = (T (rOf i).1).1 '' Set.Iic (mOf i) := by ext v; simp [pref]
    rw [heq]
    exact (Set.finite_Iic (mOf i)).image _
  have hpref_sub_Chat : ∀ i, pref i ⊆ Chat (rOf i).1 := by
    rintro i _ ⟨t, -, rfl⟩; exact .inr ⟨t, rfl⟩
  have hwOf_mem : ∀ i, wOf i ∈ C (rOf i).1 ∪ pref i := by
    intro i
    by_cases h : ∃ t : ℕ, (T (rOf i).1).1 t = wOf i
    · refine .inr ⟨mOf i, le_rfl, ?_⟩
      dsimp only [mOf]
      rw [dite_eq_left h]
      exact h.choose_spec
    · exact .inl ((hwOf_Chat i).resolve_right h)
  let B' : Fin (k + 1) → Set V := Fin.snoc
    (fun i : Fin k ↦ (st.B i ∪ {v : V | v ∈ (WOf i).support}) ∪ (C (rOf i).1 ∪ pref i))
    (C rNew)
  have hB'_last : B' (Fin.last k) = C rNew := Fin.snoc_last _ _
  have hB'_cast (i : Fin k) :
      B' i.castSucc = (st.B i ∪ {v : V | v ∈ (WOf i).support}) ∪ (C (rOf i).1 ∪ pref i) :=
    Fin.snoc_castSucc _ _ i
  let R' : Fin (k + 1) → G.Ray := Fin.snoc
    (fun i : Fin k ↦
      ⟨fun t ↦ (T (rOf i).1).1 (mOf i + t),
        fun t₁ t₂ h ↦ Nat.add_left_cancel ((T (rOf i).1).injective h),
        fun t ↦ (T (rOf i).1).adj (mOf i + t)⟩)
    (T rNew)
  have hR'_sub_T : ∀ p : Fin (k + 1), Set.range (R' p).1 ⊆ Set.range (T (rAll p)).1 := by
    intro p
    induction p using Fin.lastCases with
    | last => simp [R', rAll]
    | cast i =>
      rintro _ ⟨t, rfl⟩
      simp only [R', rAll, Fin.snoc_castSucc]
      exact ⟨mOf i + t, rfl⟩
  have hC_sub_B' : ∀ p : Fin (k + 1), C (rAll p) ⊆ B' p := by
    intro p
    induction p using Fin.lastCases with
    | last => simp [B', rAll]
    | cast i =>
      rw [hB'_cast i]
      simp only [rAll, Fin.snoc_castSucc]
      exact Set.subset_union_left.trans Set.subset_union_right
  refine ⟨⟨B', R', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · intro p
    induction p using Fin.lastCases with
    | last => rw [hB'_last]; exact hC_fin rNew
    | cast i =>
      rw [hB'_cast i]
      exact ((st.B_fin i).union (WOf i).support.finite_toSet).union
        ((hC_fin (rOf i).1).union (hpref_fin i))
  · intro p
    exact (hC_ne (rAll p)).mono (hC_sub_B' p)
  · intro p
    induction p using Fin.lastCases with
    | last => rw [hB'_last]; exact hC_conn rNew
    | cast i =>
      rw [hB'_cast i]
      have h12 : (G.induce (st.B i ∪ {v : V | v ∈ (WOf i).support})).Connected :=
        connected_induce_union_of_adj (st.B_conn i) (connected_induce_walk_support (WOf i))
          (st.R_start i) (WOf i).end_mem_support ((st.R i).adj 0)
      have h34 : (G.induce (C (rOf i).1 ∪ pref i)).Connected :=
        connected_induce_union_of_inter (hC_conn (rOf i).1)
          (connected_induce_ray_prefix (T (rOf i).1) (mOf i))
          (hT_start (rOf i).1) ⟨0, Nat.zero_le _, rfl⟩
      exact connected_induce_union_of_adj h12 h34
        (.inr (WOf i).start_mem_support) (hwOf_mem i) (hwx_adj i).symm
  · intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    induction p₁ using Fin.lastCases with
    | last =>
      induction p₂ using Fin.lastCases with
      | last => exact hne rfl
      | cast j =>
        rw [hB'_last] at hz₁; rw [hB'_cast j] at hz₂
        rcases hz₂ with (hzB | hzW) | (hzC | hzP)
        · exact Set.disjoint_left.mp (hChat_disjFk rNew) (.inl hz₁) (Set.mem_iUnion.mpr ⟨j, hzB⟩)
        · exact hW_notChat j z hzW rNew hrNew_Jf (.inl hz₁)
        · exact Set.disjoint_left.mp (hChat_pair (hrNew_fresh j).symm) (.inl hz₁) (.inl hzC)
        · exact Set.disjoint_left.mp (hChat_pair (hrNew_fresh j).symm)
            (.inl hz₁) (hpref_sub_Chat j hzP)
    | cast i =>
      induction p₂ using Fin.lastCases with
      | last =>
        rw [hB'_cast i] at hz₁; rw [hB'_last] at hz₂
        rcases hz₁ with (hzB | hzW) | (hzC | hzP)
        · exact Set.disjoint_left.mp (hChat_disjFk rNew) (.inl hz₂) (Set.mem_iUnion.mpr ⟨i, hzB⟩)
        · exact hW_notChat i z hzW rNew hrNew_Jf (.inl hz₂)
        · exact Set.disjoint_left.mp (hChat_pair (hrNew_fresh i)) (.inl hzC) (.inl hz₂)
        · exact Set.disjoint_left.mp (hChat_pair (hrNew_fresh i))
            (hpref_sub_Chat i hzP) (.inl hz₂)
      | cast j =>
        have hij : i ≠ j := fun h ↦ hne (congrArg Fin.castSucc h)
        rw [hB'_cast i] at hz₁; rw [hB'_cast j] at hz₂
        have hz₁Chat : z ∈ C (rOf i).1 ∪ pref i → z ∈ Chat (rOf i).1 :=
          fun h ↦ h.elim Or.inl fun hP ↦ hpref_sub_Chat i hP
        have hz₂Chat : z ∈ C (rOf j).1 ∪ pref j → z ∈ Chat (rOf j).1 :=
          fun h ↦ h.elim Or.inl fun hP ↦ hpref_sub_Chat j hP
        rcases hz₁ with (hzB₁ | hzW₁) | hzCP₁ <;> rcases hz₂ with (hzB₂ | hzW₂) | hzCP₂
        · exact Set.disjoint_left.mp (st.B_disj hij) hzB₁ hzB₂
        · exact hW_notFk j z hzW₂ (Set.mem_iUnion.mpr ⟨i, hzB₁⟩)
        · exact Set.disjoint_left.mp (hChat_disjFk (rOf j).1) (hz₂Chat hzCP₂)
            (Set.mem_iUnion.mpr ⟨i, hzB₁⟩)
        · exact hW_notFk i z hzW₁ (Set.mem_iUnion.mpr ⟨j, hzB₂⟩)
        · exact Set.disjoint_left.mp (hW_pair hij) hzW₁ hzW₂
        · exact hW_notChat i z hzW₁ (rOf j).1 (rOf j).2 (hz₂Chat hzCP₂)
        · exact Set.disjoint_left.mp (hChat_disjFk (rOf i).1) (hz₁Chat hzCP₁)
            (Set.mem_iUnion.mpr ⟨j, hzB₂⟩)
        · exact hW_notChat j z hzW₂ (rOf i).1 (rOf i).2 (hz₁Chat hzCP₁)
        · exact Set.disjoint_left.mp (hChat_pair (hrOf_inj.ne hij))
            (hz₁Chat hzCP₁) (hz₂Chat hzCP₂)
  · intro p₁ p₂ hne
    obtain ⟨x, hx, y, hy, hxy⟩ := hC_adj (rAll p₁) (rAll p₂) (hrAll_inj.ne hne)
    exact ⟨x, hC_sub_B' p₁ hx, y, hC_sub_B' p₂ hy, hxy⟩
  · intro p₁ p₂ hne
    exact (hT_pair (hrAll_inj.ne hne)).mono (hR'_sub_T p₁) (hR'_sub_T p₂)
  · intro p
    induction p using Fin.lastCases with
    | last => rw [hB'_last]; simpa [R'] using hT_start rNew
    | cast i =>
      rw [hB'_cast i]
      simp only [R', Fin.snoc_castSucc]
      exact .inr (.inr ⟨mOf i, le_rfl, rfl⟩)
  · intro p₁ p₂ t ht hz
    have hz_in_Chat : (R' p₁).1 t ∈ Chat (rAll p₁) := .inr (hR'_sub_T p₁ ⟨t, rfl⟩)
    by_cases hpeq : p₁ = p₂
    · subst hpeq
      induction p₁ using Fin.lastCases with
      | last =>
        rw [hB'_last] at hz
        simp only [R', Fin.snoc_last] at hz
        exact hT_tail rNew rNew t ht hz
      | cast i =>
        rw [hB'_cast i] at hz
        simp only [R', Fin.snoc_castSucc] at hz
        rcases hz with (hzB | hzW) | (hzC | hzP)
        · exact hT_notFk (rOf i).1 (mOf i + t) (Set.mem_iUnion.mpr ⟨i, hzB⟩)
        · exact hW_notChat i _ hzW (rOf i).1 (rOf i).2 (.inr ⟨mOf i + t, rfl⟩)
        · exact hT_tail (rOf i).1 (rOf i).1 (mOf i + t) (by omega) hzC
        · rcases hzP with ⟨s, hs_le, hs_eq⟩
          have heq := (T (rOf i).1).injective hs_eq
          omega
    · induction p₂ using Fin.lastCases with
      | last =>
        rw [hB'_last] at hz
        have hne : rAll p₁ ≠ rNew := by
          have := hrAll_inj.ne hpeq
          simpa [rAll] using this
        exact Set.disjoint_left.mp (hChat_pair hne) hz_in_Chat (.inl hz)
      | cast j =>
        rw [hB'_cast j] at hz
        have hne : rAll p₁ ≠ (rOf j).1 := by
          have := hrAll_inj.ne hpeq
          simpa [rAll] using this
        rcases hz with (hzB | hzW) | (hzC | hzP)
        · exact Set.disjoint_left.mp (hChat_disjFk (rAll p₁)) hz_in_Chat
            (Set.mem_iUnion.mpr ⟨j, hzB⟩)
        · exact hW_notChat j _ hzW (rAll p₁) (hrAll_Jf p₁) hz_in_Chat
        · exact Set.disjoint_left.mp (hChat_pair hne) hz_in_Chat (.inl hzC)
        · exact Set.disjoint_left.mp (hChat_pair hne) hz_in_Chat (hpref_sub_Chat j hzP)
  · change st.B i ⊆ B' i.castSucc
    rw [hB'_cast i]
    exact Set.subset_union_left.trans Set.subset_union_left

/-- Advance a `CliqueStage G k` to a `CliqueStage G (k + 1)` while enlarging every existing branch
set (`st.B i ⊆ st'.B i.castSucc`). -/
private lemma exists_stageStep {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded)
    (hkm : ∀ m : ℕ, G.HasCliqueMinor m) (k : ℕ) (st : CliqueStage G k) :
    ∃ st' : CliqueStage G (k + 1), ∀ i : Fin k, st.B i ⊆ st'.B i.castSucc := by
  classical
  let Fk : Set V := ⋃ i : Fin k, st.B i
  have hFk_fin : Fk.Finite := Set.finite_iUnion st.B_fin
  let a : Fin k → V := fun i ↦ (st.R i).1 1
  have ha_notFk : ∀ i : Fin k, a i ∉ Fk := by
    intro i hi
    rcases Set.mem_iUnion.mp hi with ⟨j, hj⟩
    exact st.R_tail_disj i j 1 le_rfl hj
  let A : Set V := Set.range a
  have hA_fin : A.Finite := Set.finite_range a
  let Fk' : Set V := Fk ∪ A
  have hFk'_fin : Fk'.Finite := hFk_fin.union hA_fin
  let q : ℕ := k * k + k + 2
  obtain ⟨C, T, hC_fin, hC_ne, hC_conn, hC_disjF', hC_pair, hC_adj,
      hT_notF', hT_pair, hT_start, hT_tail⟩ :=
    exists_ray_extended_cliqueMinor hvt h1 hkm Fk' hFk'_fin q
  let Chat : Fin q → Set V := fun r ↦ C r ∪ Set.range (T r).1
  have hChat_inf : ∀ r, (Chat r).Infinite := fun r ↦
    (Set.infinite_range_of_injective (T r).injective).mono Set.subset_union_right
  have hChat_conn : ∀ r, (G.induce (Chat r)).Connected := fun r ↦
    connected_induce_union_of_inter (hC_conn r) (T r).connected_induce_range (hT_start r) ⟨0, rfl⟩
  have hChat_disjF' : ∀ r, Disjoint (Chat r) Fk' := by
    intro r
    rw [Set.disjoint_union_left]
    refine ⟨hC_disjF' r, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ hmem
    exact hT_notF' r t hmem
  have hChat_disjFk : ∀ r, Disjoint (Chat r) Fk := fun r ↦
    (hChat_disjF' r).mono_right Set.subset_union_left
  have hChat_pair : Pairwise fun r s ↦ Disjoint (Chat r) (Chat s) := by
    intro r s hrs
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hC_pair hrs, ?_⟩, ⟨?_, hT_pair hrs⟩⟩
    · rw [Set.disjoint_right]
      rintro _ ⟨t, rfl⟩ hxC
      cases t with
      | zero => exact Set.disjoint_left.mp (hC_pair hrs) hxC (hT_start s)
      | succ t => exact hT_tail s r (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) hxC
    · rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ hxC
      cases t with
      | zero => exact Set.disjoint_left.mp (hC_pair hrs) (hT_start r) hxC
      | succ t => exact hT_tail r s (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) hxC
  have hChat_adj : ∀ r s, r ≠ s → ∃ x ∈ Chat r, ∃ y ∈ Chat s, G.Adj x y := fun r s hrs ↦
    let ⟨x, hx, y, hy, hxy⟩ := hC_adj r s hrs
    ⟨x, .inl hx, y, .inl hy, hxy⟩
  have hA_sub : ∀ (J : Finset (Fin q)), ∀ x ∈ A, x ∉ Fk ∧ ∀ r ∈ J, x ∉ Chat r := by
    rintro J _ ⟨i, rfl⟩
    exact ⟨ha_notFk i, fun r _ hmem ↦ Set.disjoint_left.mp (hChat_disjF' r) hmem (.inr ⟨i, rfl⟩)⟩
  have hdrop2 : ∀ d (J : Finset (Fin q)),
      k - d ≤ (contractGraph G Fk Chat J).minSepCard
        (contractBase Fk Chat J) (liftSet Fk Chat J A) →
      d * k + k + 2 ≤ J.card →
      ∃ Jf : Finset (Fin q), k + 1 ≤ Jf.card ∧
        k ≤ (contractGraph G Fk Chat Jf).minSepCard
          (contractBase Fk Chat Jf) (liftSet Fk Chat Jf A) := by
    intro d
    induction d with
    | zero =>
      intro J hmin hcard
      exact ⟨J, by omega, by simpa using hmin⟩
    | succ d ih =>
      intro J hmin hcard
      by_cases hge : k ≤ (contractGraph G Fk Chat J).minSepCard
          (contractBase Fk Chat J) (liftSet Fk Chat J A)
      · exact ⟨J, by omega, hge⟩
      · obtain ⟨J', -, hJ'_card, hJ'_min⟩ :=
          call2_drop_step h1 st hChat_inf hChat_conn hChat_disjFk hChat_pair hChat_adj
            (hA_sub J) hmin (Nat.lt_of_not_ge hge) hcard
        exact ih J' hJ'_min hJ'_card
  obtain ⟨Jf, hJf_card, hJf_min⟩ := hdrop2 k Finset.univ (by simp) (by simp [q])
  obtain ⟨bIdx, aIdx, PIdx, hP_b, hP_a, hP_path, hP_int, hP_disj⟩ :=
    hasDisjointPaths_iff.mp <|
      (hasDisjointPaths_iff_le_minSepCard (contractBase_finite Fk Chat Jf)
        (liftSet_finite Fk Chat Jf hA_fin) k).mpr hJf_min
  have hπ_ex : ∀ j : Fin k, ∃ i : Fin k, ∃ u : OrdVert Fk Chat Jf,
      aIdx j = Sum.inl u ∧ u.1 = a i := by
    intro j
    have haM := hP_a j
    rw [mem_liftSet_iff] at haM
    rcases haM with ⟨u, hu_eq, ⟨i, hi⟩⟩
    exact ⟨i, u, hu_eq, hi.symm⟩
  let π : Fin k → Fin k := fun j ↦ (hπ_ex j).choose
  have hπ_inj : Function.Injective π := by
    intro j₁ j₂ h12
    by_contra hne
    let u₁ := (hπ_ex j₁).choose_spec.choose
    let u₂ := (hπ_ex j₂).choose_spec.choose
    have hu₁_eq : aIdx j₁ = Sum.inl u₁ := (hπ_ex j₁).choose_spec.choose_spec.1
    have hu₂_eq : aIdx j₂ = Sum.inl u₂ := (hπ_ex j₂).choose_spec.choose_spec.1
    have hval : u₁.1 = u₂.1 :=
      (hπ_ex j₁).choose_spec.choose_spec.2.trans
        ((congrArg a h12).trans (hπ_ex j₂).choose_spec.choose_spec.2.symm)
    have ha_eq : aIdx j₁ = aIdx j₂ := hu₁_eq.trans ((congrArg Sum.inl (Subtype.ext hval)).trans
      hu₂_eq.symm)
    have hm₂ : aIdx j₁ ∈ (PIdx j₂).support := by rw [ha_eq]; exact (PIdx j₂).end_mem_support
    exact List.disjoint_left.mp (hP_disj hne) (PIdx j₁).end_mem_support hm₂
  let eπ : Fin k ≃ Fin k := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)
  have h_ext : ∀ i : Fin k,
      ∃ (r : {r : Fin q // r ∈ Jf}) (x w : V) (W : G.Walk x (a i)),
        bIdx (eπ.symm i) = Sum.inr r ∧ w ∈ Chat r.1 ∧ G.Adj w x ∧
        ∀ z ∈ W.support, ∃ u : OrdVert Fk Chat Jf, u.1 = z ∧
          Sum.inl u ∈ (PIdx (eπ.symm i)).support := by
    intro i
    let j := eπ.symm i
    have hbM := hP_b j
    rw [mem_contractBase_iff] at hbM
    obtain ⟨r, hr_eq⟩ := hbM
    let u := (hπ_ex j).choose_spec.choose
    have hu_eq : aIdx j = Sum.inl u := (hπ_ex j).choose_spec.choose_spec.1
    have hu_val : u.1 = a i := by
      rw [(hπ_ex j).choose_spec.choose_spec.2]
      exact congrArg a (eπ.apply_symm_apply i)
    have hnoB : ∀ v ∈ (PIdx j).support, v ≠ bIdx j → v ∉ contractBase Fk Chat Jf := by
      intro v hv hvb
      by_cases hva : v = aIdx j
      · subst hva
        rw [mem_contractBase_iff]
        rintro ⟨s, hs⟩
        exact Sum.inr_ne_inl (hs.trans hu_eq)
      · exact (hP_int j v hv hvb hva).1
    obtain ⟨x, w, W, hwC, hwx, hW_supp⟩ :=
      extract_ord_walk_of_contract_path (PIdx j) (hP_path j) hr_eq.symm hu_eq hnoB
    exact ⟨r, x, w, W.copy rfl hu_val, hr_eq.symm, hwC, hwx,
      fun z hz ↦ hW_supp z (by simpa [Walk.support_copy] using hz)⟩
  let rOf (i : Fin k) : {r : Fin q // r ∈ Jf} := (h_ext i).choose
  let xOf (i : Fin k) : V := (h_ext i).choose_spec.choose
  let wOf (i : Fin k) : V := (h_ext i).choose_spec.choose_spec.choose
  let WOf (i : Fin k) : G.Walk (xOf i) (a i) :=
    (h_ext i).choose_spec.choose_spec.choose_spec.choose
  have hW_spec (i : Fin k) := (h_ext i).choose_spec.choose_spec.choose_spec.choose_spec
  have hrOf_inj : Function.Injective (fun i ↦ (rOf i).1) := by
    intro i₁ i₂ h12
    by_contra hne
    have hne' : eπ.symm i₁ ≠ eπ.symm i₂ := eπ.symm.injective.ne hne
    have hb_eq : bIdx (eπ.symm i₁) = bIdx (eπ.symm i₂) := by
      rw [(hW_spec i₁).1, (hW_spec i₂).1]
      exact congrArg Sum.inr (Subtype.ext h12)
    have hm₂ : bIdx (eπ.symm i₁) ∈ (PIdx (eπ.symm i₂)).support := by
      rw [hb_eq]; exact (PIdx (eπ.symm i₂)).start_mem_support
    exact List.disjoint_left.mp (hP_disj hne') (PIdx (eπ.symm i₁)).start_mem_support hm₂
  have hex_rNew : ∃ r ∈ Jf, ∀ i : Fin k, (rOf i).1 ≠ r := by
    let used : Finset (Fin q) := Finset.univ.image fun i : Fin k ↦ (rOf i).1
    have hcard_lt : used.card < Jf.card := by
      have hle : used.card ≤ k := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
          (f := fun i : Fin k ↦ (rOf i).1)
      omega
    obtain ⟨r, hrJ, hrU⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨r, hrJ, fun i hi ↦ hrU (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩
  obtain ⟨rNew, hrNew_Jf, hrNew_fresh⟩ := hex_rNew
  have hW_notFk : ∀ i z, z ∈ (WOf i).support → z ∉ Fk := fun i z hz ↦
    let ⟨u, hu_eq, _⟩ := (hW_spec i).2.2.2 z hz
    hu_eq ▸ u.2.1
  have hW_notChat : ∀ i z, z ∈ (WOf i).support → ∀ r ∈ Jf, z ∉ Chat r := fun i z hz r hr ↦
    let ⟨u, hu_eq, _⟩ := (hW_spec i).2.2.2 z hz
    hu_eq ▸ u.2.2 r hr
  have hW_pair : Pairwise fun i₁ i₂ : Fin k ↦
      Disjoint {v : V | v ∈ (WOf i₁).support} {v : V | v ∈ (WOf i₂).support} := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨u₁, hu₁_eq, hu₁_supp⟩ := (hW_spec i₁).2.2.2 z hz₁
    obtain ⟨u₂, hu₂_eq, hu₂_supp⟩ := (hW_spec i₂).2.2.2 z hz₂
    have hu_eq : u₁ = u₂ := Subtype.ext (hu₁_eq.trans hu₂_eq.symm)
    exact List.disjoint_left.mp (hP_disj (eπ.symm.injective.ne hne))
      hu₁_supp (hu_eq ▸ hu₂_supp)
  let res := buildNextStage st hC_fin hC_ne hC_conn hC_adj
    (fun r t h ↦ hT_notF' r t (.inl h)) hT_pair hT_start hT_tail
    hChat_disjFk hChat_pair WOf (fun i ↦ (hW_spec i).2.1) (fun i ↦ (hW_spec i).2.2.1)
    hW_notFk hW_notChat hW_pair hrOf_inj hrNew_Jf hrNew_fresh
  exact ⟨res.1, res.2⟩

/-- **Infinite clique minor lift**: every locally finite, vertex-transitive, one-ended simple
graph that contains $K_m$ as a minor for every $m \in \mathbb{N}$ contains the countably infinite
complete graph $K_\infty$ as a minor. -/
theorem hasInfiniteCliqueMinor_of_forall_hasCliqueMinor
    {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded)
    (hkm : ∀ m : ℕ, G.HasCliqueMinor m) :
    G.HasInfiniteCliqueMinor := by
  let seq : ∀ k : ℕ, CliqueStage G k := Nat.rec (stageZero G) fun k st ↦
    (exists_stageStep hvt h1 hkm k st).choose
  have hstep_sub : ∀ k (i : Fin k), (seq k).B i ⊆ (seq (k + 1)).B i.castSucc :=
    fun k i ↦ (exists_stageStep hvt h1 hkm k (seq k)).choose_spec i
  have hmono : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (i : Fin k₁),
      (seq k₁).B i ⊆ (seq k₂).B (Fin.castLE hle i) := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro i; exact Set.Subset.rfl
    | @step k hle' ih =>
      intro i
      exact (ih i).trans (hstep_sub k (Fin.castLE hle' i))
  let Binf : ℕ → Set V := fun i ↦ ⋃ (k : ℕ) (hi : i < k), (seq k).B ⟨i, hi⟩
  have hsub_Binf : ∀ {i k : ℕ} (hi : i < k), (seq k).B ⟨i, hi⟩ ⊆ Binf i :=
    fun hi _ hx ↦ Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hi, hx⟩⟩
  rw [hasInfiniteCliqueMinor_iff, isMinor_iff]
  refine ⟨Binf, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((seq (i + 1)).B_ne ⟨i, Nat.lt_succ_self i⟩).mono (hsub_Binf (Nat.lt_succ_self i))
  · intro i
    obtain ⟨x₀, hx₀⟩ := (seq (i + 1)).B_ne ⟨i, Nat.lt_succ_self i⟩
    refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_,
      ⟨⟨x₀, hsub_Binf (Nat.lt_succ_self i) hx₀⟩⟩⟩
    rcases Set.mem_iUnion.mp hx with ⟨k₁, hx₁⟩
    rcases Set.mem_iUnion.mp hx₁ with ⟨h₁, hxB⟩
    rcases Set.mem_iUnion.mp hy with ⟨k₂, hy₂⟩
    rcases Set.mem_iUnion.mp hy₂ with ⟨h₂, hyB⟩
    let k : ℕ := max k₁ k₂
    have hik : i < k := lt_of_lt_of_le h₁ (le_max_left k₁ k₂)
    have hxk : x ∈ (seq k).B ⟨i, hik⟩ := hmono (le_max_left k₁ k₂) ⟨i, h₁⟩ hxB
    have hyk : y ∈ (seq k).B ⟨i, hik⟩ := hmono (le_max_right k₁ k₂) ⟨i, h₂⟩ hyB
    exact ((seq k).B_conn ⟨i, hik⟩).preconnected ⟨x, hxk⟩ ⟨y, hyk⟩ |>.map
      (G.induceHomOfLE (hsub_Binf hik)).toHom
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases Set.mem_iUnion.mp hxi with ⟨k₁, hx₁⟩
    rcases Set.mem_iUnion.mp hx₁ with ⟨h₁, hxB₁⟩
    rcases Set.mem_iUnion.mp hxj with ⟨k₂, hx₂⟩
    rcases Set.mem_iUnion.mp hx₂ with ⟨h₂, hxB₂⟩
    let k : ℕ := max k₁ k₂
    have hik : i < k := lt_of_lt_of_le h₁ (le_max_left k₁ k₂)
    have hjk : j < k := lt_of_lt_of_le h₂ (le_max_right k₁ k₂)
    have hx₁k : x ∈ (seq k).B ⟨i, hik⟩ := hmono (le_max_left k₁ k₂) ⟨i, h₁⟩ hxB₁
    have hx₂k : x ∈ (seq k).B ⟨j, hjk⟩ := hmono (le_max_right k₁ k₂) ⟨j, h₂⟩ hxB₂
    have hne : (⟨i, hik⟩ : Fin k) ≠ ⟨j, hjk⟩ := fun h ↦ hij (congrArg Fin.val h)
    exact Set.disjoint_left.mp ((seq k).B_disj hne) hx₁k hx₂k
  · intro i j hij
    let k : ℕ := max i j + 1
    have hik : i < k := Nat.lt_succ_of_le (le_max_left i j)
    have hjk : j < k := Nat.lt_succ_of_le (le_max_right i j)
    have hne : (⟨i, hik⟩ : Fin k) ≠ ⟨j, hjk⟩ := fun h ↦ hij (congrArg Fin.val h)
    obtain ⟨x, hx, y, hy, hxy⟩ := (seq k).B_adj ⟨i, hik⟩ ⟨j, hjk⟩ hne
    exact ⟨x, hsub_Binf hik hx, y, hsub_Binf hjk hy, hxy⟩

end StageConstruction

end SimpleGraph
