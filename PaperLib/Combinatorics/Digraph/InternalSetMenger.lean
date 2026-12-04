/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.DirectedMultigraphBridge
public import PaperLib.Combinatorics.Digraph.PathMissingSum
public import TauCeti.Combinatorics.Graph.Connectivity.Menger.CutValue
public import TauCeti.Combinatorics.Graph.Connectivity.Menger.Edge
public import TauCeti.Combinatorics.Graph.Connectivity.Menger.SetToSet
public import TauCeti.Combinatorics.Graph.Connectivity.Menger.Vertex
public import TauCeti.Combinatorics.Network.Menger.Edge
public import TauCeti.Combinatorics.Network.Menger.SetToSet
public import TauCeti.Combinatorics.Network.Menger.Vertex

/-!
# Flow Path Decomposition, Cut Bridges, and Internal Set-to-Set Menger Theorems

Develops path-flow indicators and natural-number flow path decomposition on `DirectedMultigraph`,
directed arc-cut and arc-separator Menger bridges, directed and undirected internal
$X$--$Y$-vertex-separator Menger theorems via terminal collapse, and undirected multigraph cut,
edge, and vertex Menger bridges.
-/

public section

open Finset Function TauCeti

/-! ### Path Indicators and Flow Path Decomposition -/

namespace DirectedMultigraph

section PathIndicatorAndFlow

variable {V E : Type*}

theorem DirectedWalk.nodup_edgesList_of_isPath {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} {p : G.DirectedWalk T u v} (hp : p.IsPath) : p.edgesList.Nodup := by
  rw [← p.map_toArrowWalk_arrows]
  exact (p.isPath_iff_toArrowWalk.mp hp).nodup_arrows.map_on
    fun _ _ _ _ hab ↦ G.totalArrowEquiv.injective hab

/-- Multiplicity indicator of edges along a directed walk: `p.pathIndicator e` counts `e`. -/
def DirectedWalk.pathIndicator [DecidableEq E] {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.DirectedWalk T u v) (e : E) : ℕ := p.edgesList.count e

theorem DirectedWalk.pathIndicator_def [DecidableEq E] {G : DirectedMultigraph V E}
    {T : Finset E} {u v : V} (p : G.DirectedWalk T u v) (e : E) :
    p.pathIndicator e = p.edgesList.count e := by rfl

@[simp]
theorem DirectedWalk.pathIndicator_nil [DecidableEq E] {G : DirectedMultigraph V E}
    {T : Finset E} (u : V) (e : E) :
    (DirectedWalk.nil (G := G) (T := T) u).pathIndicator e = 0 := by simp [pathIndicator]

@[simp]
theorem DirectedWalk.pathIndicator_cons [DecidableEq E] {G : DirectedMultigraph V E}
    {T : Finset E} {u v w : V} (e' : E) (he : e' ∈ T) (hs : G.src e' = u) (ht : G.tgt e' = v)
    (p : G.DirectedWalk T v w) (e : E) :
    (DirectedWalk.cons e' he hs ht p).pathIndicator e =
      (if e = e' then 1 else 0) + p.pathIndicator e := by
  by_cases h : e = e' <;> simp [pathIndicator, h, Ne.symm, add_comm]

@[simp]
theorem DirectedWalk.pathIndicator_append [DecidableEq E] {G : DirectedMultigraph V E}
    {T : Finset E} {u v w : V} (p : G.DirectedWalk T u v) (q : G.DirectedWalk T v w) (e : E) :
    (p.append q).pathIndicator e = p.pathIndicator e + q.pathIndicator e := by
  simp [pathIndicator, List.count_append]

theorem DirectedWalk.pathIndicator_eq_zero_of_notMem [DecidableEq E]
    {G : DirectedMultigraph V E} {T : Finset E} {u v : V} {p : G.DirectedWalk T u v}
    {e : E} (h : e ∉ p.edgesList) : p.pathIndicator e = 0 := by
  simp [pathIndicator, List.count_eq_zero.mpr h]

theorem DirectedWalk.pathIndicator_le_one_of_isPath [DecidableEq E]
    {G : DirectedMultigraph V E} {T : Finset E} {u v : V} {p : G.DirectedWalk T u v}
    (hp : p.IsPath) (e : E) : p.pathIndicator e ≤ 1 := by
  rw [pathIndicator, (p.nodup_edgesList_of_isPath hp).count]; split_ifs <;> omega

theorem DirectedWalk.pathIndicator_eq_one_iff_of_isPath [DecidableEq E]
    {G : DirectedMultigraph V E} {T : Finset E} {u v : V} {p : G.DirectedWalk T u v}
    (hp : p.IsPath) (e : E) : p.pathIndicator e = 1 ↔ e ∈ p.edgesList := by
  rw [pathIndicator, (p.nodup_edgesList_of_isPath hp).count]; split_ifs with h <;> simp [h]

private lemma sum_outEdges_sub_inEdges_pathIndicator [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {T : Finset E} {u v : V} (p : D.DirectedWalk T u v) (w : V) :
    (∑ e ∈ D.outEdges w, (p.pathIndicator e : ℤ)) -
      ∑ e ∈ D.inEdges w, (p.pathIndicator e : ℤ) =
      (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  induction p with
  | nil _ => simp
  | @cons x y z e' _ hs ht q ih =>
    have hc (S : Finset E) (a : V) (hm : w = a → e' ∈ S) (hn : ∀ e ∈ S, e = e' → w = a) :
        ∑ e ∈ S, ((DirectedWalk.cons e' ‹_› hs ht q).pathIndicator e : ℤ) =
          (if w = a then 1 else 0) + ∑ e ∈ S, (q.pathIndicator e : ℤ) := by
      simp_rw [DirectedWalk.pathIndicator_cons, Nat.cast_add, Finset.sum_add_distrib]; congr 1
      by_cases hwa : w = a
      · subst hwa; simp [hm rfl]
      · have hnot : e' ∉ S := fun h ↦ hwa (hn e' h rfl); simp [hwa, hnot]
    rw [hc (D.outEdges w) x (fun h ↦ by simp [D.mem_outEdges, hs, h])
        (fun e he h ↦ by subst h; exact ((D.mem_outEdges w e).mp he).symm.trans hs),
      hc (D.inEdges w) y (fun h ↦ by simp [D.mem_inEdges, ht, h])
        (fun e he h ↦ by subst h; exact ((D.mem_inEdges w e).mp he).symm.trans ht)]; omega

private lemma reachesIn_mem_target_finset [DecidableEq V] [Fintype E]
    {D : DirectedMultigraph V E} {T : Finset E} {s v : V} (h : D.ReachesIn T s v) :
    v ∈ insert s (Finset.univ.image D.tgt) := by
  induction h with
  | refl => exact Finset.mem_insert_self s _
  | @tail b c _ hbc _ => rcases hbc with ⟨e, _, _, rfl⟩; simp

private lemma sum_set_out_sub_in [DecidableEq V] [Fintype E] (D : DirectedMultigraph V E)
    (f : E → ℤ) (S : Finset V) :
    ∑ v ∈ S, ((∑ e ∈ D.outEdges v, f e) - ∑ e ∈ D.inEdges v, f e) =
      ∑ e : E, ((if D.src e ∈ S then f e else 0) - if D.tgt e ∈ S then f e else 0) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; congr 1
  · simp_rw [D.outEdges_def, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases hs : D.src e ∈ S <;> simp [hs]
  · simp_rw [D.inEdges_def, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases ht : D.tgt e ∈ S <;> simp [ht]

/-- **Flow path decomposition on `DirectedMultigraph`.** Given `f : E → ℕ` conserved outside
`{s, t}` (`s ≠ t`) with net outflow `m : ℕ` at `s`, there exist `m` directed `s`--`t` paths
whose edge indicator sum is pointwise at most `f`. -/
theorem exists_paths_sum_le_flow [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) (m : ℕ) (f : E → ℕ)
    (hcons : ∀ v : V, v ≠ s → v ≠ t → ∑ e ∈ D.inEdges v, f e = ∑ e ∈ D.outEdges v, f e)
    (hnet : (∑ e ∈ D.outEdges s, (f e : ℤ)) - ∑ e ∈ D.inEdges s, (f e : ℤ) = m) :
    ∃ p : Fin m → D.DirectedWalk Finset.univ s t,
      (∀ i, (p i).IsPath) ∧ ∀ e : E, ∑ i, (p i).pathIndicator e ≤ f e := by
  induction m generalizing f with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun _ ↦ by simp⟩
  | succ m ih =>
    classical
    let T := Finset.univ.filter fun e ↦ 0 < f e
    let S := (insert s (Finset.univ.image D.tgt)).filter fun v ↦ D.ReachesIn T s v
    have hsS : s ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self s _, (D.reachesIn_def T s s).mpr .refl⟩
    have htS : t ∈ S := by
      by_contra hnot
      have hcut : ∀ e : E, D.src e ∈ S → D.tgt e ∉ S → f e = 0 := fun e hes het ↦ by
        by_contra hne
        have hr : D.ReachesIn T s (D.tgt e) := (Finset.mem_filter.mp hes).2.trans
          (ReachesIn.single (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩))
        exact het (Finset.mem_filter.mpr ⟨reachesIn_mem_target_finset hr, hr⟩)
      have hsum_le :
          ∑ v ∈ S, ((∑ e ∈ D.outEdges v, (f e : ℤ)) - ∑ e ∈ D.inEdges v, (f e : ℤ)) ≤ 0 := by
        rw [sum_set_out_sub_in]; refine Finset.sum_nonpos fun e _ ↦ ?_
        by_cases hs' : D.src e ∈ S <;> by_cases ht' : D.tgt e ∈ S <;> simp [hs', ht', hcut]
      have herase :
          ∑ v ∈ S.erase s, ((∑ e ∈ D.outEdges v, (f e : ℤ)) - ∑ e ∈ D.inEdges v, (f e : ℤ)) =
            0 := Finset.sum_eq_zero fun v hv ↦ sub_eq_zero.mpr <| by
        exact_mod_cast (hcons v (Finset.mem_erase.mp hv).1
          (fun h ↦ hnot (h ▸ (Finset.mem_erase.mp hv).2))).symm
      rw [← Finset.add_sum_erase S _ hsS, herase, add_zero, hnet] at hsum_le; omega
    obtain ⟨w⟩ := (D.reachesIn_iff_nonempty_directedWalk T s t).mp (Finset.mem_filter.mp htS).2
    obtain ⟨q, hq, hsub⟩ := ArrowWalk.exists_isPath_arrows_subset w.toArrowWalk
    let p₀ : D.DirectedWalk Finset.univ s t := ArrowWalk.toDirectedWalk q
    have hp₀ : p₀.IsPath := by
      rw [DirectedWalk.isPath_iff_toArrowWalk, ArrowWalk.toArrowWalk_toDirectedWalk]; exact hq
    have hle : ∀ e : E, p₀.pathIndicator e ≤ f e := fun e ↦ by
      by_cases he : e ∈ p₀.edgesList
      · have har : ⟨D.src e, D.tgt e, ⟨e, rfl, rfl⟩⟩ ∈ q.arrows := by
          rw [← ArrowWalk.toArrowWalk_toDirectedWalk q]
          exact (p₀.mem_edgesList_iff_mem_arrows e).mp he
        exact (p₀.pathIndicator_le_one_of_isPath hp₀ e).trans (Finset.mem_filter.mp
          (w.mem_edgesList_mem ((w.mem_edgesList_iff_mem_arrows e).mpr (hsub har)))).2
      · rw [p₀.pathIndicator_eq_zero_of_notMem he]; exact Nat.zero_le _
    let f' : E → ℕ := fun e ↦ f e - p₀.pathIndicator e
    have hf' : ∀ e, (f' e : ℤ) = (f e : ℤ) - (p₀.pathIndicator e : ℤ) :=
      fun e ↦ Int.ofNat_sub (hle e)
    have hcons' : ∀ v, v ≠ s → v ≠ t → ∑ e ∈ D.inEdges v, f' e = ∑ e ∈ D.outEdges v, f' e :=
      fun v hvs hvt ↦ by
        have hbal := sum_outEdges_sub_inEdges_pathIndicator D p₀ v
        simp only [hvs, hvt, ↓reduceIte, sub_self] at hbal
        have hc : (∑ e ∈ D.outEdges v, (f e : ℤ)) = ∑ e ∈ D.inEdges v, (f e : ℤ) := by
          exact_mod_cast (hcons v hvs hvt).symm
        zify; simp_rw [hf', Finset.sum_sub_distrib]; omega
    have hnet' : (∑ e ∈ D.outEdges s, (f' e : ℤ)) - ∑ e ∈ D.inEdges s, (f' e : ℤ) = m := by
      have hpnet := sum_outEdges_sub_inEdges_pathIndicator D p₀ s
      simp only [↓reduceIte, hst] at hpnet; simp_rw [hf', Finset.sum_sub_distrib]
      push_cast at hnet; omega
    obtain ⟨p', hp', hsum'⟩ := ih f' hcons' hnet'
    refine ⟨Fin.cons p₀ p', fun i ↦ Fin.cases hp₀ hp' i, fun e ↦ ?_⟩
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 : ∑ i, (p' i).pathIndicator e ≤ f e - p₀.pathIndicator e := hsum' e
    have h2 := hle e; omega

end PathIndicatorAndFlow

/-! ### Directed Arc-Cut and Arc-Separator Menger Bridges -/

section DirectedArcMenger

variable {V E : Type*}

/-- The finset of arcs of `D` with source in `P` and target in `Q`. -/
def arcCutFinset [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E) (P Q : Finset V) :
    Finset E := Finset.univ.filter fun e ↦ D.src e ∈ P ∧ D.tgt e ∈ Q

theorem arcCutFinset_def [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    (P Q : Finset V) :
    D.arcCutFinset P Q = Finset.univ.filter fun e ↦ D.src e ∈ P ∧ D.tgt e ∈ Q := by rfl

@[simp]
theorem mem_arcCutFinset [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    (P Q : Finset V) (e : E) : e ∈ D.arcCutFinset P Q ↔ D.src e ∈ P ∧ D.tgt e ∈ Q := by
  simp [arcCutFinset]

/-- An arc set `F` separates `t` from `s` in `D` if `t` is unreachable in `D.deleteEdges F`. -/
def IsArcSeparator (D : DirectedMultigraph V E) (s t : V) (F : Set E) : Prop :=
  ¬ (D.deleteEdges F).Reaches s t

theorem isArcSeparator_def (D : DirectedMultigraph V E) (s t : V) (F : Set E) :
    D.IsArcSeparator s t F ↔ ¬ (D.deleteEdges F).Reaches s t := Iff.rfl

/-- An arc set `F` separates `Y` from `X` in `D`. -/
def IsSetArcSeparator (D : DirectedMultigraph V E) (X Y : Set V) (F : Set E) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ (D.deleteEdges F).Reaches x y

theorem isSetArcSeparator_def (D : DirectedMultigraph V E) (X Y : Set V) (F : Set E) :
    D.IsSetArcSeparator X Y F ↔ ∀ x ∈ X, ∀ y ∈ Y, ¬ (D.deleteEdges F).Reaches x y := Iff.rfl

private lemma reaches_deleteEdges_iff_reachableWithout (D : DirectedMultigraph V E)
    (F : Set E) (x y : V) :
    (D.deleteEdges F).Reaches x y ↔
      ReachableWithout {a : Σ u v, D.Arrow u v | a.2.2.1 ∈ F} x y := by
  constructor
  · intro h; rw [reaches_def] at h
    induction h with
    | refl => exact ReachableWithout.refl _ x
    | @tail b c _ hbc ih =>
      rcases (toDigraph_adj (D.deleteEdges F) b c).mp hbc with ⟨⟨e, he⟩, hs, ht⟩
      exact ih.tail ⟨e, hs, ht⟩ he
  · intro h; rw [TauCeti.reachableWithout_def] at h; rcases h with ⟨p, hp⟩
    induction p with
    | nil => exact Reaches.refl (D.deleteEdges F) x
    | cons _ a ih =>
      exact (ih fun b hb ↦ hp b (by simp [hb])).trans <| by
        simpa [deleteEdges_src, deleteEdges_tgt, a.2.1, a.2.2] using
          Reaches.single (G := D.deleteEdges F) ⟨a.1, hp ⟨_, _, a⟩ (by simp)⟩

theorem isArcSeparator_iff_not_reachableWithout (D : DirectedMultigraph V E) (s t : V)
    (F : Set E) :
    D.IsArcSeparator s t F ↔
      ¬ ReachableWithout {a : Σ u v, D.Arrow u v | a.2.2.1 ∈ F} s t := by
  rw [isArcSeparator_def, reaches_deleteEdges_iff_reachableWithout]

theorem isSetArcSeparator_iff_forall_not_reachableWithout (D : DirectedMultigraph V E)
    (X Y : Set V) (F : Set E) :
    D.IsSetArcSeparator X Y F ↔
      ∀ x ∈ X, ∀ y ∈ Y, ¬ ReachableWithout {a : Σ u v, D.Arrow u v | a.2.2.1 ∈ F} x y := by
  simp only [isSetArcSeparator_def, reaches_deleteEdges_iff_reachableWithout]

private lemma reaches_deleteEdges_arcCutFinset_mem [Fintype V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {S : Finset V} {u v : V}
    (h : (D.deleteEdges (D.arcCutFinset S Sᶜ : Set E)).Reaches u v) (hu : u ∈ S) : v ∈ S := by
  rw [reaches_def] at h
  induction h with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    rcases (toDigraph_adj _ b c).mp hbc with ⟨⟨e, he⟩, hsb, htc⟩
    rw [deleteEdges_src] at hsb; rw [deleteEdges_tgt] at htc
    by_contra hcS; exact he (by simp [mem_arcCutFinset, hsb, htc, ih, hcS])

theorem isArcSeparator_arcCutFinset [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {s t : V} {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    D.IsArcSeparator s t (D.arcCutFinset S Sᶜ : Set E) :=
  fun h ↦ ht (reaches_deleteEdges_arcCutFinset_mem h hs)

theorem isSetArcSeparator_arcCutFinset [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {X Y S : Finset V} (hXS : X ⊆ S) (hSY : Disjoint S Y) :
    D.IsSetArcSeparator (X : Set V) (Y : Set V) (D.arcCutFinset S Sᶜ : Set E) :=
  fun _ hx _ hy h ↦ Finset.disjoint_left.mp hSY (reaches_deleteEdges_arcCutFinset_mem h (hXS hx)) hy

private lemma disjoint_edgesList_iff_toArrowWalk_arrows {G : DirectedMultigraph V E} {T : Finset E}
    {u₁ v₁ u₂ v₂ : V} {p : G.DirectedWalk T u₁ v₁} {q : G.DirectedWalk T u₂ v₂} :
    p.edgesList.Disjoint q.edgesList ↔ p.toArrowWalk.arrows.Disjoint q.toArrowWalk.arrows :=
  ⟨fun h ⟨_, _, ⟨e, rfl, rfl⟩⟩ hp hq ↦
    h ((p.mem_edgesList_iff_mem_arrows e).mpr hp) ((q.mem_edgesList_iff_mem_arrows e).mpr hq),
   fun h e hp hq ↦
    h ((p.mem_edgesList_iff_mem_arrows e).mp hp) ((q.mem_edgesList_iff_mem_arrows e).mp hq)⟩

private def totalArrowEmbedding (D : DirectedMultigraph V E) : E ↪ (Σ u v : V, D.Arrow u v) :=
  D.totalArrowEquiv.symm.toEmbedding

private lemma coe_map_totalArrowEmbedding (D : DirectedMultigraph V E) (F : Finset E) :
    ((F.map D.totalArrowEmbedding : Finset (Σ u v, D.Arrow u v)) : Set _) =
      {a : Σ u v, D.Arrow u v | a.2.2.1 ∈ (F : Set E)} := by
  ext a
  simp only [Finset.mem_coe, Finset.mem_map, totalArrowEmbedding, Equiv.toEmbedding_apply,
    totalArrowEquiv_symm_apply, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨e, he, rfl⟩; exact he,
    fun ha ↦ by rcases a with ⟨u, v, ⟨e, rfl, rfl⟩⟩; exact ⟨e, ha, rfl⟩⟩

private lemma coe_map_totalArrowEquiv (D : DirectedMultigraph V E)
    (F' : Finset (Σ u v : V, D.Arrow u v)) :
    {a : Σ u v, D.Arrow u v |
      a.2.2.1 ∈ ((F'.map D.totalArrowEquiv.toEmbedding : Finset E) : Set E)} = (F' : Set _) := by
  ext a
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply,
    totalArrowEquiv_apply]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ (D.totalArrowEquiv.injective hba) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- **Weak duality for arc-disjoint `X`--`Y` walks and set arc separators.** -/
theorem card_paths_le_card_of_isSetArcSeparator [Fintype E] {D : DirectedMultigraph V E}
    {X Y : Set V} {ι : Type*} [Fintype ι] {a b : ι → V} (ha : ∀ i, a i ∈ X) (hb : ∀ i, b i ∈ Y)
    {p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i)}
    (hp : Pairwise fun i j ↦ (p i).edgesList.Disjoint (p j).edgesList)
    {F : Finset E} (hF : D.IsSetArcSeparator X Y (F : Set E)) : Fintype.card ι ≤ F.card := by
  have hnot : ∀ x ∈ X, ∀ y ∈ Y, ¬ ReachableWithout
      ((F.map D.totalArrowEmbedding : Finset (Σ u v, D.Arrow u v)) :
        Set (Σ u v, D.Arrow u v)) x y := by
    rw [coe_map_totalArrowEmbedding]
    exact (isSetArcSeparator_iff_forall_not_reachableWithout D X Y (F : Set E)).mp hF
  simpa using TauCeti.card_le_card_of_forall_not_reachableWithout (Q := D.Arrow)
    (P := fun i ↦ (p i).toArrowWalk) ha hb
    (fun _ _ hij ↦ disjoint_edgesList_iff_toArrowWalk_arrows.mp (hp hij)) hnot

/-- **Weak duality for arc-disjoint `s`--`t` walks and arc separators.** -/
theorem card_paths_le_card_of_isArcSeparator [Fintype E] {D : DirectedMultigraph V E}
    {s t : V} {ι : Type*} [Fintype ι] {p : ι → D.DirectedWalk Finset.univ s t}
    (hp : Pairwise fun i j ↦ (p i).edgesList.Disjoint (p j).edgesList)
    {F : Finset E} (hF : D.IsArcSeparator s t (F : Set E)) : Fintype.card ι ≤ F.card :=
  card_paths_le_card_of_isSetArcSeparator (X := {s}) (Y := {t}) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hp fun _ hx _ hy h ↦ hF (hx ▸ hy ▸ h)

/-- **Menger's theorem for arc-disjoint `s`--`t` paths and arc separators.** -/
theorem exists_paths_arcSeparator_card_eq [Finite V] [Fintype E]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) :
    ∃ (k : ℕ) (p : Fin k → D.DirectedWalk Finset.univ s t) (F : Finset E),
      (∀ i, (p i).IsPath) ∧ (Pairwise fun i j ↦ (p i).edgesList.Disjoint (p j).edgesList) ∧
      D.IsArcSeparator s t (F : Set E) ∧ F.card = k ∧
      ∀ F' : Finset E, D.IsArcSeparator s t (F' : Set E) → k ≤ F'.card := by
  classical
  obtain ⟨k, P, F', hP, hdisj, hF', hk⟩ :=
    TauCeti.exists_paths_arrowSeparator_card_eq (Q := D.Arrow) hst
  let p : Fin k → D.DirectedWalk Finset.univ s t := fun i ↦ ArrowWalk.toDirectedWalk (P i)
  have hp_disj : Pairwise fun i j ↦ (p i).edgesList.Disjoint (p j).edgesList :=
    fun _ _ hij ↦ disjoint_edgesList_iff_toArrowWalk_arrows.mpr (by simpa [p] using hdisj hij)
  refine ⟨k, p, F'.map D.totalArrowEquiv.toEmbedding,
    fun i ↦ by rw [DirectedWalk.isPath_iff_toArrowWalk,
      ArrowWalk.toArrowWalk_toDirectedWalk]; exact hP i,
    hp_disj, by rw [isArcSeparator_iff_not_reachableWithout, coe_map_totalArrowEquiv]; exact hF',
    by simpa using hk,
    fun F' hF'' ↦ by simpa using D.card_paths_le_card_of_isArcSeparator hp_disj hF''⟩

private lemma exists_reachFinset_arcCut [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (X Y : Finset V) (F : Finset E)
    (hsep : D.IsSetArcSeparator (X : Set V) (Y : Set V) (F : Set E)) :
    ∃ S : Finset V, X ⊆ S ∧ Disjoint S Y ∧ D.arcCutFinset S Sᶜ ⊆ F := by
  classical
  let S := Finset.univ.filter fun v ↦ ∃ x ∈ X, (D.deleteEdges (F : Set E)).Reaches x v
  refine ⟨S, fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, .refl _ x⟩,
    Finset.disjoint_left.mpr fun y hyS hyY ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.mp hyS).2; exact hsep x hx y hyY hxy
  · rw [D.mem_arcCutFinset, Finset.mem_compl] at he; by_contra heF
    obtain ⟨x, hx, hxs⟩ := (Finset.mem_filter.mp he.1).2
    exact he.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx,
      hxs.trans (Reaches.single (G := D.deleteEdges (F : Set E)) ⟨e, heF⟩)⟩)

/-- **Menger's theorem for arc-disjoint `s`--`t` paths and `[S, Sᶜ]` arc cuts.** -/
theorem exists_paths_arcCut_card_eq [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) :
    ∃ (k : ℕ) (p : Fin k → D.DirectedWalk Finset.univ s t) (S : Finset V),
      (∀ i, (p i).IsPath) ∧ (Pairwise fun i j ↦ (p i).edgesList.Disjoint (p j).edgesList) ∧
      s ∈ S ∧ t ∉ S ∧ (D.arcCutFinset S Sᶜ).card = k ∧
      ∀ S' : Finset V, s ∈ S' → t ∉ S' → k ≤ (D.arcCutFinset S' S'ᶜ).card := by
  classical
  obtain ⟨k, p, F, hp, hdisj, hsep, hFk, -⟩ := D.exists_paths_arcSeparator_card_eq hst
  obtain ⟨S, hsS, htS, hsub⟩ := exists_reachFinset_arcCut D {s} {t} F fun _ hx _ hy ↦ by
    simpa [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] using
      (D.isArcSeparator_def s t (F : Set E)).mp hsep
  have hS : s ∈ S := hsS (Finset.mem_singleton_self s)
  have hT : t ∉ S := fun h ↦ Finset.disjoint_left.mp htS h (Finset.mem_singleton_self t)
  have hle : k ≤ (D.arcCutFinset S Sᶜ).card := by
    simpa using D.card_paths_le_card_of_isArcSeparator hdisj (D.isArcSeparator_arcCutFinset hS hT)
  refine ⟨k, p, S, hp, hdisj, hS, hT, le_antisymm (hFk ▸ Finset.card_le_card hsub) hle,
    fun S' hs' ht' ↦ by
      simpa using D.card_paths_le_card_of_isArcSeparator hdisj
        (D.isArcSeparator_arcCutFinset hs' ht')⟩

/-- **Menger's theorem for arc-disjoint `X`--`Y` paths and set arc separators.** -/
theorem exists_paths_setArcSeparator_card_eq [Finite V] [Fintype E]
    (D : DirectedMultigraph V E) {X Y : Finset V} (hXY : Disjoint X Y) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i))
      (F : Finset E), (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i, ∀ v ∈ (p i).vertices, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ (p i).edgesList.Disjoint (p j).edgesList) ∧
      D.IsSetArcSeparator (X : Set V) (Y : Set V) (F : Set E) ∧ F.card = k ∧
      ∀ F' : Finset E, D.IsSetArcSeparator (X : Set V) (Y : Set V) (F' : Set E) →
        k ≤ F'.card := by
  classical
  obtain ⟨k, a, b, P, F', ha, hb, hP, hint, hdisj, hF', hk⟩ :=
    TauCeti.exists_paths_setArrowSeparator_card_eq (Q := D.Arrow) hXY
  let p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i) := fun i ↦ ArrowWalk.toDirectedWalk (P i)
  have hp_disj : Pairwise fun i j ↦ (p i).edgesList.Disjoint (p j).edgesList :=
    fun _ _ hij ↦ disjoint_edgesList_iff_toArrowWalk_arrows.mpr (by simpa [p] using hdisj hij)
  refine ⟨k, a, b, p, F'.map D.totalArrowEquiv.toEmbedding, ha, hb,
    fun i ↦ by rw [DirectedWalk.isPath_iff_toArrowWalk,
      ArrowWalk.toArrowWalk_toDirectedWalk]; exact hP i,
    fun i v hv h1 h2 ↦ by
      rw [← DirectedWalk.toArrowWalk_vertices, ArrowWalk.toArrowWalk_toDirectedWalk] at hv
      exact hint i v hv h1 h2, hp_disj,
    by rw [isSetArcSeparator_iff_forall_not_reachableWithout, coe_map_totalArrowEquiv]; exact hF',
    by simpa using hk, fun F' hF'' ↦ by
      simpa using D.card_paths_le_card_of_isSetArcSeparator ha hb hp_disj hF''⟩

/-- **Menger's theorem for arc-disjoint `X`--`Y` paths and `[S, Sᶜ]` arc cuts.** -/
theorem exists_paths_setArcCut_card_eq [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {X Y : Finset V} (hXY : Disjoint X Y) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i))
      (S : Finset V), (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i, ∀ v ∈ (p i).vertices, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ (p i).edgesList.Disjoint (p j).edgesList) ∧
      X ⊆ S ∧ Disjoint S Y ∧ (D.arcCutFinset S Sᶜ).card = k ∧
      ∀ S' : Finset V, X ⊆ S' → Disjoint S' Y → k ≤ (D.arcCutFinset S' S'ᶜ).card := by
  classical
  obtain ⟨k, a, b, p, F, ha, hb, hp, hint, hdisj, hsep, hFk, -⟩ :=
    D.exists_paths_setArcSeparator_card_eq hXY
  obtain ⟨S, hXS, hSY, hsub⟩ := exists_reachFinset_arcCut D X Y F hsep
  have hle : k ≤ (D.arcCutFinset S Sᶜ).card := by
    simpa using D.card_paths_le_card_of_isSetArcSeparator ha hb hdisj
      (D.isSetArcSeparator_arcCutFinset hXS hSY)
  refine ⟨k, a, b, p, S, ha, hb, hp, hint, hdisj, hXS, hSY,
    le_antisymm (hFk ▸ Finset.card_le_card hsub) hle, fun S' hXS' hS'Y ↦ by
      simpa using D.card_paths_le_card_of_isSetArcSeparator ha hb hdisj
        (D.isSetArcSeparator_arcCutFinset hXS' hS'Y)⟩

end DirectedArcMenger

/-! ### Internal Vertices and Weak Duality on `DirectedMultigraph` -/

private lemma mem_dropLast_iff_of_nodup {α : Type*} {u v : α} {l : List α}
    (hnd : (u :: l).Nodup) (hlv : l.dropLast ++ [v] = l) (z : α) :
    z ∈ l.dropLast ↔ z ∈ u :: l ∧ z ≠ u ∧ z ≠ v := by
  have hnd' : (u :: (l.dropLast ++ [v])).Nodup := by simpa [hlv] using hnd
  rw [List.nodup_cons, List.mem_append, List.mem_singleton, not_or] at hnd'
  have hdv := List.nodup_append.mp hnd'.2
  refine ⟨fun hz ↦ ⟨List.mem_cons_of_mem _ (List.dropLast_subset _ hz), fun h ↦ hnd'.1.1 (h ▸ hz),
      fun h ↦ by subst h; exact hdv.2.2 z hz z (List.mem_singleton_self z) rfl⟩,
    fun ⟨hz, hzu, hzv⟩ ↦ ?_⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact absurd rfl hzu
  · rw [← hlv, List.mem_append, List.mem_singleton] at hz; exact hz.resolve_right hzv

section DirectedVertexMenger

variable {V E : Type*}

/-- The internal vertices of a `DirectedWalk`, excluding both endpoints. -/
def DirectedWalk.internalVerts {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    (p : G.DirectedWalk T u v) : List V := p.vertices.tail.dropLast

theorem DirectedWalk.internalVerts_def {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    (p : G.DirectedWalk T u v) : p.internalVerts = p.vertices.tail.dropLast := by rfl

@[simp]
theorem DirectedWalk.internalVerts_nil {G : DirectedMultigraph V E} {T : Finset E} (u : V) :
    (DirectedWalk.nil (G := G) (T := T) u).internalVerts = [] := by simp [internalVerts]

theorem DirectedWalk.internalVerts_subset_vertices {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.DirectedWalk T u v) : p.internalVerts ⊆ p.vertices :=
  fun _ hx ↦ List.mem_of_mem_tail (List.dropLast_subset _ hx)

theorem DirectedWalk.mem_internalVerts_iff_of_isPath {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} {p : G.DirectedWalk T u v} (hp : p.IsPath) (x : V) :
    x ∈ p.internalVerts ↔ x ∈ p.vertices ∧ x ≠ u ∧ x ≠ v := by
  cases p with
  | nil _ => simp [internalVerts]
  | cons e he hs ht q =>
    rw [internalVerts_def, vertices_cons, List.tail_cons]
    exact mem_dropLast_iff_of_nodup (by simpa [DirectedWalk.isPath_def] using hp)
      (by simpa [DirectedWalk.toArrowWalk_vertices] using
        @Quiver.Path.dropLast_append_end_eq V ⟨G.Arrow⟩ _ _ q.toArrowWalk) x

/-- Two directed walks are internally vertex-disjoint if they share no internal vertex. -/
def DirectedWalk.InternallyVertexDisjoint {G : DirectedMultigraph V E} {T₁ T₂ : Finset E}
    {u₁ v₁ u₂ v₂ : V} (p : G.DirectedWalk T₁ u₁ v₁) (q : G.DirectedWalk T₂ u₂ v₂) : Prop :=
  p.internalVerts.Disjoint q.internalVerts

theorem DirectedWalk.internallyVertexDisjoint_def {G : DirectedMultigraph V E}
    {T₁ T₂ : Finset E} {u₁ v₁ u₂ v₂ : V}
    (p : G.DirectedWalk T₁ u₁ v₁) (q : G.DirectedWalk T₂ u₂ v₂) :
    p.InternallyVertexDisjoint q ↔ p.internalVerts.Disjoint q.internalVerts := Iff.rfl

theorem DirectedWalk.InternallyVertexDisjoint.symm {G : DirectedMultigraph V E}
    {T₁ T₂ : Finset E} {u₁ v₁ u₂ v₂ : V}
    {p : G.DirectedWalk T₁ u₁ v₁} {q : G.DirectedWalk T₂ u₂ v₂}
    (h : p.InternallyVertexDisjoint q) : q.InternallyVertexDisjoint p := List.Disjoint.symm h

theorem DirectedWalk.internallyVertexDisjoint_comm {G : DirectedMultigraph V E}
    {T₁ T₂ : Finset E} {u₁ v₁ u₂ v₂ : V}
    (p : G.DirectedWalk T₁ u₁ v₁) (q : G.DirectedWalk T₂ u₂ v₂) :
    p.InternallyVertexDisjoint q ↔ q.InternallyVertexDisjoint p := List.disjoint_comm

theorem DirectedWalk.internallyVertexDisjoint_iff_toArrowWalk {G : DirectedMultigraph V E}
    {T : Finset E} {s t : V} {p q : G.DirectedWalk T s t} (hp : p.IsPath) (hq : q.IsPath) :
    p.InternallyVertexDisjoint q ↔ p.toArrowWalk.InternallyDisjoint q.toArrowWalk := by
  rw [internallyVertexDisjoint_def, ArrowWalk.internallyDisjoint_def, p.toArrowWalk_vertices,
    q.toArrowWalk_vertices]
  refine ⟨fun h v hvp hvq ↦ ?_, fun h v hvp hvq ↦ ?_⟩
  · by_contra hst; push Not at hst
    exact h ((p.mem_internalVerts_iff_of_isPath hp v).mpr ⟨hvp, hst.1, hst.2⟩)
      ((q.mem_internalVerts_iff_of_isPath hq v).mpr ⟨hvq, hst.1, hst.2⟩)
  · obtain ⟨hvp', hvs, hvt⟩ := (p.mem_internalVerts_iff_of_isPath hp v).mp hvp
    exact (h v hvp' ((q.mem_internalVerts_iff_of_isPath hq v).mp hvq).1).elim hvs hvt

/-- A vertex set `W` is an internal `s`--`t` vertex separator if `s, t ∉ W` and `t` is not
reachable from `s` avoiding `W`. -/
def IsInternalVertexSeparator (D : DirectedMultigraph V E) (s t : V) (W : Set V) : Prop :=
  s ∉ W ∧ t ∉ W ∧ ¬ ReachableAvoiding D.Arrow W s t

theorem isInternalVertexSeparator_def (D : DirectedMultigraph V E) (s t : V) (W : Set V) :
    D.IsInternalVertexSeparator s t W ↔
      s ∉ W ∧ t ∉ W ∧ ¬ ReachableAvoiding D.Arrow W s t := Iff.rfl

/-- A vertex set `W` is a set vertex separator from `X` to `Y`. -/
def IsSetVertexSeparator (D : DirectedMultigraph V E) (X Y W : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ ReachableAvoiding D.Arrow W x y

theorem isSetVertexSeparator_def (D : DirectedMultigraph V E) (X Y W : Set V) :
    D.IsSetVertexSeparator X Y W ↔ ∀ x ∈ X, ∀ y ∈ Y, ¬ ReachableAvoiding D.Arrow W x y :=
  Iff.rfl

/-- A vertex set `W` is an internal `X`--`Y` vertex separator if `W` is disjoint from `X` and `Y`
and separates `X` from `Y`. -/
def IsInternalSetVertexSeparator (D : DirectedMultigraph V E) (X Y W : Set V) : Prop :=
  Disjoint W X ∧ Disjoint W Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ ReachableAvoiding D.Arrow W x y

theorem isInternalSetVertexSeparator_def (D : DirectedMultigraph V E) (X Y W : Set V) :
    D.IsInternalSetVertexSeparator X Y W ↔
      Disjoint W X ∧ Disjoint W Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ ReachableAvoiding D.Arrow W x y :=
  Iff.rfl

/-- Weak duality for internally vertex-disjoint `s`--`t` walks and internal separators. -/
theorem card_paths_le_card_of_isInternalVertexSeparator [Fintype E]
    {D : DirectedMultigraph V E} {s t : V} {ι : Type*} [Fintype ι]
    {p : ι → D.DirectedWalk Finset.univ s t} (hp_path : ∀ i, (p i).IsPath)
    (hp : Pairwise fun i j ↦ (p i).InternallyVertexDisjoint (p j))
    {W : Finset V} (hW : D.IsInternalVertexSeparator s t (W : Set V)) : Fintype.card ι ≤ W.card :=
  TauCeti.card_le_card_of_not_reachableAvoiding
    (fun i j hij ↦ ((p i).internallyVertexDisjoint_iff_toArrowWalk
      (hp_path i) (hp_path j)).mp (hp hij)) hW.1 hW.2.1 hW.2.2

/-- Weak duality for vertex-disjoint `X`--`Y` walks and set vertex separators. -/
theorem card_paths_le_card_of_isSetVertexSeparator [Fintype E]
    {D : DirectedMultigraph V E} {X Y : Finset V} {ι : Type*} [Fintype ι]
    {a b : ι → V} (ha : ∀ i, a i ∈ X) (hb : ∀ i, b i ∈ Y)
    {p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i)}
    (hp : Pairwise fun i j ↦ (p i).vertices.Disjoint (p j).vertices)
    {W : Finset V} (hW : D.IsSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V)) :
    Fintype.card ι ≤ W.card :=
  TauCeti.card_le_card_of_forall_not_reachableAvoiding (P := fun i ↦ (p i).toArrowWalk)
    ha hb (by simpa using hp) hW

/-- Weak duality for internally vertex-disjoint `X`--`Y` paths and internal set separators. -/
theorem card_paths_le_card_of_isInternalSetVertexSeparator [Fintype E]
    {D : DirectedMultigraph V E} {X Y : Finset V} {ι : Type*} [Fintype ι]
    {a b : ι → V} (ha : ∀ i, a i ∈ X) (hb : ∀ i, b i ∈ Y)
    {p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i)} (hp_path : ∀ i, (p i).IsPath)
    (hp : Pairwise fun i j ↦ (p i).InternallyVertexDisjoint (p j))
    {W : Finset V} (hW : D.IsInternalSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V)) :
    Fintype.card ι ≤ W.card := by
  classical
  have hmem : ∀ i : ι, ∃ v ∈ (p i).internalVerts, v ∈ W := fun i ↦ by
    have hex : ∃ v ∈ (p i).vertices, v ∈ W := by
      by_contra! h
      exact hW.2.2 (a i) (ha i) (b i) (hb i) (TauCeti.reachableAvoiding_def.mpr
        ⟨(p i).toArrowWalk, by simpa [(p i).toArrowWalk_vertices] using h⟩)
    obtain ⟨v, hv, hvW⟩ := hex
    exact ⟨v, ((p i).mem_internalVerts_iff_of_isPath (hp_path i) v).mpr ⟨hv,
      fun h ↦ Set.disjoint_left.mp hW.1 hvW (h ▸ ha i),
      fun h ↦ Set.disjoint_left.mp hW.2.1 hvW (h ▸ hb i)⟩, hvW⟩
  choose g hg hgW using hmem; rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn g (fun i _ ↦ hgW i)
    fun i _ j _ hij ↦ by by_contra hne; exact hp hne (hg i) (hij ▸ hg j)

end DirectedVertexMenger

end DirectedMultigraph

/-! ### Terminal Collapse Quiver and Directed Vertex Menger Theorems -/

section CollapsedQuiver

private abbrev CollapsedV (V : Type*) (X Y : Finset V) := {v : V // v ∉ X ∧ v ∉ Y} ⊕ Bool

private def collapseVertex {V : Type*} [DecidableEq V] (X Y : Finset V) (v : V) :
    CollapsedV V X Y :=
  if hvX : v ∈ X then Sum.inr false else if hvY : v ∈ Y then Sum.inr true else Sum.inl ⟨v, hvX, hvY⟩

private lemma collapseVertex_eq_inr_false_iff {V : Type*} [DecidableEq V] {X Y : Finset V}
    {v : V} : collapseVertex X Y v = Sum.inr false ↔ v ∈ X := by
  simp only [collapseVertex]; split_ifs with hx hy <;> simp [hx]

private lemma collapseVertex_eq_inr_true_iff {V : Type*} [DecidableEq V] {X Y : Finset V}
    (hXY : Disjoint X Y) {v : V} : collapseVertex X Y v = Sum.inr true ↔ v ∈ Y := by
  simp only [collapseVertex]; split_ifs with hx hy <;> simp [*, Finset.disjoint_left.mp hXY]

private lemma collapseVertex_eq_inl_iff {V : Type*} [DecidableEq V] {X Y : Finset V} {v : V}
    {u : {v : V // v ∉ X ∧ v ∉ Y}} : collapseVertex X Y v = Sum.inl u ↔ v = u.1 := by
  simp only [collapseVertex]; split_ifs with hx hy
  · exact Iff.intro (fun h ↦ nomatch h) (fun h ↦ absurd (h ▸ hx) u.2.1)
  · exact Iff.intro (fun h ↦ nomatch h) (fun h ↦ absurd (h ▸ hy) u.2.2)
  · simp [Subtype.ext_iff]

private def CollapsedHom {V : Type*} (Q : V → V → Type*) [DecidableEq V]
    (X Y : Finset V) (u w : CollapsedV V X Y) : Type _ :=
  {a : Σ x y : V, Q x y // collapseVertex X Y a.1 = u ∧ collapseVertex X Y a.2.1 = w}

private lemma isEmpty_collapsedHom_source_sink {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {X Y : Finset V} (hXY : Disjoint X Y) (hno : ∀ x ∈ X, ∀ y ∈ Y, IsEmpty (Q x y)) :
    IsEmpty (CollapsedHom Q X Y (Sum.inr false) (Sum.inr true)) :=
  ⟨fun ⟨⟨x, y, e⟩, hx, hy⟩ ↦ (hno x (collapseVertex_eq_inr_false_iff.mp hx) y
    ((collapseVertex_eq_inr_true_iff hXY).mp hy)).false e⟩

private def mapCollapsedWalk {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {X Y : Finset V} : ∀ {u v : V}, ArrowWalk Q u v →
      ArrowWalk (CollapsedHom Q X Y) (collapseVertex X Y u) (collapseVertex X Y v)
  | _, _, .nil _ => ArrowWalk.nil _
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    ArrowWalk.cons (mapCollapsedWalk p) ⟨⟨_, _, e⟩, rfl, rfl⟩

private lemma collapsedWalk_vertices_cons {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {X Y : Finset V} {a b c : CollapsedV V X Y}
    (p : @Quiver.Path _ ⟨CollapsedHom Q X Y⟩ a b) (e : CollapsedHom Q X Y b c) :
    ArrowWalk.vertices (Q := CollapsedHom Q X Y)
        (@Quiver.Path.cons _ ⟨CollapsedHom Q X Y⟩ a b c p e) =
      ArrowWalk.vertices (Q := CollapsedHom Q X Y) p ++ [c] := by
  simp [List.concat_eq_append, ArrowWalk.vertices_cons (Q := CollapsedHom Q X Y) p e]

private lemma vertices_mapCollapsedWalk {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {X Y : Finset V} {u v : V} (p : ArrowWalk Q u v) :
    (mapCollapsedWalk (X := X) (Y := Y) p).vertices = p.vertices.map (collapseVertex X Y) := by
  induction p with
  | nil => simp [mapCollapsedWalk]
  | @cons b c p e ih =>
    have h1 := collapsedWalk_vertices_cons (Q := Q) (mapCollapsedWalk (X := X) (Y := Y) p)
      ⟨⟨b, c, e⟩, rfl, rfl⟩
    rw [mapCollapsedWalk, h1, ArrowWalk.vertices_cons (Q := Q) p e, List.concat_eq_append,
      List.map_append, ih, List.map_singleton]

private lemma vertices_cast_collapsed {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {X Y : Finset V} {u v u' v' : CollapsedV V X Y} (hu : u = u') (hv : v = v')
    (p : ArrowWalk (CollapsedHom Q X Y) u v) :
    (hu ▸ hv ▸ p : ArrowWalk (CollapsedHom Q X Y) u' v').vertices = p.vertices := by
  subst hu; subst hv; rfl

private theorem liftCollapsedPrefix {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {X Y : Finset V} {z : CollapsedV V X Y}
    (r : ArrowWalk (CollapsedHom Q X Y) (Sum.inr false) z)
    (hr : r.IsPath) (htau : Sum.inr true ∉ r.vertices) :
    ∀ u : {v : V // v ∉ X ∧ v ∉ Y}, z = Sum.inl u →
      ∃ a ∈ X, ∃ q : ArrowWalk Q a u.1, q.vertices.map (collapseVertex X Y) = r.vertices := by
  induction r with
  | nil => intro u hu; cases hu
  | @cons y z' r' e ih =>
    intro u hz'; subst hz'
    have hvert := collapsedWalk_vertices_cons (Q := Q) r' e
    have hr' := ArrowWalk.IsPath.of_cons (Q := CollapsedHom Q X Y) hr
    have htau' : Sum.inr true ∉ ArrowWalk.vertices (Q := CollapsedHom Q X Y) r' :=
      fun h ↦ htau (hvert ▸ List.mem_append_left _ h)
    rcases y with u' | (_ | _)
    · obtain ⟨a, ha, q', hq'⟩ := ih hr' htau' u' rfl
      rcases e with ⟨⟨x, y₀, arr⟩, hx, hy⟩
      obtain rfl := collapseVertex_eq_inl_iff.mp hx; obtain rfl := collapseVertex_eq_inl_iff.mp hy
      refine ⟨a, ha, ArrowWalk.cons q' arr, ?_⟩
      rw [ArrowWalk.vertices_cons, hvert, List.concat_eq_append, List.map_append, hq',
        List.map_singleton, collapseVertex_eq_inl_iff.mpr rfl]
    · cases r' with
      | nil =>
        rcases e with ⟨⟨x, y₀, arr⟩, hx, hy⟩
        have hxX := collapseVertex_eq_inr_false_iff.mp hx
        obtain rfl := collapseVertex_eq_inl_iff.mp hy
        refine ⟨x, hxX, ArrowWalk.cons (ArrowWalk.nil x) arr, ?_⟩
        rw [ArrowWalk.vertices_cons, hvert, ArrowWalk.vertices_nil, ArrowWalk.vertices_nil,
          List.concat_eq_append]
        simp [collapseVertex_eq_inr_false_iff.mpr hxX, collapseVertex_eq_inl_iff.mpr rfl]
      | cons r'' e'' =>
        exact absurd (@Quiver.Path.start_mem_vertices _ ⟨CollapsedHom Q X Y⟩ _ _ r'')
          (ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := CollapsedHom Q X Y) hr')
    · exact absurd (@Quiver.Path.end_mem_vertices _ ⟨CollapsedHom Q X Y⟩ _ _ r') htau'

private theorem liftCollapsedPath {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    {X Y : Finset V} (hXY : Disjoint X Y) (hno : ∀ x ∈ X, ∀ y ∈ Y, IsEmpty (Q x y))
    (P : ArrowWalk (CollapsedHom Q X Y) (Sum.inr false) (Sum.inr true)) (hP : P.IsPath) :
    ∃ a ∈ X, ∃ b ∈ Y, ∃ q : ArrowWalk Q a b,
      q.vertices.map (collapseVertex X Y) = P.vertices := by
  cases P with
  | @cons y _ r e =>
    have hvert := collapsedWalk_vertices_cons (Q := Q) r e
    have hr := ArrowWalk.IsPath.of_cons (Q := CollapsedHom Q X Y) hP
    have htau := ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := CollapsedHom Q X Y) hP
    rcases y with u | (_ | _)
    · obtain ⟨a, ha, q, hq⟩ := liftCollapsedPrefix r hr htau u rfl
      rcases e with ⟨⟨x, b, arr⟩, hx, hy⟩
      obtain rfl := collapseVertex_eq_inl_iff.mp hx
      have hbY := (collapseVertex_eq_inr_true_iff hXY).mp hy
      refine ⟨a, ha, b, hbY, ArrowWalk.cons q arr, ?_⟩
      rw [ArrowWalk.vertices_cons, hvert, List.concat_eq_append, List.map_append, hq,
        List.map_singleton, (collapseVertex_eq_inr_true_iff hXY).mpr hbY]
    · exact False.elim ((isEmpty_collapsedHom_source_sink hXY hno).false e)
    · exact absurd (@Quiver.Path.end_mem_vertices _ ⟨CollapsedHom Q X Y⟩ _ _ r) htau

private theorem exists_paths_quiver_internalSetVertexSeparator_card_eq
    {V : Type*} {Q : V → V → Type*} [Finite V]
    (X Y : Finset V) (hXY : Disjoint X Y) (hno : ∀ x ∈ X, ∀ y ∈ Y, IsEmpty (Q x y)) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, ArrowWalk Q (a i) (b i)) (W : Finset V),
      (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ ∀ v ∈ (P i).vertices, v ∈ (P j).vertices → v ∈ X ∨ v ∈ Y) ∧
      Disjoint W X ∧ Disjoint W Y ∧
      (∀ x ∈ X, ∀ y ∈ Y, ¬ ReachableAvoiding Q (W : Set V) x y) ∧ W.card = k := by
  classical
  obtain ⟨k, P', W', -, hP', hdisj', hσ, hτ, hsep', hk⟩ :=
    TauCeti.exists_paths_vertexSeparator_card_eq (Q := CollapsedHom Q X Y)
      (s := (Sum.inr false : CollapsedV V X Y)) (t := Sum.inr true) (by simp)
      (isEmpty_collapsedHom_source_sink hXY hno)
  choose a ha b hb P hmap using fun i ↦ liftCollapsedPath hXY hno (P' i) (hP' i)
  have hP : ∀ i, (P i).IsPath := fun i ↦ (ArrowWalk.isPath_def _).mpr
    (List.Nodup.of_map (collapseVertex X Y) (hmap i ▸ (ArrowWalk.isPath_def _).mp (hP' i)))
  have hint : ∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y :=
    fun i v hv hva hvb ↦ by
      have hnd : ((P i).vertices.map (collapseVertex X Y)).Nodup :=
        hmap i ▸ (ArrowWalk.isPath_def _).mp (hP' i)
      have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).mp hnd
      exact ⟨fun hvX ↦ hva (hinj v hv _ (@Quiver.Path.start_mem_vertices _ ⟨Q⟩ _ _ (P i))
          ((collapseVertex_eq_inr_false_iff.mpr hvX).trans
            (collapseVertex_eq_inr_false_iff.mpr (ha i)).symm)),
        fun hvY ↦ hvb (hinj v hv _ (@Quiver.Path.end_mem_vertices _ ⟨Q⟩ _ _ (P i))
          (((collapseVertex_eq_inr_true_iff hXY).mpr hvY).trans
            ((collapseVertex_eq_inr_true_iff hXY).mpr (hb i)).symm))⟩
  have hdisj : Pairwise fun i j ↦ ∀ v ∈ (P i).vertices, v ∈ (P j).vertices → v ∈ X ∨ v ∈ Y := by
    intro i j hij v hvi hvj
    rcases ArrowWalk.internallyDisjoint_def.mp (hdisj' hij) _
        (hmap i ▸ List.mem_map_of_mem hvi) (hmap j ▸ List.mem_map_of_mem hvj) with hc | hc
    · exact Or.inl (collapseVertex_eq_inr_false_iff.mp hc)
    · exact Or.inr ((collapseVertex_eq_inr_true_iff hXY).mp hc)
  let W : Finset V := W'.toLeft.map ⟨Subtype.val, Subtype.val_injective⟩
  have hsep : ∀ x ∈ X, ∀ y ∈ Y, ¬ ReachableAvoiding Q (W : Set V) x y := fun x hx y hy hr ↦ by
    obtain ⟨w, hw⟩ := TauCeti.reachableAvoiding_def.mp hr
    have hx' : collapseVertex X Y x = Sum.inr false := collapseVertex_eq_inr_false_iff.mpr hx
    have hy' : collapseVertex X Y y = Sum.inr true := (collapseVertex_eq_inr_true_iff hXY).mpr hy
    refine hsep' (TauCeti.reachableAvoiding_def.mpr
      ⟨hx' ▸ hy' ▸ mapCollapsedWalk w, fun z hz hzW' ↦ ?_⟩)
    rw [vertices_cast_collapsed hx' hy', vertices_mapCollapsedWalk, List.mem_map] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    rcases hcv : collapseVertex X Y v with u | (_ | _) <;> rw [hcv] at hzW'
    · exact hw v hv (Finset.mem_map.mpr ⟨u, Finset.mem_toLeft.mpr (Finset.mem_coe.mp hzW'),
        (collapseVertex_eq_inl_iff.mp hcv).symm⟩)
    · exact hσ hzW'
    · exact hτ hzW'
  have hWcard : W.card = k := by
    have hR : W'.toRight = ∅ := by ext b; cases b <;> simp [hσ, hτ]
    have hsum := Finset.card_toLeft_add_card_toRight (u := W')
    rw [hR, Finset.card_empty, add_zero] at hsum; simpa [W, hk] using hsum
  exact ⟨k, a, b, P, W, ha, hb, hP, hint, hdisj,
    Finset.disjoint_left.mpr (fun _ h _ ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h; exact u.2.1 ‹_›),
    Finset.disjoint_left.mpr (fun _ h _ ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h; exact u.2.2 ‹_›),
    hsep, hWcard⟩

end CollapsedQuiver

namespace DirectedMultigraph

section DirectedVertexMengerTheorems

variable {V E : Type*}

private lemma toDirectedWalk_isPath_and_internalVerts [Fintype E] {D : DirectedMultigraph V E}
    {X Y : Finset V} {k : ℕ} {a b : Fin k → V} (P : ∀ i, ArrowWalk D.Arrow (a i) (b i))
    (hP : ∀ i, (P i).IsPath) (hint : ∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) :
    let p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i) := fun i ↦ ArrowWalk.toDirectedWalk (P i)
    (∀ i, (p i).IsPath) ∧ ∀ i, ∀ v ∈ (p i).internalVerts, v ∉ X ∧ v ∉ Y := by
  intro p
  have hp : ∀ i, (p i).IsPath := fun i ↦ by
    rw [DirectedWalk.isPath_iff_toArrowWalk]; simpa [p] using hP i
  refine ⟨hp, fun i v hv ↦ ?_⟩
  obtain ⟨hv', hva, hvb⟩ := ((p i).mem_internalVerts_iff_of_isPath (hp i) v).mp hv
  rw [← DirectedWalk.toArrowWalk_vertices] at hv'
  simp only [p, ArrowWalk.toArrowWalk_toDirectedWalk] at hv'
  exact hint i v hv' hva hvb

/-- **Menger's theorem for internally vertex-disjoint `s`--`t` paths on `DirectedMultigraph`.** -/
theorem exists_paths_vertexSeparator_card_eq [Finite V] [Fintype E]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t)
    (hadj : ∀ e : E, ¬ (D.src e = s ∧ D.tgt e = t)) :
    ∃ (k : ℕ) (p : Fin k → D.DirectedWalk Finset.univ s t) (W : Finset V),
      Function.Injective p ∧ (∀ i, (p i).IsPath) ∧
      (Pairwise fun i j ↦ (p i).InternallyVertexDisjoint (p j)) ∧
      D.IsInternalVertexSeparator s t (W : Set V) ∧ W.card = k ∧
      ∀ W' : Finset V, D.IsInternalVertexSeparator s t (W' : Set V) → k ≤ W'.card := by
  classical
  obtain ⟨k, P, W, hinjP, hP, hdisj, hsW, htW, hW, hk⟩ :=
    TauCeti.exists_paths_vertexSeparator_card_eq (Q := D.Arrow) hst
      ⟨fun ⟨e, hs, ht⟩ ↦ hadj e ⟨hs, ht⟩⟩
  let p : Fin k → D.DirectedWalk Finset.univ s t := fun i ↦ ArrowWalk.toDirectedWalk (P i)
  have hp_path : ∀ i, (p i).IsPath := fun i ↦ by
    rw [DirectedWalk.isPath_iff_toArrowWalk]; simpa [p] using hP i
  have hp_disj : Pairwise fun i j ↦ (p i).InternallyVertexDisjoint (p j) := fun i j hij ↦
    ((p i).internallyVertexDisjoint_iff_toArrowWalk (hp_path i) (hp_path j)).mpr
      (by simpa [p] using hdisj hij)
  refine ⟨k, p, W, fun i j hij ↦ hinjP (by simpa [p] using congrArg DirectedWalk.toArrowWalk hij),
    hp_path, hp_disj, ⟨hsW, htW, hW⟩, hk, fun W' hW' ↦ ?_⟩
  simpa using card_paths_le_card_of_isInternalVertexSeparator hp_path hp_disj hW'

/-- **Menger's theorem for vertex-disjoint `X`--`Y` paths on `DirectedMultigraph`.** -/
theorem exists_paths_setVertexSeparator_card_eq [Finite V] [Fintype E]
    (D : DirectedMultigraph V E) (X Y : Finset V) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i))
      (W : Finset V), (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i, ∀ v ∈ (p i).internalVerts, v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ (p i).vertices.Disjoint (p j).vertices) ∧
      D.IsSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V) ∧ W.card = k ∧
      ∀ W' : Finset V, D.IsSetVertexSeparator (X : Set V) (Y : Set V) (W' : Set V) →
        k ≤ W'.card := by
  classical
  obtain ⟨k, a, b, P, W, ha, hb, hP, hint, hdisj, hW, hk⟩ :=
    TauCeti.exists_paths_setSeparator_card_eq (Q := D.Arrow) X Y
  obtain ⟨hp_path, hp_int⟩ := toDirectedWalk_isPath_and_internalVerts P hP hint
  have hp_disj : Pairwise fun i j ↦
      (ArrowWalk.toDirectedWalk (P i)).vertices.Disjoint
        (ArrowWalk.toDirectedWalk (P j)).vertices :=
    fun i j hij ↦ by simpa [← DirectedWalk.toArrowWalk_vertices] using hdisj hij
  refine ⟨k, a, b, fun i ↦ ArrowWalk.toDirectedWalk (P i), W, ha, hb, hp_path, hp_int, hp_disj,
    hW, hk, fun W' hW' ↦ ?_⟩
  simpa using card_paths_le_card_of_isSetVertexSeparator ha hb hp_disj hW'

/-- **Internal $X$--$Y$ vertex-separator Menger theorem on `DirectedMultigraph`.** For disjoint
`X, Y` with no direct arc from `X` to `Y`, the maximum number of internally vertex-disjoint
`X`--`Y` paths equals the minimum cardinality of a separator `W ⊆ V \ (X ∪ Y)`. -/
theorem exists_paths_internalSetVertexSeparator_card_eq [Finite V] [Fintype E]
    (D : DirectedMultigraph V E) {X Y : Finset V} (hXY : Disjoint X Y)
    (hno : ∀ e : E, D.src e ∈ X → D.tgt e ∉ Y) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i))
      (W : Finset V), (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i, ∀ v ∈ (p i).internalVerts, v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ (p i).InternallyVertexDisjoint (p j)) ∧
      D.IsInternalSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V) ∧ W.card = k ∧
      ∀ W' : Finset V, D.IsInternalSetVertexSeparator (X : Set V) (Y : Set V) (W' : Set V) →
        k ≤ W'.card := by
  classical
  obtain ⟨k, a, b, P, W, ha, hb, hP, hint, hdisj, hWX, hWY, hsep, hk⟩ :=
    exists_paths_quiver_internalSetVertexSeparator_card_eq (Q := D.Arrow) X Y hXY
      fun x hx y hy ↦ ⟨fun ⟨e, hs, ht⟩ ↦ hno e (hs ▸ hx) (ht ▸ hy)⟩
  obtain ⟨hp_path, hp_int⟩ := toDirectedWalk_isPath_and_internalVerts P hP hint
  let p : ∀ i, D.DirectedWalk Finset.univ (a i) (b i) := fun i ↦ ArrowWalk.toDirectedWalk (P i)
  have hp_disj : Pairwise fun i j ↦ (p i).InternallyVertexDisjoint (p j) := by
    intro i j hij v hvi hvj
    rcases hdisj hij v
      (by simpa [p, ← DirectedWalk.toArrowWalk_vertices] using
        (p i).internalVerts_subset_vertices hvi)
      (by simpa [p, ← DirectedWalk.toArrowWalk_vertices] using
        (p j).internalVerts_subset_vertices hvj) with hvX | hvY
    · exact (hp_int i v hvi).1 hvX
    · exact (hp_int i v hvi).2 hvY
  refine ⟨k, a, b, p, W, ha, hb, hp_path, hp_int, hp_disj,
    ⟨Finset.disjoint_coe.mpr hWX, Finset.disjoint_coe.mpr hWY, hsep⟩, hk, fun W' hW' ↦ ?_⟩
  simpa using card_paths_le_card_of_isInternalSetVertexSeparator ha hb hp_path hp_disj hW'

end DirectedVertexMengerTheorems

end DirectedMultigraph

/-! ### Undirected Multigraph Cut, Edge, and Internal Vertex Menger Bridges -/

namespace Graph

section UndirectedMenger

variable {V E : Type*}

/-- The finset of edges of `G` with one endpoint in `S` and the other outside `S`. -/
noncomputable def edgeCutFinset [Fintype E] (G : Graph V E) (S : Finset V) : Finset E := by
  classical exact Finset.univ.filter fun e ↦ e ∈ G.edgeCut (S : Set V)

theorem edgeCutFinset_def [Fintype E] (G : Graph V E) (S : Finset V) :
    G.edgeCutFinset S = @Finset.filter E (· ∈ G.edgeCut (S : Set V))
      (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_edgeCutFinset [Fintype E] (G : Graph V E) (S : Finset V) (e : E) :
    e ∈ G.edgeCutFinset S ↔ e ∈ G.edgeCut (S : Set V) := by classical simp [edgeCutFinset_def]

@[simp]
theorem coe_edgeCutFinset [Fintype E] (G : Graph V E) (S : Finset V) :
    (G.edgeCutFinset S : Set E) = G.edgeCut (S : Set V) := by ext e; simp

/-- An edge set `F` separates `s` and `t` in `G` if they are unreachable in `G.deleteEdges F`. -/
def IsEdgeSeparator (G : Graph V E) (s t : V) (F : Set E) : Prop :=
  ¬ (G.deleteEdges F).Reachable s t

theorem isEdgeSeparator_def (G : Graph V E) (s t : V) (F : Set E) :
    G.IsEdgeSeparator s t F ↔ ¬ (G.deleteEdges F).Reachable s t := Iff.rfl

/-- An edge set `F` separates `X` and `Y` in `G`. -/
def IsSetEdgeSeparator (G : Graph V E) (X Y : Set V) (F : Set E) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteEdges F).Reachable x y

theorem isSetEdgeSeparator_def (G : Graph V E) (X Y : Set V) (F : Set E) :
    G.IsSetEdgeSeparator X Y F ↔ ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteEdges F).Reachable x y := Iff.rfl

theorem isEdgeSeparator_edgeCutFinset [Fintype E] (G : Graph V E) {s t : V} {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) : G.IsEdgeSeparator s t (G.edgeCutFinset S : Set E) := by
  rw [isEdgeSeparator_def, coe_edgeCutFinset]; exact G.not_reachable_deleteEdges_edgeCut hs ht

theorem isSetEdgeSeparator_edgeCutFinset [Fintype E] (G : Graph V E) {X Y S : Finset V}
    (hXS : X ⊆ S) (hSY : Disjoint S Y) :
    G.IsSetEdgeSeparator (X : Set V) (Y : Set V) (G.edgeCutFinset S : Set E) := fun _ hx _ hy ↦ by
  rw [coe_edgeCutFinset]
  exact G.not_reachable_deleteEdges_edgeCut (hXS hx) (fun hyS ↦ Finset.disjoint_left.mp hSY hyS hy)

/-- Weak duality for edge-disjoint `s`--`t` walks and edge separators. -/
theorem card_paths_le_card_of_isEdgeSeparator {G : Graph V E} {s t : V} {ι : Type*} [Fintype ι]
    {P : ι → G.Walk s t} (hs : s ∈ V(G)) (hP : Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges)
    {F : Finset E} (hF : G.IsEdgeSeparator s t (F : Set E)) : Fintype.card ι ≤ F.card := by
  simpa using G.card_le_encard_of_not_reachable_deleteEdges hP hs hF

/-- Weak duality for edge-disjoint `X`--`Y` walks and set edge separators. -/
theorem card_paths_le_card_of_isSetEdgeSeparator {G : Graph V E} {X Y : Set V} {ι : Type*}
    [Fintype ι] {a b : ι → V} (ha : ∀ i, a i ∈ X) (hb : ∀ i, b i ∈ Y)
    {P : ∀ i, G.Walk (a i) (b i)} (hstart : ∀ i, a i ∈ V(G))
    (hP : Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges)
    {F : Finset E} (hF : G.IsSetEdgeSeparator X Y (F : Set E)) : Fintype.card ι ≤ F.card := by
  simpa using G.card_le_encard_of_forall_not_reachable_deleteEdges ha hb hstart hP hF

private lemma start_mem_vertexSet_of_walk_ne {G : Graph V E} {s t : V} (hst : s ≠ t)
    (P : G.Walk s t) : s ∈ V(G) :=
  P.support_subset_vertexSet_of_pos (Nat.pos_of_ne_zero fun h ↦ hst (P.eq_of_length_eq_zero h))
    s (Walk.start_mem_support _)

/-- **Menger's theorem for edge-disjoint `s`--`t` paths and edge separators on `Graph`.** -/
theorem exists_paths_isEdgeSeparator_card_eq (G : Graph V E) [Finite V(G)] [Finite E(G)]
    {s t : V} (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → G.Walk s t) (F : Finset E),
      (∀ i, (P i).IsPath) ∧ (Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) ∧
      (F : Set E) ⊆ E(G) ∧ G.IsEdgeSeparator s t (F : Set E) ∧ F.card = k ∧
      ∀ F' : Finset E, G.IsEdgeSeparator s t (F' : Set E) → k ≤ F'.card := by
  obtain ⟨k, P, F, hP, hdisj, hFE, hF, hk⟩ := Graph.exists_paths_edgeSeparator_card_eq (G := G) hst
  refine ⟨k, P, F, hP, hdisj, hFE, hF, hk, fun F' hF' ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le _
  · simpa using G.card_paths_le_card_of_isEdgeSeparator
      (start_mem_vertexSet_of_walk_ne hst (P ⟨0, hkpos⟩)) hdisj hF'

private lemma edgeCutFinset_reachSet_subset (G : Graph V E) [Fintype E]
    (X S : Finset V) (F : Finset E)
    (hS_out : ∀ v ∈ S, v ∈ X ∨ ∃ x ∈ X, (G.deleteEdges (F : Set E)).Reachable x v)
    (hS_in : ∀ w ∈ V(G), (∃ x ∈ X, (G.deleteEdges (F : Set E)).Reachable x w) → w ∈ S) :
    G.edgeCutFinset S ⊆ F := by
  intro e he; rw [mem_edgeCutFinset, mem_edgeCut_iff] at he
  obtain ⟨u, w, huw, huS, hwS⟩ := he; by_contra heF
  obtain ⟨x, hx, hrx⟩ : ∃ x ∈ X, (G.deleteEdges (F : Set E)).Reachable x u := by
    rcases hS_out u huS with huX | h
    · exact ⟨u, huX, Reachable.refl (by simpa using huw.left_mem)⟩
    · exact h
  have hlink : (G.deleteEdges (F : Set E)).IsLink e u w := by
    rw [deleteEdges_isLink]; exact ⟨huw, heF⟩
  exact hwS (hS_in w huw.right_mem ⟨x, hx, hrx.trans hlink.reachable⟩)

private lemma exists_reachFinset_edgeCut {G : Graph V E} [Finite V(G)] [Fintype E]
    (X Y : Finset V) (F : Finset E)
    (hsep : G.IsSetEdgeSeparator (X : Set V) (Y : Set V) (F : Set E)) (hXY : Disjoint X Y) :
    ∃ S : Finset V, X ⊆ S ∧ Disjoint S Y ∧ G.edgeCutFinset S ⊆ F := by
  classical
  let Sact : Set V(G) := {v : V(G) | ∃ x ∈ X, (G.deleteEdges (F : Set E)).Reachable x v}
  let S : Finset V := X ∪ (Set.toFinite Sact).toFinset.map (Function.Embedding.subtype _)
  refine ⟨S, Finset.subset_union_left, Finset.disjoint_left.mpr fun y hyS hyY ↦ ?_,
    edgeCutFinset_reachSet_subset G X S F (fun v hv ↦ by
      rcases Finset.mem_union.mp hv with hvX | hvM
      · exact Or.inl hvX
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hvM
        exact Or.inr ((Set.Finite.mem_toFinset _).mp hu))
      fun w hwG hw ↦ Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨⟨w, hwG⟩, (Set.Finite.mem_toFinset _).mpr hw, rfl⟩)⟩
  rcases Finset.mem_union.mp hyS with hyX | hyA
  · exact Finset.disjoint_left.mp hXY hyX hyY
  · obtain ⟨v, hv, hvy⟩ := Finset.mem_map.mp hyA
    obtain ⟨x, hx, hxy⟩ := (Set.Finite.mem_toFinset _).mp hv
    exact hsep x hx y hyY (hvy ▸ hxy)

/-- **Menger's theorem for edge-disjoint `s`--`t` paths and `[S, Sᶜ]` edge cuts on `Graph`.** -/
theorem exists_paths_edgeCut_card_eq (G : Graph V E) [Finite V(G)] [Fintype E]
    {s t : V} (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → G.Walk s t) (S : Finset V),
      (∀ i, (P i).IsPath) ∧ (Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) ∧
      s ∈ S ∧ t ∉ S ∧ (G.edgeCutFinset S).card = k ∧
      ∀ S' : Finset V, s ∈ S' → t ∉ S' → k ≤ (G.edgeCutFinset S').card := by
  classical
  obtain ⟨k, P, F, hP, hdisj, _, hsep, hk, -⟩ := G.exists_paths_isEdgeSeparator_card_eq hst
  obtain ⟨S, hsS, htS, hsub⟩ := exists_reachFinset_edgeCut (G := G) {s} {t} F
    (fun _ hx _ hy ↦ by
      simpa [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] using
        (G.isEdgeSeparator_def s t (F : Set E)).mp hsep)
    (Finset.disjoint_singleton.mpr hst)
  have hS : s ∈ S := hsS (Finset.mem_singleton_self s)
  have hT : t ∉ S := fun h ↦ Finset.disjoint_left.mp htS h (Finset.mem_singleton_self t)
  have hbound : ∀ S' : Finset V, s ∈ S' → t ∉ S' → k ≤ (G.edgeCutFinset S').card :=
    fun S' hs' ht' ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Nat.zero_le _
      · simpa using G.card_paths_le_card_of_isEdgeSeparator
          (start_mem_vertexSet_of_walk_ne hst (P ⟨0, hkpos⟩)) hdisj
          (G.isEdgeSeparator_edgeCutFinset hs' ht')
  exact ⟨k, P, S, hP, hdisj, hS, hT,
    le_antisymm (hk ▸ Finset.card_le_card hsub) (hbound S hS hT), hbound⟩

/-- **Menger's theorem for edge-disjoint `X`--`Y` paths and set edge separators on `Graph`.** -/
theorem exists_paths_isSetEdgeSeparator_card_eq (G : Graph V E) [Finite V(G)] [Finite E(G)]
    {X Y : Finset V} (hXY : Disjoint X Y) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)) (F : Finset E),
      (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) ∧ (F : Set E) ⊆ E(G) ∧
      G.IsSetEdgeSeparator (X : Set V) (Y : Set V) (F : Set E) ∧ F.card = k ∧
      ∀ F' : Finset E, G.IsSetEdgeSeparator (X : Set V) (Y : Set V) (F' : Set E) →
        k ≤ F'.card := by
  obtain ⟨k, a, b, P, F, ha, hb, hP, hint, hdisj, hFE, hF, hk⟩ :=
    Graph.exists_paths_setEdgeSeparator_card_eq (G := G) hXY
  have hstart : ∀ i, a i ∈ V(G) := fun i ↦ start_mem_vertexSet_of_walk_ne
    (fun h ↦ Finset.disjoint_left.mp hXY (ha i) (h ▸ hb i)) (P i)
  refine ⟨k, a, b, P, F, ha, hb, hP, hint, hdisj, hFE, hF, hk, fun F' hF' ↦ ?_⟩
  simpa using G.card_paths_le_card_of_isSetEdgeSeparator ha hb hstart hdisj hF'

/-- **Menger's theorem for edge-disjoint `X`--`Y` paths and `[S, Sᶜ]` edge cuts on `Graph`.** -/
theorem exists_paths_setEdgeCut_card_eq (G : Graph V E) [Finite V(G)] [Fintype E]
    {X Y : Finset V} (hXY : Disjoint X Y) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)) (S : Finset V),
      (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges) ∧
      X ⊆ S ∧ Disjoint S Y ∧ (G.edgeCutFinset S).card = k ∧
      ∀ S' : Finset V, X ⊆ S' → Disjoint S' Y → k ≤ (G.edgeCutFinset S').card := by
  classical
  obtain ⟨k, a, b, P, F, ha, hb, hP, hint, hdisj, _, hsep, hk, -⟩ :=
    G.exists_paths_isSetEdgeSeparator_card_eq hXY
  have hstart : ∀ i, a i ∈ V(G) := fun i ↦ start_mem_vertexSet_of_walk_ne
    (fun h ↦ Finset.disjoint_left.mp hXY (ha i) (h ▸ hb i)) (P i)
  obtain ⟨S, hXS, hSY, hsub⟩ := exists_reachFinset_edgeCut (G := G) X Y F hsep hXY
  have hle : k ≤ (G.edgeCutFinset S).card := by
    simpa using G.card_paths_le_card_of_isSetEdgeSeparator ha hb hstart hdisj
      (G.isSetEdgeSeparator_edgeCutFinset hXS hSY)
  refine ⟨k, a, b, P, S, ha, hb, hP, hint, hdisj, hXS, hSY,
    le_antisymm (hk ▸ Finset.card_le_card hsub) hle, fun S' hXS' hS'Y ↦ by
      simpa using G.card_paths_le_card_of_isSetEdgeSeparator ha hb hstart hdisj
        (G.isSetEdgeSeparator_edgeCutFinset hXS' hS'Y)⟩

/-- The internal vertices of an undirected walk `p : G.Walk x y`, excluding both endpoints. -/
def Walk.internalVerts {G : Graph V E} {x y : V} (p : G.Walk x y) : List V :=
  p.support.tail.dropLast

theorem Walk.internalVerts_def {G : Graph V E} {x y : V} (p : G.Walk x y) :
    p.internalVerts = p.support.tail.dropLast := by rfl

@[simp]
theorem Walk.internalVerts_nil {G : Graph V E} (x : V) :
    (Walk.nil : G.Walk x x).internalVerts = [] := by simp [Walk.internalVerts_def]

theorem Walk.internalVerts_subset_support {G : Graph V E} {x y : V} (p : G.Walk x y) :
    p.internalVerts ⊆ p.support := fun _ hz ↦ List.mem_of_mem_tail (List.dropLast_subset _ hz)

theorem Walk.mem_internalVerts_iff_of_isPath {G : Graph V E} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (z : V) : z ∈ p.internalVerts ↔ z ∈ p.support ∧ z ≠ x ∧ z ≠ y := by
  cases p with
  | nil => simp [Walk.internalVerts_nil]
  | @cons x u y e he q =>
    rw [internalVerts_def, Walk.support_cons, List.tail_cons]
    exact DirectedMultigraph.mem_dropLast_iff_of_nodup (by simpa [Walk.isPath_def] using hp)
      (by simpa using List.dropLast_append_getLast q.support_ne_nil) z

/-- A vertex set `W` is an internal `s`--`t` vertex separator in `G`. -/
def IsInternalVertexSeparator (G : Graph V E) (s t : V) (W : Set V) : Prop :=
  s ∉ W ∧ t ∉ W ∧ ¬ (G.deleteVerts W).Reachable s t

theorem isInternalVertexSeparator_def (G : Graph V E) (s t : V) (W : Set V) :
    G.IsInternalVertexSeparator s t W ↔ s ∉ W ∧ t ∉ W ∧ ¬ (G.deleteVerts W).Reachable s t :=
  Iff.rfl

/-- A vertex set `W` is a set vertex separator between `X` and `Y` in `G`. -/
def IsSetVertexSeparator (G : Graph V E) (X Y W : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteVerts W).Reachable x y

theorem isSetVertexSeparator_def (G : Graph V E) (X Y W : Set V) :
    G.IsSetVertexSeparator X Y W ↔ ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteVerts W).Reachable x y := Iff.rfl

/-- A vertex set `W` is an internal `X`--`Y` vertex separator in `G`. -/
def IsInternalSetVertexSeparator (G : Graph V E) (X Y W : Set V) : Prop :=
  Disjoint W X ∧ Disjoint W Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteVerts W).Reachable x y

theorem isInternalSetVertexSeparator_def (G : Graph V E) (X Y W : Set V) :
    G.IsInternalSetVertexSeparator X Y W ↔
      Disjoint W X ∧ Disjoint W Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteVerts W).Reachable x y :=
  Iff.rfl

/-- Weak duality for internally disjoint `s`--`t` walks and internal vertex separators. -/
theorem card_paths_le_card_of_isInternalVertexSeparator {G : Graph V E} {s t : V} {ι : Type*}
    [Fintype ι] {P : ι → G.Walk s t} (hs : s ∈ V(G))
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    {W : Finset V} (hW : G.IsInternalVertexSeparator s t (W : Set V)) :
    Fintype.card ι ≤ W.card := by
  simpa using G.card_le_encard_of_not_reachable_deleteVerts hP hs hW.1 hW.2.1 hW.2.2

/-- Weak duality for vertex-disjoint `X`--`Y` walks and set vertex separators. -/
theorem card_paths_le_card_of_isSetVertexSeparator {G : Graph V E} {X Y : Finset V}
    (hX : (X : Set V) ⊆ V(G)) {ι : Type*} [Fintype ι] {a b : ι → V}
    (ha : ∀ i, a i ∈ X) (hb : ∀ i, b i ∈ Y) {P : ∀ i, G.Walk (a i) (b i)}
    (hP : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support)
    {W : Finset V} (hW : G.IsSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V)) :
    Fintype.card ι ≤ W.card :=
  G.card_le_card_of_forall_not_reachable_deleteVerts hX ha hb hP hW

/-- Weak duality for internally disjoint `X`--`Y` paths and internal set separators. -/
theorem card_paths_le_card_of_isInternalSetVertexSeparator {G : Graph V E} {X Y : Finset V}
    (hX : (X : Set V) ⊆ V(G)) {ι : Type*} [Fintype ι] {a b : ι → V}
    (ha : ∀ i, a i ∈ X) (hb : ∀ i, b i ∈ Y) {P : ∀ i, G.Walk (a i) (b i)}
    (hP_path : ∀ i, (P i).IsPath)
    (hP : Pairwise fun i j ↦ (P i).internalVerts.Disjoint (P j).internalVerts)
    {W : Finset V} (hW : G.IsInternalSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V)) :
    Fintype.card ι ≤ W.card := by
  classical
  have hmem : ∀ i : ι, ∃ v ∈ (P i).internalVerts, v ∈ W := fun i ↦ by
    have hex : ∃ v ∈ (P i).support, v ∈ W := by
      by_contra! h
      exact hW.2.2 (a i) (ha i) (b i) (hb i)
        (reachable_deleteVerts_iff_exists_walk.mpr ⟨P i, hX (ha i), h⟩)
    obtain ⟨v, hv, hvW⟩ := hex
    exact ⟨v, ((P i).mem_internalVerts_iff_of_isPath (hP_path i) v).mpr ⟨hv,
      fun h ↦ Set.disjoint_left.mp hW.1 hvW (h ▸ ha i),
      fun h ↦ Set.disjoint_left.mp hW.2.1 hvW (h ▸ hb i)⟩, hvW⟩
  choose g hg hgW using hmem; rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn g (fun i _ ↦ hgW i)
    fun i _ j _ hij ↦ by by_contra hne; exact hP hne (hg i) (hij ▸ hg j)

/-- **Menger's theorem for internally vertex-disjoint `s`--`t` paths on `Graph`.** -/
theorem exists_paths_isInternalVertexSeparator_card_eq (G : Graph V E) [Finite V(G)]
    {s t : V} (hst : s ≠ t) (hadj : ¬ G.Adj s t) :
    ∃ (k : ℕ) (P : Fin k → G.Walk s t) (W : Finset V),
      Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧ (W : Set V) ⊆ V(G) ∧
      G.IsInternalVertexSeparator s t (W : Set V) ∧ W.card = k ∧
      ∀ W' : Finset V, G.IsInternalVertexSeparator s t (W' : Set V) → k ≤ W'.card := by
  obtain ⟨k, P, W, hinj, hP, hdisj, hWV, hsW, htW, hW, hk⟩ :=
    Graph.exists_paths_vertexSeparator_card_eq (G := G) hst hadj
  refine ⟨k, P, W, hinj, hP, hdisj, hWV, ⟨hsW, htW, hW⟩, hk, fun W' hW' ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le _
  · simpa using G.card_paths_le_card_of_isInternalVertexSeparator
      (start_mem_vertexSet_of_walk_ne hst (P ⟨0, hkpos⟩)) hdisj hW'

/-- **Menger's theorem for vertex-disjoint `X`--`Y` paths on `Graph`.** -/
theorem exists_paths_setVertexSeparator_card_eq (G : Graph V E) [Finite V(G)]
    (X Y : Finset V) (hX : (X : Set V) ⊆ V(G)) (hY : (Y : Set V) ⊆ V(G)) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)) (W : Finset V),
      (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ (P i).support.Disjoint (P j).support) ∧ (W : Set V) ⊆ V(G) ∧
      G.IsSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V) ∧ W.card = k ∧
      ∀ W' : Finset V, G.IsSetVertexSeparator (X : Set V) (Y : Set V) (W' : Set V) →
        k ≤ W'.card := by
  obtain ⟨k, a, b, P, W, ha, hb, hP, hint, hdisj, hWV, hW, hk⟩ :=
    Graph.exists_paths_setSeparator_card_eq (G := G) X Y hX hY
  exact ⟨k, a, b, P, W, ha, hb, hP, hint, hdisj, hWV, hW, hk, fun W' hW' ↦ by
    simpa using G.card_paths_le_card_of_isSetVertexSeparator hX ha hb hdisj hW'⟩

/-- **Internal $X$--$Y$ vertex-separator Menger theorem on `Graph`.** For disjoint finite sets
`X, Y ⊆ V(G)` with no edge linking `X` to `Y`, the maximum number of internally vertex-disjoint
`X`--`Y` paths equals the minimum cardinality of a separator `W ⊆ V(G) \ (X ∪ Y)`. -/
theorem exists_paths_internalSetVertexSeparator_card_eq (G : Graph V E) [Finite V(G)]
    {X Y : Finset V} (hX : (X : Set V) ⊆ V(G)) (hY : (Y : Set V) ⊆ V(G))
    (hXY : Disjoint X Y) (hno : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)) (W : Finset V),
      (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).internalVerts, v ∉ X ∧ v ∉ Y) ∧
      (Pairwise fun i j ↦ (P i).internalVerts.Disjoint (P j).internalVerts) ∧
      (W : Set V) ⊆ V(G) ∧ G.IsInternalSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V) ∧
      W.card = k ∧
      ∀ W' : Finset V, G.IsInternalSetVertexSeparator (X : Set V) (Y : Set V) (W' : Set V) →
        k ≤ W'.card := by
  classical
  let X' : Finset V(G) := X.subtype (· ∈ V(G))
  let Y' : Finset V(G) := Y.subtype (· ∈ V(G))
  have hXY' : Disjoint X' Y' := Finset.disjoint_left.mpr fun _ hvX hvY ↦
    Finset.disjoint_left.mp hXY (Finset.mem_subtype.mp hvX) (Finset.mem_subtype.mp hvY)
  have hno' : ∀ x ∈ X', ∀ y ∈ Y', IsEmpty (G.BidirectedHom x y) := fun x hx y hy ↦
    isEmpty_bidirectedHom
      (hno x.1 (Finset.mem_subtype.mp hx) y.1 (Finset.mem_subtype.mp hy)) x.2 y.2
  obtain ⟨k, a, b, Q, W', ha', hb', hQ, hint', hdisj', hWX', hWY', hsep', hk⟩ :=
    exists_paths_quiver_internalSetVertexSeparator_card_eq (Q := G.BidirectedHom) X' Y' hXY' hno'
  let P : ∀ i, G.Walk (a i).1 (b i).1 := fun i ↦ (Q i).toGraphWalk
  have ha : ∀ i, (a i).1 ∈ X := fun i ↦ Finset.mem_subtype.mp (ha' i)
  have hb : ∀ i, (b i).1 ∈ Y := fun i ↦ Finset.mem_subtype.mp (hb' i)
  have hP : ∀ i, (P i).IsPath := fun i ↦ (Q i).isPath_toGraphWalk_iff.mpr (hQ i)
  have hint : ∀ i, ∀ v ∈ (P i).internalVerts, v ∉ X ∧ v ∉ Y := fun i v hv ↦ by
    obtain ⟨hvS, hva, hvb⟩ := ((P i).mem_internalVerts_iff_of_isPath (hP i) v).mp hv
    obtain ⟨hvG, hvQ⟩ := (Q i).mem_support_toGraphWalk_iff.mp hvS
    have hvint := hint' i ⟨v, hvG⟩ hvQ
      (fun h ↦ hva (congrArg Subtype.val h)) (fun h ↦ hvb (congrArg Subtype.val h))
    exact ⟨fun hx ↦ hvint.1 (Finset.mem_subtype.mpr hx),
      fun hy ↦ hvint.2 (Finset.mem_subtype.mpr hy)⟩
  have hdisj : Pairwise fun i j ↦ (P i).internalVerts.Disjoint (P j).internalVerts := by
    intro i j hij v hvi hvj
    obtain ⟨hvG, hviQ⟩ := (Q i).mem_support_toGraphWalk_iff.mp
      (((P i).mem_internalVerts_iff_of_isPath (hP i) v).mp hvi).1
    have hvjQ := ((Q j).mem_support_toGraphWalk_iff.mp
      (((P j).mem_internalVerts_iff_of_isPath (hP j) v).mp hvj).1).2
    rcases hdisj' hij ⟨v, hvG⟩ hviQ hvjQ with hvX | hvY
    · exact (hint i v hvi).1 (Finset.mem_subtype.mp hvX)
    · exact (hint i v hvi).2 (Finset.mem_subtype.mp hvY)
  let W : Finset V := W'.map (Function.Embedding.subtype _)
  have hsep : G.IsInternalSetVertexSeparator (X : Set V) (Y : Set V) (W : Set V) :=
    ⟨Set.disjoint_left.mpr (fun _ h hx ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
        exact Finset.disjoint_left.mp hWX' hu (Finset.mem_subtype.mpr hx)),
      Set.disjoint_left.mpr (fun _ h hy ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
        exact Finset.disjoint_left.mp hWY' hu (Finset.mem_subtype.mpr hy)),
      fun x hx y hy ↦ not_reachable_deleteVerts_map_subtype
        (hsep' ⟨x, hX hx⟩ (Finset.mem_subtype.mpr hx) ⟨y, hY hy⟩ (Finset.mem_subtype.mpr hy))⟩
  refine ⟨k, fun i ↦ (a i).1, fun i ↦ (b i).1, P, W, ha, hb, hP, hint, hdisj,
    fun _ h ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h; exact u.2, hsep,
    by simpa [W] using hk, fun W'' hW'' ↦ ?_⟩
  simpa using G.card_paths_le_card_of_isInternalSetVertexSeparator hX ha hb hP hdisj hW''

end UndirectedMenger

end Graph

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete 5-vertex directed multigraph witnessing internal $X$--$Y$ vertex Menger with
`X = {0, 1}`, `Y = {4}`, minimum internal separator `{2, 3}` of size `2` (contrasting `{4}`
of size `1`), and a value-`2` flow decomposition. -/
theorem DirectedMultigraph.witness_internalSetMenger :
    let D : DirectedMultigraph (Fin 5) (Fin 4) := { src := ![0, 2, 1, 3], tgt := ![2, 4, 3, 4] }
    let X : Finset (Fin 5) := {0, 1}; let Y : Finset (Fin 5) := {4}; let W : Finset (Fin 5) :=
      {2, 3}
    Disjoint X Y ∧ (∀ e, D.src e ∈ X → D.tgt e ∉ Y) ∧
      D.IsInternalSetVertexSeparator (X : Set (Fin 5)) (Y : Set (Fin 5)) (W : Set (Fin 5)) ∧
      W.card = 2 ∧
      ¬ D.IsInternalSetVertexSeparator (X : Set (Fin 5)) (Y : Set (Fin 5)) ({4} : Set (Fin 5)) ∧
      ∃ p : Fin 2 → D.DirectedWalk Finset.univ 0 4, (∀ i, (p i).IsPath) ∧
        ∀ e : Fin 4, ∑ i, (p i).pathIndicator e ≤ (![2, 2, 0, 0] : Fin 4 → ℕ) e := by
  intro D X Y W
  have hstep : ∀ e : Fin 4, D.src e ∈ X → D.tgt e ∉ W → D.tgt e ∈ X := by decide
  have hsep : D.IsInternalSetVertexSeparator (X : Set (Fin 5)) (Y : Set (Fin 5))
      (W : Set (Fin 5)) :=
    ⟨Finset.disjoint_coe.mpr (by decide), Finset.disjoint_coe.mpr (by decide),
      fun x hx y hy hr ↦ Finset.disjoint_left.mp (by decide : Disjoint X Y) (hr.mem_of_mem hx
        (by rintro v w ⟨e, rfl, rfl⟩ hv _ hw; exact hstep e hv hw)) hy⟩
  have hnot_int : ¬ D.IsInternalSetVertexSeparator (X : Set (Fin 5)) (Y : Set (Fin 5))
      ({4} : Set (Fin 5)) := fun ⟨_, hWY, _⟩ ↦
    Set.disjoint_right.mp hWY (show (4 : Fin 5) ∈ (Y : Set (Fin 5)) by decide) rfl
  obtain ⟨p, hp, hsum⟩ := D.exists_paths_sum_le_flow (s := (0 : Fin 5)) (t := 4) (by decide) 2
    ![2, 2, 0, 0] (by decide) (by decide)
  exact ⟨by decide, by decide, hsep, by decide, hnot_int, p, hp, hsum⟩

/-- Concrete 5-vertex undirected multigraph witnessing internal $X$--$Y$ vertex Menger with
`X = {0, 1}`, `Y = {4}`, two internally vertex-disjoint `X`--`Y` paths through `2` and `3`, and
minimum internal separator `{2, 3}` of size `2`. -/
theorem Graph.witness_internalSetMenger :
    let D : DirectedMultigraph (Fin 5) (Fin 4) := { src := ![0, 2, 1, 3], tgt := ![2, 4, 3, 4] }
    let G : Graph (Fin 5) (Fin 4) := D.toGraph
    let X : Finset (Fin 5) := {0, 1}; let Y : Finset (Fin 5) := {4}
    ∃ (k : ℕ) (a b : Fin k → Fin 5) (P : ∀ i, G.Walk (a i) (b i)) (W : Finset (Fin 5)),
      (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
      (Pairwise fun i j ↦ (P i).internalVerts.Disjoint (P j).internalVerts) ∧
      G.IsInternalSetVertexSeparator (X : Set (Fin 5)) (Y : Set (Fin 5)) (W : Set (Fin 5)) ∧
      W.card = k ∧ k = 2 := by
  intro D G X Y
  have hX : (X : Set (Fin 5)) ⊆ G.vertexSet := fun _ _ ↦ trivial
  have hY : (Y : Set (Fin 5)) ⊆ G.vertexSet := fun _ _ ↦ trivial
  have hXY : Disjoint X Y := by decide
  have hlink : ∀ e u v, G.IsLink e u v →
    (D.src e = u ∧ D.tgt e = v) ∨ (D.src e = v ∧ D.tgt e = u) :=
    fun e u v h ↦ (DirectedMultigraph.toGraph_isLink D e u v).mp h
  have hno_step : ∀ e : Fin 4, ∀ u v : Fin 5,
      (D.src e = u ∧ D.tgt e = v) ∨ (D.src e = v ∧ D.tgt e = u) → ¬ (u ∈ X ∧ v ∈ Y) := by decide
  obtain ⟨k, a, b, P, W, ha, hb, hP, -, hdisj, -, hsep, hk, hopt⟩ :=
    G.exists_paths_internalSetVertexSeparator_card_eq hX hY hXY
      fun x hx y hy ⟨e, he⟩ ↦ hno_step e x y (hlink e x y he) ⟨hx, hy⟩
  have hstepW : ∀ e : Fin 4, ∀ u v : Fin 5,
      ((D.src e = u ∧ D.tgt e = v) ∨ (D.src e = v ∧ D.tgt e = u)) →
      u ∈ X → v ∉ ({2, 3} : Finset (Fin 5)) → v ∈ X := by decide
  have hk_le : k ≤ 2 := (hopt {2, 3} ⟨Finset.disjoint_coe.mpr (by decide),
      Finset.disjoint_coe.mpr (by decide), fun x hx y hy hr ↦ by
    obtain ⟨p, -, hp⟩ := Graph.reachable_deleteVerts_iff_exists_walk.mp hr
    have hmem : ∀ {u v : Fin 5} (q : G.Walk u v), u ∈ X →
        (∀ z ∈ q.support, z ∉ ({2, 3} : Finset (Fin 5))) → v ∈ X := by
      intro u v q hu hq
      induction q with
      | nil => exact hu
      | @cons x' w' _ e he q' ih =>
        exact ih (hstepW e x' w' (hlink e x' w' he) hu
          (hq w' (by rw [Graph.Walk.support_cons]; simp))) fun z hz ↦
            hq z (by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
    exact Finset.disjoint_left.mp hXY
      (hmem p hx fun z hz hzm ↦ hp z hz (by simpa using hzm)) hy⟩).trans (by decide)
  have hL : ∀ e u v, D.src e = u ∧ D.tgt e = v → G.IsLink e u v :=
    fun e u v h ↦ (DirectedMultigraph.toGraph_isLink D e u v).mpr (Or.inl h)
  let hp0 : G.Walk 0 4 := .cons 0 (hL 0 0 2 ⟨rfl, rfl⟩) (.cons 1 (hL 1 2 4 ⟨rfl, rfl⟩) .nil)
  let hp1 : G.Walk 1 4 := .cons 2 (hL 2 1 3 ⟨rfl, rfl⟩) (.cons 3 (hL 3 3 4 ⟨rfl, rfl⟩) .nil)
  have hs0 : hp0.support = [0, 2, 4] := by
    rw [Graph.Walk.support_cons, Graph.Walk.support_cons, Graph.Walk.support_nil]
  have hs1 : hp1.support = [1, 3, 4] := by
    rw [Graph.Walk.support_cons, Graph.Walk.support_cons, Graph.Walk.support_nil]
  let P₀ : ∀ i : Fin 2, G.Walk ((![0, 1] : Fin 2 → Fin 5) i) ((![4, 4] : Fin 2 → Fin 5) i)
    | 0 => hp0 | 1 => hp1
  have hP₀ : ∀ i : Fin 2, (P₀ i).IsPath := Fin.forall_fin_two.mpr
    ⟨by change hp0.IsPath; rw [Graph.Walk.isPath_def, hs0]; decide,
     by change hp1.IsPath; rw [Graph.Walk.isPath_def, hs1]; decide⟩
  have hdisj₀ : Pairwise fun i j ↦ (P₀ i).internalVerts.Disjoint (P₀ j).internalVerts :=
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ by
          change hp0.internalVerts.Disjoint hp1.internalVerts
          rw [Graph.Walk.internalVerts_def, Graph.Walk.internalVerts_def, hs0, hs1]; simp⟩,
       Fin.forall_fin_two.mpr ⟨fun _ ↦ by
          change hp1.internalVerts.Disjoint hp0.internalVerts
          rw [Graph.Walk.internalVerts_def, Graph.Walk.internalVerts_def, hs0, hs1]; simp,
        fun h ↦ absurd rfl h⟩⟩
  have h2_le : 2 ≤ k := hk ▸ G.card_paths_le_card_of_isInternalSetVertexSeparator hX
    (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩)
    (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩) hP₀ hdisj₀ hsep
  exact ⟨k, a, b, P, W, ha, hb, hP, hdisj, hsep, hk, by omega⟩

end Witnesses
