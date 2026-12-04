module

public import PaperLib.Combinatorics.SimpleGraph.Crosscut

/-!
# Crosscut Numbers and Strong Edge-Criticality of Path Graphs

This module computes the vertex cover number, crosscut number, and independent vertex cover number
of finite path graphs `SimpleGraph.pathGraph n`, characterizes their crosscut-critical edges, and
determines which path graphs are strongly edge-critical.

## Main results

* `SimpleGraph.vertexCoverNum_pathGraph`, `SimpleGraph.crosscutNumber_pathGraph`, and
  `SimpleGraph.indepCoveringNumber_pathGraph`: for every `n : ℕ`,
  $\tau(P_n) = \sigma(P_n) = \tau_{\mathrm{ind}}(P_n) = \lfloor n / 2 \rfloor$.
* `SimpleGraph.crosscutNumber_pathGraph_even_verts` and
  `SimpleGraph.indepCoveringNumber_pathGraph_even_verts`: on $2t + 2$ vertices (odd path length
  $2t + 1$), $\sigma = \tau_{\mathrm{ind}} = t + 1$.
* `SimpleGraph.crosscutNumber_pathGraph_odd_verts` and
  `SimpleGraph.indepCoveringNumber_pathGraph_odd_verts`: on $2t + 1$ vertices (even path length
  $2t$), $\sigma = \tau_{\mathrm{ind}} = t$.
* `SimpleGraph.isCrosscutCriticalEdge_pathGraph_even_verts` and
  `SimpleGraph.not_isCrosscutCriticalEdge_pathGraph_even_verts_odd`: in `pathGraph (2 * t + 2)`,
  every edge $s(2i, 2i + 1)$ ($i \le t$) is crosscut-critical, whereas every edge
  $s(2i + 1, 2i + 2)$ ($i < t$) is not crosscut-critical.
* `SimpleGraph.isStronglyEdgeCritical_pathGraph_even_verts`: every path on $2t + 2$ vertices
  (odd length) is strongly edge-critical.
* `SimpleGraph.not_exists_isCrosscutCriticalEdge_pathGraph_odd_verts` and
  `SimpleGraph.not_isStronglyEdgeCritical_pathGraph_odd_verts`: no path on $2t + 1$ vertices
  (even length) has a crosscut-critical edge, so none is strongly edge-critical.
-/

@[expose] public section

namespace SimpleGraph

section Helpers

private lemma le_vertexCoverNum_toNat_of_matching {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (a b : Fin k → V)
    (hadj : ∀ j, G.Adj (a j) (b j))
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ →
      a j₁ ≠ a j₂ ∧ a j₁ ≠ b j₂ ∧ b j₁ ≠ a j₂ ∧ b j₁ ≠ b j₂) :
    k ≤ G.vertexCoverNum.toNat := by
  classical
  rw [← ENat.natCast_le_natCast, ENat.natCast_toNat vertexCoverNum_ne_top_of_finite]
  refine le_iInf₂ fun S hvc ↦ ?_
  let f : Fin k → V := fun j ↦ if a j ∈ S then a j else b j
  have hf_mem : ∀ j, f j ∈ S := fun j ↦ by
    dsimp only [f]
    split_ifs with h
    · exact h
    · exact (hvc (hadj j)).resolve_left h
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_contra hne
    have hd := hdisj j₁ j₂ hne
    dsimp only [f] at heq
    split_ifs at heq
    · exact hd.1 heq
    · exact hd.2.1 heq
    · exact hd.2.2.1 heq
    · exact hd.2.2.2 heq
  let T : Finset V := Finset.univ.image f
  have hT_sub : (T : Set V) ⊆ S := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hf_mem j
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  calc (k : ℕ∞)
    _ = (T : Set V).encard := by rw [Set.encard_coe_eq_coe_finsetCard, hT_card]
    _ ≤ S.encard := Set.encard_le_encard hT_sub

private lemma crosscutNumber_congr_decidable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @crosscutNumber V _ _ G d₁ = @crosscutNumber V _ _ G d₂ := by
  rw [← ENat.natCast_inj, @coe_crosscutNumber V _ _ G d₁, @coe_crosscutNumber V _ _ G d₂]

private lemma isBipartite_pathGraph (n : ℕ) : (pathGraph n).IsBipartite := by
  cases n with
  | zero =>
    rw [Subsingleton.elim (pathGraph 0) ⊥]
    exact IsBipartite.bot _
  | succ m => exact (isTree_pathGraph_add_one m).isBipartite

private def pathGraphOddFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val % 2 = 1

private lemma pathGraphOddFinset_isVertexCover (n : ℕ) :
    (pathGraph n).IsVertexCover (pathGraphOddFinset n : Set (Fin n)) := by
  intro u v hadj
  rw [pathGraph_adj] at hadj
  simp only [pathGraphOddFinset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  omega

private lemma pathGraphOddFinset_isIndepSet (n : ℕ) :
    (pathGraph n).IsIndepSet (pathGraphOddFinset n : Set (Fin n)) := by
  intro u hu v hv _ hadj
  rw [pathGraph_adj] at hadj
  simp only [pathGraphOddFinset, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq] at hu hv
  omega

private lemma card_pathGraphOddFinset (n : ℕ) : (pathGraphOddFinset n).card = n / 2 := by
  rw [← Finset.card_fin (n / 2)]
  refine Finset.card_bij
    (fun i hi ↦ (⟨i.val / 2, by
      have := i.isLt
      simp only [pathGraphOddFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega⟩ : Fin (n / 2)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a ha b hb heq
    simp only [pathGraphOddFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro j _
    have hj := j.isLt
    refine ⟨⟨2 * j.val + 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    simp only [pathGraphOddFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

end Helpers

/-! ### Covering and crosscut numbers of path graphs -/

section Invariants

/-- The vertex cover number of `pathGraph n` equals `n / 2`. -/
theorem vertexCoverNum_pathGraph (n : ℕ) : (pathGraph n).vertexCoverNum.toNat = n / 2 := by
  refine le_antisymm ?_ ?_
  · have hle := (pathGraphOddFinset_isVertexCover n).vertexCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard, card_pathGraphOddFinset] at hle
    exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)).trans (by simp)
  · refine le_vertexCoverNum_toNat_of_matching (G := pathGraph n) (k := n / 2)
      (fun j ↦ ⟨2 * j.val, by have := j.isLt; omega⟩)
      (fun j ↦ ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
      (fun j ↦ pathGraph_adj.mpr (Or.inl rfl))
      (fun j₁ j₂ hne ↦ ?_)
    have hval : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
      dsimp only at hv <;> omega

/-- The independent vertex cover number of `pathGraph n` equals `n / 2`. -/
theorem indepCoveringNumber_pathGraph (n : ℕ) : (pathGraph n).indepCoveringNumber = n / 2 := by
  have hbip := isBipartite_pathGraph n
  have hle : (pathGraph n).indepCoveringNumber ≤ n / 2 := by
    calc (pathGraph n).indepCoveringNumber
      _ ≤ (pathGraphOddFinset n).card :=
        hbip.indepCoveringNumber_le (pathGraphOddFinset_isVertexCover n)
          (pathGraphOddFinset_isIndepSet n)
      _ = n / 2 := card_pathGraphOddFinset n
  have hge : n / 2 ≤ (pathGraph n).indepCoveringNumber := by
    calc n / 2
      _ = (pathGraph n).vertexCoverNum.toNat := (vertexCoverNum_pathGraph n).symm
      _ ≤ (pathGraph n).crosscutNumber := vertexCoverNum_toNat_le_crosscutNumber _
      _ ≤ (pathGraph n).indepCoveringNumber := hbip.crosscutNumber_le_indepCoveringNumber
  omega

/-- The crosscut number of `pathGraph n` equals `n / 2`. -/
theorem crosscutNumber_pathGraph (n : ℕ) : (pathGraph n).crosscutNumber = n / 2 := by
  have h1 := vertexCoverNum_toNat_le_crosscutNumber (pathGraph n)
  have h2 := (isBipartite_pathGraph n).crosscutNumber_le_indepCoveringNumber
  rw [vertexCoverNum_pathGraph] at h1
  rw [indepCoveringNumber_pathGraph] at h2
  omega

/-- The crosscut number of `pathGraph (2 * t + 2)` equals `t + 1`. -/
theorem crosscutNumber_pathGraph_even_verts (t : ℕ) :
    (pathGraph (2 * t + 2)).crosscutNumber = t + 1 := by
  rw [crosscutNumber_pathGraph]; omega

/-- The independent vertex cover number of `pathGraph (2 * t + 2)` equals `t + 1`. -/
theorem indepCoveringNumber_pathGraph_even_verts (t : ℕ) :
    (pathGraph (2 * t + 2)).indepCoveringNumber = t + 1 := by
  rw [indepCoveringNumber_pathGraph]; omega

/-- The crosscut number of `pathGraph (2 * t + 1)` equals `t`. -/
theorem crosscutNumber_pathGraph_odd_verts (t : ℕ) :
    (pathGraph (2 * t + 1)).crosscutNumber = t := by
  rw [crosscutNumber_pathGraph]; omega

/-- The independent vertex cover number of `pathGraph (2 * t + 1)` equals `t`. -/
theorem indepCoveringNumber_pathGraph_odd_verts (t : ℕ) :
    (pathGraph (2 * t + 1)).indepCoveringNumber = t := by
  rw [indepCoveringNumber_pathGraph]; omega

end Invariants

/-! ### Critical edges and strong edge-criticality -/

section Criticality

/-- In `pathGraph (2 * t + 2)`, every edge `s(2 * i, 2 * i + 1)` (`i ≤ t`) is
crosscut-critical. -/
theorem isCrosscutCriticalEdge_pathGraph_even_verts (t i : ℕ) (hi : i ≤ t) :
    (pathGraph (2 * t + 2)).IsCrosscutCriticalEdge
      s(⟨2 * i, by omega⟩, ⟨2 * i + 1, by omega⟩) := by
  classical
  let e : Sym2 (Fin (2 * t + 2)) := s(⟨2 * i, by omega⟩, ⟨2 * i + 1, by omega⟩)
  refine ⟨mem_edgeFinset.mpr (pathGraph_adj.mpr (Or.inl rfl)), ?_⟩
  let G' : SimpleGraph (Fin (2 * t + 2)) := (pathGraph (2 * t + 2)).deleteEdges {e}
  let I' : Finset (Fin (2 * t + 2)) := Finset.univ.filter fun x ↦
    (x.val < 2 * i ∧ x.val % 2 = 1) ∨ (2 * i + 2 ≤ x.val ∧ x.val % 2 = 0)
  have hI'_ind : G'.IsIndepSet (I' : Set (Fin (2 * t + 2))) := by
    intro x hx y hy _ hadj
    have hadj' : (pathGraph (2 * t + 2)).Adj x y := hadj.1
    rw [pathGraph_adj] at hadj'
    simp only [I', Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    omega
  have hI'_card : I'.card = t := by
    suffices h : I'.card = (Finset.univ : Finset (Fin t)).card by simpa using h
    refine Finset.card_bij
      (fun x hx ↦ (⟨if x.val < 2 * i then x.val / 2 else x.val / 2 - 1, by
        have := x.isLt
        simp only [I', Finset.mem_filter, Finset.mem_univ, true_and] at hx
        split_ifs <;> omega⟩ : Fin t))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro a ha b hb heq
      simp only [I', Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hval := congrArg Fin.val heq
      dsimp only at hval
      split_ifs at hval <;> exact Fin.ext (by omega)
    · intro j _
      have hj := j.isLt
      by_cases hj_lt : j.val < i
      · refine ⟨⟨2 * j.val + 1, by omega⟩, ?_, ?_⟩
        · simp only [I', Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl ⟨by omega, by omega⟩
        · apply Fin.ext
          dsimp only
          split_ifs <;> omega
      · refine ⟨⟨2 * j.val + 2, by omega⟩, ?_, ?_⟩
        · simp only [I', Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨by omega, by omega⟩
        · apply Fin.ext
          dsimp only
          split_ifs <;> omega
  have hR'_empty : ∀ (inst : DecidablePred fun f : Sym2 (Fin (2 * t + 2)) ↦ ∀ w ∈ f, w ∉ I'),
      @Finset.filter _ _ inst G'.edgeFinset = ∅ := by
    intro inst
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rw [Finset.mem_filter, mem_edgeFinset] at hf
    induction f using Sym2.ind with
    | _ u v =>
      have hadj : G'.Adj u v := by simpa using hf.1
      have hpadj : (pathGraph (2 * t + 2)).Adj u v := hadj.1
      have hne_e : s(u, v) ≠ e := fun h ↦ by
        have hnot := hadj.2
        rw [fromEdgeSet_adj] at hnot
        exact hnot ⟨Set.mem_singleton_of_eq h, hpadj.ne⟩
      have huI : u ∉ I' := hf.2 u (Sym2.mem_mk_left u v)
      have hvI : v ∉ I' := hf.2 v (Sym2.mem_mk_right u v)
      simp only [I', Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at huI hvI
      rw [pathGraph_adj] at hpadj
      have huv_eq : ¬ (u.val = 2 * i ∧ v.val = 2 * i + 1) ∧
          ¬ (u.val = 2 * i + 1 ∧ v.val = 2 * i) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> apply hne_e <;>
          simp only [e, Sym2.eq_iff, Fin.ext_iff]
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      omega
  have hle : G'.crosscutNumber ≤ t := by
    have h0 := crosscutNumber_le (G := G') hI'_ind
    rw [hR'_empty _, Finset.card_empty, add_zero, hI'_card] at h0
    exact h0
  rw [crosscutNumber_pathGraph_even_verts,
    crosscutNumber_congr_decidable G' (Classical.decRel _) inferInstance]
  exact hle.trans (by omega)

/-- In `pathGraph (2 * t + 2)`, no edge `s(2 * i + 1, 2 * i + 2)` (`i < t`) is
crosscut-critical. -/
theorem not_isCrosscutCriticalEdge_pathGraph_even_verts_odd (t i : ℕ) (hi : i < t) :
    ¬ (pathGraph (2 * t + 2)).IsCrosscutCriticalEdge
        s(⟨2 * i + 1, by omega⟩, ⟨2 * i + 2, by omega⟩) := by
  classical
  rintro ⟨_, hcrit⟩
  let e : Sym2 (Fin (2 * t + 2)) := s(⟨2 * i + 1, by omega⟩, ⟨2 * i + 2, by omega⟩)
  let G' : SimpleGraph (Fin (2 * t + 2)) := (pathGraph (2 * t + 2)).deleteEdges {e}
  have hm : t + 1 ≤ G'.vertexCoverNum.toNat := by
    refine le_vertexCoverNum_toNat_of_matching (G := G') (k := t + 1)
      (fun j ↦ ⟨2 * j.val, by have := j.isLt; omega⟩)
      (fun j ↦ ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
      (fun j ↦ ?_) (fun j₁ j₂ hne ↦ ?_)
    · refine ⟨pathGraph_adj.mpr (Or.inl rfl), fun hadj_s ↦ ?_⟩
      rw [fromEdgeSet_adj] at hadj_s
      have heq := Set.mem_singleton_iff.mp hadj_s.1
      simp only [e, Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · have hval : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
        dsimp only at hv <;> omega
  have hle := hm.trans (vertexCoverNum_toNat_le_crosscutNumber G')
  rw [crosscutNumber_pathGraph_even_verts,
    crosscutNumber_congr_decidable G' (Classical.decRel _) inferInstance] at hcrit
  change G'.crosscutNumber ≤ t + 1 - 1 at hcrit
  omega

/-- Every path graph on `2 * t + 2` vertices is strongly edge-critical. -/
theorem isStronglyEdgeCritical_pathGraph_even_verts (t : ℕ) :
    (pathGraph (2 * t + 2)).IsStronglyEdgeCritical := by
  have hvc : (pathGraph (2 * t + 2)).vertexCoverNum.toNat = t + 1 := by
    rw [vertexCoverNum_pathGraph]; omega
  exact ⟨isTree_pathGraph_add_one (2 * t + 1),
    hvc.trans (crosscutNumber_pathGraph_even_verts t).symm,
    (crosscutNumber_pathGraph_even_verts t).trans (indepCoveringNumber_pathGraph_even_verts t).symm,
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
      isCrosscutCriticalEdge_pathGraph_even_verts t 0 (Nat.zero_le t)⟩⟩

/-- No path graph on `2 * t + 1` vertices has a crosscut-critical edge. -/
theorem not_exists_isCrosscutCriticalEdge_pathGraph_odd_verts (t : ℕ) :
    ¬ ∃ e, (pathGraph (2 * t + 1)).IsCrosscutCriticalEdge e := by
  classical
  rintro ⟨e, heE, hcrit⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (pathGraph (2 * t + 1)).Adj u v := mem_edgeFinset.mp heE
    have hpadj := pathGraph_adj.mp hadj
    have hu_lt := u.isLt
    have hv_lt := v.isLt
    let q : ℕ := max u.val v.val / 2
    have hq_ge1 : 1 ≤ t := by omega
    have hq_le : q ≤ t := by omega
    have hq_mem : 2 * q = u.val ∨ 2 * q = v.val := by omega
    let G' : SimpleGraph (Fin (2 * t + 1)) := (pathGraph (2 * t + 1)).deleteEdges {s(u, v)}
    let a : Fin t → Fin (2 * t + 1) := fun j ↦
      ⟨if j.val < q then 2 * j.val else 2 * j.val + 1,
        by have := j.isLt; split_ifs <;> omega⟩
    let b : Fin t → Fin (2 * t + 1) := fun j ↦
      ⟨if j.val < q then 2 * j.val + 1 else 2 * j.val + 2,
        by have := j.isLt; split_ifs <;> omega⟩
    have hm : t ≤ G'.vertexCoverNum.toNat := by
      refine le_vertexCoverNum_toNat_of_matching (G := G') a b (fun j ↦ ?_) (fun j₁ j₂ hne ↦ ?_)
      · refine ⟨?_, fun hadj_s ↦ ?_⟩
        · exact pathGraph_adj.mpr (Or.inl (by dsimp only [a, b]; split_ifs <;> omega))
        · rw [fromEdgeSet_adj] at hadj_s
          have heq := Set.mem_singleton_iff.mp hadj_s.1
          rw [Sym2.eq_iff] at heq
          rcases hq_mem with hq_eq | hq_eq
          · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · have hv1 := congrArg Fin.val h1; dsimp only [a] at hv1; split_ifs at hv1 <;> omega
            · have hv2 := congrArg Fin.val h2; dsimp only [b] at hv2; split_ifs at hv2 <;> omega
          · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · have hv2 := congrArg Fin.val h2; dsimp only [b] at hv2; split_ifs at hv2 <;> omega
            · have hv1 := congrArg Fin.val h1; dsimp only [a] at hv1; split_ifs at hv1 <;> omega
      · have hval : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
          dsimp only [a, b] at hv <;> split_ifs at hv <;> omega
    have hle := hm.trans (vertexCoverNum_toNat_le_crosscutNumber G')
    rw [crosscutNumber_pathGraph_odd_verts,
      crosscutNumber_congr_decidable G' (Classical.decRel _) inferInstance] at hcrit
    change G'.crosscutNumber ≤ t - 1 at hcrit
    omega

/-- No path graph on `2 * t + 1` vertices is strongly edge-critical. -/
theorem not_isStronglyEdgeCritical_pathGraph_odd_verts (t : ℕ) :
    ¬ (pathGraph (2 * t + 1)).IsStronglyEdgeCritical :=
  fun h ↦ not_exists_isCrosscutCriticalEdge_pathGraph_odd_verts t h.2.2.2

end Criticality

/-! ### Concrete witnesses -/

section Witnesses

theorem crosscutNumber_pathGraph_six : (pathGraph 6).crosscutNumber = 3 :=
  crosscutNumber_pathGraph_even_verts 2

theorem indepCoveringNumber_pathGraph_six : (pathGraph 6).indepCoveringNumber = 3 :=
  indepCoveringNumber_pathGraph_even_verts 2

theorem isStronglyEdgeCritical_pathGraph_two : (pathGraph 2).IsStronglyEdgeCritical :=
  isStronglyEdgeCritical_pathGraph_even_verts 0

theorem isStronglyEdgeCritical_pathGraph_six : (pathGraph 6).IsStronglyEdgeCritical :=
  isStronglyEdgeCritical_pathGraph_even_verts 2

theorem isCrosscutCriticalEdge_pathGraph_six_mid :
    (pathGraph 6).IsCrosscutCriticalEdge s(2, 3) :=
  isCrosscutCriticalEdge_pathGraph_even_verts 2 1 (by omega)

theorem not_isCrosscutCriticalEdge_pathGraph_four_mid :
    ¬ (pathGraph 4).IsCrosscutCriticalEdge s(1, 2) :=
  not_isCrosscutCriticalEdge_pathGraph_even_verts_odd 1 0 (by omega)

theorem not_isStronglyEdgeCritical_pathGraph_three : ¬ (pathGraph 3).IsStronglyEdgeCritical :=
  not_isStronglyEdgeCritical_pathGraph_odd_verts 1

theorem not_isStronglyEdgeCritical_pathGraph_five : ¬ (pathGraph 5).IsStronglyEdgeCritical :=
  not_isStronglyEdgeCritical_pathGraph_odd_verts 2

end Witnesses

end SimpleGraph
