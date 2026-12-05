module

public import PaperLib.Combinatorics.TreeSet.GraphCuts

/-!
# Thin Cuts, Tight Cuts, Thomassen–Woess Finiteness, and Sharpness

This module develops the theory of thin and tight cuts on multigraphs `Y : Graph α β` over the
cut algebra and end space from `PaperLib.Combinatorics.TreeSet.GraphCuts`:

1. **Thin and tight cuts**: `TreeSet.IsThinFor`, `TreeSet.IsThinCut`, `TreeSet.IsTightCut`, bond
   characterization (`TreeSet.Connected.isTightCut_iff_isBond`), and Dunwoody's theorem that every
   thin cut in a connected multigraph is tight (`TreeSet.IsThinCut.isTightCut`).
2. **Thomassen–Woess / Dunwoody bounded-capacity finiteness**: finiteness of tight cuts of capacity
   `≤ k` separating two reachable vertices (`TreeSet.finite_tightCuts_separating_vertices_le`),
   cutting a fixed edge (`TreeSet.finite_tightCuts_cutting_edge_le`), or crossing a finite-capacity
   cut (`TreeSet.finite_tightCuts_crossing_le`), together with the crossing number
   `TreeSet.crossingCount`, its opposite-corner drop (`TreeSet.crossingCount_opposite_corners_lt`),
   and its finiteness guard (`TreeSet.finite_crosses_of_subset_tightCuts_le`).
3. **Isomorphism transport**: `@[simp]` equivariance of `TreeSet.IsThinFor`, `TreeSet.IsThinCut`,
   `TreeSet.IsTightCut`, and `TreeSet.crossingCount` along `φ : Graph.Iso Y Y'`.
4. **Unbounded-capacity sharpness on the locally finite ladder**: the connected degree-`3` ladder
   multigraph `TreeSet.ladderGraph` on `ℤ × Bool`, its family `TreeSet.ladderSegmentCut` of tight
   cuts, and proofs that infinitely many tight cuts cut a single fixed edge
   (`TreeSet.infinite_tightCuts_cutting_edge_ladderGraph`) and cross the finite-capacity cut
   `TreeSet.ladderHalfCut` (`TreeSet.infinite_tightCuts_crossing_ladderHalfCut`).

## Main declarations

- **Thin and tight cuts**: `TreeSet.IsThinFor`, `TreeSet.IsThinCut`, `TreeSet.IsTightCut`,
  `TreeSet.Connected.isTightCut_iff_isBond`, `TreeSet.IsThinCut.isTightCut`.
- **Bounded-capacity finiteness and crossing counts**:
  `TreeSet.finite_tightCuts_separating_vertices_le`, `TreeSet.finite_tightCuts_cutting_edge_le`,
  `TreeSet.finite_tightCuts_crossing_le`, `TreeSet.crossingCount`,
  `TreeSet.crossingCount_opposite_corners_lt`, `TreeSet.finite_crosses_of_subset_tightCuts_le`.
- **Isomorphism transport**: `TreeSet.crossingCount_mapCut`, `TreeSet.isThinFor_mapCut_iff`,
  `TreeSet.isThinCut_mapCut_iff`, `TreeSet.isTightCut_mapCut_iff`.
- **Ladder counterexample**: `TreeSet.ladderSimpleGraph`, `TreeSet.ladderGraph`,
  `TreeSet.connected_ladderGraph`, `TreeSet.finite_inc_ladderGraph`, `TreeSet.ladderSegmentCut`,
  `TreeSet.isTightCut_ladderSegmentCut`, `TreeSet.ladderHalfCut`,
  `TreeSet.ladderHalfCut_mem_booleanRing`, `TreeSet.infinite_tightCuts_cutting_edge_ladderGraph`,
  `TreeSet.infinite_tightCuts_crossing_ladderHalfCut`.
-/

@[expose] public section

open scoped Graph symmDiff

namespace TreeSet

/-! ### 1. Thin Cuts, Tight Cuts, and Dunwoody's Thin-Implies-Tight Theorem -/

section ThinAndTightCuts
variable {α β : Type*}

/-- A cut `s` is thin with respect to `u, v ∈ V(Y) ⊕ Omega Y` when `s` separates `u` and `v` with
minimum capacity among all cuts separating `u` and `v`. -/
def IsThinFor (Y : Graph α β) (s : V(Y) → ZMod 2) (u v : V(Y) ⊕ Omega Y) : Prop :=
  Separates Y s u v ∧ ∀ t, Separates Y t u v → cutCapacity Y s ≤ cutCapacity Y t

/-- Definitional unfolding of `TreeSet.IsThinFor`. -/
lemma isThinFor_def (Y : Graph α β) (s : V(Y) → ZMod 2) (u v : V(Y) ⊕ Omega Y) :
    IsThinFor Y s u v =
      (Separates Y s u v ∧ ∀ t, Separates Y t u v → cutCapacity Y s ≤ cutCapacity Y t) := rfl

lemma isThinFor_iff {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y} :
    IsThinFor Y s u v ↔
      Separates Y s u v ∧ ∀ t, Separates Y t u v → cutCapacity Y s ≤ cutCapacity Y t := Iff.rfl

lemma IsThinFor.separates {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y}
    (h : IsThinFor Y s u v) : Separates Y s u v := h.1

lemma IsThinFor.isGraphCut {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y}
    (h : IsThinFor Y s u v) : IsGraphCut Y s := h.1.isGraphCut

@[symm] lemma IsThinFor.symm {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y}
    (h : IsThinFor Y s u v) : IsThinFor Y s v u := ⟨h.1.symm, fun t ht ↦ h.2 t ht.symm⟩

@[simp, grind =] lemma isThinFor_cutCompl_iff {Y : Graph α β} {s : V(Y) → ZMod 2}
    {u v : V(Y) ⊕ Omega Y} : IsThinFor Y (cutCompl s) u v ↔ IsThinFor Y s u v := by
  simp [isThinFor_iff]

/-- A cut `s` is thin in `Y` when it is thin with respect to some pair in `V(Y) ⊕ Omega Y`. -/
def IsThinCut (Y : Graph α β) (s : V(Y) → ZMod 2) : Prop :=
  ∃ u v : V(Y) ⊕ Omega Y, IsThinFor Y s u v

/-- Definitional unfolding of `TreeSet.IsThinCut`. -/
lemma isThinCut_def (Y : Graph α β) (s : V(Y) → ZMod 2) :
    IsThinCut Y s = (∃ u v : V(Y) ⊕ Omega Y, IsThinFor Y s u v) := rfl

lemma isThinCut_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    IsThinCut Y s ↔ ∃ u v : V(Y) ⊕ Omega Y, IsThinFor Y s u v := Iff.rfl

lemma IsThinCut.isGraphCut {Y : Graph α β} {s : V(Y) → ZMod 2} (h : IsThinCut Y s) :
    IsGraphCut Y s := let ⟨_, _, huv⟩ := h; huv.isGraphCut

@[simp, grind =] lemma isThinCut_cutCompl_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    IsThinCut Y (cutCompl s) ↔ IsThinCut Y s := by simp [isThinCut_iff]

/-- A cut `s` is tight in `Y` when `IsGraphCut Y s` holds and both sides `vertexSupport Y s` and
`vertexSupport Y (cutCompl s)` induce connected subgraphs of `Y`. -/
def IsTightCut (Y : Graph α β) (s : V(Y) → ZMod 2) : Prop :=
  IsGraphCut Y s ∧
    (Y.induce (vertexSupport Y s)).Connected ∧
    (Y.induce (vertexSupport Y (cutCompl s))).Connected

/-- Definitional unfolding of `TreeSet.IsTightCut`. -/
lemma isTightCut_def (Y : Graph α β) (s : V(Y) → ZMod 2) :
    IsTightCut Y s =
      (IsGraphCut Y s ∧
        (Y.induce (vertexSupport Y s)).Connected ∧
        (Y.induce (vertexSupport Y (cutCompl s))).Connected) := rfl

lemma isTightCut_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    IsTightCut Y s ↔
      IsGraphCut Y s ∧
        (Y.induce (vertexSupport Y s)).Connected ∧
        (Y.induce (vertexSupport Y (cutCompl s))).Connected := Iff.rfl

lemma IsTightCut.isGraphCut {Y : Graph α β} {s : V(Y) → ZMod 2} (h : IsTightCut Y s) :
    IsGraphCut Y s := h.1

lemma IsTightCut.mem_booleanRing {Y : Graph α β} {s : V(Y) → ZMod 2} (h : IsTightCut Y s) :
    s ∈ booleanRing Y := h.1.1

lemma IsTightCut.not_isConstantCut {Y : Graph α β} {s : V(Y) → ZMod 2} (h : IsTightCut Y s) :
    ¬ IsConstantCut s := h.1.2

lemma IsTightCut.connected_support {Y : Graph α β} {s : V(Y) → ZMod 2} (h : IsTightCut Y s) :
    (Y.induce (vertexSupport Y s)).Connected := h.2.1

lemma IsTightCut.connected_cutCompl {Y : Graph α β} {s : V(Y) → ZMod 2} (h : IsTightCut Y s) :
    (Y.induce (vertexSupport Y (cutCompl s))).Connected := h.2.2

lemma IsTightCut.cutCompl {Y : Graph α β} {s : V(Y) → ZMod 2} (h : IsTightCut Y s) :
    IsTightCut Y (cutCompl s) :=
  ⟨h.1.cutCompl, h.2.2, by simpa only [cutCompl_cutCompl] using h.2.1⟩

@[simp, grind =] lemma isTightCut_cutCompl_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    IsTightCut Y (cutCompl s) ↔ IsTightCut Y s :=
  ⟨fun h ↦ by simpa only [cutCompl_cutCompl] using h.cutCompl, IsTightCut.cutCompl⟩

/-- **Tight cuts as finite-capacity bonds**: in a connected multigraph `Y`, a cut `s` is tight if
and only if `s ∈ booleanRing Y` and `cutCoboundary Y s` is a bond of `Y`. -/
theorem Connected.isTightCut_iff_isBond {Y : Graph α β} (hY : Y.Connected)
    {s : V(Y) → ZMod 2} :
    IsTightCut Y s ↔ s ∈ booleanRing Y ∧ Y.IsBond (cutCoboundary Y s) := by
  rw [isTightCut_iff, isGraphCut_iff, cutCoboundary_def,
    hY.isBond_edgeCut_iff (vertexSupport_subset_vertexSet Y s), vertexSet_diff_vertexSupport]
  refine ⟨fun ⟨⟨hs, _⟩, h1, h2⟩ ↦ ⟨hs, h1, h2⟩, fun ⟨hs, h1, h2⟩ ↦ ⟨⟨hs, ?_⟩, h1, h2⟩⟩
  have hB : Y.IsBond (Y.edgeCut (vertexSupport Y s)) :=
    (hY.isBond_edgeCut_iff (vertexSupport_subset_vertexSet Y s)).mpr
      ⟨h1, by rwa [vertexSet_diff_vertexSupport]⟩
  rintro (rfl | rfl)
  · exact hB.nonempty.ne_empty (cutCoboundary_def Y 0 ▸ cutCoboundary_zero Y)
  · exact hB.nonempty.ne_empty (cutCoboundary_def Y 1 ▸ cutCoboundary_one Y)

private lemma connected_induce_vertexSupport_of_isThinFor {Y : Graph α β} (hY : Y.Connected)
    {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y} (hs_thin : IsThinFor Y s u v) :
    (Y.induce (vertexSupport Y s)).Connected := by
  obtain ⟨hs, hnc⟩ := isGraphCut_iff.mp hs_thin.isGraphCut
  obtain ⟨hs0, hs1⟩ := not_isConstantCut_iff.mp hnc
  set S := vertexSupport Y s
  have hSV : S ⊆ V(Y) := vertexSupport_subset_vertexSet Y s
  have hSne : S.Nonempty := vertexSupport_nonempty_iff.mpr hs0
  have hScne : (V(Y) \ S).Nonempty := by
    rw [vertexSet_diff_vertexSupport]
    exact vertexSupport_nonempty_iff.mpr (cutCompl_eq_zero_iff.not.mpr hs1)
  obtain ⟨w₀, hw₀V, hw₀S⟩ := hScne
  refine Graph.connected_iff_forall_reachable.mpr ⟨hSne, fun x y hx hy ↦ ?_⟩
  by_contra hxy
  set T : Set α := {z | (Y.induce S).Reachable x z}
  set T' : Set α := S \ T
  have hTS : T ⊆ S := fun _ hz ↦ hz.right_mem
  have hT_emp : (Y.induce S).edgeCut T = ∅ := Graph.edgeCut_setOf_reachable (Y.induce S) x
  have hT'_emp : (Y.induce S).edgeCut T' = ∅ := by
    have h := Graph.edgeCut_vertexSet_diff (G := Y.induce S) (S := T)
    rwa [Graph.vertexSet_induce, hT_emp] at h
  let t₁ : V(Y) → ZMod 2 := cutOfSet {z : V(Y) | z.1 ∈ T}
  let t₂ : V(Y) → ZMod 2 := cutOfSet {z : V(Y) | z.1 ∈ T'}
  have hsupp₁ : vertexSupport Y t₁ = T := by
    ext z; rw [mem_vertexSupport_iff]
    exact ⟨fun ⟨_, hz⟩ ↦ cutOfSet_apply_eq_one_iff.mp hz,
      fun hz ↦ ⟨hSV (hTS hz), cutOfSet_apply_of_mem hz⟩⟩
  have hsupp₂ : vertexSupport Y t₂ = T' := by
    ext z; rw [mem_vertexSupport_iff]
    exact ⟨fun ⟨_, hz⟩ ↦ cutOfSet_apply_eq_one_iff.mp hz,
      fun hz ↦ ⟨hSV hz.1, cutOfSet_apply_of_mem hz⟩⟩
  have hsum : t₁ + t₂ = s := by
    ext z
    by_cases hzS : z.1 ∈ S
    · have hsz : s z = 1 := (coe_mem_vertexSupport_iff z).mp hzS
      by_cases hzT : z.1 ∈ T
      · have hzT' : z.1 ∉ T' := fun h ↦ h.2 hzT
        simp [t₁, t₂, hzT, hzT', hsz]
      · have hzT' : z.1 ∈ T' := ⟨hzS, hzT⟩
        simp [t₁, t₂, hzT, hzT', hsz]
    · have hsz : s z = 0 := (coe_notMem_vertexSupport_iff z).mp hzS
      have hzT : z.1 ∉ T := fun h ↦ hzS (hTS h)
      have hzT' : z.1 ∉ T' := fun h ↦ hzS h.1
      simp [t₁, t₂, hzT, hzT', hsz]
  have hsub₁ : cutCoboundary Y t₁ ⊆ cutCoboundary Y s := by
    rw [cutCoboundary_def, cutCoboundary_def, hsupp₁]
    exact Graph.edgeCut_subset_edgeCut_of_edgeCut_induce_eq_empty hTS hT_emp
  have hsub₂ : cutCoboundary Y t₂ ⊆ cutCoboundary Y s := by
    rw [cutCoboundary_def, cutCoboundary_def, hsupp₂]
    exact Graph.edgeCut_subset_edgeCut_of_edgeCut_induce_eq_empty Set.sdiff_subset hT'_emp
  have hs_fin : (cutCoboundary Y s).Finite := mem_booleanRing_iff.mp hs
  have ht₁_fin : (cutCoboundary Y t₁).Finite := hs_fin.subset hsub₁
  have ht₂_fin : (cutCoboundary Y t₂).Finite := hs_fin.subset hsub₂
  have ht₁ : t₁ ∈ booleanRing Y := mem_booleanRing_iff.mpr ht₁_fin
  have ht₂ : t₂ ∈ booleanRing Y := mem_booleanRing_iff.mpr ht₂_fin
  have hsymm : cutCoboundary Y t₁ ∆ cutCoboundary Y t₂ = cutCoboundary Y s := by
    rw [← cutCoboundary_add, hsum]
  have hdisj : Disjoint (cutCoboundary Y t₁) (cutCoboundary Y t₂) := by
    rw [Set.disjoint_left]
    intro e he₁ he₂
    have he_s : e ∈ cutCoboundary Y s := hsub₁ he₁
    rw [← hsymm, Set.mem_symmDiff] at he_s
    exact he_s.elim (fun h ↦ h.2 he₂) (fun h ↦ h.2 he₁)
  have hunion : cutCoboundary Y t₁ ∪ cutCoboundary Y t₂ = cutCoboundary Y s :=
    Set.Subset.antisymm (Set.union_subset hsub₁ hsub₂) fun e he ↦ by
      rw [← hsymm, Set.mem_symmDiff] at he
      exact he.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hcap_sum : cutCapacity Y t₁ + cutCapacity Y t₂ = cutCapacity Y s := by
    rw [cutCapacity_def, cutCapacity_def, cutCapacity_def, ← hunion,
      Set.ncard_union_eq hdisj ht₁_fin ht₂_fin]
  have hpos₁ : 0 < cutCapacity Y t₁ := by
    rw [cutCapacity_def, Set.ncard_pos ht₁_fin, cutCoboundary_def, hsupp₁]
    exact (hY.reachable (hSV hx) hw₀V).edgeCut_nonempty (Graph.Reachable.refl hx)
      fun hwT ↦ hw₀S (hTS hwT)
  have hpos₂ : 0 < cutCapacity Y t₂ := by
    rw [cutCapacity_def, Set.ncard_pos ht₂_fin, cutCoboundary_def, hsupp₂]
    exact (hY.reachable (hSV hy) hw₀V).edgeCut_nonempty ⟨hy, hxy⟩ fun hwT' ↦ hw₀S hwT'.1
  have heval_sum : extendedEval Y s hs = extendedEval Y t₁ ht₁ + extendedEval Y t₂ ht₂ := by
    have hs_eq : extendedEval Y (t₁ + t₂) (hsum.symm ▸ hs) = extendedEval Y s hs := by congr 1
    exact hs_eq.symm.trans (extendedEval_add ht₁ ht₂ (hsum.symm ▸ hs))
  have hsep_ne : extendedEval Y s hs u ≠ extendedEval Y s hs v :=
    (separates_iff_of_mem_booleanRing hs).mp hs_thin.separates
  rw [heval_sum, Pi.add_apply, Pi.add_apply] at hsep_ne
  by_cases h1 : extendedEval Y t₁ ht₁ u = extendedEval Y t₁ ht₁ v
  · have h2 : extendedEval Y t₂ ht₂ u ≠ extendedEval Y t₂ ht₂ v :=
      fun h2 ↦ hsep_ne (by rw [h1, h2])
    have hle₂ := hs_thin.2 t₂ (separates_iff.mpr ⟨ht₂, h2⟩); omega
  · have hle₁ := hs_thin.2 t₁ (separates_iff.mpr ⟨ht₁, h1⟩); omega

/-- **Dunwoody's thin-implies-tight theorem**: in a connected multigraph `Y`, every thin cut is
tight. -/
theorem IsThinCut.isTightCut {Y : Graph α β} (hY : Y.Connected) {s : V(Y) → ZMod 2}
    (hs : IsThinCut Y s) : IsTightCut Y s := by
  obtain ⟨u, v, huv⟩ := hs
  exact ⟨huv.isGraphCut, connected_induce_vertexSupport_of_isThinFor hY huv,
    connected_induce_vertexSupport_of_isThinFor hY (isThinFor_cutCompl_iff.mpr huv)⟩

/-! ### 2. Thomassen–Woess / Dunwoody Bounded-Capacity Tight-Cut Finiteness -/

private lemma induce_deleteEdges_eq_of_mem_edgeCut {Y : Graph α β} {S : Set α} {e : β}
    (he : e ∈ Y.edgeCut S) : (Y.deleteEdges {e}).induce S = Y.induce S := by
  ext f x y
  · rfl
  · simp only [Graph.induce_isLink, Graph.deleteEdges_isLink, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hf, _⟩, hx, hy⟩ ↦ ⟨hf, hx, hy⟩, fun ⟨hf, hx, hy⟩ ↦ ⟨⟨hf, ?_⟩, hx, hy⟩⟩
    rintro rfl
    rcases hf.mem_edgeCut_iff.mp he with ⟨-, hy'⟩ | ⟨-, hx'⟩
    · exact hy' hy
    · exact hx' hx

private lemma finite_tightCuts_separating_aux :
    ∀ (k : ℕ) (Y : Graph α β) (u v : V(Y)), Y.Reachable u.1 v.1 →
      {s : V(Y) → ZMod 2 | IsTightCut Y s ∧ cutCapacity Y s ≤ k ∧ s u = 1 ∧ s v = 0}.Finite
  | 0, Y, u, v, huv => by
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp huv
    suffices h :
        {s : V(Y) → ZMod 2 | IsTightCut Y s ∧ cutCapacity Y s ≤ 0 ∧ s u = 1 ∧ s v = 0} = ∅ by
      rw [h]; exact Set.finite_empty
    ext s; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨ht, hle, hu, hv⟩
    obtain ⟨e, -, hec⟩ := exists_mem_edges_mem_cutCoboundary s p (by rw [hu, hv]; decide)
    have hpos : 0 < cutCapacity Y s := by
      rw [cutCapacity_def]
      exact (Set.ncard_pos (mem_booleanRing_iff.mp ht.mem_booleanRing)).mpr ⟨e, hec⟩
    omega
  | k + 1, Y, u, v, huv => by
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp huv
    have hsub :
        {s : V(Y) → ZMod 2 | IsTightCut Y s ∧ cutCapacity Y s ≤ k + 1 ∧ s u = 1 ∧ s v = 0} ⊆
          ⋃ e ∈ {e : β | e ∈ p.edges},
            {s : V(Y) → ZMod 2 | IsTightCut Y s ∧ cutCapacity Y s ≤ k + 1 ∧
              s u = 1 ∧ s v = 0 ∧ e ∈ cutCoboundary Y s} := by
      intro s ⟨ht, hle, hu, hv⟩
      obtain ⟨e, hep, hec⟩ := exists_mem_edges_mem_cutCoboundary s p (by rw [hu, hv]; decide)
      exact Set.mem_biUnion hep ⟨ht, hle, hu, hv, hec⟩
    refine ((List.finite_toSet p.edges).biUnion fun e _ ↦ ?_).subset hsub
    let Y' : Graph α β := Y.deleteEdges {e}
    by_cases hreach' : Y'.Reachable u.1 v.1
    · refine (finite_tightCuts_separating_aux k Y' u v hreach').subset ?_
      intro (s : V(Y) → ZMod 2) ⟨ht, hle, hu, hv, hec⟩
      let S : Set α := vertexSupport Y s
      let Sc : Set α := vertexSupport Y (cutCompl s)
      have heS : e ∈ Y.edgeCut S := cutCoboundary_def Y s ▸ hec
      have heSc : e ∈ Y.edgeCut Sc := by
        have hc : e ∈ cutCoboundary Y (cutCompl s) := by rwa [cutCoboundary_cutCompl]
        exact cutCoboundary_def Y (cutCompl s) ▸ hc
      have hind₁ : Y'.induce S = Y.induce S := induce_deleteEdges_eq_of_mem_edgeCut heS
      have hind₂ : Y'.induce Sc = Y.induce Sc := induce_deleteEdges_eq_of_mem_edgeCut heSc
      have hcob : Y'.edgeCut S = Y.edgeCut S \ {e} := Y.edgeCut_deleteEdges {e} S
      have hfinY : (Y.edgeCut S).Finite :=
        cutCoboundary_def Y s ▸ mem_booleanRing_iff.mp ht.mem_booleanRing
      have hfinY' : (Y'.edgeCut S).Finite := hcob ▸ hfinY.subset Set.sdiff_subset
      let s' : V(Y') → ZMod 2 := s
      have hs' : s' ∈ booleanRing Y' :=
        (mem_booleanRing_iff (Y := Y') (s := s')).mpr (cutCoboundary_def Y' s' ▸ hfinY')
      have hcap' : cutCapacity Y' s ≤ k := by
        have hins : insert e (Y'.edgeCut S) = Y.edgeCut S := by
          rw [hcob, Set.insert_sdiff_singleton, Set.insert_eq_of_mem heS]
        have hnot : e ∉ Y'.edgeCut S := by rw [hcob]; exact fun h ↦ h.2 rfl
        have hnc := Set.ncard_insert_of_notMem hnot hfinY'
        rw [hins] at hnc
        have hle' : (Y.edgeCut S).ncard ≤ k + 1 := cutCapacity_def Y s ▸ hle
        have hcap_eq : cutCapacity Y' s = (Y'.edgeCut S).ncard := cutCapacity_def Y' s
        omega
      have hc₁ : (Y'.induce (vertexSupport Y' s)).Connected := hind₁ ▸ ht.connected_support
      have hc₂ : (Y'.induce (vertexSupport Y' (cutCompl s))).Connected :=
        hind₂ ▸ ht.connected_cutCompl
      exact ⟨⟨isGraphCut_iff.mpr ⟨hs', ht.not_isConstantCut⟩, hc₁, hc₂⟩, hcap', hu, hv⟩
    · let s₀ : V(Y) → ZMod 2 := cutOfSet {z : V(Y) | Y'.Reachable u.1 z.1}
      refine (Set.finite_singleton s₀).subset ?_
      rintro s ⟨ht, -, hu, hv, hec⟩
      rw [Set.mem_singleton_iff]
      let S : Set α := vertexSupport Y s
      let Sc : Set α := vertexSupport Y (cutCompl s)
      have heS : e ∈ Y.edgeCut S := cutCoboundary_def Y s ▸ hec
      have heSc : e ∈ Y.edgeCut Sc := by
        have hc : e ∈ cutCoboundary Y (cutCompl s) := by rwa [cutCoboundary_cutCompl]
        exact cutCoboundary_def Y (cutCompl s) ▸ hc
      have hc₁ : (Y'.induce S).Connected :=
        (induce_deleteEdges_eq_of_mem_edgeCut heS) ▸ ht.connected_support
      have hc₂ : (Y'.induce Sc).Connected :=
        (induce_deleteEdges_eq_of_mem_edgeCut heSc) ▸ ht.connected_cutCompl
      have hSV' : S ⊆ V(Y') := vertexSupport_subset_vertexSet Y s
      have hScV' : Sc ⊆ V(Y') := vertexSupport_subset_vertexSet Y (cutCompl s)
      ext z
      rcases zmod_two_eq_zero_or_one (s z) with hsz | hsz
      · rw [hsz]; symm; rw [cutOfSet_apply_eq_zero_iff, Set.mem_ofPred_eq]
        intro huz
        have hz_mem : z.1 ∈ Sc := (coe_mem_vertexSupport_iff z).mpr (by simp [hsz])
        have hv_mem : v.1 ∈ Sc := (coe_mem_vertexSupport_iff v).mpr (by simp [hv])
        have hzv : Y'.Reachable z.1 v.1 :=
          (hc₂.reachable hz_mem hv_mem).mono (Graph.induce_le hScV')
        exact hreach' (huz.trans hzv)
      · rw [hsz]; symm; rw [cutOfSet_apply_eq_one_iff, Set.mem_ofPred_eq]
        exact (hc₁.reachable ((coe_mem_vertexSupport_iff u).mpr hu)
          ((coe_mem_vertexSupport_iff z).mpr hsz)).mono (Graph.induce_le hSV')

/-- **Thomassen–Woess tight-cut finiteness (vertex separation)**: for any multigraph `Y`, capacity
bound `k : ℕ`, and vertices `u, v : V(Y)` with `Y.Reachable u.1 v.1`, only finitely many tight cuts
`s` of capacity `≤ k` satisfy `s u = 1` and `s v = 0`. -/
theorem finite_tightCuts_separating_vertices_le {Y : Graph α β} (k : ℕ) {u v : V(Y)}
    (huv : Y.Reachable u.1 v.1) :
    {s : V(Y) → ZMod 2 | IsTightCut Y s ∧ cutCapacity Y s ≤ k ∧ s u = 1 ∧ s v = 0}.Finite :=
  finite_tightCuts_separating_aux k Y u v huv

/-- **Thomassen–Woess / Dunwoody tight-cut finiteness (cutting a fixed edge)**: for any actual edge
`e ∈ E(Y)` and bound `k : ℕ`, only finitely many tight cuts of capacity `≤ k` contain `e` in their
coboundary. -/
theorem finite_tightCuts_cutting_edge_le {Y : Graph α β} {e : β} (he : e ∈ E(Y)) (k : ℕ) :
    {s : V(Y) → ZMod 2 | IsTightCut Y s ∧ cutCapacity Y s ≤ k ∧ e ∈ cutCoboundary Y s}.Finite := by
  obtain ⟨x, y, hxy⟩ := Y.exists_isLink_of_mem_edgeSet he
  let u : V(Y) := ⟨x, hxy.left_mem⟩
  let v : V(Y) := ⟨y, hxy.right_mem⟩
  refine ((finite_tightCuts_separating_vertices_le k hxy.reachable (u := u) (v := v)).union
    (finite_tightCuts_separating_vertices_le k hxy.reachable.symm (u := v) (v := u))).subset ?_
  rintro s ⟨ht, hle, hec⟩
  have hne : s u ≠ s v := (isLink_mem_cutCoboundary_iff hxy).mp hec
  rcases zmod_two_eq_zero_or_one (s u) with hu | hu <;>
    rcases zmod_two_eq_zero_or_one (s v) with hv | hv
  · exact False.elim (hne (hu.trans hv.symm))
  · exact Or.inr ⟨ht, hle, hv, hu⟩
  · exact Or.inl ⟨ht, hle, hu, hv⟩
  · exact False.elim (hne (hu.trans hv.symm))

private lemma zmod2_mul_eq_one {x y : ZMod 2} (h : x * y = 1) : x = 1 ∧ y = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

private lemma zmod2_compl_eq_one {x : ZMod 2} (h : 1 - x = 1) : x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl
  · rfl
  · exact absurd h (by decide)

/-- **Thomassen–Woess / Dunwoody tight-cut finiteness (crossing a finite-capacity cut)**: in a
connected multigraph `Y`, for any `s ∈ booleanRing Y` and `k : ℕ`, only finitely many tight cuts of
capacity `≤ k` cross `s`. -/
theorem finite_tightCuts_crossing_le {Y : Graph α β} (hY : Y.Connected)
    {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y) (k : ℕ) :
    {t : V(Y) → ZMod 2 | IsTightCut Y t ∧ cutCapacity Y t ≤ k ∧ Crosses s t}.Finite := by
  have hs_fin : (cutCoboundary Y s).Finite := mem_booleanRing_iff.mp hs
  let Vbdry : Set V(Y) := {u : V(Y) | ∃ e ∈ cutCoboundary Y s, Y.Inc e u.1}
  have hVfin : Vbdry.Finite := by
    refine (hs_fin.biUnion (t := fun e ↦ {u : V(Y) | Y.Inc e u.1}) fun e he ↦ ?_).subset
      fun u ⟨e, he, hinc⟩ ↦ Set.mem_biUnion he hinc
    obtain ⟨x, y, hxy⟩ := Y.exists_isLink_of_mem_edgeSet (cutCoboundary_subset_edgeSet Y s he)
    refine ((Set.finite_singleton (⟨x, hxy.left_mem⟩ : V(Y))).union
      (Set.finite_singleton ⟨y, hxy.right_mem⟩)).subset fun u hu ↦ ?_
    rcases hu.eq_or_eq_of_isLink hxy with hux | huy
    · exact Or.inl (Subtype.ext hux)
    · exact Or.inr (Subtype.ext huy)
  have hsub :
      {t : V(Y) → ZMod 2 | IsTightCut Y t ∧ cutCapacity Y t ≤ k ∧ Crosses s t} ⊆
        ⋃ p ∈ Vbdry ×ˢ Vbdry,
          {t : V(Y) → ZMod 2 | IsTightCut Y t ∧ cutCapacity Y t ≤ k ∧
            t p.1 = 1 ∧ t p.2 = 0} := by
    rintro t ⟨ht, hle, hcr⟩
    obtain ⟨h1, h2, h3, h4⟩ := crosses_iff.mp hcr
    obtain ⟨x₁, hx₁⟩ := cutSupport_nonempty_iff.mpr h1
    obtain ⟨x₂, hx₂⟩ := cutSupport_nonempty_iff.mpr h2
    obtain ⟨x₃, hx₃⟩ := cutSupport_nonempty_iff.mpr h3
    obtain ⟨x₄, hx₄⟩ := cutSupport_nonempty_iff.mpr h4
    obtain ⟨hs₁, ht₁⟩ := zmod2_mul_eq_one hx₁
    obtain ⟨hsc₂, ht₂⟩ := zmod2_mul_eq_one hx₂
    obtain ⟨hs₃, htc₃⟩ := zmod2_mul_eq_one hx₃
    obtain ⟨hsc₄, htc₄⟩ := zmod2_mul_eq_one hx₄
    obtain ⟨-, ⟨p₁⟩⟩ := Graph.reachable_def.mp
      (ht.connected_support.reachable ((coe_mem_vertexSupport_iff x₁).mpr ht₁)
        ((coe_mem_vertexSupport_iff x₂).mpr ht₂))
    obtain ⟨e₁, -, he₁⟩ := p₁.exists_mem_edges_mem_edgeCut
      ((coe_mem_vertexSupport_iff x₁).mpr hs₁)
      ((coe_notMem_vertexSupport_iff x₂).mpr (zmod2_compl_eq_one hsc₂))
    obtain ⟨a₁, b₁, ⟨hlink₁, ha₁t, -⟩, ha₁s, hb₁s⟩ := Graph.mem_edgeCut_iff.mp he₁
    let u₁ : V(Y) := ⟨a₁, hlink₁.left_mem⟩
    have hu₁V : u₁ ∈ Vbdry :=
      ⟨e₁, cutCoboundary_def Y s ▸ Graph.mem_edgeCut_iff.mpr ⟨a₁, b₁, hlink₁, ha₁s, hb₁s⟩,
        hlink₁.inc_left⟩
    obtain ⟨-, ⟨p₂⟩⟩ := Graph.reachable_def.mp
      (ht.connected_cutCompl.reachable ((coe_mem_vertexSupport_iff x₃).mpr htc₃)
        ((coe_mem_vertexSupport_iff x₄).mpr htc₄))
    obtain ⟨e₂, -, he₂⟩ := p₂.exists_mem_edges_mem_edgeCut
      ((coe_mem_vertexSupport_iff x₃).mpr hs₃)
      ((coe_notMem_vertexSupport_iff x₄).mpr (zmod2_compl_eq_one hsc₄))
    obtain ⟨a₂, b₂, ⟨hlink₂, ha₂tc, -⟩, ha₂s, hb₂s⟩ := Graph.mem_edgeCut_iff.mp he₂
    let u₂ : V(Y) := ⟨a₂, hlink₂.left_mem⟩
    have hu₂V : u₂ ∈ Vbdry :=
      ⟨e₂, cutCoboundary_def Y s ▸ Graph.mem_edgeCut_iff.mpr ⟨a₂, b₂, hlink₂, ha₂s, hb₂s⟩,
        hlink₂.inc_left⟩
    exact Set.mem_biUnion (show (u₁, u₂) ∈ Vbdry ×ˢ Vbdry from ⟨hu₁V, hu₂V⟩)
      ⟨ht, hle, (coe_mem_vertexSupport_iff u₁).mp ha₁t,
        zmod2_compl_eq_one ((coe_mem_vertexSupport_iff u₂).mp ha₂tc)⟩
  exact ((hVfin.prod hVfin).biUnion fun p _ ↦
    finite_tightCuts_separating_vertices_le k (hY.reachable p.1.2 p.2.2)).subset hsub

/-- Crossing number $\mu(s, E) = |\{t \in E \mid \text{`s` crosses `t`}\}|$ of a cut `s` against a
cut family `E`. -/
noncomputable def crossingCount {V : Type*} (s : V → ZMod 2) (E : Set (V → ZMod 2)) : ℕ :=
  {t ∈ E | Crosses s t}.ncard

/-- Definitional unfolding of `TreeSet.crossingCount`. -/
lemma crossingCount_def {V : Type*} (s : V → ZMod 2) (E : Set (V → ZMod 2)) :
    crossingCount s E = {t ∈ E | Crosses s t}.ncard := rfl

@[simp, grind =] lemma crossingCount_cutCompl {V : Type*} (s : V → ZMod 2)
    (E : Set (V → ZMod 2)) : crossingCount (cutCompl s) E = crossingCount s E := by
  simp [crossingCount_def]

/-- Opposite-corner crossing drop expressed in terms of `TreeSet.crossingCount`. -/
theorem crossingCount_opposite_corners_lt {V : Type*} {E : Set (V → ZMod 2)}
    (hE : IsUndirected E) {a b : V → ZMod 2} (ha : a ∈ E) (hb : b ∈ E) (hab : Crosses a b)
    (hfa : {c ∈ E | Crosses a c}.Finite) (hfb : {c ∈ E | Crosses b c}.Finite) :
    crossingCount (a * b) E + crossingCount (cutCompl a * cutCompl b) E + 4 ≤
      crossingCount a E + crossingCount b E :=
  ncard_crosses_opposite_corners_lt hE ha hb hab hfa hfb

/-- In a connected multigraph `Y`, if `s ∈ booleanRing Y` and `E` consists of tight cuts of
capacity `≤ k`, then `{t ∈ E | Crosses s t}` is finite (guarding `crossingCount s E`). -/
theorem finite_crosses_of_subset_tightCuts_le {Y : Graph α β} (hY : Y.Connected)
    {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y) {k : ℕ} {E : Set (V(Y) → ZMod 2)}
    (hE : E ⊆ {t | IsTightCut Y t ∧ cutCapacity Y t ≤ k}) :
    {t ∈ E | Crosses s t}.Finite :=
  (finite_tightCuts_crossing_le hY hs k).subset fun _ ⟨htE, hcr⟩ ↦ ⟨(hE htE).1, (hE htE).2, hcr⟩

end ThinAndTightCuts

/-! ### 3. Isomorphism Transport for Thin Cuts, Tight Cuts, and Crossing Counts -/

section IsomorphismTransport

/-- `TreeSet.crossingCount` is invariant under pushforward along any equivalence `e : V ≃ V'`. -/
@[simp, grind =] theorem crossingCount_mapCut {V V' : Type*} (e : V ≃ V') (s : V → ZMod 2)
    (E : Set (V → ZMod 2)) :
    crossingCount (mapCut e s) (mapCut e '' E) = crossingCount s E := by
  rw [crossingCount_def, crossingCount_def]
  have himg : {t' ∈ mapCut e '' E | Crosses (mapCut e s) t'} =
      mapCut e '' {t ∈ E | Crosses s t} := by
    ext t'; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨⟨t, htE, hte⟩, hcr⟩ ↦
        ⟨t, ⟨htE, (crosses_mapCut_iff (φ := e)).mp (hte ▸ hcr)⟩, hte⟩,
      fun ⟨t, ⟨htE, hcr⟩, hte⟩ ↦ ⟨⟨t, htE, hte⟩, hte ▸ (crosses_mapCut_iff (φ := e)).mpr hcr⟩⟩
  rw [himg, Set.ncard_image_of_injective _ (mapCut_injective e)]

variable {α β α' β' : Type*} {Y : Graph α β} {Y' : Graph α' β'}

@[simp, grind =] theorem isThinFor_mapCut_iff (φ : Graph.Iso Y Y') {s : V(Y) → ZMod 2}
    {u v : V(Y) ⊕ Omega Y} :
    IsThinFor Y' (mapCut φ.vertexEquiv s)
        (Sum.map φ.vertexEquiv (mapOmega φ) u) (Sum.map φ.vertexEquiv (mapOmega φ) v) ↔
      IsThinFor Y s u v := by
  rw [isThinFor_iff, isThinFor_iff, separates_mapCut_iff, cutCapacity_mapCut]
  refine and_congr_right fun _ ↦ ⟨fun h t ht ↦ ?_, fun h t' ht' ↦ ?_⟩
  · simpa only [cutCapacity_mapCut] using h (mapCut φ.vertexEquiv t)
      ((separates_mapCut_iff φ).mpr ht)
  · have ht : Separates Y (mapCut φ.vertexEquiv.symm t') u v := by
      apply (separates_mapCut_iff φ).mp
      simpa only [mapCut_mapCut_symm] using ht'
    have hle := h (mapCut φ.vertexEquiv.symm t') ht
    have hcap : cutCapacity Y (mapCut φ.vertexEquiv.symm t') = cutCapacity Y' t' := by
      rw [← iso_symm_vertexEquiv φ, cutCapacity_mapCut]
    rwa [hcap] at hle

@[simp, grind =] theorem isThinCut_mapCut_iff (φ : Graph.Iso Y Y') {s : V(Y) → ZMod 2} :
    IsThinCut Y' (mapCut φ.vertexEquiv s) ↔ IsThinCut Y s := by
  rw [isThinCut_iff, isThinCut_iff]
  refine ⟨fun ⟨u', v', huv'⟩ ↦ ?_, fun ⟨u, v, huv⟩ ↦
    ⟨Sum.map φ.vertexEquiv (mapOmega φ) u, Sum.map φ.vertexEquiv (mapOmega φ) v,
      (isThinFor_mapCut_iff φ).mpr huv⟩⟩
  let f : V(Y) ⊕ Omega Y ≃ V(Y') ⊕ Omega Y' := Equiv.sumCongr φ.vertexEquiv (mapOmegaEquiv φ)
  refine ⟨f.symm u', f.symm v', (isThinFor_mapCut_iff φ).mp ?_⟩
  have hu' : Sum.map (⇑φ.vertexEquiv) (mapOmega φ) (f.symm u') = u' := f.apply_symm_apply u'
  have hv' : Sum.map (⇑φ.vertexEquiv) (mapOmega φ) (f.symm v') = v' := f.apply_symm_apply v'
  rwa [hu', hv']

private lemma connected_induce_vertexSupport_mapCut_iff (φ : Graph.Iso Y Y')
    (s : V(Y) → ZMod 2) :
    (Y'.induce (vertexSupport Y' (mapCut φ.vertexEquiv s))).Connected ↔
      (Y.induce (vertexSupport Y s)).Connected := by
  rw [Graph.connected_iff_toSimpleGraph_connected, Graph.connected_iff_toSimpleGraph_connected]
  let S : Set α := vertexSupport Y s
  let S' : Set α' := vertexSupport Y' (mapCut φ.vertexEquiv s)
  have hf : ∀ x : V(Y.induce S),
      (φ.vertexEquiv ⟨x.1, vertexSupport_subset_vertexSet Y s x.2⟩).1 ∈ S' := fun x ↦ by
    rw [coe_mem_vertexSupport_iff, mapCut_equiv_apply]
    exact (coe_mem_vertexSupport_iff ⟨x.1, vertexSupport_subset_vertexSet Y s x.2⟩).mp x.2
  have hg : ∀ y : V(Y'.induce S'),
      (φ.vertexEquiv.symm ⟨y.1, vertexSupport_subset_vertexSet Y' _ y.2⟩).1 ∈ S := fun y ↦ by
    rw [coe_mem_vertexSupport_iff]
    exact (coe_mem_vertexSupport_iff ⟨y.1, vertexSupport_subset_vertexSet Y' _ y.2⟩).mp y.2
  let eV : V(Y.induce S) ≃ V(Y'.induce S') :=
    { toFun := fun x ↦ ⟨(φ.vertexEquiv ⟨x.1, vertexSupport_subset_vertexSet Y s x.2⟩).1, hf x⟩
      invFun := fun y ↦
        ⟨(φ.vertexEquiv.symm ⟨y.1, vertexSupport_subset_vertexSet Y' _ y.2⟩).1, hg y⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  let iso : (Y.induce S).toSimpleGraph ≃g (Y'.induce S').toSimpleGraph :=
    { toEquiv := eV
      map_rel_iff' := fun {a b} ↦ by
        let ua : V(Y) := ⟨a.1, vertexSupport_subset_vertexSet Y s a.2⟩
        let ub : V(Y) := ⟨b.1, vertexSupport_subset_vertexSet Y s b.2⟩
        change (eV a ≠ eV b ∧ (Y'.induce S').Adj (eV a).1 (eV b).1) ↔
          (a ≠ b ∧ (Y.induce S).Adj a.1 b.1)
        have hne : (eV a ≠ eV b) ↔ (a ≠ b) := eV.injective.ne_iff
        have hadj : (Y'.induce S').Adj (eV a).1 (eV b).1 ↔ (Y.induce S).Adj a.1 b.1 := by
          change (∃ d', Y'.IsLink d' (φ.vertexEquiv ua).1 (φ.vertexEquiv ub).1 ∧
              (φ.vertexEquiv ua).1 ∈ S' ∧ (φ.vertexEquiv ub).1 ∈ S') ↔
            (∃ d, Y.IsLink d a.1 b.1 ∧ a.1 ∈ S ∧ b.1 ∈ S)
          have haS' : (φ.vertexEquiv ua).1 ∈ S' := hf a
          have hbS' : (φ.vertexEquiv ub).1 ∈ S' := hf b
          have haS : a.1 ∈ S := a.2
          have hbS : b.1 ∈ S := b.2
          simp only [haS', hbS', haS, hbS, and_true]
          exact iso_map_adj_iff φ ua ub
        rw [hne, hadj] }
  exact iso.connected_iff.symm

@[simp, grind =] theorem isTightCut_mapCut_iff (φ : Graph.Iso Y Y') {s : V(Y) → ZMod 2} :
    IsTightCut Y' (mapCut φ.vertexEquiv s) ↔ IsTightCut Y s := by
  rw [isTightCut_iff, isTightCut_iff, isGraphCut_mapCut_iff,
    connected_induce_vertexSupport_mapCut_iff φ s, ← mapCut_cutCompl,
    connected_induce_vertexSupport_mapCut_iff φ (cutCompl s)]

end IsomorphismTransport

/-! ### 4. Unbounded-Capacity Sharpness on the Locally Finite Connected Ladder -/

section LadderCounterexample

/-- Underlying simple graph of the two-way infinite grid ladder on `ℤ × Bool`. -/
def ladderSimpleGraph : SimpleGraph (ℤ × Bool) where
  Adj x y := (x.2 = y.2 ∧ |x.1 - y.1| = 1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hb, hi⟩ | ⟨hi, hb⟩
    · exact Or.inl ⟨hb.symm, by rw [abs_sub_comm]; exact hi⟩
    · exact Or.inr ⟨hi.symm, hb.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, hi⟩ | ⟨_, hb⟩
    · simp at hi
    · simp at hb⟩

lemma ladderSimpleGraph_adj {x y : ℤ × Bool} :
    ladderSimpleGraph.Adj x y ↔
      (x.2 = y.2 ∧ |x.1 - y.1| = 1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2) := Iff.rfl

/-- Multigraph realization `Graph (ℤ × Bool) (Sym2 (ℤ × Bool))` of the two-way infinite ladder. -/
def ladderGraph : Graph (ℤ × Bool) (Sym2 (ℤ × Bool)) := Graph.ofSimpleGraph ladderSimpleGraph

lemma ladderGraph_def : ladderGraph = Graph.ofSimpleGraph ladderSimpleGraph := rfl

private lemma ladder_induce_reachable_rail {S : Set (ℤ × Bool)} {b : Bool} {i j : ℤ}
    (hij : i ≤ j) (hS : ∀ k : ℤ, i ≤ k → k ≤ j → (k, b) ∈ S) :
    (ladderGraph.induce S).Reachable (i, b) (j, b) := by
  generalize hd_def : (j - i).toNat = d
  have hjd : j = i + (d : ℤ) := by
    have hd : (d : ℤ) = j - i := by rw [← hd_def]; exact Int.toNat_of_nonneg (by omega)
    omega
  rw [hjd]
  have hS' : ∀ m ≤ d, (i + (m : ℤ), b) ∈ S := fun m hm ↦ hS _ (by omega) (by omega)
  clear hd_def hjd hij hS
  induction d with
  | zero => simpa using Graph.Reachable.refl (G := ladderGraph.induce S) (hS' 0 le_rfl)
  | succ m ih =>
    have hm : (ladderGraph.induce S).Reachable (i, b) (i + (m : ℤ), b) :=
      ih fun k hk ↦ hS' k (by omega)
    have hlink : (ladderGraph.induce S).IsLink
        s((i + (m : ℤ), b), (i + ↑(m + 1), b)) (i + (m : ℤ), b) (i + ↑(m + 1), b) := by
      refine ⟨?_, hS' m (by omega), hS' (m + 1) le_rfl⟩
      rw [ladderGraph_def, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet,
        ladderSimpleGraph_adj]
      refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
      have hdiff : (i + (m : ℤ)) - (i + ↑(m + 1)) = -1 := by omega
      rw [hdiff]; rfl
    exact hm.trans hlink.reachable

private lemma ladder_induce_reachable_from_zero {S : Set (ℤ × Bool)} {b : Bool} (i : ℤ)
    (hS : ∀ k : ℤ, (k, b) ∈ S) : (ladderGraph.induce S).Reachable (0, b) (i, b) := by
  rcases le_total 0 i with hi | hi
  · exact ladder_induce_reachable_rail hi fun k _ _ ↦ hS k
  · exact (ladder_induce_reachable_rail hi fun k _ _ ↦ hS k).symm

private lemma ladder_induce_isLink_rung {S : Set (ℤ × Bool)} (i : ℤ)
    (hf : (i, false) ∈ S) (ht : (i, true) ∈ S) :
    (ladderGraph.induce S).IsLink s((i, false), (i, true)) (i, false) (i, true) := by
  refine ⟨?_, hf, ht⟩
  rw [ladderGraph_def, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet, ladderSimpleGraph_adj]
  exact ⟨rfl, Or.inr ⟨rfl, Bool.false_ne_true⟩⟩

/-- The two-way infinite ladder `TreeSet.ladderGraph` is connected. -/
theorem connected_ladderGraph : ladderGraph.Connected := by
  have huniv : ladderGraph.induce Set.univ = ladderGraph := by
    have hV : V(ladderGraph) = Set.univ := rfl
    simpa only [hV] using ladderGraph.induce_vertexSet
  have hreach0 : ∀ x : ℤ × Bool, ladderGraph.Reachable (0, false) x := by
    rintro ⟨i, b⟩
    have h0i : ladderGraph.Reachable (0, false) (i, false) :=
      huniv ▸ ladder_induce_reachable_from_zero (S := Set.univ) (b := false) i fun _ ↦ trivial
    cases b with
    | false => exact h0i
    | true =>
      have hrung : ladderGraph.IsLink s((i, false), (i, true)) (i, false) (i, true) :=
        huniv ▸ ladder_induce_isLink_rung (S := Set.univ) i trivial trivial
      exact h0i.trans hrung.reachable
  exact Graph.connected_iff_forall_reachable.mpr
    ⟨⟨(0, false), trivial⟩, fun x y _ _ ↦ (hreach0 x).symm.trans (hreach0 y)⟩

/-- Every vertex of `TreeSet.ladderGraph` is incident to finitely many edges (degree `3`). -/
theorem finite_inc_ladderGraph (v : ℤ × Bool) : {e | ladderGraph.Inc e v}.Finite := by
  let Nhd : Set (Sym2 (ℤ × Bool)) :=
    {s(v, (v.1 - 1, v.2)), s(v, (v.1 + 1, v.2)), s(v, (v.1, !v.2))}
  refine (by simp [Nhd] : Nhd.Finite).subset fun e ⟨w, hw⟩ ↦ ?_
  rw [ladderGraph_def, Graph.ofSimpleGraph_isLink] at hw
  rcases hw with ⟨rfl, hadj⟩
  rw [SimpleGraph.mem_edgeSet, ladderSimpleGraph_adj] at hadj
  simp only [Nhd, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hadj with ⟨hb, hi⟩ | ⟨hi, hb⟩
  · rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hi with h1 | h1
    · left; congr 2; exact Prod.ext (by omega) hb.symm
    · right; left; congr 2; exact Prod.ext (by omega) hb.symm
  · right; right; congr 2; refine Prod.ext hi.symm ?_
    cases hv : v.2 <;> cases hw' : w.2 <;> simp_all

/-- Cut on `ladderGraph` supported on the finite top-rail segment `{(i, true) | 0 ≤ i ≤ N}`. -/
def ladderSegmentCut (N : ℕ) : V(ladderGraph) → ZMod 2 :=
  fun u ↦ if u.1.2 = true ∧ 0 ≤ u.1.1 ∧ u.1.1 ≤ (N : ℤ) then 1 else 0

private lemma mem_vertexSupport_ladderSegmentCut_iff (N : ℕ) (x : ℤ × Bool) :
    x ∈ vertexSupport ladderGraph (ladderSegmentCut N) ↔
      x.2 = true ∧ 0 ≤ x.1 ∧ x.1 ≤ (N : ℤ) := by
  rw [mem_vertexSupport_iff]
  have hV : x ∈ V(ladderGraph) := trivial
  simp [hV, ladderSegmentCut]

/-- Every segment cut `ladderSegmentCut N` (`N : ℕ`) is a tight cut of `ladderGraph`. -/
theorem isTightCut_ladderSegmentCut (N : ℕ) : IsTightCut ladderGraph (ladderSegmentCut N) := by
  set S := vertexSupport ladderGraph (ladderSegmentCut N)
  have hS_fin : S.Finite := by
    refine ((Finset.finite_toSet (Finset.range (N + 1))).image
      fun k : ℕ ↦ ((k : ℤ), true)).subset fun x hx ↦ ?_
    obtain ⟨hb, h0, hN⟩ := (mem_vertexSupport_ladderSegmentCut_iff N x).mp hx
    refine ⟨x.1.toNat, ?_, Prod.ext (Int.toNat_of_nonneg h0) hb.symm⟩
    rw [Finset.mem_coe, Finset.mem_range]
    have hx_eq : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg h0
    omega
  have hs_mem : ladderSegmentCut N ∈ booleanRing ladderGraph := by
    rw [mem_booleanRing_iff, cutCoboundary_def]
    refine ((hS_fin.biUnion fun v _ ↦ finite_inc_ladderGraph v)).subset fun e he ↦ ?_
    obtain ⟨u, w, huw, huS, -⟩ := Graph.mem_edgeCut_iff.mp he
    exact Set.mem_biUnion huS huw.inc_left
  have hs_nc : ¬ IsConstantCut (ladderSegmentCut N) :=
    not_isConstantCut_iff_exists_ne.mpr
      ⟨⟨(0, true), trivial⟩, ⟨(0, false), trivial⟩, by simp [ladderSegmentCut]⟩
  have hS_conn : (ladderGraph.induce S).Connected := by
    have h0S : (0, true) ∈ S :=
      (mem_vertexSupport_ladderSegmentCut_iff N (0, true)).mpr ⟨rfl, le_rfl, Nat.cast_nonneg N⟩
    have hreach : ∀ x ∈ S, (ladderGraph.induce S).Reachable (0, true) x := by
      rintro ⟨i, b⟩ hx
      obtain ⟨rfl, h0i, hiN⟩ := (mem_vertexSupport_ladderSegmentCut_iff N (i, b)).mp hx
      exact ladder_induce_reachable_rail h0i fun k h0k hki ↦
        (mem_vertexSupport_ladderSegmentCut_iff N (k, true)).mpr ⟨rfl, h0k, hki.trans hiN⟩
    exact Graph.connected_iff_forall_reachable.mpr
      ⟨⟨(0, true), h0S⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩
  set S' := vertexSupport ladderGraph (cutCompl (ladderSegmentCut N))
  have hS'_eq : S' = V(ladderGraph) \ S :=
    (vertexSet_diff_vertexSupport ladderGraph (ladderSegmentCut N)).symm
  have hfalse_S' : ∀ k : ℤ, (k, false) ∈ S' := fun k ↦ by
    rw [hS'_eq]
    exact ⟨trivial, fun h ↦ by
      have := (mem_vertexSupport_ladderSegmentCut_iff N (k, false)).mp h; simp at this⟩
  have hS'_conn : (ladderGraph.induce S').Connected := by
    have hreach : ∀ x ∈ S', (ladderGraph.induce S').Reachable (0, false) x := by
      rintro ⟨i, b⟩ hx
      have h0i := ladder_induce_reachable_from_zero (S := S') i hfalse_S'
      cases b with
      | false => exact h0i
      | true => exact h0i.trans (ladder_induce_isLink_rung i (hfalse_S' i) hx).reachable
    exact Graph.connected_iff_forall_reachable.mpr
      ⟨⟨(0, false), hfalse_S' 0⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩
  exact ⟨isGraphCut_iff.mpr ⟨hs_mem, hs_nc⟩, hS_conn, hS'_conn⟩

private lemma ladderSegmentCut_injective : Function.Injective ladderSegmentCut := by
  intro m n hmn
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne))
  have hn := congr_fun hmn ⟨((n : ℤ), true), trivial⟩
  have hnm : ¬ ((n : ℤ) ≤ (m : ℤ)) := by exact_mod_cast Nat.not_le.mpr hlt
  simp only [ladderSegmentCut, Nat.cast_nonneg, le_refl, hnm, and_false, and_true,
    ↓reduceIte] at hn
  exact absurd hn (by decide)

/-- Half-ladder cut supported on `{(i, b) | 1 ≤ i}`, cutting only the two horizontal edges between
column `0` and column `1`. -/
def ladderHalfCut : V(ladderGraph) → ZMod 2 := fun u ↦ if 1 ≤ u.1.1 then 1 else 0

/-- `TreeSet.ladderHalfCut` belongs to `booleanRing ladderGraph`. -/
theorem ladderHalfCut_mem_booleanRing : ladderHalfCut ∈ booleanRing ladderGraph := by
  rw [mem_booleanRing_iff]
  let E₀ : Set (Sym2 (ℤ × Bool)) := {s((1, true), (0, true)), s((1, false), (0, false))}
  refine (by simp [E₀] : E₀.Finite).subset fun e he ↦ ?_
  obtain ⟨⟨⟨i, bu⟩, huV⟩, ⟨⟨j, bv⟩, hvV⟩, huv, hne⟩ := mem_cutCoboundary_iff.mp he
  change ladderGraph.IsLink e (i, bu) (j, bv) at huv
  rw [ladderGraph_def, Graph.ofSimpleGraph_isLink] at huv
  obtain ⟨rfl, hadj⟩ := huv
  rw [SimpleGraph.mem_edgeSet, ladderSimpleGraph_adj] at hadj
  rcases hadj with ⟨hb, hi⟩ | ⟨hi, _⟩
  · simp only at hb hi
    subst hb
    have habs := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hi
    have h1 : (1 ≤ i ∧ ¬ 1 ≤ j) ∨ (1 ≤ j ∧ ¬ 1 ≤ i) := by
      by_cases hi' : 1 ≤ i <;> by_cases hj' : 1 ≤ j
      · simp [ladderHalfCut, hi', hj'] at hne
      · exact Or.inl ⟨hi', hj'⟩
      · exact Or.inr ⟨hj', hi'⟩
      · simp [ladderHalfCut, hi', hj'] at hne
    simp only [E₀, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h1 with ⟨hi1, hj1⟩ | ⟨hj1, hi1⟩
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by omega
      cases bu <;> simp
    · obtain ⟨rfl, rfl⟩ : j = 1 ∧ i = 0 := by omega
      cases bu <;> simp [Sym2.eq_swap]
  · simp only at hi; simp [ladderHalfCut, hi] at hne

/-- **Sharpness of the capacity bound (edge-cutting)**: on the connected locally finite ladder
`ladderGraph`, infinitely many tight cuts contain `s((-1, true), (0, true))` in their coboundary. -/
theorem infinite_tightCuts_cutting_edge_ladderGraph :
    {t : V(ladderGraph) → ZMod 2 |
      IsTightCut ladderGraph t ∧
        s((-1, true), (0, true)) ∈ cutCoboundary ladderGraph t}.Infinite := by
  refine Set.infinite_of_injective_forall_mem ladderSegmentCut_injective fun N ↦
    ⟨isTightCut_ladderSegmentCut N, ?_⟩
  have hlink : ladderGraph.IsLink s((-1, true), (0, true)) (-1, true) (0, true) := by
    rw [ladderGraph_def, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet, ladderSimpleGraph_adj]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  exact (isLink_mem_cutCoboundary_iff (u := ⟨(-1, true), trivial⟩) (v := ⟨(0, true), trivial⟩)
    hlink).mpr (by simp [ladderSegmentCut])

/-- **Sharpness of the capacity bound (crossing)**: on the connected locally finite ladder
`ladderGraph`, infinitely many tight cuts cross the finite-capacity cut `ladderHalfCut`. -/
theorem infinite_tightCuts_crossing_ladderHalfCut :
    {t : V(ladderGraph) → ZMod 2 |
      IsTightCut ladderGraph t ∧ Crosses ladderHalfCut t}.Infinite := by
  have hinj : Function.Injective (fun N : ℕ ↦ ladderSegmentCut (N + 1)) :=
    fun m n h ↦ Nat.succ_injective (ladderSegmentCut_injective h)
  refine Set.infinite_of_injective_forall_mem hinj fun N ↦
    ⟨isTightCut_ladderSegmentCut (N + 1), ?_⟩
  rw [crosses_iff]
  have hN1 : (0 : ℤ) ≤ (N : ℤ) + 1 := by omega
  have h1N : (1 : ℤ) ≤ (N : ℤ) + 1 := by omega
  refine ⟨cutSupport_nonempty_iff.mp ⟨⟨(1, true), trivial⟩, ?_⟩,
    cutSupport_nonempty_iff.mp ⟨⟨(0, true), trivial⟩, ?_⟩,
    cutSupport_nonempty_iff.mp ⟨⟨(1, false), trivial⟩, ?_⟩,
    cutSupport_nonempty_iff.mp ⟨⟨(0, false), trivial⟩, ?_⟩⟩ <;>
    simp [ladderHalfCut, ladderSegmentCut, hN1, h1N]

end LadderCounterexample

end TreeSet
