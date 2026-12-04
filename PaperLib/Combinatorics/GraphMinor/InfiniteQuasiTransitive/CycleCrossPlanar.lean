module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CrossContractLift
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.JordanCurve

/-!
# Planarity of Graphs with a Non-Crossing Outer Cycle

This module completes the strong-induction proof of Thomassen's non-crossing outer-cycle planarity
theorem (`SimpleGraph.exists_planar_map_of_noCrossCycle`), assembling all five reduction and
lifting cases from `CrossSep`, `FourSepWheel`, `CrossWheelGlue`, `CrossContractLift`, and
`MapBoundary`:

1. Internal vertex of degree `≤ 3` (`degLeThree_reduction` + `exists_map_of_degLeThree`).
2. Chord of the outer cycle `C` (`chord_split` + `exists_map_of_chordSplit`).
3. Pure cycle base case `∀ v, v ∈ C` (`CombMap.cycleMap`).
4. Minimal nontrivial 4-separation (`fourSep_wheel_decomp` + `exists_map_of_fourSepWheel`).
5. Boundary-edge contraction (`contractBoundaryEdge_preserves` + `exists_map_of_contractBoundary`).

As an immediate consequence we obtain `SimpleGraph.isWagnerPlanar_of_no_twoDisjointPaths`, which
supplies the 4-terminal planarity criterion required by `GridTile.exists_tileStage`.
-/

@[expose] public section

namespace SimpleGraph

universe u

open CombMap

/-! ### Section 1: Elementary Cardinality and Boundary-Edge Helpers -/

private lemma card_subtype_lt_of_not_mem {U : Type u} [Fintype U]
    {p : U → Prop} [Fintype {u : U // p u}] {u : U} (hu : ¬ p u) :
    Fintype.card {u : U // p u} < Fintype.card U := by
  classical
  have hsub : (Finset.univ.image (Subtype.val : {u : U // p u} → U)) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
    have hmem : u ∈ Finset.univ.image (Subtype.val : {u : U // p u} → U) := h ▸ Finset.mem_univ u
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hu hx
  have hlt := Finset.card_lt_card hsub
  rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
    Finset.card_univ] at hlt

private lemma card_option_subtype_lt_of_two_not_mem {U : Type u} [Fintype U]
    {A : Set U} [Fintype A] {x₁ x₂ : U} (h1 : x₁ ∉ A) (h2 : x₂ ∉ A) (hne : x₁ ≠ x₂) :
    Fintype.card (Option A) < Fintype.card U := by
  classical
  let img : Finset U := Finset.univ.image (Subtype.val : A → U)
  have hdisj : Disjoint img ({x₁, x₂} : Finset U) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hz1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
    exact hz2.elim (fun h ↦ h1 (h ▸ ha)) (fun h ↦ h2 (h ▸ ha))
  have hle : (img ∪ {x₁, x₂}).card ≤ Fintype.card U := by
    simpa using Finset.card_le_univ (img ∪ {x₁, x₂})
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne,
    Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at hle
  change Fintype.card A + 2 ≤ Fintype.card U at hle
  rw [Fintype.card_option]
  omega

private lemma exists_boundary_edge_of_walk {U : Type u} {G : SimpleGraph U} {C : List U}
    {a b : U} (p : G.Walk a b) (ha : a ∉ C) (hb : b ∈ C) :
    ∃ x v : U, x ∈ C ∧ v ∉ C ∧ G.Adj x v := by
  induction p with
  | nil => exact (ha hb).elim
  | @cons u w _ huw _ ih =>
    by_cases hw : w ∈ C
    · exact ⟨w, u, hw, ha, huw.symm⟩
    · exact ih hw hb

private lemma encard_ge_succ_of_not_le {α : Type*} [Finite α] {S : Set α} {k : ℕ}
    (h : ¬ S.encard ≤ k) : ((k + 1 : ℕ) : ℕ∞) ≤ S.encard := by
  have hfin : S.Finite := Set.toFinite S
  rw [← hfin.cast_ncard_eq] at h ⊢
  have hnat : ¬ S.ncard ≤ k := fun hle ↦ h (by exact_mod_cast hle)
  exact_mod_cast (show k + 1 ≤ S.ncard by omega)

/-! ### Section 2: Strong-Induction Planar Map Construction -/

/-- **Thomassen's Non-Crossing Outer-Cycle Planarity Theorem**: every finite connected graph `G`
with a weakly 4-connected non-crossing outer cycle `C` admits a simple planar combinatorial map
with `C` as a facial cycle. -/
theorem exists_planar_map_of_noCrossCycle {U : Type u} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) (C : List U)
    (hconn : G.Connected) (hC : G.HasCycle C) (hnc : G.NoCrossCycle C)
    (hw : G.WeakFourConn C) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap U D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph = G ∧ M.HasFaceCycle C := by
  classical
  suffices hstrong : ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ (H : SimpleGraph V) (K : List V),
        H.Connected → H.HasCycle K → H.NoCrossCycle K → H.WeakFourConn K →
        ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap V D),
          M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph = H ∧ M.HasFaceCycle K from
    hstrong (Fintype.card U) rfl G C hconn hC hnc hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard H K hconnH hCH hncH hwH
    -- Case 1: an internal vertex `v ∉ K` of degree `≤ 3`.
    by_cases hcase1 : ∃ v : V, v ∉ K ∧ (H.neighborSet v).encard ≤ 3
    · obtain ⟨v, hv, hdeg⟩ := hcase1
      obtain ⟨hconn', hC', hnc', hw'⟩ := degLeThree_reduction hconnH hCH hncH hwH hv hdeg
      let V' := {u : V // u ≠ v}
      let H' : SimpleGraph V' := SimpleGraph.fromRel fun a b ↦
        H.Adj a.1 b.1 ∨ (H.Adj v a.1 ∧ H.Adj v b.1)
      let K' : List V' := K.pmap (fun u hu ↦ ⟨u, hu⟩) (fun _ hu h ↦ hv (h ▸ hu))
      have hlt : Fintype.card V' < n :=
        hcard ▸ card_subtype_lt_of_not_mem (p := fun u : V ↦ u ≠ v) (fun h ↦ h rfl)
      obtain ⟨D', _, _, M', hP', hS', hG', hF'⟩ :=
        ih (Fintype.card V') hlt rfl H' K' hconn' hC' hnc' hw'
      exact exists_map_of_degLeThree hconnH hCH hwH hv hdeg M' hP' hS' hG' hF' (hG'.symm ▸ hconn')
    -- Otherwise every internal vertex has degree `≥ 4`, hence `H.InternalFourConn K`.
    have hdeg4 : ∀ v : V, v ∉ K → 4 ≤ (H.neighborSet v).encard := fun v hv ↦
      encard_ge_succ_of_not_le fun hle ↦ hcase1 ⟨v, hv, hle⟩
    have h4 : H.InternalFourConn K := internalFourConn_of_weakFourConn hwH hdeg4
    -- Case 2: a chord of the outer cycle `K`.
    by_cases hcase2 : ∃ (i j : Fin K.length), H.Adj (K.get i) (K.get j) ∧
        (i.1 + 1) % K.length ≠ j.1 ∧ (j.1 + 1) % K.length ≠ i.1
    · obtain ⟨i, j, hadj, hnc1, hnc2⟩ := hcase2
      obtain ⟨r, x, y, A, B, V₁, V₂, h1, h2, hKr_eq, hA_len, hB_len,
        hV_union, hV_inter, hV_sep, _, ⟨hconn₁, hC₁, hnc₁, hw₁⟩, ⟨hconn₂, hC₂, hnc₂, hw₂⟩⟩ :=
        chord_split hconnH hCH hncH h4 i j hadj ⟨hnc1, hnc2⟩
      have hKr_nd : (x :: B ++ y :: A).Nodup := hKr_eq ▸ List.nodup_rotate.mpr hCH.2.1
      have hx_not : x ∉ B ++ y :: A := (List.nodup_cons.mp hKr_nd).1
      have hByA_nd : (B ++ y :: A).Nodup := (List.nodup_cons.mp hKr_nd).2
      have hByA_disj := (List.nodup_append.mp hByA_nd).2.2
      let b₀ : V := B.get ⟨0, by omega⟩
      have hb₀_B : b₀ ∈ B := List.get_mem B ⟨0, by omega⟩
      have hb₀_nV₁ : b₀ ∉ V₁ := fun hb₁ ↦ by
        have hmem : b₀ ∈ V₁ ∩ V₂ := ⟨hb₁, h2 b₀ (by simp [hb₀_B])⟩
        rw [hV_inter] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hx_not (List.mem_append_left _ hb₀_B)
        · exact hByA_disj b₀ hb₀_B b₀ (by simp) rfl
      let a₀ : V := A.get ⟨0, by omega⟩
      have ha₀_A : a₀ ∈ A := List.get_mem A ⟨0, by omega⟩
      have ha₀_nV₂ : a₀ ∉ V₂ := fun ha₂ ↦ by
        have hmem : a₀ ∈ V₁ ∩ V₂ := ⟨h1 a₀ (by simp [ha₀_A]), ha₂⟩
        rw [hV_inter] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hx_not (List.mem_append_right _ (by simp [ha₀_A]))
        · exact (List.nodup_cons.mp (List.nodup_append.mp hByA_nd).2.1).1 ha₀_A
      have hlt₁ : Fintype.card V₁ < n := hcard ▸ card_subtype_lt_of_not_mem hb₀_nV₁
      have hlt₂ : Fintype.card V₂ < n := hcard ▸ card_subtype_lt_of_not_mem ha₀_nV₂
      obtain ⟨D₁, _, _, M₁, hP₁, hS₁, hG₁, hF₁⟩ :=
        ih (Fintype.card V₁) hlt₁ rfl (H.induce V₁) _ hconn₁ hC₁ hnc₁ hw₁
      obtain ⟨D₂, _, _, M₂, hP₂, hS₂, hG₂, hF₂⟩ :=
        ih (Fintype.card V₂) hlt₂ rfl (H.induce V₂) _ hconn₂ hC₂ hnc₂ hw₂
      exact exists_map_of_chordSplit hCH h1 h2 hKr_eq hA_len hB_len hV_union hV_inter hV_sep
        M₁ M₂ hP₁ hS₁ (hG₁.symm ▸ hconn₁) hG₁ hF₁ hP₂ hS₂ (hG₂.symm ▸ hconn₂) hG₂ hF₂
    -- Case 3: every vertex lies on `K` (and `K` has no chord), so `H` is the cycle `K`.
    by_cases hcase3 : ∀ v : V, v ∈ K
    · let M := CombMap.cycleMap K hCH.1 hCH.2.1 hcase3
      have hG_eq : M.toSimpleGraph = H := by
        ext a b
        rw [toSimpleGraph_cycleMap_adj]
        constructor
        · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hCH.2.2 i
          · exact (hCH.2.2 i).symm
        · intro hab
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hcase3 a)
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hcase3 b)
          have hor : (i.1 + 1) % K.length = j.1 ∨ (j.1 + 1) % K.length = i.1 := by
            by_contra hnot; push Not at hnot
            exact hcase2 ⟨i, j, hi.symm ▸ hj.symm ▸ hab, hnot.1, hnot.2⟩
          rcases hor with hij | hji
          · refine ⟨i, Or.inl ⟨hi.symm, ?_⟩⟩
            rw [← hj]; congr 1; exact Fin.ext hij.symm
          · refine ⟨j, Or.inr ⟨hj.symm, ?_⟩⟩
            rw [← hi]; congr 1; exact Fin.ext hji.symm
      exact ⟨Fin K.length × Bool, inferInstance, inferInstance, M,
        isPlanar_cycleMap K hCH.1 hCH.2.1 hcase3, isSimple_cycleMap K hCH.1 hCH.2.1 hcase3,
        hG_eq, hasFaceCycle_cycleMap K hCH.1 hCH.2.1 hcase3⟩
    -- Otherwise there is an internal vertex `v₀ ∉ K`, and `4 ≤ K.length`.
    push Not at hcase3
    obtain ⟨v₀, hv₀⟩ := hcase3
    have h4K : 4 ≤ K.length := by
      by_contra hlt4
      have hK3 : K.length = 3 := by have := hCH.1; omega
      let A : Set V := {u : V | u ∈ K}
      have hsepA : H.IsSeparation A Set.univ :=
        ⟨Set.union_univ A, fun p hp _ _ ↦ (hp.2 (Set.mem_univ p)).elim⟩
      have hA3 : (A ∩ Set.univ).encard ≤ 3 := by
        rw [Set.inter_univ]
        have h1 : A = (K.toFinset : Set V) := by ext u; simp [A]
        rw [h1, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hCH.2.1, hK3]
        norm_num
      have hemp := h4 A Set.univ hsepA (fun _ hu ↦ hu) hA3
      have hv0_mem : v₀ ∈ Set.univ \ A := ⟨Set.mem_univ v₀, hv₀⟩
      rw [hemp] at hv0_mem
      exact hv0_mem.elim
    -- Case 4: a nontrivial 4-separation `(A, B)` with `K ⊆ A`, `A \ B ≠ ∅`, `2 ≤ |B \ A|`.
    by_cases hcase4 : ∃ A B : Set V, H.IsSeparation A B ∧ (∀ u ∈ K, u ∈ A) ∧
        (A \ B).Nonempty ∧ (A ∩ B).encard ≤ 4 ∧ 2 ≤ (B \ A).encard
    · let P : ℕ → Prop := fun k ↦
        ∃ A B : Set V, H.IsSeparation A B ∧ (∀ u ∈ K, u ∈ A) ∧
          (A \ B).Nonempty ∧ (A ∩ B).encard ≤ 4 ∧ 2 ≤ (B \ A).encard ∧ (B \ A).ncard = k
      have hP_ex : ∃ k : ℕ, P k := by
        obtain ⟨A, B, hsep, hKA, hne, h4AB, h2BA⟩ := hcase4
        exact ⟨(B \ A).ncard, A, B, hsep, hKA, hne, h4AB, h2BA, rfl⟩
      obtain ⟨A, B, hsep, hKA, hAB_ne, hAB4, hBA2, hBA_nc⟩ := Nat.find_spec hP_ex
      have hcard4 : (A ∩ B).encard = 4 := by
        apply le_antisymm hAB4
        refine encard_ge_succ_of_not_le fun h3 ↦ ?_
        have hemp := h4 A B hsep hKA h3
        rw [hemp, Set.encard_empty] at hBA2
        exact absurd hBA2 (by decide)
      have hminimal : ∀ A' B' : Set V, H.IsSeparation A' B' → (∀ u ∈ K, u ∈ A') →
          (A' \ B').Nonempty → (A' ∩ B').encard ≤ 4 → 2 ≤ (B' \ A').encard →
          (B \ A).encard ≤ (B' \ A').encard := by
        intro A' B' hsep' hKA' hne' h4' h2'
        have hle_nc : (B \ A).ncard ≤ (B' \ A').ncard := by
          rw [hBA_nc]
          exact Nat.find_min' hP_ex ⟨A', B', hsep', hKA', hne', h4', h2', rfl⟩
        rw [← (Set.toFinite (B \ A)).cast_ncard_eq, ← (Set.toFinite (B' \ A')).cast_ncard_eq]
        exact_mod_cast hle_nc
      obtain ⟨w₁, w₂, w₃, w₄, hw1, hw2, hw3, hw4, h12, h13, h14, h23, h24, h34, hAB_eq,
        _, ⟨hconnB, hCB, hncB, hwB, _⟩, ⟨hconnA, hCA', hncA, hwA⟩,
        ⟨x₁, x₂, hx₁, hx₂, hx12⟩⟩ :=
        fourSep_wheel_decomp hconnH hCH hncH h4 A B hsep hKA hAB_ne hcard4 hBA2 hminimal
      obtain ⟨a₀, ha₀⟩ := hAB_ne
      have hlt_B : Fintype.card B < n := hcard ▸ card_subtype_lt_of_not_mem ha₀.2
      have hlt_A : Fintype.card (Option A) < n :=
        hcard ▸ card_option_subtype_lt_of_two_not_mem hx₁.2 hx₂.2 hx12
      obtain ⟨D_A, _, _, M_A, hP_A, hS_A, hG_A, hF_A⟩ :=
        ih (Fintype.card (Option A)) hlt_A rfl _ _ hconnA hCA' hncA hwA
      obtain ⟨D_B, _, _, M_B, hP_B, hS_B, hG_B, hF_B⟩ :=
        ih (Fintype.card B) hlt_B rfl _ _ hconnB hCB hncB hwB
      exact exists_map_of_fourSepWheel hCH hdeg4 hsep hKA hw1 hw2 hw3 hw4
        h12 h13 h14 h23 h24 h34 hAB_eq M_A M_B hP_A hS_A (hG_A.symm ▸ hconnA) hG_A hF_A
        (hG_A.symm ▸ hwA) hP_B hS_B (hG_B.symm ▸ hconnB) hG_B hF_B
    -- Case 5: no nontrivial 4-separation; contract a boundary edge `x–v` (`x ∈ K`, `v ∉ K`).
    have hno4 : ∀ A B : Set V, H.IsSeparation A B → (∀ u ∈ K, u ∈ A) → (A \ B).Nonempty →
        (A ∩ B).encard ≤ 4 → (B \ A).encard ≤ 1 := by
      intro A B hsep hKA hne h4AB
      by_contra hnot
      exact hcase4 ⟨A, B, hsep, hKA, hne, h4AB, encard_ge_succ_of_not_le hnot⟩
    have hc₀_mem : K.get ⟨0, by omega⟩ ∈ K := List.get_mem K ⟨0, by omega⟩
    obtain ⟨x, v, hxK, hvK, hxv⟩ :=
      exists_boundary_edge_of_walk (hconnH v₀ (K.get ⟨0, by omega⟩)).some hv₀ hc₀_mem
    obtain ⟨ix, hix⟩ := List.mem_iff_get.mp hxK
    let r : ℕ := ix.1
    let Kr : List V := K.rotate r
    have hKr_len : Kr.length = K.length := List.length_rotate K r
    have h4Kr : 4 ≤ Kr.length := by omega
    have hKr0 : Kr.get ⟨0, by omega⟩ = x := by
      simp only [Kr, r, List.get_eq_getElem, List.getElem_rotate, Nat.zero_add,
        Nat.mod_eq_of_lt ix.2]
      simpa [List.get_eq_getElem] using hix
    have hKr_mem : ∀ u, u ∈ Kr ↔ u ∈ K := fun _ ↦ List.mem_rotate
    have hKr_cyc : H.HasCycle Kr := hCH.rotate r
    have hKr_nc : H.NoCrossCycle Kr := hncH.rotate r
    have hKr_4 : H.InternalFourConn Kr := h4.rotate r
    have hdeg4_r : ∀ u : V, u ∉ Kr → 4 ≤ (H.neighborSet u).encard := fun u hu ↦
      hdeg4 u (fun h ↦ hu ((hKr_mem u).mpr h))
    have hno4_r : ∀ A B : Set V, H.IsSeparation A B → (∀ u ∈ Kr, u ∈ A) → (A \ B).Nonempty →
        (A ∩ B).encard ≤ 4 → (B \ A).encard ≤ 1 := fun A B hsep hKA hne h4AB ↦
      hno4 A B hsep (fun u hu ↦ hKA u ((hKr_mem u).mpr hu)) hne h4AB
    have hxKr : x ∈ Kr := (hKr_mem x).mpr hxK
    have hvKr : v ∉ Kr := fun h ↦ hvK ((hKr_mem v).mp h)
    obtain ⟨hconn', hC', hnc', hw'⟩ :=
      contractBoundaryEdge_preserves hconnH hKr_cyc h4Kr hKr_nc hKr_4 hno4_r hxKr hvKr hxv
    let V' := {u : V // u ≠ v}
    have hlt : Fintype.card V' < n :=
      hcard ▸ card_subtype_lt_of_not_mem (p := fun u : V ↦ u ≠ v) (fun h ↦ h rfl)
    obtain ⟨D', _, _, M', hP', hS', hG', hF'⟩ :=
      ih (Fintype.card V') hlt rfl _ _ hconn' hC' hnc' hw'
    obtain ⟨D, _, _, M, hP, hS, hG, hF_r⟩ :=
      exists_map_of_contractBoundary hKr_cyc h4Kr hKr_nc hKr_4 hdeg4_r hno4_r hKr0 hvKr hxv
        M' hP' hS' (hG'.symm ▸ hconn') hG' hF'
    exact ⟨D, inferInstance, inferInstance, M, hP, hS, hG,
      hasFaceCycle_of_rotate (by omega) r hF_r⟩

/-! ### Section 3: Four-Terminal Non-Crossing Wagner Planarity Criterion -/

/-- **Four-Terminal Planarity Criterion**: if a finite simple graph `H` has four distinct
terminals `w₁, w₂, w₃, w₄` with no pair of vertex-disjoint paths joining `w₁–w₃` and `w₂–w₄`,
and no `≤ 3`-separation placing `{w₁, w₂, w₃, w₄}` on side `A` with at least two vertices in
`B \ A`, then `H` is Wagner-planar. -/
theorem isWagnerPlanar_of_no_twoDisjointPaths
    {U : Type u} [Finite U] (H : SimpleGraph U) (w₁ w₂ w₃ w₄ : U)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (hnocross : ¬ ∃ (p₁ : H.Walk w₁ w₃) (p₂ : H.Walk w₂ w₄),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support)
    (hno3 : ∀ A B : Set U, H.IsSeparation A B →
      w₁ ∈ A → w₂ ∈ A → w₃ ∈ A → w₄ ∈ A →
      (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton) :
    H.IsWagnerPlanar := by
  classical
  obtain ⟨W, G, C, hconn, hC, hnc, hw, hback⟩ :=
    reduce_to_connected_fourCycle H w₁ w₂ w₃ w₄ h12 h13 h14 h23 h24 h34 hnocross hno3
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨D, _, _, M, hP, _, hG, _⟩ := exists_planar_map_of_noCrossCycle G C hconn hC hnc hw
  exact hback (hG ▸ M.isWagnerPlanar_of_isPlanar hP)

end SimpleGraph
