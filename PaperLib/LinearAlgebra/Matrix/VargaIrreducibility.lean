module

public import PaperLib.LinearAlgebra.Matrix.BlockReducibility

/-!
# Varga's Irreducibility Theorem and Bipartite Saddle-Point Connectivity

This module proves Varga's characterization of cogredient irreducibility via positive-length
directed paths (`Relation.TransGen`) in all dimensions and develops connectivity-to-irreducibility
equivalences for symmetric saddle-point block matrices `fromBlocks D₁ Bᵀ B D₂` via `TauCeti`'s
bipartite `Matrix.supportGraph`:

1. **Varga's strong-connectivity theorem**:
   - `Matrix.forall_transGen_nonzeroSupportDigraph_iff_isStronglyConnected`: on any nontrivial
     index type, universal positive-length reachability in `M.nonzeroSupportDigraph` coincides with
     `Digraph.IsStronglyConnected`.
   - `Matrix.isCogredientIrreducible_iff_forall_transGen` and
     `Matrix.isCogredientReducible_iff_not_forall_transGen`: for every finite matrix `M` over any
     zeroed type `[Zero R]` (handling empty, `1 × 1`, and `2 ≤ card ι` uniformly), `M` is
     cogredient irreducible iff `Relation.TransGen M.nonzeroSupportDigraph.Adj i j` holds for all
     `i, j`.
   - `Matrix.isCogredientIrreducible_iff_isStronglyConnected_of_two_le`: bridges the
     all-dimension `TransGen` theorem with `BlockReducibility.lean`'s `2 ≤ Fintype.card ι`
     characterization `isCogredientIrreducible_iff_isStronglyConnected_nonzeroSupportDigraph`.
2. **Bipartite support-graph connectivity and saddle-point irreducibility**:
   - `Matrix.forall_transGen_nonzeroSupportDigraph_fromBlocks_of_supportGraph_connected`,
     `Matrix.isCogredientIrreducible_fromBlocks_of_supportGraph_connected`, and
     `Matrix.isTwoSidedIrreducible_fromBlocks_of_supportGraph_connected`: whenever `B.supportGraph`
     is connected and diagonal blocks `D₁`, `D₂` have nonzero diagonal entries,
     `fromBlocks D₁ Bᵀ B D₂` is both cogredient and two-sided irreducible.
   - Diagonal-block equivalences and `D₁ = 1, D₂ = 1` specializations:
     `Matrix.isStronglyConnected_nonzeroSupportDigraph_fromBlocks_iff_preconnected_of_diag`,
     `Matrix.isStronglyConnected_fromBlocks_one_of_supportGraph_connected`,
     `Matrix.isCogredientIrreducible_fromBlocks_one_of_supportGraph_connected`,
     `Matrix.isTwoSidedIrreducible_fromBlocks_one_of_supportGraph_connected`,
     `Matrix.isCogredientIrreducible_fromBlocks_one_iff_connected`,
     `Matrix.isTwoSidedIrreducible_fromBlocks_one_iff_connected`, and converses for disconnected or
     multi-component bipartite support graphs
     (`Matrix.isCogredientReducible_fromBlocks_one_of_not_preconnected`,
     `Matrix.isTwoSidedReducible_fromBlocks_one_of_not_preconnected`,
     `Matrix.isCogredientReducible_fromBlocks_one_of_nontrivial_connectedComponent`,
     `Matrix.isTwoSidedReducible_fromBlocks_one_of_nontrivial_connectedComponent`).
3. **Concrete `ℚ` witnesses**:
   - Connected `2 × 2` matrix `B = of [[1, 1], [1, 0]]` giving both cogredient and two-sided
     irreducibility of `fromBlocks 1 Bᵀ B 1` (`Matrix.fromBlocks_one_fin_two_connected_witness`).
   - Disconnected `2 × 2` identity `B = 1` giving reducibility of `fromBlocks 1 Bᵀ B 1`
     (`Matrix.fromBlocks_one_fin_two_disconnected_witness`).
   - `2 × 2` swap matrix satisfying universal `TransGen` and cogredient irreducibility yet failing
     two-sided irreducibility (`Matrix.swap_fin_two_transGen_not_isTwoSidedIrreducible_witness`),
     plus a `1 × 1` nonzero `TransGen` witness (`Matrix.card_one_nonzero_transGen_witness`).

## Main declarations

- **Varga's Theorem**: `Matrix.forall_transGen_nonzeroSupportDigraph_iff_isStronglyConnected`,
  `Matrix.isCogredientIrreducible_iff_forall_transGen`,
  `Matrix.isCogredientReducible_iff_not_forall_transGen`,
  `Matrix.isCogredientIrreducible_iff_isStronglyConnected_of_two_le`.
- **Bipartite saddle-point irreducibility**:
  `Matrix.forall_transGen_nonzeroSupportDigraph_fromBlocks_of_supportGraph_connected`,
  `Matrix.isCogredientIrreducible_fromBlocks_of_supportGraph_connected`,
  `Matrix.isTwoSidedIrreducible_fromBlocks_of_supportGraph_connected`,
  `Matrix.isStronglyConnected_nonzeroSupportDigraph_fromBlocks_iff_preconnected_of_diag`,
  `Matrix.isCogredientIrreducible_fromBlocks_iff_connected_of_diag`,
  `Matrix.isTwoSidedIrreducible_fromBlocks_iff_connected_of_diag`,
  `Matrix.isStronglyConnected_fromBlocks_one_of_supportGraph_connected`,
  `Matrix.isStronglyConnected_fromBlocks_one_iff_preconnected`,
  `Matrix.isStronglyConnected_fromBlocks_one_iff_connected`,
  `Matrix.isCogredientIrreducible_fromBlocks_one_of_supportGraph_connected`,
  `Matrix.isTwoSidedIrreducible_fromBlocks_one_of_supportGraph_connected`,
  `Matrix.isCogredientIrreducible_fromBlocks_one_iff_connected`,
  `Matrix.isCogredientReducible_fromBlocks_one_iff_not_connected`,
  `Matrix.isTwoSidedIrreducible_fromBlocks_one_iff_connected`,
  `Matrix.isTwoSidedReducible_fromBlocks_one_iff_not_connected`,
  `Matrix.isCogredientReducible_fromBlocks_one_of_not_preconnected`,
  `Matrix.isTwoSidedReducible_fromBlocks_one_of_not_preconnected`,
  `Matrix.isCogredientReducible_fromBlocks_one_of_nontrivial_connectedComponent`,
  `Matrix.isTwoSidedReducible_fromBlocks_one_of_nontrivial_connectedComponent`.
- **Concrete witnesses**: `Matrix.card_one_nonzero_transGen_witness`,
  `Matrix.fromBlocks_one_fin_two_connected_witness`,
  `Matrix.fromBlocks_one_fin_two_disconnected_witness`,
  `Matrix.swap_fin_two_transGen_not_isTwoSidedIrreducible_witness`.
-/

public section

namespace Matrix

/-! ### 1. Varga's strong-connectivity characterization of cogredient irreducibility -/

section Varga

private lemma transGen_subsingleton_iff {V : Type*} [Subsingleton V] {r : V → V → Prop}
    (u v : V) : Relation.TransGen r u v ↔ r u v :=
  ⟨fun h ↦ by induction h with
    | single hadj => exact hadj
    | @tail b _ _ hbc _ => exact Subsingleton.elim u b ▸ hbc,
  Relation.TransGen.single⟩

/-- On any nontrivial index type, universal positive-length reachability in
`M.nonzeroSupportDigraph` is equivalent to reflexive-transitive strong connectivity
(`IsStronglyConnected`). -/
theorem forall_transGen_nonzeroSupportDigraph_iff_isStronglyConnected
    {ι R : Type*} [Nontrivial ι] [Zero R] (M : Matrix ι ι R) :
    (∀ i j : ι, Relation.TransGen M.nonzeroSupportDigraph.Adj i j) ↔
      M.nonzeroSupportDigraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  refine ⟨fun h i j ↦ (h i j).to_reflTransGen, fun h i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    have hik : Relation.TransGen M.nonzeroSupportDigraph.Adj i k :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (h i k)).resolve_left hki
    have hki' : Relation.TransGen M.nonzeroSupportDigraph.Adj k i :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (h k i)).resolve_left hki.symm
    exact hik.trans hki'
  · exact (Relation.reflTransGen_iff_eq_or_transGen.mp (h i j)).resolve_left (Ne.symm hij)

section FintypeCard

variable {ι R : Type*} [Fintype ι] [Zero R]

/-- **Varga's irreducibility theorem (all dimensions)**: a finite square matrix `M` over any type
with `0` is cogredient irreducible if and only if every ordered pair of indices `(i, j)` is linked
by a positive-length directed walk in `M.nonzeroSupportDigraph`. -/
theorem isCogredientIrreducible_iff_forall_transGen (M : Matrix ι ι R) :
    M.IsCogredientIrreducible ↔ ∀ i j : ι, Relation.TransGen M.nonzeroSupportDigraph.Adj i j := by
  rcases Nat.lt_trichotomy (Fintype.card ι) 1 with h0 | h1 | h2
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.lt_one_iff.mp h0)
    exact iff_of_true (isCogredientIrreducible_of_isEmpty M) fun i ↦ isEmptyElim i
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have hpos : 0 < Fintype.card ι := h1 ▸ Nat.one_pos
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
    rw [isCogredientIrreducible_iff, isCogredientReducible_card_eq_one_iff h1 M]
    constructor
    · intro hne i j
      rw [transGen_subsingleton_iff, nonzeroSupportDigraph_adj]
      intro hij
      apply hne
      ext a b
      rw [Subsingleton.elim a i, Subsingleton.elim b j, hij]
      rfl
    · intro h h0
      have hadj := (transGen_subsingleton_iff i₀ i₀).mp (h i₀ i₀)
      rw [nonzeroSupportDigraph_adj] at hadj
      exact hadj (congr_fun₂ h0 i₀ i₀)
  · have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp h2
    rw [isCogredientIrreducible_iff_isStronglyConnected_nonzeroSupportDigraph h2 M,
      forall_transGen_nonzeroSupportDigraph_iff_isStronglyConnected]

/-- A finite square matrix `M` is cogredient reducible if and only if some ordered pair of indices
lacks a positive-length directed walk in `M.nonzeroSupportDigraph`. -/
theorem isCogredientReducible_iff_not_forall_transGen (M : Matrix ι ι R) :
    M.IsCogredientReducible ↔ ¬ ∀ i j : ι, Relation.TransGen M.nonzeroSupportDigraph.Adj i j := by
  rw [← isCogredientIrreducible_iff_forall_transGen M, isCogredientIrreducible_iff, not_not]

/-- For `2 ≤ Fintype.card ι`, cogredient irreducibility is equivalent to strong connectivity of
`M.nonzeroSupportDigraph`. -/
theorem isCogredientIrreducible_iff_isStronglyConnected_of_two_le
    (hcard : 2 ≤ Fintype.card ι) (M : Matrix ι ι R) :
    M.IsCogredientIrreducible ↔ M.nonzeroSupportDigraph.IsStronglyConnected :=
  isCogredientIrreducible_iff_isStronglyConnected_nonzeroSupportDigraph hcard M

end FintypeCard

end Varga

/-! ### 2. Bipartite support-graph connectivity and saddle-point irreducibility -/

section BipartiteSaddle

private lemma fromBlocks_diag_ne_zero {m n R : Type*} [Zero R]
    {D₁ : Matrix n n R} {D₂ : Matrix m m R} (B₁₂ : Matrix n m R) (B₂₁ : Matrix m n R)
    (hD₁ : ∀ j, D₁ j j ≠ 0) (hD₂ : ∀ i, D₂ i i ≠ 0) (u : n ⊕ m) :
    fromBlocks D₁ B₁₂ B₂₁ D₂ u u ≠ 0 := by
  rcases u with j | i
  · simpa using hD₁ j
  · simpa using hD₂ i

section GeneralBlocks

variable {m n R : Type*} [Zero R]

/-- If `B.supportGraph` is connected and the diagonal entries of `D₁` and `D₂` are all nonzero,
then every pair `(u, v)` in `n ⊕ m` admits a positive-length directed walk in
`(fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph`. -/
theorem forall_transGen_nonzeroSupportDigraph_fromBlocks_of_supportGraph_connected
    {B : Matrix m n R} (hB : B.supportGraph.Connected)
    {D₁ : Matrix n n R} {D₂ : Matrix m m R}
    (hD₁ : ∀ j, D₁ j j ≠ 0) (hD₂ : ∀ i, D₂ i i ≠ 0) :
    ∀ u v : n ⊕ m, Relation.TransGen (fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph.Adj u v := by
  have hsc :=
    isStronglyConnected_nonzeroSupportDigraph_fromBlocks_of_preconnected hB.preconnected D₁ D₂
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hsc
  intro u v
  refine Relation.TransGen.head' ?_ (hsc u v)
  rcases u with j | i
  · exact (nonzeroSupportDigraph_fromBlocks_inl_inl D₁ Bᵀ B D₂ j j).mpr (hD₁ j)
  · exact (nonzeroSupportDigraph_fromBlocks_inr_inr D₁ Bᵀ B D₂ i i).mpr (hD₂ i)

/-- When `D₁` and `D₂` are diagonal matrices (vanishing off the diagonal), strong connectivity of
`(fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph` is equivalent to preconnectivity of
`B.supportGraph`. -/
theorem isStronglyConnected_nonzeroSupportDigraph_fromBlocks_iff_preconnected_of_diag
    {B : Matrix m n R} {D₁ : Matrix n n R} {D₂ : Matrix m m R}
    (hD₁ : ∀ j₁ j₂, j₁ ≠ j₂ → D₁ j₁ j₂ = 0)
    (hD₂ : ∀ i₁ i₂, i₁ ≠ i₂ → D₂ i₁ i₂ = 0) :
    (fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph.IsStronglyConnected ↔
      B.supportGraph.Preconnected := by
  refine ⟨fun hsc ↦ ?_, fun hB ↦
    isStronglyConnected_nonzeroSupportDigraph_fromBlocks_of_preconnected hB D₁ D₂⟩
  let e : m ⊕ n ≃ n ⊕ m := Equiv.sumComm m n
  have hstep : (fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph.Adj ≤
      Relation.ReflTransGen (B.supportGraph.toDigraph.mapEquiv e).Adj := by
    intro u v huv
    by_cases heq : u = v
    · subst heq; exact .refl
    · refine .single ?_
      rcases u with j₁ | i₁ <;> rcases v with j₂ | i₂
      · exfalso
        have hne : j₁ ≠ j₂ := fun h ↦ heq (congrArg Sum.inl h)
        exact ((nonzeroSupportDigraph_fromBlocks_inl_inl D₁ Bᵀ B D₂ j₁ j₂).mp huv) (hD₁ j₁ j₂ hne)
      · rw [Digraph.mapEquiv_adj, SimpleGraph.toDigraph_adj]
        exact (supportGraph_adj_inr_inl_iff_nonzeroSupportDigraph_fromBlocks D₁ B D₂ j₁ i₂).mpr huv
      · rw [Digraph.mapEquiv_adj, SimpleGraph.toDigraph_adj]
        exact (supportGraph_adj_inl_inr_iff_nonzeroSupportDigraph_fromBlocks D₁ B D₂ i₁ j₂).mpr huv
      · exfalso
        have hne : i₁ ≠ i₂ := fun h ↦ heq (congrArg Sum.inr h)
        exact ((nonzeroSupportDigraph_fromBlocks_inr_inr D₁ Bᵀ B D₂ i₁ i₂).mp huv) (hD₂ i₁ i₂ hne)
  have hmap : (B.supportGraph.toDigraph.mapEquiv e).IsStronglyConnected := by
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hsc ⊢
    exact fun u v ↦ Relation.reflTransGen_closed hstep u v (hsc u v)
  rw [Digraph.isStronglyConnected_mapEquiv_iff] at hmap
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hmap
  intro u v
  exact (B.supportGraph.reachable_iff_reflTransGen u v).mpr (hmap u v)

end GeneralBlocks

section FiniteGeneralBlocks

variable {m n R : Type*} [Fintype m] [Fintype n] [Zero R]

/-- **Bipartite support connectivity implies cogredient saddle-point irreducibility**: if
`B.supportGraph` is connected and `D₁`, `D₂` have nonzero diagonal entries, then
`fromBlocks D₁ Bᵀ B D₂` is cogredient irreducible. -/
theorem isCogredientIrreducible_fromBlocks_of_supportGraph_connected
    {B : Matrix m n R} (hB : B.supportGraph.Connected)
    {D₁ : Matrix n n R} {D₂ : Matrix m m R}
    (hD₁ : ∀ j, D₁ j j ≠ 0) (hD₂ : ∀ i, D₂ i i ≠ 0) :
    (fromBlocks D₁ Bᵀ B D₂).IsCogredientIrreducible :=
  (isCogredientIrreducible_iff_forall_transGen (fromBlocks D₁ Bᵀ B D₂)).mpr
    (forall_transGen_nonzeroSupportDigraph_fromBlocks_of_supportGraph_connected hB hD₁ hD₂)

/-- **Bipartite support connectivity implies two-sided saddle-point irreducibility**: if
`B.supportGraph` is connected and `D₁`, `D₂` have nonzero diagonal entries, then
`fromBlocks D₁ Bᵀ B D₂` is two-sided irreducible. -/
theorem isTwoSidedIrreducible_fromBlocks_of_supportGraph_connected
    {B : Matrix m n R} (hB : B.supportGraph.Connected)
    {D₁ : Matrix n n R} {D₂ : Matrix m m R}
    (hD₁ : ∀ j, D₁ j j ≠ 0) (hD₂ : ∀ i, D₂ i i ≠ 0) :
    (fromBlocks D₁ Bᵀ B D₂).IsTwoSidedIrreducible :=
  (isTwoSidedIrreducible_iff_isCogredientIrreducible_of_diag_ne_zero
    (fromBlocks_diag_ne_zero Bᵀ B hD₁ hD₂)).mpr
    (isCogredientIrreducible_fromBlocks_of_supportGraph_connected hB hD₁ hD₂)

/-- For diagonal blocks `D₁`, `D₂` with nonzero diagonal entries on a nonempty finite sum
`m ⊕ n`, `fromBlocks D₁ Bᵀ B D₂` is cogredient irreducible iff `B.supportGraph` is connected. -/
theorem isCogredientIrreducible_fromBlocks_iff_connected_of_diag [Nonempty (m ⊕ n)]
    {B : Matrix m n R} {D₁ : Matrix n n R} {D₂ : Matrix m m R}
    (hD₁_diag : ∀ j, D₁ j j ≠ 0) (hD₂_diag : ∀ i, D₂ i i ≠ 0)
    (hD₁_off : ∀ j₁ j₂, j₁ ≠ j₂ → D₁ j₁ j₂ = 0)
    (hD₂_off : ∀ i₁ i₂, i₁ ≠ i₂ → D₂ i₁ i₂ = 0) :
    (fromBlocks D₁ Bᵀ B D₂).IsCogredientIrreducible ↔ B.supportGraph.Connected := by
  refine ⟨fun hirr ↦ ?_, fun hB ↦
    isCogredientIrreducible_fromBlocks_of_supportGraph_connected hB hD₁_diag hD₂_diag⟩
  refine ⟨fun u v ↦ ?_⟩
  rcases Nat.lt_or_ge (Fintype.card (n ⊕ m)) 2 with hlt | htwo
  · have hsub_nm : Subsingleton (n ⊕ m) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsub_mn : Subsingleton (m ⊕ n) := (Equiv.sumComm m n).subsingleton
    rw [Subsingleton.elim u v]
  · rw [isCogredientIrreducible_iff_isStronglyConnected_of_two_le htwo,
      isStronglyConnected_nonzeroSupportDigraph_fromBlocks_iff_preconnected_of_diag
        hD₁_off hD₂_off] at hirr
    exact hirr u v

/-- For diagonal blocks `D₁`, `D₂` with nonzero diagonal entries on a nonempty finite sum
`m ⊕ n`, `fromBlocks D₁ Bᵀ B D₂` is two-sided irreducible iff `B.supportGraph` is connected. -/
theorem isTwoSidedIrreducible_fromBlocks_iff_connected_of_diag [Nonempty (m ⊕ n)]
    {B : Matrix m n R} {D₁ : Matrix n n R} {D₂ : Matrix m m R}
    (hD₁_diag : ∀ j, D₁ j j ≠ 0) (hD₂_diag : ∀ i, D₂ i i ≠ 0)
    (hD₁_off : ∀ j₁ j₂, j₁ ≠ j₂ → D₁ j₁ j₂ = 0)
    (hD₂_off : ∀ i₁ i₂, i₁ ≠ i₂ → D₂ i₁ i₂ = 0) :
    (fromBlocks D₁ Bᵀ B D₂).IsTwoSidedIrreducible ↔ B.supportGraph.Connected := by
  rw [isTwoSidedIrreducible_iff_isCogredientIrreducible_of_diag_ne_zero
    (fromBlocks_diag_ne_zero Bᵀ B hD₁_diag hD₂_diag)]
  exact isCogredientIrreducible_fromBlocks_iff_connected_of_diag
    hD₁_diag hD₂_diag hD₁_off hD₂_off

end FiniteGeneralBlocks

section IdentityDiagonal

section Strong

variable {m n R : Type*} [DecidableEq m] [DecidableEq n] [NonAssocSemiring R]

/-- If `B.supportGraph` is connected, then `(fromBlocks 1 Bᵀ B 1).nonzeroSupportDigraph` is
strongly connected. -/
theorem isStronglyConnected_fromBlocks_one_of_supportGraph_connected
    {B : Matrix m n R} (hB : B.supportGraph.Connected) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B
      (1 : Matrix m m R)).nonzeroSupportDigraph.IsStronglyConnected :=
  isStronglyConnected_nonzeroSupportDigraph_fromBlocks_of_preconnected hB.preconnected 1 1

/-- `(fromBlocks 1 Bᵀ B 1).nonzeroSupportDigraph` is strongly connected if and only if
`B.supportGraph` is preconnected. -/
theorem isStronglyConnected_fromBlocks_one_iff_preconnected (B : Matrix m n R) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B
      (1 : Matrix m m R)).nonzeroSupportDigraph.IsStronglyConnected ↔
      B.supportGraph.Preconnected :=
  isStronglyConnected_nonzeroSupportDigraph_fromBlocks_iff_preconnected_of_diag
    (fun _ _ h ↦ one_apply_ne h) (fun _ _ h ↦ one_apply_ne h)

/-- On a nonempty sum `m ⊕ n`, `(fromBlocks 1 Bᵀ B 1).nonzeroSupportDigraph` is strongly connected
if and only if `B.supportGraph` is connected. -/
theorem isStronglyConnected_fromBlocks_one_iff_connected [Nonempty (m ⊕ n)] (B : Matrix m n R) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B
      (1 : Matrix m m R)).nonzeroSupportDigraph.IsStronglyConnected ↔
      B.supportGraph.Connected := by
  rw [isStronglyConnected_fromBlocks_one_iff_preconnected, SimpleGraph.connected_iff]
  exact ⟨fun h ↦ ⟨h, ‹_›⟩, And.left⟩

end Strong

section FiniteIdentity

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable [NonAssocSemiring R] [Nontrivial R]

/-- If `B.supportGraph` is connected, then `fromBlocks 1 Bᵀ B 1` is cogredient irreducible. -/
theorem isCogredientIrreducible_fromBlocks_one_of_supportGraph_connected
    {B : Matrix m n R} (hB : B.supportGraph.Connected) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsCogredientIrreducible :=
  isCogredientIrreducible_fromBlocks_of_supportGraph_connected hB
    (fun j ↦ by simp) (fun i ↦ by simp)

/-- If `B.supportGraph` is connected, then `fromBlocks 1 Bᵀ B 1` is two-sided irreducible. -/
theorem isTwoSidedIrreducible_fromBlocks_one_of_supportGraph_connected
    {B : Matrix m n R} (hB : B.supportGraph.Connected) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsTwoSidedIrreducible :=
  isTwoSidedIrreducible_fromBlocks_of_supportGraph_connected hB
    (fun j ↦ by simp) (fun i ↦ by simp)

/-- On a nonempty finite sum `m ⊕ n`, `fromBlocks 1 Bᵀ B 1` is cogredient irreducible if and only
if `B.supportGraph` is connected. -/
theorem isCogredientIrreducible_fromBlocks_one_iff_connected [Nonempty (m ⊕ n)]
    (B : Matrix m n R) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsCogredientIrreducible ↔
      B.supportGraph.Connected :=
  isCogredientIrreducible_fromBlocks_iff_connected_of_diag
    (fun j ↦ by simp) (fun i ↦ by simp)
    (fun _ _ h ↦ one_apply_ne h) (fun _ _ h ↦ one_apply_ne h)

/-- On a nonempty finite sum `m ⊕ n`, `fromBlocks 1 Bᵀ B 1` is cogredient reducible if and only if
`B.supportGraph` is disconnected. -/
theorem isCogredientReducible_fromBlocks_one_iff_not_connected [Nonempty (m ⊕ n)]
    (B : Matrix m n R) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsCogredientReducible ↔
      ¬ B.supportGraph.Connected := by
  rw [← not_not (a := (fromBlocks 1 Bᵀ B 1).IsCogredientReducible), ← isCogredientIrreducible_iff,
    isCogredientIrreducible_fromBlocks_one_iff_connected]

/-- On a nonempty finite sum `m ⊕ n`, `fromBlocks 1 Bᵀ B 1` is two-sided irreducible if and only if
`B.supportGraph` is connected. -/
theorem isTwoSidedIrreducible_fromBlocks_one_iff_connected [Nonempty (m ⊕ n)]
    (B : Matrix m n R) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsTwoSidedIrreducible ↔
      B.supportGraph.Connected :=
  isTwoSidedIrreducible_fromBlocks_iff_connected_of_diag
    (fun j ↦ by simp) (fun i ↦ by simp)
    (fun _ _ h ↦ one_apply_ne h) (fun _ _ h ↦ one_apply_ne h)

/-- On a nonempty finite sum `m ⊕ n`, `fromBlocks 1 Bᵀ B 1` is two-sided reducible if and only if
`B.supportGraph` is disconnected. -/
theorem isTwoSidedReducible_fromBlocks_one_iff_not_connected [Nonempty (m ⊕ n)]
    (B : Matrix m n R) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsTwoSidedReducible ↔
      ¬ B.supportGraph.Connected := by
  rw [← not_not (a := (fromBlocks 1 Bᵀ B 1).IsTwoSidedReducible), ← isTwoSidedIrreducible_iff,
    isTwoSidedIrreducible_fromBlocks_one_iff_connected]

/-- If `B.supportGraph` is not preconnected, then `fromBlocks 1 Bᵀ B 1` is cogredient reducible. -/
theorem isCogredientReducible_fromBlocks_one_of_not_preconnected
    {B : Matrix m n R} (hB : ¬ B.supportGraph.Preconnected) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsCogredientReducible := by
  have hnot : ¬ ∀ u v : m ⊕ n, B.supportGraph.Reachable u v := hB
  push Not at hnot
  obtain ⟨u, _, _⟩ := hnot
  have hne : Nonempty (m ⊕ n) := ⟨u⟩
  exact (isCogredientReducible_fromBlocks_one_iff_not_connected B).mpr fun hc ↦ hB hc.preconnected

/-- If `B.supportGraph` is not preconnected, then `fromBlocks 1 Bᵀ B 1` is two-sided reducible. -/
theorem isTwoSidedReducible_fromBlocks_one_of_not_preconnected
    {B : Matrix m n R} (hB : ¬ B.supportGraph.Preconnected) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsTwoSidedReducible := by
  have hnot : ¬ ∀ u v : m ⊕ n, B.supportGraph.Reachable u v := hB
  push Not at hnot
  obtain ⟨u, _, _⟩ := hnot
  have hne : Nonempty (m ⊕ n) := ⟨u⟩
  exact (isTwoSidedReducible_fromBlocks_one_iff_not_connected B).mpr fun hc ↦ hB hc.preconnected

/-- If `B.supportGraph` has at least two connected components, then `fromBlocks 1 Bᵀ B 1` is
cogredient reducible. -/
theorem isCogredientReducible_fromBlocks_one_of_nontrivial_connectedComponent
    {B : Matrix m n R} (hcomp : Nontrivial B.supportGraph.ConnectedComponent) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsCogredientReducible := by
  refine isCogredientReducible_fromBlocks_one_of_not_preconnected ?_
  rw [← SimpleGraph.subsingleton_connectedComponent_iff]
  exact not_subsingleton_iff_nontrivial.mpr hcomp

/-- If `B.supportGraph` has at least two connected components, then `fromBlocks 1 Bᵀ B 1` is
two-sided reducible. -/
theorem isTwoSidedReducible_fromBlocks_one_of_nontrivial_connectedComponent
    {B : Matrix m n R} (hcomp : Nontrivial B.supportGraph.ConnectedComponent) :
    (fromBlocks (1 : Matrix n n R) Bᵀ B (1 : Matrix m m R)).IsTwoSidedReducible := by
  refine isTwoSidedReducible_fromBlocks_one_of_not_preconnected ?_
  rw [← SimpleGraph.subsingleton_connectedComponent_iff]
  exact not_subsingleton_iff_nontrivial.mpr hcomp

end FiniteIdentity

end IdentityDiagonal

end BipartiteSaddle

/-! ### 3. Concrete `ℚ` witnesses -/

section Witnesses

/-- `1 × 1` positive Varga witness over `ℚ`: a nonzero `1 × 1` matrix is cogredient irreducible
and has a positive-length self-loop `TransGen M.nonzeroSupportDigraph.Adj 0 0`. -/
theorem card_one_nonzero_transGen_witness :
    let M : Matrix (Fin 1) (Fin 1) ℚ := of fun _ _ ↦ 5
    M.IsCogredientIrreducible ∧
      ∀ i j : Fin 1, Relation.TransGen M.nonzeroSupportDigraph.Adj i j := by
  intro M
  have htg : ∀ i j : Fin 1, Relation.TransGen M.nonzeroSupportDigraph.Adj i j := fun i j ↦ by
    refine .single ?_
    rw [nonzeroSupportDigraph_adj]
    norm_num [M]
  exact ⟨(isCogredientIrreducible_iff_forall_transGen M).mpr htg, htg⟩

/-- Connected `2 × 2` bipartite witness over `ℚ`: for `B = of [[1, 1], [1, 0]]`, `B.supportGraph`
is connected, so `fromBlocks 1 Bᵀ B 1` is both cogredient and two-sided irreducible. -/
theorem fromBlocks_one_fin_two_connected_witness :
    let B : Matrix (Fin 2) (Fin 2) ℚ := of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
    B.supportGraph.Connected ∧
      (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) Bᵀ B 1).IsCogredientIrreducible ∧
      (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) Bᵀ B 1).IsTwoSidedIrreducible := by
  intro B
  have hconn : B.supportGraph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨.inl 0, fun v ↦ ?_⟩
    rcases v with i | j
    · fin_cases i
      · exact SimpleGraph.Reachable.refl (Sum.inl 0)
      · exact (SimpleGraph.Adj.reachable
            ((supportGraph_adj_inl_inr B 0 0).mpr (by norm_num [B]))).trans
          (SimpleGraph.Adj.reachable
            ((supportGraph_adj_inr_inl B 0 1).mpr (by norm_num [B])))
    · fin_cases j
      · exact SimpleGraph.Adj.reachable ((supportGraph_adj_inl_inr B 0 0).mpr (by norm_num [B]))
      · exact SimpleGraph.Adj.reachable ((supportGraph_adj_inl_inr B 0 1).mpr (by norm_num [B]))
  exact ⟨hconn,
    isCogredientIrreducible_fromBlocks_one_of_supportGraph_connected hconn,
    isTwoSidedIrreducible_fromBlocks_one_of_supportGraph_connected hconn⟩

/-- Disconnected `2 × 2` bipartite witness over `ℚ`: for `B = 1`, `B.supportGraph` is
disconnected and `fromBlocks 1 Bᵀ B 1` is both cogredient reducible and two-sided reducible. -/
theorem fromBlocks_one_fin_two_disconnected_witness :
    let B : Matrix (Fin 2) (Fin 2) ℚ := 1
    ¬ B.supportGraph.Connected ∧
      (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) Bᵀ B 1).IsCogredientReducible ∧
      (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) Bᵀ B 1).IsTwoSidedReducible := by
  intro B
  have hnot_pre : ¬ B.supportGraph.Preconnected := by
    intro hpre
    have hreach : B.supportGraph.Reachable (.inl 0) (.inl 1) := hpre (.inl 0) (.inl 1)
    obtain ⟨w⟩ := hreach
    have hinv : ∀ {u v : Fin 2 ⊕ Fin 2}, B.supportGraph.Walk u v →
        (u = .inl 0 ∨ u = .inr 0) → (v = .inl 0 ∨ v = .inr 0) := by
      intro u v p hp
      induction p with
      | nil => exact hp
      | @cons x y z hxy _ ih =>
        apply ih
        rcases x with i | j <;> rcases y with i' | j'
        · exact False.elim ((supportGraph_not_adj_inl_inl B i i') hxy)
        · have hij : B i j' ≠ 0 := (supportGraph_adj_inl_inr B i j').mp hxy
          have hi0 : i = 0 := by
            rcases hp with h | h
            · exact Sum.inl.inj h
            · exact False.elim (Sum.inl_ne_inr h)
          subst hi0
          fin_cases j'
          · exact .inr rfl
          · exfalso; apply hij; norm_num [B]
        · have hji : B i' j ≠ 0 := (supportGraph_adj_inr_inl B j i').mp hxy
          have hj0 : j = 0 := by
            rcases hp with h | h
            · exact False.elim (Sum.inr_ne_inl h)
            · exact Sum.inr.inj h
          subst hj0
          fin_cases i'
          · exact .inl rfl
          · exfalso; apply hji; norm_num [B]
        · exact False.elim ((supportGraph_not_adj_inr_inr B j j') hxy)
    rcases hinv w (.inl rfl) with h0 | h0
    · exact Fin.zero_ne_one (Sum.inl.inj h0).symm
    · exact Sum.inl_ne_inr h0
  exact ⟨fun hc ↦ hnot_pre hc.preconnected,
    isCogredientReducible_fromBlocks_one_of_not_preconnected hnot_pre,
    isTwoSidedReducible_fromBlocks_one_of_not_preconnected hnot_pre⟩

/-- Sharpness witness for nonzero diagonal entries: the `2 × 2` swap matrix `S` over `ℚ` admits
positive-length directed walks between all index pairs and is cogredient irreducible, yet is
two-sided reducible (`¬ S.IsTwoSidedIrreducible`). -/
theorem swap_fin_two_transGen_not_isTwoSidedIrreducible_witness :
    let S : Matrix (Fin 2) (Fin 2) ℚ := of fun i j ↦ if i = j then 0 else 1
    (∀ i j : Fin 2, Relation.TransGen S.nonzeroSupportDigraph.Adj i j) ∧
      S.IsCogredientIrreducible ∧ S.IsTwoSidedReducible := by
  intro S
  have h01 : S.nonzeroSupportDigraph.Adj 0 1 :=
    (nonzeroSupportDigraph_adj S 0 1).mpr (by norm_num [S])
  have h10 : S.nonzeroSupportDigraph.Adj 1 0 :=
    (nonzeroSupportDigraph_adj S 1 0).mpr (by norm_num [S])
  have htg : ∀ i j : Fin 2, Relation.TransGen S.nonzeroSupportDigraph.Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact (Relation.TransGen.single h01).tail h10
    · exact .single h01
    · exact .single h10
    · exact (Relation.TransGen.single h10).tail h01
  have hcog : S.IsCogredientIrreducible :=
    (isCogredientIrreducible_iff_forall_transGen S).mpr htg
  have htwo : S.IsTwoSidedReducible := by
    rw [isTwoSidedReducible_iff_exists_finset_pair]
    refine ⟨{0}, {0}, by decide, by decide, by decide, fun r hr c hc ↦ ?_⟩
    simp only [Finset.mem_singleton] at hr hc
    subst hr; subst hc
    norm_num [S]
  exact ⟨htg, hcog, htwo⟩

end Witnesses

end Matrix
