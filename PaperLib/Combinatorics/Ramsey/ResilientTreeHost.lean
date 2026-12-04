module

public import PaperLib.Combinatorics.GraphMinor.TreePartition
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.Ramsey.TreeExpanderEmbedding
import PaperLib.Combinatorics.Ramsey.BipartiteRamsey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-Resilient Universal Ramsey Hosts for Tree Blow-Ups

This module combines the expander and matching lemmas of
`PaperLib.Combinatorics.Ramsey.TreeExpanderEmbedding` with a multicolor blow-up Ramsey reduction
to construct linear-order, bounded-degree, vertex-resilient multicolor universal Ramsey host graphs
for strong products `strongProdComplete T w` (`T ⊠ K_w`) of bounded-degree trees `T` with cliques
`K_w`, proved entirely under standard Lean axioms.

## Main declarations

* `PaperLib.SimpleGraph.exists_monochromatic_blowup`: multicolor Ramsey blow-up reduction for
  bounded-degree graphs via greedy `2 * Δ + 1` edge-coloring and iterated multicolor bipartite
  Ramsey.
* `PaperLib.SimpleGraph.exists_resilient_ramsey_host_strongProdComplete`: vertex-resilient
  multicolor universal Ramsey host theorem for tree blow-ups `T ⊠ K_w`.

## References

* S. Berger, Y. Kohayakawa, G. S. Maesaka, T. Martins, W. Mendonça, G. O. Mota, and O. Parczyk,
  *The size-Ramsey number of powers of bounded degree trees*, J. London Math. Soc. (2) **103**
  (2021), no. 4, 1314–1332. DOI: `10.1112/jlms.12408`.
* N. Kamčev, A. Liebenau, D. R. Wood, and L. Yepremyan, *The size Ramsey number of graphs with
  bounded treewidth*, SIAM J. Discrete Math. **35** (2021), no. 1, 281–293.
  DOI: `10.1137/20M1313407`.
-/

namespace PaperLib.SimpleGraph

public section

/-! ### 1. Greedy Edge Coloring, Multicolor Bipartite Ramsey, and Blow-Up Reduction -/

private lemma edgeLabeling_get_symm {V K : Type*} {G : SimpleGraph V}
    (c : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    c.get u v h = c.get v u h.symm := by
  simp [SimpleGraph.EdgeLabeling.get, Sym2.eq_swap]

private def multiBipRamsey : ℕ → ℕ → ℕ
  | 0, b => b
  | 1, b => b
  | k + 2, b =>
      let r := multiBipRamsey (k + 1) b
      2 ^ r * (r - 1) + 1

private lemma le_multiBipRamsey (k b : ℕ) (hb : 1 ≤ b) : b ≤ multiBipRamsey k b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    cases k with
    | zero => exact le_rfl
    | succ k' =>
      dsimp only [multiBipRamsey]
      have hpow : 1 ≤ 2 ^ multiBipRamsey (k' + 1) b := Nat.one_le_pow _ _ (by omega)
      have h2 := Nat.mul_le_mul_right (multiBipRamsey (k' + 1) b - 1) hpow
      have hr : 1 ≤ multiBipRamsey (k' + 1) b := hb.trans ih
      omega

private lemma exists_multicolor_bipartite_monochromatic :
    ∀ (k : ℕ) (_hk : 1 ≤ k) {b : ℕ} (_hb : 1 ≤ b) {α β : Type*}
      (f : α → β → Fin k) {X : Finset α} {Y : Finset β},
      multiBipRamsey k b ≤ X.card → multiBipRamsey k b ≤ Y.card →
      ∃ A ⊆ X, ∃ B ⊆ Y, ∃ i : Fin k, A.card = b ∧ B.card = b ∧
        ∀ a ∈ A, ∀ c ∈ B, f a c = i := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _ b hb α β f X Y hX hY
      obtain ⟨A, hAX, hAc⟩ := Finset.exists_subset_card_eq hX
      obtain ⟨B, hBY, hBc⟩ := Finset.exists_subset_card_eq hY
      exact ⟨A, hAX, B, hBY, ⟨0, by omega⟩, hAc, hBc,
        fun a _ c _ ↦ Fin.ext (by omega)⟩
    | succ k' =>
      intro _ b hb α β f X Y hX hY
      let r := multiBipRamsey (k' + 1) b
      have hr : 1 ≤ r := hb.trans (le_multiBipRamsey (k' + 1) b hb)
      have hX' : 2 ^ r * (r - 1) + 1 ≤ X.card := hX
      have hY' : 2 ^ r * (r - 1) + 1 ≤ Y.card := hY
      obtain ⟨A₁, hA₁X, B₁, hB₁Y, hA₁c, hB₁c, hmono | hanti⟩ :=
        SimpleGraph.exists_complete_or_anticomplete_of_card_ge hr
          (fun a c ↦ f a c = (0 : Fin (k' + 2))) hX' hY'
      · have hbr : b ≤ r := le_multiBipRamsey (k' + 1) b hb
        obtain ⟨A, hAA₁, hAc⟩ := Finset.exists_subset_card_eq (hbr.trans_eq hA₁c.symm)
        obtain ⟨B, hBB₁, hBc⟩ := Finset.exists_subset_card_eq (hbr.trans_eq hB₁c.symm)
        exact ⟨A, hAA₁.trans hA₁X, B, hBB₁.trans hB₁Y, 0, hAc, hBc,
          fun a ha c hc ↦ hmono a (hAA₁ ha) c (hBB₁ hc)⟩
      · let f' : α → β → Fin (k' + 1) := fun a c ↦
          if h : f a c = 0 then ⟨0, Nat.succ_pos _⟩
          else ⟨(f a c).val - 1, by
            have hne : (f a c).val ≠ 0 := fun hv ↦ h (Fin.ext hv)
            have hlt := (f a c).isLt
            omega⟩
        obtain ⟨A, hAA₁, B, hBB₁, j, hAc, hBc, hcol⟩ :=
          ih (Nat.succ_pos _) hb f' (le_of_eq hA₁c.symm) (le_of_eq hB₁c.symm)
        refine ⟨A, hAA₁.trans hA₁X, B, hBB₁.trans hB₁Y, j.succ, hAc, hBc, fun a ha c hc ↦ ?_⟩
        have hne0 : f a c ≠ 0 := hanti a (hAA₁ ha) c (hBB₁ hc)
        have hfj : f' a c = j := hcol a ha c hc
        dsimp only [f'] at hfj
        simp only [hne0, ↓reduceDIte] at hfj
        have hval := congrArg Fin.val hfj
        dsimp only at hval
        have hpos : 1 ≤ (f a c).val := Nat.pos_of_ne_zero fun hv ↦ hne0 (Fin.ext hv)
        exact Fin.ext (by simp [Fin.val_succ]; omega)

private def iterBipRamsey (k : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | m + 1, b => multiBipRamsey k (iterBipRamsey k m b)

private lemma le_iterBipRamsey (k m b : ℕ) (hb : 1 ≤ b) : b ≤ iterBipRamsey k m b := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (le_multiBipRamsey k _ (hb.trans ih))

private lemma exists_proper_edge_coloring {V : Type*} [Finite V] (Δ : ℕ) :
    ∀ (m : ℕ) (H : SimpleGraph V),
      (∀ u : V, (H.neighborSet u).ncard ≤ Δ) →
      H.edgeSet.ncard = m →
      ∃ col : Sym2 V → Fin (2 * Δ + 1),
        ∀ u v w : V, H.Adj u v → H.Adj u w → v ≠ w → col s(u, v) ≠ col s(u, w) := by
  intro m
  induction m with
  | zero =>
    intro H _ hempty
    refine ⟨fun _ ↦ ⟨0, Nat.succ_pos _⟩, fun u v _ huv _ _ ↦ ?_⟩
    have hmem : s(u, v) ∈ H.edgeSet := huv
    have hne : H.edgeSet.Nonempty := ⟨s(u, v), hmem⟩
    have hpos : 0 < H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    omega
  | succ m ih =>
    intro H hdeg hm
    classical
    cases nonempty_fintype V
    have hne : H.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨e, he⟩ := hne
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    let H' : SimpleGraph V := H.deleteEdges {s(a, b)}
    have hH'_le : H' ≤ H := SimpleGraph.deleteEdges_le _
    have hdeg' : ∀ u : V, (H'.neighborSet u).ncard ≤ Δ := fun u ↦
      (Set.ncard_le_ncard (SimpleGraph.neighborSet_mono hH'_le u) (Set.toFinite _)).trans (hdeg u)
    have hedge' : H'.edgeSet = H.edgeSet \ {s(a, b)} := SimpleGraph.edgeSet_deleteEdges _
    have hcard' : H'.edgeSet.ncard = m := by
      rw [hedge', Set.ncard_sdiff_singleton_of_mem hab, hm]
      simp
    obtain ⟨col', hcol'⟩ := ih H' hdeg' hcard'
    let forbA : Finset (Fin (2 * Δ + 1)) :=
      (Finset.univ.filter (H'.Adj a)).image fun z ↦ col' s(a, z)
    let forbB : Finset (Fin (2 * Δ + 1)) :=
      (Finset.univ.filter (H'.Adj b)).image fun z ↦ col' s(b, z)
    have hforb_card : (forbA ∪ forbB).card < 2 * Δ + 1 := by
      have hA : forbA.card ≤ Δ := by
        calc forbA.card ≤ (Finset.univ.filter (H'.Adj a)).card := Finset.card_image_le
          _ = (H'.neighborSet a).ncard := by
              rw [← Set.ncard_coe_finset]; congr 1; ext z; simp
          _ ≤ Δ := hdeg' a
      have hB : forbB.card ≤ Δ := by
        calc forbB.card ≤ (Finset.univ.filter (H'.Adj b)).card := Finset.card_image_le
          _ = (H'.neighborSet b).ncard := by
              rw [← Set.ncard_coe_finset]; congr 1; ext z; simp
          _ ≤ Δ := hdeg' b
      calc (forbA ∪ forbB).card ≤ forbA.card + forbB.card := Finset.card_union_le _ _
        _ ≤ Δ + Δ := Nat.add_le_add hA hB
        _ < 2 * Δ + 1 := by omega
    have hcompl_ne : (Finset.univ \ (forbA ∪ forbB)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨c₀, hc₀⟩ := hcompl_ne
    have hc₀_not : c₀ ∉ forbA ∪ forbB := (Finset.mem_sdiff.mp hc₀).right
    refine ⟨fun e' ↦ if e' = s(a, b) then c₀ else col' e', fun u v w huv huw hvw ↦ ?_⟩
    by_cases h1 : s(u, v) = s(a, b) <;> by_cases h2 : s(u, w) = s(a, b)
    · exfalso
      have heq := h1.trans h2.symm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨-, rfl⟩ | ⟨huw_eq, -⟩
      · exact hvw rfl
      · exact absurd huw_eq (H.ne_of_adj huw)
    · simp only [h1, h2, ↓reduceIte]
      have huw' : H'.Adj u w := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨huw, by simp [h2]⟩
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro heq
        exact hc₀_not (Finset.mem_union_left forbB (Finset.mem_image.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw'⟩, heq.symm⟩))
      · intro heq
        exact hc₀_not (Finset.mem_union_right forbA (Finset.mem_image.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw'⟩, heq.symm⟩))
    · simp only [h1, h2, ↓reduceIte]
      have huv' : H'.Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, by simp [h1]⟩
      rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro heq
        exact hc₀_not (Finset.mem_union_left forbB (Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv'⟩, heq⟩))
      · intro heq
        exact hc₀_not (Finset.mem_union_right forbA (Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv'⟩, heq⟩))
    · simp only [h1, h2, ↓reduceIte]
      have huv' : H'.Adj u v := by rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, by simp [h1]⟩
      have huw' : H'.Adj u w := by rw [SimpleGraph.deleteEdges_adj]; exact ⟨huw, by simp [h2]⟩
      exact hcol' u v w huv' huw' hvw

private lemma shrink_matching_step {I U : Type*} [Finite I] {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    (M : I → Option I) (hM_sym : ∀ x y : I, M x = some y → M y = some x ∧ x ≠ y)
    (B : I → Finset U) (hB : ∀ x : I, multiBipRamsey k b ≤ (B x).card)
    (f : U → U → Fin k) (hfsym : ∀ u v : U, f u v = f v u) :
    ∃ (B' : I → Finset U) (cM : I → I → Fin k),
      (∀ x : I, B' x ⊆ B x) ∧
      (∀ x : I, b ≤ (B' x).card) ∧
      ∀ x y : I, M x = some y → ∀ u ∈ B' x, ∀ v ∈ B' y, f u v = cM x y := by
  classical
  cases nonempty_fintype I
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hpair : ∀ x y : I, ∃ (A' : Finset U) (B'' : Finset U) (i : Fin k),
      A' ⊆ B x ∧ B'' ⊆ B y ∧ A'.card = b ∧ B''.card = b ∧
      ∀ u ∈ A', ∀ v ∈ B'', f u v = i := fun x y ↦ by
    obtain ⟨A', hA', B'', hB'', i, hAc, hBc, hcol⟩ :=
      exists_multicolor_bipartite_monochromatic k hk hb f (hB x) (hB y)
    exact ⟨A', B'', i, hA', hB'', hAc, hBc, hcol⟩
  let fstSet : I → I → Finset U := fun x y ↦ Classical.choose (hpair x y)
  let sndSet : I → I → Finset U := fun x y ↦ Classical.choose (Classical.choose_spec (hpair x y))
  let pairCol : I → I → Fin k := fun x y ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hpair x y)))
  have hspec := fun x y ↦
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpair x y)))
  let B' : I → Finset U := fun x ↦
    match M x with
    | none => B x
    | some y => if (eI x).val < (eI y).val then fstSet x y else sndSet y x
  let cM : I → I → Fin k := fun x y ↦
    if (eI x).val < (eI y).val then pairCol x y else pairCol y x
  refine ⟨B', cM, ?_, ?_, ?_⟩
  · intro x
    dsimp only [B']
    cases hMx : M x with
    | none => exact Finset.Subset.refl _
    | some y =>
      dsimp only
      split_ifs
      · exact (hspec x y).left
      · exact (hspec y x).right.left
  · intro x
    dsimp only [B']
    cases hMx : M x with
    | none => exact (le_multiBipRamsey k b hb).trans (hB x)
    | some y =>
      dsimp only
      split_ifs
      · exact le_of_eq (hspec x y).right.right.left.symm
      · exact le_of_eq (hspec y x).right.right.right.left.symm
  · intro x y hMx u hu v hv
    have hMy : M y = some x := (hM_sym x y hMx).left
    have hne : x ≠ y := (hM_sym x y hMx).right
    have hne_val : (eI x).val ≠ (eI y).val := fun h ↦ hne (eI.injective (Fin.ext h))
    dsimp only [B'] at hu hv
    rw [hMx] at hu
    rw [hMy] at hv
    dsimp only [cM]
    by_cases hlt : (eI x).val < (eI y).val
    · have hnot : ¬ (eI y).val < (eI x).val := by omega
      simp only [hlt, hnot, ↓reduceIte] at hu hv ⊢
      exact (hspec x y).right.right.right.right u hu v hv
    · have hlt' : (eI y).val < (eI x).val := by omega
      simp only [hlt, hlt', ↓reduceIte] at hu hv ⊢
      rw [hfsym]
      exact (hspec y x).right.right.right.right v hv u hu

/-- **Multicolor Blow-Up Reduction**: for all `1 ≤ k`, `1 ≤ w`, and `Δ : ℕ`, there exists
`R₀ ≥ w` such that for any finite graph `H` of maximum degree at most `Δ`, any bags `V x` of size
at least `R₀`, and any symmetric `k`-coloring `f : U → U → Fin k`, there exist subsets `W x ⊆ V x`
of size `w` and colorings `cV`, `cE` making every bag `W x` a monochromatic `w`-clique and every
adjacent pair `(W x, W y)` a monochromatic complete bipartite graph. -/
theorem exists_monochromatic_blowup (k w Δ : ℕ) (hk : 1 ≤ k) (hw : 1 ≤ w) :
    ∃ R₀ : ℕ, w ≤ R₀ ∧
      ∀ {I U : Type*} [Fintype I] (H : SimpleGraph I),
        (∀ x : I, (H.neighborSet x).ncard ≤ Δ) →
        ∀ (V : I → Finset U), (∀ x : I, R₀ ≤ (V x).card) →
        ∀ (f : U → U → Fin k), (∀ u v : U, f u v = f v u) →
        ∃ (W : I → Finset U) (cV : I → Fin k) (cE : I → I → Fin k),
          (∀ x : I, W x ⊆ V x) ∧
          (∀ x : I, (W x).card = w) ∧
          (∀ x : I, ∀ u ∈ W x, ∀ v ∈ W x, u ≠ v → f u v = cV x) ∧
          (∀ x y : I, H.Adj x y → ∀ u ∈ W x, ∀ v ∈ W y, f u v = cE x y) := by
  let Rcl := SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ w)
  have hRcl_ge : w ≤ Rcl := by
    let c0 : (⊤ : SimpleGraph (Fin Rcl)).EdgeLabeling (Fin k) :=
      SimpleGraph.EdgeLabeling.mk (fun _ _ _ ↦ ⟨0, hk⟩) (fun _ _ _ ↦ rfl)
    obtain ⟨_, ⟨g⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp
      (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin k ↦ w)) c0
    simpa using Fintype.card_le_of_injective g g.injective
  have hRcl_pos : 1 ≤ Rcl := hw.trans hRcl_ge
  let R₀ := iterBipRamsey k (2 * Δ + 1) Rcl
  refine ⟨R₀, hRcl_ge.trans (le_iterBipRamsey k (2 * Δ + 1) Rcl hRcl_pos), ?_⟩
  intro I U _ H hdeg V hV f hfsym
  classical
  obtain ⟨ecol, hecol⟩ := exists_proper_edge_coloring Δ H.edgeSet.ncard H hdeg rfl
  have hiter : ∀ m : ℕ, m ≤ 2 * Δ + 1 →
      ∃ (B : I → Finset U) (cE : I → I → Fin k),
        (∀ x : I, B x ⊆ V x) ∧
        (∀ x : I, iterBipRamsey k (2 * Δ + 1 - m) Rcl ≤ (B x).card) ∧
        (∀ x y : I, H.Adj x y → (ecol s(x, y)).val < m →
          ∀ u ∈ B x, ∀ v ∈ B y, f u v = cE x y) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨V, fun _ _ ↦ ⟨0, hk⟩, fun _ ↦ Finset.Subset.refl _, fun x ↦ hV x,
        fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨B, cE, hBV, hBcard, hBmono⟩ := ih (Nat.le_of_succ_le hm)
      have hstep_eq : 2 * Δ + 1 - m = (2 * Δ + 1 - (m + 1)) + 1 := by omega
      let b_next := iterBipRamsey k (2 * Δ + 1 - (m + 1)) Rcl
      have hb_pos : 1 ≤ b_next := hRcl_pos.trans (le_iterBipRamsey k _ Rcl hRcl_pos)
      have hB_ge : ∀ x : I, multiBipRamsey k b_next ≤ (B x).card := fun x ↦ by
        have h1 := hBcard x
        rwa [hstep_eq] at h1
      let M : I → Option I := fun x ↦
        if hx : ∃ y : I, H.Adj x y ∧ (ecol s(x, y)).val = m then some (Classical.choose hx)
        else none
      have huniq : ∀ x y₁ y₂ : I, H.Adj x y₁ → (ecol s(x, y₁)).val = m →
          H.Adj x y₂ → (ecol s(x, y₂)).val = m → y₁ = y₂ := by
        intro x y₁ y₂ h1 hc1 h2 hc2
        by_contra hne
        exact hecol x y₁ y₂ h1 h2 hne (Fin.ext (hc1.trans hc2.symm))
      have hM_iff : ∀ x y : I, M x = some y ↔ H.Adj x y ∧ (ecol s(x, y)).val = m := by
        intro x y
        dsimp only [M]
        split_ifs with hx
        · constructor
          · intro h
            have heq : Classical.choose hx = y := Option.some.inj h
            rw [← heq]; exact Classical.choose_spec hx
          · rintro ⟨hxy, hcol⟩
            exact congrArg some (huniq x _ y (Classical.choose_spec hx).left
              (Classical.choose_spec hx).right hxy hcol)
        · exact ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd ⟨y, h⟩ hx⟩
      have hM_sym : ∀ x y : I, M x = some y → M y = some x ∧ x ≠ y := by
        intro x y hMx
        obtain ⟨hxy, hcol⟩ := (hM_iff x y).mp hMx
        refine ⟨(hM_iff y x).mpr ⟨hxy.symm, by rw [Sym2.eq_swap]; exact hcol⟩, H.ne_of_adj hxy⟩
      obtain ⟨B', cM, hB'B, hB'card, hB'mono⟩ :=
        shrink_matching_step hk hb_pos M hM_sym B hB_ge f hfsym
      let cE' : I → I → Fin k := fun x y ↦
        if (ecol s(x, y)).val = m then cM x y else cE x y
      refine ⟨B', cE', fun x ↦ (hB'B x).trans (hBV x), hB'card, fun x y hxy hltm u hu v hv ↦ ?_⟩
      by_cases heq : (ecol s(x, y)).val = m
      · dsimp only [cE']
        simp only [heq, ↓reduceIte]
        exact hB'mono x y ((hM_iff x y).mpr ⟨hxy, heq⟩) u hu v hv
      · dsimp only [cE']
        simp only [heq, ↓reduceIte]
        exact hBmono x y hxy (by omega) u (hB'B x hu) v (hB'B y hv)
  obtain ⟨B, cE, hBV, hBcard, hBmono⟩ := hiter (2 * Δ + 1) le_rfl
  have hbag_clique : ∀ x : I, ∃ (Wx : Finset U) (ix : Fin k),
      Wx ⊆ B x ∧ Wx.card = w ∧ ∀ u ∈ Wx, ∀ v ∈ Wx, u ≠ v → f u v = ix := by
    intro x
    have hBx : Rcl ≤ (B x).card := by simpa [iterBipRamsey] using hBcard x
    obtain ⟨S, hSB, hSc⟩ := Finset.exists_subset_card_eq hBx
    let eS : Fin Rcl ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])).symm
    let colK : (⊤ : SimpleGraph (Fin Rcl)).EdgeLabeling (Fin k) :=
      SimpleGraph.EdgeLabeling.mk (fun a b _ ↦ f (eS a).val (eS b).val)
        (fun a b _ ↦ hfsym _ _)
    obtain ⟨ix, hcont⟩ := SimpleGraph.isEdgeRamsey_iff.mp
      (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin k ↦ w)) colK
    rcases hcont with ⟨g⟩
    let emb : Fin w ↪ U := ⟨fun j ↦ (eS (g j)).val, fun a b h ↦
      g.injective (eS.injective (Subtype.ext h))⟩
    refine ⟨Finset.univ.map emb, ix, ?_, by simp, ?_⟩
    · intro u hu
      rcases Finset.mem_map.mp hu with ⟨j, -, rfl⟩
      exact hSB (eS (g j)).property
    · intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨a, -, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨b, -, rfl⟩
      have hab : a ≠ b := fun h ↦ huv (congrArg emb h)
      have hadj : (colK.labelGraph ix).Adj (g a) (g b) := g.toHom.map_rel hab
      have hlabel := (SimpleGraph.EdgeLabeling.labelGraph_adj (g a) (g b)).mp hadj
      exact hlabel.choose_spec
  refine ⟨fun x ↦ Classical.choose (hbag_clique x),
    fun x ↦ Classical.choose (Classical.choose_spec (hbag_clique x)), cE, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (Classical.choose_spec (Classical.choose_spec (hbag_clique x))).left.trans (hBV x)
  · intro x
    exact (Classical.choose_spec (Classical.choose_spec (hbag_clique x))).right.left
  · intro x
    exact (Classical.choose_spec (Classical.choose_spec (hbag_clique x))).right.right
  · intro x y hxy u hu v hv
    have hux : u ∈ B x :=
      (Classical.choose_spec (Classical.choose_spec (hbag_clique x))).left hu
    have hvy : v ∈ B y :=
      (Classical.choose_spec (Classical.choose_spec (hbag_clique y))).left hv
    exact hBmono x y hxy (ecol s(x, y)).isLt u hux v hvy

/-! ### 2. Vertex-Resilient Multicolor Host Theorem -/

private lemma exists_proper_vertex_coloring {V : Type*} [Finite V] (G : SimpleGraph V) (C : ℕ)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ C) :
    ∃ col : V → Fin (C + 1), ∀ u v : V, G.Adj u v → col u ≠ col v := by
  classical
  cases nonempty_fintype V
  suffices h : ∀ (S : Finset V), ∃ col : V → Fin (C + 1),
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v by
    obtain ⟨col, hcol⟩ := h Finset.univ
    exact ⟨col, fun u v huv ↦ hcol u (Finset.mem_univ _) v (Finset.mem_univ _) huv⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ⟨0, Nat.succ_pos _⟩, fun _ hu ↦ absurd hu (Finset.notMem_empty _)⟩
  | @insert a S ha ih =>
    obtain ⟨col, hcol⟩ := ih
    let used : Finset (Fin (C + 1)) := (Finset.univ.filter (G.Adj a)).image col
    have hused_lt : used.card < C + 1 := by
      calc used.card ≤ (Finset.univ.filter (G.Adj a)).card := Finset.card_image_le
        _ = (G.neighborSet a).ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext z; simp
        _ ≤ C := hdeg a
        _ < C + 1 := Nat.lt_succ_self C
    have hne : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨c₀, hc₀⟩ := hne
    have hc₀_not : c₀ ∉ used := (Finset.mem_sdiff.mp hc₀).right
    refine ⟨fun u ↦ if u = a then c₀ else col u, fun u hu v hv huv ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with hu_eq | huS <;>
      rcases Finset.mem_insert.mp hv with hv_eq | hvS
    · subst hu_eq; subst hv_eq; exact absurd rfl (G.ne_of_adj huv)
    · subst hu_eq
      have hvne : v ≠ u := fun h ↦ ha (h ▸ hvS)
      simp only [↓reduceIte, hvne]
      intro heq
      exact hc₀_not (Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, heq.symm⟩)
    · subst hv_eq
      have hune : u ≠ v := fun h ↦ ha (h ▸ huS)
      simp only [↓reduceIte, hune]
      intro heq
      exact hc₀_not (Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩, heq⟩)
    · have hune : u ≠ a := fun h ↦ ha (h ▸ huS)
      have hvne : v ≠ a := fun h ↦ ha (h ▸ hvS)
      simp only [hune, hvne, ↓reduceIte]
      exact hcol u huS v hvS huv

private lemma ncard_neighborSet_strongProdComplete_le {N R : ℕ} (G : SimpleGraph (Fin N)) (d : ℕ)
    (hdeg : ∀ x : Fin N, (G.neighborSet x).ncard ≤ d) (p : Fin N × Fin R) :
    ((strongProdComplete G R).neighborSet p).ncard ≤ (d + 1) * R := by
  classical
  have hsub : Finset.univ.filter ((strongProdComplete G R).Adj p) ⊆
      (insert p.fst (Finset.univ.filter (G.Adj p.fst))) ×ˢ (Finset.univ : Finset (Fin R)) := by
    intro q hq
    have hadj := (Finset.mem_filter.mp hq).right
    rw [strongProdComplete_adj] at hadj
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    rcases hadj with ⟨heq, -⟩ | hG
    · exact Finset.mem_insert.mpr (Or.inl heq.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)
  have hnc : ((strongProdComplete G R).neighborSet p).ncard =
      (Finset.univ.filter ((strongProdComplete G R).Adj p)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext q; simp
  have hGnc : (Finset.univ.filter (G.Adj p.fst)).card = (G.neighborSet p.fst).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hnc]
  calc (Finset.univ.filter ((strongProdComplete G R).Adj p)).card
      ≤ ((insert p.fst (Finset.univ.filter (G.Adj p.fst))) ×ˢ
          (Finset.univ : Finset (Fin R))).card := Finset.card_le_card hsub
    _ = (insert p.fst (Finset.univ.filter (G.Adj p.fst))).card * R := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((Finset.univ.filter (G.Adj p.fst)).card + 1) * R :=
        Nat.mul_le_mul_right R (Finset.card_insert_le _ _)
    _ ≤ (d + 1) * R := by rw [hGnc]; exact Nat.mul_le_mul_right R (Nat.add_le_add_right (hdeg _) 1)

private lemma surviving_bags_bound {N₀ R t : ℕ} (hR : R = 2 * t)
    (W : Finset (Fin (N₀ * R))) :
    (N₀ - (Finset.univ.filter fun x : Fin N₀ ↦
      t ≤ (Finset.univ.filter fun a : Fin R ↦ finProdFinEquiv (x, a) ∈ W).card).card) * t ≤
      N₀ * R - W.card := by
  classical
  let S : Finset (Fin N₀) := Finset.univ.filter fun x : Fin N₀ ↦
    t ≤ (Finset.univ.filter fun a : Fin R ↦ finProdFinEquiv (x, a) ∈ W).card
  let miss : Fin N₀ → Finset (Fin R) := fun x ↦
    Finset.univ.filter fun a : Fin R ↦ finProdFinEquiv (x, a) ∉ W
  have hmiss_sum : ∑ x : Fin N₀, (miss x).card = N₀ * R - W.card := by
    have hbij : (Finset.univ \ W).card = ∑ x : Fin N₀, (miss x).card := by
      have heq : (Finset.univ \ W) =
          (Finset.univ : Finset (Fin N₀)).biUnion fun x ↦
            (miss x).map ⟨fun a ↦ finProdFinEquiv (x, a), fun _ _ h ↦
              congrArg Prod.snd (finProdFinEquiv.injective h)⟩ := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, miss, Finset.mem_filter]
        constructor
        · intro hz
          refine ⟨(finProdFinEquiv.symm z).fst, (finProdFinEquiv.symm z).snd, ?_, ?_⟩
          · simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using hz
          · exact finProdFinEquiv.apply_symm_apply z
        · rintro ⟨x, a, ha, rfl⟩; exact ha
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
      · intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hzx hzy
        rcases Finset.mem_map.mp hzx with ⟨a, -, rfl⟩
        rcases Finset.mem_map.mp hzy with ⟨b, -, heq'⟩
        exact hxy (congrArg Prod.fst (finProdFinEquiv.injective heq'.symm))
    rw [← hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hcompl_card : (Finset.univ \ S).card = N₀ - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hcompl_card, ← hmiss_sum]
  calc (Finset.univ \ S).card * t
      = ∑ _x ∈ Finset.univ \ S, t := by simp
    _ ≤ ∑ x ∈ Finset.univ \ S, (miss x).card := Finset.sum_le_sum fun x hx ↦ by
        have hnotS : x ∉ S := (Finset.mem_sdiff.mp hx).right
        have hlt : (Finset.univ.filter fun a : Fin R ↦ finProdFinEquiv (x, a) ∈ W).card < t := by
          by_contra hge
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
        have hpart : (Finset.univ.filter fun a : Fin R ↦ finProdFinEquiv (x, a) ∈ W).card +
            (miss x).card = R := by
          simpa [miss] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin R))) (p := fun a ↦ finProdFinEquiv (x, a) ∈ W)
        omega
    _ ≤ ∑ x : Fin N₀, (miss x).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- **Vertex-Resilient Multicolor Universal Ramsey Host for Tree Blow-Ups**:
for all positive integers `k, D, w`, there exist constants `C ≥ 1` and `b ≥ 1` such that for every
`n ≥ 1`, there exist `N` with `n ≤ N ≤ C * n` and a graph `F : SimpleGraph (Fin N)` of maximum
degree at most `C` with the following resilient universality property: for every
`W : Finset (Fin N)` with `b * (N - W.card) ≤ N` and every `k`-edge-coloring `c` of
`F.induce (W : Set (Fin N))`, some color `i : Fin k` contains `strongProdComplete T w` for every
tree `T : SimpleGraph (Fin s)` with
`1 ≤ s ≤ n` and maximum degree at most `D`. -/
theorem exists_resilient_ramsey_host_strongProdComplete (k D w : ℕ)
    (hk : 1 ≤ k) (hD : 1 ≤ D) (hw : 1 ≤ w) :
    ∃ (C b : ℕ), 1 ≤ C ∧ 1 ≤ b ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
          n ≤ N ∧ N ≤ C * n ∧
          (∀ v : Fin N, (F.neighborSet v).ncard ≤ C) ∧
          ∀ (W : Finset (Fin N)), b * (N - W.card) ≤ N →
            ∀ c : (F.induce (W : Set (Fin N))).EdgeLabeling (Fin k),
              ∃ i : Fin k,
                ∀ (s : ℕ) (T : SimpleGraph (Fin s)),
                  1 ≤ s → s ≤ n → T.IsTree →
                  (∀ u : Fin s, (T.neighborSet u).ncard ≤ D) →
                  (strongProdComplete T w).IsContained (c.labelGraph i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case: k = 1
      let a₀ : ℕ := 16 * D + 16
      have ha₀ : 1 ≤ a₀ := by omega
      obtain ⟨d_B, hd_B, hbi⟩ := exists_boundedDegree_bipartite_biexpander 1 a₀ a₀ le_rfl ha₀
      let C₁ : ℕ := max ((32 * D + 32) * (2 * w)) ((2 * d_B + 1) * (2 * w))
      have hC₁ : 1 ≤ C₁ := by
        have : 1 ≤ (32 * D + 32) * (2 * w) := Nat.mul_pos (by omega) (by omega)
        exact this.trans (le_max_left _ _)
      refine ⟨C₁, 8, hC₁, by omega, fun n hn ↦ ?_⟩
      classical
      let N₀ : ℕ := (32 * D + 32) * n
      have hN₀ : 1 ≤ N₀ := Nat.mul_pos (by omega) hn
      have hbi_N₀ := hbi N₀ hN₀
      dsimp only at hbi_N₀
      rw [one_mul] at hbi_N₀
      obtain ⟨B, hB_left, hB_right, hB_exp⟩ := hbi_N₀
      let G₁ : SimpleGraph (Fin N₀) :=
        { Adj := fun u v ↦ u ≠ v ∧ (B u v ∨ B v u)
          symm := ⟨fun _ _ h ↦ ⟨h.left.symm, h.right.symm⟩⟩
          loopless := ⟨fun _ h ↦ h.left rfl⟩ }
      have hG₁_deg : ∀ u : Fin N₀, (G₁.neighborSet u).ncard ≤ 2 * d_B := by
        intro u
        have hsub : G₁.neighborSet u ⊆ {v : Fin N₀ | B u v} ∪ {v : Fin N₀ | B v u} := by
          rintro v ⟨-, huv | hvu⟩
          · exact Or.inl huv
          · exact Or.inr hvu
        calc (G₁.neighborSet u).ncard
            ≤ ({v : Fin N₀ | B u v} ∪ {v : Fin N₀ | B v u}).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ {v : Fin N₀ | B u v}.ncard + {v : Fin N₀ | B v u}.ncard :=
              Set.ncard_union_le _ _
          _ ≤ d_B + d_B := Nat.add_le_add (hB_left u) (hB_right u)
          _ = 2 * d_B := by ring
      let N : ℕ := N₀ * (2 * w)
      let F : SimpleGraph (Fin N) :=
        (strongProdComplete G₁ (2 * w)).comap finProdFinEquiv.symm
      have hF_deg : ∀ v : Fin N, (F.neighborSet v).ncard ≤ C₁ := by
        intro v
        have hnc : (F.neighborSet v).ncard =
            ((strongProdComplete G₁ (2 * w)).neighborSet (finProdFinEquiv.symm v)).ncard := by
          rw [← Set.ncard_image_of_injective _ finProdFinEquiv.symm.injective]
          congr 1; ext q
          simp only [Set.mem_image, SimpleGraph.mem_neighborSet, F, SimpleGraph.comap_adj]
          exact ⟨fun ⟨u, hu, hqu⟩ ↦ hqu ▸ hu,
            fun h ↦ ⟨finProdFinEquiv q, by simpa using h, by simp⟩⟩
        rw [hnc]
        exact (ncard_neighborSet_strongProdComplete_le G₁ (2 * d_B) hG₁_deg _).trans
          (le_max_right _ _)
      refine ⟨N, F, ?_, ?_, hF_deg, fun W hW c ↦ ?_⟩
      · have h1 : n ≤ N₀ := by dsimp only [N₀]; nlinarith
        exact h1.trans (Nat.le_mul_of_pos_right N₀ (by omega))
      · calc N = (32 * D + 32) * (2 * w) * n := by dsimp only [N, N₀]; ring
          _ ≤ C₁ * n := Nat.mul_le_mul_right n (le_max_left _ _)
      · let S_surv : Finset (Fin N₀) := Finset.univ.filter fun x : Fin N₀ ↦
          w ≤ (Finset.univ.filter fun a : Fin (2 * w) ↦ finProdFinEquiv (x, a) ∈ W).card
        have hS_bound : 4 * (N₀ - S_surv.card) ≤ N₀ := by
          have h1 := surviving_bags_bound rfl W
          have h2 : 8 * ((N₀ - S_surv.card) * w) ≤ 8 * (N - W.card) := Nat.mul_le_mul_left 8 h1
          have h3 : 8 * (N - W.card) ≤ N := hW
          have h4 : N = N₀ * (2 * w) := rfl
          have h5 : 4 * (N₀ - S_surv.card) * (2 * w) ≤ N₀ * (2 * w) := by linarith
          exact Nat.le_of_mul_le_mul_right h5 (by omega)
        have hS_card : (2 * (2 * D + 1) + 2) * 2 * (2 * n) + ((2 * D + 1) + 1) * (2 * n) <
            Fintype.card S_surv := by
          rw [Fintype.card_coe]
          have hle : S_surv.card ≤ N₀ := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
          have h34 : 3 * N₀ ≤ 4 * S_surv.card := by omega
          have h4rhs : 4 * ((2 * (2 * D + 1) + 2) * 2 * (2 * n) + ((2 * D + 1) + 1) * (2 * n)) =
              (80 * D + 80) * n := by ring
          have h3lhs : 3 * N₀ = (96 * D + 96) * n := by dsimp only [N₀]; ring
          have hgt : (80 * D + 80) * n < (96 * D + 96) * n := by nlinarith
          omega
        rcases exists_expander_or_disjoint_anticomplete (m := 2 * n) (K := 2 * D + 1)
            (by omega) 2 (G₁.induce (S_surv : Set (Fin N₀))) hS_card with
          ⟨V', hV'_ne, hV'_exp⟩ | ⟨U, hU_disj, hU_card, hU_anti⟩
        · refine ⟨⟨0, by omega⟩, fun s T hs hsn hT hdegT ↦ ?_⟩
          let H_exp : SimpleGraph V' := (G₁.induce (S_surv : Set (Fin N₀))).induce (V' : Set S_surv)
          have hneV' : Nonempty V' := ⟨⟨hV'_ne.choose, hV'_ne.choose_spec⟩⟩
          have hexp_fp : ∀ X : Finset V', X.card ≤ 2 * n →
              (2 * D + 1) * X.card ≤ (⋃ u ∈ (X : Set V'), H_exp.neighborSet u).ncard := by
            intro X hX
            let embV : V' ↪ S_surv := ⟨Subtype.val, Subtype.coe_injective⟩
            let Y : Finset S_surv := X.map embV
            have hY_sub : Y ⊆ V' := by
              intro z hz; rcases Finset.mem_map.mp hz with ⟨x, -, rfl⟩; exact x.property
            have hY_card : Y.card = X.card := Finset.card_map _
            have h1 := hV'_exp Y hY_sub (hY_card.le.trans hX)
            rw [hY_card] at h1
            have hle_nc :
                ((V' : Set S_surv) ∩
                  ((⋃ u ∈ (Y : Set S_surv), (G₁.induce (S_surv : Set (Fin N₀))).neighborSet u) \
                    (Y : Set S_surv))).ncard ≤
                (⋃ u ∈ (X : Set V'), H_exp.neighborSet u).ncard := by
              rw [← Set.ncard_image_of_injective
                (⋃ u ∈ (X : Set V'), H_exp.neighborSet u) Subtype.coe_injective]
              refine Set.ncard_le_ncard ?_ (Set.toFinite _)
              rintro z ⟨hzV', hmem, -⟩
              rcases Set.mem_iUnion₂.mp hmem with ⟨u, huY, huz⟩
              rcases Finset.mem_map.mp huY with ⟨x, hxX, rfl⟩
              exact ⟨⟨z, hzV'⟩, Set.mem_iUnion₂.mpr ⟨x, hxX, huz⟩, rfl⟩
            exact h1.trans hle_nc
          obtain ⟨g⟩ := @friedman_pippenger_tree_embedding V' _ hneV' H_exp _ _ hn hexp_fp
            _ T hs hsn hT hdegT
          have hbag_emb : ∀ x : S_surv, ∃ e : Fin w ↪ Fin (2 * w),
              ∀ a : Fin w, finProdFinEquiv (x.val, e a) ∈ W := by
            intro x
            have hge : w ≤ (Finset.univ.filter fun a : Fin (2 * w) ↦
                finProdFinEquiv (x.val, a) ∈ W).card := (Finset.mem_filter.mp x.property).right
            obtain ⟨A, hAsub, hAc⟩ := Finset.exists_subset_card_eq hge
            let eqA : Fin w ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAc])).symm
            exact ⟨⟨fun a ↦ (eqA a).val, fun a b h ↦ eqA.injective (Subtype.ext h)⟩,
              fun a ↦ (Finset.mem_filter.mp (hAsub (eqA a).property)).right⟩
          let bagEmb : S_surv → Fin w ↪ Fin (2 * w) := fun x ↦ Classical.choose (hbag_emb x)
          have hbagEmb_mem : ∀ (x : S_surv) (a : Fin w),
              finProdFinEquiv (x.val, bagEmb x a) ∈ W := fun x ↦ Classical.choose_spec (hbag_emb x)
          let φ : Fin s × Fin w → W := fun p ↦
            ⟨finProdFinEquiv ((g p.fst).val.val, bagEmb (g p.fst).val p.snd),
             hbagEmb_mem (g p.fst).val p.snd⟩
          have hφ_inj : Function.Injective φ := by
            intro p q hpq
            have h1 := finProdFinEquiv.injective (congrArg Subtype.val hpq)
            have hfst : p.fst = q.fst :=
              g.injective (Subtype.ext (Subtype.ext (congrArg Prod.fst h1)))
            have hsnd : p.snd = q.snd := by
              have h2 := congrArg Prod.snd h1
              dsimp only at h2
              rw [hfst] at h2
              exact (bagEmb (g q.fst).val).injective h2
            exact Prod.ext hfst hsnd
          have hφ_hom : ∀ {p q : Fin s × Fin w},
              (strongProdComplete T w).Adj p q → (c.labelGraph ⟨0, by omega⟩).Adj (φ p) (φ q) := by
            intro p q hpq
            rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
            have hadj : (F.induce (W : Set (Fin N))).Adj (φ p) (φ q) := by
              change (strongProdComplete G₁ (2 * w)).Adj
                (finProdFinEquiv.symm (φ p).val) (finProdFinEquiv.symm (φ q).val)
              simp only [φ, Equiv.symm_apply_apply, strongProdComplete_adj]
              rw [strongProdComplete_adj] at hpq
              rcases hpq with ⟨heq, hne⟩ | hTadj
              · refine Or.inl ⟨by rw [heq], fun hsnd ↦ hne ?_⟩
                rw [heq] at hsnd
                exact (bagEmb (g q.fst).val).injective hsnd
              · exact Or.inr (g.toHom.map_rel hTadj)
            exact ⟨hadj, Fin.ext (by omega)⟩
          exact ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩
        · exfalso
          let U₀ : Finset (Fin N₀) := (U 0).map ⟨Subtype.val, Subtype.coe_injective⟩
          let U₁ : Finset (Fin N₀) := (U 1).map ⟨Subtype.val, Subtype.coe_injective⟩
          have hU₀ : N₀ ≤ a₀ * U₀.card := by
            rw [Finset.card_map]
            have h0 := hU_card 0
            calc N₀ = a₀ * (2 * n) := by dsimp only [N₀, a₀]; ring
              _ ≤ a₀ * (U 0).card := Nat.mul_le_mul_left a₀ h0
          have hU₁ : N₀ ≤ a₀ * U₁.card := by
            rw [Finset.card_map]
            have h1 := hU_card 1
            calc N₀ = a₀ * (2 * n) := by dsimp only [N₀, a₀]; ring
              _ ≤ a₀ * (U 1).card := Nat.mul_le_mul_left a₀ h1
          obtain ⟨u, hu₀, v, hv₁, hBuv⟩ := hB_exp U₀ U₁ hU₀ hU₁
          rcases Finset.mem_map.mp hu₀ with ⟨u', hu'0, rfl⟩
          rcases Finset.mem_map.mp hv₁ with ⟨v', hv'1, rfl⟩
          have hne : u'.val ≠ v'.val := by
            intro heq
            have : u' = v' := Subtype.ext heq
            exact Finset.disjoint_left.mp
              (hU_disj (Set.mem_univ 0) (Set.mem_univ 1) (by decide)) hu'0 (this ▸ hv'1)
          exact hU_anti 0 1 (by decide) u' hu'0 v' hv'1 ⟨hne, Or.inl hBuv⟩
    | succ k' =>
      -- Inductive step: k' + 1 → k' + 2
      let k₁ := k' + 1
      let k₂ := k' + 2
      obtain ⟨C₁, b₁, hC₁, hb₁, hIH⟩ := ih (Nat.succ_pos k')
      let q : ℕ := C₁ + 1
      let K : ℕ := 2 * D + 1
      let M_den : ℕ := 2 * k₂ * ((2 * K + 2) * q + (K + 1)) + 1
      let C₀ : ℕ := 4 * M_den
      have hC₀ : 1 ≤ C₀ := Nat.mul_pos (by omega) (Nat.succ_pos _)
      let a_eps : ℕ := q * b₁
      have ha_eps : 1 ≤ a_eps := Nat.mul_pos (Nat.succ_pos _) hb₁
      obtain ⟨d_B, hd_B, hbi⟩ := exists_boundedDegree_bipartite_biexpander C₀ a_eps C₀ hC₀ hC₀
      let Δ_H : ℕ := d_B ^ 2 * C₁
      obtain ⟨R₀, hR₀_ge, hblow⟩ := exists_monochromatic_blowup k₂ w Δ_H (Nat.succ_pos _) hw
      have hR₀_pos : 1 ≤ R₀ := hw.trans hR₀_ge
      let R : ℕ := 2 * R₀
      have hR_pos : 1 ≤ R := by omega
      let C : ℕ := max (C₀ * R * C₁) ((Δ_H + 1) * R)
      have hC : 1 ≤ C := by
        have h1 : 1 ≤ C₀ * R * C₁ := Nat.mul_pos (Nat.mul_pos hC₀ hR_pos) hC₁
        exact h1.trans (le_max_left _ _)
      refine ⟨C, 4, hC, by omega, fun n hn ↦ ?_⟩
      classical
      obtain ⟨N₁, F₁, hnN₁, hN₁C₁, hF₁_deg, hF₁_univ⟩ := hIH n hn
      have hN₁ : 1 ≤ N₁ := hn.trans hnN₁
      obtain ⟨vcol, hvcol⟩ := exists_proper_vertex_coloring F₁ C₁ hF₁_deg
      let N_H : ℕ := C₀ * N₁
      obtain ⟨B, hB_left, hB_right, hB_exp⟩ := hbi N₁ hN₁
      let H : SimpleGraph (Fin N_H) :=
        { Adj := fun x y ↦ x ≠ y ∧ ∃ u v : Fin N₁, F₁.Adj u v ∧ B u x ∧ B v y
          symm := ⟨fun _ _ ⟨hne, u, v, huv, hux, hvy⟩ ↦ ⟨hne.symm, v, u, huv.symm, hvy, hux⟩⟩
          loopless := ⟨fun _ h ↦ h.left rfl⟩ }
      have hH_deg : ∀ x : Fin N_H, (H.neighborSet x).ncard ≤ Δ_H := by
        intro x
        let Lx : Finset (Fin N₁) := Finset.univ.filter fun u ↦ B u x
        let N_F₁ : Fin N₁ → Finset (Fin N₁) := fun u ↦ Finset.univ.filter (F₁.Adj u)
        let R_B : Fin N₁ → Finset (Fin N_H) := fun v ↦ Finset.univ.filter (B v)
        have hsub : Finset.univ.filter (H.Adj x) ⊆
            Lx.biUnion fun u ↦ (N_F₁ u).biUnion R_B := by
          intro y hy
          rcases (Finset.mem_filter.mp hy).right with ⟨-, u, v, huv, hux, hvy⟩
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩,
            Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩⟩⟩
        have hnc : (H.neighborSet x).ncard = (Finset.univ.filter (H.Adj x)).card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext y; simp
        have hLx : Lx.card ≤ d_B := by
          have h1 : Lx.card = {u : Fin N₁ | B u x}.ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [Lx]
          rw [h1]; exact hB_right x
        have hNF : ∀ u : Fin N₁, (N_F₁ u).card ≤ C₁ := fun u ↦ by
          have h1 : (N_F₁ u).card = (F₁.neighborSet u).ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [N_F₁]
          rw [h1]; exact hF₁_deg u
        have hRB : ∀ v : Fin N₁, (R_B v).card ≤ d_B := fun v ↦ by
          have h1 : (R_B v).card = {y : Fin N_H | B v y}.ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [R_B]
          rw [h1]; exact hB_left v
        rw [hnc]
        calc (Finset.univ.filter (H.Adj x)).card
            ≤ (Lx.biUnion fun u ↦ (N_F₁ u).biUnion R_B).card := Finset.card_le_card hsub
          _ ≤ ∑ u ∈ Lx, ((N_F₁ u).biUnion R_B).card := Finset.card_biUnion_le
          _ ≤ ∑ u ∈ Lx, ∑ v ∈ N_F₁ u, (R_B v).card :=
              Finset.sum_le_sum fun u _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ u ∈ Lx, ∑ _v ∈ N_F₁ u, d_B :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hRB v
          _ ≤ ∑ _u ∈ Lx, C₁ * d_B := Finset.sum_le_sum fun u _ ↦ by
              simp only [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right d_B (hNF u)
          _ ≤ d_B * (C₁ * d_B) := by
              simp only [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ hLx
          _ = Δ_H := by dsimp only [Δ_H]; ring
      let N : ℕ := N_H * R
      let F : SimpleGraph (Fin N) := (strongProdComplete H R).comap finProdFinEquiv.symm
      have hF_deg : ∀ v : Fin N, (F.neighborSet v).ncard ≤ C := by
        intro v
        have hnc : (F.neighborSet v).ncard =
            ((strongProdComplete H R).neighborSet (finProdFinEquiv.symm v)).ncard := by
          rw [← Set.ncard_image_of_injective _ finProdFinEquiv.symm.injective]
          congr 1; ext p
          simp only [Set.mem_image, SimpleGraph.mem_neighborSet, F, SimpleGraph.comap_adj]
          exact ⟨fun ⟨u, hu, hqu⟩ ↦ hqu ▸ hu,
            fun h ↦ ⟨finProdFinEquiv p, by simpa using h, by simp⟩⟩
        rw [hnc]
        exact (ncard_neighborSet_strongProdComplete_le H Δ_H hH_deg _).trans (le_max_right _ _)
      refine ⟨N, F, ?_, ?_, hF_deg, fun W hW c ↦ ?_⟩
      · calc n ≤ N₁ := hnN₁
          _ ≤ N_H := Nat.le_mul_of_pos_left N₁ hC₀
          _ ≤ N_H * R := Nat.le_mul_of_pos_right N_H hR_pos
      · calc N = C₀ * R * N₁ := by dsimp only [N, N_H]; ring
          _ ≤ C₀ * R * (C₁ * n) := Nat.mul_le_mul_left _ hN₁C₁
          _ = (C₀ * R * C₁) * n := by ring
          _ ≤ C * n := Nat.mul_le_mul_right n (le_max_left _ _)
      · let S_surv : Finset (Fin N_H) := Finset.univ.filter fun x : Fin N_H ↦
          R₀ ≤ (Finset.univ.filter fun a : Fin R ↦ finProdFinEquiv (x, a) ∈ W).card
        have hS_bound : N_H ≤ 2 * S_surv.card := by
          have h1 := surviving_bags_bound rfl W
          have h2 : 4 * ((N_H - S_surv.card) * R₀) ≤ 4 * (N - W.card) := Nat.mul_le_mul_left 4 h1
          have h3 : 4 * (N - W.card) ≤ N_H * (2 * R₀) := hW
          have h4 : 2 * (N_H - S_surv.card) * (2 * R₀) ≤ N_H * (2 * R₀) := by linarith
          have h5 : 2 * (N_H - S_surv.card) ≤ N_H := Nat.le_of_mul_le_mul_right h4 (by omega)
          have hle : S_surv.card ≤ N_H := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
          omega
        let bags : S_surv → Finset W := fun x ↦
          Finset.univ.filter fun z : W ↦ (finProdFinEquiv.symm z.val).fst = x.val
        have hbags_card : ∀ x : S_surv, R₀ ≤ (bags x).card := by
          intro x
          have hge : R₀ ≤ (Finset.univ.filter fun a : Fin R ↦
              finProdFinEquiv (x.val, a) ∈ W).card := (Finset.mem_filter.mp x.property).right
          have heq : (bags x).card = (Finset.univ.filter fun a : Fin R ↦
              finProdFinEquiv (x.val, a) ∈ W).card := by
            refine Finset.card_bij (fun z _ ↦ (finProdFinEquiv.symm z.val).snd)
              (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_) (fun a ha ↦ ?_)
            · have hfst := (Finset.mem_filter.mp hz).right
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [← hfst, Prod.mk.eta, Equiv.apply_symm_apply]
              exact z.property
            · apply Subtype.ext
              apply finProdFinEquiv.symm.injective
              exact Prod.ext
                ((Finset.mem_filter.mp hz₁).right.trans (Finset.mem_filter.mp hz₂).right.symm) h
            · have hmem := (Finset.mem_filter.mp ha).right
              exact ⟨⟨finProdFinEquiv (x.val, a), hmem⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
          rwa [heq]
        let fcol : W → W → Fin k₂ := fun u v ↦
          if h : (F.induce (W : Set (Fin N))).Adj u v then c.get u v h else ⟨0, Nat.succ_pos _⟩
        have hfcol_sym : ∀ u v : W, fcol u v = fcol v u := by
          intro u v
          dsimp only [fcol]
          by_cases h : (F.induce (W : Set (Fin N))).Adj u v
          · have h' : (F.induce (W : Set (Fin N))).Adj v u := h.symm
            simp only [h, h', ↓reduceDIte]
            exact edgeLabeling_get_symm c h
          · have h' : ¬ (F.induce (W : Set (Fin N))).Adj v u := fun hvu ↦ h hvu.symm
            simp only [h, h', ↓reduceDIte]
        let H_surv : SimpleGraph S_surv := H.induce (S_surv : Set (Fin N_H))
        have hH_surv_deg : ∀ x : S_surv, (H_surv.neighborSet x).ncard ≤ Δ_H := by
          intro x
          rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
          exact (Set.ncard_le_ncard (fun z hz ↦ by
            rcases hz with ⟨y, hy, rfl⟩; exact hy) (Set.toFinite _)).trans (hH_deg x.val)
        obtain ⟨Wbag, cV, cE, hWbag_sub, hWbag_card, hWbag_cl, hWbag_bip⟩ :=
          hblow H_surv hH_surv_deg bags hbags_card fcol hfcol_sym
        have hpigeon : ∃ i₀ : Fin k₂,
            S_surv.card ≤ k₂ * (Finset.univ.filter fun x : S_surv ↦ cV x = i₀).card := by
          have hsum : ∑ i : Fin k₂, (Finset.univ.filter fun x : S_surv ↦ cV x = i).card =
              S_surv.card := by
            have h1 := (Finset.card_eq_sum_card_fiberwise (f := cV) (s := Finset.univ)
              (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
            simpa [Fintype.card_coe] using h1
          obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k₂))
            (fun i ↦ (Finset.univ.filter fun x : S_surv ↦ cV x = i).card)
            ⟨0, Finset.mem_univ _⟩
          refine ⟨i₀, ?_⟩
          calc S_surv.card = ∑ i : Fin k₂, (Finset.univ.filter fun x : S_surv ↦ cV x = i).card :=
                hsum.symm
            _ ≤ ∑ _i : Fin k₂, (Finset.univ.filter fun x : S_surv ↦ cV x = i₀).card :=
                Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ _)
            _ = k₂ * (Finset.univ.filter fun x : S_surv ↦ cV x = i₀).card := by simp
        obtain ⟨i₀, hi₀_card⟩ := hpigeon
        let V₀ : Finset S_surv := Finset.univ.filter fun x : S_surv ↦ cV x = i₀
        have hV₀_card : (2 * K + 2) * q * (2 * N₁) + (K + 1) * (2 * N₁) < Fintype.card V₀ := by
          rw [Fintype.card_coe]
          have h1 : N_H ≤ 2 * k₂ * V₀.card := by
            have h2 : 2 * S_surv.card ≤ 2 * (k₂ * V₀.card) := Nat.mul_le_mul_left 2 hi₀_card
            calc N_H ≤ 2 * S_surv.card := hS_bound
              _ ≤ 2 * (k₂ * V₀.card) := h2
              _ = 2 * k₂ * V₀.card := by ring
          have h2 : N_H = 4 * (2 * k₂ * ((2 * K + 2) * q + (K + 1)) + 1) * N₁ := rfl
          have h3 : (2 * K + 2) * q * (2 * N₁) + (K + 1) * (2 * N₁) =
              ((2 * K + 2) * q + (K + 1)) * (2 * N₁) := by ring
          have h4 : 2 * k₂ * (((2 * K + 2) * q + (K + 1)) * (2 * N₁)) < N_H := by
            rw [h2]; nlinarith
          have h5 : 2 * k₂ * ((2 * K + 2) * q * (2 * N₁) + (K + 1) * (2 * N₁)) <
              2 * k₂ * V₀.card := by rw [h3]; exact h4.trans_le h1
          exact Nat.lt_of_mul_lt_mul_left h5
        let H_i0 : SimpleGraph V₀ :=
          { Adj := fun x y ↦ H_surv.Adj x.val y.val ∧ cE x.val y.val = i₀
            symm := ⟨fun x y ⟨hxy, hcol⟩ ↦ by
              refine ⟨hxy.symm, ?_⟩
              obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hWbag_card x.val]; exact hw)
              obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hWbag_card y.val]; exact hw)
              have h1 := hWbag_bip x.val y.val hxy u hu v hv
              have h2 := hWbag_bip y.val x.val hxy.symm v hv u hu
              rw [← h2, hfcol_sym, h1, hcol]⟩
            loopless := ⟨fun x h ↦ H_surv.loopless.irrefl x.val h.left⟩ }
        rcases exists_expander_or_disjoint_anticomplete (m := 2 * N₁) (K := K) (by omega) q
            H_i0 hV₀_card with
          ⟨V', hV'_ne, hV'_exp⟩ | ⟨U, hU_disj, hU_card, hU_anti⟩
        · -- Case 1: color-i₀ expander embeds every T ⊠ K_w
          refine ⟨i₀, fun s T hs hsn hT hdegT ↦ ?_⟩
          let H_exp : SimpleGraph V' := H_i0.induce (V' : Set V₀)
          have hneV' : Nonempty V' := ⟨⟨hV'_ne.choose, hV'_ne.choose_spec⟩⟩
          have hexp_fp : ∀ X : Finset V', X.card ≤ 2 * n →
              (2 * D + 1) * X.card ≤ (⋃ u ∈ (X : Set V'), H_exp.neighborSet u).ncard := by
            intro X hX
            let embV : V' ↪ V₀ := ⟨Subtype.val, Subtype.coe_injective⟩
            let Y : Finset V₀ := X.map embV
            have hY_sub : Y ⊆ V' := by
              intro z hz; rcases Finset.mem_map.mp hz with ⟨x, -, rfl⟩; exact x.property
            have hY_card : Y.card = X.card := Finset.card_map _
            have h1 := hV'_exp Y hY_sub (hY_card.le.trans (hX.trans (by omega)))
            rw [hY_card] at h1
            have hle_nc :
                ((V' : Set V₀) ∩
                  ((⋃ u ∈ (Y : Set V₀), H_i0.neighborSet u) \ (Y : Set V₀))).ncard ≤
                (⋃ u ∈ (X : Set V'), H_exp.neighborSet u).ncard := by
              rw [← Set.ncard_image_of_injective
                (⋃ u ∈ (X : Set V'), H_exp.neighborSet u) Subtype.coe_injective]
              refine Set.ncard_le_ncard ?_ (Set.toFinite _)
              rintro z ⟨hzV', hmem, -⟩
              rcases Set.mem_iUnion₂.mp hmem with ⟨u, huY, huz⟩
              rcases Finset.mem_map.mp huY with ⟨x, hxX, rfl⟩
              exact ⟨⟨z, hzV'⟩, Set.mem_iUnion₂.mpr ⟨x, hxX, huz⟩, rfl⟩
            exact h1.trans hle_nc
          obtain ⟨g⟩ := @friedman_pippenger_tree_embedding V' _ hneV' H_exp _ _ hn hexp_fp
            _ T hs hsn hT hdegT
          let bagEquiv : ∀ x : S_surv, Fin w ≃ Wbag x := fun x ↦
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWbag_card x])).symm
          let φ : Fin s × Fin w → W := fun p ↦ (bagEquiv (g p.fst).val.val p.snd).val
          have hφ_fst : ∀ p : Fin s × Fin w,
              (finProdFinEquiv.symm (φ p).val).fst = (g p.fst).val.val.val := fun p ↦
            (Finset.mem_filter.mp (hWbag_sub (g p.fst).val.val
              (bagEquiv (g p.fst).val.val p.snd).property)).right
          have hφ_inj : Function.Injective φ := by
            intro p q hpq
            have hfst_val : (g p.fst).val.val.val = (g q.fst).val.val.val := by
              rw [← hφ_fst p, ← hφ_fst q, hpq]
            have hfst : p.fst = q.fst :=
              g.injective (Subtype.ext (Subtype.ext (Subtype.ext hfst_val)))
            have hsnd : p.snd = q.snd := by
              have h2 : (bagEquiv (g q.fst).val.val p.snd).val =
                  (bagEquiv (g q.fst).val.val q.snd).val := by
                dsimp only [φ] at hpq
                rw [hfst] at hpq
                exact hpq
              exact (bagEquiv (g q.fst).val.val).injective (Subtype.ext h2)
            exact Prod.ext hfst hsnd
          have hφ_hom : ∀ {p q : Fin s × Fin w},
              (strongProdComplete T w).Adj p q → (c.labelGraph i₀).Adj (φ p) (φ q) := by
            intro p q hpq
            rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
            rw [strongProdComplete_adj] at hpq
            rcases hpq with ⟨heq, hne⟩ | hTadj
            · have hneW : φ p ≠ φ q := fun h ↦ hne (congrArg Prod.snd (hφ_inj h))
              have hadj : (F.induce (W : Set (Fin N))).Adj (φ p) (φ q) := by
                change (strongProdComplete H R).Adj
                  (finProdFinEquiv.symm (φ p).val) (finProdFinEquiv.symm (φ q).val)
                rw [strongProdComplete_adj]
                refine Or.inl ⟨by rw [hφ_fst p, hφ_fst q, heq], fun hsnd ↦ hneW ?_⟩
                apply Subtype.ext
                apply finProdFinEquiv.symm.injective
                exact Prod.ext (by rw [hφ_fst p, hφ_fst q, heq]) hsnd
              refine ⟨hadj, ?_⟩
              have hcl := hWbag_cl (g q.fst).val.val
                (φ p) (by rw [← heq]; exact (bagEquiv (g p.fst).val.val p.snd).property)
                (φ q) (bagEquiv (g q.fst).val.val q.snd).property hneW
              have hcV_eq : cV (g q.fst).val.val = i₀ :=
                (Finset.mem_filter.mp (g q.fst).val.property).right
              rw [hcV_eq] at hcl
              dsimp only [fcol] at hcl
              simp only [hadj, ↓reduceDIte] at hcl
              exact hcl
            · have hHi0 : H_i0.Adj (g p.fst).val (g q.fst).val := g.toHom.map_rel hTadj
              have hadj : (F.induce (W : Set (Fin N))).Adj (φ p) (φ q) := by
                change (strongProdComplete H R).Adj
                  (finProdFinEquiv.symm (φ p).val) (finProdFinEquiv.symm (φ q).val)
                rw [strongProdComplete_adj]
                refine Or.inr ?_
                rw [hφ_fst p, hφ_fst q]
                exact hHi0.left
              refine ⟨hadj, ?_⟩
              have hbip := hWbag_bip (g p.fst).val.val (g q.fst).val.val hHi0.left
                (φ p) (bagEquiv (g p.fst).val.val p.snd).property
                (φ q) (bagEquiv (g q.fst).val.val q.snd).property
              rw [hHi0.right] at hbip
              dsimp only [fcol] at hbip
              simp only [hadj, ↓reduceDIte] at hbip
              exact hbip
          exact ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩
        · -- Case 2: q disjoint sets anticomplete in color i₀ → embed resilient F₁ in k₁ colors
          let d_def : ℕ := N₁ / a_eps
          have hmatch : ∀ a : Fin q,
              ∃ (La' : Finset {u : Fin N₁ // vcol u = a}) (φa : La' → U a),
                Fintype.card {u : Fin N₁ // vcol u = a} - La'.card ≤ d_def ∧
                Function.Injective φa ∧
                ∀ u : La', B u.val.val (φa u).val.val.val := by
            intro a
            refine exists_hall_defect_matching
              (fun (u : {u : Fin N₁ // vcol u = a}) (x : U a) ↦ B u.val x.val.val.val)
              d_def (fun S ↦ ?_)
            by_contra hlt
            push Not at hlt
            let S₁ : Finset (Fin N₁) := S.map ⟨Subtype.val, Subtype.coe_injective⟩
            have hS₁_card : N₁ ≤ a_eps * S₁.card := by
              rw [Finset.card_map]
              have hgt : d_def < S.card := by omega
              have hsucc : N₁ < a_eps * (d_def + 1) := Nat.lt_mul_div_succ N₁ ha_eps
              have hle : d_def + 1 ≤ S.card := hgt
              exact (Nat.le_of_lt hsucc).trans (Nat.mul_le_mul_left a_eps hle)
            let nbr : Finset (U a) := Finset.univ.filter fun x : U a ↦
              ∃ u ∈ S, B u.val x.val.val.val
            have hnbr_nc : nbr.card = {x : U a | ∃ u ∈ S, B u.val x.val.val.val}.ncard := by
              rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [nbr]
            have hnbr_lt : nbr.card < N₁ := by
              have hSc : S.card ≤ N₁ := by
                rw [← Finset.card_map ⟨Subtype.val, Subtype.coe_injective⟩]
                exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
              rw [← hnbr_nc] at hlt
              exact (Nat.le_add_right nbr.card d_def).trans_lt (hlt.trans_le hSc)
            let T_sub : Finset (U a) := Finset.univ \ nbr
            let T₁ : Finset (Fin N_H) := T_sub.map
              ⟨fun x ↦ x.val.val.val, fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))⟩
            have hT₁_card : N_H ≤ C₀ * T₁.card := by
              rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                Finset.card_univ, Fintype.card_coe]
              have hUa := hU_card a
              have hdiff : N₁ ≤ (U a).card - nbr.card := by omega
              exact Nat.mul_le_mul_left C₀ hdiff
            obtain ⟨u, huS₁, y, hyT₁, hBuy⟩ := hB_exp S₁ T₁ hS₁_card hT₁_card
            rcases Finset.mem_map.mp huS₁ with ⟨u', hu'S, rfl⟩
            rcases Finset.mem_map.mp hyT₁ with ⟨x', hx'T, rfl⟩
            have hx'nbr : x' ∈ nbr :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u', hu'S, hBuy⟩
            exact (Finset.mem_sdiff.mp hx'T).right hx'nbr
          let La' : ∀ a : Fin q, Finset {u : Fin N₁ // vcol u = a} :=
            fun a ↦ Classical.choose (hmatch a)
          let φa : ∀ a : Fin q, La' a → U a :=
            fun a ↦ Classical.choose (Classical.choose_spec (hmatch a))
          have hspec_a := fun a ↦ Classical.choose_spec (Classical.choose_spec (hmatch a))
          let W₁ : Finset (Fin N₁) := Finset.univ.filter fun u ↦ ⟨u, rfl⟩ ∈ La' (vcol u)
          have hW₁_res : b₁ * (N₁ - W₁.card) ≤ N₁ := by
            have hpart_all : ∑ a : Fin q, Fintype.card {u : Fin N₁ // vcol u = a} = N₁ := by
              have h1 := (Finset.card_eq_sum_card_fiberwise (f := vcol) (s := Finset.univ)
                (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
              simpa [Fintype.card_subtype, Fintype.card_fin] using h1
            have hpart_W₁ : ∑ a : Fin q, (La' a).card = W₁.card := by
              have h1 := Finset.card_eq_sum_card_fiberwise (f := vcol) (s := W₁)
                (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
              rw [h1]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              refine Finset.card_bij (fun u _ ↦ u.val) (fun u hu ↦ ?_)
                (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
              · have ha_eq : vcol u.val = a := u.property
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha_eq⟩
                have haux : ∀ (b : Fin q) (hb : vcol u.val = b),
                    (⟨u.val, hb⟩ : {z : Fin N₁ // vcol z = b}) ∈ La' b →
                    (⟨u.val, rfl⟩ : {z : Fin N₁ // vcol z = vcol u.val}) ∈ La' (vcol u.val) := by
                  rintro _ rfl h; exact h
                exact haux a ha_eq hu
              · obtain ⟨huW, ha_eq⟩ := Finset.mem_filter.mp hu
                refine ⟨⟨u, ha_eq⟩, ?_, rfl⟩
                have huLa := (Finset.mem_filter.mp huW).right
                have haux : ∀ (b : Fin q) (hb : vcol u = b),
                    (⟨u, rfl⟩ : {z : Fin N₁ // vcol z = vcol u}) ∈ La' (vcol u) →
                    (⟨u, hb⟩ : {z : Fin N₁ // vcol z = b}) ∈ La' b := by
                  rintro _ rfl h; exact h
                exact haux a ha_eq huLa
            have hsub_le : N₁ - W₁.card ≤ q * d_def := by
              have hle_each : ∀ a : Fin q, (La' a).card ≤ Fintype.card {u : Fin N₁ // vcol u = a} :=
                fun a ↦ Finset.card_le_univ _
              have hsum_sub :
                  (∑ a : Fin q, (Fintype.card {u : Fin N₁ // vcol u = a} - (La' a).card)) +
                    ∑ a : Fin q, (La' a).card =
                  ∑ a : Fin q, Fintype.card {u : Fin N₁ // vcol u = a} := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ ↦ Nat.sub_add_cancel (hle_each a)
              have hsum_bd :
                  ∑ a : Fin q, (Fintype.card {u : Fin N₁ // vcol u = a} - (La' a).card) ≤
                    q * d_def := by
                calc ∑ a : Fin q, (Fintype.card {u : Fin N₁ // vcol u = a} - (La' a).card)
                    ≤ ∑ _a : Fin q, d_def := Finset.sum_le_sum fun a _ ↦ (hspec_a a).left
                  _ = q * d_def := by simp
              omega
            calc b₁ * (N₁ - W₁.card) ≤ b₁ * (q * d_def) := Nat.mul_le_mul_left b₁ hsub_le
              _ = a_eps * (N₁ / a_eps) := by dsimp only [a_eps, d_def]; ring
              _ ≤ N₁ := Nat.mul_div_le N₁ a_eps
          let ψ : W₁ → V₀ := fun u ↦
            (φa (vcol u.val) ⟨⟨u.val, rfl⟩, (Finset.mem_filter.mp u.property).right⟩).val
          have hψ_mem : ∀ u : W₁, ψ u ∈ U (vcol u.val) := fun u ↦
            (φa (vcol u.val) ⟨⟨u.val, rfl⟩, (Finset.mem_filter.mp u.property).right⟩).property
          have hψ_B : ∀ u : W₁, B u.val (ψ u).val.val := fun u ↦
            (hspec_a (vcol u.val)).right.right
              ⟨⟨u.val, rfl⟩, (Finset.mem_filter.mp u.property).right⟩
          have hψ_inj : Function.Injective ψ := by
            intro u v huv
            have hsame : vcol u.val = vcol v.val := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (hU_disj (Set.mem_univ (vcol u.val)) (Set.mem_univ (vcol v.val)) hne)
                (hψ_mem u) (huv ▸ hψ_mem v)
            have haux : ∀ (a b : Fin q) (_ : a = b) (x : La' a) (y : La' b),
                (φa a x).val = (φa b y).val → x.val.val = y.val.val := by
              rintro a _ rfl x y hxy
              exact congrArg (fun z : La' a ↦ z.val.val)
                ((hspec_a a).right.left (Subtype.ext hxy))
            exact Subtype.ext (haux (vcol u.val) (vcol v.val) hsame _ _ huv)
          have hrep_ex : ∀ x : S_surv, (Wbag x).Nonempty := fun x ↦
            Finset.card_pos.mp (by rw [hWbag_card x]; exact hw)
          let rep : S_surv → W := fun x ↦ (hrep_ex x).choose
          have hrep_mem : ∀ x : S_surv, rep x ∈ Wbag x := fun x ↦ (hrep_ex x).choose_spec
          have hrep_fst : ∀ x : S_surv, (finProdFinEquiv.symm (rep x).val).fst = x.val := fun x ↦
            (Finset.mem_filter.mp (hWbag_sub x (hrep_mem x))).right
          let Φ : W₁ → W := fun u ↦ rep (ψ u).val
          have hΦ_inj : Function.Injective Φ := by
            intro u v huv
            have h1 : (ψ u).val.val = (ψ v).val.val := by
              rw [← hrep_fst (ψ u).val, ← hrep_fst (ψ v).val]
              exact congrArg (fun w : W ↦ (finProdFinEquiv.symm w.val).fst) huv
            exact hψ_inj (Subtype.ext (Subtype.ext h1))
          have hΦ_adj : ∀ {u v : W₁}, (F₁.induce (W₁ : Set (Fin N₁))).Adj u v →
              (F.induce (W : Set (Fin N))).Adj (Φ u) (Φ v) ∧
                ∀ hadj : (F.induce (W : Set (Fin N))).Adj (Φ u) (Φ v),
                  c.get (Φ u) (Φ v) hadj ≠ i₀ := by
            intro u v huv
            have hcol_ne : vcol u.val ≠ vcol v.val := hvcol u.val v.val huv
            have hψ_ne : (ψ u).val.val ≠ (ψ v).val.val := fun h ↦
              hcol_ne (by
                have heq : ψ u = ψ v := Subtype.ext (Subtype.ext h)
                have := hψ_inj heq
                rw [this])
            have hH_adj : H.Adj (ψ u).val.val (ψ v).val.val :=
              ⟨hψ_ne, u.val, v.val, huv, hψ_B u, hψ_B v⟩
            have hadjF : (F.induce (W : Set (Fin N))).Adj (Φ u) (Φ v) := by
              change (strongProdComplete H R).Adj
                (finProdFinEquiv.symm (Φ u).val) (finProdFinEquiv.symm (Φ v).val)
              rw [strongProdComplete_adj]
              refine Or.inr ?_
              rw [hrep_fst (ψ u).val, hrep_fst (ψ v).val]
              exact hH_adj
            refine ⟨hadjF, fun hadj hget ↦ ?_⟩
            have hbip := hWbag_bip (ψ u).val (ψ v).val hH_adj
              (Φ u) (hrep_mem (ψ u).val) (Φ v) (hrep_mem (ψ v).val)
            dsimp only [fcol] at hbip
            simp only [hadj, ↓reduceDIte] at hbip
            rw [hget] at hbip
            exact hU_anti (vcol u.val) (vcol v.val) hcol_ne
              (ψ u) (hψ_mem u) (ψ v) (hψ_mem v) ⟨hH_adj, hbip.symm⟩
          have hpred_ex : ∀ j : Fin k₂, j ≠ i₀ → ∃ j' : Fin k₁, i₀.succAbove j' = j :=
            fun j hne ↦ Fin.exists_succAbove_eq hne
          let c₁ : (F₁.induce (W₁ : Set (Fin N₁))).EdgeLabeling (Fin k₁) :=
            SimpleGraph.EdgeLabeling.mk
              (fun u v huv ↦
                Classical.choose (hpred_ex (c.get (Φ u) (Φ v) (hΦ_adj huv).left)
                  ((hΦ_adj huv).right (hΦ_adj huv).left)))
              (fun u v huv ↦ by
                apply Fin.succAbove_right_injective (p := i₀)
                rw [Classical.choose_spec
                    (hpred_ex _ ((hΦ_adj huv.symm).right (hΦ_adj huv.symm).left)),
                  Classical.choose_spec (hpred_ex _ ((hΦ_adj huv).right (hΦ_adj huv).left))]
                exact (edgeLabeling_get_symm c (hΦ_adj huv).left).symm)
          obtain ⟨j₀, hj₀⟩ := hF₁_univ W₁ hW₁_res c₁
          refine ⟨i₀.succAbove j₀, fun s T hs hsn hT hdegT ↦ ?_⟩
          obtain ⟨g⟩ := hj₀ s T hs hsn hT hdegT
          refine ⟨⟨⟨fun p ↦ Φ (g p), fun {p q} hpq ↦ ?_⟩, hΦ_inj.comp g.injective⟩⟩
          have hg_adj := g.toHom.map_rel hpq
          rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hg_adj ⊢
          rcases hg_adj with ⟨hg_ed, hg_col⟩
          refine ⟨(hΦ_adj hg_ed).left, ?_⟩
          have hc1_eq : i₀.succAbove (c₁.get (g p) (g q) hg_ed) =
              c.get (Φ (g p)) (Φ (g q)) (hΦ_adj hg_ed).left :=
            Classical.choose_spec (hpred_ex _ ((hΦ_adj hg_ed).right (hΦ_adj hg_ed).left))
          change c.get (Φ (g p)) (Φ (g q)) (hΦ_adj hg_ed).left = i₀.succAbove j₀
          rw [← hc1_eq]
          exact congrArg i₀.succAbove hg_col

end

end PaperLib.SimpleGraph
