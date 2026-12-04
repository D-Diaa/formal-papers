module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TileFrame

/-!
# Tile External Wings and Concentric Ring Arcs

This module builds the reusable external wing geometry (`TileWings`, `wingN`, `wingSInf`,
`wingSFin`, `wingW`, `wingEFin`, `wingEInf`, `otherCols`) and half-ring / arch subsets
(`rightHalfRing`, `leftHalfRing`, `upperArchRing`, `lowerArchRing`) around a concentric ring
`tileRing R L r hr` inside a `(2 * S + 3)`-layer tile in middle column `m`.

## Main declarations

* `SimpleGraph.exists_ray_index_bound`
* `SimpleGraph.TileWings`, `SimpleGraph.buildTileWings`
* `SimpleGraph.wingN`, `SimpleGraph.wingSInf`, `SimpleGraph.wingSFin`
* `SimpleGraph.rightHalfRing`, `SimpleGraph.leftHalfRing`,
  `SimpleGraph.upperArchRing`, `SimpleGraph.lowerArchRing`
-/

@[expose] public section

namespace SimpleGraph

universe u

section RayBoundsAndHelpers

variable {V : Type u}

/-- Every finite vertex set has a uniform upper bound on all ray indices of vertices it contains
across a finite ray family `R : Fin K → G.Ray`. -/
theorem exists_ray_index_bound {G : SimpleGraph V} {K : ℕ} (R : Fin K → G.Ray)
    {A : Set V} (hA : A.Finite) :
    ∃ M : ℕ, ∀ (i : Fin K) (n : ℕ), (R i).1 n ∈ A → n ≤ M := by
  classical
  have hfin : ∀ i : Fin K, {n : ℕ | (R i).1 n ∈ A}.Finite := fun i ↦
    hA.preimage (R i).injective.injOn
  refine ⟨∑ i : Fin K, (hfin i).toFinset.sup id, fun i n hn ↦ ?_⟩
  have hmem : n ∈ (hfin i).toFinset := (hfin i).mem_toFinset.mpr hn
  have hle1 : n ≤ (hfin i).toFinset.sup id := Finset.le_sup (f := id) hmem
  have hle2 : (hfin i).toFinset.sup id ≤ ∑ j : Fin K, (hfin j).toFinset.sup id :=
    Finset.single_le_sum (f := fun j : Fin K ↦ (hfin j).toFinset.sup id)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hle1.trans hle2

/-- Any vertex of `L.horizInterval i j` lying on `R j` belongs to `L.node j`. -/
lemma CombLayer.mem_node_right_of_mem_horizInterval {G : SimpleGraph V} {K : ℕ}
    {R : Fin K → G.Ray} (L : CombLayer G R) {i j : Fin K} {n : ℕ}
    (hmem : (R j).1 n ∈ L.horizInterval i j) :
    (R j).1 n ∈ L.node j := by
  rcases hmem with hv | hv
  · simp only [Set.mem_iUnion] at hv
    obtain ⟨c, hc⟩ := hv
    have hcj : c.1 = j := by
      by_contra hne
      exact Set.disjoint_left.mp (L.node_disj_other_ray c.1 j hne) hc ⟨n, rfl⟩
    rw [hcj] at hc; exact hc
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨c, hc⟩ := hv
    have hcK : c.1.1 + 1 < K := Nat.lt_of_le_of_lt c.2.2 j.2
    have hbd : (R j).1 n = L.bStart c.1 hcK ∨ (R j).1 n = L.bEnd c.1 hcK := by
      by_contra hnot
      push Not at hnot
      exact L.bridge_int_disj_ray c.1 hcK j _ hc hnot.1 hnot.2 ⟨n, rfl⟩
    rcases hbd with heq | heq
    · have hnode : (R j).1 n ∈ L.node c.1 := heq ▸ L.bStart_mem c.1 hcK
      have hne : c.1 ≠ j := Fin.ne_of_lt (Fin.lt_def.mpr c.2.2)
      exact (Set.disjoint_left.mp (L.node_disj_other_ray c.1 j hne) hnode ⟨n, rfl⟩).elim
    · have hnode : (R j).1 n ∈ L.node ⟨c.1.1 + 1, hcK⟩ := heq ▸ L.bEnd_mem c.1 hcK
      have hcj : (⟨c.1.1 + 1, hcK⟩ : Fin K) = j := by
        by_contra hne
        exact Set.disjoint_left.mp (L.node_disj_other_ray _ j hne) hnode ⟨n, rfl⟩
      rw [hcj] at hnode; exact hnode

/-- Any vertex of `L.horizInterval i j` lying on `R i` belongs to `L.node i`. -/
lemma CombLayer.mem_node_left_of_mem_horizInterval {G : SimpleGraph V} {K : ℕ}
    {R : Fin K → G.Ray} (L : CombLayer G R) {i j : Fin K} {n : ℕ}
    (hmem : (R i).1 n ∈ L.horizInterval i j) :
    (R i).1 n ∈ L.node i := by
  rcases hmem with hv | hv
  · simp only [Set.mem_iUnion] at hv
    obtain ⟨c, hc⟩ := hv
    have hci : c.1 = i := by
      by_contra hne
      exact Set.disjoint_left.mp (L.node_disj_other_ray c.1 i hne) hc ⟨n, rfl⟩
    rw [hci] at hc; exact hc
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨c, hc⟩ := hv
    have hcK : c.1.1 + 1 < K := Nat.lt_of_le_of_lt c.2.2 j.2
    have hbd : (R i).1 n = L.bStart c.1 hcK ∨ (R i).1 n = L.bEnd c.1 hcK := by
      by_contra hnot
      push Not at hnot
      exact L.bridge_int_disj_ray c.1 hcK i _ hc hnot.1 hnot.2 ⟨n, rfl⟩
    rcases hbd with heq | heq
    · have hnode : (R i).1 n ∈ L.node c.1 := heq ▸ L.bStart_mem c.1 hcK
      have hci : c.1 = i := by
        by_contra hne
        exact Set.disjoint_left.mp (L.node_disj_other_ray c.1 i hne) hnode ⟨n, rfl⟩
      rw [hci] at hnode; exact hnode
    · have hnode : (R i).1 n ∈ L.node ⟨c.1.1 + 1, hcK⟩ := heq ▸ L.bEnd_mem c.1 hcK
      have hne : (⟨c.1.1 + 1, hcK⟩ : Fin K) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; have := c.2.1; omega
      exact (Set.disjoint_left.mp (L.node_disj_other_ray _ i hne) hnode ⟨n, rfl⟩).elim

/-- The intersection of `L.horizInterval i j` and `L.horizInterval j k` is contained in
`L.node j`. -/
lemma CombLayer.horizInterval_inter_eq_node {G : SimpleGraph V} {K : ℕ}
    {R : Fin K → G.Ray} (L : CombLayer G R) {i j k : Fin K} :
    L.horizInterval i j ∩ L.horizInterval j k ⊆ L.node j := by
  intro v ⟨hv₁, hv₂⟩
  by_contra hvnot
  rcases hv₁ with h₁ | h₁
  · simp only [Set.mem_iUnion] at h₁
    obtain ⟨c, hc⟩ := h₁
    have hc_lt : c.1.1 < j.1 := by
      have hne : c.1 ≠ j := fun h ↦ hvnot (h ▸ hc)
      have := c.2.2; exact lt_of_le_of_ne this (fun heq ↦ hne (Fin.ext heq))
    rcases hv₂ with h₂ | h₂
    · simp only [Set.mem_iUnion] at h₂
      obtain ⟨d, hd⟩ := h₂
      have hne : c.1 ≠ d.1 := fun h ↦ by have := congrArg Fin.val h; have := d.2.1; omega
      exact Set.disjoint_left.mp (L.node_pairwise_disj hne) hc hd
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h₂
      obtain ⟨d, hd⟩ := h₂
      have hdK : d.1.1 + 1 < K := Nat.lt_of_le_of_lt d.2.2 k.2
      have hne1 : v ≠ L.bStart d.1 hdK := fun h ↦ by
        have hmem : v ∈ L.node d.1 := h ▸ L.bStart_mem d.1 hdK
        have hcd : c.1 ≠ d.1 := fun heq ↦ by have := congrArg Fin.val heq; have := d.2.1; omega
        exact Set.disjoint_left.mp (L.node_pairwise_disj hcd) hc hmem
      have hne2 : v ≠ L.bEnd d.1 hdK := fun h ↦ by
        have hmem : v ∈ L.node ⟨d.1.1 + 1, hdK⟩ := h ▸ L.bEnd_mem d.1 hdK
        have hcd : c.1 ≠ ⟨d.1.1 + 1, hdK⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; have := d.2.1; omega
        exact Set.disjoint_left.mp (L.node_pairwise_disj hcd) hc hmem
      exact L.bridge_int_disj_node d.1 hdK c.1 v hd hne1 hne2 hc
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h₁
    obtain ⟨c, hc⟩ := h₁
    have hcK : c.1.1 + 1 < K := Nat.lt_of_le_of_lt c.2.2 j.2
    rcases hv₂ with h₂ | h₂
    · simp only [Set.mem_iUnion] at h₂
      obtain ⟨d, hd⟩ := h₂
      have hne1 : v ≠ L.bStart c.1 hcK := fun h ↦ by
        have hmem : v ∈ L.node c.1 := h ▸ L.bStart_mem c.1 hcK
        have hcd : c.1 ≠ d.1 := fun heq ↦ by
          have := congrArg Fin.val heq; have := c.2.2; have := d.2.1; omega
        exact Set.disjoint_left.mp (L.node_pairwise_disj hcd) hmem hd
      have hne2 : v ≠ L.bEnd c.1 hcK := fun h ↦ by
        have hmem : v ∈ L.node ⟨c.1.1 + 1, hcK⟩ := h ▸ L.bEnd_mem c.1 hcK
        have hd_gt : j.1 < d.1.1 := by
          have hne : d.1 ≠ j := fun heq ↦ hvnot (heq ▸ hd)
          exact lt_of_le_of_ne d.2.1 (fun heq ↦ hne (Fin.ext heq.symm))
        have hcd : (⟨c.1.1 + 1, hcK⟩ : Fin K) ≠ d.1 := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; have := c.2.2; omega
        exact Set.disjoint_left.mp (L.node_pairwise_disj hcd) hmem hd
      exact L.bridge_int_disj_node c.1 hcK d.1 v hc hne1 hne2 hd
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h₂
      obtain ⟨d, hd⟩ := h₂
      have hdK : d.1.1 + 1 < K := Nat.lt_of_le_of_lt d.2.2 k.2
      have hcd : c.1 ≠ d.1 := fun heq ↦ by
        have := congrArg Fin.val heq; have := c.2.2; have := d.2.1; omega
      obtain ⟨hbd1, hbd2⟩ := L.bridge_int_pairwise_disj c.1 hcK d.1 hdK hcd v hc hd
      rcases hbd1 with rfl | rfl
      · rcases hbd2 with heq | heq
        · have h1 := L.bStart_mem c.1 hcK
          have h2 : L.bStart c.1 hcK ∈ L.node d.1 := heq ▸ L.bStart_mem d.1 hdK
          exact Set.disjoint_left.mp (L.node_pairwise_disj hcd) h1 h2
        · have h1 := L.bStart_mem c.1 hcK
          have h2 : L.bStart c.1 hcK ∈ L.node ⟨d.1.1 + 1, hdK⟩ := heq ▸ L.bEnd_mem d.1 hdK
          have hne : c.1 ≠ ⟨d.1.1 + 1, hdK⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; have := c.2.2; have := d.2.1; omega
          exact Set.disjoint_left.mp (L.node_pairwise_disj hne) h1 h2
      · rcases hbd2 with heq | heq
        · have h1 := L.bEnd_mem c.1 hcK
          have h2 : L.bEnd c.1 hcK ∈ L.node d.1 := heq ▸ L.bStart_mem d.1 hdK
          have heq_idx : (⟨c.1.1 + 1, hcK⟩ : Fin K) = d.1 := by
            by_contra hne
            exact Set.disjoint_left.mp (L.node_pairwise_disj hne) h1 h2
          have hdj : d.1 = j := Fin.ext (by
            have := congrArg Fin.val heq_idx; dsimp at this; have := c.2.2; have := d.2.1; omega)
          rw [hdj] at h2
          exact hvnot h2
        · have h1 := L.bEnd_mem c.1 hcK
          have h2 : L.bEnd c.1 hcK ∈ L.node ⟨d.1.1 + 1, hdK⟩ := heq ▸ L.bEnd_mem d.1 hdK
          have hne : (⟨c.1.1 + 1, hcK⟩ : Fin K) ≠ ⟨d.1.1 + 1, hdK⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; have := c.2.2; have := d.2.1; omega
          exact Set.disjoint_left.mp (L.node_pairwise_disj hne) h1 h2

end RayBoundsAndHelpers

/-! ### 1. Reusable External Wings Around a Concentric Ring `tileRing R L r hr` -/

section TileWingsSection

variable {V : Type u}

/-- Packaged external wing geometry around a concentric ring `tileRing R L r hr` (`1 ≤ r ≤ S`)
inside a `(2 * S + 3)`-layer tile in middle column `m`. -/
structure TileWings (G : SimpleGraph V) {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (r : ℕ) (hr : r ≤ S) (F : Set V) (n₀ : ℕ) where
  /-- Endpoint of the left touch path on layer `0` right before `(L 0).node (m, S + 1)`. -/
  xL : V
  /-- Vertex in `(L 0).node (m, S + 1)` adjacent to `xL`. -/
  wL : V
  /-- Touch path on layer `0` from West `(m, 0)` to `xL` avoiding `(L 0).node (m, S + 1)`. -/
  pTouchL : G.Walk ((R (colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega))).1
    (L ⟨0, by omega⟩).lo) xL
  wL_mem : wL ∈ (L ⟨0, by omega⟩).node
    (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))
  adj_xL_wL : G.Adj xL wL
  pTouchL_sub : ∀ z ∈ pTouchL.support,
    z ∈ (L ⟨0, by omega⟩).horizInterval
      (colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega))
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))
  pTouchL_avoid : ∀ z ∈ pTouchL.support,
    z ∉ (L ⟨0, by omega⟩).node
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))
  /-- Endpoint of the right touch path on layer `0` right before `(L 0).node (m, S + 1)`. -/
  xR : V
  /-- Vertex in `(L 0).node (m, S + 1)` adjacent to `xR`. -/
  wR : V
  /-- Touch path on layer `0` from East `(m, 2*S+2)` to `xR` avoiding `(L 0).node (m, S + 1)`. -/
  pTouchR : G.Walk ((R (colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega))).1
    (L ⟨0, by omega⟩).lo) xR
  wR_mem : wR ∈ (L ⟨0, by omega⟩).node
    (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))
  adj_xR_wR : G.Adj xR wR
  pTouchR_sub : ∀ z ∈ pTouchR.support,
    z ∈ (L ⟨0, by omega⟩).horizInterval
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega))
  pTouchR_avoid : ∀ z ∈ pTouchR.support,
    z ∉ (L ⟨0, by omega⟩).node
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))
  /-- Endpoint of the West arm on layer `S + 1` right before `tileRing R L r hr`. -/
  xW : V
  /-- Vertex of `tileRing R L r hr` on ray `(m, S + 1 - r)` adjacent to `xW`. -/
  vW : V
  /-- Ray index of `vW` on ray `(m, S + 1 - r)`. -/
  nW : ℕ
  /-- West arm on middle layer `S + 1` from `(m, 0)` to `xW` avoiding `tileRing R L r hr`. -/
  pArmW : G.Walk ((R (colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega))).1
    (L ⟨S + 1, by omega⟩).lo) xW
  vW_eq : vW = (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega))).1 nW
  nW_lo : (L ⟨S + 1, by omega⟩).lo ≤ nW
  nW_hi : nW ≤ (L ⟨S + 1, by omega⟩).hi
  vW_mem_ring : vW ∈ tileRing R L r hr
  adj_xW_vW : G.Adj xW vW
  pArmW_sub : ∀ z ∈ pArmW.support,
    z ∈ (L ⟨S + 1, by omega⟩).horizInterval
      (colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega))
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega))
  pArmW_avoid : ∀ z ∈ pArmW.support, z ∉ tileRing R L r hr
  /-- Endpoint of the East arm on layer `S + 1` right before `tileRing R L r hr`. -/
  xE : V
  /-- Vertex of `tileRing R L r hr` on ray `(m, S + 1 + r)` adjacent to `xE`. -/
  vE : V
  /-- Ray index of `vE` on ray `(m, S + 1 + r)`. -/
  nE : ℕ
  /-- East arm on middle layer `S + 1` from `(m, 2*S+2)` to `xE` avoiding `tileRing R L r hr`. -/
  pArmE : G.Walk ((R (colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega))).1
    (L ⟨S + 1, by omega⟩).lo) xE
  vE_eq : vE = (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega))).1 nE
  nE_lo : (L ⟨S + 1, by omega⟩).lo ≤ nE
  nE_hi : nE ≤ (L ⟨S + 1, by omega⟩).hi
  vE_mem_ring : vE ∈ tileRing R L r hr
  adj_xE_vE : G.Adj xE vE
  pArmE_sub : ∀ z ∈ pArmE.support,
    z ∈ (L ⟨S + 1, by omega⟩).horizInterval
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega))
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega))
  pArmE_avoid : ∀ z ∈ pArmE.support, z ∉ tileRing R L r hr

/-- North connector wing above `tileRing R L r hr`. -/
def wingN {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) (n₀ : ℕ) : Set V :=
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  raySeg (R oM) (n₀ + 1) ((L ⟨S + 1 - r, by omega⟩).lo - 1) ∪ (L ⟨0, by omega⟩).node oM

/-- Infinite South ray tail strictly below `tileRing R L r hr`. -/
def wingSInf {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) : Set V :=
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  {v | ∃ n, (L ⟨S + 1 + r, by omega⟩).hi < n ∧ (R oM).1 n = v}

/-- Finite South connector wing below `tileRing R L r hr` up to `hi`. -/
def wingSFin {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) (hi : ℕ) : Set V :=
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  raySeg (R oM) ((L ⟨S + 1 + r, by omega⟩).hi + 1) hi

/-- West connector wing outside `tileRing R L r hr`. -/
def TileWings.wingW {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) : Set V :=
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  raySeg (R oW) (n₀ + 1) (L ⟨S + 1, by omega⟩).lo ∪
    {v | v ∈ W.pTouchL.support} ∪ {v | v ∈ W.pArmW.support}

/-- Finite East connector wing (entry + exit up to `hi`) outside `tileRing R L r hr`. -/
def TileWings.wingEFin {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) (hi : ℕ) : Set V :=
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  raySeg (R oE) (n₀ + 1) hi ∪ {v | v ∈ W.pTouchR.support} ∪ {v | v ∈ W.pArmE.support}

/-- Infinite East target wing outside `tileRing R L r hr` (used as hit target in Case A). -/
def TileWings.wingEInf {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) : Set V :=
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  {v | ∃ n, n₀ < n ∧ (R oE).1 n = v} ∪ {v | v ∈ W.pTouchR.support} ∪ {v | v ∈ W.pArmE.support}

/-- Union of all rays in columns strictly different from the middle column `m`. -/
def otherCols {G : SimpleGraph V} {m W : ℕ} (R : Fin ((2 * m + 1) * W) → G.Ray) : Set V :=
  {v | ∃ (c : Fin (2 * m + 1)) (o : Fin W), c.1 ≠ m ∧
    v ∈ Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1}

@[simp]
lemma mem_otherCols_iff {G : SimpleGraph V} {m W : ℕ} {R : Fin ((2 * m + 1) * W) → G.Ray}
    {v : V} :
    v ∈ otherCols R ↔ ∃ (c : Fin (2 * m + 1)) (o : Fin W), c.1 ≠ m ∧
      v ∈ Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1 := Iff.rfl

@[simp]
lemma mem_wingSInf_iff {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {v : V} :
    v ∈ wingSInf R L r hr ↔
      ∃ n, (L ⟨S + 1 + r, by omega⟩).hi < n ∧
        (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1 n = v := Iff.rfl

/-- Construct `TileWings` around `tileRing R L r hr` (`1 ≤ r ≤ S`). -/
noncomputable def buildTileWings {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (r : ℕ) (hr1 : 1 ≤ r) (hrS : r ≤ S) (F : Set V) (n₀ : ℕ) :
    TileWings G R L r hrS F n₀ := by
  classical
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  let t0 : Fin (2 * S + 3) := ⟨0, by omega⟩
  let tTop : Fin (2 * S + 3) := ⟨S + 1 - r, by omega⟩
  let tMid : Fin (2 * S + 3) := ⟨S + 1, by omega⟩
  let tBot : Fin (2 * S + 3) := ⟨S + 1 + r, by omega⟩
  have hL0_WM : ∃ p : G.Walk ((R oW).1 (L t0).lo) ((R oM).1 (L t0).lo),
      ∀ z ∈ p.support, z ∈ (L t0).horizInterval oW oM := by
    obtain ⟨p, -, hp⟩ := (L t0).exists_horizPath
      (le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega)))
      ((L t0).raySeg_sub_node oW ⟨(L t0).lo, le_rfl, (L t0).lo_le_hi, rfl⟩)
      ((L t0).raySeg_sub_node oM ⟨(L t0).lo, le_rfl, (L t0).lo_le_hi, rfl⟩)
    exact ⟨p, hp⟩
  have hTL : ∃ (xL wL : V) (p : G.Walk ((R oW).1 (L t0).lo) xL),
      wL ∈ (L t0).node oM ∧ G.Adj xL wL ∧
      (∀ z ∈ p.support, z ∈ (L t0).horizInterval oW oM) ∧
      (∀ z ∈ p.support, z ∉ (L t0).node oM) := by
    obtain ⟨p₀, hp₀⟩ := hL0_WM
    have ha : (R oW).1 (L t0).lo ∉ (L t0).node oM := by
      have hne : oM ≠ oW := Fin.ne_of_gt (colRay_lt_of_offset_lt _ _ _ (by omega))
      exact fun h ↦ Set.disjoint_left.mp ((L t0).node_disj_other_ray oM oW hne) h ⟨_, rfl⟩
    have hb : (R oM).1 (L t0).lo ∈ (L t0).node oM :=
      (L t0).raySeg_sub_node oM ⟨(L t0).lo, le_rfl, (L t0).lo_le_hi, rfl⟩
    obtain ⟨x, w, q, hw, -, hxw, -, hq_sub, hq_avoid⟩ :=
      walk_prefix_before_hit p₀ ((L t0).node oM) ha hb
    exact ⟨x, w, q, hw, hxw, fun z hz ↦ hp₀ z (hq_sub z hz), hq_avoid⟩
  have hTR : ∃ (xR wR : V) (p : G.Walk ((R oE).1 (L t0).lo) xR),
      wR ∈ (L t0).node oM ∧ G.Adj xR wR ∧
      (∀ z ∈ p.support, z ∈ (L t0).horizInterval oM oE) ∧
      (∀ z ∈ p.support, z ∉ (L t0).node oM) := by
    obtain ⟨p₀, -, hp₀⟩ := (L t0).exists_horizPath
      (le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega)))
      ((L t0).raySeg_sub_node oM ⟨(L t0).lo, le_rfl, (L t0).lo_le_hi, rfl⟩)
      ((L t0).raySeg_sub_node oE ⟨(L t0).lo, le_rfl, (L t0).lo_le_hi, rfl⟩)
    have ha : (R oE).1 (L t0).lo ∉ (L t0).node oM := by
      have hne : oM ≠ oE := Fin.ne_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
      exact fun h ↦ Set.disjoint_left.mp ((L t0).node_disj_other_ray oM oE hne) h ⟨_, rfl⟩
    have hb : (R oM).1 (L t0).lo ∈ (L t0).node oM :=
      (L t0).raySeg_sub_node oM ⟨(L t0).lo, le_rfl, (L t0).lo_le_hi, rfl⟩
    obtain ⟨x, w, q, hw, -, hxw, -, hq_sub, hq_avoid⟩ :=
      walk_prefix_before_hit p₀.reverse ((L t0).node oM) ha hb
    refine ⟨x, w, q, hw, hxw, fun z hz ↦ ?_, hq_avoid⟩
    have hz' := hq_sub z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz'
    exact hp₀ z hz'
  have hlo_mid : (L tTop).lo ≤ (L tMid).lo := by
    have h1 := hord tTop tMid (Fin.lt_def.mpr (by dsimp [tTop, tMid]; omega))
    have h2 := (L tTop).lo_le_hi; omega
  have hhi_mid : (L tMid).lo ≤ (L tBot).hi := by
    have h1 := hord tMid tBot (Fin.lt_def.mpr (by dsimp [tMid, tBot]; omega))
    have h2 := (L tMid).lo_le_hi; have h3 := (L tBot).lo_le_hi; omega
  have hAW : ∃ (xW vW : V) (nW : ℕ) (p : G.Walk ((R oW).1 (L tMid).lo) xW),
      vW = (R oL).1 nW ∧ (L tMid).lo ≤ nW ∧ nW ≤ (L tMid).hi ∧
      vW ∈ tileRing R L r hrS ∧ G.Adj xW vW ∧
      (∀ z ∈ p.support, z ∈ (L tMid).horizInterval oW oL) ∧
      (∀ z ∈ p.support, z ∉ tileRing R L r hrS) := by
    obtain ⟨p₀, -, hp₀⟩ := (L tMid).exists_horizPath
      (le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega)))
      ((L tMid).raySeg_sub_node oW ⟨(L tMid).lo, le_rfl, (L tMid).lo_le_hi, rfl⟩)
      ((L tMid).raySeg_sub_node oL ⟨(L tMid).lo, le_rfl, (L tMid).lo_le_hi, rfl⟩)
    have ha : (R oW).1 (L tMid).lo ∉ tileRing R L r hrS := by
      have hdisj := tileRing_disjoint_ray hR L hrS (k := oW)
        (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))
      exact fun h ↦ Set.disjoint_left.mp hdisj h ⟨_, rfl⟩
    have hb : (R oL).1 (L tMid).lo ∈ tileRing R L r hrS :=
      .inl (.inr ⟨(L tMid).lo, hlo_mid, hhi_mid, rfl⟩)
    obtain ⟨x, v, q, hv_ring, hv_supp, hxv, -, hq_sub, hq_avoid⟩ :=
      walk_prefix_before_hit p₀ (tileRing R L r hrS) ha hb
    have hv_hi : v ∈ (L tMid).horizInterval oW oL := hp₀ v hv_supp
    have hv_on_oL : v ∈ raySeg (R oL) (L tTop).lo (L tBot).hi := by
      rcases hv_ring with ((hvT | hvB) | hvL) | hvR
      · exfalso
        exact Set.disjoint_left.mp
          ((hpw (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [tTop, tMid]; omega)))).mono
            ((L tMid).horizInterval_subset_verts oW oL)
            ((L tTop).horizInterval_subset_verts oL oR)) hv_hi hvT
      · exfalso
        exact Set.disjoint_left.mp
          ((hpw (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [tMid, tBot]; omega)))).mono
            ((L tMid).horizInterval_subset_verts oW oL)
            ((L tBot).horizInterval_subset_verts oL oR)) hv_hi hvB
      · exact hvL
      · exfalso
        exact Set.disjoint_left.mp
          (((L tMid).horizInterval_disj_ray (i := oW) (j := oL) (k := oR)
            (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))).mono_right
            (raySeg_subset_range _ _ _)) hv_hi hvR
    obtain ⟨nW, -, -, rfl⟩ := hv_on_oL
    have hnW := (L tMid).horizInterval_inter_ray hv_hi
    exact ⟨x, (R oL).1 nW, nW, q, rfl, hnW.2.2.1, hnW.2.2.2, hv_ring, hxv,
      fun z hz ↦ hp₀ z (hq_sub z hz), hq_avoid⟩
  have hAE : ∃ (xE vE : V) (nE : ℕ) (p : G.Walk ((R oE).1 (L tMid).lo) xE),
      vE = (R oR).1 nE ∧ (L tMid).lo ≤ nE ∧ nE ≤ (L tMid).hi ∧
      vE ∈ tileRing R L r hrS ∧ G.Adj xE vE ∧
      (∀ z ∈ p.support, z ∈ (L tMid).horizInterval oR oE) ∧
      (∀ z ∈ p.support, z ∉ tileRing R L r hrS) := by
    obtain ⟨p₀, -, hp₀⟩ := (L tMid).exists_horizPath
      (le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega)))
      ((L tMid).raySeg_sub_node oR ⟨(L tMid).lo, le_rfl, (L tMid).lo_le_hi, rfl⟩)
      ((L tMid).raySeg_sub_node oE ⟨(L tMid).lo, le_rfl, (L tMid).lo_le_hi, rfl⟩)
    have ha : (R oE).1 (L tMid).lo ∉ tileRing R L r hrS := by
      have hdisj := tileRing_disjoint_ray hR L hrS (k := oE)
        (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))
      exact fun h ↦ Set.disjoint_left.mp hdisj h ⟨_, rfl⟩
    have hb : (R oR).1 (L tMid).lo ∈ tileRing R L r hrS :=
      .inr ⟨(L tMid).lo, hlo_mid, hhi_mid, rfl⟩
    obtain ⟨x, v, q, hv_ring, hv_supp, hxv, -, hq_sub, hq_avoid⟩ :=
      walk_prefix_before_hit p₀.reverse (tileRing R L r hrS) ha hb
    have hv_hi : v ∈ (L tMid).horizInterval oR oE := by
      rw [Walk.support_reverse, List.mem_reverse] at hv_supp
      exact hp₀ v hv_supp
    have hv_on_oR : v ∈ raySeg (R oR) (L tTop).lo (L tBot).hi := by
      rcases hv_ring with ((hvT | hvB) | hvL) | hvR
      · exfalso
        exact Set.disjoint_left.mp
          ((hpw (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [tTop, tMid]; omega)))).mono
            ((L tMid).horizInterval_subset_verts oR oE)
            ((L tTop).horizInterval_subset_verts oL oR)) hv_hi hvT
      · exfalso
        exact Set.disjoint_left.mp
          ((hpw (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [tMid, tBot]; omega)))).mono
            ((L tMid).horizInterval_subset_verts oR oE)
            ((L tBot).horizInterval_subset_verts oL oR)) hv_hi hvB
      · exfalso
        exact Set.disjoint_left.mp
          (((L tMid).horizInterval_disj_ray (i := oR) (j := oE) (k := oL)
            (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).mono_right
            (raySeg_subset_range _ _ _)) hv_hi hvL
      · exact hvR
    obtain ⟨nE, -, -, rfl⟩ := hv_on_oR
    have hnE := (L tMid).horizInterval_inter_ray hv_hi
    refine ⟨x, (R oR).1 nE, nE, q, rfl, hnE.2.2.1, hnE.2.2.2, hv_ring, hxv, fun z hz ↦ ?_, hq_avoid⟩
    have hz' := hq_sub z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz'
    exact hp₀ z hz'
  exact
    { xL := hTL.choose
      wL := hTL.choose_spec.choose
      pTouchL := hTL.choose_spec.choose_spec.choose
      wL_mem := hTL.choose_spec.choose_spec.choose_spec.1
      adj_xL_wL := hTL.choose_spec.choose_spec.choose_spec.2.1
      pTouchL_sub := hTL.choose_spec.choose_spec.choose_spec.2.2.1
      pTouchL_avoid := hTL.choose_spec.choose_spec.choose_spec.2.2.2
      xR := hTR.choose
      wR := hTR.choose_spec.choose
      pTouchR := hTR.choose_spec.choose_spec.choose
      wR_mem := hTR.choose_spec.choose_spec.choose_spec.1
      adj_xR_wR := hTR.choose_spec.choose_spec.choose_spec.2.1
      pTouchR_sub := hTR.choose_spec.choose_spec.choose_spec.2.2.1
      pTouchR_avoid := hTR.choose_spec.choose_spec.choose_spec.2.2.2
      xW := hAW.choose
      vW := hAW.choose_spec.choose
      nW := hAW.choose_spec.choose_spec.choose
      pArmW := hAW.choose_spec.choose_spec.choose_spec.choose
      vW_eq := hAW.choose_spec.choose_spec.choose_spec.choose_spec.1
      nW_lo := hAW.choose_spec.choose_spec.choose_spec.choose_spec.2.1
      nW_hi := hAW.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      vW_mem_ring := hAW.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
      adj_xW_vW := hAW.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      pArmW_sub := hAW.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      pArmW_avoid := hAW.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2
      xE := hAE.choose
      vE := hAE.choose_spec.choose
      nE := hAE.choose_spec.choose_spec.choose
      pArmE := hAE.choose_spec.choose_spec.choose_spec.choose
      vE_eq := hAE.choose_spec.choose_spec.choose_spec.choose_spec.1
      nE_lo := hAE.choose_spec.choose_spec.choose_spec.choose_spec.2.1
      nE_hi := hAE.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      vE_mem_ring := hAE.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
      adj_xE_vE := hAE.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      pArmE_sub := hAE.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      pArmE_avoid := hAE.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2 }

end TileWingsSection

/-! ### 2. Properties of the Wings (Finiteness, Connectivity, Disjointness) -/

section WingProperties

variable {V : Type u}

lemma wingN_finite {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) (n₀ : ℕ) :
    (wingN R L r hr n₀).Finite :=
  (raySeg_finite _ _ _).union ((L _).node_fin _)

lemma wingSFin_finite {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) (hi : ℕ) :
    (wingSFin R L r hr hi).Finite :=
  raySeg_finite _ _ _

lemma TileWings.wingW_finite {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) : W.wingW.Finite :=
  ((raySeg_finite _ _ _).union W.pTouchL.support.finite_toSet).union W.pArmW.support.finite_toSet

lemma TileWings.wingEFin_finite {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) (hi : ℕ) : (W.wingEFin hi).Finite :=
  ((raySeg_finite _ _ _).union W.pTouchR.support.finite_toSet).union W.pArmE.support.finite_toSet

lemma wingN_connected {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) {n₀ : ℕ}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr : r ≤ S) :
    (G.induce (wingN R L r hr n₀)).Connected := by
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  have h1 := hlo ⟨0, by omega⟩
  have h2 := hord ⟨0, by omega⟩ ⟨S + 1 - r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h3 := (L ⟨0, by omega⟩).lo_le_hi
  refine connected_induce_union_of_inter (connected_induce_raySeg (R oM) (by omega))
    ((L ⟨0, by omega⟩).node_conn oM) ⟨(R oM).1 (L ⟨0, by omega⟩).lo,
      ⟨(L ⟨0, by omega⟩).lo, by omega, by omega, rfl⟩,
      (L ⟨0, by omega⟩).raySeg_sub_node oM ⟨(L ⟨0, by omega⟩).lo, le_rfl, h3, rfl⟩⟩

lemma TileWings.wingW_connected {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (W : TileWings G R L r hr F n₀) :
    (G.induce W.wingW).Connected := by
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  have h1 := hlo ⟨0, by omega⟩
  have h2 := hord ⟨0, by omega⟩ ⟨S + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h3 := (L ⟨0, by omega⟩).lo_le_hi
  have hseg := connected_induce_raySeg (R oW) (lo := n₀ + 1) (hi := (L ⟨S + 1, by omega⟩).lo)
    (by omega)
  have hu1 := connected_induce_union_of_inter hseg (connected_induce_walk_support W.pTouchL)
    ⟨(R oW).1 (L ⟨0, by omega⟩).lo, ⟨_, by omega, by omega, rfl⟩, W.pTouchL.start_mem_support⟩
  exact connected_induce_union_of_inter hu1 (connected_induce_walk_support W.pArmW)
    ⟨(R oW).1 (L ⟨S + 1, by omega⟩).lo, .inl ⟨_, by omega, le_rfl, rfl⟩, W.pArmW.start_mem_support⟩

lemma TileWings.wingEFin_connected {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (W : TileWings G R L r hr F n₀) {hi : ℕ} (hhi : (L ⟨S + 1, by omega⟩).lo ≤ hi) :
    (G.induce (W.wingEFin hi)).Connected := by
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  have h1 := hlo ⟨0, by omega⟩
  have h2 := hord ⟨0, by omega⟩ ⟨S + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h3 := (L ⟨0, by omega⟩).lo_le_hi
  have hseg := connected_induce_raySeg (R oE) (lo := n₀ + 1) (hi := hi) (by omega)
  have hu1 := connected_induce_union_of_inter hseg (connected_induce_walk_support W.pTouchR)
    ⟨(R oE).1 (L ⟨0, by omega⟩).lo, ⟨_, by omega, by omega, rfl⟩, W.pTouchR.start_mem_support⟩
  exact connected_induce_union_of_inter hu1 (connected_induce_walk_support W.pArmE)
    ⟨(R oE).1 (L ⟨S + 1, by omega⟩).lo, .inl ⟨_, by omega, hhi, rfl⟩, W.pArmE.start_mem_support⟩

lemma wingN_disj_F {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {F : Set V} {n₀ : ℕ}
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F) (r : ℕ) (hr : r ≤ S) :
    Disjoint (wingN R L r hr n₀) F := by
  rw [wingN, Set.disjoint_union_left]
  refine ⟨?_, (hdisjF ⟨0, by omega⟩).mono_left fun v hv ↦
    Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨_, hv⟩)⟩
  rw [Set.disjoint_left]
  rintro _ ⟨n, hn, -, rfl⟩ hf
  exact hF_tail _ n (by omega) hf

lemma wingSInf_disj_F {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {F : Set V} {n₀ : ℕ}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F) (r : ℕ) (hr : r ≤ S) :
    Disjoint (wingSInf R L r hr) F := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, hn, rfl⟩ hf
  have h1 := hlo ⟨S + 1 + r, by omega⟩
  have h2 := (L ⟨S + 1 + r, by omega⟩).lo_le_hi
  exact hF_tail _ n (by omega) hf

lemma TileWings.wingW_disj_F {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    (W : TileWings G R L r hr F n₀) : Disjoint W.wingW F := by
  rw [TileWings.wingW, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨n, hn, -, rfl⟩ hf; exact hF_tail _ n (by omega) hf
  · exact (hdisjF ⟨0, by omega⟩).mono_left fun z hz ↦
      (L ⟨0, by omega⟩).horizInterval_subset_verts _ _ (W.pTouchL_sub z hz)
  · exact (hdisjF ⟨S + 1, by omega⟩).mono_left fun z hz ↦
      (L ⟨S + 1, by omega⟩).horizInterval_subset_verts _ _ (W.pArmW_sub z hz)

lemma TileWings.wingEInf_disj_F {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    (W : TileWings G R L r hr F n₀) : Disjoint W.wingEInf F := by
  rw [TileWings.wingEInf, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨n, hn, rfl⟩ hf; exact hF_tail _ n hn hf
  · exact (hdisjF ⟨0, by omega⟩).mono_left fun z hz ↦
      (L ⟨0, by omega⟩).horizInterval_subset_verts _ _ (W.pTouchR_sub z hz)
  · exact (hdisjF ⟨S + 1, by omega⟩).mono_left fun z hz ↦
      (L ⟨S + 1, by omega⟩).horizInterval_subset_verts _ _ (W.pArmE_sub z hz)

lemma TileWings.wingEFin_subset_wingEInf {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) (hi : ℕ) : W.wingEFin hi ⊆ W.wingEInf := by
  rintro v ((⟨n, hn, -, rfl⟩ | h) | h)
  · exact .inl (.inl ⟨n, by omega, rfl⟩)
  · exact .inl (.inr h)
  · exact .inr h

lemma wingSFin_subset_wingSInf {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S} (hi : ℕ) :
    wingSFin R L r hr hi ⊆ wingSInf R L r hr := by
  rintro _ ⟨n, hn, -, rfl⟩
  exact ⟨n, by omega, rfl⟩

/-- Any vertex of `wingN`, `wingSInf`, `wingW`, or `wingEInf` lying on `R k` must have `k` in
column `m` (hence all four wings are disjoint from `otherCols`). -/
lemma wingN_disj_otherCol {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) (n₀ : ℕ)
    (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)) (hc : c.1 ≠ m) :
    Disjoint (wingN R L r hr n₀)
      (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := by
  have hne : colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega) ≠
      colRay (m := m) c.1 c.2 o.1 o.2 := fun h ↦ by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · exact ne_of_gt (colRay_lt_of_col_lt _ _ _ _ hlt) h
    · exact ne_of_lt (colRay_lt_of_col_lt _ _ _ _ hgt) h
  rw [wingN, Set.disjoint_union_left]
  exact ⟨(hR hne).mono_left (raySeg_subset_range _ _ _),
    (L ⟨0, by omega⟩).node_disj_other_ray _ _ hne⟩

lemma rayTail_subset_range {G : SimpleGraph V} (r : G.Ray) (k : ℕ) :
    {v : V | ∃ n, k < n ∧ r.1 n = v} ⊆ Set.range r.1 :=
  fun _ ⟨n, _, h⟩ ↦ ⟨n, h⟩

lemma wingSInf_disj_otherCol {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S)
    (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)) (hc : c.1 ≠ m) :
    Disjoint (wingSInf R L r hr)
      (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := by
  have hne : colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega) ≠
      colRay (m := m) c.1 c.2 o.1 o.2 := fun h ↦ by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · exact ne_of_gt (colRay_lt_of_col_lt _ _ _ _ hlt) h
    · exact ne_of_lt (colRay_lt_of_col_lt _ _ _ _ hgt) h
  exact (hR hne).mono_left (rayTail_subset_range _ _)

lemma TileWings.wingW_disj_ray_ge_oM {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S}
    {F : Set V} {n₀ : ℕ} (W : TileWings G R L r hr F n₀)
    {k : Fin ((2 * m + 1) * (2 * S + 3))}
    (hk : (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)).1 ≤ k.1) :
    Disjoint W.wingW (Set.range (R k).1) := by
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  have hW_lt : oW.1 < oM.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  have hL_lt : oL.1 < oM.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  rw [TileWings.wingW, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (hR (Fin.ne_of_lt (Fin.lt_def.mpr (by omega)))).mono_left (raySeg_subset_range _ _ _)
  · rw [Set.disjoint_left]
    rintro _ hz ⟨n, rfl⟩
    by_cases hkeq : k = oM
    · rw [hkeq] at hz
      exact W.pTouchL_avoid _ hz ((L ⟨0, by omega⟩).mem_node_right_of_mem_horizInterval
        (W.pTouchL_sub _ hz))
    · have hkgt : oM.1 < k.1 := lt_of_le_of_ne hk (fun h ↦ hkeq (Fin.ext h.symm))
      exact Set.disjoint_left.mp
        ((L ⟨0, by omega⟩).horizInterval_disj_ray (.inr hkgt)) (W.pTouchL_sub _ hz) ⟨n, rfl⟩
  · exact ((L ⟨S + 1, by omega⟩).horizInterval_disj_ray (.inr (by omega))).mono_left
      fun z hz ↦ W.pArmW_sub z hz

lemma TileWings.wingW_disj_ray_lt_oW {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S}
    {F : Set V} {n₀ : ℕ} (W : TileWings G R L r hr F n₀)
    {k : Fin ((2 * m + 1) * (2 * S + 3))}
    (hk : k.1 < (colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)).1) :
    Disjoint W.wingW (Set.range (R k).1) := by
  rw [TileWings.wingW, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (hR (Fin.ne_of_gt (Fin.lt_def.mpr hk))).mono_left (raySeg_subset_range _ _ _)
  · exact ((L ⟨0, by omega⟩).horizInterval_disj_ray (.inl hk)).mono_left
      fun z hz ↦ W.pTouchL_sub z hz
  · exact ((L ⟨S + 1, by omega⟩).horizInterval_disj_ray (.inl hk)).mono_left
      fun z hz ↦ W.pArmW_sub z hz

lemma TileWings.wingEInf_disj_ray_le_oM {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S}
    {F : Set V} {n₀ : ℕ} (W : TileWings G R L r hr F n₀)
    {k : Fin ((2 * m + 1) * (2 * S + 3))}
    (hk : k.1 ≤ (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)).1) :
    Disjoint W.wingEInf (Set.range (R k).1) := by
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  have hM_lt_E : oM.1 < oE.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  have hM_lt_R : oM.1 < oR.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  rw [TileWings.wingEInf, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (hR (Fin.ne_of_gt (Fin.lt_def.mpr (by omega)))).mono_left (rayTail_subset_range _ _)
  · rw [Set.disjoint_left]
    rintro _ hz ⟨n, rfl⟩
    by_cases hkeq : k = oM
    · rw [hkeq] at hz
      exact W.pTouchR_avoid _ hz ((L ⟨0, by omega⟩).mem_node_left_of_mem_horizInterval
        (W.pTouchR_sub _ hz))
    · have hklt : k.1 < oM.1 := lt_of_le_of_ne hk (fun h ↦ hkeq (Fin.ext h))
      exact Set.disjoint_left.mp
        ((L ⟨0, by omega⟩).horizInterval_disj_ray (.inl hklt)) (W.pTouchR_sub _ hz) ⟨n, rfl⟩
  · exact ((L ⟨S + 1, by omega⟩).horizInterval_disj_ray (.inl (by omega))).mono_left
      fun z hz ↦ W.pArmE_sub z hz

lemma TileWings.wingEInf_disj_ray_gt_oE {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} {hr : r ≤ S}
    {F : Set V} {n₀ : ℕ} (W : TileWings G R L r hr F n₀)
    {k : Fin ((2 * m + 1) * (2 * S + 3))}
    (hk : (colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)).1 < k.1) :
    Disjoint W.wingEInf (Set.range (R k).1) := by
  rw [TileWings.wingEInf, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (hR (Fin.ne_of_lt (Fin.lt_def.mpr hk))).mono_left (rayTail_subset_range _ _)
  · exact ((L ⟨0, by omega⟩).horizInterval_disj_ray (.inr hk)).mono_left
      fun z hz ↦ W.pTouchR_sub z hz
  · exact ((L ⟨S + 1, by omega⟩).horizInterval_disj_ray (.inr hk)).mono_left
      fun z hz ↦ W.pArmE_sub z hz

lemma TileWings.wingW_disj_otherCol {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S}
    {F : Set V} {n₀ : ℕ} (W : TileWings G R L r hr F n₀)
    (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)) (hc : c.1 ≠ m) :
    Disjoint W.wingW (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := by
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · exact W.wingW_disj_ray_lt_oW hR (colRay_lt_of_col_lt _ _ _ _ hlt)
  · exact W.wingW_disj_ray_ge_oM hR hr1 (le_of_lt (colRay_lt_of_col_lt _ _ _ _ hgt))

lemma TileWings.wingEInf_disj_otherCol {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R} {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S}
    {F : Set V} {n₀ : ℕ} (W : TileWings G R L r hr F n₀)
    (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)) (hc : c.1 ≠ m) :
    Disjoint W.wingEInf (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := by
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · exact W.wingEInf_disj_ray_le_oM hR hr1 (le_of_lt (colRay_lt_of_col_lt _ _ _ _ hlt))
  · exact W.wingEInf_disj_ray_gt_oE hR (colRay_lt_of_col_lt _ _ _ _ hgt)

/-- All pairwise disjointness lemmas among `wingN, wingSInf, wingW, wingEInf, tileRing`. -/
lemma wingN_disj_wingSInf {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) (n₀ : ℕ) :
    Disjoint (wingN R L r hr n₀) (wingSInf R L r hr) := by
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  have h1 := hord ⟨0, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := hord ⟨S + 1 - r, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h3 := (L ⟨S + 1 - r, by omega⟩).lo_le_hi
  have h4 := (L ⟨S + 1 + r, by omega⟩).lo_le_hi
  rw [wingN, Set.disjoint_union_left]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨n₁, -, hhi₁, rfl⟩ ⟨n₂, hlo₂, heq⟩
    have := (R oM).injective heq; omega
  · rw [Set.disjoint_left]
    rintro _ hv ⟨n₂, hlo₂, rfl⟩
    have := (L ⟨0, by omega⟩).node_inter_own_ray oM n₂ hv; omega

lemma wingN_disj_tileRing {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) (n₀ : ℕ) :
    Disjoint (wingN R L r hr n₀) (tileRing R L r hr) := by
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  have h1 := hord ⟨0, by omega⟩ ⟨S + 1 - r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := hord ⟨S + 1 - r, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h3 := (L ⟨S + 1 - r, by omega⟩).lo_le_hi
  have hML : oM ≠ oL := Fin.ne_of_gt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hMR : oM ≠ oR := Fin.ne_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  rw [wingN, Set.disjoint_union_left]
  refine ⟨?_, ?_⟩
  · refine Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨n, -, hhi, rfl⟩ hv
      have := (L ⟨S + 1 - r, by omega⟩).horizInterval_inter_ray hv; omega
    · rw [Set.disjoint_left]; rintro _ ⟨n, -, hhi, rfl⟩ hv
      have := (L ⟨S + 1 + r, by omega⟩).horizInterval_inter_ray hv; omega
    · exact (hR hML).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
    · exact (hR hMR).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
  · have hsub0 : (L ⟨0, by omega⟩).node oM ⊆ (L ⟨0, by omega⟩).verts :=
      fun _ h ↦ Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨_, h⟩)
    refine Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 - r by omega)))).mono hsub0
        ((L _).horizInterval_subset_verts _ _)
    · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 + r by omega)))).mono hsub0
        ((L _).horizInterval_subset_verts _ _)
    · exact ((L ⟨0, by omega⟩).node_disj_other_ray oM oL hML).mono_right (raySeg_subset_range _ _ _)
    · exact ((L ⟨0, by omega⟩).node_disj_other_ray oM oR hMR).mono_right (raySeg_subset_range _ _ _)

lemma wingSInf_disj_tileRing {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) :
    Disjoint (wingSInf R L r hr) (tileRing R L r hr) := by
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  have h1 := hord ⟨S + 1 - r, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := (L ⟨S + 1 + r, by omega⟩).lo_le_hi
  have hML : oM ≠ oL := Fin.ne_of_gt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have hMR : oM ≠ oR := Fin.ne_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  refine Set.disjoint_union_right.mpr
    ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨n, hn, rfl⟩ hv
    have := (L ⟨S + 1 - r, by omega⟩).horizInterval_inter_ray hv; omega
  · rw [Set.disjoint_left]; rintro _ ⟨n, hn, rfl⟩ hv
    have := (L ⟨S + 1 + r, by omega⟩).horizInterval_inter_ray hv; omega
  · exact (hR hML).mono (rayTail_subset_range _ _) (raySeg_subset_range _ _ _)
  · exact (hR hMR).mono (rayTail_subset_range _ _) (raySeg_subset_range _ _ _)

lemma TileWings.wingW_disj_tileRing {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) :
    Disjoint W.wingW (tileRing R L r hr) := by
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  have h1 := hord ⟨0, by omega⟩ ⟨S + 1 - r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  rw [TileWings.wingW, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (tileRing_disjoint_ray hR L hr (k := oW)
      (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono_left (raySeg_subset_range _ _ _)
  · refine Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 - r by omega)))).mono
        (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pTouchL_sub z hz))
        ((L _).horizInterval_subset_verts _ _)
    · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 + r by omega)))).mono
        (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pTouchL_sub z hz))
        ((L _).horizInterval_subset_verts _ _)
    · rw [Set.disjoint_left]; rintro _ hz ⟨n, hn, -, rfl⟩
      have := (L ⟨0, by omega⟩).horizInterval_inter_ray (W.pTouchL_sub _ hz); omega
    · exact ((L ⟨0, by omega⟩).horizInterval_disj_ray
        (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))).mono
        (fun z hz ↦ W.pTouchL_sub z hz) (raySeg_subset_range _ _ _)
  · rw [Set.disjoint_left]; exact fun z hz hring ↦ W.pArmW_avoid z hz hring

lemma TileWings.wingEInf_disj_tileRing {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) :
    Disjoint W.wingEInf (tileRing R L r hr) := by
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  have h1 := hord ⟨0, by omega⟩ ⟨S + 1 - r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  rw [TileWings.wingEInf, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (tileRing_disjoint_ray hR L hr (k := oE)
      (.inr (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono_left (rayTail_subset_range _ _)
  · refine Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 - r by omega)))).mono
        (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pTouchR_sub z hz))
        ((L _).horizInterval_subset_verts _ _)
    · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 + r by omega)))).mono
        (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pTouchR_sub z hz))
        ((L _).horizInterval_subset_verts _ _)
    · exact ((L ⟨0, by omega⟩).horizInterval_disj_ray
        (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).mono
        (fun z hz ↦ W.pTouchR_sub z hz) (raySeg_subset_range _ _ _)
    · rw [Set.disjoint_left]; rintro _ hz ⟨n, hn, -, rfl⟩
      have := (L ⟨0, by omega⟩).horizInterval_inter_ray (W.pTouchR_sub _ hz); omega
  · rw [Set.disjoint_left]; exact fun z hz hring ↦ W.pArmE_avoid z hz hring

lemma TileWings.wingW_disj_wingN {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) :
    Disjoint W.wingW (wingN R L r hr n₀) := by
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  rw [wingN, Set.disjoint_union_right]
  refine ⟨(W.wingW_disj_ray_ge_oM hR hr1 le_rfl).mono_right (raySeg_subset_range _ _ _), ?_⟩
  rw [TileWings.wingW, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((L ⟨0, by omega⟩).node_disj_other_ray oM oW
      (Fin.ne_of_gt (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono_left
      (raySeg_subset_range _ _ _)
  · rw [Set.disjoint_left]; exact fun z hz hnode ↦ W.pTouchL_avoid z hz hnode
  · exact (hpw (Fin.ne_of_gt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 by omega)))).mono
      (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pArmW_sub z hz))
      (fun _ h ↦ Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨_, h⟩))

lemma TileWings.wingEInf_disj_wingN {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) :
    Disjoint W.wingEInf (wingN R L r hr n₀) := by
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  rw [wingN, Set.disjoint_union_right]
  refine ⟨(W.wingEInf_disj_ray_le_oM hR hr1 le_rfl).mono_right (raySeg_subset_range _ _ _), ?_⟩
  rw [TileWings.wingEInf, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((L ⟨0, by omega⟩).node_disj_other_ray oM oE
      (Fin.ne_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono_left
      (rayTail_subset_range _ _)
  · rw [Set.disjoint_left]; exact fun z hz hnode ↦ W.pTouchR_avoid z hz hnode
  · exact (hpw (Fin.ne_of_gt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 by omega)))).mono
      (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pArmE_sub z hz))
      (fun _ h ↦ Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨_, h⟩))

lemma TileWings.wingW_disj_wingEInf {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    {r : ℕ} (hr1 : 1 ≤ r) {hr : r ≤ S} {F : Set V} {n₀ : ℕ}
    (W : TileWings G R L r hr F n₀) :
    Disjoint W.wingW W.wingEInf := by
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  rw [TileWings.wingEInf, Set.disjoint_union_right, Set.disjoint_union_right]
  refine ⟨⟨(W.wingW_disj_ray_ge_oM hR hr1
      (le_of_lt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
        (o₁ := S + 1) (o₂ := 2 * S + 2) _ _ _ (by omega)))).mono_right (rayTail_subset_range _ _),
      ?_⟩, ?_⟩
  · rw [TileWings.wingW, Set.disjoint_union_left, Set.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ((L ⟨0, by omega⟩).horizInterval_disj_ray
        (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono
        (raySeg_subset_range _ _ _) fun z hz ↦ W.pTouchR_sub z hz
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      have hnode := (L ⟨0, by omega⟩).horizInterval_inter_eq_node
        ⟨W.pTouchL_sub z hz1, W.pTouchR_sub z hz2⟩
      exact W.pTouchL_avoid z hz1 hnode
    · exact (hpw (Fin.ne_of_gt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 by omega)))).mono
        (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pArmW_sub z hz))
        (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pTouchR_sub z hz))
  · rw [TileWings.wingW, Set.disjoint_union_left, Set.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ((L ⟨S + 1, by omega⟩).horizInterval_disj_ray
        (.inl (colRay_lt_of_offset_lt _ _ _ (by omega)))).symm.mono
        (raySeg_subset_range _ _ _) fun z hz ↦ W.pArmE_sub z hz
    · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (show (0 : ℕ) < S + 1 by omega)))).mono
        (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pTouchL_sub z hz))
        (fun z hz ↦ (L _).horizInterval_subset_verts _ _ (W.pArmE_sub z hz))
    · exact ((L ⟨S + 1, by omega⟩).disjoint_horiz_intervals
        (le_of_lt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
          (o₁ := 0) (o₂ := S + 1 - r) _ _ _ (by omega)))
        (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
          (o₁ := S + 1 - r) (o₂ := S + 1 + r) _ _ _ (by omega))
        (le_of_lt (colRay_lt_of_offset_lt (m := m) (W := 2 * S + 3) (c := m)
          (o₁ := S + 1 + r) (o₂ := 2 * S + 2) _ _ _ (by omega)))).mono
        (fun z hz ↦ W.pArmW_sub z hz) (fun z hz ↦ W.pArmE_sub z hz)

end WingProperties

/-! ### 3. Half-Rings and Arches of `tileRing R L r hr` -/

section RingArcs

variable {V : Type u}

/-- Right half of `tileRing R L r hr` connecting `vN` to `vS`. -/
def rightHalfRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) : Set V :=
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  (L ⟨S + 1 - r, by omega⟩).horizInterval oM oR ∪
    raySeg (R oR) (L ⟨S + 1 - r, by omega⟩).lo (L ⟨S + 1 + r, by omega⟩).hi ∪
    (L ⟨S + 1 + r, by omega⟩).horizInterval oM oR

/-- Left half of `tileRing R L r hr` connecting `vN` to `vS`. -/
def leftHalfRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) : Set V :=
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  (L ⟨S + 1 - r, by omega⟩).horizInterval oL oM ∪
    raySeg (R oL) (L ⟨S + 1 - r, by omega⟩).lo (L ⟨S + 1 + r, by omega⟩).hi ∪
    (L ⟨S + 1 + r, by omega⟩).horizInterval oL oM

/-- Upper arch of `tileRing R L r hr` connecting `vW` to `vE` above `tMid`. -/
def upperArchRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) : Set V :=
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  raySeg (R oL) (L ⟨S + 1 - r, by omega⟩).lo (L ⟨S + 1, by omega⟩).hi ∪
    (L ⟨S + 1 - r, by omega⟩).horizInterval oL oR ∪
    raySeg (R oR) (L ⟨S + 1 - r, by omega⟩).lo (L ⟨S + 1, by omega⟩).hi

/-- Lower arch of `tileRing R L r hr` connecting `vW` to `vE` below `tMid`. -/
def lowerArchRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) : Set V :=
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  raySeg (R oL) (L ⟨S + 1, by omega⟩).lo (L ⟨S + 1 + r, by omega⟩).hi ∪
    (L ⟨S + 1 + r, by omega⟩).horizInterval oL oR ∪
    raySeg (R oR) (L ⟨S + 1, by omega⟩).lo (L ⟨S + 1 + r, by omega⟩).hi

lemma horizInterval_mono {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) {i₁ j₁ i₂ j₂ : Fin K} (hi : i₂.1 ≤ i₁.1) (hj : j₁.1 ≤ j₂.1) :
    L.horizInterval i₁ j₁ ⊆ L.horizInterval i₂ j₂ := by
  rintro v (hv | hv)
  · simp only [Set.mem_iUnion] at hv
    obtain ⟨c, hc⟩ := hv
    exact .inl (Set.mem_iUnion.mpr ⟨⟨c.1, hi.trans c.2.1, c.2.2.trans hj⟩, hc⟩)
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨c, hc⟩ := hv
    exact .inr (Set.mem_iUnion.mpr ⟨⟨c.1, hi.trans c.2.1, lt_of_lt_of_le c.2.2 hj⟩, hc⟩)

lemma rightHalfRing_subset_tileRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) :
    rightHalfRing R L r hr ⊆ tileRing R L r hr := by
  have hLM : (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)).1 ≤
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)).1 := by
    change m * (2 * S + 3) + (S + 1 - r) ≤ m * (2 * S + 3) + (S + 1); omega
  rintro v ((h | h) | h)
  · exact .inl (.inl (.inl (horizInterval_mono _ hLM le_rfl h)))
  · exact .inr h
  · exact .inl (.inl (.inr (horizInterval_mono _ hLM le_rfl h)))

lemma leftHalfRing_subset_tileRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) :
    leftHalfRing R L r hr ⊆ tileRing R L r hr := by
  have hMR : (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)).1 ≤
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)).1 := by
    change m * (2 * S + 3) + (S + 1) ≤ m * (2 * S + 3) + (S + 1 + r); omega
  rintro v ((h | h) | h)
  · exact .inl (.inl (.inl (horizInterval_mono _ le_rfl hMR h)))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inr (horizInterval_mono _ le_rfl hMR h)))

lemma upperArchRing_subset_tileRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) :
    upperArchRing R L r hr ⊆ tileRing R L r hr := by
  have h1 := hord ⟨S + 1, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := (L ⟨S + 1 + r, by omega⟩).lo_le_hi
  rintro v ((h | h) | h)
  · exact .inl (.inr (raySeg_mono _ le_rfl (by omega) h))
  · exact .inl (.inl (.inl h))
  · exact .inr (raySeg_mono _ le_rfl (by omega) h)

lemma lowerArchRing_subset_tileRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) :
    lowerArchRing R L r hr ⊆ tileRing R L r hr := by
  have h1 := hord ⟨S + 1 - r, by omega⟩ ⟨S + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := (L ⟨S + 1 - r, by omega⟩).lo_le_hi
  rintro v ((h | h) | h)
  · exact .inl (.inr (raySeg_mono _ (by omega) le_rfl h))
  · exact .inl (.inl (.inr h))
  · exact .inr (raySeg_mono _ (by omega) le_rfl h)

lemma rightHalfRing_connected {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) :
    (G.induce (rightHalfRing R L r hr)).Connected := by
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  have hMR : oM.1 ≤ oR.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have h1 := hord ⟨S + 1 - r, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := (L ⟨S + 1 - r, by omega⟩).lo_le_hi
  have h3 := (L ⟨S + 1 + r, by omega⟩).lo_le_hi
  have hu1 := connected_induce_union_of_inter
    ((L ⟨S + 1 - r, by omega⟩).horizInterval_connected hMR)
    (connected_induce_raySeg (R oR)
      (lo := (L ⟨S + 1 - r, by omega⟩).lo) (hi := (L ⟨S + 1 + r, by omega⟩).hi) (by omega))
    ⟨(R oR).1 (L ⟨S + 1 - r, by omega⟩).lo,
      .inl (Set.mem_iUnion.mpr ⟨⟨oR, hMR, le_rfl⟩,
        (L _).raySeg_sub_node oR ⟨_, le_rfl, h2, rfl⟩⟩),
      ⟨_, le_rfl, by omega, rfl⟩⟩
  exact connected_induce_union_of_inter hu1 ((L ⟨S + 1 + r, by omega⟩).horizInterval_connected hMR)
    ⟨(R oR).1 (L ⟨S + 1 + r, by omega⟩).hi, .inr ⟨_, by omega, le_rfl, rfl⟩,
      .inl (Set.mem_iUnion.mpr ⟨⟨oR, hMR, le_rfl⟩,
        (L _).raySeg_sub_node oR ⟨_, h3, le_rfl, rfl⟩⟩)⟩

lemma leftHalfRing_connected {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) :
    (G.induce (leftHalfRing R L r hr)).Connected := by
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  have hLM : oL.1 ≤ oM.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have h1 := hord ⟨S + 1 - r, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := (L ⟨S + 1 - r, by omega⟩).lo_le_hi
  have h3 := (L ⟨S + 1 + r, by omega⟩).lo_le_hi
  have hu1 := connected_induce_union_of_inter
    ((L ⟨S + 1 - r, by omega⟩).horizInterval_connected hLM)
    (connected_induce_raySeg (R oL)
      (lo := (L ⟨S + 1 - r, by omega⟩).lo) (hi := (L ⟨S + 1 + r, by omega⟩).hi) (by omega))
    ⟨(R oL).1 (L ⟨S + 1 - r, by omega⟩).lo,
      .inl (Set.mem_iUnion.mpr ⟨⟨oL, le_rfl, hLM⟩,
        (L _).raySeg_sub_node oL ⟨_, le_rfl, h2, rfl⟩⟩),
      ⟨_, le_rfl, by omega, rfl⟩⟩
  exact connected_induce_union_of_inter hu1 ((L ⟨S + 1 + r, by omega⟩).horizInterval_connected hLM)
    ⟨(R oL).1 (L ⟨S + 1 + r, by omega⟩).hi, .inr ⟨_, by omega, le_rfl, rfl⟩,
      .inl (Set.mem_iUnion.mpr ⟨⟨oL, le_rfl, hLM⟩,
        (L _).raySeg_sub_node oL ⟨_, h3, le_rfl, rfl⟩⟩)⟩

lemma upperArchRing_connected {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) :
    (G.induce (upperArchRing R L r hr)).Connected := by
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  have hLR : oL.1 ≤ oR.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have h1 := hord ⟨S + 1 - r, by omega⟩ ⟨S + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := (L ⟨S + 1 - r, by omega⟩).lo_le_hi
  have h3 := (L ⟨S + 1, by omega⟩).lo_le_hi
  have hu1 := connected_induce_union_of_inter
    (connected_induce_raySeg (R oL)
      (lo := (L ⟨S + 1 - r, by omega⟩).lo) (hi := (L ⟨S + 1, by omega⟩).hi) (by omega))
    ((L ⟨S + 1 - r, by omega⟩).horizInterval_connected hLR)
    ⟨(R oL).1 (L ⟨S + 1 - r, by omega⟩).lo, ⟨_, le_rfl, by omega, rfl⟩,
      .inl (Set.mem_iUnion.mpr ⟨⟨oL, le_rfl, hLR⟩,
        (L _).raySeg_sub_node oL ⟨_, le_rfl, h2, rfl⟩⟩)⟩
  exact connected_induce_union_of_inter hu1
    (connected_induce_raySeg (R oR)
      (lo := (L ⟨S + 1 - r, by omega⟩).lo) (hi := (L ⟨S + 1, by omega⟩).hi) (by omega))
    ⟨(R oR).1 (L ⟨S + 1 - r, by omega⟩).lo,
      .inr (.inl (Set.mem_iUnion.mpr ⟨⟨oR, hLR, le_rfl⟩,
        (L _).raySeg_sub_node oR ⟨_, le_rfl, h2, rfl⟩⟩)),
      ⟨_, le_rfl, by omega, rfl⟩⟩

lemma lowerArchRing_connected {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ S) :
    (G.induce (lowerArchRing R L r hr)).Connected := by
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  have hLR : oL.1 ≤ oR.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have h1 := hord ⟨S + 1, by omega⟩ ⟨S + 1 + r, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := (L ⟨S + 1, by omega⟩).lo_le_hi
  have h3 := (L ⟨S + 1 + r, by omega⟩).lo_le_hi
  have hu1 := connected_induce_union_of_inter
    (connected_induce_raySeg (R oL)
      (lo := (L ⟨S + 1, by omega⟩).lo) (hi := (L ⟨S + 1 + r, by omega⟩).hi) (by omega))
    ((L ⟨S + 1 + r, by omega⟩).horizInterval_connected hLR)
    ⟨(R oL).1 (L ⟨S + 1 + r, by omega⟩).hi, ⟨_, by omega, le_rfl, rfl⟩,
      .inl (Set.mem_iUnion.mpr ⟨⟨oL, le_rfl, hLR⟩,
        (L _).raySeg_sub_node oL ⟨_, h3, le_rfl, rfl⟩⟩)⟩
  exact connected_induce_union_of_inter hu1
    (connected_induce_raySeg (R oR)
      (lo := (L ⟨S + 1, by omega⟩).lo) (hi := (L ⟨S + 1 + r, by omega⟩).hi) (by omega))
    ⟨(R oR).1 (L ⟨S + 1 + r, by omega⟩).hi,
      .inr (.inl (Set.mem_iUnion.mpr ⟨⟨oR, hLR, le_rfl⟩,
        (L _).raySeg_sub_node oR ⟨_, h3, le_rfl, rfl⟩⟩)),
      ⟨_, by omega, le_rfl, rfl⟩⟩

lemma tileRing_disj_F {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    {L : Fin (2 * S + 3) → CombLayer G R} {F : Set V} {n₀ : ℕ}
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F) (r : ℕ) (hr : r ≤ S) :
    Disjoint (tileRing R L r hr) F := by
  have h1 := hlo ⟨S + 1 - r, by omega⟩
  refine Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨(hdisjF _).mono_left ((L _).horizInterval_subset_verts _ _),
        (hdisjF _).mono_left ((L _).horizInterval_subset_verts _ _)⟩, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨n, hn, -, rfl⟩ hf; exact hF_tail _ n (by omega) hf
  · rw [Set.disjoint_left]; rintro _ ⟨n, hn, -, rfl⟩ hf; exact hF_tail _ n (by omega) hf

lemma tileRing_ray_le_last {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    {r : ℕ} (hr : r ≤ S) (i : Fin ((2 * m + 1) * (2 * S + 3))) (n : ℕ)
    (hv : (R i).1 n ∈ tileRing R L r hr) :
    n ≤ (L ⟨2 * S + 2, by omega⟩).hi := by
  have htop_le : (L ⟨S + 1 - r, by omega⟩).hi ≤ (L ⟨2 * S + 2, by omega⟩).hi := by
    have h1 := hord ⟨S + 1 - r, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    have h2 := (L ⟨2 * S + 2, by omega⟩).lo_le_hi; omega
  have hbot_le : (L ⟨S + 1 + r, by omega⟩).hi ≤ (L ⟨2 * S + 2, by omega⟩).hi := by
    have h1 := hord ⟨S + 1 + r, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    have h2 := (L ⟨2 * S + 2, by omega⟩).lo_le_hi; omega
  rcases hv with ((h | h) | h) | h
  · exact ((L _).horizInterval_inter_ray h).2.2.2.trans htop_le
  · exact ((L _).horizInterval_inter_ray h).2.2.2.trans hbot_le
  · obtain ⟨n', -, hhi, heq⟩ := h
    by_cases hi : i = colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
    · subst hi; rw [(R _).injective heq.symm]; exact hhi.trans hbot_le
    · exact (Set.disjoint_left.mp (hR hi) ⟨n, rfl⟩ ⟨n', heq⟩).elim
  · obtain ⟨n', -, hhi, heq⟩ := h
    by_cases hi : i = colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
    · subst hi; rw [(R _).injective heq.symm]; exact hhi.trans hbot_le
    · exact (Set.disjoint_left.mp (hR hi) ⟨n, rfl⟩ ⟨n', heq⟩).elim

lemma wingN_ray_le_last {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    {r : ℕ} (hr : r ≤ S) {n₀ : ℕ} (i : Fin ((2 * m + 1) * (2 * S + 3))) (n : ℕ)
    (hv : (R i).1 n ∈ wingN R L r hr n₀) :
    n ≤ (L ⟨2 * S + 2, by omega⟩).hi := by
  have h1 := hord ⟨0, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h2 := hord ⟨S + 1 - r, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have h3 := (L ⟨S + 1 - r, by omega⟩).lo_le_hi
  have h4 := (L ⟨2 * S + 2, by omega⟩).lo_le_hi
  rcases hv with ⟨n', -, hhi, heq⟩ | hnode
  · by_cases hi : i = colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
    · subst hi; rw [(R _).injective heq.symm]; omega
    · exact (Set.disjoint_left.mp (hR hi) ⟨n, rfl⟩ ⟨n', heq⟩).elim
  · have hhi := ((L ⟨0, by omega⟩).verts_inter_ray
      (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨_, hnode⟩))).2
    omega

lemma TileWings.wingW_ray_le_last {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ} (W : TileWings G R L r hr F n₀)
    (i : Fin ((2 * m + 1) * (2 * S + 3))) (n : ℕ) (hv : (R i).1 n ∈ W.wingW) :
    n ≤ (L ⟨2 * S + 2, by omega⟩).hi := by
  have h0 := hord ⟨0, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have hm := hord ⟨S + 1, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have hl1 := (L ⟨S + 1, by omega⟩).lo_le_hi
  have hl2 := (L ⟨2 * S + 2, by omega⟩).lo_le_hi
  rcases hv with (⟨n', -, hhi, heq⟩ | htl) | haw
  · by_cases hi : i = colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
    · subst hi; rw [(R _).injective heq.symm]; omega
    · exact (Set.disjoint_left.mp (hR hi) ⟨n, rfl⟩ ⟨n', heq⟩).elim
  · have := ((L ⟨0, by omega⟩).horizInterval_inter_ray (W.pTouchL_sub _ htl)).2.2.2; omega
  · have := ((L ⟨S + 1, by omega⟩).horizInterval_inter_ray (W.pArmW_sub _ haw)).2.2.2; omega

lemma TileWings.wingEFin_ray_le_hi {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    {r : ℕ} {hr : r ≤ S} {F : Set V} {n₀ : ℕ} (W : TileWings G R L r hr F n₀)
    {hi : ℕ} (hhi : (L ⟨2 * S + 2, by omega⟩).hi ≤ hi)
    (i : Fin ((2 * m + 1) * (2 * S + 3))) (n : ℕ) (hv : (R i).1 n ∈ W.wingEFin hi) :
    n ≤ hi := by
  have h0 := hord ⟨0, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have hm := hord ⟨S + 1, by omega⟩ ⟨2 * S + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
  have hl2 := (L ⟨2 * S + 2, by omega⟩).lo_le_hi
  rcases hv with (⟨n', -, hle, heq⟩ | htr) | hae
  · by_cases heq_i : i = colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
    · subst heq_i; rw [(R _).injective heq.symm]; exact hle
    · exact (Set.disjoint_left.mp (hR heq_i) ⟨n, rfl⟩ ⟨n', heq⟩).elim
  · have := ((L ⟨0, by omega⟩).horizInterval_inter_ray (W.pTouchR_sub _ htr)).2.2.2; omega
  · have := ((L ⟨S + 1, by omega⟩).horizInterval_inter_ray (W.pArmE_sub _ hae)).2.2.2; omega

lemma wingSFin_ray_le_hi {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    (L : Fin (2 * S + 3) → CombLayer G R) {r : ℕ} (hr : r ≤ S) {hi : ℕ}
    (i : Fin ((2 * m + 1) * (2 * S + 3))) (n : ℕ) (hv : (R i).1 n ∈ wingSFin R L r hr hi) :
    n ≤ hi := by
  obtain ⟨n', -, hle, heq⟩ := hv
  by_cases heq_i : i = colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  · subst heq_i; rw [(R _).injective heq.symm]; exact hle
  · exact (Set.disjoint_left.mp (hR heq_i) ⟨n, rfl⟩ ⟨n', heq⟩).elim

end RingArcs

end SimpleGraph
