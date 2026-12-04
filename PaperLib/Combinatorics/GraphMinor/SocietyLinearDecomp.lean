module

public import PaperLib.Combinatorics.GraphMinor.SocietyTransaction
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Linear Decompositions of Societies and the Depth Bound

This module develops linear decompositions of graph societies and proves the sharp depth bound
`S.depth ≤ 2 * k` for societies admitting a linear decomposition of adhesion at most `k`:

1. **Linear decompositions (`SimpleGraph.Society.LinearDecomposition`)**: linearizations of a
   society along `S.order`, induced vertex order `vertexAt`, `adhesionLe`, `widthLe`, and
   cut-induced graph separations (`isSeparation_cut`).
2. **Depth bound (`hasTransaction_le_two_mul`, `depth_le_two_mul`)**: any transaction in a society
   admitting a linear decomposition of adhesion at most `k` has order at most `2 * k`, and
   consequently `S.depth ≤ 2 * k` for finite `V`.
3. **Concrete $C_4$ witnesses**: $C_4$ with cyclic order `(0, 1, 2, 3)` (`cycleGraph4Society`)
   has no cross and admits an explicit linear decomposition (`cycleGraph4LinearDecomposition`) of
   adhesion at most `2`.

All results are proved under standard Lean axioms.
-/

public section

namespace SimpleGraph

/-! ### Part F: Linear Decompositions and the `depth ≤ 2 * k` Bound -/

section LinearDecomposition

variable {V : Type*} {G : SimpleGraph V}

namespace Society

/-- A *linear decomposition* of a society `(G, Ω)` consists of a starting cyclic shift
`perm : Fin S.order.len` linearizing $V(\Omega)$ as $v_0, \dots, v_{n-1}$ together with a bag
family `bag : Fin S.order.len → Set V` covering all vertices and edges with $v_i \in X_i$ and
contiguous intervals `{i | x ∈ X_i}`. -/
structure LinearDecomposition (S : G.Society) where
  /-- The starting index in `S.order` defining the linear ordering $v_0, \dots, v_{n-1}$. -/
  perm : Fin S.order.len
  /-- The bag $X_i \subseteq V$ at linear position `i`. -/
  bag : Fin S.order.len → Set V
  /-- Each bag contains the corresponding society vertex $v_i$. -/
  vertex_mem_bag :
    ∀ i : Fin S.order.len,
      S.order.vertex ⟨(perm.1 + i.1) % S.order.len,
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ∈ bag i
  /-- The bags cover `V`. -/
  cover : (⋃ i : Fin S.order.len, bag i) = Set.univ
  /-- Every edge of `G` has both endpoints in some bag. -/
  edge_cover : ∀ ⦃u v : V⦄, G.Adj u v → ∃ i : Fin S.order.len, u ∈ bag i ∧ v ∈ bag i
  /-- For every vertex `x`, `{i | x ∈ bag i}` is a contiguous interval in `Fin S.order.len`. -/
  interval : ∀ x : V, ∀ ⦃i j l : Fin S.order.len⦄,
    i ≤ j → j ≤ l → x ∈ bag i → x ∈ bag l → x ∈ bag j

namespace LinearDecomposition

/-- The `i`-th vertex of `S.order` in the linear order induced by `D.perm`. -/
@[expose] def vertexAt {S : G.Society} (D : S.LinearDecomposition) (i : Fin S.order.len) : V :=
  S.order.vertex ⟨(D.perm.1 + i.1) % S.order.len, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

/-- Unfolding lemma for `LinearDecomposition.vertexAt`. -/
theorem vertexAt_def {S : G.Society} (D : S.LinearDecomposition) (i : Fin S.order.len) :
    D.vertexAt i =
      S.order.vertex ⟨(D.perm.1 + i.1) % S.order.len,
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ := rfl

/-- Application lemma for `LinearDecomposition.vertexAt`. -/
@[simp] theorem vertexAt_apply {S : G.Society} (D : S.LinearDecomposition)
    (i : Fin S.order.len) :
    D.vertexAt i =
      S.order.vertex ⟨(D.perm.1 + i.1) % S.order.len,
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ := rfl

/-- Every `D.vertexAt i` lies in `D.bag i`. -/
theorem vertexAt_mem_bag {S : G.Society} (D : S.LinearDecomposition) (i : Fin S.order.len) :
    D.vertexAt i ∈ D.bag i := D.vertex_mem_bag i

private theorem vertexAt_cdist {S : G.Society} (D : S.LinearDecomposition)
    (j : Fin S.order.len) :
    D.vertexAt ⟨S.order.cdist D.perm j, S.order.cdist_lt D.perm j⟩ = S.order.vertex j := by
  rw [vertexAt_apply]
  congr 1; apply Fin.ext
  have hj := j.2; have hp := D.perm.2; dsimp only
  rw [CyclicOrder.cdist_def, Nat.add_mod_mod,
    show D.perm.1 + (j.1 + S.order.len - D.perm.1) = j.1 + S.order.len by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- A linear decomposition `D` has *adhesion at most `k`* if every consecutive intersection
`D.bag i ∩ D.bag (i + 1)` is finite of cardinality at most `k`. -/
@[expose] def adhesionLe {S : G.Society} (D : S.LinearDecomposition) (k : ℕ) : Prop :=
  ∀ (i : Fin S.order.len) (hi : i.1 + 1 < S.order.len),
    (D.bag i ∩ D.bag ⟨i.1 + 1, hi⟩).Finite ∧ (D.bag i ∩ D.bag ⟨i.1 + 1, hi⟩).ncard ≤ k

/-- Equivalence characterization for `LinearDecomposition.adhesionLe`. -/
@[simp] theorem adhesionLe_iff {S : G.Society} {D : S.LinearDecomposition} {k : ℕ} :
    D.adhesionLe k ↔
      ∀ (i : Fin S.order.len) (hi : i.1 + 1 < S.order.len),
        (D.bag i ∩ D.bag ⟨i.1 + 1, hi⟩).Finite ∧ (D.bag i ∩ D.bag ⟨i.1 + 1, hi⟩).ncard ≤ k :=
  Iff.rfl

/-- A linear decomposition `D` has *width at most `k`* if every bag `D.bag i` is finite of
cardinality at most `k`. -/
@[expose] def widthLe {S : G.Society} (D : S.LinearDecomposition) (k : ℕ) : Prop :=
  ∀ i : Fin S.order.len, (D.bag i).Finite ∧ (D.bag i).ncard ≤ k

/-- Equivalence characterization for `LinearDecomposition.widthLe`. -/
@[simp] theorem widthLe_iff {S : G.Society} {D : S.LinearDecomposition} {k : ℕ} :
    D.widthLe k ↔ ∀ i : Fin S.order.len, (D.bag i).Finite ∧ (D.bag i).ncard ≤ k := Iff.rfl

/-- Every adjacent cut `c` of a linear decomposition `D` induces a graph separation
`(⋃_{j ≤ c} bag j, ⋃_{j ≥ c+1} bag j)` whose separator is `bag c ∩ bag (c + 1)`. -/
theorem isSeparation_cut {S : G.Society} (D : S.LinearDecomposition)
    (c : Fin S.order.len) (hc : c.1 + 1 < S.order.len) :
    G.IsSeparation (⋃ j : {j : Fin S.order.len // j ≤ c}, D.bag j.1)
      (⋃ j : {j : Fin S.order.len // ⟨c.1 + 1, hc⟩ ≤ j}, D.bag j.1) ∧
      (⋃ j : {j : Fin S.order.len // j ≤ c}, D.bag j.1) ∩
        (⋃ j : {j : Fin S.order.len // ⟨c.1 + 1, hc⟩ ≤ j}, D.bag j.1) =
        D.bag c ∩ D.bag ⟨c.1 + 1, hc⟩ := by
  refine ⟨⟨?_, fun u hu v hv hadj ↦ ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_union, Set.mem_iUnion, Subtype.exists, Set.mem_univ, iff_true]
    have hv' : v ∈ ⋃ i : Fin S.order.len, D.bag i := by rw [D.cover]; trivial
    rcases Set.mem_iUnion.mp hv' with ⟨j, hj⟩
    by_cases hjc : j ≤ c
    · exact Or.inl ⟨j, hjc, hj⟩
    · have hjc' : c.1 < j.1 := Nat.lt_of_not_ge (fun h ↦ hjc (Fin.le_iff_val_le_val.mpr h))
      exact Or.inr ⟨j, Fin.le_iff_val_le_val.mpr (by dsimp only; omega), hj⟩
  · rcases D.edge_cover hadj with ⟨j, hu_j, hv_j⟩
    by_cases hjc : j ≤ c
    · exact hv.2 (Set.mem_iUnion.mpr ⟨⟨j, hjc⟩, hv_j⟩)
    · have hjc' : c.1 < j.1 := Nat.lt_of_not_ge (fun h ↦ hjc (Fin.le_iff_val_le_val.mpr h))
      exact hu.2 (Set.mem_iUnion.mpr ⟨⟨j, Fin.le_iff_val_le_val.mpr (by dsimp only; omega)⟩, hu_j⟩)
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨⟨j₁, hj₁, hx₁⟩, ⟨j₂, hj₂, hx₂⟩⟩
      have h1 : j₁.1 ≤ c.1 := Fin.le_iff_val_le_val.mp hj₁
      have h2 : c.1 + 1 ≤ j₂.1 := Fin.le_iff_val_le_val.mp hj₂
      have hc₁ : c ≤ j₂ := Fin.le_iff_val_le_val.mpr (by omega)
      have hc₂ : j₁ ≤ ⟨c.1 + 1, hc⟩ := Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
      exact ⟨D.interval x hj₁ hc₁ hx₁ hx₂, D.interval x hc₂ hj₂ hx₁ hx₂⟩
    · rintro ⟨hxc, hxc1⟩; exact ⟨⟨c, le_rfl, hxc⟩, ⟨⟨c.1 + 1, hc⟩, le_rfl, hxc1⟩⟩

private theorem cdist_shift_eq (n : ℕ) (p a i : Fin n) :
    (((p.1 + i.1) % n) + n - a.1) % n = (i.1 + n - ((a.1 + n - p.1) % n)) % n := by
  have hp := p.2; have ha := a.2; have hi := i.2
  have hmod1 : (a.1 + n - p.1) % n = if p.1 ≤ a.1 then a.1 - p.1 else a.1 + n - p.1 := by
    split_ifs with h
    · rw [show a.1 + n - p.1 = (a.1 - p.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hmod2 : (p.1 + i.1) % n = if p.1 + i.1 < n then p.1 + i.1 else p.1 + i.1 - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · conv_lhs => rw [show p.1 + i.1 = (p.1 + i.1 - n) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod1, hmod2]
  split_ifs with hpi hpa
  · congr 1; omega
  · rw [show p.1 + i.1 + n - a.1 = (p.1 + i.1 - a.1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show i.1 + n - (a.1 - p.1) = (p.1 + i.1 - a.1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · congr 1; omega

private theorem segment_linear_or_zero {S : G.Society} (D : S.LinearDecomposition)
    {A : Set V} (hA : S.order.IsSegment A) (hAne : A.Nonempty) :
    (∃ l r : Fin S.order.len, l ≤ r ∧
        ∀ i : Fin S.order.len, D.vertexAt i ∈ A ↔ l ≤ i ∧ i ≤ r) ∨
      D.vertexAt ⟨0, Nat.zero_lt_of_lt D.perm.2⟩ ∈ A := by
  have hn : 0 < S.order.len := Nat.zero_lt_of_lt D.perm.2
  rcases hA with ⟨hAsub, rfl | hAfull | ⟨a, k, hk, ha⟩⟩
  · exact absurd rfl hAne.ne_empty
  · right; rw [hAfull]; exact ⟨_, rfl⟩
  · by_cases hk0 : k = 0
    · exfalso; rcases hAne with ⟨v, hv⟩; rcases hAsub hv with ⟨j, rfl⟩
      have := (ha j).mp hv; omega
    · let a' : Fin S.order.len := ⟨S.order.cdist D.perm a, S.order.cdist_lt D.perm a⟩
      have hiff : ∀ i : Fin S.order.len, D.vertexAt i ∈ A ↔ S.order.cdist a' i < k := by
        intro i
        let j : Fin S.order.len := ⟨(D.perm.1 + i.1) % S.order.len, Nat.mod_lt _ hn⟩
        change S.order.vertex j ∈ A ↔ S.order.cdist a' i < k
        rw [ha j]
        have hcd : S.order.cdist a j = S.order.cdist a' i := by
          rw [CyclicOrder.cdist_def, CyclicOrder.cdist_def]
          dsimp only [j, a']
          rw [CyclicOrder.cdist_def]
          exact cdist_shift_eq S.order.len D.perm a i
        rw [hcd]
      by_cases hwrap : a'.1 + k ≤ S.order.len
      · left
        refine ⟨a', ⟨a'.1 + k - 1, by omega⟩, Fin.le_iff_val_le_val.mpr (by dsimp only; omega),
          fun i ↦ ?_⟩
        rw [hiff i, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; dsimp only
        by_cases hle : a'.1 ≤ i.1
        · rw [S.order.cdist_of_le hle]; omega
        · rw [S.order.cdist_of_lt (by omega)]; have := i.2; omega
      · right; rw [hiff ⟨0, hn⟩]
        by_cases ha'0 : a'.1 = 0
        · rw [show a' = ⟨0, hn⟩ from Fin.ext ha'0, S.order.cdist_self]; omega
        · rw [S.order.cdist_of_lt (by dsimp only; omega)]; dsimp only; omega

private theorem linkage_le_two_mul_of_interval {S : G.Society} (D : S.LinearDecomposition)
    {k : ℕ} (hadh : D.adhesionLe k) {A B : Set V}
    (hAsub : A ⊆ S.order.vertexSet) (hBsub : B ⊆ S.order.vertexSet)
    (hdisj : Disjoint A B) (l r : Fin S.order.len) (_hlr : l ≤ r)
    (hAint : ∀ i : Fin S.order.len, D.vertexAt i ∈ A ↔ l ≤ i ∧ i ≤ r)
    {m : ℕ} (hlink : G.HasXYLinkage A B m) : m ≤ 2 * k := by
  let S₁ : Set V := if hl0 : 0 < l.1 then D.bag ⟨l.1 - 1, by omega⟩ ∩ D.bag l else ∅
  let S₂ : Set V := if hr1 : r.1 + 1 < S.order.len then D.bag r ∩ D.bag ⟨r.1 + 1, hr1⟩ else ∅
  let Sep : Set V := S₁ ∪ S₂
  have hcut : ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, ∃ z ∈ p.support, z ∈ Sep := by
    intro x hx y hy p
    rcases hAsub hx with ⟨jx, hjx⟩; rcases hBsub hy with ⟨jy, hjy⟩
    let ix : Fin S.order.len := ⟨S.order.cdist D.perm jx, S.order.cdist_lt D.perm jx⟩
    let iy : Fin S.order.len := ⟨S.order.cdist D.perm jy, S.order.cdist_lt D.perm jy⟩
    have hx_eq : D.vertexAt ix = x := (D.vertexAt_cdist jx).trans hjx
    have hy_eq : D.vertexAt iy = y := (D.vertexAt_cdist jy).trans hjy
    have hix_mem : l ≤ ix ∧ ix ≤ r := (hAint ix).mp (hx_eq ▸ hx)
    have hiy_not : ¬ (l ≤ iy ∧ iy ≤ r) := fun hm ↦
      Set.disjoint_left.mp hdisj (hy_eq ▸ (hAint iy).mpr hm) hy
    have hix_bag : x ∈ D.bag ix := hx_eq ▸ D.vertexAt_mem_bag ix
    have hiy_bag : y ∈ D.bag iy := hy_eq ▸ D.vertexAt_mem_bag iy
    have hcases : iy < l ∨ r < iy := by
      by_cases hli : l ≤ iy
      · exact Or.inr (lt_of_not_ge fun hle ↦ hiy_not ⟨hli, hle⟩)
      · exact Or.inl (lt_of_not_ge hli)
    rcases hcases with hiyl | hriy
    · have hl0 : 0 < l.1 := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hiyl)
      let c : Fin S.order.len := ⟨l.1 - 1, by omega⟩
      have hc1 : c.1 + 1 < S.order.len := by dsimp only [c]; omega
      have hc_eq : (⟨c.1 + 1, hc1⟩ : Fin S.order.len) = l := Fin.ext (by dsimp only [c]; omega)
      obtain ⟨hsep, hinter⟩ := D.isSeparation_cut c hc1
      have hyL : y ∈ ⋃ j : {j : Fin S.order.len // j ≤ c}, D.bag j.1 :=
        Set.mem_iUnion.mpr ⟨⟨iy, Fin.le_iff_val_le_val.mpr (by
          have := Fin.lt_def.mp hiyl; dsimp only [c]; omega)⟩, hiy_bag⟩
      have hxR : x ∈ ⋃ j : {j : Fin S.order.len // ⟨c.1 + 1, hc1⟩ ≤ j}, D.bag j.1 :=
        Set.mem_iUnion.mpr ⟨⟨ix, hc_eq ▸ hix_mem.1⟩, hix_bag⟩
      obtain ⟨z, hzp, hzR, hzL⟩ := hsep.symm.exists_mem_inter_of_walk hxR hyL p
      refine ⟨z, hzp, Or.inl ?_⟩
      have hz_int : z ∈ D.bag c ∩ D.bag ⟨c.1 + 1, hc1⟩ := hinter ▸ ⟨hzL, hzR⟩
      have hS1_eq : S₁ = D.bag c ∩ D.bag ⟨c.1 + 1, hc1⟩ := by
        dsimp only [S₁]; split_ifs; simp [c, hc_eq]
      exact hS1_eq ▸ hz_int
    · have hr1 : r.1 + 1 < S.order.len := lt_of_le_of_lt (Fin.lt_def.mp hriy) iy.2
      obtain ⟨hsep, hinter⟩ := D.isSeparation_cut r hr1
      have hxL : x ∈ ⋃ j : {j : Fin S.order.len // j ≤ r}, D.bag j.1 :=
        Set.mem_iUnion.mpr ⟨⟨ix, hix_mem.2⟩, hix_bag⟩
      have hyR : y ∈ ⋃ j : {j : Fin S.order.len // ⟨r.1 + 1, hr1⟩ ≤ j}, D.bag j.1 :=
        Set.mem_iUnion.mpr ⟨⟨iy, Fin.le_iff_val_le_val.mpr (by
          have := Fin.lt_def.mp hriy; dsimp only; omega)⟩, hiy_bag⟩
      obtain ⟨z, hzp, hzL, hzR⟩ := hsep.exists_mem_inter_of_walk hxL hyR p
      refine ⟨z, hzp, Or.inr ?_⟩
      have hz_int : z ∈ D.bag r ∩ D.bag ⟨r.1 + 1, hr1⟩ := hinter ▸ ⟨hzL, hzR⟩
      have hS2_eq : S₂ = D.bag r ∩ D.bag ⟨r.1 + 1, hr1⟩ := by dsimp only [S₂]; split_ifs; rfl
      exact hS2_eq ▸ hz_int
  obtain ⟨U, W, hUW, hUW_eq⟩ := G.exists_isXYSeparation_of_forall_walk A B Sep hcut
  have hS₁ : S₁.Finite ∧ S₁.ncard ≤ k := by
    dsimp only [S₁]; split_ifs with hl0
    · let c : Fin S.order.len := ⟨l.1 - 1, by omega⟩
      have hc1 : c.1 + 1 < S.order.len := by dsimp only [c]; omega
      have hc_eq : (⟨c.1 + 1, hc1⟩ : Fin S.order.len) = l := Fin.ext (by dsimp only [c]; omega)
      simpa [c, hc_eq] using hadh c hc1
    · exact ⟨Set.finite_empty, by simp⟩
  have hS₂ : S₂.Finite ∧ S₂.ncard ≤ k := by
    dsimp only [S₂]; split_ifs with hr1
    · exact hadh r hr1
    · exact ⟨Set.finite_empty, by simp⟩
  have hle_sep := hlink.card_le_inter_ncard hUW (hUW_eq ▸ hS₁.1.union hS₂.1)
  rw [hUW_eq] at hle_sep
  have hcard_le : Sep.ncard ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
  omega

/-- Every transaction in a society `S` admitting a linear decomposition `D` of adhesion at most
`k` has order at most `2 * k`. -/
theorem hasTransaction_le_two_mul {S : G.Society} (D : S.LinearDecomposition) {k : ℕ}
    (hadh : D.adhesionLe k) {m : ℕ} (htr : S.HasTransaction m) : m ≤ 2 * k := by
  rcases htr with ⟨A, B, hA, hB, hdisj, hlink⟩
  by_cases hAe : A = ∅
  · have hle := hlink.card_le_inter_ncard (G.isXYSeparation_univ_right A B) (by simp [hAe])
    simp only [hAe, Set.empty_inter, Set.ncard_empty] at hle; omega
  · by_cases hBe : B = ∅
    · have hle := hlink.card_le_inter_ncard (G.isXYSeparation_univ_left A B) (by simp [hBe])
      simp only [hBe, Set.inter_empty, Set.ncard_empty] at hle; omega
    · have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAe
      have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hBe
      rcases segment_linear_or_zero D hA hAne with ⟨l, r, hlr, hAint⟩ | h0A
      · exact linkage_le_two_mul_of_interval D hadh hA.1 hB.1 hdisj l r hlr hAint hlink
      · rcases segment_linear_or_zero D hB hBne with ⟨l, r, hlr, hBint⟩ | h0B
        · exact linkage_le_two_mul_of_interval D hadh hB.1 hA.1 hdisj.symm l r hlr hBint
            hlink.symm
        · exact absurd h0B (Set.disjoint_left.mp hdisj h0A)

/-- If a finite society `S` has a linear decomposition of adhesion at most `k`, then
`S.depth ≤ 2 * k`. -/
theorem depth_le_two_mul [Finite V] {S : G.Society} (D : S.LinearDecomposition) {k : ℕ}
    (hadh : D.adhesionLe k) : S.depth ≤ 2 * k :=
  S.depth_le fun _ hm ↦ D.hasTransaction_le_two_mul hadh hm

end LinearDecomposition

end Society

end LinearDecomposition

/-! ### Part G: Concrete $C_4$ Witnesses -/

section Witnesses

/-- The society on $C_4$ with cyclic order `(0, 1, 2, 3)`. -/
@[expose] def cycleGraph4Society : (cycleGraph 4).Society where
  order := finCyclicOrder 4

/-- Unfolding lemma for `SimpleGraph.cycleGraph4Society`. -/
theorem cycleGraph4Society_def :
    cycleGraph4Society = ({ order := finCyclicOrder 4 } : (cycleGraph 4).Society) := rfl

private theorem fin4_sub_eq_one_iff (a b : Fin 4) :
    a - b = 1 ∨ b - a = 1 ↔ (a.1 + 1) % 4 = b.1 ∨ (b.1 + 1) % 4 = a.1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Negative cross witness: $C_4$ with cyclic order `(0, 1, 2, 3)` has no cross. -/
theorem cycleGraph4Society_not_hasCross : ¬ cycleGraph4Society.HasCross := by
  rintro ⟨i₁, i₂, j₁, j₂, P₁, P₂, hord, _, _, _, hint₁, _⟩
  have h1 : 0 < cycleGraph4Society.order.cdist i₁ i₂ := hord.1
  have h2 : cycleGraph4Society.order.cdist i₁ i₂ < cycleGraph4Society.order.cdist i₁ j₁ :=
    hord.2.1
  have h3 : cycleGraph4Society.order.cdist i₁ j₁ < cycleGraph4Society.order.cdist i₁ j₂ :=
    hord.2.2
  have h4 : cycleGraph4Society.order.cdist i₁ j₂ < 4 := cycleGraph4Society.order.cdist_lt i₁ j₂
  have hcd2 : cycleGraph4Society.order.cdist i₁ j₁ = 2 := by omega
  have hne : i₁ ≠ j₁ := fun h ↦ by
    subst h; rw [CyclicOrder.cdist_self] at hcd2; exact absurd hcd2 (by decide)
  let u : Fin 4 := ⟨i₁.1, i₁.2⟩
  let v : Fin 4 := ⟨j₁.1, j₁.2⟩
  have hadj : (cycleGraph 4).Adj u v := by
    cases hP : P₁ with
    | nil => exact absurd rfl hne
    | @cons _ w _ hadj_w P₁' =>
      have hw_mem : w ∈ P₁.support := by
        rw [hP, Walk.support_cons]; exact List.mem_cons_of_mem _ P₁'.start_mem_support
      have hw_vs : w ∈ (finCyclicOrder 4).vertexSet := by simp
      rcases hint₁ w hw_mem hw_vs with hwi | hwj
      · exact absurd hwi.symm hadj_w.ne
      · change w = v at hwj; exact hwj ▸ hadj_w
  rw [cycleGraph_adj, fin4_sub_eq_one_iff] at hadj
  have hcd2' : (v.1 + 4 - u.1) % 4 = 2 := hcd2
  omega

/-- An explicit linear decomposition of $C_4$ with cyclic order `(0, 1, 2, 3)` and adhesion
at most `2`. -/
@[expose] def cycleGraph4LinearDecomposition : cycleGraph4Society.LinearDecomposition where
  perm := ⟨0, by decide⟩
  bag i := match i.1 with
    | 0 => {0, 1}
    | 1 => {0, 1, 2}
    | 2 => {0, 2, 3}
    | _ => {0, 3}
  vertex_mem_bag i := by
    rcases i with ⟨n, hn⟩
    have hn' : n < 4 := hn
    change (⟨(0 + n) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ∈ _
    rcases n with _ | _ | _ | _ | n <;> first | omega | simp
  cover := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases x
    · exact ⟨⟨0, by decide⟩, by simp⟩
    · exact ⟨⟨0, by decide⟩, by simp⟩
    · exact ⟨⟨1, by decide⟩, by simp⟩
    · exact ⟨⟨2, by decide⟩, by simp⟩
  edge_cover := by
    intro u v hadj
    rw [cycleGraph_adj, fin4_sub_eq_one_iff] at hadj
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd hadj (by dsimp only; decide)
      | exact ⟨⟨0, by decide⟩,
          by dsimp only; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
      | exact ⟨⟨1, by decide⟩,
          by dsimp only; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
      | exact ⟨⟨2, by decide⟩,
          by dsimp only; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
  interval := by
    intro x i j l hij hjl hi hl
    change i ≤ j at hij; change j ≤ l at hjl
    rcases i with ⟨ni, hni⟩; rcases j with ⟨nj, hnj⟩; rcases l with ⟨nl, hnl⟩
    have hni' : ni < 4 := hni; have hnj' : nj < 4 := hnj; have hnl' : nl < 4 := hnl
    have hij' : ni ≤ nj := Fin.le_iff_val_le_val.mp hij
    have hjl' : nj ≤ nl := Fin.le_iff_val_le_val.mp hjl
    fin_cases x <;>
      rcases ni with _ | _ | _ | _ | ni <;>
      rcases nj with _ | _ | _ | _ | nj <;>
      rcases nl with _ | _ | _ | _ | nl <;>
      simp_all

/-- The explicit linear decomposition of $C_4$ has adhesion at most `2`. -/
theorem cycleGraph4LinearDecomposition_adhesionLe_two :
    cycleGraph4LinearDecomposition.adhesionLe 2 := by
  intro i hi
  refine ⟨Set.toFinite _, ?_⟩
  rcases i with ⟨n, hn⟩
  have hn' : n < 4 := hn
  have hi' : n + 1 < 4 := hi
  rcases n with _ | _ | _ | _ | n
  · have hsub :
        cycleGraph4LinearDecomposition.bag ⟨0, by decide⟩ ∩
            cycleGraph4LinearDecomposition.bag ⟨1, by decide⟩ ⊆
          ({0, 1} : Set (Fin 4)) := fun x hx ↦ hx.1
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · have hsub :
        cycleGraph4LinearDecomposition.bag ⟨1, by decide⟩ ∩
            cycleGraph4LinearDecomposition.bag ⟨2, by decide⟩ ⊆
          ({0, 2} : Set (Fin 4)) := by
      intro x ⟨hx1, hx2⟩
      fin_cases x <;> simp_all [cycleGraph4LinearDecomposition]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · have hsub :
        cycleGraph4LinearDecomposition.bag ⟨2, by decide⟩ ∩
            cycleGraph4LinearDecomposition.bag ⟨3, by decide⟩ ⊆
          ({0, 3} : Set (Fin 4)) := fun x hx ↦ hx.2
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · exfalso; omega
  · exfalso; omega

end Witnesses

end SimpleGraph
