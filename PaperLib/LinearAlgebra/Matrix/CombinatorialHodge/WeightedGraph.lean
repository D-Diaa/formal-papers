module

public import PaperLib.LinearAlgebra.Matrix.CombinatorialHodge.Subspace
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Weighted Graph Coboundary Operators and Spanning-Tree Potentials

Weighted divergence pairing, positive-support-graph connectivity criteria for nonlinear zero-sum
identifiability, and spanning-tree exact potentials with two-tree separation for non-STACM
skew-symmetric matrices, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.posSupportGraph`: undirected positive-entry support graph of a weight matrix
  `W : Matrix V V ℝ` with adjacency `i ≠ j ∧ (0 < W i j ∨ 0 < W j i)`.
* `PaperLib.Matrix.treeZeroSumPotential`: the unique zero-sum rating vector `V → ℝ` induced by
  restricting a skew-symmetric matrix `A` to a spanning tree `T`.

## Main results

* `PaperLib.Matrix.IsSymm.isSkewSymm_hadamard`, `PaperLib.Matrix.sum_mul_combDiv_hadamard_eq`:
  skew-symmetry of `W ⊙ X` and the weighted divergence pairing identity
  `2 * card V * ∑ i, u i * combDiv (W ⊙ X) i = ∑ i, ∑ j, W i j * (u i - u j) * X i j`.
* `PaperLib.Matrix.isSkewSymm_map_sub_map`, `PaperLib.Matrix.isSkewSymm_map_combGrad_sub`,
  `PaperLib.Matrix.sum_sub_mul_combDiv_hadamard_map_eq`: skew-symmetry and weighted divergence
  pairing for shifted-antisymmetric scalar maps `A.map ϕ` satisfying `ϕ (-x) + ϕ x = c`.
* `PaperLib.Matrix.sub_eq_of_preconnected_of_combDiv_hadamard_map_eq`,
  `PaperLib.Matrix.eq_of_preconnected_of_sum_eq_of_combDiv_hadamard_map_eq`,
  `PaperLib.Matrix.eq_of_connected_of_sum_eq_of_combDiv_hadamard_map_eq`: connected-support
  injectivity for strictly monotone shifted-antisymmetric maps.
* `PaperLib.Matrix.exists_ne_zeroSum_combDiv_hadamard_eq_of_not_connected`,
  `PaperLib.Matrix.injective_zeroSum_combDiv_hadamard_map_iff_connected`: disconnected-support
  non-identifiability and exact connectivity characterization on `Submodule.zeroSum ℝ ℝ V`.
* `PaperLib.Matrix.existsUnique_zeroSum_combGrad_eq_on_tree`,
  `PaperLib.Matrix.walkWeight_eq_sub_of_adj_eq`,
  `PaperLib.Matrix.treeZeroSumPotential_sub_eq_walkWeight`: unique zero-sum potential of any
  skew-symmetric matrix restricted to a spanning tree `T`, and walk-weight telescoping along walks
  in `T`.
* `PaperLib.Matrix.exists_spanning_trees_walkWeight_ne_of_not_isSTACM`,
  `PaperLib.Matrix.isSTACM_iff_treeZeroSumPotential_eq`: explicit two-tree separation for non-STACM
  skew-symmetric matrices and spanning-tree characterization of STACMs.

## References

* X. Jiang, L.-H. Lim, Y. Yao, and Y. Ye, *Statistical ranking and combinatorial Hodge theory*,
  Mathematical Programming (2011), doi:10.1007/s10107-010-0419-x.
* L.-H. Lim, *Hodge Laplacians on Graphs*, SIAM Review (2020), doi:10.1137/18m1223101.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* J. Oxley, *Matroid Theory*, Oxford University Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 978-0-19-856694-6.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped BigOperators _root_.Matrix

section SupportAndHadamard

variable {V : Type*}

/-- The undirected positive-entry support graph of a real weight matrix `W : Matrix V V ℝ`, with
an edge between distinct vertices `i` and `j` whenever `0 < W i j` or `0 < W j i`. -/
def posSupportGraph (W : Matrix V V ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (0 < W i j ∨ 0 < W j i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `PaperLib.Matrix.posSupportGraph`. -/
lemma posSupportGraph_def (W : Matrix V V ℝ) :
    posSupportGraph W =
      { Adj := fun i j ↦ i ≠ j ∧ (0 < W i j ∨ 0 < W j i)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization in `PaperLib.Matrix.posSupportGraph W`. -/
@[simp, grind =]
lemma posSupportGraph_adj (W : Matrix V V ℝ) (i j : V) :
    (posSupportGraph W).Adj i j ↔ i ≠ j ∧ (0 < W i j ∨ 0 < W j i) := by rfl

/-- For a symmetric weight matrix `W`, `i` and `j` are adjacent in `posSupportGraph W` if and only
if `i ≠ j` and `0 < W i j`. -/
lemma posSupportGraph_adj_of_isSymm {W : Matrix V V ℝ} (hW : W.IsSymm) (i j : V) :
    (posSupportGraph W).Adj i j ↔ i ≠ j ∧ 0 < W i j := by
  rw [posSupportGraph_adj, hW.apply i j, or_self]

/-- For a symmetric zero-diagonal weight matrix `W`, `i` and `j` are adjacent in
`posSupportGraph W` if and only if `0 < W i j`. -/
lemma posSupportGraph_adj_of_isSymm_of_diag_eq_zero {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hdiag : ∀ k, W k k = 0) (i j : V) :
    (posSupportGraph W).Adj i j ↔ 0 < W i j := by
  rw [posSupportGraph_adj_of_isSymm hW]
  refine ⟨And.right, fun hpos ↦ ⟨?_, hpos⟩⟩
  rintro rfl
  linarith [hdiag i]

/-- The Hadamard product of a symmetric matrix and a skew-symmetric matrix is skew-symmetric. -/
theorem IsSymm.isSkewSymm_hadamard {W X : Matrix V V ℝ} (hW : W.IsSymm) (hX : IsSkewSymm X) :
    IsSkewSymm (W ⊙ X) := by
  rw [_root_.Matrix.IsSkewSymm.ext_iff]
  intro i j
  simp only [_root_.Matrix.hadamard_apply, hW.apply i j, hX.apply i j, mul_neg]

/-- If `ϕ : ℝ → ℝ` satisfies the shifted-antisymmetry identity `ϕ (-x) + ϕ x = c` for all `x`, then
for any two skew-symmetric matrices `A` and `B`, the difference `A.map ϕ - B.map ϕ` is
skew-symmetric. -/
theorem isSkewSymm_map_sub_map {A B : Matrix V V ℝ} (hA : IsSkewSymm A)
    (hB : IsSkewSymm B) {ϕ : ℝ → ℝ} {c : ℝ} (hϕ : ∀ x : ℝ, ϕ (-x) + ϕ x = c) :
    IsSkewSymm (A.map ϕ - B.map ϕ) := by
  rw [_root_.Matrix.IsSkewSymm.ext_iff]
  intro i j
  simp only [_root_.Matrix.sub_apply, _root_.Matrix.map_apply, hA.apply i j, hB.apply i j]
  have h1 := hϕ (A i j)
  have h2 := hϕ (B i j)
  linarith

/-- If `ϕ : ℝ → ℝ` satisfies `ϕ (-x) + ϕ x = c` for all `x`, then for any rating vectors
`r₁ r₂ : V → ℝ`, the difference `(combGrad r₁).map ϕ - (combGrad r₂).map ϕ` is
skew-symmetric. -/
theorem isSkewSymm_map_combGrad_sub {ϕ : ℝ → ℝ} {c : ℝ}
    (hϕ : ∀ x : ℝ, ϕ (-x) + ϕ x = c) (r₁ r₂ : V → ℝ) :
    IsSkewSymm ((combGrad r₁).map ϕ - (combGrad r₂).map ϕ) :=
  isSkewSymm_map_sub_map (isSkewSymm_combGrad r₁) (isSkewSymm_combGrad r₂) hϕ

/-- Pointwise nonnegativity of the weighted monotone edge-difference pairing summand when
`0 ≤ W i j` and `ϕ` is strictly increasing. -/
theorem hadamard_map_summand_nonneg {W : Matrix V V ℝ} {ϕ : ℝ → ℝ} (hϕ_mono : StrictMono ϕ)
    (r₁ r₂ : V → ℝ) {i j : V} (hW : 0 ≤ W i j) :
    0 ≤ W i j * ((r₁ i - r₂ i) - (r₁ j - r₂ j)) * (ϕ (r₁ i - r₁ j) - ϕ (r₂ i - r₂ j)) := by
  have hrearr : (r₁ i - r₂ i) - (r₁ j - r₂ j) = (r₁ i - r₁ j) - (r₂ i - r₂ j) := by ring
  rw [hrearr, mul_assoc]
  refine mul_nonneg hW ?_
  rcases lt_trichotomy (r₁ i - r₁ j) (r₂ i - r₂ j) with hlt | heq | hgt
  · exact le_of_lt (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hϕ_mono hlt)))
  · rw [heq, sub_self, zero_mul]
  · exact le_of_lt (mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (hϕ_mono hgt)))

/-- Strict positivity of the weighted monotone edge-difference pairing summand whenever `0 < W i j`,
`ϕ` is strictly increasing, and `r₁ i - r₂ i ≠ r₁ j - r₂ j`. -/
theorem hadamard_map_summand_pos {W : Matrix V V ℝ} {ϕ : ℝ → ℝ} (hϕ_mono : StrictMono ϕ)
    {r₁ r₂ : V → ℝ} {i j : V} (hW : 0 < W i j) (hne : r₁ i - r₂ i ≠ r₁ j - r₂ j) :
    0 < W i j * ((r₁ i - r₂ i) - (r₁ j - r₂ j)) * (ϕ (r₁ i - r₁ j) - ϕ (r₂ i - r₂ j)) := by
  have hrearr : (r₁ i - r₂ i) - (r₁ j - r₂ j) = (r₁ i - r₁ j) - (r₂ i - r₂ j) := by ring
  rw [hrearr, mul_assoc]
  refine mul_pos hW ?_
  rcases lt_trichotomy (r₁ i - r₁ j) (r₂ i - r₂ j) with hlt | heq | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hϕ_mono hlt))
  · exfalso
    apply hne
    linarith
  · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (hϕ_mono hgt))

/-- If a vector `r : V → ℝ` satisfies `r i - r j = A i j` on every edge of a simple graph `G`, then
along every walk `p : G.Walk u w` the walk weight `walkWeight A p` telescopes to `r u - r w`. -/
theorem walkWeight_eq_sub_of_adj_eq {G : SimpleGraph V} {A : Matrix V V ℝ} {r : V → ℝ}
    (hr : ∀ i j : V, G.Adj i j → r i - r j = A i j) {u w : V} (p : G.Walk u w) :
    walkWeight A p = r u - r w := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [walkWeight_cons, ← hr _ _ h, ih]
    ring

/-- Parent-pointer simple graph on `V` rooted at `root` with parent map `parent : V → V`. -/
private def parentTreeGraph (root : V) (parent : V → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Every parent-pointer graph of depth at most `2` (`∀ x, parent (parent x) = root`) is a
spanning tree on `V`. -/
private lemma isTree_parentTreeGraph (root : V) (parent : V → V)
    (hdepth : ∀ x : V, parent (parent x) = root) :
    (parentTreeGraph root parent).IsTree := by
  let G := parentTreeGraph root parent
  have hne_parent : ∀ x : V, x ≠ root → x ≠ parent x := by
    intro x hx hEq
    apply hx
    have h1 : parent x = root := by
      have := hdepth x
      rwa [← hEq] at this
    exact hEq.trans h1
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨root, fun x ↦ ?_⟩
    by_cases hx : x = root
    · subst hx; exact SimpleGraph.Reachable.refl _
    · by_cases hpx : parent x = root
      · have hadj : G.Adj x root := ⟨hx, Or.inl ⟨hx, hpx⟩⟩
        exact hadj.symm.reachable
      · have hadj1 : G.Adj x (parent x) := ⟨hne_parent x hx, Or.inl ⟨hx, rfl⟩⟩
        have hadj2 : G.Adj (parent x) root := ⟨hpx, Or.inl ⟨hpx, hdepth x⟩⟩
        exact hadj2.symm.reachable.trans hadj1.symm.reachable
  have hbridge_parent : ∀ u : V, u ≠ root → G.IsBridge s(u, parent u) := by
    intro u hu
    rw [SimpleGraph.isBridge_iff]
    let Sub : Set V := {x : V | x = u ∨ (x ≠ root ∧ parent x = u)}
    have hu_mem : u ∈ Sub := Or.inl rfl
    have hpu_not_mem : parent u ∉ Sub := by
      rintro (hEq | ⟨_, hpp⟩)
      · exact hne_parent u hu hEq.symm
      · exact hu (hpp.symm.trans (hdepth u))
    have hstep : ∀ {a b : V}, (G.deleteEdges {s(u, parent u)}).Adj a b → a ∈ Sub → b ∈ Sub := by
      intro a b hadj ha
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
      rcases hadj with ⟨⟨hab_ne, hab_cases⟩, hne_edge⟩
      rcases ha with rfl | ⟨_, hpa⟩
      · rcases hab_cases with ⟨_, rfl⟩ | ⟨hb_ne, hpb⟩
        · exact (hne_edge rfl).elim
        · exact Or.inr ⟨hb_ne, hpb⟩
      · rcases hab_cases with ⟨_, rfl⟩ | ⟨_, hpb⟩
        · exact Or.inl hpa
        · exfalso
          apply hu
          have h1 := hdepth b
          rw [hpb, hpa] at h1
          exact h1
    have hwalk : ∀ {a b : V}, (G.deleteEdges {s(u, parent u)}).Walk a b → a ∈ Sub → b ∈ Sub := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | cons h _ ih => exact ih (hstep h ha)
    rintro ⟨w⟩
    exact hpu_not_mem (hwalk w hu_mem)
  have hacyc : G.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u v huv
    rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hbridge_parent u hu
    · rw [Sym2.eq_swap]
      exact hbridge_parent v hv
  exact ⟨hconn, hacyc⟩

end SupportAndHadamard

section WeightedPairingAndIdentifiability

variable {V : Type*} [Fintype V]

/-- **Weighted divergence pairing identity**: for any symmetric weight matrix `W`, skew-symmetric
matrix `X`, and vector `u : V → ℝ`,
`2 * |V| * ∑ i, u i * combDiv (W ⊙ X) i = ∑ i, ∑ j, W i j * (u i - u j) * X i j`. -/
theorem sum_mul_combDiv_hadamard_eq {W X : Matrix V V ℝ} (hW : W.IsSymm) (hX : IsSkewSymm X)
    (u : V → ℝ) :
    2 * (Fintype.card V : ℝ) * ∑ i : V, u i * combDiv (W ⊙ X) i =
      ∑ i : V, ∑ j : V, W i j * (u i - u j) * X i j := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [← frobInner_combGrad_eq u (IsSymm.isSkewSymm_hadamard hW hX),
      _root_.Matrix.frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [combGrad_apply, _root_.Matrix.hadamard_apply]
    ring

/-- Pairing identity for differences of Hadamard-weighted divergences of shifted-antisymmetric
scalar maps applied to combinatorial gradients. -/
theorem sum_sub_mul_combDiv_hadamard_map_eq {W : Matrix V V ℝ} (hW : W.IsSymm)
    {ϕ : ℝ → ℝ} {c : ℝ} (hϕ_symm : ∀ x : ℝ, ϕ (-x) + ϕ x = c) (r₁ r₂ : V → ℝ) :
    2 * (Fintype.card V : ℝ) *
        ∑ i : V, (r₁ i - r₂ i) *
          (combDiv (W ⊙ (combGrad r₁).map ϕ) i -
           combDiv (W ⊙ (combGrad r₂).map ϕ) i) =
      ∑ i : V, ∑ j : V, W i j * ((r₁ i - r₂ i) - (r₁ j - r₂ j)) *
        (ϕ (r₁ i - r₁ j) - ϕ (r₂ i - r₂ j)) := by
  let X := (combGrad r₁).map ϕ - (combGrad r₂).map ϕ
  have hX : IsSkewSymm X := isSkewSymm_map_combGrad_sub hϕ_symm r₁ r₂
  have hhad : W ⊙ (combGrad r₁).map ϕ - W ⊙ (combGrad r₂).map ϕ = W ⊙ X :=
    _root_.Matrix.ext fun i j ↦ (mul_sub (W i j) _ _).symm
  have hdiv : ∀ i : V,
      combDiv (W ⊙ (combGrad r₁).map ϕ) i - combDiv (W ⊙ (combGrad r₂).map ϕ) i =
        combDiv (W ⊙ X) i := fun i ↦ by
    rw [← Pi.sub_apply, ← combDiv_sub, hhad]
  simp_rw [hdiv]
  have hpair := sum_mul_combDiv_hadamard_eq hW hX (r₁ - r₂)
  simp only [Pi.sub_apply] at hpair
  rw [hpair]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [X, _root_.Matrix.sub_apply, _root_.Matrix.map_apply, combGrad_apply]

/-- If `W` is symmetric and entrywise nonnegative with preconnected positive support graph, and `ϕ`
is strictly increasing with `∃ c, ∀ x, ϕ (-x) + ϕ x = c`, then equality of the weighted divergences
`combDiv (W ⊙ (combGrad r₁).map ϕ) = combDiv (W ⊙ (combGrad r₂).map ϕ)` forces `r₁ - r₂` to be
constant across all vertices. -/
theorem sub_eq_of_preconnected_of_combDiv_hadamard_map_eq {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nn : ∀ i j : V, 0 ≤ W i j) {ϕ : ℝ → ℝ} (hϕ_mono : StrictMono ϕ)
    (hϕ_symm : ∃ c : ℝ, ∀ x : ℝ, ϕ (-x) + ϕ x = c)
    (hconn : (posSupportGraph W).Preconnected) {r₁ r₂ : V → ℝ}
    (heq : combDiv (W ⊙ (combGrad r₁).map ϕ) = combDiv (W ⊙ (combGrad r₂).map ϕ)) :
    ∀ i j : V, r₁ i - r₂ i = r₁ j - r₂ j := by
  rcases hϕ_symm with ⟨c, hc⟩
  have hsum_zero : ∑ a : V, ∑ b : V, W a b * ((r₁ a - r₂ a) - (r₁ b - r₂ b)) *
      (ϕ (r₁ a - r₁ b) - ϕ (r₂ a - r₂ b)) = 0 := by
    rw [← sum_sub_mul_combDiv_hadamard_map_eq hW hc r₁ r₂, heq]
    simp
  have hadj_eq : ∀ {a b : V}, (posSupportGraph W).Adj a b → r₁ a - r₂ a = r₁ b - r₂ b := by
    intro a b hadj
    have hWpos : 0 < W a b := ((posSupportGraph_adj_of_isSymm hW a b).mp hadj).2
    by_contra hne
    have hpos := hadamard_map_summand_pos hϕ_mono hWpos hne
    have houter : ∀ x ∈ (Finset.univ : Finset V),
        0 ≤ ∑ y : V, W x y * ((r₁ x - r₂ x) - (r₁ y - r₂ y)) *
          (ϕ (r₁ x - r₁ y) - ϕ (r₂ x - r₂ y)) := fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ hadamard_map_summand_nonneg hϕ_mono r₁ r₂ (hW_nn x y)
    have hrow_zero := (Finset.sum_eq_zero_iff_of_nonneg houter).mp hsum_zero a (Finset.mem_univ a)
    have hinner : ∀ y ∈ (Finset.univ : Finset V),
        0 ≤ W a y * ((r₁ a - r₂ a) - (r₁ y - r₂ y)) *
          (ϕ (r₁ a - r₁ y) - ϕ (r₂ a - r₂ y)) := fun y _ ↦
      hadamard_map_summand_nonneg hϕ_mono r₁ r₂ (hW_nn a y)
    have hentry_zero := (Finset.sum_eq_zero_iff_of_nonneg hinner).mp hrow_zero b (Finset.mem_univ b)
    linarith
  have hwalk : ∀ {a b : V}, (posSupportGraph W).Walk a b → r₁ a - r₂ a = r₁ b - r₂ b := by
    intro a b p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj_eq h).trans ih
  intro i j
  obtain ⟨p⟩ := hconn i j
  exact hwalk p

/-- Connected-support injectivity under equal vertex sums (preconnected + nonempty version):
if `(posSupportGraph W).Preconnected`, `V` is nonempty, `∑ i, r₁ i = ∑ i, r₂ i`, and the weighted
divergences of `(combGrad r₁).map ϕ` and `(combGrad r₂).map ϕ` coincide, then `r₁ = r₂`. -/
theorem eq_of_preconnected_of_sum_eq_of_combDiv_hadamard_map_eq [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nn : ∀ i j : V, 0 ≤ W i j)
    {ϕ : ℝ → ℝ} (hϕ_mono : StrictMono ϕ) (hϕ_symm : ∃ c : ℝ, ∀ x : ℝ, ϕ (-x) + ϕ x = c)
    (hconn : (posSupportGraph W).Preconnected) {r₁ r₂ : V → ℝ}
    (hsum : ∑ i : V, r₁ i = ∑ i : V, r₂ i)
    (heq : combDiv (W ⊙ (combGrad r₁).map ϕ) = combDiv (W ⊙ (combGrad r₂).map ϕ)) :
    r₁ = r₂ := by
  have hconst := sub_eq_of_preconnected_of_combDiv_hadamard_map_eq
    hW hW_nn hϕ_mono hϕ_symm hconn heq
  obtain ⟨j₀⟩ := ‹Nonempty V›
  have hm : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htot : ∑ i : V, (r₁ i - r₂ i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have htot2 : ∑ i : V, (r₁ i - r₂ i) = (Fintype.card V : ℝ) * (r₁ j₀ - r₂ j₀) := by
    have : ∑ i : V, (r₁ i - r₂ i) = ∑ _i : V, (r₁ j₀ - r₂ j₀) :=
      Finset.sum_congr rfl fun i _ ↦ hconst i j₀
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hj₀ : r₁ j₀ - r₂ j₀ = 0 := by
    rcases mul_eq_zero.mp (htot2.symm.trans htot) with hcard | hval
    · exact absurd hcard hm
    · exact hval
  ext i
  have hi := (hconst i j₀).trans hj₀
  linarith

/-- Connected-support injectivity under equal vertex sums: if `(posSupportGraph W).Connected`,
`∑ i, r₁ i = ∑ i, r₂ i`, and the weighted divergences of `(combGrad r₁).map ϕ` and
`(combGrad r₂).map ϕ` coincide, then `r₁ = r₂`. -/
theorem eq_of_connected_of_sum_eq_of_combDiv_hadamard_map_eq {W : Matrix V V ℝ}
    (hW : W.IsSymm) (hW_nn : ∀ i j : V, 0 ≤ W i j)
    {ϕ : ℝ → ℝ} (hϕ_mono : StrictMono ϕ) (hϕ_symm : ∃ c : ℝ, ∀ x : ℝ, ϕ (-x) + ϕ x = c)
    (hconn : (posSupportGraph W).Connected) {r₁ r₂ : V → ℝ}
    (hsum : ∑ i : V, r₁ i = ∑ i : V, r₂ i)
    (heq : combDiv (W ⊙ (combGrad r₁).map ϕ) = combDiv (W ⊙ (combGrad r₂).map ϕ)) :
    r₁ = r₂ := by
  have := hconn.nonempty
  exact eq_of_preconnected_of_sum_eq_of_combDiv_hadamard_map_eq
    hW hW_nn hϕ_mono hϕ_symm hconn.preconnected hsum heq

/-- **Disconnected support non-identifiability**: if `V` is nonempty, `W` is symmetric, entrywise
nonnegative, and zero-diagonal, and `posSupportGraph W` is not connected, then there exist distinct
zero-sum rating vectors `r₁, r₂ ∈ Submodule.zeroSum ℝ ℝ V` whose pairwise differences agree on
every pair with `W i j ≠ 0`, and which therefore produce identical Hadamard-weighted edge responses
and divergences for *every* response function `ϕ : ℝ → ℝ`. -/
theorem exists_ne_zeroSum_combDiv_hadamard_eq_of_not_connected [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsSymm) (hW_nn : ∀ i j : V, 0 ≤ W i j) (hW_diag : ∀ i : V, W i i = 0)
    (hnot : ¬(posSupportGraph W).Connected) :
    ∃ r₁ r₂ : V → ℝ,
      r₁ ∈ Submodule.zeroSum ℝ ℝ V ∧
      r₂ ∈ Submodule.zeroSum ℝ ℝ V ∧
      r₁ ≠ r₂ ∧
      (∀ i j : V, W i j ≠ 0 → r₁ i - r₁ j = r₂ i - r₂ j) ∧
      ∀ ϕ : ℝ → ℝ,
        W ⊙ (combGrad r₁).map ϕ = W ⊙ (combGrad r₂).map ϕ ∧
        combDiv (W ⊙ (combGrad r₁).map ϕ) = combDiv (W ⊙ (combGrad r₂).map ϕ) := by
  classical
  have hnot_pre : ¬(posSupportGraph W).Preconnected := fun hpre ↦ hnot ⟨hpre⟩
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₀, v₀, hunreach⟩ := hnot_pre
  let S : Finset V := Finset.univ.filter fun v ↦ (posSupportGraph W).Reachable u₀ v
  have hu₀ : u₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact SimpleGraph.Reachable.refl u₀
  have hv₀ : v₀ ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hunreach
  have hScard_lt : S.card < Fintype.card V := by
    rw [← Finset.card_univ]
    refine Finset.card_lt_card ⟨Finset.subset_univ S, fun hsub ↦ hv₀ (hsub (Finset.mem_univ v₀))⟩
  let r₁ : V → ℝ := 0
  let r₂ : V → ℝ := fun v ↦
    if v ∈ S then (Fintype.card V : ℝ) - (S.card : ℝ) else -(S.card : ℝ)
  have hr₁_mem : r₁ ∈ Submodule.zeroSum ℝ ℝ V := by
    rw [Submodule.mem_zeroSum_iff]
    simp [r₁]
  have hr₂_mem : r₂ ∈ Submodule.zeroSum ℝ ℝ V := by
    rw [Submodule.mem_zeroSum_iff]
    simp only [r₂]
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcompl_card : (Finset.univ.filter fun x : V ↦ x ∉ S).card = Fintype.card V - S.card := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (· ∈ S)
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at hadd
      omega
    simp only [Finset.sum_const, nsmul_eq_mul, hcompl_card]
    rw [Nat.cast_sub hScard_lt.le]
    ring
  have hr_ne : r₁ ≠ r₂ := by
    intro hEq
    have hval := congrFun hEq u₀
    simp only [r₁, r₂, Pi.zero_apply, hu₀, ↓reduceIte] at hval
    have hlt_cast : (S.card : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr hScard_lt
    linarith
  have hdiff_eq : ∀ i j : V, W i j ≠ 0 → r₁ i - r₁ j = r₂ i - r₂ j := by
    intro i j hWij
    have hWpos : 0 < W i j := lt_of_le_of_ne (hW_nn i j) (Ne.symm hWij)
    have hadj : (posSupportGraph W).Adj i j :=
      (posSupportGraph_adj_of_isSymm_of_diag_eq_zero hW hW_diag i j).mpr hWpos
    have hiff : i ∈ S ↔ j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ hi.trans hadj.reachable, fun hj ↦ hj.trans hadj.symm.reachable⟩
    by_cases hi : i ∈ S
    · have hj : j ∈ S := hiff.mp hi
      simp [r₁, r₂, hi, hj]
    · have hj : j ∉ S := fun hj ↦ hi (hiff.mpr hj)
      simp [r₁, r₂, hi, hj]
  refine ⟨r₁, r₂, hr₁_mem, hr₂_mem, hr_ne, hdiff_eq, fun ϕ ↦ ?_⟩
  have hmat : W ⊙ (combGrad r₁).map ϕ = W ⊙ (combGrad r₂).map ϕ := by
    ext i j
    simp only [_root_.Matrix.hadamard_apply, _root_.Matrix.map_apply, combGrad_apply]
    by_cases hWij : W i j = 0
    · simp [hWij]
    · rw [hdiff_eq i j hWij]
  exact ⟨hmat, congrArg combDiv hmat⟩

/-- **Exact support-connectivity characterization of zero-sum identifiability**: for a symmetric,
entrywise nonnegative, zero-diagonal weight matrix `W` on a nonempty finite vertex set `V` and any
strictly increasing shifted-antisymmetric link `ϕ`, the map
`r ↦ combDiv (W ⊙ (combGrad r).map ϕ)` is injective on `Submodule.zeroSum ℝ ℝ V` if and only if
`posSupportGraph W` is connected. -/
theorem injective_zeroSum_combDiv_hadamard_map_iff_connected [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsSymm) (hW_nn : ∀ i j : V, 0 ≤ W i j) (hW_diag : ∀ i : V, W i i = 0)
    {ϕ : ℝ → ℝ} (hϕ_mono : StrictMono ϕ) (hϕ_symm : ∃ c : ℝ, ∀ x : ℝ, ϕ (-x) + ϕ x = c) :
    Function.Injective
        (fun r : Submodule.zeroSum ℝ ℝ V ↦ combDiv (W ⊙ (combGrad r.1).map ϕ)) ↔
      (posSupportGraph W).Connected := by
  constructor
  · intro hinj
    by_contra hnot
    obtain ⟨r₁, r₂, hr₁, hr₂, hne, _, hϕ_all⟩ :=
      exists_ne_zeroSum_combDiv_hadamard_eq_of_not_connected hW hW_nn hW_diag hnot
    have heq := hinj (a₁ := ⟨r₁, hr₁⟩) (a₂ := ⟨r₂, hr₂⟩) (hϕ_all ϕ).2
    exact hne (congrArg Subtype.val heq)
  · intro hconn r₁ r₂ heq
    apply Subtype.ext
    have hsum : ∑ i : V, r₁.1 i = ∑ i : V, r₂.1 i := by
      rw [Submodule.mem_zeroSum_iff.mp r₁.2, Submodule.mem_zeroSum_iff.mp r₂.2]
    exact eq_of_connected_of_sum_eq_of_combDiv_hadamard_map_eq
      hW hW_nn hϕ_mono hϕ_symm hconn hsum heq

end WeightedPairingAndIdentifiability

section SpanningTrees

variable {V : Type*} [Fintype V]

/-- **Unique zero-sum potential on a spanning tree**: for every spanning tree `T : SimpleGraph V`
and every skew-symmetric matrix `A : Matrix V V ℝ`, there exists a unique rating vector `r : V → ℝ`
with zero sum `∑ i, r i = 0` whose gradient matches `A` on every edge of `T`
(`∀ i j, T.Adj i j → r i - r j = A i j`). -/
theorem existsUnique_zeroSum_combGrad_eq_on_tree {T : SimpleGraph V} (hT : T.IsTree)
    {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    ∃! r : V → ℝ, (∑ i : V, r i = 0) ∧ ∀ i j : V, T.Adj i j → r i - r j = A i j := by
  have hne : Nonempty V := hT.connected.nonempty
  obtain ⟨v₀⟩ := hne
  have hm : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hT.connected.nonempty).ne'
  let p : ∀ x : V, T.Walk v₀ x := fun x ↦ (hT.existsUnique_path v₀ x).choose
  have hp_path : ∀ x : V, (p x).IsPath := fun x ↦ (hT.existsUnique_path v₀ x).choose_spec.1
  have hp_uniq : ∀ (x : V) (q : T.Walk v₀ x), q.IsPath → q = p x :=
    fun x q hq ↦ (hT.existsUnique_path v₀ x).choose_spec.2 q hq
  let raw : V → ℝ := fun x ↦ -walkWeight A (p x)
  have hraw_adj : ∀ i j : V, T.Adj i j → raw i - raw j = A i j := by
    intro i j hadj
    by_cases hi : i ∈ (p j).support
    · have hconcat : p j = (p i).concat hadj :=
        hT.isAcyclic.path_concat (hp_path i) (hp_path j) hadj hi
      have hw : walkWeight A (p j) = walkWeight A (p i) + A i j := by
        rw [hconcat, SimpleGraph.Walk.concat_eq_append, walkWeight_append, walkWeight_cons,
          walkWeight_nil, add_zero]
      simp only [raw, hw]
      ring
    · have hconcat_path : ((p j).concat hadj.symm).IsPath :=
        (hp_path j).concat hi hadj.symm
      have hconcat : p i = (p j).concat hadj.symm :=
        (hp_uniq i _ hconcat_path).symm
      have hw : walkWeight A (p i) = walkWeight A (p j) + A j i := by
        rw [hconcat, SimpleGraph.Walk.concat_eq_append, walkWeight_append, walkWeight_cons,
          walkWeight_nil, add_zero]
      simp only [raw, hw, hA.apply i j]
      ring
  let μ : ℝ := (∑ k : V, raw k) / (Fintype.card V : ℝ)
  let r₀ : V → ℝ := fun x ↦ raw x - μ
  have hsum0 : ∑ u : V, r₀ u = 0 := by
    simp only [r₀, μ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hm, sub_self]
  have hr₀_adj : ∀ i j : V, T.Adj i j → r₀ i - r₀ j = A i j := by
    intro i j hadj
    simp only [r₀]
    linarith [hraw_adj i j hadj]
  refine ⟨r₀, ⟨hsum0, hr₀_adj⟩, ?_⟩
  rintro r ⟨hsum, hadj⟩
  have hconst : ∀ u w : V, r u - r₀ u = r w - r₀ w := by
    intro u w
    obtain ⟨q⟩ := hT.connected u w
    have h1 := walkWeight_eq_sub_of_adj_eq hadj q
    have h2 := walkWeight_eq_sub_of_adj_eq hr₀_adj q
    linarith
  have htot : ∑ u : V, (r u - r₀ u) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, hsum0, sub_self]
  have htot2 : ∑ u : V, (r u - r₀ u) = (Fintype.card V : ℝ) * (r v₀ - r₀ v₀) := by
    have : ∑ u : V, (r u - r₀ u) = ∑ _u : V, (r v₀ - r₀ v₀) :=
      Finset.sum_congr rfl fun u _ ↦ hconst u v₀
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hv₀ : r v₀ - r₀ v₀ = 0 := by
    rcases mul_eq_zero.mp (htot2.symm.trans htot) with hcard | hval
    · exact absurd hcard hm
    · exact hval
  ext u
  linarith [(hconst u v₀).trans hv₀]

/-- The unique zero-sum rating vector `r : V → ℝ` induced by restricting a skew-symmetric matrix
`A` to a spanning tree `T : SimpleGraph V`. -/
noncomputable def treeZeroSumPotential {T : SimpleGraph V} (hT : T.IsTree)
    {A : Matrix V V ℝ} (hA : IsSkewSymm A) : V → ℝ :=
  (existsUnique_zeroSum_combGrad_eq_on_tree hT hA).choose

/-- The spanning-tree potential `PaperLib.Matrix.treeZeroSumPotential hT hA` has zero total sum. -/
@[simp]
lemma sum_treeZeroSumPotential_eq_zero {T : SimpleGraph V} (hT : T.IsTree)
    {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    ∑ i : V, treeZeroSumPotential hT hA i = 0 :=
  (existsUnique_zeroSum_combGrad_eq_on_tree hT hA).choose_spec.1.1

/-- Membership of `PaperLib.Matrix.treeZeroSumPotential hT hA` in `Submodule.zeroSum ℝ ℝ V`. -/
lemma mem_zeroSum_treeZeroSumPotential {T : SimpleGraph V} (hT : T.IsTree)
    {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    treeZeroSumPotential hT hA ∈ Submodule.zeroSum ℝ ℝ V :=
  Submodule.mem_zeroSum_iff.mpr (sum_treeZeroSumPotential_eq_zero hT hA)

/-- Along each edge of `T`, the difference of `PaperLib.Matrix.treeZeroSumPotential hT hA` equals
the matrix entry `A i j`. -/
lemma treeZeroSumPotential_sub_eq_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    {A : Matrix V V ℝ} (hA : IsSkewSymm A) {i j : V} (hadj : T.Adj i j) :
    treeZeroSumPotential hT hA i - treeZeroSumPotential hT hA j = A i j :=
  (existsUnique_zeroSum_combGrad_eq_on_tree hT hA).choose_spec.1.2 i j hadj

/-- Along any walk `p : T.Walk u w` in a spanning tree `T` (and in particular along the unique
simple path in `T` between `u` and `w`), the difference of `treeZeroSumPotential hT hA` equals
`walkWeight A p`. -/
theorem treeZeroSumPotential_sub_eq_walkWeight {T : SimpleGraph V} (hT : T.IsTree)
    {A : Matrix V V ℝ} (hA : IsSkewSymm A) {u w : V} (p : T.Walk u w) :
    treeZeroSumPotential hT hA u - treeZeroSumPotential hT hA w = walkWeight A p :=
  (walkWeight_eq_sub_of_adj_eq (fun _ _ ↦ treeZeroSumPotential_sub_eq_of_adj hT hA) p).symm

/-- Uniqueness characterization of `PaperLib.Matrix.treeZeroSumPotential hT hA`. -/
lemma eq_treeZeroSumPotential_of_sum_eq_zero {T : SimpleGraph V} (hT : T.IsTree)
    {A : Matrix V V ℝ} (hA : IsSkewSymm A) {r : V → ℝ}
    (hsum : ∑ i : V, r i = 0) (hadj : ∀ i j : V, T.Adj i j → r i - r j = A i j) :
    r = treeZeroSumPotential hT hA :=
  (existsUnique_zeroSum_combGrad_eq_on_tree hT hA).choose_spec.2 r ⟨hsum, hadj⟩

/-- **Two-tree separation for non-STACM skew-symmetric matrices**: if `A` is skew-symmetric and not
a STACM, then there exist two spanning trees `T₁` and `T₂` on `V` whose unique zero-sum potentials
disagree (`treeZeroSumPotential hT₁ hA ≠ treeZeroSumPotential hT₂ hA`), and there exist vertices
`u, w : V` and simple paths `p₁` in `T₁` and `p₂` in `T₂` from `u` to `w` with distinct
`A`-weights. -/
theorem exists_spanning_trees_walkWeight_ne_of_not_isSTACM {A : Matrix V V ℝ}
    (hA : IsSkewSymm A) (hnot : ¬IsSTACM A) :
    ∃ (T₁ : SimpleGraph V) (hT₁ : T₁.IsTree) (T₂ : SimpleGraph V) (hT₂ : T₂.IsTree),
      treeZeroSumPotential hT₁ hA ≠ treeZeroSumPotential hT₂ hA ∧
      ∃ (u w : V) (p₁ : T₁.Walk u w) (p₂ : T₂.Walk u w),
        p₁.IsPath ∧ p₂.IsPath ∧ walkWeight A p₁ ≠ walkWeight A p₂ := by
  classical
  have : Nonempty V := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exfalso
      apply hnot
      rw [isSTACM_def]
      exact ⟨0, _root_.Matrix.ext fun i _ ↦ (hV.false i).elim⟩
    · exact hV
  obtain ⟨i, j, k, hij, hjk, hik, htri⟩ := exists_distinct_triangle_ne_zero hA hnot
  let T₁ : SimpleGraph V := parentTreeGraph i (fun _ ↦ i)
  have hT₁ : T₁.IsTree := isTree_parentTreeGraph i (fun _ ↦ i) (fun _ ↦ rfl)
  let π₂ : V → V := fun x ↦ if x = k then j else i
  have hπ₂_depth : ∀ x : V, π₂ (π₂ x) = i := by
    intro x
    by_cases hx : x = k
    · simp [π₂, hx, hjk]
    · simp [π₂, hx, hik]
  let T₂ : SimpleGraph V := parentTreeGraph i π₂
  have hT₂ : T₂.IsTree := isTree_parentTreeGraph i π₂ hπ₂_depth
  have hadj₁_ik : T₁.Adj i k := ⟨hik, Or.inr ⟨hik.symm, rfl⟩⟩
  have hadj₂_ij : T₂.Adj i j := ⟨hij, Or.inr ⟨hij.symm, by simp [π₂, hjk]⟩⟩
  have hadj₂_jk : T₂.Adj j k := ⟨hjk, Or.inr ⟨hik.symm, by simp [π₂]⟩⟩
  let p₁ : T₁.Walk i k := .cons hadj₁_ik .nil
  let p₂ : T₂.Walk i k := .cons hadj₂_ij (.cons hadj₂_jk .nil)
  have hp₁ : p₁.IsPath := hadj₁_ik.isPath_toWalk
  have hp₂ : p₂.IsPath := by
    refine SimpleGraph.Walk.IsPath.cons hadj₂_jk.isPath_toWalk ?_
    simp [hij, hik]
  have hw_ne : walkWeight A p₁ ≠ walkWeight A p₂ := by
    simp only [p₁, p₂, walkWeight_cons, walkWeight_nil, add_zero]
    intro hEq
    apply htri
    linarith [hA.apply i k]
  have hpot_ne : treeZeroSumPotential hT₁ hA ≠ treeZeroSumPotential hT₂ hA := by
    intro hEq
    apply hw_ne
    rw [← treeZeroSumPotential_sub_eq_walkWeight hT₁ hA p₁,
      ← treeZeroSumPotential_sub_eq_walkWeight hT₂ hA p₂, hEq]
  exact ⟨T₁, hT₁, T₂, hT₂, hpot_ne, i, k, p₁, p₂, hp₁, hp₂, hw_ne⟩

/-- A skew-symmetric matrix `A` on a nonempty finite set `V` is a STACM if and only if all spanning
trees on `V` induce the same zero-sum potential. -/
theorem isSTACM_iff_treeZeroSumPotential_eq [Nonempty V] {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    IsSTACM A ↔
      ∀ (T₁ : SimpleGraph V) (hT₁ : T₁.IsTree) (T₂ : SimpleGraph V) (hT₂ : T₂.IsTree),
        treeZeroSumPotential hT₁ hA = treeZeroSumPotential hT₂ hA := by
  constructor
  · intro hstacm T₁ hT₁ T₂ hT₂
    rw [isSTACM_def] at hstacm
    rcases hstacm with ⟨v, rfl⟩
    have hm : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let r₀ : V → ℝ := fun x ↦ v x - (∑ y : V, v y) / (Fintype.card V : ℝ)
    have hr₀_sum : ∑ x : V, r₀ x = 0 := by
      simp only [r₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hm, sub_self]
    have hr₀_adj₁ : ∀ i j : V, T₁.Adj i j → r₀ i - r₀ j = combGrad v i j := by
      intro i j _
      simp only [r₀, combGrad_apply]
      ring
    have hr₀_adj₂ : ∀ i j : V, T₂.Adj i j → r₀ i - r₀ j = combGrad v i j := by
      intro i j _
      simp only [r₀, combGrad_apply]
      ring
    rw [← eq_treeZeroSumPotential_of_sum_eq_zero hT₁ hA hr₀_sum hr₀_adj₁,
      ← eq_treeZeroSumPotential_of_sum_eq_zero hT₂ hA hr₀_sum hr₀_adj₂]
  · intro hall
    by_contra hnot
    obtain ⟨T₁, hT₁, T₂, hT₂, hne, _⟩ :=
      exists_spanning_trees_walkWeight_ne_of_not_isSTACM hA hnot
    exact hne (hall T₁ hT₁ T₂ hT₂)

end SpanningTrees

end PaperLib.Matrix
