module

public import PaperLib.Combinatorics.Digraph.BoxProduct
public import PaperLib.InformationTheory.Entropy.PermutationEntropy.Basic

import Mathlib.Tactic.FinCases

/-!
# Permutation Entropy for Signals on Directed Graphs

This module develops the Fabila-Carrasco–Tan–Escudero permutation entropy for real-valued signals
on finite directed graphs (`PaperLib.InformationTheory.graphPermutationEntropy`), built from
exact-length directed walk out-neighborhood means (`PaperLib.InformationTheory.graphWalkMean`),
active vertex sets (`PaperLib.InformationTheory.graphActiveVertices`), and delay-$L$,
dimension-$m$ graph embedding vectors (`PaperLib.InformationTheory.graphEmbeddingVec`). We
establish digraph-isomorphism invariance, positive affine invariance, normalized $[0, 1]$ bounds,
vanishing on constant signals, exact reduction on directed paths `Digraph.orientedPath n` to
univariate Bandt–Pompe permutation entropy, the adjacency-matrix power representation under
walk-multiplicity at most $1$ (in particular at steps $r = 0, 1$ and on all out-forests), and the
Cartesian box-product counterexample on $\vec{P}_3 \square K_2$ at walk length $r = 2$.

## Main definitions

- `PaperLib.InformationTheory.graphWalkMean`: exact-length directed walk out-neighborhood mean.
- `PaperLib.InformationTheory.graphActiveVertices`: active vertex set with nonempty $(k L)$-walk
  out-neighborhoods for all $k < m$.
- `PaperLib.InformationTheory.graphEmbeddingVec`: delay-$L$, dimension-$m$ graph embedding vector.
- `PaperLib.InformationTheory.graphPermutationEntropy`: Fabila-Carrasco–Tan–Escudero graph
  permutation entropy.

## Main results

- `PaperLib.InformationTheory.graphWalkMean_zero`,
  `PaperLib.InformationTheory.graphWalkMean_const`,
  `PaperLib.InformationTheory.graphWalkMean_affine`,
  `PaperLib.InformationTheory.mem_graphActiveVertices_iff`,
  `PaperLib.InformationTheory.graphActiveVertices_eq_univ_of_forall_exists_adj`,
  `PaperLib.InformationTheory.graphEmbeddingVec_apply`.
- `PaperLib.InformationTheory.graphWalkMean_iso`,
  `PaperLib.InformationTheory.graphActiveVertices_iso`,
  `PaperLib.InformationTheory.graphEmbeddingVec_iso`,
  `PaperLib.InformationTheory.graphPermutationEntropy_iso`,
  `PaperLib.InformationTheory.graphPermutationEntropy_affine_pos`,
  `PaperLib.InformationTheory.graphPermutationEntropy_nonneg`,
  `PaperLib.InformationTheory.graphPermutationEntropy_le_one`,
  `PaperLib.InformationTheory.graphPermutationEntropy_const`.
- `PaperLib.InformationTheory.walkOutFinset_orientedPath_of_lt`,
  `PaperLib.InformationTheory.walkOutFinset_orientedPath_of_le`,
  `PaperLib.InformationTheory.nonempty_walkOutFinset_orientedPath_iff`,
  `PaperLib.InformationTheory.graphWalkMean_orientedPath_of_lt`,
  `PaperLib.InformationTheory.graphActiveVertices_orientedPath`,
  `PaperLib.InformationTheory.graphEmbeddingVec_orientedPath_eq_timeEmbeddingVec`,
  `PaperLib.InformationTheory.graphPermutationEntropy_orientedPath_eq_permutationEntropy`.
- `PaperLib.InformationTheory.graphWalkMean_eq_adjMatrix_pow_mulVec_div`,
  `PaperLib.InformationTheory.graphWalkMean_zero_eq_adjMatrix_pow_div`,
  `PaperLib.InformationTheory.graphWalkMean_one_eq_adjMatrix_pow_div`,
  `PaperLib.InformationTheory.graphWalkMean_eq_adjMatrix_pow_div_of_isOutForest`,
  `PaperLib.InformationTheory.graphWalkMean_orientedPath_eq_adjMatrix_pow_div`,
  `PaperLib.InformationTheory.graphWalkMean_orientedPath_three_boxProd_top_indicator`,
  `PaperLib.InformationTheory.graphWalkMean_orientedPath_three_boxProd_top_const_one`.

## References

- J. S. Fabila-Carrasco, C. Tan, and J. Escudero, *Permutation Entropy for Graph Signals*, IEEE
  Transactions on Signal and Information Processing over Networks 8 (2022), 288–300.
  `doi:10.1109/tsipn.2022.3167333`
- C. Bandt and B. Pompe, *Permutation Entropy: A Natural Complexity Measure for Time Series*,
  Physical Review Letters 88 (2002), 174102. `doi:10.1103/physrevlett.88.174102`
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006.
  `doi:10.1002/047174882x`
-/

public section

open Finset Function
open scoped BigOperators Matrix

namespace PaperLib.InformationTheory

/-! ### 1. Walk out-neighborhood means and graph-signal permutation entropy -/

section Definitions

/-- The $r$-walk out-neighborhood mean $y_v^{(r)} = |N_r^+(v)|^{-1} \sum_{w \in N_r^+(v)} x(w)$ of
a real-valued signal $x : V \to \mathbb{R}$ at vertex $v$ in a finite directed graph $D$ (taking
value $0$ when $N_r^+(v) = \emptyset$). -/
noncomputable def graphWalkMean {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (r : ℕ) (v : V) : ℝ :=
  (∑ w ∈ D.walkOutFinset r v, x w) / (#(D.walkOutFinset r v) : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.graphWalkMean`. -/
lemma graphWalkMean_def {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (r : ℕ) (v : V) :
    graphWalkMean D x r v =
      (∑ w ∈ D.walkOutFinset r v, x w) / (#(D.walkOutFinset r v) : ℝ) := by rfl

/-- When the $r$-walk out-neighborhood of $v$ is empty, `PaperLib.InformationTheory.graphWalkMean`
vanishes. -/
theorem graphWalkMean_eq_zero_of_walkOutFinset_eq_empty {V : Type*} [Fintype V]
    {D : Digraph V} {r : ℕ} {v : V} (hempty : D.walkOutFinset r v = ∅) (x : V → ℝ) :
    graphWalkMean D x r v = 0 := by
  simp [graphWalkMean_def, hempty]

/-- At walk length $r = 0$, the out-neighborhood mean at $v$ equals the signal value $x(v)$. -/
@[simp]
theorem graphWalkMean_zero {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ) (v : V) :
    graphWalkMean D x 0 v = x v := by
  rw [graphWalkMean_def, Digraph.walkOutFinset_zero]
  simp

/-- On any nonempty $r$-walk out-neighborhood, the mean of a constant signal $c$ equals $c$. -/
theorem graphWalkMean_const {V : Type*} [Fintype V] {D : Digraph V} {r : ℕ} {v : V} {c : ℝ}
    (hne : (D.walkOutFinset r v).Nonempty) :
    graphWalkMean D (fun _ ↦ c) r v = c := by
  have hne' : (#(D.walkOutFinset r v) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [graphWalkMean_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hne']

/-- On any nonempty $r$-walk out-neighborhood, `PaperLib.InformationTheory.graphWalkMean` commutes
with affine rescaling $w \mapsto a x(w) + b$. -/
theorem graphWalkMean_affine {V : Type*} [Fintype V] {D : Digraph V} {x : V → ℝ} {r : ℕ} {v : V}
    {a b : ℝ} (hne : (D.walkOutFinset r v).Nonempty) :
    graphWalkMean D (fun w ↦ a * x w + b) r v = a * graphWalkMean D x r v + b := by
  have hne' : (#(D.walkOutFinset r v) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [graphWalkMean_def, graphWalkMean_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, add_div, mul_div_assoc, mul_div_cancel_left₀ b hne']

/-- The active vertex set $V_{m, L}(D) = \{v \in V \mid \forall k < m,\, N_{k L}^+(v) \neq
\emptyset\}$ of vertices admitting nonempty $(k L)$-walk out-neighborhoods for all $0 \le k < m$. -/
noncomputable def graphActiveVertices {V : Type*} [Fintype V] (D : Digraph V) (m L : ℕ) :
    Finset V :=
  @Finset.filter V (fun v ↦ ∀ k < m, (D.walkOutFinset (k * L) v).Nonempty)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `PaperLib.InformationTheory.graphActiveVertices`. -/
lemma graphActiveVertices_def {V : Type*} [Fintype V] (D : Digraph V) (m L : ℕ) :
    graphActiveVertices D m L =
      @Finset.filter V (fun v ↦ ∀ k < m, (D.walkOutFinset (k * L) v).Nonempty)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `PaperLib.InformationTheory.graphActiveVertices`. -/
@[grind =]
theorem mem_graphActiveVertices_iff {V : Type*} [Fintype V] {D : Digraph V} {m L : ℕ} {v : V} :
    v ∈ graphActiveVertices D m L ↔ ∀ k < m, (D.walkOutFinset (k * L) v).Nonempty := by
  simp only [graphActiveVertices_def, @Finset.mem_filter V _ (Classical.decPred _),
    Finset.mem_univ, true_and]

/-- On a finite sink-free digraph (where every vertex has at least one outgoing arc), every vertex
is active for all $m, L \in \mathbb{N}$. -/
theorem graphActiveVertices_eq_univ_of_forall_exists_adj {V : Type*} [Fintype V]
    {D : Digraph V} {m L : ℕ} (h : ∀ u, ∃ w, D.Adj u w) :
    graphActiveVertices D m L = Finset.univ := by
  ext v
  simp only [mem_graphActiveVertices_iff, Finset.mem_univ, iff_true]
  intro k _
  exact Digraph.walkOutFinset_nonempty_of_forall_exists_adj h (k * L) v

/-- Delay-$L$, dimension-$m$ graph embedding vector $\mathbf{y}_v^{(m, L)} =
(y_v^{(k L)})_{k = 0}^{m - 1} \in \mathbb{R}^m$ of a signal $x : V \to \mathbb{R}$ at vertex $v$ in
a finite digraph $D$. -/
noncomputable def graphEmbeddingVec {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (m L : ℕ) (v : V) (k : Fin m) : ℝ :=
  graphWalkMean D x (k.val * L) v

/-- Definitional unfolding of `PaperLib.InformationTheory.graphEmbeddingVec` as an $m$-tuple. -/
lemma graphEmbeddingVec_def {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (m L : ℕ) (v : V) :
    graphEmbeddingVec D x m L v = fun k : Fin m ↦ graphWalkMean D x (k.val * L) v := by rfl

/-- Coordinate evaluation of `PaperLib.InformationTheory.graphEmbeddingVec`. -/
@[simp, grind =]
theorem graphEmbeddingVec_apply {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (m L : ℕ) (v : V) (k : Fin m) :
    graphEmbeddingVec D x m L v k = graphWalkMean D x (k.val * L) v := by rfl

/-- Fabila-Carrasco–Tan–Escudero graph permutation entropy $\mathrm{PE}_D(x, m, L)$ of a signal
$x : V \to \mathbb{R}$ on a finite directed graph $D$ at embedding dimension $m$ and delay $L$. -/
noncomputable def graphPermutationEntropy {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (m L : ℕ) : ℝ :=
  normalizedPermEntropy (patternFreq (graphActiveVertices D m L)
    (fun v ↦ ordinalPattern (graphEmbeddingVec D x m L v)))

/-- Definitional unfolding of `PaperLib.InformationTheory.graphPermutationEntropy`. -/
lemma graphPermutationEntropy_def {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (m L : ℕ) :
    graphPermutationEntropy D x m L =
      normalizedPermEntropy (patternFreq (graphActiveVertices D m L)
        (fun v ↦ ordinalPattern (graphEmbeddingVec D x m L v))) := by rfl

end Definitions

/-! ### 2. Isomorphism invariance, affine invariance, bounds, and constant signals -/

section Properties

/-- Digraph-isomorphism covariance of `PaperLib.InformationTheory.graphWalkMean`: for any digraph
isomorphism $\varphi : D_1 \xrightarrow{\sim} D_2$, the $r$-walk mean of $x$ at $\varphi(v)$ in
$D_2$ equals the $r$-walk mean of $x \circ \varphi$ at $v$ in $D_1$. -/
theorem graphWalkMean_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (x : V₂ → ℝ) (r : ℕ) (v : V₁) :
    graphWalkMean D₂ x r (φ v) = graphWalkMean D₁ (x ∘ φ) r v := by
  rw [graphWalkMean_def, graphWalkMean_def, φ.walkOutFinset_eq r v, Finset.sum_map, Finset.card_map]
  rfl

/-- Any digraph isomorphism $\varphi : D_1 \xrightarrow{\sim} D_2$ maps
`PaperLib.InformationTheory.graphActiveVertices` of $D_1$ onto
`PaperLib.InformationTheory.graphActiveVertices` of $D_2$. -/
theorem graphActiveVertices_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (m L : ℕ) :
    graphActiveVertices D₂ m L = (graphActiveVertices D₁ m L).map φ.toEquiv.toEmbedding := by
  ext y
  obtain ⟨v, rfl⟩ := φ.surjective y
  simp only [mem_graphActiveVertices_iff, Finset.mem_map, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, φ.injective.eq_iff, exists_eq_right, φ.walkOutFinset_eq,
    Finset.map_nonempty]

/-- Digraph-isomorphism covariance of `PaperLib.InformationTheory.graphEmbeddingVec`. -/
theorem graphEmbeddingVec_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (x : V₂ → ℝ) (m L : ℕ) (v : V₁) :
    graphEmbeddingVec D₂ x m L (φ v) = graphEmbeddingVec D₁ (x ∘ φ) m L v := by
  funext k
  simp only [graphEmbeddingVec_apply, graphWalkMean_iso]

/-- **Digraph-isomorphism invariance of graph permutation entropy**: for every digraph isomorphism
$\varphi : D_1 \xrightarrow{\sim} D_2$ and signal $x : V_2 \to \mathbb{R}$,
$\mathrm{PE}_{D_2}(x, m, L) = \mathrm{PE}_{D_1}(x \circ \varphi, m, L)$. -/
theorem graphPermutationEntropy_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (x : V₂ → ℝ) (m L : ℕ) :
    graphPermutationEntropy D₂ x m L = graphPermutationEntropy D₁ (x ∘ φ) m L := by
  rw [graphPermutationEntropy_def, graphPermutationEntropy_def]
  congr 1
  refine patternFreq_equiv φ.toEquiv (graphActiveVertices D₁ m L) (graphActiveVertices D₂ m L)
    _ _ (graphActiveVertices_iso φ m L) fun v _ ↦ ?_
  change ordinalPattern (graphEmbeddingVec D₂ x m L (φ v)) =
    ordinalPattern (graphEmbeddingVec D₁ (x ∘ φ) m L v)
  rw [graphEmbeddingVec_iso]

/-- **Positive affine invariance of graph permutation entropy**: for every $a > 0$ and
$b \in \mathbb{R}$, $\mathrm{PE}_D(a x + b \mathbf{1}, m, L) = \mathrm{PE}_D(x, m, L)$. -/
theorem graphPermutationEntropy_affine_pos {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (m L : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    graphPermutationEntropy D (fun v ↦ a * x v + b) m L = graphPermutationEntropy D x m L := by
  rw [graphPermutationEntropy_def, graphPermutationEntropy_def]
  congr 1
  refine patternFreq_congr rfl fun v hv ↦ ?_
  have hvec : graphEmbeddingVec D (fun w ↦ a * x w + b) m L v =
      fun k ↦ a * graphEmbeddingVec D x m L v k + b := by
    funext k
    simp only [graphEmbeddingVec_apply]
    exact graphWalkMean_affine ((mem_graphActiveVertices_iff.mp hv) k.val k.isLt)
  rw [hvec, ordinalPattern_affine_pos ha b]

/-- Graph permutation entropy is nonnegative for all $D$, $x$, $m$, and $L$. -/
theorem graphPermutationEntropy_nonneg {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    (m L : ℕ) :
    0 ≤ graphPermutationEntropy D x m L := by
  rw [graphPermutationEntropy_def]
  exact normalizedPermEntropy_patternFreq_nonneg _ _

/-- For $m \ge 2$ and nonempty active vertex set $V_{m, L}(D)$, graph permutation entropy is at
most $1$. -/
theorem graphPermutationEntropy_le_one {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℝ)
    {m L : ℕ} (hm : 2 ≤ m) (hact : (graphActiveVertices D m L).Nonempty) :
    graphPermutationEntropy D x m L ≤ 1 := by
  rw [graphPermutationEntropy_def]
  exact normalizedPermEntropy_patternFreq_le_one hm hact _

/-- Every constant graph signal $v \mapsto c$ has zero graph permutation entropy. -/
@[simp]
theorem graphPermutationEntropy_const {V : Type*} [Fintype V] (D : Digraph V) (c : ℝ)
    (m L : ℕ) :
    graphPermutationEntropy D (fun _ ↦ c) m L = 0 := by
  rw [graphPermutationEntropy_def]
  refine normalizedPermEntropy_patternFreq_eq_zero_of_const _ _ 1 fun v hv ↦ ?_
  have hvec : graphEmbeddingVec D (fun _ ↦ c) m L v = fun _ ↦ c := by
    funext k
    simp only [graphEmbeddingVec_apply]
    exact graphWalkMean_const ((mem_graphActiveVertices_iff.mp hv) k.val k.isLt)
  rw [hvec, ordinalPattern_const]

end Properties

/-! ### 3. Exact reduction on the directed path -/

section DirectedPath

/-- In the directed path `Digraph.orientedPath n`, when $i + r < n$, the $r$-walk out-neighborhood
of $i$ is the singleton $\{i + r\}$. -/
theorem walkOutFinset_orientedPath_of_lt {n r : ℕ} (i : Fin n) (h : i.val + r < n) :
    (Digraph.orientedPath n).walkOutFinset r i = {⟨i.val + r, h⟩} := by
  ext j
  rw [Digraph.mem_walkOutFinset_iff, Digraph.mem_walkOutSet_orientedPath_iff,
    Finset.mem_singleton, Fin.ext_iff]
  exact eq_comm

/-- In the directed path `Digraph.orientedPath n`, when $i + r \ge n$, the $r$-walk out-neighborhood
of $i$ is empty. -/
theorem walkOutFinset_orientedPath_of_le {n r : ℕ} (i : Fin n) (h : n ≤ i.val + r) :
    (Digraph.orientedPath n).walkOutFinset r i = ∅ := by
  ext j
  rw [Digraph.mem_walkOutFinset_iff, Digraph.mem_walkOutSet_orientedPath_iff]
  simp only [Finset.notMem_empty, iff_false]
  have hj : j.val < n := j.isLt
  omega

/-- In `Digraph.orientedPath n`, the $r$-walk out-neighborhood of $i$ is nonempty if and only if
$i + r < n$. -/
theorem nonempty_walkOutFinset_orientedPath_iff {n r : ℕ} (i : Fin n) :
    ((Digraph.orientedPath n).walkOutFinset r i).Nonempty ↔ i.val + r < n := by
  constructor
  · rintro ⟨j, hj⟩
    rw [Digraph.mem_walkOutFinset_iff, Digraph.mem_walkOutSet_orientedPath_iff] at hj
    have hjlt : j.val < n := j.isLt
    omega
  · intro h
    rw [walkOutFinset_orientedPath_of_lt i h]
    exact Finset.singleton_nonempty _

/-- In `Digraph.orientedPath n`, whenever $i + r < n$, the $r$-walk out-neighborhood mean of $x$ at
$i$ equals $x_{i + r}$. -/
theorem graphWalkMean_orientedPath_of_lt {n r : ℕ} (x : Fin n → ℝ) (i : Fin n)
    (h : i.val + r < n) :
    graphWalkMean (Digraph.orientedPath n) x r i = x ⟨i.val + r, h⟩ := by
  rw [graphWalkMean_def, walkOutFinset_orientedPath_of_lt i h]
  simp

/-- For $m \ge 1$, the active vertex set of `Digraph.orientedPath n` coincides with the univariate
delay-embedding window set `PaperLib.InformationTheory.timeEmbeddingWindows n m L`. -/
theorem graphActiveVertices_orientedPath {n m L : ℕ} (hm : 1 ≤ m) :
    graphActiveVertices (Digraph.orientedPath n) m L = timeEmbeddingWindows n m L := by
  ext i
  rw [mem_graphActiveVertices_iff, mem_timeEmbeddingWindows_iff]
  simp_rw [nonempty_walkOutFinset_orientedPath_iff]
  constructor
  · intro hall
    exact hall (m - 1) (by omega)
  · intro hi k hk
    have hkL : k * L ≤ (m - 1) * L := Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt hk)
    omega

/-- At every admissible window index $i \in \mathrm{timeEmbeddingWindows}\,n\,m\,L$, the graph
embedding vector on `Digraph.orientedPath n` coincides with the univariate delay-embedding vector
`PaperLib.InformationTheory.timeEmbeddingVec x m L i`. -/
theorem graphEmbeddingVec_orientedPath_eq_timeEmbeddingVec {n m L : ℕ} (x : Fin n → ℝ)
    {i : Fin n} (hi : i ∈ timeEmbeddingWindows n m L) :
    graphEmbeddingVec (Digraph.orientedPath n) x m L i = timeEmbeddingVec x m L i := by
  funext k
  have hlt : i.val + k.val * L < n := add_mul_lt_of_mem_timeEmbeddingWindows hi k
  rw [graphEmbeddingVec_apply, graphWalkMean_orientedPath_of_lt x i hlt,
    timeEmbeddingVec_of_mem_windows x hi k]

/-- **Exact reduction of graph permutation entropy on the directed path**: for every $m \ge 1$,
$L, n \in \mathbb{N}$, and signal $x : \mathrm{Fin}\,n \to \mathbb{R}$,
$\mathrm{PE}_{\vec{P}_n}(x, m, L) = \mathrm{PE}(x, m, L)$. -/
theorem graphPermutationEntropy_orientedPath_eq_permutationEntropy {n m L : ℕ} (hm : 1 ≤ m)
    (x : Fin n → ℝ) :
    graphPermutationEntropy (Digraph.orientedPath n) x m L = permutationEntropy x m L := by
  rw [graphPermutationEntropy_def, permutationEntropy_def]
  congr 1
  refine patternFreq_congr (graphActiveVertices_orientedPath hm) fun i hi ↦ ?_
  rw [graphActiveVertices_orientedPath hm] at hi
  rw [graphEmbeddingVec_orientedPath_eq_timeEmbeddingVec x hi]

end DirectedPath

/-! ### 4. Adjacency-matrix power formula and Cartesian-product counterexample -/

section AdjMatrixPower

/-- **Adjacency-matrix power representation of walk means under unique walk multiplicity**: if at
most one directed walk of length $r$ connects $v$ to each vertex $w \in V$ (i.e.
$(A_D^r)_{v, w} \le 1$ for all $w$), then $y_v^{(r)} = |N_r^+(v)|^{-1} (A_D^r x)_v$. -/
theorem graphWalkMean_eq_adjMatrix_pow_mulVec_div {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (x : V → ℝ) (r : ℕ) (v : V)
    (huniq : ∀ w, (D.adjMatrix ℕ ^ r) v w ≤ 1) :
    graphWalkMean D x r v = ((D.adjMatrix ℝ ^ r) *ᵥ x) v / (#(D.walkOutFinset r v) : ℝ) := by
  rw [graphWalkMean_def, Digraph.adjMatrix_pow_mulVec_eq_sum_walkOutFinset D x r v huniq]

/-- At walk length $r = 0$, `PaperLib.InformationTheory.graphWalkMean` always agrees with the
normalized zeroth adjacency-matrix power action. -/
theorem graphWalkMean_zero_eq_adjMatrix_pow_div {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (x : V → ℝ) (v : V) :
    graphWalkMean D x 0 v = ((D.adjMatrix ℝ ^ 0) *ᵥ x) v / (#(D.walkOutFinset 0 v) : ℝ) :=
  graphWalkMean_eq_adjMatrix_pow_mulVec_div D x 0 v (D.adjMatrix_pow_zero_le_one v)

/-- At walk length $r = 1$, `PaperLib.InformationTheory.graphWalkMean` always agrees with the
normalized first adjacency-matrix power action. -/
theorem graphWalkMean_one_eq_adjMatrix_pow_div {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (x : V → ℝ) (v : V) :
    graphWalkMean D x 1 v = ((D.adjMatrix ℝ ^ 1) *ᵥ x) v / (#(D.walkOutFinset 1 v) : ℝ) :=
  graphWalkMean_eq_adjMatrix_pow_mulVec_div D x 1 v (D.adjMatrix_pow_one_le_one v)

/-- On any finite out-forest $D$, `PaperLib.InformationTheory.graphWalkMean` equals
$|N_r^+(v)|^{-1} (A_D^r x)_v$ for every walk length $r \in \mathbb{N}$ and vertex $v \in V$. -/
theorem graphWalkMean_eq_adjMatrix_pow_div_of_isOutForest {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hF : D.IsOutForest) (x : V → ℝ) (r : ℕ) (v : V) :
    graphWalkMean D x r v = ((D.adjMatrix ℝ ^ r) *ᵥ x) v / (#(D.walkOutFinset r v) : ℝ) :=
  graphWalkMean_eq_adjMatrix_pow_mulVec_div D x r v (hF.adjMatrix_pow_le_one r v)

/-- On the directed path `Digraph.orientedPath n`, `PaperLib.InformationTheory.graphWalkMean` equals
$|N_r^+(i)|^{-1} (A_{\vec{P}_n}^r x)_i$ for every walk length $r \in \mathbb{N}$ and vertex $i$. -/
theorem graphWalkMean_orientedPath_eq_adjMatrix_pow_div {n : ℕ} (x : Fin n → ℝ) (r : ℕ)
    (i : Fin n) :
    graphWalkMean (Digraph.orientedPath n) x r i =
      (((Digraph.orientedPath n).adjMatrix ℝ ^ r) *ᵥ x) i /
        (#((Digraph.orientedPath n).walkOutFinset r i) : ℝ) :=
  graphWalkMean_eq_adjMatrix_pow_div_of_isOutForest (Digraph.isOutForest_orientedPath n) x r i

private lemma orientedPath_three_boxProd_top_sq_entry_and_finset :
    let D := (Digraph.orientedPath 3).boxProd (⊤ : SimpleGraph (Fin 2)).toDigraph
    (∀ p : Fin 3 × Fin 2,
      (D.adjMatrix ℕ ^ 2) (0, 0) p =
        if p = (0, 0) then 1 else if p = (1, 1) then 2 else if p = (2, 0) then 1 else 0) ∧
      D.walkOutFinset 2 (0, 0) = {(2, 0), (1, 1), (0, 0)} ∧
      #(D.walkOutFinset 2 (0, 0)) = 3 := by
  intro D
  classical
  have hentry : ∀ p : Fin 3 × Fin 2,
      (D.adjMatrix ℕ ^ 2) (0, 0) p =
        if p = (0, 0) then 1 else if p = (1, 1) then 2 else if p = (2, 0) then 1 else 0 := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [D, sq, Matrix.mul_apply, Digraph.adjMatrix_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two]
  have hfinset : D.walkOutFinset 2 (0, 0) = {(2, 0), (1, 1), (0, 0)} := by
    ext ⟨a, b⟩
    rw [Digraph.mem_walkOutFinset_iff_adjMatrix_pow_pos, hentry (a, b)]
    fin_cases a <;> fin_cases b <;> decide
  have hcard : #(D.walkOutFinset 2 (0, 0)) = 3 := by
    rw [hfinset]
    decide
  exact ⟨hentry, hfinset, hcard⟩

/-- **Multiplicity discrepancy on $\vec{P}_3 \square K_2$ at $r = 2$ (indicator signal)**: in
$D = \vec{P}_3 \square K_2$, at $v = (0, 0)$ and $r = 2$, one has
$N_2^+(0, 0) = \{(2, 0), (1, 1), (0, 0)\}$, $|N_2^+(0, 0)| = 3$, and $(A_D^2)_{(0, 0), (1, 1)} = 2$,
so for the indicator signal $x = \mathbf{1}_{\{(1, 1)\}}$ the walk out-neighborhood mean is
$y_{(0, 0)}^{(2)} = 1 / 3$ whereas $|N_2^+(0, 0)|^{-1} (A_D^2 x)_{(0, 0)} = 2 / 3 \neq 1 / 3$. -/
theorem graphWalkMean_orientedPath_three_boxProd_top_indicator :
    let D := (Digraph.orientedPath 3).boxProd (⊤ : SimpleGraph (Fin 2)).toDigraph
    let x : Fin 3 × Fin 2 → ℝ := fun p ↦ if p = (1, 1) then (1 : ℝ) else 0
    D.walkOutFinset 2 (0, 0) = {(2, 0), (1, 1), (0, 0)} ∧
      #(D.walkOutFinset 2 (0, 0)) = 3 ∧
      (D.adjMatrix ℕ ^ 2) (0, 0) (1, 1) = 2 ∧
      graphWalkMean D x 2 (0, 0) = 1 / 3 ∧
      ((D.adjMatrix ℝ ^ 2) *ᵥ x) (0, 0) / (#(D.walkOutFinset 2 (0, 0)) : ℝ) = 2 / 3 ∧
      graphWalkMean D x 2 (0, 0) ≠
        ((D.adjMatrix ℝ ^ 2) *ᵥ x) (0, 0) / (#(D.walkOutFinset 2 (0, 0)) : ℝ) := by
  intro D x
  obtain ⟨hentry, hfinset, hcard⟩ := orientedPath_three_boxProd_top_sq_entry_and_finset
  have h11 : (D.adjMatrix ℕ ^ 2) (0, 0) (1, 1) = 2 := by
    dsimp only [D]
    rw [hentry (1, 1)]
    decide
  have hsum : ∑ w ∈ ({(2, 0), (1, 1), (0, 0)} : Finset (Fin 3 × Fin 2)), x w = 1 := by
    have h20 : ((2, 0) : Fin 3 × Fin 2) ∉ ({(1, 1), (0, 0)} : Finset (Fin 3 × Fin 2)) := by decide
    have h10 : ((1, 1) : Fin 3 × Fin 2) ∉ ({(0, 0)} : Finset (Fin 3 × Fin 2)) := by decide
    rw [Finset.sum_insert h20, Finset.sum_insert h10, Finset.sum_singleton]
    norm_num [x]
  have hmean : graphWalkMean D x 2 (0, 0) = 1 / 3 := by
    dsimp only [D]
    rw [graphWalkMean_def, hfinset, hsum]
    norm_num
  have hmul : ((D.adjMatrix ℝ ^ 2) *ᵥ x) (0, 0) = 2 := by
    dsimp only [D]
    simp only [Matrix.mulVec, dotProduct, ← Digraph.natCast_adjMatrix_pow_apply (R := ℝ), hentry, x,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hmat : ((D.adjMatrix ℝ ^ 2) *ᵥ x) (0, 0) / (#(D.walkOutFinset 2 (0, 0)) : ℝ) = 2 / 3 := by
    rw [hmul]
    dsimp only [D]
    rw [hcard]
    norm_num
  refine ⟨hfinset, hcard, h11, hmean, hmat, ?_⟩
  rw [hmean, hmat]
  norm_num

/-- **Multiplicity discrepancy on $\vec{P}_3 \square K_2$ at $r = 2$ (constant unit signal)**: in
$D = \vec{P}_3 \square K_2$, for the constant unit signal $x \equiv 1$ at $v = (0, 0)$ and $r = 2$,
the walk out-neighborhood mean is $y_{(0, 0)}^{(2)} = 1$ whereas
$|N_2^+(0, 0)|^{-1} (A_D^2 x)_{(0, 0)} = 4 / 3 \neq 1$. -/
theorem graphWalkMean_orientedPath_three_boxProd_top_const_one :
    let D := (Digraph.orientedPath 3).boxProd (⊤ : SimpleGraph (Fin 2)).toDigraph
    let x : Fin 3 × Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
    graphWalkMean D x 2 (0, 0) = 1 ∧
      ((D.adjMatrix ℝ ^ 2) *ᵥ x) (0, 0) / (#(D.walkOutFinset 2 (0, 0)) : ℝ) = 4 / 3 ∧
      graphWalkMean D x 2 (0, 0) ≠
        ((D.adjMatrix ℝ ^ 2) *ᵥ x) (0, 0) / (#(D.walkOutFinset 2 (0, 0)) : ℝ) := by
  intro D x
  obtain ⟨hentry, _, hcard⟩ := orientedPath_three_boxProd_top_sq_entry_and_finset
  have hne : (D.walkOutFinset 2 (0, 0)).Nonempty := by
    dsimp only [D]
    exact Finset.card_pos.mp (by omega)
  have hmean : graphWalkMean D x 2 (0, 0) = 1 :=
    graphWalkMean_const hne
  have hmul : ((D.adjMatrix ℝ ^ 2) *ᵥ x) (0, 0) = 4 := by
    dsimp only [D]
    simp only [Matrix.mulVec, dotProduct, mul_one, ← Digraph.natCast_adjMatrix_pow_apply (R := ℝ),
      hentry, x, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hmat : ((D.adjMatrix ℝ ^ 2) *ᵥ x) (0, 0) / (#(D.walkOutFinset 2 (0, 0)) : ℝ) = 4 / 3 := by
    rw [hmul]
    dsimp only [D]
    rw [hcard]
    norm_num
  refine ⟨hmean, hmat, ?_⟩
  rw [hmean, hmat]
  norm_num

end AdjMatrixPower

end PaperLib.InformationTheory
