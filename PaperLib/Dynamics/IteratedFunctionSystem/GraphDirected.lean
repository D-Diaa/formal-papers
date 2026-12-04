/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Tile

/-!
# Graph-Directed Self-Affine Systems, Graph Open Set Condition, and He–Lau–Rao Deconstructions

This module develops graph-directed self-affine iterated function systems on $\mathbb{R}^n$
(`Fin n → ℝ`), their compact attractor families, the Graph Open Set Condition, right-resolving
subgraph deconstructions, affine edge rescaling, and He–Lau–Rao overlap difference sets:

1. **Graph-directed paths, attractors, Graph Open Set Condition, and overlap difference sets**:
   infinite graph-directed paths `PaperLib.Dynamics.IsGraphDirectedPath` over directed edge digit
   sets $E : V \to V \to \mathcal{P}(\mathbb{R}^n)$, vertex attractors
   `PaperLib.Dynamics.graphDirectedAttractor` ($\Gamma_i(T, E)$), the Graph Open Set Condition
   `PaperLib.Dynamics.SatisfiesGraphOSC`, and He–Lau–Rao overlap difference sets
   `PaperLib.Dynamics.overlapDiffSet` ($\Delta_{T, A, \Gamma, k}(d)$).
2. **Invariance, compactness, nonemptiness, and uniqueness**: graph-directed Hutchinson invariance
   `PaperLib.Dynamics.graphDirectedAttractor_eq_biUnion`, compactness
   `PaperLib.Dynamics.isCompact_graphDirectedAttractor`, boundedness
   `PaperLib.Dynamics.isBounded_graphDirectedAttractor`, nonemptiness
   `PaperLib.Dynamics.graphDirectedAttractor_nonempty`, and uniqueness
   `PaperLib.Dynamics.eq_graphDirectedAttractor_of_isCompact_fixed` of nonempty compact fixed
   families.
3. **Right-resolving Graph OSC, affine edge rescaling, and overlap finiteness**: Graph OSC
   inheritance `PaperLib.Dynamics.satisfiesGraphOSC_of_rightResolving` for right-resolving
   subgraphs of an affine-OSC digit set (with standard $m$-ary cube specialization
   `PaperLib.Dynamics.satisfiesGraphOSC_diagonal_standardCubeDigitSet`), affine edge-rescaling
   identity `PaperLib.Dynamics.graphDirectedAttractor_affineScale` and Hausdorff dimension
   invariance `PaperLib.Dynamics.dimH_biUnion_graphDirectedAttractor_affineScale`, diameter bound
   `PaperLib.Dynamics.norm_le_diam_of_mem_overlapDiffSet`, and finiteness
   `PaperLib.Dynamics.finite_range_overlapDiffSet` of the family of overlap difference sets for
   integral self-affine pairs.

## Main definitions

- `PaperLib.Dynamics.IsGraphDirectedPath`: infinite graph-directed paths over directed edge digit
  sets.
- `PaperLib.Dynamics.graphDirectedAttractor`: vertex attractors $\Gamma_i(T, E)$.
- `PaperLib.Dynamics.SatisfiesGraphOSC`: the Graph Open Set Condition for $(T, E)$.
- `PaperLib.Dynamics.overlapDiffSet`: He–Lau–Rao overlap difference sets
  $\Delta_{T, A, \Gamma, k}(d)$.

## Main results

- `PaperLib.Dynamics.graphDirectedAttractor_const`,
  `PaperLib.Dynamics.graphDirectedAttractor_eq_biUnion`,
  `PaperLib.Dynamics.isCompact_graphDirectedAttractor`,
  `PaperLib.Dynamics.isBounded_graphDirectedAttractor`,
  `PaperLib.Dynamics.graphDirectedAttractor_nonempty`,
  `PaperLib.Dynamics.eq_graphDirectedAttractor_of_isCompact_fixed`: constant-edge reduction,
  graph-directed invariance, compactness, boundedness, nonemptiness, and uniqueness.
- `PaperLib.Dynamics.satisfiesGraphOSC_of_rightResolving`,
  `PaperLib.Dynamics.satisfiesGraphOSC_diagonal_standardCubeDigitSet`,
  `PaperLib.Dynamics.graphDirectedAttractor_affineScale`,
  `PaperLib.Dynamics.dimH_biUnion_graphDirectedAttractor_affineScale`,
  `PaperLib.Dynamics.norm_le_diam_of_mem_overlapDiffSet`,
  `PaperLib.Dynamics.finite_range_overlapDiffSet`: right-resolving Graph OSC inheritance, affine
  rescaling and Hausdorff dimension invariance, and overlap difference norm bound and family
  finiteness.

## References

- R. Daniel Mauldin and S. C. Williams, *Hausdorff Dimension in Graph Directed Constructions*,
  Transactions of the American Mathematical Society (1988),
  doi:10.1090/s0002-9947-1988-0961615-4.
- Michael Fielding Barnsley, John H. Elton, and Douglas P. Hardin, *Recurrent Iterated Function
  Systems*, Constructive Approximation (1989), doi:10.1007/978-1-4899-6886-9_1.
- R. Daniel Mauldin and Mariusz Urbański, *Graph Directed Markov Systems: Geometry and Dynamics of
  Limit Sets*, Cambridge Tracts in Mathematics, Cambridge University Press, 2003,
  doi:10.1017/cbo9780511543050.
- Kenneth J. Falconer, *Techniques in Fractal Geometry*, John Wiley & Sons, 1997,
  ISBN 978-0-471-95724-9.
- Gerald A. Edgar, *Measure, Topology, and Fractal Geometry*, Undergraduate Texts in Mathematics,
  Springer, 1990, doi:10.1007/978-1-4757-4134-6.

## Tags

iterated function system, graph-directed attractor, self-affine, open set condition
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section GraphDirectedSystem

open Set Matrix
variable {n : ℕ}

/-- A pair of sequences $(v, d)$ with $v : \mathbb{N} \to V$ and $d : \mathbb{N} \to \mathbb{R}^n$
forms an infinite graph-directed path starting at $i_0 \in V$ for directed edge digit sets
$E : V \to V \to \mathcal{P}(\mathbb{R}^n)$ if $v_0 = i_0$ and $d_k \in E(v_k, v_{k + 1})$ for all
$k \in \mathbb{N}$. -/
def IsGraphDirectedPath {V : Type*} (E : V → V → Set (Fin n → ℝ)) (i₀ : V)
    (v : ℕ → V) (d : ℕ → Fin n → ℝ) : Prop :=
  v 0 = i₀ ∧ ∀ k : ℕ, d k ∈ E (v k) (v (k + 1))

lemma isGraphDirectedPath_def {V : Type*} (E : V → V → Set (Fin n → ℝ)) (i₀ : V)
    (v : ℕ → V) (d : ℕ → Fin n → ℝ) :
    IsGraphDirectedPath E i₀ v d = (v 0 = i₀ ∧ ∀ k : ℕ, d k ∈ E (v k) (v (k + 1))) := by rfl

lemma isGraphDirectedPath_iff {V : Type*} {E : V → V → Set (Fin n → ℝ)} {i₀ : V}
    {v : ℕ → V} {d : ℕ → Fin n → ℝ} :
    IsGraphDirectedPath E i₀ v d ↔ v 0 = i₀ ∧ ∀ k : ℕ, d k ∈ E (v k) (v (k + 1)) := Iff.rfl

/-- An infinite graph-directed path starting at $i_0$ satisfies $v_0 = i_0$. -/
lemma IsGraphDirectedPath.zero_eq {V : Type*} {E : V → V → Set (Fin n → ℝ)} {i₀ : V}
    {v : ℕ → V} {d : ℕ → Fin n → ℝ} (h : IsGraphDirectedPath E i₀ v d) : v 0 = i₀ := h.1

/-- Along an infinite graph-directed path, every digit $d_k$ belongs to $E(v_k, v_{k + 1})$. -/
lemma IsGraphDirectedPath.mem_edge {V : Type*} {E : V → V → Set (Fin n → ℝ)} {i₀ : V}
    {v : ℕ → V} {d : ℕ → Fin n → ℝ} (h : IsGraphDirectedPath E i₀ v d) (k : ℕ) :
    d k ∈ E (v k) (v (k + 1)) := h.2 k

/-- Shifting an infinite graph-directed path by one step yields a path starting at $v_1$. -/
lemma IsGraphDirectedPath.shift {V : Type*} {E : V → V → Set (Fin n → ℝ)} {i₀ : V}
    {v : ℕ → V} {d : ℕ → Fin n → ℝ} (h : IsGraphDirectedPath E i₀ v d) :
    IsGraphDirectedPath E (v 1) (fun k ↦ v (k + 1)) (fun k ↦ d (k + 1)) :=
  ⟨rfl, fun k ↦ h.2 (k + 1)⟩

/-- Prepending an initial edge $e \in E(i_0, j)$ to a path starting at $j$ produces a path starting
at $i_0$. -/
lemma IsGraphDirectedPath.cons {V : Type*} {E : V → V → Set (Fin n → ℝ)} {i₀ j : V}
    {e : Fin n → ℝ} (he : e ∈ E i₀ j) {v : ℕ → V} {d : ℕ → Fin n → ℝ}
    (h : IsGraphDirectedPath E j v d) :
    IsGraphDirectedPath E i₀ (fun k ↦ Nat.casesOn k i₀ v) (fun k ↦ Nat.casesOn k e d) := by
  refine ⟨rfl, fun k ↦ ?_⟩
  cases k with
  | zero => simpa [h.1] using he
  | succ k => exact h.2 k

/-- The empty directed edge system admits no infinite graph-directed path. -/
theorem not_isGraphDirectedPath_empty {V : Type*} (i₀ : V) (v : ℕ → V) (d : ℕ → Fin n → ℝ) :
    ¬ IsGraphDirectedPath (fun _ _ : V ↦ (∅ : Set (Fin n → ℝ))) i₀ v d :=
  fun h ↦ h.2 0

/-- The graph-directed attractor $\Gamma_i(T, E) \subseteq \mathbb{R}^n$ at vertex $i \in V$,
consisting of all radix expansions $\pi_T(d)$ along infinite graph-directed paths $(v, d)$ starting
at $i$. -/
noncomputable def graphDirectedAttractor {V : Type*} (T : Matrix (Fin n) (Fin n) ℝ)
    (E : V → V → Set (Fin n → ℝ)) (i : V) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ (v : ℕ → V) (d : ℕ → Fin n → ℝ),
    IsGraphDirectedPath E i v d ∧ radixCodingMap T d = x}

lemma graphDirectedAttractor_def {V : Type*} (T : Matrix (Fin n) (Fin n) ℝ)
    (E : V → V → Set (Fin n → ℝ)) (i : V) :
    graphDirectedAttractor T E i =
      {x : Fin n → ℝ | ∃ (v : ℕ → V) (d : ℕ → Fin n → ℝ),
        IsGraphDirectedPath E i v d ∧ radixCodingMap T d = x} := by rfl

lemma mem_graphDirectedAttractor_iff {V : Type*} {T : Matrix (Fin n) (Fin n) ℝ}
    {E : V → V → Set (Fin n → ℝ)} {i : V} {x : Fin n → ℝ} :
    x ∈ graphDirectedAttractor T E i ↔
      ∃ (v : ℕ → V) (d : ℕ → Fin n → ℝ),
        IsGraphDirectedPath E i v d ∧ radixCodingMap T d = x := Iff.rfl

/-- When every directed edge carries the same digit set $A$,
`PaperLib.Dynamics.graphDirectedAttractor` at any vertex $i \in V$ coincides with
`Dynamics.selfAffineAttractor T A`. -/
@[simp] lemma graphDirectedAttractor_const {V : Type*} (T : Matrix (Fin n) (Fin n) ℝ)
    (A : Set (Fin n → ℝ)) (i : V) :
    graphDirectedAttractor T (fun _ _ : V ↦ A) i = selfAffineAttractor T A := by
  ext x; simp only [mem_graphDirectedAttractor_iff, isGraphDirectedPath_iff,
    mem_selfAffineAttractor_iff]
  exact ⟨fun ⟨_, d, ⟨_, hd⟩, hx⟩ ↦ ⟨d, hd, hx⟩, fun ⟨d, hd, hx⟩ ↦ ⟨fun _ ↦ i, d, ⟨rfl, hd⟩, hx⟩⟩

/-- A graph-directed system $(T, E)$ satisfies the Graph Open Set Condition if there exist bounded
nonempty open sets $(O_i)_{i \in V}$ in $\mathbb{R}^n$ such that $f_{T, e}(O_j) \subseteq O_i$ for
all $i, j \in V$ and $e \in E(i, j)$, and for each $i \in V$ the images
$\{f_{T, e}(O_j)\}_{(j, e) \in \bigsqcup_{j \in V} E(i, j)}$ are pairwise disjoint. -/
def SatisfiesGraphOSC {V : Type*} (T : Matrix (Fin n) (Fin n) ℝ)
    (E : V → V → Set (Fin n → ℝ)) : Prop :=
  ∃ O : V → Set (Fin n → ℝ),
    (∀ i, IsOpen (O i)) ∧ (∀ i, Bornology.IsBounded (O i)) ∧ (∀ i, (O i).Nonempty) ∧
    (∀ i j, ∀ e ∈ E i j, affineIFSMap T e '' O j ⊆ O i) ∧
    (∀ i, Pairwise (fun (p q : Σ j : V, E i j) ↦
      Disjoint (affineIFSMap T p.2.1 '' O p.1) (affineIFSMap T q.2.1 '' O q.1)))

lemma satisfiesGraphOSC_def {V : Type*} (T : Matrix (Fin n) (Fin n) ℝ)
    (E : V → V → Set (Fin n → ℝ)) :
    SatisfiesGraphOSC T E =
      (∃ O : V → Set (Fin n → ℝ),
        (∀ i, IsOpen (O i)) ∧ (∀ i, Bornology.IsBounded (O i)) ∧ (∀ i, (O i).Nonempty) ∧
        (∀ i j, ∀ e ∈ E i j, affineIFSMap T e '' O j ⊆ O i) ∧
        (∀ i, Pairwise (fun (p q : Σ j : V, E i j) ↦
          Disjoint (affineIFSMap T p.2.1 '' O p.1) (affineIFSMap T q.2.1 '' O q.1)))) := by rfl

lemma satisfiesGraphOSC_iff {V : Type*} {T : Matrix (Fin n) (Fin n) ℝ}
    {E : V → V → Set (Fin n → ℝ)} :
    SatisfiesGraphOSC T E ↔
      ∃ O : V → Set (Fin n → ℝ),
        (∀ i, IsOpen (O i)) ∧ (∀ i, Bornology.IsBounded (O i)) ∧ (∀ i, (O i).Nonempty) ∧
        (∀ i j, ∀ e ∈ E i j, affineIFSMap T e '' O j ⊆ O i) ∧
        (∀ i, Pairwise (fun (p q : Σ j : V, E i j) ↦
          Disjoint (affineIFSMap T p.2.1 '' O p.1) (affineIFSMap T q.2.1 '' O q.1))) := Iff.rfl

/-- For $T = 0$ and constant edge digit set $\{0, 1\}$, `PaperLib.Dynamics.SatisfiesGraphOSC`
fails on any nonempty vertex type in dimension $n \ge 1$. -/
theorem not_satisfiesGraphOSC_zero_pair [NeZero n] {V : Type*} [Nonempty V] :
    ¬ SatisfiesGraphOSC (0 : Matrix (Fin n) (Fin n) ℝ)
      (fun _ _ : V ↦ ({0, 1} : Set (Fin n → ℝ))) := by
  rintro ⟨O, _, _, hne, _, hdisj⟩
  let i₀ : V := Classical.arbitrary V
  rcases hne i₀ with ⟨u, hu⟩
  have h01 : (0 : Fin n → ℝ) ≠ 1 := fun h ↦ by
    have h0 := congr_fun h ⟨0, NeZero.pos n⟩; simp at h0
  let p : Σ _ : V, ({0, 1} : Set (Fin n → ℝ)) := ⟨i₀, ⟨0, by simp⟩⟩
  let q : Σ _ : V, ({0, 1} : Set (Fin n → ℝ)) := ⟨i₀, ⟨1, by simp⟩⟩
  have hpq : p ≠ q := fun h ↦ h01 (congr_arg Subtype.val (eq_of_heq (Sigma.ext_iff.mp h).2))
  have hmem0 : (0 : Fin n → ℝ) ∈ affineIFSMap 0 p.2.1 '' O p.1 := ⟨u, hu, by simp⟩
  have hmem1 : (0 : Fin n → ℝ) ∈ affineIFSMap 0 q.2.1 '' O q.1 := ⟨u, hu, by simp⟩
  exact disjoint_left.mp (hdisj i₀ hpq) hmem0 hmem1

/-- The He–Lau–Rao overlap difference set
$\Delta_{T, A, \Gamma, k}(d) := \{a - d \mid a \in A_k,\;
f_{T^k, a}(\Gamma) \cap f_{T^k, d}(\Gamma) \ne \emptyset\}$. -/
def overlapDiffSet (T : Matrix (Fin n) (Fin n) ℝ) (A Γ : Set (Fin n → ℝ)) (k : ℕ)
    (d : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {h : Fin n → ℝ | ∃ a ∈ levelDigitSet T A k,
    a - d = h ∧ (affineIFSMap (T ^ k) a '' Γ ∩ affineIFSMap (T ^ k) d '' Γ).Nonempty}

lemma overlapDiffSet_def (T : Matrix (Fin n) (Fin n) ℝ) (A Γ : Set (Fin n → ℝ)) (k : ℕ)
    (d : Fin n → ℝ) :
    overlapDiffSet T A Γ k d =
      {h : Fin n → ℝ | ∃ a ∈ levelDigitSet T A k,
        a - d = h ∧ (affineIFSMap (T ^ k) a '' Γ ∩ affineIFSMap (T ^ k) d '' Γ).Nonempty} := by rfl

lemma mem_overlapDiffSet_iff {T : Matrix (Fin n) (Fin n) ℝ} {A Γ : Set (Fin n → ℝ)}
    {k : ℕ} {d h : Fin n → ℝ} :
    h ∈ overlapDiffSet T A Γ k d ↔
      ∃ a ∈ levelDigitSet T A k,
        a - d = h ∧ (affineIFSMap (T ^ k) a '' Γ ∩ affineIFSMap (T ^ k) d '' Γ).Nonempty := Iff.rfl

/-- Whenever $d \in A_k$ and $\Gamma$ is nonempty, $0 \in \Delta_{T, A, \Gamma, k}(d)$. -/
lemma zero_mem_overlapDiffSet {T : Matrix (Fin n) (Fin n) ℝ} {A Γ : Set (Fin n → ℝ)} {k : ℕ}
    {d : Fin n → ℝ} (hd : d ∈ levelDigitSet T A k) (hΓ : Γ.Nonempty) :
    0 ∈ overlapDiffSet T A Γ k d :=
  let ⟨x, hx⟩ := hΓ; ⟨d, hd, sub_self d, ⟨affineIFSMap (T ^ k) d x, ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩⟩

end GraphDirectedSystem

section AttractorProperties

open Filter Set Matrix
open scoped Topology
variable {n : ℕ}

private lemma isBounded_iUnion_edges {V : Type*} [Finite V] {E : V → V → Set (Fin n → ℝ)}
    (hE : ∀ i j, (E i j).Finite) :
    Bornology.IsBounded (⋃ (i : V) (j : V), E i j) :=
  (finite_iUnion fun i ↦ finite_iUnion fun j ↦ hE i j).isBounded

private lemma exists_edge_norm_le {V : Type*} [Finite V] {E : V → V → Set (Fin n → ℝ)}
    (hE : ∀ i j, (E i j).Finite) :
    ∃ M : ℝ, ∀ u w : V, ∀ e ∈ E u w, ‖e‖ ≤ M := by
  rcases (isBounded_iUnion_edges hE).exists_norm_le with ⟨M, hM⟩
  exact ⟨M, fun u w e he ↦ hM e (mem_iUnion₂.mpr ⟨u, w, he⟩)⟩

/-- Graph-directed Hutchinson invariance: for expanding $T$ and finite edge digit sets $E(i, j)$ on
a finite vertex type $V$, $\Gamma_i(T, E) = \bigcup_{j \in V} \bigcup_{e \in E(i, j)}
f_{T, e}(\Gamma_j(T, E))$. -/
theorem graphDirectedAttractor_eq_biUnion {V : Type*} [Finite V]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {E : V → V → Set (Fin n → ℝ)} (hE : ∀ i j, (E i j).Finite) (i : V) :
    graphDirectedAttractor T E i =
      ⋃ (j : V) (e ∈ E i j), affineIFSMap T e '' graphDirectedAttractor T E j := by
  rcases exists_edge_norm_le hE with ⟨M, hM_edge⟩
  ext x; simp only [mem_graphDirectedAttractor_iff, mem_iUnion, mem_image, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, d, hpath, rfl⟩
    refine ⟨v 1, d 0, hpath.zero_eq ▸ hpath.mem_edge 0,
      radixCodingMap T (fun k ↦ d (k + 1)), ⟨_, _, hpath.shift, rfl⟩, ?_⟩
    have hcons := radixCodingMap_cons hT (d 0) (ω := fun k ↦ d (k + 1))
      (fun k ↦ hM_edge (v (k + 1)) (v (k + 2)) (d (k + 1)) (hpath.mem_edge (k + 1)))
    rw [show (fun k : ℕ ↦ Nat.casesOn k (d 0) (fun k ↦ d (k + 1))) = d by
      ext k j; cases k <;> rfl] at hcons
    exact hcons.symm
  · rintro ⟨j, e, he, _, ⟨v', d', hpath', rfl⟩, rfl⟩
    exact ⟨_, _, hpath'.cons he,
      radixCodingMap_cons hT e (fun k ↦ hM_edge (v' k) (v' (k + 1)) (d' k) (hpath'.mem_edge k))⟩

/-- Compactness of graph-directed attractors: if $T$ is expanding, $V$ is finite, and every edge
digit set $E(i, j)$ is finite, then $\Gamma_{i_0}(T, E)$ is compact. -/
theorem isCompact_graphDirectedAttractor {V : Type*} [Finite V]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {E : V → V → Set (Fin n → ℝ)} (hE : ∀ i j, (E i j).Finite) (i₀ : V) :
    IsCompact (graphDirectedAttractor T E i₀) := by
  -- Step 1: encode valid graph-directed paths into a closed subset of compact product space.
  let A_all : Set (Fin n → ℝ) := ⋃ (i : V) (j : V), E i j
  have hA_fin : A_all.Finite := finite_iUnion fun i ↦ finite_iUnion fun j ↦ hE i j
  have : Finite A_all := hA_fin
  rcases Finite.exists_equiv_fin V with ⟨m, ⟨eV⟩⟩
  rcases Finite.exists_equiv_fin A_all with ⟨r, ⟨eA⟩⟩
  let validPaths : Set ((ℕ → Fin m) × (ℕ → Fin r)) :=
    {p | p.1 0 = eV i₀ ∧ ∀ k : ℕ,
      (eA.symm (p.2 k) : Fin n → ℝ) ∈ E (eV.symm (p.1 k)) (eV.symm (p.1 (k + 1)))}
  have hclosed : IsClosed validPaths := by
    have h1 : IsClosed {p : (ℕ → Fin m) × (ℕ → Fin r) | p.1 0 = eV i₀} :=
      isClosed_eq ((continuous_apply 0).comp continuous_fst) continuous_const
    have h2 : IsClosed {p : (ℕ → Fin m) × (ℕ → Fin r) | ∀ k : ℕ,
        (eA.symm (p.2 k) : Fin n → ℝ) ∈ E (eV.symm (p.1 k)) (eV.symm (p.1 (k + 1)))} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ ?_
      have hcont_step : Continuous (fun p : (ℕ → Fin m) × (ℕ → Fin r) ↦
          (p.1 k, p.1 (k + 1), p.2 k)) :=
        ((continuous_apply k).comp continuous_fst).prodMk
          (((continuous_apply (k + 1)).comp continuous_fst).prodMk
            ((continuous_apply k).comp continuous_snd))
      exact (isClosed_discrete {q : Fin m × Fin m × Fin r |
        (eA.symm q.2.2 : Fin n → ℝ) ∈ E (eV.symm q.1) (eV.symm q.2.1)}).preimage hcont_step
    exact h1.inter h2
  -- Step 2: identify the attractor as the continuous coding image of `validPaths`.
  have hcont_map : Continuous (fun p : (ℕ → Fin m) × (ℕ → Fin r) ↦
      selfAffineCodingMap T A_all (fun k ↦ eA.symm (p.2 k))) :=
    (continuous_selfAffineCodingMap hT hA_fin.isBounded).comp
      (continuous_pi fun k ↦ continuous_of_discreteTopology.comp
        ((continuous_apply k).comp continuous_snd))
  have himg : (fun p : (ℕ → Fin m) × (ℕ → Fin r) ↦
      selfAffineCodingMap T A_all (fun k ↦ eA.symm (p.2 k))) '' validPaths =
      graphDirectedAttractor T E i₀ := by
    ext x; simp only [mem_image, mem_graphDirectedAttractor_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨v, d⟩, ⟨hv0, hd⟩, rfl⟩
      dsimp only at hv0 hd
      refine ⟨fun k ↦ eV.symm (v k), fun k ↦ (eA.symm (d k) : Fin n → ℝ),
        ⟨by simp only [hv0, Equiv.symm_apply_apply], hd⟩, ?_⟩
      rw [selfAffineCodingMap_def]
    · rintro ⟨v, d, ⟨hv0, hd⟩, rfl⟩
      have hd_mem : ∀ k, d k ∈ A_all := fun k ↦ mem_iUnion₂.mpr ⟨v k, v (k + 1), hd k⟩
      refine ⟨(fun k ↦ eV (v k), fun k ↦ eA ⟨d k, hd_mem k⟩), ⟨congr_arg eV hv0, fun k ↦ ?_⟩, ?_⟩
      · simpa only [Equiv.symm_apply_apply] using hd k
      · rw [selfAffineCodingMap_def]; simp only [Equiv.symm_apply_apply]
  rw [← himg]
  exact (isCompact_univ.of_isClosed_subset hclosed (subset_univ _)).image hcont_map

/-- Boundedness of graph-directed attractors for expanding $T$ and finite edge digit sets on a
finite vertex type. -/
theorem isBounded_graphDirectedAttractor {V : Type*} [Finite V]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {E : V → V → Set (Fin n → ℝ)} (hE : ∀ i j, (E i j).Finite) (i₀ : V) :
    Bornology.IsBounded (graphDirectedAttractor T E i₀) :=
  (isCompact_graphDirectedAttractor hT hE i₀).isBounded

/-- If every vertex $i \in V$ has at least one outgoing edge ($\exists j \in V,\; E(i, j) \ne
\emptyset$), then every attractor $\Gamma_{i_0}(T, E)$ is nonempty. -/
theorem graphDirectedAttractor_nonempty {V : Type*} (T : Matrix (Fin n) (Fin n) ℝ)
    {E : V → V → Set (Fin n → ℝ)} (h_out : ∀ i : V, ∃ j : V, (E i j).Nonempty) (i₀ : V) :
    (graphDirectedAttractor T E i₀).Nonempty := by
  choose nextV hnext using h_out
  choose nextE hnextE using hnext
  let v : ℕ → V := fun k ↦ nextV^[k] i₀
  let d : ℕ → Fin n → ℝ := fun k ↦ nextE (v k)
  refine ⟨radixCodingMap T d, v, d, ⟨rfl, fun k ↦ ?_⟩, rfl⟩
  rw [show v (k + 1) = nextV (v k) from Function.iterate_succ_apply' nextV k i₀]
  exact hnextE (v k)

/-- Uniqueness of the compact graph-directed attractor family: if $T$ is expanding, $V$ is finite,
each $E(i, j)$ is finite, and $(K_i)_{i \in V}$ is a family of nonempty compact sets satisfying
$K_i = \bigcup_{j \in V} \bigcup_{e \in E(i, j)} f_{T, e}(K_j)$ for all $i \in V$, then
$K_{i_0} = \Gamma_{i_0}(T, E)$ for every $i_0 \in V$. -/
theorem eq_graphDirectedAttractor_of_isCompact_fixed {V : Type*} [Finite V]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T)
    {E : V → V → Set (Fin n → ℝ)} (hE : ∀ i j, (E i j).Finite)
    {K : V → Set (Fin n → ℝ)} (hK_compact : ∀ i, IsCompact (K i))
    (hK_ne : ∀ i, (K i).Nonempty)
    (hK_fixed : ∀ i, K i = ⋃ (j : V) (e ∈ E i j), affineIFSMap T e '' K j) (i₀ : V) :
    K i₀ = graphDirectedAttractor T E i₀ := by
  rcases exists_edge_norm_le hE with ⟨M, hM_edge⟩
  rcases (isCompact_iUnion fun i ↦ hK_compact i).isBounded.exists_norm_le with ⟨B, hB⟩
  have hB_mem : ∀ i : V, ∀ y ∈ K i, ‖y‖ ≤ B := fun i y hy ↦ hB y (mem_iUnion.mpr ⟨i, hy⟩)
  choose x₀ hx₀ using hK_ne
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · -- Step 1: iterate backward branches in `K` to code `x ∈ K i₀` as a path limit.
    have hex : ∀ p : Σ i : V, K i, ∃ q : (Σ j : V, E p.1 j) × (Σ j : V, K j),
        q.1.1 = q.2.1 ∧ (p.2 : Fin n → ℝ) = affineIFSMap T q.1.2.1 q.2.2.1 := by
      rintro ⟨i, y, hy⟩
      have hy' : y ∈ ⋃ (j : V) (e ∈ E i j), affineIFSMap T e '' K j := hK_fixed i ▸ hy
      simp only [mem_iUnion, mem_image, exists_prop] at hy'
      rcases hy' with ⟨j, e, he, z, hz, hy_eq⟩
      exact ⟨(⟨j, e, he⟩, ⟨j, z, hz⟩), rfl, hy_eq.symm⟩
    choose stepFn hstep_v hstep_eq using hex
    let stateSeq : ℕ → Σ i : V, K i := fun m ↦ (fun p ↦ (stepFn p).2)^[m] ⟨i₀, x, hx⟩
    let vSeq : ℕ → V := fun m ↦ (stateSeq m).1
    let dSeq : ℕ → Fin n → ℝ := fun m ↦ ((stepFn (stateSeq m)).1.2 : Fin n → ℝ)
    have hpath : IsGraphDirectedPath E i₀ vSeq dSeq := by
      refine ⟨rfl, fun m ↦ ?_⟩
      have hvm : vSeq (m + 1) = (stepFn (stateSeq m)).1.1 := by
        have h1 : stateSeq (m + 1) = (stepFn (stateSeq m)).2 :=
          Function.iterate_succ_apply' (fun p ↦ (stepFn p).2) m ⟨i₀, x, hx⟩
        dsimp only [vSeq]; rw [h1, ← hstep_v (stateSeq m)]
      rw [hvm]; exact (stepFn (stateSeq m)).1.2.2
    have h_iter : ∀ m : ℕ,
        x = radixPartialSum T m dSeq + (T⁻¹ ^ m) *ᵥ ((stateSeq m).2 : Fin n → ℝ) := fun m ↦ by
      induction m with
      | zero => simp [stateSeq]
      | succ m ih =>
        have hzm : ((stateSeq m).2 : Fin n → ℝ) =
            affineIFSMap T (dSeq m) ((stateSeq (m + 1)).2 : Fin n → ℝ) := by
          rw [show stateSeq (m + 1) = (stepFn (stateSeq m)).2 from
            Function.iterate_succ_apply' (fun p ↦ (stepFn p).2) m ⟨i₀, x, hx⟩]
          exact hstep_eq (stateSeq m)
        rw [ih, radixPartialSum_succ, hzm, affineIFSMap_eq_add, mulVec_add, mulVec_mulVec,
          ← _root_.pow_succ, mulVec_mulVec, ← _root_.pow_succ, add_assoc,
          add_comm ((T⁻¹ ^ (m + 1)) *ᵥ (dSeq m))]
    have hconv := tendsto_radixPartialSum_add hT
      (fun m ↦ hM_edge (vSeq m) (vSeq (m + 1)) (dSeq m) (hpath.mem_edge m))
      (fun m ↦ hB_mem (vSeq m) (stateSeq m).2 (stateSeq m).2.2)
    exact mem_graphDirectedAttractor_iff.mpr ⟨vSeq, dSeq, hpath,
      tendsto_nhds_unique hconv (by simp only [← h_iter, tendsto_const_nhds])⟩
  · -- Step 2: approximate any attractor point from `K` using closedness of `K i₀`.
    rcases mem_graphDirectedAttractor_iff.mp hx with ⟨v, d, hpath, rfl⟩
    have hmem : ∀ (m : ℕ) (i : V) (v' : ℕ → V) (d' : ℕ → Fin n → ℝ),
        IsGraphDirectedPath E i v' d' →
          radixPartialSum T m d' + (T⁻¹ ^ m) *ᵥ (x₀ (v' m)) ∈ K i := fun m ↦ by
      induction m with
      | zero => intro i v' _ hv'; simpa [hv'.zero_eq] using hx₀ i
      | succ m ih =>
        intro i v' d' hv'
        rw [radixPartialSum_succ_shift, hK_fixed i]
        refine mem_iUnion.mpr ⟨v' 1, mem_biUnion (hv'.zero_eq ▸ hv'.mem_edge 0) ⟨_, ?_, rfl⟩⟩
        simpa [Nat.add_comm] using ih (v' 1) (fun k ↦ v' (k + 1)) (fun k ↦ d' (k + 1)) hv'.shift
    exact (hK_compact i₀).isClosed.mem_of_tendsto
      (tendsto_radixPartialSum_add hT
        (fun k ↦ hM_edge (v k) (v (k + 1)) (d k) (hpath.mem_edge k))
        (fun m ↦ hB_mem (v m) (x₀ (v m)) (hx₀ (v m))))
      (Eventually.of_forall fun m ↦ hmem m i₀ v d hpath)

end AttractorProperties

section RightResolvingAndScaling

open Set Matrix
open scoped NNReal
variable {n : ℕ}

/-- He–Lau–Rao right-resolving Graph OSC inheritance: if $(T, D')$ satisfies
`Dynamics.SatisfiesAffineOSC` and $E'(i, j) \subseteq D'$ is right-resolving ($E'(i, j_1) \cap
E'(i, j_2) = \emptyset$ for $j_1 \ne j_2$), then $(T, E')$ satisfies
`PaperLib.Dynamics.SatisfiesGraphOSC`. -/
theorem satisfiesGraphOSC_of_rightResolving {V : Type*} {T : Matrix (Fin n) (Fin n) ℝ}
    {D' : Set (Fin n → ℝ)} (hOSC : SatisfiesAffineOSC T D') {E' : V → V → Set (Fin n → ℝ)}
    (hE'_sub : ∀ i j, E' i j ⊆ D')
    (hE'_res : ∀ i, Pairwise (fun j₁ j₂ ↦ Disjoint (E' i j₁) (E' i j₂))) :
    SatisfiesGraphOSC T E' := by
  rcases satisfiesAffineOSC_iff.mp hOSC with ⟨U, hU_open, hU_bdd, hU_ne, hU_inv, hU_disj⟩
  refine ⟨fun _ ↦ U, fun _ ↦ hU_open, fun _ ↦ hU_bdd, fun _ ↦ hU_ne,
    fun i j e he ↦ hU_inv e (hE'_sub i j he), fun i p q hpq ↦ ?_⟩
  have hne_edge : (p.2 : Fin n → ℝ) ≠ (q.2 : Fin n → ℝ) := fun heq ↦ by
    apply hpq
    have hj : p.1 = q.1 := by
      by_contra hne_j
      exact disjoint_left.mp (hE'_res i hne_j) p.2.2 (heq ▸ q.2.2)
    rcases p with ⟨jp, ep, hep⟩; rcases q with ⟨jq, eq, heq_mem⟩
    subst hj; cases heq; rfl
  exact hU_disj (hE'_sub i p.1 p.2.2) (hE'_sub i q.1 q.2.2) hne_edge

/-- Standard $m$-ary cube specialization: for $m \ge 2$, the diagonal directed edge system carrying
`Dynamics.standardCubeDigitSet n m` on self-loops $i = j$ and $\emptyset$ off the diagonal satisfies
`PaperLib.Dynamics.SatisfiesGraphOSC` under $m I_n$. -/
theorem satisfiesGraphOSC_diagonal_standardCubeDigitSet {V : Type*} {m : ℕ} (hm : 2 ≤ m) :
    SatisfiesGraphOSC ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun i j : V ↦ {e | i = j ∧ e ∈ standardCubeDigitSet n m}) :=
  satisfiesGraphOSC_of_rightResolving (satisfiesAffineOSC_standardCubeDigitSet hm)
    (fun _ _ _ h ↦ h.2)
    (fun _ _ _ hj ↦ disjoint_left.mpr fun _ h1 h2 ↦ hj (h1.1.symm.trans h2.1))

/-- Affine edge rescaling of graph-directed attractors: for expanding $T$ with $\det(T - I_n)$
invertible, finite edge digit sets $E'(i, j)$ on finite $V$, $a \in \mathbb{R}^n$, $c_0 \in
\mathbb{R}$, and $E(i, j) = \{a + c_0 d' \mid d' \in E'(i, j)\}$,
$\Gamma_{i_0}(T, E) = (T - I_n)^{-1} a + c_0 \Gamma_{i_0}(T, E')$. -/
theorem graphDirectedAttractor_affineScale {V : Type*} [Finite V]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T) (hT1 : IsUnit (T - 1).det)
    (a : Fin n → ℝ) (c₀ : ℝ) {E' E : V → V → Set (Fin n → ℝ)}
    (hE' : ∀ i j, (E' i j).Finite)
    (hE_scale : ∀ i j, E i j = (fun d' ↦ a + c₀ • d') '' E' i j) (i₀ : V) :
    graphDirectedAttractor T E i₀ =
      (fun x ↦ (T - 1)⁻¹ *ᵥ a + c₀ • x) '' graphDirectedAttractor T E' i₀ := by
  rcases exists_edge_norm_le hE' with ⟨M, hM_edge⟩
  have h_radix : ∀ d' : ℕ → Fin n → ℝ, (∀ k, ‖d' k‖ ≤ M) →
      radixCodingMap T (fun k ↦ a + c₀ • d' k) =
        (T - 1)⁻¹ *ᵥ a + c₀ • radixCodingMap T d' := fun d' hd' ↦ by
    have hsum_a := summable_radixCoding_term hT (ω := fun _ ↦ a) (M := ‖a‖) (fun _ ↦ le_rfl)
    have hsum_d' := summable_radixCoding_term hT hd'
    have hterm : (fun k : ℕ ↦ (T⁻¹ ^ (k + 1)) *ᵥ (a + c₀ • d' k)) =
        fun k ↦ (T⁻¹ ^ (k + 1)) *ᵥ a + c₀ • ((T⁻¹ ^ (k + 1)) *ᵥ (d' k)) := by
      ext k j; rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply]
    rw [radixCodingMap_apply, hterm, hsum_a.tsum_add (hsum_d'.const_smul c₀),
      hsum_d'.tsum_const_smul c₀, ← radixCodingMap_apply, ← radixCodingMap_apply,
      radixCodingMap_const hT hT1 a]
  ext y; simp only [mem_image, mem_graphDirectedAttractor_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, d, ⟨hv0, hd⟩, rfl⟩
    have hd_lift : ∀ k, ∃ d' ∈ E' (v k) (v (k + 1)), a + c₀ • d' = d k := fun k ↦ by
      simpa only [hE_scale, mem_image] using hd k
    choose d' hd'_mem hd'_eq using hd_lift
    rw [show d = fun k ↦ a + c₀ • d' k from funext fun k ↦ (hd'_eq k).symm,
      h_radix d' (fun k ↦ hM_edge (v k) (v (k + 1)) (d' k) (hd'_mem k))]
    exact ⟨radixCodingMap T d', ⟨v, d', ⟨hv0, hd'_mem⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, d', ⟨hv0, hd'⟩, rfl⟩, rfl⟩
    refine ⟨v, fun k ↦ a + c₀ • d' k, ⟨hv0, fun k ↦ ?_⟩,
      h_radix d' (fun k ↦ hM_edge (v k) (v (k + 1)) (d' k) (hd' k))⟩
    rw [hE_scale]; exact ⟨d' k, hd' k, rfl⟩

private lemma lipschitzWith_add_smul (b : Fin n → ℝ) (c : ℝ) :
    LipschitzWith ‖c‖₊ (fun x : Fin n → ℝ ↦ b + c • x) := fun x y ↦ by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    show (b + c • x) - (b + c • y) = c • (x - y) by simp [smul_sub],
    norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private lemma dimH_image_add_smul (b : Fin n → ℝ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (X : Set (Fin n → ℝ)) :
    dimH ((fun x : Fin n → ℝ ↦ b + c₀ • x) '' X) = dimH X := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ b + c₀ • x
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ -(c₀⁻¹ • b) + c₀⁻¹ • y
  have hgf : g '' (f '' X) = X := by
    rw [← image_comp, show g ∘ f = id by ext x i; simp [f, g, smul_add, inv_mul_cancel_left₀ hc₀],
      image_id]
  refine le_antisymm ((lipschitzWith_add_smul b c₀).dimH_image_le X) ?_
  calc dimH X = dimH (g '' (f '' X)) := by rw [hgf]
    _ ≤ dimH (f '' X) := (lipschitzWith_add_smul (-(c₀⁻¹ • b)) c₀⁻¹).dimH_image_le (f '' X)

/-- Hausdorff dimension invariance under nonzero affine edge rescaling: when $T$ is expanding with
$\det(T - I_n)$ invertible, $E'(i, j)$ are finite on finite $V$, $c_0 \ne 0$, and $E(i, j) = \{a +
c_0 d' \mid d' \in E'(i, j)\}$, $\dim_{\mathrm{H}}(\bigcup_{i \in S} \Gamma_i(T, E)) =
\dim_{\mathrm{H}}(\bigcup_{i \in S} \Gamma_i(T, E'))$ for every $S \subseteq V$. -/
theorem dimH_biUnion_graphDirectedAttractor_affineScale {V : Type*} [Finite V]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsExpandingMatrix T) (hT1 : IsUnit (T - 1).det)
    (a : Fin n → ℝ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {E' E : V → V → Set (Fin n → ℝ)}
    (hE' : ∀ i j, (E' i j).Finite)
    (hE_scale : ∀ i j, E i j = (fun d' ↦ a + c₀ • d') '' E' i j) (S : Set V) :
    dimH (⋃ i ∈ S, graphDirectedAttractor T E i) =
      dimH (⋃ i ∈ S, graphDirectedAttractor T E' i) := by
  have himg : (⋃ i ∈ S, graphDirectedAttractor T E i) =
      (fun x ↦ (T - 1)⁻¹ *ᵥ a + c₀ • x) '' (⋃ i ∈ S, graphDirectedAttractor T E' i) := by
    rw [image_iUnion₂]
    exact iUnion₂_congr fun i _ ↦ graphDirectedAttractor_affineScale hT hT1 a c₀ hE' hE_scale i
  rw [himg, dimH_image_add_smul ((T - 1)⁻¹ *ᵥ a) hc₀]

end RightResolvingAndScaling

section OverlapDifferenceSet

open Set Matrix
variable {n : ℕ}

/-- Diameter bound on He–Lau–Rao overlap differences: if $\det(T)$ is invertible and $\Gamma
\subseteq \mathbb{R}^n$ is bounded, then $\|h\| \le \mathrm{diam}(\Gamma)$ for every
$h \in \Delta_{T, A, \Gamma, k}(d)$. -/
theorem norm_le_diam_of_mem_overlapDiffSet {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {A Γ : Set (Fin n → ℝ)} (hΓ_bdd : Bornology.IsBounded Γ) {k : ℕ} {d h : Fin n → ℝ}
    (hh : h ∈ overlapDiffSet T A Γ k d) :
    ‖h‖ ≤ Metric.diam Γ := by
  rcases mem_overlapDiffSet_iff.mp hh with
    ⟨a, _, rfl, _, ⟨⟨x₁, hx₁, hx₁_eq⟩, ⟨x₂, hx₂, hx₂_eq⟩⟩⟩
  have hmul : (T ^ k) *ᵥ affineIFSMap (T ^ k) a x₁ = (T ^ k) *ᵥ affineIFSMap (T ^ k) d x₂ :=
    congrArg ((T ^ k) *ᵥ ·) (hx₁_eq.trans hx₂_eq.symm)
  have hdet_k : IsUnit (T ^ k).det := det_pow T k ▸ hT.pow k
  rw [affineIFSMap_apply, affineIFSMap_apply, mulVec_mulVec, mulVec_mulVec,
    mul_nonsing_inv (T ^ k) hdet_k, one_mulVec, one_mulVec] at hmul
  have hsub : a - d = x₂ - x₁ := by
    ext i
    have hi := congr_fun hmul i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  rw [hsub, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hΓ_bdd hx₂ hx₁

/-- Finiteness of the He–Lau–Rao overlap difference family: if $(T, A)$ and $(T, D)$ are integral
self-affine pairs and $\Gamma \subseteq \mathbb{R}^n$ is bounded, then the family
$\{\Delta_{T, A, \Gamma, k}(d) \mid k \ge 1,\; d \in D_k\}$ is finite. -/
theorem finite_range_overlapDiffSet {T : Matrix (Fin n) (Fin n) ℝ} {A D Γ : Set (Fin n → ℝ)}
    (hTA : IsIntegralSelfAffinePair T A) (hTD : IsIntegralSelfAffinePair T D)
    (hΓ_bdd : Bornology.IsBounded Γ) :
    {S : Set (Fin n → ℝ) | ∃ k : ℕ, 0 < k ∧ ∃ d ∈ levelDigitSet T D k,
      S = overlapDiffSet T A Γ k d}.Finite := by
  refine (finite_integral_norm_le (n := n) (Metric.diam Γ)).finite_subsets.subset ?_
  rintro S ⟨k, hk, d, hd, rfl⟩ h hh
  refine ⟨?_, norm_le_diam_of_mem_overlapDiffSet hTA.isExpandingMatrix.isUnit_det hΓ_bdd hh⟩
  rcases mem_overlapDiffSet_iff.mp hh with ⟨a, ha, rfl, _⟩
  intro i
  rcases isIntegralVectorSet_iff.mp (hTA.pow_levelDigitSet hk).isIntegralVectorSet a ha i with
    ⟨ma, hma⟩
  rcases isIntegralVectorSet_iff.mp (hTD.pow_levelDigitSet hk).isIntegralVectorSet d hd i with
    ⟨md, hmd⟩
  exact ⟨ma - md, by simp [hma, hmd]⟩

end OverlapDifferenceSet

end PaperLib.Dynamics
