module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Discrete Graph-Poisson Equations and Minimum-Energy Conservative Fluxes

This module develops the discrete potential and variational theory of the graph-Poisson equation
$L Q = A$ and conservative antisymmetric edge fluxes on finite simple graphs, proved under standard
Lean axioms:

1. **Conservative antisymmetric graph fluxes**: `SimpleGraph.IsConservativeFlux` models
   skew-symmetric edge-supported fluxes $F : V \to V \to \mathbb{R}$ satisfying discrete divergence
   balance $\sum_{j \in N_G(i)} F(i, j) = A(i)$ at every vertex, establishing global and
   closed-subset zero-sum conservation laws as well as componentwise zero-sum necessity.
2. **Potential gradient fluxes and the graph Laplacian**: `SimpleGraph.potentialFlux` assigns to a
   scalar vertex potential $Q : V \to \mathbb{R}$ the edge-difference flux $Q(i) - Q(j)$ along
   adjacent pairs, identifying its neighborhood divergence with `(G.lapMatrix ℝ *ᵥ Q) i` and
   characterizing conservative potential fluxes via $L Q = A$.
3. **Solvability and uniqueness of the graph-Poisson equation**: componentwise zero-sum and
   kernel-orthogonality characterizations of `∃ Q, G.lapMatrix ℝ *ᵥ Q = A`, equivalence with the
   existence of conservative fluxes, uniqueness of potential differences on reachable pairs, global
   uniqueness of the induced potential flux, and connected (`SimpleGraph.Preconnected`)
   specializations including unique zero-sum potentials.
4. **Minimum-energy conservative flux reconstruction**: `SimpleGraph.fluxEnergy` defines the
   normalized discrete Dirichlet energy $\frac{1}{4}\sum_{i,j} F(i,j)^2$, linked to the Laplacian
   quadratic form $\frac{1}{2} Q^\top L Q$, together with the discrete Pythagorean orthogonal
   decomposition and unique minimum-energy conservative flux theorem.
5. **Local patch extremum constancy**: walk-monotonicity constancy on symmetric graphs
   (`SimpleGraph.eq_of_reachable_of_forall_neighbor_ge`) and closed-neighborhood (`insert i
   (G.neighborFinset i)`) extremum characterizations of componentwise and global constancy.
6. **Concrete non-vacuity and sharpness witnesses**: explicit minimum-energy conservative flux
   reconstruction on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) for `A = ![1, -1, 0]` and an insolvability
   witness on the disconnected edgeless graph `⊥ : SimpleGraph (Fin 2)` for zero-sum data
   `A = ![1, -1]`.

## Main declarations

- `SimpleGraph.IsConservativeFlux`, `SimpleGraph.isConservativeFlux_def`,
  `SimpleGraph.isConservativeFlux_iff`, `SimpleGraph.IsConservativeFlux.skew`,
  `SimpleGraph.IsConservativeFlux.apply_self`, `SimpleGraph.IsConservativeFlux.eq_zero_of_not_adj`,
  `SimpleGraph.IsConservativeFlux.sum_neighborFinset`, `SimpleGraph.IsConservativeFlux.sum_univ_eq`,
  `SimpleGraph.IsConservativeFlux.sum_closed_eq_zero`, `SimpleGraph.IsConservativeFlux.sum_eq_zero`,
  `SimpleGraph.IsConservativeFlux.sum_connectedComponent_eq_zero`.
- `SimpleGraph.potentialFlux`, `SimpleGraph.potentialFlux_def`, `SimpleGraph.potentialFlux_apply`,
  `SimpleGraph.potentialFlux_skew`, `SimpleGraph.potentialFlux_self`,
  `SimpleGraph.potentialFlux_of_adj`, `SimpleGraph.potentialFlux_of_not_adj`,
  `SimpleGraph.potentialFlux_add_const`, `SimpleGraph.sum_neighborFinset_potentialFlux`,
  `SimpleGraph.isConservativeFlux_potentialFlux_iff`.
- `SimpleGraph.exists_lapMatrix_mulVec_eq_iff_forall_reachable`,
  `SimpleGraph.exists_lapMatrix_mulVec_eq_iff`,
  `SimpleGraph.exists_lapMatrix_mulVec_eq_iff_sum_supp`,
  `SimpleGraph.exists_isConservativeFlux_iff_exists_lapMatrix_mulVec_eq`,
  `SimpleGraph.lapMatrix_mulVec_eq_imp_sub_eq_of_reachable`,
  `SimpleGraph.potentialFlux_eq_of_lapMatrix_mulVec_eq`,
  `SimpleGraph.Preconnected.exists_lapMatrix_mulVec_eq_iff`,
  `SimpleGraph.Preconnected.exists_const_of_lapMatrix_mulVec_eq`,
  `SimpleGraph.Preconnected.existsUnique_zeroSum_lapMatrix_mulVec_eq`.
- `SimpleGraph.fluxEnergy`, `SimpleGraph.fluxEnergy_def`, `SimpleGraph.fluxEnergy_nonneg`,
  `SimpleGraph.fluxEnergy_zero`, `SimpleGraph.fluxEnergy_eq_zero_iff`,
  `SimpleGraph.fluxEnergy_potentialFlux_eq`, `SimpleGraph.fluxEnergy_eq_potentialFlux_add_sub`,
  `SimpleGraph.isConservativeFlux_and_minEnergy_iff_eq_potentialFlux`,
  `SimpleGraph.eq_potentialFlux_of_minEnergy_isConservativeFlux`,
  `SimpleGraph.existsUnique_minEnergy_isConservativeFlux`,
  `SimpleGraph.Preconnected.existsUnique_minEnergy_isConservativeFlux`.
- `SimpleGraph.eq_of_reachable_of_forall_neighbor_ge`,
  `SimpleGraph.eq_of_reachable_of_forall_neighbor_le`,
  `SimpleGraph.forall_inf'_insert_neighborFinset_eq_sup'_iff`,
  `SimpleGraph.Preconnected.forall_inf'_insert_neighborFinset_eq_sup'_iff`.
- `SimpleGraph.lapMatrix_top_finThree_mulVec_witness`,
  `SimpleGraph.minEnergy_isConservativeFlux_top_finThree_witness`,
  `SimpleGraph.not_exists_lapMatrix_bot_finTwo_mulVec_witness`,
  `SimpleGraph.not_exists_isConservativeFlux_bot_finTwo_witness`.
-/

public section

open Finset Matrix

namespace SimpleGraph

/-! ### 1. Conservative Antisymmetric Graph Fluxes -/

section ConservativeFlux

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A real two-point function `F : V → V → ℝ` is a **conservative flux** on `G` with discrete
source `A : V → ℝ` if it is skew-symmetric (`F i j = -F j i`), vanishes off the edges of `G`, and
its outgoing sum over `G.neighborFinset i` equals `A i` at every vertex `i`. -/
def IsConservativeFlux (A : V → ℝ) (F : V → V → ℝ) : Prop :=
  (∀ i j, F i j = -F j i) ∧ (∀ i j, ¬G.Adj i j → F i j = 0) ∧
    (∀ i, ∑ j ∈ G.neighborFinset i, F i j = A i)

/-- Definitional equation for `SimpleGraph.IsConservativeFlux`. -/
theorem isConservativeFlux_def (A : V → ℝ) (F : V → V → ℝ) :
    G.IsConservativeFlux A F =
      ((∀ i j, F i j = -F j i) ∧ (∀ i j, ¬G.Adj i j → F i j = 0) ∧
        (∀ i, ∑ j ∈ G.neighborFinset i, F i j = A i)) := by rfl

/-- Logical characterization of `SimpleGraph.IsConservativeFlux`. -/
@[simp, grind =]
theorem isConservativeFlux_iff {A : V → ℝ} {F : V → V → ℝ} :
    G.IsConservativeFlux A F ↔
      (∀ i j, F i j = -F j i) ∧ (∀ i j, ¬G.Adj i j → F i j = 0) ∧
        (∀ i, ∑ j ∈ G.neighborFinset i, F i j = A i) := by rfl

variable {G}

/-- Skew-symmetry of a conservative graph flux. -/
theorem IsConservativeFlux.skew {A : V → ℝ} {F : V → V → ℝ}
    (hF : G.IsConservativeFlux A F) (i j : V) : F i j = -F j i :=
  hF.1 i j

/-- Diagonal vanishing of a conservative graph flux. -/
theorem IsConservativeFlux.apply_self {A : V → ℝ} {F : V → V → ℝ}
    (hF : G.IsConservativeFlux A F) (i : V) : F i i = 0 :=
  hF.2.1 i i (G.loopless.irrefl i)

/-- Off-edge vanishing of a conservative graph flux. -/
theorem IsConservativeFlux.eq_zero_of_not_adj {A : V → ℝ} {F : V → V → ℝ}
    (hF : G.IsConservativeFlux A F) {i j : V} (h : ¬G.Adj i j) : F i j = 0 :=
  hF.2.1 i j h

/-- Neighborhood divergence balance of a conservative graph flux. -/
theorem IsConservativeFlux.sum_neighborFinset {A : V → ℝ} {F : V → V → ℝ}
    (hF : G.IsConservativeFlux A F) (i : V) : ∑ j ∈ G.neighborFinset i, F i j = A i :=
  hF.2.2 i

/-- Full-vertex-set outgoing sum of a conservative graph flux at `i` equals `A i`. -/
theorem IsConservativeFlux.sum_univ_eq {A : V → ℝ} {F : V → V → ℝ}
    (hF : G.IsConservativeFlux A F) (i : V) : ∑ j : V, F i j = A i := by
  rw [← hF.sum_neighborFinset i]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  exact hF.eq_zero_of_not_adj (mt (G.mem_neighborFinset i j).mpr hj)

/-- On any finite vertex subset `S` closed under adjacency in `G`, the source `A` of a
conservative flux has zero total sum. -/
theorem IsConservativeFlux.sum_closed_eq_zero {A : V → ℝ} {F : V → V → ℝ}
    (hF : G.IsConservativeFlux A F) (S : Finset V)
    (hS : ∀ i ∈ S, ∀ j, G.Adj i j → j ∈ S) : ∑ i ∈ S, A i = 0 := by
  have hrow : ∀ i ∈ S, A i = ∑ j ∈ S, F i j := by
    intro i hi
    rw [← hF.sum_univ_eq i]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    exact hF.eq_zero_of_not_adj fun hadj ↦ hj (hS i hi j hadj)
  have hsum : ∑ i ∈ S, A i = ∑ i ∈ S, ∑ j ∈ S, F i j := Finset.sum_congr rfl hrow
  have hskew : ∑ i ∈ S, ∑ j ∈ S, F i j = -(∑ i ∈ S, ∑ j ∈ S, F i j) := by
    calc
      ∑ i ∈ S, ∑ j ∈ S, F i j = ∑ i ∈ S, ∑ j ∈ S, -F j i :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hF.skew i j
      _ = -(∑ i ∈ S, ∑ j ∈ S, F j i) := by simp [Finset.sum_neg_distrib]
      _ = -(∑ i ∈ S, ∑ j ∈ S, F i j) := by rw [Finset.sum_comm]
  linarith

/-- Global zero-sum conservation law: if `G.IsConservativeFlux A F`, then `∑ i, A i = 0`. -/
theorem IsConservativeFlux.sum_eq_zero {A : V → ℝ} {F : V → V → ℝ}
    (hF : G.IsConservativeFlux A F) : ∑ i : V, A i = 0 :=
  hF.sum_closed_eq_zero Finset.univ fun _ _ _ _ ↦ Finset.mem_univ _

/-- Componentwise zero-sum conservation law: if `G.IsConservativeFlux A F`, then `A` sums to zero
over the support of every connected component of `G`. -/
theorem IsConservativeFlux.sum_connectedComponent_eq_zero [DecidableEq V]
    {A : V → ℝ} {F : V → V → ℝ} (hF : G.IsConservativeFlux A F) (c : G.ConnectedComponent) :
    ∑ i : c.supp, A i.1 = 0 := by
  have hclosed : ∀ i ∈ c.supp.toFinset, ∀ j, G.Adj i j → j ∈ c.supp.toFinset := by
    intro i hi j hadj
    rw [Set.mem_toFinset] at hi ⊢
    exact (c.mem_supp_congr_adj hadj).mp hi
  have heq : (∑ i : c.supp, A i.1) = ∑ i ∈ c.supp.toFinset, A i :=
    (Finset.sum_subtype c.supp.toFinset (fun _ ↦ Set.mem_toFinset) A).symm
  exact heq.trans (hF.sum_closed_eq_zero c.supp.toFinset hclosed)

end ConservativeFlux

/-! ### 2. Potential Gradient Flux and Discrete Divergence -/

section PotentialFlux

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **potential gradient flux** associated to a vertex potential `Q : V → ℝ`: equals
`Q i - Q j` along edges `G.Adj i j` and `0` otherwise. -/
def potentialFlux (Q : V → ℝ) (i j : V) : ℝ :=
  if G.Adj i j then Q i - Q j else 0

/-- Definitional equation for `SimpleGraph.potentialFlux`. -/
theorem potentialFlux_def (Q : V → ℝ) :
    G.potentialFlux Q = fun i j ↦ if G.Adj i j then Q i - Q j else 0 := by rfl

/-- Pointwise evaluation of `SimpleGraph.potentialFlux`. -/
@[simp, grind =]
theorem potentialFlux_apply (Q : V → ℝ) (i j : V) :
    G.potentialFlux Q i j = if G.Adj i j then Q i - Q j else 0 := by rfl

/-- Skew-symmetry of `SimpleGraph.potentialFlux`. -/
theorem potentialFlux_skew (Q : V → ℝ) (i j : V) :
    G.potentialFlux Q i j = -G.potentialFlux Q j i := by
  by_cases hadj : G.Adj i j
  · simp only [potentialFlux_apply, hadj, hadj.symm, ↓reduceIte]
    ring
  · have hji : ¬G.Adj j i := fun h ↦ hadj h.symm
    simp [hadj, hji]

/-- Diagonal vanishing of `SimpleGraph.potentialFlux`. -/
theorem potentialFlux_self (Q : V → ℝ) (i : V) : G.potentialFlux Q i i = 0 := by simp

variable {G} in
/-- Value of `SimpleGraph.potentialFlux` on an adjacent vertex pair. -/
theorem potentialFlux_of_adj (Q : V → ℝ) {i j : V} (h : G.Adj i j) :
    G.potentialFlux Q i j = Q i - Q j := by simp [h]

variable {G} in
/-- Value of `SimpleGraph.potentialFlux` on a non-adjacent vertex pair. -/
theorem potentialFlux_of_not_adj (Q : V → ℝ) {i j : V} (h : ¬G.Adj i j) :
    G.potentialFlux Q i j = 0 := by simp [h]

/-- Adding a global constant to `Q` leaves `G.potentialFlux Q` unchanged. -/
theorem potentialFlux_add_const (Q : V → ℝ) (c : ℝ) :
    G.potentialFlux (fun i ↦ Q i + c) = G.potentialFlux Q := by
  ext i j
  simp [add_sub_add_right_eq_sub]

/-- The outgoing neighborhood sum of `G.potentialFlux Q` at `i` equals `(G.lapMatrix ℝ *ᵥ Q) i`. -/
theorem sum_neighborFinset_potentialFlux [Fintype V] [DecidableEq V] (Q : V → ℝ) (i : V) :
    ∑ j ∈ G.neighborFinset i, G.potentialFlux Q i j = (G.lapMatrix ℝ *ᵥ Q) i := by
  rw [G.lapMatrix_mulVec_apply' i Q]
  exact Finset.sum_congr rfl fun j hj ↦ G.potentialFlux_of_adj Q ((G.mem_neighborFinset i j).mp hj)

/-- `G.potentialFlux Q` is a conservative flux for `A` if and only if `Q` solves the discrete
graph-Poisson equation `G.lapMatrix ℝ *ᵥ Q = A`. -/
theorem isConservativeFlux_potentialFlux_iff [Fintype V] [DecidableEq V] (A Q : V → ℝ) :
    G.IsConservativeFlux A (G.potentialFlux Q) ↔ G.lapMatrix ℝ *ᵥ Q = A := by
  rw [isConservativeFlux_iff, funext_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨G.potentialFlux_skew Q,
    fun i j hij ↦ G.potentialFlux_of_not_adj Q hij, fun i ↦ ?_⟩⟩
  · rw [← G.sum_neighborFinset_potentialFlux Q i, h.2.2 i]
  · rw [G.sum_neighborFinset_potentialFlux Q i, h i]

end PotentialFlux

/-! ### 3. Solvability and Uniqueness of the Discrete Graph-Poisson Equation -/

section GraphPoisson

variable {V : Type*} [Fintype V]

private lemma inner_euclideanSpace_eq_dotProduct (x y : EuclideanSpace ℝ V) :
    inner ℝ x y = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Fredholm solvability of the discrete graph-Poisson equation `G.lapMatrix ℝ *ᵥ Q = A`: a
solution `Q` exists if and only if `A` is orthogonal to every function constant on reachable vertex
pairs. -/
theorem exists_lapMatrix_mulVec_eq_iff_forall_reachable (A : V → ℝ) :
    (∃ Q : V → ℝ, G.lapMatrix ℝ *ᵥ Q = A) ↔
      ∀ x : V → ℝ, (∀ i j, G.Reachable i j → x i = x j) → x ⬝ᵥ A = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ x hx
    have hker : G.lapMatrix ℝ *ᵥ x = 0 :=
      (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mpr hx
    calc
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ Q) = (x ᵥ* G.lapMatrix ℝ) ⬝ᵥ Q :=
        dotProduct_mulVec x (G.lapMatrix ℝ) Q
      _ = ((G.lapMatrix ℝ)ᵀ *ᵥ x) ⬝ᵥ Q := by rw [mulVec_transpose]
      _ = (G.lapMatrix ℝ *ᵥ x) ⬝ᵥ Q := by rw [(G.isSymm_lapMatrix ℝ).eq]
      _ = 0 := by simp [hker]
  · intro hA
    let e := WithLp.linearEquiv 2 ℝ (V → ℝ)
    let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
      e.symm.toLinearMap.comp ((Matrix.toLin' (G.lapMatrix ℝ)).comp e.toLinearMap)
    have hTsymm : ∀ u v : EuclideanSpace ℝ V, inner ℝ (T u) v = inner ℝ u (T v) := by
      intro u v
      rw [inner_euclideanSpace_eq_dotProduct, inner_euclideanSpace_eq_dotProduct]
      change (G.lapMatrix ℝ *ᵥ WithLp.ofLp u) ⬝ᵥ WithLp.ofLp v =
        WithLp.ofLp u ⬝ᵥ (G.lapMatrix ℝ *ᵥ WithLp.ofLp v)
      rw [dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq]
    let K : Submodule ℝ (EuclideanSpace ℝ V) := LinearMap.range T
    have : CompleteSpace K := K.isClosed_of_finiteDimensional.completeSpace_coe
    let b : EuclideanSpace ℝ V := e.symm A
    let p : EuclideanSpace ℝ V := K.starProjection b
    let u : EuclideanSpace ℝ V := b - p
    have hp : p ∈ K := Submodule.starProjection_apply_mem K b
    have hu : u ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal b
    have hTu_sq : inner ℝ (T u) (T u) = 0 := by
      rw [hTsymm u (T u), real_inner_comm]
      exact (Submodule.mem_orthogonal K u).mp hu (T (T u)) (LinearMap.mem_range_self T (T u))
    have hker_u : G.lapMatrix ℝ *ᵥ WithLp.ofLp u = 0 := by
      simpa [T, e] using congrArg WithLp.ofLp (inner_self_eq_zero.mp hTu_sq)
    have hreach_u : ∀ i j : V, G.Reachable i j → WithLp.ofLp u i = WithLp.ofLp u j :=
      (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hker_u
    have hub : inner ℝ u b = 0 := by
      rw [inner_euclideanSpace_eq_dotProduct]
      exact hA (WithLp.ofLp u) hreach_u
    have hup : inner ℝ u p = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal K u).mp hu p hp
    have huu : inner ℝ u u = 0 := by
      change inner ℝ u (b - p) = 0
      rw [inner_sub_right, hub, hup, sub_zero]
    have hbK : b ∈ K := (sub_eq_zero.mp (inner_self_eq_zero.mp huu)) ▸ hp
    rcases hbK with ⟨q, hq⟩
    refine ⟨WithLp.ofLp q, ?_⟩
    simpa [T, e, b] using congrArg WithLp.ofLp hq

/-- Componentwise `toFinset` support-sum solvability characterization of
`G.lapMatrix ℝ *ᵥ Q = A`. -/
theorem exists_lapMatrix_mulVec_eq_iff_sum_supp (A : V → ℝ) :
    (∃ Q : V → ℝ, G.lapMatrix ℝ *ᵥ Q = A) ↔
      ∀ c : G.ConnectedComponent, ∑ i ∈ c.supp.toFinset, A i = 0 := by
  rw [G.exists_lapMatrix_mulVec_eq_iff_forall_reachable]
  constructor
  · intro h c
    let x : V → ℝ := fun i ↦ if i ∈ c.supp then 1 else 0
    have hx : ∀ i j : V, G.Reachable i j → x i = x j := by
      intro i j hij
      have hiff : (i ∈ c.supp) ↔ (j ∈ c.supp) := by
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq.mpr hij]
      simp only [x, hiff]
    have hsum : ∑ i ∈ c.supp.toFinset, A i = x ⬝ᵥ A := by
      have hfin : c.supp.toFinset = Finset.univ.filter (· ∈ c.supp) := by
        ext i
        simp
      rw [hfin, Finset.sum_filter]
      simp [x, dotProduct]
    exact hsum.trans (h x hx)
  · intro hc x hx
    let g : G.ConnectedComponent → ℝ := Quot.lift x hx
    have hxg : ∀ i : V, x i = g (G.connectedComponentMk i) := fun _ ↦ rfl
    have hpart :
        (∑ i : V, x i * A i) =
          ∑ c : G.ConnectedComponent, ∑ i ∈ c.supp.toFinset, x i * A i := by
      classical
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := G.connectedComponentMk) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp
    change ∑ i : V, x i * A i = 0
    rw [hpart]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hconst : ∑ i ∈ c.supp.toFinset, x i * A i = g c * ∑ i ∈ c.supp.toFinset, A i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hic : G.connectedComponentMk i = c := by simpa using hi
      rw [hxg i, hic]
    rw [hconst, hc c, mul_zero]

/-- Componentwise support-subtype solvability characterization of `G.lapMatrix ℝ *ᵥ Q = A`: a
solution exists if and only if `A` sums to zero on every connected component of `G`. -/
theorem exists_lapMatrix_mulVec_eq_iff (A : V → ℝ) :
    (∃ Q : V → ℝ, G.lapMatrix ℝ *ᵥ Q = A) ↔
      ∀ c : G.ConnectedComponent, ∑ i : c.supp, A i.1 = 0 := by
  rw [G.exists_lapMatrix_mulVec_eq_iff_sum_supp]
  refine forall_congr' fun c ↦ ?_
  rw [Finset.sum_subtype c.supp.toFinset (fun _ ↦ Set.mem_toFinset) A]

/-- A conservative antisymmetric flux for `A` exists on `G` if and only if the graph-Poisson
equation `G.lapMatrix ℝ *ᵥ Q = A` is solvable. -/
theorem exists_isConservativeFlux_iff_exists_lapMatrix_mulVec_eq (A : V → ℝ) :
    (∃ F : V → V → ℝ, G.IsConservativeFlux A F) ↔ ∃ Q : V → ℝ, G.lapMatrix ℝ *ᵥ Q = A := by
  refine ⟨fun ⟨F, hF⟩ ↦ (G.exists_lapMatrix_mulVec_eq_iff A).mpr hF.sum_connectedComponent_eq_zero,
    fun ⟨Q, hQ⟩ ↦ ⟨G.potentialFlux Q, (G.isConservativeFlux_potentialFlux_iff A Q).mpr hQ⟩⟩

variable {G}

/-- Any two solutions `Q₁, Q₂` of `G.lapMatrix ℝ *ᵥ Q = A` have constant difference `Q₁ - Q₂` along
every reachable pair of vertices in `G`. -/
theorem lapMatrix_mulVec_eq_imp_sub_eq_of_reachable {Q₁ Q₂ A : V → ℝ}
    (h₁ : G.lapMatrix ℝ *ᵥ Q₁ = A) (h₂ : G.lapMatrix ℝ *ᵥ Q₂ = A)
    {i j : V} (hij : G.Reachable i j) : Q₁ i - Q₂ i = Q₁ j - Q₂ j := by
  have hker : G.lapMatrix ℝ *ᵥ (Q₁ - Q₂) = 0 := by rw [mulVec_sub, h₁, h₂, sub_self]
  exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hker i j hij

/-- Any two solutions `Q₁, Q₂` of `G.lapMatrix ℝ *ᵥ Q = A` induce the exact same potential gradient
flux on `G`, even when `G` is disconnected. -/
theorem potentialFlux_eq_of_lapMatrix_mulVec_eq {Q₁ Q₂ A : V → ℝ}
    (h₁ : G.lapMatrix ℝ *ᵥ Q₁ = A) (h₂ : G.lapMatrix ℝ *ᵥ Q₂ = A) :
    G.potentialFlux Q₁ = G.potentialFlux Q₂ := by
  ext i j
  by_cases hadj : G.Adj i j
  · have hsub := lapMatrix_mulVec_eq_imp_sub_eq_of_reachable h₁ h₂ hadj.reachable
    rw [G.potentialFlux_of_adj Q₁ hadj, G.potentialFlux_of_adj Q₂ hadj]
    linarith
  · rw [G.potentialFlux_of_not_adj Q₁ hadj, G.potentialFlux_of_not_adj Q₂ hadj]

/-- On a preconnected graph `G`, the discrete graph-Poisson equation `G.lapMatrix ℝ *ᵥ Q = A` is
solvable if and only if `∑ i, A i = 0`. -/
theorem Preconnected.exists_lapMatrix_mulVec_eq_iff (hG : G.Preconnected) (A : V → ℝ) :
    (∃ Q : V → ℝ, G.lapMatrix ℝ *ᵥ Q = A) ↔ ∑ i : V, A i = 0 := by
  rw [G.exists_lapMatrix_mulVec_eq_iff_forall_reachable]
  constructor
  · intro h
    simpa [dotProduct] using h 1 (fun _ _ _ ↦ rfl)
  · intro hA x hx
    rcases isEmpty_or_nonempty V with hEmpty | hne
    · simp [dotProduct]
    · obtain ⟨v₀⟩ := hne
      calc
        x ⬝ᵥ A = ∑ i : V, x v₀ * A i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hx i v₀ (hG i v₀)]
        _ = x v₀ * ∑ i : V, A i := by rw [← Finset.mul_sum]
        _ = 0 := by rw [hA, mul_zero]

/-- On a nonempty preconnected graph `G`, any two solutions of `G.lapMatrix ℝ *ᵥ Q = A` differ by a
single global additive constant. -/
theorem Preconnected.exists_const_of_lapMatrix_mulVec_eq [Nonempty V] (hG : G.Preconnected)
    {Q₁ Q₂ A : V → ℝ} (h₁ : G.lapMatrix ℝ *ᵥ Q₁ = A) (h₂ : G.lapMatrix ℝ *ᵥ Q₂ = A) :
    ∃ c : ℝ, ∀ i : V, Q₁ i = Q₂ i + c := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨Q₁ v₀ - Q₂ v₀, fun i ↦ ?_⟩
  linarith [lapMatrix_mulVec_eq_imp_sub_eq_of_reachable h₁ h₂ (hG i v₀)]

/-- On a nonempty preconnected graph `G`, every zero-sum source `A` admits a unique zero-sum
solution `Q` to the discrete graph-Poisson equation `G.lapMatrix ℝ *ᵥ Q = A`. -/
theorem Preconnected.existsUnique_zeroSum_lapMatrix_mulVec_eq [Nonempty V] (hG : G.Preconnected)
    {A : V → ℝ} (hA : ∑ i : V, A i = 0) :
    ∃! Q : V → ℝ, (∑ i : V, Q i = 0) ∧ G.lapMatrix ℝ *ᵥ Q = A := by
  obtain ⟨Q₀, hQ₀⟩ := (hG.exists_lapMatrix_mulVec_eq_iff A).mpr hA
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let m : ℝ := (∑ j : V, Q₀ j) / (Fintype.card V : ℝ)
  let Q : V → ℝ := fun i ↦ Q₀ i - m
  have hsumQ : ∑ i : V, Q i = 0 := by
    simp only [Q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hcard, sub_self]
  have hQ : G.lapMatrix ℝ *ᵥ Q = A := by
    have hQ_eq : Q = Q₀ - m • (1 : V → ℝ) := by ext i; simp [Q]
    rw [hQ_eq, mulVec_sub, mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero, hQ₀]
  refine ⟨Q, ⟨hsumQ, hQ⟩, fun Q' ⟨hQ'sum, hQ'eq⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hG.exists_const_of_lapMatrix_mulVec_eq hQ'eq hQ
  have hcsum : ∑ i : V, Q' i = (∑ i : V, Q i) + (Fintype.card V : ℝ) * c := by
    calc
      ∑ i : V, Q' i = ∑ i : V, (Q i + c) := Finset.sum_congr rfl fun i _ ↦ hc i
      _ = (∑ i : V, Q i) + (Fintype.card V : ℝ) * c := by
        simp [Finset.sum_add_distrib, nsmul_eq_mul]
  rw [hQ'sum, hsumQ, zero_add] at hcsum
  have hc0 : c = 0 := (mul_eq_zero.mp hcsum.symm).resolve_left hcard
  ext i
  rw [hc i, hc0, add_zero]

end GraphPoisson

/-! ### 4. Discrete Minimum-Energy Conservative Flux Reconstruction -/

section MinEnergyFlux

variable {V : Type*} [Fintype V]

/-- Normalized discrete Dirichlet **flux energy** `(1 / 4) * ∑ i, ∑ j, (F i j) ^ 2` of a two-point
flux `F : V → V → ℝ`, giving `(1 / 2) * ∑_{e ∈ E} F(e)^2` for skew-symmetric edge fluxes. -/
noncomputable def fluxEnergy (F : V → V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, (F i j) ^ 2

/-- Definitional equation for `SimpleGraph.fluxEnergy`. -/
theorem fluxEnergy_def (F : V → V → ℝ) :
    fluxEnergy F = (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, (F i j) ^ 2 := by rfl

/-- Nonnegativity of `SimpleGraph.fluxEnergy`. -/
theorem fluxEnergy_nonneg (F : V → V → ℝ) : 0 ≤ fluxEnergy F :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The zero flux has zero `SimpleGraph.fluxEnergy`. -/
@[simp]
theorem fluxEnergy_zero : fluxEnergy (0 : V → V → ℝ) = 0 := by simp [fluxEnergy_def]

/-- `SimpleGraph.fluxEnergy F = 0` if and only if `F` vanishes identically. -/
theorem fluxEnergy_eq_zero_iff {F : V → V → ℝ} :
    fluxEnergy F = 0 ↔ ∀ i j : V, F i j = 0 := by
  rw [fluxEnergy_def, mul_eq_zero]
  have hquarter : (1 / 4 : ℝ) ≠ 0 := by norm_num
  simp only [hquarter, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (F i j))]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [h i j]⟩
  have hi := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (F i k))] at hi
  exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))

section DecidableGraph

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The flux energy of `G.potentialFlux Q` equals half the Laplacian quadratic form
`(1 / 2) * (Q ⬝ᵥ (G.lapMatrix ℝ *ᵥ Q))`. -/
theorem fluxEnergy_potentialFlux_eq (Q : V → ℝ) :
    fluxEnergy (G.potentialFlux Q) = (1 / 2 : ℝ) * (Q ⬝ᵥ (G.lapMatrix ℝ *ᵥ Q)) := by
  have hlap := G.lapMatrix_toLinearMap₂' ℝ Q
  rw [Matrix.toLinearMap₂'_apply'] at hlap
  rw [fluxEnergy_def, hlap]
  have hsq : (∑ i : V, ∑ j : V, (G.potentialFlux Q i j) ^ 2) =
      ∑ i : V, ∑ j : V, if G.Adj i j then (Q i - Q j) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [potentialFlux_apply]
    split_ifs <;> simp
  rw [hsq]
  ring

/-- Discrete Pythagorean identity: for any solution `Q` of `G.lapMatrix ℝ *ᵥ Q = A` and any
conservative flux `F` for `A`, the residual `F - G.potentialFlux Q` is energy-orthogonal to
`G.potentialFlux Q`. -/
theorem fluxEnergy_eq_potentialFlux_add_sub {A Q : V → ℝ} {F : V → V → ℝ}
    (hQ : G.lapMatrix ℝ *ᵥ Q = A) (hF : G.IsConservativeFlux A F) :
    fluxEnergy F =
      fluxEnergy (G.potentialFlux Q) + fluxEnergy (fun i j ↦ F i j - G.potentialFlux Q i j) := by
  let F₀ : V → V → ℝ := G.potentialFlux Q
  let D : V → V → ℝ := fun i j ↦ F i j - F₀ i j
  have hF₀ : G.IsConservativeFlux A F₀ := (G.isConservativeFlux_potentialFlux_iff A Q).mpr hQ
  have hDrow : ∀ i : V, ∑ j : V, D i j = 0 := fun i ↦ by
    simp only [D, Finset.sum_sub_distrib, hF.sum_univ_eq i, hF₀.sum_univ_eq i, sub_self]
  have hDcol : ∀ j : V, ∑ i : V, D i j = 0 := by
    intro j
    have hskew : ∀ i : V, D i j = -D j i := fun i ↦ by
      simp only [D, F₀, hF.skew i j, G.potentialFlux_skew Q i j]; ring
    calc
      ∑ i : V, D i j = ∑ i : V, -D j i := Finset.sum_congr rfl fun i _ ↦ hskew i
      _ = -(∑ i : V, D j i) := Finset.sum_neg_distrib (f := fun i ↦ D j i)
      _ = 0 := by rw [hDrow j, neg_zero]
  have hcross_term : ∀ i j : V, F₀ i j * D i j = (Q i - Q j) * D i j := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · simp [F₀, hadj]
    · simp [D, F₀, hadj, hF.eq_zero_of_not_adj hadj]
  have hcross : ∑ i : V, ∑ j : V, F₀ i j * D i j = 0 := by
    calc
      ∑ i : V, ∑ j : V, F₀ i j * D i j = ∑ i : V, ∑ j : V, (Q i - Q j) * D i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcross_term i j
      _ = (∑ i : V, ∑ j : V, Q i * D i j) - ∑ i : V, ∑ j : V, Q j * D i j := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      _ = (∑ i : V, Q i * ∑ j : V, D i j) - ∑ j : V, Q j * ∑ i : V, D i j := by
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum Finset.univ (D i) (Q i)).symm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦
            (Finset.mul_sum Finset.univ (fun i ↦ D i j) (Q j)).symm
      _ = 0 := by simp [hDrow, hDcol]
  have hexpand :
      (∑ i : V, ∑ j : V, (F i j) ^ 2) =
        (∑ i : V, ∑ j : V, (F₀ i j) ^ 2) + (∑ i : V, ∑ j : V, (D i j) ^ 2) +
          2 * ∑ i : V, ∑ j : V, F₀ i j * D i j := by
    have hpt : ∀ i j : V, (F i j) ^ 2 = (F₀ i j) ^ 2 + (D i j) ^ 2 + 2 * (F₀ i j * D i j) :=
      fun i j ↦ by simp only [D]; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.mul_sum]
  change (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, (F i j) ^ 2 =
    (1 / 4 : ℝ) * (∑ i : V, ∑ j : V, (F₀ i j) ^ 2) +
      (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, (D i j) ^ 2
  rw [hexpand, hcross]
  ring

variable {G}

/-- Given any solution `Q` of `G.lapMatrix ℝ *ᵥ Q = A`, a flux `F_star` is an energy-minimizing
conservative flux for `A` if and only if `F_star = G.potentialFlux Q`. -/
theorem isConservativeFlux_and_minEnergy_iff_eq_potentialFlux {A Q : V → ℝ}
    (hQ : G.lapMatrix ℝ *ᵥ Q = A) (F_star : V → V → ℝ) :
    (G.IsConservativeFlux A F_star ∧
        ∀ F : V → V → ℝ, G.IsConservativeFlux A F → fluxEnergy F_star ≤ fluxEnergy F) ↔
      F_star = G.potentialFlux Q := by
  have hpot : G.IsConservativeFlux A (G.potentialFlux Q) :=
    (G.isConservativeFlux_potentialFlux_iff A Q).mpr hQ
  constructor
  · rintro ⟨hFs, hmin⟩
    have hle := hmin (G.potentialFlux Q) hpot
    have hpyth := G.fluxEnergy_eq_potentialFlux_add_sub hQ hFs
    have hnonneg := fluxEnergy_nonneg (fun i j ↦ F_star i j - G.potentialFlux Q i j)
    have hzero : fluxEnergy (fun i j ↦ F_star i j - G.potentialFlux Q i j) = 0 := by linarith
    ext i j
    exact sub_eq_zero.mp (fluxEnergy_eq_zero_iff.mp hzero i j)
  · rintro rfl
    refine ⟨hpot, fun F hF ↦ ?_⟩
    rw [G.fluxEnergy_eq_potentialFlux_add_sub hQ hF]
    linarith [fluxEnergy_nonneg (fun i j ↦ F i j - G.potentialFlux Q i j)]

/-- Every minimum-energy conservative flux for `A` coincides with `G.potentialFlux Q` for every
solution `Q` of `G.lapMatrix ℝ *ᵥ Q = A`. -/
theorem eq_potentialFlux_of_minEnergy_isConservativeFlux {A Q : V → ℝ} {F_star : V → V → ℝ}
    (hFs : G.IsConservativeFlux A F_star)
    (hmin : ∀ F : V → V → ℝ, G.IsConservativeFlux A F → fluxEnergy F_star ≤ fluxEnergy F)
    (hQ : G.lapMatrix ℝ *ᵥ Q = A) : F_star = G.potentialFlux Q :=
  (isConservativeFlux_and_minEnergy_iff_eq_potentialFlux hQ F_star).mp ⟨hFs, hmin⟩

variable (G) in
/-- Existence and uniqueness of the minimum-energy conservative flux on any finite simple graph `G`
under the componentwise zero-sum compatibility condition. -/
theorem existsUnique_minEnergy_isConservativeFlux
    {A : V → ℝ} (hA : ∀ c : G.ConnectedComponent, ∑ i : c.supp, A i.1 = 0) :
    ∃! F_star : V → V → ℝ,
      G.IsConservativeFlux A F_star ∧
        ∀ F : V → V → ℝ, G.IsConservativeFlux A F → fluxEnergy F_star ≤ fluxEnergy F := by
  obtain ⟨Q, hQ⟩ := (G.exists_lapMatrix_mulVec_eq_iff A).mpr hA
  simp_rw [isConservativeFlux_and_minEnergy_iff_eq_potentialFlux hQ]
  exact existsUnique_eq

end DecidableGraph

/-- Existence and uniqueness of the minimum-energy conservative flux on a preconnected finite
simple graph `G` for any globally zero-sum source `A`. -/
theorem Preconnected.existsUnique_minEnergy_isConservativeFlux {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Preconnected) {A : V → ℝ} (hA : ∑ i : V, A i = 0) :
    ∃! F_star : V → V → ℝ,
      G.IsConservativeFlux A F_star ∧
        ∀ F : V → V → ℝ, G.IsConservativeFlux A F → fluxEnergy F_star ≤ fluxEnergy F := by
  classical
  obtain ⟨Q, hQ⟩ := (hG.exists_lapMatrix_mulVec_eq_iff A).mpr hA
  simp_rw [isConservativeFlux_and_minEnergy_iff_eq_potentialFlux hQ]
  exact existsUnique_eq

end MinEnergyFlux

/-! ### 5. Local Patch Extremum Constancy on `SimpleGraph` -/

section PatchConstancy

variable {V : Type*} (G : SimpleGraph V)

/-- If a vertex function `u` into a partial order satisfies `u i ≤ u j` along every edge of `G`,
symmetry of `G.Adj` forces `u` to be constant on every reachable pair of vertices. -/
theorem eq_of_reachable_of_forall_neighbor_ge {α : Type*} [PartialOrder α] {u : V → α}
    (hu : ∀ i j : V, G.Adj i j → u i ≤ u j) {i j : V} (hij : G.Reachable i j) :
    u i = u j := by
  rcases hij with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (le_antisymm (hu _ _ hadj) (hu _ _ hadj.symm)).trans ih

/-- Dual neighbor-inequality constancy: if `u j ≤ u i` along every edge of `G`, then `u` is
constant on reachable pairs. -/
theorem eq_of_reachable_of_forall_neighbor_le {α : Type*} [PartialOrder α] {u : V → α}
    (hu : ∀ i j : V, G.Adj i j → u j ≤ u i) {i j : V} (hij : G.Reachable i j) :
    u i = u j :=
  G.eq_of_reachable_of_forall_neighbor_ge (fun a b hab ↦ hu b a hab.symm) hij

/-- Closed-patch extremum characterization: on a finite simple graph, the minimum and maximum of
`u` over every closed neighborhood `insert i (G.neighborFinset i)` coincide if and only if `u` is
constant on reachable vertex pairs. -/
theorem forall_inf'_insert_neighborFinset_eq_sup'_iff [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {α : Type*} [LinearOrder α] (u : V → α) :
    (∀ i : V,
        (insert i (G.neighborFinset i)).inf' (Finset.insert_nonempty i _) u =
          (insert i (G.neighborFinset i)).sup' (Finset.insert_nonempty i _) u) ↔
      ∀ i j : V, G.Reachable i j → u i = u j := by
  constructor
  · intro h i j hij
    refine G.eq_of_reachable_of_forall_neighbor_ge (fun a b hab ↦ ?_) hij
    have ha : a ∈ insert a (G.neighborFinset a) := Finset.mem_insert_self a _
    have hb : b ∈ insert a (G.neighborFinset a) :=
      Finset.mem_insert_of_mem ((G.mem_neighborFinset a b).mpr hab)
    calc
      u a ≤ (insert a (G.neighborFinset a)).sup' (Finset.insert_nonempty a _) u :=
        Finset.le_sup' u ha
      _ = (insert a (G.neighborFinset a)).inf' (Finset.insert_nonempty a _) u := (h a).symm
      _ ≤ u b := Finset.inf'_le u hb
  · intro h i
    have hi_mem : i ∈ insert i (G.neighborFinset i) := Finset.mem_insert_self i _
    have hreach : ∀ z ∈ insert i (G.neighborFinset i), G.Reachable i z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hnz
      · exact Reachable.refl _
      · exact ((G.mem_neighborFinset i z).mp hnz).reachable
    refine le_antisymm ((Finset.inf'_le u hi_mem).trans (Finset.le_sup' u hi_mem)) ?_
    rw [Finset.sup'_le_iff]
    intro x hx
    rw [Finset.le_inf'_iff]
    intro y hy
    rw [← h i x (hreach x hx), ← h i y (hreach y hy)]

variable {G} in
/-- On a preconnected finite simple graph, the closed-patch minimum and maximum of `u` agree at
every vertex if and only if `u` is globally constant. -/
theorem Preconnected.forall_inf'_insert_neighborFinset_eq_sup'_iff [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hG : G.Preconnected) {α : Type*} [LinearOrder α] (u : V → α) :
    (∀ i : V,
        (insert i (G.neighborFinset i)).inf' (Finset.insert_nonempty i _) u =
          (insert i (G.neighborFinset i)).sup' (Finset.insert_nonempty i _) u) ↔
      ∀ i j : V, u i = u j := by
  rw [G.forall_inf'_insert_neighborFinset_eq_sup'_iff u]
  exact ⟨fun h i j ↦ h i j (hG i j), fun h i j _ ↦ h i j⟩

end PatchConstancy

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit zero-sum graph-Poisson solution on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) for the balanced
dipole source `![1, -1, 0]`: the potential `![1 / 3, -1 / 3, 0]` has zero sum and satisfies
`L *ᵥ Q = A`. -/
theorem lapMatrix_top_finThree_mulVec_witness :
    (∑ i : Fin 3, (![(1 / 3 : ℝ), -1 / 3, 0] : Fin 3 → ℝ) i = 0) ∧
      (⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ *ᵥ ![(1 / 3 : ℝ), -1 / 3, 0] = ![1, -1, 0] := by
  refine ⟨by norm_num [Fin.sum_univ_three], ?_⟩
  ext i
  rw [SimpleGraph.lapMatrix_top]
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.natCast_apply, Matrix.of_apply,
      Pi.one_apply, Fin.sum_univ_three] <;>
    norm_num

/-- Explicit minimum-energy conservative flux reconstruction on $K_3$ (`⊤ : SimpleGraph (Fin 3)`)
for `A = ![1, -1, 0]`, exhibiting the unique optimal edge values `(2/3, 1/3, -1/3)` and minimum
energy `1 / 3`. -/
theorem minEnergy_isConservativeFlux_top_finThree_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let A : Fin 3 → ℝ := ![1, -1, 0]
    let Q : Fin 3 → ℝ := ![1 / 3, -1 / 3, 0]
    let F_star : Fin 3 → Fin 3 → ℝ := G.potentialFlux Q
    G.IsConservativeFlux A F_star ∧
      F_star 0 1 = 2 / 3 ∧ F_star 0 2 = 1 / 3 ∧ F_star 1 2 = -1 / 3 ∧
      fluxEnergy F_star = 1 / 3 ∧
      ∀ F : Fin 3 → Fin 3 → ℝ, G.IsConservativeFlux A F → 1 / 3 ≤ fluxEnergy F := by
  intro G A Q F_star
  have hQ : G.lapMatrix ℝ *ᵥ Q = A := lapMatrix_top_finThree_mulVec_witness.2
  have hopt := (isConservativeFlux_and_minEnergy_iff_eq_potentialFlux hQ F_star).mpr rfl
  have henergy : fluxEnergy F_star = 1 / 3 := by
    rw [G.fluxEnergy_potentialFlux_eq Q, hQ]
    norm_num [Q, A, dotProduct, Fin.sum_univ_three]
  refine ⟨hopt.1, ?_, ?_, ?_, henergy, fun F hF ↦ henergy ▸ hopt.2 F hF⟩ <;>
    norm_num [F_star, G, Q]

/-- Disconnected sharpness witness on `⊥ : SimpleGraph (Fin 2)`: the source `![1, -1]` has global
sum `0`, yet the discrete graph-Poisson equation `L *ᵥ Q = ![1, -1]` has no solution. -/
theorem not_exists_lapMatrix_bot_finTwo_mulVec_witness :
    (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0) ∧
      ¬∃ Q : Fin 2 → ℝ, (⊥ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ Q = ![1, -1] := by
  refine ⟨by simp, ?_⟩
  rintro ⟨Q, hQ⟩
  rw [lapMatrix_bot, zero_mulVec] at hQ
  have h0 := congrFun hQ 0
  norm_num at h0

/-- Disconnected sharpness witness for conservative fluxes on `⊥ : SimpleGraph (Fin 2)`: although
`![1, -1]` has global sum `0`, it admits no conservative flux on the edgeless two-vertex graph. -/
theorem not_exists_isConservativeFlux_bot_finTwo_witness :
    (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0) ∧
      ¬∃ F : Fin 2 → Fin 2 → ℝ, (⊥ : SimpleGraph (Fin 2)).IsConservativeFlux ![1, -1] F := by
  refine ⟨by simp, ?_⟩
  rw [(⊥ : SimpleGraph (Fin 2)).exists_isConservativeFlux_iff_exists_lapMatrix_mulVec_eq]
  exact not_exists_lapMatrix_bot_finTwo_mulVec_witness.2

end Witnesses

end SimpleGraph
