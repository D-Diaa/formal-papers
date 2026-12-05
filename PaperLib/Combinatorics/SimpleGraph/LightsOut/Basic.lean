module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Combinatorics.SimpleGraph.LightsOut.Neighborhood
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The Lights Out Operator, Linear Duality, and Sutner's All-Ones Theorem

Foundational $\mathbb{F}_2$-linear-algebraic theory of the $(N, \mathbb{F}_2)$-neighborhood Lights
Out game on canonical `SimpleGraph` carriers over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, building on
`PaperLib.SimpleGraph.neighborhoodMatrix`, `PaperLib.SimpleGraph.IsNeighborhoodWinnable`, and
`PaperLib.SimpleGraph.IsNeighborhoodAlwaysWinnable`.

In characteristic $2$, $-\mathbf{c} = \mathbf{c}$, so $(N, \mathbb{F}_2)$-winnability of a
configuration $\mathbf{c} \in \mathbb{F}_2^V$ is equivalent to solvability of the linear system
$L_G(\mathbf{p}) = \mathbf{c}$, where $L_G \colon \mathbb{F}_2^V \to \mathbb{F}_2^V$ is
multiplication by the symmetric closed neighborhood matrix $N_{\mathbb{F}_2}(G) = I_V + A(G)$.
Combining orthogonal duality for the standard dot product `⬝ᵥ` on $\mathbb{F}_2^V$ with the
characteristic-$2$ diagonal quadratic identity
$\mathbf{p} \cdot L_G(\mathbf{p}) = \mathbf{1} \cdot \mathbf{p}$ yields Sutner's All-Ones
Theorem, the Amin–Slater even-weight lemma for null patterns, the edge-deletion operator formula,
the single-off complement lemma, and the Amin–Clark–Slater extremal nullity theorem characterizing
complete graphs by $\nu(G) = |V| - 1$.

## Main declarations

- **Closed neighborhood bridge & configurations**: `PaperLib.SimpleGraph.neighborhoodMatrix_top`,
  `PaperLib.SimpleGraph.complementConfig`, `PaperLib.SimpleGraph.unitConfig`,
  `PaperLib.SimpleGraph.lightsOutSupport`, `PaperLib.SimpleGraph.lightsOutWeight`,
  `PaperLib.SimpleGraph.lightsOutMap`,
  `PaperLib.SimpleGraph.lightsOutMap_eq_mulVecLin_neighborhoodMatrix`,
  `PaperLib.SimpleGraph.lightsOutMap_apply_eq_mulVec`,
  `PaperLib.SimpleGraph.lightsOutMap_unitConfig_apply`.
- **Winnability, solution cosets & invariants**: `PaperLib.SimpleGraph.IsSolvingPattern`,
  `PaperLib.SimpleGraph.solvingPatterns`, `PaperLib.SimpleGraph.isNeighborhoodWinnable_zmod2_iff`,
  `PaperLib.SimpleGraph.isNeighborhoodAlwaysWinnable_zmod2_tfae`,
  `PaperLib.SimpleGraph.lightsOutNullity`, `PaperLib.SimpleGraph.lightsOutRank`,
  `PaperLib.SimpleGraph.card_solvingPatterns_of_isNeighborhoodWinnable`.
- **Linear duality & isomorphism covariance**: `PaperLib.SimpleGraph.lightsOutOrthogonal`,
  `PaperLib.SimpleGraph.lightsOutNullity_add_lightsOutRank`,
  `PaperLib.SimpleGraph.dotProduct_lightsOutMap_left`,
  `PaperLib.SimpleGraph.range_lightsOutMap_eq_lightsOutOrthogonal_ker`,
  `PaperLib.SimpleGraph.isNeighborhoodWinnable_zmod2_iff_forall_ker_dotProduct_eq_zero`,
  `PaperLib.SimpleGraph.Iso.lightsOutEquiv`, `PaperLib.SimpleGraph.Iso.solvingPatternsEquiv`,
  `PaperLib.SimpleGraph.Iso.lightsOutNullity_eq`, `PaperLib.SimpleGraph.Iso.lightsOutRank_eq`.
- **Sutner's theorem, edge deletion & extremal nullity**:
  `PaperLib.SimpleGraph.dotProduct_lightsOutMap_self`,
  `PaperLib.SimpleGraph.isNeighborhoodWinnable_zmod2_one`,
  `PaperLib.SimpleGraph.card_solvingPatterns_one`,
  `PaperLib.SimpleGraph.even_lightsOutWeight_of_mem_ker`,
  `PaperLib.SimpleGraph.lightsOutMap_deleteEdges_singleton`,
  `PaperLib.SimpleGraph.apply_eq_zero_of_lightsOutMap_eq_complementConfig_unitConfig`,
  `PaperLib.SimpleGraph.lightsOutNullity_le_card_sub_one`,
  `PaperLib.SimpleGraph.lightsOutNullity_eq_card_sub_one_iff_eq_top`.

## References

* K. Sutner, *Linear cellular automata and the garden-of-eden*, Math. Intelligencer **11** (1989),
  49–53, doi:10.1007/BF03023823.
* M. Anderson and T. Feil, *Turning Lights Out with linear algebra*, Math. Mag. **71** (1998),
  300–303, doi:10.1080/0025570X.1998.11996658.
* A. T. Amin and P. J. Slater, *Neighborhood domination with parity restrictions in graphs*,
  Congr. Numer. **91** (1992), 19–30.
* A. T. Amin, L. H. Clark, and P. J. Slater, *Parity dimension for graphs*, Discrete Math. **187**
  (1998), 1–17, doi:10.1016/S0012-365X(97)00242-2.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Matrix

/-! ### 1. Closed Neighborhood Matrix Bridge -/

section NeighborhoodMatrixBridge

variable {V : Type*}

/-- The closed neighborhood matrix of the complete graph `⊤` is the all-ones matrix. -/
theorem neighborhoodMatrix_top (R : Type*) [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] [AddZeroClass R] [One R] :
    neighborhoodMatrix (⊤ : SimpleGraph V) R = Matrix.of 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

end NeighborhoodMatrixBridge

/-! ### 2. Configurations, Support, Weight, and the Lights Out Operator -/

section PointwiseConfigs

variable {V : Type*}

/-- The complement configuration $\overline{\mathbf{c}} = \mathbf{c} + \mathbf{1}$ on `V`. -/
def complementConfig (c : V → ZMod 2) : V → ZMod 2 := c + 1

lemma complementConfig_def (c : V → ZMod 2) : complementConfig c = c + 1 := by rfl

@[simp, grind =] lemma complementConfig_apply (c : V → ZMod 2) (v : V) :
    complementConfig c v = c v + 1 := by rfl

@[simp] lemma complementConfig_complementConfig (c : V → ZMod 2) :
    complementConfig (complementConfig c) = c := by ext v; simp [add_assoc, ZModModule.add_self]

@[simp] lemma complementConfig_zero : complementConfig (0 : V → ZMod 2) = 1 := by ext v; simp

@[simp] lemma complementConfig_one : complementConfig (1 : V → ZMod 2) = 0 := by
  ext v; simp [ZModModule.add_self]

/-- The unit configuration $\mathbf{e}_u \in \mathbb{F}_2^V$ taking value `1` at `u` and `0`
elsewhere. -/
noncomputable def unitConfig (u : V) : V → ZMod 2 :=
  fun v ↦ by classical exact if v = u then 1 else 0

lemma unitConfig_def (u : V) :
    unitConfig u = fun v ↦ by classical exact if v = u then 1 else 0 := by rfl

@[simp] lemma unitConfig_self (u : V) : unitConfig u u = 1 := by classical simp [unitConfig_def]

lemma unitConfig_of_ne {u v : V} (h : v ≠ u) : unitConfig u v = 0 := by
  classical simp [unitConfig_def, h]

lemma unitConfig_of_ne' {u v : V} (h : u ≠ v) : unitConfig u v = 0 := unitConfig_of_ne h.symm

lemma unitConfig_apply [DecidableEq V] (u v : V) :
    unitConfig u v = if v = u then 1 else 0 := by classical simp [unitConfig_def]

lemma unitConfig_eq_piSingle [DecidableEq V] (u : V) : unitConfig u = Pi.single u 1 := by
  ext v; by_cases h : v = u
  · subst h; simp
  · simp [unitConfig_of_ne h, h]

lemma complementConfig_unitConfig_self (u : V) : complementConfig (unitConfig u) u = 0 := by
  simp [ZModModule.add_self]

lemma complementConfig_unitConfig_of_ne {u v : V} (h : v ≠ u) :
    complementConfig (unitConfig u) v = 1 := by simp [unitConfig_of_ne h]

lemma complementConfig_unitConfig_of_ne' {u v : V} (h : u ≠ v) :
    complementConfig (unitConfig u) v = 1 := complementConfig_unitConfig_of_ne h.symm

end PointwiseConfigs

section OperatorAndSolvability

variable {V : Type*} [Fintype V]

private lemma zmod_two_eq_zero_of_ne_one : ∀ {a : ZMod 2}, a ≠ 1 → a = 0 := by decide

private lemma zmod_two_mul_self : ∀ a : ZMod 2, a * a = a := by decide

/-- The support $\mathrm{supp}(\mathbf{x}) = \{v \in V : x_v = 1\}$ of `x : V → ZMod 2`. -/
def lightsOutSupport (x : V → ZMod 2) : Finset V := Finset.univ.filter fun v ↦ x v = 1

lemma lightsOutSupport_def (x : V → ZMod 2) :
    lightsOutSupport x = Finset.univ.filter fun v ↦ x v = 1 := by rfl

@[simp, grind =] lemma mem_lightsOutSupport {x : V → ZMod 2} {v : V} :
    v ∈ lightsOutSupport x ↔ x v = 1 := by simp [lightsOutSupport_def]

/-- The Hamming weight $|\mathrm{supp}(\mathbf{x})| \in \mathbb{N}$ of `x : V → ZMod 2`. -/
def lightsOutWeight (x : V → ZMod 2) : ℕ := (lightsOutSupport x).card

lemma lightsOutWeight_def (x : V → ZMod 2) : lightsOutWeight x = (lightsOutSupport x).card := by rfl

@[simp] lemma lightsOutSupport_zero : lightsOutSupport (0 : V → ZMod 2) = ∅ := by ext v; simp

@[simp] lemma lightsOutWeight_zero : lightsOutWeight (0 : V → ZMod 2) = 0 := by
  simp [lightsOutWeight_def]

@[simp] lemma lightsOutSupport_one : lightsOutSupport (1 : V → ZMod 2) = Finset.univ := by
  ext v; simp

@[simp] lemma lightsOutWeight_one : lightsOutWeight (1 : V → ZMod 2) = Fintype.card V := by
  simp [lightsOutWeight_def]

@[simp] lemma lightsOutSupport_unitConfig (u : V) : lightsOutSupport (unitConfig u) = {u} := by
  ext v; by_cases h : v = u
  · subst h; simp
  · simp [unitConfig_of_ne h, h]

@[simp] lemma lightsOutWeight_unitConfig (u : V) : lightsOutWeight (unitConfig u) = 1 := by
  simp [lightsOutWeight_def]

private lemma sum_zmod_two_eq_natCast_card_inter [DecidableEq V] (S : Finset V)
    (x : V → ZMod 2) : ∑ v ∈ S, x v = ((S ∩ lightsOutSupport x).card : ZMod 2) := by
  rw [← Finset.sum_subset Finset.inter_subset_left]
  · calc
      ∑ v ∈ S ∩ lightsOutSupport x, x v = ∑ _v ∈ S ∩ lightsOutSupport x, (1 : ZMod 2) :=
        Finset.sum_congr rfl fun v hv ↦ mem_lightsOutSupport.mp (Finset.mem_inter.mp hv).2
      _ = ((S ∩ lightsOutSupport x).card : ZMod 2) := by simp
  · intro v hv hnot
    exact zmod_two_eq_zero_of_ne_one fun hx1 ↦
      hnot (Finset.mem_inter.mpr ⟨hv, mem_lightsOutSupport.mpr hx1⟩)

/-- The Lights Out linear operator $L_G \colon \mathbb{F}_2^V \to \mathbb{F}_2^V$ given by
multiplication by the closed neighborhood matrix $N_{\mathbb{F}_2}(G)$ over $\mathbb{F}_2$. -/
noncomputable def lightsOutMap (G : SimpleGraph V) : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) := by
  classical exact Matrix.mulVecLin (neighborhoodMatrix G (ZMod 2))

lemma lightsOutMap_def (G : SimpleGraph V) :
    lightsOutMap G = by classical exact Matrix.mulVecLin (neighborhoodMatrix G (ZMod 2)) := by
  rfl

/-- `lightsOutMap G` coincides with `Matrix.mulVecLin (neighborhoodMatrix G (ZMod 2))` for any
decidable instances on `V` and `G.Adj`. -/
theorem lightsOutMap_eq_mulVecLin_neighborhoodMatrix (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    lightsOutMap G = Matrix.mulVecLin (neighborhoodMatrix G (ZMod 2)) := by
  apply LinearMap.ext
  intro p
  ext u
  rw [lightsOutMap_def]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  rw [neighborhoodMatrix_apply, neighborhoodMatrix_apply]
  by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;> simp [huv, hadj]

/-- Evaluating `lightsOutMap G` on `p` equals matrix-vector multiplication
`neighborhoodMatrix G (ZMod 2) *ᵥ p`. -/
theorem lightsOutMap_apply_eq_mulVec (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (p : V → ZMod 2) : lightsOutMap G p = neighborhoodMatrix G (ZMod 2) *ᵥ p := by
  rw [lightsOutMap_eq_mulVecLin_neighborhoodMatrix G, Matrix.mulVecLin_apply]

lemma lightsOutMap_apply (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (p : V → ZMod 2) (u : V) :
    lightsOutMap G p u = ∑ v : V, neighborhoodMatrix G (ZMod 2) u v * p v := by
  simp [lightsOutMap_apply_eq_mulVec G p, Matrix.mulVec, dotProduct]

/-- Applying `lightsOutMap G` to the unit configuration at `v` extracts column `v` of
`neighborhoodMatrix G (ZMod 2)`. -/
lemma lightsOutMap_unitConfig_apply (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (v u : V) : lightsOutMap G (unitConfig v) u = neighborhoodMatrix G (ZMod 2) u v := by
  simp [lightsOutMap_apply, unitConfig_apply]

/-- Non-typeclass form of `lightsOutMap_unitConfig_apply`. -/
lemma lightsOutMap_unitConfig (G : SimpleGraph V) (v u : V) :
    lightsOutMap G (unitConfig v) u = by classical exact neighborhoodMatrix G (ZMod 2) u v := by
  classical exact lightsOutMap_unitConfig_apply G v u

@[simp] lemma lightsOutMap_unitConfig_self (G : SimpleGraph V) (v : V) :
    lightsOutMap G (unitConfig v) v = 1 := by
  classical simp [lightsOutMap_unitConfig_apply]

@[simp] lemma lightsOutMap_unitConfig_of_adj (G : SimpleGraph V) {v u : V} (h : G.Adj u v) :
    lightsOutMap G (unitConfig v) u = 1 := by
  classical simp [lightsOutMap_unitConfig_apply, h]

@[simp] lemma lightsOutMap_unitConfig_of_ne_of_not_adj (G : SimpleGraph V) {v u : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : lightsOutMap G (unitConfig v) u = 0 := by
  classical simp [lightsOutMap_unitConfig_apply, hne, hnadj]

/-- At vertex `u`, $L_G(\mathbf{p})_u$ sums `p v` over the closed neighborhood $N_G[u]$. -/
theorem lightsOutMap_apply_eq_sum_closedNeighborFinset [DecidableEq V] (G : SimpleGraph V)
    (p : V → ZMod 2) (u : V) : lightsOutMap G p u = ∑ v ∈ G.closedNeighborFinset u, p v := by
  classical
  have hmul := congr_fun (lightsOutMap_apply_eq_mulVec G p) u
  rw [hmul, neighborhoodMatrix_mulVec_apply G p u, G.closedNeighborFinset_def u,
    Finset.sum_insert (G.notMem_neighborFinset_self u)]

/-- At vertex `u`, $L_G(\mathbf{p})_u = p_u + \sum_{v \in N_G(u)} p_v$. -/
theorem lightsOutMap_apply_eq_add_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ZMod 2) (u : V) : lightsOutMap G p u = p u + ∑ v ∈ G.neighborFinset u, p v := by
  classical
  have hmul := congr_fun (lightsOutMap_apply_eq_mulVec G p) u
  rw [hmul, neighborhoodMatrix_mulVec_apply G p u]

lemma lightsOutMap_apply_eq_natCast_card [DecidableEq V] (G : SimpleGraph V) (p : V → ZMod 2)
    (u : V) :
    lightsOutMap G p u = ((G.closedNeighborFinset u ∩ lightsOutSupport p).card : ZMod 2) := by
  rw [lightsOutMap_apply_eq_sum_closedNeighborFinset G p u, sum_zmod_two_eq_natCast_card_inter]

/-- Parity-domination characterization of vertex toggling: $(L_G(\mathbf{p}))_u = 1$ if and only if
$|N_G[u] \cap \mathrm{supp}(\mathbf{p})|$ is odd. -/
theorem lightsOutMap_apply_eq_one_iff_odd_card [DecidableEq V] (G : SimpleGraph V)
    (p : V → ZMod 2) (u : V) :
    lightsOutMap G p u = 1 ↔ Odd (G.closedNeighborFinset u ∩ lightsOutSupport p).card := by
  rw [lightsOutMap_apply_eq_natCast_card G p u, ZMod.natCast_eq_one_iff_odd]

/-- Parity characterization of null patterns: $\boldsymbol{\ell} \in \ker L_G$ if and only if
$|N_G[u] \cap \mathrm{supp}(\boldsymbol{\ell})|$ is even for every vertex $u \in V$. -/
theorem mem_ker_lightsOutMap_iff_forall_even_card [DecidableEq V] (G : SimpleGraph V)
    (l : V → ZMod 2) :
    l ∈ LinearMap.ker (lightsOutMap G) ↔
      ∀ u, Even (G.closedNeighborFinset u ∩ lightsOutSupport l).card := by
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun u ↦ ?_
  rw [Pi.zero_apply, lightsOutMap_apply_eq_natCast_card G l u, ZMod.natCast_eq_zero_iff_even]

/-- A pattern `p` is a solving pattern for `c` on `G` if $L_G(\mathbf{p}) = \mathbf{c}$. -/
def IsSolvingPattern (G : SimpleGraph V) (p c : V → ZMod 2) : Prop := lightsOutMap G p = c

@[simp, grind =] lemma isSolvingPattern_iff (G : SimpleGraph V) (p c : V → ZMod 2) :
    IsSolvingPattern G p c ↔ lightsOutMap G p = c := by rfl

/-- Solving the all-ones configuration $\mathbf{1}$ is equivalent to $\mathrm{supp}(\mathbf{p})$
being an odd dominating set ($|N_G[u] \cap \mathrm{supp}(\mathbf{p})|$ odd for all $u \in V$). -/
theorem isSolvingPattern_one_iff_forall_odd_card [DecidableEq V] (G : SimpleGraph V)
    (p : V → ZMod 2) :
    IsSolvingPattern G p 1 ↔
      ∀ u, Odd (G.closedNeighborFinset u ∩ lightsOutSupport p).card := by
  rw [isSolvingPattern_iff, funext_iff]
  exact forall_congr' fun u ↦ lightsOutMap_apply_eq_one_iff_odd_card G p u

/-- The finset $\mathcal{S}_G(\mathbf{c}) = \{\mathbf{p} \in \mathbb{F}_2^V : L_G(\mathbf{p}) =
\mathbf{c}\}$ of all solving patterns for `c` on `G`. -/
noncomputable def solvingPatterns (G : SimpleGraph V) (c : V → ZMod 2) : Finset (V → ZMod 2) := by
  classical exact Finset.univ.filter fun p ↦ lightsOutMap G p = c

lemma solvingPatterns_def (G : SimpleGraph V) (c : V → ZMod 2) :
    solvingPatterns G c = by classical exact Finset.univ.filter fun p ↦ lightsOutMap G p = c := by
  rfl

@[simp, grind =] lemma mem_solvingPatterns (G : SimpleGraph V) {c p : V → ZMod 2} :
    p ∈ solvingPatterns G c ↔ lightsOutMap G p = c := by classical simp [solvingPatterns_def]

/-- A configuration `c : V → ZMod 2` is `(N, ZMod 2)`-winnable on `G` if and only if
`lightsOutMap G p = c` for some `p : V → ZMod 2`. -/
theorem isNeighborhoodWinnable_zmod2_iff (G : SimpleGraph V) (c : V → ZMod 2) :
    IsNeighborhoodWinnable G c ↔ ∃ p, lightsOutMap G p = c := by
  classical
  rw [isNeighborhoodWinnable_zmod_iff G c, ZModModule.neg_eq_self]
  simp only [lightsOutMap_apply_eq_mulVec]

/-- A configuration `c : V → ZMod 2` is `(N, ZMod 2)`-winnable on `G` if and only if its
finset of solving patterns is nonempty. -/
theorem isNeighborhoodWinnable_zmod2_iff_solvingPatterns_nonempty (G : SimpleGraph V)
    (c : V → ZMod 2) : IsNeighborhoodWinnable G c ↔ (solvingPatterns G c).Nonempty := by
  simp [isNeighborhoodWinnable_zmod2_iff, Finset.Nonempty]

/-- The Lights Out nullity (parity dimension) $\nu(G) = \dim_{\mathbb{F}_2} \ker L_G$. -/
noncomputable def lightsOutNullity (G : SimpleGraph V) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (lightsOutMap G))

lemma lightsOutNullity_def (G : SimpleGraph V) :
    lightsOutNullity G = Module.finrank (ZMod 2) (LinearMap.ker (lightsOutMap G)) := by rfl

/-- The Lights Out rank $r(G) = \dim_{\mathbb{F}_2} \mathrm{im}\, L_G$. -/
noncomputable def lightsOutRank (G : SimpleGraph V) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (lightsOutMap G))

lemma lightsOutRank_def (G : SimpleGraph V) :
    lightsOutRank G = Module.finrank (ZMod 2) (LinearMap.range (lightsOutMap G)) := by rfl

/-! ### 3. Linear Duality, Solution Cosets, and Isomorphism Invariance -/

@[simp] lemma unitConfig_dotProduct_left (u : V) (x : V → ZMod 2) :
    unitConfig u ⬝ᵥ x = x u := by
  classical simp [dotProduct, unitConfig_apply]

@[simp] lemma dotProduct_unitConfig_right (x : V → ZMod 2) (u : V) :
    x ⬝ᵥ unitConfig u = x u := by
  rw [dotProduct_comm, unitConfig_dotProduct_left]

/-- Over `ZMod 2`, the dot product `1 ⬝ᵥ x` reduces the Hamming weight of `x` modulo `2`. -/
lemma one_dotProduct_eq_natCast_lightsOutWeight (x : V → ZMod 2) :
    (1 : V → ZMod 2) ⬝ᵥ x = (lightsOutWeight x : ZMod 2) := by
  classical
  rw [one_dotProduct]
  simpa [lightsOutWeight_def] using sum_zmod_two_eq_natCast_card_inter Finset.univ x

/-- The orthogonal complement $W^\perp = \{\mathbf{x} \in \mathbb{F}_2^V : \forall \mathbf{w} \in
W,\, \mathbf{x} \cdot \mathbf{w} = 0\}$ of a submodule $W \subseteq \mathbb{F}_2^V$. -/
def lightsOutOrthogonal (W : Submodule (ZMod 2) (V → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {x | ∀ w ∈ W, x ⬝ᵥ w = 0}
  add_mem' hx hy w hw := by rw [add_dotProduct, hx w hw, hy w hw, add_zero]
  zero_mem' w _ := zero_dotProduct w
  smul_mem' a x hx w hw := by rw [smul_dotProduct, hx w hw, smul_zero]

lemma lightsOutOrthogonal_def (W : Submodule (ZMod 2) (V → ZMod 2)) :
    (lightsOutOrthogonal W : Set (V → ZMod 2)) = {x | ∀ w ∈ W, x ⬝ᵥ w = 0} := by rfl

@[simp, grind =] lemma mem_lightsOutOrthogonal {W : Submodule (ZMod 2) (V → ZMod 2)}
    {x : V → ZMod 2} : x ∈ lightsOutOrthogonal W ↔ ∀ w ∈ W, x ⬝ᵥ w = 0 := by rfl

/-- Rank-nullity for the Lights Out operator: $\nu(G) + r(G) = |V|$. -/
theorem lightsOutNullity_add_lightsOutRank (G : SimpleGraph V) :
    lightsOutNullity G + lightsOutRank G = Fintype.card V := by
  rw [lightsOutNullity_def, lightsOutRank_def, add_comm,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

/-- A configuration `c` is `(N, ZMod 2)`-winnable on `G` if and only if `c` lies in the range of
`lightsOutMap G`. -/
theorem isNeighborhoodWinnable_zmod2_iff_mem_range (G : SimpleGraph V) (c : V → ZMod 2) :
    IsNeighborhoodWinnable G c ↔ c ∈ LinearMap.range (lightsOutMap G) :=
  isNeighborhoodWinnable_zmod2_iff G c

/-- `G` is `(N, ZMod 2)`-always winnable if and only if $\mathrm{im}\, L_G = \mathbb{F}_2^V$. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_iff_range_eq_top (G : SimpleGraph V) :
    IsNeighborhoodAlwaysWinnable G (ZMod 2) ↔ LinearMap.range (lightsOutMap G) = ⊤ := by
  simp [isNeighborhoodAlwaysWinnable_def, isNeighborhoodWinnable_zmod2_iff_mem_range,
    Submodule.eq_top_iff']

/-- `G` is `(N, ZMod 2)`-always winnable if and only if $r(G) = |V|$. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_iff_lightsOutRank_eq_card (G : SimpleGraph V) :
    IsNeighborhoodAlwaysWinnable G (ZMod 2) ↔ lightsOutRank G = Fintype.card V := by
  rw [isNeighborhoodAlwaysWinnable_zmod2_iff_range_eq_top G, lightsOutRank_def]
  exact ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_pi],
    fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_pi (ZMod 2)).symm)⟩

/-- `G` is `(N, ZMod 2)`-always winnable if and only if $\nu(G) = 0$. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_iff_lightsOutNullity_eq_zero (G : SimpleGraph V) :
    IsNeighborhoodAlwaysWinnable G (ZMod 2) ↔ lightsOutNullity G = 0 := by
  rw [isNeighborhoodAlwaysWinnable_zmod2_iff_lightsOutRank_eq_card G]
  have h := lightsOutNullity_add_lightsOutRank G; omega

/-- `G` is `(N, ZMod 2)`-always winnable if and only if $\ker L_G = \{\mathbf{0}\}$. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_iff_ker_eq_bot (G : SimpleGraph V) :
    IsNeighborhoodAlwaysWinnable G (ZMod 2) ↔ LinearMap.ker (lightsOutMap G) = ⊥ := by
  rw [isNeighborhoodAlwaysWinnable_zmod2_iff_lightsOutNullity_eq_zero G, lightsOutNullity_def,
    Submodule.finrank_eq_zero]

/-- Five equivalent characterizations of `(N, ZMod 2)`-always winnability on a finite simple
graph `G`. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_tfae (G : SimpleGraph V) :
    List.TFAE [IsNeighborhoodAlwaysWinnable G (ZMod 2), LinearMap.range (lightsOutMap G) = ⊤,
      lightsOutRank G = Fintype.card V, lightsOutNullity G = 0,
      LinearMap.ker (lightsOutMap G) = ⊥] := by
  tfae_have 1 ↔ 2 := isNeighborhoodAlwaysWinnable_zmod2_iff_range_eq_top G
  tfae_have 1 ↔ 3 := isNeighborhoodAlwaysWinnable_zmod2_iff_lightsOutRank_eq_card G
  tfae_have 1 ↔ 4 := isNeighborhoodAlwaysWinnable_zmod2_iff_lightsOutNullity_eq_zero G
  tfae_have 1 ↔ 5 := isNeighborhoodAlwaysWinnable_zmod2_iff_ker_eq_bot G
  tfae_finish

/-- If `c` is not `(N, ZMod 2)`-winnable on `G`, its finset of solving patterns is empty. -/
theorem solvingPatterns_eq_empty_of_not_isNeighborhoodWinnable (G : SimpleGraph V)
    {c : V → ZMod 2} (hc : ¬ IsNeighborhoodWinnable G c) : solvingPatterns G c = ∅ := by
  rwa [isNeighborhoodWinnable_zmod2_iff_solvingPatterns_nonempty G,
    Finset.not_nonempty_iff_eq_empty] at hc

/-- If `c` is not `(N, ZMod 2)`-winnable on `G`, the number of solving patterns for `c` is `0`. -/
theorem card_solvingPatterns_of_not_isNeighborhoodWinnable (G : SimpleGraph V) {c : V → ZMod 2}
    (hc : ¬ IsNeighborhoodWinnable G c) : (solvingPatterns G c).card = 0 := by
  simp [solvingPatterns_eq_empty_of_not_isNeighborhoodWinnable G hc]

/-- Given a particular solution $L_G(\mathbf{p}_0) = \mathbf{c}$, a pattern `p` solves `c` if and
only if $\mathbf{p} + \mathbf{p}_0 \in \ker L_G$. -/
theorem mem_solvingPatterns_iff_add_mem_ker (G : SimpleGraph V) {p₀ c p : V → ZMod 2}
    (hp₀ : lightsOutMap G p₀ = c) :
    p ∈ solvingPatterns G c ↔ p + p₀ ∈ LinearMap.ker (lightsOutMap G) := by
  rw [mem_solvingPatterns G, LinearMap.mem_ker, map_add, hp₀, add_eq_zero_iff_eq_neg,
    ZModModule.neg_eq_self]

/-- The null space $\ker L_G$ has cardinality $2^{\nu(G)}$. -/
theorem natCard_ker_lightsOutMap (G : SimpleGraph V) :
    Nat.card (LinearMap.ker (lightsOutMap G)) = 2 ^ lightsOutNullity G := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, lightsOutNullity_def]

/-- `Fintype.card` version of `natCard_ker_lightsOutMap`. -/
lemma card_ker_lightsOutMap (G : SimpleGraph V) [Fintype (LinearMap.ker (lightsOutMap G))] :
    Fintype.card (LinearMap.ker (lightsOutMap G)) = 2 ^ lightsOutNullity G := by
  rw [← Nat.card_eq_fintype_card, natCard_ker_lightsOutMap G]

/-- Every `(N, ZMod 2)`-winnable configuration `c` on `G` has exactly $2^{\nu(G)}$ solving
patterns. -/
theorem card_solvingPatterns_of_isNeighborhoodWinnable (G : SimpleGraph V) {c : V → ZMod 2}
    (hc : IsNeighborhoodWinnable G c) :
    (solvingPatterns G c).card = 2 ^ lightsOutNullity G := by
  obtain ⟨p₀, hp₀⟩ := (isNeighborhoodWinnable_zmod2_iff G c).mp hc
  let e : LinearMap.ker (lightsOutMap G) ≃ solvingPatterns G c :=
    { toFun l := ⟨p₀ + l.1, by
        rw [mem_solvingPatterns G, map_add, hp₀, LinearMap.mem_ker.mp l.2, add_zero]⟩
      invFun p := ⟨p.1 + p₀, (mem_solvingPatterns_iff_add_mem_ker G hp₀).mp p.2⟩
      left_inv l := Subtype.ext (by simp [add_comm p₀, add_assoc, ZModModule.add_self])
      right_inv p := Subtype.ext (by simp [add_comm p₀, add_assoc, ZModModule.add_self]) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e.symm,
    natCard_ker_lightsOutMap G]

/-- The Lights Out operator $L_G$ is self-adjoint with respect to `dotProduct`:
`lightsOutMap G x ⬝ᵥ y = x ⬝ᵥ lightsOutMap G y`. -/
theorem dotProduct_lightsOutMap_left (G : SimpleGraph V) (x y : V → ZMod 2) :
    lightsOutMap G x ⬝ᵥ y = x ⬝ᵥ lightsOutMap G y := by
  classical
  rw [lightsOutMap_apply_eq_mulVec G x, lightsOutMap_apply_eq_mulVec G y,
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_neighborhoodMatrix G (ZMod 2), dotProduct_comm]

/-- The kernel of $L_G$ is the orthogonal complement of its image:
$\ker L_G = (\mathrm{im}\, L_G)^\perp$. -/
theorem ker_lightsOutMap_eq_lightsOutOrthogonal_range (G : SimpleGraph V) :
    LinearMap.ker (lightsOutMap G) = lightsOutOrthogonal (LinearMap.range (lightsOutMap G)) := by
  ext x
  simp only [LinearMap.mem_ker, mem_lightsOutOrthogonal, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun hx p ↦ by rw [← dotProduct_lightsOutMap_left G, hx, zero_dotProduct],
    fun h ↦ funext fun v ↦ ?_⟩
  have hv := h (unitConfig v)
  rwa [← dotProduct_lightsOutMap_left G, dotProduct_unitConfig_right] at hv

private lemma eq_sum_smul_unitConfig (x : V → ZMod 2) : x = ∑ v : V, x v • unitConfig v := by
  ext u; classical simp [Finset.sum_apply, unitConfig_apply]

/-- Dimension formula for the orthogonal complement on $\mathbb{F}_2^V$:
$\dim_{\mathbb{F}_2} W^\perp + \dim_{\mathbb{F}_2} W = |V|$. -/
theorem finrank_lightsOutOrthogonal (W : Submodule (ZMod 2) (V → ZMod 2)) :
    Module.finrank (ZMod 2) (lightsOutOrthogonal W) + Module.finrank (ZMod 2) W =
      Fintype.card V := by
  let Φ : (V → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    { toFun x :=
        { toFun w := x ⬝ᵥ w.1
          map_add' u v := dotProduct_add x u.1 v.1
          map_smul' a u := by simp [dotProduct_smul] }
      map_add' x y := LinearMap.ext fun w ↦ add_dotProduct x y w.1
      map_smul' a x := LinearMap.ext fun w ↦ by simp [smul_dotProduct] }
  have hker : LinearMap.ker Φ = lightsOutOrthogonal W := by ext x; simp [Φ, LinearMap.ext_iff]
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [LinearMap.range_eq_top]; intro g
    obtain ⟨f, hf⟩ := g.exists_extend
    refine ⟨fun v ↦ f (unitConfig v), LinearMap.ext fun w ↦ ?_⟩
    rw [← LinearMap.congr_fun hf w, LinearMap.comp_apply, Submodule.coe_subtype]
    conv_rhs => rw [eq_sum_smul_unitConfig w.1]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, map_sum,
      map_smul, smul_eq_mul, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hsurj, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_pi, add_comm] at hrn
  exact hrn

/-- The image of $L_G$ is the orthogonal complement of its kernel:
$\mathrm{im}\, L_G = (\ker L_G)^\perp$. -/
theorem range_lightsOutMap_eq_lightsOutOrthogonal_ker (G : SimpleGraph V) :
    LinearMap.range (lightsOutMap G) = lightsOutOrthogonal (LinearMap.ker (lightsOutMap G)) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨p, rfl⟩ l hl
    rw [dotProduct_lightsOutMap_left G, LinearMap.mem_ker.mp hl, dotProduct_zero]
  · have h1 := finrank_lightsOutOrthogonal (LinearMap.ker (lightsOutMap G))
    have h2 := lightsOutNullity_add_lightsOutRank G
    rw [lightsOutNullity_def, lightsOutRank_def] at h2; omega

/-- Orthogonality criterion for winnability: `c` is `(N, ZMod 2)`-winnable on `G` if and only if
$\mathbf{c} \cdot \boldsymbol{\ell} = 0$ for every null pattern $\boldsymbol{\ell} \in \ker L_G$. -/
theorem isNeighborhoodWinnable_zmod2_iff_forall_ker_dotProduct_eq_zero (G : SimpleGraph V)
    (c : V → ZMod 2) :
    IsNeighborhoodWinnable G c ↔ ∀ l ∈ LinearMap.ker (lightsOutMap G), c ⬝ᵥ l = 0 := by
  rw [isNeighborhoodWinnable_zmod2_iff_mem_range G,
    range_lightsOutMap_eq_lightsOutOrthogonal_ker G, mem_lightsOutOrthogonal]

end OperatorAndSolvability

section IsoCovariance

variable {V W : Type*}

/-- Pushforward linear equivalence $\varphi_* \colon \mathbb{F}_2^V \xrightarrow{\sim}
\mathbb{F}_2^W$ along a graph isomorphism `e : G ≃g H`, given by
`(Iso.lightsOutEquiv e x) w = x (e.symm w)`. -/
def Iso.lightsOutEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (V → ZMod 2) ≃ₗ[ZMod 2] (W → ZMod 2) where
  toFun x w := x (e.symm w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y v := y (e v)
  left_inv x := funext fun v ↦ by simp
  right_inv y := funext fun w ↦ by simp

@[simp] lemma Iso.lightsOutEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : V → ZMod 2) (w : W) : Iso.lightsOutEquiv e x w = x (e.symm w) := by rfl

@[simp] lemma Iso.lightsOutEquiv_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (y : W → ZMod 2) (v : V) : (Iso.lightsOutEquiv e).symm y v = y (e v) := by rfl

@[simp] lemma Iso.lightsOutEquiv_one {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Iso.lightsOutEquiv e 1 = 1 := by ext w; simp

@[simp] lemma Iso.lightsOutEquiv_unitConfig {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) : Iso.lightsOutEquiv e (unitConfig u) = unitConfig (e u) := by
  ext w
  have heq : e.symm w = u ↔ w = e u :=
    ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩
  classical simp [unitConfig_def, Iso.lightsOutEquiv_apply, heq]

@[simp] lemma Iso.lightsOutEquiv_complementConfig {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : V → ZMod 2) :
    Iso.lightsOutEquiv e (complementConfig c) = complementConfig (Iso.lightsOutEquiv e c) := by
  ext w; simp

/-- Neighborhood winnability over `ZMod 2` transfers along `Iso.lightsOutEquiv e`. -/
theorem Iso.isNeighborhoodWinnable_lightsOutEquiv_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : V → ZMod 2) :
    IsNeighborhoodWinnable H (Iso.lightsOutEquiv e c) ↔ IsNeighborhoodWinnable G c :=
  (Iso.isNeighborhoodWinnable_iff e c).symm

section FintypeIso

variable [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphism intertwines the Lights Out operators:
$L_H(\varphi_* \mathbf{x}) = \varphi_*(L_G(\mathbf{x}))$. -/
theorem Iso.lightsOutMap_lightsOutEquiv (e : G ≃g H) (x : V → ZMod 2) :
    lightsOutMap H (Iso.lightsOutEquiv e x) = Iso.lightsOutEquiv e (lightsOutMap G x) := by
  classical
  ext w; obtain ⟨u, rfl⟩ := e.surjective w
  simp only [lightsOutMap_apply, Iso.lightsOutEquiv_apply, e.symm_apply_apply]
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmat : neighborhoodMatrix H (ZMod 2) (e u) (e v) =
      neighborhoodMatrix G (ZMod 2) u v := by
    simp [neighborhoodMatrix_apply, e.injective.eq_iff, e.map_adj_iff]
  simp [hmat]

/-- Inverse isomorphism intertwines the Lights Out operators. -/
lemma Iso.lightsOutEquiv_symm_lightsOutMap (e : G ≃g H) (y : W → ZMod 2) :
    (Iso.lightsOutEquiv e).symm (lightsOutMap H y) =
      lightsOutMap G ((Iso.lightsOutEquiv e).symm y) :=
  (Iso.lightsOutMap_lightsOutEquiv e.symm y).symm

/-- Graph isomorphism maps $\ker L_G$ onto $\ker L_H$. -/
theorem Iso.map_ker_lightsOutMap (e : G ≃g H) :
    (LinearMap.ker (lightsOutMap G)).map (Iso.lightsOutEquiv e).toLinearMap =
      LinearMap.ker (lightsOutMap H) := by
  ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
  refine ⟨?_, fun hy ↦ ⟨(Iso.lightsOutEquiv e).symm y, ?_,
    (Iso.lightsOutEquiv e).apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩; rw [Iso.lightsOutMap_lightsOutEquiv e, hx, map_zero]
  · rw [← Iso.lightsOutEquiv_symm_lightsOutMap e, hy, map_zero]

/-- Graph isomorphism maps $\mathrm{im}\, L_G$ onto $\mathrm{im}\, L_H$. -/
theorem Iso.map_range_lightsOutMap (e : G ≃g H) :
    (LinearMap.range (lightsOutMap G)).map (Iso.lightsOutEquiv e).toLinearMap =
      LinearMap.range (lightsOutMap H) := by
  ext y; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨Iso.lightsOutEquiv e p, Iso.lightsOutMap_lightsOutEquiv e p⟩
  · rintro ⟨q, rfl⟩
    exact ⟨lightsOutMap G ((Iso.lightsOutEquiv e).symm q), ⟨(Iso.lightsOutEquiv e).symm q, rfl⟩,
      by rw [← Iso.lightsOutMap_lightsOutEquiv e, (Iso.lightsOutEquiv e).apply_symm_apply]⟩

/-- Graph isomorphism induces an equivalence between solving pattern finsets. -/
def Iso.solvingPatternsEquiv (e : G ≃g H) (c : V → ZMod 2) :
    solvingPatterns G c ≃ solvingPatterns H (Iso.lightsOutEquiv e c) where
  toFun p := ⟨Iso.lightsOutEquiv e p.1, by
    rw [mem_solvingPatterns H, Iso.lightsOutMap_lightsOutEquiv e,
      (mem_solvingPatterns G).mp p.2]⟩
  invFun q := ⟨(Iso.lightsOutEquiv e).symm q.1, by
    rw [mem_solvingPatterns G, ← Iso.lightsOutEquiv_symm_lightsOutMap e,
      (mem_solvingPatterns H).mp q.2, LinearEquiv.symm_apply_apply]⟩
  left_inv p := Subtype.ext ((Iso.lightsOutEquiv e).symm_apply_apply p.1)
  right_inv q := Subtype.ext ((Iso.lightsOutEquiv e).apply_symm_apply q.1)

@[simp] lemma Iso.solvingPatternsEquiv_apply_coe (e : G ≃g H) (c : V → ZMod 2)
    (p : solvingPatterns G c) :
    (Iso.solvingPatternsEquiv e c p : W → ZMod 2) = Iso.lightsOutEquiv e p := by
  rfl

@[simp] lemma Iso.solvingPatternsEquiv_symm_apply_coe (e : G ≃g H) (c : V → ZMod 2)
    (q : solvingPatterns H (Iso.lightsOutEquiv e c)) :
    ((Iso.solvingPatternsEquiv e c).symm q : V → ZMod 2) = (Iso.lightsOutEquiv e).symm q := by
  rfl

/-- Graph isomorphism preserves Lights Out nullity: $\nu(G) = \nu(H)$. -/
theorem Iso.lightsOutNullity_eq (e : G ≃g H) : lightsOutNullity G = lightsOutNullity H := by
  rw [lightsOutNullity_def, lightsOutNullity_def, ← Iso.map_ker_lightsOutMap e]
  exact (Submodule.equivMapOfInjective _ (Iso.lightsOutEquiv e).injective _).finrank_eq

/-- Graph isomorphism preserves Lights Out rank: $r(G) = r(H)$. -/
theorem Iso.lightsOutRank_eq (e : G ≃g H) : lightsOutRank G = lightsOutRank H := by
  have hG := lightsOutNullity_add_lightsOutRank G
  have hH := lightsOutNullity_add_lightsOutRank H
  have hn := Iso.lightsOutNullity_eq e
  have hc := Fintype.card_congr e.toEquiv; omega

end FintypeIso

end IsoCovariance

/-! ### 4. Sutner's All-Ones Theorem, Edge Deletion, and Single-Off Lemma -/

section SutnerAndEdgeDeletion

section

variable {V : Type*}

private lemma neighborhoodMatrix_deleteEdges_singleton (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] {u w : V} (h : G.Adj u w) (x y : V)
    [DecidableRel (G.deleteEdges {s(u, w)}).Adj] :
    neighborhoodMatrix (G.deleteEdges {s(u, w)}) (ZMod 2) x y =
      neighborhoodMatrix G (ZMod 2) x y + unitConfig u x * unitConfig w y +
        unitConfig w x * unitConfig u y := by
  by_cases hpair : s(x, y) = s(u, w)
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hndel : ¬ (G.deleteEdges {s(x, y)}).Adj x y := by simp [deleteEdges_adj]
      rw [neighborhoodMatrix_apply_of_ne_of_not_adj _ _ h.ne hndel,
        neighborhoodMatrix_apply_of_adj _ _ h]
      simp [unitConfig_of_ne h.ne, ZModModule.add_self]
    · have hndel : ¬ (G.deleteEdges {s(y, x)}).Adj x y := by
        simp [deleteEdges_adj, Sym2.eq_swap]
      rw [neighborhoodMatrix_apply_of_ne_of_not_adj _ _ h.ne.symm hndel,
        neighborhoodMatrix_apply_of_adj _ _ h.symm]
      simp [unitConfig_of_ne h.ne.symm, ZModModule.add_self]
  · have h1 : unitConfig u x * unitConfig w y = 0 := by
      by_cases hxu : x = u
      · subst hxu; simp [unitConfig_of_ne (fun hyw : y = w ↦ hpair (by rw [hyw]))]
      · simp [unitConfig_of_ne hxu]
    have h2 : unitConfig w x * unitConfig u y = 0 := by
      by_cases hxw : x = w
      · subst hxw
        simp [unitConfig_of_ne (fun hyu : y = u ↦ hpair (by rw [hyu, Sym2.eq_swap]))]
      · simp [unitConfig_of_ne hxw]
    rw [h1, h2, add_zero, add_zero]
    have hadj_iff : (G.deleteEdges {s(u, w)}).Adj x y ↔ G.Adj x y := by
      simp [deleteEdges_adj, hpair]
    by_cases hx : x = y
    · subst hx; simp
    · by_cases hadj : G.Adj x y
      · rw [neighborhoodMatrix_apply_of_adj _ _ (hadj_iff.mpr hadj),
          neighborhoodMatrix_apply_of_adj _ _ hadj]
      · rw [neighborhoodMatrix_apply_of_ne_of_not_adj _ _ hx (mt hadj_iff.mp hadj),
          neighborhoodMatrix_apply_of_ne_of_not_adj _ _ hx hadj]

end

section

variable {V : Type*} [Fintype V]

private lemma dotProduct_adjMatrix_mulVec_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ZMod 2) : p ⬝ᵥ G.adjMatrix (ZMod 2) *ᵥ p = 0 := by
  rw [G.dotProduct_mulVec_adjMatrix p p]
  let σ := Fintype.equivFin V
  let g : V → V → ZMod 2 := fun u v ↦ if G.Adj u v then p u * p v else 0
  have hsplit : ∀ u v : V,
      g u v = (if σ u < σ v then g u v else 0) + (if σ v < σ u then g v u else 0) := fun u v ↦ by
    rcases lt_trichotomy (σ u) (σ v) with hlt | heq | hgt
    · have hnot : ¬ σ v < σ u := asymm hlt; simp [hlt, hnot]
    · have huv : u = v := σ.injective heq; subst huv; simp [g]
    · have hnot : ¬ σ u < σ v := asymm hgt; simp [hgt, hnot, g, adj_comm, mul_comm]
  calc
    ∑ u : V, ∑ v : V, g u v = ∑ u : V, ∑ v : V,
        ((if σ u < σ v then g u v else 0) + (if σ v < σ u then g v u else 0)) :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hsplit u v
    _ = (∑ u : V, ∑ v : V, if σ u < σ v then g u v else 0) +
          (∑ u : V, ∑ v : V, if σ v < σ u then g v u else 0) := by simp_rw [Finset.sum_add_distrib]
    _ = 0 := by
      rw [Finset.sum_comm (f := fun u v ↦ if σ v < σ u then g v u else 0)]
      exact ZModModule.add_self _

/-- Characteristic-$2$ diagonal quadratic identity:
$\mathbf{p} \cdot L_G(\mathbf{p}) = \mathbf{1} \cdot \mathbf{p}$ for every $\mathbf{p} \in
\mathbb{F}_2^V$. -/
theorem dotProduct_lightsOutMap_self (G : SimpleGraph V) (p : V → ZMod 2) :
    p ⬝ᵥ lightsOutMap G p = 1 ⬝ᵥ p := by
  classical
  rw [lightsOutMap_apply_eq_mulVec G p, neighborhoodMatrix_def G (ZMod 2), Matrix.add_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_adjMatrix_mulVec_self G p, add_zero,
    one_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun v _ ↦ zmod_two_mul_self (p v)

end

section

variable {V : Type*} [Finite V]

/-- **Sutner's All-Ones Theorem** (Sutner, 1989): the all-ones configuration $\mathbf{1}$ is
`(N, ZMod 2)`-winnable on every finite simple graph `G`. -/
theorem isNeighborhoodWinnable_zmod2_one (G : SimpleGraph V) :
    IsNeighborhoodWinnable G (1 : V → ZMod 2) := by
  have : Fintype V := Fintype.ofFinite V
  rw [isNeighborhoodWinnable_zmod2_iff_forall_ker_dotProduct_eq_zero G]; intro l hl
  rw [← dotProduct_lightsOutMap_self G l, LinearMap.mem_ker.mp hl, dotProduct_zero]

end

section

variable {V : Type*} [Fintype V]

/-- Every finite simple graph `G` has exactly $2^{\nu(G)}$ solving patterns for $\mathbf{1}$. -/
@[simp] theorem card_solvingPatterns_one (G : SimpleGraph V) :
    (solvingPatterns G 1).card = 2 ^ lightsOutNullity G :=
  card_solvingPatterns_of_isNeighborhoodWinnable G (isNeighborhoodWinnable_zmod2_one G)

/-- Every null pattern $\boldsymbol{\ell} \in \ker L_G$ satisfies
$\mathbf{1} \cdot \boldsymbol{\ell} = 0$. -/
theorem one_dotProduct_eq_zero_of_mem_ker (G : SimpleGraph V) {l : V → ZMod 2}
    (hl : l ∈ LinearMap.ker (lightsOutMap G)) : 1 ⬝ᵥ l = 0 := by
  rw [← dotProduct_lightsOutMap_self G l, LinearMap.mem_ker.mp hl, dotProduct_zero]

/-- **Even-Weight Null-Pattern Lemma** (Amin–Slater, 1992): every null pattern
$\boldsymbol{\ell} \in \ker L_G$ has even Hamming weight. -/
theorem even_lightsOutWeight_of_mem_ker (G : SimpleGraph V) {l : V → ZMod 2}
    (hl : l ∈ LinearMap.ker (lightsOutMap G)) : Even (lightsOutWeight l) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← one_dotProduct_eq_natCast_lightsOutWeight,
    one_dotProduct_eq_zero_of_mem_ker G hl]

/-- Edge-deletion formula for the Lights Out operator: for every edge $\{u, w\} \in E(G)$,
$L_{G - \{u, w\}}(\mathbf{p}) = L_G(\mathbf{p}) + p_w \mathbf{e}_u + p_u \mathbf{e}_w$. -/
theorem lightsOutMap_deleteEdges_singleton (G : SimpleGraph V) {u w : V} (h : G.Adj u w)
    (p : V → ZMod 2) :
    lightsOutMap (G.deleteEdges {s(u, w)}) p =
      lightsOutMap G p + p w • unitConfig u + p u • unitConfig w := by
  classical
  ext x; simp only [lightsOutMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [neighborhoodMatrix_deleteEdges_singleton G h x, right_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]
    change unitConfig u x * (unitConfig w ⬝ᵥ p) = p w * unitConfig u x
    rw [unitConfig_dotProduct_left, mul_comm]
  · simp_rw [mul_assoc, ← Finset.mul_sum]
    change unitConfig w x * (unitConfig u ⬝ᵥ p) = p u * unitConfig w x
    rw [unitConfig_dotProduct_left, mul_comm]

/-- Single-off lemma: if $L_G(\mathbf{p}) = \mathbf{1} + \mathbf{e}_u$, then $p_u = 0$. -/
theorem apply_eq_zero_of_lightsOutMap_eq_one_add_unitConfig (G : SimpleGraph V) {u : V}
    {p : V → ZMod 2} (hp : lightsOutMap G p = 1 + unitConfig u) : p u = 0 := by
  have hquad := dotProduct_lightsOutMap_self G p
  rw [hp, dotProduct_add, dotProduct_comm p 1, dotProduct_unitConfig_right] at hquad
  exact left_eq_add.mp hquad.symm

/-- Single-off complement lemma: if $L_G(\mathbf{p}) = \overline{\mathbf{e}_u}$, then $p_u = 0$. -/
theorem apply_eq_zero_of_lightsOutMap_eq_complementConfig_unitConfig (G : SimpleGraph V) {u : V}
    {p : V → ZMod 2} (hp : lightsOutMap G p = complementConfig (unitConfig u)) : p u = 0 :=
  apply_eq_zero_of_lightsOutMap_eq_one_add_unitConfig G
    (by rwa [complementConfig_def, add_comm] at hp)

end

end SutnerAndEdgeDeletion

/-! ### 5. Empty, Edgeless, Singleton, Complete Graphs, and Extremal Nullity -/

section SpecialGraphsAndExtremal

section

variable {V : Type*}

private lemma eq_bot_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G = ⊥ := by
  ext u v; simp [Subsingleton.elim u v]

private lemma one_ne_zero_of_nonempty [Nonempty V] : (1 : V → ZMod 2) ≠ 0 := fun h ↦
  let ⟨v⟩ := ‹Nonempty V›; zero_ne_one (congr_fun h v).symm

/-- Every graph on an empty vertex type is `(N, ZMod 2)`-always winnable. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    IsNeighborhoodAlwaysWinnable G (ZMod 2) := fun _ ↦
  ⟨[], by ext v; exact isEmptyElim v⟩

end

section

variable {V : Type*} [Fintype V]

/-- On an empty vertex type, the Lights Out operator is the identity map. -/
theorem lightsOutMap_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    lightsOutMap G = LinearMap.id := by ext p u; exact isEmptyElim u

/-- On an empty vertex type, the Lights Out nullity is `0`. -/
theorem lightsOutNullity_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : lightsOutNullity G = 0 := by
  have h := lightsOutNullity_add_lightsOutRank G; rw [Fintype.card_eq_zero] at h; omega

/-- On an empty vertex type, the Lights Out rank is `0`. -/
theorem lightsOutRank_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : lightsOutRank G = 0 := by
  have h := lightsOutNullity_add_lightsOutRank G; rw [Fintype.card_eq_zero] at h; omega

/-- On the edgeless graph `⊥`, the Lights Out operator is the identity linear map. -/
@[simp] theorem lightsOutMap_bot : lightsOutMap (⊥ : SimpleGraph V) = LinearMap.id := by
  apply LinearMap.ext
  intro p
  ext u
  classical
  rw [lightsOutMap_apply_eq_add_sum_neighborFinset]
  simp

/-- The edgeless graph `⊥` has Lights Out nullity `0`. -/
@[simp] theorem lightsOutNullity_bot : lightsOutNullity (⊥ : SimpleGraph V) = 0 := by
  simp [lightsOutNullity_def]

/-- The edgeless graph `⊥` has Lights Out rank `|V|`. -/
@[simp] theorem lightsOutRank_bot : lightsOutRank (⊥ : SimpleGraph V) = Fintype.card V := by
  rw [lightsOutRank_def, lightsOutMap_bot, LinearMap.range_id, finrank_top, Module.finrank_pi]

end

section

variable {V : Type*} [Finite V]

/-- The edgeless graph `⊥` is `(N, ZMod 2)`-always winnable. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_bot :
    IsNeighborhoodAlwaysWinnable (⊥ : SimpleGraph V) (ZMod 2) := by
  have : Fintype V := Fintype.ofFinite V
  exact (isNeighborhoodAlwaysWinnable_zmod2_iff_lightsOutNullity_eq_zero
    (⊥ : SimpleGraph V)).mpr lightsOutNullity_bot

end

section

variable {V : Type*}

/-- Every simple graph on a singleton vertex type is `(N, ZMod 2)`-always winnable. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_of_unique [Unique V] (G : SimpleGraph V) :
    IsNeighborhoodAlwaysWinnable G (ZMod 2) := by
  rw [eq_bot_of_subsingleton G]; exact isNeighborhoodAlwaysWinnable_zmod2_bot

end

section

variable {V : Type*} [Fintype V]

/-- On the edgeless graph `⊥`, `c` is the unique solving pattern for `c`. -/
@[simp] theorem solvingPatterns_bot (c : V → ZMod 2) :
    solvingPatterns (⊥ : SimpleGraph V) c = {c} := by ext p; simp

/-- Every simple graph on a singleton vertex type has Lights Out nullity `0`. -/
theorem lightsOutNullity_of_unique [Unique V] (G : SimpleGraph V) : lightsOutNullity G = 0 := by
  rw [eq_bot_of_subsingleton G, lightsOutNullity_bot]

/-- Every simple graph on a singleton vertex type has Lights Out rank `1`. -/
theorem lightsOutRank_of_unique [Unique V] (G : SimpleGraph V) : lightsOutRank G = 1 := by
  rw [eq_bot_of_subsingleton G, lightsOutRank_bot, Fintype.card_unique]

/-- On the complete graph `⊤`, $L_{K_V}(\mathbf{p}) = (\mathbf{1} \cdot \mathbf{p})\,\mathbf{1}$. -/
theorem lightsOutMap_top (p : V → ZMod 2) :
    lightsOutMap (⊤ : SimpleGraph V) p = (1 ⬝ᵥ p) • 1 := by
  classical
  ext u
  simp [lightsOutMap_apply, neighborhoodMatrix_top, one_dotProduct]

variable [Nonempty V]

/-- On a nonempty complete graph `⊤`, the image of $L_{K_V}$ is the span of $\mathbf{1}$. -/
theorem range_lightsOutMap_top :
    LinearMap.range (lightsOutMap (⊤ : SimpleGraph V)) =
      Submodule.span (ZMod 2) {(1 : V → ZMod 2)} := by
  ext c; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨1 ⬝ᵥ p, by rw [← hp, lightsOutMap_top]⟩, ?_⟩
  rintro ⟨a, rfl⟩; let ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨a • unitConfig v₀, by
    rw [map_smul, lightsOutMap_top, dotProduct_comm, unitConfig_dotProduct_left, Pi.one_apply,
      one_smul]⟩

/-- A nonempty complete graph `⊤` has Lights Out rank `1`. -/
@[simp] theorem lightsOutRank_top : lightsOutRank (⊤ : SimpleGraph V) = 1 := by
  rw [lightsOutRank_def, range_lightsOutMap_top, finrank_span_singleton one_ne_zero_of_nonempty]

/-- On a nonempty complete graph `⊤`, $\ker L_{K_V} = \{\boldsymbol{\ell} \in \mathbb{F}_2^V :
\mathbf{1} \cdot \boldsymbol{\ell} = 0\}$. -/
theorem mem_ker_lightsOutMap_top_iff (l : V → ZMod 2) :
    l ∈ LinearMap.ker (lightsOutMap (⊤ : SimpleGraph V)) ↔ 1 ⬝ᵥ l = 0 := by
  rw [LinearMap.mem_ker, lightsOutMap_top, smul_eq_zero]
  exact or_iff_left one_ne_zero_of_nonempty

/-- A nonempty complete graph `⊤` has Lights Out nullity $|V| - 1$. -/
@[simp] theorem lightsOutNullity_top :
    lightsOutNullity (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  have h := lightsOutNullity_add_lightsOutRank (⊤ : SimpleGraph V)
  rw [lightsOutRank_top] at h; omega

/-- A nonempty complete graph `⊤` is `(N, ZMod 2)`-always winnable if and only if $|V| = 1$. -/
theorem isNeighborhoodAlwaysWinnable_zmod2_top_iff :
    IsNeighborhoodAlwaysWinnable (⊤ : SimpleGraph V) (ZMod 2) ↔ Fintype.card V = 1 := by
  rw [isNeighborhoodAlwaysWinnable_zmod2_iff_lightsOutNullity_eq_zero, lightsOutNullity_top]
  have hpos : 0 < Fintype.card V := Fintype.card_pos; omega

/-- Every nonempty finite simple graph `G` has Lights Out rank at least `1`. -/
theorem one_le_lightsOutRank (G : SimpleGraph V) : 1 ≤ lightsOutRank G := by
  have hle : Submodule.span (ZMod 2) {(1 : V → ZMod 2)} ≤ LinearMap.range (lightsOutMap G) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((isNeighborhoodWinnable_zmod2_iff_mem_range G 1).mp
        (isNeighborhoodWinnable_zmod2_one G))
  calc
    1 = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {(1 : V → ZMod 2)}) :=
      (finrank_span_singleton one_ne_zero_of_nonempty).symm
    _ ≤ lightsOutRank G := Submodule.finrank_mono hle

/-- **Amin–Clark–Slater Extremal Nullity Bound** (1998): every nonempty finite simple graph `G`
satisfies $\nu(G) \le |V| - 1$. -/
theorem lightsOutNullity_le_card_sub_one (G : SimpleGraph V) :
    lightsOutNullity G ≤ Fintype.card V - 1 := by
  have h := lightsOutNullity_add_lightsOutRank G
  have hr := one_le_lightsOutRank G; omega

/-- **Amin–Clark–Slater Extremal Nullity Characterization** (1998): on a nonempty finite vertex
type, $\nu(G) = |V| - 1$ if and only if $G = \top$. -/
theorem lightsOutNullity_eq_card_sub_one_iff_eq_top (G : SimpleGraph V) :
    lightsOutNullity G = Fintype.card V - 1 ↔ G = ⊤ := by
  refine ⟨fun hn ↦ ?_, fun htop ↦ htop ▸ lightsOutNullity_top⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hsum := lightsOutNullity_add_lightsOutRank G
  have hr : lightsOutRank G = 1 := by omega
  have hspan_le : Submodule.span (ZMod 2) {(1 : V → ZMod 2)} ≤ LinearMap.range (lightsOutMap G) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((isNeighborhoodWinnable_zmod2_iff_mem_range G 1).mp
        (isNeighborhoodWinnable_zmod2_one G))
  have hrange : Submodule.span (ZMod 2) {(1 : V → ZMod 2)} = LinearMap.range (lightsOutMap G) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le
      ((finrank_span_singleton one_ne_zero_of_nonempty).trans hr.symm)
  have hunit : ∀ v : V, lightsOutMap G (unitConfig v) = 1 := fun v ↦ by
    have hmem : lightsOutMap G (unitConfig v) ∈ Submodule.span (ZMod 2) {(1 : V → ZMod 2)} :=
      hrange.symm ▸ LinearMap.mem_range_self (lightsOutMap G) (unitConfig v)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hav : a = 1 := by simpa using congr_fun ha v
    rw [hav, one_smul] at ha; exact ha.symm
  ext u v; simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  by_contra hnot
  have h0 : lightsOutMap G (unitConfig v) u = 0 :=
    lightsOutMap_unitConfig_of_ne_of_not_adj G hne hnot
  have h1 : lightsOutMap G (unitConfig v) u = 1 := by rw [hunit v, Pi.one_apply]
  exact zero_ne_one (h0.symm.trans h1)

end

end SpecialGraphsAndExtremal

end PaperLib.SimpleGraph
