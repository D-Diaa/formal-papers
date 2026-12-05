/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Cubicity, Equicube Representations, and the Chandran–Mathew Bound

This module develops equal-side-length axis-parallel cube representations (`AxisBox.IsCube`,
`IsEquicubeIntersectionGraph`), the $d \ge 0$ box-intersection dimension (`boxIntersectionDim`)
and cubicity (`cubicity`) invariants of simple graphs, zero-dimensional and finite-graph
unit-box characterizations, graph-intersection additivity and coordinate decomposition, and the
Chandran–Mathew upper bound `cubicity G ≤ Nat.clog 2 (Nat.card V) * boxIntersectionDim G` for
every finite nonempty simple graph `G` under standard Lean axioms.

## Main definitions

- `PaperLib.EuclideanSpace.AxisBox.IsCube`: closed $d$-cubes of uniform side length $r \ge 0$.
- `PaperLib.SimpleGraph.IsEquicubeIntersectionGraph`: equicube intersection graphs in
  $\mathbb{R}^d$.
- `PaperLib.SimpleGraph.boxIntersectionDim`: the minimum $d \in \mathbb{N}$ such that `G` is a
  box intersection graph in $\mathbb{R}^d$ (defaulting to `0` if none exists).
- `PaperLib.SimpleGraph.cubicity`: the minimum $d \in \mathbb{N}$ such that `G` is an equicube
  intersection graph in $\mathbb{R}^d$ (defaulting to `0` if none exists).

## Main results

- `PaperLib.SimpleGraph.isBoxIntersectionGraph_zero_iff_eq_top`,
  `PaperLib.SimpleGraph.isEquicubeIntersectionGraph_zero_iff_eq_top`,
  `PaperLib.SimpleGraph.isUnitBoxIntersectionGraph_zero_iff_eq_top`: $0$-dimensional
  characterizations by completeness.
- `PaperLib.SimpleGraph.isEquicubeIntersectionGraph_iff_isUnitBoxIntersectionGraph`,
  `PaperLib.SimpleGraph.cubicity_eq_sInf_isUnitBoxIntersectionGraph`: equivalence between
  equicube and unit-box representations on finite graphs.
- `PaperLib.SimpleGraph.isBoxIntersectionGraph_card`,
  `PaperLib.SimpleGraph.boxIntersectionDim_le_card`,
  `PaperLib.SimpleGraph.boxIntersectionDim_le_iff`,
  `PaperLib.SimpleGraph.IsUnitBoxIntersectionGraph.iInf`,
  `PaperLib.SimpleGraph.IsBoxIntersectionGraph.exists_iInf_isClosedIntervalGraph`: finite
  existence, unit-box additivity under graph intersection, and interval-graph decomposition.
- `PaperLib.SimpleGraph.IsClosedIntervalGraph.isUnitBoxIntersectionGraph_of_card_le_two_pow`,
  `PaperLib.SimpleGraph.IsClosedIntervalGraph.cubicity_le_clog`: cubicity bound
  `cubicity I ≤ Nat.clog 2 (Nat.card V)` for finite nonempty closed-interval graphs.
- `PaperLib.SimpleGraph.isUnitBoxIntersectionGraph_clog_mul_boxIntersectionDim`,
  `PaperLib.SimpleGraph.cubicity_le_clog_mul_boxIntersectionDim`,
  `PaperLib.SimpleGraph.cubicity_le_ceil_logb_mul_boxIntersectionDim`: the Chandran–Mathew
  upper bound.
- `PaperLib.SimpleGraph.boxIntersectionDim_le_cubicity`,
  `PaperLib.SimpleGraph.cubicity_le_card_mul_clog`,
  `PaperLib.SimpleGraph.boxIntersectionDim_eq_zero_iff`,
  `PaperLib.SimpleGraph.cubicity_eq_zero_iff`,
  `PaperLib.SimpleGraph.Embedding.boxIntersectionDim_le`,
  `PaperLib.SimpleGraph.Embedding.cubicity_le`,
  `PaperLib.SimpleGraph.Iso.boxIntersectionDim_eq`,
  `PaperLib.SimpleGraph.Iso.cubicity_eq`,
  `PaperLib.SimpleGraph.boxIntersectionDim_completeBipartiteGraph_one_three`,
  `PaperLib.SimpleGraph.cubicity_completeBipartiteGraph_one_three`: comparison, characterization
  at `0`, monotonicity, isomorphism invariance, and tightness on $K_n$ and $K_{1,3}$.

## References

* F. S. Roberts, *On the boxicity and cubicity of a graph*, in *Recent Progress in Combinatorics*
  (ed. W. T. Tutte), Academic Press, 1969, pp. 301–310.
* L. S. Chandran and K. A. Mathew, *An upper bound for the cubicity of a graph in terms of its
  boxicity*, Discrete Mathematics, 309 (2009), 2571–2574.
* L. S. Chandran, A. Das, and C. D. Shah, *Cubicity, boxicity, and vertex cover*, Discrete
  Mathematics (2008), doi:10.1016/j.disc.2008.06.003.
* R. Diestel, *Graph Theory*, Springer, 2025, doi:10.1007/978-3-662-70107-2.
-/

public section

open scoped Finset

namespace PaperLib.EuclideanSpace

namespace AxisBox

variable {d : ℕ}

/-- An axis-parallel box `B : AxisBox d` is a **closed $d$-cube of side length `r`** (`0 ≤ r`) if
every coordinate interval `[B.lower i, B.upper i]` has length `r`. -/
@[expose] def IsCube (B : AxisBox d) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ i : Fin d, B.upper i - B.lower i = r

lemma isCube_def (B : AxisBox d) (r : ℝ) :
    B.IsCube r ↔ 0 ≤ r ∧ ∀ i : Fin d, B.upper i - B.lower i = r :=
  Iff.rfl

@[grind =] lemma isCube_iff {B : AxisBox d} {r : ℝ} :
    B.IsCube r ↔ 0 ≤ r ∧ ∀ i : Fin d, B.upper i - B.lower i = r :=
  Iff.rfl

/-- Unit boxes are precisely closed $d$-cubes of side length `1`. -/
lemma isUnit_iff_isCube_one {B : AxisBox d} : B.IsUnit ↔ B.IsCube 1 :=
  ⟨fun h ↦ ⟨zero_le_one, h⟩, fun h ↦ h.2⟩

/-- Every unit box is a closed $d$-cube of side length `1`. -/
lemma IsUnit.isCube {B : AxisBox d} (h : B.IsUnit) : B.IsCube 1 :=
  isUnit_iff_isCube_one.mp h

end AxisBox

end PaperLib.EuclideanSpace

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.EuclideanSpace

/-! ### 1. Equicube Intersection Graphs, Boxicity (`d ≥ 0`), and Cubicity -/

section Defs

variable {V : Type*} {d : ℕ}

/-- A simple graph `G` is an **equicube intersection graph** in $\mathbb{R}^d$ if there exist a
common side length `r ≥ 0` and an assignment of closed $d$-cubes of side length `r` to vertices
whose pairwise intersections match adjacency on distinct vertices. -/
@[expose] def IsEquicubeIntersectionGraph (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (r : ℝ) (B : V → AxisBox d), 0 ≤ r ∧ (∀ v : V, (B v).IsCube r) ∧
    ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v))

lemma isEquicubeIntersectionGraph_def (G : SimpleGraph V) (d : ℕ) :
    IsEquicubeIntersectionGraph G d ↔
      ∃ (r : ℝ) (B : V → AxisBox d), 0 ≤ r ∧ (∀ v : V, (B v).IsCube r) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) :=
  Iff.rfl

@[grind =] lemma isEquicubeIntersectionGraph_iff {G : SimpleGraph V} :
    IsEquicubeIntersectionGraph G d ↔
      ∃ (r : ℝ) (B : V → AxisBox d), 0 ≤ r ∧ (∀ v : V, (B v).IsCube r) ∧
        ∀ u v : V, u ≠ v → (G.Adj u v ↔ (B u).Intersects (B v)) :=
  Iff.rfl

/-- Every unit box intersection graph in $\mathbb{R}^d$ is an equicube intersection graph in
$\mathbb{R}^d$ (with side length `1`). -/
theorem IsUnitBoxIntersectionGraph.isEquicubeIntersectionGraph {G : SimpleGraph V}
    (h : IsUnitBoxIntersectionGraph G d) : IsEquicubeIntersectionGraph G d := by
  rcases h with ⟨B, hunit, hadj⟩
  exact ⟨1, B, zero_le_one, fun v ↦ (hunit v).isCube, hadj⟩

/-- Every equicube intersection graph in $\mathbb{R}^d$ is a box intersection graph in
$\mathbb{R}^d$. -/
theorem IsEquicubeIntersectionGraph.isBoxIntersectionGraph {G : SimpleGraph V}
    (h : IsEquicubeIntersectionGraph G d) : IsBoxIntersectionGraph G d := by
  rcases h with ⟨_, B, _, _, hadj⟩
  exact ⟨B, hadj⟩

/-- Pulling back an equicube representation along an induced graph embedding preserves
`IsEquicubeIntersectionGraph`. -/
theorem IsEquicubeIntersectionGraph.of_embedding {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsEquicubeIntersectionGraph G d) (f : H ↪g G) :
    IsEquicubeIntersectionGraph H d := by
  rcases hG with ⟨r, B, hr, hcube, hadj⟩
  exact ⟨r, B ∘ f, hr, fun v ↦ hcube (f v),
    fun u v huv ↦ f.map_adj_iff.symm.trans (hadj (f u) (f v) (f.injective.ne huv))⟩

/-- Induced subgraphs of equicube intersection graphs in $\mathbb{R}^d$ are equicube intersection
graphs in $\mathbb{R}^d$. -/
theorem IsEquicubeIntersectionGraph.induce {G : SimpleGraph V}
    (hG : IsEquicubeIntersectionGraph G d) (s : Set V) :
    IsEquicubeIntersectionGraph (G.induce s) d :=
  hG.of_embedding (_root_.SimpleGraph.Embedding.induce s)

/-- Graph isomorphism invariance of `IsEquicubeIntersectionGraph`. -/
theorem Iso.isEquicubeIntersectionGraph_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsEquicubeIntersectionGraph G d ↔ IsEquicubeIntersectionGraph H d :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Dimension monotonicity of `IsEquicubeIntersectionGraph`: if `d₁ ≤ d₂`, every equicube
intersection graph in $\mathbb{R}^{d_1}$ is an equicube intersection graph in $\mathbb{R}^{d_2}$. -/
theorem IsEquicubeIntersectionGraph.mono_dim {G : SimpleGraph V} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hG : IsEquicubeIntersectionGraph G d₁) : IsEquicubeIntersectionGraph G d₂ := by
  rcases hG with ⟨r, B, hr, hcube, hadj⟩
  let padCube (A : AxisBox d₁) : AxisBox d₂ :=
    { lower := WithLp.toLp 2 (fun i : Fin d₂ ↦ if hi : i.val < d₁ then A.lower ⟨i.val, hi⟩ else 0)
      upper := WithLp.toLp 2 (fun i : Fin d₂ ↦ if hi : i.val < d₁ then A.upper ⟨i.val, hi⟩ else r)
      lower_le_upper := fun i ↦ by
        dsimp only
        split_ifs with hi
        · exact A.lower_le_upper ⟨i.val, hi⟩
        · exact hr }
  refine ⟨r, fun v ↦ padCube (B v), hr, fun v ↦ ⟨hr, fun i ↦ ?_⟩, fun u v huv ↦ ?_⟩
  · dsimp only [padCube]
    split_ifs with hi
    · exact (hcube v).2 ⟨i.val, hi⟩
    · ring
  · rw [hadj u v huv]
    simp only [AxisBox.intersects_iff, padCube]
    constructor
    · intro h i
      split_ifs with hi
      · exact h ⟨i.val, hi⟩
      · exact ⟨hr, hr⟩
    · intro h j
      have hj := h ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩
      simpa [j.isLt] using hj

/-- The **box-intersection dimension** (or $d \ge 0$ **boxicity**) of a simple graph `G`, defined
as the infimum in `ℕ` of dimensions `d` in which `G` is a box intersection graph (defaulting to
`0` if no finite representation exists). -/
@[expose] noncomputable def boxIntersectionDim (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | IsBoxIntersectionGraph G d}

lemma boxIntersectionDim_def (G : SimpleGraph V) :
    boxIntersectionDim G = sInf {d : ℕ | IsBoxIntersectionGraph G d} :=
  rfl

/-- The **cubicity** of a simple graph `G`, defined as the infimum in `ℕ` of dimensions `d` in
which `G` is an equicube intersection graph (defaulting to `0` if no finite representation
exists). -/
@[expose] noncomputable def cubicity (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | IsEquicubeIntersectionGraph G d}

lemma cubicity_def (G : SimpleGraph V) :
    cubicity G = sInf {d : ℕ | IsEquicubeIntersectionGraph G d} :=
  rfl

end Defs

/-! ### 2. Zero-Dimensional Characterization and Equicube–Unit Equivalence -/

section ZeroAndUnit

variable {V : Type*}

/-- A simple graph is a box intersection graph in $\mathbb{R}^0$ if and only if it is complete. -/
theorem isBoxIntersectionGraph_zero_iff_eq_top (G : SimpleGraph V) :
    IsBoxIntersectionGraph G 0 ↔ G = ⊤ := by
  constructor
  · rintro ⟨B, hadj⟩
    ext u v
    constructor
    · intro h
      exact G.ne_of_adj h
    · intro huv
      exact (hadj u v huv).mpr (AxisBox.intersects_iff.mpr fun i ↦ Fin.elim0 i)
  · rintro rfl
    refine ⟨fun _ ↦ default, fun u v huv ↦ ?_⟩
    simp [huv]

/-- A simple graph is an equicube intersection graph in $\mathbb{R}^0$ if and only if it is
complete. -/
theorem isEquicubeIntersectionGraph_zero_iff_eq_top (G : SimpleGraph V) :
    IsEquicubeIntersectionGraph G 0 ↔ G = ⊤ := by
  constructor
  · intro h
    exact (isBoxIntersectionGraph_zero_iff_eq_top G).mp h.isBoxIntersectionGraph
  · rintro rfl
    refine ⟨1, fun _ ↦ default, zero_le_one, fun _ ↦ ⟨zero_le_one, fun i ↦ Fin.elim0 i⟩, ?_⟩
    intro u v huv
    simp [huv]

/-- A simple graph is a unit-box intersection graph in $\mathbb{R}^0$ if and only if it is
complete. -/
theorem isUnitBoxIntersectionGraph_zero_iff_eq_top (G : SimpleGraph V) :
    IsUnitBoxIntersectionGraph G 0 ↔ G = ⊤ := by
  constructor
  · intro h
    exact (isBoxIntersectionGraph_zero_iff_eq_top G).mp h.isBoxIntersectionGraph
  · rintro rfl
    refine ⟨fun _ ↦ default, fun _ i ↦ Fin.elim0 i, fun u v huv ↦ ?_⟩
    simp [huv]

/-- On a finite vertex set, `G` is an equicube intersection graph in $\mathbb{R}^d$ if and only if
`G` is a unit-box intersection graph in $\mathbb{R}^d$. -/
theorem isEquicubeIntersectionGraph_iff_isUnitBoxIntersectionGraph [Finite V]
    {G : SimpleGraph V} {d : ℕ} :
    IsEquicubeIntersectionGraph G d ↔ IsUnitBoxIntersectionGraph G d := by
  refine ⟨fun h ↦ ?_, IsUnitBoxIntersectionGraph.isEquicubeIntersectionGraph⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (isUnitBoxIntersectionGraph_zero_iff_eq_top G).mpr
      ((isEquicubeIntersectionGraph_zero_iff_eq_top G).mp h)
  rcases h with ⟨r, B, hr, hcube, hadj⟩
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hlower : ∀ u v : V, (B u).Intersects (B v) ↔ (B u).lower = (B v).lower := by
      intro u v
      rw [AxisBox.intersects_iff]
      constructor
      · intro h
        ext i
        have hu := (hcube u).2 i
        have hv := (hcube v).2 i
        have hi := h i
        linarith
      · intro h i
        have hli : (B u).lower i = (B v).lower i := congrFun (congrArg WithLp.ofLp h) i
        have hu := (hcube u).2 i
        have hv := (hcube v).2 i
        constructor <;> linarith
    classical
    let S := Set.range (fun v : V ↦ (B v).lower)
    have hS : S.Finite := Set.finite_range _
    let idxEquiv := hS.equivFin
    let code (v : V) : ℕ := (idxEquiv ⟨(B v).lower, v, rfl⟩).val
    have hcode : ∀ u v : V, code u = code v ↔ (B u).lower = (B v).lower := by
      intro u v
      constructor
      · intro h
        have hfin : idxEquiv ⟨(B u).lower, u, rfl⟩ = idxEquiv ⟨(B v).lower, v, rfl⟩ :=
          Fin.ext h
        have hsub := idxEquiv.injective hfin
        exact congrArg Subtype.val hsub
      · intro h
        simp only [code, h]
    let coord0 : Fin d := ⟨0, hd⟩
    let B' (v : V) : AxisBox d :=
      AxisBox.unitOfLower (WithLp.toLp 2 (fun i : Fin d ↦
        if i = coord0 then (2 : ℝ) * (code v : ℝ) else 0))
    refine ⟨B', fun v ↦ AxisBox.isUnit_unitOfLower _, fun u v huv ↦ ?_⟩
    rw [hadj u v huv, hlower u v, (AxisBox.isUnit_unitOfLower _).intersects_iff
      (AxisBox.isUnit_unitOfLower _)]
    constructor
    · intro heq i
      have hce : code u = code v := (hcode u v).mpr heq
      dsimp only [B']
      simp only [AxisBox.unitOfLower_lower, hce, sub_self, abs_zero, zero_le_one]
    · intro h
      have h0 := h coord0
      dsimp only [B'] at h0
      simp only [AxisBox.unitOfLower_lower, ↓reduceIte] at h0
      rw [← hcode u v]
      by_contra hne
      have hnat : (code u : ℝ) - (code v : ℝ) ≤ -1 ∨ 1 ≤ (code u : ℝ) - (code v : ℝ) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left
          have : code u + 1 ≤ code v := hlt
          have : (code u : ℝ) + 1 ≤ (code v : ℝ) := by exact_mod_cast this
          linarith
        · right
          have : code v + 1 ≤ code u := hgt
          have : (code v : ℝ) + 1 ≤ (code u : ℝ) := by exact_mod_cast this
          linarith
      rcases abs_le.mp h0 with ⟨hlo, hhi⟩
      rcases hnat with hle | hge <;> linarith
  · let B' (v : V) : AxisBox d :=
      { lower := WithLp.toLp 2 (fun i ↦ (B v).lower i / r)
        upper := WithLp.toLp 2 (fun i ↦ (B v).upper i / r)
        lower_le_upper := fun i ↦ div_le_div_of_nonneg_right ((B v).lower_le_upper i) hr_pos.le }
    refine ⟨B', fun v i ↦ ?_, fun u v huv ↦ ?_⟩
    · dsimp only [B']
      rw [← sub_div, (hcube v).2 i, div_self hr_pos.ne']
    · rw [hadj u v huv, AxisBox.intersects_iff, AxisBox.intersects_iff]
      refine forall_congr' fun i ↦ ?_
      simp only [B', div_le_div_iff_of_pos_right hr_pos]

/-- On a finite vertex set, `cubicity G` equals the infimum of dimensions in which `G` is a
unit-box intersection graph. -/
theorem cubicity_eq_sInf_isUnitBoxIntersectionGraph [Finite V] (G : SimpleGraph V) :
    cubicity G = sInf {d : ℕ | IsUnitBoxIntersectionGraph G d} := by
  rw [cubicity_def]
  congr 1
  ext d
  exact isEquicubeIntersectionGraph_iff_isUnitBoxIntersectionGraph

end ZeroAndUnit

/-! ### 3. Finite Existence, Coordinate Decomposition, and Graph Intersection -/

section Decomposition

variable {V : Type*}

private lemma iInf_adj_iff {m : ℕ} (H : Fin m → SimpleGraph V) (u v : V) :
    (⨅ j : Fin m, H j).Adj u v ↔ u ≠ v ∧ ∀ j : Fin m, (H j).Adj u v := by
  rw [iInf, SimpleGraph.sInf_adj]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, and_comm]

/-- Every finite graph `G` on `V` is a box intersection graph in dimension `Nat.card V`. -/
theorem isBoxIntersectionGraph_card [Finite V] (G : SimpleGraph V) :
    IsBoxIntersectionGraph G (Nat.card V) := by
  classical
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let B (v : V) : AxisBox (Nat.card V) :=
    { lower := WithLp.toLp 2 (fun j : Fin (Nat.card V) ↦
        let w := e.symm j
        if v = w then 0 else if G.Adj v w then 0 else 1)
      upper := WithLp.toLp 2 (fun j : Fin (Nat.card V) ↦
        let w := e.symm j
        if v = w then 0 else if G.Adj v w then 1 else 1)
      lower_le_upper := fun j ↦ by
        dsimp only
        split_ifs <;> norm_num }
  refine ⟨B, fun u v huv ↦ ?_⟩
  rw [AxisBox.intersects_iff]
  constructor
  · intro hadj j
    dsimp only [B]
    by_cases hju : e.symm j = u
    · simp only [hju, huv.symm, ↓reduceIte, hadj.symm]
      norm_num
    · by_cases hjv : e.symm j = v
      · simp only [hjv, huv, ↓reduceIte, hadj]
        norm_num
      · have huw : u ≠ e.symm j := Ne.symm hju
        have hvw : v ≠ e.symm j := Ne.symm hjv
        simp only [huw, hvw, ↓reduceIte]
        split_ifs <;> norm_num
  · intro h
    have h0 := h (e u)
    simp only [B, Equiv.symm_apply_apply, ↓reduceIte, huv.symm] at h0
    split_ifs at h0 with hadj
    · exact hadj.symm
    · norm_num at h0

/-- For every finite simple graph `G`, `boxIntersectionDim G ≤ Nat.card V`. -/
theorem boxIntersectionDim_le_card [Finite V] (G : SimpleGraph V) :
    boxIntersectionDim G ≤ Nat.card V :=
  Nat.sInf_le (isBoxIntersectionGraph_card G)

/-- Every finite simple graph `G` admits a box representation in dimension `boxIntersectionDim G`.
-/
theorem isBoxIntersectionGraph_boxIntersectionDim [Finite V] (G : SimpleGraph V) :
    IsBoxIntersectionGraph G (boxIntersectionDim G) :=
  Nat.sInf_mem (s := {d : ℕ | IsBoxIntersectionGraph G d})
    ⟨Nat.card V, isBoxIntersectionGraph_card G⟩

/-- On a finite vertex set, `boxIntersectionDim G ≤ d` if and only if `G` is a box intersection
graph in $\mathbb{R}^d$. -/
theorem boxIntersectionDim_le_iff [Finite V] {G : SimpleGraph V} {d : ℕ} :
    boxIntersectionDim G ≤ d ↔ IsBoxIntersectionGraph G d :=
  ⟨fun h ↦ (isBoxIntersectionGraph_boxIntersectionDim G).mono_dim h, fun h ↦ Nat.sInf_le h⟩

/-- If each `H j` (`j : Fin m`) is a unit-box intersection graph in $\mathbb{R}^{d_j}$, then the
edge-intersection graph `⨅ j, H j` is a unit-box intersection graph in
$\mathbb{R}^{\sum_j d_j}$. -/
theorem IsUnitBoxIntersectionGraph.iInf {m : ℕ} {H : Fin m → SimpleGraph V} {d : Fin m → ℕ}
    (hH : ∀ j : Fin m, IsUnitBoxIntersectionGraph (H j) (d j)) :
    IsUnitBoxIntersectionGraph (⨅ j : Fin m, H j) (∑ j : Fin m, d j) := by
  choose B hunit hadj using hH
  let e : Fin (∑ j : Fin m, d j) ≃ Σ j : Fin m, Fin (d j) := finSigmaFinEquiv.symm
  let B' (v : V) : AxisBox (∑ j : Fin m, d j) :=
    { lower := WithLp.toLp 2 (fun idx ↦ (B (e idx).1 v).lower (e idx).2)
      upper := WithLp.toLp 2 (fun idx ↦ (B (e idx).1 v).upper (e idx).2)
      lower_le_upper := fun idx ↦ (B (e idx).1 v).lower_le_upper (e idx).2 }
  refine ⟨B', fun v idx ↦ hunit (e idx).1 v (e idx).2, fun u v huv ↦ ?_⟩
  rw [iInf_adj_iff]
  simp only [AxisBox.intersects_iff]
  constructor
  · rintro ⟨_, h⟩ idx
    exact AxisBox.intersects_iff.mp ((hadj (e idx).1 u v huv).mp (h (e idx).1)) (e idx).2
  · intro h
    refine ⟨huv, fun j ↦ (hadj j u v huv).mpr (AxisBox.intersects_iff.mpr fun i ↦ ?_)⟩
    have hi := h (e.symm ⟨j, i⟩)
    dsimp only [B'] at hi
    rw [e.apply_symm_apply] at hi
    exact hi

/-- Every box intersection graph in $\mathbb{R}^b$ (`1 ≤ b`) is the edge intersection of `b`
closed-interval graphs on the same vertex set. -/
theorem IsBoxIntersectionGraph.exists_iInf_isClosedIntervalGraph {G : SimpleGraph V} {b : ℕ}
    (_hb : 1 ≤ b) (hG : IsBoxIntersectionGraph G b) :
    ∃ I : Fin b → SimpleGraph V, (∀ j : Fin b, IsClosedIntervalGraph (I j)) ∧
      G = ⨅ j : Fin b, I j := by
  rcases hG with ⟨B, hadj⟩
  let I (j : Fin b) : SimpleGraph V :=
    { Adj := fun u v ↦
        u ≠ v ∧ (Set.Icc ((B u).lower j) ((B u).upper j) ∩
          Set.Icc ((B v).lower j) ((B v).upper j)).Nonempty
      symm := ⟨fun _ _ ⟨hne, x, hx⟩ ↦ ⟨hne.symm, x, hx.2, hx.1⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  refine ⟨I, fun j ↦ ⟨fun v ↦ (B v).lower j, fun v ↦ (B v).upper j,
    fun v ↦ (B v).lower_le_upper j, fun u v huv ↦ by simp [I, huv]⟩, ?_⟩
  ext u v
  by_cases huv : u = v
  · subst huv
    exact ⟨fun h ↦ False.elim (G.loopless.irrefl u h),
      fun h ↦ False.elim ((⨅ j, I j).loopless.irrefl u h)⟩
  · rw [iInf_adj_iff, hadj u v huv, AxisBox.intersects_iff]
    simp only [huv, ne_eq, not_false_eq_true, true_and, I]
    refine forall_congr' fun j ↦ ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨max ((B u).lower j) ((B v).lower j),
        ⟨le_max_left _ _, max_le ((B u).lower_le_upper j) h2⟩,
        ⟨le_max_right _ _, max_le h1 ((B v).lower_le_upper j)⟩⟩
    · rintro ⟨x, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      exact ⟨hu1.trans hv2, hv1.trans hu2⟩

end Decomposition

/-! ### 4. Cubicity of Finite Interval Graphs and the Chandran–Mathew Bound -/

section IntervalAndChandranMathew

variable {V : Type*}

private lemma exists_bit_false_true_of_lt :
    ∀ {k x y : ℕ}, x < y → y < 2 ^ k →
      ∃ i : Fin k, Nat.testBit x i.val = false ∧ Nat.testBit y i.val = true
  | 0, _, _, hxy, hy => by omega
  | k + 1, x, y, hxy, hy => by
    have hy2 : y / 2 < 2 ^ k := by
      rw [pow_succ'] at hy
      omega
    by_cases hdiv : x / 2 < y / 2
    · obtain ⟨j, hjx, hjy⟩ := exists_bit_false_true_of_lt hdiv hy2
      exact ⟨j.succ, by simpa [Nat.testBit_succ] using hjx,
        by simpa [Nat.testBit_succ] using hjy⟩
    · have hdiv_eq : x / 2 = y / 2 := by omega
      have hx_mod : x % 2 = 0 := by omega
      have hy_mod : y % 2 = 1 := by omega
      refine ⟨⟨0, Nat.succ_pos k⟩, ?_, ?_⟩
      · simp [Nat.testBit_zero, hx_mod]
      · simp [Nat.testBit_zero, hy_mod]

/-- Every finite nonempty closed-interval graph `I` on `V` with `Nat.card V ≤ 2 ^ k` is a unit-box
intersection graph in $\mathbb{R}^k$. -/
theorem IsClosedIntervalGraph.isUnitBoxIntersectionGraph_of_card_le_two_pow [Finite V] [Nonempty V]
    {I : SimpleGraph V} (hI : IsClosedIntervalGraph I) {k : ℕ} (hk : Nat.card V ≤ 2 ^ k) :
    IsUnitBoxIntersectionGraph I k := by
  let n := Nat.card V
  by_cases hsub : Subsingleton V
  · have htop : I = ⊤ := by
      ext u v
      simp [Subsingleton.elim u v]
    have h0 : IsUnitBoxIntersectionGraph I 0 :=
      (isUnitBoxIntersectionGraph_zero_iff_eq_top I).mpr htop
    exact h0.mono_dim (Nat.zero_le k)
  · obtain ⟨l', r', hle', hadj'⟩ := isClosedIntervalGraph_iff_le.mp hI
    classical
    let instF : Fintype V := Fintype.ofFinite V
    have hcard_eq : Fintype.card V = n := (Nat.card_eq_fintype_card).symm
    let a : ℝ := Finset.univ.inf' Finset.univ_nonempty l'
    let b : ℝ := Finset.univ.sup' Finset.univ_nonempty r'
    let D : ℝ := max 1 (b - a)
    have hD_ge1 : 1 ≤ D := le_max_left _ _
    have hD_pos : 0 < D := by linarith
    have hba_le_D : b - a ≤ D := le_max_right _ _
    let l (v : V) : ℝ := (l' v - a) / D
    let r (v : V) : ℝ := (r' v - a) / D
    have hl_nonneg : ∀ v : V, 0 ≤ l v := fun v ↦
      div_nonneg (sub_nonneg.mpr (Finset.inf'_le l' (Finset.mem_univ v))) hD_pos.le
    have hlr : ∀ v : V, l v ≤ r v := fun v ↦
      div_le_div_of_nonneg_right (sub_le_sub_right (hle' v) a) hD_pos.le
    have hr_le_one : ∀ v : V, r v ≤ 1 := fun v ↦ by
      rw [div_le_one hD_pos]
      have h1 : r' v ≤ b := Finset.le_sup' r' (Finset.mem_univ v)
      linarith
    have hadj_norm : ∀ u v : V, u ≠ v → (I.Adj u v ↔ l u ≤ r v ∧ l v ≤ r u) := by
      intro u v huv
      rw [hadj' u v huv]
      simp only [l, r, div_le_div_iff_of_pos_right hD_pos, sub_le_sub_iff_right]
    let e0 : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hcard_eq)
    let f : Fin n → ℝ := l ∘ e0.symm
    let σ : Equiv.Perm (Fin n) := Tuple.sort f
    let e : V ≃ Fin n := e0.trans σ.symm
    have he_mono : ∀ u v : V, e u ≤ e v → l u ≤ l v := by
      intro u v huv
      have hm : f (σ (e u)) ≤ f (σ (e v)) := (Tuple.monotone_sort f) huv
      simpa [f, e, σ] using hm
    have he_lt_pow : ∀ v : V, (e v).val < 2 ^ k := fun v ↦ (e v).isLt.trans_le hk
    let lowerFun (v : V) (i : Fin k) : ℝ :=
      if Nat.testBit (e v).val i.val then l v else r v - 1
    let B (v : V) : AxisBox k := AxisBox.unitOfLower (WithLp.toLp 2 (lowerFun v))
    refine ⟨B, fun v ↦ AxisBox.isUnit_unitOfLower _, fun u v huv ↦ ?_⟩
    rw [(AxisBox.isUnit_unitOfLower _).intersects_iff (AxisBox.isUnit_unitOfLower _)]
    dsimp only [B]
    simp only [AxisBox.unitOfLower_lower]
    constructor
    · intro hadj i
      obtain ⟨hlu, hlv⟩ := (hadj_norm u v huv).mp hadj
      have hlu0 : 0 ≤ l u := hl_nonneg u
      have hlv0 : 0 ≤ l v := hl_nonneg v
      have hru1 : r u ≤ 1 := hr_le_one u
      have hrv1 : r v ≤ 1 := hr_le_one v
      have hru0 : 0 ≤ r u := hlu0.trans (hlr u)
      have hrv0 : 0 ≤ r v := hlv0.trans (hlr v)
      have hlu1 : l u ≤ 1 := (hlr u).trans hru1
      have hlv1 : l v ≤ 1 := (hlr v).trans hrv1
      dsimp only [lowerFun]
      cases hbu : Nat.testBit (e u).val i.val <;> cases hbv : Nat.testBit (e v).val i.val
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_sub_sub_cancel_right]
        rw [abs_le]
        constructor <;> linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_le]
        constructor <;> linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_le]
        constructor <;> linarith
      · simp only [↓reduceIte]
        rw [abs_le]
        constructor <;> linarith
    · intro h
      by_contra hnadj
      have hsep : r u < l v ∨ r v < l u := by
        have hnot : ¬ (l u ≤ r v ∧ l v ≤ r u) := by rwa [← hadj_norm u v huv]
        rw [not_and_or, not_le, not_le] at hnot
        exact hnot.symm
      wlog hlt : r u < l v generalizing u v
      · exact this v u huv.symm (fun i ↦ by rw [abs_sub_comm]; exact h i)
          (fun hadj_vu ↦ hnadj hadj_vu.symm) hsep.symm (hsep.resolve_left hlt)
      have hlu_lt_lv : l u < l v := (hlr u).trans_lt hlt
      have he_lt : (e u).val < (e v).val := by
        by_contra hge
        have hle_e : e v ≤ e u := Nat.le_of_not_lt hge
        linarith [he_mono v u hle_e]
      obtain ⟨i, hiu, hiv⟩ := exists_bit_false_true_of_lt he_lt (he_lt_pow v)
      have hi := h i
      simp only [lowerFun, hiu, Bool.false_eq_true, ↓reduceIte, hiv] at hi
      rcases abs_le.mp hi with ⟨hlo, _⟩
      linarith

/-- For every finite nonempty closed-interval graph `I` on `V`,
`cubicity I ≤ Nat.clog 2 (Nat.card V)`. -/
theorem IsClosedIntervalGraph.cubicity_le_clog [Finite V] [Nonempty V] {I : SimpleGraph V}
    (hI : IsClosedIntervalGraph I) :
    cubicity I ≤ Nat.clog 2 (Nat.card V) := by
  have hpow : Nat.card V ≤ 2 ^ Nat.clog 2 (Nat.card V) :=
    Nat.le_pow_clog (by decide) (Nat.card V)
  exact Nat.sInf_le
    (hI.isUnitBoxIntersectionGraph_of_card_le_two_pow hpow).isEquicubeIntersectionGraph

/-- **Chandran–Mathew unit-box realization**: every finite nonempty simple graph `G` on `V` is a
unit-box intersection graph in dimension `Nat.clog 2 (Nat.card V) * boxIntersectionDim G`. -/
theorem isUnitBoxIntersectionGraph_clog_mul_boxIntersectionDim [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    IsUnitBoxIntersectionGraph G (Nat.clog 2 (Nat.card V) * boxIntersectionDim G) := by
  set b := boxIntersectionDim G
  set k := Nat.clog 2 (Nat.card V)
  have hG : IsBoxIntersectionGraph G b := isBoxIntersectionGraph_boxIntersectionDim G
  rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
  · have hG0 : IsBoxIntersectionGraph G 0 := by rwa [hb0] at hG
    have htop : G = ⊤ := (isBoxIntersectionGraph_zero_iff_eq_top G).mp hG0
    rw [hb0, mul_zero]
    exact (isUnitBoxIntersectionGraph_zero_iff_eq_top G).mpr htop
  · obtain ⟨I, hI_int, hG_eq⟩ := hG.exists_iInf_isClosedIntervalGraph hb_pos
    have hI_unit : ∀ j : Fin b, IsUnitBoxIntersectionGraph (I j) k :=
      fun j ↦ (hI_int j).isUnitBoxIntersectionGraph_of_card_le_two_pow
        (Nat.le_pow_clog (by decide) (Nat.card V))
    have hsum : (∑ _j : Fin b, k) = k * b := by
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hG_eq, ← hsum]
    exact IsUnitBoxIntersectionGraph.iInf hI_unit

/-- **Chandran–Mathew upper bound**: for every finite nonempty simple graph `G` on `V`,
`cubicity G ≤ Nat.clog 2 (Nat.card V) * boxIntersectionDim G`. -/
theorem cubicity_le_clog_mul_boxIntersectionDim [Finite V] [Nonempty V] (G : SimpleGraph V) :
    cubicity G ≤ Nat.clog 2 (Nat.card V) * boxIntersectionDim G :=
  Nat.sInf_le (isUnitBoxIntersectionGraph_clog_mul_boxIntersectionDim G).isEquicubeIntersectionGraph

private lemma nat_ceil_logb_two_eq_clog {n : ℕ} (hn : 1 ≤ n) :
    Nat.ceil (Real.logb 2 (n : ℝ)) = Nat.clog 2 n := by
  by_cases hn1 : n = 1
  · subst hn1
    simp [Nat.clog_one_right]
  · have hn2 : 2 ≤ n := by omega
    have hm_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn2
    have hlt_pow : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      have hle' : n ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
      have hclog := (Nat.clog_le_iff_le_pow (by decide)).mpr hle'
      omega
    have hle_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have ha0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hb1 : (1 : ℝ) < 2 := by norm_num
    have hlt_logb : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt hb1 ha0, Real.rpow_natCast]
      exact_mod_cast hlt_pow
    have hle_logb : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      rw [Real.logb_le_iff_le_rpow hb1 ha0, Real.rpow_natCast]
      exact_mod_cast hle_pow
    rw [Nat.ceil_eq_iff hm_pos.ne']
    refine ⟨?_, hle_logb⟩
    have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hm_pos, Nat.cast_one]
    linarith

/-- Chandran–Mathew upper bound expressed with `Nat.ceil (Real.logb 2 (Nat.card V))`. -/
theorem cubicity_le_ceil_logb_mul_boxIntersectionDim [Finite V] [Nonempty V] (G : SimpleGraph V) :
    cubicity G ≤ Nat.ceil (Real.logb 2 (Nat.card V)) * boxIntersectionDim G := by
  rw [nat_ceil_logb_two_eq_clog Nat.card_pos]
  exact cubicity_le_clog_mul_boxIntersectionDim G

end IntervalAndChandranMathew

/-! ### 5. Basic Properties, Comparison, Invariance, and Sharpness -/

section Properties

variable {V W : Type*}

/-- Every finite graph `G` admits an equicube (equivalently unit-box) representation in dimension
`cubicity G`. -/
theorem isEquicubeIntersectionGraph_cubicity [Finite V] (G : SimpleGraph V) :
    IsEquicubeIntersectionGraph G (cubicity G) := by
  by_cases hne : Nonempty V
  · exact Nat.sInf_mem (s := {d : ℕ | IsEquicubeIntersectionGraph G d})
      ⟨_, (isUnitBoxIntersectionGraph_clog_mul_boxIntersectionDim G).isEquicubeIntersectionGraph⟩
  · have hempty : IsEmpty V := not_nonempty_iff.mp hne
    have htop : G = ⊤ := by
      ext u v
      exact hempty.elim u
    exact Nat.sInf_mem (s := {d : ℕ | IsEquicubeIntersectionGraph G d})
      ⟨0, (isEquicubeIntersectionGraph_zero_iff_eq_top G).mpr htop⟩

/-- On a finite vertex set, `cubicity G ≤ d` if and only if `G` is an equicube intersection graph
in $\mathbb{R}^d$. -/
theorem cubicity_le_iff_isEquicubeIntersectionGraph [Finite V] {G : SimpleGraph V} {d : ℕ} :
    cubicity G ≤ d ↔ IsEquicubeIntersectionGraph G d :=
  ⟨fun h ↦ (isEquicubeIntersectionGraph_cubicity G).mono_dim h, fun h ↦ Nat.sInf_le h⟩

/-- On a finite vertex set, `cubicity G ≤ d` if and only if `G` is a unit-box intersection graph
in $\mathbb{R}^d$. -/
theorem cubicity_le_iff_isUnitBoxIntersectionGraph [Finite V] {G : SimpleGraph V} {d : ℕ} :
    cubicity G ≤ d ↔ IsUnitBoxIntersectionGraph G d := by
  rw [cubicity_le_iff_isEquicubeIntersectionGraph,
    isEquicubeIntersectionGraph_iff_isUnitBoxIntersectionGraph]

/-- For every finite simple graph `G`, `boxIntersectionDim G ≤ cubicity G`. -/
theorem boxIntersectionDim_le_cubicity [Finite V] (G : SimpleGraph V) :
    boxIntersectionDim G ≤ cubicity G :=
  boxIntersectionDim_le_iff.mpr (isEquicubeIntersectionGraph_cubicity G).isBoxIntersectionGraph

/-- For every finite simple graph `G` on `V`,
`cubicity G ≤ Nat.card V * Nat.clog 2 (max 1 (Nat.card V))`. -/
theorem cubicity_le_card_mul_clog [Finite V] (G : SimpleGraph V) :
    cubicity G ≤ Nat.card V * Nat.clog 2 (max 1 (Nat.card V)) := by
  by_cases hne : Nonempty V
  · have hmax : max 1 (Nat.card V) = Nat.card V := max_eq_right Nat.card_pos
    rw [hmax]
    calc cubicity G
        ≤ Nat.clog 2 (Nat.card V) * boxIntersectionDim G :=
          cubicity_le_clog_mul_boxIntersectionDim G
      _ ≤ Nat.clog 2 (Nat.card V) * Nat.card V :=
          Nat.mul_le_mul_left _ (boxIntersectionDim_le_card G)
      _ = Nat.card V * Nat.clog 2 (Nat.card V) := mul_comm _ _
  · have hempty : IsEmpty V := not_nonempty_iff.mp hne
    have htop : G = ⊤ := by
      ext u v
      exact hempty.elim u
    have h0 : cubicity G ≤ 0 :=
      cubicity_le_iff_isEquicubeIntersectionGraph.mpr
        ((isEquicubeIntersectionGraph_zero_iff_eq_top G).mpr htop)
    exact h0.trans (Nat.zero_le _)

/-- On a finite vertex set, `boxIntersectionDim G = 0` if and only if `G` is complete. -/
theorem boxIntersectionDim_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    boxIntersectionDim G = 0 ↔ G = ⊤ := by
  rw [← Nat.le_zero, boxIntersectionDim_le_iff, isBoxIntersectionGraph_zero_iff_eq_top]

/-- On a finite vertex set, `cubicity G = 0` if and only if `G` is complete. -/
theorem cubicity_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    cubicity G = 0 ↔ G = ⊤ := by
  rw [← Nat.le_zero, cubicity_le_iff_isEquicubeIntersectionGraph,
    isEquicubeIntersectionGraph_zero_iff_eq_top]

/-- Every finite complete graph has `boxIntersectionDim (⊤ : SimpleGraph V) = 0`. -/
theorem boxIntersectionDim_top [Finite V] :
    boxIntersectionDim (⊤ : SimpleGraph V) = 0 :=
  (boxIntersectionDim_eq_zero_iff (⊤ : SimpleGraph V)).mpr rfl

/-- Every finite complete graph has `cubicity (⊤ : SimpleGraph V) = 0`. -/
theorem cubicity_top [Finite V] :
    cubicity (⊤ : SimpleGraph V) = 0 :=
  (cubicity_eq_zero_iff (⊤ : SimpleGraph V)).mpr rfl

/-- Box-intersection dimension is monotone under induced graph embeddings `f : G ↪g H` into a
finite host graph `H`. -/
theorem Embedding.boxIntersectionDim_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : boxIntersectionDim G ≤ boxIntersectionDim H :=
  Nat.sInf_le ((isBoxIntersectionGraph_boxIntersectionDim H).of_embedding f)

/-- Cubicity is monotone under induced graph embeddings `f : G ↪g H` into a finite host graph `H`.
-/
theorem Embedding.cubicity_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : cubicity G ≤ cubicity H :=
  Nat.sInf_le ((isEquicubeIntersectionGraph_cubicity H).of_embedding f)

/-- Graph isomorphisms preserve `boxIntersectionDim` unconditionally. -/
theorem Iso.boxIntersectionDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    boxIntersectionDim G = boxIntersectionDim H := by
  have hset : {d : ℕ | IsBoxIntersectionGraph G d} = {d : ℕ | IsBoxIntersectionGraph H d} := by
    ext d
    exact Iso.isBoxIntersectionGraph_iff e
  rw [boxIntersectionDim_def, boxIntersectionDim_def, hset]

/-- Graph isomorphisms preserve `cubicity` unconditionally. -/
theorem Iso.cubicity_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cubicity G = cubicity H := by
  have hset : {d : ℕ | IsEquicubeIntersectionGraph G d} =
      {d : ℕ | IsEquicubeIntersectionGraph H d} := by
    ext d
    exact Iso.isEquicubeIntersectionGraph_iff e
  rw [cubicity_def, cubicity_def, hset]

/-- Tightness of the Chandran–Mathew bound on complete graphs `completeGraph (Fin n)`:
`cubicity (completeGraph (Fin n)) = Nat.clog 2 n * boxIntersectionDim (completeGraph (Fin n))`. -/
theorem cubicity_completeGraph_eq (n : ℕ) :
    cubicity (completeGraph (Fin n)) =
      Nat.clog 2 n * boxIntersectionDim (completeGraph (Fin n)) := by
  change cubicity (⊤ : SimpleGraph (Fin n)) =
    Nat.clog 2 n * boxIntersectionDim (⊤ : SimpleGraph (Fin n))
  rw [cubicity_top, boxIntersectionDim_top, mul_zero]

/-- The $4$-vertex claw $K_{1,3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`) has
`boxIntersectionDim` equal to `1`. -/
theorem boxIntersectionDim_completeBipartiteGraph_one_three :
    boxIntersectionDim (completeBipartiteGraph (Fin 1) (Fin 3)) = 1 := by
  let K13 := completeBipartiteGraph (Fin 1) (Fin 3)
  have hne_top : K13 ≠ ⊤ := by
    intro h
    have hadj : K13.Adj (Sum.inr 0) (Sum.inr 1) := by
      rw [h]
      simp
    simp [K13, completeBipartiteGraph_adj] at hadj
  have hpos : 1 ≤ boxIntersectionDim K13 := by
    by_contra h0
    have heq : boxIntersectionDim K13 = 0 := by omega
    exact hne_top ((boxIntersectionDim_eq_zero_iff K13).mp heq)
  have hint : IsClosedIntervalGraph K13 := by
    let l : Fin 1 ⊕ Fin 3 → ℝ
      | .inl _ => -1
      | .inr j => (j : ℝ) - 1
    let r : Fin 1 ⊕ Fin 3 → ℝ
      | .inl _ => 1
      | .inr j => (j : ℝ) - 1
    refine isClosedIntervalGraph_iff_le.mpr ⟨l, r, fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · rcases v with a | a <;> simp [l, r]
    · rcases u with a | a <;> rcases v with b | b
      · fin_cases a; fin_cases b; exact absurd rfl huv
      · fin_cases a; fin_cases b <;> dsimp [l, r] <;> simp [K13, completeBipartiteGraph_adj];
          norm_num
      · fin_cases a <;> fin_cases b <;> dsimp [l, r] <;> simp [K13, completeBipartiteGraph_adj];
          norm_num
      · fin_cases a <;> fin_cases b <;> dsimp [l, r] <;>
          simp [K13, completeBipartiteGraph_adj] at huv ⊢
  have hle : boxIntersectionDim K13 ≤ 1 :=
    boxIntersectionDim_le_iff.mpr (isClosedIntervalGraph_iff_isBoxIntersectionGraph_one.mp hint)
  exact le_antisymm hle hpos

private lemma not_isUnitBoxIntersectionGraph_one_completeBipartiteGraph_one_three :
    ¬ IsUnitBoxIntersectionGraph (completeBipartiteGraph (Fin 1) (Fin 3)) 1 := by
  rintro ⟨B, hunit, hadj⟩
  let c : ℝ := (B (Sum.inl 0)).lower 0
  let a (j : Fin 3) : ℝ := (B (Sum.inr j)).lower 0
  have hcenter : ∀ j : Fin 3, |a j - c| ≤ 1 := fun j ↦ by
    have h1 : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (Sum.inl 0) (Sum.inr j) := by
      simp [completeBipartiteGraph_adj]
    have h2 := ((hunit (Sum.inl 0)).intersects_iff (hunit (Sum.inr j))).mp
      ((hadj _ _ (by simp)).mp h1) 0
    simpa [c, a, abs_sub_comm] using h2
  have hleaf : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → 1 < |a j₁ - a j₂| := fun j₁ j₂ hne ↦ by
    have h1 : ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (Sum.inr j₁) (Sum.inr j₂) := by
      simp [completeBipartiteGraph_adj]
    have h2 : ¬ (B (Sum.inr j₁)).Intersects (B (Sum.inr j₂)) := by
      rwa [← hadj _ _ (by simp [hne])]
    rw [(hunit (Sum.inr j₁)).intersects_iff (hunit (Sum.inr j₂))] at h2
    push Not at h2
    rcases h2 with ⟨i, hi⟩
    fin_cases i
    exact hi
  have close_pair : ∀ {x y : ℝ}, |x - c| ≤ 1 → |y - c| ≤ 1 →
      ((x ≤ c ∧ y ≤ c) ∨ (c ≤ x ∧ c ≤ y)) → |x - y| ≤ 1 := by
    intro x y hx hy hsame
    rcases abs_le.mp hx with ⟨hx1, hx2⟩
    rcases abs_le.mp hy with ⟨hy1, hy2⟩
    rw [abs_le]
    rcases hsame with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;> constructor <;> linarith
  have hc0 := hcenter 0
  have hc1 := hcenter 1
  have hc2 := hcenter 2
  have hl01 := hleaf 0 1 (by decide)
  have hl02 := hleaf 0 2 (by decide)
  have hl12 := hleaf 1 2 (by decide)
  by_cases h0 : a 0 ≤ c <;> by_cases h1 : a 1 ≤ c <;> by_cases h2 : a 2 ≤ c
  · exact absurd (close_pair hc0 hc1 (Or.inl ⟨h0, h1⟩)) (not_le_of_gt hl01)
  · exact absurd (close_pair hc0 hc1 (Or.inl ⟨h0, h1⟩)) (not_le_of_gt hl01)
  · exact absurd (close_pair hc0 hc2 (Or.inl ⟨h0, h2⟩)) (not_le_of_gt hl02)
  · exact absurd (close_pair hc1 hc2 (Or.inr ⟨le_of_not_ge h1, le_of_not_ge h2⟩))
      (not_le_of_gt hl12)
  · exact absurd (close_pair hc1 hc2 (Or.inl ⟨h1, h2⟩)) (not_le_of_gt hl12)
  · exact absurd (close_pair hc0 hc2 (Or.inr ⟨le_of_not_ge h0, le_of_not_ge h2⟩))
      (not_le_of_gt hl02)
  · exact absurd (close_pair hc0 hc1 (Or.inr ⟨le_of_not_ge h0, le_of_not_ge h1⟩))
      (not_le_of_gt hl01)
  · exact absurd (close_pair hc0 hc1 (Or.inr ⟨le_of_not_ge h0, le_of_not_ge h1⟩))
      (not_le_of_gt hl01)

/-- The $4$-vertex claw $K_{1,3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`) has `cubicity` equal
to `2`. -/
theorem cubicity_completeBipartiteGraph_one_three :
    cubicity (completeBipartiteGraph (Fin 1) (Fin 3)) = 2 := by
  let K13 := completeBipartiteGraph (Fin 1) (Fin 3)
  have hup : cubicity K13 ≤ 2 := by
    have hcm := cubicity_le_clog_mul_boxIntersectionDim K13
    have hcard : Nat.card (Fin 1 ⊕ Fin 3) = 4 := by simp
    have hclog : Nat.clog 2 4 = 2 := by decide
    rw [hcard, hclog, boxIntersectionDim_completeBipartiteGraph_one_three, mul_one] at hcm
    exact hcm
  have hnot1 : ¬ cubicity K13 ≤ 1 := by
    rw [cubicity_le_iff_isUnitBoxIntersectionGraph]
    exact not_isUnitBoxIntersectionGraph_one_completeBipartiteGraph_one_three
  change cubicity K13 = 2
  omega

/-- Tightness of the Chandran–Mathew bound on the $4$-vertex claw $K_{1,3}$:
`cubicity K13 = Nat.clog 2 (Nat.card (Fin 1 ⊕ Fin 3)) * boxIntersectionDim K13`. -/
theorem cubicity_completeBipartiteGraph_one_three_eq :
    cubicity (completeBipartiteGraph (Fin 1) (Fin 3)) =
      Nat.clog 2 (Nat.card (Fin 1 ⊕ Fin 3)) *
        boxIntersectionDim (completeBipartiteGraph (Fin 1) (Fin 3)) := by
  rw [cubicity_completeBipartiteGraph_one_three,
    boxIntersectionDim_completeBipartiteGraph_one_three]
  have hcard : Nat.card (Fin 1 ⊕ Fin 3) = 4 := by simp
  rw [hcard]
  decide

end Properties

end PaperLib.SimpleGraph
