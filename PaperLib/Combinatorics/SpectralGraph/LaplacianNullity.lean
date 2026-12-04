/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Laplacian Nullity over Characteristic-Zero Fields and Component-Indicator Bases

This module transfers the classical real graph-Laplacian nullity theorem to any field `F` of
characteristic zero via scalar-extension invariance of matrix rank and constructs the explicit
connected-component indicator basis of `LinearMap.ker (G.lapMatrix F).mulVecLin`:

1. **Scalar-extension invariance of rank and kernel dimension**:
   `PaperLib.Matrix.rank_map_rat` and `PaperLib.Matrix.finrank_ker_mulVecLin_map` /
   `PaperLib.Matrix.finrank_ker_mulVecLin_map_rat` combine `Matrix.rank_map`
   (`TauCeti.LinearAlgebra.Matrix.Rank`) with `LinearMap.finrank_range_add_finrank_ker`,
   alongside `PaperLib.Matrix.ker_mulVecLin_neg`.
2. **Characteristic-zero Laplacian nullity**: `PaperLib.SimpleGraph.lapMatrix_eq_map_rat`
   identifies `G.lapMatrix F` as the entrywise image of `G.lapMatrix ℚ`; bridging `ℚ → ℝ` and
   `ℚ → F` via `Matrix.toLin'_apply'` yields
   `PaperLib.SimpleGraph.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix`,
   `PaperLib.SimpleGraph.card_connectedComponent_eq_finrank_ker_adjMatrix_sub_degMatrix`, and
   `PaperLib.SimpleGraph.rank_lapMatrix`.
3. **Component-indicator basis**: `PaperLib.SimpleGraph.connectedComponentIndicator` satisfies
   `PaperLib.SimpleGraph.lapMatrix_mulVec_connectedComponentIndicator` over any `[NonAssocRing F]`
   (hence any `[Ring F]`),
   `PaperLib.SimpleGraph.connectedComponentIndicator_mem_ker_mulVecLin_lapMatrix` and
   `PaperLib.SimpleGraph.linearIndependent_connectedComponentIndicator_ker` over any
   `[CommRing F]`, and assembles into `PaperLib.SimpleGraph.lapMatrixKerBasis`
   (`Module.Basis G.ConnectedComponent F ...`) over any `[Field F] [CharZero F]`, giving
   `PaperLib.SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable_of_charZero`.
4. **Sharpness witness**:
   `PaperLib.SimpleGraph.exists_field_ringChar_ne_two_card_connectedComponent_ne_finrank_ker`
   (backed by private `K₃ = ⊤ : SimpleGraph (Fin 3)` witnesses over `ℚ` and `ZMod 3`, where
   `ringChar (ZMod 3) = 3 ≠ 2` yet nullity is `2 ≠ 1`).

## Main declarations

- **Matrix rank and kernel invariance (`PaperLib.Matrix`)**: `PaperLib.Matrix.rank_map_rat`,
  `PaperLib.Matrix.finrank_ker_mulVecLin_map`,
  `PaperLib.Matrix.finrank_ker_mulVecLin_map_rat`, `PaperLib.Matrix.ker_mulVecLin_neg`.
- **Characteristic-zero Laplacian nullity (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.lapMatrix_eq_map_rat`,
  `PaperLib.SimpleGraph.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix`,
  `PaperLib.SimpleGraph.card_connectedComponent_eq_finrank_ker_adjMatrix_sub_degMatrix`,
  `PaperLib.SimpleGraph.rank_lapMatrix`.
- **Component-indicator vectors and kernel basis (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.connectedComponentIndicator`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_def`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_apply`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_apply_eq`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_apply_ne`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_apply_self`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_apply_of_adj`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_apply_of_reachable`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_ne_zero`,
  `PaperLib.SimpleGraph.sum_connectedComponentIndicator_apply`,
  `PaperLib.SimpleGraph.sum_connectedComponentIndicator`,
  `PaperLib.SimpleGraph.lapMatrix_mulVec_connectedComponentIndicator`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_mem_ker_mulVecLin_lapMatrix`,
  `PaperLib.SimpleGraph.connectedComponentIndicator_mem_ker_mulVecLin_adjMatrix_sub_degMatrix`,
  `PaperLib.SimpleGraph.linearIndependent_connectedComponentIndicator`,
  `PaperLib.SimpleGraph.linearIndependent_connectedComponentIndicator_ker`,
  `PaperLib.SimpleGraph.lapMatrixKerBasis`, `PaperLib.SimpleGraph.lapMatrixKerBasis_def`,
  `PaperLib.SimpleGraph.lapMatrixKerBasis_apply`,
  `PaperLib.SimpleGraph.coe_lapMatrixKerBasis_apply`,
  `PaperLib.SimpleGraph.lapMatrixKerBasis_repr_apply`,
  `PaperLib.SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable_of_charZero`.
- **Sharpness result (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.exists_field_ringChar_ne_two_card_connectedComponent_ne_finrank_ker`.
-/

public section

open scoped Matrix

/-! ### 1. Rational-Matrix Rank and Kernel-Dimension Invariance -/

namespace PaperLib.Matrix

open _root_.Matrix

/-- Extending scalars from `ℚ` to any characteristic-zero field `F` via `algebraMap ℚ F`
preserves matrix rank. -/
theorem rank_map_rat {F m n : Type*} [Field F] [CharZero F] [Finite m] [Fintype n]
    (A : _root_.Matrix m n ℚ) : (A.map (algebraMap ℚ F)).rank = A.rank :=
  A.rank_map (algebraMap ℚ F)

/-- Applying any field homomorphism `φ : K →+* L` entrywise preserves the dimension of the right
kernel `LinearMap.ker A.mulVecLin`. -/
theorem finrank_ker_mulVecLin_map {K L m n : Type*} [Field K] [Field L] [Finite m] [Fintype n]
    (A : _root_.Matrix m n K) (φ : K →+* L) :
    Module.finrank L (LinearMap.ker (A.map φ).mulVecLin) =
      Module.finrank K (LinearMap.ker A.mulVecLin) := by
  have hK := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hL := LinearMap.finrank_range_add_finrank_ker (A.map φ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hK hL
  have hrank : Module.finrank L (LinearMap.range (A.map φ).mulVecLin) =
      Module.finrank K (LinearMap.range A.mulVecLin) := by
    simpa only [_root_.Matrix.rank] using A.rank_map φ
  omega

/-- Extending scalars from `ℚ` to any characteristic-zero field `F` via `algebraMap ℚ F`
preserves the dimension of the right kernel `LinearMap.ker A.mulVecLin` of a square rational
matrix. -/
theorem finrank_ker_mulVecLin_map_rat {F V : Type*} [Field F] [CharZero F] [Fintype V]
    (A : _root_.Matrix V V ℚ) :
    Module.finrank F (LinearMap.ker (A.map (algebraMap ℚ F)).mulVecLin) =
      Module.finrank ℚ (LinearMap.ker A.mulVecLin) :=
  finrank_ker_mulVecLin_map A (algebraMap ℚ F)

/-- Negating a matrix over a commutative ring preserves the right kernel
`LinearMap.ker A.mulVecLin`. -/
theorem ker_mulVecLin_neg {m n R : Type*} [CommRing R] [Fintype n] (A : _root_.Matrix m n R) :
    LinearMap.ker (-A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext x
  simp [LinearMap.mem_ker]

end PaperLib.Matrix

/-! ### 2. Characteristic-Zero Laplacian Nullity -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section LaplacianNullity

/-- Over any ring `F` equipped with a `ℚ`-algebra structure (in particular any characteristic-zero
field), the graph Laplacian `G.lapMatrix F` is the entrywise image of `G.lapMatrix ℚ` under
`algebraMap ℚ F`. -/
theorem lapMatrix_eq_map_rat {V F : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] [Ring F] [Algebra ℚ F] :
    G.lapMatrix F = (G.lapMatrix ℚ).map (algebraMap ℚ F) := by
  ext i j
  simp only [lapMatrix, _root_.Matrix.map_apply, _root_.Matrix.sub_apply, degMatrix,
    _root_.Matrix.diagonal_apply, adjMatrix_apply, map_sub]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- For any finite simple graph `G` and any field `F` of characteristic zero, the number of
connected components of `G` equals the dimension of `LinearMap.ker (G.lapMatrix F).mulVecLin`. -/
theorem card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix {V F : Type*}
    [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    [Field F] [CharZero F] :
    Fintype.card G.ConnectedComponent =
      Module.finrank F (LinearMap.ker (G.lapMatrix F).mulVecLin) := by
  calc
    Fintype.card G.ConnectedComponent
        = Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).toLin') :=
            G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix
    _ = Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).mulVecLin) := by
            rw [_root_.Matrix.toLin'_apply']
    _ = Module.finrank ℝ (LinearMap.ker ((G.lapMatrix ℚ).map (algebraMap ℚ ℝ)).mulVecLin) := by
            rw [← lapMatrix_eq_map_rat (F := ℝ) G]
    _ = Module.finrank ℚ (LinearMap.ker (G.lapMatrix ℚ).mulVecLin) :=
            PaperLib.Matrix.finrank_ker_mulVecLin_map_rat (G.lapMatrix ℚ)
    _ = Module.finrank F (LinearMap.ker ((G.lapMatrix ℚ).map (algebraMap ℚ F)).mulVecLin) :=
            (PaperLib.Matrix.finrank_ker_mulVecLin_map_rat (G.lapMatrix ℚ)).symm
    _ = Module.finrank F (LinearMap.ker (G.lapMatrix F).mulVecLin) := by
            rw [← lapMatrix_eq_map_rat (F := F) G]

/-- For any finite simple graph `G` and any field `F` of characteristic zero, the number of
connected components of `G` equals the dimension of
`LinearMap.ker (G.adjMatrix F - G.degMatrix F).mulVecLin`. -/
theorem card_connectedComponent_eq_finrank_ker_adjMatrix_sub_degMatrix {V F : Type*}
    [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    [Field F] [CharZero F] :
    Fintype.card G.ConnectedComponent =
      Module.finrank F (LinearMap.ker (G.adjMatrix F - G.degMatrix F).mulVecLin) := by
  have hneg : G.adjMatrix F - G.degMatrix F = -(G.lapMatrix F) := by
    rw [lapMatrix, neg_sub]
  rw [hneg, PaperLib.Matrix.ker_mulVecLin_neg]
  exact card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix G

/-- Over any field `F` of characteristic zero, the rank of `G.lapMatrix F` plus the number of
connected components of `G` equals the number of vertices. -/
theorem rank_lapMatrix {V F : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] [Field F] [CharZero F] :
    (G.lapMatrix F).rank + Fintype.card G.ConnectedComponent = Fintype.card V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix F).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card,
    ← card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix G] at hrn
  exact hrn

end LaplacianNullity

/-! ### 3. Component-Indicator Vectors and Explicit Kernel Basis -/

section Indicator

variable {V F : Type*}

/-- The indicator vector on `V` with values in `F` of a connected component `c` of `G`:
`1` on vertices belonging to `c` and `0` elsewhere. -/
noncomputable def connectedComponentIndicator [Zero F] [One F] (G : _root_.SimpleGraph V)
    (c : G.ConnectedComponent) : V → F :=
  let _ := Classical.decEq G.ConnectedComponent
  fun i ↦ if G.connectedComponentMk i = c then 1 else 0

/-- Definitional formula for `PaperLib.SimpleGraph.connectedComponentIndicator` relative to an
arbitrary `DecidableEq G.ConnectedComponent` instance. -/
theorem connectedComponentIndicator_def [Zero F] [One F] (G : _root_.SimpleGraph V)
    [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) :
    (connectedComponentIndicator G c : V → F) =
      fun i ↦ if G.connectedComponentMk i = c then 1 else 0 := by
  ext i
  dsimp [connectedComponentIndicator]
  split_ifs <;> rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.connectedComponentIndicator`. -/
theorem connectedComponentIndicator_apply [Zero F] [One F] (G : _root_.SimpleGraph V)
    [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) (i : V) :
    (connectedComponentIndicator G c : V → F) i =
      if G.connectedComponentMk i = c then 1 else 0 := by
  rw [connectedComponentIndicator_def]

/-- Evaluating a component indicator at a vertex belonging to that component yields `1`. -/
@[simp]
theorem connectedComponentIndicator_apply_eq [Zero F] [One F] {G : _root_.SimpleGraph V}
    {c : G.ConnectedComponent} {i : V} (h : G.connectedComponentMk i = c) :
    (connectedComponentIndicator G c : V → F) i = 1 := by
  classical
  simp [connectedComponentIndicator_apply, h]

/-- Evaluating a component indicator at a vertex outside that component yields `0`. -/
@[simp]
theorem connectedComponentIndicator_apply_ne [Zero F] [One F] {G : _root_.SimpleGraph V}
    {c : G.ConnectedComponent} {i : V} (h : G.connectedComponentMk i ≠ c) :
    (connectedComponentIndicator G c : V → F) i = 0 := by
  classical
  simp [connectedComponentIndicator_apply, h]

/-- Evaluating the indicator of `G.connectedComponentMk i` at `i` gives `1`. -/
theorem connectedComponentIndicator_apply_self [Zero F] [One F] (G : _root_.SimpleGraph V)
    (i : V) :
    (connectedComponentIndicator G (G.connectedComponentMk i) : V → F) i = 1 :=
  connectedComponentIndicator_apply_eq rfl

/-- A component indicator takes equal values on adjacent vertices. -/
theorem connectedComponentIndicator_apply_of_adj [Zero F] [One F] (G : _root_.SimpleGraph V)
    (c : G.ConnectedComponent) {i j : V} (hij : G.Adj i j) :
    (connectedComponentIndicator G c : V → F) i = connectedComponentIndicator G c j := by
  classical
  rw [connectedComponentIndicator_apply, connectedComponentIndicator_apply,
    ConnectedComponent.connectedComponentMk_eq_of_adj hij]

/-- A component indicator takes equal values on mutually reachable vertices. -/
theorem connectedComponentIndicator_apply_of_reachable [Zero F] [One F] (G : _root_.SimpleGraph V)
    (c : G.ConnectedComponent) {i j : V} (hij : G.Reachable i j) :
    (connectedComponentIndicator G c : V → F) i = connectedComponentIndicator G c j := by
  classical
  rw [connectedComponentIndicator_apply, connectedComponentIndicator_apply,
    ConnectedComponent.sound hij]

/-- Whenever `1 ≠ 0` in `F`, every component indicator is nonzero. -/
theorem connectedComponentIndicator_ne_zero [Zero F] [One F] [NeZero (1 : F)]
    (G : _root_.SimpleGraph V) (c : G.ConnectedComponent) :
    (connectedComponentIndicator G c : V → F) ≠ 0 := by
  obtain ⟨i, hi⟩ := c.exists_rep
  intro hzero
  have h1 : (connectedComponentIndicator G c : V → F) i = 0 := by
    rw [hzero, Pi.zero_apply]
  rw [connectedComponentIndicator_apply_eq hi] at h1
  exact NeZero.ne (1 : F) h1

/-- Summing all component indicators at any vertex `i` yields `1`. -/
theorem sum_connectedComponentIndicator_apply [AddCommMonoid F] [One F]
    (G : _root_.SimpleGraph V) [Fintype G.ConnectedComponent] (i : V) :
    ∑ c : G.ConnectedComponent, (connectedComponentIndicator G c : V → F) i = 1 := by
  classical
  rw [Finset.sum_eq_single (G.connectedComponentMk i)]
  · exact connectedComponentIndicator_apply_self G i
  · intro c _ hc
    exact connectedComponentIndicator_apply_ne hc.symm
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- The sum of all component indicators equals the constant `1` vector. -/
theorem sum_connectedComponentIndicator [AddCommMonoid F] [One F]
    (G : _root_.SimpleGraph V) [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, (connectedComponentIndicator G c : V → F) = 1 := by
  ext i
  rw [Finset.sum_apply, Pi.one_apply, sum_connectedComponentIndicator_apply G i]

/-- Over any (not necessarily commutative or associative) ring `F`, every component-indicator
vector is annihilated by `G.lapMatrix F`. -/
theorem lapMatrix_mulVec_connectedComponentIndicator [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] [NonAssocRing F] (c : G.ConnectedComponent) :
    G.lapMatrix F *ᵥ connectedComponentIndicator G c = 0 := by
  ext v
  rw [G.lapMatrix_mulVec_apply', Pi.zero_apply]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  rw [connectedComponentIndicator_apply_of_adj G c hadj, sub_self]

/-- Over any commutative ring `F`, every component-indicator vector lies in
`LinearMap.ker (G.lapMatrix F).mulVecLin`. -/
theorem connectedComponentIndicator_mem_ker_mulVecLin_lapMatrix [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] [CommRing F] (c : G.ConnectedComponent) :
    (connectedComponentIndicator G c : V → F) ∈ LinearMap.ker (G.lapMatrix F).mulVecLin := by
  rw [LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply]
  exact lapMatrix_mulVec_connectedComponentIndicator G c

/-- Over any commutative ring `F`, every component-indicator vector lies in
`LinearMap.ker (G.adjMatrix F - G.degMatrix F).mulVecLin`. -/
theorem connectedComponentIndicator_mem_ker_mulVecLin_adjMatrix_sub_degMatrix [Fintype V]
    [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] [CommRing F]
    (c : G.ConnectedComponent) :
    (connectedComponentIndicator G c : V → F) ∈
      LinearMap.ker (G.adjMatrix F - G.degMatrix F).mulVecLin := by
  have hneg : G.adjMatrix F - G.degMatrix F = -(G.lapMatrix F) := by
    rw [lapMatrix, neg_sub]
  rw [hneg, PaperLib.Matrix.ker_mulVecLin_neg]
  exact connectedComponentIndicator_mem_ker_mulVecLin_lapMatrix G c

/-- Over any semiring `F` (in particular any commutative ring), the component-indicator vectors
are `F`-linearly independent in `V → F`. -/
theorem linearIndependent_connectedComponentIndicator [Semiring F] (G : _root_.SimpleGraph V) :
    LinearIndependent F (connectedComponentIndicator (F := F) G) := by
  rw [linearIndependent_iff'ₛ]
  intro s f g heq c hc
  obtain ⟨i, hi⟩ := c.exists_rep
  change G.connectedComponentMk i = c at hi
  have heval := congrFun heq i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
  have hsum (h : G.ConnectedComponent → F) :
      ∑ c' ∈ s, h c' * (connectedComponentIndicator G c' : V → F) i = h c := by
    rw [Finset.sum_eq_single c]
    · rw [connectedComponentIndicator_apply_eq hi, mul_one]
    · intro c' _ hc'
      rw [connectedComponentIndicator_apply_ne (by rw [hi]; exact hc'.symm), mul_zero]
    · intro hmem
      exact (hmem hc).elim
  simpa [hsum] using heval

/-- Over any commutative ring `F`, the component-indicator vectors are `F`-linearly independent
inside `LinearMap.ker (G.lapMatrix F).mulVecLin`. -/
theorem linearIndependent_connectedComponentIndicator_ker [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] [CommRing F] :
    LinearIndependent F
      (fun c : G.ConnectedComponent ↦
        (⟨connectedComponentIndicator G c,
          connectedComponentIndicator_mem_ker_mulVecLin_lapMatrix G c⟩ :
            LinearMap.ker (G.lapMatrix F).mulVecLin)) :=
  LinearIndependent.of_comp (LinearMap.ker (G.lapMatrix F).mulVecLin).subtype
    (linearIndependent_connectedComponentIndicator (F := F) G)

end Indicator

section KernelBasis

variable {V : Type*} (F : Type*) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
  [DecidableRel G.Adj] [Field F] [CharZero F]

/-- Over any characteristic-zero field `F`, the component-indicator vectors form a `Module.Basis`
indexed by `G.ConnectedComponent` of `LinearMap.ker (G.lapMatrix F).mulVecLin`. -/
noncomputable def lapMatrixKerBasis :
    Module.Basis G.ConnectedComponent F (LinearMap.ker (G.lapMatrix F).mulVecLin) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun c ↦
      ⟨connectedComponentIndicator G c,
        connectedComponentIndicator_mem_ker_mulVecLin_lapMatrix G c⟩)
    (linearIndependent_connectedComponentIndicator_ker G)
    (card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix G)

/-- Definitional expansion of `PaperLib.SimpleGraph.lapMatrixKerBasis`. -/
theorem lapMatrixKerBasis_def :
    lapMatrixKerBasis F G =
      basisOfLinearIndependentOfCardEqFinrank'
        (fun c ↦
          ⟨connectedComponentIndicator G c,
            connectedComponentIndicator_mem_ker_mulVecLin_lapMatrix G c⟩)
        (linearIndependent_connectedComponentIndicator_ker G)
        (card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix G) := by
  rfl

/-- Evaluation of the `c`-th basis vector of `PaperLib.SimpleGraph.lapMatrixKerBasis` inside
`LinearMap.ker (G.lapMatrix F).mulVecLin`. -/
@[simp]
theorem lapMatrixKerBasis_apply (c : G.ConnectedComponent) :
    lapMatrixKerBasis F G c =
      ⟨connectedComponentIndicator G c,
        connectedComponentIndicator_mem_ker_mulVecLin_lapMatrix G c⟩ := by
  rw [lapMatrixKerBasis_def, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Underlying function in `V → F` of the `c`-th vector of
`PaperLib.SimpleGraph.lapMatrixKerBasis`. -/
theorem coe_lapMatrixKerBasis_apply (c : G.ConnectedComponent) :
    ((lapMatrixKerBasis F G c : LinearMap.ker (G.lapMatrix F).mulVecLin) : V → F) =
      connectedComponentIndicator G c := by
  simp

/-- The coordinate of `x ∈ LinearMap.ker (G.lapMatrix F).mulVecLin` with respect to
`PaperLib.SimpleGraph.lapMatrixKerBasis` at component `G.connectedComponentMk i` is `x i`. -/
theorem lapMatrixKerBasis_repr_apply (x : LinearMap.ker (G.lapMatrix F).mulVecLin) (i : V) :
    (lapMatrixKerBasis F G).repr x (G.connectedComponentMk i) = (x : V → F) i := by
  have hx : x = ∑ c : G.ConnectedComponent,
      (lapMatrixKerBasis F G).repr x c • lapMatrixKerBasis F G c :=
    ((lapMatrixKerBasis F G).sum_repr x).symm
  have hval := congrArg (fun y : LinearMap.ker (G.lapMatrix F).mulVecLin ↦ (y : V → F) i) hx
  simp only [SetLike.val_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coe_lapMatrixKerBasis_apply] at hval
  rw [Finset.sum_eq_single (G.connectedComponentMk i)] at hval
  · simpa [connectedComponentIndicator_apply_self G i] using hval.symm
  · intro c _ hc
    rw [connectedComponentIndicator_apply_ne hc.symm, mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

variable {F}

/-- Over any field `F` of characteristic zero, `G.lapMatrix F *ᵥ x = 0` if and only if `x` is
constant on each connected component of `G`. -/
theorem lapMatrix_mulVec_eq_zero_iff_forall_reachable_of_charZero {x : V → F} :
    G.lapMatrix F *ᵥ x = 0 ↔ ∀ i j : V, G.Reachable i j → x i = x j := by
  constructor
  · intro hx i j hij
    have hxker : x ∈ LinearMap.ker (G.lapMatrix F).mulVecLin := by
      rw [LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply]
      exact hx
    have hi := lapMatrixKerBasis_repr_apply F G ⟨x, hxker⟩ i
    have hj := lapMatrixKerBasis_repr_apply F G ⟨x, hxker⟩ j
    change _ = x i at hi
    change _ = x j at hj
    rw [← hi, ← hj, ConnectedComponent.sound hij]
  · intro hreach
    ext v
    rw [G.lapMatrix_mulVec_apply', Pi.zero_apply]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hij : G.Reachable v u := ((G.mem_neighborFinset v u).mp hu).reachable
    rw [hreach v u hij, sub_self]

end KernelBasis

/-! ### 4. Concrete Sharpness Witnesses -/

section Witnesses

private lemma card_connectedComponent_top_fin_three :
    Fintype.card (⊤ : _root_.SimpleGraph (Fin 3)).ConnectedComponent = 1 := by
  rw [← Nat.card_eq_fintype_card, _root_.SimpleGraph.card_connectedComponent_eq_one_iff]
  exact connected_top

/-- Positive witness: `K₃ = (⊤ : SimpleGraph (Fin 3))` has `1` connected component, and both
`G.lapMatrix ℚ` and `G.adjMatrix ℚ - G.degMatrix ℚ` have kernel dimension `1`. -/
private theorem witness_top_fin_three_rat :
    Fintype.card (⊤ : _root_.SimpleGraph (Fin 3)).ConnectedComponent = 1 ∧
      Module.finrank ℚ
        (LinearMap.ker ((⊤ : _root_.SimpleGraph (Fin 3)).lapMatrix ℚ).mulVecLin) = 1 ∧
      Module.finrank ℚ
        (LinearMap.ker
          ((⊤ : _root_.SimpleGraph (Fin 3)).adjMatrix ℚ -
            (⊤ : _root_.SimpleGraph (Fin 3)).degMatrix ℚ).mulVecLin) = 1 := by
  have hcomp := card_connectedComponent_top_fin_three
  refine ⟨hcomp, ?_, ?_⟩
  · rw [← card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix
      (⊤ : _root_.SimpleGraph (Fin 3)), hcomp]
  · rw [← card_connectedComponent_eq_finrank_ker_adjMatrix_sub_degMatrix
      (⊤ : _root_.SimpleGraph (Fin 3)), hcomp]

/-- Negative positive-characteristic witness: over the prime field `ZMod 3` (which has
characteristic `3 ≠ 2`), `K₃ = (⊤ : SimpleGraph (Fin 3))` has `1` connected component, yet
`G.adjMatrix (ZMod 3) - G.degMatrix (ZMod 3)` (and `G.lapMatrix (ZMod 3)`) has kernel dimension
`2 ≠ 1`. -/
private theorem witness_top_fin_three_zmod_three :
    ringChar (ZMod 3) ≠ 2 ∧
      Fintype.card (⊤ : _root_.SimpleGraph (Fin 3)).ConnectedComponent = 1 ∧
      Module.finrank (ZMod 3)
        (LinearMap.ker
          ((⊤ : _root_.SimpleGraph (Fin 3)).adjMatrix (ZMod 3) -
            (⊤ : _root_.SimpleGraph (Fin 3)).degMatrix (ZMod 3)).mulVecLin) = 2 ∧
      Module.finrank (ZMod 3)
        (LinearMap.ker
          ((⊤ : _root_.SimpleGraph (Fin 3)).adjMatrix (ZMod 3) -
            (⊤ : _root_.SimpleGraph (Fin 3)).degMatrix (ZMod 3)).mulVecLin) ≠
        Fintype.card (⊤ : _root_.SimpleGraph (Fin 3)).ConnectedComponent := by
  have hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hcomp : Fintype.card (⊤ : _root_.SimpleGraph (Fin 3)).ConnectedComponent = 1 :=
    card_connectedComponent_top_fin_three
  let M : _root_.Matrix (Fin 3) (Fin 3) (ZMod 3) :=
    (⊤ : _root_.SimpleGraph (Fin 3)).adjMatrix (ZMod 3) -
      (⊤ : _root_.SimpleGraph (Fin 3)).degMatrix (ZMod 3)
  have hM : M = _root_.Matrix.vecMulVec (1 : Fin 3 → ZMod 3) (1 : Fin 3 → ZMod 3) := by
    ext i j
    by_cases hij : i = j
    · simp only [M, _root_.Matrix.sub_apply, adjMatrix_top, degMatrix_top,
        _root_.Matrix.of_apply, hij, ↓reduceIte, _root_.Matrix.natCast_apply, Fintype.card_fin,
        _root_.Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
      rfl
    · simp only [M, _root_.Matrix.sub_apply, adjMatrix_top, degMatrix_top,
        _root_.Matrix.of_apply, hij, ↓reduceIte, _root_.Matrix.natCast_apply, Nat.cast_zero,
        sub_zero, _root_.Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
  have hrank_le : M.rank ≤ 1 := by
    rw [hM]
    exact _root_.Matrix.rank_vecMulVec_le _ _
  have hne_zero : M.mulVecLin (Pi.single 0 1) ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero 0
    simp only [_root_.Matrix.mulVecLin_apply, hM, _root_.Matrix.vecMulVec_apply, Pi.one_apply,
      Pi.zero_apply, _root_.Matrix.mulVec, dotProduct, one_mul, mul_one, Fin.sum_univ_three,
      Pi.single_apply, Fin.isValue] at h0
    norm_num at h0
  have hrank_pos : 0 < M.rank := by
    rw [_root_.Matrix.rank, Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨M.mulVecLin (Pi.single 0 1), ⟨Pi.single 0 1, rfl⟩⟩,
      by simpa [Subtype.ext_iff] using hne_zero⟩
  have hrank_eq : M.rank = 1 := by omega
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← _root_.Matrix.rank] at hrn
  have hker : Module.finrank (ZMod 3) (LinearMap.ker M.mulVecLin) = 2 := by omega
  exact ⟨hchar, hcomp, hker, by rw [hcomp, hker]; decide⟩

/-- Characteristic zero cannot be weakened to `ringChar F ≠ 2`: `ZMod 3` is a field with
`ringChar (ZMod 3) ≠ 2` for which `K₃ = ⊤ : SimpleGraph (Fin 3)` has `1` connected component while
both `G.adjMatrix F - G.degMatrix F` and `G.lapMatrix F` have kernel dimension `2 ≠ 1`. -/
theorem exists_field_ringChar_ne_two_card_connectedComponent_ne_finrank_ker :
    ∃ (F : Type) (_ : Field F), ringChar F ≠ 2 ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : _root_.SimpleGraph V)
        (_ : DecidableRel G.Adj),
        Fintype.card G.ConnectedComponent ≠
          Module.finrank F (LinearMap.ker (G.adjMatrix F - G.degMatrix F).mulVecLin) ∧
        Fintype.card G.ConnectedComponent ≠
          Module.finrank F (LinearMap.ker (G.lapMatrix F).mulVecLin) := by
  have hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hchar, hcomp, hker, hne⟩ := witness_top_fin_three_zmod_three
  have hneg : (⊤ : _root_.SimpleGraph (Fin 3)).adjMatrix (ZMod 3) -
      (⊤ : _root_.SimpleGraph (Fin 3)).degMatrix (ZMod 3) =
      -((⊤ : _root_.SimpleGraph (Fin 3)).lapMatrix (ZMod 3)) := by
    rw [lapMatrix, neg_sub]
  have hlap : Module.finrank (ZMod 3)
      (LinearMap.ker ((⊤ : _root_.SimpleGraph (Fin 3)).lapMatrix (ZMod 3)).mulVecLin) = 2 := by
    rwa [← PaperLib.Matrix.ker_mulVecLin_neg, ← hneg]
  exact ⟨ZMod 3, inferInstance, hchar, Fin 3, inferInstance, inferInstance, ⊤, inferInstance,
    hne.symm, by omega⟩

end Witnesses

end PaperLib.SimpleGraph
