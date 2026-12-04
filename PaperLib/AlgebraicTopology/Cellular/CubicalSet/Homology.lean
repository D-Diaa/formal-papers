module

public import PaperLib.AlgebraicTopology.Cellular.CubicalSet.Basic
public import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Ring

/-!
# Kaczyński–Mischaikow–Mrozek Cubical Chain Complex, Homology, and Acyclicity

This module constructs the oriented cubical chain complex, signed boundary operators,
augmentation, cubical homology modules `PaperLib.CubicalSet.Homology X R n`, Betti numbers,
Euler–Poincaré formula, and acyclicity equivalences for Euclidean cubical sets
`X : Set (EuclideanSpace ℝ ι)`:

1. **Cells, chains, boundaries, and homology**: `PaperLib.CubicalSet.Cell X k` (bundled
   `k`-dimensional elementary cubes contained in `X`), `PaperLib.CubicalSet.Chain X R k`,
   `PaperLib.CubicalSet.boundary X R k` (`∂_k ∘ ∂_{k+1} = 0`),
   `PaperLib.CubicalSet.augmentation X R` (`ε ∘ ∂_0 = 0`), `PaperLib.CubicalSet.Homology X R n`,
   `PaperLib.CubicalSet.bettiNumber X D n`, `PaperLib.CubicalSet.eulerChar X`, and inclusion
   functoriality `PaperLib.CubicalSet.chainInclusion` / `PaperLib.CubicalSet.homologyMap`.
2. **Euler–Poincaré formula**: `PaperLib.CubicalSet.eulerChar_eq_sum_bettiNumber` for any cubical
   set `X` and any division ring `D`.
3. **Cubical acyclicity and connectedness**: `PaperLib.IsCubicalAcyclic X` (nonempty, connected,
   with trivial `H_i(X; ℤ)` for all `i ≥ 1`) and `PaperLib.IsHomologicallyAcyclic X R`
   (`X.Nonempty`, `im ∂_0 = ker ε`, and `H_{i+1}(X; R) = 0`), proving their equivalence over `ℤ`
   for all cubical sets, transfer to `ℚ`, and `eulerChar X = 1` for acyclic cubical sets.

## Main definitions

* `PaperLib.CubicalSet.Cell`, `PaperLib.CubicalSet.faceCount`, `PaperLib.CubicalSet.eulerChar`,
  `PaperLib.CubicalSet.Chain`, `PaperLib.CubicalSet.PrevCell`, `PaperLib.CubicalSet.PrevChain`,
  `PaperLib.CubicalSet.augmentation`, `PaperLib.CubicalSet.cellInclusion`,
  `PaperLib.CubicalSet.chainInclusion`, `PaperLib.CubicalSet.facetCell`,
  `PaperLib.CubicalSet.boundaryCell`, `PaperLib.CubicalSet.boundary`,
  `PaperLib.CubicalSet.outBoundary`, `PaperLib.CubicalSet.Homology`,
  `PaperLib.CubicalSet.bettiNumber`, `PaperLib.CubicalSet.homologyMap`,
  `PaperLib.CubicalSet.homologyZeroEquivOfRangeEqKerAugmentation`.
* `PaperLib.IsCubicalAcyclic`, `PaperLib.IsHomologicallyAcyclic`.

## Main results

* `PaperLib.CubicalSet.finite_cell_of_isCubicalSet`,
  `PaperLib.CubicalSet.augmentation_comp_boundary`, `PaperLib.CubicalSet.boundary_comp_boundary`,
  `PaperLib.CubicalSet.outBoundary_comp_boundary`,
  `PaperLib.CubicalSet.boundary_comp_chainInclusion`,
  `PaperLib.CubicalSet.bettiNumber_eq_zero_of_card_lt`,
  `PaperLib.CubicalSet.eulerChar_eq_sum_bettiNumber`.
* `PaperLib.IsCubicalSet.range_boundary_zero_eq_ker_augmentation_of_isConnected`,
  `PaperLib.IsCubicalSet.isConnected_of_range_boundary_zero_eq_ker_augmentation`,
  `PaperLib.IsCubicalSet.isCubicalAcyclic_iff_isHomologicallyAcyclic_int`,
  `PaperLib.IsCubicalSet.isHomologicallyAcyclic_rat_of_isCubicalAcyclic`,
  `PaperLib.IsCubicalSet.eulerChar_eq_one_of_isCubicalAcyclic`.

## References

* Tomasz Kaczyński, Konstantin Mischaikow, and Marian Mrozek, *Computational Homology*,
  Applied Mathematical Sciences, vol. 157, Springer, 2004, doi:10.1007/b97315.
* William S. Massey, *Singular Homology Theory*, Graduate Texts in Mathematics, vol. 70,
  Springer, 1980, doi:10.1007/978-1-4684-9231-6.
-/

public section

namespace PaperLib

universe u v

namespace CubicalSet

section CellsAndChains

variable {ι : Type u} [Fintype ι]

/-- Bundled `k`-dimensional elementary cube cell contained in `X : Set (EuclideanSpace ℝ ι)`. -/
structure Cell (X : Set (EuclideanSpace ℝ ι)) (k : ℕ) where
  /-- Underlying elementary cube. -/
  cube : ElementaryCube ι
  /-- Containment of the cube in `X`. -/
  mem : (cube : Set (EuclideanSpace ℝ ι)) ⊆ X
  /-- Combinatorial dimension identity `cube.dim = k`. -/
  dim_eq : cube.dim = k

/-- Two `k`-cells in `X` are equal iff their underlying elementary cubes are equal. -/
@[ext (iff := false)]
theorem Cell.ext {X : Set (EuclideanSpace ℝ ι)} {k : ℕ} {c₁ c₂ : Cell X k}
    (h : c₁.cube = c₂.cube) : c₁ = c₂ := by
  cases c₁; cases c₂; cases h; rfl

/-- Two `k`-cells in `X` are equal iff their underlying elementary cubes are equal. -/
theorem Cell.ext_iff {X : Set (EuclideanSpace ℝ ι)} {k : ℕ} {c₁ c₂ : Cell X k} :
    c₁ = c₂ ↔ c₁.cube = c₂.cube :=
  ⟨congrArg Cell.cube, Cell.ext⟩

/-- Coercion from `Cell X k` to its underlying `ElementaryCube ι`. -/
instance instCoeOutCell (X : Set (EuclideanSpace ℝ ι)) (k : ℕ) :
    CoeOut (Cell X k) (ElementaryCube ι) where
  coe := Cell.cube

@[simp, grind =]
theorem Cell.dim_coe {X : Set (EuclideanSpace ℝ ι)} {k : ℕ} (c : Cell X k) :
    (c : ElementaryCube ι).dim = k := c.dim_eq

/-- For any cubical set `X`, `Cell X k` is finite in every degree `k`. -/
theorem finite_cell_of_isCubicalSet {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (k : ℕ) : Finite (Cell X k) := by
  let f : Cell X k → hX.cubes := fun c ↦ ⟨c.cube, hX.mem_cubes_iff.mpr c.mem⟩
  have hf : Function.Injective f := fun c₁ c₂ h ↦ Cell.ext (congrArg Subtype.val h)
  exact Finite.of_injective f hf

/-- Number of `k`-dimensional elementary cubes contained in `X`. -/
@[expose] noncomputable def faceCount (X : Set (EuclideanSpace ℝ ι)) (k : ℕ) : ℕ :=
  Nat.card (Cell X k)

/-- Definitional expansion of `PaperLib.CubicalSet.faceCount`. -/
lemma faceCount_def (X : Set (EuclideanSpace ℝ ι)) (k : ℕ) :
    faceCount X k = Nat.card (Cell X k) := rfl

/-- Combinatorial cubical Euler characteristic `∑_{k = 0}^{|ι|} (-1)^k f_k(X)`. -/
@[expose] noncomputable def eulerChar (X : Set (EuclideanSpace ℝ ι)) : ℤ :=
  ∑ k ∈ Finset.range (Fintype.card ι + 1), (-1 : ℤ) ^ k * (faceCount X k : ℤ)

/-- Definitional expansion of `PaperLib.CubicalSet.eulerChar`. -/
lemma eulerChar_def (X : Set (EuclideanSpace ℝ ι)) :
    eulerChar X =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), (-1 : ℤ) ^ k * (faceCount X k : ℤ) := rfl

/-- Free left `R`-module `C_k(X; R)` of finitely supported `k`-chains on `X`. -/
abbrev Chain (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Semiring R] (k : ℕ) : Type (max u v) :=
  Cell X k →₀ R

/-- Target cell family for `outBoundary`: empty at degree `0` and `Cell X (n - 1)` at `n ≥ 1`. -/
@[expose] def PrevCell (X : Set (EuclideanSpace ℝ ι)) : ℕ → Type u
  | 0 => PEmpty.{u + 1}
  | n + 1 => Cell X n

/-- Target module family for `outBoundary`: `0` at degree `0` and `Chain X R (n - 1)` at
`n ≥ 1`. -/
abbrev PrevChain (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Semiring R] (n : ℕ) :
    Type (max u v) :=
  PrevCell X n →₀ R

/-- Degree-`0` augmentation map `ε : C_0(X; R) →ₗ[R] R` sending every `0`-cell `[c]` to `1`. -/
@[expose] noncomputable def augmentation (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Semiring R] :
    Chain X R 0 →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ ↦ (1 : R))

/-- Definitional expansion of `PaperLib.CubicalSet.augmentation`. -/
lemma augmentation_def (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Semiring R] :
    augmentation X R = Finsupp.linearCombination R (fun _ ↦ (1 : R)) := rfl

@[simp, grind =]
theorem augmentation_single {X : Set (EuclideanSpace ℝ ι)} (R : Type v) [Semiring R]
    (c : Cell X 0) (r : R) : augmentation X R (Finsupp.single c r) = r := by
  rw [augmentation_def, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- Cell inclusion `Cell X k → Cell Y k` induced by `hXY : X ⊆ Y`. -/
@[expose] def cellInclusion {X Y : Set (EuclideanSpace ℝ ι)} (hXY : X ⊆ Y) {k : ℕ}
    (c : Cell X k) : Cell Y k :=
  ⟨c.cube, c.mem.trans hXY, c.dim_eq⟩

@[simp, grind =]
theorem coe_cellInclusion {X Y : Set (EuclideanSpace ℝ ι)} (hXY : X ⊆ Y) {k : ℕ} (c : Cell X k) :
    (cellInclusion hXY c : ElementaryCube ι) = (c : ElementaryCube ι) := rfl

/-- `cellInclusion hXY` is injective on `k`-cells. -/
theorem cellInclusion_injective {X Y : Set (EuclideanSpace ℝ ι)} (hXY : X ⊆ Y) (k : ℕ) :
    Function.Injective (cellInclusion hXY (k := k)) :=
  fun _ _ h ↦ Cell.ext (congrArg (fun c : Cell Y k ↦ c.cube) h)

@[simp]
theorem cellInclusion_refl {X : Set (EuclideanSpace ℝ ι)} {k : ℕ} (c : Cell X k) :
    cellInclusion Set.Subset.rfl c = c := rfl

@[simp]
theorem cellInclusion_trans {X Y Z : Set (EuclideanSpace ℝ ι)} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    {k : ℕ} (c : Cell X k) :
    cellInclusion hYZ (cellInclusion hXY c) = cellInclusion (hXY.trans hYZ) c := rfl

/-- Functorial `R`-linear chain map `C_k(X; R) →ₗ[R] C_k(Y; R)` induced by `hXY : X ⊆ Y`. -/
@[expose] noncomputable def chainInclusion (R : Type v) [Semiring R]
    {X Y : Set (EuclideanSpace ℝ ι)} (hXY : X ⊆ Y) (k : ℕ) : Chain X R k →ₗ[R] Chain Y R k :=
  Finsupp.lmapDomain R R (cellInclusion hXY)

/-- Definitional expansion of `PaperLib.CubicalSet.chainInclusion`. -/
lemma chainInclusion_def (R : Type v) [Semiring R] {X Y : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) (k : ℕ) :
    chainInclusion R hXY k = Finsupp.lmapDomain R R (cellInclusion hXY) := rfl

@[simp, grind =]
theorem chainInclusion_single (R : Type v) [Semiring R] {X Y : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) {k : ℕ} (c : Cell X k) (r : R) :
    chainInclusion R hXY k (Finsupp.single c r) = Finsupp.single (cellInclusion hXY c) r := by
  rw [chainInclusion_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `chainInclusion R hXY k` is injective on `k`-chains. -/
theorem chainInclusion_injective (R : Type v) [Semiring R] {X Y : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) (k : ℕ) : Function.Injective (chainInclusion R hXY k) :=
  Finsupp.mapDomain_injective (cellInclusion_injective hXY k)

@[simp]
theorem chainInclusion_refl (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Semiring R] (k : ℕ) :
    chainInclusion R (Set.Subset.refl X) k = LinearMap.id := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_; simp

/-- Functorial composition law for `chainInclusion` along `X ⊆ Y ⊆ Z`. -/
theorem chainInclusion_trans (R : Type v) [Semiring R] {X Y Z : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) (k : ℕ) :
    chainInclusion R (hXY.trans hYZ) k =
      (chainInclusion R hYZ k).comp (chainInclusion R hXY k) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_; simp

@[simp, grind =]
theorem augmentation_comp_chainInclusion (R : Type v) [Semiring R] {X Y : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) : (augmentation Y R).comp (chainInclusion R hXY 0) = augmentation X R := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_; simp

/-- Codimension-`1` `(i, b)`-facet of `c : Cell X (k + 1)` along a non-degenerate coordinate
`i ∈ c.cube.freeFinset`. -/
@[expose] noncomputable def facetCell [DecidableEq ι] {X : Set (EuclideanSpace ℝ ι)} {k : ℕ}
    (c : Cell X (k + 1)) {i : ι} (hi : i ∈ c.cube.freeFinset) (b : Bool) : Cell X k :=
  ⟨c.cube.facet i b, (ElementaryCube.le_iff_subset.mp (c.cube.facet_le i b)).trans c.mem,
    by have hd := c.cube.dim_facet_of_mem_freeFinset hi b; have := c.dim_coe; omega⟩

@[simp, grind =]
theorem coe_facetCell [DecidableEq ι] {X : Set (EuclideanSpace ℝ ι)} {k : ℕ}
    (c : Cell X (k + 1)) {i : ι} (hi : i ∈ c.cube.freeFinset) (b : Bool) :
    (facetCell c hi b : ElementaryCube ι) = c.cube.facet i b := rfl

private theorem codimTwo_mem_and_dim [DecidableEq ι] {X : Set (EuclideanSpace ℝ ι)} {k : ℕ}
    (c : Cell X (k + 2)) {i j : ι} (hi : i ∈ c.cube.freeFinset) (hj : j ∈ c.cube.freeFinset)
    (hij : i ≠ j) (b₁ b₂ : Bool) :
    (((c.cube.facet i b₁).facet j b₂ : ElementaryCube ι) : Set (EuclideanSpace ℝ ι)) ⊆ X ∧
      ((c.cube.facet i b₁).facet j b₂).dim = k := by
  have hj' : j ∈ (c.cube.facet i b₁).freeFinset := by
    rw [ElementaryCube.freeFinset_facet]
    exact Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hsub : (((c.cube.facet i b₁).facet j b₂ : ElementaryCube ι) : Set (EuclideanSpace ℝ ι)) ⊆
      X :=
    (ElementaryCube.le_iff_subset.mp
      (((c.cube.facet i b₁).facet_le j b₂).trans (c.cube.facet_le i b₁))).trans c.mem
  have hd1 := c.cube.dim_facet_of_mem_freeFinset hi b₁
  have hd2 := (c.cube.facet i b₁).dim_facet_of_mem_freeFinset hj' b₂
  have hc := c.dim_coe
  exact ⟨hsub, by omega⟩

end CellsAndChains

section BoundaryAndHomology

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

/-- Signed cubical boundary of a basis `(k + 1)`-cell `c : Cell X (k + 1)`, summing
`(-1) ^ pos(Free(c), i) • ([δ_{i, 1}(c)] - [δ_{i, 0}(c)])` over `i ∈ c.cube.freeFinset`. -/
@[expose] noncomputable def boundaryCell (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R]
    {k : ℕ} (c : Cell X (k + 1)) : Chain X R k :=
  let S := c.cube.freeFinset
  ∑ i ∈ S.attach, ((-1 : ℤ) ^ CubicalComplex.coordPos S i.1) •
    (Finsupp.single (facetCell c i.2 true) 1 - Finsupp.single (facetCell c i.2 false) 1)

/-- Definitional expansion of `PaperLib.CubicalSet.boundaryCell`. -/
lemma boundaryCell_def (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] {k : ℕ}
    (c : Cell X (k + 1)) :
    boundaryCell X R c =
      ∑ i ∈ c.cube.freeFinset.attach,
        ((-1 : ℤ) ^ CubicalComplex.coordPos c.cube.freeFinset i.1) •
          (Finsupp.single (facetCell c i.2 true) 1 - Finsupp.single (facetCell c i.2 false) 1) :=
  rfl

/-- Signed cubical boundary operator `∂_k : C_{k + 1}(X; R) →ₗ[R] C_k(X; R)`. -/
@[expose] noncomputable def boundary (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R]
    (k : ℕ) : Chain X R (k + 1) →ₗ[R] Chain X R k :=
  Finsupp.linearCombination R (boundaryCell X R)

/-- Definitional expansion of `PaperLib.CubicalSet.boundary`. -/
lemma boundary_def (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] (k : ℕ) :
    boundary X R k = Finsupp.linearCombination R (boundaryCell X R) := rfl

@[simp, grind =]
theorem boundary_single {X : Set (EuclideanSpace ℝ ι)} (R : Type v) [Ring R] {k : ℕ}
    (c : Cell X (k + 1)) (r : R) :
    boundary X R k (Finsupp.single c r) = r • boundaryCell X R c := by
  rw [boundary_def, Finsupp.linearCombination_single]

/-- Outgoing signed cubical boundary `∂_n^out`: `0` at `0` and `∂_{n - 1}` at `n = m + 1`. -/
@[expose] noncomputable def outBoundary (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] :
    (n : ℕ) → Chain X R n →ₗ[R] PrevChain X R n
  | 0 => 0
  | n + 1 => boundary X R n

/-- Definitional expansion of `PaperLib.CubicalSet.outBoundary`. -/
lemma outBoundary_def (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] (n : ℕ) :
    outBoundary X R n = match n with | 0 => 0 | m + 1 => boundary X R m := rfl

@[simp, grind =]
theorem outBoundary_zero (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] :
    outBoundary X R 0 = 0 := rfl

@[simp, grind =]
theorem outBoundary_succ (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] (n : ℕ) :
    outBoundary X R (n + 1) = boundary X R n := rfl

/-- Additive commutative group structure on the submodule of `n`-cycles `ker ∂_n^out`. -/
noncomputable instance instAddCommGroupKerOutBoundary (X : Set (EuclideanSpace ℝ ι))
    (R : Type v) [Ring R] (n : ℕ) :
    AddCommGroup (LinearMap.ker (outBoundary X R n)) := Submodule.addCommGroup _

/-- The `n`-th cubical homology left `R`-module `H_n(X; R) = ker ∂_n^out ⧸ im ∂_n`. -/
abbrev Homology (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] (n : ℕ) :
    Type (max u v) :=
  LinearMap.ker (outBoundary X R n) ⧸
    (LinearMap.range (boundary X R n)).comap (LinearMap.ker (outBoundary X R n)).subtype

/-- The `n`-th cubical Betti number `dim_D H_n(X; D)` over a division ring `D`. -/
@[expose] noncomputable def bettiNumber (X : Set (EuclideanSpace ℝ ι)) (D : Type v) [DivisionRing D]
    (n : ℕ) : ℕ :=
  Module.finrank D (Homology X D n)

/-- Definitional expansion of `PaperLib.CubicalSet.bettiNumber`. -/
lemma bettiNumber_def (X : Set (EuclideanSpace ℝ ι)) (D : Type v) [DivisionRing D] (n : ℕ) :
    bettiNumber X D n = Module.finrank D (Homology X D n) := rfl

/-- The augmentation of the boundary of any `1`-chain vanishes: `ε ∘ ∂_0 = 0`. -/
@[simp, grind =]
theorem augmentation_comp_boundary (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] :
    (augmentation X R).comp (boundary X R 0) = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    boundary_single, one_smul, boundaryCell_def, map_sum, map_zsmul, map_sub,
    augmentation_single, sub_self, smul_zero, Finset.sum_const_zero]

@[simp]
theorem augmentation_boundary_eq_zero {X : Set (EuclideanSpace ℝ ι)} (R : Type v) [Ring R]
    (z : Chain X R 1) : augmentation X R (boundary X R 0 z) = 0 :=
  LinearMap.congr_fun (augmentation_comp_boundary X R) z

private def boolSign : Bool → ℤ | true => 1 | false => -1

private theorem sub_single_eq_sum_bool {α : Type*} {R : Type v} [Ring R] (f : Bool → α) :
    Finsupp.single (f true) (1 : R) - Finsupp.single (f false) (1 : R) =
      ∑ b : Bool, boolSign b • Finsupp.single (f b) (1 : R) := by
  rw [Fintype.sum_bool]; simp [boolSign, sub_eq_add_neg]

/-- Square-zero identity `∂_k ∘ ∂_{k + 1} = 0` for the signed cubical boundary operator on `X`. -/
@[simp, grind =]
theorem boundary_comp_boundary (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] (k : ℕ) :
    (boundary X R k).comp (boundary X R (k + 1)) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    boundary_single, one_smul]
  set S := c.cube.freeFinset
  have hcell : boundaryCell X R c = ∑ i ∈ S.attach, ∑ b₁ : Bool,
      (((-1 : ℤ) ^ CubicalComplex.coordPos S i.1 * boolSign b₁) •
        Finsupp.single (facetCell c i.2 b₁) 1) := by
    rw [boundaryCell_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_single_eq_sum_bool (facetCell c i.2), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm
  rw [hcell, map_sum]; simp only [map_sum, map_zsmul, boundary_single, one_smul]
  let term (i j : {x // x ∈ S}) (b₁ b₂ : Bool) : Chain X R k :=
    if hij : i.1 ≠ j.1 then
      ((-1 : ℤ) ^ CubicalComplex.coordPos (S.erase i.1) j.1 * boolSign b₂) •
        Finsupp.single (⟨(c.cube.facet i.1 b₁).facet j.1 b₂,
          (codimTwo_mem_and_dim c i.2 j.2 hij b₁ b₂).1,
          (codimTwo_mem_and_dim c i.2 j.2 hij b₁ b₂).2⟩ : Cell X k) (1 : R)
    else 0
  have hinner (i : {x // x ∈ S}) (b₁ : Bool) :
      boundaryCell X R (facetCell c i.2 b₁) = ∑ j ∈ S.attach, ∑ b₂ : Bool, term i j b₁ b₂ := by
    rw [boundaryCell_def]
    set S' := (facetCell c i.2 b₁).cube.freeFinset
    have hff : S' = S.erase i.1 := ElementaryCube.freeFinset_facet c.cube i.1 b₁
    symm
    have hfilt : (∑ j ∈ S.attach, ∑ b₂ : Bool, term i j b₁ b₂) =
        ∑ j ∈ S.attach.filter (fun j ↦ i.1 ≠ j.1), ∑ b₂ : Bool, term i j b₁ b₂ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i.1 ≠ j.1
      · rw [ite_eq_left hij]
      · simp_rw [term, dite_eq_right hij]; rw [ite_eq_right hij, Finset.sum_const_zero]
    rw [hfilt]
    refine Finset.sum_bij
      (fun (y : {x // x ∈ S}) (hy : y ∈ S.attach.filter (fun j ↦ i.1 ≠ j.1)) ↦
        (⟨y.1, by rw [hff]; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.symm, y.2⟩⟩ :
          {x // x ∈ S'})) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {x // x ∈ S'} ↦ z.1) h))
      (fun (x : {x // x ∈ S'}) _ ↦
        have hx : x.1 ∈ S.erase i.1 := by rw [← hff]; exact x.2
        ⟨⟨x.1, (Finset.mem_erase.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_erase.mp hx).1.symm⟩, rfl⟩)
      (fun y hy ↦ ?_)
    have hij : i.1 ≠ y.1 := (Finset.mem_filter.mp hy).2
    have hy' : y.1 ∈ S' := by rw [hff]; exact Finset.mem_erase.mpr ⟨hij.symm, y.2⟩
    dsimp only [term]
    rw [congrArg (CubicalComplex.coordPos · y.1) hff,
      sub_single_eq_sum_bool (facetCell (facetCell c i.2 b₁) hy'), Finset.smul_sum]
    exact Finset.sum_congr rfl fun b₂ _ ↦ by rw [dite_eq_left hij, mul_smul]; rfl
  simp_rw [hinner, Finset.smul_sum]
  let U := S.attach ×ˢ (Finset.univ : Finset Bool)
  have hprod : (∑ i ∈ S.attach, ∑ b₁ : Bool, ∑ j ∈ S.attach, ∑ b₂ : Bool,
      ((-1 : ℤ) ^ CubicalComplex.coordPos S i.1 * boolSign b₁) • term i j b₁ b₂) =
      ∑ x ∈ U ×ˢ U, ((-1 : ℤ) ^ CubicalComplex.coordPos S x.1.1.1 * boolSign x.1.2) •
        term x.1.1 x.2.1 x.1.2 x.2.2 := by
    rw [Finset.sum_product, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_product]
  rw [hprod]
  refine Finset.sum_involution (fun x _ ↦ (x.2, x.1)) (fun x _ ↦ ?_) (fun x _ hne hswap ↦ ?_)
    (fun x hx ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp hx).2, (Finset.mem_product.mp hx).1⟩)
    (fun ⟨_, _⟩ _ ↦ rfl)
  · rcases x with ⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩; dsimp only [term]
    by_cases hij : i.1 ≠ j.1
    · rw [dite_eq_left hij, dite_eq_left hij.symm, smul_smul, smul_smul,
        show (⟨(c.cube.facet j.1 b₂).facet i.1 b₁,
          (codimTwo_mem_and_dim c j.2 i.2 hij.symm b₂ b₁).1,
          (codimTwo_mem_and_dim c j.2 i.2 hij.symm b₂ b₁).2⟩ : Cell X k) =
          ⟨(c.cube.facet i.1 b₁).facet j.1 b₂,
            (codimTwo_mem_and_dim c i.2 j.2 hij b₁ b₂).1,
            (codimTwo_mem_and_dim c i.2 j.2 hij b₁ b₂).2⟩ from
          Cell.ext (c.cube.facet_comm hij.symm b₂ b₁), ← add_smul]
      suffices hcoef :
          ((-1 : ℤ) ^ CubicalComplex.coordPos S i.1 * boolSign b₁) *
            ((-1 : ℤ) ^ CubicalComplex.coordPos (S.erase i.1) j.1 * boolSign b₂) +
          ((-1 : ℤ) ^ CubicalComplex.coordPos S j.1 * boolSign b₂) *
            ((-1 : ℤ) ^ CubicalComplex.coordPos (S.erase j.1) i.1 * boolSign b₁) = 0 by
        rw [hcoef, zero_smul]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [← CubicalComplex.coordPos_erase_lt i.2 hlt, CubicalComplex.coordPos_erase_gt S hlt,
          pow_add, pow_one]; ring
      · rw [← CubicalComplex.coordPos_erase_lt j.2 hgt, CubicalComplex.coordPos_erase_gt S hgt,
          pow_add, pow_one]; ring
    · rw [dite_eq_right hij, dite_eq_right (fun h ↦ hij h.symm), smul_zero, smul_zero, add_zero]
  · rcases x with ⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩; dsimp only [term] at hne hswap
    by_cases hij : i.1 ≠ j.1
    · exact hij (congrArg (fun p ↦ p.1.1.1) hswap).symm
    · rw [dite_eq_right hij, smul_zero] at hne; exact (hne rfl).elim

@[simp]
theorem boundary_boundary_eq_zero {X : Set (EuclideanSpace ℝ ι)} (R : Type v) [Ring R]
    (k : ℕ) (z : Chain X R (k + 2)) : boundary X R k (boundary X R (k + 1) z) = 0 :=
  LinearMap.congr_fun (boundary_comp_boundary X R k) z

@[simp, grind =]
theorem outBoundary_comp_boundary (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] :
    (n : ℕ) → (outBoundary X R n).comp (boundary X R n) = 0
  | 0 => rfl
  | n + 1 => boundary_comp_boundary X R n

/-- Every `n`-boundary lies in the kernel of `outBoundary X R n`. -/
theorem boundary_le_ker_outBoundary (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] (n : ℕ) :
    LinearMap.range (boundary X R n) ≤ LinearMap.ker (outBoundary X R n) :=
  LinearMap.range_le_ker_iff.mpr (outBoundary_comp_boundary X R n)

@[simp, grind =]
theorem boundary_comp_chainInclusion (R : Type v) [Ring R] {X Y : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) (k : ℕ) :
    (boundary Y R k).comp (chainInclusion R hXY (k + 1)) =
      (chainInclusion R hXY k).comp (boundary X R k) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, chainInclusion_single,
    boundary_single, one_smul, boundaryCell_def, map_sum, map_zsmul, map_sub]
  rfl

/-- `chainInclusion` commutes elementwise with the cubical boundary operator `boundary`. -/
theorem chainInclusion_boundary (R : Type v) [Ring R] {X Y : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) (k : ℕ) (z : Chain X R (k + 1)) :
    chainInclusion R hXY k (boundary X R k z) = boundary Y R k (chainInclusion R hXY (k + 1) z) :=
  (LinearMap.congr_fun (boundary_comp_chainInclusion R hXY k) z).symm

/-- Functorial `R`-linear homomorphism `H_n(X; R) →ₗ[R] H_n(Y; R)` induced by `X ⊆ Y`. -/
@[expose] noncomputable def homologyMap (R : Type v) [Ring R] {X Y : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) (n : ℕ) : Homology X R n →ₗ[R] Homology Y R n :=
  Submodule.mapQ _ _
    { toFun := fun z ↦ ⟨chainInclusion R hXY n z.1, by
        cases n with
        | zero => simp
        | succ m =>
          change boundary Y R m (chainInclusion R hXY (m + 1) z.1) = 0
          have hz : boundary X R m z.1 = 0 := z.2
          rw [← chainInclusion_boundary R hXY m z.1, hz, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (chainInclusion R hXY n) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (chainInclusion R hXY n) r x.1) }
    (by
      rintro ⟨z, hz⟩ ⟨w, rfl⟩
      exact ⟨chainInclusion R hXY (n + 1) w, (chainInclusion_boundary R hXY n w).symm⟩)

@[simp]
theorem homologyMap_refl (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] (n : ℕ) :
    homologyMap R (Set.Subset.refl X) n = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_); simp [homologyMap]

/-- Functorial composition law for `homologyMap` along `X ⊆ Y ⊆ Z`. -/
theorem homologyMap_trans (R : Type v) [Ring R] {X Y Z : Set (EuclideanSpace ℝ ι)}
    (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) (n : ℕ) :
    homologyMap R (hXY.trans hYZ) n = (homologyMap R hYZ n).comp (homologyMap R hXY n) := by
  rw [homologyMap, homologyMap, homologyMap, ← Submodule.mapQ_comp]; congr 1
  exact LinearMap.ext fun z ↦ Subtype.ext (LinearMap.congr_fun (chainInclusion_trans R hXY hYZ n) _)

/-- Construct `H_0(X; R) ≃ₗ[R] R` via `augmentation` whenever `X` has a `0`-cell and
`im ∂_0 = ker ε`. -/
@[expose] noncomputable def homologyZeroEquivOfRangeEqKerAugmentation
    {X : Set (EuclideanSpace ℝ ι)} (R : Type v) [Ring R] (v₀ : Cell X 0)
    (hrange : LinearMap.range (boundary X R 0) = LinearMap.ker (augmentation X R)) :
    Homology X R 0 ≃ₗ[R] R :=
  let hker_out : LinearMap.ker (outBoundary X R 0) = ⊤ := by ext x; simp
  let eTop : (LinearMap.ker (outBoundary X R 0) : Type (max u v)) ≃ₗ[R] Chain X R 0 :=
    { toFun := Subtype.val, invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (Submodule.Quotient.equiv _ (LinearMap.ker (augmentation X R)) eTop (by
    ext x; rw [Submodule.mem_map, LinearMap.mem_ker]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩⟩
    · subst hxy; rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
      exact hy
    · rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker]; exact hx)).trans
    ((augmentation X R).quotKerEquivOfSurjective fun r ↦
      ⟨Finsupp.single v₀ r, augmentation_single R v₀ r⟩)

end BoundaryAndHomology

section EulerPoincare

variable {ι : Type u} [Fintype ι]

private theorem dim_cell_le_card (X : Set (EuclideanSpace ℝ ι)) {k : ℕ} (c : Cell X k) :
    k ≤ Fintype.card ι := by
  rw [← c.dim_coe, ElementaryCube.dim_def]
  exact Finset.card_le_univ _

private theorem isEmpty_cell_of_card_lt {X : Set (EuclideanSpace ℝ ι)} {k : ℕ}
    (hk : Fintype.card ι < k) : IsEmpty (Cell X k) :=
  ⟨fun c ↦ by have := dim_cell_le_card X c; omega⟩

private theorem finrank_chain {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (D : Type v) [DivisionRing D] (n : ℕ) :
    Module.finrank D (Chain X D n) = faceCount X n := by
  have : Finite (Cell X n) := finite_cell_of_isCubicalSet hX n
  let _ : Fintype (Cell X n) := Fintype.ofFinite (Cell X n)
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, faceCount_def]

variable [LinearOrder ι]

/-- Above the ambient dimension `Fintype.card ι`, every cubical Betti number vanishes. -/
theorem bettiNumber_eq_zero_of_card_lt {X : Set (EuclideanSpace ℝ ι)} (D : Type v)
    [DivisionRing D] {k : ℕ} (hk : Fintype.card ι < k) : bettiNumber X D k = 0 := by
  have : IsEmpty (Cell X k) := isEmpty_cell_of_card_lt hk
  have : Subsingleton (Chain X D k) := inferInstance
  have : Subsingleton (Homology X D k) := inferInstance
  rw [bettiNumber_def]; exact Module.finrank_zero_of_subsingleton

private theorem faceCount_eq_bettiNumber_add_finrank_ranges {X : Set (EuclideanSpace ℝ ι)}
    (hX : IsCubicalSet X) (D : Type v) [DivisionRing D] (n : ℕ) :
    faceCount X n = bettiNumber X D n +
      Module.finrank D (LinearMap.range (boundary X D n)) +
      Module.finrank D (LinearMap.range (outBoundary X D n)) := by
  have : Finite (Cell X n) := finite_cell_of_isCubicalSet hX n
  have h1 := LinearMap.finrank_range_add_finrank_ker (outBoundary X D n)
  let Bsub := (LinearMap.range (boundary X D n)).comap
    (LinearMap.ker (outBoundary X D n)).subtype
  have h2 := Submodule.finrank_quotient_add_finrank Bsub
  let eB : Bsub ≃ₗ[D] LinearMap.range (boundary X D n) :=
    (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) Bsub).trans
      (LinearEquiv.ofEq _ _ (by
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr (boundary_le_ker_outBoundary X D n)]))
  have hquot : Module.finrank D (LinearMap.ker (outBoundary X D n) ⧸ Bsub) = bettiNumber X D n :=
    (bettiNumber_def X D n).symm
  rw [← finrank_chain hX D n, ← h1, ← h2, hquot, eB.finrank_eq]; omega

private theorem alternating_sum_telescope (r : ℕ → ℤ) :
    ∀ k : ℕ, ∑ n ∈ Finset.range k, (-1 : ℤ) ^ n * (r (n + 1) + r n) = r 0 - (-1 : ℤ) ^ k * r k
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, alternating_sum_telescope r m, pow_succ]; ring

/-- **Cubical Euler–Poincaré formula**: for any cubical set `X ⊆ EuclideanSpace ℝ ι` and any
division ring `D`, `χ(X) = ∑_{n = 0}^{|ι|} (-1)^n β_n(X; D)`. -/
theorem eulerChar_eq_sum_bettiNumber {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (D : Type v) [DivisionRing D] :
    eulerChar X =
      ∑ n ∈ Finset.range (Fintype.card ι + 1), (-1 : ℤ) ^ n * (bettiNumber X D n : ℤ) := by
  rw [eulerChar_def]
  let r : ℕ → ℤ := fun n ↦ (Module.finrank D (LinearMap.range (outBoundary X D n)) : ℤ)
  have hr0 : r 0 = 0 := by
    dsimp only [r]; rw [outBoundary_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have hrd1 : r (Fintype.card ι + 1) = 0 := by
    have : IsEmpty (Cell X (Fintype.card ι + 1)) := isEmpty_cell_of_card_lt (Nat.lt_succ_self _)
    have : Subsingleton (Chain X D (Fintype.card ι + 1)) := inferInstance
    have : Subsingleton (LinearMap.range (outBoundary X D (Fintype.card ι + 1))) :=
      ⟨fun ⟨_, x, hx⟩ ⟨_, y, hy⟩ ↦ Subtype.ext
        (hx.symm.trans ((congrArg _ (Subsingleton.elim x y)).trans hy))⟩
    dsimp only [r]; rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hstep (n : ℕ) : (faceCount X n : ℤ) = (bettiNumber X D n : ℤ) + r (n + 1) + r n := by
    have hf := faceCount_eq_bettiNumber_add_finrank_ranges hX D n; dsimp only [r]
    change (faceCount X n : ℤ) = (bettiNumber X D n : ℤ) +
      (Module.finrank D (LinearMap.range (boundary X D n)) : ℤ) + _
    rw [hf]; push_cast; ring
  calc
    ∑ n ∈ Finset.range (Fintype.card ι + 1), (-1 : ℤ) ^ n * (faceCount X n : ℤ)
        = ∑ n ∈ Finset.range (Fintype.card ι + 1),
            ((-1 : ℤ) ^ n * (bettiNumber X D n : ℤ) + (-1 : ℤ) ^ n * (r (n + 1) + r n)) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [hstep n]; ring
    _ = (∑ n ∈ Finset.range (Fintype.card ι + 1), (-1 : ℤ) ^ n * (bettiNumber X D n : ℤ)) +
          ∑ n ∈ Finset.range (Fintype.card ι + 1), (-1 : ℤ) ^ n * (r (n + 1) + r n) :=
        Finset.sum_add_distrib
    _ = ∑ n ∈ Finset.range (Fintype.card ι + 1), (-1 : ℤ) ^ n * (bettiNumber X D n : ℤ) := by
        rw [alternating_sum_telescope r (Fintype.card ι + 1), hr0, hrd1, mul_zero, sub_self,
          add_zero]

end EulerPoincare

end CubicalSet

section AcyclicityDefs

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

/-- **Acyclic cubical set** (Kaczyński–Mischaikow–Mrozek): `X` is nonempty, connected, and has
trivial positive-degree integer cubical homology `H_i(X; ℤ)` for all `i ≥ 1`. -/
@[expose] def IsCubicalAcyclic (X : Set (EuclideanSpace ℝ ι)) : Prop :=
  X.Nonempty ∧ IsConnected X ∧ ∀ k : ℕ, Subsingleton (CubicalSet.Homology X ℤ (k + 1))

/-- Definitional expansion of `PaperLib.IsCubicalAcyclic`. -/
lemma isCubicalAcyclic_def (X : Set (EuclideanSpace ℝ ι)) :
    IsCubicalAcyclic X =
      (X.Nonempty ∧ IsConnected X ∧ ∀ k : ℕ, Subsingleton (CubicalSet.Homology X ℤ (k + 1))) :=
  rfl

/-- **Homological acyclicity** over a ring `R`: `X` is nonempty, `im ∂_0 = ker ε`, and
`H_{k + 1}(X; R)` is trivial for every `k ≥ 0`. -/
@[expose] def IsHomologicallyAcyclic (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] : Prop :=
  X.Nonempty ∧
    LinearMap.range (CubicalSet.boundary X R 0) = LinearMap.ker (CubicalSet.augmentation X R) ∧
    ∀ k : ℕ, Subsingleton (CubicalSet.Homology X R (k + 1))

/-- Definitional expansion of `PaperLib.IsHomologicallyAcyclic`. -/
lemma isHomologicallyAcyclic_def (X : Set (EuclideanSpace ℝ ι)) (R : Type v) [Ring R] :
    IsHomologicallyAcyclic X R =
      (X.Nonempty ∧
        LinearMap.range (CubicalSet.boundary X R 0) = LinearMap.ker (CubicalSet.augmentation X R) ∧
        ∀ k : ℕ, Subsingleton (CubicalSet.Homology X R (k + 1))) := rfl

section ConnectednessBridge

private lemma oneCell_coord_step {X : Set (EuclideanSpace ℝ ι)} (R : Type v) [Ring R]
    {Q : ElementaryCube ι} (hQ : (Q : Set (EuclideanSpace ℝ ι)) ⊆ X)
    {v : ElementaryCube ι} (hv : v ≤ Q) (hvdim : v.dim = 0) {i : ι}
    (hi : v i ≠ Q.lowerVertex i) :
    ∃ (v' : CubicalSet.Cell X 0),
      v'.cube i = Q.lowerVertex i ∧
      (∀ j, j ≠ i → v'.cube j = v j) ∧
      (Finset.univ.filter fun j ↦ v'.cube j ≠ Q.lowerVertex j).card <
        (Finset.univ.filter fun j ↦ v j ≠ Q.lowerVertex j).card ∧
      Finsupp.single (⟨v, (ElementaryCube.le_iff_subset.mp hv).trans hQ, hvdim⟩ :
          CubicalSet.Cell X 0) (1 : R) -
        Finsupp.single v' (1 : R) ∈ LinearMap.range (CubicalSet.boundary X R 0) := by
  have hle_i : v i ≤ Q i := ElementaryCube.le_iff_forall_le.mp hv i
  have hv_nd : (v i).isNondegen = false := ElementaryCube.dim_eq_zero_iff.mp hvdim i
  rcases (v i).eq_point_or_unit with ⟨b, hvi⟩ | ⟨b, hvi⟩
  swap; · simp [hvi] at hv_nd
  rcases (Q i).eq_point_or_unit with ⟨a, hQi⟩ | ⟨a, hQi⟩
  · exfalso
    rw [ElementaryInterval.le_iff_midpoint_mem, hvi, hQi] at hle_i
    simp only [SetLike.mem_coe, ElementaryInterval.midpoint_point,
      ElementaryInterval.mem_point_iff] at hle_i
    have hba : b = a := Int.cast_injective hle_i
    apply hi
    refine ElementaryInterval.ext ?_ ?_
    · change (v i).base = (Q i).lowerFace.base
      rw [hvi, ElementaryInterval.point_base, ElementaryInterval.lowerFace_base, hQi,
        ElementaryInterval.point_base, hba]
    · change (v i).isNondegen = (Q i).lowerFace.isNondegen
      rw [hvi, ElementaryInterval.point_isNondegen, ElementaryInterval.lowerFace_isNondegen]
  · have hmem_i : (v i).midpoint ∈ (Q i : Set ℝ) := ElementaryInterval.le_iff_midpoint_mem.mp hle_i
    rw [hvi, hQi] at hmem_i
    simp only [SetLike.mem_coe, ElementaryInterval.midpoint_point,
      ElementaryInterval.mem_unit_iff] at hmem_i
    have hab : a ≤ b := Int.cast_le.mp hmem_i.1
    have hba1 : b ≤ a + 1 := by exact_mod_cast hmem_i.2
    have hne_ba : b ≠ a := by
      intro heq; subst heq; apply hi
      refine ElementaryInterval.ext ?_ ?_
      · change (v i).base = (Q i).lowerFace.base
        rw [hvi, ElementaryInterval.point_base, ElementaryInterval.lowerFace_base, hQi,
          ElementaryInterval.unit_base]
      · change (v i).isNondegen = (Q i).lowerFace.isNondegen
        rw [hvi, ElementaryInterval.point_isNondegen, ElementaryInterval.lowerFace_isNondegen]
    have hb_eq : b = a + 1 := by omega
    let eCube : ElementaryCube ι := ⟨Function.update v.coord i (Q i)⟩
    have heCube_le : eCube ≤ Q := by
      rw [ElementaryCube.le_iff_forall_le]
      intro j
      by_cases hji : j = i
      · subst hji; change Function.update v.coord j (Q j) j ≤ Q j; rw [Function.update_self]
      · change Function.update v.coord i (Q i) j ≤ Q j
        rw [Function.update_of_ne hji]
        exact ElementaryCube.le_iff_forall_le.mp hv j
    have heCube_ff : eCube.freeFinset = {i} := by
      ext j
      rw [ElementaryCube.mem_freeFinset_iff, Finset.mem_singleton]
      by_cases hji : j = i
      · subst hji
        change (Function.update v.coord j (Q j) j).isNondegen = true ↔ j = j
        rw [Function.update_self, hQi]
        simp
      · change (Function.update v.coord i (Q i) j).isNondegen = true ↔ j = i
        rw [Function.update_of_ne hji, ElementaryCube.dim_eq_zero_iff.mp hvdim j]
        simp [hji]
    have heCube_dim : eCube.dim = 1 := by
      rw [ElementaryCube.dim_def, heCube_ff, Finset.card_singleton]
    let eCell : CubicalSet.Cell X 1 :=
      ⟨eCube, (ElementaryCube.le_iff_subset.mp heCube_le).trans hQ, heCube_dim⟩
    have hi_ff : i ∈ eCell.cube.freeFinset := heCube_ff ▸ Finset.mem_singleton_self i
    have hft : (CubicalSet.facetCell eCell hi_ff true).cube = v := by
      refine ElementaryCube.ext fun j ↦ ?_
      rw [CubicalSet.coe_facetCell]
      by_cases hji : j = i
      · subst hji
        rw [ElementaryCube.facet_apply_self]
        change (Function.update v.coord j (Q j) j).upperFace = v j
        rw [Function.update_self, hQi, hvi, hb_eq]
        rfl
      · rw [ElementaryCube.facet_apply_of_ne hji]
        change Function.update v.coord i (Q i) j = v j
        exact Function.update_of_ne hji _ v.coord
    let v' : CubicalSet.Cell X 0 := CubicalSet.facetCell eCell hi_ff false
    refine ⟨v', ?_, ?_, ?_, ⟨Finsupp.single eCell 1, ?_⟩⟩
    · rw [CubicalSet.coe_facetCell, ElementaryCube.facet_apply_self]
      change (Function.update v.coord i (Q i) i).lowerFace = (Q i).lowerFace
      rw [Function.update_self]
    · intro j hji
      rw [CubicalSet.coe_facetCell, ElementaryCube.facet_apply_of_ne hji]
      change Function.update v.coord i (Q i) j = v j
      exact Function.update_of_ne hji _ v.coord
    · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
      · rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, fun heqj ↦ hj.2 ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [CubicalSet.coe_facetCell, ElementaryCube.facet_apply_self]
          change (Function.update v.coord j (Q j) j).lowerFace = (Q j).lowerFace
          rw [Function.update_self]
        · have hveq : v'.cube j = v j := by
            rw [CubicalSet.coe_facetCell, ElementaryCube.facet_apply_of_ne hji]
            change Function.update v.coord i (Q i) j = v j
            exact Function.update_of_ne hji _ v.coord
          exact hveq.trans heqj
      · have hi_mem : i ∈ Finset.univ.filter (fun j ↦ v j ≠ Q.lowerVertex j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [← heq, Finset.mem_filter] at hi_mem
        apply hi_mem.2
        rw [CubicalSet.coe_facetCell, ElementaryCube.facet_apply_self]
        change (Function.update v.coord i (Q i) i).lowerFace = (Q i).lowerFace
        rw [Function.update_self]
    · rw [CubicalSet.boundary_single, one_smul, CubicalSet.boundaryCell_def]
      rw [Finset.sum_eq_single ⟨i, hi_ff⟩
        (fun x _ hne ↦ (hne (Subtype.ext (Finset.mem_singleton.mp (heCube_ff ▸ x.2)))).elim)
        (fun h ↦ (h (Finset.mem_attach _ _)).elim)]
      dsimp only
      rw [show CubicalComplex.coordPos eCell.cube.freeFinset i = 0 by
        rw [heCube_ff, CubicalComplex.coordPos_singleton_self], pow_zero, one_smul,
        show CubicalSet.facetCell eCell hi_ff true =
          ⟨v, (ElementaryCube.le_iff_subset.mp hv).trans hQ, hvdim⟩ from CubicalSet.Cell.ext hft]

private lemma diff_lowerVertex_mem_range {X : Set (EuclideanSpace ℝ ι)} (R : Type v) [Ring R]
    {Q : ElementaryCube ι} (hQ : (Q : Set (EuclideanSpace ℝ ι)) ⊆ X) :
    ∀ n : ℕ, ∀ (v : CubicalSet.Cell X 0), v.cube ≤ Q →
      (Finset.univ.filter fun j ↦ v.cube j ≠ Q.lowerVertex j).card = n →
      Finsupp.single v (1 : R) -
        Finsupp.single (⟨Q.lowerVertex, (ElementaryCube.le_iff_subset.mp Q.lowerVertex_le).trans hQ,
          Q.dim_lowerVertex⟩ : CubicalSet.Cell X 0) 1 ∈
        LinearMap.range (CubicalSet.boundary X R 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hvQ hcard
    by_cases hn : n = 0
    · subst hn
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      have heq : v = ⟨Q.lowerVertex, (ElementaryCube.le_iff_subset.mp Q.lowerVertex_le).trans hQ,
          Q.dim_lowerVertex⟩ := by
        refine CubicalSet.Cell.ext (ElementaryCube.ext fun j ↦ ?_)
        by_contra hne
        exact hcard (Finset.mem_univ j) hne
      rw [heq, sub_self]
      exact Submodule.zero_mem _
    · have hne : (Finset.univ.filter fun j ↦ v.cube j ≠ Q.lowerVertex j).Nonempty :=
        Finset.card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero hn)
      obtain ⟨i, hi⟩ := hne
      rw [Finset.mem_filter] at hi
      obtain ⟨v', hv'i, hv'j, hlt, hstep⟩ := oneCell_coord_step R hQ hvQ v.dim_coe hi.2
      have hv'Q : v'.cube ≤ Q := by
        rw [ElementaryCube.le_iff_forall_le]
        intro j
        by_cases hji : j = i
        · subst hji; rw [hv'i]
          exact ElementaryCube.le_iff_forall_le.mp Q.lowerVertex_le j
        · rw [hv'j j hji]
          exact ElementaryCube.le_iff_forall_le.mp hvQ j
      have hih := ih _ (hcard ▸ hlt) v' hv'Q rfl
      have hsum := LinearMap.range (CubicalSet.boundary X R 0) |>.add_mem hstep hih
      convert hsum using 1
      abel

/-- If `X` is a connected cubical set, then `im ∂_0 = ker ε` in `C_0(X; R)` over any ring `R`. -/
theorem IsCubicalSet.range_boundary_zero_eq_ker_augmentation_of_isConnected
    {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X) (hconn : IsConnected X)
    (R : Type v) [Ring R] :
    LinearMap.range (CubicalSet.boundary X R 0) = LinearMap.ker (CubicalSet.augmentation X R) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr (CubicalSet.augmentation_comp_boundary X R)) ?_
  obtain ⟨v₀cube, hv₀mem, hv₀dim⟩ := hX.exists_vertex_mem hconn.nonempty
  let v₀ : CubicalSet.Cell X 0 := ⟨v₀cube, hv₀mem, hv₀dim⟩
  have hdiff : ∀ v : CubicalSet.Cell X 0,
      Finsupp.single v (1 : R) - Finsupp.single v₀ (1 : R) ∈
        LinearMap.range (CubicalSet.boundary X R 0) := by
    intro v
    have hchain := hX.cubeChainRel_of_isConnected hconn v₀.mem v.mem
    have hlow : ∀ {A B : ElementaryCube ι} (hA : (A : Set (EuclideanSpace ℝ ι)) ⊆ X)
        (hB : (B : Set (EuclideanSpace ℝ ι)) ⊆ X),
        IsCubicalSet.CubeChainRel X A B →
        Finsupp.single (⟨B.lowerVertex,
              (ElementaryCube.le_iff_subset.mp B.lowerVertex_le).trans hB,
              B.dim_lowerVertex⟩ : CubicalSet.Cell X 0) (1 : R) -
          Finsupp.single (⟨A.lowerVertex,
              (ElementaryCube.le_iff_subset.mp A.lowerVertex_le).trans hA,
              A.dim_lowerVertex⟩ : CubicalSet.Cell X 0) (1 : R) ∈
          LinearMap.range (CubicalSet.boundary X R 0) := by
      intro A B hA hB hAB
      induction hAB with
      | refl =>
        rw [sub_self]
        exact Submodule.zero_mem _
      | @tail B C _hAB hBC ih =>
        obtain ⟨hB', hC', z, hzB, hzC⟩ := hBC
        have hih := ih hB'
        have hne_inter : (B.inter? C).isSome = true := by
          by_contra hnone
          have hnone' : B.inter? C = none := by
            cases hbc : B.inter? C with
            | none => rfl
            | some _ => simp [hbc] at hnone
          have hcoe := B.coe_inter? C
          rw [hnone', Option.elim_none] at hcoe
          exact (hcoe ▸ ⟨hzB, hzC⟩ : z ∈ (∅ : Set (EuclideanSpace ℝ ι)))
        obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hne_inter
        have hKB : K ≤ B := by
          rw [ElementaryCube.le_iff_subset]
          intro y hy
          have hcoe := B.coe_inter? C
          rw [hK, Option.elim_some] at hcoe
          exact (hcoe ▸ hy).1
        have hKC : K ≤ C := by
          rw [ElementaryCube.le_iff_subset]
          intro y hy
          have hcoe := B.coe_inter? C
          rw [hK, Option.elim_some] at hcoe
          exact (hcoe ▸ hy).2
        have hK_mem : (K : Set (EuclideanSpace ℝ ι)) ⊆ X :=
          (ElementaryCube.le_iff_subset.mp hKB).trans hB'
        let w : CubicalSet.Cell X 0 :=
          ⟨K.lowerVertex, (ElementaryCube.le_iff_subset.mp K.lowerVertex_le).trans hK_mem,
            K.dim_lowerVertex⟩
        have hwB := diff_lowerVertex_mem_range R hB' _ w (K.lowerVertex_le.trans hKB) rfl
        have hwC := diff_lowerVertex_mem_range R hC' _ w (K.lowerVertex_le.trans hKC) rfl
        have hCB : Finsupp.single (⟨C.lowerVertex,
              (ElementaryCube.le_iff_subset.mp C.lowerVertex_le).trans hC',
              C.dim_lowerVertex⟩ : CubicalSet.Cell X 0) (1 : R) -
            Finsupp.single (⟨B.lowerVertex,
              (ElementaryCube.le_iff_subset.mp B.lowerVertex_le).trans hB',
              B.dim_lowerVertex⟩ : CubicalSet.Cell X 0) (1 : R) ∈
            LinearMap.range (CubicalSet.boundary X R 0) := by
          have hsub := Submodule.sub_mem _ hwB hwC
          convert hsub using 1
          abel
        have htot := Submodule.add_mem _ hCB hih
        convert htot using 1
        abel
    have hch := hlow v₀.mem v.mem hchain
    have hv₀eq : v₀ = ⟨v₀cube.lowerVertex,
        (ElementaryCube.le_iff_subset.mp v₀cube.lowerVertex_le).trans hv₀mem,
        v₀cube.dim_lowerVertex⟩ :=
      CubicalSet.Cell.ext (ElementaryCube.eq_lowerVertex_of_dim_eq_zero hv₀dim)
    have hveq : v = ⟨v.cube.lowerVertex,
        (ElementaryCube.le_iff_subset.mp v.cube.lowerVertex_le).trans v.mem,
        v.cube.dim_lowerVertex⟩ :=
      CubicalSet.Cell.ext (ElementaryCube.eq_lowerVertex_of_dim_eq_zero v.dim_coe)
    rw [← hv₀eq, ← hveq] at hch
    exact hch
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hsum_supp : z = ∑ v ∈ z.support, z v • Finsupp.single v (1 : R) := by
    calc
      z = z.sum Finsupp.single := (Finsupp.sum_single z).symm
      _ = ∑ v ∈ z.support, z v • Finsupp.single v (1 : R) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have haug_sum : ∑ v ∈ z.support, z v = 0 := by
    have h0 := congrArg (CubicalSet.augmentation X R) hsum_supp
    rw [hz, map_sum] at h0
    simp only [map_smul, CubicalSet.augmentation_single, smul_eq_mul, mul_one] at h0
    exact h0.symm
  have hdecomp :
      z = ∑ v ∈ z.support, z v • (Finsupp.single v (1 : R) - Finsupp.single v₀ (1 : R)) := by
    calc
      z = ∑ v ∈ z.support, z v • Finsupp.single v (1 : R) := hsum_supp
      _ = ∑ v ∈ z.support, z v • Finsupp.single v (1 : R) -
            (∑ v ∈ z.support, z v) • Finsupp.single v₀ (1 : R) := by
          rw [haug_sum, zero_smul, sub_zero]
      _ = ∑ v ∈ z.support, (z v • Finsupp.single v (1 : R) - z v • Finsupp.single v₀ (1 : R)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_smul]
      _ = ∑ v ∈ z.support, z v • (Finsupp.single v (1 : R) - Finsupp.single v₀ (1 : R)) := by
          refine Finset.sum_congr rfl fun v _ ↦ (smul_sub _ _ _).symm
  rw [hdecomp]
  exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (hdiff v)

/-- Converse: if a nonempty cubical set `X` satisfies `im ∂_0 = ker ε` over `ℤ`, then `X` is
connected. -/
theorem IsCubicalSet.isConnected_of_range_boundary_zero_eq_ker_augmentation
    {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X) (hne : X.Nonempty)
    (hrange : LinearMap.range (CubicalSet.boundary X ℤ 0) =
      LinearMap.ker (CubicalSet.augmentation X ℤ)) :
    IsConnected X := by
  refine ⟨hne, (isPreconnected_iff_subset_of_fully_disjoint_closed hX.isClosed).mpr ?_⟩
  intro U₁ U₂ hU₁ hU₂ hcov hdisj
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hnot₁, hnot₂⟩
  rw [Set.not_subset] at hnot₁ hnot₂
  obtain ⟨x₁, hx₁X, hx₁U₁⟩ := hnot₁
  obtain ⟨x₂, hx₂X, hx₂U₂⟩ := hnot₂
  have hx₁U₂ : x₁ ∈ U₂ := (hcov hx₁X).resolve_left hx₁U₁
  have hx₂U₁ : x₂ ∈ U₁ := (hcov hx₂X).resolve_right hx₂U₂
  have pickVertex (x : EuclideanSpace ℝ ι) (hx : x ∈ X) :
      ∃ Q : ElementaryCube ι, (Q : Set (EuclideanSpace ℝ ι)) ⊆ X ∧ x ∈ Q := by
    have hx' := hx
    rw [← hX.biUnion_cubes, Set.mem_iUnion₂] at hx'
    obtain ⟨Q, hQ, hxQ⟩ := hx'
    exact ⟨Q, hX.mem_cubes_iff.mp hQ, hxQ⟩
  obtain ⟨Q₁, hQ₁sub, hx₂Q₁⟩ := pickVertex x₂ hx₂X
  obtain ⟨Q₂, hQ₂sub, hx₁Q₂⟩ := pickVertex x₁ hx₁X
  have hQ₁_sub_U₁ : (Q₁ : Set (EuclideanSpace ℝ ι)) ⊆ U₁ := by
    have h := (isPreconnected_iff_subset_of_fully_disjoint_closed Q₁.isClosed).mp
      Q₁.isConnected.isPreconnected U₁ U₂ hU₁ hU₂ (hQ₁sub.trans hcov) hdisj
    refine h.resolve_right fun hQ₁U₂ ↦ ?_
    exact Set.disjoint_left.mp hdisj hx₂U₁ (hQ₁U₂ hx₂Q₁)
  have hQ₂_sub_U₂ : (Q₂ : Set (EuclideanSpace ℝ ι)) ⊆ U₂ := by
    have h := (isPreconnected_iff_subset_of_fully_disjoint_closed Q₂.isClosed).mp
      Q₂.isConnected.isPreconnected U₁ U₂ hU₁ hU₂ (hQ₂sub.trans hcov) hdisj
    refine h.resolve_left fun hQ₂U₁ ↦ ?_
    exact Set.disjoint_left.mp hdisj (hQ₂U₁ hx₁Q₂) hx₁U₂
  let v₁ : CubicalSet.Cell X 0 :=
    ⟨Q₁.lowerVertex, (ElementaryCube.le_iff_subset.mp Q₁.lowerVertex_le).trans hQ₁sub,
      Q₁.dim_lowerVertex⟩
  let v₂ : CubicalSet.Cell X 0 :=
    ⟨Q₂.lowerVertex, (ElementaryCube.le_iff_subset.mp Q₂.lowerVertex_le).trans hQ₂sub,
      Q₂.dim_lowerVertex⟩
  have hker : Finsupp.single v₁ (1 : ℤ) - Finsupp.single v₂ (1 : ℤ) ∈
      LinearMap.ker (CubicalSet.augmentation X ℤ) := by
    rw [LinearMap.mem_ker, map_sub, CubicalSet.augmentation_single,
      CubicalSet.augmentation_single, sub_self]
  rw [← hrange] at hker
  obtain ⟨w, hw⟩ := hker
  classical
  let augU₁ : CubicalSet.Chain X ℤ 0 →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun v ↦ if v.cube.midpoint ∈ U₁ then 1 else 0
  have hcomp_zero : augU₁.comp (CubicalSet.boundary X ℤ 0) = 0 := by
    refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      CubicalSet.boundary_single, one_smul, CubicalSet.boundaryCell_def, map_sum, map_zsmul,
      map_sub]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have he_conn := (isPreconnected_iff_subset_of_fully_disjoint_closed e.cube.isClosed).mp
      e.cube.isConnected.isPreconnected U₁ U₂ hU₁ hU₂ (e.mem.trans hcov) hdisj
    have hft_mem : (CubicalSet.facetCell e i.2 true).cube.midpoint ∈ (e.cube : Set _) :=
      (ElementaryCube.le_iff_subset.mp (e.cube.facet_le i.1 true))
        (e.cube.facet i.1 true).midpoint_mem
    have hff_mem : (CubicalSet.facetCell e i.2 false).cube.midpoint ∈ (e.cube : Set _) :=
      (ElementaryCube.le_iff_subset.mp (e.cube.facet_le i.1 false))
        (e.cube.facet i.1 false).midpoint_mem
    rcases he_conn with heU₁ | heU₂
    · have h1 : (e.cube.facet i.1 true).midpoint ∈ U₁ := heU₁ hft_mem
      have h0 : (e.cube.facet i.1 false).midpoint ∈ U₁ := heU₁ hff_mem
      simp [augU₁, h1, h0]
    · have h1 : (e.cube.facet i.1 true).midpoint ∉ U₁ :=
        fun h ↦ Set.disjoint_left.mp hdisj h (heU₂ hft_mem)
      have h0 : (e.cube.facet i.1 false).midpoint ∉ U₁ :=
        fun h ↦ Set.disjoint_left.mp hdisj h (heU₂ hff_mem)
      simp [augU₁, h1, h0]
  have hLHS : augU₁ (CubicalSet.boundary X ℤ 0 w) = 0 := LinearMap.congr_fun hcomp_zero w
  have hv₁U₁ : v₁.cube.midpoint ∈ U₁ :=
    hQ₁_sub_U₁ ((ElementaryCube.le_iff_subset.mp Q₁.lowerVertex_le) Q₁.lowerVertex.midpoint_mem)
  have hv₂U₁ : v₂.cube.midpoint ∉ U₁ := fun h ↦
    Set.disjoint_left.mp hdisj h
      (hQ₂_sub_U₂ ((ElementaryCube.le_iff_subset.mp Q₂.lowerVertex_le) Q₂.lowerVertex.midpoint_mem))
  have hRHS : augU₁ (Finsupp.single v₁ (1 : ℤ) - Finsupp.single v₂ (1 : ℤ)) = 1 := by
    simp [augU₁, hv₁U₁, hv₂U₁]
  rw [hw, hRHS] at hLHS
  omega

/-- Equivalence between KMM cubical acyclicity (`IsCubicalAcyclic X`) and integer homological
acyclicity (`IsHomologicallyAcyclic X ℤ`) for every cubical set `X`. -/
theorem IsCubicalSet.isCubicalAcyclic_iff_isHomologicallyAcyclic_int
    {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X) :
    IsCubicalAcyclic X ↔ IsHomologicallyAcyclic X ℤ := by
  constructor
  · rintro ⟨hne, hconn, hpos⟩
    exact ⟨hne, hX.range_boundary_zero_eq_ker_augmentation_of_isConnected hconn ℤ, hpos⟩
  · rintro ⟨hne, hrange, hpos⟩
    exact ⟨hne, hX.isConnected_of_range_boundary_zero_eq_ker_augmentation hne hrange, hpos⟩

omit [LinearOrder ι] in
private noncomputable def chainIntToRat (X : Set (EuclideanSpace ℝ ι)) (k : ℕ) :
    CubicalSet.Chain X ℤ k →ₗ[ℤ] CubicalSet.Chain X ℚ k :=
  Finsupp.mapRange.linearMap (Int.castAddHom ℚ).toIntLinearMap

omit [LinearOrder ι] in
private lemma chainIntToRat_injective (X : Set (EuclideanSpace ℝ ι)) (k : ℕ) :
    Function.Injective (chainIntToRat X k) := by
  intro w₁ w₂ h
  ext c
  have hc := DFunLike.congr_fun h c
  change (w₁ c : ℚ) = (w₂ c : ℚ) at hc
  exact Int.cast_injective hc

private lemma boundary_rat_chainIntToRat (X : Set (EuclideanSpace ℝ ι)) (k : ℕ)
    (w : CubicalSet.Chain X ℤ (k + 1)) :
    CubicalSet.boundary X ℚ k (chainIntToRat X (k + 1) w) =
      chainIntToRat X k (CubicalSet.boundary X ℤ k w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single c r =>
    have hsingle : chainIntToRat X (k + 1) (Finsupp.single c r) = Finsupp.single c (r : ℚ) := by
      ext d; simp [chainIntToRat]
    rw [hsingle, CubicalSet.boundary_single, CubicalSet.boundary_single]
    have hbd :
        CubicalSet.boundaryCell X ℚ c = chainIntToRat X k (CubicalSet.boundaryCell X ℤ c) := by
      simp only [CubicalSet.boundaryCell_def, map_sum, map_zsmul, map_sub]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      ext d
      simp [chainIntToRat]
    rw [hbd, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem subsingleton_homology_rat_of_int {X : Set (EuclideanSpace ℝ ι)} {k : ℕ}
    (hZ : Subsingleton (CubicalSet.Homology X ℤ (k + 1))) :
    Subsingleton (CubicalSet.Homology X ℚ (k + 1)) := by
  classical
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦ ?_)
  rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  change z ∈ LinearMap.ker (CubicalSet.boundary X ℚ k) at hz
  rw [LinearMap.mem_ker] at hz
  let D : ℕ := z.support.prod fun c ↦ (z c).den
  have hDpos : 0 < D := Finset.prod_pos fun c _ ↦ (z c).pos
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  let w : CubicalSet.Chain X ℤ (k + 1) :=
    Finsupp.onFinset z.support
      (fun c ↦ if c ∈ z.support then
        ((z.support.erase c).prod (fun b ↦ (z b).den) : ℤ) * (z c).num else 0)
      (fun c hc ↦ by by_contra hnot; simp [hnot] at hc)
  have hw_rat : chainIntToRat X (k + 1) w = (D : ℚ) • z := by
    ext c
    simp only [chainIntToRat, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.onFinset_apply, w]
    by_cases hc : c ∈ z.support
    · rw [ite_eq_left hc]
      have hprod : D = (z.support.erase c).prod (fun b ↦ (z b).den) * (z c).den := by
        dsimp only [D]
        rw [← Finset.mul_prod_erase z.support (fun b ↦ (z b).den) hc, mul_comm]
      have hq : ((z c).den : ℚ) * z c = ((z c).num : ℚ) := by
        calc
          ((z c).den : ℚ) * z c = ((z c).den : ℚ) * (((z c).num : ℚ) / ((z c).den : ℚ)) := by
            rw [(z c).num_div_den]
          _ = ((z c).num : ℚ) := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (z c).den_ne_zero)
      push_cast
      rw [hprod]
      push_cast
      rw [mul_assoc, hq]
    · rw [ite_eq_right hc, Int.cast_zero, Finsupp.notMem_support_iff.mp hc, mul_zero]
  have hw_ker : CubicalSet.boundary X ℤ k w = 0 := by
    apply chainIntToRat_injective X k
    rw [← boundary_rat_chainIntToRat, hw_rat, map_smul, hz, smul_zero, map_zero]
  have hker_le :
      LinearMap.ker (CubicalSet.boundary X ℤ k) ≤
        LinearMap.range (CubicalSet.boundary X ℤ (k + 1)) := by
    intro y hy
    have hq : (⟨y, hy⟩ : LinearMap.ker (CubicalSet.outBoundary X ℤ (k + 1))) ∈
        (LinearMap.range (CubicalSet.boundary X ℤ (k + 1))).comap
          (LinearMap.ker (CubicalSet.outBoundary X ℤ (k + 1))).subtype := by
      rw [Submodule.Quotient.subsingleton_iff.mp hZ]
      exact Submodule.mem_top
    exact hq
  obtain ⟨u, hu⟩ := hker_le (LinearMap.mem_ker.mpr hw_ker)
  refine ⟨(D : ℚ)⁻¹ • chainIntToRat X (k + 2) u, ?_⟩
  rw [map_smul, boundary_rat_chainIntToRat, hu, hw_rat, smul_smul, inv_mul_cancel₀ hDne, one_smul]

/-- An acyclic cubical set `X` is homologically acyclic over `ℚ`. -/
theorem IsCubicalSet.isHomologicallyAcyclic_rat_of_isCubicalAcyclic
    {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X) (hacyc : IsCubicalAcyclic X) :
    IsHomologicallyAcyclic X ℚ :=
  ⟨hacyc.1, hX.range_boundary_zero_eq_ker_augmentation_of_isConnected hacyc.2.1 ℚ,
    fun k ↦ subsingleton_homology_rat_of_int (hacyc.2.2 k)⟩

/-- Any acyclic cubical set `X` has cubical Euler characteristic `χ(X) = 1`. -/
theorem IsCubicalSet.eulerChar_eq_one_of_isCubicalAcyclic
    {X : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X) (hacyc : IsCubicalAcyclic X) :
    CubicalSet.eulerChar X = 1 := by
  have hrat := hX.isHomologicallyAcyclic_rat_of_isCubicalAcyclic hacyc
  rw [CubicalSet.eulerChar_eq_sum_bettiNumber hX ℚ]
  obtain ⟨vcube, hvmem, hvdim⟩ := hX.exists_vertex_mem hacyc.1
  let v₀ : CubicalSet.Cell X 0 := ⟨vcube, hvmem, hvdim⟩
  have hb0 : CubicalSet.bettiNumber X ℚ 0 = 1 := by
    rw [CubicalSet.bettiNumber_def,
      (CubicalSet.homologyZeroEquivOfRangeEqKerAugmentation ℚ v₀ hrat.2.1).finrank_eq,
      Module.finrank_self]
  have hb_pos : ∀ n ∈ (Finset.range (Fintype.card ι + 1)).erase 0,
      (-1 : ℤ) ^ n * (CubicalSet.bettiNumber X ℚ n : ℤ) = 0 := by
    intro n hn
    rw [Finset.mem_erase] at hn
    cases n with
    | zero => exact (hn.1 rfl).elim
    | succ m =>
      have : Subsingleton (CubicalSet.Homology X ℚ (m + 1)) := hrat.2.2 m
      rw [CubicalSet.bettiNumber_def, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos _)),
    Finset.sum_eq_zero hb_pos, add_zero, hb0, pow_zero, Nat.cast_one, mul_one]

end ConnectednessBridge

end AcyclicityDefs

end PaperLib
