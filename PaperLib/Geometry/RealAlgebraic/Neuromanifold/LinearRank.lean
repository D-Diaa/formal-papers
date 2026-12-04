module

public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.Geometry.Neuromanifold.MLP.Linear
public import TauCeti.Geometry.Neuromanifold.MLP.Polynomial
public import TauCeti.Geometry.Neuromanifold.Polynomial.Neurovariety
public import TauCeti.LinearAlgebra.Matrix.Rank

import TauCeti.Geometry.Neuromanifold.MLP.Composition
import TauCeti.Geometry.Neuromanifold.MLP.Congr

/-!
# Deep Linear Networks, Bottleneck Width, and Determinantal Neurovarieties

This module develops the algebraic geometry and matrix-rank expressivity of deep linear multilayer
perceptrons over semirings and fields:

- Bottleneck width (`MLPSpec.bottleneckWidth`) and non-bottlenecked architectures
  (`MLPSpec.IsNonBottlenecked`), bounded-rank matrix and coordinate loci (`boundedRankMatrixLocus`,
  `boundedRankCoordLocus`), and the effective matrix and coordinate maps of a linear network
  (`MLPSpec.linearMatrixMap`, `MLPSpec.linearMatrixCoords`).
- Rank propagation along partial weight products (`MLPSpec.rank_weightProduct_le_width`,
  `MLPSpec.rank_linearMatrixMap_le_bottleneckWidth`), exact characterization of the matrix image,
  bias-free and affine neuromanifolds, and ambient surjectivity of deep linear networks over fields
  (`MLPSpec.range_linearMatrixMap_zero`, `MLPSpec.range_linearMatrixMap_succ`,
  `MLPSpec.realizedFunctions_realizeWeights_linear_succ`,
  `MLPSpec.realizedFunctions_realize_linear_succ`, `MLPSpec.surjective_linearMatrixMap_succ_iff`).
- Determinantal zero-locus identification (`boundedRankCoordLocus_eq_zeroLocus_determinantalIdeal`),
  Zariski closedness of both the matrix-entry image and (over infinite fields) the bounded-degree
  polynomial coefficient image, Nullstellensatz radical identification over algebraically closed
  fields, concrete separation witnesses on $d = (2, 1, 2)$, and primality of the linear
  neurovariety vanishing ideal via the symbolic weight-product matrix
  (`MLPSpec.symbolicLinearMatrix`, `MLPSpec.isPrime_vanishingIdeal_neurovariety_linearMatrixCoords`,
  `MLPSpec.isPrime_radical_determinantalIdeal_bottleneckWidth`).

## Main declarations

- `PaperLib.Neuromanifold.MLPSpec.bottleneckWidth`,
  `PaperLib.Neuromanifold.MLPSpec.IsNonBottlenecked`: minimum layer width $r_{\min}(d)$ and
  non-bottlenecked predicate $\min(d_0, d_L) \le r_{\min}(d)$.
- `PaperLib.Neuromanifold.boundedRankMatrixLocus`,
  `PaperLib.Neuromanifold.boundedRankCoordLocus`,
  `PaperLib.Neuromanifold.MLPSpec.linearMatrixMap`,
  `PaperLib.Neuromanifold.MLPSpec.linearMatrixCoords`: determinantal loci and effective matrix maps.
- `PaperLib.Neuromanifold.MLPSpec.rank_weightProduct_le_width`,
  `PaperLib.Neuromanifold.MLPSpec.range_linearMatrixMap_succ`,
  `PaperLib.Neuromanifold.MLPSpec.realizedFunctions_realizeWeights_linear_succ`,
  `PaperLib.Neuromanifold.MLPSpec.realizedFunctions_realize_linear_succ`,
  `PaperLib.Neuromanifold.MLPSpec.surjective_linearMatrixMap_succ_iff`: rank propagation, matrix
  image, functional neuromanifolds, and surjectivity criterion.
- `PaperLib.Neuromanifold.boundedRankCoordLocus_eq_zeroLocus_determinantalIdeal`,
  `PaperLib.Neuromanifold.MLPSpec.neurovariety_linearMatrixCoords_succ`,
  `PaperLib.Neuromanifold.MLPSpec.isAlgebraicImage_linearMatrixCoords_succ`,
  `PaperLib.Neuromanifold.MLPSpec.isAlgebraicImage_polynomialCoefficientCoordinates_linear_succ`,
  `PaperLib.Neuromanifold.MLPSpec.exists_linearMap_bijOn_neurovariety_polynomialCoords_linear_succ`,
  `PaperLib.Neuromanifold.MLPSpec.vanishingIdeal_neurovariety_linearMatrixCoords_succ`:
  Zariski closedness, polynomial presentation transfer, and determinantal radical ideal.
- `PaperLib.Neuromanifold.MLPSpec.symbolicLinearMatrix`,
  `PaperLib.Neuromanifold.MLPSpec.isPrime_vanishingIdeal_neurovariety_linearMatrixCoords`,
  `PaperLib.Neuromanifold.MLPSpec.isPrime_radical_determinantalIdeal_bottleneckWidth`:
  symbolic matrix product and primality of the linear neurovariety vanishing ideal.

## References

- J. Kileel, M. Trager, and J. Bruna, "On the Expressive Power of Deep Polynomial Neural Networks,"
  *Advances in Neural Information Processing Systems* 32 (2019), arXiv:1905.12207.
- K. Kohn, T. Merkh, G. Montúfar, and M. Trager, "Geometry of Linear Convolutional Networks,"
  *SIAM Journal on Applied Algebra and Geometry* 6 (2022), no. 3, 368–406,
  DOI `10.1137/21m1441183`.
- J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics 128,
  American Mathematical Society, 2011, DOI `10.1090/gsm/128`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag,
  New York, 1977, DOI `10.1007/978-1-4757-3849-0`.
-/

public section

open Matrix MvPolynomial TauCeti.Neuromanifold

namespace PaperLib.Neuromanifold

/-! ### Bounded-Rank Matrix and Coordinate Loci -/

section BoundedRankLocus

/-- The bounded-rank matrix locus (determinantal locus) of `O × I` matrices over `K` of rank at
most `r`. -/
def boundedRankMatrixLocus (K O I : Type*) [CommSemiring K] [Fintype I] (r : ℕ) :
    Set (Matrix O I K) :=
  {M | M.rank ≤ r}

/-- Explicit set-builder formula for `boundedRankMatrixLocus`. -/
theorem boundedRankMatrixLocus_def (K O I : Type*) [CommSemiring K] [Fintype I] (r : ℕ) :
    boundedRankMatrixLocus K O I r = {M | M.rank ≤ r} := (rfl)

/-- The flattened coordinate locus in `O × I → K` consisting of uncurried entry maps of matrices
in `boundedRankMatrixLocus K O I r`. -/
def boundedRankCoordLocus (K O I : Type*) [CommSemiring K] [Fintype I] (r : ℕ) :
    Set (O × I → K) :=
  Function.uncurry '' boundedRankMatrixLocus K O I r

/-- Explicit image formula for `boundedRankCoordLocus`. -/
theorem boundedRankCoordLocus_def (K O I : Type*) [CommSemiring K] [Fintype I] (r : ℕ) :
    boundedRankCoordLocus K O I r = Function.uncurry '' boundedRankMatrixLocus K O I r := (rfl)

variable {K O I : Type*} [CommSemiring K] [Fintype I]

/-- A matrix belongs to `boundedRankMatrixLocus K O I r` if and only if its rank is at most `r`. -/
@[simp, grind =]
theorem mem_boundedRankMatrixLocus_iff {r : ℕ} {M : Matrix O I K} :
    M ∈ boundedRankMatrixLocus K O I r ↔ M.rank ≤ r := Iff.rfl

/-- Monotonicity of `boundedRankMatrixLocus` in the rank bound `r`. -/
theorem boundedRankMatrixLocus_mono {r s : ℕ} (hrs : r ≤ s) :
    boundedRankMatrixLocus K O I r ⊆ boundedRankMatrixLocus K O I s :=
  fun _ hM ↦ hM.trans hrs

/-- Over a nontrivial commutative semiring, `0` lies in `boundedRankMatrixLocus` for every `r`. -/
theorem zero_mem_boundedRankMatrixLocus [Nontrivial K] (r : ℕ) :
    (0 : Matrix O I K) ∈ boundedRankMatrixLocus K O I r := by simp

/-- When the rank bound `r` is at least `min |O| |I|` over a commutative semiring satisfying the
strong rank condition, `boundedRankMatrixLocus K O I r` is the whole matrix space. -/
theorem eq_univ_of_min_card_le [StrongRankCondition K] [Fintype O] {r : ℕ}
    (hr : min (Fintype.card O) (Fintype.card I) ≤ r) :
    boundedRankMatrixLocus K O I r = Set.univ := by
  ext M
  simp only [mem_boundedRankMatrixLocus_iff, Set.mem_univ, iff_true]
  rcases le_total (Fintype.card O) (Fintype.card I) with hOI | hIO
  · rw [min_eq_left hOI] at hr
    exact M.rank_le_card_height.trans hr
  · rw [min_eq_right hIO] at hr
    exact M.rank_le_card_width.trans hr

/-- A coordinate vector `c : O × I → K` belongs to `boundedRankCoordLocus K O I r` if and only if
the corresponding curried matrix has rank at most `r`. -/
@[simp, grind =]
theorem mem_boundedRankCoordLocus_iff {r : ℕ} {c : O × I → K} :
    c ∈ boundedRankCoordLocus K O I r ↔ (Matrix.of (Function.curry c)).rank ≤ r := by
  rw [boundedRankCoordLocus_def]
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact hM
  · intro hc
    exact ⟨Matrix.of (Function.curry c), hc, rfl⟩

/-- Uncurrying a matrix lands in `boundedRankCoordLocus K O I r` if and only if its rank is at most
`r`. -/
theorem uncurry_mem_boundedRankCoordLocus_iff {r : ℕ} {M : Matrix O I K} :
    Function.uncurry M ∈ boundedRankCoordLocus K O I r ↔ M.rank ≤ r :=
  mem_boundedRankCoordLocus_iff

/-- Monotonicity of `boundedRankCoordLocus` in the rank bound `r`. -/
theorem boundedRankCoordLocus_mono {r s : ℕ} (hrs : r ≤ s) :
    boundedRankCoordLocus K O I r ⊆ boundedRankCoordLocus K O I s :=
  Set.image_mono (boundedRankMatrixLocus_mono hrs)

/-- Over a nontrivial commutative semiring, `0` lies in `boundedRankCoordLocus` for every `r`. -/
theorem zero_mem_boundedRankCoordLocus [Nontrivial K] (r : ℕ) :
    (0 : O × I → K) ∈ boundedRankCoordLocus K O I r :=
  ⟨0, zero_mem_boundedRankMatrixLocus r, rfl⟩

end BoundedRankLocus

/-! ### Determinantal Zero-Locus Identification -/

/-- Over any field `K` with finite row index type `O` and `Fintype` column index type `I`, the
flattened bounded-rank coordinate locus of rank at most `r` equals the common zero locus of the
determinantal ideal generated by all `(r + 1) × (r + 1)` generic minors. -/
theorem boundedRankCoordLocus_eq_zeroLocus_determinantalIdeal (K O I : Type*) [Field K]
    [Finite O] [Fintype I] (r : ℕ) :
    boundedRankCoordLocus K O I r =
      MvPolynomial.zeroLocus K (MvPolynomial.determinantalIdeal K O I (Fin (r + 1))) := by
  ext c
  rw [mem_boundedRankCoordLocus_iff, MvPolynomial.determinantalIdeal_eq_span_determinantalMinors,
    MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  constructor
  · intro h p hp
    obtain ⟨row, col, rfl⟩ := MvPolynomial.mem_determinantalMinors.mp hp
    have heval : MvPolynomial.aeval c (Matrix.mvPolynomialMinor K row col) =
        ((Matrix.of (Function.curry c)).submatrix row col).det := by
      simpa [Function.curry_apply] using
        Matrix.aeval_mvPolynomialMinor K (Matrix.of (Function.curry c)) row col
    rw [heval]
    by_cases hrow : Function.Injective row
    · by_cases hcol : Function.Injective col
      · exact h ⟨row, hrow⟩ ⟨col, hcol⟩
      · rw [Function.Injective] at hcol
        push Not at hcol
        obtain ⟨i, j, hij, hne⟩ := hcol
        exact Matrix.det_zero_of_column_eq hne fun k ↦ by simp [hij]
    · rw [Function.Injective] at hrow
      push Not at hrow
      obtain ⟨i, j, hij, hne⟩ := hrow
      exact Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])
  · intro h row col
    have hmem : Matrix.mvPolynomialMinor K (row : Fin (r + 1) → O) (col : Fin (r + 1) → I) ∈
        MvPolynomial.determinantalMinors K O I (Fin (r + 1)) :=
      MvPolynomial.mem_determinantalMinors.mpr ⟨row, col, rfl⟩
    have heval := h _ hmem
    rwa [show c = fun ij : O × I ↦ (Matrix.of (Function.curry c)) ij.1 ij.2 from rfl,
      Matrix.aeval_mvPolynomialMinor] at heval

namespace MLPSpec

open TauCeti.Neuromanifold.MLPSpec

/-! ### Bottleneck Width and Non-Bottlenecked Architectures -/

section BottleneckWidth

/-- The bottleneck width of a width tuple `d : Fin (L + 1) → ℕ`: the minimum width across all
input, hidden, and output layers. -/
def bottleneckWidth {L : ℕ} (d : Fin (L + 1) → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty d

/-- Explicit `Finset.inf'` formula for `bottleneckWidth`. -/
theorem bottleneckWidth_def {L : ℕ} (d : Fin (L + 1) → ℕ) :
    bottleneckWidth d = Finset.univ.inf' Finset.univ_nonempty d := (rfl)

/-- Every layer width is at least the bottleneck width. -/
theorem bottleneckWidth_le {L : ℕ} (d : Fin (L + 1) → ℕ) (i : Fin (L + 1)) :
    bottleneckWidth d ≤ d i :=
  Finset.inf'_le d (Finset.mem_univ i)

/-- A natural number `r` is at most `bottleneckWidth d` if and only if `r ≤ d i` for every layer
`i`. -/
@[grind =]
theorem le_bottleneckWidth_iff {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} :
    r ≤ bottleneckWidth d ↔ ∀ i, r ≤ d i := by
  simp [bottleneckWidth_def]

/-- Some layer attains the bottleneck width. -/
theorem exists_width_eq_bottleneckWidth {L : ℕ} (d : Fin (L + 1) → ℕ) :
    ∃ i : Fin (L + 1), d i = bottleneckWidth d := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  exact ⟨i, hi.symm⟩

/-- At depth `0`, the bottleneck width is the sole layer width `d 0`. -/
@[simp, grind =]
theorem bottleneckWidth_zero (d : Fin 1 → ℕ) : bottleneckWidth d = d 0 :=
  le_antisymm (bottleneckWidth_le d 0) (le_bottleneckWidth_iff.mpr fun i ↦ by rw [Fin.eq_zero i])

/-- Splitting off layer `0` expresses `bottleneckWidth d` as
`min (d 0) (bottleneckWidth (Fin.tail d))`. -/
theorem bottleneckWidth_succ {L : ℕ} (d : Fin (L + 2) → ℕ) :
    bottleneckWidth d = min (d 0) (bottleneckWidth (Fin.tail d)) := by
  apply le_antisymm
  · exact le_min (bottleneckWidth_le d 0)
      (le_bottleneckWidth_iff.mpr fun i ↦ bottleneckWidth_le d i.succ)
  · rw [le_bottleneckWidth_iff]
    intro i
    refine Fin.cases (min_le_left _ _) (fun j ↦ ?_) i
    exact (min_le_right _ _).trans (bottleneckWidth_le (Fin.tail d) j)

/-- Splitting off the output layer expresses `bottleneckWidth d` as
`min (bottleneckWidth (Fin.init d)) (d (Fin.last (L + 1)))`. -/
theorem bottleneckWidth_init_min {L : ℕ} (d : Fin (L + 2) → ℕ) :
    bottleneckWidth d = min (bottleneckWidth (Fin.init d)) (d (Fin.last (L + 1))) := by
  apply le_antisymm
  · exact le_min (le_bottleneckWidth_iff.mpr fun i ↦ bottleneckWidth_le d i.castSucc)
      (bottleneckWidth_le d (Fin.last (L + 1)))
  · rw [le_bottleneckWidth_iff]
    intro i
    refine Fin.lastCases (min_le_right _ _) (fun j ↦ ?_) i
    exact (min_le_left _ _).trans (bottleneckWidth_le (Fin.init d) j)

/-- A width tuple `d : Fin (L + 1) → ℕ` is non-bottlenecked when every layer has width at least
`min (d 0) (d (Fin.last L))`. -/
def IsNonBottlenecked {L : ℕ} (d : Fin (L + 1) → ℕ) : Prop :=
  min (d 0) (d (Fin.last L)) ≤ bottleneckWidth d

/-- Defining inequality for `IsNonBottlenecked`. -/
theorem isNonBottlenecked_def {L : ℕ} (d : Fin (L + 1) → ℕ) :
    IsNonBottlenecked d ↔ min (d 0) (d (Fin.last L)) ≤ bottleneckWidth d := Iff.rfl

/-- A width tuple `d` is non-bottlenecked if and only if every layer width `d i` is at least
`min (d 0) (d (Fin.last L))`. -/
@[grind =]
theorem isNonBottlenecked_iff {L : ℕ} {d : Fin (L + 1) → ℕ} :
    IsNonBottlenecked d ↔ ∀ i, min (d 0) (d (Fin.last L)) ≤ d i :=
  le_bottleneckWidth_iff

/-- For a non-bottlenecked width tuple, the bottleneck width equals `min (d 0) (d (Fin.last L))`. -/
theorem bottleneckWidth_eq_min_of_isNonBottlenecked {L : ℕ} {d : Fin (L + 1) → ℕ}
    (h : IsNonBottlenecked d) :
    bottleneckWidth d = min (d 0) (d (Fin.last L)) :=
  le_antisymm (le_min (bottleneckWidth_le d 0) (bottleneckWidth_le d (Fin.last L))) h

/-- Every single-layer architecture `(d₀, d₁)` is non-bottlenecked. -/
theorem isNonBottlenecked_depth_one (d : Fin 2 → ℕ) : IsNonBottlenecked d :=
  isNonBottlenecked_iff.mpr fun i ↦ by fin_cases i; exacts [min_le_left _ _, min_le_right _ _]

end BottleneckWidth

/-! ### Effective Matrix and Flattened Coordinate Maps of Linear Networks -/

section LinearMatrixMap

/-- The effective matrix `W_L ⋯ W_1` of bias-free weights `w` of `MLPSpec.linear d`, viewed as a
`Fin (d (Fin.last L)) × Fin (d 0)` matrix over `K`. -/
def linearMatrixMap (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 1) → ℕ)
    (w : (linear d : MLPSpec K L).Weights) : Matrix (Fin (d (Fin.last L))) (Fin (d 0)) K :=
  ((linear d).weightProduct w (Fin.last L)).submatrix
    (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)).symm)
    (Fin.cast (congrFun (linear_width (K := K) d) 0).symm)

/-- Explicit submatrix formula relating `linearMatrixMap` to `MLPSpec.weightProduct`. -/
theorem linearMatrixMap_def (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 1) → ℕ)
    (w : (linear d : MLPSpec K L).Weights) :
    linearMatrixMap K d w =
      ((linear d).weightProduct w (Fin.last L)).submatrix
        (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)).symm)
        (Fin.cast (congrFun (linear_width (K := K) d) 0).symm) := (rfl)

/-- Entrywise evaluation of `linearMatrixMap K d w` in terms of `MLPSpec.weightProduct`. -/
@[simp, grind =]
theorem linearMatrixMap_apply (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 1) → ℕ)
    (w : (linear d : MLPSpec K L).Weights) (o : Fin (d (Fin.last L))) (i : Fin (d 0)) :
    linearMatrixMap K d w o i =
      (linear d).weightProduct w (Fin.last L)
        (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)).symm o)
        (Fin.cast (congrFun (linear_width (K := K) d) 0).symm i) := (rfl)

/-- Matrix-vector evaluation of `linearMatrixMap` agrees with `MLPSpec.realizeWeights` up to the
definitional input and output width casts of `MLPSpec.linear d`. -/
theorem mulVec_linearMatrixMap (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 1) → ℕ)
    (w : (linear d : MLPSpec K L).Weights) (x : Fin (d 0) → K) :
    linearMatrixMap K d w *ᵥ x =
      (linear d).realizeWeights w
        (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0)) ∘
      Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)).symm := by
  funext o
  rw [realizeWeights_linear]
  simp only [Function.comp_apply, mulVec, dotProduct, linearMatrixMap_apply]
  let e : Fin ((linear d : MLPSpec K L).width 0) ≃ Fin (d 0) :=
    (Fin.castOrderIso (congrFun (linear_width (K := K) d) 0)).toEquiv
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- At depth `0`, `linearMatrixMap` evaluates to the `d 0 × d 0` identity matrix. -/
@[simp]
theorem linearMatrixMap_zero (K : Type*) [Semiring K] (d : Fin 1 → ℕ)
    (w : (linear d : MLPSpec K 0).Weights) :
    linearMatrixMap K d w = (1 : Matrix (Fin (d 0)) (Fin (d 0)) K) := by
  ext i j
  change (linear d).weightProduct w 0 _ _ = (1 : Matrix (Fin (d 0)) (Fin (d 0)) K) i j
  rw [(linear d).weightProduct_zero]
  simp [Matrix.one_apply, Fin.ext_iff]

/-- At positive depth `L + 1`, zero weights evaluate under `linearMatrixMap` to the zero matrix. -/
@[simp]
theorem linearMatrixMap_succ_zero (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 2) → ℕ) :
    linearMatrixMap K d 0 = 0 := by
  ext o i
  rw [linearMatrixMap_apply]
  change (linear d).weightProduct 0 (Fin.last L).succ _ _ = 0
  rw [(linear d).weightProduct_succ]
  simp

/-- The flattened matrix-entry coordinate map `(o, i) ↦ (linearMatrixMap K d w) o i` of a bias-free
linear network. -/
def linearMatrixCoords (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 1) → ℕ) :
    (linear d : MLPSpec K L).Weights → Fin (d (Fin.last L)) × Fin (d 0) → K :=
  Function.uncurry ∘ linearMatrixMap K d

/-- Explicit composition formula for `linearMatrixCoords`. -/
theorem linearMatrixCoords_def (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 1) → ℕ) :
    linearMatrixCoords K d = Function.uncurry ∘ linearMatrixMap K d := (rfl)

/-- Pointwise evaluation of `linearMatrixCoords K d w` at entry index `p = (o, i)`. -/
@[simp, grind =]
theorem linearMatrixCoords_apply (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 1) → ℕ)
    (w : (linear d : MLPSpec K L).Weights) (p : Fin (d (Fin.last L)) × Fin (d 0)) :
    linearMatrixCoords K d w p = linearMatrixMap K d w p.1 p.2 := (rfl)

/-- Currying `linearMatrixCoords K d w` recovers `linearMatrixMap K d w`. -/
@[simp]
theorem of_curry_linearMatrixCoords (K : Type*) [Semiring K] {L : ℕ} (d : Fin (L + 1) → ℕ)
    (w : (linear d : MLPSpec K L).Weights) :
    Matrix.of (Function.curry (linearMatrixCoords K d w)) = linearMatrixMap K d w := (rfl)

end LinearMatrixMap

/-! ### Rank Propagation Along Partial Weight Products -/

section RankPropagation

/-- Over a field `K`, for any MLP specification `A`, bias-free weights `w`, and layer indices
`j ≤ k`, the `k`-th prefix weight product `A.weightProduct w k` has rank at most `A.width j`. -/
theorem rank_weightProduct_le_width {K : Type*} [Field K] {L : ℕ} (A : MLPSpec K L)
    (w : A.Weights) {j k : Fin (L + 1)} (hjk : j ≤ k) :
    (A.weightProduct w k).rank ≤ A.width j := by
  induction k using Fin.induction with
  | zero =>
    have hj : j = 0 := Fin.le_zero_iff.mp hjk
    subst hj
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simpa only [Fintype.card_fin] using (A.weightProduct w k.succ).rank_le_card_height
    · rw [weightProduct_succ]
      exact (Matrix.rank_mul_le_right _ _).trans (ih (Fin.le_castSucc_iff.mpr hlt))

/-- Over a field `K`, the effective matrix `linearMatrixMap K d w` of any linear network has rank
at most the bottleneck width `bottleneckWidth d`. -/
theorem rank_linearMatrixMap_le_bottleneckWidth {K : Type*} [Field K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) (w : (linear d : MLPSpec K L).Weights) :
    (linearMatrixMap K d w).rank ≤ bottleneckWidth d := by
  rw [le_bottleneckWidth_iff]
  intro j
  have hsub : (linearMatrixMap K d w).rank ≤ ((linear d).weightProduct w (Fin.last L)).rank :=
    Matrix.rank_submatrix_le _
      (Fin.castOrderIso (congrFun (linear_width (K := K) d) (Fin.last L)).symm).toEquiv.toEmbedding
      (Fin.castOrderIso (congrFun (linear_width (K := K) d) 0).symm).toEquiv.toEmbedding
  exact hsub.trans ((rank_weightProduct_le_width (linear d) w (Fin.le_last j)).trans_eq
    (congrFun (linear_width (K := K) d) j))

end RankPropagation

/-! ### Matrix Image, Neuromanifolds, and Surjectivity of Deep Linear Networks -/

section MatrixRange

/-- At depth `0`, the image of `linearMatrixMap K d` is the singleton `{1}`. -/
@[simp]
theorem range_linearMatrixMap_zero (K : Type*) [Semiring K] (d : Fin 1 → ℕ) :
    Set.range (linearMatrixMap K d) = {(1 : Matrix (Fin (d 0)) (Fin (d 0)) K)} := by
  ext M
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact linearMatrixMap_zero K d w
  · rintro rfl
    exact ⟨fun i ↦ i.elim0, linearMatrixMap_zero K d _⟩

private lemma exists_linearMatrixMap_eq_of_rank_le {K : Type*} [Field K] :
    ∀ (L : ℕ) (d : Fin (L + 2) → ℕ) (M : Matrix (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) K),
      M.rank ≤ bottleneckWidth d → ∃ w, linearMatrixMap K d w = M
  | 0, d, M, _ => by
    let w : (linear d : MLPSpec K 1).Weights := fun i ↦
      M.submatrix
        (Fin.cast ((congrFun (linear_width (K := K) d) i.succ).trans
          (congrArg d (Subsingleton.elim i 0 ▸ rfl))))
        (Fin.cast ((congrFun (linear_width (K := K) d) i.castSucc).trans
          (congrArg d (Subsingleton.elim i 0 ▸ rfl))))
    refine ⟨w, Matrix.mulVec_injective ?_⟩
    funext x o
    refine (congrFun (mulVec_linearMatrixMap K d w x) o).trans ?_
    refine (congrFun
      ((linear d : MLPSpec K 1).realizeWeights_depth_one w
        (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0)))
      (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last 1)).symm o)).trans ?_
    simp only [mulVec, dotProduct, w, submatrix_apply, Function.comp_apply]
    let e : Fin ((linear d : MLPSpec K 1).width (0 : Fin 1).castSucc) ≃ Fin (d 0) :=
      (Fin.castOrderIso (congrFun (linear_width (K := K) d) 0)).toEquiv
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [e]
  | L + 1, d, M, hM => by
    obtain ⟨A, B, rfl⟩ := M.exists_eq_mul_of_rank_le hM
    have hrd1 : bottleneckWidth d ≤ Fin.tail d 0 := bottleneckWidth_le d (0 : Fin (L + 2)).succ
    let E : Matrix (Fin (Fin.tail d 0)) (Fin (bottleneckWidth d)) K :=
      Matrix.of fun j k ↦ if j.val = k.val then 1 else 0
    have hE : Eᵀ * E = 1 := by
      ext k₁ k₂
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Fin.castLE hrd1 k₁)]
      · by_cases hk : k₁ = k₂
        · subst hk; simp [E]
        · simp [E, hk, Fin.val_ne_of_ne hk]
      · intro j _ hj
        simp [E, show j.val ≠ k₁.val from fun h ↦ hj (Fin.ext h)]
      · simp
    let A' : Matrix (Fin (Fin.tail d (Fin.last (L + 1)))) (Fin (Fin.tail d 0)) K := A * Eᵀ
    let W₀ : Matrix (Fin (Fin.tail d 0)) (Fin (d 0)) K := E * B
    have hmul : A' * W₀ = A * B := by
      change (A * Eᵀ) * (E * B) = A * B
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ E B, hE, Matrix.one_mul]
    have hA'_rank : A'.rank ≤ bottleneckWidth (Fin.tail d) :=
      ((Matrix.rank_mul_le_left A Eᵀ).trans
        (by simpa only [Fintype.card_fin] using A.rank_le_card_width)).trans
        ((bottleneckWidth_succ d).trans_le (min_le_right _ _))
    obtain ⟨w_tail, hw_tail⟩ := exists_linearMatrixMap_eq_of_rank_le L (Fin.tail d) A' hA'_rank
    let hspec : linear (Fin.tail d) = (linear d : MLPSpec K (L + 2)).tail :=
      (tail_linear d).symm
    let w₀ : Matrix (Fin ((linear d : MLPSpec K (L + 2)).width 1))
        (Fin ((linear d : MLPSpec K (L + 2)).width 0)) K :=
      W₀.submatrix
        (Fin.cast (congrFun (linear_width (K := K) d) 1))
        (Fin.cast (congrFun (linear_width (K := K) d) 0))
    refine ⟨Fin.cons w₀ (cast (congrArg Weights hspec) w_tail), Matrix.mulVec_injective ?_⟩
    funext x o
    have h1 : (linearMatrixMap K d (Fin.cons w₀ (cast (congrArg Weights hspec) w_tail)) *ᵥ x) o =
        (linear d).realizeWeights (Fin.cons w₀ (cast (congrArg Weights hspec) w_tail))
          (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0))
          (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last (L + 2))).symm o) :=
      congrFun (mulVec_linearMatrixMap K d
        (Fin.cons w₀ (cast (congrArg Weights hspec) w_tail)) x) o
    have h2 := congrFun (congrFun
      ((linear d : MLPSpec K (L + 2)).realizeWeights_cons w₀
        (cast (congrArg Weights hspec) w_tail))
      (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0)))
      (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last (L + 2))).symm o)
    have h3 : ((linear d).tail.realizeWeights (cast (congrArg Weights hspec) w_tail) ∘
        TauCeti.Neuromanifold.activation ((linear d : MLPSpec K (L + 2)).layerActivation 0) () ∘
        w₀.mulVec) (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0))
        (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last (L + 2))).symm o) =
      (linear d).tail.realizeWeights (cast (congrArg Weights hspec) w_tail)
        (w₀ *ᵥ (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0)))
        (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last (L + 2))).symm o) := by
      refine congrArg (fun v ↦
        (linear d).tail.realizeWeights (cast (congrArg Weights hspec) w_tail) v
          (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last (L + 2))).symm o)) ?_
      funext j
      exact (TauCeti.Neuromanifold.activation_apply
        ((linear d : MLPSpec K (L + 2)).layerActivation 0) ()
        (w₀ *ᵥ (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0))) j).trans
        (congrArg (· ((w₀ *ᵥ (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0))) j))
          (layerActivation_linear (K := K) d 0))
    have h3' := realizeWeights_cast hspec w_tail
      (w₀ *ᵥ (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0)))
      (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last (L + 2))).symm o)
    have h4 : (linear (Fin.tail d)).realizeWeights w_tail
        ((W₀ *ᵥ x) ∘ Fin.cast (congrFun (linear_width (K := K) (Fin.tail d)) 0))
        (Fin.cast (congrFun (linear_width (K := K) (Fin.tail d)) (Fin.last (L + 1))).symm o) =
        (linearMatrixMap K (Fin.tail d) w_tail *ᵥ (W₀ *ᵥ x)) o :=
      (congrFun (mulVec_linearMatrixMap K (Fin.tail d) w_tail (W₀ *ᵥ x)) o).symm
    have h5 : (linear (Fin.tail d)).realizeWeights w_tail
        ((w₀ *ᵥ (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0))) ∘
          Fin.cast (congrArg (fun C ↦ C.width 0) hspec))
        (Fin.cast (congrArg (fun C ↦ C.width (Fin.last (L + 1))) hspec).symm
          (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last (L + 2))).symm o)) =
      (linear (Fin.tail d)).realizeWeights w_tail
        ((W₀ *ᵥ x) ∘ Fin.cast (congrFun (linear_width (K := K) (Fin.tail d)) 0))
        (Fin.cast (congrFun (linear_width (K := K) (Fin.tail d)) (Fin.last (L + 1))).symm o) := by
      have hin : (w₀ *ᵥ (x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0))) ∘
          Fin.cast (congrArg (fun C ↦ C.width 0) hspec) =
          (W₀ *ᵥ x) ∘ Fin.cast (congrFun (linear_width (K := K) (Fin.tail d)) 0) := by
        funext j
        simp only [Function.comp_apply, mulVec, dotProduct, w₀, submatrix_apply]
        let e : Fin ((linear d : MLPSpec K (L + 2)).width 0) ≃ Fin (d 0) :=
          (Fin.castOrderIso (congrFun (linear_width (K := K) d) 0)).toEquiv
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hj : Fin.cast (congrFun (linear_width (K := K) d) 1)
            (Fin.cast (congrArg (fun C ↦ C.width 0) hspec) j) =
          Fin.cast (congrFun (linear_width (K := K) (Fin.tail d)) 0) j := by ext; rfl
        exact congrArg₂ (· * ·) (congrArg₂ W₀ hj rfl) rfl
      exact congrArg₂ ((linear (Fin.tail d)).realizeWeights w_tail) hin (by ext; rfl)
    have h6 : (linearMatrixMap K (Fin.tail d) w_tail *ᵥ (W₀ *ᵥ x)) o = ((A * B) *ᵥ x) o :=
      congrFun ((congrArg (· *ᵥ (W₀ *ᵥ x)) hw_tail).trans
        ((mulVec_mulVec x A' W₀).trans (congrArg (· *ᵥ x) hmul))) o
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h3' (Eq.trans h5 (Eq.trans h4 h6)))))

/-- In positive depth `L + 1` over a field `K`, the image of `linearMatrixMap K d` is precisely
the determinantal locus of `d_{L+1} × d_0` matrices of rank at most `bottleneckWidth d`. -/
theorem range_linearMatrixMap_succ (K : Type*) [Field K] {L : ℕ} (d : Fin (L + 2) → ℕ) :
    Set.range (linearMatrixMap K d) =
      boundedRankMatrixLocus K (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) (bottleneckWidth d) := by
  ext M
  rw [mem_boundedRankMatrixLocus_iff]
  refine ⟨?_, exists_linearMatrixMap_eq_of_rank_le L d M⟩
  rintro ⟨w, rfl⟩
  exact rank_linearMatrixMap_le_bottleneckWidth d w

/-- In positive depth `L + 1` over a field `K`, the range of `linearMatrixCoords K d` is the
flattened bounded-rank coordinate locus `boundedRankCoordLocus`. -/
theorem range_linearMatrixCoords_succ (K : Type*) [Field K] {L : ℕ} (d : Fin (L + 2) → ℕ) :
    Set.range (linearMatrixCoords K d) =
      boundedRankCoordLocus K (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) (bottleneckWidth d) := by
  ext c
  rw [mem_boundedRankCoordLocus_iff, ← mem_boundedRankMatrixLocus_iff,
    ← range_linearMatrixMap_succ, Set.mem_range, Set.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
  · rw [← hw]; rfl
  · funext p; exact congrArg (fun M ↦ M p.1 p.2) hw

private lemma range_weightProduct_last_linear_succ (K : Type*) [Field K] {L : ℕ}
    (d : Fin (L + 2) → ℕ) :
    (Set.range fun w : (linear d : MLPSpec K (L + 1)).Weights ↦
        (linear d).weightProduct w (Fin.last (L + 1))) =
      boundedRankMatrixLocus K
        (Fin ((linear d : MLPSpec K (L + 1)).width (Fin.last (L + 1))))
        (Fin ((linear d : MLPSpec K (L + 1)).width 0)) (bottleneckWidth d) := by
  ext M
  let eO := (Fin.castOrderIso (congrFun (linear_width (K := K) d) (Fin.last (L + 1)))).toEquiv
  let eI := (Fin.castOrderIso (congrFun (linear_width (K := K) d) 0)).toEquiv
  have hM : M.rank = (M.submatrix eO.symm eI.symm).rank := by
    apply le_antisymm
    · have h := Matrix.rank_submatrix_le (M.submatrix eO.symm eI.symm) eO.toEmbedding eI.toEmbedding
      have hid : (M.submatrix eO.symm eI.symm).submatrix eO.toEmbedding eI.toEmbedding = M := by
        ext o i; simp
      rwa [hid] at h
    · exact Matrix.rank_submatrix_le M eO.symm.toEmbedding eI.symm.toEmbedding
  rw [mem_boundedRankMatrixLocus_iff, hM, ← mem_boundedRankMatrixLocus_iff,
    ← range_linearMatrixMap_succ, Set.mem_range, Set.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
  · rw [← hw]; rfl
  · ext o i
    have h := congrArg (fun N ↦ N (eO o) (eI i)) hw
    simpa [linearMatrixMap_def, eO, eI] using h

/-- In positive depth `L + 1` over a field `K`, the bias-free neuromanifold of `MLPSpec.linear d`
consists of all linear maps `x ↦ M *ᵥ x` with `M.rank ≤ bottleneckWidth d`. -/
theorem realizedFunctions_realizeWeights_linear_succ {K : Type*} [Field K] {L : ℕ}
    (d : Fin (L + 2) → ℕ) :
    realizedFunctions (linear d : MLPSpec K (L + 1)).realizeWeights =
      Matrix.mulVec ''
        boundedRankMatrixLocus K
          (Fin ((linear d : MLPSpec K (L + 1)).width (Fin.last (L + 1))))
          (Fin ((linear d : MLPSpec K (L + 1)).width 0)) (bottleneckWidth d) := by
  rw [realizedFunctions_realizeWeights_linear, range_weightProduct_last_linear_succ]

/-- In positive depth `L + 1` over a field `K`, the affine neuromanifold of `MLPSpec.linear d`
consists of all dense affine maps `x ↦ M *ᵥ x + b` with `M.rank ≤ bottleneckWidth d` and arbitrary
translation `b`. -/
theorem realizedFunctions_realize_linear_succ {K : Type*} [Field K] {L : ℕ}
    (d : Fin (L + 2) → ℕ) :
    realizedFunctions (linear d : MLPSpec K (L + 1)).realize =
      dense ''
        (boundedRankMatrixLocus K
            (Fin ((linear d : MLPSpec K (L + 1)).width (Fin.last (L + 1))))
            (Fin ((linear d : MLPSpec K (L + 1)).width 0)) (bottleneckWidth d) ×ˢ
          Set.univ) := by
  rw [realizedFunctions_realize_linear, range_weightProduct_last_linear_succ]

/-- In positive depth `L + 1` over a field `K`, the weight-product map `linearMatrixMap K d` is
surjective onto `d_{L+1} × d_0` matrices if and only if `d` is non-bottlenecked. -/
theorem surjective_linearMatrixMap_succ_iff {K : Type*} [Field K] {L : ℕ}
    (d : Fin (L + 2) → ℕ) :
    Function.Surjective (linearMatrixMap K d) ↔ IsNonBottlenecked d := by
  rw [← Set.range_eq_univ, range_linearMatrixMap_succ]
  constructor
  · intro h
    let m := min (d 0) (d (Fin.last (L + 1)))
    let E : Matrix (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) K :=
      Matrix.of fun o i ↦ if o.val = i.val ∧ o.val < m then 1 else 0
    have hEmem : E ∈ boundedRankMatrixLocus K
        (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) (bottleneckWidth d) := by
      rw [h]; trivial
    rw [mem_boundedRankMatrixLocus_iff] at hEmem
    have hm_le : m ≤ E.rank := by
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      have hmO : m ≤ d (Fin.last (L + 1)) := min_le_right _ _
      have hmI : m ≤ d 0 := min_le_left _ _
      refine ⟨Fin.castLEEmb hmO, Fin.castLEEmb hmI, ?_⟩
      have hsub : E.submatrix (Fin.castLEEmb hmO) (Fin.castLEEmb hmI) = 1 := by
        ext p q
        simp [E, Matrix.one_apply, Fin.ext_iff, p.isLt]
      rw [hsub, Matrix.det_one]
      exact one_ne_zero
    exact hm_le.trans hEmem
  · intro h
    rw [isNonBottlenecked_def] at h
    have hcard : min (Fintype.card (Fin (d (Fin.last (L + 1))))) (Fintype.card (Fin (d 0))) ≤
        bottleneckWidth d := by
      simpa only [Fintype.card_fin, min_comm] using h
    exact eq_univ_of_min_card_le hcard

end MatrixRange

/-! ### Zariski Closedness, Polynomial Presentations, and Determinantal Ideals -/

section Neurovariety

/-- In positive depth `L + 1` over any field `K`, the neurovariety of `linearMatrixCoords K d`
equals the zero locus of the determinantal ideal of
`(bottleneckWidth d + 1) × (bottleneckWidth d + 1)` generic minors. -/
theorem neurovariety_linearMatrixCoords_succ (K : Type*) [Field K] {L : ℕ}
    (d : Fin (L + 2) → ℕ) :
    neurovariety (linearMatrixCoords K d) =
      MvPolynomial.zeroLocus K
        (MvPolynomial.determinantalIdeal K
          (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) (Fin (bottleneckWidth d + 1))) := by
  rw [neurovariety_def, range_linearMatrixCoords_succ,
    boundedRankCoordLocus_eq_zeroLocus_determinantalIdeal, MvPolynomial.zariskiClosure_zeroLocus]

/-- In positive depth `L + 1` over any field `K`, the flattened matrix-entry parametrization
`linearMatrixCoords K d` has Zariski-closed (algebraic) image. -/
theorem isAlgebraicImage_linearMatrixCoords_succ (K : Type*) [Field K] {L : ℕ}
    (d : Fin (L + 2) → ℕ) :
    IsAlgebraicImage (linearMatrixCoords K d) := by
  rw [isAlgebraicImage_iff, neurovariety_linearMatrixCoords_succ, range_linearMatrixCoords_succ,
    boundedRankCoordLocus_eq_zeroLocus_determinantalIdeal]

private def linearMatrixEvalLinearMap (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) :
    (Fin (d (Fin.last L)) × Fin (d 0) → K) →ₗ[K]
      (Fin ((linear d : MLPSpec K L).width 0) → K) →
        Fin ((linear d : MLPSpec K L).width (Fin.last L)) → K where
  toFun c x o :=
    ∑ j : Fin (d 0),
      c (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)) o, j) *
        x (Fin.cast (congrFun (linear_width (K := K) d) 0).symm j)
  map_add' _ _ := by
    funext _ _
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    funext _ _
    simp [mul_assoc, Finset.mul_sum]

private lemma linearMatrixEvalLinearMap_injective (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) :
    Function.Injective (linearMatrixEvalLinearMap K d) := by
  intro c₁ c₂ h
  have hM : Matrix.of (Function.curry c₁) = Matrix.of (Function.curry c₂) := by
    refine Matrix.mulVec_injective ?_
    funext x o
    let x' : Fin ((linear d : MLPSpec K L).width 0) → K :=
      x ∘ Fin.cast (congrFun (linear_width (K := K) d) 0)
    let o' : Fin ((linear d : MLPSpec K L).width (Fin.last L)) :=
      Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)).symm o
    have hx : ∀ j, x' (Fin.cast (congrFun (linear_width (K := K) d) 0).symm j) = x j :=
      fun j ↦ by simp [x']
    have ho : Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)) o' = o := by
      simp [o']
    simpa [linearMatrixEvalLinearMap, mulVec, dotProduct, hx, ho] using
      congrFun (congrFun h x') o'
  funext ⟨o, i⟩
  exact congrArg (fun M ↦ M o i) hM

private lemma linearMatrixEvalLinearMap_linearMatrixCoords (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) (w : (linear d : MLPSpec K L).Weights) :
    linearMatrixEvalLinearMap K d (linearMatrixCoords K d w) =
      (linear d).realizeWeights w := by
  funext x o
  rw [realizeWeights_linear]
  simp only [linearMatrixEvalLinearMap, LinearMap.coe_mk, AddHom.coe_mk, linearMatrixCoords_apply,
    linearMatrixMap_apply, mulVec, dotProduct]
  let e : Fin ((linear d : MLPSpec K L).width 0) ≃ Fin (d 0) :=
    (Fin.castOrderIso (congrFun (linear_width (K := K) d) 0)).toEquiv
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [e]

private lemma linearMatrixEval_polynomialRealizeWeights {K : Type*} [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) (v : (linear d : MLPSpec K L).WeightIndex → K) :
    linearMatrixEvalLinearMap K d ((linearMatrixCoords K d ∘ (linear d).weightEquiv) v) =
      polynomialRealization
        ((linear d : MLPSpec K L).polynomialRealizeWeights fun _ ↦ (Polynomial.X : Polynomial K))
        v := by
  rw [Function.comp_apply, linearMatrixEvalLinearMap_linearMatrixCoords,
    (linear d).polynomialRealization_polynomialRealizeWeights (fun _ _ ↦ by simp)]
  rfl

/-- Over an infinite field `K`, the bounded-degree polynomial coefficient parametrization of the
jointly polynomial bias-free linear network `d : Fin (L + 2) → ℕ` has algebraic image. -/
theorem isAlgebraicImage_polynomialCoefficientCoordinates_linear_succ {K : Type*} [Field K]
    [Infinite K] {L : ℕ} (d : Fin (L + 2) → ℕ) :
    IsAlgebraicImage
      (polynomialCoefficientCoordinates
        ((linear d : MLPSpec K (L + 1)).polynomialRealizeWeights fun _ ↦ Polynomial.X)) := by
  rw [isAlgebraicImage_polynomialCoefficientCoordinates_iff_of_injective _
    (linearMatrixEvalLinearMap_injective K d) (linearMatrixEval_polynomialRealizeWeights d),
    isAlgebraicImage_iff, neurovariety_def,
    (linear d : MLPSpec K (L + 1)).weightEquiv.surjective.range_comp,
    ← neurovariety_def, ← isAlgebraicImage_iff]
  exact isAlgebraicImage_linearMatrixCoords_succ K d

/-- Over an infinite field `K`, there is a `K`-linear map intertwining the bounded-degree
polynomial coefficient coordinates of `MLPSpec.linear d` with `linearMatrixCoords K d ∘ weightEquiv`
and restricting to a bijection onto `neurovariety (linearMatrixCoords K d)`. -/
theorem exists_linearMap_bijOn_neurovariety_polynomialCoords_linear_succ
    {K : Type*} [Field K] [Infinite K] {L : ℕ} (d : Fin (L + 2) → ℕ) :
    let P := (linear d : MLPSpec K (L + 1)).polynomialRealizeWeights
      fun _ ↦ (Polynomial.X : Polynomial K)
    ∃ φ : (Fin ((linear d : MLPSpec K (L + 1)).width (Fin.last (L + 1))) ×
        {s : Fin ((linear d : MLPSpec K (L + 1)).width 0) →₀ ℕ //
          s.degree ≤ polynomialInputDegree P} → K) →ₗ[K]
        (Fin (d (Fin.last (L + 1))) × Fin (d 0) → K),
      φ ∘ polynomialCoefficientCoordinates P = linearMatrixCoords K d ∘ (linear d).weightEquiv ∧
        Set.BijOn φ (neurovariety (polynomialCoefficientCoordinates P))
          (neurovariety (linearMatrixCoords K d)) := by
  intro P
  obtain ⟨φ, hφ, hbij⟩ :=
    exists_linearMap_comp_eq_bijOn_neurovariety_polynomialCoefficientCoordinates P
      (linearMatrixEvalLinearMap_injective K d) (linearMatrixEval_polynomialRealizeWeights d)
  have hnv : neurovariety (linearMatrixCoords K d ∘ (linear d).weightEquiv) =
      neurovariety (linearMatrixCoords K d) := by
    rw [neurovariety_def, neurovariety_def,
      (linear d : MLPSpec K (L + 1)).weightEquiv.surjective.range_comp]
  exact ⟨φ, hφ, hnv ▸ hbij⟩

/-- Over an algebraically closed field `K`, the vanishing ideal of the linear neurovariety
`neurovariety (linearMatrixCoords K d)` is the radical of the determinantal ideal of
`(bottleneckWidth d + 1) × (bottleneckWidth d + 1)` generic minors. -/
theorem vanishingIdeal_neurovariety_linearMatrixCoords_succ (K : Type*) [Field K] [IsAlgClosed K]
    {L : ℕ} (d : Fin (L + 2) → ℕ) :
    MvPolynomial.vanishingIdeal K (neurovariety (linearMatrixCoords K d)) =
      (MvPolynomial.determinantalIdeal K
        (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) (Fin (bottleneckWidth d + 1))).radical := by
  rw [neurovariety_linearMatrixCoords_succ, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]

end Neurovariety

/-! ### Concrete Separation Witnesses on $d = (2, 1, 2)$ -/

section ConcreteWitnesses

/-- The bottleneck width of `![2, 1, 2] : Fin 3 → ℕ` is `1`. -/
@[simp]
theorem bottleneckWidth_two_one_two : bottleneckWidth (![2, 1, 2] : Fin 3 → ℕ) = 1 :=
  le_antisymm (bottleneckWidth_le (![2, 1, 2] : Fin 3 → ℕ) 1)
    (le_bottleneckWidth_iff.mpr fun i ↦ by fin_cases i <;> simp)

/-- The architecture `![2, 1, 2] : Fin 3 → ℕ` is strictly bottlenecked (`¬ IsNonBottlenecked`). -/
theorem not_isNonBottlenecked_two_one_two : ¬ IsNonBottlenecked (![2, 1, 2] : Fin 3 → ℕ) := by
  rw [isNonBottlenecked_def, bottleneckWidth_two_one_two]
  simp

/-- Over any field `K`, the rank-one elementary matrix $E_{0,0}$ belongs to the neurovariety of
`linearMatrixCoords K ![2, 1, 2]`. -/
theorem elementary_mem_neurovariety_two_one_two (K : Type*) [Field K] :
    Function.uncurry (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : K) else 0) ∈
      neurovariety (linearMatrixCoords K ![2, 1, 2]) := by
  let E₀ : Matrix (Fin (![2, 1, 2] (Fin.last 2))) (Fin (![2, 1, 2] 0)) K :=
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : K) else 0)
  have hmem :
      Function.uncurry E₀ ∈ neurovariety (linearMatrixCoords K (![2, 1, 2] : Fin 3 → ℕ)) := by
    rw [isAlgebraicImage_iff.mp (isAlgebraicImage_linearMatrixCoords_succ K ![2, 1, 2]),
      range_linearMatrixCoords_succ, uncurry_mem_boundedRankCoordLocus_iff,
      bottleneckWidth_two_one_two]
    change (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : K) else 0).rank ≤ 1
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0,
      Matrix.of fun _ j ↦ if j = 0 then 1 else 0, ?_⟩
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  exact hmem

/-- Over any field `K`, the $2 \times 2$ identity matrix $I_2$ has rank $2$ and does not belong to
the neurovariety of `linearMatrixCoords K ![2, 1, 2]`. -/
theorem one_notMem_neurovariety_two_one_two (K : Type*) [Field K] :
    Function.uncurry (1 : Matrix (Fin 2) (Fin 2) K) ∉
      neurovariety (linearMatrixCoords K ![2, 1, 2]) := by
  let I₂ : Matrix (Fin (![2, 1, 2] (Fin.last 2))) (Fin (![2, 1, 2] 0)) K :=
    (1 : Matrix (Fin 2) (Fin 2) K)
  have hnot :
      Function.uncurry I₂ ∉ neurovariety (linearMatrixCoords K (![2, 1, 2] : Fin 3 → ℕ)) := by
    rw [isAlgebraicImage_iff.mp (isAlgebraicImage_linearMatrixCoords_succ K ![2, 1, 2]),
      range_linearMatrixCoords_succ, uncurry_mem_boundedRankCoordLocus_iff,
      bottleneckWidth_two_one_two]
    have hr : I₂.rank = 2 := by
      change (1 : Matrix (Fin 2) (Fin 2) K).rank = 2
      rw [Matrix.rank_one, Fintype.card_fin]
    omega
  exact hnot

end ConcreteWitnesses

/-! ### Symbolic Weight-Product Matrix and Primality Over Infinite Fields -/

section Irreducibility

private noncomputable def symbolicWeightProductPrefix (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) :
    (k : Fin (L + 1)) →
      Matrix (Fin ((linear d : MLPSpec K L).width k))
        (Fin ((linear d : MLPSpec K L).width 0))
        (MvPolynomial (linear d : MLPSpec K L).WeightIndex K) :=
  Fin.induction 1 fun i M ↦
    (Matrix.of fun o j ↦ X (⟨i, (o, j)⟩ : (linear d : MLPSpec K L).WeightIndex)) * M

private lemma symbolicWeightProductPrefix_zero (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) :
    symbolicWeightProductPrefix K d 0 = 1 :=
  Fin.induction_zero ..

private lemma symbolicWeightProductPrefix_succ (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) (k : Fin L) :
    symbolicWeightProductPrefix K d k.succ =
      (Matrix.of fun o j ↦ X (⟨k, (o, j)⟩ : (linear d : MLPSpec K L).WeightIndex)) *
        symbolicWeightProductPrefix K d k.castSucc :=
  Fin.induction_succ ..

/-- The symbolic weight-product matrix $W_L \cdots W_1$ of `MLPSpec.linear d` with entries in the
polynomial ring `MvPolynomial (linear d).WeightIndex K`. -/
noncomputable def symbolicLinearMatrix (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) :
    Matrix (Fin (d (Fin.last L))) (Fin (d 0))
      (MvPolynomial (linear d : MLPSpec K L).WeightIndex K) :=
  (symbolicWeightProductPrefix K d (Fin.last L)).submatrix
    (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)).symm)
    (Fin.cast (congrFun (linear_width (K := K) d) 0).symm)

/-- Explicit `Fin.induction` submatrix formula for `symbolicLinearMatrix`. -/
theorem symbolicLinearMatrix_def (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) :
    symbolicLinearMatrix K d =
      (Fin.induction
        (motive := fun k ↦
          Matrix (Fin ((linear d : MLPSpec K L).width k))
            (Fin ((linear d : MLPSpec K L).width 0))
            (MvPolynomial (linear d : MLPSpec K L).WeightIndex K))
        1
        (fun i M ↦
          (Matrix.of fun o j ↦ X (⟨i, (o, j)⟩ : (linear d : MLPSpec K L).WeightIndex)) * M)
        (Fin.last L)).submatrix
        (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)).symm)
        (Fin.cast (congrFun (linear_width (K := K) d) 0).symm) := (rfl)

/-- Entrywise `Fin.induction` formula for `symbolicLinearMatrix K d o i`. -/
theorem symbolicLinearMatrix_apply (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) (o : Fin (d (Fin.last L))) (i : Fin (d 0)) :
    symbolicLinearMatrix K d o i =
      (Fin.induction
        (motive := fun k ↦
          Matrix (Fin ((linear d : MLPSpec K L).width k))
            (Fin ((linear d : MLPSpec K L).width 0))
            (MvPolynomial (linear d : MLPSpec K L).WeightIndex K))
        1
        (fun i M ↦
          (Matrix.of fun o j ↦ X (⟨i, (o, j)⟩ : (linear d : MLPSpec K L).WeightIndex)) * M)
        (Fin.last L))
        (Fin.cast (congrFun (linear_width (K := K) d) (Fin.last L)).symm o)
        (Fin.cast (congrFun (linear_width (K := K) d) 0).symm i) := (rfl)

/-- At depth `0`, `symbolicLinearMatrix K d` is the `d 0 × d 0` identity matrix. -/
@[simp]
theorem symbolicLinearMatrix_zero (K : Type*) [CommSemiring K] (d : Fin 1 → ℕ) :
    symbolicLinearMatrix K d = (1 : Matrix (Fin (d 0)) (Fin (d 0)) _) := by
  refine Matrix.ext fun o i ↦ ?_
  change symbolicWeightProductPrefix K d 0 _ _ = (1 : Matrix (Fin (d 0)) (Fin (d 0)) _) o i
  rw [symbolicWeightProductPrefix_zero]
  simp [Matrix.one_apply, Fin.ext_iff]

/-- Evaluating the `(o, i)`-entry of `symbolicLinearMatrix K d` at weight coordinates `v` recovers
`linearMatrixMap K d ((linear d).weightEquiv v) o i`. -/
@[simp, grind =]
theorem eval_symbolicLinearMatrix (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) (v : (linear d : MLPSpec K L).WeightIndex → K)
    (o : Fin (d (Fin.last L))) (i : Fin (d 0)) :
    MvPolynomial.eval v (symbolicLinearMatrix K d o i) =
      linearMatrixMap K d ((linear d).weightEquiv v) o i := by
  have hpref : ∀ (k : Fin (L + 1)) (o' : Fin ((linear d : MLPSpec K L).width k))
      (i' : Fin ((linear d : MLPSpec K L).width 0)),
      MvPolynomial.eval v (symbolicWeightProductPrefix K d k o' i') =
        (linear d).weightProduct ((linear d).weightEquiv v) k o' i' := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro o' i'
      rw [symbolicWeightProductPrefix_zero, (linear d).weightProduct_zero]
      simp [Matrix.one_apply]
    | succ k ih =>
      intro o' i'
      rw [symbolicWeightProductPrefix_succ, (linear d).weightProduct_succ,
        Matrix.mul_apply, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [ih m i']
  exact hpref (Fin.last L) _ _

/-- Evaluating the uncurried `(p.1, p.2)`-entry of `symbolicLinearMatrix K d` at weight coordinates
`v` gives `linearMatrixCoords K d ((linear d).weightEquiv v) p`. -/
theorem eval_symbolicLinearMatrix_eq_linearMatrixCoords (K : Type*) [CommSemiring K] {L : ℕ}
    (d : Fin (L + 1) → ℕ) (v : (linear d : MLPSpec K L).WeightIndex → K)
    (p : Fin (d (Fin.last L)) × Fin (d 0)) :
    MvPolynomial.eval v (symbolicLinearMatrix K d p.1 p.2) =
      linearMatrixCoords K d ((linear d).weightEquiv v) p :=
  eval_symbolicLinearMatrix K d v p.1 p.2

/-- Over an infinite field `K`, the vanishing ideal of `neurovariety (linearMatrixCoords K d)` is a
prime ideal for every depth `L` and width tuple `d : Fin (L + 1) → ℕ`. -/
theorem isPrime_vanishingIdeal_neurovariety_linearMatrixCoords {K : Type*} [Field K] [Infinite K]
    {L : ℕ} (d : Fin (L + 1) → ℕ) :
    (MvPolynomial.vanishingIdeal K (neurovariety (linearMatrixCoords K d))).IsPrime := by
  rw [vanishingIdeal_neurovariety]
  let φ : MvPolynomial (Fin (d (Fin.last L)) × Fin (d 0)) K →ₐ[K]
      MvPolynomial (linear d : MLPSpec K L).WeightIndex K :=
    MvPolynomial.aeval fun p ↦ symbolicLinearMatrix K d p.1 p.2
  have hev (v : (linear d : MLPSpec K L).WeightIndex → K)
      (f : MvPolynomial (Fin (d (Fin.last L)) × Fin (d 0)) K) :
      MvPolynomial.eval v (φ f) =
        MvPolynomial.aeval (linearMatrixCoords K d ((linear d).weightEquiv v)) f := by
    have hcomp := congrArg (· f) (MvPolynomial.comp_aeval
      (R := K) (fun p ↦ symbolicLinearMatrix K d p.1 p.2) (MvPolynomial.aeval v))
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] at hcomp
    refine hcomp.trans ?_
    congr 2
    funext p
    exact eval_symbolicLinearMatrix_eq_linearMatrixCoords K d v p
  have hker : MvPolynomial.vanishingIdeal K (Set.range (linearMatrixCoords K d)) =
      RingHom.ker φ.toRingHom := by
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    constructor
    · intro hf
      refine MvPolynomial.funext fun v ↦ ?_
      rw [map_zero, hev v f]
      exact hf _ ⟨(linear d).weightEquiv v, rfl⟩
    · rintro hf _ ⟨w, rfl⟩
      have hv := hev ((linear d).weightEquiv.symm w) f
      rw [Equiv.apply_symm_apply, hf, map_zero] at hv
      exact hv.symm
  rw [hker]
  exact RingHom.ker_isPrime φ.toRingHom

/-- Over an algebraically closed field `K`, for any positive-depth architecture
`d : Fin (L + 2) → ℕ`, the radical of the determinantal ideal of
`(bottleneckWidth d + 1) × (bottleneckWidth d + 1)` generic minors is a prime ideal. -/
theorem isPrime_radical_determinantalIdeal_bottleneckWidth {K : Type*} [Field K] [IsAlgClosed K]
    {L : ℕ} (d : Fin (L + 2) → ℕ) :
    (MvPolynomial.determinantalIdeal K
      (Fin (d (Fin.last (L + 1)))) (Fin (d 0)) (Fin (bottleneckWidth d + 1))).radical.IsPrime := by
  rw [← vanishingIdeal_neurovariety_linearMatrixCoords_succ]
  exact isPrime_vanishingIdeal_neurovariety_linearMatrixCoords d

end Irreducibility

end MLPSpec

end PaperLib.Neuromanifold
