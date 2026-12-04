module

public import PaperLib.Computability.Complexity.MaxLin.LinearAlgebra
public import PaperLib.RingTheory.PowerSeries.TruncatedList
public import PaperLib.RingTheory.IntegralClosure.RoundTwoUpdate

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Constructive Round-2 Fiber-Algebra Primitives over `E[X]`

This module provides constructive list-encoded implementations and exact mathematical
specifications under standard Lean axioms for the finite-field linear-algebraic and
tensor-update primitives of the Pohst–Zassenhaus Round-2 algorithm over `E[X]`:

* `PaperLib.RingTheory.fiberTensor`, `PaperLib.RingTheory.derivFiberTensor`: fiber
  multiplication and derivative tensors of an `E[X]`-order at `α : E`.
* `PaperLib.RingTheory.fiberMul`, `PaperLib.RingTheory.fiberPowPos`: bilinear fiber product
  and positive powering `u ^ (n + 1)`.
* `PaperLib.RingTheory.frobMatrix`, `PaperLib.RingTheory.radicalBasis`: `E`-linear Frobenius
  matrix `x ↦ x ^ qE` on the fiber algebra (requiring `1 ≤ qE`) and constructive basis of
  the `π`-radical `ker(F ^ D)`.
* `PaperLib.RingTheory.multiplierMatrix`, `PaperLib.RingTheory.multiplierBasis`: constructive
  basis of `multiplierSubspace T α N` via double-orthogonality parity check
  `H_N = kernelBasis D N_basis` (requiring `1 ≤ qE`).
* `PaperLib.RingTheory.tensorChangeBasis`, `PaperLib.RingTheory.tensorScaleAt`,
  `PaperLib.RingTheory.TensorShape`: factored `O(D^4 L)` tensor basis change and linear-factor
  scaling by `X - α`.

## Main definitions

* `PaperLib.RingTheory.fiberTensor`, `PaperLib.RingTheory.derivFiberTensor`
* `PaperLib.RingTheory.fiberMul`, `PaperLib.RingTheory.fiberPowPos`
* `PaperLib.RingTheory.frobMatrix`, `PaperLib.RingTheory.radicalBasis`
* `PaperLib.RingTheory.multiplierMatrix`, `PaperLib.RingTheory.multiplierBasis`
* `PaperLib.RingTheory.tensorChangeBasis`, `PaperLib.RingTheory.tensorScaleAt`,
  `PaperLib.RingTheory.TensorShape`

## Main results

* `PaperLib.RingTheory.length_fiberMul`
* `PaperLib.RingTheory.frobMatrix_mulVec_eq`, `PaperLib.RingTheory.frobMatrix_pow_mulVec_eq`
* `PaperLib.RingTheory.radicalBasis_spec`
* `PaperLib.RingTheory.multiplierBasis_spec`
* `PaperLib.RingTheory.tensorChangeBasis_spec`
* `PaperLib.RingTheory.tensorShape_tensorScaleAt`, `PaperLib.RingTheory.tensorScaleAt_spec`
* `PaperLib.RingTheory.natDegree_discPoly_le`

## References

* Henri Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer, 1993,
  Section 6.1 (Algorithm 6.1.8).
* Michael Pohst and Hans Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University
  Press, 1989, Chapter 6.
-/

open Polynomial Matrix PaperLib.Computability PaperLib.PowerSeries
open scoped BigOperators

namespace PaperLib.RingTheory

/-! ### 1. Constructive Fiber Algebra, Frobenius Matrix, and Multiplier Subspace -/

section FiberAndMultiplier


/-- Evaluate every entry of a `D × D × D` polynomial tensor `T` at `α : E`. -/
@[expose]
public def fiberTensor {E : Type*} [Semiring E] (D : ℕ) (α : E)
    (T : List (List (List (List E)))) : List (List (List E)) :=
  (List.range D).map fun i =>
    (List.range D).map fun j =>
      (List.range D).map fun k =>
        polyEval α (((T.getD i []).getD j []).getD k [])

/-- Evaluate the formal derivative of every entry of a `D × D × D` polynomial tensor `T` at `α`. -/
@[expose]
public def derivFiberTensor {E : Type*} [Semiring E] (D : ℕ) (α : E)
    (T : List (List (List (List E)))) : List (List (List E)) :=
  (List.range D).map fun i =>
    (List.range D).map fun j =>
      (List.range D).map fun k =>
        polyDerivEval α (((T.getD i []).getD j []).getD k [])

/-- Bilinear product `(u, v) ↦ ∑_{i, j} F_{i, j, k} u_i v_j` on `E^D` defined by a `D × D × D`
scalar tensor `F`. -/
@[expose]
public def fiberMul {E : Type*} [Semiring E] (D : ℕ) (F : List (List (List E)))
    (u v : List E) : List E :=
  (List.range D).map fun k =>
    ((List.range D).flatMap fun i =>
      (List.range D).map fun j =>
        (((F.getD i []).getD j []).getD k 0) * u.getD i 0 * v.getD j 0).sum

/-- Length of `fiberMul` output vector. -/
@[simp]
public theorem length_fiberMul {E : Type*} [Semiring E] (D : ℕ) (F : List (List (List E)))
    (u v : List E) : (fiberMul D F u v).length = D := by simp [fiberMul]

/-- Positive power `u ^ (n + 1)` in the fiber algebra `(E^D, fiberMul D F)` (avoids needing a
coordinate representation of `1`). -/
@[expose]
public def fiberPowPos {E : Type*} [Semiring E] (D : ℕ) (F : List (List (List E))) (u : List E) :
    ℕ → List E
  | 0 => u
  | n + 1 => fiberMul D F u (fiberPowPos D F u n)

private theorem length_fiberPowPos {E : Type*} [Semiring E] (D : ℕ) (F : List (List (List E)))
    (u : List E) (hu : u.length = D) : ∀ n : ℕ, (fiberPowPos D F u n).length = D
  | 0 => hu
  | _ + 1 => length_fiberMul D F _ _

/-- `D × D` matrix of the `E`-linear Frobenius map `x ↦ x ^ qE` on `(E^D, fiberMul D F)`: column
`j` equals `e_j ^ qE = fiberPowPos D F e_j (qE - 1)`. Requires `1 ≤ qE` (if `qE = 0`, truncated
subtraction gives `qE - 1 = 0` and evaluates `fiberPowPos D F e_j 0 = e_j` instead of `1`). -/
@[expose]
public def frobMatrix {E : Type*} [Semiring E] (D qE : ℕ) (F : List (List (List E))) :
    List (List E) :=
  let cols := (List.range D).map fun j => fiberPowPos D F (stdBasisVec E D j) (qE - 1)
  matTranspose D D cols

private theorem matDims_frobMatrix {E : Type*} [Semiring E] (D qE : ℕ) (F : List (List (List E))) :
    MatDims D D (frobMatrix D qE F) :=
  matDims_matTranspose D D _

/-- Constructive basis of the `π`-radical `N = {u ∈ E^D | u ^ (|E| ^ D) = 0}` via `kernelBasis`
on `Frob ^ D`. Requires `1 ≤ qE` (inherited from `frobMatrix`). -/
@[expose]
public def radicalBasis {E : Type*} [Field E] [DecidableEq E] (D qE : ℕ)
    (F : List (List (List E))) : List (List E) :=
  kernelBasis D (matPowList D (frobMatrix D qE F) D)

/-- Linear system cutting out `multiplierSubspace T α N` using parity-check matrix
`H_N = kernelBasis D N_basis`. -/
@[expose]
public def multiplierMatrix {E : Type*} [Field E] [DecidableEq E] (D : ℕ)
    (F F' : List (List (List E))) (N_basis : List (List E)) : List (List E) :=
  let H_N := kernelBasis D N_basis
  let rows2 := N_basis.flatMap fun nb =>
    (List.range D).map fun k =>
      (List.range D).map fun i =>
        ((List.range D).map fun j =>
          (((F.getD i []).getD j []).getD k 0) * nb.getD j 0).sum
  let rows3 := N_basis.flatMap fun nb =>
    H_N.map fun wc =>
      (List.range D).map fun i =>
        ((List.range D).flatMap fun k =>
          (List.range D).map fun j =>
            wc.getD k 0 * ((((F'.getD i []).getD j []).getD k 0) * nb.getD j 0)).sum
  H_N ++ rows2 ++ rows3

/-- Constructive basis of `multiplierSubspace T α N` at place `α : E`. Requires `1 ≤ qE`
(inherited from `radicalBasis`). -/
@[expose]
public def multiplierBasis {E : Type*} [Field E] [DecidableEq E] (D qE : ℕ) (α : E)
    (T : List (List (List (List E)))) : List (List E) :=
  let F := fiberTensor D α T
  let F' := derivFiberTensor D α T
  let N_basis := radicalBasis D qE F
  kernelBasis D (multiplierMatrix D F F' N_basis)

private theorem getD_map_range_fb {α : Type*} (n k : ℕ) (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem fiberTensor_getD {E : Type*} [CommSemiring E] {D : ℕ} (α : E)
    {TL : List (List (List (List E)))} {T : Fin D → Fin D → Fin D → E[X]}
    (hTL : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) = T i j k)
    (i j k : Fin D) :
    ((((fiberTensor D α TL).getD i.val []).getD j.val []).getD k.val 0) = (T i j k).eval α := by
  unfold fiberTensor
  rw [getD_map_range_fb _ _ _ _ i.isLt, getD_map_range_fb _ _ _ _ j.isLt,
    getD_map_range_fb _ _ _ _ k.isLt, polyEval_eq_eval_listToPoly, hTL i j k]

private theorem derivFiberTensor_getD {E : Type*} [CommRing E] {D : ℕ} (α : E)
    {TL : List (List (List (List E)))} {T : Fin D → Fin D → Fin D → E[X]}
    (hTL : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) = T i j k)
    (i j k : Fin D) :
    ((((derivFiberTensor D α TL).getD i.val []).getD j.val []).getD k.val 0) =
      (Polynomial.derivative (T i j k)).eval α := by
  unfold derivFiberTensor
  rw [getD_map_range_fb _ _ _ _ i.isLt, getD_map_range_fb _ _ _ _ j.isLt,
    getD_map_range_fb _ _ _ _ k.isLt, polyDerivEval_eq_eval_derivative, hTL i j k]

private theorem fiberMul_eq_mulAt {E : Type*} [Field E] {D : ℕ} (α : E)
    {TL : List (List (List (List E)))} {T : Fin D → Fin D → Fin D → E[X]}
    (hTL : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) = T i j k)
    (uL vL : List E) (k : Fin D) :
    (fiberMul D (fiberTensor D α TL) uL vL).getD k.val 0 =
      mulAt T α (fun i : Fin D => uL.getD i.val 0) (fun j : Fin D => vL.getD j.val 0) k := by
  unfold fiberMul
  rw [getD_map_range_fb _ _ _ _ k.isLt, mulAt_apply]
  change (((List.range D).map fun i =>
    (List.range D).map fun j =>
      ((((fiberTensor D α TL).getD i []).getD j []).getD k.val 0) *
        uL.getD i 0 * vL.getD j 0).flatten).sum = _
  rw [List.sum_flatten, List.map_map]
  rw [list_sum_range_eq_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [list_sum_range_eq_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fiberTensor_getD α hTL i j k]

private theorem mulAt_oneVec_right {E K : Type*} [Field E] [Field K]
    [Algebra E[X] K] [Algebra (RatFunc E) K] [IsScalarTower E[X] (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    {p1 : Fin D → E[X]} (hp1 : (1 : K) = ∑ i : Fin D, algebraMap E[X] K (p1 i) * v i)
    (u : Fin D → E) : mulAt T α u (evalCoords α p1) = u := by
  let pu : Fin D → E[X] := fun i => C (u i)
  have hpu_eval : evalCoords α pu = u := evalCoords_C α u
  obtain ⟨r, hr, hrev⟩ := exists_poly_pow_evalCoords h α hp1 pu 1
  simp only [pow_one, mulAtPow_succ, mulAtPow_zero, hpu_eval] at hr hrev
  have hcoeff : ∀ i : Fin D, pu i = r i := by
    have hdiff : ∑ i : Fin D, (pu i - r i) • v i = 0 := by
      simp_rw [sub_smul, Algebra.smul_def, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hr
    intro i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.linearIndependent_poly _ hdiff i)
  have hr_eq : r = pu := funext fun i => (hcoeff i).symm
  rw [← hrev, hr_eq, hpu_eval]

private theorem fiberPowPos_eq_mulAtPow {E K : Type*} [Field E] [Field K]
    [Algebra E[X] K] [Algebra (RatFunc E) K] [IsScalarTower E[X] (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    {p1 : Fin D → E[X]} (hp1 : (1 : K) = ∑ i : Fin D, algebraMap E[X] K (p1 i) * v i)
    {TL : List (List (List (List E)))}
    (hTL : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) = T i j k)
    (uL : List E) :
    ∀ n : ℕ, (fun k : Fin D => (fiberPowPos D (fiberTensor D α TL) uL n).getD k.val 0) =
      mulAtPow T α (evalCoords α p1) (fun i : Fin D => uL.getD i.val 0) (n + 1)
  | 0 => by
    simp only [fiberPowPos, mulAtPow_succ, mulAtPow_zero]
    exact (mulAt_oneVec_right h α hp1 _).symm
  | n + 1 => by
    ext k
    simp only [fiberPowPos]
    rw [fiberMul_eq_mulAt α hTL, fiberPowPos_eq_mulAtPow h α hp1 hTL uL n, ← mulAtPow_succ]

/-- **Exact Frobenius Matrix Action:** `(listToMatrix D D (frobMatrix D |E| F)) *ᵥ u` equals
`mulAtPow T α oneVec u |E|` for every `u : Fin D → E`. -/
public theorem frobMatrix_mulVec_eq {E K : Type*} [Field E] [Fintype E] [Field K]
    [Algebra E K] [Algebra E[X] K] [Algebra (RatFunc E) K]
    [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    {p1 : Fin D → E[X]} (hp1 : (1 : K) = ∑ i : Fin D, algebraMap E[X] K (p1 i) * v i)
    {TL : List (List (List (List E)))}
    (hTL : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) = T i j k)
    (u : Fin D → E) :
    listToMatrix D D (frobMatrix D (Fintype.card E) (fiberTensor D α TL)) *ᵥ u =
      mulAtPow T α (evalCoords α p1) u (Fintype.card E) := by
  have hcard_ge : 1 < Fintype.card E := Fintype.one_lt_card
  have hqE_eq : Fintype.card E - 1 + 1 = Fintype.card E := by omega
  obtain ⟨p, hchar, k, hp, hcard_pk⟩ := FiniteField.card' (K := E)
  have : CharP E p := hchar
  have : CharP K p := charP_of_injective_algebraMap (algebraMap E K).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hpow_sum : ∀ (s : Finset (Fin D)) (f : Fin D → K),
      (∑ j ∈ s, f j) ^ Fintype.card E = ∑ j ∈ s, (f j) ^ Fintype.card E := by
    intro s f
    rw [hcard_pk]
    classical
    induction s using Finset.induction with
    | empty => simp [zero_pow (pow_ne_zero _ hp.ne_zero)]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]
  have hu_pow : (liftCoords (E := E) v u) ^ Fintype.card E =
      ∑ j : Fin D, algebraMap E K (u j) * (v j) ^ Fintype.card E := by
    rw [liftCoords_eq_sum, hpow_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, FiniteField.pow_card]
  -- Express each `(v j) ^ |E|` and `(liftCoords v u) ^ |E|` in `E[X]`-basis coordinates!
  let pu : Fin D → E[X] := fun i => C (u i)
  have hpu_val : ∑ i : Fin D, algebraMap E[X] K (pu i) * v i = liftCoords (E := E) v u :=
    Finset.sum_congr rfl fun i _ => by
      rw [show pu i = C (u i) from rfl, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply E E[X] K]
  have hpu_ev : evalCoords α pu = u := evalCoords_C α u
  obtain ⟨rU, hrU_val, hrU_ev⟩ := exists_poly_pow_evalCoords h α hp1 pu (Fintype.card E)
  rw [hpu_val] at hrU_val
  rw [hpu_ev] at hrU_ev
  have hvj_pow : ∀ j : Fin D, ∃ rj : Fin D → E[X],
      (v j) ^ Fintype.card E = ∑ i : Fin D, algebraMap E[X] K (rj i) * v i ∧
      evalCoords α rj =
        fun i : Fin D => (fiberPowPos D (fiberTensor D α TL) (stdBasisVec E D j.val)
          (Fintype.card E - 1)).getD i.val 0 := by
    intro j
    let ej : Fin D → E[X] := fun i => if i = j then 1 else 0
    have hej_val : ∑ i : Fin D, algebraMap E[X] K (ej i) * v i = v j := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hne; simp [ej, hne]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hej_ev : evalCoords α ej = fun i : Fin D => (stdBasisVec E D j.val).getD i.val 0 := by
      ext i
      rw [evalCoords_apply, getD_stdBasisVec]
      simp only [ej, i.isLt, true_and]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun hEq => hij (Fin.ext hEq)
        simp [hij, hne]
    obtain ⟨rj, hrj_val, hrj_ev⟩ := exists_poly_pow_evalCoords h α hp1 ej (Fintype.card E)
    refine ⟨rj, by rwa [hej_val] at hrj_val, ?_⟩
    rw [hrj_ev, hej_ev]
    conv_lhs => rw [← hqE_eq]
    rw [← fiberPowPos_eq_mulAtPow h α hp1 hTL]
  choose rj hrj_val hrj_ev using hvj_pow
  -- Compare polynomial coordinates of `(liftCoords v u) ^ |E|`!
  have hsum_eq : ∑ i : Fin D, algebraMap E[X] K (rU i) * v i =
      ∑ i : Fin D, algebraMap E[X] K (∑ j : Fin D, C (u j) * rj j i) * v i := by
    rw [← hrU_val, hu_pow]
    calc ∑ j : Fin D, algebraMap E K (u j) * v j ^ Fintype.card E
        = ∑ j : Fin D, ∑ i : Fin D,
            algebraMap E[X] K (C (u j) * rj j i) * v i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hrj_val j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [map_mul, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] K,
              mul_assoc]
      _ = ∑ i : Fin D, ∑ j : Fin D, algebraMap E[X] K (C (u j) * rj j i) * v i := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [map_sum, Finset.sum_mul]
  have hcoord_eq : ∀ i : Fin D, rU i = ∑ j : Fin D, C (u j) * rj j i := by
    have hdiff : ∑ i : Fin D, (rU i - ∑ j : Fin D, C (u j) * rj j i) • v i = 0 := by
      simp_rw [sub_smul, Algebra.smul_def, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hsum_eq
    intro i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.linearIndependent_poly _ hdiff i)
  ext i
  rw [← hrU_ev, evalCoords_apply, hcoord_eq i]
  simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, frobMatrix]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matGet_matTranspose D D _ i.isLt j.isLt, matGet_eq_getD]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
    Option.map_some, Option.getD_some, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C]
  have hcol : evalCoords α (rj j) i =
      (fiberPowPos D (fiberTensor D α TL) (stdBasisVec E D j.val) (Fintype.card E - 1)).getD
        i.val 0 := congrFun (hrj_ev j) i
  rw [← List.getD_eq_getElem?_getD, ← hcol, evalCoords_apply, mul_comm]

public theorem frobMatrix_pow_mulVec_eq {E K : Type*} [Field E] [Fintype E] [Field K]
    [Algebra E K] [Algebra E[X] K] [Algebra (RatFunc E) K]
    [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    {p1 : Fin D → E[X]} (hp1 : (1 : K) = ∑ i : Fin D, algebraMap E[X] K (p1 i) * v i)
    {TL : List (List (List (List E)))}
    (hTL : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) = T i j k)
    (e : ℕ) (u : Fin D → E) :
    (listToMatrix D D (frobMatrix D (Fintype.card E) (fiberTensor D α TL)) ^ e) *ᵥ u =
      mulAtPow T α (evalCoords α p1) u (Fintype.card E ^ e) := by
  induction e generalizing u with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, pow_zero, show (1 : ℕ) = 0 + 1 from rfl, mulAtPow_succ,
      mulAtPow_zero]
    exact (mulAt_oneVec_right h α hp1 u).symm
  | succ e ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, frobMatrix_mulVec_eq h α hp1 hTL, ih]
    -- Show `mulAtPow (mulAtPow u qE) (qE ^ e) = mulAtPow u (qE ^ (e + 1))`!
    let pu : Fin D → E[X] := fun i => C (u i)
    have hpu_val : ∑ i : Fin D, algebraMap E[X] K (pu i) * v i = liftCoords (E := E) v u :=
      Finset.sum_congr rfl fun i _ => by
        rw [show pu i = C (u i) from rfl, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply E E[X] K]
    have hpu_ev : evalCoords α pu = u := evalCoords_C α u
    obtain ⟨r1, hr1_val, hr1_ev⟩ := exists_poly_pow_evalCoords h α hp1 pu (Fintype.card E)
    rw [hpu_val] at hr1_val
    rw [hpu_ev] at hr1_ev
    obtain ⟨r2, hr2_val, hr2_ev⟩ := exists_poly_pow_evalCoords h α hp1 r1 (Fintype.card E ^ e)
    rw [hr1_ev] at hr2_ev
    rw [← hr1_val, ← pow_mul, ← pow_succ'] at hr2_val
    obtain ⟨r3, hr3_val, hr3_ev⟩ :=
      exists_poly_pow_evalCoords h α hp1 pu (Fintype.card E ^ (e + 1))
    rw [hpu_val] at hr3_val
    rw [hpu_ev] at hr3_ev
    have hcoeff : r2 = r3 := by
      have hdiff : ∑ i : Fin D, (r2 i - r3 i) • v i = 0 := by
        simp_rw [sub_smul, Algebra.smul_def, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (hr2_val.symm.trans hr3_val)
      funext i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.linearIndependent_poly _ hdiff i)
    rw [← hr2_ev, hcoeff, hr3_ev]

/-- **Exact specification of `radicalBasis`:** the rows of `radicalBasis D |E| (fiberTensor D α TL)`
are linearly independent of length `D` and span the exact `π`-radical subspace
`{u : Fin D → E | liftCoords v u ∈ piRadical h α}`. -/
public theorem radicalBasis_spec {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K]
    [Algebra E K] [Algebra E[X] K] [Algebra (RatFunc E) K]
    [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    {TL : List (List (List (List E)))}
    (hTL : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) =
      T i j k) :
    let F := fiberTensor D α TL
    let N_basis := radicalBasis D (Fintype.card E) F
    (∀ w ∈ N_basis, w.length = D) ∧
    LinearIndependent E (fun (idx : Fin N_basis.length) (j : Fin D) =>
      (N_basis.get idx).getD j.val 0) ∧
    (∀ w ∈ N_basis,
      ⟨liftCoords (E := E) v (fun j : Fin D => w.getD j.val 0),
        liftCoords_mem_orderSubalgebra h _⟩ ∈ piRadical h α) ∧
    ∀ u : Fin D → E,
      ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ ∈ piRadical h α →
        ∃ c : Fin N_basis.length → E,
          ∀ j : Fin D, u j =
            ∑ idx : Fin N_basis.length, c idx * (N_basis.get idx).getD j.val 0 := by
  obtain ⟨p1, hp1⟩ := h.mem_orderSubalgebra_iff_exists_poly.mp (one_mem h.orderSubalgebra)
  have hge : D ≤ Fintype.card E ^ D := by
    have h2 : 2 ≤ Fintype.card E := Fintype.one_lt_card
    exact (Nat.lt_two_pow_self (n := D)).le.trans (Nat.pow_le_pow_left h2 D)
  have hspec := kernelBasis_spec (matDims_matPowList D
    (frobMatrix D (Fintype.card E) (fiberTensor D α TL)) D)
  obtain ⟨hlen, hker, hli, hspan⟩ := hspec
  refine ⟨hlen, hli, fun w hw => ?_, fun u hu => ?_⟩
  · have hmul := hker w hw
    rw [listToMatrix_matPowList, frobMatrix_pow_mulVec_eq h α hp1 hTL] at hmul
    exact (liftCoords_mem_piRadical_iff_mulAtPow_eq_zero h α hp1 hge _).mpr hmul
  · have hmul := (liftCoords_mem_piRadical_iff_mulAtPow_eq_zero h α hp1 hge u).mp hu
    rw [← frobMatrix_pow_mulVec_eq h α hp1 hTL, ← listToMatrix_matPowList] at hmul
    exact hspan u hmul

/-- **Double-orthogonality parity check:** if the rows of `B` (`s × D`) are linearly independent and
span `N : Submodule E (Fin D → E)`, then `H := kernelBasis D B` satisfies
`u ∈ N ↔ listToMatrix H.length D H *ᵥ u = 0`. -/
private theorem mem_span_iff_parityCheck_mulVec_eq_zero {E : Type*} [Field E] [DecidableEq E]
    {D : ℕ} {B : List (List E)} (hB_len : ∀ w ∈ B, w.length = D)
    (hB_li : LinearIndependent E (fun (idx : Fin B.length) (j : Fin D) =>
      (B.get idx).getD j.val 0)) :
    let H := kernelBasis D B
    let N : Submodule E (Fin D → E) :=
      Submodule.span E (Set.range fun (idx : Fin B.length) (j : Fin D) =>
        (B.get idx).getD j.val 0)
    (∀ w ∈ H, w.length = D) ∧
    ∀ u : Fin D → E, u ∈ N ↔ listToMatrix H.length D H *ᵥ u = 0 := by
  have hB_dim : MatDims B.length D B := ⟨rfl, hB_len⟩
  obtain ⟨hH_len, hH_ker, hH_li, hH_span⟩ := kernelBasis_spec hB_dim
  let H := kernelBasis D B
  let A_B := listToMatrix B.length D B
  let A_H := listToMatrix H.length D H
  let N : Submodule E (Fin D → E) :=
    Submodule.span E (Set.range fun (idx : Fin B.length) (j : Fin D) =>
      (B.get idx).getD j.val 0)
  have hrow_B : ∀ (idx : Fin B.length) (j : Fin D), A_B idx j = (B.get idx).getD j.val 0 := by
    intro idx j
    simp only [A_B, listToMatrix_apply, matGet_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem idx.isLt, Option.getD_some, List.get_eq_getElem]
  have hrow_H : ∀ (idx : Fin H.length) (j : Fin D), A_H idx j = (H.get idx).getD j.val 0 := by
    intro idx j
    simp only [A_H, listToMatrix_apply, matGet_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem idx.isLt, Option.getD_some, List.get_eq_getElem]
  have hle : N ≤ LinearMap.ker (Matrix.mulVecLin A_H) := by
    rw [Submodule.span_le]
    rintro _ ⟨idxB, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext idxH
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hk := congrFun (hH_ker (H.get idxH) (List.get_mem _ _)) idxB
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
    have hsum_eq : ∑ j : Fin D, A_H idxH j * (B.get idxB).getD j.val 0 =
        ∑ j : Fin D, listToMatrix B.length D B idxB j * (H.get idxH).getD j.val 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrow_H idxH j, show listToMatrix B.length D B idxB j = (B.get idxB).getD j.val 0 from
        hrow_B idxB j, mul_comm]
    rw [hsum_eq, hk]
  -- Count dimensions via rank-nullity to conclude `N = ker(A_H)`!
  have hdim_N : Module.finrank E N = B.length := by
    rw [finrank_span_eq_card hB_li, Fintype.card_fin]
  have hdim_kerB : Module.finrank E (LinearMap.ker (Matrix.mulVecLin A_B)) = H.length := by
    have hsp : LinearMap.ker (Matrix.mulVecLin A_B) =
        Submodule.span E (Set.range fun (idx : Fin H.length) (j : Fin D) =>
          (H.get idx).getD j.val 0) := by
      refine le_antisymm ?_ ?_
      · intro x hx
        obtain ⟨c, hc⟩ := hH_span x (LinearMap.mem_ker.mp hx)
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨c, ?_⟩
        ext j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hc j).symm
      · rw [Submodule.span_le]
        rintro _ ⟨idx, rfl⟩
        exact LinearMap.mem_ker.mpr (hH_ker (H.get idx) (List.get_mem _ _))
    rw [hsp, finrank_span_eq_card hH_li, Fintype.card_fin]
  have hrank_eq : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin D) E),
      LinearIndependent E (fun i : Fin m => M i) →
      Module.finrank E (LinearMap.range (Matrix.mulVecLin M)) = m := by
    intro m M hliM
    have hsurj : Function.Surjective (Matrix.mulVecLin M) := by
      -- Row linear independence implies `Mᵀ` is injective, hence `mulVecLin M` is surjective.
      rw [← LinearMap.range_eq_top]
      by_contra hne
      have hlt : Module.finrank E (LinearMap.range (Matrix.mulVecLin M)) < m := by
        have h1 := Submodule.finrank_lt hne
        simpa [Module.finrank_pi, Fintype.card_fin] using h1
      -- Pick a nonzero linear functional vanishing on `range (mulVecLin M)` via transpose rank.
      have hker_tr : 0 < Module.finrank E (LinearMap.ker (Matrix.mulVecLin Mᵀ)) := by
        have hr1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
        have hdom : Module.finrank E (Fin m → E) = m := by simp
        rw [hdom] at hr1
        have hrg : Module.finrank E (LinearMap.range (Matrix.mulVecLin Mᵀ)) =
            Module.finrank E (LinearMap.range (Matrix.mulVecLin M)) := by
          simpa [Matrix.rank] using Matrix.rank_transpose M
        omega
      have hne_bot : LinearMap.ker (Matrix.mulVecLin Mᵀ) ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_tr
        omega
      obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hc0 : ∑ i : Fin m, c i • M i = 0 := by
        ext j
        have hmj := congrFun (LinearMap.mem_ker.mp hc_mem) j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply] at hmj
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hmj
      exact hc_ne (funext fun i => Fintype.linearIndependent_iff.mp hliM c hc0 i)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hli_AB : LinearIndependent E (fun i : Fin B.length => A_B i) := by
    convert hB_li using 1
    funext i j; exact hrow_B i j
  have hli_AH : LinearIndependent E (fun i : Fin H.length => A_H i) := by
    convert hH_li using 1
    funext i j; exact hrow_H i j
  have hrB := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A_B)
  have hrH := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A_H)
  rw [hrank_eq A_B hli_AB, hdim_kerB, Module.finrank_pi, Fintype.card_fin] at hrB
  rw [hrank_eq A_H hli_AH, Module.finrank_pi, Fintype.card_fin] at hrH
  have hdim_eq : Module.finrank E N = Module.finrank E (LinearMap.ker (Matrix.mulVecLin A_H)) := by
    omega
  have hEq : N = LinearMap.ker (Matrix.mulVecLin A_H) :=
    Submodule.eq_of_le_of_finrank_eq hle hdim_eq
  refine ⟨hH_len, fun u => ?_⟩
  change u ∈ N ↔ listToMatrix (kernelBasis D B).length D (kernelBasis D B) *ᵥ u = 0
  rw [hEq, LinearMap.mem_ker]
  rfl

/-- **Exact specification of `multiplierBasis`:** the rows of `multiplierBasis D |E| α TL` are
linearly independent of length `D` and span `multiplierSubspace T α N`, where
`N = {u | liftCoords v u ∈ piRadical h α}`. -/
public theorem multiplierBasis_spec {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K]
    [Algebra E K] [Algebra E[X] K] [Algebra (RatFunc E) K]
    [IsScalarTower E E[X] K] [IsScalarTower E[X] (RatFunc E) K]
    {D : ℕ} {v : Fin D → K} {T : Fin D → Fin D → Fin D → E[X]}
    (h : IsOrderBasis (E := E) v T) (α : E)
    {TL : List (List (List (List E)))}
    (hTL : ∀ i j k : Fin D, listToPoly (((TL.getD i.val []).getD j.val []).getD k.val []) =
      T i j k) :
    let U := multiplierBasis D (Fintype.card E) α TL
    ∃ N : Submodule E (Fin D → E),
      (∀ u : Fin D → E,
        u ∈ N ↔ ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ ∈ piRadical h α) ∧
      (∀ w ∈ U, w.length = D) ∧
      LinearIndependent E (fun (idx : Fin U.length) (j : Fin D) => (U.get idx).getD j.val 0) ∧
      (∀ w ∈ U, (fun j : Fin D => w.getD j.val 0) ∈ multiplierSubspace T α N) ∧
      ∀ u ∈ multiplierSubspace T α N,
        ∃ c : Fin U.length → E,
          ∀ j : Fin D, u j = ∑ idx : Fin U.length, c idx * (U.get idx).getD j.val 0 := by
  let F := fiberTensor D α TL
  let F' := derivFiberTensor D α TL
  let N_basis := radicalBasis D (Fintype.card E) F
  obtain ⟨hN_len, hN_li, hN_mem, hN_span⟩ := radicalBasis_spec h α hTL
  let N : Submodule E (Fin D → E) :=
    Submodule.span E (Set.range fun (idx : Fin N_basis.length) (j : Fin D) =>
      (N_basis.get idx).getD j.val 0)
  have hN_iff : ∀ u : Fin D → E,
      u ∈ N ↔ ⟨liftCoords (E := E) v u, liftCoords_mem_orderSubalgebra h u⟩ ∈ piRadical h α := by
    intro u
    constructor
    · intro hu
      rw [Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨c, rfl⟩ := hu
      have hcomb : (⟨liftCoords (E := E) v (∑ idx : Fin N_basis.length,
            c idx • fun j : Fin D => (N_basis.get idx).getD j.val 0),
            liftCoords_mem_orderSubalgebra h _⟩ : h.orderSubalgebra) =
          ∑ idx : Fin N_basis.length,
            algebraMap E[X] h.orderSubalgebra (C (c idx)) *
              ⟨liftCoords (E := E) v (fun j : Fin D => (N_basis.get idx).getD j.val 0),
                liftCoords_mem_orderSubalgebra h _⟩ := by
        apply Subtype.ext
        push_cast
        simp only [liftCoords_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
          map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun j _ => ?_
        change algebraMap E K (c idx) * algebraMap E K ((N_basis.get idx).getD j.val 0) * v j =
          algebraMap E[X] K (C (c idx)) * (algebraMap E K ((N_basis.get idx).getD j.val 0) * v j)
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] K, mul_assoc]
      rw [hcomb]
      exact Submodule.sum_mem _ fun idx _ =>
        Ideal.mul_mem_left _ _ (hN_mem (N_basis.get idx) (List.get_mem _ _))
    · intro hu
      obtain ⟨c, hc⟩ := hN_span u hu
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨c, ?_⟩
      ext j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hc j).symm
  obtain ⟨hH_len, hH_iff⟩ := mem_span_iff_parityCheck_mulVec_eq_zero hN_len hN_li
  let H_N := kernelBasis D N_basis
  let M_rows := multiplierMatrix D F F' N_basis
  have hM_dim : MatDims M_rows.length D M_rows := by
    refine ⟨rfl, fun row hrow => ?_⟩
    simp only [M_rows, multiplierMatrix, List.mem_append, List.mem_flatMap, List.mem_map] at hrow
    rcases hrow with (h1 | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩
    · exact hH_len row h1
    · simp
    · simp
  have hM_ker_iff : ∀ u : Fin D → E,
      listToMatrix M_rows.length D M_rows *ᵥ u = 0 ↔ u ∈ multiplierSubspace T α N := by
    intro u
    have hdot_iff : listToMatrix M_rows.length D M_rows *ᵥ u = 0 ↔
        ∀ row ∈ M_rows, ∑ i : Fin D, row.getD i.val 0 * u i = 0 := by
      constructor
      · intro h0 row hrow
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hrow
        have hi := congrFun h0 ⟨idx, hidx⟩
        simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
          Pi.zero_apply] at hi
        exact hi
      · intro hall
        ext idx
        simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt, Option.getD_some,
          Pi.zero_apply]
        exact hall M_rows[idx.val] (List.getElem_mem _)
    rw [hdot_iff]
    -- Characterize the 3 row blocks of `M_rows`!
    have hblock1 : (∀ row ∈ H_N, ∑ i : Fin D, row.getD i.val 0 * u i = 0) ↔ u ∈ N := by
      rw [hH_iff u]
      constructor
      · intro hall
        ext idx
        have := hall H_N[idx.val] (List.getElem_mem _)
        simpa [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt] using this
      · intro h0 row hrow
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hrow
        have := congrFun h0 ⟨idx, hidx⟩
        dsimp only [H_N, N_basis, F] at hidx ⊢
        simpa [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using this
    have hblock2 :
        (∀ nb ∈ N_basis, ∀ k : Fin D,
          ∑ i : Fin D, (((List.range D).map fun j =>
            (((F.getD i.val []).getD j []).getD k.val 0) * nb.getD j 0).sum) * u i = 0) ↔
        ∀ nb ∈ N_basis, mulAt T α u (fun j : Fin D => nb.getD j.val 0) = 0 := by
      refine ⟨fun hall nb hnb => ?_, fun hall nb hnb k => ?_⟩
      · ext k
        have hk := hall nb hnb k
        simp only [mulAt_apply, Pi.zero_apply]
        have hsum_eq : ∑ i : Fin D, ∑ j : Fin D, (T i j k).eval α * u i * nb.getD j.val 0 =
            ∑ i : Fin D, (((List.range D).map fun j =>
              (((F.getD i.val []).getD j []).getD k.val 0) * nb.getD j 0).sum) * u i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [list_sum_range_eq_fin, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [fiberTensor_getD α hTL i j k]; ring
        rw [hsum_eq, hk]
      · have hk := congrFun (hall nb hnb) k
        simp only [mulAt_apply, Pi.zero_apply] at hk
        have hsum_eq : ∑ i : Fin D, (((List.range D).map fun j =>
              (((F.getD i.val []).getD j []).getD k.val 0) * nb.getD j 0).sum) * u i =
            ∑ i : Fin D, ∑ j : Fin D, (T i j k).eval α * u i * nb.getD j.val 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [list_sum_range_eq_fin, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [fiberTensor_getD α hTL i j k]; ring
        rw [hsum_eq, hk]
    have hblock3 :
        (∀ nb ∈ N_basis, ∀ wc ∈ H_N,
          ∑ i : Fin D, (((List.range D).flatMap fun k =>
            (List.range D).map fun j =>
              wc.getD k 0 * ((((F'.getD i.val []).getD j []).getD k 0) * nb.getD j 0)).sum) *
            u i = 0) ↔
        ∀ nb ∈ N_basis, derivMulAt T α u (fun j : Fin D => nb.getD j.val 0) ∈ N := by
      have hterm : ∀ (nb wc : List E),
          ∑ i : Fin D, (((List.range D).flatMap fun k =>
            (List.range D).map fun j =>
              wc.getD k 0 * ((((F'.getD i.val []).getD j []).getD k 0) * nb.getD j 0)).sum) *
            u i =
          ∑ k : Fin D, wc.getD k.val 0 *
            derivMulAt T α u (fun j : Fin D => nb.getD j.val 0) k := by
        intro nb wc
        have hinner : ∀ i : Fin D,
            ((List.range D).flatMap fun k =>
              (List.range D).map fun j =>
                wc.getD k 0 * ((((F'.getD i.val []).getD j []).getD k 0) * nb.getD j 0)).sum =
            ∑ k : Fin D, ∑ j : Fin D,
              wc.getD k.val 0 * ((Polynomial.derivative (T i j k)).eval α * nb.getD j.val 0) := by
          intro i
          change (((List.range D).map fun k =>
            (List.range D).map fun j =>
              wc.getD k 0 * ((((F'.getD i.val []).getD j []).getD k 0) * nb.getD j 0)).flatten).sum
            = _
          rw [List.sum_flatten, List.map_map, list_sum_range_eq_fin]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Function.comp_apply]
          rw [list_sum_range_eq_fin]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [derivFiberTensor_getD α hTL i j k]
        simp_rw [hinner, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [derivMulAt_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      constructor
      · intro hall nb hnb
        rw [hH_iff]
        ext idxH
        have := hall nb hnb H_N[idxH.val] (List.getElem_mem _)
        rw [hterm] at this
        simpa [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idxH.isLt] using this
      · intro hall nb hnb wc hwc
        rw [hterm]
        have h0 := (hH_iff _).mp (hall nb hnb)
        obtain ⟨idxH, hidxH, rfl⟩ := List.mem_iff_getElem.mp hwc
        have := congrFun h0 ⟨idxH, hidxH⟩
        dsimp only [H_N, N_basis, F] at hidxH ⊢
        simpa [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxH] using this
    -- Assemble all 3 blocks!
    have hsplit : (∀ row ∈ M_rows, ∑ i : Fin D, row.getD i.val 0 * u i = 0) ↔
        (∀ row ∈ H_N, ∑ i : Fin D, row.getD i.val 0 * u i = 0) ∧
        (∀ nb ∈ N_basis, ∀ k : Fin D,
          ∑ i : Fin D, (((List.range D).map fun j =>
            (((F.getD i.val []).getD j []).getD k.val 0) * nb.getD j 0).sum) * u i = 0) ∧
        (∀ nb ∈ N_basis, ∀ wc ∈ H_N,
          ∑ i : Fin D, (((List.range D).flatMap fun k =>
            (List.range D).map fun j =>
              wc.getD k 0 * ((((F'.getD i.val []).getD j []).getD k 0) * nb.getD j 0)).sum) *
            u i = 0) := by
      simp only [M_rows, multiplierMatrix, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      constructor
      · intro hall
        refine ⟨fun row hrow => hall row (Or.inl (Or.inl hrow)),
          fun nb hnb k => ?_, fun nb hnb wc hwc => ?_⟩
        · have hrow := hall _ (Or.inl (Or.inr ⟨nb, hnb, k.val, k.isLt, rfl⟩))
          convert hrow using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [List.getD_eq_getElem?_getD, i.isLt]
        · have hrow := hall _ (Or.inr ⟨nb, hnb, wc, hwc, rfl⟩)
          convert hrow using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [List.getD_eq_getElem?_getD, i.isLt]
      · rintro ⟨h1, h2, h3⟩ row hrow
        rcases hrow with (hrow1 | ⟨nb, hnb, k, hk, rfl⟩) | ⟨nb, hnb, wc, hwc, rfl⟩
        · exact h1 row hrow1
        · convert h2 nb hnb ⟨k, hk⟩ using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [List.getD_eq_getElem?_getD, i.isLt]
        · convert h3 nb hnb wc hwc using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [hsplit, hblock1, hblock2, hblock3, mem_multiplierSubspace_def]
    constructor
    · rintro ⟨huN, hmul_b, hder_b⟩
      refine ⟨huN, fun n hn => ?_⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hn
      obtain ⟨c, rfl⟩ := hn
      refine ⟨?_, ?_⟩
      · ext k
        simp only [mulAt_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have : ∑ i : Fin D, ∑ j : Fin D, (T i j k).eval α * u i *
            ∑ idx : Fin N_basis.length, c idx * (N_basis.get idx).getD j.val 0 =
            ∑ idx : Fin N_basis.length, c idx *
              mulAt T α u (fun j : Fin D => (N_basis.get idx).getD j.val 0) k := by
          simp_rw [mulAt_apply, Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        exact Finset.sum_eq_zero fun idx _ => by
          rw [hmul_b (N_basis.get idx) (List.get_mem _ _), Pi.zero_apply, mul_zero]
      · have hder_lin : derivMulAt T α u (∑ idx : Fin N_basis.length,
            c idx • fun j : Fin D => (N_basis.get idx).getD j.val 0) =
            ∑ idx : Fin N_basis.length,
              c idx • derivMulAt T α u (fun j : Fin D => (N_basis.get idx).getD j.val 0) := by
          ext k
          simp only [derivMulAt_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
        rw [hder_lin]
        exact Submodule.sum_mem _ fun idx _ =>
          Submodule.smul_mem N (c idx) (hder_b (N_basis.get idx) (List.get_mem _ _))
    · rintro ⟨huN, hmul_all⟩
      refine ⟨huN, fun nb hnb => ?_, fun nb hnb => ?_⟩
      · exact (hmul_all _ ((hN_iff _).mpr (hN_mem nb hnb))).1
      · exact (hmul_all _ ((hN_iff _).mpr (hN_mem nb hnb))).2
  obtain ⟨hU_len, hU_ker, hU_li, hU_span⟩ := kernelBasis_spec hM_dim
  refine ⟨N, hN_iff, hU_len, hU_li, fun w hw => (hM_ker_iff _).mp (hU_ker w hw),
    fun u hu => hU_span u ((hM_ker_iff u).mpr hu)⟩

end FiberAndMultiplier

/-! ### 2. Factored Tensor Basis Change, Linear-Factor Scaling, and Discriminant Bound -/

section TensorUpdate

/-- Factored `O(D^4 L)` basis change `tildeT[i,j,k] = ∑_{a,b,c} M[i,a] M[j,b] T[a,b,c] Minv[c,k]`
on fixed-length `L` polynomial tensors. -/
@[expose]
public def tensorChangeBasis {E : Type*} [Semiring E] (D L : ℕ) (M Minv : List (List E))
    (T : List (List (List (List E)))) : List (List (List (List E))) :=
  let T1 := (List.range D).map fun i =>
    (List.range D).map fun b =>
      (List.range D).map fun c =>
        polySum L ((List.range D).map fun a =>
          polyScale L (matGet M i a) (((T.getD a []).getD b []).getD c []))
  let T2 := (List.range D).map fun i =>
    (List.range D).map fun j =>
      (List.range D).map fun c =>
        polySum L ((List.range D).map fun b =>
          polyScale L (matGet M j b) (((T1.getD i []).getD b []).getD c []))
  (List.range D).map fun i =>
    (List.range D).map fun j =>
      (List.range D).map fun k =>
        polySum L ((List.range D).map fun c =>
          polyScale L (matGet Minv c k) (((T2.getD i []).getD j []).getD c []))

/-- Apply the `(X - α)` scaling/division factors to `tildeT` for a Round-2 basis update of rank
`r` at `α`. -/
@[expose]
public def tensorScaleAt {E : Type*} [Ring E] (D L r : ℕ) (α : E)
    (tildeT : List (List (List (List E)))) : List (List (List (List E))) :=
  (List.range D).map fun i =>
    (List.range D).map fun j =>
      (List.range D).map fun k =>
        let p := ((tildeT.getD i []).getD j []).getD k []
        if i < r ∧ j < r then
          if k < r then polyDivLin L α p else polyDivLin L α (polyDivLin L α p)
        else if i < r ∨ j < r then
          if k < r then padTrunc L p else polyDivLin L α p
        else
          if k < r then polyMulLinTrunc L α p else padTrunc L p

/-- Shape predicate for a `D × D × D` tensor of fixed-length-`L` polynomial lists. -/
@[expose]
public def TensorShape {E : Type*} (D L : ℕ) (TL : List (List (List (List E)))) : Prop :=
  TL.length = D ∧
  ∀ m1 ∈ TL, m1.length = D ∧ ∀ m2 ∈ m1, m2.length = D ∧ ∀ p ∈ m2, p.length = L

/-- Exactness of `tensorChangeBasis` when every polynomial entry has degree `≤ dMax < L`. -/
public theorem tensorChangeBasis_spec {E : Type*} [CommRing E] {D L dMax : ℕ} (hL : dMax < L)
    {M Minv : List (List E)} {TL : List (List (List (List E)))}
    {T : Fin D → Fin D → Fin D → E[X]}
    (hTL_eq : ∀ a b c : Fin D, listToPoly (((TL.getD a.val []).getD b.val []).getD c.val []) =
      T a b c)
    (hTL_deg : ∀ a b c : Fin D, (T a b c).natDegree ≤ dMax) :
    let tildeTL := tensorChangeBasis D L M Minv TL
    let MM := listToMatrix D D M
    let MMinv := listToMatrix D D Minv
    TensorShape D L tildeTL ∧
    (∀ i j k : Fin D,
      (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
        C (MM i a) * C (MM j b) * T a b c * C (MMinv c k)).natDegree ≤ dMax) ∧
    ∀ i j k : Fin D,
      listToPoly (((tildeTL.getD i.val []).getD j.val []).getD k.val []) =
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
          C (MM i a) * C (MM j b) * T a b c * C (MMinv c k) := by
  have hpolyScale_eq : ∀ (s : E) (pL : List E),
      (listToPoly pL).natDegree < L →
      listToPoly (polyScale L s pL) = C s * listToPoly pL := by
    intro s pL hdeg
    ext d
    rw [coeff_listToPoly, getD_polyScale, Polynomial.coeff_C_mul, coeff_listToPoly]
    by_cases hd : d < L
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]
      have h0 : (listToPoly pL).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (Nat.le_of_not_lt hd))
      rw [coeff_listToPoly] at h0
      rw [h0, mul_zero]
  have hpolySum_scale : ∀ (f : ℕ → E) (g : ℕ → List E) (gp : Fin D → E[X]),
      (∀ a : Fin D, listToPoly (g a.val) = gp a) →
      (∀ a : Fin D, (gp a).natDegree ≤ dMax) →
      listToPoly (polySum L ((List.range D).map fun a => polyScale L (f a) (g a))) =
        ∑ a : Fin D, C (f a.val) * gp a := by
    intro f g gp hgp hdeg
    rw [listToPoly_polySum fun p hp d hd => by
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨a, _, rfl⟩ := hp
      rw [getD_polyScale, ite_eq_right (Nat.not_lt.mpr hd)]]
    rw [List.map_map, list_sum_range_eq_fin]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [Function.comp_apply]
    rw [hpolyScale_eq _ _ (by rw [hgp a]; exact lt_of_le_of_lt (hdeg a) hL), hgp a]
  have hdeg_sum_C_mul : ∀ (f : Fin D → E) (gp : Fin D → E[X]),
      (∀ a : Fin D, (gp a).natDegree ≤ dMax) →
      (∑ a : Fin D, C (f a) * gp a).natDegree ≤ dMax := by
    intro f gp hdeg
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun a _ => (Polynomial.natDegree_C_mul_le _ _).trans (hdeg a)⟩
  let MM := listToMatrix D D M
  let MMinv := listToMatrix D D Minv
  let T1p : Fin D → Fin D → Fin D → E[X] := fun i b c => ∑ a : Fin D, C (MM i a) * T a b c
  let T2p : Fin D → Fin D → Fin D → E[X] := fun i j c => ∑ b : Fin D, C (MM j b) * T1p i b c
  let T3p : Fin D → Fin D → Fin D → E[X] := fun i j k => ∑ c : Fin D, C (MMinv c k) * T2p i j c
  have hdeg1 : ∀ i b c : Fin D, (T1p i b c).natDegree ≤ dMax := fun i b c =>
    hdeg_sum_C_mul _ _ (fun a => hTL_deg a b c)
  have hdeg2 : ∀ i j c : Fin D, (T2p i j c).natDegree ≤ dMax := fun i j c =>
    hdeg_sum_C_mul _ _ (fun b => hdeg1 i b c)
  have hdeg3 : ∀ i j k : Fin D, (T3p i j k).natDegree ≤ dMax := fun i j k =>
    hdeg_sum_C_mul _ _ (fun c => hdeg2 i j c)
  have hT3_eq : ∀ i j k : Fin D,
      T3p i j k = ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
        C (MM i a) * C (MM j b) * T a b c * C (MMinv c k) := by
    intro i j k
    simp only [T3p, T2p, T1p, Finset.mul_sum]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  let T1L := (List.range D).map fun i =>
    (List.range D).map fun b =>
      (List.range D).map fun c =>
        polySum L ((List.range D).map fun a =>
          polyScale L (matGet M i a) (((TL.getD a []).getD b []).getD c []))
  let T2L := (List.range D).map fun i =>
    (List.range D).map fun j =>
      (List.range D).map fun c =>
        polySum L ((List.range D).map fun b =>
          polyScale L (matGet M j b) (((T1L.getD i []).getD b []).getD c []))
  have hT1L : ∀ i b c : Fin D,
      listToPoly (((T1L.getD i.val []).getD b.val []).getD c.val []) = T1p i b c := by
    intro i b c
    simp only [T1L, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, List.getElem?_range b.isLt, List.getElem?_range c.isLt,
      Option.map_some, Option.getD_some]
    exact hpolySum_scale (fun a => matGet M i.val a)
      (fun a => ((TL.getD a []).getD b.val []).getD c.val []) (fun a => T a b c)
      (fun a => hTL_eq a b c) (fun a => hTL_deg a b c)
  have hT2L : ∀ i j c : Fin D,
      listToPoly (((T2L.getD i.val []).getD j.val []).getD c.val []) = T2p i j c := by
    intro i j c
    simp only [T2L, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, List.getElem?_range j.isLt, List.getElem?_range c.isLt,
      Option.map_some, Option.getD_some]
    exact hpolySum_scale (fun b => matGet M j.val b)
      (fun b => ((T1L.getD i.val []).getD b []).getD c.val []) (fun b => T1p i b c)
      (fun b => hT1L i b c) (fun b => hdeg1 i b c)
  refine ⟨⟨by simp [tensorChangeBasis], fun m1 hm1 => ?_⟩,
    fun i j k => by rw [← hT3_eq i j k]; exact hdeg3 i j k, fun i j k => ?_⟩
  · simp only [tensorChangeBasis, List.mem_map] at hm1
    obtain ⟨_, _, rfl⟩ := hm1
    refine ⟨by simp, fun m2 hm2 => ?_⟩
    simp only [List.mem_map] at hm2
    obtain ⟨_, _, rfl⟩ := hm2
    refine ⟨by simp, fun p hp => ?_⟩
    simp only [List.mem_map] at hp
    obtain ⟨_, _, rfl⟩ := hp
    exact length_polySum L _
  · rw [← hT3_eq i j k]
    change listToPoly (((((List.range D).map fun i' =>
      (List.range D).map fun j' =>
        (List.range D).map fun k' =>
          polySum L ((List.range D).map fun c =>
            polyScale L (matGet Minv c k') (((T2L.getD i' []).getD j' []).getD c []))).getD
      i.val []).getD j.val []).getD k.val []) = T3p i j k
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, List.getElem?_range j.isLt, List.getElem?_range k.isLt,
      Option.map_some, Option.getD_some]
    exact hpolySum_scale (fun c => matGet Minv c k.val)
      (fun c => ((T2L.getD i.val []).getD j.val []).getD c []) (fun c => T2p i j c)
      (fun c => hT2L i j c) (fun c => hdeg2 i j c)

public theorem tensorShape_tensorScaleAt {E : Type*} [Ring E] (D L r : ℕ) (α : E)
    (tildeTL : List (List (List (List E)))) :
    TensorShape D L (tensorScaleAt D L r α tildeTL) := by
  refine ⟨by simp [tensorScaleAt], fun m1 hm1 => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm1
  refine ⟨by simp, fun m2 hm2 => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm2
  refine ⟨by simp, fun p hp => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  split_ifs <;> simp [length_polyDivLin, length_padTrunc, length_polyMulLinTrunc]

/-- Exactness of `tensorScaleAt` matching the `RoundTwoUpdate.updateBasis` polynomial relation
and increasing `maxDeg` by at most `1`. -/
public theorem tensorScaleAt_spec {E : Type*} [Field E] {D L r dMax : ℕ}
    (hL : dMax + 1 < L) (α : E)
    {tildeTL : List (List (List (List E)))}
    {tildeT T' : Fin D → Fin D → Fin D → E[X]}
    (hshape : TensorShape D L tildeTL)
    (htilde_eq : ∀ i j k : Fin D,
      listToPoly (((tildeTL.getD i.val []).getD j.val []).getD k.val []) = tildeT i j k)
    (htilde_deg : ∀ i j k : Fin D, (tildeT i j k).natDegree ≤ dMax)
    (hrel : ∀ i j k : Fin D,
      (if i.val < r then X - C α else 1) * (if j.val < r then X - C α else 1) * T' i j k =
        (if k.val < r then X - C α else 1) * tildeT i j k) :
    TensorShape D L (tensorScaleAt D L r α tildeTL) ∧
    (∀ i j k : Fin D, (T' i j k).natDegree ≤ dMax + 1) ∧
    ∀ i j k : Fin D,
      listToPoly ((((tensorScaleAt D L r α tildeTL).getD i.val []).getD j.val []).getD k.val []) =
        T' i j k := by
  let π : E[X] := X - C α
  have hpi_ne : π ≠ 0 := X_sub_C_ne_zero α
  have hpi_deg : π.natDegree = 1 := Polynomial.natDegree_X_sub_C α
  have hlen_p : ∀ i j k : Fin D,
      (((tildeTL.getD i.val []).getD j.val []).getD k.val []).length = L := by
    intro i j k
    obtain ⟨h0, h1⟩ := hshape
    have hi : i.val < tildeTL.length := by rw [h0]; exact i.isLt
    have hm1 := h1 _ (List.getElem_mem hi)
    have hj : j.val < (tildeTL[i.val]'hi).length := by rw [hm1.1]; exact j.isLt
    have hm2 := hm1.2 _ (List.getElem_mem hj)
    have hk : k.val < ((tildeTL[i.val]'hi)[j.val]'hj).length := by rw [hm2.1]; exact k.isLt
    have hp := hm2.2 _ (List.getElem_mem hk)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hk] using hp
  have hpad_eq : ∀ {p : List E}, p.length = L → listToPoly (padTrunc L p) = listToPoly p := by
    intro p hp
    ext d
    rw [coeff_listToPoly, coeff_listToPoly, getD_padTrunc]
    by_cases hd : d < L
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        Option.getD_none]
  have hdiv_step : ∀ {p : List E} {q : E[X]}, p.length ≤ L → π * q = listToPoly p →
      listToPoly (polyDivLin L α p) = q ∧ q.natDegree ≤ (listToPoly p).natDegree := by
    intro p q hplen hmul
    have hroot : (listToPoly p).eval α = 0 := by rw [← hmul]; simp [π]
    have hdiv := listToPoly_polyDivLin α hplen hroot
    have hq_eq : listToPoly (polyDivLin L α p) = q :=
      mul_left_cancel₀ hpi_ne (hdiv.trans hmul.symm)
    refine ⟨hq_eq, ?_⟩
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hnd : (π * q).natDegree = 1 + q.natDegree := by
        rw [Polynomial.natDegree_mul hpi_ne hq0, hpi_deg]
      rw [hmul] at hnd
      omega
  have hshape_out : TensorShape D L (tensorScaleAt D L r α tildeTL) :=
    tensorShape_tensorScaleAt D L r α tildeTL
  have hmain : ∀ i j k : Fin D,
      (T' i j k).natDegree ≤ dMax + 1 ∧
      listToPoly ((((tensorScaleAt D L r α tildeTL).getD i.val []).getD j.val []).getD k.val []) =
        T' i j k := by
    intro i j k
    set p := ((tildeTL.getD i.val []).getD j.val []).getD k.val []
    have hp_len : p.length = L := hlen_p i j k
    have hp_poly : listToPoly p = tildeT i j k := htilde_eq i j k
    have hp_deg : (tildeT i j k).natDegree ≤ dMax := htilde_deg i j k
    have hget : (((tensorScaleAt D L r α tildeTL).getD i.val []).getD j.val []).getD k.val [] =
        if i.val < r ∧ j.val < r then
          if k.val < r then polyDivLin L α p else polyDivLin L α (polyDivLin L α p)
        else if i.val < r ∨ j.val < r then
          if k.val < r then padTrunc L p else polyDivLin L α p
        else
          if k.val < r then polyMulLinTrunc L α p else padTrunc L p := by
      simp only [tensorScaleAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, List.getElem?_range j.isLt, List.getElem?_range k.isLt,
        Option.map_some, Option.getD_some, p]
    rw [hget]
    have hr := hrel i j k
    by_cases hi : i.val < r <;> by_cases hj : j.val < r <;> by_cases hk : k.val < r <;>
      simp only [hi, hj, hk, and_self, and_false, false_and, or_self, or_false, or_true,
        ↓reduceIte, one_mul, mul_one] at hr ⊢
    · have h1 : π * T' i j k = listToPoly p := by
        rw [hp_poly]; exact mul_left_cancel₀ hpi_ne (by linear_combination hr)
      obtain ⟨heq, hdeg⟩ := hdiv_step hp_len.le h1
      exact ⟨by rw [hp_poly] at hdeg; omega, heq⟩
    · have h1 : π * (π * T' i j k) = listToPoly p := by
        rw [hp_poly]; linear_combination hr
      obtain ⟨hq1_eq, hq1_deg⟩ := hdiv_step hp_len.le h1
      have h2 : π * T' i j k = listToPoly (polyDivLin L α p) := hq1_eq.symm
      obtain ⟨hq2_eq, hq2_deg⟩ := hdiv_step (length_polyDivLin L α p).le h2
      rw [hq1_eq] at hq2_deg
      rw [hp_poly] at hq1_deg
      exact ⟨by omega, hq2_eq⟩
    · have hT' : T' i j k = tildeT i j k := mul_left_cancel₀ hpi_ne hr
      rw [hpad_eq hp_len, hp_poly, hT']; exact ⟨by omega, rfl⟩
    · have h1 : π * T' i j k = listToPoly p := by rw [hp_poly]; exact hr
      obtain ⟨heq, hdeg⟩ := hdiv_step hp_len.le h1
      exact ⟨by rw [hp_poly] at hdeg; omega, heq⟩
    · have hT' : T' i j k = tildeT i j k := mul_left_cancel₀ hpi_ne hr
      rw [hpad_eq hp_len, hp_poly, hT']; exact ⟨by omega, rfl⟩
    · have h1 : π * T' i j k = listToPoly p := by rw [hp_poly]; exact hr
      obtain ⟨heq, hdeg⟩ := hdiv_step hp_len.le h1
      exact ⟨by rw [hp_poly] at hdeg; omega, heq⟩
    · have hdeg_mul : (π * listToPoly p).natDegree ≤ dMax + 1 := by
        rw [hp_poly]
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [hpi_deg]; omega
      have hmul_eq : listToPoly (polyMulLinTrunc L α p) = π * listToPoly p :=
        listToPoly_polyMulLinTrunc α fun d hd =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (lt_of_le_of_lt hdeg_mul hL) hd)
      rw [hmul_eq, hp_poly, ← hr]
      exact ⟨by rw [hr, ← hp_poly]; exact hdeg_mul, rfl⟩
    · rw [hpad_eq hp_len, hp_poly, hr]; exact ⟨by omega, rfl⟩
  exact ⟨hshape_out, fun i j k => (hmain i j k).1, fun i j k => (hmain i j k).2⟩

/-- Degree bound for `discPoly T`: if every entry of `T` has degree `≤ dMax`, then
`(discPoly T).natDegree ≤ 2 * D * dMax`. -/
public theorem natDegree_discPoly_le {E : Type*} [Field E] {D dMax : ℕ}
    {T : Fin D → Fin D → Fin D → E[X]}
    (hdeg : ∀ i j k : Fin D, (T i j k).natDegree ≤ dMax) :
    (discPoly T).natDegree ≤ 2 * D * dMax := by
  have htr : ∀ i : Fin D, (tracePoly T i).natDegree ≤ dMax := fun i => by
    rw [tracePoly_eq_sum]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; exact ⟨Nat.zero_le _, fun k _ => hdeg i k k⟩
  have hgram : ∀ i j : Fin D, (gramPoly T i j).natDegree ≤ 2 * dMax := fun i j => by
    rw [gramPoly_eq_sum]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun k _ => Polynomial.natDegree_mul_le.trans (by
      have h1 := hdeg i j k; have h2 := htr k; omega)⟩
  rw [discPoly_eq_det, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  simp only [Function.comp_apply, Units.smul_def, zsmul_eq_mul]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin D, (gramPoly T (σ i) i).natDegree
      ≤ ∑ _i : Fin D, (2 * dMax) := Finset.sum_le_sum fun i _ => hgram (σ i) i
    _ = 2 * D * dMax := by simp; ring

end TensorUpdate

end PaperLib.RingTheory
