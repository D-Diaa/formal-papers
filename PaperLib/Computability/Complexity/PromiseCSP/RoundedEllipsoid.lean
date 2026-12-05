module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import PaperLib.Computability.Complexity.PromiseCSP.EllipsoidStep
import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Fixed-Precision Rounded Ellipsoid Method

This module formalizes the fixed-precision dyadic rounded central-cut ellipsoid algorithm
(Khachiyan 1979; Grötschel, Lovász, and Schrijver 1988, Section 3.2) under standard Lean axioms.
Given a dimension $n \ge 1$, a unary precision parameter $L \ge 1$, and an integer linear
inequality system $A x \le b$ defining a polyhedron $P \subseteq \mathbb{R}^n$ contained in the
Euclidean ball $B(0, 2^L)$, the algorithm maintains a dyadic center $c_t \in 2^{-p} \mathbb{Z}^n$
and a symmetric positive definite dyadic shape matrix $E_t \in 2^{-p} \mathbb{Z}^{n \times n}$,
inflating each exact central-cut shape matrix by $(1 + \xi)$ with $\xi = (16 (n + 1)^2)^{-1}$ and
a small diagonal shift $n 2^{-p} I$ so that Loewner containment $P \subseteq \mathcal{E}(E_t, c_t)$
and exponential determinant contraction $\det E_t \le e^{-t / (2(n+1))} 2^{2 n L}$ persist across
all $T = 8 n (n + 1) L$ iterations. It executes in deterministic polynomial time on a multi-tape
Turing machine when $n$ and $L$ are given in unary and $A, b$ in signed binary:

* if it returns `true`, then $P$ is nonempty (soundness is unconditional);
* if $P$ contains a closed Euclidean ball of radius $2^{-L}$ and lies inside $B(0, 2^L)$, then it
  returns `true` (completeness by Lebesgue volume comparison).

## Main definitions

* `PaperLib.Computability.Complexity.intPolyhedron`: the real polyhedron
  $\{x \in \mathbb{R}^n \mid \forall i < m,\; \sum_{j < n} A_{i,j} x_j \le b_i\}$.
* `PaperLib.Computability.Complexity.decideRoundedEllipsoid`: executable fixed-precision dyadic
  ellipsoid decision procedure.
* `PaperLib.Computability.Complexity.encEllipsoidInput`: multi-tape Turing machine input encoding
  (unary $n, L$, signed-binary $A, b$).

## Main results

* `PaperLib.Computability.Complexity.decideRoundedEllipsoid_sound`: if
  `decideRoundedEllipsoid n L rows rhs = true`, then `(intPolyhedron n rows rhs).Nonempty`.
* `PaperLib.Computability.Complexity.decideRoundedEllipsoid_complete`: if $n, L \ge 1$ and
  `intPolyhedron n rows rhs` lies in $B(0, 2^L)$ and contains a ball $B(z, 2^{-L})$, then
  `decideRoundedEllipsoid n L rows rhs = true`.
* `PaperLib.Computability.Complexity.computableInPolyTime_decideRoundedEllipsoid`:
  `decideRoundedEllipsoid` is computable in deterministic polynomial time.

## References

* L. G. Khachiyan, *A polynomial algorithm in linear programming*, Dokl. Akad. Nauk SSSR
  **244** (1979), 1093–1096 (Soviet Math. Dokl. **20**, 191–194).
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Algorithms and Combinatorics **2**, Springer, 1988, ISBN 978-3-540-13624-8.
-/

public section

namespace PaperLib.Computability.Complexity

open Matrix MeasureTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open PaperLib.Computability.Complexity.PromiseCSP

/-! ### Real polyhedron and executable fixed-precision dyadic ellipsoid algorithm -/

/-- The real polyhedron in $\mathbb{R}^n$ defined by integer row lists `rows` and right-hand side
`rhs`: $\{x : \mathrm{Fin}\,n \to \mathbb{R} \mid \forall i < m,\; \sum_j A_{i,j} x_j \le b_i\}$. -/
@[expose] def intPolyhedron (n : ℕ) (rows : List (List ℤ)) (rhs : List ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i < rows.length,
    ∑ j : Fin n, (((rows.getD i []).getD j.val 0 : ℤ) : ℝ) * x j ≤ ((rhs.getD i 0 : ℤ) : ℝ)}

/-- Number of ellipsoid iterations $T = 8 n (n + 1) L$. -/
private def ellSteps (n L : ℕ) : ℕ := 8 * n * (n + 1) * L

/-- Inverse inflation denominator $K = 16 (n + 1)^2$, so $\xi = 1 / K$. -/
private def ellScale (n : ℕ) : ℕ := 16 * (n + 1) ^ 2

/-- Fixed dyadic fractional precision $p = 8 T$. -/
private def ellPrec (n L : ℕ) : ℕ := 8 * ellSteps n L

/-- Binary magnitude cap exponent for dyadic center numerators. -/
private def ellCenterCap (n L : ℕ) : ℕ := ellPrec n L + L + 2 * ellSteps n L + 4

/-- Binary magnitude cap exponent for dyadic shape-matrix numerators. -/
private def ellShapeCap (n L : ℕ) : ℕ := ellPrec n L + 2 * L + 2 * ellSteps n L + 2

private def clampInt (cap z : ℤ) : ℤ :=
  if cap < z then cap else if z < -cap then -cap else z

private def intDot (n : ℕ) (u v : List ℤ) : ℤ :=
  ((List.range n).map fun j => u.getD j 0 * v.getD j 0).sum

private def violatedRows (n p : ℕ) (rows : List (List ℤ)) (rhs cInt : List ℤ) : List ℕ :=
  (List.range rows.length).filter fun i =>
    decide (rhs.getD i 0 * (2 : ℤ) ^ p < intDot n (rows.getD i []) cInt)

private def shapeRawEntry (n K : ℕ) (qInt : ℤ) (eInt : List (List ℤ)) (uInt : List ℤ)
    (i j : ℕ) : ℤ :=
  let eij := (eInt.getD i []).getD j 0
  if n ≤ 1 then
    (((K + 1 : ℕ) : ℤ) * eij) / (4 * (K : ℤ))
  else
    let num := ((K + 1 : ℕ) : ℤ) * ((n ^ 2 : ℕ) : ℤ) *
      (((n + 1 : ℕ) : ℤ) * qInt * eij - 2 * uInt.getD i 0 * uInt.getD j 0)
    let den := (K : ℤ) * ((n ^ 2 - 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * qInt
    num / den

private abbrev EllState := Bool × (List ℤ × List (List ℤ))

private def ellInit (n L : ℕ) : EllState :=
  let p := ellPrec n L
  let diagVal : ℤ := (2 : ℤ) ^ (p + 2 * L)
  (false,
    (List.replicate n (0 : ℤ),
      (List.range n).map fun i => (List.range n).map fun j => if i = j then diagVal else 0))

private def ellStep (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ) (st : EllState) : EllState :=
  if st.1 then st
  else
    let p := ellPrec n L
    let K := ellScale n
    let cInt := st.2.1
    let eInt := st.2.2
    let viol := violatedRows n p rows rhs cInt
    if viol.length = 0 then (true, (cInt, eInt))
    else
      let aInt := rows.getD (viol.getD 0 0) []
      let uInt := (List.range n).map fun i => intDot n (eInt.getD i []) aInt
      let qInt := intDot n aInt uInt
      if qInt ≤ 0 then st
      else
        let sNat : ℕ := (qInt.toNat * ((2 : ℤ) ^ p).toNat).sqrt
        if sNat = 0 then st
        else
          let capC : ℤ := (2 : ℤ) ^ ellCenterCap n L
          let capE : ℤ := (2 : ℤ) ^ ellShapeCap n L
          let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (sNat : ℤ)
          let cNew := (List.range n).map fun i =>
            clampInt capC (cInt.getD i 0 - (uInt.getD i 0 * (2 : ℤ) ^ p) / cDen)
          let eNew := (List.range n).map fun i =>
            (List.range n).map fun j =>
              clampInt capE
                (shapeRawEntry n K qInt eInt uInt i j + if i = j then (n : ℤ) else 0)
          (false, (cNew, eNew))

/-- Executable fixed-precision dyadic rounded ellipsoid decision procedure for
`intPolyhedron n rows rhs`, parameterized by dimension `n` and precision `L` (corresponding to
outer radius $R = 2^L$ and inner radius $r = 2^{-L}$). -/
def decideRoundedEllipsoid (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ) : Bool :=
  if n = 0 then
    (List.range rows.length).all fun i => decide (0 ≤ rhs.getD i 0)
  else
    ((List.range (ellSteps n L)).foldl
      (fun st _ => ellStep n L rows rhs st) (ellInit n L)).1

/-- Multi-tape Turing machine encoding of `(n, L, rows, rhs)`: dimensions `n` and precision `L` in
unary, constraint matrix `rows` and right-hand side `rhs` in signed binary. -/
abbrev encEllipsoidInput : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair (encList (encList encIntBin)) (encList encIntBin))

/-! ### Elementary list, division, and Loewner order lemmas -/

private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem clampInt_abs_le {cap : ℤ} (hcap : 0 ≤ cap) (z : ℤ) :
    |clampInt cap z| ≤ cap := by
  dsimp only [clampInt]
  split_ifs with h1 h2
  · rw [abs_of_nonneg hcap]
  · rw [abs_neg, abs_of_nonneg hcap]
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem clampInt_eq_self {cap z : ℤ} (hz : |z| ≤ cap) : clampInt cap z = z := by
  have ⟨h1, h2⟩ := abs_le.mp hz
  dsimp only [clampInt]; split_ifs <;> linarith

private theorem intDot_cast {n : ℕ} (u v : List ℤ) :
    (intDot n u v : ℝ) = ∑ j : Fin n, (u.getD j.val 0 : ℝ) * (v.getD j.val 0 : ℝ) := by
  dsimp only [intDot]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Int.cast_add, Int.cast_mul, ih, Fin.sum_univ_castSucc]; rfl

private theorem abs_ediv_sub_div_le_one (num : ℤ) {den : ℤ} (hden : 0 < den) :
    |((num / den : ℤ) : ℝ) - (num : ℝ) / (den : ℝ)| ≤ 1 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  have hdecomp : (num : ℝ) = (den : ℝ) * ((num / den : ℤ) : ℝ) + ((num % den : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod num den).symm
  have hr0 : (0 : ℝ) ≤ ((num % den : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg num hden.ne'
  have hr1 : ((num % den : ℤ) : ℝ) ≤ (den : ℝ) := by
    exact_mod_cast (Int.emod_lt_of_pos num hden).le
  have hdiff : (num : ℝ) / (den : ℝ) - ((num / den : ℤ) : ℝ) =
      ((num % den : ℤ) : ℝ) / (den : ℝ) := by
    field_simp [hdenR.ne']; linarith
  rw [abs_sub_comm, hdiff, abs_of_nonneg (div_nonneg hr0 hdenR.le)]
  exact (div_le_one hdenR).mpr hr1

private noncomputable def decodeVec (n p : ℕ) (cInt : List ℤ) : Fin n → ℝ :=
  fun j => (cInt.getD j.val 0 : ℝ) / (2 : ℝ) ^ p

private noncomputable def decodeMat (n p : ℕ) (eInt : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((eInt.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p

private theorem rowSatisfied_iff {n p : ℕ} (rows : List (List ℤ)) (rhs cInt : List ℤ) (i : ℕ) :
    rhs.getD i 0 * (2 : ℤ) ^ p < intDot n (rows.getD i []) cInt ↔
      (rhs.getD i 0 : ℝ) <
        ∑ j : Fin n, ((rows.getD i []).getD j.val 0 : ℝ) * decodeVec n p cInt j := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hcast : (rhs.getD i 0 * (2 : ℤ) ^ p < intDot n (rows.getD i []) cInt) ↔
      (rhs.getD i 0 : ℝ) * (2 : ℝ) ^ p < (intDot n (rows.getD i []) cInt : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hcast, intDot_cast]
  have hsum : (∑ j : Fin n, ((rows.getD i []).getD j.val 0 : ℝ) * decodeVec n p cInt j) *
      (2 : ℝ) ^ p =
      ∑ j : Fin n, ((rows.getD i []).getD j.val 0 : ℝ) * (cInt.getD j.val 0 : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [decodeVec]; field_simp [hp.ne']
  rw [← hsum]
  exact ⟨fun h => lt_of_mul_lt_mul_right h hp.le, fun h => mul_lt_mul_of_pos_right h hp⟩

/-! ### Exponential dominance helper bounds for rounding constants -/

private theorem rounding_center_budget {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    let K := ellScale n
    let T := ellSteps n L
    ((2 * (K : ℝ) * (1 + 2 * (K : ℝ)) * (8 * ((n : ℝ) + 1))) : ℝ) ≤ (2 : ℝ) ^ (14 * T) := by
  intro K T
  suffices hnat : 16 * K * (1 + 2 * K) * (n + 1) ≤ 2 ^ (14 * T) by
    have hcast : ((16 * K * (1 + 2 * K) * (n + 1) : ℕ) : ℝ) ≤ ((2 ^ (14 * T) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hcast; linarith
  set m := n + 1
  have hm2 : 2 ≤ m := by omega
  have h2m : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  have hK : K = 16 * m ^ 2 := rfl
  have h1 : 16 * K ≤ 2 ^ (8 + 2 * m) := by
    calc 16 * K = 2 ^ 8 * m ^ 2 := by rw [hK]; ring
      _ ≤ 2 ^ 8 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2m 2)
      _ = 2 ^ (8 + 2 * m) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h2 : 1 + 2 * K ≤ 2 ^ (6 + 2 * m) := by
    calc 1 + 2 * K ≤ 64 * m ^ 2 := by rw [hK]; nlinarith
      _ = 2 ^ 6 * m ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2m 2)
      _ = 2 ^ (6 + 2 * m) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hT : 8 * m ≤ T := by
    dsimp only [T, ellSteps]
    calc 8 * m = 8 * 1 * m * 1 := by ring
      _ ≤ 8 * n * m * L := Nat.mul_le_mul (Nat.mul_le_mul_right m (by omega)) hL
  calc 16 * K * (1 + 2 * K) * m
      ≤ 2 ^ (8 + 2 * m) * 2 ^ (6 + 2 * m) * 2 ^ m := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2m
    _ = 2 ^ (14 + 5 * m) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (14 * T) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem rounding_shape_budget {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    2 * (n : ℝ) * (ellScale n : ℝ) ≤ (2 : ℝ) ^ (6 * ellSteps n L) := by
  suffices hnat : 2 * n * ellScale n ≤ 2 ^ (6 * ellSteps n L) by exact_mod_cast hnat
  set m := n + 1
  have h2m : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  have hT : 8 * m ≤ ellSteps n L := by
    dsimp only [ellSteps]
    calc 8 * m = 8 * 1 * m * 1 := by ring
      _ ≤ 8 * n * m * L := Nat.mul_le_mul (Nat.mul_le_mul_right m (by omega)) hL
  calc 2 * n * ellScale n = 32 * n * m ^ 2 := by dsimp only [ellScale]; ring
    _ ≤ 2 ^ 5 * m * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.le_succ n))
    _ ≤ 2 ^ 5 * 2 ^ m * (2 ^ m) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2m) (Nat.pow_le_pow_left h2m 2)
    _ = 2 ^ (5 + 3 * m) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (6 * ellSteps n L) := Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Step invariant, soundness, and completeness -/

private def EllValid (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ) (t : ℕ)
    (st : EllState) : Prop :=
  if st.1 then
    (intPolyhedron n rows rhs).Nonempty
  else
    let p := ellPrec n L
    let R : ℝ := (2 : ℝ) ^ L
    let c := decodeVec n p st.2.1
    let E := decodeMat n p st.2.2
    (∀ i j, i < n → j < n → (st.2.2.getD i []).getD j 0 = (st.2.2.getD j []).getD i 0) ∧
      E.PosDef ∧
      intPolyhedron n rows rhs ⊆ ellipsoid E c ∧
      (∀ v : Fin n → ℝ, R ^ 2 * (4 : ℝ)⁻¹ ^ t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (E *ᵥ v)) ∧
      (∀ v : Fin n → ℝ, v ⬝ᵥ (E *ᵥ v) ≤ R ^ 2 * (4 : ℝ) ^ t * (v ⬝ᵥ v)) ∧
      E.det ≤ Real.exp (-(t : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n)

private theorem ellStep_sound {n L : ℕ} (rows : List (List ℤ)) (rhs : List ℤ) (st : EllState)
    (h : st.1 = true → (intPolyhedron n rows rhs).Nonempty)
    (h' : (ellStep n L rows rhs st).1 = true) :
    (intPolyhedron n rows rhs).Nonempty := by
  dsimp only [ellStep] at h'
  by_cases h1 : st.1 = true
  · exact h h1
  · have h1f : st.1 = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h'
    set viol := violatedRows n (ellPrec n L) rows rhs st.2.1
    by_cases hv : viol.length = 0
    · refine ⟨decodeVec n (ellPrec n L) st.2.1, fun i hi => ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : i ∈ viol := by
        simp only [viol, violatedRows, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hi, (rowSatisfied_iff rows rhs st.2.1 i).mpr hlt⟩
      have hpos : 0 < viol.length := List.length_pos_of_mem hmem
      omega
    · simp only [hv, ↓reduceIte] at h'
      split_ifs at h' <;> simp [h1f] at h'

/-- **Soundness of the rounded ellipsoid decision procedure**: whenever
`decideRoundedEllipsoid n L rows rhs = true`, the real polyhedron `intPolyhedron n rows rhs` is
nonempty. -/
theorem decideRoundedEllipsoid_sound (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ)
    (h : decideRoundedEllipsoid n L rows rhs = true) :
    (intPolyhedron n rows rhs).Nonempty := by
  dsimp only [decideRoundedEllipsoid] at h
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    refine ⟨0, fun i hi => ?_⟩
    have hr : (0 : ℝ) ≤ (rhs.getD i 0 : ℝ) := by exact_mod_cast h i hi
    simpa using hr
  · simp only [hn, ↓reduceIte] at h
    have hfold : ∀ (l : List ℕ) (st : EllState),
        (st.1 = true → (intPolyhedron n rows rhs).Nonempty) →
        (l.foldl (fun s _ => ellStep n L rows rhs s) st).1 = true →
        (intPolyhedron n rows rhs).Nonempty := by
      intro l
      induction l with
      | nil => intro st hs h1; exact hs h1
      | cons _ tl ih =>
        intro st hs h1
        exact ih _ (ellStep_sound rows rhs st hs) h1
    exact hfold _ (ellInit n L) (by simp [ellInit]) h

private theorem ellValid_init {n L : ℕ} (rows : List (List ℤ)) (rhs : List ℤ)
    (hball : intPolyhedron n rows rhs ⊆ {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ L) ^ 2}) :
    EllValid n L rows rhs 0 (ellInit n L) := by
  dsimp only [EllValid, ellInit]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set p := ellPrec n L
  set R : ℝ := (2 : ℝ) ^ L
  have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hR : R ≠ 0 := by positivity
  have hc0 : decodeVec n p (List.replicate n (0 : ℤ)) = 0 := by
    ext j; simp [decodeVec]
  have hE0 : decodeMat n p
      ((List.range n).map fun i =>
        (List.range n).map fun j => if i = j then (2 : ℤ) ^ (p + 2 * L) else 0) =
      (R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    change (((_ : List (List ℤ)).getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p =
      R ^ 2 * (if i = j then (1 : ℝ) else 0)
    rw [getD_map_range _ [] i.isLt, getD_map_range _ 0 j.isLt]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, R]
      have hcast : (((2 : ℤ) ^ (p + 2 * L) : ℤ) : ℝ) = (2 : ℝ) ^ p * ((2 : ℝ) ^ L) ^ 2 := by
        push_cast; rw [pow_add, mul_comm 2 L, pow_mul]
      rw [hcast, mul_div_cancel_left₀ _ hp.ne']
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]
  refine ⟨fun i j hi hj => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getD_map_range _ [] hi, getD_map_range _ 0 hj,
      getD_map_range _ [] hj, getD_map_range _ 0 hi]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
  · rw [hE0]; exact PosDef.sq_smul_one hR
  · rw [hE0, hc0, ellipsoid_sq_smul_one hR 0]
    intro x hx; simpa using hball hx
  · intro v; rw [hE0, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, pow_zero, mul_one]
  · intro v; rw [hE0, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, pow_zero, mul_one]
  · rw [hE0, det_smul, det_one, Fintype.card_fin, mul_one, ← pow_mul]
    simp

private theorem shapeRaw_entry_approx {n p K : ℕ} (hn : 1 ≤ n) (hK : 0 < K)
    {eInt : List (List ℤ)} {uInt : List ℤ} {qInt : ℤ} (hqInt : 0 < qInt)
    {a : Fin n → ℝ} (ha : a ≠ 0) (hE : (decodeMat n p eInt).PosDef)
    (hu : ∀ i : Fin n, (decodeMat n p eInt *ᵥ a) i = (uInt.getD i.val 0 : ℝ) / (2 : ℝ) ^ p)
    (hq : a ⬝ᵥ (decodeMat n p eInt *ᵥ a) = (qInt : ℝ) / (2 : ℝ) ^ p) (i j : Fin n) :
    |(shapeRawEntry n K qInt eInt uInt i.val j.val : ℝ) / (2 : ℝ) ^ p -
        (((1 + (K : ℝ)⁻¹) • centralCutShape (decodeMat n p eInt) a) i j)| ≤
      ((2 : ℝ) ^ p)⁻¹ := by
  set E := decodeMat n p eInt
  set Es := centralCutShape E a
  set ξ : ℝ := (K : ℝ)⁻¹
  set q : ℝ := a ⬝ᵥ (E *ᵥ a)
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hq_pos : 0 < q := by rw [hq]; exact div_pos (Int.cast_pos.mpr hqInt) hp_pos
  have h1x : 1 + ξ = ((K + 1 : ℕ) : ℝ) / (K : ℝ) := by
    dsimp only [ξ]; push_cast; field_simp [hK_pos.ne']
  change |(shapeRawEntry n K qInt eInt uInt i.val j.val : ℝ) / (2 : ℝ) ^ p -
    (1 + ξ) * Es i j| ≤ _
  dsimp only [shapeRawEntry]
  rcases (show n = 1 ∨ 2 ≤ n by omega) with hn1 | hn2
  · have hle1 : n ≤ 1 := by omega
    simp only [hle1, ↓reduceIte]
    have hEs1 : Es i j = (1 / 4 : ℝ) * E i j := by
      rw [show Es = (1 / 4 : ℝ) • E from centralCutShape_of_card_eq_one hE ha (by simp [hn1])]
      rfl
    have hden : (0 : ℤ) < 4 * (K : ℤ) := by omega
    have hEij : E i j = ((eInt.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p := rfl
    have htarget : (1 + ξ) * Es i j =
        ((((K + 1 : ℕ) : ℤ) * (eInt.getD i.val []).getD j.val 0 : ℤ) : ℝ) /
          ((4 * (K : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ p := by
      rw [hEs1, hEij, h1x]
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      field_simp [hK_pos.ne', hp_pos.ne']
    rw [htarget, ← sub_div, abs_div, abs_of_pos hp_pos, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_ediv_sub_div_le_one _ hden) hp_pos.le
  · have hnot1 : ¬ n ≤ 1 := by omega
    simp only [hnot1, ↓reduceIte]
    have hEs2 : Es i j = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
        (E i j - (2 / ((n : ℝ) + 1)) * ((√q)⁻¹ * (E *ᵥ a) i * ((√q)⁻¹ * (E *ᵥ a) j))) := by
      have h0 : Es = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
          (E - (2 / ((n : ℝ) + 1)) • vecMulVec (centralCutDir E a) (centralCutDir E a)) := by
        simpa only [Fintype.card_fin] using
          centralCutShape_of_two_le_card E a (by simpa using hn2)
      rw [h0]; rfl
    have hn2_ge4 : 4 ≤ n ^ 2 := by nlinarith
    have hden_pos : (0 : ℤ) <
        (K : ℤ) * ((n ^ 2 - 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * qInt :=
      mul_pos (mul_pos (mul_pos (Int.natCast_pos.mpr hK)
        (Int.natCast_pos.mpr (by omega : 0 < n ^ 2 - 1)))
        (Int.natCast_pos.mpr (Nat.succ_pos n))) hqInt
    have hdir : (√q)⁻¹ * (E *ᵥ a) i * ((√q)⁻¹ * (E *ᵥ a) j) = (E *ᵥ a) i * (E *ᵥ a) j / q := by
      have hsq : √q ^ 2 = q := Real.sq_sqrt hq_pos.le
      have hne : √q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp [hne, hq_pos.ne']; rw [hsq]; ring
    have hEij : E i j = ((eInt.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p := rfl
    have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hqIp : (qInt : ℝ) ≠ 0 := (Int.cast_pos.mpr hqInt).ne'
    have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have htarget : (1 + ξ) * Es i j =
        (((((K + 1 : ℕ) : ℤ) * ((n ^ 2 : ℕ) : ℤ) *
          (((n + 1 : ℕ) : ℤ) * qInt * (eInt.getD i.val []).getD j.val 0 -
            2 * uInt.getD i.val 0 * uInt.getD j.val 0)) : ℤ) : ℝ) /
          ((((K : ℤ) * ((n ^ 2 - 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * qInt) : ℤ) : ℝ) /
          (2 : ℝ) ^ p := by
      rw [hEs2, h1x, hdir, hu i, hu j, show q = (qInt : ℝ) / (2 : ℝ) ^ p from hq, hEij]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n ^ 2)]
      field_simp [hK_pos.ne', hn2pos.ne', hp_pos.ne', hqIp, hn1ne]
    rw [htarget, ← sub_div, abs_div, abs_of_pos hp_pos, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_ediv_sub_div_le_one _ hden_pos) hp_pos.le

private theorem rounded_center_containment {n L t : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ht : t < ellSteps n L) {E E' : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosDef) (hE' : E'.PosDef)
    {a c c' : Fin n → ℝ} (ha : a ≠ 0) {s : ℝ} (hs : 0 < s)
    (hrel_s : 0 ≤ √(a ⬝ᵥ (E *ᵥ a)) / s - 1 ∧
      √(a ⬝ᵥ (E *ᵥ a)) / s - 1 ≤ 2 * ((2 : ℝ) ^ (7 * ellSteps n L))⁻¹)
    (hc'_mid : ∀ i : Fin n,
      |c' i - (c i - (((n : ℝ) + 1) * s)⁻¹ * (E *ᵥ a) i)| ≤ ((2 : ℝ) ^ ellPrec n L)⁻¹)
    (hlo : ∀ v, ((2 : ℝ) ^ L) ^ 2 * (4 : ℝ)⁻¹ ^ t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (E *ᵥ v))
    (hlo_psd : (E' - (1 + (ellScale n : ℝ)⁻¹) • centralCutShape E a).PosSemidef)
    {x : Fin n → ℝ} (hxE : x ∈ ellipsoid E c) (hxH : a ⬝ᵥ x ≤ a ⬝ᵥ c) :
    x ∈ ellipsoid E' c' := by
  set T := ellSteps n L
  set p := ellPrec n L
  set K := ellScale n
  set ξ : ℝ := (K : ℝ)⁻¹
  set R : ℝ := (2 : ℝ) ^ L
  set Es := centralCutShape E a
  set cs := centralCutCenter E c a
  set q : ℝ := a ⬝ᵥ (E *ᵥ a)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by dsimp only [K, ellScale]; positivity)
  have hξ_pos : 0 < ξ := inv_pos.mpr hK_pos
  have hq_pos : 0 < q := by simpa [q] using hE.dotProduct_mulVec_pos ha
  have hEs : Es.PosDef := hE.centralCutShape ha
  have h1Es_pd : ((1 + ξ) • Es).PosDef := hEs.smul (by linarith)
  have hR_ge : (2 : ℝ) ≤ R :=
    (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hL)
  let cMid : Fin n → ℝ := fun i => c i - (((n : ℝ) + 1) * s)⁻¹ * (E *ᵥ a) i
  let δ₁ : Fin n → ℝ := cMid - cs
  let δ₂ : Fin n → ℝ := c' - cMid
  have hδ₁_eq : δ₁ = (-(((n : ℝ) + 1)⁻¹ * (√q / s - 1))) • centralCutDir E a := by
    ext i
    have hsq : √q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hn1p : (n : ℝ) + 1 ≠ 0 := by positivity
    change c i - (((n : ℝ) + 1) * s)⁻¹ * (E *ᵥ a) i -
        (c i - ((Fintype.card (Fin n) : ℝ) + 1)⁻¹ * ((√q)⁻¹ * (E *ᵥ a) i)) =
      -(((n : ℝ) + 1)⁻¹ * (√q / s - 1)) * ((√q)⁻¹ * (E *ᵥ a) i)
    rw [Fintype.card_fin]; field_simp [hsq, hs.ne', hn1p]; ring
  have hb_norm : centralCutDir E a ⬝ᵥ (Es⁻¹ *ᵥ centralCutDir E a) ≤ 4 := by
    have h1 := centralCutShape_inv_quad_le hE ha (centralCutDir E a)
    have h2 : centralCutDir E a ⬝ᵥ (E⁻¹ *ᵥ centralCutDir E a) = 1 := by
      simp only [centralCutDir, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det E).mp hE.isUnit),
        one_mulVec, dotProduct_comm (E *ᵥ a) a]
      change (√q)⁻¹ * ((√q)⁻¹ * q) = 1
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hq_pos.le, inv_mul_cancel₀ hq_pos.ne']
    linarith
  have hδ₁_quad : δ₁ ⬝ᵥ (Es⁻¹ *ᵥ δ₁) ≤ 4 * ((2 : ℝ) ^ (14 * T))⁻¹ := by
    rw [hδ₁_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have habs : |((n : ℝ) + 1)⁻¹ * (√q / s - 1)| ≤ ((2 : ℝ) ^ (7 * T))⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hrel_s.1)]
      exact (mul_le_mul (inv_anti₀ (by norm_num) hn2) hrel_s.2 hrel_s.1
        (by norm_num)).trans_eq (by ring)
    have hcoef : (-(((n : ℝ) + 1)⁻¹ * (√q / s - 1))) ^ 2 ≤ ((2 : ℝ) ^ (14 * T))⁻¹ := by
      rw [neg_sq, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq
        (by rw [inv_pow, ← pow_mul]; congr 2; ring)
    have hbnn : 0 ≤ centralCutDir E a ⬝ᵥ (Es⁻¹ *ᵥ centralCutDir E a) := by
      simpa using hEs.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hm := mul_le_mul hcoef hb_norm hbnn (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (14 * T))⁻¹)
    linarith
  have hδ₂_quad : δ₂ ⬝ᵥ (Es⁻¹ *ᵥ δ₂) ≤ 4 * (n : ℝ) * ((2 : ℝ) ^ (14 * T))⁻¹ := by
    have hnorm : δ₂ ⬝ᵥ δ₂ ≤ (n : ℝ) * ((2 : ℝ) ^ (2 * p))⁻¹ := by
      calc δ₂ ⬝ᵥ δ₂ = ∑ i : Fin n, |δ₂ i| ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _i : Fin n, (((2 : ℝ) ^ p)⁻¹) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hc'_mid i) 2
        _ = (n : ℝ) * ((2 : ℝ) ^ (2 * p))⁻¹ := by simp [inv_pow, ← pow_mul, mul_comm p 2]
    have hEinv_ub := inv_quad_le_of_quad_ge hE (by positivity) hlo δ₂
    have hinv_coef : (R ^ 2 * (4 : ℝ)⁻¹ ^ t)⁻¹ ≤ (2 : ℝ) ^ (2 * T) := by
      rw [mul_inv, inv_pow, inv_inv]
      have hR1 : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h4T : (4 : ℝ) ^ t ≤ (2 : ℝ) ^ (2 * T) :=
        (pow_le_pow_right₀ (by norm_num) ht.le).trans_eq (by rw [pow_mul]; norm_num)
      exact (mul_le_mul hR1 h4T (by positivity) zero_le_one).trans_eq (one_mul _)
    have hnn : 0 ≤ δ₂ ⬝ᵥ δ₂ := by
      simpa [dotProduct, ← sq] using
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (δ₂ j)
    calc δ₂ ⬝ᵥ (Es⁻¹ *ᵥ δ₂) ≤ 4 * (δ₂ ⬝ᵥ (E⁻¹ *ᵥ δ₂)) := centralCutShape_inv_quad_le hE ha δ₂
      _ ≤ 4 * ((2 : ℝ) ^ (2 * T) * (δ₂ ⬝ᵥ δ₂)) := by
          linarith [hEinv_ub, mul_le_mul_of_nonneg_right hinv_coef hnn]
      _ ≤ 4 * ((2 : ℝ) ^ (2 * T) * ((n : ℝ) * ((2 : ℝ) ^ (2 * p))⁻¹)) := by gcongr
      _ = 4 * (n : ℝ) * ((2 : ℝ) ^ (14 * T))⁻¹ := by
          have h2p : (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (14 * T) := by
            rw [← pow_add]; congr 1; dsimp only [p, ellPrec]; ring
          rw [h2p]; field_simp
  have hδ_quad : (cs - c') ⬝ᵥ (Es⁻¹ *ᵥ (cs - c')) ≤
      8 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (14 * T))⁻¹ := by
    have heq : cs - c' = -(δ₁ + δ₂) := by
      ext i; simp only [δ₁, δ₂, Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
    rw [heq, mulVec_neg, neg_dotProduct_neg]
    have hy := psd_quad_add_young hEs.inv.posSemidef δ₁ δ₂ one_pos
    rw [inv_one] at hy; linarith
  have hx_cs : x ∈ ellipsoid Es cs := ellipsoid_inter_halfspace_subset hE ha c ⟨hxE, hxH⟩
  rw [mem_ellipsoid] at hx_cs ⊢
  have hEs_val : (x - c') ⬝ᵥ (Es⁻¹ *ᵥ (x - c')) ≤ 1 + ξ := by
    rw [show x - c' = (x - cs) + (cs - c') by abel]
    have hy := psd_quad_add_young hEs.inv.posSemidef (x - cs) (cs - c')
      (by positivity : 0 < ξ / 2)
    rw [show 1 + (ξ / 2)⁻¹ = 1 + 2 * (K : ℝ) by dsimp only [ξ]; field_simp] at hy
    have herr : (1 + 2 * (K : ℝ)) * (8 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (14 * T))⁻¹) ≤ ξ / 2 := by
      have hbud := rounding_center_budget hn hL
      dsimp only [ξ]
      rw [← mul_assoc, ← div_eq_mul_inv, show (K : ℝ)⁻¹ / 2 = 1 / (2 * (K : ℝ)) by field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hx_cs (by positivity : 0 ≤ 1 + ξ / 2)
    have h2 := mul_le_mul_of_nonneg_left hδ_quad (by positivity : 0 ≤ 1 + 2 * (K : ℝ))
    linarith
  calc (x - c') ⬝ᵥ (E'⁻¹ *ᵥ (x - c'))
      ≤ (x - c') ⬝ᵥ (((1 + ξ) • Es)⁻¹ *ᵥ (x - c')) :=
        posDef_inv_quad_mono h1Es_pd hE' hlo_psd (x - c')
    _ = (1 + ξ)⁻¹ * ((x - c') ⬝ᵥ (Es⁻¹ *ᵥ (x - c'))) := by
        have := invertibleOfNonzero (by linarith : (1 + ξ) ≠ 0)
        rw [Matrix.inv_smul _ _ ((isUnit_iff_isUnit_det _).mp hEs.isUnit), invOf_eq_inv,
          smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ ≤ (1 + ξ)⁻¹ * (1 + ξ) := mul_le_mul_of_nonneg_left hEs_val (by positivity)
    _ = 1 := inv_mul_cancel₀ (by linarith)

private theorem ellValid_step {n L t : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (rows : List (List ℤ)) (rhs : List ℤ) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ intPolyhedron n rows rhs)
    (hball : intPolyhedron n rows rhs ⊆ {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ L) ^ 2})
    (ht : t < ellSteps n L) {st : EllState} (hinv : EllValid n L rows rhs t st) :
    EllValid n L rows rhs (t + 1) (ellStep n L rows rhs st) := by
  by_cases hst1 : st.1 = true
  · have hne : (intPolyhedron n rows rhs).Nonempty := ⟨x₀, hx₀⟩
    dsimp only [EllValid, ellStep]; simp [hst1, hne]
  have hst1f : st.1 = false := Bool.eq_false_iff.mpr hst1
  dsimp only [EllValid] at hinv
  simp only [hst1f, Bool.false_eq_true, ↓reduceIte] at hinv
  obtain ⟨hsym, hE, hsub, hlo, hhi, hdet⟩ := hinv
  set T := ellSteps n L
  set p := ellPrec n L
  set K := ellScale n
  set R : ℝ := (2 : ℝ) ^ L
  set cInt := st.2.1
  set eInt := st.2.2
  set c := decodeVec n p cInt
  set E := decodeMat n p eInt
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hK_nat : 0 < K := by dsimp only [K, ellScale]; positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_nat
  set ξ : ℝ := (K : ℝ)⁻¹
  have hξ_pos : 0 < ξ := inv_pos.mpr hK_pos
  set viol := violatedRows n p rows rhs cInt
  by_cases hviol : viol.length = 0
  · have hstep0 : ellStep n L rows rhs st = (true, (cInt, eInt)) := by
      simp only [ellStep, hst1f, Bool.false_eq_true, ↓reduceIte,
        show violatedRows n (ellPrec n L) rows rhs st.2.1 = viol from rfl, hviol]
      rfl
    rw [hstep0]; unfold EllValid; simp only [↓reduceIte]; exact ⟨x₀, hx₀⟩
  have hviol_pos : 0 < viol.length := Nat.pos_of_ne_zero hviol
  set i₀ := viol.getD 0 0
  have hi₀_mem : i₀ ∈ viol := by
    dsimp only [i₀]; rw [List.getD_eq_getElem _ _ hviol_pos]; exact List.getElem_mem hviol_pos
  simp only [viol, violatedRows, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi₀_mem
  obtain ⟨hi₀_lt, hi₀_viol⟩ := hi₀_mem
  set aInt := rows.getD i₀ []
  let a : Fin n → ℝ := fun j => (aInt.getD j.val 0 : ℝ)
  have hac_gt : (rhs.getD i₀ 0 : ℝ) < a ⬝ᵥ c := (rowSatisfied_iff rows rhs cInt i₀).mp hi₀_viol
  have hax_le : ∀ x ∈ intPolyhedron n rows rhs, a ⬝ᵥ x ≤ a ⬝ᵥ c := fun x hx =>
    (hx i₀ hi₀_lt).trans hac_gt.le
  have ha_ne : a ≠ 0 := fun ha0 => by
    have h2 : a ⬝ᵥ x₀ ≤ (rhs.getD i₀ 0 : ℝ) := hx₀ i₀ hi₀_lt
    have hz1 : a ⬝ᵥ x₀ = 0 := by rw [ha0, zero_dotProduct]
    have hz2 : a ⬝ᵥ c = 0 := by rw [ha0, zero_dotProduct]
    linarith
  have ha_norm : (1 : ℝ) ≤ a ⬝ᵥ a := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, aInt.getD j₀.val 0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact ha_ne (funext fun j => by dsimp only [a]; rw [hall j, Int.cast_zero]; rfl)
    have hr : (1 : ℝ) ≤ |a j₀| := by
      simpa only [a, ← Int.cast_abs, Int.cast_one] using
        (Int.cast_le (R := ℝ)).mpr (Int.one_le_abs hj₀)
    calc (1 : ℝ) ≤ a j₀ ^ 2 := by nlinarith [sq_abs (a j₀)]
      _ ≤ ∑ j : Fin n, a j ^ 2 := Finset.single_le_sum (f := fun j : Fin n => a j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
      _ = a ⬝ᵥ a := by simp [dotProduct, sq]
  set uInt := (List.range n).map fun i => intDot n (eInt.getD i []) aInt
  set qInt := intDot n aInt uInt
  have hu_eq : ∀ i : Fin n, (E *ᵥ a) i = (uInt.getD i.val 0 : ℝ) / (2 : ℝ) ^ p := fun i => by
    dsimp only [uInt]; rw [getD_map_range _ 0 i.isLt, intDot_cast, Finset.sum_div]
    simp only [mulVec, dotProduct, E, decodeMat, of_apply, a]
    exact Finset.sum_congr rfl fun j _ => by ring
  set q : ℝ := a ⬝ᵥ (E *ᵥ a)
  have hq_eq : q = (qInt : ℝ) / (2 : ℝ) ^ p := by
    dsimp only [qInt]; rw [intDot_cast, Finset.sum_div]
    simp only [q, dotProduct, a, hu_eq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR_ge : (2 : ℝ) ≤ R :=
    (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hL)
  have hq_ge : ((2 : ℝ) ^ (2 * T))⁻¹ ≤ q := by
    have h4t : ((2 : ℝ) ^ (2 * T))⁻¹ ≤ R ^ 2 * (4 : ℝ)⁻¹ ^ t := by
      have h1 : ((2 : ℝ) ^ (2 * T))⁻¹ = (4 : ℝ)⁻¹ ^ T := by rw [pow_mul, inv_pow]; norm_num
      have h2 : (4 : ℝ)⁻¹ ^ T ≤ (4 : ℝ)⁻¹ ^ t :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) ht.le
      rw [h1]; exact h2.trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
    exact h4t.trans ((le_mul_of_one_le_right (by positivity) ha_norm).trans (hlo a))
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  have hqInt_pos : 0 < qInt := by
    have h1 : (0 : ℝ) < (qInt : ℝ) := by
      rw [show (qInt : ℝ) = q * (2 : ℝ) ^ p by rw [hq_eq]; field_simp [hp_pos.ne']]
      positivity
    exact_mod_cast h1
  set sNat : ℕ := (qInt.toNat * ((2 : ℤ) ^ p).toNat).sqrt
  have hrad_cast : ((qInt.toNat * ((2 : ℤ) ^ p).toNat : ℕ) : ℝ) = q * ((2 : ℝ) ^ p) ^ 2 := by
    have hz : ((qInt.toNat * ((2 : ℤ) ^ p).toNat : ℕ) : ℤ) = qInt * (2 : ℤ) ^ p := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hqInt_pos.le, Int.toNat_of_nonneg (by positivity)]
    have h3 : ((qInt.toNat * ((2 : ℤ) ^ p).toNat : ℕ) : ℝ) = (qInt : ℝ) * (2 : ℝ) ^ p := by
      exact_mod_cast hz
    rw [h3, hq_eq]; field_simp [hp_pos.ne']
  set s : ℝ := (sNat : ℝ) / (2 : ℝ) ^ p
  have hs_le : s ≤ √q := by
    have hle : ((sNat * sNat : ℕ) : ℝ) ≤ q * ((2 : ℝ) ^ p) ^ 2 :=
      hrad_cast ▸ Nat.cast_le.mpr (Nat.sqrt_le _)
    rw [Nat.cast_mul] at hle
    exact Real.le_sqrt_of_sq_le
      (by dsimp only [s]; rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith)
  have hsqrt_lt : √q < s + ((2 : ℝ) ^ p)⁻¹ := by
    have hlt : q * ((2 : ℝ) ^ p) ^ 2 < (((sNat + 1) * (sNat + 1) : ℕ) : ℝ) :=
      hrad_cast ▸ Nat.cast_lt.mpr (Nat.lt_succ_sqrt _)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hlt
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    rw [show s + ((2 : ℝ) ^ p)⁻¹ = ((sNat : ℝ) + 1) / (2 : ℝ) ^ p by
      dsimp only [s, inv_eq_one_div]; ring, div_pow, lt_div_iff₀ (by positivity)]
    nlinarith
  have hsqrt_q_ge : ((2 : ℝ) ^ T)⁻¹ ≤ √q :=
    Real.le_sqrt_of_sq_le (by rwa [inv_pow, ← pow_mul, mul_comm T 2])
  have hs_ge_half : √q / 2 ≤ s := by
    have hT1 : 1 ≤ T := Nat.pos_of_ne_zero (by omega)
    have hple : T + 1 ≤ p := by dsimp only [p, ellPrec]; omega
    have h1 : ((2 : ℝ) ^ p)⁻¹ ≤ ((2 : ℝ) ^ (T + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hple)
    have h2 : ((2 : ℝ) ^ (T + 1))⁻¹ = ((2 : ℝ) ^ T)⁻¹ / 2 := by rw [pow_succ]; field_simp
    linarith
  have hs_pos : 0 < s := by linarith [Real.sqrt_pos.mpr hq_pos]
  have hsNat_ne : sNat ≠ 0 := fun h0 => by simp [s, h0] at hs_pos
  have hrel_s : 0 ≤ √q / s - 1 ∧ √q / s - 1 ≤ 2 * ((2 : ℝ) ^ (7 * T))⁻¹ := by
    refine ⟨by rw [sub_nonneg, one_le_div hs_pos]; exact hs_le, ?_⟩
    calc √q / s - 1 = (√q - s) / s := by field_simp [hs_pos.ne']
      _ ≤ ((2 : ℝ) ^ p)⁻¹ / s := div_le_div_of_nonneg_right (by linarith) hs_pos.le
      _ ≤ ((2 : ℝ) ^ p)⁻¹ / (((2 : ℝ) ^ T)⁻¹ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * ((2 : ℝ) ^ (7 * T))⁻¹ := by
          have hp8 : (2 : ℝ) ^ p = (2 : ℝ) ^ T * (2 : ℝ) ^ (7 * T) := by
            rw [← pow_add]; congr 1; dsimp only [p, ellPrec]; ring
          rw [hp8]; field_simp
  let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (sNat : ℤ)
  have hcDen_pos : 0 < cDen := mul_pos (Int.natCast_pos.mpr (Nat.succ_pos n))
    (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hsNat_ne))
  let cRawInt : List ℤ := (List.range n).map fun i =>
    cInt.getD i 0 - (uInt.getD i 0 * (2 : ℤ) ^ p) / cDen
  let eRawInt : List (List ℤ) := (List.range n).map fun i =>
    (List.range n).map fun j =>
      shapeRawEntry n K qInt eInt uInt i j + if i = j then (n : ℤ) else 0
  set c' := decodeVec n p cRawInt
  set E' := decodeMat n p eRawInt
  set Es := centralCutShape E a
  have hEs : Es.PosDef := hE.centralCutShape ha_ne
  have heRaw_sym : ∀ i j, i < n → j < n →
      (eRawInt.getD i []).getD j 0 = (eRawInt.getD j []).getD i 0 := fun i j hi hj => by
    dsimp only [eRawInt]
    rw [getD_map_range _ [] hi, getD_map_range _ 0 hj,
      getD_map_range _ [] hj, getD_map_range _ 0 hi]
    have hsr : shapeRawEntry n K qInt eInt uInt i j = shapeRawEntry n K qInt eInt uInt j i := by
      dsimp only [shapeRawEntry]
      have hmul : 2 * uInt.getD i 0 * uInt.getD j 0 = 2 * uInt.getD j 0 * uInt.getD i 0 := by ring
      rw [hsym i j hi hj, hmul]
    rw [hsr]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
  have hE'_sym : E'.IsSymm := by
    ext i j
    simp only [transpose_apply, E', decodeMat, of_apply, heRaw_sym j.val i.val j.isLt i.isLt]
  let Δ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (shapeRawEntry n K qInt eInt uInt i.val j.val : ℝ) / (2 : ℝ) ^ p - ((1 + ξ) • Es) i j
  have hΔ_bound : ∀ i j : Fin n, |Δ i j| ≤ ((2 : ℝ) ^ p)⁻¹ :=
    shapeRaw_entry_approx hn hK_nat hqInt_pos ha_ne hE hu_eq hq_eq
  have hE'_sub_eq : E' - (1 + ξ) • Es = Δ + ((n : ℝ) * ((2 : ℝ) ^ p)⁻¹) • 1 := by
    ext i j
    change ((eRawInt.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p - ((1 + ξ) • Es) i j =
      ((shapeRawEntry n K qInt eInt uInt i.val j.val : ℝ) / (2 : ℝ) ^ p - ((1 + ξ) • Es) i j) +
        ((n : ℝ) * ((2 : ℝ) ^ p)⁻¹) * (if i = j then 1 else 0)
    dsimp only [eRawInt]; rw [getD_map_range _ [] i.isLt, getD_map_range _ 0 j.isLt]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Int.cast_add, Int.cast_natCast, mul_one, div_eq_mul_inv]; ring
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hij, hne, ↓reduceIte, add_zero, mul_zero]
  have hEs_lo : ∀ v : Fin n → ℝ, R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Es *ᵥ v) :=
    fun v => (by rw [pow_succ]; ring :
      R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1) * (v ⬝ᵥ v) =
        (4 : ℝ)⁻¹ * (R ^ 2 * (4 : ℝ)⁻¹ ^ t * (v ⬝ᵥ v))).trans_le
      ((mul_le_mul_of_nonneg_left (hlo v) (by norm_num)).trans
        (centralCutShape_quad_bounds hE ha_ne v).1)
  have h2n_le : 2 * (n : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤ ξ * (R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1)) := by
    have h1 : ((2 : ℝ) ^ (2 * T))⁻¹ ≤ R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1) := by
      have ha1 : ((2 : ℝ) ^ (2 * T))⁻¹ = (4 : ℝ)⁻¹ ^ T := by rw [pow_mul, inv_pow]; norm_num
      have ha2 : (4 : ℝ)⁻¹ ^ T ≤ (4 : ℝ)⁻¹ ^ (t + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) ht
      rw [ha1]; exact ha2.trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
    have h2 : 2 * (n : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤ ξ * ((2 : ℝ) ^ (2 * T))⁻¹ := by
      have hbud := rounding_shape_budget hn hL
      have hp8 : (2 : ℝ) ^ p = (2 : ℝ) ^ (6 * T) * (2 : ℝ) ^ (2 * T) := by
        rw [← pow_add]; congr 1; dsimp only [p, ellPrec]; ring
      have h2nK : 2 * (n : ℝ) * ((2 : ℝ) ^ (6 * T))⁻¹ ≤ ξ := by
        dsimp only [ξ]; rw [← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) hK_pos]; linarith
      rw [hp8, mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2nK (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hξ_pos.le)
  have hshift_quad : ∀ v : Fin n → ℝ,
      0 ≤ v ⬝ᵥ ((E' - (1 + ξ) • Es) *ᵥ v) ∧
        v ⬝ᵥ ((E' - (1 + ξ) • Es) *ᵥ v) ≤ ξ * (v ⬝ᵥ (Es *ᵥ v)) := fun v => by
    have hqΔ := abs_le.mp (entry_perturbation_quad Δ hΔ_bound v)
    have hqeq : v ⬝ᵥ ((E' - (1 + ξ) • Es) *ᵥ v) =
        v ⬝ᵥ (Δ *ᵥ v) + (n : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v) := by
      rw [hE'_sub_eq, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have hvnn : 0 ≤ v ⬝ᵥ v := by
      simpa [dotProduct, ← sq] using
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j)
    refine ⟨by linarith [hqΔ.1], ?_⟩
    have hm := mul_le_mul_of_nonneg_right h2n_le hvnn
    have hm2 := mul_le_mul_of_nonneg_left (hEs_lo v) hξ_pos.le
    linarith [hqΔ.2]
  have h1Es_pd : ((1 + ξ) • Es).PosDef := hEs.smul (by linarith)
  have h2Es_pd : ((1 + 2 * ξ) • Es).PosDef := hEs.smul (by linarith)
  have hlo_psd : (E' - (1 + ξ) • Es).PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hE'_sym.sub h1Es_pd.isHermitian.isSymm, fun v => by simpa using (hshift_quad v).1⟩
  have hE'_pd : E'.PosDef := posDef_iff_dotProduct_mulVec.mpr ⟨hE'_sym, fun v hv => by
    have h1 := h1Es_pd.dotProduct_mulVec_pos hv; have h2 := (hshift_quad v).1
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at h1 h2 ⊢; linarith⟩
  have hhi_psd : ((1 + 2 * ξ) • Es - E').PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨h2Es_pd.isHermitian.isSymm.sub hE'_sym, fun v => by
      have h2 := (hshift_quad v).2; simp only [star_trivial, sub_mulVec, smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2 ⊢; linarith⟩
  have hE'_lo : ∀ v, R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (E' *ᵥ v) := fun v => by
    have h1 := (hshift_quad v).1
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
    have hEs_nn : 0 ≤ v ⬝ᵥ (Es *ᵥ v) := by simpa using hEs.posSemidef.dotProduct_mulVec_nonneg v
    linarith [hEs_lo v, mul_nonneg hξ_pos.le hEs_nn]
  have hE'_hi : ∀ v, v ⬝ᵥ (E' *ᵥ v) ≤ R ^ 2 * (4 : ℝ) ^ (t + 1) * (v ⬝ᵥ v) := fun v => by
    have h1 := (hshift_quad v).2
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
    have hEs_ub := (centralCutShape_quad_bounds hE ha_ne v).2
    have hξ_small : ξ ≤ 1 / 64 := by
      dsimp only [ξ]; rw [inv_le_iff_one_le_mul₀ hK_pos]
      have hr : (64 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by dsimp only [K, ellScale]; nlinarith)
      linarith
    have hEs_nn : 0 ≤ v ⬝ᵥ (Es *ᵥ v) := by simpa using hEs.posSemidef.dotProduct_mulVec_nonneg v
    have hEnn : 0 ≤ v ⬝ᵥ (E *ᵥ v) := by simpa using hE.posSemidef.dotProduct_mulVec_nonneg v
    have hstep_ub : v ⬝ᵥ (E' *ᵥ v) ≤ 4 * (v ⬝ᵥ (E *ᵥ v)) := by
      have hm := mul_le_mul (by linarith : 1 + 2 * ξ ≤ 33 / 32) hEs_ub hEs_nn (by norm_num)
      linarith
    linarith [hhi v, show 4 * (R ^ 2 * (4 : ℝ) ^ t * (v ⬝ᵥ v)) =
      R ^ 2 * (4 : ℝ) ^ (t + 1) * (v ⬝ᵥ v) by rw [pow_succ]; ring]
  have hE'_det : E'.det ≤ Real.exp (-((t + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n) := by
    have hd1 : E'.det ≤ (1 + 2 * ξ) ^ n * Es.det := by
      simpa [det_smul, Fintype.card_fin] using posDef_det_le hE'_pd h2Es_pd hhi_psd
    have h12_exp : (1 + 2 * ξ) ^ n ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) := by
      have hpow : (1 + 2 * ξ) ^ n ≤ Real.exp ((n : ℝ) * (2 * ξ)) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * ξ)]) n
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      have hKeq : (K : ℝ) = 16 * ((n : ℝ) + 1) ^ 2 := by dsimp only [K, ellScale]; push_cast; ring
      dsimp only [ξ]; rw [hKeq,
        show (n : ℝ) * (2 * (16 * ((n : ℝ) + 1) ^ 2)⁻¹) =
          (2 * (n : ℝ)) / (16 * ((n : ℝ) + 1) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hd2 := det_centralCutShape_le hE ha_ne
    calc E'.det ≤ (1 + 2 * ξ) ^ n * Es.det := hd1
      _ ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) * (Real.exp (-1 / ((n : ℝ) + 1)) * E.det) :=
          mul_le_mul h12_exp hd2 hEs.det_pos.le (Real.exp_pos _).le
      _ ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) *
            (Real.exp (-1 / ((n : ℝ) + 1)) *
              (Real.exp (-(t : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-((t + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; push_cast
          have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1ne]; ring
  have hc'_mid : ∀ i : Fin n,
      |c' i - (c i - (((n : ℝ) + 1) * s)⁻¹ * (E *ᵥ a) i)| ≤ ((2 : ℝ) ^ p)⁻¹ := fun i => by
    dsimp only [c', c, decodeVec, cRawInt]
    rw [getD_map_range _ 0 i.isLt, hu_eq i]
    have hmid_eq : (((n : ℝ) + 1) * s)⁻¹ * ((uInt.getD i.val 0 : ℝ) / (2 : ℝ) ^ p) =
        (((uInt.getD i.val 0 * (2 : ℤ) ^ p : ℤ) : ℝ) / (cDen : ℝ)) / (2 : ℝ) ^ p := by
      have hcDp : (cDen : ℝ) ≠ 0 := (Int.cast_pos.mpr hcDen_pos).ne'
      have hcDeq : (cDen : ℝ) = ((n : ℝ) + 1) * (sNat : ℝ) := by dsimp only [cDen]; push_cast; rfl
      have hns : ((n : ℝ) + 1) * (sNat : ℝ) ≠ 0 := hcDeq ▸ hcDp
      dsimp only [s]; rw [hcDeq]; push_cast; field_simp [hp_pos.ne', hns]
    rw [hmid_eq, Int.cast_sub, sub_div, sub_sub_sub_cancel_left, ← sub_div, abs_div,
      abs_of_pos hp_pos, abs_sub_comm, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_ediv_sub_div_le_one _ hcDen_pos) hp_pos.le
  have hE'_sub : intPolyhedron n rows rhs ⊆ ellipsoid E' c' := fun x hx =>
    rounded_center_containment hn hL ht hE hE'_pd ha_ne hs_pos hrel_s hc'_mid hlo hlo_psd
      (hsub hx) (hax_le x hx)
  obtain ⟨hc_bd, hE_bd⟩ :=
    mat_center_entry_bounds hE'_pd (by positivity : 0 ≤ R) (hball hx₀) (hE'_sub hx₀) hE'_hi
  have hM_sq : R ^ 2 * (4 : ℝ) ^ (t + 1) = ((2 : ℝ) ^ (L + (t + 1))) ^ 2 := by
    simp only [R, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have hc_ub : R + √(R ^ 2 * (4 : ℝ) ^ (t + 1)) ≤ (2 : ℝ) ^ (L + (t + 1) + 1) := by
    have h1 := (congrArg Real.sqrt hM_sq).trans (Real.sqrt_sq (by positivity))
    have h2 : R ≤ (2 : ℝ) ^ (L + (t + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h1, pow_succ (2 : ℝ)]; linarith
  let capC : ℤ := (2 : ℤ) ^ ellCenterCap n L; let capE : ℤ := (2 : ℤ) ^ ellShapeCap n L
  have hcClamp : ((List.range n).map fun i =>
      clampInt capC (cInt.getD i 0 - (uInt.getD i 0 * (2 : ℤ) ^ p) / cDen)) = cRawInt := by
    refine List.map_congr_left fun i hi => clampInt_eq_self ?_
    have hilt : i < n := List.mem_range.mp hi; have hci := (hc_bd ⟨i, hilt⟩).trans hc_ub
    dsimp only [c', decodeVec, cRawInt] at hci
    rw [getD_map_range _ 0 hilt, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos, ← pow_add] at hci
    exact_mod_cast hci.trans (pow_le_pow_right₀ (n := ellCenterCap n L)
      (by norm_num) (by dsimp only [ellCenterCap]; omega))
  have heClamp : ((List.range n).map fun i => (List.range n).map fun j =>
      clampInt capE (shapeRawEntry n K qInt eInt uInt i j + if i = j then (n : ℤ) else 0)) =
      eRawInt := by
    refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => clampInt_eq_self ?_
    have hilt : i < n := List.mem_range.mp hi; have hjlt : j < n := List.mem_range.mp hj
    have heij := (hE_bd ⟨i, hilt⟩ ⟨j, hjlt⟩).trans_eq (show _ = (2 : ℝ) ^ (2 * L + 2 * (t + 1))
      by rw [hM_sq, ← pow_mul]; congr 1; ring)
    dsimp only [E', decodeMat, eRawInt, of_apply] at heij
    rw [getD_map_range _ [] hilt, getD_map_range _ 0 hjlt, abs_div, abs_of_pos hp_pos,
      div_le_iff₀ hp_pos, ← pow_add] at heij
    exact_mod_cast heij.trans (pow_le_pow_right₀ (n := ellShapeCap n L)
      (by norm_num) (by dsimp only [ellShapeCap]; omega))
  have hstep_eq : ellStep n L rows rhs st = (false, (cRawInt, eRawInt)) := by
    have hq_not_le : ¬ qInt ≤ 0 := not_le.mpr hqInt_pos
    simp only [ellStep, hst1f, Bool.false_eq_true, ↓reduceIte,
      show violatedRows n (ellPrec n L) rows rhs st.2.1 = viol from rfl, hviol,
      show intDot n (rows.getD (viol.getD 0 0) [])
        ((List.range n).map fun i => intDot n (st.2.2.getD i []) (rows.getD (viol.getD 0 0) [])) =
        qInt from rfl, hq_not_le,
      show (qInt.toNat * ((2 : ℤ) ^ ellPrec n L).toNat).sqrt = sNat from rfl, hsNat_ne]
    exact Prod.ext rfl (Prod.ext hcClamp heClamp)
  rw [hstep_eq]
  dsimp only [EllValid]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨heRaw_sym, hE'_pd, hE'_sub, hE'_lo, hE'_hi, hE'_det⟩

/-- **Completeness of the rounded ellipsoid decision procedure**: if $n \ge 1$, $L \ge 1$, and
`intPolyhedron n rows rhs` is contained in $B(0, 2^L)$ and contains a closed Euclidean ball
$B(z, 2^{-L})$, then `decideRoundedEllipsoid n L rows rhs = true`. -/
theorem decideRoundedEllipsoid_complete {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (rows : List (List ℤ)) (rhs : List ℤ)
    (houter : intPolyhedron n rows rhs ⊆ {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ L) ^ 2})
    {z : Fin n → ℝ}
    (hinner : {x : Fin n → ℝ | (x - z) ⬝ᵥ (x - z) ≤ (((2 : ℝ) ^ L)⁻¹) ^ 2} ⊆
      intPolyhedron n rows rhs) :
    decideRoundedEllipsoid n L rows rhs = true := by
  have hz : z ∈ intPolyhedron n rows rhs := hinner (by simp)
  have hne0 : n ≠ 0 := by omega
  dsimp only [decideRoundedEllipsoid]
  simp only [hne0, ↓reduceIte]
  set T := ellSteps n L
  have hfold : ∀ k ≤ T,
      EllValid n L rows rhs k
        ((List.range k).foldl (fun st _ => ellStep n L rows rhs st) (ellInit n L)) := by
    intro k hk
    induction k with
    | zero => exact ellValid_init rows rhs houter
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ellValid_step hn hL rows rhs hz houter (by omega) (ih (by omega))
  set stT := (List.range T).foldl (fun st _ => ellStep n L rows rhs st) (ellInit n L)
  have hT := hfold T le_rfl
  by_cases h1 : stT.1 = true
  · exact h1
  exfalso
  have h1f : stT.1 = false := Bool.eq_false_iff.mpr h1
  unfold EllValid at hT
  have hT' : stT.1 = false := h1f
  rw [hT'] at hT
  simp only [Bool.false_eq_true, ↓reduceIte] at hT
  obtain ⟨_, hE, hsub, _, _, hdet⟩ := hT
  set R : ℝ := (2 : ℝ) ^ L
  set r : ℝ := R⁻¹
  have hr_pos : 0 < r := by positivity
  have hball_sub : ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) z ⊆
      ellipsoid (decodeMat n (ellPrec n L) stT.2.2) (decodeVec n (ellPrec n L) stT.2.1) := by
    rw [ellipsoid_sq_smul_one hr_pos.ne' z]
    exact hinner.trans hsub
  have hvol : volume (ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) z) ≤
      volume (ellipsoid (decodeMat n (ellPrec n L) stT.2.2)
        (decodeVec n (ellPrec n L) stT.2.1)) := measure_mono hball_sub
  rw [volume_ellipsoid_sq_smul_one hr_pos z, volume_ellipsoid hE, Fintype.card_fin] at hvol
  have hofR := (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
    volume_ellipsoid_one_zero_lt_top.ne).mp hvol
  have hr_le : r ^ n ≤ √(decodeMat n (ellPrec n L) stT.2.2).det :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hofR
  have hr2_le : r ^ (2 * n) ≤ (decodeMat n (ellPrec n L) stT.2.2).det := by
    have hsq := mul_le_mul hr_le hr_le (by positivity) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt hE.det_pos.le, ← pow_add, ← two_mul] at hsq
  have hexp_eq : -(T : ℝ) / (2 * ((n : ℝ) + 1)) = -((4 * n * L : ℕ) : ℝ) := by
    dsimp only [T, ellSteps]; push_cast
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [hexp_eq] at hdet
  have hlt : Real.exp (-((4 * n * L : ℕ) : ℝ)) * R ^ (2 * n) < r ^ (2 * n) := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hpow : (2 : ℝ) ^ (4 * n * L) < Real.exp ((4 * n * L : ℕ) : ℝ) := by
      have hexp1 : Real.exp ((4 * n * L : ℕ) : ℝ) = Real.exp 1 ^ (4 * n * L) := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexp1]
      have hne : 4 * n * L ≠ 0 := Nat.pos_iff_ne_zero.mp (by positivity)
      exact pow_lt_pow_left₀ h2e (by norm_num) hne
    have hRpow : R ^ (2 * n) * R ^ (2 * n) = (2 : ℝ) ^ (4 * n * L) := by
      dsimp only [R]; rw [← pow_add, ← pow_mul]; congr 1; ring
    have hrpow : r ^ (2 * n) = 1 / R ^ (2 * n) := by dsimp only [r]; rw [inv_pow, inv_eq_one_div]
    rw [hrpow, Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (by positivity), mul_assoc, hRpow,
      one_div_mul_eq_div, div_lt_iff₀ (Real.exp_pos _), one_mul]
    exact hpow
  linarith

/-! ### Polynomial-time computability on multi-tape Turing machines -/

private abbrev encEllState : EllState ↪ List Bool :=
  encPair encBool (encPair (encList encIntBin) (encList (encList encIntBin)))

private def EllStateBounded (n L : ℕ) (st : EllState) : Prop :=
  st.2.1.length ≤ n ∧
    (∀ z ∈ st.2.1, |z| ≤ (2 : ℤ) ^ ellCenterCap n L) ∧
    st.2.2.length ≤ n ∧
    ∀ row ∈ st.2.2, row.length ≤ n ∧ ∀ z ∈ row, |z| ≤ (2 : ℤ) ^ ellShapeCap n L

private theorem ellStateBounded_init (n L : ℕ) : EllStateBounded n L (ellInit n L) := by
  dsimp only [EllStateBounded, ellInit]
  refine ⟨by simp, fun z hz => ?_, by simp, fun row hrow => ?_⟩
  · rw [List.eq_of_mem_replicate hz, abs_zero]; positivity
  · simp only [List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨i, _, rfl⟩
    refine ⟨by simp, fun z hz => ?_⟩
    simp only [List.mem_map, List.mem_range] at hz
    rcases hz with ⟨j, _, rfl⟩
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp only [ellShapeCap]; omega)
    · rw [abs_zero]; positivity

private theorem ellStateBounded_step (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ)
    {st : EllState} (h : EllStateBounded n L st) :
    EllStateBounded n L (ellStep n L rows rhs st) := by
  dsimp only [ellStep]
  split_ifs
  · exact h
  · exact h
  · exact h
  · exact h
  · refine ⟨by simp, fun z hz => ?_, by simp, fun row hrow => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hz
      rcases hz with ⟨_, _, rfl⟩
      exact clampInt_abs_le (by positivity) _
    · simp only [List.mem_map, List.mem_range] at hrow
      rcases hrow with ⟨_, _, rfl⟩
      refine ⟨by simp, fun z hz => ?_⟩
      simp only [List.mem_map, List.mem_range] at hz
      rcases hz with ⟨_, _, rfl⟩
      exact clampInt_abs_le (by positivity) _

private theorem encIntBin_len_le_of_abs {z : ℤ} {E : ℕ} (hz : |z| ≤ (2 : ℤ) ^ E) :
    (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have hna : z.natAbs ≤ 2 ^ E := by
    have : (z.natAbs : ℤ) ≤ ((2 ^ E : ℕ) : ℤ) := by rwa [Int.natCast_natAbs]
    exact Int.ofNat_le.mp this
  have hs : z.natAbs.size ≤ E + 1 :=
    Nat.size_le.mpr (hna.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  omega

private theorem encEllState_len_le {n L : ℕ} {st : EllState} (h : EllStateBounded n L st) :
    (encEllState st).length ≤
      2 * (n * (2 * ellCenterCap n L + 6) + n * (2 * (n * (2 * ellShapeCap n L + 6)) + 6) + 8) := by
  obtain ⟨hcl, hcb, hel, heb⟩ := h
  have hc_len : (encList encIntBin st.2.1).length ≤ n * (2 * ellCenterCap n L + 6) + 2 := by
    have h1 := length_encList_le encIntBin st.2.1 (b := ellCenterCap n L + 2)
      fun z hz => encIntBin_len_le_of_abs (hcb z hz)
    have h2 : st.2.1.length * (2 * (ellCenterCap n L + 2) + 1) ≤
        n * (2 * ellCenterCap n L + 6) :=
      Nat.mul_le_mul hcl (by omega)
    omega
  have he_len : (encList (encList encIntBin) st.2.2).length ≤
      n * (2 * (n * (2 * ellShapeCap n L + 6)) + 6) + 2 := by
    have h1 := length_encList_le (encList encIntBin) st.2.2
      (b := n * (2 * ellShapeCap n L + 6) + 2) fun row hrow => by
        obtain ⟨hrl, hrb⟩ := heb row hrow
        have hr1 := length_encList_le encIntBin row (b := ellShapeCap n L + 2)
          fun z hz => encIntBin_len_le_of_abs (hrb z hz)
        have hr2 : row.length * (2 * (ellShapeCap n L + 2) + 1) ≤
            n * (2 * ellShapeCap n L + 6) := Nat.mul_le_mul hrl (by omega)
        omega
    have h2 : st.2.2.length * (2 * (n * (2 * ellShapeCap n L + 6) + 2) + 1) ≤
        n * (2 * (n * (2 * ellShapeCap n L + 6)) + 6) := Nat.mul_le_mul hel (by omega)
    omega
  have hb_len : (encBool st.1).length ≤ 1 := by cases st.1 <;> decide
  rw [length_encPair, length_encPair]
  omega

private theorem encEllipsoidInput_nL_le (inp : (ℕ × ℕ) × (List (List ℤ) × List ℤ)) :
    inp.1.1 ≤ (encEllipsoidInput inp).length ∧ inp.1.2 ≤ (encEllipsoidInput inp).length := by
  have hp1 := length_le_encPair_left (encPair encUnary encUnary)
    (encPair (encList (encList encIntBin)) (encList encIntBin)) inp
  have hn := (length_le_encPair_left encUnary encUnary inp.1).trans hp1
  have hL := (length_le_encPair_right encUnary encUnary inp.1).trans hp1
  exact ⟨by simpa [encUnary_apply] using hn, by simpa [encUnary_apply] using hL⟩

section PolyTime

attribute [local irreducible] encIntBin encNat encBool encUnary encList encPair

private theorem unary_eq_poly {α : Type} {E : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f E encUnary) (hg : ComputableInPolyTime g E encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) E encBool := by
  have h := bool_and.comp ((unary_le' hf hg).prod (unary_le' hg hf))
  convert h using 1; funext x; dsimp only [Function.comp_apply]
  by_cases hfg : f x = g x
  · simp [hfg]
  · rw [decide_eq_false hfg, eq_comm, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_false_iff_not]; omega

private theorem clampInt_poly {α : Type} {E : α ↪ List Bool} {cap z : α → ℤ}
    (hcap : ComputableInPolyTime cap E encIntBin) (hz : ComputableInPolyTime z E encIntBin) :
    ComputableInPolyTime (fun x => clampInt (cap x) (z x)) E encIntBin :=
  (ComputableInPolyTime.ite' (intBin_lt.comp (hcap.prod hz)) hcap
    (ComputableInPolyTime.ite' (intBin_lt.comp (hz.prod (intBin_neg.comp hcap)))
      (intBin_neg.comp hcap) hz)).of_enc_eq fun x => by
    simp only [clampInt, Function.comp_apply, decide_eq_true_eq]

private theorem intDot_poly {α : Type} {E : α ↪ List Bool} {n : α → ℕ} {u v : α → List ℤ}
    (hn : ComputableInPolyTime n E encUnary)
    (hu : ComputableInPolyTime u E (encList encIntBin))
    (hv : ComputableInPolyTime v E (encList encIntBin)) :
    ComputableInPolyTime (fun x => intDot (n x) (u x) (v x)) E encIntBin :=
  intBin_sum.comp (mapWithInput (unary_range' hn)
    (intBin_mul' (listGetDWithInput (hu.comp (fst _ _)) (snd _ _) 0)
      (listGetDWithInput (hv.comp (fst _ _)) (snd _ _) 0)))

private theorem twoPow_poly {α : Type} {E : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k E encUnary) :
    ComputableInPolyTime (fun x => (2 : ℤ) ^ k x) E encIntBin :=
  intBin_pow.comp ((const (2 : ℤ)).prod hk)

private theorem ellSteps_poly {α : Type} {E : α ↪ List Bool} {n L : α → ℕ}
    (hn : ComputableInPolyTime n E encUnary) (hL : ComputableInPolyTime L E encUnary) :
    ComputableInPolyTime (fun x => ellSteps (n x) (L x)) E encUnary :=
  unary_mul' (unary_mul' (unary_mul' (const 8) hn) (unary_add' hn (const 1))) hL

private theorem ellScale_poly {α : Type} {E : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n E encUnary) :
    ComputableInPolyTime (fun x => ellScale (n x)) E encUnary := by
  have hn1 := unary_add' hn (const 1)
  have h := unary_mul' (const 16) (unary_mul' hn1 hn1)
  convert h using 1; funext x; dsimp only [ellScale]; ring

private theorem shapeRawEntry_poly {α : Type} {E : α ↪ List Bool}
    {n K : α → ℕ} {qInt : α → ℤ} {eInt : α → List (List ℤ)} {uInt : α → List ℤ} {i j : α → ℕ}
    (hn : ComputableInPolyTime n E encUnary) (hK : ComputableInPolyTime K E encUnary)
    (hq : ComputableInPolyTime qInt E encIntBin)
    (he : ComputableInPolyTime eInt E (encList (encList encIntBin)))
    (hu : ComputableInPolyTime uInt E (encList encIntBin))
    (hi : ComputableInPolyTime i E encUnary) (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime
      (fun x => shapeRawEntry (n x) (K x) (qInt x) (eInt x) (uInt x) (i x) (j x))
      E encIntBin := by
  have heij := listGetDWithInput (listGetDWithInput he hi []) hj 0
  have hui := listGetDWithInput hu hi 0
  have huj := listGetDWithInput hu hj 0
  have hKZ := intBin_natCast_unary.comp hK
  have hK1Z := intBin_natCast_unary.comp (unary_add' hK (const 1))
  have hn1Z := intBin_natCast_unary.comp (unary_add' hn (const 1))
  have hn2 := unary_mul' hn hn
  have hn2Z := intBin_natCast_unary.comp hn2
  have hn2m1Z := intBin_natCast_unary.comp (unary_sub' hn2 (const 1))
  have hbr1 := intBin_div' (intBin_mul' hK1Z heij) (intBin_mul' (const (4 : ℤ)) hKZ)
  have hnum := intBin_mul' (intBin_mul' hK1Z hn2Z)
    (intBin_sub' (intBin_mul' (intBin_mul' hn1Z hq) heij)
      (intBin_mul' (intBin_mul' (const (2 : ℤ)) hui) huj))
  have hden := intBin_mul' (intBin_mul' (intBin_mul' hKZ hn2m1Z) hn1Z) hq
  exact (ComputableInPolyTime.ite' (unary_le' hn (const 1))
    hbr1 (intBin_div' hnum hden)).of_enc_eq fun x => by
    simp only [shapeRawEntry, decide_eq_true_eq, Function.comp_apply, pow_two]

private theorem ellPrec_poly {α : Type} {E : α ↪ List Bool} {n L : α → ℕ}
    (hn : ComputableInPolyTime n E encUnary) (hL : ComputableInPolyTime L E encUnary) :
    ComputableInPolyTime (fun x => ellPrec (n x) (L x)) E encUnary :=
  unary_mul' (const 8) (ellSteps_poly hn hL)

private theorem huInt_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × List ℤ =>
        (List.range p.1.1).map fun i => intDot p.1.1 (p.1.2.getD i []) p.2)
      (encPair (encPair encUnary (encList (encList encIntBin))) (encList encIntBin))
      (encList encIntBin) := by
  let EU := encPair (encPair encUnary (encList (encList encIntBin))) (encList encIntBin)
  have hn := (fst encUnary (encList (encList encIntBin))).comp (fst _ (encList encIntBin))
  have he := (snd encUnary (encList (encList encIntBin))).comp (fst _ (encList encIntBin))
  have ha := snd (encPair encUnary (encList (encList encIntBin))) (encList encIntBin)
  exact mapWithInput (unary_range' hn)
    (intDot_poly (hn.comp (fst EU encUnary))
      (listGetDWithInput (he.comp (fst EU encUnary)) (snd EU encUnary) [])
      (ha.comp (fst EU encUnary)))

private theorem ellCenterCap_poly {α : Type} {E : α ↪ List Bool} {n L : α → ℕ}
    (hn : ComputableInPolyTime n E encUnary) (hL : ComputableInPolyTime L E encUnary) :
    ComputableInPolyTime (fun x => ellCenterCap (n x) (L x)) E encUnary :=
  unary_add' (unary_add' (unary_add' (ellPrec_poly hn hL) hL)
    (unary_mul' (const 2) (ellSteps_poly hn hL))) (const 4)

private theorem ellShapeCap_poly {α : Type} {E : α ↪ List Bool} {n L : α → ℕ}
    (hn : ComputableInPolyTime n E encUnary) (hL : ComputableInPolyTime L E encUnary) :
    ComputableInPolyTime (fun x => ellShapeCap (n x) (L x)) E encUnary :=
  unary_add' (unary_add' (unary_add' (ellPrec_poly hn hL) (unary_mul' (const 2) hL))
    (unary_mul' (const 2) (ellSteps_poly hn hL))) (const 2)

private theorem cNew_poly :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List ℤ × List ℤ) =>
        let n := r.1.1.1; let L := r.1.1.2; let sNat := r.1.2
        let cInt := r.2.1; let uInt := r.2.2
        (List.range n).map fun i =>
          clampInt ((2 : ℤ) ^ ellCenterCap n L)
            (cInt.getD i 0 -
              (uInt.getD i 0 * (2 : ℤ) ^ ellPrec n L) / (((n + 1 : ℕ) : ℤ) * (sNat : ℤ))))
      (encPair (encPair (encPair encUnary encUnary) encNat)
        (encPair (encList encIntBin) (encList encIntBin)))
      (encList encIntBin) := by
  let EC := encPair (encPair (encPair encUnary encUnary) encNat)
    (encPair (encList encIntBin) (encList encIntBin))
  have hr1 := fst (encPair (encPair encUnary encUnary) encNat)
    (encPair (encList encIntBin) (encList encIntBin))
  have hr2 := snd (encPair (encPair encUnary encUnary) encNat)
    (encPair (encList encIntBin) (encList encIntBin))
  have hn := (fst encUnary encUnary).comp ((fst _ encNat).comp hr1)
  have hL := (snd encUnary encUnary).comp ((fst _ encNat).comp hr1)
  have hsNat := (snd _ encNat).comp hr1
  have hcInt := (fst (encList encIntBin) (encList encIntBin)).comp hr2
  have huInt := (snd (encList encIntBin) (encList encIntBin)).comp hr2
  have hb := fst EC encUnary
  have hi := snd EC encUnary
  have hcap := twoPow_poly (ellCenterCap_poly (hn.comp hb) (hL.comp hb))
  have h2p := twoPow_poly (ellPrec_poly (hn.comp hb) (hL.comp hb))
  have hcDen := intBin_mul'
    (intBin_natCast_unary.comp (unary_add' (hn.comp hb) (const 1)))
    (intBin_natCast.comp (hsNat.comp hb))
  exact mapWithInput (unary_range' hn)
    (clampInt_poly hcap
      (intBin_sub' (listGetDWithInput (hcInt.comp hb) hi 0)
        (intBin_div' (intBin_mul' (listGetDWithInput (huInt.comp hb) hi 0) h2p) hcDen)))

private theorem eNew_poly :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℤ) × (List (List ℤ) × List ℤ) =>
        let n := r.1.1.1; let L := r.1.1.2; let qInt := r.1.2
        let eInt := r.2.1; let uInt := r.2.2
        (List.range n).map fun i => (List.range n).map fun j =>
          clampInt ((2 : ℤ) ^ ellShapeCap n L)
            (shapeRawEntry n (ellScale n) qInt eInt uInt i j +
              if i = j then (n : ℤ) else 0))
      (encPair (encPair (encPair encUnary encUnary) encIntBin)
        (encPair (encList (encList encIntBin)) (encList encIntBin)))
      (encList (encList encIntBin)) := by
  let EE := encPair (encPair (encPair encUnary encUnary) encIntBin)
    (encPair (encList (encList encIntBin)) (encList encIntBin))
  have hr1 := fst (encPair (encPair encUnary encUnary) encIntBin)
    (encPair (encList (encList encIntBin)) (encList encIntBin))
  have hr2 := snd (encPair (encPair encUnary encUnary) encIntBin)
    (encPair (encList (encList encIntBin)) (encList encIntBin))
  have hn := (fst encUnary encUnary).comp ((fst _ encIntBin).comp hr1)
  have hL := (snd encUnary encUnary).comp ((fst _ encIntBin).comp hr1)
  have hq := (snd _ encIntBin).comp hr1
  have he := (fst (encList (encList encIntBin)) (encList encIntBin)).comp hr2
  have hu := (snd (encList (encList encIntBin)) (encList encIntBin)).comp hr2
  have hb := (fst EE encUnary).comp (fst (encPair EE encUnary) encUnary)
  have hi := (snd EE encUnary).comp (fst (encPair EE encUnary) encUnary)
  have hj := snd (encPair EE encUnary) encUnary
  have hraw := shapeRawEntry_poly (hn.comp hb) (ellScale_poly (hn.comp hb)) (hq.comp hb)
    (he.comp hb) (hu.comp hb) hi hj
  have hdiag := ComputableInPolyTime.ite' (unary_eq_poly hi hj)
    (intBin_natCast_unary.comp (hn.comp hb)) (const (0 : ℤ))
  have hcap := twoPow_poly (ellShapeCap_poly (hn.comp hb) (hL.comp hb))
  let eFn (ri : (((ℕ × ℕ) × ℤ) × (List (List ℤ) × List ℤ)) × ℕ) (j : ℕ) : ℤ :=
    let r := ri.1
    clampInt ((2 : ℤ) ^ ellShapeCap r.1.1.1 r.1.1.2)
      (shapeRawEntry r.1.1.1 (ellScale r.1.1.1) r.1.2 r.2.1 r.2.2 ri.2 j +
        if ri.2 = j then (r.1.1.1 : ℤ) else 0)
  have heElem : ComputableInPolyTime (fun p => eFn p.1 p.2)
      (encPair (encPair EE encUnary) encUnary) encIntBin :=
    (clampInt_poly hcap (intBin_add' hraw hdiag)).of_enc_eq fun p =>
      congrArg encIntBin (by simp only [eFn, Function.comp_apply, decide_eq_true_eq])
  exact mapWithInput (f := fun r i => (List.range r.1.1.1).map (eFn (r, i))) (unary_range' hn)
    (mapWithInput (f := eFn) (unary_range' (hn.comp (fst EE encUnary))) heElem)

private theorem ellUpdate_poly :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (ℤ × ℕ)) × ((List ℤ × List (List ℤ)) × List ℤ) =>
        let n := r.1.1.1; let L := r.1.1.2; let qInt := r.1.2.1; let sNat := r.1.2.2
        let cInt := r.2.1.1; let eInt := r.2.1.2; let uInt := r.2.2
        let p := ellPrec n L; let K := ellScale n
        let capC : ℤ := (2 : ℤ) ^ ellCenterCap n L
        let capE : ℤ := (2 : ℤ) ^ ellShapeCap n L
        let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (sNat : ℤ)
        let cNew := (List.range n).map fun i =>
          clampInt capC (cInt.getD i 0 - (uInt.getD i 0 * (2 : ℤ) ^ p) / cDen)
        let eNew := (List.range n).map fun i => (List.range n).map fun j =>
          clampInt capE (shapeRawEntry n K qInt eInt uInt i j + if i = j then (n : ℤ) else 0)
        ((false, (cNew, eNew)) : EllState))
      (encPair (encPair (encPair encUnary encUnary) (encPair encIntBin encNat))
        (encPair (encPair (encList encIntBin) (encList (encList encIntBin))) (encList encIntBin)))
      encEllState := by
  let ER1 := encPair (encPair encUnary encUnary) (encPair encIntBin encNat)
  let ER2 := encPair (encPair (encList encIntBin) (encList (encList encIntBin)))
    (encList encIntBin)
  have hr1 := fst ER1 ER2
  have hr2 := snd ER1 ER2
  have hnL := (fst (encPair encUnary encUnary) (encPair encIntBin encNat)).comp hr1
  have hqInt := (fst encIntBin encNat).comp ((snd _ _).comp hr1)
  have hsNat := (snd encIntBin encNat).comp ((snd _ _).comp hr1)
  have hcInt := (fst (encList encIntBin) (encList (encList encIntBin))).comp ((fst _ _).comp hr2)
  have heInt := (snd (encList encIntBin) (encList (encList encIntBin))).comp ((fst _ _).comp hr2)
  have huInt := (snd (encPair (encList encIntBin) (encList (encList encIntBin)))
    (encList encIntBin)).comp hr2
  have hc := cNew_poly.comp ((hnL.prod hsNat).prod (hcInt.prod huInt))
  have he := eNew_poly.comp ((hnL.prod hqInt).prod (heInt.prod huInt))
  exact (const (encOut := encBool) false).prod (hc.prod he)

private def ellStepBranch (b1 b2 b3 b4 : Bool) (st acc upd : EllState) : EllState :=
  if b1 then st else if b2 then acc else if b3 then st else if b4 then st else upd

private theorem ellStepBranch_poly {α : Type} {E : α ↪ List Bool}
    {b1 b2 b3 b4 : α → Bool} {st acc upd : α → EllState}
    (h1 : ComputableInPolyTime b1 E encBool) (h2 : ComputableInPolyTime b2 E encBool)
    (h3 : ComputableInPolyTime b3 E encBool) (h4 : ComputableInPolyTime b4 E encBool)
    (hst : ComputableInPolyTime st E encEllState)
    (hacc : ComputableInPolyTime acc E encEllState)
    (hupd : ComputableInPolyTime upd E encEllState) :
    ComputableInPolyTime
      (fun x => ellStepBranch (b1 x) (b2 x) (b3 x) (b4 x) (st x) (acc x) (upd x))
      E encEllState :=
  ComputableInPolyTime.ite' h1 hst
    (ComputableInPolyTime.ite' h2 hacc
      (ComputableInPolyTime.ite' h3 hst (ComputableInPolyTime.ite' h4 hst hupd)))

private theorem violatedRows_poly :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × List ℤ =>
        violatedRows r.1.1.1 (ellPrec r.1.1.1 r.1.1.2) r.1.2.1 r.1.2.2 r.2)
      (encPair encEllipsoidInput (encList encIntBin)) (encList encUnary) := by
  let EV := encPair encEllipsoidInput (encList encIntBin)
  let E1 := encPair encUnary encUnary
  let E2 := encPair (encList (encList encIntBin)) (encList encIntBin)
  have hr1 := fst encEllipsoidInput (encList encIntBin)
  have hc := snd encEllipsoidInput (encList encIntBin)
  have hn := (fst encUnary encUnary).comp ((fst E1 E2).comp hr1)
  have hL := (snd encUnary encUnary).comp ((fst E1 E2).comp hr1)
  have hrows := (fst (encList (encList encIntBin)) (encList encIntBin)).comp ((snd E1 E2).comp hr1)
  have hrhs := (snd (encList (encList encIntBin)) (encList encIntBin)).comp ((snd E1 E2).comp hr1)
  have h2p := twoPow_poly (ellPrec_poly hn hL)
  have hb := fst EV encUnary
  have hi := snd EV encUnary
  exact filterWithInput (unary_range' ((length_list _).comp hrows))
    (intBin_lt.comp
      ((intBin_mul' (listGetDWithInput (hrhs.comp hb) hi 0) (h2p.comp hb)).prod
        (intDot_poly (hn.comp hb) (listGetDWithInput (hrows.comp hb) hi []) (hc.comp hb))))

private theorem ellStep_poly :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × EllState =>
        ellStep q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair encEllipsoidInput encEllState) encEllState := by
  let E1 := encPair encUnary encUnary
  let E2 := encPair (encList (encList encIntBin)) (encList encIntBin)
  let ES2 := encPair (encList encIntBin) (encList (encList encIntBin))
  have hq1 := fst encEllipsoidInput encEllState
  have hst := snd encEllipsoidInput encEllState
  have hn := (fst encUnary encUnary).comp ((fst E1 E2).comp hq1)
  have hL := (snd encUnary encUnary).comp ((fst E1 E2).comp hq1)
  have hrows := (fst (encList (encList encIntBin)) (encList encIntBin)).comp ((snd E1 E2).comp hq1)
  have hfound := (fst encBool ES2).comp hst
  have hcInt := (fst (encList encIntBin) (encList (encList encIntBin))).comp
    ((snd encBool ES2).comp hst)
  have heInt := (snd (encList encIntBin) (encList (encList encIntBin))).comp
    ((snd encBool ES2).comp hst)
  have h2p := twoPow_poly (ellPrec_poly hn hL)
  have hviol := violatedRows_poly.comp (hq1.prod hcInt)
  have haInt := listGetDWithInput hrows (listGetDWithInput hviol (const 0) 0) []
  have huInt := huInt_poly.comp ((hn.prod heInt).prod haInt)
  have hqInt := intDot_poly hn haInt huInt
  have hsNat := binary_sqrt' (binary_mul' (intBin_toNat.comp hqInt) (intBin_toNat.comp h2p))
  have hupd := ellUpdate_poly.comp
    (((hn.prod hL).prod (hqInt.prod hsNat)).prod ((hcInt.prod heInt).prod huInt))
  have hall := ellStepBranch_poly hfound
    (unary_eq_poly ((length_list _).comp hviol) (const 0))
    (intBin_le.comp (hqInt.prod (const (0 : ℤ))))
    (binary_le' hsNat (const 0))
    hst ((const (encOut := encBool) true).prod (hcInt.prod heInt)) hupd
  refine hall.of_enc_eq fun q => congrArg encEllState ?_
  dsimp only [ellStep, ellStepBranch, Function.comp_apply]
  by_cases h1 : q.2.1 = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Nat.le_zero, decide_eq_true_eq]

private theorem ellInit_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => ellInit p.1 p.2)
      (encPair encUnary encUnary) encEllState := by
  have hn := fst encUnary encUnary
  have hL := snd encUnary encUnary
  have hdiag := twoPow_poly (unary_add' (ellPrec_poly hn hL) (unary_mul' (const 2) hL))
  have hc0' : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 (0 : ℤ))
      (encPair encUnary encUnary) (encList encIntBin) :=
    (mapWithInput (f := fun _ _ => (0 : ℤ)) (unary_range' hn) (const (0 : ℤ))).of_enc_eq fun _ =>
      congrArg (encList encIntBin) (by simp [List.map_const'])
  let e0Fn (pi : (ℕ × ℕ) × ℕ) (j : ℕ) : ℤ :=
    if pi.2 = j then (2 : ℤ) ^ (ellPrec pi.1.1 pi.1.2 + 2 * pi.1.2) else 0
  have hb := (fst (encPair encUnary encUnary) encUnary).comp
    (fst (encPair (encPair encUnary encUnary) encUnary) encUnary)
  have hi := (snd (encPair encUnary encUnary) encUnary).comp
    (fst (encPair (encPair encUnary encUnary) encUnary) encUnary)
  have hj := snd (encPair (encPair encUnary encUnary) encUnary) encUnary
  have heElem : ComputableInPolyTime (fun q => e0Fn q.1 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encIntBin :=
    (ComputableInPolyTime.ite' (unary_eq_poly hi hj) (hdiag.comp hb) (const (0 : ℤ))).of_enc_eq
      fun _ => by simp only [e0Fn, Function.comp_apply, decide_eq_true_eq]
  have he0 := mapWithInput (f := fun p i => (List.range p.1).map (e0Fn (p, i)))
    (unary_range' hn) (mapWithInput (f := e0Fn) (unary_range' (hn.comp (fst _ _))) heElem)
  exact (const (encOut := encBool) false).prod (hc0'.prod he0)

private def ellSizeBound (s : ℕ) : ℕ :=
  let cap := 80 * s * (s + 1) * s + 2 * s + 4
  2 * (s * (2 * cap + 6) + s * (2 * (s * (2 * cap + 6)) + 6) + 8)

private theorem ellSizeBound_poly :
    PolyBounded (fun inp => (encEllipsoidInput inp).length)
      (fun inp => ellSizeBound (encEllipsoidInput inp).length) := by
  dsimp only [ellSizeBound]; growth_poly

private theorem ellStateBounded_len_le_sizeBound
    (inp : (ℕ × ℕ) × (List (List ℤ) × List ℤ)) (st : EllState)
    (hst : EllStateBounded inp.1.1 inp.1.2 st) :
    (encEllState st).length ≤ ellSizeBound (encEllipsoidInput inp).length := by
  obtain ⟨hns, hLs⟩ := encEllipsoidInput_nL_le inp
  set s := (encEllipsoidInput inp).length
  have hTs : 8 * inp.1.1 * (inp.1.1 + 1) * inp.1.2 ≤ 8 * s * (s + 1) * s :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hLs
  have h10 : 10 * ellSteps inp.1.1 inp.1.2 ≤ 80 * s * (s + 1) * s := by
    have : 80 * s * (s + 1) * s = 10 * (8 * s * (s + 1) * s) := by ring
    dsimp only [ellSteps]; omega
  let cap := 80 * s * (s + 1) * s + 2 * s + 4
  have hcC : ellCenterCap inp.1.1 inp.1.2 ≤ cap := by dsimp only [ellCenterCap, ellPrec, cap]; omega
  have hcE : ellShapeCap inp.1.1 inp.1.2 ≤ cap := by dsimp only [ellShapeCap, ellPrec, cap]; omega
  refine (encEllState_len_le hst).trans ?_
  dsimp only [ellSizeBound]; gcongr

private theorem ellZeroBranch_poly :
    ComputableInPolyTime
      (fun inp : (ℕ × ℕ) × (List (List ℤ) × List ℤ) =>
        (List.range inp.2.1.length).all fun i => decide (0 ≤ inp.2.2.getD i 0))
      encEllipsoidInput encBool := by
  let E1 := encPair encUnary encUnary
  let E2 := encPair (encList (encList encIntBin)) (encList encIntBin)
  have hrows := (fst (encList (encList encIntBin)) (encList encIntBin)).comp (snd E1 E2)
  have hrhs := (snd (encList (encList encIntBin)) (encList encIntBin)).comp (snd E1 E2)
  exact allWithInput (test := fun inp i => decide (0 ≤ inp.2.2.getD i 0))
    (unary_range' ((length_list _).comp hrows))
    (intBin_le.comp ((const (0 : ℤ)).prod
      (listGetDWithInput (hrhs.comp (fst encEllipsoidInput encUnary))
        (snd encEllipsoidInput encUnary) 0)))

private theorem ellFold_poly :
    ComputableInPolyTime
      (fun inp : (ℕ × ℕ) × (List (List ℤ) × List ℤ) =>
        ((List.range (ellSteps inp.1.1 inp.1.2)).foldl
          (fun st _ => ellStep inp.1.1 inp.1.2 inp.2.1 inp.2.2 st)
          (ellInit inp.1.1 inp.1.2)).1)
      encEllipsoidInput encBool := by
  let E1 := encPair encUnary encUnary
  let E2 := encPair (encList (encList encIntBin)) (encList encIntBin)
  have hn := (fst encUnary encUnary).comp (fst E1 E2)
  have hL := (snd encUnary encUnary).comp (fst E1 E2)
  have hstep' : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × EllState) × ℕ =>
        (fun inp st (_ : ℕ) => ellStep inp.1.1 inp.1.2 inp.2.1 inp.2.2 st) p.1.1 p.1.2 p.2)
      (encPair (encPair encEllipsoidInput encEllState) encUnary) encEllState :=
    ellStep_poly.comp (fst (encPair encEllipsoidInput encEllState) encUnary)
  have hfold := (foldlWith_spec
    (encIn := encEllipsoidInput) (encP := encEllipsoidInput)
    (encA := encUnary) (encB := encEllState)
    (par := fun inp => inp)
    (list := fun inp => List.range (ellSteps inp.1.1 inp.1.2))
    (init := fun inp => ellInit inp.1.1 inp.1.2)
    (step := fun inp st (_ : ℕ) => ellStep inp.1.1 inp.1.2 inp.2.1 inp.2.2 st)
    id' (unary_range' (ellSteps_poly hn hL)) (ellInit_poly.comp (fst E1 E2)) hstep'
    (fun inp _ st => EllStateBounded inp.1.1 inp.1.2 st)
    (fun inp => ellStateBounded_init inp.1.1 inp.1.2)
    (fun inp _ st _ _ hst => ellStateBounded_step inp.1.1 inp.1.2 inp.2.1 inp.2.2 hst)
    ellSizeBound_poly
    (fun inp _ st _ hst => ellStateBounded_len_le_sizeBound inp st hst)).1
  exact (fst encBool (encPair (encList encIntBin) (encList (encList encIntBin)))).comp hfold

/-- The fixed-precision dyadic rounded ellipsoid procedure `decideRoundedEllipsoid` is computable
in deterministic polynomial time on a multi-tape Turing machine. -/
@[fun_prop] theorem computableInPolyTime_decideRoundedEllipsoid :
    ComputableInPolyTime
      (fun inp : (ℕ × ℕ) × (List (List ℤ) × List ℤ) =>
        decideRoundedEllipsoid inp.1.1 inp.1.2 inp.2.1 inp.2.2)
      encEllipsoidInput encBool := by
  have hn := (fst encUnary encUnary).comp
    (fst (encPair encUnary encUnary) (encPair (encList (encList encIntBin)) (encList encIntBin)))
  exact (ComputableInPolyTime.ite' (unary_eq_poly hn (const 0))
    ellZeroBranch_poly ellFold_poly).of_enc_eq fun inp => congrArg encBool (by
      cases h : inp.1.1 == 0
      · have hne : inp.1.1 ≠ 0 := by simpa using h
        simp [decideRoundedEllipsoid, hne]
      · have heq : inp.1.1 = 0 := by simpa using h
        simp [decideRoundedEllipsoid, heq])

end PolyTime

end PaperLib.Computability.Complexity
