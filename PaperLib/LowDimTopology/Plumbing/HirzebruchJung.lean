module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.LowDimTopology.Plumbing.NegativeDefinite

import PaperLib.LowDimTopology.Plumbing.Basic
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Laplacian Dominance, Hirzebruch–Jung Continued Fractions, and Linear Plumbings

This module develops three foundational components of the combinatorics and lattice theory of
finite plumbing graphs:

1. **Exact Laplacian quadratic identity and componentwise diagonal dominance**: expressing
   `-2 * P.intersectionForm x x` as the edge-difference energy plus twice the vertex-defect sum
   `(-P.weight i - degree i) * x i ^ 2` characterizes the isotropic nullspace under weak diagonal
   dominance `degree i ≤ -P.weight i`, yields the componentwise (Taussky-type) criterion for
   `P.IsNegativeDefinite`, proves that every acyclic plumbing with `degree i ≤ -P.weight i` and
   `P.weight i ≤ -2` is negative definite, and establishes the regular-graph sharpness obstruction
   illustrated by `triangleMinusTwoPlumbing` on `Fin 3`.
2. **Hirzebruch–Jung minus continued fractions**: the minus continuant `minusContinuant`, the
   `SL₂(ℤ)` transfer matrices `hjStepMatrix` and `hjMatrix`, determinant-one coprimality, reversal
   invariance, strict monotonicity and linear growth on lists with entries `≥ 2`, the rational
   Hirzebruch–Jung evaluation `hjFraction`, and existence and uniqueness of admissible expansions
   via the ceiling-Euclidean algorithm `hjExpand`.
3. **Linear (Hirzebruch–Jung) plumbings and the `Aₙ` family**: the path-graph plumbing
   `linearPlumbing w` and its `-2`-framed specialization `anPlumbing n`, acyclicity, connectivity,
   degree bounds, negative-definiteness when `w i ≤ -2`, and the tridiagonal
   determinant–continuant theorem `det (-(linearPlumbing w).intersectionMatrix) =
   minusContinuant (List.ofFn (-w))` (giving `det (-(anPlumbing n).intersectionMatrix) = n + 1`).

## Main declarations

- `TauCeti.PlumbingGraph.neg_two_mul_intersectionForm_self`,
  `TauCeti.PlumbingGraph.intersectionForm_self_nonpos_of_degree_le_neg_weight`,
  `TauCeti.PlumbingGraph.intersectionForm_self_eq_zero_iff_of_degree_le_neg_weight`,
  `TauCeti.PlumbingGraph.eq_of_reachable_of_intersectionForm_self_eq_zero`:
  Laplacian decomposition, negative semidefiniteness, and isotropic nullspace under weak dominance.
- `TauCeti.PlumbingGraph.isNegativeDefinite_of_degree_le_neg_weight_of_reachable`,
  `TauCeti.PlumbingGraph.isNegativeDefinite_of_degree_le_neg_weight_of_preconnected`,
  `TauCeti.PlumbingGraph.isNegativeDefinite_of_isAcyclic_of_degree_le_neg_weight`:
  componentwise weak diagonal dominance and the acyclic `-2`-framing criterion.
- `TauCeti.PlumbingGraph.intersectionForm_ones_eq_zero_of_degree_eq_of_weight_eq_neg`,
  `TauCeti.PlumbingGraph.not_isNegativeDefinite_of_degree_eq_of_weight_eq_neg`,
  `TauCeti.triangleMinusTwoPlumbing`, `TauCeti.triangleMinusTwoPlumbing_not_isNegativeDefinite`:
  regular-graph isotropic obstruction and explicit `-2`-framed `K₃` witness on `Fin 3`.
- `TauCeti.minusContinuant`, `TauCeti.hjStepMatrix`, `TauCeti.hjMatrix`, `TauCeti.det_hjMatrix`,
  `TauCeti.isCoprime_minusContinuant_cons`, `TauCeti.minusContinuant_reverse`,
  `TauCeti.minusContinuant_lt_cons`, `TauCeti.length_add_one_le_minusContinuant`,
  `TauCeti.minusContinuant_replicate_two`:
  minus continuants, `2 × 2` transfer matrices, coprimality, reversal symmetry, and growth bounds.
- `TauCeti.hjFraction`, `TauCeti.hjFraction_cons_cons`, `TauCeti.one_lt_hjFraction`,
  `TauCeti.hjExpand`, `TauCeti.existsUnique_minusContinuant_eq`,
  `TauCeti.existsUnique_hjFraction_eq`:
  rational Hirzebruch–Jung continued fractions and unique ceiling-Euclidean expansion.
- `TauCeti.linearPlumbing`, `TauCeti.anPlumbing`, `TauCeti.anPlumbing_two_eq_a2Plumbing`,
  `TauCeti.linearPlumbing_isNegativeDefinite`, `TauCeti.anPlumbing_isNegativeDefinite`,
  `TauCeti.det_neg_linearPlumbing_intersectionMatrix`,
  `TauCeti.det_linearPlumbing_intersectionMatrix`,
  `TauCeti.det_neg_anPlumbing_intersectionMatrix`, `TauCeti.det_anPlumbing_intersectionMatrix`:
  linear plumbings, the `Aₙ` family, negative-definiteness, and the determinant–continuant theorem.
-/

public section

namespace TauCeti

/-! ### Part 1: Exact Laplacian Identity and Componentwise Diagonal Dominance -/

namespace PlumbingGraph

section LaplacianDominance

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Laplacian quadratic identity** for a finite plumbing graph: `-2` times the self-pairing of
any lattice vector `x` equals the sum of squared differences `(x i - x j) ^ 2` over ordered
adjacencies plus twice the vertex-defect sum `(-P.weight i - degree i) * x i ^ 2`. -/
theorem neg_two_mul_intersectionForm_self (P : PlumbingGraph V) (x : V → ℤ) :
    -2 * P.intersectionForm x x =
      (∑ i, ∑ j, if P.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0) +
        2 * ∑ i, (-P.weight i - (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2 := by
  rw [P.intersectionForm_self x]
  have hsq : ∀ i j : V,
      (if P.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0) =
        (if P.toSimpleGraph.Adj i j then x i ^ 2 else 0) -
          2 * (if P.toSimpleGraph.Adj i j then x i * x j else 0) +
          (if P.toSimpleGraph.Adj i j then x j ^ 2 else 0) := fun i j ↦ by split_ifs <;> ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hleft : (∑ i, ∑ j, if P.toSimpleGraph.Adj i j then x i ^ 2 else 0) =
      ∑ i, (P.toSimpleGraph.degree i : ℤ) * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      simpa only [nsmul_eq_mul] using P.sum_ite_adj_const i (x i ^ 2)
  have hright : (∑ i, ∑ j, if P.toSimpleGraph.Adj i j then x j ^ 2 else 0) =
      ∑ j, (P.toSimpleGraph.degree j : ℤ) * x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [P.toSimpleGraph.adj_comm]
    simpa only [nsmul_eq_mul] using P.sum_ite_adj_const j (x j ^ 2)
  have hdefect : 2 * (∑ i, (P.toSimpleGraph.degree i : ℤ) * x i ^ 2) +
        2 * (∑ i, (-P.weight i - (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2) =
      -2 * ∑ i, P.weight i * x i ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hleft, hright, hdefect]

/-- **Negative semidefiniteness under weak diagonal dominance**: if `degree i ≤ -P.weight i` for
every vertex `i`, then `P.intersectionForm x x ≤ 0` for all `x`. -/
theorem intersectionForm_self_nonpos_of_degree_le_neg_weight {P : PlumbingGraph V}
    (hle : ∀ i, (P.toSimpleGraph.degree i : ℤ) ≤ -P.weight i) (x : V → ℤ) :
    P.intersectionForm x x ≤ 0 := by
  have hid := P.neg_two_mul_intersectionForm_self x
  have hedge : 0 ≤ ∑ i, ∑ j, if P.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hvert : 0 ≤ ∑ i, (-P.weight i - (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hle i]) (sq_nonneg _)
  linarith

/-- **Nullspace characterization under weak diagonal dominance**: when `degree i ≤ -P.weight i` for
every vertex `i`, `P.intersectionForm x x = 0` holds if and only if `x` is constant across every
edge and vanishes at every vertex with nonzero diagonal defect `-P.weight i - degree i`. -/
theorem intersectionForm_self_eq_zero_iff_of_degree_le_neg_weight {P : PlumbingGraph V}
    (hle : ∀ i, (P.toSimpleGraph.degree i : ℤ) ≤ -P.weight i) (x : V → ℤ) :
    P.intersectionForm x x = 0 ↔
      (∀ i j, P.toSimpleGraph.Adj i j → x i = x j) ∧
        ∀ i, (-P.weight i - (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2 = 0 := by
  have hid := P.neg_two_mul_intersectionForm_self x
  have hedge_nn : ∀ i j : V,
      0 ≤ (if P.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0) := fun i j ↦ by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hvert_nn : ∀ i : V,
      0 ≤ (-P.weight i - (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2 := fun i ↦
    mul_nonneg (by linarith [hle i]) (sq_nonneg _)
  have hS1_nn : 0 ≤ ∑ i, ∑ j, if P.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hedge_nn i j
  have hS2_nn : 0 ≤ ∑ i, (-P.weight i - (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ hvert_nn i
  constructor
  · intro hx
    have hsum0 : (∑ i, ∑ j, if P.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0) = 0 ∧
        (∑ i, (-P.weight i - (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2) = 0 :=
      ⟨by linarith, by linarith⟩
    have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hedge_nn i j).mp hsum0.1
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hvert_nn i).mp hsum0.2
    refine ⟨fun i j hadj ↦ ?_, fun i ↦ hv0 i (Finset.mem_univ i)⟩
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hedge_nn i k).mp
      (he0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    rw [ite_eq_left hadj] at hij0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)
  · rintro ⟨hadj_eq, hv_eq⟩
    have hS1 : (∑ i, ∑ j, if P.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h
        · rw [hadj_eq i j h, sub_self, sq, mul_zero]
        · rfl
    have hS2 : (∑ i, (-P.weight i - (P.toSimpleGraph.degree i : ℤ)) * x i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hv_eq i
    linarith

/-- Under weak diagonal dominance, any isotropic vector `x` (`P.intersectionForm x x = 0`) is
constant along connected components of `P.toSimpleGraph`. -/
theorem eq_of_reachable_of_intersectionForm_self_eq_zero {P : PlumbingGraph V}
    (hle : ∀ i, (P.toSimpleGraph.degree i : ℤ) ≤ -P.weight i) {x : V → ℤ}
    (hx : P.intersectionForm x x = 0) {u v : V} (huv : P.toSimpleGraph.Reachable u v) :
    x u = x v := by
  have hadj := ((P.intersectionForm_self_eq_zero_iff_of_degree_le_neg_weight hle x).mp hx).1
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih => exact (hadj a b hab).trans ih

/-- **Componentwise (Taussky) diagonal dominance**: if `degree i ≤ -P.weight i` at every vertex `i`
and every vertex `u` can reach a vertex `v` where `degree v < -P.weight v`, then `P` is negative
definite. -/
theorem isNegativeDefinite_of_degree_le_neg_weight_of_reachable {P : PlumbingGraph V}
    (hle : ∀ i, (P.toSimpleGraph.degree i : ℤ) ≤ -P.weight i)
    (hstrict : ∀ u : V, ∃ v : V,
      P.toSimpleGraph.Reachable u v ∧ (P.toSimpleGraph.degree v : ℤ) < -P.weight v) :
    P.IsNegativeDefinite := by
  rw [P.isNegativeDefinite_iff_forall_intersectionForm_self_neg]
  intro x hx
  refine lt_of_le_of_ne (P.intersectionForm_self_nonpos_of_degree_le_neg_weight hle x) fun h0 ↦ ?_
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  obtain ⟨v, huv, hvlt⟩ := hstrict u
  have hxu : x u = x v := P.eq_of_reachable_of_intersectionForm_self_eq_zero hle h0 huv
  have hv0 := ((P.intersectionForm_self_eq_zero_iff_of_degree_le_neg_weight hle x).mp h0).2 v
  exact mul_ne_zero (by linarith) (pow_ne_zero 2 (hxu ▸ hu)) hv0

/-- **Preconnected weak diagonal dominance**: on a preconnected plumbing graph satisfying
`degree i ≤ -P.weight i` everywhere and `degree v < -P.weight v` at some vertex `v`, the
plumbing is negative definite. -/
theorem isNegativeDefinite_of_degree_le_neg_weight_of_preconnected {P : PlumbingGraph V}
    (hconn : P.toSimpleGraph.Preconnected)
    (hle : ∀ i, (P.toSimpleGraph.degree i : ℤ) ≤ -P.weight i)
    (hstrict : ∃ v : V, (P.toSimpleGraph.degree v : ℤ) < -P.weight v) :
    P.IsNegativeDefinite :=
  P.isNegativeDefinite_of_degree_le_neg_weight_of_reachable hle fun u ↦
    let ⟨v, hv⟩ := hstrict; ⟨v, hconn u v, hv⟩

/-- **Acyclic `-2` negative-definiteness criterion**: if `P.toSimpleGraph` is acyclic,
`degree i ≤ -P.weight i` for every vertex `i`, and `P.weight i ≤ -2` for every vertex `i`, then
`P` is negative definite. -/
theorem isNegativeDefinite_of_isAcyclic_of_degree_le_neg_weight {P : PlumbingGraph V}
    (hacyc : P.toSimpleGraph.IsAcyclic)
    (hle : ∀ i, (P.toSimpleGraph.degree i : ℤ) ≤ -P.weight i)
    (hw : ∀ i, P.weight i ≤ -2) :
    P.IsNegativeDefinite := by
  classical
  refine P.isNegativeDefinite_of_degree_le_neg_weight_of_reachable hle fun u ↦ ?_
  let C : Set V := {z : V | P.toSimpleGraph.Reachable u z}
  have hne : Nonempty C := ⟨⟨u, SimpleGraph.Reachable.refl u⟩⟩
  let H : SimpleGraph C := P.toSimpleGraph.induce C
  have hHacyc : H.IsAcyclic :=
    hacyc.comap (SimpleGraph.Embedding.induce (G := P.toSimpleGraph) C).toHom Subtype.val_injective
  obtain ⟨⟨v, hv⟩, hdegH⟩ := hHacyc.exists_degree_le_one
  rw [← H.card_neighborFinset_eq_degree] at hdegH
  have hdegv : P.toSimpleGraph.degree v ≤ 1 := by
    rw [← P.toSimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at ha hb
    have hsub := Finset.card_le_one.mp hdegH
      ⟨a, hv.trans ha.reachable⟩ (by simpa [H, SimpleGraph.mem_neighborFinset] using ha)
      ⟨b, hv.trans hb.reachable⟩ (by simpa [H, SimpleGraph.mem_neighborFinset] using hb)
    exact congrArg Subtype.val hsub
  have hwv := hw v
  exact ⟨v, hv, by omega⟩

/-- **Regular-graph isotropic identity**: if every vertex of `P` has degree `r` and framing `-r`,
then the all-ones lattice vector `fun _ ↦ 1` is isotropic for `P.intersectionForm`. -/
theorem intersectionForm_ones_eq_zero_of_degree_eq_of_weight_eq_neg {P : PlumbingGraph V}
    {r : ℕ} (hdeg : ∀ v, P.toSimpleGraph.degree v = r)
    (hw : ∀ v, P.weight v = -(r : ℤ)) :
    P.intersectionForm (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
  have hle : ∀ i, (P.toSimpleGraph.degree i : ℤ) ≤ -P.weight i := fun i ↦ by
    rw [hdeg i, hw i, neg_neg]
  rw [P.intersectionForm_self_eq_zero_iff_of_degree_le_neg_weight hle]
  refine ⟨fun _ _ _ ↦ rfl, fun i ↦ ?_⟩
  rw [hdeg i, hw i]; ring

/-- **Regular-graph sharpness obstruction**: on a nonempty vertex type `V`, if every vertex has
degree `r` and framing `-r`, then `P` is not negative definite. -/
theorem not_isNegativeDefinite_of_degree_eq_of_weight_eq_neg [Nonempty V]
    {P : PlumbingGraph V} {r : ℕ} (hdeg : ∀ v, P.toSimpleGraph.degree v = r)
    (hw : ∀ v, P.weight v = -(r : ℤ)) :
    ¬ P.IsNegativeDefinite := by
  intro hneg
  let v₀ : V := Classical.arbitrary V
  have hne : (fun _ : V ↦ (1 : ℤ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 v₀)
  exact (hneg.intersectionForm_self_neg hne).ne
    (P.intersectionForm_ones_eq_zero_of_degree_eq_of_weight_eq_neg hdeg hw)

end LaplacianDominance

end PlumbingGraph

/-- The `-2`-framed complete triangle plumbing on `Fin 3`: every vertex has degree `2` and framing
`-2`, providing a connected non-vacuity and sharpness witness satisfying `degree i ≤ -weight i` and
`weight i ≤ -2` everywhere yet failing to be negative definite. -/
def triangleMinusTwoPlumbing : PlumbingGraph (Fin 3) where
  toSimpleGraph := ⊤
  decidableAdj := inferInstance
  weight := fun _ ↦ -2

/-- Explicit structural equation for `triangleMinusTwoPlumbing`. -/
theorem triangleMinusTwoPlumbing_def :
    triangleMinusTwoPlumbing = ⟨⊤, inferInstance, fun _ ↦ -2⟩ := by rfl

/-- The underlying graph of `triangleMinusTwoPlumbing` is the complete graph on `Fin 3`. -/
theorem triangleMinusTwoPlumbing_toSimpleGraph :
    triangleMinusTwoPlumbing.toSimpleGraph = ⊤ := by rfl

/-- Every vertex of `triangleMinusTwoPlumbing` has framing `-2`. -/
@[simp, grind =]
theorem triangleMinusTwoPlumbing_weight (i : Fin 3) :
    triangleMinusTwoPlumbing.weight i = -2 := by rfl

/-- Distinct vertices of `triangleMinusTwoPlumbing` are adjacent (complete graph `K₃`). -/
@[simp, grind =]
theorem triangleMinusTwoPlumbing_adj (i j : Fin 3) :
    triangleMinusTwoPlumbing.toSimpleGraph.Adj i j ↔ i ≠ j := by
  exact SimpleGraph.top_adj i j

/-- Every vertex of `triangleMinusTwoPlumbing` has degree `2`. -/
@[simp]
theorem triangleMinusTwoPlumbing_degree (i : Fin 3) :
    triangleMinusTwoPlumbing.toSimpleGraph.degree i = 2 := by
  fin_cases i <;> decide

/-- The underlying graph of `triangleMinusTwoPlumbing` is connected. -/
theorem triangleMinusTwoPlumbing_connected :
    triangleMinusTwoPlumbing.toSimpleGraph.Connected := by
  rw [triangleMinusTwoPlumbing_toSimpleGraph]; exact SimpleGraph.connected_top

/-- Every vertex of `triangleMinusTwoPlumbing` satisfies weak diagonal dominance with equality. -/
theorem triangleMinusTwoPlumbing_degree_le_neg_weight (i : Fin 3) :
    (triangleMinusTwoPlumbing.toSimpleGraph.degree i : ℤ) ≤ -triangleMinusTwoPlumbing.weight i := by
  simp

/-- The all-ones vector is isotropic for `triangleMinusTwoPlumbing`. -/
@[simp]
theorem triangleMinusTwoPlumbing_intersectionForm_ones :
    triangleMinusTwoPlumbing.intersectionForm (fun _ ↦ 1) (fun _ ↦ 1) = 0 :=
  triangleMinusTwoPlumbing.intersectionForm_ones_eq_zero_of_degree_eq_of_weight_eq_neg
    triangleMinusTwoPlumbing_degree triangleMinusTwoPlumbing_weight

/-- The `-2`-framed triangle plumbing on `Fin 3` is not negative definite. -/
theorem triangleMinusTwoPlumbing_not_isNegativeDefinite :
    ¬ triangleMinusTwoPlumbing.IsNegativeDefinite :=
  triangleMinusTwoPlumbing.not_isNegativeDefinite_of_degree_eq_of_weight_eq_neg
    triangleMinusTwoPlumbing_degree triangleMinusTwoPlumbing_weight

/-! ### Part 2: Hirzebruch–Jung Minus Continued Fractions -/

/-- The **Hirzebruch–Jung minus continuant** `K(l)` of a list of integers `l`, defined by
`K([]) = 1`, `K([a]) = a`, and `K(a :: b :: rest) = a * K(b :: rest) - K(rest)`. -/
def minusContinuant : List ℤ → ℤ
  | [] => 1
  | [a] => a
  | a :: b :: rest => a * minusContinuant (b :: rest) - minusContinuant rest

/-- The minus continuant of the empty list is `1`. -/
@[simp, grind =] theorem minusContinuant_nil : minusContinuant [] = 1 := by rfl

/-- The minus continuant of a singleton list `[a]` is `a`. -/
@[simp, grind =] theorem minusContinuant_singleton (a : ℤ) : minusContinuant [a] = a := by rfl

/-- Two-term recurrence for `minusContinuant` on lists of length at least `2`. -/
@[simp, grind =]
theorem minusContinuant_cons_cons (a b : ℤ) (rest : List ℤ) :
    minusContinuant (a :: b :: rest) = a * minusContinuant (b :: rest) - minusContinuant rest := by
  rfl

/-- The `2 × 2` integer **Hirzebruch–Jung step matrix** `[[a, -1], [1, 0]]` of determinant `1`. -/
def hjStepMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0

/-- Defining formula for `hjStepMatrix`. -/
theorem hjStepMatrix_def (a : ℤ) :
    hjStepMatrix a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

/-- The `(0, 0)` entry of `hjStepMatrix a` is `a`. -/
@[simp, grind =] theorem hjStepMatrix_zero_zero (a : ℤ) : hjStepMatrix a 0 0 = a := by rfl

/-- The `(0, 1)` entry of `hjStepMatrix a` is `-1`. -/
@[simp, grind =] theorem hjStepMatrix_zero_one (a : ℤ) : hjStepMatrix a 0 1 = -1 := by rfl

/-- The `(1, 0)` entry of `hjStepMatrix a` is `1`. -/
@[simp, grind =] theorem hjStepMatrix_one_zero (a : ℤ) : hjStepMatrix a 1 0 = 1 := by rfl

/-- The `(1, 1)` entry of `hjStepMatrix a` is `0`. -/
@[simp, grind =] theorem hjStepMatrix_one_one (a : ℤ) : hjStepMatrix a 1 1 = 0 := by rfl

/-- Every Hirzebruch–Jung step matrix has determinant `1`. -/
@[simp]
theorem det_hjStepMatrix (a : ℤ) : (hjStepMatrix a).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- The `2 × 2` **Hirzebruch–Jung transfer matrix** `(l.map hjStepMatrix).prod`. -/
def hjMatrix (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (l.map hjStepMatrix).prod

/-- Defining product formula for `hjMatrix`. -/
theorem hjMatrix_def (l : List ℤ) : hjMatrix l = (l.map hjStepMatrix).prod := by rfl

/-- The Hirzebruch–Jung transfer matrix of the empty list is the identity matrix. -/
@[simp, grind =] theorem hjMatrix_nil : hjMatrix [] = 1 := by rfl

/-- Transfer matrix of a singleton list `[a]`. -/
theorem hjMatrix_singleton (a : ℤ) : hjMatrix [a] = hjStepMatrix a := by simp [hjMatrix]

/-- Multiplicative cons recurrence for `hjMatrix`. -/
theorem hjMatrix_cons (a : ℤ) (l : List ℤ) :
    hjMatrix (a :: l) = hjStepMatrix a * hjMatrix l := by simp [hjMatrix]

/-- Multiplicativity of `hjMatrix` under list concatenation. -/
theorem hjMatrix_append (l₁ l₂ : List ℤ) :
    hjMatrix (l₁ ++ l₂) = hjMatrix l₁ * hjMatrix l₂ := by simp [hjMatrix, List.prod_append]

/-- Every Hirzebruch–Jung transfer matrix has determinant `1`. -/
@[simp]
theorem det_hjMatrix (l : List ℤ) : (hjMatrix l).det = 1 := by
  induction l with
  | nil => simp
  | cons a rest ih => rw [hjMatrix_cons, Matrix.det_mul, det_hjStepMatrix, ih, one_mul]

private lemma hjMatrix_col_zero_aux :
    ∀ l : List ℤ, hjMatrix l 0 0 = minusContinuant l ∧
      ∀ a : ℤ, hjMatrix (a :: l) 1 0 = minusContinuant l
  | [] => ⟨by simp, fun a ↦ by rw [hjMatrix_singleton]; simp⟩
  | [b] =>
    ⟨by rw [hjMatrix_singleton]; simp, fun a ↦ by
      rw [hjMatrix_cons, hjMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two]; simp⟩
  | b :: c :: rest => by
    obtain ⟨ih0, _⟩ := hjMatrix_col_zero_aux (c :: rest)
    have h10_cr : hjMatrix (c :: rest) 1 0 = minusContinuant rest :=
      (hjMatrix_col_zero_aux rest).2 c
    have h00_bc : hjMatrix (b :: c :: rest) 0 0 = minusContinuant (b :: c :: rest) := by
      rw [hjMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, hjStepMatrix_zero_zero, hjStepMatrix_zero_one, ih0, h10_cr,
        minusContinuant_cons_cons]
      ring
    refine ⟨h00_bc, fun a ↦ ?_⟩
    rw [hjMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; simp [h00_bc]

/-- The `(0, 0)` entry of `hjMatrix l` equals `minusContinuant l` for every integer list `l`. -/
@[simp, grind =]
theorem hjMatrix_zero_zero (l : List ℤ) : hjMatrix l 0 0 = minusContinuant l :=
  (hjMatrix_col_zero_aux l).1

/-- The `(1, 0)` entry of `hjMatrix (a :: rest)` equals `minusContinuant rest`. -/
@[simp, grind =]
theorem hjMatrix_cons_one_zero (a : ℤ) (rest : List ℤ) :
    hjMatrix (a :: rest) 1 0 = minusContinuant rest :=
  (hjMatrix_col_zero_aux rest).2 a

/-- Appending `z` places `-minusContinuant l` in entry `(0, 1)` of `hjMatrix (l ++ [z])`. -/
theorem hjMatrix_append_singleton_zero_one (l : List ℤ) (z : ℤ) :
    hjMatrix (l ++ [z]) 0 1 = -minusContinuant l := by
  rw [hjMatrix_append, hjMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two, hjMatrix_zero_zero]
  simp

/-- **Adjacent coprimality of minus continuants**: for any integer `a` and any integer list `rest`,
`minusContinuant (a :: rest)` and `minusContinuant rest` are coprime in `ℤ`. -/
theorem isCoprime_minusContinuant_cons (a : ℤ) (rest : List ℤ) :
    IsCoprime (minusContinuant (a :: rest)) (minusContinuant rest) := by
  have hdet := det_hjMatrix (a :: rest)
  rw [Matrix.det_fin_two, hjMatrix_zero_zero, hjMatrix_cons_one_zero] at hdet
  exact ⟨hjMatrix (a :: rest) 1 1, -hjMatrix (a :: rest) 0 1, by linarith⟩

private def hjSymmConj : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1

private lemma hjSymmConj_mul_self : hjSymmConj * hjSymmConj = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hjSymmConj, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hjSymmConj_step (a : ℤ) :
    hjSymmConj * (hjStepMatrix a).transpose * hjSymmConj = hjStepMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hjSymmConj, hjStepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hjMatrix_reverse_eq (l : List ℤ) :
    hjMatrix l.reverse = hjSymmConj * (hjMatrix l).transpose * hjSymmConj := by
  induction l with
  | nil => simp [hjSymmConj_mul_self]
  | cons a rest ih =>
    rw [List.reverse_cons, hjMatrix_append, hjMatrix_singleton, ih, hjMatrix_cons,
      Matrix.transpose_mul]
    calc hjSymmConj * (hjMatrix rest).transpose * hjSymmConj * hjStepMatrix a
        = hjSymmConj * (hjMatrix rest).transpose * hjSymmConj *
            (hjSymmConj * (hjStepMatrix a).transpose * hjSymmConj) := by rw [hjSymmConj_step]
      _ = hjSymmConj * (hjMatrix rest).transpose * (hjSymmConj * hjSymmConj) *
            (hjStepMatrix a).transpose * hjSymmConj := by simp only [Matrix.mul_assoc]
      _ = hjSymmConj * ((hjMatrix rest).transpose * (hjStepMatrix a).transpose) *
            hjSymmConj := by
              rw [hjSymmConj_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Reversal invariance of minus continuants**: reversing a list of integers preserves its minus
continuant. -/
@[simp]
theorem minusContinuant_reverse (l : List ℤ) :
    minusContinuant l.reverse = minusContinuant l := by
  rw [← hjMatrix_zero_zero l.reverse, ← hjMatrix_zero_zero l, hjMatrix_reverse_eq]
  simp [hjSymmConj, Matrix.mul_apply, Fin.sum_univ_two]

private lemma minusContinuant_pos_and_lt_aux :
    ∀ (rest : List ℤ), (∀ x ∈ rest, 2 ≤ x) →
      1 ≤ minusContinuant rest ∧
        ∀ a : ℤ, 2 ≤ a → minusContinuant rest < minusContinuant (a :: rest)
  | [], _ => ⟨le_rfl, fun a ha ↦ by simp; omega⟩
  | b :: rest', hrest => by
    have hb : 2 ≤ b := hrest b List.mem_cons_self
    have hrest' : ∀ x ∈ rest', 2 ≤ x := fun x hx ↦ hrest x (List.mem_cons_of_mem b hx)
    obtain ⟨h1, hlt⟩ := minusContinuant_pos_and_lt_aux rest' hrest'
    have hlt_b : minusContinuant rest' < minusContinuant (b :: rest') := hlt b hb
    refine ⟨by omega, fun a ha ↦ ?_⟩
    rw [minusContinuant_cons_cons]; nlinarith

/-- **Strict growth of minus continuants**: when `2 ≤ a` and every entry of `rest` is at least `2`,
prepending `a` strictly increases the minus continuant. -/
theorem minusContinuant_lt_cons {a : ℤ} {rest : List ℤ} (ha : 2 ≤ a)
    (hrest : ∀ x ∈ rest, 2 ≤ x) :
    minusContinuant rest < minusContinuant (a :: rest) :=
  (minusContinuant_pos_and_lt_aux rest hrest).2 a ha

/-- Every list of integers `≥ 2` has minus continuant at least `1`. -/
theorem one_le_minusContinuant {l : List ℤ} (hl : ∀ a ∈ l, 2 ≤ a) :
    1 ≤ minusContinuant l :=
  (minusContinuant_pos_and_lt_aux l hl).1

/-- Every list of integers `≥ 2` has strictly positive minus continuant. -/
theorem minusContinuant_pos {l : List ℤ} (hl : ∀ a ∈ l, 2 ≤ a) :
    0 < minusContinuant l :=
  lt_of_lt_of_le zero_lt_one (one_le_minusContinuant hl)

/-- **Linear lower bound on minus continuants**: if every entry of `l` is at least `2`, then
`(l.length : ℤ) + 1 ≤ minusContinuant l`. -/
theorem length_add_one_le_minusContinuant {l : List ℤ} (hl : ∀ a ∈ l, 2 ≤ a) :
    (l.length : ℤ) + 1 ≤ minusContinuant l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hlt := minusContinuant_lt_cons (hl a List.mem_cons_self)
      (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    have hih := ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega

/-- Sharpness of `length_add_one_le_minusContinuant`: the minus continuant of `n` copies of `2` is
`(n : ℤ) + 1`. -/
@[simp]
theorem minusContinuant_replicate_two :
    ∀ n : ℕ, minusContinuant (List.replicate n 2) = (n : ℤ) + 1
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih1 := minusContinuant_replicate_two (n + 1)
    have ih0 := minusContinuant_replicate_two n
    simp only [List.replicate_succ] at ih1 ⊢
    rw [minusContinuant_cons_cons, ih1, ih0]; push_cast; ring

/-- The rational **Hirzebruch–Jung continued fraction value** `[l]⁻ = K(l) / K(l.tail)`. -/
def hjFraction (l : List ℤ) : ℚ :=
  (minusContinuant l : ℚ) / (minusContinuant l.tail : ℚ)

/-- Defining ratio formula for `hjFraction`. -/
theorem hjFraction_def (l : List ℤ) :
    hjFraction l = (minusContinuant l : ℚ) / (minusContinuant l.tail : ℚ) := by rfl

/-- The Hirzebruch–Jung fraction of the empty list is `1`. -/
@[simp] theorem hjFraction_nil : hjFraction [] = 1 := by simp [hjFraction]

/-- The Hirzebruch–Jung fraction of a singleton list `[a]` is `(a : ℚ)`. -/
@[simp] theorem hjFraction_singleton (a : ℤ) : hjFraction [a] = (a : ℚ) := by simp [hjFraction]

/-- Every nonempty list of integers `≥ 2` evaluates to a Hirzebruch–Jung fraction `> 1`. -/
theorem one_lt_hjFraction {a : ℤ} {rest : List ℤ} (h : ∀ x ∈ a :: rest, 2 ≤ x) :
    1 < hjFraction (a :: rest) := by
  have ha : 2 ≤ a := h a List.mem_cons_self
  have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
  have hpos : (0 : ℚ) < (minusContinuant rest : ℚ) := by exact_mod_cast minusContinuant_pos hrest
  have hlt : (minusContinuant rest : ℚ) < (minusContinuant (a :: rest) : ℚ) := by
    exact_mod_cast minusContinuant_lt_cons ha hrest
  rw [hjFraction_def, List.tail_cons, one_lt_div hpos]; exact hlt

/-- Nonvanishing of `hjFraction` on nonempty lists of integers `≥ 2` (guarding inversion). -/
theorem hjFraction_ne_zero {a : ℤ} {rest : List ℤ} (h : ∀ x ∈ a :: rest, 2 ≤ x) :
    hjFraction (a :: rest) ≠ 0 :=
  ne_of_gt (lt_trans zero_lt_one (one_lt_hjFraction h))

/-- **Minus continued-fraction recurrence**: when every entry of `b :: rest` is at least `2` (so
both `minusContinuant (b :: rest)` and `hjFraction (b :: rest)` are strictly positive),
`hjFraction (a :: b :: rest) = a - (hjFraction (b :: rest))⁻¹`. -/
theorem hjFraction_cons_cons (a b : ℤ) (rest : List ℤ) (h : ∀ x ∈ b :: rest, 2 ≤ x) :
    hjFraction (a :: b :: rest) = (a : ℚ) - (hjFraction (b :: rest))⁻¹ := by
  have hden : (minusContinuant (b :: rest) : ℚ) ≠ 0 := by
    exact_mod_cast (minusContinuant_pos h).ne'
  rw [hjFraction_def, hjFraction_def, List.tail_cons, List.tail_cons, minusContinuant_cons_cons]
  push_cast; rw [sub_div, mul_div_cancel_right₀ _ hden, inv_div]

/-- **Ceiling-Euclidean Hirzebruch–Jung expansion** of `(p, q)`: when `0 < q < p`, sets
`a = (p + q - 1) / q` (`= ⌈p / q⌉`) and `r = a * q - p < q`, terminating with `[(a : ℤ)]` when
`r = 0` and recursing on `(q, r)` otherwise. -/
def hjExpand (p q : ℕ) : List ℤ :=
  if 0 < q ∧ q < p then
    let a := (p + q - 1) / q
    let r := a * q - p
    if r = 0 then [(a : ℤ)] else (a : ℤ) :: hjExpand q r
  else []
termination_by q
decreasing_by
  have := Nat.div_mul_le_self (p + q - 1) q
  omega

/-- Outside the domain `0 < q < p`, `hjExpand p q` returns `[]`. -/
theorem hjExpand_of_not_bounds {p q : ℕ} (h : ¬ (0 < q ∧ q < p)) : hjExpand p q = [] := by
  rw [hjExpand, ite_eq_right h]

/-- Unfolding step for `hjExpand p q` in the active domain `0 < q < p`. -/
theorem hjExpand_step {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    hjExpand p q =
      let a := (p + q - 1) / q
      let r := a * q - p
      if r = 0 then [(a : ℤ)] else (a : ℤ) :: hjExpand q r := by
  rw [hjExpand, ite_eq_left ⟨hq, hqp⟩]

private lemma ceiling_step_bounds {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    2 ≤ (p + q - 1) / q ∧
      p ≤ ((p + q - 1) / q) * q ∧
      ((p + q - 1) / q) * q - p < q := by
  have hmod : ((p + q - 1) / q) * q + (p + q - 1) % q = p + q - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (p + q - 1) q
  have hlt : (p + q - 1) % q < q := Nat.mod_lt (p + q - 1) hq
  have h2 : 2 ≤ (p + q - 1) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  exact ⟨h2, by omega, by omega⟩

private lemma hjExpand_spec_aux (p q : ℕ) (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    hjExpand p q ≠ [] ∧ (∀ x ∈ hjExpand p q, 2 ≤ x) ∧
      minusContinuant (hjExpand p q) = (p : ℤ) ∧
      minusContinuant (hjExpand p q).tail = (q : ℤ) := by
  induction q using Nat.strongRecOn generalizing p with
  | ind q ih =>
    rw [hjExpand_step hq hqp]; dsimp only
    obtain ⟨ha2, hple, hrlt⟩ := ceiling_step_bounds hq hqp
    set a := (p + q - 1) / q
    by_cases hr0 : a * q - p = 0
    · rw [ite_eq_left hr0]
      have hpaq : p = a * q := by omega
      have hq1 : q = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop ⟨a, by rw [hpaq, mul_comm]⟩ (dvd_refl q)
      subst hq1
      refine ⟨List.cons_ne_nil _ _, fun x hx ↦ ?_, by simp [hpaq], by simp⟩
      rw [List.mem_singleton.mp hx]; exact_mod_cast ha2
    · rw [ite_eq_right hr0]
      set r := a * q - p
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hpr : p + r = a * q := by omega
      have hcop' : Nat.Coprime q r := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hgcd : Nat.gcd q r ∣ p :=
          (Nat.dvd_add_iff_left (Nat.gcd_dvd_right q r)).mpr
            (hpr ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left q r) a)
        exact Nat.eq_one_of_dvd_coprimes hcop.symm (Nat.gcd_dvd_left q r) hgcd
      obtain ⟨hne, hmem, hK, hKtail⟩ := ih r hrlt q hrpos hrlt hcop'
      obtain ⟨b, s, hbs⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨List.cons_ne_nil _ _, fun x hx ↦ ?_, ?_, by simpa using hK⟩
      · rcases List.mem_cons.mp hx with rfl | hxs
        · exact_mod_cast ha2
        · exact hmem x hxs
      · rw [hbs] at hK hKtail ⊢
        simp only [List.tail_cons] at hKtail
        rw [minusContinuant_cons_cons, hK, hKtail]; omega

/-- For `0 < q < p` coprime, `hjExpand p q` is nonempty. -/
theorem hjExpand_ne_nil {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    hjExpand p q ≠ [] := (hjExpand_spec_aux p q hq hqp hcop).1

/-- Every coefficient produced by `hjExpand p q` (with `0 < q < p` coprime) is at least `2`. -/
theorem two_le_of_mem_hjExpand {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    {x : ℤ} (hx : x ∈ hjExpand p q) : 2 ≤ x := (hjExpand_spec_aux p q hq hqp hcop).2.1 x hx

/-- The minus continuant of `hjExpand p q` equals `p`. -/
theorem minusContinuant_hjExpand {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    minusContinuant (hjExpand p q) = (p : ℤ) := (hjExpand_spec_aux p q hq hqp hcop).2.2.1

/-- The minus continuant of `(hjExpand p q).tail` equals `q`. -/
theorem minusContinuant_tail_hjExpand {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    minusContinuant (hjExpand p q).tail = (q : ℤ) := (hjExpand_spec_aux p q hq hqp hcop).2.2.2

/-- `hjExpand p q` evaluates under `hjFraction` to `(p : ℚ) / (q : ℚ)`. -/
theorem hjFraction_hjExpand {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    hjFraction (hjExpand p q) = (p : ℚ) / (q : ℚ) := by
  rw [hjFraction_def, minusContinuant_hjExpand hq hqp hcop,
    minusContinuant_tail_hjExpand hq hqp hcop]
  push_cast; rfl

/-- **Injectivity of `(minusContinuant, minusContinuant ∘ List.tail)` on admissible lists**: two
nonempty lists of integers `≥ 2` having the same minus continuant and tail minus continuant are
equal. -/
theorem eq_of_minusContinuant_eq_of_two_le {l₁ l₂ : List ℤ}
    (hne₁ : l₁ ≠ []) (h₁ : ∀ x ∈ l₁, 2 ≤ x) (hne₂ : l₂ ≠ []) (h₂ : ∀ x ∈ l₂, 2 ≤ x)
    (hp : minusContinuant l₁ = minusContinuant l₂)
    (hq : minusContinuant l₁.tail = minusContinuant l₂.tail) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact absurd rfl hne₁
  | cons a₁ t₁ ih =>
    cases l₂ with
    | nil => exact absurd rfl hne₂
    | cons a₂ t₂ =>
      simp only [List.tail_cons] at hq
      have ht₁ : ∀ x ∈ t₁, 2 ≤ x := fun x hx ↦ h₁ x (List.mem_cons_of_mem a₁ hx)
      have ht₂ : ∀ x ∈ t₂, 2 ≤ x := fun x hx ↦ h₂ x (List.mem_cons_of_mem a₂ hx)
      cases t₁ with
      | nil =>
        cases t₂ with
        | nil => simpa using hp
        | cons b₂ s₂ =>
          have hs₂ : ∀ x ∈ s₂, 2 ≤ x := fun x hx ↦ ht₂ x (List.mem_cons_of_mem b₂ hx)
          have := one_le_minusContinuant hs₂
          have := minusContinuant_lt_cons (ht₂ b₂ List.mem_cons_self) hs₂
          rw [minusContinuant_nil] at hq; omega
      | cons b₁ s₁ =>
        cases t₂ with
        | nil =>
          have hs₁ : ∀ x ∈ s₁, 2 ≤ x := fun x hx ↦ ht₁ x (List.mem_cons_of_mem b₁ hx)
          have := one_le_minusContinuant hs₁
          have := minusContinuant_lt_cons (ht₁ b₁ List.mem_cons_self) hs₁
          rw [minusContinuant_nil] at hq; omega
        | cons b₂ s₂ =>
          have hs₁ : ∀ x ∈ s₁, 2 ≤ x := fun x hx ↦ ht₁ x (List.mem_cons_of_mem b₁ hx)
          have hs₂ : ∀ x ∈ s₂, 2 ≤ x := fun x hx ↦ ht₂ x (List.mem_cons_of_mem b₂ hx)
          have := one_le_minusContinuant hs₁
          have := minusContinuant_lt_cons (ht₁ b₁ List.mem_cons_self) hs₁
          have := one_le_minusContinuant hs₂
          have := minusContinuant_lt_cons (ht₂ b₂ List.mem_cons_self) hs₂
          rw [minusContinuant_cons_cons, minusContinuant_cons_cons, hq] at hp
          have ha_eq : a₁ = a₂ := by
            rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
            · exfalso; have : a₁ + 1 ≤ a₂ := by omega
              nlinarith
            · exact heq
            · exfalso; have : a₂ + 1 ≤ a₁ := by omega
              nlinarith
          subst ha_eq
          have hs_eq : minusContinuant s₁ = minusContinuant s₂ := by linarith
          rw [ih (List.cons_ne_nil _ _) ht₁ (List.cons_ne_nil _ _) ht₂ hq (by simpa using hs_eq)]

/-- **Injectivity of `hjFraction` on admissible lists**: `hjFraction` is injective on the set of
nonempty integer lists with all entries at least `2`. -/
theorem hjFraction_injOn :
    Set.InjOn hjFraction {l : List ℤ | l ≠ [] ∧ ∀ a ∈ l, 2 ≤ a} := by
  rintro l₁ ⟨hne₁, h₁⟩ l₂ ⟨hne₂, h₂⟩ hfrac
  obtain ⟨a₁, t₁, rfl⟩ := List.exists_cons_of_ne_nil hne₁
  obtain ⟨a₂, t₂, rfl⟩ := List.exists_cons_of_ne_nil hne₂
  have hQ₁ : 0 < minusContinuant t₁ :=
    minusContinuant_pos fun x hx ↦ h₁ x (List.mem_cons_of_mem a₁ hx)
  have hQ₂ : 0 < minusContinuant t₂ :=
    minusContinuant_pos fun x hx ↦ h₂ x (List.mem_cons_of_mem a₂ hx)
  have hP₁ : 0 < minusContinuant (a₁ :: t₁) := minusContinuant_pos h₁
  have hP₂ : 0 < minusContinuant (a₂ :: t₂) := minusContinuant_pos h₂
  rw [hjFraction_def, hjFraction_def, List.tail_cons, List.tail_cons,
    div_eq_div_iff (by exact_mod_cast hQ₁.ne') (by exact_mod_cast hQ₂.ne')] at hfrac
  have hmul : minusContinuant (a₁ :: t₁) * minusContinuant t₂ =
      minusContinuant (a₂ :: t₂) * minusContinuant t₁ := by exact_mod_cast hfrac
  have hp_eq : minusContinuant (a₁ :: t₁) = minusContinuant (a₂ :: t₂) :=
    Int.dvd_antisymm hP₁.le hP₂.le
      ((isCoprime_minusContinuant_cons a₁ t₁).dvd_of_dvd_mul_right ⟨minusContinuant t₂, hmul.symm⟩)
      ((isCoprime_minusContinuant_cons a₂ t₂).dvd_of_dvd_mul_right ⟨minusContinuant t₁, hmul⟩)
  have hq_eq : minusContinuant t₁ = minusContinuant t₂ :=
    mul_left_cancel₀ hP₁.ne' (hmul.trans (hp_eq ▸ rfl)).symm
  exact eq_of_minusContinuant_eq_of_two_le (List.cons_ne_nil _ _) h₁
    (List.cons_ne_nil _ _) h₂ hp_eq (by simpa using hq_eq)

/-- **Existence and uniqueness of Hirzebruch–Jung continuant representations**: for every coprime
pair `0 < q < p`, there is a unique nonempty list `l` of integers `≥ 2` such that
`minusContinuant l = p` and `minusContinuant l.tail = q`. -/
theorem existsUnique_minusContinuant_eq {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    ∃! l : List ℤ, l ≠ [] ∧ (∀ a ∈ l, 2 ≤ a) ∧ minusContinuant l = (p : ℤ) ∧
      minusContinuant l.tail = (q : ℤ) :=
  ⟨hjExpand p q, hjExpand_spec_aux p q hq hqp hcop, fun _ hl ↦
    eq_of_minusContinuant_eq_of_two_le hl.1 hl.2.1
      (hjExpand_ne_nil hq hqp hcop) (fun _ hx ↦ two_le_of_mem_hjExpand hq hqp hcop hx)
      (hl.2.2.1.trans (minusContinuant_hjExpand hq hqp hcop).symm)
      (hl.2.2.2.trans (minusContinuant_tail_hjExpand hq hqp hcop).symm)⟩

/-- **Existence and uniqueness of Hirzebruch–Jung rational expansions**: for every coprime pair
`0 < q < p`, there is a unique nonempty list `l` of integers `≥ 2` with
`hjFraction l = (p : ℚ) / (q : ℚ)`. -/
theorem existsUnique_hjFraction_eq {p q : ℕ} (hq : 0 < q) (hqp : q < p)
    (hcop : Nat.Coprime p q) :
    ∃! l : List ℤ, l ≠ [] ∧ (∀ a ∈ l, 2 ≤ a) ∧ hjFraction l = (p : ℚ) / (q : ℚ) :=
  ⟨hjExpand p q,
    ⟨hjExpand_ne_nil hq hqp hcop, fun _ hx ↦ two_le_of_mem_hjExpand hq hqp hcop hx,
      hjFraction_hjExpand hq hqp hcop⟩,
    fun _ hl ↦ hjFraction_injOn ⟨hl.1, hl.2.1⟩
      ⟨hjExpand_ne_nil hq hqp hcop, fun _ hx ↦ two_le_of_mem_hjExpand hq hqp hcop hx⟩
      (hl.2.2.trans (hjFraction_hjExpand hq hqp hcop).symm)⟩

/-! ### Part 3: Linear (Hirzebruch–Jung) Plumbings and the `Aₙ` Family -/

/-- The **linear (Hirzebruch–Jung) plumbing** on `Fin n` with vertex framing `w : Fin n → ℤ` and
underlying simple graph `SimpleGraph.pathGraph n`. -/
def linearPlumbing {n : ℕ} (w : Fin n → ℤ) : PlumbingGraph (Fin n) where
  toSimpleGraph := SimpleGraph.pathGraph n
  decidableAdj := inferInstance
  weight := w

/-- Structural definition of `linearPlumbing`. -/
theorem linearPlumbing_def {n : ℕ} (w : Fin n → ℤ) :
    linearPlumbing w = ⟨SimpleGraph.pathGraph n, inferInstance, w⟩ := by rfl

/-- The underlying simple graph of `linearPlumbing w` is `SimpleGraph.pathGraph n`. -/
theorem linearPlumbing_toSimpleGraph {n : ℕ} (w : Fin n → ℤ) :
    (linearPlumbing w).toSimpleGraph = SimpleGraph.pathGraph n := by rfl

/-- The vertex weight of `linearPlumbing w` at `i` is `w i`. -/
@[simp, grind =]
theorem linearPlumbing_weight {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    (linearPlumbing w).weight i = w i := by rfl

/-- Two vertices in `linearPlumbing w` are adjacent iff their indices differ by `1`. -/
@[simp, grind =]
theorem linearPlumbing_adj {n : ℕ} (w : Fin n → ℤ) (i j : Fin n) :
    (linearPlumbing w).toSimpleGraph.Adj i j ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
  exact SimpleGraph.pathGraph_adj

/-- The **`Aₙ` plumbing**: the linear plumbing on `n` spheres, each framed by `-2`. -/
def anPlumbing (n : ℕ) : PlumbingGraph (Fin n) := linearPlumbing (fun _ ↦ -2)

/-- Defining relation `anPlumbing n = linearPlumbing (fun _ ↦ -2)`. -/
theorem anPlumbing_def (n : ℕ) : anPlumbing n = linearPlumbing (fun _ ↦ -2) := by rfl

/-- The underlying simple graph of `anPlumbing n` is `SimpleGraph.pathGraph n`. -/
theorem anPlumbing_toSimpleGraph (n : ℕ) :
    (anPlumbing n).toSimpleGraph = SimpleGraph.pathGraph n := by rfl

/-- Every vertex of `anPlumbing n` has framing `-2`. -/
@[simp, grind =]
theorem anPlumbing_weight (n : ℕ) (i : Fin n) : (anPlumbing n).weight i = -2 := by rfl

/-- Two vertices in `anPlumbing n` are adjacent iff their indices differ by `1`. -/
@[simp, grind =]
theorem anPlumbing_adj {n : ℕ} (i j : Fin n) :
    (anPlumbing n).toSimpleGraph.Adj i j ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
  exact SimpleGraph.pathGraph_adj

/-- At `n = 2`, `anPlumbing 2` coincides with `TauCeti.a2Plumbing`. -/
@[simp]
theorem anPlumbing_two_eq_a2Plumbing : anPlumbing 2 = a2Plumbing := by
  refine PlumbingGraph.ext ?_ ?_
  · rw [anPlumbing_toSimpleGraph, SimpleGraph.pathGraph_two_eq_top]
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · have hM := a2Plumbing.intersectionMatrix_apply_of_ne (by decide : (0 : Fin 2) ≠ 1)
      rw [a2Plumbing_intersectionMatrix] at hM; simp at hM; simp [hM]
    · have hM := a2Plumbing.intersectionMatrix_apply_of_ne (by decide : (1 : Fin 2) ≠ 0)
      rw [a2Plumbing_intersectionMatrix] at hM; simp at hM; simp [hM]
    · simp
  · funext i; rw [anPlumbing_weight, a2Plumbing_weight]

/-- The underlying path graph of any linear plumbing is acyclic. -/
theorem linearPlumbing_isAcyclic {n : ℕ} (w : Fin n → ℤ) :
    (linearPlumbing w).toSimpleGraph.IsAcyclic := by
  rw [linearPlumbing_toSimpleGraph]; exact SimpleGraph.isAcyclic_pathGraph n

/-- The underlying graph of any linear plumbing is preconnected. -/
theorem linearPlumbing_preconnected {n : ℕ} (w : Fin n → ℤ) :
    (linearPlumbing w).toSimpleGraph.Preconnected := by
  rw [linearPlumbing_toSimpleGraph]; exact SimpleGraph.preconnected_pathGraph n

/-- When `0 < n`, the underlying graph of `linearPlumbing w` is connected. -/
theorem linearPlumbing_connected {n : ℕ} (w : Fin n → ℤ) (hn : 0 < n) :
    (linearPlumbing w).toSimpleGraph.Connected := by
  rw [linearPlumbing_toSimpleGraph, SimpleGraph.connected_pathGraph]; omega

/-- Every vertex of a linear plumbing has degree at most `2`. -/
theorem linearPlumbing_degree_le_two {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    (linearPlumbing w).toSimpleGraph.degree i ≤ 2 := by
  rw [← (linearPlumbing w).toSimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (linearPlumbing w).toSimpleGraph.neighborFinset i ⊆
      ({⟨i.val - 1, by omega⟩, ⟨min (i.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, linearPlumbing_adj] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have := j.isLt; omega
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The initial vertex `(i : ℕ) = 0` of a linear plumbing has degree at most `1`. -/
theorem linearPlumbing_degree_le_one_of_val_eq_zero {n : ℕ} (w : Fin n → ℤ) {i : Fin n}
    (hi : (i : ℕ) = 0) : (linearPlumbing w).toSimpleGraph.degree i ≤ 1 := by
  rw [← (linearPlumbing w).toSimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
  rw [SimpleGraph.mem_neighborFinset, linearPlumbing_adj] at hj₁ hj₂; ext; omega

/-- The terminal vertex `(i : ℕ) + 1 = n` of a linear plumbing has degree at most `1`. -/
theorem linearPlumbing_degree_le_one_of_val_add_one_eq {n : ℕ} (w : Fin n → ℤ) {i : Fin n}
    (hi : (i : ℕ) + 1 = n) : (linearPlumbing w).toSimpleGraph.degree i ≤ 1 := by
  rw [← (linearPlumbing w).toSimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
  rw [SimpleGraph.mem_neighborFinset, linearPlumbing_adj] at hj₁ hj₂
  have := j₁.isLt; have := j₂.isLt; ext; omega

/-- **Negative-definiteness of linear plumbings**: if every framing satisfies `w i ≤ -2`, then
`linearPlumbing w` is negative definite. -/
theorem linearPlumbing_isNegativeDefinite {n : ℕ} {w : Fin n → ℤ}
    (hw : ∀ i : Fin n, w i ≤ -2) : (linearPlumbing w).IsNegativeDefinite := by
  refine (linearPlumbing w).isNegativeDefinite_of_isAcyclic_of_degree_le_neg_weight
    (linearPlumbing_isAcyclic w) (fun i ↦ ?_) (fun i ↦ by simpa using hw i)
  have hdeg := linearPlumbing_degree_le_two w i
  have hwi := hw i
  simp only [linearPlumbing_weight]; omega

/-- Every `Aₙ` plumbing (`n : ℕ`) is negative definite. -/
theorem anPlumbing_isNegativeDefinite (n : ℕ) : (anPlumbing n).IsNegativeDefinite :=
  linearPlumbing_isNegativeDefinite fun _ ↦ le_rfl

private lemma neg_linearPlumbing_submatrix_succ {n : ℕ} (w : Fin (n + 1) → ℤ) :
    (-(linearPlumbing w).intersectionMatrix).submatrix Fin.succ Fin.succ =
      -(linearPlumbing (fun i : Fin n ↦ w i.succ)).intersectionMatrix := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.neg_apply, PlumbingGraph.intersectionMatrix_apply,
    Fin.succ_inj, linearPlumbing_weight, linearPlumbing_adj, Fin.val_succ]
  omega

private lemma neg_linearPlumbing_row_zero_succ_succ {n : ℕ} (w : Fin (n + 2) → ℤ) (k : Fin n) :
    (-(linearPlumbing w).intersectionMatrix) 0 k.succ.succ = 0 := by
  rw [Matrix.neg_apply, (linearPlumbing w).intersectionMatrix_apply_of_ne
    (Fin.succ_ne_zero _).symm]
  have hnot : ¬ (linearPlumbing w).toSimpleGraph.Adj 0 k.succ.succ := by
    rw [linearPlumbing_adj, Fin.val_zero, Fin.val_succ, Fin.val_succ]; omega
  rw [ite_eq_right hnot, neg_zero]

/-- **Determinant–continuant theorem for negated linear plumbing matrices**: for every `n : ℕ` and
every framing `w : Fin n → ℤ`, the determinant of `-(linearPlumbing w).intersectionMatrix` equals
`minusContinuant [ -w 0, -w 1, …, -w (n - 1) ]`. -/
theorem det_neg_linearPlumbing_intersectionMatrix :
    ∀ {n : ℕ} (w : Fin n → ℤ),
      (-(linearPlumbing w).intersectionMatrix).det =
        minusContinuant (List.ofFn (fun i : Fin n ↦ -w i))
  | 0, w => by simp
  | 1, w => by
    rw [Matrix.det_unique, Fin.default_eq_zero, Matrix.neg_apply,
      PlumbingGraph.intersectionMatrix_diag, linearPlumbing_weight]; simp
  | n + 2, w => by
    let A := -(linearPlumbing w).intersectionMatrix
    change A.det = _
    rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail : (∑ k : Fin n, (-1) ^ (k.succ.succ : ℕ) * A 0 k.succ.succ *
        (A.submatrix Fin.succ k.succ.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hAk : A 0 k.succ.succ = 0 := neg_linearPlumbing_row_zero_succ_succ w k
        rw [hAk]; ring
    rw [htail, add_zero]
    have h01_eq : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
    rw [h01_eq]
    have hA00 : A 0 0 = -w 0 := by simp [A]
    have hA01 : A 0 1 = -1 := by
      have hadj : (linearPlumbing w).toSimpleGraph.Adj 0 1 := by
        rw [linearPlumbing_adj]; left; rfl
      simp [A, (linearPlumbing w).intersectionMatrix_of_adj hadj]
    have hsub0 : A.submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
        -(linearPlumbing (fun i : Fin (n + 1) ↦ w i.succ)).intersectionMatrix := by
      rw [Fin.succAbove_zero]; exact neg_linearPlumbing_submatrix_succ w
    let B := A.submatrix Fin.succ (1 : Fin (n + 2)).succAbove
    have h10 : (1 : Fin (n + 2)).succAbove 0 = 0 := by ext; simp [Fin.succAbove]
    have hBdet : B.det =
        -(-(linearPlumbing (fun i : Fin n ↦ w i.succ.succ)).intersectionMatrix).det := by
      rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
      have hBtail : (∑ k : Fin n, (-1) ^ (k.succ : ℕ) * B k.succ 0 *
          (B.submatrix k.succ.succAbove Fin.succ).det) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hBk : B k.succ 0 = 0 := by
            change (-(linearPlumbing w).intersectionMatrix) k.succ.succ
              ((1 : Fin (n + 2)).succAbove 0) = 0
            rw [h10, Matrix.neg_apply, (linearPlumbing w).intersectionMatrix_isSymm.apply,
              ← Matrix.neg_apply]
            exact neg_linearPlumbing_row_zero_succ_succ w k
          rw [hBk]; ring
      rw [hBtail, add_zero]
      have hB00 : B 0 0 = -1 := by
        change A 1 ((1 : Fin (n + 2)).succAbove 0) = -1
        have hadj : (linearPlumbing w).toSimpleGraph.Adj 1 0 := by
          rw [linearPlumbing_adj]; right; rfl
        rw [h10]; simp [A, (linearPlumbing w).intersectionMatrix_of_adj hadj]
      have hBsub : B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
          -(linearPlumbing (fun i : Fin n ↦ w i.succ.succ)).intersectionMatrix := by
        ext r c; rw [Fin.succAbove_zero]
        change A r.succ.succ ((1 : Fin (n + 2)).succAbove c.succ) = _
        have h1s : (1 : Fin (n + 2)).succAbove c.succ = c.succ.succ := by
          ext; simp [Fin.succAbove]
        rw [h1s]
        have hstep1 := congrFun (congrFun (neg_linearPlumbing_submatrix_succ w) r.succ) c.succ
        have hstep2 := congrFun (congrFun
          (neg_linearPlumbing_submatrix_succ (fun i : Fin (n + 1) ↦ w i.succ)) r) c
        exact hstep1.trans hstep2
      rw [hB00, hBsub]; simp
    have ih1 := det_neg_linearPlumbing_intersectionMatrix (fun i : Fin (n + 1) ↦ w i.succ)
    have ih2 := det_neg_linearPlumbing_intersectionMatrix (fun i : Fin n ↦ w i.succ.succ)
    rw [hA00, hA01, hsub0, hBdet, ih1, ih2]
    simp only [List.ofFn_succ, minusContinuant_cons_cons, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one]
    ring

/-- **Determinant–continuant theorem for linear plumbing matrices**: for every `n : ℕ` and every
framing `w : Fin n → ℤ`,
`det (linearPlumbing w).intersectionMatrix = (-1) ^ n * minusContinuant (List.ofFn (-w))`. -/
theorem det_linearPlumbing_intersectionMatrix {n : ℕ} (w : Fin n → ℤ) :
    (linearPlumbing w).intersectionMatrix.det =
      (-1) ^ n * minusContinuant (List.ofFn (fun i : Fin n ↦ -w i)) := by
  have hneg : (linearPlumbing w).intersectionMatrix =
      -(-(linearPlumbing w).intersectionMatrix) := (neg_neg _).symm
  rw [hneg, Matrix.det_neg, Fintype.card_fin, det_neg_linearPlumbing_intersectionMatrix]

/-- The negated intersection matrix of `anPlumbing n` (the `Aₙ` Cartan matrix) has determinant
`n + 1`. -/
@[simp]
theorem det_neg_anPlumbing_intersectionMatrix (n : ℕ) :
    (-(anPlumbing n).intersectionMatrix).det = (n : ℤ) + 1 := by
  rw [anPlumbing_def, det_neg_linearPlumbing_intersectionMatrix]
  have hlist : List.ofFn (fun _ : Fin n ↦ -(-2 : ℤ)) = List.replicate n 2 := by
    simp [List.ofFn_const]
  rw [hlist, minusContinuant_replicate_two]

/-- The intersection matrix of `anPlumbing n` has determinant `(-1) ^ n * (n + 1)`. -/
@[simp]
theorem det_anPlumbing_intersectionMatrix (n : ℕ) :
    (anPlumbing n).intersectionMatrix.det = (-1) ^ n * ((n : ℤ) + 1) := by
  rw [anPlumbing_def, det_linearPlumbing_intersectionMatrix]
  have hlist : List.ofFn (fun _ : Fin n ↦ -(-2 : ℤ)) = List.replicate n 2 := by
    simp [List.ofFn_const]
  rw [hlist, minusContinuant_replicate_two]

end TauCeti
