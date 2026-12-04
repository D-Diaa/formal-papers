/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.Rigidity
public import PaperLib.LinearAlgebra.Matrix.Rigidity

import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valiant Depth Reduction, Depth-2 Linear Circuits, and Superlinear Lower Bounds

This module connects Valiant's matrix rigidity framework to both shallow (depth-`2`) affine linear
circuits and logarithmic-depth fan-in-`2` linear circuits over a field `F`, establishing
quantitative rigidity upper bounds from decompositions `M = B * C + S`, cut-set and bounded-fan-out
rigidity bounds for depth-`2` circuits, Valiant's depth-reduction rigidity criterion in logarithmic
depth, and superlinear `Ω(n log log n)` circuit size lower bounds from linear-rank polynomial
rigidity, all under standard Lean axioms.

## Main definitions

* `PaperLib.Circuit.directInputs`: the set of primary inputs feeding an output slot directly (not
  routed through a chosen cut set `T` of internal gates).

## Main results

* `PaperLib.Circuit.rigidity_le_supportCard_of_eq_mul_add`,
  `PaperLib.Circuit.rowColumnRigidity_le_maxRowColSupport_of_eq_mul_add`,
  `PaperLib.Circuit.rigidity_le_mul_card_of_eq_mul_add`,
  `PaperLib.Circuit.rigidity_le_card_mul_of_eq_mul_add`: rigidity and row–column rigidity upper
  bounds from decompositions `M = B * C + S` with `|k| ≤ r` and bounded column or row support.
* `PaperLib.Circuit.directInputs_def`, `PaperLib.Circuit.mem_directInputs`: definitional equation
  and membership characterization of `directInputs`.
* `PaperLib.Circuit.rigidity_le_of_shallow_cut`,
  `PaperLib.Circuit.rigidity_le_of_depth_le_two`,
  `PaperLib.Circuit.rigidity_le_mul_card_of_depth_le_two`: rigidity upper bounds for affine
  circuits via cut sets and depth-`≤ 2` bounded direct fan-out.
* `PaperLib.Circuit.rigidity_le_of_depth_lt_two_pow`,
  `PaperLib.Circuit.rigidity_le_of_log_depth`: Valiant's depth-reduction rigidity criterion for
  fan-in-`2` affine circuits of depth `< 2 ^ D` and `≤ C * Nat.log 2 n`.
* `PaperLib.Circuit.mul_log_log_lt_size_of_rpow`,
  `PaperLib.Circuit.superlinear_size_of_rpow_rigidity`,
  `PaperLib.Circuit.isValiantRigidSeq_of_linear_rpow_rigidity`: explicit `Ω(n log log n)` and
  asymptotic superlinear circuit size lower bounds and Valiant-rigidity from linear-rank
  polynomial rigidity.

## References

* L. G. Valiant, *Graph-theoretic arguments in low-level complexity*, in *Mathematical Foundations
  of Computer Science (MFCS 1977)*, Lecture Notes in Computer Science **53**, Springer (1977),
  162–176, `doi:10.1007/3-540-08353-7_135`.
* S. V. Lokam, *Complexity lower bounds using linear algebra*, Foundations and Trends in
  Theoretical Computer Science **4** (2009), No. 1–2, 1–155, `doi:10.1561/0400000011`.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), ISBN 978-0-521-42426-4.
-/

public section

namespace PaperLib.Circuit

open Cslib.Circuits PaperLib.Matrix
open scoped _root_.Matrix

/-! ### 1. Depth-2 matrix decompositions `M = B * C + S` -/

section MatrixDecomp

private lemma rank_sub_le_of_eq_mul_add {m n k F : Type*}
    [Fintype n] [Fintype k] [Field F]
    {M S : Matrix m n F} {B : Matrix m k F} {C : Matrix k n F} {r : ℕ}
    (hM : M = B * C + S) (hr : Fintype.card k ≤ r) :
    (M - S).rank ≤ r := by
  have hsub : M - S = B * C := sub_eq_of_eq_add hM
  rw [hsub]
  exact (Matrix.rank_mul_le_right B C).trans ((Matrix.rank_le_card_height C).trans hr)

private lemma supportCard_eq_sum_colSupportCount {m n R : Type*}
    [Fintype m] [Fintype n] [Zero R] (A : Matrix m n R) :
    supportCard A = ∑ j : n, colSupportCount A j := by
  classical
  rw [supportCard_eq_card_filter, Finset.card_filter]
  have hcol : ∀ j : n, colSupportCount A j = ∑ i : m, if A i j ≠ 0 then 1 else 0 := by
    intro j
    rw [colSupportCount_eq_card_filter A j, Finset.card_filter]
  simp_rw [hcol]
  exact Fintype.sum_prod_type_right (fun p : m × n ↦ if A p.1 p.2 ≠ 0 then (1 : ℕ) else 0)

/-- If `M = B * C + S` with intermediate dimension `|k| ≤ r`, then `M.rigidity r` is at most
`supportCard S`. -/
theorem rigidity_le_supportCard_of_eq_mul_add {m n k F : Type*}
    [Fintype m] [Fintype n] [Fintype k] [Field F]
    {M S : Matrix m n F} {B : Matrix m k F} {C : Matrix k n F} {r : ℕ}
    (hM : M = B * C + S) (hr : Fintype.card k ≤ r) :
    M.rigidity r ≤ supportCard S :=
  rigidity_le_supportCard_of_rank_le (rank_sub_le_of_eq_mul_add hM hr)

/-- If `M = B * C + S` with intermediate dimension `|k| ≤ r`, then `rowColumnRigidity M r` is at
most `maxRowColSupport S`. -/
theorem rowColumnRigidity_le_maxRowColSupport_of_eq_mul_add {m n k F : Type*}
    [Fintype m] [Fintype n] [Fintype k] [Field F]
    {M S : Matrix m n F} {B : Matrix m k F} {C : Matrix k n F} {r : ℕ}
    (hM : M = B * C + S) (hr : Fintype.card k ≤ r) :
    rowColumnRigidity M r ≤ maxRowColSupport S :=
  rowColumnRigidity_le_of_rank_le (rank_sub_le_of_eq_mul_add hM hr)

/-- If `M = B * C + S` with `|k| ≤ r` and every column of `S` has at most `d` nonzero entries,
then `M.rigidity r ≤ d * |n|`. -/
theorem rigidity_le_mul_card_of_eq_mul_add {m n k F : Type*}
    [Fintype m] [Fintype n] [Fintype k] [Field F]
    {M S : Matrix m n F} {B : Matrix m k F} {C : Matrix k n F} {r d : ℕ}
    (hM : M = B * C + S) (hr : Fintype.card k ≤ r)
    (hcol : ∀ j : n, colSupportCount S j ≤ d) :
    M.rigidity r ≤ d * Fintype.card n := by
  refine (rigidity_le_supportCard_of_eq_mul_add hM hr).trans ?_
  rw [supportCard_eq_sum_colSupportCount]
  calc ∑ j : n, colSupportCount S j ≤ ∑ _j : n, d := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = Fintype.card n * d := by simp
    _ = d * Fintype.card n := mul_comm _ _

/-- If `M = B * C + S` with `|k| ≤ r` and every row of `S` has at most `d` nonzero entries,
then `M.rigidity r ≤ |m| * d`. -/
theorem rigidity_le_card_mul_of_eq_mul_add {m n k F : Type*}
    [Fintype m] [Fintype n] [Fintype k] [Field F]
    {M S : Matrix m n F} {B : Matrix m k F} {C : Matrix k n F} {r d : ℕ}
    (hM : M = B * C + S) (hr : Fintype.card k ≤ r)
    (hrow : ∀ i : m, rowSupportCount S i ≤ d) :
    M.rigidity r ≤ Fintype.card m * d := by
  refine (rigidity_le_supportCard_of_eq_mul_add hM hr).trans ?_
  rw [supportCard_eq_sum_rowSupportCount]
  calc ∑ i : m, rowSupportCount S i ≤ ∑ _i : m, d := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = Fintype.card m * d := by simp

end MatrixDecomp

/-! ### 2. Direct input wires and depth-2 affine circuit rigidity bounds -/

section ShallowCircuit

/-- The primary input indices feeding output slot `o` directly (not via the cut set `T` of
internal gates). If output `o` is an input wire `x_j`, this is `{j}`; if output `o` is an
internal gate `k ∉ T`, this is the set of inputs `j` directly read by `k`; if `k ∈ T`, this is
`∅`. -/
@[expose]
def directInputs {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (T : Finset (Fin c.size)) (o : Fin m) : Finset (Fin n) :=
  match c.outputs o with
  | .input j => {j}
  | .gate k =>
    if k ∈ T then ∅
    else Finset.univ.filter fun j : Fin n ↦
      ∃ a : Fin (σ.Arity (c.program.lines k).op), (c.program.lines k).wires a = .input j

/-- Definitional equation for `directInputs`. -/
theorem directInputs_def {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (T : Finset (Fin c.size)) (o : Fin m) :
    directInputs c T o =
      match c.outputs o with
      | .input j => {j}
      | .gate k =>
        if k ∈ T then ∅
        else Finset.univ.filter fun j : Fin n ↦
          ∃ a : Fin (σ.Arity (c.program.lines k).op), (c.program.lines k).wires a = .input j :=
  rfl

/-- Membership characterization for `directInputs`. -/
theorem mem_directInputs {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (T : Finset (Fin c.size)) (o : Fin m) (j : Fin n) :
    j ∈ directInputs c T o ↔
      c.outputs o = .input j ∨
        ∃ k : Fin c.size, c.outputs o = .gate k ∧ k ∉ T ∧
          ∃ a : Fin (σ.Arity (c.program.lines k).op), (c.program.lines k).wires a = .input j := by
  rw [directInputs_def]
  cases h : c.outputs o with
  | input j₀ =>
    simp only [Finset.mem_singleton, Wire.input.injEq, reduceCtorEq, false_and, exists_false,
      or_false]
    exact eq_comm
  | gate k =>
    by_cases hk : k ∈ T
    · simp [hk]
    · simp only [hk, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq,
        Wire.gate.injEq, false_or]
      constructor
      · intro ⟨a, ha⟩
        exact ⟨k, rfl, hk, a, ha⟩
      · rintro ⟨k', hk', _, a, ha⟩
        cases hk'
        exact ⟨a, ha⟩

private noncomputable def wireCoeff {F : Type*} [Field F] {n g : ℕ}
    (p : Program (affineSignature F) n g) (w : Wire n g) (j : Fin n) : F :=
  p.trace (affineInterpretation F) (Pi.single j 1) w - p.trace (affineInterpretation F) 0 w

private lemma wireCoeff_input {F : Type*} [Field F] {n g : ℕ}
    (p : Program (affineSignature F) n g) (i j : Fin n) :
    wireCoeff p (.input i) j = if j = i then 1 else 0 := by
  simp [wireCoeff, Program.trace_input, Pi.single_apply, eq_comm]

private lemma wireCoeff_gate {F : Type*} [Field F] {n g : ℕ}
    (p : Program (affineSignature F) n g) (k : Fin g) (j : Fin n) :
    wireCoeff p (.gate k) j =
      ∑ a : Fin ((affineSignature F).Arity (p.lines k).op),
        (p.lines k).op.2.1 a * wireCoeff p ((p.lines k).wires a) j := by
  simp only [wireCoeff, Program.trace_gate, affineInterpretation]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (mul_sub _ _ _).symm

private lemma wireCoeff_outputs {F : Type*} [Field F] {n m : ℕ}
    {c : Circuit (affineSignature F) n m} {M : Matrix (Fin m) (Fin n) F}
    (hc : c.Computes (affineInterpretation F) (M *ᵥ ·)) (o : Fin m) (j : Fin n) :
    wireCoeff c.program (c.outputs o) j = M o j := by
  have h1 := congrFun (hc (Pi.single j 1)) o
  have h0 := congrFun (hc 0) o
  simp only [Circuit.eval, Function.comp_apply, Matrix.mulVec_zero, Pi.zero_apply] at h0 h1
  rw [wireCoeff, h1, h0, Matrix.mulVec_single_one, sub_zero, Matrix.col_apply]

private lemma exists_eq_mul_add_of_shallow_cut {F : Type*} [Field F] {n m : ℕ}
    {c : Circuit (affineSignature F) n m} {M : Matrix (Fin m) (Fin n) F}
    (hc : c.Computes (affineInterpretation F) (M *ᵥ ·))
    (T : Finset (Fin c.size))
    (hcut : ∀ (o : Fin m) (k : Fin c.size), c.outputs o = .gate k → k ∉ T →
      ∀ (a : Fin ((affineSignature F).Arity (c.program.lines k).op)) (g : Fin c.size),
        (c.program.lines k).wires a = .gate g → g ∈ T) :
    ∃ (B : Matrix (Fin m) T F) (C : Matrix T (Fin n) F) (S : Matrix (Fin m) (Fin n) F),
      M = B * C + S ∧ ∀ (o : Fin m) (j : Fin n), j ∉ directInputs c T o → S o j = 0 := by
  classical
  let C : Matrix T (Fin n) F := Matrix.of fun g j ↦ wireCoeff c.program (.gate g.1) j
  let B : Matrix (Fin m) T F := Matrix.of fun o g ↦
    match c.outputs o with
    | .input _ => 0
    | .gate k =>
      if k ∈ T then (if g.1 = k then 1 else 0)
      else ∑ a ∈ Finset.univ.filter fun a ↦ (c.program.lines k).wires a = .gate g.1,
        (c.program.lines k).op.2.1 a
  let S : Matrix (Fin m) (Fin n) F := Matrix.of fun o j ↦
    match c.outputs o with
    | .input i => if j = i then 1 else 0
    | .gate k =>
      if k ∈ T then 0
      else ∑ a ∈ Finset.univ.filter fun a ↦ (c.program.lines k).wires a = .input j,
        (c.program.lines k).op.2.1 a
  refine ⟨B, C, S, ?_, ?_⟩
  · ext o j
    rw [Matrix.add_apply, Matrix.mul_apply, ← wireCoeff_outputs hc o j]
    cases ho : c.outputs o with
    | input i =>
      simp only [B, S, Matrix.of_apply, ho, zero_mul, Finset.sum_const_zero, zero_add]
      exact wireCoeff_input c.program i j
    | gate k =>
      by_cases hk : k ∈ T
      · simp only [B, C, S, Matrix.of_apply, ho, hk, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro g _ hg
          have hne : g.1 ≠ k := fun h ↦ hg (Subtype.ext h)
          simp [hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · rw [wireCoeff_gate]
        simp only [B, C, S, Matrix.of_apply, ho, hk, ↓reduceIte]
        have hsplit : ∀ a : Fin ((affineSignature F).Arity (c.program.lines k).op),
            (c.program.lines k).op.2.1 a * wireCoeff c.program ((c.program.lines k).wires a) j =
              (∑ g : T, if (c.program.lines k).wires a = .gate g.1 then
                (c.program.lines k).op.2.1 a * C g j else 0) +
              (if (c.program.lines k).wires a = .input j then
                (c.program.lines k).op.2.1 a else 0) := by
          intro a
          cases hwa : (c.program.lines k).wires a with
          | input i =>
            rw [wireCoeff_input]
            have hleft : (∑ g : T, if (Wire.input i : Wire n c.size) = .gate g.1 then
                (c.program.lines k).op.2.1 a * C g j else 0) = 0 := by
              refine Finset.sum_eq_zero fun g _ ↦ ?_
              simp
            rw [hleft, zero_add]
            by_cases hij : j = i
            · subst hij
              simp
            · have hne : (Wire.input i : Wire n c.size) ≠ .input j := by
                intro h
                exact hij (Wire.input.inj h).symm
              simp [hij, hne]
          | gate g =>
            have hgT : g ∈ T := hcut o k ho hk a g hwa
            have hright : (if (Wire.gate g : Wire n c.size) = .input j then
                (c.program.lines k).op.2.1 a else 0) = 0 := by simp
            rw [hright, add_zero]
            rw [Finset.sum_eq_single ⟨g, hgT⟩]
            · simp [C]
            · intro g' _ hg'
              have hne : g ≠ g'.1 := fun h ↦ hg' (Subtype.ext h.symm)
              simp [hne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs with h
          · simp [C]
          · simp
        · rw [Finset.sum_filter]
  · intro o j hj
    rw [mem_directInputs] at hj
    push Not at hj
    rcases hj with ⟨hj_in, hj_gate⟩
    simp only [S, Matrix.of_apply]
    cases ho : c.outputs o with
    | input i =>
      have hij : j ≠ i := fun h ↦ hj_in (by rw [ho, h])
      simp [hij]
    | gate k =>
      by_cases hk : k ∈ T
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        exfalso
        rw [Finset.mem_filter] at ha
        exact hj_gate k ho hk a ha.2

/-- **Shallow-cut rigidity bound for affine circuits**: if every internal gate read by an output
gate `k ∉ T` belongs to `T`, then `M.rigidity T.card ≤ ∑ o, (directInputs c T o).card`. -/
theorem rigidity_le_of_shallow_cut {F : Type*} [Field F] {n m : ℕ}
    {c : Circuit (affineSignature F) n m} {M : Matrix (Fin m) (Fin n) F}
    (hc : c.Computes (affineInterpretation F) (M *ᵥ ·))
    (T : Finset (Fin c.size))
    (hcut : ∀ (o : Fin m) (k : Fin c.size), c.outputs o = .gate k → k ∉ T →
      ∀ (a : Fin ((affineSignature F).Arity (c.program.lines k).op)) (g : Fin c.size),
        (c.program.lines k).wires a = .gate g → g ∈ T) :
    M.rigidity T.card ≤ ∑ o : Fin m, (directInputs c T o).card := by
  classical
  obtain ⟨B, C, S, hM, hS⟩ := exists_eq_mul_add_of_shallow_cut hc T hcut
  refine (rigidity_le_supportCard_of_eq_mul_add hM (by simp)).trans ?_
  rw [supportCard_eq_sum_rowSupportCount]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  rw [rowSupportCount_eq_card_filter]
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  by_contra hnot
  exact hj.2 (hS o j hnot)

private lemma depth_one_of_depth_le_two {σ : Signature} {n m : ℕ}
    {c : Circuit σ n m} (hdepth : c.depth ≤ 2)
    {o : Fin m} {k : Fin c.size} (ho : c.outputs o = .gate k)
    (a : Fin (σ.Arity (c.program.lines k).op)) {g : Fin c.size}
    (ha : (c.program.lines k).wires a = .gate g) :
    c.program.depths g = 1 := by
  have hk_depth : c.program.depths k ≤ 2 := by
    have hout := c.outputDepths_le_depth o
    rw [Circuit.outputDepths, Function.comp_apply, ho, Program.wireDepths_gateWire] at hout
    exact hout.trans hdepth
  have hg_lt : c.program.depths g < c.program.depths k := by
    have hlt := c.program.wireDepths_lines_lt k a
    rwa [ha, Program.wireDepths_gateWire] at hlt
  have hg_pos : 0 < c.program.depths g := c.program.depths_pos g
  omega

/-- **Depth-2 affine circuit rigidity bound**: if `c.depth ≤ 2` and `T` contains all depth-`1`
internal gates of `c`, then `M.rigidity T.card ≤ ∑ o, (directInputs c T o).card`. -/
theorem rigidity_le_of_depth_le_two {F : Type*} [Field F] {n m : ℕ}
    {c : Circuit (affineSignature F) n m} {M : Matrix (Fin m) (Fin n) F}
    (hc : c.Computes (affineInterpretation F) (M *ᵥ ·))
    (hdepth : c.depth ≤ 2)
    (T : Finset (Fin c.size))
    (hT : ∀ g : Fin c.size, c.program.depths g = 1 → g ∈ T) :
    M.rigidity T.card ≤ ∑ o : Fin m, (directInputs c T o).card :=
  rigidity_le_of_shallow_cut hc T fun _ _ ho _ a g ha ↦
    hT g (depth_one_of_depth_le_two hdepth ho a ha)

/-- **Bounded direct-fan-out rigidity bound for depth-2 affine circuits**: if `c.depth ≤ 2`, `T`
contains all depth-`1` internal gates, and each primary input `j` feeds at most `d` direct output
slots, then `M.rigidity T.card ≤ d * n`. -/
theorem rigidity_le_mul_card_of_depth_le_two {F : Type*} [Field F] {n m d : ℕ}
    {c : Circuit (affineSignature F) n m} {M : Matrix (Fin m) (Fin n) F}
    (hc : c.Computes (affineInterpretation F) (M *ᵥ ·))
    (hdepth : c.depth ≤ 2)
    (T : Finset (Fin c.size))
    (hT : ∀ g : Fin c.size, c.program.depths g = 1 → g ∈ T)
    (hfanout : ∀ j : Fin n,
      (Finset.univ.filter fun o : Fin m ↦ j ∈ directInputs c T o).card ≤ d) :
    M.rigidity T.card ≤ d * n := by
  refine (rigidity_le_of_depth_le_two hc hdepth T hT).trans ?_
  have hsum : ∑ o : Fin m, (directInputs c T o).card =
      ∑ j : Fin n, (Finset.univ.filter fun o : Fin m ↦ j ∈ directInputs c T o).card := by
    have h1 : ∀ o : Fin m, (directInputs c T o).card =
        ∑ j : Fin n, if j ∈ directInputs c T o then 1 else 0 := by
      intro o
      rw [← Finset.card_filter]
      congr 1
      ext j
      simp
    have h2 : ∀ j : Fin n,
        (Finset.univ.filter fun o : Fin m ↦ j ∈ directInputs c T o).card =
          ∑ o : Fin m, if j ∈ directInputs c T o then 1 else 0 := by
      intro j
      rw [Finset.card_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hsum]
  calc ∑ j : Fin n, (Finset.univ.filter fun o : Fin m ↦ j ∈ directInputs c T o).card
      ≤ ∑ _j : Fin n, d := Finset.sum_le_sum fun j _ ↦ hfanout j
    _ = n * d := by simp
    _ = d * n := mul_comm _ _

end ShallowCircuit

/-! ### 3. Valiant depth reduction and superlinear lower bounds -/

section ValiantDepthReduction

/-- **Valiant's depth-reduction rigidity criterion**: if a fan-in-`2` affine circuit `c` computes
`x ↦ M *ᵥ x` with `c.depth < 2 ^ D` and `t ≤ D`, then
`M.rigidity (2 * t * c.size / D) ≤ m * 2 ^ (2 ^ (D - t))`. -/
theorem rigidity_le_of_depth_lt_two_pow {F : Type*} [Field F] {n m D t : ℕ}
    {c : Circuit (affineSignature F) n m} {M : Matrix (Fin m) (Fin n) F}
    (hc : c.Computes (affineInterpretation F) (M *ᵥ ·))
    (hfan : c.FanInAtMost 2) (hdepth : c.depth < 2 ^ D) (htD : t ≤ D) :
    M.rigidity (2 * t * c.size / D) ≤ m * 2 ^ (2 ^ (D - t)) :=
  hc.rigidity_le hfan hdepth htD

/-- **Logarithmic-depth rigidity criterion**: for `c.depth ≤ C * Nat.log 2 n`, setting
`D = Nat.log 2 (C * Nat.log 2 n) + 1` gives `c.depth < 2 ^ D` (and `2 ^ D ≤ 2 * C * Nat.log 2 n`
when `2 ≤ n` and `1 ≤ C`), yielding `M.rigidity (2 * t * c.size / D) ≤ m * 2 ^ (2 ^ (D - t))`
for every `t ≤ D`. -/
theorem rigidity_le_of_log_depth {F : Type*} [Field F] {n m C t : ℕ}
    {c : Circuit (affineSignature F) n m} {M : Matrix (Fin m) (Fin n) F}
    (hc : c.Computes (affineInterpretation F) (M *ᵥ ·))
    (hfan : c.FanInAtMost 2)
    (hdepth : c.depth ≤ C * Nat.log 2 n)
    (ht : t ≤ Nat.log 2 (C * Nat.log 2 n) + 1) :
    M.rigidity (2 * t * c.size / (Nat.log 2 (C * Nat.log 2 n) + 1)) ≤
      m * 2 ^ (2 ^ (Nat.log 2 (C * Nat.log 2 n) + 1 - t)) :=
  rigidity_le_of_depth_lt_two_pow hc hfan
    (hdepth.trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)) ht

/-- **Explicit `Ω(n log log n)` lower bound from polynomial rigidity**: if `2 ^ (2 * k) ≤ n` and
`(n : ℝ) ^ (1 + 1 / (k : ℝ)) < (A.rigidity (n / e) : ℝ)` for `C, k, e ≥ 1`, then any fan-in-`2`
affine circuit `c` computing `x ↦ A *ᵥ x` in depth `≤ C * Nat.log 2 n` satisfies
`n * (Nat.log 2 (Nat.log 2 n) + 1) < 2 * e * (Nat.log 2 (2 * C * k) + 1) * c.size`. -/
theorem mul_log_log_lt_size_of_rpow {F : Type*} [Field F] {n C k e : ℕ}
    (hC : 0 < C) (hk : 0 < k) (he : 0 < e)
    {A : Matrix (Fin n) (Fin n) F} (hn : 2 ^ (2 * k) ≤ n)
    (hrig : (n : ℝ) ^ (1 + 1 / (k : ℝ)) < (A.rigidity (n / e) : ℝ))
    {c : Circuit (affineSignature F) n n}
    (hc : c.Computes (affineInterpretation F) (A *ᵥ ·))
    (hfan : c.FanInAtMost 2) (hdepth : c.depth ≤ C * Nat.log 2 n) :
    n * (Nat.log 2 (Nat.log 2 n) + 1) < 2 * e * (Nat.log 2 (2 * C * k) + 1) * c.size := by
  have hn_pos : 0 < n := (Nat.two_pow_pos (2 * k)).trans_le hn
  have hlog_ge : 2 * k ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le one_lt_two hn_pos.ne').2 hn
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hpow_nat : (2 ^ (Nat.log 2 n / k)) ^ k ≤ n := by
    rw [← pow_mul]
    calc 2 ^ (Nat.log 2 n / k * k) ≤ 2 ^ Nat.log 2 n :=
          Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ _)
      _ ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hpow_real : ((2 ^ (Nat.log 2 n / k) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) := by
    have hnonneg : (0 : ℝ) ≤ (2 ^ (Nat.log 2 n / k) : ℕ) := Nat.cast_nonneg _
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hpow_le : (((2 ^ (Nat.log 2 n / k) : ℕ) : ℝ) ^ k) ≤
        ((n : ℝ) ^ (1 / (k : ℝ))) ^ k := by
      have hnat : ((2 ^ (Nat.log 2 n / k) : ℕ) : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hpow_nat
      have hrpow : ((n : ℝ) ^ (1 / (k : ℝ))) ^ k = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg, one_div_mul_cancel hk_ne,
          Real.rpow_one]
      exact calc ((2 ^ (Nat.log 2 n / k) : ℕ) : ℝ) ^ k ≤ (n : ℝ) := hnat
        _ = ((n : ℝ) ^ (1 / (k : ℝ))) ^ k := hrpow.symm
    exact le_of_pow_le_pow_left₀ hk.ne' (Real.rpow_nonneg hn_nonneg _) hpow_le
  have hmul_real : ((n * 2 ^ (Nat.log 2 n / k) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_mul, Real.rpow_add (Nat.cast_pos.2 hn_pos), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hpow_real hn_nonneg
  have hrig_nat : n * 2 ^ (Nat.log 2 n / k) < A.rigidity (n / e) := by
    exact_mod_cast hmul_real.trans_lt hrig
  exact hc.mul_log_log_lt_size hC hk he hlog_ge hrig_nat hfan hdepth

/-- **Superlinear circuit size lower bound from linear-rank polynomial rigidity**: if `d m → ∞`
and `R_F(A_m, ⌊ε * d_m⌋) ≥ d_m ^ (1 + δ)` eventually for some `ε, δ > 0`, then for every depth
constant `C ≥ 1`, every family of fan-in-`2` affine circuits computing `x ↦ A_m *ᵥ x` in depth
`≤ C * Nat.log 2 (d m)` has strictly superlinear size (`B * d m < (c m).size` eventually for every
`B : ℝ`). -/
theorem superlinear_size_of_rpow_rigidity {F : Type*} [Field F]
    {d : ℕ → ℕ} {A : ∀ m : ℕ, Matrix (Fin (d m)) (Fin (d m)) F}
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hrig : ∀ᶠ m in Filter.atTop,
      (d m : ℝ) ^ (1 + δ) ≤ ((A m).rigidity ⌊ε * (d m : ℝ)⌋₊ : ℝ))
    {C : ℕ} (hC : 1 ≤ C)
    (c : ∀ m : ℕ, Circuit (affineSignature F) (d m) (d m))
    (hc : ∀ m : ℕ, (c m).Computes (affineInterpretation F) (A m *ᵥ ·))
    (hfan : ∀ m : ℕ, (c m).FanInAtMost 2)
    (hdepth : ∀ m : ℕ, (c m).depth ≤ C * Nat.log 2 (d m))
    (B : ℝ) :
    ∀ᶠ m in Filter.atTop, B * (d m : ℝ) < ((c m).size : ℝ) := by
  obtain ⟨e₀, he₀⟩ := exists_nat_ge (1 / ε)
  set e : ℕ := max 1 e₀
  have he : 0 < e := lt_of_lt_of_le one_pos (le_max_left 1 e₀)
  have he_inv : 1 / ε ≤ (e : ℝ) := he₀.trans (by exact_mod_cast le_max_right 1 e₀)
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
  set k : ℕ := k₀ + 1
  have hk : 0 < k := Nat.succ_pos k₀
  have hk_lt : 1 / (k : ℝ) < δ := by simpa [k] using hk₀
  let K₀ : ℝ := 2 * (e : ℝ) * ((Nat.log 2 (2 * C * k) + 1 : ℕ) : ℝ)
  have hK₀ : 0 < K₀ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (B * K₀)
  have hpow2k : ∀ᶠ m in Filter.atTop, 2 ^ (2 * k) ≤ d m :=
    hd.eventually (Filter.eventually_ge_atTop (2 ^ (2 * k)))
  have hpowM : ∀ᶠ m in Filter.atTop, 2 ^ (2 ^ M) ≤ d m :=
    hd.eventually (Filter.eventually_ge_atTop (2 ^ (2 ^ M)))
  have hgt1 : ∀ᶠ m in Filter.atTop, 2 ≤ d m :=
    hd.eventually (Filter.eventually_ge_atTop 2)
  filter_upwards [hrig, hpow2k, hpowM, hgt1] with m hrig_m h2k_m h2M_m h2_m
  have hd_pos : 0 < d m := lt_of_lt_of_le (by omega) h2_m
  have hd_one_lt : (1 : ℝ) < (d m : ℝ) := by exact_mod_cast h2_m
  have hfloor_le : d m / e ≤ ⌊ε * (d m : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    have hdiv : ((d m / e : ℕ) : ℝ) ≤ (d m : ℝ) / (e : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.2 he)]
      exact_mod_cast Nat.div_mul_le_self (d m) e
    have hinv_e : (e : ℝ)⁻¹ ≤ ε := by
      rw [inv_le_comm₀ (Nat.cast_pos.2 he) hε]
      simpa [one_div] using he_inv
    calc ((d m / e : ℕ) : ℝ) ≤ (d m : ℝ) / (e : ℝ) := hdiv
      _ = (e : ℝ)⁻¹ * (d m : ℝ) := by ring
      _ ≤ ε * (d m : ℝ) := mul_le_mul_of_nonneg_right hinv_e (Nat.cast_nonneg _)
  have hrig_rpow : (d m : ℝ) ^ (1 + 1 / (k : ℝ)) < ((A m).rigidity (d m / e) : ℝ) := by
    have hlt_exp : 1 + 1 / (k : ℝ) < 1 + δ := by linarith
    have hrpow_lt : (d m : ℝ) ^ (1 + 1 / (k : ℝ)) < (d m : ℝ) ^ (1 + δ) :=
      Real.rpow_lt_rpow_of_exponent_lt hd_one_lt hlt_exp
    have hanti : ((A m).rigidity ⌊ε * (d m : ℝ)⌋₊ : ℝ) ≤ ((A m).rigidity (d m / e) : ℝ) := by
      exact_mod_cast (A m).rigidity_antitone hfloor_le
    exact hrpow_lt.trans_le (hrig_m.trans hanti)
  have hnat_bound :
      d m * (Nat.log 2 (Nat.log 2 (d m)) + 1) <
        2 * e * (Nat.log 2 (2 * C * k) + 1) * (c m).size :=
    mul_log_log_lt_size_of_rpow hC hk he h2k_m hrig_rpow (hc m) (hfan m) (hdepth m)
  have hloglog : M ≤ Nat.log 2 (Nat.log 2 (d m)) := by
    have h2M_pos : 0 < 2 ^ M := Nat.two_pow_pos M
    have hlog1 : 2 ^ M ≤ Nat.log 2 (d m) :=
      (Nat.le_log_iff_pow_le one_lt_two hd_pos.ne').2 h2M_m
    have hlog_ne : Nat.log 2 (d m) ≠ 0 := (lt_of_lt_of_le h2M_pos hlog1).ne'
    exact (Nat.le_log_iff_pow_le one_lt_two hlog_ne).2 hlog1
  have hreal_bound :
      (d m : ℝ) * ((Nat.log 2 (Nat.log 2 (d m)) + 1 : ℕ) : ℝ) < K₀ * ((c m).size : ℝ) := by
    have hcast :
        ((d m * (Nat.log 2 (Nat.log 2 (d m)) + 1) : ℕ) : ℝ) <
          ((2 * e * (Nat.log 2 (2 * C * k) + 1) * (c m).size : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    simpa [K₀, Nat.cast_mul, mul_assoc] using hcast
  have hM_le : (M : ℝ) < ((Nat.log 2 (Nat.log 2 (d m)) + 1 : ℕ) : ℝ) := by
    have hle : M < Nat.log 2 (Nat.log 2 (d m)) + 1 := Nat.lt_succ_of_le hloglog
    exact_mod_cast hle
  have hmul : B * K₀ * (d m : ℝ) < K₀ * ((c m).size : ℝ) := by
    calc B * K₀ * (d m : ℝ) < (M : ℝ) * (d m : ℝ) :=
          mul_lt_mul_of_pos_right hM (Nat.cast_pos.2 hd_pos)
      _ < ((Nat.log 2 (Nat.log 2 (d m)) + 1 : ℕ) : ℝ) * (d m : ℝ) :=
          mul_lt_mul_of_pos_right hM_le (Nat.cast_pos.2 hd_pos)
      _ = (d m : ℝ) * ((Nat.log 2 (Nat.log 2 (d m)) + 1 : ℕ) : ℝ) := mul_comm _ _
      _ < K₀ * ((c m).size : ℝ) := hreal_bound
  have hmul' : K₀ * (B * (d m : ℝ)) < K₀ * ((c m).size : ℝ) := by
    linarith
  exact lt_of_mul_lt_mul_left hmul' hK₀.le

/-- **Valiant-rigidity from linear-rank polynomial rigidity**: if `d m → ∞` and
`R_F(A_m, ⌊ε * d_m⌋) ≥ d_m ^ (1 + δ)` eventually for some `ε, δ > 0`, then `(A_m)` satisfies
`PaperLib.Matrix.IsValiantRigidSeq d A`. -/
theorem isValiantRigidSeq_of_linear_rpow_rigidity {F : Type*} [Field F]
    {d : ℕ → ℕ} {A : ∀ m : ℕ, Matrix (Fin (d m)) (Fin (d m)) F}
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hrig : ∀ᶠ m in Filter.atTop,
      (d m : ℝ) ^ (1 + δ) ≤ ((A m).rigidity ⌊ε * (d m : ℝ)⌋₊ : ℝ)) :
    IsValiantRigidSeq d A := by
  have hloglog_tendsto :
      Filter.Tendsto (fun m ↦ Real.log (Real.log (d m : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd))
  have hev_inv : ∀ᶠ m in Filter.atTop, 1 / ε ≤ Real.log (Real.log (d m : ℝ)) :=
    hloglog_tendsto.eventually (Filter.eventually_ge_atTop (1 / ε))
  have hev_pos : ∀ᶠ m in Filter.atTop, 0 < Real.log (Real.log (d m : ℝ)) :=
    hloglog_tendsto.eventually (Filter.eventually_gt_atTop 0)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hrig.and (hev_inv.and hev_pos))
  refine (isValiantRigidSeq_iff d A).2 ⟨δ, hδ, K, fun m hm ↦ ?_⟩
  obtain ⟨hrig_m, hinv_m, hpos_m⟩ := hK m hm
  have hdiv_le : (d m : ℝ) / Real.log (Real.log (d m : ℝ)) ≤ ε * (d m : ℝ) := by
    have h1 : (Real.log (Real.log (d m : ℝ)))⁻¹ ≤ ε := by
      rw [inv_le_comm₀ hpos_m hε]
      simpa [one_div] using hinv_m
    calc (d m : ℝ) / Real.log (Real.log (d m : ℝ))
        = (Real.log (Real.log (d m : ℝ)))⁻¹ * (d m : ℝ) := by ring
      _ ≤ ε * (d m : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hfloor : ⌊(d m : ℝ) / Real.log (Real.log (d m : ℝ))⌋₊ ≤ ⌊ε * (d m : ℝ)⌋₊ :=
    Nat.floor_mono hdiv_le
  have hanti : ((A m).rigidity ⌊ε * (d m : ℝ)⌋₊ : ℝ) ≤
      ((A m).rigidity ⌊(d m : ℝ) / Real.log (Real.log (d m : ℝ))⌋₊ : ℝ) := by
    exact_mod_cast (A m).rigidity_antitone hfloor
  exact hrig_m.trans hanti

end ValiantDepthReduction

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Examples

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def fin2DecompM : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1

private def fin2DecompB : Matrix (Fin 2) (Fin 1) ℚ :=
  Matrix.of fun _ _ ↦ 1

private def fin2DecompC : Matrix (Fin 1) (Fin 2) ℚ :=
  Matrix.of fun _ _ ↦ 1

private def fin2DecompS : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 0

example : fin2DecompM = fin2DecompB * fin2DecompC + fin2DecompS ∧
    fin2DecompM.rigidity 1 = 1 ∧ rowColumnRigidity fin2DecompM 1 = 1 := by
  have hdecomp : fin2DecompM = fin2DecompB * fin2DecompC + fin2DecompS := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fin2DecompM, fin2DecompB, fin2DecompC, fin2DecompS, Matrix.mul_apply]
  have hS_supp : supportCard fin2DecompS = 1 := by
    rw [supportCard_eq_card_filter]
    decide
  have hS_rc : maxRowColSupport fin2DecompS = 1 := by
    have hr : ∀ i : Fin 2, rowSupportCount fin2DecompS i ≤ 1 := by
      intro i
      rw [rowSupportCount_eq_card_filter]
      fin_cases i <;> decide
    have hc : ∀ j : Fin 2, colSupportCount fin2DecompS j ≤ 1 := by
      intro j
      rw [colSupportCount_eq_card_filter]
      fin_cases j <;> decide
    have hle : maxRowColSupport fin2DecompS ≤ 1 :=
      maxRowColSupport_le_iff.2 ⟨hr, hc⟩
    have hge : 1 ≤ maxRowColSupport fin2DecompS := by
      have h1 : 1 ≤ rowSupportCount fin2DecompS 1 := by
        rw [rowSupportCount_eq_card_filter]
        decide
      exact h1.trans (rowSupportCount_le_maxRowColSupport fin2DecompS 1)
    exact le_antisymm hle hge
  have hrig_le : fin2DecompM.rigidity 1 ≤ 1 :=
    (rigidity_le_supportCard_of_eq_mul_add hdecomp (by simp)).trans_eq hS_supp
  have hrc_le : rowColumnRigidity fin2DecompM 1 ≤ 1 :=
    (rowColumnRigidity_le_maxRowColSupport_of_eq_mul_add hdecomp (by simp)).trans_eq hS_rc
  have hrank : fin2DecompM.rank = 2 := by
    have hdet : fin2DecompM.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [fin2DecompM]
    have hle : fin2DecompM.rank ≤ 2 := by simpa using Matrix.rank_le_card_height fin2DecompM
    have hge : 2 ≤ fin2DecompM.rank := by
      have hmul : fin2DecompM * fin2DecompM⁻¹ = 1 := Matrix.mul_nonsing_inv fin2DecompM hdet.isUnit
      have hr1 : (1 : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by simp
      calc 2 = (fin2DecompM * fin2DecompM⁻¹).rank := by rw [hmul, hr1]
        _ ≤ fin2DecompM.rank := Matrix.rank_mul_le_left _ _
    exact le_antisymm hle hge
  have hrig_ge : 1 ≤ fin2DecompM.rigidity 1 := by
    have h := Matrix.rank_sub_le_rigidity fin2DecompM 1
    omega
  have hrc_ge : 1 ≤ rowColumnRigidity fin2DecompM 1 :=
    one_le_rowColumnRigidity_of_lt_rank (by omega)
  exact ⟨hdecomp, le_antisymm hrig_le hrig_ge, le_antisymm hrc_le hrc_ge⟩

example :
    let c : Circuit (affineSignature (ZMod 2)) 2 2 := Circuit.wiring (affineSignature (ZMod 2)) id
    c.depth ≤ 2 ∧
      c.Computes (affineInterpretation (ZMod 2)) ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ·) ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rigidity (∅ : Finset (Fin c.size)).card = 2 := by
  dsimp only
  let c : Circuit (affineSignature (ZMod 2)) 2 2 := Circuit.wiring (affineSignature (ZMod 2)) id
  have hc : c.Computes
      (affineInterpretation (ZMod 2)) ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ·) := by
    intro x
    ext o
    simp [c, Circuit.eval_wiring]
  have hdepth : c.depth ≤ 2 := by
    simp [c]
  have hfanout : ∀ j : Fin 2,
      (Finset.univ.filter fun o : Fin 2 ↦
        j ∈ directInputs c ∅ o).card ≤ 1 := by
    intro j
    have hsub : (Finset.univ.filter fun o : Fin 2 ↦
        j ∈ directInputs c ∅ o) ⊆ {j} := by
      intro o ho
      rw [Finset.mem_filter, mem_directInputs] at ho
      rcases ho.2 with h | ⟨k, hk, _⟩
      · simp only [c, Circuit.outputs_wiring, Function.comp_apply, id_eq, Wire.input.injEq] at h
        simp [h]
      · simp [c, Circuit.outputs_wiring] at hk
    exact (Finset.card_le_card hsub).trans (by simp)
  have hle : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rigidity
      (∅ : Finset (Fin c.size)).card ≤ 2 := by
    simpa using rigidity_le_mul_card_of_depth_le_two hc hdepth ∅ (fun g _ ↦ Fin.elim0 g) hfanout
  have hge : 2 ≤ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rigidity
      (∅ : Finset (Fin c.size)).card := by
    rw [Finset.card_empty, Matrix.rigidity_one]
    simp
  exact ⟨hdepth, hc, le_antisymm hle hge⟩

private def zmod2Depth2Program : Program (affineSignature (ZMod 2)) 2 3 :=
  let g0 : Line (affineSignature (ZMod 2)) 2 0 :=
    ⟨⟨2, ![1, 1], 0⟩, ![.input 0, .input 1]⟩
  let g1 : Line (affineSignature (ZMod 2)) 2 1 :=
    ⟨⟨1, ![1], 0⟩, ![.gate 0]⟩
  let g2 : Line (affineSignature (ZMod 2)) 2 2 :=
    ⟨⟨2, ![1, 1], 0⟩, ![.gate 0, .input 1]⟩
  ((Program.empty.gate g0).gate g1).gate g2

private def zmod2Depth2Circuit : Circuit (affineSignature (ZMod 2)) 2 2 where
  program := zmod2Depth2Program
  outputs := ![.gate 1, .gate 2]

private def zmod2Depth2Matrix : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1

example :
    let T : Finset (Fin zmod2Depth2Circuit.size) := {⟨0, by decide⟩}
    zmod2Depth2Circuit.depth = 2 ∧
      zmod2Depth2Circuit.Computes (affineInterpretation (ZMod 2)) (zmod2Depth2Matrix *ᵥ ·) ∧
      zmod2Depth2Matrix.rigidity T.card = 1 := by
  dsimp only
  let g0Fin : Fin zmod2Depth2Circuit.size := ⟨0, by decide⟩
  let T : Finset (Fin zmod2Depth2Circuit.size) := {g0Fin}
  have hdepth0 : zmod2Depth2Circuit.program.depths ⟨0, by decide⟩ = 1 := by
    change zmod2Depth2Program.depths 0 = 1
    decide
  have hdepth1 : zmod2Depth2Circuit.program.depths ⟨1, by decide⟩ = 2 := by
    change zmod2Depth2Program.depths 1 = 2
    decide
  have hdepth2 : zmod2Depth2Circuit.program.depths ⟨2, by decide⟩ = 2 := by
    change zmod2Depth2Program.depths 2 = 2
    decide
  have hdepth : zmod2Depth2Circuit.depth = 2 := by
    have hle : zmod2Depth2Circuit.depth ≤ 2 := by
      rw [Circuit.depth_le_iff]
      intro o
      fin_cases o
      · simpa [Circuit.outputDepths, zmod2Depth2Circuit] using hdepth1.le
      · simpa [Circuit.outputDepths, zmod2Depth2Circuit] using hdepth2.le
    have hge : 2 ≤ zmod2Depth2Circuit.depth := by
      have hout := zmod2Depth2Circuit.outputDepths_le_depth 0
      have hout' : zmod2Depth2Circuit.program.depths ⟨1, by decide⟩ ≤ zmod2Depth2Circuit.depth :=
        hout
      omega
    exact le_antisymm hle hge
  have hc : zmod2Depth2Circuit.Computes (affineInterpretation (ZMod 2))
      (zmod2Depth2Matrix *ᵥ ·) := by
    intro x
    let g0 : Line (affineSignature (ZMod 2)) 2 0 := ⟨⟨2, ![1, 1], 0⟩, ![.input 0, .input 1]⟩
    let g1 : Line (affineSignature (ZMod 2)) 2 1 := ⟨⟨1, ![1], 0⟩, ![.gate 0]⟩
    let g2 : Line (affineSignature (ZMod 2)) 2 2 := ⟨⟨2, ![1, 1], 0⟩, ![.gate 0, .input 1]⟩
    let p0 : Program (affineSignature (ZMod 2)) 2 1 := Program.empty.gate g0
    let p1 : Program (affineSignature (ZMod 2)) 2 2 := p0.gate g1
    have hp2 : zmod2Depth2Program = p1.gate g2 := rfl
    have hev0_p0 : p0.eval (affineInterpretation (ZMod 2)) x 0 = x 0 + x 1 := by
      change p0.eval (affineInterpretation (ZMod 2)) x (Fin.last 0) = x 0 + x 1
      rw [Program.eval_gate_last]
      simp [g0, Line.eval, Fin.sum_univ_two]
    have hev0_p1 : p1.eval (affineInterpretation (ZMod 2)) x 0 = x 0 + x 1 := by
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Program.eval_gate_castSucc]
      exact hev0_p0
    have hev1_p1 : p1.eval (affineInterpretation (ZMod 2)) x 1 = x 0 + x 1 := by
      change p1.eval (affineInterpretation (ZMod 2)) x (Fin.last 1) = x 0 + x 1
      rw [Program.eval_gate_last]
      simp [g1, Line.eval, hev0_p0]
    have hev0 : zmod2Depth2Program.eval (affineInterpretation (ZMod 2)) x 0 = x 0 + x 1 := by
      rw [hp2, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Program.eval_gate_castSucc]
      exact hev0_p1
    have hev1 : zmod2Depth2Program.eval (affineInterpretation (ZMod 2)) x 1 = x 0 + x 1 := by
      rw [hp2, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Program.eval_gate_castSucc]
      exact hev1_p1
    have hev2 : zmod2Depth2Program.eval (affineInterpretation (ZMod 2)) x 2 = x 0 := by
      have hx1 : x 1 + x 1 = (0 : ZMod 2) := by
        simpa [two_mul] using CharTwo.add_self_eq_zero (x 1)
      rw [hp2, show (2 : Fin 3) = Fin.last 2 from rfl, Program.eval_gate_last]
      simp [g2, Line.eval, Fin.sum_univ_two, hev0_p1, add_assoc, hx1]
    ext o
    fin_cases o
    · simp [Circuit.eval, zmod2Depth2Circuit, Program.trace, zmod2Depth2Matrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, hev1]
    · simp [Circuit.eval, zmod2Depth2Circuit, Program.trace, zmod2Depth2Matrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, hev2]
  have hT : ∀ g : Fin zmod2Depth2Circuit.size,
      zmod2Depth2Circuit.program.depths g = 1 → g ∈ T := by
    intro g hg
    rcases g with ⟨gv, hgv⟩
    have hg3 : gv < 3 := hgv
    interval_cases gv
    · exact Finset.mem_singleton.2 rfl
    · exfalso; rw [hdepth1] at hg; exact absurd hg (by decide)
    · exfalso; rw [hdepth2] at hg; exact absurd hg (by decide)
  have h0_empty : directInputs zmod2Depth2Circuit T 0 = ∅ := by
    ext j
    rw [mem_directInputs]
    simp only [Finset.notMem_empty, iff_false]
    rintro (h | ⟨k, hk, _, a, ha⟩)
    · simp [zmod2Depth2Circuit] at h
    · have hk1 : k = ⟨1, by decide⟩ := by
        have : (Wire.gate k : Wire 2 zmod2Depth2Circuit.size) = .gate ⟨1, by decide⟩ := by
          simpa [zmod2Depth2Circuit] using hk.symm
        exact Wire.gate.inj this
      subst hk1
      have hw : ∀ x : Fin ((affineSignature (ZMod 2)).Arity
          (zmod2Depth2Circuit.program.lines ⟨1, by decide⟩).op),
          (zmod2Depth2Circuit.program.lines ⟨1, by decide⟩).wires x = .gate ⟨0, by decide⟩ := by
        decide
      have ha' := hw a
      rw [ha] at ha'
      cases ha'
  have h1_sub : directInputs zmod2Depth2Circuit T 1 ⊆ {1} := by
    intro j hj
    rw [mem_directInputs] at hj
    rcases hj with h | ⟨k, hk, _, a, ha⟩
    · simp [zmod2Depth2Circuit] at h
    · have hk2 : k = ⟨2, by decide⟩ := by
        have : (Wire.gate k : Wire 2 zmod2Depth2Circuit.size) = .gate ⟨2, by decide⟩ := by
          simpa [zmod2Depth2Circuit] using hk.symm
        exact Wire.gate.inj this
      subst hk2
      have hw : ∀ x : Fin ((affineSignature (ZMod 2)).Arity
          (zmod2Depth2Circuit.program.lines ⟨2, by decide⟩).op),
          (zmod2Depth2Circuit.program.lines ⟨2, by decide⟩).wires x = .gate ⟨0, by decide⟩ ∨
            (zmod2Depth2Circuit.program.lines ⟨2, by decide⟩).wires x = .input 1 := by
        decide
      rcases hw a with ha' | ha'
      · rw [ha] at ha'
        cases ha'
      · rw [ha] at ha'
        have hj1 : j = 1 := Wire.input.inj ha'
        simp [hj1]
  have hle : zmod2Depth2Matrix.rigidity T.card ≤ 1 := by
    have h := rigidity_le_of_depth_le_two hc hdepth.le T hT
    have hcard : ∑ o : Fin 2, (directInputs zmod2Depth2Circuit T o).card ≤ 1 := by
      rw [Fin.sum_univ_two, h0_empty, Finset.card_empty, zero_add]
      exact (Finset.card_le_card h1_sub).trans (by simp)
    exact h.trans hcard
  have hrank : zmod2Depth2Matrix.rank = 2 := by
    have hdet : zmod2Depth2Matrix.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [zmod2Depth2Matrix]
    have hle_r : zmod2Depth2Matrix.rank ≤ 2 := by
      simpa using Matrix.rank_le_card_height zmod2Depth2Matrix
    have hge_r : 2 ≤ zmod2Depth2Matrix.rank := by
      have hmul : zmod2Depth2Matrix * zmod2Depth2Matrix⁻¹ = 1 :=
        Matrix.mul_nonsing_inv zmod2Depth2Matrix hdet.isUnit
      have hr1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank = 2 := by simp
      calc 2 = (zmod2Depth2Matrix * zmod2Depth2Matrix⁻¹).rank := by rw [hmul, hr1]
        _ ≤ zmod2Depth2Matrix.rank := Matrix.rank_mul_le_left _ _
    exact le_antisymm hle_r hge_r
  have hge : 1 ≤ zmod2Depth2Matrix.rigidity T.card := by
    have h := Matrix.rank_sub_le_rigidity zmod2Depth2Matrix T.card
    have hTc : T.card = 1 := Finset.card_singleton _
    omega
  exact ⟨hdepth, hc, le_antisymm hle hge⟩

end Examples

end PaperLib.Circuit
