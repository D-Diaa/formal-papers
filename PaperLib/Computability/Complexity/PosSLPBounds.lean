/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import PaperLib.Computability.Complexity.ConstantFreeBSS
public import PaperLib.Computability.Complexity.PosSLPBSS
public import PaperLib.Computability.Complexity.PosSLPCounting

/-!
# Monotone PosSLP Bounds and Re-exports of ABKM Characterizations

This module proves unconditional positivity and subtraction-sharpness results for monotone
variable-free straight-line programs (`HasNoSub`) and re-exports the unconditional proofs of the
two classical Allender–Bürgisser–Kjeldgaard-Pedersen–Miltersen (2009) theorems on `PosSLP`:
1. Equivalence of polynomial time with a `PosSLP` oracle and the Boolean part of constant-free real
   polynomial time: $\mathsf{P}^{\mathrm{PosSLP}} = \mathrm{BP}(\mathsf{P}_{\mathbb{R}}^0)$
   (`PaperLib.Computability.PWithPosSLP_eq_BoolPartPR0`, proved in
   `PaperLib.Computability.Complexity.PosSLPBSS`).
2. Containment of `PosSLP` in $\mathsf{P}^{\mathsf{PP}^{\mathsf{PP}^{\mathsf{PP}}}}$ and the
   fourth level of the counting hierarchy (`PaperLib.Computability.posSLP_mem_P_countingLevel_three`
   and `PaperLib.Computability.posSLP_mem_countingLevel_four`, proved in
   `PaperLib.Computability.Complexity.PosSLPCounting`).

## Main definitions

* `PaperLib.Computability.HasNoSub`: predicate asserting that an `IntSLP` contains no `.sub` gates
  (monotone constant-free straight-line program).

## Main results

* `PaperLib.Computability.one_le_intSLPVal_of_hasNoSub`,
  `PaperLib.Computability.mem_PosSLP_of_hasNoSub`: every monotone variable-free SLP computes an
  integer $\ge 1$ and hence unconditionally lies in `PosSLP`.
* `PaperLib.Computability.exists_not_hasNoSub_not_mem_PosSLP`: subtraction-sharpness witness showing
  that allowing `.sub` gates produces SLPs outside `PosSLP`.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, Proposition 1.1 and
  Theorem 2.2, `doi:10.1137/070697926`.
-/

public section

namespace PaperLib.Computability

open Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

/-- Predicate asserting that a variable-free SLP `P : IntSLP` uses no subtraction gates (`.sub`). -/
def HasNoSub (P : IntSLP) : Prop :=
  ∀ g ∈ P.code.1, g.1 ≠ .sub

private lemma one_le_trace_of_no_sub :
    ∀ {k : ℕ} (prog : Program constFreeSignature 0 k),
      (∀ g ∈ prog.code, g.1 ≠ .sub) →
      ∀ w : Wire 0 k, 1 ≤ prog.trace (constFreeInterpretation ℤ) Fin.elim0 w
  | 0, .empty, _, .input i => i.elim0
  | 0, .empty, _, .gate j => j.elim0
  | k + 1, .gate prog line, hno, w => by
    have hprev : ∀ g ∈ prog.code, g.1 ≠ .sub := fun g hg ↦
      hno g (by simp [Program.code_gate, hg])
    have hlast : line.op ≠ .sub := by
      have := hno line.code (by simp [Program.code_gate])
      simpa using this
    cases w using Wire.lastCases with
    | castSucc w' =>
      rw [Program.trace_gate_castSucc]
      exact one_le_trace_of_no_sub prog hprev w'
    | last =>
      change 1 ≤ (prog.gate line).eval (constFreeInterpretation ℤ) Fin.elim0 (Fin.last k)
      rw [Program.eval_gate_last, Line.eval]
      change 1 ≤ constFreeInterpretation ℤ line.op
        (prog.trace (constFreeInterpretation ℤ) Fin.elim0 ∘ line.wires)
      rcases line with ⟨op, wires⟩
      cases op with
      | one => simp
      | add =>
        have h0 := one_le_trace_of_no_sub prog hprev (wires ⟨0, by decide⟩)
        have h1 := one_le_trace_of_no_sub prog hprev (wires ⟨1, by decide⟩)
        simp only [constFreeInterpretation_add, Function.comp_apply]
        omega
      | sub => exact absurd rfl hlast
      | mul =>
        have h0 := one_le_trace_of_no_sub prog hprev (wires ⟨0, by decide⟩)
        have h1 := one_le_trace_of_no_sub prog hprev (wires ⟨1, by decide⟩)
        simp only [constFreeInterpretation_mul, Function.comp_apply]
        exact one_le_mul_of_one_le_of_one_le h0 h1

/-- Unconditional monotone base case: every subtraction-free `P : IntSLP` satisfies
`1 ≤ intSLPVal P`. -/
theorem one_le_intSLPVal_of_hasNoSub {P : IntSLP} (h : HasNoSub P) :
    1 ≤ intSLPVal P :=
  one_le_trace_of_no_sub P.program h (P.outputs 0)

/-- Unconditional monotone base case: every subtraction-free `P : IntSLP` belongs to `PosSLP`. -/
theorem mem_PosSLP_of_hasNoSub {P : IntSLP} (h : HasNoSub P) :
    P ∈ PosSLP := by
  have := one_le_intSLPVal_of_hasNoSub h
  rw [mem_PosSLP_iff]
  omega

/-- Subtraction-sharpness witness: when `.sub` gates are allowed, `zeroConstFreeSLP 0` violates
`HasNoSub` and lies outside `PosSLP`. -/
theorem exists_not_hasNoSub_not_mem_PosSLP :
    ∃ P : IntSLP, ¬ HasNoSub P ∧ P ∉ PosSLP := by
  refine ⟨zeroConstFreeSLP 0, ?_, ?_⟩
  · intro hno
    exact mem_PosSLP_of_hasNoSub hno |> fun hpos ↦ by
      simp [mem_PosSLP_iff] at hpos
  · simp [mem_PosSLP_iff]

end PaperLib.Computability
