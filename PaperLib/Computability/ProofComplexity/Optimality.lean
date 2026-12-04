module

public import CslibFrontier.Computability.Complexity.ProofSystem

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.ProofSystem.Exhaustive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Optimal Proof Systems and Family-Extension Simulations

In the sense of Cook and Reckhow (1979) and Krajíček and Pudlák (1989), a proof system `P` for a
language `L` is *optimal* when it simulates every proof system for `L` with at most polynomial proof
length overhead, and *p-optimal* when it p-simulates every proof system for `L` via a
polynomial-time proof translation. Given a polynomial-time computable sequence `τ : ℕ → α` of
members of `L` (indexed in unary), adjoining `τ` as a family of direct axioms to `P` produces an
extended proof system `adjoinFamily P hτ hmem` that p-simulates `P` and admits linear-length proofs
of every `τ n`. Under standard Lean axioms, `P` simulates `adjoinFamily P hτ hmem` if and only if
`τ` already has polynomial-length proofs in `P`.

## Main definitions

* `PaperLib.ProofSystem.IsOptimal`: optimal Cook–Reckhow proof systems (simulating all proof
  systems for the same language).
* `PaperLib.ProofSystem.IsPOptimal`: p-optimal Cook–Reckhow proof systems (p-simulating all proof
  systems for the same language).
* `PaperLib.ProofSystem.HasPolyProofs`: existence of polynomial-length proofs in `P` for an
  indexed family `τ : ℕ → α`.
* `PaperLib.ProofSystem.adjoinFamily`: extension of a proof system `P` by a unary polynomial-time
  family `τ : ℕ → α` of members of `L`.

## Main results

* `PaperLib.ProofSystem.IsPOptimal.isOptimal`: every p-optimal proof system is optimal.
* `PaperLib.ProofSystem.IsOptimal.of_simulates`, `PaperLib.ProofSystem.IsPOptimal.of_psimulates`:
  optimality and p-optimality are upward closed under simulation and p-simulation.
* `PaperLib.ProofSystem.isOptimal_of_polynomiallyBounded`,
  `PaperLib.ProofSystem.polynomiallyBounded_of_isOptimal`: every polynomially bounded proof system
  is optimal, and an optimal proof system for a language admitting a polynomially bounded proof
  system is itself polynomially bounded.
* `PaperLib.ProofSystem.adjoinFamily_nil`, `PaperLib.ProofSystem.adjoinFamily_false_cons`,
  `PaperLib.ProofSystem.psimulates_adjoinFamily_self`,
  `PaperLib.ProofSystem.hasPolyProofs_adjoinFamily`: adjoining `τ` yields a proof system that
  delegates base words to `P`, p-simulates `P`, and proves `τ n` in linear length.
* `PaperLib.ProofSystem.simulates_adjoinFamily_iff_hasPolyProofs`,
  `PaperLib.ProofSystem.not_hasPolyProofs_iff_not_simulates_adjoinFamily`: `P` simulates the
  `τ`-extended proof system if and only if `τ` admits polynomial-length proofs in `P`.
* `PaperLib.ProofSystem.psimulates_adjoinFamily_of_generator`: a polynomial-time proof generator
  for `τ` in `P` yields a p-simulation of `adjoinFamily P hτ hmem` by `P`.

## References

* S. A. Cook and R. A. Reckhow, *The relative efficiency of propositional proof systems*,
  Journal of Symbolic Logic **44** (1979), 36–50, `doi:10.2307/2273702`.
* J. Krajíček and P. Pudlák, *Propositional proof systems, the consistency of first order theories
  and the complexity of computations*, Journal of Symbolic Logic **54** (1989), 1063–1079,
  `doi:10.2307/2274765`.
* J. Krajíček, *Proof Complexity*, Encyclopedia of Mathematics and its Applications, vol. 170,
  Cambridge University Press, 2019, `ISBN 978-1-108-41684-9`.

## Tags

proof complexity, Cook-Reckhow proof system, optimal proof system, p-simulation
-/

public section

namespace PaperLib.ProofSystem

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

section Optimality

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- A Cook–Reckhow proof system `P` for `L` is **optimal** when it simulates every proof system `Q`
for `L`. -/
@[expose]
def IsOptimal (P : ProofSystem enc L) : Prop :=
  ∀ Q : ProofSystem enc L, P.Simulates Q

/-- A Cook–Reckhow proof system `P` for `L` is **p-optimal** when it p-simulates every proof system
`Q` for `L`. -/
@[expose]
def IsPOptimal (P : ProofSystem enc L) : Prop :=
  ∀ Q : ProofSystem enc L, P.PSimulates Q

/-- Every p-optimal proof system is optimal. -/
theorem IsPOptimal.isOptimal {P : ProofSystem enc L} (hP : IsPOptimal P) : IsOptimal P :=
  fun Q ↦ (hP Q).simulates

/-- A proof system that is not optimal fails to simulate some proof system for `L`. -/
theorem exists_not_simulates_of_not_isOptimal {P : ProofSystem enc L} (hP : ¬ IsOptimal P) :
    ∃ Q : ProofSystem enc L, ¬ P.Simulates Q := by
  simpa [IsOptimal] using hP

/-- A proof system that is not p-optimal fails to p-simulate some proof system for `L`. -/
theorem exists_not_psimulates_of_not_isPOptimal {P : ProofSystem enc L} (hP : ¬ IsPOptimal P) :
    ∃ Q : ProofSystem enc L, ¬ P.PSimulates Q := by
  simpa [IsPOptimal] using hP

/-- Any proof system simulating an optimal proof system is optimal. -/
theorem IsOptimal.of_simulates {P Q : ProofSystem enc L} (hP : IsOptimal P)
    (hQP : Q.Simulates P) : IsOptimal Q :=
  fun R ↦ hQP.trans (hP R)

/-- Any proof system p-simulating a p-optimal proof system is p-optimal. -/
theorem IsPOptimal.of_psimulates {P Q : ProofSystem enc L} (hP : IsPOptimal P)
    (hQP : Q.PSimulates P) : IsPOptimal Q :=
  fun R ↦ hQP.trans (hP R)

/-- Every polynomially bounded proof system is optimal: any `Q`-proof `π` computes an encoded
instance of polynomial length in `|π|`, which `P` proves within a composed polynomial bound. -/
theorem isOptimal_of_polynomiallyBounded {P : ProofSystem enc L}
    (hP : P.PolynomiallyBounded) : IsOptimal P := by
  intro Q
  obtain ⟨p, hp⟩ := hP
  obtain ⟨c, d, hr⟩ := Q.computable.polyBounded_length.exists_le
  let r : Polynomial ℕ := .C c * (.X + 1) ^ d
  refine ⟨p.comp r, fun π ↦ ?_⟩
  obtain ⟨π', hπ', hlen'⟩ := hp (Q π) (Q.mem π)
  refine ⟨π', hπ', ?_⟩
  rw [Polynomial.eval_comp]
  have hlenQ : (enc (Q π)).length ≤ r.eval π.length := by simpa [r] using hr π
  exact hlen'.trans (p.eval_mono hlenQ)

/-- If `P` is optimal and some proof system `Q` for `L` is polynomially bounded, then `P` is
polynomially bounded. -/
theorem polynomiallyBounded_of_isOptimal {P Q : ProofSystem enc L} (hP : IsOptimal P)
    (hQ : Q.PolynomiallyBounded) : P.PolynomiallyBounded :=
  hQ.of_simulates (hP Q)

end Optimality

section FamilyExtension

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- An indexed family `τ : ℕ → α` has **polynomial-length proofs** in `P` when there is a
polynomial `q` such that each `τ n` admits a `P`-proof of bit-length at most `q(n)`. -/
@[expose]
def HasPolyProofs (P : ProofSystem enc L) (τ : ℕ → α) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n : ℕ, ∃ π : List Bool, P π = τ n ∧ π.length ≤ q.eval n

/-- Simulation transfers polynomial-length proofs of any indexed family `τ : ℕ → α`. -/
theorem HasPolyProofs.of_simulates {P Q : ProofSystem enc L} {τ : ℕ → α}
    (hτ : HasPolyProofs P τ) (hQP : Q.Simulates P) : HasPolyProofs Q τ := by
  obtain ⟨q, hq⟩ := hτ
  obtain ⟨p, hp⟩ := hQP
  refine ⟨p.comp q, fun n ↦ ?_⟩
  obtain ⟨π, hπ, hlen⟩ := hq n
  obtain ⟨π', hπ', hlen'⟩ := hp π
  refine ⟨π', hπ'.trans hπ, ?_⟩
  rw [Polynomial.eval_comp]
  exact hlen'.trans (p.eval_mono hlen)

/-- In a polynomially bounded proof system `P`, every unary polynomial-time computable family
`τ : ℕ → α` of members of `L` admits polynomial-length proofs. -/
theorem hasPolyProofs_of_polynomiallyBounded {P : ProofSystem enc L} {τ : ℕ → α}
    (hP : P.PolynomiallyBounded) (hτ : ComputableInPolyTime τ encUnary enc)
    (hmem : ∀ n, τ n ∈ L) : HasPolyProofs P τ := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨c, d, hr⟩ := hτ.polyBounded_length.exists_le
  let r : Polynomial ℕ := .C c * (.X + 1) ^ d
  refine ⟨p.comp r, fun n ↦ ?_⟩
  obtain ⟨π, hπ, hlen⟩ := hp (τ n) (hmem n)
  refine ⟨π, hπ, ?_⟩
  rw [Polynomial.eval_comp]
  have henc : (enc (τ n)).length ≤ r.eval n := by
    simpa only [r, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, encUnary_apply,
      List.length_replicate] using hr n
  exact hlen.trans (p.eval_mono henc)

/-- The **family-extended proof system** obtained by adjoining a unary polynomial-time family
`τ : ℕ → α` of valid instances (`∀ n, τ n ∈ L`) to `P`. Words whose first frame begins with `true`
prove `τ m`, where `m` is the length of the payload after the first frame; all other words delegate
the payload to `P`. -/
def adjoinFamily (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) :
    ProofSystem enc L where
  toFun π := if (Turing.MultiTapeTM.unframe π).headD false then
      τ (Turing.MultiTapeTM.dropFrame π).length
    else
      P (Turing.MultiTapeTM.dropFrame π)
  computable :=
    (Decoder.bool.computableInPolyTime.comp ComputableInPolyTime.unframe).ite'
      (hτ.comp (Decoder.unary.computableInPolyTime.comp ComputableInPolyTime.dropFrame))
      (P.computable.comp ComputableInPolyTime.dropFrame)
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha ↦ ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs
      · exact hmem _
      · exact P.mem _
    · obtain ⟨π₀, rfl⟩ := P.exists_eq ha
      refine ⟨Turing.MultiTapeTM.frame [false] ++ π₀, ?_⟩
      simp only [unframe_frame_append, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
        dropFrame_frame_append]

/-- The empty word delegates to `P []` in `adjoinFamily P hτ hmem`. -/
@[simp]
theorem adjoinFamily_nil (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) :
    adjoinFamily P hτ hmem [] = P [] := by
  dsimp only [adjoinFamily]
  simp only [Turing.MultiTapeTM.unframe, List.headD_nil, Bool.false_eq_true, ↓reduceIte,
    Turing.MultiTapeTM.dropFrame]

/-- Words beginning with delimiter `false` delegate to `P` on the tail in
`adjoinFamily P hτ hmem`. -/
@[simp]
theorem adjoinFamily_false_cons (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) (π : List Bool) :
    adjoinFamily P hτ hmem (false :: π) = P π := by
  dsimp only [adjoinFamily]
  simp only [Turing.MultiTapeTM.unframe, List.headD_nil, Bool.false_eq_true, ↓reduceIte,
    Turing.MultiTapeTM.dropFrame]

/-- Words prefixed by `frame [false]` evaluate in `adjoinFamily P hτ hmem` to `P` on the suffix. -/
theorem adjoinFamily_frame_false_append (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) (π : List Bool) :
    adjoinFamily P hτ hmem (Turing.MultiTapeTM.frame [false] ++ π) = P π := by
  dsimp only [adjoinFamily]
  simp only [unframe_frame_append, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
    dropFrame_frame_append]

/-- Words prefixed by `frame [true]` followed by `n` padding bits prove `τ n` in
`adjoinFamily P hτ hmem`. -/
theorem adjoinFamily_frame_true_append_replicate (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) (n : ℕ) (b : Bool) :
    adjoinFamily P hτ hmem (Turing.MultiTapeTM.frame [true] ++ List.replicate n b) = τ n := by
  dsimp only [adjoinFamily]
  simp only [unframe_frame_append, List.headD_cons, ↓reduceIte, dropFrame_frame_append,
    List.length_replicate]

/-- The extended proof system `adjoinFamily P hτ hmem` always p-simulates `P`. -/
theorem psimulates_adjoinFamily_self (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) :
    (adjoinFamily P hτ hmem).PSimulates P :=
  ⟨fun π ↦ Turing.MultiTapeTM.frame [false] ++ π,
    bitsAppend (const (Turing.MultiTapeTM.frame [false])) id',
    adjoinFamily_frame_false_append P hτ hmem⟩

/-- The extended proof system `adjoinFamily P hτ hmem` proves `τ n` in `n + 3` bits. -/
theorem hasPolyProofs_adjoinFamily (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) :
    HasPolyProofs (adjoinFamily P hτ hmem) τ := by
  refine ⟨Polynomial.X + 3, fun n ↦ ⟨Turing.MultiTapeTM.frame [true] ++ List.replicate n false,
    adjoinFamily_frame_true_append_replicate P hτ hmem n false, ?_⟩⟩
  simp only [List.length_append, length_frame, List.length_cons, List.length_nil,
    List.length_replicate, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

/-- **Simulation characterization of polynomial proof length**: a proof system `P` simulates its
extension `adjoinFamily P hτ hmem` by a unary polynomial-time family `τ` if and only if `τ` already
admits polynomial-length proofs in `P`. -/
theorem simulates_adjoinFamily_iff_hasPolyProofs (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) :
    P.Simulates (adjoinFamily P hτ hmem) ↔ HasPolyProofs P τ := by
  refine ⟨fun hsim ↦ (hasPolyProofs_adjoinFamily P hτ hmem).of_simulates hsim, fun ⟨q, hq⟩ ↦ ?_⟩
  refine ⟨q + Polynomial.X, fun π ↦ ?_⟩
  have hdrop : (Turing.MultiTapeTM.dropFrame π).length ≤ π.length := length_dropFrame_le π
  by_cases htag : (Turing.MultiTapeTM.unframe π).headD false = true
  · obtain ⟨π', hπ', hlen'⟩ := hq (Turing.MultiTapeTM.dropFrame π).length
    refine ⟨π', ?_, ?_⟩
    · dsimp only [adjoinFamily]
      simp only [htag, ↓reduceIte, hπ']
    · rw [Polynomial.eval_add, Polynomial.eval_X]
      exact (hlen'.trans (q.eval_mono hdrop)).trans (Nat.le_add_right _ _)
  · refine ⟨Turing.MultiTapeTM.dropFrame π, ?_, ?_⟩
    · dsimp only [adjoinFamily]
      simp only [htag, Bool.false_eq_true, ↓reduceIte]
    · rw [Polynomial.eval_add, Polynomial.eval_X]
      exact hdrop.trans (Nat.le_add_left _ _)

/-- **Hardness characterization via non-simulation**: an indexed unary polynomial-time family `τ`
requires superpolynomial-length proofs in `P` if and only if `P` does not simulate
`adjoinFamily P hτ hmem`. -/
theorem not_hasPolyProofs_iff_not_simulates_adjoinFamily (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) :
    ¬ HasPolyProofs P τ ↔ ¬ P.Simulates (adjoinFamily P hτ hmem) :=
  (simulates_adjoinFamily_iff_hasPolyProofs P hτ hmem).not.symm

/-- If `g : ℕ → List Bool` generates `P`-proofs of `τ n` in time polynomial in `n`, then `P`
p-simulates `adjoinFamily P hτ hmem`. -/
theorem psimulates_adjoinFamily_of_generator (P : ProofSystem enc L) {τ : ℕ → α}
    (hτ : ComputableInPolyTime τ encUnary enc) (hmem : ∀ n, τ n ∈ L) {g : ℕ → List Bool}
    (hg : ComputableInPolyTime g encUnary encBits) (hPg : ∀ n, P (g n) = τ n) :
    P.PSimulates (adjoinFamily P hτ hmem) := by
  refine ⟨fun π ↦ if (Turing.MultiTapeTM.unframe π).headD false then
      g (Turing.MultiTapeTM.dropFrame π).length
    else
      Turing.MultiTapeTM.dropFrame π,
    (Decoder.bool.computableInPolyTime.comp ComputableInPolyTime.unframe).ite'
      (hg.comp (Decoder.unary.computableInPolyTime.comp ComputableInPolyTime.dropFrame))
      ComputableInPolyTime.dropFrame,
    fun π ↦ ?_⟩
  dsimp only [adjoinFamily]
  split_ifs
  · exact hPg _
  · rfl

-- Non-vacuity check on `UNSAT` with an infinite unary polynomial-time family of contradictory
-- two-clause CNF formulas `[[(n, true)], [(n, false)]]`.
example :
    ∃ (P : ProofSystem encCNF UNSAT) (τ : ℕ → Cslib.Logic.PL.CNF ℕ)
      (hτ : ComputableInPolyTime τ encUnary encCNF) (hmem : ∀ n, τ n ∈ UNSAT),
      Function.Injective τ ∧
      (adjoinFamily P hτ hmem).PSimulates P ∧
      HasPolyProofs (adjoinFamily P hτ hmem) τ := by
  have ha₀ : ([[]] : Cslib.Logic.PL.CNF ℕ) ∈ UNSAT := fun ⟨_, h⟩ ↦ by simp at h
  obtain ⟨P⟩ := ProofSystem.nonempty_of_mem_coNP cnfDecoder UNSAT_mem_coNP ⟨[[]], ha₀⟩
  let τ : ℕ → Cslib.Logic.PL.CNF ℕ := fun n ↦ [[(n, true)], [(n, false)]]
  have hpos : ComputableInPolyTime (fun n : ℕ ↦ ([(n, true)] : Cslib.Logic.PL.Clause ℕ)) encUnary
      (encList (encPair encNat encBool)) :=
    (unary_to_binary.prod (const true)).cons' (const [])
  have hneg : ComputableInPolyTime (fun n : ℕ ↦ ([(n, false)] : Cslib.Logic.PL.Clause ℕ)) encUnary
      (encList (encPair encNat encBool)) :=
    (unary_to_binary.prod (const false)).cons' (const [])
  have hτ : ComputableInPolyTime τ encUnary encCNF :=
    (of_eq (f := fun φ : Cslib.Logic.PL.CNF ℕ ↦ φ)
      (encIn := encList (encList (encPair encNat encBool))) (encOut := encCNF)
      fun _ ↦ rfl).comp (hpos.cons' (hneg.cons' (const [])))
  have hmem : ∀ n, τ n ∈ UNSAT := by
    intro n ⟨σ, hσ⟩
    cases h : σ n <;> simp [τ, h] at hσ
  have hinj : Function.Injective τ := by
    intro m n hmn
    simpa [τ] using hmn
  exact ⟨P, τ, hτ, hmem, hinj, psimulates_adjoinFamily_self P hτ hmem,
    hasPolyProofs_adjoinFamily P hτ hmem⟩

end FamilyExtension

end PaperLib.ProofSystem
