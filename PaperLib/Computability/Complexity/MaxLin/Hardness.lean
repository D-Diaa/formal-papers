module

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import PaperLib.Computability.Complexity.MaxLin.Defs

import CslibFrontier.Computability.Complexity.FineGrained.ThreeOccurrenceReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import PaperLib.Computability.Complexity.MaxLin.AGReductionTime

/-!
# Exponential-Time Hardness of Gap Maximum Linear Equations (`GapMaxLin`)

This module proves the linear-size reduction from bounded-occurrence `3`-SAT to constant-gap
maximum linear equations `PaperLib.Computability.GapMaxLin` over arbitrary finite fields due to
Bitansky, Harsha, Ishai, Rothblum, and Wu (FOCS 2024, Theorem 6.3) strictly under standard Lean
axioms via the constructive Garcia–Stichtenoth algebraic-geometry multiplication-code pipeline in
`PaperLib.Computability.Complexity.MaxLin.AGReductionTime`, together with the `C = 0` base
case, deterministic and randomized subexponential transfer lemmas, the perfect-completeness
(`c = 1`) polynomial-time contrast, and the exponential-time hardness consequence under `ETH`.

## Main definitions

* `PaperLib.Computability.GapMaxLinBoundedAspect`: `GapMaxLin R c s` restricted to systems with at
  most `C₀ * numVars` equations.

## Main results

* `PaperLib.Computability.bitanskyEtAl_boundedOccThreeSAT_to_gapMaxLin`:
  Bitansky–Harsha–Ishai–Rothblum–Wu (FOCS 2024, Theorem 6.3) linear-size polynomial-time reduction
  from bounded-occurrence `3`-SAT to `(c, s)`-Gap-MAXLIN over any finite field `F`.
* `PaperLib.Computability.boundedOccThreeSAT_to_gapMaxLin_zero`: direct `C = 0` base case of the
  bounded-occurrence `GapMaxLin` reduction.
* `PaperLib.Computability.solvesPromiseInSubexpTime_of_boundedOccReduction`: deterministic
  subexponential-time pullback from aspect-bounded `GapMaxLin` to `ThreeSATThree`.
* `PaperLib.Computability.solvesWithErrorInSubexpTime_of_boundedOccReduction`: randomized
  subexponential-time pullback from aspect-bounded `GapMaxLin` to `ThreeSATThree`.
* `PaperLib.Computability.solvesPromiseInSubexpTime_perfect_gapMaxLin`: subexponential (in fact
  polynomial-time) solvability at `c = 1`, demonstrating sharpness of `c < 1`.
* `PaperLib.Computability.eth_hard_gapMaxLin`: under `ETH`, aspect-bounded `GapMaxLin F c s`
  requires exponential time `2 ^ (δ * n)` for some `0 < s < c < 1` and `δ > 0`.

## References

* Nir Bitansky, Prahladh Harsha, Yuval Ishai, Ron D. Rothblum, and David J. Wu, *Dot-Product Proofs
  and Their Applications*, 2024 IEEE 65th Annual Symposium on Foundations of Computer Science
  (FOCS), pp. 806–825, 2024, `doi:10.1109/FOCS61266.2024.00057`.
* Russell Impagliazzo and Ramamohan Paturi, *On the complexity of k-SAT*, J. Comput. System Sci. 62
  (2001), no. 2, 367–375, `doi:10.1006/jcss.2000.1727`.
-/

public section

namespace PaperLib.Computability

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open PaperLib.Computability.TruncatedSeries
open scoped BigOperators Matrix

/-- Aspect-bounded `(c, s)`-Gap-MAXLIN promise problem: instances of `GapMaxLin R c s` whose number
of equations satisfies `numEqs ≤ C₀ * numVars`. -/
def GapMaxLinBoundedAspect (R : Type*) [Ring R] [DecidableEq R]
    (c s : ℝ) (hcs : s ≤ c) (C₀ : ℕ) : PromiseProblem (LinearSystemInstance R) where
  yes := {I ∈ (GapMaxLin R c s hcs).yes | I.numEqs ≤ C₀ * I.numVars}
  no := {I ∈ (GapMaxLin R c s hcs).no | I.numEqs ≤ C₀ * I.numVars}
  disjoint := (GapMaxLin R c s hcs).disjoint.mono (fun _ h => h.1) (fun _ h => h.1)

theorem mem_yes_gapMaxLinBoundedAspect_iff {R : Type*} [Ring R] [DecidableEq R]
    {c s : ℝ} {hcs : s ≤ c} {C₀ : ℕ} {I : LinearSystemInstance R} :
    I ∈ (GapMaxLinBoundedAspect R c s hcs C₀).yes ↔
      I ∈ (GapMaxLin R c s hcs).yes ∧ I.numEqs ≤ C₀ * I.numVars := Iff.rfl

theorem mem_no_gapMaxLinBoundedAspect_iff {R : Type*} [Ring R] [DecidableEq R]
    {c s : ℝ} {hcs : s ≤ c} {C₀ : ℕ} {I : LinearSystemInstance R} :
    I ∈ (GapMaxLinBoundedAspect R c s hcs C₀).no ↔
      I ∈ (GapMaxLin R c s hcs).no ∧ I.numEqs ≤ C₀ * I.numVars := Iff.rfl

/-- **Bitansky–Harsha–Ishai–Rothblum–Wu Bounded-Occurrence `3`-SAT to `GapMaxLin` Reduction**
(N. Bitansky, P. Harsha, Y. Ishai, R. D. Rothblum, and D. J. Wu, *"Dot-Product Proofs and Their
Applications"*, 2024 IEEE 65th Annual Symposium on Foundations of Computer Science (FOCS), Theorem
6.3, pp. 806–825, `doi:10.1109/FOCS61266.2024.00057`): for every finite field `F` and every
variable-occurrence bound `C`, there exist completeness and soundness constants `0 < s < c < 1`, a
linear blowup factor `K`, and a polynomial-time reduction `f` mapping `3`-CNF formulas in which
every variable occurs in at most `C` clauses to `LinearSystemInstance F` instances with linear
variable and equation counts (`1 ≤ m' ≤ K * n + K` and `n' ≤ K * n + K`, where `n = φ.numVars`),
mapping satisfiable formulas to YES-instances and unsatisfiable formulas to NO-instances of
`GapMaxLin F c s`. -/
theorem bitanskyEtAl_boundedOccThreeSAT_to_gapMaxLin
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (C : ℕ) :
    ∃ (c s : ℝ) (hcs : s ≤ c) (K : ℕ) (f : CNF ℕ → LinearSystemInstance F),
      0 < s ∧ s < c ∧ c < 1 ∧
      ComputableInPolyTime f encCNF (encLinearSystemInstance F) ∧
      ∀ φ : CNF ℕ, (∀ cl ∈ φ, cl.length ≤ 3) → (∀ v, φ.occurrences v ≤ C) →
        1 ≤ (f φ).numEqs ∧
        (f φ).numVars ≤ K * φ.numVars + K ∧
        (f φ).numEqs ≤ K * φ.numVars + K ∧
        (φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).yes) ∧
        (¬ φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).no) :=
  bitanskyEtAl_boundedOccThreeSAT_to_gapMaxLin_proved F C

private theorem trivialNoOneVar_unsatCount {F : Type*} [Ring F] [Nontrivial F] [DecidableEq F]
    (x : Fin 1 → F) :
    (⟨1, 1, 0, fun _ => 1⟩ : LinearSystemInstance F).unsatCount x = 1 := by
  rw [LinearSystemInstance.unsatCount_eq_hammingNorm]
  have hres : (0 : Matrix (Fin 1) (Fin 1) F) *ᵥ x - (fun _ => (1 : F)) = fun _ => (-1 : F) := by
    ext i
    simp
  rw [hres, hammingNorm]
  have hne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  simp [hne]

private theorem trivialYesOneVar_unsatCount {F : Type*} [Ring F] [DecidableEq F]
    (x : Fin 1 → F) :
    (⟨1, 1, 0, fun _ => 0⟩ : LinearSystemInstance F).unsatCount x = 0 := by
  rw [LinearSystemInstance.unsatCount_zero_iff]
  ext i
  simp

/-- **Direct `C = 0` Base Case:** when no variable occurs in any clause (`C = 0`), every clause is
empty, so satisfiability reduces in polynomial time to checking `φ.isEmpty` and emitting a
`1 × 1` consistent or inconsistent linear system over `F`. -/
theorem boundedOccThreeSAT_to_gapMaxLin_zero
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ (c s : ℝ) (hcs : s ≤ c) (K : ℕ) (f : CNF ℕ → LinearSystemInstance F),
      0 < s ∧ s < c ∧ c < 1 ∧
      ComputableInPolyTime f encCNF (encLinearSystemInstance F) ∧
      ∀ φ : CNF ℕ, (∀ cl ∈ φ, cl.length ≤ 3) → (∀ v, φ.occurrences v ≤ 0) →
        1 ≤ (f φ).numEqs ∧
        (f φ).numVars ≤ K * φ.numVars + K ∧
        (f φ).numEqs ≤ K * φ.numVars + K ∧
        (φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).yes) ∧
        (¬ φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).no) := by
  let f : CNF ℕ → LinearSystemInstance F := fun φ =>
    if φ.isEmpty then ⟨1, 1, 0, fun _ => 0⟩ else ⟨1, 1, 0, fun _ => 1⟩
  have hf_poly : ComputableInPolyTime f encCNF (encLinearSystemInstance F) := by
    have hempty : ComputableInPolyTime (List.isEmpty : CNF ℕ → Bool) encCNF encBool := by fun_prop
    exact ComputableInPolyTime.ite' hempty (.const _) (.const _)
  refine ⟨3 / 4, 1 / 4, by norm_num, 1, f, by norm_num, by norm_num, by norm_num, hf_poly, ?_⟩
  intro φ _ hocc
  cases φ with
  | nil =>
    refine ⟨by simp [f], by simp [f], by simp [f], fun _ => ?_, fun hnsat => ?_⟩
    · rw [show f [] = ⟨1, 1, 0, fun _ => 0⟩ from rfl]
      refine mem_yes_gapMaxLin_iff.mpr ⟨fun _ => 0, ?_⟩
      rw [trivialYesOneVar_unsatCount]
      dsimp only
      norm_num
    · exact absurd ⟨fun _ => false, rfl⟩ hnsat
  | cons cl rest =>
    have hcl_nil : cl = [] := by
      cases cl with
      | nil => rfl
      | cons lit lits =>
        have hpos : 1 ≤ CNF.occurrences ((lit :: lits) :: rest) lit.1 := by
          simp only [CNF.occurrences, List.countP_cons]
          have hmem : decide (∃ l ∈ lit :: lits, l.1 = lit.1) = true :=
            decide_eq_true ⟨lit, List.mem_cons_self, rfl⟩
          rw [hmem]
          simp
        exact absurd (hpos.trans (hocc lit.1)) (by decide)
    subst hcl_nil
    have hnsat : ¬ CNF.Satisfiable ([] :: rest) := by
      rintro ⟨σ, hσ⟩
      simpa using (CNF.eval_eq_true_iff σ ([] :: rest)).mp hσ [] List.mem_cons_self
    refine ⟨by simp [f], by simp [f], by simp [f], fun hsat => absurd hsat hnsat, fun _ => ?_⟩
    rw [show f ([] :: rest) = ⟨1, 1, 0, fun _ => 1⟩ from rfl]
    refine mem_no_gapMaxLin_iff.mpr fun x => ?_
    rw [trivialNoOneVar_unsatCount]
    dsimp only
    norm_num

private def padDummyVars {F : Type*} [Zero F] (extra : ℕ) (I : LinearSystemInstance F) :
    LinearSystemInstance F where
  numEqs := I.numEqs
  numVars := I.numVars + extra
  matrix := Matrix.of fun i j => if h : j.val < I.numVars then I.matrix i ⟨j.val, h⟩ else 0
  rhs := I.rhs

private theorem mulVec_padDummyVars {F : Type*} [Ring F] (extra : ℕ)
    (I : LinearSystemInstance F) :
    ∀ x : Fin (padDummyVars extra I).numVars → F,
      (padDummyVars extra I).matrix *ᵥ x =
        I.matrix *ᵥ fun j : Fin I.numVars => x ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩ := by
  unfold padDummyVars
  dsimp only
  intro x
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.val_castAdd,
    Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_natAdd]
  have hnot : ∀ r : Fin extra, ¬ I.numVars + r.val < I.numVars := fun r => by omega
  simp [hnot]
  rfl

private theorem unsatCount_padDummyVars {F : Type*} [Ring F] [DecidableEq F] (extra : ℕ)
    (I : LinearSystemInstance F) (x : Fin (padDummyVars extra I).numVars → F) :
    (padDummyVars extra I).unsatCount x =
      I.unsatCount fun j : Fin I.numVars => x ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩ := by
  rw [LinearSystemInstance.unsatCount_eq_hammingNorm,
    LinearSystemInstance.unsatCount_eq_hammingNorm, mulVec_padDummyVars]
  rfl

private theorem numEqs_padDummyVars {F : Type*} [Zero F] (extra : ℕ)
    (I : LinearSystemInstance F) : (padDummyVars extra I).numEqs = I.numEqs := rfl

private theorem mem_yes_padDummyVars_iff {F : Type*} [Ring F] [DecidableEq F]
    {c s : ℝ} {hcs : s ≤ c} (extra : ℕ) (I : LinearSystemInstance F) :
    padDummyVars extra I ∈ (GapMaxLin F c s hcs).yes ↔ I ∈ (GapMaxLin F c s hcs).yes := by
  rw [mem_yes_gapMaxLin_iff, mem_yes_gapMaxLin_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩, ?_⟩
    rwa [unsatCount_padDummyVars, numEqs_padDummyVars] at hx
  · rintro ⟨x₀, hx₀⟩
    let x : Fin (padDummyVars extra I).numVars → F := fun j =>
      if h : j.val < I.numVars then x₀ ⟨j.val, h⟩ else 0
    refine ⟨x, ?_⟩
    have hproj : (fun j : Fin I.numVars => x ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩) =
        x₀ := by
      ext j
      simp [x, j.isLt]
    rw [unsatCount_padDummyVars, numEqs_padDummyVars, hproj]
    exact hx₀

private theorem mem_no_padDummyVars_iff {F : Type*} [Ring F] [DecidableEq F]
    {c s : ℝ} {hcs : s ≤ c} (extra : ℕ) (I : LinearSystemInstance F) :
    padDummyVars extra I ∈ (GapMaxLin F c s hcs).no ↔ I ∈ (GapMaxLin F c s hcs).no := by
  rw [mem_no_gapMaxLin_iff, mem_no_gapMaxLin_iff]
  constructor
  · intro hno x₀
    let x : Fin (padDummyVars extra I).numVars → F := fun j =>
      if h : j.val < I.numVars then x₀ ⟨j.val, h⟩ else 0
    have hproj : (fun j : Fin I.numVars => x ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩) =
        x₀ := by
      ext j
      simp [x, j.isLt]
    have h := hno x
    rwa [unsatCount_padDummyVars, numEqs_padDummyVars, hproj] at h
  · intro hno x
    rw [unsatCount_padDummyVars, numEqs_padDummyVars]
    exact hno fun j => x ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩

private theorem toRaw_padDummyVars {F : Type*} [Zero F] (extra : ℕ)
    (I : LinearSystemInstance F) :
    (padDummyVars extra I).toRaw =
      (I.toRaw.1, (I.toRaw.2.1 + extra,
        (I.toRaw.2.2.1.map fun row => row ++ List.replicate extra 0, I.toRaw.2.2.2))) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [LinearSystemInstance.toRaw_numEqs, LinearSystemInstance.toRaw_numEqs]; rfl
  · rw [LinearSystemInstance.toRaw_numVars, LinearSystemInstance.toRaw_numVars]; rfl
  · rw [LinearSystemInstance.toRaw_rows, LinearSystemInstance.toRaw_rows]
    dsimp only [padDummyVars]
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
    simp only [List.length_ofFn] at hj₁
    simp only [Function.comp_apply, List.getElem_ofFn, Matrix.of_apply]
    by_cases hj : j < I.numVars
    · rw [dite_eq_left hj, List.getElem_append_left (by simpa using hj)]
      simp
    · rw [dite_eq_right hj, List.getElem_append_right (by simpa using Nat.not_lt.mp hj)]
      simp
  · rw [LinearSystemInstance.toRaw_rhs, LinearSystemInstance.toRaw_rhs]; rfl

private theorem computableInPolyTime_padDummyVars (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => padDummyVars p.2 p.1)
      (encPair (encLinearSystemInstance F) encUnary) (encLinearSystemInstance F) := by
  let eF := encFintypeFixed F
  let eM := encList (encList eF)
  let eV := encList eF
  let eMV := encPair eM eV
  let eNMV := encPair encUnary eMV
  let eSys := encLinearSystemInstance F
  let eIn := encPair eSys encUnary
  have hsys : ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => p.1.toRaw)
      eIn (encRawLinearSystem F) :=
    (computableInPolyTime_toRaw F).comp (ComputableInPolyTime.fst eSys encUnary)
  have hextra : ComputableInPolyTime Prod.snd eIn encUnary :=
    ComputableInPolyTime.snd eSys encUnary
  have hm : ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => p.1.toRaw.1)
      eIn encUnary :=
    (ComputableInPolyTime.fst encUnary eNMV).comp hsys
  have hsnd1 : ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => p.1.toRaw.2)
      eIn eNMV :=
    (ComputableInPolyTime.snd encUnary eNMV).comp hsys
  have hn : ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => p.1.toRaw.2.1)
      eIn encUnary :=
    (ComputableInPolyTime.fst encUnary eMV).comp hsnd1
  have hsnd2 : ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => p.1.toRaw.2.2)
      eIn eMV :=
    (ComputableInPolyTime.snd encUnary eMV).comp hsnd1
  have hrows : ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => p.1.toRaw.2.2.1)
      eIn eM :=
    (ComputableInPolyTime.fst eM eV).comp hsnd2
  have hrhs : ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => p.1.toRaw.2.2.2)
      eIn eV :=
    (ComputableInPolyTime.snd eM eV).comp hsnd2
  have hn' : ComputableInPolyTime (fun p : LinearSystemInstance F × ℕ => p.1.toRaw.2.1 + p.2)
      eIn encUnary := by
    have hadd : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
        (encPair encUnary encUnary) encUnary := by fun_prop
    exact hadd.comp (hn.prod hextra)
  have hzeros : ComputableInPolyTime
      (fun p : LinearSystemInstance F × ℕ => List.replicate p.2 (0 : F)) eIn eV :=
    ComputableInPolyTime.replicate hextra (.const 0)
  have hrows' : ComputableInPolyTime
      (fun p : LinearSystemInstance F × ℕ =>
        p.1.toRaw.2.2.1.map fun row => row ++ List.replicate p.2 (0 : F))
      eIn eM :=
    ComputableInPolyTime.mapWithInput hrows
      ((ComputableInPolyTime.listAppend eF).comp
        ((ComputableInPolyTime.snd eIn eV).prod
          (hzeros.comp (ComputableInPolyTime.fst eIn eV))))
  have hrawOut : ComputableInPolyTime
      (fun p : LinearSystemInstance F × ℕ =>
        (p.1.toRaw.1, (p.1.toRaw.2.1 + p.2,
          (p.1.toRaw.2.2.1.map fun row => row ++ List.replicate p.2 (0 : F),
            p.1.toRaw.2.2.2))))
      eIn (encRawLinearSystem F) :=
    hm.prod (hn'.prod (hrows'.prod hrhs))
  exact hrawOut.of_enc_eq fun p => by
    rw [encLinearSystemInstance_apply, toRaw_padDummyVars]

private theorem occurrences_le_count_vars :
    ∀ (φ : CNF ℕ) (v : ℕ), φ.occurrences v ≤ φ.vars.count v
  | [], _ => by simp [CNF.occurrences, CNF.vars]
  | cl :: rest, v => by
    have ih := occurrences_le_count_vars rest v
    simp only [CNF.occurrences] at ih
    have hvars : CNF.vars (cl :: rest) = cl.map Prod.fst ++ CNF.vars rest := by
      simp [CNF.vars]
    rw [CNF.occurrences, List.countP_cons, hvars, List.count_append]
    by_cases hex : ∃ l ∈ cl, l.1 = v
    · have hv : v ∈ cl.map Prod.fst := by
        obtain ⟨l, hl, rfl⟩ := hex
        exact List.mem_map_of_mem hl
      have hpos : 1 ≤ (cl.map Prod.fst).count v := List.count_pos_iff.mpr hv
      simp only [decide_eq_true hex, ↓reduceIte]
      omega
    · simp only [decide_eq_false hex, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

private def isThreeSATThreeFormula (φ : CNF ℕ) : Bool :=
  (φ.all fun cl => decide (cl.length ≤ 3)) &&
    (φ.vars.all fun v => decide (φ.vars.count v ≤ 3))

private theorem isThreeSATThreeFormula_eq_true_iff (φ : CNF ℕ) :
    isThreeSATThreeFormula φ = true ↔
      (∀ cl ∈ φ, cl.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) := by
  simp only [isThreeSATThreeFormula, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hw, ho⟩ => ⟨hw, fun v => ?_⟩, fun ⟨hw, ho⟩ => ⟨hw, fun v _ => ho v⟩⟩
  by_cases hv : v ∈ φ.vars
  · exact ho v hv
  · simp [List.count_eq_zero.mpr hv]

private theorem computableInPolyTime_isThreeSATThreeFormula :
    ComputableInPolyTime isThreeSATThreeFormula encCNF encBool := by
  unfold isThreeSATThreeFormula
  fun_prop

private def guardThreeSATThreeReduction {F : Type*} [Ring F]
    (f : CNF ℕ → LinearSystemInstance F) (φ : CNF ℕ) : LinearSystemInstance F :=
  if isThreeSATThreeFormula φ then
    padDummyVars (CNF.numVars φ + 1) (f φ)
  else
    ⟨1, 1, 0, fun _ => 1⟩

private theorem computableInPolyTime_guardThreeSATThreeReduction {F : Type}
    [Field F] [Fintype F] [DecidableEq F] {f : CNF ℕ → LinearSystemInstance F}
    (hf : ComputableInPolyTime f encCNF (encLinearSystemInstance F)) :
    ComputableInPolyTime (guardThreeSATThreeReduction f) encCNF (encLinearSystemInstance F) := by
  have hextra : ComputableInPolyTime (fun φ : CNF ℕ => CNF.numVars φ + 1) encCNF encUnary := by
    fun_prop
  have hpad := (computableInPolyTime_padDummyVars F).comp (hf.prod hextra)
  exact ComputableInPolyTime.ite' computableInPolyTime_isThreeSATThreeFormula hpad (.const _)

private theorem one_le_coeff_of_boundedOcc_spec {F : Type*} [Ring F] [DecidableEq F]
    {c s : ℝ} {hcs : s ≤ c} {K : ℕ} {f : CNF ℕ → LinearSystemInstance F}
    (hf_spec : ∀ φ : CNF ℕ, (∀ cl ∈ φ, cl.length ≤ 3) → (∀ v, φ.occurrences v ≤ 3) →
      1 ≤ (f φ).numEqs ∧
      (f φ).numVars ≤ K * φ.numVars + K ∧
      (f φ).numEqs ≤ K * φ.numVars + K ∧
      (φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).yes) ∧
      (¬ φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).no)) :
    1 ≤ K := by
  have hnil := hf_spec [] (by simp) (fun _ => by simp [CNF.occurrences])
  have h0 : CNF.numVars ([] : CNF ℕ) = 0 := by decide
  have h1 := hnil.1
  have h2 := hnil.2.2.1
  rw [h0, Nat.mul_zero, Nat.zero_add] at h2
  omega

/-- **Deterministic Subexponential Transfer:** any deterministic subexponential-time solver (in the
number of variables) for aspect-bounded `GapMaxLin F c s` pulls back along a linear-size
bounded-occurrence `3`-SAT reduction to a subexponential-time decider for `ThreeSATThree` in
`CNF.numVars`. -/
theorem solvesPromiseInSubexpTime_of_boundedOccReduction
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {c s : ℝ} {hcs : s ≤ c} (hs0 : 0 < s) {K : ℕ} {f : CNF ℕ → LinearSystemInstance F}
    (hf_poly : ComputableInPolyTime f encCNF (encLinearSystemInstance F))
    (hf_spec : ∀ φ : CNF ℕ, (∀ cl ∈ φ, cl.length ≤ 3) → (∀ v, φ.occurrences v ≤ 3) →
      1 ≤ (f φ).numEqs ∧
      (f φ).numVars ≤ K * φ.numVars + K ∧
      (f φ).numEqs ≤ K * φ.numVars + K ∧
      (φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).yes) ∧
      (¬ φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).no))
    (hsolv : SolvesPromiseInSubexpTime (GapMaxLinBoundedAspect F c s hcs K)
      (encLinearSystemInstance F) LinearSystemInstance.numVars) :
    DecidableInSubexpTime ThreeSATThree encCNF CNF.numVars := by
  have hK1 : 1 ≤ K := one_le_coeff_of_boundedOcc_spec hf_spec
  rw [← solvesPromiseInSubexpTime_ofSet_iff]
  refine SolvesPromiseInSubexpTime.of_promiseReduction
    (computableInPolyTime_guardThreeSATThreeReduction hf_poly)
    (fun φ hφ => ?_) (fun φ hφ => ?_) (c := K + 1) (fun φ => ?_) hsolv
  · obtain ⟨hw, ho, hsat⟩ := hφ
    have hok : isThreeSATThreeFormula φ = true :=
      (isThreeSATThreeFormula_eq_true_iff φ).mpr ⟨hw, ho⟩
    have hocc : ∀ v, φ.occurrences v ≤ 3 := fun v => (occurrences_le_count_vars φ v).trans (ho v)
    obtain ⟨_, _, heqs, hyes, _⟩ := hf_spec φ hw hocc
    simp only [guardThreeSATThreeReduction, hok, ↓reduceIte, mem_yes_gapMaxLinBoundedAspect_iff,
      mem_yes_padDummyVars_iff]
    refine ⟨hyes hsat, ?_⟩
    simp only [padDummyVars]
    calc (f φ).numEqs
        ≤ K * φ.numVars + K := heqs
      _ = K * (φ.numVars + 1) := by ring
      _ ≤ K * ((f φ).numVars + (φ.numVars + 1)) := Nat.mul_le_mul_left K (Nat.le_add_left _ _)
  · by_cases hok : isThreeSATThreeFormula φ = true
    · obtain ⟨hw, ho⟩ := (isThreeSATThreeFormula_eq_true_iff φ).mp hok
      have hnsat : ¬ φ.Satisfiable := fun hsat => hφ ⟨hw, ho, hsat⟩
      have hocc : ∀ v, φ.occurrences v ≤ 3 :=
        fun v => (occurrences_le_count_vars φ v).trans (ho v)
      obtain ⟨_, _, heqs, _, hno⟩ := hf_spec φ hw hocc
      simp only [guardThreeSATThreeReduction, hok, ↓reduceIte, mem_no_gapMaxLinBoundedAspect_iff,
        mem_no_padDummyVars_iff]
      refine ⟨hno hnsat, ?_⟩
      simp only [padDummyVars]
      calc (f φ).numEqs
          ≤ K * φ.numVars + K := heqs
        _ = K * (φ.numVars + 1) := by ring
        _ ≤ K * ((f φ).numVars + (φ.numVars + 1)) := Nat.mul_le_mul_left K (Nat.le_add_left _ _)
    · simp only [Bool.not_eq_true] at hok
      simp only [guardThreeSATThreeReduction, hok, Bool.false_eq_true, ↓reduceIte,
        mem_no_gapMaxLinBoundedAspect_iff, mem_no_gapMaxLin_iff]
      refine ⟨fun x => ?_, by omega⟩
      rw [trivialNoOneVar_unsatCount]
      simp only [Nat.cast_one, mul_one]
      linarith
  · dsimp only [guardThreeSATThreeReduction]
    split_ifs with hok
    · obtain ⟨hw, ho⟩ := (isThreeSATThreeFormula_eq_true_iff φ).mp hok
      have hvars := (hf_spec φ hw (fun v => (occurrences_le_count_vars φ v).trans (ho v))).2.1
      simp only [padDummyVars]
      calc (f φ).numVars + (φ.numVars + 1)
          ≤ (K * φ.numVars + K) + (φ.numVars + 1) := Nat.add_le_add_right hvars _
        _ = (K + 1) * φ.numVars + (K + 1) := by ring
    · change 1 ≤ (K + 1) * φ.numVars + (K + 1)
      omega

/-- **Randomized Subexponential Transfer:** any randomized subexponential-time solver with error
profile `E` (in the number of variables) for aspect-bounded `GapMaxLin F c s` pulls back along a
linear-size bounded-occurrence `3`-SAT reduction to a randomized subexponential-time solver for
`ThreeSATThree` in `CNF.numVars`. -/
theorem solvesWithErrorInSubexpTime_of_boundedOccReduction
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (E : ErrorModel)
    {c s : ℝ} {hcs : s ≤ c} (hs0 : 0 < s) {K : ℕ} {f : CNF ℕ → LinearSystemInstance F}
    (hf_poly : ComputableInPolyTime f encCNF (encLinearSystemInstance F))
    (hf_spec : ∀ φ : CNF ℕ, (∀ cl ∈ φ, cl.length ≤ 3) → (∀ v, φ.occurrences v ≤ 3) →
      1 ≤ (f φ).numEqs ∧
      (f φ).numVars ≤ K * φ.numVars + K ∧
      (f φ).numEqs ≤ K * φ.numVars + K ∧
      (φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).yes) ∧
      (¬ φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).no))
    (hsolv : SolvesWithErrorInSubexpTime (GapMaxLinBoundedAspect F c s hcs K)
      (encLinearSystemInstance F) E LinearSystemInstance.numVars) :
    SolvesWithErrorInSubexpTime (PromiseProblem.ofSet ThreeSATThree) encCNF E CNF.numVars := by
  have hK1 : 1 ≤ K := one_le_coeff_of_boundedOcc_spec hf_spec
  refine SolvesWithErrorInSubexpTime.of_promiseReduction
    (computableInPolyTime_guardThreeSATThreeReduction hf_poly)
    (fun φ hφ => ?_) (fun φ hφ => ?_) (c := K + 1) (fun φ => ?_) hsolv
  · obtain ⟨hw, ho, hsat⟩ := hφ
    have hok : isThreeSATThreeFormula φ = true :=
      (isThreeSATThreeFormula_eq_true_iff φ).mpr ⟨hw, ho⟩
    have hocc : ∀ v, φ.occurrences v ≤ 3 := fun v => (occurrences_le_count_vars φ v).trans (ho v)
    obtain ⟨_, _, heqs, hyes, _⟩ := hf_spec φ hw hocc
    simp only [guardThreeSATThreeReduction, hok, ↓reduceIte, mem_yes_gapMaxLinBoundedAspect_iff,
      mem_yes_padDummyVars_iff]
    refine ⟨hyes hsat, ?_⟩
    simp only [padDummyVars]
    calc (f φ).numEqs
        ≤ K * φ.numVars + K := heqs
      _ = K * (φ.numVars + 1) := by ring
      _ ≤ K * ((f φ).numVars + (φ.numVars + 1)) := Nat.mul_le_mul_left K (Nat.le_add_left _ _)
  · by_cases hok : isThreeSATThreeFormula φ = true
    · obtain ⟨hw, ho⟩ := (isThreeSATThreeFormula_eq_true_iff φ).mp hok
      have hnsat : ¬ φ.Satisfiable := fun hsat => hφ ⟨hw, ho, hsat⟩
      have hocc : ∀ v, φ.occurrences v ≤ 3 :=
        fun v => (occurrences_le_count_vars φ v).trans (ho v)
      obtain ⟨_, _, heqs, _, hno⟩ := hf_spec φ hw hocc
      simp only [guardThreeSATThreeReduction, hok, ↓reduceIte, mem_no_gapMaxLinBoundedAspect_iff,
        mem_no_padDummyVars_iff]
      refine ⟨hno hnsat, ?_⟩
      simp only [padDummyVars]
      calc (f φ).numEqs
          ≤ K * φ.numVars + K := heqs
        _ = K * (φ.numVars + 1) := by ring
        _ ≤ K * ((f φ).numVars + (φ.numVars + 1)) := Nat.mul_le_mul_left K (Nat.le_add_left _ _)
    · simp only [Bool.not_eq_true] at hok
      simp only [guardThreeSATThreeReduction, hok, Bool.false_eq_true, ↓reduceIte,
        mem_no_gapMaxLinBoundedAspect_iff, mem_no_gapMaxLin_iff]
      refine ⟨fun x => ?_, by omega⟩
      rw [trivialNoOneVar_unsatCount]
      simp only [Nat.cast_one, mul_one]
      linarith
  · dsimp only [guardThreeSATThreeReduction]
    split_ifs with hok
    · obtain ⟨hw, ho⟩ := (isThreeSATThreeFormula_eq_true_iff φ).mp hok
      have hvars := (hf_spec φ hw (fun v => (occurrences_le_count_vars φ v).trans (ho v))).2.1
      simp only [padDummyVars]
      calc (f φ).numVars + (φ.numVars + 1)
          ≤ (K * φ.numVars + K) + (φ.numVars + 1) := Nat.add_le_add_right hvars _
        _ = (K + 1) * φ.numVars + (K + 1) := by ring
    · change 1 ≤ (K + 1) * φ.numVars + (K + 1)
      omega

/-- **Sharpness of `c < 1`:** when `c = 1` and `s < 1`, `GapMaxLin F 1 s` is solvable in
subexponential (in fact polynomial) time unconditionally. -/
theorem solvesPromiseInSubexpTime_perfect_gapMaxLin
    (F : Type) [Field F] [Fintype F] [DecidableEq F] {s : ℝ} (hs : s < 1) :
    SolvesPromiseInSubexpTime (GapMaxLin F 1 s hs.le)
      (encLinearSystemInstance F) LinearSystemInstance.numVars := fun _ hδ =>
  (SolvesPromiseInExpTime.of_mem_PromiseP (gapMaxLin_perfect_mem_PromiseP F hs)).mono hδ.le

/-- **`ETH`-Hardness of Aspect-Bounded `GapMaxLin`:** for every finite field `F`, assuming `ETH`,
there exist `0 < s < c < 1`, `C₀ : ℕ`, and `δ > 0` such that `GapMaxLinBoundedAspect F c s hcs C₀`
(`m ≤ C₀ * n`) cannot be solved deterministically in time `2 ^ (δ * numVars) · poly(|I|)`. -/
theorem eth_hard_gapMaxLin
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (hETH : ETH) :
    ∃ (c s : ℝ) (hcs : s ≤ c) (C₀ : ℕ) (δ : ℝ),
      0 < s ∧ s < c ∧ c < 1 ∧ 0 < C₀ ∧ 0 < δ ∧
      ¬ SolvesPromiseInExpTime (GapMaxLinBoundedAspect F c s hcs C₀)
          (encLinearSystemInstance F) LinearSystemInstance.numVars δ := by
  obtain ⟨c, s, hcs, K, f, hs0, hsc, hc1, hf_poly, hf_spec⟩ :=
    bitanskyEtAl_boundedOccThreeSAT_to_gapMaxLin F 3
  have hK_pos : 0 < K := one_le_coeff_of_boundedOcc_spec hf_spec
  have hnot_sub : ¬ SolvesPromiseInSubexpTime (GapMaxLinBoundedAspect F c s hcs K)
      (encLinearSystemInstance F) LinearSystemInstance.numVars := fun hsub =>
    hETH.not_decidableInSubexpTime_threeSATThree_numVars
      (solvesPromiseInSubexpTime_of_boundedOccReduction F hs0 hf_poly hf_spec hsub)
  simp only [SolvesPromiseInSubexpTime, not_forall, exists_prop] at hnot_sub
  obtain ⟨δ, hδ, hnot⟩ := hnot_sub
  exact ⟨c, s, hcs, K, δ, hs0, hsc, hc1, hK_pos, hδ, hnot⟩

end PaperLib.Computability
