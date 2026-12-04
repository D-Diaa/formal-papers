module

public import CslibFrontier.Computability.Complexity.ProofSystem
public import PaperLib.Computability.ProofComplexity.PrenexCNF
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# QBF Refutation Systems, Existential Restrictions, and Naturalness

This module builds Cook–Reckhow QBF refutation systems (`QBFProofSystem`) on top of
`PaperLib.PrenexQBF.PCNF` and `Cslib.Complexity.ProofSystem`, develops partial variable
restrictions with prefix block coalescing (`PCNF.restrict`, `PCNF.restrictVar`), establishes
preservation of well-formedness and falsity under existential restrictions, and formalizes
Beame–Kautz–Sabharwal closure under restrictions and naturalness (`ClosedUnderRestrictions`,
`StronglyClosedUnderRestrictions`, `IsNatural`) together with general simulation and separation
combinators, all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.PCNF.coalescePrefix`, `PaperLib.PrenexQBF.PCNF.restrict`,
  `PaperLib.PrenexQBF.PCNF.IsExistRestriction`, `PaperLib.PrenexQBF.PCNF.restrictVar`:
  partial variable restrictions with quantifier block coalescing.
* `PaperLib.PrenexQBF.minProofSize`: minimum proof bit-length in a Cook–Reckhow proof system.
* `PaperLib.PrenexQBF.StrictlyStronger`: strict polynomial simulation (`Q ≤_p P` and
  `P ≰ Q`).
* `PaperLib.PrenexQBF.Incomparable`: mutual non-simulation between proof systems.
* `PaperLib.PrenexQBF.ofCertChecker`: Cook–Reckhow proof system constructed from a total
  certificate decoder and a polynomial-time Boolean verifier.
* `PaperLib.PrenexQBF.falseEmptyPCNF`, `PaperLib.PrenexQBF.FalsePCNF`,
  `PaperLib.PrenexQBF.QBFProofSystem`: the language of well-formed false p-CNF QBFs and
  Cook–Reckhow QBF refutation systems.
* `PaperLib.PrenexQBF.ClosedUnderRestrictions`,
  `PaperLib.PrenexQBF.StronglyClosedUnderRestrictions`,
  `PaperLib.PrenexQBF.IsNatural`: restriction closure and naturalness for QBF proof systems.

## Main results

* `PaperLib.PrenexQBF.PCNF.WellFormed.restrict`,
  `PaperLib.PrenexQBF.PCNF.IsFalse.restrict`: existential restrictions preserve
  well-formedness and falsity.
* `PaperLib.PrenexQBF.simulates_iff_minProofSize`: characterization of Cook–Reckhow
  simulation via minimum proof sizes.
* `PaperLib.PrenexQBF.not_simulates_of_poly_of_exp`: exponential lower bounds vs. polynomial
  upper bounds yield non-simulation.
* `PaperLib.PrenexQBF.le_minProofSize_ofCertChecker_list`: line-count lower bound transfer
  for line-based `ofCertChecker` proof systems.
* `PaperLib.PrenexQBF.psimulates_ofCertChecker_of_translate`,
  `PaperLib.PrenexQBF.psimulates_ofCertChecker_of_imp`: p-simulation transfer for
  certificate translators and rule-set inclusions.
* `PaperLib.PrenexQBF.StronglyClosedUnderRestrictions.closedUnderRestrictions`,
  `PaperLib.PrenexQBF.closedUnderRestrictions_ofCertChecker`: restriction closure criteria.
* `PaperLib.PrenexQBF.not_isNatural_of_restrict_poly_exp`,
  `PaperLib.PrenexQBF.not_simulates_of_closedUnderRestrictions_poly_exp`: unnaturalness and
  non-simulation criteria via existential restrictions.

## References

* S. A. Cook and R. A. Reckhow, "The relative efficiency of propositional proof systems",
  *Journal of Symbolic Logic* 44(1):36–50, 1979, doi:10.2307/2273702.
* P. Beame, H. A. Kautz, and A. Sabharwal, "Towards understanding and harnessing the potential of
  clause learning", *Journal of Artificial Intelligence Research* 22:319–351, 2004,
  doi:10.1613/jair.1410.
* M. Mahajan and G. Sood, "QBF Merge Resolution is powerful but unnatural", *Logical Methods in
  Computer Science* 20(3):22:1–22:25, 2024, doi:10.46298/lmcs-20(3:22)2024.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Partial assignments and restrictions -/

namespace PCNF

/-- Normalize a quantifier prefix by dropping empty variable blocks and merging adjacent blocks
that carry the same quantifier polarity. -/
@[expose]
def coalescePrefix : List (Bool × List ℕ) → List (Bool × List ℕ)
  | [] => []
  | (q, Z) :: rest =>
    if Z.isEmpty then coalescePrefix rest
    else
      match coalescePrefix rest with
      | [] => [(q, Z)]
      | (q', Z') :: tail =>
        if q == q' then (q, Z ++ Z') :: tail
        else (q, Z) :: (q', Z') :: tail

/-- Empty prefix coalesces to empty. -/
@[simp]
theorem coalescePrefix_nil : coalescePrefix [] = [] := rfl

/-- Dropping an empty leading block in `coalescePrefix`. -/
@[simp]
theorem coalescePrefix_cons_nil (q : Bool) (rest : List (Bool × List ℕ)) :
    coalescePrefix ((q, []) :: rest) = coalescePrefix rest := rfl

/-- Coalescing a singleton nonempty block leaves it unchanged. -/
theorem coalescePrefix_singleton_of_ne_nil {q : Bool} {Z : List ℕ} (hZ : Z ≠ []) :
    coalescePrefix [(q, Z)] = [(q, Z)] := by
  simp [coalescePrefix, List.isEmpty_eq_false_iff.2 hZ]

/-- Coalescing a nonempty block in front of a nonempty coalesced tail. -/
theorem coalescePrefix_cons_cons_of_ne_nil {q q' : Bool} {Z Z' : List ℕ}
    {rest tail : List (Bool × List ℕ)} (hZ : Z ≠ [])
    (hrest : coalescePrefix rest = (q', Z') :: tail) :
    coalescePrefix ((q, Z) :: rest) =
      if q == q' then (q, Z ++ Z') :: tail else (q, Z) :: (q', Z') :: tail := by
  simp [coalescePrefix, List.isEmpty_eq_false_iff.2 hZ, hrest]

/-- `coalescePrefix` preserves the flattened variable list in exact order. -/
theorem flatMap_coalescePrefix : ∀ qs : List (Bool × List ℕ),
    (coalescePrefix qs).flatMap Prod.snd = qs.flatMap Prod.snd
  | [] => rfl
  | (q, Z) :: rest => by
    simp only [coalescePrefix, List.flatMap_cons]
    by_cases hZ : Z.isEmpty = true
    · simp only [hZ, ↓reduceIte]
      rw [flatMap_coalescePrefix rest, List.isEmpty_iff.1 hZ, List.nil_append]
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      rcases h : coalescePrefix rest with _ | ⟨⟨q', Z'⟩, tail⟩
      · have hfr := flatMap_coalescePrefix rest
        rw [h, List.flatMap_nil] at hfr
        simp [← hfr]
      · dsimp only
        by_cases hqq : (q == q') = true
        · simp only [hqq, ↓reduceIte, List.flatMap_cons, List.append_assoc]
          have hfr := flatMap_coalescePrefix rest
          rw [h, List.flatMap_cons] at hfr
          rw [← hfr]
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
          have hfr := flatMap_coalescePrefix rest
          rw [h, List.flatMap_cons] at hfr
          rw [← hfr]

/-- `coalescePrefix` preserves the filtered variable list of each quantifier polarity `p`. -/
theorem flatMap_filter_coalescePrefix (p : Bool) : ∀ qs : List (Bool × List ℕ),
    ((coalescePrefix qs).filter fun b ↦ b.1 == p).flatMap Prod.snd =
      (qs.filter fun b ↦ b.1 == p).flatMap Prod.snd
  | [] => rfl
  | (q, Z) :: rest => by
    simp only [coalescePrefix]
    by_cases hZ : Z.isEmpty = true
    · simp only [hZ, ↓reduceIte]
      rw [flatMap_filter_coalescePrefix p rest, List.isEmpty_iff.1 hZ]
      cases hqp : (q == p) <;> simp [hqp]
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      have ih := flatMap_filter_coalescePrefix p rest
      rcases h : coalescePrefix rest with _ | ⟨⟨q', Z'⟩, tail⟩
      · rw [h] at ih
        cases hqp : (q == p) <;> simp [hqp, ← ih]
      · rw [h] at ih
        dsimp only
        by_cases hqq : (q == q') = true
        · have hqeq : q = q' := beq_iff_eq.1 hqq
          subst hqeq
          simp only [hqq, ↓reduceIte]
          cases hqp : (q == p) <;> simp [hqp, List.append_assoc, ← ih]
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte]
          cases hqp : (q == p) <;> cases hq'p : (q' == p) <;> simp [hqp, hq'p, ← ih]

/-- Every block in `coalescePrefix qs` is nonempty. -/
theorem ne_nil_of_mem_coalescePrefix : ∀ (qs : List (Bool × List ℕ)) {b : Bool × List ℕ},
    b ∈ coalescePrefix qs → b.2 ≠ []
  | [], _, hb => by simp [coalescePrefix] at hb
  | (q, Z) :: rest, b, hb => by
    simp only [coalescePrefix] at hb
    by_cases hZ : Z.isEmpty = true
    · simp only [hZ, ↓reduceIte] at hb
      exact ne_nil_of_mem_coalescePrefix rest hb
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hb
      have hZne : Z ≠ [] := List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 hZ)
      have ih := @ne_nil_of_mem_coalescePrefix rest
      rcases h : coalescePrefix rest with _ | ⟨⟨q', Z'⟩, tail⟩
      · simp only [h, List.mem_singleton] at hb
        subst hb; exact hZne
      · rw [h] at ih
        simp only [h] at hb
        by_cases hqq : (q == q') = true
        · simp only [hqq, ↓reduceIte, List.mem_cons] at hb
          rcases hb with rfl | hb
          · simp [hZne]
          · exact ih (List.mem_cons_of_mem _ hb)
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hZne
          · exact ih (List.mem_cons.2 hb)

/-- `coalescePrefix qs` has strictly alternating quantifier polarities. -/
theorem isChain_coalescePrefix : ∀ qs : List (Bool × List ℕ),
    (coalescePrefix qs).IsChain (fun b₁ b₂ ↦ b₁.1 ≠ b₂.1)
  | [] => List.isChain_nil
  | (q, Z) :: rest => by
    simp only [coalescePrefix]
    by_cases hZ : Z.isEmpty = true
    · simp only [hZ, ↓reduceIte]
      exact isChain_coalescePrefix rest
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      have ih := isChain_coalescePrefix rest
      rcases h : coalescePrefix rest with _ | ⟨⟨q', Z'⟩, tail⟩
      · exact List.isChain_singleton _
      · rw [h] at ih
        dsimp only
        by_cases hqq : (q == q') = true
        · simp only [hqq, ↓reduceIte]
          cases tail with
          | nil => exact List.isChain_singleton _
          | cons b₃ tail' =>
            rw [List.isChain_cons_cons] at ih ⊢
            have hqeq : q = q' := beq_iff_eq.1 hqq
            exact ⟨hqeq ▸ ih.1, ih.2⟩
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte, List.isChain_cons_cons]
          have hqne : q ≠ q' := fun he ↦ hqq (beq_iff_eq.2 he)
          exact ⟨hqne, ih⟩

/-- `coalescePrefix` never increases the `encQPrefix` bit-length. -/
theorem length_encQPrefix_coalescePrefix_le : ∀ qs : List (Bool × List ℕ),
    (encQPrefix (coalescePrefix qs)).length ≤ (encQPrefix qs).length
  | [] => le_rfl
  | (q, Z) :: rest => by
    simp only [coalescePrefix]
    have ih := length_encQPrefix_coalescePrefix_le rest
    by_cases hZ : Z.isEmpty = true
    · simp only [hZ, ↓reduceIte]
      refine ih.trans ?_
      change (encList _ rest).length ≤ (encList _ ((q, Z) :: rest)).length
      simp only [encList_cons, List.length_append, length_frame]
      omega
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      rcases h : coalescePrefix rest with _ | ⟨⟨q', Z'⟩, tail⟩
      · rw [h] at ih
        simp only [encQPrefix_cons, encQPrefix_nil, List.length_append, List.length_nil] at ih ⊢
        omega
      · rw [h] at ih
        by_cases hqq : (q == q') = true
        · simp only [hqq, ↓reduceIte, encQPrefix_cons, List.length_append, length_frame,
            length_encPair, encList_append] at ih ⊢
          have hb : (encBool q).length = 1 := rfl
          have hb' : (encBool q').length = 1 := rfl
          omega
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte, encQPrefix_cons, List.length_append,
            length_frame] at ih ⊢
          omega

/-- `coalescePrefix` preserves two-player evaluation game semantics on every assignment. -/
theorem evalGame_coalescePrefix : ∀ (qs : List (Bool × List ℕ)) (φ : CNF ℕ) (p : Bool)
    (σ : ℕ → Bool),
    EvalGame (coalescePrefix qs) φ p σ ↔ EvalGame qs φ p σ
  | [], φ, p, σ => Iff.rfl
  | (q, Z) :: rest, φ, p, σ => by
    have ih := fun τ ↦ evalGame_coalescePrefix rest φ p τ
    simp only [coalescePrefix]
    by_cases hZ : Z.isEmpty = true
    · simp only [hZ, ↓reduceIte, ih σ]
      have hZnil : Z = [] := List.isEmpty_iff.1 hZ
      subst hZnil
      rw [evalGame_cons]
      simp only [List.not_mem_nil, not_false_eq_true]
      split_ifs
      · refine ⟨fun h ↦ ⟨σ, fun _ _ ↦ rfl, h⟩, fun ⟨α, hα, h⟩ ↦ ?_⟩
        rwa [show α = σ from funext fun v ↦ hα v trivial] at h
      · refine ⟨fun h α hα ↦ ?_, fun h ↦ h σ fun _ _ ↦ rfl⟩
        rwa [show α = σ from funext fun v ↦ hα v trivial]
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      rcases h : coalescePrefix rest with _ | ⟨⟨q', Z'⟩, tail⟩
      · rw [evalGame_cons, evalGame_cons]
        split_ifs
        · exact exists_congr fun α ↦ and_congr_right fun _ ↦ by
            simpa only [h, evalGame_nil] using ih α
        · exact forall_congr' fun α ↦ imp_congr_right fun _ ↦ by
            simpa only [h, evalGame_nil] using ih α
      · dsimp only
        by_cases hqq : (q == q') = true
        · have hqeq : q = q' := beq_iff_eq.1 hqq
          subst hqeq
          simp only [hqq, ↓reduceIte]
          have hmerge' : EvalGame ((q, Z ++ Z') :: tail) φ p σ ↔
              EvalGame ((q, Z) :: (q, Z') :: tail) φ p σ := by
            simp_rw [evalGame_cons]
            simp only [List.mem_append, not_or]
            split_ifs
            · constructor
              · rintro ⟨β, hβ, hg⟩
                refine ⟨fun v ↦ if v ∈ Z then β v else σ v, fun v hv ↦ by simp [hv], β,
                  fun v hv' ↦ ?_, hg⟩
                by_cases hv : v ∈ Z
                · simp [hv]
                · simp [hv, hβ v ⟨hv, hv'⟩]
              · rintro ⟨α, hα, β, hβ, hg⟩
                exact ⟨β, fun v ⟨hv, hv'⟩ ↦ (hβ v hv').trans (hα v hv), hg⟩
            · constructor
              · intro hall α hα β hβ
                exact hall β fun v ⟨hv, hv'⟩ ↦ (hβ v hv').trans (hα v hv)
              · intro hall β hβ
                refine hall (fun v ↦ if v ∈ Z then β v else σ v) (fun v hv ↦ by simp [hv]) β
                  fun v hv' ↦ ?_
                by_cases hv : v ∈ Z
                · simp [hv]
                · simp [hv, hβ v ⟨hv, hv'⟩]
          rw [hmerge', evalGame_cons, evalGame_cons]
          split_ifs
          · exact exists_congr fun α ↦ and_congr_right fun _ ↦ by simpa only [h] using ih α
          · exact forall_congr' fun α ↦ imp_congr_right fun _ ↦ by simpa only [h] using ih α
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte]
          rw [evalGame_cons, evalGame_cons]
          split_ifs
          · exact exists_congr fun α ↦ and_congr_right fun _ ↦ by simpa only [h] using ih α
          · exact forall_congr' fun α ↦ imp_congr_right fun _ ↦ by simpa only [h] using ih α

/-- Restrict a p-CNF QBF `Φ` by a partial assignment `ρ : ℕ → Option Bool`: remove assigned
variables from every prefix block, coalesce empty and adjacent same-polarity blocks, and apply
`Cslib.Logic.PL.CNF.restrictBy ρ` to the matrix. -/
@[expose, simps]
def restrict (Φ : PCNF) (ρ : ℕ → Option Bool) : PCNF where
  qprefix := coalescePrefix (Φ.qprefix.map fun b ↦ (b.1, b.2.filter fun v ↦ (ρ v).isNone))
  matrix := Φ.matrix.restrictBy ρ

/-- A partial assignment `ρ : ℕ → Option Bool` is an existential restriction of `Φ` if every
variable assigned by `ρ` lies in `Φ.existVars`. -/
@[expose]
def IsExistRestriction (Φ : PCNF) (ρ : ℕ → Option Bool) : Prop :=
  ∀ v : ℕ, (ρ v).isSome = true → v ∈ Φ.existVars

/-- Quantified variables of `Φ.restrict ρ`. -/
theorem vars_restrict (Φ : PCNF) (ρ : ℕ → Option Bool) :
    (Φ.restrict ρ).vars = Φ.vars.filter fun v ↦ (ρ v).isNone := by
  rw [vars_of_qprefix_eq (restrict_qprefix Φ ρ), flatMap_coalescePrefix,
    vars_of_qprefix_eq rfl]
  induction Φ.qprefix with
  | nil => rfl
  | cons b qs ih => simp [List.filter_append, ih]

/-- Existential variables of `Φ.restrict ρ`. -/
theorem existVars_restrict (Φ : PCNF) (ρ : ℕ → Option Bool) :
    (Φ.restrict ρ).existVars = Φ.existVars.filter fun v ↦ (ρ v).isNone := by
  have heq (qs : List (Bool × List ℕ)) :
      (qs.filter Prod.fst) = qs.filter fun b ↦ b.1 == true := by
    simp
  rw [existVars_of_qprefix_eq (restrict_qprefix Φ ρ), heq, flatMap_filter_coalescePrefix,
    existVars_of_qprefix_eq rfl]
  simp only [← heq]
  induction Φ.qprefix with
  | nil => rfl
  | cons b qs ih =>
    rcases b with ⟨_ | _, Z⟩ <;> simp [List.filter_append, ih]

/-- Universal variables of `Φ.restrict ρ`. -/
theorem univVars_restrict (Φ : PCNF) (ρ : ℕ → Option Bool) :
    (Φ.restrict ρ).univVars = Φ.univVars.filter fun v ↦ (ρ v).isNone := by
  have heq (qs : List (Bool × List ℕ)) :
      (qs.filter fun b ↦ !b.1) = qs.filter fun b ↦ b.1 == false := by
    simp
  rw [univVars_of_qprefix_eq (restrict_qprefix Φ ρ), heq, flatMap_filter_coalescePrefix,
    univVars_of_qprefix_eq rfl]
  simp only [← heq]
  induction Φ.qprefix with
  | nil => rfl
  | cons b qs ih =>
    rcases b with ⟨_ | _, Z⟩ <;> simp [List.filter_append, ih]

/-- For an existential restriction `ρ` of a well-formed `Φ`, universal variables are untouched. -/
theorem univVars_restrict_of_isExistRestriction {Φ : PCNF} (hwf : Φ.WellFormed)
    {ρ : ℕ → Option Bool} (hρ : Φ.IsExistRestriction ρ) :
    (Φ.restrict ρ).univVars = Φ.univVars := by
  rw [univVars_restrict, List.filter_eq_self]
  intro u hu
  cases h : ρ u with
  | none => rfl
  | some b =>
    exact False.elim (hwf.disjoint_exist_univ (hρ u (by simp [h])) hu)

private theorem precedes_coalescePrefix {qs : List (Bool × List ℕ)} {v w : ℕ}
    (h : ∃ (i j : ℕ) (hi : i < qs.length) (hj : j < qs.length),
      i < j ∧ (qs[i]).1 ≠ (qs[j]).1 ∧ v ∈ (qs[i]).2 ∧ w ∈ (qs[j]).2) :
    ∃ (i j : ℕ) (hi : i < (coalescePrefix qs).length) (hj : j < (coalescePrefix qs).length),
      i < j ∧ v ∈ ((coalescePrefix qs)[i]).2 ∧ w ∈ ((coalescePrefix qs)[j]).2 := by
  induction qs with
  | nil => obtain ⟨_, _, hi, _⟩ := h; simp at hi
  | cons b rest ih =>
    rcases b with ⟨q, Z⟩
    obtain ⟨i, j, hi, hj, hij, hqne, hvi, hwj⟩ := h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hqne hvi hwj
        have hZ : Z.isEmpty = false :=
          List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hvi)
        have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
        have hwq : ∃ (k : ℕ) (hk : k < (coalescePrefix rest).length),
            ((coalescePrefix rest)[k]).1 = (rest[j]).1 ∧ w ∈ ((coalescePrefix rest)[k]).2 := by
          have hmemf : w ∈ ((coalescePrefix rest).filter fun x ↦ x.1 == (rest[j]).1).flatMap
              Prod.snd := by
            rw [flatMap_filter_coalescePrefix]
            exact List.mem_flatMap.2 ⟨rest[j],
              List.mem_filter.2 ⟨List.getElem_mem hj', by simp⟩, hwj⟩
          obtain ⟨bk, hbk, hwbk⟩ := List.mem_flatMap.1 hmemf
          obtain ⟨hbkMem, hbkEq⟩ := List.mem_filter.1 hbk
          obtain ⟨k, hk, hek⟩ := List.getElem_of_mem hbkMem
          exact ⟨k, hk, by simpa [hek] using beq_iff_eq.1 hbkEq, by simpa [hek] using hwbk⟩
        obtain ⟨k, hk, hkq, hwk⟩ := hwq
        have hce : ∃ q' Z' tail, coalescePrefix rest = (q', Z') :: tail := by
          cases hc : coalescePrefix rest with
          | nil => simp [hc] at hk
          | cons hd tl => exact ⟨hd.1, hd.2, tl, rfl⟩
        obtain ⟨q', Z', tail, hc⟩ := hce
        simp only [hc] at hk hkq hwk
        have hcp : coalescePrefix ((q, Z) :: rest) =
            if q == q' then (q, Z ++ Z') :: tail else (q, Z) :: (q', Z') :: tail := by
          simp [coalescePrefix, hZ, hc]
        rw [hcp]
        by_cases hqq : (q == q') = true
        · have hqeq : q = q' := beq_iff_eq.1 hqq
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero] at hkq
            exact absurd (hqeq.trans hkq) hqne
          | succ k =>
            simp only [hqq, ↓reduceIte]
            exact ⟨0, k + 1, Nat.zero_lt_succ _, hk, Nat.zero_lt_succ k,
              List.mem_append_left Z' hvi, hwk⟩
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨0, k + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hk, Nat.zero_lt_succ k,
            hvi, hwk⟩
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨i', j', hi', hj', hij', hvi', hwj'⟩ :=
          ih ⟨i, j, Nat.lt_of_succ_lt_succ hi, Nat.lt_of_succ_lt_succ hj,
            Nat.lt_of_succ_lt_succ hij, hqne, hvi, hwj⟩
        by_cases hZ : Z.isEmpty = true
        · have hcp : coalescePrefix ((q, Z) :: rest) = coalescePrefix rest := by
            simp [coalescePrefix, hZ]
          rw [hcp]
          exact ⟨i', j', hi', hj', hij', hvi', hwj'⟩
        · have hce : ∃ q' Z' tail, coalescePrefix rest = (q', Z') :: tail := by
            cases hc : coalescePrefix rest with
            | nil => simp [hc] at hi'
            | cons hd tl => exact ⟨hd.1, hd.2, tl, rfl⟩
          obtain ⟨q', Z', tail, hc⟩ := hce
          simp only [hc] at hi' hj' hvi' hwj'
          have hcp : coalescePrefix ((q, Z) :: rest) =
              if q == q' then (q, Z ++ Z') :: tail else (q, Z) :: (q', Z') :: tail := by
            simp [coalescePrefix, hZ, hc]
          rw [hcp]
          by_cases hqq : (q == q') = true
          · simp only [hqq, ↓reduceIte]
            refine ⟨i', j', hi', hj', hij', ?_, ?_⟩
            · cases i' with
              | zero => exact List.mem_append_right Z hvi'
              | succ i' => exact hvi'
            · cases j' with
              | zero => omega
              | succ j' => exact hwj'
          · simp only [hqq, Bool.false_eq_true, ↓reduceIte]
            exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj',
              Nat.succ_lt_succ hij', hvi', hwj'⟩

private theorem precedes_of_coalescePrefix :
    ∀ (qs : List (Bool × List ℕ)) {v w : ℕ},
      (∃ (i j : ℕ) (hi : i < (coalescePrefix qs).length) (hj : j < (coalescePrefix qs).length),
        i < j ∧ v ∈ ((coalescePrefix qs)[i]).2 ∧ w ∈ ((coalescePrefix qs)[j]).2) →
      ∃ (i j : ℕ) (hi : i < qs.length) (hj : j < qs.length),
        i < j ∧ v ∈ (qs[i]).2 ∧ w ∈ (qs[j]).2
  | [], _, _, ⟨_, _, hi, _⟩ => by simp [coalescePrefix] at hi
  | (q, Z) :: rest, v, w, h => by
    by_cases hZ : Z.isEmpty = true
    · have hcp : coalescePrefix ((q, Z) :: rest) = coalescePrefix rest := by
        simp [coalescePrefix, hZ]
      rw [hcp] at h
      obtain ⟨i, j, hi, hj, hij, hvi, hwj⟩ := precedes_of_coalescePrefix rest h
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
        Nat.succ_lt_succ hij, hvi, hwj⟩
    · cases hc : coalescePrefix rest with
      | nil =>
        have hcp : coalescePrefix ((q, Z) :: rest) = [(q, Z)] := by
          simp [coalescePrefix, hZ, hc]
        rw [hcp] at h
        obtain ⟨i, j, hi, hj, hij, _⟩ := h
        simp only [List.length_singleton] at hi hj
        omega
      | cons hd tail =>
        rcases hd with ⟨q', Z'⟩
        have hcp : coalescePrefix ((q, Z) :: rest) =
            if q == q' then (q, Z ++ Z') :: tail else (q, Z) :: (q', Z') :: tail := by
          simp [coalescePrefix, hZ, hc]
        rw [hcp] at h
        by_cases hqq : (q == q') = true
        · simp only [hqq, ↓reduceIte] at h
          obtain ⟨i, j, hi, hj, hij, hvi, hwj⟩ := h
          cases j with
          | zero => omega
          | succ j =>
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, List.mem_append] at hvi
              rcases hvi with hvZ | hvZ'
              · have hwmem : w ∈ rest.flatMap Prod.snd := by
                  rw [← flatMap_coalescePrefix, hc, List.flatMap_cons]
                  exact List.mem_append_right Z' (List.mem_flatMap.2
                    ⟨tail[j]'(Nat.lt_of_succ_lt_succ hj),
                      List.getElem_mem (Nat.lt_of_succ_lt_succ hj), hwj⟩)
                obtain ⟨b, hb, hwb⟩ := List.mem_flatMap.1 hwmem
                obtain ⟨k, hk, hek⟩ := List.getElem_of_mem hb
                exact ⟨0, k + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hk, Nat.zero_lt_succ k,
                  hvZ, by simpa [hek] using hwb⟩
              · obtain ⟨i', j', hi', hj', hij', hvi', hwj'⟩ := precedes_of_coalescePrefix rest
                  (by rw [hc]; exact ⟨0, j + 1, Nat.zero_lt_succ _, hj, Nat.zero_lt_succ j,
                    hvZ', hwj⟩)
                exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj',
                  Nat.succ_lt_succ hij', hvi', hwj'⟩
            | succ i =>
              obtain ⟨i', j', hi', hj', hij', hvi', hwj'⟩ := precedes_of_coalescePrefix rest
                (by rw [hc]; exact ⟨i + 1, j + 1, hi, hj, hij, hvi, hwj⟩)
              exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj',
                Nat.succ_lt_succ hij', hvi', hwj'⟩
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨i, j, hi, hj, hij, hvi, hwj⟩ := h
          cases j with
          | zero => omega
          | succ j =>
            cases i with
            | zero =>
              have hwmem : w ∈ rest.flatMap Prod.snd := by
                rw [← flatMap_coalescePrefix, hc]
                exact List.mem_flatMap.2
                  ⟨((q', Z') :: tail)[j]'(Nat.lt_of_succ_lt_succ hj),
                    List.getElem_mem (Nat.lt_of_succ_lt_succ hj), hwj⟩
              obtain ⟨b, hb, hwb⟩ := List.mem_flatMap.1 hwmem
              obtain ⟨k, hk, hek⟩ := List.getElem_of_mem hb
              exact ⟨0, k + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hk, Nat.zero_lt_succ k,
                hvi, by simpa [hek] using hwb⟩
            | succ i =>
              obtain ⟨i', j', hi', hj', hij', hvi', hwj'⟩ := precedes_of_coalescePrefix rest
                (by rw [hc]; exact ⟨i, j, Nat.lt_of_succ_lt_succ hi, Nat.lt_of_succ_lt_succ hj,
                  Nat.lt_of_succ_lt_succ hij, hvi, hwj⟩)
              exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj',
                Nat.succ_lt_succ hij', hvi', hwj'⟩

/-- Precedence in `Φ.restrict ρ` implies precedence in `Φ` (with both variables unassigned). -/
theorem precedes_of_precedes_restrict {Φ : PCNF} {ρ : ℕ → Option Bool} {v w : ℕ}
    (h : (Φ.restrict ρ).Precedes v w) :
    Φ.Precedes v w ∧ ρ v = none ∧ ρ w = none := by
  obtain ⟨i, j, hi, hj, hij, hvi, hwj⟩ := precedes_of_coalescePrefix _ h
  simp only [List.length_map, List.getElem_map, List.mem_filter, Option.isNone_iff_eq_none]
    at hi hj hvi hwj
  exact ⟨⟨i, j, hi, hj, hij, hvi.1, hwj.1⟩, hvi.2, hwj.2⟩

/-- Precedence between an existential variable and a universal variable is preserved under
restriction whenever both remain unassigned. -/
theorem precedes_restrict_of_opposite {Φ : PCNF} {ρ : ℕ → Option Bool} {v w : ℕ}
    (hvρ : ρ v = none) (hwρ : ρ w = none)
    (hpol : (v ∈ Φ.existVars ∧ w ∈ Φ.univVars) ∨ (v ∈ Φ.univVars ∧ w ∈ Φ.existVars))
    (hwf : Φ.WellFormed) (hprec : Φ.Precedes v w) :
    (Φ.restrict ρ).Precedes v w := by
  obtain ⟨i, j, hi, hj, hij, hvi, hwj⟩ := hprec
  have hqne : (Φ.qprefix[i]).1 ≠ (Φ.qprefix[j]).1 := by
    intro heq
    rcases hpol with ⟨hve, hwu⟩ | ⟨hvu, hwe⟩
    · obtain ⟨Ze, hZe, hve'⟩ := mem_existVars_iff.1 hve
      obtain ⟨i', hi', hei'⟩ := List.getElem_of_mem hZe
      obtain rfl := hwf.block_index_unique hi hi' hvi (by simpa [hei'] using hve')
      obtain ⟨Zu, hZu, hwu'⟩ := mem_univVars_iff.1 hwu
      obtain ⟨j', hj', hej'⟩ := List.getElem_of_mem hZu
      obtain rfl := hwf.block_index_unique hj hj' hwj (by simpa [hej'] using hwu')
      simp [hei', hej'] at heq
    · obtain ⟨Zu, hZu, hvu'⟩ := mem_univVars_iff.1 hvu
      obtain ⟨i', hi', hei'⟩ := List.getElem_of_mem hZu
      obtain rfl := hwf.block_index_unique hi hi' hvi (by simpa [hei'] using hvu')
      obtain ⟨Ze, hZe, hwe'⟩ := mem_existVars_iff.1 hwe
      obtain ⟨j', hj', hej'⟩ := List.getElem_of_mem hZe
      obtain rfl := hwf.block_index_unique hj hj' hwj (by simpa [hej'] using hwe')
      simp [hei', hej'] at heq
  refine precedes_coalescePrefix ⟨i, j, by simpa using hi, by simpa using hj, hij,
    by simpa using hqne, ?_, ?_⟩
  · simp [hvi, hvρ]
  · simp [hwj, hwρ]

/-- Restricting a well-formed `PCNF` by any partial assignment preserves well-formedness. -/
theorem WellFormed.restrict {Φ : PCNF} (hwf : Φ.WellFormed) (ρ : ℕ → Option Bool) :
    (Φ.restrict ρ).WellFormed := by
  refine ⟨isChain_coalescePrefix _, fun b hb ↦ ne_nil_of_mem_coalescePrefix _ hb, ?_, ?_⟩
  · rw [vars_restrict]
    exact hwf.2.2.1.filter _
  · intro v hvm
    rw [vars_restrict, List.mem_filter, Option.isNone_iff_eq_none]
    obtain ⟨c, hc, b, hl⟩ := CNF.mem_vars.1 hvm
    have hnone : ρ v = none := CNF.eq_none_of_mem_restrictBy hc hl
    obtain ⟨d, hd, -, hfilt⟩ := CNF.mem_restrictBy.1 hc
    rw [← hfilt, List.mem_filter] at hl
    exact ⟨hwf.2.2.2 v (CNF.mem_vars.2 ⟨d, hd, b, hl.1⟩), hnone⟩

/-- Restricting a `PCNF` by any partial assignment `ρ` never increases its `encPCNF` bit-length. -/
theorem length_encPCNF_restrict_le (Φ : PCNF) (ρ : ℕ → Option Bool) :
    (encPCNF (Φ.restrict ρ)).length ≤ (encPCNF Φ).length := by
  rw [length_encPCNF, length_encPCNF]
  have hmat := length_encCNF_restrictBy_le Φ.matrix ρ
  have hmap : ∀ qs : List (Bool × List ℕ),
      (encQPrefix (qs.map fun b ↦ (b.1, b.2.filter fun v ↦ (ρ v).isNone))).length ≤
        (encQPrefix qs).length := by
    intro qs
    induction qs with
    | nil => exact le_rfl
    | cons b rest ih =>
      rcases b with ⟨q, Z⟩
      simp only [List.map_cons, encQPrefix_cons, List.length_append, length_frame, length_encPair]
      have hZ := length_encList_filter_le encNat (fun v ↦ (ρ v).isNone) Z
      omega
  have hqp := (length_encQPrefix_coalescePrefix_le _).trans (hmap Φ.qprefix)
  dsimp only [restrict]
  omega

/-- Evaluating `φ.restrictBy ρ` on `τ` equals evaluating `φ` on the assignment that overrides `τ`
by `ρ`. -/
theorem eval_restrictBy (φ : CNF ℕ) (ρ : ℕ → Option Bool) (τ : ℕ → Bool) :
    (φ.restrictBy ρ).eval τ = φ.eval (fun v ↦ (ρ v).getD (τ v)) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h d hd
    by_cases hsat : ∃ l ∈ d, ρ l.1 = some l.2
    · obtain ⟨l, hl, hρl⟩ := hsat
      exact (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, by simp [hρl]⟩
    · push Not at hsat
      have hc : d.filter (fun l ↦ decide (ρ l.1 = none)) ∈ φ.restrictBy ρ :=
        CNF.mem_restrictBy.2 ⟨d, hd, hsat, rfl⟩
      obtain ⟨l, hl, hτl⟩ := (Clause.eval_eq_true_iff _ _).1 (h _ hc)
      rw [List.mem_filter, decide_eq_true_eq] at hl
      exact (Clause.eval_eq_true_iff _ _).2 ⟨l, hl.1, by simp [hl.2, hτl]⟩
  · intro h c hc
    obtain ⟨d, hd, hunsat, rfl⟩ := CNF.mem_restrictBy.1 hc
    obtain ⟨l, hl, hdl⟩ := (Clause.eval_eq_true_iff _ _).1 (h d hd)
    cases hρ : ρ l.1 with
    | none =>
      simp only [hρ, Option.getD_none] at hdl
      exact (Clause.eval_eq_true_iff _ _).2 ⟨l, List.mem_filter.2 ⟨hl, by simp [hρ]⟩, hdl⟩
    | some b =>
      simp only [hρ, Option.getD_some] at hdl
      subst hdl
      exact False.elim (hunsat l hl hρ)

/-- Existential restrictions preserve falsity of well-formed p-CNF QBFs. -/
theorem IsFalse.restrict {Φ : PCNF} (hwf : Φ.WellFormed) (hf : Φ.IsFalse)
    {ρ : ℕ → Option Bool} (hρ : Φ.IsExistRestriction ρ) :
    (Φ.restrict ρ).IsFalse := by
  have hwf' : (Φ.restrict ρ).WellFormed := hwf.restrict ρ
  rw [isFalse_iff_exists_herbrandStrategy hwf']
  obtain ⟨S, hdep, hwin⟩ := (isFalse_iff_exists_herbrandStrategy hwf).1 hf
  have huniv : (Φ.restrict ρ).univVars = Φ.univVars :=
    univVars_restrict_of_isExistRestriction hwf hρ
  let extend (α : ℕ → Bool) : ℕ → Bool := fun v ↦ (ρ v).getD (α v)
  refine ⟨fun u α ↦ S u (extend α), fun u hu α β hαβ ↦ ?_, fun α ↦ ?_⟩
  · rw [huniv] at hu
    refine hdep u hu (extend α) (extend β) fun x hxe hprec ↦ ?_
    dsimp only [extend]
    cases hρx : ρ x with
    | some b => rfl
    | none =>
      have hρu : ρ u = none := by
        cases h : ρ u with
        | none => rfl
        | some b => exact False.elim (hwf.disjoint_exist_univ (hρ u (by simp [h])) hu)
      have hx' : x ∈ (Φ.restrict ρ).existVars := by
        rw [existVars_restrict, List.mem_filter, Option.isNone_iff_eq_none]
        exact ⟨hxe, hρx⟩
      exact hαβ x hx' (precedes_restrict_of_opposite hρx hρu (Or.inl ⟨hxe, hu⟩) hwf hprec)
  · simp only [huniv]
    change (Φ.matrix.restrictBy ρ).eval _ = false
    rw [eval_restrictBy]
    convert hwin (extend α) using 2
    funext v
    by_cases hvu : v ∈ Φ.univVars
    · have hρv : ρ v = none := by
        cases h : ρ v with
        | none => rfl
        | some b => exact False.elim (hwf.disjoint_exist_univ (hρ v (by simp [h])) hvu)
      simp [hvu, hρv]
    · simp [hvu, extend]

/-- Restrict a single variable `v` of `Φ` to Boolean value `b`. -/
@[expose]
def restrictVar (Φ : PCNF) (v : ℕ) (b : Bool) : PCNF :=
  Φ.restrict (fun w ↦ if w = v then some b else none)

/-- `restrictVar` expressed via `restrict`. -/
theorem restrictVar_eq_restrict (Φ : PCNF) (v : ℕ) (b : Bool) :
    Φ.restrictVar v b = Φ.restrict (fun w ↦ if w = v then some b else none) := rfl

/-- Matrix of `Φ.restrictVar v b`. -/
@[simp]
theorem matrix_restrictVar (Φ : PCNF) (v : ℕ) (b : Bool) :
    (Φ.restrictVar v b).matrix = Φ.matrix.restrictBy (fun w ↦ if w = v then some b else none) := rfl

/-- Quantified variables of `Φ.restrictVar v b`. -/
@[simp]
theorem vars_restrictVar (Φ : PCNF) (v : ℕ) (b : Bool) :
    (Φ.restrictVar v b).vars = Φ.vars.filter (· ≠ v) := by
  rw [restrictVar_eq_restrict, vars_restrict]
  refine List.filter_congr fun w _ ↦ ?_
  by_cases hw : w = v <;> simp [hw]

/-- Existential variables of `Φ.restrictVar v b`. -/
@[simp]
theorem existVars_restrictVar (Φ : PCNF) (v : ℕ) (b : Bool) :
    (Φ.restrictVar v b).existVars = Φ.existVars.filter (· ≠ v) := by
  rw [restrictVar_eq_restrict, existVars_restrict]
  refine List.filter_congr fun w _ ↦ ?_
  by_cases hw : w = v <;> simp [hw]

/-- Universal variables of `Φ.restrictVar v b`. -/
@[simp]
theorem univVars_restrictVar (Φ : PCNF) (v : ℕ) (b : Bool) :
    (Φ.restrictVar v b).univVars = Φ.univVars.filter (· ≠ v) := by
  rw [restrictVar_eq_restrict, univVars_restrict]
  refine List.filter_congr fun w _ ↦ ?_
  by_cases hw : w = v <;> simp [hw]

private theorem evalGame_filter_not_eq :
    ∀ (qs : List (Bool × List ℕ)) (φ : CNF ℕ) (p : Bool) (v : ℕ) (b : Bool) (σ : ℕ → Bool),
      v ∉ qs.flatMap Prod.snd →
      (EvalGame (qs.map fun x ↦ (x.1, x.2.filter (· ≠ v))) (φ.restrictBy
          fun w ↦ if w = v then some b else none) p σ ↔
        EvalGame qs φ p (Function.update σ v b))
  | [], φ, p, v, b, σ, _ => by
    simp only [List.map_nil, evalGame_nil, eval_restrictBy]
    have heq : (fun w ↦ (if w = v then some b else none).getD (σ w)) = Function.update σ v b := by
      funext w
      by_cases hw : w = v <;> simp [hw, Function.update]
    rw [heq]
  | (q, Z) :: rest, φ, p, v, b, σ, hnot => by
    simp only [List.flatMap_cons, List.mem_append, not_or] at hnot
    have hfilt : Z.filter (· ≠ v) = Z :=
      List.filter_eq_self.2 fun w hw ↦ decide_eq_true (fun h ↦ hnot.1 (h ▸ hw))
    simp only [List.map_cons, hfilt]
    rw [evalGame_cons, evalGame_cons]
    split_ifs
    · constructor
      · rintro ⟨α, hα, hg⟩
        refine ⟨Function.update α v b, fun w hw ↦ ?_,
          (evalGame_filter_not_eq rest φ p v b α hnot.2).1 hg⟩
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [Function.update_of_ne hwv, hα w hw]
      · rintro ⟨α, hα, hg⟩
        have hαv : α v = b := by simpa using hα v hnot.1
        have hupd : Function.update α v b = α := by
          funext w
          by_cases hw : w = v
          · subst hw; simp [hαv]
          · simp [Function.update_of_ne hw]
        refine ⟨Function.update α v (σ v), fun w hw ↦ ?_,
          (evalGame_filter_not_eq rest φ p v b _ hnot.2).2 (by simpa [hupd] using hg)⟩
        by_cases hwv : w = v
        · subst hwv; simp
        · rw [Function.update_of_ne hwv, hα w hw, Function.update_of_ne hwv]
    · constructor
      · intro hall α hα
        have hαv : α v = b := by simpa using hα v hnot.1
        have hupd : Function.update α v b = α := by
          funext w
          by_cases hw : w = v
          · subst hw; simp [hαv]
          · simp [Function.update_of_ne hw]
        have hg := hall (Function.update α v (σ v)) fun w hw ↦ by
          by_cases hwv : w = v
          · subst hwv; simp
          · rw [Function.update_of_ne hwv, hα w hw, Function.update_of_ne hwv]
        simpa [hupd] using (evalGame_filter_not_eq rest φ p v b _ hnot.2).1 hg
      · intro hall α hα
        refine (evalGame_filter_not_eq rest φ p v b α hnot.2).2
          (hall (Function.update α v b) fun w hw ↦ ?_)
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [Function.update_of_ne hwv, hα w hw]

/-- Equivalence of `IsFalse` when setting the head variable `v` of the outermost block `(q, v :: Z)`
in a well-formed `PCNF`. -/
theorem isFalse_restrictVar_head_iff {Φ : PCNF} (hwf : Φ.WellFormed) {q : Bool} {v : ℕ}
    {Z : List ℕ} {rest : List (Bool × List ℕ)} (hqp : Φ.qprefix = (q, v :: Z) :: rest)
    (b : Bool) :
    (Φ.restrictVar v b).IsFalse ↔
      EvalGame ((q, Z) :: rest) Φ.matrix false (Function.update (fun _ ↦ false) v b) := by
  have hnd : (((q, v :: Z) :: rest).flatMap Prod.snd).Nodup := by
    rw [← vars_of_qprefix_eq hqp]; exact hwf.2.2.1
  simp only [List.flatMap_cons, List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd
  have hvnot : v ∉ ((q, Z) :: rest).flatMap Prod.snd := by
    simp [hnd.1.1, hnd.1.2]
  have hfn : (fun w ↦ (if w = v then some b else none).isNone) = fun w ↦ decide (w ≠ v) := by
    funext w; by_cases hw : w = v <;> simp [hw]
  rw [isFalse_iff_evalGame, restrictVar_eq_restrict, restrict_qprefix, restrict_matrix, hqp]
  rw [evalGame_coalescePrefix]
  simp only [List.map_cons, hfn, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  exact evalGame_filter_not_eq ((q, Z) :: rest) Φ.matrix false v b (fun _ ↦ false) hvnot

/-- If `Φ` is well-formed with outermost existential block `(true, x :: Z) :: rest` and
`(Φ.restrictVar x b).IsFalse` holds for both `b = false` and `b = true`, then `Φ.IsFalse`. -/
theorem isFalse_of_forall_restrictVar_head_exist {Φ : PCNF} (hwf : Φ.WellFormed) {x : ℕ}
    {Z : List ℕ} {rest : List (Bool × List ℕ)} (hqp : Φ.qprefix = (true, x :: Z) :: rest)
    (hall : ∀ b : Bool, (Φ.restrictVar x b).IsFalse) : Φ.IsFalse := by
  rw [isFalse_iff_evalGame, hqp, evalGame_cons_ne (by decide)]
  intro α hα
  have hg := (isFalse_restrictVar_head_iff hwf hqp (α x)).1 (hall (α x))
  rw [evalGame_cons_ne (by decide)] at hg
  refine hg α fun w hw ↦ ?_
  by_cases hwx : w = x
  · subst hwx; simp
  · rw [Function.update_of_ne hwx, hα w (by simp [hwx, hw])]

/-- If `Φ` is well-formed with outermost universal block `(false, u :: Z) :: rest` and
`(Φ.restrictVar u b).IsFalse` holds for some `b : Bool`, then `Φ.IsFalse`. -/
theorem isFalse_of_restrictVar_head_univ {Φ : PCNF} (hwf : Φ.WellFormed) {u : ℕ}
    {Z : List ℕ} {rest : List (Bool × List ℕ)} (hqp : Φ.qprefix = (false, u :: Z) :: rest)
    {b : Bool} (hb : (Φ.restrictVar u b).IsFalse) : Φ.IsFalse := by
  have hg := (isFalse_restrictVar_head_iff hwf hqp b).1 hb
  rw [evalGame_cons_self] at hg
  obtain ⟨α, hα, hrest⟩ := hg
  rw [isFalse_iff_evalGame, hqp, evalGame_cons_self]
  refine ⟨α, fun w hw ↦ ?_, hrest⟩
  simp only [List.mem_cons, not_or] at hw
  rw [hα w hw.2, Function.update_of_ne hw.1]

/-- Exact evaluation game semantics of `Φ.restrictVar u b` for an outermost universal variable:
`Φ.IsFalse` iff `(Φ.restrictVar u false).IsFalse ∨ (Φ.restrictVar u true).IsFalse`. -/
theorem isFalse_head_univ_iff {Φ : PCNF} (hwf : Φ.WellFormed) {u : ℕ} {Z : List ℕ}
    {rest : List (Bool × List ℕ)} (hqp : Φ.qprefix = (false, u :: Z) :: rest) :
    Φ.IsFalse ↔ ∃ b : Bool, (Φ.restrictVar u b).IsFalse := by
  refine ⟨fun hf ↦ ?_, fun ⟨b, hb⟩ ↦ isFalse_of_restrictVar_head_univ hwf hqp hb⟩
  rw [isFalse_iff_evalGame, hqp, evalGame_cons_self] at hf
  obtain ⟨α, hα, hrest⟩ := hf
  refine ⟨α u, (isFalse_restrictVar_head_iff hwf hqp (α u)).2 ?_⟩
  rw [evalGame_cons_self]
  refine ⟨α, fun w hw ↦ ?_, hrest⟩
  by_cases hwu : w = u
  · subst hwu; simp
  · rw [Function.update_of_ne hwu, hα w (by simp [hwu, hw])]

end PCNF

/-! ### General Cook–Reckhow proof system combinators -/

section GeneralProofSystem

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- The minimum bit-length of a `P`-proof of `a`, defined via `sInf` on the set of lengths of
proofs `π : List Bool` satisfying `P π = a` (nonempty whenever `a ∈ L`). -/
@[expose]
noncomputable def minProofSize (P : ProofSystem enc L) (a : α) : ℕ :=
  sInf {n : ℕ | ∃ π : List Bool, P π = a ∧ π.length = n}

/-- Every `a ∈ L` admits a `P`-proof attaining `minProofSize P a`. -/
theorem exists_proof_minProofSize (P : ProofSystem enc L) {a : α} (ha : a ∈ L) :
    ∃ π : List Bool, P π = a ∧ π.length = minProofSize P a := by
  obtain ⟨π₀, hπ₀⟩ := P.exists_eq ha
  exact Nat.sInf_mem (s := {n : ℕ | ∃ π : List Bool, P π = a ∧ π.length = n})
    ⟨π₀.length, π₀, hπ₀, rfl⟩

/-- Every `P`-proof `π` of `a` has length at least `minProofSize P a`. -/
theorem minProofSize_le (P : ProofSystem enc L) {a : α} {π : List Bool} (hπ : P π = a) :
    minProofSize P a ≤ π.length :=
  Nat.sInf_le ⟨π, hπ, rfl⟩

/-- `Q` simulates `P` if and only if some polynomial `p : Polynomial ℕ` bounds `minProofSize Q a`
in terms of `minProofSize P a` for every `a ∈ L`. -/
theorem simulates_iff_minProofSize (Q P : ProofSystem enc L) :
    Q.Simulates P ↔ ∃ p : Polynomial ℕ, ∀ a ∈ L, minProofSize Q a ≤ p.eval (minProofSize P a) := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun a ha ↦ ?_⟩
    obtain ⟨π, hπ, hlen⟩ := exists_proof_minProofSize P ha
    obtain ⟨π', hπ', hlen'⟩ := hp π
    rw [hπ] at hπ'
    rw [← hlen]
    exact (minProofSize_le Q hπ').trans hlen'
  · rintro ⟨p, hp⟩
    refine ⟨p, fun π ↦ ?_⟩
    have ha : P π ∈ L := P.mem π
    obtain ⟨π', hπ', hlen'⟩ := exists_proof_minProofSize Q ha
    refine ⟨π', hπ', ?_⟩
    rw [hlen']
    exact (hp (P π) ha).trans (p.eval_mono (minProofSize_le P rfl))

/-- Proof system `Q` is strictly stronger than (strictly p-simulates) `P` if `Q` p-simulates `P`
and `P` does not simulate `Q`. -/
@[expose]
def StrictlyStronger (Q P : ProofSystem enc L) : Prop :=
  Q.PSimulates P ∧ ¬ P.Simulates Q

/-- Proof systems `P` and `Q` are incomparable if neither simulates the other. -/
@[expose]
def Incomparable (P Q : ProofSystem enc L) : Prop :=
  ¬ P.Simulates Q ∧ ¬ Q.Simulates P

/-- Incomparability of Cook–Reckhow proof systems is symmetric. -/
theorem Incomparable.symm {P Q : ProofSystem enc L} (h : Incomparable P Q) :
    Incomparable Q P :=
  ⟨h.2, h.1⟩

private theorem add_one_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => le_rfl
  | m + 1 => by
    have ih := add_one_le_two_pow m
    rw [pow_succ]
    omega

private theorem add_one_pow_le_mul_two_pow {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (k + 1) ^ d ≤ d ^ d * 2 ^ k := by
  set m := k / d
  have hlt : k + 1 ≤ d * (m + 1) := by
    have h := Nat.succ_le_of_lt (Nat.lt_mul_div_succ k (by omega : 0 < d))
    simpa only [m] using h
  have hdm : d * m ≤ k := Nat.mul_div_le k d
  calc (k + 1) ^ d ≤ (d * (m + 1)) ^ d := Nat.pow_le_pow_left hlt d
    _ = d ^ d * (m + 1) ^ d := mul_pow d (m + 1) d
    _ ≤ d ^ d * (2 ^ m) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (add_one_le_two_pow m) d)
    _ = d ^ d * 2 ^ (d * m) := by rw [← pow_mul, mul_comm m d]
    _ ≤ d ^ d * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdm)

private theorem exists_poly_bound (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n : ℕ, p.eval n ≤ C * (n + 1) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C₁, d₁, h₁⟩ := hp
    obtain ⟨C₂, d₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, max d₁ d₂, fun n ↦ ?_⟩
    rw [Polynomial.eval_add, add_mul]
    have hm₁ : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d₁ d₂)
    have hm₂ : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d₁ d₂)
    exact Nat.add_le_add ((h₁ n).trans (Nat.mul_le_mul_left _ hm₁))
      ((h₂ n).trans (Nat.mul_le_mul_left _ hm₂))
  | monomial d a =>
    refine ⟨a, d, fun n ↦ ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ n) d)

/-- Every `Polynomial ℕ` is strictly below `2 ^ k` at some `k : ℕ`. -/
theorem exists_poly_eval_lt_two_pow (p : Polynomial ℕ) :
    ∃ k : ℕ, p.eval k < 2 ^ k := by
  obtain ⟨C, d, hbound⟩ := exists_poly_bound p
  set d' := d + 1
  set k := C * d' ^ d'
  refine ⟨k, ?_⟩
  have h1 : C * (k + 1) ^ d * (k + 1) = C * (k + 1) ^ d' := by
    rw [mul_assoc, ← pow_succ]
  have h2 : C * (k + 1) ^ d' ≤ k * 2 ^ k := by
    have hb := add_one_pow_le_mul_two_pow (show 1 ≤ d' by omega) k
    have := Nat.mul_le_mul_left C hb
    simpa only [k, mul_assoc] using this
  have h3 : k * 2 ^ k < (k + 1) * 2 ^ k :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (Nat.two_pow_pos k)
  have h4 : C * (k + 1) ^ d < 2 ^ k :=
    Nat.lt_of_mul_lt_mul_right (show C * (k + 1) ^ d * (k + 1) < 2 ^ k * (k + 1) by
      rw [mul_comm (2 ^ k) (k + 1)]; exact (h1 ▸ h2).trans_lt h3)
  exact (hbound k).trans_lt h4

private theorem poly_lt_two_pow_contradiction {R : Polynomial ℕ} {N₀ c : ℕ} (hc : 1 ≤ c)
    {f : ℕ → ℕ} (hlower : ∀ n ≥ N₀, 2 ^ (n / c) ≤ f n)
    (hupper : ∀ n ≥ N₀, f n ≤ R.eval n) : False := by
  let lin : Polynomial ℕ := Polynomial.C c * (Polynomial.X + Polynomial.C N₀)
  obtain ⟨k, hk⟩ := exists_poly_eval_lt_two_pow (R.comp lin)
  have hk' : R.eval (c * (k + N₀)) < 2 ^ k := by
    simpa [lin, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X] using hk
  set n := c * (k + N₀)
  have hn : N₀ ≤ n := by
    calc N₀ = 1 * N₀ := (one_mul N₀).symm
      _ ≤ 1 * (k + N₀) := Nat.mul_le_mul_left 1 (Nat.le_add_left N₀ k)
      _ ≤ c * (k + N₀) := Nat.mul_le_mul_right (k + N₀) hc
  have h1 : 2 ^ (k + N₀) ≤ f n := by
    have hdiv : n / c = k + N₀ := Nat.mul_div_cancel_left (k + N₀) (by omega)
    simpa only [hdiv] using hlower n hn
  have hpow : 2 ^ k ≤ 2 ^ (k + N₀) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right k N₀)
  exact absurd hk' (not_lt.2 (hpow.trans (h1.trans (hupper n hn))))

/-- Super-polynomial separation criterion: if a family `Φ : ℕ → α` of instances in `L` (for all
`n ≥ N₀`) has polynomial-size `Q`-proofs and `2 ^ (n / c)`-size `P`-proofs (with `c ≥ 1`), then
`P` does not simulate `Q`. -/
theorem not_simulates_of_poly_of_exp {P Q : ProofSystem enc L} (Φ : ℕ → α) (N₀ c : ℕ)
    (hc : 1 ≤ c) (hmem : ∀ n ≥ N₀, Φ n ∈ L)
    (hupper : ∃ q : Polynomial ℕ, ∀ n ≥ N₀, minProofSize Q (Φ n) ≤ q.eval n)
    (hlower : ∀ n ≥ N₀, 2 ^ (n / c) ≤ minProofSize P (Φ n)) :
    ¬ P.Simulates Q := by
  intro hsim
  obtain ⟨p, hp⟩ := (simulates_iff_minProofSize P Q).1 hsim
  obtain ⟨q, hq⟩ := hupper
  exact poly_lt_two_pow_contradiction (R := p.comp q) hc hlower fun n hn ↦ by
    rw [Polynomial.eval_comp]
    exact (hp (Φ n) (hmem n hn)).trans (p.eval_mono (hq n hn))

/-- Splitting a bit string into framed words never increases length. -/
theorem length_frames_le : ∀ w : List Bool, (frames w).length ≤ w.length := by
  intro w
  induction w using frames.induct with
  | case1 => simp
  | case2 w hw ih =>
    rw [frames_of_ne_nil hw, List.length_cons]
    have hlt := length_dropFrame_lt hw
    omega

/-- The total decoder of a framed list yields a list no longer than its input bit string. -/
theorem length_decoder_list_le {β : Type} {encB : β ↪ List Bool} (D : Decoder encB)
    (w : List Bool) : ((Decoder.list D).decode w).length ≤ w.length := by
  change ((frames w).map D.decode).length ≤ w.length
  rw [List.length_map]
  exact length_frames_le w

/-- Construct a Cook–Reckhow proof system for `L` from total decoders for instances `α` and
certificates `Cert` and a polynomial-time Boolean verifier `check : α × Cert → Bool` that accepts
`(a, c)` only when `a ∈ L` and admits an accepted certificate for every `a ∈ L`. Malformed or
rejected proof strings default to a fixed member `a₀ ∈ L`. -/
def ofCertChecker {Cert : Type} {encC : Cert ↪ List Bool} (DA : Decoder enc) (DC : Decoder encC)
    (check : α × Cert → Bool) (hcheck : ComputableInPolyTime check (encPair enc encC) encBool)
    (hsound : ∀ a c, check (a, c) = true → a ∈ L)
    (hcomplete : ∀ a ∈ L, ∃ c, check (a, c) = true) {a₀ : α} (ha₀ : a₀ ∈ L) :
    ProofSystem enc L where
  toFun π :=
    let p := (DA.pair DC).decode π
    if check p then p.1 else a₀
  computable := by
    have hdec : ComputableInPolyTime (DA.pair DC).decode encBits (encPair enc encC) :=
      (DA.pair DC).computableInPolyTime
    exact (hcheck.comp hdec).ite' hdec.fst' (const a₀)
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha ↦ ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · exact hsound _ _ h
      · exact ha₀
    · obtain ⟨c, hc⟩ := hcomplete a ha
      refine ⟨encPair enc encC (a, c), ?_⟩
      dsimp only
      simp only [(DA.pair DC).decode_enc (a, c), hc, ↓reduceIte]

/-- An encoded pair `(a, c)` accepted by `check` is evaluated to `a` by `ofCertChecker`. -/
theorem ofCertChecker_encPair {Cert : Type} {encC : Cert ↪ List Bool} (DA : Decoder enc)
    (DC : Decoder encC) (check : α × Cert → Bool)
    (hcheck : ComputableInPolyTime check (encPair enc encC) encBool)
    (hsound : ∀ a c, check (a, c) = true → a ∈ L)
    (hcomplete : ∀ a ∈ L, ∃ c, check (a, c) = true) {a₀ : α} (ha₀ : a₀ ∈ L)
    {a : α} {c : Cert} (hc : check (a, c) = true) :
    ofCertChecker DA DC check hcheck hsound hcomplete ha₀ (encPair enc encC (a, c)) = a := by
  change (if check ((DA.pair DC).decode (encPair enc encC (a, c))) then
    ((DA.pair DC).decode (encPair enc encC (a, c))).1 else a₀) = a
  simp only [(DA.pair DC).decode_enc (a, c), hc, ↓reduceIte]

/-- Upper bound on `minProofSize` in `ofCertChecker` from any valid certificate `c`. -/
theorem minProofSize_ofCertChecker_le {Cert : Type} {encC : Cert ↪ List Bool} (DA : Decoder enc)
    (DC : Decoder encC) (check : α × Cert → Bool)
    (hcheck : ComputableInPolyTime check (encPair enc encC) encBool)
    (hsound : ∀ a c, check (a, c) = true → a ∈ L)
    (hcomplete : ∀ a ∈ L, ∃ c, check (a, c) = true) {a₀ : α} (ha₀ : a₀ ∈ L)
    {a : α} {c : Cert} (hc : check (a, c) = true) :
    minProofSize (ofCertChecker DA DC check hcheck hsound hcomplete ha₀) a ≤
      2 * (enc a).length + 1 + (encC c).length := by
  have h := minProofSize_le (ofCertChecker DA DC check hcheck hsound hcomplete ha₀)
    (ofCertChecker_encPair DA DC check hcheck hsound hcomplete ha₀ hc)
  simpa only [length_encPair] using h

/-- Every proof string `π` proving `a ≠ a₀` in `ofCertChecker` decodes to `a` and a valid
certificate `DC.decode (dropFrame π)` accepted by `check`. -/
theorem decode_of_ofCertChecker_eq {Cert : Type} {encC : Cert ↪ List Bool} (DA : Decoder enc)
    (DC : Decoder encC) (check : α × Cert → Bool)
    (hcheck : ComputableInPolyTime check (encPair enc encC) encBool)
    (hsound : ∀ a c, check (a, c) = true → a ∈ L)
    (hcomplete : ∀ a ∈ L, ∃ c, check (a, c) = true) {a₀ : α} (ha₀ : a₀ ∈ L)
    {π : List Bool} {a : α}
    (hπ : ofCertChecker DA DC check hcheck hsound hcomplete ha₀ π = a) (hne : a ≠ a₀) :
    DA.decode (unframe π) = a ∧ check (a, DC.decode (dropFrame π)) = true := by
  change (if check (DA.decode (unframe π), DC.decode (dropFrame π)) then
    DA.decode (unframe π) else a₀) = a at hπ
  split_ifs at hπ with hc
  · subst hπ
    exact ⟨rfl, hc⟩
  · exact absurd hπ.symm hne

/-- In a line-based proof system `ofCertChecker DA (Decoder.list DL) ...`, every proof string `π`
proving `a ≠ a₀` decodes to an accepted line list `ls` with `ls.length ≤ π.length`. -/
theorem exists_list_of_ofCertChecker_eq {Line : Type} {encL : Line ↪ List Bool} (DA : Decoder enc)
    (DL : Decoder encL) (check : α × List Line → Bool)
    (hcheck : ComputableInPolyTime check (encPair enc (encList encL)) encBool)
    (hsound : ∀ a c, check (a, c) = true → a ∈ L)
    (hcomplete : ∀ a ∈ L, ∃ c, check (a, c) = true) {a₀ : α} (ha₀ : a₀ ∈ L)
    {π : List Bool} {a : α}
    (hπ : ofCertChecker DA (Decoder.list DL) check hcheck hsound hcomplete ha₀ π = a)
    (hne : a ≠ a₀) :
    ∃ ls : List Line, check (a, ls) = true ∧ ls.length ≤ π.length := by
  obtain ⟨-, hc⟩ := decode_of_ofCertChecker_eq DA (Decoder.list DL) check hcheck hsound
    hcomplete ha₀ hπ hne
  exact ⟨(Decoder.list DL).decode (dropFrame π), hc,
    (length_decoder_list_le DL (dropFrame π)).trans (length_dropFrame_le π)⟩

/-- Lower bound transfer for line-based proof systems: if every accepted derivation of `a ≠ a₀`
has at least `B` lines, then `B ≤ minProofSize P a` (for `a ∈ L`). -/
theorem le_minProofSize_ofCertChecker_list {Line : Type} {encL : Line ↪ List Bool}
    (DA : Decoder enc) (DL : Decoder encL) (check : α × List Line → Bool)
    (hcheck : ComputableInPolyTime check (encPair enc (encList encL)) encBool)
    (hsound : ∀ a c, check (a, c) = true → a ∈ L)
    (hcomplete : ∀ a ∈ L, ∃ c, check (a, c) = true) {a₀ : α} (ha₀ : a₀ ∈ L)
    {a : α} (ha : a ∈ L) (hne : a ≠ a₀) {B : ℕ}
    (hlb : ∀ ls : List Line, check (a, ls) = true → B ≤ ls.length) :
    B ≤ minProofSize (ofCertChecker DA (Decoder.list DL) check hcheck hsound hcomplete ha₀) a := by
  obtain ⟨π, hπ, hlen⟩ := exists_proof_minProofSize
    (ofCertChecker DA (Decoder.list DL) check hcheck hsound hcomplete ha₀) ha
  obtain ⟨ls, hls, hlsLen⟩ := exists_list_of_ofCertChecker_eq DA DL check hcheck hsound
    hcomplete ha₀ hπ hne
  rw [← hlen]
  exact (hlb ls hls).trans hlsLen

/-- Polynomial-time certificate translation between two `ofCertChecker` proof systems yields a
Cook–Reckhow p-simulation. -/
theorem psimulates_ofCertChecker_of_translate {C₁ C₂ : Type} {encC₁ : C₁ ↪ List Bool}
    {encC₂ : C₂ ↪ List Bool} (DA : Decoder enc) (DC₁ : Decoder encC₁) (DC₂ : Decoder encC₂)
    (check₁ : α × C₁ → Bool) (hcheck₁ : ComputableInPolyTime check₁ (encPair enc encC₁) encBool)
    (hsound₁ : ∀ a c, check₁ (a, c) = true → a ∈ L)
    (hcomp₁ : ∀ a ∈ L, ∃ c, check₁ (a, c) = true)
    (check₂ : α × C₂ → Bool) (hcheck₂ : ComputableInPolyTime check₂ (encPair enc encC₂) encBool)
    (hsound₂ : ∀ a c, check₂ (a, c) = true → a ∈ L)
    (hcomp₂ : ∀ a ∈ L, ∃ c, check₂ (a, c) = true)
    {a₀ : α} (ha₀ : a₀ ∈ L) (tr : α × C₁ → C₂)
    (htr : ComputableInPolyTime tr (encPair enc encC₁) encC₂)
    (hvalid : ∀ a c, check₁ (a, c) = true → check₂ (a, tr (a, c)) = true) :
    (ofCertChecker DA DC₂ check₂ hcheck₂ hsound₂ hcomp₂ ha₀).PSimulates
      (ofCertChecker DA DC₁ check₁ hcheck₁ hsound₁ hcomp₁ ha₀) := by
  obtain ⟨c₀, hc₀⟩ := hcomp₂ a₀ ha₀
  let defaultWord : List Bool := encPair enc encC₂ (a₀, c₀)
  let t : List Bool → List Bool := fun π ↦
    let p := (DA.pair DC₁).decode π
    if check₁ p then encPair enc encC₂ (p.1, tr p) else defaultWord
  have hdec : ComputableInPolyTime (DA.pair DC₁).decode encBits (encPair enc encC₁) :=
    (DA.pair DC₁).computableInPolyTime
  have hpair : ComputableInPolyTime (fun π ↦ (((DA.pair DC₁).decode π).1,
    tr ((DA.pair DC₁).decode π)))
      encBits (encPair enc encC₂) :=
    hdec.fst'.prod (htr.comp hdec)
  have hencPair : ComputableInPolyTime (fun q : α × C₂ ↦ encPair enc encC₂ q)
      (encPair enc encC₂) encBits :=
    of_eq fun _ ↦ rfl
  have ht : ComputableInPolyTime t encBits encBits :=
    (hcheck₁.comp hdec).ite' (hencPair.comp hpair) (const defaultWord)
  refine ⟨t, ht, fun π ↦ ?_⟩
  dsimp only [t, defaultWord]
  set p := (DA.pair DC₁).decode π
  by_cases hc : check₁ p = true
  · simp only [hc, ↓reduceIte, ofCertChecker_encPair DA DC₂ check₂ hcheck₂ hsound₂ hcomp₂ ha₀
      (hvalid p.1 p.2 hc)]
    change p.1 = if check₁ p then p.1 else a₀
    simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte,
      ofCertChecker_encPair DA DC₂ check₂ hcheck₂ hsound₂ hcomp₂ ha₀ hc₀]
    change a₀ = if check₁ p then p.1 else a₀
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Rule-set inclusion between two `ofCertChecker` proof systems sharing the same certificate type
immediately yields a Cook–Reckhow p-simulation. -/
theorem psimulates_ofCertChecker_of_imp {Cert : Type} {encC : Cert ↪ List Bool}
    (DA : Decoder enc) (DC : Decoder encC)
    (check₁ : α × Cert → Bool) (hcheck₁ : ComputableInPolyTime check₁ (encPair enc encC) encBool)
    (hsound₁ : ∀ a c, check₁ (a, c) = true → a ∈ L)
    (hcomp₁ : ∀ a ∈ L, ∃ c, check₁ (a, c) = true)
    (check₂ : α × Cert → Bool) (hcheck₂ : ComputableInPolyTime check₂ (encPair enc encC) encBool)
    (hsound₂ : ∀ a c, check₂ (a, c) = true → a ∈ L)
    (hcomp₂ : ∀ a ∈ L, ∃ c, check₂ (a, c) = true)
    {a₀ : α} (ha₀ : a₀ ∈ L) (himp : ∀ a c, check₁ (a, c) = true → check₂ (a, c) = true) :
    (ofCertChecker DA DC check₂ hcheck₂ hsound₂ hcomp₂ ha₀).PSimulates
      (ofCertChecker DA DC check₁ hcheck₁ hsound₁ hcomp₁ ha₀) :=
  psimulates_ofCertChecker_of_translate DA DC DC check₁ hcheck₁ hsound₁ hcomp₁
    check₂ hcheck₂ hsound₂ hcomp₂ ha₀ Prod.snd (snd enc encC) himp

end GeneralProofSystem

/-! ### Cook–Reckhow QBF refutation calculi, restriction closure, and naturalness -/

/-- The canonical trivial false p-CNF QBF `⟨[], [[]]⟩` (empty prefix, single empty clause). -/
@[expose, simps]
def falseEmptyPCNF : PCNF where
  qprefix := []
  matrix := [[]]

/-- The language of well-formed false p-CNF QBFs. -/
@[expose]
def FalsePCNF : Set PCNF :=
  {Φ : PCNF | Φ.WellFormed ∧ Φ.IsFalse}

/-- `falseEmptyPCNF` is a well-formed false p-CNF QBF. -/
theorem falseEmptyPCNF_mem_FalsePCNF : falseEmptyPCNF ∈ FalsePCNF :=
  ⟨⟨List.isChain_nil, by simp [falseEmptyPCNF],
    by rw [PCNF.vars_eq_nil_of_qprefix_nil falseEmptyPCNF_qprefix]; exact List.nodup_nil,
    by simp [falseEmptyPCNF, CNF.vars]⟩, rfl⟩

/-- Any `PCNF` with a nonempty quantifier prefix is distinct from `falseEmptyPCNF`. -/
theorem ne_falseEmptyPCNF_of_qprefix_ne_nil {Φ : PCNF} (h : Φ.qprefix ≠ []) :
    Φ ≠ falseEmptyPCNF :=
  fun heq ↦ h (congrArg PCNF.qprefix heq)

/-- Existential restrictions preserve membership in `FalsePCNF`. -/
theorem mem_FalsePCNF_restrict {Φ : PCNF} (hΦ : Φ ∈ FalsePCNF) {ρ : ℕ → Option Bool}
    (hρ : Φ.IsExistRestriction ρ) : Φ.restrict ρ ∈ FalsePCNF :=
  ⟨hΦ.1.restrict ρ, hΦ.2.restrict hΦ.1 hρ⟩

/-- A Cook–Reckhow QBF proof (refutation) system: a `Cslib.Complexity.ProofSystem` over `encPCNF`
for the language `FalsePCNF` of well-formed false p-CNF QBFs. -/
abbrev QBFProofSystem : Type :=
  ProofSystem encPCNF FalsePCNF

/-- A QBF proof system `P` is closed under restrictions if there exists a polynomial `p` such that
for every false well-formed QBF `Φ` and every partial assignment `ρ` to existential variables of
`Φ`, the minimum `P`-refutation size of `Φ.restrict ρ` is bounded by `p (minProofSize P Φ)`. -/
@[expose]
def ClosedUnderRestrictions (P : QBFProofSystem) : Prop :=
  ∃ p : Polynomial ℕ, ∀ Φ ∈ FalsePCNF, ∀ ρ : ℕ → Option Bool, Φ.IsExistRestriction ρ →
    minProofSize P (Φ.restrict ρ) ≤ p.eval (minProofSize P Φ)

/-- Stricter constructive closure under restrictions: given any `P`-refutation `π` of `Φ` and any
existential restriction `ρ` (represented as a finite list of `(variable, Bool)` pairs), a
polynomial-time function extracts a `P`-refutation of `Φ.restrict ρ`. -/
@[expose]
def StronglyClosedUnderRestrictions (P : QBFProofSystem) : Prop :=
  ∃ t : List Bool × List (ℕ × Bool) → List Bool,
    ComputableInPolyTime t (encPair encBits (encList (encPair encNat encBool))) encBits ∧
    ∀ (π : List Bool) (asgn : List (ℕ × Bool)),
      (∀ p ∈ asgn, p.1 ∈ (P π).existVars) →
      P (t (π, asgn)) = (P π).restrict (fun v ↦ (asgn.find? fun p ↦ p.1 == v).map Prod.snd)

/-- Strong polynomial-time restriction closure implies `ClosedUnderRestrictions`. -/
theorem StronglyClosedUnderRestrictions.closedUnderRestrictions {P : QBFProofSystem}
    (h : StronglyClosedUnderRestrictions P) : ClosedUnderRestrictions P := by
  obtain ⟨t, ht, htSpec⟩ := h
  obtain ⟨c, d, hle⟩ := ht.polyBounded_length.exists_le
  obtain ⟨cF, dF, hleF⟩ := P.computable.polyBounded_length.exists_le
  let pF : Polynomial ℕ := .C cF * (.X + 1) ^ dF
  let pIn : Polynomial ℕ := 2 * .X + 1 + 5 * pF
  let pOut : Polynomial ℕ := .C c * (pIn + 1) ^ d
  refine ⟨pOut, fun Φ hΦ ρ hρ ↦ ?_⟩
  obtain ⟨π, hπ, hlen⟩ := exists_proof_minProofSize P hΦ
  let asgn : List (ℕ × Bool) :=
    Φ.existVars.filterMap fun v ↦ (ρ v).map fun b ↦ (v, b)
  have hfun : (fun v ↦ (asgn.find? fun p ↦ p.1 == v).map Prod.snd) = ρ := by
    funext v
    cases hρv : ρ v with
    | none =>
      suffices ∀ p ∈ asgn, (p.1 == v) = false by
        rw [List.find?_eq_none.2 fun p hp ↦ by simp [this p hp]]
        rfl
      intro p hp
      obtain ⟨w, -, hw⟩ := List.mem_filterMap.1 hp
      cases hρw : ρ w with
      | none => simp [hρw] at hw
      | some b =>
        simp only [hρw, Option.map_some, Option.some.injEq] at hw
        subst hw
        exact beq_false_of_ne fun heq ↦ by dsimp only at heq; rw [heq, hρv] at hρw; cases hρw
    | some b =>
      have hv : v ∈ Φ.existVars := hρ v (by simp [hρv])
      have hmem : (v, b) ∈ asgn := List.mem_filterMap.2 ⟨v, hv, by simp [hρv]⟩
      obtain ⟨p, hfind⟩ : ∃ p, asgn.find? (fun p ↦ p.1 == v) = some p := by
        cases hf : asgn.find? (fun p ↦ p.1 == v) with
        | some p => exact ⟨p, rfl⟩
        | none =>
          have := (List.find?_eq_none.1 hf) (v, b) hmem
          simp at this
      rw [hfind, Option.map_some]
      have hpMem := List.mem_of_find?_eq_some hfind
      have hpEq : p.1 = v := beq_iff_eq.1 (by simpa using List.find?_some hfind)
      obtain ⟨w, -, hw⟩ := List.mem_filterMap.1 hpMem
      cases hρw : ρ w with
      | none => simp [hρw] at hw
      | some b' =>
        simp only [hρw, Option.map_some, Option.some.injEq] at hw
        subst hw
        dsimp only at hpEq ⊢
        subst hpEq
        rw [hρv] at hρw
        exact hρw.symm
  have hasgnVars : ∀ p ∈ asgn, p.1 ∈ (P π).existVars := by
    rw [hπ]
    intro p hp
    obtain ⟨w, hw, heq⟩ := List.mem_filterMap.1 hp
    cases hρw : ρ w with
    | none => simp [hρw] at heq
    | some b =>
      simp only [hρw, Option.map_some, Option.some.injEq] at heq
      subst heq
      exact hw
  have hspec := htSpec π asgn hasgnVars
  rw [hπ, hfun] at hspec
  have hasgnLen : (encList (encPair encNat encBool) asgn).length ≤ 5 * (encPCNF Φ).length := by
    have h1 : ∀ vs : List ℕ,
        (encList (encPair encNat encBool)
          (vs.filterMap fun v ↦ (ρ v).map fun b ↦ (v, b))).length ≤
          5 * (encList encNat vs).length := by
      intro vs
      induction vs with
      | nil => simp
      | cons v vs ih =>
        cases hρv : ρ v with
        | none =>
          simp only [List.filterMap_cons, hρv, Option.map_none, encList_cons, List.length_append,
            length_frame]
          omega
        | some b =>
          simp only [List.filterMap_cons, hρv, Option.map_some, encList_cons, List.length_append,
            length_frame, length_encPair]
          have hb : (encBool b).length = 1 := rfl
          omega
    have h2 : ∀ qs : List (Bool × List ℕ),
        (encList encNat ((qs.filter Prod.fst).flatMap Prod.snd)).length ≤
          (encQPrefix qs).length := by
      intro qs
      induction qs with
      | nil => simp
      | cons hd rest ih =>
        rcases hd with ⟨_ | _, Z⟩
        · simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, encQPrefix_cons,
            List.length_append, length_frame]
          omega
        · simp only [List.filter_cons, ↓reduceIte, List.flatMap_cons, encList_append,
            encQPrefix_cons, List.length_append, length_frame, length_encPair]
          omega
    have h3 := (h1 Φ.existVars).trans (Nat.mul_le_mul_left 5 (h2 Φ.qprefix))
    dsimp only [asgn]
    rw [PCNF.existVars_of_qprefix_eq rfl] at h3 ⊢
    rw [length_encPCNF]
    omega
  have hΦlen : (encPCNF Φ).length ≤ pF.eval π.length := by
    have := hleF π
    rw [hπ] at this
    simpa [pF] using this
  have hinLen : (encPair encBits (encList (encPair encNat encBool)) (π, asgn)).length ≤
      pIn.eval π.length := by
    simp only [length_encPair, encBits_apply, pIn, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    have := hasgnLen.trans (Nat.mul_le_mul_left 5 hΦlen)
    omega
  have houtLen : (t (π, asgn)).length ≤ pOut.eval π.length := by
    have h0 := hle (π, asgn)
    simp only [encBits_apply] at h0
    have h1 : c * ((encPair encBits (encList (encPair encNat encBool)) (π, asgn)).length + 1) ^ d ≤
        c * (pIn.eval π.length + 1) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hinLen 1) d)
    simpa [pOut] using h0.trans h1
  rw [← hlen]
  exact (minProofSize_le P hspec).trans houtLen

/-- A QBF proof system is natural (in the sense of Beame, Kautz, and Sabharwal 2004) if it is
closed under existential restrictions. -/
@[expose]
def IsNatural (P : QBFProofSystem) : Prop :=
  ClosedUnderRestrictions P

/-- Certificate-level restriction closure implies Cook–Reckhow `ClosedUnderRestrictions` for any
`ofCertChecker` QBF proof system defaulting to `falseEmptyPCNF`. -/
theorem closedUnderRestrictions_ofCertChecker {Cert : Type} {encC : Cert ↪ List Bool}
    (DC : Decoder encC) (check : PCNF × Cert → Bool)
    (hcheck : ComputableInPolyTime check (encPair encPCNF encC) encBool)
    (hsound : ∀ Φ c, check (Φ, c) = true → Φ ∈ FalsePCNF)
    (hcomplete : ∀ Φ ∈ FalsePCNF, ∃ c, check (Φ, c) = true)
    (hrest : ∃ q : Polynomial ℕ, ∀ Φ ∈ FalsePCNF, ∀ c : Cert, ∀ ρ : ℕ → Option Bool,
      Φ.IsExistRestriction ρ → check (Φ, c) = true →
      ∃ c' : Cert, check (Φ.restrict ρ, c') = true ∧ (encC c').length ≤ q.eval (encC c).length) :
    ClosedUnderRestrictions
      (ofCertChecker pcnfDecoder DC check hcheck hsound hcomplete falseEmptyPCNF_mem_FalsePCNF)
        := by
  set P := ofCertChecker pcnfDecoder DC check hcheck hsound hcomplete falseEmptyPCNF_mem_FalsePCNF
  obtain ⟨q, hq⟩ := hrest
  obtain ⟨cA, dA, hDA⟩ := pcnfDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cC, dC, hDC⟩ := DC.computableInPolyTime.polyBounded_length.exists_le
  let pA : Polynomial ℕ := .C cA * (.X + 1) ^ dA
  let pC : Polynomial ℕ := .C cC * (.X + 1) ^ dC
  refine ⟨.X + 2 * pA + 1 + q.comp pC, fun Φ hΦ ρ hρ ↦ ?_⟩
  by_cases h0 : Φ = falseEmptyPCNF
  · subst h0
    have hρnone : ρ = fun _ ↦ none := by
      funext v
      cases hv : ρ v with
      | none => rfl
      | some b =>
        have := hρ v (by simp [hv])
        rw [PCNF.existVars_eq_nil_of_qprefix_nil falseEmptyPCNF_qprefix] at this
        cases this
    have hreq : falseEmptyPCNF.restrict ρ = falseEmptyPCNF := by
      simp [hρnone, PCNF.restrict, falseEmptyPCNF, CNF.restrictBy]
    rw [hreq]
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega
  · obtain ⟨π, hπ, hlen⟩ := exists_proof_minProofSize P hΦ
    obtain ⟨hdecA, hc⟩ := decode_of_ofCertChecker_eq pcnfDecoder DC check hcheck hsound hcomplete
      falseEmptyPCNF_mem_FalsePCNF hπ h0
    obtain ⟨c', hc', hc'len⟩ := hq Φ hΦ (DC.decode (dropFrame π)) ρ hρ hc
    have hmin := minProofSize_ofCertChecker_le pcnfDecoder DC check hcheck hsound hcomplete
      falseEmptyPCNF_mem_FalsePCNF hc'
    have hunf : (Turing.MultiTapeTM.unframe π).length ≤ π.length := by
      suffices ∀ n (w : List Bool), w.length ≤ n →
          (Turing.MultiTapeTM.unframe w).length ≤ w.length from this π.length π le_rfl
      intro n
      induction n with
      | zero =>
        intro w hw; cases w with
        | nil => simp [Turing.MultiTapeTM.unframe]
        | cons _ _ => simp at hw
      | succ n ih =>
        intro w hw
        match w with
        | [] | [true] => simp [Turing.MultiTapeTM.unframe]
        | false :: w' => simp [Turing.MultiTapeTM.unframe]
        | true :: b :: w' =>
          have h' := ih w' (by simp at hw; omega)
          simp only [Turing.MultiTapeTM.unframe, List.length_cons]
          omega
    have hAlen : (encPCNF (Φ.restrict ρ)).length ≤ pA.eval π.length := by
      refine (PCNF.length_encPCNF_restrict_le Φ ρ).trans ?_
      rw [← hdecA]
      have h1 := hDA (unframe π)
      simp only [encBits_apply] at h1
      have h2 : cA * ((unframe π).length + 1) ^ dA ≤ cA * (π.length + 1) ^ dA :=
        Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (Nat.add_le_add_right hunf 1) dA)
      simpa [pA] using h1.trans h2
    have hClen : (encC (DC.decode (dropFrame π))).length ≤ pC.eval π.length := by
      have h1 := hDC (dropFrame π)
      simp only [encBits_apply] at h1
      have h2 : cC * ((dropFrame π).length + 1) ^ dC ≤ cC * (π.length + 1) ^ dC :=
        Nat.mul_le_mul_left cC (Nat.pow_le_pow_left
          (Nat.add_le_add_right (length_dropFrame_le π) 1) dC)
      simpa [pC] using h1.trans h2
    have hc'bound : (encC c').length ≤ (q.comp pC).eval π.length := by
      rw [Polynomial.eval_comp]
      exact hc'len.trans (q.eval_mono hClen)
    change minProofSize P (Φ.restrict ρ) ≤ _ at hmin
    rw [← hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    omega

/-- Unnaturalness criterion: if a family `Φ n ∈ FalsePCNF` (`n ≥ N₀`) has polynomial-size
`P`-refutations while some existential restrictions `(Φ n).restrict (ρ n)` require `2 ^ (n / c)`
size in `P` (`c ≥ 1`), then `P` is unnatural (`¬ IsNatural P`). -/
theorem not_isNatural_of_restrict_poly_exp {P : QBFProofSystem} (Φ : ℕ → PCNF)
    (ρ : ℕ → ℕ → Option Bool) (N₀ c : ℕ) (hc : 1 ≤ c)
    (hmem : ∀ n ≥ N₀, Φ n ∈ FalsePCNF)
    (hρ : ∀ n ≥ N₀, (Φ n).IsExistRestriction (ρ n))
    (hupper : ∃ q : Polynomial ℕ, ∀ n ≥ N₀, minProofSize P (Φ n) ≤ q.eval n)
    (hlower : ∀ n ≥ N₀, 2 ^ (n / c) ≤ minProofSize P ((Φ n).restrict (ρ n))) :
    ¬ IsNatural P := by
  rintro ⟨p, hp⟩
  obtain ⟨q, hq⟩ := hupper
  exact poly_lt_two_pow_contradiction (R := p.comp q) hc hlower fun n hn ↦ by
    rw [Polynomial.eval_comp]
    exact (hp (Φ n) (hmem n hn) (ρ n) (hρ n hn)).trans (p.eval_mono (hq n hn))

/-- Restriction-transfer separation criterion: if `P` is closed under restrictions,
`Φ n ∈ FalsePCNF` has polynomial-size `Q`-refutations, and some existential restrictions
`(Φ n).restrict (ρ n)` require `2 ^ (n / c)` size in `P` (`c ≥ 1`), then `P` does not simulate
`Q`. -/
theorem not_simulates_of_closedUnderRestrictions_poly_exp {P Q : QBFProofSystem}
    (hclosed : ClosedUnderRestrictions P) (Φ : ℕ → PCNF) (ρ : ℕ → ℕ → Option Bool)
    (N₀ c : ℕ) (hc : 1 ≤ c) (hmem : ∀ n ≥ N₀, Φ n ∈ FalsePCNF)
    (hρ : ∀ n ≥ N₀, (Φ n).IsExistRestriction (ρ n))
    (hupper : ∃ q : Polynomial ℕ, ∀ n ≥ N₀, minProofSize Q (Φ n) ≤ q.eval n)
    (hlower : ∀ n ≥ N₀, 2 ^ (n / c) ≤ minProofSize P ((Φ n).restrict (ρ n))) :
    ¬ P.Simulates Q := by
  intro hsim
  obtain ⟨pRest, hpRest⟩ := hclosed
  obtain ⟨pSim, hpSim⟩ := (simulates_iff_minProofSize P Q).1 hsim
  obtain ⟨q, hq⟩ := hupper
  exact poly_lt_two_pow_contradiction (R := pRest.comp (pSim.comp q)) hc hlower fun n hn ↦ by
    simp only [Polynomial.eval_comp]
    exact (hpRest (Φ n) (hmem n hn) (ρ n) (hρ n hn)).trans
      (pRest.eval_mono ((hpSim (Φ n) (hmem n hn)).trans (pSim.eval_mono (hq n hn))))

end PrenexQBF
end PaperLib
