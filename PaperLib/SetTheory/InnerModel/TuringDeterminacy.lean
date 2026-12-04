/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.InnerModel.TuringAbsoluteness

import PaperLib.SetTheory.InnerModel.FiniteWalkDefinability
import TauCeti.Computability.RecursiveIn

/-!
# Turing Determinacy, Real Choice Principles, and Martin's Theorem

This module develops internal Turing determinacy $\mathrm{TD}^M$, countable and dependent choice
for sets of reals ($\mathrm{AC}_\omega(\mathbb{R})^M$ and $\mathrm{DC}(\mathbb{R})^M$), choice
implications ($\mathrm{DC}^M \implies \mathrm{DC}(\mathbb{R})^M \implies
\mathrm{AC}_\omega(\mathbb{R})^M$) inside transitive $\mathrm{ZF}$-models, a choice-based
refutation of $\mathrm{TD}^V$ in the ambient universe $V$, and Martin's cone theorem
($\mathrm{AD}^M \implies \mathrm{TD}^M$), all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `ZFClass.SatisfiesTuringDeterminacy`: internal Turing determinacy $\mathrm{TD}^M$ — every subset
  $A \in M$ of `M.turingDegreesOf` contains or is disjoint from an internal upper Turing cone
  `M.turingUpperCone d`.
* `ZFClass.SatisfiesCountableChoiceReals`: countable choice for reals
  $\mathrm{AC}_\omega(\mathbb{R})^M$ inside a class `M`.
* `ZFClass.SatisfiesDependentChoicesReals`: dependent choices for reals
  $\mathrm{DC}(\mathbb{R})^M$ inside a class `M`.

## Main results

* **Axiom unfoldings**: `ZFClass.satisfiesTuringDeterminacy_def`,
  `ZFClass.satisfiesTuringDeterminacy_iff`, `ZFClass.satisfiesCountableChoiceReals_def`,
  `ZFClass.satisfiesCountableChoiceReals_iff`, `ZFClass.satisfiesDependentChoicesReals_def`,
  `ZFClass.satisfiesDependentChoicesReals_iff`.
* **Real choice witnesses and implications**: `ZFClass.satisfiesCountableChoiceReals_univ`,
  `ZFClass.satisfiesDependentChoicesReals_univ`,
  `ZFClass.SatisfiesDependentChoices.satisfiesDependentChoicesReals`,
  `ZFClass.SatisfiesDependentChoicesReals.satisfiesCountableChoiceReals`.
* **Refutation of $\mathrm{TD}^V$ under Choice**: `ZFClass.not_satisfiesTuringDeterminacy_univ`.
* **Martin's theorem ($\mathrm{AD}^M \implies \mathrm{TD}^M$) and real closure**:
  `ZFClass.SatisfiesRealDeterminacy.forall_baireRealToZFSet_mem`,
  `ZFClass.SatisfiesRealDeterminacy.forall_natSetToZFSet_mem`,
  `ZFClass.SatisfiesRealDeterminacy.realsOf_eq_omega_powerset`,
  `ZFClass.SatisfiesRealDeterminacy.baireSetToZFSet_univ_mem`,
  `ZFClass.SatisfiesRealDeterminacy.baireSetToZFSet_mem_of_isClassDefinable`,
  `ZFClass.SatisfiesRealDeterminacy.satisfiesTuringDeterminacy`.

## Implementation notes

* The choice-free implication $\mathrm{DC}(\mathbb{R})^M \implies \mathrm{AC}_\omega(\mathbb{R})^M$
  encodes finite partial choice sequences as single reals via Cantor pairing, builds the successor
  relation inside `M` by definable comprehension, and decodes the $n$-th slice of the resulting
  $\mathrm{DC}(\mathbb{R})^M$ sequence.
* The refutation $\neg\mathrm{TD}^V$ constructs a cone-splitting set of total Turing degrees by
  transfinite recursion of length $\mathfrak{c} = 2^{\aleph_0}$ and embeds it into
  `(Set.univ : ZFClass).turingDegreesOf`.
* Martin's theorem first deduces that every Baire real and every class-definable set of Baire reals
  has its `ZFSet` code in `M`, then applies $\mathrm{AD}^M$ to the definable payoff set of plays
  whose nonzero-support Turing degree lies in `A`.

## References

* D. A. Martin, *The axiom of determinateness and reduction principles in the analytical hierarchy*,
  Bull. Amer. Math. Soc. **74** (1968), 687–689, `doi:10.1090/s0002-9904-1968-11995-0`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, New York, 1995, Theorem 20.12,
  `doi:10.1007/978-1-4612-4190-4`, ISBN 0-387-94374-9.
* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., Mathematical Surveys and Monographs,
  vol. 155, AMS, 2009, Exercise 6A.17, `doi:10.1090/surv/155`.
* T. Jech, *Set Theory*, 3rd Millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN 978-3-540-44085-7.

## Tags

set theory, inner models, Turing determinacy, Martin's theorem, axiom of determinacy,
dependent choice
-/

public section

universe u

open scoped Cardinal Computability

namespace ZFClass

/-! ### 1. Internal Turing Determinacy and Real Choice Predicates -/

section Axioms

/-- **Internal Turing Determinacy** ($\mathrm{TD}^M$): every subset `A ⊆ M.turingDegreesOf` in
`M` either contains or is disjoint from an internal upper Turing cone `M.turingUpperCone d`. -/
def SatisfiesTuringDeterminacy (M : ZFClass.{u}) : Prop :=
  ∀ A ∈ M, A ⊆ M.turingDegreesOf →
    ∃ d ∈ M.turingDegreesOf,
      M.turingUpperCone d ⊆ A ∨ M.turingUpperCone d ⊆ M.turingDegreesOf \ A

/-- Definitional unfolding of `ZFClass.SatisfiesTuringDeterminacy`. -/
theorem satisfiesTuringDeterminacy_def (M : ZFClass.{u}) :
    M.SatisfiesTuringDeterminacy =
      (∀ A ∈ M, A ⊆ M.turingDegreesOf → ∃ d ∈ M.turingDegreesOf,
        M.turingUpperCone d ⊆ A ∨ M.turingUpperCone d ⊆ M.turingDegreesOf \ A) := by rfl

/-- Characterization of `ZFClass.SatisfiesTuringDeterminacy`. -/
@[simp, grind =] theorem satisfiesTuringDeterminacy_iff {M : ZFClass.{u}} :
    M.SatisfiesTuringDeterminacy ↔
      ∀ A ∈ M, A ⊆ M.turingDegreesOf → ∃ d ∈ M.turingDegreesOf,
        M.turingUpperCone d ⊆ A ∨ M.turingUpperCone d ⊆ M.turingDegreesOf \ A := by rfl

/-- **Countable Choice for Reals** ($\mathrm{AC}_\omega(\mathbb{R})^M$): every `ω`-indexed family
in `M` of nonempty subsets of `M.realsOf` admits a choice function in `M`. -/
def SatisfiesCountableChoiceReals (M : ZFClass.{u}) : Prop :=
  ∀ A ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf.powerset A →
    (∀ n : ℕ, ∀ B : ZFSet.{u}, ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → B.Nonempty) →
    ∃ f ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf f ∧
      ∀ n : ℕ, ∀ B r : ZFSet.{u},
        ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → ZFSet.pair (ZFSet.zfNat.{u} n) r ∈ f → r ∈ B

/-- Definitional unfolding of `ZFClass.SatisfiesCountableChoiceReals`. -/
theorem satisfiesCountableChoiceReals_def (M : ZFClass.{u}) :
    M.SatisfiesCountableChoiceReals =
      (∀ A ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf.powerset A →
        (∀ n : ℕ, ∀ B : ZFSet.{u}, ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → B.Nonempty) →
        ∃ f ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf f ∧ ∀ n : ℕ, ∀ B r : ZFSet.{u},
          ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → ZFSet.pair (ZFSet.zfNat.{u} n) r ∈ f →
          r ∈ B) := by rfl

/-- Characterization of `ZFClass.SatisfiesCountableChoiceReals`. -/
@[simp, grind =] theorem satisfiesCountableChoiceReals_iff {M : ZFClass.{u}} :
    M.SatisfiesCountableChoiceReals ↔
      ∀ A ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf.powerset A →
        (∀ n : ℕ, ∀ B : ZFSet.{u}, ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → B.Nonempty) →
        ∃ f ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf f ∧ ∀ n : ℕ, ∀ B r : ZFSet.{u},
          ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → ZFSet.pair (ZFSet.zfNat.{u} n) r ∈ f →
          r ∈ B := by rfl

/-- **Dependent Choices for Reals** ($\mathrm{DC}(\mathbb{R})^M$): every total binary relation
`R ∈ M` on `M.realsOf` admits an `ω`-sequence in `M` advancing along `R`. -/
def SatisfiesDependentChoicesReals (M : ZFClass.{u}) : Prop :=
  ∀ R ∈ M, R ⊆ M.realsOf.prod M.realsOf →
    (∀ x ∈ M.realsOf, ∃ y ∈ M.realsOf, ZFSet.pair x y ∈ R) →
    ∃ f ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf f ∧
      ∀ n : ℕ, ∀ x y : ZFSet.{u},
        ZFSet.pair (ZFSet.zfNat.{u} n) x ∈ f →
        ZFSet.pair (ZFSet.zfNat.{u} (n + 1)) y ∈ f → ZFSet.pair x y ∈ R

/-- Definitional unfolding of `ZFClass.SatisfiesDependentChoicesReals`. -/
theorem satisfiesDependentChoicesReals_def (M : ZFClass.{u}) :
    M.SatisfiesDependentChoicesReals =
      (∀ R ∈ M, R ⊆ M.realsOf.prod M.realsOf →
        (∀ x ∈ M.realsOf, ∃ y ∈ M.realsOf, ZFSet.pair x y ∈ R) →
        ∃ f ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf f ∧ ∀ n : ℕ, ∀ x y : ZFSet.{u},
          ZFSet.pair (ZFSet.zfNat.{u} n) x ∈ f →
          ZFSet.pair (ZFSet.zfNat.{u} (n + 1)) y ∈ f → ZFSet.pair x y ∈ R) := by rfl

/-- Characterization of `ZFClass.SatisfiesDependentChoicesReals`. -/
@[simp, grind =] theorem satisfiesDependentChoicesReals_iff {M : ZFClass.{u}} :
    M.SatisfiesDependentChoicesReals ↔
      ∀ R ∈ M, R ⊆ M.realsOf.prod M.realsOf →
        (∀ x ∈ M.realsOf, ∃ y ∈ M.realsOf, ZFSet.pair x y ∈ R) →
        ∃ f ∈ M, ZFSet.IsFunc ZFSet.omega M.realsOf f ∧ ∀ n : ℕ, ∀ x y : ZFSet.{u},
          ZFSet.pair (ZFSet.zfNat.{u} n) x ∈ f →
          ZFSet.pair (ZFSet.zfNat.{u} (n + 1)) y ∈ f → ZFSet.pair x y ∈ R := by rfl

end Axioms

/-! ### 2. Real Choice Implications and Non-TD Witness in $V$ -/

section RealChoice

/-- Positive witness: `Set.univ : ZFClass.{u}` satisfies Countable Choice for Reals. -/
theorem satisfiesCountableChoiceReals_univ :
    SatisfiesCountableChoiceReals (Set.univ : ZFClass.{u}) := by
  classical
  intro A _ hAfunc hne
  have hex : ∀ n : ℕ, ∃ B r : ZFSet.{u},
      ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A ∧ r ∈ B := fun n ↦ by
    obtain ⟨B, hAB, _⟩ := hAfunc.2 (ZFSet.zfNat.{u} n) (ZFSet.zfNat_mem_omega n)
    obtain ⟨r, hrB⟩ := hne n B hAB
    exact ⟨B, r, hAB, hrB⟩
  let seq : ℕ → ZFSet.{u} := fun n ↦ (hex n).choose_spec.choose
  have hseq_mem : ∀ n : ℕ, seq n ∈ realsOf (Set.univ : ZFClass.{u}) := fun n ↦
    (ZFSet.mem_powerset.mp (ZFSet.pair_mem_prod.mp
      (hAfunc.1 (hex n).choose_spec.choose_spec.1)).2) (hex n).choose_spec.choose_spec.2
  refine ⟨ZFSet.mkFnNat seq, trivial, ZFSet.isFunc_mkFnNat hseq_mem, fun n B r hAB hfr ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := hAfunc.2 (ZFSet.zfNat.{u} n) (ZFSet.zfNat_mem_omega n)
  have hBeq := huniq B hAB |>.trans (huniq _ (hex n).choose_spec.choose_spec.1).symm
  rw [ZFSet.pair_mem_mkFnNat_iff.mp hfr, hBeq]
  exact (hex n).choose_spec.choose_spec.2

/-- Positive witness: `Set.univ : ZFClass.{u}` satisfies Dependent Choices for Reals. -/
theorem satisfiesDependentChoicesReals_univ :
    SatisfiesDependentChoicesReals (Set.univ : ZFClass.{u}) := by
  classical
  intro R _ _ htot
  have h0 : (∅ : ZFSet.{u}) ∈ realsOf (Set.univ : ZFClass.{u}) :=
    mem_realsOf_iff.mpr ⟨ZFSet.empty_subset _, trivial⟩
  let seq : ℕ → {z : ZFSet.{u} // z ∈ realsOf (Set.univ : ZFClass.{u})} :=
    Nat.rec ⟨∅, h0⟩ fun _ cur ↦
      ⟨(htot cur.1 cur.2).choose, (htot cur.1 cur.2).choose_spec.1⟩
  refine ⟨ZFSet.mkFnNat (fun n ↦ (seq n).1), trivial,
    ZFSet.isFunc_mkFnNat (fun n ↦ (seq n).2), fun n x y hx hy ↦ ?_⟩
  rw [ZFSet.pair_mem_mkFnNat_iff.mp hx, ZFSet.pair_mem_mkFnNat_iff.mp hy]
  exact (htot (seq n).1 (seq n).2).choose_spec.2

/-- Full Dependent Choices inside a transitive $\mathrm{ZF}$-model implies Dependent Choices for
Reals. -/
theorem SatisfiesDependentChoices.satisfiesDependentChoicesReals {M : ZFClass.{u}}
    (hM : M.IsZFModel) (hdc : M.SatisfiesDependentChoices) :
    M.SatisfiesDependentChoicesReals := by
  intro R hRM _ htot
  have hXne : M.realsOf ≠ ∅ := fun hEq ↦
    ZFSet.notMem_empty ∅ (hEq ▸ empty_mem_realsOf hM.isRudimentaryClosed)
  obtain ⟨f, hfM, hffunc, hfstep⟩ := hdc M.realsOf (realsOf_mem hM) hXne R hRM htot
  refine ⟨f, hfM, ZFSet.omega_eq_toZFSet_omega0.symm ▸ hffunc, fun n x y hx hy ↦ ?_⟩
  exact hfstep n x y (ZFSet.zfNat_eq_toZFSet n ▸ hx) (ZFSet.zfNat_eq_toZFSet (n + 1) ▸ hy)

private def natPairRel (x y z : ZFSet.{u}) : Prop :=
  ∃ a b : ℕ, x = ZFSet.zfNat.{u} a ∧ y = ZFSet.zfNat.{u} b ∧ z = ZFSet.zfNat.{u} (Nat.pair a b)

private lemma natPairRel_zfNat_iff {a b : ℕ} {z : ZFSet.{u}} :
    natPairRel.{u} (ZFSet.zfNat.{u} a) (ZFSet.zfNat.{u} b) z ↔
      z = ZFSet.zfNat.{u} (Nat.pair a b) := by
  refine ⟨?_, fun h ↦ ⟨a, b, rfl, rfl, h⟩⟩
  rintro ⟨a', b', ha, hb, hz⟩
  rwa [← ZFSet.zfNat_injective ha, ← ZFSet.zfNat_injective hb] at hz

private lemma natPairRel_fst_inj {a₁ b₁ a₂ b₂ : ℕ} {p : ZFSet.{u}}
    (h₁ : natPairRel.{u} (ZFSet.zfNat.{u} a₁) (ZFSet.zfNat.{u} b₁) p)
    (h₂ : natPairRel.{u} (ZFSet.zfNat.{u} a₂) (ZFSet.zfNat.{u} b₂) p) : a₁ = a₂ :=
  (Nat.pair_eq_pair.mp (ZFSet.zfNat_injective
    ((natPairRel_zfNat_iff.mp h₁).symm.trans (natPairRel_zfNat_iff.mp h₂)))).1

private def isValidSeq (A s n_z : ZFSet.{u}) : Prop :=
  s ⊆ ZFSet.omega ∧ n_z ∈ ZFSet.omega ∧
  (∃ p₀ ∈ s, natPairRel.{u} ∅ n_z p₀) ∧
  (∀ p ∈ s, natPairRel.{u} ∅ n_z p ∨
    ∃ k_z ∈ n_z, ∃ m_z ∈ ZFSet.omega, natPairRel.{u} (insert k_z k_z) m_z p) ∧
  (∀ k_z ∈ n_z, ∀ B : ZFSet.{u}, ZFSet.pair k_z B ∈ A →
    ∃ r ∈ B, ∀ m_z ∈ ZFSet.omega, m_z ∈ r ↔
      ∃ p ∈ s, natPairRel.{u} (insert k_z k_z) m_z p)

private lemma isClassDefinable_isValidSeq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A : ZFSet.{u}} (hA : A ∈ M) :
    M.IsClassDefinable 2 fun xs ↦ isValidSeq.{u} A (xs 0).1 (xs 1).1 := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω (n : ℕ) :=
    isDefTerm_const (M := M) (n := n) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  let hnp := isClassDefinable_natPair hM
  have htag := (hnp.comp₃ (isDefTerm_empty hM 3) (v 3 2) (v 3 0)).ex_mem (v 2 0)
  have hshape := ((hnp.comp₃ (isDefTerm_empty hM 3) (v 3 2) (v 3 0)).or
    ((((hnp.comp₃ ((v 5 1).succ hM) (v 5 0) (v 5 2)).ex_omega hM).ex_mem (v 3 2)))).all_mem
    (v 2 0)
  have hslice := ((v 6 0).mem (v 6 1)).iff
    ((hnp.comp₃ ((v 7 4).succ hM) (v 7 1) (v 7 0)).ex_mem (v 6 4))
  have hex_r := (hslice.all_mem (hω 5)).ex_mem (v 4 0)
  have hchoice := (((isClassDefinable_pairMem_const hM.isTransitiveClass ⟨A, hA⟩ 1 0).imp
    hex_r).all).all_mem (v 2 1)
  have hraw := ((v 2 0).sub hM (hω 2)).and <| ((v 2 1).mem (hω 2)).and <|
    htag.and <| hshape.and hchoice
  refine IsClassDefinable.congr (fun xs ↦ ?_) hraw
  simp only [isValidSeq, natPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun ⟨p₀, hp₀, hp⟩ ↦ ⟨⟨p₀, hM.isTransitiveClass.mem_of_mem (xs 0).2 hp₀⟩, hp₀, hp⟩,
      fun ⟨p₀, hp₀, hp⟩ ↦ ⟨p₀.1, hp₀, hp⟩⟩
  · refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
    · rcases h p.1 hp with ht | ⟨k, hk, m, hm, hmnp⟩
      · exact Or.inl ht
      · exact Or.inr ⟨⟨k, hM.isTransitiveClass.mem_of_mem (xs 1).2 hk⟩, hk,
          ⟨m, hM.isRudimentaryClosed.mem_of_mem_omega hm⟩, hm, hmnp⟩
    · rcases h ⟨p, hM.isTransitiveClass.mem_of_mem (xs 0).2 hp⟩ hp with ht | ⟨k, hk, m, hm, hmnp⟩
      · exact Or.inl ht
      · exact Or.inr ⟨k.1, hk, m.1, hm, hmnp⟩
  · refine ⟨fun h k hk B hB ↦ ?_, fun h k hk B hB ↦ ?_⟩
    · obtain ⟨r, hrB, hr⟩ := h k.1 hk B.1 hB
      refine ⟨⟨r, hM.isTransitiveClass.mem_of_mem B.2 hrB⟩, hrB, fun m hm ↦ (hr m.1 hm).trans ?_⟩
      exact ⟨fun ⟨p, hp, hnp⟩ ↦ ⟨⟨p, hM.isTransitiveClass.mem_of_mem (xs 0).2 hp⟩, hp, hnp⟩,
        fun ⟨p, hp, hnp⟩ ↦ ⟨p.1, hp, hnp⟩⟩
    · have hBM : B ∈ M :=
        ZFSet.pair_right_mem hM.isTransitiveClass (hM.isTransitiveClass.mem_of_mem hA hB)
      obtain ⟨r, hrB, hr⟩ := h ⟨k, hM.isTransitiveClass.mem_of_mem (xs 1).2 hk⟩ hk ⟨B, hBM⟩ hB
      refine ⟨r.1, hrB, fun m hm ↦ (hr ⟨m, hM.isRudimentaryClosed.mem_of_mem_omega hm⟩ hm).trans ?_⟩
      exact ⟨fun ⟨p, hp, hnp⟩ ↦ ⟨p.1, hp, hnp⟩,
        fun ⟨p, hp, hnp⟩ ↦ ⟨⟨p, hM.isTransitiveClass.mem_of_mem (xs 0).2 hp⟩, hp, hnp⟩⟩

private lemma isValidSeq_length_unique {A s : ZFSet.{u}} {n₁ n₂ : ℕ}
    (h₁ : isValidSeq.{u} A s (ZFSet.zfNat.{u} n₁))
    (h₂ : isValidSeq.{u} A s (ZFSet.zfNat.{u} n₂)) : n₁ = n₂ := by
  obtain ⟨p₀, hp₀, hnp₀⟩ := h₁.2.2.1
  rw [← ZFSet.zfNat_zero, natPairRel_zfNat_iff] at hnp₀
  rcases h₂.2.2.2.1 p₀ hp₀ with htag | ⟨k_z, _, _, _, a, _, ha, _, hp⟩
  · rw [← ZFSet.zfNat_zero, natPairRel_zfNat_iff] at htag
    exact (Nat.pair_eq_pair.mp (ZFSet.zfNat_injective (hnp₀.symm.trans htag))).2
  · rw [hnp₀, ZFSet.zfNat_inj] at hp
    exact absurd (Nat.pair_eq_pair.mp hp).1.symm fun ha0 ↦ by
      rw [ha0, ZFSet.zfNat_zero] at ha; exact ZFSet.notMem_empty k_z (ha ▸ ZFSet.mem_insert k_z k_z)

private lemma natSet_slice_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {r : ZFSet.{u}} (hr : r ∈ M)
    (k : ℕ) :
    ZFSet.natSetToZFSet.{u} {p : ℕ | ∃ m ∈ ZFSet.zfSetToNatSet r, p = Nat.pair (k + 1) m} ∈ M := by
  let P : ZFSet.{u} → Prop := fun p ↦
    ∃ m : M, m.1 ∈ ZFSet.omega ∧ m.1 ∈ r ∧ natPairRel.{u} (ZFSet.zfNat.{u} (k + 1)) m.1 p
  have hsep : ZFSet.omega.sep P ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass
    hM.satisfiesComprehension hM.isRudimentaryClosed.omega_mem
    (((((isDefTerm_var 0).mem (isDefTerm_const ⟨r, hr⟩)).and
      ((isClassDefinable_natPair hM).comp₃ (isDefTerm_zfNat hM 2 (k + 1))
        (isDefTerm_var 0) (isDefTerm_var 1))).ex_omega hM :
      M.IsClassDefinable 1 fun xs ↦ P (xs 0).1))
  suffices hEq : ZFSet.omega.sep P =
      ZFSet.natSetToZFSet.{u} {p : ℕ | ∃ m ∈ ZFSet.zfSetToNatSet r, p = Nat.pair (k + 1) m} from
    hEq ▸ hsep
  ext p; simp only [ZFSet.mem_sep, ZFSet.mem_natSetToZFSet_iff, P]; constructor
  · rintro ⟨_, m, hmω, hmr, hnp⟩
    obtain ⟨m', hm'⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hmω
    rw [hm'] at hmr hnp; rw [natPairRel_zfNat_iff] at hnp
    exact ⟨Nat.pair (k + 1) m', ⟨m', ZFSet.mem_zfSetToNatSet_iff.mpr hmr, rfl⟩, hnp⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨ZFSet.zfNat_mem_omega _,
      ⟨ZFSet.zfNat m, hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega m)⟩,
      ZFSet.zfNat_mem_omega m, ZFSet.mem_zfSetToNatSet_iff.mp hm, natPairRel_zfNat_iff.mpr rfl⟩

private lemma mem_natSet_slice_iff {r : ZFSet.{u}} {k j m : ℕ} :
    (∃ p ∈ ZFSet.natSetToZFSet.{u}
        {p : ℕ | ∃ m' ∈ ZFSet.zfSetToNatSet r, p = Nat.pair (k + 1) m'},
      natPairRel.{u} (insert (ZFSet.zfNat.{u} j) (ZFSet.zfNat.{u} j)) (ZFSet.zfNat.{u} m) p) ↔
      k = j ∧ ZFSet.zfNat.{u} m ∈ r := by
  rw [← ZFSet.zfNat_succ]; constructor
  · rintro ⟨p, hp, hnp⟩
    rw [natPairRel_zfNat_iff] at hnp
    obtain ⟨_, ⟨m', hm', rfl⟩, hpeq⟩ := ZFSet.mem_natSetToZFSet_iff.mp hp
    rw [hpeq, ZFSet.zfNat_inj] at hnp
    obtain ⟨hkj, rfl⟩ := Nat.pair_eq_pair.mp hnp
    exact ⟨by omega, ZFSet.mem_zfSetToNatSet_iff.mp hm'⟩
  · rintro ⟨rfl, hm⟩
    exact ⟨ZFSet.zfNat (Nat.pair (k + 1) m),
      ZFSet.zfNat_mem_natSetToZFSet_iff.mpr ⟨m, ZFSet.mem_zfSetToNatSet_iff.mpr hm, rfl⟩,
      natPairRel_zfNat_iff.mpr rfl⟩

private lemma exists_extend_validSeq {M : ZFClass.{u}} (hM : M.IsZFModel) {A : ZFSet.{u}}
    (hAfunc : ZFSet.IsFunc ZFSet.omega M.realsOf.powerset A)
    (hne : ∀ n : ℕ, ∀ B : ZFSet.{u}, ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → B.Nonempty)
    {s : ZFSet.{u}} (hs : s ∈ M.realsOf) {n : ℕ} (hval : isValidSeq.{u} A s (ZFSet.zfNat.{u} n)) :
    ∃ t ∈ M.realsOf, isValidSeq.{u} A t (ZFSet.zfNat.{u} (n + 1)) := by
  obtain ⟨B, hAB, hBuniq⟩ := hAfunc.2 (ZFSet.zfNat.{u} n) (ZFSet.zfNat_mem_omega n)
  obtain ⟨r, hrB⟩ := hne n B hAB
  have hrR : r ∈ M.realsOf := ZFSet.mem_powerset.mp (ZFSet.pair_mem_prod.mp (hAfunc.1 hAB)).2 hrB
  have htag (k : ℕ) : ({ZFSet.zfNat.{u} (Nat.pair 0 k)} : ZFSet.{u}) ∈ M :=
    hM.isRudimentaryClosed.singleton_mem
      (hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega _))
  let slice := ZFSet.natSetToZFSet.{u} {p : ℕ | ∃ m ∈ ZFSet.zfSetToNatSet r, p = Nat.pair (n + 1) m}
  let t : ZFSet.{u} :=
    (s \ {ZFSet.zfNat.{u} (Nat.pair 0 n)}) ∪ {ZFSet.zfNat.{u} (Nat.pair 0 (n + 1))} ∪ slice
  have htM : t ∈ M := hM.isRudimentaryClosed.union_mem (hM.isRudimentaryClosed.union_mem
    (hM.isRudimentaryClosed.sdiff_mem (mem_realsOf_iff.mp hs).2 (htag n)) (htag (n + 1)))
    (natSet_slice_mem hM (mem_realsOf_iff.mp hrR).2 n)
  have htω : t ⊆ ZFSet.omega := fun z hz ↦ by
    rcases ZFSet.mem_union.mp hz with hz1 | hzS
    · rcases ZFSet.mem_union.mp hz1 with hzs | hz1
      · exact (mem_realsOf_iff.mp hs).1 (ZFSet.mem_sdiff.mp hzs).1
      · rw [ZFSet.mem_singleton.mp hz1]; exact ZFSet.zfNat_mem_omega _
    · exact ZFSet.natSetToZFSet_subset_omega _ hzS
  refine ⟨t, mem_realsOf_iff.mpr ⟨htω, htM⟩, htω, ZFSet.zfNat_mem_omega _, ?_, ?_, ?_⟩
  · exact ⟨ZFSet.zfNat (Nat.pair 0 (n + 1)),
      ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl)))),
      ZFSet.zfNat_zero ▸ natPairRel_zfNat_iff.mpr rfl⟩
  · intro p hp
    rcases ZFSet.mem_union.mp hp with hp1 | hpS
    · rcases ZFSet.mem_union.mp hp1 with hps | hp1
      · obtain ⟨hps, hpnot⟩ := ZFSet.mem_sdiff.mp hps
        rcases hval.2.2.2.1 p hps with htag | ⟨k_z, hk, m_z, hmω, hnp⟩
        · rw [← ZFSet.zfNat_zero, natPairRel_zfNat_iff] at htag
          exact False.elim (hpnot (ZFSet.mem_singleton.mpr htag))
        · obtain ⟨k, hklt, rfl⟩ := ZFSet.mem_zfNat_iff.mp hk
          exact Or.inr ⟨ZFSet.zfNat k, ZFSet.zfNat_mem_zfNat_iff.mpr (Nat.lt_succ_of_lt hklt),
            m_z, hmω, hnp⟩
      · rw [ZFSet.mem_singleton.mp hp1]
        exact Or.inl (ZFSet.zfNat_zero ▸ natPairRel_zfNat_iff.mpr rfl)
    · obtain ⟨_, ⟨m, _, rfl⟩, rfl⟩ := ZFSet.mem_natSetToZFSet_iff.mp hpS
      exact Or.inr ⟨ZFSet.zfNat n, ZFSet.zfNat_mem_zfNat_iff.mpr (Nat.lt_succ_self n),
        ZFSet.zfNat m, ZFSet.zfNat_mem_omega m, ZFSet.zfNat_succ n ▸ natPairRel_zfNat_iff.mpr rfl⟩
  · intro k_z hk B' hAB'
    obtain ⟨k, hklt, rfl⟩ := ZFSet.mem_zfNat_iff.mp hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hklt with hkn | rfl
    · obtain ⟨r', hr'B', hr'⟩ :=
        hval.2.2.2.2 (ZFSet.zfNat k) (ZFSet.zfNat_mem_zfNat_iff.mpr hkn) B' hAB'
      refine ⟨r', hr'B', fun m_z hmω ↦ (hr' m_z hmω).trans ⟨?_, ?_⟩⟩
      · rintro ⟨p, hps, hnp⟩
        obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hmω
        refine ⟨p, ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_union.mpr (Or.inl
          (ZFSet.mem_sdiff.mpr ⟨hps, fun heq ↦ by
            have := natPairRel_fst_inj (ZFSet.zfNat_succ k ▸ hnp)
              (natPairRel_zfNat_iff.mpr (ZFSet.mem_singleton.mp heq))
            omega⟩)))), hnp⟩
      · rintro ⟨p, hpt, hnp⟩
        obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hmω
        rcases ZFSet.mem_union.mp hpt with hp1 | hpS
        · rcases ZFSet.mem_union.mp hp1 with hps | hp1
          · exact ⟨p, (ZFSet.mem_sdiff.mp hps).1, hnp⟩
          · exact False.elim (by
              have := natPairRel_fst_inj (ZFSet.zfNat_succ k ▸ hnp)
                (natPairRel_zfNat_iff.mpr (ZFSet.mem_singleton.mp hp1))
              omega)
        · exact False.elim (by have := (mem_natSet_slice_iff.mp ⟨p, hpS, hnp⟩).1; omega)
    · refine ⟨r, hBuniq B' hAB' ▸ hrB, fun m_z hmω ↦ ?_⟩
      obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hmω
      constructor
      · intro hmr
        obtain ⟨p, hpS, hnp⟩ := mem_natSet_slice_iff.mpr ⟨rfl, hmr⟩
        exact ⟨p, ZFSet.mem_union.mpr (Or.inr hpS), hnp⟩
      · rintro ⟨p, hpt, hnp⟩
        rcases ZFSet.mem_union.mp hpt with hp1 | hpS
        · rw [← ZFSet.zfNat_succ] at hnp
          rcases ZFSet.mem_union.mp hp1 with hps | hp1
          · rcases hval.2.2.2.1 p (ZFSet.mem_sdiff.mp hps).1 with
                htag | ⟨k', hk', m', hm'ω, hnp'⟩
            · exact False.elim (by
                have := natPairRel_fst_inj hnp (ZFSet.zfNat_zero ▸ htag); omega)
            · obtain ⟨j, hj, rfl⟩ := ZFSet.mem_zfNat_iff.mp hk'
              obtain ⟨m'', rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hm'ω
              exact False.elim (by
                have := natPairRel_fst_inj hnp (ZFSet.zfNat_succ j ▸ hnp'); omega)
          · exact False.elim (by
              have := natPairRel_fst_inj hnp
                (natPairRel_zfNat_iff.mpr (ZFSet.mem_singleton.mp hp1))
              omega)
        · exact (mem_natSet_slice_iff.mp ⟨p, hpS, hnp⟩).2

private lemma exists_init_validSeq {M : ZFClass.{u}} (hM : M.IsZFModel) {A : ZFSet.{u}}
    (hAfunc : ZFSet.IsFunc ZFSet.omega M.realsOf.powerset A)
    (hne : ∀ n : ℕ, ∀ B : ZFSet.{u}, ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → B.Nonempty) :
    ∃ t ∈ M.realsOf, isValidSeq.{u} A t (ZFSet.zfNat.{u} 1) := by
  let s₀ : ZFSet.{u} := {ZFSet.zfNat.{u} (Nat.pair 0 0)}
  have hs₀ω : s₀ ⊆ ZFSet.omega := fun z hz ↦
    (ZFSet.mem_singleton.mp hz) ▸ ZFSet.zfNat_mem_omega _
  have hs₀R : s₀ ∈ M.realsOf := mem_realsOf_iff.mpr ⟨hs₀ω, hM.isRudimentaryClosed.singleton_mem
    (hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega _))⟩
  have hval₀ : isValidSeq.{u} A s₀ (ZFSet.zfNat.{u} 0) :=
    ⟨hs₀ω, ZFSet.zfNat_mem_omega 0,
      ⟨ZFSet.zfNat (Nat.pair 0 0), ZFSet.mem_singleton.mpr rfl,
        ZFSet.zfNat_zero ▸ natPairRel_zfNat_iff.mpr rfl⟩,
      fun p hp ↦ Or.inl ((ZFSet.mem_singleton.mp hp).symm ▸
        ZFSet.zfNat_zero ▸ natPairRel_zfNat_iff.mpr rfl),
      fun _ hk ↦ False.elim (ZFSet.notMem_empty _ (ZFSet.zfNat_zero ▸ hk))⟩
  exact exists_extend_validSeq hM hAfunc hne hs₀R hval₀

private lemma isClassDefinable_validSeqStep {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A : ZFSet.{u}} (hA : A ∈ M) :
    M.IsClassDefinable 1 fun xs ↦
      ∃ s ∈ M.realsOf, ∃ t ∈ M.realsOf, (xs 0).1 = ZFSet.pair s t ∧
        ((∃ n_z ∈ ZFSet.omega, isValidSeq.{u} A s n_z ∧ isValidSeq.{u} A t (insert n_z n_z)) ∨
          ((¬ ∃ n_z ∈ ZFSet.omega, isValidSeq.{u} A s n_z) ∧
            isValidSeq.{u} A t (ZFSet.zfNat.{u} 1))) := by
  let hval := isClassDefinable_isValidSeq hM hA
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hRc (n : ℕ) := isDefTerm_const (M := M) (n := n) ⟨M.realsOf, realsOf_mem hM⟩
  let memR (x : ZFSet.{u}) (hx : x ∈ M.realsOf) : M :=
    ⟨x, hM.isTransitiveClass.mem_of_mem (realsOf_mem hM) hx⟩
  let memω (x : ZFSet.{u}) (hx : x ∈ ZFSet.omega) : M :=
    ⟨x, hM.isRudimentaryClosed.mem_of_mem_omega hx⟩
  have hex_vs :=
    ((hval.comp₂ (v 4 2) (v 4 0)).and (hval.comp₂ (v 4 1) ((v 4 0).succ hM))).ex_omega hM
  have hex_vo := (hval.comp₂ (v 4 2) (v 4 0)).ex_omega hM
  have hbody := ((v 3 2).eq ((v 3 1).pair hM (v 3 0))).and
    (hex_vs.or (hex_vo.not.and (hval.comp₂ (v 3 0) (isDefTerm_zfNat hM 3 1))))
  refine IsClassDefinable.congr (fun xs ↦ ?_) ((hbody.ex_mem (hRc 2)).ex_mem (hRc 1))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun ⟨s, hsR, t, htR, hp, hbr⟩ ↦ ⟨memR s hsR, hsR, memR t htR, htR, hp,
      hbr.elim (fun ⟨n, hn, vs, vt⟩ ↦ Or.inl ⟨memω n hn, hn, vs, vt⟩)
        fun ⟨hn, vt⟩ ↦ Or.inr ⟨fun ⟨n, hn', vs⟩ ↦ hn ⟨n.1, hn', vs⟩, vt⟩⟩,
    fun ⟨s, hsR, t, htR, hp, hbr⟩ ↦ ⟨s.1, hsR, t.1, htR, hp,
      hbr.elim (fun ⟨n, hn, vs, vt⟩ ↦ Or.inl ⟨n.1, hn, vs, vt⟩)
        fun ⟨hn, vt⟩ ↦ Or.inr ⟨fun ⟨n, hn', vs⟩ ↦ hn ⟨memω n hn', hn', vs⟩, vt⟩⟩⟩

private lemma isClassDefinable_choiceSlice {M : ZFClass.{u}} (hM : M.IsZFModel)
    {f : ZFSet.{u}} (hfM : f ∈ M) :
    M.IsClassDefinable 1 fun xs ↦
      ∃ n_z ∈ ZFSet.omega, ∃ r ∈ M.realsOf, (xs 0).1 = ZFSet.pair n_z r ∧
        ∃ s ∈ M.realsOf, ZFSet.pair (insert n_z n_z) s ∈ f ∧
          ∀ m_z ∈ ZFSet.omega, m_z ∈ r ↔ ∃ q ∈ s, natPairRel.{u} (insert n_z n_z) m_z q := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω (n : ℕ) :=
    isDefTerm_const (M := M) (n := n) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  let hRc (n : ℕ) := isDefTerm_const (M := M) (n := n) ⟨M.realsOf, realsOf_mem hM⟩
  let memR (x : ZFSet.{u}) (hx : x ∈ M.realsOf) : M :=
    ⟨x, hM.isTransitiveClass.mem_of_mem (realsOf_mem hM) hx⟩
  let memω (x : ZFSet.{u}) (hx : x ∈ ZFSet.omega) : M :=
    ⟨x, hM.isRudimentaryClosed.mem_of_mem_omega hx⟩
  have hslice := ((v 5 0).mem (v 5 2)).iff
    (((isClassDefinable_natPair hM).comp₃ ((v 6 4).succ hM) (v 6 1) (v 6 0)).ex_mem (v 5 1))
  have hbody := ((v 3 2).eq ((v 3 1).pair hM (v 3 0))).and
    ((((isClassDefinable_pairMem_const hM.isTransitiveClass ⟨f, hfM⟩ 0 1).comp₂
      ((v 4 2).succ hM) (v 4 0)).and (hslice.all_mem (hω 4))).ex_mem (hRc 3))
  refine IsClassDefinable.congr (fun xs ↦ ?_) ((hbody.ex_mem (hRc 2)).ex_omega hM)
  simp only [natPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun ⟨n_z, hnω, r, hrR, hp, s, hsR, hsf, hr⟩ ↦
    ⟨memω n_z hnω, hnω, memR r hrR, hrR, hp, memR s hsR, hsR, hsf, fun m hm ↦ (hr m.1 hm).trans
      ⟨fun ⟨q, hqs, hq⟩ ↦ ⟨⟨q, hM.isTransitiveClass.mem_of_mem (memR s hsR).2 hqs⟩, hqs, hq⟩,
       fun ⟨q, hqs, hq⟩ ↦ ⟨q.1, hqs, hq⟩⟩⟩,
    fun ⟨n_z, hnω, r, hrR, hp, s, hsR, hsf, hr⟩ ↦
    ⟨n_z.1, hnω, r.1, hrR, hp, s.1, hsR, hsf, fun m hm ↦ (hr (memω m hm) hm).trans
      ⟨fun ⟨q, hqs, hq⟩ ↦ ⟨q.1, hqs, hq⟩,
       fun ⟨q, hqs, hq⟩ ↦ ⟨⟨q, hM.isTransitiveClass.mem_of_mem (memR s hsR).2 hqs⟩, hqs, hq⟩⟩⟩⟩

/-- Dependent Choices for Reals inside a transitive $\mathrm{ZF}$-model implies Countable Choice
for Reals. -/
theorem SatisfiesDependentChoicesReals.satisfiesCountableChoiceReals {M : ZFClass.{u}}
    (hM : M.IsZFModel) (hdcr : M.SatisfiesDependentChoicesReals) :
    M.SatisfiesCountableChoiceReals := by
  intro A hA hAfunc hne
  -- Step 1: Separate the total successor relation `R_set ∈ M` on valid partial choice codes.
  let R_set : ZFSet.{u} := (M.realsOf.prod M.realsOf).sep fun p ↦
    ∃ s ∈ M.realsOf, ∃ t ∈ M.realsOf, p = ZFSet.pair s t ∧
      ((∃ n_z ∈ ZFSet.omega, isValidSeq.{u} A s n_z ∧ isValidSeq.{u} A t (insert n_z n_z)) ∨
        ((¬ ∃ n_z ∈ ZFSet.omega, isValidSeq.{u} A s n_z) ∧
          isValidSeq.{u} A t (ZFSet.zfNat.{u} 1)))
  have hRM : R_set ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
    (hM.isRudimentaryClosed.prod_mem (realsOf_mem hM) (realsOf_mem hM))
    (isClassDefinable_validSeqStep hM hA)
  have htot : ∀ s ∈ M.realsOf, ∃ t ∈ M.realsOf, ZFSet.pair s t ∈ R_set := fun s hsR ↦ by
    by_cases hex : ∃ n : ℕ, isValidSeq.{u} A s (ZFSet.zfNat.{u} n)
    · obtain ⟨n, hn⟩ := hex
      obtain ⟨t, htR, htval⟩ := exists_extend_validSeq hM hAfunc hne hsR hn
      exact ⟨t, htR, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsR, htR⟩, s, hsR, t, htR, rfl,
        Or.inl ⟨ZFSet.zfNat n, ZFSet.zfNat_mem_omega n, hn, ZFSet.zfNat_succ n ▸ htval⟩⟩⟩
    · obtain ⟨t, htR, htval⟩ := exists_init_validSeq hM hAfunc hne
      exact ⟨t, htR, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsR, htR⟩, s, hsR, t, htR, rfl,
        Or.inr ⟨fun ⟨n_z, hnω, hval⟩ ↦ by
          obtain ⟨n, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
          exact hex ⟨n, hval⟩, htval⟩⟩⟩
  -- Step 2: Apply `DC(ℝ)^M` to obtain a sequence `(sSeq n)` with lengths `L + n` from `n = 1`.
  obtain ⟨f, hfM, hffunc, hfstep⟩ := hdcr R_set hRM ZFSet.sep_subset htot
  let sSeq (n : ℕ) : ZFSet.{u} := (hffunc.2 (ZFSet.zfNat.{u} n) (ZFSet.zfNat_mem_omega n)).choose
  have hsSeq_pair (n : ℕ) : ZFSet.pair (ZFSet.zfNat.{u} n) (sSeq n) ∈ f :=
    (hffunc.2 (ZFSet.zfNat.{u} n) (ZFSet.zfNat_mem_omega n)).choose_spec.1
  have hsSeq_pair_R (n : ℕ) : ZFSet.pair (sSeq n) (sSeq (n + 1)) ∈ R_set :=
    hfstep n _ _ (hsSeq_pair n) (hsSeq_pair (n + 1))
  obtain ⟨L, _, hLval⟩ : ∃ L : ℕ, 1 ≤ L ∧ isValidSeq.{u} A (sSeq 1) (ZFSet.zfNat.{u} L) := by
    obtain ⟨_, _, _, _, _, hp, hbr⟩ := ZFSet.mem_sep.mp (hsSeq_pair_R 0)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
    rcases hbr with ⟨n_z, hnω, _, ht⟩ | ⟨_, ht⟩
    · obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
      exact ⟨k + 1, Nat.succ_pos k, ZFSet.zfNat_succ k ▸ ht⟩
    · exact ⟨1, le_rfl, ht⟩
  have hs_val : ∀ n : ℕ, isValidSeq.{u} A (sSeq (n + 1)) (ZFSet.zfNat.{u} (L + n)) := fun n ↦ by
    induction n with
    | zero => simpa using hLval
    | succ n ih =>
      obtain ⟨_, _, _, _, _, hp, hbr⟩ := ZFSet.mem_sep.mp (hsSeq_pair_R (n + 1))
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
      rcases hbr with ⟨n_z, hnω, hs', ht'⟩ | ⟨hnot, _⟩
      · obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
        obtain rfl : m = L + n := isValidSeq_length_unique hs' ih
        rw [← ZFSet.zfNat_succ] at ht'; simpa [Nat.add_assoc] using ht'
      · exact False.elim (hnot ⟨ZFSet.zfNat (L + n), ZFSet.zfNat_mem_omega _, ih⟩)
  -- Step 3: Decode the `n`-th slice of `sSeq (n + 1)` into a graph `g ∈ M` by comprehension.
  let gP : ZFSet.{u} → Prop := fun p ↦
    ∃ n_z ∈ ZFSet.omega, ∃ r ∈ M.realsOf, p = ZFSet.pair n_z r ∧
      ∃ s ∈ M.realsOf, ZFSet.pair (insert n_z n_z) s ∈ f ∧
        ∀ m_z ∈ ZFSet.omega, m_z ∈ r ↔ ∃ q ∈ s, natPairRel.{u} (insert n_z n_z) m_z q
  let g : ZFSet.{u} := (ZFSet.omega.prod M.realsOf).sep gP
  have hgM : g ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
    (hM.isRudimentaryClosed.prod_mem hM.isRudimentaryClosed.omega_mem (realsOf_mem hM))
    (isClassDefinable_choiceSlice hM hfM)
  have hpair_g : ∀ n : ℕ, ∀ r : ZFSet.{u}, ZFSet.pair (ZFSet.zfNat.{u} n) r ∈ g ↔
      r ∈ M.realsOf ∧ ∀ m_z ∈ ZFSet.omega, m_z ∈ r ↔
        ∃ q ∈ sSeq (n + 1), natPairRel.{u} (ZFSet.zfNat.{u} (n + 1)) m_z q := fun n r ↦ by
    simp only [g, gP, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_inj]; constructor
    · rintro ⟨⟨_, hrR⟩, _, _, _, _, hp, s, _, hsf, hr⟩; obtain ⟨rfl, rfl⟩ := hp
      have hsEq : s = sSeq (n + 1) := (hffunc.2 _ (ZFSet.zfNat_mem_omega (n + 1))).unique
        (ZFSet.zfNat_succ n ▸ hsf) (hsSeq_pair (n + 1))
      exact ⟨hrR, fun m_z hmω ↦ (hr m_z hmω).trans (by rw [hsEq, ← ZFSet.zfNat_succ])⟩
    · rintro ⟨hrR, hr⟩
      have hsR := (ZFSet.pair_mem_prod.mp (hffunc.1 (hsSeq_pair (n + 1)))).2
      exact ⟨⟨ZFSet.zfNat_mem_omega n, hrR⟩, ZFSet.zfNat n, ZFSet.zfNat_mem_omega n, r, hrR,
        ⟨rfl, rfl⟩, sSeq (n + 1), hsR, ZFSet.zfNat_succ n ▸ hsSeq_pair (n + 1),
        fun m_z hmω ↦ (hr m_z hmω).trans (by rw [← ZFSet.zfNat_succ])⟩
  -- Step 4: Verify that `g` is a total function `ω → M.realsOf` selecting from each `A(n)`.
  have hex_slice : ∀ n : ℕ, ∃ r ∈ M.realsOf,
      (∀ B : ZFSet.{u}, ZFSet.pair (ZFSet.zfNat.{u} n) B ∈ A → r ∈ B) ∧
      (∀ m_z ∈ ZFSet.omega, m_z ∈ r ↔
        ∃ q ∈ sSeq (n + 1), natPairRel.{u} (ZFSet.zfNat.{u} (n + 1)) m_z q) := fun n ↦ by
    obtain ⟨B, hAB, hBuniq⟩ := hAfunc.2 (ZFSet.zfNat.{u} n) (ZFSet.zfNat_mem_omega n)
    obtain ⟨r, hrB, hr⟩ := (hs_val n).2.2.2.2 (ZFSet.zfNat.{u} n)
      (ZFSet.zfNat_mem_zfNat_iff.mpr (by omega)) B hAB
    have hrR := ZFSet.mem_powerset.mp (ZFSet.pair_mem_prod.mp (hAfunc.1 hAB)).2 hrB
    refine ⟨r, hrR, fun B' hAB' ↦ (hBuniq B' hAB').symm ▸ hrB, fun m_z hmω ↦ ?_⟩
    simpa [← ZFSet.zfNat_succ] using hr m_z hmω
  have hr_uniq {n : ℕ} {r₁ r₂ : ZFSet.{u}} (hr₁ : r₁ ∈ M.realsOf) (hr₂ : r₂ ∈ M.realsOf)
      (h₁ : ∀ m_z ∈ ZFSet.omega, m_z ∈ r₁ ↔
        ∃ q ∈ sSeq (n + 1), natPairRel.{u} (ZFSet.zfNat.{u} (n + 1)) m_z q)
      (h₂ : ∀ m_z ∈ ZFSet.omega, m_z ∈ r₂ ↔
        ∃ q ∈ sSeq (n + 1), natPairRel.{u} (ZFSet.zfNat.{u} (n + 1)) m_z q) : r₁ = r₂ :=
    ZFSet.ext fun m_z ↦
      ⟨fun hm ↦ (h₂ m_z ((mem_realsOf_iff.mp hr₁).1 hm)).mpr
        ((h₁ m_z ((mem_realsOf_iff.mp hr₁).1 hm)).mp hm),
       fun hm ↦ (h₁ m_z ((mem_realsOf_iff.mp hr₂).1 hm)).mpr
        ((h₂ m_z ((mem_realsOf_iff.mp hr₂).1 hm)).mp hm)⟩
  refine ⟨g, hgM, ⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩, fun n B r hAB hgr ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hz
    obtain ⟨r, hrR, _, hr⟩ := hex_slice n
    exact ⟨r, (hpair_g n r).mpr ⟨hrR, hr⟩, fun r' hr' ↦
      hr_uniq ((hpair_g n r').mp hr').1 hrR ((hpair_g n r').mp hr').2 hr⟩
  · obtain ⟨r₀, hr₀R, hr₀B, hr₀⟩ := hex_slice n
    obtain ⟨hrR, hr⟩ := (hpair_g n r).mp hgr
    exact hr_uniq hrR hr₀R hr hr₀ ▸ hr₀B B hAB

private lemma card_totCone_eq_continuum {d : TuringDegree} (hd : d.IsTotal) :
    #{e : TuringDegree // d ≤ e ∧ e.IsTotal} = Cardinal.continuum.{0} := by
  refine le_antisymm ?_ ?_
  · rw [← Cardinal.mk_set_nat]
    refine Cardinal.mk_le_of_injective (f := fun e : {e : TuringDegree // d ≤ e ∧ e.IsTotal} ↦
        (TuringDegree.isTotal_iff.mp e.2.2).choose) fun e₁ e₂ hEq ↦
      Subtype.ext ((TuringDegree.isTotal_iff.mp e₁.2.2).choose_spec.symm.trans
        ((congrArg TuringDegree.ofSet hEq).trans
          (TuringDegree.isTotal_iff.mp e₂.2.2).choose_spec))
  · by_contra! hlt
    let φ : Set ℕ → {e : TuringDegree // d ≤ e ∧ e.IsTotal} := fun A ↦
      ⟨d ⊔ TuringDegree.ofSet A, le_sup_left, hd.sup (TuringDegree.isTotal_ofSet A)⟩
    have hfib : ∀ e : {e : TuringDegree // d ≤ e ∧ e.IsTotal}, #(φ ⁻¹' {e}) ≤ Cardinal.aleph0 :=
      fun e ↦ Cardinal.le_aleph0_iff_set_countable.mpr <| (TuringDegree.countable_ofSet_le e.1).mono
        fun A (hA : φ A = e) ↦ le_sup_right.trans_eq (congrArg Subtype.val hA)
    have hle := Cardinal.mk_le_mk_mul_of_mk_preimage_le φ hfib
    rw [Cardinal.mk_set_nat] at hle
    exact hle.not_gt
      (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt Cardinal.aleph0_lt_continuum)

private lemma card_Iio_continuum_lt (ξ : Cardinal.continuum.{0}.ord.ToType) :
    #{η : Cardinal.continuum.{0}.ord.ToType // η < ξ} < Cardinal.continuum.{0} := by
  let e1 : {η : Cardinal.continuum.{0}.ord.ToType // η < ξ} ≃
      Set.Iio (Ordinal.ToType.mk.symm ξ).1 :=
    { toFun := fun η ↦ ⟨_, Ordinal.ToType.mk.symm.lt_iff_lt.mpr η.2⟩
      invFun := fun γ ↦
        ⟨Ordinal.ToType.mk ⟨γ.1, Set.mem_Iio.mpr (γ.2.trans (Ordinal.ToType.mk.symm ξ).2)⟩, by
          rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]; exact γ.2⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  rw [Cardinal.mk_congr (e1.trans Ordinal.ToType.mk.toEquiv),
    Cardinal.mk_toType, ← Cardinal.lt_ord]
  exact (Ordinal.ToType.mk.symm ξ).2

private lemma exists_total_cone_splitting :
    ∃ S : Set {d : TuringDegree // d.IsTotal},
      ∀ d : {d : TuringDegree // d.IsTotal},
        (∃ a : {d : TuringDegree // d.IsTotal}, d.1 ≤ a.1 ∧ a ∉ S) ∧
        (∃ b : {d : TuringDegree // d.IsTotal}, d.1 ≤ b.1 ∧ b ∈ S) := by
  classical
  -- Step 1: Enumerate all total Turing degrees in order type `continuum.ord`.
  let Tot := {d : TuringDegree // d.IsTotal}
  let T := Cardinal.continuum.{0}.ord.ToType
  have hT : #T = Cardinal.continuum.{0} := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hTot : #Tot = Cardinal.continuum.{0} :=
    (Cardinal.mk_congr ⟨fun d ↦ ⟨d.1, bot_le, d.2⟩, fun e ↦ ⟨e.1, e.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (card_totCone_eq_continuum TuringDegree.isTotal_bot)
  obtain ⟨e⟩ := Cardinal.eq.mp (hTot.trans hT.symm)
  -- Step 2: At each `ξ < 𝔠`, choose fresh `(a_ξ, b_ξ)` in the cone above `e.symm ξ`.
  have hstep_ex (ξ : T) (prev : ∀ η : T, η < ξ → Tot × Tot) :
      let prevSet : Set Tot :=
        Set.range (fun η : {η : T // η < ξ} ↦ (prev η.1 η.2).1) ∪
          Set.range (fun η : {η : T // η < ξ} ↦ (prev η.1 η.2).2)
      ∃ p : Tot × Tot,
        (e.symm ξ).1 ≤ p.1.1 ∧ p.1 ∉ prevSet ∧
        (e.symm ξ).1 ≤ p.2.1 ∧ p.2 ∉ insert p.1 prevSet := by
    intro prevSet
    have hι := card_Iio_continuum_lt ξ
    have hprev : #prevSet < Cardinal.continuum.{0} := (Cardinal.mk_union_le _ _).trans_lt <|
      (add_le_add Cardinal.mk_range_le Cardinal.mk_range_le).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hι hι)
    let cone : Set Tot := {x : Tot | (e.symm ξ).1 ≤ x.1}
    have hcone : #cone = Cardinal.continuum.{0} :=
      (Cardinal.mk_congr ⟨fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (card_totCone_eq_continuum (e.symm ξ).2)
    have hex_out {U : Set Tot} (hU : #U < Cardinal.continuum.{0}) : ∃ x ∈ cone, x ∉ U := by
      by_contra! hall; exact not_lt_of_ge (hcone ▸ Cardinal.mk_le_mk_of_subset hall) hU
    obtain ⟨a, ha_cone, ha_not⟩ := hex_out hprev
    have hins : #(insert a prevSet : Set Tot) < Cardinal.continuum.{0} := by
      rw [Set.insert_eq]
      exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (Cardinal.mk_singleton _ ▸ Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
        hprev)
    obtain ⟨b, hb_cone, hb_not⟩ := hex_out hins
    exact ⟨(a, b), ha_cone, ha_not, hb_cone, hb_not⟩
  -- Step 3: Transfinite recursion produces `S = {b_ξ}` meeting and avoiding every total cone.
  let pairs : T → Tot × Tot := WellFoundedLT.fix fun ξ prev ↦ (hstep_ex ξ prev).choose
  have hpairs_spec (ξ : T) :
      let prevSet : Set Tot :=
        Set.range (fun η : {η : T // η < ξ} ↦ (pairs η.1).1) ∪
          Set.range (fun η : {η : T // η < ξ} ↦ (pairs η.1).2)
      (e.symm ξ).1 ≤ (pairs ξ).1.1 ∧ (pairs ξ).1 ∉ prevSet ∧
      (e.symm ξ).1 ≤ (pairs ξ).2.1 ∧ (pairs ξ).2 ∉ insert (pairs ξ).1 prevSet := by
    dsimp only
    rw [show pairs ξ = (hstep_ex ξ fun η _ ↦ pairs η).choose from WellFoundedLT.fix_eq _ ξ]
    exact (hstep_ex ξ fun η _ ↦ pairs η).choose_spec
  have ha_not (ξ : T) : (pairs ξ).1 ∉ Set.range (fun ζ : T ↦ (pairs ζ).2) := by
    rintro ⟨ζ, hζ⟩; rcases lt_trichotomy ξ ζ with hlt | rfl | hgt
    · exact (hpairs_spec ζ).2.2.2 (Or.inr (Or.inl ⟨⟨ξ, hlt⟩, hζ.symm⟩))
    · exact (hpairs_spec ξ).2.2.2 (Or.inl hζ)
    · exact (hpairs_spec ξ).2.1 (Or.inr ⟨⟨ζ, hgt⟩, hζ⟩)
  exact ⟨Set.range (fun ζ : T ↦ (pairs ζ).2), fun d ↦
    ⟨⟨(pairs (e d)).1, by simpa using (hpairs_spec (e d)).1, ha_not (e d)⟩,
     ⟨(pairs (e d)).2, by simpa using (hpairs_spec (e d)).2.2.1, ⟨e d, rfl⟩⟩⟩⟩

/-- Negative witness under Choice: `(Set.univ : ZFClass.{u})` refutes Turing determinacy. -/
theorem not_satisfiesTuringDeterminacy_univ :
    ¬ SatisfiesTuringDeterminacy (Set.univ : ZFClass.{u}) := by
  classical
  intro hTD
  -- Step 1: Embed total Turing degrees injectively into `(Set.univ : ZFClass).turingDegreesOf`.
  let M : ZFClass.{u} := Set.univ
  let Tot := {d : TuringDegree // d.IsTotal}
  let rep (d : Tot) : Set ℕ := (TuringDegree.isTotal_iff.mp d.2).choose
  have hrep (d : Tot) : TuringDegree.ofSet (rep d) = d.1 :=
    (TuringDegree.isTotal_iff.mp d.2).choose_spec
  let toInternal (d : Tot) : ZFSet.{u} := M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} (rep d))
  have hto_reals (X : Set ℕ) : ZFSet.natSetToZFSet.{u} X ∈ M.realsOf :=
    mem_realsOf_iff.mpr ⟨ZFSet.natSetToZFSet_subset_omega X, trivial⟩
  have hto_deg {x : ZFSet.{u}} (hx : x ∈ M.realsOf) : M.turingDegreeOfIn x ∈ M.turingDegreesOf := by
    rw [turingDegreesOf_def, ZFSet.mem_sep, ZFSet.mem_sep, ZFSet.mem_powerset]
    exact ⟨⟨fun _ hy ↦ (mem_turingDegreeOfIn_iff.mp hy).1, trivial⟩, x, hx, rfl⟩
  have hto_inj : Function.Injective toInternal := fun d₁ d₂ hEq ↦ Subtype.ext <|
    (hrep d₁).symm.trans ((TuringDegree.ofSet_eq_ofSet_iff.mpr
      ((turingDegreeOfIn_natSetToZFSet_eq_iff (M := M) trivial trivial).mp hEq)).trans (hrep d₂))
  -- Step 2: Transport the cone-splitting set `S` into `M.turingDegreesOf` and contradict `hTD`.
  obtain ⟨S, hS⟩ := exists_total_cone_splitting
  let A : ZFSet.{u} := M.turingDegreesOf.sep fun z ↦ ∃ d ∈ S, z = toInternal d
  obtain ⟨d₀, hd₀, hd₀_cone⟩ := hTD A trivial ZFSet.sep_subset
  rw [turingDegreesOf_def, ZFSet.mem_sep] at hd₀
  obtain ⟨x, hxR, rfl⟩ := hd₀.2
  let dTot : Tot := ⟨TuringDegree.ofSet (ZFSet.zfSetToNatSet x), TuringDegree.isTotal_ofSet _⟩
  have hcone_mem : ∀ e : Tot, dTot.1 ≤ e.1 →
      toInternal e ∈ M.turingUpperCone (M.turingDegreeOfIn x) := fun e hle ↦ by
    rw [mem_turingUpperCone_iff, turingDegreeLe_iff]
    refine ⟨hto_deg hxR, hto_deg (hto_reals _), x, self_mem_turingDegreeOfIn hxR,
      ZFSet.natSetToZFSet.{u} (rep e), self_mem_turingDegreeOfIn (hto_reals _), ?_⟩
    rw [ZFSet.zfSetToNatSet_natSetToZFSet]
    exact TuringDegree.ofSet_le_ofSet_iff.mp ((hrep e).symm ▸ hle)
  obtain ⟨⟨a, ha_le, ha_not⟩, ⟨b, hb_le, hb_mem⟩⟩ := hS dTot
  rcases hd₀_cone with hsub | hdisj
  · obtain ⟨_, d', hd'S, hEq⟩ := ZFSet.mem_sep.mp (hsub (hcone_mem a ha_le))
    exact ha_not (hto_inj hEq ▸ hd'S)
  · exact (ZFSet.mem_sdiff.mp (hdisj (hcone_mem b hb_le))).2
      (ZFSet.mem_sep.mpr ⟨hto_deg (hto_reals _), b, hb_mem, rfl⟩)

end RealChoice

/-! ### 3. Martin's Theorem ($\mathrm{AD} \implies \mathrm{TD}$) -/

section MartinsTheorem

open Encodable

private lemma computableIn_of_turingReducible {O : ℕ →. ℕ} {g : ℕ → ℕ}
    (h : (g : ℕ →. ℕ) ≤ᵀ O) : ComputableIn {O} g :=
  TuringDegree.ofFun_le_ofPFun_iff.mp
    ((TuringDegree.ofFun_eq_ofPFun_coe g).symm ▸ TuringDegree.ofPFun_le_ofPFun_iff.mpr h)

private lemma turingReducible_of_computableIn {O : ℕ →. ℕ} {g : ℕ → ℕ}
    (h : ComputableIn {O} g) : (g : ℕ →. ℕ) ≤ᵀ O :=
  TuringDegree.ofPFun_le_ofPFun_iff.mp
    (TuringDegree.ofFun_eq_ofPFun_coe g ▸ TuringDegree.ofFun_le_ofPFun_iff.mpr h)

private lemma computableIn_cond {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}
    {c : α → Bool} {f g : α → β}
    (hc : ComputableIn O c) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a ↦ bif c a then f a else g a :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hc.pair (hf.pair hg))

private lemma primrec_evenMod2 : Primrec fun n : ℕ ↦ decide (n % 2 = 0) :=
  (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).decide

private lemma computableIn_of_parity_seqPrefix {O : ℕ →. ℕ} {z : ℕ → ℕ}
    {fe fo : ℕ × ℕ → ℕ} (hfe : ComputableIn {O} fe) (hfo : ComputableIn {O} fo)
    (hz : ∀ n : ℕ, z n = bif decide (n % 2 = 0) then
      fe (Encodable.encode (Descriptive.seqPrefix z n), n / 2) else
      fo (Encodable.encode (Descriptive.seqPrefix z n), n / 2)) :
    ComputableIn {O} z := by
  let step : ℕ → List ℕ → List ℕ := fun n l ↦
    let arg : ℕ × ℕ := (Encodable.encode l, n / 2)
    l ++ [bif decide (n % 2 = 0) then fe arg else fo arg]
  let prefSeq : ℕ → List ℕ := fun n ↦ Nat.rec ([] : List ℕ) step n
  have hpref_eq : ∀ n : ℕ, prefSeq n = Descriptive.seqPrefix z n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => change step n (prefSeq n) = _; rw [Descriptive.seqPrefix_succ, ih, hz n]
  have hdiv2 : ComputableIn {O} (fun n : ℕ ↦ n / 2) :=
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).computableIn
  have hstep_comp : ComputableIn₂ {O} (fun (_ : ℕ) (q : ℕ × List ℕ) ↦ step q.1 q.2) := by
    have hq1 : ComputableIn {O} (fun p : ℕ × ℕ × List ℕ ↦ p.2.1) :=
      ComputableIn.fst.comp ComputableIn.snd
    have hq2 : ComputableIn {O} (fun p : ℕ × ℕ × List ℕ ↦ p.2.2) :=
      ComputableIn.snd.comp ComputableIn.snd
    have harg := (Primrec.encode.computableIn.comp hq2).pair (hdiv2.comp hq1)
    exact Primrec.list_concat.computableIn.comp (hq2.pair
      (computableIn_cond (primrec_evenMod2.computableIn.comp hq1) (hfe.comp harg) (hfo.comp harg)))
  have hpref_comp : ComputableIn {O} prefSeq :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep_comp
  have harg_fin := (Primrec.encode.computableIn.comp hpref_comp).pair hdiv2
  refine RecursiveIn.of_eq (computableIn_cond primrec_evenMod2.computableIn
    (hfe.comp harg_fin) (hfo.comp harg_fin)) fun n ↦ ?_
  simp only [hz n, hpref_eq n]

private abbrev strategyOneCode (σ : Descriptive.PlayerOneStrategy ℕ) (n : ℕ) : ℕ :=
  if h : ((Denumerable.eqv (List ℕ)).symm n).length % 2 = 0 then
    σ ⟨_, Nat.even_iff.mpr h⟩ else 0

private abbrev strategyTwoCode (τ : Descriptive.PlayerTwoStrategy ℕ) (n : ℕ) : ℕ :=
  if h : ((Denumerable.eqv (List ℕ)).symm n).length % 2 = 1 then
    τ ⟨_, Nat.odd_iff.mpr h⟩ else 0

private lemma computableIn_playAgainstOne {O : ℕ →. ℕ} {σ : Descriptive.PlayerOneStrategy ℕ}
    {b : ℕ → ℕ} (hσ : ComputableIn {O} (strategyOneCode σ)) (hb : ComputableIn {O} b) :
    ComputableIn {O} (Descriptive.playAgainstOne σ b) := by
  refine computableIn_of_parity_seqPrefix (hσ.comp ComputableIn.fst) (hb.comp ComputableIn.snd)
    fun n ↦ ?_
  by_cases hn : n % 2 = 0
  · simp only [hn, decide_true, Bool.cond_true, strategyOneCode]
    rw [show n = 2 * (n / 2) by omega, Descriptive.playAgainstOne_two_mul]
    have hlen : (Descriptive.seqPrefix (Descriptive.playAgainstOne σ b)
        (2 * (n / 2))).length % 2 = 0 := by rw [Descriptive.length_seqPrefix]; omega
    have henc : (Denumerable.eqv (List ℕ)).symm (Encodable.encode (Descriptive.seqPrefix
        (Descriptive.playAgainstOne σ b) (2 * (n / 2)))) =
        Descriptive.seqPrefix (Descriptive.playAgainstOne σ b) (2 * (n / 2)) :=
      (Denumerable.eqv (List ℕ)).symm_apply_apply _
    split_ifs with h_if
    · exact (congrArg σ (Subtype.ext henc)).symm
    · rw [henc] at h_if; exact False.elim (h_if hlen)
  · simp only [hn, decide_false, Bool.cond_false]
    rw [show n = 2 * (n / 2) + 1 by omega, Descriptive.playAgainstOne_two_mul_add_one]
    congr 1; omega

private lemma computableIn_playAgainstTwo {O : ℕ →. ℕ} {τ : Descriptive.PlayerTwoStrategy ℕ}
    {a : ℕ → ℕ} (hτ : ComputableIn {O} (strategyTwoCode τ)) (ha : ComputableIn {O} a) :
    ComputableIn {O} (Descriptive.playAgainstTwo τ a) := by
  refine computableIn_of_parity_seqPrefix (ha.comp ComputableIn.snd) (hτ.comp ComputableIn.fst)
    fun n ↦ ?_
  by_cases hn : n % 2 = 0
  · simp only [hn, decide_true, Bool.cond_true]
    rw [show n = 2 * (n / 2) by omega, Descriptive.playAgainstTwo_two_mul]; congr 1; omega
  · simp only [hn, decide_false, Bool.cond_false, strategyTwoCode]
    rw [show n = 2 * (n / 2) + 1 by omega, Descriptive.playAgainstTwo_two_mul_add_one]
    have hlen : (Descriptive.seqPrefix (Descriptive.playAgainstTwo τ a)
        (2 * (n / 2) + 1)).length % 2 = 1 := by rw [Descriptive.length_seqPrefix]; omega
    have henc : (Denumerable.eqv (List ℕ)).symm (Encodable.encode (Descriptive.seqPrefix
        (Descriptive.playAgainstTwo τ a) (2 * (n / 2) + 1))) =
        Descriptive.seqPrefix (Descriptive.playAgainstTwo τ a) (2 * (n / 2) + 1) :=
      (Denumerable.eqv (List ℕ)).symm_apply_apply _
    split_ifs with h_if
    · exact (congrArg τ (Subtype.ext henc)).symm
    · rw [henc] at h_if; exact False.elim (h_if hlen)

private lemma baireRealToZFSet_mem_iff_natSetToZFSet_funGraph_mem {M : ZFClass.{u}}
    (hM : M.IsZFModel) (x : ℕ → ℕ) :
    ZFSet.baireRealToZFSet.{u} x ∈ M ↔ ZFSet.natSetToZFSet.{u} (Set.funGraph x) ∈ M := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let memω (k : ℕ) : M :=
    ⟨ZFSet.zfNat k, hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega k)⟩
  have hω := hM.isRudimentaryClosed.omega_mem
  constructor
  · intro hxM
    let P : ZFSet.{u} → Prop := fun p ↦
      ∃ a : M, a.1 ∈ ZFSet.omega ∧ ∃ b : M, b.1 ∈ ZFSet.omega ∧
        natPairRel.{u} a.1 b.1 p ∧ ZFSet.pair a.1 b.1 ∈ ZFSet.baireRealToZFSet.{u} x
    have hsep := IsClassDefinable.sep_mem (P := P) hM.isTransitiveClass hM.satisfiesComprehension hω
      (IsClassDefinable.congr (fun _ ↦ by
        simp only [P, natPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
        ((((isClassDefinable_natPair hM).comp₃ (v 3 1) (v 3 0) (v 3 2)).and
          (isClassDefinable_pairMem_const hM.isTransitiveClass ⟨_, hxM⟩ 1 0)).ex_omega hM
          |>.ex_omega hM))
    suffices hEq : ZFSet.omega.sep P = ZFSet.natSetToZFSet.{u} (Set.funGraph x) from hEq ▸ hsep
    ext p; simp only [ZFSet.mem_sep, ZFSet.mem_natSetToZFSet_iff, P]; constructor
    · rintro ⟨_, a, haω, b, hbω, hnp, hpair⟩
      obtain ⟨m, hm⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp haω
      obtain ⟨k, hk⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hbω
      rw [hm, hk] at hnp hpair; rw [natPairRel_zfNat_iff] at hnp
      obtain ⟨n, hn⟩ := ZFSet.mem_baireRealToZFSet_iff.mp hpair
      rw [← ZFSet.zfNat_eq_toZFSet n, ← ZFSet.zfNat_eq_toZFSet (x n), ZFSet.pair_inj,
        ZFSet.zfNat_inj, ZFSet.zfNat_inj] at hn
      rw [hn.1, hn.2] at hnp
      exact ⟨Nat.pair n (x n), (Set.pair_mem_funGraph x n (x n)).mpr rfl, hnp⟩
    · rintro ⟨p', hp', rfl⟩
      rw [Set.mem_funGraph] at hp'
      exact ⟨ZFSet.zfNat_mem_omega _, memω p'.unpair.1, ZFSet.zfNat_mem_omega _, memω p'.unpair.2,
        ZFSet.zfNat_mem_omega _, natPairRel_zfNat_iff.mpr (by rw [Nat.pair_unpair]),
        ZFSet.mem_baireRealToZFSet_iff.mpr ⟨p'.unpair.1, by
          dsimp only [memω]; rw [ZFSet.zfNat_eq_toZFSet, ZFSet.zfNat_eq_toZFSet, hp']⟩⟩
  · intro hgM
    let Q : ZFSet.{u} → Prop := fun p ↦
      ∃ a : M, a.1 ∈ ZFSet.omega ∧ ∃ b : M, b.1 ∈ ZFSet.omega ∧ p = ZFSet.pair a.1 b.1 ∧
        ∃ q : M, q.1 ∈ ZFSet.natSetToZFSet.{u} (Set.funGraph x) ∧ natPairRel.{u} a.1 b.1 q.1
    have hsep := IsClassDefinable.sep_mem (P := Q) hM.isTransitiveClass hM.satisfiesComprehension
      (hM.isRudimentaryClosed.prod_mem hω hω)
      (IsClassDefinable.congr (fun _ ↦ by
        simp only [Q, natPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
        ((((v 3 2).eq ((v 3 1).pair hM (v 3 0))).and
          (((isClassDefinable_natPair hM).comp₃ (v 4 2) (v 4 1) (v 4 0)).ex_mem
            (isDefTerm_const ⟨_, hgM⟩))).ex_omega hM |>.ex_omega hM))
    suffices hEq : (ZFSet.omega.prod ZFSet.omega).sep Q = ZFSet.baireRealToZFSet.{u} x from
      hEq ▸ hsep
    ext p; simp only [ZFSet.mem_sep, ZFSet.mem_baireRealToZFSet_iff, Q]; constructor
    · rintro ⟨_, a, haω, b, hbω, rfl, q, hqg, hnp⟩
      obtain ⟨m, hm⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp haω
      obtain ⟨k, hk⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hbω
      rw [hm, hk] at hnp ⊢; rw [natPairRel_zfNat_iff] at hnp
      rw [hnp, ZFSet.zfNat_mem_natSetToZFSet_iff, Set.pair_mem_funGraph] at hqg
      exact ⟨m, by rw [← ZFSet.zfNat_eq_toZFSet m, ← ZFSet.zfNat_eq_toZFSet (x m), hqg]⟩
    · rintro ⟨n, rfl⟩
      refine ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.zfNat_eq_toZFSet n ▸ ZFSet.zfNat_mem_omega n,
        ZFSet.zfNat_eq_toZFSet (x n) ▸ ZFSet.zfNat_mem_omega (x n)⟩, memω n,
        ZFSet.zfNat_mem_omega n, memω (x n), ZFSet.zfNat_mem_omega (x n),
        by dsimp only [memω]; rw [ZFSet.zfNat_eq_toZFSet, ZFSet.zfNat_eq_toZFSet],
        memω (Nat.pair n (x n)),
        ZFSet.zfNat_mem_natSetToZFSet_iff.mpr ((Set.pair_mem_funGraph x n (x n)).mpr rfl),
        natPairRel_zfNat_iff.mpr rfl⟩

private lemma baireRealToZFSet_mem_of_turingReducible {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x y : ℕ → ℕ} (hy : ZFSet.baireRealToZFSet.{u} y ∈ M) (hxy : (x : ℕ →. ℕ) ≤ᵀ (y : ℕ →. ℕ)) :
    ZFSet.baireRealToZFSet.{u} x ∈ M :=
  (baireRealToZFSet_mem_iff_natSetToZFSet_funGraph_mem hM x).mpr
    (natSetToZFSet_mem_of_turingReducible hM
      ((baireRealToZFSet_mem_iff_natSetToZFSet_funGraph_mem hM y).mp hy)
      ((Set.oracle_funGraph_turingReducible x).trans
        (hxy.trans (Set.turingReducible_oracle_funGraph y))))

private lemma sep_funs_omega_mem_eq_baireSetToZFSet {M : ZFClass.{u}} (hM : M.IsZFModel) :
    let S := ((ZFSet.omega.prod ZFSet.omega).powerset.sep (· ∈ M)).sep
      (ZFSet.IsFunc ZFSet.omega ZFSet.omega)
    S ∈ M ∧ S = ZFSet.baireSetToZFSet.{u} {x : ℕ → ℕ | ZFSet.baireRealToZFSet.{u} x ∈ M} := by
  classical
  intro S
  have hω := hM.isRudimentaryClosed.omega_mem
  have hSM : S ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
    (hM.satisfiesPowerset.powerset_sep_mem (hM.isRudimentaryClosed.prod_mem hω hω))
    ((isClassDefinable_isFunc hM.isTransitiveClass).comp₃
      (isDefTerm_const ⟨ZFSet.omega, hω⟩) (isDefTerm_const ⟨ZFSet.omega, hω⟩) (isDefTerm_var 0))
  refine ⟨hSM, ZFSet.ext fun z ↦ ?_⟩
  rw [ZFSet.mem_sep, ZFSet.mem_sep, ZFSet.mem_powerset, ZFSet.mem_baireSetToZFSet]
  constructor
  · rintro ⟨⟨hzsub, hzM⟩, hzfunc⟩
    have hex (n : ℕ) : ∃ m : ℕ, ZFSet.pair (ZFSet.zfNat.{u} n) (ZFSet.zfNat.{u} m) ∈ z := by
      obtain ⟨b, hpb, _⟩ := hzfunc.2 (ZFSet.zfNat n) (ZFSet.zfNat_mem_omega n)
      obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp (ZFSet.pair_mem_prod.mp (hzsub hpb)).2
      exact ⟨m, hpb⟩
    let x : ℕ → ℕ := fun n ↦ (hex n).choose
    have hx_eq : z = ZFSet.baireRealToZFSet.{u} x := ZFSet.ext fun p ↦ by
      rw [ZFSet.mem_baireRealToZFSet_iff]; constructor
      · intro hp
        obtain ⟨a, haω, b, hbω, rfl⟩ := ZFSet.mem_prod.mp (hzsub hp)
        obtain ⟨n, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp haω
        obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hbω
        have hm := ZFSet.zfNat_injective
          ((hzfunc.2 (ZFSet.zfNat n) (ZFSet.zfNat_mem_omega n)).unique hp (hex n).choose_spec)
        exact ⟨n, by rw [← ZFSet.zfNat_eq_toZFSet n, ← ZFSet.zfNat_eq_toZFSet (x n), hm]⟩
      · rintro ⟨n, rfl⟩
        rw [← ZFSet.zfNat_eq_toZFSet n, ← ZFSet.zfNat_eq_toZFSet (x n)]
        exact (hex n).choose_spec
    exact ⟨x, by change ZFSet.baireRealToZFSet x ∈ M; rw [← hx_eq]; exact hzM, hx_eq⟩
  · rintro ⟨x, hxM, rfl⟩
    have hfuns := ZFSet.mem_funs.mp (ZFSet.baireRealToZFSet_mem_funs_omega.{u} x)
    exact ⟨⟨hfuns.1, hxM⟩, hfuns⟩

/-- Under `SatisfiesRealDeterminacy`, every Baire real `ZFSet.baireRealToZFSet x` belongs to `M`. -/
theorem SatisfiesRealDeterminacy.forall_baireRealToZFSet_mem {M : ZFClass.{u}}
    (hM : M.IsZFModel) (had : M.SatisfiesRealDeterminacy) (x : ℕ → ℕ) :
    ZFSet.baireRealToZFSet.{u} x ∈ M := by
  -- Step 1: Apply `AD^M` to the internal set `A₀` of all Baire reals belonging to `M`.
  let A₀ : Set (ℕ → ℕ) := {y : ℕ → ℕ | ZFSet.baireRealToZFSet.{u} y ∈ M}
  obtain ⟨hSM, hSEq⟩ := sep_funs_omega_mem_eq_baireSetToZFSet hM
  rcases had A₀ (hSEq ▸ hSM) with ⟨σ, _, hσ⟩ | ⟨τ, hτM, hτ⟩
  -- Step 2: If Player I wins, playing against `x` produces `y ∈ A₀` computing `x` on odd indices.
  · let y := Descriptive.playAgainstOne σ x
    have hy_comp : ComputableIn {(y : ℕ →. ℕ)} y := RecursiveIn.oracle _ rfl
    have hxy : (x : ℕ →. ℕ) ≤ᵀ (y : ℕ →. ℕ) :=
      turingReducible_of_computableIn (RecursiveIn.of_eq
        (hy_comp.comp ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
          (Primrec.const 1)).computableIn))
        fun k ↦ by simp [y, Descriptive.playAgainstOne_two_mul_add_one])
    exact baireRealToZFSet_mem_of_turingReducible hM
      (hσ (Descriptive.followsOne_playAgainstOne σ x)) hxy
  -- Step 3: Player II cannot win, since playing `τ ∈ M` against `0` stays in `M` by Turing closure.
  · let z₀ : ℕ → ℕ := fun _ ↦ 0
    let y := Descriptive.playAgainstTwo τ z₀
    have hGτ := (baireRealToZFSet_mem_iff_natSetToZFSet_funGraph_mem hM (strategyTwoCode τ)).mp
      (by simpa [ZFSet.baireStrategyTwoToZFSet_def, strategyTwoCode] using hτM)
    have hy_mem : ZFSet.baireRealToZFSet.{u} y ∈ M :=
      (baireRealToZFSet_mem_iff_natSetToZFSet_funGraph_mem hM y).mpr
        (natSetToZFSet_mem_of_turingReducible hM hGτ ((Set.oracle_funGraph_turingReducible y).trans
          (turingReducible_of_computableIn (computableIn_playAgainstTwo
            (computableIn_of_turingReducible (Set.turingReducible_oracle_funGraph _))
            (ComputableIn.const 0)))))
    exact False.elim (hτ (Descriptive.followsTwo_playAgainstTwo τ z₀) hy_mem)

/-- Under `SatisfiesRealDeterminacy`, every encoded subset `ZFSet.natSetToZFSet A` belongs
to `M`. -/
theorem SatisfiesRealDeterminacy.forall_natSetToZFSet_mem {M : ZFClass.{u}}
    (hM : M.IsZFModel) (had : M.SatisfiesRealDeterminacy) (A : Set ℕ) :
    ZFSet.natSetToZFSet.{u} A ∈ M :=
  (natSetToZFSet_mem_iff_baireRealToZFSet_indicator_mem hM A).mpr
    (had.forall_baireRealToZFSet_mem hM (A.indicator 1))

/-- Under `SatisfiesRealDeterminacy`, `M.realsOf` coincides with the full powerset
`ZFSet.omega.powerset`. -/
theorem SatisfiesRealDeterminacy.realsOf_eq_omega_powerset {M : ZFClass.{u}}
    (hM : M.IsZFModel) (had : M.SatisfiesRealDeterminacy) :
    M.realsOf = ZFSet.omega.powerset := by
  ext z; rw [mem_realsOf_iff, ZFSet.mem_powerset]
  exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, ZFSet.natSetToZFSet_zfSetToNatSet hz ▸
    had.forall_natSetToZFSet_mem hM (ZFSet.zfSetToNatSet z)⟩⟩

/-- Under `SatisfiesRealDeterminacy`, the full set of Baire reals `ZFSet.baireSetToZFSet Set.univ`
belongs to `M`. -/
theorem SatisfiesRealDeterminacy.baireSetToZFSet_univ_mem {M : ZFClass.{u}}
    (hM : M.IsZFModel) (had : M.SatisfiesRealDeterminacy) :
    ZFSet.baireSetToZFSet.{u} Set.univ ∈ M := by
  obtain ⟨hSM, hSEq⟩ := sep_funs_omega_mem_eq_baireSetToZFSet hM
  rw [show {x : ℕ → ℕ | ZFSet.baireRealToZFSet.{u} x ∈ M} = Set.univ from
    Set.eq_univ_of_forall (had.forall_baireRealToZFSet_mem hM)] at hSEq
  exact hSEq ▸ hSM

/-- Under `SatisfiesRealDeterminacy`, every class-definable set of Baire reals has its `ZFSet` code
in `M`. -/
theorem SatisfiesRealDeterminacy.baireSetToZFSet_mem_of_isClassDefinable {M : ZFClass.{u}}
    (hM : M.IsZFModel) (had : M.SatisfiesRealDeterminacy) {B : Set (ℕ → ℕ)}
    (hdef : M.IsClassDefinable 1 fun xs ↦ ∃ x ∈ B, (xs 0).1 = ZFSet.baireRealToZFSet.{u} x) :
    ZFSet.baireSetToZFSet.{u} B ∈ M := by
  have hsep := IsClassDefinable.sep_mem (P := fun z ↦ ∃ x ∈ B, z = ZFSet.baireRealToZFSet.{u} x)
    hM.isTransitiveClass hM.satisfiesComprehension (had.baireSetToZFSet_univ_mem hM) hdef
  suffices hEq : (ZFSet.baireSetToZFSet.{u} Set.univ).sep
      (fun z ↦ ∃ x ∈ B, z = ZFSet.baireRealToZFSet.{u} x) = ZFSet.baireSetToZFSet.{u} B from
    hEq ▸ hsep
  ext z; simp only [ZFSet.mem_sep, ZFSet.mem_baireSetToZFSet]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨x, hx, hEq⟩ ↦ ⟨⟨x, trivial, hEq⟩, x, hx, hEq⟩⟩

private lemma indicator_nonzero_turingReducible {z : ℕ → ℕ} :
    ({n : ℕ | z n ≠ 0}.oracle : ℕ →. ℕ) ≤ᵀ (z : ℕ →. ℕ) := by
  have hstep : ComputableIn {(z : ℕ →. ℕ)} fun k : ℕ ↦ if z k = 0 then (0 : ℕ) else 1 :=
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
      (Primrec.const 1)).computableIn.comp (RecursiveIn.oracle _ rfl)
  have hred : ComputableIn {(z : ℕ →. ℕ)} ({n : ℕ | z n ≠ 0}.indicator (1 : ℕ → ℕ)) :=
    RecursiveIn.of_eq hstep fun n ↦ by
      simp only [Part.some_inj]; by_cases hn : z n = 0 <;> simp [Set.indicator, hn]
  have hfun := turingReducible_of_computableIn hred
  rwa [show (({n : ℕ | z n ≠ 0}.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) =
      {n : ℕ | z n ≠ 0}.oracle from funext fun n ↦ (Set.oracle_apply _ n).symm] at hfun

private lemma turingReducible_of_slice {X : Set ℕ} {z f : ℕ → ℕ} (hf : Computable f)
    (hz : ∀ k : ℕ, z (f k) = X.indicator 1 k) : X.oracle ≤ᵀ {n : ℕ | z n ≠ 0}.oracle :=
  ManyOneReducible.turingReducible_oracle ⟨f, hf, fun k ↦ by
    simp only [Set.mem_ofPred_eq, hz k]; by_cases hk : k ∈ X <;> simp [hk]⟩

private lemma zfNat_nonzero_iff_not_pair_empty {z : ℕ → ℕ} {n : ℕ} :
    z n ≠ 0 ↔ ¬ ZFSet.pair (ZFSet.zfNat.{u} n) ∅ ∈ ZFSet.baireRealToZFSet.{u} z := by
  rw [ZFSet.mem_baireRealToZFSet_iff]; constructor
  · rintro hne ⟨m, hm⟩
    rw [← ZFSet.zfNat_eq_toZFSet m, ← ZFSet.zfNat_eq_toZFSet (z m), ZFSet.pair_inj,
      ← ZFSet.zfNat_zero, ZFSet.zfNat_inj, ZFSet.zfNat_inj] at hm
    exact hne (hm.1 ▸ hm.2.symm)
  · intro hnot heq
    exact hnot ⟨n, by rw [← ZFSet.zfNat_eq_toZFSet n, ← ZFSet.zfNat_eq_toZFSet (z n),
      heq, ZFSet.zfNat_zero]⟩

private lemma turingDegreeOfIn_nonzero_eq_of_cone {M : ZFClass.{u}} (hM : M.IsZFModel)
    (had : M.SatisfiesRealDeterminacy) {g : ℕ → ℕ}
    (hgM : ZFSet.baireRealToZFSet.{u} g ∈ M) (zFn : (ℕ → ℕ) → (ℕ → ℕ))
    (hz_comp : ∀ {O : ℕ →. ℕ} {a : ℕ → ℕ}, ComputableIn {O} g → ComputableIn {O} a →
      ComputableIn {O} (zFn a))
    (hz_red : ∀ X : Set ℕ, X.oracle ≤ᵀ {n : ℕ | zFn (X.indicator 1) n ≠ 0}.oracle)
    {e : ZFSet.{u}}
    (he : e ∈ M.turingUpperCone (M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} (Set.funGraph g)))) :
    ∃ X : Set ℕ,
      M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} {n : ℕ | zFn (X.indicator 1) n ≠ 0}) = e := by
  have hGR : ZFSet.natSetToZFSet.{u} (Set.funGraph g) ∈ M.realsOf :=
    natSetToZFSet_mem_realsOf_iff.mpr
      ((baireRealToZFSet_mem_iff_natSetToZFSet_funGraph_mem hM g).mp hgM)
  have hle := mem_turingUpperCone_iff.mp he
  obtain ⟨x, hxR, rfl⟩ := (mem_turingDegreesOf_iff hM).mp (turingDegreeLe_iff.mp hle).2.1
  let X := ZFSet.zfSetToNatSet x
  have hx_eq : x = ZFSet.natSetToZFSet.{u} X :=
    (ZFSet.natSetToZFSet_zfSetToNatSet (mem_realsOf_iff.mp hxR).1).symm
  rw [turingDegreeLe_turingDegreeOfIn_iff hM hGR hxR, ZFSet.zfSetToNatSet_natSetToZFSet] at hle
  have hg_comp :=
    computableIn_of_turingReducible ((Set.turingReducible_oracle_funGraph g).trans hle)
  have hX_comp : ComputableIn {X.oracle} (X.indicator (1 : ℕ → ℕ)) :=
    RecursiveIn.of_eq (RecursiveIn.oracle X.oracle rfl) fun n ↦ Set.oracle_apply X n
  refine ⟨X, ?_⟩
  rw [hx_eq, turingDegreeOfIn_natSetToZFSet_eq_iff (had.forall_natSetToZFSet_mem hM _)
    (mem_realsOf_iff.mp (hx_eq ▸ hxR)).2]
  exact ⟨indicator_nonzero_turingReducible.trans
    (turingReducible_of_computableIn (hz_comp hg_comp hX_comp)), hz_red X⟩

private lemma isClassDefinable_turingDegreePayoff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (had : M.SatisfiesRealDeterminacy) {A : ZFSet.{u}} (hA : A ∈ M) :
    M.IsClassDefinable 1 fun xs ↦
      ∃ z ∈ {z : ℕ → ℕ | M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} {n : ℕ | z n ≠ 0}) ∈ A},
        (xs 0).1 = ZFSet.baireRealToZFSet.{u} z := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω (n : ℕ) :=
    isDefTerm_const (M := M) (n := n) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  have hchar := ((v 3 0).mem (v 3 1)).iff
    ((((v 3 0).pair hM (isDefTerm_empty hM 3)).mem (v 3 2)).not)
  have hdeg := ((isClassDefinable_turingDegreeOfIn hM).comp₂ (v 3 1) (v 3 0)).ex_mem
    (isDefTerm_const (M := M) (n := 2) ⟨A, hA⟩)
  have hraw := ((v 1 0).mem (isDefTerm_const (M := M) (n := 1)
      ⟨_, had.baireSetToZFSet_univ_mem hM⟩)).and
    ((hchar.all_mem (hω 2) |>.and hdeg).ex_mem (isDefTerm_const ⟨M.realsOf, realsOf_mem hM⟩))
  refine IsClassDefinable.congr (fun xs ↦ ?_) hraw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨z, hzB, hz_eq⟩
    let y := ZFSet.natSetToZFSet.{u} {n : ℕ | z n ≠ 0}
    have hyM : y ∈ M := had.forall_natSetToZFSet_mem hM _
    have hyR : y ∈ M.realsOf := natSetToZFSet_mem_realsOf_iff.mpr hyM
    refine ⟨hz_eq ▸ ZFSet.mem_baireSetToZFSet_iff.mpr trivial, ⟨y, hyM⟩, hyR, fun k hkω ↦ ?_,
      ⟨M.turingDegreeOfIn y, hM.isTransitiveClass.mem_of_mem hA hzB⟩, hzB, hyR, rfl⟩
    obtain ⟨n, hn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hkω
    rw [hn, ZFSet.zfNat_mem_natSetToZFSet_iff, Set.mem_ofPred_eq, hz_eq]
    exact zfNat_nonzero_iff_not_pair_empty
  · rintro ⟨hxU, y, hyR, hychar, d, hdA, _, hd_eq⟩
    obtain ⟨z, _, hz_eq⟩ := ZFSet.mem_baireSetToZFSet.mp hxU
    have hy_eq : y.1 = ZFSet.natSetToZFSet.{u} {n : ℕ | z n ≠ 0} := by
      rw [← ZFSet.natSetToZFSet_zfSetToNatSet (mem_realsOf_iff.mp hyR).1]
      congr 1; ext n
      have hiff := hychar ⟨ZFSet.zfNat n, hM.isRudimentaryClosed.mem_of_mem_omega
        (ZFSet.zfNat_mem_omega n)⟩ (ZFSet.zfNat_mem_omega n)
      rw [ZFSet.mem_zfSetToNatSet_iff, hiff, hz_eq]
      exact zfNat_nonzero_iff_not_pair_empty.symm
    exact ⟨z, by change M.turingDegreeOfIn _ ∈ A; rw [← hy_eq, ← hd_eq]; exact hdA, hz_eq⟩

/-- **Martin's Theorem ($\mathrm{AD} \implies \mathrm{TD}$)**: inside any transitive
$\mathrm{ZF}$-model `M`, relativized real determinacy implies internal Turing determinacy. -/
theorem SatisfiesRealDeterminacy.satisfiesTuringDeterminacy {M : ZFClass.{u}}
    (hM : M.IsZFModel) (had : M.SatisfiesRealDeterminacy) :
    M.SatisfiesTuringDeterminacy := by
  intro A hA _
  -- Step 1: Apply `AD^M` to the class-definable payoff set `B` of plays whose degree lies in `A`.
  let B : Set (ℕ → ℕ) :=
    {z : ℕ → ℕ | M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} {n : ℕ | z n ≠ 0}) ∈ A}
  rcases had B (had.baireSetToZFSet_mem_of_isClassDefinable hM
      (isClassDefinable_turingDegreePayoff hM had hA)) with ⟨σ, hσM, hσ⟩ | ⟨τ, hτM, hτ⟩
  -- Step 2a: A winning Player I strategy `σ ∈ M` places its upper cone inside `A`.
  · have hgM : ZFSet.baireRealToZFSet.{u} (strategyOneCode σ) ∈ M := by
      simpa [ZFSet.baireStrategyOneToZFSet_def, strategyOneCode] using hσM
    refine ⟨_, turingDegreeOfIn_mem_turingDegreesOf hM (natSetToZFSet_mem_realsOf_iff.mpr
      ((baireRealToZFSet_mem_iff_natSetToZFSet_funGraph_mem hM _).mp hgM)), Or.inl fun e he ↦ ?_⟩
    obtain ⟨X, hEq⟩ := turingDegreeOfIn_nonzero_eq_of_cone hM had hgM
      (Descriptive.playAgainstOne σ) (fun hg ha ↦ computableIn_playAgainstOne hg ha)
      (fun X ↦ turingReducible_of_slice
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
          (Primrec.const 1)).to_comp (Descriptive.playAgainstOne_two_mul_add_one σ _)) he
    exact hEq ▸ Set.mem_ofPred_eq.mp (hσ (Descriptive.followsOne_playAgainstOne σ (X.indicator 1)))
  -- Step 2b: A winning Player II strategy `τ ∈ M` places its upper cone outside `A`.
  · have hgM : ZFSet.baireRealToZFSet.{u} (strategyTwoCode τ) ∈ M := by
      simpa [ZFSet.baireStrategyTwoToZFSet_def, strategyTwoCode] using hτM
    refine ⟨_, turingDegreeOfIn_mem_turingDegreesOf hM (natSetToZFSet_mem_realsOf_iff.mpr
      ((baireRealToZFSet_mem_iff_natSetToZFSet_funGraph_mem hM _).mp hgM)), Or.inr fun e he ↦ ?_⟩
    obtain ⟨X, hEq⟩ := turingDegreeOfIn_nonzero_eq_of_cone hM had hgM
      (Descriptive.playAgainstTwo τ) (fun hg ha ↦ computableIn_playAgainstTwo hg ha)
      (fun X ↦ turingReducible_of_slice (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
        (Descriptive.playAgainstTwo_two_mul τ _)) he
    exact ZFSet.mem_sdiff.mpr ⟨(turingDegreeLe_iff.mp (mem_turingUpperCone_iff.mp he)).2.1,
      fun heA ↦ hτ (Descriptive.followsTwo_playAgainstTwo τ (X.indicator 1))
        (Set.mem_ofPred_eq.mpr (hEq.symm ▸ heA))⟩

end MartinsTheorem

end ZFClass
