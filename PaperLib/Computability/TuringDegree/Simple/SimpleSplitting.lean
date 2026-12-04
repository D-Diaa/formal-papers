/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Simple.EffectiveSimple
public import PaperLib.Computability.Simple.Hypersimple
public import TauCeti.Computability.Inseparable

import TauCeti.Computability.SacksSplitting.Basic
import TauCeti.Computability.Split

/-!
# The Reduction Principle, Sacks Splittings, and Density of Simple and Hypersimple Degrees

This module completes the theory of simple and hypersimple sets and their interaction with
computably enumerable decompositions and Turing degrees. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Dekker deficiency bridges, the Yates–Dekker theorem, and logical independence**:
   Connecting `TauCeti.dekkerDeficiency` (`PaperLib.Computability.Simple.Permitting`) with
   `Set.Hyperimmune` and `Set.Hypersimple` (`PaperLib.Computability.Simple.Hypersimple`) proves
   that `(dekkerDeficiency f)ᶜ` is hyperimmune and `dekkerDeficiency f` is hypersimple whenever `f`
   is an injective computable enumeration with noncomputable range
   (`TauCeti.hyperimmune_compl_dekkerDeficiency`, `TauCeti.hypersimple_dekkerDeficiency`). Combining
   this with injective enumerations of infinite c.e. sets yields the Yates–Dekker theorem that every
   noncomputable c.e. set is Turing equivalent to a hypersimple set
   (`Set.exists_hypersimple_turingEquivalent_of_rePred`,
   `Set.exists_hypersimple_toAntisymmetrization_eq_of_rePred`). Applying Yates–Dekker to Soare's low
   simple set `TauCeti.lowSimpleSet` produces a low hypersimple set
   (`Set.exists_hypersimple_and_low`, `Set.exists_hypersimple_low_degree_mem_Ioo`) and establishes
   the full logical independence of effective simplicity and hypersimplicity inside the class of
   simple sets (`Set.exists_hypersimple_and_not_effectivelySimple`,
   `Set.exists_effectivelySimple_and_not_hypersimple`) as well as of effective immunity and
   hyperimmunity inside the class of immune sets
   (`Set.exists_hyperimmune_and_not_effectivelyImmune`,
   `Set.exists_effectivelyImmune_and_not_hyperimmune`).
2. **Computably enumerable reduction, co-c.e. separation, and the disjointness obstruction**:
   Over any `Primcodable` type `α`, any two c.e. sets `U, V : Set α` admit disjoint c.e. subsets
   `U₀ ⊆ U` and `V₀ ⊆ V` with `U₀ ∪ V₀ = U ∪ V` (`Set.exists_disjoint_rePred_union_eq`,
   `REPred.exists_disjoint_iff_or`). Dually, any two disjoint co-c.e. sets are separated by a
   computable set (`Set.exists_computablePred_separating_of_rePred_compl`) and hence are never
   computably inseparable (`Set.not_computablyInseparable_of_rePred_compl`), contrasting with
   computable inseparability of c.e. diagonal fibers
   (`TauCeti.exists_computablyInseparable_rePred`). Meanwhile, any c.e. set disjoint from a simple
   set is finite (`Set.Simple.finite_of_disjoint_rePred`), so no disjoint decomposition into two
   infinite (or noncomputable) c.e. sets can have a simple half
   (`Set.not_simple_of_disjoint_infinite_rePred`,
   `Set.not_simple_of_disjoint_not_computablePred_rePred`).
3. **Sacks incomparable splittings, hypersimple diamonds, downward density, and low hypersimple
   pairs**:
   Applying Sacks's cone-avoidance splitting theorem (`TauCeti.SacksSplitting`) with `C := B`
   together with uniform split reductions (`TauCeti.Computability.Split`) splits every noncomputable
   c.e. set `B : Set ℕ` into disjoint noncomputable Turing-incomparable c.e. halves `B₀, B₁`
   strictly below `B` whose parity join `B₀.join B₁` is Turing equivalent to `B`
   (`Set.exists_disjoint_rePred_incomparable_split`). Combining Sacks splitting with Yates–Dekker
   and parity-join congruence (`Set.join_turingReducible_join`, `Set.join_turingEquivalent_join`,
   `Set.toAntisymmetrization_oracle_join`) yields a diamond of Turing-incomparable hypersimple sets
   `H₀, H₁` strictly below `B` whose parity join `H₀.join H₁` is simple and Turing equivalent to `B`
   (`Set.exists_incomparable_hypersimple_join_turingEquivalent`,
   `Set.exists_incomparable_hypersimple_sup_degree_eq`). In particular, every nonzero c.e. degree
   bounds a strictly smaller nonzero hypersimple c.e. degree
   (`Set.exists_hypersimple_strictly_between`), and specializing `B := TauCeti.lowSimpleSet`
   produces Turing-incomparable low hypersimple sets whose parity join is both simple and low
   (`Set.exists_incomparable_low_hypersimple`).

## Main results

- `Set.exists_hypersimple_turingEquivalent_of_rePred`,
  `Set.exists_hypersimple_toAntisymmetrization_eq_of_rePred`,
  `Set.exists_simple_turingEquivalent_of_rePred`: Yates–Dekker theorem that every noncomputable
  c.e. set is Turing equivalent to a hypersimple (hence simple) set.
- `Set.exists_hypersimple_and_low`, `Set.exists_hypersimple_low_degree_mem_Ioo`: existence of a low
  hypersimple set (with Turing degree strictly between `0` and `0'`).
- `Set.exists_hypersimple_and_not_effectivelySimple`,
  `Set.exists_effectivelySimple_and_not_hypersimple`,
  `Set.exists_hyperimmune_and_not_effectivelyImmune`,
  `Set.exists_effectivelyImmune_and_not_hyperimmune`: logical independence of effective simplicity
  and hypersimplicity (and of effective immunity and hyperimmunity).
- `REPred.exists_eq_some_and`: c.e. predicates pull back through computable `Option`-valued maps.
- `Set.exists_disjoint_rePred_union_eq`, `REPred.exists_disjoint_iff_or`: the computably enumerable
  reduction principle over arbitrary `Primcodable` types.
- `Set.exists_computablePred_separating_of_rePred_compl`,
  `Set.not_computablyInseparable_of_rePred_compl`: the co-c.e. computable separation principle and
  absence of computably inseparable co-c.e. pairs.
- `Set.Simple.finite_of_disjoint_rePred`, `Set.not_simple_of_disjoint_infinite_rePred`,
  `Set.not_simple_of_disjoint_not_computablePred_rePred`: disjointness obstruction preventing either
  half of a nontrivial disjoint c.e. splitting from being simple.
- `Set.join_turingReducible_join`, `Set.join_turingEquivalent_join`,
  `Set.toAntisymmetrization_oracle_join`: monotonicity, congruence, and `TuringDegree` supremum
  characterization of the parity join `Set.join`.
- `Set.exists_disjoint_rePred_incomparable_split`: Sacks incomparable c.e. splitting of any
  noncomputable c.e. set.
- `Set.exists_incomparable_hypersimple_join_turingEquivalent`,
  `Set.exists_incomparable_hypersimple_sup_degree_eq`: diamond of Turing-incomparable hypersimple
  sets strictly below any noncomputable c.e. set with simple parity join in the same degree.
- `Set.exists_hypersimple_strictly_between`: downward density of nonzero c.e. degrees via
  hypersimple witnesses (non-existence of minimal c.e. degrees).
- `Set.exists_incomparable_low_hypersimple`: existence of two Turing-incomparable low hypersimple
  sets whose parity join is simple and low.

## References

- J. C. E. Dekker, "A Theorem on Hypersimple Sets", *Proceedings of the American Mathematical
  Society* **5** (1954), 791–796, doi:10.1090/s0002-9939-1954-0063995-6.
- G. E. Sacks, "On the Degrees Less than 0'", *Annals of Mathematics* **77** (1963), no. 2,
  211–231, doi:10.2307/1970214.
- R. M. Smullyan, "Effectively Simple Sets", *Proceedings of the American Mathematical Society*
  **15** (1964), 893–895, doi:10.1090/s0002-9939-1964-0180485-7.
- C. E. M. Yates, "Three theorems on the degrees of recursively enumerable sets", *Duke
  Mathematical Journal* **32** (1965), 461–468, doi:10.1215/s0012-7094-65-03247-3.
- D. A. Martin, "Classes of Recursively Enumerable Sets and Degrees of Unsolvability",
  *Zeitschrift für Mathematische Logik und Grundlagen der Mathematik* **12** (1966), 295–310,
  doi:10.1002/malq.19660120125.
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7, MR882921.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  North-Holland, Amsterdam, 1989, ISBN 9780444872951, Zbl 0661.03029.
- S. B. Cooper, *Computability Theory*, Chapman & Hall/CRC, Boca Raton, FL, 2004,
  ISBN 1-58488-237-9, Zbl 1041.03001.

## Tags

computability, simple sets, hypersimple sets, Turing degrees, Sacks splitting, reduction principle
-/

public section

open Encodable

/-! ### Dekker deficiency bridges, Yates–Dekker theorem, and 2×2 independence -/

namespace Set

private lemma empty_lt_turingDegree_of_not_computable {A : Set ℕ}
    (hnc : ¬ComputablePred (· ∈ A)) :
    toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle <
      toAntisymmetrization TuringReducible A.oracle := by
  rw [lt_iff_le_not_ge, TauCeti.turingDegree_le_iff, TauCeti.turingDegree_le_iff]
  exact ⟨empty_turingReducible A.oracle, fun h ↦ hnc ((turingReducible_empty_iff A).mp h)⟩

/-- **Yates–Dekker theorem.** Every noncomputable c.e. set `C : Set ℕ` is Turing equivalent to a
hypersimple set `A : Set ℕ`. -/
theorem exists_hypersimple_turingEquivalent_of_rePred {C : Set ℕ} (hC : REPred (· ∈ C))
    (hnc : ¬ComputablePred (· ∈ C)) :
    ∃ A : Set ℕ, A.Hypersimple ∧ TuringEquivalent A.oracle C.oracle := by
  obtain ⟨f, hf, hinj, hrange⟩ :=
    (infinite_of_not_computablePred hnc).exists_injective_computable_range_eq hC
  have hnc_range : ¬ComputablePred (· ∈ Set.range f) := hrange ▸ hnc
  refine ⟨TauCeti.dekkerDeficiency f,
    TauCeti.hypersimple_dekkerDeficiency hf hinj hnc_range, ?_⟩
  rw [← hrange]
  exact TauCeti.turingEquivalent_dekkerDeficiency_range hf hinj

/-- **Dekker's theorem on c.e. Turing degrees.** Every noncomputable c.e. set `C : Set ℕ` is Turing
equivalent to a simple set `A` whose complement's principal function `Nat.nth (· ∈ Aᶜ)` is not
dominated by any computable function. -/
theorem exists_simple_turingEquivalent_of_rePred {C : Set ℕ} (hC : REPred (· ∈ C))
    (hnc : ¬ComputablePred (· ∈ C)) :
    ∃ A : Set ℕ, A.Simple ∧
      (∀ g : ℕ → ℕ, Computable g → ∃ k : ℕ, g k < Nat.nth (· ∈ Aᶜ) k) ∧
      TuringEquivalent A.oracle C.oracle := by
  obtain ⟨A, hA, heq⟩ := exists_hypersimple_turingEquivalent_of_rePred hC hnc
  exact ⟨A, hA.simple, (hyperimmune_iff.mp (hypersimple_iff.mp hA).2).2, heq⟩

/-- **Yates–Dekker theorem (`TuringDegree` form).** Every noncomputable c.e. set `C : Set ℕ` has the
same Turing degree in `TuringDegree` as some hypersimple set `A : Set ℕ`. -/
theorem exists_hypersimple_toAntisymmetrization_eq_of_rePred {C : Set ℕ}
    (hC : REPred (· ∈ C)) (hnc : ¬ComputablePred (· ∈ C)) :
    ∃ A : Set ℕ, A.Hypersimple ∧
      toAntisymmetrization TuringReducible A.oracle =
        toAntisymmetrization TuringReducible C.oracle := by
  obtain ⟨A, hA, heq⟩ := exists_hypersimple_turingEquivalent_of_rePred hC hnc
  exact ⟨A, hA, Quotient.sound heq⟩

/-- **Existence of a low hypersimple set.** Applying the Yates–Dekker theorem to Soare's low simple
set `TauCeti.lowSimpleSet` yields a set of natural numbers that is simultaneously hypersimple and
low. -/
theorem exists_hypersimple_and_low : ∃ A : Set ℕ, A.Hypersimple ∧ A.Low := by
  obtain ⟨A, hAhyp, hAeq⟩ := exists_hypersimple_turingEquivalent_of_rePred
    TauCeti.rePred_mem_lowSimpleSet TauCeti.simple_lowSimpleSet.not_computablePred
  exact ⟨A, hAhyp, (low_congr hAeq).mpr TauCeti.low_lowSimpleSet⟩

/-- There exists a low hypersimple set whose Turing degree lies strictly between the computable
degree `(∅ : Set ℕ).oracle` and the halting degree `(∅ : Set ℕ).jump.oracle`. -/
theorem exists_hypersimple_low_degree_mem_Ioo :
    ∃ A : Set ℕ, A.Hypersimple ∧ A.Low ∧
      toAntisymmetrization TuringReducible A.oracle ∈
        Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
          (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) := by
  obtain ⟨A, hAhyp, hAlow⟩ := exists_hypersimple_and_low
  exact ⟨A, hAhyp, hAlow,
    empty_lt_turingDegree_of_not_computable hAhyp.not_computablePred,
    hAlow.degree_lt_jump_empty⟩

/-- **Hypersimplicity does not imply effective simplicity.** Every low hypersimple set fails to be
effectively simple by Martin's completeness theorem. -/
theorem exists_hypersimple_and_not_effectivelySimple :
    ∃ A : Set ℕ, A.Hypersimple ∧ ¬A.EffectivelySimple := by
  obtain ⟨A, hAhyp, hAlow⟩ := exists_hypersimple_and_low
  exact ⟨A, hAhyp, hAlow.not_effectivelySimple⟩

/-- **Effective simplicity does not imply hypersimplicity.** Post's simple set
`TauCeti.postSimpleSet` is effectively simple yet not hypersimple. -/
theorem exists_effectivelySimple_and_not_hypersimple :
    ∃ A : Set ℕ, A.EffectivelySimple ∧ ¬A.Hypersimple :=
  ⟨TauCeti.postSimpleSet, TauCeti.effectivelySimple_postSimpleSet,
    TauCeti.not_hypersimple_postSimpleSet⟩

/-- **Hyperimmunity does not imply effective immunity.** The complement of any low hypersimple set
is hyperimmune yet not effectively immune. -/
theorem exists_hyperimmune_and_not_effectivelyImmune :
    ∃ X : Set ℕ, X.Hyperimmune ∧ ¬X.EffectivelyImmune := by
  obtain ⟨A, hAhyp, hnotEff⟩ := exists_hypersimple_and_not_effectivelySimple
  obtain ⟨hAre, hAcHyp⟩ := hypersimple_iff.mp hAhyp
  exact ⟨Aᶜ, hAcHyp, fun hAcEff ↦ hnotEff (effectivelySimple_iff.mpr ⟨hAre, hAcEff⟩)⟩

/-- **Effective immunity does not imply hyperimmunity.** The complement of Post's simple set is
effectively immune yet not hyperimmune. -/
theorem exists_effectivelyImmune_and_not_hyperimmune :
    ∃ X : Set ℕ, X.EffectivelyImmune ∧ ¬X.Hyperimmune :=
  ⟨TauCeti.postSimpleSetᶜ, TauCeti.effectivelyImmune_compl_postSimpleSet,
    TauCeti.not_hyperimmune_compl_postSimpleSet⟩

end Set

/-! ### Computably enumerable reduction, co-c.e. separation, and disjointness obstruction -/

namespace REPred

/-- Testing a computably enumerable predicate on the value of a computable optional function, when
that value is present, produces a computably enumerable predicate. -/
theorem exists_eq_some_and {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {q : β → Prop} (hf : Computable f) (hq : REPred q) :
    REPred fun a ↦ ∃ b, f a = some b ∧ q b := by
  refine (Partrec.bind hf.ofOption (Partrec.comp hq Computable.snd).to₂).dom_re.of_eq fun a ↦ ?_
  simp only [Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def,
    Part.mem_assert_iff, Part.mem_some_iff, exists_prop, and_true, exists_const]

end REPred

namespace Set

section ReductionAndSeparation

variable {α : Type*} [Primcodable α]

private lemma exists_disjoint_rePred_union_eq_nat {U V : Set ℕ}
    (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) :
    ∃ U₀ V₀ : Set ℕ, REPred (· ∈ U₀) ∧ REPred (· ∈ V₀) ∧
      U₀ ⊆ U ∧ V₀ ⊆ V ∧ Disjoint U₀ V₀ ∧ U₀ ∪ V₀ = U ∪ V := by
  classical
  obtain ⟨U_stage, -, -, hU_code, hU_lim⟩ :=
    TauCeti.Enumeration.rePred_iff_exists_stages.mp hU
  obtain ⟨V_stage, -, -, hV_code, hV_lim⟩ :=
    TauCeti.Enumeration.rePred_iff_exists_stages.mp hV
  rw [ofPred_mem_eq] at hU_lim hV_lim
  have hU_mem : ComputablePred fun p : ℕ × ℕ ↦ p.1 ∈ U_stage p.2 :=
    ((TauCeti.Enumeration.computablePred_mem_of_computable_equivBitIndices hU_code).decide.comp
      (Computable.snd.pair Computable.fst)).computablePred
  have hV_mem : ComputablePred fun p : ℕ × ℕ ↦ p.1 ∈ V_stage p.2 :=
    ((TauCeti.Enumeration.computablePred_mem_of_computable_equivBitIndices hV_code).decide.comp
      (Computable.snd.pair Computable.fst)).computablePred
  have hV_lt : ComputablePred fun p : ℕ × ℕ ↦ ∃ t < p.2, p.1 ∈ V_stage t :=
    ComputablePred.exists_lt (p := fun x t ↦ x ∈ V_stage t) hV_mem
  have hU_lt : ComputablePred fun p : ℕ × ℕ ↦ ∃ t < p.2, p.1 ∈ U_stage t :=
    ComputablePred.exists_lt (p := fun x t ↦ x ∈ U_stage t) hU_mem
  have hU_le : ComputablePred fun p : ℕ × ℕ ↦ ∃ t < p.2 + 1, p.1 ∈ U_stage t :=
    (hU_lt.decide.comp
      (Computable.fst.pair (Primrec.succ.to_comp.comp Computable.snd))).computablePred
  let U₀ : Set ℕ := {x | ∃ s, x ∈ U_stage s ∧ ¬∃ t < s, x ∈ V_stage t}
  let V₀ : Set ℕ := {x | ∃ s, x ∈ V_stage s ∧ ¬∃ t < s + 1, x ∈ U_stage t}
  have hU₀_re : REPred (· ∈ U₀) :=
    ComputablePred.rePred_exists
      (p := fun x s ↦ x ∈ U_stage s ∧ ¬∃ t < s, x ∈ V_stage t)
      (hU_mem.and hV_lt.not)
  have hV₀_re : REPred (· ∈ V₀) :=
    ComputablePred.rePred_exists
      (p := fun x s ↦ x ∈ V_stage s ∧ ¬∃ t < s + 1, x ∈ U_stage t)
      (hV_mem.and hU_le.not)
  have hU₀_sub : U₀ ⊆ U := fun x ⟨s, hxs, _⟩ ↦
    hU_lim ▸ TauCeti.Enumeration.mem_stageLimit.mpr ⟨s, hxs⟩
  have hV₀_sub : V₀ ⊆ V := fun x ⟨s, hxs, _⟩ ↦
    hV_lim ▸ TauCeti.Enumeration.mem_stageLimit.mpr ⟨s, hxs⟩
  have hdisj : Disjoint U₀ V₀ := by
    refine disjoint_left.mpr fun x ⟨s₁, hs₁, hnoV⟩ ⟨s₂, hs₂, hnoU⟩ ↦ ?_
    rcases lt_or_ge s₂ s₁ with hlt | hge
    · exact hnoV ⟨s₂, hlt, hs₂⟩
    · exact hnoU ⟨s₁, Nat.lt_succ_of_le hge, hs₁⟩
  refine ⟨U₀, V₀, hU₀_re, hV₀_re, hU₀_sub, hV₀_sub, hdisj,
    Subset.antisymm (union_subset_union hU₀_sub hV₀_sub) fun x hx ↦ ?_⟩
  have hex : ∃ s, x ∈ U_stage s ∨ x ∈ V_stage s := by
    rcases hx with hxU | hxV
    · obtain ⟨s, hs⟩ := TauCeti.Enumeration.mem_stageLimit.mp (hU_lim.symm ▸ hxU)
      exact ⟨s, Or.inl hs⟩
    · obtain ⟨s, hs⟩ := TauCeti.Enumeration.mem_stageLimit.mp (hV_lim.symm ▸ hxV)
      exact ⟨s, Or.inr hs⟩
  let s₀ := Nat.find hex
  have hs₀ : x ∈ U_stage s₀ ∨ x ∈ V_stage s₀ := Nat.find_spec hex
  by_cases hxU : x ∈ U_stage s₀
  · exact Or.inl ⟨s₀, hxU, fun ⟨t, ht, hxt⟩ ↦ Nat.find_min hex ht (Or.inr hxt)⟩
  · refine Or.inr ⟨s₀, hs₀.resolve_left hxU, fun ⟨t, ht, hxt⟩ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact Nat.find_min hex hlt (Or.inl hxt)
    · exact hxU hxt

/-- **Computably enumerable reduction principle.** Over any `Primcodable` type `α`, given two c.e.
sets `U, V : Set α`, there exist disjoint c.e. subsets `U₀ ⊆ U` and `V₀ ⊆ V` whose union equals
`U ∪ V`. -/
theorem exists_disjoint_rePred_union_eq {U V : Set α}
    (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) :
    ∃ U₀ V₀ : Set α, REPred (· ∈ U₀) ∧ REPred (· ∈ V₀) ∧
      U₀ ⊆ U ∧ V₀ ⊆ V ∧ Disjoint U₀ V₀ ∧ U₀ ∪ V₀ = U ∪ V := by
  let Unat : Set ℕ := {n | ∃ a : α, decode (α := α) n = some a ∧ a ∈ U}
  let Vnat : Set ℕ := {n | ∃ a : α, decode (α := α) n = some a ∧ a ∈ V}
  have hUnat : REPred (· ∈ Unat) := REPred.exists_eq_some_and Computable.decode hU
  have hVnat : REPred (· ∈ Vnat) := REPred.exists_eq_some_and Computable.decode hV
  obtain ⟨U₀nat, V₀nat, hU₀nat, hV₀nat, hU₀sub, hV₀sub, hdnat, hunat⟩ :=
    exists_disjoint_rePred_union_eq_nat hUnat hVnat
  let U₀ : Set α := encode ⁻¹' U₀nat
  let V₀ : Set α := encode ⁻¹' V₀nat
  have hU₀_re : REPred (· ∈ U₀) := Partrec.comp hU₀nat Computable.encode
  have hV₀_re : REPred (· ∈ V₀) := Partrec.comp hV₀nat Computable.encode
  have hU₀_sub : U₀ ⊆ U := by
    intro a ha
    obtain ⟨a', ha', ha'U⟩ := hU₀sub ha
    rw [encodek, Option.some_inj] at ha'
    exact ha' ▸ ha'U
  have hV₀_sub : V₀ ⊆ V := by
    intro a ha
    obtain ⟨a', ha', ha'V⟩ := hV₀sub ha
    rw [encodek, Option.some_inj] at ha'
    exact ha' ▸ ha'V
  refine ⟨U₀, V₀, hU₀_re, hV₀_re, hU₀_sub, hV₀_sub, hdnat.preimage encode,
    Subset.antisymm (union_subset_union hU₀_sub hV₀_sub) fun a ha ↦ ?_⟩
  have henc : encode a ∈ Unat ∪ Vnat :=
    ha.imp (fun haU ↦ ⟨a, encodek a, haU⟩) (fun haV ↦ ⟨a, encodek a, haV⟩)
  rw [← hunat] at henc
  exact henc

/-- **Co-c.e. separation principle.** Over any `Primcodable` type `α`, if `X, Y : Set α` are
disjoint and have c.e. complements `Xᶜ` and `Yᶜ`, then there exists a computable set `C : Set α`
containing `X` and disjoint from `Y`. -/
theorem exists_computablePred_separating_of_rePred_compl {X Y : Set α}
    (hX : REPred (· ∈ Xᶜ)) (hY : REPred (· ∈ Yᶜ)) (hd : Disjoint X Y) :
    ∃ C : Set α, ComputablePred (· ∈ C) ∧ X ⊆ C ∧ Disjoint C Y := by
  obtain ⟨U₀, V₀, hU₀, hV₀, hU₀_sub, hV₀_sub, hd₀, hunion⟩ :=
    exists_disjoint_rePred_union_eq hX hY
  have hcov : ∀ a : α, a ∈ U₀ ∨ a ∈ V₀ := by
    intro a
    have ha : a ∈ Xᶜ ∪ Yᶜ := by
      by_cases haX : a ∈ X
      · exact Or.inr (disjoint_left.mp hd haX)
      · exact Or.inl haX
    rwa [← hunion] at ha
  have hV₀_compl_re : REPred (fun a ↦ a ∉ V₀) :=
    hU₀.of_eq fun a ↦ ⟨fun haU haV ↦ disjoint_left.mp hd₀ haU haV,
      fun hnotV ↦ (hcov a).resolve_right hnotV⟩
  have hV₀_comp : ComputablePred (· ∈ V₀) :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨hV₀, hV₀_compl_re⟩
  refine ⟨V₀, hV₀_comp, fun a haX ↦ ?_, disjoint_left.mpr fun a haV₀ haY ↦ hV₀_sub haV₀ haY⟩
  exact (hcov a).resolve_left fun haU₀ ↦ hU₀_sub haU₀ haX

/-- No two sets with c.e. complements over a `Primcodable` type can be computably inseparable:
whenever they are disjoint, the co-c.e. separation principle separates them by a computable set
(contrasting with `TauCeti.exists_computablyInseparable_rePred` for c.e. sets). -/
theorem not_computablyInseparable_of_rePred_compl {X Y : Set α}
    (hX : REPred (· ∈ Xᶜ)) (hY : REPred (· ∈ Yᶜ)) :
    ¬X.ComputablyInseparable Y := by
  intro hins
  obtain ⟨C, hC, hXC, hdCY⟩ :=
    exists_computablePred_separating_of_rePred_compl hX hY hins.disjoint
  obtain ⟨z, hzC, hzY⟩ := hins.inter_nonempty C hC hXC
  exact disjoint_left.mp hdCY hzC hzY

/-- **Disjointness obstruction for simple sets.** Over any `Primcodable` type `α`, every c.e. set
`W : Set α` disjoint from a simple set `A : Set α` is finite. -/
theorem Simple.finite_of_disjoint_rePred {A W : Set α} (hA : A.Simple)
    (hW : REPred (· ∈ W)) (hd : Disjoint A W) : W.Finite := by
  by_contra hnotFin
  obtain ⟨x, hxW, hxA⟩ := hA.inter_nonempty hW (not_finite.mp hnotFin)
  exact disjoint_left.mp hd hxA hxW

/-- Over any `Primcodable` type `α`, if `B₀, B₁ : Set α` are disjoint infinite c.e. sets, then
neither `B₀` nor `B₁` is simple. -/
theorem not_simple_of_disjoint_infinite_rePred {B₀ B₁ : Set α} (hd : Disjoint B₀ B₁)
    (hB₀ : REPred (· ∈ B₀)) (hB₁ : REPred (· ∈ B₁))
    (hinf₀ : B₀.Infinite) (hinf₁ : B₁.Infinite) :
    ¬B₀.Simple ∧ ¬B₁.Simple :=
  ⟨fun h₀ ↦ hinf₁ (h₀.finite_of_disjoint_rePred hB₁ hd),
    fun h₁ ↦ hinf₀ (h₁.finite_of_disjoint_rePred hB₀ hd.symm)⟩

/-- Over any `Primcodable` type `α`, if `B₀, B₁ : Set α` are disjoint noncomputable c.e. sets, then
neither `B₀` nor `B₁` is simple. -/
theorem not_simple_of_disjoint_not_computablePred_rePred {B₀ B₁ : Set α} (hd : Disjoint B₀ B₁)
    (hB₀ : REPred (· ∈ B₀)) (hB₁ : REPred (· ∈ B₁))
    (hnc₀ : ¬ComputablePred (· ∈ B₀)) (hnc₁ : ¬ComputablePred (· ∈ B₁)) :
    ¬B₀.Simple ∧ ¬B₁.Simple :=
  not_simple_of_disjoint_infinite_rePred hd hB₀ hB₁
    (infinite_of_not_computablePred hnc₀) (infinite_of_not_computablePred hnc₁)

end ReductionAndSeparation

end Set

namespace REPred

/-- **Predicate form of the computably enumerable reduction principle.** Over any `Primcodable`
type `α`, any two c.e. predicates `p, q : α → Prop` refine to pointwise disjoint c.e. predicates
`p₀, q₀` with `p₀ a → p a`, `q₀ a → q a`, and `(p₀ a ∨ q₀ a) ↔ (p a ∨ q a)`. -/
theorem exists_disjoint_iff_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) :
    ∃ p₀ q₀ : α → Prop, REPred p₀ ∧ REPred q₀ ∧
      (∀ a, p₀ a → p a) ∧ (∀ a, q₀ a → q a) ∧
      (∀ a, ¬(p₀ a ∧ q₀ a)) ∧ (∀ a, (p₀ a ∨ q₀ a) ↔ (p a ∨ q a)) := by
  obtain ⟨U₀, V₀, hU₀, hV₀, hU₀_sub, hV₀_sub, hd, hunion⟩ :=
    Set.exists_disjoint_rePred_union_eq (U := {a | p a}) (V := {a | q a}) hp hq
  refine ⟨(· ∈ U₀), (· ∈ V₀), hU₀, hV₀, fun a ha ↦ hU₀_sub ha, fun a ha ↦ hV₀_sub ha,
    fun a ⟨haU, haV⟩ ↦ Set.disjoint_left.mp hd haU haV, fun a ↦ ?_⟩
  exact Set.ext_iff.mp hunion a

end REPred

/-! ### Parity-join congruence, Sacks incomparable splittings, and hypersimple density -/

namespace Set

/-- The parity join `Set.join` is monotone with respect to `TuringReducible` in both arguments. -/
theorem join_turingReducible_join {A₀ A₁ B₀ B₁ : Set ℕ}
    (h₀ : TuringReducible A₀.oracle B₀.oracle) (h₁ : TuringReducible A₁.oracle B₁.oracle) :
    TuringReducible (A₀.join A₁).oracle (B₀.join B₁).oracle :=
  join_turingReducible (h₀.trans turingReducible_join_left) (h₁.trans turingReducible_join_right)

/-- The parity join `Set.join` respects `TuringEquivalent` in both arguments. -/
theorem join_turingEquivalent_join {A₀ A₁ B₀ B₁ : Set ℕ}
    (h₀ : TuringEquivalent A₀.oracle B₀.oracle) (h₁ : TuringEquivalent A₁.oracle B₁.oracle) :
    TuringEquivalent (A₀.join A₁).oracle (B₀.join B₁).oracle :=
  ⟨join_turingReducible_join h₀.1 h₁.1, join_turingReducible_join h₀.2 h₁.2⟩

/-- In the join-semilattice `TuringDegree`, the Turing degree of the parity join `A.join B` equals
the supremum `⊔` of the Turing degrees of `A` and `B`. -/
theorem toAntisymmetrization_oracle_join (A B : Set ℕ) :
    toAntisymmetrization TuringReducible (A.join B).oracle =
      toAntisymmetrization TuringReducible A.oracle ⊔
        toAntisymmetrization TuringReducible B.oracle := by
  apply le_antisymm
  · rw [TuringDegree.toAntisymmetrization_sup_toAntisymmetrization, TauCeti.turingDegree_le_iff]
    exact join_turingReducible
      (TuringReducible.turingJoin_left A.oracle B.oracle)
      (TuringReducible.turingJoin_right A.oracle B.oracle)
  · exact sup_le
      (TauCeti.turingDegree_le_iff.mpr turingReducible_join_left)
      (TauCeti.turingDegree_le_iff.mpr turingReducible_join_right)

/-- **Sacks incomparable c.e. splitting theorem.** Every noncomputable c.e. set `B : Set ℕ` splits
as the disjoint union `B₀ ∪ B₁ = B` of two noncomputable, Turing-incomparable c.e. sets strictly
below `B` in Turing reducibility whose parity join `B₀.join B₁` is Turing equivalent to `B`. -/
theorem exists_disjoint_rePred_incomparable_split {B : Set ℕ} (hB : REPred (· ∈ B))
    (hnc : ¬ComputablePred (· ∈ B)) :
    ∃ B₀ B₁ : Set ℕ, REPred (· ∈ B₀) ∧ REPred (· ∈ B₁) ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = B ∧
      ¬ComputablePred (· ∈ B₀) ∧ ¬ComputablePred (· ∈ B₁) ∧
      ¬TuringReducible B₀.oracle B₁.oracle ∧ ¬TuringReducible B₁.oracle B₀.oracle ∧
      TuringReducible B₀.oracle B.oracle ∧ ¬TuringReducible B.oracle B₀.oracle ∧
      TuringReducible B₁.oracle B.oracle ∧ ¬TuringReducible B.oracle B₁.oracle ∧
      TuringEquivalent (B₀.join B₁).oracle B.oracle := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hd, hunion, hnBB₀, hnBB₁⟩ :=
    TauCeti.SacksSplitting.exists_split_not_turingReducible hB hB hnc
  have hB₀B : TuringReducible B₀.oracle B.oracle :=
    hunion ▸ hd.turingReducible_union_left hB₀ hB₁
  have hB₁B : TuringReducible B₁.oracle B.oracle :=
    hunion ▸ hd.turingReducible_union_right hB₀ hB₁
  have hjoinB : TuringEquivalent (B₀.join B₁).oracle B.oracle :=
    (hunion ▸ hd.turingEquivalent_union_join hB₀ hB₁).symm
  have hn₀₁ : ¬TuringReducible B₀.oracle B₁.oracle := fun h₀₁ ↦
    hnBB₁ (hjoinB.2.trans (join_turingReducible h₀₁ TuringReducible.rfl))
  have hn₁₀ : ¬TuringReducible B₁.oracle B₀.oracle := fun h₁₀ ↦
    hnBB₀ (hjoinB.2.trans (join_turingReducible TuringReducible.rfl h₁₀))
  have hnc₀ : ¬ComputablePred (· ∈ B₀) := fun hc₀ ↦
    hn₀₁ (((turingReducible_empty_iff B₀).mpr hc₀).trans (empty_turingReducible B₁.oracle))
  have hnc₁ : ¬ComputablePred (· ∈ B₁) := fun hc₁ ↦
    hn₁₀ (((turingReducible_empty_iff B₁).mpr hc₁).trans (empty_turingReducible B₀.oracle))
  exact ⟨B₀, B₁, hB₀, hB₁, hd, hunion, hnc₀, hnc₁, hn₀₁, hn₁₀,
    hB₀B, hnBB₀, hB₁B, hnBB₁, hjoinB⟩

/-- **Diamond of incomparable hypersimple sets with simple parity join.** For every noncomputable
c.e. set `B : Set ℕ`, there exist two Turing-incomparable hypersimple sets `H₀, H₁ : Set ℕ`
strictly below `B` in Turing reducibility whose parity join `H₀.join H₁` is simple and Turing
equivalent to `B`. -/
theorem exists_incomparable_hypersimple_join_turingEquivalent {B : Set ℕ}
    (hB : REPred (· ∈ B)) (hnc : ¬ComputablePred (· ∈ B)) :
    ∃ H₀ H₁ : Set ℕ, H₀.Hypersimple ∧ H₁.Hypersimple ∧
      ¬TuringReducible H₀.oracle H₁.oracle ∧ ¬TuringReducible H₁.oracle H₀.oracle ∧
      TuringReducible H₀.oracle B.oracle ∧ ¬TuringReducible B.oracle H₀.oracle ∧
      TuringReducible H₁.oracle B.oracle ∧ ¬TuringReducible B.oracle H₁.oracle ∧
      (H₀.join H₁).Simple ∧ TuringEquivalent (H₀.join H₁).oracle B.oracle := by
  obtain ⟨B₀, B₁, hB₀, hB₁, -, -, hnc₀, hnc₁, hn₀₁, hn₁₀, hB₀B, hnBB₀, hB₁B, hnBB₁, hjoinB⟩ :=
    exists_disjoint_rePred_incomparable_split hB hnc
  obtain ⟨H₀, hH₀, heq₀⟩ := exists_hypersimple_turingEquivalent_of_rePred hB₀ hnc₀
  obtain ⟨H₁, hH₁, heq₁⟩ := exists_hypersimple_turingEquivalent_of_rePred hB₁ hnc₁
  refine ⟨H₀, H₁, hH₀, hH₁,
    fun h ↦ hn₀₁ (heq₀.2.trans (h.trans heq₁.1)),
    fun h ↦ hn₁₀ (heq₁.2.trans (h.trans heq₀.1)),
    heq₀.1.trans hB₀B, fun h ↦ hnBB₀ (h.trans heq₀.1),
    heq₁.1.trans hB₁B, fun h ↦ hnBB₁ (h.trans heq₁.1),
    hH₀.simple.join hH₁.simple,
    TuringEquivalent.trans _ _ _ (join_turingEquivalent_join heq₀ heq₁) hjoinB⟩

/-- **Diamond of incomparable hypersimple degrees (`TuringDegree` semilattice form).** Every
noncomputable c.e. set `B : Set ℕ` has Turing degree equal to the supremum `⊔` of the incomparable
nonzero Turing degrees of two hypersimple sets `H₀, H₁` whose parity join `H₀.join H₁` is simple. -/
theorem exists_incomparable_hypersimple_sup_degree_eq {B : Set ℕ}
    (hB : REPred (· ∈ B)) (hnc : ¬ComputablePred (· ∈ B)) :
    ∃ H₀ H₁ : Set ℕ, H₀.Hypersimple ∧ H₁.Hypersimple ∧ (H₀.join H₁).Simple ∧
      ¬(toAntisymmetrization TuringReducible H₀.oracle ≤
          toAntisymmetrization TuringReducible H₁.oracle) ∧
      ¬(toAntisymmetrization TuringReducible H₁.oracle ≤
          toAntisymmetrization TuringReducible H₀.oracle) ∧
      toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle <
        toAntisymmetrization TuringReducible H₀.oracle ∧
      toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle <
        toAntisymmetrization TuringReducible H₁.oracle ∧
      toAntisymmetrization TuringReducible H₀.oracle ⊔
        toAntisymmetrization TuringReducible H₁.oracle =
          toAntisymmetrization TuringReducible B.oracle := by
  obtain ⟨H₀, H₁, hH₀, hH₁, hn₀₁, hn₁₀, -, -, -, -, hjoinSimp, hjoinEq⟩ :=
    exists_incomparable_hypersimple_join_turingEquivalent hB hnc
  refine ⟨H₀, H₁, hH₀, hH₁, hjoinSimp,
    mt TauCeti.turingDegree_le_iff.mp hn₀₁,
    mt TauCeti.turingDegree_le_iff.mp hn₁₀,
    empty_lt_turingDegree_of_not_computable hH₀.not_computablePred,
    empty_lt_turingDegree_of_not_computable hH₁.not_computablePred, ?_⟩
  rw [← toAntisymmetrization_oracle_join, toAntisymmetrization_eq]
  exact hjoinEq

/-- **Downward density of nonzero c.e. degrees (no minimal c.e. degrees).** For every noncomputable
c.e. set `B : Set ℕ`, there exists a hypersimple set `H : Set ℕ` whose Turing degree lies strictly
between the computable degree `(∅ : Set ℕ).oracle` and the degree of `B`. -/
theorem exists_hypersimple_strictly_between {B : Set ℕ} (hB : REPred (· ∈ B))
    (hnc : ¬ComputablePred (· ∈ B)) :
    ∃ H : Set ℕ, H.Hypersimple ∧
      toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle <
        toAntisymmetrization TuringReducible H.oracle ∧
      toAntisymmetrization TuringReducible H.oracle <
        toAntisymmetrization TuringReducible B.oracle := by
  obtain ⟨H₀, -, hH₀, -, -, -, hH₀B, hnBH₀, -, -, -, -⟩ :=
    exists_incomparable_hypersimple_join_turingEquivalent hB hnc
  refine ⟨H₀, hH₀, empty_lt_turingDegree_of_not_computable hH₀.not_computablePred, ?_⟩
  rw [lt_iff_le_not_ge, TauCeti.turingDegree_le_iff, TauCeti.turingDegree_le_iff]
  exact ⟨hH₀B, hnBH₀⟩

/-- **Existence of Turing-incomparable low hypersimple sets.** Specializing Sacks–Dekker diamond
splitting to Soare's low simple set `TauCeti.lowSimpleSet` yields two Turing-incomparable low
hypersimple sets `L₀, L₁ : Set ℕ` whose parity join `L₀.join L₁` is both simple and low. -/
theorem exists_incomparable_low_hypersimple :
    ∃ L₀ L₁ : Set ℕ, L₀.Hypersimple ∧ L₁.Hypersimple ∧ L₀.Low ∧ L₁.Low ∧
      ¬TuringReducible L₀.oracle L₁.oracle ∧ ¬TuringReducible L₁.oracle L₀.oracle ∧
      (L₀.join L₁).Simple ∧ (L₀.join L₁).Low := by
  obtain ⟨L₀, L₁, hL₀, hL₁, hn₀₁, hn₁₀, hL₀_le, -, hL₁_le, -, hjoinSimp, hjoinEq⟩ :=
    exists_incomparable_hypersimple_join_turingEquivalent
      TauCeti.rePred_mem_lowSimpleSet TauCeti.simple_lowSimpleSet.not_computablePred
  exact ⟨L₀, L₁, hL₀, hL₁,
    TauCeti.low_lowSimpleSet.of_turingReducible hL₀_le,
    TauCeti.low_lowSimpleSet.of_turingReducible hL₁_le,
    hn₀₁, hn₁₀, hjoinSimp, (low_congr hjoinEq).mpr TauCeti.low_lowSimpleSet⟩

end Set
