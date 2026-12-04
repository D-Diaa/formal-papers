module

public import PaperLib.Computability.Simple.MaximalSet
public import PaperLib.Computability.TuringDegree.Basic
public import TauCeti.Computability.FriedbergMuchnik.Construction
public import TauCeti.Computability.SacksSplitting.Routing
public import TauCeti.Computability.Inseparable
public import Mathlib.Computability.Language

import PaperLib.Computability.Simple.EffectiveSimple
import PaperLib.Computability.Simple.Hypersimple
import PaperLib.Computability.Simple.DenseSimple
import PaperLib.Computability.Simple.Permitting
import PaperLib.Computability.TuringDegree.CEDegree
import PaperLib.Computability.TuringDegree.Simple.SimpleSplitting
import PaperLib.Computability.Halting.Completeness
import TauCeti.Computability.FriedbergMuchnik.Basic
import TauCeti.Computability.SacksSplitting.Basic
import TauCeti.Computability.Simple.Basic
import TauCeti.Computability.Simple.Post
import TauCeti.Computability.Join
import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Split
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Enumeration.Stage
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.Primrec.Pairing
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.Priority.Injury.Basic
import TauCeti.Data.Nat.BitIndices
import TauCeti.Data.Set.Card
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Post Simple Sets, Hyperhypersimple Sets, Friedberg Maximal Sets, and Sacks Splitting Degrees

This module bridges simple sets, formal languages, disjoint weak arrays, hyperhypersimple sets,
maximal c.e. sets, Friedberg--Muchnik priority state machines, and Sacks priority splitting in the
Turing-degree upper semilattice, proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Post's simple set and simple formal languages**:
   Connects `TauCeti.postSimpleSet` with complement immunity, noncomputability, failure of
   hypersimplicity and maximality, Turing-completeness (`postSimpleSet_turingDegree_eq_halting`),
   and immunity and noncomputability of complements of simple formal languages over primitive
   codable alphabets.
2. **Disjoint weak arrays, hyperhypersimple sets, and Friedberg's 1958 maximal set theorem**:
   Defines `IsDisjointWeakArray` and `IsHyperhypersimple`, characterizes disjoint weak arrays via
   computable sequences of program codes, proves finite-modification invariance, establishes the
   Post lattice hierarchy `maximal ⇒ hyperhypersimple ⇒ hypersimple ⇒ simple ⇒ noncomputable`
   (together with dense simplicity), and constructs a maximal c.e. set via Friedberg's $e$-state
   marker construction (`exists_isCEMaximal`), yielding unconditional inhabitance of both
   `Set.IsCEMaximal` and `IsHyperhypersimple`.
3. **Maximal set inseparability and lattice complementation**:
   Establishes computable inseparability of simple and maximal sets from infinite complements of
   supersets, the sharp dichotomy for c.e. supersets of maximal and $A$-maximal sets, lattice
   complementation in the lattice of c.e. supersets modulo finite sets, and impossibility of
   splitting the complement of a maximal set by disjoint c.e. supersets.
4. **Friedberg--Muchnik state-machine invariants and degree translation**:
   Exposes initialization, disjointness, monotonicity, and monitored-side preservation invariants
   of `TauCeti.FriedbergMuchnik.State`, and translates the Friedberg--Muchnik incomparable c.e.
   pair into strict intermediate degrees between `⊥` and `TuringDegree.ofSet ∅.jump`.
5. **Sacks priority routing invariants and maximal-degree splitting**:
   Formalizes finite-step and iterated limit disjointness, monotonicity, and coverage invariants
   of `TauCeti.SacksSplitting.step` and `TauCeti.SacksSplitting.route`, and proves that every
   maximal c.e. set splits into two disjoint noncomputable, non-simple, non-maximal c.e. sets
   whose Turing degrees are strictly between `⊥` and `TuringDegree.ofSet M`, pairwise incomparable,
   and join to `TuringDegree.ofSet M`.
-/

public section

open Denumerable Function Set
open TauCeti TauCeti.Enumeration PaperLib.Computability

namespace Computability.OraclePriorityInterop

/-! ## Section 1: Post's Simple Set, Simple c.e. Languages, and Complement Immunity -/

/-- The complement of Post's simple set is immune. -/
theorem postSimpleSet_isImmune_complement : TauCeti.postSimpleSetᶜ.Immune :=
  TauCeti.simple_postSimpleSet.immune_compl

/-- Post's simple set is simple and noncomputable, yet neither hypersimple nor maximal. -/
theorem postSimpleSet_simple_noncomputable_notMaximal :
    TauCeti.postSimpleSet.Simple ∧ ¬ ComputablePred (· ∈ TauCeti.postSimpleSet) ∧
      ¬ TauCeti.postSimpleSet.Hypersimple ∧ ¬ TauCeti.postSimpleSet.IsCEMaximal :=
  ⟨TauCeti.simple_postSimpleSet, TauCeti.simple_postSimpleSet.not_computablePred,
    TauCeti.not_hypersimple_postSimpleSet, Set.not_isCEMaximal_postSimpleSet⟩

/-- Post's simple set has Turing degree equal to the halting degree `ofSet ∅.jump`. -/
theorem postSimpleSet_turingDegree_eq_halting :
    TuringDegree.ofSet TauCeti.postSimpleSet = TuringDegree.ofSet (∅ : Set ℕ).jump :=
  TuringDegree.ofSet_eq_ofSet_iff.mpr
    TauCeti.effectivelySimple_postSimpleSet.turingEquivalent_jump_empty

/-- Every simple subset of a primitive codable type has immune complement and is noncomputable. -/
theorem simple_compl_isImmune_and_noncomputable {α : Type*} [Primcodable α] {A : Set α}
    (hA : A.Simple) : Aᶜ.Immune ∧ ¬ ComputablePred (· ∈ A) :=
  ⟨hA.immune_compl, hA.not_computablePred⟩

/-- Every simple formal language over a primitive codable alphabet has immune complement. -/
theorem language_simple_compl_isImmune {α : Type*} [Primcodable α] {L : Language α}
    (hL : (L : Set (List α)).Simple) : (L : Set (List α))ᶜ.Immune := hL.immune_compl

/-- Every simple formal language over a primitive codable alphabet is noncomputable. -/
theorem language_simple_not_computablePred {α : Type*} [Primcodable α] {L : Language α}
    (hL : (L : Set (List α)).Simple) : ¬ ComputablePred (· ∈ (L : Set (List α))) :=
  hL.not_computablePred

/-! ## Section 2: Disjoint Weak Arrays, Hyperhypersimple Sets, and Friedberg's Maximal Set -/

/-- A sequence `F : ℕ → Set ℕ` is a **disjoint weak array** if its membership relation
`{(n, x) | x ∈ F n}` is c.e. and its members are pairwise disjoint, nonempty finite sets. -/
def IsDisjointWeakArray (F : ℕ → Set ℕ) : Prop :=
  REPred (fun p : ℕ × ℕ => p.2 ∈ F p.1) ∧ (∀ n, (F n).Finite) ∧
    (∀ n, (F n).Nonempty) ∧ Pairwise (Disjoint on F)

/-- Definitional unfolding of `IsDisjointWeakArray`. -/
theorem isDisjointWeakArray_def (F : ℕ → Set ℕ) :
    IsDisjointWeakArray F = (REPred (fun p : ℕ × ℕ => p.2 ∈ F p.1) ∧
      (∀ n, (F n).Finite) ∧ (∀ n, (F n).Nonempty) ∧ Pairwise (Disjoint on F)) := by rfl

/-- Characterization of `IsDisjointWeakArray`. -/
@[simp, grind =]
theorem isDisjointWeakArray_iff {F : ℕ → Set ℕ} :
    IsDisjointWeakArray F ↔ REPred (fun p : ℕ × ℕ => p.2 ∈ F p.1) ∧
      (∀ n, (F n).Finite) ∧ (∀ n, (F n).Nonempty) ∧ Pairwise (Disjoint on F) := Iff.rfl

/-- The uniform membership predicate of a disjoint weak array is c.e. -/
theorem IsDisjointWeakArray.rePred {F : ℕ → Set ℕ} (hF : IsDisjointWeakArray F) :
    REPred (fun p : ℕ × ℕ => p.2 ∈ F p.1) := hF.1

/-- Every component of a disjoint weak array is finite. -/
theorem IsDisjointWeakArray.finite {F : ℕ → Set ℕ} (hF : IsDisjointWeakArray F) (n : ℕ) :
    (F n).Finite := hF.2.1 n

/-- Every component of a disjoint weak array is nonempty. -/
theorem IsDisjointWeakArray.nonempty {F : ℕ → Set ℕ} (hF : IsDisjointWeakArray F) (n : ℕ) :
    (F n).Nonempty := hF.2.2.1 n

/-- Distinct components of a disjoint weak array are disjoint. -/
theorem IsDisjointWeakArray.pairwise_disjoint {F : ℕ → Set ℕ} (hF : IsDisjointWeakArray F) :
    Pairwise (Disjoint on F) := hF.2.2.2

/-- Reindexing a disjoint weak array along a computable injection yields a disjoint weak array. -/
theorem IsDisjointWeakArray.comp_injective {F : ℕ → Set ℕ} {g : ℕ → ℕ}
    (hF : IsDisjointWeakArray F) (hg : Computable g) (hinj : Function.Injective g) :
    IsDisjointWeakArray (F ∘ g) :=
  ⟨REPred.of_manyOneReducible ⟨fun p : ℕ × ℕ => (g p.1, p.2),
      Computable.pair (hg.comp Computable.fst) Computable.snd, fun _ => Iff.rfl⟩ hF.rePred,
    fun n => hF.finite (g n), fun n => hF.nonempty (g n),
    fun _ _ hij => hF.pairwise_disjoint (hinj.ne hij)⟩

/-- Every disjoint strong array of canonical finite-set bitmask codes induces a disjoint weak
array. -/
theorem IsDisjointWeakArray.of_isDisjointStrongArray {u : ℕ → ℕ}
    (hu : TauCeti.IsDisjointStrongArray u) :
    IsDisjointWeakArray (fun n => (Finset.equivBitIndices (u n) : Set ℕ)) := by
  rw [TauCeti.isDisjointStrongArray_iff] at hu
  rcases hu with ⟨hu_comp, hu_ne, hu_disj⟩
  exact ⟨REPred.of_manyOneReducible ⟨fun p : ℕ × ℕ => (u p.1, p.2),
      Computable.pair (hu_comp.comp Computable.fst) Computable.snd, fun _ => Iff.rfl⟩
      Primrec.mem_equivBitIndices.computablePred.to_re,
    fun n => (Finset.equivBitIndices (u n)).finite_toSet,
    fun n => Finset.coe_nonempty.mpr (hu_ne n),
    fun _ _ hij => Finset.disjoint_coe.mpr (hu_disj hij)⟩

/-- A sequence of sets is a disjoint weak array iff it is uniformly generated as domains of a
computable sequence of program codes and consists of pairwise disjoint, nonempty finite sets. -/
theorem isDisjointWeakArray_iff_exists_computable_code {F : ℕ → Set ℕ} :
    IsDisjointWeakArray F ↔
      (∃ f : ℕ → Nat.Partrec.Code, Computable f ∧ ∀ n, {x | ((f n).eval x).Dom} = F n) ∧
        (∀ n, (F n).Finite) ∧ (∀ n, (F n).Nonempty) ∧ Pairwise (Disjoint on F) := by
  constructor
  · rintro ⟨hre, hfin, hne, hdisj⟩
    refine ⟨?_, hfin, hne, hdisj⟩
    obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp
      (REPred.of_manyOneReducible ⟨Nat.unpair, Primrec.unpair.to_comp, fun _ => Iff.rfl⟩ hre)
    refine ⟨fun n => Nat.Partrec.Code.curry c n,
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp, fun n => ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, Nat.Partrec.Code.eval_curry]
    have hcx := hc (Nat.pair n x); simp only [Nat.unpair_pair] at hcx; exact hcx.symm
  · rintro ⟨⟨f, hf, hdom⟩, hfin, hne, hdisj⟩
    refine ⟨?_, hfin, hne, hdisj⟩
    have hpart : Partrec (fun p : ℕ × ℕ => (f p.1).eval p.2) :=
      Nat.Partrec.Code.eval_part.comp (hf.comp Computable.fst) Computable.snd
    convert hpart.dom_re using 1
    ext p; exact (Set.ext_iff.mp (hdom p.1) p.2).symm

/-- Non-vacuity witness: the singleton sequence `n ↦ {n}` is a disjoint weak array. -/
theorem isDisjointWeakArray_singleton_witness : IsDisjointWeakArray (fun n => ({n} : Set ℕ)) :=
  ⟨(Primrec.eq.comp Primrec.snd Primrec.fst).computablePred.to_re,
    fun _ => Set.finite_singleton _, fun n => Set.singleton_nonempty n,
    fun _ _ hij => Set.disjoint_singleton.mpr hij⟩

/-- Negative witness: the constant empty sequence is not a disjoint weak array. -/
theorem not_isDisjointWeakArray_const_empty : ¬ IsDisjointWeakArray (fun _ => (∅ : Set ℕ)) :=
  fun h => Set.not_nonempty_empty (h.nonempty 0)

/-- Negative witness: the constant universal sequence is not a disjoint weak array. -/
theorem not_isDisjointWeakArray_const_univ : ¬ IsDisjointWeakArray (fun _ => (Set.univ : Set ℕ)) :=
  fun h => Set.infinite_univ (h.finite 0)

/-- A set `A : Set ℕ` is **hyperhypersimple** if it is c.e., coinfinite, and contains at least one
component of every disjoint weak array. -/
def IsHyperhypersimple (A : Set ℕ) : Prop :=
  REPred (· ∈ A) ∧ Aᶜ.Infinite ∧ ∀ F : ℕ → Set ℕ, IsDisjointWeakArray F → ∃ n, F n ⊆ A

/-- Definitional unfolding of `IsHyperhypersimple`. -/
theorem isHyperhypersimple_def (A : Set ℕ) :
    IsHyperhypersimple A = (REPred (· ∈ A) ∧ Aᶜ.Infinite ∧
      ∀ F : ℕ → Set ℕ, IsDisjointWeakArray F → ∃ n, F n ⊆ A) := by rfl

/-- Characterization of `IsHyperhypersimple`. -/
@[simp, grind =]
theorem isHyperhypersimple_iff {A : Set ℕ} :
    IsHyperhypersimple A ↔ REPred (· ∈ A) ∧ Aᶜ.Infinite ∧
      ∀ F : ℕ → Set ℕ, IsDisjointWeakArray F → ∃ n, F n ⊆ A := Iff.rfl

/-- Every hyperhypersimple set is c.e. -/
theorem IsHyperhypersimple.rePred {A : Set ℕ} (hA : IsHyperhypersimple A) : REPred (· ∈ A) := hA.1

/-- Every hyperhypersimple set has infinite complement. -/
theorem IsHyperhypersimple.infinite_compl {A : Set ℕ} (hA : IsHyperhypersimple A) : Aᶜ.Infinite :=
  hA.2.1

/-- Every hyperhypersimple set contains some member of every disjoint weak array. -/
theorem IsHyperhypersimple.exists_subset {A : Set ℕ} (hA : IsHyperhypersimple A)
    {F : ℕ → Set ℕ} (hF : IsDisjointWeakArray F) : ∃ n, F n ⊆ A := hA.2.2 F hF

/-- Every hyperhypersimple set is hypersimple. -/
theorem IsHyperhypersimple.hypersimple {A : Set ℕ} (hA : IsHyperhypersimple A) : A.Hypersimple := by
  rw [Set.hypersimple_iff_forall_isDisjointStrongArray]
  exact ⟨hA.rePred, hA.infinite_compl,
    fun _ hu => hA.exists_subset (IsDisjointWeakArray.of_isDisjointStrongArray hu)⟩

/-- Every hyperhypersimple set is simple. -/
theorem IsHyperhypersimple.simple {A : Set ℕ} (hA : IsHyperhypersimple A) : A.Simple :=
  hA.hypersimple.simple

/-- Every hyperhypersimple set has immune complement. -/
theorem IsHyperhypersimple.immune_compl {A : Set ℕ} (hA : IsHyperhypersimple A) : Aᶜ.Immune :=
  hA.simple.immune_compl

/-- Every hyperhypersimple set is noncomputable. -/
theorem IsHyperhypersimple.not_computablePred {A : Set ℕ} (hA : IsHyperhypersimple A) :
    ¬ ComputablePred (· ∈ A) := hA.simple.not_computablePred

/-- Adding a finite set preserves hyperhypersimplicity. -/
theorem IsHyperhypersimple.union_finite {A B : Set ℕ} (hA : IsHyperhypersimple A)
    (hB : B.Finite) : IsHyperhypersimple (A ∪ B) :=
  ⟨Set.Finite.rePred_union hA.rePred hB, by rw [Set.compl_union]; exact hA.infinite_compl.sdiff hB,
    fun _ hF => let ⟨n, hn⟩ := hA.exists_subset hF; ⟨n, hn.trans Set.subset_union_left⟩⟩

/-- Removing a finite set preserves hyperhypersimplicity. -/
theorem IsHyperhypersimple.diff_finite {A B : Set ℕ} (hA : IsHyperhypersimple A)
    (hB : B.Finite) : IsHyperhypersimple (A \ B) := by
  classical
  refine ⟨Set.Finite.rePred_sdiff hA.rePred hB,
    hA.infinite_compl.mono (Set.compl_subset_compl.mpr Set.sdiff_subset), fun F hF => ?_⟩
  have hbad_fin : {n : ℕ | (F n ∩ B).Nonempty}.Finite := by
    let S : Set ℕ := {n : ℕ | (F n ∩ B).Nonempty}
    let pick : ℕ → ℕ := fun n => if h : (F n ∩ B).Nonempty then h.choose else 0
    have hpick : ∀ {i} (hi : i ∈ S), pick i = hi.choose := fun hi => by
      dsimp only [pick]
      split_ifs with h
      · rfl
      · exact absurd hi h
    have hinj : Set.InjOn pick S := fun i hi j hj heq => by
      have hch : hi.choose = hj.choose := (hpick hi).symm.trans (heq.trans (hpick hj))
      by_contra hij
      have hmem : hi.choose ∈ F j := hch.symm ▸ hj.choose_spec.1
      exact Set.disjoint_left.mp (hF.pairwise_disjoint hij) hi.choose_spec.1 hmem
    have hmaps : Set.MapsTo pick S B := fun i hi => by rw [hpick hi]; exact hi.choose_spec.2
    exact Set.Finite.of_injOn hmaps hinj hB
  obtain ⟨N, hN⟩ := hbad_fin.bddAbove
  have hshift : IsDisjointWeakArray (F ∘ fun n => n + (N + 1)) :=
    hF.comp_injective
      (Primrec.nat_add.comp Primrec.id (Primrec.const (N + 1))).to_comp
      (fun _ _ h => by omega)
  obtain ⟨k, hk⟩ := hA.exists_subset hshift
  refine ⟨k + (N + 1), fun x hx => ⟨hk hx, fun hxB => ?_⟩⟩
  have hle : k + (N + 1) ≤ N := hN ⟨x, hx, hxB⟩
  omega

/-- Hyperhypersimplicity is invariant under finite symmetric differences. -/
theorem isHyperhypersimple_congr_symmDiff_finite {A B : Set ℕ} (h : (symmDiff A B).Finite) :
    IsHyperhypersimple A ↔ IsHyperhypersimple B := by
  have hAB : (A \ B).Finite := h.subset Set.subset_union_left
  have hBA : (B \ A).Finite := h.subset Set.subset_union_right
  constructor <;> intro hS
  · have heq : (A ∪ (B \ A)) \ (A \ B) = B := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union]; tauto
    exact heq ▸ (hS.union_finite hBA).diff_finite hAB
  · have heq : (B ∪ (A \ B)) \ (B \ A) = A := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union]; tauto
    exact heq ▸ (hS.union_finite hAB).diff_finite hBA

/-- Every maximal c.e. set is hyperhypersimple. -/
theorem isCEMaximal_implies_isHyperhypersimple {M : Set ℕ} (hM : M.IsCEMaximal) :
    IsHyperhypersimple M := by
  refine ⟨hM.rePred, hM.infinite_compl, fun F hF => ?_⟩
  by_contra hnone
  push Not at hnone
  have hne_compl : ∀ n, (F n ∩ Mᶜ).Nonempty := fun n => Set.not_subset.mp (hnone n)
  let U : Set ℕ := ⋃ n, F (2 * n)
  have hU_re : REPred (· ∈ U) := by
    have hpair_re : REPred (fun p : ℕ × ℕ => p.2 ∈ F (2 * p.1)) :=
      REPred.of_manyOneReducible
        ⟨fun p : ℕ × ℕ => (2 * p.1, p.2),
          Computable.pair (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst).to_comp
            Computable.snd,
          fun _ => Iff.rfl⟩ hF.rePred
    obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp
      (REPred.of_manyOneReducible
        ⟨Nat.unpair, Primrec.unpair.to_comp, fun _ => Iff.rfl⟩ hpair_re)
    have hpair_fn : Primrec (fun p : ℕ × ℕ => Nat.pair p.2.unpair.1 p.1) :=
      (Primrec.encode.comp
        (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) Primrec.fst)).of_eq
        fun p => by simp [Encodable.encode_prod_val]
    have hprim_step : PrimrecPred (fun p : ℕ × ℕ =>
        Nat.pair p.2.unpair.1 p.1 ∈ c.domStage p.2.unpair.2) :=
      Nat.Partrec.Code.primrecRel_mem_domStage.comp
        (Primrec.pair (Primrec.const c) (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
        hpair_fn
    have hU_eq : (fun x => x ∈ U) =
        fun x => ∃ k : ℕ, Nat.pair k.unpair.1 x ∈ c.domStage k.unpair.2 := by
      ext x
      simp only [U, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hxn⟩
        have hcx := hc (Nat.pair n x)
        simp only [Nat.unpair_pair] at hcx
        obtain ⟨s, hs⟩ := Nat.Partrec.Code.exists_mem_domStage_iff.mpr (hcx.mp hxn)
        exact ⟨Nat.pair n s, by simpa only [Nat.unpair_pair] using hs⟩
      · rintro ⟨k, hk⟩
        have hdom := Nat.Partrec.Code.exists_mem_domStage_iff.mp ⟨k.unpair.2, hk⟩
        have hmem := (hc (Nat.pair k.unpair.1 x)).mpr hdom
        simp only [Nat.unpair_pair] at hmem
        exact ⟨k.unpair.1, hmem⟩
    rw [hU_eq]
    exact ComputablePred.rePred_exists hprim_step.computablePred
  let W : Set ℕ := M ∪ U
  have hWM_inf : (W \ M).Infinite := by
    let f : ℕ → ℕ := fun n => (hne_compl (2 * n)).choose
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne_ij
      have hdisj := hF.pairwise_disjoint (show 2 * i ≠ 2 * j by omega)
      have h1 : f i ∈ F (2 * i) := (hne_compl (2 * i)).choose_spec.1
      have h2 : f i ∈ F (2 * j) := by rw [hij]; exact (hne_compl (2 * j)).choose_spec.1
      exact Set.disjoint_left.mp hdisj h1 h2
    exact (Set.infinite_range_of_injective hf_inj).mono (by
      rintro _ ⟨n, rfl⟩
      exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨n, (hne_compl (2 * n)).choose_spec.1⟩),
        (hne_compl (2 * n)).choose_spec.2⟩)
  have hWc_inf : Wᶜ.Infinite := by
    let g : ℕ → ℕ := fun n => (hne_compl (2 * n + 1)).choose
    have hg_inj : Function.Injective g := by
      intro i j hij
      by_contra hne_ij
      have hdisj := hF.pairwise_disjoint (show 2 * i + 1 ≠ 2 * j + 1 by omega)
      have h1 : g i ∈ F (2 * i + 1) := (hne_compl (2 * i + 1)).choose_spec.1
      have h2 : g i ∈ F (2 * j + 1) := by rw [hij]; exact (hne_compl (2 * j + 1)).choose_spec.1
      exact Set.disjoint_left.mp hdisj h1 h2
    exact (Set.infinite_range_of_injective hg_inj).mono (by
      rintro _ ⟨n, rfl⟩ hmem
      rcases hmem with hMmem | hUmem
      · exact (hne_compl (2 * n + 1)).choose_spec.2 hMmem
      · rcases Set.mem_iUnion.mp hUmem with ⟨m, hm⟩
        exact Set.disjoint_left.mp (hF.pairwise_disjoint (show 2 * m ≠ 2 * n + 1 by omega))
          hm (hne_compl (2 * n + 1)).choose_spec.1)
  rcases hM.finite_sdiff_or_finite_compl (REPred.or hM.rePred hU_re) Set.subset_union_left with
    hfin | hfin
  · exact hWM_inf hfin
  · exact hWc_inf hfin

/-- Every maximal c.e. set is simple, coinfinite, and noncomputable. -/
theorem isCEMaximal_implies_isSimple_coinfinite {M : Set ℕ} (hM : M.IsCEMaximal) :
    M.Simple ∧ Mᶜ.Infinite ∧ ¬ ComputablePred (· ∈ M) :=
  ⟨hM.simple, hM.infinite_compl, hM.not_computablePred⟩

/-- Full Post lattice hierarchy chain from maximality down to noncomputability. -/
theorem postHierarchy_chain_of_isCEMaximal {M : Set ℕ} (hM : M.IsCEMaximal) :
    IsHyperhypersimple M ∧ M.IsDenseSimple ∧ M.Hypersimple ∧ M.Simple ∧
      ¬ ComputablePred (· ∈ M) :=
  ⟨isCEMaximal_implies_isHyperhypersimple hM,
    hM.isDenseSimple, hM.hypersimple, hM.simple, hM.not_computablePred⟩

/-- Post's simple set is not hyperhypersimple. -/
theorem not_isHyperhypersimple_postSimpleSet : ¬ IsHyperhypersimple TauCeti.postSimpleSet :=
  fun h => TauCeti.not_hypersimple_postSimpleSet h.hypersimple

/-- The empty set is not hyperhypersimple. -/
theorem not_isHyperhypersimple_empty : ¬ IsHyperhypersimple (∅ : Set ℕ) :=
  fun h => h.not_computablePred (Set.Finite.computablePred_mem Set.finite_empty)

/-- The universal set `Set.univ` is not hyperhypersimple. -/
theorem not_isHyperhypersimple_univ : ¬ IsHyperhypersimple (Set.univ : Set ℕ) := fun h => by
  have hinf := h.infinite_compl
  simp only [Set.compl_univ] at hinf
  exact hinf Set.finite_empty

/-- Strict separation: there exists a simple set that is not hyperhypersimple. -/
theorem exists_simple_and_not_isHyperhypersimple :
    ∃ A : Set ℕ, A.Simple ∧ ¬ IsHyperhypersimple A :=
  ⟨TauCeti.postSimpleSet, TauCeti.simple_postSimpleSet, not_isHyperhypersimple_postSimpleSet⟩

/-! ### Friedberg's 1958 $e$-State Construction of a Maximal c.e. Set -/

private def friedbergEState : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | e + 1, s, x =>
    2 * friedbergEState e s x +
      if x ∈ (Denumerable.ofNat Nat.Partrec.Code e).domStage s then 1 else 0

private theorem friedbergEState_lt (e s x : ℕ) : friedbergEState e s x < 2 ^ e := by
  induction e with
  | zero => simp [friedbergEState]
  | succ e ih => simp only [friedbergEState, pow_succ]; split_ifs <;> omega

private theorem friedbergEState_mono_stage (e x : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    friedbergEState e s₁ x ≤ friedbergEState e s₂ x := by
  induction e with
  | zero => simp [friedbergEState]
  | succ e ih =>
    simp only [friedbergEState]
    have hsub := Nat.Partrec.Code.monotone_domStage (Denumerable.ofNat Nat.Partrec.Code e) hs
    split_ifs with h1 h2 <;> [omega; exact absurd (hsub h1) h2; omega; omega]

private theorem friedbergEState_lt_of_prefix {e₁ e₂ s₁ s₂ x y : ℕ} (hle : e₁ ≤ e₂)
    (hlt : friedbergEState e₁ s₁ x < friedbergEState e₁ s₂ y) :
    friedbergEState e₂ s₁ x < friedbergEState e₂ s₂ y := by
  induction hle with
  | refl => exact hlt
  | step _ ih => simp only [friedbergEState]; split_ifs <;> omega

private theorem friedbergEState_mod_two (e s x : ℕ) :
    friedbergEState (e + 1) s x % 2 =
      if x ∈ (Denumerable.ofNat Nat.Partrec.Code e).domStage s then 1 else 0 := by
  simp only [friedbergEState]; split_ifs <;> omega

private theorem primrec_friedbergEState :
    Primrec (fun p : (ℕ × ℕ) × ℕ => friedbergEState p.1.1 p.1.2 p.2) := by
  have hbit : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      if q.1.2 ∈ (Denumerable.ofNat Nat.Partrec.Code q.2.1).domStage q.1.1.2 then 1 else 0) :=
    Primrec.ite
      (Nat.Partrec.Code.primrecRel_mem_domStage_ofNat.comp
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.const 1) (Primrec.const 0)
  have hstep : Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (q : ℕ × ℕ) =>
      2 * q.2 +
        if p.2 ∈ (Denumerable.ofNat Nat.Partrec.Code q.1).domStage p.1.2 then 1 else 0) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) hbit
  refine (Primrec.nat_rec' (Primrec.fst.comp Primrec.fst) (Primrec.const 0) hstep).of_eq fun p => ?_
  rcases p with ⟨⟨e, s⟩, x⟩
  induction e with
  | zero => rfl
  | succ e ih => simp only [friedbergEState]; rw [← ih]

private def friedbergMarkers (M : Finset ℕ) (s : ℕ) : List ℕ :=
  (List.range s).filter (fun x => decide (x ∉ M))

private def friedbergFindJ (L : List ℕ) (s e : ℕ) : Option ℕ :=
  (List.range L.length).find? fun j =>
    decide (e < j ∧ friedbergEState (e + 1) s (L.getD e 0) <
      friedbergEState (e + 1) s (L.getD j 0))

private def friedbergFindE (L : List ℕ) (s : ℕ) : Option ℕ :=
  (List.range L.length).find? fun e => (friedbergFindJ L s e).isSome

private def friedbergStepCode (n s : ℕ) : ℕ :=
  let L := friedbergMarkers (Finset.equivBitIndices n) s
  match friedbergFindE L s with
  | none => n
  | some e =>
    match friedbergFindJ L s e with
    | none => n
    | some j => n ||| Finset.equivBitIndices.symm ((L.drop e).take (j - e)).toFinset

private def friedbergStageCode : ℕ → ℕ
  | 0 => 0
  | s + 1 => friedbergStepCode (friedbergStageCode s) s

private def friedbergStage (s : ℕ) : Finset ℕ :=
  Finset.equivBitIndices (friedbergStageCode s)

private def friedbergAction (s : ℕ) : Option (ℕ × ℕ) :=
  let L := friedbergMarkers (friedbergStage s) s
  match friedbergFindE L s with
  | none => none
  | some e =>
    match friedbergFindJ L s e with
    | none => none
    | some j => some (e, j)

private theorem friedbergStage_succ_of_none {s : ℕ} (h : friedbergAction s = none) :
    friedbergStage (s + 1) = friedbergStage s := by
  simp only [friedbergAction, friedbergStage] at h ⊢
  simp only [friedbergStageCode, friedbergStepCode]
  cases hE : friedbergFindE (friedbergMarkers (Finset.equivBitIndices (friedbergStageCode s)) s) s
    with
  | none => rfl
  | some e =>
    rw [hE] at h; dsimp only at h ⊢
    cases hJ : friedbergFindJ (friedbergMarkers (Finset.equivBitIndices (friedbergStageCode s)) s)
        s e with
    | none => rfl
    | some j => rw [hJ] at h; simp at h

private theorem friedbergStage_succ_of_some {s e j : ℕ} (h : friedbergAction s = some (e, j)) :
    friedbergStage (s + 1) =
      friedbergStage s ∪
        (((friedbergMarkers (friedbergStage s) s).drop e).take (j - e)).toFinset := by
  simp only [friedbergAction, friedbergStage] at h ⊢
  simp only [friedbergStageCode, friedbergStepCode]
  cases hE : friedbergFindE (friedbergMarkers (Finset.equivBitIndices (friedbergStageCode s)) s) s
    with
  | none => rw [hE] at h; simp at h
  | some e' =>
    rw [hE] at h; dsimp only at h ⊢
    cases hJ : friedbergFindJ (friedbergMarkers (Finset.equivBitIndices (friedbergStageCode s)) s)
        s e' with
    | none => rw [hJ] at h; simp at h
    | some j' =>
      rw [hJ] at h; dsimp only at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [Finset.equivBitIndices_lor, Equiv.apply_symm_apply]

private theorem monotone_friedbergStage : Monotone friedbergStage :=
  monotone_nat_of_le_succ fun s => by
    cases h : friedbergAction s with
    | none => rw [friedbergStage_succ_of_none h]
    | some p => rw [friedbergStage_succ_of_some h]; exact Finset.subset_union_left

private theorem primrec_friedbergMarkers :
    Primrec (fun p : ℕ × ℕ => friedbergMarkers (Finset.equivBitIndices p.1) p.2) := by
  have hrel : PrimrecRel (fun (x : ℕ) (n : ℕ) => x ∉ Finset.equivBitIndices n) :=
    PrimrecPred.not (Primrec.mem_equivBitIndices.comp Primrec.snd Primrec.fst)
  exact (PrimrecRel.listFilter hrel).comp (Primrec.list_range.comp Primrec.snd) Primrec.fst

private theorem primrec_friedbergFindJ :
    Primrec (fun q : (List ℕ × ℕ) × ℕ => friedbergFindJ q.1.1 q.1.2 q.2) := by
  refine Primrec.list_find? (Primrec.list_range.comp (Primrec.list_length.comp
    (Primrec.fst.comp Primrec.fst))) ?_
  have hlt1 : PrimrecPred (fun r : ((List ℕ × ℕ) × ℕ) × ℕ => r.1.2 < r.2) :=
    Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have he1 : Primrec (fun r : ((List ℕ × ℕ) × ℕ) × ℕ => r.1.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun r : ((List ℕ × ℕ) × ℕ) × ℕ => r.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hL : Primrec (fun r : ((List ℕ × ℕ) × ℕ) × ℕ => r.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hstE := primrec_friedbergEState.comp
    (Primrec.pair (Primrec.pair he1 hs)
      ((Primrec.list_getD 0).comp hL (Primrec.snd.comp Primrec.fst)))
  have hstJ := primrec_friedbergEState.comp
    (Primrec.pair (Primrec.pair he1 hs) ((Primrec.list_getD 0).comp hL Primrec.snd))
  exact PrimrecPred.decide (hlt1.and (Primrec.nat_lt.comp hstE hstJ))

private theorem primrec_friedbergFindE :
    Primrec (fun p : List ℕ × ℕ => friedbergFindE p.1 p.2) :=
  Primrec.list_find? (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.option_isSome.comp primrec_friedbergFindJ)

private def friedbergInsertCode (n s e j : ℕ) : ℕ :=
  n ||| Finset.equivBitIndices.symm
    (((friedbergMarkers (Finset.equivBitIndices n) s).drop e).take (j - e)).toFinset

private theorem primrec_friedbergInsertCode :
    Primrec₂ (fun (q : (ℕ × ℕ) × ℕ) (j : ℕ) => friedbergInsertCode q.1.1 q.1.2 q.2 j) := by
  have hLq : Primrec (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
      friedbergMarkers (Finset.equivBitIndices r.1.1.1) r.1.1.2) :=
    primrec_friedbergMarkers.comp (Primrec.fst.comp Primrec.fst)
  have hdrop : Primrec (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
      (friedbergMarkers (Finset.equivBitIndices r.1.1.1) r.1.1.2).drop r.1.2) :=
    Primrec.list_drop.comp (Primrec.snd.comp Primrec.fst) hLq
  have htake : Primrec (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
      ((friedbergMarkers (Finset.equivBitIndices r.1.1.1) r.1.1.2).drop r.1.2).take
        (r.2 - r.1.2)) :=
    Primrec.list_take.comp
      (Primrec.nat_sub.comp Primrec.snd (Primrec.snd.comp Primrec.fst)) hdrop
  exact Primrec.nat_lor.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.equivBitIndices_symm_toFinset.comp htake)

private def friedbergInnerStep (p : ℕ × ℕ) (e : ℕ) : ℕ :=
  Option.casesOn (friedbergFindJ (friedbergMarkers (Finset.equivBitIndices p.1) p.2) p.2 e)
    p.1 (friedbergInsertCode p.1 p.2 e)

private theorem primrec_friedbergInnerStep : Primrec₂ friedbergInnerStep := by
  have hLq : Primrec (fun q : (ℕ × ℕ) × ℕ =>
      friedbergMarkers (Finset.equivBitIndices q.1.1) q.1.2) :=
    primrec_friedbergMarkers.comp Primrec.fst
  have hJ : Primrec (fun q : (ℕ × ℕ) × ℕ =>
      friedbergFindJ (friedbergMarkers (Finset.equivBitIndices q.1.1) q.1.2) q.1.2 q.2) :=
    primrec_friedbergFindJ.comp
      (Primrec.pair (Primrec.pair hLq (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.option_casesOn hJ (Primrec.fst.comp Primrec.fst) primrec_friedbergInsertCode

private theorem primrec_friedbergStepCode :
    Primrec (fun p : ℕ × ℕ => friedbergStepCode p.1 p.2) := by
  have hE : Primrec (fun p : ℕ × ℕ =>
      friedbergFindE (friedbergMarkers (Finset.equivBitIndices p.1) p.2) p.2) :=
    primrec_friedbergFindE.comp (Primrec.pair primrec_friedbergMarkers Primrec.snd)
  refine (Primrec.option_casesOn hE Primrec.fst primrec_friedbergInnerStep).of_eq fun p => ?_
  simp only [friedbergStepCode, friedbergInnerStep, friedbergInsertCode]
  cases h : friedbergFindE (friedbergMarkers (Finset.equivBitIndices p.1) p.2) p.2 with
  | none => rfl
  | some e =>
    dsimp only
    cases friedbergFindJ (friedbergMarkers (Finset.equivBitIndices p.1) p.2) p.2 e <;> rfl

private theorem primrec_friedbergStageCode : Primrec friedbergStageCode := by
  have hpair : Primrec (fun p : ℕ × ℕ => (p.2, p.1)) :=
    Primrec.pair (Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ))
      (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  have hswap : Primrec₂ (fun s n : ℕ => friedbergStepCode n s) :=
    @Primrec.comp (ℕ × ℕ) (ℕ × ℕ) ℕ _ _ _ (fun p => friedbergStepCode p.1 p.2)
      (fun p => (p.2, p.1)) primrec_friedbergStepCode hpair
  have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) 0 (fun s n => friedbergStepCode n s)) :=
    Primrec.nat_rec₁ (f := fun s n => friedbergStepCode n s) 0 hswap
  refine hrec.of_eq fun s => ?_
  induction s with
  | zero => rfl
  | succ s ih =>
    change friedbergStepCode (Nat.rec 0 (fun s n => friedbergStepCode n s) s) s =
      friedbergStepCode (friedbergStageCode s) s
    rw [ih]

private def friedbergMaximalSet : Set ℕ := stageLimit friedbergStage

private theorem rePred_friedbergMaximalSet : REPred (· ∈ friedbergMaximalSet) :=
  TauCeti.Enumeration.rePred_mem_stageLimit
    (TauCeti.Enumeration.computablePred_mem_of_computable_equivBitIndices
      (primrec_friedbergStageCode.to_comp.of_eq fun s => by simp [friedbergStage]))

private noncomputable def friedbergMarker (s k : ℕ) : ℕ :=
  Nat.nth (· ∉ (friedbergStage s : Set ℕ)) k

private theorem infinite_compl_friedbergStage (s : ℕ) :
    ((friedbergStage s : Set ℕ)ᶜ).Infinite := (friedbergStage s).finite_toSet.infinite_compl

private theorem friedbergMarker_strictMono (s : ℕ) : StrictMono (friedbergMarker s) :=
  Nat.nth_strictMono (infinite_compl_friedbergStage s)

private theorem friedbergMarker_notMem (s k : ℕ) : friedbergMarker s k ∉ friedbergStage s :=
  Nat.nth_mem_of_infinite (infinite_compl_friedbergStage s) k

private theorem mem_friedbergMarkers {M : Finset ℕ} {s x : ℕ} :
    x ∈ friedbergMarkers M s ↔ x < s ∧ x ∉ M := by simp [friedbergMarkers]

private theorem friedbergMarkers_getElem_eq_nth {M : Finset ℕ} {s k : ℕ}
    (hk : k < (friedbergMarkers M s).length) :
    (friedbergMarkers M s)[k] = Nat.nth (· ∉ (M : Set ℕ)) k := by
  have hsorted : (friedbergMarkers M s).Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hlt_s := mem_friedbergMarkers.mp (List.getElem_mem hk)
  have hsub : ((friedbergMarkers M s).take k).toFinset =
      Finset.filter (· ∉ (M : Set ℕ)) (Finset.range (friedbergMarkers M s)[k]) := by
    ext x; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_coe]
    constructor
    · intro hx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hil : i < k := by rw [List.length_take] at hi; omega
      have hiL : i < (friedbergMarkers M s).length := hil.trans hk
      rw [List.getElem_take]
      exact ⟨List.pairwise_iff_getElem.mp hsorted i k hiL hk hil,
        (mem_friedbergMarkers.mp (List.getElem_mem hiL)).2⟩
    · rintro ⟨hxlt, hxnotM⟩
      obtain ⟨i, hi, rfl⟩ :=
        List.mem_iff_getElem.mp (mem_friedbergMarkers.mpr ⟨hxlt.trans hlt_s.1, hxnotM⟩)
      have hik : i < k := by
        by_contra hge
        rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hki | rfl
        · have := List.pairwise_iff_getElem.mp hsorted k i hk hi hki; omega
        · exact lt_irrefl _ hxlt
      exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, List.getElem_take⟩
  have hcount : Nat.count (· ∉ (M : Set ℕ)) (friedbergMarkers M s)[k] = k := by
    rw [Nat.count_eq_card_filter_range, ← hsub,
      List.toFinset_card_of_nodup ((hsorted.imp ne_of_lt).take), List.length_take]; omega
  exact (Nat.nth_count (show (friedbergMarkers M s)[k] ∉ (M : Set ℕ) from hlt_s.2)).symm.trans
    (congrArg (Nat.nth (· ∉ (M : Set ℕ))) hcount)

private theorem lt_length_friedbergMarkers_of_nth_lt {M : Finset ℕ} {s k : ℕ}
    (hlt : Nat.nth (· ∉ (M : Set ℕ)) k < s) : k < (friedbergMarkers M s).length := by
  have hinf : ((M : Set ℕ)ᶜ).Infinite := M.finite_toSet.infinite_compl
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp
    (mem_friedbergMarkers.mpr ⟨hlt, Nat.nth_mem_of_infinite hinf k⟩)
  exact ((Nat.nth_strictMono hinf).injective
    ((friedbergMarkers_getElem_eq_nth hi).symm.trans hi_eq)) ▸ hi

private theorem friedbergAction_some_spec {s e j : ℕ} (h : friedbergAction s = some (e, j)) :
    e < j ∧ j < (friedbergMarkers (friedbergStage s) s).length ∧
      friedbergEState (e + 1) s (friedbergMarker s e) <
        friedbergEState (e + 1) s (friedbergMarker s j) := by
  set L := friedbergMarkers (friedbergStage s) s
  change (match friedbergFindE L s with
    | none => none
    | some e => match friedbergFindJ L s e with | none => none | some j => some (e, j)) =
      some (e, j) at h
  cases hE : friedbergFindE L s with
  | none => rw [hE] at h; simp at h
  | some e' =>
    rw [hE] at h; dsimp only at h
    cases hJ : friedbergFindJ L s e' with
    | none => rw [hJ] at h; simp at h
    | some j' =>
      rw [hJ] at h; dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hJ' : (List.range L.length).find? (fun j => decide (e' < j ∧
          friedbergEState (e' + 1) s (L.getD e' 0) <
            friedbergEState (e' + 1) s (L.getD j 0))) = some j' := hJ
      have hJ_mem := List.mem_range.mp (List.mem_of_find?_eq_some hJ')
      have hJ_pred := of_decide_eq_true (List.find?_some (p := fun j => decide (e' < j ∧
          friedbergEState (e' + 1) s (L.getD e' 0) <
            friedbergEState (e' + 1) s (L.getD j 0))) hJ')
      have he_lt : e' < L.length := hJ_pred.1.trans hJ_mem
      have hst := hJ_pred.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he_lt, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJ_mem, Option.getD_some,
        friedbergMarkers_getElem_eq_nth he_lt, friedbergMarkers_getElem_eq_nth hJ_mem] at hst
      exact ⟨hJ_pred.1, hJ_mem, hst⟩

private theorem friedbergAction_exists_le {s k j : ℕ} (hkj : k < j)
    (hj : j < (friedbergMarkers (friedbergStage s) s).length)
    (hst : friedbergEState (k + 1) s (friedbergMarker s k) <
      friedbergEState (k + 1) s (friedbergMarker s j)) :
    ∃ e j', e ≤ k ∧ friedbergAction s = some (e, j') := by
  set L := friedbergMarkers (friedbergStage s) s
  have hk_lt : k < L.length := hkj.trans hj
  have hJk_some : (friedbergFindJ L s k).isSome = true := by
    unfold friedbergFindJ; rw [List.find?_isSome]
    refine ⟨j, List.mem_range.mpr hj, decide_eq_true ⟨hkj, ?_⟩⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      friedbergMarkers_getElem_eq_nth hk_lt, friedbergMarkers_getElem_eq_nth hj]
    exact hst
  obtain ⟨e, hE⟩ := Option.isSome_iff_exists.mp (show (friedbergFindE L s).isSome = true by
    unfold friedbergFindE; rw [List.find?_isSome]; exact ⟨k, List.mem_range.mpr hk_lt, hJk_some⟩)
  have hE' : (List.range L.length).find? (fun i => (friedbergFindJ L s i).isSome) = some e := hE
  have he_le : e ≤ k := by
    by_contra hgt
    obtain ⟨_, l₁, l₂, hrange, hfalse⟩ := List.find?_eq_some_iff_append.mp hE'
    have hl1_lt : l₁.length < L.length := by
      have : l₁.length < (l₁ ++ e :: l₂).length := by simp
      simpa [← hrange] using this
    have hidx : l₁.length = e := by
      have hget : (List.range L.length)[l₁.length]? = some e := by rw [hrange]; simp
      rw [List.getElem?_range hl1_lt] at hget; exact Option.some.inj hget
    have hk_in_l1 : k ∈ l₁ := by
      have hlen : k < l₁.length := by omega
      have hget : l₁[k] = k := by
        have h1 : (l₁ ++ e :: l₂)[k]? = some l₁[k] := by
          rw [List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen]
        rw [← hrange, List.getElem?_range hk_lt] at h1; exact (Option.some.inj h1).symm
      exact hget ▸ List.getElem_mem hlen
    exact absurd hJk_some (by simpa using hfalse k hk_in_l1)
  obtain ⟨j', hJ'⟩ := Option.isSome_iff_exists.mp
    (List.find?_some (p := fun i => (friedbergFindJ L s i).isSome) hE')
  refine ⟨e, j', he_le, ?_⟩
  change (match friedbergFindE L s with
    | none => none
    | some e => match friedbergFindJ L s e with | none => none | some j => some (e, j)) =
      some (e, j')
  rw [hE]; dsimp only; rw [hJ']

private theorem strictMono_eq_nth {p : ℕ → Prop} {f : ℕ → ℕ}
    (hf : StrictMono f) (hrange : Set.range f = {x | p x}) (k : ℕ) : f k = Nat.nth p k := by
  classical
  have hmem : ∀ n, p (f n) := fun n => by
    have : f n ∈ {x | p x} := hrange ▸ Set.mem_range_self n
    exact this
  have hset : Finset.filter p (Finset.range (f k)) = (Finset.range k).image f := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxlt, hpx⟩
      have hx : x ∈ Set.range f := hrange.symm ▸ hpx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, hf.lt_iff_lt.mp hxlt, rfl⟩
    · rintro ⟨i, hik, rfl⟩; exact ⟨hf hik, hmem i⟩
  have hcount : Nat.count p (f k) = k := by
    rw [Nat.count_eq_card_filter_range, hset, Finset.card_image_of_injective _ hf.injective,
      Finset.card_range]
  exact (Nat.nth_count (hmem k)).symm.trans (congrArg (Nat.nth p) hcount)

private theorem friedbergMarker_succ_of_none {s : ℕ} (h : friedbergAction s = none) (k : ℕ) :
    friedbergMarker (s + 1) k = friedbergMarker s k := by
  simp only [friedbergMarker, friedbergStage_succ_of_none h]

private theorem friedbergMarker_succ_of_some {s e j : ℕ} (h : friedbergAction s = some (e, j)) :
    (∀ k < e, friedbergMarker (s + 1) k = friedbergMarker s k) ∧
      (∀ k ≥ e, friedbergMarker (s + 1) k = friedbergMarker s (k + (j - e))) := by
  obtain ⟨hej, hj_len, _⟩ := friedbergAction_some_spec h
  have hstep := friedbergStage_succ_of_some h
  set L := friedbergMarkers (friedbergStage s) s
  have hdrop_mem : ∀ x, x ∈ ((L.drop e).take (j - e)).toFinset ↔
      ∃ i, e ≤ i ∧ i < j ∧ x = friedbergMarker s i := by
    intro x; simp only [List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [List.length_take, List.length_drop] at ht
      have ht1 : t < j - e := lt_of_lt_of_le ht (min_le_left _ _)
      have he_t : e + t < L.length := by omega
      refine ⟨e + t, by omega, by omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop, friedbergMarkers_getElem_eq_nth he_t]; rfl
    · rintro ⟨i, hei, hij, rfl⟩
      have hiL : i < L.length := hij.trans hj_len
      refine ⟨i - e, by rw [List.length_take, List.length_drop]; omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      have hidx_eq : L[e + (i - e)] = L[i] := by congr 1; omega
      rw [hidx_eq, friedbergMarkers_getElem_eq_nth hiL]; rfl
  let f : ℕ → ℕ := fun k => if k < e then friedbergMarker s k else friedbergMarker s (k + (j - e))
  have hf_strict : StrictMono f := fun a b hab => by
    simp only [f]
    split_ifs <;> [exact friedbergMarker_strictMono s hab;
      exact friedbergMarker_strictMono s (by omega); omega;
      exact friedbergMarker_strictMono s (by omega)]
  have hf_range : Set.range f = {x | x ∉ (friedbergStage (s + 1) : Set ℕ)} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, Finset.mem_coe, hstep, Finset.mem_union,
      not_or, hdrop_mem]
    constructor
    · rintro ⟨k, rfl⟩; simp only [f]; split_ifs with hk
      · refine ⟨friedbergMarker_notMem s k, fun ⟨i, _, _, hEq⟩ => ?_⟩
        have := (friedbergMarker_strictMono s).injective hEq; omega
      · refine ⟨friedbergMarker_notMem s (k + (j - e)), fun ⟨i, _, _, hEq⟩ => ?_⟩
        have := (friedbergMarker_strictMono s).injective hEq; omega
    · rintro ⟨hxnot, hxnotdrop⟩
      set idx := Nat.count (· ∉ (friedbergStage s : Set ℕ)) x
      have hxidx : friedbergMarker s idx = x := Nat.nth_count hxnot
      by_cases hidx : idx < e
      · exact ⟨idx, by simp [f, hidx, hxidx]⟩
      · have hge_j : j ≤ idx := by
          by_contra hlt_j
          exact hxnotdrop ⟨idx, Nat.le_of_not_lt hidx, Nat.lt_of_not_ge hlt_j, hxidx.symm⟩
        refine ⟨idx - (j - e), ?_⟩
        have hnotlt : ¬ (idx - (j - e) < e) := by omega
        have hadd : idx - (j - e) + (j - e) = idx := by omega
        simp [f, hnotlt, hadd, hxidx]
  have hf_eq : ∀ k, f k = friedbergMarker (s + 1) k := strictMono_eq_nth hf_strict hf_range
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h := (hf_eq k).symm; simp only [f, hk, ↓reduceIte] at h; exact h
  · have hnot : ¬ k < e := by omega
    have h := (hf_eq k).symm; simp only [f, hnot, ↓reduceIte] at h; exact h

private theorem friedberg_stabilization (k : ℕ) :
    ∃ s₀ : ℕ, (∀ s ≥ s₀, ∀ e j, friedbergAction s = some (e, j) → k < e) ∧
      (∀ s ≥ s₀, friedbergMarker s k = friedbergMarker s₀ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hex : ∀ i < k, ∃ s_i : ℕ, ∀ s ≥ s_i, ∀ e j, friedbergAction s = some (e, j) → i < e :=
      fun i hi => by obtain ⟨s_i, hs_i, _⟩ := ih i hi; exact ⟨s_i, hs_i⟩
    choose S hS using hex
    let s₁ := (Finset.range k).sup (fun i => if h : i < k then S i h else 0)
    have hs₁ : ∀ s ≥ s₁, ∀ e j, friedbergAction s = some (e, j) → k ≤ e := fun s hs e j hact => by
      by_contra hlt
      have hlt' : e < k := Nat.lt_of_not_ge hlt
      have hle_s₁ : S e hlt' ≤ s₁ := by
        have hsup := Finset.le_sup (f := fun i => if h : i < k then S i h else 0)
          (Finset.mem_range.mpr hlt')
        simpa [hlt'] using hsup
      have := hS e hlt' s (hle_s₁.trans hs) e j hact; omega
    have hstep_mono : ∀ s ≥ s₁,
        friedbergEState (k + 1) s (friedbergMarker s k) ≤
          friedbergEState (k + 1) (s + 1) (friedbergMarker (s + 1) k) := by
      intro s hs
      cases hact : friedbergAction s with
      | none =>
        rw [friedbergMarker_succ_of_none hact k]
        exact friedbergEState_mono_stage (k + 1) _ (Nat.le_succ s)
      | some p =>
        rcases p with ⟨e, j⟩
        rcases lt_or_eq_of_le (hs₁ s hs e j hact) with hlt | rfl
        · rw [(friedbergMarker_succ_of_some hact).1 k hlt]
          exact friedbergEState_mono_stage (k + 1) _ (Nat.le_succ s)
        · have hlt_kj := (friedbergAction_some_spec hact).1
          have hmk : friedbergMarker (s + 1) k = friedbergMarker s j := by
            simpa [show k + (j - k) = j by omega] using
              (friedbergMarker_succ_of_some hact).2 k le_rfl
          rw [hmk]
          exact (Nat.le_of_lt (friedbergAction_some_spec hact).2.2).trans
            (friedbergEState_mono_stage (k + 1) _ (Nat.le_succ s))
    have hmono_ge : ∀ s t, s₁ ≤ s → s ≤ t →
        friedbergEState (k + 1) s (friedbergMarker s k) ≤
          friedbergEState (k + 1) t (friedbergMarker t k) := fun s t hs hst => by
      induction hst with
      | refl => exact le_rfl
      | @step m hm ih_m => exact ih_m.trans (hstep_mono m (hs.trans hm))
    let vals : Set ℕ := {v | ∃ s ≥ s₁, friedbergEState (k + 1) s (friedbergMarker s k) = v}
    have hvals_fin : vals.Finite := (Set.finite_lt_nat (2 ^ (k + 1))).subset fun _ hv => by
      rcases hv with ⟨s, _, rfl⟩; exact friedbergEState_lt (k + 1) s (friedbergMarker s k)
    obtain ⟨vmax, hvmax_mem, hvmax_max⟩ := hvals_fin.toFinset.exists_max_image id
      (hvals_fin.toFinset_nonempty.mpr ⟨friedbergEState (k + 1) s₁ (friedbergMarker s₁ k),
        s₁, le_rfl, rfl⟩)
    obtain ⟨s₀, hs₀_ge, hs₀_eq⟩ := hvals_fin.mem_toFinset.mp hvmax_mem
    have hval_const : ∀ s ≥ s₀, friedbergEState (k + 1) s (friedbergMarker s k) = vmax :=
      fun s hs => le_antisymm
        (hvmax_max (friedbergEState (k + 1) s (friedbergMarker s k))
          (hvals_fin.mem_toFinset.mpr ⟨s, hs₀_ge.trans hs, rfl⟩))
        (hs₀_eq ▸ hmono_ge s₀ s hs₀_ge hs)
    have hno_le : ∀ s ≥ s₀, ∀ e j, friedbergAction s = some (e, j) → k < e := by
      intro s hs e j hact
      rcases lt_or_eq_of_le (hs₁ s (hs₀_ge.trans hs) e j hact) with hlt | rfl
      · exact hlt
      · exfalso
        have hlt_kj := (friedbergAction_some_spec hact).1
        have hmk : friedbergMarker (s + 1) k = friedbergMarker s j := by
          simpa [show k + (j - k) = j by omega] using
            (friedbergMarker_succ_of_some hact).2 k le_rfl
        have hlt_succ : friedbergEState (k + 1) s (friedbergMarker s k) <
            friedbergEState (k + 1) (s + 1) (friedbergMarker (s + 1) k) := by
          rw [hmk]
          exact lt_of_lt_of_le (friedbergAction_some_spec hact).2.2
            (friedbergEState_mono_stage (k + 1) _ (Nat.le_succ s))
        rw [hval_const s hs, hval_const (s + 1) (hs.trans (Nat.le_succ s))] at hlt_succ
        exact lt_irrefl _ hlt_succ
    refine ⟨s₀, hno_le, fun s hs => ?_⟩
    induction hs with
    | refl => rfl
    | @step m hm ih_m =>
      rw [← ih_m]
      cases hact : friedbergAction m with
      | none => exact friedbergMarker_succ_of_none hact k
      | some p => exact (friedbergMarker_succ_of_some hact).1 k (hno_le m hm p.1 p.2 hact)

private noncomputable def friedbergLimitMarker (k : ℕ) : ℕ :=
  friedbergMarker (friedberg_stabilization k).choose k

private theorem friedbergLimitMarker_spec (k : ℕ) :
    ∃ s₀ : ℕ, (∀ s ≥ s₀, ∀ e j, friedbergAction s = some (e, j) → k < e) ∧
      (∀ s ≥ s₀, friedbergMarker s k = friedbergLimitMarker k) :=
  ⟨(friedberg_stabilization k).choose,
    (friedberg_stabilization k).choose_spec.1,
    (friedberg_stabilization k).choose_spec.2⟩

private theorem friedbergLimitMarker_notMem (k : ℕ) :
    friedbergLimitMarker k ∉ friedbergMaximalSet := by
  obtain ⟨s₀, _, hstab⟩ := friedbergLimitMarker_spec k
  rw [friedbergMaximalSet, TauCeti.Enumeration.mem_stageLimit]
  rintro ⟨t, ht⟩
  have hmem := monotone_friedbergStage (le_max_left t s₀) ht
  rw [← hstab (max t s₀) (le_max_right t s₀)] at hmem
  exact friedbergMarker_notMem (max t s₀) k hmem

private theorem friedbergLimitMarker_strictMono : StrictMono friedbergLimitMarker := by
  intro a b hab
  obtain ⟨sa, _, hstaba⟩ := friedbergLimitMarker_spec a
  obtain ⟨sb, _, hstabb⟩ := friedbergLimitMarker_spec b
  rw [← hstaba (max sa sb) (le_max_left sa sb), ← hstabb (max sa sb) (le_max_right sa sb)]
  exact friedbergMarker_strictMono (max sa sb) hab

private theorem range_friedbergLimitMarker :
    Set.range friedbergLimitMarker = friedbergMaximalSetᶜ := by
  ext x; constructor
  · rintro ⟨k, rfl⟩; exact friedbergLimitMarker_notMem k
  · intro hx
    let S : ℕ := (Finset.range (x + 1)).sup (fun k => (friedberg_stabilization k).choose)
    have hxnotS : x ∉ friedbergStage S := fun hxs =>
      hx (TauCeti.Enumeration.mem_stageLimit.mpr ⟨S, hxs⟩)
    set k := Nat.count (· ∉ (friedbergStage S : Set ℕ)) x
    have hmk : friedbergMarker S k = x := Nat.nth_count hxnotS
    have hSk : (friedberg_stabilization k).choose ≤ S :=
      Finset.le_sup (f := fun j => (friedberg_stabilization j).choose)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hmk ▸ (friedbergMarker_strictMono S).id_le k)))
    exact ⟨k, ((friedberg_stabilization k).choose_spec.2 S hSk).symm.trans hmk⟩

private theorem friedbergFinalState_exists (e x : ℕ) :
    ∃ v < 2 ^ (e + 1), (∀ s, friedbergEState (e + 1) s x ≤ v) ∧
      ∃ s₀, ∀ s ≥ s₀, friedbergEState (e + 1) s x = v := by
  let vals : Set ℕ := Set.range (fun s => friedbergEState (e + 1) s x)
  have hfin : vals.Finite := (Set.finite_lt_nat (2 ^ (e + 1))).subset fun _ hv => by
    rcases hv with ⟨s, rfl⟩; exact friedbergEState_lt (e + 1) s x
  obtain ⟨v, hv_mem, hv_max⟩ := hfin.toFinset.exists_max_image id
    (hfin.toFinset_nonempty.mpr ⟨friedbergEState (e + 1) 0 x, 0, rfl⟩)
  obtain ⟨s₀, hs₀⟩ := hfin.mem_toFinset.mp hv_mem
  have hle : ∀ s, friedbergEState (e + 1) s x ≤ v := fun s =>
    hv_max (friedbergEState (e + 1) s x) (hfin.mem_toFinset.mpr ⟨s, rfl⟩)
  refine ⟨v, hs₀ ▸ friedbergEState_lt (e + 1) s₀ x, hle, s₀, fun s hs =>
    le_antisymm (hle s) (hs₀ ▸ friedbergEState_mono_stage (e + 1) x hs)⟩

private theorem friedbergMaximalSet_isCEMaximal : friedbergMaximalSet.IsCEMaximal := by
  rw [Set.isCEMaximal_iff]
  refine ⟨rePred_friedbergMaximalSet, ?_, fun W hW hMW => ?_⟩
  · rw [← range_friedbergLimitMarker]
    exact Set.infinite_range_of_injective friedbergLimitMarker_strictMono.injective
  · obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp hW
    set e := Encodable.encode c
    have hce : Denumerable.ofNat Nat.Partrec.Code e = c := Denumerable.ofNat_encode c
    choose finalVal hfinal_lt hfinal_le hfinal_stab using friedbergFinalState_exists e
    let infVals : Set ℕ := {v | ∀ N : ℕ, ∃ k ≥ N, finalVal (friedbergLimitMarker k) = v}
    have hinf_ne : infVals.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hfib_fin : ∀ v < 2 ^ (e + 1),
          {k : ℕ | finalVal (friedbergLimitMarker k) = v}.Finite := fun v _ => by
        have hv_not : v ∉ infVals := by rw [hemp]; exact Set.notMem_empty v
        simp only [infVals, Set.mem_ofPred_eq, not_forall, not_exists] at hv_not
        obtain ⟨N, hN⟩ := hv_not
        exact (Set.finite_lt_nat N).subset fun k hk => by
          by_contra hge; exact hN k ⟨Nat.le_of_not_lt hge, hk⟩
      exact Set.infinite_univ (((Finset.range (2 ^ (e + 1))).finite_toSet.biUnion
        (fun v hv => hfib_fin v (Finset.mem_range.mp hv))).subset fun k _ =>
        Set.mem_biUnion (Finset.mem_range.mpr (hfinal_lt _)) rfl)
    have hinf_fin : infVals.Finite := (Set.finite_lt_nat (2 ^ (e + 1))).subset fun v hv => by
      obtain ⟨k, _, rfl⟩ := hv 0; exact hfinal_lt (friedbergLimitMarker k)
    obtain ⟨vmax, hvmax_mem, hvmax_max⟩ :=
      hinf_fin.toFinset.exists_max_image id (hinf_fin.toFinset_nonempty.mpr hinf_ne)
    have hvmax_inf : vmax ∈ infVals := hinf_fin.mem_toFinset.mp hvmax_mem
    have hbound : ∃ N₁ ≥ e, ∀ k ≥ N₁, finalVal (friedbergLimitMarker k) ≤ vmax := by
      let S := (Finset.range (2 ^ (e + 1))).filter (fun v => vmax < v)
      have hex : ∀ v ∈ S, ∃ N, ∀ k ≥ N, finalVal (friedbergLimitMarker k) ≠ v := fun v hv => by
        have hv_not : v ∉ infVals := fun hv_in =>
          not_le_of_gt (Finset.mem_filter.mp hv).2 (hvmax_max v (hinf_fin.mem_toFinset.mpr hv_in))
        simp only [infVals, Set.mem_ofPred_eq, not_forall, not_exists] at hv_not
        obtain ⟨N, hN⟩ := hv_not; exact ⟨N, fun k hk hEq => hN k ⟨hk, hEq⟩⟩
      choose Nv hNv using hex
      let N₁ := max e (S.sup (fun v => if h : v ∈ S then Nv v h else 0))
      refine ⟨N₁, le_max_left _ _, fun k hk => ?_⟩
      by_contra hgt
      set v := finalVal (friedbergLimitMarker k)
      have hvS : v ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hfinal_lt _), Nat.lt_of_not_ge hgt⟩
      have hle_N₁ : Nv v hvS ≤ N₁ := by
        have hsup := Finset.le_sup (f := fun u => if h : u ∈ S then Nv u h else 0) hvS
        simp only [hvS, dite_true] at hsup; exact hsup.trans (le_max_right _ _)
      exact hNv v hvS k (hle_N₁.trans hk) rfl
    obtain ⟨N₁, hN₁_ge, hle_vmax⟩ := hbound
    have hall_eq : ∀ k ≥ N₁, finalVal (friedbergLimitMarker k) = vmax := by
      intro k hk; by_contra hne
      have hlt : finalVal (friedbergLimitMarker k) < vmax := lt_of_le_of_ne (hle_vmax k hk) hne
      obtain ⟨j, hj_ge, hj_eq⟩ := hvmax_inf (k + 1)
      obtain ⟨sk, hno_k, hstab_k⟩ := friedbergLimitMarker_spec k
      obtain ⟨sj, _, hstab_j⟩ := friedbergLimitMarker_spec j
      obtain ⟨sval, hsval⟩ := hfinal_stab (friedbergLimitMarker j)
      let s := max (max sk sj) (max sval (friedbergLimitMarker j + 1))
      have hsk_le : sk ≤ s := (le_max_left _ _).trans (le_max_left _ _)
      have hsj_le : sj ≤ s := (le_max_right _ _).trans (le_max_left _ _)
      have hsval_le : sval ≤ s := (le_max_left _ _).trans (le_max_right _ _)
      have hmj_lt_s : friedbergMarker s j < s := by
        rw [hstab_j s hsj_le]
        have : friedbergLimitMarker j + 1 ≤ s := (le_max_right _ _).trans (le_max_right _ _)
        omega
      have hst_e : friedbergEState (e + 1) s (friedbergMarker s k) <
          friedbergEState (e + 1) s (friedbergMarker s j) := by
        rw [hstab_k s hsk_le, hstab_j s hsj_le, hsval s hsval_le, hj_eq]
        exact lt_of_le_of_lt (hfinal_le _ s) hlt
      obtain ⟨e', j', he'_le, hact⟩ := friedbergAction_exists_le (by omega)
        (lt_length_friedbergMarkers_of_nth_lt hmj_lt_s)
        (friedbergEState_lt_of_prefix (by omega) hst_e)
      have hlt_e' := hno_k s hsk_le e' j' hact; omega
    have hmem_W_iff : ∀ x, x ∈ W ↔ finalVal x % 2 = 1 := by
      intro x; obtain ⟨s₀, hs₀⟩ := hfinal_stab x
      rw [hc x, ← hce, ← Nat.Partrec.Code.exists_mem_domStage_iff]
      constructor
      · rintro ⟨t, ht⟩
        have hs_mem := Nat.Partrec.Code.monotone_domStage
          (Denumerable.ofNat Nat.Partrec.Code e) (le_max_left t s₀) ht
        rw [← hs₀ (max t s₀) (le_max_right t s₀), friedbergEState_mod_two]
        simp only [hs_mem, ↓reduceIte]
      · intro hmod
        rw [← hs₀ s₀ le_rfl, friedbergEState_mod_two] at hmod
        split_ifs at hmod with h
        · exact ⟨s₀, h⟩
    by_cases hmod : vmax % 2 = 1
    · right
      refine ((Set.finite_lt_nat N₁).image friedbergLimitMarker).subset fun x hx => ?_
      have hxM : x ∈ Set.range friedbergLimitMarker :=
        range_friedbergLimitMarker.symm ▸ fun hM => hx (hMW hM)
      obtain ⟨k, rfl⟩ := hxM
      refine ⟨k, by by_contra hge; exact hx ((hmem_W_iff _).mpr
        (by rw [hall_eq k (Nat.le_of_not_lt hge)]; exact hmod)), rfl⟩
    · left
      refine ((Set.finite_lt_nat N₁).image friedbergLimitMarker).subset fun x ⟨hxW, hxnotM⟩ => ?_
      have hxM : x ∈ Set.range friedbergLimitMarker := range_friedbergLimitMarker.symm ▸ hxnotM
      obtain ⟨k, rfl⟩ := hxM
      refine ⟨k, by by_contra hge; have h1 := (hmem_W_iff _).mp hxW
                    rw [hall_eq k (Nat.le_of_not_lt hge)] at h1; exact hmod h1, rfl⟩

/-- **Friedberg's Maximal Set Theorem (1958):** There exists a maximal c.e. subset of `ℕ`. -/
theorem exists_isCEMaximal : ∃ M : Set ℕ, M.IsCEMaximal :=
  ⟨friedbergMaximalSet, friedbergMaximalSet_isCEMaximal⟩

/-- Unconditional existence of a hyperhypersimple subset of `ℕ`. -/
theorem exists_isHyperhypersimple : ∃ A : Set ℕ, IsHyperhypersimple A :=
  let ⟨M, hM⟩ := exists_isCEMaximal; ⟨M, isCEMaximal_implies_isHyperhypersimple hM⟩

/-! ## Section 3: Maximal Set Inseparability & Lattice Complementation for c.e. Supersets -/

private theorem compl_eq_sdiff_union_compl {M W : Set ℕ} (hMW : M ⊆ W) :
    Mᶜ = (W \ M) ∪ Wᶜ := by
  ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
  by_cases hxW : x ∈ W
  · tauto
  · exact ⟨fun _ => Or.inr hxW, fun _ hxM => hxW (hMW hxM)⟩

private theorem subset_of_inter_compl_eq_empty {C W : Set ℕ} (h : C ∩ Wᶜ = ∅) : C ⊆ W :=
  fun x hx => by by_contra hxW; have : x ∈ C ∩ Wᶜ := ⟨hx, hxW⟩; rw [h] at this; exact this

/-- Every simple set is computably inseparable from its complement. -/
theorem simple_computablyInseparable_compl {A : Set ℕ} (hA : A.Simple) :
    A.ComputablyInseparable Aᶜ :=
  ⟨disjoint_compl_right, fun C hC hAC => by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hA.not_computablePred
      ((Set.Subset.antisymm (subset_of_inter_compl_eq_empty hemp) hAC) ▸ hC)⟩

/-- Every maximal c.e. set is computably inseparable from the complement of any coinfinite
superset. -/
theorem isCEMaximal_computablyInseparable_compl_of_infinite {M W : Set ℕ} (hM : M.IsCEMaximal)
    (hMW : M ⊆ W) (hWinf : Wᶜ.Infinite) : M.ComputablyInseparable Wᶜ :=
  ⟨disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr hMW), fun C hC hMC => by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hM.simple.immune_compl.not_subset Cᶜ hC.not.to_re
      (hWinf.mono (Set.compl_subset_compl.mpr (subset_of_inter_compl_eq_empty hemp)))
      (Set.compl_subset_compl.mpr hMC)⟩

/-- Sharp dichotomy for c.e. supersets of a maximal c.e. set: either `W \ M` is finite and `M` is
computably inseparable from `Wᶜ`, or `W \ M` is infinite and `Wᶜ` is finite. -/
theorem isCEMaximal_inseparable_ceSuperset {M W : Set ℕ} (hM : M.IsCEMaximal)
    (hW : REPred (· ∈ W)) (hMW : M ⊆ W) :
    ((W \ M).Finite ∧ M.ComputablyInseparable Wᶜ) ∨ ((W \ M).Infinite ∧ Wᶜ.Finite) := by
  have hunion := compl_eq_sdiff_union_compl hMW
  rcases hM.finite_sdiff_or_finite_compl hW hMW with hfin | hfin
  · exact Or.inl ⟨hfin, isCEMaximal_computablyInseparable_compl_of_infinite hM hMW
      (fun hWc => hM.infinite_compl (hunion ▸ hfin.union hWc))⟩
  · exact Or.inr ⟨fun hWM => hM.infinite_compl (hunion ▸ hWM.union hfin), hfin⟩

/-- Lattice complementation modulo finite sets above a maximal c.e. set: every c.e. superset
`W ⊇ M` admits a c.e. superset `V ⊇ M` with `W ∪ V = Set.univ` and `((W ∩ V) \ M).Finite`. -/
theorem isCEMaximal_exists_ce_complement {M W : Set ℕ} (hM : M.IsCEMaximal)
    (hW : REPred (· ∈ W)) (hMW : M ⊆ W) :
    ∃ V : Set ℕ, REPred (· ∈ V) ∧ M ⊆ V ∧ W ∪ V = Set.univ ∧ ((W ∩ V) \ M).Finite := by
  rcases hM.finite_sdiff_or_finite_compl hW hMW with hfin | hfin
  · have huniv : REPred (· ∈ (Set.univ : Set ℕ)) := by
      convert (Set.Finite.computablePred_mem (Set.finite_empty (α := ℕ))).not.to_re using 1
      ext x; simp
    exact ⟨Set.univ, huniv, Set.subset_univ M, Set.union_univ W,
      by simpa only [Set.inter_univ] using hfin⟩
  · refine ⟨M ∪ Wᶜ, Set.Finite.rePred_union hM.rePred hfin, Set.subset_union_left,
      by ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto, ?_⟩
    have hemp : (W ∩ (M ∪ Wᶜ)) \ M = ∅ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false]; tauto
    exact hemp ▸ Set.finite_empty

/-- No maximal c.e. set can have a c.e. superset `W₁ ⊇ M` and another set `W₂` whose differences
over `M` are both infinite and pairwise disjoint. -/
theorem isCEMaximal_no_infinite_disjoint_ceSuperset_split {M W₁ W₂ : Set ℕ} (hM : M.IsCEMaximal)
    (hW₁ : REPred (· ∈ W₁)) (hMW₁ : M ⊆ W₁) (hdisj : Disjoint (W₁ \ M) (W₂ \ M))
    (hinf₁ : (W₁ \ M).Infinite) (hinf₂ : (W₂ \ M).Infinite) : False := by
  have hW₁c_inf : W₁ᶜ.Infinite := hinf₂.mono fun x (hx : x ∈ W₂ \ M) hxW₁ =>
    Set.disjoint_left.mp hdisj ⟨hxW₁, hx.2⟩ hx
  rcases hM.finite_sdiff_or_finite_compl hW₁ hMW₁ with hfin | hfin
  · exact hinf₁ hfin
  · exact hW₁c_inf hfin

/-- Relativized dichotomy for $A$-c.e. supersets of an $A$-maximal set `M`: either `W \ M` is
finite and `M` is computably inseparable from `Wᶜ`, or `W \ M` is infinite and `Wᶜ` is finite. -/
theorem isMaximalIn_inseparable_ceSuperset {M A W : Set ℕ} (hM : M.IsMaximalIn A)
    (hW : REPredIn {A.oracle} (· ∈ W)) (hMW : M ⊆ W) :
    ((W \ M).Finite ∧ M.ComputablyInseparable Wᶜ) ∨ ((W \ M).Infinite ∧ Wᶜ.Finite) := by
  have hunion := compl_eq_sdiff_union_compl hMW
  rcases hM.finite_sdiff_or_finite_compl hW hMW with hfin | hfin
  · refine Or.inl ⟨hfin, disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr hMW),
      fun C hC hMC => by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hWinf : Wᶜ.Infinite := fun hWc => hM.infinite_compl (hunion ▸ hfin.union hWc)
        exact (hWinf.mono (Set.compl_subset_compl.mpr (subset_of_inter_compl_eq_empty hemp)))
          (hM.finite_of_rePredIn_subset_compl (PaperLib.Computability.REPred.rePredIn hC.not.to_re)
            (Set.compl_subset_compl.mpr hMC))⟩
  · exact Or.inr ⟨fun hWM => hM.infinite_compl (hunion ▸ hWM.union hfin), hfin⟩

/-! ## Section 4: Friedberg--Muchnik State Machine & Degree Incomparability -/

/-- Initial invariants of `FriedbergMuchnik.State.init`: both approximations are empty and
disjoint, witnesses start at `Nat.pair 0 j`, and all restraints are inactive. -/
theorem friedbergMuchnikState_init_invariants :
    (∀ b, FriedbergMuchnik.State.init.set b = ∅) ∧
      Disjoint FriedbergMuchnik.State.init.setA FriedbergMuchnik.State.init.setB ∧
      (∀ j, FriedbergMuchnik.State.init.witness j = Nat.pair 0 j) ∧
      (∀ j, FriedbergMuchnik.State.init.restraint j = none) :=
  ⟨FriedbergMuchnik.State.init_set,
    by rw [← FriedbergMuchnik.State.set_false, ← FriedbergMuchnik.State.set_true,
        FriedbergMuchnik.State.init_set, FriedbergMuchnik.State.init_set]
       exact Finset.disjoint_empty_left _,
    FriedbergMuchnik.State.init_witness, FriedbergMuchnik.State.init_restraint⟩

/-- Stage approximations of the Friedberg--Muchnik state machine are pairwise disjoint at every
stage, monotone in the stage index, and coincide with `(FriedbergMuchnik.state s).set b`. -/
theorem friedbergMuchnik_stage_disjoint_and_monotone :
    (∀ s, Disjoint (FriedbergMuchnik.stage false s) (FriedbergMuchnik.stage true s)) ∧
      (∀ b, Monotone (FriedbergMuchnik.stage b)) ∧
      (∀ b s, FriedbergMuchnik.stage b s = (FriedbergMuchnik.state s).set b) := by
  refine ⟨fun s => ?_, FriedbergMuchnik.monotone_stage, FriedbergMuchnik.stage_def⟩
  rw [← Finset.disjoint_coe]
  have hsubA : (FriedbergMuchnik.stage false s : Set ℕ) ⊆ TauCeti.friedbergMuchnikSetA := by
    rw [← FriedbergMuchnik.set_false_eq, FriedbergMuchnik.set_eq_stageLimit]
    exact TauCeti.Enumeration.subset_stageLimit _ s
  have hsubB : (FriedbergMuchnik.stage true s : Set ℕ) ⊆ TauCeti.friedbergMuchnikSetB := by
    rw [← FriedbergMuchnik.set_true_eq, FriedbergMuchnik.set_eq_stageLimit]
    exact TauCeti.Enumeration.subset_stageLimit _ s
  exact TauCeti.disjoint_friedbergMuchnikSetA_friedbergMuchnikSetB.mono hsubA hsubB

/-- When priority `k` receives attention with halting record `d`, one step of the
Friedberg--Muchnik machine preserves the monitored side and inserts `st.witness k` into the
enumerated side. -/
theorem friedbergMuchnikState_step_preserves_monitoredSide
    (st : FriedbergMuchnik.State) (s k : ℕ) (d : TauCeti.Oracle.Single.Code.Halt)
    (h : FriedbergMuchnik.attention st s = some (k, d)) :
    (FriedbergMuchnik.step st s).set (FriedbergMuchnik.monitoredSide k) =
        st.set (FriedbergMuchnik.monitoredSide k) ∧
      (FriedbergMuchnik.step st s).set (FriedbergMuchnik.side k) =
        insert (st.witness k) (st.set (FriedbergMuchnik.side k)) :=
  ⟨FriedbergMuchnik.step_set_monitoredSide_of_attention_eq_some h,
    FriedbergMuchnik.step_set_side_of_attention_eq_some h⟩

/-- Concrete degree incomparability and strict intermediacy for `TauCeti.friedbergMuchnikSetA`
and `TauCeti.friedbergMuchnikSetB`. -/
theorem friedbergMuchnikSetA_B_turingDegree_incomparable :
    TuringDegree.ofSet TauCeti.friedbergMuchnikSetA ∈
        Set.Ioo (⊥ : TuringDegree) (TuringDegree.ofSet (∅ : Set ℕ).jump) ∧
      TuringDegree.ofSet TauCeti.friedbergMuchnikSetB ∈
        Set.Ioo (⊥ : TuringDegree) (TuringDegree.ofSet (∅ : Set ℕ).jump) ∧
      ¬ TuringDegree.ofSet TauCeti.friedbergMuchnikSetA ≤
          TuringDegree.ofSet TauCeti.friedbergMuchnikSetB ∧
      ¬ TuringDegree.ofSet TauCeti.friedbergMuchnikSetB ≤
          TuringDegree.ofSet TauCeti.friedbergMuchnikSetA := by
  have hA := TauCeti.degree_friedbergMuchnikSetA_mem_Ioo
  have hB := TauCeti.degree_friedbergMuchnikSetB_mem_Ioo
  have hinc := TauCeti.incomparable_degree_friedbergMuchnikSetA_friedbergMuchnikSetB
  simp only [← TuringDegree.ofSet_def, TuringDegree.ofSet_empty] at hA hB hinc
  exact ⟨hA, hB, hinc.1, hinc.2⟩

/-- **Friedberg--Muchnik Theorem in the Turing-degree semilattice:** There exist disjoint
noncomputable c.e. sets whose Turing degrees are strictly between `⊥` and `ofSet ∅.jump` and
pairwise incomparable. -/
theorem friedbergMuchnik_incomparable_turingDegrees :
    ∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧ Disjoint A B ∧
      ¬ ComputablePred (· ∈ A) ∧ ¬ ComputablePred (· ∈ B) ∧
      TuringDegree.ofSet A ∈ Set.Ioo (⊥ : TuringDegree) (TuringDegree.ofSet (∅ : Set ℕ).jump) ∧
      TuringDegree.ofSet B ∈ Set.Ioo (⊥ : TuringDegree) (TuringDegree.ofSet (∅ : Set ℕ).jump) ∧
      ¬ TuringDegree.ofSet A ≤ TuringDegree.ofSet B ∧
      ¬ TuringDegree.ofSet B ≤ TuringDegree.ofSet A :=
  ⟨TauCeti.friedbergMuchnikSetA, TauCeti.friedbergMuchnikSetB,
    TauCeti.rePred_mem_friedbergMuchnikSetA, TauCeti.rePred_mem_friedbergMuchnikSetB,
    TauCeti.disjoint_friedbergMuchnikSetA_friedbergMuchnikSetB,
    TauCeti.not_computablePred_mem_friedbergMuchnikSetA,
    TauCeti.not_computablePred_mem_friedbergMuchnikSetB,
    friedbergMuchnikSetA_B_turingDegree_incomparable.1,
    friedbergMuchnikSetA_B_turingDegree_incomparable.2.1,
    friedbergMuchnikSetA_B_turingDegree_incomparable.2.2.1,
    friedbergMuchnikSetA_B_turingDegree_incomparable.2.2.2⟩

/-- Every finite stage approximation of the Friedberg--Muchnik sets has computable Turing degree
`⊥`. -/
theorem friedbergMuchnik_stage_eq_bot_turingDegree (b : Bool) (s : ℕ) :
    TuringDegree.ofSet (FriedbergMuchnik.stage b s : Set ℕ) = ⊥ :=
  TuringDegree.ofSet_eq_bot_of_finite (FriedbergMuchnik.stage b s).finite_toSet

/-! ## Section 5: Sacks Priority Routing Disjointness & Maximal-Degree Splitting Bridge -/

/-- One Sacks priority routing step preserves disjointness, grows both halves monotonically,
covers `A.1 ∪ A.2 ∪ D`, and routes every fresh element of `D \ (A.1 ∪ A.2)` according to
`SacksSplitting.route r`. -/
theorem sacksRouting_preserves_disjointSplit (r : List ℕ) (A : Finset ℕ × Finset ℕ) (D : Finset ℕ)
    (hdisj : Disjoint A.1 A.2) :
    Disjoint (SacksSplitting.step r A D).1 (SacksSplitting.step r A D).2 ∧
      A.1 ⊆ (SacksSplitting.step r A D).1 ∧ A.2 ⊆ (SacksSplitting.step r A D).2 ∧
      (SacksSplitting.step r A D).1 ∪ (SacksSplitting.step r A D).2 = A.1 ∪ A.2 ∪ D ∧
      ∀ x ∈ D, x ∉ A.1 ∪ A.2 →
        (x ∈ (SacksSplitting.step r A D).1 ↔ SacksSplitting.route r x = false) ∧
        (x ∈ (SacksSplitting.step r A D).2 ↔ SacksSplitting.route r x = true) := by
  refine ⟨SacksSplitting.disjoint_step hdisj, SacksSplitting.subset_step_fst r A D,
    SacksSplitting.subset_step_snd r A D, SacksSplitting.step_union r A D, fun x hxD hxnot => ?_⟩
  have hx1 : x ∉ A.1 := fun h => hxnot (Finset.mem_union_left _ h)
  have hx2 : x ∉ A.2 := fun h => hxnot (Finset.mem_union_right _ h)
  rw [SacksSplitting.mem_step_fst_iff, SacksSplitting.mem_step_snd_iff]
  simp [hxD, hxnot, hx1, hx2]

/-- The routed batches for `false` and `true` partition any finite input batch `D`. -/
theorem sacksRouting_routedBatch_partition (r : List ℕ) (D : Finset ℕ) :
    Disjoint (SacksSplitting.routedBatch r D false) (SacksSplitting.routedBatch r D true) ∧
      SacksSplitting.routedBatch r D false ∪ SacksSplitting.routedBatch r D true = D :=
  ⟨SacksSplitting.disjoint_routedBatch r D, SacksSplitting.routedBatch_union r D⟩

/-- Iterated Sacks priority routing driven by an arbitrary restraint schedule `r : ℕ → List ℕ`
and finite batch sequence `D : ℕ → Finset ℕ`. -/
def sacksRoutedIter (r : ℕ → List ℕ) (D : ℕ → Finset ℕ) : ℕ → Finset ℕ × Finset ℕ
  | 0 => (∅, ∅)
  | s + 1 => SacksSplitting.step (r s) (sacksRoutedIter r D s) (D s)

/-- Base equation for `sacksRoutedIter`. -/
@[simp] theorem sacksRoutedIter_zero (r : ℕ → List ℕ) (D : ℕ → Finset ℕ) :
    sacksRoutedIter r D 0 = (∅, ∅) := by rfl

/-- Successor equation for `sacksRoutedIter`. -/
@[simp] theorem sacksRoutedIter_succ (r : ℕ → List ℕ) (D : ℕ → Finset ℕ) (s : ℕ) :
    sacksRoutedIter r D (s + 1) = SacksSplitting.step (r s) (sacksRoutedIter r D s) (D s) := by rfl

/-- Both halves of `sacksRoutedIter` remain disjoint at every finite stage. -/
theorem sacksRoutedIter_disjoint (r : ℕ → List ℕ) (D : ℕ → Finset ℕ) (s : ℕ) :
    Disjoint (sacksRoutedIter r D s).1 (sacksRoutedIter r D s).2 := by
  induction s with
  | zero => exact Finset.disjoint_empty_left _
  | succ _ ih => exact SacksSplitting.disjoint_step ih

/-- Both halves of `sacksRoutedIter` grow monotonically in the stage index. -/
theorem sacksRoutedIter_monotone (r : ℕ → List ℕ) (D : ℕ → Finset ℕ) :
    Monotone (fun s => (sacksRoutedIter r D s).1) ∧
      Monotone (fun s => (sacksRoutedIter r D s).2) :=
  ⟨monotone_nat_of_le_succ fun _ => SacksSplitting.subset_step_fst _ _ _,
    monotone_nat_of_le_succ fun _ => SacksSplitting.subset_step_snd _ _ _⟩

/-- At stage `s`, the union of the two routed halves equals the cumulative union of batches
`0, ..., s - 1`. -/
theorem sacksRoutedIter_union (r : ℕ → List ℕ) (D : ℕ → Finset ℕ) (s : ℕ) :
    (sacksRoutedIter r D s).1 ∪ (sacksRoutedIter r D s).2 = (Finset.range s).biUnion D := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sacksRoutedIter_succ, SacksSplitting.step_union, ih, Finset.range_add_one,
      Finset.biUnion_insert, Finset.union_comm]

/-- The stage limits of `sacksRoutedIter` form a disjoint partition of `⋃ s, (D s : Set ℕ)`. -/
theorem sacksRoutedLimit_disjoint_union (r : ℕ → List ℕ) (D : ℕ → Finset ℕ) :
    Disjoint (⋃ s, ((sacksRoutedIter r D s).1 : Set ℕ))
        (⋃ s, ((sacksRoutedIter r D s).2 : Set ℕ)) ∧
      (⋃ s, ((sacksRoutedIter r D s).1 : Set ℕ)) ∪
          (⋃ s, ((sacksRoutedIter r D s).2 : Set ℕ)) =
        ⋃ s, (D s : Set ℕ) := by
  have hmono := sacksRoutedIter_monotone r D
  constructor
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Set.mem_iUnion.mp hx₁ with ⟨s₁, hs₁⟩
    rcases Set.mem_iUnion.mp hx₂ with ⟨s₂, hs₂⟩
    exact Finset.disjoint_left.mp (sacksRoutedIter_disjoint r D (max s₁ s₂))
      (hmono.1 (le_max_left s₁ s₂) hs₁) (hmono.2 (le_max_right s₁ s₂) hs₂)
  · ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      · rcases Finset.mem_biUnion.mp
          ((sacksRoutedIter_union r D s) ▸ Finset.mem_union_left _ hs) with ⟨t, _, ht⟩
        exact ⟨t, ht⟩
      · rcases Finset.mem_biUnion.mp
          ((sacksRoutedIter_union r D s) ▸ Finset.mem_union_right _ hs) with ⟨t, _, ht⟩
        exact ⟨t, ht⟩
    · rintro ⟨s, hs⟩
      have hmem : x ∈ (sacksRoutedIter r D (s + 1)).1 ∪ (sacksRoutedIter r D (s + 1)).2 := by
        rw [sacksRoutedIter_union]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_self s), hs⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Or.inl ⟨s + 1, h1⟩
      · exact Or.inr ⟨s + 1, h2⟩

/-- **Maximal-Degree Sacks Splitting Bridge:** Every maximal c.e. set `M` splits as a disjoint
union `A₀ ∪ A₁ = M` of two noncomputable c.e. sets—neither simple nor maximal—whose Turing degrees
are strictly between `⊥` and `TuringDegree.ofSet M`, pairwise incomparable, and join to
`TuringDegree.ofSet M`. -/
theorem sacksSplitting_turingDegree_below_maximal {M : Set ℕ} (hM : M.IsCEMaximal) :
    ∃ A₀ A₁ : Set ℕ, REPred (· ∈ A₀) ∧ REPred (· ∈ A₁) ∧ Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = M ∧
      ¬ ComputablePred (· ∈ A₀) ∧ ¬ ComputablePred (· ∈ A₁) ∧
      ¬ A₀.Simple ∧ ¬ A₁.Simple ∧ ¬ A₀.IsCEMaximal ∧ ¬ A₁.IsCEMaximal ∧
      ⊥ < TuringDegree.ofSet A₀ ∧ TuringDegree.ofSet A₀ < TuringDegree.ofSet M ∧
      ⊥ < TuringDegree.ofSet A₁ ∧ TuringDegree.ofSet A₁ < TuringDegree.ofSet M ∧
      ¬ TuringDegree.ofSet A₀ ≤ TuringDegree.ofSet A₁ ∧
      ¬ TuringDegree.ofSet A₁ ≤ TuringDegree.ofSet A₀ ∧
      TuringDegree.ofSet A₀ ⊔ TuringDegree.ofSet A₁ = TuringDegree.ofSet M := by
  obtain ⟨A₀, A₁, hA₀, hA₁, hdisj, hunion, hnc₀, hnc₁, hn₀₁, hn₁₀, h₀M, hnM₀, h₁M, hnM₁, hjoin⟩ :=
    Set.exists_disjoint_rePred_incomparable_split hM.rePred hM.not_computablePred
  have hns := Set.not_simple_of_disjoint_not_computablePred_rePred hdisj hA₀ hA₁ hnc₀ hnc₁
  exact ⟨A₀, A₁, hA₀, hA₁, hdisj, hunion, hnc₀, hnc₁, hns.1, hns.2,
    fun hm => hns.1 hm.simple, fun hm => hns.2 hm.simple,
    bot_lt_iff_ne_bot.mpr (mt TuringDegree.ofSet_eq_bot_iff.mp hnc₀),
    lt_of_le_not_ge (TuringDegree.ofSet_le_ofSet_iff.mpr h₀M)
      (mt TuringDegree.ofSet_le_ofSet_iff.mp hnM₀),
    bot_lt_iff_ne_bot.mpr (mt TuringDegree.ofSet_eq_bot_iff.mp hnc₁),
    lt_of_le_not_ge (TuringDegree.ofSet_le_ofSet_iff.mpr h₁M)
      (mt TuringDegree.ofSet_le_ofSet_iff.mp hnM₁),
    mt TuringDegree.ofSet_le_ofSet_iff.mp hn₀₁, mt TuringDegree.ofSet_le_ofSet_iff.mp hn₁₀,
    by rw [← TuringDegree.ofSet_join]; exact TuringDegree.ofSet_eq_ofSet_iff.mpr hjoin⟩

end Computability.OraclePriorityInterop
