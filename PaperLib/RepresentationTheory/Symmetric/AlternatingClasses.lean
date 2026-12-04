module

public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import PaperLib.RepresentationTheory.Symmetric.Alternating
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Classification and Dimensions of Simple Complex Representations of Alternating Groups

This module completes Frobenius's classification of the simple finite-dimensional complex
representations `TauCeti.SimpleFDRepClasses ℂ (alternatingGroup (Fin n))` of the alternating
group $A_n = \mathrm{alternatingGroup}(\mathrm{Fin}\, n)$ for every $n \in \mathbb{N}$, together
with exact dimension and cardinality formulas:

1. **Trivial-group case (`n ≤ 1`)**: `alternatingGroup (Fin n)` is a singleton, so
   `SimpleFDRepClasses ℂ (alternatingGroup (Fin n))` is `Unique` of cardinality `1`, and its
   unique simple class (represented by `𝟙_ (FDRep ℂ (alternatingGroup (Fin n)))`) has dimension
   `1`.
2. **Partition-pair quotient (`2 ≤ n`)**: Defining `Nat.Partition.nonSelfConjPartitionSetoid n` on
   `{lam : n.Partition // lam ≠ lam.conjugate}` by `x.1 = y.1 ∨ x.1 = y.1.conjugate` yields the
   quotient `Nat.Partition.NonSelfConjPartitionPair n` of unordered conjugate pairs
   $\{\lambda, \lambda^t\}$, satisfying
   `2 * Fintype.card (Nat.Partition.NonSelfConjPartitionPair n) =`
   `Fintype.card {lam : n.Partition // lam ≠ lam.conjugate}`.
3. **Complete classification equivalence and exact dimensions (`2 ≤ n`)**: Using Frobenius's
   restriction dichotomy from `PaperLib.RepresentationTheory.Symmetric.Alternating`,
   `FDRep.altSimpleFDRepClassesEquiv hn` establishes a canonical bijection
   \[
     \mathrm{SimpleFDRepClasses}\,\mathbb{C}\,A_n
     \simeq \mathrm{NonSelfConjPartitionPair}\,n
       \oplus \bigl(\{\lambda \vdash n : \lambda^t = \lambda\} \times \mathrm{Bool}\bigr).
   \]
   Non-self-conjugate classes `Sum.inl (Quotient.mk _ lam)` have dimension
   `Module.finrank ℚ (spechtModule (R := ℚ) lam.1)`
   (`= standardCount (YoungDiagram.ofPartition lam.1)`), while each self-conjugate summand
   `Sum.inr ⟨lam, b⟩` has doubled dimension
   `2 * finrank = Module.finrank ℚ (spechtModule (R := ℚ) lam.1)`
   (`= standardCount (YoungDiagram.ofPartition lam.1)`).
4. **Class counts and concrete witnesses (`n = 1` and `n = 3`)**: For `n ≥ 2`,
   `2 * Nat.card (SimpleFDRepClasses ℂ (alternatingGroup (Fin n)))` equals
   `Fintype.card n.Partition + 3 * Fintype.card {lam : n.Partition // lam.conjugate = lam}`.
   Explicit witnesses verify that $A_1$ has `1` simple class of dimension `1` and $A_3$ has `3`
   simple classes, all of dimension `1`.

## Main declarations

* `FDRep.instUniqueSimpleFDRepClassesAlternatingOfLeOne`,
  `FDRep.card_simpleFDRepClasses_alternating_of_le_one`,
  `FDRep.finrank_simpleFDRepClasses_alternating_of_le_one`: complete classification for `n ≤ 1`.
* `Nat.Partition.nonSelfConjPartitionSetoid`, `Nat.Partition.NonSelfConjPartitionPair`,
  `Nat.Partition.two_mul_card_nonSelfConjPartitionPair`: conjugate-pair quotient and 2-to-1 count.
* `FDRep.simple_resAlternating_spechtModuleℂ_of_ne_conjugate`,
  `FDRep.instSimpleResAlternatingSpechtModuleℂ`, `FDRep.resAltSimpleClass`,
  `FDRep.resAltSimpleClass_def`, `FDRep.resAltSimpleClass_finrank`,
  `FDRep.altSimpleFDRepClassesEquiv`, `FDRep.altSimpleFDRepClassesEquiv_symm_inl`,
  `FDRep.finrank_altSimpleFDRepClassesEquiv_symm_inl`,
  `FDRep.finrank_altSimpleFDRepClassesEquiv_symm_inl_eq_standardCount`,
  `FDRep.finrank_altSimpleFDRepClassesEquiv_symm_inr`,
  `FDRep.finrank_altSimpleFDRepClassesEquiv_symm_inr_eq_standardCount`,
  `FDRep.finrank_altSimpleFDRepClassesEquiv_symm_inr_eq_div`,
  `FDRep.card_simpleFDRepClasses_alternating_of_two_le`,
  `FDRep.two_mul_card_simpleFDRepClasses_alternating_of_two_le`: complete classification
  equivalence, exact dimensions, and cardinality laws for `2 ≤ n`.
* `FDRep.card_simpleFDRepClasses_alternating_one`,
  `FDRep.finrank_simpleFDRepClasses_alternating_one`,
  `Nat.Partition.card_nonSelfConjPartitionPair_three`, `Nat.Partition.card_selfConjPartition_three`,
  `FDRep.card_simpleFDRepClasses_alternating_three`,
  `FDRep.finrank_simpleFDRepClasses_alternating_three`: concrete witnesses on `n = 1` and `n = 3`.
-/

public section

/-! ### Non-Self-Conjugate Partition-Pair Quotient -/

namespace Nat.Partition

/-- The equivalence relation on non-self-conjugate partitions of `n` identifying each partition
with its conjugate transpose. -/
@[expose]
def nonSelfConjPartitionSetoid (n : ℕ) :
    Setoid {lam : n.Partition // lam ≠ lam.conjugate} where
  r x y := x.1 = y.1 ∨ x.1 = y.1.conjugate
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := fun {x y} h ↦ by
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, conjugate_conjugate])
    trans := fun {x y z} hxy hyz ↦ by
      rcases hxy with h1 | h1 <;> rcases hyz with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
      · exact Or.inr (by rw [h1, h2])
      · exact Or.inl (by rw [h1, h2, conjugate_conjugate])
  }

/-- Characterization of the relation in `Nat.Partition.nonSelfConjPartitionSetoid n`. -/
@[simp, grind =]
theorem nonSelfConjPartitionSetoid_r_iff {n : ℕ}
    (x y : {lam : n.Partition // lam ≠ lam.conjugate}) :
    (nonSelfConjPartitionSetoid n).r x y ↔ x.1 = y.1 ∨ x.1 = y.1.conjugate :=
  Iff.rfl

instance instDecidableRelNonSelfConjPartitionSetoid (n : ℕ) :
    DecidableRel (nonSelfConjPartitionSetoid n).r :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∨ x.1 = y.1.conjugate))

/-- The quotient of non-self-conjugate partitions of `n` by conjugation, representing unordered
conjugate pairs $\{\lambda, \lambda^t\}$ with $\lambda \ne \lambda^t$. -/
abbrev NonSelfConjPartitionPair (n : ℕ) : Type :=
  Quotient (nonSelfConjPartitionSetoid n)

instance instDecidableEqNonSelfConjPartitionPair (n : ℕ) :
    DecidableEq (NonSelfConjPartitionPair n) :=
  @Quotient.decidableEq _ (nonSelfConjPartitionSetoid n)
    (instDecidableRelNonSelfConjPartitionSetoid n)

noncomputable instance instFintypeNonSelfConjPartitionPair (n : ℕ) :
    Fintype (NonSelfConjPartitionPair n) :=
  Fintype.ofSurjective (Quotient.mk (nonSelfConjPartitionSetoid n)) Quotient.mk_surjective

/-- Two non-self-conjugate partitions represent the same pair in `NonSelfConjPartitionPair n` if
and only if they are equal or conjugate. -/
@[simp, grind =]
theorem nonSelfConjPartitionPair_mk_eq_mk_iff {n : ℕ}
    (x y : {lam : n.Partition // lam ≠ lam.conjugate}) :
    (Quotient.mk (nonSelfConjPartitionSetoid n) x : NonSelfConjPartitionPair n) =
        Quotient.mk (nonSelfConjPartitionSetoid n) y ↔
      x.1 = y.1 ∨ x.1 = y.1.conjugate :=
  @Quotient.eq _ (nonSelfConjPartitionSetoid n) x y

private theorem conjugate_ne_conjugate_conjugate {n : ℕ}
    {lam : n.Partition} (hlam : lam ≠ lam.conjugate) :
    lam.conjugate ≠ lam.conjugate.conjugate := by
  rw [_root_.Nat.Partition.conjugate_conjugate]
  exact hlam.symm

private def fiberEquivBool {n : ℕ} (a : {lam : n.Partition // lam ≠ lam.conjugate}) :
    Bool ≃ {x : {lam : n.Partition // lam ≠ lam.conjugate} //
      (Quotient.mk (nonSelfConjPartitionSetoid n) x : NonSelfConjPartitionPair n) =
        Quotient.mk (nonSelfConjPartitionSetoid n) a} where
  toFun b := if b then
    ⟨⟨a.1.conjugate, conjugate_ne_conjugate_conjugate a.2⟩,
      Quotient.sound (Or.inr rfl)⟩
    else ⟨a, rfl⟩
  invFun x := decide (x.1.1 ≠ a.1)
  left_inv b := by
    cases b <;> simp [a.2.symm]
  right_inv x := by
    rcases (nonSelfConjPartitionPair_mk_eq_mk_iff x.1 a).mp x.2 with h | h
    · simp [h, Subtype.ext_iff]
    · have hne : a.1.conjugate ≠ a.1 := a.2.symm
      simp [Subtype.ext_iff, h, hne]

/-- Each equivalence class in `NonSelfConjPartitionPair n` has cardinality `2`, so
`2 * Fintype.card (NonSelfConjPartitionPair n)` equals
`Fintype.card {lam : n.Partition // lam ≠ lam.conjugate}`. -/
theorem two_mul_card_nonSelfConjPartitionPair (n : ℕ) :
    2 * Fintype.card (NonSelfConjPartitionPair n) =
      Fintype.card {lam : n.Partition // lam ≠ lam.conjugate} := by
  have hfiber : ∀ q : NonSelfConjPartitionPair n,
      Fintype.card {x : {lam : n.Partition // lam ≠ lam.conjugate} //
        Quotient.mk (nonSelfConjPartitionSetoid n) x = q} = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a =>
      rw [← Fintype.card_congr (fiberEquivBool a), Fintype.card_bool]
  rw [← Fintype.card_congr
      (Equiv.sigmaFiberEquiv (Quotient.mk (nonSelfConjPartitionSetoid n))),
    Fintype.card_sigma]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Counting all partitions of `n` by splitting into non-self-conjugate conjugate pairs and
self-conjugate partitions. -/
theorem card_partition_eq_two_mul_add (n : ℕ) :
    Fintype.card n.Partition =
      2 * Fintype.card (NonSelfConjPartitionPair n) +
        Fintype.card {lam : n.Partition // lam.conjugate = lam} := by
  have hsplit : n.Partition ≃
      {lam : n.Partition // lam ≠ lam.conjugate} ⊕
        {lam : n.Partition // lam.conjugate = lam} :=
    { toFun := fun lam ↦ if h : lam.conjugate = lam then Sum.inr ⟨lam, h⟩ else
        Sum.inl ⟨lam, fun h' ↦ h h'.symm⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun lam ↦ by by_cases h : lam.conjugate = lam <;> simp [h]
      right_inv := by
        rintro (⟨lam, h⟩ | ⟨lam, h⟩)
        · simp [Ne.symm h]
        · simp [h] }
  rw [Fintype.card_congr hsplit, Fintype.card_sum, two_mul_card_nonSelfConjPartitionPair]

end Nat.Partition

namespace FDRep

open Nat.Partition TauCeti CategoryTheory CategoryTheory.Limits MonoidalCategory Module

/-! ### Trivial Alternating Groups (`n ≤ 1`) -/

section TrivialAlternating

private theorem subsingleton_conjClasses_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    Subsingleton (ConjClasses G) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
  obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
  rw [Subsingleton.elim x y]

/-- When `n ≤ 1`, `alternatingGroup (Fin n)` is trivial, so there is a unique isomorphism class of
simple complex representations, represented by the monoidal unit `𝟙_`. -/
@[instance_reducible]
noncomputable def instUniqueSimpleFDRepClassesAlternatingOfLeOne {n : ℕ} (hn : n ≤ 1) :
    Unique (SimpleFDRepClasses ℂ (alternatingGroup (Fin n))) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have : Subsingleton (ConjClasses (alternatingGroup (Fin n))) :=
    subsingleton_conjClasses_of_subsingleton
  have : Unique (ConjClasses (alternatingGroup (Fin n))) :=
    ⟨⟨ConjClasses.mk 1⟩, fun a ↦ Subsingleton.elim a _⟩
  have : NeZero (Nat.card (alternatingGroup (Fin n)) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hle : Nat.card (SimpleFDRepClasses ℂ (alternatingGroup (Fin n))) ≤ 1 :=
    card_simpleFDRepClasses_le_card_conjClasses.trans Nat.card_unique.le
  let _ := Fintype.ofFinite (SimpleFDRepClasses ℂ (alternatingGroup (Fin n)))
  have hcard : Fintype.card (SimpleFDRepClasses ℂ (alternatingGroup (Fin n))) ≤ 1 := by
    rwa [← Nat.card_eq_fintype_card]
  have hsub : Subsingleton (SimpleFDRepClasses ℂ (alternatingGroup (Fin n))) :=
    ⟨fun a b ↦ Finset.card_le_one.mp
      (by simpa only [Finset.card_univ] using hcard) a (Finset.mem_univ a) b (Finset.mem_univ b)⟩
  exact {
    default := SimpleFDRepClasses.mk (𝟙_ (FDRep ℂ (alternatingGroup (Fin n))))
    uniq := fun S ↦ hsub.elim S _
  }

/-- For `n ≤ 1`, the default element of `instUniqueSimpleFDRepClassesAlternatingOfLeOne hn` is the
class of the monoidal unit `𝟙_ (FDRep ℂ (alternatingGroup (Fin n)))`. -/
@[simp]
theorem instUniqueSimpleFDRepClassesAlternatingOfLeOne_default {n : ℕ} (hn : n ≤ 1) :
    (instUniqueSimpleFDRepClassesAlternatingOfLeOne hn).default =
      SimpleFDRepClasses.mk (𝟙_ (FDRep ℂ (alternatingGroup (Fin n)))) :=
  (rfl)

/-- For `n ≤ 1`, there is exactly `1` simple complex isomorphism class of `alternatingGroup (Fin n)`
(in `Nat.card`). -/
theorem card_simpleFDRepClasses_alternating_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Nat.card (SimpleFDRepClasses ℂ (alternatingGroup (Fin n))) = 1 := by
  let _ := instUniqueSimpleFDRepClassesAlternatingOfLeOne hn
  exact Nat.card_unique

/-- For `n ≤ 1`, every simple complex representation class of `alternatingGroup (Fin n)` has
dimension `1`. -/
theorem finrank_simpleFDRepClasses_alternating_of_le_one {n : ℕ} (hn : n ≤ 1)
    (S : SimpleFDRepClasses ℂ (alternatingGroup (Fin n))) : S.finrank = 1 := by
  let _ := instUniqueSimpleFDRepClassesAlternatingOfLeOne hn
  rw [Subsingleton.elim S (instUniqueSimpleFDRepClassesAlternatingOfLeOne hn).default,
    instUniqueSimpleFDRepClassesAlternatingOfLeOne_default, SimpleFDRepClasses.finrank_mk]
  exact Module.finrank_self ℂ

end TrivialAlternating

/-! ### Classification and Dimensions of `SimpleFDRepClasses ℂ A_n` for `2 ≤ n` -/

section ClassificationTwoLe

/-- For any non-self-conjugate partition `lam`, the restriction of `spechtModuleℂ lam.1` to the
alternating group $A_n$ is simple. -/
theorem simple_resAlternating_spechtModuleℂ_of_ne_conjugate {n : ℕ}
    (lam : {lam : n.Partition // lam ≠ lam.conjugate}) :
    Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1)) :=
  (simple_resAlternating_spechtModuleℂ_iff lam.1).mpr (Or.inr lam.2)

/-- Scoped `Simple` instance for `(alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1)` on a
non-self-conjugate partition `lam`. -/
scoped instance instSimpleResAlternatingSpechtModuleℂ {n : ℕ}
    (lam : {lam : n.Partition // lam ≠ lam.conjugate}) :
    Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1)) :=
  simple_resAlternating_spechtModuleℂ_of_ne_conjugate lam

/-- The simple isomorphism class in `SimpleFDRepClasses ℂ (alternatingGroup (Fin n))` obtained by
restricting `spechtModuleℂ lam.1` for a non-self-conjugate partition `lam`. -/
noncomputable def resAltSimpleClass {n : ℕ}
    (lam : {lam : n.Partition // lam ≠ lam.conjugate}) :
    SimpleFDRepClasses ℂ (alternatingGroup (Fin n)) :=
  SimpleFDRepClasses.mk ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1))

/-- Definitional formula for `resAltSimpleClass`. -/
theorem resAltSimpleClass_def {n : ℕ}
    (lam : {lam : n.Partition // lam ≠ lam.conjugate}) :
    resAltSimpleClass lam =
      @SimpleFDRepClasses.mk ℂ (alternatingGroup (Fin n)) _ _
        ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1))
        (simple_resAlternating_spechtModuleℂ_of_ne_conjugate lam) := by
  rfl

/-- Dimension of `resAltSimpleClass lam` over `ℂ`. -/
@[simp, grind =]
theorem resAltSimpleClass_finrank {n : ℕ}
    (lam : {lam : n.Partition // lam ≠ lam.conjugate}) :
    (resAltSimpleClass lam).finrank = Module.finrank ℚ (spechtModule (R := ℚ) lam.1) := by
  rw [resAltSimpleClass, SimpleFDRepClasses.finrank_mk]
  exact finrank_spechtModuleℂ lam.1

private noncomputable def cliffordWPlus {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) :
    FDRep ℂ (alternatingGroup (Fin n)) :=
  Classical.choose (exists_clifford_splitting_resAlternating_spechtModuleℂ hn lam.2)

private noncomputable def cliffordWMinus {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) :
    FDRep ℂ (alternatingGroup (Fin n)) :=
  Classical.choose (Classical.choose_spec
    (exists_clifford_splitting_resAlternating_spechtModuleℂ hn lam.2))

private theorem clifford_splitting_spec {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) :
    Simple (cliffordWPlus hn lam) ∧ Simple (cliffordWMinus hn lam) ∧
      Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1) ≅
        cliffordWPlus hn lam ⊞ cliffordWMinus hn lam) ∧
      IsEmpty (cliffordWPlus hn lam ≅ cliffordWMinus hn lam) ∧
      (∀ s : Equiv.Perm (Fin n), s ∉ alternatingGroup (Fin n) →
        Nonempty (conjNormalFDRep s (cliffordWPlus hn lam) ≅ cliffordWMinus hn lam)) ∧
      2 * Module.finrank ℂ (cliffordWPlus hn lam) =
        Module.finrank ℚ (spechtModule (R := ℚ) lam.1) ∧
      2 * Module.finrank ℂ (cliffordWMinus hn lam) =
        Module.finrank ℚ (spechtModule (R := ℚ) lam.1) :=
  Classical.choose_spec (Classical.choose_spec
    (exists_clifford_splitting_resAlternating_spechtModuleℂ hn lam.2))

private noncomputable def cliffordSummand {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) (b : Bool) :
    FDRep ℂ (alternatingGroup (Fin n)) :=
  if b then cliffordWMinus hn lam else cliffordWPlus hn lam

private theorem simple_cliffordSummand {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) (b : Bool) :
    Simple (cliffordSummand hn lam b) := by
  have h := clifford_splitting_spec hn lam
  cases b
  · exact h.1
  · exact h.2.1

private theorem exists_split_hom_cliffordSummand {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) (b : Bool) :
    ∃ (ι : cliffordSummand hn lam b ⟶
        (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1))
      (π : (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1) ⟶
        cliffordSummand hn lam b),
      ι ≫ π = 𝟙 (cliffordSummand hn lam b) := by
  obtain ⟨iso⟩ := (clifford_splitting_spec hn lam).2.2.1
  cases b
  · refine ⟨biprod.inl ≫ iso.inv, iso.hom ≫ biprod.fst, ?_⟩
    simp [cliffordSummand]
  · refine ⟨biprod.inr ≫ iso.inv, iso.hom ≫ biprod.snd, ?_⟩
    simp [cliffordSummand]

private theorem two_mul_finrank_cliffordSummand {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) (b : Bool) :
    2 * Module.finrank ℂ (cliffordSummand hn lam b) =
      Module.finrank ℚ (spechtModule (R := ℚ) lam.1) := by
  have h := clifford_splitting_spec hn lam
  cases b
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2

private noncomputable def altFromIndex {n : ℕ} (hn : 2 ≤ n) :
    NonSelfConjPartitionPair n ⊕ ({lam : n.Partition // lam.conjugate = lam} × Bool) →
      SimpleFDRepClasses ℂ (alternatingGroup (Fin n))
  | Sum.inl q =>
    Quotient.lift resAltSimpleClass (fun x y h ↦ by
      let _ : Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ x.1)) :=
        (simple_resAlternating_spechtModuleℂ_iff x.1).mpr (Or.inr x.2)
      let _ : Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ y.1)) :=
        (simple_resAlternating_spechtModuleℂ_iff y.1).mpr (Or.inr y.2)
      exact (SimpleFDRepClasses.mk_eq_mk_iff _ _).mpr
        ((nonempty_iso_resAlternating_spechtModuleℂ_iff x.1 y.1).mpr h)) q
  | Sum.inr ⟨lam, b⟩ =>
    let _ : Simple (cliffordSummand hn lam b) := simple_cliffordSummand hn lam b
    SimpleFDRepClasses.mk (cliffordSummand hn lam b)

private theorem simple_id_ne_zero {k G : Type*} [Field k] [Monoid G]
    (X : FDRep k G) [Simple X] : (𝟙 X : X ⟶ X) ≠ 0 := by
  have hmono : Mono (𝟙 X : X ⟶ X) := inferInstance
  exact (Simple.mono_isIso_iff_nonzero (𝟙 X)).mp inferInstance

private theorem finrank_hom_res_pos_of_iso_cliffordSummand {n : ℕ} (hn : 2 ≤ n)
    {X : FDRep ℂ (alternatingGroup (Fin n))} [Simple X]
    {lam : {lam : n.Partition // lam.conjugate = lam}} {b : Bool}
    (e : X ≅ cliffordSummand hn lam b) :
    0 < Module.finrank ℂ (X ⟶ (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1)) := by
  obtain ⟨ι, π, hιπ⟩ := exists_split_hom_cliffordSummand hn lam b
  rw [Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨e.hom ≫ ι, fun h0 ↦ simple_id_ne_zero X ?_⟩
  calc
    (𝟙 X : X ⟶ X) = e.hom ≫ 𝟙 (cliffordSummand hn lam b) ≫ e.inv := by simp
    _ = e.hom ≫ (ι ≫ π) ≫ e.inv := by rw [hιπ]
    _ = (e.hom ≫ ι) ≫ π ≫ e.inv := by simp [Category.assoc]
    _ = 0 := by rw [h0, zero_comp]

private theorem finrank_hom_cliffordSummand_res_pos_of_iso {n : ℕ} (hn : 2 ≤ n)
    {lam₁ lam₂ : {lam : n.Partition // lam.conjugate = lam}} {b₁ b₂ : Bool}
    (e : cliffordSummand hn lam₁ b₁ ≅ cliffordSummand hn lam₂ b₂) :
    0 < Module.finrank ℂ ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam₁.1) ⟶
      (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam₂.1)) := by
  let _ := simple_cliffordSummand hn lam₁ b₁
  obtain ⟨ι₁, π₁, hιπ₁⟩ := exists_split_hom_cliffordSummand hn lam₁ b₁
  obtain ⟨ι₂, π₂, hιπ₂⟩ := exists_split_hom_cliffordSummand hn lam₂ b₂
  rw [Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨π₁ ≫ e.hom ≫ ι₂, fun h0 ↦ simple_id_ne_zero (cliffordSummand hn lam₁ b₁) ?_⟩
  calc
    (𝟙 (cliffordSummand hn lam₁ b₁) : _ ⟶ _)
        = 𝟙 _ ≫ e.hom ≫ 𝟙 _ ≫ e.inv := by simp
    _ = (ι₁ ≫ π₁) ≫ e.hom ≫ (ι₂ ≫ π₂) ≫ e.inv := by rw [hιπ₁, hιπ₂]
    _ = ι₁ ≫ (π₁ ≫ e.hom ≫ ι₂) ≫ π₂ ≫ e.inv := by simp [Category.assoc]
    _ = 0 := by rw [h0, zero_comp, comp_zero]

private theorem altFromIndex_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (altFromIndex hn) := by
  rintro (q₁ | ⟨lam₁, b₁⟩) (q₂ | ⟨lam₂, b₂⟩) h
  · induction q₁ using Quotient.inductionOn with | _ x =>
    induction q₂ using Quotient.inductionOn with | _ y =>
    let _ : Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ x.1)) :=
      (simple_resAlternating_spechtModuleℂ_iff x.1).mpr (Or.inr x.2)
    let _ : Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ y.1)) :=
      (simple_resAlternating_spechtModuleℂ_iff y.1).mpr (Or.inr y.2)
    change resAltSimpleClass x = resAltSimpleClass y at h
    rw [resAltSimpleClass, resAltSimpleClass, SimpleFDRepClasses.mk_eq_mk_iff,
      nonempty_iso_resAlternating_spechtModuleℂ_iff] at h
    exact congrArg Sum.inl (Quotient.sound h)
  · induction q₁ using Quotient.inductionOn with | _ x =>
    let _ : Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ x.1)) :=
      (simple_resAlternating_spechtModuleℂ_iff x.1).mpr (Or.inr x.2)
    let _ := simple_cliffordSummand hn lam₂ b₂
    change resAltSimpleClass x = SimpleFDRepClasses.mk (cliffordSummand hn lam₂ b₂) at h
    rw [resAltSimpleClass, SimpleFDRepClasses.mk_eq_mk_iff] at h
    obtain ⟨e⟩ := h
    have hpos := finrank_hom_res_pos_of_iso_cliffordSummand hn e
    rw [finrank_hom_resAlternating_spechtModuleℂ hn x.1 lam₂.1, lam₂.2] at hpos
    have hxeq : x.1 = lam₂.1 := by
      by_contra hne
      rw [ite_eq_right hne] at hpos
      omega
    exact absurd (by rw [hxeq, lam₂.2]) x.2
  · induction q₂ using Quotient.inductionOn with | _ y =>
    let _ : Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ y.1)) :=
      (simple_resAlternating_spechtModuleℂ_iff y.1).mpr (Or.inr y.2)
    let _ := simple_cliffordSummand hn lam₁ b₁
    change SimpleFDRepClasses.mk (cliffordSummand hn lam₁ b₁) = resAltSimpleClass y at h
    rw [resAltSimpleClass, SimpleFDRepClasses.mk_eq_mk_iff] at h
    obtain ⟨e⟩ := h
    have hpos := finrank_hom_res_pos_of_iso_cliffordSummand hn e.symm
    rw [finrank_hom_resAlternating_spechtModuleℂ hn y.1 lam₁.1, lam₁.2] at hpos
    have hyeq : y.1 = lam₁.1 := by
      by_contra hne
      rw [ite_eq_right hne] at hpos
      omega
    exact absurd (by rw [hyeq, lam₁.2]) y.2
  · let _ := simple_cliffordSummand hn lam₁ b₁
    let _ := simple_cliffordSummand hn lam₂ b₂
    change SimpleFDRepClasses.mk (cliffordSummand hn lam₁ b₁) =
      SimpleFDRepClasses.mk (cliffordSummand hn lam₂ b₂) at h
    rw [SimpleFDRepClasses.mk_eq_mk_iff] at h
    obtain ⟨e⟩ := h
    have hpos := finrank_hom_cliffordSummand_res_pos_of_iso hn e
    rw [finrank_hom_resAlternating_spechtModuleℂ hn lam₁.1 lam₂.1, lam₂.2] at hpos
    have hlameq : lam₁ = lam₂ := Subtype.ext <| by
      by_contra hne
      rw [ite_eq_right hne] at hpos
      omega
    subst hlameq
    have hdisj := (clifford_splitting_spec hn lam₁).2.2.2.1
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (hdisj.elim e)
    · exact False.elim (hdisj.elim e.symm)
    · rfl

private theorem altFromIndex_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (altFromIndex hn) := by
  refine SimpleFDRepClasses.ind fun X hX ↦ ?_
  let _ := hX
  have : NeZero (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hXpos : 0 < Module.finrank ℂ X := by
    have : Nontrivial X := (FDRep.isIrreducible_of_simple X).nontrivial
    exact Module.finrank_pos
  have hindpos : 0 < Module.finrank ℂ (indFDRep X) := by
    rw [finrank_indFDRep]
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    rw [alternatingGroup.index_eq_two]
    omega
  have hindnontriv : Nontrivial (indFDRep X) :=
    Module.nontrivial_of_finrank_pos hindpos
  obtain ⟨ι, hι, f, hf, hbp, ⟨iso⟩⟩ := FDRep.exists_biproduct_simples (indFDRep X)
  have hnonempty : Nonempty ι := by
    rw [← not_isEmpty_iff]
    intro hempty
    have hid0 : (𝟙 (⨁ f) : ⨁ f ⟶ ⨁ f) = 0 :=
      biproduct.hom_ext (𝟙 (⨁ f)) 0 (fun i ↦ IsEmpty.elim hempty i)
    have hX0 : (𝟙 (indFDRep X) : indFDRep X ⟶ indFDRep X) = 0 := by
      calc
        (𝟙 (indFDRep X) : indFDRep X ⟶ indFDRep X) = iso.hom ≫ 𝟙 (⨁ f) ≫ iso.inv := by simp
        _ = 0 := by rw [hid0, zero_comp, comp_zero]
    obtain ⟨v, hv⟩ := exists_ne (0 : indFDRep X)
    exact hv (by simpa using congrArg (fun m : indFDRep X ⟶ indFDRep X ↦ m.hom.hom.hom v) hX0)
  obtain ⟨i₀⟩ := hnonempty
  let _ := hf i₀
  obtain ⟨lam, ⟨elam⟩, -⟩ := existsUnique_nonempty_iso_spechtModuleℂ (f i₀)
  let phi : spechtModuleℂ lam ⟶ indFDRep X := elam.inv ≫ biproduct.ι f i₀ ≫ iso.inv
  have hphi : phi ≠ 0 := fun h0 ↦ simple_id_ne_zero (spechtModuleℂ lam) <| by
    calc
      (𝟙 (spechtModuleℂ lam) : _ ⟶ _)
          = elam.inv ≫ (biproduct.ι f i₀ ≫ biproduct.π f i₀) ≫ elam.hom := by simp
      _ = (elam.inv ≫ biproduct.ι f i₀ ≫ (iso.inv ≫ iso.hom) ≫ biproduct.π f i₀) ≫ elam.hom := by
        simp
      _ = phi ≫ iso.hom ≫ biproduct.π f i₀ ≫ elam.hom := by
        simp only [phi, Category.assoc]
      _ = 0 := by rw [h0, zero_comp]
  let psi : (alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ⟶ X :=
    (FDRep.resIndFDRepHomEquiv X (spechtModuleℂ lam)).symm phi
  have hpsi : psi ≠ 0 := by
    intro h0
    apply hphi
    rw [← (FDRep.resIndFDRepHomEquiv X (spechtModuleℂ lam)).apply_symm_apply phi]
    change (FDRep.resIndFDRepHomEquiv X (spechtModuleℂ lam)) psi = 0
    rw [h0, map_zero]
  by_cases hconj : lam ≠ lam.conjugate
  · let _ : Simple ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam)) :=
      (simple_resAlternating_spechtModuleℂ_iff lam).mpr (Or.inr hconj)
    have : IsIso psi := isIso_of_hom_simple hpsi
    refine ⟨Sum.inl (Quotient.mk (nonSelfConjPartitionSetoid n) ⟨lam, hconj⟩), ?_⟩
    change resAltSimpleClass ⟨lam, hconj⟩ = SimpleFDRepClasses.mk X
    rw [resAltSimpleClass, SimpleFDRepClasses.mk_eq_mk_iff]
    exact ⟨asIso psi⟩
  · have hsc : lam.conjugate = lam := (not_ne_iff.mp hconj).symm
    let lam' : {mu : n.Partition // mu.conjugate = mu} := ⟨lam, hsc⟩
    have hsplit := clifford_splitting_spec hn lam'
    let _ := hsplit.1
    let _ := hsplit.2.1
    obtain ⟨iso_split⟩ := hsplit.2.2.1
    let psi' : cliffordWPlus hn lam' ⊞ cliffordWMinus hn lam' ⟶ X := iso_split.inv ≫ psi
    have hpsi' : psi' ≠ 0 := fun h0 ↦ hpsi <| by
      calc
        psi = iso_split.hom ≫ iso_split.inv ≫ psi := by simp
        _ = iso_split.hom ≫ psi' := rfl
        _ = 0 := by rw [h0, comp_zero]
    by_cases hl : biprod.inl ≫ psi' = 0
    · have hr : biprod.inr ≫ psi' ≠ 0 := fun hr ↦ hpsi' (biprod.hom_ext' _ _ (by simpa) (by simpa))
      have : IsIso (biprod.inr ≫ psi') := isIso_of_hom_simple hr
      refine ⟨Sum.inr ⟨lam', true⟩, ?_⟩
      change SimpleFDRepClasses.mk (cliffordWMinus hn lam') = SimpleFDRepClasses.mk X
      rw [SimpleFDRepClasses.mk_eq_mk_iff]
      exact ⟨asIso (biprod.inr ≫ psi')⟩
    · have : IsIso (biprod.inl ≫ psi') := isIso_of_hom_simple hl
      refine ⟨Sum.inr ⟨lam', false⟩, ?_⟩
      change SimpleFDRepClasses.mk (cliffordWPlus hn lam') = SimpleFDRepClasses.mk X
      rw [SimpleFDRepClasses.mk_eq_mk_iff]
      exact ⟨asIso (biprod.inl ≫ psi')⟩

/-- **Frobenius's classification of simple complex representations of $A_n$ (`2 ≤ n`)**:
the simple isomorphism classes `SimpleFDRepClasses ℂ (alternatingGroup (Fin n))` are in canonical
bijection with unordered conjugate pairs of non-self-conjugate partitions of `n`, together with two
conjugate constituents for each self-conjugate partition of `n`. -/
noncomputable def altSimpleFDRepClassesEquiv {n : ℕ} (hn : 2 ≤ n) :
    SimpleFDRepClasses ℂ (alternatingGroup (Fin n)) ≃
      NonSelfConjPartitionPair n ⊕ ({lam : n.Partition // lam.conjugate = lam} × Bool) :=
  (Equiv.ofBijective (altFromIndex hn)
    ⟨altFromIndex_injective hn, altFromIndex_surjective hn⟩).symm

/-- Evaluating `(altSimpleFDRepClassesEquiv hn).symm` on a non-self-conjugate partition pair
recovers `resAltSimpleClass lam`, the isomorphism class of the restricted complex Specht module. -/
@[simp, grind =]
theorem altSimpleFDRepClassesEquiv_symm_inl {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam ≠ lam.conjugate}) :
    (altSimpleFDRepClassesEquiv hn).symm
        (Sum.inl (Quotient.mk (nonSelfConjPartitionSetoid n) lam)) =
      resAltSimpleClass lam := by
  rfl

/-- On a non-self-conjugate partition pair `Sum.inl (Quotient.mk _ lam)`, the dimension of the
corresponding simple `ℂ[A_n]`-module equals the rational Specht dimension
`Module.finrank ℚ (spechtModule (R := ℚ) lam.1)`. -/
theorem finrank_altSimpleFDRepClassesEquiv_symm_inl {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam ≠ lam.conjugate}) :
    ((altSimpleFDRepClassesEquiv hn).symm
        (Sum.inl (Quotient.mk (nonSelfConjPartitionSetoid n) lam))).finrank =
      Module.finrank ℚ (spechtModule (R := ℚ) lam.1) := by
  rw [altSimpleFDRepClassesEquiv_symm_inl, resAltSimpleClass_finrank]

/-- On a non-self-conjugate partition pair `Sum.inl (Quotient.mk _ lam)`, the dimension of the
corresponding simple `ℂ[A_n]`-module equals `standardCount (YoungDiagram.ofPartition lam.1)`. -/
theorem finrank_altSimpleFDRepClassesEquiv_symm_inl_eq_standardCount {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam ≠ lam.conjugate}) :
    ((altSimpleFDRepClassesEquiv hn).symm
        (Sum.inl (Quotient.mk (nonSelfConjPartitionSetoid n) lam))).finrank =
      standardCount (YoungDiagram.ofPartition lam.1) := by
  rw [finrank_altSimpleFDRepClassesEquiv_symm_inl, finrank_spechtModule]

/-- On a self-conjugate constituent `Sum.inr ⟨lam, b⟩`, twice the dimension of the corresponding
simple `ℂ[A_n]`-module equals `Module.finrank ℚ (spechtModule (R := ℚ) lam.1)`. -/
@[simp, grind =]
theorem finrank_altSimpleFDRepClassesEquiv_symm_inr {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) (b : Bool) :
    2 * ((altSimpleFDRepClassesEquiv hn).symm (Sum.inr ⟨lam, b⟩)).finrank =
      Module.finrank ℚ (spechtModule (R := ℚ) lam.1) := by
  let _ := simple_cliffordSummand hn lam b
  change 2 * (SimpleFDRepClasses.mk (cliffordSummand hn lam b)).finrank = _
  rw [SimpleFDRepClasses.finrank_mk]
  exact two_mul_finrank_cliffordSummand hn lam b

/-- On a self-conjugate constituent `Sum.inr ⟨lam, b⟩`, twice the dimension of the corresponding
simple `ℂ[A_n]`-module equals `standardCount (YoungDiagram.ofPartition lam.1)`. -/
theorem finrank_altSimpleFDRepClassesEquiv_symm_inr_eq_standardCount {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) (b : Bool) :
    2 * ((altSimpleFDRepClassesEquiv hn).symm (Sum.inr ⟨lam, b⟩)).finrank =
      standardCount (YoungDiagram.ofPartition lam.1) := by
  rw [finrank_altSimpleFDRepClassesEquiv_symm_inr, finrank_spechtModule]

/-- On a self-conjugate constituent `Sum.inr ⟨lam, b⟩`, the dimension of the corresponding simple
`ℂ[A_n]`-module equals `standardCount (YoungDiagram.ofPartition lam.1) / 2`. -/
theorem finrank_altSimpleFDRepClassesEquiv_symm_inr_eq_div {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) (b : Bool) :
    ((altSimpleFDRepClassesEquiv hn).symm (Sum.inr ⟨lam, b⟩)).finrank =
      standardCount (YoungDiagram.ofPartition lam.1) / 2 := by
  have h := finrank_altSimpleFDRepClassesEquiv_symm_inr_eq_standardCount hn lam b
  omega

/-- Clifford-splitting characterization of the two simple classes
`(altSimpleFDRepClassesEquiv hn).symm (Sum.inr ⟨lam, false⟩)` and
`(altSimpleFDRepClassesEquiv hn).symm (Sum.inr ⟨lam, true⟩)` attached to a self-conjugate
partition `lam` for `2 ≤ n`. -/
theorem exists_clifford_splitting_altSimpleFDRepClassesEquiv {n : ℕ} (hn : 2 ≤ n)
    (lam : {lam : n.Partition // lam.conjugate = lam}) :
    ∃ Wplus Wminus : FDRep ℂ (alternatingGroup (Fin n)),
      ∃ (_ : Simple Wplus) (_ : Simple Wminus),
        SimpleFDRepClasses.mk Wplus = (altSimpleFDRepClassesEquiv hn).symm (Sum.inr ⟨lam, false⟩) ∧
        SimpleFDRepClasses.mk Wminus = (altSimpleFDRepClassesEquiv hn).symm (Sum.inr ⟨lam, true⟩) ∧
        Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam.1) ≅ Wplus ⊞ Wminus) ∧
        IsEmpty (Wplus ≅ Wminus) ∧
        (∀ s : Equiv.Perm (Fin n), s ∉ alternatingGroup (Fin n) →
          Nonempty (conjNormalFDRep s Wplus ≅ Wminus)) := by
  have h := clifford_splitting_spec hn lam
  exact ⟨cliffordWPlus hn lam, cliffordWMinus hn lam, h.1, h.2.1, rfl, rfl,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- For `2 ≤ n`, the number of simple complex isomorphism classes of `alternatingGroup (Fin n)`
equals the number of non-self-conjugate partition pairs plus twice the number of self-conjugate
partitions of `n`. -/
theorem card_simpleFDRepClasses_alternating_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (SimpleFDRepClasses ℂ (alternatingGroup (Fin n))) =
      Fintype.card (NonSelfConjPartitionPair n) +
        2 * Fintype.card {lam : n.Partition // lam.conjugate = lam} := by
  rw [Nat.card_congr (altSimpleFDRepClassesEquiv hn), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, mul_comm _ 2]

/-- For `2 ≤ n`, twice the number of simple complex isomorphism classes of
`alternatingGroup (Fin n)` equals
`Fintype.card n.Partition + 3 * Fintype.card {lam : n.Partition // lam.conjugate = lam}`. -/
theorem two_mul_card_simpleFDRepClasses_alternating_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    2 * Nat.card (SimpleFDRepClasses ℂ (alternatingGroup (Fin n))) =
      Fintype.card n.Partition + 3 * Fintype.card {lam : n.Partition // lam.conjugate = lam} := by
  rw [card_simpleFDRepClasses_alternating_of_two_le hn, card_partition_eq_two_mul_add n]
  omega

/-- For `2 ≤ n`, the number of conjugacy classes of `alternatingGroup (Fin n)` equals
`Fintype.card (NonSelfConjPartitionPair n)` plus
`2 * Fintype.card {lam : n.Partition // lam.conjugate = lam}`. -/
theorem card_conjClasses_alternating_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (ConjClasses (alternatingGroup (Fin n))) =
      Fintype.card (NonSelfConjPartitionPair n) +
        2 * Fintype.card {lam : n.Partition // lam.conjugate = lam} := by
  have : NeZero (Nat.card (alternatingGroup (Fin n)) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  rw [← card_simpleFDRepClasses_eq_card_conjClasses (k := ℂ),
    card_simpleFDRepClasses_alternating_of_two_le hn]

end ClassificationTwoLe

/-! ### Concrete Witnesses on `n = 1` and `n = 3` -/

end FDRep

/-! ### Concrete Witnesses on `n = 1` and `n = 3` -/

namespace Nat.Partition

private theorem eq_of_partition_three (lam : (3 : ℕ).Partition) :
    lam = indiscrete 3 ∨ lam = TauCeti.Nat.Partition.ones 3 ∨
      lam = TauCeti.Nat.Partition.singletonSecondRow 1 := by
  by_cases h3 : 3 ∈ lam.parts
  · refine Or.inl (Nat.Partition.ext ?_)
    have hsum : (lam.parts.erase 3).sum = 0 := by
      have h := congrArg Multiset.sum (Multiset.cons_erase h3)
      rw [Multiset.sum_cons, lam.parts_sum] at h
      omega
    have hemp : lam.parts.erase 3 = 0 :=
      Multiset.eq_zero_of_forall_notMem fun x hx ↦
        (lam.parts_pos (Multiset.erase_subset 3 _ hx)).ne'
          ((Multiset.sum_eq_zero_iff.mp hsum) x hx)
    have hparts : lam.parts = {3} := by
      simpa [hemp] using (Multiset.cons_erase h3).symm
    rw [hparts, indiscrete_parts (by decide : 3 ≠ 0)]
  · by_cases h2 : 2 ∈ lam.parts
    · refine Or.inr (Or.inr (Nat.Partition.ext ?_))
      have hsum : (lam.parts.erase 2).sum = 1 := by
        have h := congrArg Multiset.sum (Multiset.cons_erase h2)
        rw [Multiset.sum_cons, lam.parts_sum] at h
        omega
      have hsub1 : ∀ x ∈ lam.parts.erase 2, x = 1 := fun x hx ↦ by
        have hpos : 0 < x := lam.parts_pos (Multiset.erase_subset 2 _ hx)
        have hle : x ≤ 1 := hsum ▸ Multiset.le_sum_of_mem hx
        omega
      have hrep : lam.parts.erase 2 = Multiset.replicate (lam.parts.erase 2).card 1 :=
        Multiset.eq_replicate_card.mpr hsub1
      have hcard : (lam.parts.erase 2).card = 1 := by
        have h := congrArg Multiset.sum hrep
        rw [hsum, Multiset.sum_replicate, smul_eq_mul, mul_one] at h
        exact h.symm
      rw [hcard, Multiset.replicate_one] at hrep
      have hparts : lam.parts = {2, 1} := by
        simpa [hrep] using (Multiset.cons_erase h2).symm
      rw [hparts, TauCeti.Nat.Partition.singletonSecondRow_parts]
    · refine Or.inr (Or.inl (Nat.Partition.ext ?_))
      have hall : ∀ x ∈ lam.parts, x = 1 := fun x hx ↦ by
        have hpos : 0 < x := lam.parts_pos hx
        have hle : x ≤ 3 := lam.parts_sum ▸ Multiset.le_sum_of_mem hx
        rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl
        · rfl
        · exact absurd hx h2
        · exact absurd hx h3
      have hrep : lam.parts = Multiset.replicate lam.parts.card 1 :=
        Multiset.eq_replicate_card.mpr hall
      have hcard : lam.parts.card = 3 := by
        have h := congrArg Multiset.sum hrep
        rw [lam.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at h
        exact h.symm
      rw [hrep, hcard, TauCeti.Nat.Partition.ones_parts]

private theorem ones_three_ne_conjugate :
    TauCeti.Nat.Partition.ones 3 ≠ (TauCeti.Nat.Partition.ones 3).conjugate := by
  rw [← TauCeti.conjugate_indiscrete 3, conjugate_conjugate]
  exact TauCeti.indiscrete_three_ne_conjugate.symm

/-- Concrete witness for `n = 3`: there is a unique non-self-conjugate conjugate pair of
partitions of `3`, namely $\{(3), (1, 1, 1)\}$. -/
@[instance_reducible]
noncomputable def instUniqueNonSelfConjPartitionPairThree :
    Unique (NonSelfConjPartitionPair 3) where
  default := Quotient.mk (nonSelfConjPartitionSetoid 3)
    ⟨indiscrete 3, TauCeti.indiscrete_three_ne_conjugate⟩
  uniq q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      rcases eq_of_partition_three x.1 with hx | hx | hx
      · exact Quotient.sound (Or.inl hx)
      · exact Quotient.sound (Or.inr (by rw [hx, TauCeti.conjugate_indiscrete]))
      · exact absurd (by rw [hx, TauCeti.conjugate_singletonSecondRow_one]) x.2

/-- Concrete witness for `n = 3`: `Fintype.card (NonSelfConjPartitionPair 3) = 1`. -/
theorem card_nonSelfConjPartitionPair_three :
    Fintype.card (NonSelfConjPartitionPair 3) = 1 := by
  let _ := instUniqueNonSelfConjPartitionPairThree
  exact Fintype.card_unique

/-- Concrete witness for `n = 3`: `(2, 1)` is the unique self-conjugate partition of `3`. -/
@[instance_reducible]
def instUniqueSelfConjPartitionThree :
    Unique {lam : (3 : ℕ).Partition // lam.conjugate = lam} where
  default := ⟨TauCeti.Nat.Partition.singletonSecondRow 1,
    TauCeti.conjugate_singletonSecondRow_one⟩
  uniq x := Subtype.ext <| by
    rcases eq_of_partition_three x.1 with hx | hx | hx
    · exact absurd (hx ▸ x.2.symm) TauCeti.indiscrete_three_ne_conjugate
    · exact absurd (hx ▸ x.2.symm) ones_three_ne_conjugate
    · exact hx

/-- Concrete witness for `n = 3`:
`Fintype.card {lam : (3 : ℕ).Partition // lam.conjugate = lam} = 1`. -/
theorem card_selfConjPartition_three :
    Fintype.card {lam : (3 : ℕ).Partition // lam.conjugate = lam} = 1 := by
  let _ := instUniqueSelfConjPartitionThree
  exact Fintype.card_unique

end Nat.Partition

namespace FDRep

open Nat.Partition TauCeti CategoryTheory CategoryTheory.Limits MonoidalCategory Module

/-- Concrete witness for `n = 1`: `alternatingGroup (Fin 1)` has `1` simple complex isomorphism
class. -/
theorem card_simpleFDRepClasses_alternating_one :
    Nat.card (SimpleFDRepClasses ℂ (alternatingGroup (Fin 1))) = 1 :=
  card_simpleFDRepClasses_alternating_of_le_one le_rfl

/-- Concrete witness for `n = 1`: every simple complex representation class of
`alternatingGroup (Fin 1)` has dimension `1`. -/
theorem finrank_simpleFDRepClasses_alternating_one
    (S : SimpleFDRepClasses ℂ (alternatingGroup (Fin 1))) : S.finrank = 1 :=
  finrank_simpleFDRepClasses_alternating_of_le_one le_rfl S

/-- Concrete witness for `n = 3`: `alternatingGroup (Fin 3)` has exactly `3` simple complex
isomorphism classes. -/
theorem card_simpleFDRepClasses_alternating_three :
    Nat.card (SimpleFDRepClasses ℂ (alternatingGroup (Fin 3))) = 3 := by
  rw [card_simpleFDRepClasses_alternating_of_two_le (by decide : 2 ≤ 3),
    card_nonSelfConjPartitionPair_three, card_selfConjPartition_three]

/-- Concrete witness for `n = 3`: every simple complex representation class of
`alternatingGroup (Fin 3)` has dimension `1`. -/
theorem finrank_simpleFDRepClasses_alternating_three
    (S : SimpleFDRepClasses ℂ (alternatingGroup (Fin 3))) : S.finrank = 1 := by
  have hn : 2 ≤ 3 := by decide
  rw [← (altSimpleFDRepClassesEquiv hn).symm_apply_apply S]
  rcases h : altSimpleFDRepClassesEquiv hn S with q | ⟨lam, b⟩
  · induction q using Quotient.inductionOn with
    | _ x =>
      rw [finrank_altSimpleFDRepClassesEquiv_symm_inl]
      rcases _root_.Nat.Partition.eq_of_partition_three x.1 with hx | hx | hx
      · rw [hx, finrank_spechtModule_indiscrete]
      · rw [hx, finrank_spechtModule_ones]
      · exact absurd (by rw [hx, conjugate_singletonSecondRow_one]) x.2
  · have hlam : lam.1 = TauCeti.Nat.Partition.singletonSecondRow 1 := by
      let _ := instUniqueSelfConjPartitionThree
      exact congrArg Subtype.val
        (Subsingleton.elim lam instUniqueSelfConjPartitionThree.default)
    have h2 := finrank_altSimpleFDRepClassesEquiv_symm_inr hn lam b
    rw [hlam, finrank_spechtModule_singletonSecondRow] at h2
    omega

end FDRep

end
