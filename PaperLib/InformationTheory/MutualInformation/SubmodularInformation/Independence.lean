module

public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Six Combinatorial Independence Relations and Hierarchy

Partial modularity, the six combinatorial independence classes (`SubmodJointIndep`,
`SubmodMarginalIndep`, `SubmodPairwiseIndep`, `SubmodSubsetMarginalIndep`, `SubmodModularIndep`,
`SubmodSubsetModularIndep`), conditional joint independence (`SubmodCondJointIndep`), the full
implication hierarchy on normalized submodular functions, the exact
`SubmodModularIndep ↔ SubmodJointIndep ∧ SubmodSubsetModularIndep` characterization, collapse
theorems for modular and nonnegative-weight set-cover functions, and concrete polymatroid
counterexamples for all seven reverse non-implications.

## Main definitions

* `PaperLib.InformationTheory.IsSubmodModularOn`: partial modularity condition
  `\mathcal{M}(S₁, S₂)`.
* `PaperLib.InformationTheory.SubmodJointIndep`,
  `PaperLib.InformationTheory.SubmodMarginalIndep`,
  `PaperLib.InformationTheory.SubmodPairwiseIndep`,
  `PaperLib.InformationTheory.SubmodSubsetMarginalIndep`,
  `PaperLib.InformationTheory.SubmodModularIndep`,
  `PaperLib.InformationTheory.SubmodSubsetModularIndep`:
  the six combinatorial independence relations between finite subsets.
* `PaperLib.InformationTheory.SubmodCondJointIndep`: submodular conditional joint independence
  given a conditioning subset `C`.

## Main results

* `PaperLib.InformationTheory.SubmodModularIndep.subsetModularIndep`,
  `PaperLib.InformationTheory.SubmodModularIndep.jointIndep`,
  `PaperLib.InformationTheory.SubmodSubsetModularIndep.marginalIndep`,
  `PaperLib.InformationTheory.SubmodJointIndep.marginalIndep`,
  `PaperLib.InformationTheory.SubmodJointIndep.marginalIndep_of_monotone`,
  `PaperLib.InformationTheory.SubmodMarginalIndep.subsetMarginalIndep`,
  `PaperLib.InformationTheory.SubmodMarginalIndep.subsetMarginalIndep_of_monotone`,
  `PaperLib.InformationTheory.submodMarginalIndep_iff_subsetMarginalIndep`,
  `PaperLib.InformationTheory.SubmodSubsetMarginalIndep.pairwiseIndep`,
  `PaperLib.InformationTheory.SubmodMarginalIndep.pairwiseIndep`,
  `PaperLib.InformationTheory.submodModularIndep_iff_jointIndep_and_subsetModularIndep`:
  implication hierarchy and exact characterization of modular independence.
* `PaperLib.InformationTheory.submodModularIndep_of_modular`,
  `PaperLib.InformationTheory.submodPairwiseIndep_setCoverFn_iff`,
  `PaperLib.InformationTheory.SubmodPairwiseIndep.jointIndep_of_setCoverFn`,
  `PaperLib.InformationTheory.submodJointIndep_tfae_of_setCoverFn`: collapse theorems for
  normalized modular functions and nonnegative-weight set-cover functions.
* `PaperLib.InformationTheory.exists_polymatroid_jointIndep_not_subsetModularIndep`,
  `PaperLib.InformationTheory.exists_polymatroid_jointIndep_not_modularIndep`,
  `PaperLib.InformationTheory.exists_polymatroid_subsetModularIndep_not_modularIndep`,
  `PaperLib.InformationTheory.exists_polymatroid_subsetModularIndep_not_jointIndep`,
  `PaperLib.InformationTheory.exists_polymatroid_marginalIndep_not_subsetModularIndep`,
  `PaperLib.InformationTheory.exists_polymatroid_marginalIndep_not_jointIndep`,
  `PaperLib.InformationTheory.exists_polymatroid_pairwiseIndep_not_marginalIndep`:
  concrete polymatroid rank counterexamples refuting all seven reverse implications.

## References

* S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Elsevier, 2005,
  doi:10.1016/s0167-5060(05)x8001-3.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
-/

public section

namespace PaperLib.InformationTheory

/-! ### Partial modularity and the six combinatorial independence classes -/

section Definitions

variable {E K : Type*} [DecidableEq E] [AddCommGroup K]

/-- Partial modularity condition `\mathcal{M}(S₁, S₂)`: for every subset `X ⊆ S₂` and every
element `j ∈ S₁ \ X`, the marginal return `marginalReturn f j X` equals `f {j}`. -/
@[expose] def IsSubmodModularOn (f : Finset E → K) (S₁ S₂ : Finset E) : Prop :=
  ∀ X ⊆ S₂, ∀ j ∈ S₁ \ X, marginalReturn f j X = f {j}

/-- Definitional formula for `IsSubmodModularOn`. -/
theorem isSubmodModularOn_def (f : Finset E → K) (S₁ S₂ : Finset E) :
    IsSubmodModularOn f S₁ S₂ = (∀ X ⊆ S₂, ∀ j ∈ S₁ \ X, marginalReturn f j X = f {j}) := rfl

/-- Characterization of `IsSubmodModularOn`. -/
theorem isSubmodModularOn_iff {f : Finset E → K} {S₁ S₂ : Finset E} :
    IsSubmodModularOn f S₁ S₂ ↔ ∀ X ⊆ S₂, ∀ j ∈ S₁ \ X, marginalReturn f j X = f {j} :=
  Iff.rfl

/-- Partial modularity `IsSubmodModularOn f S₁ S₂` is downward monotone in both set arguments. -/
theorem IsSubmodModularOn.mono {f : Finset E → K} {S₁ S₂ T₁ T₂ : Finset E}
    (h : IsSubmodModularOn f S₁ S₂) (h₁ : T₁ ⊆ S₁) (h₂ : T₂ ⊆ S₂) :
    IsSubmodModularOn f T₁ T₂ := by
  intro X hX j hj
  rw [Finset.mem_sdiff] at hj
  exact h X (hX.trans h₂) j (Finset.mem_sdiff.mpr ⟨h₁ hj.1, hj.2⟩)

/-- When `f ∅ = 0` and `IsSubmodModularOn f S S`, `f` is additive on every subset `Z ⊆ S`. -/
theorem IsSubmodModularOn.sum_singleton_eq {f : Finset E → K} (hf0 : f ∅ = 0) {S : Finset E}
    (h : IsSubmodModularOn f S S) {Z : Finset E} (hZ : Z ⊆ S) :
    f Z = ∑ j ∈ Z, f {j} := by
  induction Z using Finset.induction_on with
  | empty => simp [hf0]
  | @insert j Z' hj ih =>
    rw [Finset.insert_subset_iff] at hZ
    have hm : marginalReturn f j Z' = f {j} :=
      h Z' hZ.2 j (Finset.mem_sdiff.mpr ⟨hZ.1, hj⟩)
    rw [← add_marginalReturn f j Z', ih hZ.2, hm, Finset.sum_insert hj, add_comm]

/-- **Joint Independence** (`\mathrm{JI}`): vanishing of submodular mutual information,
`submodMutualInfo f A B = 0`. -/
@[expose] def SubmodJointIndep (f : Finset E → K) (A B : Finset E) : Prop :=
  submodMutualInfo f A B = 0

/-- Definitional formula for `SubmodJointIndep`. -/
theorem submodJointIndep_def (f : Finset E → K) (A B : Finset E) :
    SubmodJointIndep f A B = (submodMutualInfo f A B = 0) := rfl

/-- Characterization of `SubmodJointIndep`. -/
@[simp, grind =] theorem submodJointIndep_iff {f : Finset E → K} {A B : Finset E} :
    SubmodJointIndep f A B ↔ submodMutualInfo f A B = 0 := Iff.rfl

/-- Symmetry of joint independence: `SubmodJointIndep f A B ↔ SubmodJointIndep f B A`. -/
theorem submodJointIndep_comm (f : Finset E → K) (A B : Finset E) :
    SubmodJointIndep f A B ↔ SubmodJointIndep f B A := by
  rw [submodJointIndep_iff, submodJointIndep_iff, submodMutualInfo_comm]

/-- Dot-notation symmetry for `SubmodJointIndep`. -/
theorem SubmodJointIndep.symm {f : Finset E → K} {A B : Finset E} (h : SubmodJointIndep f A B) :
    SubmodJointIndep f B A :=
  (submodJointIndep_comm f A B).mp h

/-- For a normalized set function (`f ∅ = 0`), `SubmodJointIndep f A B` is equivalent to
`contractSetFn f B A = f A`. -/
theorem submodJointIndep_iff_contractSetFn {f : Finset E → K} (hf : f ∅ = 0)
    (A B : Finset E) :
    SubmodJointIndep f A B ↔ contractSetFn f B A = f A := by
  rw [submodJointIndep_iff, submodMutualInfo_eq_sub_contractSetFn hf, sub_eq_zero, eq_comm]

/-- For a normalized set function (`f ∅ = 0`), `SubmodJointIndep f A B` is equivalent to
`contractSetFn f A B = f B`. -/
theorem submodJointIndep_iff_contractSetFn_right {f : Finset E → K} (hf : f ∅ = 0)
    (A B : Finset E) :
    SubmodJointIndep f A B ↔ contractSetFn f A B = f B := by
  rw [submodJointIndep_comm, submodJointIndep_iff_contractSetFn hf]

/-- The empty set `∅` is jointly independent of any subset `B`. -/
theorem submodJointIndep_empty_left (f : Finset E → K) (B : Finset E) :
    SubmodJointIndep f ∅ B := by
  rw [submodJointIndep_iff, submodMutualInfo_empty_left]

/-- Any subset `A` is jointly independent of the empty set `∅`. -/
theorem submodJointIndep_empty_right (f : Finset E → K) (A : Finset E) :
    SubmodJointIndep f A ∅ := by
  rw [submodJointIndep_iff, submodMutualInfo_empty_right]

private lemma submodJointIndep_singleton_left_iff {f : Finset E → K} (hf : f ∅ = 0)
    (x : E) (S : Finset E) :
    SubmodJointIndep f {x} S ↔ marginalReturn f x S = f {x} := by
  rw [submodJointIndep_iff, submodMutualInfo_eq_of_map_empty hf, Finset.singleton_union,
    marginalReturn_def]
  constructor <;> intro h
  · rw [← sub_zero (f {x}), ← h]; abel
  · rw [← h]; abel

/-- **Marginal Independence** (`\mathrm{MI}`): every `a ∈ A` satisfies
`marginalReturn f a B = f {a}` and every `b ∈ B` satisfies `marginalReturn f b A = f {b}`. -/
@[expose] def SubmodMarginalIndep (f : Finset E → K) (A B : Finset E) : Prop :=
  (∀ a ∈ A, marginalReturn f a B = f {a}) ∧ (∀ b ∈ B, marginalReturn f b A = f {b})

/-- Definitional formula for `SubmodMarginalIndep`. -/
theorem submodMarginalIndep_def (f : Finset E → K) (A B : Finset E) :
    SubmodMarginalIndep f A B =
      ((∀ a ∈ A, marginalReturn f a B = f {a}) ∧ (∀ b ∈ B, marginalReturn f b A = f {b})) := rfl

/-- Characterization of `SubmodMarginalIndep`. -/
theorem submodMarginalIndep_iff {f : Finset E → K} {A B : Finset E} :
    SubmodMarginalIndep f A B ↔
      (∀ a ∈ A, marginalReturn f a B = f {a}) ∧ (∀ b ∈ B, marginalReturn f b A = f {b}) :=
  Iff.rfl

/-- Symmetry of marginal independence: `SubmodMarginalIndep f A B ↔ SubmodMarginalIndep f B A`. -/
theorem submodMarginalIndep_comm (f : Finset E → K) (A B : Finset E) :
    SubmodMarginalIndep f A B ↔ SubmodMarginalIndep f B A := by
  rw [submodMarginalIndep_iff, submodMarginalIndep_iff, and_comm]

/-- Dot-notation symmetry for `SubmodMarginalIndep`. -/
theorem SubmodMarginalIndep.symm {f : Finset E → K} {A B : Finset E}
    (h : SubmodMarginalIndep f A B) : SubmodMarginalIndep f B A :=
  (submodMarginalIndep_comm f A B).mp h

/-- For a normalized set function (`f ∅ = 0`), marginal independence of `A` and `B` holds if and
only if every singleton `{a}` (`a ∈ A`) is jointly independent of `B` and every `{b}` (`b ∈ B`)
is jointly independent of `A`. -/
theorem submodMarginalIndep_iff_forall_jointIndep {f : Finset E → K} (hf : f ∅ = 0)
    (A B : Finset E) :
    SubmodMarginalIndep f A B ↔
      (∀ a ∈ A, SubmodJointIndep f {a} B) ∧ (∀ b ∈ B, SubmodJointIndep f {b} A) := by
  simp_rw [submodMarginalIndep_iff, submodJointIndep_singleton_left_iff hf]

/-- **Pairwise Independence** (`\mathrm{PI}`): for every `a ∈ A` and `b ∈ B`,
`marginalReturn f a {b} = f {a}` and `marginalReturn f b {a} = f {b}`. In an `AddCommGroup`, the
two equalities are algebraically equivalent (both stating `f {a, b} = f {a} + f {b}`) and are
stated symmetrically. -/
@[expose] def SubmodPairwiseIndep (f : Finset E → K) (A B : Finset E) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, marginalReturn f a {b} = f {a} ∧ marginalReturn f b {a} = f {b}

/-- Definitional formula for `SubmodPairwiseIndep`. -/
theorem submodPairwiseIndep_def (f : Finset E → K) (A B : Finset E) :
    SubmodPairwiseIndep f A B =
      (∀ a ∈ A, ∀ b ∈ B, marginalReturn f a {b} = f {a} ∧ marginalReturn f b {a} = f {b}) := rfl

/-- Characterization of `SubmodPairwiseIndep`. -/
theorem submodPairwiseIndep_iff {f : Finset E → K} {A B : Finset E} :
    SubmodPairwiseIndep f A B ↔
      ∀ a ∈ A, ∀ b ∈ B, marginalReturn f a {b} = f {a} ∧ marginalReturn f b {a} = f {b} :=
  Iff.rfl

/-- Symmetry of pairwise independence: `SubmodPairwiseIndep f A B ↔ SubmodPairwiseIndep f B A`. -/
theorem submodPairwiseIndep_comm (f : Finset E → K) (A B : Finset E) :
    SubmodPairwiseIndep f A B ↔ SubmodPairwiseIndep f B A := by
  rw [submodPairwiseIndep_iff, submodPairwiseIndep_iff]
  exact ⟨fun h b hb a ha ↦ (h a ha b hb).symm, fun h a ha b hb ↦ (h b hb a ha).symm⟩

/-- Dot-notation symmetry for `SubmodPairwiseIndep`. -/
theorem SubmodPairwiseIndep.symm {f : Finset E → K} {A B : Finset E}
    (h : SubmodPairwiseIndep f A B) : SubmodPairwiseIndep f B A :=
  (submodPairwiseIndep_comm f A B).mp h

/-- For a normalized set function (`f ∅ = 0`), pairwise independence of `A` and `B` holds if and
only if `{a}` and `{b}` are jointly independent for all `a ∈ A` and `b ∈ B`. -/
theorem submodPairwiseIndep_iff_forall_jointIndep {f : Finset E → K} (hf : f ∅ = 0)
    (A B : Finset E) :
    SubmodPairwiseIndep f A B ↔ ∀ a ∈ A, ∀ b ∈ B, SubmodJointIndep f {a} {b} := by
  rw [submodPairwiseIndep_iff]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ ?_
  rw [submodJointIndep_singleton_left_iff hf, ← submodJointIndep_singleton_left_iff hf b {a},
    submodJointIndep_comm f {b} {a}, submodJointIndep_singleton_left_iff hf, and_self]

/-- **Subset Marginal Independence** (`\mathrm{SMI}`): every `a ∈ A` has
`marginalReturn f a X = f {a}` for all `X ⊆ B`, and every `b ∈ B` has
`marginalReturn f b X = f {b}` for all `X ⊆ A`. -/
@[expose] def SubmodSubsetMarginalIndep (f : Finset E → K) (A B : Finset E) : Prop :=
  (∀ a ∈ A, ∀ X ⊆ B, marginalReturn f a X = f {a}) ∧
    (∀ b ∈ B, ∀ X ⊆ A, marginalReturn f b X = f {b})

/-- Definitional formula for `SubmodSubsetMarginalIndep`. -/
theorem submodSubsetMarginalIndep_def (f : Finset E → K) (A B : Finset E) :
    SubmodSubsetMarginalIndep f A B =
      ((∀ a ∈ A, ∀ X ⊆ B, marginalReturn f a X = f {a}) ∧
        (∀ b ∈ B, ∀ X ⊆ A, marginalReturn f b X = f {b})) := rfl

/-- Characterization of `SubmodSubsetMarginalIndep`. -/
theorem submodSubsetMarginalIndep_iff {f : Finset E → K} {A B : Finset E} :
    SubmodSubsetMarginalIndep f A B ↔
      (∀ a ∈ A, ∀ X ⊆ B, marginalReturn f a X = f {a}) ∧
        (∀ b ∈ B, ∀ X ⊆ A, marginalReturn f b X = f {b}) :=
  Iff.rfl

/-- Symmetry of subset marginal independence:
`SubmodSubsetMarginalIndep f A B ↔ SubmodSubsetMarginalIndep f B A`. -/
theorem submodSubsetMarginalIndep_comm (f : Finset E → K) (A B : Finset E) :
    SubmodSubsetMarginalIndep f A B ↔ SubmodSubsetMarginalIndep f B A := by
  rw [submodSubsetMarginalIndep_iff, submodSubsetMarginalIndep_iff, and_comm]

/-- Dot-notation symmetry for `SubmodSubsetMarginalIndep`. -/
theorem SubmodSubsetMarginalIndep.symm {f : Finset E → K} {A B : Finset E}
    (h : SubmodSubsetMarginalIndep f A B) : SubmodSubsetMarginalIndep f B A :=
  (submodSubsetMarginalIndep_comm f A B).mp h

/-- For a normalized set function (`f ∅ = 0`), subset marginal independence of `A` and `B` holds
if and only if every singleton `{a}` (`a ∈ A`) is jointly independent of every `X ⊆ B` and every
`{b}` (`b ∈ B`) is jointly independent of every `X ⊆ A`. -/
theorem submodSubsetMarginalIndep_iff_forall_jointIndep {f : Finset E → K} (hf : f ∅ = 0)
    (A B : Finset E) :
    SubmodSubsetMarginalIndep f A B ↔
      (∀ a ∈ A, ∀ X ⊆ B, SubmodJointIndep f {a} X) ∧
        (∀ b ∈ B, ∀ X ⊆ A, SubmodJointIndep f {b} X) := by
  simp_rw [submodSubsetMarginalIndep_iff, submodJointIndep_singleton_left_iff hf]

/-- **Modular Independence** (`\mathrm{ModI}`): partial modularity
`IsSubmodModularOn f (A ∪ B) (A ∪ B)` across all subsets of `A ∪ B`. -/
@[expose] def SubmodModularIndep (f : Finset E → K) (A B : Finset E) : Prop :=
  IsSubmodModularOn f (A ∪ B) (A ∪ B)

/-- Definitional formula for `SubmodModularIndep`. -/
theorem submodModularIndep_def (f : Finset E → K) (A B : Finset E) :
    SubmodModularIndep f A B = IsSubmodModularOn f (A ∪ B) (A ∪ B) := rfl

/-- Characterization of `SubmodModularIndep`. -/
@[simp, grind =] theorem submodModularIndep_iff {f : Finset E → K} {A B : Finset E} :
    SubmodModularIndep f A B ↔ IsSubmodModularOn f (A ∪ B) (A ∪ B) := Iff.rfl

/-- Symmetry of modular independence: `SubmodModularIndep f A B ↔ SubmodModularIndep f B A`. -/
theorem submodModularIndep_comm (f : Finset E → K) (A B : Finset E) :
    SubmodModularIndep f A B ↔ SubmodModularIndep f B A := by
  rw [submodModularIndep_iff, submodModularIndep_iff, Finset.union_comm A B]

/-- Dot-notation symmetry for `SubmodModularIndep`. -/
theorem SubmodModularIndep.symm {f : Finset E → K} {A B : Finset E}
    (h : SubmodModularIndep f A B) : SubmodModularIndep f B A :=
  (submodModularIndep_comm f A B).mp h

/-- For a normalized set function (`f ∅ = 0`), modular independence of `A` and `B` holds if and
only if `{j}` and `X` are jointly independent for every `X ⊆ A ∪ B` and `j ∈ (A ∪ B) \ X`. -/
theorem submodModularIndep_iff_forall_jointIndep {f : Finset E → K} (hf : f ∅ = 0)
    (A B : Finset E) :
    SubmodModularIndep f A B ↔
      ∀ X ⊆ A ∪ B, ∀ j ∈ (A ∪ B) \ X, SubmodJointIndep f {j} X := by
  rw [submodModularIndep_iff, isSubmodModularOn_iff]
  simp_rw [submodJointIndep_singleton_left_iff hf]

/-- **Subset Modular Independence** (`\mathrm{SModI}`): partial modularity
`IsSubmodModularOn f (A ∪ B) A ∧ IsSubmodModularOn f (A ∪ B) B` across subsets of `A` and `B`. -/
@[expose] def SubmodSubsetModularIndep (f : Finset E → K) (A B : Finset E) : Prop :=
  IsSubmodModularOn f (A ∪ B) A ∧ IsSubmodModularOn f (A ∪ B) B

/-- Definitional formula for `SubmodSubsetModularIndep`. -/
theorem submodSubsetModularIndep_def (f : Finset E → K) (A B : Finset E) :
    SubmodSubsetModularIndep f A B =
      (IsSubmodModularOn f (A ∪ B) A ∧ IsSubmodModularOn f (A ∪ B) B) := rfl

/-- Characterization of `SubmodSubsetModularIndep`. -/
@[simp, grind =] theorem submodSubsetModularIndep_iff {f : Finset E → K} {A B : Finset E} :
    SubmodSubsetModularIndep f A B ↔
      IsSubmodModularOn f (A ∪ B) A ∧ IsSubmodModularOn f (A ∪ B) B := Iff.rfl

/-- Symmetry of subset modular independence:
`SubmodSubsetModularIndep f A B ↔ SubmodSubsetModularIndep f B A`. -/
theorem submodSubsetModularIndep_comm (f : Finset E → K) (A B : Finset E) :
    SubmodSubsetModularIndep f A B ↔ SubmodSubsetModularIndep f B A := by
  rw [submodSubsetModularIndep_iff, submodSubsetModularIndep_iff, Finset.union_comm A B, and_comm]

/-- Dot-notation symmetry for `SubmodSubsetModularIndep`. -/
theorem SubmodSubsetModularIndep.symm {f : Finset E → K} {A B : Finset E}
    (h : SubmodSubsetModularIndep f A B) : SubmodSubsetModularIndep f B A :=
  (submodSubsetModularIndep_comm f A B).mp h

/-- For a normalized set function (`f ∅ = 0`), subset modular independence of `A` and `B` holds if
and only if `{j}` and `X` are jointly independent for every `j ∈ (A ∪ B) \ X` whenever `X ⊆ A` or
`X ⊆ B`. -/
theorem submodSubsetModularIndep_iff_forall_jointIndep {f : Finset E → K} (hf : f ∅ = 0)
    (A B : Finset E) :
    SubmodSubsetModularIndep f A B ↔
      (∀ X ⊆ A, ∀ j ∈ (A ∪ B) \ X, SubmodJointIndep f {j} X) ∧
        (∀ X ⊆ B, ∀ j ∈ (A ∪ B) \ X, SubmodJointIndep f {j} X) := by
  rw [submodSubsetModularIndep_iff, isSubmodModularOn_iff, isSubmodModularOn_iff]
  simp_rw [submodJointIndep_singleton_left_iff hf]

end Definitions

/-! ### Conditional joint independence -/

section Conditional

variable {E K : Type*} [DecidableEq E] [AddCommGroup K]

/-- **Submodular Conditional Joint Independence** of `A` and `B` given `C`: vanishing of
submodular conditional mutual information, `submodCondMutualInfo f A B C = 0`. -/
@[expose] def SubmodCondJointIndep (f : Finset E → K) (A B C : Finset E) : Prop :=
  submodCondMutualInfo f A B C = 0

/-- Definitional formula for `SubmodCondJointIndep`. -/
theorem submodCondJointIndep_def (f : Finset E → K) (A B C : Finset E) :
    SubmodCondJointIndep f A B C = (submodCondMutualInfo f A B C = 0) := rfl

/-- Characterization of `SubmodCondJointIndep`. -/
@[simp, grind =] theorem submodCondJointIndep_iff {f : Finset E → K} {A B C : Finset E} :
    SubmodCondJointIndep f A B C ↔ submodCondMutualInfo f A B C = 0 := Iff.rfl

/-- Symmetry of conditional joint independence in its first two arguments:
`SubmodCondJointIndep f A B C ↔ SubmodCondJointIndep f B A C`. -/
theorem submodCondJointIndep_comm (f : Finset E → K) (A B C : Finset E) :
    SubmodCondJointIndep f A B C ↔ SubmodCondJointIndep f B A C := by
  rw [submodCondJointIndep_iff, submodCondJointIndep_iff, submodCondMutualInfo_comm]

/-- Dot-notation symmetry of conditional joint independence in its first two arguments. -/
theorem SubmodCondJointIndep.symm {f : Finset E → K} {A B C : Finset E}
    (h : SubmodCondJointIndep f A B C) : SubmodCondJointIndep f B A C :=
  (submodCondJointIndep_comm f A B C).mp h

/-- Conditional joint independence given `C` coincides with unconditional joint independence for the
contracted set function `contractSetFn f C`. -/
theorem submodCondJointIndep_iff_jointIndep_contractSetFn (f : Finset E → K)
    (A B C : Finset E) :
    SubmodCondJointIndep f A B C ↔ SubmodJointIndep (contractSetFn f C) A B := by
  rw [submodCondJointIndep_iff, submodJointIndep_iff, submodMutualInfo_def,
    submodCondMutualInfo_contractSetFn, Finset.empty_union]

/-- Conditional joint independence `SubmodCondJointIndep f A B C` holds if and only if
`submodMutualInfo f A (B ∪ C) = submodMutualInfo f A C`. -/
theorem submodCondJointIndep_iff_mutualInfo_union (f : Finset E → K) (A B C : Finset E) :
    SubmodCondJointIndep f A B C ↔ submodMutualInfo f A (B ∪ C) = submodMutualInfo f A C := by
  rw [submodCondJointIndep_iff, Finset.union_comm B C, submodCondMutualInfo_eq_zero_iff]

/-- Conditional joint independence `SubmodCondJointIndep f A B C` holds if and only if
`contractSetFn f (B ∪ C) A = contractSetFn f C A`. -/
theorem submodCondJointIndep_iff_contractSetFn (f : Finset E → K) (A B C : Finset E) :
    SubmodCondJointIndep f A B C ↔ contractSetFn f (B ∪ C) A = contractSetFn f C A := by
  rw [submodCondJointIndep_iff_jointIndep_contractSetFn,
    submodJointIndep_iff_contractSetFn (contractSetFn_empty_right f C),
    contractSetFn_contractSetFn]

end Conditional

/-! ### Implication hierarchy and exact modular characterization -/

section Hierarchy

variable {E K : Type*} [DecidableEq E] [AddCommGroup K]

/-- Modular independence implies subset modular independence
(`\mathrm{ModI} \implies \mathrm{SModI}`). -/
theorem SubmodModularIndep.subsetModularIndep {f : Finset E → K} {A B : Finset E}
    (h : SubmodModularIndep f A B) : SubmodSubsetModularIndep f A B := by
  have hm : IsSubmodModularOn f (A ∪ B) (A ∪ B) := submodModularIndep_iff.mp h
  exact submodSubsetModularIndep_iff.mpr
    ⟨hm.mono Finset.Subset.rfl Finset.subset_union_left,
     hm.mono Finset.Subset.rfl Finset.subset_union_right⟩

/-- For a normalized set function (`f ∅ = 0`) and disjoint subsets `A` and `B`, modular
independence implies joint independence (`\mathrm{ModI} \implies \mathrm{JI}`). -/
theorem SubmodModularIndep.jointIndep {f : Finset E → K} (hf0 : f ∅ = 0)
    {A B : Finset E} (hAB : Disjoint A B) (h : SubmodModularIndep f A B) :
    SubmodJointIndep f A B := by
  have hm : IsSubmodModularOn f (A ∪ B) (A ∪ B) := submodModularIndep_iff.mp h
  rw [submodJointIndep_iff, submodMutualInfo_eq_of_map_empty hf0,
    hm.sum_singleton_eq hf0 Finset.subset_union_left,
    hm.sum_singleton_eq hf0 Finset.subset_union_right,
    hm.sum_singleton_eq hf0 Finset.Subset.rfl, Finset.sum_union hAB, sub_self]

/-- For disjoint subsets `A` and `B`, subset modular independence implies marginal independence
(`\mathrm{SModI} \implies \mathrm{MI}`). -/
theorem SubmodSubsetModularIndep.marginalIndep {f : Finset E → K} {A B : Finset E}
    (hAB : Disjoint A B) (h : SubmodSubsetModularIndep f A B) :
    SubmodMarginalIndep f A B := by
  rw [submodSubsetModularIndep_iff] at h
  rw [submodMarginalIndep_iff]
  refine ⟨fun a ha ↦ h.2 B Finset.Subset.rfl a ?_, fun b hb ↦ h.1 A Finset.Subset.rfl b ?_⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left B ha, Finset.disjoint_left.mp hAB ha⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right A hb, Finset.disjoint_right.mp hAB hb⟩

section HierarchyOrder

variable [PartialOrder K] [IsOrderedAddMonoid K]

private lemma submodJointIndep_singleton_of_disjoint {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) {A B : Finset E} (hAB : Disjoint A B)
    (h : SubmodJointIndep f A B) {a : E} (ha : a ∈ A) :
    SubmodJointIndep f {a} B := by
  rw [submodJointIndep_iff, submodMutualInfo_comm]
  have h1 : 0 ≤ submodMutualInfo f B {a} :=
    submodMutualInfo_nonneg_of_disjoint hf
      (hAB.symm.mono_right (Finset.singleton_subset_iff.mpr ha))
  have h2 : submodMutualInfo f B {a} ≤ 0 := by
    have hle := submodMutualInfo_le_union_right_of_disjoint hf
      (hAB.symm.mono_right (Finset.erase_subset a A)) {a}
    rwa [Finset.union_singleton, Finset.insert_erase ha,
      submodMutualInfo_comm f B A, submodJointIndep_iff.mp h] at hle
  exact le_antisymm h2 h1

private lemma submodJointIndep_singleton_of_monotone {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (hmono : Monotone f) {A B : Finset E}
    (h : SubmodJointIndep f A B) {a : E} (ha : a ∈ A) :
    SubmodJointIndep f {a} B := by
  rw [submodJointIndep_iff, submodMutualInfo_comm]
  have h1 : 0 ≤ submodMutualInfo f B {a} := submodMutualInfo_nonneg hf hmono B {a}
  have h2 : submodMutualInfo f B {a} ≤ 0 := by
    have hle := submodMutualInfo_le_union_right hf hmono B (A.erase a) {a}
    rwa [Finset.union_singleton, Finset.insert_erase ha,
      submodMutualInfo_comm f B A, submodJointIndep_iff.mp h] at hle
  exact le_antisymm h2 h1

/-- For a normalized submodular function (`f ∅ = 0`) and disjoint subsets `A` and `B`, joint
independence implies marginal independence (`\mathrm{JI} \implies \mathrm{MI}`). -/
theorem SubmodJointIndep.marginalIndep {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (hf0 : f ∅ = 0) {A B : Finset E} (hAB : Disjoint A B) (h : SubmodJointIndep f A B) :
    SubmodMarginalIndep f A B := by
  rw [submodMarginalIndep_iff_forall_jointIndep hf0]
  exact ⟨fun a ha ↦ submodJointIndep_singleton_of_disjoint hf hAB h ha,
    fun b hb ↦ submodJointIndep_singleton_of_disjoint hf hAB.symm h.symm hb⟩

/-- For a normalized monotone submodular function (`f ∅ = 0`), joint independence implies marginal
independence (`\mathrm{JI} \implies \mathrm{MI}`) without assuming disjointness of `A` and `B`. -/
theorem SubmodJointIndep.marginalIndep_of_monotone {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (hmono : Monotone f) (hf0 : f ∅ = 0) {A B : Finset E}
    (h : SubmodJointIndep f A B) :
    SubmodMarginalIndep f A B := by
  rw [submodMarginalIndep_iff_forall_jointIndep hf0]
  exact ⟨fun a ha ↦ submodJointIndep_singleton_of_monotone hf hmono h ha,
    fun b hb ↦ submodJointIndep_singleton_of_monotone hf hmono h.symm hb⟩

private lemma marginalReturn_eq_singleton_of_subset {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (hf0 : f ∅ = 0) {B X : Finset E} (hXB : X ⊆ B)
    {a : E} (haB : a ∉ B) (ha : marginalReturn f a B = f {a}) :
    marginalReturn f a X = f {a} := by
  have haX : a ∉ X := fun h ↦ haB (hXB h)
  have h1 : f {a} ≤ marginalReturn f a X := ha ▸ hf.marginalReturn_le_of_subset hXB haB
  have h2 : marginalReturn f a X ≤ f {a} :=
    (hf.marginalReturn_le_of_subset (Finset.empty_subset X) haX).trans_eq
      (marginalReturn_empty_of_map_empty hf0 a)
  exact le_antisymm h2 h1

/-- For a normalized submodular function (`f ∅ = 0`) and disjoint subsets `A` and `B`, marginal
independence implies subset marginal independence (`\mathrm{MI} \implies \mathrm{SMI}`). -/
theorem SubmodMarginalIndep.subsetMarginalIndep {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (hf0 : f ∅ = 0) {A B : Finset E} (hAB : Disjoint A B)
    (h : SubmodMarginalIndep f A B) :
    SubmodSubsetMarginalIndep f A B := by
  rw [submodMarginalIndep_iff] at h
  rw [submodSubsetMarginalIndep_iff]
  exact ⟨fun a ha X hXB ↦
      marginalReturn_eq_singleton_of_subset hf hf0 hXB (Finset.disjoint_left.mp hAB ha) (h.1 a ha),
    fun b hb X hXA ↦
      marginalReturn_eq_singleton_of_subset hf hf0 hXA (Finset.disjoint_right.mp hAB hb) (h.2 b hb)⟩

/-- For a normalized monotone submodular function (`f ∅ = 0`), marginal independence implies
subset marginal independence (`\mathrm{MI} \implies \mathrm{SMI}`) without assuming disjointness. -/
theorem SubmodMarginalIndep.subsetMarginalIndep_of_monotone {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) (hmono : Monotone f) (hf0 : f ∅ = 0) {A B : Finset E}
    (h : SubmodMarginalIndep f A B) :
    SubmodSubsetMarginalIndep f A B := by
  rw [submodMarginalIndep_iff] at h
  rw [submodSubsetMarginalIndep_iff]
  have aux : ∀ {T : Finset E} {x : E}, marginalReturn f x T = f {x} →
      ∀ X ⊆ T, marginalReturn f x X = f {x} := fun {T x} hx X hXT ↦ by
    by_cases hxT : x ∈ T
    · rw [marginalReturn_of_mem f hxT] at hx
      by_cases hxX : x ∈ X
      · rw [marginalReturn_of_mem f hxX, hx]
      · have h1 : 0 ≤ marginalReturn f x X := hmono.marginalReturn_nonneg x X
        have h2 : marginalReturn f x X ≤ 0 := by
          have hle := hf.marginalReturn_le_of_subset (Finset.empty_subset X) hxX
          rwa [marginalReturn_empty_of_map_empty hf0, ← hx] at hle
        exact (le_antisymm h2 h1).trans hx
    · exact marginalReturn_eq_singleton_of_subset hf hf0 hXT hxT hx
  exact ⟨fun a ha ↦ aux (h.1 a ha), fun b hb ↦ aux (h.2 b hb)⟩

end HierarchyOrder

/-- Subset marginal independence unconditionally implies marginal independence
(`\mathrm{SMI} \implies \mathrm{MI}`). -/
theorem SubmodSubsetMarginalIndep.marginalIndep {f : Finset E → K} {A B : Finset E}
    (h : SubmodSubsetMarginalIndep f A B) : SubmodMarginalIndep f A B := by
  rw [submodSubsetMarginalIndep_iff] at h
  exact submodMarginalIndep_iff.mpr
    ⟨fun a ha ↦ h.1 a ha B Finset.Subset.rfl, fun b hb ↦ h.2 b hb A Finset.Subset.rfl⟩

/-- For a normalized submodular function (`f ∅ = 0`) and disjoint subsets `A` and `B`, marginal
independence and subset marginal independence are equivalent (`\mathrm{MI} \iff \mathrm{SMI}`). -/
theorem submodMarginalIndep_iff_subsetMarginalIndep [PartialOrder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) (hf0 : f ∅ = 0) {A B : Finset E}
    (hAB : Disjoint A B) :
    SubmodMarginalIndep f A B ↔ SubmodSubsetMarginalIndep f A B :=
  ⟨fun h ↦ h.subsetMarginalIndep hf hf0 hAB, fun h ↦ h.marginalIndep⟩

/-- Subset marginal independence unconditionally implies pairwise independence
(`\mathrm{SMI} \implies \mathrm{PI}`). -/
theorem SubmodSubsetMarginalIndep.pairwiseIndep {f : Finset E → K} {A B : Finset E}
    (h : SubmodSubsetMarginalIndep f A B) : SubmodPairwiseIndep f A B := by
  rw [submodSubsetMarginalIndep_iff] at h
  rw [submodPairwiseIndep_iff]
  exact fun a ha b hb ↦
    ⟨h.1 a ha {b} (Finset.singleton_subset_iff.mpr hb),
     h.2 b hb {a} (Finset.singleton_subset_iff.mpr ha)⟩

/-- For a normalized submodular function (`f ∅ = 0`) and disjoint subsets `A` and `B`, marginal
independence implies pairwise independence (`\mathrm{MI} \implies \mathrm{PI}`). -/
theorem SubmodMarginalIndep.pairwiseIndep [PartialOrder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) (hf0 : f ∅ = 0) {A B : Finset E}
    (hAB : Disjoint A B) (h : SubmodMarginalIndep f A B) :
    SubmodPairwiseIndep f A B :=
  (h.subsetMarginalIndep hf hf0 hAB).pairwiseIndep

/-- **Exact Characterization of Modular Independence**: for a normalized submodular function
(`f ∅ = 0`) and disjoint subsets `A` and `B`, modular independence holds if and only if both joint
independence and subset modular independence hold
(`\mathrm{ModI} \iff \mathrm{JI} \land \mathrm{SModI}`). -/
theorem submodModularIndep_iff_jointIndep_and_subsetModularIndep [PartialOrder K]
    [IsOrderedAddMonoid K] {f : Finset E → K} (hf : TauCeti.IsSubmodular f) (hf0 : f ∅ = 0)
    {A B : Finset E} (hAB : Disjoint A B) :
    SubmodModularIndep f A B ↔ SubmodJointIndep f A B ∧ SubmodSubsetModularIndep f A B := by
  refine ⟨fun h ↦ ⟨h.jointIndep hf0 hAB, h.subsetModularIndep⟩, ?_⟩
  rintro ⟨hJI, hSMod⟩
  rw [submodSubsetModularIndep_iff] at hSMod
  have hModA : IsSubmodModularOn f A A := hSMod.1.mono Finset.subset_union_left Finset.Subset.rfl
  have hModB : IsSubmodModularOn f B B := hSMod.2.mono Finset.subset_union_right Finset.Subset.rfl
  have hZ_le : ∀ Z ⊆ A ∪ B, f Z ≤ ∑ z ∈ Z, f {z} := fun Z hZ ↦ by
    have hZ_eq : Z ∩ A ∪ Z ∩ B = Z := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hZ]
    have hZ_disj : Disjoint (Z ∩ A) (Z ∩ B) :=
      hAB.mono Finset.inter_subset_right Finset.inter_subset_right
    calc
      f Z = f (Z ∩ A ∪ Z ∩ B) := by rw [hZ_eq]
      _ ≤ f (Z ∩ A) + f (Z ∩ B) := submodular_union_le_add_of_disjoint hf0 hf hZ_disj
      _ = (∑ x ∈ Z ∩ A, f {x}) + ∑ x ∈ Z ∩ B, f {x} := by
        rw [hModA.sum_singleton_eq hf0 Finset.inter_subset_right,
          hModB.sum_singleton_eq hf0 Finset.inter_subset_right]
      _ = ∑ z ∈ Z, f {z} := by rw [← Finset.sum_union hZ_disj, hZ_eq]
  have hsum_AB : f (A ∪ B) = ∑ z ∈ A ∪ B, f {z} := by
    have hsub := submodJointIndep_iff.mp hJI
    rw [submodMutualInfo_eq_of_map_empty hf0, sub_eq_zero, eq_comm] at hsub
    rw [hsub, hModA.sum_singleton_eq hf0 Finset.Subset.rfl,
      hModB.sum_singleton_eq hf0 Finset.Subset.rfl, ← Finset.sum_union hAB]
  have hX_eq : ∀ X ⊆ A ∪ B, f X = ∑ x ∈ X, f {x} := fun X hX ↦ by
    refine le_antisymm (hZ_le X hX) ?_
    let Y := (A ∪ B) \ X
    have hY : Y ⊆ A ∪ B := Finset.sdiff_subset
    have hXY_union : X ∪ Y = A ∪ B := Finset.union_sdiff_of_subset hX
    have hXY_inter : X ∩ Y = ∅ := Finset.disjoint_iff_inter_eq_empty.mp Finset.disjoint_sdiff
    have hsub := hf.apply X Y
    change f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y at hsub
    rw [hXY_union, hXY_inter, hf0, add_zero, hsum_AB, ← hXY_union,
      Finset.sum_union Finset.disjoint_sdiff] at hsub
    have h1 : (∑ x ∈ X, f {x}) + f Y ≤ f X + f Y :=
      (add_le_add le_rfl (hZ_le Y hY)).trans hsub
    exact le_of_add_le_add_right h1
  rw [submodModularIndep_iff, isSubmodModularOn_iff]
  intro X hX j hj
  rw [Finset.mem_sdiff] at hj
  have hins : insert j X ⊆ A ∪ B := Finset.insert_subset_iff.mpr ⟨hj.1, hX⟩
  rw [marginalReturn_def, hX_eq (insert j X) hins, hX_eq X hX, Finset.sum_insert hj.2,
    add_sub_cancel_right]

end Hierarchy

/-! ### Collapse theorems for modular and weighted set-cover functions -/

section Collapse

variable {E U K : Type*} [DecidableEq E] [AddCommGroup K]

/-- Every normalized (`f ∅ = 0`) modular set function satisfies modular independence
`SubmodModularIndep f A B` for all finite subsets `A` and `B`. -/
theorem submodModularIndep_of_modular {f : Finset E → K}
    (hmod : ∀ S T : Finset E, f (S ∪ T) + f (S ∩ T) = f S + f T) (hf0 : f ∅ = 0)
    (A B : Finset E) :
    SubmodModularIndep f A B := by
  rw [submodModularIndep_iff, isSubmodModularOn_iff]
  intro X _ j hj
  have hjX : j ∉ X := (Finset.mem_sdiff.mp hj).2
  have hm := hmod {j} X
  rw [Finset.singleton_union, Finset.singleton_inter_of_notMem hjX, hf0, add_zero] at hm
  rw [marginalReturn_def, hm, add_sub_cancel_right]

variable [DecidableEq U] [PartialOrder K] [IsOrderedAddMonoid K]

/-- For a weighted set-cover function `setCoverFn γ w` with nonnegative weights
`hw : ∀ u, 0 ≤ w u`, `A` and `B` are pairwise independent if and only if every universe element
`u ∈ γ a ∩ γ b` shared by any `a ∈ A` and `b ∈ B` has weight zero. -/
theorem submodPairwiseIndep_setCoverFn_iff (γ : E → Finset U) {w : U → K} (hw : ∀ u, 0 ≤ w u)
    (A B : Finset E) :
    SubmodPairwiseIndep (setCoverFn γ w) A B ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ u ∈ γ a ∩ γ b, w u = 0 := by
  rw [submodPairwiseIndep_iff_forall_jointIndep (setCoverFn_empty γ w)]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ ?_
  rw [submodJointIndep_iff, submodMutualInfo_setCoverFn, Finset.singleton_biUnion,
    Finset.singleton_biUnion]
  exact Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hw u

/-- For any weighted set-cover function `setCoverFn γ w` with nonnegative weights
`hw : ∀ u, 0 ≤ w u`, pairwise independence implies joint independence
(`\mathrm{PI} \implies \mathrm{JI}`). -/
theorem SubmodPairwiseIndep.jointIndep_of_setCoverFn (γ : E → Finset U) {w : U → K}
    (hw : ∀ u, 0 ≤ w u) {A B : Finset E} (h : SubmodPairwiseIndep (setCoverFn γ w) A B) :
    SubmodJointIndep (setCoverFn γ w) A B := by
  rw [submodPairwiseIndep_setCoverFn_iff γ hw] at h
  rw [submodJointIndep_iff, submodMutualInfo_setCoverFn]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hu).1 with ⟨a, ha, hua⟩
  rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hu).2 with ⟨b, hb, hub⟩
  exact h a ha b hb u (Finset.mem_inter.mpr ⟨hua, hub⟩)

/-- **Weighted Set-Cover Independence Collapse**: for any weighted set-cover function
`setCoverFn γ w` with nonnegative weights `hw : ∀ u, 0 ≤ w u`, joint independence (`\mathrm{JI}`),
marginal independence (`\mathrm{MI}`), subset marginal independence (`\mathrm{SMI}`), and
pairwise independence (`\mathrm{PI}`) are all equivalent. -/
theorem submodJointIndep_tfae_of_setCoverFn (γ : E → Finset U) {w : U → K} (hw : ∀ u, 0 ≤ w u)
    (A B : Finset E) :
    List.TFAE
      [SubmodJointIndep (setCoverFn γ w) A B,
       SubmodMarginalIndep (setCoverFn γ w) A B,
       SubmodSubsetMarginalIndep (setCoverFn γ w) A B,
       SubmodPairwiseIndep (setCoverFn γ w) A B] := by
  tfae_have 1 → 2 := fun h ↦
    h.marginalIndep_of_monotone (isSubmodular_setCoverFn γ hw) (monotone_setCoverFn γ hw)
      (setCoverFn_empty γ w)
  tfae_have 2 → 3 := fun h ↦
    h.subsetMarginalIndep_of_monotone (isSubmodular_setCoverFn γ hw) (monotone_setCoverFn γ hw)
      (setCoverFn_empty γ w)
  tfae_have 3 → 4 := fun h ↦ h.pairwiseIndep
  tfae_have 4 → 1 := fun h ↦ h.jointIndep_of_setCoverFn γ hw
  tfae_finish

end Collapse

/-! ### Concrete polymatroid counterexamples for all seven non-implications -/

section Counterexamples

private def setCoverWitnessFamily : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {0}
  | 2 => {2}

private lemma setCoverWitness_jointIndep :
    SubmodJointIndep (cardSetCoverFn setCoverWitnessFamily) ({0, 1} : Finset (Fin 3)) {2} := by
  rw [submodJointIndep_iff, submodMutualInfo_cardSetCoverFn]
  have hinter :
      ({0, 1} : Finset (Fin 3)).biUnion setCoverWitnessFamily ∩
        ({2} : Finset (Fin 3)).biUnion setCoverWitnessFamily = ∅ := by decide
  rw [hinter, Finset.card_empty, Nat.cast_zero]

private lemma setCoverWitness_not_subsetModularIndep :
    ¬ SubmodSubsetModularIndep (cardSetCoverFn setCoverWitnessFamily)
      ({0, 1} : Finset (Fin 3)) {2} := by
  intro h
  rw [submodSubsetModularIndep_iff, isSubmodModularOn_iff] at h
  have hm := h.1 {0} (by decide) 1 (by decide)
  rw [marginalReturn_def, cardSetCoverFn_def, cardSetCoverFn_def, cardSetCoverFn_def] at hm
  have hc1 : ((insert (1 : Fin 3) ({0} : Finset (Fin 3))).biUnion setCoverWitnessFamily).card = 2 :=
    by decide
  have hc2 : (({0} : Finset (Fin 3)).biUnion setCoverWitnessFamily).card = 2 := by decide
  have hc3 : (({1} : Finset (Fin 3)).biUnion setCoverWitnessFamily).card = 1 := by decide
  rw [hc1, hc2, hc3] at hm
  norm_num at hm

private lemma isSubmodModularOn_cappedCardFn_three {S₁ S₂ : Finset (Fin 4)} (hS₂ : S₂.card ≤ 2) :
    IsSubmodModularOn (cappedCardFn 3) S₁ S₂ := by
  rw [isSubmodModularOn_iff]
  intro X hX j hj
  have hjX : j ∉ X := (Finset.mem_sdiff.mp hj).2
  have hX2 : X.card ≤ 2 := (Finset.card_le_card hX).trans hS₂
  rw [marginalReturn_def, cappedCardFn_def, cappedCardFn_def, cappedCardFn_def,
    Finset.card_insert_of_notMem hjX, Finset.card_singleton]
  have hmin1 : min ((X.card + 1 : ℕ) : ℝ) ((3 : ℕ) : ℝ) = ((X.card + 1 : ℕ) : ℝ) :=
    min_eq_left (by exact_mod_cast (by omega : X.card + 1 ≤ 3))
  have hmin2 : min (X.card : ℝ) ((3 : ℕ) : ℝ) = (X.card : ℝ) :=
    min_eq_left (by exact_mod_cast (by omega : X.card ≤ 3))
  have hmin3 : min ((1 : ℕ) : ℝ) ((3 : ℕ) : ℝ) = 1 := by norm_num
  rw [hmin1, hmin2, hmin3, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

private lemma cappedThreeWitness_subsetModularIndep :
    SubmodSubsetModularIndep (cappedCardFn 3) ({0, 1} : Finset (Fin 4)) {2, 3} :=
  submodSubsetModularIndep_iff.mpr
    ⟨isSubmodModularOn_cappedCardFn_three (by decide),
     isSubmodModularOn_cappedCardFn_three (by decide)⟩

private lemma cappedThreeWitness_not_jointIndep :
    ¬ SubmodJointIndep (cappedCardFn 3) ({0, 1} : Finset (Fin 4)) {2, 3} := by
  intro h
  rw [submodJointIndep_iff, submodMutualInfo_eq_of_map_empty (cappedCardFn_empty 3),
    cappedCardFn_def, cappedCardFn_def, cappedCardFn_def] at h
  have hcA : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hcB : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  have hcAB : (({0, 1} : Finset (Fin 4)) ∪ {2, 3}).card = 4 := by decide
  rw [hcA, hcB, hcAB] at h
  norm_num at h

/-- Concrete polymatroid counterexample showing `\mathrm{JI} \not\implies \mathrm{SModI}` on
disjoint subsets. -/
theorem exists_polymatroid_jointIndep_not_subsetModularIndep :
    ∃ (f : Finset (Fin 3) → ℝ) (A B : Finset (Fin 3)),
      IsPolymatroidFn f ∧ Disjoint A B ∧
        SubmodJointIndep f A B ∧ ¬ SubmodSubsetModularIndep f A B :=
  ⟨cardSetCoverFn setCoverWitnessFamily, {0, 1}, {2},
    isPolymatroidFn_cardSetCoverFn setCoverWitnessFamily, by decide,
    setCoverWitness_jointIndep, setCoverWitness_not_subsetModularIndep⟩

/-- Concrete polymatroid counterexample showing `\mathrm{JI} \not\implies \mathrm{ModI}` on
disjoint subsets. -/
theorem exists_polymatroid_jointIndep_not_modularIndep :
    ∃ (f : Finset (Fin 3) → ℝ) (A B : Finset (Fin 3)),
      IsPolymatroidFn f ∧ Disjoint A B ∧
        SubmodJointIndep f A B ∧ ¬ SubmodModularIndep f A B :=
  ⟨cardSetCoverFn setCoverWitnessFamily, {0, 1}, {2},
    isPolymatroidFn_cardSetCoverFn setCoverWitnessFamily, by decide,
    setCoverWitness_jointIndep, fun h ↦ setCoverWitness_not_subsetModularIndep h.subsetModularIndep⟩

/-- Concrete polymatroid counterexample showing `\mathrm{SModI} \not\implies \mathrm{ModI}` on
disjoint subsets. -/
theorem exists_polymatroid_subsetModularIndep_not_modularIndep :
    ∃ (f : Finset (Fin 4) → ℝ) (A B : Finset (Fin 4)),
      IsPolymatroidFn f ∧ Disjoint A B ∧
        SubmodSubsetModularIndep f A B ∧ ¬ SubmodModularIndep f A B :=
  ⟨cappedCardFn 3, {0, 1}, {2, 3}, isPolymatroidFn_cappedCardFn 3, by decide,
    cappedThreeWitness_subsetModularIndep,
    fun h ↦ cappedThreeWitness_not_jointIndep (h.jointIndep (cappedCardFn_empty 3) (by decide))⟩

/-- Concrete polymatroid counterexample showing `\mathrm{SModI} \not\implies \mathrm{JI}` on
disjoint subsets. -/
theorem exists_polymatroid_subsetModularIndep_not_jointIndep :
    ∃ (f : Finset (Fin 4) → ℝ) (A B : Finset (Fin 4)),
      IsPolymatroidFn f ∧ Disjoint A B ∧
        SubmodSubsetModularIndep f A B ∧ ¬ SubmodJointIndep f A B :=
  ⟨cappedCardFn 3, {0, 1}, {2, 3}, isPolymatroidFn_cappedCardFn 3, by decide,
    cappedThreeWitness_subsetModularIndep, cappedThreeWitness_not_jointIndep⟩

/-- Concrete polymatroid counterexample showing `\mathrm{MI} \not\implies \mathrm{SModI}` on
disjoint subsets. -/
theorem exists_polymatroid_marginalIndep_not_subsetModularIndep :
    ∃ (f : Finset (Fin 3) → ℝ) (A B : Finset (Fin 3)),
      IsPolymatroidFn f ∧ Disjoint A B ∧
        SubmodMarginalIndep f A B ∧ ¬ SubmodSubsetModularIndep f A B :=
  have hf := isPolymatroidFn_cardSetCoverFn setCoverWitnessFamily
  ⟨cardSetCoverFn setCoverWitnessFamily, {0, 1}, {2}, hf, by decide,
    setCoverWitness_jointIndep.marginalIndep hf.submodular hf.map_empty (by decide),
    setCoverWitness_not_subsetModularIndep⟩

/-- Concrete polymatroid counterexample showing `\mathrm{MI} \not\implies \mathrm{JI}` on
disjoint subsets. -/
theorem exists_polymatroid_marginalIndep_not_jointIndep :
    ∃ (f : Finset (Fin 4) → ℝ) (A B : Finset (Fin 4)),
      IsPolymatroidFn f ∧ Disjoint A B ∧
        SubmodMarginalIndep f A B ∧ ¬ SubmodJointIndep f A B :=
  ⟨cappedCardFn 3, {0, 1}, {2, 3}, isPolymatroidFn_cappedCardFn 3, by decide,
    cappedThreeWitness_subsetModularIndep.marginalIndep (by decide),
    cappedThreeWitness_not_jointIndep⟩

private lemma marginalReturn_cappedCardFn_two_singleton {x y : Fin 3} (hxy : x ≠ y) :
    marginalReturn (cappedCardFn 2) x {y} = cappedCardFn 2 {x} := by
  rw [marginalReturn_def, cappedCardFn_def, cappedCardFn_def, cappedCardFn_def,
    Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hxy),
    Finset.card_singleton]
  norm_num

/-- Concrete polymatroid counterexample showing `\mathrm{PI} \not\implies \mathrm{MI}` on
disjoint subsets. -/
theorem exists_polymatroid_pairwiseIndep_not_marginalIndep :
    ∃ (f : Finset (Fin 3) → ℝ) (A B : Finset (Fin 3)),
      IsPolymatroidFn f ∧ Disjoint A B ∧
        SubmodPairwiseIndep f A B ∧ ¬ SubmodMarginalIndep f A B := by
  refine ⟨cappedCardFn 2, {0, 1}, {2}, isPolymatroidFn_cappedCardFn 2, by decide, ?_, ?_⟩
  · rw [submodPairwiseIndep_iff]
    intro a ha b hb
    have hne : ∀ x ∈ ({0, 1} : Finset (Fin 3)), ∀ y ∈ ({2} : Finset (Fin 3)), x ≠ y := by decide
    have hab := hne a ha b hb
    exact ⟨marginalReturn_cappedCardFn_two_singleton hab,
      marginalReturn_cappedCardFn_two_singleton hab.symm⟩
  · intro h
    rw [submodMarginalIndep_iff] at h
    have hm := h.2 2 (by decide)
    rw [marginalReturn_def, cappedCardFn_def, cappedCardFn_def, cappedCardFn_def] at hm
    have hc1 : (insert (2 : Fin 3) ({0, 1} : Finset (Fin 3))).card = 3 := by decide
    have hc2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hc3 : ({2} : Finset (Fin 3)).card = 1 := by decide
    rw [hc1, hc2, hc3] at hm
    norm_num at hm

end Counterexamples

end PaperLib.InformationTheory
