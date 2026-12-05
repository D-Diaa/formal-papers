module

public import PaperLib.Algebra.Universal.Clone.Completeness
public import Mathlib.Order.Atoms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Zhegalkin ANF, Post's Five Maximal Clones, and Functional Completeness

This module develops the Zhegalkin Algebraic Normal Form (ANF) Möbius involution over
`ZMod 2` for Boolean operations `(Fin n → Bool) → Bool`, characterizes affine Boolean functions
via explicit linear-plus-constant expansions, ANF degree at most one, and ternary exclusive-or
preservation, constructs Post's five maximal clones (`T₀`, `T₁`, `M`, `D`, `L`) inside `Clone Bool`,
proves Post's functional completeness criterion (`postFiveMaximalClones_functionalComplete_iff`),
establishes maximality (`IsCoatom`) and pairwise non-containment of all five clones, and classifies
binary Sheffer operations as precisely `boolNand` and `boolNor`, all under standard Lean axioms.

## Main declarations

- `Data.BitVecPostCloneVector.boolSupport`, `Data.BitVecPostCloneVector.boolOfSupport`,
  `Data.BitVecPostCloneVector.boolSupportEquiv`: canonical bijection between Boolean vectors and
  coordinate support subsets.
- `Data.BitVecPostCloneVector.zhegalkinEval`, `Data.BitVecPostCloneVector.zhegalkinCoeff`,
  `Data.BitVecPostCloneVector.zhegalkinEquiv`, `Data.BitVecPostCloneVector.zhegalkinLinearEval`,
  `Data.BitVecPostCloneVector.IsAffineBool`,
  `Data.BitVecPostCloneVector.booleanZhegalkin_anfMobius_bijection`: Zhegalkin ANF Möbius
  inversion and the three equivalent characterizations of affine Boolean functions.
- `Data.BitVecPostCloneVector.IsZeroPreserving`, `Data.BitVecPostCloneVector.IsOnePreserving`,
  `Data.BitVecPostCloneVector.IsMonotoneBool`, `Data.BitVecPostCloneVector.IsSelfDualBool`,
  `Data.BitVecPostCloneVector.postCloneT0`, `Data.BitVecPostCloneVector.postCloneT1`,
  `Data.BitVecPostCloneVector.postCloneM`, `Data.BitVecPostCloneVector.postCloneD`,
  `Data.BitVecPostCloneVector.postCloneL`: Post's five maximal clones and their membership APIs.
- `Data.BitVecPostCloneVector.postFiveMaximalClones_functionalComplete_iff`,
  `Data.BitVecPostCloneVector.isFunctionallyComplete_iff_exists_not_mem_postClones`,
  `Data.BitVecPostCloneVector.isCoatom_postCloneT0`,
  `Data.BitVecPostCloneVector.isCoatom_postCloneT1`,
  `Data.BitVecPostCloneVector.isCoatom_postCloneM`,
  `Data.BitVecPostCloneVector.isCoatom_postCloneD`,
  `Data.BitVecPostCloneVector.isCoatom_postCloneL`: Post's completeness theorem and coatom
  maximality in `Clone Bool`.
- `Data.BitVecPostCloneVector.boolNand`, `Data.BitVecPostCloneVector.boolNor`,
  `Data.BitVecPostCloneVector.isShefferOp_boolNand`,
  `Data.BitVecPostCloneVector.isShefferOp_boolNor`,
  `Data.BitVecPostCloneVector.isShefferOp_binary_iff`: Sheffer completeness and classification of
  binary single-generator Boolean operations.
-/

public section

namespace Data.BitVecPostCloneVector

open PaperLib

section ZhegalkinANF

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma boolToZMod2_injective : Function.Injective boolToZMod2 := fun a b h ↦ by
  cases a <;> cases b <;> revert h <;> decide

private lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by cases a <;> cases b <;> decide

private lemma boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by cases a <;> cases b <;> decide

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by fin_cases z <;> decide

private lemma boolToZMod2_natModTwo (m : ℕ) : boolToZMod2 (m % 2 == 1) = (m : ZMod 2) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have hm : m = 2 * (m / 2) := by omega
    rw [h, hm, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]; decide
  · have hm : m = 2 * (m / 2) + 1 := by omega
    rw [h, hm, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
      zero_mul, zero_add, Nat.cast_one]; decide

private lemma boolToZMod2_parity {α : Type*} (s : Finset α) (p : α → Bool) :
    boolToZMod2 ((s.filter fun a ↦ p a = true).card % 2 == 1) = ∑ a ∈ s, boolToZMod2 (p a) := by
  rw [boolToZMod2_natModTwo]
  have hsum : (∑ a ∈ s, boolToZMod2 (p a)) = ∑ a ∈ s, if p a = true then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by cases p a <;> rfl
  rw [hsum, Finset.sum_boole]

/-- The support subset `{i : Fin n | x i = true}` of a Boolean vector `x : Fin n → Bool`. -/
@[expose] def boolSupport {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = true

/-- Definitional unfolding of `boolSupport`. -/
lemma boolSupport_def {n : ℕ} (x : Fin n → Bool) :
    boolSupport x = Finset.univ.filter fun i ↦ x i = true := by rfl

/-- Membership characterization for `boolSupport`. -/
@[simp, grind =] theorem mem_boolSupport_iff {n : ℕ} {x : Fin n → Bool} {i : Fin n} :
    i ∈ boolSupport x ↔ x i = true := by simp [boolSupport_def]

/-- The characteristic Boolean vector `fun i ↦ decide (i ∈ S)` of a coordinate subset
`S : Finset (Fin n)`. -/
@[expose] def boolOfSupport {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ S)

/-- Definitional unfolding of `boolOfSupport`. -/
lemma boolOfSupport_def {n : ℕ} (S : Finset (Fin n)) :
    boolOfSupport S = fun i ↦ decide (i ∈ S) := by rfl

/-- Evaluation rule for `boolOfSupport`. -/
@[simp, grind =] theorem boolOfSupport_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    boolOfSupport S i = decide (i ∈ S) := by rfl

/-- Recovering a Boolean vector from its support subset. -/
@[simp, grind =] theorem boolOfSupport_boolSupport {n : ℕ} (x : Fin n → Bool) :
    boolOfSupport (boolSupport x) = x := by
  ext i; simp [boolOfSupport_apply, mem_boolSupport_iff]

/-- Recovering a coordinate subset from its characteristic Boolean vector. -/
@[simp, grind =] theorem boolSupport_boolOfSupport {n : ℕ} (S : Finset (Fin n)) :
    boolSupport (boolOfSupport S) = S := by
  ext i; simp [mem_boolSupport_iff, boolOfSupport_apply]

/-- Canonical equivalence between Boolean vectors `Fin n → Bool` and subsets of `Fin n`. -/
def boolSupportEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := boolSupport
  invFun := boolOfSupport
  left_inv := boolOfSupport_boolSupport
  right_inv := boolSupport_boolOfSupport

/-- Definitional unfolding of the forward map of `boolSupportEquiv`. -/
lemma boolSupportEquiv_def (n : ℕ) : ⇑(boolSupportEquiv n) = boolSupport := by rfl

/-- Forward application of `boolSupportEquiv`. -/
@[simp, grind =] theorem boolSupportEquiv_apply (n : ℕ) (x : Fin n → Bool) :
    boolSupportEquiv n x = boolSupport x := by rfl

/-- Inverse application of `boolSupportEquiv`. -/
@[simp, grind =] theorem boolSupportEquiv_symm_apply (n : ℕ) (S : Finset (Fin n)) :
    (boolSupportEquiv n).symm S = boolOfSupport S := by rfl

/-- Coordinatewise Boolean order corresponds to inclusion of supports. -/
theorem boolSupport_le_iff {n : ℕ} {x y : Fin n → Bool} :
    x ≤ y ↔ boolSupport x ⊆ boolSupport y := by
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [mem_boolSupport_iff] at hi ⊢; have hle := h i; rw [hi] at hle
    exact Bool.eq_true_of_true_le hle
  · cases hxi : x i with
    | false => exact Bool.false_le _
    | true => rw [mem_boolSupport_iff.mp (h (mem_boolSupport_iff.mpr hxi))]

/-- Inclusion of supports corresponds to coordinatewise order of characteristic vectors. -/
theorem boolOfSupport_le_iff {n : ℕ} {S T : Finset (Fin n)} :
    boolOfSupport S ≤ boolOfSupport T ↔ S ⊆ T := by
  rw [boolSupport_le_iff, boolSupport_boolOfSupport, boolSupport_boolOfSupport]

/-- Evaluation of a Zhegalkin Algebraic Normal Form (ANF) polynomial with coefficient table
`c : Finset (Fin n) → Bool` on input vector `x : Fin n → Bool`. -/
def zhegalkinEval {n : ℕ} (c : Finset (Fin n) → Bool) (x : Fin n → Bool) : Bool :=
  ((boolSupport x).powerset.filter fun S ↦ c S = true).card % 2 == 1

/-- Definitional unfolding of `zhegalkinEval`. -/
lemma zhegalkinEval_def {n : ℕ} (c : Finset (Fin n) → Bool) (x : Fin n → Bool) :
    zhegalkinEval c x = (((boolSupport x).powerset.filter fun S ↦ c S = true).card % 2 == 1) := by
  rfl

/-- Möbius transform extracting the Zhegalkin ANF coefficient of `f : (Fin n → Bool) → Bool` at
monomial subset `S : Finset (Fin n)`. -/
def zhegalkinCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : Bool :=
  (S.powerset.filter fun T ↦ f (boolOfSupport T) = true).card % 2 == 1

/-- Definitional unfolding of `zhegalkinCoeff`. -/
lemma zhegalkinCoeff_def {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    zhegalkinCoeff f S =
      ((S.powerset.filter fun T ↦ f (boolOfSupport T) = true).card % 2 == 1) := by rfl

private lemma boolToZMod2_zhegalkinEval {n : ℕ} (c : Finset (Fin n) → Bool) (x : Fin n → Bool) :
    boolToZMod2 (zhegalkinEval c x) = ∑ S ∈ (boolSupport x).powerset, boolToZMod2 (c S) := by
  rw [zhegalkinEval_def]; exact boolToZMod2_parity (boolSupport x).powerset c

private lemma boolToZMod2_zhegalkinCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    boolToZMod2 (zhegalkinCoeff f S) = ∑ T ∈ S.powerset, boolToZMod2 (f (boolOfSupport T)) := by
  rw [zhegalkinCoeff_def]; exact boolToZMod2_parity S.powerset fun T ↦ f (boolOfSupport T)

private lemma mobius_involution_zmod2 {n : ℕ} (U : Finset (Fin n)) (g : Finset (Fin n) → ZMod 2) :
    (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, g T) = g U := by
  have h1 : (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, g T) =
      ∑ S ∈ U.powerset, ∑ T ∈ U.powerset, if T ⊆ S then g T else 0 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hTS ↦ ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h ↦ h.2⟩
  rw [h1, Finset.sum_comm]
  have h2 : (∑ T ∈ U.powerset, ∑ S ∈ U.powerset, if T ⊆ S then g T else 0) =
      ∑ T ∈ U.powerset, if T = U then g U else 0 := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    split_ifs with heq
    · subst heq; rw [Finset.sum_eq_single T]
      · simp
      · intro S hS hST; exact ite_eq_right_iff.mpr fun hTS ↦
          absurd (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) hTS) hST
      · intro hnot; exact absurd hT hnot
    · obtain ⟨j, hjU, hjT⟩ := Finset.not_subset.mp fun hUT ↦
        heq (Finset.Subset.antisymm hTU hUT)
      refine Finset.sum_involution (fun S _ ↦ if j ∈ S then S.erase j else insert j S) ?_ ?_ ?_ ?_
      · intro S _
        have hsub : (T ⊆ if j ∈ S then S.erase j else insert j S) ↔ T ⊆ S := by
          by_cases hjS : j ∈ S
          · simp only [hjS, ↓reduceIte]; exact Finset.subset_erase.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h,
            hjT⟩⟩
          · simp only [hjS, ↓reduceIte]
            exact ⟨fun h i hi ↦ (Finset.mem_insert.mp (h hi)).resolve_left
              (fun hij ↦ hjT (hij ▸ hi)), fun h ↦ h.trans (Finset.subset_insert j S)⟩
        by_cases hTS : T ⊆ S
        · simp [hTS, hsub.mpr hTS, zmod2_add_self]
        · have hnot' : ¬ T ⊆ if j ∈ S then S.erase j else insert j S := fun h ↦ hTS (hsub.mp h)
          simp [hTS, hnot']
      · intro S _ _ h
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte] at h
          have hm := Finset.notMem_erase j S; rw [h] at hm; exact hm hjS
        · simp only [hjS, ↓reduceIte] at h; exact hjS (h ▸ Finset.mem_insert_self j S)
      · intro S hS; rw [Finset.mem_powerset] at hS ⊢
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte]; exact (Finset.erase_subset j S).trans hS
        · simp only [hjS, ↓reduceIte]; exact Finset.insert_subset hjU hS
      · intro S _
        by_cases hjS : j ∈ S
        · simp [hjS, Finset.insert_erase hjS]
        · simp [hjS, Finset.erase_insert hjS]
  rw [h2, Finset.sum_ite_eq']; simp

/-- Exact Möbius inversion: evaluating the Zhegalkin ANF of `f` recovers `f`. -/
@[simp, grind =] theorem zhegalkinEval_zhegalkinCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    zhegalkinEval (zhegalkinCoeff f) = f := by
  ext x; apply boolToZMod2_injective; rw [boolToZMod2_zhegalkinEval]
  simp_rw [boolToZMod2_zhegalkinCoeff]
  rw [mobius_involution_zmod2 (boolSupport x) (fun T ↦ boolToZMod2 (f (boolOfSupport T))),
    boolOfSupport_boolSupport]

/-- Exact Möbius inversion: taking Zhegalkin coefficients of `zhegalkinEval c` recovers `c`. -/
@[simp, grind =] theorem zhegalkinCoeff_zhegalkinEval {n : ℕ} (c : Finset (Fin n) → Bool) :
    zhegalkinCoeff (zhegalkinEval c) = c := by
  ext S; apply boolToZMod2_injective; rw [boolToZMod2_zhegalkinCoeff]
  simp_rw [boolToZMod2_zhegalkinEval, boolSupport_boolOfSupport]
  exact mobius_involution_zmod2 S (fun T ↦ boolToZMod2 (c T))

/-- Equivalence between `n`-ary Boolean functions and their Zhegalkin ANF coefficient tables. -/
def zhegalkinEquiv (n : ℕ) : ((Fin n → Bool) → Bool) ≃ (Finset (Fin n) → Bool) where
  toFun := zhegalkinCoeff
  invFun := zhegalkinEval
  left_inv := zhegalkinEval_zhegalkinCoeff
  right_inv := zhegalkinCoeff_zhegalkinEval

/-- Definitional unfolding of `zhegalkinEquiv`. -/
lemma zhegalkinEquiv_def (n : ℕ) : ⇑(zhegalkinEquiv n) = zhegalkinCoeff := by rfl

/-- Forward application of `zhegalkinEquiv`. -/
@[simp, grind =] theorem zhegalkinEquiv_apply (n : ℕ) (f : (Fin n → Bool) → Bool) :
    zhegalkinEquiv n f = zhegalkinCoeff f := by rfl

/-- Inverse application of `zhegalkinEquiv`. -/
@[simp, grind =] theorem zhegalkinEquiv_symm_apply (n : ℕ) (c : Finset (Fin n) → Bool) :
    (zhegalkinEquiv n).symm c = zhegalkinEval c := by rfl

/-- Purely linear Boolean functional `⨁_{i : c i} x i` over `ZMod 2`. -/
def zhegalkinLinearEval {n : ℕ} (c : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  (Finset.univ.filter fun i : Fin n ↦ c i = true ∧ x i = true).card % 2 == 1

/-- Definitional unfolding of `zhegalkinLinearEval`. -/
lemma zhegalkinLinearEval_def {n : ℕ} (c x : Fin n → Bool) :
    zhegalkinLinearEval c x =
      ((Finset.univ.filter fun i : Fin n ↦ c i = true ∧ x i = true).card % 2 == 1) := by rfl

private lemma boolToZMod2_zhegalkinLinearEval {n : ℕ} (c x : Fin n → Bool) :
    boolToZMod2 (zhegalkinLinearEval c x) =
      ∑ i : Fin n, boolToZMod2 (c i) * boolToZMod2 (x i) := by
  rw [zhegalkinLinearEval_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ c i = true ∧ x i = true) =
      Finset.univ.filter fun i : Fin n ↦ (c i && x i) = true := by
    ext i; simp [Bool.and_eq_true]
  rw [hfilt, boolToZMod2_parity Finset.univ (fun i ↦ c i && x i)]
  refine Finset.sum_congr rfl fun i _ ↦ boolToZMod2_and (c i) (x i)

/-- The zero coefficient vector evaluates to `false` everywhere under `zhegalkinLinearEval`. -/
@[simp, grind =] theorem zhegalkinLinearEval_false {n : ℕ} (x : Fin n → Bool) :
    zhegalkinLinearEval (fun _ ↦ false) x = false := by
  apply boolToZMod2_injective; rw [boolToZMod2_zhegalkinLinearEval]; simp [boolToZMod2]

/-- Evaluating `zhegalkinLinearEval c` on the all-false vector yields `false`. -/
@[simp, grind =] theorem zhegalkinLinearEval_apply_false {n : ℕ} (c : Fin n → Bool) :
    zhegalkinLinearEval c (fun _ ↦ false) = false := by
  apply boolToZMod2_injective; rw [boolToZMod2_zhegalkinLinearEval]; simp [boolToZMod2]

/-- `zhegalkinLinearEval` on a single-coordinate indicator vector extracts that coordinate. -/
@[simp] theorem zhegalkinLinearEval_single {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    zhegalkinLinearEval (fun j ↦ decide (j = i)) x = x i := by
  apply boolToZMod2_injective; rw [boolToZMod2_zhegalkinLinearEval, Finset.sum_eq_single i]
  · simp [boolToZMod2]
  · intro j _ hji; simp [boolToZMod2, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `zhegalkinLinearEval c` is additive with respect to coordinatewise exclusive-or. -/
theorem zhegalkinLinearEval_xor {n : ℕ} (c x y : Fin n → Bool) :
    zhegalkinLinearEval c (fun i ↦ xor (x i) (y i)) =
      xor (zhegalkinLinearEval c x) (zhegalkinLinearEval c y) := by
  apply boolToZMod2_injective; rw [boolToZMod2_xor]
  simp_rw [boolToZMod2_zhegalkinLinearEval, boolToZMod2_xor, mul_add, Finset.sum_add_distrib]

/-- An `n`-ary Boolean operation `f` is affine over `ZMod 2` (Post class $L$) if there exist
`c₀ : Bool` and `c : Fin n → Bool` such that `f x = xor c₀ (zhegalkinLinearEval c x)` for all
`x`. -/
def IsAffineBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (c₀ : Bool) (c : Fin n → Bool), ∀ x, f x = xor c₀ (zhegalkinLinearEval c x)

/-- Definitional unfolding of `IsAffineBool`. -/
lemma isAffineBool_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsAffineBool f =
      ∃ (c₀ : Bool) (c : Fin n → Bool), ∀ x, f x = xor c₀ (zhegalkinLinearEval c x) := by rfl

/-- Characterization of `IsAffineBool`. -/
@[simp, grind =] lemma isAffineBool_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsAffineBool f ↔
      ∃ (c₀ : Bool) (c : Fin n → Bool), ∀ x, f x = xor c₀ (zhegalkinLinearEval c x) := by rfl

private def affineCoeffTable {n : ℕ} (c₀ : Bool) (c : Fin n → Bool) (S : Finset (Fin n)) : Bool :=
  decide ((S = ∅ ∧ c₀ = true) ∨ ∃ i : Fin n, S = {i} ∧ c i = true)

private lemma zhegalkinEval_affine_coeffs {n : ℕ} (c₀ : Bool) (c : Fin n → Bool) (x : Fin n →
    Bool) :
    zhegalkinEval (affineCoeffTable c₀ c) x = xor c₀ (zhegalkinLinearEval c x) := by
  apply boolToZMod2_injective
  rw [boolToZMod2_zhegalkinEval, boolToZMod2_xor, boolToZMod2_zhegalkinLinearEval]
  have hterm : ∀ S : Finset (Fin n),
      boolToZMod2 (affineCoeffTable c₀ c S) =
        (if S = ∅ then boolToZMod2 c₀ else 0) +
          ∑ i : Fin n, if S = {i} then boolToZMod2 (c i) else 0 := by
    intro S; by_cases h0 : S = ∅
    · subst h0
      have hne : ∀ i : Fin n, (∅ : Finset (Fin n)) ≠ {i} := fun i h ↦
        (Finset.singleton_ne_empty i).symm h
      simp [affineCoeffTable, hne, boolToZMod2]
    · by_cases h1 : ∃ i : Fin n, S = {i}
      · rcases h1 with ⟨i, rfl⟩
        have hsum : (∑ j : Fin n, if ({i} : Finset (Fin n)) = {j} then
            boolToZMod2 (c j) else 0) = boolToZMod2 (c i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.singleton_injective h).symm hji
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hcs : affineCoeffTable c₀ c {i} = c i := by
          dsimp only [affineCoeffTable]; cases hci : c i
          · exact decide_eq_false fun h ↦ by
              rcases h with ⟨h0', _⟩ | ⟨j, hj, hcj⟩
              · exact h0 h0'
              · rw [Finset.singleton_injective hj] at hci; exact Bool.false_ne_true (hci ▸ hcj)
          · exact decide_eq_true (Or.inr ⟨i, rfl, hci⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hsum, zero_add, hcs]
      · have hsum : (∑ j : Fin n, if S = {j} then boolToZMod2 (c j) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨j, h⟩ h1
        have hcs : affineCoeffTable c₀ c S = false := decide_eq_false fun h ↦ by
          rcases h with ⟨hS, _⟩ | ⟨j, hj, _⟩ <;> [exact h0 hS; exact h1 ⟨j, hj⟩]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hsum, add_zero, hcs]; rfl
  simp_rw [hterm, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_ite_eq']; simp
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_ite_eq']; by_cases hi : i ∈ boolSupport x
    · simp [show ({i} : Finset (Fin n)) ∈ (boolSupport x).powerset from by simpa using hi,
        mem_boolSupport_iff.mp hi, boolToZMod2]
    · have hxi : x i = false := Bool.eq_false_iff.mpr fun h ↦ hi (mem_boolSupport_iff.mpr h)
      simp [show ({i} : Finset (Fin n)) ∉ (boolSupport x).powerset from by simpa using hi,
        hxi, boolToZMod2]

/-- An `n`-ary Boolean operation is affine if and only if all Zhegalkin ANF coefficients of degree
at least `2` vanish (every nonzero coefficient has cardinality at most `1`). -/
theorem isAffineBool_iff_zhegalkinCoeff_card_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsAffineBool f ↔ ∀ S, zhegalkinCoeff f S = true → S.card ≤ 1 := by
  constructor
  · rintro ⟨c₀, c, hf⟩ S hS
    have heval : zhegalkinEval (affineCoeffTable c₀ c) = f := funext fun x ↦
      (zhegalkinEval_affine_coeffs c₀ c x).trans (hf x).symm
    have hcoeff : zhegalkinCoeff f = affineCoeffTable c₀ c := by
      rw [← heval, zhegalkinCoeff_zhegalkinEval]
    rw [hcoeff] at hS
    rcases of_decide_eq_true hS with ⟨rfl, _⟩ | ⟨i, rfl, _⟩ <;> simp
  · intro hdeg
    refine ⟨zhegalkinCoeff f ∅, fun i ↦ zhegalkinCoeff f {i}, fun x ↦ ?_⟩
    rw [← zhegalkinEval_affine_coeffs (zhegalkinCoeff f ∅) (fun i ↦ zhegalkinCoeff f {i}) x]
    have hcoeff_eq :
        affineCoeffTable (zhegalkinCoeff f ∅) (fun i ↦ zhegalkinCoeff f {i}) =
          zhegalkinCoeff f := by
      ext S; dsimp only [affineCoeffTable]; by_cases hS : zhegalkinCoeff f S = true
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdeg S hS) with hc0 | hc1
        · obtain rfl := Finset.card_eq_zero.mp hc0; simp [hS]
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1; simp [hS]
      · have hfl : zhegalkinCoeff f S = false := Bool.eq_false_iff.mpr hS
        rw [hfl, decide_eq_false_iff_not]
        rintro (⟨rfl, h0⟩ | ⟨i, rfl, hi⟩) <;> simp_all
    rw [hcoeff_eq, zhegalkinEval_zhegalkinCoeff]

private lemma zhegalkinLinearEval_boolOfSupport_insert {n : ℕ} (c : Fin n → Bool)
    {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    zhegalkinLinearEval c (boolOfSupport (insert i S)) =
      xor (c i) (zhegalkinLinearEval c (boolOfSupport S)) := by
  have hvec : boolOfSupport (insert i S) = fun j ↦ xor (decide (j = i)) (boolOfSupport S j) := by
    ext j; by_cases hji : j = i <;> simp [boolOfSupport_apply, hji, hi]
  rw [hvec, zhegalkinLinearEval_xor]; congr 1
  apply boolToZMod2_injective; rw [boolToZMod2_zhegalkinLinearEval, Finset.sum_eq_single i]
  · simp [boolToZMod2]
  · intro j _ hji; simp [boolToZMod2, hji]
  · intro him; exact absurd (Finset.mem_univ i) him

/-- An `n`-ary Boolean operation is affine if and only if it preserves the ternary Mal'cev
exclusive-or operation `(x, y, z) ↦ x ⊕ y ⊕ z`. -/
theorem isAffineBool_iff_xor_triple {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsAffineBool f ↔
      ∀ x y z : Fin n → Bool,
        f (fun i ↦ xor (xor (x i) (y i)) (z i)) = xor (xor (f x) (f y)) (f z) := by
  constructor
  · rintro ⟨c₀, c, hf⟩ x y z; simp_rw [hf, zhegalkinLinearEval_xor]
    cases c₀ <;> cases zhegalkinLinearEval c x <;>
      cases zhegalkinLinearEval c y <;> cases zhegalkinLinearEval c z <;> rfl
  · intro hmal
    let c₀ : Bool := f (fun _ ↦ false)
    let g : (Fin n → Bool) → Bool := fun x ↦ xor c₀ (f x)
    have hg0 : g (fun _ ↦ false) = false := by simp [g, c₀]
    have hg_xor : ∀ x y : Fin n → Bool, g (fun i ↦ xor (x i) (y i)) = xor (g x) (g y) :=
      fun x y ↦ by
      have h := hmal x y (fun _ ↦ false)
      have hx : (fun i ↦ xor (xor (x i) (y i)) false) = fun i ↦ xor (x i) (y i) := by
        ext i; simp
      rw [hx] at h; dsimp only [g]; rw [h]
      change xor c₀ (xor (xor (f x) (f y)) c₀) = xor (xor c₀ (f x)) (xor c₀ (f y))
      cases c₀ <;> cases f x <;> cases f y <;> rfl
    let c : Fin n → Bool := fun i ↦ g (fun j ↦ decide (j = i))
    have hg_supp : ∀ S : Finset (Fin n),
        g (boolOfSupport S) = zhegalkinLinearEval c (boolOfSupport S) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty =>
        have he : boolOfSupport (∅ : Finset (Fin n)) = fun _ ↦ false := by
          ext i; simp [boolOfSupport_apply]
        rw [he, hg0, zhegalkinLinearEval_apply_false]
      | @insert i S hi ih =>
        have hvec : boolOfSupport (insert i S) =
            fun j ↦ xor (decide (j = i)) (boolOfSupport S j) := by
          ext j; by_cases hji : j = i <;> simp [boolOfSupport_apply, hji, hi]
        rw [hvec, hg_xor, ih, ← hvec, zhegalkinLinearEval_boolOfSupport_insert c hi]
    refine ⟨c₀, c, fun x ↦ ?_⟩
    have hx : g x = zhegalkinLinearEval c x := by
      simpa [boolOfSupport_boolSupport] using hg_supp (boolSupport x)
    have hfx : f x = xor c₀ (g x) := by dsimp only [g]; cases c₀ <;> cases f x <;> rfl
    rw [hfx, hx]

/-- TFAE equivalence of the three characterizations of affine Boolean functions: explicit linear
plus constant form, Zhegalkin ANF degree at most `1`, and ternary exclusive-or preservation. -/
theorem isAffineBool_characterizations_tfae {n : ℕ} (f : (Fin n → Bool) → Bool) :
    List.TFAE
      [ IsAffineBool f
      , ∀ S, zhegalkinCoeff f S = true → S.card ≤ 1
      , ∀ x y z : Fin n → Bool,
          f (fun i ↦ xor (xor (x i) (y i)) (z i)) = xor (xor (f x) (f y)) (f z) ] := by
  tfae_have 1 ↔ 2 := isAffineBool_iff_zhegalkinCoeff_card_le_one f
  tfae_have 1 ↔ 3 := isAffineBool_iff_xor_triple f
  tfae_finish

/-- Zhegalkin ANF Möbius bijection theorem: `zhegalkinEval` and `zhegalkinCoeff` form mutually
inverse bijections between coefficient tables and `n`-ary Boolean operations, and affine Boolean
operations are precisely those whose ANF coefficients vanish above degree `1`. -/
theorem booleanZhegalkin_anfMobius_bijection (n : ℕ) :
    Function.Bijective (zhegalkinEval (n := n)) ∧
    (∀ f : (Fin n → Bool) → Bool, zhegalkinEval (zhegalkinCoeff f) = f) ∧
    (∀ c : Finset (Fin n) → Bool, zhegalkinCoeff (zhegalkinEval c) = c) ∧
    (∀ f : (Fin n → Bool) → Bool,
      IsAffineBool f ↔ ∀ S, zhegalkinCoeff f S = true → S.card ≤ 1) :=
  ⟨(zhegalkinEquiv n).symm.bijective,
    zhegalkinEval_zhegalkinCoeff,
    zhegalkinCoeff_zhegalkinEval,
    isAffineBool_iff_zhegalkinCoeff_card_le_one⟩

end ZhegalkinANF

section PostClones

/-- The `n`-ary constant `false` Boolean operation. -/
@[expose] def constFalse (n : ℕ) : (Fin n → Bool) → Bool := fun _ ↦ false

/-- Definitional unfolding of `constFalse`. -/
lemma constFalse_def (n : ℕ) : constFalse n = fun _ ↦ false := by rfl

/-- Evaluation of `constFalse`. -/
@[simp, grind =] theorem constFalse_apply (n : ℕ) (x : Fin n → Bool) :
    constFalse n x = false := by rfl

/-- The `n`-ary constant `true` Boolean operation. -/
@[expose] def constTrue (n : ℕ) : (Fin n → Bool) → Bool := fun _ ↦ true

/-- Definitional unfolding of `constTrue`. -/
lemma constTrue_def (n : ℕ) : constTrue n = fun _ ↦ true := by rfl

/-- Evaluation of `constTrue`. -/
@[simp, grind =] theorem constTrue_apply (n : ℕ) (x : Fin n → Bool) :
    constTrue n x = true := by rfl

/-- Unary Boolean negation `x ↦ !(x 0)`. -/
@[expose] def boolNot : (Fin 1 → Bool) → Bool := fun x ↦ !(x 0)

/-- Definitional unfolding of `boolNot`. -/
lemma boolNot_def : boolNot = fun x : Fin 1 → Bool ↦ !(x 0) := by rfl

/-- Evaluation of `boolNot`. -/
@[simp, grind =] theorem boolNot_apply (x : Fin 1 → Bool) : boolNot x = !(x 0) := by rfl

/-- Binary Boolean conjunction `x ↦ x 0 && x 1`. -/
@[expose] def boolAnd : (Fin 2 → Bool) → Bool := fun x ↦ x 0 && x 1

/-- Definitional unfolding of `boolAnd`. -/
lemma boolAnd_def : boolAnd = fun x : Fin 2 → Bool ↦ x 0 && x 1 := by rfl

/-- Evaluation of `boolAnd`. -/
@[simp, grind =] theorem boolAnd_apply (x : Fin 2 → Bool) : boolAnd x = (x 0 && x 1) := by rfl

/-- Binary Boolean disjunction `x ↦ x 0 || x 1`. -/
@[expose] def boolOr : (Fin 2 → Bool) → Bool := fun x ↦ x 0 || x 1

/-- Definitional unfolding of `boolOr`. -/
lemma boolOr_def : boolOr = fun x : Fin 2 → Bool ↦ x 0 || x 1 := by rfl

/-- Evaluation of `boolOr`. -/
@[simp, grind =] theorem boolOr_apply (x : Fin 2 → Bool) : boolOr x = (x 0 || x 1) := by rfl

/-- Binary Boolean exclusive-or `x ↦ xor (x 0) (x 1)`. -/
@[expose] def boolXor : (Fin 2 → Bool) → Bool := fun x ↦ xor (x 0) (x 1)

/-- Definitional unfolding of `boolXor`. -/
lemma boolXor_def : boolXor = fun x : Fin 2 → Bool ↦ xor (x 0) (x 1) := by rfl

/-- Evaluation of `boolXor`. -/
@[simp, grind =] theorem boolXor_apply (x : Fin 2 → Bool) :
    boolXor x = xor (x 0) (x 1) := by rfl

/-- Ternary Boolean exclusive-or `x ↦ xor (xor (x 0) (x 1)) (x 2)`. -/
@[expose] def boolXor3 : (Fin 3 → Bool) → Bool := fun x ↦ xor (xor (x 0) (x 1)) (x 2)

/-- Definitional unfolding of `boolXor3`. -/
lemma boolXor3_def : boolXor3 = fun x : Fin 3 → Bool ↦ xor (xor (x 0) (x 1)) (x 2) := by rfl

/-- Evaluation of `boolXor3`. -/
@[simp, grind =] theorem boolXor3_apply (x : Fin 3 → Bool) :
    boolXor3 x = xor (xor (x 0) (x 1)) (x 2) := by rfl

/-- Ternary Boolean majority operation `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂) ∨ (x₁ ∧ x₂)`. -/
@[expose] def boolMaj : (Fin 3 → Bool) → Bool :=
  fun x ↦ (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- Definitional unfolding of `boolMaj`. -/
lemma boolMaj_def :
    boolMaj = fun x : Fin 3 → Bool ↦ (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) := by rfl

/-- Evaluation of `boolMaj`. -/
@[simp, grind =] theorem boolMaj_apply (x : Fin 3 → Bool) :
    boolMaj x = ((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) := by rfl

/-- Binary Sheffer stroke (NAND) `x ↦ !(x 0 && x 1)`. -/
@[expose] def boolNand : (Fin 2 → Bool) → Bool := fun x ↦ !(x 0 && x 1)

/-- Definitional unfolding of `boolNand`. -/
lemma boolNand_def : boolNand = fun x : Fin 2 → Bool ↦ !(x 0 && x 1) := by rfl

/-- Evaluation of `boolNand`. -/
@[simp, grind =] theorem boolNand_apply (x : Fin 2 → Bool) :
    boolNand x = !(x 0 && x 1) := by rfl

/-- Binary Peirce arrow (NOR) `x ↦ !(x 0 || x 1)`. -/
@[expose] def boolNor : (Fin 2 → Bool) → Bool := fun x ↦ !(x 0 || x 1)

/-- Definitional unfolding of `boolNor`. -/
lemma boolNor_def : boolNor = fun x : Fin 2 → Bool ↦ !(x 0 || x 1) := by rfl

/-- Evaluation of `boolNor`. -/
@[simp, grind =] theorem boolNor_apply (x : Fin 2 → Bool) :
    boolNor x = !(x 0 || x 1) := by rfl

/-- A Boolean operation `f : (Fin n → Bool) → Bool` is zero-preserving (Post class `T₀`) if
`f (fun _ ↦ false) = false`. -/
def IsZeroPreserving {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := f (fun _ ↦ false) = false

/-- Definitional unfolding of `IsZeroPreserving`. -/
lemma isZeroPreserving_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsZeroPreserving f = (f (fun _ ↦ false) = false) := by rfl

/-- Characterization of `IsZeroPreserving`. -/
@[simp, grind =] lemma isZeroPreserving_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsZeroPreserving f ↔ f (fun _ ↦ false) = false := by rfl

/-- A Boolean operation `f : (Fin n → Bool) → Bool` is one-preserving (Post class `T₁`) if
`f (fun _ ↦ true) = true`. -/
def IsOnePreserving {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := f (fun _ ↦ true) = true

/-- Definitional unfolding of `IsOnePreserving`. -/
lemma isOnePreserving_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsOnePreserving f = (f (fun _ ↦ true) = true) := by rfl

/-- Characterization of `IsOnePreserving`. -/
@[simp, grind =] lemma isOnePreserving_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsOnePreserving f ↔ f (fun _ ↦ true) = true := by rfl

/-- A Boolean operation `f : (Fin n → Bool) → Bool` is monotone (Post class `M`) if it preserves
the coordinatewise Boolean order `false ≤ true`. -/
def IsMonotoneBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := Monotone f

/-- Definitional unfolding of `IsMonotoneBool`. -/
lemma isMonotoneBool_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsMonotoneBool f = Monotone f := by rfl

/-- Characterization of `IsMonotoneBool`. -/
@[simp, grind =] lemma isMonotoneBool_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsMonotoneBool f ↔ Monotone f := by rfl

/-- A Boolean operation `f : (Fin n → Bool) → Bool` is self-dual (Post class `D`) if complementing
all inputs complements the output. -/
def IsSelfDualBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, f (fun i ↦ !(x i)) = !(f x)

/-- Definitional unfolding of `IsSelfDualBool`. -/
lemma isSelfDualBool_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSelfDualBool f = ∀ x, f (fun i ↦ !(x i)) = !(f x) := by rfl

/-- Characterization of `IsSelfDualBool`. -/
@[simp, grind =] lemma isSelfDualBool_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSelfDualBool f ↔ ∀ x, f (fun i ↦ !(x i)) = !(f x) := by rfl

/-- Post's maximal clone `T₀` of all positive-arity zero-preserving Boolean operations. -/
def postCloneT0 : Clone Bool where
  ops n := {f | 0 < n ∧ IsZeroPreserving f}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, rfl⟩
  comp_mem {n k f g} hf hg := by
    refine ⟨(hg ⟨0, hf.1⟩).1, ?_⟩
    rw [isZeroPreserving_iff]
    have hgs : (fun i : Fin n ↦ g i (fun _ ↦ false)) = fun _ ↦ false :=
      funext fun i ↦ (hg i).2
    rw [hgs]; exact hf.2

/-- Definitional unfolding of `postCloneT0`. -/
lemma postCloneT0_def (n : ℕ) : postCloneT0.ops n = {f | 0 < n ∧ IsZeroPreserving f} := by rfl

/-- Membership characterization for `postCloneT0`. -/
@[simp, grind =] lemma mem_postCloneT0_ops_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ postCloneT0.ops n ↔ 0 < n ∧ IsZeroPreserving f := by rfl

/-- Post's maximal clone `T₁` of all positive-arity one-preserving Boolean operations. -/
def postCloneT1 : Clone Bool where
  ops n := {f | 0 < n ∧ IsOnePreserving f}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, rfl⟩
  comp_mem {n k f g} hf hg := by
    refine ⟨(hg ⟨0, hf.1⟩).1, ?_⟩
    rw [isOnePreserving_iff]
    have hgs : (fun i : Fin n ↦ g i (fun _ ↦ true)) = fun _ ↦ true :=
      funext fun i ↦ (hg i).2
    rw [hgs]; exact hf.2

/-- Definitional unfolding of `postCloneT1`. -/
lemma postCloneT1_def (n : ℕ) : postCloneT1.ops n = {f | 0 < n ∧ IsOnePreserving f} := by rfl

/-- Membership characterization for `postCloneT1`. -/
@[simp, grind =] lemma mem_postCloneT1_ops_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ postCloneT1.ops n ↔ 0 < n ∧ IsOnePreserving f := by rfl

/-- Post's maximal clone `M` of all positive-arity monotone Boolean operations. -/
def postCloneM : Clone Bool where
  ops n := {f | 0 < n ∧ IsMonotoneBool f}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, fun _ _ h ↦ h i⟩
  comp_mem {n k f g} hf hg := ⟨(hg ⟨0, hf.1⟩).1, fun _ _ h ↦ hf.2 fun i ↦ (hg i).2 h⟩

/-- Definitional unfolding of `postCloneM`. -/
lemma postCloneM_def (n : ℕ) : postCloneM.ops n = {f | 0 < n ∧ IsMonotoneBool f} := by rfl

/-- Membership characterization for `postCloneM`. -/
@[simp, grind =] lemma mem_postCloneM_ops_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ postCloneM.ops n ↔ 0 < n ∧ IsMonotoneBool f := by rfl

/-- Post's maximal clone `D` of all positive-arity self-dual Boolean operations. -/
def postCloneD : Clone Bool where
  ops n := {f | 0 < n ∧ IsSelfDualBool f}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, fun _ ↦ rfl⟩
  comp_mem {n k f g} hf hg := by
    refine ⟨(hg ⟨0, hf.1⟩).1, fun x ↦ ?_⟩; dsimp only
    have hgs : (fun i : Fin n ↦ g i (fun j ↦ !(x j))) = fun i ↦ !(g i x) :=
      funext fun i ↦ (hg i).2 x
    rw [hgs]; exact hf.2 fun i ↦ g i x

/-- Definitional unfolding of `postCloneD`. -/
lemma postCloneD_def (n : ℕ) : postCloneD.ops n = {f | 0 < n ∧ IsSelfDualBool f} := by rfl

/-- Membership characterization for `postCloneD`. -/
@[simp, grind =] lemma mem_postCloneD_ops_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ postCloneD.ops n ↔ 0 < n ∧ IsSelfDualBool f := by rfl

/-- Post's maximal clone `L` of all positive-arity affine Boolean operations over `ZMod 2`. -/
def postCloneL : Clone Bool where
  ops n := {f | 0 < n ∧ IsAffineBool f}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, ⟨false, fun j ↦ decide (j = i), fun x ↦ by simp⟩⟩
  comp_mem {n k f g} hf hg := by
    refine ⟨(hg ⟨0, hf.1⟩).1, ?_⟩; rw [isAffineBool_iff_xor_triple]
    have hf_mal := (isAffineBool_iff_xor_triple f).mp hf.2
    have hg_mal := fun i ↦ (isAffineBool_iff_xor_triple (g i)).mp (hg i).2
    intro x y z
    have hgs : (fun i : Fin n ↦ g i (fun j ↦ xor (xor (x j) (y j)) (z j))) =
        fun i ↦ xor (xor (g i x) (g i y)) (g i z) := funext fun i ↦ hg_mal i x y z
    rw [hgs, hf_mal]

/-- Definitional unfolding of `postCloneL`. -/
lemma postCloneL_def (n : ℕ) : postCloneL.ops n = {f | 0 < n ∧ IsAffineBool f} := by rfl

/-- Membership characterization for `postCloneL`. -/
@[simp, grind =] lemma mem_postCloneL_ops_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ postCloneL.ops n ↔ 0 < n ∧ IsAffineBool f := by rfl

private lemma isZeroPreserving_constFalse : IsZeroPreserving (constFalse 1) := rfl

private lemma not_isOnePreserving_constFalse : ¬ IsOnePreserving (constFalse 1) := by
  simp [constFalse_apply]

private lemma isMonotoneBool_constFalse : IsMonotoneBool (constFalse 1) :=
  fun _ _ _ ↦ Bool.false_le _

private lemma not_isSelfDualBool_constFalse : ¬ IsSelfDualBool (constFalse 1) := fun h ↦ by
  simpa [constFalse_apply] using h (fun _ ↦ false)

private lemma isAffineBool_constFalse : IsAffineBool (constFalse 1) :=
  ⟨false, fun _ ↦ false, fun x ↦ by simp [constFalse_apply]⟩

private lemma not_isZeroPreserving_constTrue : ¬ IsZeroPreserving (constTrue 1) := by
  simp [constTrue_apply]

private lemma isOnePreserving_constTrue : IsOnePreserving (constTrue 1) := rfl

private lemma isMonotoneBool_constTrue : IsMonotoneBool (constTrue 1) := fun _ _ _ ↦ le_rfl

private lemma not_isSelfDualBool_constTrue : ¬ IsSelfDualBool (constTrue 1) := fun h ↦ by
  simpa [constTrue_apply] using h (fun _ ↦ false)

private lemma isAffineBool_constTrue : IsAffineBool (constTrue 1) :=
  ⟨true, fun _ ↦ false, fun x ↦ by simp [constTrue_apply]⟩

private lemma not_isZeroPreserving_boolNot : ¬ IsZeroPreserving boolNot := by simp [boolNot_apply]

private lemma not_isOnePreserving_boolNot : ¬ IsOnePreserving boolNot := by simp [boolNot_apply]

private lemma not_isMonotoneBool_boolNot : ¬ IsMonotoneBool boolNot := fun h ↦ by
  have hle := @h (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ Bool.false_le true)
  revert hle; decide

private lemma isSelfDualBool_boolNot : IsSelfDualBool boolNot := fun _ ↦ rfl

private lemma isAffineBool_boolNot : IsAffineBool boolNot := by
  refine ⟨true, fun _ ↦ true, fun x ↦ ?_⟩
  have heq : (fun _ : Fin 1 ↦ true) = fun j : Fin 1 ↦ decide (j = 0) := by
    ext j; fin_cases j; rfl
  rw [heq, zhegalkinLinearEval_single, boolNot_apply]; cases x 0 <;> rfl

private lemma isMonotoneBool_boolAnd : IsMonotoneBool boolAnd := fun x y h ↦ by
  have h0 := h 0; have h1 := h 1; simp only [boolAnd_apply]
  cases hx0 : x 0 <;> cases hy0 : y 0 <;> cases hx1 : x 1 <;> cases hy1 : y 1
  all_goals first
    | (exfalso; revert h0; rw [hx0, hy0]; decide)
    | (exfalso; revert h1; rw [hx1, hy1]; decide)
    | decide

private lemma not_isSelfDualBool_boolAnd : ¬ IsSelfDualBool boolAnd := fun h ↦
  absurd (h ![false, true]) (by decide)

private lemma not_isAffineBool_boolAnd : ¬ IsAffineBool boolAnd := fun h ↦
  absurd ((isAffineBool_iff_xor_triple boolAnd).mp h ![false, false] ![true, false] ![false, true])
    (by decide)

/-- `postCloneT0` is strictly smaller than the full clone `⊤`. -/
theorem postCloneT0_lt_top : postCloneT0 < ⊤ :=
  lt_of_le_of_ne le_top fun h ↦ not_isZeroPreserving_boolNot
    (mem_postCloneT0_ops_iff.mp (h ▸ Clone.mem_top_ops_iff.mpr Nat.one_pos)).2

/-- `postCloneT1` is strictly smaller than the full clone `⊤`. -/
theorem postCloneT1_lt_top : postCloneT1 < ⊤ :=
  lt_of_le_of_ne le_top fun h ↦ not_isOnePreserving_boolNot
    (mem_postCloneT1_ops_iff.mp (h ▸ Clone.mem_top_ops_iff.mpr Nat.one_pos)).2

/-- `postCloneM` is strictly smaller than the full clone `⊤`. -/
theorem postCloneM_lt_top : postCloneM < ⊤ :=
  lt_of_le_of_ne le_top fun h ↦ not_isMonotoneBool_boolNot
    (mem_postCloneM_ops_iff.mp (h ▸ Clone.mem_top_ops_iff.mpr Nat.one_pos)).2

/-- `postCloneD` is strictly smaller than the full clone `⊤`. -/
theorem postCloneD_lt_top : postCloneD < ⊤ :=
  lt_of_le_of_ne le_top fun h ↦ not_isSelfDualBool_boolAnd
    (mem_postCloneD_ops_iff.mp (h ▸ Clone.mem_top_ops_iff.mpr (by decide))).2

/-- `postCloneL` is strictly smaller than the full clone `⊤`. -/
theorem postCloneL_lt_top : postCloneL < ⊤ :=
  lt_of_le_of_ne le_top fun h ↦ not_isAffineBool_boolAnd
    (mem_postCloneL_ops_iff.mp (h ▸ Clone.mem_top_ops_iff.mpr (by decide))).2

/-- Pairwise incomparability: none of the five Post clones is contained in any other. -/
theorem postClones_pairwise_not_le :
    (¬ postCloneT0 ≤ postCloneT1 ∧ ¬ postCloneT0 ≤ postCloneM ∧
      ¬ postCloneT0 ≤ postCloneD ∧ ¬ postCloneT0 ≤ postCloneL) ∧
    (¬ postCloneT1 ≤ postCloneT0 ∧ ¬ postCloneT1 ≤ postCloneM ∧
      ¬ postCloneT1 ≤ postCloneD ∧ ¬ postCloneT1 ≤ postCloneL) ∧
    (¬ postCloneM ≤ postCloneT0 ∧ ¬ postCloneM ≤ postCloneT1 ∧
      ¬ postCloneM ≤ postCloneD ∧ ¬ postCloneM ≤ postCloneL) ∧
    (¬ postCloneD ≤ postCloneT0 ∧ ¬ postCloneD ≤ postCloneT1 ∧
      ¬ postCloneD ≤ postCloneM ∧ ¬ postCloneD ≤ postCloneL) ∧
    (¬ postCloneL ≤ postCloneT0 ∧ ¬ postCloneL ≤ postCloneT1 ∧
      ¬ postCloneL ≤ postCloneM ∧ ¬ postCloneL ≤ postCloneD) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun h ↦ not_isOnePreserving_constFalse (h 1 ⟨Nat.one_pos, isZeroPreserving_constFalse⟩).2
  · exact fun h ↦ by
      have hm := (h 2 ⟨by decide, (rfl : IsZeroPreserving boolXor)⟩).2
      exact absurd (@hm ![false, true] ![true, true] fun i ↦ by fin_cases i <;> decide)
        (by decide)
  · exact fun h ↦ not_isSelfDualBool_constFalse (h 1 ⟨Nat.one_pos, isZeroPreserving_constFalse⟩).2
  · exact fun h ↦ not_isAffineBool_boolAnd (h 2 ⟨by decide, (rfl : IsZeroPreserving boolAnd)⟩).2
  · exact fun h ↦ not_isZeroPreserving_constTrue (h 1 ⟨Nat.one_pos, isOnePreserving_constTrue⟩).2
  · exact fun h ↦ by
      have hm := (h 3 ⟨by decide, (rfl : IsOnePreserving boolXor3)⟩).2
      exact absurd (@hm ![true, false, false] ![true, true, false]
        fun i ↦ by fin_cases i <;> decide) (by decide)
  · exact fun h ↦ not_isSelfDualBool_constTrue (h 1 ⟨Nat.one_pos, isOnePreserving_constTrue⟩).2
  · exact fun h ↦ not_isAffineBool_boolAnd (h 2 ⟨by decide, (rfl : IsOnePreserving boolAnd)⟩).2
  · exact fun h ↦ not_isZeroPreserving_constTrue (h 1 ⟨Nat.one_pos, isMonotoneBool_constTrue⟩).2
  · exact fun h ↦ not_isOnePreserving_constFalse (h 1 ⟨Nat.one_pos, isMonotoneBool_constFalse⟩).2
  · exact fun h ↦ not_isSelfDualBool_constFalse (h 1 ⟨Nat.one_pos, isMonotoneBool_constFalse⟩).2
  · exact fun h ↦ not_isAffineBool_boolAnd (h 2 ⟨by decide, isMonotoneBool_boolAnd⟩).2
  · exact fun h ↦ not_isZeroPreserving_boolNot (h 1 ⟨Nat.one_pos, isSelfDualBool_boolNot⟩).2
  · exact fun h ↦ not_isOnePreserving_boolNot (h 1 ⟨Nat.one_pos, isSelfDualBool_boolNot⟩).2
  · exact fun h ↦ not_isMonotoneBool_boolNot (h 1 ⟨Nat.one_pos, isSelfDualBool_boolNot⟩).2
  · exact fun h ↦ by
      have hmaj : IsSelfDualBool boolMaj := fun x ↦ by
        simp only [boolMaj_apply]; cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
      have hbad := (isAffineBool_iff_xor_triple boolMaj).mp (h 3 ⟨by decide, hmaj⟩).2
        ![true, false, false] ![false, true, false] ![false, false, true]
      revert hbad; decide
  · exact fun h ↦ not_isZeroPreserving_constTrue (h 1 ⟨Nat.one_pos, isAffineBool_constTrue⟩).2
  · exact fun h ↦ not_isOnePreserving_constFalse (h 1 ⟨Nat.one_pos, isAffineBool_constFalse⟩).2
  · exact fun h ↦ not_isMonotoneBool_boolNot (h 1 ⟨Nat.one_pos, isAffineBool_boolNot⟩).2
  · exact fun h ↦ not_isSelfDualBool_constFalse (h 1 ⟨Nat.one_pos, isAffineBool_constFalse⟩).2

/-- Non-vacuity witness showing that each of the five Post clones contains an explicit
non-projection operation at positive arity. -/
theorem postClone_nonvacuity_witnesses :
    (constFalse 1 ∈ postCloneT0.ops 1 ∧ constFalse 1 ∉ (⊥ : Clone Bool).ops 1) ∧
    (constTrue 1 ∈ postCloneT1.ops 1 ∧ constTrue 1 ∉ (⊥ : Clone Bool).ops 1) ∧
    (boolAnd ∈ postCloneM.ops 2 ∧ boolAnd ∉ (⊥ : Clone Bool).ops 2) ∧
    (boolNot ∈ postCloneD.ops 1 ∧ boolNot ∉ (⊥ : Clone Bool).ops 1) ∧
    (boolXor ∈ postCloneL.ops 2 ∧ boolXor ∉ (⊥ : Clone Bool).ops 2) := by
  refine ⟨⟨⟨Nat.one_pos, isZeroPreserving_constFalse⟩, ?_⟩,
    ⟨⟨Nat.one_pos, isOnePreserving_constTrue⟩, ?_⟩,
    ⟨⟨by decide, isMonotoneBool_boolAnd⟩, ?_⟩,
    ⟨⟨Nat.one_pos, isSelfDualBool_boolNot⟩, ?_⟩,
    ⟨⟨by decide, ?_⟩, ?_⟩⟩
  · intro h; rcases Clone.mem_bot_ops_iff.mp h with ⟨_, hi⟩; simpa using congrFun hi (fun _ ↦ true)
  · intro h; rcases Clone.mem_bot_ops_iff.mp h with ⟨_, hi⟩; simpa using congrFun hi (fun _ ↦ false)
  · intro h; rcases Clone.mem_bot_ops_iff.mp h with ⟨i, hi⟩
    fin_cases i <;> [simpa using congrFun hi ![true, false]; simpa using congrFun hi ![false, true]]
  · intro h; rcases Clone.mem_bot_ops_iff.mp h with ⟨_, hi⟩; simpa using congrFun hi (fun _ ↦ false)
  · refine ⟨false, fun _ ↦ true, fun x ↦ ?_⟩
    have hx : zhegalkinLinearEval (fun _ : Fin 2 ↦ true) x = xor (x 0) (x 1) := by
      apply boolToZMod2_injective
      rw [boolToZMod2_zhegalkinLinearEval, boolToZMod2_xor, Fin.sum_univ_two]; simp [boolToZMod2]
    simp [boolXor_apply, hx]
  · intro h; rcases Clone.mem_bot_ops_iff.mp h with ⟨i, hi⟩
    fin_cases i <;> simpa using congrFun hi ![true, true]

end PostClones

section PostCompleteness

private lemma fin_one_eq_const (x : Fin 1 → Bool) (b : Bool) (h : x 0 = b) :
    x = fun _ ↦ b := funext fun i ↦ (Subsingleton.elim i 0).symm ▸ h

private lemma exists_update_step_of_not_monotone {n : ℕ} (f : (Fin n → Bool) → Bool)
    {x y : Fin n → Bool} (hxy : x ≤ y) (hfx : f x = true) (hfy : f y = false) :
    ∃ (w : Fin n → Bool) (j₀ : Fin n),
      w j₀ = false ∧ f w = true ∧ f (Function.update w j₀ true) = false := by
  generalize hd : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = d
  induction d generalizing x with
  | zero =>
    have hxy_eq : x = y := by
      ext i; by_contra hne
      have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j ≠ y j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact absurd (Finset.card_eq_zero.mp hd) (Finset.nonempty_iff_ne_empty.mp ⟨i, hmem⟩)
    subst hxy_eq; rw [hfx] at hfy; exact absurd hfy (by decide)
  | succ m ih =>
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card)
    have hne : x j₀ ≠ y j₀ := (Finset.mem_filter.mp hj₀).2
    have hxj0 : x j₀ = false := by
      cases hx : x j₀ with
      | false => rfl
      | true => have hle0 := hxy j₀; rw [hx] at hle0
                exact absurd (Bool.eq_true_of_true_le hle0).symm (hx ▸ hne)
    have hyj0 : y j₀ = true := by
      cases hy : y j₀ with | true => rfl | false => exact absurd (hxj0.trans hy.symm) hne
    let x' : Fin n → Bool := Function.update x j₀ true
    cases hfx' : f x' with
    | false => exact ⟨x, j₀, hxj0, hfx, hfx'⟩
    | true =>
      refine ih (x := x') (fun i ↦ ?_) hfx' ?_
      · by_cases hij : i = j₀
        · subst hij; simp [x', hyj0]
        · simpa [x', hij] using hxy i
      · have hfilt : (Finset.univ.filter fun i : Fin n ↦ x' i ≠ y i) =
            (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).erase j₀ := by
          ext i; by_cases hij : i = j₀ <;> simp [x', hij, hyj0]
        rw [hfilt, Finset.card_erase_of_mem hj₀, hd, Nat.add_sub_cancel]

private lemma boolNot_mem_of_not_le_postClones {C : Clone Bool}
    (hT0 : ¬ C ≤ postCloneT0) (hT1 : ¬ C ≤ postCloneT1) (hM : ¬ C ≤ postCloneM) :
    boolNot ∈ C.ops 1 := by
  have hnot0 : ∃ n, ∃ f ∈ C.ops n, ¬ IsZeroPreserving f := by
    by_contra hall; push Not at hall; exact hT0 fun n f hf ↦ ⟨C.pos_of_mem hf, hall n f hf⟩
  have hnot1 : ∃ n, ∃ f ∈ C.ops n, ¬ IsOnePreserving f := by
    by_contra hall; push Not at hall; exact hT1 fun n f hf ↦ ⟨C.pos_of_mem hf, hall n f hf⟩
  have hnotM : ∃ n, ∃ f ∈ C.ops n, ¬ IsMonotoneBool f := by
    by_contra hall; push Not at hall; exact hM fun n f hf ↦ ⟨C.pos_of_mem hf, hall n f hf⟩
  rcases hnot0 with ⟨n₀, f₀, hf₀C, hf₀⟩; rcases hnot1 with ⟨n₁, f₁, hf₁C, hf₁⟩
  let u₀ : (Fin 1 → Bool) → Bool := minorOp f₀ (fun _ ↦ 0)
  let u₁ : (Fin 1 → Bool) → Bool := minorOp f₁ (fun _ ↦ 0)
  have hu₀C : u₀ ∈ C.ops 1 := C.minorOp_mem hf₀C (fun _ ↦ 0)
  have hu₁C : u₁ ∈ C.ops 1 := C.minorOp_mem hf₁C (fun _ ↦ 0)
  have hu₀f : u₀ (fun _ ↦ false) = true := by
    have h := Bool.eq_true_of_not_eq_false (isZeroPreserving_iff f₀ |>.not.mp hf₀)
    simpa [u₀, minorOp_apply] using h
  have hu₁t : u₁ (fun _ ↦ true) = false := by
    simpa [u₁, minorOp_apply] using Bool.eq_false_iff.mpr (isOnePreserving_iff f₁ |>.not.mp hf₁)
  cases hu₀t : u₀ (fun _ ↦ true) with
  | false =>
    exact (funext fun x ↦ by
      cases hx : x 0 <;> simp [fin_one_eq_const x _ hx, hu₀f, hu₀t] : u₀ = boolNot) ▸ hu₀C
  | true =>
    cases hu₁f : u₁ (fun _ ↦ false) with
    | true =>
      exact (funext fun x ↦ by
        cases hx : x 0 <;> simp [fin_one_eq_const x _ hx, hu₁f, hu₁t] : u₁ = boolNot) ▸ hu₁C
    | false =>
      have hc1 : constTrue 1 ∈ C.ops 1 :=
        (funext fun x ↦ by cases hx : x 0 <;> simp [fin_one_eq_const x _ hx, hu₀f, hu₀t] :
          u₀ = constTrue 1) ▸ hu₀C
      have hc0 : constFalse 1 ∈ C.ops 1 :=
        (funext fun x ↦ by cases hx : x 0 <;> simp [fin_one_eq_const x _ hx, hu₁f, hu₁t] :
          u₁ = constFalse 1) ▸ hu₁C
      rcases hnotM with ⟨nM, fM, hfMC, hfM⟩
      rw [isMonotoneBool_iff, Monotone] at hfM; push Not at hfM
      rcases hfM with ⟨x, y, hxy, hlt⟩
      have hfx : fM x = true := by
        cases hx : fM x with
        | true => rfl | false => rw [hx] at hlt; exact absurd (Bool.false_le _) (not_le_of_gt hlt)
      have hfy : fM y = false := by
        cases hy : fM y with
        | false => rfl | true => rw [hy] at hlt; exact absurd (Bool.le_true _) (not_le_of_gt hlt)
      obtain ⟨w, j₀, hwj0, hfw, hfw'⟩ := exists_update_step_of_not_monotone fM hxy hfx hfy
      let gs : Fin nM → (Fin 1 → Bool) → Bool := fun j ↦
        if j = j₀ then (fun z ↦ z 0) else if w j = true then constTrue 1 else constFalse 1
      have hgsC : ∀ j : Fin nM, gs j ∈ C.ops 1 := fun j ↦ by
        dsimp only [gs]; split_ifs <;> [exact C.proj_mem 0; exact hc1; exact hc0]
      have heq : (fun z : Fin 1 → Bool ↦ fM (fun j ↦ gs j z)) = boolNot := funext fun z ↦ by
        cases hz : z 0
        · have harg : (fun j ↦ gs j z) = w := funext fun j ↦ by
            dsimp only [gs]; by_cases hj : j = j₀
            · subst hj; simp [hz, hwj0]
            · by_cases hwj : w j = true
              · simp [hj, hwj]
              · have hwf : w j = false := Bool.eq_false_iff.mpr hwj; simp [hj, hwf]
          rw [harg, hfw, boolNot_apply, hz]; rfl
        · have harg : (fun j ↦ gs j z) = Function.update w j₀ true := funext fun j ↦ by
            dsimp only [gs]; by_cases hj : j = j₀
            · subst hj; simp [hz]
            · by_cases hwj : w j = true
              · simp [hj, hwj]
              · have hwf : w j = false := Bool.eq_false_iff.mpr hwj; simp [hj, hwf]
          rw [harg, hfw', boolNot_apply, hz]; rfl
      exact heq ▸ C.comp_mem hfMC hgsC

private lemma consts_mem_of_boolNot_of_not_le_postCloneD {C : Clone Bool}
    (hNot : boolNot ∈ C.ops 1) (hD : ¬ C ≤ postCloneD) :
    constFalse 1 ∈ C.ops 1 ∧ constTrue 1 ∈ C.ops 1 := by
  have hnotD : ∃ n, ∃ f ∈ C.ops n, ¬ IsSelfDualBool f := by
    by_contra hall; push Not at hall; exact hD fun n f hf ↦ ⟨C.pos_of_mem hf, hall n f hf⟩
  rcases hnotD with ⟨nD, fD, hfDC, hfD⟩; rw [isSelfDualBool_iff] at hfD; push Not at hfD
  rcases hfD with ⟨a, ha⟩
  have ha_eq : fD (fun i ↦ !(a i)) = fD a := by
    cases h1 : fD (fun i ↦ !(a i)) <;> cases h2 : fD a <;> simp_all
  let gs : Fin nD → (Fin 1 → Bool) → Bool := fun j ↦
    if a j = false then (fun z ↦ z 0) else boolNot
  have hcC : (fun _ : Fin 1 → Bool ↦ fD a) ∈ C.ops 1 := by
    have hgsC : ∀ j : Fin nD, gs j ∈ C.ops 1 := fun j ↦ by
      dsimp only [gs]; split_ifs <;> [exact C.proj_mem 0; exact hNot]
    have heq : (fun z : Fin 1 → Bool ↦ fD (fun j ↦ gs j z)) = fun _ ↦ fD a := funext fun z ↦ by
      cases hz : z 0
      · exact congrArg fD (funext fun j ↦ by dsimp only [gs]; cases a j <;> simp [hz])
      · exact (congrArg fD (funext fun j ↦ by dsimp only [gs]; cases a j <;> simp [hz])).trans
          ha_eq
    exact heq ▸ C.comp_mem hfDC hgsC
  cases hfa : fD a with
  | false =>
    have hc0 : constFalse 1 ∈ C.ops 1 := by simpa [constFalse_def, hfa] using hcC
    exact ⟨hc0, (funext fun _ ↦ rfl :
      (fun x : Fin 1 → Bool ↦ boolNot (fun _ ↦ constFalse 1 x)) = constTrue 1) ▸
      C.comp_mem hNot (fun _ ↦ hc0)⟩
  | true =>
    have hc1 : constTrue 1 ∈ C.ops 1 := by simpa [constTrue_def, hfa] using hcC
    exact ⟨(funext fun _ ↦ rfl :
      (fun x : Fin 1 → Bool ↦ boolNot (fun _ ↦ constTrue 1 x)) = constFalse 1) ▸
      C.comp_mem hNot (fun _ ↦ hc1), hc1⟩

private lemma zhegalkinEval_as_prod {n : ℕ} (c : Finset (Fin n) → Bool) (x : Fin n → Bool) :
    boolToZMod2 (zhegalkinEval c x) =
      ∑ T : Finset (Fin n), boolToZMod2 (c T) * ∏ j ∈ T, boolToZMod2 (x j) := by
  rw [boolToZMod2_zhegalkinEval]
  have hprod : ∀ T : Finset (Fin n),
      (∏ j ∈ T, boolToZMod2 (x j)) = if T ⊆ boolSupport x then (1 : ZMod 2) else 0 := fun T ↦ by
    split_ifs with hsub
    · exact Finset.prod_eq_one fun j hj ↦ by simp [mem_boolSupport_iff.mp (hsub hj), boolToZMod2]
    · obtain ⟨j, hjT, hjx⟩ := Finset.not_subset.mp hsub
      have hxj : x j = false := Bool.eq_false_iff.mpr fun h ↦ hjx (mem_boolSupport_iff.mpr h)
      exact Finset.prod_eq_zero hjT (by simp [hxj, boolToZMod2])
  simp_rw [hprod, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1; ext T; simp [Finset.mem_powerset]

private lemma sum_fin_two_bool_zmod2 (g : (Fin 2 → Bool) → ZMod 2) :
    (∑ z : Fin 2 → Bool, g z) =
      g ![false, false] + g ![true, false] + g ![false, true] + g ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun z ↦ (z 0, z 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun z ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp_rw [huniv, Finset.sum_pair (show false ≠ true by decide)]
  simp only [e, Equiv.coe_fn_mk]; ring

private lemma sum_fin_two_eq_zero_of_indep_coord {g : (Fin 2 → Bool) → ZMod 2} (c : Fin 2)
    (hind : ∀ z : Fin 2 → Bool, g (Function.update z c (!(z c))) = g z) :
    (∑ z : Fin 2 → Bool, g z) = 0 := by
  refine Finset.sum_involution (fun z _ ↦ Function.update z c (!(z c))) ?_ ?_ ?_ ?_
  · intro z _; rw [hind z, zmod2_add_self]
  · intro z _ _ heq
    have hc := congr_fun heq c; simp only [Function.update_self] at hc
    cases hz : z c <;> (rw [hz] at hc; revert hc; decide)
  · intro _ _; exact Finset.mem_univ _
  · intro z _; ext i; by_cases hic : i = c <;> simp [hic]

private lemma sum_specialized_binary_zmod2 {n : ℕ} {f : (Fin n → Bool) → Bool}
    {S : Finset (Fin n)} (hS_coeff : zhegalkinCoeff f S = true)
    (hS_min : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card < S.card → zhegalkinCoeff f T = false)
    {i₁ i₂ : Fin n} (hi₁S : i₁ ∈ S) (hi₂S : i₂ ∈ S) (hi₁₂ : i₁ ≠ i₂) :
    (∑ z : Fin 2 → Bool, boolToZMod2 (f fun j ↦
      if j = i₁ then z 0 else if j = i₂ then z 1 else if j ∈ S then true else false)) = 1 := by
  let φ : (Fin 2 → Bool) → Fin n → Bool := fun z j ↦
    if j = i₁ then z 0 else if j = i₂ then z 1 else if j ∈ S then true else false
  have hexp : ∀ z : Fin 2 → Bool,
      boolToZMod2 (f (φ z)) =
        ∑ T : Finset (Fin n), boolToZMod2 (zhegalkinCoeff f T) * ∏ j ∈ T, boolToZMod2 (φ z j) :=
    fun z ↦ by rw [← congrFun (zhegalkinEval_zhegalkinCoeff f) (φ z), zhegalkinEval_as_prod]
  change (∑ z : Fin 2 → Bool, boolToZMod2 (f (φ z))) = 1
  simp_rw [hexp]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single S]
  · have hprodS : ∀ z : Fin 2 → Bool,
        (∏ j ∈ S, boolToZMod2 (φ z j)) = boolToZMod2 (z 0) * boolToZMod2 (z 1) := fun z ↦ by
      rw [← Finset.mul_prod_erase S _ hi₁S,
        ← Finset.mul_prod_erase (S.erase i₁) _ (Finset.mem_erase.mpr ⟨hi₁₂.symm, hi₂S⟩)]
      have hrest : (∏ j ∈ (S.erase i₁).erase i₂, boolToZMod2 (φ z j)) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hj₂ := (Finset.mem_erase.mp hj).1
        have hj₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjS := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
        simp [φ, hj₁, hj₂, hjS, boolToZMod2]
      rw [hrest, mul_one]; simp [φ, hi₁₂.symm]
    simp_rw [hprodS, sum_fin_two_bool_zmod2]; rw [hS_coeff]; decide
  · intro T _ hTS_ne
    by_cases hsub : T ⊆ S
    · by_cases hboth : i₁ ∈ T ∧ i₂ ∈ T
      · have hpair : ({i₁, i₂} : Finset (Fin n)) ⊆ T := fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hj2
          · exact hboth.1
          · exact (Finset.mem_singleton.mp hj2) ▸ hboth.2
        have hTcard2 : 2 ≤ T.card := by
          have hc := Finset.card_le_card hpair; rwa [Finset.card_pair hi₁₂] at hc
        rw [hS_min T hTcard2 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,
          hTS_ne⟩))]
        simp [boolToZMod2]
      · have hsum0 : (∑ z : Fin 2 → Bool, ∏ j ∈ T, boolToZMod2 (φ z j)) = 0 := by
          by_cases hi₁T : i₁ ∈ T
          · have hi₂T : i₂ ∉ T := fun h2 ↦ hboth ⟨hi₁T, h2⟩
            refine sum_fin_two_eq_zero_of_indep_coord 1 fun z ↦
              Finset.prod_congr rfl fun j hj ↦ ?_
            simp [φ, show j ≠ i₂ from fun h ↦ hi₂T (h ▸ hj)]
          · refine sum_fin_two_eq_zero_of_indep_coord 0 fun z ↦
              Finset.prod_congr rfl fun j hj ↦ ?_
            simp [φ, show j ≠ i₁ from fun h ↦ hi₁T (h ▸ hj)]
        rw [hsum0, mul_zero]
    · obtain ⟨j₀, hj₀T, hj₀S⟩ := Finset.not_subset.mp hsub
      have hj₀1 : j₀ ≠ i₁ := fun h ↦ hj₀S (h ▸ hi₁S)
      have hj₀2 : j₀ ≠ i₂ := fun h ↦ hj₀S (h ▸ hi₂S)
      rw [Finset.sum_eq_zero fun z _ ↦ Finset.prod_eq_zero hj₀T
        (by simp [φ, hj₀1, hj₀2, hj₀S, boolToZMod2]), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ S) hmem

private lemma bool_quad_interp (p₀₀ p₁₀ p₀₁ p₁₁ z₀ z₁ : Bool)
    (hsum : boolToZMod2 p₀₀ + boolToZMod2 p₁₀ + boolToZMod2 p₀₁ + boolToZMod2 p₁₁ = 1) :
    (if z₀ = false then (if z₁ = false then p₀₀ else p₀₁)
      else (if z₁ = false then p₁₀ else p₁₁)) =
      xor (z₀ && z₁) (xor (xor p₁₀ p₀₀ && z₀) (xor (xor p₀₁ p₀₀ && z₁) p₀₀)) := by
  revert hsum
  cases p₀₀ <;> cases p₁₀ <;> cases p₀₁ <;> cases p₁₁ <;> cases z₀ <;> cases z₁ <;> decide

private lemma boolAnd_mem_of_binary_nonAffine {C : Clone Bool} (hNot : boolNot ∈ C.ops 1)
    {h : (Fin 2 → Bool) → Bool} (hhC : h ∈ C.ops 2)
    (hsum : (∑ z : Fin 2 → Bool, boolToZMod2 (h z)) = 1) : boolAnd ∈ C.ops 2 := by
  rw [sum_fin_two_bool_zmod2] at hsum
  let c : Bool := h ![false, false]
  let a : Bool := xor (h ![true, false]) (h ![false, false])
  let b : Bool := xor (h ![false, true]) (h ![false, false])
  have hh_eq : ∀ z : Fin 2 → Bool,
      h z = xor (z 0 && z 1) (xor (a && z 0) (xor (b && z 1) c)) := fun z ↦ by
    have hval : h z =
        if z 0 = false then (if z 1 = false then h ![false, false] else h ![false, true])
        else (if z 1 = false then h ![true, false] else h ![true, true]) := by
      conv_lhs => rw [show z = ![z 0, z 1] from by ext i; fin_cases i <;> rfl]
      cases z 0 <;> cases z 1 <;> simp
    rw [hval]
    exact bool_quad_interp (h ![false, false]) (h ![true, false]) (h ![false, true])
      (h ![true, true]) (z 0) (z 1) hsum
  let gs : Fin 2 → (Fin 2 → Bool) → Bool := fun i ↦
    if i = 0 then (if b = false then (fun z ↦ z 0) else minorOp boolNot (fun _ ↦ 0))
    else (if a = false then (fun z ↦ z 1) else minorOp boolNot (fun _ ↦ 1))
  have hgsC : ∀ i : Fin 2, gs i ∈ C.ops 2 := fun i ↦ by
    dsimp only [gs]; split_ifs
    · exact C.proj_mem 0
    · exact C.minorOp_mem hNot (fun _ ↦ 0)
    · exact C.proj_mem 1
    · exact C.minorOp_mem hNot (fun _ ↦ 1)
  let d : Bool := xor (a && b) c
  have hshiftC : (fun z : Fin 2 → Bool ↦ xor (z 0 && z 1) d) ∈ C.ops 2 := by
    have heq : (fun z : Fin 2 → Bool ↦ h (fun i ↦ gs i z)) =
        fun z ↦ xor (z 0 && z 1) d := funext fun z ↦ by
      rw [hh_eq]
      have h0 : gs 0 z = xor (z 0) b := by dsimp only [gs]; cases b <;> simp
      have h1 : gs 1 z = xor (z 1) a := by dsimp only [gs]; cases a <;> simp
      rw [h0, h1]; dsimp only [d]; cases a <;> cases b <;> cases c <;> cases z 0 <;> cases z 1 <;>
        rfl
    exact heq ▸ C.comp_mem hhC hgsC
  cases hd : d with
  | false =>
    rw [hd] at hshiftC
    have heq : (fun z : Fin 2 → Bool ↦ xor (z 0 && z 1) false) = boolAnd :=
      funext fun z ↦ by simp [boolAnd_apply]
    exact heq ▸ hshiftC
  | true =>
    rw [hd] at hshiftC
    have heq : (fun z : Fin 2 → Bool ↦ boolNot (fun _ ↦ xor (z 0 && z 1) true)) = boolAnd :=
      funext fun z ↦ by simp [boolNot_apply, boolAnd_apply]
    exact heq ▸ C.comp_mem hNot (fun _ ↦ hshiftC)

private lemma boolAnd_mem_of_not_le_postCloneL {C : Clone Bool}
    (hNot : boolNot ∈ C.ops 1) (hc0 : constFalse 1 ∈ C.ops 1) (hc1 : constTrue 1 ∈ C.ops 1)
    (hL : ¬ C ≤ postCloneL) : boolAnd ∈ C.ops 2 := by
  have hnotL : ∃ n, ∃ f ∈ C.ops n, ¬ IsAffineBool f := by
    by_contra hall; push Not at hall; exact hL fun n f hf ↦ ⟨C.pos_of_mem hf, hall n f hf⟩
  rcases hnotL with ⟨nL, fL, hfLC, hfL⟩
  rw [isAffineBool_iff_zhegalkinCoeff_card_le_one] at hfL; push Not at hfL
  rcases hfL with ⟨S₀, hS₀_coeff, hS₀_card⟩
  let bad : Finset (Finset (Fin nL)) :=
    Finset.univ.filter fun S ↦ 2 ≤ S.card ∧ zhegalkinCoeff fL S = true
  obtain ⟨S, hSbad, hSmin⟩ := bad.exists_min_image Finset.card
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀_card, hS₀_coeff⟩⟩
  rcases (Finset.mem_filter.mp hSbad).2 with ⟨_, hScoeff⟩
  obtain ⟨i₁, hi₁S, i₂, hi₂S, hi₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hc0_2 : constFalse 2 ∈ C.ops 2 :=
    (funext fun _ ↦ rfl : minorOp (constFalse 1) (fun _ ↦ (0 : Fin 2)) = constFalse 2) ▸
      C.minorOp_mem hc0 (fun _ ↦ (0 : Fin 2))
  have hc1_2 : constTrue 2 ∈ C.ops 2 :=
    (funext fun _ ↦ rfl : minorOp (constTrue 1) (fun _ ↦ (0 : Fin 2)) = constTrue 2) ▸
      C.minorOp_mem hc1 (fun _ ↦ (0 : Fin 2))
  let gs : Fin nL → (Fin 2 → Bool) → Bool := fun j z ↦
    if j = i₁ then z 0 else if j = i₂ then z 1 else if j ∈ S then true else false
  have hgsC : ∀ j : Fin nL, gs j ∈ C.ops 2 := fun j ↦ by
    by_cases h1 : j = i₁
    · subst h1; simpa [gs] using C.proj_mem (0 : Fin 2)
    · by_cases h2 : j = i₂
      · subst h2; simpa [gs, h1] using C.proj_mem (1 : Fin 2)
      · by_cases h3 : j ∈ S
        · simpa [gs, h1, h2, h3, constTrue_def] using hc1_2
        · simpa [gs, h1, h2, h3, constFalse_def] using hc0_2
  have hhC : (fun z ↦ fL (fun j ↦ gs j z)) ∈ C.ops 2 := C.comp_mem hfLC hgsC
  have hsum : (∑ z : Fin 2 → Bool, boolToZMod2 (fL (fun j ↦ gs j z))) = 1 := by
    refine sum_specialized_binary_zmod2 hScoeff (fun T hT2 hTlt ↦ ?_) hi₁S hi₂S hi₁₂
    by_contra hTne
    exact Nat.not_lt.mpr (hSmin T (Finset.mem_filter.mpr
      ⟨Finset.mem_univ T, hT2, Bool.eq_true_of_not_eq_false hTne⟩)) hTlt
  exact boolAnd_mem_of_binary_nonAffine hNot hhC hsum

private lemma boolOr_mem_of_boolNot_boolAnd {C : Clone Bool}
    (hNot : boolNot ∈ C.ops 1) (hAnd : boolAnd ∈ C.ops 2) : boolOr ∈ C.ops 2 := by
  let g : Fin 2 → (Fin 2 → Bool) → Bool := fun j ↦ minorOp boolNot (fun _ ↦ j)
  have hcomp := C.comp_mem hNot (fun _ ↦ C.comp_mem hAnd fun j ↦ C.minorOp_mem hNot (fun _ ↦ j))
  exact (funext fun x ↦ by
    simp only [g, boolNot_apply, boolAnd_apply, minorOp_apply, Function.comp_apply, boolOr_apply]
    cases x 0 <;> cases x 1 <;> rfl :
    (fun x : Fin 2 → Bool ↦ boolNot (fun _ ↦ boolAnd (fun j ↦ g j x))) = boolOr) ▸ hcomp

private lemma all_ops_mem_of_basis {C : Clone Bool}
    (hc0 : constFalse 1 ∈ C.ops 1) (hc1 : constTrue 1 ∈ C.ops 1)
    (hNot : boolNot ∈ C.ops 1) (hAnd : boolAnd ∈ C.ops 2) :
    ∀ (m : ℕ) (f : (Fin (m + 1) → Bool) → Bool), f ∈ C.ops (m + 1) := by
  have hOr : boolOr ∈ C.ops 2 := boolOr_mem_of_boolNot_boolAnd hNot hAnd
  intro m; induction m with
  | zero =>
    intro f; cases hf0 : f (fun _ ↦ false) <;> cases hf1 : f (fun _ ↦ true)
    · exact (funext fun x ↦ by
        cases hx : x 0 <;> simp [fin_one_eq_const x _ hx, hf0, hf1] : f = constFalse 1) ▸ hc0
    · exact (funext fun x ↦ by
        cases hx : x 0 <;> simp [fin_one_eq_const x _ hx, hf0, hf1] :
          f = fun x : Fin 1 → Bool ↦ x 0) ▸ C.proj_mem 0
    · exact (funext fun x ↦ by
        cases hx : x 0 <;> simp [fin_one_eq_const x _ hx, hf0, hf1] : f = boolNot) ▸ hNot
    · exact (funext fun x ↦ by
        cases hx : x 0 <;> simp [fin_one_eq_const x _ hx, hf0, hf1] : f = constTrue 1) ▸ hc1
  | succ m ih =>
    intro f
    let fTrue : (Fin (m + 1) → Bool) → Bool := fun y ↦ f (Fin.cons true y)
    let fFalse : (Fin (m + 1) → Bool) → Bool := fun y ↦ f (Fin.cons false y)
    let gT : (Fin (m + 2) → Bool) → Bool := minorOp fTrue Fin.succ
    let gF : (Fin (m + 2) → Bool) → Bool := minorOp fFalse Fin.succ
    let n0 : (Fin (m + 2) → Bool) → Bool := minorOp boolNot (fun _ ↦ 0)
    have hpL : (fun x : Fin (m + 2) → Bool ↦ x 0 && gT x) ∈ C.ops (m + 2) := by
      have heq : (fun x : Fin (m + 2) → Bool ↦
          boolAnd (fun j ↦ (![fun x : Fin (m + 2) → Bool ↦ x 0, gT] :
            Fin 2 → (Fin (m + 2) → Bool) → Bool) j x)) =
          fun x ↦ x 0 && gT x := funext fun _ ↦ rfl
      exact heq ▸ C.comp_mem hAnd (g := ![fun x : Fin (m + 2) → Bool ↦ x 0, gT])
        fun j ↦ by fin_cases j <;> [exact C.proj_mem 0; exact C.minorOp_mem (ih fTrue) Fin.succ]
    have hpR : (fun x : Fin (m + 2) → Bool ↦ n0 x && gF x) ∈ C.ops (m + 2) := by
      have heq : (fun x : Fin (m + 2) → Bool ↦
          boolAnd (fun j ↦ (![n0, gF] : Fin 2 → (Fin (m + 2) → Bool) → Bool) j x)) =
          fun x ↦ n0 x && gF x := funext fun _ ↦ rfl
      exact heq ▸ C.comp_mem hAnd (g := ![n0, gF]) fun j ↦ by
        fin_cases j <;> [exact C.minorOp_mem hNot (fun _ ↦ 0);
          exact C.minorOp_mem (ih fFalse) Fin.succ]
    have hshan := C.comp_mem hOr
      (g := ![fun x ↦ x 0 && gT x, fun x ↦ n0 x && gF x]) fun j ↦ by
        fin_cases j <;> assumption
    have heq : (fun x : Fin (m + 2) → Bool ↦ boolOr (fun j ↦
        (![fun x ↦ x 0 && gT x, fun x ↦ n0 x && gF x] :
          Fin 2 → (Fin (m + 2) → Bool) → Bool) j x)) = f := funext fun x ↦ by
      simp only [boolOr_apply, Matrix.cons_val_zero, Matrix.cons_val_one, gT, gF, n0,
        minorOp_apply, boolNot_apply, Function.comp_apply, fTrue, fFalse]
      have htail : x ∘ Fin.succ = Fin.tail x := rfl
      have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      rw [htail]; cases hx0 : x 0
      · simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and]
        conv_rhs => rw [hcons, hx0]
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
        conv_rhs => rw [hcons, hx0]
    exact heq ▸ hshan

/-- Clone-level Post completeness theorem: any Boolean clone not contained in any of the five Post
clones `T₀`, `T₁`, `M`, `D`, `L` equals the full clone `⊤`. -/
theorem eq_top_of_not_le_postClones (C : Clone Bool)
    (hT0 : ¬ C ≤ postCloneT0) (hT1 : ¬ C ≤ postCloneT1) (hM : ¬ C ≤ postCloneM)
    (hD : ¬ C ≤ postCloneD) (hL : ¬ C ≤ postCloneL) : C = ⊤ := by
  have hNot := boolNot_mem_of_not_le_postClones hT0 hT1 hM
  rcases consts_mem_of_boolNot_of_not_le_postCloneD hNot hD with ⟨hc0, hc1⟩
  have hAnd := boolAnd_mem_of_not_le_postCloneL hNot hc0 hc1 hL
  rw [eq_top_iff, Clone.le_iff]; intro n f hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Clone.mem_top_ops_iff.mp hf).ne'
  exact all_ops_mem_of_basis hc0 hc1 hNot hAnd m f

/-- **Post's Functional Completeness Theorem (1941)**: a family `G` of Boolean operations is
functionally complete if and only if its generated clone `Clone.closure G` is not contained in any
of the five maximal Post clones `postCloneT0`, `postCloneT1`, `postCloneM`, `postCloneD`,
`postCloneL`. -/
theorem postFiveMaximalClones_functionalComplete_iff (G : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)) :
    Clone.IsFunctionallyComplete G ↔
      ¬ (Clone.closure G ≤ postCloneT0) ∧ ¬ (Clone.closure G ≤ postCloneT1) ∧
      ¬ (Clone.closure G ≤ postCloneM) ∧ ¬ (Clone.closure G ≤ postCloneD) ∧
      ¬ (Clone.closure G ≤ postCloneL) := by
  constructor
  · intro hG; rw [Clone.isFunctionallyComplete_def] at hG
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hG]; exact not_le_of_gt postCloneT0_lt_top
    · rw [hG]; exact not_le_of_gt postCloneT1_lt_top
    · rw [hG]; exact not_le_of_gt postCloneM_lt_top
    · rw [hG]; exact not_le_of_gt postCloneD_lt_top
    · rw [hG]; exact not_le_of_gt postCloneL_lt_top
  · rintro ⟨hT0, hT1, hM, hD, hL⟩; rw [Clone.isFunctionallyComplete_def]
    exact eq_top_of_not_le_postClones (Clone.closure G) hT0 hT1 hM hD hL

/-- Generator-level Post completeness theorem: `G` is functionally complete if and only if `G`
contains a positive-arity witness outside each of the five Post classes. -/
theorem isFunctionallyComplete_iff_exists_not_mem_postClones
    (G : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)) :
    Clone.IsFunctionallyComplete G ↔
      (∃ n > 0, ∃ f ∈ G n, ¬ IsZeroPreserving f) ∧
      (∃ n > 0, ∃ f ∈ G n, ¬ IsOnePreserving f) ∧
      (∃ n > 0, ∃ f ∈ G n, ¬ IsMonotoneBool f) ∧
      (∃ n > 0, ∃ f ∈ G n, ¬ IsSelfDualBool f) ∧
      (∃ n > 0, ∃ f ∈ G n, ¬ IsAffineBool f) := by
  rw [postFiveMaximalClones_functionalComplete_iff]
  simp only [Clone.closure_le_iff, Set.subset_def, mem_postCloneT0_ops_iff,
    mem_postCloneT1_ops_iff, mem_postCloneM_ops_iff, mem_postCloneD_ops_iff,
    mem_postCloneL_ops_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))) <;>
  · constructor
    · intro h; by_contra hno; push Not at hno; exact h fun n hn f hf ↦ ⟨hn, hno n hn f hf⟩
    · rintro ⟨n, hn, f, hf, hnot⟩ hle; exact hnot (hle n hn f hf).2

/-- `postCloneT0` is a coatom (maximal proper subclone) in `Clone Bool`. -/
theorem isCoatom_postCloneT0 : IsCoatom postCloneT0 :=
  ⟨postCloneT0_lt_top.ne, fun C hC ↦ eq_top_of_not_le_postClones C (not_le_of_gt hC)
    (fun h ↦ postClones_pairwise_not_le.1.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.1.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.1.2.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.1.2.2.2 (hC.le.trans h))⟩

/-- `postCloneT1` is a coatom (maximal proper subclone) in `Clone Bool`. -/
theorem isCoatom_postCloneT1 : IsCoatom postCloneT1 :=
  ⟨postCloneT1_lt_top.ne, fun C hC ↦ eq_top_of_not_le_postClones C
    (fun h ↦ postClones_pairwise_not_le.2.1.1 (hC.le.trans h)) (not_le_of_gt hC)
    (fun h ↦ postClones_pairwise_not_le.2.1.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.1.2.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.1.2.2.2 (hC.le.trans h))⟩

/-- `postCloneM` is a coatom (maximal proper subclone) in `Clone Bool`. -/
theorem isCoatom_postCloneM : IsCoatom postCloneM :=
  ⟨postCloneM_lt_top.ne, fun C hC ↦ eq_top_of_not_le_postClones C
    (fun h ↦ postClones_pairwise_not_le.2.2.1.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.2.1.2.1 (hC.le.trans h)) (not_le_of_gt hC)
    (fun h ↦ postClones_pairwise_not_le.2.2.1.2.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.2.1.2.2.2 (hC.le.trans h))⟩

/-- `postCloneD` is a coatom (maximal proper subclone) in `Clone Bool`. -/
theorem isCoatom_postCloneD : IsCoatom postCloneD :=
  ⟨postCloneD_lt_top.ne, fun C hC ↦ eq_top_of_not_le_postClones C
    (fun h ↦ postClones_pairwise_not_le.2.2.2.1.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.2.2.1.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.2.2.1.2.2.1 (hC.le.trans h)) (not_le_of_gt hC)
    (fun h ↦ postClones_pairwise_not_le.2.2.2.1.2.2.2 (hC.le.trans h))⟩

/-- `postCloneL` is a coatom (maximal proper subclone) in `Clone Bool`. -/
theorem isCoatom_postCloneL : IsCoatom postCloneL :=
  ⟨postCloneL_lt_top.ne, fun C hC ↦ eq_top_of_not_le_postClones C
    (fun h ↦ postClones_pairwise_not_le.2.2.2.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.2.2.2.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.2.2.2.2.2.1 (hC.le.trans h))
    (fun h ↦ postClones_pairwise_not_le.2.2.2.2.2.2.2 (hC.le.trans h)) (not_le_of_gt hC)⟩

end PostCompleteness

section ShefferOps

/-- The binary Sheffer stroke `boolNand` is a Sheffer operation on `Bool`. -/
theorem isShefferOp_boolNand : Clone.IsShefferOp boolNand := by
  rw [Clone.isShefferOp_def, isFunctionallyComplete_iff_exists_not_mem_postClones]
  refine ⟨by decide,
    ⟨2, by decide, boolNand, Clone.mem_singletonFamily_self _, by simp [boolNand_apply]⟩,
    ⟨2, by decide, boolNand, Clone.mem_singletonFamily_self _, by simp [boolNand_apply]⟩,
    ⟨2, by decide, boolNand, Clone.mem_singletonFamily_self _, fun h ↦ by
      have hle := @h ![false, false] ![true, true] fun i ↦ by fin_cases i <;> decide
      revert hle; decide⟩,
    ⟨2, by decide, boolNand, Clone.mem_singletonFamily_self _, fun h ↦ by
      have h01 := h ![false, true]; revert h01; decide⟩,
    ⟨2, by decide, boolNand, Clone.mem_singletonFamily_self _, fun h ↦ by
      have hbad := (isAffineBool_iff_xor_triple boolNand).mp h ![false, false] ![true, false]
        ![false, true]
      revert hbad; decide⟩⟩

/-- The binary Peirce arrow `boolNor` is a Sheffer operation on `Bool`. -/
theorem isShefferOp_boolNor : Clone.IsShefferOp boolNor := by
  rw [Clone.isShefferOp_def, isFunctionallyComplete_iff_exists_not_mem_postClones]
  refine ⟨by decide,
    ⟨2, by decide, boolNor, Clone.mem_singletonFamily_self _, by simp [boolNor_apply]⟩,
    ⟨2, by decide, boolNor, Clone.mem_singletonFamily_self _, by simp [boolNor_apply]⟩,
    ⟨2, by decide, boolNor, Clone.mem_singletonFamily_self _, fun h ↦ by
      have hle := @h ![false, false] ![true, true] fun i ↦ by fin_cases i <;> decide
      revert hle; decide⟩,
    ⟨2, by decide, boolNor, Clone.mem_singletonFamily_self _, fun h ↦ by
      have h01 := h ![false, true]; revert h01; decide⟩,
    ⟨2, by decide, boolNor, Clone.mem_singletonFamily_self _, fun h ↦ by
      have hbad := (isAffineBool_iff_xor_triple boolNor).mp h ![false, false] ![true, false]
        ![false, true]
      revert hbad; decide⟩⟩

/-- Classification of binary Sheffer operations on `Bool`: a binary Boolean operation is a Sheffer
operation if and only if it is `boolNand` or `boolNor`. -/
theorem isShefferOp_binary_iff (f : (Fin 2 → Bool) → Bool) :
    Clone.IsShefferOp f ↔ f = boolNand ∨ f = boolNor := by
  constructor
  · intro hf
    rw [Clone.isShefferOp_def, isFunctionallyComplete_iff_exists_not_mem_postClones] at hf
    rcases hf.2 with ⟨⟨n0, _, g0, hg0, hnot0⟩, ⟨n1, _, g1, hg1, hnot1⟩, _, _,
      ⟨nL, _, gL, hgL, hnotL⟩⟩
    have hf_not0 : ¬ IsZeroPreserving f := by
      rcases Clone.mem_singletonFamily_iff.mp hg0 with ⟨rfl, hg0_eq⟩
      dsimp only at hg0_eq; exact hg0_eq ▸ hnot0
    have hf_not1 : ¬ IsOnePreserving f := by
      rcases Clone.mem_singletonFamily_iff.mp hg1 with ⟨rfl, hg1_eq⟩
      dsimp only at hg1_eq; exact hg1_eq ▸ hnot1
    have hf_notL : ¬ IsAffineBool f := by
      rcases Clone.mem_singletonFamily_iff.mp hgL with ⟨rfl, hgL_eq⟩
      dsimp only at hgL_eq; exact hgL_eq ▸ hnotL
    have hf00 : f ![false, false] = true := by
      have h := Bool.eq_true_of_not_eq_false (isZeroPreserving_iff f |>.not.mp hf_not0)
      have heq : (fun _ : Fin 2 ↦ false) = ![false, false] := by ext i; fin_cases i <;> rfl
      rwa [heq] at h
    have hf11 : f ![true, true] = false := by
      have h := Bool.eq_false_iff.mpr (isOnePreserving_iff f |>.not.mp hf_not1)
      have heq : (fun _ : Fin 2 ↦ true) = ![true, true] := by ext i; fin_cases i <;> rfl
      rwa [heq] at h
    have hcoeff_univ : zhegalkinCoeff f Finset.univ = true := by
      rw [isAffineBool_iff_zhegalkinCoeff_card_le_one] at hf_notL; push Not at hf_notL
      rcases hf_notL with ⟨S, hS, hcard⟩
      have hcard2 : S.card = Fintype.card (Fin 2) := by
        have hle := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 2)
        rw [Fintype.card_fin]; omega
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard2
      exact hSuniv ▸ hS
    have hsum : boolToZMod2 (f ![false, false]) + boolToZMod2 (f ![true, false]) +
        boolToZMod2 (f ![false, true]) + boolToZMod2 (f ![true, true]) = 1 := by
      have hpow : (Finset.univ : Finset (Fin 2)).powerset = Finset.univ := by ext T; simp
      have hcoef := boolToZMod2_zhegalkinCoeff f Finset.univ
      rw [hcoeff_univ, hpow] at hcoef
      let e : Finset (Fin 2) ≃ (Fin 2 → Bool) :=
        { toFun := boolOfSupport, invFun := boolSupport
          left_inv := boolSupport_boolOfSupport, right_inv := boolOfSupport_boolSupport }
      have he : (∑ T : Finset (Fin 2), boolToZMod2 (f (boolOfSupport T))) =
          ∑ z : Fin 2 → Bool, boolToZMod2 (f z) := Equiv.sum_comp e (fun z ↦ boolToZMod2 (f z))
      rw [he, sum_fin_two_bool_zmod2] at hcoef; exact hcoef.symm
    rw [hf00, hf11] at hsum
    have hf_off : f ![true, false] = f ![false, true] := by
      revert hsum; cases f ![true, false] <;> cases f ![false, true] <;> decide
    cases h10 : f ![true, false] with
    | true =>
      left; ext x; rw [show x = ![x 0, x 1] from by ext i; fin_cases i <;> rfl]
      cases x 0 <;> cases x 1 <;> simp [hf00, hf11, h10, hf_off ▸ h10, boolNand_apply]
    | false =>
      right; ext x; rw [show x = ![x 0, x 1] from by ext i; fin_cases i <;> rfl]
      cases x 0 <;> cases x 1 <;> simp [hf00, hf11, h10, hf_off ▸ h10, boolNor_apply]
  · rintro (rfl | rfl) <;> [exact isShefferOp_boolNand; exact isShefferOp_boolNor]

/-- Non-vacuity witness for binary Sheffer operations on `Bool`. -/
theorem exists_isShefferOp_bool : ∃ f : (Fin 2 → Bool) → Bool, Clone.IsShefferOp f :=
  ⟨boolNand, isShefferOp_boolNand⟩

end ShefferOps

end Data.BitVecPostCloneVector
