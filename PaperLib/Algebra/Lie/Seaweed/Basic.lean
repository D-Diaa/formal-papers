module

public import PaperLib.Algebra.Lie.Frobenius.Basic
public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import PaperLib.Algebra.Lie.SpecialLinear.RootTree
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.Algebra.Lie.Matrix.NegTranspose

import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Composition Seaweed Lie Subalgebras, Meander Graphs, and Principal Potentials

Foundational algebraic and combinatorial theory of composition seaweed (biparabolic) Lie
subalgebras of `sl (Fin A.sum) R` and their ambient associative matrix algebras, together with
Dergachev--Kirillov meander graphs, involutive block-flip permutations, integer meander potentials,
and principal diagonal elements.

## Main declarations

* `LieAlgebra.SpecialLinear.IsComposition`, `LieAlgebra.SpecialLinear.compBlockNat`,
  `LieAlgebra.SpecialLinear.compOffset`, `LieAlgebra.SpecialLinear.meanderBlockFlip`:
  contiguous composition block indices, block offsets, and involutive within-block reflections.
* `LieAlgebra.SpecialLinear.compositionSeaweed`, `LieAlgebra.SpecialLinear.glSeaweed`,
  `LieAlgebra.SpecialLinear.glSeaweedLieSubalgebra`, `LieAlgebra.SpecialLinear.glSeaweedEquivProd`:
  composition seaweed Lie subalgebras of `sl (Fin A.sum) R`, ambient associative matrix
  subalgebras, saturation, module freeness/finiteness, exact rank `finrank_compositionSeaweed`,
  and trace splitting `glSeaweedLieSubalgebra A B R ≃ₗ⁅R⁆ R × compositionSeaweed A B R`.
* `LieAlgebra.SpecialLinear.compositionSeaweedTransposeEquiv`,
  `LieAlgebra.SpecialLinear.glSeaweedTransposeLieEquiv`,
  `LieAlgebra.SpecialLinear.compositionSeaweedRevSwapEquiv`,
  `LieAlgebra.SpecialLinear.compositionSeaweedRevEquiv`:
  negative-transpose and `Fin.rev` reversal Lie algebra equivalences, plus parabolic
  identifications `compositionSeaweed_singleton_left` and `compositionSeaweed_singleton_right`.
* `LieAlgebra.SpecialLinear.meanderTopArcs`, `LieAlgebra.SpecialLinear.meanderBotArcs`,
  `LieAlgebra.SpecialLinear.meanderArcs`, `LieAlgebra.SpecialLinear.meanderFunctional`,
  `LieAlgebra.SpecialLinear.IsMeanderPotential`, `LieAlgebra.SpecialLinear.meanderTopPerm`,
  `LieAlgebra.SpecialLinear.meanderBotPerm`,
  `LieAlgebra.SpecialLinear.principalElement_meanderFunctional_eq`,
  `LieAlgebra.SpecialLinear.isDirectedTree_meanderArcs_iff_singleCycle`:
  directed meander arcs, restricted support functional, integer meander potentials, principal
  element formula on Frobenius tree meanders, and the single-orbit cycle criterion.
-/

@[expose] public section

namespace LieAlgebra.SpecialLinear

open Matrix Module SimpleGraph

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Composition block partition helpers -/

section CompositionBlocks

/-- A list of natural numbers is a **composition** if all of its parts are strictly positive. -/
def IsComposition (A : List ℕ) : Prop := ∀ a ∈ A, 0 < a

/-- Definitional unfolding of `IsComposition`. -/
theorem isComposition_def (A : List ℕ) : IsComposition A ↔ ∀ a ∈ A, 0 < a := Iff.rfl

theorem isComposition_iff {A : List ℕ} : IsComposition A ↔ ∀ a ∈ A, 0 < a := Iff.rfl

theorem isComposition_nil : IsComposition [] := by simp [IsComposition]

theorem isComposition_cons {a : ℕ} {rest : List ℕ} :
    IsComposition (a :: rest) ↔ 0 < a ∧ IsComposition rest := by simp [IsComposition]

theorem isComposition_append {A B : List ℕ} :
    IsComposition (A ++ B) ↔ IsComposition A ∧ IsComposition B := by
  simp [IsComposition, or_imp, forall_and]

theorem isComposition_reverse {A : List ℕ} : IsComposition A.reverse ↔ IsComposition A := by
  simp [IsComposition]

/-- Contiguous block index of `i : ℕ` with respect to `A : List ℕ`. -/
def compBlockNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: rest, i => if i < a then 0 else compBlockNat rest (i - a) + 1

/-- Definitional unfolding of `compBlockNat`. -/
theorem compBlockNat_def (A : List ℕ) (i : ℕ) :
    compBlockNat A i =
      match A with
      | [] => 0
      | a :: rest => if i < a then 0 else compBlockNat rest (i - a) + 1 := by cases A <;> rfl

@[simp] theorem compBlockNat_nil (i : ℕ) : compBlockNat [] i = 0 := rfl

@[simp] theorem compBlockNat_cons (a : ℕ) (rest : List ℕ) (i : ℕ) :
    compBlockNat (a :: rest) i = if i < a then 0 else compBlockNat rest (i - a) + 1 := rfl

/-- Prefix sum (starting offset) of the `k`-th contiguous block of `A : List ℕ`. -/
def compOffset : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: rest, k + 1 => a + compOffset rest k

/-- `compOffset A k` equals `(A.take k).sum`. -/
theorem compOffset_def (A : List ℕ) (k : ℕ) : compOffset A k = (A.take k).sum := by
  induction A generalizing k with
  | nil => simp [compOffset]
  | cons a rest ih => cases k <;> simp [compOffset, ih]

@[simp] theorem compOffset_nil (k : ℕ) : compOffset [] k = 0 := rfl

@[simp] theorem compOffset_zero (A : List ℕ) : compOffset A 0 = 0 := by cases A <;> rfl

@[simp] theorem compOffset_cons_succ (a : ℕ) (rest : List ℕ) (k : ℕ) :
    compOffset (a :: rest) (k + 1) = a + compOffset rest k := rfl

@[simp] theorem compOffset_length (A : List ℕ) : compOffset A A.length = A.sum := by
  rw [compOffset_def, List.take_length]

/-- `compOffset A` is monotone in the block index. -/
theorem monotone_compOffset (A : List ℕ) : Monotone (compOffset A) := by
  intro j k hjk; induction A generalizing j k with
  | nil => simp
  | cons a rest ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases k with
      | zero => omega
      | succ k => exact Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ hjk)) a

theorem compOffset_succ_eq_add_getElem (A : List ℕ) {k : ℕ} (hk : k < A.length) :
    compOffset A (k + 1) = compOffset A k + A[k] := by
  induction A generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [compOffset_cons_succ, List.getElem_cons_succ, ih hk, Nat.add_assoc]

/-- `compBlockNat A` is monotone for every `A : List ℕ`. -/
theorem monotone_compBlockNat (A : List ℕ) : Monotone (compBlockNat A) := by
  induction A with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro i j hij; simp only [compBlockNat_cons]; split_ifs with hi hj hj
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Nat.add_le_add_right (ih (Nat.sub_le_sub_right hij a)) 1

/-- For `i < A.sum`, `compBlockNat A i < A.length`. -/
theorem compBlockNat_lt_length {A : List ℕ} {i : ℕ} (hi : i < A.sum) :
    compBlockNat A i < A.length := by
  induction A generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.sum_cons] at hi; simp only [compBlockNat_cons, List.length_cons]
    split_ifs with hia
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (ih (by omega))

/-- For `i < A.sum`, `compBlockNat A i = k` iff `k < A.length` and `i ∈ [offset k, offset (k+1))`.
-/
theorem compBlockNat_eq_iff {A : List ℕ} {i : ℕ} (hi : i < A.sum) (k : ℕ) :
    compBlockNat A i = k ↔
      k < A.length ∧ compOffset A k ≤ i ∧ i < compOffset A (k + 1) := by
  induction A generalizing i k with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.sum_cons] at hi
    cases k with
    | zero =>
      simp only [compBlockNat_cons, List.length_cons, compOffset_zero, compOffset_cons_succ,
        Nat.add_zero, Nat.zero_le, true_and, Nat.succ_pos]
      split_ifs with hia <;> simp [hia]
    | succ k =>
      simp only [compBlockNat_cons, List.length_cons, compOffset_cons_succ]
      split_ifs with hia
      · exact ⟨by simp, fun ⟨_, hle, _⟩ ↦ by omega⟩
      · rw [Nat.add_right_cancel_iff, ih (by omega) k]
        exact ⟨fun ⟨hk, h1, h2⟩ ↦ ⟨Nat.succ_lt_succ hk, by omega, by omega⟩,
          fun ⟨hk, h1, h2⟩ ↦ ⟨Nat.lt_of_succ_lt_succ hk, by omega, by omega⟩⟩

/-- Involutive reflection of `i : ℕ` inside its contiguous composition block `[off, off + a)`,
returning `i` unchanged when `A.sum ≤ i`. -/
def meanderBlockFlip : List ℕ → ℕ → ℕ
  | [], i => i
  | a :: rest, i =>
    if i < a then a - 1 - i
    else if i < a + rest.sum then a + meanderBlockFlip rest (i - a)
    else i

/-- Definitional unfolding of `meanderBlockFlip`. -/
theorem meanderBlockFlip_def (A : List ℕ) (i : ℕ) :
    meanderBlockFlip A i =
      match A with
      | [] => i
      | a :: rest =>
        if i < a then a - 1 - i
        else if i < a + rest.sum then a + meanderBlockFlip rest (i - a)
        else i := by cases A <;> rfl

@[simp] theorem meanderBlockFlip_nil (i : ℕ) : meanderBlockFlip [] i = i := rfl

@[simp] theorem meanderBlockFlip_of_sum_le (A : List ℕ) {i : ℕ} (hi : A.sum ≤ i) :
    meanderBlockFlip A i = i := by
  cases A with
  | nil => rfl
  | cons a rest =>
    simp only [List.sum_cons] at hi
    simp only [meanderBlockFlip, show ¬ i < a by omega, show ¬ i < a + rest.sum by omega,
      ↓reduceIte]

/-- `meanderBlockFlip A` maps `{0, ..., A.sum - 1}` into `{0, ..., A.sum - 1}`. -/
theorem meanderBlockFlip_lt_sum {A : List ℕ} {i : ℕ} (hi : i < A.sum) :
    meanderBlockFlip A i < A.sum := by
  induction A generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.sum_cons] at hi; by_cases hia : i < a
    · simp only [meanderBlockFlip, hia, ↓reduceIte, List.sum_cons]; omega
    · simp only [meanderBlockFlip, hia, hi, ↓reduceIte, List.sum_cons]
      have hlt := ih (i := i - a) (by omega); omega

/-- Explicit block-offset formula for `meanderBlockFlip A i` when `i < A.sum`. -/
theorem meanderBlockFlip_eq_of_compBlockNat_eq {A : List ℕ} {i k : ℕ} (hi : i < A.sum)
    (hk : compBlockNat A i = k) :
    meanderBlockFlip A i = compOffset A k + compOffset A (k + 1) - 1 - i := by
  induction A generalizing i k with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.sum_cons] at hi; cases k with
    | zero =>
      simp only [compBlockNat_cons] at hk; split_ifs at hk with hia; simp [meanderBlockFlip, hia]
    | succ k =>
      simp only [compBlockNat_cons] at hk; split_ifs at hk with hia
      have hk' : compBlockNat rest (i - a) = k := by omega
      have hbounds := (compBlockNat_eq_iff (by omega : i - a < rest.sum) k).mp hk'
      simp only [meanderBlockFlip, hia, hi, ↓reduceIte, compOffset_cons_succ]
      rw [ih (by omega) hk']; omega

/-- `meanderBlockFlip A` preserves the contiguous block index `compBlockNat A`. -/
@[simp] theorem compBlockNat_meanderBlockFlip (A : List ℕ) (i : ℕ) :
    compBlockNat A (meanderBlockFlip A i) = compBlockNat A i := by
  by_cases hi : i < A.sum
  · induction A generalizing i with
    | nil => simp at hi
    | cons a rest ih =>
      simp only [List.sum_cons] at hi; by_cases hia : i < a
      · simp [meanderBlockFlip, hia, show a - 1 - i < a by omega]
      · have hirest : i - a < rest.sum := by omega
        simp only [meanderBlockFlip, hia, hi, ↓reduceIte, compBlockNat_cons,
          show ¬ a + meanderBlockFlip rest (i - a) < a by omega, Nat.add_sub_cancel_left,
          ih (i - a) hirest]
  · rw [meanderBlockFlip_of_sum_le A (not_lt.mp hi)]

/-- `meanderBlockFlip A` is an involution on `ℕ`. -/
theorem meanderBlockFlip_involutive (A : List ℕ) : Function.Involutive (meanderBlockFlip A) := by
  intro i; by_cases hi : i < A.sum
  · induction A generalizing i with
    | nil => simp at hi
    | cons a rest ih =>
      simp only [List.sum_cons] at hi; by_cases hia : i < a
      · simp only [meanderBlockFlip, hia, show a - 1 - i < a by omega, ↓reduceIte]; omega
      · have hirest : i - a < rest.sum := by omega
        have hlt := meanderBlockFlip_lt_sum hirest
        simp only [meanderBlockFlip, hia, hi, ↓reduceIte,
          show ¬ a + meanderBlockFlip rest (i - a) < a by omega,
          show a + meanderBlockFlip rest (i - a) < a + rest.sum by omega,
          Nat.add_sub_cancel_left, ih (i - a) hirest]; omega
  · have hle := not_lt.mp hi
    rw [meanderBlockFlip_of_sum_le A hle, meanderBlockFlip_of_sum_le A hle]

@[simp] theorem meanderBlockFlip_meanderBlockFlip (A : List ℕ) (i : ℕ) :
    meanderBlockFlip A (meanderBlockFlip A i) = i := meanderBlockFlip_involutive A i

private theorem compBlockNat_snoc (A : List ℕ) {a : ℕ} (hA : ∀ x ∈ A, 0 < x) {i : ℕ}
    (hi : i < (A ++ [a]).sum) :
    compBlockNat (A ++ [a]) i = if i < A.sum then compBlockNat A i else A.length := by
  induction A generalizing i with
  | nil =>
    simp only [List.nil_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hi ⊢
    simp [compBlockNat, hi]
  | cons b rest ih =>
    have hb : 0 < b := hA b List.mem_cons_self
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx ↦ hA x (List.mem_cons_of_mem b hx)
    have hisum : i < b + rest.sum + a := by
      simpa only [List.cons_append, List.sum_cons, List.sum_append, List.sum_nil, Nat.add_zero,
        Nat.add_assoc] using hi
    by_cases hib : i < b
    · simp only [List.cons_append, List.sum_cons, compBlockNat_cons, hib, ↓reduceIte]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
    · have hi' : i - b < (rest ++ [a]).sum := by
        simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
      simp only [List.cons_append, List.sum_cons, compBlockNat_cons, hib, ↓reduceIte,
        ih hrest hi', List.length_cons]
      by_cases hirest : i - b < rest.sum
      · simp [hirest, show i < b + rest.sum by omega]
      · simp [hirest, show ¬ i < b + rest.sum by omega]

/-- Reversing a composition `A` reflects the contiguous block index of `i < A.sum`. -/
theorem compBlockNat_reverse_add {A : List ℕ} (hA : IsComposition A) {i : ℕ}
    (hi : i < A.sum) :
    compBlockNat A.reverse (A.sum - 1 - i) + compBlockNat A i + 1 = A.length := by
  induction A generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    rcases isComposition_cons.mp hA with ⟨ha, hrest⟩
    have hi' : i < a + rest.sum := by simpa only [List.sum_cons] using hi
    have hrev_pos : ∀ x ∈ rest.reverse, 0 < x := fun x hx ↦ hrest x (List.mem_reverse.mp hx)
    have hrev_lt : (a :: rest).sum - 1 - i < (rest.reverse ++ [a]).sum := by
      simp only [List.sum_cons, List.sum_append, List.sum_reverse, List.sum_nil]; omega
    simp only [List.reverse_cons, List.length_cons]
    rw [compBlockNat_snoc rest.reverse hrev_pos hrev_lt, List.sum_reverse, List.length_reverse]
    by_cases hia : i < a
    · have hge : ¬ (a :: rest).sum - 1 - i < rest.sum := by simp only [List.sum_cons]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, compBlockNat_cons,
        ite_eq_left_iff.mpr fun h ↦ absurd hia h]
    · have hih := ih hrest (i := i - a) (by omega)
      have hlt : (a :: rest).sum - 1 - i < rest.sum := by simp only [List.sum_cons]; omega
      have heq : (a :: rest).sum - 1 - i = rest.sum - 1 - (i - a) := by
        simp only [List.sum_cons]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, compBlockNat_cons,
        ite_eq_right_iff.mpr fun h ↦ absurd h hia, heq]; omega

end CompositionBlocks

/-! ### 2. Composition seaweed Lie subalgebras and associative matrix algebras -/

section CompositionSeaweed

/-- Composition seaweed (biparabolic) Lie subalgebra of `sl (Fin A.sum) R` associated with two
lists `A B : List ℕ`. -/
def compositionSeaweed (A B : List ℕ) (R : Type*) [CommRing R] :
    LieSubalgebra R (sl (Fin A.sum) R) :=
  seaweed (fun i : Fin A.sum ↦ compBlockNat A i.1) (fun i : Fin A.sum ↦ compBlockNat B i.1) R

/-- Definitional unfolding of `compositionSeaweed`. -/
theorem compositionSeaweed_def (A B : List ℕ) (R : Type*) [CommRing R] :
    compositionSeaweed A B R =
      seaweed (fun i : Fin A.sum ↦ compBlockNat A i.1)
        (fun i : Fin A.sum ↦ compBlockNat B i.1) R := rfl

/-- Membership characterization for `compositionSeaweed A B R`. -/
theorem mem_compositionSeaweed_iff {A B : List ℕ} {R : Type*} [CommRing R]
    {X : sl (Fin A.sum) R} :
    X ∈ compositionSeaweed A B R ↔
      (∀ i j : Fin A.sum, ¬ compBlockNat A i.1 ≤ compBlockNat A j.1 → X.val i j = 0) ∧
      (∀ i j : Fin A.sum, ¬ compBlockNat B j.1 ≤ compBlockNat B i.1 → X.val i j = 0) := Iff.rfl

/-- `diagonalCartan (Fin A.sum) R` is contained in every `compositionSeaweed A B R`. -/
theorem diagonalCartan_le_compositionSeaweed (A B : List ℕ) (R : Type*) [CommRing R] :
    diagonalCartan (Fin A.sum) R ≤ compositionSeaweed A B R := diagonalCartan_le_seaweed _ _

/-- Every composition seaweed over a field `K` with `A.sum ≠ 2 ∨ (2 : K) ≠ 0` is self-normalizing
(`LieSubalgebra.IsSaturated`). -/
theorem compositionSeaweed_normalizer_eq_self (A B : List ℕ) {K : Type*} [Field K]
    (hcard : A.sum ≠ 2 ∨ (2 : K) ≠ 0) :
    (compositionSeaweed A B K).normalizer = compositionSeaweed A B K :=
  seaweed_normalizer_eq_self (by simpa [Fintype.card_fin] using hcard) _ _

/-- `LieSubalgebra.IsSaturated` form of `compositionSeaweed_normalizer_eq_self`. -/
theorem isSaturated_compositionSeaweed (A B : List ℕ) {K : Type*} [Field K]
    (hcard : A.sum ≠ 2 ∨ (2 : K) ≠ 0) : (compositionSeaweed A B K).IsSaturated :=
  compositionSeaweed_normalizer_eq_self A B hcard

/-- Root-unit membership in `compositionSeaweed A B R` for distinct indices `i ≠ j` over a
nontrivial commutative ring `R`. -/
theorem single_mem_compositionSeaweed_iff {A B : List ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {i j : Fin A.sum} (hij : i ≠ j) :
    single i j hij (1 : R) ∈ compositionSeaweed A B R ↔
      (j < i ∧ compBlockNat A i.1 = compBlockNat A j.1) ∨
      (i < j ∧ compBlockNat B i.1 = compBlockNat B j.1) := by
  rw [compositionSeaweed_def, single_mem_seaweed_iff hij]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := monotone_compBlockNat A (Fin.le_of_lt hlt)
    have h2 := monotone_compBlockNat B (Fin.le_of_lt hlt)
    refine ⟨fun ⟨_, h⟩ ↦ Or.inr ⟨hlt, le_antisymm h2 h⟩, ?_⟩
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact absurd h (not_lt_of_gt hlt)
    · exact ⟨h1, h.ge⟩
  · have h1 := monotone_compBlockNat A (Fin.le_of_lt hgt)
    have h2 := monotone_compBlockNat B (Fin.le_of_lt hgt)
    refine ⟨fun ⟨h, _⟩ ↦ Or.inl ⟨hgt, le_antisymm h h1⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact ⟨h.le, h2⟩
    · exact absurd h (not_lt_of_gt hgt)

private def compositionSeaweedAllowed (A B : List ℕ) (i j : Fin A.sum) : Prop :=
  compBlockNat A i.1 ≤ compBlockNat A j.1 ∧ compBlockNat B j.1 ≤ compBlockNat B i.1

private instance instDecidableRelCompositionSeaweedAllowed (A B : List ℕ) :
    DecidableRel (compositionSeaweedAllowed A B) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private def compositionSeaweedLinearEquiv (A B : List ℕ) (R : Type*) [CommRing R]
    (i₀ : Fin A.sum) :
    compositionSeaweed A B R ≃ₗ[R]
      ({p : Fin A.sum × Fin A.sum //
          p ≠ (i₀, i₀) ∧ compositionSeaweedAllowed A B p.1 p.2} → R) where
  toFun X p := X.val.val p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    let diag (k : {k : Fin A.sum // k ≠ i₀}) : R :=
      g ⟨(k.1, k.1), fun h' ↦ k.2 (congrArg Prod.fst h'), ⟨le_rfl, le_rfl⟩⟩
    ⟨⟨Matrix.of fun i j ↦
        if h : (i, j) = (i₀, i₀) then -∑ k : {k : Fin A.sum // k ≠ i₀}, diag k
        else if hp : compositionSeaweedAllowed A B i j then g ⟨(i, j), h, hp⟩
        else 0, by
      rw [mem_sl_iff]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]; simp only [↓reduceDIte]
      have hc : (∑ k : {k : Fin A.sum // k ≠ i₀},
          if h : (k.1, k.1) = (i₀, i₀) then -∑ j : {j : Fin A.sum // j ≠ i₀}, diag j
          else if hp : compositionSeaweedAllowed A B k.1 k.1 then g ⟨(k.1, k.1), h, hp⟩
          else 0) = ∑ k : {k : Fin A.sum // k ≠ i₀}, diag k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [dite_eq_right fun h ↦ k.2 (congrArg Prod.fst h), dite_eq_left ⟨le_rfl, le_rfl⟩]
      rw [hc, neg_add_cancel]⟩,
    mem_compositionSeaweed_iff.mpr ⟨fun i j hij ↦ by
      simp only [Matrix.of_apply]
      have hne : (i, j) ≠ (i₀, i₀) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hij le_rfl
      rw [dite_eq_right hne, dite_eq_right fun hp ↦ hij hp.1],
    fun i j hij ↦ by
      simp only [Matrix.of_apply]
      have hne : (i, j) ≠ (i₀, i₀) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hij le_rfl
      rw [dite_eq_right hne, dite_eq_right fun hp ↦ hij hp.2]⟩⟩
  left_inv X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]; split_ifs with h hp
    · obtain ⟨hi, hj⟩ := Prod.mk.inj h; rw [hi, hj]
      have htr : ∑ k : Fin A.sum, X.val.val k k = 0 := mem_sl_iff.mp X.1.2
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at htr
      exact neg_eq_of_add_eq_zero_left htr
    · rfl
    · have hX := mem_compositionSeaweed_iff.mp X.2
      by_cases h1 : compBlockNat A i.1 ≤ compBlockNat A j.1
      · exact (hX.2 i j fun h2 ↦ hp ⟨h1, h2⟩).symm
      · exact (hX.1 i j h1).symm
  right_inv g := funext fun p ↦ by
    simp only [Matrix.of_apply]; rw [dite_eq_right p.2.1, dite_eq_left p.2.2]

/-- `compositionSeaweed A B R` is a free `R`-module over every commutative ring `R`. -/
instance instModuleFreeCompositionSeaweed (A B : List ℕ) (R : Type*) [CommRing R] :
    Module.Free R (compositionSeaweed A B R) := by
  by_cases hn : 0 < A.sum
  · exact Module.Free.of_equiv (compositionSeaweedLinearEquiv A B R ⟨0, hn⟩).symm
  · have _ : Subsingleton (compositionSeaweed A B R) :=
      ⟨fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i ↦ absurd i.2 (by omega)⟩
    infer_instance

/-- `compositionSeaweed A B R` is a finite `R`-module over every commutative ring `R`. -/
instance instModuleFiniteCompositionSeaweed (A B : List ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (compositionSeaweed A B R) := by
  by_cases hn : 0 < A.sum
  · exact Module.Finite.equiv (compositionSeaweedLinearEquiv A B R ⟨0, hn⟩).symm
  · have _ : Subsingleton (compositionSeaweed A B R) :=
      ⟨fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i ↦ absurd i.2 (by omega)⟩
    infer_instance

private theorem card_strict_lt_fin (a : ℕ) :
    ((Finset.univ : Finset (Fin a × Fin a)).filter fun p ↦ p.1 < p.2).card =
      a * (a - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hrow (j : Fin a) : (∑ i : Fin a, if i < j then 1 else 0) = j.1 := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, lt_trans (Finset.mem_range.mp hr) j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩) |>.trans
      (Finset.card_range j.1)
  simp_rw [hrow, Fin.sum_univ_eq_sum_range (fun k ↦ k) a]
  exact Finset.sum_range_id a

private theorem card_strictPairs_sameBlock (L : List ℕ) (n : ℕ) (hsum : n = L.sum) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
      p.1.1 < p.2.1 ∧ compBlockNat L p.1.1 = compBlockNat L p.2.1).card =
      (L.map fun a ↦ a * (a - 1) / 2).sum := by
  subst hsum; induction L with
  | nil =>
    rw [List.map_nil, List.sum_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _; exact Fin.elim0 p.1
  | cons a rest ih =>
    let S := (Finset.univ : Finset (Fin (a + rest.sum) × Fin (a + rest.sum))).filter fun p ↦
      p.1.1 < p.2.1 ∧ compBlockNat (a :: rest) p.1.1 = compBlockNat (a :: rest) p.2.1
    let S₁ := S.filter fun p ↦ p.2.1 < a
    let S₂ := S.filter fun p ↦ a ≤ p.1.1
    have hsplit : S = S₁ ∪ S₂ := by
      ext ⟨i, j⟩
      simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, hblk⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
      by_cases hja : j.1 < a
      · exact Or.inl ⟨⟨hlt, hblk⟩, hja⟩
      · refine Or.inr ⟨⟨hlt, hblk⟩, ?_⟩
        by_contra hia
        simp only [compBlockNat_cons, show i.1 < a by omega, hja, ↓reduceIte] at hblk; omega
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
      have hj : j.1 < a := (Finset.mem_filter.mp h1).2
      have hi : a ≤ i.1 := (Finset.mem_filter.mp h2).2
      have hlt : i.1 < j.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1; omega
    have hcard₁ : S₁.card = a * (a - 1) / 2 := by
      rw [← card_strict_lt_fin a]
      refine Finset.card_bij
        (fun p hp ↦
          have hj : p.2.1 < a := (Finset.mem_filter.mp hp).2
          have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          (⟨p.1.1, by omega⟩, ⟨p.2.1, hj⟩))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1⟩)
        (fun _ _ _ _ heq ↦ by
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact Prod.ext (Fin.ext (Fin.mk.inj h1)) (Fin.ext (Fin.mk.inj h2)))
        (fun q hq ↦ by
          have hlt : q.1.1 < q.2.1 := Fin.lt_def.mp (Finset.mem_filter.mp hq).2
          refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, by ext <;> rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hlt, ?_⟩⟩, q.2.2⟩
          change compBlockNat (a :: rest) q.1.1 = compBlockNat (a :: rest) q.2.1
          simp [compBlockNat_cons, q.1.2, q.2.2])
    have hcard₂ : S₂.card = (rest.map fun b ↦ b * (b - 1) / 2).sum := by
      rw [← ih]
      refine Finset.card_bij
        (fun p hp ↦ have hp' := Finset.mem_filter.mp hp
          (⟨p.1.1 - a, by omega⟩, ⟨p.2.1 - a, by omega⟩))
        (fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpS, hpa⟩
          rcases (Finset.mem_filter.mp hpS).2 with ⟨hlt, hblk⟩
          simp only [compBlockNat_cons, show ¬ p.1.1 < a by omega, show ¬ p.2.1 < a by omega,
            ↓reduceIte, Nat.add_right_cancel_iff] at hblk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hblk⟩)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
          have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
          rcases Prod.mk.inj heq with ⟨e1, e2⟩
          exact Prod.ext (Fin.ext (by have := Fin.mk.inj e1; omega))
            (Fin.ext (by have := Fin.mk.inj e2; omega)))
        (fun q hq ↦ by
          rcases (Finset.mem_filter.mp hq).2 with ⟨hlt, hblk⟩
          refine ⟨(⟨a + q.1.1, by omega⟩, ⟨a + q.2.1, by omega⟩), ?_, by ext <;> simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
          · dsimp; omega
          · change compBlockNat (a :: rest) (a + q.1.1) = compBlockNat (a :: rest) (a + q.2.1)
            simp [compBlockNat_cons, show ¬ a + q.1.1 < a by omega,
              show ¬ a + q.2.1 < a by omega, hblk]
          · dsimp; omega)
    change S.card = _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂, List.map_cons, List.sum_cons]

/-- Exact rank formula for `compositionSeaweed A B R` over any commutative ring satisfying
`StrongRankCondition`. -/
theorem finrank_compositionSeaweed {A B : List ℕ} {R : Type*} [CommRing R] [StrongRankCondition R]
    (hsum : A.sum = B.sum) (hn : 0 < A.sum) :
    Module.finrank R (compositionSeaweed A B R) =
      A.sum - 1 + (A.map fun a ↦ a * (a - 1) / 2).sum +
        (B.map fun b ↦ b * (b - 1) / 2).sum := by
  let i₀ : Fin A.sum := ⟨0, hn⟩
  rw [(compositionSeaweedLinearEquiv A B R i₀).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype]
  let D : Finset (Fin A.sum × Fin A.sum) := Finset.univ.filter fun p ↦ p ≠ (i₀, i₀) ∧ p.1 = p.2
  let U : Finset (Fin A.sum × Fin A.sum) :=
    Finset.univ.filter fun p ↦ p.1.1 < p.2.1 ∧ compBlockNat B p.1.1 = compBlockNat B p.2.1
  let L : Finset (Fin A.sum × Fin A.sum) :=
    Finset.univ.filter fun p ↦ p.2.1 < p.1.1 ∧ compBlockNat A p.1.1 = compBlockNat A p.2.1
  have hpart : (Finset.univ.filter fun p : Fin A.sum × Fin A.sum ↦
      p ≠ (i₀, i₀) ∧ compositionSeaweedAllowed A B p.1 p.2) = (D ∪ L) ∪ U := by
    ext ⟨i, j⟩
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, compositionSeaweedAllowed]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hij : (i, j) ≠ (i₀, i₀) := fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
      have hij_ne : i ≠ j := fun h ↦ by rw [h] at hlt; omega
      have hA_le := monotone_compBlockNat A (le_of_lt hlt)
      have hB_le := monotone_compBlockNat B (le_of_lt hlt)
      refine ⟨fun ⟨_, _, h2⟩ ↦ Or.inr ⟨hlt, le_antisymm hB_le h2⟩, ?_⟩
      rintro ((⟨_, hD⟩ | ⟨hL, _⟩) | ⟨_, hU⟩)
      · exact absurd hD hij_ne
      · omega
      · exact ⟨hij, hA_le, hU.ge⟩
    · have hij_eq : i = j := Fin.ext heq; subst hij_eq
      refine ⟨fun ⟨hne, _⟩ ↦ Or.inl (Or.inl ⟨hne, rfl⟩), ?_⟩
      rintro ((⟨hne, _⟩ | ⟨hL, _⟩) | ⟨hU, _⟩)
      · exact ⟨hne, le_rfl, le_rfl⟩
      · omega
      · omega
    · have hij : (i, j) ≠ (i₀, i₀) := fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
      have hij_ne : i ≠ j := fun h ↦ by rw [h] at hgt; omega
      have hA_le := monotone_compBlockNat A (le_of_lt hgt)
      have hB_le := monotone_compBlockNat B (le_of_lt hgt)
      refine ⟨fun ⟨_, h1, _⟩ ↦ Or.inl (Or.inr ⟨hgt, le_antisymm h1 hA_le⟩), ?_⟩
      rintro ((⟨_, hD⟩ | ⟨_, hL⟩) | ⟨hU, _⟩)
      · exact absurd hD hij_ne
      · exact ⟨hij, hL.le, hB_le⟩
      · omega
  have hdDL : Disjoint D L := Finset.disjoint_left.mpr fun _ hD hL ↦ by
    have heq := (Finset.mem_filter.mp hD).2.2
    have hlt := (Finset.mem_filter.mp hL).2.1; rw [heq] at hlt; exact lt_irrefl _ hlt
  have hdDLU : Disjoint (D ∪ L) U := Finset.disjoint_left.mpr fun _ hDL hU ↦ by
    have hlt := (Finset.mem_filter.mp hU).2.1
    rcases Finset.mem_union.mp hDL with hD | hL
    · rw [(Finset.mem_filter.mp hD).2.2] at hlt; exact lt_irrefl _ hlt
    · have hgt := (Finset.mem_filter.mp hL).2.1; omega
  have hcardD : D.card = A.sum - 1 := by
    have hbij : D.card = ((Finset.univ : Finset (Fin A.sum)).erase i₀).card :=
      Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ by
          have hp' := (Finset.mem_filter.mp hp).2
          exact Finset.mem_erase.mpr ⟨fun h ↦ hp'.1 (Prod.ext h (hp'.2.symm.trans h)),
            Finset.mem_univ _⟩)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have e1 := (Finset.mem_filter.mp hp₁).2.2; have e2 := (Finset.mem_filter.mp hp₂).2.2
          exact Prod.ext h (e1.symm.trans (h.trans e2)))
        (fun k hk ↦ ⟨(k, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (congrArg Prod.fst h), rfl⟩⟩, rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcardL : L.card = (A.map fun a ↦ a * (a - 1) / 2).sum := by
    rw [← card_strictPairs_sameBlock A A.sum rfl]
    refine Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hblk⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hblk.symm⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ by
        rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hblk⟩
        exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hblk.symm⟩, Prod.swap_swap p⟩)
  rw [hpart, Finset.card_union_of_disjoint hdDLU, Finset.card_union_of_disjoint hdDL,
    hcardD, hcardL, card_strictPairs_sameBlock B A.sum hsum]

/-- Associative matrix subalgebra `glSeaweed A B R` inside `Matrix (Fin A.sum) (Fin A.sum) R`. -/
def glSeaweed (A B : List ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (Matrix (Fin A.sum) (Fin A.sum) R) :=
  Matrix.blockTriangularSubalgebra R R (fun i : Fin A.sum ↦ compBlockNat A i.1) ⊓
    Matrix.blockTriangularSubalgebra R R
      (OrderDual.toDual ∘ fun i : Fin A.sum ↦ compBlockNat B i.1)

/-- Definitional unfolding of `glSeaweed`. -/
theorem glSeaweed_def (A B : List ℕ) (R : Type*) [CommRing R] :
    glSeaweed A B R =
      Matrix.blockTriangularSubalgebra R R (fun i : Fin A.sum ↦ compBlockNat A i.1) ⊓
        Matrix.blockTriangularSubalgebra R R
          (OrderDual.toDual ∘ fun i : Fin A.sum ↦ compBlockNat B i.1) := rfl

/-- Membership characterization for `glSeaweed A B R`. -/
theorem mem_glSeaweed_iff {A B : List ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin A.sum) (Fin A.sum) R} :
    M ∈ glSeaweed A B R ↔
      (∀ i j : Fin A.sum, ¬ compBlockNat A i.1 ≤ compBlockNat A j.1 → M i j = 0) ∧
      (∀ i j : Fin A.sum, ¬ compBlockNat B j.1 ≤ compBlockNat B i.1 → M i j = 0) := by
  rw [glSeaweed, Algebra.mem_inf, Matrix.mem_blockTriangularSubalgebra,
    Matrix.mem_blockTriangularSubalgebra]
  exact and_congr
    ⟨fun h i j hij ↦ h (lt_of_not_ge hij), fun h i j hij ↦ h i j (not_le_of_gt hij)⟩
    ⟨fun h i j hij ↦ h (OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge hij)),
      fun h i j hij ↦ h i j (not_le_of_gt (OrderDual.toDual_lt_toDual.mp hij))⟩

/-- Lie subalgebra of `Matrix (Fin A.sum) (Fin A.sum) R` associated with `glSeaweed A B R`. -/
def glSeaweedLieSubalgebra (A B : List ℕ) (R : Type*) [CommRing R] :
    LieSubalgebra R (Matrix (Fin A.sum) (Fin A.sum) R) :=
  lieSubalgebraOfSubalgebra R (Matrix (Fin A.sum) (Fin A.sum) R) (glSeaweed A B R)

/-- Definitional unfolding of `glSeaweedLieSubalgebra`. -/
theorem glSeaweedLieSubalgebra_def (A B : List ℕ) (R : Type*) [CommRing R] :
    glSeaweedLieSubalgebra A B R =
      lieSubalgebraOfSubalgebra R (Matrix (Fin A.sum) (Fin A.sum) R) (glSeaweed A B R) := rfl

@[simp] theorem mem_glSeaweedLieSubalgebra_iff {A B : List ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin A.sum) (Fin A.sum) R} :
    M ∈ glSeaweedLieSubalgebra A B R ↔ M ∈ glSeaweed A B R := Iff.rfl

/-- `compositionSeaweed A B R` is the preimage of `glSeaweedLieSubalgebra A B R` in `sl`. -/
theorem compositionSeaweed_eq_comap_glSeaweedLieSubalgebra (A B : List ℕ) (R : Type*)
    [CommRing R] :
    compositionSeaweed A B R =
      (glSeaweedLieSubalgebra A B R).comap (sl (Fin A.sum) R).incl := by
  ext X; simp [mem_compositionSeaweed_iff, mem_glSeaweed_iff]

/-- Direct-product Lie equivalence splitting `glSeaweedLieSubalgebra A B R` into its trace in `R`
(equipped with the commutative ring Lie bracket `LieRing.ofAssociativeRing`) and its traceless part
in `compositionSeaweed A B R`, whenever `IsUnit (A.sum : R)`. -/
noncomputable def glSeaweedEquivProd (A B : List ℕ) {R : Type*} [CommRing R]
    (hu : IsUnit (A.sum : R)) :
    glSeaweedLieSubalgebra A B R ≃ₗ⁅R⁆ R × compositionSeaweed A B R where
  toFun M :=
    (M.1.trace,
      ⟨⟨M.1 - (hu.unit.inv * M.1.trace) • (1 : Matrix (Fin A.sum) (Fin A.sum) R), by
          rw [mem_sl_iff, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul]
          have hinv : (A.sum : R) * hu.unit.inv = 1 := hu.mul_val_inv
          linear_combination -M.1.trace * hinv⟩,
        mem_glSeaweed_iff.mp <|
          (glSeaweed A B R).sub_mem M.2 ((glSeaweed A B R).smul_mem (glSeaweed A B R).one_mem _)⟩)
  invFun p :=
    ⟨(hu.unit.inv * p.1) • (1 : Matrix (Fin A.sum) (Fin A.sum) R) + p.2.1.1,
      (glSeaweed A B R).add_mem ((glSeaweed A B R).smul_mem (glSeaweed A B R).one_mem _)
        (mem_glSeaweed_iff.mpr (mem_compositionSeaweed_iff.mp p.2.2))⟩
  left_inv M := Subtype.ext <| by simp [add_sub_cancel]
  right_inv p := by
    have htr : ((hu.unit.inv * p.1) • (1 : Matrix (Fin A.sum) (Fin A.sum) R) + p.2.1.1).trace =
        p.1 := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        mem_sl_iff.mp p.2.1.2, add_zero, smul_eq_mul]
      have hinv : (A.sum : R) * hu.unit.inv = 1 := hu.mul_val_inv
      linear_combination p.1 * hinv
    ext1
    · exact htr
    · apply Subtype.ext; apply Subtype.ext
      change (hu.unit.inv * p.1) • 1 + p.2.1.1 -
        (hu.unit.inv * ((hu.unit.inv * p.1) • 1 + p.2.1.1).trace) • 1 = p.2.1.1
      rw [htr, add_sub_cancel_left]
  map_add' M N := by
    ext1
    · exact Matrix.trace_add M.1 N.1
    · apply Subtype.ext; apply Subtype.ext
      change (M.1 + N.1) - (hu.unit.inv * (M.1 + N.1).trace) • 1 =
        (M.1 - (hu.unit.inv * M.1.trace) • 1) + (N.1 - (hu.unit.inv * N.1.trace) • 1)
      rw [Matrix.trace_add, mul_add, add_smul]; abel
  map_smul' c M := by
    ext1
    · exact Matrix.trace_smul c M.1
    · apply Subtype.ext; apply Subtype.ext
      change c • M.1 - (hu.unit.inv * (c • M.1).trace) • 1 =
        c • (M.1 - (hu.unit.inv * M.1.trace) • 1)
      rw [Matrix.trace_smul, smul_eq_mul, mul_left_comm, mul_smul, smul_sub]
  map_lie' {M N} := by
    ext1
    · change (M.1 * N.1 - N.1 * M.1).trace = M.1.trace * N.1.trace - N.1.trace * M.1.trace
      rw [Matrix.trace_sub, Matrix.trace_mul_comm N.1 M.1, sub_self, mul_comm, sub_self]
    · apply Subtype.ext; apply Subtype.ext
      let cM : R := hu.unit.inv * M.1.trace
      let cN : R := hu.unit.inv * N.1.trace
      change (M.1 * N.1 - N.1 * M.1) - (hu.unit.inv * (M.1 * N.1 - N.1 * M.1).trace) • 1 =
        (M.1 - cM • (1 : Matrix (Fin A.sum) (Fin A.sum) R)) *
          (N.1 - cN • (1 : Matrix (Fin A.sum) (Fin A.sum) R)) -
          (N.1 - cN • (1 : Matrix (Fin A.sum) (Fin A.sum) R)) *
            (M.1 - cM • (1 : Matrix (Fin A.sum) (Fin A.sum) R))
      rw [Matrix.trace_sub, Matrix.trace_mul_comm N.1 M.1, sub_self, mul_zero, zero_smul, sub_zero]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_sub, smul_smul]
      rw [mul_comm cM cN]; abel

@[simp] theorem glSeaweedEquivProd_fst (A B : List ℕ) {R : Type*} [CommRing R]
    (hu : IsUnit (A.sum : R)) (M : glSeaweedLieSubalgebra A B R) :
    (glSeaweedEquivProd A B hu M).1 = M.1.trace := rfl

@[simp] theorem glSeaweedEquivProd_symm_apply (A B : List ℕ) {R : Type*} [CommRing R]
    (hu : IsUnit (A.sum : R)) (p : R × compositionSeaweed A B R) :
    ((glSeaweedEquivProd A B hu).symm p : Matrix (Fin A.sum) (Fin A.sum) R) =
      (hu.unit.inv * p.1) • (1 : Matrix (Fin A.sum) (Fin A.sum) R) + p.2.1.1 := rfl

/-! ### 3. Transpose, reversal, and parabolic identifications -/

private theorem trace_submatrix_equiv {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (e : m ≃ n) (M : Matrix n n R) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ M i i

/-- Negative-transpose Lie equivalence `glSeaweedLieSubalgebra A B R ≃ₗ⁅R⁆
glSeaweedLieSubalgebra B A R` sending `M ↦ -Mᵀ` (reindexed along `A.sum = B.sum`). -/
def glSeaweedTransposeLieEquiv (A B : List ℕ) (R : Type*) [CommRing R] (hsum : A.sum = B.sum) :
    glSeaweedLieSubalgebra A B R ≃ₗ⁅R⁆ glSeaweedLieSubalgebra B A R :=
  let e : Matrix (Fin A.sum) (Fin A.sum) R ≃ₗ⁅R⁆ Matrix (Fin B.sum) (Fin B.sum) R :=
    (TauCeti.negTransposeLieEquiv (Fin A.sum) R).trans
      (Matrix.reindexAlgEquiv R R (finCongr hsum)).toLieEquiv
  e.ofSubalgebras _ _ <| by
    ext M
    simp only [LieSubalgebra.mem_map_submodule, Submodule.mem_map_equiv]
    change e.symm M ∈ glSeaweed A B R ↔ M ∈ glSeaweed B A R
    rw [mem_glSeaweed_iff, mem_glSeaweed_iff]
    have heval (i j : Fin A.sum) :
        (e.symm M) i j = -M (finCongr hsum j) (finCongr hsum i) := by
      simp [e]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · have h0 := h2 ((finCongr hsum).symm j) ((finCongr hsum).symm i) (by simpa using hij)
      rw [heval] at h0; simpa using neg_eq_zero.mp h0
    · have h0 := h1 ((finCongr hsum).symm j) ((finCongr hsum).symm i) (by simpa using hij)
      rw [heval] at h0; simpa using neg_eq_zero.mp h0
    · rw [heval, h2 (finCongr hsum j) (finCongr hsum i) (by simpa using hij), neg_zero]
    · rw [heval, h1 (finCongr hsum j) (finCongr hsum i) (by simpa using hij), neg_zero]

@[simp] theorem glSeaweedTransposeLieEquiv_apply (A B : List ℕ) (R : Type*) [CommRing R]
    (hsum : A.sum = B.sum) (M : glSeaweedLieSubalgebra A B R) (i j : Fin B.sum) :
    (glSeaweedTransposeLieEquiv A B R hsum M : Matrix (Fin B.sum) (Fin B.sum) R) i j =
      -M.1 ((finCongr hsum).symm j) ((finCongr hsum).symm i) := by
  change ((Matrix.reindexAlgEquiv R R (finCongr hsum)).toLieEquiv
    (TauCeti.negTransposeLieEquiv (Fin A.sum) R M.1)) i j = _
  simp

/-- Negative-transpose Lie equivalence `compositionSeaweed A B R ≃ₗ⁅R⁆ compositionSeaweed B A R`
sending `X ↦ -Xᵀ` (reindexed along `A.sum = B.sum`). -/
def compositionSeaweedTransposeEquiv (A B : List ℕ) (R : Type*) [CommRing R]
    (hsum : A.sum = B.sum) :
    compositionSeaweed A B R ≃ₗ⁅R⁆ compositionSeaweed B A R where
  toFun X :=
    ⟨⟨Matrix.submatrix (-X.1.1ᵀ) (finCongr hsum).symm (finCongr hsum).symm, by
        rw [mem_sl_iff, trace_submatrix_equiv (finCongr hsum).symm, Matrix.trace_neg,
          Matrix.trace_transpose, mem_sl_iff.mp X.1.2, neg_zero]⟩,
      by
        have hX := mem_compositionSeaweed_iff.mp X.2
        refine mem_compositionSeaweed_iff.mpr ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
        · change -X.1.1 ((finCongr hsum).symm j) ((finCongr hsum).symm i) = 0
          rw [hX.2 ((finCongr hsum).symm j) ((finCongr hsum).symm i) (by simpa using hij), neg_zero]
        · change -X.1.1 ((finCongr hsum).symm j) ((finCongr hsum).symm i) = 0
          rw [hX.1 ((finCongr hsum).symm j) ((finCongr hsum).symm i) (by simpa using hij),
            neg_zero]⟩
  invFun Y :=
    ⟨⟨Matrix.submatrix (-Y.1.1ᵀ) (finCongr hsum) (finCongr hsum), by
        rw [mem_sl_iff, trace_submatrix_equiv (finCongr hsum), Matrix.trace_neg,
          Matrix.trace_transpose, mem_sl_iff.mp Y.1.2, neg_zero]⟩,
      by
        have hY := mem_compositionSeaweed_iff.mp Y.2
        refine mem_compositionSeaweed_iff.mpr ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
        · change -Y.1.1 (finCongr hsum j) (finCongr hsum i) = 0
          rw [hY.2 (finCongr hsum j) (finCongr hsum i) (by simpa using hij), neg_zero]
        · change -Y.1.1 (finCongr hsum j) (finCongr hsum i) = 0
          rw [hY.1 (finCongr hsum j) (finCongr hsum i) (by simpa using hij), neg_zero]⟩
  left_inv X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    change -(-X.1.1 ((finCongr hsum).symm (finCongr hsum i))
      ((finCongr hsum).symm (finCongr hsum j))) = X.1.1 i j; simp
  right_inv Y := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    change -(-Y.1.1 (finCongr hsum ((finCongr hsum).symm i))
      (finCongr hsum ((finCongr hsum).symm j))) = Y.1.1 i j; simp
  map_add' X Y := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    change -(X.1.1 _ _ + Y.1.1 _ _) = -X.1.1 _ _ + -Y.1.1 _ _; abel
  map_smul' c X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    change -(c • X.1.1 _ _) = c • -X.1.1 _ _; simp
  map_lie' {X Y} := Subtype.ext <| Subtype.ext <| by
    have h1 := (TauCeti.negTransposeLieEquiv (Fin A.sum) R).map_lie (x := X.1.1) (y := Y.1.1)
    simp only [TauCeti.negTransposeLieEquiv_apply] at h1
    have h2 := (Matrix.reindexAlgEquiv R R (finCongr hsum)).toLieEquiv.map_lie
      (x := -X.1.1ᵀ) (y := -Y.1.1ᵀ)
    exact (congrArg (Matrix.reindexAlgEquiv R R (finCongr hsum)) h1).trans h2

@[simp] theorem compositionSeaweedTransposeEquiv_apply (A B : List ℕ) (R : Type*) [CommRing R]
    (hsum : A.sum = B.sum) (X : compositionSeaweed A B R) (i j : Fin B.sum) :
    (compositionSeaweedTransposeEquiv A B R hsum X).1.1 i j =
      -X.1.1 ((finCongr hsum).symm j) ((finCongr hsum).symm i) := rfl

/-- `Fin.rev` permutation conjugation swaps and reverses the top and bottom compositions:
`compositionSeaweed A B R ≃ₗ⁅R⁆ compositionSeaweed B.reverse A.reverse R`. -/
def compositionSeaweedRevSwapEquiv {A B : List ℕ} (R : Type*) [CommRing R]
    (hA : IsComposition A) (hB : IsComposition B) (hsum : A.sum = B.sum) :
    compositionSeaweed A B R ≃ₗ⁅R⁆ compositionSeaweed B.reverse A.reverse R :=
  have hcast : A.sum = B.reverse.sum := by rw [List.sum_reverse, hsum]
  let σ : Fin A.sum ≃ Fin B.reverse.sum := Fin.revPerm.trans (finCongr hcast)
  let eMat : Matrix (Fin A.sum) (Fin A.sum) R ≃ₗ⁅R⁆
      Matrix (Fin B.reverse.sum) (Fin B.reverse.sum) R :=
    (Matrix.reindexAlgEquiv R R σ).toLieEquiv
  have hσ_val (i : Fin A.sum) : (σ i).1 = A.sum - 1 - i.1 := by
    change (Fin.rev i).1 = A.sum - 1 - i.1; rw [Fin.val_rev]; omega
  have hσ_symm_val (i : Fin B.reverse.sum) : i.1 = A.sum - 1 - (σ.symm i).1 := by
    have h := hσ_val (σ.symm i); rwa [σ.apply_symm_apply] at h
  { toFun := fun X ↦
      ⟨⟨X.1.1.submatrix σ.symm σ.symm, by
          rw [mem_sl_iff, trace_submatrix_equiv σ.symm]; exact mem_sl_iff.mp X.1.2⟩,
        by
          have hX := mem_compositionSeaweed_iff.mp X.2
          refine mem_compositionSeaweed_iff.mpr ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
          · change X.1.1 (σ.symm i) (σ.symm j) = 0
            apply hX.2 (σ.symm i) (σ.symm j); intro hle; apply hij
            have hiB : (σ.symm i).1 < B.sum := by have := (σ.symm i).2; omega
            have hjB : (σ.symm j).1 < B.sum := by have := (σ.symm j).2; omega
            have eqi := compBlockNat_reverse_add hB hiB
            have eqj := compBlockNat_reverse_add hB hjB
            have vi : i.1 = B.sum - 1 - (σ.symm i).1 := by rw [← hsum]; exact hσ_symm_val i
            have vj : j.1 = B.sum - 1 - (σ.symm j).1 := by rw [← hsum]; exact hσ_symm_val j
            rw [vi, vj]; omega
          · change X.1.1 (σ.symm i) (σ.symm j) = 0
            apply hX.1 (σ.symm i) (σ.symm j); intro hle; apply hij
            have eqi := compBlockNat_reverse_add hA (σ.symm i).2
            have eqj := compBlockNat_reverse_add hA (σ.symm j).2
            rw [hσ_symm_val i, hσ_symm_val j]; omega⟩
    invFun := fun Y ↦
      ⟨⟨Y.1.1.submatrix σ σ, by
          rw [mem_sl_iff, trace_submatrix_equiv σ]; exact mem_sl_iff.mp Y.1.2⟩,
        by
          have hY := mem_compositionSeaweed_iff.mp Y.2
          refine mem_compositionSeaweed_iff.mpr ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
          · change Y.1.1 (σ i) (σ j) = 0
            apply hY.2 (σ i) (σ j); intro hle; apply hij
            have eqi := compBlockNat_reverse_add hA i.2
            have eqj := compBlockNat_reverse_add hA j.2
            rw [hσ_val i, hσ_val j] at hle; omega
          · change Y.1.1 (σ i) (σ j) = 0
            apply hY.1 (σ i) (σ j); intro hle; apply hij
            have hiB : i.1 < B.sum := by have := i.2; omega
            have hjB : j.1 < B.sum := by have := j.2; omega
            have eqi := compBlockNat_reverse_add hB hiB
            have eqj := compBlockNat_reverse_add hB hjB
            have vi : (σ i).1 = B.sum - 1 - i.1 := by rw [← hsum]; exact hσ_val i
            have vj : (σ j).1 = B.sum - 1 - j.1 := by rw [← hsum]; exact hσ_val j
            rw [vi, vj] at hle; omega⟩
    left_inv := fun X ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
      change X.1.1 (σ.symm (σ i)) (σ.symm (σ j)) = X.1.1 i j; simp
    right_inv := fun Y ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
      change Y.1.1 (σ (σ.symm i)) (σ (σ.symm j)) = Y.1.1 i j; simp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    map_lie' := fun {X Y} ↦ Subtype.ext <| Subtype.ext <| eMat.map_lie (x := X.1.1) (y := Y.1.1) }

/-- Reversal Lie algebra equivalence `compositionSeaweed A B R ≃ₗ⁅R⁆
compositionSeaweed A.reverse B.reverse R` obtained by composing `Fin.rev` conjugation with
negative transpose. -/
def compositionSeaweedRevEquiv {A B : List ℕ} (R : Type*) [CommRing R]
    (hA : IsComposition A) (hB : IsComposition B) (hsum : A.sum = B.sum) :
    compositionSeaweed A B R ≃ₗ⁅R⁆ compositionSeaweed A.reverse B.reverse R :=
  (compositionSeaweedRevSwapEquiv R hA hB hsum).trans
    (compositionSeaweedTransposeEquiv B.reverse A.reverse R
      (by rw [List.sum_reverse, List.sum_reverse, hsum.symm]))

/-- When the top composition is the trivial single block `[n]`, `compositionSeaweed [n] B R`
coincides with `lowerBlockParabolic`. -/
theorem compositionSeaweed_singleton_left (n : ℕ) (B : List ℕ) (R : Type*) [CommRing R] :
    compositionSeaweed [n] B R =
      lowerBlockParabolic (fun i : Fin ([n] : List ℕ).sum ↦ compBlockNat B i.1) R := by
  ext X
  simp only [compositionSeaweed_def, mem_seaweed_iff, mem_lowerBlockParabolic_iff,
    and_iff_right_iff_imp]
  intro _ i j hij
  have hi : i.1 < n := by simpa using i.2
  have hj : j.1 < n := by simpa using j.2
  simp [compBlockNat, hi, hj] at hij

/-- When the bottom composition is the trivial single block `[A.sum]`,
`compositionSeaweed A [A.sum] R` coincides with `upperBlockParabolic`. -/
theorem compositionSeaweed_singleton_right (A : List ℕ) (R : Type*) [CommRing R] :
    compositionSeaweed A [A.sum] R =
      upperBlockParabolic (fun i : Fin A.sum ↦ compBlockNat A i.1) R := by
  ext X
  simp only [compositionSeaweed_def, mem_seaweed_iff, mem_upperBlockParabolic_iff,
    and_iff_left_iff_imp]
  intro _ i j hij; simp [compBlockNat, i.2, j.2] at hij

end CompositionSeaweed

/-! ### 4. Meander graph, directed arcs, functionals, and potentials -/

section MeanderGraph

/-- Top directed meander arcs `(j, i)` (`i < j`, `meanderBlockFlip A i = j`) on `Fin A.sum`. -/
def meanderTopArcs (A : List ℕ) : Finset (Fin A.sum × Fin A.sum) :=
  Finset.univ.filter fun p ↦ p.2 < p.1 ∧ meanderBlockFlip A p.2.1 = p.1.1

/-- Bottom directed meander arcs `(i, j)` (`i < j`, `meanderBlockFlip B i = j`) on `Fin A.sum`. -/
def meanderBotArcs (A B : List ℕ) : Finset (Fin A.sum × Fin A.sum) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ meanderBlockFlip B p.1.1 = p.2.1

/-- Full directed meander arc set `meanderTopArcs A ∪ meanderBotArcs A B` on `Fin A.sum`. -/
def meanderArcs (A B : List ℕ) : Finset (Fin A.sum × Fin A.sum) :=
  meanderTopArcs A ∪ meanderBotArcs A B

/-- Definitional unfolding of `meanderTopArcs`. -/
theorem meanderTopArcs_def (A : List ℕ) :
    meanderTopArcs A =
      Finset.univ.filter fun p ↦ p.2 < p.1 ∧ meanderBlockFlip A p.2.1 = p.1.1 := rfl

/-- Definitional unfolding of `meanderBotArcs`. -/
theorem meanderBotArcs_def (A B : List ℕ) :
    meanderBotArcs A B =
      Finset.univ.filter fun p ↦ p.1 < p.2 ∧ meanderBlockFlip B p.1.1 = p.2.1 := rfl

/-- Definitional unfolding of `meanderArcs`. -/
theorem meanderArcs_def (A B : List ℕ) :
    meanderArcs A B = meanderTopArcs A ∪ meanderBotArcs A B := rfl

@[simp] theorem mem_meanderTopArcs_iff {A : List ℕ} {p : Fin A.sum × Fin A.sum} :
    p ∈ meanderTopArcs A ↔ p.2 < p.1 ∧ meanderBlockFlip A p.2.1 = p.1.1 := by simp [meanderTopArcs]

@[simp] theorem mem_meanderBotArcs_iff {A B : List ℕ} {p : Fin A.sum × Fin A.sum} :
    p ∈ meanderBotArcs A B ↔ p.1 < p.2 ∧ meanderBlockFlip B p.1.1 = p.2.1 := by
  simp [meanderBotArcs]

@[simp] theorem mem_meanderArcs_iff {A B : List ℕ} {p : Fin A.sum × Fin A.sum} :
    p ∈ meanderArcs A B ↔ p ∈ meanderTopArcs A ∨ p ∈ meanderBotArcs A B := Finset.mem_union

theorem disjoint_meanderTopArcs_meanderBotArcs (A B : List ℕ) :
    Disjoint (meanderTopArcs A) (meanderBotArcs A B) :=
  Finset.disjoint_left.mpr fun _ htop hbot ↦
    lt_asymm (mem_meanderTopArcs_iff.mp htop).1 (mem_meanderBotArcs_iff.mp hbot).1

/-- Every meander arc has distinct endpoints. -/
theorem fst_ne_snd_of_mem_meanderArcs {A B : List ℕ} {p : Fin A.sum × Fin A.sum}
    (hp : p ∈ meanderArcs A B) : p.1 ≠ p.2 :=
  (mem_meanderArcs_iff.mp hp).elim
    (fun htop ↦ ne_of_gt (mem_meanderTopArcs_iff.mp htop).1)
    (fun hbot ↦ ne_of_lt (mem_meanderBotArcs_iff.mp hbot).1)

/-- Every directed meander arc `(i, j) ∈ meanderArcs A B` gives a root unit in
`compositionSeaweed A B R`. -/
theorem single_mem_compositionSeaweed_of_mem_meanderArcs {A B : List ℕ} {R : Type*} [CommRing R]
    {p : Fin A.sum × Fin A.sum} (hp : p ∈ meanderArcs A B) (c : R) :
    single p.1 p.2 (fst_ne_snd_of_mem_meanderArcs hp) c ∈ compositionSeaweed A B R := by
  rcases mem_meanderArcs_iff.mp hp with htop | hbot
  · rcases mem_meanderTopArcs_iff.mp htop with ⟨hlt, hflip⟩
    have hblk : compBlockNat A p.1.1 = compBlockNat A p.2.1 := by
      rw [← hflip, compBlockNat_meanderBlockFlip]
    have hB := monotone_compBlockNat B (Fin.le_of_lt hlt)
    refine mem_compositionSeaweed_iff.mpr ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [val_single, Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ absurd (ha ▸ hb ▸ hblk.le) hab
    · rw [val_single, Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ absurd (ha ▸ hb ▸ hB) hab
  · rcases mem_meanderBotArcs_iff.mp hbot with ⟨hlt, hflip⟩
    have hblk : compBlockNat B p.1.1 = compBlockNat B p.2.1 := by
      rw [← hflip, compBlockNat_meanderBlockFlip]
    have hA := monotone_compBlockNat A (Fin.le_of_lt hlt)
    refine mem_compositionSeaweed_iff.mpr ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [val_single, Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ absurd (ha ▸ hb ▸ hA) hab
    · rw [val_single, Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ absurd (ha ▸ hb ▸ hblk.symm.le) hab

/-- Canonical Dergachev--Kirillov meander functional on `compositionSeaweed A B R`, defined as the
restriction of `supportFunctional (meanderArcs A B)`. -/
def meanderFunctional (A B : List ℕ) (R : Type*) [CommRing R] :
    Module.Dual R (compositionSeaweed A B R) :=
  restrictSupportFunctional (compositionSeaweed A B R) (meanderArcs A B)

/-- Definitional unfolding of `meanderFunctional`. -/
theorem meanderFunctional_def (A B : List ℕ) (R : Type*) [CommRing R] :
    meanderFunctional A B R =
      restrictSupportFunctional (compositionSeaweed A B R) (meanderArcs A B) := rfl

@[simp] theorem meanderFunctional_apply (A B : List ℕ) (R : Type*) [CommRing R]
    (X : compositionSeaweed A B R) :
    meanderFunctional A B R X = ∑ p ∈ meanderArcs A B, X.1.1 p.1 p.2 := rfl

/-- `ψ : Fin A.sum → ℤ` is an **integer meander potential** for `(A | B)` if `ψ p.1 - ψ p.2 = 1`
along every directed arc `p ∈ meanderArcs A B`. -/
def IsMeanderPotential (A B : List ℕ) (ψ : Fin A.sum → ℤ) : Prop :=
  ∀ p ∈ meanderArcs A B, ψ p.1 - ψ p.2 = 1

/-- Definitional unfolding of `IsMeanderPotential`. -/
theorem isMeanderPotential_def (A B : List ℕ) (ψ : Fin A.sum → ℤ) :
    IsMeanderPotential A B ψ ↔ ∀ p ∈ meanderArcs A B, ψ p.1 - ψ p.2 = 1 := Iff.rfl

/-- Explicit top-and-bottom characterization of `IsMeanderPotential A B ψ`. -/
theorem isMeanderPotential_iff_top_bot {A B : List ℕ} {ψ : Fin A.sum → ℤ} :
    IsMeanderPotential A B ψ ↔
      (∀ i j : Fin A.sum, i < j → meanderBlockFlip A i.1 = j.1 → ψ j - ψ i = 1) ∧
      (∀ i j : Fin A.sum, i < j → meanderBlockFlip B i.1 = j.1 → ψ i - ψ j = 1) := by
  simp only [IsMeanderPotential, mem_meanderArcs_iff, mem_meanderTopArcs_iff,
    mem_meanderBotArcs_iff, or_imp, forall_and, Prod.forall]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij hf ↦ h1 j i ⟨hij, hf⟩, fun i j hij hf ↦ h2 i j ⟨hij, hf⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j i ⟨hij, hf⟩ ↦ h1 i j hij hf, fun i j ⟨hij, hf⟩ ↦ h2 i j hij hf⟩⟩

/-- Every directed tree meander admits a canonical integer potential (`sourceSideCount`). -/
theorem exists_isMeanderPotential_of_isDirectedTree {A B : List ℕ}
    (hT : IsDirectedTree (meanderArcs A B)) :
    ∃ ψ : Fin A.sum → ℤ, IsMeanderPotential A B ψ :=
  ⟨fun k ↦ (sourceSideCount (meanderArcs A B) k : ℤ), fun _ hp ↦ hT.treePathWeight_of_mem hp⟩

/-- Any two integer meander potentials on a connected meander graph differ by a constant. -/
theorem isMeanderPotential_sub_eq_const {A B : List ℕ}
    (hconn : (directedEdgeGraph (meanderArcs A B)).Connected)
    {ψ₁ ψ₂ : Fin A.sum → ℤ} (h₁ : IsMeanderPotential A B ψ₁) (h₂ : IsMeanderPotential A B ψ₂) :
    ∃ c : ℤ, ∀ i : Fin A.sum, ψ₁ i = ψ₂ i + c :=
  exists_const_add_eq_of_connected hconn fun {u v} hadj ↦ by
    rcases hadj.2 with huv | hvu
    · exact (h₁ (u, v) huv).trans (h₂ (u, v) huv).symm
    · have e1 : ψ₁ v - ψ₁ u = 1 := h₁ (v, u) hvu
      have e2 : ψ₂ v - ψ₂ u = 1 := h₂ (v, u) hvu; omega

/-- Traceless diagonal matrix in `compositionSeaweed A B K` built from an integer potential `ψ`
when `(A.sum : K) ≠ 0`. -/
noncomputable def meanderPotentialDiag {A B : List ℕ} {K : Type*} [Field K]
    (hn : (A.sum : K) ≠ 0) (ψ : Fin A.sum → ℤ) : compositionSeaweed A B K :=
  ⟨⟨Matrix.diagonal (fun i : Fin A.sum ↦ (ψ i : K)) -
      (((∑ i : Fin A.sum, (ψ i : K)) / (A.sum : K)) •
        (1 : Matrix (Fin A.sum) (Fin A.sum) K)), by
      rw [mem_sl_iff, Matrix.trace_sub, Matrix.trace_diagonal, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]⟩,
    diagonalCartan_le_compositionSeaweed A B K <| mem_diagonalCartan_iff.mpr <|
      (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_one.smul _)⟩

@[simp] theorem meanderPotentialDiag_val {A B : List ℕ} {K : Type*} [Field K]
    (hn : (A.sum : K) ≠ 0) (ψ : Fin A.sum → ℤ) :
    (meanderPotentialDiag (B := B) hn ψ).1.1 =
      Matrix.diagonal (fun i : Fin A.sum ↦ (ψ i : K)) -
        (((∑ i : Fin A.sum, (ψ i : K)) / (A.sum : K)) •
          (1 : Matrix (Fin A.sum) (Fin A.sum) K)) := rfl

/-- When `meanderArcs A B` is a directed tree, `meanderFunctional A B K` is Frobenius, and `ψ` is
any integer meander potential, the principal element of `meanderFunctional A B K` equals
`diag(ψ) - ((∑ i, ψ i) / A.sum) • 1`. -/
theorem principalElement_meanderFunctional_eq {A B : List ℕ} {K : Type*} [Field K]
    (hn : (A.sum : K) ≠ 0) (hT : IsDirectedTree (meanderArcs A B))
    (hF : LieAlgebra.IsFrobeniusFunctional (meanderFunctional A B K))
    {ψ : Fin A.sum → ℤ} (hψ : IsMeanderPotential A B ψ) :
    (LieAlgebra.principalElement hF).1.1 =
      Matrix.diagonal (fun i : Fin A.sum ↦ (ψ i : K)) -
        (((∑ i : Fin A.sum, (ψ i : K)) / (A.sum : K)) •
          (1 : Matrix (Fin A.sum) (Fin A.sum) K)) := by
  have hu : IsUnit (Fintype.card (Fin A.sum) : K) := by
    rw [Fintype.card_fin, isUnit_iff_ne_zero]; exact hn
  have hle : (TauCeti.diagonalCartan K (Fin A.sum)).comap (sl (Fin A.sum) K).incl ≤
      compositionSeaweed A B K := by
    rw [← diagonalCartan_def]; exact diagonalCartan_le_compositionSeaweed A B K
  have hp : (LieAlgebra.principalElement hF).1 = principalTreeDiag hu (meanderArcs A B) :=
    congrArg Subtype.val <| eq_principalTreeDiag_of_ker_kirillovForm_eq_bot hu hle hT
      hF.ker_eq_bot (LieAlgebra.apply_lie_principalElement hF)
  have hdiag_eq : principalTreeDiag hu (meanderArcs A B) =
      (meanderPotentialDiag (B := B) hn ψ).1 := by
    refine eq_of_isDiag_of_forall_mem_sub_diag_eq hu hT.connected
      (principalTreeDiag_isDiag hu _)
      ((Matrix.isDiag_diagonal _).sub (Matrix.isDiag_one.smul _)) fun s hs ↦ ?_
    rw [principalTreeDiag_val_sub_diag, hT.treePathWeight_of_mem hs, Int.cast_one]
    simp only [meanderPotentialDiag_val, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_sub_sub_cancel_right]
    rw [← Int.cast_sub, hψ s hs, Int.cast_one]
  rw [hp, hdiag_eq, meanderPotentialDiag_val]

/-! ### 5. Top/bottom meander involutions and single-cycle tree criterion -/

/-- Top involutive permutation on `Fin A.sum` induced by `meanderBlockFlip A`. -/
def meanderTopPerm (A : List ℕ) : Equiv.Perm (Fin A.sum) where
  toFun i := ⟨meanderBlockFlip A i.1, meanderBlockFlip_lt_sum i.2⟩
  invFun i := ⟨meanderBlockFlip A i.1, meanderBlockFlip_lt_sum i.2⟩
  left_inv i := Fin.ext (meanderBlockFlip_meanderBlockFlip A i.1)
  right_inv i := Fin.ext (meanderBlockFlip_meanderBlockFlip A i.1)

/-- Bottom involutive permutation on `Fin A.sum` induced by `meanderBlockFlip B` when
`A.sum = B.sum`. -/
def meanderBotPerm {A B : List ℕ} (hsum : A.sum = B.sum) : Equiv.Perm (Fin A.sum) where
  toFun i := ⟨meanderBlockFlip B i.1, by
    have hlt := meanderBlockFlip_lt_sum (A := B) (i := i.1) (by omega); omega⟩
  invFun i := ⟨meanderBlockFlip B i.1, by
    have hlt := meanderBlockFlip_lt_sum (A := B) (i := i.1) (by omega); omega⟩
  left_inv i := Fin.ext (meanderBlockFlip_meanderBlockFlip B i.1)
  right_inv i := Fin.ext (meanderBlockFlip_meanderBlockFlip B i.1)

@[simp] theorem meanderTopPerm_val (A : List ℕ) (i : Fin A.sum) :
    (meanderTopPerm A i).1 = meanderBlockFlip A i.1 := rfl

@[simp] theorem meanderBotPerm_val {A B : List ℕ} (hsum : A.sum = B.sum) (i : Fin A.sum) :
    (meanderBotPerm hsum i).1 = meanderBlockFlip B i.1 := rfl

@[simp] theorem meanderTopPerm_symm (A : List ℕ) :
    (meanderTopPerm A).symm = meanderTopPerm A := rfl

@[simp] theorem meanderBotPerm_symm {A B : List ℕ} (hsum : A.sum = B.sum) :
    (meanderBotPerm hsum).symm = meanderBotPerm hsum := rfl

@[simp] theorem meanderTopPerm_apply_self (A : List ℕ) (i : Fin A.sum) :
    meanderTopPerm A (meanderTopPerm A i) = i := Fin.ext (meanderBlockFlip_meanderBlockFlip A i.1)

@[simp] theorem meanderBotPerm_apply_self {A B : List ℕ} (hsum : A.sum = B.sum) (i : Fin A.sum) :
    meanderBotPerm hsum (meanderBotPerm hsum i) = i :=
  Fin.ext (meanderBlockFlip_meanderBlockFlip B i.1)

private theorem adj_meanderArcs_iff {A B : List ℕ} (hsum : A.sum = B.sum) {u v : Fin A.sum} :
    (directedEdgeGraph (meanderArcs A B)).Adj u v ↔
      u ≠ v ∧ (meanderTopPerm A u = v ∨ meanderBotPerm hsum u = v) := by
  simp only [directedEdgeGraph_adj, mem_meanderArcs_iff, mem_meanderTopArcs_iff,
    mem_meanderBotArcs_iff, Fin.ext_iff, meanderTopPerm_val, meanderBotPerm_val]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  · rcases h with (⟨_, hf⟩ | ⟨_, hf⟩) | (⟨_, hf⟩ | ⟨_, hf⟩)
    · exact Or.inl (by rw [← hf, meanderBlockFlip_meanderBlockFlip])
    · exact Or.inr hf
    · exact Or.inl hf
    · exact Or.inr (by rw [← hf, meanderBlockFlip_meanderBlockFlip])
  · rcases h with htop | hbot
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (Or.inl ⟨hlt, htop⟩)
      · exact Or.inl (Or.inl ⟨hgt, by rw [← htop, meanderBlockFlip_meanderBlockFlip]⟩)
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inr ⟨hlt, hbot⟩)
      · exact Or.inr (Or.inr ⟨hgt, by rw [← hbot, meanderBlockFlip_meanderBlockFlip]⟩)

private theorem not_top_eq_bot_of_ne {A B : List ℕ} (hsum : A.sum = B.sum)
    (hsimp : IsSimpleDirected (meanderArcs A B)) {u : Fin A.sum}
    (hne : u ≠ meanderTopPerm A u) : meanderTopPerm A u ≠ meanderBotPerm hsum u := by
  intro heq; have hv : meanderBlockFlip A u.1 = meanderBlockFlip B u.1 := congrArg Fin.val heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht : (meanderTopPerm A u, u) ∈ meanderArcs A B :=
      mem_meanderArcs_iff.mpr (Or.inl (mem_meanderTopArcs_iff.mpr ⟨hlt, rfl⟩))
    have hb : (u, meanderTopPerm A u) ∈ meanderArcs A B :=
      mem_meanderArcs_iff.mpr (Or.inr (mem_meanderBotArcs_iff.mpr ⟨hlt, hv.symm⟩))
    exact hsimp.swap_not_mem ht hb
  · have ht : (u, meanderTopPerm A u) ∈ meanderArcs A B :=
      mem_meanderArcs_iff.mpr (Or.inl (mem_meanderTopArcs_iff.mpr
        ⟨hgt, meanderBlockFlip_meanderBlockFlip A u.1⟩))
    have hb : (meanderTopPerm A u, u) ∈ meanderArcs A B :=
      mem_meanderArcs_iff.mpr (Or.inr (mem_meanderBotArcs_iff.mpr
        ⟨hgt, by dsimp; rw [hv, meanderBlockFlip_meanderBlockFlip]⟩))
    exact hsimp.swap_not_mem ht hb

private theorem reachable_of_sameCycle_meander {A B : List ℕ} (hsum : A.sum = B.sum) :
    ∀ (k : ℕ) (x : Fin A.sum),
      (directedEdgeGraph (meanderArcs A B)).Reachable x
        (((meanderBotPerm hsum * meanderTopPerm A) ^ k) x)
  | 0, _ => Reachable.rfl
  | k + 1, x => by
    let σ := meanderTopPerm A; let τ := meanderBotPerm hsum; let y := ((τ * σ) ^ k) x
    have hstep1 : (directedEdgeGraph (meanderArcs A B)).Reachable y (σ y) := by
      by_cases hy : y = σ y
      · rw [← hy]
      · exact Adj.reachable ((adj_meanderArcs_iff hsum).mpr ⟨hy, Or.inl rfl⟩)
    have hstep2 : (directedEdgeGraph (meanderArcs A B)).Reachable (σ y) (τ (σ y)) := by
      by_cases hsy : σ y = τ (σ y)
      · rw [← hsy]
      · exact Adj.reachable ((adj_meanderArcs_iff hsum).mpr ⟨hsy, Or.inr rfl⟩)
    have hpow : ((τ * σ) ^ (k + 1)) x = τ (σ y) := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact hpow ▸ (reachable_of_sameCycle_meander hsum k x).trans (hstep1.trans hstep2)

private def meanderAltSeq {V : Type*} (σ τ : Equiv.Perm V) (x : V) : ℕ → V
  | 0 => x
  | k + 1 => if k % 2 = 0 then σ (meanderAltSeq σ τ x k) else τ (meanderAltSeq σ τ x k)

@[simp] private theorem meanderAltSeq_zero {V : Type*} (σ τ : Equiv.Perm V) (x : V) :
    meanderAltSeq σ τ x 0 = x := rfl

@[simp] private theorem meanderAltSeq_succ {V : Type*} (σ τ : Equiv.Perm V) (x : V) (k : ℕ) :
    meanderAltSeq σ τ x (k + 1) =
      if k % 2 = 0 then σ (meanderAltSeq σ τ x k) else τ (meanderAltSeq σ τ x k) := rfl

private def meanderAltWalk {A B : List ℕ} (hsum : A.sum = B.sum) (x : Fin A.sum)
    (hstep : ∀ k : ℕ, meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x k ≠
      meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x (k + 1)) :
    ∀ m k : ℕ,
      (directedEdgeGraph (meanderArcs A B)).Walk
        (meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x m)
        (meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x (m + k))
  | _, 0 => Walk.nil
  | m, k + 1 =>
    have hadj : (directedEdgeGraph (meanderArcs A B)).Adj
        (meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x m)
        (meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x (m + 1)) := by
      rw [adj_meanderArcs_iff hsum]; refine ⟨hstep m, ?_⟩
      rw [meanderAltSeq_succ]; split_ifs <;> simp
    (Walk.cons hadj (meanderAltWalk hsum x hstep (m + 1) k)).copy rfl (by congr 1; omega)

private theorem meanderAltWalk_edges_chain {A B : List ℕ} (hsum : A.sum = B.sum)
    (hsimp : IsSimpleDirected (meanderArcs A B)) (x : Fin A.sum)
    (hstep : ∀ k : ℕ, meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x k ≠
      meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x (k + 1)) :
    ∀ m k : ℕ, List.IsChain (· ≠ ·) (meanderAltWalk hsum x hstep m k).edges
  | _, 0 => by simp [meanderAltWalk]
  | m, 1 => by
    change List.IsChain (· ≠ ·) [s(_, _)]
    exact List.isChain_singleton _
  | m, k + 2 => by
    have ih := meanderAltWalk_edges_chain hsum hsimp x hstep (m + 1) (k + 1)
    let seq := meanderAltSeq (meanderTopPerm A) (meanderBotPerm hsum) x
    have hne : seq m ≠ seq (m + 2) := by
      intro heq
      have h1 : seq (m + 1) = if m % 2 = 0 then meanderTopPerm A (seq m)
          else meanderBotPerm hsum (seq m) := rfl
      have h2 : seq (m + 2) = if (m + 1) % 2 = 0 then meanderTopPerm A (seq (m + 1))
          else meanderBotPerm hsum (seq (m + 1)) := rfl
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm, ↓reduceIte] at h1; simp only [hm1, ↓reduceIte] at h2
        have hbt : meanderBotPerm hsum (seq (m + 1)) = seq m := heq ▸ h2.symm
        have htop_eq : meanderTopPerm A (seq m) = meanderBotPerm hsum (seq m) := by
          have h := congrArg (meanderBotPerm hsum) hbt
          rw [meanderBotPerm_apply_self] at h; exact h1.symm.trans h
        exact not_top_eq_bot_of_ne hsum hsimp (by rw [← h1]; exact hstep m) htop_eq
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, ↓reduceIte] at h1; simp only [hm1, ↓reduceIte] at h2
        have htb : meanderTopPerm A (seq (m + 1)) = seq m := heq ▸ h2.symm
        have htop_eq : meanderTopPerm A (seq m) = meanderBotPerm hsum (seq m) := by
          have h := congrArg (meanderTopPerm A) htb
          rw [meanderTopPerm_apply_self] at h; exact h.symm.trans h1
        exact not_top_eq_bot_of_ne hsum hsimp (by rw [htop_eq, ← h1]; exact hstep m) htop_eq
    have hedge_ne : s(seq m, seq (m + 1)) ≠ s(seq (m + 1), seq (m + 2)) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨e1, _⟩ | ⟨e1, _⟩
      · exact hstep m e1
      · exact hne e1
    simp only [meanderAltWalk, Walk.edges_copy, Walk.edges_cons] at ih ⊢
    exact List.isChain_cons_cons.mpr ⟨hedge_ne, ih⟩

/-- **Single-cycle tree criterion for composition meanders**: when `0 < A.sum` and `A.sum = B.sum`,
`meanderArcs A B` is a directed tree on `Fin A.sum` if and only if it is simple directed with
`(meanderArcs A B).card + 1 = A.sum` and `meanderBotPerm hsum * meanderTopPerm A` acts with a
single orbit (`SameCycle`) on `Fin A.sum`. -/
theorem isDirectedTree_meanderArcs_iff_singleCycle {A B : List ℕ}
    (hn : 0 < A.sum) (hsum : A.sum = B.sum) :
    IsDirectedTree (meanderArcs A B) ↔
      IsSimpleDirected (meanderArcs A B) ∧
        (meanderArcs A B).card + 1 = A.sum ∧
        ∀ x y : Fin A.sum, (meanderBotPerm hsum * meanderTopPerm A).SameCycle x y := by
  let σ := meanderTopPerm A; let τ := meanderBotPerm hsum
  refine ⟨fun hT ↦ ⟨hT.1, by simpa [Fintype.card_fin] using hT.card_add_one_eq_card, ?_⟩,
    fun ⟨hsimp, hcard, hcyc⟩ ↦ ?_⟩
  · have hself (x : Fin A.sum) : (τ * σ).SameCycle x (σ x) := by
      have hterm : ∃ k : ℕ, meanderAltSeq σ τ x k = meanderAltSeq σ τ x (k + 1) := by
        by_contra hall; push Not at hall
        let W := meanderAltWalk hsum x hall 0 (A.sum + 1)
        have hpath : W.IsPath :=
          (hT.isAcyclic.isPath_iff_isChain W).mpr
            (meanderAltWalk_edges_chain hsum hT.1 x hall 0 (A.sum + 1))
        have hlen := hpath.length_lt
        have hwlen : W.length = A.sum + 1 := by
          have hgen : ∀ m k, (meanderAltWalk hsum x hall m k).length = k := by
            intro m k; induction k generalizing m with
            | zero => rfl
            | succ k ih =>
              simp only [meanderAltWalk, Walk.length_copy, Walk.length_cons, ih (m + 1)]
          exact hgen 0 (A.sum + 1)
        rw [Fintype.card_fin, hwlen] at hlen; omega
      obtain ⟨k, hk⟩ := hterm
      have hreach_even : ∀ q : ℕ, (τ * σ).SameCycle x (meanderAltSeq σ τ x (2 * q)) := by
        intro q; induction q with
        | zero => exact Equiv.Perm.SameCycle.rfl
        | succ q ih =>
          have hstep : meanderAltSeq σ τ x (2 * (q + 1)) =
              (τ * σ) (meanderAltSeq σ τ x (2 * q)) := by
            rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, meanderAltSeq_succ,
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), meanderAltSeq_succ,
              ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, Equiv.Perm.mul_apply]
          rw [hstep]; exact ih.apply_right
      have hreach_odd : ∀ q : ℕ,
          (τ * σ).SameCycle (σ x) (meanderAltSeq σ τ x (2 * q + 1)) := by
        intro q; induction q with
        | zero =>
          rw [show 2 * 0 + 1 = 0 + 1 from rfl, meanderAltSeq_succ,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, meanderAltSeq_zero]
        | succ q ih =>
          have hstep : (τ * σ) (meanderAltSeq σ τ x (2 * (q + 1) + 1)) =
              meanderAltSeq σ τ x (2 * q + 1) := by
            rw [meanderAltSeq_succ, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
              show 2 * (q + 1) = (2 * q + 1) + 1 by omega, meanderAltSeq_succ,
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Equiv.Perm.mul_apply]
            simp [σ, τ]
          exact ih.trans ((hstep ▸ (Equiv.Perm.SameCycle.rfl (f := τ * σ)
            (x := meanderAltSeq σ τ x (2 * (q + 1) + 1))).apply_right).symm)
      by_cases hpar : k % 2 = 0
      · have hk_eq : meanderAltSeq σ τ x (2 * (k / 2)) =
            meanderAltSeq σ τ x (2 * (k / 2) + 1) := by
          rwa [show 2 * (k / 2) = k by omega, show k + 1 = k + 1 from rfl]
        exact (hreach_even (k / 2)).trans (hk_eq ▸ (hreach_odd (k / 2)).symm)
      · have hk_eq : meanderAltSeq σ τ x (2 * (k / 2) + 1) =
            meanderAltSeq σ τ x (2 * (k / 2 + 1)) := by
          rwa [show 2 * (k / 2) + 1 = k by omega, show 2 * (k / 2 + 1) = k + 1 by omega]
        exact (hreach_even (k / 2 + 1)).trans (hk_eq.symm ▸ (hreach_odd (k / 2)).symm)
    have hadj_cyc : ∀ {u v : Fin A.sum},
        (directedEdgeGraph (meanderArcs A B)).Adj u v → (τ * σ).SameCycle u v := by
      intro u v hadj; rcases ((adj_meanderArcs_iff hsum).mp hadj).2 with rfl | rfl
      · exact hself u
      · have h1 : (τ * σ) (σ u) = τ u := by simp [Equiv.Perm.mul_apply, σ]
        exact (hself u).trans (h1 ▸ (Equiv.Perm.SameCycle.rfl (f := τ * σ) (x := σ u)).apply_right)
    intro x y; obtain ⟨p⟩ := hT.connected x y
    induction p with
    | nil => exact Equiv.Perm.SameCycle.rfl
    | @cons a b c hab _ ih => exact (hadj_cyc hab).trans ih
  · rw [isDirectedTree_iff_connected_and_card_add_one, Fintype.card_fin]
    refine ⟨hsimp, ?_, hcard⟩
    have _ : Nonempty (Fin A.sum) := ⟨⟨0, hn⟩⟩
    refine Connected.mk fun x y ↦ ?_
    obtain ⟨k, rfl⟩ := (hcyc x y).exists_nat_pow_eq
    exact reachable_of_sameCycle_meander hsum k x

/-! ### 6. Concrete positive and negative meander witnesses -/

/-- **Positive witness**: for `A = [1, 2]` and `B = [3]`, `meanderArcs [1, 2] [3]` is the directed
path `{(0, 2), (2, 1)}`, hence a directed tree on `Fin 3`. -/
theorem isDirectedTree_meanderArcs_one_two_three :
    IsDirectedTree (meanderArcs [1, 2] [3]) := by
  have hsum : ([1, 2] : List ℕ).sum = ([3] : List ℕ).sum := rfl
  rw [isDirectedTree_meanderArcs_iff_singleCycle (by decide) hsum]
  refine ⟨⟨by decide, by decide⟩, by decide, fun x y ↦ ?_⟩
  let g := meanderBotPerm hsum * meanderTopPerm [1, 2]
  let u0 : Fin ([1, 2] : List ℕ).sum := ⟨0, by decide⟩
  let u1 : Fin ([1, 2] : List ℕ).sum := ⟨1, by decide⟩
  let u2 : Fin ([1, 2] : List ℕ).sum := ⟨2, by decide⟩
  have h02 : g u0 = u2 := Fin.ext (by
    change meanderBlockFlip [3] (meanderBlockFlip [1, 2] 0) = 2; decide)
  have h21 : g u2 = u1 := Fin.ext (by
    change meanderBlockFlip [3] (meanderBlockFlip [1, 2] 2) = 1; decide)
  have hreach (u : Fin ([1, 2] : List ℕ).sum) : g.SameCycle u0 u := by
    fin_cases u
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨2, by change (g * g) u0 = u1; rw [Equiv.Perm.mul_apply, h02, h21]⟩
    · exact ⟨1, by rw [zpow_one]; exact h02⟩
  exact (hreach x).symm.trans (hreach y)

/-- **Negative witness (2-cycle / antiparallel pair)**: for `A = [2]` and `B = [2]`,
`meanderArcs [2] [2] = {(1, 0), (0, 1)}` fails `IsSimpleDirected`, hence is not a directed tree. -/
theorem not_isDirectedTree_meanderArcs_two_two :
    ¬ IsDirectedTree (meanderArcs [2] [2]) := by
  intro hT
  let v0 : Fin ([2] : List ℕ).sum := ⟨0, by decide⟩
  let v1 : Fin ([2] : List ℕ).sum := ⟨1, by decide⟩
  have h10 : (v1, v0) ∈ meanderArcs [2] [2] :=
    mem_meanderArcs_iff.mpr (Or.inl (mem_meanderTopArcs_iff.mpr ⟨by decide, by decide⟩))
  have h01 : (v0, v1) ∈ meanderArcs [2] [2] :=
    mem_meanderArcs_iff.mpr (Or.inr (mem_meanderBotArcs_iff.mpr ⟨by decide, by decide⟩))
  exact hT.1.swap_not_mem h10 h01

/-- **Negative witness (disconnected)**: for `A = [1, 1, 1]` and `B = [3]`, `meanderArcs` has only
one arc `{(0, 2)}` on `3` vertices, hence is disconnected and not a directed tree. -/
theorem not_isDirectedTree_meanderArcs_ones_three :
    ¬ IsDirectedTree (meanderArcs [1, 1, 1] [3]) := by
  intro hT; have hcard := hT.card_add_one_eq_card; revert hcard; decide

end MeanderGraph

end LieAlgebra.SpecialLinear
