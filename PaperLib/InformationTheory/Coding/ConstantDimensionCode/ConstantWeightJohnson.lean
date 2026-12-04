module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.JohnsonElias

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Constant-Weight Codes and Classical Johnson Bounds I and II

This module develops the foundational coding-theoretic API for constant-weight codes over finite
coordinate spaces `ι → α` (specializing to binary constant-weight codes over `ZMod 2`) together
with the classical Johnson upper bounds I and II, proved under standard Lean axioms:

1. **Binary Hamming distance–inner-weight identity**: for binary words `a, b : ι → ZMod 2`,
   `hammingDist a b + 2 * hammingNorm (a * b) = hammingNorm a + hammingNorm b` and
   `hammingDist a b = hammingNorm a + hammingNorm b - 2 * hammingNorm (a * b)`.
2. **Constant-weight and minimum-distance code predicates**:
   `PaperLib.InformationTheory.IsConstantWeightCode`,
   `PaperLib.InformationTheory.IsMinHammingDistCode`,
   `PaperLib.InformationTheory.HasExactMinHammingDist`, equivalence transport, `r`-fold
   coordinate concatenation (`PaperLib.InformationTheory.repeatCoords`), and the extremal binary
   constant-weight code size `PaperLib.InformationTheory.maxConstantWeightCard n d w`
   ($A(n, d, w)$), defined as the binary specialization `TauCeti.maxHammingConstWeightCodeCard 2`
   and characterized as a supremum via `PaperLib.InformationTheory.maxConstantWeightCard_eq_sSup`.
3. **Restricted Johnson Bound I**:
   `PaperLib.InformationTheory.maxConstantWeightCard_le_johnsonBoundI` and its real floor
   formulation `PaperLib.InformationTheory.maxConstantWeightCard_le_floor_johnsonBoundI`, derived
   from the $q$-ary restricted Johnson bound in `PaperLib.InformationTheory.Coding.JohnsonElias`
   ($q = 2$). Whenever `(n : ℤ) * ((w : ℤ) - (δ : ℤ)) < (w : ℤ) ^ 2`, we obtain
   $A(n, 2\delta, w) \le \lfloor n \delta / (w^2 - n(w - \delta)) \rfloor$.
4. **Classical Johnson Bound II recurrence**:
   `PaperLib.InformationTheory.mul_maxConstantWeightCard_le_step` and
   `PaperLib.InformationTheory.maxConstantWeightCard_le_floor_johnsonBoundII_step`. Puncturing onto
   support fibers gives $w \cdot A(n, d, w) \le n \cdot A(n - 1, d, w - 1)$ for $1 \le w$.

## Main definitions

* `PaperLib.InformationTheory.IsConstantWeightCode`: predicate that every codeword has Hamming
  weight `w`.
* `PaperLib.InformationTheory.IsMinHammingDistCode`: predicate that distinct codewords have Hamming
  distance at least `d`.
* `PaperLib.InformationTheory.HasExactMinHammingDist`: predicate that `d` is the exact minimum
  Hamming distance attained by a pair of distinct codewords.
* `PaperLib.InformationTheory.repeatCoords`: `r`-fold coordinate repetition from `ι → α` to
  `Fin r × ι → α`.
* `PaperLib.InformationTheory.maxConstantWeightCard`: extremal size $A(n, d, w)$ of a binary
  constant-weight code of length `n`, weight `w`, and minimum distance at least `d`, specializing
  `TauCeti.maxHammingConstWeightCodeCard 2`.

## Main results

* `PaperLib.InformationTheory.hammingDist_add_two_mul_hammingNorm_mul`,
  `PaperLib.InformationTheory.hammingDist_eq_add_sub_two_mul_mul`,
  `PaperLib.InformationTheory.two_mul_hammingNorm_mul_le_of_le_hammingDist`: binary Hamming
  distance and overlap-weight identities.
* `PaperLib.InformationTheory.IsConstantWeightCode.mono`,
  `PaperLib.InformationTheory.IsMinHammingDistCode.mono`,
  `PaperLib.InformationTheory.IsConstantWeightCode.reindex`,
  `PaperLib.InformationTheory.IsMinHammingDistCode.reindex`,
  `PaperLib.InformationTheory.hammingNorm_repeatCoords`,
  `PaperLib.InformationTheory.hammingDist_repeatCoords`,
  `PaperLib.InformationTheory.repeatCoords_injective`: structural API for constant-weight and
  minimum-distance codes.
* `PaperLib.InformationTheory.maxConstantWeightCard_def`,
  `PaperLib.InformationTheory.maxConstantWeightCard_eq_sSup`,
  `PaperLib.InformationTheory.ncard_le_maxConstantWeightCard`,
  `PaperLib.InformationTheory.exists_achieves_maxConstantWeightCard`,
  `PaperLib.InformationTheory.maxConstantWeightCard_anti_dist`,
  `PaperLib.InformationTheory.maxConstantWeightCard_le_mul_of_pos`: definition unfolding, supremum
  characterization, upper bound, attainment, distance anti-monotonicity, and repetition scaling for
  $A(n, d, w)$.
* `PaperLib.InformationTheory.ncard_mul_sub_le_of_isConstantWeightCode`,
  `PaperLib.InformationTheory.maxConstantWeightCard_le_johnsonBoundI`,
  `PaperLib.InformationTheory.maxConstantWeightCard_le_floor_johnsonBoundI`: Restricted Johnson
  Bound I.
* `PaperLib.InformationTheory.mul_maxConstantWeightCard_le_step`,
  `PaperLib.InformationTheory.maxConstantWeightCard_le_floor_johnsonBoundII_step`,
  `PaperLib.InformationTheory.maxConstantWeightCard_three_two_two`: Johnson Bound II one-step
  recurrence and the concrete value $A(3, 2, 2) = 3$.

## References

* S. M. Johnson, *A new upper bound for error-correcting codes*, IRE Trans. Inf. Theory **8**
  (1962), 203–207, doi:10.1109/tit.1962.1057714.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.

## Tags

constant-weight code, Johnson bound, Hamming distance, coding theory
-/

public section

open scoped Finset

namespace PaperLib.InformationTheory

/-! ### Binary Hamming distance and coordinatewise product weight -/

section BinaryWeightIdentity

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- Over `ZMod 2`, for any words `a, b : ι → ZMod 2` on a finite index type `ι`,
`hammingDist a b + 2 * hammingNorm (a * b) = hammingNorm a + hammingNorm b`. -/
theorem hammingDist_add_two_mul_hammingNorm_mul {ι : Type*} [Fintype ι]
    (a b : ι → ZMod 2) :
    hammingDist a b + 2 * hammingNorm (a * b) = hammingNorm a + hammingNorm b := by
  classical
  simp only [hammingDist, hammingNorm, Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (if a i ≠ b i then 1 else 0) + 2 * (if a i * b i ≠ 0 then 1 else 0) = _
  by_cases ha : a i = 0 <;> by_cases hb : b i = 0
  · simp [ha, hb]
  · simp [ha, hb, eq_comm]
  · simp [ha, hb]
  · rw [zmod_two_eq_one_of_ne_zero ha, zmod_two_eq_one_of_ne_zero hb]
    simp

/-- Subtraction form of the binary Hamming distance–product-weight identity:
`hammingDist a b = hammingNorm a + hammingNorm b - 2 * hammingNorm (a * b)`. -/
theorem hammingDist_eq_add_sub_two_mul_mul {ι : Type*} [Fintype ι]
    (a b : ι → ZMod 2) :
    hammingDist a b = hammingNorm a + hammingNorm b - 2 * hammingNorm (a * b) := by
  have h := hammingDist_add_two_mul_hammingNorm_mul a b
  omega

/-- Upper bound on `2 * hammingNorm (a * b)` from a lower bound on `hammingDist a b`. -/
theorem two_mul_hammingNorm_mul_le_of_le_hammingDist {ι : Type*} [Fintype ι]
    {a b : ι → ZMod 2} {w d : ℕ} (ha : hammingNorm a = w) (hb : hammingNorm b = w)
    (hd : d ≤ hammingDist a b) :
    d + 2 * hammingNorm (a * b) ≤ 2 * w := by
  have h := hammingDist_add_two_mul_hammingNorm_mul a b
  omega

end BinaryWeightIdentity

/-! ### Constant-weight codes, minimum Hamming distance, and extremal code size -/

section ConstantWeightPredicates

/-- Predicate that every codeword in `C ⊆ (ι → α)` has exact Hamming weight `w`. -/
@[expose]
def IsConstantWeightCode {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (w : ℕ) (C : Set (ι → α)) : Prop :=
  ∀ x ∈ C, hammingNorm x = w

/-- Definitional unfolding of `IsConstantWeightCode`. -/
lemma isConstantWeightCode_def {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (w : ℕ) (C : Set (ι → α)) :
    IsConstantWeightCode w C = ∀ x ∈ C, hammingNorm x = w := by rfl

/-- The empty code is a constant-weight code of any weight `w`. -/
@[simp]
lemma isConstantWeightCode_empty {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (w : ℕ) : IsConstantWeightCode w (∅ : Set (ι → α)) :=
  fun _ h ↦ False.elim h

/-- A singleton code `{x}` has constant weight `w` iff `hammingNorm x = w`. -/
@[simp]
lemma isConstantWeightCode_singleton_iff {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    {w : ℕ} {x : ι → α} :
    IsConstantWeightCode w ({x} : Set (ι → α)) ↔ hammingNorm x = w :=
  ⟨fun h ↦ h x (Set.mem_singleton x), fun h _ hy ↦ (Set.mem_singleton_iff.mp hy) ▸ h⟩

/-- Predicate that every pair of distinct codewords in `C` has Hamming distance at least `d`. -/
@[expose]
def IsMinHammingDistCode {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) (C : Set (ι → α)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- Definitional unfolding of `IsMinHammingDistCode`. -/
lemma isMinHammingDistCode_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) (C : Set (ι → α)) :
    IsMinHammingDistCode d C = ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by rfl

/-- The empty code vacuously has minimum Hamming distance at least `d`. -/
@[simp]
lemma isMinHammingDistCode_empty {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) : IsMinHammingDistCode d (∅ : Set (ι → α)) :=
  fun _ h ↦ False.elim h

/-- Every singleton code `{x}` vacuously has minimum Hamming distance at least `d`. -/
@[simp]
lemma isMinHammingDistCode_singleton {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) (x : ι → α) : IsMinHammingDistCode d ({x} : Set (ι → α)) := by
  intro a ha b hb hne
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] at hne
  exact False.elim (hne rfl)

/-- Every code vacuously has minimum Hamming distance at least `0`. -/
@[simp]
lemma isMinHammingDistCode_zero {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) : IsMinHammingDistCode 0 C :=
  fun _ _ _ _ _ ↦ Nat.zero_le _

/-- Distinct codewords in a code of minimum distance `d` have Hamming distance at least `d`. -/
lemma IsMinHammingDistCode.le_hammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    {d : ℕ} {C : Set (ι → α)} (hC : IsMinHammingDistCode d C)
    {x y : ι → α} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    d ≤ hammingDist x y :=
  hC x hx y hy hne

/-- Predicate that `C` has minimum Hamming distance `d` and attains distance `d` on at least one
distinct codeword pair. -/
@[expose]
def HasExactMinHammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) (C : Set (ι → α)) : Prop :=
  IsMinHammingDistCode d C ∧ ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d

/-- Definitional unfolding of `HasExactMinHammingDist`. -/
lemma hasExactMinHammingDist_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) (C : Set (ι → α)) :
    HasExactMinHammingDist d C =
      (IsMinHammingDistCode d C ∧ ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d) := by rfl

/-- The empty code does not attain an exact minimum Hamming distance. -/
@[simp]
lemma not_hasExactMinHammingDist_empty {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) : ¬ HasExactMinHammingDist d (∅ : Set (ι → α)) := by
  rintro ⟨_, _, hx, _⟩
  exact hx

/-- A singleton code does not attain an exact minimum Hamming distance. -/
@[simp]
lemma not_hasExactMinHammingDist_singleton {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ℕ) (x : ι → α) : ¬ HasExactMinHammingDist d ({x} : Set (ι → α)) := by
  rintro ⟨_, a, ha, b, hb, hne, _⟩
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] at hne
  exact hne rfl

/-- Monotonicity of `IsConstantWeightCode` under subset inclusion. -/
lemma IsConstantWeightCode.mono {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    {w : ℕ} {C C' : Set (ι → α)}
    (hC : IsConstantWeightCode w C) (hsub : C' ⊆ C) :
    IsConstantWeightCode w C' :=
  fun x hx ↦ hC x (hsub hx)

/-- Monotonicity of `IsMinHammingDistCode` in the distance parameter and under subsets. -/
lemma IsMinHammingDistCode.mono {ι α : Type*} [Fintype ι] [DecidableEq α]
    {d d' : ℕ} {C C' : Set (ι → α)}
    (hC : IsMinHammingDistCode d C) (hd : d' ≤ d) (hsub : C' ⊆ C) :
    IsMinHammingDistCode d' C' :=
  fun x hx y hy hne ↦ hd.trans (hC x (hsub hx) y (hsub hy) hne)

/-- Transport of `IsConstantWeightCode` along a coordinate equivalence `e : ι' ≃ ι`. -/
lemma IsConstantWeightCode.reindex {ι ι' α : Type*} [Fintype ι] [Fintype ι']
    [Zero α] [DecidableEq α] {w : ℕ} {C : Set (ι → α)}
    (hC : IsConstantWeightCode w C) (e : ι' ≃ ι) :
    IsConstantWeightCode w ((fun x : ι → α ↦ x ∘ e) '' C) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← hC x hx]
  simp only [hammingNorm, Function.comp_apply]
  exact Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ by simpa using hj)
    (fun j₁ _ j₂ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩)

/-- Transport of `IsMinHammingDistCode` along a coordinate equivalence `e : ι' ≃ ι`. -/
lemma IsMinHammingDistCode.reindex {ι ι' α : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq α] {d : ℕ} {C : Set (ι → α)}
    (hC : IsMinHammingDistCode d C) (e : ι' ≃ ι) :
    IsMinHammingDistCode d ((fun x : ι → α ↦ x ∘ e) '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (by rw [h])
  refine (hC x hx y hy hxy).trans_eq ?_
  simp only [hammingDist, Function.comp_apply]
  exact Finset.card_bij (fun i _ ↦ e.symm i)
    (fun i hi ↦ by simpa using hi)
    (fun i₁ _ i₂ _ h ↦ e.symm.injective h)
    (fun j hj ↦ ⟨e j, by simpa using hj, e.symm_apply_apply j⟩)

/-- `r`-fold coordinate repetition `(k, i) ↦ x i` from `ι → α` to `(Fin r × ι) → α`. -/
@[expose]
def repeatCoords {ι α : Type*} (r : ℕ) (x : ι → α) : Fin r × ι → α :=
  fun p ↦ x p.2

/-- Definitional unfolding of `repeatCoords`. -/
lemma repeatCoords_apply {ι α : Type*} (r : ℕ) (x : ι → α) (p : Fin r × ι) :
    repeatCoords r x p = x p.2 := by rfl

/-- Hamming weight scales by `r` under `r`-fold coordinate repetition. -/
@[simp]
theorem hammingNorm_repeatCoords {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (r : ℕ) (x : ι → α) :
    hammingNorm (repeatCoords r x) = r * hammingNorm x := by
  simp only [hammingNorm, repeatCoords]
  have heq : (Finset.univ.filter fun p : Fin r × ι ↦ x p.2 ≠ 0) =
      (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ.filter fun i : ι ↦ x i ≠ 0) := by
    ext ⟨k, i⟩
    simp
  have hc := congrArg Finset.card heq
  rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc

/-- Hamming distance scales by `r` under `r`-fold coordinate repetition. -/
@[simp]
theorem hammingDist_repeatCoords {ι α : Type*} [Fintype ι] [DecidableEq α]
    (r : ℕ) (x y : ι → α) :
    hammingDist (repeatCoords r x) (repeatCoords r y) = r * hammingDist x y := by
  simp only [hammingDist, repeatCoords]
  have heq : (Finset.univ.filter fun p : Fin r × ι ↦ x p.2 ≠ y p.2) =
      (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ.filter fun i : ι ↦ x i ≠ y i) := by
    ext ⟨k, i⟩
    simp
  have hc := congrArg Finset.card heq
  rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc

/-- Injectivity of `repeatCoords r` when `1 ≤ r`. -/
theorem repeatCoords_injective {ι α : Type*} {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (repeatCoords r : (ι → α) → Fin r × ι → α) := by
  intro x y h
  funext i
  exact congrFun h (⟨0, hr⟩, i)

end ConstantWeightPredicates

/-! ### Extremal binary constant-weight code size $A(n, d, w)$ -/

section ExtremalConstantWeight

/-- Maximum cardinality $A(n, d, w)$ of a binary constant-weight-`w` code in `Fin n → ZMod 2`
with minimum Hamming distance at least `d`, defined as `TauCeti.maxHammingConstWeightCodeCard 2`. -/
@[expose]
noncomputable def maxConstantWeightCard (n d w : ℕ) : ℕ :=
  TauCeti.maxHammingConstWeightCodeCard 2 n d w

/-- Definitional unfolding of `maxConstantWeightCard`. -/
lemma maxConstantWeightCard_def (n d w : ℕ) :
    maxConstantWeightCard n d w = TauCeti.maxHammingConstWeightCodeCard 2 n d w := rfl

/-- Every binary `(n, ≥ d, w)` constant-weight code on any `n`-element coordinate type `ι` has
cardinality at most `maxConstantWeightCard n d w`. -/
theorem ncard_le_maxConstantWeightCard {ι : Type*} [Fintype ι] {n d w : ℕ}
    (hn : Fintype.card ι = n) {C : Set (ι → ZMod 2)}
    (hw : IsConstantWeightCode w C) (hd : IsMinHammingDistCode d C) :
    C.ncard ≤ maxConstantWeightCard n d w := by
  classical
  rw [Set.ncard_eq_toFinset_card' C, maxConstantWeightCard_def]
  exact TauCeti.card_le_maxHammingConstWeightCodeCard
    (fun c hc ↦ hw c (Set.mem_toFinset.mp hc))
    (fun x hx y hy hne ↦ hd x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hne)
    hn (ZMod.card 2)

/-- Attainment of `maxConstantWeightCard n d w` by a concrete binary constant-weight code. -/
theorem exists_achieves_maxConstantWeightCard (n d w : ℕ) :
    ∃ C : Set (Fin n → ZMod 2),
      IsConstantWeightCode w C ∧ IsMinHammingDistCode d C ∧
        C.ncard = maxConstantWeightCard n d w := by
  obtain ⟨C, hw, hd, hcard⟩ := TauCeti.exists_hammingConstWeightCode_card_eq (q := 2) n d w
  let C' : Finset (Fin n → ZMod 2) := C
  refine ⟨(C' : Set (Fin n → ZMod 2)), ?_, ?_, ?_⟩
  · intro x hx
    exact hw x hx
  · intro x hx y hy hne
    exact hd x hx y hy hne
  · rw [Set.ncard_coe_finset]
    exact hcard.trans (maxConstantWeightCard_def n d w).symm

/-- Supremum characterization of `maxConstantWeightCard n d w` over binary constant-weight codes
in `Fin n → ZMod 2`. -/
theorem maxConstantWeightCard_eq_sSup (n d w : ℕ) :
    maxConstantWeightCard n d w = sSup { M : ℕ | ∃ C : Set (Fin n → ZMod 2),
      IsConstantWeightCode w C ∧ IsMinHammingDistCode d C ∧ C.ncard = M } := by
  set S : Set ℕ := { M : ℕ | ∃ C : Set (Fin n → ZMod 2),
    IsConstantWeightCode w C ∧ IsMinHammingDistCode d C ∧ C.ncard = M }
  have hne : S.Nonempty :=
    ⟨0, ∅, isConstantWeightCode_empty w, isMinHammingDistCode_empty d, Set.ncard_empty _⟩
  have hbdd : BddAbove S := by
    refine ⟨maxConstantWeightCard n d w, ?_⟩
    rintro M ⟨C, hw, hd, rfl⟩
    exact ncard_le_maxConstantWeightCard (Fintype.card_fin n) hw hd
  apply le_antisymm
  · obtain ⟨C, hw, hd, hcard⟩ := exists_achieves_maxConstantWeightCard n d w
    exact hcard ▸ le_csSup hbdd ⟨C, hw, hd, rfl⟩
  · exact csSup_le hne fun M ⟨C, hw, hd, hcard⟩ ↦
      hcard ▸ ncard_le_maxConstantWeightCard (Fintype.card_fin n) hw hd

/-- Anti-monotonicity of `maxConstantWeightCard` in the minimum distance parameter `d`. -/
@[gcongr]
theorem maxConstantWeightCard_anti_dist {n d₁ d₂ w : ℕ} (hd : d₁ ≤ d₂) :
    maxConstantWeightCard n d₂ w ≤ maxConstantWeightCard n d₁ w := by
  obtain ⟨C, hw, hd2, hcard⟩ := exists_achieves_maxConstantWeightCard n d₂ w
  rw [← hcard]
  exact ncard_le_maxConstantWeightCard (Fintype.card_fin n) hw (hd2.mono hd Set.Subset.rfl)

/-- Scaling monotonic bound under `r`-fold coordinate repetition:
`maxConstantWeightCard n d w ≤ maxConstantWeightCard (r * n) (r * d) (r * w)` for `1 ≤ r`. -/
theorem maxConstantWeightCard_le_mul_of_pos {r : ℕ} (hr : 1 ≤ r) (n d w : ℕ) :
    maxConstantWeightCard n d w ≤ maxConstantWeightCard (r * n) (r * d) (r * w) := by
  obtain ⟨C, hw, hd, hcard⟩ := exists_achieves_maxConstantWeightCard n d w
  let C_rep : Set (Fin r × Fin n → ZMod 2) := repeatCoords r '' C
  have hw_rep : IsConstantWeightCode (r * w) C_rep := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hammingNorm_repeatCoords, hw x hx]
  have hd_rep : IsMinHammingDistCode (r * d) C_rep := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [hammingDist_repeatCoords]
    exact Nat.mul_le_mul_left r (hd x hx y hy fun h ↦ hne (congrArg _ h))
  have hcard_rep : C_rep.ncard = C.ncard :=
    Set.ncard_image_of_injective C (repeatCoords_injective hr)
  rw [← hcard, ← hcard_rep]
  exact ncard_le_maxConstantWeightCard
    (by simp [Fintype.card_prod, Fintype.card_fin]) hw_rep hd_rep

end ExtremalConstantWeight

/-! ### Restricted Johnson Bound I (via `JohnsonElias`) -/

section JohnsonBoundI

/-- Multiplicative form of the restricted Johnson Bound I for any binary constant-weight code `C`
on a finite coordinate type `ι`:
`(C.ncard : ℤ) * ((w : ℤ) ^ 2 - (Fintype.card ι : ℤ) * ((w : ℤ) - (δ : ℤ))) ≤
  (Fintype.card ι : ℤ) * (δ : ℤ)` whenever the quadratic denominator is positive (or unconditionally
when `C` is nonempty, and for empty `C` as well since `n * δ ≥ 0`). -/
theorem ncard_mul_sub_le_of_isConstantWeightCode {ι : Type*} [Fintype ι]
    {w δ : ℕ} {C : Set (ι → ZMod 2)}
    (hw : IsConstantWeightCode w C) (hd : IsMinHammingDistCode (2 * δ) C) :
    (C.ncard : ℤ) * ((w : ℤ) ^ 2 - (Fintype.card ι : ℤ) * ((w : ℤ) - (δ : ℤ))) ≤
      (Fintype.card ι : ℤ) * (δ : ℤ) := by
  classical
  rcases le_or_gt ((w : ℤ) ^ 2) ((Fintype.card ι : ℤ) * ((w : ℤ) - (δ : ℤ))) with
      hnonpos | hpos
  · have hmul : (C.ncard : ℤ) *
        ((w : ℤ) ^ 2 - (Fintype.card ι : ℤ) * ((w : ℤ) - (δ : ℤ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hnonpos)
    exact hmul.trans (by positivity)
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hn_pos
    · have hw_pos : 0 < w := by
        by_contra hw0
        have hwz : w = 0 := by omega
        simp [hn0, hwz] at hpos
      have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
      have hC_empty : C = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hwt := hw x hx
        simp only [hammingNorm, Finset.univ_eq_empty, Finset.filter_empty,
          Finset.card_empty] at hwt
        omega
      simp [hC_empty]
    · have hα : 1 < Fintype.card (ZMod 2) := by
        rw [ZMod.card 2]
        omega
      let F_code : Finset (ι → ZMod 2) := C.toFinset
      have hcard : (C.ncard : ℤ) = (#F_code : ℤ) := by
        rw [Set.ncard_eq_toFinset_card']
      set n : ℝ := (Fintype.card ι : ℝ)
      have hn_r_pos : 0 < n := by
        dsimp [n]
        exact_mod_cast hn_pos
      have hnum_r_pos : 0 < (w : ℝ) ^ 2 - n * ((w : ℝ) - (δ : ℝ)) := by
        dsimp [n]
        have hpos_r : ((Fintype.card ι : ℤ) * ((w : ℤ) - (δ : ℤ)) : ℝ) <
            ((w : ℤ) ^ 2 : ℝ) := by
          exact_mod_cast hpos
        push_cast at hpos_r
        linarith
      have hΔ_eq :
          ((2 * δ : ℕ) : ℝ) - 2 * (w : ℝ) +
            (Fintype.card (ZMod 2) : ℝ) * (w : ℝ) ^ 2 /
              (((Fintype.card (ZMod 2) : ℝ) - 1) * n) =
            2 * ((w : ℝ) ^ 2 - n * ((w : ℝ) - (δ : ℝ))) / n := by
        rw [ZMod.card 2]
        push_cast
        have hn_ne : n ≠ 0 := hn_r_pos.ne'
        field_simp
        ring
      have hΔ_pos : 0 < ((2 * δ : ℕ) : ℝ) - 2 * (w : ℝ) +
          (Fintype.card (ZMod 2) : ℝ) * (w : ℝ) ^ 2 /
            (((Fintype.card (ZMod 2) : ℝ) - 1) * n) := by
        rw [hΔ_eq]
        positivity
      have hjb := TauCeti.restricted_johnson_bound hn_pos hα
        (C := F_code) (d := 2 * δ) (w := w)
        (fun x hx ↦ hw x (Set.mem_toFinset.mp hx))
        (fun x hx y hy hne ↦ hd x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hne)
        (by simpa [n] using hΔ_pos)
      have hmul_Δ : (#F_code : ℝ) * (2 * ((w : ℝ) ^ 2 - n * ((w : ℝ) - (δ : ℝ))) / n) ≤
          2 * (δ : ℝ) := by
        have hjb' : (#F_code : ℝ) ≤
            ((2 * δ : ℕ) : ℝ) / (2 * ((w : ℝ) ^ 2 - n * ((w : ℝ) - (δ : ℝ))) / n) := by
          dsimp [n] at hΔ_eq ⊢
          rw [← hΔ_eq]
          exact hjb
        have hdiv : 0 < 2 * ((w : ℝ) ^ 2 - n * ((w : ℝ) - (δ : ℝ))) / n := by positivity
        have h1 := (le_div_iff₀ hdiv).mp hjb'
        push_cast at h1
        linarith
      have hmul_r : (#F_code : ℝ) * ((w : ℝ) ^ 2 - n * ((w : ℝ) - (δ : ℝ))) ≤ n * (δ : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hmul_Δ (by positivity : (0 : ℝ) ≤ n / 2)
        have hL : (n / 2) * ((#F_code : ℝ) * (2 * ((w : ℝ) ^ 2 - n * ((w : ℝ) - (δ : ℝ))) / n)) =
            (#F_code : ℝ) * ((w : ℝ) ^ 2 - n * ((w : ℝ) - (δ : ℝ))) := by
          have hn_ne : n ≠ 0 := hn_r_pos.ne'
          field_simp
        have hR : (n / 2) * (2 * (δ : ℝ)) = n * (δ : ℝ) := by ring
        rw [hL, hR] at h2
        exact h2
      dsimp [n] at hmul_r
      rw [hcard, ← Int.cast_le (R := ℝ)]
      push_cast
      exact hmul_r

/-- **Restricted Johnson Bound I** (real floor form): if
`(n : ℝ) * ((w : ℝ) - (δ : ℝ)) < (w : ℝ) ^ 2`,
then `(maxConstantWeightCard n (2 * δ) w : ℤ) ≤ ⌊(n * δ : ℝ) / (w ^ 2 - n * (w - δ))⌋`. -/
theorem maxConstantWeightCard_le_floor_johnsonBoundI {n δ w : ℕ}
    (hden : (n : ℝ) * ((w : ℝ) - (δ : ℝ)) < (w : ℝ) ^ 2) :
    (maxConstantWeightCard n (2 * δ) w : ℤ) ≤
      ⌊((n : ℝ) * (δ : ℝ)) / ((w : ℝ) ^ 2 - (n : ℝ) * ((w : ℝ) - (δ : ℝ)))⌋ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hw_pos : 0 < w := by
      by_contra hw0
      have hwz : w = 0 := by omega
      simp [hwz] at hden
    obtain ⟨C, hw, _, hcard⟩ := exists_achieves_maxConstantWeightCard 0 (2 * δ) w
    have hC_empty : C = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hwt := hw x hx
      simp only [hammingNorm, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.card_empty] at hwt
      omega
    have hzero : maxConstantWeightCard 0 (2 * δ) w = 0 := by
      simpa [hC_empty] using hcard.symm
    simp [hzero]
  · have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hnum_r_pos : 0 < (w : ℝ) ^ 2 - (n : ℝ) * ((w : ℝ) - (δ : ℝ)) := by linarith
    have hΔ_eq :
        ((2 * δ : ℕ) : ℝ) - 2 * (w : ℝ) +
          (2 : ℝ) * (w : ℝ) ^ 2 / (((2 : ℝ) - 1) * (n : ℝ)) =
          2 * ((w : ℝ) ^ 2 - (n : ℝ) * ((w : ℝ) - (δ : ℝ))) / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_r_pos.ne'
      push_cast
      field_simp
      ring
    have hΔ_pos : 0 < ((2 * δ : ℕ) : ℝ) - 2 * (w : ℝ) +
        (2 : ℝ) * (w : ℝ) ^ 2 / (((2 : ℝ) - 1) * (n : ℝ)) := by
      rw [hΔ_eq]
      positivity
    have hjb := TauCeti.maxHammingConstWeightCodeCard_cast_le_restrictedJohnson
      (q := 2) (n := n) (d := 2 * δ) (w := w) hn_pos (by norm_num) (by simpa using hΔ_pos)
    have hrhs_eq :
        ((2 * δ : ℕ) : ℝ) /
          (((2 * δ : ℕ) : ℝ) - 2 * (w : ℝ) +
            (2 : ℝ) * (w : ℝ) ^ 2 / (((2 : ℝ) - 1) * (n : ℝ))) =
          ((n : ℝ) * (δ : ℝ)) / ((w : ℝ) ^ 2 - (n : ℝ) * ((w : ℝ) - (δ : ℝ))) := by
      rw [hΔ_eq]
      have hn_ne : (n : ℝ) ≠ 0 := hn_r_pos.ne'
      have hden_ne : (w : ℝ) ^ 2 - (n : ℝ) * ((w : ℝ) - (δ : ℝ)) ≠ 0 := hnum_r_pos.ne'
      push_cast
      field_simp
    rw [← maxConstantWeightCard_def] at hjb
    refine Int.le_floor.mpr ?_
    rw [Int.cast_natCast, ← hrhs_eq]
    simpa using hjb

/-- **Restricted Johnson Bound I** (integer division form): if
`(n : ℤ) * ((w : ℤ) - (δ : ℤ)) < (w : ℤ) ^ 2`,
then `A(n, 2δ, w) ≤ (n * δ) / (w^2 - n(w - δ))`. -/
theorem maxConstantWeightCard_le_johnsonBoundI {n δ w : ℕ}
    (hden : (n : ℤ) * ((w : ℤ) - (δ : ℤ)) < (w : ℤ) ^ 2) :
    (maxConstantWeightCard n (2 * δ) w : ℤ) ≤
      ((n : ℤ) * (δ : ℤ)) / ((w : ℤ) ^ 2 - (n : ℤ) * ((w : ℤ) - (δ : ℤ))) := by
  have hden_r : (n : ℝ) * ((w : ℝ) - (δ : ℝ)) < (w : ℝ) ^ 2 := by
    have h : ((n : ℤ) * ((w : ℤ) - (δ : ℤ)) : ℝ) < ((w : ℤ) ^ 2 : ℝ) := by exact_mod_cast hden
    push_cast at h
    exact h
  have hfloor := maxConstantWeightCard_le_floor_johnsonBoundI hden_r
  have hr := Int.le_floor.mp hfloor
  rw [Int.cast_natCast] at hr
  have hden_r_pos : 0 < (w : ℝ) ^ 2 - (n : ℝ) * ((w : ℝ) - (δ : ℝ)) := by linarith
  have hmul_r : (maxConstantWeightCard n (2 * δ) w : ℝ) *
      ((w : ℝ) ^ 2 - (n : ℝ) * ((w : ℝ) - (δ : ℝ))) ≤ (n : ℝ) * (δ : ℝ) :=
    (le_div_iff₀ hden_r_pos).mp hr
  have hmul_z : (maxConstantWeightCard n (2 * δ) w : ℤ) *
      ((w : ℤ) ^ 2 - (n : ℤ) * ((w : ℤ) - (δ : ℤ))) ≤ (n : ℤ) * (δ : ℤ) := by
    exact_mod_cast hmul_r
  exact Int.le_ediv_of_mul_le (by linarith) hmul_z

end JohnsonBoundI

/-! ### Classical Johnson Bound II One-Step Support-Shortening Recurrence -/

section JohnsonBoundII

/-- **Johnson Bound II support-shortening step**: for `1 ≤ w`,
`w * maxConstantWeightCard n d w ≤ n * maxConstantWeightCard (n - 1) d (w - 1)`. -/
theorem mul_maxConstantWeightCard_le_step {n d w : ℕ} (hw1 : 1 ≤ w) :
    w * maxConstantWeightCard n d w ≤ n * maxConstantWeightCard (n - 1) d (w - 1) := by
  classical
  obtain ⟨C, hcw, hcd, hcard⟩ := exists_achieves_maxConstantWeightCard n d w
  let F_code : Finset (Fin n → ZMod 2) := C.toFinset
  have hF_card : #F_code = maxConstantWeightCard n d w := by
    rw [← hcard, Set.ncard_eq_toFinset_card']
  have hrow_sum : (∑ i : Fin n, #(F_code.filter fun x ↦ x i ≠ 0)) = w * #F_code := by
    have h1 : (∑ i : Fin n, #(F_code.filter fun x ↦ x i ≠ 0)) =
        ∑ x ∈ F_code, hammingNorm x := by
      simp only [hammingNorm, Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, Finset.sum_congr rfl fun x hx ↦ hcw x (Set.mem_toFinset.mp hx),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hcol_ub : ∀ i : Fin n,
      #(F_code.filter fun x ↦ x i ≠ 0) ≤ maxConstantWeightCard (n - 1) d (w - 1) := by
    intro i
    let F_i : Finset (Fin n → ZMod 2) := F_code.filter fun x ↦ x i ≠ 0
    let punct (x : Fin n → ZMod 2) : { j : Fin n // j ≠ i } → ZMod 2 := fun j ↦ x j.1
    have hpunct_inj : Set.InjOn punct (F_i : Set (Fin n → ZMod 2)) := by
      intro x hx y hy heq
      have hxi : x i ≠ 0 := (Finset.mem_filter.mp hx).2
      have hyi : y i ≠ 0 := (Finset.mem_filter.mp hy).2
      funext j
      by_cases hji : j = i
      · subst hji
        rw [zmod_two_eq_one_of_ne_zero hxi, zmod_two_eq_one_of_ne_zero hyi]
      · exact congrFun heq ⟨j, hji⟩
    let C_i : Set ({ j : Fin n // j ≠ i } → ZMod 2) :=
      ((F_i.image punct : Finset ({ j : Fin n // j ≠ i } → ZMod 2)) :
        Set ({ j : Fin n // j ≠ i } → ZMod 2))
    have hpunct_wt : IsConstantWeightCode (w - 1) C_i := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxF, rfl⟩
      rcases Finset.mem_filter.mp hxF with ⟨hxC_fin, hxi⟩
      have hx_wt := hcw x (Set.mem_toFinset.mp hxC_fin)
      simp only [hammingNorm, punct] at hx_wt ⊢
      have hins : (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0) =
          insert i ((Finset.univ.filter fun j : { k : Fin n // k ≠ i } ↦ x j.1 ≠ 0).map
            ⟨Subtype.val, Subtype.val_injective⟩) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hxi]
        · simp [hji]
      rw [congrArg Finset.card hins, Finset.card_insert_of_notMem (by simp),
        Finset.card_map] at hx_wt
      omega
    have hpunct_dist : IsMinHammingDistCode d C_i := by
      intro y₁ hy₁ y₂ hy₂ hne
      rcases Finset.mem_image.mp hy₁ with ⟨x, hxF, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨y, hyF, rfl⟩
      rcases Finset.mem_filter.mp hxF with ⟨hxC_fin, hxi⟩
      rcases Finset.mem_filter.mp hyF with ⟨hyC_fin, hyi⟩
      have hxy : x ≠ y := fun h ↦ hne (congrArg punct h)
      have hd_xy := hcd x (Set.mem_toFinset.mp hxC_fin) y (Set.mem_toFinset.mp hyC_fin) hxy
      refine hd_xy.trans_eq ?_
      simp only [hammingDist, punct]
      have hsame_i : x i = y i := by
        rw [zmod_two_eq_one_of_ne_zero hxi, zmod_two_eq_one_of_ne_zero hyi]
      have heq_f : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j) =
          (Finset.univ.filter fun j : { k : Fin n // k ≠ i } ↦ x j.1 ≠ y j.1).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hsame_i]
        · simp [hji]
      rw [congrArg Finset.card heq_f, Finset.card_map]
    have hcard_Fi : #F_i = C_i.ncard := by
      rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hpunct_inj]
    change #F_i ≤ _
    rw [hcard_Fi]
    exact ncard_le_maxConstantWeightCard (by simp [Fintype.card_subtype_compl])
      hpunct_wt hpunct_dist
  rw [← hF_card, ← hrow_sum]
  exact (Finset.sum_le_sum fun i _ ↦ hcol_ub i).trans (by simp)

/-- Real-floor form of the classical Johnson Bound II one-step recurrence for `1 ≤ w`. -/
theorem maxConstantWeightCard_le_floor_johnsonBoundII_step {n d w : ℕ} (hw1 : 1 ≤ w) :
    (maxConstantWeightCard n d w : ℤ) ≤
      ⌊((n : ℝ) / (w : ℝ)) * (maxConstantWeightCard (n - 1) d (w - 1) : ℝ)⌋ := by
  have hmul := mul_maxConstantWeightCard_le_step (n := n) (d := d) hw1
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  refine Int.le_floor.mpr ?_
  rw [Int.cast_natCast, div_mul_eq_mul_div, le_div_iff₀ hw_pos]
  have hr : (w : ℝ) * (maxConstantWeightCard n d w : ℝ) ≤
      (n : ℝ) * (maxConstantWeightCard (n - 1) d (w - 1) : ℝ) := by exact_mod_cast hmul
  linarith

/-- Concrete evaluation witness: `maxConstantWeightCard 3 2 2 = 3`. -/
theorem maxConstantWeightCard_three_two_two :
    maxConstantWeightCard 3 2 2 = 3 := by
  apply le_antisymm
  · have hj := maxConstantWeightCard_le_johnsonBoundI (n := 3) (δ := 1) (w := 2) (by norm_num)
    norm_num at hj
    omega
  · let c₀ : Fin 3 → ZMod 2 := ![1, 1, 0]
    let c₁ : Fin 3 → ZMod 2 := ![1, 0, 1]
    let c₂ : Fin 3 → ZMod 2 := ![0, 1, 1]
    let C : Set (Fin 3 → ZMod 2) := {c₀, c₁, c₂}
    have h01 : c₀ ≠ c₁ := fun h ↦ by have := congrFun h 1; simp [c₀, c₁] at this
    have h02 : c₀ ≠ c₂ := fun h ↦ by have := congrFun h 0; simp [c₀, c₂] at this
    have h12 : c₁ ≠ c₂ := fun h ↦ by have := congrFun h 0; simp [c₁, c₂] at this
    have hcard : C.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h01, h02]),
        Set.ncard_pair h12]
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
      ext i
      fin_cases i <;> simp
    have hw : IsConstantWeightCode 2 C := by
      rintro x (rfl | rfl | rfl) <;>
        · simp only [hammingNorm, Finset.card_filter, huniv]
          norm_num [c₀, c₁, c₂]
    have hd : IsMinHammingDistCode 2 C := by
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
      · exact absurd rfl hne
      · simp only [hammingDist, Finset.card_filter, huniv]; norm_num [c₀, c₁]
      · simp only [hammingDist, Finset.card_filter, huniv]; norm_num [c₀, c₂]
      · simp only [hammingDist, Finset.card_filter, huniv]; norm_num [c₁, c₀]
      · exact absurd rfl hne
      · simp only [hammingDist, Finset.card_filter, huniv]; norm_num [c₁, c₂]
      · simp only [hammingDist, Finset.card_filter, huniv]; norm_num [c₂, c₀]
      · simp only [hammingDist, Finset.card_filter, huniv]; norm_num [c₂, c₁]
      · exact absurd rfl hne
    exact hcard.symm.trans_le (ncard_le_maxConstantWeightCard (Fintype.card_fin 3) hw hd)

end JohnsonBoundII

end PaperLib.InformationTheory

end
