module

public import PaperLib.Algebra.OreExtension.SkewFreeExtension.Basic
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Degree
public import PaperLib.RingTheory.Groebner.WordOrder
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import PaperLib.RingTheory.FilteredAlgebra.Basic.Lifting

/-!
# Word-Length Filtrations, Associated Graded Algebras, and Prime/Semiprime Lifting

Building on `PaperLib.Algebra.OreExtension.SkewFreeExtension.Basic`,
`PaperLib.RingTheory.FilteredAlgebra.Basic.Degree`,
`PaperLib.RingTheory.Groebner.WordOrder`, and
`PaperLib.RingTheory.TwoSidedIdeal.Prime`, this module develops the filtration, monomial-order,
associated-graded, and noncommutative prime/semiprime lifting theory of skew free ring extensions:

1. **Word-length filtration and degree**: `PaperLib.SkewFreeExtension.step σ δ : ℕ → Submodule ℤ _`,
   `SetLike.GradedMonoid`, `IsRingFiltration`, `Algebra.Filtration.IsExhaustive`, and
   `PaperLib.SkewFreeExtension.degree σ δ` with `degree_zero`, `degree_one`, `degree_add_le`,
   `degree_sub_le`, `degree_mul_le`, `degree_eq_coe_iff`, `degree_le_coe_iff`, and
   `degree_monomial`.
2. **Lower word-order calculus**:
   `PaperLib.SkewFreeExtension.orderOpt : PaperLib.SkewFreeExtension σ δ → WithTop ℕ` (`⊤` at `0`,
   else `sInf` of support word lengths), proving `orderOpt_mul_X_ge` and `orderOpt_mul_monomial_ge`.
3. **Two-sided degree-lexicographic order, `ltStep`, and `leadingMonomial`**: right-multiplication
   strict monotonicity of `FreeMonoid.degLexLinearOrder`, strict-predecessor submodules
   `PaperLib.SkewFreeExtension.ltStep σ δ w`, right `R`-closure `mul_scalar_mem_ltStep`, left
   word-shift `lift_X_mul_mem_ltStep`, and `PaperLib.SkewFreeExtension.leadingMonomial` /
   `leadingCoeff`.
4. **Associated graded isomorphism**: canonical ring isomorphism
   `PaperLib.SkewFreeExtension.associatedGradedEquiv :`
   `AssociatedGraded (step σ δ) ≃+* PaperLib.SkewFreeExtension σ 0` over any unital ring `R`.
5. **Filtered-to-graded prime and semiprime ring lifting**: general theorems
   `PaperLib.Algebra.Filtration.isPrimeRing_of_associatedGraded` and
   `PaperLib.Algebra.Filtration.isSemiprimeRing_of_associatedGraded` for exhaustive
   `ℕ`-filtrations, with direct specialization to `PaperLib.SkewFreeExtension σ δ` from
   `PaperLib.SkewFreeExtension σ 0`.

## Main definitions

- `PaperLib.SkewFreeExtension.step`, `PaperLib.SkewFreeExtension.instGradedMonoidStep`,
  `PaperLib.SkewFreeExtension.instIsRingFiltrationStep`,
  `PaperLib.SkewFreeExtension.instIsExhaustiveStep`, `PaperLib.SkewFreeExtension.degree`.
- `PaperLib.SkewFreeExtension.orderOpt`, `PaperLib.SkewFreeExtension.ltStep`,
  `PaperLib.SkewFreeExtension.leadingMonomial`, `PaperLib.SkewFreeExtension.leadingCoeff`.
- `PaperLib.SkewFreeExtension.associatedGradedEquiv`.

## Main results

- `PaperLib.SkewFreeExtension.degree_monomial`, `PaperLib.SkewFreeExtension.orderOpt_eq_coe_sInf`,
  `PaperLib.SkewFreeExtension.orderOpt_mul_X_ge`,
  `PaperLib.SkewFreeExtension.orderOpt_mul_monomial_ge`.
- `PaperLib.FreeMonoid.mul_lt_mul_right_degLexLinearOrder`,
  `PaperLib.FreeMonoid.mulRightStrictMono_degLexLinearOrder`,
  `PaperLib.SkewFreeExtension.mul_scalar_mem_ltStep`,
  `PaperLib.SkewFreeExtension.lift_X_mul_mem_ltStep`.
- `PaperLib.Algebra.Filtration.isPrimeRing_of_associatedGraded`,
  `PaperLib.Algebra.Filtration.isSemiprimeRing_of_associatedGraded`,
  `PaperLib.SkewFreeExtension.isPrimeRing_of_zero`,
  `PaperLib.SkewFreeExtension.isSemiprimeRing_of_zero`,
  `PaperLib.SkewFreeExtension.noZeroDivisors_of_zero`,
  `PaperLib.SkewFreeExtension.isDomain_of_zero`.

## References

- K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings*,
  Cambridge University Press, 2004, doi:10.1017/cbo9780511841699.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, GSM 30, American
  Mathematical Society, 2001, doi:10.1090/gsm/030.
- C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, LNM 1836, Springer, 2004,
  doi:10.1007/b94904.
-/

public section

open scoped DirectSum

universe u

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

/-! ### 1. Right-multiplication monotonicity of `FreeMonoid.degLexLinearOrder` -/

namespace FreeMonoid

open _root_.FreeMonoid

section DegLexRightMono

variable {α : Type*} [LinearOrder α]

attribute [local instance] degLexLinearOrder

private lemma list_lex_append_right_of_length_eq {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length) (hlex : List.Lex (· < ·) l₁ l₂) (l₃ : List α) :
    List.Lex (· < ·) (l₁ ++ l₃) (l₂ ++ l₃) := by
  induction hlex with
  | nil => simp at hlen
  | rel hab => exact List.Lex.rel hab
  | cons _ ih =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    exact List.Lex.cons (ih hlen)

/-- Under `FreeMonoid.degLexLinearOrder α`, right multiplication strictly preserves `<`:
`a < b → a * c < b * c` for all `a, b, c : FreeMonoid α`. -/
theorem mul_lt_mul_right_degLexLinearOrder {a b : FreeMonoid α} (c : FreeMonoid α)
    (hab : a < b) : a * c < b * c := by
  rw [degLexLinearOrder_lt_iff] at hab ⊢
  rcases Prod.Lex.lt_iff.mp hab with hlen | ⟨hlen, hlex⟩
  · apply Prod.Lex.left
    simp only [toDegLexPair_eq, ofLex_toLex, toList_mul, List.length_append] at hlen ⊢
    omega
  · refine (Prod.Lex.lt_iff (x := toDegLexPair (a * c)) (y := toDegLexPair (b * c))).mpr
      (Or.inr ⟨?_, ?_⟩)
    · simp only [toDegLexPair_eq, ofLex_toLex, toList_mul, List.length_append] at hlen ⊢
      omega
    · simp only [toDegLexPair_eq, ofLex_toLex] at hlen hlex
      simp only [toDegLexPair_eq, ofLex_toLex, toList_mul]
      exact list_lex_append_right_of_length_eq hlen hlex c.toList

/-- `MulRightStrictMono (FreeMonoid α)` instance for `FreeMonoid.degLexLinearOrder α`. -/
theorem mulRightStrictMono_degLexLinearOrder : MulRightStrictMono (FreeMonoid α) :=
  ⟨fun c _ _ hab ↦ mul_lt_mul_right_degLexLinearOrder c hab⟩

end DegLexRightMono

end FreeMonoid

/-! ### 2. Word-length filtration and degree on `SkewFreeExtension σ δ` -/

namespace SkewFreeExtension

section LengthFiltration

variable {R : Type u} [Ring R] {n : ℕ} (σ : R →+* Matrix (Fin n) (Fin n) R)
  (δ : MatrixRightSigmaDerivation σ)

/-- Degree-`m` word-length filtration step `F_m` on `SkewFreeExtension σ δ` consisting of elements
whose nonzero right coefficients occur only on words of length at most `m`. -/
noncomputable def step (m : ℕ) : Submodule ℤ (SkewFreeExtension σ δ) where
  carrier := {s | ∀ w ∈ (rightCoeff σ δ s).support, w.toList.length ≤ m}
  zero_mem' := by simp
  add_mem' {a b} ha hb w hw := by
    rw [map_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwa | hwb
    · exact ha w hwa
    · exact hb w hwb
  smul_mem' z {a} ha w hw := by
    rw [map_zsmul] at hw
    exact ha w (Finsupp.support_smul hw)

/-- Definitional characterization of `SkewFreeExtension.step`. -/
theorem step_def (m : ℕ) :
    (step σ δ m : Set (SkewFreeExtension σ δ)) =
      {s | ∀ w ∈ (rightCoeff σ δ s).support, w.toList.length ≤ m} := by
  rfl

/-- Membership characterization for `SkewFreeExtension.step σ δ m`. -/
@[grind =]
theorem mem_step_iff {m : ℕ} {s : SkewFreeExtension σ δ} :
    s ∈ step σ δ m ↔ ∀ w ∈ (rightCoeff σ δ s).support, w.toList.length ≤ m :=
  Iff.rfl

/-- Any monomial `monomial σ δ w r` with `w.toList.length ≤ m` belongs to `step σ δ m`. -/
theorem monomial_mem_step_of_length_le {w : FreeMonoid (Fin n)} {m : ℕ}
    (hw : w.toList.length ≤ m) (r : R) : monomial σ δ w r ∈ step σ δ m := by
  rw [mem_step_iff, rightCoeff_monomial]
  intro u hu
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
  exact hw

/-- Scalars `scalar σ δ r` belong to filtration step `0`. -/
theorem scalar_mem_step_zero (r : R) : scalar σ δ r ∈ step σ δ 0 := by
  rw [← monomial_one_left]
  exact monomial_mem_step_of_length_le σ δ (by simp) r

/-- Generators `X σ δ j` belong to filtration step `1`. -/
theorem X_mem_step_one (j : Fin n) : X σ δ j ∈ step σ δ 1 := by
  have h : X σ δ j = monomial σ δ (FreeMonoid.of j) 1 := by simp
  rw [h]
  exact monomial_mem_step_of_length_le σ δ (by simp) 1

/-- Every word `FreeMonoid.lift (X σ δ) w` belongs to `step σ δ w.toList.length`. -/
theorem lift_X_mem_step (w : FreeMonoid (Fin n)) :
    FreeMonoid.lift (X σ δ) w ∈ step σ δ w.toList.length := by
  rw [← monomial_one_right]
  exact monomial_mem_step_of_length_le σ δ le_rfl 1

/-- Monotonicity of `step σ δ`. -/
theorem step_mono : Monotone (step σ δ) :=
  fun _ _ hmn _ hs w hw ↦ (hs w hw).trans hmn

/-- Left multiplication by `FreeMonoid.lift (X σ δ) u` maps `step σ δ m` into
`step σ δ (u.toList.length + m)`. -/
theorem lift_X_mul_mem_step (u : FreeMonoid (Fin n)) {m : ℕ} {s : SkewFreeExtension σ δ}
    (hs : s ∈ step σ δ m) :
    FreeMonoid.lift (X σ δ) u * s ∈ step σ δ (u.toList.length + m) := by
  rw [← sum_rightCoeff σ δ s, Finsupp.sum, Finset.mul_sum]
  refine Submodule.sum_mem (step σ δ (u.toList.length + m)) fun w hw ↦ ?_
  rw [lift_X_mul_monomial]
  refine monomial_mem_step_of_length_le σ δ ?_ _
  simp only [FreeMonoid.toList_mul, List.length_append]
  exact Nat.add_le_add_left (hs w hw) _

/-- Right multiplication by `scalar σ δ r` preserves every step `step σ δ m`. -/
theorem mul_scalar_mem_step {m : ℕ} {s : SkewFreeExtension σ δ} (hs : s ∈ step σ δ m) (r : R) :
    s * scalar σ δ r ∈ step σ δ m := by
  rw [mem_step_iff]
  intro w hw
  have hne : rightCoeff σ δ s w ≠ 0 := by
    intro h0
    have hmul : rightCoeff σ δ (s * scalar σ δ r) w = 0 := by
      rw [rightCoeff_mul_scalar, h0, zero_mul]
    exact Finsupp.mem_support_iff.mp hw hmul
  exact hs w (Finsupp.mem_support_iff.mpr hne)

/-- Pushing a scalar `scalar σ δ r` past a word `FreeMonoid.lift (X σ δ) w` lands in
`step σ δ w.toList.length`. -/
theorem scalar_mul_lift_X_mem_step (r : R) (w : FreeMonoid (Fin n)) :
    scalar σ δ r * FreeMonoid.lift (X σ δ) w ∈ step σ δ w.toList.length := by
  induction w using FreeMonoid.inductionOn' generalizing r with
  | one =>
    rw [map_one, mul_one]
    exact scalar_mem_step_zero σ δ r
  | of_mul j w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ← mul_assoc, scalar_mul_X, add_mul, Finset.sum_mul]
    have hlen : (FreeMonoid.of j * w).toList.length = 1 + w.toList.length := by
      simp [FreeMonoid.toList_mul, Nat.add_comm]
    rw [hlen]
    refine (step σ δ (1 + w.toList.length)).add_mem
      (Submodule.sum_mem (step σ δ (1 + w.toList.length)) fun i _ ↦ ?_)
      (step_mono σ δ (Nat.le_add_left _ 1) (ih (δ r j)))
    rw [mul_assoc, ← FreeMonoid.lift_eval_of (X σ δ) i]
    have hstep := lift_X_mul_mem_step σ δ (FreeMonoid.of i) (ih (σ r i j))
    have hlen' : (FreeMonoid.of i).toList.length + w.toList.length = 1 + w.toList.length := by
      simp
    rwa [hlen'] at hstep

/-- `SetLike.GradedOne` instance for `step σ δ`. -/
instance instGradedOneStep {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} : SetLike.GradedOne (step σ δ) where
  one_mem := by
    rw [← map_one (scalar σ δ)]
    exact scalar_mem_step_zero σ δ 1

/-- `SetLike.GradedMul` instance for `step σ δ`. -/
instance instGradedMulStep {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} : SetLike.GradedMul (step σ δ) where
  mul_mem {i j a b} ha hb := by
    rw [← sum_rightCoeff σ δ a, Finsupp.sum, Finset.sum_mul]
    refine Submodule.sum_mem (step σ δ (i + j)) fun w₁ hw₁ ↦ ?_
    rw [← sum_rightCoeff σ δ b, Finsupp.sum, Finset.mul_sum]
    refine Submodule.sum_mem (step σ δ (i + j)) fun w₂ hw₂ ↦ ?_
    have hmid : monomial σ δ w₁ (rightCoeff σ δ a w₁) * monomial σ δ w₂ (rightCoeff σ δ b w₂) =
        (FreeMonoid.lift (X σ δ) w₁ *
          (scalar σ δ (rightCoeff σ δ a w₁) * FreeMonoid.lift (X σ δ) w₂)) *
            scalar σ δ (rightCoeff σ δ b w₂) := by
      simp [monomial_def, mul_assoc]
    rw [hmid]
    refine step_mono σ δ (Nat.add_le_add (ha w₁ hw₁) (hb w₂ hw₂)) ?_
    exact mul_scalar_mem_step σ δ
      (lift_X_mul_mem_step σ δ w₁ (scalar_mul_lift_X_mem_step σ δ _ w₂)) _

/-- `SetLike.GradedMonoid` instance for `step σ δ`. -/
instance instGradedMonoidStep {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} : SetLike.GradedMonoid (step σ δ) where

/-- `step σ δ` is an increasing `ℤ`-algebra ring filtration on `SkewFreeExtension σ δ`. -/
instance instIsRingFiltrationStep {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} :
    IsRingFiltration (step σ δ) (Algebra.Filtration.prev (step σ δ)) :=
  Algebra.Filtration.isRingFiltration (step_mono σ δ)

/-- `step σ δ` is exhaustive on `SkewFreeExtension σ δ`. -/
instance instIsExhaustiveStep {σ : R →+* Matrix (Fin n) (Fin n) R}
    {δ : MatrixRightSigmaDerivation σ} : Algebra.Filtration.IsExhaustive (step σ δ) :=
  (Algebra.Filtration.isExhaustive_iff_forall_exists_mem (step_mono σ δ)).mpr fun s ↦
    ⟨(rightCoeff σ δ s).support.sup fun w ↦ w.toList.length,
      fun _ hw ↦ Finset.le_sup (f := fun v : FreeMonoid (Fin n) ↦ v.toList.length) hw⟩

/-- `WithBot ℕ`-valued filtration degree `deg(s)` on `SkewFreeExtension σ δ` induced by `step σ δ`.
-/
noncomputable def degree : SkewFreeExtension σ δ → WithBot ℕ :=
  Algebra.Filtration.degree (step σ δ)

/-- Definitional unfolding of `SkewFreeExtension.degree`. -/
theorem degree_def :
    degree σ δ = Algebra.Filtration.degree (step σ δ) := by
  rfl

/-- `degree σ δ 0 = ⊥`. -/
@[simp, grind =]
theorem degree_zero : degree σ δ 0 = ⊥ :=
  Algebra.Filtration.degree_zero (step σ δ)

/-- `degree σ δ s = ⊥` iff `s = 0`. -/
@[simp, grind =]
theorem degree_eq_bot_iff {s : SkewFreeExtension σ δ} : degree σ δ s = ⊥ ↔ s = 0 :=
  Algebra.Filtration.degree_eq_bot_iff (step σ δ)

/-- Over any nontrivial ring `R`, `degree σ δ 1 = 0`. -/
@[simp]
theorem degree_one [Nontrivial R] : degree σ δ 1 = 0 :=
  Algebra.Filtration.degree_one (step σ δ)

/-- `degree σ δ (-s) = degree σ δ s`. -/
@[simp]
theorem degree_neg (s : SkewFreeExtension σ δ) : degree σ δ (-s) = degree σ δ s :=
  Algebra.Filtration.degree_neg (step σ δ) s

/-- Ultrametric inequality `degree σ δ (a + b) ≤ max (degree σ δ a) (degree σ δ b)`. -/
theorem degree_add_le (a b : SkewFreeExtension σ δ) :
    degree σ δ (a + b) ≤ max (degree σ δ a) (degree σ δ b) :=
  Algebra.Filtration.degree_add_le (step σ δ) a b

/-- Subtraction bound `degree σ δ (a - b) ≤ max (degree σ δ a) (degree σ δ b)`. -/
theorem degree_sub_le (a b : SkewFreeExtension σ δ) :
    degree σ δ (a - b) ≤ max (degree σ δ a) (degree σ δ b) := by
  rw [sub_eq_add_neg, ← degree_neg σ δ b]
  exact degree_add_le σ δ a (-b)

/-- Multiplicative subadditivity `degree σ δ (a * b) ≤ degree σ δ a + degree σ δ b`. -/
theorem degree_mul_le (a b : SkewFreeExtension σ δ) :
    degree σ δ (a * b) ≤ degree σ δ a + degree σ δ b :=
  Algebra.Filtration.degree_mul_le (step σ δ) a b

/-- `degree σ δ s = ↑m` iff `s ∈ step σ δ m` and `s ∉ prev (step σ δ) m`. -/
theorem degree_eq_coe_iff {s : SkewFreeExtension σ δ} {m : ℕ} :
    degree σ δ s = (m : WithBot ℕ) ↔
      s ∈ step σ δ m ∧ s ∉ Algebra.Filtration.prev (step σ δ) m :=
  Algebra.Filtration.degree_eq_coe_iff (step σ δ)

/-- `degree σ δ s ≤ ↑m` iff `s ∈ step σ δ m`. -/
@[simp, grind =]
theorem degree_le_coe_iff {s : SkewFreeExtension σ δ} {m : ℕ} :
    degree σ δ s ≤ (m : WithBot ℕ) ↔ s ∈ step σ δ m :=
  Algebra.Filtration.degree_le_coe_iff (step σ δ)

/-- For `r ≠ 0`, `degree σ δ (monomial σ δ w r) = w.toList.length`. -/
@[simp, grind =]
theorem degree_monomial (w : FreeMonoid (Fin n)) {r : R} (hr : r ≠ 0) :
    degree σ δ (monomial σ δ w r) = w.toList.length := by
  rw [degree_eq_coe_iff]
  refine ⟨monomial_mem_step_of_length_le σ δ le_rfl r, ?_⟩
  cases hm : w.toList.length with
  | zero =>
    rw [Algebra.Filtration.prev_zero, Submodule.mem_bot, monomial_eq_zero_iff]
    exact hr
  | succ k =>
    rw [Algebra.Filtration.prev_succ, mem_step_iff, rightCoeff_monomial]
    intro hle
    have hmem : w ∈ (Finsupp.single w r).support := Finsupp.mem_support_iff.mpr (by simp [hr])
    have hwle := hle w hmem
    omega

/-- Over any nontrivial ring `R`, `degree σ δ (FreeMonoid.lift (X σ δ) w) = w.toList.length`. -/
@[simp]
theorem degree_lift_X [Nontrivial R] (w : FreeMonoid (Fin n)) :
    degree σ δ (FreeMonoid.lift (X σ δ) w) = w.toList.length := by
  rw [← monomial_one_right]
  exact degree_monomial σ δ w one_ne_zero

/-- Over any nontrivial ring `R`, `degree σ δ (X σ δ j) = 1`. -/
@[simp]
theorem degree_X [Nontrivial R] (j : Fin n) : degree σ δ (X σ δ j) = 1 := by
  simpa using degree_lift_X σ δ (FreeMonoid.of j)

end LengthFiltration

/-! ### 3. Lower word-order function `orderOpt` -/

section LowerOrder

variable {R : Type u} [Ring R] {n : ℕ} {σ : R →+* Matrix (Fin n) (Fin n) R}
  {δ : MatrixRightSigmaDerivation σ}

/-- Extended lower word-order `ord(s) ∈ WithTop ℕ` of `s : SkewFreeExtension σ δ`, equal to `⊤` at
`0` and to the minimum length of words in `(rightCoeff σ δ s).support` for `s ≠ 0`. -/
noncomputable def orderOpt (s : SkewFreeExtension σ δ) : WithTop ℕ :=
  (rightCoeff σ δ s).support.inf fun w ↦ (w.toList.length : WithTop ℕ)

/-- Definitional unfolding of `SkewFreeExtension.orderOpt`. -/
theorem orderOpt_def (s : SkewFreeExtension σ δ) :
    orderOpt s = (rightCoeff σ δ s).support.inf fun w ↦ (w.toList.length : WithTop ℕ) := by
  rfl

/-- `orderOpt 0 = ⊤`. -/
@[simp, grind =]
theorem orderOpt_zero : orderOpt (0 : SkewFreeExtension σ δ) = ⊤ := by
  simp [orderOpt_def]

/-- `orderOpt s = ⊤` iff `s = 0`. -/
@[simp, grind =]
theorem orderOpt_eq_top_iff {s : SkewFreeExtension σ δ} : orderOpt s = ⊤ ↔ s = 0 := by
  rw [orderOpt_def, Finset.inf_eq_top_iff]
  refine ⟨fun h ↦ ?_, fun hs ↦ by subst hs; simp⟩
  by_contra hs
  obtain ⟨w, hw⟩ := (rightCoeff_support_nonempty_iff σ δ).mpr hs
  exact WithTop.coe_ne_top (h w hw)

/-- For `s ≠ 0`, `orderOpt s` coincides with `sInf` of word lengths across
`(rightCoeff σ δ s).support`. -/
theorem orderOpt_eq_coe_sInf {s : SkewFreeExtension σ δ} (hs : s ≠ 0) :
    orderOpt s =
      ((sInf ((fun w : FreeMonoid (Fin n) ↦ w.toList.length) ''
        ((rightCoeff σ δ s).support : Set (FreeMonoid (Fin n)))) : ℕ) : WithTop ℕ) := by
  let L : Set ℕ := (fun w : FreeMonoid (Fin n) ↦ w.toList.length) ''
    ((rightCoeff σ δ s).support : Set (FreeMonoid (Fin n)))
  obtain ⟨w₀, hw₀⟩ := (rightCoeff_support_nonempty_iff σ δ).mpr hs
  have hLne : L.Nonempty := ⟨w₀.toList.length, w₀, hw₀, rfl⟩
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := Nat.sInf_mem hLne
  rw [orderOpt_def]
  refine le_antisymm ?_ (Finset.le_inf fun w hw ↦ ?_)
  · rw [← hw₁_eq]
    exact Finset.inf_le hw₁
  · exact WithTop.coe_le_coe.mpr (Nat.sInf_le ⟨w, hw, rfl⟩)

/-- `k ≤ orderOpt s` iff every word in `(rightCoeff σ δ s).support` has coerced length at least `k`.
-/
theorem le_orderOpt_iff {k : WithTop ℕ} {s : SkewFreeExtension σ δ} :
    k ≤ orderOpt s ↔ ∀ w ∈ (rightCoeff σ δ s).support, k ≤ (w.toList.length : WithTop ℕ) :=
  Finset.le_inf_iff

/-- Ultrametric lower bound `min (orderOpt a) (orderOpt b) ≤ orderOpt (a + b)`. -/
theorem orderOpt_add_ge (a b : SkewFreeExtension σ δ) :
    min (orderOpt a) (orderOpt b) ≤ orderOpt (a + b) := by
  rw [le_orderOpt_iff]
  intro w hw
  rw [map_add] at hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwa | hwb
  · exact le_trans (min_le_left _ _) (le_orderOpt_iff.mp le_rfl w hwa)
  · exact le_trans (min_le_right _ _) (le_orderOpt_iff.mp le_rfl w hwb)

/-- Right multiplication by `scalar σ δ r` never decreases `orderOpt`. -/
theorem orderOpt_mul_scalar_ge (s : SkewFreeExtension σ δ) (r : R) :
    orderOpt s ≤ orderOpt (s * scalar σ δ r) := by
  rw [le_orderOpt_iff]
  intro w hw
  have hne : rightCoeff σ δ s w ≠ 0 := fun h0 ↦
    Finsupp.mem_support_iff.mp hw (by rw [rightCoeff_mul_scalar, h0, zero_mul])
  exact le_orderOpt_iff.mp le_rfl w (Finsupp.mem_support_iff.mpr hne)

private lemma le_orderOpt_finset_sum {ι : Type*} (S : Finset ι) (f : ι → SkewFreeExtension σ δ)
    (k : WithTop ℕ) (h : ∀ i ∈ S, k ≤ orderOpt (f i)) :
    k ≤ orderOpt (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [le_top]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))) (orderOpt_add_ge _ _)

/-- Right multiplication by a generator `X σ δ j` never decreases `orderOpt`:
`orderOpt s ≤ orderOpt (s * X σ δ j)`. -/
theorem orderOpt_mul_X_ge (s : SkewFreeExtension σ δ) (j : Fin n) :
    orderOpt s ≤ orderOpt (s * X σ δ j) := by
  conv_rhs => rw [← sum_rightCoeff σ δ s, Finsupp.sum, Finset.sum_mul]
  refine le_orderOpt_finset_sum (rightCoeff σ δ s).support _ (orderOpt s) fun u hu ↦ ?_
  have hu_ge : orderOpt s ≤ (u.toList.length : WithTop ℕ) := le_orderOpt_iff.mp le_rfl u hu
  rw [monomial_def, mul_assoc, scalar_mul_X, mul_add, Finset.mul_sum]
  have hsum : orderOpt s ≤ orderOpt
      (∑ i : Fin n, FreeMonoid.lift (X σ δ) u *
        (X σ δ i * scalar σ δ (σ (rightCoeff σ δ s u) i j))) := by
    refine le_orderOpt_finset_sum Finset.univ _ (orderOpt s) fun i _ ↦ ?_
    rw [← mul_assoc, ← FreeMonoid.lift_eval_of (X σ δ) i, ← map_mul, ← monomial_def,
      le_orderOpt_iff]
    intro v hv
    rw [rightCoeff_monomial] at hv
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]
    refine le_trans hu_ge (WithTop.coe_le_coe.mpr ?_)
    simp [FreeMonoid.toList_mul]
  have hder : orderOpt s ≤
      orderOpt (FreeMonoid.lift (X σ δ) u * scalar σ δ (δ (rightCoeff σ δ s u) j)) := by
    rw [← monomial_def, le_orderOpt_iff]
    intro v hv
    rw [rightCoeff_monomial] at hv
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]
    exact hu_ge
  exact le_trans (le_min hsum hder) (orderOpt_add_ge _ _)

/-- Right multiplication by any word `FreeMonoid.lift (X σ δ) w` never decreases `orderOpt`:
`orderOpt s ≤ orderOpt (s * FreeMonoid.lift (X σ δ) w)`. -/
theorem orderOpt_mul_monomial_ge (s : SkewFreeExtension σ δ) (w : FreeMonoid (Fin n)) :
    orderOpt s ≤ orderOpt (s * FreeMonoid.lift (X σ δ) w) := by
  induction w using FreeMonoid.inductionOn' generalizing s with
  | one => simp
  | of_mul j w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ← mul_assoc]
    exact le_trans (orderOpt_mul_X_ge s j) (ih (s * X σ δ j))

/-- Right multiplication by `monomial σ δ w r` never decreases `orderOpt`. -/
theorem orderOpt_mul_monomial_scalar_ge (s : SkewFreeExtension σ δ) (w : FreeMonoid (Fin n))
    (r : R) : orderOpt s ≤ orderOpt (s * monomial σ δ w r) := by
  rw [monomial_def, ← mul_assoc]
  exact le_trans (orderOpt_mul_monomial_ge s w) (orderOpt_mul_scalar_ge _ r)

end LowerOrder

/-! ### 4. Degree-lexicographic strict steps `ltStep` and `leadingMonomial` -/

section DegLexFiltration

variable {R : Type u} [Ring R] {n : ℕ} (σ : R →+* Matrix (Fin n) (Fin n) R)
  (δ : MatrixRightSigmaDerivation σ)

attribute [local instance] FreeMonoid.degLexLinearOrder

/-- Strict degree-lexicographic predecessor submodule `F_{< w}` on `SkewFreeExtension σ δ`
consisting of elements supported strictly below `w` in `FreeMonoid.degLexLinearOrder (Fin n)`. -/
noncomputable def ltStep (w : FreeMonoid (Fin n)) : Submodule ℤ (SkewFreeExtension σ δ) where
  carrier := {s | ∀ u ∈ (rightCoeff σ δ s).support, u < w}
  zero_mem' := by simp
  add_mem' {a b} ha hb u hu := by
    rw [map_add] at hu
    rcases Finset.mem_union.mp (Finsupp.support_add hu) with hua | hub
    · exact ha u hua
    · exact hb u hub
  smul_mem' z {a} ha u hu := by
    rw [map_zsmul] at hu
    exact ha u (Finsupp.support_smul hu)

/-- Definitional characterization of `SkewFreeExtension.ltStep`. -/
theorem ltStep_def (w : FreeMonoid (Fin n)) :
    (ltStep σ δ w : Set (SkewFreeExtension σ δ)) =
      {s | ∀ u ∈ (rightCoeff σ δ s).support, u < w} := by
  rfl

/-- Membership characterization for `SkewFreeExtension.ltStep σ δ w`. -/
@[grind =]
theorem mem_ltStep_iff {w : FreeMonoid (Fin n)} {s : SkewFreeExtension σ δ} :
    s ∈ ltStep σ δ w ↔ ∀ u ∈ (rightCoeff σ δ s).support, u < w :=
  Iff.rfl

/-- Any monomial `monomial σ δ u r` with `u < w` belongs to `ltStep σ δ w`. -/
theorem monomial_mem_ltStep_of_lt {u w : FreeMonoid (Fin n)} (huw : u < w) (r : R) :
    monomial σ δ u r ∈ ltStep σ δ w := by
  rw [mem_ltStep_iff, rightCoeff_monomial]
  intro v hv
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]
  exact huw

/-- `ltStep σ δ w` is contained in `step σ δ w.toList.length`. -/
theorem ltStep_le_step (w : FreeMonoid (Fin n)) :
    ltStep σ δ w ≤ step σ δ w.toList.length :=
  fun _ hs u hu ↦ FreeMonoid.isDegreeOrder_degLexLinearOrder.length_le_of_le (hs u hu).le

/-- `prev (step σ δ) w.toList.length` is contained in `ltStep σ δ w`. -/
theorem prev_step_le_ltStep (w : FreeMonoid (Fin n)) :
    Algebra.Filtration.prev (step σ δ) w.toList.length ≤ ltStep σ δ w := by
  intro s hs
  cases hw : w.toList.length with
  | zero =>
    rw [hw, Algebra.Filtration.prev_zero, Submodule.mem_bot] at hs
    subst hs
    exact (ltStep σ δ w).zero_mem
  | succ m =>
    rw [hw, Algebra.Filtration.prev_succ, mem_step_iff] at hs
    rw [mem_ltStep_iff]
    intro u hu
    refine FreeMonoid.isDegreeOrder_degLexLinearOrder.lt_of_length_lt ?_
    have hle := hs u hu
    omega

/-- Right `R`-closure of `ltStep`: if `s ∈ ltStep σ δ w`, then `s * scalar σ δ r ∈ ltStep σ δ w`. -/
theorem mul_scalar_mem_ltStep {w : FreeMonoid (Fin n)} {s : SkewFreeExtension σ δ}
    (hs : s ∈ ltStep σ δ w) (r : R) : s * scalar σ δ r ∈ ltStep σ δ w := by
  rw [mem_ltStep_iff]
  intro u hu
  have hne : rightCoeff σ δ s u ≠ 0 := fun h0 ↦
    Finsupp.mem_support_iff.mp hu (by rw [rightCoeff_mul_scalar, h0, zero_mul])
  exact hs u (Finsupp.mem_support_iff.mpr hne)

/-- Left word-shift of `ltStep`: if `s ∈ ltStep σ δ w₂`, then
`FreeMonoid.lift (X σ δ) w₁ * s ∈ ltStep σ δ (w₁ * w₂)`. -/
theorem lift_X_mul_mem_ltStep (w₁ : FreeMonoid (Fin n)) {w₂ : FreeMonoid (Fin n)}
    {s : SkewFreeExtension σ δ} (hs : s ∈ ltStep σ δ w₂) :
    FreeMonoid.lift (X σ δ) w₁ * s ∈ ltStep σ δ (w₁ * w₂) := by
  rw [← sum_rightCoeff σ δ s, Finsupp.sum, Finset.mul_sum]
  refine Submodule.sum_mem (ltStep σ δ (w₁ * w₂)) fun u hu ↦ ?_
  rw [lift_X_mul_monomial]
  exact monomial_mem_ltStep_of_lt σ δ
    (FreeMonoid.isLeftAdmissibleOrder_degLexLinearOrder.mul_lt_mul_left w₁ (hs u hu)) _

variable {σ δ}

/-- Leading word `lm(s) ∈ FreeMonoid (Fin n)` of a nonzero element `s : SkewFreeExtension σ δ`
with respect to `FreeMonoid.degLexLinearOrder (Fin n)`. -/
noncomputable def leadingMonomial (s : SkewFreeExtension σ δ) (hs : s ≠ 0) :
    FreeMonoid (Fin n) :=
  (rightCoeff σ δ s).support.max' ((rightCoeff_support_nonempty_iff σ δ).mpr hs)

/-- Definitional unfolding of `SkewFreeExtension.leadingMonomial`. -/
theorem leadingMonomial_def (s : SkewFreeExtension σ δ) (hs : s ≠ 0) :
    leadingMonomial s hs =
      (rightCoeff σ δ s).support.max' ((rightCoeff_support_nonempty_iff σ δ).mpr hs) := by
  rfl

/-- Leading right coefficient `lc(s) ∈ R` of a nonzero `s : SkewFreeExtension σ δ`. -/
noncomputable def leadingCoeff (s : SkewFreeExtension σ δ) (hs : s ≠ 0) : R :=
  rightCoeff σ δ s (leadingMonomial s hs)

/-- Definitional unfolding of `SkewFreeExtension.leadingCoeff`. -/
theorem leadingCoeff_def (s : SkewFreeExtension σ δ) (hs : s ≠ 0) :
    leadingCoeff s hs = rightCoeff σ δ s (leadingMonomial s hs) := by
  rfl

/-- `leadingMonomial s hs` belongs to `(rightCoeff σ δ s).support`. -/
theorem leadingMonomial_mem_support (s : SkewFreeExtension σ δ) (hs : s ≠ 0) :
    leadingMonomial s hs ∈ (rightCoeff σ δ s).support :=
  Finset.max'_mem _ _

/-- `leadingCoeff s hs` is nonzero. -/
theorem leadingCoeff_ne_zero (s : SkewFreeExtension σ δ) (hs : s ≠ 0) :
    leadingCoeff s hs ≠ 0 :=
  Finsupp.mem_support_iff.mp (leadingMonomial_mem_support s hs)

/-- Every word in `(rightCoeff σ δ s).support` is `≤ leadingMonomial s hs` under
`degLexLinearOrder`. -/
theorem le_leadingMonomial_of_mem_support {s : SkewFreeExtension σ δ} (hs : s ≠ 0)
    {w : FreeMonoid (Fin n)} (hw : w ∈ (rightCoeff σ δ s).support) :
    w ≤ leadingMonomial s hs :=
  Finset.le_max' _ _ hw

/-- Subtracting the leading term `monomial σ δ (leadingMonomial s hs) (leadingCoeff s hs)` from
`s` lands strictly below `leadingMonomial s hs` in `ltStep σ δ`. -/
theorem sub_monomial_leadingMonomial_mem_ltStep (s : SkewFreeExtension σ δ) (hs : s ≠ 0) :
    s - monomial σ δ (leadingMonomial s hs) (leadingCoeff s hs) ∈
      ltStep σ δ (leadingMonomial s hs) := by
  rw [mem_ltStep_iff]
  intro u hu
  have hne : u ≠ leadingMonomial s hs := by
    rintro rfl
    apply Finsupp.mem_support_iff.mp hu
    simp [leadingCoeff_def]
  have hu_mem : u ∈ (rightCoeff σ δ s).support := by
    apply Finsupp.mem_support_iff.mpr
    intro h0
    apply Finsupp.mem_support_iff.mp hu
    rw [map_sub, Finsupp.sub_apply, h0, rightCoeff_monomial,
      Finsupp.single_eq_of_ne hne, sub_zero]
  exact lt_of_le_of_ne (le_leadingMonomial_of_mem_support hs hu_mem) hne

/-- For any nonzero `s : SkewFreeExtension σ δ`, the coerced length of `leadingMonomial s hs`
equals `degree σ δ s`. -/
theorem coe_length_leadingMonomial_eq_degree {s : SkewFreeExtension σ δ} (hs : s ≠ 0) :
    ((leadingMonomial s hs).toList.length : WithBot ℕ) = degree σ δ s := by
  symm
  rw [degree_eq_coe_iff]
  refine ⟨fun u hu ↦ FreeMonoid.isDegreeOrder_degLexLinearOrder.length_le_of_le
    (le_leadingMonomial_of_mem_support hs hu), fun hprev ↦ ?_⟩
  have hlt := prev_step_le_ltStep σ δ (leadingMonomial s hs) hprev
    (leadingMonomial s hs) (leadingMonomial_mem_support s hs)
  exact lt_irrefl _ hlt

end DegLexFiltration

/-! ### 5. Associated graded isomorphism `AssociatedGraded (step σ δ) ≃+* SkewFreeExtension σ 0` -/

section AssociatedGradedIso

variable {R : Type u} [Ring R] {n : ℕ} (σ : R →+* Matrix (Fin n) (Fin n) R)
  (δ : MatrixRightSigmaDerivation σ)

private noncomputable def gradedScalarHom :
    R →+* Algebra.Filtration.AssociatedGraded (step σ δ) where
  toFun r := Algebra.Filtration.symbol (step σ δ) 0 ⟨scalar σ δ r, scalar_mem_step_zero σ δ r⟩
  map_one' := by
    have h1 : (⟨scalar σ δ 1, scalar_mem_step_zero σ δ 1⟩ : step σ δ 0) =
        ⟨1, SetLike.one_mem_graded (step σ δ)⟩ := Subtype.ext (map_one (scalar σ δ))
    rw [h1, Algebra.Filtration.symbol_one]
  map_mul' r s := by
    have hm : Algebra.Filtration.symbol (step σ δ) 0 ⟨scalar σ δ r, scalar_mem_step_zero σ δ r⟩ *
        Algebra.Filtration.symbol (step σ δ) 0 ⟨scalar σ δ s, scalar_mem_step_zero σ δ s⟩ =
        Algebra.Filtration.symbol (step σ δ) (0 + 0)
          ⟨scalar σ δ r * scalar σ δ s,
            SetLike.mul_mem_graded (scalar_mem_step_zero σ δ r) (scalar_mem_step_zero σ δ s)⟩ :=
      Algebra.Filtration.symbol_mul_symbol (step σ δ) _ _
    rw [hm]
    have hmul : (⟨scalar σ δ r * scalar σ δ s,
        SetLike.mul_mem_graded (scalar_mem_step_zero σ δ r) (scalar_mem_step_zero σ δ s)⟩ :
          step σ δ 0) =
        ⟨scalar σ δ (r * s), scalar_mem_step_zero σ δ (r * s)⟩ :=
      Subtype.ext (map_mul (scalar σ δ) r s).symm
    rw [hmul]
  map_zero' := by
    have h0 : (⟨scalar σ δ 0, scalar_mem_step_zero σ δ 0⟩ : step σ δ 0) = 0 :=
      Subtype.ext (map_zero (scalar σ δ))
    rw [h0, map_zero]
  map_add' r s := by
    have ha : (⟨scalar σ δ (r + s), scalar_mem_step_zero σ δ (r + s)⟩ : step σ δ 0) =
        ⟨scalar σ δ r, scalar_mem_step_zero σ δ r⟩ +
          ⟨scalar σ δ s, scalar_mem_step_zero σ δ s⟩ :=
      Subtype.ext (map_add (scalar σ δ) r s)
    rw [ha, map_add]

private noncomputable def gradedX (j : Fin n) :
    Algebra.Filtration.AssociatedGraded (step σ δ) :=
  Algebra.Filtration.symbol (step σ δ) 1 ⟨X σ δ j, X_mem_step_one σ δ j⟩

private lemma gradedScalarHom_mul_gradedX (j : Fin n) (r : R) :
    gradedScalarHom σ δ r * gradedX σ δ j =
      (∑ i : Fin n, gradedX σ δ i * gradedScalarHom σ δ (σ r i j)) +
        gradedScalarHom σ δ ((0 : MatrixRightSigmaDerivation σ) r j) := by
  have h0 : gradedScalarHom σ δ ((0 : MatrixRightSigmaDerivation σ) r j) = 0 := by simp
  rw [h0, add_zero]
  have hlhs : gradedScalarHom σ δ r * gradedX σ δ j =
      Algebra.Filtration.symbol (step σ δ) 1
        ⟨scalar σ δ r * X σ δ j,
          SetLike.mul_mem_graded (i := 0) (j := 1)
            (scalar_mem_step_zero σ δ r) (X_mem_step_one σ δ j)⟩ :=
    Algebra.Filtration.symbol_mul_symbol (step σ δ) (i := 0) (j := 1) _ _
  have hrhs_term : ∀ i : Fin n,
      gradedX σ δ i * gradedScalarHom σ δ (σ r i j) =
        Algebra.Filtration.symbol (step σ δ) 1
          ⟨X σ δ i * scalar σ δ (σ r i j),
            SetLike.mul_mem_graded (i := 1) (j := 0)
              (X_mem_step_one σ δ i) (scalar_mem_step_zero σ δ (σ r i j))⟩ :=
    fun i ↦ Algebra.Filtration.symbol_mul_symbol (step σ δ) (i := 1) (j := 0) _ _
  have hcoe_sum : ∀ (S : Finset (Fin n)) (F : Fin n → step σ δ 1),
      ((∑ i ∈ S, F i : step σ δ 1) : SkewFreeExtension σ δ) =
        ∑ i ∈ S, (F i : SkewFreeExtension σ δ) :=
    fun S F ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
  have hrhs : (∑ i : Fin n, gradedX σ δ i * gradedScalarHom σ δ (σ r i j)) =
      Algebra.Filtration.symbol (step σ δ) 1
        ⟨∑ i : Fin n, X σ δ i * scalar σ δ (σ r i j),
          Submodule.sum_mem (step σ δ 1) fun i _ ↦
            SetLike.mul_mem_graded (i := 1) (j := 0)
              (X_mem_step_one σ δ i) (scalar_mem_step_zero σ δ (σ r i j))⟩ := by
    rw [Finset.sum_congr rfl fun i _ ↦ hrhs_term i, ← map_sum]
    congr 1
    ext1
    exact hcoe_sum Finset.univ _
  rw [hlhs, hrhs, ← sub_eq_zero, ← map_sub, Algebra.Filtration.symbol_eq_zero_iff,
    Algebra.Filtration.prev_succ]
  change scalar σ δ r * X σ δ j - ∑ i : Fin n, X σ δ i * scalar σ δ (σ r i j) ∈ step σ δ 0
  have hdiff : scalar σ δ r * X σ δ j - ∑ i : Fin n, X σ δ i * scalar σ δ (σ r i j) =
      scalar σ δ (δ r j) := by
    rw [scalar_mul_X, add_sub_cancel_left]
  rw [hdiff]
  exact scalar_mem_step_zero σ δ (δ r j)

private noncomputable def toAssociatedGraded :
    SkewFreeExtension σ 0 →+* Algebra.Filtration.AssociatedGraded (step σ δ) :=
  lift (gradedScalarHom σ δ) (gradedX σ δ) (gradedScalarHom_mul_gradedX σ δ)

private lemma symbol_eq_of_eq_degree {i j : ℕ} (hij : i = j) {a : SkewFreeExtension σ δ}
    (ha : a ∈ step σ δ i) (hb : a ∈ step σ δ j) :
    Algebra.Filtration.symbol (step σ δ) i ⟨a, ha⟩ =
      Algebra.Filtration.symbol (step σ δ) j ⟨a, hb⟩ := by
  subst hij; rfl

private lemma toAssociatedGraded_lift_X (w : FreeMonoid (Fin n)) :
    toAssociatedGraded σ δ (FreeMonoid.lift (X σ 0) w) =
      Algebra.Filtration.symbol (step σ δ) w.toList.length
        ⟨FreeMonoid.lift (X σ δ) w, lift_X_mem_step σ δ w⟩ := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [map_one, map_one]
    exact (Algebra.Filtration.symbol_one (step σ δ)).symm
  | of_mul j w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, map_mul (toAssociatedGraded σ δ)]
    have hX0 : toAssociatedGraded σ δ (X σ 0 j) = gradedX σ δ j :=
      lift_X (gradedScalarHom σ δ) (gradedX σ δ) (gradedScalarHom_mul_gradedX σ δ) j
    rw [hX0, ih, gradedX, Algebra.Filtration.symbol_mul_symbol]
    have hlen : (1 : ℕ) + w.toList.length = (FreeMonoid.of j * w).toList.length := by
      simp [FreeMonoid.toList_mul, Nat.add_comm]
    have hmul : (⟨X σ δ j * FreeMonoid.lift (X σ δ) w,
        SetLike.mul_mem_graded (X_mem_step_one σ δ j) (lift_X_mem_step σ δ w)⟩ :
          step σ δ (1 + w.toList.length)) =
        ⟨FreeMonoid.lift (X σ δ) (FreeMonoid.of j * w),
          hlen ▸ lift_X_mem_step σ δ (FreeMonoid.of j * w)⟩ := by
      ext1; simp [map_mul]
    rw [hmul]
    exact symbol_eq_of_eq_degree σ δ hlen _ _

private lemma toAssociatedGraded_monomial (w : FreeMonoid (Fin n)) (r : R) :
    toAssociatedGraded σ δ (monomial σ 0 w r) =
      Algebra.Filtration.symbol (step σ δ) w.toList.length
        ⟨monomial σ δ w r, monomial_mem_step_of_length_le σ δ le_rfl r⟩ := by
  rw [monomial_def, map_mul, toAssociatedGraded_lift_X]
  have hsc : toAssociatedGraded σ δ (scalar σ 0 r) = gradedScalarHom σ δ r :=
    lift_scalar (gradedScalarHom σ δ) (gradedX σ δ) (gradedScalarHom_mul_gradedX σ δ) r
  have hgr_sc : gradedScalarHom σ δ r =
      Algebra.Filtration.symbol (step σ δ) 0 ⟨scalar σ δ r, scalar_mem_step_zero σ δ r⟩ := rfl
  rw [hsc, hgr_sc, Algebra.Filtration.symbol_mul_symbol]
  have hlen : w.toList.length + 0 = w.toList.length := Nat.add_zero _
  have hmul : (⟨FreeMonoid.lift (X σ δ) w * scalar σ δ r,
        SetLike.mul_mem_graded (lift_X_mem_step σ δ w) (scalar_mem_step_zero σ δ r)⟩ :
          step σ δ (w.toList.length + 0)) =
      ⟨monomial σ δ w r, hlen ▸ monomial_mem_step_of_length_le σ δ le_rfl r⟩ := by
    ext1; exact (monomial_def σ δ w r).symm
  rw [hmul]
  exact symbol_eq_of_eq_degree σ δ hlen _ _

private noncomputable def homogProj (m : ℕ) :
    SkewFreeExtension σ δ →ₗ[ℤ] SkewFreeExtension σ 0 :=
  ((Finsupp.liftAddHom fun w : FreeMonoid (Fin n) ↦
    { toFun := fun r : R ↦ if w.toList.length = m then monomial σ 0 w r else 0
      map_zero' := by simp
      map_add' := fun r s ↦ by
        by_cases hw : w.toList.length = m
        · simp [hw, monomial_add]
        · simp [hw] }).comp (rightCoeff σ δ).toAddMonoidHom).toIntLinearMap

private lemma homogProj_monomial (m : ℕ) (w : FreeMonoid (Fin n)) (r : R) :
    homogProj σ δ m (monomial σ δ w r) =
      if w.toList.length = m then monomial σ 0 w r else 0 := by
  change (Finsupp.liftAddHom _) (rightCoeff σ δ (monomial σ δ w r)) = _
  rw [rightCoeff_monomial, Finsupp.liftAddHom_apply, Finsupp.sum_single_index (by simp)]
  rfl

private noncomputable def gradedPieceProj (m : ℕ) :
    Algebra.Filtration.GradedPiece (step σ δ) m →ₗ[ℤ] SkewFreeExtension σ 0 :=
  Submodule.liftQ ((Algebra.Filtration.prev (step σ δ) m).comap (step σ δ m).subtype)
    ((homogProj σ δ m).comp (step σ δ m).subtype)
    (fun x hx ↦ LinearMap.mem_ker.mpr <| by
      rw [LinearMap.comp_apply, Submodule.coe_subtype]
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
      cases m with
      | zero =>
        rw [Algebra.Filtration.prev_zero, Submodule.mem_bot] at hx
        rw [hx, map_zero]
      | succ k =>
        rw [Algebra.Filtration.prev_succ, mem_step_iff] at hx
        rw [← sum_rightCoeff σ δ x.1, Finsupp.sum, map_sum]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hlt : w.toList.length ≠ k + 1 := by have := hx w hw; omega
        rw [homogProj_monomial, ite_eq_right_iff]
        intro hweq
        exact False.elim (hlt hweq))

private noncomputable def fromAssociatedGraded :
    Algebra.Filtration.AssociatedGraded (step σ δ) →ₗ[ℤ] SkewFreeExtension σ 0 :=
  DirectSum.toModule ℤ ℕ (SkewFreeExtension σ 0) (gradedPieceProj σ δ)

private lemma fromAssociatedGraded_symbol (m : ℕ) (x : step σ δ m) :
    fromAssociatedGraded σ δ (Algebra.Filtration.symbol (step σ δ) m x) =
      homogProj σ δ m x.1 := by
  rw [Algebra.Filtration.symbol_def, LinearMap.comp_apply, fromAssociatedGraded,
    DirectSum.toModule_lof, Algebra.Filtration.principalSymbol_def, gradedPieceProj]
  rfl

/-- Canonical ring isomorphism `AssociatedGraded (step σ δ) ≃+* SkewFreeExtension σ 0` identifying
the associated graded ring of any skew free extension with the pure-twist skew free extension
(`δ = 0`), valid unconditionally over any unital associative ring `R`. -/
noncomputable def associatedGradedEquiv :
    Algebra.Filtration.AssociatedGraded (step σ δ) ≃+* SkewFreeExtension σ 0 := by
  have hleft : ∀ y : SkewFreeExtension σ 0,
      fromAssociatedGraded σ δ (toAssociatedGraded σ δ y) = y := fun y ↦ by
    conv_lhs => rw [← sum_rightCoeff σ 0 y]
    conv_rhs => rw [← sum_rightCoeff σ 0 y]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [toAssociatedGraded_monomial, fromAssociatedGraded_symbol, homogProj_monomial,
      ite_eq_left_iff]
    intro hne
    exact False.elim (hne rfl)
  have hright : ∀ z : Algebra.Filtration.AssociatedGraded (step σ δ),
      toAssociatedGraded σ δ (fromAssociatedGraded σ δ z) = z := fun z ↦ by
    let compMap : Algebra.Filtration.AssociatedGraded (step σ δ) →ₗ[ℤ]
        Algebra.Filtration.AssociatedGraded (step σ δ) :=
      (toAssociatedGraded σ δ).toAddMonoidHom.toIntLinearMap.comp (fromAssociatedGraded σ δ)
    suffices compMap = LinearMap.id by exact LinearMap.congr_fun this z
    refine DirectSum.linearMap_ext ℤ fun m ↦ LinearMap.ext fun u ↦ ?_
    obtain ⟨x, rfl⟩ := Algebra.Filtration.principalSymbol_surjective (step σ δ) m u
    change toAssociatedGraded σ δ (fromAssociatedGraded σ δ
      (Algebra.Filtration.symbol (step σ δ) m x)) = Algebra.Filtration.symbol (step σ δ) m x
    rw [fromAssociatedGraded_symbol]
    have hx_eq : x = ∑ w ∈ (rightCoeff σ δ x.1).support.attach,
        (⟨monomial σ δ w.1 (rightCoeff σ δ x.1 w.1),
          monomial_mem_step_of_length_le σ δ (x.2 w.1 w.2) _⟩ : step σ δ m) := by
      ext1
      have hcoe_sum : ∀ (S : Finset {w : FreeMonoid (Fin n) // w ∈ (rightCoeff σ δ x.1).support})
          (F : {w : FreeMonoid (Fin n) // w ∈ (rightCoeff σ δ x.1).support} → step σ δ m),
          ((∑ w ∈ S, F w : step σ δ m) : SkewFreeExtension σ δ) =
            ∑ w ∈ S, (F w : SkewFreeExtension σ δ) := fun S F ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => simp [Finset.sum_insert ha, ih]
      rw [hcoe_sum, Finset.sum_attach (rightCoeff σ δ x.1).support
        (fun w ↦ monomial σ δ w (rightCoeff σ δ x.1 w))]
      exact (sum_rightCoeff σ δ x.1).symm
    have hrhs_sym : Algebra.Filtration.symbol (step σ δ) m x =
        ∑ w ∈ (rightCoeff σ δ x.1).support.attach,
          Algebra.Filtration.symbol (step σ δ) m
            ⟨monomial σ δ w.1 (rightCoeff σ δ x.1 w.1),
              monomial_mem_step_of_length_le σ δ (x.2 w.1 w.2) _⟩ := by
      conv_lhs => rw [hx_eq, map_sum]
    have hlhs_sum : toAssociatedGraded σ δ (homogProj σ δ m x.1) =
        ∑ w ∈ (rightCoeff σ δ x.1).support.attach,
          toAssociatedGraded σ δ (homogProj σ δ m (monomial σ δ w.1 (rightCoeff σ δ x.1 w.1))) := by
      conv_lhs =>
        rw [← sum_rightCoeff σ δ x.1, Finsupp.sum, map_sum, map_sum,
          ← Finset.sum_attach (rightCoeff σ δ x.1).support]
    rw [hlhs_sum, hrhs_sym]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [homogProj_monomial]
    by_cases hwm : w.1.toList.length = m
    · have h1 : (if w.1.toList.length = m then monomial σ 0 w.1 (rightCoeff σ δ x.1 w.1) else 0) =
          monomial σ 0 w.1 (rightCoeff σ δ x.1 w.1) := ite_eq_left_iff.mpr fun h ↦ absurd hwm h
      rw [h1, toAssociatedGraded_monomial]
      exact symbol_eq_of_eq_degree σ δ hwm _ _
    · have h0 : (if w.1.toList.length = m then monomial σ 0 w.1 (rightCoeff σ δ x.1 w.1) else 0) =
          0 := ite_eq_right_iff.mpr fun h ↦ absurd h hwm
      rw [h0, map_zero]
      symm
      rw [Algebra.Filtration.symbol_eq_zero_iff]
      cases m with
      | zero =>
        have h0' := x.2 w.1 w.2
        omega
      | succ k =>
        rw [Algebra.Filtration.prev_succ]
        have hle : w.1.toList.length ≤ k := by have := x.2 w.1 w.2; omega
        exact monomial_mem_step_of_length_le σ δ hle _
  exact (RingEquiv.ofBijective (toAssociatedGraded σ δ)
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩).symm

/-- `associatedGradedEquiv.symm` sends `scalar σ 0 r` to the degree-`0` symbol of `scalar σ δ r`. -/
@[simp, grind =]
theorem associatedGradedEquiv_symm_scalar (r : R) :
    (associatedGradedEquiv σ δ).symm (scalar σ 0 r) =
      Algebra.Filtration.symbol (step σ δ) 0 ⟨scalar σ δ r, scalar_mem_step_zero σ δ r⟩ :=
  lift_scalar _ _ _ r

/-- `associatedGradedEquiv.symm` sends `X σ 0 j` to the degree-`1` symbol of `X σ δ j`. -/
@[simp, grind =]
theorem associatedGradedEquiv_symm_X (j : Fin n) :
    (associatedGradedEquiv σ δ).symm (X σ 0 j) =
      Algebra.Filtration.symbol (step σ δ) 1 ⟨X σ δ j, X_mem_step_one σ δ j⟩ :=
  lift_X _ _ _ j

/-- `associatedGradedEquiv.symm` sends `monomial σ 0 w r` to the homogeneous symbol of
`monomial σ δ w r` in degree `w.toList.length`. -/
@[simp, grind =]
theorem associatedGradedEquiv_symm_monomial (w : FreeMonoid (Fin n)) (r : R) :
    (associatedGradedEquiv σ δ).symm (monomial σ 0 w r) =
      Algebra.Filtration.symbol (step σ δ) w.toList.length
        ⟨monomial σ δ w r, monomial_mem_step_of_length_le σ δ le_rfl r⟩ :=
  toAssociatedGraded_monomial σ δ w r

/-- `associatedGradedEquiv` maps the degree-`0` symbol of `scalar σ δ r` to `scalar σ 0 r`. -/
@[simp, grind =]
theorem associatedGradedEquiv_symbol_scalar (r : R) :
    associatedGradedEquiv σ δ
        (Algebra.Filtration.symbol (step σ δ) 0 ⟨scalar σ δ r, scalar_mem_step_zero σ δ r⟩) =
      scalar σ 0 r :=
  (associatedGradedEquiv σ δ).symm.injective (by simp)

/-- `associatedGradedEquiv` maps the degree-`1` symbol of `X σ δ j` to `X σ 0 j`. -/
@[simp, grind =]
theorem associatedGradedEquiv_symbol_X (j : Fin n) :
    associatedGradedEquiv σ δ
        (Algebra.Filtration.symbol (step σ δ) 1 ⟨X σ δ j, X_mem_step_one σ δ j⟩) =
      X σ 0 j :=
  (associatedGradedEquiv σ δ).symm.injective (by simp)

end AssociatedGradedIso

end SkewFreeExtension

/-! ### 6. Filtered-to-graded prime and semiprime ring lifting -/

namespace Algebra.Filtration

open _root_.Algebra.Filtration

section PrimeSemiprimeLifting

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsExhaustive F]

omit [IsExhaustive F] in
private lemma mul_mul_symbol_eq_zero {i j : ℕ} (a : F i) (b : F j)
    (hab : ∀ c : A, a.1 * c * b.1 = 0) (u : AssociatedGraded F) :
    symbol F i a * u * symbol F j b = 0 := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | add x y ihx ihy => rw [mul_add, add_mul, ihx, ihy, add_zero]
  | of k w =>
    obtain ⟨c, rfl⟩ := principalSymbol_surjective F k w
    change symbol F i a * symbol F k c * symbol F j b = 0
    rw [symbol_mul_symbol, symbol_mul_symbol]
    have hzero : (⟨(a.1 * c.1) * b.1,
        SetLike.mul_mem_graded (SetLike.mul_mem_graded a.2 c.2) b.2⟩ : F (i + k + j)) = 0 :=
      Subtype.ext (hab c.1)
    rw [hzero, map_zero]

/-- **Filtered-to-graded prime ring lifting**: if `F : ℕ → Submodule R A` is an exhaustive
increasing `R`-algebra filtration and `AssociatedGraded F` is a prime ring, then `A` is a prime
ring. -/
theorem isPrimeRing_of_associatedGraded [IsPrimeRing (AssociatedGraded F)] : IsPrimeRing A := by
  have hnt : Nontrivial A := (nontrivial_associatedGraded_iff F).mp inferInstance
  refine isPrimeRing_iff_forall_mul_mul_eq_zero.mpr ⟨hnt, fun a b hab ↦ ?_⟩
  by_contra! hne
  rcases hne with ⟨ha, hb⟩
  obtain ⟨i, hi⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp ha)
  obtain ⟨j, hj⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp hb)
  have hli := leadingSymbol_of_degree_eq_coe F hi.symm
  have hlj := leadingSymbol_of_degree_eq_coe F hj.symm
  have hall : ∀ u : AssociatedGraded F, leadingSymbol F a * u * leadingSymbol F b = 0 := fun u ↦ by
    rw [hli, hlj]
    exact mul_mul_symbol_eq_zero F _ _ hab u
  rcases (isPrimeRing_iff_forall_mul_mul_eq_zero.mp
    (inferInstance : IsPrimeRing (AssociatedGraded F))).2
    (leadingSymbol F a) (leadingSymbol F b) hall with h0 | h0
  · exact ha ((leadingSymbol_eq_zero_iff F).mp h0)
  · exact hb ((leadingSymbol_eq_zero_iff F).mp h0)

/-- **Filtered-to-graded semiprime ring lifting**: if `F : ℕ → Submodule R A` is an exhaustive
increasing `R`-algebra filtration and `AssociatedGraded F` is a semiprime ring, then `A` is a
semiprime ring. -/
theorem isSemiprimeRing_of_associatedGraded [IsSemiprimeRing (AssociatedGraded F)] :
    IsSemiprimeRing A := by
  refine isSemiprimeRing_iff_forall_mul_mul_eq_zero.mpr fun a hab ↦ ?_
  by_contra ha
  obtain ⟨i, hi⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp ha)
  have hli := leadingSymbol_of_degree_eq_coe F hi.symm
  have hall : ∀ u : AssociatedGraded F, leadingSymbol F a * u * leadingSymbol F a = 0 := fun u ↦ by
    rw [hli]
    exact mul_mul_symbol_eq_zero F _ _ hab u
  have h0 := (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp
    (inferInstance : IsSemiprimeRing (AssociatedGraded F))) (leadingSymbol F a) hall
  exact ha ((leadingSymbol_eq_zero_iff F).mp h0)

end PrimeSemiprimeLifting

end Algebra.Filtration

namespace SkewFreeExtension

section LiftingCorollaries

variable {R : Type u} [Ring R] {n : ℕ} (σ : R →+* Matrix (Fin n) (Fin n) R)
  (δ : MatrixRightSigmaDerivation σ)

private theorem isPrimeRing_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    [IsPrimeRing B] : IsPrimeRing A := by
  rw [isPrimeRing_iff_isPrime_bot, TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
  have hB := TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp
    ((isPrimeRing_iff_isPrime_bot (R := B)).mp inferInstance)
  refine ⟨fun htop ↦ hB.1 ?_, fun a b hab ↦ ?_⟩
  · rw [eq_top_iff]
    intro x _
    have h1 : (1 : A) ∈ (⊥ : TwoSidedIdeal A) := htop.symm ▸ TwoSidedIdeal.mem_top A
    rw [TwoSidedIdeal.mem_bot] at h1
    have h1B : (1 : B) = 0 := by simpa using congrArg e h1
    rw [TwoSidedIdeal.mem_bot]
    simpa [h1B] using (mul_one x).symm
  · have hab' : ∀ r : B, e a * r * e b ∈ (⊥ : TwoSidedIdeal B) := fun r ↦ by
      rw [TwoSidedIdeal.mem_bot]
      have ha : a * e.symm r * b = 0 := (TwoSidedIdeal.mem_bot A).mp (hab (e.symm r))
      simpa [map_mul] using congrArg e ha
    rcases hB.2 (e a) (e b) hab' with ha | hb
    · left; rw [TwoSidedIdeal.mem_bot] at ha ⊢; exact e.injective (ha.trans (map_zero e).symm)
    · right; rw [TwoSidedIdeal.mem_bot] at hb ⊢; exact e.injective (hb.trans (map_zero e).symm)

/-- If the pure-twist skew free extension `SkewFreeExtension σ 0` is a prime ring, then
`SkewFreeExtension σ δ` is a prime ring for every `δ : MatrixRightSigmaDerivation σ`. -/
theorem isPrimeRing_of_zero [IsPrimeRing (SkewFreeExtension σ 0)] :
    IsPrimeRing (SkewFreeExtension σ δ) :=
  let hgr : IsPrimeRing (Algebra.Filtration.AssociatedGraded (step σ δ)) :=
    isPrimeRing_of_ringEquiv (associatedGradedEquiv σ δ)
  @Algebra.Filtration.isPrimeRing_of_associatedGraded ℤ _ _ _ _ (step σ δ) _ _ hgr

/-- If the pure-twist skew free extension `SkewFreeExtension σ 0` is a semiprime ring, then
`SkewFreeExtension σ δ` is a semiprime ring for every `δ : MatrixRightSigmaDerivation σ`. -/
theorem isSemiprimeRing_of_zero [IsSemiprimeRing (SkewFreeExtension σ 0)] :
    IsSemiprimeRing (SkewFreeExtension σ δ) := by
  let e := associatedGradedEquiv σ δ
  have hgr : IsSemiprimeRing (Algebra.Filtration.AssociatedGraded (step σ δ)) := by
    refine isSemiprimeRing_iff_forall_mul_mul_eq_zero.mpr fun a hab ↦ ?_
    have hsemi := (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp
      (inferInstance : IsSemiprimeRing (SkewFreeExtension σ 0))) (e a) fun c ↦ by
      have hc := congrArg e (hab (e.symm c))
      simpa [map_mul] using hc
    exact e.injective (hsemi.trans (map_zero e).symm)
  exact Algebra.Filtration.isSemiprimeRing_of_associatedGraded (step σ δ)

/-- If `SkewFreeExtension σ 0` has no nonzero zero divisors, then `SkewFreeExtension σ δ` has no
nonzero zero divisors for every `δ : MatrixRightSigmaDerivation σ`. -/
theorem noZeroDivisors_of_zero [NoZeroDivisors (SkewFreeExtension σ 0)] :
    NoZeroDivisors (SkewFreeExtension σ δ) := by
  have : NoZeroDivisors (Algebra.Filtration.AssociatedGraded (step σ δ)) :=
    (associatedGradedEquiv σ δ).toMulEquiv.noZeroDivisors
  exact Algebra.Filtration.noZeroDivisors_of_associatedGraded (step σ δ)

/-- If `SkewFreeExtension σ 0` is a domain, then `SkewFreeExtension σ δ` is a domain for every
`δ : MatrixRightSigmaDerivation σ`. -/
theorem isDomain_of_zero [IsDomain (SkewFreeExtension σ 0)] :
    IsDomain (SkewFreeExtension σ δ) := by
  have : IsDomain (Algebra.Filtration.AssociatedGraded (step σ δ)) :=
    (associatedGradedEquiv σ δ).toMulEquiv.isDomain _
  exact Algebra.Filtration.isDomain_of_associatedGraded (step σ δ)

end LiftingCorollaries

end SkewFreeExtension

end PaperLib
