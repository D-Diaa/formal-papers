/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.NonUnitalSubring.LocalUnits
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

/-!
# Graded Prime Rings and Graded One-Sided Ideals

This module develops the foundational theory of graded left ideals, graded right ideals, and
graded-prime (`gr-prime`) rings for an internally `Γ`-graded associative ring
`R = ⨁ g : Γ, 𝒜 g`:

1. **Graded one-sided ideals (`Ring.IsGradedLeftIdeal`, `Ring.IsGradedRightIdeal`)**:
   an ideal `I : Ideal R` (respectively `I : Ideal Rᵐᵒᵖ`) is graded if every homogeneous component
   `(DirectSum.decompose 𝒜 x g : R)` of every `x ∈ I` remains in `I`. Every nonzero graded
   left or right ideal contains a nonzero homogeneous element (`exists_homogeneous_ne_zero`).
2. **Graded-prime rings (`Ring.IsGradedPrime`)**:
   `𝒜` is *graded-prime* if `a * r * b = 0` for all `r : R` with `a, b` homogeneous implies
   `a = 0 ∨ b = 0`. Every prime ring (`IsPrimeRing R`) is graded-prime under any grading
   (`IsGradedPrime.of_isPrimeRing`). Over a cancellative grading monoid (`[AddCancelMonoid Γ]
   [SetLike.GradedMul 𝒜]`), `a * r * b = 0` for all `r : R` already forces `a = 0 ∨ b = 0`
   whenever **at least one** of `a` or `b` is homogeneous, the centralizer of any nonzero graded
   one-sided ideal equals `Subring.center R`, any nonzero central graded one-sided ideal forces
   `R` to be commutative, and `IsGradedPrime 𝒜` is characterized via products of graded two-sided
   ideals (`isGradedPrime_iff_twoSidedIdeal`).
3. **Examples**:
   `ℚ` with its trivial `Unit`-grading (`isGradedPrime_rat_unitGrading`) and `ℚ × ℚ` with its
   trivial `Unit`-grading (`not_isGradedPrime_ratProd_unitGrading`).

## Main definitions

- `Ring.IsGradedLeftIdeal`, `Ring.IsGradedRightIdeal`: graded left and right ideals of an
  internally `Γ`-graded ring.
- `Ring.IsGradedPrime`: graded-prime (`gr-prime`) condition for an internally `Γ`-graded ring.
- `Ring.unitTrivialGrading`: trivial `Unit`-indexed grading on an additive commutative group.

## Main results

- `Ring.isGradedLeftIdeal_bot`, `Ring.isGradedLeftIdeal_top`,
  `Ring.IsGradedLeftIdeal.exists_homogeneous_ne_zero`: closure of `⊥`/`⊤` and existence of
  nonzero homogeneous elements in nonzero graded left ideals.
- `Ring.isGradedRightIdeal_bot`, `Ring.isGradedRightIdeal_top`,
  `Ring.IsGradedRightIdeal.exists_homogeneous_ne_zero`: closure of `⊥`/`⊤` and existence of
  nonzero homogeneous elements in nonzero graded right ideals.
- `Ring.IsGradedPrime.of_isPrimeRing`: every prime ring is graded-prime under any grading.
- `Ring.IsGradedPrime.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_left`,
  `Ring.IsGradedPrime.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_right`: one-sided homogeneity
  suffices for graded-primeness over a cancellative grading monoid.
- `Ring.IsGradedPrime.mem_center_of_comm_isGradedLeftIdeal`,
  `Ring.IsGradedPrime.mem_center_of_comm_isGradedRightIdeal`,
  `Ring.IsGradedPrime.mul_comm_of_central_isGradedLeftIdeal`,
  `Ring.IsGradedPrime.mul_comm_of_central_isGradedRightIdeal`,
  `Ring.IsGradedPrime.mul_comm_of_central_isGradedTwoSidedIdeal`: centralizers of nonzero graded
  ideals and commutativity from central graded ideals.
- `Ring.isGradedPrime_iff_twoSidedIdeal`: two-sided graded-ideal characterization of
  graded-primeness.
- `Ring.isGradedPrime_rat_unitGrading`, `Ring.not_isGradedPrime_ratProd_unitGrading`:
  examples of graded-prime and non-graded-prime rings over `ℚ` and `ℚ × ℚ`.

## References

- C. Năstăsescu and F. M. J. van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in
  Mathematics **1836**, Springer, Berlin, 2004, `doi:10.1007/b94904`.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  New York, 1999, `doi:10.1007/978-1-4612-0525-8`.

## Tags

graded ring, graded prime ring, graded ideal, centralizer
-/

public section

namespace Ring

/-! ### 1. Graded one-sided ideals -/

section GradedOneSidedIdeals

variable {Γ R : Type*} [DecidableEq Γ] [Ring R]
  (𝒜 : Γ → AddSubgroup R) [DirectSum.Decomposition 𝒜]

/-- A left ideal `I : Ideal R` of an internally `Γ`-graded ring `R = ⨁ g, 𝒜 g` is *graded*
(homogeneous) if every homogeneous component of every `x ∈ I` belongs to `I`. -/
@[expose] def IsGradedLeftIdeal (I : Ideal R) : Prop :=
  ∀ x ∈ I, ∀ g : Γ, (DirectSum.decompose 𝒜 x g : R) ∈ I

/-- Definitional unfolding of `Ring.IsGradedLeftIdeal`. -/
theorem isGradedLeftIdeal_def (I : Ideal R) :
    IsGradedLeftIdeal 𝒜 I =
      (∀ x ∈ I, ∀ g : Γ, (DirectSum.decompose 𝒜 x g : R) ∈ I) := rfl

/-- Characterization of `Ring.IsGradedLeftIdeal`. -/
theorem isGradedLeftIdeal_iff {I : Ideal R} :
    IsGradedLeftIdeal 𝒜 I ↔ ∀ x ∈ I, ∀ g : Γ, (DirectSum.decompose 𝒜 x g : R) ∈ I := Iff.rfl

/-- The zero left ideal `⊥` is graded. -/
theorem isGradedLeftIdeal_bot : IsGradedLeftIdeal 𝒜 ⊥ := by
  intro x hx g
  rw [Submodule.mem_bot] at hx ⊢
  subst hx
  simp

/-- The whole left ideal `⊤` is graded. -/
theorem isGradedLeftIdeal_top : IsGradedLeftIdeal 𝒜 ⊤ :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Every nonzero graded left ideal contains a nonzero homogeneous element. -/
theorem IsGradedLeftIdeal.exists_homogeneous_ne_zero {I : Ideal R}
    (hI : IsGradedLeftIdeal 𝒜 I) (hne : I ≠ ⊥) :
    ∃ a ∈ I, SetLike.IsHomogeneousElem 𝒜 a ∧ a ≠ 0 := by
  classical
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! hall
    exact hne (Submodule.eq_bot_iff I |>.mpr hall)
  by_contra! hno
  apply hx0
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  exact hno (DirectSum.decompose 𝒜 x g : R) (hI x hxI g) ⟨g, (DirectSum.decompose 𝒜 x g).2⟩

/-- A right ideal `I : Ideal Rᵐᵒᵖ` of an internally `Γ`-graded ring `R = ⨁ g, 𝒜 g` is *graded*
(homogeneous) if every homogeneous component of every element of `I` belongs to `I`. -/
@[expose] def IsGradedRightIdeal (I : Ideal Rᵐᵒᵖ) : Prop :=
  ∀ x ∈ I, ∀ g : Γ, MulOpposite.op (DirectSum.decompose 𝒜 x.unop g : R) ∈ I

/-- Definitional unfolding of `Ring.IsGradedRightIdeal`. -/
theorem isGradedRightIdeal_def (I : Ideal Rᵐᵒᵖ) :
    IsGradedRightIdeal 𝒜 I =
      (∀ x ∈ I, ∀ g : Γ, MulOpposite.op (DirectSum.decompose 𝒜 x.unop g : R) ∈ I) := rfl

/-- Characterization of `Ring.IsGradedRightIdeal`. -/
theorem isGradedRightIdeal_iff {I : Ideal Rᵐᵒᵖ} :
    IsGradedRightIdeal 𝒜 I ↔
      ∀ x ∈ I, ∀ g : Γ, MulOpposite.op (DirectSum.decompose 𝒜 x.unop g : R) ∈ I := Iff.rfl

/-- The zero right ideal `⊥` is graded. -/
theorem isGradedRightIdeal_bot : IsGradedRightIdeal 𝒜 ⊥ := by
  intro x hx g
  rw [Submodule.mem_bot] at hx ⊢
  have hx0 : x.unop = 0 := congr_arg MulOpposite.unop hx
  rw [hx0]
  simp

/-- The whole right ideal `⊤` is graded. -/
theorem isGradedRightIdeal_top : IsGradedRightIdeal 𝒜 ⊤ :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Every nonzero graded right ideal contains a nonzero homogeneous element. -/
theorem IsGradedRightIdeal.exists_homogeneous_ne_zero {I : Ideal Rᵐᵒᵖ}
    (hI : IsGradedRightIdeal 𝒜 I) (hne : I ≠ ⊥) :
    ∃ a : R, MulOpposite.op a ∈ I ∧ SetLike.IsHomogeneousElem 𝒜 a ∧ a ≠ 0 := by
  classical
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! hall
    exact hne (Submodule.eq_bot_iff I |>.mpr hall)
  by_contra! hno
  apply hx0
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_zero, ← DirectSum.sum_support_decompose 𝒜 x.unop]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  exact hno (DirectSum.decompose 𝒜 x.unop g : R) (hI x hxI g)
    ⟨g, (DirectSum.decompose 𝒜 x.unop g).2⟩

end GradedOneSidedIdeals

/-! ### 2. Graded-prime rings -/

section GradedPrime

variable {Γ R : Type*} [NonUnitalRing R] (𝒜 : Γ → AddSubgroup R)

/-- An internally `Γ`-graded associative ring `R = ⨁ g, 𝒜 g` is *graded-prime* (`gr-prime`) if
for all homogeneous elements `a, b ∈ ⋃ g, 𝒜 g`, `a * r * b = 0` for all `r : R` implies
`a = 0` or `b = 0`. This predicate does not bundle `Nontrivial R`. -/
@[expose] def IsGradedPrime : Prop :=
  ∀ ⦃a b : R⦄, SetLike.IsHomogeneousElem 𝒜 a → SetLike.IsHomogeneousElem 𝒜 b →
    (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0

/-- Definitional unfolding of `Ring.IsGradedPrime`. -/
theorem isGradedPrime_def :
    IsGradedPrime 𝒜 =
      (∀ ⦃a b : R⦄, SetLike.IsHomogeneousElem 𝒜 a → SetLike.IsHomogeneousElem 𝒜 b →
        (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) := rfl

/-- Characterization of `Ring.IsGradedPrime`. -/
theorem isGradedPrime_iff :
    IsGradedPrime 𝒜 ↔
      ∀ ⦃a b : R⦄, SetLike.IsHomogeneousElem 𝒜 a → SetLike.IsHomogeneousElem 𝒜 b →
        (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := Iff.rfl

private lemma decompose_sum_of_mem_inj {ι : Type*} [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
    {s : Finset ι} {f : ι → R} {φ : ι → Γ}
    (hφ : Function.Injective φ) (hf : ∀ k ∈ s, f k ∈ 𝒜 (φ k)) {i : ι} (hi : i ∈ s)
    (hsum : ∑ k ∈ s, f k = 0) : f i = 0 := by
  have h0 : (DirectSum.decompose 𝒜 (∑ k ∈ s, f k) (φ i) : R) = 0 := by
    rw [hsum, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
  rw [← h0, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single i]
  · exact (DirectSum.decompose_of_mem_same 𝒜 (hf i hi)).symm
  · intro k hk hki
    exact DirectSum.decompose_of_mem_ne 𝒜 (hf k hk) fun heq ↦ hki (hφ heq)
  · intro hni
    exact absurd hi hni

section CancelMonoid

variable {𝒜} [DecidableEq Γ] [DirectSum.Decomposition 𝒜]
  [AddCancelMonoid Γ] [SetLike.GradedMul 𝒜]

/-- In a graded-prime ring over a cancellative grading monoid, if `a * r * b = 0` for all `r : R`
and `a` is homogeneous, then `a = 0` or `b = 0` (even when `b` is not homogeneous). -/
theorem IsGradedPrime.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_left
    (hgp : IsGradedPrime 𝒜) {a b : R} (ha : SetLike.IsHomogeneousElem 𝒜 a)
    (hab : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 := by
  classical
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · right
    obtain ⟨g₀, hg₀⟩ := ha
    have hcomp : ∀ g : Γ, (DirectSum.decompose 𝒜 b g : R) = 0 := by
      intro g
      have hmul : ∀ r : R, a * r * (DirectSum.decompose 𝒜 b g : R) = 0 := by
        intro r
        have hhom_r :
            ∀ (h : Γ) (s : 𝒜 h), a * (s : R) * (DirectSum.decompose 𝒜 b g : R) = 0 := by
          intro h s
          by_cases hg : g ∈ (DirectSum.decompose 𝒜 b).support
          · refine decompose_sum_of_mem_inj 𝒜
              (φ := fun k ↦ g₀ + h + k) (fun _ _ heq ↦ add_left_cancel heq)
              (fun k _ ↦ SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem hg₀ s.2)
                (DirectSum.decompose 𝒜 b k).2)
              hg ?_
            calc
              ∑ k ∈ (DirectSum.decompose 𝒜 b).support,
                  a * (s : R) * (DirectSum.decompose 𝒜 b k : R)
                = a * (s : R) * ∑ k ∈ (DirectSum.decompose 𝒜 b).support,
                    (DirectSum.decompose 𝒜 b k : R) := by rw [← Finset.mul_sum]
              _ = a * (s : R) * b := by rw [DirectSum.sum_support_decompose 𝒜 b]
              _ = 0 := hab (s : R)
          · rw [DFinsupp.notMem_support_iff.mp hg, ZeroMemClass.coe_zero, mul_zero]
        calc
          a * r * (DirectSum.decompose 𝒜 b g : R)
            = a * (∑ h ∈ (DirectSum.decompose 𝒜 r).support,
                (DirectSum.decompose 𝒜 r h : R)) * (DirectSum.decompose 𝒜 b g : R) := by
                rw [DirectSum.sum_support_decompose 𝒜 r]
          _ = ∑ h ∈ (DirectSum.decompose 𝒜 r).support,
                a * (DirectSum.decompose 𝒜 r h : R) * (DirectSum.decompose 𝒜 b g : R) := by
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = 0 := Finset.sum_eq_zero fun h _ ↦ hhom_r h (DirectSum.decompose 𝒜 r h)
      exact (hgp ⟨g₀, hg₀⟩ ⟨g, (DirectSum.decompose 𝒜 b g).2⟩ hmul).resolve_left ha0
    rw [← DirectSum.sum_support_decompose 𝒜 b]
    exact Finset.sum_eq_zero fun g _ ↦ hcomp g

/-- In a graded-prime ring over a cancellative grading monoid, if `a * r * b = 0` for all `r : R`
and `b` is homogeneous, then `a = 0` or `b = 0` (even when `a` is not homogeneous). -/
theorem IsGradedPrime.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_right
    (hgp : IsGradedPrime 𝒜) {a b : R} (hb : SetLike.IsHomogeneousElem 𝒜 b)
    (hab : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 := by
  classical
  by_cases hb0 : b = 0
  · exact Or.inr hb0
  · left
    obtain ⟨g₁, hg₁⟩ := hb
    have hcomp : ∀ g : Γ, (DirectSum.decompose 𝒜 a g : R) = 0 := by
      intro g
      have hmul : ∀ r : R, (DirectSum.decompose 𝒜 a g : R) * r * b = 0 := by
        intro r
        have hhom_r :
            ∀ (h : Γ) (s : 𝒜 h), (DirectSum.decompose 𝒜 a g : R) * (s : R) * b = 0 := by
          intro h s
          by_cases hg : g ∈ (DirectSum.decompose 𝒜 a).support
          · refine decompose_sum_of_mem_inj 𝒜
              (φ := fun k ↦ k + h + g₁)
              (fun _ _ heq ↦ add_right_cancel (add_right_cancel heq))
              (fun k _ ↦ SetLike.GradedMul.mul_mem
                (SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 a k).2 s.2) hg₁)
              hg ?_
            calc
              ∑ k ∈ (DirectSum.decompose 𝒜 a).support,
                  (DirectSum.decompose 𝒜 a k : R) * (s : R) * b
                = (∑ k ∈ (DirectSum.decompose 𝒜 a).support,
                    (DirectSum.decompose 𝒜 a k : R)) * (s : R) * b := by
                    rw [← Finset.sum_mul, ← Finset.sum_mul]
              _ = a * (s : R) * b := by rw [DirectSum.sum_support_decompose 𝒜 a]
              _ = 0 := hab (s : R)
          · rw [DFinsupp.notMem_support_iff.mp hg, ZeroMemClass.coe_zero, zero_mul, zero_mul]
        calc
          (DirectSum.decompose 𝒜 a g : R) * r * b
            = (DirectSum.decompose 𝒜 a g : R) *
                (∑ h ∈ (DirectSum.decompose 𝒜 r).support,
                  (DirectSum.decompose 𝒜 r h : R)) * b := by
                rw [DirectSum.sum_support_decompose 𝒜 r]
          _ = ∑ h ∈ (DirectSum.decompose 𝒜 r).support,
                (DirectSum.decompose 𝒜 a g : R) * (DirectSum.decompose 𝒜 r h : R) * b := by
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = 0 := Finset.sum_eq_zero fun h _ ↦ hhom_r h (DirectSum.decompose 𝒜 r h)
      exact (hgp ⟨g, (DirectSum.decompose 𝒜 a g).2⟩ ⟨g₁, hg₁⟩ hmul).resolve_right hb0
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact Finset.sum_eq_zero fun g _ ↦ hcomp g

end CancelMonoid

end GradedPrime

/-! ### 3. Centralizers and ideal characterizations in unital graded-prime rings -/

section UnitalGradedPrime

variable {Γ R : Type*} [Ring R]

/-- Every prime ring (`IsPrimeRing R`) is graded-prime with respect to any internal grading. -/
theorem IsGradedPrime.of_isPrimeRing (𝒜 : Γ → AddSubgroup R) [hP : IsPrimeRing R] :
    IsGradedPrime 𝒜 := by
  intro a b _ _ hab
  exact (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hP.isPrime_bot).2 a b fun r ↦
    (TwoSidedIdeal.mem_bot R).mpr (hab r)

variable [DecidableEq Γ] {𝒜 : Γ → AddSubgroup R} [DirectSum.Decomposition 𝒜]
  [AddCancelMonoid Γ] [SetLike.GradedMul 𝒜]

/-- In a graded-prime ring, any element `c : R` commuting with every element of a nonzero graded
left ideal `I` lies in `Subring.center R`. -/
theorem IsGradedPrime.mem_center_of_comm_isGradedLeftIdeal (hgp : IsGradedPrime 𝒜)
    {I : Ideal R} (hI : IsGradedLeftIdeal 𝒜 I) (hne : I ≠ ⊥) {c : R}
    (hcomm : ∀ x ∈ I, c * x = x * c) : c ∈ Subring.center R := by
  rw [Subring.mem_center_iff]
  intro r
  obtain ⟨b, hbI, hbhom, hb0⟩ := hI.exists_homogeneous_ne_zero 𝒜 hne
  have hmul : ∀ s : R, (r * c - c * r) * s * b = 0 := by
    intro s
    have hsbI : s * b ∈ I := I.mul_mem_left s hbI
    have hrsbI : r * (s * b) ∈ I := I.mul_mem_left r hsbI
    have h1 : c * (r * (s * b)) = r * (s * b) * c := hcomm _ hrsbI
    have h2 : c * (s * b) = s * b * c := hcomm _ hsbI
    calc
      (r * c - c * r) * s * b
        = r * (c * (s * b)) - c * (r * (s * b)) := by noncomm_ring
      _ = r * (s * b * c) - r * (s * b) * c := by rw [h2, h1]
      _ = 0 := by noncomm_ring
  have hdiff : r * c - c * r = 0 :=
    (hgp.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_right hbhom hmul).resolve_right hb0
  exact sub_eq_zero.mp hdiff

/-- In a graded-prime ring, any element `c : R` commuting with every element of a nonzero graded
right ideal `I : Ideal Rᵐᵒᵖ` lies in `Subring.center R`. -/
theorem IsGradedPrime.mem_center_of_comm_isGradedRightIdeal (hgp : IsGradedPrime 𝒜)
    {I : Ideal Rᵐᵒᵖ} (hI : IsGradedRightIdeal 𝒜 I) (hne : I ≠ ⊥) {c : R}
    (hcomm : ∀ x : R, MulOpposite.op x ∈ I → c * x = x * c) : c ∈ Subring.center R := by
  rw [Subring.mem_center_iff]
  intro r
  obtain ⟨a, haI, hahom, ha0⟩ := hI.exists_homogeneous_ne_zero 𝒜 hne
  have hmul : ∀ s : R, a * s * (r * c - c * r) = 0 := by
    intro s
    have hasI : MulOpposite.op (a * s) ∈ I := by
      have h1 : MulOpposite.op s * MulOpposite.op a ∈ I := I.mul_mem_left (MulOpposite.op s) haI
      rwa [← MulOpposite.op_mul] at h1
    have hasrI : MulOpposite.op (a * s * r) ∈ I := by
      have h1 : MulOpposite.op r * MulOpposite.op (a * s) ∈ I :=
        I.mul_mem_left (MulOpposite.op r) hasI
      rwa [← MulOpposite.op_mul] at h1
    have h1 : c * (a * s * r) = a * s * r * c := hcomm _ hasrI
    have h2 : c * (a * s) = a * s * c := hcomm _ hasI
    calc
      a * s * (r * c - c * r)
        = (a * s * r) * c - (a * s * c) * r := by noncomm_ring
      _ = c * (a * s * r) - (c * (a * s)) * r := by rw [← h1, ← h2]
      _ = 0 := by noncomm_ring
  have hdiff : r * c - c * r = 0 :=
    (hgp.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_left hahom hmul).resolve_left ha0
  exact sub_eq_zero.mp hdiff

/-- If a graded-prime ring admits a nonzero central graded left ideal, then `R` is commutative. -/
theorem IsGradedPrime.mul_comm_of_central_isGradedLeftIdeal (hgp : IsGradedPrime 𝒜)
    {I : Ideal R} (hI : IsGradedLeftIdeal 𝒜 I) (hne : I ≠ ⊥)
    (hcent : ∀ x ∈ I, x ∈ Subring.center R) (a b : R) : a * b = b * a := by
  have ha : a ∈ Subring.center R := hgp.mem_center_of_comm_isGradedLeftIdeal hI hne fun x hx ↦
    Subring.mem_center_iff.mp (hcent x hx) a
  exact (Subring.mem_center_iff.mp ha b).symm

/-- If a graded-prime ring admits a nonzero central graded right ideal, then `R` is commutative. -/
theorem IsGradedPrime.mul_comm_of_central_isGradedRightIdeal (hgp : IsGradedPrime 𝒜)
    {I : Ideal Rᵐᵒᵖ} (hI : IsGradedRightIdeal 𝒜 I) (hne : I ≠ ⊥)
    (hcent : ∀ x : R, MulOpposite.op x ∈ I → x ∈ Subring.center R) (a b : R) : a * b = b * a := by
  have ha : a ∈ Subring.center R := hgp.mem_center_of_comm_isGradedRightIdeal hI hne fun x hx ↦
    Subring.mem_center_iff.mp (hcent x hx) a
  exact (Subring.mem_center_iff.mp ha b).symm

/-- If a graded-prime ring admits a nonzero central graded two-sided ideal, then `R` is
commutative. -/
theorem IsGradedPrime.mul_comm_of_central_isGradedTwoSidedIdeal (hgp : IsGradedPrime 𝒜)
    {I : TwoSidedIdeal R} (hI : IsGradedTwoSidedIdeal 𝒜 I) (hne : I ≠ ⊥)
    (hcent : ∀ x ∈ I, x ∈ Subring.center R) (a b : R) : a * b = b * a := by
  have hleft : IsGradedLeftIdeal 𝒜 I.asIdeal := fun x hx g ↦
    TwoSidedIdeal.mem_asIdeal.mpr (hI x (TwoSidedIdeal.mem_asIdeal.mp hx) g)
  have hne_left : I.asIdeal ≠ ⊥ := fun hbot ↦ hne (TwoSidedIdeal.asIdeal_injective hbot)
  exact hgp.mul_comm_of_central_isGradedLeftIdeal hleft hne_left
    (fun x hx ↦ hcent x (TwoSidedIdeal.mem_asIdeal.mp hx)) a b

/-- Ideal-theoretic characterization of graded-primeness: `𝒜` is graded-prime if and only if
for all graded two-sided ideals `I, J : TwoSidedIdeal R`, `I * J = ⊥` implies `I = ⊥` or
`J = ⊥`. -/
theorem isGradedPrime_iff_twoSidedIdeal :
    IsGradedPrime 𝒜 ↔
      ∀ I J : TwoSidedIdeal R, IsGradedTwoSidedIdeal 𝒜 I → IsGradedTwoSidedIdeal 𝒜 J →
        I * J = ⊥ → I = ⊥ ∨ J = ⊥ := by
  constructor
  · intro hgp I J hI _ hIJ
    by_cases hI0 : I = ⊥
    · exact Or.inl hI0
    · right
      have hleft : IsGradedLeftIdeal 𝒜 I.asIdeal := fun x hx g ↦
        TwoSidedIdeal.mem_asIdeal.mpr (hI x (TwoSidedIdeal.mem_asIdeal.mp hx) g)
      have hne_left : I.asIdeal ≠ ⊥ := fun hbot ↦ hI0 (TwoSidedIdeal.asIdeal_injective hbot)
      obtain ⟨a, haI_as, hahom, ha0⟩ := hleft.exists_homogeneous_ne_zero 𝒜 hne_left
      have haI : a ∈ I := TwoSidedIdeal.mem_asIdeal.mp haI_as
      refine TwoSidedIdeal.ext_iff.mpr fun b ↦ ?_
      simp only [TwoSidedIdeal.mem_bot]
      refine ⟨fun hbJ ↦ ?_, fun hb0 ↦ hb0 ▸ J.zero_mem⟩
      have hmul : ∀ r : R, a * r * b = 0 := by
        intro r
        have har : a * r ∈ I := I.mul_mem_right a r haI
        have harb : (a * r) * b ∈ I * J := TwoSidedIdeal.mul_mem_mul har hbJ
        rw [hIJ, TwoSidedIdeal.mem_bot] at harb
        exact harb
      exact (hgp.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_left hahom hmul).resolve_left ha0
  · intro hideal a b ha hb hab
    obtain ⟨ga, hga⟩ := ha
    obtain ⟨gb, hgb⟩ := hb
    set I : TwoSidedIdeal R := TwoSidedIdeal.span ({a} : Set R)
    set J : TwoSidedIdeal R := TwoSidedIdeal.span ({b} : Set R)
    have hI : IsGradedTwoSidedIdeal 𝒜 I :=
      isGradedTwoSidedIdeal_span_of_homogeneous 𝒜 fun s hs ↦
        (Set.mem_singleton_iff.mp hs) ▸ ⟨ga, hga⟩
    have hJ : IsGradedTwoSidedIdeal 𝒜 J :=
      isGradedTwoSidedIdeal_span_of_homogeneous 𝒜 fun s hs ↦
        (Set.mem_singleton_iff.mp hs) ▸ ⟨gb, hgb⟩
    have hIJ : I * J = ⊥ := by
      rw [TwoSidedIdeal.span_mul_span]
      refine le_antisymm (TwoSidedIdeal.span_le.mpr fun z hz ↦ ?_) bot_le
      rcases hz with ⟨x, hx, r, y, hy, rfl⟩
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
      exact SetLike.mem_coe.mpr ((TwoSidedIdeal.mem_bot R).mpr (hab r))
    rcases hideal I J hI hJ hIJ with hI0 | hJ0
    · left
      have ha_mem : a ∈ (⊥ : TwoSidedIdeal R) := hI0 ▸ TwoSidedIdeal.subset_span rfl
      exact (TwoSidedIdeal.mem_bot R).mp ha_mem
    · right
      have hb_mem : b ∈ (⊥ : TwoSidedIdeal R) := hJ0 ▸ TwoSidedIdeal.subset_span rfl
      exact (TwoSidedIdeal.mem_bot R).mp hb_mem

end UnitalGradedPrime

/-! ### 4. Examples -/

section Witnesses

/-- The trivial `Unit`-indexed grading placing all elements of `R` in degree `()`. -/
@[expose] def unitTrivialGrading (R : Type*) [AddCommGroup R] : Unit → AddSubgroup R :=
  fun _ ↦ ⊤

/-- The rational field `ℚ` equipped with its trivial `Unit`-grading is graded-prime. -/
theorem isGradedPrime_rat_unitGrading : IsGradedPrime (unitTrivialGrading ℚ) := by
  intro a b _ _ hab
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · right
    have h1 := hab 1
    simp only [mul_one, mul_eq_zero] at h1
    exact h1.resolve_left ha0

/-- The direct product `ℚ × ℚ` equipped with its trivial `Unit`-grading is **not**
graded-prime (`(1, 0) * r * (0, 1) = (0, 0)` for all `r : ℚ × ℚ`). -/
theorem not_isGradedPrime_ratProd_unitGrading :
    ¬ IsGradedPrime (unitTrivialGrading (ℚ × ℚ)) := by
  intro hgp
  have ha : SetLike.IsHomogeneousElem (unitTrivialGrading (ℚ × ℚ)) ((1 : ℚ), (0 : ℚ)) :=
    ⟨(), trivial⟩
  have hb : SetLike.IsHomogeneousElem (unitTrivialGrading (ℚ × ℚ)) ((0 : ℚ), (1 : ℚ)) :=
    ⟨(), trivial⟩
  rcases hgp ha hb (fun r ↦ by ext <;> simp) with h1 | h2
  · exact one_ne_zero (congr_arg Prod.fst h1)
  · exact one_ne_zero (congr_arg Prod.snd h2)

end Witnesses

end Ring
