/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Valuation.KeyPolynomial.Expansion
public import PaperLib.RingTheory.Valuation.KeyPolynomial.GradedRing
public import PaperLib.RingTheory.Valuation.AlgebraicExtension
public import Mathlib.Order.Directed

import Mathlib.Algebra.Order.Field.Rat
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Limit Augmentations of Monotone Families of Additive Valuations

Eventual stability (`PaperLib.AddValuation.IsEventuallyStable`, `PaperLib.AddValuation.stableVal`),
minimal unstable polynomials (`PaperLib.AddValuation.IsMinimalUnstable`), and continuous limit
augmentations (`PaperLib.AddValuation.IsLimitAugmentationData`,
`PaperLib.AddValuation.limitAugmentation`) along directed monotone families
`v : ι → AddValuation R[X] (WithTop Γ)` under standard Lean axioms.

## Main definitions

* `PaperLib.AddValuation.IsEventuallyStable`, `PaperLib.AddValuation.stableVal`: eventual
  stabilization of `i ↦ v i f` along a preorder and its stabilized value (returning `⊤` if
  unstable).
* `PaperLib.AddValuation.IsMinimalUnstable`: monic polynomial `Q : R[X]` that is unstable along `v`
  while every polynomial of degree `< Q.degree` is eventually stable.
* `PaperLib.AddValuation.IsLimitAugmentationData`, `PaperLib.AddValuation.limitAugmentation`:
  data and construction of Vaquié's continuous limit augmentation `[v; μ(Q) = γ]` via the
  remainder valuation `f ↦ stableVal v (f %ₘ Q)` and `PaperLib.AddValuation.ofQAdicWeight`.

## Main results

* `PaperLib.AddValuation.exists_isMinimalUnstable`: existence of a minimal unstable polynomial over
  a field `K` with stable constants.
* `PaperLib.AddValuation.stableVal_modByMonic_eq_add`,
  `PaperLib.AddValuation.stableVal_add_le_divByMonic_add`: remainder stability and quotient bound.
* `PaperLib.AddValuation.exists_dominant_expansion_term_of_isLimitAugmentationData`,
  `PaperLib.AddValuation.eventually_truncation_eq_of_isLimitAugmentationData`: dominant $Q$-adic
  term and eventual truncation equality `truncation (v i) Q f = v i f`.
* `PaperLib.AddValuation.le_limitAugmentation`, `PaperLib.AddValuation.lt_limitAugmentation`,
  `PaperLib.AddValuation.limitAugmentation_of_isEventuallyStable`: chain domination and agreement on
  eventually stable polynomials.
* `PaperLib.AddValuation.prime_initialForm_of_forall_mul_dvd`,
  `PaperLib.AddValuation.dvd_initialForm_limitAugmentation_iff`,
  `PaperLib.AddValuation.natDegree_le_of_dvd_initialForm_limitAugmentation`,
  `PaperLib.AddValuation.prime_initialForm_limitAugmentation_of_lt_top`: graded-ring primality and
  degree minimality of `initialForm (limitAugmentation v Q γ h) Q` for `γ < ⊤`.
* `PaperLib.AddValuation.isKrull_of_isLimitAugmentationData`,
  `PaperLib.AddValuation.limitAugmentation_isKrull_of_lt_top`,
  `PaperLib.AddValuation.limitAugmentation_supp_of_eq_top`: automatic Krullness of `v i` and of
  `limitAugmentation` when `γ < ⊤`, and support `(Q)` at `γ = ⊤` over `K[X]`.
* `PaperLib.AddValuation.exists_isLimitAugmentationData_top_rat`,
  `PaperLib.AddValuation.exists_isLimitAugmentationData_lt_top_rat`,
  `PaperLib.AddValuation.exists_isEventuallyStable_add_not_stable_rat`: non-vacuity and sharpness
  witnesses over `ℚ[X]`.

## References

* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. (2007),
  DOI: `10.1090/s0002-9947-07-04184-0`.
* J. Novacoski and M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra
  (2017), DOI: `10.1016/j.jalgebra.2017.11.006`.
* J. Novacoski, *Key polynomials and minimal pairs*, J. Algebra (2019),
  DOI: `10.1016/j.jalgebra.2018.12.022`.
* E. Nart, *Key polynomials over valued fields*, Publ. Mat. (2019),
  DOI: `10.5565/publmat6412009`.
* I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. (1942),
  DOI: `10.1215/s0012-7094-42-00922-0`.

## Tags

additive valuation, key polynomial, limit augmentation, eventual stability, graded ring
-/

public section

open scoped DirectSum Polynomial
open AddValuation
open PaperLib.Polynomial (expansionCoeff expansionDeg weightedMin)

namespace PaperLib.AddValuation

private lemma exists_common_bound_finset {ι α : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] (s : Finset α) (P : α → ι → Prop)
    (hm : ∀ x ∈ s, ∀ i j : ι, i ≤ j → P x i → P x j) (hx : ∀ x ∈ s, ∃ i : ι, P x i) :
    ∃ i₀ : ι, ∀ x ∈ s, P x i₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, fun _ e ↦ (Finset.notMem_empty _ e).elim⟩
  | @insert a t _ ih =>
    obtain ⟨i₁, h₁⟩ := hx a (Finset.mem_insert_self a t)
    obtain ⟨i₂, h₂⟩ := ih (fun b hb ↦ hm b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hx b (Finset.mem_insert_of_mem hb))
    obtain ⟨m, h1, h2⟩ := exists_ge_ge i₁ i₂
    exact ⟨m, fun b hb ↦ (Finset.mem_insert.mp hb).elim
      (fun e ↦ e ▸ hm a (Finset.mem_insert_self a t) i₁ m h1 h₁)
      (fun ht ↦ hm b (Finset.mem_insert_of_mem ht) i₂ m h2 (h₂ b ht))⟩

/-! ### 1. Eventual Stability and Stable Value -/

section EventuallyStable
variable {ι R Γ₀ : Type*} [Preorder ι] [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- `f : R` is *eventually stable* along `v` if `i ↦ v i f` is constant on a tail `{i | i₀ ≤ i}`. -/
def IsEventuallyStable (v : ι → AddValuation R Γ₀) (f : R) : Prop :=
  ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → v i f = v i₀ f

theorem isEventuallyStable_def (v : ι → AddValuation R Γ₀) (f : R) :
    IsEventuallyStable v f = (∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → v i f = v i₀ f) := by rfl

theorem isEventuallyStable_iff (v : ι → AddValuation R Γ₀) (f : R) :
    IsEventuallyStable v f ↔ ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → v i f = v i₀ f := Iff.rfl

/-- Stabilized value of `f : R` along `v`, returning the eventual value if stable and `⊤` else. -/
noncomputable def stableVal (v : ι → AddValuation R Γ₀) (f : R) : Γ₀ := by
  classical exact if h : IsEventuallyStable v f then v h.choose f else ⊤

section Basic
variable {v : ι → AddValuation R Γ₀}

@[simp] theorem isEventuallyStable_zero [Nonempty ι] (v : ι → AddValuation R Γ₀) :
    IsEventuallyStable v 0 := let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, fun _ _ ↦ by simp⟩

@[simp] theorem isEventuallyStable_one [Nonempty ι] (v : ι → AddValuation R Γ₀) :
    IsEventuallyStable v 1 := let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, fun _ _ ↦ by simp⟩

theorem isEventuallyStable_neg {f : R} (hf : IsEventuallyStable v f) :
    IsEventuallyStable v (-f) := let ⟨i₀, h⟩ := hf; ⟨i₀, fun i hi ↦ by simp [h i hi]⟩

@[simp] theorem isEventuallyStable_neg_iff (v : ι → AddValuation R Γ₀) (f : R) :
    IsEventuallyStable v (-f) ↔ IsEventuallyStable v f :=
  ⟨fun h ↦ by simpa using isEventuallyStable_neg h, isEventuallyStable_neg⟩

theorem isEventuallyStable_pow {f : R} (hf : IsEventuallyStable v f) (n : ℕ) :
    IsEventuallyStable v (f ^ n) :=
  let ⟨i₀, h⟩ := hf; ⟨i₀, fun i hi ↦ by rw [(v i).map_pow, (v i₀).map_pow, h i hi]⟩

/-- For monotone `v`, `f` is unstable iff its value strictly increases above every index. -/
theorem not_isEventuallyStable_iff_forall_exists_lt (hv : Monotone v) (f : R) :
    ¬ IsEventuallyStable v f ↔ ∀ i : ι, ∃ j : ι, i ≤ j ∧ v i f < v j f :=
  ⟨fun hu i ↦ by
      by_contra hno; push Not at hno
      exact hu ⟨i, fun j hij ↦ le_antisymm (hno j hij) (hv hij f)⟩,
    fun h ⟨i₀, hi₀⟩ ↦ let ⟨j, hij, hlt⟩ := h i₀; hlt.ne' (hi₀ j hij)⟩

theorem stableVal_of_not_isEventuallyStable {f : R} (hf : ¬ IsEventuallyStable v f) :
    stableVal v f = ⊤ := by classical exact dite_eq_right_iff.mpr fun h ↦ (hf h).elim

/-- Any eventually stable element equals `stableVal v f` on some tail. -/
theorem exists_forall_ge_eq_stableVal {f : R} (hf : IsEventuallyStable v f) :
    ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → v i f = stableVal v f := by
  classical
  refine ⟨hf.choose, fun i hi ↦ ?_⟩
  change v i f = if h : IsEventuallyStable v f then v h.choose f else ⊤
  rw [dite_eq_left_of_eq_true (eq_true hf)]; exact hf.choose_spec i hi

@[simp] theorem stableVal_zero (v : ι → AddValuation R Γ₀) : stableVal v 0 = ⊤ := by
  classical
  change (if h : IsEventuallyStable v 0 then v h.choose 0 else ⊤) = ⊤
  split_ifs with h <;> [exact (v h.choose).map_zero; rfl]

@[simp] theorem stableVal_one [Nonempty ι] (v : ι → AddValuation R Γ₀) : stableVal v 1 = 0 := by
  classical
  have h1 := isEventuallyStable_one v
  change (if h : IsEventuallyStable v 1 then v h.choose 1 else ⊤) = 0
  rw [dite_eq_left_of_eq_true (eq_true h1), (v h1.choose).map_one]

section Directed
variable [IsDirectedOrder ι]

/-- In a directed preorder, the stabilized value is uniquely determined by any tail witness. -/
theorem stableVal_eq_of_ge {f : R} {i₀ : ι} {γ : Γ₀} (h : ∀ i, i₀ ≤ i → v i f = γ) :
    stableVal v f = γ := by
  obtain ⟨i₁, h₁⟩ :=
    exists_forall_ge_eq_stableVal ⟨i₀, fun i hi ↦ (h i hi).trans (h i₀ le_rfl).symm⟩
  obtain ⟨k, h0k, h1k⟩ := exists_ge_ge i₀ i₁; exact (h₁ k h1k).symm.trans (h k h0k)

theorem isEventuallyStable_mul {f g : R} (hf : IsEventuallyStable v f)
    (hg : IsEventuallyStable v g) : IsEventuallyStable v (f * g) :=
  let ⟨i₁, h₁⟩ := hf; let ⟨i₂, h₂⟩ := hg; let ⟨m, hm1, hm2⟩ := exists_ge_ge i₁ i₂
  ⟨m, fun i hi ↦ by rw [(v i).map_mul, (v m).map_mul, h₁ i (hm1.trans hi), h₁ m hm1,
    h₂ i (hm2.trans hi), h₂ m hm2]⟩

@[simp] theorem stableVal_neg (v : ι → AddValuation R Γ₀) (f : R) :
    stableVal v (-f) = stableVal v f := by
  by_cases hf : IsEventuallyStable v f
  · exact let ⟨_, h⟩ := exists_forall_ge_eq_stableVal hf
      stableVal_eq_of_ge fun i hi ↦ by rw [(v i).map_neg, h i hi]
  · rw [stableVal_of_not_isEventuallyStable (by rwa [isEventuallyStable_neg_iff]),
      stableVal_of_not_isEventuallyStable hf]

theorem stableVal_mul {f g : R} (hf : IsEventuallyStable v f) (hg : IsEventuallyStable v g) :
    stableVal v (f * g) = stableVal v f + stableVal v g :=
  let ⟨i₁, h₁⟩ := exists_forall_ge_eq_stableVal hf
  let ⟨i₂, h₂⟩ := exists_forall_ge_eq_stableVal hg
  let ⟨m, hm1, hm2⟩ := exists_ge_ge i₁ i₂
  stableVal_eq_of_ge (i₀ := m) fun i hi ↦ by
    rw [(v i).map_mul, h₁ i (hm1.trans hi), h₂ i (hm2.trans hi)]

theorem stableVal_pow {f : R} (hf : IsEventuallyStable v f) (n : ℕ) :
    stableVal v (f ^ n) = n • stableVal v f :=
  let ⟨i₀, h⟩ := exists_forall_ge_eq_stableVal hf
  stableVal_eq_of_ge (i₀ := i₀) fun i hi ↦ by rw [(v i).map_pow, h i hi]

theorem stableVal_add_ge_min {f g : R} (hf : IsEventuallyStable v f) (hg : IsEventuallyStable v g)
    (hfg : IsEventuallyStable v (f + g)) :
    min (stableVal v f) (stableVal v g) ≤ stableVal v (f + g) := by
  obtain ⟨i₁, h₁⟩ := exists_forall_ge_eq_stableVal hf
  obtain ⟨i₂, h₂⟩ := exists_forall_ge_eq_stableVal hg
  obtain ⟨i₃, h₃⟩ := exists_forall_ge_eq_stableVal hfg
  obtain ⟨k₁, hk1, hk2⟩ := exists_ge_ge i₁ i₂; obtain ⟨k, hkk, hk3⟩ := exists_ge_ge k₁ i₃
  rw [← h₁ k (hk1.trans hkk), ← h₂ k (hk2.trans hkk), ← h₃ k hk3]; exact (v k).map_add f g

private lemma exists_tail_add_of_ne {f g : R} (hf : IsEventuallyStable v f)
    (hg : IsEventuallyStable v g) (hne : stableVal v f ≠ stableVal v g) :
    ∃ m : ι, ∀ i, m ≤ i → v i (f + g) = min (stableVal v f) (stableVal v g) :=
  let ⟨i₁, h₁⟩ := exists_forall_ge_eq_stableVal hf
  let ⟨i₂, h₂⟩ := exists_forall_ge_eq_stableVal hg
  let ⟨m, hm1, hm2⟩ := exists_ge_ge i₁ i₂
  ⟨m, fun i hi ↦ by
    have hni : v i f ≠ v i g := by rwa [h₁ i (hm1.trans hi), h₂ i (hm2.trans hi)]
    rw [(v i).map_add_of_distinct_val hni, h₁ i (hm1.trans hi), h₂ i (hm2.trans hi)]⟩

theorem isEventuallyStable_add_of_ne {f g : R} (hf : IsEventuallyStable v f)
    (hg : IsEventuallyStable v g) (hne : stableVal v f ≠ stableVal v g) :
    IsEventuallyStable v (f + g) :=
  let ⟨m, hm⟩ := exists_tail_add_of_ne hf hg hne; ⟨m, fun i hi ↦ (hm i hi).trans (hm m le_rfl).symm⟩

theorem stableVal_add_eq_min_of_ne {f g : R} (hf : IsEventuallyStable v f)
    (hg : IsEventuallyStable v g) (hne : stableVal v f ≠ stableVal v g) :
    stableVal v (f + g) = min (stableVal v f) (stableVal v g) :=
  let ⟨_, hm⟩ := exists_tail_add_of_ne hf hg hne; stableVal_eq_of_ge hm

/-- Along any monotone directed family `v`, `v i f ≤ stableVal v f` holds for all `i, f`. -/
theorem le_stableVal_of_monotone (hv : Monotone v) (i : ι) (f : R) : v i f ≤ stableVal v f := by
  by_cases hf : IsEventuallyStable v f
  · obtain ⟨i₀, h⟩ := exists_forall_ge_eq_stableVal hf
    obtain ⟨k, hik, h0k⟩ := exists_ge_ge i i₀; exact (hv hik f).trans_eq (h k h0k)
  · rw [stableVal_of_not_isEventuallyStable hf]; exact le_top

/-- **Simultaneous finset stabilization**: any finite set of stable elements shares a tail. -/
theorem exists_forall_ge_eq_stableVal_finset [Nonempty ι] (s : Finset R)
    (hs : ∀ f ∈ s, IsEventuallyStable v f) :
    ∃ i₀ : ι, ∀ f ∈ s, ∀ i : ι, i₀ ≤ i → v i f = stableVal v f :=
  exists_common_bound_finset s (fun f i₀ ↦ ∀ i, i₀ ≤ i → v i f = stableVal v f)
    (fun _ _ _ _ hij h i hi ↦ h i (hij.trans hi))
    (fun f hf ↦ exists_forall_ge_eq_stableVal (hs f hf))
end Directed
end Basic
end EventuallyStable

section EventuallyStableComm
variable {ι R Γ₀ : Type*} [Preorder ι] [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]
theorem isEventuallyStable_C [Nonempty ι] {v : ι → AddValuation R[X] Γ₀}
    (hC : ∀ i j, (v i).comap Polynomial.C = (v j).comap Polynomial.C) (c : R) :
    IsEventuallyStable v (Polynomial.C c) :=
  let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, fun i _ ↦ DFunLike.congr_fun (hC i i₀) c⟩

theorem stableVal_C [IsDirectedOrder ι] {v : ι → AddValuation R[X] Γ₀}
    (hC : ∀ i j, (v i).comap Polynomial.C = (v j).comap Polynomial.C) (i : ι) (c : R) :
    stableVal v (Polynomial.C c) = v i (Polynomial.C c) :=
  stableVal_eq_of_ge (i₀ := i) fun j _ ↦ DFunLike.congr_fun (hC j i) c

theorem isEventuallyStable_prod [IsDirectedOrder ι] [Nonempty ι] {α : Type*}
    {v : ι → AddValuation R Γ₀} (s : Finset α) (f : α → R)
    (hs : ∀ a ∈ s, IsEventuallyStable v (f a)) : IsEventuallyStable v (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact isEventuallyStable_mul (hs a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))

theorem stableVal_prod [IsDirectedOrder ι] [Nonempty ι] {α : Type*}
    {v : ι → AddValuation R Γ₀} (s : Finset α) (f : α → R)
    (hs : ∀ a ∈ s, IsEventuallyStable v (f a)) :
    stableVal v (∏ a ∈ s, f a) = ∑ a ∈ s, stableVal v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat,
      stableVal_mul (hs a (Finset.mem_insert_self a t))
        (isEventuallyStable_prod t f fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)]
end EventuallyStableComm

/-! ### 2. Minimal Unstable Polynomials -/

section MinimalUnstable
variable {ι R Γ₀ : Type*} [Preorder ι] [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- `Q : R[X]` is *minimal unstable* for `v` if `Q` is monic, not eventually stable, and every
polynomial of degree `< Q.degree` is eventually stable along `v`. -/
def IsMinimalUnstable (v : ι → AddValuation R[X] Γ₀) (Q : R[X]) : Prop :=
  Q.Monic ∧ ¬ IsEventuallyStable v Q ∧ ∀ g : R[X], g.degree < Q.degree → IsEventuallyStable v g

theorem isMinimalUnstable_def (v : ι → AddValuation R[X] Γ₀) (Q : R[X]) :
    IsMinimalUnstable v Q = (Q.Monic ∧ ¬ IsEventuallyStable v Q ∧
      ∀ g : R[X], g.degree < Q.degree → IsEventuallyStable v g) := by rfl

theorem isMinimalUnstable_iff (v : ι → AddValuation R[X] Γ₀) (Q : R[X]) :
    IsMinimalUnstable v Q ↔ Q.Monic ∧ ¬ IsEventuallyStable v Q ∧
      ∀ g : R[X], g.degree < Q.degree → IsEventuallyStable v g := Iff.rfl
variable {v : ι → AddValuation R[X] Γ₀} {Q : R[X]}
theorem IsMinimalUnstable.monic (hQ : IsMinimalUnstable v Q) : Q.Monic := hQ.1

theorem IsMinimalUnstable.not_isEventuallyStable (hQ : IsMinimalUnstable v Q) :
    ¬ IsEventuallyStable v Q := hQ.2.1

theorem IsMinimalUnstable.isEventuallyStable_of_degree_lt (hQ : IsMinimalUnstable v Q)
    {g : R[X]} (hg : g.degree < Q.degree) : IsEventuallyStable v g := hQ.2.2 g hg

theorem IsMinimalUnstable.natDegree_pos [Nonempty ι] (hQ : IsMinimalUnstable v Q) :
    0 < Q.natDegree := by
  by_contra h0; have hnd : Q.natDegree = 0 := Nat.eq_zero_of_not_pos h0
  have hc : Q.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hnd] using hQ.1.leadingCoeff
  exact hQ.2.1 ((by rw [Polynomial.eq_C_of_natDegree_eq_zero hnd, hc, Polynomial.C_1] : Q = 1) ▸
    isEventuallyStable_one v)

theorem IsMinimalUnstable.ne_zero [Nonempty ι] (hQ : IsMinimalUnstable v Q) : Q ≠ 0 :=
  fun h0 ↦ by have hp := hQ.natDegree_pos; simp [h0] at hp
end MinimalUnstable

section MinimalUnstableField
variable {ι K Γ₀ : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [Field K]
  [LinearOrderedAddCommMonoidWithTop Γ₀] {v : ι → AddValuation K[X] Γ₀}

/-- **Existence of a minimal unstable polynomial** over a field `K` with stable constants. -/
theorem exists_isMinimalUnstable (hC : ∀ c : K, IsEventuallyStable v (Polynomial.C c))
    (hunst : ∃ f : K[X], ¬ IsEventuallyStable v f) : ∃ Q : K[X], IsMinimalUnstable v Q := by
  classical
  have hex : ∃ n : ℕ, ∃ f : K[X], f.natDegree = n ∧ ¬ IsEventuallyStable v f :=
    let ⟨f, hf⟩ := hunst; ⟨f.natDegree, f, rfl, hf⟩
  obtain ⟨f, hfn, hfu⟩ := Nat.find_spec hex
  have hf0 : f ≠ 0 := fun h0 ↦ hfu (h0 ▸ isEventuallyStable_zero v)
  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hf0
  refine ⟨Polynomial.C f.leadingCoeff⁻¹ * f, by simp [Polynomial.Monic, inv_mul_cancel₀ hlc],
    fun hPs ↦ hfu ?_, fun g hg ↦ ?_⟩
  · rw [show f = Polynomial.C f.leadingCoeff * (Polynomial.C f.leadingCoeff⁻¹ * f) by
      simp [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc]]
    exact isEventuallyStable_mul (hC f.leadingCoeff) hPs
  · by_cases hg0 : g = 0; · exact hg0 ▸ isEventuallyStable_zero v
    have hnd : (Polynomial.C f.leadingCoeff⁻¹ * f).natDegree = f.natDegree := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hlc)) hf0,
        Polynomial.natDegree_C, zero_add]
    exact not_not.mp fun hgu ↦ Nat.find_min hex
      (by rw [← hfn, ← hnd]; exact Polynomial.natDegree_lt_natDegree hg0 hg) ⟨g, rfl, hgu⟩

theorem exists_isMinimalUnstable_of_comap_C_eq
    (hC : ∀ i j, (v i).comap Polynomial.C = (v j).comap Polynomial.C)
    (hunst : ∃ f : K[X], ¬ IsEventuallyStable v f) : ∃ Q : K[X], IsMinimalUnstable v Q :=
  exists_isMinimalUnstable (isEventuallyStable_C hC) hunst
end MinimalUnstableField

/-! ### 3. Limit Augmentation Data and Continuous Limit Augmentation -/

section LimitAugmentation
variable {ι R Γ : Type*} [Preorder ι] [CommRing R]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Hypotheses for a continuous limit augmentation of `v` along `Q` with target value `γ`. -/
def IsLimitAugmentationData (v : ι → AddValuation R[X] (WithTop Γ))
    (Q : R[X]) (γ : WithTop Γ) : Prop :=
  Monotone v ∧ IsMinimalUnstable v Q ∧ 0 < Q.natDegree ∧ ∀ i : ι, v i Q < γ

theorem isLimitAugmentationData_def (v : ι → AddValuation R[X] (WithTop Γ))
    (Q : R[X]) (γ : WithTop Γ) : IsLimitAugmentationData v Q γ =
      (Monotone v ∧ IsMinimalUnstable v Q ∧ 0 < Q.natDegree ∧ ∀ i : ι, v i Q < γ) := by rfl

theorem isLimitAugmentationData_iff (v : ι → AddValuation R[X] (WithTop Γ))
    (Q : R[X]) (γ : WithTop Γ) : IsLimitAugmentationData v Q γ ↔
      Monotone v ∧ IsMinimalUnstable v Q ∧ 0 < Q.natDegree ∧ ∀ i : ι, v i Q < γ := Iff.rfl

theorem isLimitAugmentationData_of_isMinimalUnstable [Nonempty ι]
    {v : ι → AddValuation R[X] (WithTop Γ)} {Q : R[X]} {γ : WithTop Γ}
    (hv : Monotone v) (hQ : IsMinimalUnstable v Q) (hγ : ∀ i : ι, v i Q < γ) :
    IsLimitAugmentationData v Q γ := ⟨hv, hQ, hQ.natDegree_pos, hγ⟩

private lemma nontrivial_of_natDegree_pos {q : R[X]} (hd : 0 < q.natDegree) : Nontrivial R := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  have : q = 0 := Subsingleton.elim q 0; simp [this] at hd

private lemma degree_divByMonic_mul_lt {q a b : R[X]} (hq : q.Monic) (hd : 0 < q.natDegree)
    (ha : a.degree < q.degree) (hb : b.degree < q.degree) : (a * b /ₘ q).degree < q.degree := by
  classical
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hd
  by_cases h0 : a * b /ₘ q = 0
  · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hq0]; exact WithBot.bot_lt_coe _
  · have := if ha0 : a = 0 then by simp [ha0, hd] else Polynomial.natDegree_lt_natDegree ha0 ha
    have := if hb0 : b = 0 then by simp [hb0, hd] else Polynomial.natDegree_lt_natDegree hb0 hb
    have := Polynomial.natDegree_mul_le (p := a) (q := b)
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hq0, Nat.cast_lt,
      Polynomial.natDegree_divByMonic _ hq]; omega

variable [IsDirectedOrder ι]
section Build
variable {v : ι → AddValuation R[X] (WithTop Γ)} {Q : R[X]} {γ : WithTop Γ}

private lemma stableVal_modByMonic_eq_of_isEventuallyStable (h : IsLimitAugmentationData v Q γ)
    {f : R[X]} (hf : IsEventuallyStable v f) : stableVal v (f %ₘ Q) = stableVal v f := by
  have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  by_contra hne; have hne' := Ne.symm hne
  obtain ⟨i₁, h₁⟩ := exists_forall_ge_eq_stableVal hf
  obtain ⟨i₂, h₂⟩ :=
    exists_forall_ge_eq_stableVal (h.2.1.2.2 _ (Polynomial.degree_modByMonic_lt f h.2.1.1))
  obtain ⟨m, hm1, hm2⟩ := exists_ge_ge i₁ i₂
  have hm_ne : min (stableVal v f) (stableVal v (f %ₘ Q)) ≠ ⊤ :=
    fun ht ↦ by rw [min_eq_top] at ht; exact hne' (ht.1.trans ht.2.symm)
  have hconst : ∀ i, m ≤ i →
      v i Q + v i (f /ₘ Q) = min (stableVal v f) (stableVal v (f %ₘ Q)) := fun i hi ↦ by
    have hf_i := h₁ i (hm1.trans hi); have h0_i := h₂ i (hm2.trans hi)
    rw [← (v i).map_mul, eq_sub_of_add_eq' (Polynomial.modByMonic_add_div f Q), sub_eq_add_neg,
      (v i).map_add_of_distinct_val (by rw [(v i).map_neg, hf_i, h0_i]; exact hne'),
      (v i).map_neg, hf_i, h0_i]
  refine h.2.1.2.1 ⟨m, fun i hi ↦ ?_⟩; by_contra hneq
  exact (WithTop.add_lt_add_of_lt_of_le (WithTop.add_ne_top.mp (hconst m le_rfl ▸ hm_ne)).2
    (lt_of_le_of_ne (h.1 hi Q) (Ne.symm hneq)) (h.1 hi _)).ne'
    ((hconst i hi).trans (hconst m le_rfl).symm)

/-- **Remainder stability identity**: `stableVal v (a * b %ₘ Q) = stableVal v a + stableVal v b`. -/
theorem stableVal_modByMonic_eq_add (h : IsLimitAugmentationData v Q γ) {a b : R[X]}
    (ha : a.degree < Q.degree) (hb : b.degree < Q.degree) :
    stableVal v (a * b %ₘ Q) = stableVal v a + stableVal v b :=
  let ha' := h.2.1.2.2 a ha; let hb' := h.2.1.2.2 b hb
  by rw [stableVal_modByMonic_eq_of_isEventuallyStable h (isEventuallyStable_mul ha' hb'),
    stableVal_mul ha' hb']

/-- **Quotient bound**: `stableVal v a + stableVal v b ≤ stableVal v (a * b /ₘ Q) + γ`. -/
theorem stableVal_add_le_divByMonic_add (h : IsLimitAugmentationData v Q γ) {a b : R[X]}
    (ha : a.degree < Q.degree) (hb : b.degree < Q.degree) :
    stableVal v a + stableVal v b ≤ stableVal v (a * b /ₘ Q) + γ := by
  have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  have ha' := h.2.1.2.2 a ha; have hb' := h.2.1.2.2 b hb
  obtain ⟨i₁, h₁⟩ := exists_forall_ge_eq_stableVal (isEventuallyStable_mul ha' hb')
  obtain ⟨i₂, h₂⟩ :=
    exists_forall_ge_eq_stableVal (h.2.1.2.2 _ (Polynomial.degree_modByMonic_lt (a * b) h.2.1.1))
  obtain ⟨i₃, h₃⟩ :=
    exists_forall_ge_eq_stableVal (h.2.1.2.2 _ (degree_divByMonic_mul_lt h.2.1.1 h.2.2.1 ha hb))
  obtain ⟨k, h1k, h2k⟩ := exists_ge_ge i₁ i₂; obtain ⟨i₀, hk0, h30⟩ := exists_ge_ge k i₃
  calc stableVal v a + stableVal v b = min (v i₀ (a * b)) (v i₀ (a * b %ₘ Q)) := by
          rw [h₁ i₀ (h1k.trans hk0), h₂ i₀ (h2k.trans hk0),
            stableVal_mul ha' hb', stableVal_modByMonic_eq_add h ha hb, min_self]
    _ ≤ v i₀ (a * b - a * b %ₘ Q) := (v i₀).map_sub _ _
    _ = stableVal v (a * b /ₘ Q) + v i₀ Q := by
          rw [← eq_sub_of_add_eq' (Polynomial.modByMonic_add_div (a * b) Q),
            (v i₀).map_mul, add_comm, h₃ i₀ h30]
    _ ≤ stableVal v (a * b /ₘ Q) + γ := add_le_add_right (h.2.2.2 i₀).le _
end Build

variable [Nonempty ι]
private lemma exists_tail_expansionCoeff {v : ι → AddValuation R[X] (WithTop Γ)} {Q : R[X]}
    {γ : WithTop Γ} (h : IsLimitAugmentationData v Q γ) (f : R[X]) :
    ∃ i₀ : ι, ∀ k ≤ expansionDeg Q f, ∀ i : ι, i₀ ≤ i →
      v i (expansionCoeff Q f k) = stableVal v (expansionCoeff Q f k) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_ge_eq_stableVal_finset
    ((Finset.range (expansionDeg Q f + 1)).image (expansionCoeff Q f)) fun p hp ↦
      let ⟨k, _, hk⟩ := Finset.mem_image.mp hp
      hk ▸ h.2.1.2.2 _ (Polynomial.degree_expansionCoeff_lt h.2.1.1 h.2.2.1 f k)
  exact ⟨i₀, fun k hk i hi ↦ hi₀ _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) i hi⟩

private noncomputable def modVal (v : ι → AddValuation R[X] (WithTop Γ)) (Q : R[X])
    (γ : WithTop Γ) (h : IsLimitAugmentationData v Q γ) : AddValuation R[X] (WithTop Γ) :=
  have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  AddValuation.of (fun f ↦ stableVal v (f %ₘ Q))
    (by rw [Polynomial.zero_modByMonic, stableVal_zero])
    (by rw [(Polynomial.modByMonic_eq_self_iff h.2.1.1).mpr
          (by rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree h.2.1.ne_zero]
              exact_mod_cast h.2.2.1), stableVal_one])
    (fun f g ↦ Polynomial.add_modByMonic f g ▸ stableVal_add_ge_min
      (h.2.1.2.2 _ (Polynomial.degree_modByMonic_lt f h.2.1.1))
      (h.2.1.2.2 _ (Polynomial.degree_modByMonic_lt g h.2.1.1))
      (Polynomial.add_modByMonic f g ▸
        h.2.1.2.2 _ (Polynomial.degree_modByMonic_lt (f + g) h.2.1.1)))
    (fun f g ↦ (Polynomial.mul_modByMonic f g Q) ▸ stableVal_modByMonic_eq_add h
      (Polynomial.degree_modByMonic_lt f h.2.1.1) (Polynomial.degree_modByMonic_lt g h.2.1.1))

private lemma modVal_isQAdicWeight (v : ι → AddValuation R[X] (WithTop Γ)) (Q : R[X])
    (γ : WithTop Γ) (h : IsLimitAugmentationData v Q γ) :
    IsQAdicWeight (modVal v Q γ h) Q γ := by
  have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  have hs := fun {p : R[X]} (hp : p.degree < Q.degree) ↦
    (Polynomial.modByMonic_eq_self_iff h.2.1.1).mpr hp
  refine isQAdicWeight_of_mod_div h.2.1.1 h.2.2.1 (fun a b ha hb ↦ ?_) (fun a b ha hb ↦ ?_)
  · change stableVal v ((a * b %ₘ Q) %ₘ Q) = stableVal v (a %ₘ Q) + stableVal v (b %ₘ Q)
    rw [hs (Polynomial.degree_modByMonic_lt _ h.2.1.1), hs ha, hs hb]
    exact stableVal_modByMonic_eq_add h ha hb
  · change stableVal v (a %ₘ Q) + stableVal v (b %ₘ Q) ≤ stableVal v ((a * b /ₘ Q) %ₘ Q) + γ
    rw [hs ha, hs hb, hs (degree_divByMonic_mul_lt h.2.1.1 h.2.2.1 ha hb)]
    exact stableVal_add_le_divByMonic_add h ha hb

/-- **Continuous limit augmentation**: `[v; μ(Q) = γ]`, defined as the $Q$-adic weight valuation
of the remainder valuation `f ↦ stableVal v (f %ₘ Q)`. -/
noncomputable def limitAugmentation (v : ι → AddValuation R[X] (WithTop Γ))
    (Q : R[X]) (γ : WithTop Γ) (h : IsLimitAugmentationData v Q γ) :
    AddValuation R[X] (WithTop Γ) :=
  ofQAdicWeight (modVal v Q γ h) Q γ (modVal_isQAdicWeight v Q γ h)

section LimitAPI
variable {v : ι → AddValuation R[X] (WithTop Γ)} {Q : R[X]} {γ : WithTop Γ}
  (h : IsLimitAugmentationData v Q γ)
theorem limitAugmentation_apply (f : R[X]) :
    limitAugmentation v Q γ h f =
      (Finset.range (expansionDeg Q f + 1)).inf
        (fun j ↦ stableVal v (expansionCoeff Q f j) + j • γ) := by
  have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  rw [limitAugmentation, ofQAdicWeight_apply, Polynomial.weightedMin_def]
  exact Finset.inf_congr rfl fun j _ ↦ by
    change stableVal v (expansionCoeff Q f j %ₘ Q) + j • γ = _
    rw [(Polynomial.modByMonic_eq_self_iff h.2.1.1).mpr
      (Polynomial.degree_expansionCoeff_lt h.2.1.1 h.2.2.1 f j)]

theorem limitAugmentation_le (f : R[X]) (j : ℕ) :
    limitAugmentation v Q γ h f ≤ stableVal v (expansionCoeff Q f j) + j • γ := by
  by_cases hj : j ≤ expansionDeg Q f
  · rw [limitAugmentation_apply]; exact Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [Polynomial.expansionCoeff_eq_zero_of_expansionDeg_lt h.2.1.1 h.2.2.1
      (Nat.lt_of_not_ge hj), stableVal_zero, top_add]; exact le_top

theorem le_limitAugmentation_iff (f : R[X]) (a : WithTop Γ) :
    a ≤ limitAugmentation v Q γ h f ↔
      ∀ j ≤ expansionDeg Q f, a ≤ stableVal v (expansionCoeff Q f j) + j • γ := by
  rw [limitAugmentation_apply, Finset.le_inf_iff]
  exact ⟨fun hle j hj ↦ hle j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    fun hle j hj ↦ hle j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩

/-- On polynomials of degree `< Q.degree`, `limitAugmentation v Q γ h` equals `stableVal v`. -/
theorem limitAugmentation_of_degree_lt {f : R[X]} (hf : f.degree < Q.degree) :
    limitAugmentation v Q γ h f = stableVal v f := by
  have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  rw [limitAugmentation, ofQAdicWeight_of_degree_lt _ _ _ _ hf]
  change stableVal v (f %ₘ Q) = stableVal v f
  rw [(Polynomial.modByMonic_eq_self_iff h.2.1.1).mpr hf]

@[simp] theorem limitAugmentation_self : limitAugmentation v Q γ h Q = γ :=
  ofQAdicWeight_self _ _ _ _

@[simp] theorem limitAugmentation_C (c : R) :
    limitAugmentation v Q γ h (Polynomial.C c) = stableVal v (Polynomial.C c) := by
  have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  refine limitAugmentation_of_degree_lt h (Polynomial.degree_C_le.trans_lt ?_)
  rw [Polynomial.degree_eq_natDegree h.2.1.ne_zero]; exact_mod_cast h.2.2.1

theorem limitAugmentation_comap_C
    (hC : ∀ i j, (v i).comap Polynomial.C = (v j).comap Polynomial.C) (i : ι) :
    (limitAugmentation v Q γ h).comap Polynomial.C = (v i).comap Polynomial.C := by
  ext c; rw [comap_apply, comap_apply, limitAugmentation_C, stableVal_C hC i c]
end LimitAPI

/-- For `γ = ⊤`, `limitAugmentation v Q ⊤ h f` collapses to `stableVal v (f %ₘ Q)`. -/
theorem limitAugmentation_top {v : ι → AddValuation R[X] (WithTop Γ)} {Q : R[X]}
    (ht : IsLimitAugmentationData v Q ⊤) (f : R[X]) :
    limitAugmentation v Q ⊤ ht f = stableVal v (f %ₘ Q) := by
  have : Nontrivial R := nontrivial_of_natDegree_pos ht.2.2.1
  rw [limitAugmentation, ofQAdicWeight_apply, Polynomial.weightedMin_top]
  change stableVal v ((f %ₘ Q) %ₘ Q) = stableVal v (f %ₘ Q)
  rw [(Polynomial.modByMonic_eq_self_iff ht.2.1.1).mpr (Polynomial.degree_modByMonic_lt f ht.2.1.1)]

/-! ### 4. Eventual Truncation Equality, Order Comparison, and Support -/

section TruncationAndOrder
variable {v : ι → AddValuation R[X] (WithTop Γ)} {Q : R[X]} {γ : WithTop Γ}

omit [IsDirectedOrder ι] in
private lemma exists_pair_strict_lt_tail (h : IsLimitAugmentationData v Q γ) {f : R[X]} {k m : ℕ}
    (hkm : k < m) (hk : stableVal v (expansionCoeff Q f k) ≠ ⊤)
    (hm : stableVal v (expansionCoeff Q f m) ≠ ⊤) :
    ∃ ip : ι,
      (∀ i, ip ≤ i → stableVal v (expansionCoeff Q f k) + k • v i Q <
        stableVal v (expansionCoeff Q f m) + m • v i Q) ∨
      (∀ i, ip ≤ i → stableVal v (expansionCoeff Q f m) + m • v i Q <
        stableVal v (expansionCoeff Q f k) + k • v i Q) := by
  by_cases hex : ∃ j₁ : ι, stableVal v (expansionCoeff Q f k) + k • v j₁ Q ≤
      stableVal v (expansionCoeff Q f m) + m • v j₁ Q
  · obtain ⟨j₁, hj₁⟩ := hex
    obtain ⟨j₂, _, hltQ⟩ := (not_isEventuallyStable_iff_forall_exists_lt h.1 Q).mp h.2.1.2.1 j₁
    refine ⟨j₂, Or.inl fun i hi ↦ ?_⟩
    have hq_lt := lt_of_lt_of_le hltQ (h.1 hi Q)
    lift stableVal v (expansionCoeff Q f k) to Γ using hk with ak
    lift stableVal v (expansionCoeff Q f m) to Γ using hm with am
    lift v j₁ Q to Γ using hltQ.ne_top with q1
    lift v i Q to Γ using (lt_of_lt_of_le (h.2.2.2 i) le_top).ne with qi
    simp only [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe,
      WithTop.coe_lt_coe] at hj₁ hq_lt ⊢
    rw [show m = k + (m - k) from (Nat.add_sub_of_le hkm.le).symm, add_nsmul] at hj₁ ⊢
    have hle1 : ak ≤ am + (m - k) • q1 :=
      le_of_add_le_add_right <| hj₁.trans_eq (by rw [add_left_comm, add_comm (k • q1)])
    exact (add_lt_add_left (lt_of_le_of_lt hle1 (add_lt_add_right
      (nsmul_right_strictMono (Nat.sub_pos_of_lt hkm).ne' hq_lt) am)) (k • qi)).trans_eq
      (by rw [add_comm (am + _), add_left_comm])
  · exact let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, Or.inr fun i _ ↦ lt_of_not_ge fun hge ↦ hex ⟨i, hge⟩⟩

/-- **Dominant term theorem**: if some $Q$-adic digit of `f` has finite `stableVal`, a single
index `l ≤ expansionDeg Q f` strictly minimizes `k ↦ stableVal v (expansionCoeff Q f k) + k • v i Q`
for all `i ≥ i₀`, giving `truncation (v i) Q f = v i f = stableVal v f_l + l • v i Q`. -/
theorem exists_dominant_expansion_term_of_isLimitAugmentationData
    (h : IsLimitAugmentationData v Q γ) (f : R[X])
    (hfin : ∃ k ≤ expansionDeg Q f, stableVal v (expansionCoeff Q f k) ≠ ⊤) :
    ∃ (l : ℕ) (i₀ : ι), l ≤ expansionDeg Q f ∧ stableVal v (expansionCoeff Q f l) ≠ ⊤ ∧
      (∀ k ≤ expansionDeg Q f, k ≠ l → ∀ i : ι, i₀ ≤ i →
        stableVal v (expansionCoeff Q f l) + l • v i Q <
          stableVal v (expansionCoeff Q f k) + k • v i Q) ∧
      ∀ i : ι, i₀ ≤ i → truncation (v i) Q f = v i f ∧
        v i f = stableVal v (expansionCoeff Q f l) + l • v i Q := by
  classical
  let r := expansionDeg Q f; obtain ⟨i₁, hi₁⟩ := exists_tail_expansionCoeff h f
  let c (k : ℕ) := stableVal v (expansionCoeff Q f k)
  let finIdx := (Finset.range (r + 1)).filter fun k ↦ c k ≠ ⊤
  have hne_fin : finIdx.Nonempty := let ⟨k, hk, hkne⟩ := hfin
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hkne⟩⟩
  let cmp (p : ℕ × ℕ) (ip : ι) : Prop :=
    (∀ i, ip ≤ i → c p.1 + p.1 • v i Q < c p.2 + p.2 • v i Q) ∨
    (∀ i, ip ≤ i → c p.2 + p.2 • v i Q < c p.1 + p.1 • v i Q)
  obtain ⟨i₂, hi₂⟩ := exists_common_bound_finset ((finIdx ×ˢ finIdx).filter fun p ↦ p.1 < p.2) cmp
    (fun _ _ _ _ hle hor ↦ hor.imp (fun h1 i hi ↦ h1 i (hle.trans hi))
      (fun h2 i hi ↦ h2 i (hle.trans hi)))
    (fun p hp ↦
      let ⟨hpm, hlt⟩ := Finset.mem_filter.mp hp; let ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm
      exists_pair_strict_lt_tail h hlt (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2)
  obtain ⟨i₀, h10, h20⟩ := exists_ge_ge i₁ i₂
  obtain ⟨l, hl_mem, hl_min⟩ := Finset.exists_min_image finIdx (fun k ↦ c k + k • v i₀ Q) hne_fin
  obtain ⟨hl_rng, hl_ne⟩ := Finset.mem_filter.mp hl_mem
  have hl_le : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl_rng)
  have hstrict : ∀ k ≤ r, k ≠ l → ∀ i : ι, i₀ ≤ i → c l + l • v i Q < c k + k • v i Q :=
    fun k hk hkl i hi ↦ by
      by_cases hk_top : c k = ⊤
      · rw [hk_top, top_add, lt_top_iff_ne_top]
        exact WithTop.add_ne_top.mpr ⟨hl_ne, by
          lift v i Q to Γ using (lt_of_lt_of_le (h.2.2.2 i) le_top).ne with qi
          rw [← WithTop.coe_nsmul]; exact WithTop.coe_ne_top⟩
      · have hkm : k ∈ finIdx :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hk_top⟩
        rcases lt_or_gt_of_ne hkl with hlt | hlt
        · exact (hi₂ (k, l) (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hkm, hl_mem⟩, hlt⟩)).elim
            (fun h1 ↦ ((h1 i₀ h20).not_ge (hl_min k hkm)).elim) (fun h2 ↦ h2 i (h20.trans hi))
        · exact (hi₂ (l, k) (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hl_mem, hkm⟩, hlt⟩)).elim
            (fun h1 ↦ h1 i (h20.trans hi)) (fun h2 ↦ ((h2 i₀ h20).not_ge (hl_min k hkm)).elim)
  refine ⟨l, i₀, hl_le, hl_ne, hstrict, fun i hi ↦ ?_⟩
  have hdig : ∀ k ≤ r, v i (expansionCoeff Q f k) = stableVal v (expansionCoeff Q f k) :=
    fun k hk ↦ hi₁ k hk i (h10.trans hi)
  have htrunc : truncation (v i) Q f = v i f :=
    truncation_def (v i) Q f ▸ Polynomial.weightedMin_eq_val_of_expansion_sum h.2.1.1 h.2.2.1
      (v i) f hl_le fun k hk hkl ↦ by rw [hdig l hl_le, hdig k hk]; exact hstrict k hk hkl i hi
  refine ⟨htrunc, le_antisymm ?_ ?_⟩
  · rw [← htrunc, truncation_def, ← hdig l hl_le]
    exact Polynomial.weightedMin_le h.2.1.1 h.2.2.1 (v i) (v i Q) f l
  · rw [← htrunc, truncation_def, Polynomial.le_weightedMin_iff]; intro k hk; rw [hdig k hk]
    exact if hkl : k = l then hkl ▸ le_rfl else (hstrict k hk hkl i hi).le

/-- **Eventual truncation equality**: `truncation (v i) Q f = v i f` on a tail `{i | i₀ ≤ i}`. -/
theorem eventually_truncation_eq_of_isLimitAugmentationData (h : IsLimitAugmentationData v Q γ)
    (f : R[X]) : ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → truncation (v i) Q f = v i f := by
  by_cases hfin : ∃ k ≤ expansionDeg Q f, stableVal v (expansionCoeff Q f k) ≠ ⊤
  · obtain ⟨_, i₀, _, _, _, hi₀⟩ :=
      exists_dominant_expansion_term_of_isLimitAugmentationData h f hfin
    exact ⟨i₀, fun i hi ↦ (hi₀ i hi).1⟩
  · push Not at hfin; obtain ⟨i₀, hi₀⟩ := exists_tail_expansionCoeff h f
    refine ⟨i₀, fun i hi ↦ ?_⟩
    have htop : truncation (v i) Q f = ⊤ := by
      rw [truncation_def, top_le_iff.symm, Polynomial.le_weightedMin_iff]
      intro k hk; rw [hi₀ k hk i hi, hfin k hk, top_add]
    exact htop.trans (top_unique (htop ▸ truncation_le (v i) h.2.1.1 h.2.2.1 f)).symm

/-- Every valuation in the chain is bounded above by `limitAugmentation v Q γ h`. -/
theorem le_limitAugmentation (h : IsLimitAugmentationData v Q γ) (i : ι) :
    v i ≤ limitAugmentation v Q γ h := le_def.mpr fun f ↦ by
  obtain ⟨i₀, hi₀⟩ := eventually_truncation_eq_of_isLimitAugmentationData h f
  obtain ⟨j, hij, h0j⟩ := exists_ge_ge i i₀
  calc v i f ≤ v j f := h.1 hij f
    _ = truncation (v j) Q f := (hi₀ j h0j).symm
    _ ≤ limitAugmentation v Q γ h f := by
        rw [truncation_def, le_limitAugmentation_iff]; intro k hk
        exact (Polynomial.weightedMin_le_of_le_expansionDeg (v j) Q (v j Q) f hk).trans
          (add_le_add (le_stableVal_of_monotone h.1 j _) (nsmul_le_nsmul_right (h.2.2.2 j).le k))

/-- Every valuation in the chain lies strictly below `limitAugmentation v Q γ h`. -/
theorem lt_limitAugmentation (h : IsLimitAugmentationData v Q γ) (i : ι) :
    v i < limitAugmentation v Q γ h :=
  lt_def.mpr ⟨le_limitAugmentation h i, Q, by rw [limitAugmentation_self]; exact h.2.2.2 i⟩

/-- On every eventually stable `f`, `limitAugmentation v Q γ h f = stableVal v f`. -/
theorem limitAugmentation_of_isEventuallyStable (h : IsLimitAugmentationData v Q γ) {f : R[X]}
    (hf : IsEventuallyStable v f) : limitAugmentation v Q γ h f = stableVal v f :=
  le_antisymm ((limitAugmentation_le h f 0).trans_eq (by
      rw [Polynomial.expansionCoeff_zero, zero_nsmul, add_zero,
        stableVal_modByMonic_eq_of_isEventuallyStable h hf]))
    (let ⟨i₀, hi₀⟩ := exists_forall_ge_eq_stableVal hf; hi₀ i₀ le_rfl ▸ le_limitAugmentation h i₀ f)

/-- Support formula for `limitAugmentation v Q ⊤ h` assuming no nonzero polynomial of degree
`< Q.degree` has `stableVal = ⊤`. -/
theorem limitAugmentation_supp_of_eq_top_of_ne_top (h : IsLimitAugmentationData v Q γ)
    (hγ : γ = ⊤) (hfin : ∀ g : R[X], g.degree < Q.degree → stableVal v g = ⊤ → g = 0) :
    (limitAugmentation v Q γ h).supp = Ideal.span {Q} := by
  subst hγ; have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  ext f; rw [mem_supp_iff, limitAugmentation_top h, Ideal.mem_span_singleton,
    ← Polynomial.modByMonic_eq_zero_iff_dvd h.2.1.1]
  exact ⟨fun ht ↦ hfin _ (Polynomial.degree_modByMonic_lt f h.2.1.1) ht,
    fun h0 ↦ by rw [h0, stableVal_zero]⟩
end TruncationAndOrder

/-! ### 5. Graded-Ring Primality and Minimality of `initialForm Q` -/

private lemma mul_apply_min' {R' : Type*} [CommRing R'] (v : AddValuation R' (WithTop Γ))
    [∀ θ (x : GradedPiece v θ), Decidable (x ≠ 0)] {a b : GradedRing v}
    (ha : a.support.Nonempty) (hb : b.support.Nonempty) :
    (a * b) (a.support.min' ha + b.support.min' hb) =
      gradedMul v _ _ (a (a.support.min' ha)) (b (b.support.min' hb)) := by
  set α := a.support.min' ha; set β := b.support.min' hb
  have hα := Finset.min'_mem _ ha; have hβ := Finset.min'_mem _ hb
  have hu : ∀ i ∈ a.support, ∀ j ∈ b.support, i + j = α + β → i = α ∧ j = β := fun i hi j hj e ↦
    ⟨by by_contra h; exact (add_lt_add_of_lt_of_le (lt_of_le_of_ne (Finset.min'_le _ i hi)
        (Ne.symm h)) (Finset.min'_le _ j hj)).ne' e,
     by by_contra h; exact (add_lt_add_of_le_of_lt (Finset.min'_le _ i hi)
        (lt_of_le_of_ne (Finset.min'_le _ j hj) (Ne.symm h))).ne' e⟩
  conv_lhs => rw [← DFinsupp.sum_single (f := a), ← DFinsupp.sum_single (f := b)]
  change ((∑ i ∈ a.support, DirectSum.of (GradedPiece v) i (a i)) *
      (∑ j ∈ b.support, DirectSum.of (GradedPiece v) j (b j))) (α + β) = _
  rw [Finset.sum_mul_sum]; simp_rw [of_mul_of v, DirectSum.sum_apply]
  rw [Finset.sum_eq_single α _ (fun h ↦ absurd hα h),
    Finset.sum_eq_single β _ (fun h ↦ absurd hβ h)]
  · exact DirectSum.of_eq_same (α + β) _
  · exact fun j hj hjb ↦ DirectSum.of_eq_of_ne (α + j) _ _ fun e ↦ hjb (hu α hα j hj e.symm).2
  · exact fun i hi hia ↦ Finset.sum_eq_zero fun j hj ↦
      DirectSum.of_eq_of_ne (i + j) _ _ fun e ↦ hia (hu i hi j hj e.symm).1

private lemma dvd_gradedComponent_of_dvd_of_homogeneous {R' : Type*} [CommRing R']
    (v : AddValuation R' (WithTop Γ)) {γ₀ : Γ} {p₀ : GradedPiece v γ₀} {z : GradedRing v}
    (hdvd : DirectSum.of (GradedPiece v) γ₀ p₀ ∣ z) (θ : Γ) :
    DirectSum.of (GradedPiece v) γ₀ p₀ ∣ DirectSum.of (GradedPiece v) θ (z θ) := by
  have hmul : ∀ c : GradedRing v, (DirectSum.of (GradedPiece v) γ₀ p₀ * c) θ =
      (DirectSum.of (GradedPiece v) γ₀ p₀ *
        DirectSum.of (GradedPiece v) (θ - γ₀) (c (θ - γ₀))) θ := fun c ↦ by
    induction c using DirectSum.induction_on with
    | zero => simp
    | of δ x =>
      rw [of_mul_of v, of_mul_of v]; by_cases h : δ = θ - γ₀
      · subst h; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne (γ₀ + δ) θ _ (fun e ↦ h (eq_sub_of_add_eq' e.symm)),
          DirectSum.of_eq_of_ne δ (θ - γ₀) x (Ne.symm h),
          (gradedMul v γ₀ (θ - γ₀) p₀).map_zero,
          (DirectSum.of (GradedPiece v) (γ₀ + (θ - γ₀))).map_zero, DFinsupp.zero_apply]
    | add c₁ c₂ ih₁ ih₂ =>
      rw [mul_add, DFinsupp.add_apply, ih₁, ih₂, DFinsupp.add_apply,
        (DirectSum.of (GradedPiece v) (θ - γ₀)).map_add, mul_add, DFinsupp.add_apply]
  rcases hdvd with ⟨c, rfl⟩
  refine ⟨DirectSum.of (GradedPiece v) (θ - γ₀) (c (θ - γ₀)), ?_⟩; ext δ
  by_cases hδ : δ = θ
  · rcases hδ with rfl; rw [DirectSum.of_eq_same, hmul c]
  · rw [DirectSum.of_eq_of_ne θ δ _ hδ, of_mul_of v,
      DirectSum.of_eq_of_ne (γ₀ + (θ - γ₀)) δ _ (by rwa [add_sub_cancel])]

/-- **Graded primality criterion**: if `initialForm v q` is nonzero, not a unit, and prime on
initial forms, then `Prime (initialForm v q)` holds in `GradedRing v`. -/
theorem prime_initialForm_of_forall_mul_dvd {R' : Type*} [CommRing R']
    (v : AddValuation R' (WithTop Γ)) {q : R'} (hq_top : v q ≠ ⊤)
    (hq_unit : ¬ IsUnit (initialForm v q))
    (hmul : ∀ f g : R', initialForm v q ∣ initialForm v (f * g) →
      initialForm v q ∣ initialForm v f ∨ initialForm v q ∣ initialForm v g) :
    Prime (initialForm v q) := by
  classical
  refine ⟨(initialForm_ne_zero_iff v q).mpr hq_top, hq_unit, fun a b hdvd ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨γ₀, hqγ⟩ := WithTop.ne_top_iff_exists.mp hq_top
  let of := DirectSum.of (GradedPiece v)
  have hp_eq : initialForm v q = of γ₀ (gradedPieceMk v q (le_of_eq hqγ)) :=
    initialForm_of_eq_coe v hqγ.symm
  let p (z : GradedRing v) (θ : Γ) : Prop := initialForm v q ∣ of θ (z θ)
  let sD (z : GradedRing v) : GradedRing v := DFinsupp.filter (p z) z
  let sR (z : GradedRing v) : GradedRing v := DFinsupp.filter (fun θ ↦ ¬ p z θ) z
  have hsplit : ∀ z, sD z + sR z = z := fun z ↦ DFinsupp.filter_add_filter_not z (p z)
  have hdvdD : ∀ z, initialForm v q ∣ sD z := fun z ↦ by
    rw [← DFinsupp.sum_single (f := sD z)]; refine Finset.dvd_sum fun θ _ ↦ ?_
    change initialForm v q ∣ of θ (if p z θ then z θ else 0)
    split_ifs with hp; · exact hp
    · rw [(of θ).map_zero]; exact dvd_zero _
  have hR_ne : ∀ z, ¬ (initialForm v q ∣ z) → (sR z).support.Nonempty := fun z hnz ↦
    Finset.nonempty_iff_ne_empty.mpr <| mt DFinsupp.support_eq_empty.mp fun h0 ↦
      hnz (by rw [← hsplit z, h0, add_zero]; exact hdvdD z)
  set da := sD a; set a' := sR a; set db := sD b; set b' := sR b
  have ha := hsplit a; have hb := hsplit b
  have hdvdR : initialForm v q ∣ a' * b' := by
    rw [show a' * b' = a * b - da * b - a' * db by rw [← ha, ← hb]; ring]
    exact dvd_sub (dvd_sub hdvd (dvd_mul_of_dvd_left (hdvdD a) b))
      (dvd_mul_of_dvd_right (hdvdD b) _)
  have ha_ne := hR_ne a hnot.1; have hb_ne := hR_ne b hnot.2
  set α := a'.support.min' ha_ne; set β := b'.support.min' hb_ne
  have hnd : ∀ z θ, sR z θ ≠ 0 → ¬ (initialForm v q ∣ of θ (sR z θ)) := fun z θ hmem ↦ by
    by_cases hp : p z θ
    · exact absurd (by simp [sR, hp] : sR z θ = 0) hmem
    · rw [show sR z θ = z θ by simp [sR, hp]]; exact hp
  have hα_nd := hnd a α ((DFinsupp.mem_support_iff (f := a')).mp (Finset.min'_mem _ ha_ne))
  have hβ_nd := hnd b β ((DFinsupp.mem_support_iff (f := b')).mp (Finset.min'_mem _ hb_ne))
  have hprod : initialForm v q ∣ of α (a' α) * of β (b' β) := by
    change initialForm v q ∣
      DirectSum.of (GradedPiece v) α (a' α) * DirectSum.of (GradedPiece v) β (b' β)
    rw [of_mul_of v, ← mul_apply_min' v ha_ne hb_ne, hp_eq]
    exact dvd_gradedComponent_of_dvd_of_homogeneous v (hp_eq ▸ hdvdR) (α + β)
  obtain ⟨f, hf⟩ := exists_initialForm_eq_of_isHomogeneous v (isHomogeneous_of v α (a' α))
  obtain ⟨g, hg⟩ := exists_initialForm_eq_of_isHomogeneous v (isHomogeneous_of v β (b' β))
  rw [show of α (a' α) = initialForm v f from hf.symm,
    show of β (b' β) = initialForm v g from hg.symm, ← initialForm_mul v] at hprod
  exact (hmul f g hprod).elim (fun hfa ↦ hα_nd (hf ▸ hfa)) (fun hgb ↦ hβ_nd (hg ▸ hgb))

section GradedLimitAPI
variable {v : ι → AddValuation R[X] (WithTop Γ)} {Q : R[X]} {γ : WithTop Γ}
  (h : IsLimitAugmentationData v Q γ)

/-- Exact characterization of divisibility by `initialForm (limitAugmentation v Q γ h) Q`. -/
theorem dvd_initialForm_limitAugmentation_iff (f : R[X]) :
    initialForm (limitAugmentation v Q γ h) Q ∣ initialForm (limitAugmentation v Q γ h) f ↔
      limitAugmentation v Q γ h f = ⊤ ∨
        limitAugmentation v Q γ h f < limitAugmentation v Q γ h (f %ₘ Q) := by
  set μ := limitAugmentation v Q γ h; have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  rw [dvd_initialForm_iff μ Q f]
  refine or_congr_right ⟨fun ⟨z, hz⟩ ↦ lt_of_lt_of_le hz ?_, fun hlt ↦ ⟨f /ₘ Q, by
      rwa [(eq_sub_of_add_eq (Polynomial.modByMonic_add_div f Q)).symm]⟩⟩
  have hmod : (f - Q * z) %ₘ Q = f %ₘ Q := by
    rw [Polynomial.sub_modByMonic, mul_comm Q z, Polynomial.mul_self_modByMonic h.2.1.1, sub_zero]
  rw [limitAugmentation_of_degree_lt h (Polynomial.degree_modByMonic_lt f h.2.1.1), ← hmod]
  simpa [Polynomial.expansionCoeff_zero] using limitAugmentation_le h (f - Q * z) 0

theorem not_dvd_initialForm_limitAugmentation_of_degree_lt {f : R[X]}
    (hdeg : f.degree < Q.degree) (hf_ne : limitAugmentation v Q γ h f ≠ ⊤) :
    ¬ (initialForm (limitAugmentation v Q γ h) Q ∣
      initialForm (limitAugmentation v Q γ h) f) := by
  have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  rw [dvd_initialForm_limitAugmentation_iff h f,
    (Polynomial.modByMonic_eq_self_iff h.2.1.1).mpr hdeg]; push Not; exact ⟨hf_ne, le_rfl⟩

/-- **Degree minimality of `Q`**: `μ f ≠ ⊤` and `initialForm μ Q ∣ initialForm μ f` imply
`Q.natDegree ≤ f.natDegree`. -/
theorem natDegree_le_of_dvd_initialForm_limitAugmentation {f : R[X]}
    (hf_ne : limitAugmentation v Q γ h f ≠ ⊤)
    (hdvd : initialForm (limitAugmentation v Q γ h) Q ∣
      initialForm (limitAugmentation v Q γ h) f) : Q.natDegree ≤ f.natDegree := by
  have hf0 : f ≠ 0 := fun h0 ↦ hf_ne (h0 ▸ (limitAugmentation v Q γ h).map_zero)
  by_contra hlt; exact not_dvd_initialForm_limitAugmentation_of_degree_lt h
    (by rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree h.2.1.ne_zero,
      Nat.cast_lt]; omega) hf_ne hdvd

/-- **Primality of `initialForm Q`**: when `γ < ⊤`,
`initialForm (limitAugmentation v Q γ h) Q` is prime in
`GradedRing (limitAugmentation v Q γ h)`. -/
theorem prime_initialForm_limitAugmentation_of_lt_top (hγ : γ < ⊤) :
    Prime (initialForm (limitAugmentation v Q γ h) Q) := by
  set μ := limitAugmentation v Q γ h; have : Nontrivial R := nontrivial_of_natDegree_pos h.2.2.1
  have h1deg : (1 : R[X]).degree < Q.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree h.2.1.ne_zero]; exact_mod_cast h.2.2.1
  refine prime_initialForm_of_forall_mul_dvd μ (by rw [limitAugmentation_self h]; exact hγ.ne)
    (fun hu ↦ not_dvd_initialForm_limitAugmentation_of_degree_lt h h1deg
      (by rw [μ.map_one]; exact WithTop.coe_ne_top)
      (by rw [initialForm_one μ]; exact hu.dvd))
    fun f g hdvd ↦ ?_
  by_contra hnot; push Not at hnot; obtain ⟨hf_nd, hg_nd⟩ := hnot
  rw [dvd_initialForm_limitAugmentation_iff h f] at hf_nd
  rw [dvd_initialForm_limitAugmentation_iff h g] at hg_nd; push Not at hf_nd hg_nd
  have hle_mod : ∀ p : R[X], μ p ≤ μ (p %ₘ Q) := fun p ↦ by
    rw [limitAugmentation_of_degree_lt h (Polynomial.degree_modByMonic_lt p h.2.1.1)]
    simpa [Polynomial.expansionCoeff_zero] using limitAugmentation_le h p 0
  have hfg_mod : μ ((f * g) %ₘ Q) = μ (f * g) := by
    rw [Polynomial.mul_modByMonic,
      limitAugmentation_of_degree_lt h (Polynomial.degree_modByMonic_lt _ h.2.1.1),
      stableVal_modByMonic_eq_add h (Polynomial.degree_modByMonic_lt f h.2.1.1)
        (Polynomial.degree_modByMonic_lt g h.2.1.1),
      ← limitAugmentation_of_degree_lt h (Polynomial.degree_modByMonic_lt f h.2.1.1),
      ← limitAugmentation_of_degree_lt h (Polynomial.degree_modByMonic_lt g h.2.1.1),
      ← le_antisymm (hle_mod f) hf_nd.2, ← le_antisymm (hle_mod g) hg_nd.2, μ.map_mul]
  rw [dvd_initialForm_limitAugmentation_iff h (f * g)] at hdvd
  exact hdvd.elim (fun ht ↦ WithTop.add_ne_top.mpr ⟨hf_nd.1, hg_nd.1⟩ (μ.map_mul f g ▸ ht))
    (fun hlt ↦ lt_irrefl _ (hfg_mod ▸ hlt))
end GradedLimitAPI
end LimitAugmentation

section LimitAugmentationField
variable {ι K Γ : Type*} [Preorder ι] [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : ι → AddValuation K[X] (WithTop Γ)} {Q : K[X]} {γ : WithTop Γ}

/-- Over a field `K`, every valuation `v i` in a limit augmentation datum is automatically Krull. -/
theorem isKrull_of_isLimitAugmentationData (h : IsLimitAugmentationData v Q γ) (i : ι) :
    (v i).IsKrull := by
  by_contra hnot
  obtain ⟨j, hij, hlt⟩ := (not_isEventuallyStable_iff_forall_exists_lt h.1 Q).mp h.2.1.2.1 i
  exact hlt.ne (congrArg (fun w : AddValuation K[X] (WithTop Γ) ↦ w Q)
    (eq_of_le_of_not_isKrull hnot (h.1 hij)))

theorem stableVal_ne_top_of_degree_lt (h : IsLimitAugmentationData v Q γ) {g : K[X]}
    (hg0 : g ≠ 0) (hg : g.degree < Q.degree) : stableVal v g ≠ ⊤ :=
  let ⟨i₀, hi₀⟩ := exists_forall_ge_eq_stableVal (h.2.1.2.2 g hg)
  hi₀ i₀ le_rfl ▸ (isKrull_iff_forall_ne_top (v i₀)).mp
    (isKrull_of_isLimitAugmentationData h i₀) g hg0

variable [IsDirectedOrder ι] [Nonempty ι]
/-- Over a field `K`, `limitAugmentation v Q γ h` is Krull whenever `γ < ⊤`. -/
theorem limitAugmentation_isKrull_of_lt_top (h : IsLimitAugmentationData v Q γ) (hγ : γ < ⊤) :
    (limitAugmentation v Q γ h).IsKrull := by
  rw [isKrull_iff_forall_ne_top]; intro f hf0 htop; let r := expansionDeg Q f
  have hr_ne : r • γ ≠ ⊤ := by
    lift γ to Γ using hγ.ne; rw [← WithTop.coe_nsmul]; exact WithTop.coe_ne_top
  exact WithTop.add_ne_top.mpr ⟨stableVal_ne_top_of_degree_lt h
      (Polynomial.expansionCoeff_expansionDeg_ne_zero h.2.1.1 h.2.2.1 hf0)
      (Polynomial.degree_expansionCoeff_lt h.2.1.1 h.2.2.1 f r), hr_ne⟩
    (top_le_iff.mp (htop ▸ limitAugmentation_le h f r))

/-- Over a field `K`, when `γ = ⊤` the support ideal of `limitAugmentation v Q γ h` is `(Q)`. -/
theorem limitAugmentation_supp_of_eq_top (h : IsLimitAugmentationData v Q γ) (hγ : γ = ⊤) :
    (limitAugmentation v Q γ h).supp = Ideal.span {Q} :=
  limitAugmentation_supp_of_eq_top_of_ne_top h hγ fun g hg htop ↦
    not_not.mp fun hg0 ↦ stableVal_ne_top_of_degree_lt h (g := g) hg0 hg htop
end LimitAugmentationField

/-! ### 6. Non-Vacuity and Sharpness Witnesses over `ℚ[X]` -/

section Witnesses
private noncomputable def ratTrivialValQ : AddValuation ℚ (WithTop ℚ) :=
  AddValuation.of (fun x : ℚ ↦ if x = 0 then (⊤ : WithTop ℚ) else 0) (by simp) (by simp)
    (fun x y ↦ by by_cases hx : x = 0; · by_cases hy : y = 0 <;> simp [hx, hy]
                  by_cases hxy : x + y = 0 <;> simp [hx, hxy])
    (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy])

private noncomputable def ratLinearChain (w : ℕ → ℚ) (n : ℕ) : AddValuation ℚ[X] (WithTop ℚ) :=
  linearExtension ratTrivialValQ 0 (w n : WithTop ℚ)

private lemma ratLinearChain_X (w : ℕ → ℚ) (n : ℕ) :
    ratLinearChain w n Polynomial.X = (w n : WithTop ℚ) := by
  simpa [ratLinearChain] using linearExtension_self ratTrivialValQ 0 (w n : WithTop ℚ)

private lemma ratLinearChain_strictMono {w : ℕ → ℚ} (hw : StrictMono w) :
    StrictMono (ratLinearChain w) := fun m n hmn ↦
  lt_def.mpr ⟨fun f ↦ by
    change linearExtension ratTrivialValQ 0 _ f ≤ linearExtension ratTrivialValQ 0 _ f
    rw [linearExtension_apply, linearExtension_apply]
    exact Polynomial.weightedMin_mono _ _ (WithTop.coe_le_coe.mpr (hw hmn).le) f,
    Polynomial.X, by rw [ratLinearChain_X, ratLinearChain_X, WithTop.coe_lt_coe]; exact hw hmn⟩

private lemma ratLinearChain_isMinimalUnstable_X {w : ℕ → ℚ} (hw : StrictMono w) :
    IsMinimalUnstable (ratLinearChain w) Polynomial.X := by
  refine ⟨Polynomial.monic_X, fun ⟨n₀, hn₀⟩ ↦ ?_, fun g hg ↦ ?_⟩
  · have h := hn₀ (n₀ + 1) (Nat.le_succ n₀)
    rw [ratLinearChain_X, ratLinearChain_X, WithTop.coe_inj] at h
    exact (hw (Nat.lt_succ_self n₀)).ne' h
  · have hg0 : g.degree ≤ 0 := by
      cases hdeg : g.degree with
      | bot => exact bot_le
      | coe d => rw [hdeg, Polynomial.degree_X] at hg
                 obtain rfl : d = 0 := Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hg); exact le_rfl
    rw [Polynomial.eq_C_of_degree_le_zero hg0]; exact ⟨0, fun n _ ↦ by simp [ratLinearChain]⟩

/-- Non-vacuity witness for `limitAugmentation` at `γ = ⊤` on `ℚ[X]` (valued in `WithTop ℚ`). -/
theorem exists_isLimitAugmentationData_top_rat :
    ∃ (v : ℕ → AddValuation ℚ[X] (WithTop ℚ)) (h : IsLimitAugmentationData v Polynomial.X ⊤),
      StrictMono v ∧ (∀ n : ℕ, v n < limitAugmentation v Polynomial.X ⊤ h) ∧
      (limitAugmentation v Polynomial.X ⊤ h).supp = Ideal.span {Polynomial.X} := by
  have hw : StrictMono (fun n : ℕ ↦ (n : ℚ)) := fun _ _ hmn ↦ Nat.cast_lt.mpr hmn
  have hm := ratLinearChain_strictMono hw
  have hd := isLimitAugmentationData_of_isMinimalUnstable (γ := ⊤) hm.monotone
    (ratLinearChain_isMinimalUnstable_X hw)
    fun n ↦ by rw [ratLinearChain_X]; exact WithTop.coe_lt_top _
  exact ⟨_, hd, hm, lt_limitAugmentation hd, limitAugmentation_supp_of_eq_top hd rfl⟩

/-- Non-vacuity witness for `limitAugmentation` at finite `γ = 1 < ⊤` on `ℚ[X]`. -/
theorem exists_isLimitAugmentationData_lt_top_rat :
    ∃ (v : ℕ → AddValuation ℚ[X] (WithTop ℚ))
      (h : IsLimitAugmentationData v Polynomial.X (1 : WithTop ℚ)),
      StrictMono v ∧ (∀ n : ℕ, v n < limitAugmentation v Polynomial.X (1 : WithTop ℚ) h) ∧
      (limitAugmentation v Polynomial.X (1 : WithTop ℚ) h).IsKrull ∧
      Prime (initialForm (limitAugmentation v Polynomial.X (1 : WithTop ℚ) h) Polynomial.X) := by
  let w : ℕ → ℚ := fun n ↦ 1 - 1 / ((n : ℚ) + 1)
  have hw : StrictMono w := fun m n hmn ↦ by
    dsimp only [w]; have hm : (0 : ℚ) < (m : ℚ) + 1 := by positivity
    linarith [one_div_lt_one_div_of_lt hm (by exact_mod_cast Nat.add_lt_add_right hmn 1 :
      (m : ℚ) + 1 < (n : ℚ) + 1)]
  have hm := ratLinearChain_strictMono hw
  have hd := isLimitAugmentationData_of_isMinimalUnstable (γ := (1 : WithTop ℚ)) hm.monotone
    (ratLinearChain_isMinimalUnstable_X hw) fun n ↦ by
      rw [ratLinearChain_X, ← WithTop.coe_one, WithTop.coe_lt_coe]; dsimp only [w]
      have : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
      linarith
  exact ⟨_, hd, hm, lt_limitAugmentation hd,
    limitAugmentation_isKrull_of_lt_top hd (WithTop.coe_lt_top 1),
    prime_initialForm_limitAugmentation_of_lt_top hd (WithTop.coe_lt_top 1)⟩

/-- **Sharpness witness for additive stability**: `X + 1` and `-1` both stabilize at `0`, while
`(X + 1) + (-1) = X` is unstable. -/
theorem exists_isEventuallyStable_add_not_stable_rat :
    ∃ (v : ℕ → AddValuation ℚ[X] (WithTop ℚ)) (f g : ℚ[X]),
      IsEventuallyStable v f ∧ IsEventuallyStable v g ∧
      stableVal v f = stableVal v g ∧ ¬ IsEventuallyStable v (f + g) := by
  have hw : StrictMono (fun n : ℕ ↦ (n : ℚ)) := fun _ _ hmn ↦ Nat.cast_lt.mpr hmn
  let v := ratLinearChain (fun n : ℕ ↦ (n : ℚ))
  have ht : ∀ n : ℕ, 1 ≤ n → v n (Polynomial.X + 1) = 0 := fun n hn ↦ by
    have hlt : v n (1 : ℚ[X]) < v n Polynomial.X := by
      rw [(v n).map_one, ratLinearChain_X, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [add_comm, (v n).map_add_eq_of_lt_left hlt, (v n).map_one]
  refine ⟨v, Polynomial.X + 1, -1, ⟨1, fun n hn ↦ (ht n hn).trans (ht 1 le_rfl).symm⟩,
    isEventuallyStable_neg (isEventuallyStable_one v),
    by rw [stableVal_eq_of_ge ht, stableVal_neg, stableVal_one], ?_⟩
  rw [show (Polynomial.X + 1 : ℚ[X]) + (-1) = Polynomial.X by ring]
  exact (ratLinearChain_isMinimalUnstable_X hw).2.1
end Witnesses
end PaperLib.AddValuation
