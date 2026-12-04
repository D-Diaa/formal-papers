module

public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.UnramifiedBaseChange

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Twisted Trace Formula Comparison and Stabilized Endoscopic Cancellation

This module develops the combinatorial, Satake-theoretic, and trace-comparison foundations
for the stabilized elliptic trace formula comparison between quasi-split unitary groups
$U_{E/F}(n)$ and twisted general linear groups $(\mathrm{Res}_{E/F} \mathrm{GL}_n, \theta)$:

1. **Elliptic endoscopic groups and Kottwitz-Shelstad coefficients**: ordered proper
   endoscopic splits `ProperEndoscopicSplit n` of cardinality $n - 1$ ($n \ge 1$) and
   unordered proper splits `UnorderedProperSplit n` of cardinality $\lfloor n / 2 \rfloor$,
   Kottwitz-Shelstad coefficients `unitaryEndoscopicCoeff` and `twistedEndoscopicCoeff`,
   the exact ordered-to-unordered symmetrization identity for symmetric endoscopic terms,
   and parity-sign compatibility for endoscopic factors $n_1 + n_2 = n$.
2. **Isobaric direct sum of $\mathrm{GL}_n$ Satake parameters and $L$-factor multiplicativity**:
   `glSatakeDirectSum` combining `GLSatakeParam n₁ S` and `GLSatakeParam n₂ S` into
   `GLSatakeParam (n₁ + n₂) S`, compatibility with contragredient duality and unramified
   twists, exact multiplicativity of inverse $L$-polynomials, and self-duality plus
   $L$-polynomial factorization for endoscopic inert base-change lifts.
3. **Stabilized elliptic trace comparison and strong induction cancellation**: the structure
   `StabilizedTraceComparison` encoding the Kottwitz-Shelstad stabilizations of
   $I_{\mathrm{ell}}^{U(n)}$ and $I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}$, base-case
   identities at $n = 1$, simple trace collapse under vanishing proper endoscopic transfers,
   strong-induction recovery of $S_{\mathrm{ell}}^{U(n)}$ from lower-rank twisted traces,
   cancellation of matching proper endoscopic transfers in the trace comparison difference,
   and a concrete non-vacuous instantiation over $\mathbb{Q}$ verified at ranks $n = 1, 2, 3, 4$.

All results in this module are proved under standard Lean axioms.
-/

public section

open Polynomial
open scoped BigOperators ConjugateSelfDualBaseChange HeckeCosetModule

namespace ConjugateSelfDualBaseChange

/-! ### Section 1: Elliptic endoscopic groups and Kottwitz-Shelstad coefficients -/

section EndoscopicSplits

/-- Proper ordered endoscopic splits $(n_1, n_2)$ of rank $n$ with $n_1, n_2 \ge 1$ and
$n_1 + n_2 = n$, indexing proper elliptic endoscopic groups $U(n_1) \times U(n_2)$ of
$(\mathrm{Res}_{E/F} \mathrm{GL}_n, \theta)$. -/
@[expose]
def ProperEndoscopicSplit (n : ℕ) : Type :=
  { p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = n }

/-- Proper unordered endoscopic splits $(n_1, n_2)$ of rank $n$ with $1 \le n_2 \le n_1$ and
$n_1 + n_2 = n$, indexing proper elliptic endoscopic groups $U(n_1) \times U(n_2)$ of
$U(n)$ up to isomorphism. -/
@[expose]
def UnorderedProperSplit (n : ℕ) : Type :=
  { p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 = n }

namespace ProperEndoscopicSplit

/-- Explicit bijection between `ProperEndoscopicSplit n` and `Fin (n - 1)`. -/
def equivFin (n : ℕ) : ProperEndoscopicSplit n ≃ Fin (n - 1) where
  toFun p := ⟨p.1.1 - 1, by have := p.2; omega⟩
  invFun i := ⟨(i.1 + 1, n - (i.1 + 1)), by have := i.2; omega⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> have := p.2 <;> omega
  right_inv i := by
    apply Fin.ext; simp

instance instDecidableEq (n : ℕ) : DecidableEq (ProperEndoscopicSplit n) :=
  Equiv.decidableEq (equivFin n)

instance instFintype (n : ℕ) : Fintype (ProperEndoscopicSplit n) :=
  Fintype.ofEquiv (Fin (n - 1)) (equivFin n).symm

/-- Swap the two factors $(n_1, n_2) \mapsto (n_2, n_1)$ of an ordered proper split. -/
def swap {n : ℕ} (p : ProperEndoscopicSplit n) : ProperEndoscopicSplit n :=
  ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, by have := p.2.2.2; omega⟩

@[simp, grind =]
theorem swap_fst {n : ℕ} (p : ProperEndoscopicSplit n) : p.swap.1.1 = p.1.2 := (rfl)

@[simp, grind =]
theorem swap_snd {n : ℕ} (p : ProperEndoscopicSplit n) : p.swap.1.2 = p.1.1 := (rfl)

@[simp, grind =]
theorem swap_swap {n : ℕ} (p : ProperEndoscopicSplit n) : p.swap.swap = p := by
  apply Subtype.ext; rfl

/-- Canonical quotient projection $(n_1, n_2) \mapsto (\max(n_1, n_2), \min(n_1, n_2))$
from ordered to unordered proper splits. -/
def toUnordered {n : ℕ} (p : ProperEndoscopicSplit n) : UnorderedProperSplit n :=
  if h : p.1.2 ≤ p.1.1 then
    ⟨(p.1.1, p.1.2), p.2.2.1, h, p.2.2.2⟩
  else
    ⟨(p.1.2, p.1.1), p.2.1, by omega, by have := p.2.2.2; omega⟩

theorem toUnordered_of_le {n : ℕ} {p : ProperEndoscopicSplit n} (h : p.1.2 ≤ p.1.1) :
    p.toUnordered = ⟨(p.1.1, p.1.2), p.2.2.1, h, p.2.2.2⟩ := by
  unfold toUnordered
  exact dite_eq_left_of_eq_true (eq_true h)

theorem toUnordered_of_lt {n : ℕ} {p : ProperEndoscopicSplit n} (h : p.1.1 < p.1.2) :
    p.toUnordered = ⟨(p.1.2, p.1.1), p.2.1, by omega, by have := p.2.2.2; omega⟩ := by
  unfold toUnordered
  exact dite_eq_right_of_eq_false (eq_false (by omega))

theorem fst_lt {n : ℕ} (p : ProperEndoscopicSplit n) : p.1.1 < n := by
  have := p.2; omega

theorem snd_lt {n : ℕ} (p : ProperEndoscopicSplit n) : p.1.2 < n := by
  have := p.2; omega

end ProperEndoscopicSplit

namespace UnorderedProperSplit

/-- Explicit bijection between `UnorderedProperSplit n` and `Fin (n / 2)`. -/
def equivFin (n : ℕ) : UnorderedProperSplit n ≃ Fin (n / 2) where
  toFun p := ⟨p.1.2 - 1, by have := p.2; omega⟩
  invFun i := ⟨(n - (i.1 + 1), i.1 + 1), by have := i.2; omega⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> have := p.2 <;> omega
  right_inv i := by
    apply Fin.ext; simp

instance instDecidableEq (n : ℕ) : DecidableEq (UnorderedProperSplit n) :=
  Equiv.decidableEq (equivFin n)

instance instFintype (n : ℕ) : Fintype (UnorderedProperSplit n) :=
  Fintype.ofEquiv (Fin (n / 2)) (equivFin n).symm

/-- Canonical section embedding an unordered proper split $(n_1, n_2)$ ($n_1 \ge n_2$) into
ordered proper splits. -/
def toProper {n : ℕ} (q : UnorderedProperSplit n) : ProperEndoscopicSplit n :=
  ⟨q.1, by have := q.2; omega, q.2.1, q.2.2.2⟩

@[simp, grind =]
theorem toProper_val {n : ℕ} (q : UnorderedProperSplit n) : q.toProper.1 = q.1 := (rfl)

@[simp, grind =]
theorem toUnordered_toProper {n : ℕ} (q : UnorderedProperSplit n) :
    q.toProper.toUnordered = q := by
  rw [ProperEndoscopicSplit.toUnordered_of_le q.2.2.1]
  exact Subtype.ext rfl

@[simp, grind =]
theorem toUnordered_swap_toProper {n : ℕ} (q : UnorderedProperSplit n) :
    q.toProper.swap.toUnordered = q := by
  rcases eq_or_lt_of_le q.2.2.1 with heq | hlt
  · rw [ProperEndoscopicSplit.toUnordered_of_le (by simp [heq])]
    apply Subtype.ext; apply Prod.ext <;> simp [heq]
  · rw [ProperEndoscopicSplit.toUnordered_of_lt (by simpa using hlt)]
    exact Subtype.ext rfl

end UnorderedProperSplit

/-- The number of proper ordered endoscopic splits of rank $n$ is $n - 1$ (which is $0$ for
$n \le 1$). -/
theorem card_properEndoscopicSplit (n : ℕ) :
    Fintype.card (ProperEndoscopicSplit n) = n - 1 := by
  rw [Fintype.card_congr (ProperEndoscopicSplit.equivFin n), Fintype.card_fin]

/-- The number of proper unordered endoscopic splits of rank $n$ is $\lfloor n / 2 \rfloor$. -/
theorem card_unorderedProperSplit (n : ℕ) :
    Fintype.card (UnorderedProperSplit n) = n / 2 := by
  rw [Fintype.card_congr (UnorderedProperSplit.equivFin n), Fintype.card_fin]

/-- There are no proper endoscopic splits when $n \le 1$. -/
theorem isEmpty_properEndoscopicSplit_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsEmpty (ProperEndoscopicSplit n) :=
  ⟨fun p ↦ by have := p.2; omega⟩

/-- There are no unordered proper endoscopic splits when $n \le 1$. -/
theorem isEmpty_unorderedProperSplit_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsEmpty (UnorderedProperSplit n) :=
  ⟨fun q ↦ by have := q.2; omega⟩

/-- Kottwitz-Shelstad endoscopic coefficient $\iota(U(n), U(n_1) \times U(n_2))$ for
standard endoscopy of $U(n)$: $1$ if $n_2 = 0$, $1/2$ if $n_1 > n_2 \ge 1$, and $1/4$ if
$n_1 = n_2 \ge 1$ (when $n_1 + n_2 = n$, and $0$ otherwise). -/
def unitaryEndoscopicCoeff (n n₁ n₂ : ℕ) : ℚ :=
  if n₁ + n₂ = n then
    if n₂ = 0 then 1
    else if n₂ < n₁ then 1 / 2
    else if n₁ = n₂ then 1 / 4
    else 0
  else 0

theorem unitaryEndoscopicCoeff_def (n n₁ n₂ : ℕ) :
    unitaryEndoscopicCoeff n n₁ n₂ =
      if n₁ + n₂ = n then
        if n₂ = 0 then 1
        else if n₂ < n₁ then 1 / 2
        else if n₁ = n₂ then 1 / 4
        else 0
      else 0 := (rfl)

@[simp, grind =]
theorem unitaryEndoscopicCoeff_principal (n : ℕ) :
    unitaryEndoscopicCoeff n n 0 = 1 := by
  simp [unitaryEndoscopicCoeff_def]

theorem unitaryEndoscopicCoeff_lt {n n₁ n₂ : ℕ} (hadd : n₁ + n₂ = n)
    (h₂ : 1 ≤ n₂) (hlt : n₂ < n₁) :
    unitaryEndoscopicCoeff n n₁ n₂ = 1 / 2 := by
  rw [unitaryEndoscopicCoeff_def]
  have hne : n₂ ≠ 0 := by omega
  simp [hadd, hne, hlt]

theorem unitaryEndoscopicCoeff_eq {n n₁ n₂ : ℕ} (hadd : n₁ + n₂ = n)
    (h₂ : 1 ≤ n₂) (heq : n₁ = n₂) :
    unitaryEndoscopicCoeff n n₁ n₂ = 1 / 4 := by
  subst heq
  rw [unitaryEndoscopicCoeff_def]
  have hne : n₁ ≠ 0 := by omega
  simp [hadd, hne]

/-- Kottwitz-Shelstad twisted endoscopic coefficient
$\iota((\mathrm{GL}_n(E), \theta), U(n_1) \times U(n_2))$: $1/2$ if $n_1 = 0$ or $n_2 = 0$,
and $1/4$ if $n_1, n_2 \ge 1$ (when $n_1 + n_2 = n$, and $0$ otherwise). -/
def twistedEndoscopicCoeff (n n₁ n₂ : ℕ) : ℚ :=
  if n₁ + n₂ = n then
    if n₁ = 0 ∨ n₂ = 0 then 1 / 2 else 1 / 4
  else 0

theorem twistedEndoscopicCoeff_def (n n₁ n₂ : ℕ) :
    twistedEndoscopicCoeff n n₁ n₂ =
      if n₁ + n₂ = n then
        if n₁ = 0 ∨ n₂ = 0 then 1 / 2 else 1 / 4
      else 0 := (rfl)

@[simp, grind =]
theorem twistedEndoscopicCoeff_std (n : ℕ) :
    twistedEndoscopicCoeff n n 0 = 1 / 2 := by
  simp [twistedEndoscopicCoeff_def]

@[simp, grind =]
theorem twistedEndoscopicCoeff_tw (n : ℕ) :
    twistedEndoscopicCoeff n 0 n = 1 / 2 := by
  simp [twistedEndoscopicCoeff_def]

theorem twistedEndoscopicCoeff_proper {n n₁ n₂ : ℕ} (hadd : n₁ + n₂ = n)
    (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    twistedEndoscopicCoeff n n₁ n₂ = 1 / 4 := by
  rw [twistedEndoscopicCoeff_def]
  have h1 : n₁ ≠ 0 := by omega
  have h2 : n₂ ≠ 0 := by omega
  simp [hadd, h1, h2]

theorem twistedEndoscopicCoeff_of_split {n : ℕ} (p : ProperEndoscopicSplit n) :
    twistedEndoscopicCoeff n p.1.1 p.1.2 = 1 / 4 :=
  twistedEndoscopicCoeff_proper p.2.2.2 p.2.1 p.2.2.1

private lemma filter_toUnordered_eq_singleton {n : ℕ} (q : UnorderedProperSplit n)
    (heq : q.1.1 = q.1.2) :
    Finset.univ.filter (fun p : ProperEndoscopicSplit n ↦ p.toUnordered = q) = {q.toProper} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hp
    rcases le_or_gt p.1.2 p.1.1 with h | h
    · rw [ProperEndoscopicSplit.toUnordered_of_le h] at hp
      have hval : (p.1.1, p.1.2) = q.1 := congrArg Subtype.val hp
      exact Subtype.ext hval
    · rw [ProperEndoscopicSplit.toUnordered_of_lt h] at hp
      have hval : (p.1.2, p.1.1) = q.1 := congrArg Subtype.val hp
      have h1 : p.1.2 = q.1.1 := congrArg Prod.fst hval
      have h2 : p.1.1 = q.1.2 := congrArg Prod.snd hval
      omega
  · rintro rfl
    exact q.toUnordered_toProper

private lemma filter_toUnordered_eq_pair {n : ℕ} (q : UnorderedProperSplit n) :
    Finset.univ.filter (fun p : ProperEndoscopicSplit n ↦ p.toUnordered = q) =
      {q.toProper, q.toProper.swap} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hp
    rcases le_or_gt p.1.2 p.1.1 with h | h
    · rw [ProperEndoscopicSplit.toUnordered_of_le h] at hp
      left
      have hval : (p.1.1, p.1.2) = q.1 := congrArg Subtype.val hp
      exact Subtype.ext hval
    · rw [ProperEndoscopicSplit.toUnordered_of_lt h] at hp
      right
      have hval : (p.1.2, p.1.1) = q.1 := congrArg Subtype.val hp
      have h1 : p.1.2 = q.1.1 := congrArg Prod.fst hval
      have h2 : p.1.1 = q.1.2 := congrArg Prod.snd hval
      apply Subtype.ext; apply Prod.ext
      · simp only [ProperEndoscopicSplit.swap_fst, UnorderedProperSplit.toProper_val]; omega
      · simp only [ProperEndoscopicSplit.swap_snd, UnorderedProperSplit.toProper_val]; omega
  · rintro (rfl | rfl)
    · exact q.toUnordered_toProper
    · exact q.toUnordered_swap_toProper

/-- **Ordered-to-unordered symmetrization identity**: for any symmetric function
$F(n_1, n_2) = F(n_2, n_1)$ taking values in a $\mathbb{Q}$-module, summing
$\frac{1}{4} F(n_1, n_2)$ over ordered proper splits equals summing
$\iota(U(n), U(n_1) \times U(n_2)) \, F(n_1, n_2)$ over unordered proper splits. -/
theorem sum_properEndoscopicSplit_eq_sum_unorderedProperSplit {R : Type*}
    [AddCommMonoid R] [Module ℚ R] (n : ℕ) (F : ℕ → ℕ → R)
    (hF : ∀ a b, F a b = F b a) :
    ∑ p : ProperEndoscopicSplit n, (1 / 4 : ℚ) • F p.1.1 p.1.2 =
      ∑ q : UnorderedProperSplit n,
        unitaryEndoscopicCoeff n q.1.1 q.1.2 • F q.1.1 q.1.2 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (ProperEndoscopicSplit n)))
    (t := (Finset.univ : Finset (UnorderedProperSplit n)))
    (g := ProperEndoscopicSplit.toUnordered)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases eq_or_lt_of_le q.2.2.1 with heq | hlt
  · rw [filter_toUnordered_eq_singleton q heq.symm, Finset.sum_singleton,
      unitaryEndoscopicCoeff_eq q.2.2.2 q.2.1 heq.symm]
    rfl
  · have hne : q.toProper ≠ q.toProper.swap := by
      intro h
      have hfst := congrArg (fun p : ProperEndoscopicSplit n ↦ p.1.1) h
      simp only [ProperEndoscopicSplit.swap_fst, UnorderedProperSplit.toProper_val] at hfst
      omega
    rw [filter_toUnordered_eq_pair q, Finset.sum_pair hne,
      unitaryEndoscopicCoeff_lt q.2.2.2 q.2.1 hlt]
    change (1 / 4 : ℚ) • F q.1.1 q.1.2 + (1 / 4 : ℚ) • F q.1.2 q.1.1 =
      (1 / 2 : ℚ) • F q.1.1 q.1.2
    rw [hF q.1.2 q.1.1, ← add_smul]
    norm_num

/-- Specialization of the ordered-to-unordered symmetrization identity to $\mathbb{Q}$-valued
symmetric functions. -/
theorem sum_properEndoscopicSplit_rat (n : ℕ) (F : ℕ → ℕ → ℚ)
    (hF : ∀ a b, F a b = F b a) :
    ∑ p : ProperEndoscopicSplit n, (1 / 4 : ℚ) * F p.1.1 p.1.2 =
      ∑ q : UnorderedProperSplit n,
        unitaryEndoscopicCoeff n q.1.1 q.1.2 * F q.1.1 q.1.2 := by
  simpa only [smul_eq_mul] using
    sum_properEndoscopicSplit_eq_sum_unorderedProperSplit (R := ℚ) n F hF

/-- Total sum of proper unordered Kottwitz-Shelstad coefficients equals $(n - 1) / 4$. -/
theorem sum_unitaryEndoscopicCoeff_unordered (n : ℕ) :
    ∑ q : UnorderedProperSplit n, unitaryEndoscopicCoeff n q.1.1 q.1.2 =
      ((n - 1 : ℕ) : ℚ) / 4 := by
  have hsym := (sum_properEndoscopicSplit_rat n (fun _ _ ↦ (1 : ℚ)) (fun _ _ ↦ rfl)).symm
  simp only [mul_one, Finset.sum_const, Finset.card_univ, card_properEndoscopicSplit,
    nsmul_eq_mul] at hsym
  rw [hsym]
  ring

/-- For any split $n_1 + n_2 = n$, the factor twist sign on the $n_1$-factor equals
$(-1)^{n_2}$. -/
theorem factorTwistSign_eq_neg_one_pow_other {n n₁ n₂ : ℕ} (hadd : n₁ + n₂ = n) :
    factorTwistSign n n₁ = (-1 : ℤˣ) ^ n₂ := by
  rw [factorTwistSign_def]
  have hsub : n - n₁ = n₂ := by omega
  rw [hsub]

/-- Both factors of a proper endoscopic split $(n_1, n_2)$ of $n$, twisted by their respective
factor twist signs `factorTwistSign n n₁` and `factorTwistSign n n₂`, match the target
conjugate self-duality parity sign `conjugateSelfDualSign n`. -/
theorem properEndoscopicSplit_parity_match {n : ℕ} (p : ProperEndoscopicSplit n) :
    conjugateSelfDualSign p.1.1 * (factorTwistSign n p.1.1 : ℤ) = conjugateSelfDualSign n ∧
    conjugateSelfDualSign p.1.2 * (factorTwistSign n p.1.2 : ℤ) = conjugateSelfDualSign n :=
  ⟨conjugateSelfDualSign_mul_factorTwistSign p.2.1 (by have := p.2; omega),
   conjugateSelfDualSign_mul_factorTwistSign p.2.2.1 (by have := p.2; omega)⟩

/-- Parity matching for $\varepsilon$-twisted ($\varepsilon = \pm 1$) base change on both
factors of a proper endoscopic split $(n_1, n_2)$ of $n$. -/
theorem properEndoscopicSplit_twisted_parity_match {n : ℕ} (ε : ℤˣ)
    (p : ProperEndoscopicSplit n) :
    conjugateSelfDualSign p.1.1 * ((ε * factorTwistSign n p.1.1 : ℤˣ) : ℤ) =
      (ε : ℤ) * conjugateSelfDualSign n ∧
    conjugateSelfDualSign p.1.2 * ((ε * factorTwistSign n p.1.2 : ℤˣ) : ℤ) =
      (ε : ℤ) * conjugateSelfDualSign n := by
  obtain ⟨h1, h2⟩ := properEndoscopicSplit_parity_match p
  constructor
  · rw [Units.val_mul, mul_left_comm, h1]
  · rw [Units.val_mul, mul_left_comm, h2]

/-- Exact product identity for the two factor twist signs of a split $n_1 + n_2 = n$:
`factorTwistSign n n₁ * factorTwistSign n n₂ = (-1)^n`. -/
theorem factorTwistSign_mul_factorTwistSign {n n₁ n₂ : ℕ} (hadd : n₁ + n₂ = n) :
    (factorTwistSign n n₁ : ℤ) * (factorTwistSign n n₂ : ℤ) = (-1 : ℤ) ^ n := by
  rw [factorTwistSign_eq_neg_one_pow_other hadd,
    factorTwistSign_eq_neg_one_pow_other (by omega : n₂ + n₁ = n),
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  change (-1 : ℤ) ^ n₂ * (-1 : ℤ) ^ n₁ = (-1 : ℤ) ^ n
  rw [← pow_add, add_comm, hadd]

end EndoscopicSplits

/-! ### Section 2: Isobaric direct sum of `GL_n` Satake parameters and $L$-factors -/

section IsobaricDirectSum

/-- Character-level direct sum $\chi_1 \boxplus \chi_2 : \mathbb{Z}^{n_1 + n_2} \to S^\times$
combining characters on $\mathbb{Z}^{n_1}$ and $\mathbb{Z}^{n_2}$ via `finSumFinEquiv`. -/
def charDirectSum {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (χ₁ : Multiplicative (Fin n₁ → ℤ) →* Sˣ)
    (χ₂ : Multiplicative (Fin n₂ → ℤ) →* Sˣ) :
    Multiplicative (Fin (n₁ + n₂) → ℤ) →* Sˣ :=
  charOfTuple fun i ↦
    Sum.elim (fun j ↦ χ₁ (stdCoweight n₁ j)) (fun k ↦ χ₂ (stdCoweight n₂ k))
      (finSumFinEquiv.symm i)

@[simp, grind =]
theorem charDirectSum_stdCoweight_castAdd {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (χ₁ : Multiplicative (Fin n₁ → ℤ) →* Sˣ)
    (χ₂ : Multiplicative (Fin n₂ → ℤ) →* Sˣ) (j : Fin n₁) :
    charDirectSum χ₁ χ₂ (stdCoweight (n₁ + n₂) (Fin.castAdd n₂ j)) =
      χ₁ (stdCoweight n₁ j) := by
  unfold charDirectSum
  rw [charOfTuple_stdCoweight]
  have h : finSumFinEquiv.symm (Fin.castAdd n₂ j) = Sum.inl j := by
    change finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)) = Sum.inl j
    exact finSumFinEquiv.symm_apply_apply _
  simp [h]

@[simp, grind =]
theorem charDirectSum_stdCoweight_natAdd {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (χ₁ : Multiplicative (Fin n₁ → ℤ) →* Sˣ)
    (χ₂ : Multiplicative (Fin n₂ → ℤ) →* Sˣ) (k : Fin n₂) :
    charDirectSum χ₁ χ₂ (stdCoweight (n₁ + n₂) (Fin.natAdd n₁ k)) =
      χ₂ (stdCoweight n₂ k) := by
  unfold charDirectSum
  rw [charOfTuple_stdCoweight]
  have h : finSumFinEquiv.symm (Fin.natAdd n₁ k) = Sum.inr k := by
    change finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k)) = Sum.inr k
    exact finSumFinEquiv.symm_apply_apply _
  simp [h]

private lemma char_ext_stdCoweight {n : ℕ} {S : Type*} [CommMonoid S]
    {χ₁ χ₂ : Multiplicative (Fin n → ℤ) →* Sˣ}
    (h : ∀ i : Fin n, χ₁ (stdCoweight n i) = χ₂ (stdCoweight n i)) :
    χ₁ = χ₂ := by
  apply MonoidHom.ext; intro ν
  rw [char_apply_eq_prod χ₁ ν, char_apply_eq_prod χ₂ ν]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [h i]

private lemma charDirectSum_wOrbitChar {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (w₁ : Equiv.Perm (Fin n₁)) (w₂ : Equiv.Perm (Fin n₂))
    (χ₁ : Multiplicative (Fin n₁ → ℤ) →* Sˣ)
    (χ₂ : Multiplicative (Fin n₂ → ℤ) →* Sˣ) :
    charDirectSum (HeckeCosetModule.wOrbitChar w₁ χ₁) (HeckeCosetModule.wOrbitChar w₂ χ₂) =
      HeckeCosetModule.wOrbitChar (Equiv.Perm.finSumPerm w₁ w₂) (charDirectSum χ₁ χ₂) := by
  apply char_ext_stdCoweight; intro i
  obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective i
  · change charDirectSum (HeckeCosetModule.wOrbitChar w₁ χ₁) (HeckeCosetModule.wOrbitChar w₂ χ₂)
        (stdCoweight (n₁ + n₂) (Fin.castAdd n₂ j)) =
      HeckeCosetModule.wOrbitChar (Equiv.Perm.finSumPerm w₁ w₂) (charDirectSum χ₁ χ₂)
        (stdCoweight (n₁ + n₂) (Fin.castAdd n₂ j))
    rw [charDirectSum_stdCoweight_castAdd, HeckeCosetModule.wOrbitChar_apply,
      HeckeCosetModule.wOrbitChar_apply, perm_smul_stdCoweight, perm_smul_stdCoweight,
      Equiv.Perm.finSumPerm_inv, Equiv.Perm.finSumPerm_apply_castAdd,
      charDirectSum_stdCoweight_castAdd]
  · change charDirectSum (HeckeCosetModule.wOrbitChar w₁ χ₁) (HeckeCosetModule.wOrbitChar w₂ χ₂)
        (stdCoweight (n₁ + n₂) (Fin.natAdd n₁ k)) =
      HeckeCosetModule.wOrbitChar (Equiv.Perm.finSumPerm w₁ w₂) (charDirectSum χ₁ χ₂)
        (stdCoweight (n₁ + n₂) (Fin.natAdd n₁ k))
    rw [charDirectSum_stdCoweight_natAdd, HeckeCosetModule.wOrbitChar_apply,
      HeckeCosetModule.wOrbitChar_apply, perm_smul_stdCoweight, perm_smul_stdCoweight,
      Equiv.Perm.finSumPerm_inv, Equiv.Perm.finSumPerm_apply_natAdd,
      charDirectSum_stdCoweight_natAdd]

/-- **Isobaric direct sum** $s_1 \boxplus s_2$ of $\mathrm{GL}_{n_1}$ and $\mathrm{GL}_{n_2}$
Satake parameters into a $\mathrm{GL}_{n_1 + n_2}$ Satake parameter, defined on the quotient
carrier via `SatakeOrbit.surjective_mk` and `Equiv.Perm.finSumPerm`. -/
noncomputable def glSatakeDirectSum {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (s₁ : GLSatakeParam n₁ S) (s₂ : GLSatakeParam n₂ S) :
    GLSatakeParam (n₁ + n₂) S :=
  SatakeOrbit.mk (W := Equiv.Perm (Fin (n₁ + n₂)))
    (charDirectSum
      (SatakeOrbit.surjective_mk s₁).choose
      (SatakeOrbit.surjective_mk s₂).choose)

@[simp, grind =]
theorem glSatakeDirectSum_mk {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (χ₁ : Multiplicative (Fin n₁ → ℤ) →* Sˣ)
    (χ₂ : Multiplicative (Fin n₂ → ℤ) →* Sˣ) :
    glSatakeDirectSum
      (SatakeOrbit.mk (W := Equiv.Perm (Fin n₁)) χ₁)
      (SatakeOrbit.mk (W := Equiv.Perm (Fin n₂)) χ₂) =
    SatakeOrbit.mk (W := Equiv.Perm (Fin (n₁ + n₂)))
      (charDirectSum χ₁ χ₂) := by
  unfold glSatakeDirectSum
  have h1 := (SatakeOrbit.surjective_mk
    (SatakeOrbit.mk (W := Equiv.Perm (Fin n₁)) χ₁)).choose_spec
  have h2 := (SatakeOrbit.surjective_mk
    (SatakeOrbit.mk (W := Equiv.Perm (Fin n₂)) χ₂)).choose_spec
  obtain ⟨w₁, hw₁⟩ := SatakeOrbit.mk_eq_mk_iff.mp h1
  obtain ⟨w₂, hw₂⟩ := SatakeOrbit.mk_eq_mk_iff.mp h2
  rw [SatakeOrbit.mk_eq_mk_iff]
  refine ⟨Equiv.Perm.finSumPerm w₁ w₂, ?_⟩
  rw [← charDirectSum_wOrbitChar, hw₁, hw₂]

/-- Contragredient duality distributes over the isobaric direct sum:
$(s_1 \boxplus s_2)^\vee = s_1^\vee \boxplus s_2^\vee$. -/
@[simp, grind =]
theorem glSatakeDual_directSum {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (s₁ : GLSatakeParam n₁ S) (s₂ : GLSatakeParam n₂ S) :
    glSatakeDual (glSatakeDirectSum s₁ s₂) =
      glSatakeDirectSum (glSatakeDual s₁) (glSatakeDual s₂) := by
  obtain ⟨χ₁, rfl⟩ := SatakeOrbit.surjective_mk s₁
  obtain ⟨χ₂, rfl⟩ := SatakeOrbit.surjective_mk s₂
  rw [glSatakeDirectSum_mk, glSatakeDual_mk, glSatakeDual_mk, glSatakeDual_mk,
    glSatakeDirectSum_mk]
  congr 1
  apply char_ext_stdCoweight; intro i
  obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective i
  · change (charDirectSum χ₁ χ₂)⁻¹ (stdCoweight (n₁ + n₂) (Fin.castAdd n₂ j)) =
      charDirectSum χ₁⁻¹ χ₂⁻¹ (stdCoweight (n₁ + n₂) (Fin.castAdd n₂ j))
    simp
  · change (charDirectSum χ₁ χ₂)⁻¹ (stdCoweight (n₁ + n₂) (Fin.natAdd n₁ k)) =
      charDirectSum χ₁⁻¹ χ₂⁻¹ (stdCoweight (n₁ + n₂) (Fin.natAdd n₁ k))
    simp

/-- Unramified twisting distributes over the isobaric direct sum:
$(s_1 \boxplus s_2) \otimes c = (s_1 \otimes c) \boxplus (s_2 \otimes c)$. -/
@[simp, grind =]
theorem glSatakeTwist_directSum {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (c : Sˣ) (s₁ : GLSatakeParam n₁ S) (s₂ : GLSatakeParam n₂ S) :
    glSatakeTwist c (glSatakeDirectSum s₁ s₂) =
      glSatakeDirectSum (glSatakeTwist c s₁) (glSatakeTwist c s₂) := by
  obtain ⟨χ₁, rfl⟩ := SatakeOrbit.surjective_mk s₁
  obtain ⟨χ₂, rfl⟩ := SatakeOrbit.surjective_mk s₂
  rw [glSatakeDirectSum_mk, glSatakeTwist_mk, glSatakeTwist_mk, glSatakeTwist_mk,
    glSatakeDirectSum_mk]
  congr 1
  apply char_ext_stdCoweight; intro i
  obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective i
  · change charOfTuple (fun l ↦ c * charDirectSum χ₁ χ₂ (stdCoweight (n₁ + n₂) l))
        (stdCoweight (n₁ + n₂) (Fin.castAdd n₂ j)) =
      charDirectSum
        (charOfTuple fun l ↦ c * χ₁ (stdCoweight n₁ l))
        (charOfTuple fun l ↦ c * χ₂ (stdCoweight n₂ l))
        (stdCoweight (n₁ + n₂) (Fin.castAdd n₂ j))
    simp
  · change charOfTuple (fun l ↦ c * charDirectSum χ₁ χ₂ (stdCoweight (n₁ + n₂) l))
        (stdCoweight (n₁ + n₂) (Fin.natAdd n₁ k)) =
      charDirectSum
        (charOfTuple fun l ↦ c * χ₁ (stdCoweight n₁ l))
        (charOfTuple fun l ↦ c * χ₂ (stdCoweight n₂ l))
        (stdCoweight (n₁ + n₂) (Fin.natAdd n₁ k))
    simp

/-- **Exact $L$-factor multiplicativity** for the isobaric direct sum:
$L^{-1}(X, s_1 \boxplus s_2) = L^{-1}(X, s_1) \cdot L^{-1}(X, s_2)$. -/
@[simp, grind =]
theorem glSatakeInvLPoly_directSum {n₁ n₂ : ℕ} {k : Type*} [CommRing k]
    (s₁ : GLSatakeParam n₁ k) (s₂ : GLSatakeParam n₂ k) :
    glSatakeInvLPoly (glSatakeDirectSum s₁ s₂) =
      glSatakeInvLPoly s₁ * glSatakeInvLPoly s₂ := by
  obtain ⟨χ₁, rfl⟩ := SatakeOrbit.surjective_mk s₁
  obtain ⟨χ₂, rfl⟩ := SatakeOrbit.surjective_mk s₂
  rw [glSatakeDirectSum_mk, glSatakeInvLPoly_mk, glSatakeInvLPoly_mk, glSatakeInvLPoly_mk,
    satakeInvLPoly_def, satakeInvLPoly_def,
    satakeInvLPoly_def]
  rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    change 1 - C ((charDirectSum χ₁ χ₂ (stdCoweight (n₁ + n₂) (Fin.castAdd n₂ j)) : kˣ) : k) * X =
      1 - C ((χ₁ (stdCoweight n₁ j) : kˣ) : k) * X
    rw [charDirectSum_stdCoweight_castAdd]
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    change 1 - C ((charDirectSum χ₁ χ₂ (stdCoweight (n₁ + n₂) (Fin.natAdd n₁ l)) : kˣ) : k) * X =
      1 - C ((χ₂ (stdCoweight n₂ l) : kˣ) : k) * X
    rw [charDirectSum_stdCoweight_natAdd]

/-- Split base change commutes with the isobaric direct sum on both coordinates. -/
theorem splitBaseChangeSatake_directSum {n₁ n₂ : ℕ} {S : Type*} [CommMonoid S]
    (s₁ : GLSatakeParam n₁ S) (s₂ : GLSatakeParam n₂ S) :
    splitBaseChangeSatake (glSatakeDirectSum s₁ s₂) =
      (glSatakeDirectSum (splitBaseChangeSatake s₁).1 (splitBaseChangeSatake s₂).1,
       glSatakeDirectSum (splitBaseChangeSatake s₁).2 (splitBaseChangeSatake s₂).2) := by
  apply Prod.ext
  · simp [splitBaseChangeSatake_fst]
  · simp [splitBaseChangeSatake_snd]

/-- **Endoscopic inert base-change lift**: combines inert base-change lifts on $U(n_1)$ (with
twist $\eta_1$) and $U(n_2)$ (with twist $\eta_2$) into a $\mathrm{GL}_{n_1 + n_2}$ Satake
parameter via the isobaric direct sum. -/
noncomputable def endoscopicInertBaseChange {S : Type*} [CommMonoid S]
    (n₁ n₂ : ℕ) (η₁ η₂ : Sˣ)
    (s₁ : UnitarySatakeParam n₁ S) (s₂ : UnitarySatakeParam n₂ S) :
    GLSatakeParam (n₁ + n₂) S :=
  glSatakeDirectSum (inertBaseChangeSatake n₁ η₁ s₁) (inertBaseChangeSatake n₂ η₂ s₂)

theorem endoscopicInertBaseChange_def {S : Type*} [CommMonoid S]
    (n₁ n₂ : ℕ) (η₁ η₂ : Sˣ)
    (s₁ : UnitarySatakeParam n₁ S) (s₂ : UnitarySatakeParam n₂ S) :
    endoscopicInertBaseChange n₁ n₂ η₁ η₂ s₁ s₂ =
      glSatakeDirectSum (inertBaseChangeSatake n₁ η₁ s₁) (inertBaseChangeSatake n₂ η₂ s₂) := (rfl)

/-- Contragredient duality inverts the twist signs $\eta_1, \eta_2$ on an endoscopic inert
base-change lift. -/
theorem glSatakeDual_endoscopicInertBaseChange {S : Type*} [CommMonoid S]
    (n₁ n₂ : ℕ) (η₁ η₂ : Sˣ)
    (s₁ : UnitarySatakeParam n₁ S) (s₂ : UnitarySatakeParam n₂ S) :
    glSatakeDual (endoscopicInertBaseChange n₁ n₂ η₁ η₂ s₁ s₂) =
      endoscopicInertBaseChange n₁ n₂ η₁⁻¹ η₂⁻¹ s₁ s₂ := by
  rw [endoscopicInertBaseChange_def, endoscopicInertBaseChange_def, glSatakeDual_directSum,
    glSatakeDual_inertBaseChangeSatake, glSatakeDual_inertBaseChangeSatake]

/-- When $\eta_1^2 = 1$ and $\eta_2^2 = 1$ (e.g., $\eta_i \in \{\pm 1\}$ from endoscopic
parity signs), the endoscopic inert base-change lift is self-dual. -/
theorem glSatakeDual_endoscopicInertBaseChange_eq_self {S : Type*} [CommMonoid S]
    {n₁ n₂ : ℕ} {η₁ η₂ : Sˣ} (hη₁ : η₁ ^ 2 = 1) (hη₂ : η₂ ^ 2 = 1)
    (s₁ : UnitarySatakeParam n₁ S) (s₂ : UnitarySatakeParam n₂ S) :
    glSatakeDual (endoscopicInertBaseChange n₁ n₂ η₁ η₂ s₁ s₂) =
      endoscopicInertBaseChange n₁ n₂ η₁ η₂ s₁ s₂ := by
  rw [endoscopicInertBaseChange_def, glSatakeDual_directSum,
    glSatakeDual_inertBaseChangeSatake_eq_self hη₁,
    glSatakeDual_inertBaseChangeSatake_eq_self hη₂]

/-- Twisting an endoscopic inert base-change lift by $c \in S^\times$ multiplies both factor
twists by $c$. -/
theorem glSatakeTwist_endoscopicInertBaseChange {S : Type*} [CommMonoid S]
    (n₁ n₂ : ℕ) (c η₁ η₂ : Sˣ)
    (s₁ : UnitarySatakeParam n₁ S) (s₂ : UnitarySatakeParam n₂ S) :
    glSatakeTwist c (endoscopicInertBaseChange n₁ n₂ η₁ η₂ s₁ s₂) =
      endoscopicInertBaseChange n₁ n₂ (c * η₁) (c * η₂) s₁ s₂ := by
  rw [endoscopicInertBaseChange_def, endoscopicInertBaseChange_def, glSatakeTwist_directSum,
    glSatakeTwist_inertBaseChangeSatake, glSatakeTwist_inertBaseChangeSatake]

/-- **Endoscopic $L$-polynomial factorization**: the twisted inverse $L$-polynomial of an
endoscopic inert base-change lift factors as the product of the two unitary base-change
inverse $L$-polynomials. -/
theorem endoscopicInertBaseChange_invLPoly {k : Type*} [CommRing k]
    (n₁ n₂ : ℕ) (η₁ η₂ c : kˣ)
    (s₁ : UnitarySatakeParam n₁ k) (s₂ : UnitarySatakeParam n₂ k) :
    glSatakeInvLPoly (glSatakeTwist c (endoscopicInertBaseChange n₁ n₂ η₁ η₂ s₁ s₂)) =
      unitaryBaseChangeInvLPoly n₁ (c * η₁) s₁ *
        unitaryBaseChangeInvLPoly n₂ (c * η₂) s₂ := by
  rw [endoscopicInertBaseChange_def, glSatakeTwist_directSum, glSatakeInvLPoly_directSum,
    inertBaseChange_invLPoly, inertBaseChange_invLPoly]

end IsobaricDirectSum

/-! ### Section 3: Stabilized elliptic trace comparison and strong induction cancellation -/

section TraceComparison

universe u v w

/-- **Stabilized elliptic trace comparison system** across all ranks $n \ge 1$ with trace
values in a $\mathbb{Q}$-algebra `K`, parameterized by test-function spaces `TestU n` on
$U(n)$ and `TestGL n` on $\mathrm{GL}_n(E)$, encoding elliptic/stable/twisted trace
functionals `ellipticU`, `stableU`, `twistedGL`, principal transfers `transferStd` ($\phi^+$)
and `transferTw` ($\phi^-$), and proper endoscopic transfers `endoTransferU`,
`endoTransferGL`, satisfying the Kottwitz-Shelstad stabilization identities. -/
structure StabilizedTraceComparison (K : Type u) [CommRing K] [Algebra ℚ K]
    (TestU : ℕ → Type v) (TestGL : ℕ → Type w) where
  /-- Distinguished zero test function on $U(n)$. -/
  zeroU : ∀ n, TestU n
  /-- Elliptic trace $I_{\mathrm{ell}}^{U(n)}$ on $U(n)$. -/
  ellipticU : ∀ n, TestU n → K
  /-- Stable elliptic distribution $S_{\mathrm{ell}}^{U(n)}$ on $U(n)$. -/
  stableU : ∀ n, TestU n → K
  /-- Twisted elliptic trace $I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}$ on
  $\mathrm{GL}_n(E)$. -/
  twistedGL : ∀ n, TestGL n → K
  /-- Principal standard base-change transfer $\phi \mapsto \phi^+$. -/
  transferStd : ∀ n, TestGL n → TestU n
  /-- Principal $\mu$-twisted base-change transfer $\phi \mapsto \phi^-$. -/
  transferTw : ∀ n, TestGL n → TestU n
  /-- Proper endoscopic transfer $f \mapsto (f^{(n_1)}, f^{(n_2)})$ from $U(n)$ to
  $U(n_1) \times U(n_2)$. -/
  endoTransferU : ∀ {n} (p : ProperEndoscopicSplit n), TestU n → TestU p.1.1 × TestU p.1.2
  /-- Proper twisted endoscopic transfer $\phi \mapsto (\phi^{+(n_1)}, \phi^{-(n_2)})$ from
  $(\mathrm{GL}_n(E), \theta)$ to $U(n_1) \times U(n_2)$. -/
  endoTransferGL : ∀ {n} (p : ProperEndoscopicSplit n), TestGL n → TestU p.1.1 × TestU p.1.2
  /-- The stable distribution vanishes on the zero test function. -/
  stableU_zero : ∀ n, stableU n (zeroU n) = 0
  /-- Kottwitz-Shelstad stabilization of the elliptic trace on $U(n)$ ($n \ge 1$). -/
  stabilizationU : ∀ {n} (_ : 1 ≤ n) (f : TestU n),
    ellipticU n f = stableU n f +
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) •
          (stableU p.1.1 (endoTransferU p f).1 * stableU p.1.2 (endoTransferU p f).2)
  /-- Kottwitz-Shelstad stabilization of the twisted elliptic trace on
  $(\mathrm{GL}_n(E), \theta)$ ($n \ge 1$). -/
  stabilizationGL : ∀ {n} (_ : 1 ≤ n) (φ : TestGL n),
    twistedGL n φ =
      (1 / 2 : ℚ) • stableU n (transferStd n φ) +
      (1 / 2 : ℚ) • stableU n (transferTw n φ) +
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) •
          (stableU p.1.1 (endoTransferGL p φ).1 * stableU p.1.2 (endoTransferGL p φ).2)

namespace StabilizedTraceComparison

variable {K : Type u} [CommRing K] [Algebra ℚ K] {TestU : ℕ → Type v} {TestGL : ℕ → Type w}
  (T : StabilizedTraceComparison K TestU TestGL)

/-- Predicate asserting that all proper endoscopic terms of a test function $f$ on $U(n)$
vanish (e.g., when $f$ is supercuspidal at a split place). -/
def HasVanishingProperTransferU {n : ℕ} (f : TestU n) : Prop :=
  ∀ p : ProperEndoscopicSplit n,
    T.stableU p.1.1 (T.endoTransferU p f).1 * T.stableU p.1.2 (T.endoTransferU p f).2 = 0

theorem hasVanishingProperTransferU_iff {n : ℕ} (f : TestU n) :
    T.HasVanishingProperTransferU f ↔
      ∀ p : ProperEndoscopicSplit n,
        T.stableU p.1.1 (T.endoTransferU p f).1 *
          T.stableU p.1.2 (T.endoTransferU p f).2 = 0 := (Iff.rfl)

/-- Predicate asserting that all proper twisted endoscopic terms of a test function $\phi$ on
$\mathrm{GL}_n(E)$ vanish. -/
def HasVanishingProperTransferGL {n : ℕ} (φ : TestGL n) : Prop :=
  ∀ p : ProperEndoscopicSplit n,
    T.stableU p.1.1 (T.endoTransferGL p φ).1 * T.stableU p.1.2 (T.endoTransferGL p φ).2 = 0

theorem hasVanishingProperTransferGL_iff {n : ℕ} (φ : TestGL n) :
    T.HasVanishingProperTransferGL φ ↔
      ∀ p : ProperEndoscopicSplit n,
        T.stableU p.1.1 (T.endoTransferGL p φ).1 *
          T.stableU p.1.2 (T.endoTransferGL p φ).2 = 0 := (Iff.rfl)

theorem hasVanishingProperTransferU_of_factor_zero {n : ℕ} {f : TestU n}
    (h : ∀ p : ProperEndoscopicSplit n,
      (T.endoTransferU p f).1 = T.zeroU p.1.1 ∨ (T.endoTransferU p f).2 = T.zeroU p.1.2) :
    T.HasVanishingProperTransferU f := by
  intro p
  rcases h p with h1 | h2
  · rw [h1, T.stableU_zero, zero_mul]
  · rw [h2, T.stableU_zero, mul_zero]

theorem hasVanishingProperTransferGL_of_factor_zero {n : ℕ} {φ : TestGL n}
    (h : ∀ p : ProperEndoscopicSplit n,
      (T.endoTransferGL p φ).1 = T.zeroU p.1.1 ∨ (T.endoTransferGL p φ).2 = T.zeroU p.1.2) :
    T.HasVanishingProperTransferGL φ := by
  intro p
  rcases h p with h1 | h2
  · rw [h1, T.stableU_zero, zero_mul]
  · rw [h2, T.stableU_zero, mul_zero]

/-- **Base case $n = 1$ for $U(1)$**: since $U(1)$ has no proper elliptic endoscopic groups,
$I_{\mathrm{ell}}^{U(1)}(f) = S_{\mathrm{ell}}^{U(1)}(f)$. -/
theorem ellipticU_one_eq_stableU (f : TestU 1) :
    T.ellipticU 1 f = T.stableU 1 f := by
  rw [T.stabilizationU le_rfl f]
  have : IsEmpty (ProperEndoscopicSplit 1) := isEmpty_properEndoscopicSplit_of_le_one le_rfl
  simp

/-- **Base case $n = 1$ for $\mathrm{GL}_1(E)$**: since $(\mathrm{GL}_1(E), \theta)$ has no
proper endoscopic groups,
$I_{\mathrm{ell}}^{\mathrm{GL}_1(E), \theta}(\phi) = \frac{1}{2} S_{\mathrm{ell}}^{U(1)}(\phi^+)
+ \frac{1}{2} S_{\mathrm{ell}}^{U(1)}(\phi^-)$. -/
theorem twistedGL_one_eq_half_sum (φ : TestGL 1) :
    T.twistedGL 1 φ =
      (1 / 2 : ℚ) • T.stableU 1 (T.transferStd 1 φ) +
      (1 / 2 : ℚ) • T.stableU 1 (T.transferTw 1 φ) := by
  rw [T.stabilizationGL le_rfl φ]
  have : IsEmpty (ProperEndoscopicSplit 1) := isEmpty_properEndoscopicSplit_of_le_one le_rfl
  simp

/-- **Unordered stabilization for $U(n)$**: whenever the proper endoscopic summands are
symmetric under $(n_1, n_2) \leftrightarrow (n_2, n_1)$, the stabilization of
$I_{\mathrm{ell}}^{U(n)}(f)$ collapses to a sum over unordered proper splits weighted by
`unitaryEndoscopicCoeff`. -/
theorem stabilizationU_unordered {n : ℕ} (hn : 1 ≤ n) (f : TestU n)
    (hsym : ∀ p : ProperEndoscopicSplit n,
      T.stableU p.1.1 (T.endoTransferU p f).1 * T.stableU p.1.2 (T.endoTransferU p f).2 =
        T.stableU p.swap.1.1 (T.endoTransferU p.swap f).1 *
          T.stableU p.swap.1.2 (T.endoTransferU p.swap f).2) :
    T.ellipticU n f = T.stableU n f +
      ∑ q : UnorderedProperSplit n,
        unitaryEndoscopicCoeff n q.1.1 q.1.2 •
          (T.stableU q.toProper.1.1 (T.endoTransferU q.toProper f).1 *
            T.stableU q.toProper.1.2 (T.endoTransferU q.toProper f).2) := by
  rw [T.stabilizationU hn f]
  congr 1
  let F : ℕ → ℕ → K := fun a b ↦
    if h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n then
      T.stableU a (T.endoTransferU ⟨(a, b), h⟩ f).1 *
        T.stableU b (T.endoTransferU ⟨(a, b), h⟩ f).2
    else 0
  have hF_pos : ∀ {a b : ℕ} (h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n),
      F a b = T.stableU a (T.endoTransferU ⟨(a, b), h⟩ f).1 *
        T.stableU b (T.endoTransferU ⟨(a, b), h⟩ f).2 := by
    intro a b h
    exact dite_eq_left_of_eq_true (eq_true h)
  have hF_neg : ∀ {a b : ℕ} (h : ¬ (1 ≤ a ∧ 1 ≤ b ∧ a + b = n)), F a b = 0 := by
    intro a b h
    exact dite_eq_right_of_eq_false (eq_false h)
  have hFsym : ∀ a b, F a b = F b a := by
    intro a b
    by_cases h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n
    · have h' : 1 ≤ b ∧ 1 ≤ a ∧ b + a = n := ⟨h.2.1, h.1, by omega⟩
      rw [hF_pos h, hF_pos h']
      let p : ProperEndoscopicSplit n := ⟨(a, b), h⟩
      have hswap : p.swap = (⟨(b, a), h'⟩ : ProperEndoscopicSplit n) := Subtype.ext rfl
      have hval := hsym p
      rw [hswap] at hval
      exact hval
    · have h' : ¬ (1 ≤ b ∧ 1 ≤ a ∧ b + a = n) := fun hb ↦ h ⟨hb.2.1, hb.1, by omega⟩
      rw [hF_neg h, hF_neg h']
  have hL :
      ∑ p : ProperEndoscopicSplit n,
          (1 / 4 : ℚ) •
            (T.stableU p.1.1 (T.endoTransferU p f).1 *
              T.stableU p.1.2 (T.endoTransferU p f).2) =
        ∑ p : ProperEndoscopicSplit n, (1 / 4 : ℚ) • F p.1.1 p.1.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hF_pos p.2]
    rcases p with ⟨⟨a, b⟩, hp⟩
    rfl
  have hR :
      ∑ q : UnorderedProperSplit n,
          unitaryEndoscopicCoeff n q.1.1 q.1.2 • F q.1.1 q.1.2 =
        ∑ q : UnorderedProperSplit n,
          unitaryEndoscopicCoeff n q.1.1 q.1.2 •
            (T.stableU q.toProper.1.1 (T.endoTransferU q.toProper f).1 *
              T.stableU q.toProper.1.2 (T.endoTransferU q.toProper f).2) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq : 1 ≤ q.1.1 ∧ 1 ≤ q.1.2 ∧ q.1.1 + q.1.2 = n := q.toProper.2
    rw [hF_pos hq]
    rcases q with ⟨⟨a, b⟩, hq'⟩
    rfl
  rw [hL, sum_properEndoscopicSplit_eq_sum_unorderedProperSplit n F hFsym, hR]

/-- **Simple trace collapse for $U(n)$**: when all proper endoscopic transfers of $f$ vanish,
$I_{\mathrm{ell}}^{U(n)}(f) = S_{\mathrm{ell}}^{U(n)}(f)$. -/
theorem ellipticU_eq_stableU_of_vanishing_proper {n : ℕ} (hn : 1 ≤ n) {f : TestU n}
    (hf : T.HasVanishingProperTransferU f) :
    T.ellipticU n f = T.stableU n f := by
  rw [T.stabilizationU hn f]
  have hsum :
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) •
          (T.stableU p.1.1 (T.endoTransferU p f).1 *
            T.stableU p.1.2 (T.endoTransferU p f).2) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [hf p, smul_zero]
  rw [hsum, add_zero]

/-- **Simple trace collapse for $\mathrm{GL}_n(E)$** (both principal terms): when all proper
twisted endoscopic transfers of $\phi$ vanish,
$I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi) = \frac{1}{2} S_{\mathrm{ell}}^{U(n)}(\phi^+)
+ \frac{1}{2} S_{\mathrm{ell}}^{U(n)}(\phi^-)$. -/
theorem twistedGL_eq_half_sum_of_vanishing_proper {n : ℕ} (hn : 1 ≤ n) {φ : TestGL n}
    (hφ : T.HasVanishingProperTransferGL φ) :
    T.twistedGL n φ =
      (1 / 2 : ℚ) • T.stableU n (T.transferStd n φ) +
      (1 / 2 : ℚ) • T.stableU n (T.transferTw n φ) := by
  rw [T.stabilizationGL hn φ]
  have hsum :
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) •
          (T.stableU p.1.1 (T.endoTransferGL p φ).1 *
            T.stableU p.1.2 (T.endoTransferGL p φ).2) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [hφ p, smul_zero]
  rw [hsum, add_zero]

/-- **Simple trace collapse for pure-standard $\phi$**: when proper twisted endoscopic
transfers vanish and $\phi^- = 0$,
$I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi) =
\frac{1}{2} S_{\mathrm{ell}}^{U(n)}(\phi^+)$. -/
theorem twistedGL_eq_half_stableU_of_vanishing_proper {n : ℕ} (hn : 1 ≤ n) {φ : TestGL n}
    (hφ : T.HasVanishingProperTransferGL φ) (htw : T.transferTw n φ = T.zeroU n) :
    T.twistedGL n φ = (1 / 2 : ℚ) • T.stableU n (T.transferStd n φ) := by
  rw [T.twistedGL_eq_half_sum_of_vanishing_proper hn hφ, htw, T.stableU_zero, smul_zero, add_zero]

private lemma two_mul_eq_two_smul (x : K) : (2 : K) * x = (2 : ℚ) • x := by
  rw [Algebra.smul_def, map_ofNat]

private lemma two_mul_half_smul (x : K) : (2 : K) * ((1 / 2 : ℚ) • x) = x := by
  rw [two_mul_eq_two_smul, smul_smul]
  norm_num

private lemma quarter_smul_two_mul_two_mul (x y : K) :
    (1 / 4 : ℚ) • (((2 : K) * x) * ((2 : K) * y)) = x * y := by
  rw [two_mul_eq_two_smul, two_mul_eq_two_smul, smul_mul_smul_comm, smul_smul]
  norm_num

/-- **Simple elliptic trace comparison**: when $\phi^+ = f$, $\phi^- = 0$, and proper
endoscopic transfers of both $f$ and $\phi$ vanish,
$2 \, I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi) = I_{\mathrm{ell}}^{U(n)}(f)$. -/
theorem two_mul_twistedGL_eq_ellipticU_of_std_match {n : ℕ} (hn : 1 ≤ n)
    {φ : TestGL n} {f : TestU n}
    (hstd : T.transferStd n φ = f) (htw : T.transferTw n φ = T.zeroU n)
    (hf : T.HasVanishingProperTransferU f) (hφ : T.HasVanishingProperTransferGL φ) :
    (2 : K) * T.twistedGL n φ = T.ellipticU n f := by
  rw [T.twistedGL_eq_half_stableU_of_vanishing_proper hn hφ htw, hstd,
    two_mul_half_smul, T.ellipticU_eq_stableU_of_vanishing_proper hn hf]

/-- **Inductive recovery of $S_{\mathrm{ell}}^{U(n)}$ from twisted traces** by strong
recursion on $n$: given any section `lift k : TestU k → TestGL k` of `transferStd` with
vanishing `transferTw`, recovers $S_{\mathrm{ell}}^{U(n)}(f)$ purely from
$I_{\mathrm{ell}}^{\mathrm{GL}_k(E), \theta}$ for $1 \le k \le n$. -/
def inductiveStableU (lift : ∀ k, TestU k → TestGL k) : ∀ n, TestU n → K :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec f ↦
    if n = 0 then 0
    else
      (2 : K) * T.twistedGL n (lift n f) -
        ∑ p : ProperEndoscopicSplit n,
          (1 / 2 : ℚ) •
            (rec p.1.1 p.fst_lt (T.endoTransferGL p (lift n f)).1 *
              rec p.1.2 p.snd_lt (T.endoTransferGL p (lift n f)).2)

private lemma inductiveStableU_unfold (lift : ∀ k, TestU k → TestGL k)
    {n : ℕ} (hn : 1 ≤ n) (f : TestU n) :
    T.inductiveStableU lift n f =
      (2 : K) * T.twistedGL n (lift n f) -
        ∑ p : ProperEndoscopicSplit n,
          (1 / 2 : ℚ) •
            (T.inductiveStableU lift p.1.1 (T.endoTransferGL p (lift n f)).1 *
              T.inductiveStableU lift p.1.2 (T.endoTransferGL p (lift n f)).2) := by
  have hfix : T.inductiveStableU lift n =
      fun g ↦ if n = 0 then 0
        else
          (2 : K) * T.twistedGL n (lift n g) -
            ∑ p : ProperEndoscopicSplit n,
              (1 / 2 : ℚ) •
                (T.inductiveStableU lift p.1.1 (T.endoTransferGL p (lift n g)).1 *
                  T.inductiveStableU lift p.1.2 (T.endoTransferGL p (lift n g)).2) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _ n
  have hval := congrFun hfix f
  have hne : n ≠ 0 := by omega
  simpa [hne] using hval

/-- **Strong induction determination of $S_{\mathrm{ell}}^{U(n)}$**: for every rank $n \ge 1$,
if every $f \in \mathrm{TestU}\,k$ ($1 \le k \le n$) admits a lift $\phi = \mathrm{lift}_k(f)$
with $\phi^+ = f$ and $\phi^- = 0$, then `inductiveStableU T lift n f = T.stableU n f`
(requiring no vanishing-proper-transfer hypothesis). -/
theorem inductiveStableU_eq_stableU (lift : ∀ k, TestU k → TestGL k) {n : ℕ}
    (hstd : ∀ k, 1 ≤ k → k ≤ n → ∀ g, T.transferStd k (lift k g) = g)
    (htw : ∀ k, 1 ≤ k → k ≤ n → ∀ g, T.transferTw k (lift k g) = T.zeroU k) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ f : TestU k, T.inductiveStableU lift k f = T.stableU k f := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hkn f
    rw [T.inductiveStableU_unfold lift hk f, T.stabilizationGL hk (lift k f),
      hstd k hk hkn f, htw k hk hkn f, T.stableU_zero, smul_zero, add_zero, mul_add,
      two_mul_half_smul, Finset.mul_sum]
    have hsum :
        ∑ p : ProperEndoscopicSplit k,
            (2 : K) * ((1 / 4 : ℚ) •
              (T.stableU p.1.1 (T.endoTransferGL p (lift k f)).1 *
                T.stableU p.1.2 (T.endoTransferGL p (lift k f)).2)) =
          ∑ p : ProperEndoscopicSplit k,
            (1 / 2 : ℚ) •
              (T.inductiveStableU lift p.1.1 (T.endoTransferGL p (lift k f)).1 *
                T.inductiveStableU lift p.1.2 (T.endoTransferGL p (lift k f)).2) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 : T.inductiveStableU lift p.1.1 (T.endoTransferGL p (lift k f)).1 =
          T.stableU p.1.1 (T.endoTransferGL p (lift k f)).1 :=
        ih p.1.1 p.fst_lt p.2.1 (by have := p.fst_lt; omega) _
      have h2 : T.inductiveStableU lift p.1.2 (T.endoTransferGL p (lift k f)).2 =
          T.stableU p.1.2 (T.endoTransferGL p (lift k f)).2 :=
        ih p.1.2 p.snd_lt p.2.2.1 (by have := p.snd_lt; omega) _
      rw [h1, h2, two_mul_eq_two_smul, smul_smul]
      norm_num
    rw [hsum, add_sub_cancel_right]

/-- **General stabilized difference identity**: splits
$I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi) - \frac{1}{2} I_{\mathrm{ell}}^{U(n)}(f^+)
- \frac{1}{2} I_{\mathrm{ell}}^{U(n)}(f^-)$ cleanly into principal stable differences plus
the proper endoscopic difference sum. -/
theorem twistedGL_sub_half_ellipticU {n : ℕ} (hn : 1 ≤ n)
    (φ : TestGL n) (fPos fNeg : TestU n) :
    T.twistedGL n φ - (1 / 2 : ℚ) • T.ellipticU n fPos - (1 / 2 : ℚ) • T.ellipticU n fNeg =
      (1 / 2 : ℚ) • (T.stableU n (T.transferStd n φ) - T.stableU n fPos) +
      (1 / 2 : ℚ) • (T.stableU n (T.transferTw n φ) - T.stableU n fNeg) +
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) •
          (T.stableU p.1.1 (T.endoTransferGL p φ).1 *
              T.stableU p.1.2 (T.endoTransferGL p φ).2 -
            (1 / 2 : ℚ) •
              (T.stableU p.1.1 (T.endoTransferU p fPos).1 *
                T.stableU p.1.2 (T.endoTransferU p fPos).2) -
            (1 / 2 : ℚ) •
              (T.stableU p.1.1 (T.endoTransferU p fNeg).1 *
                T.stableU p.1.2 (T.endoTransferU p fNeg).2)) := by
  rw [T.stabilizationGL hn φ, T.stabilizationU hn fPos, T.stabilizationU hn fNeg]
  simp only [smul_add, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_smul]
  have h18 : (1 / 2 : ℚ) * (1 / 4 : ℚ) = (1 / 4 : ℚ) * (1 / 2 : ℚ) := by norm_num
  simp_rw [h18]
  abel

/-- **Strong induction proper endoscopic rewriting and cancellation**: given lower-rank
pure-standard lifts `lift k` ($1 \le k < n$) with vanishing $\mu$-twisted and proper
endoscopic transfers,
1. every proper endoscopic term in $I_{\mathrm{ell}}^{U(n)}(f)$ equals the product of two
   lower-rank twisted traces (with exact $\frac{1}{4} \cdot 2 \cdot 2 = 1$ cancellation);
2. every proper endoscopic term in $I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi)$
   likewise equals a product of two lower-rank twisted traces;
3. whenever the proper endoscopic transfers of $\phi$ match the average of those of $f^+$
   and $f^-$, all proper endoscopic terms cancel identically in
   $I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi) - \frac{1}{2} I_{\mathrm{ell}}^{U(n)}(f^+)
   - \frac{1}{2} I_{\mathrm{ell}}^{U(n)}(f^-)$, leaving only the principal stable
   comparison terms (which vanish when $\phi^+ = f^+$ and $\phi^- = f^-$). -/
theorem inductive_proper_endoscopic_matching {n : ℕ} (hn : 1 ≤ n)
    (lift : ∀ k, 1 ≤ k → k < n → TestU k → TestGL k)
    (hstd : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.transferStd k (lift k hk hkn g) = g)
    (htw : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.transferTw k (lift k hk hkn g) = T.zeroU k)
    (hvan : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.HasVanishingProperTransferGL (lift k hk hkn g)) :
    (∀ f : TestU n,
      T.ellipticU n f = T.stableU n f +
        ∑ p : ProperEndoscopicSplit n,
          T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p f).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p f).2)) ∧
    (∀ φ : TestGL n,
      T.twistedGL n φ =
        (1 / 2 : ℚ) • T.stableU n (T.transferStd n φ) +
        (1 / 2 : ℚ) • T.stableU n (T.transferTw n φ) +
        ∑ p : ProperEndoscopicSplit n,
          T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferGL p φ).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferGL p φ).2)) ∧
    (∀ (φ : TestGL n) (fPos fNeg : TestU n),
      (∀ p : ProperEndoscopicSplit n,
        T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferGL p φ).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferGL p φ).2) =
          (1 / 2 : ℚ) •
            (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p fPos).1) *
              T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p fPos).2)) +
          (1 / 2 : ℚ) •
            (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p fNeg).1) *
              T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p fNeg).2))) →
      T.twistedGL n φ - (1 / 2 : ℚ) • T.ellipticU n fPos - (1 / 2 : ℚ) • T.ellipticU n fNeg =
        (1 / 2 : ℚ) • (T.stableU n (T.transferStd n φ) - T.stableU n fPos) +
        (1 / 2 : ℚ) • (T.stableU n (T.transferTw n φ) - T.stableU n fNeg)) := by
  have hlower : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.stableU k g = (2 : K) * T.twistedGL k (lift k hk hkn g) := by
    intro k hk hkn g
    have h := T.twistedGL_eq_half_stableU_of_vanishing_proper hk (hvan k hk hkn g) (htw k hk hkn g)
    rw [hstd k hk hkn g] at h
    rw [h, two_mul_half_smul]
  have hU : ∀ f : TestU n,
      T.ellipticU n f = T.stableU n f +
        ∑ p : ProperEndoscopicSplit n,
          T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p f).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p f).2) := by
    intro f
    rw [T.stabilizationU hn f]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hlower p.1.1 p.2.1 p.fst_lt _, hlower p.1.2 p.2.2.1 p.snd_lt _,
      quarter_smul_two_mul_two_mul]
  have hGL : ∀ φ : TestGL n,
      T.twistedGL n φ =
        (1 / 2 : ℚ) • T.stableU n (T.transferStd n φ) +
        (1 / 2 : ℚ) • T.stableU n (T.transferTw n φ) +
        ∑ p : ProperEndoscopicSplit n,
          T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferGL p φ).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferGL p φ).2) := by
    intro φ
    rw [T.stabilizationGL hn φ]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hlower p.1.1 p.2.1 p.fst_lt _, hlower p.1.2 p.2.2.1 p.snd_lt _,
      quarter_smul_two_mul_two_mul]
  refine ⟨hU, hGL, ?_⟩
  intro φ fPos fNeg hmatch
  rw [hGL φ, hU fPos, hU fNeg]
  simp only [smul_add, smul_sub, Finset.smul_sum]
  have hcancel :
      ∑ p : ProperEndoscopicSplit n,
          T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferGL p φ).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferGL p φ).2) =
        ∑ p : ProperEndoscopicSplit n,
          (1 / 2 : ℚ) •
            (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p fPos).1) *
              T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p fPos).2)) +
        ∑ p : ProperEndoscopicSplit n,
          (1 / 2 : ℚ) •
            (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p fNeg).1) *
              T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p fNeg).2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ hmatch p
  rw [hcancel]
  abel

/-- Corollary: when both principal transfers match ($\phi^+ = f^+$ and $\phi^- = f^-$) and
proper endoscopic terms match as in `inductive_proper_endoscopic_matching`, the global
comparison identity
$I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi) = \frac{1}{2} I_{\mathrm{ell}}^{U(n)}(f^+)
+ \frac{1}{2} I_{\mathrm{ell}}^{U(n)}(f^-)$ holds exactly. -/
theorem twistedGL_eq_half_ellipticU_sum_of_matching {n : ℕ} (hn : 1 ≤ n)
    (lift : ∀ k, 1 ≤ k → k < n → TestU k → TestGL k)
    (hstd : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.transferStd k (lift k hk hkn g) = g)
    (htw : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.transferTw k (lift k hk hkn g) = T.zeroU k)
    (hvan : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.HasVanishingProperTransferGL (lift k hk hkn g))
    {φ : TestGL n} {fPos fNeg : TestU n}
    (hpos : T.transferStd n φ = fPos) (hneg : T.transferTw n φ = fNeg)
    (hmatch : ∀ p : ProperEndoscopicSplit n,
      T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferGL p φ).1) *
          T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferGL p φ).2) =
        (1 / 2 : ℚ) •
          (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p fPos).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p fPos).2)) +
        (1 / 2 : ℚ) •
          (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p fNeg).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p fNeg).2))) :
    T.twistedGL n φ =
      (1 / 2 : ℚ) • T.ellipticU n fPos + (1 / 2 : ℚ) • T.ellipticU n fNeg := by
  have hdiff := (T.inductive_proper_endoscopic_matching hn lift hstd htw hvan).2.2
    φ fPos fNeg hmatch
  rw [hpos, hneg, sub_self, sub_self, smul_zero, add_zero] at hdiff
  calc
    T.twistedGL n φ
      = (T.twistedGL n φ - (1 / 2 : ℚ) • T.ellipticU n fPos -
          (1 / 2 : ℚ) • T.ellipticU n fNeg) +
          ((1 / 2 : ℚ) • T.ellipticU n fPos + (1 / 2 : ℚ) • T.ellipticU n fNeg) := by abel
    _ = (1 / 2 : ℚ) • T.ellipticU n fPos + (1 / 2 : ℚ) • T.ellipticU n fNeg := by
          rw [hdiff, zero_add]

end StabilizedTraceComparison

/-! ### Section 4: Concrete non-vacuous instantiation over `ℚ` at ranks $n = 1, 2, 3, 4$ -/

/-- Sum $\sum_{(n_1, n_2) \in \mathrm{ProperEndoscopicSplit}\, n} n_1 n_2$ used in the
concrete non-vacuous instantiation of `StabilizedTraceComparison ℚ`. -/
def properSplitProductSum (n : ℕ) : ℚ :=
  ∑ p : ProperEndoscopicSplit n, (p.1.1 : ℚ) * (p.1.2 : ℚ)

theorem properSplitProductSum_def (n : ℕ) :
    properSplitProductSum n = ∑ p : ProperEndoscopicSplit n, (p.1.1 : ℚ) * (p.1.2 : ℚ) := (rfl)

private lemma properSplitProductSum_eq_fin (n : ℕ) :
    properSplitProductSum n =
      ∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℚ) * ((n - (i.1 + 1) : ℕ) : ℚ) := by
  rw [properSplitProductSum_def, ← Equiv.sum_comp (ProperEndoscopicSplit.equivFin n).symm]
  rfl

theorem properSplitProductSum_one : properSplitProductSum 1 = 0 := by
  rw [properSplitProductSum_eq_fin]
  simp

theorem properSplitProductSum_two : properSplitProductSum 2 = 1 := by
  rw [properSplitProductSum_eq_fin]
  simp

theorem properSplitProductSum_three : properSplitProductSum 3 = 4 := by
  rw [properSplitProductSum_eq_fin, Fin.sum_univ_two]
  norm_num

theorem properSplitProductSum_four : properSplitProductSum 4 = 10 := by
  rw [properSplitProductSum_eq_fin, Fin.sum_univ_three]
  norm_num

/-- Concrete non-vacuous instantiation of `StabilizedTraceComparison ℚ`:
at each rank $n$, `TestU n = ℚ × ℚ` encodes principal and endoscopic amplitudes `(a, b)`
with `stableU n (a, b) = n * a` and symmetric proper endoscopic transfers
`((b, 0), (1, 0))`, while `TestGL n = (ℚ × ℚ) × (ℚ × ℚ) × ℚ` encodes
`(f⁺, f⁻, c)` with standard transfer `f⁺`, $\mu$-twisted transfer `f⁻`, and twisted
endoscopic amplitude `c`. -/
def instantiatedTraceComparison :
    StabilizedTraceComparison ℚ (fun _ ↦ ℚ × ℚ) (fun _ ↦ (ℚ × ℚ) × (ℚ × ℚ) × ℚ) where
  zeroU _ := (0, 0)
  ellipticU n f :=
    (n : ℚ) * f.1 +
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) * (((p.1.1 : ℚ) * f.2) * ((p.1.2 : ℚ) * 1))
  stableU n f := (n : ℚ) * f.1
  twistedGL n φ :=
    (1 / 2 : ℚ) * ((n : ℚ) * φ.1.1) +
      (1 / 2 : ℚ) * ((n : ℚ) * φ.2.1.1) +
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) * (((p.1.1 : ℚ) * φ.2.2) * ((p.1.2 : ℚ) * 1))
  transferStd _ φ := φ.1
  transferTw _ φ := φ.2.1
  endoTransferU _ f := ((f.2, 0), (1, 0))
  endoTransferGL _ φ := ((φ.2.2, 0), (1, 0))
  stableU_zero n := by simp
  stabilizationU _ f := by simp only [smul_eq_mul]
  stabilizationGL _ φ := by simp only [smul_eq_mul]

/-- Closed-form evaluation of `instantiatedTraceComparison.ellipticU n (a, b)`. -/
theorem instantiatedTraceComparison_ellipticU (n : ℕ) (a b : ℚ) :
    instantiatedTraceComparison.ellipticU n (a, b) =
      (n : ℚ) * a + (1 / 4 : ℚ) * properSplitProductSum n * b := by
  change (n : ℚ) * a +
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) * (((p.1.1 : ℚ) * b) * ((p.1.2 : ℚ) * 1)) =
    (n : ℚ) * a + (1 / 4 : ℚ) * properSplitProductSum n * b
  rw [properSplitProductSum_def, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Closed-form evaluation of `instantiatedTraceComparison.twistedGL n (fPos, fNeg, c)`. -/
theorem instantiatedTraceComparison_twistedGL (n : ℕ) (fPos fNeg : ℚ × ℚ) (c : ℚ) :
    instantiatedTraceComparison.twistedGL n (fPos, fNeg, c) =
      (1 / 2 : ℚ) * ((n : ℚ) * fPos.1) +
      (1 / 2 : ℚ) * ((n : ℚ) * fNeg.1) +
      (1 / 4 : ℚ) * properSplitProductSum n * c := by
  change (1 / 2 : ℚ) * ((n : ℚ) * fPos.1) +
      (1 / 2 : ℚ) * ((n : ℚ) * fNeg.1) +
      ∑ p : ProperEndoscopicSplit n,
        (1 / 4 : ℚ) * (((p.1.1 : ℚ) * c) * ((p.1.2 : ℚ) * 1)) =
    (1 / 2 : ℚ) * ((n : ℚ) * fPos.1) +
      (1 / 2 : ℚ) * ((n : ℚ) * fNeg.1) +
      (1 / 4 : ℚ) * properSplitProductSum n * c
  rw [properSplitProductSum_def, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Pure-standard lower-rank lift for `instantiatedTraceComparison`, having vanishing
$\mu$-twisted and proper endoscopic transfers. -/
def instantiatedPureStdLift (f : ℚ × ℚ) : (ℚ × ℚ) × (ℚ × ℚ) × ℚ :=
  (f, (0, 0), 0)

/-- Non-vacuity and exact cancellation verification at ranks $n = 1, 2, 3, 4$:
all elliptic and twisted traces are strictly nonzero, proper endoscopic contributions are
strictly nonzero for $n = 2, 3, 4$, and the matching trace comparison
$I_{\mathrm{ell}}^{\mathrm{GL}_n(E), \theta}(\phi) = \frac{1}{2} I_{\mathrm{ell}}^{U(n)}(f^+)
+ \frac{1}{2} I_{\mathrm{ell}}^{U(n)}(f^-)$ holds at every rank $n = 1, 2, 3, 4$. -/
theorem instantiatedTraceComparison_ranks_one_to_four :
    let fPos : ℚ × ℚ := (1, 2)
    let fNeg : ℚ × ℚ := (3, 4)
    let φ : (ℚ × ℚ) × (ℚ × ℚ) × ℚ := (fPos, fNeg, 3)
    (instantiatedTraceComparison.ellipticU 1 fPos = 1 ∧
      instantiatedTraceComparison.ellipticU 1 fNeg = 3 ∧
      instantiatedTraceComparison.twistedGL 1 φ = 2 ∧
      instantiatedTraceComparison.twistedGL 1 φ =
        (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU 1 fPos +
        (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU 1 fNeg) ∧
    (instantiatedTraceComparison.ellipticU 2 fPos = 5 / 2 ∧
      instantiatedTraceComparison.ellipticU 2 fNeg = 7 ∧
      instantiatedTraceComparison.twistedGL 2 φ = 19 / 4 ∧
      instantiatedTraceComparison.twistedGL 2 φ =
        (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU 2 fPos +
        (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU 2 fNeg) ∧
    (instantiatedTraceComparison.ellipticU 3 fPos = 5 ∧
      instantiatedTraceComparison.ellipticU 3 fNeg = 13 ∧
      instantiatedTraceComparison.twistedGL 3 φ = 9 ∧
      instantiatedTraceComparison.twistedGL 3 φ =
        (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU 3 fPos +
        (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU 3 fNeg) ∧
    (instantiatedTraceComparison.ellipticU 4 fPos = 9 ∧
      instantiatedTraceComparison.ellipticU 4 fNeg = 22 ∧
      instantiatedTraceComparison.twistedGL 4 φ = 31 / 2 ∧
      instantiatedTraceComparison.twistedGL 4 φ =
        (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU 4 fPos +
        (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU 4 fNeg) := by
  dsimp only
  simp only [instantiatedTraceComparison_ellipticU, instantiatedTraceComparison_twistedGL,
    properSplitProductSum_one, properSplitProductSum_two, properSplitProductSum_three,
    properSplitProductSum_four, smul_eq_mul]
  norm_num

/-- Verifies that `inductive_proper_endoscopic_matching` and
`twistedGL_eq_half_ellipticU_sum_of_matching` apply directly to `instantiatedTraceComparison`
for all $n \ge 1$ whenever the twisted endoscopic amplitude equals the average of the two
unitary endoscopic amplitudes. -/
theorem instantiatedTraceComparison_inductive_cancel {n : ℕ} (hn : 1 ≤ n)
    (fPos fNeg : ℚ × ℚ) :
    instantiatedTraceComparison.twistedGL n (fPos, fNeg, (fPos.2 + fNeg.2) / 2) =
      (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU n fPos +
      (1 / 2 : ℚ) • instantiatedTraceComparison.ellipticU n fNeg := by
  refine instantiatedTraceComparison.twistedGL_eq_half_ellipticU_sum_of_matching hn
    (fun _ _ _ g ↦ instantiatedPureStdLift g)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ p ↦ by
      change ((p.1.1 : ℚ) * (0 : ℚ)) * ((p.1.2 : ℚ) * (1 : ℚ)) = 0
      ring)
    rfl rfl ?_
  intro p
  change
    ((1 / 2 : ℚ) * ((p.1.1 : ℚ) * ((fPos.2 + fNeg.2) / 2)) +
      (1 / 2 : ℚ) * ((p.1.1 : ℚ) * 0) +
      ∑ q : ProperEndoscopicSplit p.1.1,
        (1 / 4 : ℚ) * (((q.1.1 : ℚ) * 0) * ((q.1.2 : ℚ) * 1))) *
    ((1 / 2 : ℚ) * ((p.1.2 : ℚ) * 1) +
      (1 / 2 : ℚ) * ((p.1.2 : ℚ) * 0) +
      ∑ q : ProperEndoscopicSplit p.1.2,
        (1 / 4 : ℚ) * (((q.1.1 : ℚ) * 0) * ((q.1.2 : ℚ) * 1))) =
    (1 / 2 : ℚ) *
      (((1 / 2 : ℚ) * ((p.1.1 : ℚ) * fPos.2) +
        (1 / 2 : ℚ) * ((p.1.1 : ℚ) * 0) +
        ∑ q : ProperEndoscopicSplit p.1.1,
          (1 / 4 : ℚ) * (((q.1.1 : ℚ) * 0) * ((q.1.2 : ℚ) * 1))) *
      ((1 / 2 : ℚ) * ((p.1.2 : ℚ) * 1) +
        (1 / 2 : ℚ) * ((p.1.2 : ℚ) * 0) +
        ∑ q : ProperEndoscopicSplit p.1.2,
          (1 / 4 : ℚ) * (((q.1.1 : ℚ) * 0) * ((q.1.2 : ℚ) * 1)))) +
    (1 / 2 : ℚ) *
      (((1 / 2 : ℚ) * ((p.1.1 : ℚ) * fNeg.2) +
        (1 / 2 : ℚ) * ((p.1.1 : ℚ) * 0) +
        ∑ q : ProperEndoscopicSplit p.1.1,
          (1 / 4 : ℚ) * (((q.1.1 : ℚ) * 0) * ((q.1.2 : ℚ) * 1))) *
      ((1 / 2 : ℚ) * ((p.1.2 : ℚ) * 1) +
        (1 / 2 : ℚ) * ((p.1.2 : ℚ) * 0) +
        ∑ q : ProperEndoscopicSplit p.1.2,
          (1 / 4 : ℚ) * (((q.1.1 : ℚ) * 0) * ((q.1.2 : ℚ) * 1))))
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  ring

end TraceComparison

end ConjugateSelfDualBaseChange
