/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.Supernatural

import PaperLib.Analysis.OperatorAlgebraClassification.GlimmSupernatural
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Asymptotic Equivalence and Baer–Steinitz Types of Supernatural Numbers

This module develops prime spectra, asymptotic equivalence (also called Baer–Steinitz equivalence),
and the quotient poset/monoid of Baer–Steinitz types for supernatural numbers
(`TauCeti.Supernatural`).

Two supernatural numbers `s` and `t` are asymptotically equivalent (`AsymptoticEquiv s t`) when
there exist positive integers `m, n : ℕ+` such that `ofNat m * s = ofNat n * t`. Equivalently,
`s` and `t` agree at all but finitely many primes and have identical infinite-exponent prime
spectra. The quotient `BaerType := Quotient asymptoticSetoid` carries a canonical commutative
monoid structure, a join-semilattice structure with `⊥ = 1` and `⊤`, and a
divisibility-up-to-integers partial order `a ≤ b` characterized both by `∃ m : ℕ+, s ≤ ofNat m * t`
and by the existence of representatives `s', t'` with `s' ≤ t'`.

## Main declarations

* `PaperLib.NumberTheory.Supernatural.primeSpectrum`: the set of primes dividing a supernatural
  number (`s p ≠ 0`).
* `PaperLib.NumberTheory.Supernatural.finitePrimeSpectrum`: the set of primes with positive finite
  exponent.
* `PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum`: the set of primes with infinite
  exponent (`s p = ⊤`).
* `PaperLib.NumberTheory.Supernatural.disjoint_finitePrimeSpectrum_infinitePrimeSpectrum`,
  `PaperLib.NumberTheory.Supernatural.finitePrimeSpectrum_union_infinitePrimeSpectrum`,
  `PaperLib.NumberTheory.Supernatural.finitePrimeSpectrum_eq_sdiff`: disjoint partition of
  `primeSpectrum`.
* `PaperLib.NumberTheory.Supernatural.AsymptoticEquiv`,
  `PaperLib.NumberTheory.Supernatural.asymptoticSetoid`: asymptotic equivalence
  `∃ m n : ℕ+, ofNat m * s = ofNat n * t` and its `Setoid`.
* `PaperLib.NumberTheory.Supernatural.asymptoticEquiv_iff`,
  `PaperLib.NumberTheory.Supernatural.asymptoticEquiv_iff_infinitePrimeSpectrum`: primewise
  characterization of asymptotic equivalence.
* `PaperLib.NumberTheory.Supernatural.not_asymptoticEquiv_of_almostDisjoint`: almost-disjointness
  criterion for non-equivalence of supernatural numbers with infinite prime spectra.
* `PaperLib.NumberTheory.BaerType`: the quotient of `Supernatural` by `asymptoticSetoid`, equipped
  with `CommMonoid`, `SemilatticeSup`, `OrderBot`, `OrderTop`, `PartialOrder`, and
  `IsOrderedMonoid` instances.
* `PaperLib.NumberTheory.BaerType.mk_le_mk_iff`,
  `PaperLib.NumberTheory.BaerType.le_iff_exists_rep_le`: characterizations of the Baer partial
  order.
* `PaperLib.NumberTheory.BaerType.infinitePrimeSpectrum`,
  `PaperLib.NumberTheory.BaerType.HasFinitePrimeSpectrum`,
  `PaperLib.NumberTheory.BaerType.HasInfiniteFinitePrimeSpectrum`: type-level spectral invariants.
-/

public section

namespace PaperLib.NumberTheory.Supernatural

open TauCeti
open TauCeti.Supernatural

section PrimeSpectra

/-- The prime spectrum of a supernatural number `s`, consisting of all rational primes `p` at
which `s` has nonzero exponent. -/
@[expose]
def primeSpectrum (s : Supernatural) : Set Nat.Primes := {p | s p ≠ 0}

/-- Definitional unfolding of `PaperLib.NumberTheory.Supernatural.primeSpectrum`. -/
theorem primeSpectrum_def (s : Supernatural) : primeSpectrum s = {p | s p ≠ 0} := rfl

@[simp, grind =]
theorem mem_primeSpectrum_iff {s : Supernatural} {p : Nat.Primes} :
    p ∈ primeSpectrum s ↔ s p ≠ 0 := Iff.rfl

/-- `primeSpectrum s` coincides with the support `s.support`. -/
theorem primeSpectrum_eq_support (s : Supernatural) : primeSpectrum s = s.support := by
  ext p; rw [mem_primeSpectrum_iff, mem_support]

/-- The finite prime spectrum of a supernatural number `s`, consisting of all rational primes `p`
with strictly positive finite exponent `0 < s p < ⊤`. -/
@[expose]
def finitePrimeSpectrum (s : Supernatural) : Set Nat.Primes := {p | 0 < s p ∧ s p ≠ ⊤}

/-- Definitional unfolding of `PaperLib.NumberTheory.Supernatural.finitePrimeSpectrum`. -/
theorem finitePrimeSpectrum_def (s : Supernatural) :
    finitePrimeSpectrum s = {p | 0 < s p ∧ s p ≠ ⊤} := rfl

@[simp, grind =]
theorem mem_finitePrimeSpectrum_iff {s : Supernatural} {p : Nat.Primes} :
    p ∈ finitePrimeSpectrum s ↔ 0 < s p ∧ s p ≠ ⊤ := Iff.rfl

/-- Membership in `finitePrimeSpectrum s` expressed using `< ⊤`. -/
theorem mem_finitePrimeSpectrum_iff_lt_top {s : Supernatural} {p : Nat.Primes} :
    p ∈ finitePrimeSpectrum s ↔ 0 < s p ∧ s p < ⊤ := by simp [lt_top_iff_ne_top]

/-- The infinite prime spectrum of a supernatural number `s`, consisting of all rational primes `p`
at which `s` has exponent `⊤`. -/
@[expose]
def infinitePrimeSpectrum (s : Supernatural) : Set Nat.Primes := {p | s p = ⊤}

/-- Definitional unfolding of `PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum`. -/
theorem infinitePrimeSpectrum_def (s : Supernatural) :
    infinitePrimeSpectrum s = {p | s p = ⊤} := rfl

@[simp, grind =]
theorem mem_infinitePrimeSpectrum_iff {s : Supernatural} {p : Nat.Primes} :
    p ∈ infinitePrimeSpectrum s ↔ s p = ⊤ := Iff.rfl

/-- Every prime in `finitePrimeSpectrum s` lies in `primeSpectrum s`. -/
theorem finitePrimeSpectrum_subset_primeSpectrum (s : Supernatural) :
    finitePrimeSpectrum s ⊆ primeSpectrum s := fun _ hp ↦
  ne_of_gt hp.1

/-- Every prime in `infinitePrimeSpectrum s` lies in `primeSpectrum s`. -/
theorem infinitePrimeSpectrum_subset_primeSpectrum (s : Supernatural) :
    infinitePrimeSpectrum s ⊆ primeSpectrum s := fun _ hp ↦ by
  rw [mem_infinitePrimeSpectrum_iff] at hp
  rw [mem_primeSpectrum_iff, hp]
  exact ENat.top_ne_zero

/-- The finite and infinite prime spectra of a supernatural number are disjoint. -/
theorem disjoint_finitePrimeSpectrum_infinitePrimeSpectrum (s : Supernatural) :
    Disjoint (finitePrimeSpectrum s) (infinitePrimeSpectrum s) :=
  Set.disjoint_left.mpr fun _ hfin hinf ↦ hfin.2 hinf

/-- The prime spectrum of `s` is the union of its finite and infinite prime spectra. -/
theorem finitePrimeSpectrum_union_infinitePrimeSpectrum (s : Supernatural) :
    finitePrimeSpectrum s ∪ infinitePrimeSpectrum s = primeSpectrum s := by
  ext p
  by_cases htop : s p = ⊤
  · simp [htop]
  · simp [htop, pos_iff_ne_zero]

/-- The finite prime spectrum equals `primeSpectrum s \ infinitePrimeSpectrum s`. -/
theorem finitePrimeSpectrum_eq_sdiff (s : Supernatural) :
    finitePrimeSpectrum s = primeSpectrum s \ infinitePrimeSpectrum s := by
  ext p
  simp [pos_iff_ne_zero]

/-- `primeSpectrum` is monotone with respect to supernatural divisibility (`≤`). -/
theorem primeSpectrum_mono : Monotone primeSpectrum := fun _ _ hst _ hp h0 ↦
  hp (le_bot_iff.mp ((le_iff.mp hst _) |>.trans_eq h0))

/-- `infinitePrimeSpectrum` is monotone with respect to supernatural divisibility (`≤`). -/
theorem infinitePrimeSpectrum_mono : Monotone infinitePrimeSpectrum := fun _ _ hst _ hp ↦
  top_unique (hp ▸ le_iff.mp hst _)

@[simp]
theorem primeSpectrum_bot_eq_empty : primeSpectrum (⊥ : Supernatural) = ∅ := by ext p; simp

/-- The prime spectrum of `1` is empty. -/
theorem primeSpectrum_one_eq_empty : primeSpectrum (1 : Supernatural) = ∅ := by
  rw [one_eq_bot, primeSpectrum_bot_eq_empty]

@[simp]
theorem finitePrimeSpectrum_bot_eq_empty : finitePrimeSpectrum (⊥ : Supernatural) = ∅ := by
  ext p; simp

/-- The finite prime spectrum of `1` is empty. -/
theorem finitePrimeSpectrum_one_eq_empty : finitePrimeSpectrum (1 : Supernatural) = ∅ := by
  rw [one_eq_bot, finitePrimeSpectrum_bot_eq_empty]

@[simp]
theorem infinitePrimeSpectrum_bot_eq_empty : infinitePrimeSpectrum (⊥ : Supernatural) = ∅ := by
  ext p; simp

/-- The infinite prime spectrum of `1` is empty. -/
theorem infinitePrimeSpectrum_one_eq_empty : infinitePrimeSpectrum (1 : Supernatural) = ∅ := by
  rw [one_eq_bot, infinitePrimeSpectrum_bot_eq_empty]

@[simp]
theorem primeSpectrum_top_eq_univ : primeSpectrum (⊤ : Supernatural) = Set.univ := by ext p; simp

@[simp]
theorem infinitePrimeSpectrum_top_eq_univ :
    infinitePrimeSpectrum (⊤ : Supernatural) = Set.univ := by ext p; simp

@[simp]
theorem finitePrimeSpectrum_top_eq_empty : finitePrimeSpectrum (⊤ : Supernatural) = ∅ := by
  ext p; simp

@[simp]
theorem infinitePrimeSpectrum_ofNat_eq_empty (m : ℕ+) :
    infinitePrimeSpectrum (ofNat m) = ∅ := by ext p; simp [ENat.natCast_ne_top]

/-- The prime spectrum of a positive integer `m : ℕ+` is the set of primes dividing `m`. -/
theorem primeSpectrum_ofNat (m : ℕ+) :
    primeSpectrum (ofNat m) = {p : Nat.Primes | (p : ℕ) ∣ (m : ℕ)} := by
  ext p
  rw [mem_primeSpectrum_iff, ofNat_apply_eq_factorization, Set.mem_ofPred_eq,
    Nat.cast_ne_zero, ← Nat.one_le_iff_ne_zero,
    ← Nat.Prime.dvd_iff_one_le_factorization p.prop m.ne_zero]

/-- The finite prime spectrum of `ofNat m` equals `{p : Nat.Primes | (p : ℕ) ∣ (m : ℕ)}`. -/
theorem finitePrimeSpectrum_ofNat (m : ℕ+) :
    finitePrimeSpectrum (ofNat m) = {p : Nat.Primes | (p : ℕ) ∣ (m : ℕ)} := by
  rw [finitePrimeSpectrum_eq_sdiff, infinitePrimeSpectrum_ofNat_eq_empty, Set.sdiff_empty,
    primeSpectrum_ofNat]

/-- Every positive integer has a finite prime spectrum. -/
theorem finite_primeSpectrum_ofNat (m : ℕ+) : (primeSpectrum (ofNat m)).Finite := by
  rw [primeSpectrum_eq_support]
  exact (isNatural_iff.mp (isNatural_ofNat m)).1

/-- The prime spectrum of a nontrivial prime power `p ^ n` is the singleton `{p}`. -/
theorem primeSpectrum_primePower_of_ne_zero {p : Nat.Primes} {n : ℕ∞} (hn : n ≠ 0) :
    primeSpectrum (primePower p n) = {p} := by
  ext q; by_cases hqp : q = p <;> simp [hqp, hn]

@[simp]
theorem primeSpectrum_primePower_top (p : Nat.Primes) :
    primeSpectrum (primePower p ⊤) = {p} :=
  primeSpectrum_primePower_of_ne_zero ENat.top_ne_zero

@[simp]
theorem infinitePrimeSpectrum_primePower_top (p : Nat.Primes) :
    infinitePrimeSpectrum (primePower p ⊤) = {p} := by
  ext q; by_cases hqp : q = p <;> simp [hqp]

@[simp]
theorem finitePrimeSpectrum_primePower_top (p : Nat.Primes) :
    finitePrimeSpectrum (primePower p ⊤) = ∅ := by
  rw [finitePrimeSpectrum_eq_sdiff, primeSpectrum_primePower_top,
    infinitePrimeSpectrum_primePower_top, Set.sdiff_self]

/-- A prime power with finite exponent has empty infinite prime spectrum. -/
theorem infinitePrimeSpectrum_primePower_of_ne_top {p : Nat.Primes} {n : ℕ∞} (hn : n ≠ ⊤) :
    infinitePrimeSpectrum (primePower p n) = ∅ := by
  ext q; by_cases hqp : q = p <;> simp [hqp, hn]

/-- A prime power with strictly positive finite exponent has finite prime spectrum `{p}`. -/
theorem finitePrimeSpectrum_primePower {p : Nat.Primes} {n : ℕ∞} (h0 : n ≠ 0) (ht : n ≠ ⊤) :
    finitePrimeSpectrum (primePower p n) = {p} := by
  rw [finitePrimeSpectrum_eq_sdiff, primeSpectrum_primePower_of_ne_zero h0,
    infinitePrimeSpectrum_primePower_of_ne_top ht, Set.sdiff_empty]

@[simp]
theorem primeSpectrum_mul (s t : Supernatural) :
    primeSpectrum (s * t) = primeSpectrum s ∪ primeSpectrum t := by
  ext p
  simp only [Set.mem_union, mem_primeSpectrum_iff, mul_apply, ne_eq, ← not_and_or, add_eq_zero]

@[simp]
theorem infinitePrimeSpectrum_mul (s t : Supernatural) :
    infinitePrimeSpectrum (s * t) = infinitePrimeSpectrum s ∪ infinitePrimeSpectrum t := by
  ext p; simp [ENat.add_eq_top]

/-- The finite prime spectrum of a product `s * t` removes all infinite-exponent primes of either
factor from the union of their finite prime spectra. -/
theorem finitePrimeSpectrum_mul (s t : Supernatural) :
    finitePrimeSpectrum (s * t) =
      (finitePrimeSpectrum s ∪ finitePrimeSpectrum t) \
        (infinitePrimeSpectrum s ∪ infinitePrimeSpectrum t) := by
  rw [finitePrimeSpectrum_eq_sdiff, primeSpectrum_mul, infinitePrimeSpectrum_mul,
    ← finitePrimeSpectrum_union_infinitePrimeSpectrum s,
    ← finitePrimeSpectrum_union_infinitePrimeSpectrum t]
  ext p
  simp only [Set.mem_sdiff, Set.mem_union]
  tauto

/-- The finite prime spectrum of `ofNat m * s` adds the prime divisors of `m` away from the
infinite-exponent primes of `s`. -/
theorem finitePrimeSpectrum_of_ofNat_mul (m : ℕ+) (s : Supernatural) :
    finitePrimeSpectrum (ofNat m * s) =
      (finitePrimeSpectrum s ∪ primeSpectrum (ofNat m)) \ infinitePrimeSpectrum s := by
  rw [finitePrimeSpectrum_mul, infinitePrimeSpectrum_ofNat_eq_empty, Set.empty_union,
    finitePrimeSpectrum_eq_sdiff (ofNat m), infinitePrimeSpectrum_ofNat_eq_empty, Set.sdiff_empty,
    Set.union_comm]

/-- Multiplying by `ofNat m` does not change the infinite prime spectrum. -/
theorem infinitePrimeSpectrum_ofNat_mul (m : ℕ+) (s : Supernatural) :
    infinitePrimeSpectrum (ofNat m * s) = infinitePrimeSpectrum s := by
  simp

@[simp]
theorem primeSpectrum_sup (s t : Supernatural) :
    primeSpectrum (s ⊔ t) = primeSpectrum s ∪ primeSpectrum t := by
  ext p
  simp only [Set.mem_union, mem_primeSpectrum_iff, sup_apply, ne_eq, ← not_and_or, ← bot_eq_zero]
  exact not_congr sup_eq_bot_iff

@[simp]
theorem infinitePrimeSpectrum_sup (s t : Supernatural) :
    infinitePrimeSpectrum (s ⊔ t) = infinitePrimeSpectrum s ∪ infinitePrimeSpectrum t := by
  ext p
  simp only [Set.mem_union, mem_infinitePrimeSpectrum_iff, sup_apply]
  exact max_eq_top

/-- The finite prime spectrum of `s ⊔ t` removes all infinite-exponent primes of `s` and `t` from
the union of their finite prime spectra. -/
theorem finitePrimeSpectrum_sup (s t : Supernatural) :
    finitePrimeSpectrum (s ⊔ t) =
      (finitePrimeSpectrum s ∪ finitePrimeSpectrum t) \
        (infinitePrimeSpectrum s ∪ infinitePrimeSpectrum t) := by
  rw [finitePrimeSpectrum_eq_sdiff, primeSpectrum_sup, infinitePrimeSpectrum_sup,
    ← finitePrimeSpectrum_union_infinitePrimeSpectrum s,
    ← finitePrimeSpectrum_union_infinitePrimeSpectrum t]
  ext p
  simp only [Set.mem_sdiff, Set.mem_union]
  tauto

@[simp]
theorem primeSpectrum_iSup {ι : Sort*} (f : ι → Supernatural) :
    primeSpectrum (⨆ i, f i) = ⋃ i, primeSpectrum (f i) := by
  ext p
  rw [Set.mem_iUnion, mem_primeSpectrum_iff, iSup_apply]
  simp only [mem_primeSpectrum_iff, ← bot_eq_zero, ne_eq, iSup_eq_bot, not_forall]

end PrimeSpectra

section AsymptoticEquivalence

/-- Two supernatural numbers `s` and `t` are asymptotically equivalent (or Baer–Steinitz
equivalent) if there exist positive integers `m, n : ℕ+` with `ofNat m * s = ofNat n * t`. -/
@[expose]
def AsymptoticEquiv (s t : Supernatural) : Prop :=
  ∃ m n : ℕ+, ofNat m * s = ofNat n * t

/-- Definitional unfolding of `PaperLib.NumberTheory.Supernatural.AsymptoticEquiv`. -/
theorem asymptoticEquiv_def {s t : Supernatural} :
    AsymptoticEquiv s t ↔ ∃ m n : ℕ+, ofNat m * s = ofNat n * t :=
  Iff.rfl

/-- Characterization of `AsymptoticEquiv` in terms of `ofNat` scaling equality. -/
theorem asymptoticEquiv_iff_ofNat_mul_eq {s t : Supernatural} :
    AsymptoticEquiv s t ↔ ∃ m n : ℕ+, ofNat m * s = ofNat n * t :=
  Iff.rfl

/-- Asymptotic equivalence is reflexive. -/
@[refl]
theorem asymptoticEquiv_rfl (s : Supernatural) : AsymptoticEquiv s s := ⟨1, 1, rfl⟩

/-- Asymptotic equivalence is symmetric. -/
@[symm]
theorem asymptoticEquiv_symm {s t : Supernatural} (h : AsymptoticEquiv s t) :
    AsymptoticEquiv t s := let ⟨m, n, hmn⟩ := h; ⟨n, m, hmn.symm⟩

/-- Asymptotic equivalence is transitive. -/
@[trans]
theorem asymptoticEquiv_trans {s t u : Supernatural}
    (hst : AsymptoticEquiv s t) (htu : AsymptoticEquiv t u) : AsymptoticEquiv s u := by
  obtain ⟨m₁, n₁, h₁⟩ := hst
  obtain ⟨m₂, n₂, h₂⟩ := htu
  refine ⟨m₂ * m₁, n₁ * n₂, ?_⟩
  calc
    ofNat (m₂ * m₁) * s = ofNat m₂ * (ofNat m₁ * s) := by rw [ofNat_mul, mul_assoc]
    _ = ofNat m₂ * (ofNat n₁ * t) := by rw [h₁]
    _ = ofNat n₁ * (ofNat m₂ * t) := by rw [mul_left_comm]
    _ = ofNat n₁ * (ofNat n₂ * u) := by rw [h₂]
    _ = ofNat (n₁ * n₂) * u := by rw [ofNat_mul, mul_assoc]

/-- Symmetry equivalence for `AsymptoticEquiv`. -/
theorem asymptoticEquiv_comm {s t : Supernatural} : AsymptoticEquiv s t ↔ AsymptoticEquiv t s :=
  ⟨asymptoticEquiv_symm, asymptoticEquiv_symm⟩

/-- The setoid on `Supernatural` induced by asymptotic equivalence. -/
@[expose]
def asymptoticSetoid : Setoid Supernatural :=
  ⟨AsymptoticEquiv, ⟨asymptoticEquiv_rfl, asymptoticEquiv_symm, asymptoticEquiv_trans⟩⟩

/-- Exact primewise characterization of asymptotic equivalence: `AsymptoticEquiv s t` holds if and
only if `s` and `t` disagree at only finitely many primes and take the value `⊤` at the same
primes. -/
theorem asymptoticEquiv_iff {s t : Supernatural} :
    AsymptoticEquiv s t ↔
      ({p : Nat.Primes | s p ≠ t p}.Finite ∧ ∀ p : Nat.Primes, s p = ⊤ ↔ t p = ⊤) := by
  refine TauCeti.Supernatural.exists_ofNat_mul_eq_iff.trans ?_
  simp only [Set.ext_iff, Set.mem_ofPred_eq, and_comm]

/-- Prime-spectrum formulation of `asymptoticEquiv_iff`: `s` and `t` disagree at only finitely many
primes and share the same `infinitePrimeSpectrum`. -/
theorem asymptoticEquiv_iff_infinitePrimeSpectrum {s t : Supernatural} :
    AsymptoticEquiv s t ↔
      ({p : Nat.Primes | s p ≠ t p}.Finite ∧ infinitePrimeSpectrum s = infinitePrimeSpectrum t) :=
  asymptoticEquiv_iff.trans
    (and_congr_right fun _ ↦ by simp only [Set.ext_iff, mem_infinitePrimeSpectrum_iff])

/-- Asymptotically equivalent supernatural numbers have the same infinite prime spectrum. -/
theorem AsymptoticEquiv.infinitePrimeSpectrum_eq {s t : Supernatural} (h : AsymptoticEquiv s t) :
    infinitePrimeSpectrum s = infinitePrimeSpectrum t :=
  (asymptoticEquiv_iff_infinitePrimeSpectrum.mp h).2

/-- The symmetric difference of the prime spectra of asymptotically equivalent supernatural numbers
is finite. -/
theorem AsymptoticEquiv.symmDiff_primeSpectrum_finite {s t : Supernatural}
    (h : AsymptoticEquiv s t) :
    (symmDiff (primeSpectrum s) (primeSpectrum t)).Finite := by
  refine (asymptoticEquiv_iff.mp h).1.subset fun p hp ↦ ?_
  rw [Set.mem_symmDiff, mem_primeSpectrum_iff, mem_primeSpectrum_iff] at hp
  rcases hp with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · exact fun heq ↦ ht (heq ▸ hs)
  · exact fun heq ↦ hs (heq.symm ▸ ht)

/-- The symmetric difference of the finite prime spectra of asymptotically equivalent supernatural
numbers is finite. -/
theorem AsymptoticEquiv.symmDiff_finitePrimeSpectrum_finite {s t : Supernatural}
    (h : AsymptoticEquiv s t) :
    (symmDiff (finitePrimeSpectrum s) (finitePrimeSpectrum t)).Finite := by
  refine (asymptoticEquiv_iff.mp h).1.subset fun p hp ↦ ?_
  rw [Set.mem_symmDiff, mem_finitePrimeSpectrum_iff, mem_finitePrimeSpectrum_iff] at hp
  rcases hp with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · exact fun heq ↦ ht (heq ▸ hs)
  · exact fun heq ↦ hs (heq.symm ▸ ht)

private lemma finite_iff_of_symmDiff_finite {α : Type*} {A B : Set α}
    (h : (symmDiff A B).Finite) : A.Finite ↔ B.Finite := by
  classical
  refine ⟨fun hA ↦ (hA.union h).subset fun x hx ↦ ?_, fun hB ↦ (hB.union h).subset fun x hx ↦ ?_⟩
  · by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hx, hxA⟩))
  · by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hxB⟩))

/-- Finiteness of `primeSpectrum` is invariant under asymptotic equivalence. -/
theorem AsymptoticEquiv.primeSpectrum_finite_iff {s t : Supernatural} (h : AsymptoticEquiv s t) :
    (primeSpectrum s).Finite ↔ (primeSpectrum t).Finite :=
  finite_iff_of_symmDiff_finite h.symmDiff_primeSpectrum_finite

/-- Finiteness of `finitePrimeSpectrum` is invariant under asymptotic equivalence. -/
theorem AsymptoticEquiv.finitePrimeSpectrum_finite_iff {s t : Supernatural}
    (h : AsymptoticEquiv s t) :
    (finitePrimeSpectrum s).Finite ↔ (finitePrimeSpectrum t).Finite :=
  finite_iff_of_symmDiff_finite h.symmDiff_finitePrimeSpectrum_finite

/-- Supernatural numbers whose prime spectra have infinite symmetric difference are not
asymptotically equivalent. -/
theorem AsymptoticEquiv.not_of_symmDiff_primeSpectrum_infinite {s t : Supernatural}
    (h : (symmDiff (primeSpectrum s) (primeSpectrum t)).Infinite) :
    ¬AsymptoticEquiv s t :=
  fun heq ↦ h heq.symmDiff_primeSpectrum_finite

/-- Almost-disjointness criterion: if `primeSpectrum s` is infinite and `primeSpectrum s ∩
primeSpectrum t` is finite, then `s` and `t` are not asymptotically equivalent. -/
theorem not_asymptoticEquiv_of_almostDisjoint {s t : Supernatural}
    (hs : (primeSpectrum s).Infinite) (hst : (primeSpectrum s ∩ primeSpectrum t).Finite) :
    ¬AsymptoticEquiv s t := by
  intro heq
  apply hs
  refine (hst.union heq.symmDiff_primeSpectrum_finite).subset fun p hp ↦ ?_
  by_cases hpt : p ∈ primeSpectrum t
  · exact Or.inl ⟨hp, hpt⟩
  · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hp, hpt⟩))

/-- Every positive integer is asymptotically equivalent to `1`. -/
theorem asymptoticEquiv_ofNat_one (m : ℕ+) : AsymptoticEquiv (ofNat m) 1 :=
  ⟨1, m, by rw [ofNat_one, one_mul, mul_one]⟩

/-- Multiplying a supernatural number by `ofNat m` preserves its asymptotic equivalence class. -/
theorem asymptoticEquiv_ofNat_mul (m : ℕ+) (s : Supernatural) :
    AsymptoticEquiv (ofNat m * s) s :=
  ⟨1, m, by rw [ofNat_one, one_mul]⟩

/-- Asymptotic equivalence is a congruence for supernatural multiplication. -/
theorem AsymptoticEquiv.mul {s₁ s₂ t₁ t₂ : Supernatural}
    (h₁ : AsymptoticEquiv s₁ t₁) (h₂ : AsymptoticEquiv s₂ t₂) :
    AsymptoticEquiv (s₁ * s₂) (t₁ * t₂) := by
  obtain ⟨m₁, n₁, hm₁⟩ := h₁
  obtain ⟨m₂, n₂, hm₂⟩ := h₂
  refine ⟨m₁ * m₂, n₁ * n₂, ?_⟩
  calc
    ofNat (m₁ * m₂) * (s₁ * s₂) = (ofNat m₁ * s₁) * (ofNat m₂ * s₂) := by
      rw [ofNat_mul]; ac_rfl
    _ = (ofNat n₁ * t₁) * (ofNat n₂ * t₂) := by rw [hm₁, hm₂]
    _ = ofNat (n₁ * n₂) * (t₁ * t₂) := by rw [ofNat_mul]; ac_rfl

/-- Asymptotic equivalence is a congruence for the supernatural least common multiple (`⊔`). -/
theorem AsymptoticEquiv.sup {s₁ s₂ t₁ t₂ : Supernatural}
    (h₁ : AsymptoticEquiv s₁ t₁) (h₂ : AsymptoticEquiv s₂ t₂) :
    AsymptoticEquiv (s₁ ⊔ s₂) (t₁ ⊔ t₂) := by
  obtain ⟨hfin₁, htop₁⟩ := asymptoticEquiv_iff.mp h₁
  obtain ⟨hfin₂, htop₂⟩ := asymptoticEquiv_iff.mp h₂
  refine asymptoticEquiv_iff.mpr ⟨(hfin₁.union hfin₂).subset fun p hp ↦ ?_, fun p ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, sup_apply] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    exact hp (by rw [hnot.1, hnot.2])
  · simp only [sup_apply]
    exact max_eq_top.trans (or_congr (htop₁ p) (htop₂ p)) |>.trans max_eq_top.symm

/-- Antisymmetry up to positive integer scaling: if `s ≤ ofNat m * t` and `t ≤ ofNat n * s`, then
`s` and `t` are asymptotically equivalent. -/
theorem AsymptoticEquiv.of_le_of_le_ofNat_mul {s t : Supernatural} {m n : ℕ+}
    (h₁ : s ≤ ofNat m * t) (h₂ : t ≤ ofNat n * s) : AsymptoticEquiv s t := by
  refine asymptoticEquiv_iff.mpr ⟨?_, fun p ↦ ?_⟩
  · refine ((finite_primeSpectrum_ofNat m).union (finite_primeSpectrum_ofNat n)).subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, mem_primeSpectrum_iff]
    by_contra hnot
    push Not at hnot
    have hp₁ := le_iff.mp h₁ p
    have hp₂ := le_iff.mp h₂ p
    rw [mul_apply, hnot.1, zero_add] at hp₁
    rw [mul_apply, hnot.2, zero_add] at hp₂
    exact hp (le_antisymm hp₁ hp₂)
  · have hm_top : ofNat m p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
    have hn_top : ofNat n p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
    refine ⟨fun hs ↦ ?_, fun ht ↦ ?_⟩
    · have htop : ofNat m p + t p = ⊤ := top_unique (by simpa [hs, mul_apply] using le_iff.mp h₁ p)
      exact (ENat.add_eq_top.mp htop).resolve_left hm_top
    · have htop : ofNat n p + s p = ⊤ := top_unique (by simpa [ht, mul_apply] using le_iff.mp h₂ p)
      exact (ENat.add_eq_top.mp htop).resolve_left hn_top

private lemma one_le_ofNat (m : ℕ+) : (1 : Supernatural) ≤ ofNat m := by
  rw [TauCeti.Supernatural.one_eq_bot]; exact bot_le

private lemma supernatural_mul_le_mul_left {a b : Supernatural} (hab : a ≤ b) (c : Supernatural) :
    a * c ≤ b * c := le_iff.mpr fun p ↦ add_le_add_left (le_iff.mp hab p) (c p)

private lemma supernatural_mul_le_mul_right {a b : Supernatural} (hab : a ≤ b) (c : Supernatural) :
    c * a ≤ c * b := le_iff.mpr fun p ↦ add_le_add_right (le_iff.mp hab p) (c p)

private lemma le_ofNat_mul_self (m : ℕ+) (s : Supernatural) : s ≤ ofNat m * s := by
  simpa only [one_mul] using supernatural_mul_le_mul_left (one_le_ofNat m) s

/-- Asymptotic equivalence respects the divisibility-up-to-positive-integers preorder. -/
theorem AsymptoticEquiv.exists_le_ofNat_mul_iff {s₁ t₁ s₂ t₂ : Supernatural}
    (hs : AsymptoticEquiv s₁ s₂) (ht : AsymptoticEquiv t₁ t₂) :
    (∃ m : ℕ+, s₁ ≤ ofNat m * t₁) ↔ ∃ m : ℕ+, s₂ ≤ ofNat m * t₂ := by
  suffices h : ∀ {a₁ b₁ a₂ b₂ : Supernatural},
      AsymptoticEquiv a₁ a₂ → AsymptoticEquiv b₁ b₂ →
      (∃ m : ℕ+, a₁ ≤ ofNat m * b₁) → ∃ m : ℕ+, a₂ ≤ ofNat m * b₂ from
    ⟨h hs ht, h (asymptoticEquiv_symm hs) (asymptoticEquiv_symm ht)⟩
  rintro a₁ b₁ a₂ b₂ ⟨k₁, l₁, hl₁⟩ ⟨k₂, l₂, hl₂⟩ ⟨m, hm⟩
  refine ⟨k₁ * m * l₂, ?_⟩
  calc
    a₂ ≤ ofNat (l₁ * k₂) * a₂ := le_ofNat_mul_self (l₁ * k₂) a₂
    _ = ofNat k₂ * (ofNat l₁ * a₂) := by rw [ofNat_mul]; ac_rfl
    _ = ofNat k₂ * (ofNat k₁ * a₁) := by rw [← hl₁]
    _ ≤ ofNat k₂ * (ofNat k₁ * (ofNat m * b₁)) :=
      supernatural_mul_le_mul_right (supernatural_mul_le_mul_right hm (ofNat k₁)) (ofNat k₂)
    _ = ofNat (k₁ * m) * (ofNat k₂ * b₁) := by rw [ofNat_mul]; ac_rfl
    _ = ofNat (k₁ * m) * (ofNat l₂ * b₂) := by rw [hl₂]
    _ = ofNat (k₁ * m * l₂) * b₂ := by simp only [ofNat_mul]; ac_rfl

end AsymptoticEquivalence

end PaperLib.NumberTheory.Supernatural

namespace PaperLib.NumberTheory

open TauCeti TauCeti.Supernatural PaperLib.NumberTheory.Supernatural

/-- The type of Baer–Steinitz types of supernatural numbers: the quotient of `Supernatural` by
asymptotic equivalence. -/
@[expose]
def BaerType : Type :=
  Quotient asymptoticSetoid

namespace BaerType

/-- The canonical projection from supernatural numbers to Baer–Steinitz types. -/
@[expose]
def mk (s : Supernatural) : BaerType :=
  Quotient.mk asymptoticSetoid s

/-- Definitional unfolding of `PaperLib.NumberTheory.BaerType.mk`. -/
theorem mk_def (s : Supernatural) : mk s = Quotient.mk asymptoticSetoid s :=
  rfl

/-- Lift a function invariant under asymptotic equivalence to `BaerType`. -/
@[expose]
def lift {α : Sort*} (f : Supernatural → α)
    (hf : ∀ s t, AsymptoticEquiv s t → f s = f t) : BaerType → α :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {α : Sort*} (f : Supernatural → α)
    (hf : ∀ s t, AsymptoticEquiv s t → f s = f t) (s : Supernatural) :
    lift f hf (mk s) = f s :=
  rfl

/-- Lift a binary function invariant under asymptotic equivalence in both arguments to
`BaerType`. -/
@[expose]
def lift₂ {α : Sort*} (f : Supernatural → Supernatural → α)
    (hf : ∀ s₁ t₁ s₂ t₂, AsymptoticEquiv s₁ s₂ → AsymptoticEquiv t₁ t₂ → f s₁ t₁ = f s₂ t₂) :
    BaerType → BaerType → α :=
  Quotient.lift₂ f hf

@[simp]
theorem lift₂_mk {α : Sort*} (f : Supernatural → Supernatural → α)
    (hf : ∀ s₁ t₁ s₂ t₂, AsymptoticEquiv s₁ s₂ → AsymptoticEquiv t₁ t₂ → f s₁ t₁ = f s₂ t₂)
    (s t : Supernatural) :
    lift₂ f hf (mk s) (mk t) = f s t :=
  rfl

/-- Induction principle for `BaerType` along `BaerType.mk`. -/
theorem ind {motive : BaerType → Prop} (h : ∀ s, motive (mk s)) (a : BaerType) : motive a :=
  Quotient.ind h a

/-- Every Baer–Steinitz type admits a supernatural representative. -/
theorem exists_rep (a : BaerType) : ∃ s : Supernatural, mk s = a :=
  Quotient.exists_rep a

@[simp, grind =]
theorem mk_eq_mk_iff {s t : Supernatural} : mk s = mk t ↔ AsymptoticEquiv s t :=
  Quotient.eq

/-- Two supernatural numbers have the same Baer–Steinitz type if and only if they are
asymptotically equivalent. -/
theorem eq_iff_asymptoticEquiv {s t : Supernatural} : mk s = mk t ↔ AsymptoticEquiv s t :=
  Quotient.eq

/-- Multiplicative identity `1 = [1]` on `BaerType`. -/
instance instOne : One BaerType := ⟨mk 1⟩

/-- Multiplication `[s] * [t] = [s * t]` on `BaerType`. -/
instance instMul : Mul BaerType :=
  ⟨lift₂ (fun s t ↦ mk (s * t)) fun _ _ _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr (h₁.mul h₂)⟩

/-- Join `[s] ⊔ [t] = [s ⊔ t]` on `BaerType`. -/
noncomputable instance instMax : Max BaerType :=
  ⟨lift₂ (fun s t ↦ mk (s ⊔ t)) fun _ _ _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr (h₁.sup h₂)⟩

/-- Least element `⊥ = [⊥] = [1]` on `BaerType`. -/
noncomputable instance instBot : Bot BaerType := ⟨mk ⊥⟩

/-- Greatest element `⊤ = [⊤]` on `BaerType`. -/
noncomputable instance instTop : Top BaerType := ⟨mk ⊤⟩

/-- The Baer–Steinitz type of `1` equals `1`. -/
theorem mk_one : mk (1 : Supernatural) = 1 := rfl

@[simp]
theorem mk_bot : mk (⊥ : Supernatural) = ⊥ := rfl

@[simp]
theorem mk_top : mk (⊤ : Supernatural) = ⊤ := rfl

@[simp]
theorem mk_mul (s t : Supernatural) : mk (s * t) = mk s * mk t := rfl

@[simp]
theorem mk_sup (s t : Supernatural) : mk (s ⊔ t) = mk s ⊔ mk t := rfl

/-- The multiplicative identity `1` of `BaerType` coincides with the least element `⊥`. -/
theorem one_eq_bot : (1 : BaerType) = ⊥ := rfl

@[simp]
theorem mk_ofNat (m : ℕ+) : mk (ofNat m) = 1 := mk_eq_mk_iff.mpr (asymptoticEquiv_ofNat_one m)

/-- The Baer–Steinitz type of `ofNat 1` equals `1`. -/
theorem mk_ofNat_one : mk (ofNat 1) = 1 := mk_ofNat 1

/-- Commutative monoid structure on `BaerType`. -/
instance instCommMonoid : CommMonoid BaerType where
  mul_assoc a b c := by
    induction a using ind with | h s =>
    induction b using ind with | h t =>
    induction c using ind with | h u => exact congrArg mk (mul_assoc s t u)
  one_mul a := by induction a using ind with | h s => exact congrArg mk (one_mul s)
  mul_one a := by induction a using ind with | h s => exact congrArg mk (mul_one s)
  mul_comm a b := by
    induction a using ind with | h s =>
    induction b using ind with | h t => exact congrArg mk (mul_comm s t)

/-- Canonical monoid homomorphism `Supernatural →* BaerType`. -/
@[expose]
def mkMonoidHom : Supernatural →* BaerType where
  toFun := mk
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem mkMonoidHom_apply (s : Supernatural) : mkMonoidHom s = mk s := rfl

/-- Divisibility-up-to-positive-integers relation on `BaerType`. -/
instance instLE : LE BaerType :=
  ⟨lift₂ (fun s t ↦ ∃ m : ℕ+, s ≤ ofNat m * t) fun _ _ _ _ h₁ h₂ ↦
    propext (AsymptoticEquiv.exists_le_ofNat_mul_iff h₁ h₂)⟩

@[grind =]
theorem mk_le_mk_iff {s t : Supernatural} : mk s ≤ mk t ↔ ∃ m : ℕ+, s ≤ ofNat m * t := Iff.rfl

/-- Partial order on `BaerType` induced by divisibility up to positive integers. -/
instance instPartialOrder : PartialOrder BaerType where
  le_refl a := by induction a using ind with | h s => exact ⟨1, by rw [ofNat_one, one_mul]⟩
  le_trans a b c := by
    induction a using ind with | h s =>
    induction b using ind with | h t =>
    induction c using ind with | h u =>
    rintro ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m * n, hm.trans ?_⟩
    rw [ofNat_mul, mul_assoc]
    exact supernatural_mul_le_mul_right hn (ofNat m)
  le_antisymm a b := by
    induction a using ind with | h s =>
    induction b using ind with | h t =>
    intro h₁ h₂
    obtain ⟨m, hm⟩ := mk_le_mk_iff.mp h₁
    obtain ⟨n, hn⟩ := mk_le_mk_iff.mp h₂
    exact mk_eq_mk_iff.mpr (AsymptoticEquiv.of_le_of_le_ofNat_mul hm hn)

/-- Join-semilattice structure on `BaerType`. -/
noncomputable instance instSemilatticeSup : SemilatticeSup BaerType where
  sup := max
  le_sup_left a b := by
    induction a using ind with | h s =>
    induction b using ind with | h t =>
    exact mk_le_mk_iff.mpr ⟨1, by rw [ofNat_one, one_mul]; exact le_sup_left⟩
  le_sup_right a b := by
    induction a using ind with | h s =>
    induction b using ind with | h t =>
    exact mk_le_mk_iff.mpr ⟨1, by rw [ofNat_one, one_mul]; exact le_sup_right⟩
  sup_le a b c := by
    induction a using ind with | h s =>
    induction b using ind with | h t =>
    induction c using ind with | h u =>
    rintro ⟨m, hm⟩ ⟨n, hn⟩
    refine mk_le_mk_iff.mpr ⟨m * n, sup_le (hm.trans ?_) (hn.trans ?_)⟩
    · exact supernatural_mul_le_mul_left (ofNat_le_ofNat_iff.mpr (dvd_mul_right m n)) u
    · exact supernatural_mul_le_mul_left (ofNat_le_ofNat_iff.mpr (dvd_mul_left n m)) u

/-- Least element `⊥ = 1` on `BaerType`. -/
noncomputable instance instOrderBot : OrderBot BaerType where
  bot_le a := by induction a using ind with | h s => exact mk_le_mk_iff.mpr ⟨1, bot_le⟩

/-- Greatest element `⊤` on `BaerType`. -/
noncomputable instance instOrderTop : OrderTop BaerType where
  le_top a := by
    induction a using ind with | h s =>
    exact mk_le_mk_iff.mpr ⟨1, by rw [ofNat_one, one_mul]; exact le_top⟩

/-- Compatibility of multiplication and order on `BaerType`. -/
@[expose]
instance instIsOrderedMonoid : IsOrderedMonoid BaerType where
  mul_le_mul_left a b hab c := by
    induction a using ind with | h s =>
    induction b using ind with | h t =>
    induction c using ind with | h u =>
    obtain ⟨m, hm⟩ := mk_le_mk_iff.mp hab
    exact mk_le_mk_iff.mpr ⟨m, by
      calc s * u ≤ (ofNat m * t) * u := supernatural_mul_le_mul_left hm u
        _ = ofNat m * (t * u) := mul_assoc _ _ _⟩

/-- Representative characterization of the Baer partial order: `a ≤ b` holds if and only if
`a` and `b` have representatives `s, t : Supernatural` with `s ≤ t`. -/
theorem le_iff_exists_rep_le {a b : BaerType} :
    a ≤ b ↔ ∃ s t : Supernatural, mk s = a ∧ mk t = b ∧ s ≤ t := by
  refine ⟨fun hab ↦ ?_, ?_⟩
  · induction a using ind with | h s₀ =>
    induction b using ind with | h t₀ =>
    obtain ⟨m, hm⟩ := mk_le_mk_iff.mp hab
    exact ⟨s₀, ofNat m * t₀, rfl, mk_eq_mk_iff.mpr (asymptoticEquiv_ofNat_mul m t₀), hm⟩
  · rintro ⟨s, t, hs, ht, hst⟩; subst hs ht
    exact mk_le_mk_iff.mpr ⟨1, by rwa [ofNat_one, one_mul]⟩

/-- The infinite prime spectrum of a Baer–Steinitz type `a`, well-defined because asymptotic
equivalence preserves infinite exponents. -/
@[expose]
def infinitePrimeSpectrum : BaerType → Set Nat.Primes :=
  lift PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum
    fun _ _ h ↦ h.infinitePrimeSpectrum_eq

@[simp, grind =]
theorem infinitePrimeSpectrum_mk (s : Supernatural) :
    (mk s).infinitePrimeSpectrum =
      PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum s :=
  rfl

/-- The infinite prime spectrum is monotone with respect to the Baer partial order. -/
theorem infinitePrimeSpectrum_le_of_le {a b : BaerType} (h : a ≤ b) :
    a.infinitePrimeSpectrum ⊆ b.infinitePrimeSpectrum := by
  induction a using ind with | h s =>
  induction b using ind with | h t =>
  obtain ⟨m, hm⟩ := mk_le_mk_iff.mp h
  intro p hp
  rw [infinitePrimeSpectrum_mk, mem_infinitePrimeSpectrum_iff] at hp ⊢
  have hm_top : ofNat m p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
  have htop : ofNat m p + t p = ⊤ := top_unique (by simpa [hp, mul_apply] using le_iff.mp hm p)
  exact (ENat.add_eq_top.mp htop).resolve_left hm_top

/-- A Baer–Steinitz type has finite prime spectrum when its representatives have finite support. -/
@[expose]
def HasFinitePrimeSpectrum : BaerType → Prop :=
  lift (fun s ↦ (primeSpectrum s).Finite) fun _ _ h ↦ propext h.primeSpectrum_finite_iff

@[simp, grind =]
theorem hasFinitePrimeSpectrum_mk (s : Supernatural) :
    (mk s).HasFinitePrimeSpectrum ↔ (primeSpectrum s).Finite := Iff.rfl

/-- A Baer–Steinitz type has infinitely many finite-exponent primes when its representatives have
infinite `finitePrimeSpectrum`. -/
@[expose]
def HasInfiniteFinitePrimeSpectrum : BaerType → Prop :=
  lift (fun s ↦ (finitePrimeSpectrum s).Infinite) fun _ _ h ↦
    propext h.finitePrimeSpectrum_finite_iff.not

@[simp, grind =]
theorem hasInfiniteFinitePrimeSpectrum_mk (s : Supernatural) :
    (mk s).HasInfiniteFinitePrimeSpectrum ↔ (finitePrimeSpectrum s).Infinite := Iff.rfl

/-- Supernatural numbers with infinite, almost disjoint prime spectra define distinct
Baer–Steinitz types. -/
theorem ne_of_almostDisjoint_primeSpectrum {s t : Supernatural}
    (hs : (primeSpectrum s).Infinite) (hst : (primeSpectrum s ∩ primeSpectrum t).Finite) :
    mk s ≠ mk t := by
  rw [ne_eq, mk_eq_mk_iff]; exact not_asymptoticEquiv_of_almostDisjoint hs hst

end BaerType

section Witnesses

/-- Positive equivalence witness: `2^∞` and `6 · 2^∞` are asymptotically equivalent. -/
theorem asymptoticEquiv_two_top_six_mul :
    AsymptoticEquiv (primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤)
      (ofNat ⟨6, by decide⟩ * primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤) :=
  asymptoticEquiv_symm
    (asymptoticEquiv_ofNat_mul ⟨6, by decide⟩ (primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤))

/-- Negative equivalence witness: `2^∞` and `3^∞` are not asymptotically equivalent. -/
theorem not_asymptoticEquiv_two_top_three_top :
    ¬AsymptoticEquiv (primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤)
      (primePower (⟨3, Nat.prime_three⟩ : Nat.Primes) ⊤) := by
  intro h
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hmem := (asymptoticEquiv_iff.mp h).2 p2
  change primePower p2 ⊤ p2 = ⊤ ↔ primePower p3 ⊤ p2 = ⊤ at hmem
  have h2 : primePower p2 ⊤ p2 = ⊤ := primePower_apply_self p2 ⊤
  have h3 : primePower p3 ⊤ p2 = 0 := primePower_apply_of_ne (Subtype.coe_ne_coe.mp (by decide)) ⊤
  rw [h2, h3] at hmem
  exact ENat.zero_ne_top (hmem.mp rfl)

/-- Negative equivalence witness: `2^∞` is not asymptotically equivalent to `∏_p p^1`. -/
theorem not_asymptoticEquiv_two_top_allOnes :
    ¬AsymptoticEquiv (primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤) (ofFun fun _ ↦ 1) := by
  intro h
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hmem := (asymptoticEquiv_iff.mp h).2 p2
  change primePower p2 ⊤ p2 = ⊤ ↔ (ofFun fun _ ↦ (1 : ℕ∞)) p2 = ⊤ at hmem
  have h2 : primePower p2 ⊤ p2 = ⊤ := primePower_apply_self p2 ⊤
  have h1 : (ofFun fun _ ↦ (1 : ℕ∞)) p2 = 1 := ofFun_apply _ p2
  rw [h2, h1] at hmem
  exact ENat.one_ne_top (hmem.mp rfl)

/-- `∏_p p^1` has infinitely many finite prime exponents and empty infinite prime spectrum. -/
theorem hasInfiniteFinitePrimeSpectrum_allOnes :
    (BaerType.mk (ofFun fun _ ↦ 1)).HasInfiniteFinitePrimeSpectrum ∧
      (BaerType.mk (ofFun fun _ ↦ 1)).infinitePrimeSpectrum = ∅ := by
  refine ⟨?_, by ext p; simp [ofFun_apply, ENat.one_ne_top]⟩
  rw [BaerType.hasInfiniteFinitePrimeSpectrum_mk]
  have huniv : finitePrimeSpectrum (ofFun fun _ ↦ 1) = Set.univ := by
    ext p; simp [ofFun_apply, ENat.one_ne_top]
  rw [huniv]
  exact Set.infinite_univ

/-- Strict order witness in `BaerType`: `[2^∞] < [2^∞ · 3^∞]`. -/
theorem BaerType.lt_two_top_mul_three_top :
    BaerType.mk (primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤) <
      BaerType.mk (primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤ *
        primePower (⟨3, Nat.prime_three⟩ : Nat.Primes) ⊤) := by
  refine lt_of_le_not_ge ?_ ?_
  · rw [BaerType.mk_le_mk_iff]
    exact ⟨1, by rw [ofNat_one, one_mul]; intro p; rw [mul_apply]; exact le_self_add⟩
  · intro hle
    let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    have hsub := BaerType.infinitePrimeSpectrum_le_of_le hle
    have hmem : p3 ∈
        (BaerType.mk (primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤ *
          primePower (⟨3, Nat.prime_three⟩ : Nat.Primes) ⊤)).infinitePrimeSpectrum := by
      rw [BaerType.infinitePrimeSpectrum_mk, mem_infinitePrimeSpectrum_iff]
      change (primePower p2 ⊤ * primePower p3 ⊤) p3 = ⊤
      rw [mul_apply, primePower_apply_self, add_top]
    have h2 : p3 ∈
        (BaerType.mk (primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤)).infinitePrimeSpectrum :=
      hsub hmem
    change primePower p2 ⊤ p3 = ⊤ at h2
    rw [primePower_apply_of_ne (Subtype.coe_ne_coe.mp (by decide)) ⊤] at h2
    exact ENat.zero_ne_top h2

/-- Witness of distinct Baer–Steinitz types with empty infinite prime spectra and infinite disjoint
prime spectra (obtained by splitting `Nat.Primes` into even- and odd-indexed primes). -/
theorem BaerType.exists_ne_almostDisjoint_infinite_finite :
    ∃ s t : Supernatural,
      BaerType.mk s ≠ BaerType.mk t ∧
        (BaerType.mk s).HasInfiniteFinitePrimeSpectrum ∧
        (BaerType.mk s).infinitePrimeSpectrum = ∅ ∧
        (BaerType.mk t).HasInfiniteFinitePrimeSpectrum ∧
        (BaerType.mk t).infinitePrimeSpectrum = ∅ ∧
        Disjoint (primeSpectrum s) (primeSpectrum t) := by
  classical
  let e : ℕ ↪ Nat.Primes := Infinite.natEmbedding Nat.Primes
  let s : Supernatural := ofFun fun p ↦ if ∃ k : ℕ, e (2 * k) = p then 1 else 0
  let t : Supernatural := ofFun fun p ↦ if ∃ k : ℕ, e (2 * k + 1) = p then 1 else 0
  have hs_spec : primeSpectrum s = Set.range (fun k : ℕ ↦ e (2 * k)) := by
    ext p; simp [s, ofFun_apply]
  have ht_spec : primeSpectrum t = Set.range (fun k : ℕ ↦ e (2 * k + 1)) := by
    ext p; simp [t, ofFun_apply]
  have hs_inf : (primeSpectrum s).Infinite := by
    rw [hs_spec]
    exact Set.infinite_range_of_injective fun k₁ k₂ hk ↦ by have := e.injective hk; omega
  have ht_inf : (primeSpectrum t).Infinite := by
    rw [ht_spec]
    exact Set.infinite_range_of_injective fun k₁ k₂ hk ↦ by have := e.injective hk; omega
  have hdisj : Disjoint (primeSpectrum s) (primeSpectrum t) := by
    rw [hs_spec, ht_spec, Set.disjoint_iff_inter_eq_empty]
    ext p; rw [Set.mem_inter_iff, Set.mem_range, Set.mem_range]
    refine ⟨?_, False.elim⟩
    rintro ⟨⟨k₁, rfl⟩, ⟨k₂, hk⟩⟩; have := e.injective hk; omega
  have hs_inf_empty : PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum s = ∅ := by
    ext p
    simp only [mem_infinitePrimeSpectrum_iff, s, ofFun_apply, Set.mem_empty_iff_false, iff_false]
    split_ifs <;> simp [ENat.one_ne_top]
  have ht_inf_empty : PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum t = ∅ := by
    ext p
    simp only [mem_infinitePrimeSpectrum_iff, t, ofFun_apply, Set.mem_empty_iff_false, iff_false]
    split_ifs <;> simp [ENat.one_ne_top]
  have hs_fin_inf : (finitePrimeSpectrum s).Infinite := by
    rwa [finitePrimeSpectrum_eq_sdiff, hs_inf_empty, Set.sdiff_empty]
  have ht_fin_inf : (finitePrimeSpectrum t).Infinite := by
    rwa [finitePrimeSpectrum_eq_sdiff, ht_inf_empty, Set.sdiff_empty]
  exact ⟨s, t, BaerType.ne_of_almostDisjoint_primeSpectrum hs_inf
    (by rw [hdisj.inter_eq]; exact Set.finite_empty),
    hs_fin_inf, hs_inf_empty, ht_fin_inf, ht_inf_empty, hdisj⟩

end Witnesses

end PaperLib.NumberTheory
