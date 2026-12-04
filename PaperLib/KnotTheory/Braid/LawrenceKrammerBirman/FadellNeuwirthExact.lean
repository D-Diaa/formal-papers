/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Artin Pure Braid Generators, Combing, Faithfulness, and Fadell–Neuwirth Split Exactness

This module establishes the foundational combinatorial and algebraic theory of the Artin pure braid
groups `pureSubgroup n` in PaperLib under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Artin pure braid generators**: constructs the standard generators `pureBraidGen i j hij`
   (`A_{i, j}` for `0 ≤ i < j < n`), verifies membership in `pureSubgroup n`, and proves
   stabilization along `castSuccHom n`.
2. **Last-strand kernel and Fox derivatives**: defines the last-strand generators `pureLastGen n i`,
   the canonical homomorphism `pureLastHom n : FreeGroup (Fin n) →* BraidGroup (n + 1)` and its
   codomain restriction `pureLastHomPure n`, computes the Artin action conjugation formula, and uses
   Fox derivatives over `ℤ[FreeGroup (Fin n)]` to prove injectivity of `pureLastHom n` and Artin's
   faithfulness theorem `artinRep_injective n`.
3. **Fadell–Neuwirth split exact sequence**: builds the Artin combing isomorphism
   `pureBraidCombingEquiv n : FreeGroup (Fin n) ⋊[pureArtinRep n] pureSubgroup n ≃*`
   `pureSubgroup (n + 1)`, the strand-forgetting retraction `pureForgetLastHom n`, closure
   generation `pureSubgroup_eq_closure`, the packaged split exactness theorem
   `pureBraid_fadellNeuwirth_splitExact`, and the non-commuting witness
   `pureBraidGen_noncommuting_witness`.

## Main definitions

* `KnotTheory.KrammerGenusThurston.pureBraidGen`: standard Artin pure braid generator `A_{i, j}`.
* `KnotTheory.KrammerGenusThurston.pureLastGen`, `KnotTheory.KrammerGenusThurston.pureLastHom`,
  `KnotTheory.KrammerGenusThurston.pureLastHomPure`: last-strand free generators and homomorphisms
  into `BraidGroup (n + 1)` and `pureSubgroup (n + 1)`.
* `KnotTheory.KrammerGenusThurston.pureArtinRep`,
  `KnotTheory.KrammerGenusThurston.pureCastSuccHom`: restricted Artin action and pure strand
  stabilization.
* `KnotTheory.KrammerGenusThurston.pureBraidCombingEquiv`,
  `KnotTheory.KrammerGenusThurston.pureForgetLastHom`: Artin combing semidirect isomorphism and
  Fadell–Neuwirth strand-forgetting retraction.

## Main results

* `KnotTheory.KrammerGenusThurston.pureBraidGen_mem_pureSubgroup`,
  `KnotTheory.KrammerGenusThurston.castSuccHom_pureBraidGen`: purity and stabilization of
  `A_{i, j}`.
* `KnotTheory.KrammerGenusThurston.pureLastHom_injective`,
  `KnotTheory.KrammerGenusThurston.pureLastHomPure_injective`,
  `KnotTheory.KrammerGenusThurston.artinRep_injective`,
  `KnotTheory.KrammerGenusThurston.pureCastSuccHom_injective`: Fox-derivative injectivity of the
  last-strand kernel map, Artin's faithfulness theorem, and injectivity of pure stabilization.
* `KnotTheory.KrammerGenusThurston.pureForgetLastHom_comp_pureCastSuccHom`,
  `KnotTheory.KrammerGenusThurston.pureForgetLastHom_comp_pureLastHomPure`,
  `KnotTheory.KrammerGenusThurston.pureForgetLastHom_surjective`,
  `KnotTheory.KrammerGenusThurston.pureForgetLastHom_ker`,
  `KnotTheory.KrammerGenusThurston.pureSubgroup_eq_closure`,
  `KnotTheory.KrammerGenusThurston.pureBraid_fadellNeuwirth_splitExact`,
  `KnotTheory.KrammerGenusThurston.pureBraidGen_noncommuting_witness`: split exactness of the
  Fadell–Neuwirth sequence, generator closure of `pureSubgroup n`, and non-commuting witness in
  `pureSubgroup 3` and `pureSubgroup 4`.

## References

* E. Artin, *Theory of braids*, Ann. of Math. (2) **48** (1947), 101–126.
* E. Fadell and L. Neuwirth, *Configuration spaces*, Math. Scand. **10** (1962), 111–118.
* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies **82**,
  Princeton University Press (1974), Ch. 1 (Cor. 1.8.2, Cor. 1.8.3, Thm. 1.4), ISBN 0-691-08149-2.
* C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics **247**, Springer (2008),
  Ch. 1 & Ch. 3.

## Tags

braid group, pure braid group, Artin representation, Fadell-Neuwirth exact sequence, Fox derivative
-/

public section

namespace KnotTheory.KrammerGenusThurston

open TauCeti TauCeti.BraidGroup

/-! ### 1. Artin Pure Braid Generators and Last-Strand Homomorphisms -/

section FadellNeuwirth

private def invSweep (n b : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | k + 1 => invSweep n b k *
      if h : b - (k + 1) < n - 1 then (sigma ⟨b - (k + 1), h⟩)⁻¹ else 1

private lemma invSweep_succ_of_lt {n b k : ℕ} (h : b - (k + 1) < n - 1) :
    invSweep n b (k + 1) = invSweep n b k * (sigma ⟨b - (k + 1), h⟩)⁻¹ := by simp [invSweep, h]

private lemma castSuccHom_invSweep {n b k : ℕ} (hb : b < n) (hk : k ≤ b) :
    castSuccHom n (invSweep n b k) = invSweep (n + 1) b k := by
  induction k with
  | zero => simp [invSweep]
  | succ k ih =>
    rw [invSweep_succ_of_lt (by omega), map_mul, map_inv, ih (by omega),
      invSweep_succ_of_lt (by omega), castSuccHom_sigma]

private lemma sigma_inv_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * (sigma j)⁻¹ = (sigma j)⁻¹ * sigma i :=
  ((Commute.inv_right (sigma_mul_sigma_comm h)).eq)

private lemma sigma_comm_invSweep {n b k : ℕ} (hb : b < n) (hk : k ≤ b)
    (j : Fin (n - 1)) (hj : j.1 + 1 < b - k ∨ b < j.1) :
    sigma j * invSweep n b k = invSweep n b k * sigma j := by
  induction k with
  | zero => simp [invSweep]
  | succ k ih =>
    rw [invSweep_succ_of_lt (by omega), ← mul_assoc, ih (by omega) (by omega), mul_assoc,
      sigma_inv_comm (by dsimp; omega), mul_assoc]

private lemma sigma_mul_invSweep_shift {n b k : ℕ} (hb : b < n) (hk : k ≤ b)
    (j : ℕ) (hj1 : b - k ≤ j) (hj2 : j + 1 < b) :
    sigma ⟨j, by omega⟩ * invSweep n b k = invSweep n b k * sigma ⟨j + 1, by omega⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : b - (k + 1) = j
    · cases k with
      | zero => omega
      | succ k' =>
        rw [invSweep_succ_of_lt (by omega), invSweep_succ_of_lt (by omega)]
        have hcomm := sigma_comm_invSweep hb (by omega : k' ≤ b) ⟨j, by omega⟩
          (Or.inl (by dsimp; omega))
        rw [show (⟨b - (k' + 1), by omega⟩ : Fin (n - 1)) = ⟨j + 1, by omega⟩ from
              Fin.ext (by dsimp; omega),
            show (⟨b - (k' + 1 + 1), by omega⟩ : Fin (n - 1)) = ⟨j, by omega⟩ from
              Fin.ext (by dsimp; omega)]
        set s0 : BraidGroup n := sigma ⟨j, by omega⟩
        set s1 : BraidGroup n := sigma ⟨j + 1, by omega⟩
        have hbr : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
        have hpush : s0 * s1⁻¹ * s0⁻¹ = s1⁻¹ * s0⁻¹ * s1 := by
          simpa [mul_assoc] using congrArg (fun x ↦ s1⁻¹ * s0⁻¹ * x * s1⁻¹ * s0⁻¹) hbr
        calc s0 * (invSweep n b k' * s1⁻¹ * s0⁻¹)
            = invSweep n b k' * (s0 * s1⁻¹ * s0⁻¹) := by rw [← mul_assoc, ← mul_assoc, hcomm]; group
          _ = _ := by rw [hpush]; group
    · rw [invSweep_succ_of_lt (by omega), ← mul_assoc, ih (by omega) (by omega), mul_assoc,
        sigma_inv_comm (Or.inr (by dsimp; omega)), mul_assoc]

private lemma braid_conj_aux {G : Type*} [Group G] {s0 s1 : G} (hbr : s0 * s1 * s0 = s1 * s0 * s1) :
    s0 * s1⁻¹ ^ 2 * s0⁻¹ = s1⁻¹ * s0⁻¹ ^ 2 * s1 ∧
    s0 * (s1⁻¹ * s0⁻¹ ^ 2 * s1) * s0⁻¹ =
      (s1⁻¹ * s0⁻¹ ^ 2 * s1) * s1⁻¹ ^ 2 * (s1⁻¹ * s0⁻¹ ^ 2 * s1)⁻¹ := by
  have hci : s1⁻¹ * s0⁻¹ * s1 = s0 * s1⁻¹ * s0⁻¹ := by
    simpa [mul_assoc] using congrArg Inv.inv
      (show s1⁻¹ * s0 * s1 = s0 * s1 * s0⁻¹ by
        simpa [mul_assoc] using congrArg (fun x ↦ s1⁻¹ * x * s0⁻¹) hbr)
  have hconj2 : s0 * s1⁻¹ ^ 2 * s0⁻¹ = s1⁻¹ * s0⁻¹ ^ 2 * s1 := by
    calc s0 * s1⁻¹ ^ 2 * s0⁻¹ = (s0 * s1⁻¹ * s0⁻¹) * (s0 * s1⁻¹ * s0⁻¹) := by group
      _ = (s1⁻¹ * s0⁻¹ * s1) * (s1⁻¹ * s0⁻¹ * s1) := by rw [← hci]
      _ = _ := by group
  refine ⟨hconj2, ?_⟩
  set A := s1⁻¹ * s0⁻¹ ^ 2 * s1; set B := s1⁻¹ ^ 2
  have hdel : s0 ^ 2 * (B⁻¹ * A⁻¹) = (s0 * s1 * s0) * (s1 * s0 * s1) := by
    rw [show B⁻¹ * A⁻¹ = s1 * s0 ^ 2 * s1 by simp only [A, B]; group, sq]
    calc s0 * s0 * (s1 * (s0 * s0) * s1) = s0 * (s0 * s1 * s0) * (s0 * s1) := by group
      _ = s0 * (s1 * s0 * s1) * (s0 * s1) := by rw [hbr]
      _ = _ := by group
  have hBA_c : s0 * (B⁻¹ * A⁻¹) = (B⁻¹ * A⁻¹) * s0 := mul_left_cancel (a := s0 ^ 2) <| by
    calc s0 ^ 2 * (s0 * (B⁻¹ * A⁻¹)) = s0 * (s0 ^ 2 * (B⁻¹ * A⁻¹)) := by group
      _ = s0 * ((s1 * s0 * s1) * (s0 * s1 * s0)) := by rw [hdel, hbr]
      _ = ((s0 * s1 * s0) * (s1 * s0 * s1)) * s0 := by group
      _ = _ := by rw [← hdel]; group
  have hAB_c : s0 * (A * B) * s0⁻¹ = A * B := by
    simpa [mul_assoc] using (congrArg (fun x ↦ (A * B) * x * (A * B) * s0⁻¹)
      (by rwa [← mul_inv_rev] at hBA_c : s0 * (A * B)⁻¹ = (A * B)⁻¹ * s0)).symm
  have hsp : (s0 * A * s0⁻¹) * A = A * B := by
    calc (s0 * A * s0⁻¹) * A = s0 * (A * B) * s0⁻¹ := by rw [← hconj2]; group
      _ = A * B := hAB_c
  calc s0 * A * s0⁻¹ = ((s0 * A * s0⁻¹) * A) * A⁻¹ := by group
    _ = A * B * A⁻¹ := by rw [hsp]

private lemma invSweep_eq_list_prod (n b k : ℕ) :
    invSweep n b k = ((List.range k).map fun t ↦
      if h : b - (t + 1) < n - 1 then (sigma ⟨b - (t + 1), h⟩)⁻¹ else 1).prod := by
  induction k with
  | zero => simp [invSweep]
  | succ k ih => simp [invSweep, List.range_succ, ih]

/-- The standard Artin pure braid generator `A_{i, j}` (`0 ≤ i < j < n`), defined as
`(σ_{j-1}⁻¹ ⋯ σ_{i+1}⁻¹) * σ_i⁻² * (σ_{j-1}⁻¹ ⋯ σ_{i+1}⁻¹)⁻¹`. -/
def pureBraidGen {n : ℕ} (i j : Fin n) (hij : i < j) : BraidGroup n :=
  let sw : BraidGroup n := ((List.range (j.1 - (i.1 + 1))).map fun k ↦
    if h : j.1 - (k + 1) < n - 1 then (sigma ⟨j.1 - (k + 1), h⟩)⁻¹ else 1).prod
  sw * ((sigma ⟨i.1, by have := j.2; rw [Fin.lt_def] at hij; omega⟩)⁻¹ ^ 2) * sw⁻¹

/-- Definitional formula for `pureBraidGen`. -/
theorem pureBraidGen_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    pureBraidGen i j hij =
      ((List.range (j.1 - (i.1 + 1))).map fun k ↦
        if h : j.1 - (k + 1) < n - 1 then (sigma ⟨j.1 - (k + 1), h⟩)⁻¹ else 1).prod *
        ((sigma ⟨i.1, by have := j.2; rw [Fin.lt_def] at hij; omega⟩)⁻¹ ^ 2) *
        (((List.range (j.1 - (i.1 + 1))).map fun k ↦
          if h : j.1 - (k + 1) < n - 1 then (sigma ⟨j.1 - (k + 1), h⟩)⁻¹ else 1).prod)⁻¹ := by
  rfl

private lemma pureBraidGen_eq_invSweep {n : ℕ} (i j : Fin n) (hij : i < j) :
    pureBraidGen i j hij =
      invSweep n j.1 (j.1 - (i.1 + 1)) *
        ((sigma ⟨i.1, by have := j.2; rw [Fin.lt_def] at hij; omega⟩)⁻¹ ^ 2) *
        (invSweep n j.1 (j.1 - (i.1 + 1)))⁻¹ := by
  rw [pureBraidGen_def, invSweep_eq_list_prod]

/-- Every Artin pure braid generator `pureBraidGen i j hij` lies in `pureSubgroup n`. -/
theorem pureBraidGen_mem_pureSubgroup {n : ℕ} (i j : Fin n) (hij : i < j) :
    pureBraidGen i j hij ∈ pureSubgroup n := by
  rw [pureBraidGen_eq_invSweep, mem_pureSubgroup, map_mul, map_mul, map_inv, map_pow, map_inv,
    inv_pow, ← map_pow, mem_pureSubgroup.mp (sigma_sq_mem_pureSubgroup _), inv_one, mul_one,
    mul_inv_cancel]

/-- Stabilization of `pureBraidGen` along `castSuccHom n`. -/
theorem castSuccHom_pureBraidGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    castSuccHom n (pureBraidGen i j hij) =
      pureBraidGen i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) := by
  rw [pureBraidGen_eq_invSweep, pureBraidGen_eq_invSweep, map_mul, map_mul, map_inv, map_pow,
    map_inv, castSuccHom_sigma, castSuccHom_invSweep j.2 (by omega)]; rfl

/-- The `i`-th free generator of the last-strand pure braid kernel `U_n ≤ pureSubgroup (n + 1)`. -/
def pureLastGen (n : ℕ) (i : Fin n) : BraidGroup (n + 1) :=
  pureBraidGen i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)

/-- Definitional formula for `pureLastGen`. -/
theorem pureLastGen_def (n : ℕ) (i : Fin n) :
    pureLastGen n i = pureBraidGen i.castSucc (Fin.last n) (Fin.castSucc_lt_last i) := by rfl

/-- Every `pureLastGen n i` belongs to `pureSubgroup (n + 1)`. -/
theorem pureLastGen_mem_pureSubgroup (n : ℕ) (i : Fin n) :
    pureLastGen n i ∈ pureSubgroup (n + 1) := pureBraidGen_mem_pureSubgroup _ _ _

/-- Canonical homomorphism `FreeGroup (Fin n) →* BraidGroup (n + 1)` for the last-strand kernel. -/
def pureLastHom (n : ℕ) : FreeGroup (Fin n) →* BraidGroup (n + 1) := FreeGroup.lift (pureLastGen n)

/-- Definitional formula for `pureLastHom`. -/
theorem pureLastHom_def (n : ℕ) : pureLastHom n = FreeGroup.lift (pureLastGen n) := by rfl

/-- Evaluating `pureLastHom n` on a free generator `FreeGroup.of i`. -/
@[simp, grind =]
theorem pureLastHom_of (n : ℕ) (i : Fin n) : pureLastHom n (FreeGroup.of i) = pureLastGen n i := by
  simp [pureLastHom]

/-- Every element in the image of `pureLastHom n` belongs to `pureSubgroup (n + 1)`. -/
theorem pureLastHom_mem_pureSubgroup (n : ℕ) (w : FreeGroup (Fin n)) :
    pureLastHom n w ∈ pureSubgroup (n + 1) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact one_mem _
  | of i => rw [pureLastHom_of]; exact pureLastGen_mem_pureSubgroup n i
  | inv_of _ hi => rw [map_inv]; exact inv_mem hi
  | mul _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

/-- Restriction of `pureLastHom n` to `pureSubgroup (n + 1)`. -/
def pureLastHomPure (n : ℕ) : FreeGroup (Fin n) →* pureSubgroup (n + 1) :=
  (pureLastHom n).codRestrict (pureSubgroup (n + 1)) (pureLastHom_mem_pureSubgroup n)

/-- Definitional formula for `pureLastHomPure`. -/
theorem pureLastHomPure_def (n : ℕ) :
    pureLastHomPure n =
      (pureLastHom n).codRestrict (pureSubgroup (n + 1)) (pureLastHom_mem_pureSubgroup n) := by rfl

/-- Coercion of `pureLastHomPure n w` to `BraidGroup (n + 1)`. -/
@[simp, grind =]
theorem coe_pureLastHomPure (n : ℕ) (w : FreeGroup (Fin n)) :
    (pureLastHomPure n w : BraidGroup (n + 1)) = pureLastHom n w := by rfl

/-- Restriction of the Artin representation to `pureSubgroup n`. -/
def pureArtinRep (n : ℕ) : pureSubgroup n →* MulAut (FreeGroup (Fin n)) :=
  (artinRep n).comp (pureSubgroup n).subtype

/-- Definitional formula for `pureArtinRep`. -/
theorem pureArtinRep_def (n : ℕ) :
    pureArtinRep n = (artinRep n).comp (pureSubgroup n).subtype := by rfl

/-- Applying `pureArtinRep n p` agrees with `artinRep n (p : BraidGroup n)`. -/
@[simp, grind =]
theorem pureArtinRep_apply (n : ℕ) (p : pureSubgroup n) (w : FreeGroup (Fin n)) :
    pureArtinRep n p w = artinRep n (p : BraidGroup n) w := by rfl

/-- Restriction of `castSuccHom n` to `pureSubgroup n →* pureSubgroup (n + 1)`. -/
def pureCastSuccHom (n : ℕ) : pureSubgroup n →* pureSubgroup (n + 1) :=
  ((castSuccHom n).comp (pureSubgroup n).subtype).codRestrict (pureSubgroup (n + 1)) fun p ↦
    (mem_pureSubgroup_castSuccHom_iff p.1).mpr p.2

/-- Definitional formula for `pureCastSuccHom`. -/
theorem pureCastSuccHom_def (n : ℕ) :
    pureCastSuccHom n =
      ((castSuccHom n).comp (pureSubgroup n).subtype).codRestrict (pureSubgroup (n + 1))
        fun p ↦ (mem_pureSubgroup_castSuccHom_iff p.1).mpr p.2 := by rfl

/-- Coercion of `pureCastSuccHom n p` to `BraidGroup (n + 1)`. -/
@[simp, grind =]
theorem coe_pureCastSuccHom (n : ℕ) (p : pureSubgroup n) :
    (pureCastSuccHom n p : BraidGroup (n + 1)) = castSuccHom n (p : BraidGroup n) := by rfl

/-! ### 2. Conjugation Action and Braid Combing Existence -/

private lemma invSweep_last_pred (n : ℕ) (j : Fin (n - 1)) :
    invSweep (n + 1) n (n - (j.1 + 1)) =
      invSweep (n + 1) n (n - (j.1 + 2)) * (sigma ⟨j.1 + 1, by have := j.2; omega⟩)⁻¹ := by
  have hj := j.2
  rw [show n - (j.1 + 1) = (n - (j.1 + 2)) + 1 by omega, invSweep_succ_of_lt (by omega)]
  congr 1
  exact congrArg Inv.inv (congrArg sigma (Fin.ext (by dsimp; omega)))

private lemma conj_by_comm {G : Type*} [Group G] {a b x : G} (h : a * b = b * a) :
    a * (b * x * b⁻¹) * a⁻¹ = b * (a * x * a⁻¹) * b⁻¹ := by
  calc a * (b * x * b⁻¹) * a⁻¹ = (a * b) * x * (a * b)⁻¹ := by group
    _ = (b * a) * x * (b * a)⁻¹ := by rw [h]
    _ = b * (a * x * a⁻¹) * b⁻¹ := by group

private lemma pureLastGen_conj_sigma (n : ℕ) (j : Fin (n - 1)) (i : Fin n) :
    castSuccHom n (sigma j) * pureLastGen n i * (castSuccHom n (sigma j))⁻¹ =
      pureLastHom n (artinRep n (sigma j) (FreeGroup.of i)) := by
  rw [castSuccHom_sigma]
  have hne_of : ∀ (h1 : i.1 ≠ j.1) (h2 : i.1 ≠ j.1 + 1), i ≠ strand j ∧ i ≠ strandSucc j :=
    fun h1 h2 ↦ ⟨fun h ↦ h1 (by have := congrArg Fin.val h; rwa [val_strand] at this),
      fun h ↦ h2 (by have := congrArg Fin.val h; rwa [val_strandSucc] at this)⟩
  have hconj_id : ∀ {a b c d : BraidGroup (n + 1)}, a * b = b * c → c * d = d * c →
      a * (b * d ^ 2 * b⁻¹) * a⁻¹ = b * d ^ 2 * b⁻¹ := fun {a b c d} h1 h2 ↦ by
    have h2' : c * d ^ 2 = d ^ 2 * c := by rw [sq, ← mul_assoc, h2, mul_assoc, h2, ← mul_assoc]
    calc a * (b * d ^ 2 * b⁻¹) * a⁻¹ = (a * b) * d ^ 2 * (a * b)⁻¹ := by group
      _ = b * (c * d ^ 2) * c⁻¹ * b⁻¹ := by rw [h1]; group
      _ = _ := by rw [h2']; group
  rcases (by omega : i.1 < j.1 ∨ i.1 = j.1 ∨ i.1 = j.1 + 1 ∨ j.1 + 1 < i.1) with
    hlt | heq | hsucc | hgt
  · obtain ⟨h1, h2⟩ := hne_of (by omega) (by omega)
    rw [artinRep_sigma_of_ne j h1 h2, pureLastHom_of, pureLastGen_def, pureBraidGen_eq_invSweep]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact hconj_id (sigma_mul_invSweep_shift (n := n + 1) (Nat.lt_succ_self n) (by omega) j.1
      (by omega) (by omega))
      (sigma_inv_comm (n := n + 1) (i := ⟨j.1 + 1, by omega⟩) (j := ⟨i.1, by omega⟩)
        (Or.inr (by dsimp; omega)))
  · have hi : i = strand j := Fin.ext (by rw [val_strand]; exact heq); subst hi
    rw [artinRep_sigma_strand, map_mul, map_mul, map_inv, pureLastHom_of, pureLastHom_of,
      pureLastGen_def, pureLastGen_def, pureBraidGen_eq_invSweep, pureBraidGen_eq_invSweep]
    simp only [Fin.val_castSucc, Fin.val_last, val_strand, val_strandSucc]
    rw [invSweep_last_pred n j]
    set s0 : BraidGroup (n + 1) := sigma ⟨j.1, by omega⟩
    set s1 : BraidGroup (n + 1) := sigma ⟨j.1 + 1, by omega⟩
    set sw1 := invSweep (n + 1) n (n - (j.1 + 2))
    have hcomm : s0 * sw1 = sw1 * s0 := sigma_comm_invSweep (n := n + 1) (Nat.lt_succ_self n)
      (by omega : n - (j.1 + 2) ≤ n) ⟨j.1, by omega⟩ (Or.inl (by dsimp; omega))
    have hkey : s0 * (s1⁻¹ * s0⁻¹ ^ 2 * s1) * s0⁻¹ =
        (s1⁻¹ * s0⁻¹ ^ 2 * s1) * s1⁻¹ ^ 2 * (s1⁻¹ * s0⁻¹ ^ 2 * s1)⁻¹ :=
      (braid_conj_aux (sigma_braid (n := n + 1) (i := ⟨j.1, by omega⟩)
        (j := ⟨j.1 + 1, by omega⟩) (Or.inl rfl))).2
    calc s0 * (sw1 * s1⁻¹ * s0⁻¹ ^ 2 * (sw1 * s1⁻¹)⁻¹) * s0⁻¹
        = s0 * (sw1 * (s1⁻¹ * s0⁻¹ ^ 2 * s1) * sw1⁻¹) * s0⁻¹ := by group
      _ = sw1 * (s0 * (s1⁻¹ * s0⁻¹ ^ 2 * s1) * s0⁻¹) * sw1⁻¹ := conj_by_comm hcomm
      _ = _ := by rw [hkey]; group
  · have hi : i = strandSucc j := Fin.ext (by rw [val_strandSucc]; exact hsucc); subst hi
    rw [artinRep_sigma_strandSucc, pureLastHom_of, pureLastGen_def, pureLastGen_def,
      pureBraidGen_eq_invSweep, pureBraidGen_eq_invSweep]
    simp only [Fin.val_castSucc, Fin.val_last, val_strand, val_strandSucc]
    rw [invSweep_last_pred n j]
    set s0 : BraidGroup (n + 1) := sigma ⟨j.1, by omega⟩
    set s1 : BraidGroup (n + 1) := sigma ⟨j.1 + 1, by omega⟩
    set sw1 := invSweep (n + 1) n (n - (j.1 + 2))
    have hcomm : s0 * sw1 = sw1 * s0 := sigma_comm_invSweep (n := n + 1) (Nat.lt_succ_self n)
      (by omega : n - (j.1 + 2) ≤ n) ⟨j.1, by omega⟩ (Or.inl (by dsimp; omega))
    have hconj : s0 * s1⁻¹ ^ 2 * s0⁻¹ = s1⁻¹ * s0⁻¹ ^ 2 * s1 :=
      (braid_conj_aux (sigma_braid (n := n + 1) (i := ⟨j.1, by omega⟩)
        (j := ⟨j.1 + 1, by omega⟩) (Or.inl rfl))).1
    calc s0 * (sw1 * s1⁻¹ ^ 2 * sw1⁻¹) * s0⁻¹
        = sw1 * (s0 * s1⁻¹ ^ 2 * s0⁻¹) * sw1⁻¹ := conj_by_comm hcomm
      _ = _ := by rw [hconj]; group
  · obtain ⟨h1, h2⟩ := hne_of (by omega) (by omega)
    rw [artinRep_sigma_of_ne j h1 h2, pureLastHom_of, pureLastGen_def, pureBraidGen_eq_invSweep]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact hconj_id (sigma_comm_invSweep (n := n + 1) (Nat.lt_succ_self n) (by omega)
      ⟨j.1, by omega⟩ (Or.inl (by dsimp; omega)))
      (sigma_inv_comm (n := n + 1) (i := ⟨j.1, by omega⟩) (j := ⟨i.1, by omega⟩)
        (Or.inl (by dsimp; omega)))

private lemma pureLastHom_conj_castSucc (n : ℕ) (b : BraidGroup n) (w : FreeGroup (Fin n)) :
    castSuccHom n b * pureLastHom n w * (castSuccHom n b)⁻¹ = pureLastHom n (artinRep n b w) := by
  refine BraidGroup.sigma_induction_on (p := fun b ↦ ∀ w,
    castSuccHom n b * pureLastHom n w * (castSuccHom n b)⁻¹ = pureLastHom n (artinRep n b w))
    b (fun j w ↦ DFunLike.congr_fun (show ((MulAut.conj (castSuccHom n (sigma j))).toMonoidHom).comp
        (pureLastHom n) = (pureLastHom n).comp (artinRep n (sigma j)).toMonoidHom by
      apply FreeGroup.ext_hom; intro i
      simpa [MulAut.conj_apply] using pureLastGen_conj_sigma n j i) w)
    (fun _ ↦ by simp)
    (fun u v hu hv w ↦ by
      rw [map_mul, map_mul, MulAut.mul_apply, ← hu (artinRep n v w), ← hv w]; group)
    (fun u hu w ↦ by
      have h1 := hu ((artinRep n u)⁻¹ w); rw [MulAut.apply_inv_self] at h1
      rw [map_inv, map_inv, ← h1]; group) w

private lemma permHom_invSweep_apply (n k : ℕ) (hk : k ≤ n) :
    permHom (n + 1) (invSweep (n + 1) n k) ⟨n - k, by omega⟩ = Fin.last n := by
  induction k with
  | zero => simp [invSweep, Fin.last]
  | succ k ih =>
    rw [invSweep_succ_of_lt (by omega), map_mul, map_inv, Equiv.Perm.mul_apply, permHom_sigma,
      transposition_eq_swap, Equiv.swap_inv,
      show strand (n := n + 1) ⟨n - (k + 1), by omega⟩ = ⟨n - (k + 1), by omega⟩ from
        Fin.ext (val_strand _),
      show strandSucc (n := n + 1) ⟨n - (k + 1), by omega⟩ = ⟨n - k, by omega⟩ from
        Fin.ext (by rw [val_strandSucc]; dsimp; omega), Equiv.swap_apply_left]
    exact ih (by omega)

private lemma invSweep_combing_step {n : ℕ} (j : Fin n) :
    invSweep (n + 1) n (n - j.1) =
      invSweep (n + 1) n (n - (j.1 + 1)) * (sigma (n := n + 1) j)⁻¹ := by
  have hj := j.2
  rw [show n - j.1 = (n - (j.1 + 1)) + 1 by omega, invSweep_succ_of_lt (by omega)]
  congr 1; exact congrArg Inv.inv (congrArg sigma (Fin.ext (by dsimp; omega)))

private lemma inv_mul_eq_mul_inv_of_mul_eq {G : Type*} [Group G] {a b x y : G}
    (h : a * x = y * b) : x * b⁻¹ = a⁻¹ * y := by
  calc x * b⁻¹ = a⁻¹ * (a * x) * b⁻¹ := by group
    _ = a⁻¹ * (y * b) * b⁻¹ := by rw [h]
    _ = a⁻¹ * y := by group

private lemma braid_combing_step_sigma {n : ℕ} (j : Fin n) (w : FreeGroup (Fin n))
    (b' : BraidGroup n) (k : Fin (n + 1)) :
    ∃ (w₁ : FreeGroup (Fin n)) (b₁ : BraidGroup n) (k₁ : Fin (n + 1)),
      (pureLastHom n w * castSuccHom n b' * invSweep (n + 1) n (n - k.1)) *
        sigma (n := n + 1) j =
      pureLastHom n w₁ * castSuccHom n b₁ * invSweep (n + 1) n (n - k₁.1) := by
  rcases (by omega : j.1 + 1 < k.1 ∨ j.1 + 1 = k.1 ∨ j.1 = k.1 ∨ k.1 < j.1) with
    hlt | hpred | heq | hgt
  · refine ⟨w, b' * sigma ⟨j.1, by omega⟩, k, ?_⟩
    have hc := sigma_comm_invSweep (n := n + 1) (Nat.lt_succ_self n) (by omega : n - k.1 ≤ n) j
      (Or.inl (by omega))
    rw [map_mul, castSuccHom_sigma, show (⟨j.1, by omega⟩ : Fin n) = j from Fin.ext rfl,
      mul_assoc, mul_assoc, ← hc]; group
  · have hk_eq : k = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := Fin.ext (by dsimp; omega); subst hk_eq
    refine ⟨w * artinRep n b' (FreeGroup.of j)⁻¹, b', ⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_⟩
    have hrg : invSweep (n + 1) n (n - (j.1 + 1)) * sigma (n := n + 1) j =
        (pureLastGen n j)⁻¹ * invSweep (n + 1) n (n - j.1) := by
      rw [invSweep_combing_step j, pureLastGen_def, pureBraidGen_eq_invSweep]
      simp only [Fin.val_castSucc, Fin.val_last,
        show (⟨j.1, by omega⟩ : Fin ((n + 1) - 1)) = j from Fin.ext rfl]; group
    dsimp only; rw [mul_assoc, mul_assoc, hrg, map_mul, map_inv, map_inv,
      ← pureLastHom_conj_castSucc]
    simp only [pureLastHom_of]; group
  · have hk_eq : k = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext heq.symm; subst hk_eq
    exact ⟨w, b', ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, by
      dsimp only; rw [invSweep_combing_step j]; group⟩
  · refine ⟨w, b' * sigma ⟨j.1 - 1, by omega⟩, k, ?_⟩
    have hsh := sigma_mul_invSweep_shift (n := n + 1) (Nat.lt_succ_self n)
      (by omega : n - k.1 ≤ n) (j.1 - 1) (by omega) (by omega)
    rw [show (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)] at hsh
    rw [map_mul, castSuccHom_sigma, mul_assoc, mul_assoc, ← hsh]; group

private lemma braid_combing_step_sigma_inv {n : ℕ} (j : Fin n) (w : FreeGroup (Fin n))
    (b' : BraidGroup n) (k : Fin (n + 1)) :
    ∃ (w₁ : FreeGroup (Fin n)) (b₁ : BraidGroup n) (k₁ : Fin (n + 1)),
      (pureLastHom n w * castSuccHom n b' * invSweep (n + 1) n (n - k.1)) *
        (sigma (n := n + 1) j)⁻¹ =
      pureLastHom n w₁ * castSuccHom n b₁ * invSweep (n + 1) n (n - k₁.1) := by
  rcases (by omega : j.1 + 1 < k.1 ∨ j.1 + 1 = k.1 ∨ j.1 = k.1 ∨ k.1 < j.1) with
    hlt | hpred | heq | hgt
  · refine ⟨w, b' * (sigma ⟨j.1, by omega⟩)⁻¹, k, ?_⟩
    have hci : invSweep (n + 1) n (n - k.1) * (sigma (n := n + 1) j)⁻¹ =
        (sigma (n := n + 1) j)⁻¹ * invSweep (n + 1) n (n - k.1) :=
      (Commute.inv_right (sigma_comm_invSweep (n := n + 1) (Nat.lt_succ_self n)
        (by omega : n - k.1 ≤ n) j (Or.inl (by omega))).symm).eq
    rw [map_mul, map_inv, castSuccHom_sigma,
      show (⟨j.1, by omega⟩ : Fin n) = j from Fin.ext rfl, mul_assoc, mul_assoc, hci]; group
  · have hk_eq : k = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := Fin.ext (by dsimp; omega); subst hk_eq
    refine ⟨w, b', ⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_⟩
    dsimp only; rw [mul_assoc, mul_assoc, ← invSweep_combing_step j]; group
  · have hk_eq : k = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext heq.symm; subst hk_eq
    refine ⟨w * artinRep n b' (FreeGroup.of j), b', ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, ?_⟩
    have hrg : invSweep (n + 1) n (n - j.1) * (sigma (n := n + 1) j)⁻¹ =
        pureLastGen n j * invSweep (n + 1) n (n - (j.1 + 1)) := by
      rw [invSweep_combing_step j, pureLastGen_def, pureBraidGen_eq_invSweep]
      simp only [Fin.val_castSucc, Fin.val_last,
        show (⟨j.1, by omega⟩ : Fin ((n + 1) - 1)) = j from Fin.ext rfl]; group
    dsimp only; rw [mul_assoc, mul_assoc, hrg, map_mul, ← pureLastHom_conj_castSucc]
    simp only [pureLastHom_of]; group
  · refine ⟨w, b' * (sigma ⟨j.1 - 1, by omega⟩)⁻¹, k, ?_⟩
    have hsh := sigma_mul_invSweep_shift (n := n + 1) (Nat.lt_succ_self n)
      (by omega : n - k.1 ≤ n) (j.1 - 1) (by omega) (by omega)
    rw [show (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)] at hsh
    have hshi := inv_mul_eq_mul_inv_of_mul_eq hsh
    rw [map_mul, map_inv, castSuccHom_sigma, mul_assoc, mul_assoc, hshi]; group

private lemma braid_combing_exists (n : ℕ) (b : BraidGroup (n + 1)) :
    ∃ (w : FreeGroup (Fin n)) (b' : BraidGroup n) (k : Fin (n + 1)),
      b = pureLastHom n w * castSuccHom n b' * invSweep (n + 1) n (n - k.1) := by
  let S : Set (BraidGroup (n + 1)) :=
    {x | ∃ (w : FreeGroup (Fin n)) (b' : BraidGroup n) (k : Fin (n + 1)),
      x = pureLastHom n w * castSuccHom n b' * invSweep (n + 1) n (n - k.1)}
  have hmul_gen : ∀ (j : Fin n),
      (∀ x ∈ S, x * sigma (n := n + 1) j ∈ S) ∧ (∀ x ∈ S, x * (sigma (n := n + 1) j)⁻¹ ∈ S) :=
    fun j ↦ ⟨by rintro _ ⟨w, b', k, rfl⟩; exact braid_combing_step_sigma j w b' k,
      by rintro _ ⟨w, b', k, rfl⟩; exact braid_combing_step_sigma_inv j w b' k⟩
  have hact : ∀ g : BraidGroup (n + 1), (∀ x ∈ S, x * g ∈ S) ∧ (∀ x ∈ S, x * g⁻¹ ∈ S) := fun g ↦
    BraidGroup.sigma_induction_on
      (p := fun g ↦ (∀ x ∈ S, x * g ∈ S) ∧ (∀ x ∈ S, x * g⁻¹ ∈ S)) g hmul_gen
      ⟨fun _ hx ↦ by simpa using hx, fun _ hx ↦ by simpa using hx⟩
      (fun _ _ hu hv ↦ ⟨fun x hx ↦ by rw [← mul_assoc]; exact hv.1 _ (hu.1 x hx),
        fun x hx ↦ by rw [mul_inv_rev, ← mul_assoc]; exact hu.2 _ (hv.2 x hx)⟩)
      (fun _ hu ↦ ⟨hu.2, fun x hx ↦ by simpa using hu.1 x hx⟩)
  exact (by simpa using (hact b).1 1 ⟨1, 1, Fin.last n, by simp [invSweep]⟩ : b ∈ S)

private lemma pure_combing_exists (n : ℕ) {b : BraidGroup (n + 1)} (hb : b ∈ pureSubgroup (n + 1)) :
    ∃ (w : FreeGroup (Fin n)) (p : pureSubgroup n),
      b = pureLastHom n w * castSuccHom n (p : BraidGroup n) := by
  obtain ⟨w, b', k, rfl⟩ := braid_combing_exists n b
  have hpw := mem_pureSubgroup.mp (pureLastHom_mem_pureSubgroup n w)
  have hpb := mem_pureSubgroup.mp hb
  have hk_last : k = Fin.last n := by
    have h1 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ k) hpb
    rw [map_mul, map_mul, hpw, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h1
    have hsw : permHom (n + 1) (invSweep (n + 1) n (n - k.1)) k = Fin.last n := by
      simpa [show (⟨n - (n - k.1), by omega⟩ : Fin (n + 1)) = k from Fin.ext (by dsimp; omega)]
        using permHom_invSweep_apply n (n - k.1) (by omega)
    rw [hsw, permHom_castSuccHom_last] at h1; exact h1.symm
  subst hk_last; simp only [Fin.val_last, Nat.sub_self, invSweep, mul_one] at hpb ⊢
  exact ⟨w, ⟨b', (mem_pureSubgroup_castSuccHom_iff b').mp
    (by rw [mem_pureSubgroup]; rw [map_mul, hpw, one_mul] at hpb; exact hpb)⟩, rfl⟩

/-! ### 3. Fox-Derivative Injectivity and Artin Faithfulness -/

private def killLast (n : ℕ) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)

private lemma killLast_castSucc (n : ℕ) (i : Fin n) :
    killLast n (FreeGroup.of i.castSucc) = FreeGroup.of i := by simp [killLast]

private lemma killLast_last (n : ℕ) : killLast n (FreeGroup.of (Fin.last n)) = 1 := by
  simp [killLast]

private lemma killLast_map_castSucc (n : ℕ) (w : FreeGroup (Fin n)) :
    killLast n (FreeGroup.map Fin.castSucc w) = w :=
  DFunLike.congr_fun (show (killLast n).comp (FreeGroup.map Fin.castSucc) =
    MonoidHom.id (FreeGroup (Fin n)) by apply FreeGroup.ext_hom; intro i; simp [killLast]) w

private noncomputable def leftMulAut (n : ℕ) :
    FreeGroup (Fin n) →* MulAut (Multiplicative (MonoidAlgebra ℤ (FreeGroup (Fin n)))) where
  toFun g :=
    { toFun := fun m ↦ Multiplicative.ofAdd (MonoidAlgebra.single g 1 * Multiplicative.toAdd m)
      invFun := fun m ↦ Multiplicative.ofAdd (MonoidAlgebra.single g⁻¹ 1 * Multiplicative.toAdd m)
      left_inv := fun m ↦ by
        simp [← mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
      right_inv := fun m ↦ by
        simp [← mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
      map_mul' := fun _ _ ↦ by simp [mul_add] }
  map_one' := by ext m; simp
  map_mul' _ _ := by ext m; simp [← mul_assoc, MonoidAlgebra.single_mul_single]

private abbrev FoxGroup (n : ℕ) :=
  Multiplicative (MonoidAlgebra ℤ (FreeGroup (Fin n))) ⋊[leftMulAut n] FreeGroup (Fin n)

private noncomputable def foxHom (n : ℕ) : FreeGroup (Fin (n + 1)) →* FoxGroup n :=
  FreeGroup.lift (Fin.lastCases
    (SemidirectProduct.inl (Multiplicative.ofAdd (1 : MonoidAlgebra ℤ (FreeGroup (Fin n)))))
    (fun i ↦ SemidirectProduct.inr (FreeGroup.of i)))

private noncomputable def foxDeriv (n : ℕ) (u : FreeGroup (Fin (n + 1))) :
    MonoidAlgebra ℤ (FreeGroup (Fin n)) := Multiplicative.toAdd (foxHom n u).left

private lemma foxHom_right (n : ℕ) (u : FreeGroup (Fin (n + 1))) :
    (foxHom n u).right = killLast n u :=
  DFunLike.congr_fun (show SemidirectProduct.rightHom.comp (foxHom n) = killLast n by
    apply FreeGroup.ext_hom; intro k; refine Fin.lastCases ?_ ?_ k <;> simp [foxHom, killLast]) u

private lemma foxDeriv_of_last (n : ℕ) : foxDeriv n (FreeGroup.of (Fin.last n)) = 1 := by
  simp [foxDeriv, foxHom]

private lemma foxDeriv_map_castSucc (n : ℕ) (w : FreeGroup (Fin n)) :
    foxDeriv n (FreeGroup.map Fin.castSucc w) = 0 := by
  have h : (foxHom n).comp (FreeGroup.map Fin.castSucc) = SemidirectProduct.inr := by
    apply FreeGroup.ext_hom; intro i; simp [foxHom]
  have h1 := congrArg SemidirectProduct.left (DFunLike.congr_fun h w)
  simp only [foxDeriv, MonoidHom.comp_apply] at h1 ⊢; rw [h1]; rfl

private lemma foxDeriv_of_castSucc (n : ℕ) (i : Fin n) :
    foxDeriv n (FreeGroup.of i.castSucc) = 0 := by
  rw [← FreeGroup.map.of (f := Fin.castSucc), foxDeriv_map_castSucc]

private lemma foxDeriv_mul (n : ℕ) (u v : FreeGroup (Fin (n + 1))) :
    foxDeriv n (u * v) = foxDeriv n u + MonoidAlgebra.single (killLast n u) 1 * foxDeriv n v := by
  simp only [foxDeriv, map_mul, SemidirectProduct.mul_left, toAdd_mul, foxHom_right,
    leftMulAut]; rfl

private lemma foxDeriv_inv (n : ℕ) (u : FreeGroup (Fin (n + 1))) :
    foxDeriv n u⁻¹ = -(MonoidAlgebra.single (killLast n u)⁻¹ 1 * foxDeriv n u) := by
  have h := foxDeriv_mul n u⁻¹ u
  rw [inv_mul_cancel, show foxDeriv n 1 = 0 by simp [foxDeriv], map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma foxDeriv_comp_of_killLast (n : ℕ)
    (β : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hkill : ∀ u, killLast n (β u) = killLast n u) (a : FreeGroup (Fin n))
    (hlast : foxDeriv n (β (FreeGroup.of (Fin.last n))) = MonoidAlgebra.single a 1)
    {u : FreeGroup (Fin (n + 1))} (hu : killLast n u = 1) :
    foxDeriv n (β u) = foxDeriv n u * MonoidAlgebra.single a 1 := by
  let ψ : FreeGroup (Fin (n + 1)) →* FoxGroup n :=
    { toFun := fun x ↦ SemidirectProduct.mk
        (Multiplicative.ofAdd (foxDeriv n (β x) - foxDeriv n x * MonoidAlgebra.single a 1))
        (killLast n x)
      map_one' := SemidirectProduct.ext (by
        change Multiplicative.ofAdd _ =
          Multiplicative.ofAdd 0; congr 1; simp [foxDeriv]) (map_one _)
      map_mul' := fun x y ↦ SemidirectProduct.ext (by
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ +
          MonoidAlgebra.single (killLast n x) 1 *
            (foxDeriv n (β y) - foxDeriv n y * MonoidAlgebra.single a 1))
        congr 1; simp only [map_mul, foxDeriv_mul, hkill x, toAdd_ofAdd, add_mul, mul_sub,
          mul_assoc]; abel) (map_mul _ _ _) }
  have hψ_last : ψ (FreeGroup.of (Fin.last n)) = 1 := SemidirectProduct.ext (by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0; congr 1
    rw [hlast, foxDeriv_of_last, one_mul, sub_self]) (killLast_last n)
  have hfactor : ψ = (FreeGroup.lift (fun i : Fin n ↦ ψ (FreeGroup.of i.castSucc))).comp
      (killLast n) := by
    apply FreeGroup.ext_hom; intro k
    refine Fin.lastCases (by simp [killLast_last, hψ_last]) (fun i ↦ by simp [killLast_castSucc]) k
  have hl := congrArg SemidirectProduct.left
    (show ψ u = 1 by rw [hfactor, MonoidHom.comp_apply, hu, map_one])
  change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0 at hl
  exact sub_eq_zero.mp (Multiplicative.ofAdd.injective hl)

private lemma killLast_artinRep_castSuccHom (n : ℕ) (b : BraidGroup n)
    (u : FreeGroup (Fin (n + 1))) :
    killLast n (artinRep (n + 1) (castSuccHom n b) u) = artinRep n b (killLast n u) :=
  DFunLike.congr_fun (show (killLast n).comp (artinRep (n + 1) (castSuccHom n b)).toMonoidHom =
      (artinRep n b).toMonoidHom.comp (killLast n) by
    apply FreeGroup.ext_hom; intro k; refine Fin.lastCases (by simp [killLast_last,
      artinRep_castSuccHom_of_last]) (fun i ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          ← FreeGroup.map.of (f := Fin.castSucc), artinRep_castSuccHom_map_castSucc,
          killLast_map_castSucc]) k) u

private lemma foxDeriv_artinRep_castSuccHom (n : ℕ) (b : BraidGroup n)
    (u : FreeGroup (Fin (n + 1))) :
    foxDeriv n (artinRep (n + 1) (castSuccHom n b) u) =
      MonoidAlgebra.mapDomainRingHom ℤ (artinRep n b).toMonoidHom (foxDeriv n u) := by
  induction u using FreeGroup.induction_on with
  | one => simp [foxDeriv]
  | of k =>
    refine Fin.lastCases (by rw [artinRep_castSuccHom_of_last, foxDeriv_of_last, map_one])
      (fun i ↦ by
        rw [← FreeGroup.map.of (f := Fin.castSucc), artinRep_castSuccHom_map_castSucc,
          foxDeriv_map_castSucc, foxDeriv_map_castSucc, map_zero]) k
  | inv_of k hk =>
    rw [map_inv, foxDeriv_inv, foxDeriv_inv, map_neg, map_mul, hk, killLast_artinRep_castSuccHom]
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, map_inv]; rfl
  | mul x y hx hy =>
    rw [map_mul, foxDeriv_mul, foxDeriv_mul, map_add, map_mul, hx, hy,
      killLast_artinRep_castSuccHom]
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]; rfl

private lemma artinRep_pureLastGen_killLast_and_fox (n : ℕ) (i : Fin n) :
    (∀ u, killLast n (artinRep (n + 1) (pureLastGen n i) u) = killLast n u) ∧
    foxDeriv n (artinRep (n + 1) (pureLastGen n i) (FreeGroup.of (Fin.last n))) =
      MonoidAlgebra.single (FreeGroup.of i)⁻¹ 1 := by
  suffices h : ∀ d (i : Fin n), n - 1 - i.1 = d →
      (∀ u, killLast n (artinRep (n + 1) (pureLastGen n i) u) = killLast n u) ∧
      foxDeriv n (artinRep (n + 1) (pureLastGen n i) (FreeGroup.of (Fin.last n))) =
        MonoidAlgebra.single (FreeGroup.of i)⁻¹ 1 from h (n - 1 - i.1) i rfl
  intro d; induction d with
  | zero =>
    intro i hi
    have heq : pureLastGen n i = (sigma (n := n + 1) i)⁻¹ ^ 2 := by
      rw [pureLastGen_def, pureBraidGen_eq_invSweep,
        show (Fin.last n).1 - (i.castSucc.1 + 1) = 0 by
          simp only [Fin.val_last, Fin.val_castSucc]; omega,
        invSweep,
        show (⟨i.castSucc.1, by have := i.2; simp only [Fin.val_castSucc]; omega⟩ :
          Fin ((n + 1) - 1)) = i from Fin.ext rfl]; group
    have hst : strand (n := n + 1) i = i.castSucc := Fin.ext (by simp [val_strand])
    have hsts : strandSucc (n := n + 1) i = Fin.last n :=
      Fin.ext (by simp [val_strandSucc]; omega)
    have hlast : artinRep (n + 1) (pureLastGen n i) (FreeGroup.of (Fin.last n)) =
        (FreeGroup.of (Fin.last n))⁻¹ * (FreeGroup.of i.castSucc)⁻¹ * FreeGroup.of (Fin.last n) *
          FreeGroup.of i.castSucc * FreeGroup.of (Fin.last n) := by
      rw [heq, sq, map_mul, MulAut.mul_apply, ← hsts, artinRep_inv_sigma_strandSucc, map_mul,
        map_mul, map_inv, artinRep_inv_sigma_strand, artinRep_inv_sigma_strandSucc, hst,
          hsts]; group
    refine ⟨fun u ↦ DFunLike.congr_fun (show (killLast n).comp
          (artinRep (n + 1) (pureLastGen n i)).toMonoidHom = killLast n by
        apply FreeGroup.ext_hom; intro m
        by_cases h1 : m = Fin.last n
        · subst h1; rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hlast]
          simp [map_mul, map_inv, killLast_last, killLast_castSucc]
        · by_cases h2 : m = i.castSucc
          · subst h2; rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heq, sq, map_mul,
              MulAut.mul_apply, ← hst, artinRep_inv_sigma_strand, artinRep_inv_sigma_strandSucc,
              hst, hsts]; simp [map_mul, map_inv, killLast_last]
          · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heq, sq, map_mul,
              MulAut.mul_apply, artinRep_inv_sigma_of_ne (n := n + 1) i (hst ▸ h2) (hsts ▸ h1),
              artinRep_inv_sigma_of_ne (n := n + 1) i (hst ▸ h2) (hsts ▸ h1)]) u, ?_⟩
    rw [hlast]
    simp only [foxDeriv_mul, foxDeriv_inv, foxDeriv_of_last, foxDeriv_of_castSucc, killLast_last,
      killLast_castSucc, map_mul, map_inv, inv_one, one_mul, mul_one, mul_zero, neg_zero, add_zero,
      MonoidAlgebra.one_def, MonoidAlgebra.single_mul_single]
    rw [inv_mul_cancel]; abel
  | succ d ih =>
    intro i hi
    let j : Fin (n - 1) := ⟨i.1, by omega⟩; let i' : Fin n := ⟨i.1 + 1, by omega⟩
    have hs : i' = strandSucc j := Fin.ext (by simp [i', j, val_strandSucc])
    have hs0 : strand j = i := Fin.ext (by simp [j, val_strand])
    have hconj : pureLastGen n i = castSuccHom n (sigma j) * pureLastGen n i' *
        (castSuccHom n (sigma j))⁻¹ := by
      have h1 := pureLastGen_conj_sigma n j i'
      rw [show artinRep n (sigma j) (FreeGroup.of i') = FreeGroup.of i by
        rw [hs, artinRep_sigma_strandSucc, hs0], pureLastHom_of] at h1; exact h1.symm
    obtain ⟨hk', hf'⟩ := ih i' (by dsimp [i']; omega)
    refine ⟨fun u ↦ ?_, ?_⟩
    · rw [hconj, map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply,
        killLast_artinRep_castSuccHom, hk', show (artinRep (n + 1) (castSuccHom n (sigma j)))⁻¹ =
          artinRep (n + 1) (castSuccHom n (sigma j)⁻¹) by rw [map_inv, map_inv],
        killLast_artinRep_castSuccHom, map_inv, MulAut.apply_inv_self]
    · rw [hconj, map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply,
        show (artinRep (n + 1) (castSuccHom n (sigma j)))⁻¹ (FreeGroup.of (Fin.last n)) =
          FreeGroup.of (Fin.last n) by rw [← map_inv, ← map_inv, artinRep_castSuccHom_of_last],
        foxDeriv_artinRep_castSuccHom, hf', MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, MulEquiv.coe_toMonoidHom, map_inv, hs,
        artinRep_sigma_strandSucc, hs0]

private lemma foxDeriv_artinRep_pureLastHom (n : ℕ) (w : FreeGroup (Fin n)) :
    (∀ u, killLast n (artinRep (n + 1) (pureLastHom n w) u) = killLast n u) ∧
    foxDeriv n (artinRep (n + 1) (pureLastHom n w) (FreeGroup.of (Fin.last n))) =
      MonoidAlgebra.single w⁻¹ 1 := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨fun _ ↦ by simp, by simp [foxDeriv, foxHom, MonoidAlgebra.one_def]⟩
  | of i => simpa [pureLastHom_of] using artinRep_pureLastGen_killLast_and_fox n i
  | inv_of i hi =>
    have hk_inv : ∀ u, killLast n (artinRep (n + 1) (pureLastHom n (FreeGroup.of i)⁻¹) u) =
        killLast n u := fun u ↦ by
      have h := hi.1 (artinRep (n + 1) (pureLastHom n (FreeGroup.of i)⁻¹) u)
      rw [← MulAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
        MulAut.one_apply] at h; exact h.symm
    refine ⟨hk_inv, ?_⟩
    set z := artinRep (n + 1) (pureLastHom n (FreeGroup.of i)⁻¹) (FreeGroup.of (Fin.last n))
    have hstep := foxDeriv_comp_of_killLast n
      (artinRep (n + 1) (pureLastHom n (FreeGroup.of i))).toMonoidHom hi.1 (FreeGroup.of i)⁻¹ hi.2
      (u := z) (by rw [hk_inv, killLast_last])
    simp only [MulEquiv.coe_toMonoidHom] at hstep
    rw [show artinRep (n + 1) (pureLastHom n (FreeGroup.of i)) z = FreeGroup.of (Fin.last n) by
        rw [← MulAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
          MulAut.one_apply], foxDeriv_of_last] at hstep
    calc foxDeriv n z = (foxDeriv n z * MonoidAlgebra.single (FreeGroup.of i)⁻¹ 1) *
            MonoidAlgebra.single (FreeGroup.of i) 1 := by
          rw [mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one,
            ← MonoidAlgebra.one_def, mul_one]
      _ = MonoidAlgebra.single ((FreeGroup.of i)⁻¹)⁻¹ 1 := by rw [← hstep, one_mul, inv_inv]
  | mul u v hu hv =>
    refine ⟨fun x ↦ by rw [map_mul, map_mul, MulAut.mul_apply, hu.1, hv.1], ?_⟩
    have hstep := foxDeriv_comp_of_killLast n
      (artinRep (n + 1) (pureLastHom n u)).toMonoidHom hu.1 u⁻¹ hu.2
      (by rw [hv.1, killLast_last])
    simp only [MulEquiv.coe_toMonoidHom] at hstep
    rw [map_mul, map_mul, MulAut.mul_apply, hstep, hv.2, MonoidAlgebra.single_mul_single,
      mul_one, mul_inv_rev]

private lemma artinRep_comp_pureLastHom_injective (n : ℕ) :
    Function.Injective ((artinRep (n + 1)).comp (pureLastHom n)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro w hw; rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hw
  have hf := (foxDeriv_artinRep_pureLastHom n w).2
  rw [hw, MulAut.one_apply, foxDeriv_of_last, MonoidAlgebra.one_def] at hf
  rcases MonoidAlgebra.single_inj.mp hf with ⟨h1, _⟩ | ⟨h0, _⟩
  · exact inv_eq_one.mp h1.symm
  · exact absurd h0 one_ne_zero

/-- Injectivity of `pureLastHom n : FreeGroup (Fin n) →* BraidGroup (n + 1)`. -/
theorem pureLastHom_injective (n : ℕ) : Function.Injective (pureLastHom n) :=
  Function.Injective.of_comp (f := artinRep (n + 1)) (artinRep_comp_pureLastHom_injective n)

/-- Injectivity of `pureLastHomPure n : FreeGroup (Fin n) →* pureSubgroup (n + 1)`. -/
theorem pureLastHomPure_injective (n : ℕ) : Function.Injective (pureLastHomPure n) := fun _ _ h ↦
  pureLastHom_injective n (congrArg Subtype.val h)

private lemma braidGroup_zero_eq_one (x : BraidGroup 0) : x = 1 :=
  BraidGroup.sigma_induction_on (p := fun x ↦ x = 1) x (fun i ↦ Fin.elim0 i) rfl
    (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ ha ↦ by simp [ha])

private lemma artinRep_right_eq_one_of_combing {n : ℕ} (w : FreeGroup (Fin n)) (b : BraidGroup n)
    (hb : artinRep (n + 1) (pureLastHom n w * castSuccHom n b) = 1) : artinRep n b = 1 := by
  apply MulEquiv.ext; intro u
  simpa [(foxDeriv_artinRep_pureLastHom n w).1, artinRep_castSuccHom_map_castSucc,
    killLast_map_castSucc] using congrArg (fun α : MulAut (FreeGroup (Fin (n + 1))) ↦
    killLast n (α (FreeGroup.map Fin.castSucc u))) hb

/-- Artin's theorem: `artinRep n : BraidGroup n →* MulAut (FreeGroup (Fin n))` is injective. -/
theorem artinRep_injective (n : ℕ) : Function.Injective (artinRep n) := by
  induction n with
  | zero => intro a b _; rw [braidGroup_zero_eq_one a, braidGroup_zero_eq_one b]
  | succ n ih =>
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro b hb
    rw [MonoidHom.mem_ker] at hb
    obtain ⟨w, p, rfl⟩ := pure_combing_exists n
      (mem_pureSubgroup_of_artinRep_eq_conj (c := 1) (by simpa using hb))
    have hp_one : (p : BraidGroup n) = 1 :=
      ih ((artinRep_right_eq_one_of_combing w p.1 hb).trans (map_one _).symm)
    rw [hp_one, map_one, mul_one] at hb ⊢
    have hw1 : w = 1 :=
      artinRep_comp_pureLastHom_injective n (by simpa [MonoidHom.comp_apply] using hb)
    rw [hw1, map_one]

/-- Injectivity of `pureCastSuccHom n : pureSubgroup n →* pureSubgroup (n + 1)`. -/
theorem pureCastSuccHom_injective (n : ℕ) : Function.Injective (pureCastSuccHom n) := fun _ _ h ↦
  Subtype.ext <| artinRep_injective n <| MulEquiv.ext fun u ↦ by
    simpa [artinRep_castSuccHom_map_castSucc, killLast_map_castSucc] using congrArg
      (fun q : pureSubgroup (n + 1) ↦
        killLast n (artinRep (n + 1) q.1 (FreeGroup.map Fin.castSucc u))) h

/-! ### 4. Fadell–Neuwirth Split Exactness and Closure Generation -/

/-- The Artin combing semidirect product isomorphism
`FreeGroup (Fin n) ⋊[pureArtinRep n] pureSubgroup n ≃* pureSubgroup (n + 1)`. -/
noncomputable def pureBraidCombingEquiv (n : ℕ) :
    FreeGroup (Fin n) ⋊[pureArtinRep n] pureSubgroup n ≃* pureSubgroup (n + 1) :=
  MulEquiv.ofBijective
    (SemidirectProduct.lift (pureLastHomPure n) (pureCastSuccHom n) fun p ↦ by
      apply FreeGroup.ext_hom; intro i; apply Subtype.ext
      simpa [MulAut.conj_apply] using (pureLastHom_conj_castSucc n p.1 (FreeGroup.of i)).symm)
    ⟨by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; rintro ⟨w, p⟩ hwp
      have hval : pureLastHom n w * castSuccHom n p.1 = 1 :=
        congrArg Subtype.val (MonoidHom.mem_ker.mp hwp)
      have hp1 : p = 1 := Subtype.ext <| artinRep_injective n <|
        (artinRep_right_eq_one_of_combing w p.1 (by rw [hval, map_one])).trans (map_one _).symm
      subst hp1; rw [Subgroup.coe_one, map_one, mul_one] at hval
      have hw1 : w = 1 := pureLastHom_injective n (hval.trans (map_one _).symm); subst hw1; rfl,
     fun ⟨b, hb⟩ ↦ by
      obtain ⟨w, p, hbp⟩ := pure_combing_exists n hb; exact ⟨⟨w, p⟩, Subtype.ext hbp.symm⟩⟩

/-- Evaluating `pureBraidCombingEquiv n` on a pair `(w, p)`. -/
@[simp, grind =]
theorem pureBraidCombingEquiv_apply (n : ℕ)
    (x : FreeGroup (Fin n) ⋊[pureArtinRep n] pureSubgroup n) :
    pureBraidCombingEquiv n x = pureLastHomPure n x.left * pureCastSuccHom n x.right := by rfl

/-- The Fadell–Neuwirth strand-forgetting retraction `pureSubgroup (n + 1) →* pureSubgroup n`. -/
noncomputable def pureForgetLastHom (n : ℕ) : pureSubgroup (n + 1) →* pureSubgroup n :=
  SemidirectProduct.rightHom.comp (pureBraidCombingEquiv n).symm.toMonoidHom

/-- Definitional formula for `pureForgetLastHom`. -/
theorem pureForgetLastHom_def (n : ℕ) :
    pureForgetLastHom n =
      SemidirectProduct.rightHom.comp (pureBraidCombingEquiv n).symm.toMonoidHom := by rfl

/-- `pureForgetLastHom n` splits `pureCastSuccHom n` on the left. -/
@[simp, grind =]
theorem pureForgetLastHom_comp_pureCastSuccHom (n : ℕ) :
    (pureForgetLastHom n).comp (pureCastSuccHom n) = MonoidHom.id (pureSubgroup n) := by
  ext p
  have h2 : (pureBraidCombingEquiv n).symm (pureCastSuccHom n p) = SemidirectProduct.inr p :=
    (pureBraidCombingEquiv n).symm_apply_eq.mpr (by simp [pureBraidCombingEquiv_apply])
  simp [pureForgetLastHom_def, h2]

/-- `pureForgetLastHom n` annihilates `pureLastHomPure n`. -/
@[simp, grind =]
theorem pureForgetLastHom_comp_pureLastHomPure (n : ℕ) :
    (pureForgetLastHom n).comp (pureLastHomPure n) = 1 := by
  ext i
  have h2 : (pureBraidCombingEquiv n).symm (pureLastHomPure n (FreeGroup.of i)) =
      SemidirectProduct.inl (FreeGroup.of i) :=
    (pureBraidCombingEquiv n).symm_apply_eq.mpr (by simp [pureBraidCombingEquiv_apply])
  simp [pureForgetLastHom_def, h2]

/-- Surjectivity of `pureForgetLastHom n`. -/
theorem pureForgetLastHom_surjective (n : ℕ) : Function.Surjective (pureForgetLastHom n) :=
  fun p ↦ ⟨pureCastSuccHom n p, DFunLike.congr_fun (pureForgetLastHom_comp_pureCastSuccHom n) p⟩

/-- Exactness at the middle term: `(pureForgetLastHom n).ker = (pureLastHomPure n).range`. -/
theorem pureForgetLastHom_ker (n : ℕ) :
    (pureForgetLastHom n).ker = (pureLastHomPure n).range := by
  ext q; refine ⟨fun hq ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸
    DFunLike.congr_fun (pureForgetLastHom_comp_pureLastHomPure n) w⟩
  rw [MonoidHom.mem_ker, pureForgetLastHom_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom] at hq
  refine ⟨((pureBraidCombingEquiv n).symm q).left, ?_⟩
  have hx := (pureBraidCombingEquiv n).apply_symm_apply q
  rwa [pureBraidCombingEquiv_apply, show ((pureBraidCombingEquiv n).symm q).right = 1 from hq,
    map_one, mul_one] at hx

/-- `pureSubgroup n` is generated by the Artin pure braid generators `pureBraidGen i j hij`. -/
theorem pureSubgroup_eq_closure (n : ℕ) :
    pureSubgroup n =
      Subgroup.closure {b | ∃ (i j : Fin n) (hij : i < j), b = pureBraidGen i j hij} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr fun _ ⟨i, j, hij, h⟩ ↦
    h ▸ pureBraidGen_mem_pureSubgroup i j hij)
  induction n with
  | zero => intro b _; rw [braidGroup_zero_eq_one b]; exact one_mem _
  | succ n ih =>
    intro b hb; obtain ⟨w, p, rfl⟩ := pure_combing_exists n hb
    refine mul_mem ?_ ?_
    · clear hb; induction w using FreeGroup.induction_on with
      | one => rw [map_one]; exact one_mem _
      | of i =>
        rw [pureLastHom_of, pureLastGen_def]
        exact Subgroup.subset_closure ⟨i.castSucc, Fin.last n, Fin.castSucc_lt_last i, rfl⟩
      | inv_of _ hu => rw [map_inv]; exact inv_mem hu
      | mul _ _ hu hv => rw [map_mul]; exact mul_mem hu hv
    · refine (Subgroup.map_le_iff_le_comap.mpr ?_) ⟨p.1, ih p.2, rfl⟩
      rw [Subgroup.closure_le]; rintro _ ⟨i, j, hij, h⟩
      exact h ▸ Subgroup.subset_closure ⟨i.castSucc, j.castSucc,
        Fin.castSucc_lt_castSucc_iff.mpr hij, castSuccHom_pureBraidGen i j hij⟩

/-- Packaged Fadell–Neuwirth split short exact sequence for `pureSubgroup n`. -/
theorem pureBraid_fadellNeuwirth_splitExact (n : ℕ) :
    Function.Injective (artinRep n) ∧
    Function.Injective (pureLastHomPure n) ∧
    Function.Surjective (pureForgetLastHom n) ∧
    (pureForgetLastHom n).comp (pureCastSuccHom n) = MonoidHom.id (pureSubgroup n) ∧
    (pureForgetLastHom n).ker = (pureLastHomPure n).range ∧
    Nonempty (FreeGroup (Fin n) ⋊[pureArtinRep n] pureSubgroup n ≃* pureSubgroup (n + 1)) ∧
    pureSubgroup n =
      Subgroup.closure {b | ∃ (i j : Fin n) (hij : i < j), b = pureBraidGen i j hij} :=
  ⟨artinRep_injective n, pureLastHomPure_injective n, pureForgetLastHom_surjective n,
   pureForgetLastHom_comp_pureCastSuccHom n, pureForgetLastHom_ker n,
   ⟨pureBraidCombingEquiv n⟩, pureSubgroup_eq_closure n⟩

/-- Non-degenerate witness: `pureBraidGen 0 1` and `pureBraidGen 1 2` do not commute in
`pureSubgroup 3` or `pureSubgroup 4`. -/
theorem pureBraidGen_noncommuting_witness :
    (⟨pureBraidGen (n := 3) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ :
        pureSubgroup 3) *
        ⟨pureBraidGen (n := 3) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ ≠
      ⟨pureBraidGen (n := 3) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ *
        ⟨pureBraidGen (n := 3) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ ∧
    (⟨pureBraidGen (n := 4) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ :
        pureSubgroup 4) *
        ⟨pureBraidGen (n := 4) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ ≠
      ⟨pureBraidGen (n := 4) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ *
        ⟨pureBraidGen (n := 4) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ := by
  have h3 : pureBraidGen (n := 3) 0 1 (by decide) * pureBraidGen (n := 3) 1 2 (by decide) ≠
      pureBraidGen (n := 3) 1 2 (by decide) * pureBraidGen (n := 3) 0 1 (by decide) := fun h ↦ by
    rw [show pureBraidGen (n := 3) 0 1 (by decide) = (sigma 0)⁻¹ ^ 2 by
          simp [pureBraidGen_eq_invSweep, invSweep],
        show pureBraidGen (n := 3) 1 2 (by decide) = (sigma 1)⁻¹ ^ 2 by
          simp [pureBraidGen_eq_invSweep, invSweep]] at h
    have ha := congrArg (fun b : BraidGroup 3 ↦ artinRep 3 b (FreeGroup.of 0)) h
    have hs0 : strand (n := 3) (0 : Fin 2) = 0 := Fin.ext (by simp [val_strand])
    have hss0 : strandSucc (n := 3) (0 : Fin 2) = 1 := Fin.ext (by simp [val_strandSucc])
    have hs1 : strand (n := 3) (1 : Fin 2) = 1 := Fin.ext (by simp [val_strand])
    have hss1 : strandSucc (n := 3) (1 : Fin 2) = 2 := Fin.ext (by simp [val_strandSucc])
    have h0_s0 : artinRep 3 ((sigma (n := 3) 0)⁻¹ ^ 2) (FreeGroup.of 0) =
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 := by
      rw [sq, map_mul, MulAut.mul_apply, ← hs0, artinRep_inv_sigma_strand,
        artinRep_inv_sigma_strandSucc, hs0, hss0]
    have h0_s1 : artinRep 3 ((sigma (n := 3) 1)⁻¹ ^ 2) (FreeGroup.of 0) = FreeGroup.of 0 := by
      rw [sq, map_mul, MulAut.mul_apply,
        artinRep_inv_sigma_of_ne 1 (by rw [hs1]; decide) (by rw [hss1]; decide),
        artinRep_inv_sigma_of_ne 1 (by rw [hs1]; decide) (by rw [hss1]; decide)]
    have h1_s1 : artinRep 3 ((sigma (n := 3) 1)⁻¹ ^ 2) (FreeGroup.of 1) =
        (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 := by
      rw [sq, map_mul, MulAut.mul_apply, ← hs1, artinRep_inv_sigma_strand,
        artinRep_inv_sigma_strandSucc, hs1, hss1]
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, h0_s1, h0_s0, map_mul, map_mul,
      map_inv, h1_s1, h0_s1] at ha
    have hred := congrArg FreeGroup.toWord ha; revert hred; decide
  refine ⟨fun h ↦ h3 (congrArg Subtype.val h), fun h ↦ h3 ?_⟩
  have hinj : pureCastSuccHom 3 (⟨pureBraidGen (n := 3) 0 1 (by decide),
        pureBraidGen_mem_pureSubgroup _ _ _⟩ *
      ⟨pureBraidGen (n := 3) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩) =
    pureCastSuccHom 3 (⟨pureBraidGen (n := 3) 1 2 (by decide),
        pureBraidGen_mem_pureSubgroup _ _ _⟩ *
      ⟨pureBraidGen (n := 3) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩) := by
    apply Subtype.ext
    simp only [coe_pureCastSuccHom, Subgroup.coe_mul, map_mul, castSuccHom_pureBraidGen]
    exact congrArg Subtype.val h
  exact congrArg Subtype.val (pureCastSuccHom_injective 3 hinj)

end FadellNeuwirth

end KnotTheory.KrammerGenusThurston
