/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.KnotTheory.BraidWord.Jones

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.BraidWord.Equivalence
import TauCeti.KnotTheory.BraidWord.FreeCancellation.Closure
import TauCeti.KnotTheory.Markov.Closure
import TauCeti.KnotTheory.Markov.Components
import TauCeti.KnotTheory.Markov.Skein
import all TauCeti.KnotTheory.Markov.Basic

/-!
# Braid Jones Polynomial, Component Count Helpers, and Total Linking Number

This module builds directly on precompiled `TauCeti` braid, Markov-braid, and Laurent-polynomial
carriers (independent of `PaperLib.KnotTheory.JonesPolynomial.Basic`). It provides helper
lemmas on the canonical link component count `TauCeti.MarkovBraid.componentCount`
(`componentCount_eq_orbitCount`, `componentCount_pos`, `componentCount_strandIncl`,
`componentCount_sigma_mul_eq_inv`, `componentCount_sigma_mul_cases`), defines the
Laurent-polynomial Jones invariant `braidJones` on closed Markov braids, and defines the doubled
and halved total linking numbers `braidDoubledLinking` and `braidTotalLinking` via
`wordDoubledLinkingAux` and `wordDoubledLinking`. It proves Markov invariance, the Jones skein
relation, parity of doubled linking, crossing-change formulas, and the Laurent-unit inversion
helper `val_unit_T_inv`. All results are proved under standard Lean axioms.
-/

public section

namespace KnotTheory.BMWTangleJonesRoots

open TauCeti LaurentPolynomial

/-- The inverse of the unit `T n` in `R[T;T⁻¹]ˣ` coerces to `T (-n)`. -/
theorem val_unit_T_inv {R : Type*} [Semiring R] (n : ℤ) :
    (((isUnit_T (R := R) n).unit⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T (-n) := by
  simpa using val_isUnit_T_unit_inv_pow (R := R) n 1

/-! ### Section 1: Component Count Helpers and Braid Jones Polynomial -/

/-- The canonical link component count `β.componentCount` equals the orbit count of the
underlying strand permutation of `β`. -/
theorem componentCount_eq_orbitCount (β : MarkovBraid) :
    β.componentCount = orbitCount (BraidGroup.permHom (β.predStrands + 1) β.braid) := by
  unfold TauCeti.MarkovBraid.componentCount
  rfl

/-- Every Markov braid closure has at least one link component. -/
theorem componentCount_pos (β : MarkovBraid) : 1 ≤ β.componentCount := by
  rw [componentCount_eq_orbitCount]; exact Equiv.Perm.orbitCount_pos _

/-- Adding an uncrossed top strand increases `MarkovBraid.componentCount` by `1`. -/
theorem componentCount_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    MarkovBraid.componentCount ⟨n + 1, BraidGroup.strandIncl b⟩ =
      MarkovBraid.componentCount ⟨n, b⟩ + 1 := by
  have hstab : orbitCount (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b) *
      Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) =
      MarkovBraid.componentCount ⟨n, b⟩ := by
    rw [← BraidGroup.permHom_sigma_last, ← map_mul, ← componentCount_eq_orbitCount
      ⟨n + 1, BraidGroup.strandIncl b * BraidGroup.sigma (n := n + 2) (Fin.last n)⟩]
    exact MarkovBraid.componentCount_stabilize b
  have hsw := orbitCount_mul_swap_add_one
    (τ := BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b))
    (a := Fin.castSucc (Fin.last n)) (p := Fin.last (n + 1)) (BraidGroup.permHom_strandIncl_last b)
    (by intro h; exact absurd (congrArg Fin.val h) (by simp))
  rw [componentCount_eq_orbitCount]; exact hsw.symm.trans (congrArg (· + 1) hstab)

/-- Switching a crossing sign `(σᵢ c) ↔ (σᵢ⁻¹ c)` preserves `MarkovBraid.componentCount`. -/
theorem componentCount_sigma_mul_eq_inv {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ =
      MarkovBraid.componentCount ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ := by
  simp [componentCount_eq_orbitCount, BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap]

/-- Smoothing/resolving a crossing `σᵢ` changes `MarkovBraid.componentCount` by `±1` according to
whether the swapped strands lie in the same cycle of `permHom (n + 1) (σᵢ * c)`. -/
theorem componentCount_sigma_mul_cases {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    if (BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) i * c)).SameCycle
        (BraidGroup.strand (n := n + 1) i) (BraidGroup.strandSucc (n := n + 1) i)
    then MarkovBraid.componentCount ⟨n, c⟩ =
      MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ + 1
    else MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ =
      MarkovBraid.componentCount ⟨n, c⟩ + 1 := by
  set σ := BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) i * c)
  have hσc : BraidGroup.permHom (n + 1) c =
      Equiv.swap (BraidGroup.strand (n := n + 1) i) (BraidGroup.strandSucc (n := n + 1) i) * σ := by
    simp [σ, BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap, ← mul_assoc]
  simp only [componentCount_eq_orbitCount]; rw [hσc, orbitCount_mul_comm]
  split_ifs with hsc
  · exact orbitCount_mul_swap_of_sameCycle (BraidGroup.strand_ne_strandSucc (n := n + 1) i) hsc
  · exact (orbitCount_mul_swap_add_one_of_not_sameCycle hsc).symm

/-- The Jones polynomial of a Markov braid, defined by lifting `w.closure.jonesPolynomial`. -/
@[expose] noncomputable def braidJones (β : MarkovBraid) : ℤ[T;T⁻¹] :=
  MarkovBraid.liftWord (fun w ↦ w.closure.jonesPolynomial) β

/-- Defining equation for `braidJones`. -/
theorem braidJones_def (β : MarkovBraid) :
    braidJones β = MarkovBraid.liftWord (fun w ↦ w.closure.jonesPolynomial) β := rfl

private theorem jonesPolynomial_closure_eq_of_toBraid_eq {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : w.toBraid = w'.toBraid) : w.closure.jonesPolynomial = w'.closure.jonesPolynomial :=
  (BraidWord.reidemeisterEquiv_closure_of_toBraid_eq h).jonesPolynomial_eq

/-- `braidJones β` equals the closure Jones polynomial of any braid word representing `β.braid`. -/
theorem braidJones_eq_of_toBraid_eq {β : MarkovBraid} {w : BraidWord (β.predStrands + 1)}
    (hw : w.toBraid = β.braid) : braidJones β = w.closure.jonesPolynomial :=
  MarkovBraid.liftWord_eq_of_toBraid_eq (f := fun w ↦ w.closure.jonesPolynomial)
    jonesPolynomial_closure_eq_of_toBraid_eq hw

/-- Evaluation of `braidJones` on a braid word closure `⟨n, w.toBraid⟩`. -/
@[simp]
theorem braidJones_mk {n : ℕ} (w : BraidWord (n + 1)) :
    braidJones ⟨n, w.toBraid⟩ = w.closure.jonesPolynomial :=
  MarkovBraid.liftWord_mk (f := fun w ↦ w.closure.jonesPolynomial)
    jonesPolynomial_closure_eq_of_toBraid_eq w

/-- Relation between the Temperley–Lieb Markov trace `β.jonesTrace a` and `braidJones β`. -/
theorem jonesTrace_eq_mul_eval₂_braidJones {R : Type*} [CommRing R] (β : MarkovBraid) (a : Rˣ) :
    β.jonesTrace a =
      TemperleyLieb.jonesDelta a * eval₂ (Int.castRingHom R) (a⁻¹ ^ 2) (braidJones β) := by
  rcases β with ⟨n, b⟩; obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
  rw [braidJones_mk, BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial]

/-- `braidJones` is invariant under Markov equivalence. -/
theorem braidJones_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidJones β = braidJones γ := by
  obtain ⟨w, hw⟩ := BraidWord.toBraid_surjective β.braid
  obtain ⟨w', hw'⟩ := BraidWord.toBraid_surjective γ.braid
  rw [braidJones_eq_of_toBraid_eq hw, braidJones_eq_of_toBraid_eq hw']
  exact (h.reidemeisterEquiv_closure hw hw').jonesPolynomial_eq

private theorem eval₂_braidJones_cancel {p q : ℤ[T;T⁻¹]}
    (h : TemperleyLieb.jonesDelta (genericUnit ℤ) *
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) p =
      TemperleyLieb.jonesDelta (genericUnit ℤ) *
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) q) : p = q := by
  have hne : TemperleyLieb.jonesDelta (genericUnit ℤ) ≠ 0 := by
    rw [TemperleyLieb.jonesDelta_def]; intro h0
    have h1 := congrArg (eval₂ (Int.castRingHom ℤ) 1) h0
    rw [genericUnit_val, genericUnit_inv, map_zero, map_neg, map_add, map_pow, map_pow,
      eval₂_T, eval₂_T] at h1
    norm_num at h1
  have h2 := mul_left_cancel₀ hne h
  rw [show Int.castRingHom ℤ[T;T⁻¹] = C from RingHom.ext_int _ _] at h2
  refine eval₂_C_injective_of_val_eq_T (k := -2) ?_ (by decide) h2
  rw [Units.val_pow_eq_pow_val, genericUnit_inv, sq, ← T_add]
  norm_num

/-- The Jones polynomial of the one-strand unknot `⟨0, 1⟩` is `1`. -/
@[simp]
theorem braidJones_one_zero : braidJones ⟨0, 1⟩ = 1 := by
  rw [braidJones_eq_of_toBraid_eq (w := ([] : BraidWord 1)) BraidWord.toBraid_nil,
    BraidWord.closure_nil]
  have hu : OrientedPDCode.unlink (Multiset.replicate 1 true) = OrientedPDCode.unknot true := by
    rw [OrientedPDCode.eq_unlink (OrientedPDCode.unknot true),
      OrientedPDCode.crossinglessComponents_unknot, Multiset.replicate_one]
  rw [hu, OrientedPDCode.jonesPolynomial_unknot]

/-- Adding a disjoint uncrossed strand multiplies `braidJones` by `-(T 1 + T (-1))`. -/
theorem braidJones_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidJones ⟨n + 1, BraidGroup.strandIncl b⟩ = -(T 1 + T (-1)) * braidJones ⟨n, b⟩ := by
  apply eval₂_braidJones_cancel; set a := genericUnit ℤ
  have htr := MarkovBraid.jonesTrace_strandIncl a b
  rw [jonesTrace_eq_mul_eval₂_braidJones, jonesTrace_eq_mul_eval₂_braidJones] at htr
  have h1 : (((a⁻¹ ^ 2 : (ℤ[T;T⁻¹])ˣ) ^ (1 : ℤ) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
      ((a⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 2 := by rw [zpow_one, Units.val_pow_eq_pow_val]
  have hm1 : (((a⁻¹ ^ 2 : (ℤ[T;T⁻¹])ˣ) ^ (-1 : ℤ) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
      (a : ℤ[T;T⁻¹]) ^ 2 := by rw [zpow_neg_one, inv_pow, inv_inv, Units.val_pow_eq_pow_val]
  rw [htr, map_mul, map_neg, map_add, eval₂_T, eval₂_T, h1, hm1, TemperleyLieb.jonesDelta_def]
  ring

/-- The Jones skein relation for `braidJones`. -/
theorem braidJones_skein {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    T (-2) * braidJones ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ -
      T 2 * braidJones ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
    (T 1 - T (-1)) * braidJones ⟨n, b * c⟩ := by
  apply eval₂_braidJones_cancel; set a := genericUnit ℤ
  have hsk := MarkovBraid.jonesTrace_skein a b c i
  rw [jonesTrace_eq_mul_eval₂_braidJones, jonesTrace_eq_mul_eval₂_braidJones,
    jonesTrace_eq_mul_eval₂_braidJones] at hsk
  have h1 : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (a⁻¹ ^ 2) (T (-2)) = (a : ℤ[T;T⁻¹]) ^ 4 := by
    rw [eval₂_T]; simp only [zpow_neg, zpow_ofNat, inv_pow, inv_inv, Units.val_pow_eq_pow_val]
    ring
  have h2 : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (a⁻¹ ^ 2) (T 2) =
      ((a⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 4 := by
    rw [eval₂_T]; simp only [zpow_ofNat, Units.val_pow_eq_pow_val]; ring
  have h3 : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (a⁻¹ ^ 2) (T 1 - T (-1)) =
      ((a⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 2 - (a : ℤ[T;T⁻¹]) ^ 2 := by
    rw [map_sub, eval₂_T, eval₂_T, zpow_one, zpow_neg_one, Units.val_pow_eq_pow_val, inv_pow,
      inv_inv, Units.val_pow_eq_pow_val]
  rw [map_sub, map_mul, map_mul, map_mul, h1, h2, h3]; linear_combination hsk

/-- The stabilized two-strand unknot `⟨1, σ₀⟩` has Jones polynomial `1`. -/
@[simp]
theorem braidJones_sigma_zero : braidJones ⟨1, BraidGroup.sigma (n := 2) 0⟩ = 1 := by
  change braidJones ⟨1, BraidGroup.sigma (n := 2) (Fin.last 0)⟩ = 1
  rw [braidJones_eq_of_markovEquiv markovEquiv_sigma_last_one_one, braidJones_one_zero]

/-! ### Section 2: Total Linking Number on Braid Words and Markov Braids -/

/-- Twice the signed count of inter-component crossings in a braid word relative to ambient
permutation `π` and prefix permutation `ρ`. -/
@[expose] def wordDoubledLinkingAux {n : ℕ} (π ρ : Equiv.Perm (Fin n)) : BraidWord n → ℤ
  | [] => 0
  | (i, ε) :: w =>
    (if π.SameCycle (ρ (BraidGroup.strand i)) (ρ (BraidGroup.strandSucc i)) then 0 else (ε : ℤ)) +
      wordDoubledLinkingAux π (ρ * BraidGroup.transposition i) w

/-- Empty-word base case for `wordDoubledLinkingAux`. -/
@[simp]
theorem wordDoubledLinkingAux_nil {n : ℕ} (π ρ : Equiv.Perm (Fin n)) :
    wordDoubledLinkingAux π ρ [] = 0 := rfl

/-- Step recursion for `wordDoubledLinkingAux` on a leading crossing `(i, ε)`. -/
@[simp]
theorem wordDoubledLinkingAux_cons {n : ℕ} (π ρ : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) (ε : ℤˣ) (w : BraidWord n) :
    wordDoubledLinkingAux π ρ ((i, ε) :: w) =
      (if π.SameCycle (ρ (BraidGroup.strand i)) (ρ (BraidGroup.strandSucc i)) then 0 else (ε : ℤ)) +
        wordDoubledLinkingAux π (ρ * BraidGroup.transposition i) w := rfl

/-- Twice the total linking number of the closure of a braid word `w`. -/
@[expose] def wordDoubledLinking {n : ℕ} (w : BraidWord n) : ℤ :=
  wordDoubledLinkingAux (BraidGroup.permHom n w.toBraid) 1 w

/-- Defining expression for `wordDoubledLinking`. -/
theorem wordDoubledLinking_def {n : ℕ} (w : BraidWord n) :
    wordDoubledLinking w = wordDoubledLinkingAux (BraidGroup.permHom n w.toBraid) 1 w := rfl

/-- The empty braid word has doubled linking number `0`. -/
@[simp]
theorem wordDoubledLinking_nil (n : ℕ) : wordDoubledLinking (n := n) [] = 0 := rfl

private theorem permHom_sigma_zpow {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) :
    BraidGroup.permHom n (BraidGroup.sigma i ^ (ε : ℤ)) = BraidGroup.transposition i := by
  rw [map_zpow, BraidGroup.permHom_sigma]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [BraidGroup.transposition_eq_swap]

private theorem wordDoubledLinkingAux_append {n : ℕ} (π ρ : Equiv.Perm (Fin n))
    (u v : BraidWord n) :
    wordDoubledLinkingAux π ρ (u ++ v) =
      wordDoubledLinkingAux π ρ u +
        wordDoubledLinkingAux π (ρ * BraidGroup.permHom n u.toBraid) v := by
  induction u generalizing ρ with
  | nil => simp [BraidWord.toBraid_nil]
  | cons x u ih =>
    rcases x with ⟨i, ε⟩
    simp only [List.cons_append, wordDoubledLinkingAux_cons, BraidWord.toBraid_cons, map_mul,
      permHom_sigma_zpow, ← mul_assoc]
    rw [ih, add_assoc]

private theorem sameCycle_conj_iff {α : Type*} (π τ : Equiv.Perm α) (a b : α) :
    (τ * π * τ⁻¹).SameCycle (τ a) (τ b) ↔ π.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, τ.injective (by rw [conj_zpow] at hk; simpa [Equiv.Perm.mul_apply] using hk)⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, by rw [conj_zpow]; simpa [Equiv.Perm.mul_apply] using congrArg τ hk⟩⟩

private theorem wordDoubledLinkingAux_conj {n : ℕ} (π ρ τ : Equiv.Perm (Fin n)) (w : BraidWord n) :
    wordDoubledLinkingAux (τ * π * τ⁻¹) (τ * ρ) w = wordDoubledLinkingAux π ρ w := by
  induction w generalizing ρ with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨i, ε⟩
    simp only [wordDoubledLinkingAux_cons, Equiv.Perm.mul_apply]
    rw [mul_assoc τ ρ (BraidGroup.transposition i), ih]; congr 1
    by_cases hc : π.SameCycle (ρ (BraidGroup.strand i)) (ρ (BraidGroup.strandSucc i))
    · simp [hc, (sameCycle_conj_iff π τ _ _).mpr hc]
    · simp [hc, mt (sameCycle_conj_iff π τ _ _).mp hc]

private theorem wordDoubledLinking_insert {n : ℕ} (u v : BraidWord n) (i : Fin (n - 1)) (ε : ℤˣ) :
    wordDoubledLinking (u ++ v) = wordDoubledLinking (u ++ [(i, ε), (i, -ε)] ++ v) := by
  have hB : BraidWord.toBraid (u ++ [(i, ε), (i, -ε)] ++ v) = BraidWord.toBraid (u ++ v) := by
    simp [BraidWord.toBraid_append, BraidWord.toBraid_cons, zpow_neg]
  rw [wordDoubledLinking_def, wordDoubledLinking_def, hB, List.append_assoc,
    wordDoubledLinkingAux_append, wordDoubledLinkingAux_append]; congr 1
  set π := BraidGroup.permHom n (u ++ v).toBraid; set ρ := BraidGroup.permHom n u.toBraid
  simp only [List.cons_append, List.nil_append, wordDoubledLinkingAux_cons, one_mul,
    Equiv.Perm.mul_apply, BraidGroup.transposition_apply_strand,
    BraidGroup.transposition_apply_strandSucc, BraidGroup.mul_transposition_mul_self]
  by_cases hc : π.SameCycle (ρ (BraidGroup.strand i)) (ρ (BraidGroup.strandSucc i))
  · simp [hc, hc.symm]
  · simp [hc, show ¬π.SameCycle (ρ (BraidGroup.strandSucc i)) (ρ (BraidGroup.strand i)) from
      fun h' ↦ hc h'.symm, ← add_assoc]

private theorem wordDoubledLinking_artinStep {n : ℕ} {u v : BraidWord n}
    (hs : BraidWord.ArtinStep u v) : wordDoubledLinking u = wordDoubledLinking v := by
  rw [wordDoubledLinking_def, wordDoubledLinking_def, BraidWord.toBraid_eq_of_artinStep hs]
  cases hs with
  | commute u v h =>
    rename_i a b
    have htr := BraidGroup.transposition_mul_transposition_comm h
    have hnd := BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h12 : BraidGroup.strand a.1 ≠ BraidGroup.strand b.1 := hnd.1.2.1
    have h13 : BraidGroup.strand a.1 ≠ BraidGroup.strandSucc b.1 := hnd.1.2.2
    have h23 : BraidGroup.strandSucc a.1 ≠ BraidGroup.strand b.1 := hnd.2.1.1
    have h24 : BraidGroup.strandSucc a.1 ≠ BraidGroup.strandSucc b.1 := hnd.2.1.2
    have hba1 : BraidGroup.transposition b.1 (BraidGroup.strand a.1) = BraidGroup.strand a.1 := by
      rw [BraidGroup.transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne h12 h13
    have hba2 : BraidGroup.transposition b.1 (BraidGroup.strandSucc a.1) =
        BraidGroup.strandSucc a.1 := by
      rw [BraidGroup.transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne h23 h24
    have hab1 : BraidGroup.transposition a.1 (BraidGroup.strand b.1) = BraidGroup.strand b.1 := by
      rw [BraidGroup.transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne h12.symm h23.symm
    have hab2 : BraidGroup.transposition a.1 (BraidGroup.strandSucc b.1) =
        BraidGroup.strandSucc b.1 := by
      rw [BraidGroup.transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne h13.symm h24.symm
    rw [wordDoubledLinkingAux_append, wordDoubledLinkingAux_append]; congr 1
    rw [wordDoubledLinkingAux_cons, wordDoubledLinkingAux_cons,
      wordDoubledLinkingAux_cons, wordDoubledLinkingAux_cons]
    simp only [one_mul, Equiv.Perm.mul_apply, hab1, hab2, hba1, hba2, mul_assoc, htr]
    ring
  | braid u v ε h =>
    rename_i i j
    have htr := BraidGroup.transposition_braid (Or.inl h.symm)
    rw [wordDoubledLinkingAux_append, wordDoubledLinkingAux_append]; congr 1
    simp only [wordDoubledLinkingAux_cons, one_mul, mul_assoc, htr]
    have hsb := BraidGroup.strand_eq_strandSucc_of_succ h.symm
    have hne1 := (BraidGroup.strand_ne_strandSucc_of_succ h.symm).symm
    have hne2 : BraidGroup.strandSucc j ≠ BraidGroup.strandSucc i := fun h' ↦
      absurd (congrArg Fin.val h') (by simp [BraidGroup.val_strandSucc]; omega)
    have hta : BraidGroup.transposition i (BraidGroup.strandSucc j) = BraidGroup.strandSucc j := by
      rw [BraidGroup.transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have htb : BraidGroup.transposition j (BraidGroup.strand i) = BraidGroup.strand i := by
      rw [BraidGroup.transposition_eq_swap, hsb]
      exact Equiv.swap_apply_of_ne_of_ne (BraidGroup.strand_ne_strandSucc i) hne1.symm
    have hstep1 : BraidGroup.transposition j (BraidGroup.strandSucc i) =
        BraidGroup.strandSucc j := by rw [← hsb, BraidGroup.transposition_apply_strand]
    simp only [Equiv.Perm.mul_apply, hsb, BraidGroup.transposition_apply_strandSucc,
      BraidGroup.transposition_apply_strand, hta, htb, hstep1]; ring

private theorem wordDoubledLinking_eq_of_toBraid_eq {n : ℕ} {w w' : BraidWord n}
    (h : w.toBraid = w'.toBraid) : wordDoubledLinking w = wordDoubledLinking w' :=
  BraidWord.WordEquiv.induction (motive := fun u v ↦ wordDoubledLinking u = wordDoubledLinking v)
    wordDoubledLinking_artinStep
    (fun hs ↦ by cases hs with
      | insert u v i ε => exact wordDoubledLinking_insert u v i ε
      | delete u v i ε => exact (wordDoubledLinking_insert u v i ε).symm)
    (fun _ ↦ rfl) (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    ((BraidWord.toBraid_eq_iff_wordEquiv (w := w) (w' := w')).mp h)

private theorem wordDoubledLinking_rotate {n : ℕ} (w : BraidWord n) (k : ℕ) :
    wordDoubledLinking (w.rotate k) = wordDoubledLinking w := by
  have hone : ∀ (x : Fin (n - 1) × ℤˣ) (v : BraidWord n),
      wordDoubledLinking (v ++ [x]) = wordDoubledLinking (x :: v) := by
    rintro ⟨i, ε⟩ v; set τ := BraidGroup.transposition i
    set σ := BraidGroup.permHom n (BraidWord.toBraid ((i, ε) :: v))
    have hτinv : τ⁻¹ = τ := by simp [τ, BraidGroup.transposition_eq_swap]
    have hτ2 : τ * τ = 1 := BraidGroup.transposition_mul_self i
    have hπ : BraidGroup.permHom n (BraidWord.toBraid (v ++ [(i, ε)])) = τ * σ * τ⁻¹ := by
      simp only [σ, BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
        mul_one, map_mul, permHom_sigma_zpow, hτinv, ← mul_assoc]
      change BraidGroup.permHom n v.toBraid * τ = τ * τ * BraidGroup.permHom n v.toBraid * τ
      rw [hτ2, one_mul]
    rw [wordDoubledLinking_def, wordDoubledLinking_def, wordDoubledLinkingAux_append]
    simp only [wordDoubledLinkingAux_cons, wordDoubledLinkingAux_nil, add_zero, one_mul]
    have htail : wordDoubledLinkingAux (BraidGroup.permHom n (BraidWord.toBraid (v ++ [(i, ε)])))
        1 v = wordDoubledLinkingAux σ τ v := by
      have hc := wordDoubledLinkingAux_conj σ τ τ v; rw [← hπ, hτ2] at hc; exact hc
    have hlast : (BraidGroup.permHom n (BraidWord.toBraid (v ++ [(i, ε)]))).SameCycle
        (BraidGroup.permHom n v.toBraid (BraidGroup.strand i))
        (BraidGroup.permHom n v.toBraid (BraidGroup.strandSucc i)) ↔
        σ.SameCycle (BraidGroup.strand i) (BraidGroup.strandSucc i) := by
      have hmul : BraidGroup.permHom n v.toBraid = τ * σ := by
        simp [σ, BraidWord.toBraid_cons, permHom_sigma_zpow, ← mul_assoc, τ,
          BraidGroup.transposition_mul_self]
      rw [hπ, hmul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, sameCycle_conj_iff]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, σ.injective (by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm, zpow_add_one, Equiv.Perm.mul_apply]
          exact hm)⟩,
        fun ⟨m, hm⟩ ↦ ⟨m, by
          rw [← Equiv.Perm.mul_apply, ← zpow_add_one, add_comm, zpow_one_add, Equiv.Perm.mul_apply,
            hm]⟩⟩
    rw [htail, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    by_cases hc : σ.SameCycle (BraidGroup.strand i) (BraidGroup.strandSucc i)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hlast.mpr hc) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hc h]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hlast.mp h) hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc]; ring
  induction k generalizing w with
  | zero => simp
  | succ k ih => cases w with | nil => simp | cons x v => rw [List.rotate_cons_succ, ih, hone]

private theorem wordDoubledLinkingAux_strandIncl {n : ℕ}
    (π ρ : Equiv.Perm (Fin (n + 1))) (π' ρ' : Equiv.Perm (Fin (n + 2)))
    (hsc : ∀ a b : Fin (n + 1), π'.SameCycle a.castSucc b.castSucc ↔ π.SameCycle a b)
    (hρ : ∀ a : Fin (n + 1), ρ' a.castSucc = (ρ a).castSucc) (u : BraidWord (n + 1)) :
    wordDoubledLinkingAux π' ρ' u.strandIncl = wordDoubledLinkingAux π ρ u := by
  induction u generalizing ρ ρ' with
  | nil =>
    rw [show BraidWord.strandIncl ([] : BraidWord (n + 1)) = [] by simp [BraidWord.strandIncl_def]]
    rfl
  | cons x u ih =>
    rcases x with ⟨i, η⟩
    have hsc' : π'.SameCycle (ρ' (BraidGroup.strand (n := n + 2) i.castSucc))
        (ρ' (BraidGroup.strandSucc (n := n + 2) i.castSucc)) ↔
        π.SameCycle (ρ (BraidGroup.strand i)) (ρ (BraidGroup.strandSucc i)) := by
      rw [BraidGroup.strand_castSucc, BraidGroup.strandSucc_castSucc, hρ, hρ, hsc]
    have hstep : ∀ a : Fin (n + 1),
        (ρ' * BraidGroup.transposition (n := n + 2) i.castSucc) a.castSucc =
          ((ρ * BraidGroup.transposition i) a).castSucc := fun a ↦ by
      simp only [Equiv.Perm.mul_apply, BraidGroup.transposition_eq_swap,
        BraidGroup.strand_castSucc, BraidGroup.strandSucc_castSucc]
      by_cases h1 : a = BraidGroup.strand i
      · subst h1; simp [hρ]
      · by_cases h2 : a = BraidGroup.strandSucc i
        · subst h2; simp [hρ]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (Fin.castSucc_injective _ h))
              (fun h ↦ h2 (Fin.castSucc_injective _ h)), hρ]
    rw [show BraidWord.strandIncl ((i, η) :: u) = (i.castSucc, η) :: BraidWord.strandIncl u by
        simp [BraidWord.strandIncl_def],
      wordDoubledLinkingAux_cons, wordDoubledLinkingAux_cons, ih _ _ hstep]
    by_cases hc : π.SameCycle (ρ (BraidGroup.strand i)) (ρ (BraidGroup.strandSucc i))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hsc'.mpr hc) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hsc'.mp h) hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc]

private theorem wordDoubledLinking_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    wordDoubledLinking w.strandIncl = wordDoubledLinking w := by
  have hπ : ∀ a : Fin (n + 1), BraidGroup.permHom (n + 2) w.strandIncl.toBraid a.castSucc =
      (BraidGroup.permHom (n + 1) w.toBraid a).castSucc := fun a ↦ by
    rw [BraidWord.toBraid_strandIncl, BraidGroup.permHom_strandIncl_castSucc]
  have hpow : ∀ (k : ℤ) (a : Fin (n + 1)),
      (BraidGroup.permHom (n + 2) w.strandIncl.toBraid ^ k) a.castSucc =
        ((BraidGroup.permHom (n + 1) w.toBraid ^ k) a).castSucc := fun k a ↦ by
    induction k using Int.induction_on generalizing a with
    | zero => simp
    | succ _ hm =>
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ, hm]
    | pred _ hm =>
      have hinv : ∀ b : Fin (n + 1),
          (BraidGroup.permHom (n + 2) w.strandIncl.toBraid)⁻¹ b.castSucc =
            ((BraidGroup.permHom (n + 1) w.toBraid)⁻¹ b).castSucc := fun b ↦
        (BraidGroup.permHom (n + 2) w.strandIncl.toBraid).injective (by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hπ,
            ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, hm]
  exact wordDoubledLinkingAux_strandIncl _ 1 _ 1 (fun a b ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, Fin.castSucc_injective _ (by rw [← hpow]; exact hk)⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, by rw [hpow, hk]⟩⟩) (fun _ ↦ rfl) w

private theorem wordDoubledLinking_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    wordDoubledLinking (w.stabilize ε) = wordDoubledLinking w := by
  set π := BraidGroup.permHom (n + 1) w.toBraid
  set π' := BraidGroup.permHom (n + 2) (w.stabilize ε).toBraid
  have hπ' : π' = BraidGroup.permHom (n + 2) (BraidGroup.strandIncl w.toBraid) *
      Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) := by
    have hsw : BraidGroup.transposition (n := n + 2) (Fin.last n) =
        Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) := by
      rw [← BraidGroup.permHom_sigma, BraidGroup.permHom_sigma_last]
    simp [π', BraidWord.toBraid_stabilize, permHom_sigma_zpow, hsw]
  have hsc_eq : ∀ a b : Fin (n + 1), π'.SameCycle a.castSucc b.castSucc ↔ π.SameCycle a b :=
    fun a b ↦ by
      have hq := (MarkovBraid.stabilizeComponentsEquiv w.toBraid).injective.eq_iff
        (a := (⟦a⟧ : (⟨n, w.toBraid⟩ : MarkovBraid).Components)) (b := ⟦b⟧)
      rw [MarkovBraid.stabilizeComponentsEquiv_mk, MarkovBraid.stabilizeComponentsEquiv_mk] at hq
      rw [hπ', ← BraidGroup.permHom_sigma_last, ← map_mul]
      exact ⟨fun h ↦ Quotient.exact (hq.mp (Quotient.sound h)),
             fun h ↦ Quotient.exact (hq.mpr (Quotient.sound h))⟩
  have hlast_sc : π'.SameCycle
      (BraidGroup.permHom (n + 2) w.strandIncl.toBraid (BraidGroup.strand (Fin.last n)))
      (BraidGroup.permHom (n + 2) w.strandIncl.toBraid (BraidGroup.strandSucc (Fin.last n))) := by
    rw [show BraidGroup.strand (n := n + 2) (Fin.last n) = (Fin.last n).castSucc from
        Fin.ext (by simp [BraidGroup.val_strand]),
      show BraidGroup.strandSucc (n := n + 2) (Fin.last n) = Fin.last (n + 1) from
        Fin.ext (by simp [BraidGroup.val_strandSucc]),
      BraidWord.toBraid_strandIncl, BraidGroup.permHom_strandIncl_last]
    refine ⟨-1, ?_⟩; apply π'.injective; simp [hπ', Equiv.Perm.mul_apply]
  rw [wordDoubledLinking_def, wordDoubledLinking_def]
  change wordDoubledLinkingAux π' 1 (w.stabilize ε) = wordDoubledLinkingAux π 1 w
  rw [BraidWord.stabilize_def, wordDoubledLinkingAux_append]
  simp only [wordDoubledLinkingAux_cons, wordDoubledLinkingAux_nil, one_mul, hlast_sc, ↓reduceIte,
    add_zero]
  exact wordDoubledLinkingAux_strandIncl π 1 π' 1 hsc_eq (fun _ ↦ rfl) w

/-- Twice the total linking number of a Markov braid closure. -/
@[expose] noncomputable def braidDoubledLinking (β : MarkovBraid) : ℤ :=
  MarkovBraid.liftWord wordDoubledLinking β

/-- Defining expression for `braidDoubledLinking`. -/
theorem braidDoubledLinking_def (β : MarkovBraid) :
    braidDoubledLinking β = MarkovBraid.liftWord wordDoubledLinking β := rfl

/-- `braidDoubledLinking β` equals `wordDoubledLinking w` for any representing braid word `w`. -/
theorem braidDoubledLinking_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    braidDoubledLinking β = wordDoubledLinking w :=
  MarkovBraid.liftWord_eq_of_toBraid_eq (f := wordDoubledLinking)
    wordDoubledLinking_eq_of_toBraid_eq hw

/-- Evaluation of `braidDoubledLinking` on a braid word closure `⟨n, w.toBraid⟩`. -/
@[simp]
theorem braidDoubledLinking_mk {n : ℕ} (w : BraidWord (n + 1)) :
    braidDoubledLinking ⟨n, w.toBraid⟩ = wordDoubledLinking w :=
  MarkovBraid.liftWord_mk (f := wordDoubledLinking) wordDoubledLinking_eq_of_toBraid_eq w

/-- `braidDoubledLinking` is invariant under Markov equivalence. -/
theorem braidDoubledLinking_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidDoubledLinking β = braidDoubledLinking γ :=
  MarkovEquiv.liftWord_eq wordDoubledLinking wordDoubledLinking_eq_of_toBraid_eq
    wordDoubledLinking_rotate wordDoubledLinking_stabilize h

/-- Adding an uncrossed strand preserves `braidDoubledLinking`. -/
theorem braidDoubledLinking_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidDoubledLinking ⟨n + 1, BraidGroup.strandIncl b⟩ = braidDoubledLinking ⟨n, b⟩ := by
  obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
  rw [braidDoubledLinking_eq_of_toBraid_eq (β := ⟨n + 1, BraidGroup.strandIncl w.toBraid⟩)
      (w := w.strandIncl) (BraidWord.toBraid_strandIncl w),
    braidDoubledLinking_mk, wordDoubledLinking_strandIncl]

/-- Crossing-change jump formula for `braidDoubledLinking`. -/
theorem braidDoubledLinking_crossing_change {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    braidDoubledLinking ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ -
      braidDoubledLinking ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
    if (BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) i * c)).SameCycle
        (BraidGroup.strand (n := n + 1) i) (BraidGroup.strandSucc (n := n + 1) i)
    then 0 else 2 := by
  obtain ⟨v, rfl⟩ := BraidWord.toBraid_surjective c
  let wp : BraidWord (n + 1) := (i, (1 : ℤˣ)) :: v
  let wm : BraidWord (n + 1) := (i, (-1 : ℤˣ)) :: v
  have hpos : wp.toBraid = BraidGroup.sigma (n := n + 1) i * v.toBraid := by
    dsimp only [wp]; rw [BraidWord.toBraid_cons]; simp
  have hneg : wm.toBraid = (BraidGroup.sigma (n := n + 1) i)⁻¹ * v.toBraid := by
    dsimp only [wm]; rw [BraidWord.toBraid_cons]; simp
  rw [braidDoubledLinking_eq_of_toBraid_eq hpos, braidDoubledLinking_eq_of_toBraid_eq hneg]
  have hperm : BraidGroup.permHom (n + 1) wp.toBraid = BraidGroup.permHom (n + 1) wm.toBraid := by
    simp [hpos, hneg, BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap]
  rw [wordDoubledLinking_def, wordDoubledLinking_def, ← hperm, hpos]
  simp only [wp, wm, wordDoubledLinkingAux_cons, Equiv.Perm.one_apply, Units.val_one,
    Units.val_neg]
  by_cases hc :
      (BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) i * v.toBraid)).SameCycle
        (BraidGroup.strand (n := n + 1) i) (BraidGroup.strandSucc (n := n + 1) i) <;>
    simp only [hc, ↓reduceIte] <;> ring

/-- For every Markov braid `β`, `braidDoubledLinking β` is even. -/
theorem even_braidDoubledLinking (β : MarkovBraid) : Even (braidDoubledLinking β) := by
  have h0 : (braidDoubledLinking β : ZMod 2) = 0 := congrFun
    (MarkovBraid.eq_of_skein (M := ZMod 2) (1 : (ZMod 2)ˣ) 0 1
      (F := fun γ ↦ (braidDoubledLinking γ : ZMod 2)) (G := fun _ ↦ 0)
      (fun _ _ h ↦ congrArg _ (braidDoubledLinking_eq_of_markovEquiv h)) (fun _ _ _ ↦ rfl)
      (fun _ c i ↦ by
        have h := congrArg (Int.cast (R := ZMod 2)) (braidDoubledLinking_crossing_change c i)
        simp only [Units.val_one, inv_one, one_smul, zero_smul, Int.cast_sub] at h ⊢
        rw [h]; split_ifs <;> decide)
      (fun _ _ _ ↦ by simp) (fun _ b ↦ by simp only [one_smul, braidDoubledLinking_strandIncl])
      (fun _ _ ↦ by simp)
      (by
        rw [braidDoubledLinking_eq_of_toBraid_eq (w := ([] : BraidWord 1)) BraidWord.toBraid_nil,
          wordDoubledLinking_nil]; rfl)) β
  rw [even_iff_two_dvd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h0

/-- The total linking number of the closure of a Markov braid. -/
@[expose] noncomputable def braidTotalLinking (β : MarkovBraid) : ℤ := braidDoubledLinking β / 2

/-- Defining expression for `braidTotalLinking`. -/
theorem braidTotalLinking_def (β : MarkovBraid) :
    braidTotalLinking β = braidDoubledLinking β / 2 := rfl

/-- Twice `braidTotalLinking β` equals `braidDoubledLinking β`. -/
theorem two_mul_braidTotalLinking (β : MarkovBraid) :
    2 * braidTotalLinking β = braidDoubledLinking β := by
  obtain ⟨k, hk⟩ := even_braidDoubledLinking β; rw [braidTotalLinking_def, hk]; omega

/-- `braidTotalLinking` is invariant under Markov equivalence. -/
theorem braidTotalLinking_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidTotalLinking β = braidTotalLinking γ :=
  congrArg (· / 2) (braidDoubledLinking_eq_of_markovEquiv h)

/-- Every trivial braid `⟨n, 1⟩` has total linking number `0`. -/
@[simp]
theorem braidTotalLinking_one (n : ℕ) : braidTotalLinking ⟨n, 1⟩ = 0 := by
  rw [braidTotalLinking_def,
    braidDoubledLinking_eq_of_toBraid_eq (w := ([] : BraidWord (n + 1))) BraidWord.toBraid_nil,
    wordDoubledLinking_nil]
  rfl

/-- The one-strand unknot `⟨0, 1⟩` has total linking number `0`. -/
theorem braidTotalLinking_one_zero : braidTotalLinking ⟨0, 1⟩ = 0 := braidTotalLinking_one 0

/-- Adding an uncrossed strand preserves `braidTotalLinking`. -/
theorem braidTotalLinking_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidTotalLinking ⟨n + 1, BraidGroup.strandIncl b⟩ = braidTotalLinking ⟨n, b⟩ :=
  congrArg (· / 2) (braidDoubledLinking_strandIncl b)

/-- Every knot (`β.componentCount = 1`) has total linking number `0`. -/
theorem braidTotalLinking_eq_zero_of_componentCount_eq_one {β : MarkovBraid}
    (hβ : β.componentCount = 1) : braidTotalLinking β = 0 := by
  rcases β with ⟨n, b⟩; obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
  rw [braidTotalLinking_def, braidDoubledLinking_mk]
  have hall : ∀ a b : Fin (n + 1), (BraidGroup.permHom (n + 1) w.toBraid).SameCycle a b := by
    rw [componentCount_eq_orbitCount] at hβ; exact orbitCount_le_one_iff.mp (le_of_eq hβ)
  have haux : ∀ (ρ : Equiv.Perm (Fin (n + 1))) (u : BraidWord (n + 1)),
      wordDoubledLinkingAux (BraidGroup.permHom (n + 1) w.toBraid) ρ u = 0 := fun ρ u ↦ by
    induction u generalizing ρ with
    | nil => rfl
    | cons x u ih =>
      rcases x with ⟨i, ε⟩
      rw [wordDoubledLinkingAux_cons, ite_eq_left_iff.mpr fun h ↦ absurd (hall _ _) h,
        zero_add, ih]
  rw [wordDoubledLinking_def, haux]; rfl

/-- Any positive full twist `σᵢ²` in `BraidGroup (n + 1)` has total linking number `1`. -/
theorem braidTotalLinking_sigma_pow_two {n : ℕ} (i : Fin n) :
    braidTotalLinking ⟨n, BraidGroup.sigma (n := n + 1) i ^ 2⟩ = 1 := by
  let w : BraidWord (n + 1) := [(i, (1 : ℤˣ)), (i, (1 : ℤˣ))]
  have hw : w.toBraid = BraidGroup.sigma (n := n + 1) i ^ 2 := by
    dsimp only [w]
    rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one,
      Units.val_one, zpow_one, sq]
  have hperm : BraidGroup.permHom (n + 1) w.toBraid = 1 := by
    rw [hw, map_pow, BraidGroup.permHom_sigma, sq, BraidGroup.transposition_mul_self]
  have hns1 : ¬(1 : Equiv.Perm (Fin (n + 1))).SameCycle
      (BraidGroup.strand (n := n + 1) i) (BraidGroup.strandSucc (n := n + 1) i) := by
    rintro ⟨k, hk⟩; rw [one_zpow, Equiv.Perm.one_apply] at hk
    exact BraidGroup.strand_ne_strandSucc (n := n + 1) i hk
  have hns2 : ¬(1 : Equiv.Perm (Fin (n + 1))).SameCycle
      (BraidGroup.strandSucc (n := n + 1) i) (BraidGroup.strand (n := n + 1) i) :=
    fun h ↦ hns1 h.symm
  rw [braidTotalLinking_def, braidDoubledLinking_eq_of_toBraid_eq hw, wordDoubledLinking_def, hperm]
  dsimp only [w]
  rw [wordDoubledLinkingAux_cons, Equiv.Perm.one_apply, Equiv.Perm.one_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hns1, one_mul, wordDoubledLinkingAux_cons,
    BraidGroup.transposition_apply_strand, BraidGroup.transposition_apply_strandSucc,
    ite_eq_right_iff.mpr fun h ↦ absurd h hns2, wordDoubledLinkingAux_nil]
  norm_num

/-- The positive Hopf link `⟨1, σ₀²⟩` has total linking number `1`. -/
theorem braidTotalLinking_hopfLink :
    braidTotalLinking ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩ = 1 :=
  braidTotalLinking_sigma_pow_two 0

/-- Crossing-change jump formula for `braidTotalLinking`. -/
theorem braidTotalLinking_crossing_change {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    braidTotalLinking ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ -
      braidTotalLinking ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
    if (BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) i * c)).SameCycle
        (BraidGroup.strand (n := n + 1) i) (BraidGroup.strandSucc (n := n + 1) i)
    then 0 else 1 := by
  have hdiff := braidDoubledLinking_crossing_change c i
  have h1 := two_mul_braidTotalLinking ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩
  have h2 := two_mul_braidTotalLinking ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩
  split_ifs at hdiff ⊢ <;> omega

end KnotTheory.BMWTangleJonesRoots
