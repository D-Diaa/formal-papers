/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.LinkingNumber.Basic
public import TauCeti.KnotTheory.Markov.Conway

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.BraidWord.ArtinEquivalence
import TauCeti.KnotTheory.BraidWord.Equivalence
import TauCeti.KnotTheory.BraidWord.FreeCancellation.Basic
import TauCeti.KnotTheory.BraidWord.PDCode
import TauCeti.KnotTheory.Markov.Skein

/-!
# Conway Skein Coefficients, Finite-Type Invariants, and Braid Linking

This module defines the coefficient functionals `conwayCoeff r` of the Conway polynomial on closed
braids (`MarkovBraid`) and their Markov quotient (`MarkovLinkClass`), proves that `conwayCoeff r`
is a finite-type (Vassiliev) invariant of degree `r` via the skein divisibility
`X ^ |J| ∣ vassilievDiffConway w J`, introduces the permutation-level doubled linking sum
`braidDoubledLinking` matching `OrientedPDCode.doubledTotalLinkingNumber`, proves its parity
(`even_doubledTotalLinkingNumber_closure`), and establishes single-cycle vanishing, crossing-sign
jump, and pure two-strand replicate formulas using standard Lean axioms.
-/

public section

open scoped BigOperators
open Polynomial TauCeti TauCeti.BraidGroup TauCeti.PDCode

namespace KnotTheory.Vassiliev

/-! ### 1. Conway Coefficient Functionals and Markov Descent -/

section ConwayCoefficients

/-- The `r`-th Conway polynomial coefficient `c_r(β) := (∇_β).coeff r` on `MarkovBraid`. -/
noncomputable def conwayCoeff (r : ℕ) (β : MarkovBraid) : ℤ :=
  β.conwayPolynomial.coeff r

/-- Defining equation for `conwayCoeff`. -/
theorem conwayCoeff_def (r : ℕ) (β : MarkovBraid) :
    conwayCoeff r β = β.conwayPolynomial.coeff r :=
  (rfl)

/-- `conwayCoeff r` is invariant under Markov equivalence. -/
theorem conwayCoeff_eq_of_markovEquiv {r : ℕ} {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    conwayCoeff r β = conwayCoeff r γ := by
  rw [conwayCoeff_def, conwayCoeff_def, MarkovEquiv.conwayPolynomial_eq h]

/-- The setoid on `MarkovBraid` given by `MarkovEquiv`. -/
@[expose] def markovSetoid : Setoid MarkovBraid where
  r := MarkovEquiv
  iseqv := MarkovEquiv.equivalence

/-- Quotient of `MarkovBraid` by `MarkovEquiv` representing oriented link types. -/
abbrev MarkovLinkClass : Type := Quotient markovSetoid

/-- Descent of `conwayCoeff r` to `MarkovLinkClass`. -/
noncomputable def conwayCoeffClass (r : ℕ) : MarkovLinkClass → ℤ :=
  Quotient.lift (conwayCoeff r) fun _ _ h ↦ conwayCoeff_eq_of_markovEquiv h

/-- Evaluation of `conwayCoeffClass r` on a braid representative. -/
@[simp]
theorem conwayCoeffClass_mk (r : ℕ) (β : MarkovBraid) :
    conwayCoeffClass r (Quotient.mk markovSetoid β) = conwayCoeff r β := by
  rw [conwayCoeffClass, Quotient.lift_mk]

/-- Value of `conwayCoeff r` on the `(n + 1)`-component unlink. -/
@[simp]
theorem conwayCoeff_one (r n : ℕ) :
    conwayCoeff r ⟨n, 1⟩ = if r = 0 ∧ n = 0 then 1 else 0 := by
  rw [conwayCoeff_def, MarkovBraid.conwayPolynomial_one]
  by_cases hn : n = 0
  · subst hn
    simp [Polynomial.coeff_one]
  · simp [hn]

/-- `conwayCoeff r` vanishes on split links with an isolated unknotted strand. -/
@[simp]
theorem conwayCoeff_strandIncl (r n : ℕ) (b : BraidGroup (n + 1)) :
    conwayCoeff r ⟨n + 1, strandIncl b⟩ = 0 := by
  rw [conwayCoeff_def, MarkovBraid.conwayPolynomial_strandIncl, Polynomial.coeff_zero]

/-- Degree-zero skein invariance of `conwayCoeff 0`. -/
theorem conwayCoeff_skein_zero {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    conwayCoeff 0 ⟨n, b * sigma (n := n + 1) i * c⟩ =
      conwayCoeff 0 ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (MarkovBraid.conwayPolynomial_skein b c i)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero] at h
  rw [conwayCoeff_def, conwayCoeff_def]
  exact sub_eq_zero.mp h

/-- Positive-degree Conway skein recursion for `conwayCoeff (r + 1)`. -/
theorem conwayCoeff_skein_succ (r : ℕ) {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    conwayCoeff (r + 1) ⟨n, b * sigma (n := n + 1) i * c⟩ -
        conwayCoeff (r + 1) ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ =
      conwayCoeff r ⟨n, b * c⟩ := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff (r + 1)) (MarkovBraid.conwayPolynomial_skein b c i)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul] at h
  exact h

end ConwayCoefficients

/-! ### 2. Alternating Finite-Type Differences and Vassiliev Degree of `conwayCoeff r` -/

section FiniteTypeInvariants

/-- Flip the signs of the crossings in `S : Finset (Fin w.length)` in a braid word `w`. -/
def flipWord {n : ℕ} (w : BraidWord n) (S : Finset (Fin w.length)) : BraidWord n :=
  List.ofFn fun j : Fin w.length ↦ (w[j.1].1, if j ∈ S then -w[j.1].2 else w[j.1].2)

/-- Length preservation for `flipWord`. -/
@[simp]
theorem length_flipWord {n : ℕ} (w : BraidWord n) (S : Finset (Fin w.length)) :
    (flipWord w S).length = w.length := by
  simp [flipWord]

/-- Alternating Vassiliev difference of a Markov invariant `f : MarkovBraid → R` over a subset
`J` of crossing positions in a braid word `w`. -/
noncomputable def vassilievDiff {R : Type*} [AddCommGroup R] (f : MarkovBraid → R)
    {n : ℕ} (w : BraidWord (n + 1)) (J : Finset (Fin w.length)) : R :=
  ∑ S ∈ J.powerset, (-1 : ℤ) ^ S.card • f ⟨n, (flipWord w S).toBraid⟩

/-- Defining equation for `vassilievDiff`. -/
theorem vassilievDiff_def {R : Type*} [AddCommGroup R] (f : MarkovBraid → R)
    {n : ℕ} (w : BraidWord (n + 1)) (J : Finset (Fin w.length)) :
    vassilievDiff f w J =
      ∑ S ∈ J.powerset, (-1 : ℤ) ^ S.card • f ⟨n, (flipWord w S).toBraid⟩ :=
  (rfl)

/-- A Markov invariant `f : MarkovBraid → R` is a **finite-type (Vassiliev) invariant of degree
`≤ d`** when its alternating difference vanishes on every `(d + 1)`-element crossing subset. -/
def IsFiniteTypeInvariant (d : ℕ) {R : Type*} [AddCommGroup R] (f : MarkovBraid → R) : Prop :=
  ∀ ⦃n : ℕ⦄ (w : BraidWord (n + 1)) (J : Finset (Fin w.length)),
    d < J.card → vassilievDiff f w J = 0

/-- Defining characterization of `IsFiniteTypeInvariant`. -/
theorem isFiniteTypeInvariant_iff (d : ℕ) {R : Type*} [AddCommGroup R] (f : MarkovBraid → R) :
    IsFiniteTypeInvariant d f ↔
      ∀ ⦃n : ℕ⦄ (w : BraidWord (n + 1)) (J : Finset (Fin w.length)),
        d < J.card → vassilievDiff f w J = 0 :=
  Iff.rfl

/-- Alternating finite-type difference of the Conway polynomial on a braid word `w` and crossing
subset `J`. -/
noncomputable def vassilievDiffConway {n : ℕ} (w : BraidWord (n + 1))
    (J : Finset (Fin w.length)) : ℤ[X] :=
  vassilievDiff MarkovBraid.conwayPolynomial w J

/-- Defining equation for `vassilievDiffConway`. -/
theorem vassilievDiffConway_def {n : ℕ} (w : BraidWord (n + 1))
    (J : Finset (Fin w.length)) :
    vassilievDiffConway w J = vassilievDiff MarkovBraid.conwayPolynomial w J :=
  (rfl)

private def skipEmb (L j₀ : ℕ) (h : j₀ < L) : Fin (L - 1) ↪ Fin L where
  toFun k := if hk : k.1 < j₀ then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
  inj' a b hab := by
    ext
    have h1 := congrArg Fin.val hab
    dsimp only at h1
    by_cases ha : a.1 < j₀ <;> by_cases hb : b.1 < j₀ <;> simp [ha, hb] at h1 <;> omega

private theorem skipEmb_apply_val {L j₀ : ℕ} (h : j₀ < L) (k : Fin (L - 1)) :
    (skipEmb L j₀ h k).1 = if k.1 < j₀ then k.1 else k.1 + 1 := by
  change (if hk : k.1 < j₀ then (⟨k.1, by omega⟩ : Fin L) else
    ⟨k.1 + 1, by omega⟩).1 = _
  by_cases hk : k.1 < j₀
  · rw [dite_eq_left hk, ite_eq_left hk]
  · rw [dite_eq_right hk, ite_eq_right hk]

private theorem skipEmb_ne {L j₀ : ℕ} (h : j₀ < L) (k : Fin (L - 1)) :
    skipEmb L j₀ h k ≠ ⟨j₀, h⟩ := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [skipEmb_apply_val] at hv
  dsimp only at hv
  split_ifs at hv <;> omega

private theorem exists_skipEmb_eq_of_ne {L j₀ : ℕ} (h : j₀ < L) {j : Fin L}
    (hj : j ≠ ⟨j₀, h⟩) : ∃ k : Fin (L - 1), skipEmb L j₀ h k = j := by
  have hjv : j.1 ≠ j₀ := fun h' ↦ hj (Fin.ext h')
  by_cases hlt : j.1 < j₀
  · refine ⟨⟨j.1, by omega⟩, Fin.ext ?_⟩
    rw [skipEmb_apply_val]
    dsimp only
    rw [ite_eq_left hlt]
  · refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩
    have hnlt : ¬ j.1 - 1 < j₀ := by omega
    rw [skipEmb_apply_val]
    dsimp only
    rw [ite_eq_right hnlt]
    omega

private theorem list_take_append_getElem_cons_drop {α : Type*} (l : List α) {i : ℕ}
    (hi : i < l.length) : l.take i ++ l[i] :: l.drop (i + 1) = l := by
  have hdrop : l.drop i = l[i] :: l.drop (i + 1) := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
    cases k <;> simp
  rw [← hdrop, List.take_append_drop]

private theorem flipWord_eraseIdx_parts {n : ℕ} (w : BraidWord (n + 1)) (j₀ : Fin w.length)
    (S : Finset (Fin w.length)) (hj₀ : j₀ ∉ S) :
    let u : BraidWord (n + 1) := (flipWord w S).take j₀.1
    let v : BraidWord (n + 1) := (flipWord w S).drop (j₀.1 + 1)
    flipWord w S = u ++ (w[j₀.1].1, w[j₀.1].2) :: v ∧
      flipWord w (insert j₀ S) = u ++ (w[j₀.1].1, -w[j₀.1].2) :: v := by
  intro u v
  have hlenS : (flipWord w S).length = w.length := length_flipWord w S
  have hlenI : (flipWord w (insert j₀ S)).length = w.length := length_flipWord w (insert j₀ S)
  have htake : (flipWord w (insert j₀ S)).take j₀.1 = u := by
    refine List.ext_getElem (by simp [u, hlenS, hlenI]) fun k hk1 hk2 ↦ ?_
    have hk_lt : k < j₀.1 := by
      rw [List.length_take, hlenI] at hk1
      omega
    simp only [u, List.getElem_take, flipWord, List.getElem_ofFn, Finset.mem_insert]
    have hne : (⟨k, by omega⟩ : Fin w.length) ≠ j₀ := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    simp [hne]
  have hdrop : (flipWord w (insert j₀ S)).drop (j₀.1 + 1) = v := by
    refine List.ext_getElem (by simp [v, hlenS, hlenI]) fun k hk1 hk2 ↦ ?_
    have hk_lt : j₀.1 + 1 + k < w.length := by
      rw [List.length_drop, hlenI] at hk1
      omega
    simp only [v, List.getElem_drop, flipWord, List.getElem_ofFn, Finset.mem_insert]
    have hne : (⟨j₀.1 + 1 + k, hk_lt⟩ : Fin w.length) ≠ j₀ := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    simp [hne]
  have hgetS : (flipWord w S)[j₀.1]'(by rw [hlenS]; exact j₀.isLt) = (w[j₀.1].1, w[j₀.1].2) := by
    simp [flipWord, hj₀]
  have hgetI : (flipWord w (insert j₀ S))[j₀.1]'(by rw [hlenI]; exact j₀.isLt) =
      (w[j₀.1].1, -w[j₀.1].2) := by
    simp [flipWord]
  constructor
  · have := list_take_append_getElem_cons_drop (flipWord w S) (by rw [hlenS]; exact j₀.isLt)
    simpa [u, v, hgetS] using this.symm
  · have := list_take_append_getElem_cons_drop (flipWord w (insert j₀ S))
      (by rw [hlenI]; exact j₀.isLt)
    simpa [htake, hdrop, hgetI] using this.symm

private theorem flipWord_take_append_drop {n : ℕ} (w : BraidWord (n + 1)) (j₀ : Fin w.length)
    (S' : Finset (Fin (w.take j₀.1 ++ w.drop (j₀.1 + 1)).length)) :
    let w' := w.take j₀.1 ++ w.drop (j₀.1 + 1)
    let e : Fin w'.length ↪ Fin w.length :=
      (Fin.castOrderIso (by
          simp only [w', List.length_append, List.length_take, List.length_drop]
          omega)).toEquiv.toEmbedding.trans (skipEmb w.length j₀.1 j₀.isLt)
    (flipWord w (S'.map e)).take j₀.1 ++ (flipWord w (S'.map e)).drop (j₀.1 + 1) =
      flipWord w' S' := by
  intro w' e
  have hw' : w'.length = w.length - 1 := by
    simp only [w', List.length_append, List.length_take, List.length_drop]; omega
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · simp only [List.length_append, List.length_take, List.length_drop, length_flipWord, hw']
    omega
  · simp only [List.length_append, List.length_take, List.length_drop, length_flipWord,
      min_eq_left j₀.isLt.le] at hk1
    by_cases hk : k < j₀.1
    · have hlt_take : k < ((flipWord w (S'.map e)).take j₀.1).length := by
        rw [List.length_take, length_flipWord, min_eq_left j₀.isLt.le]; exact hk
      rw [List.getElem_append_left hlt_take, List.getElem_take]
      have hk_w' : k < w'.length := by rw [hw']; omega
      have hget_w' : w'[k]'hk_w' = w[k]'(by omega) := by
        simp only [w']
        rw [List.getElem_append_left (by rw [List.length_take, min_eq_left j₀.isLt.le]; exact hk),
          List.getElem_take]
      have he_eq : e ⟨k, hk_w'⟩ = ⟨k, by omega⟩ := by
        ext
        change (if hk' : k < j₀.1 then (⟨k, by omega⟩ : Fin w.length) else
          ⟨k + 1, by omega⟩).1 = k
        rw [dite_eq_left hk]
      simp only [flipWord, List.getElem_ofFn, hget_w', Finset.mem_map]
      have hiff : (∃ x ∈ S', e x = ⟨k, by omega⟩) ↔ ⟨k, hk_w'⟩ ∈ S' := by
        constructor
        · rintro ⟨x, hx, hxe⟩
          have hkx : x = ⟨k, hk_w'⟩ := e.injective (hxe.trans he_eq.symm)
          exact hkx ▸ hx
        · intro hx
          exact ⟨⟨k, hk_w'⟩, hx, he_eq⟩
      rw [if_congr hiff rfl rfl]
    · have hlt_take : ¬ k < ((flipWord w (S'.map e)).take j₀.1).length := by
        rw [List.length_take, length_flipWord, min_eq_left j₀.isLt.le]; exact hk
      rw [List.getElem_append_right (not_lt.mp hlt_take), List.getElem_drop]
      simp_rw [List.length_take, length_flipWord, min_eq_left j₀.isLt.le]
      have hk_w' : k < w'.length := by rw [hw']; omega
      have hget_w' : w'[k]'hk_w' = w[j₀.1 + 1 + (k - j₀.1)]'(by omega) := by
        simp only [w']
        have hlt_w_take : ¬ k < (w.take j₀.1).length := by
          rw [List.length_take, min_eq_left j₀.isLt.le]; exact hk
        rw [List.getElem_append_right (not_lt.mp hlt_w_take), List.getElem_drop]
        simp_rw [List.length_take, min_eq_left j₀.isLt.le]
      have he_eq : e ⟨k, hk_w'⟩ = ⟨j₀.1 + 1 + (k - j₀.1), by omega⟩ := by
        ext
        have hnlt : ¬ k < j₀.1 := hk
        change (if hk' : k < j₀.1 then (⟨k, by omega⟩ : Fin w.length) else
          ⟨k + 1, by omega⟩).1 = j₀.1 + 1 + (k - j₀.1)
        rw [dite_eq_right hnlt]
        dsimp only
        omega
      simp only [flipWord, List.getElem_ofFn, hget_w', Finset.mem_map]
      have hiff : (∃ x ∈ S', e x = ⟨j₀.1 + 1 + (k - j₀.1), by omega⟩) ↔ ⟨k, hk_w'⟩ ∈ S' := by
        constructor
        · rintro ⟨x, hx, hxe⟩
          have hkx : x = ⟨k, hk_w'⟩ := e.injective (hxe.trans he_eq.symm)
          exact hkx ▸ hx
        · intro hx
          exact ⟨⟨k, hk_w'⟩, hx, he_eq⟩
      rw [if_congr hiff rfl rfl]

/-- Every alternating difference `vassilievDiffConway w J` is divisible by `X ^ J.card`. -/
theorem X_pow_dvd_vassilievDiffConway {n : ℕ} (w : BraidWord (n + 1))
    (J : Finset (Fin w.length)) :
    Polynomial.X ^ J.card ∣ vassilievDiffConway w J := by
  suffices h : ∀ (m : ℕ) {n : ℕ} (w : BraidWord (n + 1)) (J : Finset (Fin w.length)),
      J.card = m → Polynomial.X ^ m ∣ vassilievDiffConway w J from
    h J.card w J rfl
  intro m
  induction m with
  | zero =>
    intro n w J hm
    rw [pow_zero]
    exact one_dvd _
  | succ m ih =>
    intro n w J hm
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hne
    let J' : Finset (Fin w.length) := J.erase j₀
    have hj₀J' : j₀ ∉ J' := Finset.notMem_erase j₀ J
    have hJ : insert j₀ J' = J := Finset.insert_erase hj₀
    have hcardJ' : J'.card = m := by
      have h1 := Finset.card_erase_add_one hj₀
      change J'.card + 1 = J.card at h1
      omega
    have hpart : vassilievDiffConway w J =
        ∑ S ∈ J'.powerset, (-1 : ℤ) ^ S.card •
          ((flipWord w S).conwayPolynomial - (flipWord w (insert j₀ S)).conwayPolynomial) := by
      rw [vassilievDiffConway_def, vassilievDiff_def, ← hJ, Finset.powerset_insert]
      rw [Finset.sum_union]
      · have himg : (∑ S ∈ J'.powerset.image (insert j₀),
            (-1 : ℤ) ^ S.card • MarkovBraid.conwayPolynomial ⟨n, (flipWord w S).toBraid⟩) =
            ∑ S ∈ J'.powerset,
              -((-1 : ℤ) ^ S.card •
                MarkovBraid.conwayPolynomial ⟨n, (flipWord w (insert j₀ S)).toBraid⟩) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hS' : j₀ ∉ S := fun h ↦ hj₀J' (Finset.mem_powerset.mp hS h)
            rw [Finset.card_insert_of_notMem hS', pow_succ, mul_neg_one, neg_smul]
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 : j₀ ∉ S₁ := fun h ↦ hj₀J' (Finset.mem_powerset.mp hS₁ h)
            have h2 : j₀ ∉ S₂ := fun h ↦ hj₀J' (Finset.mem_powerset.mp hS₂ h)
            have he := congrArg (·.erase j₀) heq
            simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using he
        rw [himg, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [MarkovBraid.conwayPolynomial_mk, MarkovBraid.conwayPolynomial_mk,
          ← sub_eq_add_neg, ← smul_sub]
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_image] at hS2
        obtain ⟨T, _, rfl⟩ := hS2
        exact hj₀J' (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j₀ T))
    let w' : BraidWord (n + 1) := w.take j₀.1 ++ w.drop (j₀.1 + 1)
    have hw'len : w'.length = w.length - 1 := by
      simp only [w', List.length_append, List.length_take, List.length_drop]; omega
    let e : Fin w'.length ↪ Fin w.length :=
      (Fin.castOrderIso hw'len).toEquiv.toEmbedding.trans (skipEmb w.length j₀.1 j₀.isLt)
    have herange : ∀ {j : Fin w.length}, j ∈ J' → ∃ k : Fin w'.length, e k = j := by
      intro j hj
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      obtain ⟨k, hk⟩ := exists_skipEmb_eq_of_ne j₀.isLt (fun h ↦ hne (Fin.ext (congrArg Fin.val h)))
      refine ⟨(Fin.castOrderIso hw'len).symm k, ?_⟩
      simpa [e] using hk
    let J'' : Finset (Fin w'.length) := J'.preimage e (fun _ _ _ _ h ↦ e.injective h)
    have hmapJ'' : J''.map e = J' := by
      ext j
      rw [Finset.mem_map]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact Finset.mem_preimage.mp hk
      · intro hj
        obtain ⟨k, hk⟩ := herange hj
        exact ⟨k, Finset.mem_preimage.mpr (hk ▸ hj), hk⟩
    have hcardJ'' : J''.card = m := by
      rw [← Finset.card_map e, hmapJ'']; exact hcardJ'
    have hsub : ∀ S ∈ J'.powerset,
        (flipWord w S).conwayPolynomial - (flipWord w (insert j₀ S)).conwayPolynomial =
          ((w[j₀.1].2 : ℤ) • Polynomial.X) *
            (flipWord w' (S.preimage e (fun _ _ _ _ h ↦ e.injective h))).conwayPolynomial := by
      intro S hS
      have hS' : S ⊆ J' := Finset.mem_powerset.mp hS
      have hj₀S : j₀ ∉ S := fun h ↦ hj₀J' (hS' h)
      have hSmap : (S.preimage e (fun _ _ _ _ h ↦ e.injective h)).map e = S := by
        ext j
        rw [Finset.mem_map]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact Finset.mem_preimage.mp hk
        · intro hj
          obtain ⟨k, hk⟩ := herange (hS' hj)
          exact ⟨k, Finset.mem_preimage.mpr (hk ▸ hj), hk⟩
      have hparts := flipWord_eraseIdx_parts w j₀ S hj₀S
      have htake_drop : (flipWord w S).take j₀.1 ++ (flipWord w S).drop (j₀.1 + 1) =
          flipWord w' (S.preimage e (fun _ _ _ _ h ↦ e.injective h)) := by
        have ht := flipWord_take_append_drop w j₀ (S.preimage e (fun _ _ _ _ h ↦ e.injective h))
        change (flipWord w ((S.preimage e _).map e)).take j₀.1 ++
            (flipWord w ((S.preimage e _).map e)).drop (j₀.1 + 1) =
          flipWord w' (S.preimage e _) at ht
        rwa [hSmap] at ht
      rw [hparts.1, hparts.2, ← htake_drop]
      rcases Int.units_eq_one_or w[j₀.1].2 with hε | hε <;> rw [hε]
      · simpa using BraidWord.conwayPolynomial_skein _ _ w[j₀.1].1
      · have hskein := BraidWord.conwayPolynomial_skein
          ((flipWord w S).take j₀.1) ((flipWord w S).drop (j₀.1 + 1)) w[j₀.1].1
        simpa using congrArg Neg.neg hskein
    have hsum_rew : vassilievDiffConway w J =
        ((w[j₀.1].2 : ℤ) • Polynomial.X) * vassilievDiffConway w' J'' := by
      rw [hpart]
      have hbij : (∑ S ∈ J'.powerset, (-1 : ℤ) ^ S.card •
            (((w[j₀.1].2 : ℤ) • Polynomial.X) *
              (flipWord w' (S.preimage e (fun _ _ _ _ h ↦ e.injective h))).conwayPolynomial)) =
          ∑ S' ∈ J''.powerset, (-1 : ℤ) ^ S'.card •
            (((w[j₀.1].2 : ℤ) • Polynomial.X) * (flipWord w' S').conwayPolynomial) := by
        symm
        refine Finset.sum_bij (fun S' _ ↦ S'.map e)
          (fun S' hS' ↦ Finset.mem_powerset.mpr ?_)
          (fun _ _ _ _ h ↦ Finset.map_injective e h)
          (fun S hS ↦ ?_)
          (fun S' _ ↦ by rw [Finset.card_map, Finset.preimage_map])
        · rw [← hmapJ'']
          exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hS')
        · have hS' : S ⊆ J' := Finset.mem_powerset.mp hS
          refine ⟨S.preimage e (fun _ _ _ _ h ↦ e.injective h), Finset.mem_powerset.mpr ?_, ?_⟩
          · intro k hk
            exact Finset.mem_preimage.mpr (hS' (Finset.mem_preimage.mp hk))
          · ext j
            rw [Finset.mem_map]
            constructor
            · rintro ⟨k, hk, rfl⟩
              exact Finset.mem_preimage.mp hk
            · intro hj
              obtain ⟨k, hk⟩ := herange (hS' hj)
              exact ⟨k, Finset.mem_preimage.mpr (hk ▸ hj), hk⟩
      have hcongr : (∑ S ∈ J'.powerset, (-1 : ℤ) ^ S.card •
            ((flipWord w S).conwayPolynomial - (flipWord w (insert j₀ S)).conwayPolynomial)) =
          ∑ S ∈ J'.powerset, (-1 : ℤ) ^ S.card •
            (((w[j₀.1].2 : ℤ) • Polynomial.X) *
              (flipWord w' (S.preimage e (fun _ _ _ _ h ↦ e.injective h))).conwayPolynomial) :=
        Finset.sum_congr rfl fun S hS ↦ by rw [hsub S hS]
      rw [hcongr, hbij, vassilievDiffConway_def, vassilievDiff_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      simp only [MarkovBraid.conwayPolynomial_mk, zsmul_eq_mul]
      ring
    rw [hsum_rew]
    obtain ⟨q, hq⟩ := ih w' J'' hcardJ''
    refine ⟨(w[j₀.1].2 : ℤ) • q, ?_⟩
    rw [hq, pow_succ']
    simp only [smul_mul_assoc, mul_smul_comm]
    ac_rfl

/-- `conwayCoeff r` is a finite-type (Vassiliev) invariant of degree `≤ r`. -/
theorem conwayCoeff_isFiniteTypeInvariant (r : ℕ) :
    IsFiniteTypeInvariant r (conwayCoeff r) := by
  intro n w J hJ
  have hdiff : vassilievDiff (conwayCoeff r) w J = (vassilievDiffConway w J).coeff r := by
    rw [vassilievDiffConway_def, vassilievDiff_def, vassilievDiff_def]
    change _ = (Polynomial.lcoeff ℤ r) (∑ S ∈ J.powerset, _)
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, conwayCoeff_def]
  rw [hdiff]
  obtain ⟨q, hq⟩ := X_pow_dvd_vassilievDiffConway w J
  rw [hq, Polynomial.coeff_X_pow_mul']
  exact ite_eq_right (Nat.not_le.mpr hJ)

end FiniteTypeInvariants

/-! ### 3. Total Linking Number on Closed Braids via `OrientedPDCode.doubledTotalLinkingNumber` -/

section LinkingNumber

private noncomputable def prefixPerm {n : ℕ} (w : BraidWord (n + 1)) (t : ℕ) :
    Equiv.Perm (Fin (n + 1)) :=
  permHom (n + 1) (BraidWord.toBraid (n := n + 1) (w.take t))

private theorem prefixPerm_zero {n : ℕ} (w : BraidWord (n + 1)) : prefixPerm w 0 = 1 := by
  rw [prefixPerm, List.take_zero, BraidWord.toBraid_nil, map_one]

private theorem prefixPerm_length {n : ℕ} (w : BraidWord (n + 1)) :
    prefixPerm w w.length = permHom (n + 1) w.toBraid := by
  simp [prefixPerm]

private theorem prefixPerm_succ {n : ℕ} (w : BraidWord (n + 1)) {t : ℕ} (ht : t < w.length) :
    prefixPerm w (t + 1) = prefixPerm w t * transposition w[t].1 := by
  rw [prefixPerm, prefixPerm, List.take_succ_eq_append_getElem ht, BraidWord.toBraid_append,
    map_mul, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, map_zpow, permHom_sigma]
  rcases Int.units_eq_one_or w[t].2 with hε | hε <;> rw [hε]
  · simp
  · simp [transposition_eq_swap]

private theorem prefixPerm_eq_of_forall_not_mem {n : ℕ} (w : BraidWord (n + 1))
    {p : Fin (n + 1)} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (hnot : ∀ t : Fin w.length, a ≤ t.1 → t.1 < b → t ∉ w.crossingsAt p) :
    prefixPerm w b p = prefixPerm w a p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => rfl
  | succ d ih =>
    have had : a + d < w.length := by omega
    rw [← add_assoc, prefixPerm_succ w had, Equiv.Perm.mul_apply]
    have hnot_t : (⟨a + d, had⟩ : Fin w.length) ∉ w.crossingsAt p :=
      hnot ⟨a + d, had⟩ (by dsimp only; omega) (by dsimp only; omega)
    rw [BraidWord.mem_crossingsAt, not_or] at hnot_t
    have hfix : transposition w[a + d].1 p = p := by
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hnot_t.1 hnot_t.2]
    rw [hfix]
    exact ih (by omega) had.le fun t h1 h2 ↦ hnot t h1 (by omega)

private theorem crossingsAt_take_eq {n : ℕ} (w : BraidWord (n + 1)) (p : Fin (n + 1))
    {j : Fin w.length} (hj : j ∈ w.crossingsAt p) :
    let k := w.nextCrossing p j
    (j.1 < k.1 ∧ ∀ t : Fin w.length, j.1 + 1 ≤ t.1 → t.1 < k.1 → t ∉ w.crossingsAt p) ∨
      (k.1 ≤ j.1 ∧ (∀ t : Fin w.length, j.1 + 1 ≤ t.1 → t ∉ w.crossingsAt p) ∧
        ∀ t : Fin w.length, t.1 < k.1 → t ∉ w.crossingsAt p) := by
  intro k
  have hpair := List.pairwise_iff_getElem.mp
    (List.sortedLT_iff_pairwise.mp (w.sortedLT_crossingsAt p))
  have hmono {a b : ℕ} (ha : a < (w.crossingsAt p).length) (hb : b < (w.crossingsAt p).length)
      (hab : a ≤ b) : (w.crossingsAt p)[a] ≤ (w.crossingsAt p)[b] :=
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hpair a b ha hb h).le
  obtain ⟨m, hm, hjm⟩ := List.getElem_of_mem hj
  by_cases hm1 : m + 1 < (w.crossingsAt p).length
  · left
    have hk : k = (w.crossingsAt p)[m + 1] := by
      have hstep := w.nextCrossing_apply_getElem p m hm
      rw [hjm] at hstep
      refine hstep.trans ?_
      congr 1
      exact Nat.mod_eq_of_lt hm1
    have hjk : j.1 < k.1 := by
      rw [← hjm, hk]
      exact Fin.lt_def.mp (hpair m (m + 1) hm hm1 (Nat.lt_succ_self m))
    refine ⟨hjk, fun t ht1 ht2 htmem ↦ ?_⟩
    obtain ⟨r, hr, htr⟩ := List.getElem_of_mem htmem
    have h1 : m < r := by
      by_contra! hrm
      have hle : (w.crossingsAt p)[r] ≤ (w.crossingsAt p)[m] := hmono hr hm hrm
      rw [htr, hjm] at hle
      have hle' : t.1 ≤ j.1 := Fin.le_def.mp hle
      omega
    have h2 : r < m + 1 := by
      by_contra! hmr
      have hle : (w.crossingsAt p)[m + 1] ≤ (w.crossingsAt p)[r] := hmono hm1 hr hmr
      rw [← hk, htr] at hle
      have hle' : k.1 ≤ t.1 := Fin.le_def.mp hle
      omega
    omega
  · right
    have hmlast : m + 1 = (w.crossingsAt p).length := by omega
    have hk : k = (w.crossingsAt p)[0] := by
      have hstep := w.nextCrossing_apply_getElem p m hm
      rw [hjm] at hstep
      refine hstep.trans ?_
      congr 1
      rw [hmlast, Nat.mod_self]
    have hkj : k.1 ≤ j.1 := by
      rw [hk, ← hjm]
      exact Fin.le_def.mp (hmono (by omega) hm (Nat.zero_le m))
    refine ⟨hkj, fun t ht1 htmem ↦ ?_, fun t ht1 htmem ↦ ?_⟩
    · obtain ⟨r, hr, htr⟩ := List.getElem_of_mem htmem
      have hle : (w.crossingsAt p)[r] ≤ (w.crossingsAt p)[m] := hmono hr hm (by omega)
      rw [htr, hjm] at hle
      have hle' : t.1 ≤ j.1 := Fin.le_def.mp hle
      omega
    · obtain ⟨r, hr, htr⟩ := List.getElem_of_mem htmem
      have hle : (w.crossingsAt p)[0] ≤ (w.crossingsAt p)[r] := hmono (by omega) hr (Nat.zero_le r)
      rw [← hk, htr] at hle
      have hle' : k.1 ≤ t.1 := Fin.le_def.mp hle
      omega

private def outCrossing {n : ℕ} (w : BraidWord (n + 1))
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) : Fin w.length :=
  ((crossingSlotEquiv w.length).symm h).1

private def outStrand {n : ℕ} (w : BraidWord (n + 1))
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) : Fin (n + 1) :=
  let js := (crossingSlotEquiv w.length).symm h
  if js.2 = 1 then strandSucc w[js.1.1].1 else strand w[js.1.1].1

private theorem outCrossing_eq_of_symm {n : ℕ} (w : BraidWord (n + 1))
    {h : {h : Fin (4 * w.length) // w.closure.orientation h = true}}
    {j : Fin w.length} {slot : Fin 4}
    (hjs : (crossingSlotEquiv w.length).symm h.1 = (j, slot)) :
    outCrossing w h = j ∧
      outStrand w h = (if slot = 1 then strandSucc w[j.1].1 else strand w[j.1].1) := by
  refine ⟨by simp [outCrossing, hjs], ?_⟩
  dsimp only [outStrand]
  have hj1 : ((crossingSlotEquiv w.length).symm h.1).1 = j := by rw [hjs]
  have hj2 : ((crossingSlotEquiv w.length).symm h.1).2 = slot := by rw [hjs]
  have hget : w[((crossingSlotEquiv w.length).symm h.1).1.1] = w[j.1] := by
    simp only [hj1]
  simp only [hj2, hget]

private theorem outStrand_mem_crossingsAt {n : ℕ} (w : BraidWord (n + 1))
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) :
    outCrossing w h ∈ w.crossingsAt (outStrand w h) := by
  dsimp only [outCrossing, outStrand]
  rw [BraidWord.mem_crossingsAt]
  split_ifs <;> simp

private theorem outgoingSlot_outStrand {n : ℕ} (w : BraidWord (n + 1))
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) :
    w.outgoingSlot (outCrossing w h) (outStrand w h) =
      ((crossingSlotEquiv w.length).symm h).2 := by
  have hmem := h.2
  have heq := (crossingSlotEquiv w.length).apply_symm_apply h.1
  rcases hjs : (crossingSlotEquiv w.length).symm h.1 with ⟨j, slot⟩
  have hor : w.closure.orientation (crossingSlotEquiv w.length (j, slot)) = true := by
    rw [← hjs, heq]; exact hmem
  rw [BraidWord.orientation_closure, decide_eq_true_iff] at hor
  obtain ⟨hc, hs⟩ := outCrossing_eq_of_symm w hjs
  rw [hc, hs]
  rcases hor with rfl | rfl
  · rw [ite_eq_left rfl]
    exact w.outgoingSlot_strandSucc j
  · rw [ite_eq_right (by decide)]
    exact w.outgoingSlot_strand j

private theorem crossing_outCrossing {n : ℕ} (w : BraidWord (n + 1))
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) :
    w.closure.crossing (outCrossing w h)
        (w.outgoingSlot (outCrossing w h) (outStrand w h)) = h.1 := by
  rw [outgoingSlot_outStrand, BraidWord.crossing_closure]
  exact (crossingSlotEquiv w.length).apply_symm_apply h.1

private noncomputable def bottomStrand {n : ℕ} (w : BraidWord (n + 1))
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) : Fin (n + 1) :=
  prefixPerm w ((outCrossing w h).1 + 1) (outStrand w h)

private theorem componentPermOutgoing_step {n : ℕ} (w : BraidWord (n + 1))
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) :
    let j := outCrossing w h
    let p := outStrand w h
    let k := w.nextCrossing p j
    let q := transposition w[k.1].1 p
    outCrossing w (w.closure.componentPermOutgoing h) = k ∧
      outStrand w (w.closure.componentPermOutgoing h) = q := by
  intro j p k q
  have hmem : j ∈ w.crossingsAt p := outStrand_mem_crossingsAt w h
  have hmemk : k ∈ w.crossingsAt p := w.nextCrossing_mem_crossingsAt_iff.mpr hmem
  have hval : (w.closure.componentPermOutgoing h).1 =
      w.closure.crossing k (w.outgoingSlot k q) := by
    rw [OrientedPDCode.componentPermOutgoing_apply]
    dsimp only
    rw [PDCode.componentPerm_apply]
    rw [← crossing_outCrossing w h, w.edgePair_closure_outgoingSlot hmem,
      BraidWord.crossing_closure,
      ← Equiv.Perm.one_apply (crossingSlotEquiv w.length (k, w.incomingSlot k p)),
      ← w.halfEdge_closure]
    have hturn := w.closure.toPDCode.crossingTurn_crossing k (w.incomingSlot k p)
    change w.closure.crossingTurn
        (w.closure.halfEdge (crossingSlotEquiv w.length (k, w.incomingSlot k p))) =
      w.closure.crossing k (oppositeCrossingSlot (w.incomingSlot k p)) at hturn
    rw [hturn]
    rw [BraidWord.mem_crossingsAt] at hmemk
    rcases hmemk with hp | hp
    · have hq : q = strandSucc w[k.1].1 := by simp [q, hp, transposition_apply_strand]
      rw [hp, hq, BraidWord.incomingSlot_strand, BraidWord.outgoingSlot_strandSucc,
        oppositeCrossingSlot_apply]
      congr 1
    · have hq : q = strand w[k.1].1 := by simp [q, hp, transposition_apply_strandSucc]
      rw [hp, hq, BraidWord.incomingSlot_strandSucc, BraidWord.outgoingSlot_strand,
        oppositeCrossingSlot_apply]
      congr 1
  rw [BraidWord.crossing_closure] at hval
  have hsymm := congrArg (crossingSlotEquiv w.length).symm hval
  rw [Equiv.symm_apply_apply] at hsymm
  obtain ⟨hc, hs⟩ := outCrossing_eq_of_symm w hsymm
  refine ⟨hc, ?_⟩
  rw [hs]
  rw [BraidWord.mem_crossingsAt] at hmemk
  rcases hmemk with hp | hp
  · have hq : q = strandSucc w[k.1].1 := by simp [q, hp, transposition_apply_strand]
    rw [hq, BraidWord.outgoingSlot_strandSucc]; simp
  · have hq : q = strand w[k.1].1 := by simp [q, hp, transposition_apply_strandSucc]
    rw [hq, BraidWord.outgoingSlot_strand]
    simp

private theorem bottomStrand_componentPermOutgoing {n : ℕ} (w : BraidWord (n + 1))
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) :
    let j := outCrossing w h
    let k := outCrossing w (w.closure.componentPermOutgoing h)
    (j.1 < k.1 ∧ bottomStrand w (w.closure.componentPermOutgoing h) = bottomStrand w h) ∨
      (k.1 ≤ j.1 ∧
        bottomStrand w (w.closure.componentPermOutgoing h) =
          (permHom (n + 1) w.toBraid)⁻¹ (bottomStrand w h)) := by
  have hstep := componentPermOutgoing_step w h
  dsimp only at hstep
  set j := outCrossing w h
  set p := outStrand w h
  set k := w.nextCrossing p j
  set q := transposition w[k.1].1 p
  have hmem : j ∈ w.crossingsAt p := outStrand_mem_crossingsAt w h
  have hk_eq : outCrossing w (w.closure.componentPermOutgoing h) = k := hstep.1
  have hq_eq : outStrand w (w.closure.componentPermOutgoing h) = q := hstep.2
  have hbot' : bottomStrand w (w.closure.componentPermOutgoing h) = prefixPerm w k.1 p := by
    rw [bottomStrand, hk_eq, hq_eq, prefixPerm_succ w k.isLt, Equiv.Perm.mul_apply]
    simp [q, transposition_eq_swap]
  rcases crossingsAt_take_eq w p hmem with ⟨hjk, hbtw⟩ | ⟨hkj, hgt, hlt⟩
  · left
    rw [hk_eq]
    refine ⟨hjk, ?_⟩
    rw [hbot', bottomStrand]
    exact prefixPerm_eq_of_forall_not_mem w hjk k.isLt.le hbtw
  · right
    rw [hk_eq]
    refine ⟨hkj, ?_⟩
    have hP : permHom (n + 1) w.toBraid p = prefixPerm w (j.1 + 1) p := by
      rw [← prefixPerm_length w]
      exact prefixPerm_eq_of_forall_not_mem w j.isLt (le_refl _) fun t ht1 _ ↦ hgt t ht1
    have hpz : prefixPerm w 0 p = p := by rw [prefixPerm_zero]; rfl
    have hp0 : prefixPerm w k.1 p = p :=
      (prefixPerm_eq_of_forall_not_mem w (Nat.zero_le k.1) k.isLt.le
        fun t _ ht2 ↦ hlt t ht2).trans hpz
    rw [hbot', hp0, bottomStrand, ← hP]
    exact (Equiv.Perm.inv_eq_iff_eq.mpr rfl).symm

private theorem sameCycle_bottomStrand_of_sameCycle {n : ℕ} (w : BraidWord (n + 1))
    {x y : {h : Fin (4 * w.length) // w.closure.orientation h = true}}
    (hxy : w.closure.componentPermOutgoing.SameCycle x y) :
    (permHom (n + 1) w.toBraid).SameCycle (bottomStrand w x) (bottomStrand w y) := by
  have hstep : ∀ z : {h : Fin (4 * w.length) // w.closure.orientation h = true},
      (permHom (n + 1) w.toBraid).SameCycle (bottomStrand w z)
        (bottomStrand w (w.closure.componentPermOutgoing z)) := fun z ↦ by
    rcases bottomStrand_componentPermOutgoing w z with ⟨_, hz⟩ | ⟨_, hz⟩
    · rw [hz]
    · rw [hz]
      exact ⟨-1, by simp⟩
  exact Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply hstep hxy

private theorem sameCycle_of_bottomStrand_eq_of_le {n : ℕ} (w : BraidWord (n + 1)) :
    ∀ (d : ℕ) {x y : {h : Fin (4 * w.length) // w.closure.orientation h = true}},
      bottomStrand w x = bottomStrand w y →
      (outCrossing w x).1 ≤ (outCrossing w y).1 →
      (outCrossing w y).1 - (outCrossing w x).1 = d →
      w.closure.componentPermOutgoing.SameCycle x y := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x y hbot hle hd
    by_cases heq : (outCrossing w x).1 = (outCrossing w y).1
    · have hjxy : outCrossing w x = outCrossing w y := Fin.ext heq
      have hstr : outStrand w x = outStrand w y := by
        have hbot' := hbot
        dsimp only [bottomStrand] at hbot'
        rw [heq] at hbot'
        exact (prefixPerm w ((outCrossing w y).1 + 1)).injective hbot'
      have hxy : x = y := Subtype.ext <| by
        rw [← crossing_outCrossing w x, ← crossing_outCrossing w y, hjxy, hstr]
      rw [hxy]
    · have hlt : (outCrossing w x).1 < (outCrossing w y).1 := lt_of_le_of_ne hle heq
      set x' := w.closure.componentPermOutgoing x
      have hstep := bottomStrand_componentPermOutgoing w x
      have hk_gt : (outCrossing w x).1 < (outCrossing w x').1 ∧
          (outCrossing w x').1 ≤ (outCrossing w y).1 := by
        by_contra! hnot
        have hnone : ∀ t : Fin w.length,
            (outCrossing w x).1 + 1 ≤ t.1 → t.1 < (outCrossing w y).1 + 1 →
            t ∉ w.crossingsAt (outStrand w x) := by
          have hk_eq : outCrossing w x' = w.nextCrossing (outStrand w x) (outCrossing w x) :=
            (componentPermOutgoing_step w x).1
          rcases crossingsAt_take_eq w (outStrand w x) (outStrand_mem_crossingsAt w x) with
              ⟨hjk, hbtw⟩ | ⟨hkj, hgt, _⟩
          · rw [← hk_eq] at hjk hbtw
            have hyk : (outCrossing w y).1 < (outCrossing w x').1 := hnot hjk
            exact fun t ht1 ht2 ↦ hbtw t ht1 (by omega)
          · exact fun t ht1 _ ↦ hgt t ht1
        have hp_eq : prefixPerm w ((outCrossing w y).1 + 1) (outStrand w x) =
            prefixPerm w ((outCrossing w x).1 + 1) (outStrand w x) :=
          prefixPerm_eq_of_forall_not_mem w (by omega) (by omega) hnone
        have hstr : outStrand w x = outStrand w y := by
          apply (prefixPerm w ((outCrossing w y).1 + 1)).injective
          rw [hp_eq]
          exact hbot
        have hmem_y := outStrand_mem_crossingsAt w y
        rw [← hstr] at hmem_y
        exact hnone (outCrossing w y) (by omega) (by omega) hmem_y
      have hbot' : bottomStrand w x' = bottomStrand w y := by
        rcases hstep with ⟨_, hx'⟩ | ⟨hxk, _⟩
        · exact hx'.trans hbot
        · exact absurd hxk (not_le.mpr hk_gt.1)
      have hsc : w.closure.componentPermOutgoing.SameCycle x' y :=
        ih ((outCrossing w y).1 - (outCrossing w x').1) (by omega) hbot' hk_gt.2 rfl
      exact Equiv.Perm.sameCycle_apply_left.mp hsc

private theorem sameCycle_of_sameCycle_bottomStrand {n : ℕ} (w : BraidWord (n + 1))
    {x y : {h : Fin (4 * w.length) // w.closure.orientation h = true}}
    (hxy : (permHom (n + 1) w.toBraid).SameCycle (bottomStrand w x) (bottomStrand w y)) :
    w.closure.componentPermOutgoing.SameCycle x y := by
  have hsame : ∀ x y : {h : Fin (4 * w.length) // w.closure.orientation h = true},
      bottomStrand w x = bottomStrand w y → w.closure.componentPermOutgoing.SameCycle x y := by
    intro a b hab
    rcases le_total (outCrossing w a).1 (outCrossing w b).1 with hle | hle
    · exact sameCycle_of_bottomStrand_eq_of_le w _ hab hle rfl
    · exact (sameCycle_of_bottomStrand_eq_of_le w _ hab.symm hle rfl).symm
  have hinv_step : ∀ x : {h : Fin (4 * w.length) // w.closure.orientation h = true},
      ∃ z : {h : Fin (4 * w.length) // w.closure.orientation h = true},
        w.closure.componentPermOutgoing.SameCycle x z ∧
        bottomStrand w z = (permHom (n + 1) w.toBraid)⁻¹ (bottomStrand w x) := by
    intro x0
    let S : Finset {h : Fin (4 * w.length) // w.closure.orientation h = true} :=
      Finset.univ.filter fun z ↦ bottomStrand w z = bottomStrand w x0
    have hS : S.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨zmax, hzmax, hmax⟩ := S.exists_max_image (fun z ↦ (outCrossing w z).1) hS
    have hzbot : bottomStrand w zmax = bottomStrand w x0 := (Finset.mem_filter.mp hzmax).2
    have hsc_x0 : w.closure.componentPermOutgoing.SameCycle x0 zmax := hsame x0 zmax hzbot.symm
    set z' := w.closure.componentPermOutgoing zmax
    rcases bottomStrand_componentPermOutgoing w zmax with ⟨hgt', hzb⟩ | ⟨_, hzb⟩
    · have hz'S : z' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb.trans hzbot⟩
      exact absurd hgt' (not_lt.mpr (hmax z' hz'S))
    · refine ⟨z', hsc_x0.trans ⟨1, by simp [z']⟩, ?_⟩
      rw [hzb, hzbot]
  have hinv_sc : (permHom (n + 1) w.toBraid)⁻¹.SameCycle (bottomStrand w x) (bottomStrand w y) :=
    Equiv.Perm.sameCycle_inv.mpr hxy
  obtain ⟨m, -, -, hm⟩ :=
    Equiv.Perm.SameCycle.exists_pow_eq (permHom (n + 1) w.toBraid)⁻¹ hinv_sc
  suffices hreach : ∀ (m : ℕ) (x : {h : Fin (4 * w.length) // w.closure.orientation h = true}),
      ∃ z, w.closure.componentPermOutgoing.SameCycle x z ∧
        bottomStrand w z = ((permHom (n + 1) w.toBraid)⁻¹ ^ m) (bottomStrand w x) by
    obtain ⟨z, hxz, hz⟩ := hreach m x
    exact hxz.trans (hsame z y (hz.trans hm))
  intro m
  induction m with
  | zero =>
    intro x0
    exact ⟨x0, Equiv.Perm.SameCycle.refl _ _, rfl⟩
  | succ m ih =>
    intro x0
    obtain ⟨z, hxz, hz⟩ := ih x0
    obtain ⟨z', hzz', hz'⟩ := hinv_step z
    refine ⟨z', hxz.trans hzz', ?_⟩
    rw [hz', hz, pow_succ', Equiv.Perm.mul_apply]

private theorem overComponent_ne_underComponent_closure_iff {n : ℕ} (w : BraidWord (n + 1))
    (j : Fin w.length) :
    w.closure.overComponent j ≠ w.closure.underComponent j ↔
      ¬ (permHom (n + 1) w.toBraid).SameCycle
        (prefixPerm w j.1 (strand w[j.1].1))
        (prefixPerm w j.1 (strandSucc w[j.1].1)) := by
  have ho1 : w.closure.orientation (crossingSlotEquiv w.length (j, 1)) = true := by
    rw [BraidWord.orientation_closure]; decide
  have ho2 : w.closure.orientation (crossingSlotEquiv w.length (j, 2)) = true := by
    rw [BraidWord.orientation_closure]; decide
  let x₁ : {h : Fin (4 * w.length) // w.closure.orientation h = true} :=
    ⟨crossingSlotEquiv w.length (j, 1), ho1⟩
  let x₂ : {h : Fin (4 * w.length) // w.closure.orientation h = true} :=
    ⟨crossingSlotEquiv w.length (j, 2), ho2⟩
  have hc1 : w.closure.componentOfHalfEdge (w.closure.crossing j 1) =
      w.closure.componentOfOutgoing x₁ := by
    rw [BraidWord.crossing_closure]
    exact w.closure.componentOfHalfEdge_of_orientation_true ho1
  have hc2 : w.closure.componentOfHalfEdge (w.closure.crossing j 2) =
      w.closure.componentOfOutgoing x₂ := by
    rw [BraidWord.crossing_closure]
    exact w.closure.componentOfHalfEdge_of_orientation_true ho2
  have hc0 : w.closure.componentOfHalfEdge (w.closure.crossing j 0) =
      w.closure.componentOfOutgoing x₂ := by
    rw [← hc2, BraidWord.crossing_closure, BraidWord.crossing_closure]
    have hop : (2 : Fin 4) = oppositeCrossingSlot 0 := by
      rw [oppositeCrossingSlot_apply]; decide
    rw [hop, ← Equiv.Perm.one_apply (crossingSlotEquiv w.length (j, 0)),
      ← Equiv.Perm.one_apply (crossingSlotEquiv w.length (j, oppositeCrossingSlot 0)),
      ← w.halfEdge_closure]
    exact (w.closure.componentOfHalfEdge_crossing_oppositeCrossingSlot j 0).symm
  have hcomp_iff : (w.closure.overComponent j ≠ w.closure.underComponent j) ↔
      w.closure.componentOfOutgoing x₁ ≠ w.closure.componentOfOutgoing x₂ := by
    rw [w.closure.overComponent_eq_crossing, w.closure.underComponent_eq_crossing]
    cases w.closure.overPair j
    · simp only [Bool.false_eq_true, ↓reduceIte, hc0, hc1]; exact ne_comm
    · simp only [↓reduceIte, hc1, hc0]
  have hbot1 : bottomStrand w x₁ = prefixPerm w j.1 (strand w[j.1].1) := by
    obtain ⟨hc, hs⟩ := outCrossing_eq_of_symm w (h := x₁)
      ((crossingSlotEquiv w.length).symm_apply_apply (j, 1))
    rw [bottomStrand, hc, hs, ite_eq_left rfl, prefixPerm_succ w j.isLt, Equiv.Perm.mul_apply,
      transposition_apply_strandSucc]
  have hbot2 : bottomStrand w x₂ = prefixPerm w j.1 (strandSucc w[j.1].1) := by
    obtain ⟨hc, hs⟩ := outCrossing_eq_of_symm w (h := x₂)
      ((crossingSlotEquiv w.length).symm_apply_apply (j, 2))
    rw [bottomStrand, hc, hs, ite_eq_right (by decide), prefixPerm_succ w j.isLt,
      Equiv.Perm.mul_apply, transposition_apply_strand]
  rw [hcomp_iff, ne_eq, w.closure.componentOfOutgoing_eq_iff, ← hbot1, ← hbot2]
  exact not_congr ⟨sameCycle_bottomStrand_of_sameCycle w, sameCycle_of_sameCycle_bottomStrand w⟩

/-- Permutation-level doubled linking number of a braid word `w : BraidWord (n + 1)`. -/
noncomputable def braidDoubledLinking {n : ℕ} (w : BraidWord (n + 1)) : ℤ :=
  ∑ j : Fin w.length,
    if ¬ (permHom (n + 1) w.toBraid).SameCycle
        (prefixPerm w j.1 (strand w[j.1].1))
        (prefixPerm w j.1 (strandSucc w[j.1].1))
    then (w[j.1].2 : ℤ) else 0

/-- `w.closure.doubledTotalLinkingNumber` coincides with `braidDoubledLinking w`. -/
theorem doubledTotalLinkingNumber_closure_eq_braidDoubledLinking {n : ℕ}
    (w : BraidWord (n + 1)) :
    w.closure.doubledTotalLinkingNumber = braidDoubledLinking w := by
  rw [OrientedPDCode.doubledTotalLinkingNumber_def, braidDoubledLinking]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [w.crossingSign_closure j]
  by_cases h : w.closure.overComponent j ≠ w.closure.underComponent j
  · rw [ite_eq_left h, ite_eq_left ((overComponent_ne_underComponent_closure_iff w j).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (overComponent_ne_underComponent_closure_iff w j).mpr h)]

private noncomputable def minCycleRep {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (x : Fin (m + 1)) : ℕ :=
  ((Finset.univ.filter fun y ↦ σ.SameCycle x y).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Equiv.Perm.SameCycle.refl σ x⟩⟩).1

private theorem minCycleRep_eq_iff {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (x y : Fin (m + 1)) :
    minCycleRep σ x = minCycleRep σ y ↔ σ.SameCycle x y := by
  have hfilt : σ.SameCycle x y →
      Finset.univ.filter (fun z ↦ σ.SameCycle x z) =
        Finset.univ.filter (fun z ↦ σ.SameCycle y z) := by
    intro hxy
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxz ↦ hxy.symm.trans hxz, fun hyz ↦ hxy.trans hyz⟩
  constructor
  · intro heq
    have hmx := Finset.min'_mem (Finset.univ.filter fun z ↦ σ.SameCycle x z)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Equiv.Perm.SameCycle.refl σ x⟩⟩
    have hmy := Finset.min'_mem (Finset.univ.filter fun z ↦ σ.SameCycle y z)
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, Equiv.Perm.SameCycle.refl σ y⟩⟩
    have hm_eq : (Finset.univ.filter fun z ↦ σ.SameCycle x z).min' _ =
        (Finset.univ.filter fun z ↦ σ.SameCycle y z).min' _ := Fin.ext heq
    have h1 : σ.SameCycle x ((Finset.univ.filter fun z ↦ σ.SameCycle x z).min' _) :=
      (Finset.mem_filter.mp hmx).2
    have h2 : σ.SameCycle y ((Finset.univ.filter fun z ↦ σ.SameCycle y z).min' _) :=
      (Finset.mem_filter.mp hmy).2
    rw [hm_eq] at h1
    exact h1.trans h2.symm
  · intro hxy
    dsimp only [minCycleRep]
    congr 1
    simp_rw [hfilt hxy]

private theorem minCycleRep_apply {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)) :
    minCycleRep σ (σ x) = minCycleRep σ x :=
  (minCycleRep_eq_iff σ (σ x) x).mpr
    (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ x))

/-- `w.closure.doubledTotalLinkingNumber` is always even. -/
theorem even_doubledTotalLinkingNumber_closure {n : ℕ} (w : BraidWord (n + 1)) :
    Even w.closure.doubledTotalLinkingNumber := by
  rw [doubledTotalLinkingNumber_closure_eq_braidDoubledLinking, braidDoubledLinking]
  let P := permHom (n + 1) w.toBraid
  let c : Fin (n + 1) → ℕ := minCycleRep P
  let crossCount (σ : Equiv.Perm (Fin (n + 1))) : ℕ :=
    (Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) ↦
      q.1 < q.2 ∧ c (σ q.1) > c (σ q.2)).card
  have hP_count : crossCount P = crossCount 1 := by
    let F1 := Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) ↦
      q.1 < q.2 ∧ c q.1 > c q.2
    let FP := Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) ↦
      q.1 < q.2 ∧ c (P q.1) > c (P q.2)
    have hcP : ∀ x, c (P x) = c x := minCycleRep_apply P
    have heq : FP = F1 := by
      ext q
      simp [FP, F1, hcP]
    exact congrArg Finset.card heq
  have hstep : ∀ t : ℕ, (ht : t < w.length) →
      ((crossCount (prefixPerm w (t + 1)) : ℤ) - (crossCount (prefixPerm w t) : ℤ)) ≡
        (if ¬ P.SameCycle (prefixPerm w t (strand w[t].1))
            (prefixPerm w t (strandSucc w[t].1))
          then (w[t].2 : ℤ) else 0) [ZMOD 2] := by
    intro t ht
    set σ := prefixPerm w t
    set a := strand w[t].1
    set b := strandSucc w[t].1
    have ha : a.1 = w[t].1.1 := val_strand w[t].1
    have hb : b.1 = a.1 + 1 := by simp [a, b, val_strand, val_strandSucc]
    have hab : a < b := by simp [Fin.lt_def, hb]
    let s : Equiv.Perm (Fin (n + 1)) := Equiv.swap a b
    have hsucc : prefixPerm w (t + 1) = σ * s := by
      rw [prefixPerm_succ w ht, transposition_eq_swap]
    have hss : ∀ x, s (s x) = x := Equiv.swap_apply_self a b
    have hs_pres : ∀ {p q : Fin (n + 1)}, p < q → (p, q) ≠ (a, b) →
        s p < s q ∧ (s p, s q) ≠ (a, b) := by
      intro p q hpq hne
      have hne' : p ≠ a ∨ q ≠ b := not_and_or.mp fun h ↦ hne (Prod.ext h.1 h.2)
      refine ⟨?_, fun heq ↦ ?_⟩
      · dsimp only [s]; rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
        split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
      · have h1 : p = b := by rw [← hss p, (Prod.mk.inj heq).1]; simp [s]
        have h2 : q = a := by rw [← hss q, (Prod.mk.inj heq).2]; simp [s]
        exact not_lt.mpr hab.le (h1 ▸ h2 ▸ hpq)
    let S_off : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) ↦ q.1 < q.2 ∧ q ≠ (a, b)
    have h_off : (S_off.filter fun q ↦ c ((σ * s) q.1) > c ((σ * s) q.2)).card =
        (S_off.filter fun q ↦ c (σ q.1) > c (σ q.2)).card := by
      refine Finset.card_bij (fun q _ ↦ (s q.1, s q.2))
        (fun ⟨p, q⟩ hq ↦ ?_)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (s.injective (Prod.mk.inj h).1)
          (s.injective (Prod.mk.inj h).2))
        (fun ⟨p, q⟩ hq ↦ ?_)
      · simp only [S_off, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨⟨(hs_pres hq.1.1 hq.1.2).1, (hs_pres hq.1.1 hq.1.2).2⟩, hq.2⟩
      · simp only [S_off, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(s p, s q), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_pres hq.1.1 hq.1.2⟩, ?_⟩,
          Prod.ext (hss p) (hss q)⟩
        dsimp only
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hss p, hss q]
        exact hq.2
    have hsplit (τ : Equiv.Perm (Fin (n + 1))) :
        crossCount τ = (S_off.filter fun q ↦ c (τ q.1) > c (τ q.2)).card +
          if c (τ a) > c (τ b) then 1 else 0 := by
      let F : Finset (Fin (n + 1) × Fin (n + 1)) :=
        Finset.univ.filter fun q ↦ q.1 < q.2 ∧ c (τ q.1) > c (τ q.2)
      have herase : F.erase (a, b) = S_off.filter fun q ↦ c (τ q.1) > c (τ q.2) := by
        ext ⟨p, q⟩
        simp only [F, S_off, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← herase]
      by_cases hgt : c (τ a) > c (τ b)
      · rw [ite_eq_left hgt, Finset.card_erase_add_one (by simp [F, hab, hgt])]
      · rw [ite_eq_right hgt, add_zero, Finset.erase_eq_of_notMem (by simp [F, hgt])]
    have hsa : (σ * s) a = σ b := by simp [s]
    have hsb : (σ * s) b = σ a := by simp [s]
    have hdiff : (crossCount (prefixPerm w (t + 1)) : ℤ) - (crossCount (prefixPerm w t) : ℤ) =
        (if c (σ b) > c (σ a) then (1 : ℤ) else 0) -
          (if c (σ a) > c (σ b) then (1 : ℤ) else 0) := by
      rw [hsucc, hsplit (σ * s), hsplit σ, hsa, hsb, h_off]
      push_cast; ring
    rw [hdiff]
    by_cases hsc : P.SameCycle (σ a) (σ b)
    · have hceq : c (σ a) = c (σ b) := (minCycleRep_eq_iff P (σ a) (σ b)).mpr hsc
      rw [ite_eq_right (not_not.mpr hsc), hceq, ite_eq_right (lt_irrefl _), sub_self]
    · have hcne : c (σ a) ≠ c (σ b) := mt (minCycleRep_eq_iff P (σ a) (σ b)).mp hsc
      rw [ite_eq_left hsc]
      rcases Int.units_eq_one_or w[t].2 with hu | hu <;> rw [hu] <;>
        rcases lt_trichotomy (c (σ a)) (c (σ b)) with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le, Int.ModEq]
      · exact absurd heq hcne
      · simp [hgt, not_lt.mpr hgt.le, Int.ModEq]
      · simp [hlt, not_lt.mpr hlt.le, Int.ModEq]
      · exact absurd heq hcne
      · simp [hgt, not_lt.mpr hgt.le, Int.ModEq]
  have hsum_mod : (∑ t ∈ Finset.range w.length,
        ((crossCount (prefixPerm w (t + 1)) : ℤ) - (crossCount (prefixPerm w t) : ℤ))) ≡
      (∑ j : Fin w.length,
        if ¬ P.SameCycle (prefixPerm w j.1 (strand w[j.1].1))
            (prefixPerm w j.1 (strandSucc w[j.1].1))
          then (w[j.1].2 : ℤ) else 0) [ZMOD 2] := by
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦
      (crossCount (prefixPerm w (t + 1)) : ℤ) - (crossCount (prefixPerm w t) : ℤ))]
    change Int.ModEq 2 (∑ j : Fin w.length, _) (∑ j : Fin w.length, _)
    clear hP_count
    have hcongr : ∀ s : Finset (Fin w.length),
        Int.ModEq 2
          (∑ j ∈ s, ((crossCount (prefixPerm w (j.1 + 1)) : ℤ) -
            (crossCount (prefixPerm w j.1) : ℤ)))
          (∑ j ∈ s, if ¬ P.SameCycle (prefixPerm w j.1 (strand w[j.1].1))
              (prefixPerm w j.1 (strandSucc w[j.1].1))
            then (w[j.1].2 : ℤ) else 0) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [Int.ModEq]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (hstep a.1 a.isLt).add ih
    exact hcongr Finset.univ
  have htele : (∑ t ∈ Finset.range w.length,
        ((crossCount (prefixPerm w (t + 1)) : ℤ) - (crossCount (prefixPerm w t) : ℤ))) = 0 := by
    rw [Finset.sum_range_sub (fun t ↦ (crossCount (prefixPerm w t) : ℤ)),
      prefixPerm_length, prefixPerm_zero, hP_count, sub_self]
  rw [htele] at hsum_mod
  exact Int.even_iff.mpr hsum_mod.symm

/-- For a braid word whose closure permutation acts transitively as a single cycle on all
strands, the closure has zero doubled total linking number. -/
theorem doubledTotalLinkingNumber_closure_eq_zero_of_sameCycle {n : ℕ} (w : BraidWord (n + 1))
    (h : ∀ p q : Fin (n + 1), (permHom (n + 1) w.toBraid).SameCycle p q) :
    w.closure.doubledTotalLinkingNumber = 0 := by
  rw [doubledTotalLinkingNumber_closure_eq_braidDoubledLinking, braidDoubledLinking]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (not_not.mpr (h _ _))

/-- Switching the bottom crossing `(i, 1)` to `(i, -1)` changes `doubledTotalLinkingNumber`
of the braid closure by `2` when the two strands lie in the same cycle of `w.toBraid`, and by `0`
otherwise. -/
theorem doubledTotalLinkingNumber_closure_cons_sub {n : ℕ} (w : BraidWord (n + 1))
    (i : Fin n) :
    (BraidWord.closure (n := n + 1) ((i, (1 : ℤˣ)) :: w)).doubledTotalLinkingNumber -
        (BraidWord.closure (n := n + 1) ((i, (-1 : ℤˣ)) :: w)).doubledTotalLinkingNumber =
      if (permHom (n + 1) w.toBraid).SameCycle (strand (n := n + 1) i)
          (strandSucc (n := n + 1) i)
      then 2 else 0 := by
  have hperm_cons (ε : ℤˣ) (u : BraidWord (n + 1)) :
      permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, ε) :: u)) =
        transposition (n := n + 1) i * permHom (n + 1) u.toBraid := by
    rw [BraidWord.toBraid_cons (n := n + 1), map_mul, map_zpow, permHom_sigma]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [transposition_eq_swap]
  have hperm_pos := hperm_cons 1 w
  have hperm_neg : permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, (-1 : ℤˣ)) :: w)) =
      permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, (1 : ℤˣ)) :: w)) :=
    (hperm_cons (-1) w).trans (hperm_cons 1 w).symm
  have hpref_eq (k : ℕ) :
      prefixPerm (n := n) ((i, (-1 : ℤˣ)) :: w) (k + 1) =
        prefixPerm (n := n) ((i, (1 : ℤˣ)) :: w) (k + 1) := by
    rw [prefixPerm, prefixPerm, List.take_succ_cons, List.take_succ_cons]
    exact (hperm_cons (-1) (w.take k)).trans (hperm_cons 1 (w.take k)).symm
  have hsplit (ε : ℤˣ) :
      braidDoubledLinking (n := n) ((i, ε) :: w) =
        (if ¬ (permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, ε) :: w))).SameCycle
            (strand (n := n + 1) i) (strandSucc (n := n + 1) i)
          then (ε : ℤ) else 0) +
        ∑ k : Fin w.length,
          if ¬ (permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, ε) :: w))).SameCycle
              (prefixPerm (n := n) ((i, ε) :: w) (k.1 + 1) (strand w[k.1].1))
              (prefixPerm (n := n) ((i, ε) :: w) (k.1 + 1) (strandSucc w[k.1].1))
          then (w[k.1].2 : ℤ) else 0 := by
    rw [braidDoubledLinking]
    have hsum : (∑ j : Fin ((i, ε) :: w).length,
        if ¬ (permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, ε) :: w))).SameCycle
            (prefixPerm ((i, ε) :: w) j.1 (strand ((i, ε) :: w)[j.1].1))
            (prefixPerm ((i, ε) :: w) j.1 (strandSucc ((i, ε) :: w)[j.1].1))
        then (((i, ε) :: w)[j.1].2 : ℤ) else 0) =
      (∑ j : Fin (w.length + 1),
        if ¬ (permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, ε) :: w))).SameCycle
            (prefixPerm ((i, ε) :: w) j.1 (strand ((i, ε) :: w)[j.1].1))
            (prefixPerm ((i, ε) :: w) j.1 (strandSucc ((i, ε) :: w)[j.1].1))
        then (((i, ε) :: w)[j.1].2 : ℤ) else 0) := rfl
    rw [hsum, Fin.sum_univ_succ]
    congr 1
    simp only [Fin.val_zero, prefixPerm_zero, Equiv.Perm.one_apply, List.getElem_cons_zero]
  have htail :
      (∑ k : Fin w.length,
        if ¬ (permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, (-1 : ℤˣ)) :: w))).SameCycle
            (prefixPerm (n := n) ((i, (-1 : ℤˣ)) :: w) (k.1 + 1) (strand w[k.1].1))
            (prefixPerm (n := n) ((i, (-1 : ℤˣ)) :: w) (k.1 + 1) (strandSucc w[k.1].1))
        then (w[k.1].2 : ℤ) else 0) =
      ∑ k : Fin w.length,
        if ¬ (permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, (1 : ℤˣ)) :: w))).SameCycle
            (prefixPerm (n := n) ((i, (1 : ℤˣ)) :: w) (k.1 + 1) (strand w[k.1].1))
            (prefixPerm (n := n) ((i, (1 : ℤˣ)) :: w) (k.1 + 1) (strandSucc w[k.1].1))
        then (w[k.1].2 : ℤ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hperm_neg, hpref_eq k.1]
  have hiff : ¬ (permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, (1 : ℤˣ)) :: w))).SameCycle
        (strand (n := n + 1) i) (strandSucc (n := n + 1) i) ↔
      (permHom (n + 1) w.toBraid).SameCycle
        (strand (n := n + 1) i) (strandSucc (n := n + 1) i) := by
    rw [hperm_pos, transposition_eq_swap]
    constructor
    · intro hnot
      by_contra h
      exact hnot (TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        ((permHom (n + 1) w.toBraid).injective.mem_periodicPts _) h)
    · intro h
      exact TauCeti.not_sameCycle_swap_mul_of_ne_of_sameCycle
        (strand_ne_strandSucc (n := n + 1) i) h
  rw [doubledTotalLinkingNumber_closure_eq_braidDoubledLinking,
    doubledTotalLinkingNumber_closure_eq_braidDoubledLinking,
    hsplit 1, hsplit (-1), htail]
  have hhead_neg :
      (¬ (permHom (n + 1) (BraidWord.toBraid (n := n + 1) ((i, (-1 : ℤˣ)) :: w))).SameCycle
        (strand (n := n + 1) i) (strandSucc (n := n + 1) i)) ↔
      (permHom (n + 1) w.toBraid).SameCycle
        (strand (n := n + 1) i) (strandSucc (n := n + 1) i) := by
    rw [hperm_neg]
    exact hiff
  rw [add_sub_add_right_eq_sub]
  by_cases hsc : (permHom (n + 1) w.toBraid).SameCycle
      (strand (n := n + 1) i) (strandSucc (n := n + 1) i)
  · rw [ite_eq_left (hiff.mpr hsc), ite_eq_left (hhead_neg.mpr hsc), ite_eq_left hsc]
    simp only [Units.val_one, Units.val_neg]
    norm_num
  · rw [ite_eq_right (mt hiff.mp hsc), ite_eq_right (mt hhead_neg.mp hsc), ite_eq_right hsc,
      sub_self]

/-- Doubled total linking number of a `2`-strand pure braid word formed by `2 * k` identical
crossings of sign `ε`. -/
theorem doubledTotalLinkingNumber_closure_replicate {k : ℕ} (ε : ℤˣ)
    (hperm : permHom 2 (BraidWord.toBraid (n := 2) (List.replicate (2 * k) ((0 : Fin 1), ε))) =
      1) :
    (BraidWord.closure (n := 2)
        (List.replicate (2 * k) ((0 : Fin 1), ε))).doubledTotalLinkingNumber =
      (2 * k : ℤ) * (ε : ℤ) := by
  let w : BraidWord 2 := List.replicate (2 * k) ((0 : Fin 1), ε)
  rw [doubledTotalLinkingNumber_closure_eq_braidDoubledLinking, braidDoubledLinking]
  have hterm (j : Fin w.length) :
      (if ¬ (permHom 2 w.toBraid).SameCycle
          (prefixPerm w j.1 (strand w[j.1].1))
          (prefixPerm w j.1 (strandSucc w[j.1].1))
        then (w[j.1].2 : ℤ) else 0) = (ε : ℤ) := by
    rw [hperm, ite_eq_left (fun h ↦
      ((prefixPerm w j.1).injective.ne (strand_ne_strandSucc _)) (Equiv.Perm.sameCycle_one.mp h))]
    exact congrArg (fun p : Fin 1 × ℤˣ ↦ (p.2 : ℤ)) (List.getElem_replicate j.isLt)
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, show w.length = 2 * k from List.length_replicate, nsmul_eq_mul]
  push_cast; rfl

end LinkingNumber

end KnotTheory.Vassiliev
