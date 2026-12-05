/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.GaussCode.Interlace
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Parity
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Signed Dowker–Thistlethwaite Codes, Alternating Sign Reconstruction, and Read–Rosenstiehl Criteria

This module develops the signed Dowker–Thistlethwaite code carrier `SignedDowkerCode n`, its
bridges to `TauCeti.BasedOrientedGaussCode`, structural operations (`mirror`, `connectedSum`,
`basepointShift`, `reverse`), alternating sign reconstruction, and the Read–Rosenstiehl bipartite
and `ZMod 2` interlacing realizability criteria under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BKLDowkerPolyak.SignedDowkerCode`: signed Dowker–Thistlethwaite code with
  `perm : Equiv.Perm (Fin n)` and `sign : Fin n → ℤˣ`, plus `signedEvenValue`,
  `ofEvenGaussCode`, `toGaussCode`, `mirror`, `connectedSum`, `basepointShift`, and `reverse`.
* `PaperLib.KnotTheory.BKLDowkerPolyak.SignedDowkerCode.ChordsInterlace`,
  `PaperLib.KnotTheory.BKLDowkerPolyak.SignedDowkerCode.interlaceGraph`,
  `PaperLib.KnotTheory.BKLDowkerPolyak.evenCommonEdgeGraph`, and
  `PaperLib.KnotTheory.BKLDowkerPolyak.RosenstiehlCriterion`.

## Main results

* `PaperLib.KnotTheory.BKLDowkerPolyak.dowkerSequence_oddEvenParity_invariance`: parity
  characterization of even Gauss codes, invariance under basepoint rotation, reversal, mirroring,
  and relabeling, and connected-sum parity/symmetry compatibility.
* `PaperLib.KnotTheory.BKLDowkerPolyak.dowkerAlternating_signReconstruction_mirror`: constant-sign
  property of alternating Dowker codes and reconstruction of `over` and `SignedDowkerCode` up to
  mirror.
* `PaperLib.KnotTheory.BKLDowkerPolyak.dowkerChordInterlace_bipartiteDoubleOccurrence`: chord
  interlacing, bipartite odd–even endpoint matchings, Read–Rosenstiehl criteria, and explicit
  separation on `trefoilDowkerCode`, `figureEightDowkerCode`, and `nonPlanarFiveDowkerCode`.

## References

* C. H. Dowker and M. B. Thistlethwaite, *Classification of knot projections*, Topology Appl. 16
  (1983), 19–31.
* P. Rosenstiehl, *Solution algébrique du problème de Gauss sur la permutation des points
  d'intersection d'une ou plusieurs courbes fermées du plan*, C. R. Acad. Sci. Paris 283 (1976),
  551–553.
* R. C. Read and P. Rosenstiehl, *On the Gauss crossing problem*, Combinatorics (Keszthely, 1976),
  Colloq. Math. Soc. János Bolyai 18, North-Holland (1978), 843–876.
* H. de Fraysseix and P. Ossona de Mendez, *On a characterization of Gauss codes*, Discrete Math.
  202 (1999), 269–277.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer (1997), Chapter 1.
-/

public section

namespace PaperLib.KnotTheory.BKLDowkerPolyak

open TauCeti

/-! ### 1. Signed Dowker–Thistlethwaite Codes, Bridges, and Structural Operations -/

/-- A signed Dowker–Thistlethwaite code on `n` crossings, encoding a bijection from odd 1-indexed
visits `{1, 3, …, 2n - 1}` (0-indexed `2 * k`) to signed even 1-indexed visits `{±2, ±4, …, ±2n}`
via `perm k : Fin n` (0-indexed visit `2 * (perm k) + 1`) and `sign k : ℤˣ` (`1` when over at
visit `2 * k` / under at `2 * (perm k) + 1`, and `-1` otherwise). -/
structure SignedDowkerCode (n : ℕ) where
  /-- Permutation matching odd 1-indexed visit `2 * k + 1` to even label `2 * (perm k) + 2`. -/
  perm : Equiv.Perm (Fin n)
  /-- Over/under DT sign `±1` at the `k`-th odd 1-indexed visit (`2 * k`). -/
  sign : Fin n → ℤˣ

namespace SignedDowkerCode

variable {n m p : ℕ}

/-- Two signed Dowker–Thistlethwaite codes are equal iff their permutations and signs agree. -/
@[ext] theorem ext {dt₁ dt₂ : SignedDowkerCode n} (hperm : dt₁.perm = dt₂.perm)
    (hsign : dt₁.sign = dt₂.sign) : dt₁ = dt₂ := by
  cases dt₁; cases dt₂; cases hperm; cases hsign; rfl

/-- Projection of `SignedDowkerCode.mk` onto `perm`. -/
theorem perm_mk (perm : Equiv.Perm (Fin n)) (sign : Fin n → ℤˣ) :
    (SignedDowkerCode.mk perm sign).perm = perm := by rfl

/-- Projection of `SignedDowkerCode.mk` onto `sign`. -/
theorem sign_mk (perm : Equiv.Perm (Fin n)) (sign : Fin n → ℤˣ) :
    (SignedDowkerCode.mk perm sign).sign = sign := by rfl

instance instDecidableEq : DecidableEq (SignedDowkerCode n) := fun dt₁ dt₂ ↦
  decidable_of_iff (dt₁.perm = dt₂.perm ∧ dt₁.sign = dt₂.sign)
    ⟨fun ⟨hp, hs⟩ ↦ ext hp hs, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Equivalence between `SignedDowkerCode n` and `Equiv.Perm (Fin n) × (Fin n → ℤˣ)`. -/
def equivProd (n : ℕ) : SignedDowkerCode n ≃ Equiv.Perm (Fin n) × (Fin n → ℤˣ) where
  toFun dt := (dt.perm, dt.sign); invFun x := ⟨x.1, x.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Forward evaluation of `equivProd`. -/
@[simp] theorem equivProd_apply (dt : SignedDowkerCode n) :
    equivProd n dt = (dt.perm, dt.sign) := by rfl

/-- Inverse evaluation of `equivProd`. -/
@[simp] theorem equivProd_symm_apply (x : Equiv.Perm (Fin n) × (Fin n → ℤˣ)) :
    (equivProd n).symm x = ⟨x.1, x.2⟩ := by rfl

instance instFintype : Fintype (SignedDowkerCode n) := Fintype.ofEquiv _ (equivProd n).symm

/-- Exact enumeration of signed Dowker–Thistlethwaite codes on `n` crossings: `n! * 2 ^ n`. -/
theorem card_signedDowkerCode (n : ℕ) :
    Fintype.card (SignedDowkerCode n) = n.factorial * 2 ^ n := by
  have hunits : Fintype.card ℤˣ = 2 := by decide
  rw [Fintype.card_congr (equivProd n), Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, hunits]

/-- The unique crossing-free signed Dowker–Thistlethwaite code. -/
def empty : SignedDowkerCode 0 where perm := 1; sign := Fin.elim0

/-- Permutation of `SignedDowkerCode.empty`. -/
@[simp] theorem perm_empty : (empty : SignedDowkerCode 0).perm = 1 := by rfl

/-- Sign function of `SignedDowkerCode.empty`. -/
@[simp] theorem sign_empty : (empty : SignedDowkerCode 0).sign = Fin.elim0 := by rfl

/-- Every `0`-crossing signed Dowker–Thistlethwaite code equals `SignedDowkerCode.empty`. -/
theorem eq_empty (dt : SignedDowkerCode 0) : dt = empty := by ext x <;> exact x.elim0

/-- The unsigned 1-indexed even label `2 * (dt.perm k).val + 2` paired with `2 * k + 1`. -/
def unsignedEvenValue (dt : SignedDowkerCode n) (k : Fin n) : ℕ := 2 * (dt.perm k).val + 2

/-- Evaluation of `unsignedEvenValue`. -/
theorem unsignedEvenValue_apply (dt : SignedDowkerCode n) (k : Fin n) :
    dt.unsignedEvenValue k = 2 * (dt.perm k).val + 2 := by rfl

/-- The unsigned even-label map is a bijection onto `{2, 4, …, 2 * n}`. -/
theorem unsignedEvenValue_bijOn (dt : SignedDowkerCode n) :
    Set.BijOn dt.unsignedEvenValue Set.univ {m : ℕ | 2 ≤ m ∧ m ≤ 2 * n ∧ Even m} := by
  refine ⟨fun k _ ↦ ?_, fun k₁ _ k₂ _ h ↦ ?_, ?_⟩
  · have hk := (dt.perm k).isLt
    simp only [Set.mem_ofPred_eq, unsignedEvenValue_apply]
    exact ⟨by omega, by omega, ⟨(dt.perm k).val + 1, by omega⟩⟩
  · simp only [unsignedEvenValue_apply] at h; exact dt.perm.injective (Fin.ext (by omega))
  · rintro m ⟨hm2, hmn, ⟨r, rfl⟩⟩
    refine ⟨dt.perm.symm ⟨r - 1, by omega⟩, Set.mem_univ _, ?_⟩
    simp only [unsignedEvenValue_apply, Equiv.apply_symm_apply]; omega

/-- The signed 1-indexed even Dowker–Thistlethwaite integer attached to the `k`-th odd label. -/
def signedEvenValue (dt : SignedDowkerCode n) (k : Fin n) : ℤ :=
  (dt.sign k : ℤ) * (2 * (dt.perm k).val + 2)

/-- Evaluation of `signedEvenValue`. -/
theorem signedEvenValue_apply (dt : SignedDowkerCode n) (k : Fin n) :
    dt.signedEvenValue k = (dt.sign k : ℤ) * (2 * (dt.perm k).val + 2) := by rfl

/-- The natural-number absolute value of `dt.signedEvenValue k` is `2 * (dt.perm k).val + 2`. -/
theorem signedEvenValue_natAbs (dt : SignedDowkerCode n) (k : Fin n) :
    (dt.signedEvenValue k).natAbs = 2 * (dt.perm k).val + 2 := by
  rw [signedEvenValue_apply, Int.natAbs_mul]
  have hu : (dt.sign k : ℤ).natAbs = 1 := by
    rcases Int.units_eq_one_or (dt.sign k) with h | h <;> simp [h]
  rw [hu, one_mul]; omega

/-- The integer absolute value of `dt.signedEvenValue k` is `2 * (dt.perm k).val + 2`. -/
theorem abs_signedEvenValue (dt : SignedDowkerCode n) (k : Fin n) :
    |dt.signedEvenValue k| = 2 * ((dt.perm k).val : ℤ) + 2 := by
  rw [signedEvenValue_apply, abs_mul]
  have hu : |(dt.sign k : ℤ)| = 1 := by
    rcases Int.units_eq_one_or (dt.sign k) with h | h <;> simp [h]
  rw [hu, one_mul, abs_of_nonneg (by positivity)]

/-- Every signed Dowker even value is nonzero and even, and lies in `{±2, ±4, …, ±2n}`. -/
theorem signedEvenValue_mem_evenRange (dt : SignedDowkerCode n) (k : Fin n) :
    dt.signedEvenValue k ≠ 0 ∧ Even (dt.signedEvenValue k) ∧
      dt.signedEvenValue k ∈
        {z : ℤ | ∃ m : Fin n, z = (2 * m.val + 2 : ℤ) ∨ z = -(2 * m.val + 2 : ℤ)} := by
  refine ⟨fun h ↦ ?_, ⟨(dt.sign k : ℤ) * ((dt.perm k).val + 1), ?_⟩, ⟨dt.perm k, ?_⟩⟩
  · have h' := congrArg Int.natAbs h; rw [signedEvenValue_natAbs, Int.natAbs_zero] at h'; omega
  · simp [signedEvenValue_apply]; ring
  · rcases Int.units_eq_one_or (dt.sign k) with h | h <;> simp [signedEvenValue_apply, h]

/-- Every even integer `2 * m + 2` (`m : Fin n`) occurs as `|dt.signedEvenValue k|`. -/
theorem exists_signedEvenValue_abs_eq (dt : SignedDowkerCode n) (m : Fin n) :
    ∃ k : Fin n, |dt.signedEvenValue k| = 2 * (m.val : ℤ) + 2 :=
  ⟨dt.perm.symm m, by rw [abs_signedEvenValue, Equiv.apply_symm_apply]⟩

/-- The signed Dowker even-value map `k ↦ dt.signedEvenValue k` is injective. -/
theorem signedEvenValue_injective (dt : SignedDowkerCode n) :
    Function.Injective dt.signedEvenValue := by
  intro k₁ k₂ h
  have hnat := congrArg Int.natAbs h
  simp only [signedEvenValue_natAbs] at hnat
  exact dt.perm.injective (Fin.ext (by omega))

/-- The over/under Boolean at even visit `2 * k` encoded by `dt.sign k` (`true` iff `1`). -/
def evenOver (dt : SignedDowkerCode n) (k : Fin n) : Bool := decide (dt.sign k = 1)

/-- Evaluation of `SignedDowkerCode.evenOver`. -/
theorem evenOver_apply (dt : SignedDowkerCode n) (k : Fin n) :
    dt.evenOver k = decide (dt.sign k = 1) := by rfl

/-- Extract the canonical signed Dowker–Thistlethwaite code from an even based oriented Gauss
code `D`. -/
def ofEvenGaussCode {D : BasedOrientedGaussCode n} (hD : D.IsEven) : SignedDowkerCode n where
  perm := hD.dowkerPerm
  sign k := if D.evenOver k then 1 else -1

/-- Permutation component of `ofEvenGaussCode hD` is `hD.dowkerPerm`. -/
@[simp] theorem perm_ofEvenGaussCode {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    (ofEvenGaussCode hD).perm = hD.dowkerPerm := by rfl

/-- Sign component of `ofEvenGaussCode hD` at `k`. -/
@[simp] theorem sign_ofEvenGaussCode {D : BasedOrientedGaussCode n} (hD : D.IsEven) (k : Fin n) :
    (ofEvenGaussCode hD).sign k = if D.evenOver k then 1 else -1 := by rfl

/-- Recovering `evenOver` from `ofEvenGaussCode hD` yields `D.evenOver`. -/
theorem evenOver_ofEvenGaussCode {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    (ofEvenGaussCode hD).evenOver = D.evenOver := by
  funext k; rw [evenOver_apply, sign_ofEvenGaussCode]; cases D.evenOver k <;> simp

/-- Reconstruct a based oriented Gauss code from `dt : SignedDowkerCode n`, using the canonical
even-visit crossing numbering `Equiv.refl (Fin n)` and crossing writhe signs `ε`. -/
def toGaussCode (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) : BasedOrientedGaussCode n :=
  BasedOrientedGaussCode.ofDowkerData dt.perm (Equiv.refl (Fin n)) dt.evenOver ε

/-- Definitional expansion of `SignedDowkerCode.toGaussCode`. -/
theorem toGaussCode_eq_ofDowkerData (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) :
    dt.toGaussCode ε =
      BasedOrientedGaussCode.ofDowkerData dt.perm (Equiv.refl (Fin n)) dt.evenOver ε := by rfl

/-- Every Gauss code built from a signed Dowker–Thistlethwaite code is even. -/
@[simp] theorem isEven_toGaussCode (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) :
    (dt.toGaussCode ε).IsEven :=
  BasedOrientedGaussCode.isEven_ofDowkerData dt.perm (Equiv.refl (Fin n)) dt.evenOver ε

/-- Crossing label at even visit `2 * k` of `dt.toGaussCode ε`. -/
@[simp] theorem visit_toGaussCode_two_mul (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ)
    (k : Fin n) : (dt.toGaussCode ε).visit ⟨2 * k.val, by omega⟩ = k := by simp [toGaussCode]

/-- Crossing label at odd visit `2 * m + 1` of `dt.toGaussCode ε`. -/
@[simp] theorem visit_toGaussCode_two_mul_add_one (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ)
    (m : Fin n) : (dt.toGaussCode ε).visit ⟨2 * m.val + 1, by omega⟩ = dt.perm.symm m := by
  simp [toGaussCode]

/-- Over/under status at even visit `2 * k` of `dt.toGaussCode ε`. -/
@[simp] theorem over_toGaussCode_two_mul (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ)
    (k : Fin n) : (dt.toGaussCode ε).over ⟨2 * k.val, by omega⟩ = dt.evenOver k := by
  simp [toGaussCode]

/-- Over/under status at odd visit `2 * m + 1` of `dt.toGaussCode ε`. -/
@[simp] theorem over_toGaussCode_two_mul_add_one (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ)
    (m : Fin n) :
    (dt.toGaussCode ε).over ⟨2 * m.val + 1, by omega⟩ = !dt.evenOver (dt.perm.symm m) := by
  simp [toGaussCode]

/-- Crossing signs of `dt.toGaussCode ε`. -/
@[simp] theorem sign_toGaussCode (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) :
    (dt.toGaussCode ε).sign = ε :=
  BasedOrientedGaussCode.sign_ofDowkerData dt.perm (Equiv.refl (Fin n)) dt.evenOver ε

/-- Partner of even visit `2 * k` in `dt.toGaussCode ε`. -/
@[simp] theorem partner_toGaussCode_two_mul (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ)
    (k : Fin n) :
    (dt.toGaussCode ε).partner.val ⟨2 * k.val, by omega⟩ =
      ⟨2 * (dt.perm k).val + 1, by omega⟩ := by simp [toGaussCode]

/-- Partner of odd visit `2 * m + 1` in `dt.toGaussCode ε`. -/
@[simp] theorem partner_toGaussCode_two_mul_add_one (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ)
    (m : Fin n) :
    (dt.toGaussCode ε).partner.val ⟨2 * m.val + 1, by omega⟩ =
      ⟨2 * (dt.perm.symm m).val, by omega⟩ := by simp [toGaussCode]

/-- Round-trip identity: extracting the signed Dowker code of `dt.toGaussCode ε` recovers `dt`. -/
@[simp] theorem ofEvenGaussCode_toGaussCode (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) :
    ofEvenGaussCode (dt.isEven_toGaussCode ε) = dt := by
  ext k
  · simp [toGaussCode]
  · rcases Int.units_eq_one_or (dt.sign k) with h | h <;> simp [toGaussCode, evenOver_apply, h]

/-- Formula for `ofEvenGaussCode` applied to `BasedOrientedGaussCode.ofDowkerData`. -/
@[simp] theorem ofEvenGaussCode_ofDowkerData (σ lam : Equiv.Perm (Fin n)) (η : Fin n → Bool)
    (ε : Fin n → ℤˣ) :
    ofEvenGaussCode (BasedOrientedGaussCode.isEven_ofDowkerData σ lam η ε) =
      ⟨σ, fun k ↦ if η k then 1 else -1⟩ := by ext k <;> simp

/-- Round-trip identity: relabeling `(ofEvenGaussCode hD).toGaussCode (D.sign ∘ hD.evenVisitPerm)`
by `hD.evenVisitPerm` recovers `D` via `BasedOrientedGaussCode.ofDowkerData_dowkerPerm`. -/
theorem relabel_toGaussCode_ofEvenGaussCode {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    ((ofEvenGaussCode hD).toGaussCode (D.sign ∘ hD.evenVisitPerm)).relabel hD.evenVisitPerm =
      D := by
  refine BasedOrientedGaussCode.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) (funext fun c ↦ ?_)
  · by_cases hi : i.val % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, i = ⟨2 * k.val, by omega⟩ :=
        ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hk]; simp
    · obtain ⟨m, hm⟩ : ∃ m : Fin n, i = ⟨2 * m.val + 1, by omega⟩ :=
        ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hm]; simp [hD.visit_two_mul_add_one]
  · by_cases hi : i.val % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, i = ⟨2 * k.val, by omega⟩ :=
        ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hk]; simp [evenOver_ofEvenGaussCode, BasedOrientedGaussCode.evenOver_apply]
    · obtain ⟨m, hm⟩ : ∃ m : Fin n, i = ⟨2 * m.val + 1, by omega⟩ :=
        ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hm]
      simp [evenOver_ofEvenGaussCode, BasedOrientedGaussCode.evenOver_apply,
        hD.over_two_mul_add_one]
  · simp

/-- Two even Gauss codes with the same `dowkerPerm` have identical `partner` matchings. -/
theorem partner_eq_of_dowkerPerm_eq {D₁ D₂ : BasedOrientedGaussCode n} (h₁ : D₁.IsEven)
    (h₂ : D₂.IsEven) (hperm : h₁.dowkerPerm = h₂.dowkerPerm) :
    D₁.partner = D₂.partner := by
  apply PerfectMatching.ext; intro i
  by_cases hi : i.val % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k : Fin n, i = ⟨2 * k.val, by omega⟩ :=
      ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hk]
    exact Fin.ext ((h₁.val_partner_two_mul k).trans
      (by rw [hperm]; exact (h₂.val_partner_two_mul k).symm))
  · obtain ⟨m, hm⟩ : ∃ m : Fin n, i = ⟨2 * m.val + 1, by omega⟩ :=
      ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hm]
    exact Fin.ext ((h₁.val_partner_two_mul_add_one m).trans
      (by rw [hperm]; exact (h₂.val_partner_two_mul_add_one m).symm))

/-- Transport a signed Dowker–Thistlethwaite code along a crossing-count equality `n = m`. -/
def cast (h : n = m) (dt : SignedDowkerCode n) : SignedDowkerCode m where
  perm := (finCongr h).permCongr dt.perm
  sign := dt.sign ∘ (finCongr h).symm

/-- Evaluation of `perm` after `SignedDowkerCode.cast`. -/
@[simp] theorem perm_cast (h : n = m) (dt : SignedDowkerCode n) (k : Fin m) :
    (dt.cast h).perm k = finCongr h (dt.perm ((finCongr h).symm k)) := by rfl

/-- Evaluation of `sign` after `SignedDowkerCode.cast`. -/
@[simp] theorem sign_cast (h : n = m) (dt : SignedDowkerCode n) (k : Fin m) :
    (dt.cast h).sign k = dt.sign ((finCongr h).symm k) := by rfl

/-- Casting along `rfl` is the identity. -/
@[simp] theorem cast_rfl (dt : SignedDowkerCode n) : dt.cast rfl = dt := by ext k <;> simp

/-- Mirroring a signed Dowker–Thistlethwaite code negates all crossing over/under DT signs while
leaving `perm` unchanged. -/
def mirror (dt : SignedDowkerCode n) : SignedDowkerCode n where
  perm := dt.perm
  sign k := -dt.sign k

/-- Mirroring preserves `perm`. -/
@[simp] theorem perm_mirror (dt : SignedDowkerCode n) : dt.mirror.perm = dt.perm := by rfl

/-- Mirroring negates `sign`. -/
@[simp] theorem sign_mirror (dt : SignedDowkerCode n) (k : Fin n) :
    dt.mirror.sign k = -dt.sign k := by rfl

/-- Mirroring is an involution on `SignedDowkerCode n`. -/
@[simp] theorem mirror_mirror (dt : SignedDowkerCode n) : dt.mirror.mirror = dt := by ext k <;> simp

/-- Mirroring negates every `signedEvenValue`. -/
theorem signedEvenValue_mirror (dt : SignedDowkerCode n) (k : Fin n) :
    dt.mirror.signedEvenValue k = -dt.signedEvenValue k := by simp [signedEvenValue, neg_mul]

/-- Mirroring a signed Dowker code complements `evenOver`. -/
theorem evenOver_mirror (dt : SignedDowkerCode n) (k : Fin n) :
    dt.mirror.evenOver k = !dt.evenOver k := by
  rcases Int.units_eq_one_or (dt.sign k) with h | h <;> simp [evenOver, h]

/-- In `toGaussCode`, mirroring `dt` flips every over/under Boolean `!over i`. -/
theorem over_mirror_toGaussCode (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) (i : Fin (2 * n)) :
    (dt.mirror.toGaussCode ε).over i = !(dt.toGaussCode ε).over i := by
  by_cases hi : i.val % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k : Fin n, i = ⟨2 * k.val, by omega⟩ :=
      ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hk, over_toGaussCode_two_mul, over_toGaussCode_two_mul, evenOver_mirror]
  · obtain ⟨m, hm⟩ : ∃ m : Fin n, i = ⟨2 * m.val + 1, by omega⟩ :=
      ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hm, over_toGaussCode_two_mul_add_one, over_toGaussCode_two_mul_add_one, perm_mirror,
      evenOver_mirror]

/-- `TauCeti.BasedOrientedGaussCode.mirror` negates writhe signs `D.sign` while keeping `D.over`
and `D.partner` unchanged, so it yields the same `SignedDowkerCode`. -/
theorem ofEvenGaussCode_mirror_gauss {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    ofEvenGaussCode (D.isEven_mirror_iff.mpr hD) = ofEvenGaussCode hD := by
  ext k
  · have h1 := (D.isEven_mirror_iff.mpr hD).val_partner_two_mul k
    have h2 := hD.val_partner_two_mul k
    rw [BasedOrientedGaussCode.partner_mirror] at h1
    change ((ofEvenGaussCode (D.isEven_mirror_iff.mpr hD)).perm k).val =
      ((ofEvenGaussCode hD).perm k).val
    rw [perm_ofEvenGaussCode, perm_ofEvenGaussCode]; omega
  · simp [BasedOrientedGaussCode.evenOver_apply]

/-- Block concatenation (connected sum at the basepoint) of two signed Dowker–Thistlethwaite codes.
-/
def connectedSum (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m) :
    SignedDowkerCode (n + m) where
  perm := finSumFinEquiv.permCongr (Equiv.Perm.sumCongr dt₁.perm dt₂.perm)
  sign := Sum.elim dt₁.sign dt₂.sign ∘ finSumFinEquiv.symm

/-- Permutation formula for `connectedSum`. -/
theorem connectedSum_perm (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m) :
    (dt₁.connectedSum dt₂).perm =
      finSumFinEquiv.permCongr (Equiv.Perm.sumCongr dt₁.perm dt₂.perm) := by rfl

/-- On `Fin.castAdd m k`, `(dt₁.connectedSum dt₂).perm` acts via `dt₁.perm`. -/
@[simp] theorem perm_connectedSum_castAdd (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m)
    (k : Fin n) :
    (dt₁.connectedSum dt₂).perm (Fin.castAdd m k) = Fin.castAdd m (dt₁.perm k) := by
  simp [connectedSum, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_apply_left]

/-- On `Fin.natAdd n j`, `(dt₁.connectedSum dt₂).perm` acts via `dt₂.perm`. -/
@[simp] theorem perm_connectedSum_natAdd (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m)
    (j : Fin m) :
    (dt₁.connectedSum dt₂).perm (Fin.natAdd n j) = Fin.natAdd n (dt₂.perm j) := by
  simp [connectedSum, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_apply_right]

/-- On `Fin.castAdd m k`, `(dt₁.connectedSum dt₂).sign` equals `dt₁.sign k`. -/
@[simp] theorem sign_connectedSum_castAdd (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m)
    (k : Fin n) :
    (dt₁.connectedSum dt₂).sign (Fin.castAdd m k) = dt₁.sign k := by
  simp [connectedSum, finSumFinEquiv_symm_apply_castAdd]

/-- On `Fin.natAdd n j`, `(dt₁.connectedSum dt₂).sign` equals `dt₂.sign j`. -/
@[simp] theorem sign_connectedSum_natAdd (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m)
    (j : Fin m) :
    (dt₁.connectedSum dt₂).sign (Fin.natAdd n j) = dt₂.sign j := by
  simp [connectedSum, finSumFinEquiv_symm_apply_natAdd]

/-- Mirroring distributes over `connectedSum`. -/
@[simp] theorem connectedSum_mirror (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m) :
    (dt₁.connectedSum dt₂).mirror = dt₁.mirror.connectedSum dt₂.mirror := by
  refine ext rfl (funext fun i ↦ ?_)
  by_cases hi : i.val < n
  · have hk : i = Fin.castAdd m ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hk, sign_mirror, sign_connectedSum_castAdd, sign_connectedSum_castAdd, sign_mirror]
  · have hj : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj, sign_mirror, sign_connectedSum_natAdd, sign_connectedSum_natAdd, sign_mirror]

/-- Right identity law for `connectedSum` with `SignedDowkerCode.empty`. -/
@[simp] theorem connectedSum_empty_right (dt : SignedDowkerCode n) : dt.connectedSum empty =
  dt := by
  refine ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · have hi : i = Fin.castAdd 0 ⟨i.val, i.isLt⟩ := Fin.ext rfl
    rw [hi, perm_connectedSum_castAdd]; exact Fin.ext rfl
  · have hi : i = Fin.castAdd 0 ⟨i.val, i.isLt⟩ := Fin.ext rfl
    rw [hi, sign_connectedSum_castAdd]; rfl

/-- Left identity law for `connectedSum` with `SignedDowkerCode.empty` up to cast. -/
@[simp] theorem connectedSum_empty_left (dt : SignedDowkerCode m) :
    (empty.connectedSum dt).cast (Nat.zero_add m) = dt := by
  have hsymm (j : Fin m) : (finCongr (Nat.zero_add m)).symm j = Fin.natAdd 0 j := Fin.ext (by simp)
  refine ext (Equiv.ext fun j ↦ ?_) (funext fun j ↦ ?_)
  · rw [perm_cast, hsymm, perm_connectedSum_natAdd]; exact Fin.ext (by simp)
  · rw [sign_cast, hsymm, sign_connectedSum_natAdd]

private lemma fin_add_assoc_cases {n m p : ℕ} (i : Fin (n + (m + p))) :
    (∃ k : Fin n, i = Fin.castAdd (m + p) k) ∨
    (∃ j : Fin m, i = Fin.natAdd n (Fin.castAdd p j)) ∨
    (∃ l : Fin p, i = Fin.natAdd n (Fin.natAdd m l)) := by
  by_cases h₁ : i.val < n
  · exact Or.inl ⟨⟨i.val, h₁⟩, Fin.ext rfl⟩
  · by_cases h₂ : i.val < n + m
    · exact Or.inr (Or.inl ⟨⟨i.val - n, by omega⟩, Fin.ext (by dsimp; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val - (n + m), by omega⟩, Fin.ext (by dsimp; omega)⟩)

private lemma cast_add_assoc_castAdd (n m p : ℕ) (k : Fin n) :
    (finCongr (Nat.add_assoc n m p)).symm (Fin.castAdd (m + p) k) =
      Fin.castAdd p (Fin.castAdd m k) := Fin.ext (by simp)

private lemma cast_add_assoc_natAdd_castAdd (n m p : ℕ) (j : Fin m) :
    (finCongr (Nat.add_assoc n m p)).symm (Fin.natAdd n (Fin.castAdd p j)) =
      Fin.castAdd p (Fin.natAdd n j) := Fin.ext (by simp)

private lemma cast_add_assoc_natAdd_natAdd (n m p : ℕ) (l : Fin p) :
    (finCongr (Nat.add_assoc n m p)).symm (Fin.natAdd n (Fin.natAdd m l)) =
      Fin.natAdd (n + m) l := Fin.ext (by simp; omega)

/-- Associativity of `connectedSum` up to the canonical crossing-count cast
`n + m + p = n + (m + p)`. -/
theorem connectedSum_assoc (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m)
    (dt₃ : SignedDowkerCode p) :
    ((dt₁.connectedSum dt₂).connectedSum dt₃).cast (Nat.add_assoc n m p) =
      dt₁.connectedSum (dt₂.connectedSum dt₃) := by
  refine ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rcases fin_add_assoc_cases i with ⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨l, rfl⟩
    · rw [perm_cast, cast_add_assoc_castAdd, perm_connectedSum_castAdd,
        perm_connectedSum_castAdd, perm_connectedSum_castAdd]
      exact Fin.ext (by simp)
    · rw [perm_cast, cast_add_assoc_natAdd_castAdd, perm_connectedSum_castAdd,
        perm_connectedSum_natAdd, perm_connectedSum_natAdd, perm_connectedSum_castAdd]
      exact Fin.ext (by simp)
    · rw [perm_cast, cast_add_assoc_natAdd_natAdd, perm_connectedSum_natAdd,
        perm_connectedSum_natAdd, perm_connectedSum_natAdd]
      exact Fin.ext (by simp; omega)
  · rcases fin_add_assoc_cases i with ⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨l, rfl⟩
    · rw [sign_cast, cast_add_assoc_castAdd, sign_connectedSum_castAdd,
        sign_connectedSum_castAdd, sign_connectedSum_castAdd]
    · rw [sign_cast, cast_add_assoc_natAdd_castAdd, sign_connectedSum_castAdd,
        sign_connectedSum_natAdd, sign_connectedSum_natAdd, sign_connectedSum_castAdd]
    · rw [sign_cast, cast_add_assoc_natAdd_natAdd, sign_connectedSum_natAdd,
        sign_connectedSum_natAdd, sign_connectedSum_natAdd]

/-- Connected sum preserves evenness of the associated Gauss code. -/
theorem isEven_toGaussCode_connectedSum (dt₁ : SignedDowkerCode n) (dt₂ : SignedDowkerCode m)
    (ε : Fin (n + m) → ℤˣ) : ((dt₁.connectedSum dt₂).toGaussCode ε).IsEven :=
  isEven_toGaussCode (dt₁.connectedSum dt₂) ε

/-- Shift the basepoint forward by one visit in the `2 * n`-visit cycle: this inverts and shifts
`perm` via `(finRotate n).symm * dt.perm.symm` and updates `sign` by `-dt.sign (dt.perm.symm k)`.
-/
def basepointShift (dt : SignedDowkerCode n) : SignedDowkerCode n where
  perm := (finRotate n).symm * dt.perm.symm
  sign k := -dt.sign (dt.perm.symm k)

/-- Permutation component of `basepointShift`. -/
@[simp] theorem perm_basepointShift (dt : SignedDowkerCode n) :
    dt.basepointShift.perm = (finRotate n).symm * dt.perm.symm := by rfl

/-- Sign component of `basepointShift`. -/
@[simp] theorem sign_basepointShift (dt : SignedDowkerCode n) (k : Fin n) :
    dt.basepointShift.sign k = -dt.sign (dt.perm.symm k) := by rfl

/-- Mirroring commutes with `basepointShift`. -/
@[simp] theorem basepointShift_mirror (dt : SignedDowkerCode n) :
    dt.mirror.basepointShift = dt.basepointShift.mirror := by ext k <;> simp

private lemma finRotate_two_mul (k : Fin n) :
    finRotate (2 * n) ⟨2 * k.val, by omega⟩ = ⟨2 * k.val + 1, by omega⟩ := by
  have hk := k.isLt; ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]

private lemma finRotate_symm_val {n : ℕ} (m : Fin n) :
    ((finRotate n).symm m).val = if m.val = 0 then n - 1 else m.val - 1 := by
  have hn : 0 < n := m.pos
  have h : (finRotate n).symm m =
      ⟨if m.val = 0 then n - 1 else m.val - 1, by split_ifs <;> omega⟩ := by
    apply (finRotate n).symm_apply_eq.mpr
    ext; rw [Fin.coe_finRotate_eq_ite]; dsimp only; split_ifs <;> omega
  rw [h]

private lemma finRotate_symm_two_mul (m : Fin n) :
    (finRotate (2 * n)).symm ⟨2 * m.val, by omega⟩ =
      ⟨2 * ((finRotate n).symm m).val + 1, by omega⟩ := by
  have hm := m.isLt
  ext; dsimp only; rw [finRotate_symm_val, finRotate_symm_val]; dsimp only; split_ifs <;> omega

/-- Moving the basepoint of an even Gauss code forward by one visit corresponds exactly to
`SignedDowkerCode.basepointShift`. -/
theorem ofEvenGaussCode_rotateBasepoint {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    ofEvenGaussCode (D.isEven_rotateBasepoint_iff.mpr hD) =
      (ofEvenGaussCode hD).basepointShift := by
  refine ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_)
  · have hrot := D.isEven_rotateBasepoint_iff.mpr hD
    have h1 := hrot.val_partner_two_mul k
    have h2 : (BasedOrientedGaussCode.rotateBasepoint n D).partner.val ⟨2 * k.val, by omega⟩ =
        (finRotate (2 * n)).symm (D.partner.val ⟨2 * k.val + 1, by omega⟩) := by
      rw [BasedOrientedGaussCode.partner_rotateBasepoint, PerfectMatching.congr_val_apply,
        Equiv.symm_symm, finRotate_two_mul]
    have h3 : D.partner.val ⟨2 * k.val + 1, by omega⟩ =
        ⟨2 * (hD.dowkerPerm.symm k).val, by omega⟩ :=
      Fin.ext (hD.val_partner_two_mul_add_one k)
    rw [h2, h3, finRotate_symm_two_mul] at h1
    rw [perm_ofEvenGaussCode, perm_basepointShift, perm_ofEvenGaussCode, Equiv.Perm.mul_apply]
    exact Fin.ext (by dsimp only at h1; omega)
  · simp only [sign_ofEvenGaussCode, sign_basepointShift, perm_ofEvenGaussCode,
      BasedOrientedGaussCode.evenOver_apply, BasedOrientedGaussCode.over_rotateBasepoint,
      finRotate_two_mul, hD.over_two_mul_add_one]
    cases D.over ⟨2 * (hD.dowkerPerm.symm k).val, by omega⟩ <;> simp

/-- Reverse the orientation along the `2 * n` visits of a signed Dowker–Thistlethwaite code. -/
def reverse (dt : SignedDowkerCode n) : SignedDowkerCode n where
  perm := Fin.revPerm.permCongr dt.perm.symm
  sign k := -dt.sign (dt.perm.symm (Fin.rev k))

/-- Permutation component of `SignedDowkerCode.reverse`. -/
theorem perm_reverse (dt : SignedDowkerCode n) :
    dt.reverse.perm = Fin.revPerm.permCongr dt.perm.symm := by rfl

/-- Evaluation of `dt.reverse.perm` at `k`. -/
@[simp] theorem perm_reverse_apply (dt : SignedDowkerCode n) (k : Fin n) :
    dt.reverse.perm k = Fin.rev (dt.perm.symm (Fin.rev k)) := by rfl

/-- Sign component of `SignedDowkerCode.reverse`. -/
@[simp] theorem sign_reverse (dt : SignedDowkerCode n) (k : Fin n) :
    dt.reverse.sign k = -dt.sign (dt.perm.symm (Fin.rev k)) := by rfl

/-- Reversing orientation is an involution on `SignedDowkerCode n`. -/
@[simp] theorem reverse_reverse (dt : SignedDowkerCode n) : dt.reverse.reverse = dt := by
  have hperm (x : Fin n) : dt.reverse.perm.symm x = Fin.rev (dt.perm (Fin.rev x)) := by
    apply dt.reverse.perm.injective; simp
  refine ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_)
  · rw [perm_reverse_apply, hperm]; simp
  · rw [sign_reverse, hperm]; simp

/-- Mirroring commutes with orientation reversal on `SignedDowkerCode n`. -/
@[simp] theorem reverse_mirror (dt : SignedDowkerCode n) :
    dt.mirror.reverse = dt.reverse.mirror := by ext k <;> simp

private lemma rev_two_mul (k : Fin n) :
    Fin.rev (⟨2 * k.val, by omega⟩ : Fin (2 * n)) =
      ⟨2 * (Fin.rev k).val + 1, by omega⟩ := by ext; simp; omega

/-- Orientation reversal on an even Gauss code corresponds exactly to
`SignedDowkerCode.reverse`. -/
theorem ofEvenGaussCode_reverse {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    ofEvenGaussCode (D.isEven_reverse_iff.mpr hD) = (ofEvenGaussCode hD).reverse := by
  refine ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_)
  · have hrev := D.isEven_reverse_iff.mpr hD
    have h1 := hrev.val_partner_two_mul k
    have h2 : D.reverse.partner.val ⟨2 * k.val, by omega⟩ =
        Fin.rev (D.partner.val ⟨2 * (Fin.rev k).val + 1, by omega⟩) := by
      rw [BasedOrientedGaussCode.partner_reverse, rev_two_mul]
    have h3 : D.partner.val ⟨2 * (Fin.rev k).val + 1, by omega⟩ =
        ⟨2 * (hD.dowkerPerm.symm (Fin.rev k)).val, by omega⟩ :=
      Fin.ext (hD.val_partner_two_mul_add_one (Fin.rev k))
    rw [h2, h3, rev_two_mul] at h1
    rw [perm_ofEvenGaussCode, perm_reverse_apply, perm_ofEvenGaussCode]
    exact Fin.ext (by dsimp only at h1; omega)
  · simp only [sign_ofEvenGaussCode, sign_reverse, perm_ofEvenGaussCode,
      BasedOrientedGaussCode.evenOver_apply, BasedOrientedGaussCode.over_reverse, rev_two_mul,
      hD.over_two_mul_add_one]
    cases D.over ⟨2 * (hD.dowkerPerm.symm (Fin.rev k)).val, by omega⟩ <;> simp

/-- Relabeling crossings of an even Gauss code preserves its canonical `SignedDowkerCode`. -/
theorem ofEvenGaussCode_relabel {D : BasedOrientedGaussCode n} (hD : D.IsEven)
    (e : Equiv.Perm (Fin n)) :
    ofEvenGaussCode ((D.isEven_relabel_iff e).mpr hD) = ofEvenGaussCode hD := by
  refine ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_)
  · have hrel := (D.isEven_relabel_iff e).mpr hD
    have h1 := hrel.val_partner_two_mul k
    have h2 := hD.val_partner_two_mul k
    rw [BasedOrientedGaussCode.partner_relabel] at h1
    rw [perm_ofEvenGaussCode, perm_ofEvenGaussCode]
    exact Fin.ext (by omega)
  · simp [BasedOrientedGaussCode.evenOver_apply]

end SignedDowkerCode

/-! ### 2. Odd–Even Parity and Symmetry Invariance Theorem -/

/-- A based oriented Gauss code `D` is even iff it arises from a `SignedDowkerCode` up to
crossing relabeling and writhe-sign assignment. -/
theorem isEven_iff_exists_signedDowkerCode {n : ℕ} (D : BasedOrientedGaussCode n) :
    D.IsEven ↔ ∃ (dt : SignedDowkerCode n) (e' : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ),
      (dt.toGaussCode ε).relabel e' = D := by
  refine ⟨fun hD ↦ ⟨SignedDowkerCode.ofEvenGaussCode hD, hD.evenVisitPerm,
    D.sign ∘ hD.evenVisitPerm, SignedDowkerCode.relabel_toGaussCode_ofEvenGaussCode hD⟩, ?_⟩
  rintro ⟨dt, e', ε, rfl⟩
  exact (BasedOrientedGaussCode.isEven_relabel_iff _ e').mpr (dt.isEven_toGaussCode ε)

/-- **Odd–Even Parity and Symmetry Invariance Theorem**: for any based oriented Gauss code `D` on
`n` crossings and any crossing relabeling `e : Equiv.Perm (Fin n)`:
1. Evenness of `D` is equivalent to opposite-parity visits `Odd (i.val + (D.partner.val i).val)`,
2. Equivalently, every vertex of `D.interlaceGraph` has even degree,
3. Equivalently, `D` is reconstructed from a canonical `SignedDowkerCode n` up to relabeling,
4. Evenness is invariant under `rotateBasepoint`, `reverse`, `mirror`, and `relabel`. -/
theorem dowkerSequence_oddEvenParity_invariance {n : ℕ} (D : BasedOrientedGaussCode n)
    (e : Equiv.Perm (Fin n)) :
    (D.IsEven ↔ ∀ i : Fin (2 * n), Odd (i.val + (D.partner.val i).val)) ∧
    (D.IsEven ↔ ∀ c : Fin n, Even (D.interlaceGraph.degree c)) ∧
    (D.IsEven ↔ ∃ (dt : SignedDowkerCode n) (e' : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ),
      (dt.toGaussCode ε).relabel e' = D) ∧
    ((BasedOrientedGaussCode.rotateBasepoint n D).IsEven ↔ D.IsEven) ∧
    (D.reverse.IsEven ↔ D.IsEven) ∧
    (D.mirror.IsEven ↔ D.IsEven) ∧
    ((D.relabel e).IsEven ↔ D.IsEven) :=
  ⟨D.isEven_def, D.isEven_iff_forall_even_degree, isEven_iff_exists_signedDowkerCode D,
    D.isEven_rotateBasepoint_iff, D.isEven_reverse_iff, D.isEven_mirror_iff,
    D.isEven_relabel_iff e⟩

/-- **Connected-Sum Odd–Even Parity and Symmetry Compatibility**: the connected sum of two signed
Dowker codes yields an even Gauss code whose interlacing graph has all even vertex degrees, and
satisfies `connectedSum_perm` and `connectedSum_mirror`. -/
theorem dowkerConnectedSum_oddEvenParity_invariance {n m : ℕ} (dt₁ : SignedDowkerCode n)
    (dt₂ : SignedDowkerCode m) (ε : Fin (n + m) → ℤˣ) :
    ((dt₁.connectedSum dt₂).toGaussCode ε).IsEven ∧
    (∀ c : Fin (n + m),
      Even (((dt₁.connectedSum dt₂).toGaussCode ε).interlaceGraph.degree c)) ∧
    (dt₁.connectedSum dt₂).perm =
      finSumFinEquiv.permCongr (Equiv.Perm.sumCongr dt₁.perm dt₂.perm) ∧
    (dt₁.connectedSum dt₂).mirror = dt₁.mirror.connectedSum dt₂.mirror := by
  have hev := SignedDowkerCode.isEven_toGaussCode_connectedSum dt₁ dt₂ ε
  exact ⟨hev, (((dt₁.connectedSum dt₂).toGaussCode ε).isEven_iff_forall_even_degree).mp hev,
    SignedDowkerCode.connectedSum_perm dt₁ dt₂, SignedDowkerCode.connectedSum_mirror dt₁ dt₂⟩

/-! ### 3. Alternating Sign Reconstruction and Mirror Rigidity -/

/-- For any alternating based oriented Gauss code `D`, its canonical signed Dowker code has
constant signs (`+1` everywhere or `-1` everywhere). -/
theorem dowkerAlternating_const_sign {n : ℕ} {D : BasedOrientedGaussCode n}
    (hD : D.IsAlternating) :
    D.IsEven ∧
      ((∀ k : Fin n, (SignedDowkerCode.ofEvenGaussCode hD.isEven).sign k = 1) ∨
        (∀ k : Fin n, (SignedDowkerCode.ofEvenGaussCode hD.isEven).sign k = -1)) := by
  refine ⟨hD.isEven, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl fun k ↦ Fin.elim0 k
  · have heven (k : Fin n) : D.evenOver k = D.over ⟨0, Nat.mul_pos zero_lt_two hn⟩ := by
      rw [BasedOrientedGaussCode.evenOver_apply,
        BasedOrientedGaussCode.over_eq_of_isAlternating hD hn ⟨2 * k.val, by omega⟩]; simp
    cases h0 : D.over ⟨0, Nat.mul_pos zero_lt_two hn⟩
    · right; intro k; rw [SignedDowkerCode.sign_ofEvenGaussCode, heven k, h0]; simp
    · left; intro k; rw [SignedDowkerCode.sign_ofEvenGaussCode, heven k, h0]; simp

private lemma isAlternating_of_over_const_even {n : ℕ} {D : BasedOrientedGaussCode n} {b : Bool}
    (h : ∀ i : Fin (2 * n), D.over i = if Even i.val then b else !b) : D.IsAlternating := by
  rw [BasedOrientedGaussCode.isAlternating_def]; intro i
  rw [h (finRotate (2 * n) i), h i]
  by_cases hwrap : i.val + 1 = 2 * n
  · have hrot : (finRotate (2 * n) i).val = 0 := by rw [Fin.coe_finRotate_eq_ite]; simp [hwrap]
    have hnot : ¬ Even i.val := by rw [Nat.even_iff]; omega
    rw [hrot]; simp [hnot]
  · have hi := i.isLt; rw [Fin.coe_finRotate_of_add_one_lt (by omega)]
    by_cases hem : Even i.val <;> simp [hem, Nat.even_add_one]

/-- A signed Dowker–Thistlethwaite code generates an alternating Gauss code iff its signs are
constant (`∀ k, dt.sign k = 1` or `∀ k, dt.sign k = -1`). -/
theorem isAlternating_toGaussCode_iff_const_sign {n : ℕ} (dt : SignedDowkerCode n)
    (ε : Fin n → ℤˣ) :
    (dt.toGaussCode ε).IsAlternating ↔
      (∀ k : Fin n, dt.sign k = 1) ∨ (∀ k : Fin n, dt.sign k = -1) := by
  constructor
  · intro hAlt
    simpa only [SignedDowkerCode.ofEvenGaussCode_toGaussCode] using
      (dowkerAlternating_const_sign hAlt).2
  · rintro (hpos | hneg)
    · refine isAlternating_of_over_const_even (b := true) fun i ↦ ?_
      by_cases hi : Even i.val
      · obtain ⟨k, hk⟩ : ∃ k : Fin n, i = ⟨2 * k.val, by omega⟩ :=
          ⟨⟨i.val / 2, by omega⟩, Fin.ext (by rw [Nat.even_iff] at hi; dsimp; omega)⟩
        rw [hk]; simp [SignedDowkerCode.evenOver_apply, hpos k]
      · obtain ⟨m, hm⟩ : ∃ m : Fin n, i = ⟨2 * m.val + 1, by omega⟩ :=
          ⟨⟨i.val / 2, by omega⟩, Fin.ext (by rw [Nat.even_iff] at hi; dsimp; omega)⟩
        rw [hm]; simp [SignedDowkerCode.evenOver_apply, hpos (dt.perm.symm m)]
    · refine isAlternating_of_over_const_even (b := false) fun i ↦ ?_
      by_cases hi : Even i.val
      · obtain ⟨k, hk⟩ : ∃ k : Fin n, i = ⟨2 * k.val, by omega⟩ :=
          ⟨⟨i.val / 2, by omega⟩, Fin.ext (by rw [Nat.even_iff] at hi; dsimp; omega)⟩
        have hne : dt.sign k ≠ 1 := by rw [hneg k]; decide
        rw [hk]; simp [SignedDowkerCode.evenOver_apply, hne]
      · obtain ⟨m, hm⟩ : ∃ m : Fin n, i = ⟨2 * m.val + 1, by omega⟩ :=
          ⟨⟨i.val / 2, by omega⟩, Fin.ext (by rw [Nat.even_iff] at hi; dsimp; omega)⟩
        have hne : dt.sign (dt.perm.symm m) ≠ 1 := by rw [hneg _]; decide
        rw [hm]; simp [SignedDowkerCode.evenOver_apply, hne]

/-- **Alternating Sign Reconstruction and Mirror Rigidity**:
For any two alternating based oriented Gauss codes `D₁, D₂` with the same unsigned Dowker
permutation `h₁.isEven.dowkerPerm = h₂.isEven.dowkerPerm`:
1. Both codes are even and have constant signed Dowker signs (`+1` or `-1` everywhere);
2. Their partner matchings agree identically (`D₁.partner = D₂.partner`);
3. Their `over` functions agree everywhere up to a global flip (`D₁.over = D₂.over` or
   `D₁.over = fun i ↦ !D₂.over i`);
4. Their signed Dowker codes are equal or exact mirrors (`dt₁ = dt₂ ∨ dt₁ = dt₂.mirror`). -/
theorem dowkerAlternating_signReconstruction_mirror {n : ℕ} {D₁ D₂ : BasedOrientedGaussCode n}
    (h₁ : D₁.IsAlternating) (h₂ : D₂.IsAlternating)
    (hperm : h₁.isEven.dowkerPerm = h₂.isEven.dowkerPerm) :
    (D₁.IsEven ∧ D₂.IsEven) ∧
    (((∀ k : Fin n, (SignedDowkerCode.ofEvenGaussCode h₁.isEven).sign k = 1) ∨
        (∀ k : Fin n, (SignedDowkerCode.ofEvenGaussCode h₁.isEven).sign k = -1)) ∧
      ((∀ k : Fin n, (SignedDowkerCode.ofEvenGaussCode h₂.isEven).sign k = 1) ∨
        (∀ k : Fin n, (SignedDowkerCode.ofEvenGaussCode h₂.isEven).sign k = -1))) ∧
    D₁.partner = D₂.partner ∧
    (D₁.over = D₂.over ∨ D₁.over = fun i ↦ !D₂.over i) ∧
    (SignedDowkerCode.ofEvenGaussCode h₁.isEven = SignedDowkerCode.ofEvenGaussCode h₂.isEven ∨
      SignedDowkerCode.ofEvenGaussCode h₁.isEven =
        (SignedDowkerCode.ofEvenGaussCode h₂.isEven).mirror) := by
  obtain ⟨hev₁, hcs₁⟩ := dowkerAlternating_const_sign h₁
  obtain ⟨hev₂, hcs₂⟩ := dowkerAlternating_const_sign h₂
  have hpart : D₁.partner = D₂.partner :=
    SignedDowkerCode.partner_eq_of_dowkerPerm_eq h₁.isEven h₂.isEven hperm
  have hover : D₁.over = D₂.over ∨ D₁.over = fun i ↦ !D₂.over i := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · left; funext i; exact Fin.elim0 i
    · by_cases heq : D₁.over ⟨0, Nat.mul_pos zero_lt_two hn⟩ =
          D₂.over ⟨0, Nat.mul_pos zero_lt_two hn⟩
      · left; funext i
        rw [BasedOrientedGaussCode.over_eq_of_isAlternating h₁ hn i,
          BasedOrientedGaussCode.over_eq_of_isAlternating h₂ hn i, heq]
      · right; funext i
        rw [BasedOrientedGaussCode.over_eq_of_isAlternating h₁ hn i,
          BasedOrientedGaussCode.over_eq_of_isAlternating h₂ hn i]
        have hcomp : D₁.over ⟨0, Nat.mul_pos zero_lt_two hn⟩ =
            !D₂.over ⟨0, Nat.mul_pos zero_lt_two hn⟩ := by
          cases h01 : D₁.over ⟨0, Nat.mul_pos zero_lt_two hn⟩ <;>
            cases h02 : D₂.over ⟨0, Nat.mul_pos zero_lt_two hn⟩ <;> simp_all
        rw [hcomp]; by_cases he : Even i.val <;> simp [he]
  have hdt : SignedDowkerCode.ofEvenGaussCode h₁.isEven =
        SignedDowkerCode.ofEvenGaussCode h₂.isEven ∨
      SignedDowkerCode.ofEvenGaussCode h₁.isEven =
        (SignedDowkerCode.ofEvenGaussCode h₂.isEven).mirror := by
    rcases hcs₁ with hs₁ | hs₁ <;> rcases hcs₂ with hs₂ | hs₂
    · left; refine SignedDowkerCode.ext hperm (funext fun k ↦ ?_); rw [hs₁ k, hs₂ k]
    · right; refine SignedDowkerCode.ext hperm (funext fun k ↦ ?_)
      rw [SignedDowkerCode.sign_mirror, hs₁ k, hs₂ k]; simp
    · right; refine SignedDowkerCode.ext hperm (funext fun k ↦ ?_)
      rw [SignedDowkerCode.sign_mirror, hs₁ k, hs₂ k]
    · left; refine SignedDowkerCode.ext hperm (funext fun k ↦ ?_); rw [hs₁ k, hs₂ k]
  exact ⟨⟨hev₁, hev₂⟩, ⟨hcs₁, hcs₂⟩, hpart, hover, hdt⟩

/-! ### 4. Chord Interlacing, Bipartite Endpoint Matching, and Read–Rosenstiehl Criteria -/

namespace SignedDowkerCode

variable {n : ℕ}

/-- Two chords `k₁, k₂ : Fin n` of `dt : SignedDowkerCode n` interlace if their 0-indexed visit
pairs `{2 * k₁, 2 * (dt.perm k₁) + 1}` and `{2 * k₂, 2 * (dt.perm k₂) + 1}` alternate cyclically
around `Fin (2 * n)`. -/
def ChordsInterlace (dt : SignedDowkerCode n) (k₁ k₂ : Fin n) : Prop :=
  let a₁ := min (2 * k₁.val) (2 * (dt.perm k₁).val + 1)
  let b₁ := max (2 * k₁.val) (2 * (dt.perm k₁).val + 1)
  let a₂ := min (2 * k₂.val) (2 * (dt.perm k₂).val + 1)
  let b₂ := max (2 * k₂.val) (2 * (dt.perm k₂).val + 1)
  (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁)

/-- Evaluation of `SignedDowkerCode.ChordsInterlace`. -/
theorem chordsInterlace_iff (dt : SignedDowkerCode n) (k₁ k₂ : Fin n) :
    dt.ChordsInterlace k₁ k₂ ↔
      let a₁ := min (2 * k₁.val) (2 * (dt.perm k₁).val + 1)
      let b₁ := max (2 * k₁.val) (2 * (dt.perm k₁).val + 1)
      let a₂ := min (2 * k₂.val) (2 * (dt.perm k₂).val + 1)
      let b₂ := max (2 * k₂.val) (2 * (dt.perm k₂).val + 1)
      (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁) := by rfl

instance instDecidableRelChordsInterlace (dt : SignedDowkerCode n) :
    DecidableRel dt.ChordsInterlace :=
  fun k₁ k₂ ↦ decidable_of_iff _ (dt.chordsInterlace_iff k₁ k₂).symm

/-- `ChordsInterlace` is symmetric. -/
theorem chordsInterlace_symm (dt : SignedDowkerCode n) {k₁ k₂ : Fin n}
    (h : dt.ChordsInterlace k₁ k₂) : dt.ChordsInterlace k₂ k₁ := by
  simpa only [chordsInterlace_iff, or_comm] using h

/-- `ChordsInterlace` is irreflexive. -/
@[simp] theorem chordsInterlace_irrefl (dt : SignedDowkerCode n) (k : Fin n) :
    ¬ dt.ChordsInterlace k k := by
  rintro (⟨h₁, _⟩ | ⟨h₁, _⟩) <;> exact lt_irrefl _ h₁

/-- The chord interlacing graph of `dt : SignedDowkerCode n` on vertex set `Fin n`. -/
def interlaceGraph (dt : SignedDowkerCode n) : SimpleGraph (Fin n) where
  Adj := dt.ChordsInterlace
  symm := ⟨fun _ _ h ↦ dt.chordsInterlace_symm h⟩
  loopless := ⟨dt.chordsInterlace_irrefl⟩

/-- Two chords are adjacent in `dt.interlaceGraph` iff `dt.ChordsInterlace k₁ k₂`. -/
@[simp] theorem interlaceGraph_adj (dt : SignedDowkerCode n) (k₁ k₂ : Fin n) :
    dt.interlaceGraph.Adj k₁ k₂ ↔ dt.ChordsInterlace k₁ k₂ := by rfl

instance instDecidableRelInterlaceGraphAdj (dt : SignedDowkerCode n) :
    DecidableRel dt.interlaceGraph.Adj :=
  fun k₁ k₂ ↦ decidable_of_iff (dt.ChordsInterlace k₁ k₂) (dt.interlaceGraph_adj k₁ k₂).symm

private lemma toGaussCode_visit_pair_val {dt : SignedDowkerCode n} {ε : Fin n → ℤˣ}
    {x₁ x₂ : Fin (2 * n)} {k : Fin n} (hlt : x₁ < x₂)
    (hx₁ : (dt.toGaussCode ε).visit x₁ = k) (hx₂ : (dt.toGaussCode ε).visit x₂ = k) :
    x₁.val = min (2 * k.val) (2 * (dt.perm k).val + 1) ∧
    x₂.val = max (2 * k.val) (2 * (dt.perm k).val + 1) := by
  let E := dt.toGaussCode ε
  have hmem (x : Fin (2 * n)) (hx : E.visit x = k) :
      x.val = 2 * k.val ∨ x.val = 2 * (dt.perm k).val + 1 := by
    have hEq := (E.visit_eq_iff ⟨2 * k.val, by omega⟩ x).mp
      ((dt.visit_toGaussCode_two_mul ε k).trans hx.symm)
    rcases hEq with hx0 | hx1
    · left; exact congrArg Fin.val hx0
    · right; rw [hx1]; exact congrArg Fin.val (dt.partner_toGaussCode_two_mul ε k)
  have hx₁v := hmem x₁ hx₁; have hx₂v := hmem x₂ hx₂
  have hltv : x₁.val < x₂.val := Fin.lt_def.mp hlt
  rcases hx₁v with h₁ | h₁ <;> rcases hx₂v with h₂ | h₂
  · omega
  · have hm : min (2 * k.val) (2 * (dt.perm k).val + 1) = 2 * k.val := min_eq_left (by omega)
    have hM : max (2 * k.val) (2 * (dt.perm k).val + 1) = 2 * (dt.perm k).val + 1 :=
      max_eq_right (by omega)
    omega
  · have hm : min (2 * k.val) (2 * (dt.perm k).val + 1) = 2 * (dt.perm k).val + 1 :=
      min_eq_right (by omega)
    have hM : max (2 * k.val) (2 * (dt.perm k).val + 1) = 2 * k.val := max_eq_left (by omega)
    omega
  · omega

/-- Exact equivalence between `BasedOrientedGaussCode.Interlaces` on `dt.toGaussCode ε` and
`SignedDowkerCode.ChordsInterlace` on `dt`. -/
theorem interlaces_toGaussCode_iff (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) (k₁ k₂ : Fin n) :
    (dt.toGaussCode ε).Interlaces k₁ k₂ ↔ dt.ChordsInterlace k₁ k₂ := by
  let E := dt.toGaussCode ε
  rw [BasedOrientedGaussCode.interlaces_def]
  constructor
  · rintro ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, ⟨hk₁a, hk₁b, hk₂a, hk₂b⟩ | ⟨hk₂a, hk₂b, hk₁a, hk₁b⟩⟩
    · obtain ⟨ha₁, hb₁⟩ := toGaussCode_visit_pair_val (h₁.trans h₂) hk₁a hk₁b
      obtain ⟨ha₂, hb₂⟩ := toGaussCode_visit_pair_val (h₂.trans h₃) hk₂a hk₂b
      rw [chordsInterlace_iff]
      exact Or.inl ⟨by rw [← ha₁, ← ha₂]; exact h₁, by rw [← ha₂, ← hb₁]; exact h₂,
        by rw [← hb₁, ← hb₂]; exact h₃⟩
    · obtain ⟨ha₂, hb₂⟩ := toGaussCode_visit_pair_val (h₁.trans h₂) hk₂a hk₂b
      obtain ⟨ha₁, hb₁⟩ := toGaussCode_visit_pair_val (h₂.trans h₃) hk₁a hk₁b
      rw [chordsInterlace_iff]
      exact Or.inr ⟨by rw [← ha₂, ← ha₁]; exact h₁, by rw [← ha₁, ← hb₂]; exact h₂,
        by rw [← hb₂, ← hb₁]; exact h₃⟩
  · intro h
    have hlt_le (k : Fin n) : min (2 * k.val) (2 * (dt.perm k).val + 1) < 2 * n := by
      have := min_le_left (2 * k.val) (2 * (dt.perm k).val + 1); have hk := k.isLt; omega
    have hmax_lt (k : Fin n) : max (2 * k.val) (2 * (dt.perm k).val + 1) < 2 * n := by
      have hk := k.isLt; have hpk := (dt.perm k).isLt; exact max_lt (by omega) (by omega)
    have Hvis_eq (k : Fin n) (x : Fin (2 * n))
        (hx : x.val = 2 * k.val ∨ x.val = 2 * (dt.perm k).val + 1) : E.visit x = k := by
      rcases hx with h0 | h1
      · have hx' : x = ⟨2 * k.val, by omega⟩ := Fin.ext h0
        rw [hx']; exact dt.visit_toGaussCode_two_mul ε k
      · have hx' : x = ⟨2 * (dt.perm k).val + 1, by omega⟩ := Fin.ext h1
        rw [hx']; simpa only [Equiv.symm_apply_apply] using
          dt.visit_toGaussCode_two_mul_add_one ε (dt.perm k)
    have Hvis_min (k : Fin n) :
        E.visit ⟨min (2 * k.val) (2 * (dt.perm k).val + 1), hlt_le k⟩ = k :=
      Hvis_eq k _ (min_choice _ _)
    have Hvis_max (k : Fin n) :
        E.visit ⟨max (2 * k.val) (2 * (dt.perm k).val + 1), hmax_lt k⟩ = k :=
      Hvis_eq k _ (max_choice _ _)
    rw [chordsInterlace_iff] at h
    rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact ⟨_, _, _, _, h₁, h₂, h₃, Or.inl ⟨Hvis_min k₁, Hvis_max k₁, Hvis_min k₂, Hvis_max k₂⟩⟩
    · exact ⟨_, _, _, _, h₁, h₂, h₃, Or.inr ⟨Hvis_min k₂, Hvis_max k₂, Hvis_min k₁, Hvis_max k₁⟩⟩

/-- Exact equality between `(dt.toGaussCode ε).interlaceGraph` and `dt.interlaceGraph`. -/
@[simp] theorem interlaceGraph_toGaussCode (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) :
    (dt.toGaussCode ε).interlaceGraph = dt.interlaceGraph := by
  ext k₁ k₂; rw [BasedOrientedGaussCode.interlaceGraph_adj, interlaceGraph_adj]
  exact dt.interlaces_toGaussCode_iff ε k₁ k₂

/-- Canonical graph isomorphism `dt.interlaceGraph ≃g (dt.toGaussCode ε).interlaceGraph`. -/
def toGaussCodeInterlaceIso (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ) :
    dt.interlaceGraph ≃g (dt.toGaussCode ε).interlaceGraph where
  toEquiv := Equiv.refl (Fin n); map_rel_iff' := by intro k₁ k₂; simp

/-- Canonical graph isomorphism between `(ofEvenGaussCode hD).interlaceGraph` and `D.interlaceGraph`
induced by `hD.evenVisitPerm`. -/
noncomputable def ofEvenGaussCodeInterlaceIso {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    (ofEvenGaussCode hD).interlaceGraph ≃g D.interlaceGraph :=
  let E := (ofEvenGaussCode hD).toGaussCode (D.sign ∘ hD.evenVisitPerm)
  { toEquiv := hD.evenVisitPerm
    map_rel_iff' := by
      intro k₁ k₂
      have h1 := (E.relabelInterlaceIso hD.evenVisitPerm).map_rel_iff (a := k₁) (b := k₂)
      simp only [BasedOrientedGaussCode.relabelInterlaceIso_apply] at h1
      rw [relabel_toGaussCode_ofEvenGaussCode hD] at h1
      simpa only [E, BasedOrientedGaussCode.interlaceGraph_adj,
        interlaces_toGaussCode_iff, interlaceGraph_adj] using h1 }

/-- Mirroring preserves `SignedDowkerCode.interlaceGraph`. -/
@[simp] theorem interlaceGraph_mirror (dt : SignedDowkerCode n) :
    dt.mirror.interlaceGraph = dt.interlaceGraph := by
  ext k₁ k₂; rw [interlaceGraph_adj, interlaceGraph_adj, chordsInterlace_iff, chordsInterlace_iff,
    perm_mirror]

/-- Graph isomorphism between `dt.interlaceGraph` and `dt.basepointShift.interlaceGraph`. -/
noncomputable def basepointShiftInterlaceIso (dt : SignedDowkerCode n) :
    dt.interlaceGraph ≃g dt.basepointShift.interlaceGraph :=
  let D := dt.toGaussCode (fun _ ↦ 1)
  have hD : D.IsEven := dt.isEven_toGaussCode _
  have hrot : ofEvenGaussCode (D.isEven_rotateBasepoint_iff.mpr hD) = dt.basepointShift := by
    rw [ofEvenGaussCode_rotateBasepoint hD, ofEvenGaussCode_toGaussCode]
  (dt.toGaussCodeInterlaceIso _).trans <|
    ({ toEquiv := Equiv.refl (Fin n)
       map_rel_iff' := by
         intro a b; simp [BasedOrientedGaussCode.interlaceGraph_rotateBasepoint] } :
      D.interlaceGraph ≃g (BasedOrientedGaussCode.rotateBasepoint n D).interlaceGraph).trans <|
      by rw [← hrot]; exact (ofEvenGaussCodeInterlaceIso (D.isEven_rotateBasepoint_iff.mpr hD)).symm

/-- Graph isomorphism between `dt.interlaceGraph` and `dt.reverse.interlaceGraph`. -/
noncomputable def reverseInterlaceIso (dt : SignedDowkerCode n) :
    dt.interlaceGraph ≃g dt.reverse.interlaceGraph :=
  let D := dt.toGaussCode (fun _ ↦ 1)
  have hD : D.IsEven := dt.isEven_toGaussCode _
  have hrev : ofEvenGaussCode (D.isEven_reverse_iff.mpr hD) = dt.reverse := by
    rw [ofEvenGaussCode_reverse hD, ofEvenGaussCode_toGaussCode]
  (dt.toGaussCodeInterlaceIso _).trans <|
    ({ toEquiv := Equiv.refl (Fin n)
       map_rel_iff' := by intro a b; simp [BasedOrientedGaussCode.interlaceGraph_reverse] } :
      D.interlaceGraph ≃g D.reverse.interlaceGraph).trans <|
      by rw [← hrev]; exact (ofEvenGaussCodeInterlaceIso (D.isEven_reverse_iff.mpr hD)).symm

end SignedDowkerCode

/-- The double-occurrence chord matching graph on visit vertices `Fin (2 * n)` associated to a
based oriented Gauss code `D`: two visits are adjacent iff they are partnered by `D.partner`. -/
def matchingGraph {n : ℕ} (D : BasedOrientedGaussCode n) : SimpleGraph (Fin (2 * n)) where
  Adj i j := D.partner.val i = j
  symm := ⟨fun _ _ h ↦ D.partner.apply_eq_of_apply_eq h⟩
  loopless := ⟨fun i h ↦ D.partner.apply_ne i h⟩

/-- Adjacency in `matchingGraph D` characterizes partnered visits. -/
@[simp] theorem matchingGraph_adj {n : ℕ} (D : BasedOrientedGaussCode n) (i j : Fin (2 * n)) :
    (matchingGraph D).Adj i j ↔ D.partner.val i = j := by rfl

instance instDecidableRelMatchingGraphAdj {n : ℕ} (D : BasedOrientedGaussCode n) :
    DecidableRel (matchingGraph D).Adj :=
  fun i j ↦ decidable_of_iff (D.partner.val i = j) (matchingGraph_adj D i j).symm

/-- Every chord matching graph `matchingGraph D` is bipartite. -/
theorem matchingGraph_isBipartite {n : ℕ} (D : BasedOrientedGaussCode n) :
    (matchingGraph D).IsBipartite := by
  refine ⟨⟨fun i ↦ if i < D.partner.val i then (0 : Fin 2) else 1, ?_⟩⟩
  rintro i j hij; rw [matchingGraph_adj] at hij; rw [← hij]
  rcases lt_or_gt_of_ne (D.partner.apply_ne i).symm with h | h
  · have hnot : ¬ D.partner.val i < D.partner.val (D.partner.val i) := by
      rw [D.partner.apply_apply]; exact not_lt_of_gt h
    simp only [h, ↓reduceIte, hnot]; decide
  · have hlt : D.partner.val i < D.partner.val (D.partner.val i) := by
      rw [D.partner.apply_apply]; exact h
    simp only [not_lt_of_gt h, ↓reduceIte, hlt]; decide

/-- The set of even-indexed visits `{0, 2, …, 2 * n - 2}` in `Fin (2 * n)`. -/
def evenVisitSet (n : ℕ) : Set (Fin (2 * n)) := {i : Fin (2 * n) | Even i.val}

/-- The set of odd-indexed visits `{1, 3, …, 2 * n - 1}` in `Fin (2 * n)`. -/
def oddVisitSet (n : ℕ) : Set (Fin (2 * n)) := {i : Fin (2 * n) | Odd i.val}

/-- Membership characterization for `evenVisitSet n`. -/
@[simp] theorem mem_evenVisitSet {n : ℕ} (i : Fin (2 * n)) : i ∈ evenVisitSet n ↔ Even i.val := by
  rfl

/-- Membership characterization for `oddVisitSet n`. -/
@[simp] theorem mem_oddVisitSet {n : ℕ} (i : Fin (2 * n)) : i ∈ oddVisitSet n ↔ Odd i.val := by
  rfl

/-- Evenness of a based oriented Gauss code `D` holds iff `matchingGraph D` is bipartite with
explicit bipartition `(evenVisitSet n, oddVisitSet n)` (odd–even endpoint matching). -/
theorem isEven_iff_matchingGraph_isBipartiteWith {n : ℕ} (D : BasedOrientedGaussCode n) :
    D.IsEven ↔ (matchingGraph D).IsBipartiteWith (evenVisitSet n) (oddVisitSet n) := by
  rw [D.isEven_def]
  constructor
  · intro hD
    refine ⟨Set.disjoint_left.mpr fun i hi ho ↦ Nat.not_even_iff_odd.mpr ho hi, ?_⟩
    rintro i j hij; rw [matchingGraph_adj] at hij; rw [← hij]
    have hodd := Nat.odd_iff.mp (hD i)
    rcases Nat.even_or_odd i.val with he | ho
    · left; refine ⟨he, ?_⟩; rw [mem_oddVisitSet, Nat.odd_iff]; rw [Nat.even_iff] at he; omega
    · right; refine ⟨ho, ?_⟩; rw [mem_evenVisitSet, Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
  · intro hbip i
    have hadj : (matchingGraph D).Adj i (D.partner.val i) := (matchingGraph_adj D _ _).mpr rfl
    rcases hbip.mem_of_adj hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [mem_evenVisitSet, Nat.even_iff] at hi; rw [mem_oddVisitSet, Nat.odd_iff] at hj
      rw [Nat.odd_iff]; omega
    · rw [mem_oddVisitSet, Nat.odd_iff] at hi; rw [mem_evenVisitSet, Nat.even_iff] at hj
      rw [Nat.odd_iff]; omega

/-- The subgraph of `G` retaining precisely those edges `u ~ v` whose endpoints share an even
number of common neighbors in `G` (the Read–Rosenstiehl even-common-neighbor subgraph). -/
def evenCommonEdgeGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ Even (Nat.card (G.commonNeighbors u v))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [SimpleGraph.commonNeighbors_symm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency in `evenCommonEdgeGraph G`. -/
theorem evenCommonEdgeGraph_adj {V : Type*} (G : SimpleGraph V) (u v : V) :
    (evenCommonEdgeGraph G).Adj u v ↔
      G.Adj u v ∧ Even (Nat.card (G.commonNeighbors u v)) := by rfl

/-- `evenCommonEdgeGraph G` is a spanning subgraph of `G`. -/
theorem evenCommonEdgeGraph_le {V : Type*} (G : SimpleGraph V) :
    evenCommonEdgeGraph G ≤ G := fun _ _ h ↦ h.1

/-- **Read–Rosenstiehl Planarity Criterion** on a finite simple graph `G`:
1. `V` is finite,
2. Every vertex has even degree (`∀ u, Even (Nat.card (G.neighborSet u))`),
3. Every pair of distinct non-adjacent vertices has an even number of common neighbors,
4. The even-common-neighbor subgraph `evenCommonEdgeGraph G` is bipartite. -/
def RosenstiehlCriterion {V : Type*} (G : SimpleGraph V) : Prop :=
  Finite V ∧
  (∀ u : V, Even (Nat.card (G.neighborSet u))) ∧
  (∀ u v : V, u ≠ v → ¬ G.Adj u v → Even (Nat.card (G.commonNeighbors u v))) ∧
  (evenCommonEdgeGraph G).IsBipartite

/-- Definitional characterization of `RosenstiehlCriterion`. -/
theorem rosenstiehlCriterion_def {V : Type*} (G : SimpleGraph V) :
    RosenstiehlCriterion G ↔
      Finite V ∧
      (∀ u : V, Even (Nat.card (G.neighborSet u))) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → Even (Nat.card (G.commonNeighbors u v))) ∧
      (evenCommonEdgeGraph G).IsBipartite := by rfl

private lemma isBipartite_iff_exists_bool_coloring {V : Type*} (H : SimpleGraph V) :
    H.IsBipartite ↔ ∃ col : V → Bool, ∀ u v : V, H.Adj u v → col u ≠ col v := by
  constructor
  · rintro ⟨c⟩; refine ⟨fun v ↦ decide (c v = 0), fun u v huv hcol ↦ ?_⟩
    have hne := c.valid huv
    generalize hcu : c u = a at hne hcol; generalize hcv : c v = b at hne hcol
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro ⟨col, hcol⟩; refine ⟨⟨fun v ↦ if col v then 0 else 1, fun huv ↦ ?_⟩⟩
    have hne := hcol _ _ huv; cases hcu : col _ <;> cases hcv : col _ <;> simp_all

private lemma isBipartite_iff_exists_zmod_coloring {V : Type*} (H : SimpleGraph V) :
    H.IsBipartite ↔ ∃ col : V → ZMod 2, ∀ u v : V, H.Adj u v → col u + col v = 1 := by
  rw [isBipartite_iff_exists_bool_coloring]
  constructor
  · rintro ⟨col, hcol⟩; refine ⟨fun v ↦ if col v then 0 else 1, fun u v huv ↦ ?_⟩
    have hne := hcol u v huv; cases hcu : col u <;> cases hcv : col v <;> simp_all
  · rintro ⟨col, hcol⟩; refine ⟨fun v ↦ decide (col v = 0), fun u v huv h ↦ ?_⟩
    have heq := hcol u v huv
    have hz (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
      apply ZMod.val_injective; have hlt := ZMod.val_lt x
      have hnz : x.val ≠ 0 := fun h0 ↦ hx (ZMod.val_injective 2 (h0.trans ZMod.val_zero.symm))
      have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      omega
    by_cases hu : col u = 0 <;> by_cases hv : col v = 0
    · rw [hu, hv, zero_add] at heq; exact zero_ne_one heq
    · simp [hu, hv] at h
    · simp [hu, hv] at h
    · rw [hz (col u) hu, hz (col v) hv] at heq; exact absurd heq (by decide)

private lemma natCard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Nat.card (G.neighborSet u) = G.degree u := by
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

private lemma degree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    G.degree u = (Finset.univ.filter fun w ↦ G.Adj u w).card := by
  rw [← G.card_neighborFinset_eq_degree]; congr 1; ext w; simp

private lemma natCard_commonNeighbors_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    Nat.card (G.commonNeighbors u v) = Fintype.card (G.commonNeighbors u v) :=
  Nat.card_eq_fintype_card

private lemma fintypeCard_commonNeighbors_eq_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) =
      (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card := by
  rw [← Set.toFinset_card]; congr 1; ext w; simp [SimpleGraph.mem_commonNeighbors]

/-- Equivalence between `RosenstiehlCriterion` and its explicit finite-graph form using
`G.degree`, `Fintype.card (G.commonNeighbors u v)`, and `Bool` vertex colorings. -/
theorem rosenstiehlCriterion_iff_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    RosenstiehlCriterion G ↔
      (∀ u : V, Even (G.degree u)) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → Even (Fintype.card (G.commonNeighbors u v))) ∧
      (∃ col : V → Bool, ∀ u v : V, (evenCommonEdgeGraph G).Adj u v → col u ≠ col v) := by
  simp only [rosenstiehlCriterion_def, natCard_neighborSet_eq_degree,
    natCard_commonNeighbors_eq_card, isBipartite_iff_exists_bool_coloring,
    Finite.of_fintype V, true_and]

/-- Computable `Finset.filter` characterization of `RosenstiehlCriterion`. -/
theorem rosenstiehlCriterion_iff_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    RosenstiehlCriterion G ↔
      (∀ u : V, Even (Finset.univ.filter fun w ↦ G.Adj u w).card) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v →
        Even (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card) ∧
      (∃ col : V → Bool, ∀ u v : V, G.Adj u v →
        Even (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card → col u ≠ col v) := by
  rw [rosenstiehlCriterion_iff_decidable]
  simp only [degree_eq_card_filter, fintypeCard_commonNeighbors_eq_filter,
    evenCommonEdgeGraph_adj, natCard_commonNeighbors_eq_card, and_imp]

/-- Equivalent `ZMod 2` formulation of `RosenstiehlCriterion`. -/
theorem rosenstiehlCriterion_iff_zmod {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    RosenstiehlCriterion G ↔
      (∀ u : V, (G.degree u : ZMod 2) = 0) ∧
      (∀ u v : V, u ≠ v → ¬ G.Adj u v →
        (Fintype.card (G.commonNeighbors u v) : ZMod 2) = 0) ∧
      (∃ col : V → ZMod 2, ∀ u v : V, (evenCommonEdgeGraph G).Adj u v → col u + col v = 1) := by
  rw [rosenstiehlCriterion_def]
  simp only [natCard_neighborSet_eq_degree, natCard_commonNeighbors_eq_card,
    ZMod.natCast_eq_zero_iff_even, isBipartite_iff_exists_zmod_coloring,
    Finite.of_fintype V, true_and]

/-- `RosenstiehlCriterion` is invariant under graph isomorphism. -/
theorem rosenstiehlCriterion_congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    RosenstiehlCriterion G ↔ RosenstiehlCriterion H := by
  have hdeg (u : V) : Nat.card (G.neighborSet u) = Nat.card (H.neighborSet (e u)) :=
    Nat.card_congr <| Equiv.subtypeEquiv e.toEquiv fun w ↦ by
      simp [SimpleGraph.mem_neighborSet, e.map_rel_iff]
  have hcomm (u v : V) :
      Nat.card (G.commonNeighbors u v) = Nat.card (H.commonNeighbors (e u) (e v)) :=
    Nat.card_congr <| Equiv.subtypeEquiv e.toEquiv fun w ↦ by
      simp [SimpleGraph.mem_commonNeighbors, e.map_rel_iff]
  have hadj_ev (u v : V) :
      (evenCommonEdgeGraph G).Adj u v ↔ (evenCommonEdgeGraph H).Adj (e u) (e v) := by
    simp only [evenCommonEdgeGraph_adj, e.map_rel_iff, hcomm u v]
  have hbip : (evenCommonEdgeGraph G).IsBipartite ↔ (evenCommonEdgeGraph H).IsBipartite := by
    simp only [isBipartite_iff_exists_bool_coloring]
    constructor
    · rintro ⟨col, hcol⟩
      refine ⟨col ∘ e.symm, fun u v huv ↦ hcol (e.symm u) (e.symm v) ?_⟩
      rw [hadj_ev, e.apply_symm_apply, e.apply_symm_apply]; exact huv
    · rintro ⟨col, hcol⟩
      exact ⟨col ∘ e, fun u v huv ↦ hcol (e u) (e v) ((hadj_ev u v).mp huv)⟩
  simp only [rosenstiehlCriterion_def]
  refine ⟨fun ⟨hfin, ha, hb, hc⟩ ↦ ⟨e.toEquiv.finite_iff.mp hfin, fun w ↦ ?_,
    fun w₁ w₂ hne hna ↦ ?_, hbip.mp hc⟩,
    fun ⟨hfin, ha, hb, hc⟩ ↦ ⟨e.toEquiv.finite_iff.mpr hfin, fun u ↦ ?_,
    fun u v hne hna ↦ ?_, hbip.mpr hc⟩⟩
  · have := ha (e.symm w); rwa [hdeg (e.symm w), e.apply_symm_apply] at this
  · have h1 := hb (e.symm w₁) (e.symm w₂) (fun h ↦ hne (e.symm.injective h))
      (fun h ↦ hna (by
        have := e.map_rel_iff.mpr h; rwa [e.apply_symm_apply, e.apply_symm_apply] at this))
    rwa [hcomm (e.symm w₁) (e.symm w₂), e.apply_symm_apply, e.apply_symm_apply] at h1
  · rw [hdeg u]; exact ha (e u)
  · rw [hcomm u v]
    exact hb (e u) (e v) (fun h ↦ hne (e.injective h)) (fun h ↦ hna (e.map_rel_iff.mp h))

/-! #### Concrete Canonical Dowker Codes (`3_1`, `4_1`, and Non-Planar `5`-Cycle) -/

/-- Canonical positive alternating trefoil Dowker–Thistlethwaite code `[+4, +6, +2]`. -/
def trefoilDowkerCode : SignedDowkerCode 3 where perm := finRotate 3; sign _ := 1

/-- Permutation of `trefoilDowkerCode`. -/
@[simp] theorem perm_trefoilDowkerCode : trefoilDowkerCode.perm = finRotate 3 := by rfl

/-- Signs of `trefoilDowkerCode`. -/
@[simp] theorem sign_trefoilDowkerCode (k : Fin 3) : trefoilDowkerCode.sign k = 1 := by rfl

/-- Signed even values of `trefoilDowkerCode` are `4, 6, 2`. -/
theorem signedEvenValue_trefoilDowkerCode :
    trefoilDowkerCode.signedEvenValue 0 = 4 ∧ trefoilDowkerCode.signedEvenValue 1 = 6 ∧
    trefoilDowkerCode.signedEvenValue 2 = 2 := by decide

/-- The Gauss code of `trefoilDowkerCode` is alternating (and hence even). -/
theorem isAlternating_trefoilDowkerCode (ε : Fin 3 → ℤˣ) :
    (trefoilDowkerCode.toGaussCode ε).IsAlternating :=
  (isAlternating_toGaussCode_iff_const_sign trefoilDowkerCode ε).mpr (Or.inl fun _ ↦ rfl)

/-- The interlacing graph of `trefoilDowkerCode` is the complete graph `K_3`. -/
theorem interlaceGraph_trefoilDowkerCode_eq_top : trefoilDowkerCode.interlaceGraph = ⊤ := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- `trefoilDowkerCode` satisfies `RosenstiehlCriterion`. -/
theorem rosenstiehlCriterion_trefoilDowkerCode :
    RosenstiehlCriterion trefoilDowkerCode.interlaceGraph := by
  rw [rosenstiehlCriterion_iff_filter]
  refine ⟨?_, ?_, fun _ ↦ false, ?_⟩
  · intro u; fin_cases u <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide

/-- Canonical positive alternating figure-eight Dowker–Thistlethwaite code `[+4, +6, +8, +2]`. -/
def figureEightDowkerCode : SignedDowkerCode 4 where perm := finRotate 4; sign _ := 1

/-- Permutation of `figureEightDowkerCode`. -/
@[simp] theorem perm_figureEightDowkerCode : figureEightDowkerCode.perm = finRotate 4 := by rfl

/-- Signs of `figureEightDowkerCode`. -/
@[simp] theorem sign_figureEightDowkerCode (k : Fin 4) : figureEightDowkerCode.sign k = 1 := by rfl

/-- Signed even values of `figureEightDowkerCode` are `4, 6, 8, 2`. -/
theorem signedEvenValue_figureEightDowkerCode :
    figureEightDowkerCode.signedEvenValue 0 = 4 ∧ figureEightDowkerCode.signedEvenValue 1 = 6 ∧
    figureEightDowkerCode.signedEvenValue 2 = 8 ∧ figureEightDowkerCode.signedEvenValue 3 = 2 := by
  decide

/-- The Gauss code of `figureEightDowkerCode` is alternating (and hence even). -/
theorem isAlternating_figureEightDowkerCode (ε : Fin 4 → ℤˣ) :
    (figureEightDowkerCode.toGaussCode ε).IsAlternating :=
  (isAlternating_toGaussCode_iff_const_sign figureEightDowkerCode ε).mpr (Or.inl fun _ ↦ rfl)

/-- Explicit adjacency matrix of `figureEightDowkerCode.interlaceGraph`: the 4-cycle `0-1-2-3-0`. -/
theorem interlaceGraph_figureEightDowkerCode_adj (u v : Fin 4) :
    figureEightDowkerCode.interlaceGraph.Adj u v ↔ (v = u + 1 ∨ u = v + 1) := by
  fin_cases u <;> fin_cases v <;> decide

/-- `figureEightDowkerCode` satisfies `RosenstiehlCriterion`. -/
theorem rosenstiehlCriterion_figureEightDowkerCode :
    RosenstiehlCriterion figureEightDowkerCode.interlaceGraph := by
  rw [rosenstiehlCriterion_iff_filter]
  refine ⟨?_, ?_, fun k ↦ decide (Even k.val), ?_⟩
  · intro u; fin_cases u <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide

/-- Minimal 5-crossing even non-planar Dowker–Thistlethwaite code `[+4, +6, +8, +10, +2]` whose
interlacing graph is the 5-cycle `C_5`. -/
def nonPlanarFiveDowkerCode : SignedDowkerCode 5 where perm := finRotate 5; sign _ := 1

/-- Permutation of `nonPlanarFiveDowkerCode`. -/
@[simp] theorem perm_nonPlanarFiveDowkerCode : nonPlanarFiveDowkerCode.perm = finRotate 5 := by rfl

/-- Signs of `nonPlanarFiveDowkerCode`. -/
@[simp] theorem sign_nonPlanarFiveDowkerCode (k : Fin 5) :
    nonPlanarFiveDowkerCode.sign k = 1 := by rfl

/-- The Gauss code of `nonPlanarFiveDowkerCode` is even. -/
theorem isEven_nonPlanarFiveDowkerCode (ε : Fin 5 → ℤˣ) :
    (nonPlanarFiveDowkerCode.toGaussCode ε).IsEven :=
  nonPlanarFiveDowkerCode.isEven_toGaussCode ε

/-- Every vertex of `nonPlanarFiveDowkerCode.interlaceGraph` has even degree (`2`). -/
theorem forall_even_degree_nonPlanarFiveDowkerCode :
    ∀ c : Fin 5, Even (nonPlanarFiveDowkerCode.interlaceGraph.degree c) := by
  intro c; rw [degree_eq_card_filter]; fin_cases c <;> decide

/-- The even-common-neighbor subgraph of `nonPlanarFiveDowkerCode.interlaceGraph` contains the
5-cycle `0-1-2-3-4-0` and therefore fails to be bipartite. -/
theorem not_isBipartite_evenCommonEdgeGraph_nonPlanarFive :
    ¬ (evenCommonEdgeGraph nonPlanarFiveDowkerCode.interlaceGraph).IsBipartite := by
  rw [isBipartite_iff_exists_bool_coloring]
  rintro ⟨col, hcol⟩
  have hstep (u v : Fin 5) (hadj : nonPlanarFiveDowkerCode.interlaceGraph.Adj u v)
      (hcomm : Even (Finset.univ.filter fun w ↦
        nonPlanarFiveDowkerCode.interlaceGraph.Adj u w ∧
        nonPlanarFiveDowkerCode.interlaceGraph.Adj v w).card) : col u ≠ col v := by
    refine hcol u v ⟨hadj, ?_⟩
    rw [natCard_commonNeighbors_eq_card, fintypeCard_commonNeighbors_eq_filter]
    exact hcomm
  have h01 := hstep 0 1 (by decide) (by decide)
  have h12 := hstep 1 2 (by decide) (by decide)
  have h23 := hstep 2 3 (by decide) (by decide)
  have h34 := hstep 3 4 (by decide) (by decide)
  have h40 := hstep 4 0 (by decide) (by decide)
  cases hc0 : col 0 <;> cases hc1 : col 1 <;> cases hc2 : col 2 <;>
    cases hc3 : col 3 <;> cases hc4 : col 4 <;> simp_all

/-- `nonPlanarFiveDowkerCode` fails `RosenstiehlCriterion` (non-adjacent `0, 2` share `1`
common neighbor, and `evenCommonEdgeGraph` is the non-bipartite 5-cycle `C_5`). -/
theorem not_rosenstiehlCriterion_nonPlanarFiveDowkerCode :
    ¬ RosenstiehlCriterion nonPlanarFiveDowkerCode.interlaceGraph := by
  rw [rosenstiehlCriterion_iff_filter]
  rintro ⟨_, hnonadj, _⟩
  exact absurd (hnonadj 0 2 (by decide) (by decide)) (by decide)

/-- **Gauss / Read–Rosenstiehl Chord-Interlacing and Bipartite Realizability Theorem**:
1. A based oriented Gauss code `D` is even iff its double-occurrence matching graph is bipartite
   with bipartition `(evenVisitSet n, oddVisitSet n)` iff every vertex of `D.interlaceGraph` has
   even degree;
2. Every even `D` has an interlacing-graph isomorphism `(ofEvenGaussCode hD).interlaceGraph ≃g
   D.interlaceGraph`, and every `SignedDowkerCode` satisfies `(dt.toGaussCode ε).interlaceGraph =
   dt.interlaceGraph`;
3. Both `trefoilDowkerCode` (`K_3`) and `figureEightDowkerCode` (`C_4`) satisfy
   `RosenstiehlCriterion`, whereas `nonPlanarFiveDowkerCode` (`C_5`) has all even degrees yet
   violates `RosenstiehlCriterion`. -/
theorem dowkerChordInterlace_bipartiteDoubleOccurrence {n : ℕ} (D : BasedOrientedGaussCode n) :
    (D.IsEven ↔ (matchingGraph D).IsBipartiteWith (evenVisitSet n) (oddVisitSet n)) ∧
    (D.IsEven ↔ ∀ c : Fin n, Even (D.interlaceGraph.degree c)) ∧
    (∀ hD : D.IsEven,
      Nonempty ((SignedDowkerCode.ofEvenGaussCode hD).interlaceGraph ≃g D.interlaceGraph)) ∧
    (∀ (dt : SignedDowkerCode n) (ε : Fin n → ℤˣ),
      (dt.toGaussCode ε).interlaceGraph = dt.interlaceGraph) ∧
    (RosenstiehlCriterion trefoilDowkerCode.interlaceGraph ∧
      RosenstiehlCriterion figureEightDowkerCode.interlaceGraph) ∧
    ((∀ c : Fin 5, Even (nonPlanarFiveDowkerCode.interlaceGraph.degree c)) ∧
      ¬ RosenstiehlCriterion nonPlanarFiveDowkerCode.interlaceGraph) :=
  ⟨isEven_iff_matchingGraph_isBipartiteWith D, D.isEven_iff_forall_even_degree,
    fun hD ↦ ⟨SignedDowkerCode.ofEvenGaussCodeInterlaceIso hD⟩,
    fun dt ε ↦ dt.interlaceGraph_toGaussCode ε,
    ⟨rosenstiehlCriterion_trefoilDowkerCode, rosenstiehlCriterion_figureEightDowkerCode⟩,
    ⟨forall_even_degree_nonPlanarFiveDowkerCode,
      not_rosenstiehlCriterion_nonPlanarFiveDowkerCode⟩⟩

end PaperLib.KnotTheory.BKLDowkerPolyak
