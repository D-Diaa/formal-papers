module

public import PaperLib.Combinatorics.Enumerative.FineSchroder
public import PaperLib.LinearAlgebra.Determinant.HessenbergToeplitz
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.PowerSeries.Catalan

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Dyck Unit Decompositions, Fine–Dyck Enumeration, and Deutsch's Determinant

Combinatorial and generating-function theory of Dyck-word unit decompositions, peak/valley
statistics, Fine-number enumeration of height-`1`-peak-free Dyck paths, return-count generating
series, and Deutsch's Fine–Catalan Hessenberg–Toeplitz determinant identity:

1. **Dyck unit decompositions, peaks, valleys, and return enumeration (`DyckWord.*`)**:
   Canonical unit decomposition `DyckWord.equivUnits`, primitivity `IsPrimitive`, height-`1` peaks
   (`HasShortUnit`, `hasShortUnit_iff_hasPeakOne`), height-`2` special peaks (`HasSpecialPeak`,
   `hasSpecialPeak_nest_iff`), height-`1` special valleys (`HasSpecialValley`), the Fine-number
   recurrence `two_mul_noShortDyckCount_add` and enumeration `card_noShortDyck_eq_fineNumber` for
   `noShortDyckCount`, and the return-count formal power series `powerSeries_dyckReturnCount` for
   `dyckReturnCount`.
2. **Deutsch's Fine–Catalan determinant (`Matrix.*`)**:
   `Matrix.det_unitHessenbergToeplitz_catalan_eq` and
   `Matrix.fineNumber_eq_det_unitHessenbergToeplitz_catalan` identifying the unit-superdiagonal
   Hessenberg–Toeplitz Catalan determinant with `(-1) ^ (n - 1) * PaperLib.Nat.fineNumber (n - 1)`.
3. **Concrete non-vacuity and sharpness witnesses**:
   Explicit `DyckWord` and `ℤ` matrix witnesses verifying `noShortDyckCount 3 = 2`,
   `dyckReturnCount 3 2 = 2`, `(-1) ^ 3 * det U_4(C) = 2`, and `(-1) ^ 1 * det U_2(C) = 0`.

## Main declarations

- **Dyck units, peaks, valleys & return series (`DyckWord`)**: `fromUnits`, `equivUnits`,
  `semilength_fromUnits`, `IsPrimitive`, `isPrimitive_iff_exists_nest`, `HasShortUnit`,
  `hasShortUnit_iff_hasPeakOne`, `HasSpecialPeak`, `hasSpecialPeak_nest_iff`, `HasSpecialValley`,
  `noShortDyckCount`, `noShortDyckCount_zero`, `noShortDyckCount_one`,
  `two_mul_noShortDyckCount_add`, `card_noShortDyck_eq_fineNumber`, `dyckReturnCount`,
  `powerSeries_dyckReturnCount`.
- **Deutsch's Fine–Catalan determinant (`Matrix`)**: `det_unitHessenbergToeplitz_catalan_eq`,
  `fineNumber_eq_det_unitHessenbergToeplitz_catalan`.
- **Non-vacuity & sharpness witnesses**: `DyckWord.noShortDyckCount_two`,
  `DyckWord.noShortDyckCount_three`, `DyckWord.dyckReturnCount_three_two`,
  `DyckWord.exists_noShortDyck_three_witnesses`,
  `DyckWord.exists_specialPeak_and_specialValley_witnesses`,
  `DyckWord.exists_dyckReturn_three_two_witnesses`,
  `Matrix.det_unitHessenbergToeplitz_catalan_witness`.
-/

@[expose] public section

open Finset

namespace DyckWord

open DyckStep

/-- Reconstruct a Dyck word from its sequence of primitive units `[u₁, ..., uᵣ]` via
`u₁.nest + ... + uᵣ.nest`. -/
def fromUnits : List DyckWord → DyckWord
  | [] => 0
  | u :: t => u.nest + fromUnits t

@[simp] theorem fromUnits_nil : fromUnits [] = 0 := rfl

@[simp] theorem fromUnits_cons (u : DyckWord) (t : List DyckWord) :
    fromUnits (u :: t) = u.nest + fromUnits t := rfl

@[simp] theorem fromUnits_append (L₁ L₂ : List DyckWord) :
    fromUnits (L₁ ++ L₂) = fromUnits L₁ + fromUnits L₂ := by
  induction L₁ with | nil => simp | cons u t ih => simp [ih, add_assoc]

/-- Decompose a Dyck word into its sequence of primitive units. -/
def toUnits (d : DyckWord) : List DyckWord :=
  if hd : d = 0 then [] else let _ := hd; d.insidePart :: toUnits d.outsidePart
termination_by d.semilength
decreasing_by exact semilength_outsidePart_lt hd

private lemma toUnits_eq (d : DyckWord) :
    toUnits d = if d = 0 then [] else d.insidePart :: toUnits d.outsidePart := by
  conv_lhs => rw [toUnits]
  by_cases hd : d = 0 <;> simp only [hd, ↓reduceDIte, ↓reduceIte]

private lemma fromUnits_toUnits (d : DyckWord) : fromUnits (toUnits d) = d := by
  by_cases hd : d = 0
  · subst hd; simp [toUnits_eq]
  · rw [toUnits_eq, ite_eq_right hd, fromUnits_cons, fromUnits_toUnits d.outsidePart,
      nest_insidePart_add_outsidePart hd]
termination_by d.semilength
decreasing_by exact semilength_outsidePart_lt hd

private lemma toUnits_fromUnits (L : List DyckWord) : toUnits (fromUnits L) = L := by
  induction L with
  | nil => simp [toUnits_eq]
  | cons u t ih =>
    have hne : u.nest + fromUnits t ≠ 0 := fun h ↦ by
      have hl := congrArg DyckWord.toList h
      change (DyckStep.U :: (u.toList ++ [DyckStep.D])) ++ (fromUnits t).toList = [] at hl
      simp at hl
    rw [fromUnits_cons, toUnits_eq, ite_eq_right hne, insidePart_add nest_ne_zero,
      insidePart_nest, outsidePart_add nest_ne_zero, outsidePart_nest, zero_add, ih]

/-- Canonical unit decomposition of a Dyck word into its list of primitive units
`[u₁, ..., uᵣ]` with `d = u₁.nest + ... + uᵣ.nest`. -/
def equivUnits : DyckWord ≃ List DyckWord where
  toFun := toUnits
  invFun := fromUnits
  left_inv := by exact fromUnits_toUnits
  right_inv := by exact toUnits_fromUnits

@[simp] theorem equivUnits_symm_apply (L : List DyckWord) : equivUnits.symm L = fromUnits L := rfl

@[simp] theorem fromUnits_equivUnits (d : DyckWord) : fromUnits (equivUnits d) = d :=
  equivUnits.symm_apply_apply d

@[simp] theorem equivUnits_fromUnits (L : List DyckWord) : equivUnits (fromUnits L) = L :=
  equivUnits.apply_symm_apply L

@[simp] theorem equivUnits_zero : equivUnits (0 : DyckWord) = [] := by
  rw [← fromUnits_nil, equivUnits_fromUnits]

@[simp] theorem equivUnits_add (p q : DyckWord) :
    equivUnits (p + q) = equivUnits p ++ equivUnits q := by apply equivUnits.symm.injective; simp

@[simp] theorem equivUnits_nest (u : DyckWord) : equivUnits u.nest = [u] := by
  rw [← add_zero u.nest, ← fromUnits_nil, ← fromUnits_cons, equivUnits_fromUnits]

/-- Semilength of `fromUnits L` equals `∑ u ∈ L, (u.semilength + 1)`. -/
theorem semilength_fromUnits (L : List DyckWord) :
    (fromUnits L).semilength = (L.map fun u : DyckWord ↦ u.semilength + 1).sum := by
  induction L with | nil => simp | cons u t ih => simp [ih]

/-- A Dyck word is *primitive* if it has a single unit (`(equivUnits d).length = 1`). -/
def IsPrimitive (d : DyckWord) : Prop := (equivUnits d).length = 1

theorem isPrimitive_def (d : DyckWord) : d.IsPrimitive ↔ (equivUnits d).length = 1 := Iff.rfl

/-- A Dyck word is primitive if and only if it is of the form `u.nest`. -/
theorem isPrimitive_iff_exists_nest (d : DyckWord) :
    d.IsPrimitive ↔ ∃ u : DyckWord, d = u.nest := by
  rw [isPrimitive_def, List.length_eq_one_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, by simp [hu]⟩⟩
  simpa using congrArg fromUnits hu

@[simp] theorem isPrimitive_nest (u : DyckWord) : u.nest.IsPrimitive := by simp [IsPrimitive]

/-- A Dyck word has a *short unit* if `0` appears among its primitive units (equivalently, `UD`
appears at ground level). -/
def HasShortUnit (d : DyckWord) : Prop := (0 : DyckWord) ∈ equivUnits d

theorem hasShortUnit_def (d : DyckWord) : d.HasShortUnit ↔ (0 : DyckWord) ∈ equivUnits d := Iff.rfl

@[simp] theorem not_hasShortUnit_zero : ¬ (0 : DyckWord).HasShortUnit := by simp [HasShortUnit]

@[simp] theorem hasShortUnit_add_iff (p q : DyckWord) :
    (p + q).HasShortUnit ↔ p.HasShortUnit ∨ q.HasShortUnit := by simp [HasShortUnit]

@[simp] theorem hasShortUnit_nest_iff (u : DyckWord) : u.nest.HasShortUnit ↔ u = 0 := by
  simp [HasShortUnit, eq_comm]

private lemma dyck_eq_zero_of_semilength_zero {d : DyckWord} (h : d.semilength = 0) : d = 0 := by
  rw [← DyckWord.toList_eq_nil, ← List.length_eq_zero_iff, ← d.two_mul_semilength_eq_length, h]

/-- A Dyck word has a short unit if and only if it has a peak of height `1`, i.e., an index `i`
where step `i` is `U`, step `i + 1` is `D`, and the prefix of length `i` has equal counts of `U`
and `D`. -/
theorem hasShortUnit_iff_hasPeakOne (d : DyckWord) :
    d.HasShortUnit ↔
      ∃ i : ℕ, d.toList[i]? = some .U ∧ d.toList[i + 1]? = some .D ∧
        (d.toList.take i).count .U = (d.toList.take i).count .D := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hU, hD, hbal⟩ ↦ ?_⟩
  · rw [hasShortUnit_def] at h; obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem h
    have hd : d = fromUnits L₁ + (0 : DyckWord).nest + fromUnits L₂ := by
      have hs := congrArg fromUnits hL; simpa [add_assoc] using hs
    have hlist : (fromUnits L₁ + (0 : DyckWord).nest + fromUnits L₂).toList =
        (fromUnits L₁).toList ++ [.U, .D] ++ (fromUnits L₂).toList := rfl
    refine ⟨(fromUnits L₁).toList.length, ?_, ?_, ?_⟩
    · rw [hd, hlist, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    · rw [hd, hlist, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
        show (fromUnits L₁).toList.length + 1 - (fromUnits L₁).toList.length = 1 by omega]; rfl
    · rw [hd, hlist, List.append_assoc, List.take_left]; exact (fromUnits L₁).count_U_eq_count_D
  · have hlt : i + 1 < d.toList.length := by
      by_contra! hge; have hn := List.getElem?_eq_none hge; rw [hD] at hn; cases hn
    have hbal2 : (d.toList.take (i + 2)).count .U = (d.toList.take (i + 2)).count .D := by
      rw [List.take_add_one, hD, Option.toList_some, List.take_add_one, hU, Option.toList_some]
      simp [List.count_append]; omega
    have hdecomp : d = d.take i hbal + (0 : DyckWord).nest + d.drop (i + 2) hbal2 := by
      ext1; change d.toList = (d.toList.take i ++ [.U, .D]) ++ d.toList.drop (i + 2)
      rw [← show d.toList.take (i + 2) = d.toList.take i ++ [.U, .D] from by
        rw [List.take_add_one, hD, Option.toList_some, List.take_add_one, hU,
          Option.toList_some, List.append_assoc]; rfl, List.take_append_drop]
    rw [hasShortUnit_def, hdecomp, equivUnits_add, equivUnits_add, equivUnits_nest]; simp

instance instDecidablePredHasShortUnit : DecidablePred HasShortUnit := fun d ↦
  decidable_of_iff
    (∃ i : Fin d.toList.length, d.toList[i.val]? = some .U ∧ d.toList[i.val + 1]? = some .D ∧
      (d.toList.take i.val).count .U = (d.toList.take i.val).count .D)
    ((hasShortUnit_iff_hasPeakOne d).trans
      ⟨fun ⟨i, hU, hD, h⟩ ↦ ⟨⟨i, by
        by_contra! hge; have hn := List.getElem?_eq_none hge; rw [hU] at hn; cases hn⟩, hU, hD, h⟩,
       fun ⟨i, h⟩ ↦ ⟨i.val, h⟩⟩).symm

/-- A Dyck word has a *special peak* if it has a peak of height `2`, i.e., an index `i` where step
`i` is `U`, step `i + 1` is `D`, and `(d.toList.take i).count .U = (d.toList.take i).count .D + 1`.
-/
def HasSpecialPeak (d : DyckWord) : Prop :=
  ∃ i : ℕ, d.toList[i]? = some .U ∧ d.toList[i + 1]? = some .D ∧
    (d.toList.take i).count .U = (d.toList.take i).count .D + 1

theorem hasSpecialPeak_def (d : DyckWord) :
    d.HasSpecialPeak ↔
      ∃ i : ℕ, d.toList[i]? = some .U ∧ d.toList[i + 1]? = some .D ∧
        (d.toList.take i).count .U = (d.toList.take i).count .D + 1 := Iff.rfl

instance instDecidablePredHasSpecialPeak : DecidablePred HasSpecialPeak := fun d ↦
  decidable_of_iff
    (∃ i : Fin d.toList.length, d.toList[i.val]? = some .U ∧ d.toList[i.val + 1]? = some .D ∧
      (d.toList.take i.val).count .U = (d.toList.take i.val).count .D + 1)
    ⟨fun ⟨i, h⟩ ↦ ⟨i.val, h⟩, fun ⟨i, hU, hD, h⟩ ↦ ⟨⟨i, by
      by_contra! hge; have hn := List.getElem?_eq_none hge; rw [hU] at hn; cases hn⟩, hU, hD, h⟩⟩

private lemma nest_peak_indices {d : DyckWord} {j : ℕ}
    (hU : d.nest.toList[j + 1]? = some .U) (hD : d.nest.toList[j + 2]? = some .D) :
    j + 1 < d.toList.length := by
  have h1 : (d.toList ++ [.D])[j]? = some .U := by simpa [nest] using hU
  have h2 : (d.toList ++ [.D])[j + 1]? = some .D := by simpa [nest] using hD
  have hle : j + 1 ≤ d.toList.length := by
    by_contra! hgt; rw [List.getElem?_eq_none (by simp; omega)] at h2; cases h2
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hne : d.toList ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at h1
    have hl : d.toList[j]'(by omega) = .D := by
      simp_rw [show j = d.toList.length - 1 by omega]
      rw [← List.getLast_eq_getElem hne]; exact getLast_eq_D d hne
    rw [hl] at h1; cases h1
  · exact hlt

/-- `d.nest` has a special peak (height `2`) if and only if `d` has a short unit (peak of
height `1`). -/
@[simp]
theorem hasSpecialPeak_nest_iff (d : DyckWord) : d.nest.HasSpecialPeak ↔ d.HasShortUnit := by
  rw [hasSpecialPeak_def, hasShortUnit_iff_hasPeakOne]
  have hlist : d.nest.toList = .U :: (d.toList ++ [.D]) := rfl
  have htake : ∀ j ≤ d.toList.length, d.nest.toList.take (j + 1) = .U :: d.toList.take j :=
    fun j hj ↦ by rw [hlist, List.take_succ_cons, List.take_append_of_le_length hj]
  refine ⟨fun ⟨i, hU, hD, hbal⟩ ↦ ?_, fun ⟨j, hU, hD, hbal⟩ ↦ ?_⟩
  · rcases i with _ | j
    · simp at hbal
    · have hj1 := nest_peak_indices hU hD
      rw [hlist, List.getElem?_cons_succ, List.getElem?_append_left (by omega)] at hU
      rw [hlist, List.getElem?_cons_succ, List.getElem?_append_left hj1] at hD
      rw [htake j (by omega), List.count_cons_self, List.count_cons_of_ne (by decide)] at hbal
      exact ⟨j, hU, hD, by omega⟩
  · have hj1 : j + 1 < d.toList.length := by
      by_contra! hge; have hn := List.getElem?_eq_none hge; rw [hD] at hn; cases hn
    refine ⟨j + 1, ?_, ?_, ?_⟩
    · rw [hlist, List.getElem?_cons_succ, List.getElem?_append_left (by omega), hU]
    · rw [hlist, List.getElem?_cons_succ, List.getElem?_append_left hj1, hD]
    · rw [htake j (by omega), List.count_cons_self, List.count_cons_of_ne (by decide), hbal]

/-- A Dyck word has a *special valley* if it has a valley of height `1`, i.e., an index `i` where
step `i` is `D`, step `i + 1` is `U`, and
`(d.toList.take (i + 1)).count .U = (d.toList.take (i + 1)).count .D + 1`. -/
def HasSpecialValley (d : DyckWord) : Prop :=
  ∃ i : ℕ, d.toList[i]? = some .D ∧ d.toList[i + 1]? = some .U ∧
    (d.toList.take (i + 1)).count .U = (d.toList.take (i + 1)).count .D + 1

theorem hasSpecialValley_def (d : DyckWord) :
    d.HasSpecialValley ↔
      ∃ i : ℕ, d.toList[i]? = some .D ∧ d.toList[i + 1]? = some .U ∧
        (d.toList.take (i + 1)).count .U = (d.toList.take (i + 1)).count .D + 1 := Iff.rfl

instance instDecidablePredHasSpecialValley : DecidablePred HasSpecialValley := fun d ↦
  decidable_of_iff
    (∃ i : Fin d.toList.length, d.toList[i.val]? = some .D ∧ d.toList[i.val + 1]? = some .U ∧
      (d.toList.take (i.val + 1)).count .U = (d.toList.take (i.val + 1)).count .D + 1)
    ⟨fun ⟨i, h⟩ ↦ ⟨i.val, h⟩, fun ⟨i, hD, h⟩ ↦ ⟨⟨i, by
      by_contra! hge; have hn := List.getElem?_eq_none hge; rw [hD] at hn; cases hn⟩, hD, h⟩⟩

/-! ### Fine-number recurrence for height-`1`-peak-free Dyck words -/

instance instFintypeSemilengthNoShort (n : ℕ) :
    Fintype {d : DyckWord // d.semilength = n ∧ ¬d.HasShortUnit} :=
  Fintype.ofEquiv _ (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun d : DyckWord ↦ d.semilength = n) (fun d ↦ ¬d.HasShortUnit))

/-- Number of Dyck words of semilength `n` having no short unit (no peak of height `1`), i.e., the
`n`-th Fine number. -/
def noShortDyckCount (n : ℕ) : ℕ :=
  Fintype.card {d : DyckWord // d.semilength = n ∧ ¬d.HasShortUnit}

theorem noShortDyckCount_def (n : ℕ) :
    noShortDyckCount n = Fintype.card {d : DyckWord // d.semilength = n ∧ ¬d.HasShortUnit} := rfl

@[simp] theorem noShortDyckCount_zero : noShortDyckCount 0 = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl, not_hasShortUnit_zero⟩,
    fun ⟨_, hd, _⟩ ↦ Subtype.ext (dyck_eq_zero_of_semilength_zero hd)⟩

@[simp] theorem noShortDyckCount_one : noShortDyckCount 1 = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨d, hd, hnot⟩ ↦ by
    have hne : d ≠ 0 := by rintro rfl; simp at hd
    have h1 := (semilength_insidePart_add_semilength_outsidePart_add_one hne).symm
    have hin := dyck_eq_zero_of_semilength_zero (by omega : d.insidePart.semilength = 0)
    have hout := dyck_eq_zero_of_semilength_zero (by omega : d.outsidePart.semilength = 0)
    have hs := nest_insidePart_add_outsidePart hne; rw [hin, hout, add_zero] at hs
    exact hnot (by rw [← hs, hasShortUnit_nest_iff])⟩

/-- Total semilength weight of a Dyck unit list. -/
def dyckUnitWeight (L : List DyckWord) : ℕ := (L.map fun u : DyckWord ↦ u.semilength + 1).sum

@[simp] private lemma semilength_fromUnits_eq (L : List DyckWord) :
    (fromUnits L).semilength = dyckUnitWeight L := semilength_fromUnits L

@[simp] private lemma dyckUnitWeight_nil : dyckUnitWeight [] = 0 := rfl

@[simp] private lemma dyckUnitWeight_cons (u : DyckWord) (L : List DyckWord) :
    dyckUnitWeight (u :: L) = (u.semilength + 1) + dyckUnitWeight L := rfl

@[simp] private lemma dyckUnitWeight_append (L₁ L₂ : List DyckWord) :
    dyckUnitWeight (L₁ ++ L₂) = dyckUnitWeight L₁ + dyckUnitWeight L₂ := by simp [dyckUnitWeight]

/-- Split a Dyck unit list at its first `0` entry into the prefix of nonzero units and the suffix
after that `0`. -/
def splitFirstZero : List DyckWord → List DyckWord × List DyckWord
  | [] => ([], [])
  | u :: t => if u = 0 then ([], t) else let res := splitFirstZero t; (u :: res.1, res.2)

theorem not_mem_splitFirstZero_fst (L : List DyckWord) :
    (0 : DyckWord) ∉ (splitFirstZero L).1 := by
  induction L with
  | nil => simp [splitFirstZero]
  | cons u t ih => by_cases hu : u = 0 <;> simp [splitFirstZero, hu, Ne.symm, ih]

private lemma splitFirstZero_spec {L : List DyckWord} (h : (0 : DyckWord) ∈ L) :
    L = (splitFirstZero L).1 ++ 0 :: (splitFirstZero L).2 := by
  induction L with
  | nil => simp at h
  | cons u t ih =>
    by_cases hu : u = 0
    · subst hu; simp [splitFirstZero]
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hu
      · rw [splitFirstZero, ite_eq_right hu]; dsimp only; rw [List.cons_append, ← ih h]

private lemma splitFirstZero_append_zero {L₁ L₂ : List DyckWord} (h₁ : (0 : DyckWord) ∉ L₁) :
    splitFirstZero (L₁ ++ 0 :: L₂) = (L₁, L₂) := by
  induction L₁ with
  | nil => simp [splitFirstZero]
  | cons u t ih =>
    have hu : u ≠ 0 := fun h ↦ h₁ (by simp [h])
    rw [List.cons_append, splitFirstZero, ite_eq_right hu, ih (fun h ↦ h₁ (by simp [h]))]

@[simp] private lemma dyckUnitWeight_equivUnits (d : DyckWord) :
    dyckUnitWeight (equivUnits d) = d.semilength := by
  rw [← semilength_fromUnits_eq, fromUnits_equivUnits]

/-- Equivalence between Dyck words of semilength `n` and Dyck unit lists of total weight `n`. -/
def dyckWordEquivUnitList (n : ℕ) :
    {d : DyckWord // d.semilength = n} ≃ {L : List DyckWord // dyckUnitWeight L = n} :=
  ⟨fun d ↦ ⟨equivUnits d.1, by simp [d.2]⟩, fun L ↦ ⟨fromUnits L.1, by simp [L.2]⟩,
    fun d ↦ by ext1; simp, fun L ↦ by ext1; simp⟩

/-- Equivalence between height-`1`-peak-free Dyck words of semilength `n` and `0`-free Dyck unit
lists of total weight `n`. -/
def dyckNoShortUnitListEquiv (n : ℕ) :
    {d : DyckWord // d.semilength = n ∧ ¬d.HasShortUnit} ≃
      {L : List DyckWord // dyckUnitWeight L = n ∧ (0 : DyckWord) ∉ L} :=
  ⟨fun d ↦ ⟨equivUnits d.1, by simp [d.2.1], d.2.2⟩,
    fun L ↦ ⟨fromUnits L.1, by simp [L.2.1], by simpa [HasShortUnit] using L.2.2⟩,
    fun d ↦ by ext1; simp, fun L ↦ by ext1; simp⟩

/-- Explicit 3-way partition bijection on Dyck words of semilength `n + 1` according to whether `d`
has no short unit, ends with its first short unit `0.nest`, or has a nonempty suffix after its
first short unit. -/
def dyckNoShortSplitEquiv (n : ℕ) :
    {d : DyckWord // d.semilength = n + 1} ≃
      {d : DyckWord // d.semilength = n + 1 ∧ ¬d.HasShortUnit} ⊕
        ({d : DyckWord // d.semilength = n ∧ ¬d.HasShortUnit} ⊕
          {d : DyckWord // d.semilength = n + 1 ∧ ¬d.HasShortUnit}) :=
  (dyckWordEquivUnitList (n + 1)).trans <|
    ({ toFun := fun L ↦
        if h0 : (0 : DyckWord) ∉ L.1 then Sum.inl ⟨L.1, L.2, h0⟩
        else
          let res := splitFirstZero L.1
          match h2 : res.2 with
          | [] => Sum.inr (Sum.inl ⟨res.1, by
            have hw := L.2; nth_rw 1 [splitFirstZero_spec (not_not.mp h0), h2] at hw
            dsimp only [res] at hw ⊢; simp at hw ⊢; omega, not_mem_splitFirstZero_fst L.1⟩)
          | u :: t =>
            let v := fromUnits (u :: t)
            Sum.inr (Sum.inr ⟨res.1 ++ [v], by
              have hw := L.2; nth_rw 1 [splitFirstZero_spec (not_not.mp h0), h2] at hw
              dsimp only [res, v] at hw ⊢; simp at hw ⊢; omega,
              fun hm ↦ by
                rcases List.mem_append.mp hm with hm | hm
                · exact not_mem_splitFirstZero_fst L.1 hm
                · rw [List.mem_singleton] at hm
                  have hl := congrArg DyckWord.toList hm.symm
                  change (DyckStep.U :: (u.toList ++ [DyckStep.D])) ++
                    (fromUnits t).toList = [] at hl
                  simp at hl⟩)
       invFun := Sum.elim (fun L ↦ ⟨L.1, L.2.1⟩) <| Sum.elim
        (fun L₁ ↦ ⟨L₁.1 ++ [0], by simp [L₁.2.1]⟩)
        (fun L' ↦
          have hne : L'.1 ≠ [] := by intro h; have hw := L'.2.1; rw [h] at hw; simp at hw
          ⟨L'.1.dropLast ++ 0 :: equivUnits (L'.1.getLast hne), by
            have hw := L'.2.1; nth_rw 1 [(List.dropLast_append_getLast hne).symm] at hw
            simp at hw ⊢; omega⟩)
       left_inv := fun L ↦ by
        ext1; dsimp only [Sum.elim]; by_cases h0 : (0 : DyckWord) ∉ L.1
        · simp [h0]
        · simp only [h0, ↓reduceDIte]; have hd := splitFirstZero_spec (not_not.mp h0)
          split <;> rename_i h2
          · simpa [h2] using hd.symm
          · simp only [List.dropLast_concat, List.getLast_concat, equivUnits_fromUnits]
            rw [← h2]; exact hd.symm
       right_inv := fun
        | Sum.inl ⟨L, hW, h0⟩ => by dsimp only [Sum.elim]; simp [h0]
        | Sum.inr (Sum.inl ⟨L₁, hW₁, hnot0⟩) => by
          dsimp only [Sum.elim]; rw [dite_eq_right (by simp)]
          have hsp : splitFirstZero (L₁ ++ [0]) = (L₁, []) := splitFirstZero_append_zero hnot0
          split <;> rename_i h2
          · refine congrArg
              (fun z : {L : List DyckWord // dyckUnitWeight L = n ∧ (0 : DyckWord) ∉ L} ↦
                Sum.inr (Sum.inl z)) (Subtype.ext ?_)
            dsimp only; rw [hsp]
          · rw [hsp] at h2; cases h2
        | Sum.inr (Sum.inr ⟨L', hW', hnot0⟩) => by
          have hne : L' ≠ [] := by intro h; have hw := hW'; rw [h] at hw; simp at hw
          have hL₁ : (0 : DyckWord) ∉ L'.dropLast := fun h ↦ hnot0 (List.mem_of_mem_dropLast h)
          have hunits_ne : equivUnits (L'.getLast hne) ≠ [] := fun hn ↦ hnot0 <| by
            have h0 : L'.getLast hne = 0 := by simpa using congrArg fromUnits hn
            exact h0 ▸ List.getLast_mem hne
          obtain ⟨u, t, hut⟩ := List.exists_cons_of_ne_nil hunits_ne
          have hsp : splitFirstZero (L'.dropLast ++ 0 :: equivUnits (L'.getLast hne)) =
              (L'.dropLast, u :: t) := by rw [splitFirstZero_append_zero hL₁, hut]
          dsimp only [Sum.elim]; rw [dite_eq_right (by simp)]
          split <;> rename_i h2
          · rw [hsp] at h2; cases h2
          · rw [hsp] at h2; cases h2
            refine congrArg
              (fun z : {L : List DyckWord // dyckUnitWeight L = n + 1 ∧ (0 : DyckWord) ∉ L} ↦
                Sum.inr (Sum.inr z)) (Subtype.ext ?_)
            dsimp only; rw [hsp, ← hut, fromUnits_equivUnits, List.dropLast_append_getLast hne] } :
      {L : List DyckWord // dyckUnitWeight L = n + 1} ≃
        {L : List DyckWord // dyckUnitWeight L = n + 1 ∧ (0 : DyckWord) ∉ L} ⊕
          ({L : List DyckWord // dyckUnitWeight L = n ∧ (0 : DyckWord) ∉ L} ⊕
            {L : List DyckWord // dyckUnitWeight L = n + 1 ∧ (0 : DyckWord) ∉ L})).trans <|
      Equiv.sumCongr (dyckNoShortUnitListEquiv (n + 1)).symm <|
        Equiv.sumCongr (dyckNoShortUnitListEquiv n).symm (dyckNoShortUnitListEquiv (n + 1)).symm

/-- Fine-number recurrence `2 * F_{n+1} + F_n = C_{n+1}` for height-`1`-peak-free Dyck words. -/
theorem two_mul_noShortDyckCount_add (n : ℕ) :
    2 * noShortDyckCount (n + 1) + noShortDyckCount n = catalan (n + 1) := by
  have hcard := Fintype.card_congr (dyckNoShortSplitEquiv n)
  rw [card_dyckWord_semilength_eq_catalan (n + 1), Fintype.card_sum, Fintype.card_sum] at hcard
  change catalan (n + 1) =
    noShortDyckCount (n + 1) + (noShortDyckCount n + noShortDyckCount (n + 1)) at hcard; omega

/-! ### Dyck return-count enumeration and formal power series -/

instance instFintypeSemilengthReturnCount (N j : ℕ) :
    Fintype {d : DyckWord // d.semilength = N ∧ (equivUnits d).length = j} :=
  Fintype.ofEquiv _ (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun d : DyckWord ↦ d.semilength = N) (fun d ↦ (equivUnits d).length = j))

/-- Number of Dyck words of semilength `N` having `j` returns to ground level (i.e., `j`
primitive units). -/
def dyckReturnCount (N j : ℕ) : ℕ :=
  Fintype.card {d : DyckWord // d.semilength = N ∧ (DyckWord.equivUnits d).length = j}

theorem dyckReturnCount_def (N j : ℕ) : dyckReturnCount N j =
    Fintype.card {d : DyckWord // d.semilength = N ∧ (DyckWord.equivUnits d).length = j} := rfl

private lemma dyckReturnCount_zero_right (N : ℕ) :
    dyckReturnCount N 0 = if N = 0 then 1 else 0 := by
  rcases N with _ | m
  · exact Fintype.card_eq_one_iff.mpr
      ⟨⟨0, rfl, by simp⟩, fun ⟨_, hd, _⟩ ↦ Subtype.ext (dyck_eq_zero_of_semilength_zero hd)⟩
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨d, hd, hl⟩ ↦ by
      rw [List.length_eq_zero_iff] at hl; have hd0 : d = 0 := by simpa using congrArg fromUnits hl
      subst hd0; simp at hd⟩

private lemma dyckReturnCount_zero_succ (j : ℕ) : dyckReturnCount 0 (j + 1) = 0 :=
  Fintype.card_eq_zero_iff.mpr
    ⟨fun ⟨_, hd, hlen⟩ ↦ by obtain rfl := dyck_eq_zero_of_semilength_zero hd; simp at hlen⟩

private lemma dyckReturnSigma_ext {m j : ℕ} {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {hp₁ : (x₁, y₁) ∈ Finset.antidiagonal m} {hp₂ : (x₂, y₂) ∈ Finset.antidiagonal m}
    {a₁ : {z : DyckWord // z.semilength = x₁ ∧ (equivUnits z).length = j}}
    {a₂ : {z : DyckWord // z.semilength = x₂ ∧ (equivUnits z).length = j}} (ha : a₁.1 = a₂.1)
    {b₁ : {w : DyckWord // w.semilength = y₁}}
    {b₂ : {w : DyckWord // w.semilength = y₂}} (hb : b₁.1 = b₂.1) :
    (⟨⟨(x₁, y₁), hp₁⟩, (a₁, b₁)⟩ : Σ p : Finset.antidiagonal m,
      {z : DyckWord // z.semilength = p.1.1 ∧ (equivUnits z).length = j} ×
        {w : DyckWord // w.semilength = p.1.2}) = ⟨⟨(x₂, y₂), hp₂⟩, (a₂, b₂)⟩ := by
  cases hx; cases hy; cases a₁; cases a₂; cases b₁; cases b₂; subst ha hb; rfl

private def dyckReturnSuccEquiv (m j : ℕ) :
    {d : DyckWord // d.semilength = m + 1 ∧ (equivUnits d).length = j + 1} ≃
      Σ x : Finset.antidiagonal m,
        {d' : DyckWord // d'.semilength = x.1.1 ∧ (equivUnits d').length = j} ×
          {u : DyckWord // u.semilength = x.1.2} where
  toFun d :=
    have hne : equivUnits d.1 ≠ [] := fun hn ↦ by
      have hl := d.2.2; rw [hn, List.length_nil] at hl; cases hl
    let u := (equivUnits d.1).getLast hne; let d' := fromUnits (equivUnits d.1).dropLast
    have hd_eq : d.1 = d' + u.nest := by
      simpa [d', u] using congrArg fromUnits (List.dropLast_append_getLast hne).symm
    have hmem : (d'.semilength, u.semilength) ∈ Finset.antidiagonal m := by
      rw [Finset.mem_antidiagonal]
      have hs := congrArg semilength hd_eq; rw [semilength_add, semilength_nest, d.2.1] at hs; omega
    ⟨⟨(d'.semilength, u.semilength), hmem⟩, (⟨d', rfl, by simp [d', d.2.2]⟩, ⟨u, rfl⟩)⟩
  invFun
    | ⟨⟨p, hp⟩, (⟨d', hd'1, hd'2⟩, ⟨u, hu⟩)⟩ =>
      ⟨d' + u.nest, by
        have hp' : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
        rw [semilength_add, semilength_nest, hd'1, hu]; exact congrArg (· + 1) hp', by simp [hd'2]⟩
  left_inv d := by
    ext1; have hne : equivUnits d.1 ≠ [] := fun hn ↦ by
      have hl := d.2.2; rw [hn, List.length_nil] at hl; cases hl
    simpa using (congrArg fromUnits (List.dropLast_append_getLast hne))
  right_inv
    | ⟨⟨⟨a, b⟩, hp⟩, (⟨d', hd'1, hd'2⟩, ⟨u, hu⟩)⟩ => by
      dsimp only at hd'1 hu; subst hd'1 hu
      have hd_eq : fromUnits (equivUnits (d' + u.nest)).dropLast = d' := by simp
      have h1 : equivUnits (d' + u.nest) = equivUnits d' ++ [u] := by simp
      have hu_eq : (equivUnits (d' + u.nest)).getLast (by simp) = u :=
        (List.getLast_congr (by simp) (by simp) h1).trans List.getLast_concat
      exact dyckReturnSigma_ext (congrArg semilength hd_eq) (congrArg semilength hu_eq) hd_eq hu_eq

private lemma dyckReturnCount_succ_succ (m j : ℕ) :
    dyckReturnCount (m + 1) (j + 1) =
      ∑ x ∈ Finset.antidiagonal m, dyckReturnCount x.1 j * catalan x.2 := by
  rw [dyckReturnCount_def, Fintype.card_congr (dyckReturnSuccEquiv m j), Fintype.card_sigma]
  simp_rw [Fintype.card_prod, dyckReturnCount_def, card_dyckWord_semilength_eq_catalan]
  exact Finset.sum_coe_sort (Finset.antidiagonal m)
    (fun x ↦ Fintype.card {d' : DyckWord // d'.semilength = x.1 ∧ (equivUnits d').length = j} *
      catalan x.2)

/-- Generating function for Dyck words by semilength `N` and return count `j` over any
commutative ring `R`:
`∑_{N ≥ 0} dyckReturnCount N j * X^N = (X * C(X))^j`. -/
theorem powerSeries_dyckReturnCount {R : Type*} [CommRing R] (j : ℕ) :
    PowerSeries.mk (fun N ↦ (dyckReturnCount N j : R)) =
      (PowerSeries.X * PowerSeries.catalanSeries.map (Nat.castRingHom R)) ^ j := by
  induction j with
  | zero =>
    ext N; rw [pow_zero, PowerSeries.coeff_mk, PowerSeries.coeff_one, dyckReturnCount_zero_right]
    split_ifs <;> simp
  | succ j ih =>
    have hpow : (PowerSeries.X * PowerSeries.catalanSeries.map (Nat.castRingHom R)) ^ (j + 1) =
        PowerSeries.X * ((PowerSeries.X * PowerSeries.catalanSeries.map (Nat.castRingHom R)) ^ j *
          PowerSeries.catalanSeries.map (Nat.castRingHom R)) := by ring
    rw [hpow]; ext N; rw [PowerSeries.coeff_mk]
    rcases N with _ | m
    · rw [dyckReturnCount_zero_succ, Nat.cast_zero, PowerSeries.coeff_zero_X_mul]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, ← ih, dyckReturnCount_succ_succ,
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [PowerSeries.catalanSeries_coeff]

end DyckWord

namespace DyckWord

private lemma catalan_two_eq : catalan 2 = 2 := by
  rw [catalan_succ, Fin.sum_univ_two]; simp [catalan_one]

/-- Exact count `F_2 = 1` of height-`1`-peak-free Dyck words of semilength `2`. -/
theorem noShortDyckCount_two : noShortDyckCount 2 = 1 := by
  have h := two_mul_noShortDyckCount_add 1; rw [noShortDyckCount_one, catalan_two_eq] at h
  rw [show noShortDyckCount (1 + 1) = noShortDyckCount 2 from rfl] at h; omega

/-- Exact count `F_3 = 2` of height-`1`-peak-free Dyck words of semilength `3`. -/
theorem noShortDyckCount_three : noShortDyckCount 3 = 2 := by
  have h := two_mul_noShortDyckCount_add 2
  have hc3 : catalan 3 = 5 := by
    rw [catalan_succ, Fin.sum_univ_three]; simp [catalan_one, catalan_two_eq]
  rw [noShortDyckCount_two, hc3] at h
  rw [show noShortDyckCount (2 + 1) = noShortDyckCount 3 from rfl] at h; omega

/-- Concrete witnesses for height-`1`-peak-free and short-unit Dyck words of semilength `3`. -/
theorem exists_noShortDyck_three_witnesses :
    ∃ d₁ d₂ d₃ : DyckWord, d₁.semilength = 3 ∧ ¬d₁.HasShortUnit ∧ d₂.semilength = 3 ∧
      ¬d₂.HasShortUnit ∧ d₁ ≠ d₂ ∧ d₃.semilength = 3 ∧ d₃.HasShortUnit :=
  ⟨(0 : DyckWord).nest.nest.nest, ((0 : DyckWord).nest + (0 : DyckWord).nest).nest,
    (0 : DyckWord).nest + (0 : DyckWord).nest.nest, by decide, by simp, by decide, by simp,
    by decide, by decide, by simp⟩

/-- Concrete witnesses for special peaks and special valleys. -/
theorem exists_specialPeak_and_specialValley_witnesses :
    ∃ dPeak dNoPeak dVal dNoVal : DyckWord, dPeak.HasSpecialPeak ∧
      ¬dNoPeak.HasSpecialPeak ∧ dVal.HasSpecialValley ∧ ¬dNoVal.HasSpecialValley :=
  ⟨(0 : DyckWord).nest.nest, (0 : DyckWord).nest, ((0 : DyckWord).nest + (0 : DyckWord).nest).nest,
    (0 : DyckWord).nest, by simp, by simp, ⟨2, by decide⟩, by decide⟩

private lemma dyckReturnCount_one_right (m : ℕ) : dyckReturnCount (m + 1) 1 = catalan m := by
  rw [dyckReturnCount_succ_succ]; simp_rw [dyckReturnCount_zero_right]
  refine (Finset.sum_eq_single (0, m) (fun ⟨a, b⟩ hab hne ↦ ?_) (fun h ↦ by simp at h)).trans
    (by simp)
  rw [Finset.mem_antidiagonal] at hab
  simp [show a ≠ 0 from fun h0 ↦ hne (by ext <;> simp [h0]; omega)]

/-- Exact count `dyckReturnCount 3 2 = 2` of Dyck words of semilength `3` with `2` returns. -/
theorem dyckReturnCount_three_two : dyckReturnCount 3 2 = 2 := by
  rw [dyckReturnCount_succ_succ, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp [dyckReturnCount_zero_succ 0, dyckReturnCount_one_right 0, dyckReturnCount_one_right 1]

/-- Concrete witnesses exhibiting the two distinct Dyck words of semilength `3` with `2` returns. -/
theorem exists_dyckReturn_three_two_witnesses : ∃ d₁ d₂ : DyckWord, d₁.semilength = 3 ∧
    (equivUnits d₁).length = 2 ∧ d₂.semilength = 3 ∧ (equivUnits d₂).length = 2 ∧ d₁ ≠ d₂ :=
  ⟨(0 : DyckWord).nest + (0 : DyckWord).nest.nest, (0 : DyckWord).nest.nest + (0 : DyckWord).nest,
    by decide, by simp, by decide, by simp, by decide⟩

end DyckWord

namespace DyckWord

/-- The number of height-`1`-peak-free (short-unit-free) Dyck words of semilength `n` equals
the `n`-th Fine number `PaperLib.Nat.fineNumber n`. -/
theorem card_noShortDyck_eq_fineNumber (n : ℕ) :
    noShortDyckCount n = PaperLib.Nat.fineNumber n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hdyck := two_mul_noShortDyckCount_add m
    have hfine := PaperLib.Nat.two_mul_fineNumber_succ_add m
    rw [ih] at hdyck
    omega

end DyckWord

namespace Matrix

/-- Determinant of the unit-superdiagonal lower Hessenberg–Toeplitz matrix with lower-triangular
entries `C_{i - j}`: over any commutative ring `R`, for `1 ≤ n`,
`(unitHessenbergToeplitz (fun k ↦ (catalan (k - 1) : R)) n).det =
  (-1 : R) ^ (n - 1) * (PaperLib.Nat.fineNumber (n - 1) : R)`. -/
theorem det_unitHessenbergToeplitz_catalan_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (unitHessenbergToeplitz (fun k ↦ (catalan (k - 1) : R)) n).det =
      (-1 : R) ^ (n - 1) * (PaperLib.Nat.fineNumber (n - 1) : R) := by
  let a : ℕ → R := fun k ↦ (catalan (k - 1) : R)
  let D : PowerSeries R := PowerSeries.mk fun m ↦ (unitHessenbergToeplitz a m).det
  let g : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else (-1 : R) ^ (m - 1) * a m
  let C_R : PowerSeries R := PowerSeries.catalanSeries.map (Nat.castRingHom R)
  let σ : PowerSeries R →+* PowerSeries R := PowerSeries.rescale (-1 : R)
  let E : PowerSeries R := σ (1 - PowerSeries.X * PaperLib.PowerSeries.fineSeries R)
  have hD : D * (1 - g) = 1 := by
    simpa [unitHessenbergToeplitz_def, D, g] using
      PowerSeries.mk_det_hessenbergToeplitz_mul_eq_one (1 : R) a
  have hg : 1 - g = σ (1 + PowerSeries.X * C_R) := by
    ext m
    rw [map_sub (PowerSeries.coeff m) 1 g, PowerSeries.coeff_one, PowerSeries.coeff_mk]
    dsimp only [σ]
    rw [PowerSeries.coeff_rescale]
    cases m with
    | zero => simp
    | succ k =>
      have hC : PowerSeries.coeff k C_R = (catalan k : R) := by simp [C_R]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_sub, map_add,
        PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul, hC, a]
      rw [pow_succ']
      ring
  have hE : E * (1 - g) = 1 := by
    rw [hg, ← map_mul]
    have hfine :
        (1 - PowerSeries.X * PaperLib.PowerSeries.fineSeries R) * (1 + PowerSeries.X * C_R) =
          1 := by
      have h := PaperLib.PowerSeries.one_add_X_mul_catalanSeries_mul_fineSeries R
      linear_combination -PowerSeries.X * h
    rw [hfine, map_one]
  have hDE : D = E := by
    calc
      D = D * (E * (1 - g)) := by rw [hE, mul_one]
      _ = D * ((1 - g) * E) := by rw [mul_comm E (1 - g)]
      _ = (D * (1 - g)) * E := (mul_assoc D (1 - g) E).symm
      _ = E := by rw [hD, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) hDE
  rcases n with _ | m
  · exact absurd hn (by decide)
  · rw [PowerSeries.coeff_mk] at hcoeff
    dsimp only [E, σ] at hcoeff
    rw [PowerSeries.coeff_rescale] at hcoeff
    have hsub :
        PowerSeries.coeff (m + 1) (1 - PowerSeries.X * PaperLib.PowerSeries.fineSeries R) =
          -(PaperLib.Nat.fineNumber m : R) := by
      rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        PowerSeries.coeff_succ_X_mul, PaperLib.PowerSeries.coeff_fineSeries, zero_sub]
    rw [hsub, pow_succ'] at hcoeff
    rw [Nat.add_sub_cancel]
    exact hcoeff.trans (by ring)

/-- **Deutsch's Fine–Catalan determinant formula**: over any commutative ring `R`, for `1 ≤ n`,
`(PaperLib.Nat.fineNumber (n - 1) : R) =
  (-1 : R) ^ (n - 1) * (unitHessenbergToeplitz (fun k ↦ (catalan (k - 1) : R)) n).det`. -/
theorem fineNumber_eq_det_unitHessenbergToeplitz_catalan {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    (PaperLib.Nat.fineNumber (n - 1) : R) =
      (-1 : R) ^ (n - 1) *
        (unitHessenbergToeplitz (fun k ↦ (catalan (k - 1) : R)) n).det := by
  rw [det_unitHessenbergToeplitz_catalan_eq hn, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Concrete witness for Deutsch's Fine–Catalan determinant at `n = 4` (`f_3 = 2`) and `n = 2`
(`f_1 = 0`) over `ℤ`. -/
theorem det_unitHessenbergToeplitz_catalan_witness :
    (-1 : ℤ) ^ 3 *
        (unitHessenbergToeplitz (fun k ↦ (catalan (k - 1) : ℤ)) 4).det = 2 ∧
      (-1 : ℤ) ^ 1 *
        (unitHessenbergToeplitz (fun k ↦ (catalan (k - 1) : ℤ)) 2).det = 0 := by
  have h4 := (fineNumber_eq_det_unitHessenbergToeplitz_catalan (R := ℤ) (n := 4)
    (by decide)).symm
  have h2 := (fineNumber_eq_det_unitHessenbergToeplitz_catalan (R := ℤ) (n := 2)
    (by decide)).symm
  rw [PaperLib.Nat.fineNumber_three] at h4
  rw [PaperLib.Nat.fineNumber_one] at h2
  exact ⟨by simpa using h4, by simpa using h2⟩

end Matrix
