module

public import PaperLib.Combinatorics.Words.EditDistance
public import PaperLib.InformationTheory.Coding.AlonDeletionCode
public import PaperLib.InformationTheory.Coding.Insdel
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized Varshamov–Tenengolts Codes and Single-Edit Correction

This module develops the general-modulus binary Varshamov–Tenengolts codes
$VT_a(m; k) = \{x \in \mathbb{F}_2^k : \sum_{i=1}^k i x_i \equiv a \pmod m\}$ for arbitrary
moduli $m \ge k + 1$, extending `TauCeti.vtCode` ($m = k + 1$) to single-edit uniqueness
($m \ge 2 k$), the single-deletion plus single-insertion characterization, the non-constant
pigeonhole cardinality bound, and concrete positive and sharpness witnesses.

## Main declarations

* `CodingTheory.vtCodeMod`, `CodingTheory.mem_vtCodeMod_iff`,
  `CodingTheory.vtCodeMod_succ_eq_vtCode`: general-modulus VT code $VT_a(m; k)$ and equality
  with `TauCeti.vtCode k a` at $m = k + 1$.
* `CodingTheory.flipWord`, `CodingTheory.vtSyndrome_flipWord`,
  `CodingTheory.flipWord_mem_vtCodeMod_iff`: coordinatewise binary complementation and its
  exact syndrome involution.
* `CodingTheory.vtCodeMod_single_deletion_unique`, `CodingTheory.isDeletionCode_vtCodeMod`,
  `CodingTheory.isInsdelCorrecting_vtCodeMod`, `CodingTheory.vtCodeMod_single_insdel_unique`:
  Levenshtein single-deletion and single-insdel correction whenever $k + 1 \le m$.
* `CodingTheory.vtCodeMod_del_ins_eq_iff`: if $u \in VT_a(m; k)$ with $k + 1 \le m$ and $v$
  is obtained from $u$ by two insdel steps (in particular one deletion and one insertion), then
  $v \in VT_a(m; k) \iff v = u$.
* `CodingTheory.vtCodeMod_single_edit_unique`: Levenshtein single-edit uniqueness for
  $VT_a(m; k)$ whenever $2 k \le m$.
* `CodingTheory.exists_vtCodeMod_nonconst_card_ge`: pigeonhole lower bound
  $m \cdot |VT_a(m; k) \setminus \{0^k, 1^k\}| \ge 2^k - 2$.
* `CodingTheory.vtCodeMod_edit_witness_k3`, `CodingTheory.vtCodeMod_sub_sharpness_k2`:
  concrete single-edit uniqueness witness at $m = 2 k$ and single-substitution collision at
  $m = k + 1$.
-/

public section

open scoped List Finset

namespace CodingTheory

section GeneralizedVTDefs

/-- Generalized Varshamov–Tenengolts code
$VT_a(m; k) \subseteq (\mathrm{Fin}\,k \to \mathbb{Z}_2)$ consisting of length-$k$ binary words
whose first-order VT syndrome is congruent to $a$ modulo $m$. -/
@[expose] def vtCodeMod (m k : ℕ) (a : ZMod m) : Set (Fin k → ZMod 2) :=
  {x | (TauCeti.vtSyndrome 1 x : ZMod m) = a}

/-- Definitional characterization of membership in `CodingTheory.vtCodeMod`. -/
theorem vtCodeMod_def (m k : ℕ) (a : ZMod m) :
    vtCodeMod m k a = {x | (TauCeti.vtSyndrome 1 x : ZMod m) = a} :=
  rfl

@[simp, grind =]
theorem mem_vtCodeMod_iff {m k : ℕ} (a : ZMod m) (x : Fin k → ZMod 2) :
    x ∈ vtCodeMod m k a ↔ (TauCeti.vtSyndrome 1 x : ZMod m) = a :=
  Iff.rfl

/-- At $m = k + 1$, `CodingTheory.vtCodeMod (k + 1) k a` coincides with `TauCeti.vtCode k a`. -/
theorem vtCodeMod_succ_eq_vtCode (k : ℕ) (a : ZMod (k + 1)) :
    vtCodeMod (k + 1) k a = TauCeti.vtCode k a :=
  rfl

/-- Coordinatewise binary complementation $x_i \mapsto x_i + 1$ on
$\mathrm{Fin}\,k \to \mathbb{Z}_2$. -/
@[expose] def flipWord {k : ℕ} (x : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ x i + 1

theorem flipWord_def {k : ℕ} (x : Fin k → ZMod 2) :
    flipWord x = fun i ↦ x i + 1 :=
  rfl

@[simp, grind =]
theorem flipWord_apply {k : ℕ} (x : Fin k → ZMod 2) (i : Fin k) :
    flipWord x i = x i + 1 :=
  rfl

@[simp]
theorem flipWord_flipWord {k : ℕ} (x : Fin k → ZMod 2) :
    flipWord (flipWord x) = x := by
  ext i
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [flipWord_apply, add_assoc, htwo, add_zero]

theorem flipWord_injective {k : ℕ} : Function.Injective (flipWord (k := k)) :=
  Function.Involutive.injective flipWord_flipWord

private lemma zmod2_val_add_one (b : ZMod 2) : (b + 1).val = 1 - b.val := by
  fin_cases b <;> decide

private lemma zmod2_val_le_one (b : ZMod 2) : b.val ≤ 1 := by
  fin_cases b <;> decide

/-- Exact first-order VT syndrome complementation law:
`vtSyndrome 1 (flipWord x) + vtSyndrome 1 x = ∑ i : Fin k, (i.val + 1)`. -/
theorem vtSyndrome_flipWord_add {k : ℕ} (x : Fin k → ZMod 2) :
    TauCeti.vtSyndrome 1 (flipWord x) + TauCeti.vtSyndrome 1 x =
      ∑ i : Fin k, (i.val + 1) := by
  rw [TauCeti.vtSyndrome_one_eq, TauCeti.vtSyndrome_one_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [flipWord_apply, zmod2_val_add_one, ← mul_add, Nat.sub_add_cancel (zmod2_val_le_one (x i)),
    mul_one]

/-- Closed-form sum of weights $\sum_{i : \mathrm{Fin}\,k} (i + 1) = k(k + 1)/2$. -/
theorem sum_fin_succ_eq (k : ℕ) :
    (∑ i : Fin k, (i.val + 1)) = k * (k + 1) / 2 := by
  have h2 : 2 * ∑ i : Fin k, (i.val + 1) = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  omega

/-- Exact complementation law in terms of $k(k + 1)/2$. -/
theorem vtSyndrome_flipWord {k : ℕ} (x : Fin k → ZMod 2) :
    TauCeti.vtSyndrome 1 (flipWord x) + TauCeti.vtSyndrome 1 x = k * (k + 1) / 2 :=
  (vtSyndrome_flipWord_add x).trans (sum_fin_succ_eq k)

/-- Binary complementation maps $VT_a(m; k)$ bijectively onto $VT_{k(k+1)/2 - a}(m; k)$. -/
theorem flipWord_mem_vtCodeMod_iff {m k : ℕ} (a : ZMod m) (x : Fin k → ZMod 2) :
    flipWord x ∈ vtCodeMod m k (((k * (k + 1) / 2 : ℕ) : ZMod m) - a) ↔
      x ∈ vtCodeMod m k a := by
  simp only [mem_vtCodeMod_iff]
  have h := congrArg (Nat.cast (R := ZMod m)) (vtSyndrome_flipWord x)
  push_cast at h
  constructor <;> intro hx
  · have h1 : ((TauCeti.vtSyndrome 1 (flipWord x) : ZMod m) +
        (TauCeti.vtSyndrome 1 x : ZMod m)) - (TauCeti.vtSyndrome 1 (flipWord x) : ZMod m) =
        ((k * (k + 1) / 2 : ℕ) : ZMod m) - (((k * (k + 1) / 2 : ℕ) : ZMod m) - a) := by
      rw [h, hx]
    simpa [add_sub_cancel_left] using h1
  · have h1 : ((TauCeti.vtSyndrome 1 (flipWord x) : ZMod m) +
        (TauCeti.vtSyndrome 1 x : ZMod m)) - (TauCeti.vtSyndrome 1 x : ZMod m) =
        ((k * (k + 1) / 2 : ℕ) : ZMod m) - a := by
      rw [h, hx]
    simpa [add_sub_cancel_right] using h1

end GeneralizedVTDefs

/-! ### Single-deletion, single-insdel, and single-edit uniqueness -/

section GeneralizedVTUniqueness

private lemma sum_ite_le_succAbove' {m : ℕ} (z : Fin (m + 1) → ZMod 2) (d i : Fin (m + 1)) :
    (∑ k : Fin (m + 1), if i ≤ k then ((z k).val : ℤ) else 0) =
      (∑ j : Fin m, if (if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1)
        then ((z (d.succAbove j)).val : ℤ) else 0) +
      (if i ≤ d then ((z d).val : ℤ) else 0) := by
  have hsplit := Fin.sum_univ_succAbove
    (fun k : Fin (m + 1) ↦ if i ≤ k then ((z k).val : ℤ) else 0) d
  rw [hsplit, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : i ≤ d.succAbove j ↔ if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1 := by
    split_ifs with hid
    · constructor
      · intro h
        by_contra hlt
        rw [not_le] at hlt
        have h1 : j.castSucc < d := (Fin.lt_def.mpr hlt).trans_le hid
        rw [Fin.succAbove_of_castSucc_lt _ _ h1] at h
        exact absurd h (not_le_of_gt (Fin.lt_def.mpr hlt))
      · intro h
        by_cases hjd : j.castSucc < d
        · rw [Fin.succAbove_of_castSucc_lt _ _ hjd]; exact Fin.le_def.mpr h
        · rw [not_lt] at hjd
          rw [Fin.succAbove_of_le_castSucc _ _ hjd]
          exact Fin.le_def.mpr (by simp; omega)
    · rw [not_le] at hid
      constructor
      · intro h
        have hle : d.succAbove j ≤ j.succ := by
          by_cases hjd : j.castSucc < d
          · rw [Fin.succAbove_of_castSucc_lt _ _ hjd]; exact (Fin.castSucc_lt_succ (i := j)).le
          · rw [not_lt] at hjd; rw [Fin.succAbove_of_le_castSucc _ _ hjd]
        exact Fin.le_def.mp (h.trans hle)
      · intro h
        have hlt : d < j.succ := hid.trans_le (Fin.le_def.mpr h)
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.mpr hlt)]
        exact Fin.le_def.mpr h
  simp only [hiff]

private lemma tailWeightDiff_deleteAt_of_le' {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ d₂ : Fin (m + 1)} (hd : d₁ ≤ d₂)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    (∀ i : Fin (m + 1), i ≤ d₁ →
      TauCeti.tailWeightDiff x x' i = ((x d₁).val : ℤ) - ((x' d₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ →
      TauCeti.tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₂ < i →
      TauCeti.tailWeightDiff x x' i = 0) := by
  have hy : ∀ j : Fin m, ((x (d₁.succAbove j)).val : ℤ) = ((x' (d₂.succAbove j)).val : ℤ) := by
    intro j
    have hj := congrFun hdel j
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hj
    rw [hj]
  have htail_sub : ∀ i : Fin (m + 1),
      TauCeti.tailWeightDiff x x' i =
        (∑ k : Fin (m + 1), if i ≤ k then ((x k).val : ℤ) else 0) -
        (∑ k : Fin (m + 1), if i ≤ k then ((x' k).val : ℤ) else 0) := by
    intro i
    rw [TauCeti.tailWeightDiff_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  refine ⟨fun i hi1 ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi2 ↦ ?_⟩
  · have hi2 : i ≤ d₂ := hi1.trans hd
    rw [htail_sub, sum_ite_le_succAbove' x d₁ i, sum_ite_le_succAbove' x' d₂ i]
    simp only [hi1, ↓reduceIte, hi2]
    have hsum_eq : (∑ j : Fin m, if i.val ≤ j.val then ((x (d₁.succAbove j)).val : ℤ) else 0) =
        ∑ j : Fin m, if i.val ≤ j.val then ((x' (d₂.succAbove j)).val : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hy j]
    omega
  · have hnot1 : ¬ (i ≤ d₁) := not_le_of_gt hi1
    rw [htail_sub, sum_ite_le_succAbove' x d₁ i, sum_ite_le_succAbove' x' d₂ i]
    simp only [hnot1, ↓reduceIte, hi2]
    let j₀ : Fin m := ⟨i.val - 1, by
      have := Fin.lt_def.mp hi1
      have := Fin.le_def.mp hi2
      have := d₂.isLt
      omega⟩
    have hj₀_succ : j₀.succ = i := Fin.ext (by
      have := Fin.lt_def.mp hi1
      simp only [Fin.val_succ, j₀]; omega)
    have hj₀_d1 : d₁.succAbove j₀ = i := by
      have hle : d₁ ≤ j₀.castSucc := Fin.le_def.mpr (by
        have := Fin.lt_def.mp hi1
        simp only [Fin.val_castSucc, j₀]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle, hj₀_succ]
    have hdiff_sum :
        (∑ j : Fin m, if i.val ≤ j.val + 1 then ((x (d₁.succAbove j)).val : ℤ) else 0) -
        (∑ j : Fin m, if i.val ≤ j.val then ((x' (d₂.succAbove j)).val : ℤ) else 0) =
          ((x i).val : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · have h1 : i.val ≤ j₀.val + 1 := by have := Fin.lt_def.mp hi1; simp only [j₀]; omega
        have h2 : ¬ (i.val ≤ j₀.val) := by simp only [j₀]; omega
        simp [h1, h2, hj₀_d1]
      · intro j _ hjj₀
        have hne_val : j.val ≠ j₀.val := Fin.val_ne_of_ne hjj₀
        have hiff : i.val ≤ j.val + 1 ↔ i.val ≤ j.val := by
          simp only [j₀] at hne_val
          have := Fin.lt_def.mp hi1; omega
        rw [hy j]
        by_cases hle : i.val ≤ j.val
        · simp [hle, hiff.mpr hle]
        · have hle1 : ¬ (i.val ≤ j.val + 1) := fun h ↦ hle (hiff.mp h)
          simp [hle, hle1]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    omega
  · have hnot1 : ¬ (i ≤ d₁) := not_le_of_gt (hd.trans_lt hi2)
    have hnot2 : ¬ (i ≤ d₂) := not_le_of_gt hi2
    rw [htail_sub, sum_ite_le_succAbove' x d₁ i, sum_ite_le_succAbove' x' d₂ i]
    simp only [hnot1, ↓reduceIte, hnot2]
    have hsum_eq :
        (∑ j : Fin m, if i.val ≤ j.val + 1 then ((x (d₁.succAbove j)).val : ℤ) else 0) =
        ∑ j : Fin m, if i.val ≤ j.val + 1 then ((x' (d₂.succAbove j)).val : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hy j]
    omega

private lemma vtCodeMod_single_deletion_unique_le {M k : ℕ} {a : ZMod M} (hM : k + 1 ≤ M)
    {x x' : Fin k → ZMod 2} (hx : x ∈ vtCodeMod M k a) (hx' : x' ∈ vtCodeMod M k a)
    {d₁ d₂ : Fin k} (hd : d₁ ≤ d₂)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    x = x' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d₁.pos.ne'
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_deleteAt_of_le' hd hdel
  have hsign_and_bound :
      ((∀ i : Fin (m + 1), 0 ≤ TauCeti.tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i ≤ 0)) ∧
      (∀ i : Fin (m + 1), |TauCeti.tailWeightDiff x x' i| ≤ 1) := by
    have hxd1_0 : (0 : ℤ) ≤ ((x d₁).val : ℤ) := Int.natCast_nonneg _
    have hxd1_1 : ((x d₁).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x d₁); omega
    have hxd2_0 : (0 : ℤ) ≤ ((x' d₂).val : ℤ) := Int.natCast_nonneg _
    have hxd2_1 : ((x' d₂).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x' d₂); omega
    have hb : ∀ i : Fin (m + 1), |TauCeti.tailWeightDiff x x' i| ≤ 1 := by
      intro i
      have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
      have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, abs_le]; omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, abs_le]; omega
        · rw [h3 i hd2i]; norm_num
    refine ⟨?_, hb⟩
    by_cases hzd2 : x' d₂ = 0
    · left; intro i
      have hval0 : ((x' d₂).val : ℤ) = 0 := by simp [hzd2]
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hval0, sub_zero]; exact Int.natCast_nonneg _
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hval0, sub_zero]; exact Int.natCast_nonneg _
        · rw [h3 i hd2i]
    · right; intro i
      have hval1 : ((x' d₂).val : ℤ) = 1 := by
        have hnz : ∀ z : ZMod 2, z ≠ 0 → (z.val : ℤ) = 1 := by decide
        exact hnz (x' d₂) hzd2
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hval1]; omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hval1]
          have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
          omega
        · rw [h3 i hd2i]
  rcases hsign_and_bound with ⟨hsign, hbound⟩
  have hsum_abs : |∑ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i| ≤ (m + 1 : ℤ) := by
    calc |∑ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i|
      _ ≤ ∑ i : Fin (m + 1), |TauCeti.tailWeightDiff x x' i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (m + 1), (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (m + 1 : ℤ) := by simp
  have hdvd : (M : ℤ) ∣ ∑ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i := by
    have hdiff := TauCeti.vtSyndrome_sub_vtSyndrome_eq 1 x x'
    simp only [Nat.sub_self, pow_zero, mul_one] at hdiff
    rw [← hdiff]
    have hmod : (TauCeti.vtSyndrome 1 x : ZMod M) = (TauCeti.vtSyndrome 1 x' : ZMod M) :=
      (mem_vtCodeMod_iff a x |>.mp hx).trans (mem_vtCodeMod_iff a x' |>.mp hx').symm
    rw [← sub_eq_zero] at hmod
    have hcast : (((TauCeti.vtSyndrome 1 x : ℤ) -
        (TauCeti.vtSyndrome 1 x' : ℤ) : ℤ) : ZMod M) = 0 := by
      push_cast; exact hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hsum_zero : (∑ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, abs_mul] at hsum_abs
    have hpos : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg _
    rw [abs_of_nonneg hpos] at hsum_abs
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hmul : (M : ℤ) * 1 ≤ (M : ℤ) * |q| :=
        Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hq_ne) hpos
      omega
    simp [hq, hq0]
  have hu_zero : ∀ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i = 0 := by
    rcases hsign with hpos | hneg
    · exact fun i ↦ Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hpos j) |>.mp hsum_zero i
        (Finset.mem_univ i)
    · have hsum_neg : (∑ i : Fin (m + 1), -TauCeti.tailWeightDiff x x' i) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
      intro i
      have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ neg_nonneg.mpr (hneg j)) |>.mp
        hsum_neg i (Finset.mem_univ i)
      omega
  exact TauCeti.eq_of_tailWeightDiff_eq_zero hu_zero

/-- Single-deletion uniqueness for `CodingTheory.vtCodeMod`: if $k + 1 \le m$ and two codewords
$x, x' \in VT_a(m; k)$ agree after deleting one coordinate from each, then $x = x'$. -/
theorem vtCodeMod_single_deletion_unique {m k : ℕ} {a : ZMod m} (hm : k + 1 ≤ m)
    {x x' : Fin k → ZMod 2} (hx : x ∈ vtCodeMod m k a) (hx' : x' ∈ vtCodeMod m k a)
    {d₁ d₂ : Fin k} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    x = x' := by
  rcases le_total d₁ d₂ with hd | hd
  · exact vtCodeMod_single_deletion_unique_le hm hx hx' hd hdel
  · exact (vtCodeMod_single_deletion_unique_le hm hx' hx hd hdel.symm).symm

private lemma orderEmb_succ_eq_succAbove' {m : ℕ} (ι : Fin m ↪o Fin (m + 1)) :
    ∃ d : Fin (m + 1), ∀ i : Fin m, ι i = d.succAbove i := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.map ι.toEmbedding
  have hscard : s.card = m := by simp [s]
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hscard, Nat.add_sub_cancel_left]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨d, fun i ↦ ?_⟩
  have hmem : ∀ j : Fin m, ι j ∈ ({d}ᶜ : Finset (Fin (m + 1))) := by
    intro j
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    have h1 : d ∈ s := h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ j)
    have h2 : d ∈ Finset.univ \ s := hd ▸ Finset.mem_singleton_self d
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hcard_c : ({d}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  have heq := Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono
  have hi := congrFun heq i
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb, Fin.succAboveOrderEmb_apply] at hi
  exact hi

private lemma exists_ofFn_deleteAt_of_sublist' {m : ℕ} {α : Type*}
    {x : Fin (m + 1) → α} {y : List α} (hlen : y.length = m) (hsub : y <+ List.ofFn x) :
    ∃ d : Fin (m + 1), y = List.ofFn (TauCeti.deleteAt x d) := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let ι : Fin m ↪o Fin (m + 1) :=
    (Fin.castOrderIso hlen.symm).toOrderEmbedding.trans
      (e.trans (Fin.castOrderIso (List.length_ofFn (f := x))).toOrderEmbedding)
  obtain ⟨d, hd⟩ := orderEmb_succ_eq_succAbove' ι
  refine ⟨d, List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
  have hget := he ⟨i, hi₁⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at hget
  rw [List.getElem_ofFn]
  have hidx : (⟨(e ⟨i, hi₁⟩).val,
      Nat.lt_of_lt_of_eq (e ⟨i, hi₁⟩).isLt (List.length_ofFn (f := x))⟩ : Fin (m + 1)) =
      ι ⟨i, hlen ▸ hi₁⟩ :=
    Fin.ext rfl
  exact hget.trans (congrArg x (hidx.trans (hd ⟨i, hlen ▸ hi₁⟩)))

/-- Whenever $k + 1 \le m$, `CodingTheory.vtCodeMod m k a` is a $1$-deletion code. -/
theorem isDeletionCode_vtCodeMod {m k : ℕ} (hm : k + 1 ≤ m) (a : ZMod m) :
    PaperLib.Set.IsDeletionCode (vtCodeMod m k a) 1 := by
  intro c hc c' hc' y hlen h₁ h₂
  cases k with
  | zero => exact Subsingleton.elim c c'
  | succ r =>
    rw [Nat.add_sub_cancel] at hlen
    obtain ⟨d₁, hd₁⟩ := exists_ofFn_deleteAt_of_sublist' hlen h₁
    obtain ⟨d₂, hd₂⟩ := exists_ofFn_deleteAt_of_sublist' hlen h₂
    have hdel : TauCeti.deleteAt c d₁ = TauCeti.deleteAt c' d₂ :=
      List.ofFn_inj.mp (hd₁.symm.trans hd₂)
    exact vtCodeMod_single_deletion_unique hm hc hc' hdel

/-- Whenever $k + 1 \le m$, `CodingTheory.vtCodeMod m k a` is $1$-insdel-correcting. -/
theorem isInsdelCorrecting_vtCodeMod {m k : ℕ} (hm : k + 1 ≤ m) (a : ZMod m) :
    PaperLib.Set.IsInsdelCorrecting (vtCodeMod m k a) 1 :=
  (isDeletionCode_vtCodeMod hm a).isInsdelCorrecting

/-- Operational single-insdel uniqueness for `CodingTheory.vtCodeMod m k a` when $k + 1 \le m$:
any two codewords reaching a common word $y$ in at most $1$ insdel step coincide. -/
theorem vtCodeMod_single_insdel_unique {m k : ℕ} {a : ZMod m} (hm : k + 1 ≤ m)
    {u v : Fin k → ZMod 2} (hu : u ∈ vtCodeMod m k a) (hv : v ∈ vtCodeMod m k a)
    {y : List (ZMod 2)} {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ 1) (hr₂ : r₂ ≤ 1)
    (h₁ : PaperLib.List.HasInsdelSeq (List.ofFn u) y r₁)
    (h₂ : PaperLib.List.HasInsdelSeq (List.ofFn v) y r₂) :
    u = v :=
  PaperLib.Set.isInsdelCorrecting_iff_le.mp (isInsdelCorrecting_vtCodeMod hm a) u hu v hv y r₁ r₂
    hr₁ hr₂ h₁ h₂

/-- Deletion-then-insertion invariance characterization: if $k + 1 \le m$, $u \in VT_a(m; k)$,
and $v$ is reachable from $u$ in $2$ insdel steps (in particular, one deletion and one insertion),
then $v \in VT_a(m; k) \iff v = u$. -/
theorem vtCodeMod_del_ins_eq_iff {m k : ℕ} {a : ZMod m} (hm : k + 1 ≤ m)
    {u v : Fin k → ZMod 2} (hu : u ∈ vtCodeMod m k a)
    (h2 : PaperLib.List.HasInsdelSeq (List.ofFn u) (List.ofFn v) 2) :
    v ∈ vtCodeMod m k a ↔ v = u := by
  refine ⟨fun hv ↦ ?_, fun hvu ↦ hvu ▸ hu⟩
  rw [PaperLib.List.hasInsdelSeq_succ_iff] at h2
  rcases h2 with ⟨y, hstep1, hrest⟩
  rw [PaperLib.List.hasInsdelSeq_succ_iff] at hrest
  rcases hrest with ⟨w, hstep2, hw0⟩
  rw [PaperLib.List.hasInsdelSeq_zero_iff] at hw0
  subst hw0
  have hy1 : PaperLib.List.HasInsdelSeq (List.ofFn u) y 1 := .step hstep1 (.refl y)
  have hy2 : PaperLib.List.HasInsdelSeq (List.ofFn v) y 1 := .step hstep2.symm (.refl y)
  exact (vtCodeMod_single_insdel_unique hm hu hv le_rfl le_rfl hy1 hy2).symm

private lemma singleEditStep_eq_or_insdel_of_length_ne {α : Type*} {u y : List α}
    (h : List.SingleEditStep u y) (hlen : u.length ≠ y.length) :
    PaperLib.List.SingleInsdelStep u y := by
  induction h with
  | delete a u => exact .delete a u
  | insert a u => exact .insert a u
  | substitute _ _ _ => simp at hlen
  | cons a _ ih => exact .cons a (ih (by simpa using hlen))

private lemma zmod2_eq_or_add_one : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by
  decide

private lemma singleEditStep_same_length_eq_or_flip {k : ℕ} {u : Fin k → ZMod 2}
    {y : List (ZMod 2)} (h : List.SingleEditStep (List.ofFn u) y) (hlen : y.length = k) :
    y = List.ofFn u ∨ ∃ e : Fin k, y = List.ofFn (TauCeti.flipAt u e) := by
  have h1 : ∀ {n : ℕ} (f : Fin n → ZMod 2) {y : List (ZMod 2)},
      List.SingleEditStep (List.ofFn f) y → y.length = n →
      y = List.ofFn f ∨ ∃ e : Fin n, y = List.ofFn (TauCeti.flipAt f e) := by
    intro n
    induction n with
    | zero =>
      intro f y hs hy
      left
      exact (List.eq_nil_of_length_eq_zero hy).trans (List.eq_nil_of_length_eq_zero (by simp)).symm
    | succ m ih =>
      intro f y hs hy
      rw [List.ofFn_succ] at hs
      cases hs with
      | delete a _ => simp only [List.length_ofFn] at hy; omega
      | insert a _ => simp only [List.length_cons, List.length_ofFn] at hy; omega
      | substitute a b _ =>
        rcases zmod2_eq_or_add_one b (f 0) with rfl | rfl
        · left; rw [List.ofFn_succ]
        · right
          refine ⟨0, List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_⟩
          cases i with
          | zero => simp
          | succ j =>
            simp only [List.getElem_cons_succ, List.getElem_ofFn]
            exact (TauCeti.flipAt_apply_ne _ (Fin.succ_ne_zero ⟨j, by simpa using hi₂⟩)).symm
      | @cons _ _ y' hs' =>
        have hy' : y'.length = m := by simpa using hy
        rcases ih (fun j ↦ f j.succ) hs' hy' with heq | ⟨e, he⟩
        · left; rw [heq, List.ofFn_succ]
        · right
          refine ⟨e.succ, ?_⟩
          rw [he, List.ofFn_succ]
          refine congrArg₂ List.cons
            (TauCeti.flipAt_apply_ne f (Fin.succ_ne_zero e).symm).symm
            (congrArg List.ofFn ?_)
          ext j
          by_cases hje : j = e
          · subst hje
            rw [TauCeti.flipAt_apply_self, TauCeti.flipAt_apply_self]
          · rw [TauCeti.flipAt_apply_ne _ hje,
              TauCeti.flipAt_apply_ne _ (fun h ↦ hje (Fin.succ_inj.mp h))]
  exact h1 u h hlen

/-- Single-edit uniqueness for `CodingTheory.vtCodeMod m k a` whenever $2 k \le m$: if two
codewords $u, v \in VT_a(m; k)$ can both reach the same received word $y$ in at most $1$ edit step,
then $u = v$. -/
theorem vtCodeMod_single_edit_unique {m k : ℕ} {a : ZMod m} (hm : 2 * k ≤ m)
    {u v : Fin k → ZMod 2} (hu : u ∈ vtCodeMod m k a) (hv : v ∈ vtCodeMod m k a)
    {y : List (ZMod 2)} {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ 1) (hr₂ : r₂ ≤ 1)
    (h₁ : List.HasEditSeq (List.ofFn u) y r₁)
    (h₂ : List.HasEditSeq (List.ofFn v) y r₂) :
    u = v := by
  cases k with
  | zero => exact Subsingleton.elim u v
  | succ k' =>
    have hm1 : (k' + 1) + 1 ≤ m := by omega
    by_cases hlen : y.length = k' + 1
    · have hcase : ∀ (w : Fin (k' + 1) → ZMod 2) {r : ℕ}, r ≤ 1 →
          List.HasEditSeq (List.ofFn w) y r →
          y = List.ofFn w ∨ ∃ e : Fin (k' + 1), y = List.ofFn (TauCeti.flipAt w e) := by
        intro w r hr hw
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · left; exact (List.hasEditSeq_zero_iff.mp hw).symm
        · rw [List.hasEditSeq_succ_iff] at hw
          rcases hw with ⟨y', hs, hy'⟩
          rw [List.hasEditSeq_zero_iff] at hy'
          subst hy'
          exact singleEditStep_same_length_eq_or_flip hs hlen
      have hmod_eq : (TauCeti.vtSyndrome 1 u : ℤ) ≡ (TauCeti.vtSyndrome 1 v : ℤ) [ZMOD m] := by
        have hu' : (TauCeti.vtSyndrome 1 u : ZMod m) = a := mem_vtCodeMod_iff a u |>.mp hu
        have hv' : (TauCeti.vtSyndrome 1 v : ZMod m) = a := mem_vtCodeMod_iff a v |>.mp hv
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        exact hu'.trans hv'.symm
      have hdvd : (m : ℤ) ∣ (TauCeti.vtSyndrome 1 v : ℤ) - (TauCeti.vtSyndrome 1 u : ℤ) :=
        Int.modEq_iff_dvd.mp hmod_eq
      have dvd_abs_lt : ∀ d : ℤ, (m : ℤ) ∣ d → |d| < m → d = 0 := by
        intro d ⟨q, hq⟩ hlt
        have hq0 : q = 0 := by
          by_contra hq_ne
          have hmul : (m : ℤ) * 1 ≤ (m : ℤ) * |q| :=
            Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hq_ne) (by omega)
          rw [hq, abs_mul, abs_of_nonneg (by omega)] at hlt
          omega
        simp [hq, hq0]
      rcases hcase u hr₁ h₁ with h_u | ⟨e₁, h_u⟩ <;>
        rcases hcase v hr₂ h₂ with h_v | ⟨e₂, h_v⟩
      · exact List.ofFn_inj.mp (h_u.symm.trans h_v)
      · have hv_eq : TauCeti.flipAt v e₂ = u := List.ofFn_inj.mp (h_v.symm.trans h_u)
        have hdiff := TauCeti.vtSyndrome_flipAt_sub v e₂
        rw [hv_eq] at hdiff
        have hsign : 1 - 2 * ((v e₂).val : ℤ) = 1 ∨ 1 - 2 * ((v e₂).val : ℤ) = -1 := by
          have := zmod2_val_le_one (v e₂); omega
        have hdiff_neg : (TauCeti.vtSyndrome 1 v : ℤ) - (TauCeti.vtSyndrome 1 u : ℤ) =
            -((e₂.val + 1 : ℤ) * (1 - 2 * ((v e₂).val : ℤ))) := by linarith
        have hlt : |(TauCeti.vtSyndrome 1 v : ℤ) - (TauCeti.vtSyndrome 1 u : ℤ)| < m := by
          rw [hdiff_neg, abs_neg]
          have hle := e₂.isLt
          rcases hsign with hs | hs <;> rw [hs] <;> rw [abs_lt] <;> omega
        have h0 := dvd_abs_lt _ hdvd hlt
        exfalso
        rcases hsign with hs | hs <;> rw [hs] at hdiff_neg <;> omega
      · have hu_eq : TauCeti.flipAt u e₁ = v := List.ofFn_inj.mp (h_u.symm.trans h_v)
        have hdiff := TauCeti.vtSyndrome_flipAt_sub u e₁
        rw [hu_eq] at hdiff
        have hsign : 1 - 2 * ((u e₁).val : ℤ) = 1 ∨ 1 - 2 * ((u e₁).val : ℤ) = -1 := by
          have := zmod2_val_le_one (u e₁); omega
        have hlt : |(TauCeti.vtSyndrome 1 v : ℤ) - (TauCeti.vtSyndrome 1 u : ℤ)| < m := by
          rw [hdiff]
          have hle := e₁.isLt
          rcases hsign with hs | hs <;> rw [hs] <;> rw [abs_lt] <;> omega
        have h0 := dvd_abs_lt _ hdvd hlt
        exfalso
        rcases hsign with hs | hs <;> rw [hs] at hdiff <;> omega
      · have huv : TauCeti.flipAt u e₁ = TauCeti.flipAt v e₂ :=
          List.ofFn_inj.mp (h_u.symm.trans h_v)
        by_cases he : e₁ = e₂
        · subst he
          calc u = TauCeti.flipAt (TauCeti.flipAt u e₁) e₁ := (TauCeti.flipAt_flipAt u e₁).symm
            _ = TauCeti.flipAt (TauCeti.flipAt v e₁) e₁ :=
              congrArg (fun z ↦ TauCeti.flipAt z e₁) huv
            _ = v := TauCeti.flipAt_flipAt v e₁
        · have hv_eq : v = TauCeti.flipAt (TauCeti.flipAt u e₁) e₂ := by
            rw [huv, TauCeti.flipAt_flipAt]
          have hdiff1 := TauCeti.vtSyndrome_flipAt_sub u e₁
          have hdiff2 := TauCeti.vtSyndrome_flipAt_sub (TauCeti.flipAt u e₁) e₂
          rw [← hv_eq, TauCeti.flipAt_apply_ne _ (Ne.symm he)] at hdiff2
          have hs1 : 1 - 2 * ((u e₁).val : ℤ) = 1 ∨ 1 - 2 * ((u e₁).val : ℤ) = -1 := by
            have := zmod2_val_le_one (u e₁); omega
          have hs2 : 1 - 2 * ((u e₂).val : ℤ) = 1 ∨ 1 - 2 * ((u e₂).val : ℤ) = -1 := by
            have := zmod2_val_le_one (u e₂); omega
          have he_val : e₁.val ≠ e₂.val := Fin.val_ne_of_ne he
          have hsum : (TauCeti.vtSyndrome 1 v : ℤ) - (TauCeti.vtSyndrome 1 u : ℤ) =
              (e₁.val + 1 : ℤ) * (1 - 2 * ((u e₁).val : ℤ)) +
              (e₂.val + 1 : ℤ) * (1 - 2 * ((u e₂).val : ℤ)) := by linarith
          have hlt : |(TauCeti.vtSyndrome 1 v : ℤ) - (TauCeti.vtSyndrome 1 u : ℤ)| < m := by
            rw [hsum, abs_lt]
            have hle1 := e₁.isLt; have hle2 := e₂.isLt
            rcases hs1 with s1 | s1 <;> rcases hs2 with s2 | s2 <;> rw [s1, s2] <;> omega
          have h0 := dvd_abs_lt _ hdvd hlt
          exfalso
          rw [hsum] at h0
          rcases hs1 with s1 | s1 <;> rcases hs2 with s2 | s2 <;> rw [s1, s2] at h0 <;> omega
    · have toInsdel : ∀ (w : Fin (k' + 1) → ZMod 2) {r : ℕ}, r ≤ 1 →
          List.HasEditSeq (List.ofFn w) y r →
            PaperLib.List.HasInsdelSeq (List.ofFn w) y r := by
        intro w r hr hw
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · have hy := List.hasEditSeq_zero_iff.mp hw
          exfalso; apply hlen; rw [← hy, List.length_ofFn]
        · rw [List.hasEditSeq_succ_iff] at hw
          rcases hw with ⟨y', hs, hy'⟩
          rw [List.hasEditSeq_zero_iff] at hy'
          subst hy'
          exact PaperLib.List.HasInsdelSeq.step
            (singleEditStep_eq_or_insdel_of_length_ne hs (by simpa using Ne.symm hlen)) (.refl _)
      exact vtCodeMod_single_insdel_unique hm1 hu hv hr₁ hr₂ (toInsdel u hr₁ h₁) (toInsdel v hr₂ h₂)

end GeneralizedVTUniqueness

/-! ### Non-constant pigeonhole cardinality bound and witnesses -/

section PigeonholeAndWitnesses

/-- Pigeonhole lower bound on non-constant words in `CodingTheory.vtCodeMod m k a`:
for every $m \ge 1$ and $k \ge 1$, there exists a syndrome $a \in \mathbb{Z}_m$ such that
$m \cdot |VT_a(m; k) \setminus \{0^k, 1^k\}| \ge 2^k - 2$. -/
theorem exists_vtCodeMod_nonconst_card_ge (m k : ℕ) [NeZero m] (hk : 1 ≤ k) :
    ∃ a : ZMod m,
      2 ^ k - 2 ≤
        m * Set.ncard {x : Fin k → ZMod 2 |
          x ∈ vtCodeMod m k a ∧ x ≠ (fun _ ↦ 0) ∧ x ≠ (fun _ ↦ 1)} := by
  classical
  let nonconst : Finset (Fin k → ZMod 2) :=
    Finset.univ.filter fun x : Fin k → ZMod 2 ↦ x ≠ (fun _ ↦ 0) ∧ x ≠ (fun _ ↦ 1)
  have hnc_card : nonconst.card = 2 ^ k - 2 := by
    have h01 : (fun _ : Fin k ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := by
      intro h
      have h0 : (0 : ZMod 2) = 1 := congrFun h ⟨0, hk⟩
      revert h0; decide
    have hsdiff : nonconst = Finset.univ \ {(fun _ : Fin k ↦ 0), (fun _ : Fin k ↦ 1)} := by
      ext x
      simp only [nonconst, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Finset.card_pair h01]
  let fiber (a : ZMod m) : Finset (Fin k → ZMod 2) :=
    Finset.univ.filter fun x : Fin k → ZMod 2 ↦
      x ∈ vtCodeMod m k a ∧ x ≠ (fun _ ↦ 0) ∧ x ≠ (fun _ ↦ 1)
  have hfiber_ncard : ∀ a : ZMod m,
      Set.ncard {x : Fin k → ZMod 2 |
        x ∈ vtCodeMod m k a ∧ x ≠ (fun _ ↦ 0) ∧ x ≠ (fun _ ↦ 1)} = (fiber a).card := by
    intro a
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp [fiber]
  have hpart : (∑ a : ZMod m, (fiber a).card) = nonconst.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, nonconst, Finset.mem_filter,
        mem_vtCodeMod_iff]
      exact ⟨fun ⟨_, _, h0, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨_, rfl, h0, h1⟩⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, mem_vtCodeMod_iff] at hxa hxb
      exact hab (hxa.1.symm.trans hxb.1)
  by_contra hlt
  push Not at hlt
  have hlt' : ∀ a : ZMod m, m * (fiber a).card < 2 ^ k - 2 := fun a ↦ by
    simpa only [hfiber_ncard a] using hlt a
  have hsum_lt : (∑ a : ZMod m, m * (fiber a).card) < ∑ _a : ZMod m, (2 ^ k - 2) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hlt' a
  rw [← Finset.mul_sum, hpart, hnc_card, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Positive witness at $k = 3$, $m = 6 = 2k$: `![0, 0, 0]` and `![1, 1, 1]` lie in
`vtCodeMod 6 3 0` and share no common $1$-edit descendant. -/
theorem vtCodeMod_edit_witness_k3 :
    let u : Fin 3 → ZMod 2 := ![0, 0, 0]
    let v : Fin 3 → ZMod 2 := ![1, 1, 1]
    u ∈ vtCodeMod 6 3 0 ∧ v ∈ vtCodeMod 6 3 0 ∧ u ≠ v ∧
      ∀ y : List (ZMod 2), ∀ r₁ r₂ : ℕ, r₁ ≤ 1 → r₂ ≤ 1 →
        ¬ (List.HasEditSeq (List.ofFn u) y r₁ ∧ List.HasEditSeq (List.ofFn v) y r₂) := by
  intro u v
  have hu : u ∈ vtCodeMod 6 3 0 := by
    rw [mem_vtCodeMod_iff, TauCeti.vtSyndrome_one_eq, Fin.sum_univ_three]
    decide
  have hv : v ∈ vtCodeMod 6 3 0 := by
    rw [mem_vtCodeMod_iff, TauCeti.vtSyndrome_one_eq, Fin.sum_univ_three]
    decide
  have hne : u ≠ v := by
    intro h
    have h0 := congrFun h 0
    revert h0; decide
  refine ⟨hu, hv, hne, fun y r₁ r₂ hr₁ hr₂ ⟨h₁, h₂⟩ ↦ ?_⟩
  exact hne (vtCodeMod_single_edit_unique (by decide) hu hv hr₁ hr₂ h₁ h₂)

/-- Sharpness witness for $m \ge 2 k$ in `vtCodeMod_single_edit_unique`: at $k = 2$, $m = 3$,
the distinct codewords `![0, 0]` and `![1, 1]` both lie in `vtCodeMod 3 2 0` and both reach
`[1, 0]` in a single substitution step. -/
theorem vtCodeMod_sub_sharpness_k2 :
    let u : Fin 2 → ZMod 2 := ![0, 0]
    let v : Fin 2 → ZMod 2 := ![1, 1]
    u ∈ vtCodeMod 3 2 0 ∧ v ∈ vtCodeMod 3 2 0 ∧ u ≠ v ∧
      List.HasEditSeq (List.ofFn u) [1, 0] 1 ∧ List.HasEditSeq (List.ofFn v) [1, 0] 1 := by
  intro u v
  have hu : u ∈ vtCodeMod 3 2 0 := by
    rw [mem_vtCodeMod_iff, TauCeti.vtSyndrome_one_eq, Fin.sum_univ_two]; decide
  have hv : v ∈ vtCodeMod 3 2 0 := by
    rw [mem_vtCodeMod_iff, TauCeti.vtSyndrome_one_eq, Fin.sum_univ_two]; decide
  have hne : u ≠ v := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  refine ⟨hu, hv, hne, ?_, ?_⟩
  · have hstep : List.SingleEditStep [(0 : ZMod 2), 0] [1, 0] := .substitute 0 1 [0]
    have hu_eq : List.ofFn u = [(0 : ZMod 2), 0] := by decide
    rw [hu_eq]
    exact List.HasEditSeq.step hstep (.refl [1, 0])
  · have hstep : List.SingleEditStep [(1 : ZMod 2), 1] [1, 0] := .cons 1 (.substitute 1 0 [])
    have hv_eq : List.ofFn v = [(1 : ZMod 2), 1] := by decide
    rw [hv_eq]
    exact List.HasEditSeq.step hstep (.refl [1, 0])

end PigeonholeAndWitnesses

end CodingTheory
