module

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.BigOperators.Fin

/-!
# Levenshtein's Varshamov–Tenengolts Permutation Code and Perfect Scrambling

This module constructs Levenshtein's perfect single-deletion-correcting permutation codes via the
Varshamov–Tenengolts (VT) residue of the ascent indicator word, and proves that every residue
class in `Equiv.Perm (Fin (k + 1))` has cardinality `k!` and shatters every `k`-element value
subset of `Fin (k + 1)`. All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Equiv.Perm.ascentWord`, `Equiv.Perm.vtAscentSum`: the binary ascent indicator word of a
  permutation `P : Equiv.Perm (Fin n)` and its Varshamov–Tenengolts weighted sum
  `∑ i : Fin (n - 1), (i.val + 1) * (P.ascentWord i).toNat`.
- `Equiv.Perm.eq_of_same_order_compl_of_vtAscentSum_modEq`,
  `Equiv.Perm.vtAscentSum_ne_of_same_deletion`: single-value-deletion uniqueness for permutations
  with congruent VT ascent sums modulo `n`.
- `Equiv.Perm.vtAscentCode`, `Equiv.Perm.card_vtAscentCode_succ`,
  `Equiv.Perm.card_vtAscentCode`: Levenshtein's VT permutation code
  `{P : Perm (Fin n) | P.vtAscentSum % n = r % n}` and its exact cardinality `(n - 1)!` for all
  `0 < n` and all residues `r : ℕ`.
- `Equiv.Perm.valueSubperm`, `Equiv.Perm.isOrderIsomorphic_valueSubperm`,
  `Equiv.Perm.isOrderIsomorphic_valueSubperm_symm`, `Equiv.Perm.valueSubperm_eq_iff`: the
  standardized subpermutation induced by `P` on a value subset `X ⊆ Fin n`.
- `Equiv.Perm.ShattersValues`, `Equiv.Perm.vtAscentCode_shatters`,
  `Equiv.Perm.existsUnique_mem_vtAscentCode_valueSubperm`,
  `Equiv.Perm.vtAscentCode_shatters_of_card_le`,
  `Equiv.Perm.exists_perfect_scrambling_succ`: value-subset shattering (scrambling) by permutation
  families and Levenshtein's theorem that `vtAscentCode (k + 1) r` is a perfect scrambling family
  of size `k!` shattering every `k`-subset (and hence every subset of size at most `k`) of
  `Fin (k + 1)`.
-/

public section

namespace Equiv.Perm

section AscentWordAndVtSum

/-- The binary ascent indicator word of `P : Perm (Fin n)` of length `n - 1`, recording at each
adjacent pair `(i, i + 1)` whether `P i < P (i + 1)`. -/
def ascentWord {n : ℕ} (P : Perm (Fin n)) (i : Fin (n - 1)) : Bool :=
  decide (P ⟨i.val, by omega⟩ < P ⟨i.val + 1, by omega⟩)

theorem ascentWord_def {n : ℕ} (P : Perm (Fin n)) :
    P.ascentWord = fun i : Fin (n - 1) ↦ decide (P ⟨i.val, by omega⟩ < P ⟨i.val + 1, by omega⟩) :=
  by rfl

theorem ascentWord_apply {n : ℕ} (P : Perm (Fin n)) (i : Fin (n - 1)) :
    P.ascentWord i = decide (P ⟨i.val, by omega⟩ < P ⟨i.val + 1, by omega⟩) :=
  by rfl

@[simp, grind =] theorem ascentWord_eq_true_iff {n : ℕ} (P : Perm (Fin n)) (i : Fin (n - 1)) :
    P.ascentWord i = true ↔ P ⟨i.val, by omega⟩ < P ⟨i.val + 1, by omega⟩ := by
  rw [ascentWord_apply, decide_eq_true_iff]

@[simp, grind =] theorem ascentWord_eq_false_iff {n : ℕ} (P : Perm (Fin n)) (i : Fin (n - 1)) :
    P.ascentWord i = false ↔ P ⟨i.val + 1, by omega⟩ < P ⟨i.val, by omega⟩ := by
  rw [ascentWord_apply, decide_eq_false_iff_not, not_lt]
  refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
  have hval := congrArg Fin.val (P.injective heq)
  dsimp at hval; omega

/-- The Varshamov–Tenengolts (VT) weighted ascent sum of `P : Perm (Fin n)`, summing `i + 1` over
all ascent positions `0 ≤ i < n - 1`. -/
def vtAscentSum {n : ℕ} (P : Perm (Fin n)) : ℕ :=
  ∑ i : Fin (n - 1),
    (i.val + 1) * if P ⟨i.val, by omega⟩ < P ⟨i.val + 1, by omega⟩ then 1 else 0

theorem vtAscentSum_def {n : ℕ} (P : Perm (Fin n)) :
    P.vtAscentSum =
      ∑ i : Fin (n - 1),
        (i.val + 1) * if P ⟨i.val, by omega⟩ < P ⟨i.val + 1, by omega⟩ then 1 else 0 :=
  by rfl

/-- `vtAscentSum` equals the weighted binary VT sum of `ascentWord`. -/
theorem vtAscentSum_eq_sum_ascentWord {n : ℕ} (P : Perm (Fin n)) :
    P.vtAscentSum = ∑ i : Fin (n - 1), (i.val + 1) * (P.ascentWord i).toNat := by
  rw [vtAscentSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ascentWord_apply]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem vtAscentSum_zero (P : Perm (Fin 0)) : P.vtAscentSum = 0 := by
  simp [vtAscentSum_def]

@[simp, grind =] theorem vtAscentSum_one (P : Perm (Fin 1)) : P.vtAscentSum = 0 := by
  simp [vtAscentSum_def]

/-- Upper bound `P.vtAscentSum ≤ ∑ i : Fin (n - 1), (i.val + 1)`. -/
theorem vtAscentSum_le {n : ℕ} (P : Perm (Fin n)) :
    P.vtAscentSum ≤ ∑ i : Fin (n - 1), (i.val + 1) := by
  rw [vtAscentSum_eq_sum_ascentWord]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases P.ascentWord i <;> simp

/-- Levenshtein's Varshamov–Tenengolts permutation code of length `n` and residue `r`, consisting
of all permutations `P : Perm (Fin n)` with `P.vtAscentSum % n = r % n`. -/
def vtAscentCode (n r : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun P ↦ P.vtAscentSum % n = r % n

theorem vtAscentCode_def (n r : ℕ) :
    vtAscentCode n r = Finset.univ.filter fun P ↦ P.vtAscentSum % n = r % n :=
  by rfl

@[simp, grind =] theorem mem_vtAscentCode {n r : ℕ} {P : Perm (Fin n)} :
    P ∈ vtAscentCode n r ↔ P.vtAscentSum % n = r % n := by
  simp [vtAscentCode_def]

/-- `vtAscentCode n r` depends on `r` only modulo `n`. -/
theorem vtAscentCode_mod (n r : ℕ) : vtAscentCode n (r % n) = vtAscentCode n r := by
  ext P; simp

end AscentWordAndVtSum

section VtDeletionUniqueness

private lemma succAbove_mk_lt {m : ℕ} (a : Fin (m + 1)) (j : ℕ) (hj : j < m) (h : j < a.val) :
    a.succAbove ⟨j, hj⟩ = ⟨j, by omega⟩ :=
  Fin.succAbove_of_castSucc_lt a ⟨j, hj⟩ h

private lemma succAbove_mk_ge {m : ℕ} (a : Fin (m + 1)) (j : ℕ) (hj : j < m) (h : a.val ≤ j) :
    a.succAbove ⟨j, hj⟩ = ⟨j + 1, by omega⟩ :=
  Fin.succAbove_of_le_castSucc a ⟨j, hj⟩ h

private def binaryVtSum {m : ℕ} (u : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, (i.val + 1) * (u i).toNat

private def binaryWeight {m : ℕ} (u : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, (u i).toNat

private def binaryRightWeight {d : ℕ} (w : Fin d → Bool) (a : ℕ) : ℕ :=
  ∑ i : Fin d, if a ≤ i.val then (w i).toNat else 0

private def binaryVtDelta {d : ℕ} (w : Fin d → Bool) (a : Fin (d + 1)) (bit : Bool) : ℕ :=
  (a.val + 1) * bit.toNat + binaryRightWeight w a.val

private lemma sum_ones_interval_le (d a b : ℕ) :
    (∑ i : Fin d, if a ≤ i.val ∧ i.val < b then 1 else 0) ≤ b - a := by
  rw [← Finset.card_filter]
  let s := Finset.univ.filter fun i : Fin d ↦ a ≤ i.val ∧ i.val < b
  have hinj : Set.InjOn (fun i : Fin d ↦ i.val - a) s := fun i hi j hj hij ↦ by
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    dsimp at hij
    exact Fin.ext (by omega)
  have hsub : s.image (fun i : Fin d ↦ i.val - a) ⊆ Finset.range (b - a) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (by omega)
  exact (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_card hsub).trans_eq (Finset.card_range (b - a)))

private lemma binaryVtSum_succAbove {d : ℕ} (u : Fin (d + 1) → Bool) (a : Fin (d + 1)) :
    binaryVtSum u =
      binaryVtSum (fun i : Fin d ↦ u (a.succAbove i)) +
        binaryVtDelta (fun i : Fin d ↦ u (a.succAbove i)) a (u a) := by
  unfold binaryVtSum binaryVtDelta binaryRightWeight
  rw [Fin.sum_univ_succAbove _ a]
  have hterm : ∀ i : Fin d,
      ((a.succAbove i).val + 1) * (u (a.succAbove i)).toNat =
        (i.val + 1) * (u (a.succAbove i)).toNat +
          if a.val ≤ i.val then (u (a.succAbove i)).toNat else 0 := fun i ↦ by
    rcases lt_or_ge i.val a.val with hlt | hge
    · rw [Fin.succAbove_of_castSucc_lt a i hlt, Fin.val_castSucc]; split_ifs <;> omega
    · rw [Fin.succAbove_of_le_castSucc a i hge, Fin.val_succ]
      split_ifs
      · exact Nat.add_one_mul (i.val + 1) _
      · omega
  simp_rw [hterm, Finset.sum_add_distrib]; omega

private lemma binaryWeight_eq_left_add_right {d : ℕ} (w : Fin d → Bool) (a : ℕ) :
    binaryWeight w =
      (∑ i : Fin d, if i.val < a then (w i).toNat else 0) + binaryRightWeight w a := by
  unfold binaryWeight binaryRightWeight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega

private lemma binaryVtDelta_false_le_weight {d : ℕ} (w : Fin d → Bool) (a : Fin (d + 1)) :
    binaryVtDelta w a false ≤ binaryWeight w := by
  unfold binaryVtDelta
  have h := binaryWeight_eq_left_add_right w a.val
  simp only [Bool.toNat_false, mul_zero, zero_add]; omega

private lemma binaryWeight_lt_binaryVtDelta_true {d : ℕ} (w : Fin d → Bool) (a : Fin (d + 1)) :
    binaryWeight w < binaryVtDelta w a true := by
  unfold binaryVtDelta
  simp only [Bool.toNat_true, mul_one]
  have h := binaryWeight_eq_left_add_right w a.val
  have hleft : (∑ i : Fin d, if i.val < a.val then (w i).toNat else 0) ≤ a.val := by
    refine (Finset.sum_le_sum
      (g := fun i : Fin d ↦ if 0 ≤ i.val ∧ i.val < a.val then 1 else 0) ?_).trans
      ((sum_ones_interval_le d 0 a.val).trans_eq (Nat.sub_zero a.val))
    intro i _
    by_cases hi : i.val < a.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.zero_le _, hi⟩ h]
      cases w i <;> decide
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Nat.zero_le _
  omega

private lemma binaryVtDelta_lt_mod {d : ℕ} (w : Fin d → Bool) (a : Fin (d + 1)) (bit : Bool) :
    binaryVtDelta w a bit < d + 2 := by
  unfold binaryVtDelta binaryRightWeight
  have hright : (∑ i : Fin d, if a.val ≤ i.val then (w i).toNat else 0) ≤ d - a.val := by
    refine (Finset.sum_le_sum
      (g := fun i : Fin d ↦ if a.val ≤ i.val ∧ i.val < d then 1 else 0) ?_).trans
      (sum_ones_interval_le d a.val d)
    intro i _
    by_cases hi : a.val ≤ i.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, i.isLt⟩ h]
      cases w i <;> decide
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Nat.zero_le _
  have ha : a.val ≤ d := Nat.lt_succ_iff.mp a.isLt
  cases bit <;>
    simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add] <;> omega

private lemma eq_of_common_deletion_of_le {d : ℕ} {u v : Fin (d + 1) → Bool} {w : Fin d → Bool}
    {a b : Fin (d + 1)} (hab : a.val ≤ b.val) (ha : ∀ i : Fin d, u (a.succAbove i) = w i)
    (hb : ∀ i : Fin d, v (b.succAbove i) = w i) (hbit : u a = v b)
    (hdelta : binaryVtDelta w a (u a) = binaryVtDelta w b (v b)) :
    u = v := by
  have hsplit : binaryRightWeight w a.val =
      (∑ i : Fin d, if a.val ≤ i.val ∧ i.val < b.val then (w i).toNat else 0) +
        binaryRightWeight w b.val := by
    unfold binaryRightWeight; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
  have hconst : ∀ i : Fin d, a.val ≤ i.val → i.val < b.val → w i = u a := by
    unfold binaryVtDelta at hdelta
    rw [← hbit] at hdelta
    cases hbit_val : u a with
    | false =>
      rw [hbit_val] at hdelta
      simp only [Bool.toNat_false, mul_zero, zero_add] at hdelta
      have hzero : (∑ i : Fin d, if a.val ≤ i.val ∧ i.val < b.val then (w i).toNat else 0) = 0 :=
        by omega
      intro i hia hib
      have hterm := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hia, hib⟩ h] at hterm
      cases hw : w i
      · rfl
      · simp [hw] at hterm
    | true =>
      rw [hbit_val] at hdelta
      simp only [Bool.toNat_true, mul_one] at hdelta
      have hb_lt := b.isLt
      intro i hia hib
      by_contra hne
      have hwf : w i = false := by
        cases hw : w i
        · rfl
        · exact absurd hw hne
      have hlt :
          (∑ j : Fin d, if a.val ≤ j.val ∧ j.val < b.val then (w j).toNat else 0) <
            ∑ j : Fin d, if a.val ≤ j.val ∧ j.val < b.val then 1 else 0 := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · split_ifs
          · cases w j <;> decide
          · exact le_rfl
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hia, hib⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hia, hib⟩ h, hwf]; decide
      have hle := sum_ones_interval_le d a.val b.val
      omega
  funext k
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hk_lt := k.isLt
  rcases lt_trichotomy k.val a.val with hka | hka | hka
  · have hu : u k = w ⟨k.val, by omega⟩ :=
      (congrArg u (succAbove_mk_lt a k.val (by omega) hka).symm).trans (ha ⟨k.val, by omega⟩)
    have hv : v k = w ⟨k.val, by omega⟩ :=
      (congrArg v (succAbove_mk_lt b k.val (by omega) (by omega)).symm).trans
        (hb ⟨k.val, by omega⟩)
    exact hu.trans hv.symm
  · have hka_eq : k = a := Fin.ext hka
    rw [hka_eq]
    rcases eq_or_lt_of_le hab with hab_eq | hab_lt
    · rw [← Fin.ext hab_eq] at hbit; exact hbit
    · have hv : v a = w ⟨a.val, by omega⟩ :=
        (congrArg v (succAbove_mk_lt b a.val (by omega) hab_lt).symm).trans
          (hb ⟨a.val, by omega⟩)
      exact (hconst ⟨a.val, by omega⟩ le_rfl hab_lt).symm.trans hv.symm
  · rcases lt_trichotomy k.val b.val with hkb | hkb | hkb
    · have hsk : a.succAbove ⟨k.val - 1, by omega⟩ = k :=
        (succAbove_mk_ge a (k.val - 1) (by omega) (by omega)).trans (Fin.ext (by dsimp; omega))
      have hu : u k = w ⟨k.val - 1, by omega⟩ :=
        (congrArg u hsk.symm).trans (ha ⟨k.val - 1, by omega⟩)
      have hv : v k = w ⟨k.val, by omega⟩ :=
        (congrArg v (succAbove_mk_lt b k.val (by omega) hkb).symm).trans (hb ⟨k.val, by omega⟩)
      rw [hu, hv, hconst ⟨k.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hconst ⟨k.val, by omega⟩ (le_of_lt hka) hkb]
    · have hkb_eq : k = b := Fin.ext hkb
      have hsb : a.succAbove ⟨b.val - 1, by omega⟩ = b :=
        (succAbove_mk_ge a (b.val - 1) (by omega) (by omega)).trans (Fin.ext (by dsimp; omega))
      have hu : u b = w ⟨b.val - 1, by omega⟩ :=
        (congrArg u hsb.symm).trans (ha ⟨b.val - 1, by omega⟩)
      rw [hkb_eq, hu, hconst ⟨b.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), hbit]
    · have hska : a.succAbove ⟨k.val - 1, by omega⟩ = k :=
        (succAbove_mk_ge a (k.val - 1) (by omega) (by omega)).trans (Fin.ext (by dsimp; omega))
      have hskb : b.succAbove ⟨k.val - 1, by omega⟩ = k :=
        (succAbove_mk_ge b (k.val - 1) (by omega) (by omega)).trans (Fin.ext (by dsimp; omega))
      exact ((congrArg u hska.symm).trans (ha ⟨k.val - 1, by omega⟩)).trans
        ((congrArg v hskb.symm).trans (hb ⟨k.val - 1, by omega⟩)).symm

private lemma binaryVt_unique_of_common_deletion {d : ℕ} {u v : Fin (d + 1) → Bool}
    {w : Fin d → Bool} {a b : Fin (d + 1)} (ha : ∀ i : Fin d, u (a.succAbove i) = w i)
    (hb : ∀ i : Fin d, v (b.succAbove i) = w i)
    (hmod : binaryVtSum u ≡ binaryVtSum v [MOD d + 2]) :
    u = v := by
  have hsum_u := binaryVtSum_succAbove u a
  have hsum_v := binaryVtSum_succAbove v b
  rw [show (fun i : Fin d ↦ u (a.succAbove i)) = w from funext ha] at hsum_u
  rw [show (fun i : Fin d ↦ v (b.succAbove i)) = w from funext hb] at hsum_v
  rw [hsum_u, hsum_v] at hmod
  have hdelta_mod : binaryVtDelta w a (u a) ≡ binaryVtDelta w b (v b) [MOD d + 2] :=
    Nat.ModEq.add_left_cancel' (binaryVtSum w) hmod
  have hdelta : binaryVtDelta w a (u a) = binaryVtDelta w b (v b) := by
    have hmod_eq : binaryVtDelta w a (u a) % (d + 2) = binaryVtDelta w b (v b) % (d + 2) :=
      hdelta_mod
    rwa [Nat.mod_eq_of_lt (binaryVtDelta_lt_mod w a (u a)),
      Nat.mod_eq_of_lt (binaryVtDelta_lt_mod w b (v b))] at hmod_eq
  have hbit : u a = v b := by
    cases hua : u a <;> cases hvb : v b
    · rfl
    · rw [hua, hvb] at hdelta
      have h1 := binaryVtDelta_false_le_weight w a
      have h2 := binaryWeight_lt_binaryVtDelta_true w b
      omega
    · rw [hua, hvb] at hdelta
      have h1 := binaryWeight_lt_binaryVtDelta_true w a
      have h2 := binaryVtDelta_false_le_weight w b
      omega
    · rfl
  rcases le_total a.val b.val with hab | hba
  · exact eq_of_common_deletion_of_le hab ha hb hbit hdelta
  · exact (eq_of_common_deletion_of_le hba hb ha hbit.symm hdelta.symm).symm

private lemma exists_ascentWord_succAbove_eq {d : ℕ} (P : Perm (Fin (d + 2)))
    (p : Fin (d + 2)) :
    ∃ a : Fin (d + 1), ∀ j : Fin d,
      P.ascentWord (a.succAbove j) =
        decide (P (p.succAbove ⟨j.val, by omega⟩) < P (p.succAbove ⟨j.val + 1, by omega⟩)) := by
  let w : Fin d → Bool := fun j ↦
    decide (P (p.succAbove ⟨j.val, by omega⟩) < P (p.succAbove ⟨j.val + 1, by omega⟩))
  have hp_lt := p.isLt
  have hleft : ∀ j : Fin d, j.val + 1 < p.val → w j = P.ascentWord ⟨j.val, by omega⟩ :=
    fun j hj ↦ by
      have hj_lt := j.isLt
      simp only [w, succAbove_mk_lt p j.val (by omega) (by omega),
        succAbove_mk_lt p (j.val + 1) (by omega) hj, ascentWord_apply]
  have hright : ∀ j : Fin d, p.val ≤ j.val → w j = P.ascentWord ⟨j.val + 1, by omega⟩ :=
    fun j hj ↦ by
      have hj_lt := j.isLt
      simp only [w, succAbove_mk_ge p j.val (by omega) hj,
        succAbove_mk_ge p (j.val + 1) (by omega) (by omega), ascentWord_apply]
  rcases eq_or_lt_of_le (Nat.zero_le p.val) with hp0 | hp_pos
  · exact ⟨⟨0, by omega⟩, fun j ↦ by
      rw [succAbove_mk_ge ⟨0, by omega⟩ j.val j.isLt (Nat.zero_le _), ← hright j (by omega)]⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp_lt) with hplast | hp_int
    · exact ⟨⟨d, by omega⟩, fun j ↦ by
        rw [succAbove_mk_lt ⟨d, by omega⟩ j.val j.isLt j.isLt, ← hleft j (by omega)]⟩
    · have hw_mid : w ⟨p.val - 1, by omega⟩ =
          decide (P ⟨p.val - 1, by omega⟩ < P ⟨p.val + 1, by omega⟩) := by
        have hs1 := succAbove_mk_lt p (p.val - 1) (by omega) (by omega)
        have hs2 : p.succAbove ⟨p.val - 1 + 1, by omega⟩ = ⟨p.val + 1, by omega⟩ :=
          (succAbove_mk_ge p (p.val - 1 + 1) (by omega) (by omega)).trans
            (Fin.ext (by dsimp; omega))
        simp only [w, hs1, hs2]
      have hmid_or :
          w ⟨p.val - 1, by omega⟩ = P.ascentWord ⟨p.val - 1, by omega⟩ ∨
            w ⟨p.val - 1, by omega⟩ = P.ascentWord ⟨p.val, by omega⟩ := by
        by_cases hu1 : P.ascentWord ⟨p.val - 1, by omega⟩ = true <;>
          by_cases hu2 : P.ascentWord ⟨p.val, by omega⟩ = true
        · left
          rw [hu1, hw_mid, decide_eq_true_iff]
          have h1 := (ascentWord_eq_true_iff P ⟨p.val - 1, by omega⟩).mp hu1
          have h2 := (ascentWord_eq_true_iff P ⟨p.val, by omega⟩).mp hu2
          exact (show P ⟨p.val - 1, by omega⟩ < P ⟨p.val, by omega⟩ by
            convert h1 using 2; ext; dsimp; omega).trans h2
        · simp only [Bool.not_eq_true] at hu2
          cases hwm : w ⟨p.val - 1, by omega⟩
          · right; exact hu2.symm
          · left; exact hu1.symm
        · simp only [Bool.not_eq_true] at hu1
          cases hwm : w ⟨p.val - 1, by omega⟩
          · left; exact hu1.symm
          · right; exact hu2.symm
        · simp only [Bool.not_eq_true] at hu1 hu2
          left
          rw [hu1, hw_mid, decide_eq_false_iff_not, not_lt]
          have h1 := (ascentWord_eq_false_iff P ⟨p.val - 1, by omega⟩).mp hu1
          have h2 := (ascentWord_eq_false_iff P ⟨p.val, by omega⟩).mp hu2
          exact le_of_lt (h2.trans (show P ⟨p.val, by omega⟩ < P ⟨p.val - 1, by omega⟩ by
            convert h1 using 2; ext; dsimp; omega))
      rcases hmid_or with hleft_eq | hright_eq
      · refine ⟨⟨p.val, hp_int⟩, fun j ↦ ?_⟩
        rcases lt_trichotomy j.val (p.val - 1) with hlt | heq | hgt
        · rw [succAbove_mk_lt ⟨p.val, hp_int⟩ j.val j.isLt (by dsimp; omega),
            ← hleft j (by omega)]
        · have hj : j = ⟨p.val - 1, by omega⟩ := Fin.ext heq
          rw [hj, succAbove_mk_lt ⟨p.val, hp_int⟩ (p.val - 1) (by omega) (by dsimp; omega),
            ← hleft_eq]
        · rw [succAbove_mk_ge ⟨p.val, hp_int⟩ j.val j.isLt (by dsimp; omega),
            ← hright j (by omega)]
      · refine ⟨⟨p.val - 1, by omega⟩, fun j ↦ ?_⟩
        rcases lt_trichotomy j.val (p.val - 1) with hlt | heq | hgt
        · rw [succAbove_mk_lt ⟨p.val - 1, by omega⟩ j.val j.isLt hlt, ← hleft j (by omega)]
        · have hj : j = ⟨p.val - 1, by omega⟩ := Fin.ext heq
          have hs : (⟨p.val - 1, by omega⟩ : Fin (d + 1)).succAbove ⟨p.val - 1, by omega⟩ =
              ⟨p.val, by omega⟩ :=
            (succAbove_mk_ge ⟨p.val - 1, by omega⟩ (p.val - 1) (by omega) le_rfl).trans
              (Fin.ext (by dsimp; omega))
          rw [hj, hs, ← hright_eq]
        · rw [succAbove_mk_ge ⟨p.val - 1, by omega⟩ j.val j.isLt (by dsimp; omega),
            ← hright j (by omega)]

private lemma false_of_shifted_strictOrder {α : Type*} (r : α → α → Prop)
    (htrans : ∀ {a b c}, r a b → r b c → r a c) (hirrefl : ∀ a, ¬ r a a) {m : ℕ} (hm : 1 ≤ m)
    (f g : ℕ → α) (hfg : ∀ k, k < m → f (k + 1) = g k)
    (hr : ∀ k, k < m → (r (f k) (f (k + 1)) ↔ r (g k) (g (k + 1))))
    (hend : g m = f 0) (h0 : r (f 0) (f 1)) : False := by
  have hind : ∀ k, k < m → r (f k) (f (k + 1)) ∧ r (f 0) (f (k + 1)) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨h0, h0⟩
    | succ k ih =>
      intro hk1
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hnext : r (f (k + 1)) (f (k + 2)) := by
        have hg := (hr k (by omega)).mp h1
        rwa [← hfg k (by omega), ← hfg (k + 1) hk1] at hg
      exact ⟨hnext, htrans h2 hnext⟩
  obtain ⟨hlast, h0_last⟩ := hind (m - 1) (by omega)
  have hg_end := (hr (m - 1) (by omega)).mp hlast
  have hm1 : m - 1 + 1 = m := by omega
  rw [← hfg (m - 1) (by omega), hm1, hend] at hg_end
  rw [hm1] at h0_last
  exact hirrefl (f 0) (htrans h0_last hg_end)

private lemma false_of_lt_symm_of_same_deletion_and_ascentWord {d : ℕ}
    {P Q : Perm (Fin (d + 2))} {x : Fin (d + 2)}
    (htau : ∀ i : Fin (d + 1), P ((P.symm x).succAbove i) = Q ((Q.symm x).succAbove i))
    (hasc : P.ascentWord = Q.ascentWord) (hpq : P.symm x < Q.symm x) : False := by
  let p := P.symm x
  let q := Q.symm x
  have hpq_val : p.val < q.val := hpq
  have hq_lt := q.isLt
  let m := q.val - p.val
  let f : ℕ → Fin (d + 2) := fun k ↦ if hk : p.val + k < d + 2 then P ⟨p.val + k, hk⟩ else x
  let g : ℕ → Fin (d + 2) := fun k ↦ if hk : p.val + k < d + 2 then Q ⟨p.val + k, hk⟩ else x
  have hf_eq : ∀ k (hk : p.val + k < d + 2), f k = P ⟨p.val + k, hk⟩ :=
    fun k hk ↦ dite_eq_left_of_eq_true (eq_true hk)
  have hg_eq : ∀ k (hk : p.val + k < d + 2), g k = Q ⟨p.val + k, hk⟩ :=
    fun k hk ↦ dite_eq_left_of_eq_true (eq_true hk)
  have hfg : ∀ k, k < m → f (k + 1) = g k := fun k hk ↦ by
    rw [hf_eq (k + 1) (by omega), hg_eq k (by omega)]
    have hsp : p.succAbove ⟨p.val + k, by omega⟩ = ⟨p.val + (k + 1), by omega⟩ :=
      (succAbove_mk_ge p (p.val + k) (by omega) (by omega)).trans (Fin.ext (by dsimp; omega))
    have hsq := succAbove_mk_lt q (p.val + k) (by omega) (by omega)
    have ht := htau ⟨p.val + k, by omega⟩
    change P (p.succAbove ⟨p.val + k, by omega⟩) = Q (q.succAbove ⟨p.val + k, by omega⟩) at ht
    rwa [hsp, hsq] at ht
  have hf_step : ∀ k (hk : p.val + (k + 1) < d + 2),
      f (k + 1) = P ⟨p.val + k + 1, by omega⟩ := fun k hk ↦
    (hf_eq (k + 1) hk).trans (congrArg P (Fin.ext (by dsimp; omega)))
  have hg_step : ∀ k (hk : p.val + (k + 1) < d + 2),
      g (k + 1) = Q ⟨p.val + k + 1, by omega⟩ := fun k hk ↦
    (hg_eq (k + 1) hk).trans (congrArg Q (Fin.ext (by dsimp; omega)))
  have hasc_fg : ∀ k, k < m → (f k < f (k + 1) ↔ g k < g (k + 1)) := fun k hk ↦ by
    rw [hf_eq k (by omega), hf_step k (by omega), hg_eq k (by omega), hg_step k (by omega)]
    have h := congrFun hasc ⟨p.val + k, by omega⟩
    simpa only [ascentWord_apply, decide_eq_decide] using h
  have hdesc_fg : ∀ k, k < m → (f (k + 1) < f k ↔ g (k + 1) < g k) := fun k hk ↦ by
    rw [hf_eq k (by omega), hf_step k (by omega), hg_eq k (by omega), hg_step k (by omega)]
    have h := congrFun hasc ⟨p.val + k, by omega⟩
    have hiff : (P.ascentWord ⟨p.val + k, by omega⟩ = false) ↔
        (Q.ascentWord ⟨p.val + k, by omega⟩ = false) := by rw [h]
    simpa only [ascentWord_eq_false_iff] using hiff
  have hf0 : f 0 = x := by
    rw [hf_eq 0 (by omega)]
    exact P.apply_symm_apply x
  have hend : g m = f 0 := by
    rw [hg_eq m (by omega), hf0]
    have hqm : (⟨p.val + m, by omega⟩ : Fin (d + 2)) = q := Fin.ext (by dsimp [m]; omega)
    rw [hqm]
    exact Q.apply_symm_apply x
  have hne01 : f 0 ≠ f 1 := by
    rw [hf_eq 0 (by omega), hf_eq 1 (by omega)]
    intro heq
    have hval := congrArg Fin.val (P.injective heq)
    dsimp at hval; omega
  rcases lt_or_gt_of_ne hne01 with hlt0 | hgt0
  · exact false_of_shifted_strictOrder (· < ·) (fun h1 h2 ↦ h1.trans h2) lt_irrefl
      (by omega) f g hfg hasc_fg hend hlt0
  · exact false_of_shifted_strictOrder (fun a b ↦ b < a) (fun h1 h2 ↦ h2.trans h1) lt_irrefl
      (by omega) f g hfg hdesc_fg hend hgt0

/-- **Levenshtein's VT single-value-deletion uniqueness**: if two permutations
`P, Q : Perm (Fin n)` induce the same relative position order on all elements distinct from
`x : Fin n` and have congruent Varshamov–Tenengolts ascent sums modulo `n`, then `P = Q`. -/
theorem eq_of_same_order_compl_of_vtAscentSum_modEq {n : ℕ} {P Q : Perm (Fin n)} (x : Fin n)
    (hord : ∀ y z : Fin n, y ≠ x → z ≠ x → (P.symm y < P.symm z ↔ Q.symm y < Q.symm z))
    (hvt : P.vtAscentSum ≡ Q.vtAscentSum [MOD n]) : P = Q := by
  match n with
  | 0 => exact Fin.elim0 x
  | 1 => exact Subsingleton.elim P Q
  | d + 2 =>
    let p := P.symm x
    let q := Q.symm x
    have htau_ne : ∀ i : Fin (d + 1), P (p.succAbove i) ≠ x := fun i heq ↦
      Fin.succAbove_ne p i (P.injective (heq.trans (P.apply_symm_apply x).symm))
    have hq_ne : ∀ i : Fin (d + 1), Q.symm (P (p.succAbove i)) ≠ q := fun i heq ↦
      htau_ne i (Q.symm.injective heq)
    let g : Fin (d + 1) → Fin (d + 1) := fun i ↦ (Fin.exists_succAbove_eq (hq_ne i)).choose
    have hg_spec : ∀ i : Fin (d + 1), q.succAbove (g i) = Q.symm (P (p.succAbove i)) := fun i ↦
      (Fin.exists_succAbove_eq (hq_ne i)).choose_spec
    have hg_mono : StrictMono g := fun i₁ i₂ hi ↦ by
      have hp_lt : P.symm (P (p.succAbove i₁)) < P.symm (P (p.succAbove i₂)) := by
        simpa only [symm_apply_apply, Fin.succAbove_lt_succAbove_iff] using hi
      have hq_lt := (hord _ _ (htau_ne i₁) (htau_ne i₂)).mp hp_lt
      rwa [← hg_spec i₁, ← hg_spec i₂, Fin.succAbove_lt_succAbove_iff] at hq_lt
    have htau : ∀ i : Fin (d + 1), P (p.succAbove i) = Q (q.succAbove i) := fun i ↦ by
      have hspec := hg_spec i
      rw [congrFun hg_mono.eq_id i] at hspec
      exact (Q.apply_symm_apply _).symm.trans (congrArg Q hspec.symm)
    obtain ⟨a, ha⟩ := exists_ascentWord_succAbove_eq P p
    obtain ⟨b, hb⟩ := exists_ascentWord_succAbove_eq Q q
    let w : Fin d → Bool := fun j ↦
      decide (Q (q.succAbove ⟨j.val, by omega⟩) < Q (q.succAbove ⟨j.val + 1, by omega⟩))
    have ha' : ∀ j : Fin d, P.ascentWord (a.succAbove j) = w j := fun j ↦ by
      simpa only [w, htau] using ha j
    have hmod_bin : binaryVtSum P.ascentWord ≡ binaryVtSum Q.ascentWord [MOD d + 2] := by
      simpa only [vtAscentSum_eq_sum_ascentWord, binaryVtSum] using hvt
    have hasc : P.ascentWord = Q.ascentWord :=
      binaryVt_unique_of_common_deletion ha' hb hmod_bin
    have hpq_eq : p = q := by
      rcases lt_trichotomy p q with hlt | heq | hgt
      · exact False.elim (false_of_lt_symm_of_same_deletion_and_ascentWord htau hasc hlt)
      · exact heq
      · exact False.elim (false_of_lt_symm_of_same_deletion_and_ascentWord
          (fun i ↦ (htau i).symm) hasc.symm hgt)
    refine Equiv.ext fun k ↦ Fin.succAboveCases p ?_ ?_ k
    · change P p = Q p
      rw [P.apply_symm_apply x, hpq_eq, Q.apply_symm_apply x]
    · intro i
      change P (p.succAbove i) = Q (p.succAbove i)
      exact (htau i).trans (congrArg Q (congrArg (·.succAbove i) hpq_eq.symm))

/-- Contrapositive form of VT single-value-deletion uniqueness: distinct permutations inducing the
same order on `{y : Fin n | y ≠ x}` have incongruent `vtAscentSum` modulo `n`. -/
theorem vtAscentSum_ne_of_same_deletion {n : ℕ} {P Q : Perm (Fin n)} (hne : P ≠ Q) (x : Fin n)
    (hord : ∀ y z : Fin n, y ≠ x → z ≠ x → (P.symm y < P.symm z ↔ Q.symm y < Q.symm z)) :
    P.vtAscentSum % n ≠ Q.vtAscentSum % n :=
  fun hmod ↦ hne (eq_of_same_order_compl_of_vtAscentSum_modEq x hord hmod)

end VtDeletionUniqueness

section ValueSubpermAndShattering

/-- The standardized subpermutation in `Perm (Fin X.card)` induced by `P : Perm (Fin n)` on a
value subset `X ⊆ Fin n`, obtained by reading the elements of `X` in the left-to-right position
order in which they appear in `(P 0, P 1, ..., P (n - 1))` and standardizing to `Fin X.card`. -/
def valueSubperm {n : ℕ} (P : Perm (Fin n)) (X : Finset (Fin n)) : Perm (Fin X.card) :=
  if hX : 0 < X.card then
    (PatternPerm.ofTuple hX
      (fun i : Fin X.card ↦
        P (PatternPerm.enumFinset (X.map P.symm.toEmbedding)
          (i.cast (Finset.card_map _).symm)))
      (P.injective.comp ((PatternPerm.enumFinset _).injective.comp
        fun {_ _} h ↦ Fin.ext (by simpa using congrArg Fin.val h)))).perm
  else
    1

theorem valueSubperm_def {n : ℕ} (P : Perm (Fin n)) (X : Finset (Fin n)) :
    P.valueSubperm X =
      if hX : 0 < X.card then
        (PatternPerm.ofTuple hX
          (fun i : Fin X.card ↦
            P (PatternPerm.enumFinset (X.map P.symm.toEmbedding)
              (i.cast (Finset.card_map _).symm)))
          (P.injective.comp ((PatternPerm.enumFinset _).injective.comp
            fun {_ _} h ↦ Fin.ext (by simpa using congrArg Fin.val h)))).perm
      else
        1 :=
  by rfl

/-- `P.valueSubperm X` is order-isomorphic to the sequence of values in `X` read in increasing
order of their positions in `P`. -/
theorem isOrderIsomorphic_valueSubperm {n : ℕ} (P : Perm (Fin n)) (X : Finset (Fin n)) :
    IsOrderIsomorphic (P.valueSubperm X)
      (fun i : Fin X.card ↦
        P (PatternPerm.enumFinset (X.map P.symm.toEmbedding)
          (i.cast (Finset.card_map _).symm))) := by
  by_cases hX : 0 < X.card
  · have h : P.valueSubperm X =
        (PatternPerm.ofTuple hX
          (fun i : Fin X.card ↦
            P (PatternPerm.enumFinset (X.map P.symm.toEmbedding)
              (i.cast (Finset.card_map _).symm)))
          (P.injective.comp ((PatternPerm.enumFinset _).injective.comp
            fun {_ _} h ↦ Fin.ext (by simpa using congrArg Fin.val h)))).perm :=
      (valueSubperm_def P X).trans (dite_eq_left_of_eq_true (eq_true hX))
    rw [h]
    exact PatternPerm.isOrderIsomorphic_ofTuple hX _ _
  · exact fun i ↦ absurd i.isLt (by omega)

/-- Evaluating the increasing enumeration of `X` at `P.valueSubperm X i` recovers the `i`-th
element of `X` appearing in `P`. -/
theorem enumFinset_valueSubperm_apply {n : ℕ} (P : Perm (Fin n)) (X : Finset (Fin n))
    (i : Fin X.card) :
    PatternPerm.enumFinset X (P.valueSubperm X i) =
      P (PatternPerm.enumFinset (X.map P.symm.toEmbedding)
        (i.cast (Finset.card_map _).symm)) := by
  let S := X.map P.symm.toEmbedding
  let f : Fin X.card → Fin n := fun k ↦
    P (PatternPerm.enumFinset S (k.cast (Finset.card_map _).symm))
  have hf_mem : ∀ k : Fin X.card, f k ∈ X := fun k ↦ by
    have hmem := PatternPerm.enumFinset_mem S (k.cast (Finset.card_map _).symm)
    rcases Finset.mem_map.mp hmem with ⟨a, ha, hpa⟩
    simp only [Equiv.coe_toEmbedding] at hpa
    have hfa : f k = a := by dsimp [f]; rw [← hpa, apply_symm_apply]
    exact hfa ▸ ha
  have hf_inj : Function.Injective f :=
    P.injective.comp ((PatternPerm.enumFinset S).injective.comp
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  let g : Fin X.card → Fin X.card := fun k ↦ (X.orderIsoOfFin rfl).symm ⟨f k, hf_mem k⟩
  have hg_apply : ∀ k : Fin X.card, PatternPerm.enumFinset X (g k) = f k := fun k ↦ by
    rw [PatternPerm.enumFinset_eq_orderEmbOfFin]
    change ((X.orderIsoOfFin rfl (g k) : X) : Fin n) = f k
    simp [g]
  have hg_inj : Function.Injective g := fun k₁ k₂ hk ↦
    hf_inj (by rw [← hg_apply k₁, ← hg_apply k₂, hk])
  let σ : Perm (Fin X.card) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hσ_iso : IsOrderIsomorphic σ f := fun k₁ k₂ ↦ by
    change g k₁ < g k₂ ↔ f k₁ < f k₂
    rw [← (PatternPerm.enumFinset X).lt_iff_lt, hg_apply k₁, hg_apply k₂]
  have heq : P.valueSubperm X = σ :=
    IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
      ((isOrderIsomorphic_valueSubperm P X).trans hσ_iso.symm)
  rw [heq]; exact hg_apply i

/-- Position of the `r`-th smallest element of `X` in `P` in terms of `(P.valueSubperm X).symm r`.
-/
theorem symm_enumFinset_eq_valueSubperm_symm {n : ℕ} (P : Perm (Fin n)) (X : Finset (Fin n))
    (r : Fin X.card) :
    P.symm (PatternPerm.enumFinset X r) =
      PatternPerm.enumFinset (X.map P.symm.toEmbedding)
        (((P.valueSubperm X).symm r).cast (Finset.card_map _).symm) := by
  have h := enumFinset_valueSubperm_apply P X ((P.valueSubperm X).symm r)
  rw [apply_symm_apply] at h
  exact (congrArg P.symm h).trans (symm_apply_apply P _)

/-- `(P.valueSubperm X).symm` is order-isomorphic to the sequence of positions `P.symm x` as `x`
ranges over `X` in increasing value order. -/
theorem isOrderIsomorphic_valueSubperm_symm {n : ℕ} (P : Perm (Fin n)) (X : Finset (Fin n)) :
    IsOrderIsomorphic (P.valueSubperm X).symm
      (fun r : Fin X.card ↦ P.symm (PatternPerm.enumFinset X r)) := by
  intro r₁ r₂; dsimp only
  rw [symm_enumFinset_eq_valueSubperm_symm, symm_enumFinset_eq_valueSubperm_symm,
    (PatternPerm.enumFinset _).lt_iff_lt]
  simp

/-- Two permutations induce the same subpermutation on `X` if and only if they place every pair of
elements of `X` in the same relative position order. -/
theorem valueSubperm_eq_iff {n : ℕ} (P Q : Perm (Fin n)) (X : Finset (Fin n)) :
    P.valueSubperm X = Q.valueSubperm X ↔
      ∀ y ∈ X, ∀ z ∈ X, (P.symm y < P.symm z ↔ Q.symm y < Q.symm z) := by
  constructor
  · intro heq y hy z hz
    have hy' : y ∈ Finset.univ.map (PatternPerm.enumFinset X).toEmbedding := by
      simpa only [PatternPerm.map_univ_enumFinset] using hy
    have hz' : z ∈ Finset.univ.map (PatternPerm.enumFinset X).toEmbedding := by
      simpa only [PatternPerm.map_univ_enumFinset] using hz
    rcases Finset.mem_map.mp hy' with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp hz' with ⟨r₂, _, rfl⟩
    exact (isOrderIsomorphic_valueSubperm_symm P X r₁ r₂).symm.trans
      (heq ▸ isOrderIsomorphic_valueSubperm_symm Q X r₁ r₂)
  · intro hord
    exact Equiv.symm_bijective.injective <|
      IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun r₁ r₂ ↦
        (isOrderIsomorphic_valueSubperm_symm P X r₁ r₂).trans
          ((hord _ (PatternPerm.enumFinset_mem X r₁) _ (PatternPerm.enumFinset_mem X r₂)).trans
            (isOrderIsomorphic_valueSubperm_symm Q X r₁ r₂).symm)

/-- A family `𝒮` of permutations of `Fin n` shatters (scrambles) a value subset `X ⊆ Fin n` if
restricting permutations in `𝒮` to the values in `X` realizes every permutation in
`Perm (Fin X.card)`. -/
def ShattersValues {n : ℕ} (𝒮 : Finset (Perm (Fin n))) (X : Finset (Fin n)) : Prop :=
  𝒮.image (fun P ↦ P.valueSubperm X) = Finset.univ

theorem shattersValues_def {n : ℕ} (𝒮 : Finset (Perm (Fin n))) (X : Finset (Fin n)) :
    ShattersValues 𝒮 X ↔ 𝒮.image (fun P ↦ P.valueSubperm X) = Finset.univ :=
  by rfl

/-- `𝒮` shatters `X` iff every permutation of `Fin X.card` occurs as `P.valueSubperm X` for some
`P ∈ 𝒮`. -/
theorem shattersValues_iff_forall {n : ℕ} {𝒮 : Finset (Perm (Fin n))} {X : Finset (Fin n)} :
    ShattersValues 𝒮 X ↔ ∀ π : Perm (Fin X.card), ∃ P ∈ 𝒮, P.valueSubperm X = π := by
  rw [shattersValues_def, Finset.eq_univ_iff_forall]
  simp only [Finset.mem_image]

/-- `𝒮` shatters `X` iff the image `{P.valueSubperm X | P ∈ 𝒮}` has cardinality `X.card!`. -/
theorem shattersValues_iff_card_image {n : ℕ} {𝒮 : Finset (Perm (Fin n))} {X : Finset (Fin n)} :
    ShattersValues 𝒮 X ↔ (𝒮.image (fun P ↦ P.valueSubperm X)).card = X.card.factorial := by
  rw [shattersValues_def, ← Finset.card_eq_iff_eq_univ, Fintype.card_perm, Fintype.card_fin]

/-- Any family shattering `X` has cardinality at least `X.card!`. -/
theorem card_ge_factorial_of_shattersValues {n : ℕ} {𝒮 : Finset (Perm (Fin n))}
    {X : Finset (Fin n)} (h : ShattersValues 𝒮 X) :
    X.card.factorial ≤ 𝒮.card := by
  rw [← shattersValues_iff_card_image.mp h]
  exact Finset.card_image_le

/-- Characterization of shattering a `k`-subset `X` via matching position order of every pattern
`R : Perm (Fin k)` on `X.orderEmbOfFin hX`. -/
theorem shattersValues_iff_forall_perm_orderEmbOfFin {n k : ℕ} {𝒮 : Finset (Perm (Fin n))}
    {X : Finset (Fin n)} (hX : X.card = k) :
    ShattersValues 𝒮 X ↔
      ∀ R : Perm (Fin k), ∃ P ∈ 𝒮, ∀ i j : Fin k,
        P.symm (X.orderEmbOfFin hX i) < P.symm (X.orderEmbOfFin hX j) ↔ R.symm i < R.symm j := by
  subst hX
  rw [shattersValues_iff_forall]
  refine ⟨fun h R ↦ ?_, fun h R ↦ ?_⟩
  · obtain ⟨P, hP, hPR⟩ := h R
    refine ⟨P, hP, fun i j ↦ ?_⟩
    rw [← PatternPerm.enumFinset_eq_orderEmbOfFin, ← hPR]
    exact (isOrderIsomorphic_valueSubperm_symm P X i j).symm
  · obtain ⟨P, hP, hPR⟩ := h R
    refine ⟨P, hP, Equiv.symm_bijective.injective <|
      IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_⟩
    refine (isOrderIsomorphic_valueSubperm_symm P X i j).trans ?_
    dsimp only
    rw [PatternPerm.enumFinset_eq_orderEmbOfFin]
    exact hPR i j

/-- Characterization of shattering a `k`-subset `X` via `IsOrderIsomorphic` on positions. -/
theorem shattersValues_iff_forall_isOrderIsomorphic_orderEmbOfFin {n k : ℕ}
    {𝒮 : Finset (Perm (Fin n))} {X : Finset (Fin n)} (hX : X.card = k) :
    ShattersValues 𝒮 X ↔
      ∀ σ : Perm (Fin k), ∃ P ∈ 𝒮,
        IsOrderIsomorphic (fun i : Fin k ↦ P.symm (X.orderEmbOfFin hX i)) σ := by
  rw [shattersValues_iff_forall_perm_orderEmbOfFin hX]
  exact ⟨fun h σ ↦ h σ.symm, fun h R ↦ h R.symm⟩

/-- Characterization of shattering a `k`-subset `X` via realizing every injective enumeration of
`X` in strictly increasing position order. -/
theorem shattersValues_iff_forall_strictMono {n k : ℕ} {𝒮 : Finset (Perm (Fin n))}
    {X : Finset (Fin n)} (hX : X.card = k) :
    ShattersValues 𝒮 X ↔
      ∀ f : Fin k → Fin n, Function.Injective f → Finset.univ.image f = X →
        ∃ P ∈ 𝒮, StrictMono (P.symm ∘ f) := by
  subst hX
  rw [shattersValues_iff_forall]
  refine ⟨fun h f hf himg ↦ ?_, fun h π ↦ ?_⟩
  · have hf_mem : ∀ i : Fin X.card, f i ∈ X := fun i ↦
      himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    let g : Fin X.card → Fin X.card := fun i ↦ (X.orderIsoOfFin rfl).symm ⟨f i, hf_mem i⟩
    have hg_apply : ∀ i : Fin X.card, PatternPerm.enumFinset X (g i) = f i := fun i ↦ by
      rw [PatternPerm.enumFinset_eq_orderEmbOfFin]
      change ((X.orderIsoOfFin rfl (g i) : X) : Fin n) = f i; simp [g]
    have hg_inj : Function.Injective g := fun i₁ i₂ hi ↦
      hf (by rw [← hg_apply i₁, ← hg_apply i₂, hi])
    let π : Perm (Fin X.card) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    obtain ⟨P, hP, hPπ⟩ := h π
    refine ⟨P, hP, fun i₁ i₂ hi ↦ ?_⟩
    have hπ_symm : ∀ i : Fin X.card, (P.valueSubperm X).symm (g i) = i := fun i ↦ by
      rw [hPπ]; exact π.symm_apply_apply i
    change P.symm (f i₁) < P.symm (f i₂)
    rw [← hg_apply i₁, ← hg_apply i₂]
    exact (isOrderIsomorphic_valueSubperm_symm P X (g i₁) (g i₂)).mp
      (by rw [hπ_symm i₁, hπ_symm i₂]; exact hi)
  · let f : Fin X.card → Fin n := fun i ↦ PatternPerm.enumFinset X (π i)
    have hf_inj : Function.Injective f := (PatternPerm.enumFinset X).injective.comp π.injective
    have hf_img : Finset.univ.image f = X := by
      ext x
      simp only [f, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨i, rfl⟩; exact PatternPerm.enumFinset_mem X (π i)
      · have hx' : x ∈ Finset.univ.map (PatternPerm.enumFinset X).toEmbedding := by
          simpa only [PatternPerm.map_univ_enumFinset] using hx
        rcases Finset.mem_map.mp hx' with ⟨r, _, rfl⟩
        exact ⟨π.symm r, by simp⟩
    obtain ⟨P, hP, hsm⟩ := h f hf_inj hf_img
    refine ⟨P, hP, Equiv.symm_bijective.injective <|
      IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun r₁ r₂ ↦ ?_⟩
    refine (isOrderIsomorphic_valueSubperm_symm P X r₁ r₂).trans ?_
    dsimp only
    have h1 : PatternPerm.enumFinset X r₁ = f (π.symm r₁) := by simp [f]
    have h2 : PatternPerm.enumFinset X r₂ = f (π.symm r₂) := by simp [f]
    rw [h1, h2]
    exact hsm.lt_iff_lt

@[simp, grind =] theorem shattersValues_empty {n : ℕ} {𝒮 : Finset (Perm (Fin n))} :
    ShattersValues 𝒮 ∅ ↔ 𝒮.Nonempty := by
  rw [shattersValues_iff_forall]
  refine ⟨fun h ↦ let ⟨P, hP, _⟩ := h 1; ⟨P, hP⟩, fun ⟨P, hP⟩ π ↦ ?_⟩
  have : Subsingleton (Perm (Fin (∅ : Finset (Fin n)).card)) := by
    rw [Finset.card_empty]; infer_instance
  exact ⟨P, hP, Subsingleton.elim _ _⟩

private lemma exists_inj_extending_subset {n : ℕ} {X Y : Finset (Fin n)} (hXY : X ⊆ Y)
    {f : Fin X.card → Fin n} (hf : Function.Injective f) (himg : Finset.univ.image f = X) :
    ∃ g : Fin Y.card → Fin n, Function.Injective g ∧ Finset.univ.image g = Y ∧
      ∀ i : Fin X.card, g ⟨i.val, i.isLt.trans_le (Finset.card_le_card hXY)⟩ = f i := by
  let Z := Y \ X
  have hcard : Z.card + X.card = Y.card := Finset.card_sdiff_add_card_eq_card hXY
  have hf_mem : ∀ i : Fin X.card, f i ∈ X := fun i ↦
    himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let g : Fin Y.card → Fin n := fun t ↦
    if ht : t.val < X.card then f ⟨t.val, ht⟩
    else PatternPerm.enumFinset Z ⟨t.val - X.card, by omega⟩
  have hg_inj : Function.Injective g := fun t₁ t₂ hg ↦ by
    dsimp only [g] at hg
    split_ifs at hg with h1 h2 h2
    · have hval := congrArg Fin.val (hf hg); dsimp at hval; exact Fin.ext hval
    · have hm1 := hf_mem ⟨t₁.val, h1⟩
      rw [hg] at hm1
      exact absurd hm1 (Finset.mem_sdiff.mp (PatternPerm.enumFinset_mem Z _)).2
    · have hm2 := hf_mem ⟨t₂.val, h2⟩
      rw [← hg] at hm2
      exact absurd hm2 (Finset.mem_sdiff.mp (PatternPerm.enumFinset_mem Z _)).2
    · have hval := congrArg Fin.val ((PatternPerm.enumFinset Z).injective hg)
      dsimp at hval; exact Fin.ext (by omega)
  have hg_img : Finset.univ.image g = Y := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      dsimp only [g]; split_ifs with ht
      · exact hXY (hf_mem ⟨t.val, ht⟩)
      · exact (Finset.mem_sdiff.mp (PatternPerm.enumFinset_mem Z _)).1
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  exact ⟨g, hg_inj, hg_img, fun i ↦ dite_eq_left_of_eq_true (eq_true i.isLt)⟩

/-- The full symmetric group `Finset.univ` shatters every subset `X ⊆ Fin n`. -/
@[simp] theorem univ_shattersValues {n : ℕ} (X : Finset (Fin n)) :
    ShattersValues Finset.univ X := by
  rw [shattersValues_iff_forall_strictMono rfl]
  intro f hf himg
  obtain ⟨g, hg_inj, _, hg_ext⟩ := exists_inj_extending_subset (Finset.subset_univ X) hf himg
  let g' : Fin n → Fin n := fun i ↦
    g ⟨i.val, by rw [Finset.card_univ, Fintype.card_fin]; exact i.isLt⟩
  have hg'_inj : Function.Injective g' := fun i₁ i₂ h ↦ by
    have hval := congrArg Fin.val (hg_inj h); dsimp at hval; exact Fin.ext hval
  let P : Perm (Fin n) := Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg'_inj)
  refine ⟨P, Finset.mem_univ P, fun i₁ i₂ hi ↦ ?_⟩
  have hPsymm : ∀ i : Fin X.card,
      P.symm (f i) = ⟨i.val, i.isLt.trans_le
        ((Finset.card_le_card (Finset.subset_univ X)).trans_eq (by simp))⟩ := fun i ↦
    P.injective ((apply_symm_apply P (f i)).trans (hg_ext i).symm)
  change P.symm (f i₁) < P.symm (f i₂)
  rw [hPsymm i₁, hPsymm i₂]
  exact hi

/-- Monotonicity of `ShattersValues` in the permutation family. -/
theorem ShattersValues.mono {n : ℕ} {𝒮 𝒯 : Finset (Perm (Fin n))} {X : Finset (Fin n)}
    (hsub : 𝒮 ⊆ 𝒯) (h : ShattersValues 𝒮 X) : ShattersValues 𝒯 X := by
  rw [shattersValues_iff_forall] at h ⊢
  exact fun π ↦ let ⟨P, hP, hπ⟩ := h π; ⟨P, hsub hP, hπ⟩

/-- Downward closure of `ShattersValues` under subset inclusion: if `𝒮` shatters `Y` and `X ⊆ Y`,
then `𝒮` shatters `X`. -/
theorem ShattersValues.subset {n : ℕ} {𝒮 : Finset (Perm (Fin n))} {X Y : Finset (Fin n)}
    (hXY : X ⊆ Y) (h : ShattersValues 𝒮 Y) : ShattersValues 𝒮 X := by
  rw [shattersValues_iff_forall_strictMono rfl]
  intro f hf himg
  obtain ⟨g, hg_inj, hg_img, hg_ext⟩ := exists_inj_extending_subset hXY hf himg
  obtain ⟨P, hP, hsm⟩ := (shattersValues_iff_forall_strictMono rfl).mp h g hg_inj hg_img
  refine ⟨P, hP, fun i₁ i₂ hi ↦ ?_⟩
  change P.symm (f i₁) < P.symm (f i₂)
  rw [← hg_ext i₁, ← hg_ext i₂]
  exact hsm (show (⟨i₁.val, _⟩ : Fin Y.card) < ⟨i₂.val, _⟩ from hi)

end ValueSubpermAndShattering

section LevenshteinTheorem

private lemma exists_compl_singleton_of_card_eq {k : ℕ} {X : Finset (Fin (k + 1))}
    (hX : X.card = k) : ∃ x : Fin (k + 1), ∀ y : Fin (k + 1), y ∈ X ↔ y ≠ x := by
  have hcard : (Finset.univ \ X).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hX]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  refine ⟨x, fun y ↦ ?_⟩
  have hmem : y ∈ Finset.univ \ X ↔ y = x := by rw [hx, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
  exact (not_iff_comm.mp hmem).symm

/-- Restricting to any `k`-subset `X` of `Fin (k + 1)` is injective on
`vtAscentCode (k + 1) r`. -/
theorem vtAscentCode_injOn_valueSubperm (k r : ℕ) {X : Finset (Fin (k + 1))} (hX : X.card = k) :
    Set.InjOn (fun P : Perm (Fin (k + 1)) ↦ P.valueSubperm X) (vtAscentCode (k + 1) r) := by
  obtain ⟨x, hx⟩ := exists_compl_singleton_of_card_eq hX
  intro P hP Q hQ heq
  rw [Finset.mem_coe, mem_vtAscentCode] at hP hQ
  have hord_X := (valueSubperm_eq_iff P Q X).mp heq
  exact eq_of_same_order_compl_of_vtAscentSum_modEq x
    (fun y z hy hz ↦ hord_X y ((hx y).mpr hy) z ((hx z).mpr hz))
    (hP.trans hQ.symm)

private lemma card_vtAscentCode_succ_le (k r : ℕ) :
    (vtAscentCode (k + 1) r).card ≤ k.factorial := by
  let X₀ : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
  have hX₀ : X₀.card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  calc
    (vtAscentCode (k + 1) r).card
      = ((vtAscentCode (k + 1) r).image (fun P ↦ P.valueSubperm X₀)).card :=
        (Finset.card_image_of_injOn (vtAscentCode_injOn_valueSubperm k r hX₀)).symm
    _ ≤ Fintype.card (Perm (Fin X₀.card)) := Finset.card_le_univ _
    _ = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin, hX₀]

/-- Every residue class `vtAscentCode (k + 1) r` in `Perm (Fin (k + 1))` has exact cardinality
`k!`. -/
@[simp, grind =] theorem card_vtAscentCode_succ (k r : ℕ) :
    (vtAscentCode (k + 1) r).card = k.factorial := by
  let r₀ : Fin (k + 1) := ⟨r % (k + 1), Nat.mod_lt r (Nat.succ_pos k)⟩
  rw [← vtAscentCode_mod (k + 1) r]
  change (vtAscentCode (k + 1) r₀.val).card = k.factorial
  have hpart : (Finset.univ : Finset (Perm (Fin (k + 1)))) =
      Finset.univ.biUnion (fun s : Fin (k + 1) ↦ vtAscentCode (k + 1) s.val) := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_biUnion, mem_vtAscentCode, true_and, true_iff]
    exact ⟨⟨P.vtAscentSum % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩,
      (Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos k))).symm⟩
  have hdisj : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (fun s : Fin (k + 1) ↦ vtAscentCode (k + 1) s.val) := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun P hP1 hP2 ↦ hne (Fin.ext ?_)
    rw [mem_vtAscentCode, Nat.mod_eq_of_lt s₁.isLt] at hP1
    rw [mem_vtAscentCode, Nat.mod_eq_of_lt s₂.isLt] at hP2
    exact hP1.symm.trans hP2
  have hsum :
      (∑ s : Fin (k + 1), (vtAscentCode (k + 1) s.val).card) =
        ∑ _s : Fin (k + 1), k.factorial := by
    rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.factorial_succ]
  by_contra hne
  have hlt_r₀ : (vtAscentCode (k + 1) r₀.val).card < k.factorial :=
    lt_of_le_of_ne (card_vtAscentCode_succ_le k r₀.val) hne
  exact absurd hsum
    (Finset.sum_lt_sum (fun s _ ↦ card_vtAscentCode_succ_le k s.val)
      ⟨r₀, Finset.mem_univ r₀, hlt_r₀⟩).ne

/-- For every `0 < n` and every `r : ℕ`, `(vtAscentCode n r).card = (n - 1)!`. -/
theorem card_vtAscentCode {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (vtAscentCode n r).card = (n - 1).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact card_vtAscentCode_succ k r

/-- **Levenshtein's Perfect Scrambling Theorem (1991)**: for every `k : ℕ` and every residue
`r : ℕ`, the VT ascent code `vtAscentCode (k + 1) r` shatters every `k`-element subset of
`Fin (k + 1)`. -/
theorem vtAscentCode_shatters (k r : ℕ) {X : Finset (Fin (k + 1))} (hX : X.card = k) :
    ShattersValues (vtAscentCode (k + 1) r) X := by
  rw [shattersValues_iff_card_image,
    Finset.card_image_of_injOn (vtAscentCode_injOn_valueSubperm k r hX),
    card_vtAscentCode_succ, hX]

/-- Every permutation of a `k`-subset `X ⊆ Fin (k + 1)` is induced by a **unique** codeword in
`vtAscentCode (k + 1) r`. -/
theorem existsUnique_mem_vtAscentCode_valueSubperm (k r : ℕ) {X : Finset (Fin (k + 1))}
    (hX : X.card = k) (π : Perm (Fin X.card)) :
    ∃! P : Perm (Fin (k + 1)), P ∈ vtAscentCode (k + 1) r ∧ P.valueSubperm X = π := by
  obtain ⟨P, hP, hπ⟩ := shattersValues_iff_forall.mp (vtAscentCode_shatters k r hX) π
  exact ⟨P, ⟨hP, hπ⟩, fun Q ⟨hQ, hQπ⟩ ↦
    vtAscentCode_injOn_valueSubperm k r hX hQ hP (hQπ.trans hπ.symm)⟩

/-- `vtAscentCode (k + 1) r` shatters every subset `X ⊆ Fin (k + 1)` of size `X.card ≤ k`. -/
theorem vtAscentCode_shatters_of_card_le (k r : ℕ) {X : Finset (Fin (k + 1))}
    (hX : X.card ≤ k) : ShattersValues (vtAscentCode (k + 1) r) X := by
  have hne : X ≠ Finset.univ := fun heq ↦ by
    rw [heq, Finset.card_univ, Fintype.card_fin] at hX; omega
  obtain ⟨x, _, hx_not_mem⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ X, hne⟩)
  have hsub : X ⊆ Finset.univ.erase x :=
    fun y hy ↦ Finset.mem_erase.mpr ⟨fun hyx ↦ hx_not_mem (hyx ▸ hy), Finset.mem_univ y⟩
  have hcard : (Finset.univ.erase x).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]; omega
  exact (vtAscentCode_shatters k r hcard).subset hsub

/-- For every `k : ℕ`, there exists a perfect scrambling permutation family of size `k!` in
`Perm (Fin (k + 1))` that shatters every `k`-element subset of `Fin (k + 1)`. -/
theorem exists_perfect_scrambling_succ (k : ℕ) :
    ∃ 𝒬 : Finset (Perm (Fin (k + 1))),
      𝒬.card = k.factorial ∧ ∀ X : Finset (Fin (k + 1)), X.card = k → ShattersValues 𝒬 X :=
  ⟨vtAscentCode (k + 1) 0, card_vtAscentCode_succ k 0, fun _ hX ↦ vtAscentCode_shatters k 0 hX⟩

end LevenshteinTheorem

section SmallWitnesses

/-- Concrete benchmark: Levenshtein's perfect 3-scrambling code `vtAscentCode 4 0` in `S_4` has
cardinality `6 = 3!`. -/
theorem card_vtAscentCode_four_zero : (vtAscentCode 4 0).card = 6 :=
  card_vtAscentCode_succ 3 0

/-- Non-triviality witness: not every nonempty family in `Perm (Fin 4)` shatters all `3`-element
subsets (for instance, `{1}` fails to shatter `{0, 1, 2}`). -/
theorem exists_not_shattersValues_four :
    ∃ (𝒬 : Finset (Perm (Fin 4))) (X : Finset (Fin 4)),
      𝒬.Nonempty ∧ X.card = 3 ∧ ¬ ShattersValues 𝒬 X := by
  refine ⟨{1}, Finset.univ.erase 3, Finset.singleton_nonempty 1, by decide, fun h ↦ ?_⟩
  have hcard := card_ge_factorial_of_shattersValues h
  have hX : (Finset.univ.erase (3 : Fin 4)).card = 3 := by decide
  rw [hX, Finset.card_singleton] at hcard
  exact absurd hcard (by decide)

end SmallWitnesses

end Equiv.Perm

end
