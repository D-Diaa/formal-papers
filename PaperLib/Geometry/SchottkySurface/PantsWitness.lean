/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SchottkySurface.PairStepForest

/-!
# Odd-Length Pair-of-Pants Sharpness Witness for the Diop–Gaye Bound

Explicit family of primitive odd-length closed curves $w_n = a (a \bar{b})^n$ in
`FreeGroup (Fin 2)` realizing equality in the odd-length Diop–Gaye self-intersection bound on a
pair of pants (`SymbolicCoding.pantsOrder`): $L(w_n) = 2n + 1$, $(k_a, k_b) = (n + 1, n)$, and
$i_{\tau_{\mathrm{pants}}}([w_n]) = n^2 + n = (L(w_n)^2 - 1) / 4$.

## Main declarations

- `SymbolicCoding.pantsWitnessWord`, `SymbolicCoding.pantsWitnessWord_def`,
  `SymbolicCoding.length_pantsWitnessWord`, `SymbolicCoding.pantsWitnessWord_ne_nil`,
  `SymbolicCoding.letterCountA_pantsWitnessWord`, `SymbolicCoding.letterCountB_pantsWitnessWord`,
  `SymbolicCoding.isCyclicallyReduced_pantsWitnessWord`,
  `SymbolicCoding.not_isProperPower_pantsWitnessWord`: the signed word $w_n = a (a \bar{b})^n$,
  its length $2n + 1$, generator counts $(n + 1, n)$, cyclic reducedness, and primitivity.
- `SymbolicCoding.pantsWitnessCurve`, `SymbolicCoding.pantsWitnessCurve_def`,
  `SymbolicCoding.isPrimitiveCurve_pantsWitnessCurve`,
  `SymbolicCoding.combinatorialLength_pantsWitnessCurve`: the corresponding primitive unoriented
  curve class $\gamma_n = [w_n] \in \mathcal{C}(F_2)$ of combinatorial length $2n + 1$.
- `SymbolicCoding.wordSelfIntersection_pantsWitnessWord`,
  `SymbolicCoding.curveSelfIntersection_pantsWitnessCurve`,
  `SymbolicCoding.exists_diop_gaye_sharp_odd`: exact self-intersection count $n^2 + n$ under
  `SymbolicCoding.pantsOrder` and sharpness of the odd-length Diop–Gaye bound.
-/

@[expose] public section

namespace SymbolicCoding

open FreeGroup
open FreeGroup.SignedGen (bar bar_bar)

/-! ### The Odd-Length Pair-of-Pants Witness Word -/

section PantsWitnessWord

/-- Odd-length witness word $w_n = a (a \bar{b})^n$ of length $2n + 1$ over `Fin 2 × Bool`. -/
def pantsWitnessWord (n : ℕ) : List (Fin 2 × Bool) :=
  genA :: (List.replicate n [genA, genBBar]).flatten

lemma pantsWitnessWord_def (n : ℕ) :
    pantsWitnessWord n = genA :: (List.replicate n [genA, genBBar]).flatten := rfl

private lemma length_flatten_replicate_pair (n : ℕ) :
    (List.replicate n [genA, genBBar]).flatten.length = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Length of `SymbolicCoding.pantsWitnessWord n` is `2 * n + 1`. -/
@[simp, grind =]
lemma length_pantsWitnessWord (n : ℕ) : (pantsWitnessWord n).length = 2 * n + 1 := by
  rw [pantsWitnessWord_def, List.length_cons, length_flatten_replicate_pair]

/-- `SymbolicCoding.pantsWitnessWord n` is always nonempty. -/
@[simp]
lemma pantsWitnessWord_ne_nil (n : ℕ) : pantsWitnessWord n ≠ [] :=
  List.cons_ne_nil _ _

private lemma letterCountA_flatten_replicate_pair (n : ℕ) :
    letterCountA (List.replicate n [genA, genBBar]).flatten = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, letterCountA_append, ih]
    simp only [letterCountA_cons, letterCountA_nil, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    omega

/-- Generator-$a$ letter count of `SymbolicCoding.pantsWitnessWord n` is `n + 1`. -/
@[simp, grind =]
lemma letterCountA_pantsWitnessWord (n : ℕ) : letterCountA (pantsWitnessWord n) = n + 1 := by
  rw [pantsWitnessWord_def, letterCountA_cons, letterCountA_flatten_replicate_pair]
  simp only [↓reduceIte]; omega

/-- Generator-$b$ letter count of `SymbolicCoding.pantsWitnessWord n` is `n`. -/
@[simp, grind =]
lemma letterCountB_pantsWitnessWord (n : ℕ) : letterCountB (pantsWitnessWord n) = n := by
  have hsum := letterCountA_add_letterCountB (pantsWitnessWord n)
  rw [letterCountA_pantsWitnessWord, length_pantsWitnessWord] at hsum; omega

private lemma getElem_flatten_replicate_pair (n m : ℕ)
    (hm : m < (List.replicate n [genA, genBBar]).flatten.length) :
    (List.replicate n [genA, genBBar]).flatten[m] = if m % 2 = 0 then genA else genBBar := by
  induction n generalizing m with
  | zero => simp at hm
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at hm ⊢
    rcases m with _ | _ | r
    · rfl
    · rfl
    · simp only [List.getElem_cons_succ]
      rw [ih r (by simpa using hm), show (r + 1 + 1) % 2 = r % 2 by omega]

private lemma getElem_pantsWitnessWord (n i : ℕ) (hi : i < (pantsWitnessWord n).length) :
    (pantsWitnessWord n)[i] = if 0 < i ∧ i % 2 = 0 then genBBar else genA := by
  rcases i with _ | m
  · simp [pantsWitnessWord_def]
  · simp only [pantsWitnessWord_def, List.getElem_cons_succ]
    rw [getElem_flatten_replicate_pair n m (by simpa [pantsWitnessWord_def] using hi)]
    by_cases hm : m % 2 = 0
    · simp [hm, show ¬ (m + 1) % 2 = 0 by omega]
    · simp [hm, show (m + 1) % 2 = 0 by omega]

private lemma getElem_pantsWitnessWord_mem (n i : ℕ) (hi : i < (pantsWitnessWord n).length) :
    (pantsWitnessWord n)[i] = genA ∨ (pantsWitnessWord n)[i] = genBBar := by
  rw [getElem_pantsWitnessWord n i hi]
  split_ifs <;> simp

/-- `SymbolicCoding.pantsWitnessWord n` is cyclically reduced for every `n : ℕ`. -/
theorem isCyclicallyReduced_pantsWitnessWord (n : ℕ) :
    IsCyclicallyReduced (pantsWitnessWord n) := by
  rw [isCyclicallyReduced_iff_forall_fin]
  intro i
  have h1 := getElem_pantsWitnessWord_mem n ((i.val + 1) % (pantsWitnessWord n).length)
    (Nat.mod_lt _ (Fin.pos i))
  have h2 := getElem_pantsWitnessWord_mem n i.val i.isLt
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

/-- `SymbolicCoding.pantsWitnessWord n` represents a primitive (non-proper-power) element of
`FreeGroup (Fin 2)`. -/
theorem not_isProperPower_pantsWitnessWord (n : ℕ) :
    ¬ Group.IsProperPower (mk (pantsWitnessWord n)) := by
  rw [not_isProperPower_mk_iff_minimal_period (pantsWitnessWord_ne_nil n)
    (isCyclicallyReduced_pantsWitnessWord n)]
  intro d hd0 hdl hshift
  have hlen := length_pantsWitnessWord n
  have h0 := congrArg (fun f : BiInfiniteReducedWord (Fin 2) ↦ f 0) hshift
  have h1 := congrArg (fun f : BiInfiniteReducedWord (Fin 2) ↦ f 1) hshift
  simp only [shiftInt_apply, zero_add, periodicBiWord_apply] at h0 h1
  have hmod (m : ℕ) (hm : m < (pantsWitnessWord n).length) :
      ((m : ℤ) % ((pantsWitnessWord n).length : ℤ)).toNat = m := by
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hm), Int.toNat_natCast]
  have hd_mod := hmod d hdl
  have h0_mod : ((0 : ℤ) % ((pantsWitnessWord n).length : ℤ)).toNat = 0 := by simp
  have h1_lt : 1 < (pantsWitnessWord n).length := by omega
  have h1_mod : ((1 : ℤ) % ((pantsWitnessWord n).length : ℤ)).toNat = 1 := by
    simpa using hmod 1 h1_lt
  by_cases hdev : d % 2 = 0
  · simp only [hd_mod, h0_mod] at h0
    rw [getElem_pantsWitnessWord n d hdl, getElem_pantsWitnessWord n 0 (by omega)] at h0
    simp only [hd0, hdev, and_self, ↓reduceIte, lt_self_iff_false, false_and] at h0
    exact (by decide : genBBar ≠ genA) h0
  · have hd1_lt : d + 1 < (pantsWitnessWord n).length := by omega
    have hd1_mod : ((1 + (d : ℤ)) % ((pantsWitnessWord n).length : ℤ)).toNat = d + 1 := by
      simpa [Nat.cast_add, add_comm] using hmod (d + 1) hd1_lt
    simp only [hd1_mod, h1_mod] at h1
    rw [getElem_pantsWitnessWord n (d + 1) hd1_lt, getElem_pantsWitnessWord n 1 h1_lt] at h1
    simp only [Nat.succ_pos, show (d + 1) % 2 = 0 by omega, and_self, ↓reduceIte,
      show ¬ (1 : ℕ) % 2 = 0 by decide, and_false] at h1
    exact (by decide : genBBar ≠ genA) h1

end PantsWitnessWord

/-! ### All-Linking Proof Under `pantsOrder` -/

section PantsWitnessSelfIntersection

private abbrev witnessLift (n : ℕ) (i : Fin (pantsWitnessWord n).length) :
    BiInfiniteReducedWord (Fin 2) :=
  liftWord (pantsWitnessWord n) (pantsWitnessWord_ne_nil n)
    (isCyclicallyReduced_pantsWitnessWord n) i

private lemma birmanSeriesLt_pantsOrder_pos {u v : InfiniteReducedWord (Fin 2)}
    (hu : ∀ m, u m = genA ∨ u m = genBBar) {k : ℕ}
    (heq : ∀ i < k, u i = v i) (huk : u k = genA) (hvk : v k = genBBar) :
    birmanSeriesLt pantsOrder genA u v := by
  refine ⟨k, heq, ?_⟩
  rw [huk, hvk]
  split_ifs with hk
  · decide
  · rcases hu (k - 1) with h | h <;> rw [h] <;> decide

private lemma birmanSeriesLt_pantsOrder_neg {u v : InfiniteReducedWord (Fin 2)}
    (hu : ∀ m, u m = genB ∨ u m = genABar) {k : ℕ}
    (heq : ∀ i < k, u i = v i) (huk : u k = genB) (hvk : v k = genABar) :
    birmanSeriesLt pantsOrder genA u v := by
  refine ⟨k, heq, ?_⟩
  rw [huk, hvk]
  split_ifs with hk
  · decide
  · rcases hu (k - 1) with h | h <;> rw [h] <;> decide

private lemma birmanSeriesLt_pantsOrder_pos_neg {x y : InfiniteReducedWord (Fin 2)}
    (hx : x 0 = genA ∨ x 0 = genBBar) (hy : y 0 = genB ∨ y 0 = genABar) :
    birmanSeriesLt pantsOrder genA x y := by
  refine ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
  simp only [↓reduceIte]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide

private lemma isChordLinking_pantsOrder_of_lt {u v : BiInfiniteReducedWord (Fin 2)}
    (hpu : posRay u 0 = genA ∨ posRay u 0 = genBBar)
    (hpv : posRay v 0 = genA ∨ posRay v 0 = genBBar)
    (hnu : negRay u 0 = genB ∨ negRay u 0 = genABar)
    (hpos : birmanSeriesLt pantsOrder genA (posRay u) (posRay v))
    (hneg : birmanSeriesLt pantsOrder genA (negRay u) (negRay v)) :
    IsChordLinking pantsOrder u v :=
  Or.inl ⟨Or.inr (Or.inr ⟨birmanSeriesLt_pantsOrder_pos_neg hpu hnu, hneg⟩),
    Or.inl ⟨hpos, birmanSeriesLt_pantsOrder_pos_neg hpv hnu⟩⟩

private lemma ite_pos_even_eq_mod {α : Type*} (x y : α) {a m : ℕ} (ha : 0 < a)
    (hpar : a % 2 = m % 2) :
    (if 0 < a ∧ a % 2 = 0 then x else y) = if m % 2 = 0 then x else y := by
  simp [ha, hpar]

private lemma ite_pos_even_eq_mod_swap {α : Type*} (x y : α) {a m : ℕ} (ha : 0 < a)
    (hpar : a % 2 ≠ m % 2) :
    (if 0 < a ∧ a % 2 = 0 then x else y) = if m % 2 = 0 then y else x := by
  by_cases hm : m % 2 = 0 <;> simp [ha, hm, show a % 2 = 0 ↔ m % 2 ≠ 0 by omega]

private lemma emod_toNat_nat {L a : ℕ} (ha : a < L) : ((a : ℤ) % (L : ℤ)).toNat = a := by
  rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr ha), Int.toNat_natCast]

/-- Strict linear rank ordering both forward and backward rays of `pantsWitnessWord n`. -/
private def pantsRank (n i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i % 2 = 1 then (2 * n + 1 - i) / 2
  else 2 * n + 1 - i / 2

private lemma pantsRank_injective {n i j : ℕ} (hi : i < 2 * n + 1) (hj : j < 2 * n + 1)
    (h : pantsRank n i = pantsRank n j) : i = j := by
  simp only [pantsRank] at h
  split_ifs at h <;> omega

private lemma finPrev_val_int_emod {L : ℕ} (i : Fin L) :
    ((finPrev i).val : ℤ) % (L : ℤ) = ((i.val : ℤ) - 1) % (L : ℤ) := by
  have hpos : 0 < L := Fin.pos i
  rw [finPrev_val, Int.natCast_emod, Int.emod_emod,
    show ((i.val + (L - 1) : ℕ) : ℤ) = ((i.val : ℤ) - 1) + (L : ℤ) by omega,
    Int.add_emod_right]

private lemma posRay_witnessLift_eq (n m : ℕ) (i : Fin (pantsWitnessWord n).length) :
    posRay (witnessLift n i) m = (pantsWitnessWord n)[(i.val + m) % (pantsWitnessWord n).length]'(
      Nat.mod_lt _ (Fin.pos i)) := by
  induction m generalizing i with
  | zero =>
    rw [posRay_apply, Nat.cast_zero, witnessLift, liftWord_zero]
    congr 1; rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    have hstep : posRay (witnessLift n i) (k + 1) = posRay (witnessLift n (finNext i)) k := by
      simp only [posRay_apply, witnessLift, ← shift_liftWord, shift_apply]; congr 1
    rw [hstep, ih (finNext i)]; congr 1
    simp only [finNext_val, Nat.mod_add_mod]; congr 1; omega

private lemma negRay_witnessLift_eq (n m : ℕ) (i : Fin (pantsWitnessWord n).length) :
    negRay (witnessLift n i) m =
      bar ((pantsWitnessWord n)[(((i.val : ℤ) - 1 - m) %
        ((pantsWitnessWord n).length : ℤ)).toNat]'(mod_toNat_lt (Fin.pos i) _)) := by
  induction m generalizing i with
  | zero =>
    have hstep : negRay (witnessLift n i) 0 = bar (witnessLift n (finPrev i) 0) := by
      simp only [negRay_apply, witnessLift, ← shiftInt_neg_one_liftWord, shiftInt_apply]; congr 2
    rw [hstep, witnessLift, liftWord_zero]; congr 2
    rw [← emod_toNat_nat (finPrev i).isLt, finPrev_val_int_emod]; simp
  | succ k ih =>
    have hstep : negRay (witnessLift n i) (k + 1) = negRay (witnessLift n (finPrev i)) k := by
      simp only [negRay_apply, witnessLift, ← shiftInt_neg_one_liftWord, shiftInt_apply]
      congr 2; omega
    rw [hstep, ih (finPrev i)]; congr 3
    rw [show ((finPrev i).val : ℤ) - 1 - k = ((finPrev i).val : ℤ) + (-1 - k) by omega,
      Int.add_emod, finPrev_val_int_emod, ← Int.add_emod]
    congr 1; omega

private lemma posRay_witnessLift (n : ℕ) (i : Fin (pantsWitnessWord n).length) (m : ℕ) :
    posRay (witnessLift n i) m =
      if 0 < (i.val + m) % (2 * n + 1) ∧ ((i.val + m) % (2 * n + 1)) % 2 = 0
      then genBBar else genA := by
  rw [posRay_witnessLift_eq, getElem_pantsWitnessWord,
    congrArg ((i.val + m) % ·) (length_pantsWitnessWord n)]

private lemma negRay_witnessLift (n : ℕ) (i : Fin (pantsWitnessWord n).length) (m : ℕ) :
    negRay (witnessLift n i) m =
      if 0 < (((i.val : ℤ) - 1 - m) % ((2 * n + 1 : ℕ) : ℤ)).toNat ∧
          (((i.val : ℤ) - 1 - m) % ((2 * n + 1 : ℕ) : ℤ)).toNat % 2 = 0
      then genB else genABar := by
  rw [negRay_witnessLift_eq, getElem_pantsWitnessWord]
  have hlen : ((pantsWitnessWord n).length : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by
    exact_mod_cast length_pantsWitnessWord n
  rw [show (((i.val : ℤ) - 1 - m) % ((pantsWitnessWord n).length : ℤ)).toNat =
      (((i.val : ℤ) - 1 - m) % ((2 * n + 1 : ℕ) : ℤ)).toNat by rw [hlen]]
  split_ifs <;> rfl

private lemma posRay_witnessLift_mem (n : ℕ) (i : Fin (pantsWitnessWord n).length) (m : ℕ) :
    posRay (witnessLift n i) m = genA ∨ posRay (witnessLift n i) m = genBBar := by
  rw [posRay_witnessLift]; split_ifs <;> simp

private lemma negRay_witnessLift_mem (n : ℕ) (i : Fin (pantsWitnessWord n).length) (m : ℕ) :
    negRay (witnessLift n i) m = genB ∨ negRay (witnessLift n i) m = genABar := by
  rw [negRay_witnessLift]; split_ifs <;> simp

private lemma pantsRank_gt_n_spec {n i : ℕ} (hi : i < 2 * n + 1) (hr : n < pantsRank n i) :
    i ≠ 0 ∧ i % 2 ≠ 1 ∧ pantsRank n i = 2 * n + 1 - i / 2 := by
  simp only [pantsRank] at hr ⊢; split_ifs at hr ⊢ <;> omega

private lemma posRay_prefix_le_n {n : ℕ} {i : Fin (pantsWitnessWord n).length}
    (hr : pantsRank n i.val ≤ n) {m : ℕ} (hm : m < 2 * pantsRank n i.val + 1) :
    posRay (witnessLift n i) m = if m % 2 = 0 then genA else genBBar := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  rw [posRay_witnessLift]
  by_cases h0 : i.val = 0
  · simp only [pantsRank, h0, ↓reduceIte] at hm; simp [h0, show m = 0 by omega]
  · by_cases hodd : i.val % 2 = 1
    · simp only [pantsRank, h0, hodd, ↓reduceIte] at hm
      by_cases hlt : i.val + m < 2 * n + 1
      · rw [Nat.mod_eq_of_lt hlt]
        exact ite_pos_even_eq_mod_swap genBBar genA (by omega) (by omega)
      · simp [show i.val + m = 2 * n + 1 by omega, show m % 2 = 0 by omega]
    · simp only [pantsRank, h0, hodd, ↓reduceIte] at hr; omega

private lemma posRay_at_le_n {n : ℕ} (hn : 1 ≤ n) {i : Fin (pantsWitnessWord n).length}
    (hr : pantsRank n i.val ≤ n) :
    posRay (witnessLift n i) (2 * pantsRank n i.val + 1) = genA := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  have hmod : (i.val + (2 * pantsRank n i.val + 1)) % (2 * n + 1) = 1 := by
    by_cases h0 : i.val = 0
    · simp only [pantsRank, h0, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)]
    · by_cases hodd : i.val % 2 = 1
      · simp only [pantsRank, h0, hodd, ↓reduceIte]
        rw [show i.val + (2 * ((2 * n + 1 - i.val) / 2) + 1) = (2 * n + 1) + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)]
      · simp only [pantsRank, h0, hodd, ↓reduceIte] at hr; omega
  rw [posRay_witnessLift, hmod]; simp

private lemma posRay_prefix_gt_n {n : ℕ} {i : Fin (pantsWitnessWord n).length}
    (hr : n < pantsRank n i.val) {m : ℕ} (hm : m < 2 * (pantsRank n i.val - n)) :
    posRay (witnessLift n i) m = if m % 2 = 0 then genBBar else genA := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  obtain ⟨h0, hodd, hreq⟩ := pantsRank_gt_n_spec hi hr
  rw [posRay_witnessLift]
  by_cases hlt : i.val + m < 2 * n + 1
  · rw [Nat.mod_eq_of_lt hlt]
    exact ite_pos_even_eq_mod genBBar genA (by omega) (by omega)
  · simp [show i.val + m = 2 * n + 1 by omega, show ¬ m % 2 = 0 by omega]

private lemma posRay_at_gt_n {n : ℕ} {i : Fin (pantsWitnessWord n).length}
    (hr : n < pantsRank n i.val) :
    posRay (witnessLift n i) (2 * (pantsRank n i.val - n)) = genA := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  obtain ⟨h0, hodd, hreq⟩ := pantsRank_gt_n_spec hi hr
  have hmod : (i.val + 2 * (pantsRank n i.val - n)) % (2 * n + 1) = 1 := by
    rw [show i.val + 2 * (pantsRank n i.val - n) = (2 * n + 1) + 1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)]
  rw [posRay_witnessLift, hmod]; simp

private lemma posRay_lt_of_pantsRank_lt {n : ℕ} {i j : Fin (pantsWitnessWord n).length}
    (hij : pantsRank n i.val < pantsRank n j.val) :
    birmanSeriesLt pantsOrder genA (posRay (witnessLift n i)) (posRay (witnessLift n j)) := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  have hj : j.val < 2 * n + 1 := length_pantsWitnessWord n ▸ j.isLt
  have hn : 1 ≤ n := by
    by_contra h; have heq : i.val = j.val := by omega
    rw [heq] at hij; exact lt_irrefl _ hij
  by_cases hri : pantsRank n i.val ≤ n
  · by_cases hrj : pantsRank n j.val ≤ n
    · refine birmanSeriesLt_pantsOrder_pos (posRay_witnessLift_mem n i)
        (k := 2 * pantsRank n i.val + 1) ?_ (posRay_at_le_n hn hri) ?_
      · intro m hm; rw [posRay_prefix_le_n hri hm, posRay_prefix_le_n hrj (by omega)]
      · rw [posRay_prefix_le_n hrj (by omega)]; simp
    · refine birmanSeriesLt_pantsOrder_pos (posRay_witnessLift_mem n i) (k := 0)
        (fun _ hm ↦ absurd hm (Nat.not_lt_zero _)) ?_ ?_
      · simpa using posRay_prefix_le_n hri (m := 0) (by omega)
      · simpa using posRay_prefix_gt_n (by omega : n < pantsRank n j.val) (m := 0) (by omega)
  · have hri' : n < pantsRank n i.val := by omega
    have hrj' : n < pantsRank n j.val := by omega
    refine birmanSeriesLt_pantsOrder_pos (posRay_witnessLift_mem n i)
      (k := 2 * (pantsRank n i.val - n)) ?_ (posRay_at_gt_n hri') ?_
    · intro m hm; rw [posRay_prefix_gt_n hri' hm, posRay_prefix_gt_n hrj' (by omega)]
    · rw [posRay_prefix_gt_n hrj' (by omega)]; simp

private lemma negRay_prefix_lt_n {n : ℕ} {i : Fin (pantsWitnessWord n).length}
    (hr : pantsRank n i.val < n) {m : ℕ} (hm : m < 2 * (n - pantsRank n i.val)) :
    negRay (witnessLift n i) m = if m % 2 = 0 then genB else genABar := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  rw [negRay_witnessLift]
  by_cases h0 : i.val = 0
  · simp only [pantsRank, h0, ↓reduceIte] at hr hm
    have hmod : (((i.val : ℤ) - 1 - m) % ((2 * n + 1 : ℕ) : ℤ)).toNat = 2 * n - m := by
      rw [h0, show ((0 : ℕ) : ℤ) - 1 - (m : ℤ) =
          (((2 * n - m : ℕ) : ℤ) + (-1) * ((2 * n + 1 : ℕ) : ℤ)) by omega,
        Int.add_mul_emod_self_right, emod_toNat_nat (by omega)]
    rw [hmod]; exact ite_pos_even_eq_mod genB genABar (by omega) (by omega)
  · by_cases hodd : i.val % 2 = 1
    · simp only [pantsRank, h0, hodd, ↓reduceIte] at hr hm
      have hmod : (((i.val : ℤ) - 1 - m) % ((2 * n + 1 : ℕ) : ℤ)).toNat = i.val - 1 - m := by
        rw [show (i.val : ℤ) - 1 - (m : ℤ) = ((i.val - 1 - m : ℕ) : ℤ) by omega,
          emod_toNat_nat (by omega)]
      rw [hmod]; exact ite_pos_even_eq_mod genB genABar (by omega) (by omega)
    · simp only [pantsRank, h0, hodd, ↓reduceIte] at hr; omega

private lemma negRay_at_lt_n {n : ℕ} {i : Fin (pantsWitnessWord n).length}
    (hr : pantsRank n i.val < n) :
    negRay (witnessLift n i) (2 * (n - pantsRank n i.val)) = genABar := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  have hmod : (((i.val : ℤ) - 1 - ((2 * (n - pantsRank n i.val) : ℕ) : ℤ)) %
      ((2 * n + 1 : ℕ) : ℤ)).toNat = 0 := by
    by_cases h0 : i.val = 0
    · simp only [pantsRank, h0, ↓reduceIte]
      rw [show ((0 : ℕ) : ℤ) - 1 - ((2 * (n - 0) : ℕ) : ℤ) =
          (-1 : ℤ) * ((2 * n + 1 : ℕ) : ℤ) by omega, Int.mul_emod_left]; rfl
    · by_cases hodd : i.val % 2 = 1
      · simp only [pantsRank, h0, hodd, ↓reduceIte] at hr ⊢
        rw [show (i.val : ℤ) - 1 - ((2 * (n - (2 * n + 1 - i.val) / 2) : ℕ) : ℤ) = 0 by omega]
        simp
      · simp only [pantsRank, h0, hodd, ↓reduceIte] at hr; omega
  rw [negRay_witnessLift, hmod]; simp

private lemma negRay_prefix_ge_n {n : ℕ} (hn : 1 ≤ n) {i : Fin (pantsWitnessWord n).length}
    (hr : n ≤ pantsRank n i.val) {m : ℕ} (hm : m < 2 * (2 * n + 1 - pantsRank n i.val) - 1) :
    negRay (witnessLift n i) m = if m % 2 = 0 then genABar else genB := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  have h0 : i.val ≠ 0 := by intro h; simp only [pantsRank, h, ↓reduceIte] at hr; omega
  rw [negRay_witnessLift]
  by_cases hodd : i.val % 2 = 1
  · simp only [pantsRank, h0, hodd, ↓reduceIte] at hr hm
    have hi1 : i.val = 1 := by omega
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hi1]
    · have hmod : (((i.val : ℤ) - 1 - m) % ((2 * n + 1 : ℕ) : ℤ)).toNat = 2 * n + 1 - m := by
        rw [hi1, show ((1 : ℕ) : ℤ) - 1 - (m : ℤ) =
            (((2 * n + 1 - m : ℕ) : ℤ) + (-1) * ((2 * n + 1 : ℕ) : ℤ)) by omega,
          Int.add_mul_emod_self_right, emod_toNat_nat (by omega)]
      rw [hmod]; exact ite_pos_even_eq_mod_swap genB genABar (by omega) (by omega)
  · simp only [pantsRank, h0, hodd, ↓reduceIte] at hr hm
    have hmod : (((i.val : ℤ) - 1 - m) % ((2 * n + 1 : ℕ) : ℤ)).toNat = i.val - 1 - m := by
      rw [show (i.val : ℤ) - 1 - (m : ℤ) = ((i.val - 1 - m : ℕ) : ℤ) by omega,
        emod_toNat_nat (by omega)]
    rw [hmod]; exact ite_pos_even_eq_mod_swap genB genABar (by omega) (by omega)

private lemma negRay_at_gt_n {n : ℕ} {i : Fin (pantsWitnessWord n).length}
    (hr : n < pantsRank n i.val) :
    negRay (witnessLift n i) (2 * (2 * n + 1 - pantsRank n i.val) - 1) = genABar := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  obtain ⟨h0, hodd, hreq⟩ := pantsRank_gt_n_spec hi hr
  have hmod : (((i.val : ℤ) - 1 - ((2 * (2 * n + 1 - pantsRank n i.val) - 1 : ℕ) : ℤ)) %
      ((2 * n + 1 : ℕ) : ℤ)).toNat = 0 := by
    rw [show (i.val : ℤ) - 1 - ((2 * (2 * n + 1 - pantsRank n i.val) - 1 : ℕ) : ℤ) = 0 by
      omega]
    simp
  rw [negRay_witnessLift, hmod]; simp

private lemma negRay_lt_of_pantsRank_lt {n : ℕ} {i j : Fin (pantsWitnessWord n).length}
    (hij : pantsRank n i.val < pantsRank n j.val) :
    birmanSeriesLt pantsOrder genA (negRay (witnessLift n i)) (negRay (witnessLift n j)) := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  have hj : j.val < 2 * n + 1 := length_pantsWitnessWord n ▸ j.isLt
  have hn : 1 ≤ n := by
    by_contra h; have heq : i.val = j.val := by omega
    rw [heq] at hij; exact lt_irrefl _ hij
  have hrj_le : pantsRank n j.val ≤ 2 * n := by simp only [pantsRank]; split_ifs <;> omega
  by_cases hri : pantsRank n i.val < n
  · by_cases hrj : pantsRank n j.val < n
    · refine birmanSeriesLt_pantsOrder_neg (negRay_witnessLift_mem n i)
        (k := 2 * (n - pantsRank n j.val)) ?_ ?_ (negRay_at_lt_n hrj)
      · intro m hm; rw [negRay_prefix_lt_n hri (by omega), negRay_prefix_lt_n hrj hm]
      · rw [negRay_prefix_lt_n hri (by omega)]; simp
    · refine birmanSeriesLt_pantsOrder_neg (negRay_witnessLift_mem n i) (k := 0)
        (fun _ hm ↦ absurd hm (Nat.not_lt_zero _)) ?_ ?_
      · simpa using negRay_prefix_lt_n hri (m := 0) (by omega)
      · simpa using negRay_prefix_ge_n hn (by omega : n ≤ pantsRank n j.val) (m := 0) (by omega)
  · have hri' : n ≤ pantsRank n i.val := by omega
    have hrj' : n < pantsRank n j.val := by omega
    refine birmanSeriesLt_pantsOrder_neg (negRay_witnessLift_mem n i)
      (k := 2 * (2 * n + 1 - pantsRank n j.val) - 1) ?_ ?_ (negRay_at_gt_n hrj')
    · intro m hm; rw [negRay_prefix_ge_n hn hri' (by omega), negRay_prefix_ge_n hn (by omega) hm]
    · rw [negRay_prefix_ge_n hn hri' (by omega)]
      simp [show ¬ (2 * (2 * n + 1 - pantsRank n j.val) - 1) % 2 = 0 by omega]

private lemma isChordLinking_witnessLift (n : ℕ) {i j : Fin (pantsWitnessWord n).length}
    (hij : i ≠ j) : IsChordLinking pantsOrder (witnessLift n i) (witnessLift n j) := by
  have hi : i.val < 2 * n + 1 := length_pantsWitnessWord n ▸ i.isLt
  have hj : j.val < 2 * n + 1 := length_pantsWitnessWord n ▸ j.isLt
  have hne : pantsRank n i.val ≠ pantsRank n j.val := fun h ↦
    hij (Fin.ext (pantsRank_injective hi hj h))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact isChordLinking_pantsOrder_of_lt (posRay_witnessLift_mem n i 0)
      (posRay_witnessLift_mem n j 0) (negRay_witnessLift_mem n i 0)
      (posRay_lt_of_pantsRank_lt hlt) (negRay_lt_of_pantsRank_lt hlt)
  · exact (isChordLinking_symm pantsOrder _ _).mpr <|
      isChordLinking_pantsOrder_of_lt (posRay_witnessLift_mem n j 0)
        (posRay_witnessLift_mem n i 0) (negRay_witnessLift_mem n j 0)
        (posRay_lt_of_pantsRank_lt hgt) (negRay_lt_of_pantsRank_lt hgt)

/-- Every distinct-lift pair of `SymbolicCoding.pantsWitnessWord n` chord-links under `pantsOrder`,
so its combinatorial self-intersection number equals `n ^ 2 + n`. -/
@[simp, grind =]
theorem wordSelfIntersection_pantsWitnessWord (n : ℕ) :
    wordSelfIntersection pantsOrder (pantsWitnessWord n) = n ^ 2 + n := by
  rw [wordSelfIntersection_eq pantsOrder (pantsWitnessWord_ne_nil n)
    (isCyclicallyReduced_pantsWitnessWord n)]
  have hall : ∀ c : Quotient (pairEquivSetoid (pantsWitnessWord n)),
      isLinkingClass pantsOrder (pantsWitnessWord n) (pantsWitnessWord_ne_nil n)
        (isCyclicallyReduced_pantsWitnessWord n) c := by
    intro c
    induction c using Quotient.inductionOn with
    | _ p =>
      rcases p with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ i j => exact isChordLinking_witnessLift n (by simpa [Sym2.mk_isDiag_iff] using hs)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall),
    card_pairEquiv_quotient (pantsWitnessWord_ne_nil n)
      (isCyclicallyReduced_pantsWitnessWord n) (not_isProperPower_pantsWitnessWord n),
    letterCountA_pantsWitnessWord, letterCountB_pantsWitnessWord, Nat.add_mul, one_mul, pow_two]

end PantsWitnessSelfIntersection

/-! ### Pair-of-Pants Witness Curve and Odd Diop–Gaye Sharpness -/

section PantsWitnessCurve

/-- Primitive unoriented curve class $\gamma_n = [a (a \bar{b})^n]$ in `FreeGroup (Fin 2)`. -/
def pantsWitnessCurve (n : ℕ) : UnorientedCurve (FreeGroup (Fin 2)) :=
  mkCurve (mk (pantsWitnessWord n))

lemma pantsWitnessCurve_def (n : ℕ) :
    pantsWitnessCurve n = mkCurve (mk (pantsWitnessWord n)) := rfl

/-- `SymbolicCoding.pantsWitnessCurve n` is primitive for every `n : ℕ`. -/
@[simp]
theorem isPrimitiveCurve_pantsWitnessCurve (n : ℕ) :
    IsPrimitiveCurve (pantsWitnessCurve n) :=
  not_isProperPower_pantsWitnessWord n

/-- `SymbolicCoding.pantsWitnessCurve n` has combinatorial length `2 * n + 1`. -/
@[simp, grind =]
theorem combinatorialLength_pantsWitnessCurve (n : ℕ) :
    combinatorialLength (pantsWitnessCurve n) = 2 * n + 1 := by
  rw [pantsWitnessCurve_def, combinatorialLength_mkCurve,
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_pantsWitnessWord n),
    length_pantsWitnessWord]

/-- Exact self-intersection number of `SymbolicCoding.pantsWitnessCurve n` on a pair of pants:
`curveSelfIntersection pantsOrder (pantsWitnessCurve n) = n ^ 2 + n`. -/
@[simp, grind =]
theorem curveSelfIntersection_pantsWitnessCurve (n : ℕ) :
    curveSelfIntersection pantsOrder (pantsWitnessCurve n) = n ^ 2 + n := by
  rw [pantsWitnessCurve_def,
    curveSelfIntersection_mk_of_isCyclicallyReduced pantsOrder
      (isCyclicallyReduced_pantsWitnessWord n),
    wordSelfIntersection_pantsWitnessWord]

/-- Sharpness of the odd-length Diop–Gaye bound on a pair of pants: for every `n : ℕ`, there
exists a primitive unoriented curve class `γ` of combinatorial length `2 * n + 1` attaining
`curveSelfIntersection pantsOrder γ = n ^ 2 + n = (combinatorialLength γ ^ 2 - 1) / 4`. -/
theorem exists_diop_gaye_sharp_odd (n : ℕ) :
    ∃ γ : UnorientedCurve (FreeGroup (Fin 2)),
      IsPrimitiveCurve γ ∧
      combinatorialLength γ = 2 * n + 1 ∧
      curveSelfIntersection pantsOrder γ = n ^ 2 + n ∧
      curveSelfIntersection pantsOrder γ = (combinatorialLength γ ^ 2 - 1) / 4 := by
  refine ⟨pantsWitnessCurve n, isPrimitiveCurve_pantsWitnessCurve n,
    combinatorialLength_pantsWitnessCurve n, curveSelfIntersection_pantsWitnessCurve n, ?_⟩
  rw [curveSelfIntersection_pantsWitnessCurve, combinatorialLength_pantsWitnessCurve]
  have hsq : (2 * n + 1) ^ 2 - 1 = 4 * (n ^ 2 + n) := by
    have hexp : (2 * n + 1) ^ 2 = 4 * (n ^ 2 + n) + 1 := by
      rw [pow_two, pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, one_mul, mul_one,
        show 2 * n * (2 * n) = 4 * (n * n) by
          rw [Nat.mul_assoc, ← Nat.mul_assoc n 2 n, Nat.mul_comm n 2, Nat.mul_assoc 2 n n,
            ← Nat.mul_assoc 2 2]]
      omega
    omega
  rw [hsq, Nat.mul_div_cancel_left _ (by decide)]

end PantsWitnessCurve

end SymbolicCoding
