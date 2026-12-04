module

public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.BridgeGraph
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd Pretzel Parameter Lists, Statistics, Reduced Minimal Sign, and Reciprocal Sums

This module formalizes the combinatorial and arithmetic theory of odd pretzel link parameter lists
`p : List ℤ`, extending `PaperLib.KnotTheory.FloerHomology.PretzelLSpace.BridgeGraph`:

1. **Odd pretzel predicate**: `PaperLib.KnotTheory.IsOddPretzel`, its decidability, positive and
   negative witnesses, and closure under permutation, reversal, negation, cyclic rotation, odd
   integer scaling, canonical opposite-pair reduction (`PaperLib.KnotTheory.pretzelPairReduce`), and
   the positive-twist operation `p.set i (-p[i] - 2)`.
2. **Parameter statistics**: `PaperLib.KnotTheory.posCount`, `PaperLib.KnotTheory.negCount`,
   `PaperLib.KnotTheory.posAbsSum`, `PaperLib.KnotTheory.negAbsSum`, and
   `PaperLib.KnotTheory.signSum`, together with structural recursion,
   permutation/rotation/negation/scaling rules, `pretzelPairReduce` invariance of `signSum`, and
   the exact effect of the twist step `p.set i (-p[i] - 2)`.
3. **Minimal absolute value and reduced minimal sign**: `PaperLib.KnotTheory.pretzelMinAbs`,
   `PaperLib.KnotTheory.HasUniqueMinAbsSign`, and `PaperLib.KnotTheory.pretzelMinAbsSign`, including
   twist-step invariance, the base-case `posCount p = 1` inequality `p₁ + y < 0`, and full symmetry
   under permutation, opposite-pair cancellation, negation, rotation, and positive odd scaling.
4. **Reciprocal sum nonvanishing**: `PaperLib.KnotTheory.sum_inv_rat_ne_zero` and
   `PaperLib.KnotTheory.sum_inv_real_ne_zero` for every odd pretzel parameter list (via 2-adic
   parity of the cleared-denominator numerator), and scaling formulas.

## Main definitions

- `PaperLib.KnotTheory.IsOddPretzel`: odd pretzel parameter list predicate on `List ℤ`.
- `PaperLib.KnotTheory.posCount`, `PaperLib.KnotTheory.negCount`, `PaperLib.KnotTheory.posAbsSum`,
  `PaperLib.KnotTheory.negAbsSum`, `PaperLib.KnotTheory.signSum`: sign-count, absolute-sum, and
  sign-sum statistics.
- `PaperLib.KnotTheory.pretzelMinAbs`, `PaperLib.KnotTheory.HasUniqueMinAbsSign`,
  `PaperLib.KnotTheory.pretzelMinAbsSign`: minimal absolute parameter, unique minimal-sign
  predicate, and reduced minimal sign.

## Main results

- `PaperLib.KnotTheory.IsOddPretzel.isSingleComponentPretzel`,
  `PaperLib.KnotTheory.IsOddPretzel.pretzelPairReduce`,
  `PaperLib.KnotTheory.IsOddPretzel.set_neg_sub_two`: single-component parity and structural
  closure properties.
- `PaperLib.KnotTheory.signSum_eq_posCount_sub_negCount`,
  `PaperLib.KnotTheory.signSum_pretzelPairReduce`,
  `PaperLib.KnotTheory.negAbsSum_sub_posAbsSum_eq_neg_sum`: parameter-statistic identities.
- `PaperLib.KnotTheory.IsOddPretzel.hasUniqueMinAbsSign_pretzelPairReduce`,
  `PaperLib.KnotTheory.pretzelMinAbsSign_eq_sign_of_mem_pretzelPairReduce`,
  `PaperLib.KnotTheory.pretzelMinAbsSign_eq_sign_of_hasUniqueMinAbsSign`,
  `PaperLib.KnotTheory.pretzelMinAbsSign_set_neg_sub_two`,
  `PaperLib.KnotTheory.add_neg_lt_zero_of_posCount_eq_one`: uniqueness, twist-step stability, and
  base-case inequality for the reduced minimal sign.
- `PaperLib.KnotTheory.sum_inv_rat_ne_zero`, `PaperLib.KnotTheory.sum_inv_real_ne_zero`,
  `PaperLib.KnotTheory.sum_inv_rat_map_mul`, `PaperLib.KnotTheory.sum_inv_real_map_mul`:
  nonvanishing and scaling of reciprocal sums for odd pretzel parameters.

## References

- T. Lidman and A. H. Moore, *Pretzel knots with L-space surgeries*, Michigan Math. J., 2016,
  doi:10.1307/mmj/1457101813.
- A. Kawauchi, *A Survey of Knot Theory*, Birkhäuser, Basel, 1996, doi:10.1007/978-3-0348-9227-8.
- G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter, Berlin, 2003,
  doi:10.1515/9783110198034, ISBN 3-11-017005-1.

## Tags

knot theory, pretzel knots, L-space surgeries, odd pretzel, reciprocal sum
-/

public section

namespace PaperLib.KnotTheory

/-! ### 1. Odd Pretzel Parameter Lists -/

/-- Predicate asserting that `p : List ℤ` is an odd pretzel parameter list: `p` has odd length and
every entry of `p` is an odd integer. -/
@[expose] def IsOddPretzel (p : List ℤ) : Prop :=
  Odd p.length ∧ ∀ x ∈ p, Odd x

/-- Unfolded definition of `PaperLib.KnotTheory.IsOddPretzel`. -/
theorem isOddPretzel_def (p : List ℤ) :
    IsOddPretzel p = (Odd p.length ∧ ∀ x ∈ p, Odd x) := rfl

/-- Equivalence unfolding `PaperLib.KnotTheory.IsOddPretzel`. -/
@[grind =] theorem isOddPretzel_iff (p : List ℤ) :
    IsOddPretzel p ↔ Odd p.length ∧ ∀ x ∈ p, Odd x := Iff.rfl

/-- Decidability of `PaperLib.KnotTheory.IsOddPretzel`. -/
instance instDecidableIsOddPretzel (p : List ℤ) : Decidable (IsOddPretzel p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Positive witness: `[1]` is an odd pretzel parameter list. -/
theorem isOddPretzel_singleton_one : IsOddPretzel [1] := by decide

/-- Positive witness: `[1, -5, -3]` is an odd pretzel parameter list. -/
theorem isOddPretzel_one_neg_five_neg_three : IsOddPretzel [1, -5, -3] := by decide

/-- Negative witness: `[]` is not an odd pretzel parameter list. -/
theorem not_isOddPretzel_nil : ¬ IsOddPretzel [] := by decide

/-- Negative witness: `[1, 1]` has even length and is not an odd pretzel parameter list. -/
theorem not_isOddPretzel_one_one : ¬ IsOddPretzel [1, 1] := by decide

/-- Negative witness: `[2, 1, 1]` has an even entry and is not an odd pretzel parameter list. -/
theorem not_isOddPretzel_two_one_one : ¬ IsOddPretzel [2, 1, 1] := by decide

/-- Every odd pretzel parameter list satisfies `IsSingleComponentPretzel`. -/
theorem IsOddPretzel.isSingleComponentPretzel {p : List ℤ} (hp : IsOddPretzel p) :
    IsSingleComponentPretzel p :=
  (isSingleComponentPretzel_iff p).mpr (Or.inr hp)

/-- Every odd pretzel parameter list is nonempty. -/
theorem IsOddPretzel.ne_nil {p : List ℤ} (hp : IsOddPretzel p) : p ≠ [] := by
  rintro rfl; exact not_isOddPretzel_nil hp

/-- Every odd pretzel parameter list has strictly positive length. -/
theorem IsOddPretzel.length_pos {p : List ℤ} (hp : IsOddPretzel p) : 0 < p.length :=
  List.length_pos_of_ne_nil hp.ne_nil

/-- Every entry of an odd pretzel parameter list is nonzero. -/
theorem IsOddPretzel.ne_zero_of_mem {p : List ℤ} (hp : IsOddPretzel p) {x : ℤ} (hx : x ∈ p) :
    x ≠ 0 := by
  rintro rfl; exact Int.not_odd_zero (hp.2 0 hx)

/-- Every entry of an odd pretzel parameter list has strictly positive absolute value. -/
theorem IsOddPretzel.natAbs_pos_of_mem {p : List ℤ} (hp : IsOddPretzel p) {x : ℤ} (hx : x ∈ p) :
    0 < x.natAbs :=
  Int.natAbs_pos.mpr (hp.ne_zero_of_mem hx)

/-- `IsOddPretzel` is preserved under list permutations. -/
theorem IsOddPretzel.perm {p₁ p₂ : List ℤ} (hp : IsOddPretzel p₁) (h : p₁.Perm p₂) :
    IsOddPretzel p₂ :=
  ⟨h.length_eq ▸ hp.1, fun x hx ↦ hp.2 x (h.symm.subset hx)⟩

/-- `IsOddPretzel` is preserved under list reversal. -/
theorem IsOddPretzel.reverse {p : List ℤ} (hp : IsOddPretzel p) : IsOddPretzel p.reverse :=
  hp.perm (List.reverse_perm p).symm

/-- `IsOddPretzel` is preserved under elementwise negation. -/
theorem IsOddPretzel.map_neg {p : List ℤ} (hp : IsOddPretzel p) : IsOddPretzel (p.map (- ·)) := by
  refine ⟨by simpa using hp.1, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (hp.2 y hy).neg

/-- `IsOddPretzel` is preserved under cyclic rotation. -/
theorem IsOddPretzel.rotate {p : List ℤ} (hp : IsOddPretzel p) (k : ℕ) :
    IsOddPretzel (p.rotate k) :=
  hp.perm (List.rotate_perm p k).symm

/-- `IsOddPretzel` is preserved under scaling every entry by an odd integer `k`. -/
theorem IsOddPretzel.map_mul_of_odd {p : List ℤ} (hp : IsOddPretzel p) {k : ℤ} (hk : Odd k) :
    IsOddPretzel (p.map (k * ·)) := by
  refine ⟨by simpa using hp.1, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hk.mul (hp.2 y hy)

private lemma mem_of_mem_pretzelPairReduce {p : List ℤ} {x : ℤ}
    (hx : x ∈ pretzelPairReduce p) : x ∈ p := by
  have hpos : 0 < (pretzelPairReduce p).count x := List.count_pos_iff.mpr hx
  rw [count_pretzelPairReduce] at hpos
  split_ifs at hpos with hx0
  · subst hx0; exact List.count_pos_iff.mp (by omega)
  · exact List.count_pos_iff.mp (by omega)

private lemma exists_perm_pairReduce_append_pairs :
    ∀ n : ℕ, ∀ p : List ℤ, p.length = n →
      ∃ pairs : List ℤ, Even pairs.length ∧
        p.Perm (pretzelPairReduce p ++ pairs) ∧
        (∀ x : ℤ, pairs.count x = pairs.count (-x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen
    by_cases hpair : ∃ q : ℤ, (q = 0 ∧ 2 ≤ p.count 0) ∨ (q ≠ 0 ∧ q ∈ p ∧ -q ∈ p)
    · rcases hpair with ⟨q, ⟨rfl, hc0⟩ | ⟨hq0, hqp, hnqp⟩⟩
      · have h0 : (0 : ℤ) ∈ p := List.count_pos_iff.mp (by omega)
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h0
        have h0' : (0 : ℤ) ∈ l₁ ++ l₂ := by
          rw [List.count_append, List.count_cons_self] at hc0
          exact List.count_pos_iff.mp (by rw [List.count_append]; omega)
        obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem h0'
        let p' := r₁ ++ r₂
        have hp_perm : (l₁ ++ 0 :: l₂).Perm (p' ++ [0, -0]) := by
          have h1 : (l₁ ++ 0 :: l₂).Perm (0 :: (l₁ ++ l₂)) := List.perm_middle
          have h2 : (l₁ ++ l₂).Perm (0 :: p') := by rw [hr]; exact List.perm_middle
          have h3 : (0 :: (l₁ ++ l₂)).Perm (0 :: 0 :: p') := h2.cons 0
          have h4 : (0 :: 0 :: p').Perm (p' ++ [0, -0]) := by
            simpa using (List.perm_append_comm (l₁ := [0, 0]) (l₂ := p'))
          exact h1.trans (h3.trans h4)
        have hlen' : p'.length < n := by
          have := hp_perm.length_eq; rw [hlen] at this; simp at this; omega
        obtain ⟨pairs, hev, hperm', hsym⟩ := ih p'.length hlen' p' rfl
        have hred : pretzelPairReduce (l₁ ++ 0 :: l₂) = pretzelPairReduce p' := by
          rw [pretzelPairReduce_eq_of_perm hp_perm, pretzelPairReduce_append_pair]
        refine ⟨pairs ++ [0, 0], ?_, ?_, ?_⟩
        · obtain ⟨k, hk⟩ := hev; exact ⟨k + 1, by simp [hk]; omega⟩
        · rw [hred, ← List.append_assoc]
          exact hp_perm.trans (by simpa using hperm'.append_right [0, 0])
        · intro x
          rw [List.count_append, List.count_append, hsym x]
          by_cases hx0 : x = 0
          · subst hx0; simp
          · simp [hx0, Ne.symm hx0]
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hqp
        have hnq' : -q ∈ l₁ ++ l₂ := by
          rcases List.mem_append.mp hnqp with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with heq | h2'
            · exact absurd (by omega : q = 0) hq0
            · exact List.mem_append_right _ h2'
        obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hnq'
        let p' := r₁ ++ r₂
        have hp_perm : (l₁ ++ q :: l₂).Perm (p' ++ [q, -q]) := by
          have h1 : (l₁ ++ q :: l₂).Perm (q :: (l₁ ++ l₂)) := List.perm_middle
          have h2 : (l₁ ++ l₂).Perm (-q :: p') := by rw [hr]; exact List.perm_middle
          have h3 : (q :: (l₁ ++ l₂)).Perm (q :: -q :: p') := h2.cons q
          have h4 : (q :: -q :: p').Perm (p' ++ [q, -q]) := by
            simpa using (List.perm_append_comm (l₁ := [q, -q]) (l₂ := p'))
          exact h1.trans (h3.trans h4)
        have hlen' : p'.length < n := by
          have := hp_perm.length_eq; rw [hlen] at this; simp at this; omega
        obtain ⟨pairs, hev, hperm', hsym⟩ := ih p'.length hlen' p' rfl
        have hred : pretzelPairReduce (l₁ ++ q :: l₂) = pretzelPairReduce p' := by
          rw [pretzelPairReduce_eq_of_perm hp_perm, pretzelPairReduce_append_pair]
        refine ⟨pairs ++ [q, -q], ?_, ?_, ?_⟩
        · obtain ⟨k, hk⟩ := hev; exact ⟨k + 1, by simp [hk]; omega⟩
        · rw [hred, ← List.append_assoc]
          exact hp_perm.trans (hperm'.append_right [q, -q])
        · intro x
          rw [List.count_append, List.count_append, hsym x]
          have hperm_pair : ([q, -q] : List ℤ).Perm [-q, q] := List.Perm.swap (-q) q []
          have hmap : ([-q, q] : List ℤ).count (-x) = ([q, -q] : List ℤ).count x := by
            simpa using List.count_map_of_injective [q, -q] (fun z : ℤ ↦ -z) neg_injective x
          rw [← hmap, hperm_pair.symm.count_eq]
    · push Not at hpair
      refine ⟨[], Even.zero, ?_, fun _ ↦ rfl⟩
      rw [List.append_nil]
      refine List.perm_iff_count.mpr fun x ↦ ?_
      rw [count_pretzelPairReduce]
      split_ifs with hx0
      · subst hx0
        have hlt : p.count 0 < 2 := (hpair 0).1 rfl
        omega
      · by_cases hmem : x ∈ p
        · have hnot : -x ∉ p := (hpair x).2 hx0 hmem
          rw [List.count_eq_zero.mpr hnot, Nat.sub_zero]
        · rw [List.count_eq_zero.mpr hmem, Nat.zero_sub]

/-- Canonical opposite-pair reduction preserves `IsOddPretzel`. -/
theorem IsOddPretzel.pretzelPairReduce {p : List ℤ} (hp : IsOddPretzel p) :
    IsOddPretzel (PaperLib.KnotTheory.pretzelPairReduce p) := by
  obtain ⟨pairs, ⟨k, hk⟩, hperm, _⟩ := exists_perm_pairReduce_append_pairs p.length p rfl
  have hlen : p.length = (PaperLib.KnotTheory.pretzelPairReduce p).length + pairs.length := by
    simpa [List.length_append] using hperm.length_eq
  obtain ⟨m, hm⟩ := hp.1
  refine ⟨⟨m - k, by omega⟩, fun x hx ↦ hp.2 x (mem_of_mem_pretzelPairReduce hx)⟩

/-- Replacing entry `p[i]` by `-p[i] - 2` preserves `IsOddPretzel`. -/
theorem IsOddPretzel.set_neg_sub_two {p : List ℤ} (hp : IsOddPretzel p) {i : ℕ}
    (hi : i < p.length) : IsOddPretzel (p.set i (-p[i] - 2)) := by
  refine ⟨by simpa using hp.1, fun x hx ↦ ?_⟩
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  have hj' : j < p.length := by simpa using hj
  by_cases hji : i = j
  · subst hji
    rw [List.getElem_set_self hj]
    obtain ⟨k, hk⟩ := hp.2 p[i] (List.getElem_mem hi)
    exact ⟨-k - 2, by omega⟩
  · rw [List.getElem_set_ne hji]
    exact hp.2 p[j] (List.getElem_mem hj')

/-! ### 2. Parameter Statistics -/

/-- Number of strictly positive entries of `p : List ℤ`. -/
@[expose] def posCount (p : List ℤ) : ℕ :=
  p.countP (fun x : ℤ ↦ decide (0 < x))

/-- Unfolded definition of `PaperLib.KnotTheory.posCount`. -/
theorem posCount_def (p : List ℤ) :
    posCount p = p.countP (fun x : ℤ ↦ decide (0 < x)) := rfl

/-- Number of strictly negative entries of `p : List ℤ`. -/
@[expose] def negCount (p : List ℤ) : ℕ :=
  p.countP (fun x : ℤ ↦ decide (x < 0))

/-- Unfolded definition of `PaperLib.KnotTheory.negCount`. -/
theorem negCount_def (p : List ℤ) :
    negCount p = p.countP (fun x : ℤ ↦ decide (x < 0)) := rfl

/-- Sum of absolute values of strictly positive entries of `p : List ℤ`. -/
@[expose] def posAbsSum (p : List ℤ) : ℕ :=
  ((p.filter (fun x : ℤ ↦ decide (0 < x))).map Int.natAbs).sum

/-- Unfolded definition of `PaperLib.KnotTheory.posAbsSum`. -/
theorem posAbsSum_def (p : List ℤ) :
    posAbsSum p = ((p.filter (fun x : ℤ ↦ decide (0 < x))).map Int.natAbs).sum := rfl

/-- Sum of absolute values of strictly negative entries of `p : List ℤ`. -/
@[expose] def negAbsSum (p : List ℤ) : ℕ :=
  ((p.filter (fun x : ℤ ↦ decide (x < 0))).map Int.natAbs).sum

/-- Unfolded definition of `PaperLib.KnotTheory.negAbsSum`. -/
theorem negAbsSum_def (p : List ℤ) :
    negAbsSum p = ((p.filter (fun x : ℤ ↦ decide (x < 0))).map Int.natAbs).sum := rfl

/-- Sum of integer signs `Int.sign x` over `p : List ℤ`. -/
@[expose] def signSum (p : List ℤ) : ℤ :=
  (p.map Int.sign).sum

/-- Unfolded definition of `PaperLib.KnotTheory.signSum`. -/
theorem signSum_def (p : List ℤ) :
    signSum p = (p.map Int.sign).sum := rfl

@[simp, grind =] theorem posCount_nil : posCount [] = 0 := rfl

@[simp, grind =] theorem posCount_cons (a : ℤ) (l : List ℤ) :
    posCount (a :: l) = (if 0 < a then 1 else 0) + posCount l := by
  by_cases h : 0 < a <;> simp [posCount, h]; omega

@[simp, grind =] theorem posCount_append (l₁ l₂ : List ℤ) :
    posCount (l₁ ++ l₂) = posCount l₁ + posCount l₂ := by
  simp [posCount]

@[simp, grind =] theorem posCount_reverse (p : List ℤ) : posCount p.reverse = posCount p := by
  simp [posCount]

@[simp, grind =] theorem negCount_nil : negCount [] = 0 := rfl

@[simp, grind =] theorem negCount_cons (a : ℤ) (l : List ℤ) :
    negCount (a :: l) = (if a < 0 then 1 else 0) + negCount l := by
  by_cases h : a < 0 <;> simp [negCount, h]; omega

@[simp, grind =] theorem negCount_append (l₁ l₂ : List ℤ) :
    negCount (l₁ ++ l₂) = negCount l₁ + negCount l₂ := by
  simp [negCount]

@[simp, grind =] theorem negCount_reverse (p : List ℤ) : negCount p.reverse = negCount p := by
  simp [negCount]

@[simp, grind =] theorem posAbsSum_nil : posAbsSum [] = 0 := rfl

@[simp, grind =] theorem posAbsSum_cons (a : ℤ) (l : List ℤ) :
    posAbsSum (a :: l) = (if 0 < a then a.natAbs else 0) + posAbsSum l := by
  by_cases h : 0 < a <;> simp [posAbsSum, h]

@[simp, grind =] theorem posAbsSum_append (l₁ l₂ : List ℤ) :
    posAbsSum (l₁ ++ l₂) = posAbsSum l₁ + posAbsSum l₂ := by
  simp [posAbsSum]

@[simp, grind =] theorem posAbsSum_reverse (p : List ℤ) : posAbsSum p.reverse = posAbsSum p := by
  simp [posAbsSum, List.filter_reverse, List.map_reverse]

@[simp, grind =] theorem negAbsSum_nil : negAbsSum [] = 0 := rfl

@[simp, grind =] theorem negAbsSum_cons (a : ℤ) (l : List ℤ) :
    negAbsSum (a :: l) = (if a < 0 then a.natAbs else 0) + negAbsSum l := by
  by_cases h : a < 0 <;> simp [negAbsSum, h]

@[simp, grind =] theorem negAbsSum_append (l₁ l₂ : List ℤ) :
    negAbsSum (l₁ ++ l₂) = negAbsSum l₁ + negAbsSum l₂ := by
  simp [negAbsSum]

@[simp, grind =] theorem negAbsSum_reverse (p : List ℤ) : negAbsSum p.reverse = negAbsSum p := by
  simp [negAbsSum, List.filter_reverse, List.map_reverse]

@[simp, grind =] theorem signSum_nil : signSum [] = 0 := rfl

@[simp, grind =] theorem signSum_cons (a : ℤ) (l : List ℤ) :
    signSum (a :: l) = Int.sign a + signSum l := by
  simp [signSum]

@[simp, grind =] theorem signSum_append (l₁ l₂ : List ℤ) :
    signSum (l₁ ++ l₂) = signSum l₁ + signSum l₂ := by
  simp [signSum]

@[simp, grind =] theorem signSum_reverse (p : List ℤ) : signSum p.reverse = signSum p := by
  simp [signSum, List.map_reverse]

@[simp, grind =] theorem posCount_map_neg (p : List ℤ) : posCount (p.map (- ·)) = negCount p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp [ih]

@[simp, grind =] theorem negCount_map_neg (p : List ℤ) : negCount (p.map (- ·)) = posCount p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp [ih]

@[simp, grind =] theorem posAbsSum_map_neg (p : List ℤ) :
    posAbsSum (p.map (- ·)) = negAbsSum p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp [ih]

@[simp, grind =] theorem negAbsSum_map_neg (p : List ℤ) :
    negAbsSum (p.map (- ·)) = posAbsSum p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp [ih]

@[simp, grind =] theorem signSum_map_neg (p : List ℤ) : signSum (p.map (- ·)) = -signSum p := by
  induction p with
  | nil => simp
  | cons a l ih => simp [ih, Int.sign_neg]; ring

/-- `posCount` is invariant under list permutations. -/
theorem posCount_eq_of_perm {p₁ p₂ : List ℤ} (h : p₁.Perm p₂) : posCount p₁ = posCount p₂ :=
  h.countP_eq _

/-- `negCount` is invariant under list permutations. -/
theorem negCount_eq_of_perm {p₁ p₂ : List ℤ} (h : p₁.Perm p₂) : negCount p₁ = negCount p₂ :=
  h.countP_eq _

/-- `posAbsSum` is invariant under list permutations. -/
theorem posAbsSum_eq_of_perm {p₁ p₂ : List ℤ} (h : p₁.Perm p₂) : posAbsSum p₁ = posAbsSum p₂ :=
  ((h.filter _).map Int.natAbs).sum_eq

/-- `negAbsSum` is invariant under list permutations. -/
theorem negAbsSum_eq_of_perm {p₁ p₂ : List ℤ} (h : p₁.Perm p₂) : negAbsSum p₁ = negAbsSum p₂ :=
  ((h.filter _).map Int.natAbs).sum_eq

/-- `signSum` is invariant under list permutations. -/
theorem signSum_eq_of_perm {p₁ p₂ : List ℤ} (h : p₁.Perm p₂) : signSum p₁ = signSum p₂ :=
  (h.map Int.sign).sum_eq

@[simp, grind =] theorem posCount_rotate (p : List ℤ) (k : ℕ) :
    posCount (p.rotate k) = posCount p :=
  posCount_eq_of_perm (List.rotate_perm p k)

@[simp, grind =] theorem negCount_rotate (p : List ℤ) (k : ℕ) :
    negCount (p.rotate k) = negCount p :=
  negCount_eq_of_perm (List.rotate_perm p k)

@[simp, grind =] theorem posAbsSum_rotate (p : List ℤ) (k : ℕ) :
    posAbsSum (p.rotate k) = posAbsSum p :=
  posAbsSum_eq_of_perm (List.rotate_perm p k)

@[simp, grind =] theorem negAbsSum_rotate (p : List ℤ) (k : ℕ) :
    negAbsSum (p.rotate k) = negAbsSum p :=
  negAbsSum_eq_of_perm (List.rotate_perm p k)

@[simp, grind =] theorem signSum_rotate (p : List ℤ) (k : ℕ) :
    signSum (p.rotate k) = signSum p :=
  signSum_eq_of_perm (List.rotate_perm p k)

/-- If every entry of `p` is nonzero, then `posCount p + negCount p = p.length`. -/
theorem posCount_add_negCount_eq_length {p : List ℤ} (h : ∀ x ∈ p, x ≠ 0) :
    posCount p + negCount p = p.length := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    have ha : a ≠ 0 := h a List.mem_cons_self
    have hl := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [posCount_cons, negCount_cons, List.length_cons]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · simp only [not_lt.mpr (le_of_lt hlt), hlt, ↓reduceIte]; omega
    · exact absurd rfl ha
    · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte]; omega

/-- Each positive entry contributes at least `1` to `posAbsSum p`. -/
theorem posCount_le_posAbsSum (p : List ℤ) : posCount p ≤ posAbsSum p := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp only [posCount_cons, posAbsSum_cons]
    split_ifs with ha <;> omega

/-- Each negative entry contributes at least `1` to `negAbsSum p`. -/
theorem negCount_le_negAbsSum (p : List ℤ) : negCount p ≤ negAbsSum p := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp only [negCount_cons, negAbsSum_cons]
    split_ifs with ha <;> omega

/-- `posAbsSum p + negAbsSum p` equals the sum of all absolute values `(p.map Int.natAbs).sum`. -/
theorem posAbsSum_add_negAbsSum_eq_sum_natAbs (p : List ℤ) :
    posAbsSum p + negAbsSum p = (p.map Int.natAbs).sum := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp only [posAbsSum_cons, negAbsSum_cons, List.map_cons, List.sum_cons]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · simp only [not_lt.mpr (le_of_lt hlt), hlt, ↓reduceIte]; omega
    · simp [ih]
    · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte]; omega

/-- Difference identity `(negAbsSum p : ℤ) - (posAbsSum p : ℤ) = -p.sum`. -/
theorem negAbsSum_sub_posAbsSum_eq_neg_sum (p : List ℤ) :
    (negAbsSum p : ℤ) - (posAbsSum p : ℤ) = -p.sum := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp only [negAbsSum_cons, posAbsSum_cons, List.sum_cons, Nat.cast_add]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · simp only [hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte, Nat.cast_zero]
      have habs : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
      omega
    · simp [ih]
    · simp only [not_lt.mpr (le_of_lt hgt), hgt, ↓reduceIte, Nat.cast_zero]
      have habs : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt hgt)
      omega

/-- Exact count identity `signSum p = (posCount p : ℤ) - (negCount p : ℤ)`. -/
theorem signSum_eq_posCount_sub_negCount (p : List ℤ) :
    signSum p = (posCount p : ℤ) - (negCount p : ℤ) := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp only [signSum_cons, posCount_cons, negCount_cons, Nat.cast_add]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt]
      simp only [not_lt.mpr (le_of_lt hlt), hlt, ↓reduceIte, Nat.cast_zero, Nat.cast_one]; omega
    · simp [ih]
    · rw [Int.sign_eq_one_of_pos hgt]
      simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, Nat.cast_zero, Nat.cast_one]; omega

/-- Appending an opposite twist pair `[q, -q]` leaves `signSum` unchanged. -/
@[grind =] theorem signSum_append_pair (p : List ℤ) (q : ℤ) :
    signSum (p ++ [q, -q]) = signSum p := by
  simp [Int.sign_neg]

private lemma signSum_eq_zero_of_count_symm {pairs : List ℤ}
    (hsym : ∀ x : ℤ, pairs.count x = pairs.count (-x)) : signSum pairs = 0 := by
  have hperm : pairs.Perm (pairs.map (- ·)) := by
    refine List.perm_iff_count.mpr fun x ↦ ?_
    have hmap : (pairs.map (- ·)).count x = pairs.count (-x) := by
      simpa using List.count_map_of_injective pairs (fun z : ℤ ↦ -z) neg_injective (-x)
    rw [hmap, hsym x]
  have heq : signSum pairs = signSum (pairs.map (- ·)) := signSum_eq_of_perm hperm
  rw [signSum_map_neg] at heq
  omega

/-- Canonical opposite-pair reduction preserves `signSum`. -/
@[simp, grind =] theorem signSum_pretzelPairReduce (p : List ℤ) :
    signSum (pretzelPairReduce p) = signSum p := by
  obtain ⟨pairs, _, hperm, hsym⟩ := exists_perm_pairReduce_append_pairs p.length p rfl
  have h := signSum_eq_of_perm hperm
  rw [signSum_append, signSum_eq_zero_of_count_symm hsym, add_zero] at h
  exact h.symm

/-- Scaling every entry by a strictly positive integer `k` preserves `posCount`. -/
theorem posCount_map_mul_of_pos (p : List ℤ) {k : ℤ} (hk : 0 < k) :
    posCount (p.map (k * ·)) = posCount p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, posCount_cons, ih, mul_pos_iff_of_pos_left hk]

/-- Scaling every entry by a strictly positive integer `k` preserves `negCount`. -/
theorem negCount_map_mul_of_pos (p : List ℤ) {k : ℤ} (hk : 0 < k) :
    negCount (p.map (k * ·)) = negCount p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    have hiff : (k * a < 0) ↔ (a < 0) := by
      simpa [mul_neg] using (mul_pos_iff_of_pos_left (b := -a) hk)
    simp only [List.map_cons, negCount_cons, ih, hiff]

/-- Scaling every entry by a strictly positive integer `k` scales `posAbsSum` by `k.natAbs`. -/
theorem posAbsSum_map_mul_of_pos (p : List ℤ) {k : ℤ} (hk : 0 < k) :
    posAbsSum (p.map (k * ·)) = k.natAbs * posAbsSum p := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, posAbsSum_cons, ih, mul_pos_iff_of_pos_left hk, Int.natAbs_mul,
      mul_add]
    split_ifs <;> ring

/-- Scaling every entry by a strictly positive integer `k` scales `negAbsSum` by `k.natAbs`. -/
theorem negAbsSum_map_mul_of_pos (p : List ℤ) {k : ℤ} (hk : 0 < k) :
    negAbsSum (p.map (k * ·)) = k.natAbs * negAbsSum p := by
  induction p with
  | nil => simp
  | cons a l ih =>
    have hiff : (k * a < 0) ↔ (a < 0) := by
      simpa [mul_neg] using (mul_pos_iff_of_pos_left (b := -a) hk)
    simp only [List.map_cons, negAbsSum_cons, ih, hiff, Int.natAbs_mul, mul_add]
    split_ifs <;> ring

/-- Scaling every entry by a strictly positive integer `k` preserves `signSum`. -/
theorem signSum_map_mul_of_pos (p : List ℤ) {k : ℤ} (hk : 0 < k) :
    signSum (p.map (k * ·)) = signSum p := by
  rw [signSum_eq_posCount_sub_negCount, signSum_eq_posCount_sub_negCount,
    posCount_map_mul_of_pos p hk, negCount_map_mul_of_pos p hk]

private lemma list_split_at_index {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    ∃ l₁ l₂ : List α, l = l₁ ++ l[i] :: l₂ ∧ l₁.length = i ∧
      ∀ a : α, l.set i a = l₁ ++ a :: l₂ := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      exact ⟨[], xs, rfl, rfl, fun a ↦ rfl⟩
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      obtain ⟨l₁, l₂, hxs, hlen, hset⟩ := ih hi'
      refine ⟨x :: l₁, l₂, ?_, by simp [hlen], fun a ↦ ?_⟩
      · simpa [List.cons_append] using congrArg (x :: ·) hxs
      · simp [List.set_cons_succ, hset a]

/-- Replacing a strictly positive entry `p[i]` by `-p[i] - 2` decrements `posCount` by `1`. -/
theorem posCount_set_neg_sub_two_add_one {p : List ℤ} {i : ℕ} (hi : i < p.length)
    (hpos : 0 < p[i]) : posCount (p.set i (-p[i] - 2)) + 1 = posCount p := by
  obtain ⟨l₁, l₂, hsplit, _, hset⟩ := list_split_at_index p hi
  rw [hset (-p[i] - 2)]
  conv_rhs => rw [hsplit]
  have hneg : ¬ (0 < -p[i] - 2) := by omega
  simp only [posCount_append, posCount_cons, hpos, hneg, ↓reduceIte]; omega

/-- Replacing a strictly positive entry `p[i]` by `-p[i] - 2` increments `negCount` by `1`. -/
theorem negCount_set_neg_sub_two {p : List ℤ} {i : ℕ} (hi : i < p.length)
    (hpos : 0 < p[i]) : negCount (p.set i (-p[i] - 2)) = negCount p + 1 := by
  obtain ⟨l₁, l₂, hsplit, _, hset⟩ := list_split_at_index p hi
  rw [hset (-p[i] - 2)]
  conv_rhs => rw [hsplit]
  have hnotneg : ¬ (p[i] < 0) := by omega
  have hneg : -p[i] - 2 < 0 := by omega
  simp only [negCount_append, negCount_cons, hnotneg, hneg, ↓reduceIte]; omega

/-- Replacing a strictly positive entry `p[i]` by `-p[i] - 2` decreases `posAbsSum` by
`p[i].natAbs`. -/
theorem posAbsSum_set_neg_sub_two_add {p : List ℤ} {i : ℕ} (hi : i < p.length)
    (hpos : 0 < p[i]) : posAbsSum (p.set i (-p[i] - 2)) + p[i].natAbs = posAbsSum p := by
  obtain ⟨l₁, l₂, hsplit, _, hset⟩ := list_split_at_index p hi
  have hps : posAbsSum p = posAbsSum (l₁ ++ p[i] :: l₂) := congrArg posAbsSum hsplit
  rw [hset (-p[i] - 2), hps]
  have hneg : ¬ (0 < -p[i] - 2) := by omega
  simp only [posAbsSum_append, posAbsSum_cons, hpos, hneg, ↓reduceIte]; omega

/-- Replacing a strictly positive entry `p[i]` by `-p[i] - 2` increases `negAbsSum` by
`p[i].natAbs + 2`. -/
theorem negAbsSum_set_neg_sub_two {p : List ℤ} {i : ℕ} (hi : i < p.length)
    (hpos : 0 < p[i]) : negAbsSum (p.set i (-p[i] - 2)) = negAbsSum p + p[i].natAbs + 2 := by
  obtain ⟨l₁, l₂, hsplit, _, hset⟩ := list_split_at_index p hi
  have hns : negAbsSum p = negAbsSum (l₁ ++ p[i] :: l₂) := congrArg negAbsSum hsplit
  rw [hset (-p[i] - 2), hns]
  have hnotneg : ¬ (p[i] < 0) := by omega
  have hneg : -p[i] - 2 < 0 := by omega
  simp only [negAbsSum_append, negAbsSum_cons, hnotneg, hneg, ↓reduceIte]; omega

/-- Replacing a strictly positive entry `p[i]` by `-p[i] - 2` decreases `signSum` by `2`. -/
theorem signSum_set_neg_sub_two {p : List ℤ} {i : ℕ} (hi : i < p.length)
    (hpos : 0 < p[i]) : signSum (p.set i (-p[i] - 2)) = signSum p - 2 := by
  rw [signSum_eq_posCount_sub_negCount, signSum_eq_posCount_sub_negCount]
  have h1 := posCount_set_neg_sub_two_add_one hi hpos
  have h2 := negCount_set_neg_sub_two hi hpos
  omega

/-! ### 3. Minimal Absolute Value, Unique Minimal Sign, and Reduced Minimal Sign -/

/-- Minimum absolute value `min_{x ∈ p} |x|` of a parameter list `p : List ℤ`, defaulting to `0` on
the empty list `[]`. -/
@[expose] def pretzelMinAbs (p : List ℤ) : ℕ :=
  match p with
  | [] => 0
  | a :: l => l.foldl (fun m x ↦ min m x.natAbs) a.natAbs

/-- Unfolded definition of `PaperLib.KnotTheory.pretzelMinAbs`. -/
theorem pretzelMinAbs_def (p : List ℤ) :
    pretzelMinAbs p = match p with
      | [] => 0
      | a :: l => l.foldl (fun m x ↦ min m x.natAbs) a.natAbs := rfl

@[simp, grind =] theorem pretzelMinAbs_nil : pretzelMinAbs [] = 0 := rfl

@[simp, grind =] theorem pretzelMinAbs_singleton (a : ℤ) : pretzelMinAbs [a] = a.natAbs := rfl

private lemma foldl_min_le_init (l : List ℤ) (m : ℕ) :
    l.foldl (fun k x ↦ min k x.natAbs) m ≤ m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons y ys ih => exact (ih (min m y.natAbs)).trans (min_le_left _ _)

private lemma foldl_min_le_of_mem {l : List ℤ} {m : ℕ} {x : ℤ} (hx : x ∈ l) :
    l.foldl (fun k y ↦ min k y.natAbs) m ≤ x.natAbs := by
  induction l generalizing m with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (foldl_min_le_init ys _).trans (min_le_right _ _)
    · exact ih hmem

private lemma foldl_min_eq_init_or_mem (l : List ℤ) (m : ℕ) :
    l.foldl (fun k y ↦ min k y.natAbs) m = m ∨
      ∃ x ∈ l, x.natAbs = l.foldl (fun k y ↦ min k y.natAbs) m := by
  induction l generalizing m with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    rcases ih (min m y.natAbs) with hinit | ⟨x, hx, heq⟩
    · rcases min_cases m y.natAbs with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl (hinit.trans hmin)
      · exact Or.inr ⟨y, List.mem_cons_self, (hinit.trans hmin).symm⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, heq⟩

/-- Every entry `x ∈ p` has `pretzelMinAbs p ≤ x.natAbs`. -/
theorem pretzelMinAbs_le_of_mem {p : List ℤ} {x : ℤ} (hx : x ∈ p) :
    pretzelMinAbs p ≤ x.natAbs := by
  cases p with
  | nil => simp at hx
  | cons a l =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact foldl_min_le_init l x.natAbs
    · exact foldl_min_le_of_mem hmem

/-- If `p` is nonempty, `pretzelMinAbs p` is attained by some `x ∈ p`. -/
theorem exists_mem_natAbs_eq_pretzelMinAbs {p : List ℤ} (hp : p ≠ []) :
    ∃ x ∈ p, x.natAbs = pretzelMinAbs p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a l =>
    rcases foldl_min_eq_init_or_mem l a.natAbs with hinit | ⟨x, hx, heq⟩
    · exact ⟨a, List.mem_cons_self, hinit.symm⟩
    · exact ⟨x, List.mem_cons_of_mem a hx, heq⟩

/-- Characterization of `pretzelMinAbs p` for nonempty `p`: `pretzelMinAbs p` is the unique natural
number attained by some `x ∈ p` and bounding `y.natAbs` from below for all `y ∈ p`. -/
theorem pretzelMinAbs_eq_iff {p : List ℤ} (hp : p ≠ []) (m : ℕ) :
    pretzelMinAbs p = m ↔ (∃ x ∈ p, x.natAbs = m) ∧ ∀ y ∈ p, m ≤ y.natAbs := by
  constructor
  · rintro rfl
    exact ⟨exists_mem_natAbs_eq_pretzelMinAbs hp, fun y hy ↦ pretzelMinAbs_le_of_mem hy⟩
  · rintro ⟨⟨x, hx, hxm⟩, hle⟩
    obtain ⟨z, hz, hzm⟩ := exists_mem_natAbs_eq_pretzelMinAbs hp
    exact le_antisymm (hxm ▸ pretzelMinAbs_le_of_mem hx) (hzm ▸ hle z hz)

/-- `pretzelMinAbs` is invariant under list permutations. -/
theorem pretzelMinAbs_eq_of_perm {p₁ p₂ : List ℤ} (h : p₁.Perm p₂) :
    pretzelMinAbs p₁ = pretzelMinAbs p₂ := by
  by_cases h1 : p₁ = []
  · subst h1; rw [h.nil_eq]
  · have h2 : p₂ ≠ [] := fun hnil ↦ h1 (by subst hnil; exact h.symm.nil_eq.symm)
    obtain ⟨x, hx, hxm⟩ := exists_mem_natAbs_eq_pretzelMinAbs h1
    obtain ⟨y, hy, hym⟩ := exists_mem_natAbs_eq_pretzelMinAbs h2
    exact le_antisymm (hym ▸ pretzelMinAbs_le_of_mem (h.symm.subset hy))
      (hxm ▸ pretzelMinAbs_le_of_mem (h.subset hx))

/-- Elementwise negation preserves `pretzelMinAbs`. -/
@[simp, grind =] theorem pretzelMinAbs_map_neg (p : List ℤ) :
    pretzelMinAbs (p.map (- ·)) = pretzelMinAbs p := by
  by_cases hp : p = []
  · subst hp; rfl
  · have hne : p.map (- ·) ≠ [] := by simpa using hp
    refine (pretzelMinAbs_eq_iff hne (pretzelMinAbs p)).mpr ⟨?_, ?_⟩
    · obtain ⟨x, hx, hxm⟩ := exists_mem_natAbs_eq_pretzelMinAbs hp
      exact ⟨-x, List.mem_map_of_mem hx, by simpa using hxm⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      simpa using pretzelMinAbs_le_of_mem hx

/-- Reversal preserves `pretzelMinAbs`. -/
@[simp, grind =] theorem pretzelMinAbs_reverse (p : List ℤ) :
    pretzelMinAbs p.reverse = pretzelMinAbs p :=
  pretzelMinAbs_eq_of_perm (List.reverse_perm p)

/-- Cyclic rotation preserves `pretzelMinAbs`. -/
@[simp, grind =] theorem pretzelMinAbs_rotate (p : List ℤ) (k : ℕ) :
    pretzelMinAbs (p.rotate k) = pretzelMinAbs p :=
  pretzelMinAbs_eq_of_perm (List.rotate_perm p k)

/-- Scaling every entry by an integer `k` scales `pretzelMinAbs` by `k.natAbs`. -/
theorem pretzelMinAbs_map_mul (p : List ℤ) (k : ℤ) :
    pretzelMinAbs (p.map (k * ·)) = k.natAbs * pretzelMinAbs p := by
  by_cases hp : p = []
  · subst hp; simp
  · have hne : p.map (k * ·) ≠ [] := by simpa using hp
    refine (pretzelMinAbs_eq_iff hne (k.natAbs * pretzelMinAbs p)).mpr ⟨?_, ?_⟩
    · obtain ⟨x, hx, hxm⟩ := exists_mem_natAbs_eq_pretzelMinAbs hp
      exact ⟨k * x, List.mem_map_of_mem hx, by rw [Int.natAbs_mul, hxm]⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left k.natAbs (pretzelMinAbs_le_of_mem hx)

/-- Scaling every entry by a strictly positive integer `k` scales `(pretzelMinAbs : ℤ)` by `k`. -/
theorem pretzelMinAbs_map_mul_of_pos (p : List ℤ) {k : ℤ} (hk : 0 < k) :
    (pretzelMinAbs (p.map (k * ·)) : ℤ) = k * (pretzelMinAbs p : ℤ) := by
  rw [pretzelMinAbs_map_mul, Nat.cast_mul, Int.natAbs_of_nonneg (le_of_lt hk)]

/-- Predicate asserting that all entries of `p` attaining the minimal absolute value
`pretzelMinAbs p` share the same sign (Case (b) in the odd pretzel classification). -/
@[expose] def HasUniqueMinAbsSign (p : List ℤ) : Prop :=
  ∀ x ∈ p, ∀ y ∈ p, x.natAbs = pretzelMinAbs p → y.natAbs = pretzelMinAbs p →
    Int.sign x = Int.sign y

/-- Unfolded definition of `PaperLib.KnotTheory.HasUniqueMinAbsSign`. -/
theorem hasUniqueMinAbsSign_def (p : List ℤ) :
    HasUniqueMinAbsSign p =
      (∀ x ∈ p, ∀ y ∈ p, x.natAbs = pretzelMinAbs p → y.natAbs = pretzelMinAbs p →
        Int.sign x = Int.sign y) := rfl

/-- Equivalence unfolding `PaperLib.KnotTheory.HasUniqueMinAbsSign`. -/
@[grind =] theorem hasUniqueMinAbsSign_iff (p : List ℤ) :
    HasUniqueMinAbsSign p ↔
      ∀ x ∈ p, ∀ y ∈ p, x.natAbs = pretzelMinAbs p → y.natAbs = pretzelMinAbs p →
        Int.sign x = Int.sign y := Iff.rfl

/-- Decidability of `PaperLib.KnotTheory.HasUniqueMinAbsSign`. -/
instance instDecidableHasUniqueMinAbsSign (p : List ℤ) : Decidable (HasUniqueMinAbsSign p) :=
  inferInstanceAs (Decidable (∀ x ∈ p, ∀ y ∈ p, _))

/-- Positive witness: `[1, -5, -3]` satisfies `HasUniqueMinAbsSign`. -/
theorem hasUniqueMinAbsSign_one_neg_five_neg_three : HasUniqueMinAbsSign [1, -5, -3] := by decide

/-- Negative witness: `[3, -3, 5]` fails `HasUniqueMinAbsSign`. -/
theorem not_hasUniqueMinAbsSign_three_neg_three_five : ¬ HasUniqueMinAbsSign [3, -3, 5] := by decide

/-- `HasUniqueMinAbsSign` is invariant under list permutations. -/
theorem HasUniqueMinAbsSign.perm {p₁ p₂ : List ℤ} (huniq : HasUniqueMinAbsSign p₁)
    (h : p₁.Perm p₂) : HasUniqueMinAbsSign p₂ := by
  intro x hx y hy hxm hym
  rw [← pretzelMinAbs_eq_of_perm h] at hxm hym
  exact huniq x (h.symm.subset hx) y (h.symm.subset hy) hxm hym

/-- `HasUniqueMinAbsSign` is preserved under list reversal. -/
theorem HasUniqueMinAbsSign.reverse {p : List ℤ} (huniq : HasUniqueMinAbsSign p) :
    HasUniqueMinAbsSign p.reverse :=
  huniq.perm (List.reverse_perm p).symm

/-- `HasUniqueMinAbsSign` is preserved under cyclic rotation. -/
theorem HasUniqueMinAbsSign.rotate {p : List ℤ} (huniq : HasUniqueMinAbsSign p) (k : ℕ) :
    HasUniqueMinAbsSign (p.rotate k) :=
  huniq.perm (List.rotate_perm p k).symm

/-- `HasUniqueMinAbsSign` is preserved under elementwise negation. -/
theorem HasUniqueMinAbsSign.map_neg {p : List ℤ} (huniq : HasUniqueMinAbsSign p) :
    HasUniqueMinAbsSign (p.map (- ·)) := by
  intro x hx y hy hxm hym
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  rw [pretzelMinAbs_map_neg, Int.natAbs_neg] at hxm hym
  rw [Int.sign_neg, Int.sign_neg, huniq a ha b hb hxm hym]

/-- `HasUniqueMinAbsSign` is preserved under scaling by a strictly positive integer `k`. -/
theorem HasUniqueMinAbsSign.map_mul_of_pos {p : List ℤ} (huniq : HasUniqueMinAbsSign p)
    {k : ℤ} (hk : 0 < k) : HasUniqueMinAbsSign (p.map (k * ·)) := by
  intro x hx y hy hxm hym
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  rw [pretzelMinAbs_map_mul p k, Int.natAbs_mul] at hxm hym
  have hk_ne : k.natAbs ≠ 0 := by omega
  have ham : a.natAbs = pretzelMinAbs p := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk_ne) hxm
  have hbm : b.natAbs = pretzelMinAbs p := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk_ne) hym
  rw [Int.sign_mul, Int.sign_mul, huniq a ha b hb ham hbm]

/-- Every odd pretzel parameter list becomes uniquely minimal-signed after opposite-pair
reduction. -/
theorem IsOddPretzel.hasUniqueMinAbsSign_pretzelPairReduce {p : List ℤ} (hp : IsOddPretzel p) :
    HasUniqueMinAbsSign (PaperLib.KnotTheory.pretzelPairReduce p) := by
  have hred := hp.pretzelPairReduce
  intro x hx y hy hxm hym
  have hxy : x.natAbs = y.natAbs := hxm.trans hym.symm
  rcases Int.natAbs_eq_natAbs_iff.mp hxy with rfl | rfl
  · rfl
  · exact absurd ⟨hx, by simpa using hy⟩
      (not_mem_and_neg_mem_pretzelPairReduce p (hred.ne_zero_of_mem hx))

/-- Reduced minimal-absolute-value sign `ε(p) ∈ {-1, 0, 1}` of `p : List ℤ`: `+1` if
`pretzelMinAbs (pretzelPairReduce p)` lies in `pretzelPairReduce p`, `-1` if its negation lies in
`pretzelPairReduce p`, and `0` otherwise. -/
@[expose] def pretzelMinAbsSign (p : List ℤ) : ℤ :=
  let r := pretzelPairReduce p
  if (pretzelMinAbs r : ℤ) ∈ r then 1 else if -((pretzelMinAbs r : ℤ)) ∈ r then -1 else 0

/-- Unfolded definition of `PaperLib.KnotTheory.pretzelMinAbsSign`. -/
theorem pretzelMinAbsSign_def (p : List ℤ) :
    pretzelMinAbsSign p =
      let r := pretzelPairReduce p
      if (pretzelMinAbs r : ℤ) ∈ r then 1 else if -((pretzelMinAbs r : ℤ)) ∈ r then -1 else 0 :=
  rfl

/-- For an odd pretzel parameter list `p`, `pretzelMinAbsSign p` equals `Int.sign a` for every
minimal-absolute-value entry `a ∈ pretzelPairReduce p`. -/
theorem pretzelMinAbsSign_eq_sign_of_mem_pretzelPairReduce {p : List ℤ} (hp : IsOddPretzel p)
    {a : ℤ} (ha : a ∈ pretzelPairReduce p)
    (hmin : a.natAbs = pretzelMinAbs (pretzelPairReduce p)) :
    pretzelMinAbsSign p = Int.sign a := by
  have hred := hp.pretzelPairReduce
  have ha0 : a ≠ 0 := hred.ne_zero_of_mem ha
  rw [pretzelMinAbsSign_def]
  dsimp only
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · have ha_eq : -((pretzelMinAbs (pretzelPairReduce p) : ℤ)) = a := by
      rw [← hmin, Int.ofNat_natAbs_of_nonpos (le_of_lt hlt), neg_neg]
    have hnot : (pretzelMinAbs (pretzelPairReduce p) : ℤ) ∉ pretzelPairReduce p := by
      intro hmem
      have hneg_mem : -((pretzelMinAbs (pretzelPairReduce p) : ℤ)) ∈ pretzelPairReduce p :=
        ha_eq.symm ▸ ha
      exact not_mem_and_neg_mem_pretzelPairReduce p (by omega) ⟨hmem, hneg_mem⟩
    have hmem_neg : -((pretzelMinAbs (pretzelPairReduce p) : ℤ)) ∈ pretzelPairReduce p :=
      ha_eq.symm ▸ ha
    simp only [hnot, hmem_neg, ↓reduceIte, Int.sign_eq_neg_one_of_neg hlt]
  · exact absurd rfl ha0
  · have ha_eq : (pretzelMinAbs (pretzelPairReduce p) : ℤ) = a := by
      rw [← hmin, Int.natAbs_of_nonneg (le_of_lt hgt)]
    have hmem_pos : (pretzelMinAbs (pretzelPairReduce p) : ℤ) ∈ pretzelPairReduce p :=
      ha_eq.symm ▸ ha
    simp only [hmem_pos, ↓reduceIte, Int.sign_eq_one_of_pos hgt]

/-- For an odd pretzel parameter list `p` satisfying `HasUniqueMinAbsSign p`, `pretzelMinAbsSign p`
equals `Int.sign a` for every minimal-absolute-value entry `a ∈ p`. -/
theorem pretzelMinAbsSign_eq_sign_of_hasUniqueMinAbsSign {p : List ℤ} (hp : IsOddPretzel p)
    (huniq : HasUniqueMinAbsSign p) {a : ℤ} (ha : a ∈ p) (hmin : a.natAbs = pretzelMinAbs p) :
    pretzelMinAbsSign p = Int.sign a := by
  have ha0 : a ≠ 0 := hp.ne_zero_of_mem ha
  have hnotneg : -a ∉ p := by
    intro hna
    have hmin_neg : (-a).natAbs = pretzelMinAbs p := by simpa using hmin
    have hsign := huniq a ha (-a) hna hmin hmin_neg
    rw [Int.sign_neg] at hsign
    have hsz : Int.sign a = 0 := by omega
    exact ha0 (Int.sign_eq_zero_iff_zero.mp hsz)
  have ha_red : a ∈ pretzelPairReduce p := by
    refine List.count_pos_iff.mp ?_
    simp only [count_pretzelPairReduce, ha0, ↓reduceIte, List.count_eq_zero.mpr hnotneg,
      Nat.sub_zero]
    exact List.count_pos_iff.mpr ha
  have hmin_red : a.natAbs = pretzelMinAbs (pretzelPairReduce p) := by
    have hle1 : pretzelMinAbs (pretzelPairReduce p) ≤ a.natAbs :=
      pretzelMinAbs_le_of_mem ha_red
    obtain ⟨b, hb, hbm⟩ := exists_mem_natAbs_eq_pretzelMinAbs hp.pretzelPairReduce.ne_nil
    have hle2 : a.natAbs ≤ b.natAbs :=
      hmin ▸ pretzelMinAbs_le_of_mem (mem_of_mem_pretzelPairReduce hb)
    omega
  exact pretzelMinAbsSign_eq_sign_of_mem_pretzelPairReduce hp ha_red hmin_red

/-- `pretzelMinAbsSign` is invariant under list permutations. -/
theorem pretzelMinAbsSign_eq_of_perm {p₁ p₂ : List ℤ} (h : p₁.Perm p₂) :
    pretzelMinAbsSign p₁ = pretzelMinAbsSign p₂ := by
  simp [pretzelMinAbsSign_def, pretzelPairReduce_eq_of_perm h]

/-- Appending an opposite twist pair `[q, -q]` leaves `pretzelMinAbsSign` unchanged. -/
@[simp, grind =] theorem pretzelMinAbsSign_append_pair (p : List ℤ) (q : ℤ) :
    pretzelMinAbsSign (p ++ [q, -q]) = pretzelMinAbsSign p := by
  simp [pretzelMinAbsSign_def]

/-- `pretzelMinAbsSign` is invariant under `pretzelPairReduce`. -/
@[simp, grind =] theorem pretzelMinAbsSign_pretzelPairReduce (p : List ℤ) :
    pretzelMinAbsSign (pretzelPairReduce p) = pretzelMinAbsSign p := by
  simp [pretzelMinAbsSign_def]

/-- Reversal preserves `pretzelMinAbsSign`. -/
@[simp, grind =] theorem pretzelMinAbsSign_reverse (p : List ℤ) :
    pretzelMinAbsSign p.reverse = pretzelMinAbsSign p :=
  pretzelMinAbsSign_eq_of_perm (List.reverse_perm p)

/-- Cyclic rotation preserves `pretzelMinAbsSign`. -/
@[simp, grind =] theorem pretzelMinAbsSign_rotate (p : List ℤ) (k : ℕ) :
    pretzelMinAbsSign (p.rotate k) = pretzelMinAbsSign p :=
  pretzelMinAbsSign_eq_of_perm (List.rotate_perm p k)

/-- Elementwise negation negates `pretzelMinAbsSign` on odd pretzel parameter lists. -/
theorem pretzelMinAbsSign_map_neg {p : List ℤ} (hp : IsOddPretzel p) :
    pretzelMinAbsSign (p.map (- ·)) = -pretzelMinAbsSign p := by
  obtain ⟨a, ha, hmin⟩ := exists_mem_natAbs_eq_pretzelMinAbs hp.pretzelPairReduce.ne_nil
  have h1 := pretzelMinAbsSign_eq_sign_of_mem_pretzelPairReduce hp ha hmin
  have hneg_mem : -a ∈ pretzelPairReduce (p.map (- ·)) := by
    rw [pretzelPairReduce_map_neg]; exact List.mem_map_of_mem ha
  have hneg_min : (-a).natAbs = pretzelMinAbs (pretzelPairReduce (p.map (- ·))) := by
    rw [pretzelPairReduce_map_neg, pretzelMinAbs_map_neg, Int.natAbs_neg]; exact hmin
  have h2 := pretzelMinAbsSign_eq_sign_of_mem_pretzelPairReduce hp.map_neg hneg_mem hneg_min
  rw [h1, h2, Int.sign_neg]

private lemma pretzelPairReduce_map_mul_perm (p : List ℤ) {k : ℤ} (hk : k ≠ 0) :
    (pretzelPairReduce (p.map (k * ·))).Perm ((pretzelPairReduce p).map (k * ·)) := by
  have hmul_inj : Function.Injective (fun z : ℤ ↦ k * z) := mul_right_injective₀ hk
  refine List.perm_iff_count.mpr fun x ↦ ?_
  by_cases hdvd : k ∣ x
  · obtain ⟨y, rfl⟩ := hdvd
    have hmap_p : (p.map (k * ·)).count (k * y) = p.count y :=
      List.count_map_of_injective p (fun z : ℤ ↦ k * z) hmul_inj y
    have hmap_neg : (p.map (k * ·)).count (-(k * y)) = p.count (-y) := by
      rw [show -(k * y) = k * (-y) by ring]
      exact List.count_map_of_injective p (fun z : ℤ ↦ k * z) hmul_inj (-y)
    have hmap_red : ((pretzelPairReduce p).map (k * ·)).count (k * y) =
        (pretzelPairReduce p).count y :=
      List.count_map_of_injective (pretzelPairReduce p) (fun z : ℤ ↦ k * z) hmul_inj y
    rw [hmap_red, count_pretzelPairReduce, count_pretzelPairReduce]
    by_cases hy0 : y = 0
    · subst hy0
      have hmap0 : (p.map (k * ·)).count 0 = p.count 0 := by simpa using hmap_p
      simp [hmap0]
    · have hky0 : k * y ≠ 0 := mul_ne_zero hk hy0
      simp only [hky0, hy0, ↓reduceIte, hmap_p, hmap_neg]
  · have hnot_red : x ∉ (pretzelPairReduce p).map (k * ·) := by
      intro hmem
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hmem
      exact hdvd ⟨y, rfl⟩
    have hnot_p : x ∉ p.map (k * ·) := by
      intro hmem
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hmem
      exact hdvd ⟨y, rfl⟩
    rw [List.count_eq_zero.mpr hnot_red, count_pretzelPairReduce]
    have hx0 : x ≠ 0 := fun h0 ↦ hdvd (h0 ▸ dvd_zero k)
    simp only [hx0, ↓reduceIte, List.count_eq_zero.mpr hnot_p, Nat.zero_sub]

/-- Scaling an odd pretzel parameter list by a positive odd integer preserves
`pretzelMinAbsSign`. -/
theorem pretzelMinAbsSign_map_mul_of_pos {p : List ℤ} (hp : IsOddPretzel p) {k : ℤ}
    (hkpos : 0 < k) (hkodd : Odd k) : pretzelMinAbsSign (p.map (k * ·)) = pretzelMinAbsSign p := by
  have hk0 : k ≠ 0 := ne_of_gt hkpos
  obtain ⟨a, ha, hmin⟩ := exists_mem_natAbs_eq_pretzelMinAbs hp.pretzelPairReduce.ne_nil
  have h1 := pretzelMinAbsSign_eq_sign_of_mem_pretzelPairReduce hp ha hmin
  have hperm := pretzelPairReduce_map_mul_perm p hk0
  have hka_mem : k * a ∈ pretzelPairReduce (p.map (k * ·)) :=
    hperm.symm.subset (List.mem_map_of_mem ha)
  have hka_min : (k * a).natAbs = pretzelMinAbs (pretzelPairReduce (p.map (k * ·))) := by
    rw [pretzelMinAbs_eq_of_perm hperm, pretzelMinAbs_map_mul _ k, Int.natAbs_mul, hmin]
  have h2 := pretzelMinAbsSign_eq_sign_of_mem_pretzelPairReduce (hp.map_mul_of_odd hkodd)
    hka_mem hka_min
  rw [h1, h2, Int.sign_mul, Int.sign_eq_one_of_pos hkpos, one_mul]

/-- If an odd pretzel parameter list has no negative entries, then `pretzelMinAbsSign p = 1`. -/
theorem pretzelMinAbsSign_eq_one_of_negCount_eq_zero {p : List ℤ} (hp : IsOddPretzel p)
    (hneg : negCount p = 0) : pretzelMinAbsSign p = 1 := by
  obtain ⟨a, ha, hmin⟩ := exists_mem_natAbs_eq_pretzelMinAbs hp.pretzelPairReduce.ne_nil
  have ha_p : a ∈ p := mem_of_mem_pretzelPairReduce ha
  have hnot_neg : ¬ (a < 0) := by
    have h0 := (List.countP_eq_zero.mp hneg) a ha_p
    simpa using h0
  have ha_pos : 0 < a := lt_of_le_of_ne (not_lt.mp hnot_neg) (hp.ne_zero_of_mem ha_p).symm
  rw [pretzelMinAbsSign_eq_sign_of_mem_pretzelPairReduce hp ha hmin,
    Int.sign_eq_one_of_pos ha_pos]

/-- If an odd pretzel parameter list has no positive entries, then `pretzelMinAbsSign p = -1`. -/
theorem pretzelMinAbsSign_eq_neg_one_of_posCount_eq_zero {p : List ℤ} (hp : IsOddPretzel p)
    (hpos : posCount p = 0) : pretzelMinAbsSign p = -1 := by
  have hneg : negCount (p.map (- ·)) = 0 := by rw [negCount_map_neg, hpos]
  have h1 := pretzelMinAbsSign_eq_one_of_negCount_eq_zero hp.map_neg hneg
  rw [pretzelMinAbsSign_map_neg hp] at h1
  omega

/-- Twist-step invariance of `pretzelMinAbs`: if `p[0]` is a minimal-absolute-value entry
and `j ≠ 0` has `0 < p[j]`, then `p' = p.set j (-p[j] - 2)` satisfies
`pretzelMinAbs p' = pretzelMinAbs p`. -/
theorem pretzelMinAbs_set_neg_sub_two {p : List ℤ} (hp : IsOddPretzel p) {j : ℕ}
    (hj : j < p.length) (hj0 : j ≠ 0)
    (hmin0 : (p[0]'(hp.length_pos)).natAbs = pretzelMinAbs p) (hposj : 0 < p[j]) :
    pretzelMinAbs (p.set j (-p[j] - 2)) = pretzelMinAbs p := by
  have hne : p.set j (-p[j] - 2) ≠ [] := (hp.set_neg_sub_two hj).ne_nil
  refine (pretzelMinAbs_eq_iff hne (pretzelMinAbs p)).mpr ⟨?_, ?_⟩
  · refine ⟨p[0]'(hp.length_pos), ?_, hmin0⟩
    have h0lt : 0 < (p.set j (-p[j] - 2)).length := by simpa using hp.length_pos
    have hget : (p.set j (-p[j] - 2))[0]'h0lt = p[0]'(hp.length_pos) := List.getElem_set_ne hj0 h0lt
    exact hget ▸ List.getElem_mem h0lt
  · intro y hy
    rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
    have hi' : i < p.length := by simpa using hi
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self hi]
      have hle : pretzelMinAbs p ≤ p[j].natAbs := pretzelMinAbs_le_of_mem (List.getElem_mem hj)
      omega
    · rw [List.getElem_set_ne hji]
      exact pretzelMinAbs_le_of_mem (List.getElem_mem hi')

/-- Twist-step invariance of `HasUniqueMinAbsSign`: replacing a positive non-zeroth entry `p[j]` by
`-p[j] - 2` when `p[0]` attains the minimum absolute value preserves `HasUniqueMinAbsSign`. -/
theorem hasUniqueMinAbsSign_set_neg_sub_two {p : List ℤ} (hp : IsOddPretzel p)
    (huniq : HasUniqueMinAbsSign p) {j : ℕ} (hj : j < p.length) (hj0 : j ≠ 0)
    (hmin0 : (p[0]'(hp.length_pos)).natAbs = pretzelMinAbs p)
    (hposj : 0 < p[j]) : HasUniqueMinAbsSign (p.set j (-p[j] - 2)) := by
  have hmin_eq := pretzelMinAbs_set_neg_sub_two hp hj hj0 hmin0 hposj
  intro x hx y hy hxm hym
  rw [hmin_eq] at hxm hym
  have hmem_orig : ∀ z ∈ p.set j (-p[j] - 2), z.natAbs = pretzelMinAbs p → z ∈ p := by
    intro z hz hzm
    rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
    have hi' : i < p.length := by simpa using hi
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self hi] at hzm
      have hle : pretzelMinAbs p ≤ p[j].natAbs := pretzelMinAbs_le_of_mem (List.getElem_mem hj)
      omega
    · rw [List.getElem_set_ne hji]
      exact List.getElem_mem hi'
  exact huniq x (hmem_orig x hx hxm) y (hmem_orig y hy hym) hxm hym

/-- Twist-step invariance of `pretzelMinAbsSign`: under the twist-step hypotheses,
`pretzelMinAbsSign (p.set j (-p[j] - 2)) = pretzelMinAbsSign p`. -/
theorem pretzelMinAbsSign_set_neg_sub_two {p : List ℤ} (hp : IsOddPretzel p)
    (huniq : HasUniqueMinAbsSign p) {j : ℕ} (hj : j < p.length) (hj0 : j ≠ 0)
    (hmin0 : (p[0]'(hp.length_pos)).natAbs = pretzelMinAbs p)
    (hposj : 0 < p[j]) : pretzelMinAbsSign (p.set j (-p[j] - 2)) = pretzelMinAbsSign p := by
  have hhp' := hp.set_neg_sub_two hj
  have huniq' := hasUniqueMinAbsSign_set_neg_sub_two hp huniq hj hj0 hmin0 hposj
  have hmin_eq := pretzelMinAbs_set_neg_sub_two hp hj hj0 hmin0 hposj
  have h0lt : 0 < (p.set j (-p[j] - 2)).length := by simpa using hp.length_pos
  have h0mem' : p[0]'(hp.length_pos) ∈ p.set j (-p[j] - 2) := by
    have hget : (p.set j (-p[j] - 2))[0]'h0lt = p[0]'(hp.length_pos) := List.getElem_set_ne hj0 h0lt
    exact hget ▸ List.getElem_mem h0lt
  have h1 := pretzelMinAbsSign_eq_sign_of_hasUniqueMinAbsSign hhp' huniq' h0mem'
    (hmin0.trans hmin_eq.symm)
  have h2 := pretzelMinAbsSign_eq_sign_of_hasUniqueMinAbsSign hp huniq
    (List.getElem_mem hp.length_pos) hmin0
  rw [h1, h2]

private lemma eq_of_posCount_eq_one {p : List ℤ} (hpos : posCount p = 1)
    {a b : ℤ} (ha : a ∈ p) (hb : b ∈ p) (ha_pos : 0 < a) (hb_pos : 0 < b) : a = b := by
  induction p with
  | nil => simp at ha
  | cons x xs ih =>
    rw [posCount_cons] at hpos
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte] at hpos
      have hxs0 : posCount xs = 0 := by omega
      have hno_pos : ∀ z ∈ xs, ¬ (0 < z) := fun z hz ↦ by
        simpa using (List.countP_eq_zero.mp hxs0) z hz
      rcases List.mem_cons.mp ha with rfl | hax
      · rcases List.mem_cons.mp hb with rfl | hbx
        · rfl
        · exact absurd hb_pos (hno_pos b hbx)
      · exact absurd ha_pos (hno_pos a hax)
    · simp only [hx, ↓reduceIte, zero_add] at hpos
      rcases List.mem_cons.mp ha with rfl | hax
      · exact absurd ha_pos hx
      · rcases List.mem_cons.mp hb with rfl | hbx
        · exact absurd hb_pos hx
        · exact ih hpos hax hbx

/-- Base-case Rudolph inequality (`posCount p = 1`): if `p` is an odd pretzel parameter list with
`HasUniqueMinAbsSign p`, `posCount p = 1`, and `pretzelMinAbsSign p = 1`, then the unique positive
entry `p₁ ∈ p` satisfies `p₁ + y < 0` for every negative entry `y ∈ p`. -/
theorem add_neg_lt_zero_of_posCount_eq_one {p : List ℤ} (hp : IsOddPretzel p)
    (huniq : HasUniqueMinAbsSign p) (hpos : posCount p = 1) (hsign : pretzelMinAbsSign p = 1)
    {p₁ y : ℤ} (hp₁ : p₁ ∈ p) (hp₁_pos : 0 < p₁) (hy : y ∈ p) (hy_neg : y < 0) :
    p₁ + y < 0 := by
  obtain ⟨m, hm, hm_min⟩ := exists_mem_natAbs_eq_pretzelMinAbs hp.ne_nil
  have hm_sign : Int.sign m = 1 := by
    rw [← pretzelMinAbsSign_eq_sign_of_hasUniqueMinAbsSign hp huniq hm hm_min, hsign]
  have hm_pos : 0 < m := Int.sign_eq_one_iff_pos.mp hm_sign
  have hp₁_eq : p₁ = m := eq_of_posCount_eq_one hpos hp₁ hm hp₁_pos hm_pos
  subst hp₁_eq
  have hle : p₁.natAbs ≤ y.natAbs := hm_min ▸ pretzelMinAbs_le_of_mem hy
  have hne : p₁.natAbs ≠ y.natAbs := by
    intro heq
    have hy_min : y.natAbs = pretzelMinAbs p := heq.symm.trans hm_min
    have hsy := huniq p₁ hm y hy hm_min hy_min
    rw [hm_sign, Int.sign_eq_neg_one_of_neg hy_neg] at hsy
    omega
  omega

/-! ### 4. Reciprocal Sum Nonvanishing -/

/-- Cleared-denominator numerator `∑_i ∏_{j ≠ i} a_j` of the reciprocal sum `∑_i a_i⁻¹`. -/
private def clearedInvNumer : List ℤ → ℤ
  | [] => 0
  | a :: l => l.prod + a * clearedInvNumer l

private lemma sum_inv_rat_mul_prod :
    ∀ p : List ℤ, (∀ x ∈ p, x ≠ 0) →
      (p.map fun a : ℤ ↦ (a : ℚ)⁻¹).sum * (p.prod : ℚ) = (clearedInvNumer p : ℚ)
  | [], _ => by simp [clearedInvNumer]
  | a :: l, h => by
    have ha : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (h a List.mem_cons_self)
    have hl := sum_inv_rat_mul_prod l fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.prod_cons, clearedInvNumer, Int.cast_add,
      Int.cast_mul]
    rw [add_mul, ← mul_assoc, inv_mul_cancel₀ ha, one_mul,
      show (l.map fun a : ℤ ↦ (a : ℚ)⁻¹).sum * ((a : ℚ) * (l.prod : ℚ)) =
        (a : ℚ) * ((l.map fun a : ℤ ↦ (a : ℚ)⁻¹).sum * (l.prod : ℚ)) by ring, hl]

private lemma odd_prod_of_forall_odd :
    ∀ p : List ℤ, (∀ x ∈ p, Odd x) → Odd p.prod
  | [], _ => by simp
  | a :: l, h => by
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul
      (odd_prod_of_forall_odd l fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma clearedInvNumer_mod_two :
    ∀ p : List ℤ, (∀ x ∈ p, Odd x) → clearedInvNumer p % 2 = (p.length : ℤ) % 2
  | [], _ => by simp [clearedInvNumer]
  | a :: l, h => by
    have ha : Odd a := h a List.mem_cons_self
    have hl_odd : ∀ x ∈ l, Odd x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have hprod : Odd l.prod := odd_prod_of_forall_odd l hl_odd
    have ih := clearedInvNumer_mod_two l hl_odd
    obtain ⟨k₁, hk₁⟩ := ha
    obtain ⟨k₂, hk₂⟩ := hprod
    simp only [clearedInvNumer, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hk₁, hk₂]
    have hmod_mul : ((2 * k₁ + 1) * clearedInvNumer l) % 2 = clearedInvNumer l % 2 := by
      have : (2 * k₁ + 1) * clearedInvNumer l =
          2 * (k₁ * clearedInvNumer l) + clearedInvNumer l := by ring
      rw [this]; omega
    omega

/-- For every odd pretzel parameter list `p`, the rational reciprocal sum `∑_{a ∈ p} a⁻¹` is
nonzero. -/
theorem sum_inv_rat_ne_zero {p : List ℤ} (hp : IsOddPretzel p) :
    (p.map fun a : ℤ ↦ (a : ℚ)⁻¹).sum ≠ 0 := by
  intro hzero
  have hmul := sum_inv_rat_mul_prod p fun x hx ↦ hp.ne_zero_of_mem hx
  rw [hzero, zero_mul] at hmul
  have hnum0 : clearedInvNumer p = 0 := Int.cast_eq_zero.mp hmul.symm
  have hmod := clearedInvNumer_mod_two p hp.2
  rw [hnum0] at hmod
  obtain ⟨m, hm⟩ := hp.1
  omega

/-- For every odd pretzel parameter list `p`, the real reciprocal sum `∑_{a ∈ p} a⁻¹` is
nonzero. -/
theorem sum_inv_real_ne_zero {p : List ℤ} (hp : IsOddPretzel p) :
    (p.map fun a : ℤ ↦ (a : ℝ)⁻¹).sum ≠ 0 := by
  have hcast : ∀ q : List ℤ,
      ((q.map fun a : ℤ ↦ (a : ℚ)⁻¹).sum : ℝ) = (q.map fun a : ℤ ↦ (a : ℝ)⁻¹).sum := by
    intro q
    induction q with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [← hcast p]
  exact Rat.cast_ne_zero.mpr (sum_inv_rat_ne_zero hp)

/-- Scaling every parameter by an integer `k` scales the rational reciprocal sum by `k⁻¹`. -/
theorem sum_inv_rat_map_mul (p : List ℤ) (k : ℤ) :
    ((p.map (k * ·)).map fun a : ℤ ↦ (a : ℚ)⁻¹).sum =
      (k : ℚ)⁻¹ * (p.map fun a : ℤ ↦ (a : ℚ)⁻¹).sum := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_mul, mul_inv, ih, mul_add]

/-- Scaling every parameter by an integer `k` scales the real reciprocal sum by `k⁻¹`. -/
theorem sum_inv_real_map_mul (p : List ℤ) (k : ℤ) :
    ((p.map (k * ·)).map fun a : ℤ ↦ (a : ℝ)⁻¹).sum =
      (k : ℝ)⁻¹ * (p.map fun a : ℤ ↦ (a : ℝ)⁻¹).sum := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_mul, mul_inv, ih, mul_add]

/-! ### 5. Concrete Odd Pretzel Examples -/

/- Concrete example `[13, -15, -17, 29, 71]`: odd pretzel with unique minimal sign `+1` and
positive reciprocal sum `1/13 - 1/15 - 1/17 + 1/29 + 1/71 > 0`. -/
example :
    IsOddPretzel [13, -15, -17, 29, 71] ∧
      HasUniqueMinAbsSign [13, -15, -17, 29, 71] ∧
      pretzelMinAbs [13, -15, -17, 29, 71] = 13 ∧
      pretzelMinAbsSign [13, -15, -17, 29, 71] = 1 ∧
      0 < (([13, -15, -17, 29, 71] : List ℤ).map fun a : ℤ ↦ (a : ℚ)⁻¹).sum := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num

/- Concrete example `[-3, 5, 7, 9, -11]`: odd pretzel with unique minimal sign `-1` and
positive reciprocal sum. -/
example :
    IsOddPretzel [-3, 5, 7, 9, -11] ∧
      HasUniqueMinAbsSign [-3, 5, 7, 9, -11] ∧
      pretzelMinAbs [-3, 5, 7, 9, -11] = 3 ∧
      pretzelMinAbsSign [-3, 5, 7, 9, -11] = -1 ∧
      0 < (([-3, 5, 7, 9, -11] : List ℤ).map fun a : ℤ ↦ (a : ℚ)⁻¹).sum := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num

/- Concrete example `[7, 3, 5, -3, -5]`: odd pretzel failing `HasUniqueMinAbsSign`, reducing
under `pretzelPairReduce` to `[7]` with `pretzelMinAbsSign = 1` and reciprocal sum `1 / 7`. -/
example :
    IsOddPretzel [7, 3, 5, -3, -5] ∧
      ¬ HasUniqueMinAbsSign [7, 3, 5, -3, -5] ∧
      pretzelPairReduce [7, 3, 5, -3, -5] = [7] ∧
      pretzelMinAbsSign [7, 3, 5, -3, -5] = 1 ∧
      (([7, 3, 5, -3, -5] : List ℤ).map fun a : ℤ ↦ (a : ℚ)⁻¹).sum = (7 : ℚ)⁻¹ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num

end PaperLib.KnotTheory
