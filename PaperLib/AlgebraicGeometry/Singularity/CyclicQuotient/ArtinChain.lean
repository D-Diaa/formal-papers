module

public import PaperLib.AlgebraicGeometry.Singularity.CyclicQuotient.ZeroContinuedFraction

import PaperLib.AlgebraicGeometry.Singularity.CyclicQuotient.RiemenschneiderDuality
import Mathlib.Data.Finset.Interval

/-!
# Christophersen–Stevens Sum Invariant, Artin Chain, and Bounded Enumeration

This module builds (under standard Lean axioms) on the zero continued fraction machinery in
`PaperLib.AlgebraicGeometry.Singularity.CyclicQuotient.ZeroContinuedFraction` to establish the
sum invariant, the extremal properties of the Artin / RDP chain, and computable finite enumeration
of zero continued fractions:

1. **Interior ones and the Christophersen–Stevens sum invariant**: the count `interiorOneCount k`
   of strictly interior `q`-sequence entries equal to `1`, the blowdown invariance identity
   `k.sum + interiorOneCount k = (blowdownAt k i).sum + interiorOneCount (blowdownAt k i) + 3`,
   existence of a `-1`-entry blowdown for length `≥ 3`, and the sum formula
   `k.sum + interiorOneCount k = 3 * k.length - 4`.
2. **The Artin chain and sharp extremality**: the Artin / RDP chain `artinChain m`
   (`[1, 2, ..., 2, 1]`), its membership in $K_m$, unique maximization of `interiorOneCount` at
   `m - 2`, unique minimization of `k.sum` at `2 * m - 2`, and the sharp entry upper bound
   `x ≤ 2 * k.length - 3` for all entries `x ∈ k` (`k ∈ K_m`, `m ≥ 2`).
3. **Bounded zero continued fractions, decidability, and finite enumeration**: the bounded family
   `IsBoundedZeroCF a k`, membership of `artinChain a.length` whenever all entries of `a` are
   `≥ 2` (`a.length ≥ 2`), linear-time decidability instances for `IsZeroContinuedFraction` and
   `IsBoundedZeroCF`, exact finite enumerations `boundedZeroCFFinset a` (unconditional for all
   lengths including `0` and `1`) and `zeroCFFinset m`, and finiteness of both families.

## Main definitions

- `PaperLib.CyclicQuotient.interiorOneCount`: count of strictly interior `q`-sequence entries equal
  to `1`.
- `PaperLib.CyclicQuotient.artinChain`: the Artin / RDP zero continued fraction `[1, 2, ..., 2, 1]`
  of length `m ≥ 2`.
- `PaperLib.CyclicQuotient.IsBoundedZeroCF`: bounded zero continued fractions `k ≤ a` relative to
  a bounding vector `a`.
- `PaperLib.CyclicQuotient.zeroCFCheckAux`, `PaperLib.CyclicQuotient.isZeroCFBool`,
  `PaperLib.CyclicQuotient.listLeBool`: linear-time boolean decision helpers for zero continued
  fractions and entrywise list comparison.
- `PaperLib.CyclicQuotient.posIntLists`, `PaperLib.CyclicQuotient.boundedZeroCFFinset`,
  `PaperLib.CyclicQuotient.zeroCFFinset`: computable finite integer boxes and exact enumerations of
  bounded and fixed-length zero continued fractions.

## Main results

- `PaperLib.CyclicQuotient.interiorOneCount_of_length_le_two`,
  `PaperLib.CyclicQuotient.interiorOneCount_le`,
  `PaperLib.CyclicQuotient.sum_add_interiorOneCount_blowdownAt`,
  `PaperLib.CyclicQuotient.exists_blowdown_of_isZeroContinuedFraction`,
  `PaperLib.CyclicQuotient.sum_add_interiorOneCount_eq`:
  interior-ones bounds, blowdown invariance, and the Christophersen–Stevens sum invariant.
- `PaperLib.CyclicQuotient.artinChain_of_lt_two`, `PaperLib.CyclicQuotient.artinChain_of_two_le`,
  `PaperLib.CyclicQuotient.artinChain_length`, `PaperLib.CyclicQuotient.zeroCFQSeq_artinChain`,
  `PaperLib.CyclicQuotient.isZeroContinuedFraction_artinChain`,
  `PaperLib.CyclicQuotient.interiorOneCount_artinChain`, `PaperLib.CyclicQuotient.artinChain_sum`,
  `PaperLib.CyclicQuotient.interiorOneCount_eq_iff_eq_artinChain`,
  `PaperLib.CyclicQuotient.two_mul_length_sub_two_le_sum`,
  `PaperLib.CyclicQuotient.sum_eq_artinChain_sum_iff`,
  `PaperLib.CyclicQuotient.le_two_mul_length_sub_three_of_mem_isZeroContinuedFraction`:
  properties of the Artin chain, sharp extremality for `interiorOneCount` and `k.sum`, and entry
  upper bounds.
- `PaperLib.CyclicQuotient.artinChain_le_of_two_le`,
  `PaperLib.CyclicQuotient.isBoundedZeroCF_artinChain_of_two_le`,
  `PaperLib.CyclicQuotient.isBoundedZeroCF_artinChain_hjExpand`:
  admissibility of the Artin chain under entries `≥ 2` and dual Hirzebruch–Jung bounds.
- `PaperLib.CyclicQuotient.isZeroCFBool_eq_true_iff`,
  `PaperLib.CyclicQuotient.instDecidableIsZeroContinuedFraction`,
  `PaperLib.CyclicQuotient.listLeBool_eq_true_iff`,
  `PaperLib.CyclicQuotient.instDecidableIsBoundedZeroCF`,
  `PaperLib.CyclicQuotient.mem_posIntLists_iff`,
  `PaperLib.CyclicQuotient.mem_boundedZeroCFFinset_iff`,
  `PaperLib.CyclicQuotient.finite_isBoundedZeroCF`,
  `PaperLib.CyclicQuotient.mem_zeroCFFinset_iff`,
  `PaperLib.CyclicQuotient.finite_isZeroContinuedFraction_length`:
  computable decidability, exact finite enumerations, and finiteness of bounded and fixed-length
  zero continued fractions.

## References

- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Amer. Math. Soc., Providence,
  RI, 2011, doi:10.1090/gsm/124.
- T. Oda, *Convex Bodies and Algebraic Geometry*, Springer-Verlag, Berlin, 1987,
  doi:10.1007/978-3-642-72547-0.
- M. Artin, *On Isolated Rational Singularities of Surfaces*, Amer. J. Math. (1966),
  doi:10.2307/2373050.
- O. Riemenschneider, *Deformationen von Quotientensingularitäten (nach zyklischen Gruppen)*,
  Math. Ann. (1974), doi:10.1007/bf01351850.
- J. A. Christophersen, *On the components and discriminant of the versal base space of cyclic
  quotient singularities*, in *Singularity Theory and its Applications, Part I*,
  Springer-Verlag, Berlin, 1991, doi:10.1007/bfb0086376.
- J. Stevens, *On the versal deformation of cyclic quotient singularities*, in *Singularity Theory
  and its Applications, Part I*, Springer-Verlag, Berlin, 1991, doi:10.1007/bfb0086390.

## Tags

continued fractions, zero continued fractions, Artin chain, cyclic quotient singularities
-/

public section

namespace PaperLib.CyclicQuotient

open TauCeti

private lemma getD_zero_eq_getElem {k : List ℤ} {i : ℕ} (hi : i < k.length) :
    k.getD i 0 = k[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Part 1: Interior Ones and the Christophersen–Stevens Sum Invariant -/

/-- Number of strictly interior indices `j ∈ {2, ..., k.length - 1}` where `zeroCFQSeq k j = 1`.
In the notation of Christophersen and Stevens (`e = k.length + 2`), this is
`#{2 < i < e - 1 | q_i = 1}`. -/
def interiorOneCount (k : List ℤ) : ℕ :=
  ((Finset.Icc 2 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1)).card

/-- Defining cardinality formula for `interiorOneCount`. -/
theorem interiorOneCount_def (k : List ℤ) :
    interiorOneCount k =
      ((Finset.Icc 2 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1)).card := by rfl

/-- Any list of length at most `2` has no strictly interior indices, so `interiorOneCount k = 0`.
-/
theorem interiorOneCount_of_length_le_two {k : List ℤ} (hlen : k.length ≤ 2) :
    interiorOneCount k = 0 := by
  rw [interiorOneCount_def]
  have hempty : Finset.Icc 2 (k.length - 1) = ∅ := Finset.Icc_eq_empty (by omega)
  simp [hempty]

/-- Upper bound on the number of interior ones: `interiorOneCount k ≤ k.length - 2`. -/
theorem interiorOneCount_le (k : List ℤ) : interiorOneCount k ≤ k.length - 2 := by
  rw [interiorOneCount_def]
  calc
    ((Finset.Icc 2 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1)).card
      ≤ (Finset.Icc 2 (k.length - 1)).card := Finset.card_filter_le _ _
    _ = k.length - 2 := by rw [Nat.card_Icc]; omega

/-- **Blowdown invariance of `k.sum + interiorOneCount k`**: blowing down a zero continued
fraction of length `≥ 3` at any index `i` with `k[i] = 1` decreases `k.sum + interiorOneCount k`
by exactly `3`. -/
theorem sum_add_interiorOneCount_blowdownAt {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 3 ≤ k.length) {i : ℕ} (hi : i < k.length) (hki : k[i] = 1) :
    k.sum + (interiorOneCount k : ℤ) =
      (blowdownAt k i).sum + (interiorOneCount (blowdownAt k i) : ℤ) + 3 := by
  obtain ⟨_, hlast, hpos⟩ := (isZeroContinuedFraction_iff_qSeq k).mp hk
  have hpen := zeroCFQSeq_penultimate_eq_one hk
  have hlen' := blowdownAt_length hi
  have hsum := blowdownAt_sum hi hki
  by_cases hi0 : i = 0
  · subst hi0
    have hq2 : zeroCFQSeq k 2 = 1 := by
      rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hi, hki]; simp
    have hcard : interiorOneCount k = interiorOneCount (blowdownAt k 0) + 1 := by
      rw [interiorOneCount_def, interiorOneCount_def, hlen']
      have hsub : (Finset.Icc 2 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1) =
          insert 2 ((Finset.Icc 3 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h2, hm⟩, hq⟩
          by_cases hj2 : j = 2
          · exact Or.inl hj2
          · exact Or.inr ⟨⟨by omega, hm⟩, hq⟩
        · rintro (rfl | ⟨⟨h3, hm⟩, hq⟩)
          · exact ⟨⟨le_rfl, by omega⟩, hq2⟩
          · exact ⟨⟨by omega, hm⟩, hq⟩
      have hnotmem : 2 ∉ (Finset.Icc 3 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1) := by
        simp
      rw [hsub, Finset.card_insert_of_notMem hnotmem]
      congr 1
      refine (Finset.card_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_).symm
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hq := zeroCFQSeq_blowdownAt hi hki (j := j) (by omega)
        rw [ite_eq_right (by omega : ¬ (j ≤ 0))] at hq
        rw [← hq, hj.2]
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb
        refine ⟨b - 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hq := zeroCFQSeq_blowdownAt hi hki (j := b - 1) (by omega)
        rw [ite_eq_right (by omega : ¬ (b - 1 ≤ 0)), show b - 1 + 1 = b by omega] at hq
        rw [hq, hb.2]
    have hlt1 : 0 + 1 < k.length := by omega
    simp only [lt_self_iff_false, ↓reduceIte, hlt1] at hsum
    omega
  · by_cases hilast : i + 1 < k.length
    · have hqi1_ne : zeroCFQSeq k (i + 1) ≠ 1 := by
        have hrec : zeroCFQSeq k (i + 2) = zeroCFQSeq k (i + 1) - zeroCFQSeq k i := by
          rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hi, hki, one_mul]
        have hqi : 0 < zeroCFQSeq k i := hpos i (by omega) (by omega)
        have hqi2 : 0 < zeroCFQSeq k (i + 2) := hpos (i + 2) (by omega) (by omega)
        omega
      have hcard : interiorOneCount k = interiorOneCount (blowdownAt k i) := by
        rw [interiorOneCount_def, interiorOneCount_def, hlen']
        refine (Finset.card_bij (fun j _ ↦ if j ≤ i then j else j + 1) ?_ ?_ ?_).symm
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          have hq := zeroCFQSeq_blowdownAt hi hki (j := j) (by omega)
          by_cases hji : j ≤ i
          · rw [ite_eq_left hji] at hq ⊢
            exact ⟨⟨hj.1.1, by omega⟩, hq.symm.trans hj.2⟩
          · rw [ite_eq_right hji] at hq ⊢
            exact ⟨⟨by omega, by omega⟩, hq.symm.trans hj.2⟩
        · intro a _ b _ hab
          split_ifs at hab <;> omega
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_Icc] at hb
          have hb_ne : b ≠ i + 1 := fun h ↦ hqi1_ne (h ▸ hb.2)
          by_cases hbi : b ≤ i
          · refine ⟨b, ?_, by simp [hbi]⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨hb.1.1, by omega⟩, ?_⟩
            rw [zeroCFQSeq_blowdownAt hi hki (by omega), ite_eq_left hbi, hb.2]
          · refine ⟨b - 1, ?_, by simp [show ¬ (b - 1 ≤ i) by omega]; omega⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [zeroCFQSeq_blowdownAt hi hki (by omega), ite_eq_right (by omega),
              show b - 1 + 1 = b by omega, hb.2]
      have h0 : 0 < i := by omega
      simp only [h0, ↓reduceIte, hilast] at hsum
      omega
    · have hi_eq : i = k.length - 1 := by omega
      have hq_prev : zeroCFQSeq k (k.length - 1) = 1 := by
        have hrec : zeroCFQSeq k (i + 2) = zeroCFQSeq k (i + 1) - zeroCFQSeq k i := by
          rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hi, hki, one_mul]
        rw [show i + 2 = k.length + 1 by omega, show i + 1 = k.length by omega,
          hlast, hpen, hi_eq] at hrec
        omega
      have hcard : interiorOneCount k = interiorOneCount (blowdownAt k i) + 1 := by
        rw [interiorOneCount_def, interiorOneCount_def, hlen']
        have hsub : (Finset.Icc 2 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1) =
            insert (k.length - 1)
              ((Finset.Icc 2 (k.length - 2)).filter (fun j ↦ zeroCFQSeq k j = 1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro ⟨⟨h2, hm⟩, hq⟩
            by_cases hjeq : j = k.length - 1
            · exact Or.inl hjeq
            · exact Or.inr ⟨⟨h2, by omega⟩, hq⟩
          · rintro (rfl | ⟨⟨h2, hm⟩, hq⟩)
            · exact ⟨⟨by omega, le_rfl⟩, hq_prev⟩
            · exact ⟨⟨h2, by omega⟩, hq⟩
        have hnotmem : k.length - 1 ∉
            (Finset.Icc 2 (k.length - 2)).filter (fun j ↦ zeroCFQSeq k j = 1) := by
          simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
          intro h; omega
        rw [hsub, Finset.card_insert_of_notMem hnotmem]
        congr 1
        refine Finset.card_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          refine ⟨⟨hj.1.1, by omega⟩, ?_⟩
          rw [zeroCFQSeq_blowdownAt hi hki (by omega), ite_eq_left (by omega), hj.2]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj
          refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hj.1.1, by omega⟩, ?_⟩
          have hq := zeroCFQSeq_blowdownAt hi hki (j := j) (by omega)
          rw [ite_eq_left (by omega)] at hq
          rw [← hq, hj.2]
      have h0 : 0 < i := by omega
      simp only [h0, ↓reduceIte, hilast] at hsum
      omega

/-- **Existence of a blowdown for `k ∈ K_m` (`m ≥ 3`)**: every zero continued fraction of length
at least `3` has an index `i < k.length` with `k[i] = 1`, and blowing down at `i` produces a
shorter zero continued fraction `k' = blowdownAt k i` with
`k.sum + interiorOneCount k = k'.sum + interiorOneCount k' + 3`. -/
theorem exists_blowdown_of_isZeroContinuedFraction {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 3 ≤ k.length) :
    ∃ (i : ℕ) (hi : i < k.length), k[i] = 1 ∧
      let k' := blowdownAt k i
      k'.length = k.length - 1 ∧ IsZeroContinuedFraction k' ∧
        k.sum + (interiorOneCount k : ℤ) = k'.sum + (interiorOneCount k' : ℤ) + 3 := by
  obtain ⟨i, hi, hki⟩ := exists_eq_one_of_isZeroContinuedFraction hk (by omega)
  exact ⟨i, hi, hki, blowdownAt_length hi,
    isZeroContinuedFraction_blowdownAt hk (by omega) hi hki,
    sum_add_interiorOneCount_blowdownAt hk hlen hi hki⟩

/-- **Christophersen–Stevens sum invariant**: for every zero continued fraction `k` of length
`m ≥ 2`, `k.sum + interiorOneCount k = 3 * m - 4`. -/
theorem sum_add_interiorOneCount_eq {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 2 ≤ k.length) :
    k.sum + (interiorOneCount k : ℤ) = 3 * (k.length : ℤ) - 4 := by
  generalize hm : k.length = m
  induction m using Nat.strongRecOn generalizing k with
  | ind m ih =>
    by_cases hm2 : m = 2
    · subst hm2
      have hk11 : k = [1, 1] := (isZeroContinuedFraction_length_two_iff hm).mp hk
      subst hk11
      rw [interiorOneCount_of_length_le_two (by simp)]
      simp
    · have hlen3 : 3 ≤ k.length := by omega
      obtain ⟨i, _, _, hlen', hk', hinv⟩ :=
        exists_blowdown_of_isZeroContinuedFraction hk hlen3
      have hih := ih (m - 1) (by omega) hk' (by omega) (by omega)
      rw [hinv, hih]
      have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      linarith

/-! ### Part 2: The Artin Chain and Sharp Extremality -/

/-- The **Artin (RDP) zero continued fraction chain** of length `m ≥ 2`:
`[1, 2, ..., 2, 1]` with `m - 2` interior entries equal to `2` (and `[]` for `m < 2`). -/
def artinChain (m : ℕ) : List ℤ :=
  if m < 2 then [] else 1 :: (List.replicate (m - 2) (2 : ℤ) ++ [1])

/-- Defining formula for `artinChain`. -/
theorem artinChain_def (m : ℕ) :
    artinChain m = if m < 2 then [] else 1 :: (List.replicate (m - 2) (2 : ℤ) ++ [1]) := by rfl

/-- For `m < 2`, `artinChain m = []`. -/
@[simp]
theorem artinChain_of_lt_two {m : ℕ} (hm : m < 2) : artinChain m = [] := by
  rw [artinChain_def, ite_eq_left hm]

/-- Explicit expansion of `artinChain m` for `m ≥ 2`. -/
theorem artinChain_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    artinChain m = 1 :: (List.replicate (m - 2) (2 : ℤ) ++ [1]) := by
  rw [artinChain_def, ite_eq_right (by omega)]

/-- For `m ≥ 2`, `artinChain m` has length `m`. -/
@[simp]
theorem artinChain_length {m : ℕ} (hm : 2 ≤ m) : (artinChain m).length = m := by
  rw [artinChain_of_two_le hm]
  simp; omega

private lemma getElem_artinChain {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) :
    (artinChain m)[i]'(by rw [artinChain_length hm]; exact hi) =
      if i = 0 ∨ i = m - 1 then 1 else 2 := by
  have hdef : artinChain m = 1 :: (List.replicate (m - 2) (2 : ℤ) ++ [1]) :=
    artinChain_of_two_le hm
  cases i with
  | zero => simp [hdef]
  | succ i' =>
    have h1 : (artinChain m)[i' + 1]'(by rw [artinChain_length hm]; exact hi) =
        (List.replicate (m - 2) (2 : ℤ) ++ [1])[i']'(by simp; omega) := by
      simp [hdef]
    rw [h1]
    by_cases hlt : i' < m - 2
    · rw [List.getElem_append_left (by simpa using hlt), List.getElem_replicate,
        ite_eq_right (by omega)]
    · have hi'eq : i' = m - 2 := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, hi'eq, Nat.sub_self, List.getElem_singleton,
        show m - 2 + 1 = m - 1 by omega, or_true, ↓reduceIte]

/-- Every interior `q`-sequence value of `artinChain m` (`1 ≤ i ≤ m`) equals `1`. -/
theorem zeroCFQSeq_artinChain {m : ℕ} (hm : 2 ≤ m) :
    ∀ {i : ℕ}, 1 ≤ i → i ≤ m → zeroCFQSeq (artinChain m) i = 1
  | 0, hi1, _ => by omega
  | 1, _, _ => by simp
  | 2, _, _ => by
    rw [zeroCFQSeq_add_two, getD_zero_eq_getElem (by rw [artinChain_length hm]; omega),
      getElem_artinChain hm (by omega)]
    simp
  | i + 3, _, him => by
    have ih1 := zeroCFQSeq_artinChain hm (i := i + 2) (by omega) (by omega)
    have ih0 := zeroCFQSeq_artinChain hm (i := i + 1) (by omega) (by omega)
    rw [zeroCFQSeq_add_two, getD_zero_eq_getElem (by rw [artinChain_length hm]; omega),
      getElem_artinChain hm (by omega), ite_eq_right (by omega), ih1, ih0]
    ring

/-- For every `m ≥ 2`, `artinChain m` is a zero continued fraction. -/
theorem isZeroContinuedFraction_artinChain {m : ℕ} (hm : 2 ≤ m) :
    IsZeroContinuedFraction (artinChain m) := by
  rw [isZeroContinuedFraction_iff_qSeq, artinChain_length hm]
  refine ⟨by omega, ?_, fun i hi1 him ↦ by rw [zeroCFQSeq_artinChain hm hi1 him]; omega⟩
  have hm1_idx : m + 1 = (m - 1) + 2 := by omega
  rw [hm1_idx, zeroCFQSeq_add_two,
    getD_zero_eq_getElem (by rw [artinChain_length hm]; omega),
    getElem_artinChain hm (by omega), ite_eq_left (Or.inr rfl),
    show m - 1 + 1 = m by omega,
    zeroCFQSeq_artinChain hm (by omega) le_rfl,
    zeroCFQSeq_artinChain hm (by omega) (by omega)]
  ring

/-- The Artin chain `artinChain m` (`m ≥ 2`) achieves the maximum `m - 2` interior ones. -/
@[simp]
theorem interiorOneCount_artinChain {m : ℕ} (hm : 2 ≤ m) :
    interiorOneCount (artinChain m) = m - 2 := by
  rw [interiorOneCount_def, artinChain_length hm]
  have hfilt : (Finset.Icc 2 (m - 1)).filter (fun j ↦ zeroCFQSeq (artinChain m) j = 1) =
      Finset.Icc 2 (m - 1) := by
    rw [Finset.filter_eq_self]
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact zeroCFQSeq_artinChain hm (by omega) (by omega)
  rw [hfilt, Nat.card_Icc]
  omega

/-- The sum of the entries of `artinChain m` (`m ≥ 2`) is `2 * m - 2`. -/
@[simp]
theorem artinChain_sum {m : ℕ} (hm : 2 ≤ m) : (artinChain m).sum = 2 * (m : ℤ) - 2 := by
  rw [artinChain_of_two_le hm]
  simp only [List.sum_cons, List.sum_append, List.sum_replicate, nsmul_eq_mul, List.sum_nil,
    add_zero]
  have hm_cast : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  linarith

/-- **Extremal characterization of the Artin chain via interior ones**: among zero continued
fractions of length `m ≥ 2`, `interiorOneCount k` attains its maximum `m - 2` if and only if
`k = artinChain m`. -/
theorem interiorOneCount_eq_iff_eq_artinChain {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 2 ≤ k.length) :
    interiorOneCount k = k.length - 2 ↔ k = artinChain k.length := by
  constructor
  · intro hcount
    have hcard_icc : (Finset.Icc 2 (k.length - 1)).card = k.length - 2 := by
      rw [Nat.card_Icc]; omega
    rw [interiorOneCount_def] at hcount
    have heq_set : (Finset.Icc 2 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1) =
        Finset.Icc 2 (k.length - 1) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hall1 : ∀ j : ℕ, 1 ≤ j → j ≤ k.length → zeroCFQSeq k j = 1 := by
      intro j hj1 hjm
      by_cases hj_one : j = 1
      · simp [hj_one]
      · by_cases hj_last : j = k.length
        · rw [hj_last]; exact zeroCFQSeq_penultimate_eq_one hk
        · have hj_mem : j ∈ (Finset.Icc 2 (k.length - 1)).filter (fun j ↦ zeroCFQSeq k j = 1) := by
            rw [heq_set, Finset.mem_Icc]; omega
          exact (Finset.mem_filter.mp hj_mem).2
    have hlast := zeroCFQSeq_last_eq_zero hk
    refine List.ext_getElem (by rw [artinChain_length hlen]) fun i hi _ ↦ ?_
    rw [getElem_artinChain hlen hi]
    have hrec : zeroCFQSeq k (i + 2) = k[i] * zeroCFQSeq k (i + 1) - zeroCFQSeq k i := by
      rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hi]
    rw [hall1 (i + 1) (by omega) (by omega), mul_one] at hrec
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left (Or.inl rfl)]
      rw [zeroCFQSeq_zero, hall1 2 (by omega) hlen] at hrec
      linarith
    · by_cases him : i = k.length - 1
      · rw [ite_eq_left (Or.inr him)]
        rw [show i + 2 = k.length + 1 by omega, hlast, hall1 i (by omega) (by omega)] at hrec
        linarith
      · rw [ite_eq_right (by omega)]
        rw [hall1 (i + 2) (by omega) (by omega), hall1 i (by omega) (by omega)] at hrec
        linarith
  · intro heq
    conv_lhs => rw [heq]
    exact interiorOneCount_artinChain hlen

/-- **Sharp lower bound on the entry sum**: every zero continued fraction `k` of length `m ≥ 2`
satisfies `2 * m - 2 ≤ k.sum`. -/
theorem two_mul_length_sub_two_le_sum {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 2 ≤ k.length) : 2 * (k.length : ℤ) - 2 ≤ k.sum := by
  have hsum := sum_add_interiorOneCount_eq hk hlen
  have hle : (interiorOneCount k : ℤ) ≤ (k.length : ℤ) - 2 := by
    have := interiorOneCount_le k; omega
  linarith

/-- **Extremal characterization of the Artin chain via minimum sum**: among zero continued
fractions of length `m ≥ 2`, `k.sum` attains its minimum `2 * m - 2` if and only if
`k = artinChain m`. -/
theorem sum_eq_artinChain_sum_iff {k : List ℤ} (hk : IsZeroContinuedFraction k)
    (hlen : 2 ≤ k.length) :
    k.sum = 2 * (k.length : ℤ) - 2 ↔ k = artinChain k.length := by
  have hsum := sum_add_interiorOneCount_eq hk hlen
  rw [← interiorOneCount_eq_iff_eq_artinChain hk hlen]
  omega

private lemma length_le_sum_of_one_le :
    ∀ l : List ℤ, (∀ y ∈ l, 1 ≤ y) → (l.length : ℤ) ≤ l.sum
  | [], _ => by simp
  | a :: rest, h => by
    have ha : 1 ≤ a := h a List.mem_cons_self
    have ih := length_le_sum_of_one_le rest fun y hy ↦ h y (List.mem_cons_of_mem a hy)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
    omega

private lemma mem_add_length_sub_one_le_sum :
    ∀ {l : List ℤ} {x : ℤ}, (∀ y ∈ l, 1 ≤ y) → x ∈ l → x + (l.length : ℤ) - 1 ≤ l.sum
  | [], _, _, hx => by simp at hx
  | a :: rest, x, h, hx => by
    have hrest : ∀ y ∈ rest, 1 ≤ y := fun y hy ↦ h y (List.mem_cons_of_mem a hy)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have := length_le_sum_of_one_le rest hrest
      omega
    · have ha : 1 ≤ a := h a List.mem_cons_self
      have ih := mem_add_length_sub_one_le_sum hrest hmem
      omega

/-- **Sharp entry upper bound for `K_m`**: every entry `x` of a zero continued fraction `k` of
length `m ≥ 2` satisfies `x ≤ 2 * m - 3`. -/
theorem le_two_mul_length_sub_three_of_mem_isZeroContinuedFraction {k : List ℤ}
    (hk : IsZeroContinuedFraction k) (hlen : 2 ≤ k.length) {x : ℤ} (hx : x ∈ k) :
    x ≤ 2 * (k.length : ℤ) - 3 := by
  have hsum := sum_add_interiorOneCount_eq hk hlen
  have hge1 : ∀ y ∈ k, 1 ≤ y := fun _ hy ↦ one_le_of_mem_isZeroContinuedFraction hk hlen hy
  have hbound := mem_add_length_sub_one_le_sum hge1 hx
  omega

private lemma list_forall₂_of_getElem {l₁ l₂ : List ℤ} (hlen : l₁.length = l₂.length)
    (h : ∀ (i : ℕ) (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(by omega)) :
    List.Forall₂ (· ≤ ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      refine List.Forall₂.cons (h 0 (by simp)) (ih (by simpa using hlen) fun i hi ↦ ?_)
      exact h (i + 1) (by simpa using hi)

/-- If `a` has length at least `2` and every entry of `a` is at least `2`, then
`artinChain a.length` is entrywise `≤ a` (so the Artin chain lies in the bounded family `K(Y)`). -/
theorem artinChain_le_of_two_le {a : List ℤ} (hlen : 2 ≤ a.length) (ha : ∀ x ∈ a, 2 ≤ x) :
    List.Forall₂ (· ≤ ·) (artinChain a.length) a := by
  refine list_forall₂_of_getElem (artinChain_length hlen) fun i hi ↦ ?_
  rw [artinChain_length hlen] at hi
  rw [getElem_artinChain hlen hi]
  have hai : 2 ≤ a[i] := ha a[i] (List.getElem_mem hi)
  split_ifs <;> omega

/-! ### Part 3: Bounded Zero Continued Fractions, Decidability, and Enumeration -/

/-- A **bounded zero continued fraction** relative to `a : List ℤ` (element of $K(Y)$): a zero
continued fraction `k` of the same length as `a` satisfying `kᵢ ≤ aᵢ` entrywise. -/
def IsBoundedZeroCF (a k : List ℤ) : Prop :=
  IsZeroContinuedFraction k ∧ k.length = a.length ∧ List.Forall₂ (· ≤ ·) k a

/-- Defining equivalence for `IsBoundedZeroCF`. -/
theorem isBoundedZeroCF_def (a k : List ℤ) :
    IsBoundedZeroCF a k ↔
      IsZeroContinuedFraction k ∧ k.length = a.length ∧ List.Forall₂ (· ≤ ·) k a := Iff.rfl

/-- For every list `a` of length at least `2` whose entries are all `≥ 2`, the Artin chain
`artinChain a.length` is a bounded zero continued fraction relative to `a`. -/
theorem isBoundedZeroCF_artinChain_of_two_le {a : List ℤ} (hlen : 2 ≤ a.length)
    (ha : ∀ x ∈ a, 2 ≤ x) : IsBoundedZeroCF a (artinChain a.length) :=
  ⟨isZeroContinuedFraction_artinChain hlen, artinChain_length hlen,
    artinChain_le_of_two_le hlen ha⟩

/-- For coprime `0 < q < n - 1`, the Artin chain `[1, 2, ..., 2, 1]` belongs to the bounded family
`K(Y_{(n,q)})` relative to the dual Hirzebruch–Jung expansion `hjExpand n (n - q)`. -/
theorem isBoundedZeroCF_artinChain_hjExpand {n q : ℕ} (hq : 0 < q) (hqn : q < n - 1)
    (hcop : Nat.Coprime n q) :
    IsBoundedZeroCF (hjExpand n (n - q)) (artinChain (hjExpand n (n - q)).length) :=
  isBoundedZeroCF_artinChain_of_two_le (two_le_length_hjExpand_dual hq hqn hcop) fun _ hx ↦
    two_le_of_mem_hjExpand (by omega) (by omega) ((Nat.coprime_self_sub_right (by omega)).mpr hcop)
      hx

/-- Linear-time recursive boolean checker for the `q`-sequence zero-continued-fraction conditions
from state `(a, b)` over a remaining suffix list. -/
@[expose]
def zeroCFCheckAux (a b : ℤ) : List ℤ → Bool
  | [] => b == 0
  | c :: rest => decide (0 < b) && zeroCFCheckAux b (c * b - a) rest

/-- Linear-time boolean decision procedure for `IsZeroContinuedFraction`. -/
@[expose]
def isZeroCFBool : List ℤ → Bool
  | [] => false
  | c :: rest => zeroCFCheckAux 0 1 (c :: rest)

/-- Defining formula for `zeroCFCheckAux` on the empty list. -/
@[simp, grind =]
theorem zeroCFCheckAux_nil (a b : ℤ) : zeroCFCheckAux a b [] = (b == 0) := by rfl

/-- Defining formula for `zeroCFCheckAux` on a cons list. -/
@[simp, grind =]
theorem zeroCFCheckAux_cons (a b c : ℤ) (rest : List ℤ) :
    zeroCFCheckAux a b (c :: rest) = (decide (0 < b) && zeroCFCheckAux b (c * b - a) rest) := by
  rfl

/-- `isZeroCFBool [] = false`. -/
@[simp, grind =]
theorem isZeroCFBool_nil : isZeroCFBool [] = false := by rfl

/-- `isZeroCFBool (c :: rest) = zeroCFCheckAux 0 1 (c :: rest)`. -/
@[simp, grind =]
theorem isZeroCFBool_cons (c : ℤ) (rest : List ℤ) :
    isZeroCFBool (c :: rest) = zeroCFCheckAux 0 1 (c :: rest) := by rfl

private lemma zeroCFCheckAux_drop_eq_true_iff (k : List ℤ) :
    ∀ (t : ℕ), t ≤ k.length →
      (zeroCFCheckAux (zeroCFQSeq k (k.length - t)) (zeroCFQSeq k (k.length - t + 1))
          (k.drop (k.length - t)) = true ↔
        zeroCFQSeq k (k.length + 1) = 0 ∧
          ∀ j : ℕ, k.length - t + 1 ≤ j → j ≤ k.length → 0 < zeroCFQSeq k j)
  | 0, _ => by
    simp only [Nat.sub_zero, List.drop_length, zeroCFCheckAux_nil, beq_iff_eq]
    exact ⟨fun h ↦ ⟨h, fun j hj1 hj2 ↦ by omega⟩, fun h ↦ h.1⟩
  | t + 1, ht => by
    set i := k.length - (t + 1)
    have hi_lt : i < k.length := by omega
    have hdrop : k.drop i = k[i] :: k.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    have hi1 : k.length - t = i + 1 := by omega
    have hrec : k[i] * zeroCFQSeq k (i + 1) - zeroCFQSeq k i = zeroCFQSeq k (i + 2) := by
      rw [zeroCFQSeq_add_two, getD_zero_eq_getElem hi_lt]
    rw [hdrop, zeroCFCheckAux_cons, Bool.and_eq_true, decide_eq_true_eq, hrec]
    have ih := zeroCFCheckAux_drop_eq_true_iff k t (by omega)
    rw [hi1] at ih
    rw [ih]
    constructor
    · rintro ⟨hq1, hlast, hrest⟩
      refine ⟨hlast, fun j hj1 hj2 ↦ ?_⟩
      by_cases hjeq : j = i + 1
      · rwa [hjeq]
      · exact hrest j (by omega) hj2
    · rintro ⟨hlast, hall⟩
      exact ⟨hall (i + 1) le_rfl (by omega), hlast, fun j hj1 hj2 ↦ hall j (by omega) hj2⟩

/-- `isZeroCFBool k = true` if and only if `IsZeroContinuedFraction k`. -/
theorem isZeroCFBool_eq_true_iff (k : List ℤ) :
    isZeroCFBool k = true ↔ IsZeroContinuedFraction k := by
  rw [isZeroContinuedFraction_iff_qSeq]
  cases k with
  | nil => simp
  | cons c rest =>
    rw [isZeroCFBool_cons]
    have h := zeroCFCheckAux_drop_eq_true_iff (c :: rest) (c :: rest).length le_rfl
    simp only [Nat.sub_self, zeroCFQSeq_zero, zero_add, zeroCFQSeq_one, List.drop_zero] at h
    rw [h]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simp, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Computable decidability of `IsZeroContinuedFraction k` via the linear-time integer recurrence
checker `isZeroCFBool`. -/
instance instDecidableIsZeroContinuedFraction (k : List ℤ) :
    Decidable (IsZeroContinuedFraction k) :=
  decidable_of_iff (isZeroCFBool k = true) (isZeroCFBool_eq_true_iff k)

/-- Linear-time boolean check for entrywise inequality `List.Forall₂ (· ≤ ·) k a`. -/
@[expose]
def listLeBool : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x ≤ y) && listLeBool xs ys
  | _, _ => false

/-- `listLeBool [] [] = true`. -/
@[simp, grind =]
theorem listLeBool_nil_nil : listLeBool [] [] = true := by rfl

/-- `listLeBool [] (y :: ys) = false`. -/
@[simp, grind =]
theorem listLeBool_nil_cons (y : ℤ) (ys : List ℤ) : listLeBool [] (y :: ys) = false := by rfl

/-- `listLeBool (x :: xs) [] = false`. -/
@[simp, grind =]
theorem listLeBool_cons_nil (x : ℤ) (xs : List ℤ) : listLeBool (x :: xs) [] = false := by rfl

/-- `listLeBool (x :: xs) (y :: ys) = (decide (x ≤ y) && listLeBool xs ys)`. -/
@[simp, grind =]
theorem listLeBool_cons_cons (x y : ℤ) (xs ys : List ℤ) :
    listLeBool (x :: xs) (y :: ys) = (decide (x ≤ y) && listLeBool xs ys) := by rfl

/-- `listLeBool k a = true` if and only if `List.Forall₂ (· ≤ ·) k a`. -/
theorem listLeBool_eq_true_iff :
    ∀ (k a : List ℤ), listLeBool k a = true ↔ List.Forall₂ (· ≤ ·) k a
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    simp [listLeBool_cons_cons, listLeBool_eq_true_iff xs ys]

/-- Computable decidability of `IsBoundedZeroCF a k`. -/
instance instDecidableIsBoundedZeroCF (a k : List ℤ) : Decidable (IsBoundedZeroCF a k) :=
  decidable_of_iff
    (IsZeroContinuedFraction k ∧ k.length = a.length ∧ listLeBool k a = true) <| by
    rw [isBoundedZeroCF_def, listLeBool_eq_true_iff]

/-- Computable list of all integer lists `k` of the same length as `a` with `1 ≤ kᵢ ≤ aᵢ`
entrywise. -/
@[expose]
def posIntLists : List ℤ → List (List ℤ)
  | [] => [[]]
  | b :: rest =>
    if 1 ≤ b then
      let tailLists := posIntLists rest
      (List.range b.toNat).flatMap fun n : ℕ ↦
        tailLists.map fun t ↦ ((n : ℤ) + 1) :: t
    else []

/-- The box of positive integer lists bounded by `[]` is `[[]]`. -/
@[simp, grind =]
theorem posIntLists_nil : posIntLists [] = [[]] := by rfl

/-- Recursive formula for `posIntLists` on a cons list `b :: rest`. -/
@[simp, grind =]
theorem posIntLists_cons (b : ℤ) (rest : List ℤ) :
    posIntLists (b :: rest) =
      if 1 ≤ b then
        let tailLists := posIntLists rest
        (List.range b.toNat).flatMap fun n : ℕ ↦
          tailLists.map fun t ↦ ((n : ℤ) + 1) :: t
      else [] := by rfl

/-- Membership characterization for `posIntLists`: `k ∈ posIntLists a` if and only if every entry
of `k` is at least `1` and `k` is entrywise `≤ a`. -/
theorem mem_posIntLists_iff :
    ∀ {a k : List ℤ}, k ∈ posIntLists a ↔ (∀ x ∈ k, 1 ≤ x) ∧ List.Forall₂ (· ≤ ·) k a
  | [], [] => by simp
  | [], _ :: _ => by simp
  | b :: rest, [] => by
    simp only [posIntLists_cons, List.forall₂_nil_left_iff, reduceCtorEq, and_false, iff_false]
    split_ifs <;> simp
  | b :: rest, c :: tail => by
    simp only [posIntLists_cons, List.mem_cons, forall_eq_or_imp, List.forall₂_cons]
    by_cases hb : 1 ≤ b
    · have hb_cast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
      rw [ite_eq_left hb, List.mem_flatMap]
      constructor
      · rintro ⟨n, hn, hmap⟩
        rw [List.mem_range] at hn
        rw [List.mem_map] at hmap
        rcases hmap with ⟨t, ht, heq⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        obtain ⟨ht1, htle⟩ := mem_posIntLists_iff.mp ht
        have : (n : ℤ) < b := by omega
        exact ⟨⟨by omega, ht1⟩, by omega, htle⟩
      · rintro ⟨⟨hc1, ht1⟩, hcb, htle⟩
        have hc_cast : ((c - 1).toNat : ℤ) = c - 1 := Int.toNat_of_nonneg (by omega)
        refine ⟨(c - 1).toNat, ?_, ?_⟩
        · rw [List.mem_range]; omega
        · rw [List.mem_map]
          refine ⟨tail, mem_posIntLists_iff.mpr ⟨ht1, htle⟩, ?_⟩
          congr 1; omega
    · rw [ite_eq_right hb]
      simp only [List.not_mem_nil, false_iff, not_and]
      rintro ⟨hc1, _⟩ hcb _
      omega

/-- Computable finite set of all bounded zero continued fractions `k` relative to `a` (handling all
lengths, including `[]` and singletons `[b]`). -/
@[expose]
def boundedZeroCFFinset (a : List ℤ) : Finset (List ℤ) :=
  match a with
  | [] => ∅
  | [b] => if 0 ≤ b then {[0]} else ∅
  | _ :: _ :: _ => ((posIntLists a).filter isZeroCFBool).toFinset

/-- Defining formula for `boundedZeroCFFinset`. -/
theorem boundedZeroCFFinset_def (a : List ℤ) :
    boundedZeroCFFinset a =
      match a with
      | [] => ∅
      | [b] => if 0 ≤ b then {[0]} else ∅
      | _ :: _ :: _ => ((posIntLists a).filter isZeroCFBool).toFinset := by rfl

/-- **Exact enumeration of `IsBoundedZeroCF`**: for every bounding list `a : List ℤ` of any length,
`k ∈ boundedZeroCFFinset a ↔ IsBoundedZeroCF a k`. -/
theorem mem_boundedZeroCFFinset_iff {a k : List ℤ} :
    k ∈ boundedZeroCFFinset a ↔ IsBoundedZeroCF a k := by
  cases a with
  | nil =>
    rw [boundedZeroCFFinset_def, isBoundedZeroCF_def]
    simp only [Finset.notMem_empty, List.length_nil, false_iff, not_and]
    intro hk hlen _
    have h1 : 1 ≤ k.length := ((isZeroContinuedFraction_iff_qSeq k).mp hk).1
    omega
  | cons b rest =>
    cases rest with
    | nil =>
      rw [boundedZeroCFFinset_def, isBoundedZeroCF_def]
      by_cases hb : 0 ≤ b
      · simp only [hb, ↓reduceIte, Finset.mem_singleton, List.length_singleton]
        constructor
        · rintro rfl
          exact ⟨(isZeroContinuedFraction_length_one_iff rfl).mpr rfl, rfl, by simp [hb]⟩
        · rintro ⟨hk, hlen, _⟩
          exact (isZeroContinuedFraction_length_one_iff hlen).mp hk
      · simp only [hb, ↓reduceIte, Finset.notMem_empty, List.length_singleton, false_iff, not_and]
        intro hk hlen hle
        have hk0 : k = [0] := (isZeroContinuedFraction_length_one_iff hlen).mp hk
        subst hk0
        simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hle
        exact hb hle
    | cons c tail =>
      rw [boundedZeroCFFinset_def]
      dsimp only
      rw [List.mem_toFinset, List.mem_filter, mem_posIntLists_iff,
        isZeroCFBool_eq_true_iff, isBoundedZeroCF_def]
      constructor
      · rintro ⟨⟨_, hle⟩, hk⟩
        exact ⟨hk, hle.length_eq, hle⟩
      · rintro ⟨hk, hkl, hle⟩
        have hlen2 : 2 ≤ k.length := by rw [hkl]; simp
        exact ⟨⟨fun _ hx ↦ one_le_of_mem_isZeroContinuedFraction hk hlen2 hx, hle⟩, hk⟩

/-- For every upper bound list `a : List ℤ`, the set of bounded zero continued fractions
`{k | IsBoundedZeroCF a k}` is finite. -/
theorem finite_isBoundedZeroCF (a : List ℤ) : {k : List ℤ | IsBoundedZeroCF a k}.Finite := by
  refine (boundedZeroCFFinset a).finite_toSet.subset ?_
  intro k hk
  exact mem_boundedZeroCFFinset_iff.mpr hk

/-- Computable finite set of all Christophersen–Stevens zero continued fractions of length `m`. -/
@[expose]
def zeroCFFinset (m : ℕ) : Finset (List ℤ) :=
  match m with
  | 0 => ∅
  | 1 => {[0]}
  | m' + 2 => boundedZeroCFFinset (List.replicate (m' + 2) (2 * ((m' + 2 : ℕ) : ℤ) - 3))

/-- Defining formula for `zeroCFFinset`. -/
theorem zeroCFFinset_def (m : ℕ) :
    zeroCFFinset m =
      match m with
      | 0 => ∅
      | 1 => {[0]}
      | m' + 2 => boundedZeroCFFinset (List.replicate (m' + 2) (2 * ((m' + 2 : ℕ) : ℤ) - 3)) := by
  rfl

/-- `zeroCFFinset 0 = ∅`. -/
@[simp]
theorem zeroCFFinset_zero : zeroCFFinset 0 = ∅ := by rfl

/-- `zeroCFFinset 1 = {[0]}`. -/
@[simp]
theorem zeroCFFinset_one : zeroCFFinset 1 = {[0]} := by rfl

/-- **Exact enumeration of `K_m`**: for every `m : ℕ`, `k ∈ zeroCFFinset m` if and only if
`IsZeroContinuedFraction k` and `k.length = m`. -/
theorem mem_zeroCFFinset_iff {m : ℕ} {k : List ℤ} :
    k ∈ zeroCFFinset m ↔ IsZeroContinuedFraction k ∧ k.length = m := by
  match m with
  | 0 =>
    simp only [zeroCFFinset_zero, Finset.notMem_empty, false_iff, not_and]
    intro hk hlen
    have h1 : 1 ≤ k.length := ((isZeroContinuedFraction_iff_qSeq k).mp hk).1
    omega
  | 1 =>
    simp only [zeroCFFinset_one, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨(isZeroContinuedFraction_length_one_iff rfl).mpr rfl, rfl⟩
    · rintro ⟨hk, hlen⟩
      exact (isZeroContinuedFraction_length_one_iff hlen).mp hk
  | m' + 2 =>
    rw [zeroCFFinset_def]
    dsimp only
    rw [mem_boundedZeroCFFinset_iff, isBoundedZeroCF_def, List.length_replicate]
    constructor
    · rintro ⟨hk, hlen, _⟩
      exact ⟨hk, hlen⟩
    · rintro ⟨hk, hlen⟩
      refine ⟨hk, hlen, ?_⟩
      refine list_forall₂_of_getElem (by simp [hlen]) fun i hi ↦ ?_
      rw [List.getElem_replicate]
      have hbound := le_two_mul_length_sub_three_of_mem_isZeroContinuedFraction hk
        (by omega) (List.getElem_mem hi)
      rwa [hlen] at hbound

/-- **Finiteness of `K_m`**: for every `m : ℕ`, there are only finitely many zero continued
fractions of length `m`. -/
theorem finite_isZeroContinuedFraction_length (m : ℕ) :
    {k : List ℤ | IsZeroContinuedFraction k ∧ k.length = m}.Finite := by
  refine (zeroCFFinset m).finite_toSet.subset ?_
  intro k hk
  exact mem_zeroCFFinset_iff.mpr hk

/-! ### Part 4: Concrete Witnesses -/

/-- Positive non-vacuity witness: `[3, 1, 2, 2]` is a zero continued fraction of length `4`. -/
private theorem isZeroContinuedFraction_witness : IsZeroContinuedFraction [3, 1, 2, 2] := by
  decide

/-- Concrete enumeration witness: the bounded zero continued fractions for `[3, 3, 2, 2]` are
precisely `[1, 2, 2, 1]`, `[3, 1, 2, 2]`, and `[1, 3, 1, 2]`. -/
private theorem boundedZeroCFFinset_witness :
    boundedZeroCFFinset [3, 3, 2, 2] = {[1, 2, 2, 1], [3, 1, 2, 2], [1, 3, 1, 2]} := by
  ext k
  rw [mem_boundedZeroCFFinset_iff, isBoundedZeroCF_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hlen, hle⟩
    rcases k with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hle
      obtain ⟨h0le, h1le, h2le, h3le⟩ := hle
      have h0ge : 1 ≤ k0 := one_le_of_mem_isZeroContinuedFraction hk (by simp) (by simp)
      have h1ge : 1 ≤ k1 := one_le_of_mem_isZeroContinuedFraction hk (by simp) (by simp)
      have h2ge : 1 ≤ k2 := one_le_of_mem_isZeroContinuedFraction hk (by simp) (by simp)
      have h3ge : 1 ≤ k3 := one_le_of_mem_isZeroContinuedFraction hk (by simp) (by simp)
      have hpen : zeroCFQSeq [k0, k1, k2, k3] 4 = 1 := zeroCFQSeq_penultimate_eq_one hk
      have hlast : zeroCFQSeq [k0, k1, k2, k3] 5 = 0 := zeroCFQSeq_last_eq_zero hk
      simp only [zeroCFQSeq_add_two, List.getD_cons_succ, List.getD_cons_zero,
        zero_add, zeroCFQSeq_one, zeroCFQSeq_zero] at hpen hlast
      have hk0 : k0 = 1 ∨ k0 = 2 ∨ k0 = 3 := by omega
      have hk1 : k1 = 1 ∨ k1 = 2 ∨ k1 = 3 := by omega
      have hk2 : k2 = 1 ∨ k2 = 2 := by omega
      have hk3 : k3 = 1 ∨ k3 = 2 := by omega
      rcases hk0 with rfl | rfl | rfl <;>
        rcases hk1 with rfl | rfl | rfl <;>
        rcases hk2 with rfl | rfl <;>
        rcases hk3 with rfl | rfl <;>
        first | omega | simp
    · simp at hlen
  · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, rfl, by simp⟩

/-- Concrete length-`1` enumeration witness: `boundedZeroCFFinset [0] = {[0]}`. -/
private theorem boundedZeroCFFinset_length_one_witness : boundedZeroCFFinset [0] = {[0]} := by
  rw [boundedZeroCFFinset_def]
  simp

/-- Concrete length-`2` enumeration witness: `zeroCFFinset 2 = {[1, 1]}`. -/
private theorem zeroCFFinset_two_witness : zeroCFFinset 2 = {[1, 1]} := by
  ext k
  rw [mem_zeroCFFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hlen⟩
    exact (isZeroContinuedFraction_length_two_iff hlen).mp hk
  · rintro rfl
    exact ⟨(isZeroContinuedFraction_length_two_iff rfl).mpr rfl, rfl⟩

end PaperLib.CyclicQuotient
