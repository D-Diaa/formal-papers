module

public import PaperLib.NumberTheory.MultipleZeta.Basic

import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Ohno--Wakabayashi Cyclic Sum Theorem for Multiple Zeta-Star Values

This module proves the Ohno--Wakabayashi cyclic sum theorem for multiple zeta star values (MZSVs)
together with its classical periodic block and Ohno--Zudilin evaluations:
* the finite-cutoff telescoping identity for unsigned multiple harmonic star sums via partial
  fractions and cyclic chain re-indexing, together with the $O((\log N)^r / N)$ error bound
  yielding
  $$\sum_{i=1}^r \sum_{j=0}^{k_i - 2} \zeta^\ast(k_i - j, k_{i+1}, \dots, k_{i+r-1}, j + 1)
    = |k|\,\zeta(|k| + 1)$$
  for all compositions $k = (k_1, \dots, k_r)$ of positive integers with $|k| > r$;
* the periodic block evaluation
  $\zeta^\ast((2, \{1\}^{m-1})^l, 1) = (m + 1)\,\zeta(l(m + 1) + 1)$ for $l, m \ge 1$;
* the depth-$1$-weight-jump sum theorem $\zeta^\ast(2, \{1\}^n) = (n + 1)\,\zeta(n + 2)$ for all
  $n \in \mathbb{N}$;
* the Ohno--Zudilin evaluations $\zeta^\ast(\{2\}^k, 1) = 2\,\zeta(2k + 1)$ and
  $\zeta^\ast(\{2\}^k) = 2(1 - 2^{1 - 2k})\,\zeta(2k)$ for $k \ge 1$.

## Main declarations

- `MultipleZeta.cyclicSum_multipleZetaStar_fin`: cyclic sum theorem for MZSVs indexed over
  `Fin r → ℕ`
- `MultipleZeta.cyclicSum_multipleZetaStar`, `MultipleZeta.cyclicSum_multipleZetaStar_of_exists`:
  cyclic sum theorem for MZSVs on `List ℕ` compositions with weight exceeding depth (equivalently,
  containing an entry $\ge 2$)
- `MultipleZeta.multipleZetaStar_replicate_two_ones_append_one`: periodic block evaluation
  $\zeta^\ast((2, \{1\}^{m-1})^l, 1) = (m + 1)\,\zeta(l(m + 1) + 1)$
- `MultipleZeta.multipleZetaStar_two_cons_replicate_one`: evaluation
  $\zeta^\ast(2, \{1\}^n) = (n + 1)\,\zeta(n + 2)$ for all $n \in \mathbb{N}$
- `MultipleZeta.multipleZetaStar_replicate_two_append_one`,
  `MultipleZeta.multipleZetaStar_replicate_two_eq_two_mul`: Ohno--Zudilin evaluations of
  $\zeta^\ast(\{2\}^k, 1)$ and $\zeta^\ast(\{2\}^k)$
-/

@[expose] public section

namespace MultipleZeta

section CyclicSumHelpers

open Filter Finset
open scoped Topology

private lemma sum_range_one_div_pow_mul_pow (a : ℕ) (ha : 1 ≤ a) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∑ j ∈ Finset.range (a - 1), 1 / (x ^ (a - j) * y ^ (j + 1)) =
      (1 / (x - y) - 1 / x) * (1 / y ^ a) - (1 / (x - y)) * (1 / x ^ a) := by
  have hxy_sub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  refine mul_left_cancel₀ hxy_sub ?_
  rw [Finset.mul_sum]
  let f : ℕ → ℝ := fun j ↦ 1 / (x ^ (a - j) * y ^ j)
  have hterm : ∀ j ∈ Finset.range (a - 1),
      (x - y) * (1 / (x ^ (a - j) * y ^ (j + 1))) = f (j + 1) - f j := by
    intro j hj
    have hj_lt : j < a - 1 := Finset.mem_range.mp hj
    have hpow : a - j = (a - (j + 1)) + 1 := by omega
    dsimp only [f]
    rw [hpow, pow_succ x (a - (j + 1)), pow_succ y j]
    field_simp [hx, hy]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub f (a - 1)]
  dsimp only [f]
  have ha1 : a - (a - 1) = 1 := by omega
  have hy_pow : y ^ (a - 1) * y = y ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [ha1, pow_one, tsub_zero, pow_zero, mul_one]
  field_simp [hx, hy, hxy_sub]
  rw [← hy_pow]
  ring

private lemma sum_Icc_shift_sub (a b c : ℕ) (hca : c + 1 ≤ a) :
    (∑ m ∈ Finset.Icc a b, 1 / ((m : ℝ) - (c : ℝ))) =
      ∑ u ∈ Finset.Icc (a - c) (b - c), 1 / (u : ℝ) := by
  refine Finset.sum_bij (fun m _ ↦ m - c) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
  · intro u hu; rw [Finset.mem_Icc] at hu
    exact ⟨u + c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm; rw [Finset.mem_Icc] at hm; rw [← Nat.cast_sub (by omega : c ≤ m)]

private lemma sum_Icc_const_sub_left (b c : ℕ) (hbc : b + 1 ≤ c) :
    (∑ m' ∈ Finset.Icc 1 b, 1 / ((c : ℝ) - (m' : ℝ))) =
      ∑ u ∈ Finset.Icc (c - b) (c - 1), 1 / (u : ℝ) := by
  refine Finset.sum_bij (fun m' _ ↦ c - m') ?_ ?_ ?_ ?_
  · intro m' hm'; rw [Finset.mem_Icc] at hm' ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
  · intro u hu; rw [Finset.mem_Icc] at hu
    exact ⟨c - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m' hm'; rw [Finset.mem_Icc] at hm'; rw [← Nat.cast_sub (by omega : m' ≤ c)]

private lemma sum_Icc_split (f : ℕ → ℝ) (a b c : ℕ) (hab : a ≤ b + 1) (hbc : b ≤ c) :
    (∑ u ∈ Finset.Icc a b, f u) + ∑ u ∈ Finset.Icc (b + 1) c, f u =
      ∑ u ∈ Finset.Icc a c, f u := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_Ico_consecutive f hab (Nat.add_le_add_right hbc 1)

private lemma sum_Icc_sub_sum_Icc_eq {N A B : ℕ} (hB1 : 1 ≤ B) (hBA : B ≤ A) (hAN : A ≤ N) :
    (∑ m ∈ Finset.Icc (max A (B + 1)) N, (1 / ((m : ℝ) - (B : ℝ)) - 1 / (m : ℝ))) -
      (∑ m' ∈ Finset.Icc 1 (min B (A - 1)), 1 / ((A : ℝ) - (m' : ℝ))) =
    (if A = B then 1 / (B : ℝ) else 0) - ∑ u ∈ Finset.Icc (N - B + 1) N, 1 / (u : ℝ) := by
  let f : ℕ → ℝ := fun u ↦ 1 / (u : ℝ)
  rcases eq_or_lt_of_le hBA with rfl | hlt
  · have hmax : max B (B + 1) = B + 1 := max_eq_right (Nat.le_succ B)
    have hmin : min B (B - 1) = B - 1 := min_eq_right (Nat.sub_le B 1)
    rw [hmax, hmin, Finset.sum_sub_distrib, sum_Icc_shift_sub (B + 1) N B le_rfl,
      Nat.add_sub_cancel_left, sum_Icc_const_sub_left (B - 1) B (by omega),
      Nat.sub_sub_self hB1]
    simp only [↓reduceIte]
    have hs1 : (∑ u ∈ Finset.Icc 1 (B - 1), f u) + f B = ∑ u ∈ Finset.Icc 1 B, f u := by
      have hsp := sum_Icc_split f 1 (B - 1) B (by omega) (Nat.sub_le B 1)
      rwa [Nat.sub_add_cancel hB1, Finset.Icc_self, Finset.sum_singleton] at hsp
    have hs2 := sum_Icc_split f 1 B N (by omega) hAN
    have hs3 := sum_Icc_split f 1 (N - B) N (by omega) (Nat.sub_le N B)
    dsimp only [f] at hs1 hs2 hs3
    linarith
  · have hmax : max A (B + 1) = A := max_eq_left hlt
    have hmin : min B (A - 1) = B := min_eq_left (by omega)
    rw [hmax, hmin, Finset.sum_sub_distrib, sum_Icc_shift_sub A N B hlt,
      sum_Icc_const_sub_left B A hlt]
    simp only [hlt.ne', ↓reduceIte]
    have hs1 : (∑ u ∈ Finset.Icc (A - B) (A - 1), f u) + ∑ u ∈ Finset.Icc A N, f u =
        ∑ u ∈ Finset.Icc (A - B) N, f u := by
      have hsp := sum_Icc_split f (A - B) (A - 1) N (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ A)] at hsp
    have hs2 := sum_Icc_split f (A - B) (N - B) N (by omega) (Nat.sub_le N B)
    dsimp only [f] at hs1 hs2
    linarith

private def cyclicLast (r : ℕ) (hr : 1 ≤ r) : Fin r :=
  ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩

private lemma cyclicLast_add_one {r : ℕ} [NeZero r] (hr : 1 ≤ r) :
    cyclicLast r hr + 1 = 0 := by
  apply Fin.ext
  change ((r - 1) + (1 : Fin r).1) % r = 0
  rw [Fin.val_one', Nat.add_mod_mod, Nat.sub_add_cancel hr, Nat.mod_self]

private lemma cyclicLast_eq_neg_one {r : ℕ} [NeZero r] (hr : 1 ≤ r) :
    cyclicLast r hr = -1 :=
  eq_neg_of_add_eq_zero_left (cyclicLast_add_one hr)

private lemma le_cyclicLast {r : ℕ} (hr : 1 ≤ r) (t : Fin r) : t ≤ cyclicLast r hr := by
  change t.1 ≤ r - 1
  omega

private lemma mod_eq_fin_add_one_add {r : ℕ} [NeZero r] (hr : 1 ≤ r) (i t : Fin r) :
    (⟨(i.1 + t.1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = i + 1 + t := by
  apply Fin.ext
  change (i.1 + t.1 + 1) % r = ((i.1 + (1 : Fin r).1) % r + t.1) % r
  rw [Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  omega

private def rotatedList {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ) (i : Fin r) (j : ℕ) : List ℕ :=
  (k i - j) :: List.ofFn (fun t : Fin (r - 1) ↦
    k ⟨(i.1 + t.1 + 1) % r, Nat.mod_lt _ hr⟩) ++ [j + 1]

private lemma length_rotatedList {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ) (i : Fin r) (j : ℕ) :
    (rotatedList hr k i j).length = r + 1 := by
  simp only [rotatedList, List.cons_append, List.length_cons, List.length_append,
    List.length_ofFn, List.length_nil]
  omega

private lemma getElem_rotatedList_zero {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ) (i : Fin r) (j : ℕ) :
    (rotatedList hr k i j)[0]'(by rw [length_rotatedList]; omega) = k i - j :=
  rfl

private lemma getElem_rotatedList_succ {r : ℕ} [NeZero r] (hr : 1 ≤ r) (k : Fin r → ℕ) (i : Fin r)
    (j : ℕ) (t : Fin r) :
    (rotatedList hr k i j)[t.1 + 1]'(by rw [length_rotatedList]; omega) =
      if t = cyclicLast r hr then j + 1 else k (i + 1 + t) := by
  simp only [rotatedList, List.cons_append, List.getElem_cons_succ]
  split_ifs with ht
  · have hidx : t.1 = r - 1 := congrArg Fin.val ht
    have hlen : (List.ofFn (fun u : Fin (r - 1) ↦
        k ⟨(i.1 + u.1 + 1) % r, Nat.mod_lt _ hr⟩)).length ≤ t.1 := by
      simp only [List.length_ofFn, hidx, le_rfl]
    rw [List.getElem_append_right hlen]
    simp only [List.length_ofFn, hidx, Nat.sub_self, List.getElem_singleton]
  · have hlt : t.1 < r - 1 := by
      have hne : t.1 ≠ r - 1 := fun h ↦ ht (Fin.ext h)
      omega
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt),
      List.getElem_ofFn, mod_eq_fin_add_one_add hr i ⟨t.1, by omega⟩]

private lemma antitone_fin_cons {α : Type*} [Preorder α] {r : ℕ} {head : α} {tail : Fin r → α}
    (hhead : ∀ i : Fin r, tail i ≤ head) (htail : Antitone tail) :
    Antitone (Fin.cons head tail) := by
  intro i₁ i₂
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
    refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact le_rfl
  · simp only [Fin.cons_zero, Fin.cons_succ]
    exact hhead i₂'
  · exact (not_le_of_gt (Fin.succ_pos i₁') hi).elim
  · simp only [Fin.cons_succ]
    exact htail (Fin.succ_le_succ_iff.mp hi)

private def antitoneSuccCyclicEquiv {r : ℕ} [NeZero r] {α : Type*} [Preorder α] (start : Fin r) :
    {x : Fin (r + 1) → α // Antitone x} ≃
      {p : α × (Fin r → α) //
        Antitone (fun t : Fin r ↦ p.2 (start + t)) ∧ p.2 start ≤ p.1} where
  toFun x :=
    ⟨(x.1 0, fun s ↦ x.1 (s - start).succ),
      ⟨fun _ _ h ↦ x.2 (Fin.succ_le_succ_iff.mpr (by
          simpa only [add_sub_cancel_left] using h)),
        by dsimp only; rw [sub_self]; exact x.2 (Fin.zero_le (Fin.succ 0))⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 (fun t : Fin r ↦ p.1.2 (start + t)),
      antitone_fin_cons
        (fun t ↦ (p.2.1 (Fin.zero_le t)).trans (by simpa only [add_zero] using p.2.2))
        p.2.1⟩
  left_inv x := by
    refine Subtype.ext (funext fun i ↦ ?_)
    refine Fin.cases rfl (fun t ↦ ?_) i
    simp only [Fin.cons_succ, add_sub_cancel_left]
  right_inv p := by
    refine Subtype.ext (Prod.ext rfl (funext fun s ↦ ?_))
    simp only [Fin.cons_succ, add_sub_cancel]

private lemma eq_cyclicLast_of_add_one_add {r : ℕ} [NeZero r] (hr : 1 ≤ r) {i t : Fin r}
    (h : i + 1 + t = i) : t = cyclicLast r hr := by
  calc
    t = (i + 1 + t) - (i + 1) := (add_sub_cancel_left (i + 1) t).symm
    _ = i - (i + 1) := by rw [h]
    _ = cyclicLast r hr := by
      calc
        i - (i + 1) = (i + (1 + cyclicLast r hr)) - (i + 1) := by
          rw [add_comm 1 (cyclicLast r hr), cyclicLast_add_one hr, add_zero]
        _ = cyclicLast r hr := by rw [← add_assoc, add_sub_cancel_left]

private lemma unsignedHarmonicStar_rotatedList_split {N r : ℕ} [NeZero r] (hr : 1 ≤ r)
    (k : Fin r → ℕ) (hk : ∀ i : Fin r, 1 ≤ k i) (i : Fin r) (j : ℕ) (hj : j < k i - 1) :
    unsignedHarmonicStar N (rotatedList hr k i j) =
      (∑ c ∈ Finset.Icc 1 N, 1 / (c : ℝ) ^ ((∑ s : Fin r, k s) + 1)) +
        ∑ p : {p : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
            Antitone (fun t : Fin r ↦ p.2 (i + 1 + t)) ∧ p.2 (i + 1) ≤ p.1 ∧ p.2 i < p.1},
          (1 / ((p.1.1 : ℕ) : ℝ) ^ (k i - j) *
              (1 / ((p.1.2 i : ℕ) : ℝ) ^ (j + 1))) *
            ∏ s ∈ Finset.univ.erase i, 1 / ((p.1.2 s : ℕ) : ℝ) ^ (k s) := by
  rw [← unsignedHarmonicStarIcc_one_left, unsignedHarmonicStarIcc_def]
  have hlen := length_rotatedList hr k i j
  let eL : {m : Fin (rotatedList hr k i j).length → Finset.Icc 1 N // Antitone m} ≃
      {x : Fin (r + 1) → Finset.Icc 1 N // Antitone x} :=
    { toFun := fun m ↦ ⟨fun a ↦ m.1 (a.cast hlen.symm), fun _ _ ha ↦ m.2 ha⟩
      invFun := fun x ↦ ⟨fun a ↦ x.1 (a.cast hlen), fun _ _ ha ↦ x.2 ha⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e := eL.trans (antitoneSuccCyclicEquiv (i + 1))
  rw [← e.symm.sum_comp]
  have hprod : ∀ p : {p : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
        Antitone (fun t : Fin r ↦ p.2 (i + 1 + t)) ∧ p.2 (i + 1) ≤ p.1},
      (∏ a : Fin (rotatedList hr k i j).length,
          1 / ((((e.symm p).1 a : ℕ) : ℝ) ^ (rotatedList hr k i j)[a])) =
        (1 / ((p.1.1 : ℕ) : ℝ) ^ (k i - j) * (1 / ((p.1.2 i : ℕ) : ℝ) ^ (j + 1))) *
          ∏ s ∈ Finset.univ.erase i, 1 / ((p.1.2 s : ℕ) : ℝ) ^ (k s) := by
    intro p
    rw [← (finCongr hlen).symm.prod_comp, Fin.prod_univ_succ]
    have h0 : (1 / ((((e.symm p).1 ((finCongr hlen).symm 0) : ℕ) : ℝ) ^
          (rotatedList hr k i j)[((finCongr hlen).symm 0 : Fin (rotatedList hr k i j).length)])) =
        1 / ((p.1.1 : ℕ) : ℝ) ^ (k i - j) := by
      simp [e, eL, antitoneSuccCyclicEquiv, getElem_rotatedList_zero hr k i j]
    rw [h0]
    have htail :
        (∏ t : Fin r, 1 / ((((e.symm p).1 ((finCongr hlen).symm t.succ) : ℕ) : ℝ) ^
            (rotatedList hr k i j)[((finCongr hlen).symm t.succ :
              Fin (rotatedList hr k i j).length)])) =
          (1 / ((p.1.2 i : ℕ) : ℝ) ^ (j + 1)) *
            ∏ s ∈ Finset.univ.erase i, 1 / ((p.1.2 s : ℕ) : ℝ) ^ (k s) := by
      have hterm : ∀ t : Fin r,
          (1 / ((((e.symm p).1 ((finCongr hlen).symm t.succ) : ℕ) : ℝ) ^
            (rotatedList hr k i j)[((finCongr hlen).symm t.succ :
              Fin (rotatedList hr k i j).length)])) =
            if t = cyclicLast r hr then 1 / ((p.1.2 i : ℕ) : ℝ) ^ (j + 1)
            else 1 / ((p.1.2 (i + 1 + t) : ℕ) : ℝ) ^ (k (i + 1 + t)) := by
        intro t
        have hval : ((e.symm p).1 ((finCongr hlen).symm t.succ)) = p.1.2 (i + 1 + t) := by
          simp [e, eL, antitoneSuccCyclicEquiv]
        have hget := getElem_rotatedList_succ hr k i j t
        change 1 / ((((e.symm p).1 ((finCongr hlen).symm t.succ) : ℕ) : ℝ) ^
            (rotatedList hr k i j)[t.1 + 1]'(by rw [hlen]; omega)) = _
        rw [hval, hget]
        split_ifs with ht
        · rw [ht, add_assoc, add_comm 1 (cyclicLast r hr), cyclicLast_add_one hr, add_zero]
        · rfl
      rw [Finset.prod_congr rfl (fun t _ ↦ hterm t),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (cyclicLast r hr))]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_bij (fun t _ ↦ i + 1 + t) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_erase] at ht ⊢
        exact ⟨fun heq ↦ ht.1 (eq_cyclicLast_of_add_one_add hr heq), Finset.mem_univ _⟩
      · intro _ _ _ _ heq; exact add_left_cancel heq
      · intro s hs
        rw [Finset.mem_erase] at hs
        refine ⟨s - (i + 1), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, add_sub_cancel _ _⟩
        intro hlast
        apply hs.1
        calc
          s = (i + 1) + (s - (i + 1)) := (add_sub_cancel _ _).symm
          _ = i + (1 + cyclicLast r hr) := by rw [hlast, add_assoc]
          _ = i := by rw [add_comm 1 (cyclicLast r hr), cyclicLast_add_one hr, add_zero]
      · intro t ht
        have hne : t ≠ cyclicLast r hr := (Finset.mem_erase.mp ht).1
        simp only [hne, ↓reduceIte]
    rw [htail]
    ring
  rw [Finset.sum_congr rfl (fun p _ ↦ hprod p)]
  let splitEquiv :
      Finset.Icc 1 N ⊕
        {p : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
          Antitone (fun t : Fin r ↦ p.2 (i + 1 + t)) ∧ p.2 (i + 1) ≤ p.1 ∧ p.2 i < p.1} ≃
      {p : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
        Antitone (fun t : Fin r ↦ p.2 (i + 1 + t)) ∧ p.2 (i + 1) ≤ p.1} :=
    { toFun := fun x ↦ match x with
        | Sum.inl c => ⟨(c, fun _ ↦ c), ⟨antitone_const, le_rfl⟩⟩
        | Sum.inr p => ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩
      invFun := fun p ↦
        if h : p.1.2 i < p.1.1 then Sum.inr ⟨p.1, ⟨p.2.1, p.2.2, h⟩⟩ else Sum.inl p.1.1
      left_inv := fun x ↦ by
        rcases x with c | p
        · simp
        · simp [p.2.2.2]
      right_inv := fun p ↦ by
        by_cases h : p.1.2 i < p.1.1
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hbot : p.1.2 i ≤ p.1.2 (i + 1) := by
            have hle := p.2.1 (le_cyclicLast hr (0 : Fin r))
            simpa only [add_zero, add_assoc, add_comm 1 (cyclicLast r hr),
              cyclicLast_add_one hr] using hle
          have heq_i : p.1.2 i = p.1.1 := le_antisymm (hbot.trans p.2.2) (not_lt.mp h)
          refine Subtype.ext (Prod.ext rfl (funext fun s ↦ ?_))
          dsimp only
          have hs1 : p.1.1 ≤ p.1.2 s := by
            have := p.2.1 (le_cyclicLast hr (s - (i + 1)))
            simpa only [add_sub_cancel, add_assoc, add_comm 1 (cyclicLast r hr),
              cyclicLast_add_one hr, add_zero, heq_i] using this
          have hs2 : p.1.2 s ≤ p.1.2 (i + 1) := by
            have := p.2.1 (Fin.zero_le (s - (i + 1)))
            simpa only [add_zero, add_sub_cancel] using this
          exact (le_antisymm (hs2.trans p.2.2) hs1).symm }
  rw [← splitEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [← Finset.sum_attach (Finset.Icc 1 N)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [splitEquiv, Equiv.coe_fn_mk]
  have h1 : 1 / ((c : ℕ) : ℝ) ^ (k i - j) * (1 / ((c : ℕ) : ℝ) ^ (j + 1)) =
      (1 / ((c : ℕ) : ℝ)) * (1 / ((c : ℕ) : ℝ) ^ (k i)) := by
    have hki := hk i
    have hexp : (k i - j) + (j + 1) = 1 + k i := by omega
    rw [one_div_mul_one_div, ← pow_add, hexp, pow_add, pow_one, one_div_mul_one_div]
  rw [h1, mul_assoc, Finset.mul_prod_erase Finset.univ
    (fun s : Fin r ↦ 1 / ((c : ℕ) : ℝ) ^ (k s)) (Finset.mem_univ i)]
  have hprod_all : (∏ s : Fin r, 1 / ((c : ℕ) : ℝ) ^ (k s)) =
      1 / ((c : ℕ) : ℝ) ^ (∑ s : Fin r, k s) := by
    simp only [one_div, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_all, one_div_mul_one_div, pow_succ' ((c : ℕ) : ℝ) (∑ s : Fin r, k s)]

private lemma fin_pred_le_pred {r : ℕ} [NeZero r] {a b : Fin r} (ha : a ≠ 0) (hab : a ≤ b) :
    a - 1 ≤ b - 1 := by
  change (a - 1).1 ≤ (b - 1).1
  have ha1 : 0 < a.1 := Nat.pos_of_ne_zero fun h ↦ ha (Fin.ext h)
  have h1r : 1 < r := by have := a.2; omega
  have hle : a.1 ≤ b.1 := hab
  have hsub : ∀ x : Fin r, 0 < x.1 → (x - 1).1 = x.1 - 1 := fun x hx ↦ by
    rw [Fin.sub_def, Fin.val_one', Nat.mod_eq_of_lt h1r]
    change (r - 1 + x.1) % r = x.1 - 1
    have hsplit : r - 1 + x.1 = r + (x.1 - 1) := by omega
    rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub a ha1, hsub b (by omega)]
  omega

private lemma fin_succ_le_succ_of_lt {r : ℕ} [NeZero r] (hr : 1 ≤ r) {a b : Fin r}
    (hb : b ≠ cyclicLast r hr) (hab : a ≤ b) :
    a + 1 ≤ b + 1 := by
  change (a + 1).1 ≤ (b + 1).1
  have hb' : b.1 < r - 1 := by
    have hne : b.1 ≠ r - 1 := fun h ↦ hb (Fin.ext h)
    have := b.2; omega
  have h1r : 1 < r := by omega
  have hle : a.1 ≤ b.1 := hab
  have hadd : ∀ x : Fin r, x.1 < r - 1 → (x + 1).1 = x.1 + 1 := fun x hx ↦ by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1r, Nat.mod_eq_of_lt (by omega)]
  rw [hadd a (by omega), hadd b hb']
  omega

private def offDiagShiftEquiv {N r : ℕ} [NeZero r] (hr : 1 ≤ r) (i : Fin r) :
    {p : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
      Antitone (fun t : Fin r ↦ p.2 (i + 1 + t)) ∧ p.2 (i + 1) ≤ p.1 ∧ p.2 i < p.1} ≃
    {q : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
      Antitone (fun t : Fin r ↦ q.2 (i + t)) ∧ q.1 ≤ q.2 (i - 1) ∧ q.1 < q.2 i} where
  toFun p :=
    ⟨(p.1.2 i, Function.update p.1.2 i p.1.1), by
      refine ⟨?_, ?_, by dsimp only; rw [Function.update_self]; exact p.2.2.2⟩
      · intro t₁ t₂ ht
        dsimp only
        by_cases ht1 : t₁ = 0
        · subst ht1; rw [add_zero, Function.update_self]
          by_cases ht2 : t₂ = 0
          · subst ht2; rw [add_zero, Function.update_self]
          · have hne : i + t₂ ≠ i := fun h ↦
              ht2 (add_left_cancel (by simpa only [add_zero] using h))
            rw [Function.update_of_ne hne, show i + t₂ = i + 1 + (t₂ - 1) by
              rw [add_assoc, add_sub_cancel]]
            have hstep : p.1.2 (i + 1 + (t₂ - 1)) ≤ p.1.2 (i + 1) := by
              simpa only [add_zero] using p.2.1 (Fin.zero_le (t₂ - 1))
            exact hstep.trans p.2.2.1
        · have ht2 : t₂ ≠ 0 := fun h ↦ ht1 (le_antisymm (h ▸ ht) (Fin.zero_le _))
          have hne1 : i + t₁ ≠ i := fun h ↦
            ht1 (add_left_cancel (by simpa only [add_zero] using h))
          have hne2 : i + t₂ ≠ i := fun h ↦
            ht2 (add_left_cancel (by simpa only [add_zero] using h))
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
            show i + t₁ = i + 1 + (t₁ - 1) by rw [add_assoc, add_sub_cancel],
            show i + t₂ = i + 1 + (t₂ - 1) by rw [add_assoc, add_sub_cancel]]
          exact p.2.1 (fin_pred_le_pred ht1 ht)
      · dsimp only
        by_cases h1 : i - 1 = i
        · rw [h1, Function.update_self]; exact p.2.2.2.le
        · rw [Function.update_of_ne h1]
          have hle := p.2.1 (le_cyclicLast hr (cyclicLast r hr - 1))
          have heq1 : i + 1 + cyclicLast r hr = i := by
            rw [add_assoc, add_comm 1 (cyclicLast r hr), cyclicLast_add_one hr, add_zero]
          have heq2 : i + 1 + (cyclicLast r hr - 1) = i - 1 := by
            rw [add_assoc, add_sub_cancel, cyclicLast_eq_neg_one hr, ← sub_eq_add_neg]
          dsimp only at hle
          rwa [heq1, heq2] at hle⟩
  invFun q :=
    ⟨(q.1.2 i, Function.update q.1.2 i q.1.1), by
      refine ⟨?_, ?_, by dsimp only; rw [Function.update_self]; exact q.2.2.2⟩
      · intro t₁ t₂ ht
        dsimp only
        by_cases ht2 : t₂ = cyclicLast r hr
        · subst ht2
          have heq : i + 1 + cyclicLast r hr = i := by
            rw [add_assoc, add_comm 1 (cyclicLast r hr), cyclicLast_add_one hr, add_zero]
          rw [heq, Function.update_self]
          by_cases ht1 : t₁ = cyclicLast r hr
          · subst ht1; rw [heq, Function.update_self]
          · have hne : i + 1 + t₁ ≠ i := fun h ↦ ht1 (eq_cyclicLast_of_add_one_add hr h)
            rw [Function.update_of_ne hne, show i + 1 + t₁ = i + (t₁ + 1) by
              rw [add_assoc, add_comm 1 t₁]]
            have hle := q.2.1 (le_cyclicLast hr (t₁ + 1))
            have heq_pred : i + cyclicLast r hr = i - 1 := by
              rw [cyclicLast_eq_neg_one hr, ← sub_eq_add_neg]
            dsimp only at hle
            rw [heq_pred] at hle
            exact q.2.2.1.trans hle
        · have ht1 : t₁ ≠ cyclicLast r hr := fun h ↦
            ht2 (le_antisymm (le_cyclicLast hr t₂) (h ▸ ht))
          have hne1 : i + 1 + t₁ ≠ i := fun h ↦ ht1 (eq_cyclicLast_of_add_one_add hr h)
          have hne2 : i + 1 + t₂ ≠ i := fun h ↦ ht2 (eq_cyclicLast_of_add_one_add hr h)
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
            add_assoc i 1 t₁, add_comm 1 t₁, add_assoc i 1 t₂, add_comm 1 t₂]
          exact q.2.1 (fin_succ_le_succ_of_lt hr ht2 ht)
      · dsimp only
        by_cases h1 : i + 1 = i
        · rw [h1, Function.update_self]; exact q.2.2.2.le
        · rw [Function.update_of_ne h1]
          simpa only [add_zero] using q.2.1 (Fin.zero_le (1 : Fin r))⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext (Function.update_self i p.1.1 p.1.2) ?_)
    simp only [Function.update_idem, Function.update_eq_self]
  right_inv q := by
    refine Subtype.ext (Prod.ext (Function.update_self i q.1.1 q.1.2) ?_)
    simp only [Function.update_idem, Function.update_eq_self]

private noncomputable def cyclicErrorSum (N r : ℕ) [NeZero r] (k : Fin r → ℕ) (i : Fin r) : ℝ :=
  ∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
    (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
      ∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)

private lemma cyclicErrorSum_nonneg (N r : ℕ) [NeZero r] (k : Fin r → ℕ) (i : Fin r) :
    0 ≤ cyclicErrorSum N r k i :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma rotatedList_sum_range_eq {N r : ℕ} [NeZero r] (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i : Fin r, 1 ≤ k i) (i : Fin r) :
    let D : ℝ := ∑ c ∈ Finset.Icc 1 N, 1 / (c : ℝ) ^ ((∑ s : Fin r, k s) + 1)
    ∑ j ∈ Finset.range (k i - 1), unsignedHarmonicStar N (rotatedList hr k i j) =
      ((k i - 1 : ℕ) : ℝ) * D +
        (∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
          (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
            ∑ m₀ ∈ Finset.Icc (max (n.1 (i + 1) : ℕ) ((n.1 i : ℕ) + 1)) N,
              (1 / ((m₀ : ℝ) - ((n.1 i : ℕ) : ℝ)) - 1 / (m₀ : ℝ))) -
        (∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + t))},
          (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
            ∑ m' ∈ Finset.Icc 1 (min (n.1 (i - 1) : ℕ) ((n.1 i : ℕ) - 1)),
              1 / (((n.1 i : ℕ) : ℝ) - (m' : ℝ))) := by
  intro D
  have hj_eq : ∀ j ∈ Finset.range (k i - 1),
      unsignedHarmonicStar N (rotatedList hr k i j) = D +
        ∑ p : {p : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
            Antitone (fun t : Fin r ↦ p.2 (i + 1 + t)) ∧ p.2 (i + 1) ≤ p.1 ∧ p.2 i < p.1},
          (1 / ((p.1.1 : ℕ) : ℝ) ^ (k i - j) * (1 / ((p.1.2 i : ℕ) : ℝ) ^ (j + 1))) *
            ∏ s ∈ Finset.univ.erase i, 1 / ((p.1.2 s : ℕ) : ℝ) ^ (k s) :=
    fun j hj ↦ unsignedHarmonicStar_rotatedList_split hr k hk i j (Finset.mem_range.mp hj)
  rw [Finset.sum_congr rfl hj_eq, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_comm]
  have hp_eq : ∀ p : {p : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
        Antitone (fun t : Fin r ↦ p.2 (i + 1 + t)) ∧ p.2 (i + 1) ≤ p.1 ∧ p.2 i < p.1},
      (∑ j ∈ Finset.range (k i - 1),
        (1 / ((p.1.1 : ℕ) : ℝ) ^ (k i - j) * (1 / ((p.1.2 i : ℕ) : ℝ) ^ (j + 1))) *
          ∏ s ∈ Finset.univ.erase i, 1 / ((p.1.2 s : ℕ) : ℝ) ^ (k s)) =
        ((1 / (((p.1.1 : ℕ) : ℝ) - ((p.1.2 i : ℕ) : ℝ)) - 1 / ((p.1.1 : ℕ) : ℝ)) *
            (∏ s : Fin r, 1 / ((p.1.2 s : ℕ) : ℝ) ^ (k s))) -
          ((1 / (((p.1.1 : ℕ) : ℝ) - ((p.1.2 i : ℕ) : ℝ))) *
            (1 / ((p.1.1 : ℕ) : ℝ) ^ (k i) *
              ∏ s ∈ Finset.univ.erase i, 1 / ((p.1.2 s : ℕ) : ℝ) ^ (k s))) := by
    intro p
    rw [← Finset.sum_mul]
    have hx_pos : (0 : ℝ) < ((p.1.1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp p.1.1.2).1
    have hy_pos : (0 : ℝ) < ((p.1.2 i : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (p.1.2 i).2).1
    have hlt : ((p.1.2 i : ℕ) : ℝ) < ((p.1.1 : ℕ) : ℝ) := by exact_mod_cast p.2.2.2
    have hpf := sum_range_one_div_pow_mul_pow (k i) (hk i) hx_pos.ne' hy_pos.ne' hlt.ne'
    have hcongr : (∑ j ∈ Finset.range (k i - 1),
          1 / ((p.1.1 : ℕ) : ℝ) ^ (k i - j) * (1 / ((p.1.2 i : ℕ) : ℝ) ^ (j + 1))) =
        ∑ j ∈ Finset.range (k i - 1),
          1 / (((p.1.1 : ℕ) : ℝ) ^ (k i - j) * ((p.1.2 i : ℕ) : ℝ) ^ (j + 1)) :=
      Finset.sum_congr rfl fun _ _ ↦ one_div_mul_one_div _ _
    rw [hcongr, hpf, sub_mul, mul_assoc (1 / _ - 1 / _), Finset.mul_prod_erase Finset.univ
      (fun s : Fin r ↦ 1 / ((p.1.2 s : ℕ) : ℝ) ^ (k s)) (Finset.mem_univ i),
      mul_assoc (1 / (_ - _))]
  rw [Finset.sum_congr rfl (fun p _ ↦ hp_eq p), Finset.sum_sub_distrib, ← add_sub_assoc]
  congr 1
  · congr 1
    let e₁ :
        (Σ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
          Finset.Icc (max (n.1 (i + 1) : ℕ) ((n.1 i : ℕ) + 1)) N) ≃
        {p : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
          Antitone (fun t : Fin r ↦ p.2 (i + 1 + t)) ∧ p.2 (i + 1) ≤ p.1 ∧ p.2 i < p.1} :=
      { toFun := fun z ↦
          ⟨(⟨z.2.1, Finset.mem_Icc.mpr ⟨by
              have h1 := (Finset.mem_Icc.mp (z.1.1 (i + 1)).2).1
              have h2 := (Finset.mem_Icc.mp z.2.2).1
              omega, (Finset.mem_Icc.mp z.2.2).2⟩⟩, z.1.1),
            ⟨z.1.2, by
              have h2 : max (z.1.1 (i + 1) : ℕ) ((z.1.1 i : ℕ) + 1) ≤ z.2.1 :=
                (Finset.mem_Icc.mp z.2.2).1
              exact ⟨Subtype.mk_le_mk.mpr (le_trans (le_max_left _ _) h2),
                Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
                  (le_trans (le_max_right _ _) h2))⟩⟩⟩
        invFun := fun p ↦
          ⟨⟨p.1.2, p.2.1⟩, ⟨(p.1.1 : ℕ), Finset.mem_Icc.mpr ⟨by
              have h1 : (p.1.2 (i + 1) : ℕ) ≤ (p.1.1 : ℕ) := p.2.2.1
              have h2 : (p.1.2 i : ℕ) < (p.1.1 : ℕ) := p.2.2.2
              exact max_le h1 h2, (Finset.mem_Icc.mp p.1.1.2).2⟩⟩⟩
        left_inv := fun z ↦ by cases z; rfl
        right_inv := fun p ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) rfl) }
    rw [← e₁.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc _ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [e₁, Equiv.coe_fn_mk]
    ring
  · rw [← (offDiagShiftEquiv hr i).symm.sum_comp]
    let e₂ :
        (Σ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + t))},
          Finset.Icc 1 (min (n.1 (i - 1) : ℕ) ((n.1 i : ℕ) - 1))) ≃
        {q : Finset.Icc 1 N × (Fin r → Finset.Icc 1 N) //
          Antitone (fun t : Fin r ↦ q.2 (i + t)) ∧ q.1 ≤ q.2 (i - 1) ∧ q.1 < q.2 i} :=
      { toFun := fun z ↦
          ⟨(⟨z.2.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp z.2.2).1, by
              have hle := (Finset.mem_Icc.mp z.2.2).2
              have hup := (Finset.mem_Icc.mp (z.1.1 (i - 1)).2).2
              exact le_trans (le_trans hle (min_le_left _ _)) hup⟩⟩, z.1.1),
            ⟨z.1.2, by
              have hle : z.2.1 ≤ min (z.1.1 (i - 1) : ℕ) ((z.1.1 i : ℕ) - 1) :=
                (Finset.mem_Icc.mp z.2.2).2
              have hpos : 1 ≤ (z.1.1 i : ℕ) := (Finset.mem_Icc.mp (z.1.1 i).2).1
              have h1 : z.2.1 ≤ (z.1.1 (i - 1) : ℕ) := le_trans hle (min_le_left _ _)
              have h2 : z.2.1 ≤ (z.1.1 i : ℕ) - 1 := le_trans hle (min_le_right _ _)
              exact ⟨Subtype.mk_le_mk.mpr h1, Subtype.mk_lt_mk.mpr
                (Nat.lt_of_le_of_lt h2 (Nat.sub_lt hpos zero_lt_one))⟩⟩⟩
        invFun := fun q ↦
          ⟨⟨q.1.2, q.2.1⟩, ⟨(q.1.1 : ℕ), Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp q.1.1.2).1, by
              have h1 : (q.1.1 : ℕ) ≤ (q.1.2 (i - 1) : ℕ) := q.2.2.1
              have h2 : (q.1.1 : ℕ) < (q.1.2 i : ℕ) := q.2.2.2
              exact le_min h1 (Nat.le_sub_one_of_lt h2)⟩⟩⟩
        left_inv := fun z ↦ by cases z; rfl
        right_inv := fun q ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) rfl) }
    rw [← e₂.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 _)]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    dsimp only [e₂, offDiagShiftEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [Function.update_self]
    have hprod_upd : (∏ s ∈ Finset.univ.erase i,
          1 / ((Function.update n.1 i ⟨m'.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp m'.2).1,
            le_trans (le_trans (Finset.mem_Icc.mp m'.2).2 (min_le_left _ _))
              (Finset.mem_Icc.mp (n.1 (i - 1)).2).2⟩⟩ s : ℕ) : ℝ) ^ (k s)) =
        ∏ s ∈ Finset.univ.erase i, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s) :=
      Finset.prod_congr rfl fun s hs ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    rw [hprod_upd, ← Finset.mul_prod_erase Finset.univ
      (fun s : Fin r ↦ 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) (Finset.mem_univ i)]
    ring

private lemma cyclic_pair_cancel {N r : ℕ} [NeZero r] (hr : 1 ≤ r) (k : Fin r → ℕ) (i : Fin r) :
    let W := ∑ s : Fin r, k s
    let D : ℝ := ∑ c ∈ Finset.Icc 1 N, 1 / (c : ℝ) ^ (W + 1)
    (∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
        (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          ∑ m₀ ∈ Finset.Icc (max (n.1 (i + 1) : ℕ) ((n.1 i : ℕ) + 1)) N,
            (1 / ((m₀ : ℝ) - ((n.1 i : ℕ) : ℝ)) - 1 / (m₀ : ℝ))) -
      (∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
        (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          ∑ m' ∈ Finset.Icc 1 (min (n.1 i : ℕ) ((n.1 (i + 1) : ℕ) - 1)),
            1 / (((n.1 (i + 1) : ℕ) : ℝ) - (m' : ℝ))) =
      D - cyclicErrorSum N r k i := by
  intro W D
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
      (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          (∑ m₀ ∈ Finset.Icc (max (n.1 (i + 1) : ℕ) ((n.1 i : ℕ) + 1)) N,
            (1 / ((m₀ : ℝ) - ((n.1 i : ℕ) : ℝ)) - 1 / (m₀ : ℝ))) -
        (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          (∑ m' ∈ Finset.Icc 1 (min (n.1 i : ℕ) ((n.1 (i + 1) : ℕ) - 1)),
            1 / (((n.1 (i + 1) : ℕ) : ℝ) - (m' : ℝ))) =
      (if n.1 (i + 1) = n.1 i then
          (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) * (1 / ((n.1 i : ℕ) : ℝ))
        else 0) -
        (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          ∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ) := by
    intro n
    rw [← mul_sub]
    have hB1 : 1 ≤ (n.1 i : ℕ) := (Finset.mem_Icc.mp (n.1 i).2).1
    have hBA : (n.1 i : ℕ) ≤ (n.1 (i + 1) : ℕ) := Subtype.coe_le_coe.mpr (by
      have hle := n.2 (le_cyclicLast hr (0 : Fin r))
      simpa only [add_zero, add_assoc, add_comm 1 (cyclicLast r hr),
        cyclicLast_add_one hr] using hle)
    have hAN : (n.1 (i + 1) : ℕ) ≤ N := (Finset.mem_Icc.mp (n.1 (i + 1)).2).2
    rw [sum_Icc_sub_sum_Icc_eq hB1 hBA hAN]
    by_cases heq : n.1 (i + 1) = n.1 i
    · simp only [heq, ↓reduceIte]; ring
    · have hval : (n.1 (i + 1) : ℕ) ≠ (n.1 i : ℕ) := fun h ↦ heq (Subtype.ext h)
      simp only [heq, hval, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), Finset.sum_sub_distrib]
  congr 1
  let P := {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))}
  have hconst_diag : ∀ n : P, n.1 (i + 1) = n.1 i → ∀ s : Fin r, n.1 s = n.1 i := by
    intro n heq s
    have hs1 : n.1 i ≤ n.1 s := by
      have := n.2 (le_cyclicLast hr (s - (i + 1)))
      simpa only [add_sub_cancel, add_assoc, add_comm 1 (cyclicLast r hr),
        cyclicLast_add_one hr, add_zero] using this
    have hs2 : n.1 s ≤ n.1 (i + 1) := by
      have := n.2 (Fin.zero_le (s - (i + 1)))
      simpa only [add_zero, add_sub_cancel] using this
    exact le_antisymm (hs2.trans heq.le) hs1
  rw [← Finset.sum_filter (p := fun n : P ↦ n.1 (i + 1) = n.1 i)]
  refine Finset.sum_bij (fun n _ ↦ (n.1 i : ℕ)) ?_ ?_ ?_ ?_
  · intro n _; exact (n.1 i).2
  · intro n₁ hn₁ n₂ hn₂ heq
    refine Subtype.ext (funext fun s ↦ ?_)
    rw [hconst_diag n₁ (Finset.mem_filter.mp hn₁).2 s,
      hconst_diag n₂ (Finset.mem_filter.mp hn₂).2 s]
    exact Subtype.ext heq
  · intro c hc
    exact ⟨⟨fun _ ↦ ⟨c, hc⟩, antitone_const⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro n hn
    have hprod_c : (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) =
        1 / ((n.1 i : ℕ) : ℝ) ^ W := by
      have hcongr : (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) =
          ∏ s : Fin r, 1 / ((n.1 i : ℕ) : ℝ) ^ (k s) :=
        Finset.prod_congr rfl fun s _ ↦ by rw [hconst_diag n (Finset.mem_filter.mp hn).2 s]
      rw [hcongr]
      simp only [one_div, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, W]
    rw [hprod_c, one_div_mul_one_div, ← pow_succ]

private lemma cyclicSum_unsignedHarmonicStar_fin {N r : ℕ} [NeZero r] (hr : 1 ≤ r)
    (k : Fin r → ℕ) (hk : ∀ i : Fin r, 1 ≤ k i) :
    ∑ i : Fin r, ∑ j ∈ Finset.range (k i - 1),
      unsignedHarmonicStar N (rotatedList hr k i j) =
    ((∑ i : Fin r, k i : ℕ) : ℝ) *
        (∑ c ∈ Finset.Icc 1 N, 1 / (c : ℝ) ^ ((∑ s : Fin r, k s) + 1)) -
      ∑ i : Fin r, cyclicErrorSum N r k i := by
  let W := ∑ s : Fin r, k s
  let D : ℝ := ∑ c ∈ Finset.Icc 1 N, 1 / (c : ℝ) ^ (W + 1)
  have hsplit : ∀ i : Fin r,
      ∑ j ∈ Finset.range (k i - 1), unsignedHarmonicStar N (rotatedList hr k i j) = _ :=
    fun i ↦ rotatedList_sum_range_eq hr k hk i
  rw [Finset.sum_congr rfl (fun i _ ↦ hsplit i), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hshift :
      (∑ i : Fin r,
        ∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + t))},
          (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
            ∑ m' ∈ Finset.Icc 1 (min (n.1 (i - 1) : ℕ) ((n.1 i : ℕ) - 1)),
              1 / (((n.1 i : ℕ) : ℝ) - (m' : ℝ))) =
      ∑ i : Fin r,
        ∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
          (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
            ∑ m' ∈ Finset.Icc 1 (min (n.1 i : ℕ) ((n.1 (i + 1) : ℕ) - 1)),
              1 / (((n.1 (i + 1) : ℕ) : ℝ) - (m' : ℝ)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin r)) _ _ fun i ↦ ?_
    refine Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl _) fun n ↦ by
      simp only [Equiv.refl_apply, Equiv.subRight_apply, sub_add_cancel]) _ _ fun n ↦ ?_
    simp only [Equiv.subtypeEquiv_apply, Equiv.refl_apply, Equiv.subRight_apply, sub_add_cancel]
  rw [hshift, add_sub_assoc]
  have hpair :
      (∑ i : Fin r,
        ∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
          (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
            ∑ m₀ ∈ Finset.Icc (max (n.1 (i + 1) : ℕ) ((n.1 i : ℕ) + 1)) N,
              (1 / ((m₀ : ℝ) - ((n.1 i : ℕ) : ℝ)) - 1 / (m₀ : ℝ))) -
      (∑ i : Fin r,
        ∑ n : {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))},
          (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
            ∑ m' ∈ Finset.Icc 1 (min (n.1 i : ℕ) ((n.1 (i + 1) : ℕ) - 1)),
              1 / (((n.1 (i + 1) : ℕ) : ℝ) - (m' : ℝ))) =
      (r : ℝ) * D - ∑ i : Fin r, cyclicErrorSum N r k i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ ↦ cyclic_pair_cancel hr k i),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hpair, ← Finset.sum_mul]
  have hsum_k : (∑ i : Fin r, ((k i - 1 : ℕ) : ℝ)) + (r : ℝ) = (W : ℝ) := by
    have hnat : (∑ i : Fin r, (k i - 1)) + r = W := by
      have h1 : (∑ i : Fin r, (k i - 1)) + ∑ _i : Fin r, 1 = ∑ i : Fin r, ((k i - 1) + 1) :=
        Finset.sum_add_distrib.symm
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hk i)
    exact_mod_cast hnat
  calc
    (∑ i : Fin r, ((k i - 1 : ℕ) : ℝ)) * D + ((r : ℝ) * D - ∑ i : Fin r, cyclicErrorSum N r k i) =
        ((∑ i : Fin r, ((k i - 1 : ℕ) : ℝ)) + (r : ℝ)) * D -
          ∑ i : Fin r, cyclicErrorSum N r k i := by ring
    _ = (W : ℝ) * D - ∑ i : Fin r, cyclicErrorSum N r k i := by rw [hsum_k]

private lemma sum_Icc_one_div_eq_harmonic (N : ℕ) :
    (∑ u ∈ Finset.Icc 1 N, 1 / (u : ℝ)) = (harmonic N : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

private lemma sum_Icc_coe_one_div (N : ℕ) :
    (∑ u : Finset.Icc 1 N, 1 / ((u : ℕ) : ℝ)) = (harmonic N : ℝ) := by
  rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Icc 1 N) (fun u ↦ 1 / (u : ℝ)),
    sum_Icc_one_div_eq_harmonic]

private lemma one_le_harmonic_of_pos {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (harmonic N : ℝ) := by
  rw [← sum_Icc_one_div_eq_harmonic]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hle := Finset.single_le_sum (f := fun u : ℕ ↦ 1 / (u : ℝ)) (fun _ _ ↦ by positivity) h1
  simpa only [Nat.cast_one, div_one] using hle

private lemma prod_univ_one_div_eq_harmonic_pow (N r : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α] (hcard : Fintype.card α = r) :
    (∑ f : α → Finset.Icc 1 N, ∏ s : α, 1 / ((f s : ℕ) : ℝ)) = (harmonic N : ℝ) ^ r := by
  rw [← Fintype.prod_sum (fun (_ : α) (x : Finset.Icc 1 N) ↦ 1 / ((x : ℕ) : ℝ)),
    Finset.prod_const, Finset.card_univ, hcard, sum_Icc_coe_one_div]

private lemma sum_subtype_le_sum_of_inj {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (∑ a : α, g (f a)) ≤ ∑ b : β, g b := by
  have hmap : (∑ a : α, g (f a)) = ∑ b ∈ Finset.univ.map ⟨f, hf⟩, g b := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg hg

private lemma one_div_pow_le_one_div {a : ℕ} (ha : 1 ≤ a) {e : ℕ} (he : 1 ≤ e) :
    1 / (a : ℝ) ^ e ≤ 1 / (a : ℝ) := by
  have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  exact one_div_le_one_div_of_le (by positivity)
    (by simpa only [pow_one] using pow_le_pow_right₀ h1 he)

private lemma one_div_pow_le_one_div_sq {a : ℕ} (ha : 1 ≤ a) {e : ℕ} (he : 2 ≤ e) :
    1 / (a : ℝ) ^ e ≤ 1 / (a : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 he)

private lemma sum_Icc_tail_le_mul_two_div {N x : ℕ} (hN : 1 ≤ N) (hx1 : 1 ≤ x)
    (hx_half : x ≤ N / 2) :
    (∑ u ∈ Finset.Icc (N - x + 1) N, 1 / (u : ℝ)) ≤ (x : ℝ) * (2 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ u ∈ Finset.Icc (N - x + 1) N, 1 / (u : ℝ) ≤ 2 / (N : ℝ) := by
    intro u hu
    have hu_mem := Finset.mem_Icc.mp hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    have h2u : (N : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * u)
    rw [div_le_div_iff₀ hu_pos hN_pos]; linarith
  calc
    (∑ u ∈ Finset.Icc (N - x + 1) N, 1 / (u : ℝ)) ≤
        ∑ _u ∈ Finset.Icc (N - x + 1) N, (2 / (N : ℝ)) := Finset.sum_le_sum hterm
    _ = (x : ℝ) * (2 / (N : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega

private lemma sum_Icc_inv_sq_gt_half_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ a : {a : Finset.Icc 1 N // N / 2 < (a : ℕ)}, 1 / ((a.1 : ℕ) : ℝ) ^ 2) ≤ 4 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let A := {a : Finset.Icc 1 N // N / 2 < (a : ℕ)}
  have hterm_a : ∀ a : A, 1 / ((a.1 : ℕ) : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := fun a ↦ by
    have ha_gt : N < 2 * (a.1 : ℕ) := by have := a.2; omega
    have ha_pos : (0 : ℝ) < ((a.1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp a.1.2).1
    have hN2 : (N : ℝ) ≤ 2 * ((a.1 : ℕ) : ℝ) := by exact_mod_cast ha_gt.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hcard_A : Fintype.card A ≤ N := by
    have hle := Fintype.card_le_of_injective (fun a : A ↦ a.1) (fun _ _ h ↦ Subtype.ext h)
    simpa only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel] using hle
  calc
    (∑ a : A, 1 / ((a.1 : ℕ) : ℝ) ^ 2) ≤ ∑ _a : A, (4 / (N : ℝ) ^ 2) :=
      Finset.sum_le_sum fun a _ ↦ hterm_a a
    _ = (Fintype.card A : ℝ) * (4 / (N : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (4 / (N : ℝ) ^ 2) := by gcongr
    _ = 4 / (N : ℝ) := by rw [sq]; field_simp [hN_pos.ne']

private lemma cyclicErrorSum_part1_eq {N r : ℕ} [NeZero r] (k : Fin r → ℕ)
    (hk : ∀ t : Fin r, 1 ≤ k t) (hN : 1 ≤ N) (i : Fin r) (hk₂ : 2 ≤ k i) :
    (∑ n ∈ Finset.univ.filter (fun n : {n : Fin r → Finset.Icc 1 N //
        Antitone (fun t : Fin r ↦ n (i + 1 + t))} ↦ (n.1 i : ℕ) ≤ N / 2),
      (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
        ∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) ≤
      (2 / (N : ℝ)) * (harmonic N : ℝ) ^ r := by
  let P := {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))}
  have hterm_le : ∀ n ∈ Finset.univ.filter (fun n : P ↦ (n.1 i : ℕ) ≤ N / 2),
      (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          (∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) ≤
        (2 / (N : ℝ)) * ∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) := by
    intro n hn
    have hni1 : 1 ≤ (n.1 i : ℕ) := (Finset.mem_Icc.mp (n.1 i).2).1
    have hi_pos : (0 : ℝ) < ((n.1 i : ℕ) : ℝ) := by exact_mod_cast hni1
    have hi_le : (1 / ((n.1 i : ℕ) : ℝ) ^ (k i)) * (((n.1 i : ℕ) : ℝ) * (2 / (N : ℝ))) ≤
        (2 / (N : ℝ)) * (1 / ((n.1 i : ℕ) : ℝ)) := by
      calc
        _ ≤ (1 / ((n.1 i : ℕ) : ℝ) ^ 2) * (((n.1 i : ℕ) : ℝ) * (2 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (one_div_pow_le_one_div_sq hni1 hk₂) (by positivity)
        _ = (2 / (N : ℝ)) * (1 / ((n.1 i : ℕ) : ℝ)) := by rw [sq]; field_simp [hi_pos.ne']
    calc
      _ ≤ (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
            (((n.1 i : ℕ) : ℝ) * (2 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (sum_Icc_tail_le_mul_two_div hN hni1 (Finset.mem_filter.mp hn).2)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = ((1 / ((n.1 i : ℕ) : ℝ) ^ (k i)) * (((n.1 i : ℕ) : ℝ) * (2 / (N : ℝ)))) *
            ∏ s ∈ Finset.univ.erase i, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
      _ ≤ ((2 / (N : ℝ)) * (1 / ((n.1 i : ℕ) : ℝ))) *
            ∏ s ∈ Finset.univ.erase i, 1 / ((n.1 s : ℕ) : ℝ) :=
        mul_le_mul hi_le (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun s _ ↦ one_div_pow_le_one_div (Finset.mem_Icc.mp (n.1 s).2).1 (hk s))
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (2 / (N : ℝ)) * ∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun s : Fin r ↦ 1 / ((n.1 s : ℕ) : ℝ)) (Finset.mem_univ i)]; ring
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun n : P ↦ (n.1 i : ℕ) ≤ N / 2))]
  refine (sum_subtype_le_sum_of_inj
    (fun n : ↥(Finset.univ.filter (fun n : P ↦ (n.1 i : ℕ) ≤ N / 2)) ↦ n.1.1)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    (fun f : Fin r → Finset.Icc 1 N ↦ (2 / (N : ℝ)) * ∏ s : Fin r, 1 / ((f s : ℕ) : ℝ))
    (fun _ ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))).trans_eq ?_
  rw [← Finset.mul_sum, prod_univ_one_div_eq_harmonic_pow N r (Fin r) (Fintype.card_fin r)]

private lemma cyclicErrorSum_part1_ne {N r : ℕ} [NeZero r] (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ t : Fin r, 1 ≤ k t) {s₀ : Fin r} (hs₀ : 2 ≤ k s₀) (hN : 1 ≤ N)
    (i : Fin r) (his : i ≠ s₀) :
    (∑ n ∈ Finset.univ.filter (fun n : {n : Fin r → Finset.Icc 1 N //
        Antitone (fun t : Fin r ↦ n (i + 1 + t))} ↦ (n.1 s₀ : ℕ) ≤ N / 2),
      (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
        ∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) ≤
      (2 / (N : ℝ)) * (harmonic N : ℝ) ^ r := by
  let P := {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))}
  let rest := {s : Fin r // s ≠ i ∧ s ≠ s₀}
  have hH_ge : (1 : ℝ) ≤ (harmonic N : ℝ) := one_le_harmonic_of_pos hN
  have hcard_rest : Fintype.card rest = r - 2 := by
    let e_rest : rest ≃ ↥((Finset.univ.erase i).erase s₀) :=
      { toFun := fun s ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2.2,
          Finset.mem_erase.mpr ⟨s.2.1, Finset.mem_univ _⟩⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_erase.mp (Finset.mem_erase.mp s.2).2).1,
          (Finset.mem_erase.mp s.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e_rest, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨his.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have h_ni_le : ∀ n : P, (n.1 i : ℕ) ≤ (n.1 s₀ : ℕ) := fun n ↦ Subtype.coe_le_coe.mpr (by
    have hle := n.2 (le_cyclicLast hr (s₀ - (i + 1)))
    simpa only [add_sub_cancel, add_assoc, add_comm 1 (cyclicLast r hr),
      cyclicLast_add_one hr, add_zero] using hle)
  have hterm_le : ∀ n ∈ Finset.univ.filter (fun n : P ↦ (n.1 s₀ : ℕ) ≤ N / 2),
      (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          (∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) ≤
        if (n.1 i : ℕ) ≤ (n.1 s₀ : ℕ) then
          ((2 / (N : ℝ)) * (1 / ((n.1 s₀ : ℕ) : ℝ) ^ 2)) *
            ∏ s : rest, 1 / ((n.1 s.1 : ℕ) : ℝ)
        else 0 := by
    intro n hn
    simp only [h_ni_le n, ↓reduceIte]
    have hni1 : 1 ≤ (n.1 i : ℕ) := (Finset.mem_Icc.mp (n.1 i).2).1
    have hns1 : 1 ≤ (n.1 s₀ : ℕ) := (Finset.mem_Icc.mp (n.1 s₀).2).1
    have hi_pos : (0 : ℝ) < ((n.1 i : ℕ) : ℝ) := by exact_mod_cast hni1
    have hi_bound : (1 / ((n.1 i : ℕ) : ℝ) ^ (k i)) * (((n.1 i : ℕ) : ℝ) * (2 / (N : ℝ))) ≤
        2 / (N : ℝ) := by
      calc
        _ ≤ (1 / ((n.1 i : ℕ) : ℝ)) * (((n.1 i : ℕ) : ℝ) * (2 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (one_div_pow_le_one_div hni1 (hk i)) (by positivity)
        _ = 2 / (N : ℝ) := by field_simp [hi_pos.ne']
    have h_prod_split : (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) =
        (1 / ((n.1 i : ℕ) : ℝ) ^ (k i)) * (1 / ((n.1 s₀ : ℕ) : ℝ) ^ (k s₀)) *
          ∏ s : rest, 1 / ((n.1 s.1 : ℕ) : ℝ) ^ (k s.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨his.symm, Finset.mem_univ s₀⟩), ← mul_assoc]
      congr 1
      refine (Finset.prod_bij (fun s _ ↦ s.1) ?_ ?_ ?_ ?_).symm
      · intro s _
        exact Finset.mem_erase.mpr ⟨s.2.2, Finset.mem_erase.mpr ⟨s.2.1, Finset.mem_univ _⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro s hs
        have hs1 := Finset.mem_erase.mp hs
        exact ⟨⟨s, (Finset.mem_erase.mp hs1.2).1, hs1.1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    calc
      _ ≤ (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
            (((n.1 i : ℕ) : ℝ) * (2 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_Icc_tail_le_mul_two_div hN hni1
          ((h_ni_le n).trans (Finset.mem_filter.mp hn).2))
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = ((1 / ((n.1 i : ℕ) : ℝ) ^ (k i)) * (((n.1 i : ℕ) : ℝ) * (2 / (N : ℝ)))) *
            (1 / ((n.1 s₀ : ℕ) : ℝ) ^ (k s₀)) *
              ∏ s : rest, 1 / ((n.1 s.1 : ℕ) : ℝ) ^ (k s.1) := by rw [h_prod_split]; ring
      _ ≤ (2 / (N : ℝ)) * (1 / ((n.1 s₀ : ℕ) : ℝ) ^ 2) *
            ∏ s : rest, 1 / ((n.1 s.1 : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul hi_bound (one_div_pow_le_one_div_sq hns1 hs₀)
            (by positivity) (by positivity))
          (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun s _ ↦
            one_div_pow_le_one_div (Finset.mem_Icc.mp (n.1 s.1).2).1 (hk s.1))
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun n : P ↦ (n.1 s₀ : ℕ) ≤ N / 2))]
  let T := Finset.Icc 1 N × Finset.Icc 1 N × (rest → Finset.Icc 1 N)
  let G : T → ℝ := fun z ↦ if (z.2.1 : ℕ) ≤ (z.1 : ℕ) then
    ((2 / (N : ℝ)) * (1 / ((z.1 : ℕ) : ℝ) ^ 2)) * ∏ s : rest, 1 / ((z.2.2 s : ℕ) : ℝ) else 0
  have hle_T := sum_subtype_le_sum_of_inj
    (fun n : ↥(Finset.univ.filter (fun n : P ↦ (n.1 s₀ : ℕ) ≤ N / 2)) ↦
      (n.1.1 s₀, n.1.1 i, fun s : rest ↦ n.1.1 s.1))
    (fun n₁ n₂ h ↦ by
      have ha : n₁.1.1 s₀ = n₂.1.1 s₀ := (Prod.ext_iff.mp h).1
      have hbc := (Prod.ext_iff.mp h).2
      refine Subtype.ext (Subtype.ext (funext fun s ↦ ?_))
      by_cases hsi : s = i
      · exact hsi ▸ (Prod.ext_iff.mp hbc).1
      · by_cases hss : s = s₀
        · exact hss ▸ ha
        · exact congrFun (Prod.ext_iff.mp hbc).2 ⟨s, hsi, hss⟩)
    G (fun z ↦ by dsimp only [G]; split_ifs <;> positivity)
  refine hle_T.trans ?_
  have hT_eq : (∑ z : T, G z) = (2 / (N : ℝ)) * (harmonic N : ℝ) ^ (r - 2 + 1) := by
    rw [Fintype.sum_prod_type]
    have hinner_a : ∀ a : Finset.Icc 1 N,
        (∑ p : Finset.Icc 1 N × (rest → Finset.Icc 1 N), G (a, p)) =
          (2 / (N : ℝ)) * (1 / ((a : ℕ) : ℝ)) * (harmonic N : ℝ) ^ (r - 2) := by
      intro a
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hsum_b : ∀ f : rest → Finset.Icc 1 N, (∑ b : Finset.Icc 1 N, G (a, b, f)) =
          ((a : ℕ) : ℝ) * (((2 / (N : ℝ)) * (1 / ((a : ℕ) : ℝ) ^ 2)) *
            ∏ s : rest, 1 / ((f s : ℕ) : ℝ)) := fun f ↦ by
        dsimp only [G]
        rw [← Finset.sum_filter]
        have hbij : (Finset.univ.filter (fun b : Finset.Icc 1 N ↦ (b : ℕ) ≤ (a : ℕ))).card =
            (Finset.Icc 1 (a : ℕ)).card := by
          refine Finset.card_bij (fun b _ ↦ (b : ℕ))
            (fun b hb ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp b.2).1, (Finset.mem_filter.mp hb).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun m hm ↦ ?_)
          have hm_mem := Finset.mem_Icc.mp hm
          exact ⟨⟨m, Finset.mem_Icc.mpr ⟨hm_mem.1, hm_mem.2.trans (Finset.mem_Icc.mp a.2).2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_mem.2⟩, rfl⟩
        rw [Finset.sum_const, hbij, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      simp_rw [hsum_b, ← Finset.mul_sum,
        prod_univ_one_div_eq_harmonic_pow N (r - 2) rest hcard_rest]
      have ha_pos : (0 : ℝ) < ((a : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp a.2).1
      rw [sq]; field_simp [ha_pos.ne']
    rw [Finset.sum_congr rfl (fun a _ ↦ hinner_a a), ← Finset.sum_mul, ← Finset.mul_sum,
      sum_Icc_coe_one_div, pow_succ, mul_assoc,
      mul_comm (harmonic N : ℝ) ((harmonic N : ℝ) ^ (r - 2))]
  rw [hT_eq]
  have hr2 : r - 2 + 1 ≤ r := by
    have : 1 < Fintype.card (Fin r) := Fintype.one_lt_card_iff.mpr ⟨i, s₀, his⟩
    rw [Fintype.card_fin] at this
    omega
  gcongr

private lemma cyclicErrorSum_part2 {N r : ℕ} [NeZero r] (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ t : Fin r, 1 ≤ k t) {s₀ : Fin r} (hs₀ : 2 ≤ k s₀) (hN : 1 ≤ N) (i : Fin r) :
    (∑ n ∈ Finset.univ.filter (fun n : {n : Fin r → Finset.Icc 1 N //
        Antitone (fun t : Fin r ↦ n (i + 1 + t))} ↦ ¬ (n.1 s₀ : ℕ) ≤ N / 2),
      (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
        ∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) ≤
      (4 / (N : ℝ)) * (harmonic N : ℝ) ^ r := by
  let P := {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))}
  let rest := {s : Fin r // s ≠ s₀}
  have hH_nn : 0 ≤ (harmonic N : ℝ) := le_trans zero_le_one (one_le_harmonic_of_pos hN)
  have hcard_rest : Fintype.card rest = r - 1 := by
    let e_rest : rest ≃ ↥(Finset.univ.erase s₀) :=
      { toFun := fun s ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_erase.mp s.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e_rest, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  have hterm_le : ∀ n ∈ Finset.univ.filter (fun n : P ↦ ¬ (n.1 s₀ : ℕ) ≤ N / 2),
      (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          (∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) ≤
        ((harmonic N : ℝ) * (1 / ((n.1 s₀ : ℕ) : ℝ) ^ 2)) *
          ∏ s : rest, 1 / ((n.1 s.1 : ℕ) : ℝ) := by
    intro n _
    have hns1 : 1 ≤ (n.1 s₀ : ℕ) := (Finset.mem_Icc.mp (n.1 s₀).2).1
    have htail : (∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) ≤ (harmonic N : ℝ) := by
      rw [← sum_Icc_one_div_eq_harmonic]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun u hu ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hu).1; omega,
          (Finset.mem_Icc.mp hu).2⟩)
        (fun _ _ _ ↦ by positivity)
    have h_prod_split : (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) =
        (1 / ((n.1 s₀ : ℕ) : ℝ) ^ (k s₀)) *
          ∏ s : rest, 1 / ((n.1 s.1 : ℕ) : ℝ) ^ (k s.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      congr 1
      refine (Finset.prod_bij (fun s _ ↦ s.1)
        (fun s _ ↦ Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, (Finset.mem_erase.mp hs).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    calc
      _ ≤ (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = (harmonic N : ℝ) * (1 / ((n.1 s₀ : ℕ) : ℝ) ^ (k s₀)) *
            ∏ s : rest, 1 / ((n.1 s.1 : ℕ) : ℝ) ^ (k s.1) := by rw [h_prod_split]; ring
      _ ≤ ((harmonic N : ℝ) * (1 / ((n.1 s₀ : ℕ) : ℝ) ^ 2)) *
            ∏ s : rest, 1 / ((n.1 s.1 : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (one_div_pow_le_one_div_sq hns1 hs₀) hH_nn)
          (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun s _ ↦
            one_div_pow_le_one_div (Finset.mem_Icc.mp (n.1 s.1).2).1 (hk s.1))
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (mul_nonneg hH_nn (by positivity))
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun n : P ↦ ¬ (n.1 s₀ : ℕ) ≤ N / 2))]
  let A := {a : Finset.Icc 1 N // N / 2 < (a : ℕ)}
  let T := A × (rest → Finset.Icc 1 N)
  let G : T → ℝ := fun z ↦ ((harmonic N : ℝ) * (1 / ((z.1.1 : ℕ) : ℝ) ^ 2)) *
    ∏ s : rest, 1 / ((z.2 s : ℕ) : ℝ)
  have hle_T := sum_subtype_le_sum_of_inj
    (fun n : ↥(Finset.univ.filter (fun n : P ↦ ¬ (n.1 s₀ : ℕ) ≤ N / 2)) ↦
      ((⟨n.1.1 s₀, Nat.lt_of_not_ge (Finset.mem_filter.mp n.2).2⟩ : A), fun s : rest ↦ n.1.1 s.1))
    (fun n₁ n₂ h ↦ by
      have ha : n₁.1.1 s₀ = n₂.1.1 s₀ := congrArg Subtype.val (Prod.ext_iff.mp h).1
      refine Subtype.ext (Subtype.ext (funext fun s ↦ ?_))
      by_cases hss : s = s₀
      · exact hss ▸ ha
      · exact congrFun (Prod.ext_iff.mp h).2 ⟨s, hss⟩)
    G (fun z ↦ mul_nonneg (mul_nonneg hH_nn (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ by positivity))
  refine hle_T.trans ?_
  rw [Fintype.sum_prod_type]
  have hT_eq : (∑ a : A, ∑ f : rest → Finset.Icc 1 N, G (a, f)) =
      (harmonic N : ℝ) ^ r * ∑ a : A, 1 / ((a.1 : ℕ) : ℝ) ^ 2 := by
    have hinner : ∀ a : A, (∑ f : rest → Finset.Icc 1 N, G (a, f)) =
        ((harmonic N : ℝ) * (1 / ((a.1 : ℕ) : ℝ) ^ 2)) * (harmonic N : ℝ) ^ (r - 1) := by
      intro a
      simp only [G, ← Finset.mul_sum, prod_univ_one_div_eq_harmonic_pow N (r - 1) rest hcard_rest]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    have hpow_r : (harmonic N : ℝ) * (harmonic N : ℝ) ^ (r - 1) = (harmonic N : ℝ) ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [← hpow_r]; ring
  rw [hT_eq]
  calc
    (harmonic N : ℝ) ^ r * ∑ a : A, 1 / ((a.1 : ℕ) : ℝ) ^ 2 ≤
        (harmonic N : ℝ) ^ r * (4 / (N : ℝ)) := by
      gcongr
      exact sum_Icc_inv_sq_gt_half_le hN
    _ = (4 / (N : ℝ)) * (harmonic N : ℝ) ^ r := by ring

private lemma cyclicErrorSum_le {N r : ℕ} [NeZero r] (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i : Fin r, 1 ≤ k i) {s₀ : Fin r} (hs₀ : 2 ≤ k s₀) (hN : 1 ≤ N) (i : Fin r) :
    cyclicErrorSum N r k i ≤ (6 / (N : ℝ)) * (1 + Real.log N) ^ r := by
  let P := {n : Fin r → Finset.Icc 1 N // Antitone (fun t : Fin r ↦ n (i + 1 + t))}
  have hsplit : cyclicErrorSum N r k i =
      (∑ n ∈ Finset.univ.filter (fun n : P ↦ (n.1 s₀ : ℕ) ≤ N / 2),
        (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          ∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) +
      (∑ n ∈ Finset.univ.filter (fun n : P ↦ ¬ (n.1 s₀ : ℕ) ≤ N / 2),
        (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          ∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) := by
    rw [cyclicErrorSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun n : P ↦ (n.1 s₀ : ℕ) ≤ N / 2)]
  have hpart1 :
      (∑ n ∈ Finset.univ.filter (fun n : P ↦ (n.1 s₀ : ℕ) ≤ N / 2),
        (∏ s : Fin r, 1 / ((n.1 s : ℕ) : ℝ) ^ (k s)) *
          ∑ u ∈ Finset.Icc (N - (n.1 i : ℕ) + 1) N, 1 / (u : ℝ)) ≤
        (2 / (N : ℝ)) * (harmonic N : ℝ) ^ r := by
    by_cases his : i = s₀
    · subst his; exact cyclicErrorSum_part1_eq k hk hN i hs₀
    · exact cyclicErrorSum_part1_ne hr k hk hs₀ hN i his
  have hpart2 := cyclicErrorSum_part2 hr k hk hs₀ hN i
  have hH_nn : 0 ≤ (harmonic N : ℝ) := le_trans zero_le_one (one_le_harmonic_of_pos hN)
  have hH_le : (harmonic N : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
  calc
    cyclicErrorSum N r k i ≤ (2 / (N : ℝ)) * (harmonic N : ℝ) ^ r +
        (4 / (N : ℝ)) * (harmonic N : ℝ) ^ r := by rw [hsplit]; exact add_le_add hpart1 hpart2
    _ = (6 / (N : ℝ)) * (harmonic N : ℝ) ^ r := by ring
    _ ≤ (6 / (N : ℝ)) * (1 + Real.log N) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH_nn hH_le r) (by positivity)

private lemma tendsto_one_add_log_pow_div_nat (r : ℕ) :
    Tendsto (fun N : ℕ ↦ (6 / (N : ℝ)) * (1 + Real.log N) ^ r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : (fun N : ℕ ↦ (6 / (N : ℝ)) * (1 + Real.log N) ^ r) ≤ᶠ[atTop]
      (fun N : ℕ ↦ (6 * (2 : ℝ) ^ r) * (Real.log (N : ℝ) ^ r / (N : ℝ))) := by
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with N h1 hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hpow : (1 + Real.log (N : ℝ)) ^ r ≤ (2 * Real.log (N : ℝ)) ^ r :=
      pow_le_pow_left₀ (by linarith) (by linarith) r
    rw [mul_pow] at hpow
    calc
      (6 / (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ r ≤
          (6 / (N : ℝ)) * ((2 : ℝ) ^ r * Real.log (N : ℝ) ^ r) := by gcongr
      _ = (6 * (2 : ℝ) ^ r) * (Real.log (N : ℝ) ^ r / (N : ℝ)) := by ring
  have h0 : Tendsto (fun N : ℕ ↦ (6 * (2 : ℝ) ^ r) * (Real.log (N : ℝ) ^ r / (N : ℝ)))
      atTop (𝓝 0) := by
    have hlim := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul (6 * (2 : ℝ) ^ r)
    simpa only [Function.comp_def, one_mul, add_zero, mul_zero] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ hbound
  filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with N h1 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1_nonneg : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
  positivity

private lemma tendsto_sum_Icc_one_div_pow (W : ℕ) (hW : 1 ≤ W) :
    Tendsto (fun N : ℕ ↦ ∑ c ∈ Finset.Icc 1 N, 1 / (c : ℝ) ^ (W + 1))
      atTop (𝓝 (multipleZeta [W + 1])) := by
  have hs : ∀ c ∈ [W + 1], 1 ≤ c := by
    intro c hc; simp only [List.mem_singleton] at hc; omega
  have hhead : ∀ hne : [W + 1] ≠ [], 2 ≤ ([W + 1] : List ℕ).head hne := fun _ ↦ by
    simp only [List.head_cons]; omega
  rw [← multipleZetaStar_singleton_eq_multipleZeta_singleton]
  refine (tendsto_unsignedHarmonicStar hs hhead).congr fun N ↦ ?_
  rw [← unsignedHarmonicStarIcc_one_left, unsignedHarmonicStarIcc_def]
  let e : Finset.Icc 1 N ≃ {k : Fin ([W + 1] : List ℕ).length → Finset.Icc 1 N // Antitone k} :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, antitone_const⟩
      invFun := fun k ↦ k.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun k ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]) }
  rw [← e.sum_comp, ← Finset.sum_attach (Finset.Icc 1 N)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [e]

private lemma exists_two_le_of_sum_gt {r : ℕ} (k : Fin r → ℕ) (hw : r < ∑ i : Fin r, k i) :
    ∃ i : Fin r, 2 ≤ k i := by
  by_contra h
  push Not at h
  have hle : ∑ i : Fin r, k i ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ by
    have := h i; omega
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hle
  omega

private lemma headD_eq_getElem {l : List ℕ} (hl : 0 < l.length) (d : ℕ) : l.headD d = l[0] := by
  cases l with
  | nil => simp at hl
  | cons a t => rfl

private lemma sum_range_mul_eq_sum_sum {α : Type*} [AddCommMonoid α] (l m : ℕ) (g : ℕ → α) :
    (∑ i ∈ Finset.range (l * m), g i) =
      ∑ q ∈ Finset.range l, ∑ rem ∈ Finset.range m, g (q * m + rem) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

end CyclicSumHelpers

/-! ### Ohno--Wakabayashi Cyclic Sum Theorem and Periodic Block Evaluations -/

section CyclicSumTheorems

open Filter Finset
open scoped Topology

/-- The Ohno--Wakabayashi cyclic sum theorem for multiple zeta star values indexed over
`Fin r → ℕ`: for any composition $k : \mathrm{Fin}\,r \to \mathbb{N}$ of length $r \ge 1$ with
positive entries ($k_i \ge 1$ for all $i$) and weight $|k| = \sum_i k_i > r$,
$$\sum_{i=0}^{r-1} \sum_{j=0}^{k_i - 2}
  \zeta^\ast(k_i - j, k_{i+1}, \dots, k_{i+r-1}, j + 1)
  = |k|\,\zeta(|k| + 1),$$
where indices are taken modulo $r$. -/
theorem cyclicSum_multipleZetaStar_fin {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i : Fin r, 1 ≤ k i) (hw : r < ∑ i : Fin r, k i) :
    ∑ i : Fin r, ∑ j ∈ Finset.range (k i - 1),
      multipleZetaStar ((k i - j) ::
        List.ofFn (fun t : Fin (r - 1) ↦
          k ⟨(i.1 + t.1 + 1) % r, Nat.mod_lt _ hr⟩) ++ [j + 1]) =
      ((∑ i : Fin r, k i : ℕ) : ℝ) * multipleZeta [∑ i : Fin r, k i + 1] := by
  let : NeZero r := ⟨by omega⟩
  obtain ⟨s₀, hs₀⟩ := exists_two_le_of_sum_gt k hw
  have hW : 1 ≤ ∑ i : Fin r, k i := by omega
  have hlhs : Tendsto
      (fun N : ℕ ↦ ∑ i : Fin r, ∑ j ∈ Finset.range (k i - 1),
        unsignedHarmonicStar N (rotatedList hr k i j))
      atTop
      (𝓝 (∑ i : Fin r, ∑ j ∈ Finset.range (k i - 1),
        multipleZetaStar (rotatedList hr k i j))) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum _ fun j hj ↦ ?_
    have hj_lt : j < k i - 1 := Finset.mem_range.mp hj
    have hpos : ∀ c ∈ rotatedList hr k i j, 1 ≤ c := by
      intro c hc
      simp only [rotatedList, List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | ⟨t, rfl⟩ | rfl
      · omega
      · exact hk _
      · omega
    have hhead : ∀ hne : rotatedList hr k i j ≠ [], 2 ≤ (rotatedList hr k i j).head hne := by
      intro _
      change 2 ≤ k i - j
      omega
    exact tendsto_unsignedHarmonicStar hpos hhead
  have herr_i : ∀ i : Fin r, Tendsto (fun N : ℕ ↦ cyclicErrorSum N r k i) atTop (𝓝 0) := by
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_add_log_pow_div_nat r)
      (Eventually.of_forall fun N ↦ cyclicErrorSum_nonneg N r k i) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact cyclicErrorSum_le hr k hk hs₀ hN i
  have herr : Tendsto (fun N : ℕ ↦ ∑ i : Fin r, cyclicErrorSum N r k i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦ herr_i i
  have hrhs : Tendsto
      (fun N : ℕ ↦ ((∑ i : Fin r, k i : ℕ) : ℝ) *
          (∑ c ∈ Finset.Icc 1 N, 1 / (c : ℝ) ^ ((∑ s : Fin r, k s) + 1)) -
        ∑ i : Fin r, cyclicErrorSum N r k i)
      atTop
      (𝓝 (((∑ i : Fin r, k i : ℕ) : ℝ) * multipleZeta [∑ i : Fin r, k i + 1])) := by
    have h1 := (tendsto_sum_Icc_one_div_pow (∑ s : Fin r, k s) hW).const_mul
      ((∑ i : Fin r, k i : ℕ) : ℝ)
    simpa only [sub_zero] using h1.sub herr
  have heq : (fun N : ℕ ↦ ∑ i : Fin r, ∑ j ∈ Finset.range (k i - 1),
        unsignedHarmonicStar N (rotatedList hr k i j)) =
      fun N : ℕ ↦ ((∑ i : Fin r, k i : ℕ) : ℝ) *
          (∑ c ∈ Finset.Icc 1 N, 1 / (c : ℝ) ^ ((∑ s : Fin r, k s) + 1)) -
        ∑ i : Fin r, cyclicErrorSum N r k i :=
    funext fun N ↦ cyclicSum_unsignedHarmonicStar_fin hr k hk
  exact tendsto_nhds_unique (heq ▸ hlhs) hrhs

/-- The Ohno--Wakabayashi cyclic sum theorem for multiple zeta star values on `List ℕ`: for any
composition `s : List ℕ` of positive integers (`∀ c ∈ s, 1 ≤ c`) whose weight exceeds its depth
(`s.length < s.sum`, equivalently containing an entry $\ge 2$),
$$\sum_{i=0}^{|s| - 1} \sum_{j=0}^{s_i - 2}
  \zeta^\ast(s_i - j, s_{i+1}, \dots, s_{i-1}, j + 1)
  = |s|\,\zeta(|s| + 1).$$ -/
theorem cyclicSum_multipleZetaStar {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hw : s.length < s.sum) :
    ∑ i ∈ Finset.range s.length,
      ∑ j ∈ Finset.range ((s.rotate i).headD 0 - 1),
        multipleZetaStar (((s.rotate i).headD 0 - j) :: (s.rotate i).tail ++ [j + 1]) =
      (s.sum : ℝ) * multipleZeta [s.sum + 1] := by
  have hr : 1 ≤ s.length := by
    by_contra h0
    have hlen : s.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hlen] at hw
    simp at hw
  let k : Fin s.length → ℕ := fun i ↦ s[i]
  have hk : ∀ i : Fin s.length, 1 ≤ k i := fun i ↦ hs s[i] (List.getElem_mem i.2)
  have hsum_k : (∑ i : Fin s.length, k i) = s.sum := Fin.sum_univ_getElem s
  have hw' : s.length < ∑ i : Fin s.length, k i := hsum_k ▸ hw
  have hfin := cyclicSum_multipleZetaStar_fin hr k hk hw'
  rw [hsum_k] at hfin
  rw [← Fin.sum_univ_eq_sum_range, ← hfin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhead : (s.rotate i.1).headD 0 = k i := by
    have hlen : 0 < (s.rotate i.1).length := by rw [List.length_rotate]; exact hr
    rw [headD_eq_getElem hlen, List.getElem_rotate]
    simp only [Nat.zero_add, Nat.mod_eq_of_lt i.2]
    rfl
  have htail : (s.rotate i.1).tail =
      List.ofFn (fun t : Fin (s.length - 1) ↦
        k ⟨(i.1 + t.1 + 1) % s.length, Nat.mod_lt _ hr⟩) := by
    refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
    · simp only [List.length_tail, List.length_rotate, List.length_ofFn]
    · simp only [List.getElem_tail, List.getElem_rotate, List.getElem_ofFn, k]
      congr 1
      have hidx : idx + 1 + i.1 = i.1 + idx + 1 := by omega
      rw [hidx]
  rw [hhead, htail]

/-- Equivalent form of `MultipleZeta.cyclicSum_multipleZetaStar` assuming explicitly that at least
one entry of `s` is at least $2$. -/
theorem cyclicSum_multipleZetaStar_of_exists {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (h2 : ∃ c ∈ s, 2 ≤ c) :
    ∑ i ∈ Finset.range s.length,
      ∑ j ∈ Finset.range ((s.rotate i).headD 0 - 1),
        multipleZetaStar (((s.rotate i).headD 0 - j) :: (s.rotate i).tail ++ [j + 1]) =
      (s.sum : ℝ) * multipleZeta [s.sum + 1] := by
  obtain ⟨c, hc_mem, hc2⟩ := h2
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc_mem
  have hw : s.length < s.sum := by
    rw [← Fin.sum_univ_getElem s]
    have h1 : ∀ i : Fin s.length, 1 ≤ s[i.1] := fun i ↦ hs s[i.1] (List.getElem_mem i.2)
    have hlt : ∑ _i : Fin s.length, 1 < ∑ i : Fin s.length, s[i.1] :=
      Finset.sum_lt_sum (fun i _ ↦ h1 i) ⟨⟨idx, hidx⟩, Finset.mem_univ _, hc2⟩
    simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] using hlt
  exact cyclicSum_multipleZetaStar hs hw

/-- Ohno--Wakabayashi periodic block evaluation: for all integers $l \ge 1$ and $m \ge 1$,
$$\zeta^\ast\bigl(\underbrace{2, \{1\}^{m-1}, \dots, 2, \{1\}^{m-1}}_{l \text{ blocks}}, 1\bigr)
  = (m + 1)\,\zeta\bigl(l(m + 1) + 1\bigr).$$ -/
theorem multipleZetaStar_replicate_two_ones_append_one {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    multipleZetaStar ((List.replicate l (2 :: List.replicate (m - 1) 1)).flatten ++ [1]) =
      (m + 1 : ℝ) * multipleZeta [l * (m + 1) + 1] := by
  let B : List ℕ := 2 :: List.replicate (m - 1) 1
  let s : List ℕ := (List.replicate l B).flatten
  have hB_len : B.length = m := by
    simp only [B, List.length_cons, List.length_replicate]; omega
  have hB_sum : B.sum = m + 1 := by
    simp only [B, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]; omega
  have hs_len : s.length = l * m := by
    simp only [s, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hB_len]
  have hs_sum : s.sum = l * (m + 1) := by
    simp only [s, List.sum_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hB_sum]
  have hs_pos : ∀ c ∈ s, 1 ≤ c := by
    intro c hc
    rw [List.mem_flatten] at hc
    obtain ⟨b, hb, hc_b⟩ := hc
    rw [List.eq_of_mem_replicate hb] at hc_b
    rcases List.mem_cons.mp hc_b with rfl | hc_rep
    · omega
    · rw [List.eq_of_mem_replicate hc_rep]
  have hs_lt : s.length < s.sum := by rw [hs_len, hs_sum]; nlinarith
  have hcyc := cyclicSum_multipleZetaStar hs_pos hs_lt
  have hrot_mul : ∀ q : ℕ, q ≤ l → s.rotate (q * m) = s := by
    intro q hql
    have hsplit : s = (List.replicate q B).flatten ++ (List.replicate (l - q) B).flatten := by
      dsimp only [s]
      rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_cancel' hql]
    have hlen_q : (List.replicate q B).flatten.length = q * m := by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hB_len]
    calc
      s.rotate (q * m) = ((List.replicate q B).flatten ++
          (List.replicate (l - q) B).flatten).rotate (List.replicate q B).flatten.length := by
        rw [hlen_q]; exact congrArg (fun x ↦ x.rotate (q * m)) hsplit
      _ = (List.replicate (l - q) B).flatten ++ (List.replicate q B).flatten :=
        List.rotate_append_length_eq _ _
      _ = s := by
        dsimp only [s]
        rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hql]
  have hhead_s : s.headD 0 = 2 ∧ 2 :: s.tail = s := by
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
    have hs_eq : s = 2 :: (List.replicate (m - 1) 1 ++ (List.replicate l' B).flatten) := by
      dsimp only [s]; rw [List.replicate_succ, List.flatten_cons]; rfl
    rw [hs_eq]
    exact ⟨rfl, rfl⟩
  have hs_len_pos : 0 < s.length := by rw [hs_len]; nlinarith
  have hblock : ∀ q ∈ Finset.range l,
      (∑ rem ∈ Finset.range m,
        ∑ j ∈ Finset.range ((s.rotate (q * m + rem)).headD 0 - 1),
          multipleZetaStar (((s.rotate (q * m + rem)).headD 0 - j) ::
            (s.rotate (q * m + rem)).tail ++ [j + 1])) =
      multipleZetaStar (s ++ [1]) := by
    intro q hq
    have hq_lt : q < l := Finset.mem_range.mp hq
    have hrot_q : ∀ rem : ℕ, s.rotate (q * m + rem) = s.rotate rem := fun rem ↦ by
      rw [← List.rotate_rotate, hrot_mul q hq_lt.le]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    rw [Finset.sum_range_succ']
    have hrem0 : (∑ j ∈ Finset.range ((s.rotate (q * (m' + 1) + 0)).headD 0 - 1),
        multipleZetaStar (((s.rotate (q * (m' + 1) + 0)).headD 0 - j) ::
          (s.rotate (q * (m' + 1) + 0)).tail ++ [j + 1])) = multipleZetaStar (s ++ [1]) := by
      rw [hrot_q 0, List.rotate_zero, hhead_s.1]
      simp only [Nat.reduceSub, Finset.sum_range_one, tsub_zero, zero_add]
      rw [hhead_s.2]
    have hrem_pos : ∀ rem ∈ Finset.range m',
        (∑ j ∈ Finset.range ((s.rotate (q * (m' + 1) + (rem + 1))).headD 0 - 1),
          multipleZetaStar (((s.rotate (q * (m' + 1) + (rem + 1))).headD 0 - j) ::
            (s.rotate (q * (m' + 1) + (rem + 1))).tail ++ [j + 1])) = 0 := by
      intro rem hrem
      have hrem_lt : rem < m' := Finset.mem_range.mp hrem
      rw [hrot_q (rem + 1)]
      have hlen_rem : 0 < (s.rotate (rem + 1)).length := by
        rw [List.length_rotate]; exact hs_len_pos
      have hhead1 : (s.rotate (rem + 1)).headD 0 = 1 := by
        have hlt_s : rem + 1 < s.length := by rw [hs_len]; nlinarith
        rw [headD_eq_getElem hlen_rem]
        obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
        have hs_eq : s = B ++ (List.replicate l' B).flatten := by
          dsimp only [s]; rw [List.replicate_succ, List.flatten_cons]
        have hlt_B : rem + 1 < B.length := by rw [hB_len]; omega
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hlen_rem,
          List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hlt_s,
          hs_eq, List.getElem?_append_left hlt_B, List.getElem?_eq_getElem hlt_B]
        simp only [B, List.getElem_cons_succ, List.getElem_replicate]
      rw [hhead1]
      simp
    rw [Finset.sum_eq_zero hrem_pos, zero_add, hrem0]
  rw [hs_len, sum_range_mul_eq_sum_sum l m, Finset.sum_congr rfl hblock, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, hs_sum] at hcyc
  have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  have hmul_eq : (l : ℝ) * multipleZetaStar (s ++ [1]) =
      (l : ℝ) * ((m + 1 : ℝ) * multipleZeta [l * (m + 1) + 1]) := by
    calc
      (l : ℝ) * multipleZetaStar (s ++ [1]) =
          ((l * (m + 1) : ℕ) : ℝ) * multipleZeta [l * (m + 1) + 1] := hcyc
      _ = (l : ℝ) * ((m + 1 : ℝ) * multipleZeta [l * (m + 1) + 1]) := by push_cast; ring
  exact mul_left_cancel₀ hl_ne hmul_eq

/-- Depth-one-jump sum theorem for multiple zeta star values: for every $n \in \mathbb{N}$,
$$\zeta^\ast(2, \underbrace{1, \dots, 1}_{n}) = (n + 1)\,\zeta(n + 2).$$ -/
theorem multipleZetaStar_two_cons_replicate_one (n : ℕ) :
    multipleZetaStar (2 :: List.replicate n 1) = (n + 1 : ℝ) * multipleZeta [n + 2] := by
  cases n with
  | zero =>
    simp only [List.replicate_zero, Nat.cast_zero, zero_add, one_mul,
      multipleZetaStar_singleton_eq_multipleZeta_singleton]
  | succ n =>
    have h := multipleZetaStar_replicate_two_ones_append_one (l := 1) (m := n + 1) le_rfl (by omega)
    have hflat : (List.replicate 1 (2 :: List.replicate (n + 1 - 1) 1)).flatten ++ [1] =
        2 :: List.replicate (n + 1) 1 := by
      simp [List.replicate_succ']
    rw [hflat] at h
    simpa only [one_mul, Nat.cast_add, Nat.cast_one, add_assoc] using h

/-- Ohno--Zudilin odd-weight evaluation of $\{2\}^k$ followed by $1$: for every $k \ge 1$,
$$\zeta^\ast(\underbrace{2, \dots, 2}_{k}, 1) = 2\,\zeta(2k + 1).$$ -/
theorem multipleZetaStar_replicate_two_append_one {k : ℕ} (hk : 1 ≤ k) :
    multipleZetaStar (List.replicate k 2 ++ [1]) = 2 * multipleZeta [2 * k + 1] := by
  have h := multipleZetaStar_replicate_two_ones_append_one (l := k) (m := 1) hk le_rfl
  have hflat : ∀ n : ℕ, (List.replicate n ([2] : List ℕ)).flatten = List.replicate n 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.cons_append,
        List.nil_append, List.replicate_succ]
  rw [Nat.sub_self, List.replicate_zero, hflat k] at h
  have h2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [h2, mul_comm k 2] at h
  exact h

/-- Ohno--Zudilin even-weight evaluation of $\{2\}^k$: for every $k \ge 1$,
$$\zeta^\ast(\underbrace{2, \dots, 2}_{k}) = 2(1 - 2^{1 - 2k})\,\zeta(2k).$$ -/
theorem multipleZetaStar_replicate_two_eq_two_mul {k : ℕ} (hk : 1 ≤ k) :
    multipleZetaStar (List.replicate k 2) =
      2 * (1 - (2 : ℝ) ^ (1 - (2 * k : ℤ))) * multipleZeta [2 * k] := by
  rw [multipleZetaStar_replicate_two_eq_neg_two_mul_eulerSum hk,
    eulerSum_neg_of_two_le (by omega : 2 ≤ 2 * k)]
  push_cast
  ring

end CyclicSumTheorems

end MultipleZeta
