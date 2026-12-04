module

public import PaperLib.Combinatorics.Additive.ThresholdSubsetSum
public import Mathlib.Algebra.Field.Defs

import PaperLib.Combinatorics.Additive.MultifoldSumset
import PaperLib.Combinatorics.Additive.SignedVandermondeCoeff
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Balandraud's Addition Theorem

This module proves Balandraud's quadratic lower bound on the cardinality of threshold subset-sum
sets `PaperLib.Finset.subsetSumGe α A` when `A` contains no pair of opposite elements
(`Disjoint A (-A)`):

1. **Fields of characteristic `≠ 2`**: over a field `F` with `(2 : F) ≠ 0`, if `A : Finset F`
   satisfies `Disjoint A (-A)`, `α ≤ #A`, `r ≤ #A * (#A + 1) / 2 - α * (α + 1) / 2`, and
   `(r.factorial : F) ≠ 0`, then `r + 1 ≤ #(subsetSumGe α A)`. The proof combines the shifted
   hook-length coefficient nonvanishing theorem
   `PaperLib.MvPolynomial.exists_coeff_signedVandermonde_mul_sum_pow_ne_zero` for signed Vandermonde
   polynomials with Alon's Combinatorial Nullstellensatz
   `MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero`, followed by strong induction on
   `#A`.
2. **Prime fields `ZMod p`**: for every prime `p`, `Disjoint A (-A)`, and `α ≤ #A`,
   `min p (#A * (#A + 1) / 2 - α * (α + 1) / 2 + 1) ≤ #(subsetSumGe α A)`, with equality attained
   for every odd prime `p`, `k ≤ (p - 1) / 2`, and `α ≤ k` on the image of `Finset.Icc (1 : ℤ) k`
   in `ZMod p`.
3. **Characteristic-zero integral domains**: embedding `R` into `FractionRing R` gives
   `#A * (#A + 1) / 2 - α * (α + 1) / 2 + 1 ≤ #(subsetSumGe α A)` when `Disjoint A (-A)`, together
   with the `{0}`-intersection corollary
   `#A * (#A - 1) / 2 - α * (α - 1) / 2 + 1 ≤ #(subsetSumGe α A)` when `A ∩ -A = {0}`.

## Main results

- `PaperLib.Finset.card_subsetSumGe_ge_of_disjoint_neg_field`: Balandraud's lower bound over
  fields of characteristic `≠ 2`.
- `PaperLib.ZMod.card_subsetSumGe_ge_of_disjoint_neg`: Balandraud's lower bound in `ZMod p` for
  prime `p`.
- `PaperLib.ZMod.card_subsetSumGe_image_Icc_one`: sharp optimality on modular intervals `[1, k]`
  in `ZMod p` for odd primes `p` and `k ≤ (p - 1) / 2`.
- `PaperLib.Finset.card_subsetSumGe_ge_of_disjoint_neg`: Balandraud's lower bound in
  characteristic-zero commutative integral domains.
- `PaperLib.Finset.card_subsetSumGe_ge_of_inter_neg_eq_singleton_zero`: quadratic lower bound in
  characteristic-zero commutative integral domains when `A ∩ -A = {0}`.

## References

- A. Geroldinger and I. Z. Ruzsa, *Combinatorial Number Theory and Additive Group Theory*,
  Birkhäuser Basel, 2009. DOI: `10.1007/978-3-7643-8962-8`.
- É. Balandraud, *An addition theorem and maximal zero-sum free sets in `ℤ/pℤ`*, Israel Journal
  of Mathematics **188** (2011), 405–429. DOI: `10.1007/s11856-011-0171-9`.
- N. Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing **8** (1999),
  7–29. DOI: `10.1017/s0963548398003411`.
-/

public section

open scoped Finset Pointwise

namespace PaperLib

/-! ### Polynomial and cardinality helpers for the Nullstellensatz step -/

namespace Finset

open _root_.Finset

private lemma exists_superset_card_eq_of_factorial_ne_zero {F : Type*} [Ring F]
    {B : Finset F} {r : ℕ} (hB : #B ≤ r) (hr_fact : (r.factorial : F) ≠ 0) :
    ∃ C : Finset F, B ⊆ C ∧ #C = r := by
  classical
  by_cases hfin : Finite F
  · let instFin : Fintype F := Fintype.ofFinite F
    have hcard : r < Fintype.card F := by
      by_contra! hle
      have hlt : Fintype.card F < Fintype.card (Fin (r + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun u : Fin (r + 1) ↦ (u.1 : F)) hlt
      have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      let d : ℕ := max i.1 j.1 - min i.1 j.1
      have hd_pos : 0 < d := by dsimp [d]; omega
      have hd_le : d ≤ r := by
        have := i.isLt; have := j.isLt; dsimp [d]; omega
      have hmax_min : ((max i.1 j.1 : ℕ) : F) = ((min i.1 j.1 : ℕ) : F) := by
        rcases le_total i.1 j.1 with hij_le | hji_le
        · rw [max_eq_right hij_le, min_eq_left hij_le]; exact heq.symm
        · rw [max_eq_left hji_le, min_eq_right hji_le]; exact heq
      have hd_cast : (d : F) = 0 := by
        dsimp [d]
        rw [Nat.cast_sub (min_le_max (a := i.1) (b := j.1)), hmax_min, sub_self]
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hd_pos hd_le
      exact hr_fact (by rw [hm, Nat.cast_mul, hd_cast, zero_mul])
    exact Finset.exists_superset_card_eq hB hcard.le
  · have : Infinite F := not_finite_iff_infinite.mp hfin
    exact Infinite.exists_superset_card_eq B r hB

private lemma totalDegree_sub_le {σ R : Type*} [CommRing R] (a b : MvPolynomial σ R) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg, ← neg_one_smul R b]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max le_rfl (MvPolynomial.totalDegree_smul_le (-1 : R) b))

private lemma totalDegree_prod_sub_C_le {σ R : Type*} [CommRing R] {P : MvPolynomial σ R}
    (hP : P.totalDegree ≤ 1) (C_set : Finset R) (b : R → R) :
    (∏ c ∈ C_set, (P - MvPolynomial.C (b c))).totalDegree ≤ #C_set := by
  refine (MvPolynomial.totalDegree_finsetProd C_set _).trans ?_
  have hterm : ∀ c ∈ C_set, (P - MvPolynomial.C (b c)).totalDegree ≤ 1 := fun c _ ↦ by
    have hc0 : (MvPolynomial.C (b c) : MvPolynomial σ R).totalDegree = 0 :=
      MvPolynomial.totalDegree_C (b c)
    exact (totalDegree_sub_le P (MvPolynomial.C (b c))).trans (max_le hP (by omega))
  exact (Finset.sum_le_sum hterm).trans_eq (by simp)

private lemma degree_lt_of_mem_support_prod_sub_C_sub_pow {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P.totalDegree ≤ 1) (C_set : Finset R) (b : R → R) :
    ∀ m ∈ ((∏ c ∈ C_set, (P - MvPolynomial.C (b c))) - P ^ #C_set).support,
      m.degree < #C_set := by
  classical
  induction C_set using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha] at hm
    rw [Finset.card_insert_of_notMem ha]
    set Qs : MvPolynomial σ R := ∏ c ∈ s, (P - MvPolynomial.C (b c))
    have hid : (P - MvPolynomial.C (b a)) * Qs - P ^ (#s + 1) =
        P * (Qs - P ^ #s) - MvPolynomial.C (b a) * Qs := by
      rw [pow_succ']; ring
    rw [hid] at hm
    have hterm2 : (MvPolynomial.C (b a) * Qs).totalDegree ≤ #s := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact totalDegree_prod_sub_C_le hP s b
    have hterm1 : (P * (Qs - P ^ #s)).totalDegree ≤ #s := by
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simp [Qs]
      · have hs_pos : 1 ≤ #s := hs_ne.card_pos
        have hdiff_deg : (Qs - P ^ #s).totalDegree ≤ #s - 1 :=
          Finset.sup_le fun u hu ↦ Nat.le_sub_one_of_lt (ih u hu)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hsub_deg : (P * (Qs - P ^ #s) - MvPolynomial.C (b a) * Qs).totalDegree ≤ #s :=
      (totalDegree_sub_le _ _).trans (max_le hterm1 hterm2)
    have hm_le : m.degree ≤ #s := (MvPolynomial.le_totalDegree hm).trans hsub_deg
    omega

private lemma coeff_and_totalDegree_signedVandermonde_mul_prod {F : Type*} [Field F]
    {k α : ℕ} (hα : α ≤ k) (C_set : Finset F) (b : F → F) {t : Fin k →₀ ℕ}
    (ht_deg : t.degree = (k * (k - 1) - α * (α - 1) / 2) + #C_set)
    (ht_ne : (MvPolynomial.signedVandermonde F k α *
      (∑ i : Fin k, MvPolynomial.X i) ^ #C_set).coeff t ≠ 0) :
    let f : MvPolynomial (Fin k) F :=
      MvPolynomial.signedVandermonde F k α *
        ∏ c ∈ C_set, ((∑ i : Fin k, MvPolynomial.X i) - MvPolynomial.C (b c))
    f.coeff t ≠ 0 ∧ f.totalDegree = t.degree := by
  intro f
  set V : MvPolynomial (Fin k) F := MvPolynomial.signedVandermonde F k α
  set P : MvPolynomial (Fin k) F := ∑ i : Fin k, MvPolynomial.X i
  set Q : MvPolynomial (Fin k) F := ∏ c ∈ C_set, (P - MvPolynomial.C (b c))
  set D : ℕ := k * (k - 1) - α * (α - 1) / 2
  have hP_deg : P.totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X i).le
  have hV_deg : V.totalDegree ≤ D :=
    (MvPolynomial.isHomogeneous_signedVandermonde hα).totalDegree_le
  have hf_le : f.totalDegree ≤ D + #C_set :=
    (MvPolynomial.totalDegree_mul V Q).trans
      (Nat.add_le_add hV_deg (totalDegree_prod_sub_C_le hP_deg C_set b))
  have hcoeff_eq : f.coeff t = (V * P ^ #C_set).coeff t := by
    classical
    rcases C_set.eq_empty_or_nonempty with rfl | hC_ne
    · simp [f, V, P]
    · have hC_pos : 1 ≤ #C_set := hC_ne.card_pos
      have hR_deg : (Q - P ^ #C_set).totalDegree ≤ #C_set - 1 :=
        Finset.sup_le fun u hu ↦
          Nat.le_sub_one_of_lt (degree_lt_of_mem_support_prod_sub_C_sub_pow hP_deg C_set b u hu)
      have hVR_lt : (V * (Q - P ^ #C_set)).totalDegree < t.degree := by
        have hle := (MvPolynomial.totalDegree_mul V (Q - P ^ #C_set)).trans
          (Nat.add_le_add hV_deg hR_deg)
        omega
      have hzero : (V * (Q - P ^ #C_set)).coeff t = 0 :=
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt hVR_lt
      have hsub : f - V * P ^ #C_set = V * (Q - P ^ #C_set) := by
        dsimp [f, V, Q]; ring
      have hc : (f - V * P ^ #C_set).coeff t = (V * (Q - P ^ #C_set)).coeff t := by rw [hsub]
      rw [MvPolynomial.coeff_sub, hzero] at hc
      exact sub_eq_zero.mp hc
  have hf_coeff : f.coeff t ≠ 0 := hcoeff_eq.symm ▸ ht_ne
  have hf_ge : t.degree ≤ f.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hf_coeff)
  exact ⟨hf_coeff, le_antisymm (hf_le.trans_eq ht_deg.symm) hf_ge⟩

private lemma exists_subsetSumGe_eq_of_eval_signedVandermonde_ne_zero {F : Type*} [Field F]
    [DecidableEq F] {A : Finset F} (hd : Disjoint A (-A)) {α : ℕ} (hα : α ≤ #A)
    {x : Fin #A → F}
    (hx_head : ∀ i : Fin #A, i.1 < α → x i ∈ A)
    (hx_mem : ∀ i : Fin #A, x i ∈ A ∪ -A)
    (hV : MvPolynomial.eval x (MvPolynomial.signedVandermonde F #A α) ≠ 0) :
    ∃ P ⊆ A, α ≤ #P ∧ ∑ i : Fin #A, x i = 2 * (∑ a ∈ P, a) - ∑ a ∈ A, a := by
  rw [MvPolynomial.eval_signedVandermonde] at hV
  have hV₁ : (∏ p ∈ (Finset.univ : Finset (Fin #A × Fin #A)).filter (fun p ↦ p.1 < p.2),
      (x p.2 - x p.1)) ≠ 0 := left_ne_zero_of_mul hV
  have hV₂ : (∏ p ∈ (Finset.univ : Finset (Fin #A × Fin #A)).filter
      (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1), (x p.2 + x p.1)) ≠ 0 := right_ne_zero_of_mul hV
  have hpair : ∀ {i j : Fin #A}, i < j → x j - x i ≠ 0 ∧ x j + x i ≠ 0 := by
    intro i j hij
    have hdiff : x j - x i ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hV₁ (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    refine ⟨hdiff, ?_⟩
    by_cases hjα : α ≤ j.1
    · exact Finset.prod_ne_zero_iff.mp hV₂ (i, j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjα⟩)
    · intro hsum
      have hxi : x i ∈ A := hx_head i (lt_trans hij (not_le.mp hjα))
      have hxj : x j ∈ A := hx_head j (not_le.mp hjα)
      have hxj_neg : x j ∈ -A := by
        rw [Finset.mem_neg', show -x j = x i by linear_combination -hsum]
        exact hxi
      exact Finset.disjoint_left.mp hd hxj hxj_neg
  let absA : Fin #A → F := fun i ↦ if x i ∈ A then x i else -x i
  have habs_mem : ∀ i : Fin #A, absA i ∈ A := by
    intro i; dsimp [absA]; split_ifs with hxi
    · exact hxi
    · rcases Finset.mem_union.mp (hx_mem i) with h | h
      · exact absurd h hxi
      · exact Finset.mem_neg'.mp h
  have habs_sq : ∀ i : Fin #A, absA i ^ 2 = x i ^ 2 := by
    intro i; dsimp [absA]; split_ifs <;> ring
  have habs_lt_ne : ∀ {i j : Fin #A}, i < j → absA i ≠ absA j := by
    intro i j hij heq
    obtain ⟨hd1, hd2⟩ := hpair hij
    have hzero : (x j - x i) * (x j + x i) = 0 := by
      calc (x j - x i) * (x j + x i) = x j ^ 2 - x i ^ 2 := by ring
        _ = absA j ^ 2 - absA i ^ 2 := by rw [← habs_sq j, ← habs_sq i]
        _ = 0 := by rw [heq, sub_self]
    exact mul_ne_zero hd1 hd2 hzero
  have habs_inj : Function.Injective absA := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (habs_lt_ne hlt)
    · rfl
    · exact absurd hij.symm (habs_lt_ne hgt)
  have himg_eq : Finset.univ.image absA = A := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ habs_mem i) ?_
    rw [Finset.card_image_of_injective _ habs_inj, Finset.card_fin]
  let posIdx : Finset (Fin #A) := Finset.univ.filter (fun i ↦ x i ∈ A)
  let negIdx : Finset (Fin #A) := Finset.univ.filter (fun i ↦ ¬ x i ∈ A)
  let P : Finset F := posIdx.image absA
  have hPA : P ⊆ A := by
    rw [← himg_eq]; exact Finset.image_subset_image (Finset.filter_subset _ _)
  have hP_card : α ≤ #P := by
    rw [Finset.card_image_of_injective _ habs_inj]
    have hmap_sub :
        (Finset.univ : Finset (Fin α)).map ⟨Fin.castLE hα, Fin.castLE_injective hα⟩ ⊆ posIdx := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_head _ j.isLt⟩
    simpa using Finset.card_le_card hmap_sub
  have hsumP : ∑ a ∈ P, a = ∑ i ∈ posIdx, absA i :=
    Finset.sum_image fun _ _ _ _ h ↦ habs_inj h
  have hsumA : ∑ a ∈ A, a = (∑ i ∈ posIdx, absA i) + ∑ i ∈ negIdx, absA i := by
    calc ∑ a ∈ A, a = ∑ a ∈ Finset.univ.image absA, a := by rw [himg_eq]
      _ = ∑ i : Fin #A, absA i := Finset.sum_image (fun _ _ _ _ h ↦ habs_inj h)
      _ = (∑ i ∈ posIdx, absA i) + ∑ i ∈ negIdx, absA i :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i ∈ A) absA).symm
  have hsumX : ∑ i : Fin #A, x i = (∑ i ∈ posIdx, absA i) - ∑ i ∈ negIdx, absA i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i ∈ A), sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [absA, (Finset.mem_filter.mp hi).2]
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [absA, (Finset.mem_filter.mp hi).2]
  exact ⟨P, hPA, hP_card, by rw [hsumX, hsumP, hsumA]; ring⟩

private lemma card_subsetSumGe_ge_nullstellensatz {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {A : Finset F} (hd : Disjoint A (-A)) {α r : ℕ}
    (hα : α ≤ #A)
    (hr_lo : (#A - α) * (#A - α + 1) / 2 ≤ r)
    (hr_hi : r ≤ #A * (#A + 1) / 2 - α * (α + 1) / 2)
    (hr_fact : (r.factorial : F) ≠ 0) :
    r + 1 ≤ #(subsetSumGe α A) := by
  by_contra! hlt
  obtain ⟨C, hsubC, hcardC⟩ :=
    exists_superset_card_eq_of_factorial_ne_zero (Nat.le_of_lt_succ hlt) hr_fact
  obtain ⟨t, ht_head, ht_tail, ht_deg, ht_coeff⟩ :=
    MvPolynomial.exists_coeff_signedVandermonde_mul_sum_pow_ne_zero h2 hα hr_lo hr_hi hr_fact
  let S : Fin #A → Finset F := fun i ↦ if i.1 < α then A else A ∪ -A
  have hcard_union : #(A ∪ -A) = 2 * #A := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_neg, two_mul]
  have htS : ∀ i : Fin #A, t i < #(S i) := by
    intro i; dsimp [S]; split_ifs with hi
    · exact ht_head i hi
    · rw [hcard_union]; exact ht_tail i (not_lt.mp hi)
  let b : F → F := fun c ↦ 2 * c - ∑ a ∈ A, a
  let f : MvPolynomial (Fin #A) F :=
    _root_.MvPolynomial.signedVandermonde F #A α *
      ∏ c ∈ C, ((∑ i : Fin #A, _root_.MvPolynomial.X i) - _root_.MvPolynomial.C (b c))
  obtain ⟨hf_coeff, hf_deg⟩ :=
    coeff_and_totalDegree_signedVandermonde_mul_prod hα C b
      (by rwa [hcardC]) (by rwa [hcardC])
  obtain ⟨x, hxS, hxf⟩ :=
    _root_.MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero f t hf_coeff hf_deg S htS
  dsimp [f] at hxf
  rw [map_mul] at hxf
  have hV : _root_.MvPolynomial.eval x (_root_.MvPolynomial.signedVandermonde F #A α) ≠ 0 :=
    left_ne_zero_of_mul hxf
  have hprod : _root_.MvPolynomial.eval x
      (∏ c ∈ C, ((∑ i : Fin #A, _root_.MvPolynomial.X i) - _root_.MvPolynomial.C (b c))) ≠ 0 :=
    right_ne_zero_of_mul hxf
  have hx_head : ∀ i : Fin #A, i.1 < α → x i ∈ A := fun i hi ↦ by
    have := hxS i; simp only [S, hi, ↓reduceIte] at this; exact this
  have hx_mem : ∀ i : Fin #A, x i ∈ A ∪ -A := fun i ↦ by
    have := hxS i; dsimp [S] at this; split_ifs at this
    · exact Finset.mem_union_left _ this
    · exact this
  obtain ⟨P, hPA, hP_card, hx_sum⟩ :=
    exists_subsetSumGe_eq_of_eval_signedVandermonde_ne_zero hd hα hx_head hx_mem hV
  have hc_mem : (∑ a ∈ P, a) ∈ C :=
    hsubC (mem_subsetSumGe_iff.mpr ⟨P, hPA, hP_card, rfl⟩)
  rw [map_prod] at hprod
  refine hprod (Finset.prod_eq_zero hc_mem ?_)
  simp [b, hx_sum]

private lemma triangle_gap_le_of_pos {k α : ℕ} (hα1 : 1 ≤ α) (hαk : α < k) :
    (k - α) * (k - α + 1) / 2 ≤ (k - 1) * k / 2 - α * (α + 1) / 2 + 1 := by
  have hdvd : ∀ n : ℕ, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n ↦ by
    refine Nat.mul_div_cancel' ?_
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  let m : ℕ := α - 1
  let n : ℕ := k - α - 1
  have hα_eq : α = m + 1 := by dsimp [m]; omega
  have hq_eq : k - α = n + 1 := by dsimp [n]; omega
  have hk_eq : k = m + n + 2 := by dsimp [m, n]; omega
  have hk1_eq : k - 1 = m + n + 1 := by dsimp [m, n]; omega
  rw [hq_eq, hk1_eq, hk_eq, hα_eq]
  have h1 := hdvd (n + 1)
  have _h2 := hdvd (m + n + 1)
  have h3 := hdvd (m + 1)
  have hid : (n + 1) * (n + 1 + 1) + (m + 1) * (m + 1 + 1) + 2 * m * n =
      (m + n + 1) * (m + n + 2) + 2 := by ring
  omega

private lemma card_subsetSumGe_ge_of_pos_field {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    ∀ k : ℕ, ∀ {A : Finset F}, #A = k → Disjoint A (-A) →
      ∀ {α r : ℕ}, 1 ≤ α → α ≤ k →
        r ≤ k * (k + 1) / 2 - α * (α + 1) / 2 → (r.factorial : F) ≠ 0 →
        r + 1 ≤ #(subsetSumGe α A) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A hk hd α r hα1 hαk hr hr_fact
    rcases eq_or_lt_of_le hαk with rfl | hα_lt
    · have hr0 : r = 0 := by omega
      subst hr0
      exact card_subsetSumGe_ge_nullstellensatz h2 hd (by rw [hk]) (by simp [hk]) (by simp) hr_fact
    · by_cases hr_low : r ≤ (k - 1) * k / 2 - α * (α + 1) / 2
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #A)
        let A' : Finset F := A.erase a
        have hk' : #A' = k - 1 := by rw [Finset.card_erase_of_mem ha, hk]
        have hd' : Disjoint A' (-A') := by
          rw [Finset.disjoint_left]
          intro x hx hx_neg
          exact Finset.disjoint_left.mp hd (Finset.erase_subset a A hx)
            (Finset.mem_neg'.mpr (Finset.erase_subset a A (Finset.mem_neg'.mp hx_neg)))
        have hr' : r ≤ (k - 1) * (k - 1 + 1) / 2 - α * (α + 1) / 2 := by
          rwa [show k - 1 + 1 = k by omega]
        have hstep := ih (k - 1) (by omega) hk' hd' hα1 (by omega) hr' hr_fact
        exact hstep.trans (Finset.card_le_card (subsetSumGe_mono (Finset.erase_subset a A)))
      · have hr_lo : (#A - α) * (#A - α + 1) / 2 ≤ r := by
          rw [hk]
          exact (triangle_gap_le_of_pos hα1 hα_lt).trans (by omega)
        exact card_subsetSumGe_ge_nullstellensatz h2 hd (hk ▸ hαk) hr_lo (hk ▸ hr) hr_fact

/-! ### Main theorems -/

/-- **Balandraud's Addition Theorem over fields of characteristic `≠ 2`**: if `F` is a field with
`(2 : F) ≠ 0`, `A : Finset F` satisfies `Disjoint A (-A)`, `α ≤ #A`,
`r ≤ #A * (#A + 1) / 2 - α * (α + 1) / 2`, and `(r.factorial : F) ≠ 0`, then
`r + 1 ≤ #(subsetSumGe α A)`. -/
theorem card_subsetSumGe_ge_of_disjoint_neg_field {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {A : Finset F} (hd : Disjoint A (-A)) {α r : ℕ}
    (hα : α ≤ #A) (hr : r ≤ #A * (#A + 1) / 2 - α * (α + 1) / 2)
    (hr_fact : (r.factorial : F) ≠ 0) :
    r + 1 ≤ #(subsetSumGe α A) := by
  rcases Nat.eq_zero_or_pos α with rfl | hα_pos
  · rcases Nat.eq_zero_or_pos #A with hk0 | hk_pos
    · exact card_subsetSumGe_ge_nullstellensatz h2 hd hα (by simp [hk0]) hr hr_fact
    · rcases eq_or_lt_of_le hr with hr_top | hr_lt
      · exact card_subsetSumGe_ge_nullstellensatz h2 hd hα (by simp [hr_top]) hr hr_fact
      · have hr1 : r ≤ #A * (#A + 1) / 2 - 1 * (1 + 1) / 2 := by omega
        have h1 := card_subsetSumGe_ge_of_pos_field h2 #A rfl hd le_rfl hk_pos hr1 hr_fact
        exact h1.trans (Finset.card_le_card (subsetSumGe_anti (Nat.zero_le 1)))
  · exact card_subsetSumGe_ge_of_pos_field h2 #A rfl hd hα_pos hα hr hr_fact

end Finset

namespace ZMod

open _root_.ZMod

/-- **Balandraud's Addition Theorem in `ZMod p`**: for every prime `p`, every `A : Finset (ZMod p)`
satisfying `Disjoint A (-A)`, and every `α ≤ #A`,
`min p (#A * (#A + 1) / 2 - α * (α + 1) / 2 + 1) ≤ #(PaperLib.Finset.subsetSumGe α A)`. -/
theorem card_subsetSumGe_ge_of_disjoint_neg {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)}
    (hd : Disjoint A (-A)) {α : ℕ} (hα : α ≤ #A) :
    min p (#A * (#A + 1) / 2 - α * (α + 1) / 2 + 1) ≤ #(Finset.subsetSumGe α A) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hA_empty : A = ∅ := by
      refine _root_.Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hneg_self : -x = x := by fin_cases x <;> rfl
      exact _root_.Finset.disjoint_left.mp hd hx (_root_.Finset.mem_neg'.mpr (by rwa [hneg_self]))
    subst hA_empty
    obtain rfl : α = 0 := by simpa using hα
    have hcard0 : #(Finset.subsetSumGe 0 (∅ : _root_.Finset (ZMod 2))) = 1 := by
      simpa using congrArg _root_.Finset.card (Finset.subsetSumGe_card (∅ : _root_.Finset (ZMod 2)))
    rw [hcard0]; simp
  · have : Fact p.Prime := ⟨hp⟩
    have hp_ge2 : 2 ≤ p := hp.two_le
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (_root_.ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp_ge2)
    set r : ℕ := min (p - 1) (#A * (#A + 1) / 2 - α * (α + 1) / 2)
    have hr_lt_p : r < p := lt_of_le_of_lt (min_le_left _ _) (by omega)
    have hr_fact : (r.factorial : ZMod p) ≠ 0 := by
      intro hf0
      have hdvd : p ∣ r.factorial := (_root_.ZMod.natCast_eq_zero_iff r.factorial p).mp hf0
      exact not_le_of_gt hr_lt_p (hp.dvd_factorial.mp hdvd)
    have hstep :=
      Finset.card_subsetSumGe_ge_of_disjoint_neg_field h2_ne hd hα (min_le_right _ _) hr_fact
    have hmin_eq : min p (#A * (#A + 1) / 2 - α * (α + 1) / 2 + 1) = r + 1 := by
      dsimp [r]; omega
    rwa [hmin_eq]

/-- **Sharpness of Balandraud's Addition Theorem in `ZMod p`**: for every odd prime `p`, every
`k ≤ (p - 1) / 2`, and every `α ≤ k`, the image `A` of `Finset.Icc (1 : ℤ) k` in `ZMod p` satisfies
`#A = k`, `Disjoint A (-A)`, and
`#(PaperLib.Finset.subsetSumGe α A) = min p (k * (k + 1) / 2 - α * (α + 1) / 2 + 1)`. -/
theorem card_subsetSumGe_image_Icc_one {p k α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : k ≤ (p - 1) / 2) (hα : α ≤ k) :
    let A : _root_.Finset (ZMod p) := (_root_.Finset.Icc (1 : ℤ) k).image (Int.cast : ℤ → ZMod p)
    #A = k ∧ Disjoint A (-A) ∧
      #(Finset.subsetSumGe α A) = min p (k * (k + 1) / 2 - α * (α + 1) / 2 + 1) := by
  intro A
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have _h2k : 2 * k ≤ p - 1 := by
    have hdiv : 2 * ((p - 1) / 2) = p - 1 := by omega
    omega
  have hA_card : #A = k := _root_.ZMod.card_image_Icc_one (by omega : k ≤ p)
  have hd : Disjoint A (-A) := by
    rw [_root_.Finset.disjoint_left]
    intro z hz hz_neg
    obtain ⟨x, hx, rfl⟩ := _root_.Finset.mem_image.mp hz
    obtain ⟨y, hy, hy_eq⟩ := _root_.Finset.mem_image.mp (_root_.Finset.mem_neg'.mp hz_neg)
    rw [_root_.Finset.mem_Icc] at hx hy
    have hsum_pos : 2 ≤ x + y := by omega
    have hsum_lt : x + y < (p : ℤ) := by have := hp.two_le; omega
    let n : ℕ := (x + y).toNat
    have hn_eq : (n : ℤ) = x + y := Int.toNat_of_nonneg (by omega)
    have hn_zero : (n : ZMod p) = 0 := by
      have : ((n : ℤ) : ZMod p) = 0 := by
        rw [hn_eq, Int.cast_add, hy_eq, add_neg_cancel]
      exact_mod_cast this
    have hdvd : p ∣ n := (_root_.ZMod.natCast_eq_zero_iff n p).mp hn_zero
    have hn_ge_p : p ≤ n := Nat.le_of_dvd (by dsimp [n]; omega) hdvd
    dsimp [n] at hn_ge_p
    omega
  have hlb : min p (k * (k + 1) / 2 - α * (α + 1) / 2 + 1) ≤ #(Finset.subsetSumGe α A) := by
    simpa [hA_card] using card_subsetSumGe_ge_of_disjoint_neg hp hd (hA_card.symm ▸ hα)
  have hub_p : #(Finset.subsetSumGe α A) ≤ p :=
    (_root_.Finset.card_le_univ (Finset.subsetSumGe α A)).trans_eq (_root_.ZMod.card p)
  have hub_int : #(Finset.subsetSumGe α A) ≤ k * (k + 1) / 2 - α * (α + 1) / 2 + 1 := by
    let φ : ℤ →+ ZMod p := (Int.castRingHom (ZMod p)).toAddMonoidHom
    have hIcc_card : #(_root_.Finset.Icc (1 : ℤ) k) = k := by simp [Int.card_Icc]
    have hinj : Set.InjOn φ (_root_.Finset.Icc (1 : ℤ) k) :=
      _root_.Finset.injOn_of_card_image_eq (by simpa [A, φ, hIcc_card] using hA_card)
    have himg :
        Finset.subsetSumGe α A = (Finset.subsetSumGe α (_root_.Finset.Icc (1 : ℤ) k)).image φ := by
      simpa [A, φ] using Finset.subsetSumGe_image_of_injOn (f := φ) hinj α
    rw [himg]
    exact _root_.Finset.card_image_le.trans_eq (Finset.card_subsetSumGe_Icc_one hα)
  exact ⟨hA_card, hd, le_antisymm (le_min hub_p hub_int) hlb⟩

end ZMod

namespace Finset

open _root_.Finset

/-- **Balandraud's Addition Theorem in characteristic-zero integral domains**: for every commutative
integral domain `R` of characteristic zero, every `A : Finset R` satisfying `Disjoint A (-A)`, and
every `α ≤ #A`, `#A * (#A + 1) / 2 - α * (α + 1) / 2 + 1 ≤ #(subsetSumGe α A)`. -/
theorem card_subsetSumGe_ge_of_disjoint_neg {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [DecidableEq R] {A : Finset R} (hd : Disjoint A (-A)) {α : ℕ} (hα : α ≤ #A) :
    #A * (#A + 1) / 2 - α * (α + 1) / 2 + 1 ≤ #(subsetSumGe α A) := by
  classical
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hinj : Function.Injective φ := IsFractionRing.injective R K
  have hnat_ne : ∀ {n : ℕ}, n ≠ 0 → (n : K) ≠ 0 := by
    intro n hn h0
    have hφ0 : φ (n : R) = φ 0 := by rw [map_natCast, map_zero]; exact h0
    exact hn (Nat.cast_eq_zero.mp (hinj hφ0))
  let A' : Finset K := A.image φ
  have hA'_card : #A' = #A := Finset.card_image_of_injective A hinj
  have hd' : Disjoint A' (-A') := by
    rw [Finset.disjoint_left]
    intro x hx hx_neg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hb_eq⟩ := Finset.mem_image.mp (Finset.mem_neg'.mp hx_neg)
    have hba : b = -a := hinj (by rw [map_neg, hb_eq])
    exact Finset.disjoint_left.mp hd ha (Finset.mem_neg'.mpr (hba ▸ hb))
  have hsub_card : #(subsetSumGe α A') = #(subsetSumGe α A) :=
    card_subsetSumGe_image_of_injective (f := φ.toAddMonoidHom) hinj α A
  have hstep := card_subsetSumGe_ge_of_disjoint_neg_field
    (hnat_ne (by decide)) hd' (hA'_card.symm ▸ hα) le_rfl
    (hnat_ne (Nat.factorial_ne_zero _))
  rwa [hA'_card, hsub_card] at hstep

/-- Quadratic lower bound on `#(subsetSumGe α A)` in a characteristic-zero commutative integral
domain when `A ∩ -A = {0}` and `α ≤ #A`:
`#A * (#A - 1) / 2 - α * (α - 1) / 2 + 1 ≤ #(subsetSumGe α A)`. -/
theorem card_subsetSumGe_ge_of_inter_neg_eq_singleton_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [DecidableEq R] {A : Finset R} (h0 : A ∩ -A = {0}) {α : ℕ} (hα : α ≤ #A) :
    #A * (#A - 1) / 2 - α * (α - 1) / 2 + 1 ≤ #(subsetSumGe α A) := by
  have h0_mem : (0 : R) ∈ A :=
    (Finset.mem_inter.mp (h0 ▸ Finset.mem_singleton_self (0 : R))).1
  have hA_pos : 1 ≤ #A := Finset.card_pos.mpr ⟨0, h0_mem⟩
  let B : Finset R := A.erase 0
  have hB_card : #B = #A - 1 := Finset.card_erase_of_mem h0_mem
  have hdB : Disjoint B (-B) := by
    rw [Finset.disjoint_left]
    intro x hx hx_neg
    obtain ⟨hx_ne, hxA⟩ := Finset.mem_erase.mp hx
    have hx_negA : x ∈ -A :=
      Finset.mem_neg'.mpr (Finset.erase_subset 0 A (Finset.mem_neg'.mp hx_neg))
    have hx_inter : x ∈ ({0} : Finset R) := h0 ▸ Finset.mem_inter.mpr ⟨hxA, hx_negA⟩
    exact hx_ne (Finset.mem_singleton.mp hx_inter)
  have hB_prod : #B * (#B + 1) = #A * (#A - 1) := by
    rw [hB_card, Nat.sub_add_cancel hA_pos, mul_comm]
  rcases Nat.eq_zero_or_pos α with rfl | hα_pos
  · have hsub0 : subsetSumGe 0 A = subsetSumGe 0 B := by
      rw [subsetSumGe_zero, subsetSumGe_zero]
      exact Finset.subsetSum_erase_zero.symm
    have hstep := card_subsetSumGe_ge_of_disjoint_neg hdB (Nat.zero_le #B)
    rw [hB_prod] at hstep
    rw [hsub0]
    simpa using hstep
  · have hsub_pos : subsetSumGe α A = subsetSumGe (α - 1) B :=
      subsetSumGe_erase_zero h0_mem hα_pos
    have hstep := card_subsetSumGe_ge_of_disjoint_neg hdB (by omega : α - 1 ≤ #B)
    have hα_prod : (α - 1) * (α - 1 + 1) = α * (α - 1) := by
      rw [Nat.sub_add_cancel hα_pos, mul_comm]
    rw [hB_prod, hα_prod] at hstep
    rwa [hsub_pos]

/-! ### Hypothesis-sharpness counterexamples and non-vacuity witnesses -/

private theorem card_subsetSumGe_lt_of_not_disjoint_neg_witness :
    let A : Finset ℤ := {-1, 1}
    #A = 2 ∧ ¬ Disjoint A (-A) ∧
      #(subsetSumGe 0 A) = 3 ∧
      #(subsetSumGe 0 A) < #A * (#A + 1) / 2 - 0 * (0 + 1) / 2 + 1 := by
  decide

private theorem card_subsetSumGe_disjoint_neg_witness :
    let A : Finset ℤ := {-5, 2, 7}
    let A₀ : Finset ℤ := {-5, 0, 2, 7}
    #A = 3 ∧ Disjoint A (-A) ∧
      #A * (#A + 1) / 2 - 0 * (0 + 1) / 2 + 1 ≤ #(subsetSumGe 0 A) ∧
      #(subsetSumGe 0 A) = 7 ∧
      #A * (#A + 1) / 2 - 1 * (1 + 1) / 2 + 1 ≤ #(subsetSumGe 1 A) ∧
      #(subsetSumGe 1 A) = 6 ∧
      #A₀ = 4 ∧ A₀ ∩ -A₀ = {0} ∧
      #A₀ * (#A₀ - 1) / 2 - 2 * (2 - 1) / 2 + 1 ≤ #(subsetSumGe 2 A₀) ∧
      #(subsetSumGe 2 A₀) = 6 := by
  intro A A₀
  have hd : Disjoint A (-A) := by decide
  have h0 : A₀ ∩ -A₀ = {0} := by decide
  refine ⟨by decide, hd,
    card_subsetSumGe_ge_of_disjoint_neg hd (by decide), by decide,
    card_subsetSumGe_ge_of_disjoint_neg hd (by decide), by decide,
    by decide, h0,
    card_subsetSumGe_ge_of_inter_neg_eq_singleton_zero h0 (by decide), by decide⟩

end Finset

namespace ZMod

private theorem card_subsetSumGe_image_Icc_one_witness :
    let A : _root_.Finset (ZMod 11) := (_root_.Finset.Icc (1 : ℤ) 5).image (Int.cast : ℤ → ZMod 11)
    Nat.Prime 11 ∧ #A = 5 ∧ Disjoint A (-A) ∧
      #(Finset.subsetSumGe 0 A) = min 11 (5 * (5 + 1) / 2 - 0 * (0 + 1) / 2 + 1) ∧
      #(Finset.subsetSumGe 0 A) = 11 ∧ 11 < 5 * (5 + 1) / 2 - 0 * (0 + 1) / 2 + 1 ∧
      #(Finset.subsetSumGe 3 A) = min 11 (5 * (5 + 1) / 2 - 3 * (3 + 1) / 2 + 1) ∧
      #(Finset.subsetSumGe 3 A) = 10 ∧ 5 * (5 + 1) / 2 - 3 * (3 + 1) / 2 + 1 < 11 := by
  intro A
  have hp : Nat.Prime 11 := by decide
  have h0_all :=
    card_subsetSumGe_image_Icc_one (p := 11) (k := 5) (α := 0) hp (by decide) (by decide)
      (by decide)
  have hcard : #A = 5 := by simpa [A] using h0_all.1
  have hd : Disjoint A (-A) := by simpa [A] using h0_all.2.1
  have h0 : #(Finset.subsetSumGe 0 A) = min 11 (5 * (5 + 1) / 2 - 0 * (0 + 1) / 2 + 1) := by
    simpa [A] using h0_all.2.2
  have h3 : #(Finset.subsetSumGe 3 A) = min 11 (5 * (5 + 1) / 2 - 3 * (3 + 1) / 2 + 1) := by
    simpa [A] using
      (card_subsetSumGe_image_Icc_one (p := 11) (k := 5) (α := 3) hp (by decide) (by decide)
        (by decide)).2.2
  exact ⟨hp, hcard, hd, h0, by rw [h0]; decide, by decide, h3, by rw [h3]; decide, by decide⟩

end ZMod

end PaperLib
