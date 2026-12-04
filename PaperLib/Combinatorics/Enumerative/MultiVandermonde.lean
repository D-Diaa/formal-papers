module

public import PaperLib.Combinatorics.Enumerative.IntegerBinomial
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Data.Nat.Choose.Vandermonde

/-!
# Falling-Factorial Multivariate Vandermonde Convolutions

This module proves falling-factorial weighted multivariate Vandermonde convolution identities over
`Finset.piAntidiag`, both in natural numbers and unconditionally over commutative binomial rings via
`Combinatorics.zChoose`, together with one-, two-, and three-coordinate falling-factorial moment
specializations.

## Main declarations

- `Finset.sum_piAntidiag_prod_descFactorial_mul_choose`: multivariate Vandermonde convolution
  weighted by an arbitrary product of coordinate falling factorials $\prod_{i \in s} (j_i)_{(f_i)}$.
- `Finset.sum_piAntidiag_prod_descFactorial_mul_choose_zChoose`: unconditional binomial-ring
  form using `Combinatorics.zChoose` for arbitrary total `N : ℕ`.
- `Finset.sum_piAntidiag_apply_mul_prod_choose`,
  `Finset.sum_piAntidiag_descFactorial_two_mul_prod_choose`,
  `Finset.sum_piAntidiag_mul_mul_prod_choose`,
  `Finset.sum_piAntidiag_descFactorial_three_mul_prod_choose`,
  `Finset.sum_piAntidiag_mul_descFactorial_two_mul_prod_choose`,
  `Finset.sum_piAntidiag_mul_mul_mul_prod_choose`: coordinate falling-factorial moment formulas up
  to cubic order.
-/

public section

open Combinatorics

namespace Finset

section MultivariateFalling

variable {ι : Type*}

private theorem exists_lt_of_sum_lt_nat {s : Finset ι} {g f : ι → ℕ}
    (h : ∑ i ∈ s, g i < ∑ i ∈ s, f i) : ∃ i ∈ s, g i < f i := by
  by_contra hle
  push Not at hle
  exact absurd (Finset.sum_le_sum hle) (not_le_of_gt h)

variable [DecidableEq ι]

/-- **Falling-factorial weighted multivariate Vandermonde convolution** over `Finset.piAntidiag`.
For `∑ i ∈ s, f i ≤ N`, weighting `∏ i ∈ s, (d i).choose (j i)` by the product of coordinate
falling factorials `∏ i ∈ s, (j i).descFactorial (f i)` multiplies the multivariate Vandermonde
count by `∏ i ∈ s, (d i).descFactorial (f i)` and lowers both total upper capacity and target sum
by `∑ i ∈ s, f i`. -/
theorem sum_piAntidiag_prod_descFactorial_mul_choose (s : Finset ι) (d f : ι → ℕ) {N : ℕ}
    (hN : ∑ i ∈ s, f i ≤ N) :
    ∑ j ∈ s.piAntidiag N,
      (∏ i ∈ s, (j i).descFactorial (f i)) * (∏ i ∈ s, (d i).choose (j i)) =
      (∏ i ∈ s, (d i).descFactorial (f i)) *
        (∑ i ∈ s, d i - ∑ i ∈ s, f i).choose (N - ∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction generalizing N with
  | empty =>
    simp only [sum_empty, prod_empty, mul_one, Nat.sub_zero, one_mul]
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · have hpos : 0 < N := Nat.pos_of_ne_zero hN0
      have hemp : (∅ : Finset ι).piAntidiag N = ∅ := by
        ext g
        simp [mem_piAntidiag, hN0.symm]
      rw [hemp, sum_empty, Nat.choose_eq_zero_of_lt hpos]
  | cons a s has ih =>
    rw [sum_cons] at hN ⊢
    rw [piAntidiag_cons, sum_disjiUnion, prod_cons]
    set Fs := ∑ i ∈ s, f i
    set Ds := ∑ i ∈ s, d i
    have hsub : (antidiagonal N).filter (fun p : ℕ × ℕ ↦ p.1 ≤ N - Fs) ⊆ antidiagonal N :=
      filter_subset _ _
    have hvan : ∀ p ∈ antidiagonal N,
        p ∉ (antidiagonal N).filter (fun p : ℕ × ℕ ↦ p.1 ≤ N - Fs) →
          (∑ g ∈ (s.piAntidiag p.2).map (addRightEmbedding fun i ↦ if i = a then p.1 else 0),
            (∏ i ∈ s.cons a has, (g i).descFactorial (f i)) *
              (∏ i ∈ s.cons a has, (d i).choose (g i))) = 0 := by
      intro p hp hnp
      have hp_sum : p.1 + p.2 = N := mem_antidiagonal.mp hp
      have hp1_gt : N - Fs < p.1 := by
        by_contra hle
        exact hnp (mem_filter.mpr ⟨hp, not_lt.mp hle⟩)
      have hp2_lt : p.2 < Fs := by omega
      refine sum_eq_zero fun g hg ↦ ?_
      rcases mem_map.mp hg with ⟨g', hg', rfl⟩
      have hg'_sum : ∑ i ∈ s, g' i = p.2 := (mem_piAntidiag.mp hg').1
      obtain ⟨i, hi, hig'⟩ := exists_lt_of_sum_lt_nat (hg'_sum.symm ▸ hp2_lt)
      have hia : i ≠ a := ne_of_mem_of_not_mem hi has
      have hdesc0 : (g' i + if i = a then p.1 else 0).descFactorial (f i) = 0 := by
        simp [hia, Nat.descFactorial_eq_zero_iff_lt.mpr hig']
      have hprod0 : (∏ x ∈ s.cons a has,
          (g' x + if x = a then p.1 else 0).descFactorial (f x)) = 0 :=
        prod_eq_zero (mem_cons_of_mem hi) hdesc0
      simp only [addRightEmbedding_apply, Pi.add_apply]
      rw [hprod0, zero_mul]
    rw [← sum_subset hsub hvan]
    have hterm : ∀ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ ↦ p.1 ≤ N - Fs),
        (∑ g ∈ (s.piAntidiag p.2).map (addRightEmbedding fun i ↦ if i = a then p.1 else 0),
          (∏ i ∈ s.cons a has, (g i).descFactorial (f i)) *
            (∏ i ∈ s.cons a has, (d i).choose (g i))) =
          p.1.descFactorial (f a) * ((d a).choose p.1 *
            ((∏ i ∈ s, (d i).descFactorial (f i)) * (Ds - Fs).choose (p.2 - Fs))) := by
      intro p hp
      obtain ⟨hp_anti, hp1_le⟩ := mem_filter.mp hp
      have hp_sum : p.1 + p.2 = N := mem_antidiagonal.mp hp_anti
      have hFs_le : Fs ≤ p.2 := by omega
      rw [sum_map, ← ih hFs_le, mul_sum, mul_sum]
      refine sum_congr rfl fun g hg ↦ ?_
      have hga : g a = 0 := eq_zero_of_notMem_of_mem_piAntidiag has hg
      rw [prod_cons, prod_cons]
      have hp1_prod : (∏ i ∈ s, (g i + if i = a then p.1 else 0).descFactorial (f i)) =
          ∏ i ∈ s, (g i).descFactorial (f i) :=
        prod_congr rfl fun i hi ↦ by simp [ne_of_mem_of_not_mem hi has]
      have hp2_prod : (∏ i ∈ s, (d i).choose (g i + if i = a then p.1 else 0)) =
          ∏ i ∈ s, (d i).choose (g i) :=
        prod_congr rfl fun i hi ↦ by simp [ne_of_mem_of_not_mem hi has]
      simp only [addRightEmbedding_apply, Pi.add_apply, hga, zero_add, ↓reduceIte, hp1_prod,
        hp2_prod]
      ring
    rw [sum_congr rfl hterm]
    have hbij :
        (∑ p ∈ (antidiagonal N).filter (fun p : ℕ × ℕ ↦ p.1 ≤ N - Fs),
          p.1.descFactorial (f a) * ((d a).choose p.1 *
            ((∏ i ∈ s, (d i).descFactorial (f i)) * (Ds - Fs).choose (p.2 - Fs)))) =
          ∑ u ∈ range (N - Fs + 1),
            u.descFactorial (f a) * ((d a).choose u *
              ((∏ i ∈ s, (d i).descFactorial (f i)) * (Ds - Fs).choose (N - Fs - u))) := by
      refine sum_nbij' (fun p ↦ p.1) (fun u ↦ (u, N - u)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hp1⟩ := mem_filter.mp hp
        exact mem_range.mpr (Nat.lt_succ_of_le hp1)
      · intro u hu
        have hu' : u ≤ N - Fs := Nat.lt_succ_iff.mp (mem_range.mp hu)
        exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by omega), hu'⟩
      · intro p hp
        obtain ⟨hp_anti, _⟩ := mem_filter.mp hp
        have hp_sum : p.1 + p.2 = N := mem_antidiagonal.mp hp_anti
        ext
        · rfl
        · dsimp; omega
      · intro _ _; rfl
      · intro p hp
        obtain ⟨hp_anti, _⟩ := mem_filter.mp hp
        have hp_sum : p.1 + p.2 = N := mem_antidiagonal.mp hp_anti
        have hp2_eq : p.2 - Fs = N - Fs - p.1 := by omega
        rw [hp2_eq]
    rw [hbij]
    have hpull :
        (∑ u ∈ range (N - Fs + 1),
          u.descFactorial (f a) * ((d a).choose u *
            ((∏ i ∈ s, (d i).descFactorial (f i)) * (Ds - Fs).choose (N - Fs - u)))) =
          (∏ i ∈ s, (d i).descFactorial (f i)) *
            ∑ u ∈ range (N - Fs + 1),
              u.descFactorial (f a) * ((d a).choose u * (Ds - Fs).choose (N - Fs - u)) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hpull, Nat.sum_range_descFactorial_mul_choose_mul_choose (by omega : f a ≤ N - Fs)
      (d a) (Ds - Fs)]
    rcases le_or_gt Fs Ds with hFD | hFD
    · have hsub_eq : d a + (Ds - Fs) - f a = d a + Ds - (f a + Fs) := by omega
      have hsub_N : N - Fs - f a = N - (f a + Fs) := by omega
      rw [sum_cons, hsub_eq, hsub_N]
      ring
    · obtain ⟨i, hi, hid⟩ := exists_lt_of_sum_lt_nat hFD
      have hprod0 : (∏ x ∈ s, (d x).descFactorial (f x)) = 0 :=
        prod_eq_zero hi (Nat.descFactorial_eq_zero_iff_lt.mpr hid)
      simp [hprod0]

/-- Unconditional binomial-ring version of `Finset.sum_piAntidiag_prod_descFactorial_mul_choose`
holding for every `N : ℕ` without side inequalities, using `Combinatorics.zChoose`. -/
theorem sum_piAntidiag_prod_descFactorial_mul_choose_zChoose {R : Type*} [CommRing R]
    [BinomialRing R] (s : Finset ι) (d f : ι → ℕ) (N : ℕ) :
    ∑ j ∈ s.piAntidiag N,
      ((∏ i ∈ s, (j i).descFactorial (f i)) * (∏ i ∈ s, (d i).choose (j i)) : R) =
      (∏ i ∈ s, ((d i).descFactorial (f i) : R)) *
        zChoose (((∑ i ∈ s, d i : ℕ) : R) - ((∑ i ∈ s, f i : ℕ) : R))
          ((N : ℤ) - ((∑ i ∈ s, f i : ℕ) : ℤ)) := by
  rcases lt_or_ge N (∑ i ∈ s, f i) with hN | hN
  · have hneg : (N : ℤ) - ((∑ i ∈ s, f i : ℕ) : ℤ) < 0 := by omega
    rw [zChoose_of_neg _ hneg, mul_zero]
    refine sum_eq_zero fun j hj ↦ ?_
    obtain ⟨i, hi, hij⟩ := exists_lt_of_sum_lt_nat ((mem_piAntidiag.mp hj).1.symm ▸ hN)
    have hprod0 : (∏ x ∈ s, (j x).descFactorial (f x)) = 0 :=
      prod_eq_zero hi (Nat.descFactorial_eq_zero_iff_lt.mpr hij)
    simp [hprod0]
  · rcases lt_or_ge (∑ i ∈ s, d i) (∑ i ∈ s, f i) with hDF | hDF
    · obtain ⟨i, hi, hid⟩ := exists_lt_of_sum_lt_nat hDF
      have hprod0 : (∏ x ∈ s, ((d x).descFactorial (f x) : R)) = 0 :=
        prod_eq_zero hi (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hid])
      rw [hprod0, zero_mul]
      refine sum_eq_zero fun j _ ↦ ?_
      rcases lt_or_ge (d i) (j i) with hdj | hjd
      · have hch0 : (∏ x ∈ s, (d x).choose (j x)) = 0 :=
          prod_eq_zero hi (Nat.choose_eq_zero_of_lt hdj)
        simp [hch0]
      · have hdesc0 : (∏ x ∈ s, (j x).descFactorial (f x)) = 0 :=
          prod_eq_zero hi (Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt hjd hid))
        simp [hdesc0]
    · have hnat := sum_piAntidiag_prod_descFactorial_mul_choose s d f hN
      have hcast : (∑ j ∈ s.piAntidiag N,
          ((∏ i ∈ s, (j i).descFactorial (f i)) * (∏ i ∈ s, (d i).choose (j i)) : R)) =
          ((∑ j ∈ s.piAntidiag N,
            (∏ i ∈ s, (j i).descFactorial (f i)) * (∏ i ∈ s, (d i).choose (j i)) : ℕ) : R) := by
        push_cast
        rfl
      have hsub_D : ((∑ i ∈ s, d i - ∑ i ∈ s, f i : ℕ) : R) =
          ((∑ i ∈ s, d i : ℕ) : R) - ((∑ i ∈ s, f i : ℕ) : R) :=
        Nat.cast_sub hDF
      have hsub_N : ((N - ∑ i ∈ s, f i : ℕ) : ℤ) =
          (N : ℤ) - ((∑ i ∈ s, f i : ℕ) : ℤ) := by omega
      have hz : (((∑ i ∈ s, d i - ∑ i ∈ s, f i).choose (N - ∑ i ∈ s, f i) : ℕ) : R) =
          zChoose ((∑ i ∈ s, d i - ∑ i ∈ s, f i : ℕ) : R) ((N - ∑ i ∈ s, f i : ℕ) : ℤ) := by
        rw [zChoose_natCast]
      rw [hcast, hnat, Nat.cast_mul, hz, hsub_D, hsub_N, Nat.cast_prod]

end MultivariateFalling

section CoordinateMoments

variable {ι : Type*} [DecidableEq ι]

private lemma cast_descFactorial_two {R : Type*} [CommRing R] (m : ℕ) :
    (m.descFactorial 2 : R) = (m : R) * ((m : R) - 1) := by
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
  rcases m with _ | m
  · simp
  · push_cast; ring

private lemma cast_descFactorial_three {R : Type*} [CommRing R] (m : ℕ) :
    (m.descFactorial 3 : R) = (m : R) * ((m : R) - 1) * ((m : R) - 2) := by
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
  rcases m with _ | _ | m
  · simp
  · simp
  · push_cast; ring

private lemma sum_ite_two {M : Type*} [AddCommMonoid M] (s : Finset ι) {p q : ι} (hp : p ∈ s)
    (hq : q ∈ s) (hpq : p ≠ q) (vp vq : M) :
    (∑ i ∈ s, if i = p then vp else if i = q then vq else 0) = vp + vq := by
  have hq' : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  rw [← Finset.add_sum_erase s _ hp, ← Finset.add_sum_erase (s.erase p) _ hq']
  have hrest : (∑ i ∈ (s.erase p).erase q,
      if i = p then vp else if i = q then vq else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hiq := (Finset.mem_erase.mp hi).1
      have hip := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hip, hiq]
  simp [hpq.symm, hrest]

private lemma prod_ite_two {M : Type*} [CommMonoid M] (s : Finset ι) {p q : ι} (hp : p ∈ s)
    (hq : q ∈ s) (hpq : p ≠ q) (vp vq : M) :
    (∏ i ∈ s, if i = p then vp else if i = q then vq else 1) = vp * vq := by
  have hq' : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  rw [← Finset.mul_prod_erase s _ hp, ← Finset.mul_prod_erase (s.erase p) _ hq']
  have hrest : (∏ i ∈ (s.erase p).erase q,
      if i = p then vp else if i = q then vq else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hiq := (Finset.mem_erase.mp hi).1
      have hip := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hip, hiq]
  simp [hpq.symm, hrest]

private lemma sum_ite_three {M : Type*} [AddCommMonoid M] (s : Finset ι) {p q r : ι} (hp : p ∈ s)
    (hq : q ∈ s) (hr : r ∈ s) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (vp vq vr : M) :
    (∑ i ∈ s, if i = p then vp else if i = q then vq else if i = r then vr else 0) =
      vp + vq + vr := by
  have hq' : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hr' : r ∈ (s.erase p).erase q :=
    Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
  rw [← Finset.add_sum_erase s _ hp, ← Finset.add_sum_erase (s.erase p) _ hq',
    ← Finset.add_sum_erase ((s.erase p).erase q) _ hr']
  have hrest : (∑ i ∈ ((s.erase p).erase q).erase r,
      if i = p then vp else if i = q then vq else if i = r then vr else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hir := (Finset.mem_erase.mp hi).1
      have hiq := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hip := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
      simp [hip, hiq, hir]
  simp [hpq.symm, hpr.symm, hqr.symm, hrest, add_assoc]

private lemma prod_ite_three {M : Type*} [CommMonoid M] (s : Finset ι) {p q r : ι} (hp : p ∈ s)
    (hq : q ∈ s) (hr : r ∈ s) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (vp vq vr : M) :
    (∏ i ∈ s, if i = p then vp else if i = q then vq else if i = r then vr else 1) =
      vp * vq * vr := by
  have hq' : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hr' : r ∈ (s.erase p).erase q :=
    Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
  rw [← Finset.mul_prod_erase s _ hp, ← Finset.mul_prod_erase (s.erase p) _ hq',
    ← Finset.mul_prod_erase ((s.erase p).erase q) _ hr']
  have hrest : (∏ i ∈ ((s.erase p).erase q).erase r,
      if i = p then vp else if i = q then vq else if i = r then vr else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hir := (Finset.mem_erase.mp hi).1
      have hiq := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hip := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
      simp [hip, hiq, hir]
  simp [hpq.symm, hpr.symm, hqr.symm, hrest, mul_assoc]

private lemma prod_descFactorial_ite_one {R : Type*} [CommRing R] (s : Finset ι) {p : ι}
    (hp : p ∈ s) (m : ℕ) (u : ι → ℕ) :
    (∏ i ∈ s, ((u i).descFactorial (if i = p then m else 0) : R)) =
      ((u p).descFactorial m : R) := by
  have hcongr : (∏ i ∈ s, ((u i).descFactorial (if i = p then m else 0) : R)) =
      ∏ i ∈ s, if i = p then ((u p).descFactorial m : R) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne i p with rfl | hip
    · simp
    · simp [hip]
  rw [hcongr, Finset.prod_ite_eq']
  simp [hp]

private lemma prod_descFactorial_ite_two {R : Type*} [CommRing R] (s : Finset ι) {p q : ι}
    (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) (mp mq : ℕ) (u : ι → ℕ) :
    (∏ i ∈ s, ((u i).descFactorial (if i = p then mp else if i = q then mq else 0) : R)) =
      ((u p).descFactorial mp : R) * ((u q).descFactorial mq : R) := by
  have hcongr :
      (∏ i ∈ s, ((u i).descFactorial (if i = p then mp else if i = q then mq else 0) : R)) =
        ∏ i ∈ s, if i = p then ((u p).descFactorial mp : R)
          else if i = q then ((u q).descFactorial mq : R) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne i p with rfl | hip
    · simp
    · rcases eq_or_ne i q with rfl | hiq
      · simp [hip]
      · simp [hip, hiq]
  rw [hcongr, prod_ite_two s hp hq hpq]

private lemma prod_descFactorial_ite_three {R : Type*} [CommRing R] (s : Finset ι) {p q r : ι}
    (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (u : ι → ℕ) :
    (∏ i ∈ s, ((u i).descFactorial
        (if i = p then 1 else if i = q then 1 else if i = r then 1 else 0) : R)) =
      (u p : R) * (u q : R) * (u r : R) := by
  have hcongr :
      (∏ i ∈ s, ((u i).descFactorial
          (if i = p then 1 else if i = q then 1 else if i = r then 1 else 0) : R)) =
        ∏ i ∈ s, if i = p then (u p : R) else if i = q then (u q : R)
          else if i = r then (u r : R) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne i p with rfl | hip
    · simp
    · rcases eq_or_ne i q with rfl | hiq
      · simp [hip]
      · rcases eq_or_ne i r with rfl | hir
        · simp [hip, hiq]
        · simp [hip, hiq, hir]
  rw [hcongr, prod_ite_three s hp hq hr hpq hpr hqr]

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- One-coordinate linear moment over `s.piAntidiag N`:
$\sum_{j \in s.\mathrm{piAntidiag}\, N} j_p \prod_{i \in s} \binom{d_i}{j_i} =
d_p \binom{D - 1}{N - 1}$ for `p ∈ s`, where $D = \sum_{i \in s} d_i$. -/
theorem sum_piAntidiag_apply_mul_prod_choose {s : Finset ι} {p : ι} (hp : p ∈ s)
    (d : ι → ℕ) (N : ℕ) :
    ∑ j ∈ s.piAntidiag N, (j p : R) * (∏ i ∈ s, ((d i).choose (j i) : R)) =
      (d p : R) * zChoose (((∑ i ∈ s, d i : ℕ) : R) - 1) ((N : ℤ) - 1) := by
  let f : ι → ℕ := fun i ↦ if i = p then 1 else 0
  have h := sum_piAntidiag_prod_descFactorial_mul_choose_zChoose (R := R) s d f N
  have hsum_f : ∑ i ∈ s, f i = 1 := by simp [f, hp]
  rw [hsum_f] at h
  simp only [Nat.cast_one, Nat.cast_prod] at h
  dsimp only [f] at h ⊢
  rw [prod_descFactorial_ite_one s hp 1 d, Nat.descFactorial_one] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [prod_descFactorial_ite_one s hp 1 j, Nat.descFactorial_one]

/-- One-coordinate second falling-factorial moment over `s.piAntidiag N`:
$\sum_{j \in s.\mathrm{piAntidiag}\, N} j_p(j_p - 1) \prod_{i \in s} \binom{d_i}{j_i} =
d_p(d_p - 1)\binom{D - 2}{N - 2}$ for `p ∈ s`, where $D = \sum_{i \in s} d_i$. -/
theorem sum_piAntidiag_descFactorial_two_mul_prod_choose {s : Finset ι} {p : ι} (hp : p ∈ s)
    (d : ι → ℕ) (N : ℕ) :
    ∑ j ∈ s.piAntidiag N, (j p : R) * ((j p : R) - 1) * (∏ i ∈ s, ((d i).choose (j i) : R)) =
      (d p : R) * ((d p : R) - 1) * zChoose (((∑ i ∈ s, d i : ℕ) : R) - 2) ((N : ℤ) - 2) := by
  let f : ι → ℕ := fun i ↦ if i = p then 2 else 0
  have h := sum_piAntidiag_prod_descFactorial_mul_choose_zChoose (R := R) s d f N
  have hsum_f : ∑ i ∈ s, f i = 2 := by simp [f, hp]
  rw [hsum_f] at h
  simp only [Nat.cast_ofNat, Nat.cast_prod] at h
  dsimp only [f] at h ⊢
  rw [prod_descFactorial_ite_one s hp 2 d, cast_descFactorial_two] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [prod_descFactorial_ite_one s hp 2 j, cast_descFactorial_two]

/-- Two-coordinate mixed moment over `s.piAntidiag N`:
$\sum_{j \in s.\mathrm{piAntidiag}\, N} j_p j_q \prod_{i \in s} \binom{d_i}{j_i} =
d_p d_q \binom{D - 2}{N - 2}$ for distinct `p, q ∈ s`, where $D = \sum_{i \in s} d_i$. -/
theorem sum_piAntidiag_mul_mul_prod_choose {s : Finset ι} {p q : ι} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (d : ι → ℕ) (N : ℕ) :
    ∑ j ∈ s.piAntidiag N, (j p : R) * (j q : R) * (∏ i ∈ s, ((d i).choose (j i) : R)) =
      (d p : R) * (d q : R) * zChoose (((∑ i ∈ s, d i : ℕ) : R) - 2) ((N : ℤ) - 2) := by
  let f : ι → ℕ := fun i ↦ if i = p then 1 else if i = q then 1 else 0
  have h := sum_piAntidiag_prod_descFactorial_mul_choose_zChoose (R := R) s d f N
  have hsum_f : ∑ i ∈ s, f i = 2 := sum_ite_two s hp hq hpq 1 1
  rw [hsum_f] at h
  simp only [Nat.cast_ofNat, Nat.cast_prod] at h
  dsimp only [f] at h ⊢
  rw [prod_descFactorial_ite_two s hp hq hpq 1 1 d, Nat.descFactorial_one,
    Nat.descFactorial_one] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [prod_descFactorial_ite_two s hp hq hpq 1 1 j, Nat.descFactorial_one,
    Nat.descFactorial_one]

/-- One-coordinate third falling-factorial moment over `s.piAntidiag N`:
$\sum_{j \in s.\mathrm{piAntidiag}\, N} j_p(j_p - 1)(j_p - 2) \prod_{i \in s} \binom{d_i}{j_i} =
d_p(d_p - 1)(d_p - 2)\binom{D - 3}{N - 3}$ for `p ∈ s`, where $D = \sum_{i \in s} d_i$. -/
theorem sum_piAntidiag_descFactorial_three_mul_prod_choose {s : Finset ι} {p : ι} (hp : p ∈ s)
    (d : ι → ℕ) (N : ℕ) :
    ∑ j ∈ s.piAntidiag N,
      (j p : R) * ((j p : R) - 1) * ((j p : R) - 2) * (∏ i ∈ s, ((d i).choose (j i) : R)) =
      (d p : R) * ((d p : R) - 1) * ((d p : R) - 2) *
        zChoose (((∑ i ∈ s, d i : ℕ) : R) - 3) ((N : ℤ) - 3) := by
  let f : ι → ℕ := fun i ↦ if i = p then 3 else 0
  have h := sum_piAntidiag_prod_descFactorial_mul_choose_zChoose (R := R) s d f N
  have hsum_f : ∑ i ∈ s, f i = 3 := by simp [f, hp]
  rw [hsum_f] at h
  simp only [Nat.cast_ofNat, Nat.cast_prod] at h
  dsimp only [f] at h ⊢
  rw [prod_descFactorial_ite_one s hp 3 d, cast_descFactorial_three] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [prod_descFactorial_ite_one s hp 3 j, cast_descFactorial_three]

/-- Two-coordinate `(1, 2)` falling-factorial moment over `s.piAntidiag N`:
$\sum_{j \in s.\mathrm{piAntidiag}\, N} j_p j_q(j_q - 1) \prod_{i \in s} \binom{d_i}{j_i} =
d_p d_q(d_q - 1)\binom{D - 3}{N - 3}$ for distinct `p, q ∈ s`, where
$D = \sum_{i \in s} d_i$. -/
theorem sum_piAntidiag_mul_descFactorial_two_mul_prod_choose {s : Finset ι} {p q : ι}
    (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) (d : ι → ℕ) (N : ℕ) :
    ∑ j ∈ s.piAntidiag N,
      (j p : R) * ((j q : R) * ((j q : R) - 1)) * (∏ i ∈ s, ((d i).choose (j i) : R)) =
      (d p : R) * ((d q : R) * ((d q : R) - 1)) *
        zChoose (((∑ i ∈ s, d i : ℕ) : R) - 3) ((N : ℤ) - 3) := by
  let f : ι → ℕ := fun i ↦ if i = p then 1 else if i = q then 2 else 0
  have h := sum_piAntidiag_prod_descFactorial_mul_choose_zChoose (R := R) s d f N
  have hsum_f : ∑ i ∈ s, f i = 3 := sum_ite_two s hp hq hpq 1 2
  rw [hsum_f] at h
  simp only [Nat.cast_ofNat, Nat.cast_prod] at h
  dsimp only [f] at h ⊢
  rw [prod_descFactorial_ite_two s hp hq hpq 1 2 d, Nat.descFactorial_one,
    cast_descFactorial_two] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [prod_descFactorial_ite_two s hp hq hpq 1 2 j, Nat.descFactorial_one,
    cast_descFactorial_two]

/-- Three-coordinate mixed moment over `s.piAntidiag N`:
$\sum_{j \in s.\mathrm{piAntidiag}\, N} j_p j_q j_r \prod_{i \in s} \binom{d_i}{j_i} =
d_p d_q d_r \binom{D - 3}{N - 3}$ for pairwise distinct `p, q, r ∈ s`, where
$D = \sum_{i \in s} d_i$. -/
theorem sum_piAntidiag_mul_mul_mul_prod_choose {s : Finset ι} {p q r : ι}
    (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (d : ι → ℕ) (N : ℕ) :
    ∑ j ∈ s.piAntidiag N,
      (j p : R) * (j q : R) * (j r : R) * (∏ i ∈ s, ((d i).choose (j i) : R)) =
      (d p : R) * (d q : R) * (d r : R) *
        zChoose (((∑ i ∈ s, d i : ℕ) : R) - 3) ((N : ℤ) - 3) := by
  let f : ι → ℕ := fun i ↦ if i = p then 1 else if i = q then 1 else if i = r then 1 else 0
  have h := sum_piAntidiag_prod_descFactorial_mul_choose_zChoose (R := R) s d f N
  have hsum_f : ∑ i ∈ s, f i = 3 := sum_ite_three s hp hq hr hpq hpr hqr 1 1 1
  rw [hsum_f] at h
  simp only [Nat.cast_ofNat, Nat.cast_prod] at h
  dsimp only [f] at h ⊢
  rw [prod_descFactorial_ite_three s hp hq hr hpq hpr hqr d] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  rw [prod_descFactorial_ite_three s hp hq hr hpq hpr hqr j]

end CoordinateMoments

end Finset
