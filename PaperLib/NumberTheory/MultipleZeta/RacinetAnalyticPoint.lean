/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.MultipleZeta.DoubleShuffleScheme
public import PaperLib.NumberTheory.MultipleZeta.ShuffleComparison

/-!
# Analytic MZV Point in Racinet's Double Shuffle Scheme and Weight Scaling

This module constructs the canonical analytic multiple zeta value generating series
$\Phi_{\mathrm{MZV}} \in \mathsf{DM}_{\pi^2 / 6}(\mathbb{R})$ from the regularized shuffle
and harmonic homomorphisms (`MultipleZeta.shuffleReg`, `MultipleZeta.harmonicReg`, and the
Ihara--Kaneko--Zagier comparison theorem
`MultipleZeta.harmonicReg_eq_sum_shuffleReg_mul_replicate_one`), establishes general weight-scaling
invariance of Racinet's double shuffle equations, and deduces the existence of a real point in
$\mathsf{DM}_1(\mathbb{R})$ (Racinet 2002, §4; Ihara--Kaneko--Zagier 2006, §2--3). All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MultipleZeta.mzvSubalgebraSeries`: the shuffle-regularized MZV generating series in
  `DoubleShuffleSeries mzvSubalgebra` with coefficient $\zeta^{\mathrm{sh}}(\mathrm{rev}(w))$.
* `PaperLib.MultipleZeta.mzvDoubleShuffleSeries`: the real analytic MZV generating series in
  `DoubleShuffleSeries ℝ`.

## Main results

* `PaperLib.MultipleZeta.isInDM_scaleSeries`,
  `PaperLib.MultipleZeta.isInDMLambda_scaleSeries`,
  `PaperLib.MultipleZeta.isInDMZero_scaleSeries`: closure of $\mathsf{DM}(R)$,
  $\mathsf{DM}_\mu(R)$, and $\mathsf{DM}_0(R)$ under weight scaling `scaleSeries t`.
* `PaperLib.MultipleZeta.isInDMLambda_mzvSubalgebraSeries`: membership of `mzvSubalgebraSeries`
  in $\mathsf{DM}_{\zeta(2)}(\mathcal{Z})$.
* `PaperLib.MultipleZeta.isInDMLambda_mzvDoubleShuffleSeries`: membership of
  `mzvDoubleShuffleSeries` in $\mathsf{DM}_{\pi^2 / 6}(\mathbb{R})$.
* `PaperLib.MultipleZeta.exists_isInDMLambda_real_one`: existence of a real point
  $\Phi_1 \in \mathsf{DM}_1(\mathbb{R})$.

## References

* G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*, Publ. Math.
  Inst. Hautes Études Sci. 95 (2002), 185–231, `doi:10.1007/s102400200004`.
* K. Ihara, M. Kaneko, and D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compos. Math. 142 (2006), no. 2, 307–338, `doi:10.1112/s0010437x0500182x`.
* J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, Series on
  Number Theory and Its Applications 12, World Scientific, 2016, `doi:10.1142/9634`.

## Tags

multiple zeta values, double shuffle scheme, regularization comparison, weight scaling
-/

public section

open MultipleZeta Finset

namespace PaperLib.MultipleZeta

/-! ### Section 1: Weight-Scaling Invariance of $\mathsf{DM}(R)$ -/

section WeightScaling

private lemma list_mul_sum {R : Type*} [Semiring R] (c : R) (L : List R) :
    c * L.sum = (L.map (c * ·)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [mul_add, ih]

section ScaleYRing

variable {R : Type*} [CommRing R]

private def scaleSeriesY (t : R) (Ψ : WordPowerSeries ℕ+ R) : WordPowerSeries ℕ+ R where
  coeff u := t ^ wordWeightY u * Ψ.coeff u

@[simp]
private lemma coeff_scaleSeriesY (t : R) (Ψ : WordPowerSeries ℕ+ R) (u : List ℕ+) :
    (scaleSeriesY t Ψ).coeff u = t ^ wordWeightY u * Ψ.coeff u := rfl

private lemma scaleSeriesY_one (t : R) :
    scaleSeriesY t (1 : WordPowerSeries ℕ+ R) = 1 := by
  ext u
  simp only [coeff_scaleSeriesY, WordPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

private lemma scaleSeriesY_mul (t : R) (F G : WordPowerSeries ℕ+ R) :
    scaleSeriesY t (F * G) = scaleSeriesY t F * scaleSeriesY t G := by
  ext u
  simp only [coeff_scaleSeriesY, WordPowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : t ^ wordWeightY u = t ^ wordWeightY (u.take i) * t ^ wordWeightY (u.drop i) := by
    rw [← pow_add, ← wordWeightY_append, List.take_append_drop]
  rw [hpow]
  ring

private lemma scaleSeriesY_pow (t : R) (F : WordPowerSeries ℕ+ R) (n : ℕ) :
    scaleSeriesY t (F ^ n) = (scaleSeriesY t F) ^ n := by
  induction n with
  | zero => exact scaleSeriesY_one t
  | succ n ih => rw [pow_succ, pow_succ, scaleSeriesY_mul, ih]

private lemma projY_scaleSeries (t : R) (φ : DoubleShuffleSeries R) :
    projY (scaleSeries t φ) = scaleSeriesY t (projY φ) := by
  ext u
  simp only [coeff_projY, coeff_scaleSeries, coeff_scaleSeriesY, length_wordYToX]

end ScaleYRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma scaleSeriesY_expSeries (t : R) (F : WordPowerSeries ℕ+ R) :
    scaleSeriesY t (WordPowerSeries.expSeries F) =
      WordPowerSeries.expSeries (scaleSeriesY t F) := by
  ext u
  simp only [coeff_scaleSeriesY, WordPowerSeries.coeff_expSeries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← scaleSeriesY_pow, Algebra.mul_smul_comm]
  rfl

private lemma corrLogSeries_scaleSeries (t : R) (φ : DoubleShuffleSeries R) :
    corrLogSeries (scaleSeries t φ) = scaleSeriesY t (corrLogSeries φ) := by
  ext u
  simp only [coeff_corrLogSeries, coeff_scaleSeriesY]
  split_ifs with h
  · rw [projY_scaleSeries, coeff_scaleSeriesY, Algebra.mul_smul_comm]
    congr 2
    have hwt : wordWeightY u = u.length := by conv_lhs => rw [h.1]; simp
    have hpos : 0 < u.length := by omega
    simp [hwt, Nat.toPNat'_coe, hpos]
  · simp

private lemma phiStar_scaleSeries (t : R) (φ : DoubleShuffleSeries R) :
    phiStar (scaleSeries t φ) = scaleSeriesY t (phiStar φ) := by
  rw [phiStar_def, corrFactor_def, corrLogSeries_scaleSeries, ← scaleSeriesY_expSeries,
    projY_scaleSeries, ← scaleSeriesY_mul, ← corrFactor_def, ← phiStar_def]

private lemma isShuffleGrouplike_scaleSeries (t : R) {φ : DoubleShuffleSeries R}
    (hφ : IsShuffleGrouplike φ) :
    IsShuffleGrouplike (scaleSeries t φ) := by
  refine ⟨by simp [hφ.1], fun u v ↦ ?_⟩
  rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map]
  have hterm : ((listShuffle u v).map
      ((shufflePairing (scaleSeries t φ)) ∘ ShuffleAlgebra.ofWord)).sum =
      t ^ (u.length + v.length) *
        ((listShuffle u v).map ((shufflePairing φ) ∘ ShuffleAlgebra.ofWord)).sum := by
    rw [list_mul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
    simp only [Function.comp_apply, shufflePairing_ofWord, coeff_scaleSeries,
      length_mem_listShuffle hw]
  rw [hterm, ← List.map_map, ← map_list_sum, ← ShuffleAlgebra.ofWord_mul_ofWord, hφ.2 u v,
    coeff_scaleSeries, coeff_scaleSeries, pow_add]
  ring

private lemma isStuffleGrouplike_scaleSeriesY (t : R) {Ψ : WordPowerSeries ℕ+ R}
    (hΨ : IsStuffleGrouplike Ψ) :
    IsStuffleGrouplike (scaleSeriesY t Ψ) := by
  refine ⟨by simp [hΨ.1], fun u v ↦ ?_⟩
  rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map]
  have hterm : ((indexStuffle u v).map
      ((stufflePairing (scaleSeriesY t Ψ)) ∘ StuffleAlgebra.ofWord)).sum =
      t ^ (wordWeightY u + wordWeightY v) *
        ((indexStuffle u v).map ((stufflePairing Ψ) ∘ StuffleAlgebra.ofWord)).sum := by
    rw [list_mul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
    simp only [Function.comp_apply, stufflePairing_ofWord, coeff_scaleSeriesY,
      wordWeightY_mem_indexStuffle hw]
  rw [hterm, ← List.map_map, ← map_list_sum, ← StuffleAlgebra.ofWord_mul_ofWord, hΨ.2 u v,
    coeff_scaleSeriesY, coeff_scaleSeriesY, pow_add]
  ring

/-- Weight scaling preserves Racinet's double shuffle scheme $\mathsf{DM}(R)$ for every
commutative $\mathbb{Q}$-algebra `R` and scalar `t : R`. -/
theorem isInDM_scaleSeries (t : R) {φ : DoubleShuffleSeries R} (hφ : IsInDM φ) :
    IsInDM (scaleSeries t φ) :=
  ⟨by simp [hφ.1], by simp [hφ.2.1], isShuffleGrouplike_scaleSeries t hφ.2.2.1,
    by rw [phiStar_scaleSeries]; exact isStuffleGrouplike_scaleSeriesY t hφ.2.2.2⟩

/-- Weight scaling maps $\mathsf{DM}_\mu(R)$ into $\mathsf{DM}_{t^2 \mu}(R)$. -/
theorem isInDMLambda_scaleSeries (t : R) {μ : R} {φ : DoubleShuffleSeries R}
    (hφ : IsInDMLambda μ φ) :
    IsInDMLambda (t ^ 2 * μ) (scaleSeries t φ) :=
  ⟨isInDM_scaleSeries t hφ.1, by simp [hφ.2]⟩

/-- Weight scaling preserves Racinet's group scheme $\mathsf{DM}_0(R)$. -/
theorem isInDMZero_scaleSeries (t : R) {φ : DoubleShuffleSeries R} (hφ : IsInDMZero φ) :
    IsInDMZero (scaleSeries t φ) := by
  have h := isInDMLambda_scaleSeries t hφ
  rw [mul_zero] at h
  exact h

end WeightScaling

/-! ### Section 2: Reversal Compatibilities and Univariate Power-Series Embedding -/

section ReversalHelpers

private lemma listShuffle_reverse_perm (u v : List HoffmanLetter) :
    List.Perm ((listShuffle u v).map List.reverse) (listShuffle u.reverse v.reverse) := by
  have hconcat (x y : List HoffmanLetter) (c d : HoffmanLetter) :
      List.Perm (listShuffle (x ++ [c]) (y ++ [d]))
        ((listShuffle x (y ++ [d])).map (· ++ [c]) ++
          (listShuffle (x ++ [c]) y).map (· ++ [d])) := by
    induction x generalizing y with
    | nil =>
      induction y with
      | nil =>
        simp only [List.nil_append, listShuffle_cons_cons, listShuffle_nil_left,
          listShuffle_nil_right, List.map_singleton, List.cons_append]
        exact List.Perm.swap [d, c] [c, d] []
      | cons e y ihy =>
        have h1 := (List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_left, List.map_singleton] at h1 ⊢
        rw [h1]
        simp only [List.map_cons, List.map_map, Function.comp_def, List.cons_append,
          ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
    | cons e x ihx =>
      induction y with
      | nil =>
        have h1 := ((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
          listShuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
      | cons f y ihy =>
        have h1 := ((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.cons_append, listShuffle_cons_cons, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add]
        abel
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (hconcat u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [listShuffle_cons_cons]
      have hA : List.Perm ((listShuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((listShuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((listShuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((listShuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using ihv.map (b :: ·)
      exact h1.trans (hA.append hB)

private lemma indexStuffle_reverse_perm (u v : List ℕ+) :
    List.Perm ((indexStuffle u v).map List.reverse) (indexStuffle u.reverse v.reverse) := by
  have hconcat (x y : List ℕ+) (c d : ℕ+) :
      List.Perm (indexStuffle (x ++ [c]) (y ++ [d]))
        ((indexStuffle x (y ++ [d])).map (· ++ [c]) ++
          (indexStuffle (x ++ [c]) y).map (· ++ [d]) ++
          (indexStuffle x y).map (· ++ [c + d])) := by
    induction x generalizing y with
    | nil =>
      induction y with
      | nil =>
        simp only [List.nil_append, indexStuffle_cons_cons, indexStuffle_nil_left,
          indexStuffle_nil_right, List.map_singleton, List.cons_append]
        exact List.Perm.swap [d, c] [c, d] [[c + d]]
      | cons e y ihy =>
        have h1 := ((List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))).append
          (List.Perm.refl [(c + e) :: (y ++ [d])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons,
          indexStuffle_nil_left, List.map_singleton] at h1 ⊢
        rw [h1]
        simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def,
          List.cons_append, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
    | cons e x ihx =>
      induction y with
      | nil =>
        have h1 := (((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])).append
          (List.Perm.refl [(e + d) :: (x ++ [c])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons,
          indexStuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
      | cons f y ihy =>
        have h1 := (((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))).append
          ((ihx y).map ((e + f) :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.cons_append, indexStuffle_cons_cons, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add]
        abel
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (hconcat u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [indexStuffle_cons_cons]
      have hA : List.Perm ((indexStuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((indexStuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((indexStuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((indexStuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using ihv.map (b :: ·)
      have hC : List.Perm ((indexStuffle u v).map fun x ↦ (a + b) :: x.reverse)
          ((indexStuffle u.reverse v.reverse).map ((a + b) :: ·)) := by
        simpa only [List.map_map, Function.comp_def] using (ihu v).map ((a + b) :: ·)
      exact h1.trans ((hA.append hB).append hC)

private lemma toList_of_x_pow (k : ℕ) :
    (FreeMonoid.of HoffmanLetter.x ^ k).toList = List.replicate k .x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]
    rfl

private lemma ofList_reverse_wordYToX (u : List ℕ+) :
    FreeMonoid.ofList (wordYToX u).reverse = hoffmanWordOfIndex (u.reverse.map PNat.val) := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    apply FreeMonoid.ext
    have hih := congrArg FreeMonoid.toList ih
    simp only [wordYToX_cons, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.map_append, List.map_singleton, hoffmanWordOfIndex_append, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_nil, mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      toList_of_x_pow, List.append_assoc, List.singleton_append]
    exact congrArg (fun l ↦ l ++ .y :: List.replicate ((k : ℕ) - 1) .x) hih

private lemma hoffmanWordOfIndex_replicate_one (b : ℕ) :
    hoffmanWordOfIndex (List.replicate b 1) = FreeMonoid.of .y ^ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.replicate_succ, hoffmanWordOfIndex_cons, Nat.sub_self, pow_zero, mul_one, ih,
      pow_succ']

private lemma split_leading_ones (u : List ℕ+) :
    ∃ (m : ℕ) (v : List ℕ+), u = List.replicate m 1 ++ v ∧
      (∀ a v', v = a :: v' → 2 ≤ (a : ℕ)) := by
  induction u with
  | nil => exact ⟨0, [], rfl, fun _ _ h ↦ by cases h⟩
  | cons a u ih =>
    by_cases ha : a = 1
    · subst ha
      rcases ih with ⟨m, v, huv, hv⟩
      exact ⟨m + 1, v, by rw [List.replicate_succ, List.cons_append, huv], hv⟩
    · refine ⟨0, a :: u, rfl, fun b v' h ↦ ?_⟩
      injection h with h1 _
      subst h1
      have hpos : 1 ≤ (a : ℕ) := a.pos
      have hne : (a : ℕ) ≠ 1 := fun h1 ↦ ha (PNat.eq h1)
      omega

private lemma isHoffmanZeroWord_of_head_ge_two {v : List ℕ+}
    (hv : ∀ a v', v = a :: v' → 2 ≤ (a : ℕ)) :
    IsHoffmanZeroWord (hoffmanWordOfIndex (v.reverse.map PNat.val)) := by
  cases v with
  | nil => exact Or.inl rfl
  | cons a v' =>
    have ha2 : 2 ≤ (a : ℕ) := hv a v' rfl
    have hpos : 0 < (a : ℕ) - 1 := by omega
    right
    refine ⟨?_, ?_⟩
    · have h1 : IsHoffmanOneWord (hoffmanWordOfIndex ((a :: v').reverse.map PNat.val)) :=
        isHoffmanOneWord_wordOfIndex _
      rcases h1 with hnil | hhead
      · exfalso
        have hlen := congrArg (fun w : HoffmanWord ↦ w.toList.length) hnil
        simp only [List.reverse_cons, List.map_append, List.map_singleton,
          hoffmanWordOfIndex_append, hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one,
          FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_one,
          List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      · exact hhead
    · simp only [List.reverse_cons, List.map_append, List.map_singleton,
        hoffmanWordOfIndex_append, hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one,
        FreeMonoid.toList_mul, FreeMonoid.toList_of, toList_of_x_pow]
      have hrep_ne : List.replicate ((a : ℕ) - 1) HoffmanLetter.x ≠ [] := by
        simp [Nat.ne_of_gt hpos]
      rw [List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_append_of_ne_nil _ hrep_ne]
      obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) - 1 = k + 1 := ⟨(a : ℕ) - 2, by omega⟩
      rw [hk, List.replicate_succ', List.getLast?_concat]

private noncomputable def ofOnePowerSeries {R : Type*} [CommRing R] (P : PowerSeries R) :
    WordPowerSeries ℕ+ R where
  coeff u := if u = List.replicate u.length (1 : ℕ+) then PowerSeries.coeff u.length P else 0

private lemma coeff_ofOnePowerSeries {R : Type*} [CommRing R] (P : PowerSeries R) (u : List ℕ+) :
    (ofOnePowerSeries P).coeff u =
      if u = List.replicate u.length (1 : ℕ+) then PowerSeries.coeff u.length P else 0 := rfl

private lemma ofOnePowerSeries_one {R : Type*} [CommRing R] :
    ofOnePowerSeries (1 : PowerSeries R) = (1 : WordPowerSeries ℕ+ R) := by
  ext u
  rw [coeff_ofOnePowerSeries, WordPowerSeries.coeff_one]
  cases u with
  | nil => simp
  | cons a u =>
    simp only [List.length_cons, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      List.cons_ne_nil]
    split_ifs <;> rfl

private lemma eq_replicate_take_drop {u : List ℕ+} (i : Fin (u.length + 1)) :
    (u.take i = List.replicate (u.take i).length (1 : ℕ+) ∧
      u.drop i = List.replicate (u.drop i).length (1 : ℕ+)) ↔
      u = List.replicate u.length (1 : ℕ+) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hcat : u = List.replicate ((u.take i).length + (u.drop i).length) (1 : ℕ+) := by
      rw [List.replicate_add, ← h1, ← h2, List.take_append_drop]
    rw [hcat, List.length_replicate]
  · intro hu
    have hall : ∀ c ∈ u, c = (1 : ℕ+) := fun c hc ↦ by
      rw [hu] at hc; exact List.eq_of_mem_replicate hc
    exact ⟨List.eq_replicate_length.mpr fun c hc ↦ hall c (List.mem_of_mem_take hc),
      List.eq_replicate_length.mpr fun c hc ↦ hall c (List.mem_of_mem_drop hc)⟩

private lemma ofOnePowerSeries_mul {R : Type*} [CommRing R] (P Q : PowerSeries R) :
    ofOnePowerSeries (P * Q) = ofOnePowerSeries P * ofOnePowerSeries Q := by
  ext u
  rw [coeff_ofOnePowerSeries, WordPowerSeries.coeff_mul]
  by_cases hu : u = List.replicate u.length (1 : ℕ+)
  · rw [ite_eq_left hu, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a P * PowerSeries.coeff b Q)]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ofOnePowerSeries P).coeff (u.take k) *
      (ofOnePowerSeries Q).coeff (u.drop k))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ u.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htd := (eq_replicate_take_drop ⟨k, Finset.mem_range.mp hk⟩).mpr hu
    rw [coeff_ofOnePowerSeries, coeff_ofOnePowerSeries, ite_eq_left htd.1, ite_eq_left htd.2,
      List.length_take_of_le hk_le, List.length_drop]
  · rw [ite_eq_right hu]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ (u.take i = List.replicate (u.take i).length (1 : ℕ+) ∧
        u.drop i = List.replicate (u.drop i).length (1 : ℕ+)) :=
      fun h ↦ hu ((eq_replicate_take_drop i).mp h)
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [coeff_ofOnePowerSeries, ite_eq_right h1, zero_mul]
    · rw [coeff_ofOnePowerSeries Q, ite_eq_right h2, mul_zero]

private lemma ofOnePowerSeries_pow {R : Type*} [CommRing R] (P : PowerSeries R) (n : ℕ) :
    ofOnePowerSeries (P ^ n) = (ofOnePowerSeries P) ^ n := by
  induction n with
  | zero => exact ofOnePowerSeries_one
  | succ n ih => rw [pow_succ, pow_succ, ofOnePowerSeries_mul, ih]

private lemma coeff_pow_eq_zero_of_lt_of_constantCoeff_zero {R : Type*} [CommRing R]
    {P : PowerSeries R} (hP : PowerSeries.constantCoeff P = 0) :
    ∀ {d b : ℕ}, b < d → PowerSeries.coeff b (P ^ d) = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | d + 1, b, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt_of_constantCoeff_zero hP (by omega), zero_mul]

private lemma coeff_exp_subst_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {P : PowerSeries R} (hP : PowerSeries.constantCoeff P = 0) (b : ℕ) :
    PowerSeries.coeff b ((PowerSeries.exp R).subst P) =
      ∑ n ∈ Finset.range (b + 1), (n.factorial : ℚ)⁻¹ • PowerSeries.coeff b (P ^ n) := by
  have hsub : PowerSeries.HasSubst P := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  rw [PowerSeries.coeff_subst' hsub]
  have hzero : ∀ d : ℕ, d ∉ Finset.range (b + 1) →
      PowerSeries.coeff d (PowerSeries.exp R) • PowerSeries.coeff b (P ^ d) = 0 := fun d hd ↦ by
    have hlt : b < d := by rw [Finset.mem_range] at hd; omega
    rw [coeff_pow_eq_zero_of_lt_of_constantCoeff_zero hP hlt, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ fun d hd ↦ by
    by_contra hnot; exact hd (hzero d hnot)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PowerSeries.coeff_exp, smul_eq_mul, Algebra.smul_def,
    ← RingHom.map_rat_algebraMap (algebraMap ℚ R)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]

private lemma expSeries_ofOnePowerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    {P : PowerSeries R} (hP : PowerSeries.constantCoeff P = 0) :
    WordPowerSeries.expSeries (ofOnePowerSeries P) =
      ofOnePowerSeries ((PowerSeries.exp R).subst P) := by
  ext u
  rw [WordPowerSeries.coeff_expSeries, coeff_ofOnePowerSeries]
  by_cases hu : u = List.replicate u.length (1 : ℕ+)
  · rw [ite_eq_left hu, coeff_exp_subst_eq_sum hP]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← ofOnePowerSeries_pow, coeff_ofOnePowerSeries, ite_eq_left hu]
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [← ofOnePowerSeries_pow, coeff_ofOnePowerSeries, ite_eq_right hu, smul_zero]

end ReversalHelpers

/-! ### Section 3: Analytic MZV Generating Series and Real Point in $\mathsf{DM}_1(\mathbb{R})$ -/

section AnalyticMZVPoint

/-- The shuffle-regularized multiple zeta value generating series over `mzvSubalgebra`,
with word coefficient $\zeta^{\mathrm{sh}}(\mathrm{rev}(w))$. -/
noncomputable def mzvSubalgebraSeries : DoubleShuffleSeries mzvSubalgebra where
  coeff w := shuffleReg (MonoidAlgebra.single (FreeMonoid.ofList w.reverse) 1)

@[simp]
lemma coeff_mzvSubalgebraSeries (w : List HoffmanLetter) :
    mzvSubalgebraSeries.coeff w =
      shuffleReg (MonoidAlgebra.single (FreeMonoid.ofList w.reverse) 1) := by
  rw [mzvSubalgebraSeries]

private lemma isShuffleGrouplike_mzvSubalgebraSeries :
    IsShuffleGrouplike mzvSubalgebraSeries := by
  refine ⟨by rw [coeff_mzvSubalgebraSeries]; exact shuffleReg_one, fun u v ↦ ?_⟩
  rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map]
  have hperm := listShuffle_reverse_perm u v
  have hsum :
      ((listShuffle u v).map
          ((shufflePairing mzvSubalgebraSeries) ∘ ShuffleAlgebra.ofWord)).sum =
        ((listShuffle u.reverse v.reverse).map (fun w ↦
          shuffleReg (MonoidAlgebra.single (FreeMonoid.ofList w) 1))).sum := by
    have h1 : (listShuffle u v).map
          ((shufflePairing mzvSubalgebraSeries) ∘ ShuffleAlgebra.ofWord) =
        ((listShuffle u v).map List.reverse).map
          (fun w ↦ shuffleReg (MonoidAlgebra.single (FreeMonoid.ofList w) 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun w _ ↦ ?_
      simp only [Function.comp_apply, shufflePairing_ofWord, coeff_mzvSubalgebraSeries]
    rw [h1]
    exact (hperm.map _).sum_eq
  have hsum2 :
      ((listShuffle u.reverse v.reverse).map (fun w ↦
          shuffleReg (MonoidAlgebra.single (FreeMonoid.ofList w) 1))).sum =
        shuffleReg (((listShuffle u.reverse v.reverse).map
          (fun w ↦ MonoidAlgebra.single (FreeMonoid.ofList w) (1 : ℚ))).sum) := by
    rw [map_list_sum, List.map_map]; rfl
  have hsh : ((listShuffle u.reverse v.reverse).map
      fun w ↦ MonoidAlgebra.single (FreeMonoid.ofList w) (1 : ℚ)).sum =
      hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.ofList u.reverse) 1)
        (MonoidAlgebra.single (FreeMonoid.ofList v.reverse) 1) := by
    rw [hoffmanShuffle_single, mul_one, one_smul, wordShuffle_def, List.map_map]
    rfl
  rw [hsum, hsum2, hsh, shuffleReg_shuffle, coeff_mzvSubalgebraSeries, coeff_mzvSubalgebraSeries]

private lemma corrLogSeries_mzvSubalgebraSeries :
    corrLogSeries mzvSubalgebraSeries = ofOnePowerSeries harmonicRegZetaSeries := by
  ext u
  rw [coeff_corrLogSeries, coeff_ofOnePowerSeries, coeff_harmonicRegZetaSeries]
  by_cases hu : u = List.replicate u.length (1 : ℕ+)
  · by_cases h2 : 2 ≤ u.length
    · rw [ite_eq_left ⟨hu, h2⟩, ite_eq_left hu, ite_eq_left h2,
        Algebra.smul_def, coeff_projY, coeff_mzvSubalgebraSeries, ofList_reverse_wordYToX]
      congr 1
      have hpos : 0 < u.length := by omega
      have hlen : (Nat.toPNat' u.length : ℕ) = u.length := by
        rw [Nat.toPNat'_coe, ite_eq_left hpos]
      have hw0 : IsHoffmanZeroWord (hoffmanWordOfIndex [u.length]) := by
        have h := isHoffmanZeroWord_of_head_ge_two (v := [Nat.toPNat' u.length]) fun a v' heq ↦ by
          injection heq with h1 _; subst h1; omega
        simpa [hlen] using h
      have hmem : MonoidAlgebra.single (hoffmanWordOfIndex [u.length]) (1 : ℚ) ∈ HoffmanZero :=
        single_mem_hoffmanZero hw0 1
      rw [List.reverse_singleton, List.map_singleton, hlen,
        shuffleReg_of_mem_hoffmanZero hmem, ← harmonicReg_of_mem_hoffmanZero hmem,
        harmonicRegList_def,
        ite_eq_left (by intro c hc; simp only [List.mem_singleton] at hc; omega)]
    · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_left hu, ite_eq_right h2]
  · rw [ite_eq_right (fun h ↦ hu h.1), ite_eq_right hu]

private lemma corrFactor_mzvSubalgebraSeries :
    corrFactor mzvSubalgebraSeries =
      ofOnePowerSeries (PowerSeries.mk fun n ↦ harmonicRegList (List.replicate n 1)) := by
  rw [corrFactor_def, corrLogSeries_mzvSubalgebraSeries,
    expSeries_ofOnePowerSeries constantCoeff_harmonicRegZetaSeries,
    powerSeries_harmonicRegList_replicate_one]

private lemma phiStar_mzvSubalgebraSeries_coeff (u : List ℕ+) :
    (phiStar mzvSubalgebraSeries).coeff u =
      harmonicReg (MonoidAlgebra.single (hoffmanWordOfIndex (u.reverse.map PNat.val)) 1) := by
  rcases split_leading_ones u with ⟨m, v, rfl, hv⟩
  let u0 : HoffmanAlgebra := MonoidAlgebra.single (hoffmanWordOfIndex (v.reverse.map PNat.val)) 1
  have hu0 : u0 ∈ HoffmanZero :=
    single_mem_hoffmanZero (isHoffmanZeroWord_of_head_ge_two hv) 1
  have hword_pow : ∀ k : ℕ,
      MonoidAlgebra.single
        (hoffmanWordOfIndex ((List.replicate k (1 : ℕ+) ++ v).reverse.map PNat.val)) (1 : ℚ) =
        u0 * hoffmanY ^ k := fun k ↦ by
    have hrep_map : (List.replicate k (1 : ℕ+)).map PNat.val = List.replicate k 1 := by
      simp [List.map_replicate]
    rw [List.reverse_append, List.reverse_replicate, List.map_append, hrep_map,
      hoffmanWordOfIndex_append, hoffmanWordOfIndex_replicate_one, hoffmanY_def,
      MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, one_mul]
  rw [hword_pow m, harmonicReg_eq_sum_shuffleReg_mul_replicate_one hu0 m,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ shuffleReg (u0 * hoffmanY ^ a) * harmonicRegList (List.replicate b 1))]
  rw [phiStar_def, WordPowerSeries.coeff_mul, corrFactor_mzvSubalgebraSeries]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    (ofOnePowerSeries (PowerSeries.mk fun n ↦ harmonicRegList (List.replicate n 1))).coeff
      (List.take i (List.replicate m 1 ++ v)) *
    (projY mzvSubalgebraSeries).coeff (List.drop i (List.replicate m 1 ++ v)))]
  have hlen_le : m + 1 ≤ (List.replicate m (1 : ℕ+) ++ v).length + 1 := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [← Finset.sum_subset (Finset.range_mono hlen_le)]
  · rw [← Finset.sum_range_reflect (fun i ↦
      shuffleReg (u0 * hoffmanY ^ i) * harmonicRegList (List.replicate (m - i) 1)) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htake : (List.replicate m (1 : ℕ+) ++ v).take i = List.replicate i 1 := by
      rw [List.take_append_of_le_length (by simp [hi_le]), List.take_replicate,
        Nat.min_eq_left hi_le]
    have hdrop : (List.replicate m (1 : ℕ+) ++ v).drop i = List.replicate (m - i) 1 ++ v := by
      rw [List.drop_append_of_le_length (by simp [hi_le]), List.drop_replicate]
    rw [htake, hdrop, coeff_ofOnePowerSeries, List.length_replicate, ite_eq_left rfl,
      PowerSeries.coeff_mk, coeff_projY, coeff_mzvSubalgebraSeries, ofList_reverse_wordYToX,
      hword_pow (m - i)]
    have hsub : m + 1 - 1 - i = m - i := by omega
    have hsub2 : m - (m - i) = i := by omega
    rw [hsub, hsub2, mul_comm]
  · intro i hi hnot
    have him : m < i := by rw [Finset.mem_range] at hi hnot; omega
    have htake_not : (List.replicate m (1 : ℕ+) ++ v).take i ≠
        List.replicate ((List.replicate m (1 : ℕ+) ++ v).take i).length (1 : ℕ+) := by
      intro heq
      cases hv_eq : v with
      | nil =>
        rw [hv_eq, List.append_nil, List.length_replicate] at hi
        rw [Finset.mem_range] at hi
        omega
      | cons a v' =>
        have ha2 : 2 ≤ (a : ℕ) := hv a v' hv_eq
        have hmem : a ∈ (List.replicate m (1 : ℕ+) ++ (a :: v')).take i := by
          rw [List.take_append, List.length_replicate]
          refine List.mem_append_right _ ?_
          have hpos : 0 < i - m := by omega
          obtain ⟨j, hj⟩ : ∃ j, i - m = j + 1 := ⟨i - m - 1, by omega⟩
          rw [hj, List.take_succ_cons]
          exact List.mem_cons_self
        rw [← hv_eq, heq] at hmem
        have ha1 : a = 1 := List.eq_of_mem_replicate hmem
        rw [ha1, PNat.one_coe] at ha2
        omega
    rw [coeff_ofOnePowerSeries, ite_eq_right htake_not, zero_mul]

private lemma isStuffleGrouplike_phiStar_mzvSubalgebraSeries :
    IsStuffleGrouplike (phiStar mzvSubalgebraSeries) := by
  refine ⟨by rw [phiStar_mzvSubalgebraSeries_coeff]; exact harmonicReg_one, fun u v ↦ ?_⟩
  rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map]
  have hperm := indexStuffle_reverse_perm u v
  have hsum :
      ((indexStuffle u v).map
          ((stufflePairing (phiStar mzvSubalgebraSeries)) ∘ StuffleAlgebra.ofWord)).sum =
        ((indexStuffle u.reverse v.reverse).map (fun w ↦
          harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv w).1 1))).sum := by
    have h1 : (indexStuffle u v).map
          ((stufflePairing (phiStar mzvSubalgebraSeries)) ∘ StuffleAlgebra.ofWord) =
        ((indexStuffle u v).map List.reverse).map
          (fun w ↦ harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv w).1 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun w _ ↦ ?_
      simp only [Function.comp_apply, stufflePairing_ofWord, phiStar_mzvSubalgebraSeries_coeff]
      rfl
    rw [h1]
    exact (hperm.map _).sum_eq
  have hsum2 :
      ((indexStuffle u.reverse v.reverse).map (fun w ↦
          harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv w).1 1))).sum =
        harmonicReg (((indexStuffle u.reverse v.reverse).map
          (fun w ↦ MonoidAlgebra.single (hoffmanPosIndexEquiv w).1 (1 : ℚ))).sum) := by
    rw [map_list_sum, List.map_map]; rfl
  rw [hsum, hsum2]
  have hst : ((indexStuffle u.reverse v.reverse).map
      fun w ↦ MonoidAlgebra.single (hoffmanPosIndexEquiv w).1 (1 : ℚ)).sum =
      hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv u.reverse).1 1)
        (MonoidAlgebra.single (hoffmanPosIndexEquiv v.reverse).1 1) := by
    rw [hoffmanStuffle_single, mul_one, one_smul,
      wordStuffle_of_isHoffmanOneWord (hoffmanPosIndexEquiv u.reverse).2
        (hoffmanPosIndexEquiv v.reverse).2,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, List.map_map]
    rfl
  rw [hst, harmonicReg_stuffle (single_mem_hoffmanOne (hoffmanPosIndexEquiv u.reverse).2 1)
    (single_mem_hoffmanOne (hoffmanPosIndexEquiv v.reverse).2 1),
    phiStar_mzvSubalgebraSeries_coeff, phiStar_mzvSubalgebraSeries_coeff]
  rfl

/-- The shuffle-regularized MZV series `mzvSubalgebraSeries` belongs to
$\mathsf{DM}_{\zeta^*(2)}(\mathcal{Z})$. -/
theorem isInDMLambda_mzvSubalgebraSeries :
    IsInDMLambda (harmonicRegList [2]) mzvSubalgebraSeries := by
  refine ⟨⟨?_, ?_, isShuffleGrouplike_mzvSubalgebraSeries,
    isStuffleGrouplike_phiStar_mzvSubalgebraSeries⟩, ?_⟩
  · rw [coeff_mzvSubalgebraSeries]; exact shuffleReg_hoffmanX
  · rw [coeff_mzvSubalgebraSeries]; exact shuffleReg_hoffmanY
  · have hw0 : IsHoffmanZeroWord (hoffmanWordOfIndex [2]) :=
      isHoffmanZeroWord_of_head_ge_two (v := [2]) fun a v' heq ↦ by
        injection heq with h1 _; subst h1; decide
    have hmem : MonoidAlgebra.single (hoffmanWordOfIndex [2]) (1 : ℚ) ∈ HoffmanZero :=
      single_mem_hoffmanZero hw0 1
    have hrev : FreeMonoid.ofList ([HoffmanLetter.x, .y]).reverse = hoffmanWordOfIndex [2] := by
      decide
    rw [coeff_mzvSubalgebraSeries, hrev, shuffleReg_of_mem_hoffmanZero hmem,
      ← harmonicReg_of_mem_hoffmanZero hmem, harmonicRegList_def,
      ite_eq_left (by intro c hc; simp only [List.mem_singleton] at hc; omega)]

/-- The real analytic MZV generating series $\Phi_{\mathrm{MZV}} \in \mathbb{R}\langle\langle
x, y \rangle\rangle$. -/
noncomputable def mzvDoubleShuffleSeries : DoubleShuffleSeries ℝ :=
  WordPowerSeries.mapAlgHom mzvSubalgebra.val mzvSubalgebraSeries

/-- The real analytic MZV generating series belongs to
$\mathsf{DM}_{\pi^2 / 6}(\mathbb{R})$. -/
theorem isInDMLambda_mzvDoubleShuffleSeries :
    IsInDMLambda (Real.pi ^ 2 / 6) mzvDoubleShuffleSeries := by
  have h := isInDMLambda_mzvSubalgebraSeries.mapAlgHom mzvSubalgebra.val
  have h2 : (mzvSubalgebra.val (harmonicRegList [2]) : ℝ) = Real.pi ^ 2 / 6 := by
    change ((harmonicRegList [2] : mzvSubalgebra) : ℝ) = Real.pi ^ 2 / 6
    rw [coe_harmonicRegList_of_admissible (by simp) (by simp), mzv_two]
  rwa [h2] at h

/-- Existence of a real point $\Phi_1 \in \mathsf{DM}_1(\mathbb{R})$, obtained by rescaling
$\Phi_{\mathrm{MZV}} \in \mathsf{DM}_{\pi^2 / 6}(\mathbb{R})$ by $\sqrt{6} / \pi$. -/
theorem exists_isInDMLambda_real_one :
    ∃ Φ : DoubleShuffleSeries ℝ, IsInDMLambda (1 : ℝ) Φ := by
  let t : ℝ := Real.sqrt 6 / Real.pi
  refine ⟨scaleSeries t mzvDoubleShuffleSeries, ?_⟩
  have h := isInDMLambda_scaleSeries t isInDMLambda_mzvDoubleShuffleSeries
  have ht2 : t ^ 2 * (Real.pi ^ 2 / 6) = 1 := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rwa [ht2] at h

end AnalyticMZVPoint

end PaperLib.MultipleZeta
