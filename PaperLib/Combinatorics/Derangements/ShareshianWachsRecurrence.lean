module

public import PaperLib.Combinatorics.Derangements.ShareshianWachsBridge
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The Shareshian--Wachs $(q, t)$-Eulerian Recurrence

This module proves the Shareshian--Wachs recurrence for the $(q, t)$-Eulerian polynomials over
arbitrary commutative semirings under standard Lean axioms, by specializing the Barred-Lyndon /
transfer-matrix generating-function identity `Equiv.Perm.one_sub_sum_Icc_mul_permWordPairSeries` at
reversed $q$-power weights and comparing coefficients modulo $q^{d + 1}$.

## Main declarations

* `Equiv.Perm.sum_finsuppAntidiag_pow_rev`: specialization of the complete homogeneous sum at
  $x_a = q^{M - 1 - a}$ to the Gaussian $q$-binomial coefficient $\binom{M + m - 1}{m}_q$.
* `Equiv.Perm.coeff_swHomogSeries_pow_rev`: coefficient evaluation of `Matrix.swHomogSeries` at
  $x_a = q^{M - 1 - a}$.
* `Equiv.Perm.coeff_permWordPairSeries_pow_rev`: coefficient evaluation of
  `Equiv.Perm.permWordPairSeries` at $x_a = q^{M - 1 - a}$ for $k \le M$.
* `Equiv.Perm.qBinom_mul_prod_Icc_one_sub`, `Equiv.Perm.prod_Icc_one_sub_eq_qBinom_mul`:
  characteristic-free $(q; q)_m$-factorizations of Gaussian $q$-binomial coefficients.
* `Equiv.Perm.shareshianWachs_qEulerianPoly_rec_aux`: the Shareshian--Wachs recurrence over any
  commutative semiring.
-/

public section

namespace Equiv.Perm

open scoped Polynomial

/-! ### 1. Complete Homogeneous Series at Reversed $q$-Power Weights -/

section HomogPowRev

private lemma sum_finsuppAntidiag_pow_rev_succ {A : Type*} [CommSemiring A] (q : A) :
    ∀ (r m : ℕ),
      (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 1))) m,
          ∏ a : Fin (r + 1), (q ^ (r - a.val)) ^ l a) =
        QAnalogue.qBinom q (r + m) m
  | 0, m => by
    have hcard : Finset.finsuppAntidiag (Finset.univ : Finset (Fin 1)) m =
        {Finsupp.single (0 : Fin 1) m} := by
      ext l
      simp only [Finset.mem_finsuppAntidiag, Finset.mem_singleton]
      constructor
      · intro ⟨hsum, _⟩
        have hl0 : l 0 = m := by simpa using hsum
        refine Finsupp.ext fun a ↦ ?_
        fin_cases a
        simp [hl0]
      · rintro rfl
        exact ⟨by simp, Finset.subset_univ _⟩
    rw [hcard, Finset.sum_singleton]
    simp
  | r + 1, 0 => by
    rw [Finset.finsuppAntidiag_zero, Finset.sum_singleton]
    simp
  | r + 1, m + 1 => by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 2))) (m + 1)) (fun l ↦ l 0 = 0)]
    have h1 :
        (∑ l ∈ (Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 2))) (m + 1)).filter
              (fun l ↦ l 0 = 0),
            ∏ a : Fin (r + 2), (q ^ (r + 1 - a.val)) ^ l a) =
          QAnalogue.qBinom q (r + (m + 1)) (m + 1) := by
      rw [← sum_finsuppAntidiag_pow_rev_succ q r (m + 1)]
      refine Finset.sum_bij
        (fun l _ ↦ Finsupp.onFinset Finset.univ (fun a : Fin (r + 1) ↦ l a.succ)
          (fun _ _ ↦ Finset.mem_univ _))
        (fun l hl ↦ ?_) ?_ ?_ ?_
      · obtain ⟨hlm, hl0⟩ := Finset.mem_filter.mp hl
        rw [Finset.mem_finsuppAntidiag] at hlm ⊢
        refine ⟨?_, Finsupp.support_onFinset_subset⟩
        have hsum : ∑ a : Fin (r + 2), l a = m + 1 := by simpa using hlm.1
        rw [Fin.sum_univ_succ, hl0, zero_add] at hsum
        simpa using hsum
      · intro l₁ hl₁ l₂ hl₂ heq
        have hl₁0 := (Finset.mem_filter.mp hl₁).2
        have hl₂0 := (Finset.mem_filter.mp hl₂).2
        ext a
        refine Fin.cases (hl₁0.trans hl₂0.symm) (fun b ↦ ?_) a
        have hb := DFunLike.congr_fun heq b
        simpa using hb
      · intro l' hl'
        rw [Finset.mem_finsuppAntidiag] at hl'
        let l : Fin (r + 2) →₀ ℕ :=
          Finsupp.onFinset Finset.univ (Fin.cases 0 l') (fun _ _ ↦ Finset.mem_univ _)
        refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_,
            Finsupp.support_onFinset_subset⟩, by simp [l]⟩, ?_⟩
        · have hsum : ∑ a : Fin (r + 1), l' a = m + 1 := by simpa using hl'.1
          simpa [l, Fin.sum_univ_succ] using hsum
        · ext b
          simp [l]
      · intro l hl
        have hl0 := (Finset.mem_filter.mp hl).2
        rw [Fin.prod_univ_succ, hl0, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        simp
    have h2 :
        (∑ l ∈ (Finset.finsuppAntidiag (Finset.univ : Finset (Fin (r + 2))) (m + 1)).filter
              (fun l ↦ ¬ l 0 = 0),
            ∏ a : Fin (r + 2), (q ^ (r + 1 - a.val)) ^ l a) =
          q ^ (r + 1) * QAnalogue.qBinom q ((r + 1) + m) m := by
      rw [← sum_finsuppAntidiag_pow_rev_succ q (r + 1) m, Finset.mul_sum]
      refine Finset.sum_bij
        (fun l _ ↦ Finsupp.onFinset Finset.univ
          (fun a : Fin (r + 2) ↦ if a = 0 then l 0 - 1 else l a)
          (fun _ _ ↦ Finset.mem_univ _))
        (fun l hl ↦ ?_) ?_ ?_ ?_
      · obtain ⟨hlm, hl0⟩ := Finset.mem_filter.mp hl
        rw [Finset.mem_finsuppAntidiag] at hlm ⊢
        refine ⟨?_, Finsupp.support_onFinset_subset⟩
        have hsum : ∑ a : Fin (r + 2), l a = m + 1 := by simpa using hlm.1
        rw [Fin.sum_univ_succ] at hsum
        change ∑ a : Fin (r + 2), Finsupp.onFinset Finset.univ
            (fun a ↦ if a = 0 then l 0 - 1 else l a) _ a = m
        rw [Fin.sum_univ_succ]
        simp only [Finsupp.onFinset_apply, ↓reduceIte, Fin.succ_ne_zero]
        omega
      · intro l₁ hl₁ l₂ hl₂ heq
        have hl₁0 := (Finset.mem_filter.mp hl₁).2
        have hl₂0 := (Finset.mem_filter.mp hl₂).2
        ext a
        by_cases ha : a = 0
        · subst ha
          have h0 := DFunLike.congr_fun heq 0
          simp only [Finsupp.onFinset_apply, ↓reduceIte] at h0
          omega
        · have ha' := DFunLike.congr_fun heq a
          simpa [ha] using ha'
      · intro l' hl'
        rw [Finset.mem_finsuppAntidiag] at hl'
        let l : Fin (r + 2) →₀ ℕ :=
          Finsupp.onFinset Finset.univ (fun a : Fin (r + 2) ↦ if a = 0 then l' 0 + 1 else l' a)
            (fun _ _ ↦ Finset.mem_univ _)
        refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_,
            Finsupp.support_onFinset_subset⟩, by simp [l]⟩, ?_⟩
        · have hsum : ∑ a : Fin (r + 2), l' a = m := by simpa using hl'.1
          rw [Fin.sum_univ_succ] at hsum
          change ∑ a : Fin (r + 2), l a = m + 1
          rw [Fin.sum_univ_succ]
          simp only [l, Finsupp.onFinset_apply, ↓reduceIte, Fin.succ_ne_zero]
          omega
        · ext a
          by_cases ha : a = 0 <;> simp [l, ha]
      · intro l hl
        have hl0 : l 0 ≠ 0 := (Finset.mem_filter.mp hl).2
        rw [Fin.prod_univ_succ]
        conv_rhs => rw [Fin.prod_univ_succ]
        have hpow : (q ^ (r + 1 - (0 : Fin (r + 2)).val)) ^ l 0 =
            q ^ (r + 1) * (q ^ (r + 1 - (0 : Fin (r + 2)).val)) ^ (l 0 - 1) := by
          have hl1 : 1 ≤ l 0 := Nat.pos_of_ne_zero hl0
          simp only [Fin.val_zero, Nat.sub_zero]
          conv_lhs => rw [show l 0 = (l 0 - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, mul_assoc]
        refine congrArg₂ (· * ·) rfl
          (congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun b _ ↦ by simp [Fin.succ_ne_zero]))
    rw [h1, h2]
    have hqb := QAnalogue.qBinom_succ_succ' q (r + m + 1) m
    rw [show (r + m + 1) - m = r + 1 by omega] at hqb
    rw [show r + 1 + (m + 1) = r + m + 2 by omega,
      show r + (m + 1) = r + m + 1 by omega,
      show r + 1 + m = r + m + 1 by omega]
    exact hqb.symm

/-- Reversed $q$-power complete homogeneous sum evaluated as a Gaussian $q$-binomial
coefficient. -/
theorem sum_finsuppAntidiag_pow_rev {A : Type*} [CommSemiring A] (q : A) {M : ℕ} (hM : 1 ≤ M)
    (m : ℕ) :
    (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin M)) m,
        ∏ a : Fin M, (q ^ (M - 1 - a.val)) ^ l a) =
      QAnalogue.qBinom q (M + m - 1) m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simpa using sum_finsuppAntidiag_pow_rev_succ q r m

/-- Coefficient of `Matrix.swHomogSeries` at reversed $q$-power weights `x a = q ^ (M - 1 - a)`. -/
theorem coeff_swHomogSeries_pow_rev {A : Type*} [CommRing A] (q : A) {M : ℕ} (hM : 1 ≤ M)
    (m : ℕ) :
    PowerSeries.coeff m (Matrix.swHomogSeries (fun a : Fin M ↦ q ^ (M - 1 - a.val))) =
      QAnalogue.qBinom q (M + m - 1) m := by
  rw [Matrix.coeff_swHomogSeries, sum_finsuppAntidiag_pow_rev q hM m]

end HomogPowRev

/-! ### 2. Weak-`dex` Word Bijection and `permWordPairSeries` Coefficients -/

section PermWordSeriesPowRev

private lemma dexSet_card_lt_of_le {k M : ℕ} (hkM : k ≤ M) (hM : 1 ≤ M) (σ : Perm (Fin k)) :
    σ.dexSet.card < M := by
  rcases k with _ | k'
  · simp only [dexSet_zero, Finset.card_empty]
    omega
  · have hsub : σ.dexSet ⊆ (Finset.univ : Finset (Fin (k' + 1))).erase (Fin.last k') := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h ↦ not_mem_dexSet_last σ (h ▸ hj), Finset.mem_univ j⟩
    have hcard : σ.dexSet.card ≤ k' :=
      (Finset.card_le_card hsub).trans_eq (by simp)
    omega

private def dexTailCount {k : ℕ} (σ : Perm (Fin k)) (i : Fin k) : ℕ :=
  (σ.dexSet.filter fun j ↦ i ≤ j).card

private lemma dexTailCount_le_card {k : ℕ} (σ : Perm (Fin k)) (i : Fin k) :
    dexTailCount σ i ≤ σ.dexSet.card :=
  Finset.card_filter_le _ _

private lemma dexTailCount_zero {k' : ℕ} (σ : Perm (Fin (k' + 1))) :
    dexTailCount σ 0 = σ.dexSet.card := by
  have hfilt : σ.dexSet.filter (fun j : Fin (k' + 1) ↦ (0 : Fin (k' + 1)) ≤ j) = σ.dexSet := by
    ext j
    simp
  rw [dexTailCount, hfilt]

private lemma dexTailCount_last {k' : ℕ} (σ : Perm (Fin (k' + 1))) :
    dexTailCount σ (Fin.last k') = 0 := by
  rw [dexTailCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [Finset.mem_filter] at hj
  have hjeq : j = Fin.last k' := le_antisymm (Fin.le_last j) hj.2
  exact not_mem_dexSet_last σ (hjeq ▸ hj.1)

private lemma dexTailCount_succ_step {k : ℕ} (σ : Perm (Fin k)) (i : Fin k)
    (hi : i.val + 1 < k) :
    dexTailCount σ i =
      dexTailCount σ ⟨i.val + 1, hi⟩ + if i ∈ σ.dexSet then 1 else 0 := by
  let i' : Fin k := ⟨i.val + 1, hi⟩
  by_cases hi_mem : i ∈ σ.dexSet
  · have hnot : i ∉ σ.dexSet.filter fun j ↦ i' ≤ j := by
      rw [Finset.mem_filter]
      intro ⟨_, hle⟩
      have hval : i'.val ≤ i.val := hle
      simp only [i'] at hval
      omega
    have hfilt :
        σ.dexSet.filter (fun j ↦ i ≤ j) = insert i (σ.dexSet.filter fun j ↦ i' ≤ j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hij⟩
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hj, Fin.le_def.mpr (Nat.succ_le_of_lt hlt)⟩
      · rintro (rfl | ⟨hj, hi'j⟩)
        · exact ⟨hi_mem, le_rfl⟩
        · exact ⟨hj, le_trans (Fin.le_def.mpr (Nat.le_succ i.val)) hi'j⟩
    rw [dexTailCount, hfilt, Finset.card_insert_of_notMem hnot,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi_mem h)]
    rfl
  · have hfilt : σ.dexSet.filter (fun j ↦ i ≤ j) = σ.dexSet.filter fun j ↦ i' ≤ j := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hij⟩
        refine ⟨hj, ?_⟩
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact absurd hj hi_mem
        · exact Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
      · rintro ⟨hj, hi'j⟩
        exact ⟨hj, le_trans (Fin.le_def.mpr (Nat.le_succ i.val)) hi'j⟩
    rw [dexTailCount, hfilt, ite_eq_right_iff.mpr (fun h ↦ absurd h hi_mem), add_zero]
    rfl

private lemma sum_dexTailCount {k : ℕ} (σ : Perm (Fin k)) :
    (∑ i : Fin k, dexTailCount σ i) = σ.majorIndex - σ.excedanceCount := by
  simp only [dexTailCount, Finset.card_filter]
  rw [Finset.sum_comm, ← dexSet_sum_succ_eq_majorIndex_sub_excedanceCount σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.card_filter]
  have hmap : (Finset.univ.filter fun i : Fin k ↦ i ≤ j).map Fin.valEmbedding =
      Finset.range (j.val + 1) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨i, hij, rfl⟩
      exact Nat.lt_succ_of_le hij
    · intro hm
      exact ⟨⟨m, by omega⟩, Nat.le_of_lt_succ hm, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]

private lemma val_add_dexTailCount_le {k M : ℕ} (hM : 1 ≤ M) (σ : Perm (Fin k))
    {a : Fin k → Fin M} (ha : IsWeakDexWord σ a) :
    ∀ i : Fin k, (a i).val + dexTailCount σ i ≤ M - 1 := by
  rcases k with _ | k'
  · intro i; exact i.elim0
  · have hdown : ∀ (d : ℕ) (i : Fin (k' + 1)), k' - i.val ≤ d →
        (a i).val + dexTailCount σ i ≤ M - 1 := by
      intro d
      induction d with
      | zero =>
        intro i hd
        have hilast : i = Fin.last k' := Fin.ext (by rw [Fin.val_last]; omega)
        subst hilast
        rw [dexTailCount_last, add_zero]
        have := (a (Fin.last k')).isLt
        omega
      | succ d ih =>
        intro i hd
        by_cases hlast : i.val = k'
        · have hilast : i = Fin.last k' := Fin.ext (by rw [Fin.val_last]; exact hlast)
          subst hilast
          rw [dexTailCount_last, add_zero]
          have := (a (Fin.last k')).isLt
          omega
        · have hi : i.val + 1 < k' + 1 := by omega
          have hih := ih ⟨i.val + 1, hi⟩ (by simp; omega)
          have hstep := dexTailCount_succ_step σ i hi
          have hwd := isWeakDexWord_iff.mp ha i hi
          by_cases hmem : i ∈ σ.dexSet
          · have hlt : (a i).val < (a ⟨i.val + 1, hi⟩).val := hwd.2 hmem
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hstep
            omega
          · have hle : (a i).val ≤ (a ⟨i.val + 1, hi⟩).val := hwd.1
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), add_zero] at hstep
            omega
    intro i
    exact hdown k' i (Nat.sub_le k' i.val)

private lemma monotone_val_add_dexTailCount {k M : ℕ} (σ : Perm (Fin k))
    {a : Fin k → Fin M} (ha : IsWeakDexWord σ a) :
    Monotone fun i : Fin k ↦ (a i).val + dexTailCount σ i := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing i with
  | zero =>
    obtain rfl : i = j := Fin.ext (by omega)
    exact le_rfl
  | succ d ih =>
    have hi : i.val + 1 < k := by have := j.isLt; omega
    have hstep := dexTailCount_succ_step σ i hi
    have hwd := isWeakDexWord_iff.mp ha i hi
    have h1 : (a i).val + dexTailCount σ i ≤
        (a ⟨i.val + 1, hi⟩).val + dexTailCount σ ⟨i.val + 1, hi⟩ := by
      by_cases hmem : i ∈ σ.dexSet
      · have hlt : (a i).val < (a ⟨i.val + 1, hi⟩).val := hwd.2 hmem
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hstep
        omega
      · have hle : (a i).val ≤ (a ⟨i.val + 1, hi⟩).val := hwd.1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), add_zero] at hstep
        omega
    exact le_trans h1 (ih (Fin.le_def.mpr (by simp; omega)) (by simp; omega))

private lemma count_sum_nsmul_singleton_fin {M' : ℕ} (l : Fin M' → ℕ) (a : Fin M') :
    (∑ x : Fin M', l x • ({x} : Multiset (Fin M'))).count a = l a := by
  have hgen : ∀ (S : Finset (Fin M')),
      (∑ x ∈ S, l x • ({x} : Multiset (Fin M'))).count a = if a ∈ S then l a else 0 := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Multiset.count_add, Multiset.count_nsmul,
        Multiset.count_singleton, ih]
      by_cases hax : a = x <;> simp [hax, hx]
  simpa using hgen Finset.univ

private lemma card_sum_nsmul_singleton_fin {M' : ℕ} (l : Fin M' → ℕ) :
    (∑ x : Fin M', l x • ({x} : Multiset (Fin M'))).card = ∑ x : Fin M', l x := by
  have hgen : ∀ (S : Finset (Fin M')),
      (∑ x ∈ S, l x • ({x} : Multiset (Fin M'))).card = ∑ x ∈ S, l x := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.card_add, Multiset.card_nsmul,
        Multiset.card_singleton, mul_one, ih]
  exact hgen Finset.univ

private lemma count_ofFn_eq_card_filter {k M' : ℕ} (g : Fin k → Fin M') (a : Fin M') :
    (List.ofFn g).count a = (Finset.univ.filter fun i : Fin k ↦ g i = a).card := by
  have hof : List.ofFn g = (List.finRange k).map g := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hof, List.count_eq_countP, List.countP_map]
  have hcomp : ((fun x : Fin M' ↦ x == a) ∘ g) =
      fun i : Fin k ↦ decide (g i = a) := by
    ext i
    rw [Function.comp_apply, Bool.eq_iff_iff]
    simp
  rw [hcomp, ← (List.nodup_finRange k).card_eq_countP]
  have hfin : (List.finRange k).toFinset = Finset.univ := by ext i; simp
  rw [hfin]

private lemma sum_weakDexWord_pow_rev {k M : ℕ} {A : Type*} [CommSemiring A] (q : A)
    (hkM : k ≤ M) (hM : 1 ≤ M) (σ : Perm (Fin k)) :
    (∑ a : { a : Fin k → Fin M // IsWeakDexWord σ a },
        ∏ i : Fin k, q ^ (M - 1 - (a.1 i).val)) =
      q ^ (σ.majorIndex - σ.excedanceCount) *
        QAnalogue.qBinom q (M + k - 1 - σ.dexSet.card) k := by
  classical
  have hdex_lt : σ.dexSet.card < M := dexSet_card_lt_of_le hkM hM σ
  let M' : ℕ := M - σ.dexSet.card
  have hM' : 1 ≤ M' := by omega
  let AntitoneSet : Finset (Fin k → Fin M') := Finset.univ.filter Antitone
  have hbij1 :
      (∑ a : { a : Fin k → Fin M // IsWeakDexWord σ a },
          ∏ i : Fin k, q ^ (M - 1 - (a.1 i).val)) =
        q ^ (σ.majorIndex - σ.excedanceCount) *
          ∑ b ∈ AntitoneSet, ∏ i : Fin k, q ^ (b i).val := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun a _ i ↦ ⟨(M - 1 - (a.1 i).val) - dexTailCount σ i, by
        rcases k with _ | k'
        · exact i.elim0
        · have hmono := monotone_val_add_dexTailCount σ a.2 (Fin.zero_le i)
          dsimp only at hmono
          rw [dexTailCount_zero] at hmono
          omega⟩)
      (fun a _ ↦ ?_) ?_ ?_ ?_
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i j hij ↦ ?_⟩
      have hmono := monotone_val_add_dexTailCount σ a.2 hij
      dsimp only at hmono
      exact Fin.le_def.mpr (by simp only; omega)
    · intro a₁ _ a₂ _ heq
      apply Subtype.ext
      ext i
      have h1 := val_add_dexTailCount_le hM σ a₁.2 i
      have h2 := val_add_dexTailCount_le hM σ a₂.2 i
      have hi := congrArg Fin.val (congrFun heq i)
      simp only at hi
      omega
    · intro b hb
      have hb_anti : Antitone b := (Finset.mem_filter.mp hb).2
      have hb_le : ∀ i : Fin k, (b i).val + dexTailCount σ i ≤ M - 1 := fun i ↦ by
        have hbi : (b i).val < M' := (b i).isLt
        have hci := dexTailCount_le_card σ i
        omega
      let a : Fin k → Fin M := fun i ↦ ⟨M - 1 - ((b i).val + dexTailCount σ i), by omega⟩
      have ha_wd : IsWeakDexWord σ a := by
        rw [isWeakDexWord_iff]
        intro j hj
        have hjj' : j ≤ ⟨j.val + 1, hj⟩ := Fin.le_def.mpr (Nat.le_succ j.val)
        have hbj : (b ⟨j.val + 1, hj⟩).val ≤ (b j).val := hb_anti hjj'
        have hstep := dexTailCount_succ_step σ j hj
        have h1 := hb_le j
        have h2 := hb_le ⟨j.val + 1, hj⟩
        refine ⟨?_, fun hmem ↦ ?_⟩
        · by_cases hmem : j ∈ σ.dexSet
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hstep
            exact Fin.le_def.mpr (by simp [a]; omega)
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), add_zero] at hstep
            exact Fin.le_def.mpr (by simp [a]; omega)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hstep
          exact Fin.lt_def.mpr (by simp [a]; omega)
      refine ⟨⟨a, ha_wd⟩, Finset.mem_univ _, funext fun i ↦ Fin.ext ?_⟩
      have hbi := hb_le i
      simp only [a]
      omega
    · intro a _
      have hsum : (∑ i : Fin k, (M - 1 - (a.1 i).val)) =
          (σ.majorIndex - σ.excedanceCount) +
            ∑ i : Fin k, ((M - 1 - (a.1 i).val) - dexTailCount σ i) := by
        rw [← sum_dexTailCount σ, add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle := val_add_dexTailCount_le hM σ a.2 i
        omega
      simp_rw [Finset.prod_pow_eq_pow_sum, hsum, pow_add]
  have hbij2 :
      (∑ b ∈ AntitoneSet, ∏ i : Fin k, q ^ (b i).val) = QAnalogue.qBinom q (M' + k - 1) k := by
    rw [← sum_finsuppAntidiag_pow_rev q hM' k]
    refine Finset.sum_bij
      (fun b _ ↦
        Finsupp.onFinset Finset.univ
          (fun a : Fin M' ↦
            (Finset.univ.filter fun i : Fin k ↦ M' - 1 - a.val = (b i).val).card)
          (fun _ _ ↦ Finset.mem_univ _))
      (fun b _ ↦ ?_) ?_ ?_ ?_
    · rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finsupp.support_onFinset_subset⟩
      change ∑ a : Fin M', Finsupp.onFinset Finset.univ
          (fun a : Fin M' ↦
            (Finset.univ.filter fun i : Fin k ↦ M' - 1 - a.val = (b i).val).card) _ a = k
      simp only [Finsupp.onFinset_apply]
      have hfib : (∑ a : Fin M', (Finset.univ.filter fun i : Fin k ↦
          (⟨M' - 1 - (b i).val, by omega⟩ : Fin M') = a).card) =
          (Finset.univ : Finset (Fin k)).card :=
        (Finset.card_eq_sum_card_fiberwise fun i _ ↦ Finset.mem_univ _).symm
      rw [Finset.card_univ, Fintype.card_fin] at hfib
      refine (Finset.sum_congr rfl fun a _ ↦ congrArg Finset.card ?_).trans hfib
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    · intro b₁ hb₁ b₂ hb₂ heq
      have hb₁_anti : Antitone b₁ := (Finset.mem_filter.mp hb₁).2
      have hb₂_anti : Antitone b₂ := (Finset.mem_filter.mp hb₂).2
      let g₁ : Fin k → Fin M' := fun i ↦ ⟨M' - 1 - (b₁ i).val, by omega⟩
      let g₂ : Fin k → Fin M' := fun i ↦ ⟨M' - 1 - (b₂ i).val, by omega⟩
      have hpw₁ : (List.ofFn g₁).Pairwise (· ≤ ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn, g₁]
        have hanti := hb₁_anti (show (⟨i, hi⟩ : Fin k) ≤ ⟨j, hj⟩ from Fin.le_def.mpr hij.le)
        have hval : (b₁ ⟨j, hj⟩).val ≤ (b₁ ⟨i, hi⟩).val := hanti
        have hi_lt := (b₁ ⟨i, hi⟩).isLt
        have hj_lt := (b₁ ⟨j, hj⟩).isLt
        exact Fin.le_def.mpr (by simp only; omega)
      have hpw₂ : (List.ofFn g₂).Pairwise (· ≤ ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn, g₂]
        have hanti := hb₂_anti (show (⟨i, hi⟩ : Fin k) ≤ ⟨j, hj⟩ from Fin.le_def.mpr hij.le)
        have hval : (b₂ ⟨j, hj⟩).val ≤ (b₂ ⟨i, hi⟩).val := hanti
        have hi_lt := (b₂ ⟨i, hi⟩).isLt
        have hj_lt := (b₂ ⟨j, hj⟩).isLt
        exact Fin.le_def.mpr (by simp only; omega)
      have hperm : List.Perm (List.ofFn g₁) (List.ofFn g₂) := by
        rw [List.perm_iff_count]
        intro a
        rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
        have hf₁ : (Finset.univ.filter fun i : Fin k ↦ g₁ i = a) =
            Finset.univ.filter fun i : Fin k ↦ M' - 1 - a.val = (b₁ i).val := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, g₁]
          omega
        have hf₂ : (Finset.univ.filter fun i : Fin k ↦ g₂ i = a) =
            Finset.univ.filter fun i : Fin k ↦ M' - 1 - a.val = (b₂ i).val := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, g₂]
          omega
        rw [hf₁, hf₂]
        have heqa := DFunLike.congr_fun heq a
        simpa only [Finsupp.onFinset_apply] using heqa
      have hlist : List.ofFn g₁ = List.ofFn g₂ := hperm.eq_of_pairwise' hpw₁ hpw₂
      have hg : g₁ = g₂ := List.ofFn_injective hlist
      ext i
      have hgi := congrArg Fin.val (congrFun hg i)
      have hb₁i := (b₁ i).isLt
      have hb₂i := (b₂ i).isLt
      dsimp only [g₁, g₂] at hgi
      omega
    · intro l hl
      rw [Finset.mem_finsuppAntidiag] at hl
      have hl_sum : ∑ a : Fin M', l a = k := by simpa using hl.1
      let μ : Multiset (Fin M') := ∑ a : Fin M', l a • ({a} : Multiset (Fin M'))
      have hμ_card : μ.card = k := by
        rw [card_sum_nsmul_singleton_fin, hl_sum]
      let L : List (Fin M') := μ.sort (· ≤ ·)
      have hL_len : L.length = k := by rw [Multiset.length_sort, hμ_card]
      let g : Fin k → Fin M' := fun i ↦ L[i.val]'(hL_len.symm ▸ i.isLt)
      let b : Fin k → Fin M' := fun i ↦ ⟨M' - 1 - (g i).val, by omega⟩
      have hb_mem : b ∈ AntitoneSet := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i j hij ↦ ?_⟩
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have hle : L[i.val]'(hL_len.symm ▸ i.isLt) ≤ L[j.val]'(hL_len.symm ▸ j.isLt) :=
            List.pairwise_iff_getElem.mp (Multiset.pairwise_sort μ (· ≤ ·))
              i.val j.val (hL_len.symm ▸ i.isLt) (hL_len.symm ▸ j.isLt) hlt
          have hval : (g i).val ≤ (g j).val := hle
          exact Fin.le_def.mpr (by simp only [b]; omega)
      refine ⟨b, hb_mem, ?_⟩
      ext a
      simp only [Finsupp.onFinset_apply]
      have hof : List.ofFn g = L := by
        refine List.ext_getElem (by simp [hL_len]) fun i hi _ ↦ ?_
        simp [g]
      have hf : (Finset.univ.filter fun i : Fin k ↦ M' - 1 - a.val = (b i).val) =
          Finset.univ.filter fun i : Fin k ↦ g i = a := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, Fin.ext_iff]
        omega
      rw [hf, ← count_ofFn_eq_card_filter, hof, ← Multiset.coe_count, Multiset.sort_eq,
        count_sum_nsmul_singleton_fin]
    · intro b _
      let g : Fin k → Fin M' := fun i ↦ ⟨M' - 1 - (b i).val, by omega⟩
      have hfib :
          (∏ a : Fin M', ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ g i = a), q ^ (b i).val) =
            ∏ i : Fin k, q ^ (b i).val :=
        Finset.prod_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (g i))
          (fun i ↦ q ^ (b i).val)
      rw [← hfib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hcongr : (Finset.univ.filter fun i : Fin k ↦ M' - 1 - a.val = (b i).val) =
          Finset.univ.filter fun i : Fin k ↦ g i = a := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, g]
        omega
      simp only [Finsupp.onFinset_apply, hcongr]
      rw [← Finset.prod_const (q ^ (M' - 1 - a.val))]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hgi : (g i).val = a.val := congrArg Fin.val hi.2
      dsimp only [g] at hgi
      congr 1
      omega
  rw [hbij1, hbij2, show M' + k - 1 = M + k - 1 - σ.dexSet.card by omega]

/-- Coefficient extraction for `Equiv.Perm.permWordPairSeries` at reversed $q$-power weights
`x a = q ^ (M - 1 - a)` for all `k ≤ M` with `1 ≤ M`. -/
theorem coeff_permWordPairSeries_pow_rev {A : Type*} [CommSemiring A] (q t : A) {k M : ℕ}
    (hkM : k ≤ M) (hM : 1 ≤ M) :
    PowerSeries.coeff k (permWordPairSeries (fun a : Fin M ↦ q ^ (M - 1 - a.val)) t) =
      ∑ σ : Perm (Fin k),
        t ^ σ.excedanceCount * q ^ (σ.majorIndex - σ.excedanceCount) *
          QAnalogue.qBinom q (M + k - 1 - σ.dexSet.card) k := by
  classical
  rw [coeff_permWordPairSeries]
  let e : PermWordPair k M ≃ Σ σ : Perm (Fin k), { a : Fin k → Fin M // IsWeakDexWord σ a } :=
    { toFun := fun p ↦ ⟨p.σ, ⟨p.word, p.valid⟩⟩
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.sum_equiv e
    (fun p ↦ t ^ p.σ.excedanceCount * ∏ i : Fin k, q ^ (M - 1 - (p.word i).val))
    (fun p ↦ t ^ p.1.excedanceCount * ∏ i : Fin k, q ^ (M - 1 - (p.2.1 i).val))
    (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp only
  rw [← Finset.mul_sum, sum_weakDexWord_pow_rev q hkM hM σ, mul_assoc]

end PermWordSeriesPowRev

/-! ### 3. $q$-Binomial and $(q; q)_m$ Product Identities -/

section QBinomPochhammer

/-- Characteristic-free falling $q$-factorial identity for `QAnalogue.qBinom`. -/
theorem qBinom_mul_prod_Icc_one_sub {A : Type*} [CommRing A] (q : A) {N m : ℕ} (hm : m ≤ N) :
    QAnalogue.qBinom q N m * (∏ i ∈ Finset.Icc 1 m, (1 - q ^ i)) =
      ∏ i ∈ Finset.range m, (1 - q ^ (N - i)) := by
  induction N generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  | succ N ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hmN : m ≤ N := Nat.le_of_succ_le_succ hm
      have hterm1 :
          QAnalogue.qBinom q N (m + 1) * (∏ i ∈ Finset.Icc 1 (m + 1), (1 - q ^ i)) =
            (∏ i ∈ Finset.range m, (1 - q ^ (N - i))) * (1 - q ^ (N - m)) := by
        rcases eq_or_lt_of_le hmN with rfl | hlt
        · rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), zero_mul,
            Nat.sub_self, pow_zero, sub_self, mul_zero]
        · rw [ih (Nat.succ_le_of_lt hlt), Finset.prod_range_succ]
      have hterm2 :
          q ^ (N - m) * QAnalogue.qBinom q N m *
              (∏ i ∈ Finset.Icc 1 (m + 1), (1 - q ^ i)) =
            (∏ i ∈ Finset.range m, (1 - q ^ (N - i))) *
              (q ^ (N - m) * (1 - q ^ (m + 1))) := by
        rw [Finset.prod_Icc_succ_top (Nat.succ_pos m)]
        calc
          q ^ (N - m) * QAnalogue.qBinom q N m *
              ((∏ i ∈ Finset.Icc 1 m, (1 - q ^ i)) * (1 - q ^ (m + 1)))
            = (QAnalogue.qBinom q N m * (∏ i ∈ Finset.Icc 1 m, (1 - q ^ i))) *
                (q ^ (N - m) * (1 - q ^ (m + 1))) := by ring
          _ = (∏ i ∈ Finset.range m, (1 - q ^ (N - i))) *
                (q ^ (N - m) * (1 - q ^ (m + 1))) := by rw [ih hmN]
      rw [QAnalogue.qBinom_succ_succ', add_mul, hterm1, hterm2, ← mul_add]
      have halg : (1 - q ^ (N - m)) + q ^ (N - m) * (1 - q ^ (m + 1)) = 1 - q ^ (N + 1) := by
        calc
          (1 - q ^ (N - m)) + q ^ (N - m) * (1 - q ^ (m + 1))
            = 1 - q ^ (N - m) * q ^ (m + 1) := by ring
          _ = 1 - q ^ (N + 1) := by rw [← pow_add, show (N - m) + (m + 1) = N + 1 by omega]
      rw [halg, Finset.prod_range_succ']
      simp only [Nat.sub_zero]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show N + 1 - (i + 1) = N - i by omega]

/-- Symmetric decomposition of `∏ i ∈ Finset.Icc 1 n, (1 - q ^ i)` via `QAnalogue.qBinom`. -/
theorem prod_Icc_one_sub_eq_qBinom_mul {A : Type*} [CommRing A] (q : A) {n m : ℕ}
    (hm : m ≤ n) :
    (∏ i ∈ Finset.Icc 1 n, (1 - q ^ i)) =
      QAnalogue.qBinom q n m * (∏ i ∈ Finset.Icc 1 m, (1 - q ^ i)) *
        (∏ i ∈ Finset.Icc 1 (n - m), (1 - q ^ i)) := by
  simp_rw [← QAnalogue.qPochhammer_self_eq_prod_Icc (A := A) q,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial (A := A) q]
  rw [← QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hm]
  have hpow : (1 - q) ^ n = (1 - q) ^ m * (1 - q) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  rw [hpow]
  ring

end QBinomPochhammer

/-! ### 4. Proof of the Shareshian--Wachs $(q, t)$-Eulerian Recurrence -/

section RecurrenceProof

private lemma isAddTorsionFree_polynomial {B : Type*} [CommRing B] [IsAddTorsionFree B] :
    IsAddTorsionFree B[X] := by
  refine ⟨fun n hn p q _ hpq ↦ AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)⟩
  have hd := congrArg (Polynomial.lcoeff B d) hpq
  simp only [map_nsmul, Polynomial.lcoeff_apply] at hd
  exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hd

private lemma X_pow_dvd_prod_one_sub_X_pow_sub_one {B : Type*} [CommRing B] {ι : Type*}
    (s : Finset ι) (e : ι → ℕ) {D : ℕ} (he : ∀ i ∈ s, D ≤ e i) :
    (Polynomial.X : B[X]) ^ D ∣ (∏ i ∈ s, (1 - Polynomial.X ^ e i : B[X])) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : (Polynomial.X : B[X]) ^ D ∣
        ((1 - Polynomial.X ^ e a : B[X]) - 1) *
          ∏ i ∈ s, (1 - Polynomial.X ^ e i : B[X]) := by
      refine dvd_mul_of_dvd_left ?_ _
      rw [show (1 - (Polynomial.X : B[X]) ^ e a) - 1 = - (Polynomial.X : B[X]) ^ e a by ring]
      exact dvd_neg.mpr (pow_dvd_pow Polynomial.X (he a (Finset.mem_insert_self a s)))
    have hs_dvd : (Polynomial.X : B[X]) ^ D ∣
        (∏ i ∈ s, (1 - Polynomial.X ^ e i : B[X])) - 1 :=
      ih fun i hi ↦ he i (Finset.mem_insert_of_mem hi)
    rw [show (1 - (Polynomial.X : B[X]) ^ e a) *
          (∏ i ∈ s, (1 - Polynomial.X ^ e i : B[X])) - 1 =
        ((1 - Polynomial.X ^ e a) - 1) * (∏ i ∈ s, (1 - Polynomial.X ^ e i)) +
          ((∏ i ∈ s, (1 - Polynomial.X ^ e i)) - 1) by ring]
    exact dvd_add ha_dvd hs_dvd

private lemma rec_aux_poly {n : ℕ} :
    (∑ σ : Perm (Fin n),
        (Polynomial.X : (ℤ[X])[X]) ^ (σ.majorIndex - σ.excedanceCount) *
          (Polynomial.C Polynomial.X : (ℤ[X])[X]) ^ σ.excedanceCount) =
      1 + ∑ j ∈ Finset.range (n - 1),
        QAnalogue.qBinom (Polynomial.X : (ℤ[X])[X]) n j *
          (∑ r ∈ Finset.Icc 1 (n - j - 1), (Polynomial.C Polynomial.X : (ℤ[X])[X]) ^ r) *
          (∑ σ : Perm (Fin j),
            (Polynomial.X : (ℤ[X])[X]) ^ (σ.majorIndex - σ.excedanceCount) *
              (Polynomial.C Polynomial.X : (ℤ[X])[X]) ^ σ.excedanceCount) := by
  let R₀ := (ℤ[X])[X]
  let q₀ : R₀ := Polynomial.X
  let t₀ : R₀ := Polynomial.C Polynomial.X
  let _ : IsAddTorsionFree R₀ := isAddTorsionFree_polynomial
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Finset.univ_unique]
  · let LHS₀ : R₀ := ∑ σ : Perm (Fin n), q₀ ^ (σ.majorIndex - σ.excedanceCount) *
      t₀ ^ σ.excedanceCount
    let RHS₀ : R₀ := 1 + ∑ j ∈ Finset.range (n - 1),
      QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
        ∑ σ : Perm (Fin j), q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount
    suffices hdiff : ∀ d : ℕ, (LHS₀ - RHS₀).coeff d = 0 from
      sub_eq_zero.mp (AddMonoidAlgebra.ext (Finsupp.ext hdiff))
    intro d
    let M : ℕ := d + 2 * n + 1
    have hM : 1 ≤ M := by omega
    have hnM : n ≤ M := by omega
    let x : Fin M → R₀ := fun a ↦ q₀ ^ (M - 1 - a.val)
    have ht_ne : (1 - t₀ : R₀) ≠ 0 := by
      rw [show (1 - t₀ : R₀) = Polynomial.C (1 - Polynomial.X) by simp [t₀]]
      intro h0
      have h1 : (1 - Polynomial.X : ℤ[X]) = 0 := Polynomial.C_eq_zero.mp h0
      have h2 := congrArg (fun f : ℤ[X] ↦ f.coeff 1) h1
      rw [← map_one (Polynomial.C : ℤ →+* ℤ[X]), Polynomial.coeff_sub, Polynomial.coeff_C,
        Polynomial.coeff_X_one] at h2
      simp at h2
    have ht : ∀ u : R₀, (1 - t₀) * u = 0 → u = 0 := fun u hu ↦
      (mul_eq_zero.mp hu).resolve_left ht_ne
    have hbridge := one_sub_sum_Icc_mul_permWordPairSeries x t₀ ht
    have hcoeff := congrArg (PowerSeries.coeff n) hbridge
    let K : PowerSeries R₀ := 1 - PowerSeries.mk fun m ↦ if m < 2 then 0
      else (∑ r ∈ Finset.Icc 1 (m - 1), t₀ ^ r) * PowerSeries.coeff m (Matrix.swHomogSeries x)
    let F : PowerSeries R₀ := permWordPairSeries x t₀
    have hK_mul :
        PowerSeries.coeff n (K * F) =
          PowerSeries.coeff n F -
            ∑ j ∈ Finset.range (n - 1),
              (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                QAnalogue.qBinom q₀ (M + (n - j) - 1) (n - j) * PowerSeries.coeff j F := by
      rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun j i ↦ PowerSeries.coeff i K * PowerSeries.coeff j F) n,
        Finset.sum_range_succ, Nat.sub_self]
      have hK0 : PowerSeries.coeff 0 K = 1 := by simp [K]
      rw [hK0, one_mul, show n = (n - 1) + 1 by omega, Finset.sum_range_succ,
        show (n - 1) + 1 - (n - 1) = 1 by omega]
      have hK1 : PowerSeries.coeff 1 K = 0 := by simp [K]
      rw [hK1, zero_mul, add_zero, show (n - 1) + 1 = n by omega, sub_eq_add_neg, add_comm,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n - 1 := Finset.mem_range.mp hj
      have hge2 : ¬ (n - j < 2) := by omega
      have hKj : PowerSeries.coeff (n - j) K =
          -((∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
            QAnalogue.qBinom q₀ (M + (n - j) - 1) (n - j)) := by
        simp only [K, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : n - j ≠ 0)), zero_sub,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hge2)]
        dsimp only [x]
        rw [coeff_swHomogSeries_pow_rev q₀ hM (n - j)]
      rw [hKj]
      ring
    dsimp only [x] at hcoeff
    rw [hK_mul, coeff_swHomogSeries_pow_rev q₀ hM n] at hcoeff
    have heq_base :
        PowerSeries.coeff n F =
          QAnalogue.qBinom q₀ (M + n - 1) n +
            ∑ j ∈ Finset.range (n - 1),
              (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                QAnalogue.qBinom q₀ (M + (n - j) - 1) (n - j) * PowerSeries.coeff j F :=
      sub_eq_iff_eq_add.mp hcoeff
    let Pn : R₀ := ∏ i ∈ Finset.Icc 1 n, (1 - q₀ ^ i)
    have hLHS_eq :
        PowerSeries.coeff n F * Pn =
          ∑ σ : Perm (Fin n),
            q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
              ∏ i ∈ Finset.range n, (1 - q₀ ^ (M + n - 1 - σ.dexSet.card - i)) := by
      rw [coeff_permWordPairSeries_pow_rev q₀ t₀ hnM hM, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hdex_lt : σ.dexSet.card < M := dexSet_card_lt_of_le hnM hM σ
      have hn_le : n ≤ M + n - 1 - σ.dexSet.card := by omega
      dsimp only [Pn]
      rw [mul_assoc, qBinom_mul_prod_Icc_one_sub q₀ hn_le, mul_comm (t₀ ^ σ.excedanceCount)]
    have hRHS_eq :
        (QAnalogue.qBinom q₀ (M + n - 1) n +
            ∑ j ∈ Finset.range (n - 1),
              (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                QAnalogue.qBinom q₀ (M + (n - j) - 1) (n - j) * PowerSeries.coeff j F) * Pn =
          (∏ i ∈ Finset.range n, (1 - q₀ ^ (M + n - 1 - i))) +
            ∑ j ∈ Finset.range (n - 1),
              QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                ∑ σ : Perm (Fin j),
                  q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
                    ((∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i))) *
                      ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i))) := by
      rw [add_mul]
      dsimp only [Pn]
      rw [qBinom_mul_prod_Icc_one_sub q₀ (by omega : n ≤ M + n - 1), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n - 1 := Finset.mem_range.mp hj
      have hj_le : j ≤ n := by omega
      have hjM : j ≤ M := by omega
      rw [coeff_permWordPairSeries_pow_rev q₀ t₀ hjM hM, prod_Icc_one_sub_eq_qBinom_mul q₀ hj_le,
        Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hdex_lt : σ.dexSet.card < M := dexSet_card_lt_of_le hjM hM σ
      have h1 : QAnalogue.qBinom q₀ (M + (n - j) - 1) (n - j) *
          (∏ i ∈ Finset.Icc 1 (n - j), (1 - q₀ ^ i)) =
          ∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i)) :=
        qBinom_mul_prod_Icc_one_sub q₀ (by omega : n - j ≤ M + (n - j) - 1)
      have h2 : QAnalogue.qBinom q₀ (M + j - 1 - σ.dexSet.card) j *
          (∏ i ∈ Finset.Icc 1 j, (1 - q₀ ^ i)) =
          ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i)) :=
        qBinom_mul_prod_Icc_one_sub q₀ (by omega : j ≤ M + j - 1 - σ.dexSet.card)
      calc
        (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
            QAnalogue.qBinom q₀ (M + (n - j) - 1) (n - j) *
            (t₀ ^ σ.excedanceCount * q₀ ^ (σ.majorIndex - σ.excedanceCount) *
              QAnalogue.qBinom q₀ (M + j - 1 - σ.dexSet.card) j) *
            (QAnalogue.qBinom q₀ n j * (∏ i ∈ Finset.Icc 1 j, (1 - q₀ ^ i)) *
              (∏ i ∈ Finset.Icc 1 (n - j), (1 - q₀ ^ i)))
          = QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
              (q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
                ((QAnalogue.qBinom q₀ (M + (n - j) - 1) (n - j) *
                    (∏ i ∈ Finset.Icc 1 (n - j), (1 - q₀ ^ i))) *
                  (QAnalogue.qBinom q₀ (M + j - 1 - σ.dexSet.card) j *
                    (∏ i ∈ Finset.Icc 1 j, (1 - q₀ ^ i))))) := by ring
        _ = QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
              (q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
                ((∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i))) *
                  ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i)))) := by
              rw [h1, h2]
    have hdvd_LHS : q₀ ^ (d + 1) ∣ PowerSeries.coeff n F * Pn - LHS₀ := by
      rw [hLHS_eq, show LHS₀ = ∑ σ : Perm (Fin n),
          q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount * 1 by
        simp [LHS₀], ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun σ _ ↦ ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      refine X_pow_dvd_prod_one_sub_X_pow_sub_one (Finset.range n)
        (fun i ↦ M + n - 1 - σ.dexSet.card - i) fun i hi ↦ ?_
      have hi_lt := Finset.mem_range.mp hi
      have hdex_lt : σ.dexSet.card < n := dexSet_card_lt_of_le le_rfl hn_pos σ
      dsimp only [M]
      omega
    have hdvd_RHS :
        q₀ ^ (d + 1) ∣
          (QAnalogue.qBinom q₀ (M + n - 1) n +
              ∑ j ∈ Finset.range (n - 1),
                (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                  QAnalogue.qBinom q₀ (M + (n - j) - 1) (n - j) * PowerSeries.coeff j F) * Pn -
            RHS₀ := by
      have hterm0 : q₀ ^ (d + 1) ∣
          (∏ i ∈ Finset.range n, (1 - q₀ ^ (M + n - 1 - i))) - 1 := by
        refine X_pow_dvd_prod_one_sub_X_pow_sub_one (Finset.range n)
          (fun i ↦ M + n - 1 - i) fun i hi ↦ ?_
        have hi_lt := Finset.mem_range.mp hi
        dsimp only [M]
        omega
      have hterm_sum :
          q₀ ^ (d + 1) ∣
            (∑ j ∈ Finset.range (n - 1),
              QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                ∑ σ : Perm (Fin j),
                  q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
                    ((∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i))) *
                      ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i)))) -
            ∑ j ∈ Finset.range (n - 1),
              QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                ∑ σ : Perm (Fin j),
                  q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hjn : j < n - 1 := Finset.mem_range.mp hj
        rw [← mul_sub]
        refine dvd_mul_of_dvd_right ?_ _
        have hsub :
            (∑ σ : Perm (Fin j), q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
                ((∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i))) *
                  ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i)))) -
              ∑ σ : Perm (Fin j),
                q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount =
              ∑ σ : Perm (Fin j), q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
                (((∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i))) *
                    ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i))) - 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          ring
        rw [hsub]
        refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
        let W₁ : R₀ := ∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i))
        let W₂ : R₀ := ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i))
        have hW₁ : q₀ ^ (d + 1) ∣ W₁ - 1 := by
          refine X_pow_dvd_prod_one_sub_X_pow_sub_one (Finset.range (n - j))
            (fun i ↦ M + (n - j) - 1 - i) fun i hi ↦ ?_
          have hi_lt := Finset.mem_range.mp hi
          dsimp only [M]
          omega
        have hW₂ : q₀ ^ (d + 1) ∣ W₂ - 1 := by
          refine X_pow_dvd_prod_one_sub_X_pow_sub_one (Finset.range j)
            (fun i ↦ M + j - 1 - σ.dexSet.card - i) fun i hi ↦ ?_
          have hi_lt := Finset.mem_range.mp hi
          have hdex : σ.dexSet.card ≤ j := by
            calc σ.dexSet.card ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_le_univ _
              _ = j := Fintype.card_fin j
          dsimp only [M]
          omega
        rw [show W₁ * W₂ - 1 = (W₁ - 1) * W₂ + (W₂ - 1) by ring]
        exact dvd_add (dvd_mul_of_dvd_left hW₁ W₂) hW₂
      rw [hRHS_eq]
      have hrearr :
          ((∏ i ∈ Finset.range n, (1 - q₀ ^ (M + n - 1 - i))) +
              ∑ j ∈ Finset.range (n - 1),
                QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                  ∑ σ : Perm (Fin j),
                    q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
                      ((∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i))) *
                        ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i)))) -
            RHS₀ =
          ((∏ i ∈ Finset.range n, (1 - q₀ ^ (M + n - 1 - i))) - 1) +
            ((∑ j ∈ Finset.range (n - 1),
                QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                  ∑ σ : Perm (Fin j),
                    q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount *
                      ((∏ i ∈ Finset.range (n - j), (1 - q₀ ^ (M + (n - j) - 1 - i))) *
                        ∏ i ∈ Finset.range j, (1 - q₀ ^ (M + j - 1 - σ.dexSet.card - i)))) -
              ∑ j ∈ Finset.range (n - 1),
                QAnalogue.qBinom q₀ n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t₀ ^ r) *
                  ∑ σ : Perm (Fin j),
                    q₀ ^ (σ.majorIndex - σ.excedanceCount) * t₀ ^ σ.excedanceCount) := by
        dsimp only [RHS₀]
        abel
      rw [hrearr]
      exact dvd_add hterm0 hterm_sum
    have hdvd : q₀ ^ (d + 1) ∣ LHS₀ - RHS₀ := by
      have h1 : q₀ ^ (d + 1) ∣ PowerSeries.coeff n F * Pn - LHS₀ := hdvd_LHS
      have h2 : q₀ ^ (d + 1) ∣ PowerSeries.coeff n F * Pn - RHS₀ := by
        rwa [← heq_base] at hdvd_RHS
      rw [show LHS₀ - RHS₀ = (PowerSeries.coeff n F * Pn - RHS₀) -
          (PowerSeries.coeff n F * Pn - LHS₀) by ring]
      exact dvd_sub h2 h1
    obtain ⟨C, hC⟩ := hdvd
    rw [hC, Polynomial.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma rec_aux_nat_poly (n : ℕ) :
    (∑ σ : Perm (Fin n),
        (Polynomial.X : (ℕ[X])[X]) ^ (σ.majorIndex - σ.excedanceCount) *
          (Polynomial.C Polynomial.X : (ℕ[X])[X]) ^ σ.excedanceCount) =
      1 + ∑ j ∈ Finset.range (n - 1),
        QAnalogue.qBinom (Polynomial.X : (ℕ[X])[X]) n j *
          (∑ r ∈ Finset.Icc 1 (n - j - 1), (Polynomial.C Polynomial.X : (ℕ[X])[X]) ^ r) *
          (∑ σ : Perm (Fin j),
            (Polynomial.X : (ℕ[X])[X]) ^ (σ.majorIndex - σ.excedanceCount) *
              (Polynomial.C Polynomial.X : (ℕ[X])[X]) ^ σ.excedanceCount) := by
  let φ : (ℕ[X])[X] →+* (ℤ[X])[X] :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (Nat.castRingHom ℤ))
  have hφ_inj : Function.Injective φ :=
    Polynomial.map_injective _ (Polynomial.map_injective _ Nat.cast_injective)
  have hφ_X : φ Polynomial.X = (Polynomial.X : (ℤ[X])[X]) := by
    simp [φ]
  have hφ_CX : φ (Polynomial.C Polynomial.X) = (Polynomial.C Polynomial.X : (ℤ[X])[X]) := by
    simp [φ]
  refine hφ_inj ?_
  simp only [map_sum, map_add, map_one, map_mul, map_pow, QAnalogue.map_qBinom, hφ_X, hφ_CX]
  exact rec_aux_poly

/-- **Shareshian--Wachs $(q, t)$-Eulerian recurrence**: for every commutative semiring `R`,
parameters `q t : R`, and `n : ℕ`,
$$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)}
t^{\mathrm{exc}(\sigma)} = 1 + \sum_{j = 0}^{n - 2} \binom{n}{j}_q
\Bigl(\sum_{r = 1}^{n - j - 1} t^r\Bigr) \sum_{\sigma \in \mathfrak{S}_j}
q^{\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)} t^{\mathrm{exc}(\sigma)}.$$ -/
theorem shareshianWachs_qEulerianPoly_rec_aux {R : Type*} [CommSemiring R] (q t : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ (σ.majorIndex - σ.excedanceCount) * t ^ σ.excedanceCount) =
      1 + ∑ j ∈ Finset.range (n - 1),
        QAnalogue.qBinom q n j * (∑ r ∈ Finset.Icc 1 (n - j - 1), t ^ r) *
          (∑ σ : Perm (Fin j), q ^ (σ.majorIndex - σ.excedanceCount) * t ^ σ.excedanceCount) := by
  let ψ_in : ℕ[X] →+* R := Polynomial.eval₂RingHom (Nat.castRingHom R) t
  let ψ : (ℕ[X])[X] →+* R := Polynomial.eval₂RingHom ψ_in q
  have hψ_X : ψ Polynomial.X = q := by simp [ψ]
  have hψ_CX : ψ (Polynomial.C Polynomial.X) = t := by simp [ψ, ψ_in]
  have h := congrArg ψ (rec_aux_nat_poly n)
  simpa only [map_sum, map_add, map_one, map_mul, map_pow, QAnalogue.map_qBinom,
    hψ_X, hψ_CX] using h

end RecurrenceProof

end Equiv.Perm
