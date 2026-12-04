module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ContinuousRoots
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal

import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.TodaHankel
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuous Orthogonal Polynomials: Consecutive-Degree Root Interlacing

This module proves the strict interlacing of zeros of consecutive-degree orthogonal polynomials
on an arbitrary subset `s : Set ℝ` with respect to a nonnegative integrable weight `w : ℝ → ℝ`
satisfying `0 < ∫ x in s, w x` under standard Lean axioms.

## Main declarations

* `Polynomial.continuous_orthogonal_roots_interlace`: for any degree-graded orthogonal sequence
  `P : ℕ → ℝ[X]` on `s` with respect to `w`, the ordered real zeros of `P (n + 1)` and `P n`
  strictly interlace for every `n : ℕ`.
* `Polynomial.IsMonicOrthogonalOn.roots_interlace`: convenience wrapper on `IsMonicOrthogonalOn`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

section ContinuousInterlacing

private lemma nodup_sort_strictMono {s : Multiset ℝ} (hnd : s.Nodup) :
    ∀ {i j : ℕ} (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length),
      i < j → (s.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[j] := fun hi hj hij ↦
  lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s (· ≤ ·)) _ _ hi hj hij)
    fun heq ↦ by
      have hndL : (s.sort (· ≤ ·)).Nodup := by rwa [← Multiset.coe_nodup, Multiset.sort_eq]
      exact hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndL)
        (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) heq))

private lemma eq_C_leadingCoeff_mul_nodal_sort {P : ℝ[X]} (hsplits : P.Splits) :
    let l := P.roots.sort (· ≤ ·)
    P = C P.leadingCoeff * Lagrange.nodal Finset.univ (fun j : Fin l.length ↦ l[j.val]'j.isLt) := by
  intro l
  have hP_eq : P = C P.leadingCoeff * (l.map (fun r ↦ X - C r)).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq P.roots (· ≤ ·)]
    exact hsplits.eq_prod_roots
  have hprod : (l.map (fun r ↦ X - C r)).prod =
      ∏ j : Fin l.length, (X - C (l[j.val]'j.isLt)) := by
    rw [← Fin.prod_univ_getElem (l.map (fun r ↦ X - C r))]
    refine Finset.prod_equiv (finCongr (List.length_map _)) (fun _ ↦ by simp) fun j _ ↦ by simp
  conv_lhs => rw [hP_eq, hprod]
  rfl

private lemma eval_derivative_sort_mul_succ_neg {P : ℝ[X]} (hP : P ≠ 0) (hsplits : P.Splits)
    (hnd : P.roots.Nodup) (i : ℕ) (hi : i + 1 < (P.roots.sort (· ≤ ·)).length) :
    P.derivative.eval ((P.roots.sort (· ≤ ·))[i]'(by omega)) *
      P.derivative.eval ((P.roots.sort (· ≤ ·))[i + 1]'hi) < 0 := by
  classical
  set l := P.roots.sort (· ≤ ·)
  let f : Fin l.length → ℝ := fun j ↦ l[j.val]'j.isLt
  have hP_eq : P = C P.leadingCoeff * Lagrange.nodal Finset.univ f :=
    eq_C_leadingCoeff_mul_nodal_sort hsplits
  have hderiv_at : ∀ (k : ℕ) (hk : k < l.length),
      P.derivative.eval (l[k]'hk) =
        P.leadingCoeff * ∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin l.length),
          (l[k]'hk - l[j.val]'j.isLt) := fun k hk ↦ by
    have hnod := Lagrange.eval_nodal_derivative_eval_node_eq (v := f)
      (Finset.mem_univ (⟨k, hk⟩ : Fin l.length))
    rw [Lagrange.eval_nodal] at hnod
    conv_lhs => rw [hP_eq]
    rw [derivative_C_mul, eval_mul, eval_C]; exact congrArg (P.leadingCoeff * ·) hnod
  rw [hderiv_at i (by omega), hderiv_at (i + 1) hi]
  let fi : Fin l.length := ⟨i, by omega⟩; let fi1 : Fin l.length := ⟨i + 1, hi⟩
  have hpair :
      (P.leadingCoeff * ∏ j ∈ Finset.univ.erase fi, (l[i]'(by omega) - l[j.val]'j.isLt)) *
      (P.leadingCoeff * ∏ j ∈ Finset.univ.erase fi1, (l[i + 1]'hi - l[j.val]'j.isLt)) =
      P.leadingCoeff ^ 2 *
        ((l[i]'(by omega) - l[i + 1]'hi) * (l[i + 1]'hi - l[i]'(by omega)) *
          ∏ j ∈ (Finset.univ.erase fi).erase fi1,
            ((l[i]'(by omega) - l[j.val]'j.isLt) * (l[i + 1]'hi - l[j.val]'j.isLt))) := by
    have hmem1 : fi1 ∈ Finset.univ.erase fi :=
      Finset.mem_erase.mpr ⟨by simp [fi, fi1], Finset.mem_univ _⟩
    have hmem2 : fi ∈ Finset.univ.erase fi1 :=
      Finset.mem_erase.mpr ⟨by simp [fi, fi1], Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem1, ← Finset.mul_prod_erase _ _ hmem2,
      ← Finset.erase_right_comm (s := Finset.univ) (a := fi) (b := fi1), Finset.prod_mul_distrib]
    simp only [fi, fi1]; ring
  rw [hpair]
  refine mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP))
    (mul_neg_of_neg_of_pos
      (by nlinarith [nodup_sort_strictMono hnd (by omega) hi (Nat.lt_succ_self i)])
      (Finset.prod_pos fun j hj ↦ ?_))
  have hval1 : j.val ≠ i + 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hval0 : j.val ≠ i := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
  by_cases hlt : j.val < i
  · nlinarith [nodup_sort_strictMono hnd j.isLt (by omega) hlt,
      nodup_sort_strictMono hnd j.isLt hi (Nat.lt_succ_of_lt hlt)]
  · nlinarith [nodup_sort_strictMono hnd (by omega) j.isLt (by omega : i < j.val),
      nodup_sort_strictMono hnd hi j.isLt (by omega : i + 1 < j.val)]

private lemma monic_threeTerm_recurrence_pos {I : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2)) {Q : ℕ → ℝ[X]}
    (hmonic : ∀ m, (Q m).Monic) (hdeg : ∀ m, (Q m).natDegree = m)
    (horth : ∀ m k, m ≠ k → I (Q m * Q k) = 0) :
    ∃ α β : ℕ → ℝ, (∀ m, 0 < β m) ∧ Q 1 = (X - C (α 0)) * Q 0 ∧
      ∀ m, Q (m + 2) = (X - C (α (m + 1))) * Q (m + 1) - C (β m) * Q m := by
  have hdeg' : ∀ m, (Q m).degree = m := fun m ↦ by
    rw [degree_eq_natDegree (hmonic m).ne_zero, hdeg m]
  obtain ⟨a, b, c, _, h0, hrec⟩ := exists_threeTermRecurrence_of_orthogonal hdeg' horth
    (fun m ↦ by rw [← sq]; exact (hpos (Q m) (hmonic m).ne_zero).ne')
  have ha_one : ∀ m, a m = 1 := fun m ↦ by
    cases m with
    | zero =>
      have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
      have hQ0 : Q 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (hdeg 0)
      have hQ1 : (Q 1).coeff 1 = 1 := by simpa [hdeg 1] using (hmonic 1).coeff_natDegree
      simp only [hQ0, mul_one, coeff_X_one, coeff_add, coeff_C_mul, hQ1] at h1
      rw [coeff_C, ite_eq_right one_ne_zero, add_zero] at h1; exact h1.symm
    | succ k =>
      have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff (k + 2)) (hrec k)
      have hLHS : (X * Q (k + 1)).coeff (k + 2) = 1 := by
        rw [coeff_X_mul]; simpa [hdeg (k + 1)] using (hmonic (k + 1)).coeff_natDegree
      have hQ2 : (Q (k + 2)).coeff (k + 2) = 1 := by
        simpa [hdeg (k + 2)] using (hmonic (k + 2)).coeff_natDegree
      rw [hLHS, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, hQ2,
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg (k + 1)]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; omega),
        mul_one, mul_zero, mul_zero, add_zero, add_zero] at h1
      exact h1.symm
  have hc_pos : ∀ m, 0 < c (m + 1) := fun m ↦ by
    have hmul := congrArg (fun p ↦ I (p * Q m)) (hrec m)
    rw [add_mul, add_mul, map_add, map_add,
      show C (a (m + 1)) * Q (m + 2) * Q m = a (m + 1) • (Q (m + 2) * Q m) by
        rw [smul_eq_C_mul]; ring,
      show C (b (m + 1)) * Q (m + 1) * Q m = b (m + 1) • (Q (m + 1) * Q m) by
        rw [smul_eq_C_mul]; ring,
      show C (c (m + 1)) * Q m * Q m = c (m + 1) • (Q m ^ 2) by rw [smul_eq_C_mul, sq]; ring,
      map_smul, map_smul, map_smul, horth (m + 2) m (by omega), horth (m + 1) m (by omega),
      smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul,
      show X * Q (m + 1) * Q m = Q (m + 1) * (X * Q m) by ring] at hmul
    have hsub : (X * Q m - Q (m + 1)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      by_cases h0' : X * Q m - Q (m + 1) = 0
      · rw [h0', degree_zero]; exact WithBot.bot_lt_coe (m + 1)
      · rw [degree_eq_natDegree h0']
        have hle : (X * Q m - Q (m + 1)).natDegree ≤ m + 1 :=
          (natDegree_sub_le _ _).trans (max_le
            (by rw [mul_comm, natDegree_mul_X (hmonic m).ne_zero, hdeg m]) (hdeg (m + 1)).le)
        have hne : (X * Q m - Q (m + 1)).natDegree ≠ m + 1 := fun heq ↦ leadingCoeff_ne_zero.mpr h0'
          (by rw [leadingCoeff, heq, coeff_sub, coeff_X_mul,
                show (Q m).coeff m = 1 by simpa [hdeg m] using (hmonic m).coeff_natDegree,
                show (Q (m + 1)).coeff (m + 1) = 1 by
                  simpa [hdeg (m + 1)] using (hmonic (m + 1)).coeff_natDegree, sub_self])
        exact_mod_cast lt_of_le_of_ne hle hne
    have hP : IsOrthogonalFamily I Q :=
      ⟨fun k ↦ ⟨hdeg k, (hmonic k).ne_zero⟩, horth, fun k ↦ (hpos (Q k) (hmonic k).ne_zero).ne'⟩
    have horth_sub := hP.apply_mul_eq_zero_of_degree_lt hsub
    rw [mul_sub, map_sub, sub_eq_zero, ← sq] at horth_sub
    rw [horth_sub] at hmul
    nlinarith [hpos (Q (m + 1)) (hmonic (m + 1)).ne_zero, hpos (Q m) (hmonic m).ne_zero]
  refine ⟨b, fun m ↦ c (m + 1), hc_pos, ?_, fun m ↦ ?_⟩
  · rw [ha_one 0, map_one, one_mul] at h0; linear_combination -h0
  · have hm := hrec m; rw [ha_one (m + 1), map_one, one_mul] at hm; linear_combination -hm

private lemma christoffel_darboux_confluent_pos {I : ℝ[X] →ₗ[ℝ] ℝ}
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2)) {Q : ℕ → ℝ[X]}
    (hmonic : ∀ m, (Q m).Monic) (hdeg : ∀ m, (Q m).natDegree = m)
    (horth : ∀ m k, m ≠ k → I (Q m * Q k) = 0) (n : ℕ) (x : ℝ) :
    0 < (Q (n + 1)).derivative.eval x * (Q n).eval x -
        (Q (n + 1)).eval x * (Q n).derivative.eval x := by
  obtain ⟨α, β, hβ, h0, hrec⟩ := monic_threeTerm_recurrence_pos hpos hmonic hdeg horth
  induction n with
  | zero =>
    have hQ0 : Q 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (hdeg 0)
    have hQ1 : Q 1 = X - C (α 0) := by simpa [hQ0] using h0
    simp [hQ0, hQ1]
  | succ k ih =>
    have hval := congrArg (eval x) (hrec k)
    have hder := congrArg (fun p : ℝ[X] ↦ p.derivative.eval x) (hrec k)
    simp only [eval_sub, eval_mul, eval_X, eval_C] at hval
    rw [derivative_sub, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, derivative_C_mul] at hder
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C] at hder
    have hid :
        (Q (k + 2)).derivative.eval x * (Q (k + 1)).eval x -
          (Q (k + 2)).eval x * (Q (k + 1)).derivative.eval x =
        ((Q (k + 1)).eval x) ^ 2 + β k * ((Q (k + 1)).derivative.eval x * (Q k).eval x -
          (Q (k + 1)).eval x * (Q k).derivative.eval x) := by rw [hval, hder]; ring
    rw [hid]
    linarith [sq_nonneg ((Q (k + 1)).eval x), mul_pos (hβ k) ih]

/-- **Standard orthogonal polynomial root interlacing**: for any orthogonal sequence `P : ℕ → ℝ[X]`
with respect to a nonnegative integrable weight `w` on `s : Set ℝ` satisfying `0 < ∫ x in s, w x`,
if `P 0 ≠ 0`, `∀ n, (P n).natDegree = n`, and `P` is pairwise orthogonal, then for every `n : ℕ`
the ordered roots of `P (n + 1)` and `P n` strictly interlace. -/
theorem continuous_orthogonal_roots_interlace {s : Set ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hw_pos : 0 < ∫ x in s, w x) (P : ℕ → ℝ[X]) (hP0 : P 0 ≠ 0)
    (hdeg : ∀ n, (P n).natDegree = n)
    (horth : ∀ m n, m ≠ n → ∫ x in s, (P m).eval x * (P n).eval x * w x = 0) (n : ℕ) :
    let a := (P (n + 1)).roots.sort (· ≤ ·)
    let b := (P n).roots.sort (· ≤ ·)
    ∃ (ha : a.length = n + 1) (hb : b.length = n),
      ∀ (i : ℕ) (hi : i < n),
        a[i]'(by omega) < b[i]'(by omega) ∧ b[i]'(by omega) < a[i + 1]'(by omega) := by
  classical
  let I := weightedPolyFunctional s w hInt
  have hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < I (p ^ 2) :=
    weightedPolyFunctional_sq_pos_of_pos hw_nonneg hInt hw_pos
  have hPne : ∀ m, P m ≠ 0 := fun m ↦ by
    cases m with | zero => exact hP0 | succ k => intro h0; have := hdeg (k + 1); simp [h0] at this
  have hlc_ne : ∀ m, (P m).leadingCoeff ≠ 0 := fun m ↦ leadingCoeff_ne_zero.mpr (hPne m)
  let Q : ℕ → ℝ[X] := fun m ↦ C (P m).leadingCoeff⁻¹ * P m
  have hQmonic : ∀ m, (Q m).Monic := fun m ↦ by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (hlc_ne m)]
  have hQdeg : ∀ m, (Q m).natDegree = m := fun m ↦ by
    rw [natDegree_C_mul (inv_ne_zero (hlc_ne m)), hdeg m]
  have hQroots : ∀ m, (Q m).roots = (P m).roots := fun m ↦
    roots_C_mul (P m) (inv_ne_zero (hlc_ne m))
  have hQorth : ∀ m k, m ≠ k → I (Q m * Q k) = 0 := fun m k hmk ↦ by
    rw [show Q m * Q k = ((P m).leadingCoeff⁻¹ * (P k).leadingCoeff⁻¹) • (P m * P k) by
        dsimp only [Q]; rw [smul_eq_C_mul, C_mul]; ring, map_smul, weightedPolyFunctional_apply]
    simp_rw [eval_mul]
    rw [horth m k hmk, smul_zero]
  have hQfam : IsOrthogonalFamily I Q :=
    ⟨fun m ↦ ⟨hQdeg m, (hQmonic m).ne_zero⟩, hQorth, fun m ↦ (hpos (Q m) (hQmonic m).ne_zero).ne'⟩
  have hsplit : ∀ m, (Q m).Splits ∧ (Q m).roots.Nodup := fun m ↦
    splits_and_nodup_of_continuous_orthogonal hw_nonneg hInt hw_pos (hQdeg m)
      (fun R hR ↦ by
        have h0 := hQfam.apply_mul_eq_zero_of_degree_lt hR
        rw [weightedPolyFunctional_apply] at h0
        simpa only [eval_mul] using h0)
  set a := (P (n + 1)).roots.sort (· ≤ ·) with ha_def
  set b := (P n).roots.sort (· ≤ ·) with hb_def
  have ha_eq : a = (Q (n + 1)).roots.sort (· ≤ ·) := by rw [ha_def, hQroots]
  have hb_eq : b = (Q n).roots.sort (· ≤ ·) := by rw [hb_def, hQroots]
  have ha_len : a.length = n + 1 := by
    rw [ha_eq, Multiset.length_sort, (hsplit (n + 1)).1.natDegree_eq_card_roots.symm, hQdeg (n + 1)]
  have hb_len : b.length = n := by
    rw [hb_eq, Multiset.length_sort, (hsplit n).1.natDegree_eq_card_roots.symm, hQdeg n]
  refine ⟨ha_len, hb_len, fun i hi ↦ ?_⟩
  have hcd_root : ∀ (k : ℕ) (hk : k < n),
      ∃ c ∈ Set.Ioo (a[k]'(by omega)) (a[k + 1]'(by omega)), (Q n).eval c = 0 := fun k hk ↦ by
    have ha_root : ∀ (j : ℕ) (hj : j < a.length), (Q (n + 1)).eval (a[j]'hj) = 0 := fun j hj ↦
      (mem_roots (hQmonic (n + 1)).ne_zero).mp <| by
        rw [← Multiset.mem_sort (· ≤ ·), ← ha_eq]; exact List.getElem_mem _
    have hcd1 := christoffel_darboux_confluent_pos hpos hQmonic hQdeg hQorth n (a[k]'(by omega))
    have hcd2 := christoffel_darboux_confluent_pos hpos hQmonic hQdeg hQorth n (a[k + 1]'(by omega))
    rw [ha_root k (by omega), zero_mul, sub_zero] at hcd1
    rw [ha_root (k + 1) (by omega), zero_mul, sub_zero] at hcd2
    have hder_neg : (Q (n + 1)).derivative.eval (a[k]'(by omega)) *
        (Q (n + 1)).derivative.eval (a[k + 1]'(by omega)) < 0 := by
      simpa [← ha_eq] using eval_derivative_sort_mul_succ_neg (hQmonic (n + 1)).ne_zero
        (hsplit (n + 1)).1 (hsplit (n + 1)).2 k (by rw [← ha_eq]; omega)
    have hQn_neg : (Q n).eval (a[k]'(by omega)) * (Q n).eval (a[k + 1]'(by omega)) < 0 := by
      nlinarith [mul_pos hcd1 hcd2]
    have hlt_a : a[k]'(by omega) < a[k + 1]'(by omega) := by
      have h := nodup_sort_strictMono (hsplit (n + 1)).2
        (show k < ((Q (n + 1)).roots.sort (· ≤ ·)).length by rw [← ha_eq]; omega)
        (show k + 1 < ((Q (n + 1)).roots.sort (· ≤ ·)).length by rw [← ha_eq]; omega)
        (Nat.lt_succ_self k)
      simpa [ha_eq] using h
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hQn_neg.ne) with hneg | hpos_v
    · exact intermediate_value_Ioo hlt_a.le (Q n).continuous.continuousOn ⟨hneg, by nlinarith⟩
    · exact intermediate_value_Ioo' hlt_a.le (Q n).continuous.continuousOn ⟨by nlinarith, hpos_v⟩
  choose c hcIoo hc_root using fun k : Fin n ↦ hcd_root k.val k.isLt
  have hc_mono : StrictMono c := fun j k hjk ↦ by
    have h2 : a[j.val + 1]'(by omega) ≤ a[k.val]'(by omega) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with heq | hlt
      · exact le_of_eq (by congr 1)
      · have h := nodup_sort_strictMono (hsplit (n + 1)).2
          (show j.val + 1 < ((Q (n + 1)).roots.sort (· ≤ ·)).length by rw [← ha_eq]; omega)
          (show k.val < ((Q (n + 1)).roots.sort (· ≤ ·)).length by rw [← ha_eq]; omega) hlt
        exact (by simpa [ha_eq] using h : a[j.val + 1]'(by omega) < a[k.val]'(by omega)).le
    exact lt_trans (lt_of_lt_of_le (hcIoo j).2 h2) (hcIoo k).1
  have hb_mono : StrictMono (fun k : Fin n ↦ b[k.val]'(by omega)) := fun j k hjk ↦ by
    have h := nodup_sort_strictMono (hsplit n).2
      (show j.val < ((Q n).roots.sort (· ≤ ·)).length by rw [← hb_eq]; omega)
      (show k.val < ((Q n).roots.sort (· ≤ ·)).length by rw [← hb_eq]; omega) hjk
    simpa [hb_eq] using h
  have hrange_b :
      Set.range (fun k : Fin n ↦ b[k.val]'(by omega)) = ((Q n).roots.toFinset : Set ℝ) := by
    ext r
    simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.mem_sort (· ≤ ·),
      ← hb_eq]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ List.getElem_mem _, fun hr ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr; exact ⟨⟨k, by omega⟩, rfl⟩⟩
  have hrange_c : Set.range c = ((Q n).roots.toFinset : Set ℝ) := by
    have hsub : Finset.univ.image c ⊆ (Q n).roots.toFinset := fun r hr ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
      exact Multiset.mem_toFinset.mpr ((mem_roots (hQmonic n).ne_zero).mpr (hc_root k))
    have hcard : (Finset.univ.image c).card = (Q n).roots.toFinset.card := by
      rw [Finset.card_image_of_injective _ hc_mono.injective, Finset.card_fin,
        Multiset.toFinset_card_of_nodup (hsplit n).2, ← Multiset.length_sort (· ≤ ·), ← hb_eq,
        hb_len]
    rw [← Finset.eq_of_subset_of_card_le hsub hcard.ge, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  have hc_eq_b : c = fun k : Fin n ↦ b[k.val]'(by omega) :=
    (hc_mono.range_inj_of_wellFoundedLT hb_mono).mp (hrange_c.trans hrange_b.symm)
  simpa [congrFun hc_eq_b ⟨i, hi⟩] using hcIoo ⟨i, hi⟩

/-- Root interlacing for `IsMonicOrthogonalOn` when `0 ≤ w` on `s`. -/
theorem IsMonicOrthogonalOn.roots_interlace {s : Set ℝ} {w : ℝ → ℝ}
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w P h)
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) (n : ℕ) :
    let a := (P (n + 1)).roots.sort (· ≤ ·)
    let b := (P n).roots.sort (· ≤ ·)
    ∃ (ha : a.length = n + 1) (hb : b.length = n),
      ∀ (i : ℕ) (hi : i < n),
        a[i]'(by omega) < b[i]'(by omega) ∧ b[i]'(by omega) < a[i + 1]'(by omega) :=
  continuous_orthogonal_roots_interlace hw_nonneg hO.integrableOn_pow_mul_weight
    hO.integral_pos_zero P (hO.monic 0).ne_zero hO.natDegree
    (fun _ _ hmn ↦ hO.integral_mul_eq_zero hmn) n

end ContinuousInterlacing

end Polynomial

end
