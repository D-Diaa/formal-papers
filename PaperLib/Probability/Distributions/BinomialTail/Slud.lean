/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Slud's Binomial–Poisson–Gaussian Lower Tail Inequality

Slud's (1977) Binomial–Poisson–Gaussian lower tail chain for `Bin(n, p)`:
whenever `k ≤ n ^ 2 * p / (n + 1) - 1`, `Bin(n, p).real (Set.Ici k)` dominates
`(poissonMeasure (n * p)).real (Set.Ici k)`, and for `1 ≤ k ≤ lam` the Poisson upper tail
dominates `1 - (1 / 2) * TauCeti.Real.erfc ((lam - k) / √(2 * lam))`, together with the
sharpness witness `(n, p, k) = (2, 1 / 2, 2)` showing reversal above the mean.

## Main declarations

* `ProbabilityTheory.regularizedIncompleteBeta_ge_regularizedGamma`:
  Slud's Binomial–Poisson bound in regularized incomplete beta/gamma form.
* `ProbabilityTheory.poissonMeasure_real_Ici_le_binomial_real_Ici`:
  Slud's Binomial–Poisson lower tail inequality for `Bin(n, p)` and `poissonMeasure`.
* `ProbabilityTheory.one_sub_half_erfc_le_regularizedGamma`:
  Slud's Poisson–Gaussian lower tail inequality in regularized incomplete gamma form.
* `ProbabilityTheory.one_sub_half_erfc_le_poissonMeasure_real_Ici`:
  Slud's Poisson–Gaussian lower tail inequality for `poissonMeasure`.
* `ProbabilityTheory.slud_binomial_lower_tail`:
  combined Slud Binomial–Poisson–Gaussian lower tail chain.
* `ProbabilityTheory.binomial_real_Ici_lt_poissonMeasure_real_Ici_witness`:
  threshold reversal witness at `(n, p, k) = (2, 1 / 2, 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology unitInterval

namespace ProbabilityTheory

private lemma binomial_real_Ici_eq_sum (n : ℕ) (p : unitInterval) (k : ℕ) :
    Bin(n, p).real (Set.Ici k) =
      ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) :=
  (TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p).trans
    (TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p).symm

private def pbProb : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | p :: ps, 0 => (1 - p) * pbProb ps 0
  | p :: ps, k + 1 => (1 - p) * pbProb ps (k + 1) + p * pbProb ps k

private lemma pbProb_nonneg : ∀ (ps : List ℝ), (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) → ∀ k, 0 ≤ pbProb ps k
  | [], _, 0 => zero_le_one
  | [], _, _ + 1 => le_rfl
  | p :: ps, hps, 0 => mul_nonneg (sub_nonneg.mpr (hps p List.mem_cons_self).2)
      (pbProb_nonneg ps (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) 0)
  | p :: ps, hps, k + 1 =>
    have hp := hps p List.mem_cons_self
    have hps' := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (pbProb_nonneg ps hps' (k + 1)))
      (mul_nonneg hp.1 (pbProb_nonneg ps hps' k))

private lemma pbProb_eq_zero_of_length_lt :
    ∀ (ps : List ℝ) {k : ℕ}, ps.length < k → pbProb ps k = 0
  | [], _ + 1, _ => rfl
  | _ :: _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: ps, k + 1, hk => by
    have hk' : ps.length < k := by simpa using hk
    simp [pbProb, pbProb_eq_zero_of_length_lt ps hk',
      pbProb_eq_zero_of_length_lt ps (hk'.trans (Nat.lt_succ_self k))]

private lemma pbProb_replicate (n : ℕ) (p : ℝ) (k : ℕ) :
    pbProb (List.replicate n p) k = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [pbProb]
  | succ n ih => cases k with
    | zero => simp [List.replicate_succ, pbProb, ih 0]; ring
    | succ k =>
      simp only [List.replicate_succ, pbProb, ih (k + 1), ih k]
      rcases le_or_gt (k + 1) n with hkn | hkn
      · rw [show n + 1 - (k + 1) = n - k by omega, Nat.choose_succ_succ', Nat.cast_add,
          show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkn) with rfl | _
        · simp [pow_succ]; ring
        · simp [Nat.choose_eq_zero_of_lt hkn, Nat.choose_eq_zero_of_lt (by omega : n < k),
            Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]

private lemma pbProb_perm {ps qs : List ℝ} (h : ps.Perm qs) (k : ℕ) :
    pbProb ps k = pbProb qs k := by
  induction h generalizing k with
  | nil => rfl
  | cons _ _ ih => cases k <;> simp [pbProb, ih]
  | swap _ _ _ => cases k with
    | zero => simp [pbProb]; ring | succ k => cases k <;> simp [pbProb] <;> ring
  | trans _ _ ih1 ih2 => exact (ih1 k).trans (ih2 k)

private lemma perm_cons_eraseIdx :
    ∀ (ps : List ℝ) (i : Fin ps.length), ps.Perm (ps[i] :: ps.eraseIdx i)
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => List.Perm.refl _
  | p :: ps, ⟨i + 1, hi⟩ => by
    have hi' : i < ps.length := Nat.lt_of_succ_lt_succ hi
    change (p :: ps).Perm ((ps[i]'hi') :: p :: ps.eraseIdx i)
    exact ((perm_cons_eraseIdx ps ⟨i, hi'⟩).cons p).trans (List.Perm.swap _ p _)

private lemma list_sum_eq_sum_fin : ∀ (ps : List ℝ), ps.sum = ∑ i : Fin ps.length, ps[i]
  | [] => by simp
  | _ :: ps => by
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    congr 1; exact list_sum_eq_sum_fin ps

private lemma pbProb_eraseIdx (ps : List ℝ) (i : Fin ps.length) (k : ℕ) :
    pbProb ps k = (1 - ps[i]) * pbProb (ps.eraseIdx i) k +
      if k = 0 then 0 else ps[i] * pbProb (ps.eraseIdx i) (k - 1) := by
  rw [pbProb_perm (perm_cons_eraseIdx ps i) k]; cases k <;> simp [pbProb]

private lemma mul_pbProb_succ_eq_sum (ps : List ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * pbProb ps (k + 1) =
      ∑ i : Fin ps.length, ps[i] * pbProb (ps.eraseIdx i) k := by
  induction ps generalizing k with
  | nil => simp [pbProb]
  | cons p ps ih =>
    change _ = ∑ i : Fin (ps.length + 1), (p :: ps)[i.val] * pbProb ((p :: ps).eraseIdx i) k
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, pbProb]
    simp_rw [← Fin.getElem_fin]
    cases k with
    | zero =>
      have h0 : ∑ i : Fin ps.length, ps[i] * pbProb (p :: ps.eraseIdx i) 0 =
          (1 - p) * ∑ i : Fin ps.length, ps[i] * pbProb (ps.eraseIdx i) 0 := by
        simp only [pbProb, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h0, ← ih 0]; simp only [zero_add, Nat.cast_one, one_mul]; ring
    | succ k =>
      have h1 : ∑ i : Fin ps.length, ps[i] * pbProb (p :: ps.eraseIdx i) (k + 1) =
          (1 - p) * ∑ i : Fin ps.length, ps[i] * pbProb (ps.eraseIdx i) (k + 1) +
          p * ∑ i : Fin ps.length, ps[i] * pbProb (ps.eraseIdx i) k := by
        simp only [pbProb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, ← ih (k + 1), ← ih k]; push_cast; ring

private lemma pbProb_sum_range_eq_one :
    ∀ (ps : List ℝ), ∑ j ∈ Finset.range (ps.length + 1), pbProb ps j = 1
  | [] => by simp [pbProb]
  | p :: ps => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [pbProb, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs : pbProb ps 0 + ∑ j ∈ Finset.range (ps.length + 1), pbProb ps (j + 1) =
        ∑ j ∈ Finset.range (ps.length + 1), pbProb ps j := by
      rw [add_comm, ← Finset.sum_range_succ' (fun j ↦ pbProb ps j) (ps.length + 1),
        Finset.sum_range_succ, pbProb_eq_zero_of_length_lt ps (Nat.lt_succ_self _), add_zero]
    linear_combination (1 - p) * hs + pbProb_sum_range_eq_one ps

private lemma pbProb_pred_le : ∀ (ps : List ℝ), (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) →
    ∀ {k : ℕ}, 1 ≤ k → (k : ℝ) ≤ ps.sum → pbProb ps (k - 1) ≤ pbProb ps k
  | [], _, k, hk, hsum => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp at hsum; linarith
  | ps, hps, 1, _, hsum => by
    simp only [Nat.sub_self]
    have h1 : pbProb ps 1 - ps.sum * pbProb ps 0 =
        ∑ i : Fin ps.length, ps[i] ^ 2 * pbProb (ps.eraseIdx i) 0 := by
      have hm := mul_pbProb_succ_eq_sum ps 0; simp only [zero_add, Nat.cast_one, one_mul] at hm
      rw [hm, list_sum_eq_sum_fin, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he := pbProb_eraseIdx ps i 0; simp only [↓reduceIte] at he; rw [he]; ring
    have hnn : 0 ≤ pbProb ps 1 - ps.sum * pbProb ps 0 := by
      rw [h1]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
        (pbProb_nonneg _ (fun q hq ↦ hps q (List.mem_of_mem_eraseIdx hq)) 0)
    linarith [mul_nonneg (sub_nonneg.mpr (by simpa using hsum)) (pbProb_nonneg ps hps 0)]
  | ps, hps, k + 2, _, hsum => by
    have ih : ∀ i : Fin ps.length, pbProb (ps.eraseIdx i) k ≤ pbProb (ps.eraseIdx i) (k + 1) :=
      fun i ↦ by
        have hs : (ps.eraseIdx i).sum + ps[i] = ps.sum := by
          simpa [List.sum_cons, add_comm] using (perm_cons_eraseIdx ps i).sum_eq.symm
        have hk2 : ((k + 2 : ℕ) : ℝ) ≤ ps.sum := hsum; push_cast at hk2
        simpa using pbProb_pred_le (ps.eraseIdx i)
          (fun q hq ↦ hps q (List.mem_of_mem_eraseIdx hq)) (k := k + 1) (by omega)
          (by push_cast; linarith [hs, (hps ps[i] (List.getElem_mem i.2)).2])
    have hdiff : ((k + 2 : ℕ) : ℝ) * pbProb ps (k + 2) - ps.sum * pbProb ps (k + 1) =
        ∑ i : Fin ps.length,
          ps[i] ^ 2 * (pbProb (ps.eraseIdx i) (k + 1) - pbProb (ps.eraseIdx i) k) := by
      rw [mul_pbProb_succ_eq_sum ps (k + 1), list_sum_eq_sum_fin, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he := pbProb_eraseIdx ps i (k + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at he
      rw [he]; ring
    have hnn : 0 ≤ ((k + 2 : ℕ) : ℝ) * pbProb ps (k + 2) - ps.sum * pbProb ps (k + 1) := by
      rw [hdiff]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (ih i))
    have hprod : 0 ≤ (ps.sum - ((k + 2 : ℕ) : ℝ)) * pbProb ps (k + 1) :=
      mul_nonneg (by linarith) (pbProb_nonneg ps hps (k + 1))
    simpa [Nat.add_sub_cancel] using le_of_mul_le_mul_left
      (by linarith : ((k + 2 : ℕ) : ℝ) * pbProb ps (k + 1) ≤ _ * pbProb ps (k + 2)) (by positivity)

private def pbTail (ps : List ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.Ico k (ps.length + 1), pbProb ps j

private lemma pbTail_perm {ps qs : List ℝ} (h : ps.Perm qs) (k : ℕ) :
    pbTail ps k = pbTail qs k := by
  simp only [pbTail, h.length_eq]; exact Finset.sum_congr rfl fun j _ ↦ pbProb_perm h j

private lemma pbTail_cons (a : ℝ) (ps : List ℝ) (k : ℕ) :
    pbTail (a :: ps) k = pbTail ps k + a * (if k = 0 then 0 else pbProb ps (k - 1)) := by
  cases k with
  | zero =>
    simp only [pbTail, ↓reduceIte, mul_zero, add_zero, Nat.Ico_zero_eq_range]
    rw [pbProb_sum_range_eq_one (a :: ps), pbProb_sum_range_eq_one ps]
  | succ k =>
    simp only [pbTail, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rcases le_or_gt (k + 1) (ps.length + 1) with hk | hk
    · have hc : ∀ j ∈ Finset.Ico (k + 1) (ps.length + 2),
          pbProb (a :: ps) j = (1 - a) * pbProb ps j + a * pbProb ps (j - 1) := fun j hj ↦ by
        rcases j with _ | j'; · exact absurd (Finset.mem_Ico.mp hj).1 (by omega)
        · simp [pbProb]
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ j ∈ Finset.Ico (k + 1) (ps.length + 2), pbProb ps j =
          ∑ j ∈ Finset.Ico (k + 1) (ps.length + 1), pbProb ps j by
          rw [Finset.sum_Ico_succ_top hk, pbProb_eq_zero_of_length_lt ps (Nat.lt_succ_self _),
            add_zero],
        show ∑ j ∈ Finset.Ico (k + 1) (ps.length + 2), pbProb ps (j - 1) =
          pbProb ps k + ∑ j ∈ Finset.Ico (k + 1) (ps.length + 1), pbProb ps j by
          rw [← Finset.sum_Ico_add (fun j ↦ pbProb ps (j - 1)) k (ps.length + 1) 1]
          simpa [Nat.add_sub_cancel_left] using
            Finset.sum_eq_sum_Ico_succ_bot (f := fun j ↦ pbProb ps j) hk]; ring
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega),
        Finset.sum_empty, Finset.sum_empty, pbProb_eq_zero_of_length_lt ps (by omega)]; ring

private lemma pbTail_robinHood {a b a' b' : ℝ} {ps : List ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hsum : a' + b' = a + b) (hprod : a * b ≤ a' * b')
    (hmode : (if k = 1 then 0 else pbProb ps (k - 2)) ≤ pbProb ps (k - 1)) :
    pbTail (a' :: b' :: ps) k ≤ pbTail (a :: b :: ps) k := by
  rcases k with _ | k; · omega
  have h2 (u v : ℝ) : pbTail (u :: v :: ps) (k + 1) = pbTail ps (k + 1) + (u + v) * pbProb ps k +
      u * v * ((if k = 0 then 0 else pbProb ps (k - 1)) - pbProb ps k) := by
    cases k <;> simp [pbTail_cons, pbProb] <;> ring
  have hm : (if k = 0 then 0 else pbProb ps (k - 1)) ≤ pbProb ps k := by
    rcases k with _ | k <;> simpa using hmode
  rw [h2 a' b', h2 a b, hsum]; nlinarith [sub_nonpos.mpr hm]

private lemma pbTail_replicate_step {m k : ℕ} {lam : ℝ} (hm : 1 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam_le : lam ≤ m) (hk1 : 1 ≤ k) (hslud : (k : ℝ) ≤ (m : ℝ) * lam / ((m : ℝ) + 1) - 1) :
    pbTail (List.replicate (m + 1) (lam / ((m : ℝ) + 1))) k ≤
      pbTail (List.replicate m (lam / (m : ℝ))) k := by
  set p := lam / (m : ℝ); set q := lam / ((m : ℝ) + 1)
  let sL : ℕ → List ℝ :=
    fun r ↦ List.replicate r q ++ List.replicate (m - r) p ++ [r * (p - q)]
  have hp0 : 0 ≤ p := div_nonneg hlam0 (Nat.cast_nonneg m)
  have hp1 : p ≤ 1 := (div_le_one (by exact_mod_cast hm)).mpr hlam_le
  have hq0 : 0 ≤ q := div_nonneg hlam0 (by positivity)
  have hq_le_p : q ≤ p := by
    rcases eq_or_lt_of_le hlam0 with rfl | _
    · simp [p, q]
    · exact div_le_div_of_nonneg_left hlam0 (by exact_mod_cast hm) (by linarith)
  have hq1 : q ≤ 1 := hq_le_p.trans hp1
  have hstep : ∀ r < m, pbTail (sL (r + 1)) k ≤ pbTail (sL r) k := fun r hr ↦ by
    let rest := List.replicate r q ++ List.replicate (m - r - 1) p
    have hperm0 : (sL r).Perm (p :: ((r : ℝ) * (p - q)) :: rest) := by
      dsimp only [sL, rest]; rw [show m - r = (m - r - 1) + 1 by omega, List.replicate_succ]
      exact (List.perm_append_singleton _ _).trans
        ((List.perm_middle.cons _).trans (List.Perm.swap _ _ _))
    have hperm1 : (sL (r + 1)).Perm (q :: (((r + 1 : ℕ) : ℝ) * (p - q)) :: rest) := by
      dsimp only [sL, rest]
      rw [show m - (r + 1) = m - r - 1 by omega, List.replicate_succ, List.cons_append]
      exact (List.perm_append_singleton _ _).trans (List.Perm.swap _ _ _)
    rw [pbTail_perm hperm1 k, pbTail_perm hperm0 k]
    have hrm : ∀ w ∈ rest, 0 ≤ w ∧ w ≤ 1 := fun w hw ↦ by
      simp only [rest, List.mem_append, List.mem_replicate] at hw
      rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact ⟨hq0, hq1⟩; exact ⟨hp0, hp1⟩]
    have hprod : p * ((r : ℝ) * (p - q)) ≤ q * (((r + 1 : ℕ) : ℝ) * (p - q)) := by
      have hmr : 0 ≤ (m : ℝ) - r := sub_nonneg.mpr (Nat.cast_le.mpr hr.le)
      have hd : q * (((r + 1 : ℕ) : ℝ) * (p - q)) - p * ((r : ℝ) * (p - q)) =
          ((m : ℝ) - r) * lam ^ 2 / ((m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) := by
        simp only [p, q]; push_cast; field_simp; ring
      linarith [show 0 ≤ ((m : ℝ) - r) * lam ^ 2 / ((m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) by positivity]
    refine pbTail_robinHood hk1 (by push_cast; ring) hprod ?_
    by_cases hk1' : k = 1
    · simp only [hk1', ↓reduceIte, Nat.sub_self]; exact pbProb_nonneg rest hrm 0
    · simp only [hk1', ↓reduceIte]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hk_le : (k : ℝ) + 1 ≤ m := by
        have h1 : (k : ℝ) + 1 ≤ (m : ℝ) * lam / ((m : ℝ) + 1) := by linarith
        have h2 : (m : ℝ) * lam / ((m : ℝ) + 1) ≤ (m : ℝ) ^ 2 / ((m : ℝ) + 1) := by
          gcongr; nlinarith
        have h3 : (m : ℝ) ^ 2 / ((m : ℝ) + 1) < m := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        exact_mod_cast (Nat.cast_lt.mp (by push_cast; exact lt_of_le_of_lt (h1.trans h2) h3)).le
      have hlam_lb : ((k : ℝ) + 1) * ((m : ℝ) + 1) / m ≤ lam := by
        rw [div_le_iff₀ hm_pos]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp
          (by linarith : (k : ℝ) + 1 ≤ (m : ℝ) * lam / ((m : ℝ) + 1))]
      have hsub : ((m - r - 1 : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) - 1 := by
        rw [show m - r - 1 = m - (r + 1) by omega, Nat.cast_sub (by omega : r + 1 ≤ m)]
        push_cast; ring
      have hmp : (m : ℝ) * p = lam := by simp only [p]; field_simp [hm_pos.ne']
      have hmq : (m : ℝ) * (p - q) = q := by simp only [p, q]; field_simp [hm_pos.ne']; ring
      have hr_le : (r : ℝ) * (p - q) ≤ q := by
        have : (r : ℝ) ≤ m := by exact_mod_cast hr.le
        nlinarith [sub_nonneg.mpr hq_le_p]
      have hrest : rest.sum = lam - p - (r : ℝ) * (p - q) := by
        simp only [rest, List.sum_append, List.sum_replicate, nsmul_eq_mul, hsub]; linarith
      have hsum_ge : ((k - 1 : ℕ) : ℝ) ≤ rest.sum := by
        rw [Nat.cast_sub hk1, hrest]
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hlam_ge : lam - p - q =
            lam * (((m : ℝ) ^ 2 - m - 1) / ((m : ℝ) * ((m : ℝ) + 1))) := by
          simp only [p, q]; field_simp [hm_pos.ne', hm1.ne']; ring
        have hm2_nn : 0 ≤ (m : ℝ) ^ 2 - (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
          nlinarith
        have h1 : ((k : ℝ) + 1) * ((m : ℝ) ^ 2 - m - 1) / (m : ℝ) ^ 2 ≤
            lam * (((m : ℝ) ^ 2 - m - 1) / ((m : ℝ) * ((m : ℝ) + 1))) := by
          have hs := mul_le_mul_of_nonneg_right hlam_lb
            (by positivity : 0 ≤ ((m : ℝ) ^ 2 - m - 1) / ((m : ℝ) * ((m : ℝ) + 1)))
          rw [show ((k : ℝ) + 1) * ((m : ℝ) + 1) / m *
              (((m : ℝ) ^ 2 - m - 1) / ((m : ℝ) * ((m : ℝ) + 1))) =
              ((k : ℝ) + 1) * ((m : ℝ) ^ 2 - m - 1) / (m : ℝ) ^ 2 by
              field_simp [hm_pos.ne', hm1.ne']] at hs; linarith
        have h2 : (k : ℝ) - 1 ≤ ((k : ℝ) + 1) * ((m : ℝ) ^ 2 - m - 1) / (m : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]
          nlinarith [show ((k : ℝ) + 1) * ((m : ℝ) ^ 2 - m - 1) - ((k : ℝ) - 1) * (m : ℝ) ^ 2 =
            2 * (m : ℝ) ^ 2 - ((k : ℝ) + 1) * ((m : ℝ) + 1) by ring]
        push_cast; linarith
      simpa [show k - 1 - 1 = k - 2 by omega] using pbProb_pred_le rest hrm (by omega) hsum_ge
  have hrec : ∀ r ≤ m, pbTail (sL r) k ≤ pbTail (sL 0) k := fun r hr ↦ by
    induction r with
    | zero => exact le_rfl
    | succ r ih => exact (hstep r (by omega)).trans (ih (by omega))
  have hperm0 : (sL 0).Perm (0 :: List.replicate m p) := by simp [sL]
  have hpermm : (sL m).Perm (List.replicate (m + 1) q) := by
    have hmq : (m : ℝ) * (p - q) = q := by
      simp only [p, q]; field_simp [(by positivity : (m : ℝ) ≠ 0)]; ring
    simp [sL, hmq, List.replicate_succ]
  have hc := hrec m le_rfl
  rwa [pbTail_perm hpermm k, pbTail_perm hperm0 k, pbTail_cons, zero_mul, add_zero] at hc

private lemma pbTail_replicate_eq_binomial (m : ℕ) (p : unitInterval) (k : ℕ) :
    pbTail (List.replicate m (p : ℝ)) k = Bin(m, p).real (Set.Ici k) := by
  simp only [pbTail, List.length_replicate,
    show Finset.Ico k (m + 1) = Finset.Icc k m from by ext j; simp]
  rw [binomial_real_Ici_eq_sum]; exact Finset.sum_congr rfl fun j _ ↦ pbProb_replicate m p j

private lemma poissonMeasure_real_Ici_eq_regularizedGamma (lam : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    Po(lam).real (Set.Ici k) = TauCeti.regularizedGamma k (lam : ℝ) := by
  rw [show (Set.Ici k : Set ℕ) = {j | k - 1 < j} by ext j; simp; omega,
    TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma]
  congr 1; exact_mod_cast (by omega : k - 1 + 1 = k)

private lemma tendsto_binomial_tail_poisson (k : ℕ) (lam : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ pbTail (List.replicate m ((lam : ℝ) / (m : ℝ))) k)
      atTop (𝓝 (Po(lam).real (Set.Ici k))) := by
  have hpo : Po(lam).real (Set.Ici k) =
      1 - ∑ j ∈ Finset.range k, Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j ! : ℝ) := by
    have hc : (Set.Ici k : Set ℕ) = (Finset.range k : Set ℕ)ᶜ := by ext j; simp
    rw [hc, probReal_compl_eq_one_sub .of_discrete, ← sum_measureReal_singleton]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ poissonMeasure_real_singleton lam j
  rw [hpo]
  have hterm : ∀ j : ℕ, Tendsto (fun m : ℕ ↦
      (m.choose j : ℝ) * ((lam : ℝ) / m) ^ j * (1 - (lam : ℝ) / m) ^ (m - j))
      atTop (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j ! : ℝ))) := fun j ↦ by
    have hchoose : Tendsto (fun m : ℕ ↦ (m.choose j : ℝ) / (m : ℝ) ^ j)
        atTop (𝓝 (1 / (j ! : ℝ))) := by
      have hp : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range j, (1 - (i : ℝ) / m)) / (j ! : ℝ))
          atTop (𝓝 ((∏ _i ∈ Finset.range j, (1 : ℝ)) / (j ! : ℝ))) :=
        (tendsto_finsetProd (Finset.range j) fun i _ ↦ by
          simpa using tendsto_const_nhds.sub
            ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).div_const _
      simp only [Finset.prod_const_one] at hp
      refine hp.congr' (eventually_atTop.mpr ⟨max j 1, fun m hm ↦ ?_⟩)
      have hjm : j ≤ m := (le_max_left j 1).trans hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdesc : (m.descFactorial j : ℝ) = (m.choose j : ℝ) * (j ! : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m j).trans (mul_comm _ _)
      have hpe : ∏ i ∈ Finset.range j, (1 - (i : ℝ) / m) =
          (m.descFactorial j : ℝ) / (m : ℝ) ^ j := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
          show (m : ℝ) ^ j = ∏ _i ∈ Finset.range j, (m : ℝ) from by simp, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; field_simp [hm0]
      rw [hpe, hdesc]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j), hm0]
    have hexp : Tendsto (fun m : ℕ ↦ (1 - (lam : ℝ) / m) ^ (m - j))
        atTop (𝓝 (Real.exp (-(lam : ℝ)))) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 - (lam : ℝ) / m) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      have hdiv := ((tendsto_one_add_div_pow_exp (-(lam : ℝ))).comp
        tendsto_natCast_atTop_atTop).div (by simpa using h1.pow j) one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' (eventually_atTop.mpr ⟨max j (⌈(lam : ℝ)⌉₊ + 1), fun m hm ↦ ?_⟩)
      have hjm : j ≤ m := (le_max_left _ _).trans hm
      have hm_gt : (lam : ℝ) < m := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by
        have := (le_max_right j (⌈(lam : ℝ)⌉₊ + 1)).trans hm; omega))
      have hne : 1 - (lam : ℝ) / m ≠ 0 :=
        sub_ne_zero.mpr ((div_lt_one (lt_of_le_of_lt lam.coe_nonneg hm_gt)).mpr hm_gt).ne'
      change (1 + -(lam : ℝ) / (m : ℝ)) ^ m / (1 - (lam : ℝ) / m) ^ j =
        (1 - (lam : ℝ) / m) ^ (m - j)
      rw [show 1 + -(lam : ℝ) / (m : ℝ) = 1 - (lam : ℝ) / m by ring, div_eq_mul_inv,
        ← pow_sub₀ _ hne hjm]
    refine (by convert (hchoose.mul_const ((lam : ℝ) ^ j)).mul hexp using 2; ring :
      Tendsto (fun m : ℕ ↦ (m.choose j : ℝ) / (m : ℝ) ^ j * (lam : ℝ) ^ j *
        (1 - (lam : ℝ) / m) ^ (m - j)) atTop _).congr'
      (eventually_atTop.mpr ⟨max j 1, fun m hm ↦ by
        have hm0 : (m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (le_max_right j 1).trans hm; omega)
        dsimp only; rw [div_pow]; field_simp [hm0]⟩)
  have hsum := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_finsetSum (Finset.range k) fun j _ ↦ hterm j)
  refine hsum.congr' (eventually_atTop.mpr ⟨max k 1, fun m hm ↦ ?_⟩)
  have hkm : k ≤ m := (le_max_left k 1).trans hm
  have hsplit : Finset.range (m + 1) = Finset.range k ∪ Finset.Ico k (m + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (m + 1)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
  have htotal : ∑ j ∈ Finset.range (m + 1), pbProb (List.replicate m ((lam : ℝ) / m)) j = 1 := by
    have h1 := add_pow ((lam : ℝ) / m) (1 - (lam : ℝ) / m) m
    rw [add_sub_cancel, one_pow] at h1; simp_rw [pbProb_replicate]
    exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h1.symm
  simp only [pbTail, List.length_replicate, pbProb_replicate]
  rw [hsplit, Finset.sum_union hdisj] at htotal; simp only [pbProb_replicate] at htotal; linarith

/-- **Slud's Binomial–Poisson lower tail inequality** in incomplete-beta / incomplete-gamma form:
for `1 ≤ k`, `0 ≤ p ≤ 1`, and `(k : ℝ) ≤ (n : ℝ) ^ 2 * p / ((n : ℝ) + 1) - 1`,
`regularizedGamma k (n * p) ≤ regularizedIncompleteBeta k (n - k + 1) p`. -/
theorem regularizedIncompleteBeta_ge_regularizedGamma {n k : ℕ} {p : ℝ}
    (hk : 1 ≤ k) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hslud : (k : ℝ) ≤ (n : ℝ) ^ 2 * p / ((n : ℝ) + 1) - 1) :
    TauCeti.regularizedGamma k ((n : ℝ) * p) ≤
      TauCeti.regularizedIncompleteBeta k ((n : ℝ) - k + 1) p := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ by
    subst h; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp at hslud; linarith
  let p' : unitInterval := ⟨p, hp0, hp1⟩
  let lam : ℝ≥0 := ⟨(n : ℝ) * p, mul_nonneg (Nat.cast_nonneg n) hp0⟩
  have hlam_le : (lam : ℝ) ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) hp1
  have hmono : ∀ m : ℕ, n ≤ m → pbTail (List.replicate m ((lam : ℝ) / m)) k ≤
      pbTail (List.replicate n ((lam : ℝ) / n)) k := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      have hnd : 1 ≤ n + d := by omega
      have hslud_nd :
          (k : ℝ) ≤ ((n + d : ℕ) : ℝ) * (lam : ℝ) / (((n + d : ℕ) : ℝ) + 1) - 1 := by
        refine hslud.trans ?_
        have hratio : (n : ℝ) / ((n : ℝ) + 1) ≤ ((n + d : ℕ) : ℝ) / (((n + d : ℕ) : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (n : ℝ) ≤ (n + d : ℕ) by exact_mod_cast (by omega : n ≤ n + d)]
        have h1 : (n : ℝ) ^ 2 * p / ((n : ℝ) + 1) = (lam : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) := by
          change _ = ((n : ℝ) * p) * _; ring
        have h2 : ((n + d : ℕ) : ℝ) * (lam : ℝ) / (((n + d : ℕ) : ℝ) + 1) =
            (lam : ℝ) * (((n + d : ℕ) : ℝ) / (((n + d : ℕ) : ℝ) + 1)) := by ring
        rw [h1, h2]; linarith [mul_le_mul_of_nonneg_left hratio lam.coe_nonneg]
      have hstep := pbTail_replicate_step hnd lam.coe_nonneg
        (hlam_le.trans (by exact_mod_cast (by omega : n ≤ n + d))) hk hslud_nd
      rw [show n + (d + 1) = (n + d) + 1 by omega,
        show ((n + d + 1 : ℕ) : ℝ) = ((n + d : ℕ) : ℝ) + 1 by push_cast; ring]
      exact hstep.trans (ih (by omega))
  have hlim := le_of_tendsto (tendsto_binomial_tail_poisson k lam)
    (eventually_atTop.mpr ⟨n, fun m hm ↦ hmono m hm⟩)
  have hrep : pbTail (List.replicate n ((lam : ℝ) / n)) k = Bin(n, p').real (Set.Ici k) := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [show (lam : ℝ) / n = p by change (n : ℝ) * p / n = p; exact mul_div_cancel_left₀ _ hn0]
    exact pbTail_replicate_eq_binomial n p' k
  have hbin := TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta (n := n) (m := k) p'
  change Bin(n, p').real (Set.Ici k) =
    TauCeti.regularizedIncompleteBeta k ((n : ℝ) - k + 1) p at hbin
  rw [poissonMeasure_real_Ici_eq_regularizedGamma lam hk] at hlim
  change TauCeti.regularizedGamma k ((n : ℝ) * p) ≤ _ at hlim; linarith

/-- **Slud's Binomial–Poisson lower tail inequality**: for `n : ℕ`, `p : unitInterval`, and
`k : ℕ` with `(k : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) / ((n : ℝ) + 1) - 1`,
`(poissonMeasure ((n : ℝ) * (p : ℝ)).toNNReal).real (Set.Ici k) ≤ Bin(n, p).real (Set.Ici k)`. -/
theorem poissonMeasure_real_Ici_le_binomial_real_Ici (n : ℕ) (p : unitInterval) (k : ℕ)
    (hslud : (k : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) / ((n : ℝ) + 1) - 1) :
    (poissonMeasure ((n : ℝ) * (p : ℝ)).toNNReal).real (Set.Ici k) ≤
      Bin(n, p).real (Set.Ici k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ by ext j; simp, probReal_univ, probReal_univ]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have h := regularizedIncompleteBeta_ge_regularizedGamma hk1 p.2.1 p.2.2 hslud
    have hbin := TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta (n := n) (m := k) p
    change Bin(n, p).real (Set.Ici k) =
      TauCeti.regularizedIncompleteBeta k ((n : ℝ) - k + 1) (p : ℝ) at hbin
    have hpo := poissonMeasure_real_Ici_eq_regularizedGamma ((n : ℝ) * (p : ℝ)).toNNReal hk1
    rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) p.2.1)] at hpo; linarith

/-- **Slud's Poisson–Gaussian lower tail inequality** in regularized incomplete-gamma form:
for `1 ≤ k` and `(k : ℝ) ≤ lam`,
`1 - (1 / 2) * TauCeti.Real.erfc ((lam - k) / √(2 * lam)) ≤ TauCeti.regularizedGamma k lam`. -/
theorem one_sub_half_erfc_le_regularizedGamma {k : ℕ} {lam : ℝ}
    (hk : 1 ≤ k) (hkl : (k : ℝ) ≤ lam) :
    1 - (1 / 2 : ℝ) * TauCeti.Real.erfc ((lam - k) / Real.sqrt (2 * lam)) ≤
      TauCeti.regularizedGamma k lam := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let rhs : ℝ → ℝ := fun x ↦ 1 - (1 / 2 : ℝ) * TauCeti.Real.erfc ((x - k) / Real.sqrt (2 * x))
  let g : ℝ → ℝ := fun x ↦ TauCeti.regularizedGamma k x - rhs x
  have hrhs_d : ∀ x : ℝ, 0 < x → HasDerivAt rhs
      ((x + k) / (2 * Real.sqrt (2 * Real.pi) * x ^ (3 / 2 : ℝ)) *
        Real.exp (-((x - k) ^ 2 / (2 * x)))) x := fun x hx ↦ by
    have harg : HasDerivAt (fun y : ℝ ↦ (y - k) / Real.sqrt (2 * y))
        ((x + k) / (2 * Real.sqrt 2 * x ^ (3 / 2 : ℝ))) x := by
      refine (((hasDerivAt_id' x).sub_const (k : ℝ)).div
        (((hasDerivAt_id' x).const_mul 2).sqrt (by positivity))
        (Real.sqrt_ne_zero'.mpr (by positivity))).congr_deriv ?_
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two x]
      field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      rw [Real.sq_sqrt hx.le, Real.sq_sqrt zero_le_two]; ring
    refine (((TauCeti.Real.hasDerivAt_erfc ((x - k) / Real.sqrt (2 * x))).comp x harg).const_mul
      (1 / 2 : ℝ)).const_sub 1 |>.congr_deriv ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sqrt_mul zero_le_two]; field_simp [hx.ne']
  let ratio : ℝ → ℝ := fun x ↦
    (2 * Real.sqrt (2 * Real.pi) * Real.exp (-k) / ((k - 1)! : ℝ)) *
      (x ^ ((k : ℝ) + 1 / 2) / (x + k)) * Real.exp (-x / 2 + (k : ℝ) ^ 2 / (2 * x))
  have hratio_pos : ∀ x : ℝ, 0 < x → 0 < ratio x := fun x hx ↦ by positivity
  have hratio_k : ratio k < 1 := by
    have hrob := Real.stirling_robbins_lt_factorial hk
    have hfac_rec : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ, Nat.cast_mul, ← this]
    have hpow : ((k : ℝ) / Real.exp 1) ^ k = (k : ℝ) ^ k * Real.exp (-k) := by
      rw [div_pow, Real.exp_neg, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one]
    have hlt_fac : Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k < (k ! : ℝ) := by
      have h1 : 1 < Real.exp (1 / (12 * (k : ℝ) + 1)) := Real.one_lt_exp_iff.mpr (by positivity)
      nlinarith [mul_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * k))
        (pow_pos (div_pos hk_pos (Real.exp_pos 1)) k)]
    have hratio_eq :
        ratio k = Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k / (k ! : ℝ) := by
      dsimp only [ratio]
      rw [show (k : ℝ) ^ ((k : ℝ) + 1 / 2) = (k : ℝ) ^ k * Real.sqrt k by
          rw [Real.rpow_add hk_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow],
        show Real.exp (-(k : ℝ) / 2 + (k : ℝ) ^ 2 / (2 * k)) = 1 by
          rw [show -(k : ℝ) / 2 + (k : ℝ) ^ 2 / (2 * k) = 0 by field_simp [hk_pos.ne']; ring,
            Real.exp_zero],
        mul_one, hfac_rec, hpow, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      field_simp [hk_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))).ne']; ring
    rwa [hratio_eq, div_lt_one (by positivity : (0 : ℝ) < (k ! : ℝ))]
  have hlog_anti : StrictAntiOn (fun x ↦ Real.log (ratio x)) (Set.Ici (k : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (k : ℝ)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx0 : 0 < x := hk_pos.trans_le hx
      refine ((Real.continuousAt_log (hratio_pos x hx0).ne').comp ?_).continuousWithinAt
      exact (continuousAt_const.mul ((Real.continuousAt_rpow_const x _ (Or.inl hx0.ne')).div
        (continuousAt_id.add continuousAt_const) (by dsimp; linarith))).mul
        (Real.continuous_exp.continuousAt.comp ((continuousAt_id.neg.div_const 2).add
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by dsimp; linarith))))
    · rw [interior_Ici] at hx; have hx0 : 0 < x := hk_pos.trans hx
      have hpow_d :=
        (Real.hasDerivAt_rpow_const (p := (k : ℝ) + 1 / 2) (Or.inl hx0.ne')).congr_deriv
          (by ring_nf : _ = (((k : ℝ) + 1 / 2) * x ^ ((k : ℝ) - 1 / 2)))
      have hexp_d : HasDerivAt (fun y : ℝ ↦ -y / 2 + (k : ℝ) ^ 2 / (2 * y))
          (-1 / 2 - (k : ℝ) ^ 2 / (2 * x ^ 2)) x :=
        (((hasDerivAt_id' x).neg.div_const 2).add
          ((((hasDerivAt_id' x).const_mul 2).inv (by positivity)).const_mul
            ((k : ℝ) ^ 2))).congr_deriv (by field_simp [hx0.ne']; ring)
      have hlog_d := (((hpow_d.div ((hasDerivAt_id' x).add_const (k : ℝ)) (by positivity)).const_mul
          (2 * Real.sqrt (2 * Real.pi) * Real.exp (-k) / ((k - 1)! : ℝ))).mul
          hexp_d.exp).log (hratio_pos x hx0).ne'
      have hval : deriv (fun y ↦ Real.log (ratio y)) x =
          -((x - k) ^ 2 / (2 * x ^ 2) + (x - k) / (2 * x * (x + k))) := by
        have hdl : deriv (fun y ↦ Real.log (ratio y)) x = _ := hlog_d.deriv
        rw [hdl]
        have hrel : x ^ ((k : ℝ) + 1 / 2) = x * x ^ ((k : ℝ) - 1 / 2) := by
          rw [show (k : ℝ) + 1 / 2 = 1 + ((k : ℝ) - 1 / 2) by ring, Real.rpow_add hx0,
            Real.rpow_one]
        simp only [Pi.mul_apply, Pi.div_apply]; rw [hrel]
        field_simp [hx0.ne', (by positivity : x + k ≠ 0),
          (Real.rpow_pos_of_pos hx0 _).ne', (Real.exp_pos _).ne']; ring
      rw [hval, neg_lt_zero]; have : 0 < x - k := sub_pos.mpr hx; positivity
  have hderiv_neg : ∀ x : ℝ, (k : ℝ) < x → deriv g x < 0 := fun x hx ↦ by
    have hx0 : 0 < x := hk_pos.trans hx
    have hdg : deriv g x = _ :=
      ((TauCeti.hasDerivAt_regularizedGamma hk_pos hx0).sub (hrhs_d x hx0)).deriv
    rw [hdg]
    have hgk : Real.Gamma (k : ℝ) = ((k - 1)! : ℝ) := by
      rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : k = (k - 1) + 1),
        Real.Gamma_nat_eq_factorial]
    have hreq : x ^ ((k : ℝ) - 1) * Real.exp (-x) / Real.Gamma k = ratio x *
        ((x + k) / (2 * Real.sqrt (2 * Real.pi) * x ^ (3 / 2 : ℝ)) *
          Real.exp (-((x - k) ^ 2 / (2 * x)))) := by
      have hps : x ^ ((k : ℝ) + 1 / 2) = x ^ ((k : ℝ) - 1) * x ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hes : Real.exp (-k) * Real.exp (-x / 2 + (k : ℝ) ^ 2 / (2 * x)) *
          Real.exp (-((x - k) ^ 2 / (2 * x))) = Real.exp (-x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hx0.ne']; ring
      rw [hgk, ← hes]; dsimp only [ratio]; rw [hps]
      field_simp [hx0.ne', (Real.rpow_pos_of_pos hx0 _).ne']
    have hlt1 : ratio x < 1 := ((Real.log_lt_log_iff (hratio_pos x hx0) (hratio_pos k hk_pos)).mp
      (hlog_anti (Set.mem_Ici.mpr le_rfl) hx.le hx)).trans hratio_k
    have hrhs_pos : 0 < (x + k) / (2 * Real.sqrt (2 * Real.pi) * x ^ (3 / 2 : ℝ)) *
        Real.exp (-((x - k) ^ 2 / (2 * x))) := by positivity
    rw [hreq]; nlinarith
  have hg_anti : StrictAntiOn g (Set.Ici (k : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (k : ℝ)) ?_ fun x hx ↦
      hderiv_neg x (by simpa [interior_Ici] using hx)
    refine (TauCeti.continuous_regularizedGamma k).continuousOn.sub fun x hx ↦ ?_
    have hxpos : 0 < x := hk_pos.trans_le hx
    exact (continuousAt_const.sub (continuousAt_const.mul
      (TauCeti.Real.continuous_erfc.continuousAt.comp ((continuousAt_id.sub continuousAt_const).div
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul continuousAt_id))
        (Real.sqrt_ne_zero'.mpr (mul_pos zero_lt_two hxpos)))))).continuousWithinAt
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have harg_lim : Tendsto (fun x : ℝ ↦ (x - k) / Real.sqrt (2 * x)) atTop atTop := by
      have hleft : Tendsto (fun x : ℝ ↦ 1 - (k : ℝ) / x) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at hleft
      refine (hleft.pos_mul_atTop zero_lt_one (Real.tendsto_sqrt_atTop.comp
        ((tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop).atTop_div_const zero_lt_two))).congr'
        (eventually_atTop.mpr ⟨1, fun x hx ↦ by
          have hx0 : 0 < x := by linarith
          dsimp only [Function.comp_def, id_eq]
          rw [Real.sqrt_div hx0.le, Real.sqrt_mul zero_le_two]
          field_simp [hx0.ne', (Real.sqrt_pos.mpr hx0).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
          rw [Real.sq_sqrt hx0.le]; ring⟩)
    have h2 : Tendsto rhs atTop (𝓝 (1 - (1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.sub ((TauCeti.Real.tendsto_erfc_atTop.comp harg_lim).const_mul (1 / 2))
    simpa [g] using (TauCeti.tendsto_regularizedGamma_atTop hk_pos).sub h2
  have hg_nn : 0 ≤ g lam := le_of_tendsto hg_lim
    (eventually_atTop.mpr ⟨lam, fun x hx ↦ hg_anti.antitoneOn hkl (hkl.trans hx) hx⟩)
  dsimp only [g, rhs] at hg_nn; linarith

/-- **Slud's Poisson–Gaussian lower tail inequality**: for `lam : ℝ≥0` and `k : ℕ` with `1 ≤ k`
and `(k : ℝ) ≤ lam`,
`1 - (1 / 2) * TauCeti.Real.erfc (((lam : ℝ) - k) / √(2 * lam)) ≤`
`(poissonMeasure lam).real (Set.Ici k)`. -/
theorem one_sub_half_erfc_le_poissonMeasure_real_Ici {lam : ℝ≥0} {k : ℕ}
    (hk : 1 ≤ k) (hkl : (k : ℝ) ≤ lam) :
    1 - (1 / 2 : ℝ) * TauCeti.Real.erfc (((lam : ℝ) - k) / Real.sqrt (2 * (lam : ℝ))) ≤
      (poissonMeasure lam).real (Set.Ici k) := by
  rw [poissonMeasure_real_Ici_eq_regularizedGamma lam hk]
  exact one_sub_half_erfc_le_regularizedGamma hk hkl

/-- **Slud's (1977) Binomial–Poisson–Gaussian lower tail inequality**: for `n : ℕ`,
`p : unitInterval`, and `k : ℕ` with `(k : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) / ((n : ℝ) + 1) - 1`,
the Gaussian lower bound, Poisson tail, and Binomial tail satisfy the Slud chain. -/
theorem slud_binomial_lower_tail (n : ℕ) (p : unitInterval) (k : ℕ)
    (hslud : (k : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) / ((n : ℝ) + 1) - 1) :
    1 - (1 / 2 : ℝ) *
        TauCeti.Real.erfc (((n : ℝ) * (p : ℝ) - k) / Real.sqrt (2 * ((n : ℝ) * (p : ℝ)))) ≤
        (poissonMeasure ((n : ℝ) * (p : ℝ)).toNNReal).real (Set.Ici k) ∧
      (poissonMeasure ((n : ℝ) * (p : ℝ)).toNNReal).real (Set.Ici k) ≤
        Bin(n, p).real (Set.Ici k) := by
  refine ⟨?_, poissonMeasure_real_Ici_le_binomial_real_Ici n p k hslud⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ by ext j; simp, probReal_univ]
    linarith [TauCeti.Real.erfc_pos
      (((n : ℝ) * (p : ℝ) - (0 : ℕ)) / Real.sqrt (2 * ((n : ℝ) * (p : ℝ))))]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hlam_ge : (k : ℝ) ≤ ((n : ℝ) * (p : ℝ)).toNNReal := by
      rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) p.2.1)]
      have hnp : (n : ℝ) ^ 2 * (p : ℝ) / ((n : ℝ) + 1) ≤ (n : ℝ) * (p : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [p.2.1]
      linarith
    have h := one_sub_half_erfc_le_poissonMeasure_real_Ici hk1 hlam_ge
    rwa [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) p.2.1)] at h

/-- **Sharpness witness for Slud's Binomial–Poisson threshold**: at `n = 2`, `p = 1 / 2`, `k = 2`
(where `k > n * p`), the Binomial–Poisson comparison reverses. -/
theorem binomial_real_Ici_lt_poissonMeasure_real_Ici_witness :
    Bin(2, ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩).real (Set.Ici 2) <
      (poissonMeasure 1).real (Set.Ici 2) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hbin : Bin(2, p).real (Set.Ici 2) = 1 / 4 := by rw [binomial_real_Ici_eq_sum]; norm_num [p]
  have hpo : (poissonMeasure 1).real (Set.Ici 2) = 1 - 2 * Real.exp (-1) := by
    have hc : (Set.Ici (2 : ℕ) : Set ℕ) = (Finset.range 2 : Set ℕ)ᶜ := by ext j; simp
    rw [hc, probReal_compl_eq_one_sub .of_discrete, ← sum_measureReal_singleton]
    norm_num [Finset.sum_range_succ, poissonMeasure_real_singleton]; ring
  have hexp : 8 / 3 < Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg zero_le_one 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have hneg : 2 * Real.exp (-1) < 3 / 4 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 1)]; linarith
  rw [hbin, hpo]; linarith

end ProbabilityTheory
