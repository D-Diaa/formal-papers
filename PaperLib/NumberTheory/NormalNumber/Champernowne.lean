/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.Normal
public import PaperLib.NumberTheory.NormalNumber.Basic
public import PaperLib.NumberTheory.NormalNumber.ChampernowneSeq

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pillai's Equivalence and Base-`b` Champernowne Constants

This module proves Pillai's word-frequency equivalence between Borel normality on `ℕ → Fin b`
(`InfiniteWord.IsNormal`, `PaperLib.Nat.IsNormalWordSeq`) and real base-`b` normality
(`Real.IsNormalInBase` applied to greedy fractional digits), and constructs Champernowne's real
constant `PaperLib.Real.champernowneConst b hb` for every integer base `b ≥ 2` from the canonical
digit stream `PaperLib.Nat.champernowneSeq b hb`
(`PaperLib.NumberTheory.NormalNumber.ChampernowneSeq`), proving that
`PaperLib.Real.champernowneConst b hb` is normal in base `b` and irrational.

## Main definitions

* `PaperLib.Real.champernowneConst`: the base-`b` Champernowne real constant for `b ≥ 2`.

## Main results

* `PaperLib.InfiniteWord.subwordCount_eq_wordOccurrenceCount_infPrefix`,
  `PaperLib.InfiniteWord.isNormal_iff_isNormalWordSeq`: equivalence of `InfiniteWord.IsNormal`
  and `PaperLib.Nat.IsNormalWordSeq` on `ℕ → Fin b`.
* `PaperLib.Real.IsNormalInBase.isNormal_digits_fract`,
  `PaperLib.Real.IsNormalInBase.isNormalWordSeq_digits_fract`,
  `PaperLib.Real.isNormalInBase_of_isNormalWordSeq`,
  `PaperLib.Real.isNormalInBase_iff_isNormalWordSeq`,
  `PaperLib.Real.isNormalInBase_iff_isNormal_digits_fract`: Pillai's characterization of
  `Real.IsNormalInBase` by finite-word asymptotic frequencies of `Real.digits (Int.fract α) b`.
* `PaperLib.Real.champernowneConst_def`, `PaperLib.Real.isProperDigits_champernowneSeq`,
  `PaperLib.Real.champernowneConst_pos`, `PaperLib.Real.champernowneConst_lt_one`,
  `PaperLib.Real.champernowneConst_mem_Ico`, `PaperLib.Real.digits_champernowneConst`,
  `PaperLib.Real.digits_fract_champernowneConst`: properness of `PaperLib.Nat.champernowneSeq`,
  `(0, 1)` bounds, and greedy digit recovery.
* `PaperLib.InfiniteWord.isNormal_champernowneSeq`,
  `PaperLib.Real.isNormalInBase_champernowneConst`,
  `PaperLib.Real.isNormalInBase_champernowneConst_ten`,
  `PaperLib.Real.irrational_champernowneConst`,
  `PaperLib.Real.champernowneSeq_ten_prefix_thirteen`: normality and irrationality of
  `PaperLib.Real.champernowneConst` for all `b ≥ 2` and concrete decimal prefix check.

## References

* É. Borel, *Les probabilités dénombrables et leurs applications arithmétiques*,
  Rend. Circ. Mat. Palermo **27** (1909), 247–271, doi:10.1007/bf03019651.
* D. G. Champernowne, *The construction of decimals normal in the scale of ten*,
  J. London Math. Soc. **s1-8** (1933), no. 4, 254–260, doi:10.1112/jlms/s1-8.4.254.
* S. S. Pillai, *On normal numbers*,
  Proc. Indian Acad. Sci. Sect. A **12** (1940), doi:10.1007/bf03173913.
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*, 6th ed., Oxford Univ. Press, 2008,
  doi:10.1093/oso/9780199219858.001.0001.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*,
  Lecture Notes in Math. **1651**, Springer, 1997, doi:10.1007/bfb0093404.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia Math. Appl. **90**,
  Cambridge Univ. Press, 2002, doi:10.1017/cbo9781107326019.

## Tags

normal number, Pillai's criterion, Champernowne constant, Borel normality, irrationality
-/

public section

open InfiniteWord Real

/-!
### 1. Equivalence of `InfiniteWord.IsNormal`, `PaperLib.Nat.IsNormalWordSeq`, and
`Real.IsNormalInBase`
-/

namespace PaperLib.InfiniteWord

open Filter
open scoped Topology

/-- For a nonempty word `w : Fin n → α` (`1 ≤ n`), `PaperLib.Nat.subwordCount s w (N + 1 - n)`
agrees with `InfiniteWord.wordOccurrenceCount (List.ofFn w) (List.infPrefix s N)`. -/
theorem subwordCount_eq_wordOccurrenceCount_infPrefix {α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (s : ℕ → α) (w : Fin n → α) (N : ℕ) :
    PaperLib.Nat.subwordCount s w (N + 1 - n) =
      wordOccurrenceCount (List.ofFn w) (List.infPrefix s N) := by
  have hlen : (List.ofFn w).length = n := List.length_ofFn
  have hu : 1 ≤ (List.ofFn w).length := by omega
  rw [wordOccurrenceCount_infPrefix_eq_card_filter s N hu, hlen, PaperLib.Nat.subwordCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  rw [List.infSlice_eq_ofFn, List.ofFn_inj, funext_iff]

private lemma tendsto_add_sub_nat_div_nat (n : ℕ) (f : ℕ → ℕ) {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ (f N : ℝ) / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (f (N + 1 - n) : ℝ) / ((N + 1 - n : ℕ) : ℝ)) atTop (𝓝 L) :=
  h.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B + n, fun _ hN ↦ by omega⟩)

private lemma tendsto_div_nat_of_add_sub {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ) {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ (f (N + 1 - n) : ℝ) / ((N + 1 - n : ℕ) : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (f N : ℝ) / (N : ℝ)) atTop (𝓝 L) := by
  have hshift := h.comp (tendsto_add_atTop_nat (n - 1))
  refine hshift.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hsub : N + (n - 1) + 1 - n = N := by omega
  dsimp only [Function.comp_def]
  rw [hsub]

/-- Borel normality `InfiniteWord.IsNormal` for `s : ℕ → Fin b` is equivalent to
`PaperLib.Nat.IsNormalWordSeq s`. -/
theorem isNormal_iff_isNormalWordSeq {b : ℕ} (s : ℕ → Fin b) :
    IsNormal s ↔ PaperLib.Nat.IsNormalWordSeq s := by
  rw [isNormal_iff_windowDenominator, PaperLib.Nat.isNormalWordSeq_iff]
  constructor
  · intro hs n hn w
    have hw := hs (List.ofFn w) (by simp [hn])
    simp only [List.length_ofFn, Fintype.card_fin, one_div, ← inv_pow] at hw
    refine tendsto_div_nat_of_add_sub hn (PaperLib.Nat.subwordCount s w) ?_
    refine hw.congr fun N ↦ ?_
    rw [subwordCount_eq_wordOccurrenceCount_infPrefix hn s w N]
  · intro hs u hu
    have hw := tendsto_add_sub_nat_div_nat u.length
      (PaperLib.Nat.subwordCount s fun t : Fin u.length ↦ u[t.1])
      (hs u.length hu fun t ↦ u[t.1])
    simp only [Fintype.card_fin, one_div, ← inv_pow]
    refine hw.congr fun N ↦ ?_
    rw [subwordCount_eq_wordOccurrenceCount_infPrefix hu, List.ofFn_getElem]

end PaperLib.InfiniteWord

namespace PaperLib.Real

open Filter
open scoped Topology

/-- If `α` is normal in base `b`, then its greedy base-`b` fractional digit sequence is a normal
infinite word in the sense of `InfiniteWord.IsNormal`. -/
theorem IsNormalInBase.isNormal_digits_fract {b : ℕ} [NeZero b] {α : ℝ} (hα : IsNormalInBase b α) :
    _root_.InfiniteWord.IsNormal (digits (Int.fract α) b) := by
  rw [_root_.InfiniteWord.isNormal_iff_windowDenominator]
  intro u hu
  let w : Fin u.length → Fin b := fun t ↦ u[t.1]
  have hwc := hα.tendsto_wordCount_div w
  have hsub_top : Tendsto (fun N : ℕ ↦ N + 1 - u.length) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B + u.length, fun _ hN ↦ by omega⟩
  have hshift := hwc.comp hsub_top
  simp only [Fintype.card_fin]
  refine hshift.congr fun N ↦ ?_
  have hwc_eq :
      _root_.InfiniteWord.wordOccurrenceCount u (List.infPrefix (digits (Int.fract α) b) N) =
        wordCount b α w (N + 1 - u.length) := by
    have h1 := PaperLib.InfiniteWord.subwordCount_eq_wordOccurrenceCount_infPrefix hu
      (digits (Int.fract α) b) w N
    have h2 : List.ofFn w = u := List.ofFn_getElem
    rw [h2] at h1
    rw [← h1, wordCount_eq_card_digits, PaperLib.Nat.subwordCount_def]
  dsimp only [Function.comp_def]
  rw [hwc_eq]

/-- If `α` is normal in base `b`, then its greedy base-`b` fractional digit sequence satisfies
`PaperLib.Nat.IsNormalWordSeq`. -/
theorem IsNormalInBase.isNormalWordSeq_digits_fract {b : ℕ} [NeZero b] {α : ℝ}
    (hα : IsNormalInBase b α) : PaperLib.Nat.IsNormalWordSeq (digits (Int.fract α) b) :=
  (PaperLib.InfiniteWord.isNormal_iff_isNormalWordSeq (digits (Int.fract α) b)).mp
    (IsNormalInBase.isNormal_digits_fract hα)

private def splitBlockEquiv (b m K n : ℕ) [NeZero b] :
    (Fin (m + K * n) → Fin b) ≃ (Fin m → Fin b) × (Fin K → Fin (b ^ n)) where
  toFun u :=
    (fun i ↦ u (Fin.castAdd (K * n) i),
     fun s ↦ Fin.radixBlockEquiv b n fun t ↦ u (Fin.natAdd m (finProdFinEquiv (s, t))))
  invFun p :=
    Fin.addCases p.1 fun r ↦ (Fin.radixBlockEquiv b n).symm (p.2 r.divNat) r.modNat
  left_inv u := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) i
    · simp
    · simp only [Fin.addCases_right]
      have hblk :
          (Fin.radixBlockEquiv b n).symm
            (Fin.radixBlockEquiv b n fun t ↦ u (Fin.natAdd m (finProdFinEquiv (r.divNat, t))))
            r.modNat =
            u (Fin.natAdd m (finProdFinEquiv (r.divNat, r.modNat))) :=
        congrFun ((Fin.radixBlockEquiv b n).left_inv _) r.modNat
      rw [hblk]
      exact congrArg (fun x ↦ (u (Fin.natAdd m x) : ℕ)) (finProdFinEquiv.apply_symm_apply r)
  right_inv p := by
    ext j
    · simp
    · dsimp only
      have hinner :
          (fun t : Fin n ↦
            Fin.addCases p.1
              (fun r ↦ (Fin.radixBlockEquiv b n).symm (p.2 r.divNat) r.modNat)
              (Fin.natAdd m (finProdFinEquiv (j, t)))) =
            (Fin.radixBlockEquiv b n).symm (p.2 j) := by
        ext t
        rw [Fin.addCases_right]
        have ⟨hdiv, hmod⟩ := Prod.mk.inj (finProdFinEquiv.left_inv (j, t))
        simp only [Equiv.toFun_as_coe] at hdiv hmod
        rw [hdiv, hmod]
      simp only [hinner, Equiv.apply_symm_apply]

private lemma splitBlockEquiv_symm_natAdd (b m K n : ℕ) [NeZero b]
    (p : (Fin m → Fin b) × (Fin K → Fin (b ^ n))) (s : Fin K) (t : Fin n) :
    (splitBlockEquiv b m K n).symm p (Fin.natAdd m (finProdFinEquiv (s, t))) =
      (Fin.radixBlockEquiv b n).symm (p.2 s) t := by
  change Fin.addCases p.1
      (fun r ↦ (Fin.radixBlockEquiv b n).symm (p.2 r.divNat) r.modNat)
      (Fin.natAdd m (finProdFinEquiv (s, t))) =
    (Fin.radixBlockEquiv b n).symm (p.2 s) t
  rw [Fin.addCases_right]
  have ⟨hdiv, hmod⟩ := Prod.mk.inj (finProdFinEquiv.left_inv (s, t))
  simp only [Equiv.toFun_as_coe] at hdiv hmod
  rw [hdiv, hmod]

private lemma sum_sq_indicator_sub_le (R K : ℕ) (hR : 1 ≤ R) (B_target : Fin R) :
    ∑ v : Fin K → Fin R,
        ((((Finset.univ : Finset (Fin K)).filter fun s ↦ v s = B_target).card : ℝ) -
          (K : ℝ) * (1 / (R : ℝ))) ^ 2 ≤
      (K : ℝ) * (R : ℝ) ^ K := by
  let θ : ℝ := 1 / (R : ℝ)
  let X : Fin K → (Fin K → Fin R) → ℝ := fun s v ↦ (if v s = B_target then 1 else 0) - θ
  have hsum_eq :
      ∀ v : Fin K → Fin R,
        (((Finset.univ : Finset (Fin K)).filter fun s ↦ v s = B_target).card : ℝ) -
          (K : ℝ) * θ = ∑ s : Fin K, X s v := fun v ↦ by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_boole]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hR) hR_pos.le
  have hoff : ∀ s₁ s₂ : Fin K, s₁ ≠ s₂ → ∑ v : Fin K → Fin R, X s₁ v * X s₂ v = 0 := by
    intro s₁ s₂ hne
    let e := Equiv.piSplitAt s₁ (fun _ : Fin K ↦ Fin R)
    rw [← Equiv.sum_comp e.symm (fun v ↦ X s₁ v * X s₂ v), Fintype.sum_prod_type]
    let f : Fin R → ℝ := fun a ↦ (if a = B_target then 1 else 0) - θ
    let g : ({j : Fin K // j ≠ s₁} → Fin R) → ℝ :=
      fun w ↦ (if w ⟨s₂, hne.symm⟩ = B_target then 1 else 0) - θ
    have hprod :
        ∀ a : Fin R, ∀ w : {j : Fin K // j ≠ s₁} → Fin R,
          X s₁ (e.symm (a, w)) * X s₂ (e.symm (a, w)) = f a * g w := fun a w ↦ by
      have hv1 : e.symm (a, w) s₁ = a := by simp [e]
      have hv2 : e.symm (a, w) s₂ = w ⟨s₂, hne.symm⟩ := by simp [e, hne.symm]
      simp only [X, hv1, hv2, f, g]
    simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul]
    have hf0 : ∑ a : Fin R, f a = 0 := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, θ]
      rw [mul_one_div_cancel hR_pos.ne', sub_self]
    rw [hf0, zero_mul]
  have hdiag : ∀ s₁ : Fin K, ∑ v : Fin K → Fin R, X s₁ v * X s₁ v ≤ (R : ℝ) ^ K := by
    intro s₁
    have hterm : ∀ v : Fin K → Fin R, X s₁ v * X s₁ v ≤ 1 := fun v ↦ by
      have habs : |X s₁ v| ≤ 1 := by
        dsimp only [X]
        rw [abs_le]
        split_ifs <;> constructor <;> linarith
      rw [← sq]
      nlinarith [abs_nonneg (X s₁ v), sq_abs (X s₁ v)]
    calc ∑ v : Fin K → Fin R, X s₁ v * X s₁ v
        ≤ ∑ _v : Fin K → Fin R, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hterm v
      _ = (R : ℝ) ^ K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  calc ∑ v : Fin K → Fin R,
          ((((Finset.univ : Finset (Fin K)).filter fun s ↦ v s = B_target).card : ℝ) -
            (K : ℝ) * θ) ^ 2
      = ∑ v : Fin K → Fin R, (∑ s : Fin K, X s v) ^ 2 :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hsum_eq v]
    _ = ∑ v : Fin K → Fin R, ∑ s₁ : Fin K, ∑ s₂ : Fin K, X s₁ v * X s₂ v :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
            rw [Finset.mul_sum]
    _ = ∑ s₁ : Fin K, ∑ s₂ : Fin K, ∑ v : Fin K → Fin R, X s₁ v * X s₂ v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_comm
    _ ≤ ∑ s₁ : Fin K, ∑ s₂ : Fin K, if s₁ = s₂ then (R : ℝ) ^ K else 0 := by
          refine Finset.sum_le_sum fun s₁ _ ↦ Finset.sum_le_sum fun s₂ _ ↦ ?_
          split_ifs with heq
          · subst heq; exact hdiag s₁
          · rw [hoff s₁ s₂ heq]
    _ = (K : ℝ) * (R : ℝ) ^ K := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_sq_occ_sub_le {b m K n : ℕ} [NeZero b] (w : Fin n → Fin b) :
    ∑ u : Fin (m + K * n) → Fin b,
        ((((Finset.univ : Finset (Fin K)).filter fun s ↦
            ∀ t : Fin n, u (Fin.natAdd m (finProdFinEquiv (s, t))) = w t).card : ℝ) -
          (K : ℝ) * (1 / ((b ^ n : ℕ) : ℝ))) ^ 2 ≤
      (K : ℝ) * (b : ℝ) ^ (m + K * n) := by
  let R := b ^ n
  have hR : 1 ≤ R := Nat.one_le_pow n b (NeZero.pos b)
  let B_target := Fin.radixBlockEquiv b n w
  let occ : (Fin (m + K * n) → Fin b) → ℕ := fun u ↦
    ((Finset.univ : Finset (Fin K)).filter fun s ↦
      ∀ t : Fin n, u (Fin.natAdd m (finProdFinEquiv (s, t))) = w t).card
  have heq :
      ∀ p : (Fin m → Fin b) × (Fin K → Fin R),
        occ ((splitBlockEquiv b m K n).symm p) =
          ((Finset.univ : Finset (Fin K)).filter fun s ↦ p.2 s = B_target).card := by
    rintro ⟨pre, v⟩
    refine congrArg Finset.card (Finset.filter_congr fun s _ ↦ ?_)
    have h1 :
        (∀ t : Fin n,
            (splitBlockEquiv b m K n).symm (pre, v) (Fin.natAdd m (finProdFinEquiv (s, t))) =
              w t) ↔
          (Fin.radixBlockEquiv b n).symm (v s) = w := by
      simp only [splitBlockEquiv_symm_natAdd, funext_iff]
    rw [h1, Equiv.symm_apply_eq]
  rw [← Equiv.sum_comp (splitBlockEquiv b m K n).symm, Fintype.sum_prod_type]
  calc ∑ pre : Fin m → Fin b, ∑ v : Fin K → Fin R,
          ((occ ((splitBlockEquiv b m K n).symm (pre, v)) : ℝ) -
            (K : ℝ) * (1 / (R : ℝ))) ^ 2
      = ∑ _pre : Fin m → Fin b, ∑ v : Fin K → Fin R,
          ((((Finset.univ : Finset (Fin K)).filter fun s ↦ v s = B_target).card : ℝ) -
            (K : ℝ) * (1 / (R : ℝ))) ^ 2 :=
          Finset.sum_congr rfl fun pre _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [heq (pre, v)]
    _ ≤ ∑ _pre : Fin m → Fin b, (K : ℝ) * (R : ℝ) ^ K :=
          Finset.sum_le_sum fun _ _ ↦ sum_sq_indicator_sub_le R K hR B_target
    _ = (b : ℝ) ^ m * ((K : ℝ) * (R : ℝ) ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ = (K : ℝ) * (b : ℝ) ^ (m + K * n) := by
          dsimp only [R]
          rw [Nat.cast_pow, ← pow_mul, mul_comm n K, pow_add]
          ring

private lemma abs_sum_shift_occ_sub_le {K : ℕ} (hit : ℕ → Prop) [DecidablePred hit]
    (J : ℕ) :
    |∑ q ∈ Finset.range J,
        (∑ s : Fin K, if hit (q + (s : ℕ)) then (1 : ℝ) else 0) -
        (K : ℝ) * (((Finset.range J).filter hit).card : ℝ)| ≤
      (K : ℝ) * (K : ℝ) := by
  let f : ℕ → ℝ := fun j ↦ if hit j then 1 else 0
  let S : ℝ := ((Finset.range J).filter hit).card
  have hS : S = ∑ j ∈ Finset.range J, f j := by
    simp only [S, f, Finset.sum_boole]
  have hswap :
      ∑ q ∈ Finset.range J, (∑ s : Fin K, f (q + (s : ℕ))) =
        ∑ s ∈ Finset.range K, ∑ q ∈ Finset.range J, f (q + s) := by
    calc ∑ q ∈ Finset.range J, (∑ s : Fin K, f (q + (s : ℕ)))
        = ∑ q ∈ Finset.range J, ∑ s ∈ Finset.range K, f (q + s) :=
          Finset.sum_congr rfl fun q _ ↦ Fin.sum_univ_eq_sum_range (fun s ↦ f (q + s)) K
      _ = ∑ s ∈ Finset.range K, ∑ q ∈ Finset.range J, f (q + s) := Finset.sum_comm
  have hconst : (K : ℝ) * S = ∑ _s ∈ Finset.range K, S := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hswap, hconst, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ s ∈ Finset.range K, |∑ q ∈ Finset.range J, f (q + s) - S| ≤ (K : ℝ) := by
    intro s hs
    have hs_lt : s < K := Finset.mem_range.mp hs
    have hsplit1 : ∑ j ∈ Finset.range (s + J), f j =
        ∑ j ∈ Finset.range s, f j + ∑ q ∈ Finset.range J, f (q + s) := by
      rw [Finset.sum_range_add]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
      rw [Nat.add_comm]
    have hsplit2 : ∑ j ∈ Finset.range (J + s), f j =
        S + ∑ j ∈ Finset.range s, f (J + j) := by
      rw [Finset.sum_range_add, hS]
    have hdiff : ∑ q ∈ Finset.range J, f (q + s) - S =
        ∑ j ∈ Finset.range s, f (J + j) - ∑ j ∈ Finset.range s, f j := by
      have hcomm : ∑ j ∈ Finset.range (s + J), f j = ∑ j ∈ Finset.range (J + s), f j := by
        rw [Nat.add_comm]
      linarith
    have h1_nonneg : 0 ≤ ∑ j ∈ Finset.range s, f (J + j) :=
      Finset.sum_nonneg fun _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num
    have h1_le : ∑ j ∈ Finset.range s, f (J + j) ≤ (s : ℝ) := by
      calc ∑ j ∈ Finset.range s, f (J + j)
          ≤ ∑ _j ∈ Finset.range s, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num
        _ = (s : ℝ) := by simp
    have h2_nonneg : 0 ≤ ∑ j ∈ Finset.range s, f j :=
      Finset.sum_nonneg fun _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num
    have h2_le : ∑ j ∈ Finset.range s, f j ≤ (s : ℝ) := by
      calc ∑ j ∈ Finset.range s, f j
          ≤ ∑ _j ∈ Finset.range s, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num
        _ = (s : ℝ) := by simp
    have hs_le_K : (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast hs_lt.le
    rw [hdiff, abs_le]
    constructor <;> linarith
  calc ∑ s ∈ Finset.range K, |∑ q ∈ Finset.range J, f (q + s) - S|
      ≤ ∑ _s ∈ Finset.range K, (K : ℝ) := Finset.sum_le_sum hterm
    _ = (K : ℝ) * (K : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Pillai's word-frequency criterion for normality in base `b`: if `1 < b` (`[NeZero b]`) and
the greedy fractional digit sequence `Real.digits (Int.fract α) b` is normal as a sequence
(`PaperLib.Nat.IsNormalWordSeq`), then `α` is normal in base `b` (`Real.IsNormalInBase b α`). -/
theorem isNormalInBase_of_isNormalWordSeq {b : ℕ} [NeZero b] (hb : 1 < b) {α : ℝ}
    (h : PaperLib.Nat.IsNormalWordSeq (digits (Int.fract α) b)) : IsNormalInBase b α := by
  classical
  refine isNormalInBase_of_isSimplyNormal_pow_mul_lt hb fun n hn m _hm ↦ ?_
  have hbn : 1 < b ^ n := Nat.one_lt_pow hn.ne' hb
  have : NeZero (b ^ n) := ⟨by omega⟩
  rw [isSimplyNormal_iff_fin hbn]
  intro B_target
  let d : ℕ → Fin b := digits (Int.fract α) b
  let w : Fin n → Fin b := (Fin.radixBlockEquiv b n).symm B_target
  let hit : ℕ → Prop := fun j ↦ ∀ t : Fin n, d (j * n + m + (t : ℕ)) = w t
  let S : ℕ → ℕ := fun J ↦ ((Finset.range J).filter hit).card
  have hS_eq : ∀ J : ℕ, digitCount (b ^ n) ((b : ℝ) ^ m * α) (B_target : ℕ) J = S J := fun J ↦ by
    rw [digitCount_eq_card_digits]
    refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
    rw [digits_fract_pow_mul_pow hb hn α m j]
    constructor
    · intro heq t
      have hsymm := congrArg (Fin.radixBlockEquiv b n).symm heq
      have hfun := congrFun hsymm t
      simpa only [Equiv.symm_apply_apply, w] using hfun
    · intro hhit
      have hfun : (fun t : Fin n ↦ d (j * n + m + (t : ℕ))) = w := funext hhit
      rw [hfun]
      exact (Fin.radixBlockEquiv b n).apply_symm_apply B_target
  simp_rw [hS_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℕ := b ^ n
  let θ : ℝ := 1 / (R : ℝ)
  change ∃ J₀ : ℕ, ∀ J ≥ J₀, dist ((S J : ℝ) / (J : ℝ)) θ < ε
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ R)) hR_pos.le
  have hK_lim :
      Tendsto (fun K : ℕ ↦ ((n : ℝ) / (ε / 4) ^ 2) / (K : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp ((eventually_ge_atTop 1).and (hK_lim.eventually (Iio_mem_nhds
      (by positivity : (0 : ℝ) < ε / 4))))
  let K : ℕ := K₀
  have hK_ge : 1 ≤ K := (hK₀ K le_rfl).1
  have hK_lt : ((n : ℝ) / (ε / 4) ^ 2) / (K : ℝ) < ε / 4 := (hK₀ K le_rfl).2
  let L : ℕ := m + K * n
  have hL_pos : 1 ≤ L := by
    have : 1 ≤ K * n := Nat.mul_pos hK_ge hn
    omega
  let occ : (Fin L → Fin b) → ℕ := fun u ↦
    ((Finset.univ : Finset (Fin K)).filter fun s ↦
      ∀ t : Fin n, u (Fin.natAdd m (finProdFinEquiv (s, t))) = w t).card
  let Bad : Finset (Fin L → Fin b) :=
    Finset.univ.filter fun u ↦ (K : ℝ) * (ε / 4) ≤ |(occ u : ℝ) - (K : ℝ) * θ|
  have hvar : ∑ u : Fin L → Fin b, ((occ u : ℝ) - (K : ℝ) * θ) ^ 2 ≤
      (K : ℝ) * (b : ℝ) ^ L :=
    sum_sq_occ_sub_le w
  have hBad_card : (Bad.card : ℝ) * ((K : ℝ) * (ε / 4)) ^ 2 ≤ (K : ℝ) * (b : ℝ) ^ L := by
    have h1 : (Bad.card : ℝ) * ((K : ℝ) * (ε / 4)) ^ 2 ≤
        ∑ u ∈ Bad, ((occ u : ℝ) - (K : ℝ) * θ) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hmem := (Finset.mem_filter.mp hu).2
      have hpos : 0 ≤ (K : ℝ) * (ε / 4) := by positivity
      have hsq : ((K : ℝ) * (ε / 4)) ^ 2 ≤ |(occ u : ℝ) - (K : ℝ) * θ| ^ 2 :=
        sq_le_sq' (by linarith) hmem
      rwa [sq_abs] at hsq
    have h2 : ∑ u ∈ Bad, ((occ u : ℝ) - (K : ℝ) * θ) ^ 2 ≤
        ∑ u : Fin L → Fin b, ((occ u : ℝ) - (K : ℝ) * θ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad) fun _ _ _ ↦ sq_nonneg _
    exact h1.trans (h2.trans hvar)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge
  have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  have hBad_ratio : (n : ℝ) * ((Bad.card : ℝ) / (b : ℝ) ^ L) < ε / 4 := by
    have hdiv : (Bad.card : ℝ) / (b : ℝ) ^ L ≤ 1 / ((K : ℝ) * (ε / 4) ^ 2) := by
      rw [div_le_div_iff₀ hbL_pos (by positivity)]
      nlinarith
    have hmul : (n : ℝ) * ((Bad.card : ℝ) / (b : ℝ) ^ L) ≤
        ((n : ℝ) / (ε / 4) ^ 2) / (K : ℝ) := by
      calc (n : ℝ) * ((Bad.card : ℝ) / (b : ℝ) ^ L)
          ≤ (n : ℝ) * (1 / ((K : ℝ) * (ε / 4) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n)
        _ = ((n : ℝ) / (ε / 4) ^ 2) / (K : ℝ) := by ring
    exact hmul.trans_lt hK_lt
  have hsum_bad_lim :
      Tendsto (fun N : ℕ ↦ ∑ u ∈ Bad, (PaperLib.Nat.subwordCount d u N : ℝ) / (N : ℝ)) atTop
        (nhds ((Bad.card : ℝ) / (b : ℝ) ^ L)) := by
    have hterm : ∀ u ∈ Bad,
        Tendsto (fun N : ℕ ↦ (PaperLib.Nat.subwordCount d u N : ℝ) / (N : ℝ)) atTop
          (nhds ((b : ℝ)⁻¹ ^ L)) :=
      fun u _ ↦ (PaperLib.Nat.isNormalWordSeq_iff d).mp h L hL_pos u
    have hsum := tendsto_finsetSum Bad hterm
    have hconst : ∑ _u ∈ Bad, ((b : ℝ)⁻¹ ^ L) = (Bad.card : ℝ) / (b : ℝ) ^ L := by
      rw [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
    rwa [hconst] at hsum
  have hbad_freq_lim :
      Tendsto (fun J : ℕ ↦
          (n : ℝ) * ∑ u ∈ Bad,
            (PaperLib.Nat.subwordCount d u (J * n) : ℝ) / ((J * n : ℕ) : ℝ))
        atTop (nhds ((n : ℝ) * ((Bad.card : ℝ) / (b : ℝ) ^ L))) := by
    have hmul_top : Tendsto (fun J : ℕ ↦ J * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun J hJ ↦ le_trans hJ (Nat.le_mul_of_pos_right J hn)⟩
    exact tendsto_const_nhds.mul (hsum_bad_lim.comp hmul_top)
  obtain ⟨J₁, hJ₁⟩ :=
    eventually_atTop.mp (hbad_freq_lim.eventually (Iio_mem_nhds hBad_ratio))
  have hKJ_lim : Tendsto (fun J : ℕ ↦ (K : ℝ) / (J : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨J₂, hJ₂⟩ :=
    eventually_atTop.mp (hKJ_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
  refine ⟨max 1 (max J₁ J₂), fun J hJ ↦ ?_⟩
  have hJ_ge1 : 1 ≤ J := le_trans (le_max_left _ _) hJ
  have hJ_ge1' : J ≥ J₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJ
  have hJ_ge2' : J ≥ J₂ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hJ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_ge1
  let u_q : ℕ → Fin L → Fin b := fun q i ↦ d (q * n + (i : ℕ))
  have hocc_q : ∀ q : ℕ,
      (occ (u_q q) : ℝ) = ∑ s : Fin K, if hit (q + (s : ℕ)) then (1 : ℝ) else 0 := by
    intro q
    dsimp only [occ]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hiff : (∀ t : Fin n, u_q q (Fin.natAdd m (finProdFinEquiv (s, t))) = w t) ↔
        hit (q + (s : ℕ)) := by
      refine forall_congr' fun t ↦ ?_
      dsimp only [u_q, hit]
      rw [Fin.val_natAdd, finProdFinEquiv_apply_val]
      have hidx : q * n + (m + ((t : ℕ) + n * (s : ℕ))) = (q + (s : ℕ)) * n + m + (t : ℕ) := by
        ring
      rw [hidx]
    by_cases hp : hit (q + (s : ℕ))
    · simp [hiff.mpr hp, hp]
    · simp [mt hiff.mp hp, hp]
  have hbad_count_le :
      ((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card ≤
        ∑ u ∈ Bad, PaperLib.Nat.subwordCount d u (J * n) := by
    have hbi :
        ∑ u ∈ Bad, PaperLib.Nat.subwordCount d u (J * n) =
          ((Finset.range (J * n)).filter fun i ↦
            (fun t : Fin L ↦ d (i + (t : ℕ))) ∈ Bad).card := by
      simp_rw [PaperLib.Nat.subwordCount_def]
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card ?_
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨u, hu, hi, hmatch⟩
          have hfun : (fun t : Fin L ↦ d (i + (t : ℕ))) = u := funext hmatch
          exact ⟨hi, hfun ▸ hu⟩
        · rintro ⟨hi, hmem⟩
          exact ⟨fun t ↦ d (i + (t : ℕ)), hmem, hi, fun _ ↦ rfl⟩
      · intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        exact hne (funext fun t ↦ (h1 t).symm.trans (h2 t))
    rw [hbi]
    refine Finset.card_le_card_of_injOn (fun q ↦ q * n) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq ⊢
      refine ⟨Nat.mul_lt_mul_of_pos_right hq.1 hn, ?_⟩
      convert hq.2
    · intro q₁ _ q₂ _ hmul
      exact mul_right_cancel₀ hn.ne' hmul
  have hbad_J :
      (((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) / (J : ℝ) < ε / 4 := by
    have hcast :
        (((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) ≤
          ∑ u ∈ Bad, (PaperLib.Nat.subwordCount d u (J * n) : ℝ) := by
      exact_mod_cast hbad_count_le
    have hdiv :
        (((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) / (J : ℝ) ≤
          (n : ℝ) * ∑ u ∈ Bad,
            (PaperLib.Nat.subwordCount d u (J * n) : ℝ) / ((J * n : ℕ) : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc (((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) / (J : ℝ)
          ≤ (∑ u ∈ Bad, (PaperLib.Nat.subwordCount d u (J * n) : ℝ)) / (J : ℝ) :=
            div_le_div_of_nonneg_right hcast hJ_pos.le
        _ = (n : ℝ) * (∑ u ∈ Bad, (PaperLib.Nat.subwordCount d u (J * n) : ℝ)) /
              ((J * n : ℕ) : ℝ) := by
            rw [Nat.cast_mul]; field_simp [hn_pos.ne', hJ_pos.ne']
        _ = ∑ u ∈ Bad, (n : ℝ) * (PaperLib.Nat.subwordCount d u (J * n) : ℝ) /
              ((J * n : ℕ) : ℝ) := by
            rw [Finset.mul_sum, Finset.sum_div]
        _ = ∑ u ∈ Bad, (n : ℝ) *
              ((PaperLib.Nat.subwordCount d u (J * n) : ℝ) / ((J * n : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun u _ ↦ by ring
        _ = (n : ℝ) * ∑ u ∈ Bad,
              (PaperLib.Nat.subwordCount d u (J * n) : ℝ) / ((J * n : ℕ) : ℝ) :=
            (Finset.mul_sum _ _ _).symm
    exact hdiv.trans_lt (hJ₁ J hJ_ge1')
  have hsum_occ :
      |∑ q ∈ Finset.range J, ((occ (u_q q) : ℝ) - (K : ℝ) * θ)| ≤
        (((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) * (K : ℝ) +
          (J : ℝ) * ((K : ℝ) * (ε / 4)) := by
    have hle_sum :
        |∑ q ∈ Finset.range J, ((occ (u_q q) : ℝ) - (K : ℝ) * θ)| ≤
          ∑ q ∈ Finset.range J, |(occ (u_q q) : ℝ) - (K : ℝ) * θ| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsplit :
        ∑ q ∈ Finset.range J, |(occ (u_q q) : ℝ) - (K : ℝ) * θ| =
          ∑ q ∈ (Finset.range J).filter (fun q ↦ u_q q ∈ Bad),
              |(occ (u_q q) : ℝ) - (K : ℝ) * θ| +
            ∑ q ∈ (Finset.range J).filter (fun q ↦ u_q q ∉ Bad),
              |(occ (u_q q) : ℝ) - (K : ℝ) * θ| :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun q ↦ u_q q ∈ Bad) _).symm
    have hbad_bound :
        ∑ q ∈ (Finset.range J).filter (fun q ↦ u_q q ∈ Bad),
            |(occ (u_q q) : ℝ) - (K : ℝ) * θ| ≤
          (((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) * (K : ℝ) := by
      refine (Finset.sum_le_sum fun q _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hK : (occ (u_q q) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast ((Finset.card_filter_le (Finset.univ : Finset (Fin K)) _).trans_eq
          (Finset.card_fin K))
      have hKθ0 : 0 ≤ (K : ℝ) * θ := mul_nonneg hK_pos.le hθ0
      have hKθ1 : (K : ℝ) * θ ≤ (K : ℝ) := mul_le_of_le_one_right hK_pos.le hθ1
      rw [abs_le]
      constructor <;> linarith
    have hgood_bound :
        ∑ q ∈ (Finset.range J).filter (fun q ↦ u_q q ∉ Bad),
            |(occ (u_q q) : ℝ) - (K : ℝ) * θ| ≤
          (J : ℝ) * ((K : ℝ) * (ε / 4)) := by
      have hterm : ∀ q ∈ (Finset.range J).filter (fun q ↦ u_q q ∉ Bad),
          |(occ (u_q q) : ℝ) - (K : ℝ) * θ| ≤ (K : ℝ) * (ε / 4) := fun q hq ↦ by
        have hnot : u_q q ∉ Bad := (Finset.mem_filter.mp hq).2
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot.le
      calc ∑ q ∈ (Finset.range J).filter (fun q ↦ u_q q ∉ Bad),
              |(occ (u_q q) : ℝ) - (K : ℝ) * θ|
          ≤ ∑ _q ∈ (Finset.range J).filter (fun q ↦ u_q q ∉ Bad), (K : ℝ) * (ε / 4) :=
            Finset.sum_le_sum hterm
        _ = (((Finset.range J).filter fun q ↦ u_q q ∉ Bad).card : ℝ) * ((K : ℝ) * (ε / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (J : ℝ) * ((K : ℝ) * (ε / 4)) := by
            have hle : (((Finset.range J).filter fun q ↦ u_q q ∉ Bad).card : ℝ) ≤ (J : ℝ) := by
              exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range J))
            gcongr
    linarith [hle_sum, hsplit, hbad_bound, hgood_bound]
  have hshift := abs_sum_shift_occ_sub_le (K := K) hit J
  have hsum_occ_eq :
      ∑ q ∈ Finset.range J, (occ (u_q q) : ℝ) =
        ∑ q ∈ Finset.range J, ∑ s : Fin K, if hit (q + (s : ℕ)) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun q _ ↦ hocc_q q
  rw [← hsum_occ_eq] at hshift
  have hS_def : (((Finset.range J).filter hit).card : ℝ) = (S J : ℝ) := rfl
  rw [hS_def] at hshift
  have htri :
      |(K : ℝ) * ((S J : ℝ) - (J : ℝ) * θ)| ≤
        (K : ℝ) * (K : ℝ) +
          ((((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) * (K : ℝ) +
            (J : ℝ) * ((K : ℝ) * (ε / 4))) := by
    have hid :
        (K : ℝ) * ((S J : ℝ) - (J : ℝ) * θ) =
          ((K : ℝ) * (S J : ℝ) - ∑ q ∈ Finset.range J, (occ (u_q q) : ℝ)) +
            ∑ q ∈ Finset.range J, ((occ (u_q q) : ℝ) - (K : ℝ) * θ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hshift' : |(K : ℝ) * (S J : ℝ) - ∑ q ∈ Finset.range J, (occ (u_q q) : ℝ)| ≤
        (K : ℝ) * (K : ℝ) := by
      simpa only [abs_sub_comm] using hshift
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hshift' hsum_occ)
  have hKJ_lt : (K : ℝ) / (J : ℝ) < ε / 4 := by
    have h := hJ₂ J hJ_ge2'
    simpa only [_root_.Real.norm_eq_abs] using h
  have hKJ_pos : (0 : ℝ) < (K : ℝ) * (J : ℝ) := mul_pos hK_pos hJ_pos
  have hdist_le :
      dist ((S J : ℝ) / (J : ℝ)) θ ≤
        (K : ℝ) / (J : ℝ) +
          (((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) / (J : ℝ) + ε / 4 := by
    rw [_root_.Real.dist_eq]
    have hmul_dist : (K : ℝ) * (J : ℝ) * |(S J : ℝ) / (J : ℝ) - θ| =
        |(K : ℝ) * ((S J : ℝ) - (J : ℝ) * θ)| := by
      rw [← abs_of_pos hKJ_pos, ← abs_mul]
      congr 1
      field_simp [hJ_pos.ne']
    have hle_rhs :
        (K : ℝ) * (K : ℝ) +
            ((((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) * (K : ℝ) +
              (J : ℝ) * ((K : ℝ) * (ε / 4))) =
          (K : ℝ) * (J : ℝ) *
            ((K : ℝ) / (J : ℝ) +
              (((Finset.range J).filter fun q ↦ u_q q ∈ Bad).card : ℝ) / (J : ℝ) + ε / 4) := by
      field_simp [hJ_pos.ne']
      ring
    rw [← hmul_dist] at htri
    exact le_of_mul_le_mul_left (htri.trans_eq hle_rhs) hKJ_pos
  linarith [hdist_le, hKJ_lt, hbad_J]

/-- Pillai's word-frequency characterization of normality in base `b` (`1 < b`, `[NeZero b]`):
`Real.IsNormalInBase b α` holds iff `PaperLib.Nat.IsNormalWordSeq (Real.digits (Int.fract α) b)`.
-/
theorem isNormalInBase_iff_isNormalWordSeq {b : ℕ} [NeZero b] (hb : 1 < b) {α : ℝ} :
    IsNormalInBase b α ↔ PaperLib.Nat.IsNormalWordSeq (digits (Int.fract α) b) :=
  ⟨fun h ↦ IsNormalInBase.isNormalWordSeq_digits_fract h, isNormalInBase_of_isNormalWordSeq hb⟩

/-- Pillai's infinite-word characterization of normality in base `b` (`1 < b`, `[NeZero b]`):
`Real.IsNormalInBase b α` holds iff `InfiniteWord.IsNormal (Real.digits (Int.fract α) b)`. -/
theorem isNormalInBase_iff_isNormal_digits_fract {b : ℕ} [NeZero b] (hb : 1 < b) {α : ℝ} :
    IsNormalInBase b α ↔ _root_.InfiniteWord.IsNormal (digits (Int.fract α) b) :=
  (isNormalInBase_iff_isNormalWordSeq hb).trans
    (PaperLib.InfiniteWord.isNormal_iff_isNormalWordSeq _).symm

/-!
### 2. Base-`b` Champernowne Real Constants `PaperLib.Real.champernowneConst`
-/

/-- The base-`b` Champernowne real constant `PaperLib.Real.champernowneConst b hb ∈ (0, 1)` for
`b ≥ 2`, formed as the base-`b` radix expansion of `PaperLib.Nat.champernowneSeq b hb`. -/
@[expose]
noncomputable def champernowneConst (b : ℕ) (hb : 2 ≤ b) : ℝ :=
  ofDigits (PaperLib.Nat.champernowneSeq b hb)

/-- Definitional expansion of `PaperLib.Real.champernowneConst`. -/
theorem champernowneConst_def (b : ℕ) (hb : 2 ≤ b) :
    champernowneConst b hb = ofDigits (PaperLib.Nat.champernowneSeq b hb) := rfl

/-- The base-`b` Champernowne digit stream `PaperLib.Nat.champernowneSeq b hb` is proper (contains
infinitely many digits strictly less than `b - 1`). -/
theorem isProperDigits_champernowneSeq (b : ℕ) (hb : 2 ≤ b) :
    IsProperDigits (PaperLib.Nat.champernowneSeq b hb) := by
  rw [isProperDigits_iff]
  intro N
  obtain ⟨n, hn, h0⟩ :=
    PaperLib.Nat.exists_ge_subword_champernowneSeq hb (fun _ : Fin 1 ↦ (⟨0, by omega⟩ : Fin b)) N
  refine ⟨n, hn, ?_⟩
  have hval : (PaperLib.Nat.champernowneSeq b hb n : ℕ) = 0 := congrArg Fin.val (h0 0)
  omega

private lemma champernowneSeq_zero_val (b : ℕ) (hb : 2 ≤ b) :
    (PaperLib.Nat.champernowneSeq b hb 0 : ℕ) = 1 := by
  have hlen : (PaperLib.Nat.msbDigits b hb 1).length = 1 :=
    PaperLib.Nat.length_msbDigits_eq_of_mem_Ico hb le_rfl (by simp) (by simp; omega)
  have hdig :=
    PaperLib.Nat.champernowneSeq_add_length_eq_msbDigits_getElem b hb 0 0
      (by rw [hlen]; exact zero_lt_one)
  rw [PaperLib.Nat.champernownePrefix_zero, List.length_nil, zero_add] at hdig
  have hval :=
    PaperLib.Nat.msbDigits_getElem_val (b := b) (k := 1) (m := 1) (j := 0) hb le_rfl (by simp)
      (by simp; omega) zero_lt_one (by rw [hlen]; exact zero_lt_one)
  rw [← hdig] at hval
  simpa [Nat.mod_eq_of_lt (by omega : 1 < b)] using hval

/-- The base-`b` Champernowne constant is strictly positive. -/
theorem champernowneConst_pos (b : ℕ) (hb : 2 ≤ b) : 0 < champernowneConst b hb := by
  rw [champernowneConst_def]
  refine lt_of_le_of_ne (ofDigits_nonneg (PaperLib.Nat.champernowneSeq b hb)) fun h ↦ ?_
  have h0 := (ofDigits_eq_zero_iff.mp h.symm) 0
  have hc0 := champernowneSeq_zero_val b hb
  omega

/-- The base-`b` Champernowne constant is strictly less than `1`. -/
theorem champernowneConst_lt_one (b : ℕ) (hb : 2 ≤ b) : champernowneConst b hb < 1 :=
  ((isProperDigits_champernowneSeq b hb).ofDigits_mem_Ico (by omega)).2

/-- The base-`b` Champernowne constant lies in `Set.Ico 0 1`. -/
theorem champernowneConst_mem_Ico (b : ℕ) (hb : 2 ≤ b) :
    champernowneConst b hb ∈ Set.Ico (0 : ℝ) 1 :=
  (isProperDigits_champernowneSeq b hb).ofDigits_mem_Ico (by omega)

/-- Greedy base-`b` digits of `PaperLib.Real.champernowneConst b hb` recover
`PaperLib.Nat.champernowneSeq b hb`. -/
theorem digits_champernowneConst (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    digits (champernowneConst b hb) b = PaperLib.Nat.champernowneSeq b hb :=
  digits_ofDigits_of_isProperDigits (by omega) (isProperDigits_champernowneSeq b hb)

/-- Greedy base-`b` digits of `Int.fract (PaperLib.Real.champernowneConst b hb)` recover
`PaperLib.Nat.champernowneSeq b hb`. -/
@[simp]
theorem digits_fract_champernowneConst (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    digits (Int.fract (champernowneConst b hb)) b = PaperLib.Nat.champernowneSeq b hb := by
  rw [Int.fract_eq_self.mpr (champernowneConst_mem_Ico b hb), digits_champernowneConst b hb]

end PaperLib.Real

namespace PaperLib.InfiniteWord

/-- For every integer base `b ≥ 2`, `PaperLib.Nat.champernowneSeq b hb` is a Borel-normal infinite
word. -/
theorem isNormal_champernowneSeq (b : ℕ) (hb : 2 ≤ b) :
    _root_.InfiniteWord.IsNormal (PaperLib.Nat.champernowneSeq b hb) :=
  (isNormal_iff_isNormalWordSeq _).mpr (PaperLib.Nat.isNormalWordSeq_champernowneSeq hb)

end PaperLib.InfiniteWord

namespace PaperLib.Real

/-- Champernowne's theorem (1933) for every integer base `b ≥ 2`:
`PaperLib.Real.champernowneConst b hb` is normal in base `b`. -/
theorem isNormalInBase_champernowneConst (b : ℕ) (hb : 2 ≤ b) :
    IsNormalInBase b (champernowneConst b hb) := by
  have : NeZero b := ⟨by omega⟩
  refine isNormalInBase_of_isNormalWordSeq (by omega) ?_
  rw [digits_fract_champernowneConst b hb]
  exact PaperLib.Nat.isNormalWordSeq_champernowneSeq hb

/-- Base-`10` Champernowne constant `C₁₀` is normal in base `10`. -/
theorem isNormalInBase_champernowneConst_ten :
    IsNormalInBase 10 (champernowneConst 10 (by decide)) :=
  isNormalInBase_champernowneConst 10 (by decide)

/-- For every integer base `b ≥ 2`, `PaperLib.Real.champernowneConst b hb` is irrational. -/
theorem irrational_champernowneConst (b : ℕ) (hb : 2 ≤ b) :
    Irrational (champernowneConst b hb) := by
  intro hrat
  rcases hrat with ⟨q, hq⟩
  exact _root_.Rat.not_isNormalInBase b q (hq ▸ isNormalInBase_champernowneConst b hb)

/-- The first `13` post-decimal digits of `C₁₀` match `[1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1]`.
-/
theorem champernowneSeq_ten_prefix_thirteen :
    List.infPrefix (PaperLib.Nat.champernowneSeq 10 (by decide)) 13 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1] := by
  decide

end PaperLib.Real
