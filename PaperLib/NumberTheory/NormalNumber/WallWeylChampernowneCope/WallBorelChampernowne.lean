/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.NormalNumber.Basic
public import PaperLib.NumberTheory.NormalNumber.ChampernowneSeq

import PaperLib.Combinatorics.Words.Bifix
import PaperLib.NumberTheory.Equidistribution.WeylCriterion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Basic

/-!
# Wall's Equidistribution Criterion, Piatetski-Shapiro, Borel's Theorem, and Champernowne

This module develops five pillars of the metric and analytic theory of normal numbers under
standard Lean axioms:

1. **Piatetski-Shapiro's normality criterion**: combinatorial Chebyshev variance proof of
   Piatetski-Shapiro's upper-density normality criterion
   (`PaperLib.Real.piatetskiShapiro_isNormalInBase`).
2. **Wall's theorem and Weyl's exponential-sum criterion**: equivalence between base-`b` normality
   of a real number `x` and equidistribution modulo one of the geometric orbit `n ↦ b ^ n * x`
   (`PaperLib.NumberTheory.KneserKubiliusChamper.wallTheorem_baseBNormal_iff_bPowX_equidist`),
   together with the integer and positive-natural Weyl exponential-sum characterizations
   (`PaperLib.Real.isNormalInBase_iff_tendsto_stdExp_int`,
   `PaperLib.Real.isNormalInBase_iff_tendsto_stdExp_nat`).
3. **Base-power invariance and full rational affine invariance**: base-power invariance
   `IsNormalInBase (b ^ r) x ↔ IsNormalInBase b x` (`PaperLib.Real.isNormalInBase_pow_iff`),
   multiplicatively dependent base equivalence
   (`PaperLib.Real.isNormalInBase_iff_of_pow_eq_pow`), rational translation invariance
   (`PaperLib.Real.isNormalInBase_add_ratCast_iff`), and full nonzero rational affine invariance
   (`PaperLib.Real.isNormalInBase_ratCast_mul_add_iff`,
   `PaperLib.Real.isAbsolutelyNormal_ratCast_mul_add_iff`).
4. **Émile Borel's normal number theorem**: elementary fourth-moment Borel–Cantelli proof that
   Lebesgue almost every real number is normal in every integer base `b > 1`
   (`PaperLib.Real.ae_isNormalInBase`,
   `PaperLib.NumberTheory.KneserKubiliusChamper.borelTheorem_aeReal_absolutelyNormalAllBases`),
   measure zero of the exceptional set (`PaperLib.Real.volume_not_isAbsolutelyNormal`), and
   existence in every nonempty open interval (`PaperLib.Real.exists_isAbsolutelyNormal`,
   `PaperLib.Real.exists_isAbsolutelyNormal_in_Ioo`).
5. **Champernowne's theorem and concrete witnesses**: base-`b` normality, geometric-orbit
   equidistribution, Weyl cancellation, and affine/power-base normality of
   `Real.ofDigits (PaperLib.Nat.champernowneSeq b hb)`
   (`PaperLib.NumberTheory.KneserKubiliusChamper.champernowneConstant_isNormalInBase_b`),
   internal binary Champernowne 15-bit prefix and block-frequency verification, and the negative
   equidistribution witness for `n ↦ 2 ^ n * (1 / 3)`
   (`PaperLib.Real.not_isEquidistributedModOne_pow_two_mul_one_third`).

## Main definitions

No new public definitions are introduced; all results are stated over upstream
`Real.IsNormalInBase`, `Real.IsAbsolutelyNormal`, `Real.IsEquidistributedModOne`,
`Real.ofDigits`, and `PaperLib.Nat.champernowneSeq`.

## Main results

- `PaperLib.Real.piatetskiShapiro_isNormalInBase`: Piatetski-Shapiro's upper-density normality
  criterion.
- `PaperLib.NumberTheory.KneserKubiliusChamper.wallTheorem_baseBNormal_iff_bPowX_equidist`: Wall's
  equivalence between base-`b` normality of `x` and equidistribution mod 1 of `n ↦ b ^ n * x`.
- `PaperLib.Real.isNormalInBase_iff_tendsto_stdExp_int`,
  `PaperLib.Real.isNormalInBase_iff_tendsto_stdExp_nat`: Weyl exponential-sum criteria.
- `PaperLib.Real.isNormalInBase_pow_iff`, `PaperLib.Real.isNormalInBase_iff_of_pow_eq_pow`:
  base-power invariance and multiplicatively dependent base equivalence.
- `PaperLib.Real.isNormalInBase_add_ratCast_iff`, `PaperLib.Real.isNormalInBase_ratCast_mul_iff`,
  `PaperLib.Real.isNormalInBase_ratCast_mul_add_iff`,
  `PaperLib.Real.isAbsolutelyNormal_ratCast_mul_add_iff`: rational translation, scaling, and full
  rational affine invariance.
- `PaperLib.Real.ae_isNormalInBase`,
  `PaperLib.NumberTheory.KneserKubiliusChamper.borelTheorem_aeReal_absolutelyNormalAllBases`,
  `PaperLib.Real.volume_not_isAbsolutelyNormal`, `PaperLib.Real.exists_isAbsolutelyNormal_in_Ioo`,
  `PaperLib.Real.exists_isAbsolutelyNormal`: Borel's normal number theorem and density/existence.
- `PaperLib.NumberTheory.KneserKubiliusChamper.champernowneConstant_isNormalInBase_b`,
  `PaperLib.Real.champernowneConstant_pow_mul_isEquidistributedModOne`,
  `PaperLib.Real.champernowneConstant_tendsto_stdExp_int`,
  `PaperLib.Real.champernowneConstant_isNormalInBase_pow`,
  `PaperLib.Real.champernowneConstant_ratCast_mul_add_isNormalInBase`,
  `PaperLib.Real.not_isEquidistributedModOne_pow_two_mul_one_third`: Champernowne normality,
  consequences, and dyadic `1 / 3` non-equidistribution.

## References

- É. Borel, *Les probabilités dénombrables et leurs applications arithmétiques*,
  Rend. Circ. Mat. Palermo **27** (1909), 247–271, doi:10.1007/bf03019651.
- H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*,
  Math. Ann. **77** (1916), 313–352, doi:10.1007/bf01475864.
- D. G. Champernowne, *The construction of decimals normal in the scale of ten*,
  J. London Math. Soc. **s1-8** (1933), no. 4, 254–260, doi:10.1112/jlms/s1-8.4.254.
- S. S. Pillai, *On normal numbers*,
  Proc. Indian Acad. Sci. Sect. A **10** (1939), doi:10.1007/bf03170534.
- W. M. Schmidt, *On normal numbers*,
  Pacific J. Math. **10** (1960), no. 2, 661–672, doi:10.2140/pjm.1960.10.661.
- M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*,
  Lecture Notes in Math. **1651**, Springer, 1997, doi:10.1007/bfb0093404.
- G. Harman, *Metric Number Theory*, London Math. Soc. Monographs,
  Oxford Univ. Press, 1998, doi:10.1093/oso/9780198500834.001.0001.
- M. Einsiedler and T. Ward, *Ergodic Theory*,
  Springer, London, 2011, doi:10.1007/978-0-85729-021-2.

## Tags

normal numbers, equidistribution modulo one, Wall's theorem, Weyl criterion,
Piatetski-Shapiro criterion, Borel's normal number theorem, Champernowne constant
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace PaperLib.Real

/-! ### Section 1: Piatetski-Shapiro's Normality Criterion and Combinatorial Variance -/

private def piatBlockCount {b : ℕ} (m k : ℕ) (w : Fin k → Fin b)
    (u : Fin (m * k) → Fin b) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun j ↦
    ∀ t : Fin k, u ⟨j.1 * k + t.1, by have := j.2; have := t.2; nlinarith⟩ = w t).card

private def blockSplitEquiv (b m k : ℕ) :
    (Fin (m * k) → Fin b) ≃ (Fin m → (Fin k → Fin b)) where
  toFun u j t := u ⟨j.1 * k + t.1, by have := j.2; have := t.2; nlinarith⟩
  invFun v idx :=
    if hk : k = 0 then absurd idx.2 (by simp [hk])
    else v ⟨idx.1 / k, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hk)).mpr idx.2⟩
      ⟨idx.1 % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩
  left_inv u := by
    funext idx; dsimp only
    split_ifs with hk
    · exact absurd idx.2 (by simp [hk])
    · congr 1; exact Fin.ext (Nat.div_add_mod' idx.1 k)
  right_inv v := by
    funext j t
    have hk : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) t.2)
    dsimp only; split_ifs with h0
    · exact absurd h0 hk
    · congr 1
      · exact Fin.ext (by
          dsimp only
          rw [mul_comm j.1 k, Nat.mul_add_div (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt t.2,
            add_zero])
      · exact Fin.ext (by dsimp only; rw [mul_comm j.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2])

private lemma piatBlockCount_eq_card_split {b m k : ℕ} (w : Fin k → Fin b)
    (u : Fin (m * k) → Fin b) :
    piatBlockCount m k w u =
      ((Finset.univ : Finset (Fin m)).filter fun j ↦ blockSplitEquiv b m k u j = w).card := by
  unfold piatBlockCount; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [blockSplitEquiv, Equiv.coe_fn_mk]
  exact ⟨fun h ↦ funext h, fun h t ↦ congrFun h t⟩

private lemma sum_centered_indicator_eq_zero {B : Type*} [Fintype B] [DecidableEq B]
    (hB : 0 < Fintype.card B) (w : B) :
    ∑ x : B, ((if x = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Finset.mem_univ, ite_true]
  have hB0 : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  field_simp [hB0]; ring

private lemma sum_mul_centered_eq_zero_of_indep {B : Type*} [Fintype B] [DecidableEq B]
    (hB : 0 < Fintype.card B) {m : ℕ} (w : B) (j : Fin m)
    (g : (Fin m → B) → ℝ) (hg : ∀ v x, g (Function.update v j x) = g v) :
    ∑ v : Fin m → B,
      (((if v j = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ)) * g v) = 0 := by
  let p : ℝ := 1 / (Fintype.card B : ℝ)
  let e := Equiv.piSplitAt j (fun _ : Fin m ↦ B)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hconst : ∀ (x : B) (v' : {i : Fin m // i ≠ j} → B),
      g (e.symm (x, v')) = g (e.symm (w, v')) := by
    intro x v'
    have hupd : Function.update (e.symm (w, v')) j x = e.symm (x, v') := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [e]
      · simp [e, Equiv.piSplitAt_symm_apply, hi]
    rw [← hupd, hg]
  have hfactor : ∀ (x : B) (v' : {i : Fin m // i ≠ j} → B),
      (((if e.symm (x, v') j = w then (1 : ℝ) else 0) - p) * g (e.symm (x, v'))) =
      (((if x = w then (1 : ℝ) else 0) - p) * g (e.symm (w, v'))) := by
    intro x v'
    have h1 : e.symm (x, v') j = x := by simp [e]
    rw [h1, hconst x v']
  change ∑ x : B, ∑ v' : {i : Fin m // i ≠ j} → B,
    (((if e.symm (x, v') j = w then (1 : ℝ) else 0) - p) * g (e.symm (x, v'))) = 0
  simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_centered_indicator_eq_zero hB w, zero_mul]

private lemma abs_centered_indicator_le_one {B : Type*} [Fintype B] [DecidableEq B]
    (hB : 0 < Fintype.card B) (w x : B) :
    |(if x = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ)| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ 1 / (Fintype.card B : ℝ) := by positivity
  have h1 : 1 / (Fintype.card B : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hB
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma card_bad_blocks_le {b m k : ℕ} (hb : 1 < b) (hm : 1 ≤ m)
    (w : Fin k → Fin b) {ε : ℝ} (hε : 0 < ε) :
    (((Finset.univ : Finset (Fin (m * k) → Fin b)).filter fun u ↦
        ε < |(piatBlockCount m k w u : ℝ) / (m : ℝ) - 1 / (b : ℝ) ^ k|).card : ℝ) ≤
      (b : ℝ) ^ (m * k) / ((m : ℝ) * ε ^ 2) := by
  let B := Fin k → Fin b; let p : ℝ := 1 / (b : ℝ) ^ k
  have hcardB : Fintype.card B = b ^ k := by simp [B]
  have hB_pos : 0 < Fintype.card B := by rw [hcardB]; exact pow_pos (by omega) k
  have hp_eq : p = 1 / (Fintype.card B : ℝ) := by simp [p, hcardB]
  let Y : Fin m → (Fin m → B) → ℝ := fun j v ↦ (if v j = w then (1 : ℝ) else 0) - p
  have hvar : ∑ v : Fin m → B, (∑ j : Fin m, Y j v) ^ 2 ≤ (m : ℝ) * (b : ℝ) ^ (m * k) := by
    have hexpand : ∀ v : Fin m → B, (∑ j : Fin m, Y j v) ^ 2 =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, Y j₁ v * Y j₂ v := fun v ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexpand]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → B)))]
    have hinner : ∀ j₁ : Fin m,
        ∑ j₂ : Fin m, ∑ v : Fin m → B, Y j₁ v * Y j₂ v = ∑ v : Fin m → B, (Y j₁ v) ^ 2 := by
      intro j₁; rw [Finset.sum_eq_single j₁]
      · simp_rw [sq]
      · intro j₂ _ hne; simp only [Y, hp_eq]
        exact sum_mul_centered_eq_zero_of_indep hB_pos w j₁ (fun v ↦
          (if v j₂ = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ))
          fun v x ↦ by rw [Function.update_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp_rw [hinner]
    calc
      ∑ j₁ : Fin m, ∑ v : Fin m → B, (Y j₁ v) ^ 2
        ≤ ∑ _j₁ : Fin m, ∑ _v : Fin m → B, (1 : ℝ) := Finset.sum_le_sum fun j₁ _ ↦
            Finset.sum_le_sum fun v _ ↦ by
              have hle := abs_centered_indicator_le_one hB_pos w (v j₁)
              rw [← sq_abs]; simp only [Y, hp_eq]
              nlinarith [abs_nonneg
                ((if v j₁ = w then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ))]
      _ = (m : ℝ) * (b : ℝ) ^ (m * k) := by simp [hcardB, ← pow_mul, mul_comm k m]
  let bad := (Finset.univ : Finset (Fin (m * k) → Fin b)).filter fun u ↦
    ε < |(piatBlockCount m k w u : ℝ) / (m : ℝ) - p|
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcheb : (bad.card : ℝ) * ((m : ℝ) * ε) ^ 2 ≤ (m : ℝ) * (b : ℝ) ^ (m * k) :=
    calc
      (bad.card : ℝ) * ((m : ℝ) * ε) ^ 2
        = ∑ _u ∈ bad, ((m : ℝ) * ε) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ bad, ((piatBlockCount m k w u : ℝ) - (m : ℝ) * p) ^ 2 :=
            Finset.sum_le_sum fun u hu ↦ by
              simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              have hdiv : (piatBlockCount m k w u : ℝ) / (m : ℝ) - p =
                  ((piatBlockCount m k w u : ℝ) - (m : ℝ) * p) / (m : ℝ) := by
                field_simp [ne_of_gt hm_pos]
              rw [hdiv, abs_div, abs_of_pos hm_pos, lt_div_iff₀ hm_pos] at hu
              simpa [sq_abs] using
                show ((m : ℝ) * ε) ^ 2 ≤ (|(piatBlockCount m k w u : ℝ) - (m : ℝ) * p|) ^ 2 by
                  nlinarith [mul_pos hm_pos hε]
      _ ≤ ∑ u : Fin (m * k) → Fin b, ((piatBlockCount m k w u : ℝ) - (m : ℝ) * p) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ∑ v : Fin m → B, (∑ j : Fin m, Y j v) ^ 2 := by
            rw [← Equiv.sum_comp (blockSplitEquiv b m k)]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            congr 1; rw [piatBlockCount_eq_card_split]
            simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            congr 1; rw [Finset.sum_boole]
      _ ≤ (m : ℝ) * (b : ℝ) ^ (m * k) := hvar
  rw [le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos hε))]; nlinarith

private lemma card_filter_shift_diff_le (P : ℕ → Prop) [DecidablePred P] (N s : ℕ) :
    |(((Finset.range N).filter fun i ↦ P (i + s)).card : ℝ) -
      (((Finset.range N).filter P).card : ℝ)| ≤ (s : ℝ) := by
  have hbij : ((Finset.range N).filter fun i ↦ P (i + s)).card =
      ((Finset.Ico s (N + s)).filter P).card := by
    refine Finset.card_bij (fun i _ ↦ i + s) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      refine ⟨j - s, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa [Nat.sub_add_cancel hj.1.1] using hj.2⟩
  rw [hbij]
  have hle1 : ((Finset.Ico s (N + s)).filter P).card ≤ ((Finset.range N).filter P).card + s := by
    have hsub : (Finset.Ico s (N + s)).filter P ⊆
        (Finset.range N).filter P ∪ Finset.Ico N (N + s) := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_range] at hx ⊢
      by_cases h : x < N
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨by omega, hx.1.2⟩
    exact le_trans (Finset.card_le_card hsub)
      (by simpa using Finset.card_union_le ((Finset.range N).filter P) (Finset.Ico N (N + s)))
  have hle2 : ((Finset.range N).filter P).card ≤ ((Finset.Ico s (N + s)).filter P).card + s := by
    have hsub : (Finset.range N).filter P ⊆
        (Finset.Ico s (N + s)).filter P ∪ Finset.range s := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hx ⊢
      by_cases h : s ≤ x
      · exact Or.inl ⟨⟨h, by omega⟩, hx.2⟩
      · exact Or.inr (by omega)
    exact le_trans (Finset.card_le_card hsub)
      (by simpa using Finset.card_union_le ((Finset.Ico s (N + s)).filter P) (Finset.range s))
  have h1 : (((Finset.Ico s (N + s)).filter P).card : ℝ) ≤
      (((Finset.range N).filter P).card : ℝ) + (s : ℝ) := by exact_mod_cast hle1
  have h2 : (((Finset.range N).filter P).card : ℝ) ≤
      (((Finset.Ico s (N + s)).filter P).card : ℝ) + (s : ℝ) := by exact_mod_cast hle2
  rw [abs_le]; constructor <;> linarith

private lemma card_filter_win_mem_eq_sum_wordCount {b L : ℕ} [NeZero b] (y : ℝ)
    (bad : Finset (Fin L → Fin b)) (N' : ℕ) :
    ((Finset.range N').filter fun i ↦
      (fun t : Fin L ↦ Real.digits (Int.fract y) b (i + t.1)) ∈ bad).card =
      ∑ u ∈ bad, Real.wordCount b y u N' := by
  let a := Real.digits (Int.fract y) b
  have hbiU : ((Finset.range N').filter fun i ↦ (fun t : Fin L ↦ a (i + t.1)) ∈ bad).card =
      ∑ u ∈ bad, ((Finset.range N').filter fun i ↦ ∀ t : Fin L, a (i + t.1) = u t).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
      exact ⟨fun ⟨hi, hwin⟩ ↦ ⟨fun t ↦ a (i + t.1), hwin, hi, fun _ ↦ rfl⟩,
        fun ⟨u, hu, hi, hmatch⟩ ↦ ⟨hi, (funext hmatch : (fun t ↦ a (i + t.1)) = u) ▸ hu⟩⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro i hi₁ hi₂; simp only [Finset.mem_filter] at hi₁ hi₂
      exact hne (funext fun t ↦ (hi₁.2 t).symm.trans (hi₂.2 t))
  rw [hbiU]
  exact Finset.sum_congr rfl fun u _ ↦ (Real.wordCount_eq_card_digits y u N').symm

private lemma piat_shift_avg_err {b M n : ℕ} (a : ℕ → Fin b) (w : Fin n → Fin b)
    (m N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    let P : ℕ → Prop := fun j ↦ ∀ t : Fin n, a (j * n + m + t.1) = w t
    let win : ℕ → Fin (M * n) → Fin b := fun i t ↦ a (i + t.1)
    let S : ℝ := ∑ j ∈ Finset.range N, (piatBlockCount M n w (win (j * n + m)) : ℝ)
    |S / ((M : ℝ) * (N : ℝ)) - (((Finset.range N).filter P).card : ℝ) / (N : ℝ)| ≤
      (M : ℝ) / (N : ℝ) := by
  intro P win S
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_double : S = ∑ r : Fin M,
      (((Finset.range N).filter fun j ↦ P (j + r.1)).card : ℝ) := by
    have hterm : ∀ j : ℕ, (piatBlockCount M n w (win (j * n + m)) : ℝ) =
        ∑ r : Fin M, if P (j + r.1) then (1 : ℝ) else 0 := fun j ↦ by
      unfold piatBlockCount; rw [Finset.sum_boole]; congr 2; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, win, P]
      exact forall_congr' fun t ↦ by
        rw [show j * n + m + (r.1 * n + t.1) = (j + r.1) * n + m + t.1 by ring]
    dsimp only [S]; simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_boole _ _
  have hdiff : S / ((M : ℝ) * (N : ℝ)) - (((Finset.range N).filter P).card : ℝ) / (N : ℝ) =
      (∑ r : Fin M, ((((Finset.range N).filter fun j ↦ P (j + r.1)).card : ℝ) -
          (((Finset.range N).filter P).card : ℝ))) / ((M : ℝ) * (N : ℝ)) := by
    rw [hS_double, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hM_pos, ne_of_gt hN_pos]
  rw [hdiff, abs_div, abs_of_pos (mul_pos hM_pos hN_pos)]
  have hsum_le :
      |∑ r : Fin M, ((((Finset.range N).filter fun j ↦ P (j + r.1)).card : ℝ) -
          (((Finset.range N).filter P).card : ℝ))| ≤ (M : ℝ) * (M : ℝ) :=
    calc
      _ ≤ ∑ r : Fin M, |(((Finset.range N).filter fun j ↦ P (j + r.1)).card : ℝ) -
            (((Finset.range N).filter P).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin M, (M : ℝ) := Finset.sum_le_sum fun r _ ↦
            le_trans (card_filter_shift_diff_le P N r.1) (by exact_mod_cast le_of_lt r.2)
      _ = (M : ℝ) * (M : ℝ) := by simp
  calc
    _ ≤ ((M : ℝ) * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le (le_of_lt (mul_pos hM_pos hN_pos))
    _ = (M : ℝ) / (N : ℝ) := by field_simp [ne_of_gt hM_pos, ne_of_gt hN_pos]

private lemma piat_bad_avg_err {b M n N : ℕ} (hb : 1 < b) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (a : ℕ → Fin b) (w : Fin n → Fin b) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let p : ℝ := 1 / (b : ℝ) ^ n
    let bad : Finset (Fin (M * n) → Fin b) :=
      Finset.univ.filter fun u ↦ ε < |(piatBlockCount M n w u : ℝ) / (M : ℝ) - p|
    let win : ℕ → Fin (M * n) → Fin b := fun i t ↦ a (i + t.1)
    let S : ℝ := ∑ j ∈ Finset.range N, (piatBlockCount M n w (win (j * n + m)) : ℝ)
    |S / ((M : ℝ) * (N : ℝ)) - p| ≤
      ε + (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / (N : ℝ) := by
  intro p bad win S
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : S / ((M : ℝ) * (N : ℝ)) - p =
      (∑ j ∈ Finset.range N,
        ((piatBlockCount M n w (win (j * n + m)) : ℝ) / (M : ℝ) - p)) / (N : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [S]; field_simp [ne_of_gt hM_pos, ne_of_gt hN_pos]
  rw [hrew, abs_div, abs_of_pos hN_pos]
  have hpt : ∀ j : ℕ, |(piatBlockCount M n w (win (j * n + m)) : ℝ) / (M : ℝ) - p| ≤
        ε + if win (j * n + m) ∈ bad then (1 : ℝ) else 0 := fun j ↦ by
    split_ifs with hj
    · have hbc0 : (0 : ℝ) ≤ (piatBlockCount M n w (win (j * n + m)) : ℝ) / (M : ℝ) := by
        positivity
      have hbc1 : (piatBlockCount M n w (win (j * n + m)) : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hM_pos]
        exact_mod_cast le_trans (Finset.card_filter_le _ _)
          (by simp : (Finset.univ : Finset (Fin M)).card ≤ M)
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have hp1 : p ≤ 1 := by
        dsimp only [p]; rw [div_le_one (pow_pos (by positivity) n)]
        exact_mod_cast Nat.one_le_pow n b (by omega)
      rw [abs_le]; constructor <;> linarith
    · rw [add_zero]
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
  calc
    _ ≤ (∑ j ∈ Finset.range N,
          |(piatBlockCount M n w (win (j * n + m)) : ℝ) / (M : ℝ) - p|) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hN_pos)
    _ ≤ (∑ j ∈ Finset.range N, (ε + if win (j * n + m) ∈ bad then (1 : ℝ) else 0)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hpt j) (le_of_lt hN_pos)
    _ = ε + (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / (N : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_boole, add_div, mul_div_cancel_left₀ ε (ne_of_gt hN_pos)]

/-- **Piatetski-Shapiro's normality criterion (1951)**: if there is a constant `C > 0` such that
for every word `w` of length `k ≥ 1` in base `b > 1` the asymptotic upper frequency of `w` in the
base-`b` expansion of `y` is at most `C / b ^ k`, then `y` is normal in base `b`. -/
theorem piatetskiShapiro_isNormalInBase {b : ℕ} (hb : 1 < b) {y : ℝ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (k : ℕ), 1 ≤ k → ∀ w : Fin k → Fin b,
      ∀ᶠ N : ℕ in atTop, (Real.wordCount b y w N : ℝ) / (N : ℝ) ≤ C / (b : ℝ) ^ k) :
    Real.IsNormalInBase b y := by
  have : NeZero b := ⟨by omega⟩
  rw [Real.isNormalInBase_iff]; refine ⟨hb, fun n hn m ↦ ?_⟩
  have hbn : 1 < b ^ n := one_lt_pow₀ hb (by omega)
  have : NeZero (b ^ n) := ⟨by omega⟩
  rw [Real.isSimplyNormal_iff_fin hbn]; intro d
  let a := Real.digits (Int.fract y) b; let w := (Fin.radixBlockEquiv b n).symm d
  let p : ℝ := 1 / (b : ℝ) ^ n
  rw [show 1 / ((b ^ n : ℕ) : ℝ) = p by simp [p], Metric.tendsto_atTop]; intro η hη
  let ε : ℝ := η / 3; have hε : 0 < ε := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (1 : ℝ) (((n : ℝ) + 1) * C / ε ^ 3))
  have hM_ge : 1 ≤ M := by exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM_gt)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCM : ((n : ℝ) + 1) * C / ((M : ℝ) * ε ^ 2) < ε := by
    rw [div_lt_iff₀ (mul_pos hM_pos (sq_pos_of_pos hε))]
    nlinarith [(div_lt_iff₀ (pow_pos hε 3)).mp (lt_of_le_of_lt (le_max_right _ _) hM_gt),
      pow_succ ε 2]
  let bad : Finset (Fin (M * n) → Fin b) :=
    Finset.univ.filter fun u ↦ ε < |(piatBlockCount M n w u : ℝ) / (M : ℝ) - p|
  have hbad_card := card_bad_blocks_le hb hM_ge w hε
  have hbad_ev : ∀ᶠ N' : ℕ in atTop,
      ∀ u ∈ bad, (Real.wordCount b y u N' : ℝ) / (N' : ℝ) ≤ C / (b : ℝ) ^ (M * n) :=
    (Filter.eventually_all_finset bad).mpr fun u _ ↦ hbound (M * n) (Nat.mul_pos hM_ge hn) u
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbad_ev
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M : ℝ) / ε)
  refine ⟨max (max N₀ N₁) (max m 1), fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN_gem : m ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_ge0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_div : (M : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have hN_gt1 : (M : ℝ) / ε < (N : ℝ) := lt_of_lt_of_le hN₁
      (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN))
    linarith [(div_lt_iff₀ hε).mp hN_gt1]
  let P : ℕ → Prop := fun j ↦ ∀ t : Fin n, a (j * n + m + t.1) = w t
  have hdc_eq : Real.digitCount (b ^ n) ((b : ℝ) ^ m * y) (d : ℕ) N =
      ((Finset.range N).filter P).card := by
    rw [Real.digitCount_eq_card_digits]; congr 1; ext j; simp only [Finset.mem_filter, P]
    refine and_congr_right fun _ ↦ ?_; rw [Real.digits_fract_pow_mul_pow hb hn y m j]
    constructor
    · intro h t; simpa [w, a] using congrArg (fun x ↦ (Fin.radixBlockEquiv b n).symm x t) h
    · intro h; have hfun : (fun t : Fin n ↦ a (j * n + m + t.1)) = w := funext h; simp [a, hfun, w]
  let win : ℕ → Fin (M * n) → Fin b := fun i t ↦ a (i + t.1)
  let S : ℝ := ∑ j ∈ Finset.range N, (piatBlockCount M n w (win (j * n + m)) : ℝ)
  have hshift_err := piat_shift_avg_err a w m N hM_ge hN_ge1
  have hS_p := piat_bad_avg_err hb hM_ge hN_ge1 a w m hε
  let N' : ℕ := N * n + m
  have hN'_ge : N₀ ≤ N' := by have := Nat.le_mul_of_pos_right N hn; omega
  have hN'_pos : (0 : ℝ) < (N' : ℝ) :=
    Nat.cast_pos.mpr (by have := Nat.mul_pos hN_ge1 hn; omega)
  have hN'_ratio : (N' : ℝ) / (N : ℝ) ≤ (n : ℝ) + 1 := by
    rw [div_le_iff₀ hN_pos]
    have hmR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_gem
    have hN'R : (N' : ℝ) = (N : ℝ) * (n : ℝ) + (m : ℝ) := by push_cast [N']; ring
    linarith
  have hbad_inj : ((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card ≤
      ((Finset.range N').filter fun i ↦ win i ∈ bad).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ j * n + m) ?_ fun _ _ _ _ h ↦
      Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel h)
    intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hj.1 hn) m, hj.2⟩
  have hbad_freq : (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / (N : ℝ) ≤
      ((n : ℝ) + 1) * C / ((M : ℝ) * ε ^ 2) := by
    have h1 : (((Finset.range N').filter fun i ↦ win i ∈ bad).card : ℝ) / (N' : ℝ) ≤
        C / ((M : ℝ) * ε ^ 2) := by
      rw [card_filter_win_mem_eq_sum_wordCount y bad N', Nat.cast_sum, Finset.sum_div]
      calc
        ∑ u ∈ bad, (Real.wordCount b y u N' : ℝ) / (N' : ℝ)
          ≤ (bad.card : ℝ) * (C / (b : ℝ) ^ (M * n)) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using
                Finset.sum_le_sum fun u hu ↦ hN₀ N' hN'_ge u hu
        _ ≤ ((b : ℝ) ^ (M * n) / ((M : ℝ) * ε ^ 2)) * (C / (b : ℝ) ^ (M * n)) :=
              mul_le_mul_of_nonneg_right hbad_card (by positivity)
        _ = C / ((M : ℝ) * ε ^ 2) := by
              have hbMn : (b : ℝ) ^ (M * n) ≠ 0 := pow_ne_zero _ (by positivity)
              field_simp [hbMn, ne_of_gt hM_pos, ne_of_gt hε]
    calc
      (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / (N : ℝ)
        ≤ ((N' : ℝ) / (N : ℝ)) *
            ((((Finset.range N').filter fun i ↦ win i ∈ bad).card : ℝ) / (N' : ℝ)) := by
            rw [show ((N' : ℝ) / (N : ℝ)) *
              ((((Finset.range N').filter fun i ↦ win i ∈ bad).card : ℝ) / (N' : ℝ)) =
              (((Finset.range N').filter fun i ↦ win i ∈ bad).card : ℝ) / (N : ℝ) by
              field_simp [ne_of_gt hN_pos, ne_of_gt hN'_pos]]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hbad_inj) (le_of_lt hN_pos)
      _ ≤ ((n : ℝ) + 1) * C / ((M : ℝ) * ε ^ 2) := by
            simpa [mul_div_assoc] using mul_le_mul hN'_ratio h1 (by positivity) (by positivity)
  rw [Real.dist_eq, hdc_eq]
  change |S / ((M : ℝ) * (N : ℝ)) - (((Finset.range N).filter P).card : ℝ) / (N : ℝ)| ≤
    (M : ℝ) / (N : ℝ) at hshift_err
  change |S / ((M : ℝ) * (N : ℝ)) - p| ≤
    ε + (((Finset.range N).filter fun j ↦ win (j * n + m) ∈ bad).card : ℝ) / (N : ℝ) at hS_p
  have htri : |(((Finset.range N).filter P).card : ℝ) / (N : ℝ) - p| ≤
      |S / ((M : ℝ) * (N : ℝ)) - (((Finset.range N).filter P).card : ℝ) / (N : ℝ)| +
      |S / ((M : ℝ) * (N : ℝ)) - p| := by
    rw [abs_sub_comm (S / ((M : ℝ) * (N : ℝ)))]; exact abs_sub_le _ _ _
  have h3ε : 3 * ε = η := by dsimp only [ε]; ring
  linarith

private lemma isNormalInBase_of_isNormalWordSeq {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (h : PaperLib.Nat.IsNormalWordSeq (Real.digits (Int.fract x) b)) :
    Real.IsNormalInBase b x := by
  refine piatetskiShapiro_isNormalInBase hb (by positivity : (0 : ℝ) < 2) fun k hk w ↦ ?_
  have hlim := (PaperLib.Nat.isNormalWordSeq_iff _).mp h k hk w
  have hlim' : Tendsto (fun N : ℕ ↦ (Real.wordCount b x w N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (b : ℝ) ^ k)) := by
    rw [show ((b : ℝ)⁻¹) ^ k = 1 / (b : ℝ) ^ k by rw [inv_pow, one_div]] at hlim
    exact hlim.congr fun N ↦ by rw [PaperLib.Nat.subwordCount_def, Real.wordCount_eq_card_digits]
  rcases Metric.tendsto_atTop.mp hlim' (1 / (b : ℝ) ^ k) (by positivity) with ⟨N₀, hN₀⟩
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hdist := hN₀ N hN
  rw [Real.dist_eq, abs_lt] at hdist
  have h2 : (1 : ℝ) / (b : ℝ) ^ k + 1 / (b : ℝ) ^ k = 2 / (b : ℝ) ^ k := by ring
  linarith

/-! ### Section 2: Wall's Theorem and Weyl's Exponential-Sum Criterion -/

/-- If a sequence `s : ℕ → ℝ` is equidistributed modulo one, then the asymptotic frequency with
which `Int.fract (s n)` falls in any half-open subinterval `[u, v) ⊆ [0, 1]` equals `v - u`. -/
theorem tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne
    {s : ℕ → ℝ} (hs : Real.IsEquidistributedModOne s)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun n ↦
        u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card : ℝ) / (N : ℝ))
      atTop (𝓝 (v - u)) := by
  have hrange := (Real.isEquidistributedModOne_iff_range s).mp hs
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (ε / 2) ((v - u) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr huv))
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_lt_len : δ < v - u := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  rcases Metric.tendsto_atTop.mp (hrange u v hu huv hv) ε hε with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp
    (hrange u (v - δ) hu (by linarith) (by linarith)) (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN₁' := hN₁ N (le_trans (le_max_left _ _) hN)
  have hN₂' := hN₂ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq, abs_lt] at hN₁' hN₂'
  have hcard_le :
      ((Finset.range N).filter fun n ↦ u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card ≤
      ((Finset.range N).filter fun n ↦ u ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ v).card :=
    Finset.card_le_card fun n hn ↦ by
      simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, le_of_lt hn.2.2⟩
  have hle_card :
      ((Finset.range N).filter fun n ↦ u ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ v - δ).card ≤
      ((Finset.range N).filter fun n ↦ u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card :=
    Finset.card_le_card fun n hn ↦ by
      simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, by linarith [hn.2.2]⟩
  have hdiv_le := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg (α := ℝ) N)
  have hle_div := div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_card) (Nat.cast_nonneg (α := ℝ) N)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma forall_digits_add_iff_fract_pow_mul_mem_Ico
    {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) {k : ℕ} (w : Fin k → Fin b) (i : ℕ) :
    (∀ t : Fin k, Real.digits (Int.fract x) b (i + (t : ℕ)) = w t) ↔
      (Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ i * x) ∧
      Int.fract ((b : ℝ) ^ i * x) < ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k := by
  have hmem : Int.fract ((b : ℝ) ^ i * x) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h1 : (∀ t : Fin k, Real.digits (Int.fract x) b (i + (t : ℕ)) = w t) ↔
      Int.fract ((b : ℝ) ^ i * x) ∈ Real.radixCylinder b w := by
    rw [Real.mem_radixCylinder_iff]
    constructor
    · intro h; refine ⟨hmem, fun t ↦ ?_⟩
      rw [Real.digits_fract_pow_mul hb x i t.1, add_comm]; exact h t
    · intro h t; have ht := h.2 t; rwa [Real.digits_fract_pow_mul hb x i t.1, add_comm] at ht
  rw [h1, Real.radixCylinder_eq_Ico]; rfl

private lemma wordCount_eq_card_filter_fract_pow_mul_Ico
    {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) :
    Real.wordCount b x w N = ((Finset.range N).filter fun i ↦
      (Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ i * x) ∧
      Int.fract ((b : ℝ) ^ i * x) < ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k).card := by
  rw [Real.wordCount_eq_card_digits]; congr 1; ext i; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ forall_digits_add_iff_fract_pow_mul_mem_Ico hb x w i

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isEquidistributedModOne_pow_mul_of_isNormalInBase
    {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : Real.IsNormalInBase b x) :
    Real.IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * x) := by
  have : NeZero b := ⟨by omega⟩
  rw [Real.isEquidistributedModOne_iff_range]; intro u v hu huv hv
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hM_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (by positivity) k
  have h2_lt : 2 / (b : ℝ) ^ k < ε / 2 := by
    have hk_lt : (k : ℝ) < (b : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self hb
    rw [div_lt_iff₀ hM_pos]; linarith [(div_lt_iff₀ hε).mp (lt_trans hk hk_lt)]
  let M : ℝ := (b : ℝ) ^ k
  let U : Finset (Fin k → Fin b) := Finset.univ.filter fun w ↦
    u < ((Fin.radixBlockToNat w : ℝ) + 1) / M ∧ (Fin.radixBlockToNat w : ℝ) / M ≤ v
  let L : Finset (Fin k → Fin b) := Finset.univ.filter fun w ↦
    u ≤ (Fin.radixBlockToNat w : ℝ) / M ∧ ((Fin.radixBlockToNat w : ℝ) + 1) / M ≤ v
  have hU_card : (U.card : ℝ) / M < (v - u) + ε / 2 := by
    have hsub : U.image Fin.radixBlockToNat ⊆ Finset.Icc ⌊u * M⌋₊ ⌊v * M⌋₊ := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨w, hw, rfl⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_Icc]
      refine ⟨?_, (Nat.le_floor_iff (mul_nonneg (by linarith) (le_of_lt hM_pos))).mpr
        ((div_le_iff₀ hM_pos).mp hw.2)⟩
      have h1 : u * M < ((Fin.radixBlockToNat w + 1 : ℕ) : ℝ) := by
        push_cast; exact (lt_div_iff₀ hM_pos).mp hw.1
      have h2 : ⌊u * M⌋₊ < Fin.radixBlockToNat w + 1 :=
        (Nat.floor_lt (mul_nonneg hu (le_of_lt hM_pos))).mpr h1
      omega
    have hcard_nat : U.card ≤ ⌊v * M⌋₊ + 1 - ⌊u * M⌋₊ := by
      rw [← Finset.card_image_of_injective U Fin.radixBlockToNat_injective]
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    have hcard_R : (U.card : ℝ) ≤ (v - u) * M + 2 := by
      have hfl_v := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ v) (le_of_lt hM_pos))
      have hfl_u := Nat.lt_floor_add_one (u * M)
      by_cases hle : ⌊u * M⌋₊ ≤ ⌊v * M⌋₊ + 1
      · have hleR : (U.card : ℝ) ≤ (⌊v * M⌋₊ : ℝ) + 1 - (⌊u * M⌋₊ : ℝ) := by
          rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub hle]; exact_mod_cast hcard_nat
        linarith
      · have h0 : U.card = 0 := by omega
        have : (0 : ℝ) ≤ (v - u) * M := mul_nonneg (by linarith) (le_of_lt hM_pos)
        simp [h0]; linarith
    calc
      (U.card : ℝ) / M ≤ ((v - u) * M + 2) / M :=
          div_le_div_of_nonneg_right hcard_R (le_of_lt hM_pos)
      _ = (v - u) + 2 / M := by rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hM_pos)]
      _ < (v - u) + ε / 2 := by linarith
  have hL_card : (v - u) - ε / 2 < (L.card : ℝ) / M := by
    have hsub : Finset.Ico (⌊u * M⌋₊ + 1) ⌊v * M⌋₊ ⊆ L.image Fin.radixBlockToNat := by
      intro m hm; simp only [Finset.mem_Ico] at hm
      have hm_lt : m < b ^ k := by
        have hvM : v * M ≤ ((b ^ k : ℕ) : ℝ) := by
          simpa [M] using mul_le_mul_of_nonneg_right hv (le_of_lt hM_pos)
        have hfl_le : ⌊v * M⌋₊ ≤ b ^ k := le_trans (Nat.floor_mono hvM) (by rw [Nat.floor_natCast])
        omega
      let w := (Fin.radixBlockEquiv b k).symm ⟨m, hm_lt⟩
      have hw_val : Fin.radixBlockToNat w = m := by
        rw [← Fin.val_radixBlockEquiv_apply b k w]
        exact congrArg Fin.val ((Fin.radixBlockEquiv b k).apply_symm_apply ⟨m, hm_lt⟩)
      refine Finset.mem_image.mpr ⟨w, ?_, hw_val⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, hw_val]
      refine ⟨(le_div_iff₀ hM_pos).mpr ?_, (div_le_iff₀ hM_pos).mpr ?_⟩
      · have := Nat.lt_floor_add_one (u * M)
        have : (⌊u * M⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
        linarith
      · have : (m : ℝ) + 1 ≤ (⌊v * M⌋₊ : ℝ) := by exact_mod_cast hm.2
        have := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ v) (le_of_lt hM_pos))
        linarith
    have hcard_nat : ⌊v * M⌋₊ - (⌊u * M⌋₊ + 1) ≤ L.card := by
      rw [← Finset.card_image_of_injective L Fin.radixBlockToNat_injective]
      simpa [Nat.card_Ico] using Finset.card_le_card hsub
    have hcard_R : (v - u) * M - 2 < (L.card : ℝ) := by
      have hfl_u := Nat.floor_le (mul_nonneg hu (le_of_lt hM_pos))
      have hfl_v := Nat.lt_floor_add_one (v * M)
      by_cases hle : ⌊u * M⌋₊ + 1 ≤ ⌊v * M⌋₊
      · have hleR : (⌊v * M⌋₊ : ℝ) - ((⌊u * M⌋₊ : ℝ) + 1) ≤ (L.card : ℝ) := by
          rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub hle]; exact_mod_cast hcard_nat
        linarith
      · have : (⌊v * M⌋₊ : ℝ) < (⌊u * M⌋₊ : ℝ) + 1 := by exact_mod_cast (not_le.mp hle)
        have : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _; linarith
    calc
      (v - u) - ε / 2 < (v - u) - 2 / M := by linarith
      _ = ((v - u) * M - 2) / M := by rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hM_pos)]
      _ < (L.card : ℝ) / M := div_lt_div_of_pos_right hcard_R hM_pos
  have hlimU : Tendsto (fun N : ℕ ↦ ∑ w ∈ U, (Real.wordCount b x w N : ℝ) / (N : ℝ))
      atTop (𝓝 ((U.card : ℝ) / M)) := by
    simpa [Finset.sum_const, nsmul_eq_mul, M, div_eq_mul_inv] using
      tendsto_finset_sum_real U _ _ fun w _ ↦ hx.tendsto_wordCount_div w
  have hlimL : Tendsto (fun N : ℕ ↦ ∑ w ∈ L, (Real.wordCount b x w N : ℝ) / (N : ℝ))
      atTop (𝓝 ((L.card : ℝ) / M)) := by
    simpa [Finset.sum_const, nsmul_eq_mul, M, div_eq_mul_inv] using
      tendsto_finset_sum_real L _ _ fun w _ ↦ hx.tendsto_wordCount_div w
  rcases Metric.tendsto_atTop.mp hlimU (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hlimL (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN₁' := hN₁ N (le_trans (le_max_left _ _) hN)
  have hN₂' := hN₂ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq, abs_lt] at hN₁' hN₂'
  let S : Finset ℕ := (Finset.range N).filter fun i ↦
    u ≤ Int.fract ((b : ℝ) ^ i * x) ∧ Int.fract ((b : ℝ) ^ i * x) ≤ v
  let win : ℕ → Fin k → Fin b := fun i t ↦ Real.digits (Int.fract x) b (i + (t : ℕ))
  have hS_le : S.card ≤ ∑ w ∈ U, Real.wordCount b x w N := by
    rw [← card_filter_win_mem_eq_sum_wordCount x U N]; refine Finset.card_le_card fun i hi ↦ ?_
    simp only [S, Finset.mem_filter] at hi
    have hcyl := (forall_digits_add_iff_fract_pow_mul_mem_Ico hb x (win i) i).mp fun _ ↦ rfl
    simp only [Finset.mem_filter, U, Finset.mem_univ, true_and]
    exact ⟨hi.1, lt_of_le_of_lt hi.2.1 hcyl.2, le_trans hcyl.1 hi.2.2⟩
  have hL_le : ∑ w ∈ L, Real.wordCount b x w N ≤ S.card := by
    rw [← card_filter_win_mem_eq_sum_wordCount x L N]; refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, L, Finset.mem_univ, true_and] at hi
    have hcyl := (forall_digits_add_iff_fract_pow_mul_mem_Ico hb x (win i) i).mp fun _ ↦ rfl
    simp only [S, Finset.mem_filter]
    exact ⟨hi.1, le_trans hi.2.1 hcyl.1, le_trans (le_of_lt hcyl.2) hi.2.2⟩
  have hS_div_le : (S.card : ℝ) / (N : ℝ) ≤ ∑ w ∈ U, (Real.wordCount b x w N : ℝ) / (N : ℝ) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hS_le) (Nat.cast_nonneg N)
  have hL_div_le : ∑ w ∈ L, (Real.wordCount b x w N : ℝ) / (N : ℝ) ≤ (S.card : ℝ) / (N : ℝ) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hL_le) (Nat.cast_nonneg N)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Converse of Wall's theorem**: if the geometric orbit `n ↦ b ^ n * x` is equidistributed
modulo one for an integer base `b > 1`, then `x` is normal in base `b`. -/
theorem isNormalInBase_of_isEquidistributedModOne_pow_mul
    {b : ℕ} (hb : 1 < b) {x : ℝ}
    (heq : Real.IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * x)) :
    Real.IsNormalInBase b x := by
  have : NeZero b := ⟨by omega⟩
  apply isNormalInBase_of_isNormalWordSeq hb
  rw [PaperLib.Nat.isNormalWordSeq_iff]
  intro k _ w
  let u : ℝ := (Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k
  let v : ℝ := ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (by positivity) k
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (le_of_lt hbk_pos)
  have huv : u < v := div_lt_div_of_pos_right (by linarith) hbk_pos
  have hv : v ≤ 1 := by
    rw [div_le_one hbk_pos]
    have hlt : Fin.radixBlockToNat w + 1 ≤ b ^ k := Fin.radixBlockToNat_lt w
    exact_mod_cast hlt
  have hlim := tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne heq hu huv hv
  rw [show v - u = ((b : ℝ)⁻¹) ^ k by
    dsimp only [u, v]; rw [← sub_div, add_sub_cancel_left, one_div, inv_pow]] at hlim
  refine hlim.congr fun N ↦ ?_
  have hwc : PaperLib.Nat.subwordCount (Real.digits (Int.fract x) b) w N =
      Real.wordCount b x w N := by
    rw [PaperLib.Nat.subwordCount_def, Real.wordCount_eq_card_digits]
  rw [hwc, wordCount_eq_card_filter_fract_pow_mul_Ico hb x w N]

end PaperLib.Real

namespace PaperLib.NumberTheory.KneserKubiliusChamper

/-- **Wall's theorem (1949)**: for an integer base `b > 1`, a real number `x` is normal in base `b`
if and only if the geometric orbit `n ↦ b ^ n * x` is equidistributed modulo one. -/
theorem wallTheorem_baseBNormal_iff_bPowX_equidist
    {b : ℕ} (hb : 1 < b) (x : ℝ) :
    Real.IsNormalInBase b x ↔
      Real.IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * x) :=
  ⟨PaperLib.Real.isEquidistributedModOne_pow_mul_of_isNormalInBase hb,
    PaperLib.Real.isNormalInBase_of_isEquidistributedModOne_pow_mul hb⟩

end PaperLib.NumberTheory.KneserKubiliusChamper

namespace PaperLib.Real

/-- **Weyl exponential-sum criterion for base-`b` normality (integer frequencies)**: `x` is normal
in base `b > 1` if and only if for every nonzero integer `h`, the Cesàro averages of
`e(h · b ^ n · x)` converge to `0`. -/
theorem isNormalInBase_iff_tendsto_stdExp_int
    {b : ℕ} (hb : 1 < b) (x : ℝ) :
    Real.IsNormalInBase b x ↔
      ∀ h : ℤ, h ≠ 0 →
        Tendsto
          (fun N : ℕ ↦
            (N : ℂ)⁻¹ *
              ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * x)))
          atTop (𝓝 0) := by
  rw [PaperLib.NumberTheory.KneserKubiliusChamper.wallTheorem_baseBNormal_iff_bPowX_equidist hb x,
    Real.isEquidistributedModOne_iff_tendsto_stdExp_int]

/-- **Weyl exponential-sum criterion for base-`b` normality (positive natural frequencies)**: `x` is
normal in base `b > 1` if and only if for every integer `h ≥ 1`, the Cesàro averages of
`e(h · b ^ n · x)` converge to `0`. -/
theorem isNormalInBase_iff_tendsto_stdExp_nat
    {b : ℕ} (hb : 1 < b) (x : ℝ) :
    Real.IsNormalInBase b x ↔
      ∀ h : ℕ, 1 ≤ h →
        Tendsto
          (fun N : ℕ ↦
            (N : ℂ)⁻¹ *
              ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * x)))
          atTop (𝓝 0) := by
  rw [PaperLib.NumberTheory.KneserKubiliusChamper.wallTheorem_baseBNormal_iff_bPowX_equidist hb x,
    Real.isEquidistributedModOne_iff_tendsto_stdExp]

/-! ### Section 3: Base-Power Invariance and Full Rational Affine Invariance -/

/-- **Base-power invariance (Pillai–Maxfield–Wall)**: for `b > 1` and `r ≥ 1`, a real number `x`
is normal in base `b ^ r` if and only if it is normal in base `b`. -/
theorem isNormalInBase_pow_iff {b r : ℕ} (hb : 1 < b) (hr : 1 ≤ r) (x : ℝ) :
    Real.IsNormalInBase (b ^ r) x ↔ Real.IsNormalInBase b x := by
  constructor
  · intro hbr
    rw [PaperLib.NumberTheory.KneserKubiliusChamper.wallTheorem_baseBNormal_iff_bPowX_equidist hb]
    have heq_br := isEquidistributedModOne_pow_mul_of_isNormalInBase (one_lt_pow₀ hb (by omega)) hbr
    refine Real.isEquidistributedModOne_of_arithProg (M := r) hr fun j _ ↦ ?_
    have hbj_ne : ((b ^ j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero j (by omega : b ≠ 0)
    refine (heq_br.int_mul hbj_ne).congr fun k ↦ ?_
    congr 1; push_cast; rw [pow_add, pow_mul]; ring
  · intro hb_norm
    rw [Real.isNormalInBase_iff]
    refine ⟨one_lt_pow₀ hb (by omega), fun n hn m ↦ ?_⟩
    have hstep := hb_norm.isSimplyNormal_pow_mul (Nat.mul_pos (by omega : 0 < r) hn) (r * m)
    rw [← pow_mul]
    convert hstep using 2
    push_cast; rw [pow_mul]

/-- **Multiplicatively dependent base equivalence**: if `b₁, b₂ > 1` satisfy `b₁ ^ r = b₂ ^ s`
for positive integers `r, s ≥ 1`, then normality in base `b₁` is equivalent to normality in base
`b₂`. -/
theorem isNormalInBase_iff_of_pow_eq_pow {b₁ b₂ r s : ℕ}
    (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hpow : b₁ ^ r = b₂ ^ s) (x : ℝ) :
    Real.IsNormalInBase b₁ x ↔ Real.IsNormalInBase b₂ x := by
  rw [← isNormalInBase_pow_iff hb₁ hr x, hpow, isNormalInBase_pow_iff hb₂ hs x]

private lemma exists_pow_mul_rat_eventually_periodic (b : ℕ) (r : ℚ) :
    ∃ k₀ P : ℕ, 1 ≤ P ∧ ∀ k : ℕ, k₀ ≤ k → ∀ m : ℕ,
      ∃ z : ℤ, (b : ℝ) ^ (k + m * P) * (r : ℝ) = (b : ℝ) ^ k * (r : ℝ) + (z : ℝ) := by
  let d : ℕ := r.den; have hd_pos : 0 < d := r.pos
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (d + 1) ↦ (⟨b ^ (i : ℕ) % d, Nat.mod_lt _ hd_pos⟩ : Fin d)) (by simp)
  have hmod : ∀ a c : ℕ, a < c → b ^ a % d = b ^ c % d →
      ∃ k₀ P : ℕ, 1 ≤ P ∧ ∀ k : ℕ, k₀ ≤ k → ∀ m : ℕ,
        ∃ z : ℤ, (b : ℝ) ^ (k + m * P) * (r : ℝ) = (b : ℝ) ^ k * (r : ℝ) + (z : ℝ) := by
    intro a c hac hmod_eq
    refine ⟨a, c - a, by omega, fun k hk m ↦ ?_⟩
    have hstep : ∀ n : ℕ, a ≤ n →
        ∃ z : ℤ, (b : ℝ) ^ (n + (c - a)) * (r : ℝ) = (b : ℝ) ^ n * (r : ℝ) + (z : ℝ) := by
      intro n hn
      have hmodeq_int : ((b : ℤ) ^ a) ≡ ((b : ℤ) ^ c) [ZMOD (d : ℤ)] := by
        have hmodeq : b ^ a ≡ b ^ c [MOD d] := hmod_eq
        rw [← Int.natCast_modEq_iff] at hmodeq; simpa using hmodeq
      have hdvd : (d : ℤ) ∣ (b : ℤ) ^ (n + (c - a)) - (b : ℤ) ^ n := by
        rw [show (b : ℤ) ^ (n + (c - a)) - (b : ℤ) ^ n =
            (b : ℤ) ^ (n - a) * ((b : ℤ) ^ c - (b : ℤ) ^ a) by
          rw [mul_sub, ← pow_add, ← pow_add, show n - a + c = n + (c - a) by omega,
            Nat.sub_add_cancel hn]]
        exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hmodeq_int) _
      obtain ⟨q, hq⟩ := hdvd; refine ⟨q * r.num, ?_⟩
      have hqR : ((b : ℝ) ^ (n + (c - a)) - (b : ℝ) ^ n) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hdR_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
      have hdiff : ((b : ℝ) ^ (n + (c - a)) - (b : ℝ) ^ n) * (r : ℝ) = ((q * r.num : ℤ) : ℝ) := by
        rw [hqR, Rat.cast_def]; dsimp only [d]; push_cast; field_simp [hdR_ne]
      linarith
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨z₁, hz₁⟩ := ih; obtain ⟨z₂, hz₂⟩ := hstep (k + m * (c - a)) (by omega)
      refine ⟨z₁ + z₂, ?_⟩
      rw [show k + (m + 1) * (c - a) = k + m * (c - a) + (c - a) by ring, hz₂, hz₁]
      push_cast; ring
  have hmod_ij : b ^ (i : ℕ) % d = b ^ (j : ℕ) % d := congrArg Fin.val hfij
  rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
  · exact hmod i.1 j.1 hlt hmod_ij
  · exact hmod j.1 i.1 hgt hmod_ij.symm

/-- **Rational translation preserves base-`b` normality (Wall)**: if `x` is normal in base `b > 1`
and `r : ℚ`, then `x + r` is normal in base `b`. -/
theorem isNormalInBase_add_ratCast {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hx : Real.IsNormalInBase b x) (r : ℚ) :
    Real.IsNormalInBase b (x + (r : ℝ)) := by
  obtain ⟨k₀, P, hP, hper⟩ := exists_pow_mul_rat_eventually_periodic b r
  rw [PaperLib.NumberTheory.KneserKubiliusChamper.wallTheorem_baseBNormal_iff_bPowX_equidist hb,
    ← Real.isEquidistributedModOne_shift_iff k₀]
  refine Real.isEquidistributedModOne_of_arithProg (M := P) hP fun j _ ↦ ?_
  have heq_br := isEquidistributedModOne_pow_mul_of_isNormalInBase (one_lt_pow₀ hb (by omega))
    ((isNormalInBase_pow_iff hb hP x).mpr hx)
  have hbkj_ne : ((b ^ (k₀ + j) : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (k₀ + j) (by omega : b ≠ 0)
  have hbase : Real.IsEquidistributedModOne (fun m : ℕ ↦
      (b : ℝ) ^ (k₀ + j) * (((b ^ P : ℕ) : ℝ) ^ m * x) + (b : ℝ) ^ (k₀ + j) * (r : ℝ)) :=
    ((heq_br.int_mul hbkj_ne).add_const ((b : ℝ) ^ (k₀ + j) * (r : ℝ))).congr fun m ↦ by
      congr 1; push_cast; ring
  have hex : ∀ m : ℕ, ∃ z : ℤ,
      (b : ℝ) ^ (P * m + j + k₀) * (r : ℝ) = (b : ℝ) ^ (k₀ + j) * (r : ℝ) + (z : ℝ) := fun m ↦ by
    have h1 := hper (k₀ + j) (by omega) m; convert h1 using 3; ring
  choose z hz using hex
  refine ((Real.isEquidistributedModOne_add_int_iff _ z).mpr hbase).congr fun m ↦ ?_
  congr 1
  have hpow : (b : ℝ) ^ (k₀ + j) * (((b ^ P : ℕ) : ℝ) ^ m * x) =
      (b : ℝ) ^ (P * m + j + k₀) * x := by
    push_cast; rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; ring
  rw [add_assoc, ← hz m, hpow, ← mul_add]

/-- **Rational translation invariance**: for every base `b > 1` and rational `r`, `x + r` is normal
in base `b` if and only if `x` is normal in base `b`. -/
theorem isNormalInBase_add_ratCast_iff {b : ℕ} (hb : 1 < b) (x : ℝ) (r : ℚ) :
    Real.IsNormalInBase b (x + (r : ℝ)) ↔ Real.IsNormalInBase b x :=
  ⟨fun h ↦ by simpa [Rat.cast_neg] using isNormalInBase_add_ratCast hb h (-r),
    fun h ↦ isNormalInBase_add_ratCast hb h r⟩

/-- **Nonzero integer scaling preserves base-`b` normality**: if `x` is normal in base `b > 1`
and `m : ℤ` is nonzero, then `m * x` is normal in base `b`. -/
theorem isNormalInBase_intCast_mul {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hx : Real.IsNormalInBase b x) {m : ℤ} (hm : m ≠ 0) :
    Real.IsNormalInBase b ((m : ℝ) * x) := by
  have heq := (isEquidistributedModOne_pow_mul_of_isNormalInBase hb hx).int_mul hm
  refine isNormalInBase_of_isEquidistributedModOne_pow_mul hb (heq.congr fun n ↦ ?_)
  congr 1; ring

/-- **Positive natural division preserves base-`b` normality**: if `x` is normal in base `b > 1`
and `d > 0`, then `x / d` is normal in base `b`. -/
theorem isNormalInBase_div_natCast {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hx : Real.IsNormalInBase b x) {d : ℕ} (hd : 0 < d) :
    Real.IsNormalInBase b (x / (d : ℝ)) := by
  have : NeZero b := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine piatetskiShapiro_isNormalInBase hb (by positivity : (0 : ℝ) < (d : ℝ) + 1) fun k _ w ↦ ?_
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (by positivity) k
  by_cases hlarge : 1 ≤ (d : ℝ) / (b : ℝ) ^ k
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hle1 : (Real.wordCount b (x / (d : ℝ)) w N : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast Real.wordCount_le b (x / (d : ℝ)) w N
    have hlt : (d : ℝ) / (b : ℝ) ^ k ≤ ((d : ℝ) + 1) / (b : ℝ) ^ k :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hbk_pos)
    exact le_trans hle1 (le_trans hlarge hlt)
  · push Not at hlarge
    let u : ℝ := (Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k
    let v : ℝ := ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k
    let L : ℝ := (d : ℝ) * u; let R : ℝ := (d : ℝ) * v
    have hRL : R - L = (d : ℝ) / (b : ℝ) ^ k := by
      dsimp only [R, L, u, v]; field_simp [ne_of_gt hbk_pos]; ring
    have hRL_pos : 0 < R - L := by rw [hRL]; positivity
    have hfract_rel : ∀ i : ℕ, Int.fract ((b : ℝ) ^ i * x) =
        Int.fract ((d : ℝ) * Int.fract ((b : ℝ) ^ i * (x / (d : ℝ)))) := fun i ↦ by
      have hmul : (b : ℝ) ^ i * x = (d : ℝ) * Int.fract ((b : ℝ) ^ i * (x / (d : ℝ))) +
          ((d * ⌊(b : ℝ) ^ i * (x / (d : ℝ))⌋ : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; field_simp [ne_of_gt hd_pos]; ring
      rw [hmul, Int.fract_add_intCast]
    let n : ℤ := ⌊L⌋
    have hn_le : (n : ℝ) ≤ L := Int.floor_le L
    have hL_lt : L < (n : ℝ) + 1 := Int.lt_floor_add_one L
    have heq := isEquidistributedModOne_pow_mul_of_isNormalInBase hb hx
    have heps : (0 : ℝ) < 1 / (b : ℝ) ^ k := by positivity
    have hsum_dk : (d : ℝ) / (b : ℝ) ^ k + 1 / (b : ℝ) ^ k = ((d : ℝ) + 1) / (b : ℝ) ^ k :=
      (add_div _ _ _).symm
    by_cases hR : R ≤ (n : ℝ) + 1
    · have hlim := tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne heq
        (u := L - (n : ℝ)) (v := R - (n : ℝ)) (by linarith) (by linarith) (by linarith)
      rw [show (R - (n : ℝ)) - (L - (n : ℝ)) = (d : ℝ) / (b : ℝ) ^ k by linarith] at hlim
      rcases Metric.tendsto_atTop.mp hlim (1 / (b : ℝ) ^ k) heps with ⟨N₀, hN₀⟩
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hcard_le : Real.wordCount b (x / (d : ℝ)) w N ≤ ((Finset.range N).filter fun i ↦
          L - (n : ℝ) ≤ Int.fract ((b : ℝ) ^ i * x) ∧
          Int.fract ((b : ℝ) ^ i * x) < R - (n : ℝ)).card := by
        rw [wordCount_eq_card_filter_fract_pow_mul_Ico hb]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter] at hi ⊢; refine ⟨hi.1, ?_⟩; rw [hfract_rel i]
        let t := (d : ℝ) * Int.fract ((b : ℝ) ^ i * (x / (d : ℝ)))
        have htL : L ≤ t := mul_le_mul_of_nonneg_left hi.2.1 (le_of_lt hd_pos)
        have htR : t < R := mul_lt_mul_of_pos_left hi.2.2 hd_pos
        rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩]
        exact ⟨by linarith, by linarith⟩
      have hdiv_le :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg (α := ℝ) N)
      have hdist := hN₀ N hN
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_trans hdiv_le (by rw [← hsum_dk]; linarith [hdist.2])
    · push Not at hR
      have hlim_sum := (tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne heq
          (u := L - (n : ℝ)) (v := 1) (by linarith) (by linarith) le_rfl).add
        (tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne heq
          (u := 0) (v := R - ((n : ℝ) + 1)) le_rfl (by linarith) (by linarith))
      rw [show (1 - (L - (n : ℝ))) + (R - ((n : ℝ) + 1) - 0) = (d : ℝ) / (b : ℝ) ^ k by
        linarith] at hlim_sum
      rcases Metric.tendsto_atTop.mp hlim_sum (1 / (b : ℝ) ^ k) heps with ⟨N₀, hN₀⟩
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hcard_le : Real.wordCount b (x / (d : ℝ)) w N ≤
          ((Finset.range N).filter fun i ↦
            L - (n : ℝ) ≤ Int.fract ((b : ℝ) ^ i * x) ∧ Int.fract ((b : ℝ) ^ i * x) < 1).card +
          ((Finset.range N).filter fun i ↦ 0 ≤ Int.fract ((b : ℝ) ^ i * x) ∧
            Int.fract ((b : ℝ) ^ i * x) < R - ((n : ℝ) + 1)).card := by
        rw [wordCount_eq_card_filter_fract_pow_mul_Ico hb]
        refine le_trans (Finset.card_le_card fun i hi ↦ ?_) (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_union] at hi ⊢; rw [hfract_rel i]
        let t := (d : ℝ) * Int.fract ((b : ℝ) ^ i * (x / (d : ℝ)))
        have htL : L ≤ t := mul_le_mul_of_nonneg_left hi.2.1 (le_of_lt hd_pos)
        have htR : t < R := mul_lt_mul_of_pos_left hi.2.2 hd_pos
        by_cases ht1 : t < (n : ℝ) + 1
        · left; rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩]
          exact ⟨hi.1, by linarith, by linarith⟩
        · right; push Not at ht1
          have hfl : ⌊t⌋ = n + 1 := by rw [Int.floor_eq_iff]; push_cast; exact ⟨ht1, by linarith⟩
          rw [Int.fract, hfl]; push_cast; exact ⟨hi.1, by linarith, by linarith⟩
      have hdiv_le : (Real.wordCount b (x / (d : ℝ)) w N : ℝ) / (N : ℝ) ≤
          (((Finset.range N).filter fun i ↦ L - (n : ℝ) ≤ Int.fract ((b : ℝ) ^ i * x) ∧
            Int.fract ((b : ℝ) ^ i * x) < 1).card : ℝ) / (N : ℝ) +
          (((Finset.range N).filter fun i ↦ 0 ≤ Int.fract ((b : ℝ) ^ i * x) ∧
            Int.fract ((b : ℝ) ^ i * x) < R - ((n : ℝ) + 1)).card : ℝ) / (N : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg (α := ℝ) N)
      have hdist := hN₀ N hN
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_trans hdiv_le (by rw [← hsum_dk]; linarith [hdist.2])

/-- **Nonzero rational scaling invariance**: for any base `b > 1` and nonzero rational `q`,
`q * x` is normal in base `b` if and only if `x` is normal in base `b`. -/
theorem isNormalInBase_ratCast_mul_iff {b : ℕ} (hb : 1 < b) (x : ℝ) {q : ℚ} (hq : q ≠ 0) :
    Real.IsNormalInBase b ((q : ℝ) * x) ↔ Real.IsNormalInBase b x := by
  have hfwd : ∀ (y : ℝ) (c : ℚ), c ≠ 0 →
      Real.IsNormalInBase b y → Real.IsNormalInBase b ((c : ℝ) * y) := by
    intro y c hc hy
    have hdiv := isNormalInBase_div_natCast hb
      (isNormalInBase_intCast_mul hb hy (Rat.num_ne_zero.mpr hc)) c.pos
    rwa [show (c : ℝ) * y = ((c.num : ℝ) * y) / (c.den : ℝ) by
      rw [Rat.cast_def, div_mul_eq_mul_div]]
  exact ⟨fun hqx ↦ by
    have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
    simpa [Rat.cast_inv, inv_mul_cancel_left₀ hqR] using hfwd _ q⁻¹ (inv_ne_zero hq) hqx,
    hfwd x q hq⟩

/-- **Full rational affine invariance (base-`b` normality)**: for `b > 1`, `q ≠ 0`, and any `r : ℚ`,
`q * x + r` is normal in base `b` if and only if `x` is normal in base `b`. -/
theorem isNormalInBase_ratCast_mul_add_iff {b : ℕ} (hb : 1 < b) (x : ℝ)
    {q : ℚ} (hq : q ≠ 0) (r : ℚ) :
    Real.IsNormalInBase b ((q : ℝ) * x + (r : ℝ)) ↔ Real.IsNormalInBase b x := by
  rw [isNormalInBase_add_ratCast_iff hb ((q : ℝ) * x) r,
    isNormalInBase_ratCast_mul_iff hb x hq]

/-- **Full rational affine invariance (absolute normality)**: for `q ≠ 0` and any `r : ℚ`,
`q * x + r` is absolutely normal if and only if `x` is absolutely normal. -/
theorem isAbsolutelyNormal_ratCast_mul_add_iff (x : ℝ) {q : ℚ} (hq : q ≠ 0) (r : ℚ) :
    Real.IsAbsolutelyNormal ((q : ℝ) * x + (r : ℝ)) ↔ Real.IsAbsolutelyNormal x := by
  simp only [Real.isAbsolutelyNormal_iff]
  exact forall₂_congr fun b hb ↦ isNormalInBase_ratCast_mul_add_iff hb x hq r

/-! ### Section 4: Émile Borel's Normal Number Theorem (Fourth-Moment Borel–Cantelli Proof) -/

private lemma sum_fourth_centered_le {B : Type*} [Fintype B] [DecidableEq B]
    (hB : 0 < Fintype.card B) (n : ℕ) (d : B) :
    ∑ w : Fin n → B,
        (∑ i : Fin n, ((if w i = d then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ))) ^ 4 ≤
      3 * (n : ℝ) ^ 2 * (Fintype.card B : ℝ) ^ n := by
  let Y : Fin n → (Fin n → B) → ℝ :=
    fun i w ↦ (if w i = d then (1 : ℝ) else 0) - 1 / (Fintype.card B : ℝ)
  have hexpand : ∀ w : Fin n → B, (∑ i : Fin n, Y i w) ^ 4 =
      ∑ q : Fin n × Fin n × Fin n × Fin n,
        Y q.1 w * Y q.2.1 w * Y q.2.2.1 w * Y q.2.2.2 w := fun w ↦ by
    have h4 : (∑ i : Fin n, Y i w) ^ 4 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Y i w * Y j w * Y k w * Y l w := by
      calc
        (∑ i : Fin n, Y i w) ^ 4
          = (∑ i, Y i w) * ((∑ j, Y j w) * ((∑ k, Y k w) * (∑ l, Y l w))) := by ring
        _ = ∑ i, Y i w * ((∑ j, Y j w) * ((∑ k, Y k w) * (∑ l, Y l w))) := Finset.sum_mul _ _ _
        _ = ∑ i, ∑ j, Y i w * (Y j w * ((∑ k, Y k w) * (∑ l, Y l w))) :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul (s :=
                Finset.univ), Finset.mul_sum]
        _ = ∑ i, ∑ j, ∑ k, Y i w * (Y j w * (Y k w * (∑ l, Y l w))) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.sum_mul (s := Finset.univ), Finset.mul_sum, Finset.mul_sum]
        _ = ∑ i, ∑ j, ∑ k, ∑ l, Y i w * Y j w * Y k w * Y l w :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.mul_sum, mul_assoc]
    rw [h4]; simp_rw [Fintype.sum_prod_type]
  change ∑ w : Fin n → B, (∑ i : Fin n, Y i w) ^ 4 ≤ _
  simp_rw [hexpand]; rw [Finset.sum_comm]
  let good : Finset (Fin n × Fin n × Fin n × Fin n) := Finset.univ.filter fun q ↦
    (q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2) ∨
    (q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1)
  have hzero_one : ∀ a b c j : Fin n, j ≠ a → j ≠ b → j ≠ c →
      ∑ w : Fin n → B, Y j w * (Y a w * Y b w * Y c w) = 0 := fun a b c j ha hb hc ↦
    sum_mul_centered_eq_zero_of_indep hB d j (fun w ↦ Y a w * Y b w * Y c w) fun w x ↦ by
      simp [Y, Function.update_of_ne ha.symm, Function.update_of_ne hb.symm,
        Function.update_of_ne hc.symm]
  have hzero : ∀ q : Fin n × Fin n × Fin n × Fin n, q ∉ good →
      ∑ w : Fin n → B, Y q.1 w * Y q.2.1 w * Y q.2.2.1 w * Y q.2.2.2 w = 0 := by
    rintro ⟨i₁, i₂, i₃, i₄⟩ hq
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hq
    rcases hq with ⟨h12, h13, h14⟩
    by_cases e12 : i₁ = i₂
    · have h34 := h12 e12
      by_cases e13 : i₁ = i₃
      · convert hzero_one i₁ i₂ i₃ i₄ (by omega) (by omega) (Ne.symm h34) using 2 with w; ring
      · convert hzero_one i₁ i₂ i₄ i₃ (Ne.symm e13) (by omega) h34 using 2 with w; ring
    · by_cases e13 : i₁ = i₃
      · have h24 := h13 e13
        by_cases e14 : i₁ = i₄
        · convert hzero_one i₁ i₃ i₄ i₂ (Ne.symm e12) (by omega) h24 using 2 with w; ring
        · convert hzero_one i₁ i₂ i₃ i₄ (Ne.symm e14) (Ne.symm h24) (by omega) using 2 with w; ring
      · by_cases e14 : i₁ = i₄
        · convert hzero_one i₁ i₃ i₄ i₂ (Ne.symm e12) (h14 e14) (by omega) using 2 with w; ring
        · convert hzero_one i₂ i₃ i₄ i₁ e12 e13 e14 using 2 with w; ring
  rw [← Finset.sum_subset (Finset.subset_univ good) fun q _ hq ↦ hzero q hq]
  have hterm : ∀ q : Fin n × Fin n × Fin n × Fin n,
      ∑ w : Fin n → B, Y q.1 w * Y q.2.1 w * Y q.2.2.1 w * Y q.2.2.2 w ≤
        (Fintype.card B : ℝ) ^ n := fun q ↦ by
    calc
      _ ≤ ∑ _w : Fin n → B, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦ by
            have h12 : |Y q.1 w| * |Y q.2.1 w| ≤ 1 := by
              simpa [Y] using mul_le_mul (abs_centered_indicator_le_one hB d (w q.1))
                (abs_centered_indicator_le_one hB d (w q.2.1)) (abs_nonneg _) zero_le_one
            have h34 : |Y q.2.2.1 w| * |Y q.2.2.2 w| ≤ 1 := by
              simpa [Y] using mul_le_mul (abs_centered_indicator_le_one hB d (w q.2.2.1))
                (abs_centered_indicator_le_one hB d (w q.2.2.2)) (abs_nonneg _) zero_le_one
            have habs : |Y q.1 w * Y q.2.1 w * Y q.2.2.1 w * Y q.2.2.2 w| ≤ 1 := by
              simp only [abs_mul]
              have := mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
              linarith [show |Y q.1 w| * |Y q.2.1 w| * |Y q.2.2.1 w| * |Y q.2.2.2 w| =
                (|Y q.1 w| * |Y q.2.1 w|) * (|Y q.2.2.1 w| * |Y q.2.2.2 w|) by ring]
            exact (abs_le.mp habs).2
      _ = (Fintype.card B : ℝ) ^ n := by simp
  have hgood_card : good.card ≤ 3 * n ^ 2 := by
    let P₁ := (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ (p.1, p.1, p.2, p.2)
    let P₂ := (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ (p.1, p.2, p.1, p.2)
    let P₃ := (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ (p.1, p.2, p.2, p.1)
    have hsub : good ⊆ P₁ ∪ P₂ ∪ P₃ := by
      rintro ⟨i₁, i₂, i₃, i₄⟩ hq
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_union, P₁, P₂, P₃, Finset.mem_image, Finset.mem_univ, true_and]
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl ⟨(i₁, i₃), rfl⟩)
      · exact Or.inl (Or.inr ⟨(i₁, i₂), rfl⟩)
      · exact Or.inr ⟨(i₁, i₂), rfl⟩
    have hc : ∀ f : Fin n × Fin n → Fin n × Fin n × Fin n × Fin n,
        ((Finset.univ : Finset (Fin n × Fin n)).image f).card ≤ n ^ 2 := fun f ↦
      le_trans Finset.card_image_le (by simp [sq])
    calc
      good.card ≤ (P₁ ∪ P₂ ∪ P₃).card := Finset.card_le_card hsub
      _ ≤ (P₁ ∪ P₂).card + P₃.card := Finset.card_union_le _ _
      _ ≤ P₁.card + P₂.card + P₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ n ^ 2 + n ^ 2 + n ^ 2 := Nat.add_le_add (Nat.add_le_add (hc _) (hc _)) (hc _)
      _ = 3 * n ^ 2 := by ring
  calc
    ∑ q ∈ good, ∑ w : Fin n → B, Y q.1 w * Y q.2.1 w * Y q.2.2.1 w * Y q.2.2.2 w
      ≤ ∑ _q ∈ good, (Fintype.card B : ℝ) ^ n := Finset.sum_le_sum fun q _ ↦ hterm q
    _ = (good.card : ℝ) * (Fintype.card B : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (n : ℝ) ^ 2) * (Fintype.card B : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgood_card) (by positivity)

private lemma volume_digit_deviation_le {r : ℕ} [NeZero r] (hr : 1 < r) (d : Fin r)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    volume (if n = 0 then (∅ : Set ℝ)
      else {x ∈ Set.Ico (0 : ℝ) 1 |
        ε ≤ |(Real.digitCount r x (d : ℕ) n : ℝ) / (n : ℝ) - 1 / (r : ℝ)|}) ≤
      ENNReal.ofReal ((3 / ε ^ 4) * (1 / (n : ℝ) ^ 2)) := by
  split_ifs with hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let cnt : (Fin n → Fin r) → ℕ :=
      fun w ↦ ((Finset.univ : Finset (Fin n)).filter fun i ↦ w i = d).card
    let bad : Finset (Fin n → Fin r) :=
      Finset.univ.filter fun w ↦ ε ≤ |(cnt w : ℝ) / (n : ℝ) - 1 / (r : ℝ)|
    have hsub : {x ∈ Set.Ico (0 : ℝ) 1 |
        ε ≤ |(Real.digitCount r x (d : ℕ) n : ℝ) / (n : ℝ) - 1 / (r : ℝ)|} ⊆
        ⋃ w ∈ bad, Real.radixCylinder r w := by
      intro x hx
      let w : Fin n → Fin r := fun i ↦ Real.digits x r i.1
      have hcnt : Real.digitCount r x (d : ℕ) n = cnt w := by
        rw [Real.digitCount_eq_card_digits, Int.fract_eq_self.mpr hx.1]
        refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
          ?_ (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h) ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
          exact (Finset.mem_filter.mp hi).2
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi
          exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi⟩, Fin.ext rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨w, ?_, Real.mem_radixCylinder_iff.mpr ⟨hx.1, fun _ ↦ rfl⟩⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, ← hcnt]; exact hx.2
    have hbad_le : (bad.card : ℝ) / (r : ℝ) ^ n ≤ (3 / ε ^ 4) * (1 / (n : ℝ) ^ 2) := by
      have h4 := sum_fourth_centered_le (B := Fin r) (by simp; omega) n d
      simp only [Fintype.card_fin] at h4
      have hmarkov : (bad.card : ℝ) * ((n : ℝ) * ε) ^ 4 ≤ 3 * (n : ℝ) ^ 2 * (r : ℝ) ^ n :=
        calc
          _ = ∑ _w ∈ bad, ((n : ℝ) * ε) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ bad, ((cnt w : ℝ) - (n : ℝ) * (1 / (r : ℝ))) ^ 4 := by
                refine Finset.sum_le_sum fun w hw ↦ ?_
                simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                have hdiv : (cnt w : ℝ) / (n : ℝ) - 1 / (r : ℝ) =
                    ((cnt w : ℝ) - (n : ℝ) * (1 / (r : ℝ))) / (n : ℝ) := by
                  field_simp [ne_of_gt hn_pos]
                rw [hdiv, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hw
                have hle : (n : ℝ) * ε ≤ |(cnt w : ℝ) - (n : ℝ) * (1 / (r : ℝ))| := by linarith
                simpa [Even.pow_abs (by decide : Even 4)] using
                  pow_le_pow_left₀ (by positivity) hle 4
          _ ≤ ∑ w : Fin n → Fin r,
                (∑ i : Fin n, ((if w i = d then (1 : ℝ) else 0) - 1 / (r : ℝ))) ^ 4 :=
                le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Even.pow_nonneg (by decide) _)
                  (le_of_eq <| Finset.sum_congr rfl fun w _ ↦ by
                    congr 1; simp [cnt, Finset.sum_sub_distrib, Finset.sum_boole])
          _ ≤ 3 * (n : ℝ) ^ 2 * (r : ℝ) ^ n := h4
      have hrn_pos : (0 : ℝ) < (r : ℝ) ^ n := pow_pos (by positivity) n
      have hle1 : (bad.card : ℝ) ≤ (3 * (n : ℝ) ^ 2 * (r : ℝ) ^ n) / ((n : ℝ) ^ 4 * ε ^ 4) := by
        rw [le_div_iff₀ (mul_pos (pow_pos hn_pos 4) (pow_pos hε 4))]
        linarith [mul_pow (n : ℝ) ε 4]
      calc
        (bad.card : ℝ) / (r : ℝ) ^ n
          ≤ ((3 * (n : ℝ) ^ 2 * (r : ℝ) ^ n) / ((n : ℝ) ^ 4 * ε ^ 4)) / (r : ℝ) ^ n :=
              div_le_div_of_nonneg_right hle1 (le_of_lt hrn_pos)
        _ = (3 / ε ^ 4) * (1 / (n : ℝ) ^ 2) := by
              field_simp [ne_of_gt hrn_pos, ne_of_gt hn_pos, ne_of_gt hε]
    calc
      volume _ ≤ ∑ w ∈ bad, volume (Real.radixCylinder r w) :=
        le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)
      _ = ENNReal.ofReal ((bad.card : ℝ) / (r : ℝ) ^ n) := by
          simp only [Real.volume_radixCylinder, Finset.sum_const, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
      _ ≤ ENNReal.ofReal ((3 / ε ^ 4) * (1 / (n : ℝ) ^ 2)) := ENNReal.ofReal_le_ofReal hbad_le

private lemma ae_restrict_Ico_isSimplyNormal {r : ℕ} (hr : 1 < r) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Real.IsSimplyNormal r x := by
  have : NeZero r := ⟨by omega⟩
  have hdigit : ∀ d : Fin r, ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      Tendsto (fun N : ℕ ↦ (Real.digitCount r x (d : ℕ) N : ℝ) / (N : ℝ))
        atTop (𝓝 (1 / (r : ℝ))) := by
    intro d
    have hstep : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ∀ᶠ n : ℕ in atTop,
        |(Real.digitCount r x (d : ℕ) n : ℝ) / (n : ℝ) - 1 / (r : ℝ)| < 1 / ((k : ℝ) + 1) := by
      intro k
      let ε : ℝ := 1 / ((k : ℝ) + 1); have hε : 0 < ε := by positivity
      let E : ℕ → Set ℝ := fun n ↦ if n = 0 then ∅ else {x ∈ Set.Ico (0 : ℝ) 1 |
        ε ≤ |(Real.digitCount r x (d : ℕ) n : ℝ) / (n : ℝ) - 1 / (r : ℝ)|}
      have htsum_ne_top : ∑' n : ℕ, volume (E n) ≠ ⊤ := by
        have hsum : Summable fun n : ℕ ↦ (3 / ε ^ 4) * (1 / (n : ℝ) ^ 2) :=
          (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
        exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top
          (tsum_le_tsum fun n ↦ volume_digit_deviation_le hr d hε n)
      have hnull : (volume.restrict (Set.Ico (0 : ℝ) 1)) (limsup E atTop) = 0 := by
        rw [Measure.restrict_apply' measurableSet_Ico]
        exact measure_mono_null Set.inter_subset_left (measure_limsup_atTop_eq_zero htsum_ne_top)
      have hae_not : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), x ∉ limsup E atTop := by
        rw [ae_iff]; simpa using hnull
      filter_upwards [hae_not, ae_restrict_mem measurableSet_Ico] with x hx hxIco
      rw [limsup_eq_iInf_iSup_of_nat] at hx
      have hnot_all : ¬ ∀ N : ℕ, ∃ n ≥ N, x ∈ E n := by
        simpa [Set.mem_iInter, Set.mem_iUnion] using hx
      push Not at hnot_all; rcases hnot_all with ⟨N, hN⟩
      refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
      have hnot := hN n (le_trans (le_max_left _ _) hn)
      have hE : E n = {y ∈ Set.Ico (0 : ℝ) 1 |
          ε ≤ |(Real.digitCount r y (d : ℕ) n : ℝ) / (n : ℝ) - 1 / (r : ℝ)|} :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [hE] at hnot; by_contra hge; push Not at hge; exact hnot ⟨hxIco, hge⟩
    filter_upwards [ae_all_iff.mpr hstep] with x hx
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hlt : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hk]
    rcases eventually_atTop.mp (hx k) with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact lt_trans (hN n hn) hlt⟩
  filter_upwards [ae_all_iff.mpr hdigit] with x hx
  exact (Real.isSimplyNormal_iff_fin hr x).mpr hx

private lemma ae_isSimplyNormal {r : ℕ} (hr : 1 < r) :
    ∀ᵐ x : ℝ ∂volume, Real.IsSimplyNormal r x := by
  rw [ae_iff]; let S : Set ℝ := {x : ℝ | ¬ Real.IsSimplyNormal r x}; change volume S = 0
  have hcover : S = ⋃ n : ℤ, (S ∩ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hcover, measure_iUnion_null_iff]; intro n
  have hpre : S ∩ Set.Ico (n : ℝ) ((n : ℝ) + 1) =
      (fun x : ℝ ↦ x + ((-n : ℤ) : ℝ)) ⁻¹' (S ∩ Set.Ico (0 : ℝ) 1) := by
    ext x; simp only [S, Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage]
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      exact ⟨fun h ↦ hx ((Real.isSimplyNormal_add_intCast_iff (-n)).mp h),
        by push_cast; linarith, by push_cast; linarith⟩
    · rintro ⟨hx, hlo, hhi⟩
      exact ⟨fun h ↦ hx ((Real.isSimplyNormal_add_intCast_iff (-n)).mpr h),
        by push_cast at hlo; linarith, by push_cast at hhi; linarith⟩
  rw [hpre, measure_preimage_add_right, ← Measure.restrict_apply' measurableSet_Ico]
  exact ae_iff.mp (ae_restrict_Ico_isSimplyNormal hr)

/-- **Borel's normal number theorem (single base `b > 1`)**: Lebesgue almost every real number
is normal in base `b`. -/
theorem ae_isNormalInBase {b : ℕ} (hb : 1 < b) :
    ∀ᵐ x : ℝ ∂volume, Real.IsNormalInBase b x := by
  have hpiece : ∀ (n m : ℕ), 0 < n →
      ∀ᵐ x : ℝ ∂volume, Real.IsSimplyNormal (b ^ n) ((b : ℝ) ^ m * x) := by
    intro n m hn; rw [ae_iff]
    have hbn : 1 < b ^ n := one_lt_pow₀ hb (by omega)
    have hbm_ne : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m (by positivity)
    have hpre : {x : ℝ | ¬ Real.IsSimplyNormal (b ^ n) ((b : ℝ) ^ m * x)} =
        ((b : ℝ) ^ m * ·) ⁻¹' {y : ℝ | ¬ Real.IsSimplyNormal (b ^ n) y} := rfl
    rw [hpre, Real.volume_preimage_mul_left hbm_ne, ae_iff.mp (ae_isSimplyNormal hbn), mul_zero]
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
      Real.IsSimplyNormal (b ^ n) ((b : ℝ) ^ m * x) := by
    rw [ae_all_iff]; intro n
    by_cases hn : 0 < n
    · filter_upwards [ae_all_iff.mpr fun m ↦ hpiece n m hn] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hn
  filter_upwards [hall] with x hx
  exact Real.isNormalInBase_iff.mpr ⟨hb, hx⟩

end PaperLib.Real

namespace PaperLib.NumberTheory.KneserKubiliusChamper

/-- **Émile Borel's normal number theorem (1909)**: Lebesgue almost every real number is
absolutely normal (normal in every integer base `b > 1`). -/
theorem borelTheorem_aeReal_absolutelyNormalAllBases :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, Real.IsAbsolutelyNormal x := by
  have hall : ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ b : ℕ, 1 < b → Real.IsNormalInBase b x := by
    rw [MeasureTheory.ae_all_iff]; intro b
    by_cases hb : 1 < b
    · filter_upwards [PaperLib.Real.ae_isNormalInBase hb] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hb
  filter_upwards [hall] with x hx
  exact Real.isAbsolutelyNormal_iff.mpr hx

end PaperLib.NumberTheory.KneserKubiliusChamper

namespace PaperLib.Real

/-- The set of real numbers that fail to be absolutely normal has Lebesgue measure zero. -/
theorem volume_not_isAbsolutelyNormal :
    volume {x : ℝ | ¬ Real.IsAbsolutelyNormal x} = 0 :=
  ae_iff.mp
    PaperLib.NumberTheory.KneserKubiliusChamper.borelTheorem_aeReal_absolutelyNormalAllBases

/-- Every nonempty open interval `(a, b) ⊆ ℝ` contains an absolutely normal number. -/
theorem exists_isAbsolutelyNormal_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, Real.IsAbsolutelyNormal x := by
  by_contra hnone; push Not at hnone
  have hzero : volume (Set.Ioo a b) = 0 :=
    measure_mono_null (fun x hx ↦ hnone x hx) volume_not_isAbsolutelyNormal
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact ne_of_gt hpos hzero

/-- There exists an absolutely normal real number. -/
theorem exists_isAbsolutelyNormal : ∃ x : ℝ, Real.IsAbsolutelyNormal x := by
  obtain ⟨x, _, hx⟩ := exists_isAbsolutelyNormal_in_Ioo (zero_lt_one' ℝ)
  exact ⟨x, hx⟩

/-! ### Section 5: Champernowne's Theorem and Concrete Witnesses -/

private lemma isProperDigits_champernowneSeq_aux (b : ℕ) (hb : 2 ≤ b) :
    Real.IsProperDigits (PaperLib.Nat.champernowneSeq b hb) := by
  rw [Real.isProperDigits_iff]; intro N
  obtain ⟨n, hn, h0⟩ := PaperLib.Nat.exists_ge_subword_champernowneSeq hb
    (fun _ : Fin 1 ↦ (⟨0, by omega⟩ : Fin b)) N
  have hval : (PaperLib.Nat.champernowneSeq b hb n : ℕ) = 0 := congrArg Fin.val (h0 0)
  exact ⟨n, hn, by omega⟩

private lemma champernowneSeq_zero_val_aux (b : ℕ) (hb : 2 ≤ b) :
    (PaperLib.Nat.champernowneSeq b hb 0 : ℕ) = 1 := by
  have hlen : (PaperLib.Nat.msbDigits b hb 1).length = 1 :=
    PaperLib.Nat.length_msbDigits_eq_of_mem_Ico hb le_rfl (by simp) (by simp; omega)
  have hdig := PaperLib.Nat.champernowneSeq_add_length_eq_msbDigits_getElem b hb 0 0
    (by rw [hlen]; exact zero_lt_one)
  rw [PaperLib.Nat.champernownePrefix_zero, List.length_nil, zero_add] at hdig
  have hval := PaperLib.Nat.msbDigits_getElem_val (b := b) (k := 1) (m := 1) (j := 0)
    hb le_rfl (by simp) (by simp; omega) zero_lt_one (by rw [hlen]; exact zero_lt_one)
  rw [← hdig] at hval; simpa [Nat.mod_eq_of_lt (by omega : 1 < b)] using hval

private lemma ofDigits_champernowneSeq_pos_aux (b : ℕ) (hb : 2 ≤ b) :
    0 < Real.ofDigits (PaperLib.Nat.champernowneSeq b hb) := by
  refine lt_of_le_of_ne (Real.ofDigits_nonneg (PaperLib.Nat.champernowneSeq b hb)) fun h ↦ ?_
  have h0 := (Real.ofDigits_eq_zero_iff.mp h.symm) 0
  have hc0 := champernowneSeq_zero_val_aux b hb
  omega

private lemma ofDigits_champernowneSeq_mem_Ico_aux (b : ℕ) (hb : 2 ≤ b) :
    Real.ofDigits (PaperLib.Nat.champernowneSeq b hb) ∈ Set.Ico (0 : ℝ) 1 :=
  (isProperDigits_champernowneSeq_aux b hb).ofDigits_mem_Ico (by omega)

end PaperLib.Real

namespace PaperLib.NumberTheory.KneserKubiliusChamper

/-- **Champernowne's theorem (1933)**: for every integer base `b ≥ 2`, the base-`b` Champernowne
constant `Real.ofDigits (PaperLib.Nat.champernowneSeq b hb)` is normal in base `b`. -/
theorem champernowneConstant_isNormalInBase_b (b : ℕ) (hb : 2 ≤ b) :
    Real.IsNormalInBase b (Real.ofDigits (PaperLib.Nat.champernowneSeq b hb)) := by
  have : NeZero b := ⟨by omega⟩
  refine PaperLib.Real.isNormalInBase_of_isNormalWordSeq (by omega) ?_
  rw [Int.fract_eq_self.mpr (PaperLib.Real.ofDigits_champernowneSeq_mem_Ico_aux b hb),
    Real.digits_ofDigits_of_isProperDigits (by omega)
      (PaperLib.Real.isProperDigits_champernowneSeq_aux b hb)]
  exact PaperLib.Nat.isNormalWordSeq_champernowneSeq hb

end PaperLib.NumberTheory.KneserKubiliusChamper

namespace PaperLib.Real

/-- By Wall's theorem, the geometric orbit `n ↦ b ^ n * C_b` of the base-`b` Champernowne constant
is equidistributed modulo one. -/
theorem champernowneConstant_pow_mul_isEquidistributedModOne (b : ℕ) (hb : 2 ≤ b) :
    Real.IsEquidistributedModOne
      (fun n : ℕ ↦ (b : ℝ) ^ n * Real.ofDigits (PaperLib.Nat.champernowneSeq b hb)) :=
  (PaperLib.NumberTheory.KneserKubiliusChamper.wallTheorem_baseBNormal_iff_bPowX_equidist
      (by omega) _).mp
    (PaperLib.NumberTheory.KneserKubiliusChamper.champernowneConstant_isNormalInBase_b b hb)

/-- Weyl exponential-sum cancellation along the geometric orbit of the base-`b` Champernowne
constant. -/
theorem champernowneConstant_tendsto_stdExp_int (b : ℕ) (hb : 2 ≤ b) {h : ℤ} (hh : h ≠ 0) :
    Tendsto
      (fun N : ℕ ↦
        (N : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N,
            CircleMethod.stdExp
              ((h : ℝ) * ((b : ℝ) ^ n * Real.ofDigits (PaperLib.Nat.champernowneSeq b hb))))
      atTop (𝓝 0) :=
  (isNormalInBase_iff_tendsto_stdExp_int (by omega) _).mp
    (PaperLib.NumberTheory.KneserKubiliusChamper.champernowneConstant_isNormalInBase_b b hb) h hh

/-- For every integer base `b ≥ 2` and exponent `r ≥ 1`, the base-`b` Champernowne constant is also
normal in base `b ^ r`. -/
theorem champernowneConstant_isNormalInBase_pow (b r : ℕ) (hb : 2 ≤ b) (hr : 1 ≤ r) :
    Real.IsNormalInBase (b ^ r) (Real.ofDigits (PaperLib.Nat.champernowneSeq b hb)) :=
  (isNormalInBase_pow_iff (by omega) hr _).mpr
    (PaperLib.NumberTheory.KneserKubiliusChamper.champernowneConstant_isNormalInBase_b b hb)

/-- Every non-constant rational affine image `q * C_b + r` (`q ≠ 0`) of the base-`b` Champernowne
constant is normal in base `b`. -/
theorem champernowneConstant_ratCast_mul_add_isNormalInBase
    (b : ℕ) (hb : 2 ≤ b) {q : ℚ} (hq : q ≠ 0) (r : ℚ) :
    Real.IsNormalInBase b
      ((q : ℝ) * Real.ofDigits (PaperLib.Nat.champernowneSeq b hb) + (r : ℝ)) :=
  (isNormalInBase_ratCast_mul_add_iff (by omega) _ hq r).mpr
    (PaperLib.NumberTheory.KneserKubiliusChamper.champernowneConstant_isNormalInBase_b b hb)

end PaperLib.Real

namespace PaperLib.NumberTheory.KneserKubiliusChamper

/-- Concrete witness for the binary Champernowne constant `C₂`: it lies in `(0, 1)`, is normal in
base `2`, begins with the 15-bit prefix `[1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1]`, and
every binary block of length `k` occurs with asymptotic frequency `1 / 2 ^ k`. -/
private theorem binaryChampernowne_blockFreq_witness :
    let C₂ := Real.ofDigits (PaperLib.Nat.champernowneSeq 2 (by decide))
    0 < C₂ ∧ C₂ < 1 ∧ Real.IsNormalInBase 2 C₂ ∧
    List.infPrefix (PaperLib.Nat.champernowneSeq 2 (by decide)) 15 =
      [1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1] ∧
    ∀ (k : ℕ) (w : Fin k → Fin 2),
      Tendsto (fun N : ℕ ↦ (Real.wordCount 2 C₂ w N : ℝ) / (N : ℝ))
        atTop (𝓝 (1 / (2 : ℝ) ^ k)) := by
  dsimp only
  have hnorm :
      Real.IsNormalInBase 2 (Real.ofDigits (PaperLib.Nat.champernowneSeq 2 (by decide))) :=
    champernowneConstant_isNormalInBase_b 2 (by decide)
  refine ⟨PaperLib.Real.ofDigits_champernowneSeq_pos_aux 2 (by decide),
    (PaperLib.Real.ofDigits_champernowneSeq_mem_Ico_aux 2 (by decide)).2,
    hnorm, ?_, fun k w ↦ hnorm.tendsto_wordCount_div w⟩
  decide

end PaperLib.NumberTheory.KneserKubiliusChamper

namespace PaperLib.Real

/-- Concrete negative witness at `1 / 3`: its dyadic orbit `n ↦ 2 ^ n * (1 / 3)` is not
equidistributed modulo one. -/
theorem not_isEquidistributedModOne_pow_two_mul_one_third :
    ¬ Real.IsEquidistributedModOne (fun n : ℕ ↦ (2 : ℝ) ^ n * (1 / 3 : ℝ)) :=
  fun heq ↦ Real.not_isNormalInBase_two_one_third
    ((PaperLib.NumberTheory.KneserKubiliusChamper.wallTheorem_baseBNormal_iff_bPowX_equidist
      (by decide) (1 / 3 : ℝ)).mpr heq)

end PaperLib.Real

end
