/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.MalgrangeDivision.FourierCutoffs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Weierstrass Root-Free Strips, Polynomial Factors, and `PolySmoothBound` Helpers

This module establishes root-free horizontal strip lower bounds, Lipschitz estimates, polynomial
division factorizations, smooth scalar clamping, and `PolySmoothBound` closure lemmas for real
monic Weierstrass polynomials `MalgrangeDivision.weierstrassPoly`, building on
`PaperLib.Analysis.Calculus.MalgrangeDivision.FourierCutoffs`. All proofs rely solely on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MalgrangeDivision.norm_weierstrassPoly_ge_one`, `MalgrangeDivision.exists_rootFree_strip`,
  `MalgrangeDivision.norm_weierstrassPoly_ge_pow_of_strip`,
  `MalgrangeDivision.weierstrassPoly_lipschitz`: Cauchy root bounds, pigeonholed root-free strips,
  and Lipschitz continuity for `weierstrassPoly`.
* `MalgrangeDivision.polyFactor`, `MalgrangeDivision.weierstrassPoly_sub_eq`,
  `MalgrangeDivision.subinterval_of_mem_Icc`: polynomial division difference factorization and
  subinterval extraction.
* `MalgrangeDivision.scalarClamp`, `MalgrangeDivision.expClamp`,
  `MalgrangeDivision.polySmoothBound_cexp_fourier`,
  `MalgrangeDivision.polySmoothBound_weierstrassPoly`,
  `MalgrangeDivision.polySmoothBound_polyFactor`, `MalgrangeDivision.polySmoothBound_normSq`,
  `MalgrangeDivision.integrable_sub_inv_mul_of_closedBall`: smooth clamping, `PolySmoothBound`
  closure lemmas, and compact Cauchy-kernel integrability.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set
open scoped ContDiff Real Topology

namespace MalgrangeDivision

/-! ### 1. Cauchy Root Bounds, Root-Free Strips, and Polynomial Division Identities -/

/-- Outside the Cauchy disk `‖z‖ ≥ 2 + 2 * R'` (for `k ≥ 1`, `R' ≥ 1`, and `|b j| ≤ R'`), any
monic Weierstrass polynomial satisfies `1 ≤ ‖weierstrassPoly k z b‖`. -/
theorem norm_weierstrassPoly_ge_one {k : ℕ} (hk : 1 ≤ k) {R' : ℝ} (hR' : 1 ≤ R')
    {b : Fin k → ℝ} (hb : ∀ j, |b j| ≤ R') {z : ℂ} (hz : 2 + 2 * R' ≤ ‖z‖) :
    1 ≤ ‖weierstrassPoly k z b‖ := by
  have hz2 : 2 ≤ ‖z‖ := by linarith
  have hsum : ‖∑ j : Fin k, (b j : ℂ) * z ^ (j : ℕ)‖ ≤ (1 / 2 : ℝ) * ‖z‖ ^ k := by
    have h1 : ‖∑ j : Fin k, (b j : ℂ) * z ^ (j : ℕ)‖ ≤
        R' * ∑ j ∈ Finset.range k, ‖z‖ ^ j := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin k, ‖(b j : ℂ) * z ^ (j : ℕ)‖
          = ∑ j : Fin k, |b j| * ‖z‖ ^ (j : ℕ) := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        _ ≤ ∑ j : Fin k, R' * ‖z‖ ^ (j : ℕ) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hb j) (by positivity)
        _ = R' * ∑ j : Fin k, ‖z‖ ^ (j : ℕ) := (Finset.mul_sum _ _ _).symm
        _ = R' * ∑ j ∈ Finset.range k, ‖z‖ ^ j := by
            congr 1; rw [Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [Finset.mem_range.mp hj]
    have hgeom : (∑ j ∈ Finset.range k, ‖z‖ ^ j) * (‖z‖ - 1) = ‖z‖ ^ k - 1 :=
      geom_sum_mul ‖z‖ k
    have hgeom_le : ∑ j ∈ Finset.range k, ‖z‖ ^ j ≤ ‖z‖ ^ k / (‖z‖ - 1) := by
      rw [le_div_iff₀ (by linarith), hgeom]; linarith
    have hratio : R' / (‖z‖ - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
    calc ‖∑ j : Fin k, (b j : ℂ) * z ^ (j : ℕ)‖
        ≤ R' * (‖z‖ ^ k / (‖z‖ - 1)) := h1.trans (mul_le_mul_of_nonneg_left hgeom_le (by linarith))
      _ = (R' / (‖z‖ - 1)) * ‖z‖ ^ k := by ring
      _ ≤ (1 / 2) * ‖z‖ ^ k := mul_le_mul_of_nonneg_right hratio (by positivity)
  have hrev := norm_sub_norm_le (z ^ k) (-(∑ j : Fin k, (b j : ℂ) * z ^ (j : ℕ)))
  rw [sub_neg_eq_add, norm_neg, norm_pow] at hrev
  have hpow2 : 2 ≤ ‖z‖ ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ ‖z‖ ^ 1 := pow_le_pow_left₀ zero_le_two hz2 1
      _ ≤ ‖z‖ ^ k := pow_le_pow_right₀ (by linarith) hk
  rw [weierstrassPoly_apply]
  linarith

private noncomputable def weierstrassC (k : ℕ) (b : Fin k → ℝ) : ℂ[X] :=
  Polynomial.X ^ k + ∑ j : Fin k, Polynomial.C (b j : ℂ) * Polynomial.X ^ (j : ℕ)

private lemma weierstrassC_props (k : ℕ) (b : Fin k → ℝ) :
    (weierstrassC k b).Monic ∧ (weierstrassC k b).natDegree = k ∧
      (weierstrassC k b).Splits ∧ (weierstrassC k b).roots.card = k ∧
      ∀ z : ℂ, (weierstrassC k b).eval z = weierstrassPoly k z b := by
  let q : ℂ[X] := ∑ j : Fin k, Polynomial.C (b j : ℂ) * Polynomial.X ^ (j : ℕ)
  have hdeg_q : q.degree < (k : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < k)).mpr fun j _ ↦ ?_
    calc (Polynomial.C (b j : ℂ) * Polynomial.X ^ (j : ℕ)).degree
        ≤ (Polynomial.C (b j : ℂ)).degree + (Polynomial.X ^ (j : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (j : ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
      _ = ((j : ℕ) : WithBot ℕ) := by simp
      _ < (k : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.isLt
  have hmonic : (weierstrassC k b).Monic :=
    (Polynomial.monic_X_pow k).add_of_left (by simpa [Polynomial.degree_X_pow] using hdeg_q)
  have hdeg : (weierstrassC k b).natDegree = k := by
    rw [weierstrassC, Polynomial.natDegree_add_eq_left_of_degree_lt
      (by simpa [Polynomial.degree_X_pow] using hdeg_q), Polynomial.natDegree_X_pow]
  have hsplits : (weierstrassC k b).Splits := IsAlgClosed.splits _
  have hcard : (weierstrassC k b).roots.card = k := by
    rw [← hsplits.natDegree_eq_card_roots, hdeg]
  have heval : ∀ z : ℂ, (weierstrassC k b).eval z = weierstrassPoly k z b := fun z ↦ by
    simp [weierstrassC, weierstrassPoly_apply, Polynomial.eval_finsetSum]
  exact ⟨hmonic, hdeg, hsplits, hcard, heval⟩

/-- Pigeonhole root-free horizontal strip: for any `k` and `h > 0`, among the `k + 1` strips
`((3 * s + 1) * h, (3 * s + 4) * h)`, at least one contains neither `z.im` nor `-z.im` for any
root `z` of `weierstrassPoly k z b`. -/
theorem exists_rootFree_strip {k : ℕ} (b : Fin k → ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ s : Fin (k + 1), ∀ z : ℂ, weierstrassPoly k z b = 0 →
      z.im ∉ Set.Ioo ((3 * (s : ℝ) + 1) * h) ((3 * (s : ℝ) + 4) * h) ∧
      (-z.im) ∉ Set.Ioo ((3 * (s : ℝ) + 1) * h) ((3 * (s : ℝ) + 4) * h) := by
  obtain ⟨hmonic, _, _, hcard, heval⟩ := weierstrassC_props k b
  let P := weierstrassC k b
  let W : Fin (k + 1) → Set ℝ :=
    fun s ↦ Set.Ioo ((3 * (s : ℝ) + 1) * h) ((3 * (s : ℝ) + 4) * h)
  have hdisj : Pairwise fun s₁ s₂ ↦ Disjoint (W s₁) (W s₂) := by
    have hordered : ∀ a b : Fin (k + 1), (a : ℕ) < (b : ℕ) → Disjoint (W a) (W b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      have hle : (3 * (a : ℝ) + 4) * h ≤ (3 * (b : ℝ) + 1) * h := by nlinarith
      linarith [hy₁.2, hy₂.1]
    intro s₁ s₂ hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_iff.mpr hne) with hlt | hgt
    · exact hordered s₁ s₂ hlt
    · exact (hordered s₂ s₁ hgt).symm
  let bad : Finset (Fin (k + 1)) :=
    P.roots.toFinset.biUnion fun z ↦ Finset.univ.filter fun s ↦ |z.im| ∈ W s
  have hbad_card : bad.card ≤ k := by
    calc bad.card
        ≤ ∑ z ∈ P.roots.toFinset, (Finset.univ.filter fun s ↦ |z.im| ∈ W s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ P.roots.toFinset, 1 := Finset.sum_le_sum fun z _ ↦
          Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ by
            rw [Finset.mem_filter] at hs₁ hs₂
            by_contra hne
            exact (Set.disjoint_left.mp (hdisj hne) hs₁.2 hs₂.2).elim
      _ = P.roots.toFinset.card := by simp
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ = k := hcard
  have hlt_card : bad.card < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  refine ⟨s, fun z hz ↦ ?_⟩
  have hz_mem : z ∈ P.roots := (Polynomial.mem_roots hmonic.ne_zero).mpr (by
    rw [Polynomial.IsRoot, heval z]; exact hz)
  have habs : |z.im| ∉ W s := fun hmem ↦ hs <|
    Finset.mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr hz_mem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hmem⟩⟩
  refine ⟨fun h1 ↦ habs ?_, fun h2 ↦ habs ?_⟩
  · rw [← abs_of_pos (lt_trans (mul_pos (by positivity) hh) h1.1)] at h1
    exact h1
  · rw [← abs_of_pos (lt_trans (mul_pos (by positivity) hh) h2.1), abs_neg] at h2
    exact h2

/-- On the middle third `|z.im| ∈ [(3 * s + 2) * h, (3 * s + 3) * h]` of a root-free strip,
`h ^ k ≤ ‖weierstrassPoly k z b‖`. -/
theorem norm_weierstrassPoly_ge_pow_of_strip {k : ℕ} (b : Fin k → ℝ) {h : ℝ} (hh : 0 < h)
    {s : Fin (k + 1)}
    (hs : ∀ r : ℂ, weierstrassPoly k r b = 0 →
      r.im ∉ Set.Ioo ((3 * (s : ℝ) + 1) * h) ((3 * (s : ℝ) + 4) * h) ∧
      (-r.im) ∉ Set.Ioo ((3 * (s : ℝ) + 1) * h) ((3 * (s : ℝ) + 4) * h))
    {z : ℂ} (hz : |z.im| ∈ Set.Icc ((3 * (s : ℝ) + 2) * h) ((3 * (s : ℝ) + 3) * h)) :
    h ^ k ≤ ‖weierstrassPoly k z b‖ := by
  obtain ⟨hmonic, _, hsplits, hcard, heval⟩ := weierstrassC_props k b
  let P := weierstrassC k b
  have hprod := hsplits.eq_prod_roots_of_monic hmonic
  have hfactor : weierstrassPoly k z b = (P.roots.map (fun r ↦ z - r)).prod := by
    rw [← heval z]
    conv_lhs => rw [hprod]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map, P]
  have hnorm_mprod (m : Multiset ℂ) : ‖m.prod‖ = (m.map (‖·‖)).prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [ih]
  rw [hfactor, hnorm_mprod, Multiset.map_map]
  have hdist : ∀ r ∈ P.roots, h ≤ ‖z - r‖ := by
    intro r hr
    have hrt : weierstrassPoly k r b = 0 :=
      (heval r).symm.trans ((Polynomial.mem_roots hmonic.ne_zero).mp hr)
    have hnot := hs r hrt
    have him : h ≤ |(|z.im| - |r.im|)| := by
      have hnot_abs : |r.im| ∉ Set.Ioo ((3 * (s : ℝ) + 1) * h) ((3 * (s : ℝ) + 4) * h) := by
        by_cases hneg : r.im < 0
        · rw [abs_of_neg hneg]; exact hnot.2
        · rw [abs_of_nonneg (not_lt.mp hneg)]; exact hnot.1
      rcases le_or_gt |r.im| ((3 * (s : ℝ) + 1) * h) with hle | hgt
      · rw [abs_of_nonneg (by linarith [hz.1])]
        linarith [hz.1]
      · have hge : (3 * (s : ℝ) + 4) * h ≤ |r.im| := by
          by_contra hlt
          exact hnot_abs ⟨hgt, not_le.mp hlt⟩
        rw [abs_of_nonpos (by linarith [hz.2])]
        linarith [hz.2]
    have him2 : |(|z.im| - |r.im|)| ≤ |z.im - r.im| := abs_abs_sub_abs_le_abs_sub _ _
    have him3 : |(z - r).im| ≤ ‖z - r‖ := Complex.abs_im_le_norm (z - r)
    rw [Complex.sub_im] at him3
    exact him.trans (him2.trans him3)
  have hprod_le : ∀ m : Multiset ℂ, (∀ r ∈ m, h ≤ ‖z - r‖) →
      h ^ m.card ≤ (m.map ((‖·‖) ∘ fun r ↦ z - r)).prod := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
        Function.comp_apply]
      exact mul_le_mul (hm r (Multiset.mem_cons_self r m))
        (ih fun s hs ↦ hm s (Multiset.mem_cons_of_mem hs)) (pow_nonneg hh.le _) (norm_nonneg _)
  rw [← hcard]
  exact hprod_le P.roots hdist

/-- Uniform Lipschitz bound for `weierstrassPoly k · b` on the closed disk `closedBall 0 R_b`. -/
theorem weierstrassPoly_lipschitz {k : ℕ} {R' R_b : ℝ} (hR' : 0 ≤ R') (hRb : 1 ≤ R_b)
    {b : Fin k → ℝ} (hb : ∀ j, |b j| ≤ R') {z w : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R_b) (hw : w ∈ closedBall (0 : ℂ) R_b) :
    ‖weierstrassPoly k z b - weierstrassPoly k w b‖ ≤
      ((1 + (k : ℝ) * R') * ((k : ℝ) * R_b ^ k)) * ‖z - w‖ := by
  rw [mem_closedBall_zero_iff] at hz hw
  have hpow_diff (m : ℕ) (hm : m ≤ k) :
      ‖z ^ m - w ^ m‖ ≤ (k : ℝ) * R_b ^ k * ‖z - w‖ := by
    rw [← geom_sum₂_mul z w m, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (z - w))
    calc ‖∑ i ∈ Finset.range m, z ^ i * w ^ (m - 1 - i)‖
        ≤ ∑ i ∈ Finset.range m, ‖z ^ i * w ^ (m - 1 - i)‖ :=
          norm_sum_le (Finset.range m) fun i ↦ z ^ i * w ^ (m - 1 - i)
      _ = ∑ i ∈ Finset.range m, ‖z‖ ^ i * ‖w‖ ^ (m - 1 - i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow, norm_pow]
      _ ≤ ∑ i ∈ Finset.range m, R_b ^ i * R_b ^ (m - 1 - i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz i)
              (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity) (by positivity)
      _ ≤ ∑ _i ∈ Finset.range m, R_b ^ k := Finset.sum_le_sum fun i hi ↦ by
          rw [← pow_add]
          exact pow_le_pow_right₀ hRb (by have := Finset.mem_range.mp hi; omega)
      _ = (m : ℝ) * R_b ^ k := by simp
      _ ≤ (k : ℝ) * R_b ^ k := by gcongr
  have hdiff : weierstrassPoly k z b - weierstrassPoly k w b =
      (z ^ k - w ^ k) + ∑ j : Fin k, (b j : ℂ) * (z ^ (j : ℕ) - w ^ (j : ℕ)) := by
    simp only [weierstrassPoly_apply]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖∑ j : Fin k, (b j : ℂ) * (z ^ (j : ℕ) - w ^ (j : ℕ))‖ ≤
      (k : ℝ) * R' * ((k : ℝ) * R_b ^ k * ‖z - w‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin k, ‖(b j : ℂ) * (z ^ (j : ℕ) - w ^ (j : ℕ))‖
        = ∑ j : Fin k, |b j| * ‖z ^ (j : ℕ) - w ^ (j : ℕ)‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin k, R' * ((k : ℝ) * R_b ^ k * ‖z - w‖) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hb j) (hpow_diff j (le_of_lt j.isLt)) (norm_nonneg _) hR'
      _ = (k : ℝ) * R' * ((k : ℝ) * R_b ^ k * ‖z - w‖) := by simp; ring
  calc ‖z ^ k - w ^ k‖ + ‖∑ j : Fin k, (b j : ℂ) * (z ^ (j : ℕ) - w ^ (j : ℕ))‖
      ≤ (k : ℝ) * R_b ^ k * ‖z - w‖ + (k : ℝ) * R' * ((k : ℝ) * R_b ^ k * ‖z - w‖) :=
        add_le_add (hpow_diff k le_rfl) hsum
    _ = ((1 + (k : ℝ) * R') * ((k : ℝ) * R_b ^ k)) * ‖z - w‖ := by ring

/-- Extract a subinterval `[u₁, u₂] ⊆ [A, B]` of length `d` near any point `u₀ ∈ [A, B]`. -/
theorem subinterval_of_mem_Icc {A B u₀ d : ℝ} (hd : 0 ≤ d) (hBA : 2 * d ≤ B - A)
    (hu : u₀ ∈ Set.Icc A B) :
    ∃ u₁ u₂ : ℝ, A ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₂ ≤ B ∧ u₂ - u₁ = d ∧
      ∀ u ∈ Set.Icc u₁ u₂, |u - u₀| ≤ d := by
  by_cases hright : u₀ + d ≤ B
  · refine ⟨u₀, u₀ + d, hu.1, by linarith, hright, by ring, fun u hu12 ↦ ?_⟩
    rw [abs_le]
    exact ⟨by linarith [hu12.1], by linarith [hu12.2]⟩
  · refine ⟨u₀ - d, u₀, by linarith, by linarith, hu.2, by ring, fun u hu12 ↦ ?_⟩
    rw [abs_le]
    exact ⟨by linarith [hu12.1], by linarith [hu12.2]⟩

/-- The `j`-th coefficient polynomial factor in the divided difference
`(weierstrassPoly k w a - weierstrassPoly k z a) / (w - z)`. -/
def polyFactor (k : ℕ) (j : Fin k) (z : ℂ) (a : Fin k → ℝ) : ℂ :=
  z ^ (k - 1 - (j : ℕ)) +
    ∑ m : Fin k, if (j : ℕ) < (m : ℕ) then (a m : ℂ) * z ^ ((m : ℕ) - 1 - (j : ℕ)) else 0

/-- Definitional evaluation formula for `MalgrangeDivision.polyFactor`. -/
@[simp]
theorem polyFactor_apply (k : ℕ) (j : Fin k) (z : ℂ) (a : Fin k → ℝ) :
    polyFactor k j z a = z ^ (k - 1 - (j : ℕ)) +
      ∑ m : Fin k, if (j : ℕ) < (m : ℕ) then (a m : ℂ) * z ^ ((m : ℕ) - 1 - (j : ℕ)) else 0 := by
  unfold polyFactor
  rfl

/-- Divided difference factorization of `weierstrassPoly k w a - weierstrassPoly k z a`. -/
theorem weierstrassPoly_sub_eq {k : ℕ} (w z : ℂ) (a : Fin k → ℝ) :
    weierstrassPoly k w a - weierstrassPoly k z a =
      (w - z) * ∑ j : Fin k, polyFactor k j z a * w ^ (j : ℕ) := by
  have hpow (m : ℕ) : w ^ m - z ^ m =
      (w - z) * ∑ j ∈ Finset.range m, z ^ (m - 1 - j) * w ^ j := by
    rw [← geom_sum₂_mul w z m, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (w ^ j) (z ^ (m - 1 - j))
  have htop : w ^ k - z ^ k =
      (w - z) * ∑ j : Fin k, z ^ (k - 1 - (j : ℕ)) * w ^ (j : ℕ) := by
    rw [hpow k, Finset.sum_fin_eq_sum_range]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  have hlow (m : Fin k) : w ^ (m : ℕ) - z ^ (m : ℕ) =
      (w - z) * ∑ j : Fin k,
        (if (j : ℕ) < (m : ℕ) then z ^ ((m : ℕ) - 1 - (j : ℕ)) else 0) * w ^ (j : ℕ) := by
    rw [hpow (m : ℕ)]
    congr 1
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter (p := fun j : Fin k ↦ (j : ℕ) < (m : ℕ))]
    symm
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans m.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  calc weierstrassPoly k w a - weierstrassPoly k z a
      = (w ^ k - z ^ k) + ∑ m : Fin k, (a m : ℂ) * (w ^ (m : ℕ) - z ^ (m : ℕ)) := by
        simp only [weierstrassPoly_apply]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ (mul_sub _ _ _).symm
    _ = (w - z) * (∑ j : Fin k, z ^ (k - 1 - (j : ℕ)) * w ^ (j : ℕ) +
          ∑ m : Fin k, ∑ j : Fin k,
            (if (j : ℕ) < (m : ℕ) then (a m : ℂ) * z ^ ((m : ℕ) - 1 - (j : ℕ)) else 0) *
              w ^ (j : ℕ)) := by
        rw [htop, mul_add]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun (m : Fin k) _ ↦ ?_
        rw [hlow m]
        calc (a m : ℂ) * ((w - z) *
              ∑ j : Fin k, (if (j : ℕ) < (m : ℕ) then z ^ ((m : ℕ) - 1 - (j : ℕ)) else 0) *
                w ^ (j : ℕ))
            = (w - z) * ((a m : ℂ) *
                ∑ j : Fin k, (if (j : ℕ) < (m : ℕ) then z ^ ((m : ℕ) - 1 - (j : ℕ)) else 0) *
                  w ^ (j : ℕ)) := by ring
          _ = (w - z) * ∑ j : Fin k,
                (if (j : ℕ) < (m : ℕ) then (a m : ℂ) * z ^ ((m : ℕ) - 1 - (j : ℕ)) else 0) *
                  w ^ (j : ℕ) := by
              rw [Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun (j : Fin k) _ ↦ by split_ifs <;> ring
    _ = (w - z) * ∑ j : Fin k, polyFactor k j z a * w ^ (j : ℕ) := by
        congr 1
        rw [Finset.sum_comm]
        simp_rw [polyFactor, add_mul, Finset.sum_mul, Finset.sum_add_distrib]

/-! ### 2. Smooth Scalar Clamping, `PolySmoothBound` Helpers, and Integrability -/

/-- Smooth scalar clamping function equal to `x` for `|x| ≤ R` and vanishing for `2 * R ≤ |x|`. -/
def scalarClamp (R x : ℝ) : ℝ :=
  Real.smoothTransition (2 - x ^ 2 / R ^ 2) * x

/-- Definitional formula for `MalgrangeDivision.scalarClamp`. -/
@[simp]
theorem scalarClamp_apply (R x : ℝ) :
    scalarClamp R x = Real.smoothTransition (2 - x ^ 2 / R ^ 2) * x := by
  unfold scalarClamp
  rfl

/-- On `|x| ≤ R` (for `0 < R`), `scalarClamp R x = x`. -/
theorem scalarClamp_eq_self {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : |x| ≤ R) :
    scalarClamp R x = x := by
  have hx2 : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x]
    nlinarith [abs_nonneg x]
  have hdiv : x ^ 2 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hx2
  have hst : Real.smoothTransition (2 - x ^ 2 / R ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [scalarClamp, hst, one_mul]

/-- Outside `|x| ≥ 2 * R` (for `0 < R`), `scalarClamp R x = 0`. -/
theorem scalarClamp_zero {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : 2 * R ≤ |x|) :
    scalarClamp R x = 0 := by
  have hx2 : 4 * R ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    nlinarith
  have hdiv : 2 ≤ x ^ 2 / R ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg R]
  have hst : Real.smoothTransition (2 - x ^ 2 / R ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [scalarClamp, hst, zero_mul]

/-- Global $C^\infty$ smoothness of `scalarClamp R`. -/
theorem contDiff_scalarClamp (R : ℝ) : ContDiff ℝ ∞ (scalarClamp R) :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub ((contDiff_id.pow 2).div_const _))).mul contDiff_id

/-- `scalarClamp R` satisfies `PolySmoothBound` whenever `0 < R`. -/
theorem polySmoothBound_scalarClamp {R : ℝ} (hR : 0 < R) :
    PolySmoothBound (fun (_ : ℤ) x ↦ scalarClamp R x) :=
  polySmoothBound_of_hasCompactSupport (contDiff_scalarClamp R)
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * R)) fun x hx ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hx
      exact scalarClamp_zero hR hx.le)

/-- Bounded smooth real exponential agreeing with `Real.exp t` on `|t| ≤ 3 * π`. -/
def expClamp (t : ℝ) : ℝ :=
  Real.exp (scalarClamp (3 * Real.pi) t)

/-- Definitional formula for `MalgrangeDivision.expClamp`. -/
theorem expClamp_def (t : ℝ) : expClamp t = Real.exp (scalarClamp (3 * Real.pi) t) := by
  unfold expClamp
  rfl

/-- On `|t| ≤ 3 * π`, `expClamp t = Real.exp t`. -/
theorem expClamp_eq_exp {t : ℝ} (ht : |t| ≤ 3 * Real.pi) :
    expClamp t = Real.exp t := by
  rw [expClamp, scalarClamp_eq_self (by positivity) ht]

/-- `expClamp` satisfies `PolySmoothBound`. -/
theorem polySmoothBound_expClamp :
    PolySmoothBound (fun (_ : ℤ) (t : ℝ) ↦ expClamp t) := by
  let f₀ : ℝ → ℝ := fun t ↦ expClamp t - 1
  have hcd : ContDiff ℝ ∞ f₀ :=
    ((contDiff_scalarClamp (3 * Real.pi)).exp).sub contDiff_const
  have hsupp : HasCompactSupport f₀ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (6 * Real.pi)) fun t ht ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at ht
      have h0 : scalarClamp (3 * Real.pi) t = 0 :=
        scalarClamp_zero (by positivity) (by linarith)
      dsimp only [f₀, expClamp]
      rw [h0, Real.exp_zero, sub_self]
  have hf₀ := polySmoothBound_of_hasCompactSupport hcd hsupp
  have h1 := polySmoothBound_const_fun (E := ℝ) (c := fun _ ↦ (1 : ℝ))
    ⟨0, 1, zero_le_one, fun _ ↦ by norm_num⟩
  simpa [f₀] using polySmoothBound_add hf₀ h1

/-- The Fourier modes `t ↦ Complex.exp (Real.pi * Complex.I * n * t)` satisfy `PolySmoothBound`. -/
theorem polySmoothBound_cexp_fourier :
    PolySmoothBound (fun (n : ℤ) (x : ℝ) ↦ Complex.exp (Real.pi * Complex.I * n * x)) := by
  let ℓ (n : ℤ) : ℝ →L[ℝ] ℂ := (Real.pi * Complex.I * (n : ℂ)) • Complex.ofRealCLM
  have heq (n : ℤ) (x : ℝ) :
      Complex.exp (Real.pi * Complex.I * n * x) = Complex.exp (ℓ n x) := by
    simp [ℓ, mul_assoc]
  simp_rw [heq]
  refine (polySmoothBound_def _).mpr
    ⟨fun n ↦ (ℓ n).contDiff.cexp, fun m ↦ ⟨m, Real.pi ^ m, by positivity, fun n d hd x ↦ ?_⟩⟩
  have hre : (ℓ n x).re = 0 := by simp [ℓ, Complex.mul_re]
  have hexp : ‖Complex.exp (ℓ n x)‖ = 1 := by rw [Complex.norm_exp, hre, Real.exp_zero]
  have hre_clm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one fun t ↦ by simp
  have hL : ‖ℓ n‖ ≤ Real.pi * (1 + |(n : ℝ)|) := by
    calc ‖ℓ n‖
        ≤ ‖Real.pi * Complex.I * (n : ℂ)‖ * ‖Complex.ofRealCLM‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖Real.pi * Complex.I * (n : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left hre_clm (norm_nonneg _)
      _ = Real.pi * |(n : ℝ)| := by simp [Complex.norm_real, abs_of_pos Real.pi_pos]
      _ ≤ Real.pi * (1 + |(n : ℝ)|) := mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have hS : (1 : ℝ) ≤ 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  calc ‖iteratedFDeriv ℝ d (fun y ↦ Complex.exp (ℓ n y)) x‖
      ≤ ‖Complex.exp (ℓ n x)‖ * ‖ℓ n‖ ^ d :=
        ContinuousLinearMap.norm_iteratedFDeriv_cexp_comp_le (ℓ n) d x
    _ ≤ 1 * (Real.pi * (1 + |(n : ℝ)|)) ^ d :=
        mul_le_mul hexp.le (pow_le_pow_left₀ (norm_nonneg _) hL d) (by positivity) zero_le_one
    _ = Real.pi ^ d * (1 + |(n : ℝ)|) ^ d := by rw [one_mul, mul_pow]
    _ ≤ Real.pi ^ m * (1 + |(n : ℝ)|) ^ m :=
        mul_le_mul (pow_le_pow_right₀ hpi hd) (pow_le_pow_right₀ hS hd)
          (by positivity) (by positivity)

/-- Composition of `weierstrassPoly` with `PolySmoothBound` families satisfies
`PolySmoothBound`. -/
theorem polySmoothBound_weierstrassPoly {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : ℤ → E → ℂ} {a : ℤ → E → Fin k → ℝ}
    (hz : PolySmoothBound z) (ha : PolySmoothBound a) :
    PolySmoothBound (fun n x ↦ weierstrassPoly k (z n x) (a n x)) := by
  have hzk := polySmoothBound_pow hz k
  have hsum : PolySmoothBound (fun n x ↦ ∑ j : Fin k, (a n x j : ℂ) * z n x ^ (j : ℕ)) := by
    refine polySmoothBound_of_on_univ (polySmoothBoundOn_sum Finset.univ fun j _ ↦ ?_)
    have haj : PolySmoothBound (fun n x ↦ (a n x j : ℂ)) :=
      polySmoothBound_ofReal (polySmoothBound_left_clm (ContinuousLinearMap.proj j) ha)
    exact polySmoothBound_to_on Set.univ (polySmoothBound_mul haj (polySmoothBound_pow hz j))
  simpa only [weierstrassPoly_apply] using polySmoothBound_add hzk hsum

/-- Composition of `polyFactor k j` with `PolySmoothBound` families satisfies `PolySmoothBound`. -/
theorem polySmoothBound_polyFactor {k : ℕ} (j : Fin k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : ℤ → E → ℂ} {a : ℤ → E → Fin k → ℝ}
    (hz : PolySmoothBound z) (ha : PolySmoothBound a) :
    PolySmoothBound (fun n x ↦ polyFactor k j (z n x) (a n x)) := by
  have hhead := polySmoothBound_pow hz (k - 1 - (j : ℕ))
  have htail : PolySmoothBound (fun n x ↦
      ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ (j : ℕ) < (m : ℕ)),
        (a n x m : ℂ) * z n x ^ ((m : ℕ) - 1 - (j : ℕ))) := by
    refine polySmoothBound_of_on_univ (polySmoothBoundOn_sum _ fun m _ ↦ ?_)
    have ham : PolySmoothBound (fun n x ↦ (a n x m : ℂ)) :=
      polySmoothBound_ofReal (polySmoothBound_left_clm (ContinuousLinearMap.proj m) ha)
    exact polySmoothBound_to_on Set.univ
      (polySmoothBound_mul ham (polySmoothBound_pow hz ((m : ℕ) - 1 - (j : ℕ))))
  have heq (n : ℤ) (x : E) :
      polyFactor k j (z n x) (a n x) =
        z n x ^ (k - 1 - (j : ℕ)) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ (j : ℕ) < (m : ℕ)),
            (a n x m : ℂ) * z n x ^ ((m : ℕ) - 1 - (j : ℕ)) := by
    simp only [polyFactor, Finset.sum_filter]
  simp_rw [heq]
  exact polySmoothBound_add hhead htail

/-- Composition of `Complex.normSq` with a `PolySmoothBound` complex family satisfies
`PolySmoothBound`. -/
theorem polySmoothBound_normSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℤ → E → ℂ} (hz : PolySmoothBound z) :
    PolySmoothBound (fun n x ↦ Complex.normSq (z n x)) := by
  have hre := polySmoothBound_left_clm Complex.reCLM hz
  have him := polySmoothBound_left_clm Complex.imCLM hz
  simpa only [Complex.normSq_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply] using
    polySmoothBound_add (polySmoothBound_smul hre hre) (polySmoothBound_smul him him)

/-- Integrability of `(w - z)⁻¹ * f z` for continuous compactly supported `f : ℂ → ℂ`. -/
theorem integrable_sub_inv_mul_of_closedBall {RZ : ℝ} {f : ℂ → ℂ} (hf : Continuous f)
    (hsupp : ∀ z, z ∉ closedBall (0 : ℂ) RZ → f z = 0) (w : ℂ) :
    Integrable (fun z : ℂ ↦ (w - z)⁻¹ * f z) := by
  have hloc : IntegrableOn (fun z : ℂ ↦ (w - z)⁻¹) (closedBall (0 : ℂ) RZ) volume :=
    (Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall (0 : ℂ) RZ)
  have hind : Integrable ((closedBall (0 : ℂ) RZ).indicator (fun z : ℂ ↦ (w - z)⁻¹)) volume :=
    hloc.integrable_indicator measurableSet_closedBall
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) RZ).exists_bound_of_continuousOn hf.continuousOn
  have hbd : ∀ z : ℂ, ‖f z‖ ≤ max C 0 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) RZ
    · exact (hC z hz).trans (le_max_left C 0)
    · rw [hsupp z hz, norm_zero]
      exact le_max_right C 0
  have hint := hind.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hbd)
  refine hint.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ closedBall (0 : ℂ) RZ
  · rw [Set.indicator_of_mem hz, mul_comm]
  · rw [hsupp z hz, zero_mul, mul_zero]

end MalgrangeDivision
