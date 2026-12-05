/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.MultipleZeta.UnifiedDoubleZeta
public import PaperLib.NumberTheory.MordellTornheim.FiniteOmega
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Special Values of Komori's Unified Double Zeta Function

Evaluates Komori's entire unified double zeta function $\zeta_{\mathcal{U}}(s_1, s_2)$ at
non-positive first argument $s_1 = -a$ ($a \in \mathbb{N}$) unconditionally under standard Lean
axioms, establishing the meromorphic Euler--Zagier specialization, the global entire formula in
terms of `MultipleZeta.unifiedH₀`, integer specializations in $\mathcal{Z}[\pi i]$ and its
quotients, and the matching finite multiple zeta evaluation in the Kaneko--Zagier ring.

## Main definitions

* `PaperLib.MultipleZeta.komoriMixedZetaRat`: rational mixed zeta coefficients
  $c(a, b) \in \mathbb{Q}$.
* `PaperLib.MultipleZeta.unifiedDoubleZetaNegNatMzvPiI`: integer specialization
  $\zeta_{\mathcal{U}}(-a, b)$ viewed as an element of `MultipleZeta.mzvPiISubalgebra`.

## Main results

* `PaperLib.MultipleZeta.eulerZagierDoubleZeta_neg_nat_left`: meromorphic formula for
  $\zeta_2(-a, s_2)$ away from `MultipleZeta.eulerZagierSingularSet`.
* `PaperLib.MultipleZeta.unifiedDoubleZeta_neg_nat_eq_sum_unifiedH₀`: global entire formula for
  $\zeta_{\mathcal{U}}(-a, s_2)$ on all of $\mathbb{C}$.
* `PaperLib.MultipleZeta.im_div_pi_unifiedDoubleZeta_neg_nat`,
  `PaperLib.MultipleZeta.mkUnifiedMZV_unifiedDoubleZeta_neg_nat`,
  `PaperLib.MultipleZeta.unifiedMZVQuotAlgEquiv_unifiedDoubleZeta_neg_nat`: integer specializations
  $\zeta_{\mathcal{U}}(-a, b)$ in $\mathcal{Z}[\pi i]$ and its quotients.
* `PaperLib.MultipleZeta.finiteMultipleZetaInt_neg_nat`: finite multiple zeta evaluation
  $\zeta_{\mathcal{A}}(-a, b) = c(a, b)$ in `MultipleZeta.KanekoZagierRing`.

## References

* Y. Komori, *Finite multiple zeta values, symmetric multiple zeta values and unified multiple
  zeta functions*, Tohoku Math. J. (2) **73** (2021), 221--255.

## Tags

multiple zeta values, unified double zeta function, finite multiple zeta values, Bernoulli numbers
-/

public section

open MultipleZeta

namespace PaperLib.MultipleZeta

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Rational Mixed Zeta Coefficients -/

section KomoriMixedZetaRat

private def faulhaberRat (a j : ℕ) : ℚ :=
  ((a + 1).choose j : ℚ) * bernoulli j / (a + 1 : ℚ)

private lemma faulhaberRat_eq (a j : ℕ) :
    (((a + 1).choose j : ℚ) * bernoulli j / (a + 1 : ℚ)) = faulhaberRat a j := rfl

/-- Rational coefficient $c(a, b) \in \mathbb{Q}$ appearing in the evaluation of
$\zeta_{\mathcal{U}}(-a, b)$ and $\zeta_{\mathcal{A}}(-a, b)$ for $a, b \in \mathbb{N}$. -/
@[expose] def komoriMixedZetaRat (a b : ℕ) : ℚ :=
  (if a = 0 ∧ b = 0 then 1 else 0) -
    ∑ j ∈ Finset.range (a + 1),
      if a + 1 - j = b then (((a + 1).choose j : ℚ) * bernoulli j / (a + 1 : ℚ)) else 0

/-- Definitional unfolding of `PaperLib.MultipleZeta.komoriMixedZetaRat`. -/
theorem komoriMixedZetaRat_def (a b : ℕ) :
    komoriMixedZetaRat a b =
      (if a = 0 ∧ b = 0 then 1 else 0) -
        ∑ j ∈ Finset.range (a + 1),
          if a + 1 - j = b then (((a + 1).choose j : ℚ) * bernoulli j / (a + 1 : ℚ)) else 0 :=
  rfl

/-- Evaluation of `PaperLib.MultipleZeta.komoriMixedZetaRat a 0`: equals `1` if $a = 0$ and `0`
otherwise. -/
theorem komoriMixedZetaRat_zero_right (a : ℕ) :
    komoriMixedZetaRat a 0 = if a = 0 then 1 else 0 := by
  rw [komoriMixedZetaRat_def, Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr
    fun h ↦ absurd h (by have := Finset.mem_range.mp hj; omega), sub_zero]; simp

private lemma sum_Icc_pow_rat (a m₂ : ℕ) (hm₂ : 1 ≤ m₂) :
    (∑ m₁ ∈ Finset.Icc 1 (m₂ - 1), (m₁ : ℚ) ^ a) =
      (∑ j ∈ Finset.range (a + 1), faulhaberRat a j * (m₂ : ℚ) ^ (a + 1 - j)) -
        (if a = 0 then (1 : ℚ) else 0) := by
  have hrange : Finset.range m₂ = insert 0 (Finset.Icc 1 (m₂ - 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (∑ m₁ ∈ Finset.range m₂, (m₁ : ℚ) ^ a) =
      (0 : ℚ) ^ a + ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1), (m₁ : ℚ) ^ a := by
    rw [hrange, Finset.sum_insert (by simp)]; simp only [Nat.cast_zero]
  have hzero : (0 : ℚ) ^ a = if a = 0 then 1 else 0 := by
    rcases eq_or_ne a 0 with rfl | ha <;> simp [*]
  rw [sum_range_pow m₂ a] at h0
  have hsum : (∑ i ∈ Finset.range (a + 1),
      bernoulli i * ((a + 1).choose i : ℚ) * (m₂ : ℚ) ^ (a + 1 - i) / (a + 1 : ℚ)) =
      ∑ j ∈ Finset.range (a + 1), faulhaberRat a j * (m₂ : ℚ) ^ (a + 1 - j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [faulhaberRat]; ring
  linarith

end KomoriMixedZetaRat

/-! ### Euler--Zagier Specialization at Non-Positive First Argument -/

section EulerZagierNegNatLeft

private def strictAntiFinTwoSigmaEquiv :
    {u : Fin 2 → ℕ // StrictAnti u} ≃ Σ n : ℕ, Fin n where
  toFun u := ⟨u.1 0, ⟨u.1 1, u.2 Fin.zero_lt_one⟩⟩
  invFun p := ⟨![p.1, p.2.1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p.2.2]⟩
  left_inv u := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  right_inv p := by rcases p with ⟨n, ⟨m, h⟩⟩; rfl

private lemma summable_cpow_neg_val {w : ℂ} (hw : 1 < w.re) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (-w)) :=
  ((summable_nat_add_iff 1).mpr ((Complex.summable_one_div_nat_cpow (p := w)).mpr hw)).congr
    fun n ↦ by rw [one_div, cpow_neg]

private lemma riemannZeta_eq_tsum_cpow_neg_val {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) :=
  (zeta_eq_tsum_one_div_nat_add_one_cpow hw).trans
    (tsum_congr fun n ↦ by rw [Nat.cast_add, Nat.cast_one, one_div, cpow_neg])

private lemma sum_range_add_one_pow_complex (a n : ℕ) :
    (∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℂ) ^ a) =
      (∑ j ∈ Finset.range (a + 1),
        (faulhaberRat a j : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (a + 1 - j)) -
        (if a = 0 then (1 : ℂ) else 0) := by
  have hbij : (∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℚ) ^ a) =
      ∑ m₁ ∈ Finset.Icc 1 n, (m₁ : ℚ) ^ a :=
    Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m₁ hm₁ ↦ ⟨m₁ - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm₁; omega),
        by rw [Finset.mem_Icc] at hm₁; omega⟩) (fun _ _ ↦ rfl)
  have hq := sum_Icc_pow_rat a (n + 1) (Nat.succ_pos n)
  rw [Nat.add_sub_cancel, ← hbij] at hq
  simpa only [Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero] using congr_arg (Rat.cast : ℚ → ℂ) hq

private lemma summable_strictAntiSigma_neg_nat (a : ℕ) {w : ℂ} (hw : (a : ℝ) + 2 < w.re) :
    Summable (fun p : Σ n : ℕ, Fin n ↦
      ((p.2.1 + 1 : ℕ) : ℂ) ^ a * ((p.1 + 1 : ℕ) : ℂ) ^ (-w)) := by
  let F : (Σ n : ℕ, Fin n) → ℂ :=
    fun p ↦ ((p.2.1 + 1 : ℕ) : ℂ) ^ a * ((p.1 + 1 : ℕ) : ℂ) ^ (-w)
  have hmaj : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(w.re - ((a : ℝ) + 1)))) := by
    have hs := (Real.summable_nat_rpow_inv (p := w.re - ((a : ℝ) + 1))).mpr (by linarith)
    rw [← summable_nat_add_iff 1] at hs
    exact hs.congr fun n ↦ by rw [← Real.rpow_neg (by positivity)]
  have houter : Summable (fun n : ℕ ↦ ∑' m : Fin n, ‖F ⟨n, m⟩‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hmaj
    rw [tsum_fintype]
    have hterm : ∀ m : Fin n,
        ‖F ⟨n, m⟩‖ ≤ ((n + 1 : ℕ) : ℝ) ^ a * ((n + 1 : ℕ) : ℝ) ^ (-w.re) := fun m ↦ by
      dsimp only [F]
      rw [norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m.1 + 1 ≤ n + 1)) a)
        (Real.rpow_nonneg (by positivity) _)
    have h1 : (∑ m : Fin n, ‖F ⟨n, m⟩‖) ≤
        ∑ _m : Fin n, (((n + 1 : ℕ) : ℝ) ^ a * ((n + 1 : ℕ) : ℝ) ^ (-w.re)) :=
      Finset.sum_le_sum fun m _ ↦ hterm m
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hsum_le : (∑ m : Fin n, ‖F ⟨n, m⟩‖) ≤
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ a * ((n + 1 : ℕ) : ℝ) ^ (-w.re)) :=
      h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (by positivity))
    refine hsum_le.trans_eq ?_
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    nth_rw 1 [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) a, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1; ring
  exact ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, houter⟩).of_norm

private lemma eulerZagierDoubleZeta_neg_nat_left_of_re_gt (a : ℕ) {w : ℂ}
    (hw : (a : ℝ) + 7 / 2 < w.re) :
    eulerZagierDoubleZeta (-(a : ℂ)) w =
      (∑ j ∈ Finset.range (a + 1),
        (faulhaberRat a j : ℂ) * riemannZeta (w - ((a + 1 - j : ℕ) : ℂ))) -
        (if a = 0 then riemannZeta w else 0) := by
  have hw1 : 1 < w.re := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have haw2 : 2 < (-(a : ℂ) + w).re := by simp only [add_re, neg_re, natCast_re]; linarith
  rw [eulerZagierDoubleZeta_eq_tsum hw1 haw2]
  let F : (Σ n : ℕ, Fin n) → ℂ :=
    fun p ↦ ((p.2.1 + 1 : ℕ) : ℂ) ^ a * ((p.1 + 1 : ℕ) : ℂ) ^ (-w)
  have hF_equiv : (∑' u : {u : Fin 2 → ℕ // StrictAnti u},
      ((u.1 1 + 1 : ℂ) ^ (-(-(a : ℂ)))) * ((u.1 0 + 1 : ℂ) ^ (-w))) =
      ∑' p : Σ n : ℕ, Fin n, F p := by
    rw [← strictAntiFinTwoSigmaEquiv.tsum_eq]
    refine tsum_congr fun u ↦ ?_
    simp only [strictAntiFinTwoSigmaEquiv, Equiv.coe_fn_mk, neg_neg, cpow_natCast,
      F]; push_cast; rfl
  rw [hF_equiv, (summable_strictAntiSigma_neg_nat a (by linarith)).tsum_sigma'
    (fun _ ↦ (hasSum_fintype _).summable)]
  have hinner : ∀ n : ℕ, (∑' m : Fin n, F ⟨n, m⟩) =
      (∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℂ) ^ a) * ((n + 1 : ℕ) : ℂ) ^ (-w) := fun n ↦ by
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) ^ a * ((n + 1 : ℕ) : ℂ) ^ (-w)) n, ← Finset.sum_mul]
  rw [tsum_congr fun n ↦ (hinner n).trans (by rw [sum_range_add_one_pow_complex])]
  let g : ℕ → ℕ → ℂ :=
    fun j n ↦ (faulhaberRat a j : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(w - ((a + 1 - j : ℕ) : ℂ)))
  let g₀ : ℕ → ℂ := fun n ↦ (if a = 0 then (1 : ℂ) else 0) * ((n + 1 : ℕ) : ℂ) ^ (-w)
  have hj_re : ∀ j ∈ Finset.range (a + 1), 1 < (w - ((a + 1 - j : ℕ) : ℂ)).re := fun j hj ↦ by
    rw [Finset.mem_range] at hj; simp only [sub_re, natCast_re]
    have hle : ((a + 1 - j : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hle; linarith
  have hg_sum : ∀ j ∈ Finset.range (a + 1), Summable (g j) :=
    fun j hj ↦ (summable_cpow_neg_val (hj_re j hj)).mul_left (faulhaberRat a j : ℂ)
  have hg₀_sum : Summable g₀ := (summable_cpow_neg_val hw1).mul_left (if a = 0 then (1 : ℂ) else 0)
  have hterm_eq : (fun n : ℕ ↦ ((∑ j ∈ Finset.range (a + 1),
      (faulhaberRat a j : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (a + 1 - j)) -
        (if a = 0 then (1 : ℂ) else 0)) * ((n + 1 : ℕ) : ℂ) ^ (-w)) =
      fun n : ℕ ↦ (∑ j ∈ Finset.range (a + 1), g j n) - g₀ n := by
    ext n; rw [sub_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    dsimp only [g]
    rw [mul_assoc, ← cpow_natCast ((n + 1 : ℕ) : ℂ) (a + 1 - j), ← cpow_add _ _ hn_ne]
    congr 2; ring
  have hsum_has := hasSum_sum fun j hj ↦ (hg_sum j hj).hasSum
  rw [hterm_eq, hsum_has.summable.tsum_sub hg₀_sum, hsum_has.tsum_eq]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [g]; rw [tsum_mul_left, riemannZeta_eq_tsum_cpow_neg_val (hj_re j hj)]
  · dsimp only [g₀]; rw [tsum_mul_left, ← riemannZeta_eq_tsum_cpow_neg_val hw1]; split_ifs <;> simp

private lemma notMem_ezSingular_neg_nat_of_re_gt (a : ℕ) {w : ℂ} (hw : (a : ℝ) + 2 < w.re) :
    (-(a : ℂ), w) ∉ eulerZagierSingularSet := by
  rw [mem_eulerZagierSingularSet_iff]; push Not
  refine ⟨fun h ↦ ?_, fun l hl ↦ ?_⟩
  · have hre := congrArg Complex.re h
    rw [one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hre := congrArg Complex.re hl; simp only [add_re, neg_re, natCast_re, sub_re] at hre
  have h2re : ((2 : ℂ)).re = 2 := rfl; linarith [Nat.cast_nonneg (α := ℝ) l]

private lemma countable_ezSingular_slice_left (a : ℕ) :
    ({w : ℂ | (-(a : ℂ), w) ∈ eulerZagierSingularSet}).Countable := by
  have heq : {w : ℂ | (-(a : ℂ), w) ∈ eulerZagierSingularSet} =
      ({1} : Set ℂ) ∪ ⋃ l : ℕ, {2 - (l : ℂ) + (a : ℂ)} := by
    ext w; simp only [mem_ofPred_eq, mem_eulerZagierSingularSet_iff, mem_union,
      mem_singleton_iff, mem_iUnion]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨l, hl⟩ ↦ Or.inr ⟨l, by linear_combination hl⟩,
      fun h ↦ h.elim Or.inl fun ⟨l, hl⟩ ↦ Or.inr ⟨l, by linear_combination hl⟩⟩
  exact heq ▸ (Set.countable_singleton 1).union
    (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)

private lemma neg_nat_notMem_ezSingular_ne (a : ℕ) {w : ℂ}
    (hw : (-(a : ℂ), w) ∉ eulerZagierSingularSet) :
    w ≠ 1 ∧ ∀ j ∈ Finset.range (a + 1), w - ((a + 1 - j : ℕ) : ℂ) ≠ 1 := by
  rw [mem_eulerZagierSingularSet_iff] at hw; push Not at hw
  refine ⟨hw.1, fun j hj h ↦ ?_⟩
  rw [Finset.mem_range] at hj; apply hw.2 j; dsimp only
  have hsub1 : ((a + 1 - j : ℕ) : ℂ) = (a : ℂ) + 1 - (j : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  linear_combination h + hsub1

/-- Specialization of `MultipleZeta.eulerZagierDoubleZeta` at $s_1 = -a$ ($a \in \mathbb{N}$)
away from `MultipleZeta.eulerZagierSingularSet`. -/
theorem eulerZagierDoubleZeta_neg_nat_left (a : ℕ) {s₂ : ℂ}
    (hs₂ : (-(a : ℂ), s₂) ∉ eulerZagierSingularSet) :
    eulerZagierDoubleZeta (-(a : ℂ)) s₂ =
      (∑ j ∈ Finset.range (a + 1),
        ((((a + 1).choose j : ℚ) * bernoulli j / (a + 1 : ℚ) : ℚ) : ℂ) *
          riemannZeta (s₂ - ((a + 1 - j : ℕ) : ℂ))) -
        (if a = 0 then riemannZeta s₂ else 0) := by
  change _ = (∑ j ∈ Finset.range (a + 1),
    (faulhaberRat a j : ℂ) * riemannZeta (s₂ - ((a + 1 - j : ℕ) : ℂ))) -
      (if a = 0 then riemannZeta s₂ else 0)
  let U : Set ℂ := {w : ℂ | (-(a : ℂ), w) ∉ eulerZagierSingularSet}
  have hU_open : IsOpen U :=
    (show U = (fun w : ℂ ↦ (-(a : ℂ), w)) ⁻¹' eulerZagierSingularSetᶜ from rfl) ▸
      isOpen_compl_eulerZagierSingularSet.preimage (by fun_prop)
  have hU_pre : IsPreconnected U :=
    ((countable_ezSingular_slice_left a).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  let f : ℂ → ℂ := fun w ↦ eulerZagierDoubleZeta (-(a : ℂ)) w
  let g : ℂ → ℂ := fun w ↦
    (∑ j ∈ Finset.range (a + 1),
      (faulhaberRat a j : ℂ) * riemannZeta (w - ((a + 1 - j : ℕ) : ℂ))) -
      (if a = 0 then riemannZeta w else 0)
  have hf_diff : DifferentiableOn ℂ f U :=
    differentiableOn_eulerZagierDoubleZeta.comp
      ((differentiable_const _).prodMk differentiable_id).differentiableOn fun _ hw ↦ hw
  have hg_diff : DifferentiableOn ℂ g U := fun w hw ↦ by
    obtain ⟨hw1, hwj⟩ := neg_nat_notMem_ezSingular_ne a hw
    exact ((DifferentiableAt.fun_sum fun j hj ↦ ((differentiableAt_riemannZeta (hwj j hj)).comp w
      (differentiableAt_id.sub (differentiableAt_const _))).const_mul _).sub (by
        by_cases ha : a = 0 <;>
          simp [ha, differentiableAt_riemannZeta hw1,
            differentiableAt_const])).differentiableWithinAt
  let z₀ : ℂ := ((a : ℂ) + 4)
  have hz₀_re : z₀.re = (a : ℝ) + 4 := by simp [z₀]
  have hev : f =ᶠ[𝓝 z₀] g := by
    filter_upwards [Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre_abs : |w.re - z₀.re| < 1 / 4 := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - z₀)).trans_lt hw
    exact eulerZagierDoubleZeta_neg_nat_left_of_re_gt a (by linarith [hz₀_re,
      (abs_lt.mp hre_abs).1])
  exact (hf_diff.analyticOnNhd_of_finiteDimensional
    hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hg_diff.analyticOnNhd_of_finiteDimensional hU_open) hU_pre
    (notMem_ezSingular_neg_nat_of_re_gt a (by linarith [hz₀_re])) hev hs₂

end EulerZagierNegNatLeft

/-! ### Global Entire Identity for $\zeta_{\mathcal{U}}(-a, s_2)$ -/

section UnifiedDoubleZetaNegNat

/-- Value of `MultipleZeta.unifiedH₀` at a negated natural number $-n$ ($n \in \mathbb{N}$):
equals `-1` for $n = 0$ and `0` for $n \ge 1$. -/
theorem unifiedH₀_neg_nat (n : ℕ) :
    unifiedH₀ (-(n : ℂ)) = if n = 0 then -1 else 0 := by
  have hne : -(n : ℂ) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [neg_re, natCast_re, one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [unifiedH₀_of_ne hne, unifiedExp_neg_natCast]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, neg_zero, pow_zero, ↓reduceIte, riemannZeta_zero]; norm_num
  · rw [ite_eq_right hn0]
    rcases Nat.even_or_odd n with hev | hodd
    · rw [riemannZeta_neg_nat_eq_bernoulli,
        bernoulli_eq_zero_of_odd hev.add_one (by omega : 1 < n + 1)]; simp
    · rw [hodd.neg_one_pow]; ring

/-- Value of `MultipleZeta.unifiedH₀` at an integer $m \ge 2$: equals $2\zeta(m)$ when $m$ is
even and `0` when $m$ is odd. -/
theorem unifiedH₀_nat_ge_two {m : ℕ} (hm : 2 ≤ m) :
    unifiedH₀ (m : ℂ) = if Even m then 2 * riemannZeta (m : ℂ) else 0 := by
  have hne : (m : ℂ) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [natCast_re, one_re, Nat.cast_eq_one] at hre; omega
  rw [unifiedH₀_of_ne hne, unifiedExp_natCast]
  rcases Nat.even_or_odd m with hev | hodd
  · rw [ite_eq_left hev, hev.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hodd.neg_one_pow]; ring

private lemma unifiedExp_sub_nat_eq_neg_of_even (w : ℂ) {a j : ℕ} (hja : j ≤ a) (hj : Even j) :
    unifiedExp (w - ((a + 1 - j : ℕ) : ℂ)) = -unifiedExp (w - (a : ℂ)) := by
  rw [unifiedExp_sub_natCast, unifiedExp_sub_natCast]
  rcases hj with ⟨k, rfl⟩
  have hpow : (-1 : ℂ) ^ (a + 1 - (k + k)) = -(-1 : ℂ) ^ a := by
    have hprod : (-1 : ℂ) ^ (a + 1 - (k + k)) * (-1 : ℂ) ^ a =
        (-(-1 : ℂ) ^ a) * (-1 : ℂ) ^ a := by
      rw [← pow_add, show a + 1 - (k + k) + a = 2 * (a - k) + 1 by omega,
        Odd.neg_one_pow ⟨a - k, rfl⟩, neg_mul, ← pow_two, ← pow_mul, mul_comm a 2, pow_mul]
      norm_num
    exact mul_right_cancel₀ (pow_ne_zero a (by norm_num)) hprod
  rw [hpow, neg_mul]

private lemma notMem_ezSingular_of_im_ne_zero {s₁ s₂ : ℂ}
    (hsum : s₁.im + s₂.im ≠ 0) (hs₂ : s₂ ≠ 1) : (s₁, s₂) ∉ eulerZagierSingularSet := by
  rw [mem_eulerZagierSingularSet_iff]; push Not
  refine ⟨hs₂, fun l hl ↦ hsum ?_⟩
  have him := congrArg Complex.im hl; simp only [add_im, sub_im, natCast_im] at him
  have h2im : ((2 : ℂ)).im = 0 := rfl; linarith

private lemma unifiedDoubleZeta_neg_nat_of_im_ne_zero (a : ℕ) {w : ℂ} (hw : w.im ≠ 0) :
    unifiedDoubleZeta (-(a : ℂ)) w =
      (∑ j ∈ Finset.range (a + 1),
        (faulhaberRat a j : ℂ) * unifiedH₀ (w - ((a + 1 - j : ℕ) : ℂ))) -
        (if a = 0 then unifiedH₀ w else 0) := by
  -- Step 1: avoid singular hyperplanes and combine the bridge with harmonic stuffle.
  have ha1 : -(a : ℂ) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [neg_re, natCast_re, one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hw1 : w ≠ 1 := fun h ↦ hw (by rw [h, one_im])
  have hsum_im : (-(a : ℂ)).im + w.im ≠ 0 := by simpa using hw
  have hns₁ := notMem_ezSingular_of_im_ne_zero hsum_im hw1
  have hns₂ := notMem_ezSingular_of_im_ne_zero (by simpa [add_comm] using hsum_im) ha1
  have hsum1 : -(a : ℂ) + w ≠ 1 := fun h ↦ hsum_im (by rw [← add_im, h, one_im])
  have hwj1 : ∀ j ∈ Finset.range (a + 1), w - ((a + 1 - j : ℕ) : ℂ) ≠ 1 :=
    (neg_nat_notMem_ezSingular_ne a hns₁).2
  have hbridge := unifiedDoubleZeta_eq_eulerZagierDoubleZeta ha1 hns₁ hns₂
  have hstuffle := eulerZagierDoubleZeta_stuffle hns₁ hns₂ hsum1
  rw [show Complex.exp ((Real.pi : ℂ) * Complex.I * (-(a : ℂ) + w)) = unifiedExp (w - (a : ℂ)) by
    rw [← unifiedExp_apply]; congr 1; ring, ← unifiedExp_apply w] at hbridge
  have hst_swap : eulerZagierDoubleZeta w (-(a : ℂ)) =
      riemannZeta w * riemannZeta (-(a : ℂ)) - riemannZeta (w - (a : ℂ)) -
        eulerZagierDoubleZeta (-(a : ℂ)) w := by
    rw [show -(a : ℂ) + w = w - (a : ℂ) by ring] at hstuffle; linear_combination hstuffle
  have hstep1 : unifiedDoubleZeta (-(a : ℂ)) w =
      (1 - unifiedExp (w - (a : ℂ))) * eulerZagierDoubleZeta (-(a : ℂ)) w +
        unifiedExp w * (if a = 0 then (-1 : ℂ) else 0) * riemannZeta w -
        unifiedExp (w - (a : ℂ)) * riemannZeta (w - (a : ℂ)) := by
    rw [← show (1 + unifiedExp (-(a : ℂ))) * riemannZeta (-(a : ℂ)) =
      if a = 0 then -1 else 0 by rw [← unifiedH₀_of_ne ha1, unifiedH₀_neg_nat],
      hbridge, hst_swap, sub_eq_add_neg w (a : ℂ), unifiedExp_add]; ring
  -- Step 2: substitute the Euler--Zagier specialization and match j ≠ 1 terms to unifiedH₀.
  rw [hstep1, eulerZagierDoubleZeta_neg_nat_left a hns₁]; simp_rw [faulhaberRat_eq]
  have hj_ne_one : ∀ j ∈ Finset.range (a + 1), j ≠ 1 →
      (1 - unifiedExp (w - (a : ℂ))) *
        ((faulhaberRat a j : ℂ) * riemannZeta (w - ((a + 1 - j : ℕ) : ℂ))) =
        (faulhaberRat a j : ℂ) * unifiedH₀ (w - ((a + 1 - j : ℕ) : ℂ)) := fun j hj _ ↦ by
    rw [Finset.mem_range] at hj
    rcases Nat.even_or_odd j with hev | hodd
    · rw [unifiedH₀_of_ne (hwj1 j (Finset.mem_range.mpr hj)),
        unifiedExp_sub_nat_eq_neg_of_even w (by omega) hev]; ring
    · have hj_gt : 1 < j := by rcases hodd with ⟨k, rfl⟩; omega
      simp [faulhaberRat, bernoulli_eq_zero_of_odd hodd hj_gt]
  -- Step 3: absorb the residual ζ(w - a) term (a = 0 vs a ≥ 1, j = 1).
  rcases eq_or_ne a 0 with rfl | ha0
  · have hsum_eq : (∑ j ∈ Finset.range (0 + 1),
        (1 - unifiedExp (w - ((0 : ℕ) : ℂ))) *
          ((faulhaberRat 0 j : ℂ) * riemannZeta (w - ((0 + 1 - j : ℕ) : ℂ)))) =
        ∑ j ∈ Finset.range (0 + 1),
          (faulhaberRat 0 j : ℂ) * unifiedH₀ (w - ((0 + 1 - j : ℕ) : ℂ)) :=
      Finset.sum_congr rfl fun j hj ↦
        hj_ne_one j hj (fun _ ↦ by rw [Finset.mem_range] at hj; omega)
    rw [mul_sub, Finset.mul_sum, hsum_eq, unifiedH₀_of_ne hw1]
    simp only [↓reduceIte, CharP.cast_eq_zero, sub_zero]; ring
  · simp only [ha0, ↓reduceIte, sub_zero, mul_zero]
    have h1_mem : 1 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
    have hc1 : (faulhaberRat a 1 : ℂ) = -(1 / 2 : ℂ) := by
      have hq : faulhaberRat a 1 = -1 / 2 := by
        rw [faulhaberRat, Nat.choose_one_right, bernoulli_one]; push_cast
        field_simp [(by positivity : (a : ℚ) + 1 ≠ 0)]
      rw [hq]; push_cast; ring
    rw [Finset.mul_sum, ← Finset.add_sum_erase (Finset.range (a + 1)) _ h1_mem]
    conv_rhs => rw [← Finset.add_sum_erase (Finset.range (a + 1)) _ h1_mem]
    have herase := Finset.sum_congr rfl fun j (hj : j ∈ (Finset.range (a + 1)).erase 1) ↦
      hj_ne_one j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have h1_sub : ((a + 1 - 1 : ℕ) : ℂ) = (a : ℂ) := by simp
    have hterm1 : (1 - unifiedExp (w - (a : ℂ))) *
        ((faulhaberRat a 1 : ℂ) * riemannZeta (w - ((a + 1 - 1 : ℕ) : ℂ))) -
        unifiedExp (w - (a : ℂ)) * riemannZeta (w - (a : ℂ)) =
        (faulhaberRat a 1 : ℂ) * unifiedH₀ (w - ((a + 1 - 1 : ℕ) : ℂ)) := by
      rw [h1_sub, unifiedH₀_of_ne (by simpa [h1_sub] using hwj1 1 h1_mem), hc1]; ring
    linear_combination hterm1 + herase

/-- **Global entire formula for $\zeta_{\mathcal{U}}(-a, s_2)$**: for all $a \in \mathbb{N}$ and
all $s_2 \in \mathbb{C}$,
$$\zeta_{\mathcal{U}}(-a, s_2) =
  \sum_{j=0}^a \binom{a + 1}{j} \frac{B_j}{a + 1}\, h_0(s_2 - (a + 1 - j))
  - \delta_{a, 0}\, h_0(s_2).$$ -/
theorem unifiedDoubleZeta_neg_nat_eq_sum_unifiedH₀ (a : ℕ) (s₂ : ℂ) :
    unifiedDoubleZeta (-(a : ℂ)) s₂ =
      (∑ j ∈ Finset.range (a + 1),
        ((((a + 1).choose j : ℚ) * bernoulli j / (a + 1 : ℚ) : ℚ) : ℂ) *
          unifiedH₀ (s₂ - ((a + 1 - j : ℕ) : ℂ))) -
        (if a = 0 then unifiedH₀ s₂ else 0) := by
  change _ = (∑ j ∈ Finset.range (a + 1),
    (faulhaberRat a j : ℂ) * unifiedH₀ (s₂ - ((a + 1 - j : ℕ) : ℂ))) -
      (if a = 0 then unifiedH₀ s₂ else 0)
  let L : ℂ → ℂ := fun w ↦ unifiedDoubleZeta (-(a : ℂ)) w
  let R : ℂ → ℂ := fun w ↦
    (∑ j ∈ Finset.range (a + 1),
      (faulhaberRat a j : ℂ) * unifiedH₀ (w - ((a + 1 - j : ℕ) : ℂ))) -
      (if a = 0 then unifiedH₀ w else 0)
  have hL_diff : Differentiable ℂ L := by
    change Differentiable ℂ ((fun s : ℂ × ℂ ↦ unifiedDoubleZeta s.1 s.2) ∘
      (fun w : ℂ ↦ (-(a : ℂ), w)))
    exact differentiable_unifiedDoubleZeta.comp
      ((differentiable_const (-(a : ℂ))).prodMk differentiable_id)
  have hR_diff : Differentiable ℂ R :=
    (Differentiable.fun_sum fun j _ ↦
      (differentiable_unifiedH₀.comp (differentiable_id.sub (differentiable_const _))).const_mul
        _).sub (by
          by_cases ha : a = 0 <;> simp [ha, differentiable_unifiedH₀, differentiable_const])
  have hev : L =ᶠ[𝓝 Complex.I] R := by
    filter_upwards [Metric.ball_mem_nhds Complex.I (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have him : |w.im - 1| < 1 / 2 := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - Complex.I)).trans_lt hw
    exact unifiedDoubleZeta_neg_nat_of_im_ne_zero a (by linarith [(abs_lt.mp him).1])
  exact (hL_diff.differentiableOn.analyticOnNhd_of_finiteDimensional
    isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hR_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ)
    isPreconnected_univ (mem_univ Complex.I) hev (mem_univ s₂)

end UnifiedDoubleZetaNegNat

/-! ### Integer Evaluations in $\mathcal{Z}[\pi i]$ and Quotient Algebras -/

section UnifiedDoubleZetaIntegerValues

private noncomputable def unifiedH₀IntMzvPiI (k : ℤ) : mzvPiISubalgebra :=
  if k ≤ 0 then if k = 0 then -1 else 0
  else if k = 1 then -piIInMzvPiI
  else if Even k.toNat then (2 : ℚ) • mzvToMzvPiI (harmonicRegList [2 * (k.toNat / 2)])
  else 0

private lemma coe_unifiedH₀IntMzvPiI (k : ℤ) :
    ((unifiedH₀IntMzvPiI k : mzvPiISubalgebra) : ℂ) = unifiedH₀ (k : ℂ) := by
  by_cases h0 : k ≤ 0
  · simp only [unifiedH₀IntMzvPiI, h0, ↓reduceIte]
    let n : ℕ := (-k).toNat
    have hkn : (k : ℂ) = -(n : ℂ) := by rw [(by omega : k = -(n : ℤ))]; push_cast; ring
    rw [hkn, unifiedH₀_neg_nat n]; split_ifs <;> simp_all [show n = 0 ↔ k = 0 by omega]
  · by_cases h1 : k = 1
    · subst h1
      simp only [unifiedH₀IntMzvPiI, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte,
        NegMemClass.coe_neg, coe_piIInMzvPiI, Int.cast_one, unifiedH₀_one]
    · simp only [unifiedH₀IntMzvPiI, h0, ↓reduceIte, h1]
      set m : ℕ := k.toNat
      have hm2 : 2 ≤ m := by omega
      rw [(by rw [(by omega : k = (m : ℤ))]; push_cast; rfl : (k : ℂ) = (m : ℂ)),
        unifiedH₀_nat_ge_two hm2]
      by_cases hev : Even m
      · simp only [hev, ↓reduceIte, SetLike.val_smul, Rat.smul_def, Rat.cast_ofNat,
          mzvToMzvPiI_apply]
        have h2r : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
        rw [coe_harmonicRegList_of_admissible (by simpa using (by omega : 1 ≤ 2 * (m / 2)))
          (by simpa using (by omega : 2 ≤ 2 * (m / 2))), h2r, mzv_singleton_eq_riemannZeta hm2]
      · simp [hev]

private lemma im_div_pi_unifiedH₀IntMzvPiI (k : ℤ) :
    ((unifiedH₀IntMzvPiI k : mzvPiISubalgebra) : ℂ).im / Real.pi = if k = 1 then -1 else 0 := by
  by_cases h0 : k ≤ 0
  · simp only [unifiedH₀IntMzvPiI, h0, ↓reduceIte]
    rw [ite_eq_right (by omega : k ≠ 1)]; split_ifs <;> simp
  · by_cases h1 : k = 1
    · subst h1
      simp only [unifiedH₀IntMzvPiI, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte,
        NegMemClass.coe_neg, coe_piIInMzvPiI, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      rw [neg_div, div_self Real.pi_ne_zero]
    · simp only [unifiedH₀IntMzvPiI, h0, ↓reduceIte, h1]; split_ifs <;> simp

private lemma mkUnifiedMZV_unifiedH₀IntMzvPiI (k : ℤ) :
    mkUnifiedMZV (unifiedH₀IntMzvPiI k) = if k = 0 then -1 else 0 := by
  by_cases h0 : k ≤ 0
  · simp only [unifiedH₀IntMzvPiI, h0, ↓reduceIte]; split_ifs <;> simp
  · rw [ite_eq_right (by omega : k ≠ 0)]
    by_cases h1 : k = 1
    · subst h1
      simp only [unifiedH₀IntMzvPiI, show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte,
        map_neg, mkUnifiedMZV_piI, neg_zero]
    · simp only [unifiedH₀IntMzvPiI, h0, ↓reduceIte, h1]
      set m : ℕ := k.toNat
      by_cases hev : Even m
      · simp only [hev, ↓reduceIte]
        apply unifiedMZVQuotAlgEquiv.injective
        rw [← mkUnifiedMZVₐ_apply, map_smul, map_smul, mkUnifiedMZVₐ_apply,
          unifiedMZVQuotAlgEquiv_mk_mzvToMzvPiI, map_zero,
          mkSymmetricMZV_eq_zero_iff.mpr (riemannZeta_two_mul_mem_piSqIdeal (by omega : 1 ≤ m / 2)),
          smul_zero]
      · simp [hev]

private noncomputable def unifiedDoubleZetaNegNatAux (a b : ℕ) : mzvPiISubalgebra :=
  (∑ j ∈ Finset.range (a + 1),
    faulhaberRat a j • unifiedH₀IntMzvPiI ((b : ℤ) - ((a + 1 - j : ℕ) : ℤ))) -
    (if a = 0 then unifiedH₀IntMzvPiI (b : ℤ) else 0)

private lemma coe_unifiedDoubleZetaNegNatAux (a b : ℕ) :
    ((unifiedDoubleZetaNegNatAux a b : mzvPiISubalgebra) : ℂ) =
      unifiedDoubleZeta (-(a : ℂ)) (b : ℂ) := by
  rw [unifiedDoubleZeta_neg_nat_eq_sum_unifiedH₀]
  change mzvPiISubalgebra.val (unifiedDoubleZetaNegNatAux a b) = _
  rw [unifiedDoubleZetaNegNatAux, map_sub, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, Subalgebra.val_apply, coe_unifiedH₀IntMzvPiI, Rat.smul_def, faulhaberRat]
      push_cast; rfl
  · by_cases ha : a = 0 <;> simp [ha, coe_unifiedH₀IntMzvPiI]

/-- Imaginary part ratio $\mathrm{Im}\,\zeta_{\mathcal{U}}(-a, b) / \pi$ for $a, b \in \mathbb{N}$:
equals $c(a, b - 1)$ when $b \ge 1$ and `0` when $b = 0$. -/
theorem im_div_pi_unifiedDoubleZeta_neg_nat (a b : ℕ) :
    (unifiedDoubleZeta (-(a : ℂ)) (b : ℂ)).im / Real.pi =
      if 1 ≤ b then (komoriMixedZetaRat a (b - 1) : ℝ) else 0 := by
  rw [← coe_unifiedDoubleZetaNegNatAux a b]
  change Complex.imCLM (mzvPiISubalgebra.val (unifiedDoubleZetaNegNatAux a b)) / Real.pi = _
  rw [unifiedDoubleZetaNegNatAux, map_sub, map_sum, map_sub, map_sum, sub_div, Finset.sum_div]
  have him_mul : ∀ (q : ℚ) (z : mzvPiISubalgebra),
      Complex.imCLM ((q : ℂ) * (z : ℂ)) / Real.pi = (q : ℝ) * ((z : ℂ).im / Real.pi) :=
    fun q z ↦ by
      rw [Complex.imCLM_apply, ← Complex.ofReal_ratCast, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_div_assoc]
  have hterm : ∀ j ∈ Finset.range (a + 1),
      Complex.imCLM (mzvPiISubalgebra.val
        (faulhaberRat a j • unifiedH₀IntMzvPiI ((b : ℤ) - ((a + 1 - j : ℕ) : ℤ)))) / Real.pi =
      (faulhaberRat a j : ℝ) *
        (if (b : ℤ) - ((a + 1 - j : ℕ) : ℤ) = 1 then (-1 : ℝ) else 0) := fun j _ ↦ by
    rw [map_smul, Subalgebra.val_apply, Rat.smul_def, him_mul, im_div_pi_unifiedH₀IntMzvPiI]
  rw [Finset.sum_congr rfl hterm]
  have hsum_eq : (∑ j ∈ Finset.range (a + 1), (faulhaberRat a j : ℝ) *
        (if (b : ℤ) - ((a + 1 - j : ℕ) : ℤ) = 1 then (-1 : ℝ) else 0)) =
      -(if 1 ≤ b then ∑ j ∈ Finset.range (a + 1),
        if a + 1 - j = b - 1 then (faulhaberRat a j : ℝ) else 0 else 0) := by
    by_cases hb : 1 ≤ b
    · simp only [hb, ↓reduceIte, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hiff : (b : ℤ) - ((a + 1 - j : ℕ) : ℤ) = 1 ↔ a + 1 - j = b - 1 := by omega
      by_cases heq : a + 1 - j = b - 1
      · rw [hiff.mpr heq]; simp [heq]
      · rw [ite_eq_right (fun h ↦ heq (hiff.mp h)), ite_eq_right heq]; ring
    · obtain rfl : b = 0 := by omega
      simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, neg_zero]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega : ((0 : ℕ) : ℤ) - ((a + 1 - j : ℕ) : ℤ) ≠ 1), mul_zero]
  have htail_eq :
      Complex.imCLM (mzvPiISubalgebra.val
        (if a = 0 then unifiedH₀IntMzvPiI (b : ℤ) else 0)) / Real.pi =
      -(if 1 ≤ b then (if a = 0 ∧ b - 1 = 0 then (1 : ℝ) else 0) else 0) := by
    by_cases ha : a = 0 <;> by_cases hb1 : b = 1
    · subst ha hb1; simp [im_div_pi_unifiedH₀IntMzvPiI]
    · rw [ite_eq_left ha, Subalgebra.val_apply, Complex.imCLM_apply, im_div_pi_unifiedH₀IntMzvPiI,
        ite_eq_right (by omega : (b : ℤ) ≠ 1)]
      by_cases hb : 1 ≤ b
      · simp [hb, show ¬ (a = 0 ∧ b - 1 = 0) by omega]
      · simp [hb]
    all_goals simp [ha]
  rw [hsum_eq, htail_eq]
  by_cases hb : 1 ≤ b
  · simp only [hb, ↓reduceIte, komoriMixedZetaRat_def, faulhaberRat, Rat.cast_sub, Rat.cast_sum,
      apply_ite Rat.cast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_add,
      Rat.cast_one, Rat.cast_zero]
    ring
  · simp [hb]

/-- Membership of $\zeta_{\mathcal{U}}(-a, b)$ ($a, b \in \mathbb{N}$) in the
$\mathbb{Q}$-subalgebra $\mathcal{Z}[\pi i] \subseteq \mathbb{C}$. -/
theorem unifiedDoubleZeta_neg_nat_mem_mzvPiISubalgebra (a b : ℕ) :
    unifiedDoubleZeta (-(a : ℂ)) (b : ℂ) ∈ mzvPiISubalgebra :=
  (coe_unifiedDoubleZetaNegNatAux a b) ▸ (unifiedDoubleZetaNegNatAux a b).property

/-- The element $\zeta_{\mathcal{U}}(-a, b)$ ($a, b \in \mathbb{N}$) viewed inside
`MultipleZeta.mzvPiISubalgebra`. -/
@[expose] noncomputable def unifiedDoubleZetaNegNatMzvPiI (a b : ℕ) : mzvPiISubalgebra :=
  ⟨unifiedDoubleZeta (-(a : ℂ)) (b : ℂ), unifiedDoubleZeta_neg_nat_mem_mzvPiISubalgebra a b⟩

/-- Definitional unfolding of `PaperLib.MultipleZeta.unifiedDoubleZetaNegNatMzvPiI`. -/
theorem unifiedDoubleZetaNegNatMzvPiI_def (a b : ℕ) :
    unifiedDoubleZetaNegNatMzvPiI a b =
      ⟨unifiedDoubleZeta (-(a : ℂ)) (b : ℂ), unifiedDoubleZeta_neg_nat_mem_mzvPiISubalgebra a b⟩ :=
  rfl

/-- Underlying complex value of `PaperLib.MultipleZeta.unifiedDoubleZetaNegNatMzvPiI`. -/
@[simp]
theorem coe_unifiedDoubleZetaNegNatMzvPiI (a b : ℕ) :
    ((unifiedDoubleZetaNegNatMzvPiI a b : mzvPiISubalgebra) : ℂ) =
      unifiedDoubleZeta (-(a : ℂ)) (b : ℂ) := rfl

private lemma unifiedDoubleZetaNegNatMzvPiI_eq_aux (a b : ℕ) :
    unifiedDoubleZetaNegNatMzvPiI a b = unifiedDoubleZetaNegNatAux a b :=
  Subtype.ext (coe_unifiedDoubleZetaNegNatAux a b).symm

/-- Quotient evaluation of $\zeta_{\mathcal{U}}(-a, b)$ in $\mathcal{Z}[\pi i] / (\pi i)$: equals
`algebraMap ℚ UnifiedMZVQuot (komoriMixedZetaRat a b)`. -/
theorem mkUnifiedMZV_unifiedDoubleZeta_neg_nat (a b : ℕ) :
    mkUnifiedMZV (unifiedDoubleZetaNegNatMzvPiI a b) =
      algebraMap ℚ UnifiedMZVQuot (komoriMixedZetaRat a b) := by
  rw [unifiedDoubleZetaNegNatMzvPiI_eq_aux, unifiedDoubleZetaNegNatAux, ← mkUnifiedMZVₐ_apply,
    map_sub, map_sum]
  have hsum : (∑ j ∈ Finset.range (a + 1),
      mkUnifiedMZVₐ (faulhaberRat a j • unifiedH₀IntMzvPiI ((b : ℤ) - ((a + 1 - j : ℕ) : ℤ)))) =
      -(∑ j ∈ Finset.range (a + 1),
        if a + 1 - j = b then algebraMap ℚ UnifiedMZVQuot (faulhaberRat a j) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [map_smul, mkUnifiedMZVₐ_apply, mkUnifiedMZV_unifiedH₀IntMzvPiI]
    have hiff : (b : ℤ) - ((a + 1 - j : ℕ) : ℤ) = 0 ↔ a + 1 - j = b := by omega
    by_cases heq : a + 1 - j = b <;> simp [hiff, heq, Algebra.algebraMap_eq_smul_one]
  have htail : mkUnifiedMZVₐ (if a = 0 then unifiedH₀IntMzvPiI (b : ℤ) else 0) =
      -(if a = 0 ∧ b = 0 then (1 : UnifiedMZVQuot) else 0) := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha hb; simp [mkUnifiedMZVₐ_apply, mkUnifiedMZV_unifiedH₀IntMzvPiI]
    · simp [ha, hb, mkUnifiedMZVₐ_apply, mkUnifiedMZV_unifiedH₀IntMzvPiI]
    all_goals simp [ha]
  rw [hsum, htail, komoriMixedZetaRat_def]; simp_rw [faulhaberRat_eq]
  rw [map_sub, map_sum]; simp only [apply_ite (algebraMap ℚ UnifiedMZVQuot), map_one, map_zero]
  ring

/-- Image of $\zeta_{\mathcal{U}}(-a, b)$ under the canonical isomorphism
$\mathcal{Z}[\pi i] / (\pi i) \simeq_{\mathbb{Q}} \mathcal{Z} / \pi^2\mathcal{Z}$. -/
theorem unifiedMZVQuotAlgEquiv_unifiedDoubleZeta_neg_nat (a b : ℕ) :
    unifiedMZVQuotAlgEquiv (mkUnifiedMZV (unifiedDoubleZetaNegNatMzvPiI a b)) =
      algebraMap ℚ SymmetricMZVQuot (komoriMixedZetaRat a b) := by
  rw [mkUnifiedMZV_unifiedDoubleZeta_neg_nat, AlgEquiv.commutes]

end UnifiedDoubleZetaIntegerValues

/-! ### Finite Multiple Zeta Evaluation $\zeta_{\mathcal{A}}(-a, b)$ -/

section FiniteMultipleZetaNegNat

private def faulhaberProdVal (a : ℕ) : ℕ := ∏ j ∈ Finset.range (a + 1), (bernoulli j).den

private def faulhaberDenVal (a : ℕ) : ℕ := (a + 1) * faulhaberProdVal a

private def faulhaberCoeffVal (a j : ℕ) : ℤ :=
  (bernoulli j).num * ((faulhaberProdVal a / (bernoulli j).den : ℕ) : ℤ) * ((a + 1).choose j : ℤ)

private lemma faulhaberDenVal_pos (a : ℕ) : 0 < faulhaberDenVal a :=
  Nat.mul_pos (Nat.succ_pos a) (Finset.prod_pos fun j _ ↦ (bernoulli j).den_pos)

private lemma faulhaberCoeffVal_cast_rat (a j : ℕ) (hj : j ∈ Finset.range (a + 1)) :
    (faulhaberCoeffVal a j : ℚ) = (faulhaberDenVal a : ℚ) * faulhaberRat a j := by
  have hdiv : ((faulhaberProdVal a / (bernoulli j).den : ℕ) : ℚ) =
      (faulhaberProdVal a : ℚ) / ((bernoulli j).den : ℚ) :=
    Nat.cast_div (Finset.dvd_prod_of_mem _ hj) (Nat.cast_ne_zero.mpr (bernoulli j).den_nz)
  have hnum : ((bernoulli j).num : ℚ) = bernoulli j * ((bernoulli j).den : ℚ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (bernoulli j).den_nz)).mp (Rat.num_div_den (bernoulli j))
  rw [faulhaberCoeffVal, faulhaberDenVal, faulhaberRat]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hdiv, hnum]
  have ha1 : (a : ℚ) + 1 ≠ 0 := by positivity
  field_simp [ha1]

private lemma faulhaber_Icc_int_eq_val (a m₂ : ℕ) (hm₂ : 1 ≤ m₂) :
    (faulhaberDenVal a : ℤ) * ∑ m₁ ∈ Finset.Icc 1 (m₂ - 1), (m₁ : ℤ) ^ a =
      (∑ j ∈ Finset.range (a + 1), faulhaberCoeffVal a j * (m₂ : ℤ) ^ (a + 1 - j)) -
        if a = 0 then (faulhaberDenVal a : ℤ) else 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    apply_ite Int.cast, Int.cast_zero]
  rw [sum_Icc_pow_rat a m₂ hm₂, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [faulhaberCoeffVal_cast_rat a j hj]; ring
  · split_ifs <;> simp

private lemma sum_Icc_zmod_zpow_eq_ite {p : ℕ} [hp : Fact p.Prime] {d : ℤ}
    (hd_lo : -(p - 1 : ℤ) < d) (hd_hi : d < (p - 1 : ℤ)) :
    ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d = if d = 0 then -1 else 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [zpow_zero, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      mul_one, ↓reduceIte]
    rw [Nat.cast_sub hp.out.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · rw [ite_eq_right hd0]
    refine sum_Icc_zmod_zpow_eq_zero fun hdvd ↦ hd0 ?_
    have hle : (p - 1 : ℤ).natAbs ≤ d.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natAbs_dvd_natAbs.mpr hdvd)
    omega

/-- **Komori's mixed-sign depth-two FMZV evaluation**: for all $a, b \in \mathbb{N}$,
$\zeta_{\mathcal{A}}(-a, b) = c(a, b)$ in the Kaneko--Zagier ring. -/
theorem finiteMultipleZetaInt_neg_nat (a b : ℕ) :
    finiteMultipleZetaInt [-(a : ℤ), (b : ℤ)] =
      algebraMap ℚ KanekoZagierRing (komoriMixedZetaRat a b) := by
  -- Step 1: write komoriMixedZetaRat a b = numZ / faulhaberDenVal a and reduce to large primes.
  let numZ : ℤ :=
    (if a = 0 ∧ b = 0 then (faulhaberDenVal a : ℤ) else 0) -
      ∑ j ∈ Finset.range (a + 1), if a + 1 - j = b then faulhaberCoeffVal a j else 0
  have hrat : komoriMixedZetaRat a b = (numZ : ℚ) / (faulhaberDenVal a : ℚ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (faulhaberDenVal_pos a).ne'), mul_comm,
      komoriMixedZetaRat_def]; simp_rw [faulhaberRat_eq]
    rw [mul_sub, Finset.mul_sum]
    simp only [numZ, Int.cast_sub, Int.cast_sum, apply_ite Int.cast, Int.cast_natCast,
      Int.cast_zero]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs <;> simp [faulhaberCoeffVal_cast_rat a j hj]
  rw [hrat, algebraMap_rat_div_kanekoZagierRing numZ (faulhaberDenVal_pos a).ne',
    finiteMultipleZetaInt_def]
  refine mkKanekoZagier_eq_of_forall_gt (max (a + b + 3) (faulhaberDenVal a + 1)) fun p hp ↦ ?_
  have hp_ab : a + b + 3 < p.1 := lt_of_le_of_lt (le_max_left _ _) hp
  have hp_den : faulhaberDenVal a + 1 < p.1 := lt_of_le_of_lt (le_max_right _ _) hp
  let : Fact p.1.Prime := ⟨p.2⟩
  have hD_ne : (faulhaberDenVal a : ZMod p.1) ≠ 0 := fun h0 ↦
    absurd (Nat.le_of_dvd (faulhaberDenVal_pos a)
      ((ZMod.natCast_eq_zero_iff (faulhaberDenVal a) p.1).mp h0)) (by omega)
  -- Step 2: apply Faulhaber's formula to the inner sum mod p and swap summation order.
  rw [eq_mul_inv_iff_mul_eq₀ hD_ne, mul_comm, truncatedMultipleHarmonicIntSum_pair, Finset.mul_sum]
  have hinner : ∀ m₂ ∈ Finset.Icc 1 (p.1 - 1),
      (faulhaberDenVal a : ZMod p.1) * (∑ m₁ ∈ Finset.Icc 1 (m₂ - 1),
        (m₁ : ZMod p.1) ^ (-(-(a : ℤ))) * (m₂ : ZMod p.1) ^ (-(b : ℤ))) =
      (∑ j ∈ Finset.range (a + 1), (faulhaberCoeffVal a j : ZMod p.1) *
        (m₂ : ZMod p.1) ^ (((a + 1 - j : ℕ) : ℤ) - (b : ℤ))) -
        (if a = 0 then (faulhaberDenVal a : ZMod p.1) else 0) *
          (m₂ : ZMod p.1) ^ (-(b : ℤ)) := fun m₂ hm₂ ↦ by
    rw [Finset.mem_Icc] at hm₂
    have hm₂_ne : (m₂ : ZMod p.1) ≠ 0 := fun h0 ↦
      absurd (Nat.le_of_dvd hm₂.1 ((ZMod.natCast_eq_zero_iff m₂ p.1).mp h0)) (by omega)
    have hz := congr_arg (Int.cast : ℤ → ZMod p.1) (faulhaber_Icc_int_eq_val a m₂ hm₂.1)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_sub,
      apply_ite Int.cast, Int.cast_zero] at hz
    simp only [neg_neg, zpow_natCast, ← Finset.sum_mul, ← mul_assoc]
    rw [hz, sub_mul, Finset.sum_mul]
    exact congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, ← zpow_natCast (m₂ : ZMod p.1) (a + 1 - j), ← zpow_add₀ hm₂_ne]; rfl)
  -- Step 3: evaluate the outer power sums in ZMod p via sum_Icc_zmod_zpow_eq_ite.
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_comm]
  have hfirst : (∑ j ∈ Finset.range (a + 1), ∑ m₂ ∈ Finset.Icc 1 (p.1 - 1),
      (faulhaberCoeffVal a j : ZMod p.1) *
        (m₂ : ZMod p.1) ^ (((a + 1 - j : ℕ) : ℤ) - (b : ℤ))) =
      -(∑ j ∈ Finset.range (a + 1),
        if a + 1 - j = b then (faulhaberCoeffVal a j : ZMod p.1) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← Finset.mul_sum,
      sum_Icc_zmod_zpow_eq_ite (by omega : -(p.1 - 1 : ℤ) < ((a + 1 - j : ℕ) : ℤ) - (b : ℤ))
        (by omega : ((a + 1 - j : ℕ) : ℤ) - (b : ℤ) < (p.1 - 1 : ℤ))]
    have hiff : ((a + 1 - j : ℕ) : ℤ) - (b : ℤ) = 0 ↔ a + 1 - j = b := by omega
    by_cases heq : a + 1 - j = b <;> simp [hiff, heq]
  have hsecond : (∑ m₂ ∈ Finset.Icc 1 (p.1 - 1),
      (if a = 0 then (faulhaberDenVal a : ZMod p.1) else 0) *
        (m₂ : ZMod p.1) ^ (-(b : ℤ))) =
      -(if a = 0 ∧ b = 0 then (faulhaberDenVal a : ZMod p.1) else 0) := by
    rw [← Finset.mul_sum, sum_Icc_zmod_zpow_eq_ite
      (by omega : -(p.1 - 1 : ℤ) < -(b : ℤ)) (by omega : -(b : ℤ) < (p.1 - 1 : ℤ))]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha hb; simp
    · simp [ha, hb, show -(b : ℤ) ≠ 0 by omega]
    all_goals simp [ha]
  rw [hfirst, hsecond]; simp only [numZ, Int.cast_sub, Int.cast_sum, apply_ite Int.cast,
    Int.cast_natCast, Int.cast_zero]; ring

end FiniteMultipleZetaNegNat

end PaperLib.MultipleZeta
