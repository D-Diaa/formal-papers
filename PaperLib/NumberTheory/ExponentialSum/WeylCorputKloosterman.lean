/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPairClosure
public import PaperLib.NumberTheory.ExponentialSum.HigherDeriv
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.MonomialLegendre
import PaperLib.NumberTheory.ExponentialSum.TruncatedPoisson
import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import PaperLib.NumberTheory.Kloosterman.PrimePowerBound
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weyl Differencing, van der Corput Processes, and Kloosterman Sum Bounds

This module develops Graham--Kolesnik Process B closure for smooth exponent pairs via Legendre
duality (`PaperLib.NumberTheory.ExponentialSum.MonomialLegendre`), stationary-phase conversion
(`PaperLib.NumberTheory.ExponentialSum.TruncatedPoisson`), and Abel summation by parts, and
provides a unified `PaperLib.NumberTheory.ExponentialSum` API for Weyl differencing, Weyl's
polynomial inequality, Kusmin--Landau and higher-derivative van der Corput bounds, and Weil's and
Estermann's Kloosterman sum estimates.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.NumberTheory.ExponentialSum.IsSmoothExponentPair.processB`: Graham--Kolesnik Process B
  exponent-pair closure $(\kappa, \ell) \mapsto (\ell - 1/2, \kappa + 1/2)$.
- `PaperLib.NumberTheory.ExponentialSum.isSmoothExponentPair_one_sixth_two_third`,
  `PaperLib.NumberTheory.ExponentialSum.isExponentPair_one_sixth_two_third`,
  `PaperLib.NumberTheory.ExponentialSum.isSmoothExponentPair_one_fourteenth_eleven_fourteenth`,
  `PaperLib.NumberTheory.ExponentialSum.isExponentPair_one_fourteenth_eleven_fourteenth`,
  `PaperLib.NumberTheory.ExponentialSum.isSmoothExponentPair_two_sevenths_four_sevenths`,
  `PaperLib.NumberTheory.ExponentialSum.isExponentPair_two_sevenths_four_sevenths`:
  explicit classical exponent pairs $(1/6, 2/3)$, $(1/14, 11/14)$, and $(2/7, 4/7)$.
- `PaperLib.NumberTheory.ExponentialSum.weyl_differencing_step`,
  `PaperLib.NumberTheory.ExponentialSum.linear_geom_sum_le`,
  `PaperLib.NumberTheory.ExponentialSum.weyl_polynomial_inequality`:
  Weyl--van der Corput differencing, linear geometric sum bound, and Weyl's polynomial inequality.
- `PaperLib.NumberTheory.ExponentialSum.kusminLandau_firstDeriv`,
  `PaperLib.NumberTheory.ExponentialSum.vanDerCorput_secondDeriv`,
  `PaperLib.NumberTheory.ExponentialSum.vanDerCorput_kthDeriv`,
  `PaperLib.NumberTheory.ExponentialSum.vanDerCorput_quadratic`:
  Kusmin--Landau first-derivative and van der Corput $k$-th and quadratic derivative bounds.
- `PaperLib.NumberTheory.ExponentialSum.kloostermanSum_crt_twist`,
  `PaperLib.NumberTheory.ExponentialSum.weil_kloosterman_prime_bound`,
  `PaperLib.NumberTheory.ExponentialSum.estermann_kloosterman_composite_bound`,
  `PaperLib.NumberTheory.ExponentialSum.kloostermanSum_one_one_two`,
  `PaperLib.NumberTheory.ExponentialSum.kloostermanSum_zero_right_prime_of_not_dvd`:
  CRT twisted multiplicativity, Weil's prime bound, Estermann's composite bound, and exact
  evaluations for integer-modulus Kloosterman sums.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications **53**, Chapters 4, 8, and 11, ISBN 978-0-8218-3633-0.
* R. C. Vaughan, *The Hardy--Littlewood Method* (1997), 2nd ed., Cambridge Tracts in Mathematics
  **125**, Cambridge University Press, Chapter 2.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums* (1991), London
  Mathematical Society Lecture Note Series **126**, Cambridge University Press, Chapter 3.

## Tags

Weyl differencing, van der Corput, exponent pair, Process B, Kloosterman sum, Weil bound,
Estermann bound
-/

public section

namespace PaperLib.NumberTheory.ExponentialSum

open CircleMethod
open scoped BigOperators _root_.Real ContDiff _root_.Polynomial

/-! ### Section 1: Graham--Kolesnik Process B and Explicit Exponent Pairs -/

section ProcessB

private lemma sum_Icc_nat_eq_range {α : Type*} [AddCommMonoid α] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → α) : ∑ ν ∈ Finset.Icc a b, f ν = ∑ j ∈ Finset.range (b - a + 1), f (a + j) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, show b + 1 - a = b - a + 1
    by omega]

private lemma sum_Icc_nat_eq_int' {α : Type*} [AddCommMonoid α] {a b : ℕ} {a₀ b₀ : ℤ}
    (ha : (a : ℤ) = a₀) (hb : (b : ℤ) = b₀) (f : ℤ → α) :
    ∑ ν ∈ Finset.Icc a b, f (ν : ℤ) = ∑ ν ∈ Finset.Icc a₀ b₀, f ν := by
  subst ha hb; exact Finset.sum_nbij' (Nat.cast : ℕ → ℤ) Int.toNat
    (fun _ h ↦ by simp at h ⊢; omega) (fun _ h ↦ by simp at h ⊢; omega) (fun _ _ ↦ rfl)
    (fun _ h ↦ by simp at h; omega) fun _ _ ↦ rfl

private lemma invFunOn_Ioo_mem_eq {a b y : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hy : y ∈ Set.Ioo (f a) (f b) ∨ y ∈ Set.Ioo (f b) (f a)) :
    Function.invFunOn f (Set.Ioo a b) y ∈ Set.Ioo a b ∧
      f (Function.invFunOn f (Set.Ioo a b) y) = y :=
  Function.invFunOn_pos
    (hy.elim (fun h ↦ intermediate_value_Ioo hab hf h) (fun h ↦ intermediate_value_Ioo' hab hf h))

private lemma sum_Ioc_nat_eq_int (M N : ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ Finset.Ioc M N, f (n : ℤ) = ∑ n ∈ Finset.Ioc (M : ℤ) (N : ℤ), f n :=
  Finset.sum_nbij' (Nat.cast : ℕ → ℤ) Int.toNat
    (fun _ h ↦ by simp only [Finset.mem_Ioc] at h ⊢; omega)
    (fun _ h ↦ by simp only [Finset.mem_Ioc] at h ⊢; omega) (fun _ _ ↦ rfl)
    (fun _ h ↦ by simp only [Finset.mem_Ioc] at h; omega) fun _ _ ↦ rfl

private lemma rpow_deriv_mul (c p q' : ℝ) (hpq : p - 1 = q') {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ p) (c * p * x ^ q') x :=
  hpq ▸ by simpa only [mul_one, mul_assoc] using
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul c)

private lemma hasMonomialScaleOrder_subinterval {P : ℕ} {g : ℝ → ℝ} {B h B' h' s A ε : ℝ}
    (hB : 0 < B) (hBB' : B ≤ B') (hsub : B' + h' ≤ B + h)
    (hg : HasMonomialScaleOrder P g B h s A ε) :
    HasMonomialScaleOrder P g B' h' s (A * (B / B') ^ s) ε := by
  rcases hasMonomialScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  have hB' : 0 < B' := hB.trans_le hBB'
  have hAB : (A * (B / B') ^ s) * B' ^ s = A * B ^ s := by
    rw [mul_assoc, ← Real.mul_rpow (div_nonneg hB.le hB'.le) hB'.le, div_mul_cancel₀ _ hB'.ne']
  exact hasMonomialScaleOrder_iff.mpr ⟨hs, hcd.mono (Set.Icc_subset_Icc hBB' hsub), σ, hσ,
    fun p hp x hx ↦ by simpa only [hAB] using hbd p hp x (Set.Icc_subset_Icc hBB' hsub hx)⟩

private lemma hasMonomialScaleOrder_deriv_bounds_pos {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hB : 0 < B) (hhB : h ≤ B) (hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hs : 0 < s)
    (hbd : ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
      |iteratedDeriv (p + 1) g x - (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
          (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
        ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ))))
    {p : ℕ} (hp : p < P) :
    let pv := ∏ i ∈ Finset.range p, (s + (i : ℝ))
    ∀ x ∈ Set.Icc B (B + h),
      (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * pv * (A * B ^ (-(p : ℝ))) ≤
          (-1 : ℝ) ^ p * iteratedDeriv (p + 1) g x ∧
        (-1 : ℝ) ^ p * iteratedDeriv (p + 1) g x ≤ (1 + ε) * pv * (A * B ^ (-(p : ℝ))) := by
  intro pv x hx; have hx_pos := hB.trans_le hx.1
  have hpv : 0 ≤ pv := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hpAB : 0 ≤ pv * A * B ^ s := by positivity
  let M : ℝ := pv * (A * B ^ s) * x ^ (-(s + (p : ℝ)))
  have ⟨hlo, hhi⟩ := abs_le.mp <|
    show |(-1 : ℝ) ^ p * iteratedDeriv (p + 1) g x - M| ≤ ε * M by
      rw [show (-1 : ℝ) ^ p * iteratedDeriv (p + 1) g x - M = (-1 : ℝ) ^ p *
          (iteratedDeriv (p + 1) g x - (-1 : ℝ) ^ p * M) by
        rw [mul_sub, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      simpa [M, mul_assoc] using hbd p hp x hx
  have he : -(s + (p : ℝ)) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hBp : B ^ s * B ^ (-(s + (p : ℝ))) = B ^ (-(p : ℝ)) := by
    rw [← Real.rpow_add hB]; congr 1; ring
  have hM_lo : (2 : ℝ) ^ (-(s + (p : ℝ))) * (pv * (A * B ^ (-(p : ℝ)))) ≤ M :=
    ((mul_le_mul_of_nonneg_left ((Real.mul_rpow zero_le_two hB.le).symm ▸
      Real.rpow_le_rpow_of_nonpos hx_pos (by linarith [hx.2, hhB]) he)
      hpAB).trans_eq' (by rw [← hBp]; ring)).trans_eq (by dsimp [M]; ring)
  have hM_hi : M ≤ pv * (A * B ^ (-(p : ℝ))) :=
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hB hx.1 he)
      hpAB).trans_eq' (by dsimp [M]; ring)).trans_eq (by rw [← hBp]; ring)
  exact ⟨((mul_le_mul_of_nonneg_left hM_lo (by linarith : 0 ≤ 1 - ε)).trans_eq' (by ring)).trans
      (by linarith),
    (by linarith : (-1 : ℝ) ^ p * iteratedDeriv (p + 1) g x ≤ (1 + ε) * M).trans
      ((mul_le_mul_of_nonneg_left hM_hi (by linarith : 0 ≤ 1 + ε)).trans_eq (by ring))⟩

private lemma norm_sum_Icc_mul_stdExp_le_of_antitone {a₀ b₀ : ℕ} (hab : a₀ ≤ b₀)
    {w : ℕ → ℝ} {z : ℕ → ℂ} {M : ℝ} (hw_nn : ∀ ν ∈ Finset.Icc a₀ b₀, 0 ≤ w ν)
    (hw_anti : ∀ ⦃u v⦄, a₀ ≤ u → u ≤ v → v ≤ b₀ → w v ≤ w u)
    (hM : ∀ k ∈ Finset.Icc a₀ b₀, ‖∑ ν ∈ Finset.Icc a₀ k, z ν‖ ≤ M) :
    ‖∑ ν ∈ Finset.Icc a₀ b₀, (w ν : ℂ) * z ν‖ ≤ w a₀ * M := by
  set n : ℕ := b₀ - a₀
  let f : ℕ → ℝ := fun j ↦ w (a₀ + j)
  let g : ℕ → ℂ := fun j ↦ z (a₀ + j)
  let S : ℕ → ℂ := fun j ↦ ∑ i ∈ Finset.range j, g i
  have hS_bd : ∀ j ≤ n + 1, ‖S j‖ ≤ M := fun j hj ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa [S] using (norm_nonneg (z a₀)).trans
        (by simpa using hM a₀ (Finset.left_mem_Icc.mpr hab))
    · rw [show S j = ∑ ν ∈ Finset.Icc a₀ (a₀ + (j - 1)), z ν by
        rw [sum_Icc_nat_eq_range (by omega), show a₀ + (j - 1) - a₀ + 1 = j by omega]]
      exact hM _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hby_parts : ∑ ν ∈ Finset.Icc a₀ b₀, (w ν : ℂ) * z ν =
      f n • S (n + 1) - ∑ j ∈ Finset.range n, (f (j + 1) - f j) • S (j + 1) := by
    rw [sum_Icc_nat_eq_range hab]
    simpa [f, g, S, Complex.real_smul] using Finset.sum_range_by_parts f g (n + 1)
  rw [hby_parts]
  have hw_n : 0 ≤ f n := hw_nn (a₀ + n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h1 : ‖f n • S (n + 1)‖ ≤ f n * M := by
    rw [norm_smul, Real.norm_of_nonneg hw_n]
    exact mul_le_mul_of_nonneg_left (hS_bd (n + 1) le_rfl) hw_n
  have h2 : ‖∑ j ∈ Finset.range n, (f (j + 1) - f j) • S (j + 1)‖ ≤
      (f 0 - f n) * M := (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun j ↦ (f j - f (j + 1)) * M) fun j hj ↦ by
      have hd : 0 ≤ f j - f (j + 1) :=
        sub_nonneg.mpr (hw_anti (by omega) (by omega) (by have := Finset.mem_range.mp hj; omega))
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left
        (hS_bd (j + 1) (by have := Finset.mem_range.mp hj; omega)) hd
    ).trans_eq (by rw [← Finset.sum_mul, Finset.sum_range_sub' f n]))
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [f]; ring)

private lemma dyadic_sum_Ioc_stdExp_le {φ : ℝ → ℝ} {m₀ k₀ : ℕ} (hm₀ : 1 ≤ m₀) {M_blk : ℝ}
    (hM : 0 ≤ M_blk)
    (hblk : ∀ u v : ℕ, m₀ ≤ u → u < v → v ≤ 2 * u → v ≤ k₀ →
      ‖∑ ν ∈ Finset.Ioc u v, stdExp (φ (ν : ℝ))‖ ≤ M_blk) :
    ∀ T k : ℕ, m₀ ≤ k → k ≤ k₀ → k ≤ 2 ^ T * m₀ →
      ‖∑ ν ∈ Finset.Ioc m₀ k, stdExp (φ (ν : ℝ))‖ ≤ (T : ℝ) * M_blk
  | 0, k, hmk, _, hk_le => by
      rw [show k = m₀ by omega, Finset.Ioc_self, Finset.sum_empty, norm_zero]; positivity
  | T + 1, k, hmk, hkk₀, hk_le => by
    rcases le_or_gt k (2 ^ T * m₀) with hle | hgt
    · exact (dyadic_sum_Ioc_stdExp_le hm₀ hM hblk T k hmk hkk₀ hle).trans (by push_cast; linarith)
    · set u : ℕ := 2 ^ T * m₀
      have hmu : m₀ ≤ u := Nat.le_mul_of_pos_left m₀ (Nat.two_pow_pos T)
      have hku : k ≤ 2 * u := by dsimp [u]; rw [pow_succ', mul_assoc] at hk_le; omega
      rw [← Finset.Ioc_union_Ioc_eq_Ioc hmu hgt.le, Finset.sum_union
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Ioc] at h1 h2; omega)]
      exact ((norm_add_le _ _).trans (add_le_add (dyadic_sum_Ioc_stdExp_le hm₀ hM hblk T u hmu
        (hgt.le.trans hkk₀) le_rfl) (hblk u k hmu hgt hku hkk₀))).trans_eq (by push_cast; ring)

private lemma eq_half_of_isSmoothExponentPair_half {κ : ℝ}
    (h : IsSmoothExponentPair κ (1 / 2)) : κ = 1 / 2 := by
  -- Step 1: Assume κ < 1/2 for contradiction and choose large Y and highly composite m.
  rcases isSmoothExponentPair_iff.mp h with ⟨hκ0, hκ_le, _, _, hpair⟩
  refine le_antisymm hκ_le ?_; by_contra! hlt
  obtain ⟨P, ε, hε0, _, C, hC0, hbd⟩ := hpair (1 / 2) (by norm_num)
  set q : ℝ := 1 / 2 - κ; have hq : 0 < q := sub_pos.mpr hlt
  set Tgt : ℝ := 8 * C * (2 : ℝ) ^ κ
  obtain ⟨Y, hY_pow, hY_ge200⟩ := (((tendsto_rpow_atTop hq).comp
    tendsto_natCast_atTop_atTop).eventually (Filter.eventually_gt_atTop Tgt)).and
    (Filter.eventually_ge_atTop (200 : ℕ)) |>.exists
  set E₀ : ℝ := 7 * (2 + Real.log ((Y : ℝ) + 2)) + 109
  have hY_R : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hY200 : (200 : ℝ) ≤ Y := by exact_mod_cast hY_ge200
  have hE₀_pos : 0 < E₀ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y + 2); dsimp [E₀]; linarith
  let k : ℕ := ⌈20 * E₀⌉₊ + 1; let m : ℕ := k * (2 * Y).factorial
  have hm_pos : 1 ≤ m := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have hE₀_lt_m : 20 * E₀ < m :=
    (by dsimp [k]; push_cast; linarith [Nat.le_ceil (20 * E₀)] : 20 * E₀ < k).trans_le
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right k (Nat.factorial_pos _)))
  have hm_R : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_sq (p : ℕ) : ((m : ℝ) ^ 2) ^ (-((p : ℝ) / 2)) = ((m : ℝ) ^ p)⁻¹ := by
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_R.le,
      show ((2 : ℕ) : ℝ) * -((p : ℝ) / 2) = -(p : ℝ) by ring, Real.rpow_neg hm_R.le,
      Real.rpow_natCast]
  -- Step 2: Apply the (κ, 1/2) exponent-pair bound to g(x) = 4 Y m x^{1/2} on [m^2, 2m^2].
  let g : ℝ → ℝ := fun x ↦ 4 * (Y : ℝ) * (m : ℝ) * x ^ (1 / 2 : ℝ)
  have hscale :
      HasMonomialScaleOrder P g ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) (1 / 2) (2 * (Y : ℝ)) ε := by
    have hraw := hasMonomialScaleOrder_const_mul_rpow P (c := 4 * (Y : ℝ) * (m : ℝ))
      (θ := (1 / 2 : ℝ)) (B := (m : ℝ) ^ 2) (h := (m : ℝ) ^ 2) (by norm_num) (by norm_num)
      (by positivity) (by positivity) hε0.le
    have hA : |4 * (Y : ℝ) * (m : ℝ)| * (1 / 2 : ℝ) * ((m : ℝ) ^ 2) ^ (1 / 2 - 1 : ℝ) =
        2 * (Y : ℝ) := by
      rw [abs_of_pos (by positivity), show (1 / 2 - 1 : ℝ) = -(((1 : ℕ) : ℝ) / 2) by norm_num,
        hm_sq 1]; field_simp [hm_R.ne']; ring
    simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hA] using hraw
  let M₂ : ℕ := m ^ 2; let N₂ : ℕ := 2 * m ^ 2
  have hM₂_R : ((M₂ : ℤ) : ℝ) = (m : ℝ) ^ 2 := by dsimp [M₂]; push_cast; ring
  have hN₂_R : ((N₂ : ℤ) : ℝ) = 2 * (m : ℝ) ^ 2 := by dsimp [N₂]; push_cast; ring
  have hupper := hbd ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) (2 * (Y : ℝ)) g
    (by exact_mod_cast Nat.one_le_pow 2 m hm_pos) (by exact_mod_cast Nat.one_le_pow 2 m hm_pos)
    le_rfl (by positivity) hscale
  rw [show ⌊(m : ℝ) ^ 2⌋₊ = M₂ by dsimp [M₂]; rw [← Nat.cast_pow]; exact Nat.floor_natCast _,
    show ⌊(m : ℝ) ^ 2 + (m : ℝ) ^ 2⌋₊ = N₂ by
      dsimp [N₂]; rw [← two_mul, ← Nat.cast_pow, ← Nat.cast_ofNat, ← Nat.cast_mul]
      exact Nat.floor_natCast _,
    show ((m : ℝ) ^ 2) ^ (1 / 2 : ℝ) = (m : ℝ) by
      rw [← Real.rpow_two (m : ℝ), ← Real.rpow_mul hm_R.le]; norm_num] at hupper
  -- Step 3: Apply stationary-phase conversion on (m^2, 2m^2] to obtain the dual critical-point sum.
  let g1 : ℝ → ℝ := fun x ↦ 2 * (Y : ℝ) * (m : ℝ) * x ^ (-(1 / 2 : ℝ))
  let g2 : ℝ → ℝ := fun x ↦ -((Y : ℝ) * (m : ℝ)) * x ^ (-(3 / 2 : ℝ))
  let g3 : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * (Y : ℝ) * (m : ℝ) * x ^ (-(5 / 2 : ℝ))
  let g4 : ℝ → ℝ := fun x ↦ -(15 / 4 : ℝ) * (Y : ℝ) * (m : ℝ) * x ^ (-(7 / 2 : ℝ))
  have hIoo_pos : ∀ x ∈ Set.Ioo ((M₂ : ℤ) : ℝ) ((N₂ : ℤ) : ℝ), 0 < x := fun _ hx ↦
    lt_trans (by rw [hM₂_R]; positivity) hx.1
  have hcr (c r : ℝ) : ContinuousOn (fun x : ℝ ↦ c * x ^ r)
      (Set.Icc ((M₂ : ℤ) : ℝ) ((N₂ : ℤ) : ℝ)) := continuousOn_const.mul
    (continuousOn_id.rpow_const fun _ hx ↦
      Or.inl (lt_of_lt_of_le (by rw [hM₂_R]; positivity) hx.1).ne')
  have hrpow_hi (k : ℕ) (r : ℝ) (hr : r = -((k : ℝ) / 2)) {x : ℝ}
      (hx : x ∈ Set.Ioo ((M₂ : ℤ) : ℝ) ((N₂ : ℤ) : ℝ)) : x ^ r ≤ ((m : ℝ) ^ k)⁻¹ := by
    subst hr; exact (Real.rpow_le_rpow_of_nonpos (by positivity) (hM₂_R ▸ hx.1.le)
      (neg_nonpos.mpr (by positivity))).trans_eq (hm_sq k)
  have hdr {c : ℝ} (p q' : ℝ) (hpq : p - 1 = q') {f' : ℝ → ℝ}
      (hf' : ∀ x, c * p * x ^ q' = f' x) :
      ∀ x ∈ Set.Ioo ((M₂ : ℤ) : ℝ) ((N₂ : ℤ) : ℝ),
        HasDerivAt (fun t : ℝ ↦ c * t ^ p) (f' x) x := fun x hx ↦
    (rpow_deriv_mul c p q' hpq (hIoo_pos x hx)).congr_deriv (hf' x)
  set lam : ℝ := (Y : ℝ) / (3 * (m : ℝ) ^ 2); set M₃ : ℝ := (3 / 2 : ℝ) * (Y : ℝ) / (m : ℝ) ^ 4
  set M₄ : ℝ := (15 / 4 : ℝ) * (Y : ℝ) / (m : ℝ) ^ 6; have hlam_pos : 0 < lam := by positivity
  have hsp := norm_sum_Ioc_stdExp_sub_stationaryPhase_sum_le (M := (M₂ : ℤ)) (N := (N₂ : ℤ))
    (f := g) (f' := g1) (f'' := g2) (f''' := g3) (f'''' := g4) (lam := lam) (α := 3)
    (M₃ := M₃) (M₄ := M₄) (by exact_mod_cast (by dsimp [M₂, N₂]; omega : M₂ ≤ N₂)) hlam_pos
    (by norm_num) (by positivity) (by positivity) (hcr _ _)
    (hdr (1 / 2) (-(1 / 2)) (by norm_num) fun _ ↦ by dsimp [g1]; ring) (hcr _ _)
    (hdr (-(1 / 2)) (-(3 / 2)) (by norm_num) fun _ ↦ by dsimp [g2]; ring)
    (hdr (-(3 / 2)) (-(5 / 2)) (by norm_num) fun _ ↦ by dsimp [g3]; ring)
    (hdr (-(5 / 2)) (-(7 / 2)) (by norm_num) fun _ ↦ by dsimp [g4]; ring)
    ((hcr _ _).mono Set.Ioo_subset_Icc_self)
    (fun x hx ↦ by
      have hx_pos := hIoo_pos x hx
      have ha2 : |g2 x| = (Y : ℝ) * (m : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
        dsimp [g2]; rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
      have h_lo : 3⁻¹ * ((m : ℝ) ^ 3)⁻¹ ≤ x ^ (-(3 / 2 : ℝ)) := by
        have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
          (by rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]; norm_num)
        refine (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h2_32.le)
          (by positivity)).trans ?_
        rw [← hm_sq 3, Nat.cast_ofNat, ← Real.rpow_neg zero_le_two,
          ← Real.mul_rpow zero_le_two (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos hx_pos (hN₂_R ▸ hx.2.le) (by norm_num)
      rw [ha2]; exact ⟨(mul_le_mul_of_nonneg_left h_lo (by positivity)).trans_eq'
          (by dsimp [lam]; field_simp [hm_R.ne']),
        (mul_le_mul_of_nonneg_left (hrpow_hi 3 _ (by norm_num) hx) (by positivity)).trans_eq
          (by dsimp [lam]; field_simp [hm_R.ne'])⟩)
    (fun x hx ↦ by
      have := hIoo_pos x hx; dsimp [g3]; rw [abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hrpow_hi 5 _ (by norm_num) hx) (by positivity)).trans_eq
        (by dsimp [M₃]; field_simp [hm_R.ne']))
    (fun x hx ↦ by
      have := hIoo_pos x hx; dsimp [g4]
      rw [neg_mul, neg_mul, neg_mul, abs_neg, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hrpow_hi 7 _ (by norm_num) hx) (by positivity)).trans_eq
        (by dsimp [M₄]; field_simp [hm_R.ne']))
  dsimp only at hsp
  -- Step 4: Verify all critical phases are integers (since ν ∣ m) and lower-bound the main term.
  have hg1_M : g1 ((M₂ : ℤ) : ℝ) = 2 * (Y : ℝ) := by
    dsimp [g1]; rw [hM₂_R, show (-(1 / 2 : ℝ)) = -(((1 : ℕ) : ℝ) / 2) by norm_num, hm_sq 1,
      pow_one]; field_simp [hm_R.ne']
  have hg1_N : g1 ((N₂ : ℤ) : ℝ) = Real.sqrt 2 * (Y : ℝ) := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    dsimp [g1]; rw [hN₂_R, Real.mul_rpow zero_le_two (by positivity), Real.rpow_neg zero_le_two,
      ← Real.sqrt_eq_rpow, show (-(1 / 2 : ℝ)) = -(((1 : ℕ) : ℝ) / 2) by norm_num, hm_sq 1,
      ← (div_eq_iff hs2).mpr (Real.mul_self_sqrt zero_le_two).symm]
    field_simp [hm_R.ne', hs2]; rw [Real.sq_sqrt zero_le_two]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hMN_g1 : g1 ((N₂ : ℤ) : ℝ) < g1 ((M₂ : ℤ) : ℝ) := by
    rw [hg1_M, hg1_N]; exact mul_lt_mul_of_pos_right (by linarith) hY_R
  set S_crit := Finset.Icc (⌊Real.sqrt 2 * (Y : ℝ)⌋ + 1) ((2 * (Y : ℤ)) - 1)
  let xCrit : ℤ → ℝ :=
    fun ν ↦ Function.invFunOn g1 (Set.Ioo ((M₂ : ℤ) : ℝ) ((N₂ : ℤ) : ℝ)) (ν : ℝ)
  have hxCrit_mem : ∀ ν ∈ S_crit,
      xCrit ν ∈ Set.Ioo ((M₂ : ℤ) : ℝ) ((N₂ : ℤ) : ℝ) ∧ g1 (xCrit ν) = (ν : ℝ) := fun ν hν ↦
    invFunOn_Ioo_mem_eq (by exact_mod_cast (by dsimp [M₂, N₂]; omega : M₂ ≤ N₂)) (hcr _ _)
      (Or.inr (by rw [hg1_N, hg1_M]; rw [Finset.mem_Icc] at hν; exact
        ⟨(Int.lt_floor_add_one _).trans_le (by exact_mod_cast hν.1),
          by exact_mod_cast (by omega : ν < 2 * (Y : ℤ))⟩))
  have hS_phase : ∀ ν ∈ S_crit, stdExp (g (xCrit ν) - (ν : ℝ) * xCrit ν + -(1 / 8 : ℝ)) =
      stdExp (-(1 / 8 : ℝ)) := fun ν hν ↦ by
    have hν1 : 1 ≤ ν := by
      have : (0 : ℤ) ≤ ⌊Real.sqrt 2 * (Y : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
      rw [Finset.mem_Icc] at hν; omega
    have hν_lt : ν < 2 * (Y : ℤ) := by rw [Finset.mem_Icc] at hν; omega
    obtain ⟨hx_mem, hxg1⟩ := hxCrit_mem ν hν; have hx_pos := hIoo_pos (xCrit ν) hx_mem
    have hνR_ne : (ν : ℝ) ≠ 0 := by exact_mod_cast (by omega : ν ≠ 0)
    have hx_half : (xCrit ν) ^ (1 / 2 : ℝ) = 2 * (Y : ℝ) * (m : ℝ) / (ν : ℝ) := by
      have h1 : 2 * (Y : ℝ) * (m : ℝ) * ((xCrit ν) ^ (1 / 2 : ℝ))⁻¹ = (ν : ℝ) := by
        simpa [g1, Real.rpow_neg hx_pos.le] using hxg1
      field_simp [hνR_ne, (Real.rpow_pos_of_pos hx_pos _).ne'] at h1 ⊢; linarith
    have hx_eq : xCrit ν = (2 * (Y : ℝ) * (m : ℝ) / (ν : ℝ)) ^ 2 := by
      rw [← hx_half, ← Real.rpow_two, ← Real.rpow_mul hx_pos.le]; norm_num
    have hm_dvd : ν.toNat ∣ m :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by zify; omega)) k
    obtain ⟨q_fac, hq_fac⟩ := hm_dvd
    have hν_eq : (ν : ℝ) = (ν.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    have hphase : g (xCrit ν) - (ν : ℝ) * xCrit ν =
        ((4 * (Y : ℤ) ^ 2 * (q_fac : ℤ) ^ 2 * (ν : ℤ) : ℤ) : ℝ) := by
      dsimp [g]; rw [hx_half, hx_eq]
      have h1 : 4 * (Y : ℝ) * (m : ℝ) * (2 * (Y : ℝ) * (m : ℝ) / (ν : ℝ)) -
          (ν : ℝ) * (2 * (Y : ℝ) * (m : ℝ) / (ν : ℝ)) ^ 2 =
          4 * (Y : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) / (ν : ℝ)) := by field_simp [hνR_ne]; ring
      rw [h1, show (m : ℝ) = (ν.toNat : ℝ) * (q_fac : ℝ) by rw [hq_fac]; push_cast; ring]
      push_cast; rw [hν_eq]
      field_simp [show (ν.toNat : ℝ) ≠ 0 by exact_mod_cast (by omega : ν.toNat ≠ 0)]
    rw [show g (xCrit ν) - (ν : ℝ) * xCrit ν + -(1 / 8 : ℝ) =
        -(1 / 8 : ℝ) + ((4 * (Y : ℤ) ^ 2 * (q_fac : ℤ) ^ 2 * (ν : ℤ) : ℤ) : ℝ) by
      rw [hphase]; ring, stdExp_add_intCast]
  have hmain_lo : (9 / 20 : ℝ) * (m : ℝ) * Real.sqrt (Y : ℝ) ≤
      ‖∑ ν ∈ S_crit, ((|g2 (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        stdExp (g (xCrit ν) - (ν : ℝ) * xCrit ν + -(1 / 8 : ℝ))‖ := by
    rw [show ∑ ν ∈ S_crit, ((|g2 (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          stdExp (g (xCrit ν) - (ν : ℝ) * xCrit ν + -(1 / 8 : ℝ)) =
        stdExp (-(1 / 8 : ℝ)) * ((∑ ν ∈ S_crit, |g2 (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν hν ↦ by rw [hS_phase ν hν, mul_comm],
      norm_mul, norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hw_lo : ∀ ν ∈ S_crit, (m : ℝ) / Real.sqrt (Y : ℝ) ≤ |g2 (xCrit ν)| ^ (-(1 / 2 : ℝ)) := by
      intro ν hν; obtain ⟨hx_mem, _⟩ := hxCrit_mem ν hν; have hx_pos := hIoo_pos _ hx_mem
      have hxg2_pos : 0 < |g2 (xCrit ν)| := by dsimp [g2]; rw [neg_mul, abs_neg]; positivity
      have hxg2_le : |g2 (xCrit ν)| ≤ (Y : ℝ) / (m : ℝ) ^ 2 := by
        rw [show |g2 (xCrit ν)| = (Y : ℝ) * (m : ℝ) * (xCrit ν) ^ (-(3 / 2 : ℝ)) by
          dsimp [g2]; rw [neg_mul, abs_neg, abs_of_pos (by positivity)]]
        exact (mul_le_mul_of_nonneg_left (hrpow_hi 3 _ (by norm_num) hx_mem)
          (by positivity)).trans_eq (by field_simp [hm_R.ne'])
      refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hxg2_pos hxg2_le (by norm_num))
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div hY_R.le, Real.sqrt_sq hm_R.le, inv_div]
    have hcard : (9 / 20 : ℝ) * (Y : ℝ) ≤ (S_crit.card : ℝ) := by
      have hfl := (Int.floor_le _).trans (mul_le_mul_of_nonneg_right hsqrt2_lt.le hY_R.le)
      have h1 : (S_crit.card : ℤ) = (2 * (Y : ℤ) - 1) + 1 - (⌊Real.sqrt 2 * (Y : ℝ)⌋ + 1) := by
        dsimp [S_crit]; rw [Int.card_Icc, Int.toNat_of_nonneg]
        exact_mod_cast (by linarith :
          (0 : ℝ) ≤ 2 * (Y : ℝ) - 1 + 1 - (⌊Real.sqrt 2 * (Y : ℝ)⌋ + 1))
      have h2 := congrArg (Int.cast : ℤ → ℝ) h1; push_cast at h2; linarith
    have hsY : Real.sqrt (Y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hY_R).ne'
    calc (9 / 20 : ℝ) * (m : ℝ) * Real.sqrt (Y : ℝ)
        = ((9 / 20 : ℝ) * (Y : ℝ)) * ((m : ℝ) / Real.sqrt (Y : ℝ)) := by
          field_simp [hsY]; rw [Real.sq_sqrt hY_R.le]
      _ ≤ (S_crit.card : ℝ) * ((m : ℝ) / Real.sqrt (Y : ℝ)) := by gcongr
      _ = ∑ _ν ∈ S_crit, ((m : ℝ) / Real.sqrt (Y : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ν ∈ S_crit, |g2 (xCrit ν)| ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hw_lo
  -- Step 5: Bound the stationary-phase error and derive a contradiction against (κ, 1/2).
  have hsp_err : 16 * lam ^ (-(1 / 2 : ℝ)) +
        (2 * 3 + 1) * (2 + Real.log (3 * lam * (((N₂ : ℤ) : ℝ) - ((M₂ : ℤ) : ℝ)) + 2)) +
        (3 * lam * (((N₂ : ℤ) : ℝ) - ((M₂ : ℤ) : ℝ)) + 1) *
          (M₃ / lam ^ 2 + (((N₂ : ℤ) : ℝ) - ((M₂ : ℤ) : ℝ)) *
            (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3)) ≤ 28 * (m : ℝ) / Real.sqrt (Y : ℝ) + E₀ := by
    have hdiff : ((N₂ : ℤ) : ℝ) - ((M₂ : ℤ) : ℝ) = (m : ℝ) ^ 2 := by rw [hN₂_R, hM₂_R]; ring
    have hs3 : 16 * Real.sqrt 3 ≤ 28 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    have hlam16 : 16 * lam ^ (-(1 / 2 : ℝ)) ≤ 28 * (m : ℝ) / Real.sqrt (Y : ℝ) := by
      rw [show lam ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 * (m : ℝ) / Real.sqrt (Y : ℝ) by
          dsimp [lam]; rw [Real.rpow_neg hlam_pos.le, ← Real.sqrt_eq_rpow,
            Real.sqrt_div hY_R.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hm_R.le, inv_div],
        show 16 * (Real.sqrt 3 * (m : ℝ) / Real.sqrt (Y : ℝ)) =
          (16 * Real.sqrt 3) * (m : ℝ) / Real.sqrt (Y : ℝ) by ring]; gcongr
    have hrem : ((Y : ℝ) + 1) * (M₃ / lam ^ 2 + (m : ℝ) ^ 2 * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3)) ≤
        109 := by
      rw [show ((Y : ℝ) + 1) * (M₃ / lam ^ 2 + (m : ℝ) ^ 2 * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3)) =
          108 * (((Y : ℝ) + 1) / (Y : ℝ)) by
            dsimp [lam, M₃, M₄]; field_simp [hm_R.ne', hY_R.ne']; ring,
        mul_div_assoc', div_le_iff₀ hY_R]; linarith
    rw [hdiff, show 3 * lam * (m : ℝ) ^ 2 = (Y : ℝ) by dsimp [lam]; field_simp [hm_R.ne'],
      show (2 * 3 + 1 : ℝ) = 7 by norm_num]; dsimp [E₀]; linarith
  rw [min_eq_right hMN_g1.le, max_eq_left hMN_g1.le,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hMN_g1), hg1_N, hg1_M,
    show ⌈2 * (Y : ℝ)⌉ - 1 = 2 * (Y : ℤ) - 1 by
      rw [show 2 * (Y : ℝ) = ((2 * (Y : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast],
    ← sum_Ioc_nat_eq_int, show ∑ n ∈ Finset.Ioc M₂ N₂, stdExp (g ((n : ℤ) : ℝ)) =
      ∑ n ∈ Finset.Ioc M₂ N₂, stdExp (g (n : ℝ)) from
        Finset.sum_congr rfl fun _ _ ↦ by simp only [Int.cast_natCast]] at hsp
  have hnorm_lo : (9 / 20 : ℝ) * (m : ℝ) * Real.sqrt (Y : ℝ) -
        (28 * (m : ℝ) / Real.sqrt (Y : ℝ) + E₀) ≤
      ‖∑ n ∈ Finset.Ioc M₂ N₂, stdExp (g (n : ℝ))‖ := by
    have := norm_sub_norm_le (∑ ν ∈ S_crit, ((|g2 (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        stdExp (g (xCrit ν) - (ν : ℝ) * xCrit ν + -(1 / 8 : ℝ)))
      (∑ n ∈ Finset.Ioc M₂ N₂, stdExp (g (n : ℝ)))
    rw [norm_sub_rev] at this; linarith
  have h28 : 28 * (m : ℝ) / Real.sqrt (Y : ℝ) ≤ (7 / 50 : ℝ) * (m : ℝ) * Real.sqrt (Y : ℝ) := by
    rw [show 28 * (m : ℝ) / Real.sqrt (Y : ℝ) =
        (28 / (Y : ℝ)) * ((m : ℝ) * Real.sqrt (Y : ℝ)) by
      field_simp [(Real.sqrt_pos.mpr hY_R).ne', hY_R.ne']; rw [Real.sq_sqrt hY_R.le], mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hY_R).mpr (by linarith)) (by positivity)
  have hE₀_bd : E₀ ≤ (1 / 20 : ℝ) * (m : ℝ) * Real.sqrt (Y : ℝ) :=
    (by linarith : E₀ ≤ (1 / 20 : ℝ) * (m : ℝ)).trans (le_mul_of_one_le_right (by positivity)
      ((by rw [Real.sqrt_one] : (1 : ℝ) ≤ Real.sqrt 1).trans
        (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ Y)))))
  have hinv_le : (2 * (Y : ℝ))⁻¹ ≤ (2 * (Y : ℝ)) ^ κ * (m : ℝ) :=
    (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * Y))).trans
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * Y))
        hκ0) (by exact_mod_cast hm_pos))
  have hdiv : Real.sqrt (Y : ℝ) ≤ 8 * C * (2 * (Y : ℝ)) ^ κ := by
    have h4 : (1 / 4 * Real.sqrt (Y : ℝ)) * (m : ℝ) ≤ (2 * C * (2 * (Y : ℝ)) ^ κ) * (m : ℝ) := by
      have hq' : (1 / 4 : ℝ) * (m : ℝ) * Real.sqrt (Y : ℝ) ≤
          C * ((2 * (Y : ℝ)) ^ κ * (m : ℝ) + (2 * (Y : ℝ))⁻¹) := by
        dsimp [M₂, N₂] at hnorm_lo; linarith
      nlinarith [hC0, hinv_le]
    linarith [(mul_le_mul_iff_left₀ hm_R).mp h4]
  rw [← show (Y : ℝ) ^ q * (Y : ℝ) ^ κ = Real.sqrt (Y : ℝ) by
      rw [← Real.rpow_add hY_R, Real.sqrt_eq_rpow]; congr 1; dsimp [q]; ring,
    Real.mul_rpow zero_le_two hY_R.le] at hdiv
  have hpow_le : (Y : ℝ) ^ q ≤ Tgt := (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hY_R κ)).mp
    (hdiv.trans_eq (by dsimp [Tgt]; ring))
  dsimp at hY_pow; linarith

private lemma continuousOn_iteratedDeriv_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc a b)) (k : ℕ) :
    ContinuousOn (iteratedDeriv k g) (Set.Ioo a b) :=
  ((hg.mono Set.Ioo_subset_Icc_self).continuousOn_iteratedDerivWithin
    (by simp) isOpen_Ioo.uniqueDiffOn).congr fun _ hx ↦
    (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

private lemma hasDerivAt_iteratedDeriv_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Icc a b)) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
  have hdiff : DifferentiableOn ℝ (iteratedDeriv k g) (Set.Ioo a b) :=
    ((hg.mono Set.Ioo_subset_Icc_self).differentiableOn_iteratedDerivWithin (by simp)
      isOpen_Ioo.uniqueDiffOn).congr fun _ hy ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  rw [iteratedDeriv_succ]
  exact (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

private lemma processB_small_A {κ lam C_hh A_thresh A B : ℝ} (hκ0 : 0 ≤ κ)
    (hlam_gt : 1 / 2 < lam) (hlam1 : lam ≤ 1) (hChh0 : 0 < C_hh) (hB : 1 ≤ B) (hA : 0 < A)
    (hA_le : A ≤ A_thresh) :
    C_hh * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) ≤
      (C_hh * max 1 (A_thresh ^ (1 / 2 : ℝ))) * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
  have hA_pow : A ^ (1 / 2 : ℝ) ≤ max 1 (A_thresh ^ (1 / 2 : ℝ)) * A ^ (lam - 1 / 2) := by
    rcases le_or_gt A 1 with hA1 | hA1
    · exact (Real.rpow_le_rpow_of_exponent_ge hA hA1 (by linarith)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · exact ((Real.rpow_le_rpow hA.le hA_le (by norm_num)).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hA1.le (by linarith)))
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((add_le_add ((mul_le_mul hA_pow
    (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by positivity) (by positivity)).trans_eq
    (mul_assoc _ _ _)) (le_mul_of_one_le_left (inv_nonneg.mpr hA.le)
    (le_max_left _ _))).trans_eq (mul_add _ _ _).symm) hChh0.le

private lemma processB_pow_mul {κ lam A B : ℝ} (hκ0 : 0 ≤ κ) (hlam_gt : 1 / 2 < lam)
    (hA1 : 1 ≤ A) (hB : 1 ≤ B) :
    A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) * (A ^ lam * B ^ κ + B⁻¹) ≤
      2 * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
  have hA := zero_lt_one.trans_le hA1; have hB0 := zero_lt_one.trans_le hB
  have h2 : A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) * B⁻¹ ≤ A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) := by
    rw [mul_assoc, ← Real.rpow_neg_one B, ← Real.rpow_add hB0,
      show (1 / 2 : ℝ) + -1 = -(1 / 2) by ring]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by positivity) (by positivity)
  rw [mul_add, show A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) * (A ^ lam * B ^ κ) =
    (A ^ (-(1 / 2 : ℝ)) * A ^ lam) * (B ^ (1 / 2 : ℝ) * B ^ κ) by ring,
    ← Real.rpow_add hA, ← Real.rpow_add hB0, show -(1 / 2 : ℝ) + lam = lam - 1 / 2 by ring,
    show (1 / 2 : ℝ) + κ = κ + 1 / 2 by ring]; linarith [inv_nonneg.mpr hA.le]

private lemma processB_dual_sum {κ lam s ε_out ε_d C_d K₁ : ℝ} {P P_d : ℕ}
    (hκ0 : 0 ≤ κ) (hlam_gt : 1 / 2 < lam) (hs : 0 < s) (hPd : P_d ≤ P) (hCd0 : 0 < C_d)
    (hK₁_nn : 0 ≤ K₁)
    (hleg : ∀ {B h A Y H : ℝ} {g : ℝ → ℝ}, 0 < B → 0 < h → h ≤ B → 0 < A → 0 < Y → 0 ≤ H →
      HasMonomialScaleOrder P g B h s A ε_out → (∀ x ∈ Set.Icc B (B + h), 0 < deriv g x) →
      Set.Icc Y (Y + H) ⊆ deriv g '' Set.Ioo B (B + h) → HasMonomialScaleOrder P (fun y ↦
        g (Function.invFunOn (deriv g) (Set.Ioo B (B + h)) y) -
          y * Function.invFunOn (deriv g) (Set.Ioo B (B + h)) y)
        Y H (1 / s) (B * (A / Y) ^ (1 / s)) ε_d)
    (hbd_d : ∀ (B h A : ℝ) (g : ℝ → ℝ), 1 ≤ B → 1 ≤ h → h ≤ B → 0 < A →
      HasMonomialScaleOrder P_d g B h (1 / s) A ε_d →
      ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ C_d * (A ^ κ * B ^ lam + A⁻¹)) :
    ∃ K_dual : ℝ, 0 ≤ K_dual ∧ ∀ {M₁ N₀ : ℕ} {B A A₁ lam₁ lam₂ : ℝ} {g : ℝ → ℝ},
      1 ≤ B → (2 : ℝ) ^ (2 * s + 4) < A → 1 ≤ A → B < (M₁ : ℝ) → (M₁ : ℝ) ≤ 2 * B →
      (M₁ : ℝ) < (N₀ : ℝ) → (N₀ : ℝ) - (M₁ : ℝ) ≤ (M₁ : ℝ) → 0 < A₁ → (2 : ℝ) ^ (-s) * A ≤ A₁ →
      A₁ ≤ A → HasMonomialScaleOrder P g (M₁ : ℝ) ((N₀ : ℝ) - (M₁ : ℝ)) s A₁ ε_out →
      ContDiffOn ℝ ⊤ g (Set.Icc (M₁ : ℝ) (N₀ : ℝ)) → lam₁ = (3 / 4 : ℝ) * (2 : ℝ) ^ (-s) * A₁ →
      0 < lam₂ → lam₂ ^ (-(1 / 2 : ℝ)) ≤ (K₁ / 16) * A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) →
      (∀ x ∈ Set.Icc (M₁ : ℝ) (N₀ : ℝ), lam₁ ≤ deriv g x ∧ deriv g x ≤ (5 / 4 : ℝ) * A₁) →
      (∀ x ∈ Set.Icc (M₁ : ℝ) (N₀ : ℝ), lam₂ ≤ -iteratedDeriv 2 g x) →
      (∀ x ∈ Set.Icc (M₁ : ℝ) (N₀ : ℝ), 0 < iteratedDeriv 3 g x) →
      ContinuousOn (deriv g) (Set.Icc (M₁ : ℝ) (N₀ : ℝ)) →
      StrictAntiOn (deriv g) (Set.Icc (M₁ : ℝ) (N₀ : ℝ)) →
      let a₀ : ℤ := ⌊deriv g (N₀ : ℝ)⌋ + 1; let b₀ : ℤ := ⌈deriv g (M₁ : ℝ)⌉ - 1
      let xCrit : ℤ → ℝ := fun ν ↦ Function.invFunOn (deriv g) (Set.Ioo (M₁ : ℝ) (N₀ : ℝ)) (ν : ℝ)
      ‖∑ ν ∈ Finset.Icc a₀ b₀, ((|iteratedDeriv 2 g (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          stdExp (g (xCrit ν) - (ν : ℝ) * xCrit ν + -(1 / 8 : ℝ))‖ ≤
        K_dual * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
  -- Step 1: Set up dyadic parameters and handle empty critical-point sum.
  obtain ⟨T_dyad, hT_dyad_eq⟩ : ∃ T_dyad : ℕ, T_dyad = ⌈s⌉₊ + 2 := ⟨_, rfl⟩
  obtain ⟨K_blk, hK_blk_eq⟩ : ∃ K_blk : ℝ, K_blk = C_d * max ((2 * ((4 / 3 : ℝ) *
      (2 : ℝ) ^ s) ^ (1 / s)) ^ κ * (5 / 4 : ℝ) ^ lam) ((5 / 4 : ℝ) ^ (1 / s)) := ⟨_, rfl⟩
  obtain ⟨K_dual, hK_dual_eq⟩ : ∃ K_dual : ℝ,
      K_dual = 2 * (K₁ / 16) * (1 + (T_dyad : ℝ) * K_blk) := ⟨_, rfl⟩
  have hK_blk_nn : 0 ≤ K_blk := by rw [hK_blk_eq]; positivity
  have hK_dual_nn : 0 ≤ K_dual := by rw [hK_dual_eq]; positivity
  have hT_dyad : s + 1 ≤ (T_dyad : ℝ) := by rw [hT_dyad_eq]; push_cast; linarith [Nat.le_ceil s]
  refine ⟨K_dual, hK_dual_nn, fun {M₁ N₀ B A A₁ lam₁ lam₂ g} hB hA_gt hA1 hB_lt_M₁ hM₁_le_2B
      hM₁N₀_lt hh'_le_M₁ hA₁_pos hA₁_lo hA₁_hi hg₁_P hcd₁ hlam₁_eq hlam₂_pos hlam₂_inv hbd_d1
      hbd_d2 hbd_d3 hdg_cont hdg_anti ↦ ?_⟩
  dsimp only; set a₀ : ℤ := ⌊deriv g (N₀ : ℝ)⌋ + 1; set b₀ : ℤ := ⌈deriv g (M₁ : ℝ)⌉ - 1
  let xCrit : ℤ → ℝ := fun ν ↦ Function.invFunOn (deriv g) (Set.Ioo (M₁ : ℝ) (N₀ : ℝ)) (ν : ℝ)
  have hA_pos := zero_lt_one.trans_le hA1
  have hM₁_pos := (zero_lt_one.trans_le hB).trans hB_lt_M₁
  have hh'_pos := sub_pos.mpr hM₁N₀_lt
  by_cases hS_emp : b₀ < a₀
  · rw [Finset.Icc_eq_empty (not_le.mpr hS_emp), Finset.sum_empty, norm_zero]; positivity
  push Not at hS_emp
  -- Step 2: Locate critical-point range [a₀, b₀] and prove w(ν) = |g''(x_ν)|^{-1/2} is antitone.
  have hlam₁_gt12 : 12 < lam₁ := by
    have h := mul_lt_mul_of_pos_left hA_gt (Real.rpow_pos_of_pos zero_lt_two (-(2 * s)))
    rw [← Real.rpow_add zero_lt_two, show -(2 * s) + (2 * s + 4) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, show -(2 * s) = -s + -s by ring, Real.rpow_add zero_lt_two, mul_assoc]
      at h
    rw [hlam₁_eq, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hA₁_lo (by positivity : 0 ≤ (2 : ℝ) ^ (-s))]
  have ha₀_gt : (3 / 4 : ℝ) * (2 : ℝ) ^ (-s) * A₁ < (a₀ : ℝ) := by
    dsimp [a₀]; push_cast; linarith
      [(hbd_d1 (N₀ : ℝ) ⟨hM₁N₀_lt.le, le_rfl⟩).1, Int.lt_floor_add_one (deriv g (N₀ : ℝ))]
  have hb₀_lt : (b₀ : ℝ) < (5 / 4 : ℝ) * A₁ := by
    dsimp [b₀]; push_cast; linarith
      [(hbd_d1 (M₁ : ℝ) ⟨le_rfl, hM₁N₀_lt.le⟩).2, Int.ceil_lt_add_one (deriv g (M₁ : ℝ))]
  have ha₀_ge13 : 13 ≤ a₀ := Int.lt_iff_add_one_le.mp
    ((Int.cast_lt (R := ℝ)).mp (by push_cast; linarith : ((12 : ℤ) : ℝ) < a₀))
  have hb₀_lt_dyad : b₀ ≤ (2 : ℤ) ^ T_dyad * a₀ := by
    have h2 : (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (-s) = 2 := by
      rw [← Real.rpow_add zero_lt_two, show s + 1 + -s = 1 by ring, Real.rpow_one]
    have hpow : (2 : ℝ) ^ (s + 1) ≤ (((2 : ℤ) ^ T_dyad : ℤ) : ℝ) := by
      push_cast; rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hT_dyad
    have h32 : (5 / 4 : ℝ) * A₁ ≤ (2 : ℝ) ^ (s + 1) * ((3 / 4 : ℝ) * (2 : ℝ) ^ (-s) * A₁) := by
      linarith [show (2 : ℝ) ^ (s + 1) * ((3 / 4 : ℝ) * (2 : ℝ) ^ (-s) * A₁) = (3 / 2 : ℝ) * A₁
        by linear_combination ((3 / 4 : ℝ) * A₁) * h2]
    exact_mod_cast
      hb₀_lt.le.trans (h32.trans (mul_le_mul hpow ha₀_gt.le (by positivity) (by positivity)))
  set m₀ : ℕ := a₀.toNat; set k₀ : ℕ := b₀.toNat
  have hk₀_le_dyad : k₀ ≤ 2 ^ T_dyad * m₀ := Int.ofNat_le.mp (by
    simpa [k₀, m₀, Int.toNat_of_nonneg (by omega : 0 ≤ b₀),
      Int.toNat_of_nonneg (by omega : 0 ≤ a₀)] using hb₀_lt_dyad)
  have hIoo_sub : Set.Icc (a₀ : ℝ) (b₀ : ℝ) ⊆ deriv g '' Set.Ioo (M₁ : ℝ) (N₀ : ℝ) := fun y hy ↦
    intermediate_value_Ioo' hM₁N₀_lt.le hdg_cont ⟨(Int.lt_floor_add_one _).trans_le
      (by dsimp [a₀] at hy; push_cast at hy; exact hy.1), hy.2.trans_lt (by
        have := Int.ceil_lt_add_one (deriv g (M₁ : ℝ)); dsimp [b₀]; push_cast; linarith)⟩
  let xCritR : ℝ → ℝ := Function.invFunOn (deriv g) (Set.Ioo (M₁ : ℝ) (N₀ : ℝ))
  let gstar : ℝ → ℝ := fun y ↦ g (xCritR y) - y * xCritR y
  let w : ℕ → ℝ := fun ν ↦ |iteratedDeriv 2 g (xCrit (ν : ℤ))| ^ (-(1 / 2 : ℝ))
  rw [← sum_Icc_nat_eq_int' (a := m₀) (b := k₀) (by omega) (by omega), show
      ∑ ν ∈ Finset.Icc m₀ k₀, ((|iteratedDeriv 2 g (xCrit (ν : ℤ))| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        stdExp (g (xCrit (ν : ℤ)) - ((ν : ℤ) : ℝ) * xCrit (ν : ℤ) + -(1 / 8 : ℝ)) =
      stdExp (-(1 / 8 : ℝ)) * ∑ ν ∈ Finset.Icc m₀ k₀, (w ν : ℂ) * stdExp (gstar (ν : ℝ)) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by
      dsimp [w, gstar, xCrit, xCritR]; push_cast; rw [stdExp_add]; ring,
    norm_mul, norm_stdExp, one_mul]
  have hxCrit (ν : ℤ) (hν : a₀ ≤ ν ∧ ν ≤ b₀) :
      xCrit ν ∈ Set.Ioo (M₁ : ℝ) (N₀ : ℝ) ∧ deriv g (xCrit ν) = (ν : ℝ) := by
    obtain ⟨x, hx, hgx⟩ := hIoo_sub ⟨Int.cast_le.mpr hν.1, Int.cast_le.mpr hν.2⟩
    exact ⟨Function.invFunOn_mem ⟨x, hx, hgx⟩,
      by dsimp [xCrit]; rw [← hgx]; exact Function.invFunOn_apply_eq hx⟩
  have hw_anti : ∀ ⦃u v⦄, m₀ ≤ u → u ≤ v → v ≤ k₀ → w v ≤ w u := fun u v _ huv hvk ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt; · exact le_rfl
    obtain ⟨hxu, hgu⟩ := hxCrit u ⟨by omega, by omega⟩
    obtain ⟨hxv, hgv⟩ := hxCrit v ⟨by omega, by omega⟩
    have hx_lt : xCrit (v : ℤ) < xCrit (u : ℤ) := by
      by_contra! hle
      have := hdg_anti.antitoneOn (Set.Ioo_subset_Icc_self hxu) (Set.Ioo_subset_Icc_self hxv) hle
      push_cast at hgu hgv; linarith [(Nat.cast_lt.mpr hlt : (u : ℝ) < (v : ℝ))]
    have hneg_d2 : StrictAntiOn (fun x ↦ -iteratedDeriv 2 g x) (Set.Ioo (M₁ : ℝ) (N₀ : ℝ)) :=
      strictAntiOn_of_deriv_neg (convex_Ioo _ _)
        (continuousOn_iteratedDeriv_Ioo hcd₁ 2).neg fun x hx ↦ by
          rw [interior_Ioo] at hx; rw [(hasDerivAt_iteratedDeriv_Ioo hcd₁ 2 hx).fun_neg.deriv]
          linarith only [hbd_d3 x (Set.Ioo_subset_Icc_self hx)]
    dsimp [w]; rw [← abs_neg (iteratedDeriv 2 g (xCrit v)), abs_of_nonneg (hlam₂_pos.le.trans
        (hbd_d2 _ (Set.Ioo_subset_Icc_self hxv))), ← abs_neg (iteratedDeriv 2 g (xCrit u)),
      abs_of_nonneg (hlam₂_pos.le.trans (hbd_d2 _ (Set.Ioo_subset_Icc_self hxu)))]
    exact Real.rpow_le_rpow_of_nonpos
      (hlam₂_pos.trans_le (hbd_d2 _ (Set.Ioo_subset_Icc_self hxu))) (hneg_d2 hxv hxu hx_lt).le
      (by norm_num)
  -- Step 3: Transfer Legendre dual phase on each dyadic block (u, v] and bound prefix sums.
  have hblk_bd : ∀ u v : ℕ, m₀ ≤ u → u < v → v ≤ 2 * u → v ≤ k₀ →
      ‖∑ ν ∈ Finset.Ioc u v, stdExp (gstar (ν : ℝ))‖ ≤ K_blk * (A ^ lam * B ^ κ + B⁻¹) := by
    intro u v hmu huv _ hvk₀; let Y : ℝ := (u : ℝ); let H : ℝ := (v : ℝ) - (u : ℝ)
    have hY_pos : 0 < Y := by dsimp [Y]; exact_mod_cast (by omega : 1 ≤ u)
    have hYH_eq : Y + H = (v : ℝ) := by dsimp [Y, H]; ring
    have hh'_eq' : (M₁ : ℝ) + ((N₀ : ℝ) - (M₁ : ℝ)) = (N₀ : ℝ) := by ring
    have hgstar_scale := hleg hM₁_pos hh'_pos hh'_le_M₁ hA₁_pos hY_pos
      (sub_nonneg.mpr (Nat.cast_le.mpr huv.le)) hg₁_P
      (fun x hx ↦ lt_trans (by norm_num) (lt_of_lt_of_le hlam₁_gt12 (hbd_d1 x (hh'_eq' ▸ hx)).1))
      (hh'_eq'.symm ▸ Set.Subset.trans (fun y hy ↦ by
        rw [hYH_eq] at hy; exact ⟨(Int.cast_le.mpr (by omega : a₀ ≤ (u : ℤ))).trans hy.1,
          hy.2.trans (Int.cast_le.mpr (by omega : (v : ℤ) ≤ b₀))⟩) hIoo_sub)
    let A_d : ℝ := (M₁ : ℝ) * (A₁ / Y) ^ (1 / s)
    have hAd_pos : 0 < A_d := mul_pos hM₁_pos (Real.rpow_pos_of_pos (div_pos hA₁_pos hY_pos) _)
    have hdual := hbd_d Y H A_d gstar (by dsimp [Y]; exact_mod_cast (by omega : 1 ≤ u))
      (by dsimp [H]; exact_mod_cast (by omega : 1 ≤ (v : ℤ) - (u : ℤ)))
      (by dsimp [Y, H]; exact_mod_cast (by omega : (v : ℤ) - (u : ℤ) ≤ (u : ℤ))) hAd_pos
      (by convert hgstar_scale.mono_order hPd using 1; ext y; dsimp [gstar, xCritR]; rw [hh'_eq'])
    rw [Nat.floor_natCast u, show ⌊Y + H⌋₊ = v by rw [hYH_eq]; exact Nat.floor_natCast v] at hdual
    have hY_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ (-s) * A₁ ≤ Y :=
      ha₀_gt.le.trans (by dsimp [Y]; exact_mod_cast (by omega : a₀ ≤ (u : ℤ)))
    have hY_hi : Y ≤ (5 / 4 : ℝ) * A₁ :=
      (by dsimp [Y]; exact_mod_cast (by omega : (u : ℤ) ≤ b₀) : Y ≤ (b₀ : ℝ)).trans hb₀_lt.le
    have hA₁Y_le : A₁ / Y ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ s := (div_le_iff₀ hY_pos).mpr (by
      have h2m : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
        rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
      nlinarith [mul_le_mul_of_nonneg_left hY_lo (by positivity : 0 ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ s),
        show A₁ = ((4 / 3 : ℝ) * (2 : ℝ) ^ s) * ((3 / 4 : ℝ) * (2 : ℝ) ^ (-s) * A₁) by
          linear_combination -A₁ * h2m])
    have hAd_le : A_d ≤ (2 * ((4 / 3 : ℝ) * (2 : ℝ) ^ s) ^ (1 / s)) * B := (mul_le_mul hM₁_le_2B
      (Real.rpow_le_rpow (by positivity) hA₁Y_le (by positivity)) (by positivity)
      (by positivity)).trans_eq (by ring)
    have hAd_inv : A_d⁻¹ ≤ (5 / 4 : ℝ) ^ (1 / s) * B⁻¹ := by
      dsimp [A_d]; rw [mul_inv, ← Real.inv_rpow (by positivity), inv_div]
      exact (mul_le_mul ((inv_le_inv₀ hM₁_pos (by linarith)).mpr hB_lt_M₁.le)
        (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hA₁_pos).mpr hY_hi) (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    have hAdY : A_d ^ κ * Y ^ lam ≤
        ((2 * ((4 / 3 : ℝ) * (2 : ℝ) ^ s) ^ (1 / s)) ^ κ * (5 / 4 : ℝ) ^ lam) *
          (A ^ lam * B ^ κ) :=
      (mul_le_mul ((Real.rpow_le_rpow hAd_pos.le hAd_le hκ0).trans_eq
          (Real.mul_rpow (by positivity) (by linarith)))
        ((Real.rpow_le_rpow hY_pos.le (hY_hi.trans (mul_le_mul_of_nonneg_left hA₁_hi
          (by norm_num))) (by linarith)).trans_eq (Real.mul_rpow (by norm_num) hA_pos.le))
        (by positivity) (by positivity)).trans_eq (by ring)
    refine hdual.trans ?_; rw [hK_blk_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((add_le_add (hAdY.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))) (hAd_inv.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)))).trans_eq (mul_add _ _ _).symm) hCd0.le
  have hAB_ge1 : 1 ≤ A ^ lam * B ^ κ + B⁻¹ := (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hA1 (by linarith)) (Real.one_le_rpow hB hκ0)).trans
    (le_add_of_nonneg_right (by positivity))
  have hM_part : ∀ k ∈ Finset.Icc m₀ k₀, ‖∑ ν ∈ Finset.Icc m₀ k, stdExp (gstar (ν : ℝ))‖ ≤
      (1 + (T_dyad : ℝ) * K_blk) * (A ^ lam * B ^ κ + B⁻¹) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [show Finset.Icc m₀ k = insert m₀ (Finset.Ioc m₀ k) by ext; simp; omega,
      Finset.sum_insert (by simp)]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_stdExp _).le.trans hAB_ge1)
      (dyadic_sum_Ioc_stdExp_le (by omega : 1 ≤ m₀) (mul_nonneg hK_blk_nn (by positivity))
        hblk_bd T_dyad k hk.1 hk.2 (hk.2.trans hk₀_le_dyad)))).trans_eq (by ring)
  -- Step 4: Apply Abel summation by parts against w and rescale the exponents.
  have hw_m₀_le : w m₀ ≤ (K₁ / 16) * A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by
    have h1 := hbd_d2 _ (Set.Ioo_subset_Icc_self (hxCrit m₀ ⟨by omega, by omega⟩).1)
    exact (Real.rpow_le_rpow_of_nonpos hlam₂_pos (by rwa [← abs_neg, abs_of_nonneg (by linarith)])
      (by norm_num)).trans hlam₂_inv
  refine ((norm_sum_Icc_mul_stdExp_le_of_antitone (by omega : m₀ ≤ k₀)
    (fun _ _ ↦ by dsimp [w]; positivity) hw_anti hM_part).trans (mul_le_mul_of_nonneg_right
    hw_m₀_le (mul_nonneg (by positivity) (by linarith)))).trans ?_
  rw [show ((K₁ / 16) * A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ)) * ((1 + (T_dyad : ℝ) * K_blk) *
      (A ^ lam * B ^ κ + B⁻¹)) = (K₁ / 16) * (1 + (T_dyad : ℝ) * K_blk) *
      (A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) * (A ^ lam * B ^ κ + B⁻¹)) by ring, hK_dual_eq]
  exact (mul_le_mul_of_nonneg_left (processB_pow_mul hκ0 hlam_gt hA1 hB) (by positivity)).trans_eq
    (by ring)

private lemma processB_err_sp {κ lam s c₂ α₂ K₁ : ℝ} (hκ0 : 0 ≤ κ) (hlam_gt : 1 / 2 < lam)
    (hs : 0 < s) (hc₂_pos : 0 < c₂) (hα₂_ge1 : 1 ≤ α₂) (hK₁_nn : 0 ≤ K₁) :
    ∃ K_sp : ℝ, 0 ≤ K_sp ∧ ∀ {A B A₁ lam₂ M₃ M₄ : ℝ} {M₁ N₀ : ℕ},
      1 ≤ B → (2 : ℝ) ^ (2 * s + 4) < A → 1 ≤ A → 1 ≤ A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹ →
      (0 : ℝ) < (M₁ : ℝ) → (N₀ : ℝ) - (M₁ : ℝ) ≤ (M₁ : ℝ) → (M₁ : ℝ) < (N₀ : ℝ) → 0 < A₁ →
      (2 : ℝ) ^ (-s) * A ≤ A₁ → A₁ ≤ A → 0 < lam₂ → lam₂ = c₂ * (A₁ / (M₁ : ℝ)) →
      α₂ * lam₂ = (5 / 4 : ℝ) * s * (A₁ / (M₁ : ℝ)) →
      M₃ = (5 / 4 : ℝ) * s * (s + 1) * (A₁ / (M₁ : ℝ) ^ 2) →
      M₄ = (5 / 4 : ℝ) * s * (s + 1) * (s + 2) * (A₁ / (M₁ : ℝ) ^ 3) →
      lam₂ ^ (-(1 / 2 : ℝ)) ≤ (K₁ / 16) * A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) →
      16 * lam₂ ^ (-(1 / 2 : ℝ)) +
        (2 * α₂ + 1) * (2 + Real.log (α₂ * lam₂ * ((N₀ : ℝ) - (M₁ : ℝ)) + 2)) +
        (α₂ * lam₂ * ((N₀ : ℝ) - (M₁ : ℝ)) + 1) *
          (M₃ / lam₂ ^ 2 + ((N₀ : ℝ) - (M₁ : ℝ)) * (M₄ / lam₂ ^ 2 + M₃ ^ 2 / lam₂ ^ 3)) ≤
      (K₁ + K_sp) * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
  let θ := lam - 1 / 2; let D₀ := (5 / 4 : ℝ) * s + 2
  let K₂ := (2 * α₂ + 1) * (2 + θ⁻¹ * D₀ ^ θ)
  let K₃ := ((5 / 4 : ℝ) * s + 1) * ((5 / 4 : ℝ) * s * (s + 1) / c₂ ^ 2 +
    (5 / 4 : ℝ) * s * (s + 1) * (s + 2) / c₂ ^ 2 + ((5 / 4 : ℝ) * s * (s + 1)) ^ 2 / c₂ ^ 3)
  have hθ_pos := sub_pos.mpr hlam_gt; have hD₀_pos : 0 < D₀ := by positivity
  have hK₂_nn : 0 ≤ K₂ := mul_nonneg (by linarith) (by positivity)
  have hK₃_nn : 0 ≤ K₃ := by positivity
  refine ⟨K₂ + K₃, add_nonneg hK₂_nn hK₃_nn, fun {A B A₁ lam₂ M₃ M₄ M₁ N₀} hB hA_gt hA1 hW_ge1'
      hM₁_pos hh'_le_M₁ _ hA₁_pos hA₁_lo hA₁_hi _ hlam₂_eq hα₂_lam₂ hM₃_eq hM₄_eq hlam₂_inv ↦ ?_⟩
  have hA_pos := zero_lt_one.trans_le hA1
  have ht1 : 16 * lam₂ ^ (-(1 / 2 : ℝ)) ≤ K₁ * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) :=
    (mul_le_mul_of_nonneg_left hlam₂_inv (by norm_num)).trans ((by ring : 16 * ((K₁ / 16) *
        A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ)) = K₁ * (A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ))) ▸
      mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)) (Real.rpow_le_rpow_of_exponent_le hB
        (by linarith)) (by positivity) (by positivity)) (by positivity)) hK₁_nn)
  have hαlam_len : α₂ * lam₂ * ((N₀ : ℝ) - (M₁ : ℝ)) ≤ (5 / 4 : ℝ) * s * A₁ := hα₂_lam₂ ▸
    (mul_le_mul_of_nonneg_left hh'_le_M₁ (by positivity)).trans_eq (by field_simp [hM₁_pos.ne'])
  have ht2 : (2 * α₂ + 1) * (2 + Real.log (α₂ * lam₂ * ((N₀ : ℝ) - (M₁ : ℝ)) + 2)) ≤
      K₂ * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
    have hlog_bd : Real.log (D₀ * A) ≤ θ⁻¹ * D₀ ^ θ * A ^ (lam - 1 / 2) := by
      have hsub1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (mul_pos hD₀_pos hA_pos) θ)
      rw [Real.log_rpow (mul_pos hD₀_pos hA_pos), Real.mul_rpow hD₀_pos.le hA_pos.le] at hsub1
      exact ((mul_le_mul_of_nonneg_left (hsub1.trans (sub_le_self _ zero_le_one))
        (inv_nonneg.mpr hθ_pos.le)).trans_eq'
        (by rw [← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul])).trans_eq (by dsimp [θ]; ring)
    have hK₂_step : 2 + Real.log (α₂ * lam₂ * ((N₀ : ℝ) - (M₁ : ℝ)) + 2) ≤
        (2 + θ⁻¹ * D₀ ^ θ) * A ^ (lam - 1 / 2) :=
      (add_le_add ((mul_le_mul_of_nonneg_left (Real.one_le_rpow hA1 (sub_nonneg.mpr hlam_gt.le))
        zero_le_two).trans_eq' (mul_one 2)) ((Real.log_le_log (by positivity)
        (by dsimp [D₀]; nlinarith [hA₁_hi, hA1, hs])).trans hlog_bd)).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_left hK₂_step (by linarith)).trans_eq
      (by dsimp [K₂]; ring)).trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right
      (by positivity) (Real.one_le_rpow hB (by linarith))).trans
      (le_add_of_nonneg_right (by positivity))) hK₂_nn)
  have ht3 : (α₂ * lam₂ * ((N₀ : ℝ) - (M₁ : ℝ)) + 1) *
        (M₃ / lam₂ ^ 2 + ((N₀ : ℝ) - (M₁ : ℝ)) * (M₄ / lam₂ ^ 2 + M₃ ^ 2 / lam₂ ^ 3)) ≤
      K₃ * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
    have h1 : M₃ / lam₂ ^ 2 = (5 / 4 * s * (s + 1) / c₂ ^ 2) * A₁⁻¹ := by
      rw [hM₃_eq, hlam₂_eq]; field_simp
    have h2 : M₄ / lam₂ ^ 2 + M₃ ^ 2 / lam₂ ^ 3 = (5 / 4 * s * (s + 1) * (s + 2) / c₂ ^ 2 +
        (5 / 4 * s * (s + 1)) ^ 2 / c₂ ^ 3) * (M₁ : ℝ)⁻¹ * A₁⁻¹ := by
      rw [hM₃_eq, hM₄_eq, hlam₂_eq]; field_simp
    have hfac2 : M₃ / lam₂ ^ 2 + ((N₀ : ℝ) - (M₁ : ℝ)) * (M₄ / lam₂ ^ 2 + M₃ ^ 2 / lam₂ ^ 3) ≤
        (5 / 4 * s * (s + 1) / c₂ ^ 2 + 5 / 4 * s * (s + 1) * (s + 2) / c₂ ^ 2 +
          (5 / 4 * s * (s + 1)) ^ 2 / c₂ ^ 3) * A₁⁻¹ := by
      have hm := mul_le_mul_of_nonneg_right hh'_le_M₁ (by rw [hM₃_eq, hM₄_eq]; positivity :
        0 ≤ M₄ / lam₂ ^ 2 + M₃ ^ 2 / lam₂ ^ 3)
      rw [h1, h2]
      rw [h2, show (M₁ : ℝ) * ((5 / 4 * s * (s + 1) * (s + 2) / c₂ ^ 2 +
          (5 / 4 * s * (s + 1)) ^ 2 / c₂ ^ 3) * (M₁ : ℝ)⁻¹ * A₁⁻¹) =
          (5 / 4 * s * (s + 1) * (s + 2) / c₂ ^ 2 + (5 / 4 * s * (s + 1)) ^ 2 / c₂ ^ 3) * A₁⁻¹
        by field_simp [hM₁_pos.ne']] at hm; linarith
    have hA₁1 : 1 ≤ A₁ := (show (1 : ℝ) ≤ (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (2 * s + 4) by
      rw [← Real.rpow_add zero_lt_two]; exact Real.one_le_rpow one_le_two (by linarith)).trans
      ((mul_le_mul_of_nonneg_left hA_gt.le (by positivity)).trans hA₁_lo)
    exact ((mul_le_mul (by linarith : α₂ * lam₂ * ((N₀ : ℝ) - (M₁ : ℝ)) + 1 ≤
        ((5 / 4 : ℝ) * s + 1) * A₁) hfac2 (by rw [hM₃_eq, hM₄_eq]; positivity)
      (by positivity)).trans_eq (by dsimp [K₃]; field_simp)).trans
      (le_mul_of_one_le_right hK₃_nn hW_ge1')
  exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)

private lemma processB_large_A {κ lam s ε_out ε_d C_d : ℝ} {P P_d : ℕ}
    (hκ0 : 0 ≤ κ) (hlam_gt : 1 / 2 < lam) (hs : 0 < s) (hε0 : 0 < ε_out)
    (hε_qtr : ε_out ≤ 1 / 4) (hP4 : 4 ≤ P) (hPd : P_d ≤ P) (hCd0 : 0 < C_d)
    (hleg : ∀ {B h A Y H : ℝ} {g : ℝ → ℝ}, 0 < B → 0 < h → h ≤ B → 0 < A → 0 < Y → 0 ≤ H →
      HasMonomialScaleOrder P g B h s A ε_out → (∀ x ∈ Set.Icc B (B + h), 0 < deriv g x) →
      Set.Icc Y (Y + H) ⊆ deriv g '' Set.Ioo B (B + h) → HasMonomialScaleOrder P (fun y ↦
        g (Function.invFunOn (deriv g) (Set.Ioo B (B + h)) y) -
          y * Function.invFunOn (deriv g) (Set.Ioo B (B + h)) y)
        Y H (1 / s) (B * (A / Y) ^ (1 / s)) ε_d)
    (hbd_d : ∀ (B h A : ℝ) (g : ℝ → ℝ), 1 ≤ B → 1 ≤ h → h ≤ B → 0 < A →
      HasMonomialScaleOrder P_d g B h (1 / s) A ε_d →
      ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ C_d * (A ^ κ * B ^ lam + A⁻¹)) :
    ∃ C_big : ℝ, 3 ≤ C_big ∧ ∀ {B h A : ℝ} {g : ℝ → ℝ}, 1 ≤ B → 1 ≤ h → h ≤ B →
      (2 : ℝ) ^ (2 * s + 4) < A → HasMonomialScaleOrder P g B h s A ε_out →
      (∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
        |iteratedDeriv (p + 1) g x - (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
            (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
          ε_out * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))) →
      ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
        C_big * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
  -- Step 1: Set up stationary-phase constants and dispose of short intervals N₀ ≤ M₁ + 2.
  obtain ⟨c₂, hc₂_eq⟩ : ∃ c₂ : ℝ, c₂ = (3 / 4 : ℝ) * (2 : ℝ) ^ (-(s + 1)) * s := ⟨_, rfl⟩
  obtain ⟨α₂, hα₂_eq⟩ : ∃ α₂ : ℝ, α₂ = (5 / 3 : ℝ) * (2 : ℝ) ^ (s + 1) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁_eq⟩ : ∃ K₁ : ℝ,
      K₁ = 16 * c₂ ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hc₂_pos : 0 < c₂ := by rw [hc₂_eq]; positivity
  have hK₁_nn : 0 ≤ K₁ := by rw [hK₁_eq]; positivity
  have hα₂_ge1 : 1 ≤ α₂ := by
    rw [hα₂_eq]; linarith [Real.one_le_rpow one_le_two (by linarith : 0 ≤ s + 1)]
  obtain ⟨K_sp, _, herr_sp_fn⟩ := processB_err_sp hκ0 hlam_gt hs hc₂_pos hα₂_ge1 hK₁_nn
  obtain ⟨K_dual, _, hdual_fn⟩ := processB_dual_sum hκ0 hlam_gt hs hPd hCd0 hK₁_nn hleg hbd_d
  refine ⟨max 3 (1 + K₁ + K_sp + K_dual), le_max_left _ _,
    fun {B h A g} hB _ hhB hA_gt hgP hbd0 ↦ ?_⟩
  have hA1 : 1 ≤ A := (Real.one_le_rpow one_le_two (by positivity)).trans hA_gt.le
  have hA_pos := zero_lt_one.trans_le hA1
  have hW_ge1' : 1 ≤ A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹ := (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hA1 (by linarith)) (Real.one_le_rpow hB (by linarith))).trans
    (le_add_of_nonneg_right (by positivity))
  obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℕ, M₀ = ⌊B⌋₊ := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁_eq⟩ : ∃ M₁ : ℕ, M₁ = M₀ + 1 := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀_eq⟩ : ∃ N₀ : ℕ, N₀ = ⌊B + h⌋₊ := ⟨_, rfl⟩
  rw [← hM₀_eq, ← hN₀_eq]
  by_cases hMN : N₀ ≤ M₁ + 2
  · exact ((norm_sum_le _ _).trans (by
      simp only [norm_stdExp, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (by rw [hM₁_eq] at hMN; omega : N₀ - M₀ ≤ 3))).trans
      (by nlinarith [le_max_left 3 (1 + K₁ + K_sp + K_dual)])
  push Not at hMN
  -- Step 2: Restrict to integer interval [M₁, N₀] and derive derivative bounds up to order 4.
  have hB_lt_M₁ : B < (M₁ : ℝ) := by rw [hM₁_eq, hM₀_eq]; push_cast; exact Nat.lt_floor_add_one B
  have hM₁_le_2B : (M₁ : ℝ) ≤ 2 * B := by
    have := Nat.floor_le (by linarith : 0 ≤ B); rw [hM₁_eq, hM₀_eq]; push_cast; linarith
  have hN₀_le_Bh : (N₀ : ℝ) ≤ B + h := hN₀_eq ▸ Nat.floor_le (by linarith)
  have hM₁_pos := (zero_lt_one.trans_le hB).trans hB_lt_M₁
  have hM₁N₀_lt : (M₁ : ℝ) < (N₀ : ℝ) := Nat.cast_lt.mpr (by omega)
  obtain ⟨h', hh'_eq⟩ : ∃ h' : ℝ, h' = (N₀ : ℝ) - (M₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁_eq⟩ : ∃ A₁ : ℝ, A₁ = A * (B / (M₁ : ℝ)) ^ s := ⟨_, rfl⟩
  have hh'_le_M₁ : h' ≤ (M₁ : ℝ) := by rw [hh'_eq]; linarith
  have hM₁_add_h' : (M₁ : ℝ) + h' = (N₀ : ℝ) := by rw [hh'_eq]; ring
  have hA₁_pos : 0 < A₁ := by rw [hA₁_eq]; positivity
  have hA₁_lo : (2 : ℝ) ^ (-s) * A ≤ A₁ := by
    rw [hA₁_eq, Real.rpow_neg zero_le_two, mul_comm _ A, ← Real.inv_rpow zero_le_two, ← one_div]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ hM₁_pos).mpr
      (by linarith)) hs.le) hA_pos.le
  have hA₁_hi : A₁ ≤ A := hA₁_eq ▸ mul_le_of_le_one_right hA_pos.le
    (Real.rpow_le_one (by positivity) ((div_le_one hM₁_pos).mpr hB_lt_M₁.le) hs.le)
  have hg₁_P : HasMonomialScaleOrder P g (M₁ : ℝ) h' s A₁ ε_out :=
    hA₁_eq ▸ hasMonomialScaleOrder_subinterval (by linarith) hB_lt_M₁.le (by linarith) hgP
  rcases hasMonomialScaleOrder_iff.mp hg₁_P with ⟨_, hcd₁, σ₁, hσ₁, hbd₁⟩
  have hσ₁_eq : σ₁ = 1 := by
    rcases hσ₁ with rfl | rfl; · rfl
    have h0 := hbd0 0 (by omega) (M₁ : ℝ) ⟨hB_lt_M₁.le, by linarith⟩
    have h1 := hbd₁ 0 (by omega) (M₁ : ℝ) ⟨le_rfl, by linarith⟩
    simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
      add_zero, neg_one_mul, one_mul, mul_assoc ε_out] at h0 h1
    rw [show A * B ^ s * (M₁ : ℝ) ^ (-s) = A₁ by rw [hA₁_eq, mul_assoc,
      Real.div_rpow (by linarith) hM₁_pos.le, Real.rpow_neg hM₁_pos.le, div_eq_mul_inv]] at h0
    rw [neg_mul, show A₁ * (M₁ : ℝ) ^ s * (M₁ : ℝ) ^ (-s) = A₁ by rw [mul_assoc,
      ← Real.rpow_add hM₁_pos, add_neg_cancel, Real.rpow_zero, mul_one]] at h1
    linarith [(abs_le.mp h0).1, (abs_le.mp h1).2,
      mul_lt_mul_of_pos_right (by linarith : 2 * ε_out < 2) hA₁_pos]
  subst hσ₁_eq; simp only [one_mul] at hbd₁; rw [hM₁_add_h'] at hcd₁
  have hp_bd (p : ℕ) (hp : p < P) := hM₁_add_h' ▸ hasMonomialScaleOrder_deriv_bounds_pos
    hM₁_pos hh'_le_M₁ hA₁_pos.le hε0.le (by linarith) hs hbd₁ hp
  have hp0 := hp_bd 0 (by omega); have hp1 := hp_bd 1 (by omega)
  have hp2 := hp_bd 2 (by omega); have hp3 := hp_bd 3 (by omega)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one, Nat.cast_zero,
    add_zero, neg_zero, Real.rpow_zero, zero_add, pow_zero, Nat.cast_one, Real.rpow_neg_one,
    pow_one, neg_one_mul] at hp0 hp1 hp2 hp3
  have h1m : 0 < 1 - ε_out := by linarith
  have h1p : 1 + ε_out ≤ 5 / 4 := by linarith
  obtain ⟨lam₁, hlam₁_eq⟩ : ∃ lam₁ : ℝ, lam₁ = (3 / 4 : ℝ) * (2 : ℝ) ^ (-s) * A₁ := ⟨_, rfl⟩
  obtain ⟨lam₂, hlam₂_eq⟩ : ∃ lam₂ : ℝ, lam₂ = c₂ * (A₁ / (M₁ : ℝ)) := ⟨_, rfl⟩
  obtain ⟨M₃, hM₃_eq⟩ : ∃ M₃ : ℝ, M₃ = (5 / 4 : ℝ) * s * (s + 1) * (A₁ / (M₁ : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₄, hM₄_eq⟩ : ∃ M₄ : ℝ,
      M₄ = (5 / 4 : ℝ) * s * (s + 1) * (s + 2) * (A₁ / (M₁ : ℝ) ^ 3) := ⟨_, rfl⟩
  have hlam₁_pos : 0 < lam₁ := by rw [hlam₁_eq]; positivity
  have hlam₂_pos : 0 < lam₂ := by rw [hlam₂_eq]; positivity
  have hα₂_lam₂ : α₂ * lam₂ = (5 / 4 : ℝ) * s * (A₁ / (M₁ : ℝ)) := by
    have h2 : (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (-(s + 1)) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    rw [hlam₂_eq, hα₂_eq, hc₂_eq]; linear_combination ((5 / 4 : ℝ) * s * (A₁ / ↑M₁)) * h2
  have hbd_d1 :
      ∀ x ∈ Set.Icc (M₁ : ℝ) (N₀ : ℝ), lam₁ ≤ deriv g x ∧ deriv g x ≤ (5 / 4 : ℝ) * A₁ :=
    fun x hx ↦ by
      obtain ⟨h1, h2⟩ := hp0 x hx; rw [iteratedDeriv_one] at h1 h2
      exact ⟨(by rw [hlam₁_eq]; gcongr; linarith : lam₁ ≤ _).trans h1, h2.trans (by gcongr)⟩
  have hbd_d2 : ∀ x ∈ Set.Icc (M₁ : ℝ) (N₀ : ℝ),
      lam₂ ≤ -iteratedDeriv 2 g x ∧ -iteratedDeriv 2 g x ≤ α₂ * lam₂ := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hp1 x hx
    exact ⟨(by rw [hlam₂_eq, hc₂_eq, ← div_eq_mul_inv]; gcongr; linarith : lam₂ ≤ _).trans h1,
      h2.trans (by rw [hα₂_lam₂, ← div_eq_mul_inv]; gcongr)⟩
  have hbd_d3 : ∀ x ∈ Set.Icc (M₁ : ℝ) (N₀ : ℝ),
      0 < iteratedDeriv 3 g x ∧ iteratedDeriv 3 g x ≤ M₃ := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hp2 x hx
    rw [show (-1 : ℝ) ^ 2 * iteratedDeriv 3 g x = iteratedDeriv 3 g x by norm_num] at h1 h2
    refine ⟨lt_of_lt_of_le (by positivity) h1, h2.trans ?_⟩
    rw [Nat.cast_ofNat, Real.rpow_neg hM₁_pos.le, Real.rpow_two, ← div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1p (by positivity))
      (by positivity)).trans_eq (by rw [hM₃_eq]; ring)
  have hbd_d4 : ∀ x ∈ Set.Icc (M₁ : ℝ) (N₀ : ℝ), |iteratedDeriv 4 g x| ≤ M₄ := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hp3 x hx
    rw [show (-1 : ℝ) ^ 3 * iteratedDeriv 4 g x = -iteratedDeriv 4 g x by norm_num] at h1 h2
    rw [← abs_neg, abs_of_nonneg ((mul_nonneg (mul_nonneg (mul_nonneg h1m.le (by positivity))
      (by positivity)) (by positivity)).trans h1)]
    rw [Nat.cast_ofNat, Real.rpow_neg hM₁_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1p (by positivity))
      (by positivity)).trans_eq (by rw [hM₄_eq]; ring))
  -- Step 3: Invoke stationary-phase conversion on (M₁, N₀].
  have hdg_cont : ContinuousOn (deriv g) (Set.Icc (M₁ : ℝ) (N₀ : ℝ)) :=
    ((hcd₁.derivWithin (m := 0) (uniqueDiffOn_Icc hM₁N₀_lt) (by simp)).continuousOn).congr
      fun x hx ↦ ((differentiableAt_of_deriv_ne_zero (by linarith [(hbd_d1 x hx).1, hlam₁_pos] :
        deriv g x ≠ 0)).hasDerivAt.hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc hM₁N₀_lt).uniqueDiffWithinAt hx)).symm
  have hsp := norm_sum_Ioc_stdExp_sub_stationaryPhase_sum_le (M := (M₁ : ℤ)) (N := (N₀ : ℤ))
    (f := g) (f' := deriv g) (f'' := iteratedDeriv 2 g) (f''' := iteratedDeriv 3 g)
    (f'''' := iteratedDeriv 4 g) (lam := lam₂) (α := α₂) (M₃ := M₃) (M₄ := M₄)
    (by exact_mod_cast hM₁N₀_lt.le) hlam₂_pos hα₂_ge1 (by rw [hM₃_eq]; positivity)
    (by rw [hM₄_eq]; positivity) hcd₁.continuousOn
    (fun _ hx ↦ by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using hasDerivAt_iteratedDeriv_Ioo hcd₁ 0 hx)
    hdg_cont
    (fun _ hx ↦ by simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_Ioo hcd₁ 1 hx)
    (fun _ hx ↦ hasDerivAt_iteratedDeriv_Ioo hcd₁ 2 hx)
    (fun _ hx ↦ hasDerivAt_iteratedDeriv_Ioo hcd₁ 3 hx)
    (continuousOn_iteratedDeriv_Ioo hcd₁ 4)
    (fun x hx ↦ by
      have hb := hbd_d2 x (Set.Ioo_subset_Icc_self hx)
      rwa [← abs_neg, abs_of_nonneg (by linarith [hb.1])])
    (fun x hx ↦ by
      have hb := hbd_d3 x (Set.Ioo_subset_Icc_self hx); rw [abs_of_pos hb.1]; exact hb.2)
    (fun x hx ↦ hbd_d4 x (Set.Ioo_subset_Icc_self hx))
  have hdg_anti : StrictAntiOn (deriv g) (Set.Icc (M₁ : ℝ) (N₀ : ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hdg_cont fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [show deriv (deriv g) x = iteratedDeriv 2 g x by simp [iteratedDeriv_succ']]
      linarith [(hbd_d2 x (Set.Ioo_subset_Icc_self hx)).1]
  have hdg_MN := hdg_anti ⟨le_rfl, hM₁N₀_lt.le⟩ ⟨hM₁N₀_lt.le, le_rfl⟩ hM₁N₀_lt
  dsimp only at hsp; push_cast at hsp
  rw [min_eq_right hdg_MN.le, max_eq_left hdg_MN.le,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdg_MN)] at hsp
  -- Step 4: Combine stationary-phase error, dual-sum estimate, and peeled M₁ endpoint.
  have hlam₂_inv : lam₂ ^ (-(1 / 2 : ℝ)) ≤ (K₁ / 16) * A ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by
    have hlow : c₂ * (2 : ℝ) ^ (-s) * (1 / 2 : ℝ) * (A * B⁻¹) ≤ lam₂ := by
      rw [hlam₂_eq, div_eq_mul_inv]
      calc _ = c₂ * (((2 : ℝ) ^ (-s) * A) * (2 * B)⁻¹) := by ring
        _ ≤ c₂ * (A₁ * (M₁ : ℝ)⁻¹) := by gcongr
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA_pos.le (by positivity),
      show ((2 : ℝ) ^ (-s)) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (s / 2) by
        rw [← Real.rpow_mul zero_le_two]; congr 1; ring,
      show (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv],
      show B⁻¹ ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_neg_one B, ← Real.rpow_mul (by linarith)]; norm_num, hK₁_eq]; ring
  have herr_sp := herr_sp_fn hB hA_gt hA1 hW_ge1' hM₁_pos (hh'_eq ▸ hh'_le_M₁) hM₁N₀_lt hA₁_pos
    hA₁_lo hA₁_hi hlam₂_pos hlam₂_eq hα₂_lam₂ hM₃_eq hM₄_eq hlam₂_inv
  have hdual_bd := hdual_fn hB hA_gt hA1 hB_lt_M₁ hM₁_le_2B hM₁N₀_lt (hh'_eq ▸ hh'_le_M₁)
    hA₁_pos hA₁_lo hA₁_hi (hh'_eq ▸ hg₁_P) hcd₁ hlam₁_eq hlam₂_pos hlam₂_inv hbd_d1
    (fun x hx ↦ (hbd_d2 x hx).1) (fun x hx ↦ (hbd_d3 x hx).1) hdg_cont hdg_anti
  have hsum_peel : ‖∑ n ∈ Finset.Ioc M₀ N₀, stdExp (g n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc (M₁ : ℤ) (N₀ : ℤ), stdExp (g (n : ℝ))‖ := by
    rw [show Finset.Ioc M₀ N₀ = insert M₁ (Finset.Ioc M₁ N₀) by ext; simp [hM₁_eq]; omega,
      Finset.sum_insert (by simp), show ∑ n ∈ Finset.Ioc M₁ N₀, stdExp (g (n : ℝ)) =
        ∑ n ∈ Finset.Ioc (M₁ : ℤ) (N₀ : ℤ), stdExp (g (n : ℝ)) from by
        simpa using sum_Ioc_nat_eq_int M₁ N₀ (fun n : ℤ ↦ stdExp (g (n : ℝ)))]
    exact (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  have hsum_int : ‖∑ n ∈ Finset.Ioc (M₁ : ℤ) (N₀ : ℤ), stdExp (g (n : ℝ))‖ ≤
      (K₁ + K_sp + K_dual) * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
    simpa only [sub_add_cancel] using
      ((norm_add_le _ _).trans (add_le_add (hsp.trans herr_sp) hdual_bd)).trans_eq (by ring)
  exact ((hsum_peel.trans (add_le_add le_rfl hsum_int)).trans (add_le_add hW_ge1' le_rfl)).trans
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq' (by ring))

private lemma processB_pos_sigma {κ lam : ℝ} (hkl : IsSmoothExponentPair κ lam)
    (hlam_gt : 1 / 2 < lam) {s : ℝ} (hs : 0 < s) :
    ∃ P : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (B h A : ℝ) (g : ℝ → ℝ), 1 ≤ B → 1 ≤ h → h ≤ B → 0 < A →
        ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) →
        (∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
          |iteratedDeriv (p + 1) g x - (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
              (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
            ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))) →
        ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
          C * (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹) := by
  rcases isSmoothExponentPair_iff.mp hkl with ⟨hκ0, _, _, hlam1, hpair⟩
  obtain ⟨P_d, ε_d, hεd0, _, C_d, hCd0, hbd_d⟩ := hpair (1 / s) (by positivity)
  obtain ⟨P_hh, ε_hh, hεhh0, _, C_hh, hChh0, hbd_hh⟩ :=
    (isSmoothExponentPair_iff.mp isSmoothExponentPair_half_half).2.2.2.2 s hs
  let P : ℕ := max 4 P_d; let P_out : ℕ := max P P_hh
  obtain ⟨δ, hδ0, _, hlegendre⟩ :=
    exists_delta_hasMonomialScaleOrder_legendreTransform P (by omega) hs hεd0
  let ε_out : ℝ := min (min δ (1 / 4)) ε_hh
  have hε_out0 : 0 < ε_out := lt_min (lt_min hδ0 (by norm_num)) hεhh0
  have hε_out_qtr : ε_out ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  let A_thresh : ℝ := (2 : ℝ) ^ (2 * s + 4)
  obtain ⟨C_big, hC_big3, hbig⟩ := processB_large_A hκ0 hlam_gt hs hε_out0 hε_out_qtr
    (le_max_left 4 P_d) (le_max_right 4 P_d) hCd0 (fun hB0 hh0 hhB0 hA0 hY0 hH0 hg0 hd0 hsub0 ↦
      (hlegendre hB0 hh0 hhB0 hA0 hY0 hH0 (hg0.mono hB0 hA0.le ((min_le_left _ _).trans
        (min_le_left _ _))) hd0 hsub0).2) hbd_d
  refine ⟨P_out, ε_out, hε_out0, hε_out_qtr.trans_lt (by norm_num),
    max (C_hh * max 1 (A_thresh ^ (1 / 2 : ℝ))) C_big,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (hC_big3.trans (le_max_right _ _)),
    fun B h A g hB hh1 hhB hA hcd hbd ↦ ?_⟩
  have hg_Pout : HasMonomialScaleOrder P_out g B h s A ε_out :=
    hasMonomialScaleOrder_iff.mpr ⟨hs, hcd, 1, Or.inl rfl, by simpa only [one_mul] using hbd⟩
  have hW_nn : 0 ≤ A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) + A⁻¹ := by positivity
  by_cases hA_le : A ≤ A_thresh
  · exact ((hbd_hh B h A g hB hh1 hhB hA ((hg_Pout.mono_order (le_max_right _ _)).mono
      (by linarith) hA.le (min_le_right _ _))).trans (processB_small_A hκ0 hlam_gt hlam1 hChh0
      hB hA hA_le)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn)
  · push Not at hA_le
    exact (hbig hB hh1 hhB hA_le (hg_Pout.mono_order (le_max_left _ _))
      (fun p hp x hx ↦ hbd p (lt_of_lt_of_le hp (le_max_left _ _)) x hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hW_nn)

/-- **Graham--Kolesnik Process B** (Legendre-transfer exponent-pair closure): if $(\kappa, \ell)$
is a smooth exponent pair, then so is $(\ell - 1/2,\, \kappa + 1/2)$. -/
theorem IsSmoothExponentPair.processB {κ lam : ℝ} (hkl : IsSmoothExponentPair κ lam) :
    IsSmoothExponentPair (lam - 1 / 2) (κ + 1 / 2) := by
  rcases isSmoothExponentPair_iff.mp hkl with ⟨hκ0, _, hlam_half, _, _⟩
  rcases eq_or_lt_of_le hlam_half with hhalf | hlam_gt
  · have hκ_eq : κ = 1 / 2 := eq_half_of_isSmoothExponentPair_half (hhalf ▸ hkl)
    rw [← hhalf, hκ_eq, sub_self, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    exact isSmoothExponentPair_zero_one
  rw [isSmoothExponentPair_iff]; refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro s hs; obtain ⟨P, ε, hε0, hε_half, C, hC0, hpos⟩ := processB_pos_sigma hkl hlam_gt hs
  refine ⟨P, ε, hε0, hε_half, C, hC0, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  rcases hasMonomialScaleOrder_iff.mp hg with ⟨_, hcd, σ, hσ, hbd⟩
  rcases hσ with rfl | rfl
  · exact hpos B h A g hB hh1 hhB hA hcd (by simpa only [one_mul] using hbd)
  · rw [show ∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n) =
        star (∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp ((-g) n)) by
      rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [star_stdExp], norm_star]
    exact hpos B h A (-g) hB hh1 hhB hA hcd.neg fun p hp x hx ↦ by
      rw [show (-g : ℝ → ℝ) = fun y ↦ -g y from rfl, iteratedDeriv_fun_neg, ← abs_neg]
      convert hbd p hp x hx using 2; ring

/-- Classical smooth exponent pair $(1/6, 2/3) = A(1/2, 1/2)$. -/
theorem isSmoothExponentPair_one_sixth_two_third : IsSmoothExponentPair (1 / 6) (2 / 3) := by
  convert isSmoothExponentPair_half_half.processA using 1 <;> norm_num

/-- Classical exponent pair $(1/6, 2/3)$. -/
theorem isExponentPair_one_sixth_two_third : IsExponentPair (1 / 6) (2 / 3) :=
  isSmoothExponentPair_one_sixth_two_third.to_isExponentPair

/-- Classical smooth exponent pair $(1/14, 11/14) = A(1/6, 2/3)$. -/
theorem isSmoothExponentPair_one_fourteenth_eleven_fourteenth :
    IsSmoothExponentPair (1 / 14) (11 / 14) := by
  convert isSmoothExponentPair_one_sixth_two_third.processA using 1 <;> norm_num

/-- Classical exponent pair $(1/14, 11/14)$. -/
theorem isExponentPair_one_fourteenth_eleven_fourteenth : IsExponentPair (1 / 14) (11 / 14) :=
  isSmoothExponentPair_one_fourteenth_eleven_fourteenth.to_isExponentPair

/-- Classical smooth exponent pair $(2/7, 4/7) = B(1/14, 11/14)$. -/
theorem isSmoothExponentPair_two_sevenths_four_sevenths :
    IsSmoothExponentPair (2 / 7) (4 / 7) := by
  convert IsSmoothExponentPair.processB
    isSmoothExponentPair_one_fourteenth_eleven_fourteenth using 1 <;> norm_num

/-- Classical exponent pair $(2/7, 4/7)$. -/
theorem isExponentPair_two_sevenths_four_sevenths : IsExponentPair (2 / 7) (4 / 7) :=
  isSmoothExponentPair_two_sevenths_four_sevenths.to_isExponentPair

end ProcessB

/-! ### Section 2: Unified Analytic Number Theory API and Concrete Examples -/

section UnifiedAPI

/-- Unified Weyl--van der Corput differencing step on $(M_1, M_2]$ with shift parameter
$H \ge 1$. -/
theorem weyl_differencing_step {M₁ M₂ H : ℕ} {ξ : ℕ → ℂ} (hH : 1 ≤ H) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, ξ m‖ ^ 2 ≤
      (((M₂ - M₁ : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M₁ M₂, ‖ξ m‖ ^ 2 +
        (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / H) *
          ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M₁ (M₂ - h), ξ (m + h) * star (ξ m)).re :=
  norm_sum_Ioc_nat_sq_le_weylVanDerCorput hH

/-- Unified linear geometric exponential sum bound on `Finset.Ico a b` of width $b - a \le N$. -/
theorem linear_geom_sum_le {a b : ℤ} {N : ℕ} (hab : b - a ≤ N) (β c₀ : ℝ) :
    ‖∑ j ∈ Finset.Ico a b, stdExp (β * (j : ℝ) + c₀)‖ ≤
      if Real.distInt β = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * Real.distInt β)) := by
  simpa only [Real.linearExpBound_eq_of_distInt] using
    norm_sum_Ico_stdExp_linear_le_linearExpBound hab β c₀

/-- Unified Weyl inequality for degree-$d$ real polynomials ($d \ge 2$) under Dirichlet
rational approximation $|P_d - p / q| \le q^{-2}$. -/
theorem weyl_polynomial_inequality {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (P : ℝ[X]), P.natDegree ≤ d → ∀ (p : ℤ) (q : ℕ),
      1 ≤ q → Nat.Coprime p.natAbs q →
      |P.coeff d - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 → ∀ N : ℕ, 1 ≤ N →
      ‖∑ j ∈ Finset.Ico (0 : ℤ) N, stdExp (P.eval (j : ℝ))‖ ≤
        C * (N : ℝ) ^ (1 + ε) *
          (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ (d - 1)) :=
  PaperLib.Polynomial.exists_pos_norm_sum_stdExp_le_of_rat_approx hd hε

/-- Unified Kusmin--Landau first-derivative exponential sum bound. -/
theorem kusminLandau_firstDeriv {M N : ℕ} {φ : ℕ → ℝ} {k : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hrange : ∀ n ∈ Finset.Ico (M + 1) N,
      (k : ℝ) + θ ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ (k : ℝ) + 1 - θ)
    (hmono : (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → φ (n₁ + 1) - φ n₁ ≤ φ (n₂ + 1) - φ n₂) ∨
      (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → φ (n₂ + 1) - φ n₂ ≤ φ (n₁ + 1) - φ n₁)) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤ 1 + 1 / θ :=
  norm_sum_Ioc_stdExp_le_kusminLandau hθ0 hθ_half hrange hmono

/-- Unified van der Corput second-derivative test ($q = 0$). -/
theorem vanDerCorput_secondDeriv {M N L : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hLN : L ≤ N) (hlam : 0 < lam) (hα : 1 ≤ α)
    (hcd : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ)))
    (hderiv : ∀ t ∈ Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv 2 f t| ∧ |iteratedDeriv 2 f t| ≤ α * lam) :
    ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖ ≤
      28 * ((N : ℝ) * (α ^ 2 * lam) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
  simpa only [vdcRhs_zero_left] using
    norm_sum_Ioc_stdExp_le_vanDerCorput (q := 0) hLN hlam hα hcd hderiv

/-- Unified higher-derivative van der Corput $A$-process bound ($k = q + 2$). -/
theorem vanDerCorput_kthDeriv {q M N L : ℕ} {f : ℝ → ℝ} {lam α : ℝ}
    (hLN : L ≤ N) (hlam : 0 < lam) (hα : 1 ≤ α)
    (hcd : ContDiffOn ℝ ((q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ)))
    (hderiv : ∀ t ∈ Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ),
      lam ≤ |iteratedDeriv (q + 2) f t| ∧ |iteratedDeriv (q + 2) f t| ≤ α * lam) :
    ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (f n)‖ ≤ 28 * vdcRhs q N α lam :=
  norm_sum_Ioc_stdExp_le_vanDerCorput hLN hlam hα hcd hderiv

/-- Uniform van der Corput second-derivative bound for quadratic phases
$\gamma n^2 + \beta n + c_0$ with $\gamma \ne 0$. -/
theorem vanDerCorput_quadratic {M N L : ℕ} {γ β c₀ : ℝ} (hLN : L ≤ N) (hγ : γ ≠ 0) :
    ‖∑ n ∈ Finset.Ioc M (M + L), stdExp (γ * (n : ℝ) ^ 2 + β * (n : ℝ) + c₀)‖ ≤
      28 * ((N : ℝ) * (2 * |γ|) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (1 / 2 : ℝ) + (2 * |γ|) ^ (-(1 / 2 : ℝ))) :=
  norm_sum_Ioc_stdExp_quadratic_le hLN hγ

/-- Twisted CRT multiplicativity for integer-modulus Kloosterman sums. -/
theorem kloostermanSum_crt_twist {q₁ q₂ : ℕ} {qbar₂ qbar₁ : ℤ} (hcop : Nat.Coprime q₁ q₂)
    (h₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)]) (h₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)])
    (a b : ℤ) :
    Int.kloostermanSum a b (q₁ * q₂) =
      Int.kloostermanSum (a * qbar₂) (b * qbar₂) q₁ *
        Int.kloostermanSum (a * qbar₁) (b * qbar₁) q₂ :=
  Int.kloostermanSum_mul_of_coprime hcop h₁ h₂ a b

/-- Weil's sharp prime-modulus Kloosterman bound $|S(a, b; p)| \le 2\sqrt{p}$ when
$p \nmid \gcd(a, b)$. -/
theorem weil_kloosterman_prime_bound {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hab : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ‖Int.kloostermanSum a b p‖ ≤ 2 * Real.sqrt p :=
  Int.norm_kloostermanSum_prime_le_of_not_dvd hp hab

/-- Estermann's composite Kloosterman bound
$|S(a, b; q)| \le d(q) \gcd(a, b, q)^{1/2} q^{1/2}$ for all $q \ge 1$. -/
theorem estermann_kloosterman_composite_bound {q : ℕ} (hq : 1 ≤ q) (a b : ℤ) :
    ‖Int.kloostermanSum a b q‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd a b) q) * Real.sqrt q :=
  Int.norm_kloostermanSum_le_card_divisors hq a b

/-- Exact binary-modulus Kloosterman evaluation $S(1, 1; 2) = 1$. -/
theorem kloostermanSum_one_one_two : Int.kloostermanSum 1 1 2 = 1 := by
  rw [Int.kloostermanSum_eq_sum, show (Finset.univ : Finset (ZMod 2)ˣ) = {1} by decide,
    Finset.sum_singleton]
  simp [show (1 : ZMod 2) + 1 = 0 by decide, ZMod.stdExpChar_zero]

/-- Exact prime-modulus Ramanujan evaluation $S(a, 0; p) = -1$ for $p \nmid a$. -/
theorem kloostermanSum_zero_right_prime_of_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    Int.kloostermanSum a 0 p = -1 := by
  have h := Int.kloostermanSum_zero_right_prime_pow_eq hp le_rfl a
  simp only [pow_one, Nat.sub_self, pow_zero, one_dvd, ↓reduceIte] at h
  rwa [ite_eq_right_iff.mpr fun hd ↦ absurd hd fun hd' ↦ ha (Int.natCast_dvd.mpr hd')] at h

private lemma norm_one_add_stdExp_quarter : ‖(1 : ℂ) + stdExp (1 / 4 : ℝ)‖ = Real.sqrt 2 := by
  rw [show stdExp (1 / 4 : ℝ) = Complex.I by
    rw [stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
      ↑Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]]
  have hn := Complex.norm_add_mul_I 1 1; norm_num at hn; simpa using hn

-- Concrete quadratic exponential sum and dyadic Kloosterman sharpness checks.
example : ‖∑ n ∈ Finset.Ioc (0 : ℕ) 2, stdExp ((1 / 4 : ℝ) * (n : ℝ) ^ 2)‖ = Real.sqrt 2 := by
  rw [show Finset.Ioc (0 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    show (1 / 4 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 = (1 / 4 : ℝ) by norm_num,
    show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 = ((1 : ℤ) : ℝ) by norm_num, stdExp_intCast, add_comm]
  exact norm_one_add_stdExp_quarter

example : ‖∑ j ∈ Finset.Ico (0 : ℤ) 2,
    stdExp ((Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2).eval (j : ℝ))‖ = Real.sqrt 2 := by
  rw [show Finset.Ico (0 : ℤ) 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Int.cast_zero, zero_pow two_ne_zero, mul_zero, stdExp_zero, Int.cast_one, one_pow, mul_one]
  exact norm_one_add_stdExp_quarter

example : (16 : ℝ) < ‖Int.kloostermanSum 1 9 64‖ :=
  Int.sixteen_lt_norm_kloostermanSum_one_nine_sixtyFour

end UnifiedAPI

end PaperLib.NumberTheory.ExponentialSum

end
