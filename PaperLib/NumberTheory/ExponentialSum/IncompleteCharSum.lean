/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.ExponentialSum.PerelmuterSum

/-!
# Incomplete Multiplicative Character and Legendre Symbol Sums

This module establishes, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), incomplete multiplicative character sum bounds over arbitrary finite arithmetic
progressions in $\mathbb{Z}/p\mathbb{Z}$ and the Mauduit--S\'ark\"ozy (1997) incomplete Legendre
symbol product bound on intervals, deduced from the Weil--Perelmuter mixed character sum bound and
the prime-modulus discrete Fourier $L^1$ bound.

## Main results

* `ZMod.norm_sum_arithProgression_mulChar_prod_add_le`: incomplete multiplicative character sum
  bound $\bigl\|\sum_{x \in I} \chi\bigl(\prod_{a \in A}(x + a)\bigr)\bigr\|
  \le 3 |A| \sqrt{p} \log p$ for nontrivial $\chi$, any finite arithmetic progression
  $I \subseteq \mathbb{Z}/p\mathbb{Z}$, and any nonempty $A \subseteq \mathbb{Z}/p\mathbb{Z}$.
* `ZMod.abs_sum_arithProgression_quadraticChar_prod_add_le`: real-valued specialization to
  `quadraticChar (ZMod p)` for primes $p \ge 3$.
* `ZMod.abs_sum_range_legendreSym_prod_finset_le`,
  `ZMod.abs_sum_range_legendreSym_prod_finset_le_nine`: incomplete Legendre symbol product bound
  over initial intervals $[0, W) \cap \mathbb{N}$ ($W \le p$) and nonempty $S \subseteq [0, p)$.
* `ZMod.abs_sum_range_legendreSym_prod_shift_le`,
  `ZMod.abs_sum_range_legendreSym_prod_shift_le_nine`: Mauduit--S\'ark\"ozy incomplete Legendre
  symbol product bound for shifts $0 < d_0 < \dots < d_{k-1} < p$ and $1 \le t \le p - d_i$.
* `ZMod.nonvacuity_incomplete_mulChar_mod_five`, `ZMod.nonvacuity_incomplete_legendreSym_mod_five`:
  concrete non-vacuity witnesses at $p = 5$.
* `ZMod.counterexample_incomplete_mulChar_empty_set`,
  `ZMod.counterexample_legendreSym_empty_set`, `ZMod.counterexample_legendreSym_shift_zero`,
  `ZMod.counterexample_quadraticChar_two`,
  `ZMod.exists_prime_counterexample_trivial_mulChar_arithProgression`: sharpness and
  hypothesis-necessity counterexamples.

## References

* M. Z. Garaev, F. Luca, and I. E. Shparlinski, *Character sums and congruences with $n!$*,
  Trans. Amer. Math. Soc. 356 (2004), 5089--5102, `doi:10.1090/s0002-9947-04-03612-8`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511525926`.
* C. Mauduit and A. S\'ark\"ozy, *On finite pseudorandom binary sequences I: Measure of
  pseudorandomness, the Legendre symbol*, Acta Arith. 82 (1997), no. 4, 365--377,
  `doi:10.4064/aa-82-4-365-377`.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in Math.,
  vol. 536, Springer, 1976, `doi:10.1007/bfb0080437`.
* A. Weil, *On some exponential sums*, Proc. Natl. Acad. Sci. USA 34 (1948), no. 5, 204--207,
  `doi:10.1073/pnas.34.5.204`.

## Tags

multiplicative character, incomplete character sum, Legendre symbol, arithmetic progression,
Mauduit--Sarkozy
-/

public section

open Finset
open scoped BigOperators

namespace ZMod

section IncompleteBounds

variable {p : ℕ} [Fact p.Prime]

private lemma fourier_sum_subset_eq {f : ZMod p → ℂ} (I : Finset (ZMod p)) :
    (p : ℂ) * ∑ x ∈ I, f x =
      ∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
        ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ) := by
  have h1d : ∀ x : ZMod p,
      (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * (stdAddChar (ξ * x) : ℂ)) =
        if x ∈ I then (p : ℂ) else 0 := fun x ↦ by
    simp_rw [indicatorFourierSum_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ I,
        (∑ ξ : ZMod p, (stdAddChar (-ξ * u) : ℂ) * (stdAddChar (ξ * x) : ℂ)) =
          if u = x then (p : ℂ) else 0 := fun u _ ↦ by
      have hchar : ∀ ξ : ZMod p,
          (stdAddChar (-ξ * u) : ℂ) * (stdAddChar (ξ * x) : ℂ) =
            (stdAddChar (ξ * (x - u)) : ℂ) := fun ξ ↦ by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp_rw [hchar, sum_stdAddChar_mul_right, sub_eq_zero, eq_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  calc (p : ℂ) * ∑ x ∈ I, f x
      = ∑ x ∈ I, (p : ℂ) * f x := Finset.mul_sum _ _ _
    _ = ∑ x : ZMod p, (if x ∈ I then (p : ℂ) else 0) * f x := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ x : ZMod p,
          (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * (stdAddChar (ξ * x) : ℂ)) * f x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [h1d x]
    _ = ∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
          ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Incomplete Arithmetic-Progression Multiplicative Character Sum Bound**: for any prime $p$,
nontrivial multiplicative character $\chi$ on $\mathbb{Z}/p\mathbb{Z}$, arithmetic progression
$I \subseteq \mathbb{Z}/p\mathbb{Z}$, and nonempty subset $A \subseteq \mathbb{Z}/p\mathbb{Z}$,
$\bigl\|\sum_{x \in I} \chi\bigl(\prod_{a \in A} (x + a)\bigr)\bigr\|
\le 3 |A| \sqrt{p} \log p$. -/
theorem norm_sum_arithProgression_mulChar_prod_add_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {I : Finset (ZMod p)} (hI : I.IsArithProgression)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ‖∑ x ∈ I, χ (∏ a ∈ A, (x + a))‖ ≤ 3 * (A.card : ℝ) * Real.sqrt p * Real.log p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let f : ZMod p → ℂ := fun x ↦ χ (∏ a ∈ A, (x + a))
  have hmul : (p : ℝ) * ‖∑ x ∈ I, f x‖ ≤
      (3 * (p : ℝ) * Real.log p) * ((A.card : ℝ) * Real.sqrt p) := by
    have hnorm_eq : (p : ℝ) * ‖∑ x ∈ I, f x‖ = ‖(p : ℂ) * ∑ x ∈ I, f x‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hnorm_eq, fourier_sum_subset_eq I]
    calc ‖∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
            ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ)‖
        ≤ ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ *
            ‖∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ * ((A.card : ℝ) * Real.sqrt p) :=
          Finset.sum_le_sum fun ξ _ ↦
            mul_le_mul_of_nonneg_left
              (norm_sum_mulChar_prod_add_mul_stdAddChar_le hχ ξ hA) (norm_nonneg _)
      _ = (∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖) * ((A.card : ℝ) * Real.sqrt p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * (p : ℝ) * Real.log p) * ((A.card : ℝ) * Real.sqrt p) := by
          have hl1 : ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ ≤ 3 * (p : ℝ) * Real.log p :=
            (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun ξ ↦ ‖indicatorFourierSum I ξ‖)).trans_le
              (sum_norm_indicatorFourierSum_le hI)
          exact mul_le_mul_of_nonneg_right hl1 (by positivity)
  have hdiv : (p : ℝ) * ‖∑ x ∈ I, f x‖ ≤
      (p : ℝ) * (3 * (A.card : ℝ) * Real.sqrt p * Real.log p) := by linarith
  exact le_of_mul_le_mul_left hdiv hp_pos

/-- **Incomplete Arithmetic-Progression Quadratic Character Sum Bound**: for an odd prime $p \ge 3$,
finite arithmetic progression $I \subseteq \mathbb{Z}/p\mathbb{Z}$, and nonempty subset
$A \subseteq \mathbb{Z}/p\mathbb{Z}$,
$\bigl|\sum_{x \in I} \chi_2\bigl(\prod_{a \in A} (x + a)\bigr)\bigr|
\le 3 |A| \sqrt{p} \log p$ ($\chi_2$ the quadratic character on $\mathbb{Z}/p\mathbb{Z}$). -/
theorem abs_sum_arithProgression_quadraticChar_prod_add_le (hp3 : 3 ≤ p)
    {I : Finset (ZMod p)} (hI : I.IsArithProgression)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    |∑ x ∈ I, (quadraticChar (ZMod p) (∏ a ∈ A, (x + a)) : ℝ)| ≤
      3 * (A.card : ℝ) * Real.sqrt p * Real.log p := by
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; omega
  have hχ : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hrc
    intro h1
    have hval := congrArg (fun ψ : MulChar (ZMod p) ℂ ↦ ψ (a : ZMod p)) h1
    simp only [χ, MulChar.ringHomComp_apply, eq_intCast, ha, Int.cast_neg, Int.cast_one,
      MulChar.one_apply_coe] at hval
    norm_num at hval
  have hsum_cast :
      (∑ x ∈ I, χ (∏ a ∈ A, (x + a))) =
        ((∑ x ∈ I, (quadraticChar (ZMod p) (∏ a ∈ A, (x + a)) : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [χ]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hsum_cast]
  exact norm_sum_arithProgression_mulChar_prod_add_le hχ hI hA

/-- **Incomplete Interval Legendre Symbol Product Bound (Finite-Set Form)**: for any odd prime
$p \ge 3$, $W \le p$, and nonempty $S \subseteq [0, p) \cap \mathbb{N}$,
$\bigl|\sum_{0 \le x < W} \prod_{i \in S} \bigl(\frac{x + i}{p}\bigr)\bigr|
\le 3 |S| \sqrt{p} \log p$. -/
theorem abs_sum_range_legendreSym_prod_finset_le (hp3 : 3 ≤ p) {W : ℕ} (hW : W ≤ p)
    {S : Finset ℕ} (hS : S.Nonempty) (hS_lt : ∀ a ∈ S, a < p) :
    |∑ x ∈ Finset.range W, ∏ i ∈ S, (legendreSym p ((x : ℤ) + (i : ℤ)) : ℝ)| ≤
      3 * (S.card : ℝ) * Real.sqrt p * Real.log p := by
  have hinj_W : Set.InjOn (fun x : ℕ ↦ (x : ZMod p)) (Finset.range W) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hx₁ hx₂
    dsimp only at heq
    rw [← ZMod.val_natCast_of_lt (lt_of_lt_of_le hx₁ hW),
      ← ZMod.val_natCast_of_lt (lt_of_lt_of_le hx₂ hW), heq]
  have hinj_S : Set.InjOn (fun a : ℕ ↦ (a : ZMod p)) S := by
    intro a₁ ha₁ a₂ ha₂ heq
    dsimp only at heq
    rw [← ZMod.val_natCast_of_lt (hS_lt a₁ ha₁), ← ZMod.val_natCast_of_lt (hS_lt a₂ ha₂), heq]
  set I : Finset (ZMod p) := (Finset.range W).image (fun x : ℕ ↦ (x : ZMod p))
  set A : Finset (ZMod p) := S.image (fun a : ℕ ↦ (a : ZMod p))
  have hI_ap : I.IsArithProgression := by
    have hI_eq : I = (Finset.range W).image (fun x : ℕ ↦ (0 : ZMod p) + x • (1 : ZMod p)) := by
      simp [I]
    rw [hI_eq]
    exact Finset.isArithProgression_image_range 0 1 W
  have hA_ne : A.Nonempty := hS.image _
  have hA_card : A.card = S.card := Finset.card_image_of_injOn hinj_S
  have hsum_eq :
      (∑ x ∈ Finset.range W, ∏ i ∈ S, (legendreSym p ((x : ℤ) + (i : ℤ)) : ℝ)) =
        ∑ x ∈ I, (quadraticChar (ZMod p) (∏ a ∈ A, (x + a)) : ℝ) := by
    have hprod_eq : ∀ x : ℕ,
        (∏ i ∈ S, (legendreSym p ((x : ℤ) + (i : ℤ)) : ℝ)) =
          (quadraticChar (ZMod p) (∏ a ∈ A, ((x : ZMod p) + a)) : ℝ) := fun x ↦ by
      have h1 : (∏ i ∈ S, (legendreSym p ((x : ℤ) + (i : ℤ)) : ℝ)) =
          ((∏ i ∈ S, quadraticChar (ZMod p) ((x : ZMod p) + (i : ZMod p)) : ℤ) : ℝ) := by
        rw [Int.cast_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change (quadraticChar (ZMod p) (((x : ℤ) + (i : ℤ) : ℤ) : ZMod p) : ℝ) = _
        push_cast
        rfl
      have hprod_zmod :
          (∏ i ∈ S, quadraticChar (ZMod p) ((x : ZMod p) + (i : ZMod p))) =
            quadraticChar (ZMod p) (∏ a ∈ A, ((x : ZMod p) + a)) := by
        rw [← map_prod (quadraticChar (ZMod p)) (fun i : ℕ ↦ (x : ZMod p) + (i : ZMod p)) S,
          ← Finset.prod_image hinj_S]
      rw [h1, hprod_zmod]
    rw [Finset.sum_congr rfl fun x _ ↦ hprod_eq x]
    exact (Finset.sum_image
      (f := fun y : ZMod p ↦ (quadraticChar (ZMod p) (∏ a ∈ A, (y + a)) : ℝ)) hinj_W).symm
  rw [hsum_eq, ← hA_card]
  exact abs_sum_arithProgression_quadraticChar_prod_add_le hp3 hI_ap hA_ne

/-- Weakened $9 |S| \sqrt{p} \log p$ corollary of `ZMod.abs_sum_range_legendreSym_prod_finset_le`,
matching the classical constant in Mauduit--S\'ark\"ozy. -/
theorem abs_sum_range_legendreSym_prod_finset_le_nine (hp3 : 3 ≤ p) {W : ℕ} (hW : W ≤ p)
    {S : Finset ℕ} (hS : S.Nonempty) (hS_lt : ∀ a ∈ S, a < p) :
    |∑ x ∈ Finset.range W, ∏ i ∈ S, (legendreSym p ((x : ℤ) + (i : ℤ)) : ℝ)| ≤
      9 * (S.card : ℝ) * Real.sqrt p * Real.log p := by
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have h3 := abs_sum_range_legendreSym_prod_finset_le hp3 hW hS hS_lt
  have hnonneg : 0 ≤ (S.card : ℝ) * Real.sqrt p * Real.log p := by positivity
  linarith

/-- **Mauduit--S\'ark\"ozy Incomplete Legendre Symbol Product Bound** (sharp constant $3$): for
every prime $p$, $k \ge 1$, strictly increasing integer shifts $0 < d_0 < \dots < d_{k-1} < p$,
and $t \ge 1$ satisfying $t \le p - d_i$ for all $i$,
$\bigl|\sum_{n = 0}^{t - 1} \prod_{i = 0}^{k - 1} \bigl(\frac{n + d_i}{p}\bigr)\bigr|
\le 3 k \sqrt{p} \log p$. -/
theorem abs_sum_range_legendreSym_prod_shift_le {k : ℕ} (hk : 1 ≤ k)
    {d : Fin k → ℤ} (hd_mono : StrictMono d) (hd_pos : ∀ i, 0 < d i)
    (hd_lt : ∀ i, d i < p) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : ∀ i, (t : ℤ) ≤ p - d i) :
    |∑ n ∈ Finset.range t, ∏ i : Fin k, (legendreSym p ((n : ℤ) + d i) : ℝ)| ≤
      3 * (k : ℝ) * Real.sqrt p * Real.log p := by
  have hp : p.Prime := Fact.out
  rcases eq_or_lt_of_le hp.two_le with hp2 | hp3
  · subst hp2
    have hk1 : k = 1 := by
      by_contra hne
      have hlt : (⟨0, hk⟩ : Fin k) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
      have h01 := hd_mono hlt
      have hp0 := hd_pos ⟨0, hk⟩
      have hl0 := hd_lt ⟨0, hk⟩
      have hp1 := hd_pos ⟨1, by omega⟩
      have hl1 := hd_lt ⟨1, by omega⟩
      omega
    subst hk1
    have hd0 : d 0 = 1 := by
      have hp0 := hd_pos 0
      have hl0 := hd_lt 0
      omega
    have ht_eq : t = 1 := by
      have ht0 := ht2 0
      omega
    subst ht_eq
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
      Fin.prod_univ_one, hd0, legendreSym.at_one, Int.cast_one, abs_one, Nat.cast_one, mul_one,
      Nat.cast_ofNat]
    have hlog2 : 1 ≤ 3 * Real.log 2 := by
      have h1 : 1 ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      linarith
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  · have ht_le : t ≤ p := by
      have hp0 := hd_pos ⟨0, hk⟩
      have ht0 := ht2 ⟨0, hk⟩
      omega
    have hinj : Function.Injective (fun i : Fin k ↦ (d i).toNat) := fun i j hij ↦ by
      have hi : ((d i).toNat : ℤ) = d i := Int.toNat_of_nonneg (hd_pos i).le
      have hj : ((d j).toNat : ℤ) = d j := Int.toNat_of_nonneg (hd_pos j).le
      exact hd_mono.injective (hi.symm.trans ((congrArg Nat.cast hij).trans hj))
    set S : Finset ℕ := Finset.univ.image (fun i : Fin k ↦ (d i).toNat)
    have hS_ne : S.Nonempty := ⟨(d ⟨0, hk⟩).toNat, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hS_lt : ∀ a ∈ S, a < p := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      have hpi := hd_pos i
      have hli := hd_lt i
      omega
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsum_eq :
        (∑ n ∈ Finset.range t, ∏ i : Fin k, (legendreSym p ((n : ℤ) + d i) : ℝ)) =
          ∑ n ∈ Finset.range t, ∏ a ∈ S, (legendreSym p ((n : ℤ) + (a : ℤ)) : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.prod_image (fun i _ j _ h ↦ hinj h)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Int.toNat_of_nonneg (hd_pos i).le]
    rw [hsum_eq, ← hS_card]
    exact abs_sum_range_legendreSym_prod_finset_le hp3 ht_le hS_ne hS_lt

/-- **Mauduit--S\'ark\"ozy Incomplete Legendre Symbol Product Bound** (classical constant $9$):
weakened $9 k \sqrt{p} \log p$ corollary of `ZMod.abs_sum_range_legendreSym_prod_shift_le`. -/
theorem abs_sum_range_legendreSym_prod_shift_le_nine {k : ℕ} (hk : 1 ≤ k)
    {d : Fin k → ℤ} (hd_mono : StrictMono d) (hd_pos : ∀ i, 0 < d i)
    (hd_lt : ∀ i, d i < p) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : ∀ i, (t : ℤ) ≤ p - d i) :
    |∑ n ∈ Finset.range t, ∏ i : Fin k, (legendreSym p ((n : ℤ) + d i) : ℝ)| ≤
      9 * (k : ℝ) * Real.sqrt p * Real.log p := by
  have hp : p.Prime := Fact.out
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have h3 := abs_sum_range_legendreSym_prod_shift_le hk hd_mono hd_pos hd_lt ht1 ht2
  have hnonneg : 0 ≤ (k : ℝ) * Real.sqrt p * Real.log p := by positivity
  linarith

end IncompleteBounds

section Witnesses

private lemma not_isSquare_two_zmod_five : ¬ IsSquare ((2 : ℤ) : ZMod 5) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> exact absurd hx (by decide)

private lemma not_isSquare_three_zmod_five : ¬ IsSquare ((3 : ℤ) : ZMod 5) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> exact absurd hx (by decide)

/-- **Non-vacuity witness (`p = 5`) for `norm_sum_arithProgression_mulChar_prod_add_le`**:
exhibits a nontrivial multiplicative character $\chi$ on $\mathbb{Z}/5\mathbb{Z}$, a finite
arithmetic progression $I = \{0, 1, 2\}$, and a nonempty shift set $A = \{1, 2\}$ satisfying all
hypotheses and the stated incomplete bound. -/
theorem nonvacuity_incomplete_mulChar_mod_five :
    ∃ (χ : MulChar (ZMod 5) ℂ) (I A : Finset (ZMod 5)),
      χ ≠ 1 ∧ I.IsArithProgression ∧ I.card = 3 ∧ A.Nonempty ∧ A.card = 2 ∧
      ‖∑ x ∈ I, χ (∏ a ∈ A, (x + a))‖ ≤ 3 * (A.card : ℝ) * Real.sqrt 5 * Real.log 5 := by
  have hI_card :
      ((Finset.range 3).image (fun k : ℕ ↦ (0 : ZMod 5) + k • (1 : ZMod 5))).card = 3 := by
    decide
  have hA_card : ({1, 2} : Finset (ZMod 5)).card = 2 := Finset.card_pair (by decide)
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ, hχ, _, _⟩ := nonvacuity_witness_mod_five
  let I : Finset (ZMod 5) := (Finset.range 3).image (fun k : ℕ ↦ (0 : ZMod 5) + k • (1 : ZMod 5))
  let A : Finset (ZMod 5) := {1, 2}
  have hI_ap : I.IsArithProgression := Finset.isArithProgression_image_range 0 1 3
  have hA_ne : A.Nonempty := ⟨1, by simp [A]⟩
  exact ⟨χ, I, A, hχ, hI_ap, hI_card, hA_ne, hA_card,
    norm_sum_arithProgression_mulChar_prod_add_le hχ hI_ap hA_ne⟩

/-- **Non-vacuity witness (`p = 5`, `k = 2`, `d = ![1, 2]`, `t = 2`) for
`abs_sum_range_legendreSym_prod_shift_le`**: verifies every hypothesis of the Mauduit--S\'ark\"ozy
bound at $p = 5$, evaluates the exact character sum to $0$ (by cancellation of $-1$ and $+1$),
and confirms the bound. -/
theorem nonvacuity_incomplete_legendreSym_mod_five :
    ∃ (_ : Fact (Nat.Prime 5)),
      let d : Fin 2 → ℤ := ![1, 2]
      1 ≤ 2 ∧ StrictMono d ∧ (∀ i, 0 < d i) ∧ (∀ i, d i < 5) ∧
        1 ≤ 2 ∧ (∀ i, (2 : ℤ) ≤ 5 - d i) ∧
        (∑ n ∈ Finset.range 2, ∏ i : Fin 2, (legendreSym 5 ((n : ℤ) + d i) : ℝ)) = 0 ∧
        |∑ n ∈ Finset.range 2, ∏ i : Fin 2, (legendreSym 5 ((n : ℤ) + d i) : ℝ)| ≤
          3 * (2 : ℝ) * Real.sqrt 5 * Real.log 5 := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d : Fin 2 → ℤ := ![1, 2]
  have hd_mono : StrictMono d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> simp [d]
  have hd_lt : ∀ i, d i < 5 := fun i ↦ by fin_cases i <;> simp [d]
  have ht2 : ∀ i, (2 : ℤ) ≤ 5 - d i := fun i ↦ by fin_cases i <;> simp [d]
  have hsum : (∑ n ∈ Finset.range 2, ∏ i : Fin 2, (legendreSym 5 ((n : ℤ) + d i) : ℝ)) = 0 := by
    have htwo : legendreSym 5 2 = -1 :=
      (legendreSym.eq_neg_one_iff 5).mpr not_isSquare_two_zmod_five
    have hthree : legendreSym 5 3 = -1 :=
      (legendreSym.eq_neg_one_iff 5).mpr not_isSquare_three_zmod_five
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, Fin.prod_univ_two, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.reduceAdd]
    rw [legendreSym.at_one 5, htwo, hthree]
    norm_num
  refine ⟨h5, by omega, hd_mono, hd_pos, hd_lt, by omega, ht2, hsum, ?_⟩
  exact abs_sum_range_legendreSym_prod_shift_le (p := 5) (by omega) hd_mono hd_pos hd_lt
    (by omega) ht2

/-- **Necessity of `A.Nonempty`**: when $A = \emptyset$ and $I = \{0\}$ in $\mathbb{Z}/p\mathbb{Z}$,
the empty product evaluates to $1$, giving sum norm $1 > 0 = 3 |\emptyset| \sqrt{p} \log p$. -/
theorem counterexample_incomplete_mulChar_empty_set {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) :
    ({0} : Finset (ZMod p)).IsArithProgression ∧
      3 * ((∅ : Finset (ZMod p)).card : ℝ) * Real.sqrt p * Real.log p <
        ‖∑ x ∈ ({0} : Finset (ZMod p)), χ (∏ a ∈ (∅ : Finset (ZMod p)), (x + a))‖ := by
  refine ⟨Finset.isArithProgression_singleton 0, ?_⟩
  simp

/-- **Necessity of `S.Nonempty`**: when $S = \emptyset$ and $W = 1$, the empty product equals $1$,
so the sum has absolute value $1 > 0 = 3 |\emptyset| \sqrt{p} \log p$. -/
theorem counterexample_legendreSym_empty_set {p : ℕ} [Fact p.Prime] :
    1 ≤ p ∧
      3 * ((∅ : Finset ℕ).card : ℝ) * Real.sqrt p * Real.log p <
        |∑ x ∈ Finset.range 1, ∏ i ∈ (∅ : Finset ℕ), (legendreSym p ((x : ℤ) + (i : ℤ)) : ℝ)| := by
  refine ⟨(Fact.out : p.Prime).one_le, ?_⟩
  simp

/-- **Necessity of `1 ≤ k`**: when $k = 0$ and $t = 1$, the empty product over `Fin 0` equals $1$,
so the sum has absolute value $1 > 0 = 3 \cdot 0 \cdot \sqrt{p} \log p$. -/
theorem counterexample_legendreSym_shift_zero {p : ℕ} [Fact p.Prime] (d : Fin 0 → ℤ) :
    3 * ((0 : ℕ) : ℝ) * Real.sqrt p * Real.log p <
      |∑ n ∈ Finset.range 1, ∏ i : Fin 0, (legendreSym p ((n : ℤ) + d i) : ℝ)| := by
  simp

/-- **Triviality of `quadraticChar (ZMod 2)`**: at $p = 2$, the quadratic character on
$\mathbb{Z}/2\mathbb{Z}$ equals the trivial character $1$, explaining why $p \ge 3$ is required to
invoke nontrivial multiplicative character bounds. -/
theorem counterexample_quadraticChar_two :
    quadraticChar (ZMod 2) = 1 := by
  ext u
  have hv : (u : ZMod 2).val = 1 := by
    have hlt := (u : ZMod 2).val_lt
    have hne : (u : ZMod 2).val ≠ 0 := (ZMod.val_ne_zero (u : ZMod 2)).mpr (Units.ne_zero u)
    omega
  have hu : (u : ZMod 2) = 1 := by
    rw [← ZMod.natCast_zmod_val (u : ZMod 2), hv]
    rfl
  rw [hu, MulChar.map_one, MulChar.one_apply isUnit_one]

/-- **Necessity of `χ ≠ 1`**: there exists a prime $p$, an arithmetic progression
$I \subseteq \mathbb{Z}/p\mathbb{Z}$, and a nonempty shift set $A \subseteq \mathbb{Z}/p\mathbb{Z}$
such that for the trivial character $\chi = 1$,
$\bigl\|\sum_{x \in I} 1\bigl(\prod_{a \in A}(x + a)\bigr)\bigr\|
= p - 1 > 3 |A| \sqrt{p} \log p$. -/
theorem exists_prime_counterexample_trivial_mulChar_arithProgression :
    ∃ (p : ℕ) (_ : Fact p.Prime) (I A : Finset (ZMod p)),
      I.IsArithProgression ∧ A.Nonempty ∧
      3 * (A.card : ℝ) * Real.sqrt p * Real.log p <
        ‖∑ x ∈ I, (1 : MulChar (ZMod p) ℂ) (∏ a ∈ A, (x + a))‖ := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes 28561
  have _ : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, inferInstance, Finset.univ, {0}, Finset.isArithProgression_univ_zmod p,
    ⟨0, Finset.mem_singleton_self 0⟩, ?_⟩
  have hsum_eq :
      (∑ x : ZMod p, (1 : MulChar (ZMod p) ℂ) (∏ a ∈ ({0} : Finset (ZMod p)), (x + a))) =
        ((p - 1 : ℕ) : ℂ) := by
    have h0 := sum_one_mulChar_singleton_zero_eq (p := p)
    simpa only [Finset.prod_singleton, add_zero, sub_zero] using h0
  rw [hsum_eq, Complex.norm_natCast, Finset.card_singleton, Nat.cast_one, mul_one,
    Nat.cast_sub hp_prime.one_le, Nat.cast_one]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  set u : ℝ := (p : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hp_pos _
  have hu4 : u ^ 4 = p := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hu_ge : (13 : ℝ) ≤ u :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hu_pos.le (by rw [hu4]; exact_mod_cast hp_ge)
  have hlog_le : Real.log p ≤ 4 * (u - 1) := by
    rw [← hu4, Real.log_pow, Nat.cast_ofNat]
    have hlog_u := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hsqrt_eq : Real.sqrt p = u ^ 2 := by
    rw [← hu4, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg u)]
  rw [hsqrt_eq]
  have hbound : 3 * u ^ 2 * Real.log p ≤ 12 * u ^ 2 * (u - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le (show (0 : ℝ) ≤ 3 * u ^ 2 by positivity)
    linarith
  have hquad : (25 : ℝ) ≤ u * (u - 12) + 12 := by nlinarith
  have : (169 : ℝ) ≤ u ^ 2 := by nlinarith
  have hpoly : 12 * u ^ 2 * (u - 1) < u ^ 4 - 1 := by
    have : u ^ 4 - 1 - 12 * u ^ 2 * (u - 1) = u ^ 2 * (u * (u - 12) + 12) - 1 := by ring
    have hpos : (1 : ℝ) < u ^ 2 * (u * (u - 12) + 12) := by nlinarith
    linarith
  linarith

end Witnesses

end ZMod
