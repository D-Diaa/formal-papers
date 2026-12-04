module

public import PaperLib.NumberTheory.Analytic.MoebiusDirichletSum.DavenportVaughan
public import PaperLib.NumberTheory.Analytic.VaughanIdentity
public import PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam
public import PaperLib.NumberTheory.Sieve.BarbanDavenportHalberstam
public import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
public import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
public import PaperLib.NumberTheory.Sieve.MultiplicativeLargeSieve

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Vaughan's Identity for Möbius, Barban–Davenport–Halberstam, and Bombieri–Vinogradov Bridges

This module develops foundational analytic number theory results in sieve theory under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), extending `VaughanIdentity`,
`DavenportVaughan`, `MultiplicativeLargeSieve`, `BarbanDavenportHalberstam`,
`FullBombieriVinogradov`, `LogIntegralEquidistribution`, and `BoundedPrimeGaps.ElliottHalberstam`:

- **Vaughan's identity for $\mu$ and Type II large sieve (`ArithmeticFunction`, `LargeSieve`)**:
  re-exported pointwise Dirichlet-ring identity `ArithmeticFunction.moebius_eq_vaughan_decomp`,
  summatory decomposition `ArithmeticFunction.sum_Icc_moebius_mul_vaughan`, and bilinear
  Type II multiplicative large sieve estimates `LargeSieve.bilinear_multiplicative_large_sieve` and
  `LargeSieve.vaughan_typeII_large_sieve`.
- **Barban–Davenport–Halberstam re-export
  (`PaperLib.NumberTheory.Sieve.BarbanDavenportHalberstam`)**: publicly re-exported
  character-orthogonality Parseval identity `Chebyshev.psiIntMod_parseval_units` and unconditional
  mean-square bounds `Chebyshev.exists_barban_davenport_halberstam_psiIntMod` and
  `Chebyshev.exists_barban_davenport_halberstam_thetaIntMod`.
- **Bombieri–Vinogradov and Elliott–Halberstam bridges (`Chebyshev`, `Nat`, `Sieve`)**:
  negative-log-power wrapper `Chebyshev.exists_bombieri_vinogradov_psiIntMod_bound`, interval
  supremum discrepancy `Chebyshev.maxThetaModErrorInterval` with its full API and
  `Chebyshev.exists_bombieri_vinogradov_thetaIntMod`, unconditional prime distribution level
  `Nat.hasPrimeDistributionLevel_of_lt_half` for all $\theta < 1 / 2$, and full equivalence
  `Sieve.elliottHalberstamConjecture_iff_nat` connecting `ElliottHalberstamConjecture` and
  `Nat.ElliottHalberstamConjecture`.

## Main declarations

- `ArithmeticFunction.vaughanWeightB_of_gt_eq_neg_sum_le`,
  `ArithmeticFunction.sum_Icc_moebius_mul_vaughan`: coefficient bounds and summatory Vaughan
  decompositions for $\mu$ (built on `DavenportVaughan`'s
  `ArithmeticFunction.moebius_eq_vaughan_decomp`).
- `LargeSieve.bilinear_multiplicative_large_sieve`, `LargeSieve.vaughan_typeII_large_sieve`:
  dyadic bilinear character large sieve wrappers for general and Vaughan Type II weights.
- `Chebyshev.maxThetaModErrorInterval`, `Chebyshev.exists_bombieri_vinogradov_psiIntMod_bound`,
  `Chebyshev.exists_bombieri_vinogradov_thetaIntMod`,
  `Chebyshev.exists_bombieri_vinogradov_thetaIntMod_bound`: interval Bombieri–Vinogradov
  estimates.
- `Nat.elliottHalberstamAt_imp_hasPrimeDistributionLevel`,
  `Nat.hasPrimeDistributionLevel_of_lt_half`,
  `Nat.HasPrimeDistributionLevel.elliottHalberstamAt_of_lt`,
  `Sieve.elliottHalberstamConjecture_iff_nat`: unconditional $\theta < 1 / 2$ distribution level,
  sharpness witness at $\theta = 1$, and equivalence between the Chebyshev and
  logarithmic-integral Elliott–Halberstam predicates.
-/

public section

open Finset
open scoped DirichletCharacter

private lemma sum_Ioc_int_eq_nat {γ : Type*} [AddCommMonoid γ] (A B : ℕ) (g : ℕ → γ)
    (gZ : ℤ → γ) (hg : ∀ n ∈ Finset.Ioc A (A + B), gZ (n : ℤ) = g n) :
    (∑ n ∈ Finset.Ioc (A : ℤ) ((A : ℤ) + (B : ℕ)), gZ n) = ∑ n ∈ Finset.Ioc A (A + B), g n :=
  Finset.sum_bij (fun n _ ↦ n.toNat)
    (fun _ hn ↦ by rcases mem_Ioc.mp hn with ⟨_, _⟩; exact mem_Ioc.mpr ⟨by omega, by omega⟩)
    (fun _ h₁ _ h₂ _ ↦ by have := (mem_Ioc.mp h₁).1; have := (mem_Ioc.mp h₂).1; omega)
    (fun m hm ↦ by
      rcases mem_Ioc.mp hm with ⟨_, _⟩
      exact ⟨(m : ℤ), mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun n hn ↦ by
      have := mem_Ioc.mp hn
      have heq := hg n.toNat (mem_Ioc.mpr ⟨by omega, by omega⟩)
      rwa [Int.toNat_of_nonneg (by omega)] at heq)

/-! ### 1. Vaughan's Identity for Möbius and Bilinear Type II Large Sieve -/

namespace ArithmeticFunction

/-- For $U \ge 1$ and $s > U$, the Type II Vaughan weight satisfies
$b_U(s) = -\sum_{b \mid s,\, b \le U} \mu(b)$. -/
theorem vaughanWeightB_of_gt_eq_neg_sum_le {U : ℝ} (hU : 1 ≤ U) {s : ℕ} (hs : U < (s : ℝ)) :
    vaughanWeightB U s =
      -∑ b ∈ s.divisors.filter (fun b : ℕ ↦ (b : ℝ) ≤ U), (moebius b : ℝ) := by
  have hs1 : s ≠ 1 := fun h ↦ by subst h; norm_num at hs; linarith
  rw [vaughanWeightB_eq_one_sub, sub_apply, ArithmeticFunction.one_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hs1), zero_sub, mul_comm,
    coe_zeta_mul_apply, Finset.sum_filter]
  congr 1; exact Finset.sum_congr rfl fun b _ ↦ by rw [moebiusTrunc_apply]

/-- For $U \ge 1$, the Type I Möbius convolution weight $(M_U * M_U)(d)$ vanishes for all
$d > U^2$. -/
theorem moebiusTrunc_mul_self_eq_zero_of_gt {U : ℝ} (hU : 1 ≤ U) {d : ℕ} (hd : U * U < (d : ℝ)) :
    (moebiusTrunc U * moebiusTrunc U) d = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [moebiusTrunc_apply, moebiusTrunc_apply]
  split_ifs with hx1 hx2
  · have hmul : (d : ℝ) ≤ U * U := by
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul]
      exact mul_le_mul hx1 hx2 (Nat.cast_nonneg _) (zero_le_one.trans hU)
    linarith
  all_goals ring

/-- For all $U \in \mathbb{R}$ and $d \in \mathbb{N}$, $|(M_U * M_U)(d)| \le \tau(d)$. -/
theorem abs_moebiusTrunc_mul_self_le_card_divisors (U : ℝ) (d : ℕ) :
    |(moebiusTrunc U * moebiusTrunc U) d| ≤ (d.divisors.card : ℝ) := by
  have hle (n : ℕ) : |moebiusTrunc U n| ≤ 1 := by
    rw [moebiusTrunc_apply]; split_ifs
    · exact_mod_cast abs_moebius_le_one
    · simp
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ d.divisorsAntidiagonal, moebiusTrunc U x.1 * moebiusTrunc U x.2|
      ≤ ∑ x ∈ d.divisorsAntidiagonal, |moebiusTrunc U x.1 * moebiusTrunc U x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ d.divisorsAntidiagonal, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hle x.1) (hle x.2) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    _ = (d.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.map_div_left_divisors, Finset.card_map]

private lemma sum_Icc_conv_mul_complex_eq {N : ℝ} (hN : 0 ≤ N) (a b : ArithmeticFunction ℝ)
    (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (((a * b) n : ℝ) : ℂ) * f n =
      ∑ d ∈ Finset.Icc 1 ⌊N⌋₊,
        (a d : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (b k : ℂ) * f (d * k) := by
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (((a * b) n : ℝ) : ℂ) * f n) = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
      ∑ x ∈ n.divisorsAntidiagonal, (a x.1 : ℂ) * ((b x.2 : ℂ) * f (x.1 * x.2)) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1, mul_assoc]
  have h2 : (∑ d ∈ Finset.Icc 1 ⌊N⌋₊, (a d : ℂ) *
        ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (b k : ℂ) * f (d * k)) =
      ∑ d ∈ Finset.Icc 1 ⌊N⌋₊, ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊,
        (a d : ℂ) * ((b k : ℂ) * f (d * k)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun (p : Σ _n : ℕ, ℕ × ℕ) _ ↦ (⟨p.2.1, p.2.2⟩ : Σ _d : ℕ, ℕ))
    ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨n, d, k⟩ hp
    rcases mem_sigma.mp hp with ⟨hn, hdkm⟩; rcases mem_Icc.mp hn with ⟨_, hnX⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hdkm with ⟨hdk, hn0⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hdkr : (d : ℝ) * k ≤ N := by
      rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr (hdk.symm ▸ hnX)).trans (Nat.floor_le hN)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd0, (hdk ▸ Nat.le_mul_of_pos_right d hk0).trans hnX⟩,
      mem_Icc.mpr ⟨hk0, Nat.le_floor ((le_div_iff₀' (Nat.cast_pos.mpr hd0)).mpr hdkr)⟩⟩
  · rintro ⟨n₁, d₁, k₁⟩ h₁ ⟨n₂, d₂, k₂⟩ h₂ heq
    simp only [Sigma.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    have hn : n₁ = n₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h₁).2).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h₂).2).1
    subst hn; rfl
  · rintro ⟨d, k⟩ hq
    rcases mem_sigma.mp hq with ⟨hd, hk⟩
    rcases mem_Icc.mp hd with ⟨hd1, _⟩; rcases mem_Icc.mp hk with ⟨hk1, hkX⟩
    have hdkX : d * k ≤ ⌊N⌋₊ := Nat.le_floor <| by
      rw [Nat.cast_mul]; exact (le_div_iff₀' (Nat.cast_pos.mpr hd1)).mp
        ((Nat.cast_le.mpr hkX).trans (Nat.floor_le (div_nonneg hN (Nat.cast_nonneg d))))
    exact ⟨⟨d * k, (d, k)⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd1 hk1, hdkX⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hd1 hk1).ne'⟩⟩, rfl⟩

/-- Bilinear summatory Vaughan identity for the Möbius function $\mu$: for all $U \ge 1$,
$N \ge 1$, and any complex sequence $f : \mathbb{N} \to \mathbb{C}$,
$\sum_{1 \le n \le N} \mu(n) f(n)$ splits into a short range $n \le \min(N, U)$, a Type I sum over
$1 \le d \le U^2$, and a Type II bilinear sum over $r > U, s > U$ with $r s \le N$. -/
theorem sum_Icc_moebius_mul_vaughan {U N : ℝ} (hU : 1 ≤ U) (hN : 1 ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebius n : ℂ) * f n =
      2 * ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, (moebius n : ℂ) * f n -
        ∑ d ∈ Finset.Icc 1 ⌊U * U⌋₊, ((moebiusTrunc U * moebiusTrunc U) d : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) +
        ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / U⌋₊, (moebius r : ℂ) *
          ∑ s ∈ Finset.Ioc ⌊U⌋₊ ⌊N / r⌋₊, (vaughanWeightB U s : ℂ) * f (r * s) := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hUfl : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hU)
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebius n : ℂ) * f n =
      2 * (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebiusTrunc U n : ℂ) * f n) -
      (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
        (((moebiusTrunc U * moebiusTrunc U * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * f n) +
      (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (((moebiusRem U * vaughanWeightB U) n : ℝ) : ℂ) * f n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn := congrArg (fun r : ℝ ↦ (r : ℂ))
      (DFunLike.congr_fun (moebius_eq_vaughan_decomp U) n)
    rw [add_apply, sub_apply, two_smul, add_apply, intCoe_apply] at hn
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_intCast] at hn
    rw [hn]; ring
  have hp0 : ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebiusTrunc U n : ℂ) * f n =
      ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, (moebius n : ℂ) * f n := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.floor_mono (min_le_left N U)))
      fun n hn hnot ↦ ?_).symm.trans (Finset.sum_congr rfl fun n hn ↦ ?_)
    · rw [Finset.mem_Icc] at hn hnot
      have hnU : ¬ (n : ℝ) ≤ U := fun hle ↦
        hnot ⟨hn.1, Nat.le_floor (le_min ((Nat.cast_le.mpr hn.2).trans (Nat.floor_le hN0)) hle)⟩
      rw [moebiusTrunc_apply, ite_eq_right hnU, Complex.ofReal_zero, zero_mul]
    · have hnU : (n : ℝ) ≤ U := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
        ((Nat.floor_le (le_min hN0 hU0)).trans (min_le_right N U))
      rw [moebiusTrunc_apply, ite_eq_left hnU, Complex.ofReal_intCast]
  have hp1 : ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
        (((moebiusTrunc U * moebiusTrunc U * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * f n =
      ∑ d ∈ Finset.Icc 1 ⌊U * U⌋₊, ((moebiusTrunc U * moebiusTrunc U) d : ℂ) *
        ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := by
    rw [sum_Icc_conv_mul_complex_eq hN0]
    have hzeta (d : ℕ) : (∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊,
          ((zeta : ArithmeticFunction ℝ) k : ℂ) * f (d * k)) =
        ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := Finset.sum_congr rfl fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [natCoe_apply, zeta_apply_ne hk0]
    simp_rw [hzeta]
    rcases le_total ⌊N⌋₊ ⌊U * U⌋₊ with hle | hle
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_
      rw [Finset.mem_Icc] at hd hnot
      have hdiv : N / (d : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hd.1)).mpr <|
        (Nat.lt_floor_add_one N).trans_le (by exact_mod_cast lt_of_not_ge fun h ↦ hnot ⟨hd.1, h⟩)
      simp [Nat.floor_eq_zero.mpr hdiv]
    · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_).symm
      rw [Finset.mem_Icc] at hd hnot
      have hUU : U * U < (d : ℝ) := (Nat.lt_floor_add_one (U * U)).trans_le
        (by exact_mod_cast lt_of_not_ge fun h ↦ hnot ⟨hd.1, h⟩)
      rw [moebiusTrunc_mul_self_eq_zero_of_gt hU hUU, Complex.ofReal_zero, zero_mul]
  have hp2 : ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (((moebiusRem U * vaughanWeightB U) n : ℝ) : ℂ) * f n =
      ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / U⌋₊, (moebius r : ℂ) *
        ∑ s ∈ Finset.Ioc ⌊U⌋₊ ⌊N / r⌋₊, (vaughanWeightB U s : ℂ) * f (r * s) := by
    rw [sum_Icc_conv_mul_complex_eq hN0]
    have hinner (r : ℕ) : (∑ s ∈ Finset.Icc 1 ⌊N / r⌋₊, (vaughanWeightB U s : ℂ) * f (r * s)) =
        ∑ s ∈ Finset.Ioc ⌊U⌋₊ ⌊N / r⌋₊, (vaughanWeightB U s : ℂ) * f (r * s) := by
      refine (Finset.sum_subset (fun s hs ↦ Finset.mem_Icc.mpr
        ⟨hUfl.trans (Finset.mem_Ioc.mp hs).1.le, (Finset.mem_Ioc.mp hs).2⟩)
        fun s hs hnot ↦ ?_).symm
      rw [Finset.mem_Icc] at hs; rw [Finset.mem_Ioc] at hnot
      rw [vaughanWeightB_eq_zero_of_le ((Nat.cast_le.mpr (le_of_not_gt fun h ↦
        hnot ⟨h, hs.2⟩)).trans (Nat.floor_le hU0)), Complex.ofReal_zero, zero_mul]
    simp_rw [hinner]
    refine (Finset.sum_subset (fun r hr ↦ Finset.mem_Icc.mpr ⟨hUfl.trans
      (Finset.mem_Ioc.mp hr).1.le, (Finset.mem_Ioc.mp hr).2.trans
      (Nat.floor_mono (div_le_self hN0 hU))⟩) fun r hr hnot ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ioc] at hnot
      rcases le_or_gt r ⌊U⌋₊ with hrU | hrU
      · rw [moebiusRem_apply, ite_eq_right (not_lt.mpr ((Nat.cast_le.mpr hrU).trans
          (Nat.floor_le hU0))), Complex.ofReal_zero, zero_mul]
      · have hgt : N / U < (r : ℝ) := (Nat.lt_floor_add_one (N / U)).trans_le
          (by exact_mod_cast lt_of_not_ge fun h ↦ hnot ⟨hrU, h⟩)
        have hNr : N / (r : ℝ) < U := (div_lt_iff₀' (Nat.cast_pos.mpr hr.1)).mpr
          ((div_lt_iff₀ (zero_lt_one.trans_le hU)).mp hgt)
        rw [Finset.Ioc_eq_empty_of_le (Nat.floor_mono hNr.le), Finset.sum_empty, mul_zero]
    · rw [moebiusRem_apply, ite_eq_left ((Nat.lt_floor_add_one U).trans_le
        (by exact_mod_cast (Finset.mem_Ioc.mp hr).1)), Complex.ofReal_intCast]
  rw [hsplit, hp0, hp1, hp2]

end ArithmeticFunction

namespace LargeSieve

/-- Dyadic bilinear multiplicative large sieve on $(M, 2M] \times (K, 2K]$ with explicit factor
$((M + Q^2)(K + Q^2))^{1/2}$. -/
theorem bilinear_multiplicative_large_sieve {Q M K : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (α β : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ k ∈ Finset.Ioc K (2 * K),
          α m * β k * χ ((m * k : ℕ) : ZMod q)‖ ≤
      (((M : ℝ) + (Q : ℝ) ^ 2) * ((K : ℝ) + (Q : ℝ) ^ 2)) ^ (1 / 2 : ℝ) *
        (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ k ∈ Finset.Ioc K (2 * K), ‖β k‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let aZ : ℤ → ℂ := fun n ↦ if 0 ≤ n then α n.toNat else 0
  let bZ : ℤ → ℂ := fun n ↦ if 0 ≤ n then β n.toNat else 0
  have hmv := montgomery_vaughan_bilinear_large_sieve hQ aZ bZ (M : ℤ) (K : ℤ) hM hK
  have hM_eq : (∑ m ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + (M : ℕ)), ‖aZ m‖ ^ 2) =
      ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2 := by
    simpa [two_mul] using sum_Ioc_int_eq_nat M M (fun m ↦ ‖α m‖ ^ 2) (fun m ↦ ‖aZ m‖ ^ 2)
      fun m _ ↦ by simp [aZ]
  have hK_eq : (∑ k ∈ Finset.Ioc (K : ℤ) ((K : ℤ) + (K : ℕ)), ‖bZ k‖ ^ 2) =
      ∑ k ∈ Finset.Ioc K (2 * K), ‖β k‖ ^ 2 := by
    simpa [two_mul] using sum_Ioc_int_eq_nat K K (fun k ↦ ‖β k‖ ^ 2) (fun k ↦ ‖bZ k‖ ^ 2)
      fun k _ ↦ by simp [bZ]
  have hinner_eq (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ m ∈ Finset.Ioc (M : ℤ) ((M : ℤ) + (M : ℕ)),
        ∑ k ∈ Finset.Ioc (K : ℤ) ((K : ℤ) + (K : ℕ)), aZ m * bZ k * χ (m * k)) =
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ k ∈ Finset.Ioc K (2 * K),
        α m * β k * χ ((m * k : ℕ) : ZMod q) := by
    have ha (m : ℕ) (_ : m ∈ Finset.Ioc M (M + M)) :
        (∑ k ∈ Finset.Ioc (K : ℤ) ((K : ℤ) + (K : ℕ)), aZ m * bZ k * χ ((m : ℤ) * k)) =
          ∑ k ∈ Finset.Ioc K (2 * K), α m * β k * χ ((m * k : ℕ) : ZMod q) := by
      simpa [two_mul] using sum_Ioc_int_eq_nat K K
        (fun k ↦ α m * β k * χ ((m * k : ℕ) : ZMod q))
        (fun k ↦ aZ m * bZ k * χ ((m : ℤ) * k)) fun k _ ↦ by simp [aZ, bZ]
    simpa [two_mul] using sum_Ioc_int_eq_nat M M
      (fun m ↦ ∑ k ∈ Finset.Ioc K (2 * K), α m * β k * χ ((m * k : ℕ) : ZMod q))
      (fun m ↦ ∑ k ∈ Finset.Ioc (K : ℤ) ((K : ℤ) + (K : ℕ)), aZ m * bZ k * χ (m * k)) ha
  simp only [hinner_eq, hM_eq, hK_eq] at hmv
  have hM_nn : 0 ≤ (M : ℝ) - 1 + (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; positivity
  have hK_nn : 0 ≤ (K : ℝ) - 1 + (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK; positivity
  have hfac : ((M : ℝ) - 1 + (Q : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ((K : ℝ) - 1 + (Q : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤
      (((M : ℝ) + (Q : ℝ) ^ 2) * ((K : ℝ) + (Q : ℝ) ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow hM_nn hK_nn]
    exact Real.rpow_le_rpow (mul_nonneg hM_nn hK_nn)
      (mul_le_mul (by linarith) (by linarith) hK_nn (by positivity)) (by norm_num)
  exact hmv.trans <| by gcongr

/-- Specialized dyadic Vaughan Type II large sieve estimate on $(M, 2M] \times (K, 2K]$ with
divisor-weight $b_U$ and von Mangoldt function $\Lambda$. -/
theorem vaughan_typeII_large_sieve {Q M K : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hK : 1 ≤ K) (U : ℝ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc K (2 * K),
          (ArithmeticFunction.vaughanWeightB U m : ℂ) *
            (ArithmeticFunction.vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod q)‖ ≤
      (((M : ℝ) + (Q : ℝ) ^ 2) * ((K : ℝ) + (Q : ℝ) ^ 2)) ^ (1 / 2 : ℝ) *
        ((2 * (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3) *
          (2 * (K : ℝ) * (Real.log (2 * (K : ℝ))) ^ 2)) ^ (1 / 2 : ℝ) := by
  have h2M1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; linarith
  have h2K1 : (1 : ℝ) ≤ 2 * (K : ℝ) := by have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK; linarith
  have hm_l2 : ∑ m ∈ Finset.Ioc M (2 * M), ‖(ArithmeticFunction.vaughanWeightB U m : ℂ)‖ ^ 2 ≤
      2 * (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3 := by
    have hsub : Finset.Ioc M (2 * M) ⊆ Finset.Icc 1 ⌊2 * (M : ℝ)⌋₊ := fun m hm ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega,
        Nat.le_floor (by exact_mod_cast (Finset.mem_Ioc.mp hm).2)⟩
    calc ∑ m ∈ Finset.Ioc M (2 * M), ‖(ArithmeticFunction.vaughanWeightB U m : ℂ)‖ ^ 2
        = ∑ m ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vaughanWeightB U m) ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * (M : ℝ)⌋₊, (m.divisors.card : ℝ) ^ 2 :=
          (Finset.sum_le_sum fun m _ ↦ by
            rw [← sq_abs]
            exact sq_le_sq'
              (by linarith [abs_nonneg (ArithmeticFunction.vaughanWeightB U m),
                ArithmeticFunction.abs_vaughanWeightB_le_card_divisors U m])
              (ArithmeticFunction.abs_vaughanWeightB_le_card_divisors U m)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
      _ ≤ 2 * (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3 :=
          ArithmeticFunction.sum_Icc_card_divisors_sq_le h2M1
  have hk_l2 : ∑ r ∈ Finset.Ioc K (2 * K), ‖(ArithmeticFunction.vonMangoldt r : ℂ)‖ ^ 2 ≤
      2 * (K : ℝ) * (Real.log (2 * (K : ℝ))) ^ 2 := by
    have hsub : Finset.Ioc K (2 * K) ⊆ Finset.Icc 1 ⌊2 * (K : ℝ)⌋₊ := fun r hr ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hr).1; omega,
        Nat.le_floor (by exact_mod_cast (Finset.mem_Ioc.mp hr).2)⟩
    calc ∑ r ∈ Finset.Ioc K (2 * K), ‖(ArithmeticFunction.vonMangoldt r : ℂ)‖ ^ 2
        = ∑ r ∈ Finset.Ioc K (2 * K), (ArithmeticFunction.vonMangoldt r) ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ r ∈ Finset.Icc 1 ⌊2 * (K : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt r) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ ≤ 2 * (K : ℝ) * (Real.log (2 * (K : ℝ))) ^ 2 :=
          ArithmeticFunction.sum_Icc_vonMangoldt_sq_le h2K1
  have hm_nn : 0 ≤ 2 * (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3 := by
    have := Real.log_nonneg h2M1; positivity
  refine (bilinear_multiplicative_large_sieve hQ hM hK
    (fun m ↦ (ArithmeticFunction.vaughanWeightB U m : ℂ))
    (fun r ↦ (ArithmeticFunction.vonMangoldt r : ℂ))).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  rw [Real.mul_rpow hm_nn (by positivity)]
  gcongr

end LargeSieve

/-! ### 2. Bombieri–Vinogradov Bounds for $\psi$ and $\vartheta$ -/

namespace Chebyshev

/-- Negative-log-power form of `Chebyshev.exists_bombieri_vinogradov_psiIntMod`: for every
$A > 0$, there exist $B > 0$ and $C > 0$ such that for all $x \ge 2$ and
$Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q=1}^{\lfloor Q \rfloor_+} E_\psi^*(x; q) \le C x (\log x)^{-A}$. -/
theorem exists_bombieri_vinogradov_psiIntMod_bound (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ B →
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPsiModErrorInterval x q) ≤
        C * x * (Real.log x) ^ (-A) := by
  obtain ⟨B, hB, C, hC, hBV⟩ := exists_bombieri_vinogradov_psiIntMod A hA
  refine ⟨B, hB, C, hC, fun x hx Q hQ ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  simpa only [div_eq_mul_inv, ← Real.rpow_neg hlog_nn] using hBV x hx Q hQ

/-- Maximum coprime Chebyshev $\vartheta$-progression error over the interval $y \in [2, x]$:
$E_\vartheta^*(x; q) = \max_{0 \le a < q,\, \gcd(a, q) = 1} \sup_{2 \le y \le x}
|\vartheta(y; q, a) - y / \varphi(q)|$ when $x \ge 2$ and $q \ge 1$, and $0$ otherwise. -/
noncomputable def maxThetaModErrorInterval (x : ℝ) (q : ℕ) : ℝ :=
  if 2 ≤ x ∧ 1 ≤ q then
    ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
      Real.toNNReal (sSup ((fun y ↦ |thetaIntMod y q a - y / q.totient|) '' Set.Icc 2 x)) :
        NNReal) : ℝ)
  else 0

/-- Definitional formula for `Chebyshev.maxThetaModErrorInterval`. -/
theorem maxThetaModErrorInterval_def (x : ℝ) (q : ℕ) :
    maxThetaModErrorInterval x q =
      if 2 ≤ x ∧ 1 ≤ q then
        ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
          Real.toNNReal (sSup ((fun y ↦ |thetaIntMod y q a - y / q.totient|) '' Set.Icc 2 x)) :
            NNReal) : ℝ)
      else 0 := by rfl

/-- At modulus $q = 0$, `Chebyshev.maxThetaModErrorInterval` vanishes. -/
@[simp, grind =]
theorem maxThetaModErrorInterval_zero_right (x : ℝ) : maxThetaModErrorInterval x 0 = 0 := by
  simp [maxThetaModErrorInterval_def]

/-- For $x < 2$, `Chebyshev.maxThetaModErrorInterval` vanishes. -/
@[simp, grind =]
theorem maxThetaModErrorInterval_of_lt_two {x : ℝ} (hx : x < 2) (q : ℕ) :
    maxThetaModErrorInterval x q = 0 := by
  simp [maxThetaModErrorInterval_def, not_le.mpr hx]

/-- Nonnegativity of `Chebyshev.maxThetaModErrorInterval`. -/
@[simp]
theorem maxThetaModErrorInterval_nonneg (x : ℝ) (q : ℕ) :
    0 ≤ maxThetaModErrorInterval x q := by
  rw [maxThetaModErrorInterval_def]
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- On $y \in [2, x]$, the discrepancy $|\vartheta(y; q, a) - y / \varphi(q)|$ is bounded
above. -/
theorem bddAbove_abs_thetaIntMod_sub_image_Icc (x : ℝ) (q : ℕ) (a : ℤ) :
    BddAbove ((fun y ↦ |thetaIntMod y q a - y / q.totient|) '' Set.Icc 2 x) := by
  refine ⟨Chebyshev.psi x + max x 0, ?_⟩
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  have hth_nn : 0 ≤ thetaIntMod y q a := by
    rw [thetaIntMod_def]; exact Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p
  have hth_le : thetaIntMod y q a ≤ Chebyshev.psi x := by
    refine (thetaIntMod_le_psiIntMod y q a).trans ?_
    rw [psiIntMod_def, Chebyshev.psi]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    exact (Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hyx))
  have hdiv_nn : 0 ≤ y / q.totient := div_nonneg hy0 (Nat.cast_nonneg _)
  have hdiv_le : y / q.totient ≤ max x 0 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
      exact (div_le_self hy0 htot1).trans (hyx.trans (le_max_left x 0))
  rw [abs_le]; constructor <;> linarith [Chebyshev.psi_nonneg x]

private lemma filter_range_coprime_nonempty_theta {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.range q).filter (·.Coprime q)).Nonempty :=
  let ⟨r, hr, _⟩ := exists_mem_range_coprime_modEq hq isCoprime_one_left
  ⟨r, hr⟩

/-- Equivalence characterizing `Chebyshev.maxThetaModErrorInterval x q ≤ B` when $x \ge 2$ and
$q \ge 1$. -/
theorem maxThetaModErrorInterval_le_iff {x B : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    maxThetaModErrorInterval x q ≤ B ↔
      ∀ a ∈ (Finset.range q).filter (·.Coprime q), ∀ y ∈ Set.Icc 2 x,
        |thetaIntMod y q a - y / q.totient| ≤ B := by
  rw [maxThetaModErrorInterval_def, ite_eq_left ⟨hx, hq⟩]
  have hne_cop := filter_range_coprime_nonempty_theta hq
  have hne_y : (Set.Icc (2 : ℝ) x).Nonempty := Set.nonempty_Icc.mpr hx
  constructor
  · intro h a ha y hy
    have h1 := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun b : ℕ ↦
        Real.toNNReal (sSup ((fun t ↦ |thetaIntMod t q b - t / q.totient|) '' Set.Icc 2 x))) ha)
    have hsup_nn : 0 ≤ sSup ((fun t ↦ |thetaIntMod t q a - t / q.totient|) '' Set.Icc 2 x) :=
      (abs_nonneg _).trans
        (le_csSup (bddAbove_abs_thetaIntMod_sub_image_Icc x q a) ⟨2, ⟨le_rfl, hx⟩, rfl⟩)
    rw [Real.coe_toNNReal _ hsup_nn] at h1
    exact (le_csSup (bddAbove_abs_thetaIntMod_sub_image_Icc x q a) ⟨y, hy, rfl⟩).trans
      (h1.trans h)
  · intro h
    obtain ⟨a₀, ha₀⟩ := hne_cop
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (h a₀ ha₀ 2 ⟨le_rfl, hx⟩)
    rw [← Real.coe_toNNReal B hB_nn, NNReal.coe_le_coe]
    refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
    refine csSup_le (hne_y.image _) ?_
    rintro _ ⟨y, hy, rfl⟩; exact h a ha y hy

/-- Upper-bound criterion for `Chebyshev.maxThetaModErrorInterval`. -/
theorem maxThetaModErrorInterval_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (Finset.range q).filter (·.Coprime q), ∀ y ∈ Set.Icc 2 x,
      |thetaIntMod y q a - y / q.totient| ≤ B) :
    maxThetaModErrorInterval x q ≤ B := by
  by_cases hcond : 2 ≤ x ∧ 1 ≤ q
  · exact (maxThetaModErrorInterval_le_iff hcond.1 hcond.2).mpr h
  · rw [maxThetaModErrorInterval_def, ite_eq_right hcond]; exact hB

/-- Left monotonicity of `Chebyshev.maxThetaModErrorInterval` in the cutoff $x$. -/
theorem maxThetaModErrorInterval_mono_left {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (q : ℕ) :
    maxThetaModErrorInterval x₁ q ≤ maxThetaModErrorInterval x₂ q := by
  by_cases hcond : 2 ≤ x₁ ∧ 1 ≤ q
  · have hx₂ : 2 ≤ x₂ := hcond.1.trans hx
    refine (maxThetaModErrorInterval_le_iff hcond.1 hcond.2).mpr fun a ha y hy ↦ ?_
    exact (maxThetaModErrorInterval_le_iff hx₂ hcond.2).mp le_rfl a ha y
      ⟨hy.1, hy.2.trans hx⟩
  · rw [maxThetaModErrorInterval_def, ite_eq_right hcond]
    exact maxThetaModErrorInterval_nonneg x₂ q

/-- Pointwise progression error bound for `Chebyshev.thetaIntMod` on $2 \le y \le x$ and coprime
classes modulo $q \ge 1$. -/
theorem abs_thetaIntMod_sub_le_maxThetaModErrorInterval {x y : ℝ} (hy2 : 2 ≤ y) (hyx : y ≤ x)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    |thetaIntMod y q a - y / q.totient| ≤ maxThetaModErrorInterval x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := exists_mem_range_coprime_modEq hq hc
  rw [← thetaIntMod_congr y q hr_mod]
  exact (maxThetaModErrorInterval_le_iff (hy2.trans hyx) hq).mp le_rfl r hr_mem y ⟨hy2, hyx⟩

/-- Concrete evaluation witness: $E_\vartheta^*(2; 1) = 2 - \log 2$. -/
theorem maxThetaModErrorInterval_two_one :
    maxThetaModErrorInterval 2 1 = 2 - Real.log 2 := by
  have hfilter : (Finset.range 1).filter (·.Coprime 1) = {0} := by decide
  have hfilt2 : (Finset.Ioc 0 2).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (0 : ℤ) [ZMOD (1 : ℕ)]) = {2} := by decide
  have hth : thetaIntMod 2 1 0 = Real.log 2 := by
    rw [thetaIntMod_def, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, hfilt2, Finset.sum_singleton]
    norm_num
  have hIcc : Set.Icc (2 : ℝ) 2 = {2} := Set.Icc_self 2
  rw [maxThetaModErrorInterval_def, ite_eq_left ⟨le_rfl, le_rfl⟩, hfilter,
    Finset.sup_singleton, hIcc, Set.image_singleton, csSup_singleton, Nat.cast_zero, hth,
    Nat.totient_one, Nat.cast_one, div_one, abs_of_neg (by linarith [Real.log_two_lt_d9])]
  have hnn : 0 ≤ 2 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  rw [neg_sub, Real.coe_toNNReal _ hnn]

/-- Strict positivity witness: $0 < E_\vartheta^*(2; 1)$. -/
theorem maxThetaModErrorInterval_two_one_pos : 0 < maxThetaModErrorInterval 2 1 := by
  rw [maxThetaModErrorInterval_two_one]; linarith [Real.log_two_lt_d9]

/-- Pointwise transfer from `Chebyshev.maxPsiModErrorInterval` to
`Chebyshev.maxThetaModErrorInterval`: for all $x \ge 2$ and $q \ge 1$,
$E_\vartheta^*(x; q) \le E_\psi^*(x; q) + 2 \sqrt{x} \log x$. -/
theorem maxThetaModErrorInterval_le_maxPsiModErrorInterval_add {x : ℝ} (hx : 2 ≤ x) {q : ℕ}
    (_hq : 1 ≤ q) :
    maxThetaModErrorInterval x q ≤ maxPsiModErrorInterval x q + 2 * Real.sqrt x * Real.log x := by
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hRHS_nn : 0 ≤ maxPsiModErrorInterval x q + 2 * Real.sqrt x * Real.log x :=
    add_nonneg (maxPsiModErrorInterval_nonneg x q) (by positivity)
  refine maxThetaModErrorInterval_le hRHS_nn fun a ha y ⟨hy2, hyx⟩ ↦ ?_
  have ha_cop : IsCoprime (a : ℤ) (q : ℤ) := (Finset.mem_filter.mp ha).2.isCoprime
  have hpsi := abs_psiIntMod_sub_le_maxPsiModErrorInterval hy2 hyx _hq ha_cop
  have hdiff_nn : 0 ≤ psiIntMod y q a - thetaIntMod y q a :=
    sub_nonneg.mpr (thetaIntMod_le_psiIntMod y q a)
  have hdiff_bd : psiIntMod y q a - thetaIntMod y q a ≤ 2 * Real.sqrt x * Real.log x := by
    have h1 := (psiIntMod_sub_thetaIntMod_le_psi_sub_theta y q a).trans
      (Chebyshev.psi_sub_theta_le (by linarith))
    have h2 : 2 * Real.sqrt y * Real.log y ≤ 2 * Real.sqrt x * Real.log x := by
      have hy_pos : 0 < y := by linarith
      have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyx) (by norm_num))
        (Real.log_le_log hy_pos hyx) hlogy_nn (by positivity)
    exact h1.trans h2
  have htri : |thetaIntMod y q a - y / q.totient| ≤
      |psiIntMod y q a - y / q.totient| + |psiIntMod y q a - thetaIntMod y q a| := by
    simpa [sub_sub_sub_cancel_left] using abs_sub
      (psiIntMod y q a - y / q.totient) (psiIntMod y q a - thetaIntMod y q a)
  rw [abs_of_nonneg hdiff_nn] at htri
  linarith

/-- **Full-moduli Bombieri–Vinogradov theorem for $\vartheta$**: for every $A > 0$, there exist
constants $B > 0$ and $C > 0$ such that for all $x \ge 2$ and $Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q=1}^{\lfloor Q \rfloor_+} E_\vartheta^*(x; q) \le C \frac{x}{(\log x)^A}$. -/
theorem exists_bombieri_vinogradov_thetaIntMod (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ B →
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaModErrorInterval x q) ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨B₀, hB₀, C₀, hC₀, hBV⟩ := exists_bombieri_vinogradov_psiIntMod A hA
  let B : ℝ := max B₀ (A + 1)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < A + 1) (le_max_right _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_big : ℝ := C₀ + 2
  let C_small : ℝ := (Real.sqrt 3 / (Real.log 2) ^ B) * (2 * 3) + 1
  refine ⟨B, hB, max C_big C_small, lt_max_of_lt_left (by positivity), fun x hx Q hQ ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt Q 0 with hQ0 | hQ_pos
  · rw [Nat.floor_of_nonpos hQ0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    positivity
  have hQ_fl : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
  by_cases hexp : Real.exp 1 ≤ x
  · have hlogx1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hQ_B₀ : Q ≤ Real.sqrt x / (Real.log x) ^ B₀ :=
      hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
        (Real.rpow_pos_of_pos hlogx_pos _)
        (Real.rpow_le_rpow_of_exponent_le hlogx1 (le_max_left _ _)))
    have hQ_A1 : Q ≤ Real.sqrt x / (Real.log x) ^ (A + 1) :=
      hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
        (Real.rpow_pos_of_pos hlogx_pos _)
        (Real.rpow_le_rpow_of_exponent_le hlogx1 (le_max_right _ _)))
    have hsum_step : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaModErrorInterval x q ≤
        (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPsiModErrorInterval x q) +
          (⌊Q⌋₊ : ℝ) * (2 * Real.sqrt x * Real.log x) :=
      (Finset.sum_le_sum fun q hq ↦ maxThetaModErrorInterval_le_maxPsiModErrorInterval_add hx
        (Finset.mem_Icc.mp hq).1).trans_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul])
    have hrem : (⌊Q⌋₊ : ℝ) * (2 * Real.sqrt x * Real.log x) ≤ 2 * x / (Real.log x) ^ A := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
      have hpow : (Real.log x) ^ (A + 1) = (Real.log x) ^ A * Real.log x := by
        rw [Real.rpow_add hlogx_pos, Real.rpow_one]
      calc (⌊Q⌋₊ : ℝ) * (2 * Real.sqrt x * Real.log x)
          ≤ (Real.sqrt x / (Real.log x) ^ (A + 1)) * (2 * Real.sqrt x * Real.log x) :=
            mul_le_mul_of_nonneg_right (hQ_fl.trans hQ_A1) (by positivity)
        _ = 2 * x / (Real.log x) ^ A := by
            rw [hpow]; field_simp [hlogx_pos.ne']; rw [hsq]
    have hbv_psi := hBV x hx Q hQ_B₀
    calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaModErrorInterval x q
        ≤ C₀ * x / (Real.log x) ^ A + 2 * x / (Real.log x) ^ A := by linarith
      _ = C_big * x / (Real.log x) ^ A := by dsimp [C_big]; ring
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity)
  · have hx_lt : x < Real.exp 1 := not_le.mp hexp
    have hx3 : x ≤ 3 := hx_lt.le.trans Real.exp_one_lt_three.le
    have hlogx_le1 : Real.log x ≤ 1 := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) hx_lt.le
    have hQ_ub : (⌊Q⌋₊ : ℝ) ≤ Real.sqrt 3 / (Real.log 2) ^ B :=
      hQ_fl.trans (hQ.trans (div_le_div₀ (by positivity) (Real.sqrt_le_sqrt hx3)
        (Real.rpow_pos_of_pos hlog2_pos _)
        (Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log zero_lt_two hx) hB.le)))
    have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaModErrorInterval x q ≤ 2 * 3 := fun q hq ↦ by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      refine maxThetaModErrorInterval_le (by norm_num) fun a _ y ⟨hy2, hyx⟩ ↦ ?_
      have hy3 : y ≤ 3 := hyx.trans hx3
      have hth_nn : 0 ≤ thetaIntMod y q a := by
        rw [thetaIntMod_def]; exact Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p
      have hth_le : thetaIntMod y q a ≤ Chebyshev.psi y := by
        refine (thetaIntMod_le_psiIntMod y q a).trans ?_
        rw [psiIntMod_def, Chebyshev.psi]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      have hpsi_le : Chebyshev.psi y ≤ y * Real.log y := by
        rw [Chebyshev.psi]
        calc ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
            ≤ ∑ _n ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log y := Finset.sum_le_sum fun n hn ↦
              ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
                (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1)
                ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))))
          _ ≤ y * Real.log y := by
              rw [Finset.sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith))
                (Real.log_nonneg (by linarith))
      have hlogy1 : Real.log y ≤ 1 := by
        have hy_lt : y < Real.exp 1 := hyx.trans_lt hx_lt
        simpa [Real.log_exp] using Real.log_le_log (by linarith) hy_lt.le
      have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1)
      have hdiv_le : y / q.totient ≤ 3 := (_root_.div_le_self (by linarith) htot1).trans hy3
      have hdiv_nn : 0 ≤ y / q.totient := div_nonneg (by linarith) (Nat.cast_nonneg _)
      rw [abs_le]; constructor <;> nlinarith
    have hlogA_le1 : (Real.log x) ^ A ≤ 1 := Real.rpow_le_one hlogx_pos.le hlogx_le1 hA.le
    have hdiv_ge1 : 1 ≤ x / (Real.log x) ^ A :=
      (one_le_div (Real.rpow_pos_of_pos hlogx_pos A)).mpr (by linarith)
    calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaModErrorInterval x q
        ≤ ((Finset.Icc 1 ⌊Q⌋₊).card : ℝ) * (2 * 3) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (Real.sqrt 3 / (Real.log 2) ^ B) * (2 * 3) := by
          simpa using mul_le_mul_of_nonneg_right hQ_ub (by norm_num : (0 : ℝ) ≤ 2 * 3)
      _ ≤ C_small := by dsimp [C_small]; linarith
      _ ≤ max C_big C_small * (x / (Real.log x) ^ A) := by
          calc C_small = C_small * 1 := (mul_one _).symm
            _ ≤ max C_big C_small * (x / (Real.log x) ^ A) :=
                mul_le_mul (le_max_right _ _) hdiv_ge1 zero_le_one (by positivity)
      _ = max C_big C_small * x / (Real.log x) ^ A := mul_div_assoc' _ _ _

/-- Negative-log-power form of `Chebyshev.exists_bombieri_vinogradov_thetaIntMod`: for every
$A > 0$, there exist $B > 0$ and $C > 0$ such that for all $x \ge 2$ and
$Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q=1}^{\lfloor Q \rfloor_+} E_\vartheta^*(x; q) \le C x (\log x)^{-A}$. -/
theorem exists_bombieri_vinogradov_thetaIntMod_bound (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ,
      Q ≤ Real.sqrt x / (Real.log x) ^ B →
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaModErrorInterval x q) ≤
        C * x * (Real.log x) ^ (-A) := by
  obtain ⟨B, hB, C, hC, hBV⟩ := exists_bombieri_vinogradov_thetaIntMod A hA
  refine ⟨B, hB, C, hC, fun x hx Q hQ ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  simpa only [div_eq_mul_inv, ← Real.rpow_neg hlog_nn] using hBV x hx Q hQ

end Chebyshev

/-! ### 3. Elliott–Halberstam Bridges between $\pi(x; q, a)$ and $\mathrm{li}(x)/\varphi(q)$ -/

namespace Nat

private lemma primeCounting_floor_eq_primeCountingMod_one (x : ℝ) :
    Nat.primeCountingMod x 1 0 = Nat.primeCounting ⌊x⌋₊ := by
  rw [Nat.primeCountingMod_def, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Icc_one]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_one, Int.modEq_one, and_true]

/-- Transfer from logarithmic-integral Elliott–Halberstam level `Nat.ElliottHalberstamAt θ`
to Chebyshev-level prime distribution `Nat.HasPrimeDistributionLevel θ`. -/
theorem elliottHalberstamAt_imp_hasPrimeDistributionLevel {θ : ℝ} (h : ElliottHalberstamAt θ) :
    HasPrimeDistributionLevel θ := by
  rcases le_or_gt θ 0 with hθ0 | hθ_pos
  · exact hasPrimeDistributionLevel_of_nonpos hθ0
  rcases le_or_gt 1 θ with hθ1 | hθ_lt
  · exact absurd h (not_elliottHalberstamAt_of_one_le hθ1)
  rw [hasPrimeDistributionLevel_iff]
  intro A hA
  obtain ⟨C₀, hC₀, hEH⟩ := (elliottHalberstamAt_iff θ).mp h (A + 1) (by positivity)
  refine ⟨38 * C₀, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h1_le_2log : 1 ≤ 2 * Real.log x := by
    have := Real.log_two_gt_d9
    linarith [Real.log_le_log zero_lt_two hx]
  let S : ℝ := ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, maxPrimeCountingLiModErrorInterval x q
  have hS_bd : S ≤ C₀ * x / (Real.log x) ^ (A + 1) := hEH x hx
  have h1_le_fl : 1 ≤ ⌊x ^ θ⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow (by linarith) hθ_pos.le)
  have h1_le_S : maxPrimeCountingLiModErrorInterval x 1 ≤ S :=
    Finset.single_le_sum (fun q _ ↦ maxPrimeCountingLiModErrorInterval_nonneg x q)
      (Finset.mem_Icc.mpr ⟨le_rfl, h1_le_fl⟩)
  have hpi_li_1 : |(Nat.primeCounting ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| ≤
      maxPrimeCountingLiModErrorInterval x 1 := by
    have h := abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
      (x := x) (y := x) hx le_rfl (q := 1) le_rfl (a := 0) isCoprime_one_right
    rwa [primeCounting_floor_eq_primeCountingMod_one, Nat.totient_one, Nat.cast_one,
      div_one] at h
  have hpi_li_S : |(Nat.primeCounting ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| ≤ S :=
    hpi_li_1.trans h1_le_S
  have hpt (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊) :
      maxPrimeCountingModError x q ≤
        maxPrimeCountingLiModErrorInterval x q + S / (q.totient : ℝ) := by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hRHS_nn : 0 ≤ maxPrimeCountingLiModErrorInterval x q + S / (q.totient : ℝ) :=
      add_nonneg (maxPrimeCountingLiModErrorInterval_nonneg x q)
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ maxPrimeCountingLiModErrorInterval_nonneg x _)
          htot_pos.le)
    refine maxPrimeCountingModError_le hRHS_nn fun a ha ↦ ?_
    have ha_cop : IsCoprime (a : ℤ) (q : ℤ) := (Finset.mem_filter.mp ha).2.isCoprime
    have h1 := abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
      hx le_rfl hq1 ha_cop
    have h2 :
        |TauCeti.Real.logIntegral x / (q.totient : ℝ) -
            (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ)| ≤
          S / (q.totient : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos htot_pos, abs_sub_comm]
      exact div_le_div_of_nonneg_right hpi_li_S htot_pos.le
    calc |(primeCountingMod x q a : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ)|
        ≤ |(primeCountingMod x q a : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| +
            |TauCeti.Real.logIntegral x / (q.totient : ℝ) -
              (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ)| := abs_sub_le _ _ _
      _ ≤ maxPrimeCountingLiModErrorInterval x q + S / (q.totient : ℝ) :=
        _root_.add_le_add h1 h2
  have hfl_le_x : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
    (Nat.floor_le (Real.rpow_nonneg hx_pos.le _)).trans <|
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_lt.le).trans_eq (Real.rpow_one x)
  have hlog_fl : Real.log ⌊x ^ θ⌋₊ ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr h1_le_fl) hfl_le_x
  have htot_sum : (∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, (q.totient : ℝ)⁻¹) ≤ 36 * Real.log x := by
    have h1 := sum_Icc_inv_totient_le ⌊x ^ θ⌋₊
    linarith
  have hsum_le : ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, maxPrimeCountingModError x q ≤
      (38 * Real.log x) * S := by
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun _ _ ↦ maxPrimeCountingLiModErrorInterval_nonneg x _
    calc ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, maxPrimeCountingModError x q
        ≤ ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊,
            (maxPrimeCountingLiModErrorInterval x q + S * (q.totient : ℝ)⁻¹) :=
          Finset.sum_le_sum fun q hq ↦ by simpa only [div_eq_mul_inv] using hpt q hq
      _ = S + S * ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, (q.totient : ℝ)⁻¹ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ S + S * (36 * Real.log x) := by gcongr
      _ = (1 + 36 * Real.log x) * S := by ring
      _ ≤ (38 * Real.log x) * S := by gcongr; linarith
  calc ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, maxPrimeCountingModError x q
      ≤ (38 * Real.log x) * S := hsum_le
    _ ≤ (38 * Real.log x) * (C₀ * x / (Real.log x) ^ (A + 1)) := by gcongr
    _ = 38 * C₀ * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogx_pos, Real.rpow_one]
        field_simp [hlogx_pos.ne']

/-- **Unconditional Bombieri–Vinogradov distribution level ($\theta < 1 / 2$)**:
`Nat.HasPrimeDistributionLevel θ` holds unconditionally under standard Lean axioms for every
$\theta < 1 / 2$. -/
theorem hasPrimeDistributionLevel_of_lt_half {θ : ℝ} (hθ : θ < 1 / 2) :
    HasPrimeDistributionLevel θ :=
  elliottHalberstamAt_imp_hasPrimeDistributionLevel (elliottHalberstamAt_of_lt_half hθ)

/-- Transfer from Chebyshev-level distribution `Nat.HasPrimeDistributionLevel θ₂` to
logarithmic-integral Elliott–Halberstam level `Nat.ElliottHalberstamAt θ₁` for every
$\theta_1 < \theta_2$. -/
theorem HasPrimeDistributionLevel.elliottHalberstamAt_of_lt {θ₁ θ₂ : ℝ}
    (h : HasPrimeDistributionLevel θ₂) (hlt : θ₁ < θ₂) : ElliottHalberstamAt θ₁ := by
  rcases lt_or_ge θ₁ (1 / 2) with hlt_half | hge_half
  · exact elliottHalberstamAt_of_lt_half hlt_half
  rcases le_or_gt 1 θ₂ with hθ₂_ge | hθ₂_lt
  · exact absurd h (not_hasPrimeDistributionLevel_of_one_le hθ₂_ge)
  rw [elliottHalberstamAt_iff]
  intro A hA
  have hθ₁_pos : 0 < θ₁ := by linarith
  have hθ₂_pos : 0 < θ₂ := by linarith
  have hθ₁_lt : θ₁ < 1 := by linarith
  obtain ⟨C_eh, hC_eh, hEH⟩ := hasPrimeDistributionLevel_iff.mp h (2 * A + 2) (by positivity)
  obtain ⟨c₃, hc₃_pos, hSW_all⟩ := exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw, hC_sw, hSW⟩ := hSW_all 1 one_pos
  obtain ⟨K_sw, hK_sw, hK_sw_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le
      (c₃ / Real.sqrt 2) (2 * A + 3) (by positivity)
  let δ : ℝ := min (1 - θ₁) (min (1 - θ₁ / θ₂) (1 / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (sub_pos.mpr ((div_lt_one hθ₂_pos).mpr hlt))
    (by norm_num))
  obtain ⟨X_thr, hX_thr20, hthr⟩ := Real.exists_threshold_rpow_log_le (A + 3) δ hδ_pos
  have hX_thr2 : 2 ≤ X_thr :=
    (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 20))).trans
      hX_thr20
  have hlogX_pos : 0 < Real.log X_thr := Real.log_pos (by linarith)
  let C_big : ℝ := (2 : ℝ) ^ (2 * A + 3) * C_eh + 48 * C_sw * K_sw + 74
  let C_small : ℝ := ((Real.log X_thr) ^ A / 2) * (X_thr ^ θ₁ * (2 * X_thr)) + 1
  refine ⟨max C_big C_small, lt_max_of_lt_left (by positivity), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : X_thr ≤ x
  · have hx20 : Real.exp 20 ≤ x := hX_thr20.trans hbig
    have hlogx20 : 20 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
    have hlogx1 : 1 ≤ Real.log x := by linarith
    have hrpow_bd : (Real.log x) ^ (A + 3) ≤ x ^ δ := hthr x hbig
    have h2log_bd : 2 * (Real.log x) ^ (A + 2) ≤ x ^ δ := by
      have hmul : 2 * (Real.log x) ^ (A + 2) ≤ (Real.log x) ^ (A + 2) * Real.log x := by
        nlinarith [Real.rpow_pos_of_pos hlogx_pos (A + 2)]
      have hadd : (Real.log x) ^ (A + 2) * Real.log x = (Real.log x) ^ (A + 3) := by
        rw [show A + 3 = (A + 2) + 1 by ring]
        symm
        calc (Real.log x) ^ ((A + 2) + 1)
            = (Real.log x) ^ (A + 2) * (Real.log x) ^ (1 : ℝ) := Real.rpow_add hlogx_pos _ _
          _ = (Real.log x) ^ (A + 2) * Real.log x := by rw [Real.rpow_one]
      exact hmul.trans (hadd ▸ hrpow_bd)
    have hlogA_bd : (Real.log x) ^ A ≤ x ^ (1 - θ₁) :=
      (Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith : A ≤ A + 3)).trans
        (hrpow_bd.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_left _ _)))
    have hxθ₁_bd : x ^ θ₁ ≤ x / (Real.log x) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
      calc x ^ θ₁ * (Real.log x) ^ A ≤ x ^ θ₁ * x ^ (1 - θ₁) :=
            mul_le_mul_of_nonneg_left hlogA_bd (by positivity)
        _ = x := by rw [← Real.rpow_add hx_pos]; ring_nf; exact Real.rpow_one x
    let M : ℕ := ⌊(Real.log x) ^ (A + 2)⌋₊ + 1
    let Δ : ℝ := x / (M : ℝ)
    let y₀ : ℝ := x / (Real.log x) ^ (A + 2)
    let y (k : ℕ) : ℝ := (k : ℝ) * x / (M : ℝ)
    have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
    have hM_lo : (Real.log x) ^ (A + 2) < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
    have hM_hi : (M : ℝ) ≤ 2 * (Real.log x) ^ (A + 2) := by
      have h1 : (1 : ℝ) ≤ (Real.log x) ^ (A + 2) := Real.one_le_rpow hlogx1 (by positivity)
      dsimp [M]; push_cast
      linarith [Nat.floor_le (Real.rpow_nonneg hlogx_pos.le (A + 2))]
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; exact _root_.div_pos hx_pos hM_pos
    have hΔ_le_y₀ : Δ ≤ y₀ :=
      div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hlogx_pos _) hM_lo.le
    have hyk_ge_min (k : ℕ) (hk : 1 ≤ k) : x / (2 * (Real.log x) ^ (A + 2)) ≤ y k := by
      calc x / (2 * (Real.log x) ^ (A + 2)) ≤ x / (M : ℝ) :=
            div_le_div_of_nonneg_left hx_pos.le (by positivity) hM_hi
        _ ≤ (k : ℝ) * x / (M : ℝ) := by
            have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
            exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hx_pos.le hk1) (by positivity)
    have hyk_ge_sqrt (k : ℕ) (hk : 1 ≤ k) : Real.sqrt x ≤ y k := by
      have h1 : x / (2 * (Real.log x) ^ (A + 2)) ≥ Real.sqrt x := by
        rw [ge_iff_le, Real.sqrt_eq_rpow, le_div_iff₀ (by positivity)]
        calc x ^ (1 / 2 : ℝ) * (2 * (Real.log x) ^ (A + 2))
            ≤ x ^ (1 / 2 : ℝ) * x ^ δ := mul_le_mul_of_nonneg_left h2log_bd (by positivity)
          _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith)
                ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
          _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
      exact h1.trans (hyk_ge_min k hk)
    have hyk_exp1 (k : ℕ) (hk : 1 ≤ k) : Real.exp 1 ≤ y k := by
      have h1 : Real.exp 10 ≤ Real.sqrt x := by
        rw [show Real.exp 10 = Real.sqrt (Real.exp 20) by
          rw [show Real.exp 20 = (Real.exp 10) ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
            Real.sqrt_sq (Real.exp_pos 10).le]]
        exact Real.sqrt_le_sqrt hx20
      exact (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10)).trans (h1.trans (hyk_ge_sqrt k hk))
    have hyk_ge2 (k : ℕ) (hk : 1 ≤ k) : 2 ≤ y k :=
      Real.exp_one_gt_two.le.trans (hyk_exp1 k hk)
    have hyk_le_x (k : ℕ) (hk : k ≤ M) : y k ≤ x := by
      dsimp [y]
      rw [div_le_iff₀ hM_pos]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hx_pos.le).trans_eq (mul_comm _ _)
    have hxθ₁_le_ykθ₂ (k : ℕ) (hk : 1 ≤ k) : x ^ θ₁ ≤ y k ^ θ₂ := by
      have h_pow : x ^ (θ₁ / θ₂) ≤ y k := by
        have h1 : x ^ (θ₁ / θ₂) ≤ x / x ^ δ := by
          have hle : x ^ (θ₁ / θ₂) * x ^ δ ≤ x ^ (θ₁ / θ₂) * x ^ (1 - θ₁ / θ₂) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
              ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)
          have hrhs : x ^ (θ₁ / θ₂) * x ^ (1 - θ₁ / θ₂) = x := by
            rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
          exact (le_div_iff₀ (by positivity)).mpr (hle.trans_eq hrhs)
        exact h1.trans ((div_le_div_of_nonneg_left hx_pos.le (by positivity) h2log_bd).trans
          (hyk_ge_min k hk))
      calc x ^ θ₁ = (x ^ (θ₁ / θ₂)) ^ θ₂ := by
            rw [← Real.rpow_mul hx_pos.le, div_mul_cancel₀ _ hθ₂_pos.ne']
        _ ≤ y k ^ θ₂ := Real.rpow_le_rpow (by positivity) h_pow hθ₂_pos.le
    have hpt (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊) :
        maxPrimeCountingLiModErrorInterval x q ≤
          (∑ k ∈ Finset.Icc 1 M, maxPrimeCountingModError (y k) q) +
            (∑ k ∈ Finset.Icc 1 M,
              |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)|) /
                (q.totient : ℝ) +
            (y₀ / (q : ℝ) + 1 / (q : ℝ) + 1 + 2 * y₀ / (q.totient : ℝ)) := by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hRHS_nn : 0 ≤ (∑ k ∈ Finset.Icc 1 M, maxPrimeCountingModError (y k) q) +
          (∑ k ∈ Finset.Icc 1 M,
            |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)|) /
              (q.totient : ℝ) +
          (y₀ / (q : ℝ) + 1 / (q : ℝ) + 1 + 2 * y₀ / (q.totient : ℝ)) := by
        refine add_nonneg (add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ maxPrimeCountingModError_nonneg _ _)
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htot_pos.le)) (by positivity)
      refine maxPrimeCountingLiModErrorInterval_le hRHS_nn fun a ha t ⟨ht2, htx⟩ ↦ ?_
      have ha_cop : IsCoprime (a : ℤ) (q : ℤ) := (Finset.mem_filter.mp ha).2.isCoprime
      by_cases ht_small : t ≤ y₀
      · have hpi_nn : 0 ≤ (primeCountingMod t q a : ℝ) := Nat.cast_nonneg _
        have hpi_bd : (primeCountingMod t q a : ℝ) ≤ t / q + 1 := by
          rw [primeCountingMod_def]
          have hsub : (Finset.Icc 1 ⌊t⌋₊).filter
                (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q]) ⊆
              (Finset.Ioc 0 ⌊t⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD q]) := fun p hp ↦ by
            have := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Icc.mp this.1).1, (Finset.mem_Icc.mp this.1).2⟩,
                this.2.2⟩
          have hcard := (Finset.card_le_card hsub).trans (card_Ioc_filter_modEq_le hq1 (a : ℤ))
          have hcardR : (((Finset.Icc 1 ⌊t⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q])).card : ℝ) ≤
              ((⌊t⌋₊ / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
          exact hcardR.trans (_root_.add_le_add (Nat.cast_div_le.trans
            (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity))) le_rfl)
        have hli_nn : 0 ≤ TauCeti.Real.logIntegral t / (q.totient : ℝ) :=
          div_nonneg (TauCeti.Real.logIntegral_nonneg ht2) htot_pos.le
        have hli_bd :
            TauCeti.Real.logIntegral t / (q.totient : ℝ) ≤ 2 * y₀ / (q.totient : ℝ) := by
          have h1 : TauCeti.Real.logIntegral t ≤ 2 * t := by
            rw [TauCeti.Real.logIntegral_def]
            have h2 := TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two ht2
            have hlog2_gt1 : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hlog2_1 : (Real.log 2)⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ (Real.log_pos one_lt_two) two_pos]; linarith
            simp only [pow_one] at h2
            calc ∫ u in (2 : ℝ)..t, (Real.log u)⁻¹ ≤ (t - 2) / Real.log 2 := h2
              _ ≤ 2 * (t - 2) := by
                  rw [div_eq_mul_inv, mul_comm (t - 2)]
                  exact mul_le_mul_of_nonneg_right hlog2_1 (sub_nonneg.mpr ht2)
              _ ≤ 2 * t := by linarith
          exact div_le_div_of_nonneg_right (by linarith) htot_pos.le
        have hpi_y₀ : (primeCountingMod t q a : ℝ) ≤ y₀ / q + 1 :=
          hpi_bd.trans (_root_.add_le_add (div_le_div_of_nonneg_right ht_small (by positivity))
            le_rfl)
        have hsum_nn : 0 ≤ (∑ k ∈ Finset.Icc 1 M, maxPrimeCountingModError (y k) q) +
            (∑ k ∈ Finset.Icc 1 M,
              |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)|) /
                (q.totient : ℝ) :=
          add_nonneg (Finset.sum_nonneg fun _ _ ↦ maxPrimeCountingModError_nonneg _ _)
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htot_pos.le)
        rw [abs_le]
        constructor <;> linarith [show (0 : ℝ) ≤ y₀ / (q : ℝ) by positivity,
          show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity,
          show (0 : ℝ) ≤ 2 * y₀ / (q.totient : ℝ) by positivity]
      · have ht_gt : y₀ < t := not_le.mp ht_small
        let k : ℕ := ⌊t * (M : ℝ) / x⌋₊
        have hk_lo : 1 ≤ k := Nat.le_floor <| by
          rw [Nat.cast_one, le_div_iff₀ hx_pos, one_mul]
          have : y₀ * (M : ℝ) > x := by
            dsimp [y₀]
            rw [gt_iff_lt, div_mul_eq_mul_div, lt_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
            exact mul_lt_mul_of_pos_left hM_lo hx_pos
          nlinarith
        have hk_hi : k ≤ M := Nat.floor_le_of_le <| by
          rw [div_le_iff₀ hx_pos, mul_comm (M : ℝ) x]
          exact mul_le_mul_of_nonneg_right htx hM_pos.le
        have hk_mem : k ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩
        have hyk_le_t : y k ≤ t := by
          dsimp [y]
          rw [div_le_iff₀ hM_pos]
          have h1 : (k : ℝ) ≤ t * (M : ℝ) / x :=
            Nat.floor_le (div_nonneg (mul_nonneg (by linarith only [ht2]) hM_pos.le) hx_pos.le)
          exact (mul_le_mul_of_nonneg_right h1 hx_pos.le).trans_eq (div_mul_cancel₀ _ hx_pos.ne')
        have ht_lt_ykΔ : t < y k + Δ := by
          have hlt1 : t * (M : ℝ) / x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlt2 : t * (M : ℝ) < ((k : ℝ) + 1) * x := (div_lt_iff₀ hx_pos).mp hlt1
          dsimp [y, Δ]
          rw [← add_div, lt_div_iff₀ hM_pos]
          linarith
        have hpi_diff_nn : 0 ≤ (primeCountingMod t q a : ℝ) - (primeCountingMod (y k) q a : ℝ) :=
          sub_nonneg.mpr (Nat.cast_le.mpr (primeCountingMod_mono hyk_le_t q a))
        have hpi_diff_le : (primeCountingMod t q a : ℝ) - (primeCountingMod (y k) q a : ℝ) ≤
            y₀ / (q : ℝ) + 1 / (q : ℝ) + 1 := by
          have hfl_le : ⌊y k⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hyk_le_t
          let Aset := (Finset.Icc 1 ⌊t⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q])
          let Bset := (Finset.Icc 1 ⌊y k⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q])
          have hBA : Bset ⊆ Aset :=
            Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfl_le)
          have hcard_diff : Aset.card - Bset.card = (Aset \ Bset).card :=
            (Finset.card_sdiff_of_subset hBA).symm
          have hsub_sdiff : Aset \ Bset ⊆ (Finset.Ioc ⌊y k⌋₊ ⌊t⌋₊).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD q]) := fun p hp ↦ by
            rcases Finset.mem_sdiff.mp hp with ⟨hpA, hpB⟩
            rcases Finset.mem_filter.mp hpA with ⟨hpI, hpr, hmod⟩
            have hnot : ¬ p ≤ ⌊y k⌋₊ := fun hle ↦
              hpB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, hle⟩,
                hpr, hmod⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨not_le.mp hnot,
              (Finset.mem_Icc.mp hpI).2⟩, hmod⟩
          have hinj : ((Finset.Ioc ⌊y k⌋₊ ⌊t⌋₊).filter
                (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD q])).card ≤
              ((Finset.Ioc 0 (⌊t⌋₊ - ⌊y k⌋₊)).filter
                (fun m : ℕ ↦ (m : ℤ) ≡ (a : ℤ) - ⌊y k⌋₊ [ZMOD q])).card := by
            refine Finset.card_le_card_of_injOn (fun n ↦ n - ⌊y k⌋₊) (fun n hn ↦ ?_)
              (fun n₁ h₁ n₂ h₂ heq ↦ ?_)
            · dsimp only
              rcases Finset.mem_filter.mp hn with ⟨hnI, hmod⟩
              rcases Finset.mem_Ioc.mp hnI with ⟨hn1, hn2⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
              rw [Int.ofNat_sub hn1.le]
              exact hmod.sub_right _
            · dsimp only at heq
              have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₁).1).1
              have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₂).1).1
              omega
          have hcard_le : Aset.card - Bset.card ≤ (⌊t⌋₊ - ⌊y k⌋₊) / q + 1 :=
            hcard_diff ▸ ((Finset.card_le_card hsub_sdiff).trans
              (hinj.trans (card_Ioc_filter_modEq_le hq1 _)))
          have hsub_eq : (primeCountingMod t q a : ℝ) - (primeCountingMod (y k) q a : ℝ) =
              ((Aset.card - Bset.card : ℕ) : ℝ) := by
            rw [Nat.cast_sub (Finset.card_le_card hBA),
              primeCountingMod_def, primeCountingMod_def]
          rw [hsub_eq]
          have h1 : ((Aset.card - Bset.card : ℕ) : ℝ) ≤ (((⌊t⌋₊ - ⌊y k⌋₊) / q : ℕ) : ℝ) + 1 := by
            exact_mod_cast hcard_le
          have h2 : (((⌊t⌋₊ - ⌊y k⌋₊ : ℕ) : ℝ)) ≤ t - y k + 1 := by
            rw [Nat.cast_sub hfl_le]
            have hfl_t : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
            have hfl_yk : y k - 1 < (⌊y k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (y k)]
            linarith
          have h3 : (((⌊t⌋₊ - ⌊y k⌋₊) / q : ℕ) : ℝ) ≤ (y₀ + 1) / (q : ℝ) :=
            Nat.cast_div_le.trans (div_le_div_of_nonneg_right
              (h2.trans (by linarith [ht_lt_ykΔ, hΔ_le_y₀])) (by positivity))
          linarith [show (y₀ + 1) / (q : ℝ) = y₀ / (q : ℝ) + 1 / (q : ℝ) by ring]
        have hli_diff_eq : TauCeti.Real.logIntegral t - TauCeti.Real.logIntegral (y k) =
            ∫ u in y k..t, (Real.log u)⁻¹ := by
          have hyk2 := hyk_ge2 k hk_lo
          have hII_t : IntervalIntegrable (fun u ↦ (Real.log u)⁻¹) MeasureTheory.volume 2 t := by
            simpa only [pow_one] using
              TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith only [ht2])
          have hII_yk :
              IntervalIntegrable (fun u ↦ (Real.log u)⁻¹) MeasureTheory.volume 2 (y k) := by
            simpa only [pow_one] using
              TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith only [hyk2])
          rw [TauCeti.Real.logIntegral_def, TauCeti.Real.logIntegral_def]
          exact intervalIntegral.integral_interval_sub_left hII_t hII_yk
        have hli_diff_nn : 0 ≤ (TauCeti.Real.logIntegral t - TauCeti.Real.logIntegral (y k)) /
            (q.totient : ℝ) := by
          have hyk2 := hyk_ge2 k hk_lo
          rw [hli_diff_eq]
          have hnn :=
            TauCeti.Real.integral_inv_log_pow_nonneg 1 (by linarith only [hyk2]) hyk_le_t
          simp only [pow_one] at hnn
          exact div_nonneg hnn htot_pos.le
        have hli_diff_le : (TauCeti.Real.logIntegral t - TauCeti.Real.logIntegral (y k)) /
            (q.totient : ℝ) ≤ y₀ / (q.totient : ℝ) := by
          have hyk2 := hyk_ge2 k hk_lo
          have hlog_yk1 : 1 ≤ Real.log (y k) := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hyk_exp1 k hk_lo)
          have hbd1 : TauCeti.Real.logIntegral t - TauCeti.Real.logIntegral (y k) ≤ y₀ := by
            rw [hli_diff_eq]
            have h1 :=
              TauCeti.Real.integral_inv_log_pow_le 1 (by linarith only [hyk2]) hyk_le_t
            simp only [pow_one] at h1
            exact h1.trans ((_root_.div_le_self (by linarith only [hyk_le_t, hyk2])
              hlog_yk1).trans (by linarith only [ht_lt_ykΔ, hΔ_le_y₀]))
          exact div_le_div_of_nonneg_right hbd1 htot_pos.le
        have hyk_err : |(primeCountingMod (y k) q a : ℝ) -
              TauCeti.Real.logIntegral (y k) / (q.totient : ℝ)| ≤
            maxPrimeCountingModError (y k) q +
              |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)| /
                (q.totient : ℝ) := by
          have h1 := abs_primeCountingMod_sub_le_maxPrimeCountingModError (y k) hq1 ha_cop
          have h2 : |(Nat.primeCounting ⌊y k⌋₊ : ℝ) / (q.totient : ℝ) -
                TauCeti.Real.logIntegral (y k) / (q.totient : ℝ)| =
              |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)| /
                (q.totient : ℝ) := by
            rw [← sub_div, abs_div, abs_of_pos htot_pos]
          calc |(primeCountingMod (y k) q a : ℝ) - TauCeti.Real.logIntegral (y k) / q.totient|
              ≤ |(primeCountingMod (y k) q a : ℝ) - (Nat.primeCounting ⌊y k⌋₊ : ℝ) / q.totient| +
                  |(Nat.primeCounting ⌊y k⌋₊ : ℝ) / q.totient -
                    TauCeti.Real.logIntegral (y k) / q.totient| := abs_sub_le _ _ _
            _ ≤ _ := _root_.add_le_add h1 h2.le
        have hsum_k1 : maxPrimeCountingModError (y k) q ≤
            ∑ j ∈ Finset.Icc 1 M, maxPrimeCountingModError (y j) q :=
          Finset.single_le_sum (fun j _ ↦ maxPrimeCountingModError_nonneg (y j) q) hk_mem
        have hsum_k2 : |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)| /
              (q.totient : ℝ) ≤
            (∑ j ∈ Finset.Icc 1 M,
              |(Nat.primeCounting ⌊y j⌋₊ : ℝ) - TauCeti.Real.logIntegral (y j)|) /
                (q.totient : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.single_le_sum
              (f := fun j ↦ |(Nat.primeCounting ⌊y j⌋₊ : ℝ) - TauCeti.Real.logIntegral (y j)|)
              (fun _ _ ↦ abs_nonneg _) hk_mem) htot_pos.le
        have hid : (primeCountingMod t q a : ℝ) - TauCeti.Real.logIntegral t / (q.totient : ℝ) =
            ((primeCountingMod (y k) q a : ℝ) -
              TauCeti.Real.logIntegral (y k) / (q.totient : ℝ)) +
            ((primeCountingMod t q a : ℝ) - (primeCountingMod (y k) q a : ℝ)) -
            (TauCeti.Real.logIntegral t - TauCeti.Real.logIntegral (y k)) / (q.totient : ℝ) := by
          ring
        rw [abs_le] at hyk_err ⊢
        have h0a : 0 ≤ y₀ / (q : ℝ) := by positivity
        have h0b : 0 ≤ 1 / (q : ℝ) := by positivity
        have h0c : 0 ≤ y₀ / (q.totient : ℝ) := by positivity
        have h2y0 : 2 * y₀ / (q.totient : ℝ) = 2 * (y₀ / (q.totient : ℝ)) := mul_div_assoc 2 y₀ _
        constructor <;> linarith only [hid, hyk_err.1, hyk_err.2, hpi_diff_nn, hpi_diff_le,
          hli_diff_nn, hli_diff_le, hsum_k1, hsum_k2, h0a, h0b, h0c, h2y0]
    have hsum1 : (∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊,
          ∑ k ∈ Finset.Icc 1 M, maxPrimeCountingModError (y k) q) ≤
        (2 : ℝ) ^ (2 * A + 3) * C_eh * x / (Real.log x) ^ A := by
      rw [Finset.sum_comm]
      have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
          (∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, maxPrimeCountingModError (y k) q) ≤
            (2 : ℝ) ^ (2 * A + 2) * C_eh * x / (Real.log x) ^ (2 * A + 2) := by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
        have hyk2 := hyk_ge2 k hk1
        have hyk_x := hyk_le_x k hkM
        have hsub : Finset.Icc 1 ⌊x ^ θ₁⌋₊ ⊆ Finset.Icc 1 ⌊(y k) ^ θ₂⌋₊ :=
          Finset.Icc_subset_Icc_right (Nat.floor_mono (hxθ₁_le_ykθ₂ k hk1))
        have hlog_yk : Real.log x / 2 ≤ Real.log (y k) := by
          have hsq := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) (hyk_ge_sqrt k hk1)
          rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos] at hsq
          linarith
        have hpow_log : (Real.log x) ^ (2 * A + 2) ≤
            (2 : ℝ) ^ (2 * A + 2) * (Real.log (y k)) ^ (2 * A + 2) := by
          calc (Real.log x) ^ (2 * A + 2) = (2 * (Real.log x / 2)) ^ (2 * A + 2) := by ring_nf
            _ = (2 : ℝ) ^ (2 * A + 2) * (Real.log x / 2) ^ (2 * A + 2) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ (2 : ℝ) ^ (2 * A + 2) * (Real.log (y k)) ^ (2 * A + 2) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlog_yk
                  (by positivity)) (by positivity)
        have hEH_yk := hEH (y k) hyk2
        calc ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, maxPrimeCountingModError (y k) q
            ≤ ∑ q ∈ Finset.Icc 1 ⌊(y k) ^ θ₂⌋₊, maxPrimeCountingModError (y k) q :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun _ _ _ ↦ maxPrimeCountingModError_nonneg _ _
          _ ≤ C_eh * y k / (Real.log (y k)) ^ (2 * A + 2) := hEH_yk
          _ ≤ C_eh * x / ((Real.log x) ^ (2 * A + 2) / (2 : ℝ) ^ (2 * A + 2)) := by
              have hdiv_pos : 0 < (Real.log x) ^ (2 * A + 2) / (2 : ℝ) ^ (2 * A + 2) := by
                positivity
              have hdiv_le : (Real.log x) ^ (2 * A + 2) / (2 : ℝ) ^ (2 * A + 2) ≤
                  (Real.log (y k)) ^ (2 * A + 2) := (div_le_iff₀' (by positivity)).mpr hpow_log
              exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hyk_x hC_eh.le)
                hdiv_pos hdiv_le
          _ = (2 : ℝ) ^ (2 * A + 2) * C_eh * x / (Real.log x) ^ (2 * A + 2) := by
              rw [div_div_eq_mul_div]; ring
      calc ∑ k ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, maxPrimeCountingModError (y k) q
          ≤ (M : ℝ) * ((2 : ℝ) ^ (2 * A + 2) * C_eh * x / (Real.log x) ^ (2 * A + 2)) := by
            simpa using Finset.sum_le_sum hterm
        _ ≤ (2 * (Real.log x) ^ (A + 2)) *
              ((2 : ℝ) ^ (2 * A + 2) * C_eh * x / (Real.log x) ^ (2 * A + 2)) :=
            mul_le_mul_of_nonneg_right hM_hi (by positivity)
        _ = (2 : ℝ) ^ (2 * A + 3) * C_eh * x / (Real.log x) ^ A := by
            have hadd : (Real.log x) ^ (2 * A + 2) =
                (Real.log x) ^ (A + 2) * (Real.log x) ^ A := by
              rw [← Real.rpow_add hlogx_pos]; congr 1; ring
            have h2pow : (2 : ℝ) * (2 : ℝ) ^ (2 * A + 2) = (2 : ℝ) ^ (2 * A + 3) := by
              calc (2 : ℝ) * (2 : ℝ) ^ (2 * A + 2)
                  = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * A + 2) := by rw [Real.rpow_one]
                _ = (2 : ℝ) ^ (1 + (2 * A + 2)) := (Real.rpow_add two_pos _ _).symm
                _ = (2 : ℝ) ^ (2 * A + 3) := by congr 1; ring
            rw [hadd]
            calc (2 * (Real.log x) ^ (A + 2)) *
                  ((2 : ℝ) ^ (2 * A + 2) * C_eh * x /
                    ((Real.log x) ^ (A + 2) * (Real.log x) ^ A))
                = (2 * (2 : ℝ) ^ (2 * A + 2)) * C_eh * x *
                    ((Real.log x) ^ (A + 2) / (Real.log x) ^ (A + 2)) /
                    (Real.log x) ^ A := by ring
              _ = (2 : ℝ) ^ (2 * A + 3) * C_eh * x / (Real.log x) ^ A := by
                  rw [h2pow, div_self (Real.rpow_pos_of_pos hlogx_pos _).ne', mul_one]
    have hfl_le_x : (⌊x ^ θ₁⌋₊ : ℝ) ≤ x :=
      (Nat.floor_le (Real.rpow_nonneg hx_pos.le _)).trans <|
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hθ₁_lt.le).trans_eq (Real.rpow_one x)
    have htot_sum : (∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, (q.totient : ℝ)⁻¹) ≤ 24 * Real.log x := by
      have hfl1 : 1 ≤ ⌊x ^ θ₁⌋₊ := Nat.le_floor
        (by simpa only [Nat.cast_one] using Real.one_le_rpow (by linarith) hθ₁_pos.le)
      have h2 := Real.log_le_log (Nat.cast_pos.mpr hfl1) hfl_le_x
      linarith only [sum_Icc_inv_totient_le ⌊x ^ θ₁⌋₊, h2, hlogx1]
    have hsum2 : (∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊,
          (∑ k ∈ Finset.Icc 1 M,
            |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)|) /
              (q.totient : ℝ)) ≤
        48 * C_sw * K_sw * x / (Real.log x) ^ A := by
      have hsw_k (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
          |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)| ≤
            C_sw * x * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log x)) := by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
        have hlog_yk1 : ((1 : ℕ) : ℝ) ≤ (Real.log (y k)) ^ (1 : ℝ) := by
          rw [Real.rpow_one, Nat.cast_one]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hyk_exp1 k hk1)
        have hsw_1 := hSW (y k) (hyk_ge2 k hk1) 1 le_rfl hlog_yk1 0 isCoprime_one_right
        rw [primeCounting_floor_eq_primeCountingMod_one, Nat.totient_one, Nat.cast_one,
          div_one] at hsw_1
        have hlog_yk_ge : Real.log x / 2 ≤ Real.log (y k) := by
          have hsq := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) (hyk_ge_sqrt k hk1)
          rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos] at hsq
          linarith only [hsq]
        have hsqrt_le : Real.sqrt (Real.log x) / Real.sqrt 2 ≤ Real.sqrt (Real.log (y k)) := by
          rw [← Real.sqrt_div hlogx_pos.le]; exact Real.sqrt_le_sqrt hlog_yk_ge
        have hexp_le : Real.exp (-c₃ * Real.sqrt (Real.log (y k))) ≤
            Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log x)) :=
          Real.exp_le_exp.mpr (by
            nlinarith [show (c₃ / Real.sqrt 2) * Real.sqrt (Real.log x) =
              c₃ * (Real.sqrt (Real.log x) / Real.sqrt 2) by ring])
        calc |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)|
            ≤ C_sw * y k * Real.exp (-c₃ * Real.sqrt (Real.log (y k))) := hsw_1
          _ ≤ C_sw * x * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hyk_le_x k hkM) hC_sw.le) hexp_le
                (by positivity) (by positivity)
      have hsw_sum : (∑ k ∈ Finset.Icc 1 M,
            |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)|) ≤
          2 * (Real.log x) ^ (A + 2) *
            (C_sw * x * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log x))) := by
        calc ∑ k ∈ Finset.Icc 1 M, _ ≤ (M : ℝ) *
              (C_sw * x * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log x))) := by
              simpa using Finset.sum_le_sum hsw_k
          _ ≤ _ := mul_le_mul_of_nonneg_right hM_hi (by positivity)
      have hsum_div : ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊,
            (∑ k ∈ Finset.Icc 1 M,
              |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)|) /
                (q.totient : ℝ) =
          (∑ k ∈ Finset.Icc 1 M,
              |(Nat.primeCounting ⌊y k⌋₊ : ℝ) - TauCeti.Real.logIntegral (y k)|) *
            ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, (q.totient : ℝ)⁻¹ := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      rw [hsum_div]
      have hx3' : 3 ≤ x := by
        have h1 : (2 : ℝ) ^ 2 ≤ Real.exp 2 := by
          simpa [← Real.exp_nat_mul] using
            pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
        exact (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2).trans
          (h1.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hx20))
      have hK_bd := hK_sw_bd x hx3'
      calc (∑ k ∈ Finset.Icc 1 M, _) * ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, (q.totient : ℝ)⁻¹
          ≤ (2 * (Real.log x) ^ (A + 2) *
              (C_sw * x * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log x)))) *
              (24 * Real.log x) := mul_le_mul hsw_sum htot_sum (by positivity) (by positivity)
        _ = 48 * C_sw * x * ((Real.log x) ^ (A + 3) *
              Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log x))) := by
            have hadd : (Real.log x) ^ (A + 3) = (Real.log x) ^ (A + 2) * Real.log x := by
              calc (Real.log x) ^ (A + 3)
                  = (Real.log x) ^ ((A + 2) + 1) := by congr 1; ring
                _ = (Real.log x) ^ (A + 2) * (Real.log x) ^ (1 : ℝ) :=
                    Real.rpow_add hlogx_pos _ _
                _ = (Real.log x) ^ (A + 2) * Real.log x := by rw [Real.rpow_one]
            rw [hadd]; ring
        _ = 48 * C_sw * x * ((Real.log x) ^ (2 * A + 3) *
              Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log x))) / (Real.log x) ^ A := by
            have hadd : (Real.log x) ^ (2 * A + 3) =
                (Real.log x) ^ (A + 3) * (Real.log x) ^ A := by
              rw [← Real.rpow_add hlogx_pos]; congr 1; ring
            rw [hadd]; field_simp [(Real.rpow_pos_of_pos hlogx_pos A).ne']
        _ ≤ 48 * C_sw * x * K_sw / (Real.log x) ^ A := by gcongr
        _ = 48 * C_sw * K_sw * x / (Real.log x) ^ A := by ring
    have hsum3 : (∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊,
          (y₀ / (q : ℝ) + 1 / (q : ℝ) + 1 + 2 * y₀ / (q.totient : ℝ))) ≤
        74 * x / (Real.log x) ^ A := by
      have hq_le (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊) :
          y₀ / (q : ℝ) + 1 / (q : ℝ) + 1 + 2 * y₀ / (q.totient : ℝ) ≤
            3 * y₀ * (q.totient : ℝ)⁻¹ + 2 := by
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
        have hinv1 : (q : ℝ)⁻¹ ≤ (q.totient : ℝ)⁻¹ :=
          inv_anti₀ htot_pos (Nat.cast_le.mpr (Nat.totient_le q))
        have hinv2 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hq1) (by positivity)
        have hy0_inv : y₀ / (q : ℝ) ≤ y₀ / (q.totient : ℝ) :=
          mul_le_mul_of_nonneg_left hinv1 (by positivity)
        have h3 : y₀ / (q.totient : ℝ) = y₀ * (q.totient : ℝ)⁻¹ := div_eq_mul_inv _ _
        have h4 : 2 * y₀ / (q.totient : ℝ) = 2 * (y₀ * (q.totient : ℝ)⁻¹) := by ring
        linarith only [hinv2, hy0_inv, h3, h4]
      calc ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊,
            (y₀ / (q : ℝ) + 1 / (q : ℝ) + 1 + 2 * y₀ / (q.totient : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, (3 * y₀ * (q.totient : ℝ)⁻¹ + 2) :=
            Finset.sum_le_sum hq_le
        _ = 3 * y₀ * (∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, (q.totient : ℝ)⁻¹) +
              2 * (⌊x ^ θ₁⌋₊ : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]; ring
        _ ≤ 3 * (x / (Real.log x) ^ (A + 2)) * (24 * Real.log x) + 2 * x ^ θ₁ := by
            gcongr; exact Nat.floor_le (by positivity)
        _ ≤ 72 * x / (Real.log x) ^ A + 2 * x / (Real.log x) ^ A := by
            have h72 : 3 * (x / (Real.log x) ^ (A + 2)) * (24 * Real.log x) ≤
                72 * x / (Real.log x) ^ A := by
              have hadd : (Real.log x) ^ (A + 2) =
                  (Real.log x) ^ A * (Real.log x * Real.log x) := by
                rw [Real.rpow_add hlogx_pos, Real.rpow_two, sq]
              rw [hadd]
              calc 3 * (x / ((Real.log x) ^ A * (Real.log x * Real.log x))) * (24 * Real.log x)
                  = (72 * x / (Real.log x) ^ A) / Real.log x := by
                      field_simp [hlogx_pos.ne', (Real.rpow_pos_of_pos hlogx_pos A).ne']; ring
                _ ≤ 72 * x / (Real.log x) ^ A := _root_.div_le_self (by positivity) hlogx1
            have h2x : 2 * x ^ θ₁ ≤ 2 * x / (Real.log x) ^ A :=
              (mul_le_mul_of_nonneg_left hxθ₁_bd (by norm_num)).trans_eq
                (mul_div_assoc' 2 x _)
            exact _root_.add_le_add h72 h2x
        _ = 74 * x / (Real.log x) ^ A := by ring
    have htot := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
    calc ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, maxPrimeCountingLiModErrorInterval x q
        ≤ (2 : ℝ) ^ (2 * A + 3) * C_eh * x / (Real.log x) ^ A +
            48 * C_sw * K_sw * x / (Real.log x) ^ A + 74 * x / (Real.log x) ^ A := by
          linarith only [htot, hsum1, hsum2, hsum3]
      _ = C_big * x / (Real.log x) ^ A := by dsimp [C_big]; ring
      _ ≤ max C_big C_small * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le) (by positivity)
  · have hx_lt : x < X_thr := not_le.mp hbig
    have hfl_le : (⌊x ^ θ₁⌋₊ : ℝ) ≤ X_thr ^ θ₁ :=
      (Nat.floor_le (Real.rpow_nonneg hx_pos.le _)).trans
        (Real.rpow_le_rpow hx_pos.le hx_lt.le hθ₁_pos.le)
    have hpt : ∀ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, maxPrimeCountingLiModErrorInterval x q ≤ 2 * X_thr :=
      fun q _ ↦ maxPrimeCountingLiModErrorInterval_le (by linarith only [hX_thr2])
        fun a _ t ⟨ht2, htx⟩ ↦ by
        have hpi_le : (primeCountingMod t q a : ℝ) ≤ X_thr := by
          rw [primeCountingMod_def]
          have hcard : ((Finset.Icc 1 ⌊t⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q])).card ≤ ⌊t⌋₊ := by
            refine (Finset.card_filter_le _ _).trans_eq ?_
            rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact (Nat.cast_le.mpr hcard).trans ((Nat.floor_le (by positivity)).trans
            (htx.trans hx_lt.le))
        have hli_le : TauCeti.Real.logIntegral t / (q.totient : ℝ) ≤ 2 * X_thr := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · simp only [Nat.totient_zero, Nat.cast_zero, div_zero]; linarith only [hX_thr2]
          · have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
            have h1 : TauCeti.Real.logIntegral t ≤ (t - 2) / Real.log 2 := by
              rw [TauCeti.Real.logIntegral_def]
              simpa only [pow_one] using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two ht2
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
            have h2 : (t - 2) / Real.log 2 ≤ 2 * X_thr := by
              calc (t - 2) / Real.log 2 ≤ (t - 2) / (1 / 2) :=
                    div_le_div_of_nonneg_left (by linarith only [ht2]) (by norm_num) hlog2
                _ = 2 * (t - 2) := by ring
                _ ≤ 2 * X_thr := by linarith only [htx, hx_lt]
            exact (_root_.div_le_self (TauCeti.Real.logIntegral_nonneg ht2) htot1).trans
              (h1.trans h2)
        have hpi_nn : 0 ≤ (primeCountingMod t q a : ℝ) := Nat.cast_nonneg _
        have hli_nn : 0 ≤ TauCeti.Real.logIntegral t / (q.totient : ℝ) :=
          div_nonneg (TauCeti.Real.logIntegral_nonneg ht2) (Nat.cast_nonneg _)
        rw [abs_le]; constructor <;> linarith only [hpi_nn, hpi_le, hli_nn, hli_le]
    have hcard_le : ((Finset.Icc 1 ⌊x ^ θ₁⌋₊).card : ℝ) ≤ X_thr ^ θ₁ := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hfl_le
    have hx_div : 2 / (Real.log X_thr) ^ A ≤ x / (Real.log x) ^ A :=
      div_le_div₀ (by positivity) hx (Real.rpow_pos_of_pos hlogx_pos _)
        (Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hx_lt.le) hA.le)
    calc ∑ q ∈ Finset.Icc 1 ⌊x ^ θ₁⌋₊, maxPrimeCountingLiModErrorInterval x q
        ≤ ((Finset.Icc 1 ⌊x ^ θ₁⌋₊).card : ℝ) * (2 * X_thr) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ X_thr ^ θ₁ * (2 * X_thr) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ C_small * (2 / (Real.log X_thr) ^ A) := by
          dsimp [C_small]
          have heq : (((Real.log X_thr) ^ A / 2) * (X_thr ^ θ₁ * (2 * X_thr))) *
              (2 / (Real.log X_thr) ^ A) = X_thr ^ θ₁ * (2 * X_thr) := by
            field_simp [(Real.rpow_pos_of_pos hlogX_pos A).ne']
          linarith [show (0 : ℝ) ≤ 2 / (Real.log X_thr) ^ A by positivity]
      _ ≤ max C_big C_small * (x / (Real.log x) ^ A) :=
          mul_le_mul (le_max_right _ _) hx_div (by positivity) (by positivity)
      _ = max C_big C_small * x / (Real.log x) ^ A := mul_div_assoc' _ _ _

end Nat

namespace Sieve

/-- Equivalence between the Chebyshev-count Elliott–Halberstam conjecture
`_root_.ElliottHalberstamConjecture` (`BoundedPrimeGaps.ElliottHalberstam`) and the
logarithmic-integral interval Elliott–Halberstam conjecture `Nat.ElliottHalberstamConjecture`
(`LogIntegralEquidistribution`). -/
theorem elliottHalberstamConjecture_iff_nat :
    _root_.ElliottHalberstamConjecture ↔ Nat.ElliottHalberstamConjecture := by
  constructor
  · intro hEH
    rw [Nat.elliottHalberstamConjecture_iff_forall]
    intro ϑ hϑ
    rcases Set.mem_Ioo.mp hϑ with ⟨_, hϑ1⟩
    let θ : ℝ := (ϑ + 1) / 2
    have hθ1 : θ < 1 := by dsimp [θ]; linarith
    have hlt : ϑ < θ := by dsimp [θ]; linarith
    exact (hEH.level hθ1).elliottHalberstamAt_of_lt hlt
  · intro hNat
    rw [_root_.elliottHalberstamConjecture_iff]
    intro θ hθ0 hθ1
    exact Nat.elliottHalberstamAt_imp_hasPrimeDistributionLevel
      (hNat.elliottHalberstamAt ⟨hθ0, hθ1⟩)

/-- Concrete sharpness witness at $\theta = 1$: both the Chebyshev-count distribution level
`Nat.HasPrimeDistributionLevel 1` and the logarithmic-integral predicate
`Nat.ElliottHalberstamAt 1` are unconditionally false. -/
theorem not_elliottHalberstamConjecture_at_one :
    ¬ Nat.HasPrimeDistributionLevel 1 ∧ ¬ Nat.ElliottHalberstamAt 1 :=
  ⟨Nat.not_hasPrimeDistributionLevel_one, Nat.not_elliottHalberstamAt_of_one_le le_rfl⟩

/-- Concrete unconditional witness at $\theta = 1 / 3$: `Nat.HasPrimeDistributionLevel (1 / 3)`
holds unconditionally under standard Lean axioms. -/
theorem hasPrimeDistributionLevel_one_third : Nat.HasPrimeDistributionLevel (1 / 3) :=
  Nat.hasPrimeDistributionLevel_of_lt_half (by norm_num)

end Sieve
