module

public import PaperLib.NumberTheory.Automorphic.SL3Maass.MaassCuspForm
public import PaperLib.NumberTheory.Automorphic.SL3Maass.TwistedLocalFactor
public import PaperLib.NumberTheory.DirichletCharacter.OddSquareSum

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.Automorphic.EvenSymRankin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LFunctions.Data.Growth
import TauCeti.NumberTheory.LSeries.EulerProduct

/-!
# $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass Cusp Form Pillars and Twisted First Moments

This module establishes elementary Abel partial summation and hypothesis-sharpness witnesses
under standard Lean axioms, registers the existence pillar
`PaperLib.AutomorphicForm.exists_selfDual_isSL3MaassCuspForm`
for self-dual $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp forms, derives both
`PaperLib.AutomorphicForm.sl3MaassCuspForm_kimSarnak_and_quadTwist_lFunction` and
`PaperLib.AutomorphicForm.liuWangYe_sl3_prime_sq_sum` as `@[megatheorem_corollary]` consequences
of `PaperLib.AutomorphicForm.sl3MaassCuspForm_evenSymRankinSelberg`, and deduces further
corollaries for Kim–Sarnak prime bounds, real central $L$-values, and weighted prime-square sums.

## Main results

- **Abel partial summation and sharpness witnesses (under standard Lean axioms)**:
  `PaperLib.AutomorphicForm.summable_prime_div_rpow_of_log_log_asymp`,
  `PaperLib.AutomorphicForm.sum_prime_mul_log_div_le_of_log_log_asymp`,
  `PaperLib.AutomorphicForm.huaHuang_twisted_first_moment_zero_test`,
  `PaperLib.AutomorphicForm.not_liuWangYe_of_zero`,
  `PaperLib.AutomorphicForm.not_liuWangYe_of_unit`,
  `PaperLib.AutomorphicForm.exists_unitaryKimSarnak_coeff_im_ne_zero`.
- **Canonical megatheorem pillar**:
  `PaperLib.AutomorphicForm.exists_selfDual_isSL3MaassCuspForm`.
- **Reduced Rankin–Selberg `@[megatheorem_corollary]` theorems**:
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_kimSarnak_and_quadTwist_lFunction`,
  `PaperLib.AutomorphicForm.liuWangYe_sl3_prime_sq_sum`.
- **Standard `@[megatheorem_corollary]` consequences**:
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_satisfiesUnitaryKimSarnakAt`,
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_norm_coeff_one_le`,
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_abs_re_coeff_one_le`,
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_coeff_re_bounds`,
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_coeff_im_eq_zero`,
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_quadTwist_lFunction_eq_meromorphicContinuation`,
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_quadTwist_lFunction_half_im`,
  `PaperLib.AutomorphicForm.sl3MaassCuspForm_quadTwist_norm_lFunction_half`,
  `PaperLib.AutomorphicForm.liuWangYe_summable_coeff_sq_div_rpow`,
  `PaperLib.AutomorphicForm.liuWangYe_sum_coeff_sq_mul_log_div_le`.

## References

- A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. **20** (1956), 47–87,
  doi:10.18311/jims/1956/16985.
- S. S. Gelbart and H. Jacquet, *A relation between automorphic representations of
  $\mathrm{GL}(2)$ and $\mathrm{GL}(3)$*, Ann. Sci. École Norm. Sup. (4) **11** (1978), 471–542,
  doi:10.24033/asens.1355.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. **103** (1981), 499–558, doi:10.2307/2374103.
- H. H. Kim, *Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth of
  $\mathrm{GL}_2$*, with Appendix 1 by D. Ramakrishnan and Appendix 2 by H. H. Kim and P. Sarnak,
  J. Amer. Math. Soc. **16** (2003), 139–183, doi:10.1090/s0894-0347-02-00410-1.
- J. Liu, Y. Wang, and Y. Ye, *A proof of Selberg's orthogonality for automorphic $L$-functions*,
  Manuscripta Math. **118** (2005), 135–149, doi:10.1007/s00229-005-0563-4.
- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge Studies in Advanced Mathematics **99**, Cambridge University Press, 2006.
- D. Ginzburg, S. Rallis, and D. Soudry, *On explicit lifts of cusp forms from $\mathrm{GL}_m$ to
  classical groups*, Ann. of Math. (2) **150** (1999), 807–866, doi:10.2307/121057.
- D. Ramakrishnan, *An exercise concerning the selfdual cusp forms on $\mathrm{GL}(3)$*,
  Indian J. Pure Appl. Math. **45** (2014), 777–785, doi:10.1007/s13226-014-0088-1.
- S. Hua and B. Huang, *Determination of $\mathrm{GL}(3)$ cusp forms by central values of
  quadratic twisted $L$-functions*, Int. Math. Res. Not. IMRN **2023**, no. 9, 7976–8007,
  doi:10.1093/imrn/rnac077.

## Tags

SL(3, Z), Hecke-Maass cusp forms, twisted first moment, Kim-Sarnak bound, Selberg orthogonality
-/

public section

namespace PaperLib.AutomorphicForm

open PaperLib.DirichletCharacter PaperLib.Nat PaperLib.LSeries

/-! ### 1. Elementary Abel Partial Summation and Sharpness Witnesses -/

section AbelAndWitnesses

private lemma sum_Ico_sub_telescope (f : ℕ → ℝ) {N : ℕ} (hN : 3 ≤ N) :
    ∑ n ∈ Finset.Ico 3 N, (f (n + 1) - f n) = f N - f 3 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma dyadic_prime_block_sum_le {a : ℕ → ℝ} (ha : ∀ p : ℕ, p.Prime → 0 ≤ a p) {C : ℝ}
    (hC : 0 ≤ C)
    (hlog : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, a p / (p : ℝ)) - Real.log (Real.log x)| ≤ C)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, a p / (p : ℝ) ≤ 2 + 2 * C := by
  let S : ℕ → ℝ := fun N ↦ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, a p / (p : ℝ)
  have hS_bound : ∀ N : ℕ, 2 ≤ N → |S N - Real.log (Real.log (N : ℝ))| ≤ C := fun N hN ↦ by
    have h := hlog (N : ℝ) (by exact_mod_cast hN)
    rwa [Nat.floor_natCast] at h
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hsub : (Finset.Ico (2 ^ 1) (2 ^ (1 + 1))).filter Nat.Prime ⊆
        (Finset.Icc 2 4).filter Nat.Prime := fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    have hle1 : ∑ p ∈ (Finset.Ico (2 ^ 1) (2 ^ (1 + 1))).filter Nat.Prime, a p / (p : ℝ) ≤ S 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        div_nonneg (ha p (Finset.mem_filter.mp hp).2) (Nat.cast_nonneg p)
    have h4 : S 4 ≤ Real.log (Real.log (4 : ℝ)) + C := by
      have hb := (abs_le.mp (hS_bound 4 (by omega))).2
      push_cast at hb; linarith
    have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have hlog4_le : Real.log (4 : ℝ) ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [Real.log_le_sub_one_of_pos hlog4_pos]
  · have h2m_ge4 : 4 ≤ 2 ^ m :=
      (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) hm2)
    have h2m_ge2 : 2 ≤ 2 ^ m := by omega
    have h2m1_ge2 : 2 ≤ 2 ^ (m + 1) :=
      h2m_ge2.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hsub : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime ⊆
        (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime := fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hp ⊢
      have hp_ne : p ≠ 2 ^ m := by
        rintro rfl
        have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp (dvd_pow_self 2 (by omega))
        omega
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    have hunion : (Finset.Icc 2 (2 ^ (m + 1))).filter Nat.Prime =
        (Finset.Icc 2 (2 ^ m)).filter Nat.Prime ∪
          (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hp2, hp_le⟩, hpr⟩
        by_cases h : p ≤ 2 ^ m
        · exact Or.inl ⟨⟨hp2, h⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, hp_le⟩, hpr⟩
      · rintro (⟨⟨hp2, hp_le⟩, hpr⟩ | ⟨⟨_, hp_le⟩, hpr⟩)
        · exact ⟨⟨hp2, hp_le.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩, hpr⟩
        · exact ⟨⟨by omega, hp_le⟩, hpr⟩
    have hdisj : Disjoint ((Finset.Icc 2 (2 ^ m)).filter Nat.Prime)
        ((Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
    have hS_split : S (2 ^ (m + 1)) = S (2 ^ m) +
        ∑ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, a p / (p : ℝ) := by
      dsimp only [S]; rw [hunion, Finset.sum_union hdisj]
    have hblk_le : ∑ p ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, a p / (p : ℝ) ≤
        S (2 ^ (m + 1)) - S (2 ^ m) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        div_nonneg (ha p (Finset.mem_filter.mp hp).2) (Nat.cast_nonneg p)
      linarith
    have hhi := (abs_le.mp (hS_bound (2 ^ (m + 1)) h2m1_ge2)).2
    have hlo := (abs_le.mp (hS_bound (2 ^ m) h2m_ge2)).1
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hdiff : Real.log (Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) -
        Real.log (Real.log ((2 ^ m : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
        ← Real.log_div (mul_pos hm1_pos hlog2).ne' (mul_pos hm_pos hlog2).ne',
        mul_div_mul_right _ _ hlog2.ne']
      have hsub1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have hdiv_eq : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne']; ring
      have hinv_le : (1 : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hm)
      linarith
    linarith

/-- Elementary Abel summation (dyadic block method): if a nonnegative prime-indexed sequence $a_p$
satisfies $\sum_{p \le x} a_p / p = \log\log x + O(1)$ for all $x \ge 2$, then
$\sum_{p} a_p / p^s$ converges unconditionally for every real $s > 1$. -/
theorem summable_prime_div_rpow_of_log_log_asymp {a : ℕ → ℝ}
    (ha : ∀ p : ℕ, p.Prime → 0 ≤ a p)
    (hlog : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, a p / (p : ℝ)) - Real.log (Real.log x)| ≤ C)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ a p / ((p : ℕ) : ℝ) ^ s) := by
  obtain ⟨C, hClog⟩ := hlog
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hClog 2 le_rfl)
  set r : ℝ := (2 : ℝ) ^ (-(s - 1))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    calc (2 : ℝ) ^ (-(s - 1)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 := Real.rpow_zero 2
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  refine summable_of_sum_le (c := (2 + 2 * C) / (1 - r))
    (fun p ↦ div_nonneg (ha p.1 p.2) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) fun T ↦ ?_
  let M : ℕ := T.sup (fun p : Nat.Primes ↦ (p : ℕ)) + 1
  let B : ℕ → Finset ℕ := fun m ↦ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) B := by
    intro m₁ _ m₂ _ hne; change Disjoint (B m₁) (B m₂); rw [Finset.disjoint_left]
    intro n hn₁ hn₂; simp only [B, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) hlt; omega
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) hgt; omega
  have hsub : T.image (fun p : Nat.Primes ↦ (p : ℕ)) ⊆ (Finset.Icc 1 M).biUnion B := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hpT, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (p : ℕ), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hlog1 : 1 ≤ Nat.log 2 (p : ℕ) :=
        Nat.le_log_of_pow_le one_lt_two (by simpa using p.2.two_le)
      have hle_sup : (p : ℕ) ≤ T.sup (fun q : Nat.Primes ↦ (q : ℕ)) :=
        Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hpT
      have hlog_le : Nat.log 2 (p : ℕ) ≤ (p : ℕ) :=
        (Nat.lt_two_pow_self (n := Nat.log 2 (p : ℕ))).le.trans
          (Nat.pow_log_le_self 2 p.2.ne_zero)
      exact ⟨hlog1, by omega⟩
    · simp only [B, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.pow_log_le_self 2 p.2.ne_zero, Nat.lt_pow_succ_log_self one_lt_two _⟩, p.2⟩
  have hterm_blk : ∀ m ∈ Finset.Icc 1 M,
      ∑ n ∈ B m, a n / (n : ℝ) ^ s ≤ (2 + 2 * C) * r ^ m := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    calc ∑ n ∈ B m, a n / (n : ℝ) ^ s
        ≤ ∑ n ∈ B m, (a n / (n : ℝ)) * r ^ m := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          simp only [B, Finset.mem_filter, Finset.mem_Ico] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.2.pos
          have heq : a n / (n : ℝ) ^ s = (a n / (n : ℝ)) * (n : ℝ) ^ (-(s - 1)) := by
            rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_div,
              show (n : ℝ) * (n : ℝ) ^ (s - 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (s - 1) by
                rw [Real.rpow_one],
              ← Real.rpow_add hn_pos, add_sub_cancel]
          have hrpow : (n : ℝ) ^ (-(s - 1)) ≤ r ^ m := by
            have hle_n : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
            calc (n : ℝ) ^ (-(s - 1)) ≤ ((2 ^ m : ℕ) : ℝ) ^ (-(s - 1)) :=
                  Real.rpow_le_rpow_of_nonpos h2m_pos hle_n (by linarith)
              _ = ((2 : ℝ) ^ (m : ℝ)) ^ (-(s - 1)) := by
                  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
              _ = r ^ m := by
                  dsimp only [r]
                  rw [← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
                    mul_comm]
          rw [heq]
          exact mul_le_mul_of_nonneg_left hrpow (div_nonneg (ha n hn.2) hn_pos.le)
      _ = (∑ n ∈ B m, a n / (n : ℝ)) * r ^ m := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 + 2 * C) * r ^ m :=
          mul_le_mul_of_nonneg_right (dyadic_prime_block_sum_le ha hC0 hClog hm1)
            (pow_nonneg hr_pos.le m)
  have hgeom : ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ 1 / (1 - r) := by
    have hsub_r : Finset.Icc 1 M ⊆ Finset.range (M + 1) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    calc ∑ m ∈ Finset.Icc 1 M, r ^ m
        ≤ ∑ m ∈ Finset.range (M + 1), r ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ ↦ pow_nonneg hr_pos.le _
      _ = (1 - r ^ (M + 1)) / (1 - r) := by
          rw [geom_sum_eq hr_lt1.ne, show r ^ (M + 1) - 1 = -(1 - r ^ (M + 1)) by ring,
            show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
      _ ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (M + 1)]) h1r_pos.le
  calc ∑ p ∈ T, a (p : ℕ) / ((p : ℕ) : ℝ) ^ s
      = ∑ n ∈ T.image (fun p : Nat.Primes ↦ (p : ℕ)), a n / (n : ℝ) ^ s :=
        (Finset.sum_image (f := fun n : ℕ ↦ a n / (n : ℝ) ^ s)
          (g := fun p : Nat.Primes ↦ (p : ℕ)) fun _ _ _ _ h ↦ Subtype.ext h).symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 M).biUnion B, a n / (n : ℝ) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ by
          rcases Finset.mem_biUnion.mp hn with ⟨_, _, hB⟩
          exact div_nonneg (ha n (Finset.mem_filter.mp hB).2)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ B m, a n / (n : ℝ) ^ s := Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (2 + 2 * C) * r ^ m := Finset.sum_le_sum hterm_blk
    _ = (2 + 2 * C) * ∑ m ∈ Finset.Icc 1 M, r ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 + 2 * C) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (by linarith)
    _ = (2 + 2 * C) / (1 - r) := by ring

private lemma prime_weighted_sum_by_parts (a : ℕ → ℝ) {N : ℕ} (hN : 3 ≤ N) :
    let b : ℕ → ℝ := fun k ↦ if k.Prime then a k / (k : ℝ) else 0
    let S : ℕ → ℝ := fun k ↦ ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, a p / (p : ℝ)
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, a p * Real.log (p : ℝ) / (p : ℝ) =
      b 2 * (Real.log (2 : ℝ) - Real.log (3 : ℝ)) + S N * Real.log (N : ℝ) -
        ∑ n ∈ Finset.Ico 3 N, S n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
  intro b S
  have hS_eq : ∀ k : ℕ, S k = ∑ j ∈ Finset.Icc 2 k, b j := fun k ↦ by
    dsimp only [S, b]; rw [Finset.sum_filter]
  have hS_step : ∀ k : ℕ, 2 ≤ k → S (k + 1) = S k + b (k + 1) := fun k hk ↦ by
    rw [hS_eq, hS_eq]
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring
  have hLHS_eq : ∀ k : ℕ,
      ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, a p * Real.log (p : ℝ) / (p : ℝ) =
        ∑ j ∈ Finset.Icc 2 k, b j * Real.log (j : ℝ) := fun k ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [b]; split_ifs <;> ring
  rw [hLHS_eq]
  induction N, hN using Nat.le_induction with
  | base =>
    have hIcc23 : Finset.Icc 2 3 = {2, 3} := by decide
    have hS3 : S 3 = b 2 + b 3 := by rw [hS_eq, hIcc23, Finset.sum_pair (by decide)]
    rw [hIcc23, Finset.sum_pair (by decide), hS3]
    simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_ofNat, sub_zero]; ring
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_Ico_succ_top hk, hS_step k (by omega)]
    ring

private lemma mul_log_sub_le_log_mul_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v * Real.log v - v) - (u * Real.log u - u) ≤ Real.log v * (v - u) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hu.ne'] at h'; linarith

private lemma log_log_step_err_le {n : ℕ} (hn : 3 ≤ n) :
    (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) *
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
      1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hlog3 : 1 < Real.log (3 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have hu_gt1 : 1 < Real.log (n : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hu_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hu_gt1
  have hv_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
  have hv_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := hu_pos.trans_le hv_ge
  have hdu_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := sub_nonneg.mpr hv_ge
  have hdu_le : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    linarith
  have hdlu_le : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
      1 / (n : ℝ) := by
    rw [← Real.log_div hv_pos.ne' hu_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have h2 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp [hu_pos.ne']
    have h3 : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
      (div_le_self hdu_nn hu_gt1.le)
    linarith
  have hsq_le : (1 / (n : ℝ)) * (1 / (n : ℝ)) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [div_sub_div _ _ hnm1_pos.ne' hn_pos.ne', one_mul, mul_one,
      show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by rw [hcast]; ring,
      one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hnm1_pos hn_pos) (by nlinarith)
  exact (mul_le_mul hdlu_le hdu_le hdu_nn (by positivity)).trans hsq_le

/-- Elementary Abel partial summation for logarithmic weights: if a nonnegative prime-indexed
sequence $a_p$ satisfies $|\sum_{p \le x} a_p / p - \log\log x| \le C$ for all $x \ge 2$ with
$C \ge 0$, then $\sum_{p \le Y} a_p (\log p) / p \le (1 + 2 C)\log Y + 1 / 2$ for every
$Y \ge 2$. -/
theorem sum_prime_mul_log_div_le_of_log_log_asymp {a : ℕ → ℝ}
    (ha : ∀ p : ℕ, p.Prime → 0 ≤ a p) {C : ℝ} (hC : 0 ≤ C)
    (hlog : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, a p / (p : ℝ)) - Real.log (Real.log x)| ≤ C)
    {Y : ℝ} (hY : 2 ≤ Y) :
    ∑ p ∈ (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime, a p * Real.log (p : ℝ) / (p : ℝ) ≤
      (1 + 2 * C) * Real.log Y + 1 / 2 := by
  let N : ℕ := ⌊Y⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hY)
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_le_logY : Real.log (N : ℝ) ≤ Real.log Y := Real.log_le_log hN_pos hNY
  have hS_bound : ∀ k : ℕ, 2 ≤ k →
      |(∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, a p / (p : ℝ)) -
        Real.log (Real.log (k : ℝ))| ≤ C := fun k hk ↦ by
    have h := hlog (k : ℝ) (by exact_mod_cast hk)
    rwa [Nat.floor_natCast] at h
  rcases eq_or_lt_of_le hN2 with hN_eq2 | hN3
  · have hIcc : (Finset.Icc 2 N).filter Nat.Prime = {2} := by rw [← hN_eq2]; decide
    rw [show ⌊Y⌋₊ = N from rfl, hIcc, Finset.sum_singleton]
    have h2 := (abs_le.mp (hS_bound 2 le_rfl)).2
    rw [show (Finset.Icc 2 2).filter Nat.Prime = {2} by decide, Finset.sum_singleton] at h2
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hll2_le0 : Real.log (Real.log (2 : ℝ)) ≤ 0 := by
      linarith [Real.log_le_sub_one_of_pos hlog2_pos]
    have ha2_le : a 2 / (2 : ℝ) ≤ C := by push_cast at h2; linarith
    have hlog2_leY : Real.log (2 : ℝ) ≤ Real.log Y := Real.log_le_log (by norm_num) hY
    calc a 2 * Real.log (2 : ℝ) / (2 : ℝ)
        = (a 2 / (2 : ℝ)) * Real.log (2 : ℝ) := by ring
      _ ≤ C * Real.log (2 : ℝ) := mul_le_mul_of_nonneg_right ha2_le hlog2_pos.le
      _ ≤ (1 + 2 * C) * Real.log Y + 1 / 2 := by nlinarith
  · let S : ℕ → ℝ := fun k ↦ ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, a p / (p : ℝ)
    have hparts' :
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, a p * Real.log (p : ℝ) / (p : ℝ) =
          (if Nat.Prime 2 then a 2 / (2 : ℝ) else 0) * (Real.log (2 : ℝ) - Real.log (3 : ℝ)) +
            S N * Real.log (N : ℝ) -
            ∑ n ∈ Finset.Ico 3 N, S n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      simpa only [Nat.cast_ofNat] using prime_weighted_sum_by_parts a hN3
    rw [show ⌊Y⌋₊ = N from rfl, hparts']
    have hb2_le0 : (if Nat.Prime 2 then a 2 / (2 : ℝ) else 0) *
        (Real.log (2 : ℝ) - Real.log (3 : ℝ)) ≤ 0 := by
      rw [ite_eq_left Nat.prime_two]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (ha 2 Nat.prime_two) (by norm_num))
        (sub_nonpos.mpr (Real.log_le_log (by norm_num) (by norm_num)))
    have hSN_le : S N * Real.log (N : ℝ) ≤
        (Real.log (Real.log (N : ℝ)) + C) * Real.log (N : ℝ) := by
      have hhi := (abs_le.mp (hS_bound N (by omega))).2
      exact mul_le_mul_of_nonneg_right (by linarith)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    have hmid_ge : ∑ n ∈ Finset.Ico 3 N,
          (Real.log (Real.log (n : ℝ)) - C) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
        ∑ n ∈ Finset.Ico 3 N, S n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
      have hlo := (abs_le.mp (hS_bound n (by omega))).1
      have hdn_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
          (by exact_mod_cast Nat.le_succ n))
      exact mul_le_mul_of_nonneg_right (by linarith) hdn_nn
    have hsplit_mid :
        ∑ n ∈ Finset.Ico 3 N,
            (Real.log (Real.log (n : ℝ)) - C) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
          (∑ n ∈ Finset.Ico 3 N,
              Real.log (Real.log ((n + 1 : ℕ) : ℝ)) *
                (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) -
            (∑ n ∈ Finset.Ico 3 N,
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) *
                (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) -
            C * (∑ n ∈ Finset.Ico 3 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have htel_log :
        ∑ n ∈ Finset.Ico 3 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
          Real.log (N : ℝ) - Real.log (3 : ℝ) := by
      simpa using sum_Ico_sub_telescope (fun k : ℕ ↦ Real.log (k : ℝ)) hN3
    have htel_F :
        (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) - Real.log (N : ℝ)) -
          (Real.log (3 : ℝ) * Real.log (Real.log (3 : ℝ)) - Real.log (3 : ℝ)) ≤
        ∑ n ∈ Finset.Ico 3 N,
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) *
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      have htel := sum_Ico_sub_telescope
        (fun k : ℕ ↦ Real.log (k : ℝ) * Real.log (Real.log (k : ℝ)) - Real.log (k : ℝ)) hN3
      simp only [Nat.cast_ofNat] at htel
      rw [← htel]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
      exact mul_log_sub_le_log_mul_sub
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1)))
    have htel_err :
        ∑ n ∈ Finset.Ico 3 N,
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) *
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 / 2 := by
      calc ∑ n ∈ Finset.Ico 3 N,
            (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) *
              (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
          ≤ ∑ n ∈ Finset.Ico 3 N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
            Finset.sum_le_sum fun n hn ↦ log_log_step_err_le (Finset.mem_Ico.mp hn).1
        _ = ∑ n ∈ Finset.Ico 3 N, (-(1 / (((n + 1) - 1 : ℕ) : ℝ)) - -(1 / ((n - 1 : ℕ) : ℝ))) :=
            Finset.sum_congr rfl fun n _ ↦ by simp only [Nat.add_sub_cancel]; ring
        _ = -(1 / ((N - 1 : ℕ) : ℝ)) - -(1 / ((3 - 1 : ℕ) : ℝ)) :=
            sum_Ico_sub_telescope (fun k : ℕ ↦ -(1 / ((k - 1 : ℕ) : ℝ))) hN3
        _ ≤ 1 / 2 := by
            have hinv_nn : (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
            rw [show (1 : ℝ) / ((3 - 1 : ℕ) : ℝ) = 1 / 2 by norm_num]
            linarith
    have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog3_le2 : Real.log (3 : ℝ) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hll3_le1 : Real.log (Real.log (3 : ℝ)) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos hlog3_pos]
    have hconst : Real.log (3 : ℝ) * Real.log (Real.log (3 : ℝ)) - (1 + C) * Real.log (3 : ℝ) ≤
        0 := by nlinarith
    have hlead : (1 + 2 * C) * Real.log (N : ℝ) ≤ (1 + 2 * C) * Real.log Y :=
      mul_le_mul_of_nonneg_left hlogN_le_logY (by linarith)
    rw [htel_log] at hsplit_mid
    linarith

/-- For the zero Schwartz test function $\Phi = 0$, the smoothed quadratic-twisted first-moment
inequality holds unconditionally for every `HeckeWhittakerForm` and every odd integer $l$. -/
theorem huaHuang_twisted_first_moment_zero_test (ϕ : HeckeWhittakerForm) (resSym2 c c₁ : ℝ)
    (H : ℕ → ℝ) {C_err ε X : ℝ} (hC_err : 0 < C_err) (hε : 0 < ε) (hX : 1 ≤ X)
    {l : ℕ} (hl : Odd l) :
    |oddSquarefreeSmoothSum (0 : SchwartzMap ℝ ℝ) X
        (fun d hd ↦ (lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2)).re *
          quadraticCharEight ℝ d hd l) -
      c * (∫ t : ℝ, (0 : SchwartzMap ℝ ℝ) t) *
        (resSym2 / Real.sqrt (sqfreeCore l : ℝ)) * X *
        (gl3TwistedMomentProduct ϕ l *
          (Real.log (X / ((sqfreeCore l : ℝ) ^ (2 / 3 : ℝ))) + c₁) + H l)| ≤
      C_err * (l : ℝ) ^ (3 / 4 + ε) * X ^ (19 / 20 + ε) := by
  have hsum0 : oddSquarefreeSmoothSum (0 : SchwartzMap ℝ ℝ) X
      (fun d hd ↦ (lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2)).re *
        quadraticCharEight ℝ d hd l) = 0 :=
    oddSquarefreeSmoothSum_zero_left X _
  have hint0 : (∫ t : ℝ, (0 : SchwartzMap ℝ ℝ) t) = 0 := MeasureTheory.integral_zero ℝ ℝ
  rw [hsum0, hint0]
  simp only [mul_zero, zero_mul, sub_zero, abs_zero]
  have hprod1 : (1 : ℝ) ≤ (l : ℝ) ^ (3 / 4 + ε) * X ^ (19 / 20 + ε) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast hl.pos) (by linarith))
      (Real.one_le_rpow hX (by linarith))
  have hmul : C_err ≤ C_err * (l : ℝ) ^ (3 / 4 + ε) * X ^ (19 / 20 + ε) := by
    calc C_err = C_err * 1 := (mul_one C_err).symm
      _ ≤ C_err * ((l : ℝ) ^ (3 / 4 + ε) * X ^ (19 / 20 + ε)) :=
          mul_le_mul_of_nonneg_left hprod1 hC_err.le
      _ = C_err * (l : ℝ) ^ (3 / 4 + ε) * X ^ (19 / 20 + ε) := (mul_assoc _ _ _).symm
  linarith

private lemma not_exists_abs_neg_log_log_le :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |(0 : ℝ) - Real.log (Real.log x)| ≤ C := by
  rintro ⟨C, hC⟩
  let M : ℝ := max C 1 + 1
  have hM2 : 2 ≤ M := by dsimp only [M]; linarith [le_max_right C 1]
  have hC_lt_M : C < M := by dsimp only [M]; linarith [le_max_left C 1]
  have hexpM : 3 ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have hbd := hC (Real.exp (Real.exp M)) (by linarith [Real.add_one_le_exp (Real.exp M)])
  rw [Real.log_exp, Real.log_exp, zero_sub, abs_neg, abs_of_pos (by linarith)] at hbd
  linarith

/-- Sharpness counterexample for `PaperLib.AutomorphicForm.liuWangYe_sl3_prime_sq_sum`:
`HeckeWhittakerForm.zero` is self-dual (`zero.dual = zero`), yet violates the
$\log\log x + O(1)$ prime-square reciprocal asymptotic, showing that `IsSL3MaassCuspForm`
cannot be omitted. -/
theorem not_liuWangYe_of_zero :
    HeckeWhittakerForm.zero.dual = HeckeWhittakerForm.zero ∧
      ¬ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
            ((HeckeWhittakerForm.zero.coeff p 1).re) ^ 2 / (p : ℝ)) -
          Real.log (Real.log x)| ≤ C := by
  have hdual0 : HeckeWhittakerForm.zero.dual = HeckeWhittakerForm.zero := by
    ext g
    · simp only [HeckeWhittakerForm.dual_waveFn, dualAutomorphicWave_apply,
        HeckeWhittakerForm.zero_waveFn]
    · simp only [HeckeWhittakerForm.dual_ν₁, HeckeWhittakerForm.zero_ν₂,
        HeckeWhittakerForm.zero_ν₁]
    · simp only [HeckeWhittakerForm.dual_ν₂, HeckeWhittakerForm.zero_ν₁,
        HeckeWhittakerForm.zero_ν₂]
    · simp only [HeckeWhittakerForm.dual_coeff, HeckeWhittakerForm.zero_coeff]
  refine ⟨hdual0, fun ⟨C, hC⟩ ↦ not_exists_abs_neg_log_log_le ⟨C, fun x hx ↦ ?_⟩⟩
  simpa only [HeckeWhittakerForm.zero_coeff, Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Finset.sum_const_zero] using hC x hx

/-- Sharpness counterexample for `PaperLib.AutomorphicForm.liuWangYe_sl3_prime_sq_sum`:
`HeckeWhittakerForm.unit` is self-dual (`unit.dual = unit`) and satisfies
`IsSL3HeckeMaassCuspForm`, yet violates the $\log\log x + O(1)$ prime-square reciprocal
asymptotic, showing that analytic cuspidality (`IsSL3MaassCuspForm`) cannot be weakened to
`IsSL3HeckeMaassCuspForm`. -/
theorem not_liuWangYe_of_unit :
    HeckeWhittakerForm.unit.dual = HeckeWhittakerForm.unit ∧
      IsSL3HeckeMaassCuspForm HeckeWhittakerForm.unit ∧
      ¬ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
            ((HeckeWhittakerForm.unit.coeff p 1).re) ^ 2 / (p : ℝ)) -
          Real.log (Real.log x)| ≤ C := by
  have hdual : HeckeWhittakerForm.unit.dual = HeckeWhittakerForm.unit := by
    ext g
    · simp only [HeckeWhittakerForm.dual_waveFn, dualAutomorphicWave_apply,
        HeckeWhittakerForm.unit_waveFn]
    · simp only [HeckeWhittakerForm.dual_ν₁, HeckeWhittakerForm.unit_ν₂,
        HeckeWhittakerForm.unit_ν₁]
    · simp only [HeckeWhittakerForm.dual_ν₂, HeckeWhittakerForm.unit_ν₁,
        HeckeWhittakerForm.unit_ν₂]
    · simp only [HeckeWhittakerForm.dual_coeff, HeckeWhittakerForm.unit_coeff, and_comm]
  refine ⟨hdual, inferInstance, fun ⟨C, hC⟩ ↦ not_exists_abs_neg_log_log_le ⟨C, fun x hx ↦ ?_⟩⟩
  have hsum : (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
      ((HeckeWhittakerForm.unit.coeff p 1).re) ^ 2 / (p : ℝ)) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      simp [HeckeWhittakerForm.unit_coeff, (Finset.mem_filter.mp hp).2.ne_one]
  simpa only [hsum] using hC x hx

/-- Sharpness counterexample for self-duality: there exists a `HeckeWhittakerForm` satisfying
`SatisfiesUnitaryKimSarnakAt ϕ 3` with non-real Hecke eigenvalue $\lambda(3, 1) = -1 + 2i$,
showing that `ϕ.dual = ϕ` cannot be dropped for real prime eigenvalues. -/
theorem exists_unitaryKimSarnak_coeff_im_ne_zero :
    ∃ ϕ : HeckeWhittakerForm, SatisfiesUnitaryKimSarnakAt ϕ 3 ∧ (ϕ.coeff 3 1).im ≠ 0 := by
  let ϕ₀ : HeckeWhittakerForm :=
    ⟨fun _ ↦ 0, fun _ _ ↦ rfl, 0, 0, fun m n ↦
      if m = 3 ∧ n = 1 then -1 + 2 * Complex.I
      else if m = 1 ∧ n = 3 then -1 - 2 * Complex.I else 0⟩
  refine ⟨ϕ₀, ?_, by change ((-1 + 2 * Complex.I : ℂ)).im ≠ 0; simp⟩
  rw [satisfiesUnitaryKimSarnakAt_iff]
  refine ⟨Complex.I, Complex.I, -1, by simp, by simp, ?_,
    by change (-1 + 2 * Complex.I : ℂ) = _; ring,
    by change (-1 - 2 * Complex.I : ℂ) = _; simp only [Complex.I_mul_I]; ring⟩
  intro α hα
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ theta3 := Real.one_le_rpow (by norm_num) theta3_pos.le
  rcases hα with rfl | rfl | rfl <;> simpa using h1

end AbelAndWitnesses

/-! ### 2. Canonical Megatheorem Pillars for Self-Dual $\mathrm{SL}_3(\mathbb{Z})$ Forms -/

section SL3Megatheorems

/-- **Existence of a self-dual $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form** (Selberg 1956,
*J. Indian Math. Soc.* 20, 47–87; Gelbart–Jacquet 1978, *Ann. Sci. École Norm. Sup.* 11, 471–542):
there exists a normalized analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form $\phi$
satisfying $\tilde{\phi} = \phi$. -/
megatheorem exists_selfDual_isSL3MaassCuspForm :
    ∃ ϕ : HeckeWhittakerForm, IsSL3MaassCuspForm ϕ ∧ ϕ.dual = ϕ

/-- Archimedean Jacquet–Shalika bound $|\mathrm{Re}(\alpha_i(\phi))| \le 1/4 < 1/2$ extracted
from the analyticity of $\Lambda(s, \mathrm{Ad}^4(f) \times \mathrm{Ad}^4(f))$ on
$\mathrm{Re}(s) > 1$ (ruling out a simple pole of $\Gamma_{\mathbb{R}}(s \pm 4\alpha_0)$). -/
private theorem satisfiesJacquetShalika_of_evenSymRankin_two_two {ϕ : HeckeWhittakerForm}
    (hdual : ϕ.dual = ϕ) {γ : ℕ → ℂ}
    (hgrowth : (evenSymRankinCard ϕ γ 2 2 (1 : DirichletCharacter ℂ 1)).HasAverageCoefficientGrowth)
    (hD : (evenSymRankinCard ϕ γ 2 2 (1 : DirichletCharacter ℂ 1)).HasDirichletAgreement)
    (hM : (evenSymRankinCard ϕ γ 2 2 (1 : DirichletCharacter ℂ 1)).HasMeromorphicContinuation) :
    SatisfiesJacquetShalika ϕ := by
  let card := evenSymRankinCard ϕ γ 2 2 (1 : DirichletCharacter ℂ 1)
  have hα0_le : |(ϕ.langlandsParam 0).re| ≤ 1 / 4 := by
    by_contra hgt
    push Not at hgt
    set α₀ : ℂ := ϕ.langlandsParam 0
    let ε : ℤ := if 0 ≤ α₀.re then 1 else -1
    let p₀ : Fin 5 × Fin 5 :=
      if 0 ≤ α₀.re then (⟨4, by decide⟩, ⟨4, by decide⟩) else (⟨0, by decide⟩, ⟨0, by decide⟩)
    let μ : Fin 5 × Fin 5 → ℂ := fun p ↦
      -((((p.1 : ℤ) - 2) + ((p.2 : ℤ) - 2) : ℤ) : ℂ) * α₀
    let s₀ : ℂ := ((4 * ε : ℤ) : ℂ) * α₀
    have hs₀_re : 1 < s₀.re := by
      dsimp only [s₀, ε]
      rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hgt
        push_cast; linarith
      · push Not at h0
        rw [abs_of_neg h0] at hgt
        push_cast; linarith
    have hμ_p₀ : ∀ s : ℂ, s + μ p₀ = s - s₀ := by
      intro s
      dsimp only [μ, p₀, s₀, ε]
      split_ifs
      · norm_num; ring
      · norm_num
    have hμ_pos : ∀ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, 0 < (s₀ + μ p).re := by
      intro p hp
      have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
      have hsub : s₀ + μ p =
          ((4 * ε - (((p.1 : ℤ) - 2) + ((p.2 : ℤ) - 2)) : ℤ) : ℂ) * α₀ := by
        dsimp only [s₀, μ]; push_cast; ring
      rw [hsub, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
      have h1 : (p.1 : ℕ) ≤ 4 := Nat.lt_succ_iff.mp p.1.isLt
      have h2 : (p.2 : ℕ) ≤ 4 := Nat.lt_succ_iff.mp p.2.isLt
      dsimp only [ε, p₀] at hne ⊢
      split_ifs at hne ⊢ with h0
      · rw [abs_of_nonneg h0] at hgt
        have hnot44 : ¬ ((p.1 : ℕ) = 4 ∧ (p.2 : ℕ) = 4) := by
          rintro ⟨ha, hb⟩
          exact hne (Prod.ext (Fin.ext ha) (Fin.ext hb))
        have hc : (1 : ℤ) ≤ 4 * 1 - (((p.1 : ℤ) - 2) + ((p.2 : ℤ) - 2)) := by omega
        have hcR : (1 : ℝ) ≤ ((4 * 1 - (((p.1 : ℤ) - 2) + ((p.2 : ℤ) - 2)) : ℤ) : ℝ) := by
          exact_mod_cast hc
        nlinarith
      · push Not at h0
        rw [abs_of_neg h0] at hgt
        have hnot00 : ¬ ((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) = 0) := by
          rintro ⟨ha, hb⟩
          exact hne (Prod.ext (Fin.ext ha) (Fin.ext hb))
        have hc : 4 * (-1) - (((p.1 : ℤ) - 2) + ((p.2 : ℤ) - 2)) ≤ (-1 : ℤ) := by omega
        have hcR : ((4 * (-1) - (((p.1 : ℤ) - 2) + ((p.2 : ℤ) - 2)) : ℤ) : ℝ) ≤ -1 := by
          exact_mod_cast hc
        nlinarith
    have hcoeff : card.coeff = evenSymRankinCoeff γ 2 2 (1 : DirichletCharacter ℂ 1) := by
      simp [card, evenSymRankinCard_def]
    have hgf_eq : ∀ s : ℂ, card.gammaFactor s =
        Complex.Gammaℝ (s - s₀) *
          ∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s + μ p) := by
      intro s
      rw [TauCeti.LFunctions.AnalyticLFunctionData.gammaFactor_def]
      have hgr : card.gammaR = evenSymGammaR ϕ 2 2 := by simp [card, evenSymRankinCard_def]
      have hgc : card.gammaC = 0 := by simp [card, evenSymRankinCard_def]
      rw [hgr, hgc, Multiset.map_zero, Multiset.prod_zero, mul_one, evenSymGammaR_def,
        Multiset.map_map]
      change (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)), Complex.Gammaℝ (s + μ p)) = _
      rw [← Finset.mul_prod_erase Finset.univ (fun p ↦ Complex.Gammaℝ (s + μ p))
        (Finset.mem_univ p₀), hμ_p₀]
    have hpol0 : card.polarOrder s₀ = 0 := by
      have hs0 : s₀ ≠ 0 := fun h ↦ by rw [h] at hs₀_re; norm_num at hs₀_re
      have hs1 : s₀ ≠ 1 := fun h ↦ by rw [h] at hs₀_re; norm_num at hs₀_re
      simp [card, evenSymRankinCard_def, Ne.symm hs0, Ne.symm hs1]
    have hlim0 : Filter.Tendsto (fun s : ℂ ↦ (s - s₀) * card.completed s)
        (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℂ ↦ (s - s₀) * card.completed s) s₀ :=
        (continuousAt_id.sub continuousAt_const).mul (hM.analyticAt s₀ hpol0).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hL_ne : LSeries card.coeff s₀ ≠ 0 := by
      refine TauCeti.LSeries.LSeries_ne_zero_of_tsum_term_prime_pow_ne_zero
        (by rw [hcoeff]; exact evenSymRankinCoeff_one γ 2 2 1)
        (fun hm hn hcop ↦ by
          rw [hcoeff]; exact evenSymRankinCoeff_mul_of_coprime γ 2 2 1 hm hn hcop)
        (hgrowth.LSeriesSummable hs₀_re) fun p ↦ ?_
      have hpow_sum : Summable fun e : ℕ ↦
          evenSymLocalCoeff (γ p) 1 2 2 e * ((p : ℂ) ^ (-s₀)) ^ e := by
        have hsub := (hgrowth.LSeriesSummable hs₀_re).comp_injective
          (Nat.pow_right_injective p.prop.two_le)
        refine hsub.congr fun e ↦ ?_
        rw [Function.comp_apply, TauCeti.LSeries.term_pow p p.prop.ne_zero e,
          hcoeff, evenSymRankinCoeff_prime_pow γ 2 2 1 p.prop e,
          Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one]
      have h1 := evenSymLocalPoly_mul_tsum_eq_one (γ p) 1 2 2 hpow_sum
      have htsum_eq : (∑' e : ℕ, LSeries.term card.coeff s₀ ((p : ℕ) ^ e)) =
          ∑' e : ℕ, evenSymLocalCoeff (γ p) 1 2 2 e * ((p : ℂ) ^ (-s₀)) ^ e := by
        refine tsum_congr fun e ↦ ?_
        rw [TauCeti.LSeries.term_pow p p.prop.ne_zero e,
          hcoeff, evenSymRankinCoeff_prime_pow γ 2 2 1 p.prop e,
          Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one]
      rw [htsum_eq]
      exact right_ne_zero_of_mul_eq_one h1
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hGammaℝ_cont : ∀ z : ℂ, 0 < z.re → ContinuousAt Complex.Gammaℝ z := by
      intro z hz
      have h1 : ContinuousAt (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2)) z :=
        ContinuousAt.const_cpow (continuousAt_id.neg.div_const 2) (Or.inl hpi_ne)
      have h2 : ContinuousAt (fun w : ℂ ↦ Complex.Gamma (w / 2)) z := by
        have hG : ContinuousAt Complex.Gamma (z / 2) :=
          (Complex.differentiableAt_Gamma (z / 2) fun m hm ↦ by
            have hre := congr_arg Complex.re hm
            simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
            linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
        exact ContinuousAt.comp (g := Complex.Gamma) hG (continuousAt_id.div_const 2)
      have hmul : ContinuousAt (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) z :=
        h1.mul h2
      simpa only [show Complex.Gammaℝ =
          fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from
            funext Complex.Gammaℝ_def] using hmul
    have hprod_cont : ContinuousAt
        (fun s : ℂ ↦ ∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀,
          Complex.Gammaℝ (s + μ p)) s₀ := by
      have hgen : ∀ S : Finset (Fin 5 × Fin 5),
          (∀ p ∈ S, 0 < (s₀ + μ p).re) →
          ContinuousAt (fun s : ℂ ↦ ∏ p ∈ S, Complex.Gammaℝ (s + μ p)) s₀ := by
        intro S
        induction S using Finset.induction with
        | empty => intro _; simpa using continuousAt_const
        | insert p S hpS ih =>
          intro hS
          have hc1 : ContinuousAt (fun s : ℂ ↦ Complex.Gammaℝ (s + μ p)) s₀ :=
            ContinuousAt.comp (g := Complex.Gammaℝ)
              (hGammaℝ_cont (s₀ + μ p) (hS p (Finset.mem_insert_self p S)))
              (continuousAt_id.add continuousAt_const)
          have hc2 := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
          have hmul : ContinuousAt
              (fun s : ℂ ↦ Complex.Gammaℝ (s + μ p) * ∏ q ∈ S, Complex.Gammaℝ (s + μ q)) s₀ :=
            hc1.mul hc2
          simpa [Finset.prod_insert hpS] using hmul
      exact hgen _ hμ_pos
    have hL_cont : ContinuousAt (LSeries card.coeff) s₀ := by
      open TauCeti.LFunctions in
      have hle :=
        AnalyticLFunctionData.hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le.mp hgrowth
      have habs : LSeries.abscissaOfAbsConv card.coeff < (s₀.re : EReal) :=
        hle.trans_lt (by exact_mod_cast hs₀_re)
      exact (LSeries_hasDerivAt habs).differentiableAt.continuousAt
    have hpole_cont : ContinuousAt
        (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-(s - s₀) / 2) * (2 * Complex.Gamma ((s - s₀) / 2 + 1)))
        s₀ := by
      have h1 : ContinuousAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-(s - s₀) / 2)) s₀ :=
        ContinuousAt.const_cpow
          (((continuousAt_id.sub continuousAt_const).neg).div_const 2) (Or.inl hpi_ne)
      have h2 : ContinuousAt (fun s : ℂ ↦ 2 * Complex.Gamma ((s - s₀) / 2 + 1)) s₀ := by
        refine continuousAt_const.mul ?_
        have hG1 : ContinuousAt Complex.Gamma 1 :=
          (Complex.differentiableAt_Gamma 1 fun m hm ↦ by
            have hre := congr_arg Complex.re hm
            simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
            linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
        have hsub : ContinuousAt (fun s : ℂ ↦ (s - s₀) / 2 + 1) s₀ :=
          ((continuousAt_id.sub continuousAt_const).div_const 2).add continuousAt_const
        have hval : (s₀ - s₀) / 2 + 1 = (1 : ℂ) := by ring
        rw [← hval] at hG1
        exact ContinuousAt.comp (g := Complex.Gamma) hG1 hsub
      exact h1.mul h2
    have hlim_nz : Filter.Tendsto (fun s : ℂ ↦ (s - s₀) * card.completed s)
        (nhdsWithin s₀ {s₀}ᶜ)
        (nhds ((2 : ℂ) *
          (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s₀ + μ p)) *
          LSeries card.coeff s₀)) := by
      have hopen : {z : ℂ | 1 < z.re} ∈ nhds s₀ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_re
      have hev : (fun s : ℂ ↦ (s - s₀) * card.completed s) =ᶠ[nhdsWithin s₀ {s₀}ᶜ]
          fun s : ℂ ↦ ((Real.pi : ℂ) ^ (-(s - s₀) / 2) * (2 * Complex.Gamma ((s - s₀) / 2 + 1))) *
            (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s + μ p)) *
            LSeries card.coeff s := by
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs hsne
        have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hsne
        have hcond : ((card.conductor : ℕ) : ℂ) = 1 := by simp [card, evenSymRankinCard_def]
        rw [hD.completed_eq s hs, hcond, Complex.one_cpow, one_mul, hgf_eq s, Complex.Gammaℝ_def]
        have hhalf : (s - s₀) / 2 ≠ 0 := div_ne_zero hne two_ne_zero
        have hG := Complex.Gamma_add_one ((s - s₀) / 2) hhalf
        have hmul : (s - s₀) * ((Real.pi : ℂ) ^ (-(s - s₀) / 2) * Complex.Gamma ((s - s₀) / 2)) =
            (Real.pi : ℂ) ^ (-(s - s₀) / 2) * (2 * Complex.Gamma ((s - s₀) / 2 + 1)) := by
          rw [hG]; ring
        calc (s - s₀) *
              (((Real.pi : ℂ) ^ (-(s - s₀) / 2) * Complex.Gamma ((s - s₀) / 2)) *
                (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s + μ p)) *
                LSeries card.coeff s)
            = ((s - s₀) * ((Real.pi : ℂ) ^ (-(s - s₀) / 2) * Complex.Gamma ((s - s₀) / 2))) *
                (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s + μ p)) *
                LSeries card.coeff s := by ring
          _ = ((Real.pi : ℂ) ^ (-(s - s₀) / 2) * (2 * Complex.Gamma ((s - s₀) / 2 + 1))) *
                (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s + μ p)) *
                LSeries card.coeff s := by rw [hmul]
      have hcont : ContinuousAt
          (fun s : ℂ ↦ ((Real.pi : ℂ) ^ (-(s - s₀) / 2) * (2 * Complex.Gamma ((s - s₀) / 2 + 1))) *
            (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s + μ p)) *
            LSeries card.coeff s) s₀ :=
        (hpole_cont.mul hprod_cont).mul hL_cont
      have hval : ((Real.pi : ℂ) ^ (-(s₀ - s₀) / 2) * (2 * Complex.Gamma ((s₀ - s₀) / 2 + 1))) *
          (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s₀ + μ p)) *
          LSeries card.coeff s₀ =
          (2 : ℂ) *
            (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s₀ + μ p)) *
            LSeries card.coeff s₀ := by
        simp [Complex.Gamma_one]
      rw [← hval]
      exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    have heq0 := tendsto_nhds_unique hlim0 hlim_nz
    have hprod_ne :
        (∏ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase p₀, Complex.Gammaℝ (s₀ + μ p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ Complex.Gammaℝ_ne_zero_of_re_pos (hμ_pos p hp)
    exact mul_ne_zero (mul_ne_zero two_ne_zero hprod_ne) hL_ne heq0.symm
  intro i
  fin_cases i
  · exact hα0_le.trans_lt (by norm_num)
  · dsimp only
    have h1 : ϕ.langlandsParam 1 = -ϕ.langlandsParam 1 := by
      have h := congr_arg (fun ψ : HeckeWhittakerForm ↦ ψ.langlandsParam 1) hdual
      rw [HeckeWhittakerForm.dual_langlandsParam] at h
      exact h.symm
    have hre1 : (ϕ.langlandsParam 1).re = 0 := by
      have hr := congr_arg Complex.re h1
      simp only [Complex.neg_re] at hr
      linarith
    change |(ϕ.langlandsParam 1).re| < 1 / 2
    rw [hre1, abs_zero]
    norm_num
  · dsimp only
    have h2 : ϕ.langlandsParam 2 = -ϕ.langlandsParam 0 := by
      have h := congr_arg (fun ψ : HeckeWhittakerForm ↦ ψ.langlandsParam 2) hdual
      rw [HeckeWhittakerForm.dual_langlandsParam] at h
      exact h.symm
    change |(ϕ.langlandsParam 2).re| < 1 / 2
    rw [h2, Complex.neg_re, abs_neg]
    exact hα0_le.trans_lt (by norm_num)

/-- **Archimedean Jacquet–Shalika, non-archimedean unitary Kim–Sarnak, and quadratic-twist
continuation** (Jacquet–Shalika 1981, *Amer. J. Math.* 103, 499–558; Kim–Sarnak 2003, Appendix 2
to *J. Amer. Math. Soc.* 16, 139–183; Goldfeld 2006, *Automorphic Forms and $L$-Functions for the
Group $\mathrm{GL}(n, \mathbb{R})$*): every self-dual normalized analytic
$\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form $\phi$ satisfies `SatisfiesJacquetShalika ϕ`,
`SatisfiesUnitaryKimSarnakAt ϕ p` at every prime $p$, and `HasDirichletAgreement`,
`HasMeromorphicContinuation`, and `IsSelfDual` for `sl3QuadTwistCard ϕ d hd` at every odd
squarefree $d$. Derived from `sl3MaassCuspForm_evenSymRankinSelberg`. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_kimSarnak_and_quadTwist_lFunction :
    ∀ (ϕ : HeckeWhittakerForm) [IsSL3MaassCuspForm ϕ], ϕ.dual = ϕ →
      SatisfiesJacquetShalika ϕ ∧
        (∀ p : ℕ, p.Prime → SatisfiesUnitaryKimSarnakAt ϕ p) ∧
        (∀ (d : ℕ) (hd : IsOddSquarefree d),
          (sl3QuadTwistCard ϕ d hd).HasDirichletAgreement ∧
          (sl3QuadTwistCard ϕ d hd).HasMeromorphicContinuation ∧
          IsSelfDual (sl3QuadTwistCard ϕ d hd)) := by
  intro ϕ hcusp hdual
  obtain ⟨γ, hγ, hRS⟩ := sl3MaassCuspForm_evenSymRankinSelberg ϕ hdual
  have h1prim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    exact Nat.dvd_one.mp (DirichletCharacter.conductor_dvd_level _)
  have h1even : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
  have h1sq : (1 : DirichletCharacter ℂ 1) ^ 2 = 1 := one_pow 2
  have h22 := hRS ⟨2, by decide⟩ ⟨2, by decide⟩ (1 : DirichletCharacter ℂ 1) h1prim h1even h1sq
  refine ⟨satisfiesJacquetShalika_of_evenSymRankin_two_two hdual h22.1 h22.2.1 h22.2.2.1,
    fun p hp ↦ ?_, fun d hd ↦ ?_⟩
  · have hbd := norm_satake_le_rpow_quarter_of_hasAverageCoefficientGrowth h22.1 hp (hγ p hp).1
    exact satisfiesUnitaryKimSarnakAt_of_satake_quarter hdual hp (hγ p hp).1 (hγ p hp).2.1
      (hγ p hp).2.2 hbd.1 hbd.2
  · have : NeZero (8 * d) := hd.neZero_eight_mul
    have hprim := isPrimitive_quadraticCharEight (R := ℂ) hd
    have heven := quadraticCharEight_neg_one ℂ hd
    have hsq : (quadraticCharEight ℂ d hd) ^ 2 = 1 := by
      apply MulChar.ext
      intro u
      rw [sq, MulChar.mul_apply, MulChar.one_apply u.isUnit]
      rcases quadraticCharEight_isQuadratic ℂ hd (u : ZMod (8 * d)) with
        h0 | h1 | hm1
      · have hne : quadraticCharEight ℂ d hd (u : ZMod (8 * d)) ≠ 0 :=
          left_ne_zero_of_mul_eq_one (by
            rw [← map_mul, Units.mul_inv, map_one])
        exact absurd h0 hne
      · rw [h1, mul_one]
      · rw [hm1]; norm_num
    have h10 := hRS ⟨1, by decide⟩ ⟨0, by decide⟩
      (quadraticCharEight ℂ d hd) hprim heven hsq
    have hcard := evenSymRankinCard_one_zero_eq_sl3QuadTwistCard hdual
      (fun p hp ↦ ⟨(hγ p hp).1, (hγ p hp).2.2⟩) d hd
    rw [← hcard]
    exact ⟨h10.2.1, h10.2.2.1, h10.2.2.2.1⟩

/-- **Selberg orthogonality for self-dual $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp forms**
(Liu–Wang–Ye 2005, *Manuscripta Math.* 118, 135–149): for every self-dual normalized analytic
$\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form $\phi$, there exists $C \in \mathbb{R}$ such
that $\bigl|\sum_{p \le x} (\mathrm{Re}\,\lambda(p, 1))^2 / p - \log\log x\bigr| \le C$ for all
$x \ge 2$. Derived from `sl3MaassCuspForm_evenSymRankinSelberg`. -/
@[megatheorem_corollary]
theorem liuWangYe_sl3_prime_sq_sum :
    ∀ (ϕ : HeckeWhittakerForm) [IsSL3MaassCuspForm ϕ], ϕ.dual = ϕ →
      ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
            ((ϕ.coeff p 1).re) ^ 2 / (p : ℝ)) - Real.log (Real.log x)| ≤ C := by
  intro ϕ hcusp hdual
  obtain ⟨γ, hγ, hRS⟩ := sl3MaassCuspForm_evenSymRankinSelberg ϕ hdual
  have h1prim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    exact Nat.dvd_one.mp (DirichletCharacter.conductor_dvd_level _)
  have h1even : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
  have h1sq : (1 : DirichletCharacter ℂ 1) ^ 2 = 1 := one_pow 2
  have h22 := hRS ⟨2, by decide⟩ ⟨2, by decide⟩ (1 : DirichletCharacter ℂ 1) h1prim h1even h1sq
  have h11 := hRS ⟨1, by decide⟩ ⟨1, by decide⟩ (1 : DirichletCharacter ℂ 1) h1prim h1even h1sq
  have hjs := satisfiesJacquetShalika_of_evenSymRankin_two_two hdual h22.1 h22.2.1 h22.2.2.1
  exact prime_sq_sum_log_log_of_evenSymRankinSelberg hjs
    (fun p hp ↦ by
      have hbd := norm_satake_le_rpow_quarter_of_hasAverageCoefficientGrowth h22.1 hp (hγ p hp).1
      exact ⟨(hγ p hp).1, (hγ p hp).2.1, (hγ p hp).2.2, hbd.1, hbd.2⟩)
    h11.1 h11.2.1 h11.2.2.1 h11.2.2.2.2.1 (h11.2.2.2.2.2 ⟨rfl, rfl⟩)


end SL3Megatheorems

/-! ### 3. Standard `@[megatheorem_corollary]` Consequences -/

section SL3Corollaries

/-- Every self-dual normalized analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form satisfies
`SatisfiesUnitaryKimSarnakAt ϕ p` at every prime $p$. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_satisfiesUnitaryKimSarnakAt {ϕ : HeckeWhittakerForm}
    [IsSL3MaassCuspForm ϕ] (hdual : ϕ.dual = ϕ) {p : ℕ} (hp : p.Prime) :
    SatisfiesUnitaryKimSarnakAt ϕ p :=
  (sl3MaassCuspForm_kimSarnak_and_quadTwist_lFunction ϕ hdual).2.1 p hp

/-- Kim–Sarnak norm bound $\|\lambda(p, 1)\| \le 3 p^{\theta_3}$ at every prime $p$ for a
self-dual normalized analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_norm_coeff_one_le {ϕ : HeckeWhittakerForm} [IsSL3MaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) {p : ℕ} (hp : p.Prime) :
    ‖ϕ.coeff p 1‖ ≤ 3 * (p : ℝ) ^ theta3 :=
  (sl3MaassCuspForm_satisfiesUnitaryKimSarnakAt hdual hp).norm_coeff_one_le

/-- Kim–Sarnak real-part bound $|\mathrm{Re}\,\lambda(p, 1)| \le 3 p^{\theta_3}$ at every prime $p$
for a self-dual normalized analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_abs_re_coeff_one_le {ϕ : HeckeWhittakerForm} [IsSL3MaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) {p : ℕ} (hp : p.Prime) :
    |(ϕ.coeff p 1).re| ≤ 3 * (p : ℝ) ^ theta3 :=
  (Complex.abs_re_le_norm _).trans (sl3MaassCuspForm_norm_coeff_one_le hdual hp)

/-- Sharp real interval bound
$1 - p^{\theta_3} - p^{-\theta_3} \le \mathrm{Re}\,\lambda(p, 1) \le
1 + p^{\theta_3} + p^{-\theta_3}$ at every prime $p$ for a self-dual normalized analytic
$\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_coeff_re_bounds {ϕ : HeckeWhittakerForm} [IsSL3MaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) {p : ℕ} (hp : p.Prime) :
    1 - (p : ℝ) ^ theta3 - (p : ℝ) ^ (-theta3) ≤ (ϕ.coeff p 1).re ∧
      (ϕ.coeff p 1).re ≤ 1 + (p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3) :=
  (sl3MaassCuspForm_satisfiesUnitaryKimSarnakAt hdual hp).coeff_re_bounds_of_dual_eq hdual

/-- Reality of prime Hecke eigenvalues: $\mathrm{Im}\,\lambda(p, 1) = 0$ at every prime $p$ for a
self-dual normalized analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_coeff_im_eq_zero {ϕ : HeckeWhittakerForm} [IsSL3MaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) {p : ℕ} (hp : p.Prime) :
    (ϕ.coeff p 1).im = 0 :=
  (sl3MaassCuspForm_satisfiesUnitaryKimSarnakAt hdual hp).coeff_im_eq_zero_of_dual_eq hdual

/-- Global identification of the uncompleted quadratic-twist $L$-function
`lFunction (sl3QuadTwistCard ϕ d hd)` with the canonical meromorphic continuation of its Dirichlet
series for every odd squarefree $d$. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_quadTwist_lFunction_eq_meromorphicContinuation {ϕ : HeckeWhittakerForm}
    [IsSL3MaassCuspForm ϕ] (hdual : ϕ.dual = ϕ) {d : ℕ} (hd : IsOddSquarefree d) (s : ℂ) :
    lFunction (sl3QuadTwistCard ϕ d hd) s =
      TauCeti.meromorphicContinuation 1 (LSeries (sl3QuadTwistCard ϕ d hd).coeff) s := by
  have h := sl3MaassCuspForm_kimSarnak_and_quadTwist_lFunction ϕ hdual
  exact sl3QuadTwistCard_lFunction_eq_meromorphicContinuation
    h.1 hd (h.2.2 d hd).1 (h.2.2 d hd).2.1 s

/-- Reality of central quadratic-twist $L$-values: $\mathrm{Im}\,L(1/2, \phi \otimes \chi_{8d}) = 0$
for every odd squarefree $d$ and every self-dual normalized analytic
$\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form $\phi$. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_quadTwist_lFunction_half_im {ϕ : HeckeWhittakerForm}
    [IsSL3MaassCuspForm ϕ] (hdual : ϕ.dual = ϕ) {d : ℕ} (hd : IsOddSquarefree d) :
    (lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2)).im = 0 :=
  sl3QuadTwistCard_lFunction_half_im hd
    ((sl3MaassCuspForm_kimSarnak_and_quadTwist_lFunction ϕ hdual).2.2 d hd).2.2

/-- Norm-absolute-value identity
$\|L(1/2, \phi \otimes \chi_{8d})\| = |\mathrm{Re}\,L(1/2, \phi \otimes \chi_{8d})|$ at the
central point for every odd squarefree $d$. -/
@[megatheorem_corollary]
theorem sl3MaassCuspForm_quadTwist_norm_lFunction_half {ϕ : HeckeWhittakerForm}
    [IsSL3MaassCuspForm ϕ] (hdual : ϕ.dual = ϕ) {d : ℕ} (hd : IsOddSquarefree d) :
    ‖lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2)‖ =
      |(lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2)).re| := by
  have him := sl3MaassCuspForm_quadTwist_lFunction_half_im hdual hd
  have hreal : lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2) =
      ((lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2)).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
  conv_lhs => rw [hreal]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- Unconditional convergence of the prime-square Dirichlet series
$\sum_p (\mathrm{Re}\,\lambda(p, 1))^2 / p^s$ for every real $s > 1$ and every self-dual
normalized analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form $\phi$. -/
@[megatheorem_corollary]
theorem liuWangYe_summable_coeff_sq_div_rpow {ϕ : HeckeWhittakerForm} [IsSL3MaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ ((ϕ.coeff p 1).re) ^ 2 / ((p : ℕ) : ℝ) ^ s) :=
  summable_prime_div_rpow_of_log_log_asymp (fun _ _ ↦ sq_nonneg _)
    (liuWangYe_sl3_prime_sq_sum ϕ hdual) hs

/-- Logarithmic prime-square upper bound
$\sum_{p \le Y} (\mathrm{Re}\,\lambda(p, 1))^2 (\log p) / p \le C_1 \log Y + C_2$ for all
$Y \ge 2$ and every self-dual normalized analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp
form $\phi$. -/
@[megatheorem_corollary]
theorem liuWangYe_sum_coeff_sq_mul_log_div_le {ϕ : HeckeWhittakerForm} [IsSL3MaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ Y : ℝ, 2 ≤ Y →
      ∑ p ∈ (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime,
        ((ϕ.coeff p 1).re) ^ 2 * Real.log (p : ℝ) / (p : ℝ) ≤ C₁ * Real.log Y + C₂ := by
  obtain ⟨C, hlog⟩ := liuWangYe_sl3_prime_sq_sum ϕ hdual
  have hC : 0 ≤ C := (abs_nonneg _).trans (hlog 2 le_rfl)
  exact ⟨1 + 2 * C, 1 / 2, by linarith, by norm_num, fun Y hY ↦
    sum_prime_mul_log_div_le_of_log_log_asymp (fun _ _ ↦ sq_nonneg _) hC hlog hY⟩


end SL3Corollaries

end PaperLib.AutomorphicForm
