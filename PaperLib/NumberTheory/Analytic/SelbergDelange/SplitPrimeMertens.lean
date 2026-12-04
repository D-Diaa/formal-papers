module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Split-Prime Squarefree Numbers, Sum-of-Two-Squares Multiplicity, and Mertens Estimates Mod 4

Foundational arithmetic and analytic estimates for primes $p \equiv 1 \pmod 4$ and squarefree
products of such primes, under standard Lean axioms:

- `PaperLib.AnalyticNumberTheory.IsSplitPrimeSquarefree`: positive squarefree numbers whose prime
  divisors all satisfy $p \equiv 1 \pmod 4$, with closure under prime multiplication and witnesses;
- `PaperLib.AnalyticNumberTheory.twoSquareCount` and
  `PaperLib.AnalyticNumberTheory.two_pow_omega_le_twoSquareCount`: the lower bound
  $2^{\omega(n)} \le r_2(n)$ via splitting in $\mathbb{Z}[i]$;
- `PaperLib.AnalyticNumberTheory.chebyshevThetaModFour`,
  `PaperLib.AnalyticNumberTheory.mertensFirstSumModFour`, and
  `PaperLib.AnalyticNumberTheory.mertensSecondSumModFour`, with Siegel–Walfisz error
  $\theta(x; 4, 1) = x / 2 + O(x / (\log x)^3)$ and Abel-summation Mertens estimates.
-/

public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction

namespace PaperLib.AnalyticNumberTheory

/-! ### 1. Split-Prime Squarefree Numbers -/

/-- A positive squarefree natural number all of whose prime divisors satisfy
$p \equiv 1 \pmod 4$. -/
def IsSplitPrimeSquarefree (n : ℕ) : Prop :=
  0 < n ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.IsSplitPrimeSquarefree`. -/
theorem isSplitPrimeSquarefree_def (n : ℕ) :
    IsSplitPrimeSquarefree n =
      (0 < n ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) := by rfl

/-- Characterization of `PaperLib.AnalyticNumberTheory.IsSplitPrimeSquarefree`. -/
@[grind =]
theorem isSplitPrimeSquarefree_iff (n : ℕ) :
    IsSplitPrimeSquarefree n ↔
      0 < n ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1 := Iff.rfl

/-- `1` is split-prime squarefree. -/
theorem isSplitPrimeSquarefree_one : IsSplitPrimeSquarefree 1 :=
  ⟨Nat.one_pos, squarefree_one, fun _ hp h ↦ absurd (Nat.dvd_one.mp h) hp.ne_one⟩

/-- Positivity projection from `PaperLib.AnalyticNumberTheory.IsSplitPrimeSquarefree`. -/
theorem IsSplitPrimeSquarefree.pos {n : ℕ} (hn : IsSplitPrimeSquarefree n) : 0 < n := hn.1

/-- Squarefreeness projection from `PaperLib.AnalyticNumberTheory.IsSplitPrimeSquarefree`. -/
theorem IsSplitPrimeSquarefree.squarefree {n : ℕ} (hn : IsSplitPrimeSquarefree n) :
    Squarefree n := hn.2.1

/-- Modulo-`4` prime-divisor projection from
`PaperLib.AnalyticNumberTheory.IsSplitPrimeSquarefree`. -/
theorem IsSplitPrimeSquarefree.mod_four {n p : ℕ} (hn : IsSplitPrimeSquarefree n) (hp : p.Prime)
    (hpn : p ∣ n) : p % 4 = 1 := hn.2.2 p hp hpn

/-- Multiplying a split-prime squarefree number by a new prime $p \equiv 1 \pmod 4$ preserves
`PaperLib.AnalyticNumberTheory.IsSplitPrimeSquarefree`. -/
theorem IsSplitPrimeSquarefree.mul_prime {n p : ℕ} (hn : IsSplitPrimeSquarefree n) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hndvd : ¬ p ∣ n) : IsSplitPrimeSquarefree (n * p) := by
  refine ⟨Nat.mul_pos hn.pos hp.pos, (Nat.squarefree_mul
    (hp.coprime_iff_not_dvd.mpr hndvd).symm).mpr ⟨hn.squarefree, hp.squarefree⟩, fun q hq h ↦ ?_⟩
  rcases hq.dvd_mul.mp h with hqn | hqp
  · exact hn.mod_four hq hqn
  · rcases (Nat.dvd_prime hp).mp hqp with rfl | rfl
    · exact absurd rfl hq.ne_one
    · exact hp4

/-- Concrete witness: $65 = 5 \cdot 13$ is split-prime squarefree. -/
theorem isSplitPrimeSquarefree_65 : IsSplitPrimeSquarefree 65 := by
  have h5 := isSplitPrimeSquarefree_one.mul_prime (p := 5) (by decide) (by decide) (by decide)
  simpa using h5.mul_prime (p := 13) (by decide) (by decide) (by decide)

/-- Concrete non-witness: $3$ is not split-prime squarefree since $3 \equiv 3 \pmod 4$. -/
theorem not_isSplitPrimeSquarefree_3 : ¬ IsSplitPrimeSquarefree 3 :=
  fun h ↦ absurd (h.mod_four Nat.prime_three dvd_rfl) (by decide)

/-! ### 2. Two-Square Lattice Point Count and Gaussian Splitting -/

/-- The number of integer solutions $(a, b) \in \mathbb{Z}^2$ to $a^2 + b^2 = n$. -/
def twoSquareCount (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    (fun ab ↦ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ))).card

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.twoSquareCount`. -/
theorem twoSquareCount_def (n : ℕ) :
    twoSquareCount n =
      ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        (fun ab ↦ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ))).card := by rfl

private lemma abs_le_of_sq_le_natCast {m : ℤ} {n : ℕ} (h : m ^ 2 ≤ (n : ℤ)) : |m| ≤ (n : ℤ) := by
  by_cases hm : m = 0 <;> [simp [hm]; nlinarith [abs_pos.mpr hm, sq_abs m]]

/-- Equivalence between `PaperLib.AnalyticNumberTheory.twoSquareCount n` and `Set.ncard` of all
integer solutions $(a, b) \in \mathbb{Z}^2$ with $a^2 + b^2 = n$. -/
theorem twoSquareCount_eq_ncard (n : ℕ) :
    twoSquareCount n = Set.ncard {ab : ℤ × ℤ | ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ)} := by
  rw [twoSquareCount_def, ← Set.ncard_coe_finset]
  congr 1; ext ⟨a, b⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun hab ↦ ⟨abs_le.mp (abs_le_of_sq_le_natCast (by linarith [sq_nonneg b])),
    abs_le.mp (abs_le_of_sq_le_natCast (by linarith [sq_nonneg a]))⟩

/-- Concrete witness: $r_2(5) = 8$. -/
theorem twoSquareCount_five : twoSquareCount 5 = 8 := by rw [twoSquareCount_def]; decide

private lemma gaussianInt_prime_of_norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hz : z.norm = (p : ℤ)) : Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu ↦ hp.ne_one (by
    exact_mod_cast (hz ▸ (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mpr hu : (p : ℤ) = 1)),
    fun x y hxy ↦ ?_⟩
  have hmul : p = x.norm.natAbs * y.norm.natAbs := by
    rw [← Int.natCast_inj, Nat.cast_mul, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg x),
      Int.natAbs_of_nonneg (GaussianInt.norm_nonneg y), ← Zsqrtd.norm_mul, ← hxy, hz]
  rcases hp.eq_one_or_self_of_dvd x.norm.natAbs ⟨y.norm.natAbs, hmul⟩ with hx1 | hxp
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp hx1)
  · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp
      (by rw [hxp] at hmul; exact (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)).symm))

private lemma exists_splitGauss_factor {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ π : GaussianInt, π.norm = (p : ℤ) ∧ Prime π ∧ Prime (star π) ∧
      ¬ Associated π (star π) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ha0 : a ≠ 0 := fun h ↦ hp.not_isSquare ⟨b, by subst h; rw [← sq]; linarith⟩
  have hb0 : b ≠ 0 := fun h ↦ hp.not_isSquare ⟨a, by subst h; rw [← sq]; linarith⟩
  have hab_ne : a ≠ b := fun h ↦ by subst h; omega
  let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hnorm : π.norm = (p : ℤ) := by
    rw [Zsqrtd.norm_def]; have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
    linarith
  refine ⟨π, hnorm, gaussianInt_prime_of_norm_prime hp hnorm,
    gaussianInt_prime_of_norm_prime hp ((Zsqrtd.norm_conj π).trans hnorm), fun ⟨u, hu⟩ ↦ ?_⟩
  have hun : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
  rw [Zsqrtd.norm_def] at hun
  have hre := congrArg Zsqrtd.re hu; have him := congrArg Zsqrtd.im hu
  simp only [π, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hre him
  have hre_bd : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 :=
    ⟨by nlinarith [mul_self_nonneg (u : GaussianInt).im],
     by nlinarith [mul_self_nonneg (u : GaussianInt).im]⟩
  rcases (by omega : (u : GaussianInt).re = 0 ∨ (u : GaussianInt).re = 1 ∨
      (u : GaussianInt).re = -1) with h0 | h1 | hm1
  · rcases sq_eq_one_iff.mp (by nlinarith : (u : GaussianInt).im ^ 2 = 1) with hi | hi <;>
      [simp only [h0, hi] at hre; simp only [h0, hi] at hre] <;> omega
  · simp only [h1, show (u : GaussianInt).im = 0 by nlinarith] at him; omega
  · simp only [hm1, show (u : GaussianInt).im = 0 by nlinarith] at hre; omega

private noncomputable def splitGauss (p : ℕ) : GaussianInt := by
  classical
  exact if h : p.Prime ∧ p % 4 = 1 then Classical.choose (exists_splitGauss_factor h.1 h.2) else 1

private lemma splitGauss_spec {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (splitGauss p).norm = (p : ℤ) ∧ Prime (splitGauss p) ∧ Prime (star (splitGauss p)) ∧
      ¬ Associated (splitGauss p) (star (splitGauss p)) := by
  classical
  simp only [splitGauss]; split_ifs with h
  · exact Classical.choose_spec (exists_splitGauss_factor hp hp4)
  · exact absurd ⟨hp, hp4⟩ h

private lemma gaussianInt_norm_prod (s : Finset ℕ) (f : ℕ → GaussianInt) :
    (∏ p ∈ s, f p).norm = ∏ p ∈ s, (f p).norm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Zsqrtd.norm_mul, ih]

private lemma prime_dvd_finset_prod {x : GaussianInt} (hx : Prime x) (s : Finset ℕ)
    (f : ℕ → GaussianInt) (hd : x ∣ ∏ q ∈ s, f q) : ∃ q ∈ s, x ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (isUnit_iff_dvd_one.mpr (by simpa using hd)) hx.not_isUnit
  | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hd
      rcases hx.dvd_or_dvd hd with h1 | h2
      · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
      · obtain ⟨q, hq, hqd⟩ := ih h2; exact ⟨q, Finset.mem_insert_of_mem hq, hqd⟩

private lemma associated_of_prime_dvd_prime {x y : GaussianInt} (hx : Prime x) (hy : Prime y)
    (hdvd : x ∣ y) : Associated x y := by
  obtain ⟨c, rfl⟩ := hdvd
  rcases hy.irreducible.isUnit_or_isUnit rfl with hux | huc
  · exact absurd hux hx.not_isUnit
  · exact ⟨huc.unit, by simp⟩

/-- Every split-prime squarefree positive integer $n$ satisfies $2^{\omega(n)} \le r_2(n)$. -/
theorem two_pow_omega_le_twoSquareCount {n : ℕ} (hn : IsSplitPrimeSquarefree n) :
    2 ^ ArithmeticFunction.cardDistinctFactors n ≤ twoSquareCount n := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← Finset.card_powerset,
    twoSquareCount_def]
  let Φ : Finset ℕ → GaussianInt := fun S ↦
    (∏ p ∈ S, splitGauss p) * (∏ p ∈ n.primeFactors \ S, star (splitGauss p))
  have hspec : ∀ {p}, p ∈ n.primeFactors → (splitGauss p).norm = (p : ℤ) ∧
      Prime (splitGauss p) ∧ Prime (star (splitGauss p)) ∧
      ¬ Associated (splitGauss p) (star (splitGauss p)) := fun hp ↦
    splitGauss_spec (Nat.prime_of_mem_primeFactors hp)
      (hn.mod_four (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  refine Finset.card_le_card_of_injOn (fun S ↦ ((Φ S).re, (Φ S).im)) (fun S hS ↦ ?_)
    (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
  · have hSn : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hnorm : (Φ S).norm = (n : ℤ) := calc
      (Φ S).norm = (∏ p ∈ S, (splitGauss p).norm) *
          (∏ p ∈ n.primeFactors \ S, (star (splitGauss p)).norm) := by
            simp only [Φ, Zsqrtd.norm_mul, gaussianInt_norm_prod]
      _ = (∏ p ∈ S, (p : ℤ)) * (∏ p ∈ n.primeFactors \ S, (p : ℤ)) := by
            congr 1
            · exact Finset.prod_congr rfl fun p hp ↦ (hspec (hSn hp)).1
            · exact Finset.prod_congr rfl fun p hp ↦
                (Zsqrtd.norm_conj _).trans (hspec (Finset.mem_sdiff.mp hp).1).1
      _ = ∏ p ∈ n.primeFactors, (p : ℤ) := by rw [mul_comm, Finset.prod_sdiff hSn]
      _ = (n : ℤ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn.squarefree]
    have hsq : (Φ S).re ^ 2 + (Φ S).im ^ 2 = (n : ℤ) := by rw [Zsqrtd.norm_def] at hnorm; linarith
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨abs_le.mp (abs_le_of_sq_le_natCast (by linarith [sq_nonneg (Φ S).im])),
      abs_le.mp (abs_le_of_sq_le_natCast (by linarith [sq_nonneg (Φ S).re]))⟩, hsq⟩
  · have hΦ : Φ S₁ = Φ S₂ := by ext <;> [exact congrArg Prod.fst hEq; exact congrArg Prod.snd hEq]
    have hsub : ∀ {A B : Finset ℕ}, A ⊆ n.primeFactors → B ⊆ n.primeFactors →
        Φ A = Φ B → A ⊆ B := by
      intro A B hAn hBn hAB p hpA
      have hsp := hspec (hAn hpA)
      have hdvd : splitGauss p ∣ Φ B := hAB ▸ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hpA) _
      rcases hsp.2.1.dvd_or_dvd hdvd with h1 | h2
      · obtain ⟨q, hqB, hdvd_q⟩ := prime_dvd_finset_prod hsp.2.1 B splitGauss h1
        have hnorm_eq := Zsqrtd.norm_eq_of_associated (by norm_num)
          (associated_of_prime_dvd_prime hsp.2.1 (hspec (hBn hqB)).2.1 hdvd_q)
        rw [hsp.1, (hspec (hBn hqB)).1, Nat.cast_inj] at hnorm_eq; rwa [hnorm_eq]
      · obtain ⟨q, hqB, hdvd_q⟩ :=
          prime_dvd_finset_prod hsp.2.1 (n.primeFactors \ B) (fun r ↦ star (splitGauss r)) h2
        have hsq := hspec (Finset.mem_sdiff.mp hqB).1
        have hass := associated_of_prime_dvd_prime hsp.2.1 hsq.2.2.1 hdvd_q
        have hnorm_eq := Zsqrtd.norm_eq_of_associated (by norm_num) hass
        rw [hsp.1, Zsqrtd.norm_conj, hsq.1, Nat.cast_inj] at hnorm_eq
        subst hnorm_eq; exact absurd hass hsp.2.2.2
    exact Finset.Subset.antisymm
      (hsub (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂) hΦ)
      (hsub (Finset.mem_powerset.mp hS₂) (Finset.mem_powerset.mp hS₁) hΦ.symm)

/-! ### 3. Chebyshev Theta and Mertens Sums Modulo 4 -/

private lemma sum_modFour_nonneg {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (x : ℝ) :
    0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), f p :=
  Finset.sum_nonneg fun p _ ↦ hf p

private lemma sum_modFour_mono {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    Monotone fun x : ℝ ↦
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), f p := fun _ _ hxy ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))
    fun p _ _ ↦ hf p

/-- Chebyshev $\theta$-function restricted to primes $p \equiv 1 \pmod 4$. -/
noncomputable def chebyshevThetaModFour (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.chebyshevThetaModFour`. -/
theorem chebyshevThetaModFour_def (x : ℝ) :
    chebyshevThetaModFour x =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), Real.log (p : ℝ) := by
  rfl

/-- `PaperLib.AnalyticNumberTheory.chebyshevThetaModFour` is nonnegative everywhere. -/
theorem chebyshevThetaModFour_nonneg (x : ℝ) : 0 ≤ chebyshevThetaModFour x :=
  chebyshevThetaModFour_def x ▸ sum_modFour_nonneg Real.log_natCast_nonneg x

/-- `PaperLib.AnalyticNumberTheory.chebyshevThetaModFour` is monotone. -/
theorem chebyshevThetaModFour_mono : Monotone chebyshevThetaModFour :=
  fun x y h ↦ (chebyshevThetaModFour_def x ▸ chebyshevThetaModFour_def y ▸
    sum_modFour_mono Real.log_natCast_nonneg h)

/-- First Mertens sum restricted to primes $p \equiv 1 \pmod 4$. -/
noncomputable def mertensFirstSumModFour (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), Real.log (p : ℝ) / (p : ℝ)

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.mertensFirstSumModFour`. -/
theorem mertensFirstSumModFour_def (x : ℝ) :
    mertensFirstSumModFour x =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ) / (p : ℝ) := by rfl

/-- `PaperLib.AnalyticNumberTheory.mertensFirstSumModFour` is nonnegative everywhere. -/
theorem mertensFirstSumModFour_nonneg (x : ℝ) : 0 ≤ mertensFirstSumModFour x :=
  mertensFirstSumModFour_def x ▸
    sum_modFour_nonneg (fun p ↦ div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) x

/-- `PaperLib.AnalyticNumberTheory.mertensFirstSumModFour` is monotone. -/
theorem mertensFirstSumModFour_mono : Monotone mertensFirstSumModFour :=
  fun x y h ↦ (mertensFirstSumModFour_def x ▸ mertensFirstSumModFour_def y ▸
    sum_modFour_mono (fun p ↦ div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) h)

/-- Second Mertens sum restricted to primes $p \equiv 1 \pmod 4$. -/
noncomputable def mertensSecondSumModFour (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), (p : ℝ)⁻¹

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.mertensSecondSumModFour`. -/
theorem mertensSecondSumModFour_def (x : ℝ) :
    mertensSecondSumModFour x =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), (p : ℝ)⁻¹ := by rfl

/-- `PaperLib.AnalyticNumberTheory.mertensSecondSumModFour` is nonnegative everywhere. -/
theorem mertensSecondSumModFour_nonneg (x : ℝ) : 0 ≤ mertensSecondSumModFour x :=
  mertensSecondSumModFour_def x ▸
    sum_modFour_nonneg (fun p ↦ inv_nonneg.mpr (Nat.cast_nonneg p)) x

/-- `PaperLib.AnalyticNumberTheory.mertensSecondSumModFour` is monotone. -/
theorem mertensSecondSumModFour_mono : Monotone mertensSecondSumModFour :=
  fun x y h ↦ (mertensSecondSumModFour_def x ▸ mertensSecondSumModFour_def y ▸
    sum_modFour_mono (fun p ↦ inv_nonneg.mpr (Nat.cast_nonneg p)) h)

/-! ### 4. Chebyshev Upper Bound and Siegel–Walfisz Error Bound Modulo 4 -/

private lemma chebyshevThetaModFour_le_theta (x : ℝ) :
    chebyshevThetaModFour x ≤ Chebyshev.theta x := by
  rw [chebyshevThetaModFour_def, Chebyshev.theta_eq_sum_Icc]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
    (fun p _ _ ↦ Real.log_natCast_nonneg p)
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨Nat.zero_le _, hp.1.2⟩, hp.2.1⟩

/-- Linear upper bound $\theta(x; 4, 1) \le C x$ for $x \ge 1$. -/
theorem exists_chebyshevThetaModFour_le :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → chebyshevThetaModFour x ≤ C * x :=
  ⟨Real.log 4, Real.log_pos (by norm_num), fun x hx ↦
    (chebyshevThetaModFour_le_theta x).trans (Chebyshev.theta_le_log4_mul_x (by linarith))⟩

private lemma log_pow_three_le_27_of_lt_nine {x : ℝ} (hx : 3 ≤ x) (hx9 : x < 9) :
    Real.log x ^ 3 ≤ 27 := by
  have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < Real.exp 1)
    (by norm_num) (by norm_num : 3 ≠ 0)
  rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
  have hlog : Real.log x ≤ 3 :=
    (Real.log_exp 3) ▸ Real.log_le_log (by linarith) (hx9.le.trans (by linarith))
  calc Real.log x ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 3
    _ = 27 := by norm_num

private lemma log_pow_three_le_27_mul {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 3 ≤ 27 * x := by
  have h1 := pow_le_pow_left₀ (Real.log_nonneg hx)
    (Real.log_le_rpow_div (by linarith) (by norm_num : (0 : ℝ) < 1 / 3)) 3
  have h2 : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [div_pow, h2] at h1; norm_num at h1; linarith

/-- Siegel–Walfisz polynomial-log saving for primes $p \equiv 1 \pmod 4$:
$|\theta(x; 4, 1) - x / 2| \le C x / (\log x)^3$ for all $x \ge 3$. -/
theorem exists_abs_chebyshevThetaModFour_sub_half_le :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → |chebyshevThetaModFour x - x / 2| ≤ C * x / Real.log x ^ 3 := by
  obtain ⟨C₀, hC₀_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap 3 (by norm_num)
  let C₁ : ℝ := 27 * (Real.log 4 + 1)
  let C₂ : ℝ := 8 * C₀ + 8192 + 14
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun x hx ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog3_pos : 0 < Real.log x ^ 3 := pow_pos hlog_pos 3
  rw [le_div_iff₀ hlog3_pos]
  by_cases hx9 : x < 9
  · have hθ_bd : |chebyshevThetaModFour x - x / 2| ≤ (Real.log 4 + 1) * x := by
      have hle :=
        (chebyshevThetaModFour_le_theta x).trans (Chebyshev.theta_le_log4_mul_x (by linarith))
      have hnn := chebyshevThetaModFour_nonneg x
      rw [abs_le]; constructor <;> nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    have := mul_le_mul hθ_bd (log_pow_three_le_27_of_lt_nine hx hx9) hlog3_pos.le (by positivity)
    have hmax : C₁ * x ≤ max C₁ C₂ * x := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    linarith
  · push Not at hx9
    let N : ℕ := ⌊x⌋₊
    have hN9 : 9 ≤ N := Nat.le_floor hx9
    have hN_real : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN9
    have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hlogN2 : 2 ≤ Real.log (N : ℝ) := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.72) 2
      rw [← Real.exp_nat_mul] at hpow
      exact (Real.log_exp 2) ▸ Real.log_le_log (Real.exp_pos 2) (by norm_num at hpow; linarith)
    have hq4 : ((4 : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have := pow_le_pow_left₀ (by norm_num) hlogN2 3; norm_num; linarith
    have hsw := hSW N 4 1 (by omega) (by norm_num) hq4 (by decide)
    rw [show (4 : ℕ).totient = 2 by decide] at hsw
    have hlog3_rel : Real.log x ^ 3 ≤ 8 * Real.log (N : ℝ) ^ 3 := by
      have hlog_rel : Real.log x ≤ 2 * Real.log (N : ℝ) :=
        (Real.log_le_log (by linarith) (show x ≤ (N : ℝ) ^ 2 by nlinarith)).trans_eq
          (by rw [Real.log_pow]; norm_num)
      have := pow_le_pow_left₀ hlog_pos.le hlog_rel 3; linarith
    let S₁ : ℝ := ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % 4 = 1 % 4),
      ArithmeticFunction.vonMangoldt n
    have hsw_x : |S₁ - (N : ℝ) / 2| * Real.log x ^ 3 ≤ 8 * C₀ * x := by
      have hlogN3_pos : 0 < Real.log (N : ℝ) ^ 3 := pow_pos (by linarith) 3
      calc |S₁ - (N : ℝ) / 2| * Real.log x ^ 3
          ≤ (C₀ * (N : ℝ) / Real.log (N : ℝ) ^ 3) * (8 * Real.log (N : ℝ) ^ 3) :=
            mul_le_mul (by simpa [S₁, Real.rpow_natCast] using hsw) hlog3_rel
              hlog3_pos.le (by positivity)
        _ = 8 * C₀ * (N : ℝ) := by field_simp
        _ ≤ 8 * C₀ * x := by gcongr
    have hS₁_sub_θ : |S₁ - chebyshevThetaModFour x| ≤ 2 * Real.sqrt x * Real.log x := by
      have hθ_eq : chebyshevThetaModFour x =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.Prime ∧ n % 4 = 1),
            ArithmeticFunction.vonMangoldt n :=
        chebyshevThetaModFour_def x ▸ Finset.sum_congr rfl fun p hp ↦
          (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm
      have hdiff : S₁ - chebyshevThetaModFour x =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime ∧ n % 4 = 1),
            ArithmeticFunction.vonMangoldt n := by
        rw [hθ_eq]; simp only [S₁, Finset.sum_filter, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by
          by_cases hp : n.Prime <;> by_cases hm : n % 4 = 1 <;> simp [hp, hm]
      have hle_psi : S₁ - chebyshevThetaModFour x ≤ Chebyshev.psi x - Chebyshev.theta x := by
        rw [hdiff, Chebyshev.psi_sub_theta_eq_sum_not_prime]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_)
          (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2.1⟩
      rw [abs_of_nonneg (hdiff ▸ Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
      exact hle_psi.trans
        ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)))
    have hpp_x : |S₁ - chebyshevThetaModFour x| * Real.log x ^ 3 ≤ 8192 * x := by
      have hlog4 : Real.log x ^ 4 ≤ 4096 * Real.sqrt x := by
        have h1 := pow_le_pow_left₀ hlog_pos.le
          (Real.log_le_rpow_div (by linarith) (by norm_num : (0 : ℝ) < 1 / 8)) 4
        have h2 : (x ^ (1 / 8 : ℝ)) ^ (4 : ℕ) = Real.sqrt x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]; norm_num
        rw [div_pow, h2] at h1; norm_num at h1; linarith
      calc |S₁ - chebyshevThetaModFour x| * Real.log x ^ 3
          ≤ (2 * Real.sqrt x * Real.log x) * Real.log x ^ 3 :=
            mul_le_mul_of_nonneg_right hS₁_sub_θ hlog3_pos.le
        _ ≤ 2 * Real.sqrt x * (4096 * Real.sqrt x) := by
            rw [show (2 * Real.sqrt x * Real.log x) * Real.log x ^ 3 =
              2 * Real.sqrt x * Real.log x ^ 4 by ring]; gcongr
        _ = 8192 * x := by
            rw [show 2 * Real.sqrt x * (4096 * Real.sqrt x) =
              8192 * (Real.sqrt x * Real.sqrt x) by ring, Real.mul_self_sqrt (by linarith)]
    have hfloor_x : |(N : ℝ) / 2 - x / 2| * Real.log x ^ 3 ≤ 14 * x := by
      have hhalf : |(N : ℝ) / 2 - x / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      have := mul_le_mul hhalf (log_pow_three_le_27_mul (by linarith)) hlog3_pos.le (by norm_num)
      linarith
    have htri : |chebyshevThetaModFour x - x / 2| ≤
        |S₁ - chebyshevThetaModFour x| + |S₁ - (N : ℝ) / 2| + |(N : ℝ) / 2 - x / 2| := by
      have h1 := abs_add_le (-(S₁ - chebyshevThetaModFour x)) (S₁ - (N : ℝ) / 2)
      have h2 := abs_add_le (-(S₁ - chebyshevThetaModFour x) + (S₁ - (N : ℝ) / 2))
        ((N : ℝ) / 2 - x / 2)
      rw [abs_neg] at h1
      rw [show chebyshevThetaModFour x - x / 2 =
        -(S₁ - chebyshevThetaModFour x) + (S₁ - (N : ℝ) / 2) + ((N : ℝ) / 2 - x / 2) by ring]
      linarith
    have hmul := mul_le_mul_of_nonneg_right htri hlog3_pos.le
    have hmax : C₂ * x ≤ max C₁ C₂ * x :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    linarith

/-! ### 5. Mertens First and Second Theorems Modulo 4 -/

private lemma sum_Icc_filter_modFour_eq (w : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, if k.Prime ∧ k % 4 = 1 then w k else 0) =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), w p := by
  have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp), ite_eq_right (by simp [Nat.not_prime_zero]), zero_add,
    Finset.sum_filter]

private lemma sum_Icc_three_filter_zero {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, ¬ (k.Prime ∧ k % 4 = 1) → c k = 0) :
    ∑ k ∈ Finset.Icc 0 ⌊(3 : ℝ)⌋₊, c k = 0 := by
  rw [Nat.floor_ofNat]; refine Finset.sum_eq_zero fun k hk ↦ hc k fun ⟨hp, hp4⟩ ↦ ?_
  have hk_le : k ≤ 3 := (Finset.mem_Icc.mp hk).2
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    revert hp hp4 <;> decide

private lemma continuousOn_inv_Icc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc a b) :=
  continuousOn_inv₀.mono fun _ (ht : _ ∈ Set.Icc a b) ↦ (ha.trans_le ht.1).ne'

private lemma continuousOn_inv_div_log_sq_Icc {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Icc a b) :=
  (continuousOn_inv_Icc (zero_lt_one.trans ha)).div
    ((Real.continuousOn_log.mono fun _ (ht : _ ∈ Set.Icc a b) ↦
      (zero_lt_one.trans (ha.trans_le ht.1)).ne').pow 2)
    fun _ ht ↦ pow_ne_zero 2 (Real.log_pos (ha.trans_le ht.1)).ne'

private lemma abel_sum_modFour (w : ℕ → ℝ) (S f g' : ℝ → ℝ) {x : ℝ} (hx : 3 ≤ x)
    (hS : ∀ t : ℝ, 0 ≤ t →
      (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, if k.Prime ∧ k % 4 = 1 then w k else 0) = S t)
    (hf : ∀ t ∈ Set.Icc (3 : ℝ) x, HasDerivAt f (-g' t) t)
    (hg' : ContinuousOn g' (Set.Icc (3 : ℝ) x)) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), f (p : ℝ) * w p) =
      f x * S x + ∫ t in Set.Ioc 3 x, g' t * S t := by
  let c : ℕ → ℝ := fun k ↦ if k.Prime ∧ k % 4 = 1 then w k else 0
  have hf_int : IntegrableOn (deriv f) (Set.Icc (3 : ℝ) x) :=
    hg'.neg.integrableOn_Icc.congr_fun (fun t ht ↦ (hf t ht).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (by norm_num : (0 : ℝ) ≤ 3) hx
    (fun t ht ↦ (hf t ht).differentiableAt) hf_int
  have h3_c : ∑ k ∈ Finset.Icc 0 ⌊(3 : ℝ)⌋₊, c k = 0 :=
    sum_Icc_three_filter_zero fun _ hnot ↦ ite_eq_right hnot
  have h3_fc : ∑ k ∈ Finset.Icc 0 ⌊(3 : ℝ)⌋₊, f (k : ℝ) * c k = 0 :=
    sum_Icc_three_filter_zero fun _ hnot ↦ by simp [c, ite_eq_right hnot]
  have hsdiff : Finset.Icc 0 ⌊x⌋₊ \ Finset.Icc 0 ⌊(3 : ℝ)⌋₊ = Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊x⌋₊ := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hlhs : ∑ k ∈ Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊x⌋₊, f (k : ℝ) * c k =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), f (p : ℝ) * w p := by
    rw [← hsdiff, ← add_zero (∑ k ∈ Finset.Icc 0 ⌊x⌋₊ \ Finset.Icc 0 ⌊(3 : ℝ)⌋₊, f (k : ℝ) * c k),
      ← h3_fc, Finset.sum_sdiff (Finset.Icc_subset_Icc_right (Nat.floor_mono hx)),
      ← sum_Icc_filter_modFour_eq (fun k ↦ f (k : ℝ) * w k) x]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [c]; split_ifs <;> [rfl; exact mul_zero _]
  have hint_eq : ∫ t in Set.Ioc 3 x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc 3 x, g' t * S t := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [(hf t (Set.Ioc_subset_Icc_self ht)).deriv, hS t (by linarith [ht.1])]; ring
  rwa [hlhs, hS x (by linarith), h3_c, mul_zero, sub_zero, hint_eq, sub_neg_eq_add] at habel

/-- First Mertens theorem for primes $p \equiv 1 \pmod 4$:
$|M_1(x; 4, 1) - \frac{1}{2}\log x| \le C$ for all $x \ge 3$. -/
theorem exists_abs_mertensFirstSumModFour_sub_half_log_le :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → |mertensFirstSumModFour x - (1 / 2 : ℝ) * Real.log x| ≤ C := by
  obtain ⟨C₇, hC₇_pos, hθ_err⟩ := exists_abs_chebyshevThetaModFour_sub_half_le
  let E : ℝ → ℝ := fun t ↦ chebyshevThetaModFour t - t / 2
  refine ⟨1 / 2 + (1 / 2 : ℝ) * Real.log 3 + C₇ / Real.log 3 ^ 3 + C₇ / Real.log 3 ^ 2,
    by positivity, fun x hx ↦ ?_⟩
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have habel := abel_sum_modFour (fun k ↦ Real.log (k : ℝ)) chebyshevThetaModFour
    (fun t ↦ t⁻¹) (fun t ↦ (t ^ 2)⁻¹) hx
    (fun t _ ↦ by rw [chebyshevThetaModFour_def, sum_Icc_filter_modFour_eq])
    (fun t ht ↦ hasDerivAt_inv (by linarith [ht.1] : t ≠ 0))
    (ContinuousOn.inv₀ (continuousOn_pow 2) fun t (ht : t ∈ Set.Icc (3 : ℝ) x) ↦
      pow_ne_zero 2 (by linarith [ht.1] : t ≠ 0))
  have hlhs_eq : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
      (p : ℝ)⁻¹ * Real.log (p : ℝ)) = mertensFirstSumModFour x :=
    mertensFirstSumModFour_def x ▸ Finset.sum_congr rfl fun _ _ ↦ inv_mul_eq_div _ _
  have hC_int : IntegrableOn (fun t : ℝ ↦ (C₇ / Real.log 3) * (t⁻¹ / Real.log t ^ 2))
      (Set.Ioc 3 x) :=
    (continuousOn_const.mul (continuousOn_inv_div_log_sq_Icc
      (by norm_num : (1 : ℝ) < 3))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hE_le : ∀ t : ℝ, 3 ≤ t → ‖E t / t ^ 2‖ ≤ (C₇ / Real.log 3) * (t⁻¹ / Real.log t ^ 2) := by
    intro t ht3
    have ht0 : t ≠ 0 := by linarith
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog_le : Real.log 3 ≤ Real.log t := Real.log_le_log (by norm_num) ht3
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
    calc |E t| / t ^ 2 ≤ (C₇ * t / Real.log t ^ 3) / t ^ 2 :=
          div_le_div_of_nonneg_right (hθ_err t ht3) (sq_nonneg t)
      _ = (C₇ / Real.log t) * (t⁻¹ / Real.log t ^ 2) := by field_simp
      _ ≤ (C₇ / Real.log 3) * (t⁻¹ / Real.log t ^ 2) := by gcongr
  have hint_main : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t⁻¹) (Set.Ioc 3 x) :=
    (continuousOn_const.mul (continuousOn_inv_Icc
      (by norm_num : (0 : ℝ) < 3))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hE_meas : AEStronglyMeasurable (fun t : ℝ ↦ E t / t ^ 2) (volume.restrict (Set.Ioc 3 x)) :=
    ((chebyshevThetaModFour_mono.measurable.sub (measurable_id.div_const 2)).div
      (measurable_id.pow_const 2)).aestronglyMeasurable.restrict
  have hint_err : IntegrableOn (fun t : ℝ ↦ E t / t ^ 2) (Set.Ioc 3 x) :=
    hC_int.mono' hE_meas ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hE_le t ht.1.le)
  have hint_log : ∫ t in Set.Ioc 3 x, (1 / 2 : ℝ) * t⁻¹ =
      (1 / 2 : ℝ) * (Real.log x - Real.log 3) := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by norm_num) (by linarith), Real.log_div (by linarith) (by norm_num)]
  have hint_split : ∫ t in Set.Ioc 3 x, (t ^ 2)⁻¹ * chebyshevThetaModFour t =
      (1 / 2 : ℝ) * (Real.log x - Real.log 3) + ∫ t in Set.Ioc 3 x, E t / t ^ 2 := by
    rw [← hint_log, ← integral_add hint_main hint_err]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      have ht0 : t ≠ 0 := (by linarith [ht.1] : 0 < t).ne'
      simp only [E]; field_simp; ring
  have hint_err_bd : |∫ t in Set.Ioc 3 x, E t / t ^ 2| ≤ C₇ / Real.log 3 ^ 2 := by
    have hnorm : |∫ t in Set.Ioc 3 x, E t / t ^ 2| ≤
        ∫ t in Set.Ioc 3 x, (C₇ / Real.log 3) * (t⁻¹ / Real.log t ^ 2) :=
      (Real.norm_eq_abs _).symm ▸ norm_integral_le_of_norm_le hC_int
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hE_le t ht.1.le)
    have hval : ∫ t in Set.Ioc 3 x, (C₇ / Real.log 3) * (t⁻¹ / Real.log t ^ 2) =
        (C₇ / Real.log 3) * ((Real.log 3)⁻¹ - (Real.log x)⁻¹) := by
      rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
        integral_inv_div_log_sq (by norm_num : (1 : ℝ) < 3) (by linarith)]
    have hle2 : (C₇ / Real.log 3) * ((Real.log 3)⁻¹ - (Real.log x)⁻¹) ≤ C₇ / Real.log 3 ^ 2 :=
      (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (Real.log_nonneg (by linarith))))
        (by positivity)).trans_eq (by ring)
    linarith
  have hEx_bd : |E x / x| ≤ C₇ / Real.log 3 ^ 3 := by
    have hlog_le : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hx0 : x ≠ 0 := by linarith
    rw [abs_div, abs_of_pos (by linarith : 0 < x)]
    calc |E x| / x ≤ (C₇ * x / Real.log x ^ 3) / x :=
          div_le_div_of_nonneg_right (hθ_err x hx) (by linarith)
      _ = C₇ / Real.log x ^ 3 := by field_simp
      _ ≤ C₇ / Real.log 3 ^ 3 := by gcongr
  rw [← hlhs_eq, habel, hint_split,
    show x⁻¹ * chebyshevThetaModFour x + ((1 / 2 : ℝ) * (Real.log x - Real.log 3) +
      ∫ t in Set.Ioc 3 x, E t / t ^ 2) - (1 / 2 : ℝ) * Real.log x =
      E x / x + (1 / 2 - (1 / 2 : ℝ) * Real.log 3) + ∫ t in Set.Ioc 3 x, E t / t ^ 2 by
        have hx0 : x ≠ 0 := by linarith
        simp only [E]; field_simp; ring]
  have h1 := (abs_add_le (E x / x + (1 / 2 - (1 / 2 : ℝ) * Real.log 3))
    (∫ t in Set.Ioc 3 x, E t / t ^ 2)).trans
    (add_le_add (abs_add_le (E x / x) (1 / 2 - (1 / 2 : ℝ) * Real.log 3)) le_rfl)
  have h2 := (abs_sub (1 / 2 : ℝ) ((1 / 2 : ℝ) * Real.log 3)).trans_eq
    (by rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)])
  linarith

/-- Second Mertens theorem for primes $p \equiv 1 \pmod 4$: there exist $B \in \mathbb{R}$ and
$C > 0$ such that $|M_2(x; 4, 1) - \frac{1}{2}\log\log x - B| \le C / \log x$ for all
$x \ge 3$. -/
theorem exists_mertensSecondConstModFour_bound :
    ∃ (B C : ℝ), 0 < C ∧
      ∀ x : ℝ, 3 ≤ x →
        |mertensSecondSumModFour x - (1 / 2 : ℝ) * Real.log (Real.log x) - B| ≤ C / Real.log x := by
  obtain ⟨C₈, hC₈_pos, hM₁_err⟩ := exists_abs_mertensFirstSumModFour_sub_half_log_le
  let R : ℝ → ℝ := fun t ↦ mertensFirstSumModFour t - (1 / 2 : ℝ) * Real.log t
  let g : ℝ → ℝ := fun t ↦ R t * (t⁻¹ / Real.log t ^ 2)
  have hg_le (t : ℝ) (ht : 3 ≤ t) : ‖g t‖ ≤ C₈ * (t⁻¹ / Real.log t ^ 2) := by
    have hpos : 0 ≤ t⁻¹ / Real.log t ^ 2 := div_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (hM₁_err t ht) hpos
  have hg_meas : AEStronglyMeasurable g :=
    (((mertensFirstSumModFour_mono.measurable.sub (Real.measurable_log.const_mul (1 / 2 : ℝ)))).mul
      (measurable_inv.div (Real.measurable_log.pow_const 2))).aestronglyMeasurable
  have hg_int {a : ℝ} (ha : 3 ≤ a) : IntegrableOn g (Set.Ioi a) :=
    ((integrableOn_inv_div_log_sq_Ioi (by linarith : (1 : ℝ) < a)).const_mul C₈).mono'
      hg_meas.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : a < t) ↦
        hg_le t (ha.trans ht.le))
  refine ⟨1 / 2 - (1 / 2 : ℝ) * Real.log (Real.log 3) + ∫ t in Set.Ioi 3, g t, 2 * C₈,
    by positivity, fun x hx ↦ ?_⟩
  have habel := abel_sum_modFour (fun k ↦ Real.log (k : ℝ) / (k : ℝ)) mertensFirstSumModFour
    (fun t ↦ (Real.log t)⁻¹) (fun t ↦ t⁻¹ / Real.log t ^ 2) hx
    (fun t _ ↦ by rw [mertensFirstSumModFour_def, sum_Icc_filter_modFour_eq])
    (fun t ht ↦ (Real.hasDerivAt_inv_log (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.1])).congr_deriv (by ring))
    (continuousOn_inv_div_log_sq_Icc (by norm_num : (1 : ℝ) < 3))
  have hlhs_eq : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
      (Real.log (p : ℝ))⁻¹ * (Real.log (p : ℝ) / (p : ℝ))) = mertensSecondSumModFour x :=
    mertensSecondSumModFour_def x ▸ Finset.sum_congr rfl fun p hp ↦ by
      have hlogp : Real.log (p : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_lt)).ne'
      field_simp
  have hint_main : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * (t⁻¹ / Real.log t)) (Set.Ioc 3 x) :=
    (continuousOn_const.mul ((continuousOn_inv_Icc (by norm_num : (0 : ℝ) < 3)).div
      (Real.continuousOn_log.mono fun _ (ht : _ ∈ Set.Icc (3 : ℝ) x) ↦
        (by linarith [ht.1] : (0 : ℝ) < _).ne') fun _ ht ↦
          (Real.log_pos (by linarith [ht.1])).ne')).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_g : IntegrableOn g (Set.Ioc 3 x) := (hg_int le_rfl).mono_set Set.Ioc_subset_Ioi_self
  have hint_log : ∫ t in Set.Ioc 3 x, (1 / 2 : ℝ) * (t⁻¹ / Real.log t) =
      (1 / 2 : ℝ) * (Real.log (Real.log x) - Real.log (Real.log 3)) := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_inv_div_log (by norm_num : (1 : ℝ) < 3) (by linarith)]
  have hint_split : ∫ t in Set.Ioc 3 x, (t⁻¹ / Real.log t ^ 2) * mertensFirstSumModFour t =
      (1 / 2 : ℝ) * (Real.log (Real.log x) - Real.log (Real.log 3)) +
        ∫ t in Set.Ioc 3 x, g t := by
    rw [← hint_log, ← integral_add hint_main hint_g]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (by linarith [ht.1] : 0 < t).ne'
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [g, R]; field_simp; ring
  have hg_split : ∫ t in Set.Ioc 3 x, g t = (∫ t in Set.Ioi 3, g t) - ∫ t in Set.Ioi x, g t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi hint_g (hg_int hx)]; ring
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htail : |∫ t in Set.Ioi x, g t| ≤ C₈ / Real.log x := by
    rw [← Real.norm_eq_abs, div_eq_mul_inv,
      ← integral_inv_div_log_sq_Ioi (by linarith : (1 : ℝ) < x), ← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrableOn_inv_div_log_sq_Ioi (by linarith : (1 : ℝ) < x)).const_mul C₈)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : x < t) ↦ hg_le t (hx.trans ht.le))
  have hRx : |R x / Real.log x| ≤ C₈ / Real.log x := by
    rw [abs_div, abs_of_pos hlogx_pos]
    exact div_le_div_of_nonneg_right (hM₁_err x hx) hlogx_pos.le
  rw [← hlhs_eq, habel, hint_split, hg_split,
    show (Real.log x)⁻¹ * mertensFirstSumModFour x +
      ((1 / 2 : ℝ) * (Real.log (Real.log x) - Real.log (Real.log 3)) +
        ((∫ t in Set.Ioi 3, g t) - ∫ t in Set.Ioi x, g t)) -
      (1 / 2 : ℝ) * Real.log (Real.log x) -
      (1 / 2 - (1 / 2 : ℝ) * Real.log (Real.log 3) + ∫ t in Set.Ioi 3, g t) =
      R x / Real.log x - ∫ t in Set.Ioi x, g t by
        rw [inv_mul_eq_div]; simp only [R]; field_simp; ring]
  exact ((abs_sub (R x / Real.log x) (∫ t in Set.Ioi x, g t)).trans
    (add_le_add hRx htail)).trans_eq (by ring)

end PaperLib.AnalyticNumberTheory
