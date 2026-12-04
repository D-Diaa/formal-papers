module

public import PaperLib.Analysis.OrthogonalPolynomials.Gegenbauer
public import PaperLib.RepresentationTheory.Lie.Lorentz.RootSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Lorentz Root Half-Sums, Zonal Spherical Harmonics, and Zhang Branching

This module develops the spherical-harmonic and $K$-type branching foundations for the rank-one
Lorentz groups $G = \mathrm{SO}(n, 1)$ with maximal compact subgroup $K = \mathrm{SO}(n)$ and
centralizer $M = \mathrm{SO}(n - 1)$:

1. **Half-sums of positive roots and Gelfand–Tsetlin weights**: reuses the ambient half-sum
   $\rho_n = (n - 1) / 2$ from `PaperLib.RepresentationTheory.Lie.Lorentz.RootSpace`, defines the
   subgroup half-sum $\rho^\flat_n = (n - 2) / 2 = \rho_n - 1 / 2$, the admissibility
   predicate `IsMWeightAdmissible` for highest weights of $M = \mathrm{SO}(n - 1)$, the Weyl
   chirality involution `flipFirstMWeight`, the Gelfand–Tsetlin interlacing predicate
   `IsKWeightInInduced` for $K$-types occurring in induced representations from $M A N$, and
   spherical $K$-weights `sphericalKWeight`.
2. **Zonal spherical polynomials on $S^{n - 1}$**: defines `zonalSphericalPoly n m : ℝ[X]` by
   normalizing `Polynomial.ultrasphericalPoly ℝ ((n - 2) / 2) m` to take the value `1` at `1`,
   establishes its parity, degree, ultraspherical ODE, weighted $L^2([-1, 1], (1 - x^2)^{(n-3)/2})$
   orthogonality and squared norm, the Gauss hypergeometric representation
   `₂F₁(-m, m + n - 2; (n - 1) / 2; (1 - x) / 2)`, the Johnson–Wallach quadratic hypergeometric
   identity `cos^m ξ · ₂F₁(-m / 2, -(m - 1) / 2; (n - 1) / 2; -tan^2 ξ)`, and exact equatorial
   evaluation at `0` (vanishing for odd `m`, explicit Pochhammer ratio for even `m = 2k`).
3. **Zhang's $K^\flat = \mathrm{SO}(n - 1)$ branching isomorphism**: defines equatorial restriction
   `equatorialRes` and the spherical branching embedding `zhangBranchingEmbed`, proving equatorial
   vanishing for odd `m - l` and constructing the `LinearEquiv` `zhangBranchingResEquiv` onto the
   $K^\flat$-type for even `m - l`.

## Main definitions

* `PaperLib.Representation.lorentzSubgroupHalfSumRoots`.
* `PaperLib.Representation.IsMWeightAdmissible`, `PaperLib.Representation.flipFirstMWeight`,
  `PaperLib.Representation.IsKWeightInInduced`, `PaperLib.Representation.sphericalKWeight`.
* `PaperLib.Representation.zonalSphericalPoly`.
* `PaperLib.Representation.equatorialRes`, `PaperLib.Representation.zhangBranchingEmbed`,
  `PaperLib.Representation.zhangBranchingEmbedEquiv`,
  `PaperLib.Representation.zhangBranchingResEquiv`.

## Main results

* `PaperLib.Representation.lorentzSubgroupHalfSumRoots_eq_sub_half`.
* `PaperLib.Representation.isKWeightInInduced_zero_iff_exists_sphericalKWeight`.
* `PaperLib.Representation.zonalSphericalPoly_eval_one`,
  `PaperLib.Representation.zonalSphericalPoly_eval_neg`,
  `PaperLib.Representation.zonalSphericalPoly_ode`,
  `PaperLib.Representation.zonalSphericalPoly_eval_eq_ordinaryHypergeometric`,
  `PaperLib.Representation.zonalSphericalPoly_eq_johnsonWallachSum`,
  `PaperLib.Representation.zonalSphericalPoly_eval_cos_eq_ordinaryHypergeometric`,
  `PaperLib.Representation.zonalSphericalPoly_eval_zero_of_odd`,
  `PaperLib.Representation.zonalSphericalPoly_eval_zero_two_mul`,
  `PaperLib.Representation.integral_zonalSphericalPoly_mul_eq_zero`,
  `PaperLib.Representation.integral_zonalSphericalPoly_sq`.
* `PaperLib.Representation.equatorialRes_zhangBranchingEmbed_of_odd`.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1972, `doi:10.1515/9781400883899`.
* K. D. Johnson and N. R. Wallach, *Composition Series and Intertwining Operators for the Spherical
  Principal Series. I*, Trans. Amer. Math. Soc. 229 (1977), 137–173,
  `doi:10.1090/s0002-9947-1977-0447483-0`.
* S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs, vol. 83,
  Amer. Math. Soc., 2000, `doi:10.1090/surv/083`.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, 2002, ISBN: 9780817642594.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace PaperLib.Representation

open PaperLib.LieAlgebra (lorentzHalfSumRoots lorentzHalfSumRoots_def)

/-! ### Half-sums of positive roots -/

section RootHalfSums

/-- The half-sum of positive restricted roots $\rho^\flat_n = \rho_{n - 1} = (n - 2) / 2$ of the
subgroup $H = \mathrm{SO}(n - 1, 1) \subset \mathrm{SO}(n, 1)$. -/
@[expose] def lorentzSubgroupHalfSumRoots (n : ℕ) : ℝ := ((n : ℝ) - 2) / 2

/-- Definitional unfolding of `PaperLib.Representation.lorentzSubgroupHalfSumRoots`. -/
theorem lorentzSubgroupHalfSumRoots_def (n : ℕ) :
    lorentzSubgroupHalfSumRoots n = ((n : ℝ) - 2) / 2 := rfl

@[grind =]
theorem lorentzHalfSumRoots_two : lorentzHalfSumRoots 2 = 1 / 2 := by
  rw [lorentzHalfSumRoots_def]; norm_num

@[grind =]
theorem lorentzSubgroupHalfSumRoots_two : lorentzSubgroupHalfSumRoots 2 = 0 := by
  rw [lorentzSubgroupHalfSumRoots_def]; norm_num

/-- The subgroup root half-sum satisfies $\rho^\flat_n = \rho_n - 1 / 2$. -/
@[simp, grind =]
theorem lorentzSubgroupHalfSumRoots_eq_sub_half (n : ℕ) :
    lorentzSubgroupHalfSumRoots n = lorentzHalfSumRoots n - 1 / 2 := by
  rw [lorentzSubgroupHalfSumRoots_def, lorentzHalfSumRoots_def]; ring

/-- For $n \ge 1$, $\rho^\flat_n = \rho_{n - 1}$. -/
theorem lorentzSubgroupHalfSumRoots_eq_pred {n : ℕ} (hn : 1 ≤ n) :
    lorentzSubgroupHalfSumRoots n = lorentzHalfSumRoots (n - 1) := by
  rw [lorentzSubgroupHalfSumRoots_def, lorentzHalfSumRoots_def, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- For $n \ge 2$, $\rho_n > 0$. -/
theorem lorentzHalfSumRoots_pos {n : ℕ} (hn : 2 ≤ n) : 0 < lorentzHalfSumRoots n := by
  rw [lorentzHalfSumRoots_def]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

/-- For $n \ge 1$, $\rho_n \ge 0$. -/
theorem lorentzHalfSumRoots_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ lorentzHalfSumRoots n := by
  rw [lorentzHalfSumRoots_def]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  linarith

/-- For $n \ge 2$, $\rho^\flat_n \ge 0$. -/
theorem lorentzSubgroupHalfSumRoots_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ lorentzSubgroupHalfSumRoots n := by
  rw [lorentzSubgroupHalfSumRoots_def]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

/-- For $n \ge 3$, $\rho^\flat_n \ge 1 / 2$. -/
theorem half_le_lorentzSubgroupHalfSumRoots {n : ℕ} (hn : 3 ≤ n) :
    (1 / 2 : ℝ) ≤ lorentzSubgroupHalfSumRoots n := by
  rw [lorentzSubgroupHalfSumRoots_def]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

/-- For every $n \in \mathbb{N}$, $\rho^\flat_n < \rho_n$. -/
theorem lorentzSubgroupHalfSumRoots_lt_lorentzHalfSumRoots (n : ℕ) :
    lorentzSubgroupHalfSumRoots n < lorentzHalfSumRoots n := by
  rw [lorentzSubgroupHalfSumRoots_eq_sub_half]; linarith

end RootHalfSums

/-! ### Admissible $M$-weights and Gelfand–Tsetlin interlacing -/

section WeightsAndInterlacing

/-- Admissibility of a highest weight $\mu = (\mu_0, \dots, \mu_{r - 1})$ of
$M = \mathrm{SO}(n - 1)$ (rank $r = \lfloor (n - 1) / 2 \rfloor$):
* for even $n = 2k$ ($M = \mathrm{SO}(2k - 1)$): $0 \le \mu_0 \le \dots \le \mu_{k - 2}$;
* for odd $n = 2k + 1$ ($M = \mathrm{SO}(2k)$): $|\mu_0| \le \mu_1 \le \dots \le \mu_{k - 1}$. -/
@[expose] def IsMWeightAdmissible (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) : Prop :=
  (∀ i j : Fin ((n - 1) / 2), i ≤ j → μ i ≤ μ j) ∧
    (Even n → ∀ i : Fin ((n - 1) / 2), 0 ≤ μ i) ∧
    (Odd n → ∀ i : Fin ((n - 1) / 2), ∀ hi : 0 < i.1, |μ ⟨0, lt_trans hi i.2⟩| ≤ μ i)

@[grind =]
theorem isMWeightAdmissible_iff (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) :
    IsMWeightAdmissible n μ ↔
      (∀ i j : Fin ((n - 1) / 2), i ≤ j → μ i ≤ μ j) ∧
      (Even n → ∀ i : Fin ((n - 1) / 2), 0 ≤ μ i) ∧
      (Odd n → ∀ i : Fin ((n - 1) / 2), ∀ hi : 0 < i.1, |μ ⟨0, lt_trans hi i.2⟩| ≤ μ i) :=
  Iff.rfl

/-- The trivial $M$-weight $\mu = 0$ is admissible for every $n \in \mathbb{N}$. -/
theorem isMWeightAdmissible_zero (n : ℕ) : IsMWeightAdmissible n 0 :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩

/-- The Weyl chirality involution on highest weights of $M = \mathrm{SO}(n - 1)$: leaves $\mu$ fixed
when $n$ is even and negates the first coordinate $\mu_0$ when $n$ is odd. -/
@[expose] def flipFirstMWeight (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) : Fin ((n - 1) / 2) → ℤ :=
  fun i ↦ if Odd n ∧ i.1 = 0 then -μ i else μ i

@[grind =]
theorem flipFirstMWeight_apply (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (i : Fin ((n - 1) / 2)) :
    flipFirstMWeight n μ i = if Odd n ∧ i.1 = 0 then -μ i else μ i := rfl

/-- `flipFirstMWeight` is an involution. -/
@[simp, grind =]
theorem flipFirstMWeight_flipFirstMWeight (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) :
    flipFirstMWeight n (flipFirstMWeight n μ) = μ := by
  ext i; by_cases h : Odd n ∧ i.1 = 0 <;> simp [flipFirstMWeight_apply, h]

/-- The Weyl chirality involution preserves admissibility of $M$-weights. -/
theorem isMWeightAdmissible_flipFirstMWeight_iff (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) :
    IsMWeightAdmissible n (flipFirstMWeight n μ) ↔ IsMWeightAdmissible n μ := by
  suffices h : ∀ ν : Fin ((n - 1) / 2) → ℤ,
      IsMWeightAdmissible n ν → IsMWeightAdmissible n (flipFirstMWeight n ν) from
    ⟨fun hflip ↦ flipFirstMWeight_flipFirstMWeight n μ ▸ h _ hflip, h μ⟩
  intro ν ⟨hmono, heven, hodd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    by_cases hn : Odd n
    · by_cases hi : i.1 = 0
      · by_cases hj : j.1 = 0
        · simp [flipFirstMWeight_apply, hn, hj, show i = j from Fin.ext (by omega)]
        · have hpos : 0 < j.1 := Nat.pos_of_ne_zero hj
          have h0 : i = ⟨0, lt_trans hpos j.2⟩ := Fin.ext hi
          have habs := hodd hn j hpos
          simp only [flipFirstMWeight_apply, hn, hj, and_self, ↓reduceIte, and_false, h0]
          exact (neg_le_abs _).trans habs
      · have hj : j.1 ≠ 0 := by have : i.1 ≤ j.1 := hij; omega
        simp only [flipFirstMWeight_apply, hn, hi, hj, and_false, ↓reduceIte]
        exact hmono i j hij
    · simp only [flipFirstMWeight_apply, hn, false_and, ↓reduceIte]
      exact hmono i j hij
  · intro he i
    have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    simp only [flipFirstMWeight_apply, hnot, false_and, ↓reduceIte]
    exact heven he i
  · intro ho i hi
    have hi0 : i.1 ≠ 0 := Nat.ne_of_gt hi
    simp only [flipFirstMWeight_apply, ho, hi0, and_self, ↓reduceIte, and_false, abs_neg]
    exact hodd ho i hi

/-- Gelfand–Tsetlin interlacing condition for an irreducible $K = \mathrm{SO}(n)$ highest weight
$\lambda$ to appear in the induced representation $\mathcal{H}_{\mu, \nu}$ from
$M = \mathrm{SO}(n - 1)$:
* for even $n = 2k$: $|\lambda_0| \le \mu_0 \le \dots \le \mu_{k - 2} \le \lambda_{k - 1}$;
* for odd $n = 2k + 1$: $|\mu_0| \le \lambda_0 \le \dots \le \mu_{k - 1} \le \lambda_{k - 1}$. -/
@[expose] def IsKWeightInInduced (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ)
    (lam : Fin (n / 2) → ℤ) : Prop :=
  (∀ he : Even n,
    (∀ i : Fin ((n - 1) / 2),
      (if i.1 = 0 then |lam ⟨0, by obtain ⟨k, rfl⟩ := he; have := i.2; omega⟩|
        else lam ⟨i.1, by obtain ⟨k, rfl⟩ := he; have := i.2; omega⟩) ≤ μ i) ∧
    (∀ i : Fin ((n - 1) / 2),
      μ i ≤ lam ⟨i.1 + 1, by obtain ⟨k, rfl⟩ := he; have := i.2; omega⟩)) ∧
  (Odd n →
    (∀ i : Fin ((n - 1) / 2),
      (if i.1 = 0 then |μ i| else μ i) ≤ lam ⟨i.1, by have := i.2; omega⟩) ∧
    (∀ i : Fin (n / 2), ∀ hi : i.1 + 1 < (n - 1) / 2, lam i ≤ μ ⟨i.1 + 1, hi⟩))

@[grind =]
theorem isKWeightInInduced_iff (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (lam : Fin (n / 2) → ℤ) :
    IsKWeightInInduced n μ lam ↔
      (∀ he : Even n,
        (∀ i : Fin ((n - 1) / 2),
          (if i.1 = 0 then |lam ⟨0, by obtain ⟨k, rfl⟩ := he; have := i.2; omega⟩|
            else lam ⟨i.1, by obtain ⟨k, rfl⟩ := he; have := i.2; omega⟩) ≤ μ i) ∧
        (∀ i : Fin ((n - 1) / 2),
          μ i ≤ lam ⟨i.1 + 1, by obtain ⟨k, rfl⟩ := he; have := i.2; omega⟩)) ∧
      (Odd n →
        (∀ i : Fin ((n - 1) / 2),
          (if i.1 = 0 then |μ i| else μ i) ≤ lam ⟨i.1, by have := i.2; omega⟩) ∧
        (∀ i : Fin (n / 2), ∀ hi : i.1 + 1 < (n - 1) / 2, lam i ≤ μ ⟨i.1 + 1, hi⟩)) :=
  Iff.rfl

/-- The spherical $K = \mathrm{SO}(n)$ highest weight $(0, \dots, 0, m)$ placing $m \in \mathbb{Z}$
in the top coordinate `n / 2 - 1`. -/
@[expose] def sphericalKWeight (n : ℕ) (m : ℤ) : Fin (n / 2) → ℤ :=
  fun i ↦ if i.1 + 1 = n / 2 then m else 0

@[grind =]
theorem sphericalKWeight_apply (n : ℕ) (m : ℤ) (i : Fin (n / 2)) :
    sphericalKWeight n m i = if i.1 + 1 = n / 2 then m else 0 := rfl

/-- Characterization of spherical $K$-types ($\mu = 0$) for $n \ge 2$: a highest weight $\lambda$ of
$K = \mathrm{SO}(n)$ occurs in the spherical induced representation $\mathcal{H}_{0, \nu}$ if and
only if there exists a unique $m \in \mathbb{Z}$ with $m \ge 0$ when $n \ge 3$ (and arbitrary
$m \in \mathbb{Z}$ when $n = 2$) such that $\lambda = (0, \dots, 0, m)$. -/
theorem isKWeightInInduced_zero_iff_exists_sphericalKWeight {n : ℕ} (hn : 2 ≤ n)
    (lam : Fin (n / 2) → ℤ) :
    IsKWeightInInduced n 0 lam ↔
      ∃! m : ℤ, (3 ≤ n → 0 ≤ m) ∧ lam = sphericalKWeight n m := by
  constructor
  · intro ⟨he, ho⟩
    refine ⟨lam ⟨n / 2 - 1, by omega⟩, ⟨?_, ?_⟩, ?_⟩
    · intro hn3
      rcases Nat.even_or_odd n with hev | hod
      · have h2 := (he hev).2 ⟨(n - 1) / 2 - 1, by obtain ⟨k, rfl⟩ := hev; omega⟩
        have hidx : (⟨(n - 1) / 2 - 1 + 1, by obtain ⟨k, rfl⟩ := hev; omega⟩ : Fin (n / 2)) =
            ⟨n / 2 - 1, by omega⟩ := by
          ext; obtain ⟨k, rfl⟩ := hev; dsimp only; omega
        simpa [hidx] using h2
      · have h1 := (ho hod).1 ⟨(n - 1) / 2 - 1, by obtain ⟨k, rfl⟩ := hod; omega⟩
        have hidx : (⟨(n - 1) / 2 - 1, by obtain ⟨k, rfl⟩ := hod; omega⟩ : Fin (n / 2)) =
            ⟨n / 2 - 1, by omega⟩ := by
          ext; obtain ⟨k, rfl⟩ := hod; dsimp only; omega
        have h0 : (if (n - 1) / 2 - 1 = 0 then |(0 : ℤ)| else (0 : ℤ)) = 0 := by simp
        simpa [h0, hidx] using h1
    · ext i
      rw [sphericalKWeight_apply]
      by_cases htop : i.1 + 1 = n / 2
      · simp only [htop, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · simp only [htop, ↓reduceIte]
        rcases Nat.even_or_odd n with hev | hod
        · obtain ⟨k, hk⟩ := hev
          have hi : i.1 < (n - 1) / 2 := by have := i.2; omega
          have hle := (he ⟨k, hk⟩).1 ⟨i.1, hi⟩
          by_cases hi0 : i.1 = 0
          · simp only [hi0, ↓reduceIte, Pi.zero_apply, abs_nonpos_iff] at hle
            have : i = ⟨0, by have := i.2; omega⟩ := Fin.ext hi0
            simpa [this] using hle
          · simp only [hi0, ↓reduceIte, Pi.zero_apply] at hle
            have hge := (he ⟨k, hk⟩).2 ⟨i.1 - 1, by omega⟩
            have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n / 2)) = i :=
              Fin.ext (by dsimp only; omega)
            simp only [Pi.zero_apply, hidx] at hge
            exact le_antisymm hle hge
        · obtain ⟨k, hk⟩ := hod
          have hi1 : i.1 + 1 < (n - 1) / 2 := by have := i.2; omega
          have hle := (ho ⟨k, hk⟩).2 i hi1
          have hge := (ho ⟨k, hk⟩).1 ⟨i.1, by have := i.2; omega⟩
          have h0 : (if i.1 = 0 then |(0 : ℤ)| else (0 : ℤ)) = 0 := by simp
          simp only [Pi.zero_apply, h0] at hle hge
          exact le_antisymm hle hge
    · rintro m' ⟨_, hm'⟩
      have hval := congrFun hm' ⟨n / 2 - 1, by omega⟩
      have htop : n / 2 - 1 + 1 = n / 2 := by omega
      simp only [sphericalKWeight_apply, htop, ↓reduceIte] at hval
      exact hval.symm
  · rintro ⟨m, ⟨hm, rfl⟩, _⟩
    refine ⟨fun hev ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun hod ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩⟩
    · obtain ⟨k, hk⟩ := hev
      have hi2 := i.2
      have hne0 : (0 : ℕ) + 1 ≠ n / 2 := by omega
      have hnei : i.1 + 1 ≠ n / 2 := by omega
      split_ifs <;> simp [sphericalKWeight_apply, hne0, hnei]
    · obtain ⟨k, hk⟩ := hev
      have hi2 := i.2
      rw [Pi.zero_apply, sphericalKWeight_apply]
      split_ifs with htop
      · exact hm (by omega)
      · exact le_rfl
    · obtain ⟨k, hk⟩ := hod
      have h0 : (if i.1 = 0 then |(0 : ℤ)| else (0 : ℤ)) = 0 := by simp
      rw [Pi.zero_apply, h0, sphericalKWeight_apply]
      split_ifs with htop
      · exact hm (by omega)
      · exact le_rfl
    · obtain ⟨k, hk⟩ := hod
      have hne : i.1 + 1 ≠ n / 2 := by omega
      simp [sphericalKWeight_apply, hne]

-- Positive and negative witnesses for `IsMWeightAdmissible` at n = 4 (M = SO(3))
-- and n = 5 (M = SO(4)).
example :
    IsMWeightAdmissible 4 (fun _ ↦ (2 : ℤ)) ∧
      ¬ IsMWeightAdmissible 4 (fun _ ↦ (-1 : ℤ)) ∧
      IsMWeightAdmissible 5 (fun i ↦ if i.1 = 0 then (-2 : ℤ) else 3) ∧
      ¬ IsMWeightAdmissible 5 (fun i ↦ if i.1 = 0 then (-3 : ℤ) else 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ by norm_num, fun h ↦ absurd h (by decide)⟩
  · intro h
    have h0 := h.2.1 (by decide) ⟨0, by decide⟩
    norm_num at h0
  · refine ⟨fun i j hij ↦ ?_, fun h ↦ absurd h (by decide), fun _ i hi ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i
      · simp at hi
      · simp
  · intro h
    have h1 := h.2.2 (by decide) ⟨1, by decide⟩ (by decide)
    simp at h1

-- Positive and negative witnesses for `IsKWeightInInduced` at n = 3 (M = SO(2), K = SO(3)).
example :
    IsKWeightInInduced 3 (fun _ ↦ (-2 : ℤ)) (fun _ ↦ (3 : ℤ)) ∧
      ¬ IsKWeightInInduced 3 (fun _ ↦ (-2 : ℤ)) (fun _ ↦ (1 : ℤ)) := by
  refine ⟨⟨fun h ↦ absurd h (by decide), fun _ ↦ ⟨fun i ↦ by fin_cases i; simp,
    fun i hi ↦ by omega⟩⟩, fun h ↦ ?_⟩
  have h0 := (h.2 (by decide)).1 ⟨0, by decide⟩
  simp at h0

end WeightsAndInterlacing

/-! ### Zonal spherical polynomials on $S^{n - 1}$ -/

section ZonalSphericalPolynomials

/-- The zonal spherical polynomial $\phi^n_m(X) \in \mathbb{R}[X]$ on $S^{n - 1}$, defined by
normalizing the ultraspherical polynomial `Polynomial.ultrasphericalPoly ℝ ((n - 2) / 2) m` so that
$\phi^n_m(1) = 1$. -/
@[expose] def zonalSphericalPoly (n m : ℕ) : ℝ[X] :=
  C ((ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).eval 1)⁻¹ *
    ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m

/-- Definitional unfolding of `PaperLib.Representation.zonalSphericalPoly`. -/
theorem zonalSphericalPoly_def (n m : ℕ) :
    zonalSphericalPoly n m =
      C ((ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).eval 1)⁻¹ *
        ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m := rfl

private lemma sub_two_div_two_gt_neg_half {n : ℕ} (hn : 2 ≤ n) :
    -1 / 2 < ((n : ℝ) - 2) / 2 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

private lemma eval_one_ultraspherical_lorentz_pos {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    0 < (ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).eval 1 :=
  eval_one_ultrasphericalPoly_pos (sub_two_div_two_gt_neg_half hn) m

@[simp, grind =]
theorem zonalSphericalPoly_zero (n : ℕ) : zonalSphericalPoly n 0 = 1 := by
  rw [zonalSphericalPoly_def, ultrasphericalPoly_zero, eval_one, inv_one, map_one, one_mul]

/-- Normalization at the north pole: $\phi^n_m(1) = 1$ for $n \ge 2$. -/
@[simp, grind =]
theorem zonalSphericalPoly_eval_one {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (zonalSphericalPoly n m).eval 1 = 1 := by
  rw [zonalSphericalPoly_def, eval_mul, eval_C,
    inv_mul_cancel₀ (eval_one_ultraspherical_lorentz_pos hn m).ne']

/-- Parity symmetry $\phi^n_m(-x) = (-1)^m \phi^n_m(x)$. -/
theorem zonalSphericalPoly_eval_neg (n m : ℕ) (x : ℝ) :
    (zonalSphericalPoly n m).eval (-x) = (-1 : ℝ) ^ m * (zonalSphericalPoly n m).eval x := by
  rw [zonalSphericalPoly_def, eval_mul, eval_C, ultrasphericalPoly_eval_neg, eval_mul, eval_C]
  ring

/-- Odd-degree zonal spherical polynomials vanish on the equator $x = 0$. -/
theorem zonalSphericalPoly_eval_zero_of_odd (n : ℕ) {m : ℕ} (hm : Odd m) :
    (zonalSphericalPoly n m).eval 0 = 0 := by
  rw [zonalSphericalPoly_def, eval_mul, eval_zero_ultrasphericalPoly_of_odd ℝ _ hm, mul_zero]

/-- Exact degree `natDegree (zonalSphericalPoly n m) = m` for $n \ge 2$. -/
theorem natDegree_zonalSphericalPoly {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (zonalSphericalPoly n m).natDegree = m := by
  rw [zonalSphericalPoly_def, natDegree_C_mul
    (inv_ne_zero (eval_one_ultraspherical_lorentz_pos hn m).ne'),
    natDegree_ultrasphericalPoly (sub_two_div_two_gt_neg_half hn) m]

/-- Second-order ultraspherical ODE satisfied by $\phi^n_m$:
$(1 - X^2) (\phi^n_m)'' - (n - 1) X (\phi^n_m)' + m(m + n - 2) \phi^n_m = 0$. -/
theorem zonalSphericalPoly_ode (n m : ℕ) :
    (1 - X ^ 2) * (zonalSphericalPoly n m).derivative.derivative -
      C ((n : ℝ) - 1) * X * (zonalSphericalPoly n m).derivative +
      C ((m : ℝ) * ((m : ℝ) + (n : ℝ) - 2)) * zonalSphericalPoly n m = 0 := by
  rw [zonalSphericalPoly_def, derivative_C_mul, derivative_C_mul]
  have hode := ultrasphericalPoly_ode ℝ (((n : ℝ) - 2) / 2) m
  have h1 : 2 * (((n : ℝ) - 2) / 2) + 1 = (n : ℝ) - 1 := by ring
  have h2 : (m : ℝ) + 2 * (((n : ℝ) - 2) / 2) = (m : ℝ) + (n : ℝ) - 2 := by ring
  rw [h1, h2] at hode
  linear_combination C ((ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).eval 1)⁻¹ * hode

/-- Gauss hypergeometric representation of the zonal spherical polynomial for $n \ge 2$:
$\phi^n_m(x) = {}_2F_1(-m, m + n - 2; (n - 1) / 2; (1 - x) / 2)$. -/
theorem zonalSphericalPoly_eval_eq_ordinaryHypergeometric {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (x : ℝ) :
    (zonalSphericalPoly n m).eval x =
      ordinaryHypergeometric (-(m : ℝ)) ((m : ℝ) + (n : ℝ) - 2) (((n : ℝ) - 1) / 2)
        ((1 - x) / 2) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpos := eval_one_ultraspherical_lorentz_pos hn m
  have hev1 : (ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).eval 1 =
      Ring.choose (((((n : ℝ) - 2) / 2) - 2⁻¹) + m) m :=
    eval_one_ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m
  have hhyp := jacobiPoly_eval_eq_ordinaryHypergeometric (K := ℝ)
    ((((n : ℝ) - 2) / 2) - 2⁻¹) ((((n : ℝ) - 2) / 2) - 2⁻¹) m
    (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) x
  rw [zonalSphericalPoly_def, eval_mul, eval_C, hev1, ultrasphericalPoly_def, hhyp,
    inv_mul_cancel_left₀ (by rw [← hev1]; exact hpos.ne'),
    show (m : ℝ) + (((n : ℝ) - 2) / 2 - 2⁻¹) + (((n : ℝ) - 2) / 2 - 2⁻¹) + 1 =
      (m : ℝ) + (n : ℝ) - 2 by ring,
    show (((n : ℝ) - 2) / 2 - 2⁻¹) + 1 = ((n : ℝ) - 1) / 2 by ring]

private def jwCoeff (n m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(m : ℝ) / 2) *
    (ascPochhammer ℝ k).eval (-((m : ℝ) - 1) / 2) /
      ((ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) * (k ! : ℝ))

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma jwCoeff_step {n : ℕ} (hn : 2 ≤ n) (m k : ℕ) :
    jwCoeff n m (k + 1) * (2 * ((k : ℝ) + 1) * ((n : ℝ) - 1 + 2 * (k : ℝ))) =
      -jwCoeff n m k * (((m : ℝ) - 2 * (k : ℝ)) * ((m : ℝ) - 2 * (k : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hc_pos : 0 < (ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) :=
    ascPochhammer_eval_pos_of_pos (by linarith) k
  have hden2 : (n : ℝ) - 1 + 2 * (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv : ((n : ℝ) - 1) / 2 + (k : ℝ) = ((n : ℝ) - 1 + 2 * (k : ℝ)) / 2 := by ring
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  simp only [jwCoeff, pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, hdiv]
  field_simp [hc_pos.ne', hden2, hk_ne, hk1_ne]
  ring

private lemma jw_ode_term (n m k : ℕ) (hk : 2 * k ≤ m) :
    let g : ℕ → ℝ[X] := fun j ↦ X ^ (m - 2 * j) * (1 - X ^ 2) ^ j
    (1 - X ^ 2) * (g k).derivative.derivative - C ((n : ℝ) - 1) * X * (g k).derivative +
        C ((m : ℝ) * ((m : ℝ) + (n : ℝ) - 2)) * g k =
      C (((m : ℝ) - 2 * (k : ℝ)) * ((m : ℝ) - 2 * (k : ℝ) - 1)) *
        ((if 2 * k + 2 ≤ m then g (k + 1) else 0) + g k) +
      C (2 * (k : ℝ) * (2 * (k : ℝ) + (n : ℝ) - 3)) *
        ((if 0 < k then g (k - 1) else 0) + g k) := by
  intro g
  set a : ℕ := m - 2 * k with ha_def
  set Q : ℝ[X] := 1 - X ^ 2 with hQ_def
  have hQ' : Q.derivative = -C 2 * X := by
    simp only [hQ_def, derivative_sub, derivative_one, derivative_X_pow, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one, zero_sub, map_ofNat]
    ring
  have hQpow1 (j : ℕ) : (Q ^ j).derivative = -C (2 * (j : ℝ)) * X * Q ^ (j - 1) := by
    rw [derivative_pow, hQ', map_mul, map_ofNat]; ring
  have hXp1 (r : ℕ) : (X ^ r : ℝ[X]).derivative = C (r : ℝ) * X ^ (r - 1) := derivative_X_pow r
  have hg1 : (g k).derivative =
      C (a : ℝ) * X ^ (a - 1) * Q ^ k - C (2 * (k : ℝ)) * X ^ (a + 1) * Q ^ (k - 1) := by
    change (X ^ a * Q ^ k).derivative = _
    rw [derivative_mul, hXp1, hQpow1, pow_succ]; ring
  have hg2 : (g k).derivative.derivative =
      C ((a : ℝ) * ((a : ℝ) - 1)) * X ^ (a - 2) * Q ^ k -
      C (2 * (k : ℝ) * (2 * (a : ℝ) + 1)) * X ^ a * Q ^ (k - 1) +
      C (4 * (k : ℝ) * ((k : ℝ) - 1)) * X ^ (a + 2) * Q ^ (k - 2) := by
    rw [hg1, derivative_sub, mul_assoc (C (a : ℝ)), mul_assoc (C (2 * (k : ℝ))),
      derivative_C_mul, derivative_C_mul, derivative_mul, derivative_mul,
      hXp1, hXp1, hQpow1, hQpow1]
    have hXa1 : C (a : ℝ) * (C ((a - 1 : ℕ) : ℝ) * X ^ (a - 1 - 1)) =
        C ((a : ℝ) * ((a : ℝ) - 1)) * X ^ (a - 2) := by
      rcases a with _ | a'
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
          ← mul_assoc, ← map_mul]
        congr 2
    have hXa2 : C (a : ℝ) * (X ^ (a - 1) * (-C (2 * (k : ℝ)) * X * Q ^ (k - 1))) =
        -C (2 * (k : ℝ) * (a : ℝ)) * X ^ a * Q ^ (k - 1) := by
      rcases a with _ | a'
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ, map_mul]; ring
    have hQk2 : C (2 * (k : ℝ)) *
          (X ^ (a + 1) * (-C (2 * ((k - 1 : ℕ) : ℝ)) * X * Q ^ (k - 1 - 1))) =
        -C (4 * (k : ℝ) * ((k : ℝ) - 1)) * X ^ (a + 2) * Q ^ (k - 2) := by
      rcases k with _ | k'
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
          show a + 2 = a + 1 + 1 by omega, show k' + 1 - 2 = k' - 1 by omega,
          pow_succ, map_mul, map_ofNat]
        ring
    rw [mul_add (C (a : ℝ)), mul_add (C (2 * (k : ℝ))), ← mul_assoc (C (a : ℝ)),
      hXa1, hXa2, hQk2]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_sub,
      map_ofNat, map_one]
    ring
  have hQ_g2_1 : Q * (C ((a : ℝ) * ((a : ℝ) - 1)) * X ^ (a - 2) * Q ^ k) =
      C ((a : ℝ) * ((a : ℝ) - 1)) * (if 2 * k + 2 ≤ m then g (k + 1) else 0) := by
    by_cases h2 : 2 * k + 2 ≤ m
    · simp only [h2, ↓reduceIte, g, ha_def, hQ_def, show m - 2 * (k + 1) = m - 2 * k - 2 by omega,
        pow_succ]
      ring
    · have ha_lt : a = 0 ∨ a = 1 := by omega
      simp only [h2, ↓reduceIte, mul_zero]
      rcases ha_lt with h0 | h1
      · simp [h0]
      · simp [h1]
  have hQ_g2_2 : Q * (C (2 * (k : ℝ) * (2 * (a : ℝ) + 1)) * X ^ a * Q ^ (k - 1)) =
      C (2 * (k : ℝ) * (2 * (a : ℝ) + 1)) * g k := by
    rcases k with _ | k'
    · simp
    · change Q * (C (2 * ((k' + 1 : ℕ) : ℝ) * (2 * (a : ℝ) + 1)) * X ^ a * Q ^ k') =
        C (2 * ((k' + 1 : ℕ) : ℝ) * (2 * (a : ℝ) + 1)) * (X ^ a * Q ^ (k' + 1))
      rw [pow_succ]; ring
  have hQ_g2_3 : Q * (C (4 * (k : ℝ) * ((k : ℝ) - 1)) * X ^ (a + 2) * Q ^ (k - 2)) =
      C (4 * (k : ℝ) * ((k : ℝ) - 1)) * (if 0 < k then g (k - 1) else 0) := by
    rcases k with _ | _ | k''
    · simp
    · simp
    · have hpowX : (X : ℝ[X]) ^ (a + 2) = X ^ (m - 2 * (k'' + 1)) := by congr 1; omega
      have hpowQ : Q * Q ^ k'' = Q ^ (k'' + 1) := by rw [pow_succ]; ring
      simp only [Nat.succ_pos, ↓reduceIte, g, show k'' + 1 + 1 - 1 = k'' + 1 by omega,
        show k'' + 1 + 1 - 2 = k'' by omega]
      rw [← hQ_def, hpowX]
      linear_combination C (4 * ((k'' + 2 : ℕ) : ℝ) * (((k'' + 2 : ℕ) : ℝ) - 1)) *
        X ^ (m - 2 * (k'' + 1)) * hpowQ
  have hX_g1_1 : X * (C (a : ℝ) * X ^ (a - 1) * Q ^ k) = C (a : ℝ) * g k := by
    rcases ha_eq : a with _ | a'
    · simp
    · have hm_eq : m - 2 * k = a' + 1 := by omega
      change X * (C ((a' + 1 : ℕ) : ℝ) * X ^ a' * Q ^ k) =
        C ((a' + 1 : ℕ) : ℝ) * (X ^ (m - 2 * k) * Q ^ k)
      rw [hm_eq, pow_succ]; ring
  have hX_g1_2 : X * (C (2 * (k : ℝ)) * X ^ (a + 1) * Q ^ (k - 1)) =
      C (2 * (k : ℝ)) * (if 0 < k then g (k - 1) else 0) := by
    rcases k with _ | k'
    · simp
    · have hm_eq : m - 2 * k' = a + 2 := by omega
      simp only [Nat.succ_pos, ↓reduceIte, g, Nat.add_sub_cancel]
      rw [← hQ_def, hm_eq, show a + 2 = a + 1 + 1 by omega, pow_succ]; ring
  have ha_real : (a : ℝ) = (m : ℝ) - 2 * (k : ℝ) := by
    rw [ha_def, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
  change Q * (g k).derivative.derivative - C ((n : ℝ) - 1) * X * (g k).derivative +
    C ((m : ℝ) * ((m : ℝ) + (n : ℝ) - 2)) * g k = _
  rw [hg2, mul_add, mul_sub, hQ_g2_1, hQ_g2_2, hQ_g2_3, hg1, mul_assoc (C ((n : ℝ) - 1)),
    mul_sub X, hX_g1_1, hX_g1_2, ← ha_real]
  have hm_real : (m : ℝ) = (a : ℝ) + 2 * (k : ℝ) := by linarith
  rw [hm_real]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one]
  ring

/-- The Johnson–Wallach finite polynomial expansion of the zonal spherical polynomial $\phi^n_m$:
$$\phi^n_m(X) = \sum_{k = 0}^{\lfloor m / 2 \rfloor}
  \frac{(-1)^k (-m / 2)_k (-(m - 1) / 2)_k}{((n - 1) / 2)_k \, k!} \, X^{m - 2k} (1 - X^2)^k.$$ -/
theorem zonalSphericalPoly_eq_johnsonWallachSum {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    zonalSphericalPoly n m = ∑ k ∈ range (m / 2 + 1),
      C ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(m : ℝ) / 2) *
          (ascPochhammer ℝ k).eval (-((m : ℝ) - 1) / 2) /
          ((ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) * (k ! : ℝ))) *
        X ^ (m - 2 * k) * (1 - X ^ 2) ^ k := by
  set P : ℝ[X] := ∑ k ∈ range (m / 2 + 1),
    C (jwCoeff n m k) * (X ^ (m - 2 * k) * (1 - X ^ 2) ^ k)
  have hP_eq : P = ∑ k ∈ range (m / 2 + 1),
      C ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(m : ℝ) / 2) *
          (ascPochhammer ℝ k).eval (-((m : ℝ) - 1) / 2) /
          ((ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) * (k ! : ℝ))) *
        X ^ (m - 2 * k) * (1 - X ^ 2) ^ k :=
    sum_congr rfl fun k _ ↦ by simp only [jwCoeff]; ring
  rw [← hP_eq]
  have hdeg : P.natDegree ≤ m := by
    refine natDegree_le_of_degree_le ((degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_))
    have hkm : 2 * k ≤ m := by have := Nat.lt_succ_iff.mp (mem_range.mp hk); omega
    have hQdeg : ((1 - X ^ 2 : ℝ[X]) ^ k).degree ≤ ((2 * k : ℕ) : WithBot ℕ) := by
      have h1 : (1 - X ^ 2 : ℝ[X]).degree ≤ (2 : WithBot ℕ) :=
        (degree_sub_le _ _).trans (max_le (by simp) (degree_X_pow_le 2))
      have h2 := (degree_pow_le (1 - X ^ 2 : ℝ[X]) k).trans (nsmul_le_nsmul_right h1 k)
      simpa [nsmul_eq_mul, mul_comm] using h2
    have hprod : (X ^ (m - 2 * k) * (1 - X ^ 2 : ℝ[X]) ^ k).degree ≤ (m : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ((add_le_add (degree_X_pow_le _) hQdeg).trans ?_)
      exact_mod_cast (by omega : m - 2 * k + 2 * k ≤ m)
    exact (degree_mul_le_of_le degree_C_le hprod).trans (by simp)
  have hev1 : P.eval 1 = 1 := by
    rw [eval_finsetSum, sum_eq_single 0]
    · simp [jwCoeff]
    · intro k _ hk0; simp [zero_pow hk0]
    · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos _)) h0
  have hode : (1 - X ^ 2) * P.derivative.derivative -
      C ((n : ℝ) - 1) * X * P.derivative +
      C ((m : ℝ) * ((m : ℝ) + (n : ℝ) - 2)) * P = 0 := by
    let g : ℕ → ℝ[X] := fun j ↦ X ^ (m - 2 * j) * (1 - X ^ 2) ^ j
    let T : ℕ → ℝ[X] := fun k ↦
      if k = 0 then 0
      else if 2 * k ≤ m then
        C (jwCoeff n m k * (2 * (k : ℝ) * (2 * (k : ℝ) + (n : ℝ) - 3))) * (g (k - 1) + g k)
      else 0
    have hP_sum : P = ∑ k ∈ range (m / 2 + 1), C (jwCoeff n m k) * g k := rfl
    rw [hP_sum, derivative_sum, derivative_sum, mul_sum, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    have hterm : ∀ k ∈ range (m / 2 + 1),
        (1 - X ^ 2) * (C (jwCoeff n m k) * g k).derivative.derivative -
          C ((n : ℝ) - 1) * X * (C (jwCoeff n m k) * g k).derivative +
          C ((m : ℝ) * ((m : ℝ) + (n : ℝ) - 2)) * (C (jwCoeff n m k) * g k) =
        T k - T (k + 1) := by
      intro k hk
      have hkm : 2 * k ≤ m := by have := Nat.lt_succ_iff.mp (mem_range.mp hk); omega
      rw [derivative_C_mul, derivative_C_mul]
      have hfac := congrArg (C (jwCoeff n m k) * ·) (jw_ode_term n m k hkm)
      have hL : (1 - X ^ 2) * (C (jwCoeff n m k) * (g k).derivative.derivative) -
          C ((n : ℝ) - 1) * X * (C (jwCoeff n m k) * (g k).derivative) +
          C ((m : ℝ) * ((m : ℝ) + (n : ℝ) - 2)) * (C (jwCoeff n m k) * g k) =
          C (jwCoeff n m k) * ((1 - X ^ 2) * (g k).derivative.derivative -
            C ((n : ℝ) - 1) * X * (g k).derivative +
            C ((m : ℝ) * ((m : ℝ) + (n : ℝ) - 2)) * g k) := by ring
      rw [hL, hfac]
      have hTk : C (jwCoeff n m k) *
          (C (2 * (k : ℝ) * (2 * (k : ℝ) + (n : ℝ) - 3)) *
            ((if 0 < k then g (k - 1) else 0) + g k)) = T k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [T]
        · simp only [T, hk0, ↓reduceIte, hkm, Nat.pos_of_ne_zero hk0, ← mul_assoc, ← map_mul]
      have hTk1 : C (jwCoeff n m k) *
          (C (((m : ℝ) - 2 * (k : ℝ)) * ((m : ℝ) - 2 * (k : ℝ) - 1)) *
            ((if 2 * k + 2 ≤ m then g (k + 1) else 0) + g k)) = -T (k + 1) := by
        by_cases h2 : 2 * k + 2 ≤ m
        · have hstep := jwCoeff_step hn m k
          have h2' : 2 * (k + 1) ≤ m := by omega
          simp only [T, Nat.succ_ne_zero, ↓reduceIte, h2', h2, Nat.add_sub_cancel,
            Nat.cast_add, Nat.cast_one, ← mul_assoc, ← map_mul]
          rw [add_comm (g (k + 1)) (g k), ← neg_mul, ← map_neg]
          congr 2; linear_combination hstep
        · have h2' : ¬ (2 * (k + 1) ≤ m) := by omega
          have hm0 : ((m : ℝ) - 2 * (k : ℝ)) * ((m : ℝ) - 2 * (k : ℝ) - 1) = 0 := by
            have hcases : m = 2 * k ∨ m = 2 * k + 1 := by omega
            rcases hcases with rfl | rfl <;> push_cast <;> ring
          simp [T, h2', hm0]
      rw [mul_add, hTk, hTk1]; ring
    rw [sum_congr rfl hterm, sum_range_sub' T (m / 2 + 1)]
    have hT0 : T 0 = 0 := by simp [T]
    have hTend : T (m / 2 + 1) = 0 := by
      have hgt : ¬ (2 * (m / 2 + 1) ≤ m) := by omega
      simp [T, hgt]
    rw [hT0, hTend, sub_self]
  have hjac_ode : (1 - X ^ 2) * P.derivative.derivative +
      (C ((((n : ℝ) - 3) / 2) - (((n : ℝ) - 3) / 2)) -
        C ((((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 2) * X) * P.derivative +
      C ((m : ℝ) * ((m : ℝ) + (((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 1)) * P = 0 := by
    rw [sub_self, map_zero, zero_sub,
      show (((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 2 = (n : ℝ) - 1 by ring,
      show (m : ℝ) + (((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 1 = (m : ℝ) + (n : ℝ) - 2 by
        ring]
    linear_combination hode
  have hreg : ∀ k < m, (k : ℝ) + (m : ℝ) + (((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 1 ≠ 0 := by
    intro k hk
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := ℝ) (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) m
    hreg hdeg hjac_ode
  have hJ_eq : jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) m =
      ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m := by
    rw [ultrasphericalPoly_def]; congr 1 <;> ring
  rw [hJ_eq] at huniq
  have h1 := congrArg (eval (1 : ℝ)) huniq
  rw [hev1, eval_mul, eval_C] at h1
  have hc_eq : P.coeff m / (ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).coeff m =
      ((ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).eval 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left h1.symm
  rw [zonalSphericalPoly_def, ← hc_eq, ← huniq]

/-- **Johnson–Wallach hypergeometric formula** for zonal spherical polynomials on $S^{n - 1}$
($n \ge 2$): whenever $\cos \xi \ne 0$,
$$\phi^n_m(\cos \xi) = \cos^m \xi \cdot
  {}_2F_1\Bigl(-\frac{m}{2}, -\frac{m - 1}{2}; \frac{n - 1}{2}; -\tan^2 \xi\Bigr).$$ -/
theorem zonalSphericalPoly_eval_cos_eq_ordinaryHypergeometric {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    {ξ : ℝ} (hcos : Real.cos ξ ≠ 0) :
    (zonalSphericalPoly n m).eval (Real.cos ξ) =
      Real.cos ξ ^ m *
        ordinaryHypergeometric (-(m : ℝ) / 2) (-((m : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)
          (-(Real.tan ξ) ^ 2) := by
  rw [zonalSphericalPoly_eq_johnsonWallachSum hn m, eval_finsetSum, ordinaryHypergeometric,
    ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (m / 2 + 1)), mul_sum]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkm : 2 * k ≤ m := by have := Nat.lt_succ_iff.mp (mem_range.mp hk); omega
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, smul_eq_mul]
    have hsin2 : 1 - Real.cos ξ ^ 2 = Real.sin ξ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ξ]
    have htan : (-(Real.tan ξ) ^ 2) ^ k =
        (-1 : ℝ) ^ k * Real.sin ξ ^ (2 * k) / Real.cos ξ ^ (2 * k) := by
      rw [Real.tan_eq_sin_div_cos, div_pow, neg_eq_neg_one_mul, mul_pow, div_pow, mul_div_assoc,
        ← pow_mul, ← pow_mul]
    have hcos_split : Real.cos ξ ^ m = Real.cos ξ ^ (m - 2 * k) * Real.cos ξ ^ (2 * k) := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    have hcos2k : Real.cos ξ ^ (2 * k) ≠ 0 := pow_ne_zero _ hcos
    rw [hsin2, ← pow_mul, htan, hcos_split]
    field_simp [hcos2k]
  · intro k hk
    have hgt : m / 2 < k := Nat.not_le.mp fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr : r < k := by omega
      have harg : -((r + r : ℕ) : ℝ) / 2 = -(r : ℝ) := by push_cast; ring
      rw [harg, ascPochhammer_eval_neg_natCast_of_lt hr]; simp
    · have hr : r < k := by omega
      have harg : -(((2 * r + 1 : ℕ) : ℝ) - 1) / 2 = -(r : ℝ) := by push_cast; ring
      rw [harg, ascPochhammer_eval_neg_natCast_of_lt hr]; simp

private lemma ascPochhammer_neg_nat_self (k : ℕ) :
    (ascPochhammer ℝ k).eval (-(k : ℝ)) = (-1 : ℝ) ^ k * (k ! : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_self]

private lemma ascPochhammer_neg_odd_half (k : ℕ) :
    (ascPochhammer ℝ k).eval (-((2 * (k : ℝ) - 1) / 2)) =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ j : ℕ, (ascPochhammer ℝ j).eval (-((2 * (k : ℝ) + 1) / 2) + 1) =
        (ascPochhammer ℝ j).eval (-((2 * (k : ℝ) - 1) / 2)) := by
      intro j; congr 1; ring
    have hleft := congrArg (eval (-((2 * (k : ℝ) + 1) / 2))) (ascPochhammer_succ_left ℝ k)
    simp only [eval_mul, eval_X, show (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_one, hstep, ih] at hleft
    rw [Nat.cast_add, Nat.cast_one,
      show -((2 * ((k : ℝ) + 1) - 1) / 2) = -((2 * (k : ℝ) + 1) / 2) by ring, hleft,
      ascPochhammer_succ_eval, pow_succ]
    ring

/-- Exact equatorial evaluation of even-degree zonal spherical polynomials at $x = 0$ ($n \ge 2$):
$$\phi^n_{2k}(0) = (-1)^k \frac{(1 / 2)_k}{((n - 1) / 2)_k}.$$ -/
theorem zonalSphericalPoly_eval_zero_two_mul {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (zonalSphericalPoly n (2 * k)).eval 0 =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2) /
        (ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) := by
  rw [zonalSphericalPoly_eq_johnsonWallachSum hn (2 * k), eval_finsetSum,
    show 2 * k / 2 = k by omega, sum_eq_single k]
  · simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, Nat.sub_self, pow_zero,
      mul_one, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow]
    have h1 : -((2 * k : ℕ) : ℝ) / 2 = -(k : ℝ) := by push_cast; ring
    have h2 : -(((2 * k : ℕ) : ℝ) - 1) / 2 = -((2 * (k : ℝ) - 1) / 2) := by push_cast; ring
    rw [h1, h2, ascPochhammer_neg_nat_self, ascPochhammer_neg_odd_half]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hc_ne : (ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith) k).ne'
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hnum : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (k ! : ℝ)) *
        ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2)) =
        (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ) := by
      calc _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ)) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [hnum]
    field_simp [hk_ne, hc_ne]
  · intro j hj hjk
    have hjlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjk
    simp [zero_pow (show 2 * k - 2 * j ≠ 0 by omega)]
  · intro hk; exact absurd (mem_range.mpr (Nat.lt_succ_self k)) hk

/-- Nonvanishing of even-degree zonal spherical polynomials on the equator $x = 0$ ($n \ge 2$). -/
theorem zonalSphericalPoly_eval_zero_two_mul_ne_zero {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (zonalSphericalPoly n (2 * k)).eval 0 ≠ 0 := by
  rw [zonalSphericalPoly_eval_zero_two_mul hn k]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num))
    (ascPochhammer_eval_pos_of_pos (by norm_num) k).ne')
    (ascPochhammer_eval_pos_of_pos (by linarith) k).ne'

private lemma integral_one_sub_sq_rpow_congr (α c : ℝ) (f : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (c * f t) =
      c * ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ α * f t := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne] with t _ ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]; ring

/-- Weighted $L^2([-1, 1], (1 - x^2)^{(n - 3) / 2})$ orthogonality of distinct zonal spherical
polynomials on $S^{n - 1}$ for $n \ge 2$. -/
theorem integral_zonalSphericalPoly_mul_eq_zero {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (((n : ℝ) - 3) / 2) *
      (zonalSphericalPoly n m₁).eval x * (zonalSphericalPoly n m₂).eval x = 0 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hα : (-1 : ℝ) < ((n : ℝ) - 3) / 2 := by linarith
  have hJ (m : ℕ) : ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m =
      jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) m := by
    rw [ultrasphericalPoly_def]; congr 1 <;> ring
  set c₁ := ((ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m₁).eval 1)⁻¹
  set c₂ := ((ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m₂).eval 1)⁻¹
  have hfun : (fun x ↦ (1 - x ^ 2) ^ (((n : ℝ) - 3) / 2) * (zonalSphericalPoly n m₁).eval x *
      (zonalSphericalPoly n m₂).eval x) =
      (fun x ↦ (1 - x ^ 2) ^ (((n : ℝ) - 3) / 2) * ((c₁ * c₂) *
        ((jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) m₁).eval x *
          (jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) m₂).eval x))) := by
    ext x
    rw [zonalSphericalPoly_def, zonalSphericalPoly_def]
    simp only [eval_mul, eval_C]
    rw [← hJ m₁, ← hJ m₂]; ring
  rw [hfun, integral_one_sub_sq_rpow_congr]
  simp_rw [← mul_assoc]
  rw [integral_jacobiPoly_mul_eq_zero hα hα hm, mul_zero]

/-- Exact weighted $L^2([-1, 1], (1 - x^2)^{(n - 3) / 2})$ squared norm of the zonal spherical
polynomial $\phi^n_m$ for $n \ge 2$ and $m \ne 0 \vee n \ge 3$. -/
theorem integral_zonalSphericalPoly_sq {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hmn : m ≠ 0 ∨ 3 ≤ n) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (((n : ℝ) - 3) / 2) *
      ((zonalSphericalPoly n m).eval x) ^ 2 =
      (2 : ℝ) ^ ((n : ℝ) - 2) / (2 * (m : ℝ) + (n : ℝ) - 2) *
        ((Real.Gamma (((n : ℝ) - 1) / 2)) ^ 2 * (m ! : ℝ) /
          Real.Gamma ((m : ℝ) + (n : ℝ) - 2)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hα : (-1 : ℝ) < ((n : ℝ) - 3) / 2 := by linarith
  have hJ : ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m =
      jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) m := by
    rw [ultrasphericalPoly_def]; congr 1 <;> ring
  set c := ((ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).eval 1)⁻¹
  have hfun : (fun x ↦ (1 - x ^ 2) ^ (((n : ℝ) - 3) / 2) *
      ((zonalSphericalPoly n m).eval x) ^ 2) =
      (fun x ↦ (1 - x ^ 2) ^ (((n : ℝ) - 3) / 2) *
        (c ^ 2 * ((jacobiPoly ℝ (((n : ℝ) - 3) / 2) (((n : ℝ) - 3) / 2) m).eval x) ^ 2)) := by
    ext x; rw [zonalSphericalPoly_def]; simp only [eval_mul, eval_C]; rw [← hJ]; ring
  have hguard : m ≠ 0 ∨ (((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 1 ≠ 0 := by
    rcases hmn with hm0 | hn3
    · exact Or.inl hm0
    · right; have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3; linarith
  rw [hfun, integral_one_sub_sq_rpow_congr, integral_jacobiPoly_sq hα hα m hguard]
  have hΓhalf_pos : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓm_pos : 0 < Real.Gamma ((m : ℝ) + ((n : ℝ) - 1) / 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  set gm := Real.Gamma ((m : ℝ) + ((n : ℝ) - 1) / 2)
  set gh := Real.Gamma (((n : ℝ) - 1) / 2)
  have hgm_ne : gm ≠ 0 := hΓm_pos.ne'
  have hgh_ne : gh ≠ 0 := hΓhalf_pos.ne'
  have hchoose_eq : (ultrasphericalPoly ℝ (((n : ℝ) - 2) / 2) m).eval 1 =
      gm / ((m ! : ℝ) * gh) := by
    rw [eval_one_ultrasphericalPoly]
    have hpoch : (m ! : ℝ) * Ring.choose ((((n : ℝ) - 2) / 2) - 2⁻¹ + (m : ℝ)) m =
        (ascPochhammer ℝ m).eval (((n : ℝ) - 1) / 2) := by
      have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (((n : ℝ) - 1) / 2) m
      rw [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h
      convert h using 3; ring
    have hgam : gm / gh = (ascPochhammer ℝ m).eval (((n : ℝ) - 1) / 2) := by
      have h := Real.Gamma_add_nat_div_Gamma_eq (((n : ℝ) - 1) / 2)
        (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := m)
      rwa [add_comm (((n : ℝ) - 1) / 2) (m : ℝ)] at h
    rw [← hgam] at hpoch
    exact eq_div_of_mul_eq (mul_ne_zero hm_fac hgh_ne) (by
      calc Ring.choose ((((n : ℝ) - 2) / 2) - 2⁻¹ + (m : ℝ)) m * ((m ! : ℝ) * gh)
          = ((m ! : ℝ) * Ring.choose ((((n : ℝ) - 2) / 2) - 2⁻¹ + (m : ℝ)) m) * gh := by ring
        _ = gm / gh * gh := by rw [hpoch]
        _ = gm := div_mul_cancel₀ gm hgh_ne)
  have hsimp1 : (((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 1 = (n : ℝ) - 2 := by ring
  have hsimp2 : 2 * (m : ℝ) + (((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 1 =
      2 * (m : ℝ) + (n : ℝ) - 2 := by ring
  have hsimp3 : (m : ℝ) + (((n : ℝ) - 3) / 2) + 1 = (m : ℝ) + ((n : ℝ) - 1) / 2 := by ring
  have hsimp4 : (m : ℝ) + (((n : ℝ) - 3) / 2) + (((n : ℝ) - 3) / 2) + 1 =
      (m : ℝ) + (n : ℝ) - 2 := by ring
  rw [hsimp1, hsimp2, hsimp3, hsimp4]
  dsimp only [c]
  rw [hchoose_eq]
  change (gm / ((m ! : ℝ) * gh))⁻¹ ^ 2 *
      (2 ^ ((n : ℝ) - 2) / (2 * (m : ℝ) + (n : ℝ) - 2) *
        (gm * gm / (Real.Gamma ((m : ℝ) + (n : ℝ) - 2) * (m ! : ℝ)))) =
    2 ^ ((n : ℝ) - 2) / (2 * (m : ℝ) + (n : ℝ) - 2) *
      (gh ^ 2 * (m ! : ℝ) / Real.Gamma ((m : ℝ) + (n : ℝ) - 2))
  have h2m_ne : 2 * (m : ℝ) + (n : ℝ) - 2 ≠ 0 := by
    rcases hmn with hm0 | hn3
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      linarith
    · have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓmn_ne : Real.Gamma ((m : ℝ) + (n : ℝ) - 2) ≠ 0 := by
    refine (Real.Gamma_pos_of_pos ?_).ne'
    rcases hmn with hm0 | hn3
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      linarith
    · have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
      linarith [Nat.cast_nonneg (α := ℝ) m]
  field_simp [hgh_ne, hgm_ne, hm_fac, h2m_ne, hΓmn_ne]

end ZonalSphericalPolynomials

/-! ### Zhang's $K^\flat = \mathrm{SO}(n - 1)$ branching isomorphism -/

section ZhangBranching

variable {α : Type*}

/-- Equatorial restriction $\mathrm{Res}(f)(y) = f(0, y)$ restricting a function on $\mathbb{R}
\times \alpha$ to the equator $x_1 = 0$. -/
@[expose] def equatorialRes : ((ℝ × α) → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun f y := f (0, y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[grind =]
theorem equatorialRes_apply (f : (ℝ × α) → ℝ) (y : α) : equatorialRes f y = f (0, y) := rfl

/-- Right-equivariance of equatorial restriction under any subgroup action on the equatorial factor
$\alpha$. -/
theorem equatorialRes_comp_right (act : α → α) (f : (ℝ × α) → ℝ) (y : α) :
    equatorialRes (fun p : ℝ × α ↦ f (p.1, act p.2)) y = equatorialRes f (act y) := rfl

/-- Zhang's spherical branching embedding $\mathcal{V}_l \to \widetilde{\mathcal{V}}_l \subset
\mathcal{W}_m$, sending $h(x_2, \dots, x_n)$ to
$h(x_2, \dots, x_n) \, \phi^{n + 2l}_{m - l}(x_1)$. -/
@[expose] def zhangBranchingEmbed (n m l : ℕ) : (α → ℝ) →ₗ[ℝ] ((ℝ × α) → ℝ) where
  toFun h p := h p.2 * (zonalSphericalPoly (n + 2 * l) (m - l)).eval p.1
  map_add' f g := by ext p; simp [add_mul]
  map_smul' c f := by ext p; simp [mul_assoc]

@[grind =]
theorem zhangBranchingEmbed_apply (n m l : ℕ) (h : α → ℝ) (p : ℝ × α) :
    zhangBranchingEmbed n m l h p =
      h p.2 * (zonalSphericalPoly (n + 2 * l) (m - l)).eval p.1 := rfl

/-- Equatorial restriction of Zhang's branching embedding scales by the equatorial zonal value
$\phi^{n + 2l}_{m - l}(0)$. -/
theorem equatorialRes_zhangBranchingEmbed (n m l : ℕ) (h : α → ℝ) :
    equatorialRes (zhangBranchingEmbed n m l h) =
      (zonalSphericalPoly (n + 2 * l) (m - l)).eval 0 • h := by
  ext y; simp [equatorialRes_apply, zhangBranchingEmbed_apply, mul_comm]

/-- When $l \le m$ and $m - l$ is odd, the $K^\flat$-component
$\widetilde{\mathcal{V}}_l \subset \mathcal{W}_m$ lies in the kernel of equatorial restriction
$\mathrm{Res}$. -/
theorem equatorialRes_zhangBranchingEmbed_of_odd (n : ℕ) {m l : ℕ} (hlm : l ≤ m)
    (hodd : Odd (m - l)) (h : α → ℝ) :
    equatorialRes (zhangBranchingEmbed n m l h) = 0 := by
  obtain ⟨k, hk⟩ := hodd
  have hm : m = l + (2 * k + 1) := by rw [← hk, Nat.add_sub_of_le hlm]
  rw [hm, equatorialRes_zhangBranchingEmbed, Nat.add_sub_cancel_left,
    zonalSphericalPoly_eval_zero_of_odd _ ⟨k, rfl⟩, zero_smul]

/-- For $n \ge 2$, Zhang's branching embedding is injective and hence a `LinearEquiv` from any
$K^\flat$-module onto its embedded image $\widetilde{\mathcal{V}}_l$. -/
def zhangBranchingEmbedEquiv {n : ℕ} (hn : 2 ≤ n) (m l : ℕ) :
    (α → ℝ) ≃ₗ[ℝ] LinearMap.range (zhangBranchingEmbed (α := α) n m l) :=
  LinearEquiv.ofInjective (zhangBranchingEmbed n m l) fun h₁ h₂ heq ↦ by
    ext y
    have h1 := congrFun heq (1, y)
    have hge : 2 ≤ n + 2 * l := by omega
    simpa [zhangBranchingEmbed_apply, zonalSphericalPoly_eval_one hge] using h1

@[simp]
theorem zhangBranchingEmbedEquiv_apply {n : ℕ} (hn : 2 ≤ n) (m l : ℕ) (h : α → ℝ) :
    (zhangBranchingEmbedEquiv hn m l h : (ℝ × α) → ℝ) = zhangBranchingEmbed n m l h := by
  unfold zhangBranchingEmbedEquiv; rfl

/-- **Zhang's branching restriction isomorphism**: for $n \ge 2$, $l \le m$, and even $m - l$,
equatorial restriction restricts to a linear isomorphism $\widetilde{\mathcal{V}}_l
\simeq_{\mathbb{R}} \mathcal{V}_l$ with explicit inverse scaling by
$(\phi^{n + 2l}_{m - l}(0))^{-1}$. -/
def zhangBranchingResEquiv {n : ℕ} (hn : 2 ≤ n) {m l : ℕ} (hlm : l ≤ m)
    (heven : Even (m - l)) :
    LinearMap.range (zhangBranchingEmbed (α := α) n m l) ≃ₗ[ℝ] (α → ℝ) :=
  have hge : 2 ≤ n + 2 * l := by omega
  have hc_ne : (zonalSphericalPoly (n + 2 * l) (m - l)).eval 0 ≠ 0 := by
    obtain ⟨k, hk⟩ := heven
    have hm : m = l + 2 * k := by rw [two_mul, ← hk, Nat.add_sub_of_le hlm]
    rw [hm, Nat.add_sub_cancel_left]
    exact zonalSphericalPoly_eval_zero_two_mul_ne_zero hge k
  { toFun := fun f ↦ equatorialRes f.1
    map_add' := fun f g ↦ equatorialRes.map_add f.1 g.1
    map_smul' := fun r f ↦ equatorialRes.map_smul r f.1
    invFun := fun h ↦
      ⟨zhangBranchingEmbed n m l (((zonalSphericalPoly (n + 2 * l) (m - l)).eval 0)⁻¹ • h),
        LinearMap.mem_range.mpr ⟨_, rfl⟩⟩
    left_inv := fun ⟨f, hf⟩ ↦ by
      rcases LinearMap.mem_range.mp hf with ⟨h, hh⟩
      ext p
      dsimp only
      rw [← hh, equatorialRes_zhangBranchingEmbed, inv_smul_smul₀ hc_ne]
    right_inv := fun h ↦ by
      simp [equatorialRes_zhangBranchingEmbed, smul_smul, inv_mul_cancel₀ hc_ne] }

@[simp]
theorem zhangBranchingResEquiv_apply {n : ℕ} (hn : 2 ≤ n) {m l : ℕ} (hlm : l ≤ m)
    (heven : Even (m - l)) (f : LinearMap.range (zhangBranchingEmbed (α := α) n m l)) :
    zhangBranchingResEquiv hn hlm heven f = equatorialRes f.1 := by
  unfold zhangBranchingResEquiv; rfl

@[simp]
theorem zhangBranchingResEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n) {m l : ℕ} (hlm : l ≤ m)
    (heven : Even (m - l)) (h : α → ℝ) :
    (zhangBranchingResEquiv hn hlm heven).symm h =
      ⟨zhangBranchingEmbed n m l (((zonalSphericalPoly (n + 2 * l) (m - l)).eval 0)⁻¹ • h),
        LinearMap.mem_range.mpr ⟨_, rfl⟩⟩ := by
  unfold zhangBranchingResEquiv; rfl

end ZhangBranching

end PaperLib.Representation
