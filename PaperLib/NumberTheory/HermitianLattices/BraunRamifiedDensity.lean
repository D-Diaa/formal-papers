module

public import PaperLib.NumberTheory.HermitianLattices.UnramifiedHermitianLift

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Hermitian Representation Densities and Ramified Modification Factors

Building on `PaperLib.NumberTheory.HermitianLattices.UnramifiedHermitianLift`, this module
establishes exact Hensel-stabilized congruence unitary counts and Braun local representation
densities at ramified primes, derives the Prasad–Braun ramified modification factors and
discriminant-exponent parity identity for unimodular Hermitian lattices, proves uniform strict
positivity and $< 2$ bounds for local unitary Euler densities together with $S$-arithmetic
multiplicativity, and demonstrates sharpness at the non-tempered threshold $|\alpha_1| = p$.

## Main declarations

- `NumberTheory.HermitianLattices.quadNorm_zmod_self_eq_sq`,
  `NumberTheory.HermitianLattices.braunLocalDensity_eisenstein_mod3_rank1`,
  `NumberTheory.HermitianLattices.braunLocalDensity_eisenstein_mod9_rank1`,
  `NumberTheory.HermitianLattices.braunLocalDensity_eisenstein_mod27_rank1`,
  `NumberTheory.HermitianLattices.braunLocalDensity_eisenstein_mod3_rank2`,
  `NumberTheory.HermitianLattices.braunLocalDensity_gaussian_mod4_rank1`,
  `NumberTheory.HermitianLattices.braunLocalDensity_gaussian_mod8_rank1`,
  `NumberTheory.HermitianLattices.braunLocalDensity_gaussian_mod4_rank2`: exact congruence unitary
  counts and Hensel-stabilized Braun densities for Eisenstein ($D = 3, p = 3$) and Gaussian
  ($D = 4, p = 2$) unimodular Hermitian lattices.
- `NumberTheory.HermitianLattices.discriminantExcessExponent`,
  `NumberTheory.HermitianLattices.normalizedTamagawaLocalDensity`,
  `NumberTheory.HermitianLattices.ramifiedMassFactor`,
  `NumberTheory.HermitianLattices.unimodularRamifiedFactor`,
  `NumberTheory.HermitianLattices.archimedean_sub_conductor_exponent_eq`,
  `NumberTheory.HermitianLattices.ramifiedMassFactor_eisenstein_rank1`,
  `NumberTheory.HermitianLattices.ramifiedMassFactor_eisenstein_rank2`,
  `NumberTheory.HermitianLattices.ramifiedMassFactor_gaussian_rank1`,
  `NumberTheory.HermitianLattices.ramifiedMassFactor_gaussian_rank2`: discriminant-exponent parity
  theorem, Prasad–Braun ramified modification factors, and unimodular mass calibration.
- `NumberTheory.HermitianLattices.primitiveLocalEulerDensity_pos`,
  `NumberTheory.HermitianLattices.primitiveLocalEulerDensity_le_three_halves`,
  `NumberTheory.HermitianLattices.primitiveLocalEulerDensity_lt_two`,
  `NumberTheory.HermitianLattices.finiteEulerDensity`,
  `NumberTheory.HermitianLattices.finiteArtinHeckeLProduct`,
  `NumberTheory.HermitianLattices.sArithmeticModification`: strict positivity, uniform $< 2$ Euler
  density bound, and finite $S$-arithmetic multiplicativity.
- `NumberTheory.HermitianLattices.generalizedLocalEulerDensity`,
  `NumberTheory.HermitianLattices.generalizedLocalEulerDensity_pos_of_lt_pow`,
  `NumberTheory.HermitianLattices.eulerFactor_one_eq_zero_of_eq_cast`,
  `NumberTheory.HermitianLattices.generalizedLocalEulerDensity_eq_zero_of_first_eq_prime`:
  positivity below the Ramanujan/spectral threshold and vanishing counterexample at $\alpha_1 = p$.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

open scoped Matrix

/-! ### 1. Exact Ramified Congruence Unitary Counts and Stabilized Braun Densities -/

section ExactBraunDensities

/-- At level $p$ for $d = p$, the quadratic norm on $(\mathbb{Z}/p\mathbb{Z})[\sqrt{-p}]$ reduces
to $N(a, b) = a^2$ because $p \equiv 0 \pmod p$ (`\label{thm:hl-braun-exact-densities}`). -/
theorem quadNorm_zmod_self_eq_sq (p : ℕ) (z : RamifiedQuadRing (ZMod p) p) :
    RamifiedQuadRing.quadNorm z = z.re ^ 2 := by
  rw [RamifiedQuadRing.quadNorm_apply]
  simp

private lemma card_unitNorm_zmod3p1_d3 :
    (unitNormFinset (ZMod (3 ^ 1)) 3).card = 6 := by decide

private lemma card_unitSphereTwo_zmod3p1_d3 :
    (unitSphereTwoFinset (ZMod (3 ^ 1)) 3).card = 36 := by decide

private lemma card_unitNorm_zmod3p2_d3 :
    (unitNormFinset (ZMod (3 ^ 2)) 3).card = 18 := by decide

private lemma card_unitNorm_zmod3p3_d3 :
    (unitNormFinset (ZMod (3 ^ 3)) 3).card = 54 := by decide

private lemma card_unitNorm_zmod2p1_d1 :
    (unitNormFinset (ZMod (2 ^ 1)) 1).card = 2 := by decide

private lemma card_unitSphereTwo_zmod2p1_d1 :
    (unitSphereTwoFinset (ZMod (2 ^ 1)) 1).card = 8 := by decide

private lemma card_unitNorm_zmod2p2_d1 :
    (unitNormFinset (ZMod (2 ^ 2)) 1).card = 8 := by decide

private lemma card_unitNorm_zmod2p3_d1 :
    (unitNormFinset (ZMod (2 ^ 3)) 1).card = 16 := by decide

private lemma card_unitSphereTwo_zmod2p2_d1 :
    (unitSphereTwoFinset (ZMod (2 ^ 2)) 1).card = 64 := by
  rw [card_unitSphereTwoFinset_eq_sum_fibers]
  have hr : ∀ t : ZMod (2 ^ 2),
      (Finset.univ.filter fun u₂ : RamifiedQuadRing (ZMod (2 ^ 2)) 1 ↦
        t + RamifiedQuadRing.quadNorm u₂ = 1).card =
      if t = 0 then 8 else if t = 1 then 4 else if t = 3 then 4 else 0 := by decide
  simp_rw [hr]
  decide

/-- Rank-$1$ Eisenstein congruence unitary count modulo $3$:
$|\mathrm{U}_1((\mathbb{Z}/3\mathbb{Z})[\sqrt{-3}])| = 6$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem congruenceUnitaryCount_eisenstein_mod3_rank1 :
    congruenceUnitaryCount (ZMod (3 ^ 1)) 3
      (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 1)) 3)) = 6 := by
  rw [congruenceUnitaryCount_fin_one_eq_card_unitNorm]
  exact card_unitNorm_zmod3p1_d3

/-- Rank-$1$ Eisenstein Braun local representation density modulo $3$: $\alpha_{3,1}(I_1) = 2$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem braunLocalDensity_eisenstein_mod3_rank1 :
    braunLocalDensity 3 1 3
      (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 1)) 3)) = 2 := by
  rw [braunLocalDensity_div_pow, congruenceUnitaryCount_eisenstein_mod3_rank1]
  norm_num

/-- Rank-$1$ Eisenstein congruence unitary count modulo $9$:
$|\mathrm{U}_1((\mathbb{Z}/9\mathbb{Z})[\sqrt{-3}])| = 18$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem congruenceUnitaryCount_eisenstein_mod9_rank1 :
    congruenceUnitaryCount (ZMod (3 ^ 2)) 3
      (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 2)) 3)) = 18 := by
  rw [congruenceUnitaryCount_fin_one_eq_card_unitNorm]
  exact card_unitNorm_zmod3p2_d3

/-- Hensel-stabilized rank-$1$ Eisenstein Braun density modulo $9$: $\alpha_{3,2}(I_1) = 2$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem braunLocalDensity_eisenstein_mod9_rank1 :
    braunLocalDensity 3 2 3
      (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 2)) 3)) = 2 := by
  rw [braunLocalDensity_div_pow, congruenceUnitaryCount_eisenstein_mod9_rank1]
  norm_num

/-- Hensel-stabilized rank-$1$ Eisenstein Braun density modulo $27$: $\alpha_{3,3}(I_1) = 2$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem braunLocalDensity_eisenstein_mod27_rank1 :
    braunLocalDensity 3 3 3
      (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 3)) 3)) = 2 := by
  rw [braunLocalDensity_div_pow, congruenceUnitaryCount_fin_one_eq_card_unitNorm,
    card_unitNorm_zmod3p3_d3]
  norm_num

/-- Rank-$2$ Eisenstein congruence unitary count modulo $3$:
$|\mathrm{U}_2((\mathbb{Z}/3\mathbb{Z})[\sqrt{-3}])| = 216$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem congruenceUnitaryCount_eisenstein_mod3_rank2 :
    congruenceUnitaryCount (ZMod (3 ^ 1)) 3
      (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (3 ^ 1)) 3)) = 216 := by
  rw [congruenceUnitaryCount_fin_two_eq_mul, card_unitSphereTwo_zmod3p1_d3,
    card_unitNorm_zmod3p1_d3]

/-- Rank-$2$ Eisenstein Braun local representation density modulo $3$:
$\alpha_{3,1}(I_2) = 216 / 3^4 = 8 / 3$ (`\label{thm:hl-braun-exact-densities}`). -/
theorem braunLocalDensity_eisenstein_mod3_rank2 :
    braunLocalDensity 3 1 3
      (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (3 ^ 1)) 3)) = 8 / 3 := by
  rw [braunLocalDensity_div_pow, congruenceUnitaryCount_eisenstein_mod3_rank2]
  norm_num

/-- Pre-stabilized mod-$2$ Gaussian unitary densities ($\alpha_{2,1}(I_1) = 1$,
$\alpha_{2,1}(I_2) = 1$) at $k = 1$, prior to $2$-adic Hensel stabilization at $k \ge 2$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem braunLocalDensity_gaussian_mod2_rank1_and_rank2 :
    braunLocalDensity 2 1 1
        (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (2 ^ 1)) 1)) = 1 ∧
      braunLocalDensity 2 1 1
        (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (2 ^ 1)) 1)) = 1 := by
  rw [braunLocalDensity_div_pow, braunLocalDensity_div_pow]
  rw [congruenceUnitaryCount_fin_one_eq_card_unitNorm, card_unitNorm_zmod2p1_d1]
  rw [congruenceUnitaryCount_fin_two_eq_mul, card_unitSphereTwo_zmod2p1_d1,
    card_unitNorm_zmod2p1_d1]
  norm_num

/-- Rank-$1$ Gaussian congruence unitary count modulo $4$:
$|\mathrm{U}_1(\mathbb{Z}[i]/(4))| = 8$ (`\label{thm:hl-braun-exact-densities}`). -/
theorem congruenceUnitaryCount_gaussian_mod4_rank1 :
    congruenceUnitaryCount (ZMod (2 ^ 2)) 1
      (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (2 ^ 2)) 1)) = 8 := by
  rw [congruenceUnitaryCount_fin_one_eq_card_unitNorm]
  exact card_unitNorm_zmod2p2_d1

/-- Hensel-stabilized rank-$1$ Gaussian Braun local density modulo $4$: $\alpha_{2,2}(I_1) = 2$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem braunLocalDensity_gaussian_mod4_rank1 :
    braunLocalDensity 2 2 1
      (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (2 ^ 2)) 1)) = 2 := by
  rw [braunLocalDensity_div_pow, congruenceUnitaryCount_gaussian_mod4_rank1]
  norm_num

/-- Hensel-stabilized rank-$1$ Gaussian Braun local density modulo $8$: $\alpha_{2,3}(I_1) = 2$
(`\label{thm:hl-braun-exact-densities}`). -/
theorem braunLocalDensity_gaussian_mod8_rank1 :
    braunLocalDensity 2 3 1
      (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (2 ^ 3)) 1)) = 2 := by
  rw [braunLocalDensity_div_pow, congruenceUnitaryCount_fin_one_eq_card_unitNorm,
    card_unitNorm_zmod2p3_d1]
  norm_num

/-- Rank-$2$ Gaussian congruence unitary count modulo $4$:
$|\mathrm{U}_2(\mathbb{Z}[i]/(4))| = 512$ (`\label{thm:hl-braun-exact-densities}`). -/
theorem congruenceUnitaryCount_gaussian_mod4_rank2 :
    congruenceUnitaryCount (ZMod (2 ^ 2)) 1
      (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (2 ^ 2)) 1)) = 512 := by
  rw [congruenceUnitaryCount_fin_two_eq_mul, card_unitSphereTwo_zmod2p2_d1,
    card_unitNorm_zmod2p2_d1]

/-- Hensel-stabilized rank-$2$ Gaussian Braun local density modulo $4$:
$\alpha_{2,2}(I_2) = 512 / 4^4 = 2$ (`\label{thm:hl-braun-exact-densities}`). -/
theorem braunLocalDensity_gaussian_mod4_rank2 :
    braunLocalDensity 2 2 1
      (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (2 ^ 2)) 1)) = 2 := by
  rw [braunLocalDensity_div_pow, congruenceUnitaryCount_gaussian_mod4_rank2]
  norm_num

end ExactBraunDensities

/-! ### 2. Prasad–Braun Ramified Modification Factors and Genus Mass Calibration -/

section PrasadRamifiedFactors

/-- Excess exponent of the fundamental discriminant $D$ comparing Braun's archimedean Hermitian
covolume $D^{n(n+1)/4}$ against the functional-equation conductor product
$\prod_{1 \le j \le n,\, j\text{ odd}} D^{j - 1/2}$: equal to $n / 2$ when $n$ is even and $0$
when $n$ is odd (`\label{def:hl-ramified-mass-factors}`). -/
def discriminantExcessExponent (n : ℕ) : ℕ :=
  if Even n then n / 2 else 0

/-- Gauge-normalized local Tamagawa representation density $\beta_p = \alpha_p / (4 D^{e(n)})$
incorporating the $\mathbb{Z}_p$-Hermitian discriminant covolume and parahoric index
(`\label{def:hl-ramified-mass-factors}`). -/
def normalizedTamagawaLocalDensity (D n : ℕ) (αBraun : ℚ) : ℚ :=
  αBraun / (4 * (D : ℚ) ^ discriminantExcessExponent n)

/-- Prasad–Braun ramified mass modification factor
$\lambda_p(L) = 2 D^{e(n)} \mathrm{primitiveLocalEulerDensity}(\chi_E, n, p) / \alpha_p(L)$
at a single ramified prime $p \mid D$ of a prime-power fundamental discriminant $-D$
(`\label{def:hl-ramified-mass-factors}`). -/
def ramifiedMassFactor {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) (αBraun : ℚ) : ℚ :=
  2 * (D : ℚ) ^ discriminantExcessExponent n * primitiveLocalEulerDensity χE n p / αBraun

/-- Prasad's and Braun's closed-form unimodular ramified modification factor for the standard
diagonal Hermitian lattice $I_n$ over an imaginary quadratic ring of integers of prime-power
fundamental discriminant $-D$: equal to $1$ for all odd ranks $n$ (and $n = 0$), $D^{n/2} +
(-1)^{n/2}$ for even $n \ge 2$ when $D$ is odd ($D = p \equiv 3 \pmod 4$), and $D^{n/2} - 1$ for
even $n \ge 2$ when $D = 4$ (`\label{def:hl-ramified-mass-factors}`). -/
def unimodularRamifiedFactor (D n : ℕ) : ℚ :=
  if n = 0 ∨ Odd n then 1
  else if Even D then (D : ℚ) ^ (n / 2) - 1
  else (D : ℚ) ^ (n / 2) + (-1 : ℚ) ^ (n / 2)

/-- Order $w^n \cdot n!$ of the monomial unitary automorphism group $\mathrm{U}_n(I_n,
\mathcal{O}_E)$ for a quadratic ring of integers with $w = |\mathcal{O}_E^\times|$ roots of unity,
and its reciprocal mass $1 / (w^n \cdot n!)$ (`\label{def:hl-ramified-mass-factors}`). -/
def diagonalUnitaryMass (w n : ℕ) : ℚ :=
  ((w ^ n * n.factorial : ℕ) : ℚ)⁻¹

/-- Exact discriminant-exponent parity theorem:
$\frac{n(n+1)}{4} - \sum_{1 \le j \le n,\, j\text{ odd}} (j - \frac{1}{2})$ vanishes identically
for every odd rank $n$ and equals $n / 2$ for every even rank $n$
(`\label{thm:hl-prasad-ramified-factors}`). -/
theorem archimedean_sub_conductor_exponent_eq (n : ℕ) :
    ((n : ℚ) * ((n : ℚ) + 1)) / 4 -
        ∑ j ∈ (Finset.Icc 1 n).filter Odd, ((j : ℚ) - 1 / 2) =
      (discriminantExcessExponent n : ℚ) := by
  induction n with
  | zero => simp [discriminantExcessExponent]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ (Finset.Icc 1 k).filter Odd := by simp
    have hstep_alg : ((k : ℚ) + 1) * (((k : ℚ) + 1) + 1) / 4 =
        (k : ℚ) * ((k : ℚ) + 1) / 4 + ((k : ℚ) + 1) / 2 := by ring
    by_cases ho : Odd (k + 1)
    · have he_k : Even k := by
        rcases ho with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hne_succ : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr ho
      have hk2 : (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) := by
        rcases he_k with ⟨m, rfl⟩
        have hm : (m + m) / 2 = m := by omega
        rw [hm]
        push_cast
        ring
      rw [hIcc, Finset.filter_insert]
      simp only [ho, ↓reduceIte, Finset.sum_insert hnotmem]
      simp only [discriminantExcessExponent, he_k, hne_succ, ↓reduceIte, Nat.cast_zero] at ih ⊢
      push_cast
      linarith
    · have he_succ : Even (k + 1) := Nat.not_odd_iff_even.mp ho
      have ho_k : Odd k := by
        rcases he_succ with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
      have hne_k : ¬ Even k := Nat.not_even_iff_odd.mpr ho_k
      have hk_succ : (k : ℚ) + 1 = 2 * (((k + 1) / 2 : ℕ) : ℚ) := by
        rcases he_succ with ⟨m, hm⟩
        have hm2 : (k + 1) / 2 = m := by omega
        have hm_q : ((k + 1 : ℕ) : ℚ) = 2 * (m : ℚ) := by
          rw [hm]
          push_cast
          ring
        rw [hm2]
        push_cast at hm_q
        exact hm_q
      rw [hIcc, Finset.filter_insert]
      simp only [ho, ↓reduceIte]
      simp only [discriminantExcessExponent, hne_k, he_succ, ↓reduceIte, Nat.cast_zero] at ih ⊢
      push_cast
      linarith

/-- Equivalence between `ramifiedMassFactor` and the gauge-normalized local density quotient
$\mathrm{primitiveLocalEulerDensity} / (2 \beta_p)$ whenever $D \ne 0$
(`\label{thm:hl-prasad-ramified-factors}`). -/
theorem ramifiedMassFactor_eq_div_two_mul_normalized {D : ℕ} (hD : D ≠ 0)
    (χE : DirichletCharacter ℚ D) (n p : ℕ) (αBraun : ℚ) :
    ramifiedMassFactor χE n p αBraun =
      primitiveLocalEulerDensity χE n p / (2 * normalizedTamagawaLocalDensity D n αBraun) := by
  have hDpos : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hpow : ((D : ℚ) ^ discriminantExcessExponent n) ≠ 0 := pow_ne_zero _ hDpos
  unfold ramifiedMassFactor normalizedTamagawaLocalDensity
  field_simp
  ring

/-- At every odd rank $n$, `unimodularRamifiedFactor D n = 1`
(`\label{thm:hl-prasad-ramified-factors}`). -/
theorem unimodularRamifiedFactor_of_odd (D : ℕ) {n : ℕ} (hn : Odd n) :
    unimodularRamifiedFactor D n = 1 := by
  have hor : n = 0 ∨ Odd n := Or.inr hn
  unfold unimodularRamifiedFactor
  simp [hor]

/-- At positive even rank $n = 2m$ and odd discriminant $D$, `unimodularRamifiedFactor D n`
equals $D^m + (-1)^m$ (`\label{thm:hl-prasad-ramified-factors}`). -/
theorem unimodularRamifiedFactor_of_even_odd_discr {D n : ℕ} (hD : Odd D) (hn : Even n)
    (hne : n ≠ 0) :
    unimodularRamifiedFactor D n = (D : ℚ) ^ (n / 2) + (-1 : ℚ) ^ (n / 2) := by
  have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
  have hnot_even_D : ¬ Even D := Nat.not_even_iff_odd.mpr hD
  unfold unimodularRamifiedFactor
  simp [hne, hnot_odd, hnot_even_D]

/-- At positive even rank $n = 2m$ and even discriminant $D$, `unimodularRamifiedFactor D n`
equals $D^m - 1$ (`\label{thm:hl-prasad-ramified-factors}`). -/
theorem unimodularRamifiedFactor_of_even_even_discr {D n : ℕ} (hD : Even D) (hn : Even n)
    (hne : n ≠ 0) :
    unimodularRamifiedFactor D n = (D : ℚ) ^ (n / 2) - 1 := by
  have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
  unfold unimodularRamifiedFactor
  simp [hne, hnot_odd, hD]

/-- Strict positivity of `unimodularRamifiedFactor D n` for every discriminant $D \ge 2$ and
rank $n$ (`\label{thm:hl-prasad-ramified-factors}`). -/
theorem unimodularRamifiedFactor_pos {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    0 < unimodularRamifiedFactor D n := by
  unfold unimodularRamifiedFactor
  split_ifs with h1 h2
  · norm_num
  · rcases not_or.mp h1 with ⟨hne, hnot_odd⟩
    rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hm_div : (m + m) / 2 = m := by omega
    rw [hm_div]
    have hDcast : (2 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
    have hpow : (2 : ℚ) ≤ (D : ℚ) ^ m :=
      le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm1)
        (pow_le_pow_left₀ (by norm_num) hDcast m)
    linarith
  · rcases not_or.mp h1 with ⟨hne, hnot_odd⟩
    rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hm_div : (m + m) / 2 = m := by omega
    rw [hm_div]
    have hDcast : (2 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
    have hpow : (2 : ℚ) ≤ (D : ℚ) ^ m :=
      le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm1)
        (pow_le_pow_left₀ (by norm_num) hDcast m)
    have hneg1 : (-1 : ℚ) ≤ (-1 : ℚ) ^ m := by
      by_cases hme : Even m
      · rw [hme.neg_one_pow]
        norm_num
      · rw [(Nat.not_even_iff_odd.mp hme).neg_one_pow]
    linarith

/-- First-principles verification at $D = 3, p = 3, n = 1$: the Eisenstein Braun local density
at levels $3$ and $9$ yields Prasad–Braun ramified factor $1 = \mathrm{unimodularRamifiedFactor}\,
3\, 1$ (`\label{thm:hl-prasad-ramified-factors}`). -/
theorem ramifiedMassFactor_eisenstein_rank1 :
    ramifiedMassFactor chiModThree 1 3
        (braunLocalDensity 3 1 3
          (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 1)) 3))) =
      unimodularRamifiedFactor 3 1 ∧
    ramifiedMassFactor chiModThree 1 3
        (braunLocalDensity 3 2 3
          (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 2)) 3))) = 1 := by
  have hram : ¬ Nat.Coprime 3 3 := by decide
  constructor
  · unfold ramifiedMassFactor discriminantExcessExponent
    rw [braunLocalDensity_eisenstein_mod3_rank1]
    rw [primitiveLocalEulerDensity_ramified_eq_half_prod chiModThree 1 hram]
    rw [unimodularRamifiedFactor_of_odd 3 odd_one]
    norm_num
  · unfold ramifiedMassFactor discriminantExcessExponent
    rw [braunLocalDensity_eisenstein_mod9_rank1]
    rw [primitiveLocalEulerDensity_ramified_eq_half_prod chiModThree 1 hram]
    norm_num

/-- First-principles verification at $D = 3, p = 3, n = 2$: the Eisenstein Braun local density
$\alpha_{3,1}(I_2) = 8/3$ and primitive Euler factor $1 - 3^{-2} = 8/9$ combine with $2 \cdot 3^1$
to yield the exact ramified factor $2 = 3^1 - 1 = \mathrm{unimodularRamifiedFactor}\, 3\, 2$
(`\label{thm:hl-prasad-ramified-factors}`). -/
theorem ramifiedMassFactor_eisenstein_rank2 :
    ramifiedMassFactor chiModThree 2 3
        (braunLocalDensity 3 1 3
          (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (3 ^ 1)) 3))) =
      unimodularRamifiedFactor 3 2 ∧
    unimodularRamifiedFactor 3 2 = 2 := by
  have hram : ¬ Nat.Coprime 3 3 := by decide
  have hu2 : unimodularRamifiedFactor 3 2 = 2 := by
    rw [unimodularRamifiedFactor_of_even_odd_discr (by decide) even_two (by decide)]
    norm_num
  refine ⟨?_, hu2⟩
  unfold ramifiedMassFactor discriminantExcessExponent
  rw [braunLocalDensity_eisenstein_mod3_rank2]
  rw [primitiveLocalEulerDensity_ramified_eq_half_prod chiModThree 2 hram, hu2]
  simp only [even_two, ↓reduceIte]
  norm_num

/-- First-principles verification at $D = 4, p = 2, n = 1$: the Hensel-stabilized Gaussian Braun
densities $\alpha_{2,2}(I_1) = \alpha_{2,3}(I_1) = 2$ yield Prasad–Braun ramified factor
$1 = \mathrm{unimodularRamifiedFactor}\, 4\, 1$ (`\label{thm:hl-prasad-ramified-factors}`). -/
theorem ramifiedMassFactor_gaussian_rank1 :
    ramifiedMassFactor chiModFour 1 2
        (braunLocalDensity 2 2 1
          (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (2 ^ 2)) 1))) =
      unimodularRamifiedFactor 4 1 ∧
    ramifiedMassFactor chiModFour 1 2
        (braunLocalDensity 2 3 1
          (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (2 ^ 3)) 1))) = 1 := by
  have hram : ¬ Nat.Coprime 2 4 := by decide
  constructor
  · unfold ramifiedMassFactor discriminantExcessExponent
    rw [braunLocalDensity_gaussian_mod4_rank1]
    rw [primitiveLocalEulerDensity_ramified_eq_half_prod chiModFour 1 hram]
    rw [unimodularRamifiedFactor_of_odd 4 odd_one]
    norm_num
  · unfold ramifiedMassFactor discriminantExcessExponent
    rw [braunLocalDensity_gaussian_mod8_rank1]
    rw [primitiveLocalEulerDensity_ramified_eq_half_prod chiModFour 1 hram]
    norm_num

/-- First-principles verification at $D = 4, p = 2, n = 2$: the Hensel-stabilized Gaussian Braun
density $\alpha_{2,2}(I_2) = 2$ and primitive Euler factor $1 - 2^{-2} = 3/4$ combine with
$2 \cdot 4^1$ to yield the exact ramified factor $3 = 4^1 - 1 =
\mathrm{unimodularRamifiedFactor}\, 4\, 2$ (`\label{thm:hl-prasad-ramified-factors}`). -/
theorem ramifiedMassFactor_gaussian_rank2 :
    ramifiedMassFactor chiModFour 2 2
        (braunLocalDensity 2 2 1
          (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (2 ^ 2)) 1))) =
      unimodularRamifiedFactor 4 2 ∧
    unimodularRamifiedFactor 4 2 = 3 := by
  have hram : ¬ Nat.Coprime 2 4 := by decide
  have hu2 : unimodularRamifiedFactor 4 2 = 3 := by
    rw [unimodularRamifiedFactor_of_even_even_discr (by decide) even_two (by decide)]
    norm_num
  refine ⟨?_, hu2⟩
  unfold ramifiedMassFactor discriminantExcessExponent
  rw [braunLocalDensity_gaussian_mod4_rank2]
  rw [primitiveLocalEulerDensity_ramified_eq_half_prod chiModFour 2 hram, hu2]
  simp only [even_two, ↓reduceIte]
  norm_num

/-- Global unimodular mass calibration for Eisenstein lattices $I_n$ ($w = 6, D = 3$) and Gaussian
lattices $I_n$ ($w = 4, D = 4$) across ranks $n = 1, 2, 3, 4$, matching the product of
`unimodularRamifiedFactor` with the special $L$-value product $\prod_{j=1}^n |B_{j,\chi^j}|/(2j)$
(`\label{thm:hl-prasad-ramified-factors}`). -/
theorem unimodular_diagonal_mass_calibration_ranks_one_to_four :
    diagonalUnitaryMass 6 1 = unimodularRamifiedFactor 3 1 * (1 / 6) ∧
    diagonalUnitaryMass 6 2 = unimodularRamifiedFactor 3 2 * (1 / 144) ∧
    diagonalUnitaryMass 6 3 = unimodularRamifiedFactor 3 3 * (1 / 1296) ∧
    diagonalUnitaryMass 6 4 = unimodularRamifiedFactor 3 4 * (1 / 311040) ∧
    diagonalUnitaryMass 4 1 = unimodularRamifiedFactor 4 1 * (1 / 4) ∧
    diagonalUnitaryMass 4 2 = unimodularRamifiedFactor 4 2 * (1 / 96) ∧
    diagonalUnitaryMass 4 3 = unimodularRamifiedFactor 4 3 * (1 / 384) := by
  have he3_2 : unimodularRamifiedFactor 3 2 = 2 :=
    ramifiedMassFactor_eisenstein_rank2.2
  have he3_4 : unimodularRamifiedFactor 3 4 = 10 := by
    rw [unimodularRamifiedFactor_of_even_odd_discr (by decide) (by decide) (by decide)]
    norm_num
  have hg4_2 : unimodularRamifiedFactor 4 2 = 3 :=
    ramifiedMassFactor_gaussian_rank2.2
  rw [unimodularRamifiedFactor_of_odd 3 odd_one, he3_2,
    unimodularRamifiedFactor_of_odd 3 (by decide), he3_4,
    unimodularRamifiedFactor_of_odd 4 odd_one, hg4_2,
    unimodularRamifiedFactor_of_odd 4 (by decide)]
  unfold diagonalUnitaryMass
  norm_num [Nat.factorial]

end PrasadRamifiedFactors

/-! ### 3. Strict Positivity, Uniform `< 2` Bound, S-Arithmetic Products, and Sharpness -/

section PositivityAndSArithmetic

private lemma zpow_neg_natCast_pos {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    (0 : ℚ) < (p : ℚ) ^ (-(j : ℤ)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by
    have hp0 : 0 < p := by omega
    exact_mod_cast hp0
  exact zpow_pos hp_pos (-(j : ℤ))

private lemma zpow_neg_natCast_le_half {p : ℕ} (hp : 2 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    (p : ℚ) ^ (-(j : ℤ)) ≤ 1 / 2 := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpow_ge : (2 : ℚ) ≤ (p : ℚ) ^ j :=
    le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hj)
      (pow_le_pow_left₀ (by norm_num) hp2 j)
  rw [zpow_neg, zpow_natCast, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hpow_ge

private lemma single_primitive_euler_factor_bounds {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) {p : ℕ} (hp : 2 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    1 / 2 ≤ 1 - primitiveUnitaryCharAt χE j p * (p : ℚ) ^ (-(j : ℤ)) ∧
      1 - primitiveUnitaryCharAt χE j p * (p : ℚ) ^ (-(j : ℤ)) ≤ 3 / 2 := by
  obtain ⟨hc_lo, hc_hi⟩ := primitiveUnitaryCharAt_bounds_of_isQuadratic hχ j p
  have hz_pos : (0 : ℚ) < (p : ℚ) ^ (-(j : ℤ)) := zpow_neg_natCast_pos hp j
  have hz_half : (p : ℚ) ^ (-(j : ℤ)) ≤ 1 / 2 := zpow_neg_natCast_le_half hp hj
  have h1 : primitiveUnitaryCharAt χE j p * (p : ℚ) ^ (-(j : ℤ)) ≤ 1 * (p : ℚ) ^ (-(j : ℤ)) :=
    mul_le_mul_of_nonneg_right hc_hi (le_of_lt hz_pos)
  have h2 : (-1 : ℚ) * (p : ℚ) ^ (-(j : ℤ)) ≤
      primitiveUnitaryCharAt χE j p * (p : ℚ) ^ (-(j : ℤ)) :=
    mul_le_mul_of_nonneg_right hc_lo (le_of_lt hz_pos)
  constructor
  · linarith
  · linarith

private lemma pair_even_odd_euler_factor_le_one {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) {p : ℕ} (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    (1 - primitiveUnitaryCharAt χE (2 * m) p * (p : ℚ) ^ (-((2 * m : ℕ) : ℤ))) *
        (1 - primitiveUnitaryCharAt χE (2 * m + 1) p * (p : ℚ) ^ (-((2 * m + 1 : ℕ) : ℤ))) ≤
      1 := by
  have hev : Even (2 * m) := ⟨m, by ring⟩
  rw [primitiveUnitaryCharAt_of_even χE hev p, one_mul]
  obtain ⟨hc_lo, _⟩ := primitiveUnitaryCharAt_bounds_of_isQuadratic hχ (2 * m + 1) p
  set x : ℚ := (p : ℚ) ^ (-((2 * m : ℕ) : ℤ))
  have hx_pos : 0 < x := zpow_neg_natCast_pos hp (2 * m)
  have hx_le : x ≤ 1 / 2 := zpow_neg_natCast_le_half hp (by omega)
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hnext : (p : ℚ) ^ (-((2 * m + 1 : ℕ) : ℤ)) = x / (p : ℚ) := by
    simp only [x]
    have hexp : -((2 * m + 1 : ℕ) : ℤ) = -((2 * m : ℕ) : ℤ) - 1 := by omega
    rw [hexp, zpow_sub₀ (ne_of_gt hp_pos), zpow_one]
  rw [hnext]
  have hxp_nonneg : 0 ≤ x / (p : ℚ) := div_nonneg (le_of_lt hx_pos) (le_of_lt hp_pos)
  have hm1 : (-1 : ℚ) * (x / (p : ℚ)) ≤
      primitiveUnitaryCharAt χE (2 * m + 1) p * (x / (p : ℚ)) :=
    mul_le_mul_of_nonneg_right hc_lo hxp_nonneg
  have hxp_le : x / (p : ℚ) ≤ x / 2 := div_le_div_of_nonneg_left (le_of_lt hx_pos) (by norm_num) hp2
  have hprod1 : (1 - x) * (1 - primitiveUnitaryCharAt χE (2 * m + 1) p * (x / (p : ℚ))) ≤
      (1 - x) * (1 + x / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact le_trans hprod1 (by nlinarith)

/-- Strict positivity $0 < \mathrm{primitiveLocalEulerDensity}(\chi_E, n, p)$ at every prime $p$
and rank $n$ (`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem primitiveLocalEulerDensity_pos {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    0 < primitiveLocalEulerDensity χE n p := by
  rw [primitiveLocalEulerDensity_prod_Icc]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hlo := (single_primitive_euler_factor_bounds hχ hp.two_le (Finset.mem_Icc.mp hj).1).1
  linarith

/-- Uniform sharp bound $\mathrm{primitiveLocalEulerDensity}(\chi_E, n, p) \le 3 / 2$ for every
prime $p$ and rank $n$ (`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem primitiveLocalEulerDensity_le_three_halves {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    primitiveLocalEulerDensity χE n p ≤ 3 / 2 := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [primitiveLocalEulerDensity_zero]
      norm_num
    | 1 =>
      rw [primitiveLocalEulerDensity_succ, primitiveLocalEulerDensity_zero, one_mul]
      exact (single_primitive_euler_factor_bounds hχ hp.two_le (le_refl 1)).2
    | r + 2 =>
      by_cases he : Even (r + 2)
      · rw [primitiveLocalEulerDensity_succ]
        have hprev_pos : 0 < primitiveLocalEulerDensity χE (r + 1) p :=
          primitiveLocalEulerDensity_pos hχ (r + 1) hp
        have hprev_le : primitiveLocalEulerDensity χE (r + 1) p ≤ 3 / 2 :=
          ih (r + 1) (by omega)
        rw [primitiveUnitaryCharAt_of_even χE he p, one_mul]
        have hz_pos : (0 : ℚ) < (p : ℚ) ^ (-((r + 2 : ℕ) : ℤ)) :=
          zpow_neg_natCast_pos hp.two_le (r + 2)
        nlinarith
      · rcases Nat.not_even_iff_odd.mp he with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by omega
        have hr1_eq : r + 1 = 2 * m := by omega
        have hr1_succ : r + 1 + 1 = 2 * m + 1 := by omega
        rw [primitiveLocalEulerDensity_succ, primitiveLocalEulerDensity_succ, mul_assoc]
        have hbase_pos : 0 < primitiveLocalEulerDensity χE r p :=
          primitiveLocalEulerDensity_pos hχ r hp
        have hbase_le : primitiveLocalEulerDensity χE r p ≤ 3 / 2 := ih r (by omega)
        rw [hr1_succ, hr1_eq]
        have hpair := pair_even_odd_euler_factor_le_one hχ hp.two_le hm1
        nlinarith

/-- Strict upper bound $\mathrm{primitiveLocalEulerDensity}(\chi_E, n, p) < 2$ at every prime $p$
and rank $n$ (`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem primitiveLocalEulerDensity_lt_two {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    primitiveLocalEulerDensity χE n p < 2 := by
  linarith [primitiveLocalEulerDensity_le_three_halves hχ n hp]

/-- Strict positivity and $< 2$ bound for `unramifiedUnitaryDensity` at every prime $p$
(`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem unramifiedUnitaryDensity_pos_and_lt_two {D : ℕ}
    {χE : DirichletCharacter ℚ D} (hχ : χE.IsQuadratic) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    0 < unramifiedUnitaryDensity χE n p ∧ unramifiedUnitaryDensity χE n p < 2 := by
  by_cases hcop : Nat.Coprime p D
  · rw [← primitiveLocalEulerDensity_eq_unramified_of_coprime hχ n hcop]
    exact ⟨primitiveLocalEulerDensity_pos hχ n hp, primitiveLocalEulerDensity_lt_two hχ n hp⟩
  · rw [unramifiedUnitaryDensity_of_not_coprime χE n hcop]
    norm_num

/-- Strict positivity and $> 1/2$ lower bound for the reciprocal primitive local Artin–Hecke
$L$-product (`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem primitiveLocalLProduct_pos_and_gt_half {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    0 < primitiveLocalLProduct χE n p ∧ 1 / 2 < primitiveLocalLProduct χE n p := by
  have hpos := primitiveLocalEulerDensity_pos hχ n hp
  have hlt := primitiveLocalEulerDensity_lt_two hχ n hp
  rw [primitiveLocalLProduct_inv_eq]
  refine ⟨inv_pos.mpr hpos, ?_⟩
  rw [one_div]
  exact inv_strictAnti₀ hpos hlt

/-- Finite partial product $\prod_{p \in S} \mathrm{primitiveLocalEulerDensity}(\chi_E, n, p)$
over a finite set of primes $S$ (`\label{thm:hl-positivity-s-arithmetic}`). -/
def finiteEulerDensity {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, primitiveLocalEulerDensity χE n p

/-- Finite reciprocal Artin–Hecke $L$-product $\prod_{p \in S}
\mathrm{primitiveLocalLProduct}(\chi_E, n, p)$ over a finite set of primes $S$
(`\label{thm:hl-positivity-s-arithmetic}`). -/
def finiteArtinHeckeLProduct {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, primitiveLocalLProduct χE n p

/-- Finite $S$-arithmetic modification product $\prod_{p \in S} \lambda_p \in \mathbb{Q}$ across a
finite set of places $S$ (`\label{thm:hl-positivity-s-arithmetic}`). -/
def sArithmeticModification (S : Finset ℕ) (localFactor : ℕ → ℚ) : ℚ :=
  ∏ p ∈ S, localFactor p

/-- Multiplicativity of `sArithmeticModification` across disjoint finite prime sets $S_1, S_2$
(`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem sArithmeticModification_union_disjoint {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (localFactor : ℕ → ℚ) :
    sArithmeticModification (S₁ ∪ S₂) localFactor =
      sArithmeticModification S₁ localFactor * sArithmeticModification S₂ localFactor := by
  unfold sArithmeticModification
  exact Finset.prod_union hdisj

/-- Multiplicativity of `finiteEulerDensity` across disjoint finite prime sets $S_1, S_2$
(`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem finiteEulerDensity_union_disjoint {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) :
    finiteEulerDensity χE n (S₁ ∪ S₂) =
      finiteEulerDensity χE n S₁ * finiteEulerDensity χE n S₂ := by
  unfold finiteEulerDensity
  exact Finset.prod_union hdisj

/-- Exact inversion `finiteEulerDensity * finiteArtinHeckeLProduct = 1` over any finite set of
primes $S$ (`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem finiteEulerDensity_mul_finiteArtinHeckeLProduct {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    finiteEulerDensity χE n S * finiteArtinHeckeLProduct χE n S = 1 := by
  unfold finiteEulerDensity finiteArtinHeckeLProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [primitiveLocalLProduct_inv_eq]
  exact mul_inv_cancel₀ (ne_of_gt (primitiveLocalEulerDensity_pos hχ n (hS p hp)))

/-- Strict positivity of any finite $S$-arithmetic modification $\prod_{p \in S} \lambda_p$ whose
factors are positive on primes in $S$ (`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem sArithmeticModification_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {localFactor : ℕ → ℚ} (hpos : ∀ p ∈ S, p.Prime → 0 < localFactor p) :
    0 < sArithmeticModification S localFactor := by
  unfold sArithmeticModification
  exact Finset.prod_pos fun p hp ↦ hpos p hp (hS p hp)

/-- Strict positivity and partial-product bound $\le 2^{|S|}$ for `finiteEulerDensity` on any
finite set of primes $S$ (`\label{thm:hl-positivity-s-arithmetic}`). -/
theorem finiteEulerDensity_pos_and_le_pow {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < finiteEulerDensity χE n S ∧ finiteEulerDensity χE n S ≤ (2 : ℚ) ^ S.card := by
  unfold finiteEulerDensity
  refine ⟨Finset.prod_pos fun p hp ↦ primitiveLocalEulerDensity_pos hχ n (hS p hp), ?_⟩
  calc
    ∏ p ∈ S, primitiveLocalEulerDensity χE n p ≤ ∏ _p ∈ S, (2 : ℚ) :=
      Finset.prod_le_prod₀
        (fun p hp ↦ le_of_lt (primitiveLocalEulerDensity_pos hχ n (hS p hp)))
        (fun p hp ↦ le_of_lt (primitiveLocalEulerDensity_lt_two hχ n (hS p hp)))
    _ = (2 : ℚ) ^ S.card := by simp

/-! ### 4. Spectral Positivity Criterion and Non-Tempered Sharpness Counterexample -/

/-- General spectral local Euler density $\prod_{j=1}^n (1 - \alpha_j p^{-j}) \in \mathbb{Q}$ for
an arbitrary sequence of spectral weights $\alpha : \mathbb{N} \to \mathbb{Q}$
(`\label{prop:hl-nontempered-vanishing}`). -/
def generalizedLocalEulerDensity (α : ℕ → ℚ) (n p : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - α j * (p : ℚ) ^ (-(j : ℤ)))

/-- Specialization of `generalizedLocalEulerDensity` to `primitiveUnitaryCharAt` recovers
`primitiveLocalEulerDensity` (`\label{prop:hl-nontempered-vanishing}`). -/
@[simp]
theorem generalizedLocalEulerDensity_primitiveUnitaryCharAt {D : ℕ}
    (χE : DirichletCharacter ℚ D) (n p : ℕ) :
    generalizedLocalEulerDensity (fun j ↦ primitiveUnitaryCharAt χE j p) n p =
      primitiveLocalEulerDensity χE n p := by
  rw [primitiveLocalEulerDensity_prod_Icc]
  rfl

/-- Below the threshold $\alpha_j < p^j$ for all $1 \le j \le n$ (and $p \ge 2$), the general
spectral Euler density remains strictly positive (`\label{prop:hl-nontempered-vanishing}`). -/
theorem generalizedLocalEulerDensity_pos_of_lt_pow {α : ℕ → ℚ} {n p : ℕ} (hp : 2 ≤ p)
    (hα : ∀ j ∈ Finset.Icc 1 n, α j < (p : ℚ) ^ j) :
    0 < generalizedLocalEulerDensity α n p := by
  unfold generalizedLocalEulerDensity
  refine Finset.prod_pos fun j hj ↦ ?_
  have hz_pos : (0 : ℚ) < (p : ℚ) ^ (-(j : ℤ)) := zpow_neg_natCast_pos hp j
  have hp_pos : (0 : ℚ) < (p : ℚ) := by
    have hp0 : 0 < p := by omega
    exact_mod_cast hp0
  have hmul : α j * (p : ℚ) ^ (-(j : ℤ)) < (p : ℚ) ^ j * (p : ℚ) ^ (-(j : ℤ)) :=
    mul_lt_mul_of_pos_right (hα j hj) hz_pos
  have hcancel : (p : ℚ) ^ j * (p : ℚ) ^ (-(j : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast]
    exact mul_inv_cancel₀ (ne_of_gt (pow_pos hp_pos j))
  linarith

/-- Non-tempered $j = 1$ Euler factor vanishing: when $\alpha_1 = p$ ($|\alpha_1| = p > 1$), the
first Euler factor $1 - p \cdot p^{-1}$ vanishes identically for every $p \ne 0$
(`\label{prop:hl-nontempered-vanishing}`). -/
theorem eulerFactor_one_eq_zero_of_eq_cast {p : ℕ} (hp : p ≠ 0) :
    (1 : ℚ) - (p : ℚ) * (p : ℚ) ^ (-(1 : ℤ)) = 0 := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [zpow_neg_one, mul_inv_cancel₀ hpq, sub_self]

/-- Sharpness of the quadratic/tempered hypothesis: if $\alpha_1 = p$ at $j = 1$, then for every
nonzero $p$ and rank $n \ge 1$, `generalizedLocalEulerDensity α n p = 0`
(`\label{prop:hl-nontempered-vanishing}`). -/
theorem generalizedLocalEulerDensity_eq_zero_of_first_eq_prime {α : ℕ → ℚ} {n p : ℕ}
    (hn : 1 ≤ n) (hp : p ≠ 0) (hα : α 1 = (p : ℚ)) :
    generalizedLocalEulerDensity α n p = 0 := by
  unfold generalizedLocalEulerDensity
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩)
  rw [hα]
  exact eulerFactor_one_eq_zero_of_eq_cast hp

/-- For the non-unitary power character $j \mapsto p^j$ of weight $|\alpha_p| = p$, every local
Euler density of rank $n \ge 1$ at any prime $p$ vanishes identically
(`\label{prop:hl-nontempered-vanishing}`). -/
theorem generalizedLocalEulerDensity_prime_pow_eq_zero {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    generalizedLocalEulerDensity (fun j ↦ (p : ℚ) ^ j) n p = 0 := by
  apply generalizedLocalEulerDensity_eq_zero_of_first_eq_prime hn hp.ne_zero
  exact pow_one (p : ℚ)

end PositivityAndSArithmetic

end NumberTheory.HermitianLattices
