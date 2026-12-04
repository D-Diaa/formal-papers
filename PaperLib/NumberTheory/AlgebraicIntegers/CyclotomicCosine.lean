module

public import PaperLib.NumberTheory.AlgebraicIntegers.RealWeil
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.NumberTheory.AlgebraicIntegers.JoukowskyWeil
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect

/-!
# Real Cyclotomic Polynomials and Lehmer's Cosine Degree Theorem

At base parameter $q = 1$, the Joukowsky substitution $x = z + z^{-1}$ maps primitive $m$-th roots
of unity $\zeta = e^{2\pi i k / m}$ ($m > 2$, $\gcd(k, m) = 1$) to the real algebraic integers
$2 \cos(2\pi k / m) \in [-2, 2]$. Applying the Chebyshev real-Weil descent operator
`Polynomial.realWeilDescentPoly 1 (m.totient / 2)` to `Polynomial.cyclotomic m ℤ` defines the $m$-th
real cyclotomic polynomial $\Psi_m(X) \in \mathbb{Z}[X]$ (`RealCyclotomic.realCyclotomic`).

This module establishes:
1. The integer extension `RealCyclotomic.intTotient` ($\varphi(n) = \varphi(|n|)$) of Euler's
   totient function.
2. Boundary evaluations (`m ≤ 2`), $1$-reciprocal and $1$-Weil structure of `cyclotomic m ℤ` for
   `2 < m`, the Joukowsky lift identity `weilLiftPoly 1 (m.totient / 2) (realCyclotomic m) =
   cyclotomic m ℤ`, monicity, exact degree `m.totient / 2 > 0`, real $1$-Weil structure, Joukowsky
   factorization `Φ_m(z) = z ^ (m.totient / 2) * Ψ_m(z + z⁻¹)`, and injectivity of `realCyclotomic`
   on `{m | 2 < m}`.
3. Irreducibility of `realCyclotomic m` over `ℤ` and `ℚ` for `2 < m` (Niven, Lemma 3.8), together
   with explicit closed forms at levels `m ∈ {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17}`.
4. Lehmer's minimal-polynomial and algebraic-degree theorems
   (`RealCyclotomic.minpoly_two_mul_cos_two_pi_mul_div`,
   `RealCyclotomic.minpoly_int_two_mul_cos_two_pi_mul_div`,
   `RealCyclotomic.natDegree_minpoly_cos_two_pi_mul_div`,
   `RealCyclotomic.natDegree_minpoly_cos_two_pi_mul_div_int`)
   and the canonical reduced-fraction totient divisibility bridge
   `RealCyclotomic.exists_coprime_Icc_two_mul_cos_rat_mul_pi` for arbitrary `r : ℚ`.

## Main declarations

- `RealCyclotomic.intTotient`, `RealCyclotomic.intTotient_def`: Euler's totient function extended
  to integers via `Int.natAbs`.
- `RealCyclotomic.realCyclotomic`, `RealCyclotomic.realCyclotomic_def`: the $m$-th real
  cyclotomic polynomial $\Psi_m(X) = \Delta_{1, \lfloor \varphi(m)/2 \rfloor}(\Phi_m)(X) \in
  \mathbb{Z}[X]$.
- `RealCyclotomic.isQReciprocalPoly_cyclotomic`, `RealCyclotomic.isWeilPolynomial_cyclotomic`,
  `RealCyclotomic.weilLiftPoly_realCyclotomic`,
  `RealCyclotomic.eq_realCyclotomic_of_weilLiftPoly_eq`,
  `RealCyclotomic.monic_realCyclotomic`, `RealCyclotomic.natDegree_realCyclotomic`,
  `RealCyclotomic.isRealWeilPolynomial_realCyclotomic`: Weil-polynomial descent and Joukowsky
  properties of `realCyclotomic m` for `2 < m`.
- `RealCyclotomic.aeval_cyclotomic_eq_pow_mul_aeval_realCyclotomic_of_mul_eq_one`,
  `RealCyclotomic.aeval_cyclotomic_eq_pow_mul_aeval_realCyclotomic`,
  `RealCyclotomic.realCyclotomic_inj_of_two_lt`: Joukowsky evaluation identities and level
  injectivity.
- `RealCyclotomic.irreducible_realCyclotomic`, `RealCyclotomic.irreducible_map_realCyclotomic_rat`:
  irreducibility of $\Psi_m$ over `ℤ` and `ℚ` for `2 < m`.
- `RealCyclotomic.realCyclotomic_three`, `RealCyclotomic.realCyclotomic_four`,
  `RealCyclotomic.realCyclotomic_five`, `RealCyclotomic.realCyclotomic_six`,
  `RealCyclotomic.realCyclotomic_seven`, `RealCyclotomic.realCyclotomic_eight`,
  `RealCyclotomic.realCyclotomic_nine`, `RealCyclotomic.realCyclotomic_ten`,
  `RealCyclotomic.realCyclotomic_eleven`, `RealCyclotomic.realCyclotomic_twelve`,
  `RealCyclotomic.realCyclotomic_fifteen`, `RealCyclotomic.realCyclotomic_seventeen`: explicit
  closed forms.
- `RealCyclotomic.aeval_two_mul_cos_two_pi_mul_div_realCyclotomic`,
  `RealCyclotomic.minpoly_int_two_mul_cos_two_pi_mul_div`,
  `RealCyclotomic.minpoly_two_mul_cos_two_pi_mul_div`,
  `RealCyclotomic.minpoly_two_mul_cos_two_pi_div`,
  `RealCyclotomic.natDegree_minpoly_two_mul_cos_two_pi_mul_div`,
  `RealCyclotomic.natDegree_minpoly_ratCast_mul`,
  `RealCyclotomic.natDegree_minpoly_cos_two_pi_mul_div`,
  `RealCyclotomic.isAlgebraic_cos_two_pi_mul_div_int`,
  `RealCyclotomic.natDegree_minpoly_cos_two_pi_mul_div_int`,
  `RealCyclotomic.exists_coprime_Icc_two_mul_cos_rat_mul_pi`: Lehmer's cosine minimal-polynomial
  and degree theorems over `ℤ` and `ℚ`.
-/

@[expose] public section

namespace RealCyclotomic

open Polynomial
open scoped BigOperators

section IntTotient

/-- Euler's totient function extended to integers via `n.natAbs.totient`. -/
def intTotient (n : ℤ) : ℕ := n.natAbs.totient

/-- Definitional unfolding of `RealCyclotomic.intTotient` via `Int.natAbs` and `Nat.totient`. -/
lemma intTotient_def (n : ℤ) : intTotient n = n.natAbs.totient := rfl

@[simp, grind =]
lemma intTotient_natCast (n : ℕ) : intTotient (n : ℤ) = n.totient := rfl

@[simp, grind =]
lemma intTotient_neg (n : ℤ) : intTotient (-n) = intTotient n := by
  simp [intTotient_def]

@[simp, grind =]
lemma intTotient_zero : intTotient (0 : ℤ) = 0 := rfl

@[simp, grind =]
lemma intTotient_one : intTotient (1 : ℤ) = 1 := rfl

end IntTotient

section RealCyclotomicPoly

/-- The $m$-th real cyclotomic polynomial $\Psi_m(X) \in \mathbb{Z}[X]$, defined by applying the
Chebyshev real-Weil descent operator `Polynomial.realWeilDescentPoly` at base parameter $q = 1$ and
formal genus $\lfloor \varphi(m) / 2 \rfloor$ to the $m$-th cyclotomic polynomial
$\Phi_m(X) \in \mathbb{Z}[X]$. -/
noncomputable def realCyclotomic (m : ℕ) : ℤ[X] :=
  realWeilDescentPoly 1 (m.totient / 2) (cyclotomic m ℤ)

/-- Definitional unfolding of `RealCyclotomic.realCyclotomic` via
`Polynomial.realWeilDescentPoly`. -/
lemma realCyclotomic_def (m : ℕ) :
    realCyclotomic m = realWeilDescentPoly 1 (m.totient / 2) (cyclotomic m ℤ) := rfl

/-- At level $m = 0$, $\Psi_0(X) = 1$. -/
@[simp, grind =]
theorem realCyclotomic_zero : realCyclotomic 0 = 1 := by
  rw [realCyclotomic_def, Nat.totient_zero, Nat.zero_div, cyclotomic_zero,
    realWeilDescentPoly_def, realWeilDescentStep_zero, AddMonoidAlgebra.coeff_one_zero, map_one]

/-- At level $m = 1$, $\Psi_1(X) = -1$. -/
@[simp, grind =]
theorem realCyclotomic_one : realCyclotomic 1 = -1 := by
  rw [realCyclotomic_def, Nat.totient_one, show 1 / 2 = 0 from rfl, cyclotomic_one,
    realWeilDescentPoly_def, realWeilDescentStep_zero, coeff_sub, coeff_X_zero,
    AddMonoidAlgebra.coeff_one_zero, zero_sub, map_neg, map_one]

/-- At level $m = 2$, $\Psi_2(X) = 1$. -/
@[simp, grind =]
theorem realCyclotomic_two : realCyclotomic 2 = 1 := by
  rw [realCyclotomic_def, Nat.totient_two, show 1 / 2 = 0 from rfl, cyclotomic_two,
    realWeilDescentPoly_def, realWeilDescentStep_zero, coeff_add, coeff_X_zero,
    AddMonoidAlgebra.coeff_one_zero, zero_add, map_one]

/-- Sharpness witness for `m > 2` in `Polynomial.irreducible_realCyclotomic`: at the boundary level
`m = 2`, `realCyclotomic 2 = 1` is a unit and hence not irreducible in `ℤ[X]`. -/
theorem not_irreducible_realCyclotomic_two : ¬ Irreducible (realCyclotomic 2) := by
  rw [realCyclotomic_two]
  exact not_irreducible_one

private lemma two_mul_totient_div_two {m : ℕ} (hm : 2 < m) :
    2 * (m.totient / 2) = m.totient := by
  obtain ⟨k, hk⟩ := Nat.totient_even hm
  omega

private lemma totient_div_two_pos {m : ℕ} (hm : 2 < m) :
    0 < m.totient / 2 := by
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨k, hk⟩ := Nat.totient_even hm
  omega

/-- For every integer $m > 2$, the $m$-th cyclotomic polynomial $\Phi_m(X) \in \mathbb{Z}[X]$ is a
monic $1$-reciprocal polynomial of genus $\varphi(m) / 2$. -/
theorem isQReciprocalPoly_cyclotomic {m : ℕ} (hm : 2 < m) :
    (cyclotomic m ℤ).IsQReciprocalPoly 1 (m.totient / 2) := by
  have hdeg : (cyclotomic m ℤ).natDegree = 2 * (m.totient / 2) := by
    rw [natDegree_cyclotomic, two_mul_totient_div_two hm]
  rw [isQReciprocalPoly_iff]
  refine ⟨cyclotomic.monic m ℤ, hdeg, ?_⟩
  rw [← reflect_two_mul_eq_reciprocalWeilPoly_one (m.totient / 2) hdeg.le,
    two_mul_totient_div_two hm, reflect_cyclotomic (by omega : m ≠ 1), one_pow, map_one, one_mul]

/-- For every integer $m > 2$, the $m$-th cyclotomic polynomial $\Phi_m(X) \in \mathbb{Z}[X]$ is a
$1$-Weil polynomial of genus $\varphi(m) / 2$. -/
theorem isWeilPolynomial_cyclotomic {m : ℕ} (hm : 2 < m) :
    (cyclotomic m ℤ).IsWeilPolynomial 1 (m.totient / 2) := by
  rw [isWeilPolynomial_iff_norm]
  refine ⟨Nat.one_pos, isQReciprocalPoly_cyclotomic hm, fun z hz ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := cyclotomic.dvd_X_pow_sub_one m ℤ
  have hpow_sub : aeval z (X ^ m - 1 : ℤ[X]) = 0 := by
    rw [hQ, map_mul, hz, zero_mul]
  have hpow : z ^ m = 1 := sub_eq_zero.mp (by simpa using hpow_sub)
  rw [Nat.cast_one, Real.sqrt_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow (by omega)

/-- For every integer $m > 2$, lifting `realCyclotomic m` via `weilLiftPoly 1 (m.totient / 2)`
recovers `cyclotomic m ℤ`. -/
theorem weilLiftPoly_realCyclotomic {m : ℕ} (hm : 2 < m) :
    weilLiftPoly 1 (m.totient / 2) (realCyclotomic m) = cyclotomic m ℤ := by
  rw [realCyclotomic_def]
  exact weilLiftPoly_realWeilDescentPoly Nat.one_pos (isQReciprocalPoly_cyclotomic hm)

/-- Uniqueness characterization of `realCyclotomic m` at arbitrary level $m \in \mathbb{N}$: if
$h \in \mathbb{Z}[X]$ has degree at most $\lfloor \varphi(m) / 2 \rfloor$ and Joukowsky--Weil lift
equal to $\Phi_m$, then $h = \Psi_m$. -/
theorem eq_realCyclotomic_of_weilLiftPoly_eq_of_le {m : ℕ} {h : ℤ[X]}
    (hdeg : h.natDegree ≤ m.totient / 2)
    (hlift : weilLiftPoly 1 (m.totient / 2) h = cyclotomic m ℤ) :
    h = realCyclotomic m := by
  rw [realCyclotomic_def, ← hlift, realWeilDescentPoly_weilLiftPoly 1 (m.totient / 2) hdeg]

/-- Uniqueness characterization of `realCyclotomic m` ($m > 2$): if $h \in \mathbb{Z}[X]$ has degree
at most $\varphi(m) / 2$ and Joukowsky--Weil lift equal to $\Phi_m$, then $h = \Psi_m$. -/
theorem eq_realCyclotomic_of_weilLiftPoly_eq {m : ℕ} (hm : 2 < m) {h : ℤ[X]}
    (hdeg : h.natDegree ≤ m.totient / 2)
    (hlift : weilLiftPoly 1 (m.totient / 2) h = cyclotomic m ℤ) :
    h = realCyclotomic m :=
  eq_of_weilLiftPoly_eq 1 (m.totient / 2) hdeg (natDegree_realWeilDescentPoly_le 1 _ _)
    (hlift.trans (weilLiftPoly_realCyclotomic hm).symm)

/-- For every integer $m > 2$, `realCyclotomic m` is monic. -/
theorem monic_realCyclotomic {m : ℕ} (hm : 2 < m) :
    (realCyclotomic m).Monic := by
  rw [realCyclotomic_def]
  exact monic_realWeilDescentPoly Nat.one_pos (isQReciprocalPoly_cyclotomic hm)

/-- For every integer $m > 2$, `realCyclotomic m` has natural degree $\varphi(m) / 2$. -/
theorem natDegree_realCyclotomic {m : ℕ} (hm : 2 < m) :
    (realCyclotomic m).natDegree = m.totient / 2 := by
  rw [realCyclotomic_def]
  exact natDegree_realWeilDescentPoly Nat.one_pos (isQReciprocalPoly_cyclotomic hm)

/-- For every integer $m > 2$, `realCyclotomic m` has strictly positive degree. -/
theorem natDegree_realCyclotomic_pos {m : ℕ} (hm : 2 < m) :
    0 < (realCyclotomic m).natDegree := by
  rw [natDegree_realCyclotomic hm]
  exact totient_div_two_pos hm

/-- For every integer $m > 2$, `realCyclotomic m` is a real $1$-Weil polynomial of genus
$\varphi(m) / 2$ (monic of degree $\varphi(m) / 2$ with all complex roots real in $[-2, 2]$). -/
theorem isRealWeilPolynomial_realCyclotomic {m : ℕ} (hm : 2 < m) :
    (realCyclotomic m).IsRealWeilPolynomial 1 (m.totient / 2) := by
  rw [realCyclotomic_def]
  exact (isWeilPolynomial_cyclotomic hm).isRealWeilPolynomial_realWeilDescentPoly

/-- Joukowsky evaluation identity over any commutative ring $A$: for $m > 2$ and $z, w \in A$
satisfying $z w = 1$, $\Phi_m(z) = z^{\varphi(m) / 2} \Psi_m(z + w)$. -/
theorem aeval_cyclotomic_eq_pow_mul_aeval_realCyclotomic_of_mul_eq_one {m : ℕ} (hm : 2 < m)
    {A : Type*} [CommRing A] {z w : A} (hzw : z * w = 1) :
    aeval z (cyclotomic m ℤ) = z ^ (m.totient / 2) * aeval (z + w) (realCyclotomic m) := by
  rw [← weilLiftPoly_realCyclotomic hm]
  exact aeval_weilLiftPoly_of_mul_eq 1 (m.totient / 2) (natDegree_realCyclotomic hm).le
    (by simpa using hzw)

/-- Joukowsky evaluation identity over any field $K$: for $m > 2$ and $z \in K^\times$,
$\Phi_m(z) = z^{\varphi(m) / 2} \Psi_m(z + z^{-1})$. -/
theorem aeval_cyclotomic_eq_pow_mul_aeval_realCyclotomic {m : ℕ} (hm : 2 < m)
    {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    aeval z (cyclotomic m ℤ) = z ^ (m.totient / 2) * aeval (z + z⁻¹) (realCyclotomic m) :=
  aeval_cyclotomic_eq_pow_mul_aeval_realCyclotomic_of_mul_eq_one hm (mul_inv_cancel₀ hz)

/-- Division-form Joukowsky evaluation identity over any field $K$: for $m > 2$ and
$z \in K^\times$, $\Phi_m(z) = z^{\varphi(m) / 2} \Psi_m(z + 1 / z)$. -/
theorem aeval_cyclotomic_eq_pow_mul_aeval_realCyclotomic_one_div {m : ℕ} (hm : 2 < m)
    {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    aeval z (cyclotomic m ℤ) = z ^ (m.totient / 2) * aeval (z + 1 / z) (realCyclotomic m) := by
  simpa only [one_div] using aeval_cyclotomic_eq_pow_mul_aeval_realCyclotomic hm hz

/-- Injectivity of `RealCyclotomic.realCyclotomic` on levels $m > 2$: for $m_1, m_2 > 2$,
$\Psi_{m_1} = \Psi_{m_2}$ if and only if $m_1 = m_2$. -/
theorem realCyclotomic_inj_of_two_lt {m₁ m₂ : ℕ} (hm₁ : 2 < m₁) (hm₂ : 2 < m₂) :
    realCyclotomic m₁ = realCyclotomic m₂ ↔ m₁ = m₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hg : m₁.totient / 2 = m₂.totient / 2 := by
    rw [← natDegree_realCyclotomic hm₁, ← natDegree_realCyclotomic hm₂, heq]
  have hcyc : cyclotomic m₁ ℤ = cyclotomic m₂ ℤ := by
    rw [← weilLiftPoly_realCyclotomic hm₁, ← weilLiftPoly_realCyclotomic hm₂, heq, hg]
  have hcyc_c : cyclotomic m₁ ℂ = cyclotomic m₂ ℂ := by
    rw [← map_cyclotomic_int m₁ ℂ, ← map_cyclotomic_int m₂ ℂ, hcyc]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m₁)
  have hζ₁ : IsPrimitiveRoot ζ m₁ := Complex.isPrimitiveRoot_exp m₁ (by omega)
  have hroot : IsRoot (cyclotomic m₂ ℂ) ζ := hcyc_c ▸ hζ₁.isRoot_cyclotomic (by omega)
  have : NeZero m₂ := ⟨by omega⟩
  have hζ₂ : IsPrimitiveRoot ζ m₂ := (isRoot_cyclotomic_iff (R := ℂ)).mp hroot
  exact hζ₁.unique hζ₂

private lemma exists_monic_factors_of_monic_eq_mul {P a b : ℤ[X]} (hP : P.Monic) (hab : P = a * b) :
    ∃ a' b' : ℤ[X], a'.Monic ∧ b'.Monic ∧ P = a' * b' ∧
      (IsUnit a' → IsUnit a) ∧ (IsUnit b' → IsUnit b) := by
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hab, hP.leadingCoeff]
  have hua : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one b.leadingCoeff hlc
  rcases Int.isUnit_iff.mp hua with ha1 | ha_neg1
  · have hb1 : b.leadingCoeff = 1 := by rw [ha1, one_mul] at hlc; exact hlc
    exact ⟨a, b, ha1, hb1, hab, id, id⟩
  · have hb_neg1 : b.leadingCoeff = -1 := by
      rw [ha_neg1, neg_one_mul, neg_eq_iff_eq_neg] at hlc
      exact hlc
    have ha'_mon : (-a).Monic := by rw [Monic, leadingCoeff_neg, ha_neg1, neg_neg]
    have hb'_mon : (-b).Monic := by rw [Monic, leadingCoeff_neg, hb_neg1, neg_neg]
    exact ⟨-a, -b, ha'_mon, hb'_mon, by rw [neg_mul_neg, ← hab],
      fun hu ↦ by simpa only [neg_neg] using hu.neg,
      fun hu ↦ by simpa only [neg_neg] using hu.neg⟩

/-- **Niven's irreducibility theorem** (Lemma 3.8): for every integer $m > 2$, the real cyclotomic
polynomial `realCyclotomic m` is irreducible in `ℤ[X]`. -/
theorem irreducible_realCyclotomic {m : ℕ} (hm : 2 < m) :
    Irreducible (realCyclotomic m) := by
  have hmon := monic_realCyclotomic hm
  have hpos := natDegree_realCyclotomic_pos hm
  have hnot_unit : ¬ IsUnit (realCyclotomic m) := fun hu ↦ by
    have hd0 := natDegree_eq_zero_of_isUnit hu
    omega
  refine irreducible_iff.mpr ⟨hnot_unit, fun a b hab ↦ ?_⟩
  obtain ⟨a', b', ha'_mon, hb'_mon, hab', hua, hub⟩ :=
    exists_monic_factors_of_monic_eq_mul hmon hab
  set g₁ := a'.natDegree
  set g₂ := b'.natDegree
  have hg_sum : m.totient / 2 = g₁ + g₂ := by
    rw [← natDegree_realCyclotomic hm, hab', ha'_mon.natDegree_mul hb'_mon]
  have hlift_mul : cyclotomic m ℤ = weilLiftPoly 1 g₁ a' * weilLiftPoly 1 g₂ b' := by
    rw [← weilLiftPoly_realCyclotomic hm, hg_sum, hab', weilLiftPoly_mul 1 le_rfl le_rfl]
  rcases (cyclotomic.irreducible (by omega : 0 < m)).isUnit_or_isUnit hlift_mul with hu₁ | hu₂
  · have hd₁ := natDegree_eq_zero_of_isUnit hu₁
    rw [natDegree_weilLiftPoly 1 ha'_mon rfl] at hd₁
    have hg₁ : a'.natDegree = 0 := by omega
    exact Or.inl (hua ((eq_one_of_monic_natDegree_zero ha'_mon hg₁) ▸ isUnit_one))
  · have hd₂ := natDegree_eq_zero_of_isUnit hu₂
    rw [natDegree_weilLiftPoly 1 hb'_mon rfl] at hd₂
    have hg₂ : b'.natDegree = 0 := by omega
    exact Or.inr (hub ((eq_one_of_monic_natDegree_zero hb'_mon hg₂) ▸ isUnit_one))

/-- For every integer $m > 2$, the rational cast `(realCyclotomic m).map (algebraMap ℤ ℚ)` is
irreducible in `ℚ[X]`. -/
theorem irreducible_map_realCyclotomic_rat {m : ℕ} (hm : 2 < m) :
    Irreducible ((realCyclotomic m).map (algebraMap ℤ ℚ)) := by
  rw [algebraMap_int_eq]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_realCyclotomic hm).isPrimitive).mp (irreducible_realCyclotomic hm)

section ExplicitLowLevel

private lemma weilLiftPoly_add_local (q g : ℕ) (h₁ h₂ : ℤ[X]) :
    weilLiftPoly q g (h₁ + h₂) = weilLiftPoly q g h₁ + weilLiftPoly q g h₂ := by
  simp only [weilLiftPoly_def, coeff_add, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma weilLiftPoly_sub_local (q g : ℕ) (h₁ h₂ : ℤ[X]) :
    weilLiftPoly q g (h₁ - h₂) = weilLiftPoly q g h₁ - weilLiftPoly q g h₂ := by
  simp only [weilLiftPoly_def, coeff_sub, map_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma weilLiftPoly_C_mul_X_pow_local (q g : ℕ) (c : ℤ) {k : ℕ} (hk : k ≤ g) :
    weilLiftPoly q g (C c * X ^ k) = C c * (X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k) := by
  rw [weilLiftPoly_def, Finset.sum_eq_single k]
  · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
  · intro j _ hjk
    rw [coeff_C_mul, coeff_X_pow]
    simp [hjk]
  · exact fun hk_not ↦ (hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

private lemma weilLiftPoly_X_pow_local (q g : ℕ) {k : ℕ} (hk : k ≤ g) :
    weilLiftPoly q g (X ^ k) = (X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k) := by
  simpa using weilLiftPoly_C_mul_X_pow_local q g 1 hk

private lemma weilLiftPoly_X_local (q : ℕ) {g : ℕ} (hg : 1 ≤ g) :
    weilLiftPoly q g X = (X ^ 2 + C (q : ℤ)) * X ^ (g - 1) := by
  simpa using weilLiftPoly_X_pow_local q g hg

private lemma weilLiftPoly_C_local (q g : ℕ) (c : ℤ) :
    weilLiftPoly q g (C c) = C c * X ^ g := by
  simpa using weilLiftPoly_C_mul_X_pow_local q g c (Nat.zero_le g)

private lemma weilLiftPoly_one_local (q g : ℕ) :
    weilLiftPoly q g 1 = X ^ g := by
  simpa using weilLiftPoly_C_local q g 1

private lemma realCyclotomic_eq_of_lift {m g : ℕ} (hg : m.totient / 2 = g)
    {h : ℤ[X]} (hdeg : h.natDegree ≤ g) (hlift : weilLiftPoly 1 g h = cyclotomic m ℤ) :
    realCyclotomic m = h := by
  subst hg
  exact (eq_realCyclotomic_of_weilLiftPoly_eq_of_le hdeg hlift).symm

private lemma cyclotomic_prime_int_eq_sum {p : ℕ} (hp : p.Prime) :
    cyclotomic p ℤ = ∑ i ∈ Finset.range p, X ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  exact cyclotomic_prime ℤ p

private lemma cyclotomic_four_int : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl,
    ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide), cyclotomic_two]
  simp only [map_add, expand_X, map_one]

/-- Explicit closed form $\Psi_3(X) = X + 1$. -/
theorem realCyclotomic_three : realCyclotomic 3 = X + 1 := by
  refine realCyclotomic_eq_of_lift (g := 1) (by decide) (by compute_degree!) ?_
  rw [cyclotomic_three, weilLiftPoly_add_local, weilLiftPoly_X_local 1 le_rfl,
    weilLiftPoly_one_local]
  simp only [Nat.cast_one, map_one, Nat.sub_self, pow_zero, mul_one, pow_one]
  ring

/-- Explicit closed form $\Psi_4(X) = X$. -/
theorem realCyclotomic_four : realCyclotomic 4 = X := by
  refine realCyclotomic_eq_of_lift (g := 1) (by decide) (by compute_degree!) ?_
  rw [cyclotomic_four_int, weilLiftPoly_X_local 1 le_rfl]
  simp

/-- Explicit closed form $\Psi_5(X) = X^2 + X - 1$. -/
theorem realCyclotomic_five : realCyclotomic 5 = X ^ 2 + X - 1 := by
  refine realCyclotomic_eq_of_lift (g := 2) (by decide) (by compute_degree!) ?_
  rw [cyclotomic_five, weilLiftPoly_sub_local, weilLiftPoly_add_local,
    weilLiftPoly_X_pow_local 1 2 le_rfl, weilLiftPoly_X_local 1 (by decide),
    weilLiftPoly_one_local]
  simp only [Nat.cast_one, map_one]
  ring

/-- Explicit closed form $\Psi_6(X) = X - 1$. -/
theorem realCyclotomic_six : realCyclotomic 6 = X - 1 := by
  refine realCyclotomic_eq_of_lift (g := 1) (by decide) (by compute_degree!) ?_
  rw [cyclotomic_six, weilLiftPoly_sub_local, weilLiftPoly_X_local 1 le_rfl,
    weilLiftPoly_one_local]
  simp only [Nat.cast_one, map_one, Nat.sub_self, pow_zero, mul_one, pow_one]
  ring

/-- Explicit closed form $\Psi_7(X) = X^3 + X^2 - 2 X - 1$. -/
theorem realCyclotomic_seven : realCyclotomic 7 = X ^ 3 + X ^ 2 - 2 * X - 1 := by
  refine realCyclotomic_eq_of_lift (g := 3) (by decide) (by compute_degree!) ?_
  have h2 : (2 * X : ℤ[X]) = C 2 * X ^ 1 := by simp
  rw [cyclotomic_prime_int_eq_sum (by decide), h2, weilLiftPoly_sub_local, weilLiftPoly_sub_local,
    weilLiftPoly_add_local, weilLiftPoly_X_pow_local 1 3 le_rfl,
    weilLiftPoly_X_pow_local 1 3 (by decide), weilLiftPoly_C_mul_X_pow_local 1 3 2 (by decide),
    weilLiftPoly_one_local]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one, map_one, map_ofNat]
  ring

/-- Explicit closed form $\Psi_8(X) = X^2 - 2$. -/
theorem realCyclotomic_eight : realCyclotomic 8 = X ^ 2 - 2 := by
  refine realCyclotomic_eq_of_lift (g := 2) (by decide) (by compute_degree!) ?_
  have hcyc8 : cyclotomic 8 ℤ = X ^ 4 + 1 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl,
      ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide), cyclotomic_four_int]
    simp only [map_add, map_pow, expand_X, map_one]
    ring
  have h2 : (2 : ℤ[X]) = C 2 := by simp
  rw [hcyc8, h2, weilLiftPoly_sub_local, weilLiftPoly_X_pow_local 1 2 le_rfl,
    weilLiftPoly_C_local]
  simp only [Nat.cast_one, map_one, map_ofNat]
  ring

/-- Explicit closed form $\Psi_9(X) = X^3 - 3 X + 1$. -/
theorem realCyclotomic_nine : realCyclotomic 9 = X ^ 3 - 3 * X + 1 := by
  refine realCyclotomic_eq_of_lift (g := 3) (by decide) (by compute_degree!) ?_
  have hcyc9 : cyclotomic 9 ℤ = X ^ 6 + X ^ 3 + 1 := by
    rw [show (9 : ℕ) = 3 * 3 from rfl,
      ← cyclotomic_expand_eq_cyclotomic Nat.prime_three (by decide), cyclotomic_three]
    simp only [map_add, map_pow, expand_X, map_one]
    ring
  have h3 : (3 * X : ℤ[X]) = C 3 * X ^ 1 := by simp
  rw [hcyc9, h3, weilLiftPoly_add_local, weilLiftPoly_sub_local,
    weilLiftPoly_X_pow_local 1 3 le_rfl, weilLiftPoly_C_mul_X_pow_local 1 3 3 (by decide),
    weilLiftPoly_one_local]
  simp only [Nat.cast_one, map_one, map_ofNat]
  ring

/-- Explicit closed form $\Psi_{10}(X) = X^2 - X - 1$. -/
theorem realCyclotomic_ten : realCyclotomic 10 = X ^ 2 - X - 1 := by
  refine realCyclotomic_eq_of_lift (g := 2) (by decide) (by compute_degree!) ?_
  have hcyc10 : cyclotomic 10 ℤ = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
    have hexp := cyclotomic_expand_eq_cyclotomic_mul (p := 2) (n := 5) Nat.prime_two (by decide) ℤ
    refine mul_right_cancel₀ (cyclotomic_ne_zero 5 ℤ) ?_
    rw [show (10 : ℕ) = 2 * 5 from rfl, ← hexp, cyclotomic_five]
    simp only [map_add, map_pow, expand_X, map_one]
    ring
  rw [hcyc10, weilLiftPoly_sub_local, weilLiftPoly_sub_local,
    weilLiftPoly_X_pow_local 1 2 le_rfl, weilLiftPoly_X_local 1 (by decide),
    weilLiftPoly_one_local]
  simp only [Nat.cast_one, map_one]
  ring

/-- Explicit closed form $\Psi_{11}(X) = X^5 + X^4 - 4 X^3 - 3 X^2 + 3 X + 1$. -/
theorem realCyclotomic_eleven :
    realCyclotomic 11 = X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1 := by
  refine realCyclotomic_eq_of_lift (g := 5) (by decide) (by compute_degree!) ?_
  have hrew : (X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1 : ℤ[X]) =
      X ^ 5 + X ^ 4 - C 4 * X ^ 3 - C 3 * X ^ 2 + C 3 * X ^ 1 + 1 := by simp
  rw [cyclotomic_prime_int_eq_sum (by decide), hrew, weilLiftPoly_add_local,
    weilLiftPoly_add_local, weilLiftPoly_sub_local, weilLiftPoly_sub_local,
    weilLiftPoly_add_local, weilLiftPoly_X_pow_local 1 5 le_rfl,
    weilLiftPoly_X_pow_local 1 5 (by decide), weilLiftPoly_C_mul_X_pow_local 1 5 4 (by decide),
    weilLiftPoly_C_mul_X_pow_local 1 5 3 (by decide),
    weilLiftPoly_C_mul_X_pow_local 1 5 3 (by decide), weilLiftPoly_one_local]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one, map_one, map_ofNat]
  ring

/-- Explicit closed form $\Psi_{12}(X) = X^2 - 3$. -/
theorem realCyclotomic_twelve : realCyclotomic 12 = X ^ 2 - 3 := by
  refine realCyclotomic_eq_of_lift (g := 2) (by decide) (by compute_degree!) ?_
  have h3 : (3 : ℤ[X]) = C 3 := by simp
  rw [cyclotomic_twelve, h3, weilLiftPoly_sub_local, weilLiftPoly_X_pow_local 1 2 le_rfl,
    weilLiftPoly_C_local]
  simp only [Nat.cast_one, map_one, map_ofNat]
  ring

/-- Explicit closed form $\Psi_{15}(X) = X^4 - X^3 - 4 X^2 + 4 X + 1$. -/
theorem realCyclotomic_fifteen :
    realCyclotomic 15 = X ^ 4 - X ^ 3 - 4 * X ^ 2 + 4 * X + 1 := by
  refine realCyclotomic_eq_of_lift (g := 4) (by decide) (by compute_degree!) ?_
  have hcyc15 : cyclotomic 15 ℤ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := by
    have hexp :=
      cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 3) Nat.prime_five (by decide) ℤ
    refine mul_right_cancel₀ (cyclotomic_ne_zero 3 ℤ) ?_
    rw [show (15 : ℕ) = 5 * 3 from rfl, ← hexp, cyclotomic_three]
    simp only [map_add, map_pow, expand_X, map_one]
    ring
  have hrew : (X ^ 4 - X ^ 3 - 4 * X ^ 2 + 4 * X + 1 : ℤ[X]) =
      X ^ 4 - X ^ 3 - C 4 * X ^ 2 + C 4 * X ^ 1 + 1 := by simp
  rw [hcyc15, hrew, weilLiftPoly_add_local, weilLiftPoly_add_local, weilLiftPoly_sub_local,
    weilLiftPoly_sub_local, weilLiftPoly_X_pow_local 1 4 le_rfl,
    weilLiftPoly_X_pow_local 1 4 (by decide), weilLiftPoly_C_mul_X_pow_local 1 4 4 (by decide),
    weilLiftPoly_C_mul_X_pow_local 1 4 4 (by decide), weilLiftPoly_one_local]
  simp only [Nat.cast_one, map_one, map_ofNat]
  ring

/-- Explicit closed form
$\Psi_{17}(X) = X^8 + X^7 - 7 X^6 - 6 X^5 + 15 X^4 + 10 X^3 - 10 X^2 - 4 X + 1$. -/
theorem realCyclotomic_seventeen :
    realCyclotomic 17 =
      X ^ 8 + X ^ 7 - 7 * X ^ 6 - 6 * X ^ 5 + 15 * X ^ 4 + 10 * X ^ 3 - 10 * X ^ 2 - 4 * X + 1 := by
  refine realCyclotomic_eq_of_lift (g := 8) (by decide) (by compute_degree!) ?_
  have hrew :
      (X ^ 8 + X ^ 7 - 7 * X ^ 6 - 6 * X ^ 5 + 15 * X ^ 4 + 10 * X ^ 3 - 10 * X ^ 2 - 4 * X + 1 :
        ℤ[X]) =
      X ^ 8 + X ^ 7 - C 7 * X ^ 6 - C 6 * X ^ 5 + C 15 * X ^ 4 + C 10 * X ^ 3 - C 10 * X ^ 2 -
        C 4 * X ^ 1 + 1 := by simp
  rw [cyclotomic_prime_int_eq_sum (by decide), hrew, weilLiftPoly_add_local,
    weilLiftPoly_sub_local, weilLiftPoly_sub_local, weilLiftPoly_add_local,
    weilLiftPoly_add_local, weilLiftPoly_sub_local, weilLiftPoly_sub_local,
    weilLiftPoly_add_local, weilLiftPoly_X_pow_local 1 8 le_rfl,
    weilLiftPoly_X_pow_local 1 8 (by decide), weilLiftPoly_C_mul_X_pow_local 1 8 7 (by decide),
    weilLiftPoly_C_mul_X_pow_local 1 8 6 (by decide),
    weilLiftPoly_C_mul_X_pow_local 1 8 15 (by decide),
    weilLiftPoly_C_mul_X_pow_local 1 8 10 (by decide),
    weilLiftPoly_C_mul_X_pow_local 1 8 10 (by decide),
    weilLiftPoly_C_mul_X_pow_local 1 8 4 (by decide), weilLiftPoly_one_local]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one, map_one, map_ofNat]
  ring

end ExplicitLowLevel

end RealCyclotomicPoly

section LehmerCosineDegree

private lemma isPrimitiveRoot_exp_two_pi_mul_I_div {n : ℕ} (hn : n ≠ 0) {m : ℤ}
    (hcop : IsCoprime m (n : ℤ)) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * m * Complex.I / n)) n := by
  have hexp : (2 * Real.pi * m * Complex.I / n : ℂ) = 2 * Real.pi * Complex.I * (m / n) := by ring
  rw [hexp]
  exact Complex.isPrimitiveRoot_exp_of_isCoprime m n hn hcop

private lemma exp_add_inv_eq_two_mul_cos (θ : ℝ) :
    Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  have hinv : (Complex.exp (θ * Complex.I))⁻¹ = Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  rw [hinv, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

/-- For every integer $n > 2$ and every integer $m \in \mathbb{Z}$ coprime to $n$, the real number
$2 \cos(2\pi m / n)$ is a root of `RealCyclotomic.realCyclotomic n`. -/
theorem aeval_two_mul_cos_two_pi_mul_div_realCyclotomic {n : ℕ} (hn : 2 < n) {m : ℤ}
    (hcop : IsCoprime m (n : ℤ)) :
    aeval (2 * Real.cos (2 * Real.pi * m / n)) (realCyclotomic n) = 0 := by
  set θ : ℝ := 2 * Real.pi * m / n
  set ζ : ℂ := Complex.exp (θ * Complex.I)
  have hζ_eq : ζ = Complex.exp (2 * Real.pi * m * Complex.I / n) := by
    dsimp only [ζ, θ]
    congr 1
    push_cast
    ring
  have hζ_prim : IsPrimitiveRoot ζ n := by
    rw [hζ_eq]
    exact isPrimitiveRoot_exp_two_pi_mul_I_div (by omega) hcop
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hcyc_zero : aeval ζ (cyclotomic n ℤ) = 0 := by
    have hr := hζ_prim.isRoot_cyclotomic (by omega : 0 < n)
    rwa [IsRoot.def, ← map_cyclotomic_int n ℂ, eval_map, ← algebraMap_int_eq, ← aeval_def] at hr
  rw [aeval_cyclotomic_eq_pow_mul_aeval_realCyclotomic hn hζ_ne] at hcyc_zero
  have haeval_c : aeval (ζ + ζ⁻¹) (realCyclotomic n) = 0 :=
    (mul_eq_zero.mp hcyc_zero).resolve_left (pow_ne_zero _ hζ_ne)
  rw [exp_add_inv_eq_two_mul_cos θ] at haeval_c
  have hcoe : ((2 * Real.cos θ : ℝ) : ℂ) = algebraMap ℝ ℂ (2 * Real.cos θ) := rfl
  rw [hcoe, aeval_algebraMap_apply] at haeval_c
  exact (algebraMap ℝ ℂ).injective (by simpa using haeval_c)

/-- For every integer $n > 2$ and $m \in \mathbb{Z}$ coprime to $n$, the minimal polynomial of
$2 \cos(2\pi m / n)$ over `ℚ` is `(realCyclotomic n).map (algebraMap ℤ ℚ)`. -/
theorem minpoly_two_mul_cos_two_pi_mul_div {n : ℕ} (hn : 2 < n) {m : ℤ}
    (hcop : IsCoprime m (n : ℤ)) :
    minpoly ℚ (2 * Real.cos (2 * Real.pi * m / n)) =
      (realCyclotomic n).map (algebraMap ℤ ℚ) := by
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_map_realCyclotomic_rat hn) ?_
    ((monic_realCyclotomic hn).map (algebraMap ℤ ℚ))).symm
  rw [aeval_map_algebraMap ℚ, aeval_two_mul_cos_two_pi_mul_div_realCyclotomic hn hcop]

/-- For every integer $n > 2$ and $m \in \mathbb{Z}$ coprime to $n$, the minimal polynomial of the
algebraic integer $2 \cos(2\pi m / n)$ over `ℤ` is `realCyclotomic n`. -/
theorem minpoly_int_two_mul_cos_two_pi_mul_div {n : ℕ} (hn : 2 < n) {m : ℤ}
    (hcop : IsCoprime m (n : ℤ)) :
    minpoly ℤ (2 * Real.cos (2 * Real.pi * m / n)) = realCyclotomic n := by
  have hx : IsIntegral ℤ (2 * Real.cos (2 * Real.pi * m / n)) :=
    ⟨realCyclotomic n, monic_realCyclotomic hn,
      aeval_two_mul_cos_two_pi_mul_div_realCyclotomic hn hcop⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,
    minpoly_two_mul_cos_two_pi_mul_div hn hcop]

/-- Specialization of `Real.minpoly_two_mul_cos_two_pi_mul_div` at $m = 1$: for every integer
$n > 2$, the minimal polynomial of $2 \cos(2\pi / n)$ over `ℚ` is
`(realCyclotomic n).map (algebraMap ℤ ℚ)`. -/
theorem minpoly_two_mul_cos_two_pi_div {n : ℕ} (hn : 2 < n) :
    minpoly ℚ (2 * Real.cos (2 * Real.pi / n)) =
      (realCyclotomic n).map (algebraMap ℤ ℚ) := by
  simpa using minpoly_two_mul_cos_two_pi_mul_div hn (m := 1) isCoprime_one_left

/-- For every integer $n > 2$ and $m \in \mathbb{Z}$ coprime to $n$, the rational minimal polynomial
of $2 \cos(2\pi m / n)$ has degree $\varphi(n) / 2$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_mul_div {n : ℕ} (hn : 2 < n) {m : ℤ}
    (hcop : IsCoprime m (n : ℤ)) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * m / n))).natDegree = n.totient / 2 := by
  rw [minpoly_two_mul_cos_two_pi_mul_div hn hcop, (monic_realCyclotomic hn).natDegree_map,
    natDegree_realCyclotomic hn]

private lemma natDegree_minpoly_ratCast_mul_le {q : ℚ} (hq : q ≠ 0) (x : ℝ)
    (hx : IsIntegral ℚ x) :
    (minpoly ℚ ((q : ℝ) * x)).natDegree ≤ (minpoly ℚ x).natDegree := by
  set P : ℚ[X] := (minpoly ℚ x).comp (C q⁻¹ * X)
  have hlin_deg : (C q⁻¹ * X : ℚ[X]).natDegree = 1 :=
    natDegree_C_mul_X q⁻¹ (inv_ne_zero hq)
  have hP_deg : P.natDegree = (minpoly ℚ x).natDegree := by
    rw [natDegree_comp, hlin_deg, mul_one]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hpos := minpoly.natDegree_pos hx
    rw [← hP_deg, h0, natDegree_zero] at hpos
    omega
  have hP_aeval : aeval ((q : ℝ) * x) P = 0 := by
    have harg : aeval ((q : ℝ) * x) (C q⁻¹ * X : ℚ[X]) = x := by
      have hq_ne : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
      simp only [map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_inv]
      field_simp [hq_ne]
    rw [aeval_comp, harg, minpoly.aeval]
  exact hP_deg ▸ natDegree_le_of_dvd (minpoly.dvd ℚ ((q : ℝ) * x) hP_aeval) hP_ne

/-- Nonzero rational scaling preserves the degree of the rational minimal polynomial of any real
number $x \in \mathbb{R}$. -/
theorem natDegree_minpoly_ratCast_mul {q : ℚ} (hq : q ≠ 0) (x : ℝ) :
    (minpoly ℚ ((q : ℝ) * x)).natDegree = (minpoly ℚ x).natDegree := by
  have hq_ne : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  by_cases hx : IsIntegral ℚ x
  · have hqx : IsIntegral ℚ ((q : ℝ) * x) := by
      have hq_alg : (q : ℝ) = algebraMap ℚ ℝ q := rfl
      rw [hq_alg]
      exact (isIntegral_algebraMap (x := q)).mul hx
    refine le_antisymm (natDegree_minpoly_ratCast_mul_le hq x hx) ?_
    have hinv := natDegree_minpoly_ratCast_mul_le (inv_ne_zero hq) ((q : ℝ) * x) hqx
    have hcancel : ((q⁻¹ : ℚ) : ℝ) * ((q : ℝ) * x) = x := by
      push_cast
      field_simp [hq_ne]
    rwa [hcancel] at hinv
  · have hqx : ¬ IsIntegral ℚ ((q : ℝ) * x) := fun h ↦ hx <| by
      have hinv_alg : ((q⁻¹ : ℚ) : ℝ) = algebraMap ℚ ℝ q⁻¹ := rfl
      have hprod := (isIntegral_algebraMap (A := ℝ) (x := q⁻¹)).mul h
      rw [← hinv_alg] at hprod
      have hcancel : ((q⁻¹ : ℚ) : ℝ) * ((q : ℝ) * x) = x := by
        push_cast
        field_simp [hq_ne]
      rwa [hcancel] at hprod
    rw [minpoly.eq_zero hx, minpoly.eq_zero hqx]

/-- **Lehmer's cosine degree theorem** (natural-denominator form): for every integer $n > 2$ and
every integer $m \in \mathbb{Z}$ coprime to $n$, $\cos(2\pi m / n)$ has algebraic degree
$\varphi(n) / 2$ over `ℚ`. -/
theorem natDegree_minpoly_cos_two_pi_mul_div {n : ℕ} (hn : 2 < n) {m : ℤ}
    (hcop : IsCoprime m (n : ℤ)) :
    (minpoly ℚ (Real.cos (2 * Real.pi * m / n))).natDegree = n.totient / 2 := by
  have h2 : (((2 : ℚ) : ℝ) * Real.cos (2 * Real.pi * m / n)) =
      2 * Real.cos (2 * Real.pi * m / n) := by norm_num
  rw [← natDegree_minpoly_ratCast_mul (q := 2) (by norm_num), h2,
    natDegree_minpoly_two_mul_cos_two_pi_mul_div hn hcop]

/-- **Lehmer's cosine degree theorem** (integer-denominator form): for coprime integers
$m, n \in \mathbb{Z}$ with $n > 2$, $\cos(2\pi m / n)$ has algebraic degree $\varphi(n) / 2$ over
`ℚ`. -/
theorem natDegree_minpoly_cos_two_pi_mul_div_int {m n : ℤ} (hn : 2 < n) (hcop : IsCoprime m n) :
    (minpoly ℚ (Real.cos (2 * Real.pi * m / n))).natDegree = intTotient n / 2 := by
  set k : ℕ := n.natAbs
  have hkn : (k : ℤ) = n := Int.natAbs_of_nonneg (by omega)
  have hk : 2 < k := by omega
  have hkn_real : (n : ℝ) = (k : ℝ) := by exact_mod_cast hkn.symm
  rw [intTotient_def, hkn_real]
  exact natDegree_minpoly_cos_two_pi_mul_div hk (hkn.symm ▸ hcop)

/-- For coprime integers $m, n \in \mathbb{Z}$ with $n > 2$, $\cos(2\pi m / n)$ is algebraic over
`ℚ`. -/
theorem isAlgebraic_cos_two_pi_mul_div_int {m n : ℤ} (hn : 2 < n) (hcop : IsCoprime m n) :
    IsAlgebraic ℚ (Real.cos (2 * Real.pi * m / n)) := by
  have hdeg := natDegree_minpoly_cos_two_pi_mul_div_int hn hcop
  have hk : 2 < n.natAbs := by omega
  have hpos : 0 < intTotient n / 2 := by
    rw [intTotient_def]
    have ht := Nat.totient_pos.mpr (by omega : 0 < n.natAbs)
    obtain ⟨c, hc⟩ := Nat.totient_even hk
    omega
  have hne : minpoly ℚ (Real.cos (2 * Real.pi * m / n)) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  exact (minpoly.ne_zero_iff.mp hne).isAlgebraic

/-- Canonical reduced-fraction and totient-divisibility representation for $2 \cos(r \pi)$
($r \in \mathbb{Q}$): there exist $n \ge 1$ and $m \in \{1, \dots, n\}$ coprime to $n$ such that
$2 \cos(r \pi) = 2 \cos(2\pi m / n)$, the rational minimal-polynomial degree equals
$\varphi(n) / 2$ if $n > 2$ and $1$ otherwise, and
$\varphi(n) \mid 2 \deg_{\mathbb{Q}}(2 \cos(r \pi))$. -/
theorem exists_coprime_Icc_two_mul_cos_rat_mul_pi (r : ℚ) :
    ∃ n : ℕ, ∃ m ∈ Finset.Icc 1 n,
      1 ≤ n ∧ m.Coprime n ∧
      2 * Real.cos ((r : ℝ) * Real.pi) = 2 * Real.cos (2 * Real.pi * (m : ℝ) / n) ∧
      (minpoly ℚ (2 * Real.cos ((r : ℝ) * Real.pi))).natDegree =
        (if 2 < n then n.totient / 2 else 1) ∧
      n.totient ∣ 2 * (minpoly ℚ (2 * Real.cos ((r : ℝ) * Real.pi))).natDegree := by
  set s : ℚ := r / 2
  set n : ℕ := s.den
  set a : ℤ := s.num
  have hn_pos : 1 ≤ n := s.den_pos
  have hcop_an : IsCoprime a (n : ℤ) := Int.isCoprime_iff_nat_coprime.mpr s.reduced
  have hr_arg : (r : ℝ) * Real.pi = 2 * Real.pi * (a : ℝ) / n := by
    have hr2 : (r : ℝ) = 2 * (s : ℝ) := by
      dsimp only [s]
      push_cast
      ring
    rw [hr2, Rat.cast_def]
    ring
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · have hn_eq1 : n = 1 := hn1.symm
    refine ⟨1, 1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, le_rfl, Nat.coprime_one_left 1, ?_, ?_, ?_⟩
    · rw [hr_arg, hn_eq1, Nat.cast_one, mul_one, div_one, div_one]
      have ha_eq : 2 * Real.pi * (a : ℝ) = (a : ℝ) * (2 * Real.pi) := by ring
      rw [ha_eq, Real.cos_int_mul_two_pi, mul_one, Real.cos_two_pi, mul_one]
    · rw [hr_arg, hn_eq1, Nat.cast_one, div_one]
      have hval : 2 * Real.cos (2 * Real.pi * (a : ℝ)) = algebraMap ℚ ℝ 2 := by
        rw [show 2 * Real.pi * (a : ℝ) = (a : ℝ) * (2 * Real.pi) by ring,
          Real.cos_int_mul_two_pi]
        norm_num
      rw [hval, minpoly.eq_X_sub_C, natDegree_X_sub_C]
      simp
    · rw [Nat.totient_one]
      exact one_dvd _
  · have hn_int_pos : (0 : ℤ) < (n : ℤ) := by omega
    set rem : ℤ := a % (n : ℤ) with hrem_def
    have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg a (by omega)
    have hrem_lt : rem < (n : ℤ) := Int.emod_lt_of_pos a hn_int_pos
    have ha_decomp_int : a = rem + (n : ℤ) * (a / (n : ℤ)) := by
      have hdiv := Int.mul_ediv_add_emod a (n : ℤ)
      rw [hrem_def]
      linarith
    have hcop_rem : IsCoprime rem (n : ℤ) := by
      rcases hcop_an with ⟨u, v, huv⟩
      exact ⟨u, u * (a / (n : ℤ)) + v, by linear_combination huv - u * ha_decomp_int⟩
    have hrem_ne_zero : rem ≠ 0 := by
      intro h0
      rw [h0] at hcop_rem
      have hu : IsUnit (n : ℤ) := isCoprime_zero_left.mp hcop_rem
      rcases Int.isUnit_iff.mp hu with h | h <;> omega
    set m : ℕ := rem.toNat
    have hm_coe : (m : ℤ) = rem := Int.toNat_of_nonneg hrem_nonneg
    have hm_ge : 1 ≤ m := by omega
    have hm_lt : m < n := by omega
    have hm_cop : m.Coprime n := Nat.isCoprime_iff_coprime.mp (hm_coe.symm ▸ hcop_rem)
    have hcos_eq : 2 * Real.cos ((r : ℝ) * Real.pi) =
        2 * Real.cos (2 * Real.pi * (m : ℝ) / n) := by
      rw [hr_arg]
      congr 1
      have ha_decomp : (a : ℝ) = (m : ℝ) + (n : ℝ) * ((a / (n : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (hm_coe ▸ ha_decomp_int : a = (m : ℤ) + (n : ℤ) * (a / (n : ℤ)))
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hangle : 2 * Real.pi * (a : ℝ) / n =
          2 * Real.pi * (m : ℝ) / n + ((a / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [ha_decomp]
        field_simp [hn_ne]
      rw [hangle, Real.cos_add_int_mul_two_pi]
    have hdeg_eq : (minpoly ℚ (2 * Real.cos ((r : ℝ) * Real.pi))).natDegree =
        (if 2 < n then n.totient / 2 else 1) := by
      rw [hcos_eq]
      rcases eq_or_lt_of_le (show 2 ≤ n by omega) with hn_eq2 | hn_gt2
      · have hn2_eq : n = 2 := hn_eq2.symm
        have hm1 : m = 1 := by omega
        rw [hn2_eq, hm1]
        have hval : 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (2 : ℕ)) =
            algebraMap ℚ ℝ (-2) := by
          push_cast
          rw [show 2 * Real.pi * 1 / 2 = Real.pi by ring, Real.cos_pi]
          norm_num
        rw [hval, minpoly.eq_X_sub_C, natDegree_X_sub_C]
        simp
      · simp only [hn_gt2, ↓reduceIte]
        have hm_cast : (m : ℝ) = ((m : ℤ) : ℝ) := by norm_cast
        rw [hm_cast]
        exact natDegree_minpoly_two_mul_cos_two_pi_mul_div hn_gt2 hm_cop.isCoprime
    refine ⟨n, m, Finset.mem_Icc.mpr ⟨hm_ge, hm_lt.le⟩, hn_pos, hm_cop, hcos_eq, hdeg_eq, ?_⟩
    rw [hdeg_eq]
    split_ifs with hn_gt2
    · obtain ⟨c, hc⟩ := Nat.totient_even hn_gt2
      have hmul : 2 * (n.totient / 2) = n.totient := by omega
      rw [hmul]
    · have hn2_eq : n = 2 := by omega
      rw [hn2_eq, Nat.totient_two]
      exact one_dvd _

end LehmerCosineDegree

end RealCyclotomic
