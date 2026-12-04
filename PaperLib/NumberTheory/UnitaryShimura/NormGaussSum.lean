module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

/-!
# Quadratic-Norm and Diagonal Hermitian Lattice Gauss Sums

This module formalizes the binary quadratic-norm Gauss sums $G_D(a, c)$ and diagonal hermitian
lattice Gauss sums $G_{D, u}(a, c) = \prod_i G_D(a u_i, c)$ for self-dual hermitian lattices over
imaginary quadratic rings $\mathcal{O}_k = \mathbb{Z}[(1 + \sqrt{-D})/2]$ of odd squarefree
discriminant $-D$ ($D \equiv 3 \pmod 4$), with norm form
$Q_D(x, y) = x^2 + xy + \frac{1 + D}{4}\,y^2$.

## Main declarations

* `UnitaryShimura.quadNormForm`, `UnitaryShimura.oddGaussEpsilon`,
  `UnitaryShimura.quadNormGaussSum`: norm form $Q_D$, odd fourth-root sign $\varepsilon_r$, and
  quadratic-norm Gauss sum $G_D(a, c)$.
* `UnitaryShimura.sum_stdAddChar_mul_sq_prime`: prime-modulus quadratic Gauss sum evaluation in
  terms of `oddGaussEpsilon`.
* `UnitaryShimura.quadNormGaussSum_mul_pow`, `UnitaryShimura.quadNormGaussSum_of_eq`,
  `UnitaryShimura.quadNormGaussSum_of_not_dvd`, `UnitaryShimura.quadNormGaussSum_of_dvd`,
  `UnitaryShimura.quadNormGaussSum_of_dvd_cpow`: prime-power evaluation of $G_D(a, p^\nu)$ for all
  primes $p$ (odd $p$ and $p = 2$, $p \nmid D$ and $p \mid D$).
* `UnitaryShimura.diagHermitianGaussSum`, `UnitaryShimura.diagHermitianGaussSum_eq_sum`,
  `UnitaryShimura.diagLocalInv`, `UnitaryShimura.diagHermitianGaussSum_of_eq`,
  `UnitaryShimura.diagHermitianGaussSum_of_not_dvd`,
  `UnitaryShimura.diagHermitianGaussSum_of_dvd`: diagonal hermitian Gauss sums and prime-power
  laws, together with concrete witnesses for $D = 3$ and $p \in \{2, 3, 5\}$.
-/

public section

namespace UnitaryShimura

open Complex Finset
open scoped Real

/-! ### Quadratic norm form, odd Gauss sign, and quadratic-norm Gauss sum -/

section BasicDefs

/-- The binary quadratic norm form $Q_D(x, y) = x^2 + xy + \lfloor (1 + D)/4 \rfloor y^2$ over
$\mathbb{Z}$, matching the norm of $\mathcal{O}_k = \mathbb{Z}[(1 + \sqrt{-D})/2]$ when
$D \equiv 3 \pmod 4$. -/
def quadNormForm (D : ℕ) (x y : ℤ) : ℤ := x ^ 2 + x * y + ((1 + (D : ℤ)) / 4) * y ^ 2

/-- Defining formula for `UnitaryShimura.quadNormForm`. -/
theorem quadNormForm_def (D : ℕ) (x y : ℤ) :
    quadNormForm D x y = x ^ 2 + x * y + ((1 + (D : ℤ)) / 4) * y ^ 2 := by rfl

/-- At `(0, 0)`, `quadNormForm D 0 0 = 0`. -/
@[simp, grind =]
theorem quadNormForm_zero (D : ℕ) : quadNormForm D 0 0 = 0 := by simp [quadNormForm_def]

/-- `quadNormForm D x y` is well-defined modulo `c`. -/
theorem quadNormForm_cast_zmod (D c : ℕ) (x y : ℤ) :
    ((quadNormForm D x y : ℤ) : ZMod c) = (x : ZMod c) ^ 2 + (x : ZMod c) * (y : ZMod c) +
      ((((1 + (D : ℤ)) / 4 : ℤ) : ZMod c)) * (y : ZMod c) ^ 2 := by simp [quadNormForm_def]

/-- Congruence invariance of `quadNormForm` modulo `c`. -/
theorem quadNormForm_modEq (D c : ℕ) {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ ≡ x₂ [ZMOD c])
    (hy : y₁ ≡ y₂ [ZMOD c]) : quadNormForm D x₁ y₁ ≡ quadNormForm D x₂ y₂ [ZMOD c] := by
  rw [← ZMod.intCast_eq_intCast_iff] at hx hy ⊢; simp only [quadNormForm_cast_zmod, hx, hy]

/-- For $D \equiv 3 \pmod 4$, $4\,Q_D(x, y) = (2x + y)^2 + D\,y^2$. -/
theorem four_mul_quadNormForm {D : ℕ} (hD : D % 4 = 3) (x y : ℤ) :
    4 * quadNormForm D x y = (2 * x + y) ^ 2 + (D : ℤ) * y ^ 2 := by
  rw [quadNormForm_def]; linear_combination y ^ 2 * (by omega : 4 * ((1 + (D : ℤ)) / 4) = 1 + D)

/-- The odd-integer fourth-root Gauss sign $\varepsilon_r$: $1$ when $r \equiv 1 \pmod 4$ and
$i$ otherwise. -/
noncomputable def oddGaussEpsilon (r : ℕ) : ℂ := if r % 4 = 1 then 1 else Complex.I

/-- Defining formula for `UnitaryShimura.oddGaussEpsilon`. -/
theorem oddGaussEpsilon_def (r : ℕ) :
    oddGaussEpsilon r = if r % 4 = 1 then 1 else Complex.I := by rfl

/-- For `r % 4 = 1`, `oddGaussEpsilon r = 1`. -/
@[simp, grind =]
theorem oddGaussEpsilon_of_mod_four_eq_one {r : ℕ} (hr : r % 4 = 1) : oddGaussEpsilon r = 1 :=
  ite_eq_left hr

/-- For `r % 4 = 3`, `oddGaussEpsilon r = Complex.I`. -/
@[simp, grind =]
theorem oddGaussEpsilon_of_mod_four_eq_three {r : ℕ} (hr : r % 4 = 3) :
    oddGaussEpsilon r = Complex.I := ite_eq_right (by omega)

/-- For every `r : ℕ`, `oddGaussEpsilon r ≠ 0`. -/
@[simp]
theorem oddGaussEpsilon_ne_zero (r : ℕ) : oddGaussEpsilon r ≠ 0 := by
  rw [oddGaussEpsilon_def]; split_ifs <;> [exact one_ne_zero; exact I_ne_zero]

/-- For every `r : ℕ`, `oddGaussEpsilon r ^ 2 = if r % 4 = 1 then 1 else -1`. -/
@[simp, grind =]
theorem oddGaussEpsilon_sq (r : ℕ) : oddGaussEpsilon r ^ 2 = if r % 4 = 1 then 1 else -1 := by
  rw [oddGaussEpsilon_def]; split_ifs <;> [simp; exact I_sq]

/-- For an odd prime `p`, `oddGaussEpsilon p ^ 2 = (legendreSym p (-1) : ℂ)`. -/
theorem oddGaussEpsilon_sq_eq_legendreSym_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    oddGaussEpsilon p ^ 2 = (legendreSym p (-1) : ℂ) := by
  rw [oddGaussEpsilon_sq, legendreSym.at_neg_one hp]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)) with
    h1 | h3
  · rw [ite_eq_left h1, ZMod.χ₄_nat_one_mod_four h1, Int.cast_one]
  · rw [ite_eq_right (by omega), ZMod.χ₄_nat_three_mod_four h3, Int.cast_neg, Int.cast_one]

/-- The quadratic-norm Gauss sum
$G_D(a, c) = \sum_{x, y \in \mathbb{Z}/c\mathbb{Z}} e(a\,Q_D(x, y) / c)$ (and $0$ at $c = 0$). -/
noncomputable def quadNormGaussSum (D : ℕ) (a : ℤ) (c : ℕ) : ℂ :=
  if hc : c = 0 then 0 else have : NeZero c := ⟨hc⟩
    ∑ x : ZMod c, ∑ y : ZMod c,
      (ZMod.stdAddChar ((a * quadNormForm D x.val y.val : ℤ) : ZMod c) : ℂ)

/-- Defining double sum formula for `UnitaryShimura.quadNormGaussSum` at a nonzero modulus `c`. -/
theorem quadNormGaussSum_def (D : ℕ) (a : ℤ) (c : ℕ) [NeZero c] :
    quadNormGaussSum D a c = ∑ x : ZMod c, ∑ y : ZMod c,
      (ZMod.stdAddChar ((a * quadNormForm D x.val y.val : ℤ) : ZMod c) : ℂ) := by
  simp [quadNormGaussSum, NeZero.ne c]

/-- At modulus `c = 0`, `quadNormGaussSum D a 0 = 0`. -/
@[simp, grind =]
theorem quadNormGaussSum_zero_right (D : ℕ) (a : ℤ) : quadNormGaussSum D a 0 = 0 := by
  simp [quadNormGaussSum]

/-- At modulus `c = 1`, `quadNormGaussSum D a 1 = 1`. -/
@[simp, grind =]
theorem quadNormGaussSum_one_right (D : ℕ) (a : ℤ) : quadNormGaussSum D a 1 = 1 := by
  rw [quadNormGaussSum_def]
  simp [show ∀ z : ZMod 1, (ZMod.stdAddChar z : ℂ) = 1 from
    fun z ↦ by rw [Subsingleton.elim z 0, AddChar.map_zero_eq_one]]

/-- At `a = 0`, `quadNormGaussSum D 0 c = (c : ℂ) ^ 2`. -/
@[simp, grind =]
theorem quadNormGaussSum_zero_left (D c : ℕ) : quadNormGaussSum D 0 c = (c : ℂ) ^ 2 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have : NeZero c := ⟨hc⟩; rw [quadNormGaussSum_def]; simp [ZMod.card, sq]

/-- `quadNormGaussSum D a c` depends on `a` only modulo `c`. -/
theorem quadNormGaussSum_congr_left (D : ℕ) {a₁ a₂ : ℤ} (c : ℕ) (h : a₁ ≡ a₂ [ZMOD c]) :
    quadNormGaussSum D a₁ c = quadNormGaussSum D a₂ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have : NeZero c := ⟨hc⟩
    rw [quadNormGaussSum_def, quadNormGaussSum_def]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
      simp only [Int.cast_mul, (ZMod.intCast_eq_intCast_iff a₁ a₂ c).mpr h]

/-- Intrinsic `ZMod c` polynomial expression for `quadNormGaussSum D a c`. -/
theorem quadNormGaussSum_eq_sum_zmod (D : ℕ) (a : ℤ) (c : ℕ) [NeZero c] :
    quadNormGaussSum D a c = ∑ x : ZMod c, ∑ y : ZMod c,
      (ZMod.stdAddChar ((a : ZMod c) *
        (x ^ 2 + x * y + (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c) * y ^ 2)) : ℂ) := by
  rw [quadNormGaussSum_def]; refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [Int.cast_mul, quadNormForm_cast_zmod]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

end BasicDefs

/-! ### Prime-power evaluation of the quadratic-norm Gauss sum -/

section QuadNormGaussPrimePow

private noncomputable def pureQuadSum (a : ℤ) (c : ℕ) : ℂ :=
  ∑ r ∈ range c, Complex.exp (2 * π * I * (a : ℂ) * (r : ℂ) ^ 2 / (c : ℂ))

private lemma pureQuadSum_eq_zmod (a : ℤ) (c : ℕ) [NeZero c] :
    pureQuadSum a c = ∑ x : ZMod c, (ZMod.stdAddChar ((a : ZMod c) * x ^ 2) : ℂ) := by
  rw [pureQuadSum, ← ZMod.sum_val_eq_sum_range]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show (a : ZMod c) * x ^ 2 = ((a * (x.val : ℤ) ^ 2 : ℤ) : ZMod c) by simp,
    ZMod.stdAddChar_coe]; congr 1; push_cast; ring

private lemma quadNormGaussSum_mul_all (D : ℕ) (a : ℤ) {g c : ℕ} (hg : g ≠ 0) (hc : c ≠ 0) :
    quadNormGaussSum D ((g : ℤ) * a) (g * c) = (g : ℂ) ^ 2 * quadNormGaussSum D a c := by
  have : NeZero g := ⟨hg⟩; have : NeZero c := ⟨hc⟩; have : NeZero (g * c) := ⟨mul_ne_zero hg hc⟩
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hcast (x y : ZMod (g * c)) :
      (ZMod.stdAddChar ((((g : ℤ) * a) * quadNormForm D x.val y.val : ℤ) : ZMod (g * c)) : ℂ) =
        (ZMod.stdAddChar ((a * quadNormForm D ((x.val : ZMod c).val) ((y.val : ZMod c).val) : ℤ) :
          ZMod c) : ℂ) := by
    have hq : ((a * quadNormForm D x.val y.val : ℤ) : ZMod c) =
        ((a * quadNormForm D (x.val : ZMod c).val (y.val : ZMod c).val : ℤ) : ZMod c) := by
      simp only [Int.cast_mul, quadNormForm_cast_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hq, mul_assoc, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1; push_cast; field_simp
  rw [quadNormGaussSum_def, quadNormGaussSum_def]; simp_rw [hcast]
  have hdvd : c ∣ g * c := dvd_mul_left c g
  have hdiv : g * c / c = g := Nat.mul_div_cancel g (Nat.pos_of_ne_zero hc)
  have hinner (x : ZMod (g * c)) : ∑ y : ZMod (g * c), (ZMod.stdAddChar
        ((a * quadNormForm D (x.val : ZMod c).val (y.val : ZMod c).val : ℤ) : ZMod c) : ℂ) =
      (g : ℂ) * ∑ y : ZMod c,
        (ZMod.stdAddChar ((a * quadNormForm D (x.val : ZMod c).val y.val : ℤ) : ZMod c) : ℂ) := by
    simpa [hdiv, nsmul_eq_mul] using ZMod.sum_comp_natCast_val hdvd (fun y : ZMod c ↦
      (ZMod.stdAddChar ((a * quadNormForm D (x.val : ZMod c).val y.val : ℤ) : ZMod c) : ℂ))
  simp_rw [hinner, ← mul_sum]
  have houter := ZMod.sum_comp_natCast_val hdvd (fun x : ZMod c ↦
    ∑ y : ZMod c, (ZMod.stdAddChar ((a * quadNormForm D x.val y.val : ℤ) : ZMod c) : ℂ))
  rw [hdiv, nsmul_eq_mul] at houter; rw [houter]; ring

/-- **Prime-power scaling** of `quadNormGaussSum`:
$G_D(p^\alpha a', p^\nu) = p^{2\alpha} G_D(a', p^{\nu - \alpha})$ for $\alpha \le \nu$. -/
theorem quadNormGaussSum_mul_pow (D : ℕ) {p : ℕ} [Fact p.Prime] {ν α : ℕ} (hα : α ≤ ν) (a' : ℤ) :
    quadNormGaussSum D ((p : ℤ) ^ α * a') (p ^ ν) =
      (p : ℂ) ^ (2 * α) * quadNormGaussSum D a' (p ^ (ν - α)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [show p ^ ν = p ^ α * p ^ (ν - α) by rw [← pow_add, Nat.add_sub_cancel' hα], ← Nat.cast_pow,
    quadNormGaussSum_mul_all D a' (pow_ne_zero α hp) (pow_ne_zero (ν - α) hp)]
  push_cast; rw [← pow_mul, mul_comm α 2]

/-- **Trivial prime-power case ($\alpha = \nu$)**: $G_D(p^\nu a', p^\nu) = p^{2\nu}$. -/
theorem quadNormGaussSum_of_eq (D : ℕ) {p : ℕ} [Fact p.Prime] (ν : ℕ) (a' : ℤ) :
    quadNormGaussSum D ((p : ℤ) ^ ν * a') (p ^ ν) = (p : ℂ) ^ (2 * ν) := by
  rw [quadNormGaussSum_mul_pow D le_rfl a', Nat.sub_self, pow_zero, quadNormGaussSum_one_right,
    mul_one]

private lemma pureQuadSum_one_odd {c : ℕ} (hc : Odd c) :
    pureQuadSum 1 c = oddGaussEpsilon c * (Real.sqrt c : ℂ) := by
  rw [show pureQuadSum 1 c = ∑ r ∈ range c, Complex.exp (2 * π * I * (r : ℂ) ^ 2 / c) from
      sum_congr rfl fun r _ ↦ by simp,
    TauCeti.sum_range_cexp_two_pi_I_sq_div c,
    show (-I) ^ c = (-I) ^ (c % 4) by
      conv_lhs => rw [← Nat.div_add_mod c 4]
      rw [pow_add, pow_mul, show (-I) ^ 4 = 1 by ring_nf; rw [I_pow_four], one_pow, one_mul]]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hc) with h1 | h3
  · rw [h1, oddGaussEpsilon_of_mod_four_eq_one h1, pow_one,
      show (1 + I) / 2 * (1 + -I) = 1 by
        have : (1 + I) * (1 + -I) = 2 := by ring_nf; rw [I_sq]; ring
        linear_combination this / 2, one_mul]
  · rw [h3, oddGaussEpsilon_of_mod_four_eq_three h3,
      show (-I) ^ 3 = I by rw [show (-I) ^ 3 = -(I ^ 2 * I) by ring, I_sq]; ring,
      show (1 + I) / 2 * (1 + I) = I by
        have : (1 + I) * (1 + I) = 2 * I := by ring_nf; rw [I_sq]; ring
        linear_combination this / 2]

/-- Prime-modulus quadratic Gauss sum evaluation: for an odd prime `p` and `a ∈ ℤ` with
`(a : ZMod p) ≠ 0`, $\sum_{x \in \mathbb{Z}/p\mathbb{Z}} e(a x^2 / p) =
\varepsilon_p \sqrt{p} \left(\frac{a}{p}\right)$. -/
theorem sum_stdAddChar_mul_sq_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    ∑ x : ZMod p, (ZMod.stdAddChar ((a : ZMod p) * x ^ 2) : ℂ) =
      oddGaussEpsilon p * (Real.sqrt p : ℂ) * (legendreSym p a : ℂ) := by
  rw [TauCeti.sum_addChar_mul_sq (by rwa [ZMod.ringChar_zmod_n]) (ZMod.isPrimitive_stdAddChar p) ha,
    show ∑ x : ZMod p, (ZMod.stdAddChar (x ^ 2) : ℂ) = pureQuadSum 1 p by
      rw [pureQuadSum_eq_zmod]; simp,
    pureQuadSum_one_odd ((Fact.out : p.Prime).odd_of_ne_two hp),
    show quadraticChar (ZMod p) (a : ZMod p) = legendreSym p a from rfl]; ring

private lemma zmod_ne_zero_of_isCoprime {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : IsCoprime a (p : ℤ)) : (a : ZMod p) ≠ 0 := fun h0 ↦ by
  have hunit : IsUnit (p : ℤ) :=
    ha.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0) (dvd_refl _)
  exact (Fact.out : p.Prime).ne_one (by rcases Int.isUnit_iff.mp hunit with h | h <;> omega)

private lemma pureQuadSum_prime_pow_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : IsCoprime a (p : ℤ)) (m : ℕ) :
    pureQuadSum a (p ^ m) = if m % 2 = 0 then (p : ℂ) ^ (m / 2)
      else oddGaussEpsilon p * (p : ℂ) ^ (m / 2) * (Real.sqrt p : ℂ) * (legendreSym p a : ℂ) := by
  have hp_prime : p.Prime := Fact.out; have hp_odd : Odd p := hp_prime.odd_of_ne_two hp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [pureQuadSum]
    · rw [pow_one, ite_eq_right (by omega : 1 % 2 ≠ 0), show 1 / 2 = 0 from rfl, pow_zero, mul_one,
        pureQuadSum_eq_zmod]
      exact sum_stdAddChar_mul_sq_prime hp (zmod_ne_zero_of_isCoprime ha)
    · have hpk0 : ((p ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp_prime.ne_zero)
      have hdiv (y : ℕ) : ((2 * a * (y : ℤ) : ℤ) : ZMod p) = 0 ↔ p ∣ y := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h2p : IsCoprime (2 : ℤ) (p : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          exact_mod_cast (Nat.coprime_two_left.mpr hp_odd).gcd_eq_one
        exact ⟨fun h ↦ Int.natCast_dvd_natCast.mp
          (ha.symm.dvd_of_dvd_mul_left (h2p.symm.dvd_of_dvd_mul_left (by rwa [← mul_assoc]))),
          fun h ↦ dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) _⟩
      have hstep : pureQuadSum a (p ^ (k + 2)) = (p : ℂ) * pureQuadSum a (p ^ k) := by
        rw [pureQuadSum, pureQuadSum, show p ^ (k + 2) = (p ^ k * p) * p by ring,
          Finset.sum_range_mul_eq_sum_sum _ (p ^ k * p) p, sum_comm]
        have hinner (y : ℕ) : ∑ z ∈ range p, Complex.exp (2 * π * I * (a : ℂ) *
              ((p ^ k * p * z + y : ℕ) : ℂ) ^ 2 / ((p ^ k * p * p : ℕ) : ℂ)) =
            if p ∣ y then (p : ℂ) * Complex.exp (2 * π * I * (a : ℂ) * (y : ℂ) ^ 2 /
              ((p ^ k * p * p : ℕ) : ℂ)) else 0 := by
          have ht (z : ℕ) : Complex.exp (2 * π * I * (a : ℂ) *
                ((p ^ k * p * z + y : ℕ) : ℂ) ^ 2 / ((p ^ k * p * p : ℕ) : ℂ)) =
              Complex.exp (2 * π * I * (a : ℂ) * (y : ℂ) ^ 2 / ((p ^ k * p * p : ℕ) : ℂ)) *
                (ZMod.stdAddChar ((z : ZMod p) * ((2 * a * (y : ℤ) : ℤ) : ZMod p)) : ℂ) := by
            rw [show (z : ZMod p) * ((2 * a * (y : ℤ) : ℤ) : ZMod p) =
                (((z : ℤ) * (2 * a * (y : ℤ)) : ℤ) : ZMod p) by push_cast; rfl,
              ZMod.stdAddChar_coe, ← Complex.exp_add,
              ← mul_one (Complex.exp (2 * π * I * (a : ℂ) * ((p ^ k * p * z + y : ℕ) : ℂ) ^ 2 /
                ((p ^ k * p * p : ℕ) : ℂ))),
              ← Complex.exp_int_mul_two_pi_mul_I (-(a * (p ^ k : ℕ) * (z : ℤ) ^ 2)),
              ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
          simp_rw [ht, ← mul_sum]
          rw [← ZMod.sum_val_eq_sum_range (fun z : ℕ ↦
            (ZMod.stdAddChar ((z : ZMod p) * ((2 * a * (y : ℤ) : ℤ) : ZMod p)) : ℂ))]
          simp_rw [ZMod.natCast_zmod_val]
          rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
          by_cases hy : p ∣ y
          · rw [ite_eq_left ((hdiv y).mpr hy), ite_eq_left hy, mul_comm]
          · rw [ite_eq_right (mt (hdiv y).mp hy), ite_eq_right hy, Nat.cast_zero, mul_zero]
        rw [sum_congr rfl fun y _ ↦ hinner y,
          show range (p ^ k * p) = range (p * p ^ k) by rw [mul_comm],
          Finset.sum_range_mul_eq_sum_sum _ p (p ^ k)]
        have houter (w : ℕ) : ∑ r ∈ range p, (if p ∣ p * w + r then (p : ℂ) *
              Complex.exp (2 * π * I * (a : ℂ) * ((p * w + r : ℕ) : ℂ) ^ 2 /
                ((p ^ k * p * p : ℕ) : ℂ)) else 0) =
            (p : ℂ) * Complex.exp (2 * π * I * (a : ℂ) * (w : ℂ) ^ 2 / ((p ^ k : ℕ) : ℂ)) := by
          rw [sum_eq_single 0 (fun r hr hr0 ↦ ite_eq_right fun h ↦ absurd
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) ((Nat.dvd_add_right (dvd_mul_right p w)).mp h))
            (not_le.mpr (mem_range.mp hr))) (fun h0 ↦ absurd (mem_range.mpr hp_prime.pos) h0)]
          simp only [add_zero, dvd_mul_right, ↓reduceIte]; congr 2; push_cast; field_simp
        rw [sum_congr rfl fun w _ ↦ houter w, ← mul_sum]
      rw [hstep, ih k (by omega), show (k + 2) % 2 = k % 2 by omega,
        show (k + 2) / 2 = k / 2 + 1 by omega]
      split_ifs <;> [rw [pow_succ']; (rw [pow_succ']; ring)]

private lemma quadNormGaussSum_odd_eq_mul_pureQuadSum {D c : ℕ} [NeZero c] (hD : D % 4 = 3)
    (hc : Odd c) (a : ℤ) :
    quadNormGaussSum D a c = pureQuadSum a c * pureQuadSum (a * (D : ℤ)) c := by
  obtain ⟨u2, hu2⟩ : IsUnit (2 : ZMod c) :=
    (ZMod.isUnit_iff_coprime 2 c).mpr (Nat.coprime_two_left.mpr hc)
  let e : ZMod c × ZMod c ≃ ZMod c × ZMod c :=
    { toFun := fun p ↦ (2 * p.1 + p.2, p.2)
      invFun := fun q ↦ ((u2⁻¹ : (ZMod c)ˣ) * (q.1 - q.2), q.2)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (by
        have h : (u2⁻¹ : (ZMod c)ˣ) * (2 : ZMod c) = 1 := by rw [← hu2]; exact Units.inv_mul u2
        dsimp only; linear_combination x * h) rfl
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext (by
        have h : (2 : ZMod c) * (u2⁻¹ : (ZMod c)ˣ) = 1 := by rw [← hu2]; exact Units.mul_inv u2
        dsimp only; linear_combination (u - v) * h) rfl }
  have hscale : quadNormGaussSum D a c = ∑ x : ZMod c, ∑ y : ZMod c,
      (ZMod.stdAddChar ((a : ZMod c) * ((2 * x + y) ^ 2 + (D : ZMod c) * y ^ 2)) : ℂ) := by
    rw [quadNormGaussSum_eq_sum_zmod]
    have he2 : ∀ f : ZMod c × ZMod c → ℂ,
        ∑ x : ZMod c, ∑ y : ZMod c, f (x, y) = ∑ x : ZMod c, ∑ y : ZMod c, f (2 * x, 2 * y) :=
      fun f ↦ by
        rw [← Fintype.sum_prod_type f, ← Fintype.sum_prod_type (fun p ↦ f (2 * p.1, 2 * p.2))]
        exact (Fintype.sum_equiv (Equiv.prodCongr (Units.mulLeft u2) (Units.mulLeft u2))
          _ _ fun ⟨x, y⟩ ↦ by simp [hu2]).symm
    rw [he2 (fun p ↦ (ZMod.stdAddChar ((a : ZMod c) *
      (p.1 ^ 2 + p.1 * p.2 + (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c) * p.2 ^ 2)) : ℂ))]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_; congr 2
    have h4D : (4 : ZMod c) * (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c) = 1 + (D : ZMod c) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod c) (by omega : 4 * ((1 + (D : ℤ)) / 4) = 1 + D)
    linear_combination y ^ 2 * h4D
  have hprod : ∑ u : ZMod c, ∑ v : ZMod c,
        (ZMod.stdAddChar ((a : ZMod c) * (u ^ 2 + (D : ZMod c) * v ^ 2)) : ℂ) =
      pureQuadSum a c * pureQuadSum (a * (D : ℤ)) c := by
    rw [pureQuadSum_eq_zmod, pureQuadSum_eq_zmod, sum_mul_sum]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by
      rw [← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
  rw [hscale, ← hprod,
    ← Fintype.sum_prod_type (fun p : ZMod c × ZMod c ↦
      (ZMod.stdAddChar ((a : ZMod c) * ((2 * p.1 + p.2) ^ 2 + (D : ZMod c) * p.2 ^ 2)) : ℂ)),
    ← Fintype.sum_prod_type (fun q : ZMod c × ZMod c ↦
      (ZMod.stdAddChar ((a : ZMod c) * (q.1 ^ 2 + (D : ZMod c) * q.2 ^ 2)) : ℂ))]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma quadNormGaussSum_prime_pow_odd_coprime {D p : ℕ} [Fact p.Prime] (hD : D % 4 = 3)
    (hp : p ≠ 2) (hpD : ¬ p ∣ D) {a : ℤ} (ha : IsCoprime a (p : ℤ)) (m : ℕ) :
    quadNormGaussSum D a (p ^ m) =
      (p : ℂ) ^ m * (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ m := by
  have hp_prime : p.Prime := Fact.out
  have hD_cop : IsCoprime (D : ℤ) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (hp_prime.coprime_iff_not_dvd.mpr hpD).symm.gcd_eq_one
  have hD_sq : (legendreSym p (-(D : ℤ)) : ℂ) ^ 2 = 1 := by
    exact_mod_cast legendreSym.sq_one p (by
      rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero]
      exact (ZMod.natCast_eq_zero_iff D p).not.mpr hpD)
  rw [quadNormGaussSum_odd_eq_mul_pureQuadSum hD ((hp_prime.odd_of_ne_two hp).pow) a,
    pureQuadSum_prime_pow_odd hp ha m, pureQuadSum_prime_pow_odd hp (ha.mul_left hD_cop) m,
    TauCeti.kroneckerSym_eq_legendreSym (-(D : ℤ)) p hp]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_eq_left (by omega : (k + k) % 2 = 0), ite_eq_left (by omega : (k + k) % 2 = 0),
      show (k + k) / 2 = k by omega, ← pow_add,
      show (legendreSym p (-(D : ℤ)) : ℂ) ^ (k + k) = 1 by
        rw [show k + k = 2 * k by ring, pow_mul, hD_sq, one_pow], mul_one]
  · have ha_sq : (legendreSym p a : ℂ) ^ 2 = 1 := by
      exact_mod_cast legendreSym.sq_one p (zmod_ne_zero_of_isCoprime ha)
    have hsqrt : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), ofReal_natCast]
    have hleg_negD : (legendreSym p (-1) : ℂ) * (legendreSym p (D : ℤ) : ℂ) =
        (legendreSym p (-(D : ℤ)) : ℂ) := by
      rw [← Int.cast_mul, ← legendreSym.mul, show (-1 : ℤ) * (D : ℤ) = -(D : ℤ) by ring]
    rw [ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0),
      ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0),
      show (2 * k + 1) / 2 = k by omega, legendreSym.mul, Int.cast_mul,
      show (legendreSym p (-(D : ℤ)) : ℂ) ^ (2 * k + 1) = (legendreSym p (-(D : ℤ)) : ℂ) by
        rw [pow_succ, pow_mul, hD_sq, one_pow, one_mul]]
    have hpow : (p : ℂ) ^ k * (p : ℂ) ^ k * (p : ℂ) = (p : ℂ) ^ (2 * k + 1) := by
      rw [← pow_add, ← pow_succ, show k + k = 2 * k by ring]
    have hrearr : oddGaussEpsilon p * (p : ℂ) ^ k * (Real.sqrt p : ℂ) * (legendreSym p a : ℂ) *
        (oddGaussEpsilon p * (p : ℂ) ^ k * (Real.sqrt p : ℂ) *
          ((legendreSym p a : ℂ) * (legendreSym p (D : ℤ) : ℂ))) =
        ((p : ℂ) ^ k * (p : ℂ) ^ k * ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))) *
          (oddGaussEpsilon p ^ 2 * (legendreSym p (D : ℤ) : ℂ)) * (legendreSym p a : ℂ) ^ 2 := by
      ring
    rw [hrearr, hsqrt, hpow, oddGaussEpsilon_sq_eq_legendreSym_neg_one hp, hleg_negD, ha_sq]
    exact mul_one _

private lemma quadNormGaussSum_prime_pow_odd_dvd {D p : ℕ} [Fact p.Prime] (hD_sf : Squarefree D)
    (hD : D % 4 = 3) (hpD : p ∣ D) {a : ℤ} (ha : IsCoprime a (p : ℤ)) {m : ℕ} (hm : 0 < m) :
    quadNormGaussSum D a (p ^ m) =
      oddGaussEpsilon p * (p : ℂ) ^ m * (Real.sqrt p : ℂ) * (legendreSym p a : ℂ) *
        (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (m - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hpD; omega
  set D' : ℕ := D / p; have hD_eq : D = p * D' := (Nat.mul_div_cancel' hpD).symm
  have hp_ndvd_D' : ¬ p ∣ D' := fun ⟨r, hr⟩ ↦
    hp_prime.not_isUnit (hD_sf p ⟨r, by rw [hD_eq, hr]; ring⟩)
  have hD'_cop : IsCoprime (D' : ℤ) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_D').symm.gcd_eq_one
  have hsecond : pureQuadSum (a * (D : ℤ)) (p ^ m) =
      (p : ℂ) * pureQuadSum (a * (D' : ℤ)) (p ^ (m - 1)) := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hpm10 : ((p ^ (m - 1) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero (m - 1) hp_prime.ne_zero)
    rw [pureQuadSum, pureQuadSum,
      show p ^ m = p ^ (m - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hm],
      Finset.sum_range_mul_eq_sum_sum _ (p ^ (m - 1)) p]
    simp_rw [show ∀ j l : ℕ, Complex.exp (2 * π * I * ((a * (D : ℤ) : ℤ) : ℂ) *
          ((p ^ (m - 1) * j + l : ℕ) : ℂ) ^ 2 / ((p ^ (m - 1) * p : ℕ) : ℂ)) =
        Complex.exp (2 * π * I * ((a * (D' : ℤ) : ℤ) : ℂ) * (l : ℂ) ^ 2 /
          ((p ^ (m - 1) : ℕ) : ℂ)) from fun j l ↦ by
      rw [← mul_one (Complex.exp (2 * π * I * ((a * (D' : ℤ) : ℤ) : ℂ) * (l : ℂ) ^ 2 /
          ((p ^ (m - 1) : ℕ) : ℂ))),
        ← Complex.exp_int_mul_two_pi_mul_I
          (a * (D' : ℤ) * ((p ^ (m - 1) : ℕ) * (j : ℤ) ^ 2 + 2 * (j : ℤ) * (l : ℤ))),
        ← Complex.exp_add]; congr 1; rw [hD_eq]; push_cast; field_simp; ring]; simp
  rw [quadNormGaussSum_odd_eq_mul_pureQuadSum hD ((hp_prime.odd_of_ne_two hp2).pow) a, hsecond,
    pureQuadSum_prime_pow_odd hp2 ha m, pureQuadSum_prime_pow_odd hp2 (ha.mul_left hD'_cop) (m - 1)]
  have hD'_sq : (legendreSym p (D' : ℤ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast legendreSym.sq_one p (by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff D' p).not.mpr hp_ndvd_D')
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [ite_eq_left (by omega : m % 2 = 0), ite_eq_right (by omega : (m - 1) % 2 ≠ 0),
      show m / 2 = k by omega, show (m - 1) / 2 = k - 1 by omega, legendreSym.mul, Int.cast_mul,
      show (legendreSym p (D' : ℤ) : ℂ) ^ (m - 1) = (legendreSym p (D' : ℤ) : ℂ) by
        rw [show m - 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul, hD'_sq, one_pow, one_mul]]
    have hpow_p : (p : ℂ) ^ k * ((p : ℂ) * (p : ℂ) ^ (k - 1)) = (p : ℂ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 0 < k), ← pow_add, ← hk]
    linear_combination oddGaussEpsilon p * (Real.sqrt p : ℂ) * (legendreSym p a : ℂ) *
      (legendreSym p (D' : ℤ) : ℂ) * hpow_p
  · rw [ite_eq_right (by omega : m % 2 ≠ 0), ite_eq_left (by omega : (m - 1) % 2 = 0),
      show m / 2 = k by omega, show (m - 1) / 2 = k by omega,
      show (legendreSym p (D' : ℤ) : ℂ) ^ (m - 1) = 1 by
        rw [show m - 1 = 2 * k by omega, pow_mul, hD'_sq, one_pow], mul_one]
    have hpow_p : (p : ℂ) ^ k * ((p : ℂ) * (p : ℂ) ^ k) = (p : ℂ) ^ m := by
      rw [show (p : ℂ) ^ k * ((p : ℂ) * (p : ℂ) ^ k) = (p : ℂ) ^ (2 * k + 1) by
        rw [pow_succ, pow_mul, sq]; ring, ← hk]
    linear_combination oddGaussEpsilon p * (Real.sqrt p : ℂ) * (legendreSym p a : ℂ) * hpow_p

private lemma quadNormGaussSum_two_pow_add_two (D : ℕ) {a : ℤ} (ha : Odd a) (ν : ℕ) :
    quadNormGaussSum D a (2 ^ (ν + 2)) = 4 * quadNormGaussSum D a (2 ^ ν) := by
  have h2ν0 : ((2 ^ ν : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hpow4 : 2 ^ (ν + 2) = 4 * 2 ^ ν := by ring
  have h2ν2C : ((2 ^ (ν + 2) : ℕ) : ℂ) = 4 * ((2 ^ ν : ℕ) : ℂ) := by rw [hpow4]; push_cast; rfl
  have hrange (k : ℕ) : quadNormGaussSum D a (2 ^ k) = ∑ x ∈ range (2 ^ k), ∑ y ∈ range (2 ^ k),
      Complex.exp (2 * π * I * ((a * quadNormForm D x y : ℤ) : ℂ) / ((2 ^ k : ℕ) : ℂ)) := by
    rw [quadNormGaussSum_def, ← ZMod.sum_val_eq_sum_range]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← ZMod.sum_val_eq_sum_range]; exact sum_congr rfl fun y _ ↦ ZMod.stdAddChar_coe _
  rw [hrange (ν + 2), hrange ν, show 2 ^ (ν + 2) = 2 ^ (ν + 1) * 2 by ring,
    Finset.sum_range_mul_eq_sum_sum _ (2 ^ (ν + 1)) 2, sum_comm]
  have hmid (x₀ : ℕ) :
      ∑ z₁ ∈ range 2, ∑ y ∈ range (2 ^ (ν + 1) * 2), Complex.exp (2 * π * I *
          ((a * quadNormForm D (2 ^ (ν + 1) * z₁ + x₀ : ℕ) y : ℤ) : ℂ) /
            ((2 ^ (ν + 1) * 2 : ℕ) : ℂ)) =
        ∑ y₀ ∈ range (2 ^ (ν + 1)), if 2 ∣ x₀ ∧ 2 ∣ y₀ then 4 * Complex.exp (2 * π * I *
          ((a * quadNormForm D x₀ y₀ : ℤ) : ℂ) / ((2 ^ (ν + 2) : ℕ) : ℂ)) else 0 := by
    simp_rw [Finset.sum_range_mul_eq_sum_sum _ (2 ^ (ν + 1)) 2]
    have hsw (z₁ : ℕ) : ∑ z₂ ∈ range 2, ∑ y₀ ∈ range (2 ^ (ν + 1)), Complex.exp (2 * π * I *
          ((a * quadNormForm D (2 ^ (ν + 1) * z₁ + x₀ : ℕ) (2 ^ (ν + 1) * z₂ + y₀ : ℕ) : ℤ) : ℂ) /
            ((2 ^ (ν + 1) * 2 : ℕ) : ℂ)) =
        ∑ y₀ ∈ range (2 ^ (ν + 1)), ∑ z₂ ∈ range 2, Complex.exp (2 * π * I *
          ((a * quadNormForm D (2 ^ (ν + 1) * z₁ + x₀ : ℕ) (2 ^ (ν + 1) * z₂ + y₀ : ℕ) : ℤ) : ℂ) /
            ((2 ^ (ν + 1) * 2 : ℕ) : ℂ)) := sum_comm
    rw [sum_congr rfl fun z₁ _ ↦ hsw z₁, sum_comm]; refine sum_congr rfl fun y₀ _ ↦ ?_
    have h2ν12 : ((2 ^ (ν + 1) * 2 : ℕ) : ℂ) = 4 * ((2 ^ ν : ℕ) : ℂ) := by
      rw [show 2 ^ (ν + 1) * 2 = 4 * 2 ^ ν by ring]; push_cast; rfl
    have hterm (z₁ z₂ : ℕ) : Complex.exp (2 * π * I *
          ((a * quadNormForm D (2 ^ (ν + 1) * z₁ + x₀ : ℕ) (2 ^ (ν + 1) * z₂ + y₀ : ℕ) : ℤ) : ℂ) /
            ((2 ^ (ν + 1) * 2 : ℕ) : ℂ)) =
        Complex.exp (2 * π * I * ((a * quadNormForm D x₀ y₀ : ℤ) : ℂ) / ((2 ^ (ν + 2) : ℕ) : ℂ)) *
          (Complex.exp (π * I * (a : ℂ) * (y₀ : ℂ) * (z₁ : ℂ)) *
            Complex.exp (π * I * (a : ℂ) * (x₀ : ℂ) * (z₂ : ℂ))) := by
      set qD : ℤ := (1 + (D : ℤ)) / 4
      set K : ℤ := a * ((2 ^ ν : ℕ) * ((z₁ : ℤ) ^ 2 + (z₁ : ℤ) * (z₂ : ℤ) + qD * (z₂ : ℤ) ^ 2) +
        (x₀ : ℤ) * (z₁ : ℤ) + qD * (y₀ : ℤ) * (z₂ : ℤ))
      rw [← Complex.exp_add, ← Complex.exp_add, ← mul_one (Complex.exp (2 * π * I *
          ((a * quadNormForm D (2 ^ (ν + 1) * z₁ + x₀ : ℕ) (2 ^ (ν + 1) * z₂ + y₀ : ℕ) : ℤ) : ℂ) /
            ((2 ^ (ν + 1) * 2 : ℕ) : ℂ))),
        ← Complex.exp_int_mul_two_pi_mul_I (-K), ← Complex.exp_add]; congr 1
      rw [h2ν12, h2ν2C]; simp only [quadNormForm_def, K, qD]; push_cast; field_simp; ring
    simp_rw [hterm, ← mul_sum, ← sum_mul]
    have hsum2 (u : ℕ) : ∑ z ∈ range 2, Complex.exp (π * I * (a : ℂ) * (u : ℂ) * (z : ℂ)) =
        if 2 ∣ u then 2 else 0 := by
      simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, mul_zero,
        mul_one, Complex.exp_zero]; obtain ⟨ka, rfl⟩ := ha
      rcases Nat.even_or_odd u with ⟨ku, rfl⟩ | ⟨ku, rfl⟩
      · rw [ite_eq_left ⟨ku, by ring⟩, show π * I * ((2 * ka + 1 : ℤ) : ℂ) * ((ku + ku : ℕ) : ℂ) =
          (((2 * ka + 1) * (ku : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]; norm_num
      · rw [ite_eq_right (by omega), show π * I * ((2 * ka + 1 : ℤ) : ℂ) * ((2 * ku + 1 : ℕ) : ℂ) =
          π * I + ((2 * ka * (ku : ℤ) + ka + (ku : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]; ring
    rw [hsum2 x₀, hsum2 y₀]
    by_cases hx : 2 ∣ x₀ <;> by_cases hy : 2 ∣ y₀ <;> simp [hx, hy]; ring
  rw [sum_congr rfl fun x₀ _ ↦ hmid x₀, show 2 ^ (ν + 1) = 2 * 2 ^ ν by ring,
    Finset.sum_range_mul_eq_sum_sum _ 2 (2 ^ ν)]
  simp_rw [Finset.sum_range_mul_eq_sum_sum _ 2 (2 ^ ν)]
  have houter (wx : ℕ) :
      ∑ rx ∈ range 2, ∑ wy ∈ range (2 ^ ν), ∑ ry ∈ range 2,
          (if 2 ∣ 2 * wx + rx ∧ 2 ∣ 2 * wy + ry then 4 * Complex.exp (2 * π * I *
            ((a * quadNormForm D ((2 * wx + rx : ℕ) : ℤ) ((2 * wy + ry : ℕ) : ℤ) : ℤ) : ℂ) /
              ((2 ^ (ν + 2) : ℕ) : ℂ)) else 0) =
        4 * ∑ wy ∈ range (2 ^ ν), Complex.exp (2 * π * I *
          ((a * quadNormForm D wx wy : ℤ) : ℂ) / ((2 ^ ν : ℕ) : ℂ)) := by
    rw [mul_sum]
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, dvd_mul_right, true_and,
      show ∀ w : ℕ, ¬ 2 ∣ 2 * w + 1 from fun w ↦ by omega, false_and, ↓reduceIte, sum_const_zero]
    refine sum_congr rfl fun wy _ ↦ ?_; congr 2
    have h4 : quadNormForm D ((2 * wx : ℕ) : ℤ) ((2 * wy : ℕ) : ℤ) = 4 * quadNormForm D wx wy := by
      simp only [quadNormForm_def, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [h4, h2ν2C]; push_cast; field_simp
  rw [sum_congr rfl fun wx _ ↦ houter wx, ← mul_sum]

private lemma quadNormGaussSum_two_pow {D : ℕ} (hD : D % 4 = 3) {a : ℤ} (ha : Odd a) (m : ℕ) :
    quadNormGaussSum D a (2 ^ m) =
      (2 : ℂ) ^ m * (TauCeti.kroneckerSym (-(D : ℤ)) 2 : ℂ) ^ m := by
  have hχ8_sq : (TauCeti.kroneckerSym (-(D : ℤ)) 2 : ℂ) ^ 2 = 1 := by
    rw [TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
    rcases (by omega : (-(D : ℤ)) % 8 = 1 ∨ (-(D : ℤ)) % 8 = 5) with h1 | h5
    · rw [ite_eq_right (by omega), ite_eq_left (Or.inl h1)]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · have ha1 : (a : ZMod 2) = 1 := by
        obtain ⟨r, rfl⟩ := ha
        rw [show (2 * r + 1 : ℤ) = (2 : ℤ) * r + 1 from rfl, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_one, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
      rw [pow_one, pow_one, pow_one, quadNormGaussSum_eq_sum_zmod, ha1]; simp only [one_mul]
      have hstd0 : (ZMod.stdAddChar (0 : ZMod 2) : ℂ) = 1 := AddChar.map_zero_eq_one _
      have hstd1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
        rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe,
          show 2 * π * I * ((1 : ℤ) : ℂ) / (2 : ℕ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
      have hz2 : ∀ f : ZMod 2 → ℂ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f ↦ by
        have h := ZMod.sum_val_eq_sum_range (n := 2) (fun n ↦ f (n : ZMod 2))
        simp_rw [ZMod.natCast_zmod_val] at h; rw [h]; simp [sum_range_succ]
      simp_rw [hz2]; rw [TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
      rcases (by omega : D % 8 = 3 ∨ D % 8 = 7) with hD3 | hD7
      · have hq : (((1 + (D : ℤ)) / 4 : ℤ) : ZMod 2) = 1 := by
          obtain ⟨r, hr⟩ : Odd ((1 + (D : ℤ)) / 4) := ⟨(D : ℤ) / 8, by omega⟩
          rw [hr, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
            show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
        rw [hq, ite_eq_right (by omega), ite_eq_right (by omega)]
        change (ZMod.stdAddChar (0 : ZMod 2) : ℂ) + (ZMod.stdAddChar (1 : ZMod 2) : ℂ) +
          ((ZMod.stdAddChar (1 : ZMod 2) : ℂ) + (ZMod.stdAddChar (1 : ZMod 2) : ℂ)) = _
        rw [hstd0, hstd1]; norm_num
      · have hq : (((1 + (D : ℤ)) / 4 : ℤ) : ZMod 2) = 0 := by
          obtain ⟨r, hr⟩ : (2 : ℤ) ∣ (1 + (D : ℤ)) / 4 := ⟨((D : ℤ) + 1) / 8, by omega⟩
          rw [hr, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
        rw [hq, ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]
        change (ZMod.stdAddChar (0 : ZMod 2) : ℂ) + (ZMod.stdAddChar (0 : ZMod 2) : ℂ) +
          ((ZMod.stdAddChar (1 : ZMod 2) : ℂ) + (ZMod.stdAddChar (0 : ZMod 2) : ℂ)) = _
        rw [hstd0, hstd1]; norm_num
    · rw [quadNormGaussSum_two_pow_add_two D ha k, ih k (by omega),
        pow_add _ k 2, pow_add _ k 2, hχ8_sq, mul_one]; ring

/-- **Unramified prime-power evaluation of `quadNormGaussSum`** (both odd `p` and `p = 2`):
for `D % 4 = 3`, prime `p ∤ D`, `α < ν`, and `a' ∈ ℤ` coprime to `p`,
$G_D(p^\alpha a', p^\nu) = p^{\alpha + \nu} \left(\frac{-D}{p}\right)^{\nu - \alpha}$. -/
theorem quadNormGaussSum_of_not_dvd {D p : ℕ} [Fact p.Prime] (hD : D % 4 = 3) (hpD : ¬ p ∣ D)
    {ν α : ℕ} (hα : α < ν) {a' : ℤ} (ha' : IsCoprime a' (p : ℤ)) :
    quadNormGaussSum D ((p : ℤ) ^ α * a') (p ^ ν) =
      (p : ℂ) ^ (α + ν) * (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ (ν - α) := by
  rw [quadNormGaussSum_mul_pow D hα.le a']
  rcases eq_or_ne p 2 with rfl | hp2
  · have ha'_odd : Odd a' := by
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]
      exact fun h2 ↦ (by decide : ¬ IsUnit (2 : ℤ)) (ha'.isUnit_of_dvd' h2 (dvd_refl _))
    rw [quadNormGaussSum_two_pow hD ha'_odd (ν - α), ← mul_assoc, Nat.cast_ofNat, ← pow_add,
      show 2 * α + (ν - α) = α + ν by omega]; rfl
  · rw [quadNormGaussSum_prime_pow_odd_coprime hD hp2 hpD ha' (ν - α), ← mul_assoc, ← pow_add,
      show 2 * α + (ν - α) = α + ν by omega]

/-- **Ramified prime-power evaluation of `quadNormGaussSum`**:
for squarefree `D` with `D % 4 = 3`, prime `p ∣ D`, `α < ν`, and `a' ∈ ℤ` coprime to `p`,
$G_D(p^\alpha a', p^\nu) = \varepsilon_p p^{\alpha + \nu}\sqrt{p}
  \left(\frac{a'}{p}\right)\left(\frac{D / p}{p}\right)^{\nu - \alpha - 1}$. -/
theorem quadNormGaussSum_of_dvd {D p : ℕ} [Fact p.Prime] (hD_sf : Squarefree D) (hD : D % 4 = 3)
    (hpD : p ∣ D) {ν α : ℕ} (hα : α < ν) {a' : ℤ} (ha' : IsCoprime a' (p : ℤ)) :
    quadNormGaussSum D ((p : ℤ) ^ α * a') (p ^ ν) =
      oddGaussEpsilon p * (p : ℂ) ^ (α + ν) * (Real.sqrt p : ℂ) * (legendreSym p a' : ℂ) *
        (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (ν - α - 1) := by
  rw [quadNormGaussSum_mul_pow D hα.le a',
    quadNormGaussSum_prime_pow_odd_dvd hD_sf hD hpD ha' (Nat.sub_pos_of_lt hα)]
  have hpow : (p : ℂ) ^ (2 * α) * (p : ℂ) ^ (ν - α) = (p : ℂ) ^ (α + ν) := by
    rw [← pow_add, show 2 * α + (ν - α) = α + ν by omega]
  linear_combination oddGaussEpsilon p * (Real.sqrt p : ℂ) * (legendreSym p a' : ℂ) *
    (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (ν - α - 1) * hpow

/-- Complex-power (`cpow`) form of `UnitaryShimura.quadNormGaussSum_of_dvd`. -/
theorem quadNormGaussSum_of_dvd_cpow {D p : ℕ} [Fact p.Prime] (hD_sf : Squarefree D)
    (hD : D % 4 = 3) (hpD : p ∣ D) {ν α : ℕ} (hα : α < ν) {a' : ℤ} (ha' : IsCoprime a' (p : ℤ)) :
    quadNormGaussSum D ((p : ℤ) ^ α * a') (p ^ ν) =
      oddGaussEpsilon p * (p : ℂ) ^ ((α + ν : ℂ) + 1 / 2) * (legendreSym p a' : ℂ) *
        (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (ν - α - 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcpow : (p : ℂ) ^ ((α + ν : ℂ) + 1 / 2) = (p : ℂ) ^ (α + ν) * (Real.sqrt p : ℂ) := by
    rw [Complex.cpow_add _ _ hp_ne, show (α + ν : ℂ) = ((α + ν : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_natCast]
    congr 1
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hp_pos.le, Real.sqrt_eq_rpow]
  rw [quadNormGaussSum_of_dvd hD_sf hD hpD hα ha', hcpow]; ring

end QuadNormGaussPrimePow

/-! ### Diagonal hermitian lattice Gauss sums -/

section DiagHermitianGauss

/-- Diagonal hermitian lattice Gauss sum
$G_{D, u}(a, c) = \prod_{i \in \mathrm{Fin}\, n} G_D(a u_i, c)$. -/
noncomputable def diagHermitianGaussSum {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (a : ℤ) (c : ℕ) : ℂ :=
  ∏ i : Fin n, quadNormGaussSum D (a * u i) c

/-- Defining product formula for `UnitaryShimura.diagHermitianGaussSum`. -/
theorem diagHermitianGaussSum_def {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (a : ℤ) (c : ℕ) :
    diagHermitianGaussSum D u a c = ∏ i : Fin n, quadNormGaussSum D (a * u i) c := by rfl

/-- At modulus `c = 1`, `diagHermitianGaussSum D u a 1 = 1`. -/
@[simp, grind =]
theorem diagHermitianGaussSum_one_right {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (a : ℤ) :
    diagHermitianGaussSum D u a 1 = 1 := by simp [diagHermitianGaussSum_def]

/-- `diagHermitianGaussSum D u a c` depends on `a` only modulo `c`. -/
theorem diagHermitianGaussSum_congr_left {n : ℕ} (D : ℕ) (u : Fin n → ℤ) {a₁ a₂ : ℤ} (c : ℕ)
    (h : a₁ ≡ a₂ [ZMOD c]) :
    diagHermitianGaussSum D u a₁ c = diagHermitianGaussSum D u a₂ c :=
  prod_congr rfl fun i _ ↦ quadNormGaussSum_congr_left D c (h.mul_right (u i))

/-- Sum expansion of `diagHermitianGaussSum` over `x : Fin n → ZMod c × ZMod c`. -/
theorem diagHermitianGaussSum_eq_sum {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (a : ℤ) (c : ℕ) [NeZero c] :
    diagHermitianGaussSum D u a c = ∑ x : Fin n → ZMod c × ZMod c,
      (ZMod.stdAddChar (((a * ∑ i : Fin n,
        u i * quadNormForm D (x i).1.val (x i).2.val : ℤ) : ZMod c)) : ℂ) := by
  rw [diagHermitianGaussSum_def]
  have hfac (i : Fin n) : quadNormGaussSum D (a * u i) c = ∑ p : ZMod c × ZMod c,
      (ZMod.stdAddChar (((a * u i * quadNormForm D p.1.val p.2.val : ℤ) : ZMod c)) : ℂ) := by
    rw [quadNormGaussSum_def, Fintype.sum_prod_type]
  simp_rw [hfac, Fintype.prod_sum]; refine sum_congr rfl fun x _ ↦ ?_
  have hprod_std (s : Finset (Fin n)) (g : Fin n → ZMod c) :
      ∏ i ∈ s, (ZMod.stdAddChar (g i) : ℂ) = (ZMod.stdAddChar (∑ i ∈ s, g i) : ℂ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, AddChar.map_add_eq_mul]
  rw [hprod_std]; congr 1; rw [mul_sum, Int.cast_sum]
  exact sum_congr rfl fun i _ ↦ by push_cast; ring

/-- Local diagonal invariant $\mathrm{inv}_p(u) = \prod_{i \in \mathrm{Fin}\, n}
\left(\frac{u_i}{p}\right) \in \mathbb{Z}$. -/
def diagLocalInv {n : ℕ} (p : ℕ) [Fact p.Prime] (u : Fin n → ℤ) : ℤ :=
  ∏ i : Fin n, legendreSym p (u i)

/-- Defining product formula for `UnitaryShimura.diagLocalInv`. -/
theorem diagLocalInv_def {n : ℕ} (p : ℕ) [Fact p.Prime] (u : Fin n → ℤ) :
    diagLocalInv p u = ∏ i : Fin n, legendreSym p (u i) := by rfl

/-- For the all-ones diagonal vector `fun _ ↦ 1`, `diagLocalInv p (fun _ ↦ 1) = 1`. -/
@[simp, grind =]
theorem diagLocalInv_const_one (n p : ℕ) [Fact p.Prime] :
    diagLocalInv p (fun _ : Fin n ↦ (1 : ℤ)) = 1 := by simp [diagLocalInv_def]

/-- **Diagonal hermitian Gauss sum (trivial case $\alpha = \nu$)**:
$G_{D, u}(p^\nu a', p^\nu) = p^{2 n \nu}$. -/
theorem diagHermitianGaussSum_of_eq {n : ℕ} (D : ℕ) (u : Fin n → ℤ) {p : ℕ} [Fact p.Prime]
    (ν : ℕ) (a' : ℤ) :
    diagHermitianGaussSum D u ((p : ℤ) ^ ν * a') (p ^ ν) = (p : ℂ) ^ (2 * n * ν) := by
  rw [diagHermitianGaussSum_def]
  simp_rw [show ∀ i : Fin n, quadNormGaussSum D (((p : ℤ) ^ ν * a') * u i) (p ^ ν) =
      (p : ℂ) ^ (2 * ν) from fun i ↦ by rw [mul_assoc, quadNormGaussSum_of_eq],
    prod_const, card_univ, Fintype.card_fin, ← pow_mul]; congr 1; ring

/-- **Diagonal hermitian Gauss sum (unramified case $\alpha < \nu$, $p \nmid D$)**:
$G_{D, u}(p^\alpha a', p^\nu) = p^{n \alpha + n \nu} \left(\frac{-D}{p}\right)^{n (\nu - \alpha)}$.
-/
theorem diagHermitianGaussSum_of_not_dvd {n : ℕ} {D p : ℕ} [Fact p.Prime] (hD : D % 4 = 3)
    (hpD : ¬ p ∣ D) {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ))
    {ν α : ℕ} (hα : α < ν) {a' : ℤ} (ha' : IsCoprime a' (p : ℤ)) :
    diagHermitianGaussSum D u ((p : ℤ) ^ α * a') (p ^ ν) =
      (p : ℂ) ^ (n * α + n * ν) * (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ (n * (ν - α)) := by
  rw [diagHermitianGaussSum_def]
  simp_rw [show ∀ i : Fin n, quadNormGaussSum D (((p : ℤ) ^ α * a') * u i) (p ^ ν) =
      (p : ℂ) ^ (α + ν) * (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) ^ (ν - α) from fun i ↦ by
      rw [mul_assoc, quadNormGaussSum_of_not_dvd hD hpD hα (ha'.mul_left (hu i))],
    prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul]
  congr 1 <;> (congr 1; ring)

/-- **Diagonal hermitian Gauss sum (ramified case $\alpha < \nu$, $p \mid D$)**:
$G_{D, u}(p^\alpha a', p^\nu) = \varepsilon_p^n\,\mathrm{inv}_p(u)\,p^{n \alpha + n \nu}
  (\sqrt{p})^n \left(\frac{a'}{p}\right)^n \left(\frac{D / p}{p}\right)^{n (\nu - \alpha - 1)}$.
-/
theorem diagHermitianGaussSum_of_dvd {n : ℕ} {D p : ℕ} [Fact p.Prime] (hD_sf : Squarefree D)
    (hD : D % 4 = 3) (hpD : p ∣ D) {u : Fin n → ℤ} (hu : ∀ i, IsCoprime (u i) (p : ℤ))
    {ν α : ℕ} (hα : α < ν) {a' : ℤ} (ha' : IsCoprime a' (p : ℤ)) :
    diagHermitianGaussSum D u ((p : ℤ) ^ α * a') (p ^ ν) =
      oddGaussEpsilon p ^ n * (diagLocalInv p u : ℂ) * (p : ℂ) ^ (n * α + n * ν) *
        (Real.sqrt p : ℂ) ^ n * (legendreSym p a' : ℂ) ^ n *
        (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (n * (ν - α - 1)) := by
  rw [diagHermitianGaussSum_def]
  have hterm (i : Fin n) :
      quadNormGaussSum D (((p : ℤ) ^ α * a') * u i) (p ^ ν) =
        (oddGaussEpsilon p * (p : ℂ) ^ (α + ν) * (Real.sqrt p : ℂ) * (legendreSym p a' : ℂ) *
          (legendreSym p ((D / p : ℕ) : ℤ) : ℂ) ^ (ν - α - 1)) * (legendreSym p (u i) : ℂ) := by
    rw [mul_assoc, quadNormGaussSum_of_dvd hD_sf hD hpD hα (ha'.mul_left (hu i)),
      legendreSym.mul, Int.cast_mul]; ring
  simp_rw [hterm, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [show (∏ i : Fin n, (legendreSym p (u i) : ℂ)) = (diagLocalInv p u : ℂ) by
      rw [diagLocalInv_def, Int.cast_prod], ← pow_mul, ← pow_mul,
    show (α + ν) * n = n * α + n * ν by ring, show (ν - α - 1) * n = n * (ν - α - 1) by ring]; ring

end DiagHermitianGauss

/-! ### Concrete positive witnesses -/

section ConcreteWitnesses

/-- Concrete witness (`D = 3`, `p = 2`, `ν = 1`): $G_3(1, 2) = -2$. -/
theorem quadNormGaussSum_three_one_two : quadNormGaussSum 3 1 2 = -2 := by
  have h := quadNormGaussSum_of_not_dvd (D := 3) (p := 2) (by decide) (by decide)
    (ν := 1) (α := 0) (by decide) (a' := 1) isCoprime_one_left
  simp only [pow_zero, one_mul, zero_add, Nat.sub_zero, pow_one] at h
  rw [h, show ((2 : ℕ) : ℤ) = 2 from rfl, TauCeti.kroneckerSym_two_right,
    ZMod.χ₈_int_eq_if_mod_eight]; norm_num

/-- Concrete witness (`D = 3`, `p = 5`, `ν = 1`): $G_3(1, 5) = -5$. -/
theorem quadNormGaussSum_three_one_five : quadNormGaussSum 3 1 5 = -5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := quadNormGaussSum_of_not_dvd (D := 3) (p := 5) (by decide) (by decide)
    (ν := 1) (α := 0) (by decide) (a' := 1) isCoprime_one_left
  simp only [pow_zero, one_mul, zero_add, Nat.sub_zero, pow_one] at h
  have hleg : legendreSym 5 (-3) = -1 := by
    rw [legendreSym.mod, show (-3 : ℤ) % (5 : ℕ) = 2 by norm_num,
      legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
  rw [h, TauCeti.kroneckerSym_eq_legendreSym (-(3 : ℕ) : ℤ) 5 (by decide),
    show (-(3 : ℕ) : ℤ) = -3 from rfl, hleg]; norm_num

/-- Concrete witness (`D = 3`, `p = 3`, `ν = 1`, ramified): $G_3(1, 3) = 3 i \sqrt{3}$. -/
theorem quadNormGaussSum_three_one_three :
    quadNormGaussSum 3 1 3 = 3 * Complex.I * (Real.sqrt 3 : ℂ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsf3 : Squarefree (3 : ℕ) :=
    (Nat.prime_iff.mp (by decide : Nat.Prime 3)).irreducible.squarefree
  have h := quadNormGaussSum_of_dvd (D := 3) (p := 3) hsf3 (by decide) (dvd_refl 3)
    (ν := 1) (α := 0) (by decide) (a' := 1) isCoprime_one_left
  simp only [pow_zero, zero_add, Nat.sub_zero, pow_one, Nat.sub_self, mul_one,
    legendreSym.at_one, Int.cast_one] at h
  rw [h, oddGaussEpsilon_of_mod_four_eq_three (by decide)]; push_cast; ring

end ConcreteWitnesses

end UnitaryShimura
