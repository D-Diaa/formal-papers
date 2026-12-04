/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.Bounds

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twisted Möbius Cycle Deconvolution, Kudla–Rapoport Multiplicities, and Petersson Orthogonality

This module develops classical multiplicative and character-twisted Dirichlet–Möbius deconvolution
for divisor-summed arithmetic cycle-height sequences `A(m) = ∑_{d ∣ m} χ(d) b(m / d)`, prime-power
valuation-weighted Kudla–Rapoport local intersection multiplicities, truncated Selberg and Möbius
sieve weights, `L¹` and `L²` truncation remainder bounds on `q`-expansion Fourier coefficients of
modular forms, and preservation of Hecke and Petersson orthogonality against Eisenstein main terms,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Completely multiplicative twists on the Dirichlet ring**: For any completely multiplicative
   map `χ : ℕ →* R` (including every Dirichlet character `χ : DirichletCharacter R N` via
   `dirichletCharMonoidHom`), pointwise multiplication defines a ring endomorphism `twistRingEndo χ`
   of `ArithmeticFunction R`, turning `ζ` and `μ` into mutually inverse Dirichlet units
   `twistedZeta χ` and `twistedMoebius χ` while preserving `ArithmeticFunction.IsMultiplicative`.
2. **Module-valued divisor convolution and exact Möbius deconvolution**: Over any `R`-module `M`,
   `divisorCycleConv χ b m = ∑_{d ∣ m} χ(d) • b(m / d)` and
   `mobiusCycleDeconv χ A m = ∑_{d ∣ m} (μ(d) * χ(d)) • A(m / d)` are mutually inverse on `m ≥ 1`
   and assemble into an `R`-linear automorphism `divisorCycleLinearEquiv χ` on zero-anchored
   sequences `{f : ℕ → M // f 0 = 0}`.
3. **Kudla–Rapoport prime-power valuation multiplicities**: The local valuation-weighted divisor
   sum `krLocalValuationMult χ p m = ∑_{d ∣ m} χ(d) v_p(m / d)` satisfies the prime-power splitting
   trichotomy `e` (ramified, `χ(p) = 0`), `e(e + 1) / 2` (split, `χ(p) = 1`), and `(e + 1) / 2`
   (inert, `χ(p) = -1`, matching Kudla–Rapoport's local special-cycle intersection multiplicity),
   factors across coprime away-from-`p` divisors, deconvolves to `v_p(m)`, and doubly deconvolves
   from the global logarithmic cycle height `globalLogCycleHeight χ` to `Λ(m)`.
4. **Truncated Selberg and Möbius sieve weights**: Normalized sieve weights supported on `d ≤ D`
   yield non-negative Selberg quadratic majorants `selbergSieveEnvelope` of the point mass at
   `m = 1` with `lcm`-support `≤ D²`, while `D`-truncated Möbius deconvolution agrees identically
   with `mobiusCycleDeconv` for `m ≤ D`.
5. **`L¹` and `L²` remainder bounds on modular-form Fourier coefficients**: Explicit divisor-swap
   `L¹` and Cauchy–Schwarz `L²` bounds for `truncMobiusRemainder`, specialized to horizontal-line
   Parseval/Bessel integrals and weight-`k` `CuspFormClass` mean-square bounds.
6. **Hecke and Petersson orthogonality against Eisenstein main terms**: Twisted Eisenstein divisor
   sums `σ_{r, χ}(m)` deconvolve to pure monomials `m^r`, cuspidal remainders `ϕ - E` enjoy
   exponential Petersson decay at `i∞`, and Möbius-deconvolved Hecke operators
   `mobiusHeckeOperator χ T m` preserve Petersson orthogonality between Eisenstein and cuspidal
   subspaces with Pythagorean norm splitting.

## Main definitions

* `dirichletCharMonoidHom`, `twistRingEndo`, `twistedZeta`, `twistedMoebius`, `twistedZetaUnit`:
  Dirichlet character lifts and twisted zeta/Möbius units in `ArithmeticFunction R`.
* `divisorCycleConv`, `mobiusCycleDeconv`, `divisorCycleLinearEquiv`: module-valued twisted
  divisor convolution, Möbius deconvolution, and their bundled `R`-linear equivalence.
* `krLocalValuationMult`, `globalLogCycleHeight`: local prime-valuation Kudla–Rapoport divisor
  multiplicities and global logarithmic cycle heights.
* `IsSupportedUpTo`, `IsNormalizedSelbergSieve`, `selbergSieveEnvelope`, `truncMobiusDeconv`,
  `truncMobiusRemainder`: Selberg sieve envelopes and `D`-truncated Möbius deconvolution.
* `twistedDivisorPowerSum`, `mobiusHeckeOperator`: twisted Eisenstein divisor power sums and
  Möbius-deconvolved Hecke endomorphisms on Petersson inner-product spaces.

## Main results

* `twistedMoebius_mul_twistedZeta`, `isMultiplicative_twistedZeta_mul_iff`,
  `mobiusCycleDeconv_divisorCycleConv`, `divisorCycleConv_mobiusCycleDeconv`,
  `eq_divisorCycleConv_iff_eq_mobiusCycleDeconv`: exact twisted Möbius inversion.
* `krLocalValuationMult_prime_pow_ramified`, `krLocalValuationMult_prime_pow_split`,
  `krLocalValuationMult_prime_pow_inert`, `krLocalValuationMult_mul_coprime`,
  `double_mobiusCycleDeconv_globalLogCycleHeight`: Kudla–Rapoport prime-power trichotomy, coprime
  factorization, and von Mangoldt double deconvolution.
* `indicator_one_le_selbergSieveEnvelope`, `sum_norm_truncMobiusRemainder_le`,
  `sum_norm_sq_truncMobiusRemainder_le`, `exists_cuspForm_truncMobiusRemainder_l2_bound`: Selberg
  majorant positivity and `L¹`/`L²` modular-form remainder bounds.
* `mobiusCycleDeconv_twistedDivisorPowerSum`, `inner_mobiusHeckeOperator_eq_zero`,
  `norm_sq_mobiusHeckeOperator_add_eq`, `mobiusHeckeOperator_eisenstein_eigenform`: Eisenstein
  deconvolution collapse and preservation of Hecke–Petersson orthogonality.

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), 629–682.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications **53** (2004), Chapters 1, 6, and 14.

## Tags

Möbius inversion, Dirichlet convolution, Kudla-Rapoport multiplicity, Selberg sieve, modular forms,
Petersson inner product, Eisenstein series
-/

public noncomputable section

open Finset Nat UpperHalfPlane
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta InnerProductSpace Manifold Real

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge

/-! ### 1. Completely Multiplicative Twists on the Dirichlet Ring -/

section DirichletTwist

/-- Lift a Dirichlet character `χ : DirichletCharacter R N` to a completely multiplicative monoid
homomorphism `ℕ →* R` via canonical reduction modulo `N`. -/
@[expose]
def dirichletCharMonoidHom {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (χ : DirichletCharacter R N) : ℕ →* R :=
  χ.toMonoidHom.comp (Nat.castRingHom (ZMod N)).toMonoidHom

@[simp] theorem dirichletCharMonoidHom_apply {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (χ : DirichletCharacter R N) (d : ℕ) :
    dirichletCharMonoidHom χ d = χ (d : ZMod N) := by rfl

/-- Every complex Dirichlet character of positive level `N` is bounded in norm by `1` on `ℕ`. -/
theorem norm_dirichletCharMonoidHom_le_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (d : ℕ) :
    ‖dirichletCharMonoidHom χ d‖ ≤ 1 := by
  rw [dirichletCharMonoidHom_apply]
  by_cases hu : IsUnit (d : ZMod N)
  · obtain ⟨u, hu_eq⟩ := hu
    rw [← hu_eq, DirichletCharacter.toUnitHom_eq_char' χ (Units.isUnit u)]
    obtain ⟨k, hk0, hzk⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
    have hpow : ‖((χ.toUnitHom u : ℂˣ) : ℂ)‖ ^ k = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hzk, map_one, Units.val_one, norm_one]
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hk0.ne').mp hpow)
  · simp [MulChar.map_nonunit χ hu]

private def twistFun {R : Type*} [CommSemiring R] (χ : ℕ →* R) (f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  ⟨fun n ↦ χ n * f n, by simp⟩

@[simp] private theorem twistFun_apply {R : Type*} [CommSemiring R] (χ : ℕ →* R)
    (f : ArithmeticFunction R) (n : ℕ) : twistFun χ f n = χ n * f n := rfl

/-- Pointwise multiplication by a completely multiplicative weight `χ : ℕ →* R` defines a ring
endomorphism of the Dirichlet convolution ring `ArithmeticFunction R`. -/
def twistRingEndo {R : Type*} [CommSemiring R] (χ : ℕ →* R) :
    ArithmeticFunction R →+* ArithmeticFunction R where
  toFun := twistFun χ
  map_one' := by ext n; by_cases hn : n = 1 <;> simp [hn, ArithmeticFunction.one_apply_ne]
  map_mul' f g := by
    ext n; simp only [twistFun_apply, ArithmeticFunction.mul_apply, mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, map_mul]; ring
  map_zero' := by ext; simp
  map_add' f g := by ext n; simp [mul_add]

@[simp] theorem twistRingEndo_apply {R : Type*} [CommSemiring R] (χ : ℕ →* R)
    (f : ArithmeticFunction R) (n : ℕ) : twistRingEndo χ f n = χ n * f n := by rfl

@[simp] theorem twistRingEndo_one {R : Type*} [CommSemiring R] (f : ArithmeticFunction R) :
    twistRingEndo (1 : ℕ →* R) f = f := by ext n; simp

theorem twistRingEndo_comp {R : Type*} [CommSemiring R] (χ₁ χ₂ : ℕ →* R)
    (f : ArithmeticFunction R) :
    twistRingEndo (χ₁ * χ₂) f = twistRingEndo χ₁ (twistRingEndo χ₂ f) := by
  ext n; simp [mul_assoc]

/-- The `χ`-twisted zeta arithmetic function `n ↦ χ(n)` for `n ≥ 1` (and `0` at `n = 0`). -/
@[expose]
def twistedZeta {R : Type*} [CommSemiring R] (χ : ℕ →* R) : ArithmeticFunction R :=
  twistRingEndo χ (ζ : ArithmeticFunction R)

/-- The `χ`-twisted Möbius arithmetic function `n ↦ μ(n) χ(n)` for `n ≥ 1` (and `0` at `0`). -/
@[expose]
def twistedMoebius {R : Type*} [CommRing R] (χ : ℕ →* R) : ArithmeticFunction R :=
  twistRingEndo χ (μ : ArithmeticFunction R)

@[simp] theorem twistedZeta_apply_ne_zero {R : Type*} [CommSemiring R] (χ : ℕ →* R) {n : ℕ}
    (hn : n ≠ 0) : twistedZeta χ n = χ n := by simp [twistedZeta, hn]

theorem twistedMoebius_apply {R : Type*} [CommRing R] (χ : ℕ →* R) (n : ℕ) :
    twistedMoebius χ n = (μ n : R) * χ n := by simp [twistedMoebius, mul_comm]

@[simp] theorem twistedMoebius_mul_twistedZeta {R : Type*} [CommRing R] (χ : ℕ →* R) :
    twistedMoebius χ * twistedZeta χ = 1 := by
  rw [twistedMoebius, twistedZeta, ← map_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta, map_one]

@[simp] theorem twistedZeta_mul_twistedMoebius {R : Type*} [CommRing R] (χ : ℕ →* R) :
    twistedZeta χ * twistedMoebius χ = 1 := by
  rw [twistedMoebius, twistedZeta, ← map_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, map_one]

/-- `twistedZeta χ` bundled as a unit of `ArithmeticFunction R` with inverse `twistedMoebius χ`. -/
@[expose]
def twistedZetaUnit {R : Type*} [CommRing R] (χ : ℕ →* R) : (ArithmeticFunction R)ˣ :=
  ⟨twistedZeta χ, twistedMoebius χ, twistedZeta_mul_twistedMoebius χ,
    twistedMoebius_mul_twistedZeta χ⟩

/-- Pointwise twisting by a completely multiplicative `χ` preserves `IsMultiplicative`. -/
theorem isMultiplicative_twistRingEndo {R : Type*} [CommSemiring R] (χ : ℕ →* R)
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    (twistRingEndo χ f).IsMultiplicative := by
  refine ⟨by simp [hf.1], fun {m n} hmn ↦ ?_⟩
  simp only [twistRingEndo_apply, map_mul, hf.2 hmn]; ring

theorem isMultiplicative_twistedZeta {R : Type*} [CommSemiring R] (χ : ℕ →* R) :
    (twistedZeta χ).IsMultiplicative := by
  exact isMultiplicative_twistRingEndo χ ArithmeticFunction.isMultiplicative_zeta.natCast

theorem isMultiplicative_twistedMoebius {R : Type*} [CommRing R] (χ : ℕ →* R) :
    (twistedMoebius χ).IsMultiplicative := by
  exact isMultiplicative_twistRingEndo χ ArithmeticFunction.isMultiplicative_moebius.intCast

/-- Dirichlet convolution with `twistedZeta χ` preserves and reflects multiplicativity. -/
theorem isMultiplicative_twistedZeta_mul_iff {R : Type*} [CommRing R] (χ : ℕ →* R)
    (b : ArithmeticFunction R) :
    (twistedZeta χ * b).IsMultiplicative ↔ b.IsMultiplicative := by
  constructor
  · intro h
    have hb : b = twistedMoebius χ * (twistedZeta χ * b) := by
      rw [← mul_assoc, twistedMoebius_mul_twistedZeta, one_mul]
    rw [hb]
    exact (isMultiplicative_twistedMoebius χ).mul h
  · exact (isMultiplicative_twistedZeta χ).mul

/-- Twisted Euler-factor identity over the prime divisors of a nonzero integer `n`. -/
theorem prodPrimeFactors_one_sub_twist {R : Type*} [CommRing R] (χ : ℕ →* R)
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 - χ p * f p) =
      ∑ d ∈ n.divisors, (μ d : R) * χ d * f d := by
  have h := (isMultiplicative_twistRingEndo χ hf).prodPrimeFactors_one_sub
    (twistRingEndo χ f) hn
  simpa [twistRingEndo_apply, mul_assoc] using h

end DirichletTwist

/-! ### 2. Module-Valued Divisor Cycle Convolution and Exact Möbius Deconvolution -/

section ModuleCycleInversion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Twisted divisor-summed cycle-height sequence `A(m) = ∑_{d ∣ m} χ(d) • b(m / d)`. -/
@[expose]
def divisorCycleConv (χ : ℕ →* R) (b : ℕ → M) (m : ℕ) : M :=
  ∑ d ∈ m.divisors, χ d • b (m / d)

/-- Twisted Möbius cycle deconvolution `b(m) = ∑_{d ∣ m} (μ(d) * χ(d)) • A(m / d)`. -/
@[expose]
def mobiusCycleDeconv (χ : ℕ →* R) (A : ℕ → M) (m : ℕ) : M :=
  ∑ d ∈ m.divisors, ((μ d : R) * χ d) • A (m / d)

@[simp] theorem divisorCycleConv_zero (χ : ℕ →* R) (b : ℕ → M) : divisorCycleConv χ b 0 = 0 := by
  simp [divisorCycleConv]

@[simp] theorem mobiusCycleDeconv_zero (χ : ℕ →* R) (A : ℕ → M) : mobiusCycleDeconv χ A 0 = 0 := by
  simp [mobiusCycleDeconv]

@[simp] theorem divisorCycleConv_one (χ : ℕ →* R) (b : ℕ → M) : divisorCycleConv χ b 1 = b 1 := by
  simp [divisorCycleConv]

@[simp] theorem mobiusCycleDeconv_one (χ : ℕ →* R) (A : ℕ → M) : mobiusCycleDeconv χ A 1 = A 1 := by
  simp [mobiusCycleDeconv]

theorem divisorCycleConv_eq_antidiagonal (χ : ℕ →* R) (b : ℕ → M) (m : ℕ) :
    divisorCycleConv χ b m = ∑ p ∈ m.divisorsAntidiagonal, χ p.1 • b p.2 := by
  rw [divisorCycleConv, ← Nat.sum_divisorsAntidiagonal (fun d q ↦ χ d • b q)]

theorem mobiusCycleDeconv_eq_antidiagonal (χ : ℕ →* R) (A : ℕ → M) (m : ℕ) :
    mobiusCycleDeconv χ A m =
      ∑ p ∈ m.divisorsAntidiagonal, ((μ p.1 : R) * χ p.1) • A p.2 := by
  rw [mobiusCycleDeconv, ← Nat.sum_divisorsAntidiagonal (fun d q ↦ ((μ d : R) * χ d) • A q)]

theorem divisorCycleConv_add (χ : ℕ →* R) (b₁ b₂ : ℕ → M) (m : ℕ) :
    divisorCycleConv χ (b₁ + b₂) m = divisorCycleConv χ b₁ m + divisorCycleConv χ b₂ m := by
  simp [divisorCycleConv, smul_add, Finset.sum_add_distrib]

theorem mobiusCycleDeconv_add (χ : ℕ →* R) (A₁ A₂ : ℕ → M) (m : ℕ) :
    mobiusCycleDeconv χ (A₁ + A₂) m = mobiusCycleDeconv χ A₁ m + mobiusCycleDeconv χ A₂ m := by
  simp [mobiusCycleDeconv, smul_add, Finset.sum_add_distrib]

theorem divisorCycleConv_sub (χ : ℕ →* R) (b₁ b₂ : ℕ → M) (m : ℕ) :
    divisorCycleConv χ (b₁ - b₂) m = divisorCycleConv χ b₁ m - divisorCycleConv χ b₂ m := by
  simp [divisorCycleConv, smul_sub, Finset.sum_sub_distrib]

theorem mobiusCycleDeconv_sub (χ : ℕ →* R) (A₁ A₂ : ℕ → M) (m : ℕ) :
    mobiusCycleDeconv χ (A₁ - A₂) m = mobiusCycleDeconv χ A₁ m - mobiusCycleDeconv χ A₂ m := by
  simp [mobiusCycleDeconv, smul_sub, Finset.sum_sub_distrib]

theorem divisorCycleConv_smul (χ : ℕ →* R) (c : R) (b : ℕ → M) (m : ℕ) :
    divisorCycleConv χ (c • b) m = c • divisorCycleConv χ b m := by
  simp only [divisorCycleConv, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem mobiusCycleDeconv_smul (χ : ℕ →* R) (c : R) (A : ℕ → M) (m : ℕ) :
    mobiusCycleDeconv χ (c • A) m = c • mobiusCycleDeconv χ A m := by
  simp only [mobiusCycleDeconv, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Compatibility of `divisorCycleConv` with `ArithmeticFunction` convolution. -/
theorem divisorCycleConv_coe_eq_mul (χ : ℕ →* R) (b : ArithmeticFunction R) (m : ℕ) :
    divisorCycleConv χ b m = (twistedZeta χ * b) m := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rw [divisorCycleConv_eq_antidiagonal, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 := (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).ne'
  simp [twistedZeta_apply_ne_zero χ hp1]

/-- Compatibility of `mobiusCycleDeconv` with `ArithmeticFunction` convolution. -/
theorem mobiusCycleDeconv_coe_eq_mul (χ : ℕ →* R) (A : ArithmeticFunction R) (m : ℕ) :
    mobiusCycleDeconv χ A m = (twistedMoebius χ * A) m := by
  rw [mobiusCycleDeconv_eq_antidiagonal, ArithmeticFunction.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [twistedMoebius_apply]

/-- Auxiliary associativity of `ArithmeticFunction R` acting on `ArithmeticFunction M`. -/
private theorem arith_mul_smul (f g : ArithmeticFunction R) (v : ArithmeticFunction M) :
    (f * g) • v = f • (g • v) := by
  ext n
  simp only [ArithmeticFunction.smul_apply, ArithmeticFunction.mul_apply]
  trans ∑ x ∈ n.divisorsAntidiagonal, ∑ y ∈ x.1.divisorsAntidiagonal, f y.1 • g y.2 • v x.2
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun y _ ↦ mul_smul (f y.1) (g y.2) (v x.2)
  · symm
    trans ∑ x ∈ n.divisorsAntidiagonal, ∑ y ∈ x.2.divisorsAntidiagonal, f x.1 • g y.1 • v y.2
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun ⟨⟨a, _⟩, ⟨b, c⟩⟩ _ ↦ ⟨⟨a * b, c⟩, ⟨a, b⟩⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
      · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ h
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at h ⊢
        exact ⟨⟨by rw [mul_assoc, h.2.1, h.1.1], h.1.2⟩, trivial,
          mul_ne_zero (left_ne_zero_of_mul (h.1.1 ▸ h.1.2))
            (left_ne_zero_of_mul (h.2.1 ▸ right_ne_zero_of_mul (h.1.1 ▸ h.1.2)))⟩
      · rintro ⟨⟨a₁, bc₁⟩, ⟨b₁, c₁⟩⟩ h₁ ⟨⟨a₂, bc₂⟩, ⟨b₂, c₂⟩⟩ h₂ heq
        simp only [Sigma.mk.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨_, rfl⟩, heq2⟩ := heq
        obtain ⟨rfl, rfl⟩ := eq_of_heq heq2
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at h₁ h₂
        obtain rfl : bc₁ = bc₂ := h₁.2.1.symm.trans h₂.2.1
        rfl
      · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ h
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at h
        refine ⟨⟨⟨a, b * c⟩, ⟨b, c⟩⟩, ?_, by simp [h.2.1]⟩
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal]
        exact ⟨⟨by rw [← mul_assoc, h.2.1, h.1.1], h.1.2⟩, trivial,
          mul_ne_zero (right_ne_zero_of_mul (h.2.1 ▸ h.2.2))
            (right_ne_zero_of_mul (h.1.1 ▸ h.1.2))⟩

private theorem one_arith_smul_apply (v : ArithmeticFunction M) (m : ℕ) :
    ((1 : ArithmeticFunction R) • v) m = v m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ArithmeticFunction.smul_apply, Finset.sum_eq_single (1, m)]
    · simp
    · intro p hp hne
      have hp1 : p.1 ≠ 1 := fun h1 ↦ hne <| Prod.ext h1 <| by
        simpa [h1] using (Nat.mem_divisorsAntidiagonal.mp hp).1
      simp [ArithmeticFunction.one_apply_ne hp1]
    · exact fun hmem ↦ False.elim (hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul m, hm⟩))

/-- **Exact Twisted Möbius Deconvolution**: applying `mobiusCycleDeconv χ` to
`divisorCycleConv χ b` recovers `b(m)` for every `m > 0`. -/
theorem mobiusCycleDeconv_divisorCycleConv (χ : ℕ →* R) (b : ℕ → M) {m : ℕ} (hm : 0 < m) :
    mobiusCycleDeconv χ (divisorCycleConv χ b) m = b m := by
  let b' : ArithmeticFunction M := ⟨fun n ↦ if n = 0 then 0 else b n, by simp⟩
  have hconv : ∀ n > 0, divisorCycleConv χ b n = (twistedZeta χ • b') n := fun n _ ↦ by
    rw [divisorCycleConv_eq_antidiagonal, ArithmeticFunction.smul_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 := (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).ne'
    have hp2 := (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).ne'
    simp [b', twistedZeta_apply_ne_zero χ hp1, hp2]
  calc mobiusCycleDeconv χ (divisorCycleConv χ b) m
    _ = (twistedMoebius χ • (twistedZeta χ • b')) m := by
        rw [mobiusCycleDeconv_eq_antidiagonal, ArithmeticFunction.smul_apply]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hconv p.2 (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)),
          twistedMoebius_apply]
    _ = ((twistedMoebius χ * twistedZeta χ) • b') m := by rw [arith_mul_smul]
    _ = b m := by rw [twistedMoebius_mul_twistedZeta, one_arith_smul_apply]; simp [b', hm.ne']

/-- **Exact Converse Convolution**: applying `divisorCycleConv χ` to `mobiusCycleDeconv χ A`
recovers `A(m)` for every `m > 0`. -/
theorem divisorCycleConv_mobiusCycleDeconv (χ : ℕ →* R) (A : ℕ → M) {m : ℕ} (hm : 0 < m) :
    divisorCycleConv χ (mobiusCycleDeconv χ A) m = A m := by
  let A' : ArithmeticFunction M := ⟨fun n ↦ if n = 0 then 0 else A n, by simp⟩
  have hdeconv : ∀ n > 0, mobiusCycleDeconv χ A n = (twistedMoebius χ • A') n := fun n _ ↦ by
    rw [mobiusCycleDeconv_eq_antidiagonal, ArithmeticFunction.smul_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 := (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).ne'
    simp [A', twistedMoebius_apply, hp2]
  calc divisorCycleConv χ (mobiusCycleDeconv χ A) m
    _ = (twistedZeta χ • (twistedMoebius χ • A')) m := by
        rw [divisorCycleConv_eq_antidiagonal, ArithmeticFunction.smul_apply]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 := (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).ne'
        rw [hdeconv p.2 (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)),
          twistedZeta_apply_ne_zero χ hp1]
    _ = ((twistedZeta χ * twistedMoebius χ) • A') m := by rw [arith_mul_smul]
    _ = A m := by rw [twistedZeta_mul_twistedMoebius, one_arith_smul_apply]; simp [A', hm.ne']

/-- **Twisted Möbius Inversion Equivalence** for arbitrary `R`-module sequences. -/
theorem eq_divisorCycleConv_iff_eq_mobiusCycleDeconv (χ : ℕ →* R) (A b : ℕ → M) :
    (∀ m > 0, A m = divisorCycleConv χ b m) ↔
      (∀ m > 0, b m = mobiusCycleDeconv χ A m) := by
  constructor <;> intro h m hm
  · have hcongr : mobiusCycleDeconv χ A m = mobiusCycleDeconv χ (divisorCycleConv χ b) m := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
      rw [h (m / d) hpos]
    rw [hcongr, mobiusCycleDeconv_divisorCycleConv χ b hm]
  · have hcongr : divisorCycleConv χ b m = divisorCycleConv χ (mobiusCycleDeconv χ A) m := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
      rw [h (m / d) hpos]
    rw [hcongr, divisorCycleConv_mobiusCycleDeconv χ A hm]

/-- Bundled `R`-linear automorphism of the zero-anchored sequence submodule
`ker (proj 0 : (ℕ → M) →ₗ[R] M)` given by `divisorCycleConv χ` and `mobiusCycleDeconv χ`. -/
@[expose]
def divisorCycleLinearEquiv (χ : ℕ →* R) :
    LinearMap.ker (LinearMap.proj (0 : ℕ) : (ℕ → M) →ₗ[R] M) ≃ₗ[R]
      LinearMap.ker (LinearMap.proj (0 : ℕ) : (ℕ → M) →ₗ[R] M) where
  toFun b := ⟨divisorCycleConv χ b.1, divisorCycleConv_zero χ b.1⟩
  invFun A := ⟨mobiusCycleDeconv χ A.1, mobiusCycleDeconv_zero χ A.1⟩
  map_add' b₁ b₂ := by ext m; exact divisorCycleConv_add χ b₁.1 b₂.1 m
  map_smul' c b := by ext m; exact divisorCycleConv_smul χ c b.1 m
  left_inv b := by
    ext m
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · have h0 : b.1 0 = 0 := b.2; simp [h0]
    · exact mobiusCycleDeconv_divisorCycleConv χ b.1 hm
  right_inv A := by
    ext m
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · have h0 : A.1 0 = 0 := A.2; simp [h0]
    · exact divisorCycleConv_mobiusCycleDeconv χ A.1 hm

end ModuleCycleInversion

/-! ### 3. Prime-Power Valuation-Weighted Kudla–Rapoport Local Intersection Multiplicities -/

section KudlaRapoportMultiplicity

/-- Valuation-weighted local Kudla–Rapoport cycle multiplicity
`K_{χ, p}(m) = ∑_{d ∣ m} χ(d) v_p(m / d)` attached to a prime `p` and character twist `χ`. -/
@[expose]
def krLocalValuationMult (χ : ℕ →* ℤ) (p m : ℕ) : ℤ :=
  divisorCycleConv χ (fun n ↦ (n.factorization p : ℤ)) m

/-- Prime-power expansion of `krLocalValuationMult` at `m = p ^ e`. -/
theorem krLocalValuationMult_prime_pow (χ : ℕ →* ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    krLocalValuationMult χ p (p ^ e) =
      ∑ j ∈ Finset.range (e + 1), χ p ^ j * ((e - j : ℕ) : ℤ) := by
  rw [krLocalValuationMult, divisorCycleConv, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.pow_div hle hp.pos, hp.factorization_pow, Finsupp.single_eq_same, map_pow, smul_eq_mul]

/-- **Ramified Local Kudla–Rapoport Multiplicity** (`χ(p) = 0`):
`K_{χ, p}(p^e) = e`. -/
theorem krLocalValuationMult_prime_pow_ramified {χ : ℕ →* ℤ} {p : ℕ} (hp : p.Prime)
    (hχ : χ p = 0) (e : ℕ) :
    krLocalValuationMult χ p (p ^ e) = e := by
  rw [krLocalValuationMult_prime_pow χ hp e, Finset.sum_range_succ']
  simp [hχ]

/-- **Split Local Kudla–Rapoport Multiplicity** (`χ(p) = 1`):
`K_{χ, p}(p^e) = e * (e + 1) / 2`. -/
theorem krLocalValuationMult_prime_pow_split {χ : ℕ →* ℤ} {p : ℕ} (hp : p.Prime)
    (hχ : χ p = 1) (e : ℕ) :
    krLocalValuationMult χ p (p ^ e) = ((e * (e + 1) / 2 : ℕ) : ℤ) := by
  rw [krLocalValuationMult_prime_pow χ hp e]
  induction e with
  | zero => simp
  | succ e ih =>
    have hsum : ∑ j ∈ Finset.range (e + 1 + 1), χ p ^ j * ((e + 1 - j : ℕ) : ℤ) =
        ((e + 1 : ℕ) : ℤ) + ∑ j ∈ Finset.range (e + 1), χ p ^ j * ((e - j : ℕ) : ℤ) := by
      rw [Finset.sum_range_succ']
      simp [hχ, add_comm]
    rw [hsum, ih]
    have hdiv : (e + 1) * (e + 2) / 2 = e * (e + 1) / 2 + (e + 1) := by
      have hmul : (e + 1) * (e + 2) = e * (e + 1) + 2 * (e + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ two_pos]
    push_cast [hdiv]
    ring

/-- **Inert Local Kudla–Rapoport Multiplicity** (`χ(p) = -1`):
`K_{χ, p}(p^e) = (e + 1) / 2`, recovering Gross–Keating / Kudla–Rapoport's local orbital
intersection multiplicity `k` at odd valuation `e = 2k - 1`. -/
theorem krLocalValuationMult_prime_pow_inert {χ : ℕ →* ℤ} {p : ℕ} (hp : p.Prime)
    (hχ : χ p = -1) (e : ℕ) :
    krLocalValuationMult χ p (p ^ e) = (((e + 1) / 2 : ℕ) : ℤ) := by
  rw [krLocalValuationMult_prime_pow χ hp e]
  have hstep : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * ((n - j : ℕ) : ℤ) =
      (((n + 1) / 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | m
      · simp
      · decide
      · have hsplit :
            ∑ j ∈ Finset.range (m + 2 + 1), (-1 : ℤ) ^ j * ((m + 2 - j : ℕ) : ℤ) =
              1 + ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * ((m - j : ℕ) : ℤ) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [pow_zero, one_mul, tsub_zero]
          have htail : ∑ k ∈ Finset.range (m + 1),
              (-1 : ℤ) ^ (k + 1 + 1) * ((m + 2 - (k + 1 + 1) : ℕ) : ℤ) =
              ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * ((m - k : ℕ) : ℤ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hp2 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by rw [pow_add]; ring
            have hsub : m + 2 - (k + 2) = m - k := by omega
            rw [hp2, hsub]
          rw [htail]
          push_cast
          ring
        rw [hsplit, ih m (by omega)]
        have hdiv : (m + 3) / 2 = (m + 1) / 2 + 1 := by omega
        push_cast [hdiv]
        ring
  simpa [hχ] using hstep e

/-- **Coprime Away-From-`p` Factorization**: when `p ∤ q` (`q > 0`), the global valuation
multiplicity at `p^e * q` factors into the away-from-`p` character divisor sum `(∑_{d ∣ q} χ(d))`
times the local Kudla–Rapoport multiplicity at `p^e`. -/
theorem krLocalValuationMult_mul_coprime (χ : ℕ →* ℤ) {p q : ℕ} (hp : p.Prime)
    (hq : 0 < q) (hpq : ¬ p ∣ q) (e : ℕ) :
    krLocalValuationMult χ p (p ^ e * q) =
      (∑ d₂ ∈ q.divisors, χ d₂) * krLocalValuationMult χ p (p ^ e) := by
  have hcop : Nat.Coprime (p ^ e) q := (hp.coprime_iff_not_dvd.mpr hpq).pow_left e
  have hbij : ∑ d ∈ (p ^ e * q).divisors, χ d • ((p ^ e * q / d).factorization p : ℤ) =
      ∑ x ∈ (p ^ e).divisors ×ˢ q.divisors,
        χ (x.1 * x.2) • ((p ^ e * q / (x.1 * x.2)).factorization p : ℤ) := by
    symm
    refine Finset.sum_nbij (fun x ↦ x.1 * x.2) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨d₁, d₂⟩ hx
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hx
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd₁)
        (Nat.dvd_of_mem_divisors hd₂), (mul_pos (pow_pos hp.pos e) hq).ne'⟩
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp h₁
      obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp h₂
      have ha₁_dvd := Nat.dvd_of_mem_divisors ha₁
      have hb₁_dvd := Nat.dvd_of_mem_divisors hb₁
      have ha₂_dvd := Nat.dvd_of_mem_divisors ha₂
      have hb₂_dvd := Nat.dvd_of_mem_divisors hb₂
      have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
        ((hcop.coprime_dvd_left ha₁_dvd |>.coprime_dvd_right hb₂_dvd).dvd_of_dvd_mul_right
          ⟨b₁, heq.symm⟩)
        ((hcop.coprime_dvd_left ha₂_dvd |>.coprime_dvd_right hb₁_dvd).dvd_of_dvd_mul_right
          ⟨b₂, heq⟩)
      subst ha_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors ha₁) heq)
    · intro d hd
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (Finset.mem_coe.mp hd)
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd_dvd
      exact ⟨(d₁, d₂), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd₁, (pow_pos hp.pos e).ne'⟩,
          Nat.mem_divisors.mpr ⟨hd₂, hq.ne'⟩⟩), rfl⟩
  rw [krLocalValuationMult, divisorCycleConv, hbij, Finset.sum_product]
  trans ∑ d₁ ∈ (p ^ e).divisors, ∑ d₂ ∈ q.divisors,
      χ d₂ * (χ d₁ * (((p ^ e / d₁).factorization p : ℤ)))
  · refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hd₁_dvd : d₁ ∣ p ^ e := Nat.dvd_of_mem_divisors hd₁
    have hd₂_dvd : d₂ ∣ q := Nat.dvd_of_mem_divisors hd₂
    have hdiv : p ^ e * q / (d₁ * d₂) = (p ^ e / d₁) * (q / d₂) :=
      Nat.mul_div_mul_comm hd₁_dvd hd₂_dvd
    have hp_ndvd_quot : ¬ p ∣ (q / d₂) := fun h ↦
      hpq (dvd_trans h (Nat.div_dvd_of_dvd hd₂_dvd))
    have hq_pos : 0 < q / d₂ :=
      Nat.div_pos (Nat.le_of_dvd hq hd₂_dvd) (Nat.pos_of_mem_divisors hd₂)
    have hp1_pos : 0 < p ^ e / d₁ :=
      Nat.div_pos (Nat.le_of_dvd (pow_pos hp.pos e) hd₁_dvd) (Nat.pos_of_mem_divisors hd₁)
    have hfac : ((p ^ e / d₁) * (q / d₂)).factorization p = (p ^ e / d₁).factorization p := by
      rw [Nat.factorization_mul hp1_pos.ne' hq_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_quot, add_zero]
    rw [hdiv, hfac, map_mul, smul_eq_mul]
    ring
  · simp_rw [← Finset.sum_mul, ← Finset.mul_sum, krLocalValuationMult, divisorCycleConv,
      smul_eq_mul]

/-- Twisted Möbius deconvolution of `krLocalValuationMult χ p` recovers the exact `p`-adic
valuation `v_p(m)` for every `m > 0`. -/
theorem mobiusCycleDeconv_krLocalValuationMult (χ : ℕ →* ℤ) (p : ℕ) {m : ℕ} (hm : 0 < m) :
    mobiusCycleDeconv χ (krLocalValuationMult χ p) m = (m.factorization p : ℤ) := by
  exact mobiusCycleDeconv_divisorCycleConv χ (fun n ↦ (n.factorization p : ℤ)) hm

/-- Global logarithmic cycle-height sequence `A_log(m) = ∑_{d ∣ m} χ(d) log(m / d)`. -/
@[expose]
def globalLogCycleHeight (χ : ℕ →* ℝ) (m : ℕ) : ℝ :=
  divisorCycleConv χ (fun n ↦ Real.log n) m

/-- Double deconvolution `(mobiusCycleDeconv 1 ∘ mobiusCycleDeconv χ)` of the global logarithmic
cycle height `globalLogCycleHeight χ` isolates the von Mangoldt prime-power weight `Λ(m)`. -/
theorem double_mobiusCycleDeconv_globalLogCycleHeight (χ : ℕ →* ℝ) {m : ℕ} (hm : 0 < m) :
    mobiusCycleDeconv (1 : ℕ →* ℝ) (mobiusCycleDeconv χ (globalLogCycleHeight χ)) m =
      ArithmeticFunction.vonMangoldt m := by
  have hcongr : mobiusCycleDeconv (1 : ℕ →* ℝ) (mobiusCycleDeconv χ (globalLogCycleHeight χ)) m =
      mobiusCycleDeconv (1 : ℕ →* ℝ) (ArithmeticFunction.log : ℕ → ℝ) m := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpos : 0 < m / d :=
      Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    unfold globalLogCycleHeight
    rw [mobiusCycleDeconv_divisorCycleConv χ _ hpos, ArithmeticFunction.log_apply]
  rw [hcongr, mobiusCycleDeconv_coe_eq_mul]
  have h1 : twistedMoebius (1 : ℕ →* ℝ) = (μ : ArithmeticFunction ℝ) := by
    ext n
    simp [twistedMoebius]
  rw [h1, ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]

end KudlaRapoportMultiplicity

/-! ### 4. Truncated Selberg and Möbius Sieve Weights (`d ≤ D`) -/

section TruncatedSieveWeights

/-- Predicate that a real sieve weight sequence `lam : ℕ → ℝ` vanishes at `0` and above `D`. -/
@[expose]
def IsSupportedUpTo (D : ℕ) (lam : ℕ → ℝ) : Prop :=
  lam 0 = 0 ∧ ∀ d : ℕ, D < d → lam d = 0

/-- A normalized Selberg sieve weight of level `D` satisfies `lam 0 = 0`, `lam 1 = 1`, and
`lam d = 0` for `d > D`. -/
@[expose]
def IsNormalizedSelbergSieve (D : ℕ) (lam : ℕ → ℝ) : Prop :=
  IsSupportedUpTo D lam ∧ lam 1 = 1

/-- The quadratic Selberg sieve divisor envelope `S_lam(m) = (∑_{d ∣ m} lam(d))²`. -/
@[expose]
def selbergSieveEnvelope (lam : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ d ∈ m.divisors, lam d) ^ 2

theorem selbergSieveEnvelope_nonneg (lam : ℕ → ℝ) (m : ℕ) :
    0 ≤ selbergSieveEnvelope lam m := by
  exact sq_nonneg _

@[simp]
theorem selbergSieveEnvelope_one {lam : ℕ → ℝ} (h1 : lam 1 = 1) :
    selbergSieveEnvelope lam 1 = 1 := by
  simp [selbergSieveEnvelope, h1]

/-- **Selberg Upper-Bound Sieve Majorant**: for any sieve weight with `lam 1 = 1`, the squared
divisor sum `selbergSieveEnvelope lam m` majorizes the coprimality point-mass indicator `1_{m = 1}`
for all `m : ℕ`. -/
theorem indicator_one_le_selbergSieveEnvelope {lam : ℕ → ℝ} (h1 : lam 1 = 1) (m : ℕ) :
    (if m = 1 then (1 : ℝ) else 0) ≤ selbergSieveEnvelope lam m := by
  split_ifs with hm
  · subst hm
    exact le_of_eq (selbergSieveEnvelope_one h1).symm
  · exact selbergSieveEnvelope_nonneg lam m

/-- Bilinear expansion of `selbergSieveEnvelope` and `lcm ≤ D²` support bound. -/
theorem selbergSieveEnvelope_eq_sum_product_and_lcm_le {D : ℕ} {lam : ℕ → ℝ}
    (hsupp : IsSupportedUpTo D lam) (m : ℕ) :
    selbergSieveEnvelope lam m =
        ∑ p ∈ m.divisors ×ˢ m.divisors, lam p.1 * lam p.2 ∧
      ∀ p ∈ m.divisors ×ˢ m.divisors, lam p.1 * lam p.2 ≠ 0 →
        Nat.lcm p.1 p.2 ∣ m ∧ Nat.lcm p.1 p.2 ≤ D ^ 2 := by
  refine ⟨?_, fun p hp hne ↦ ?_⟩
  · rw [selbergSieveEnvelope, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hl1 : lam p.1 ≠ 0 := left_ne_zero_of_mul hne
    have hl2 : lam p.2 ≠ 0 := right_ne_zero_of_mul hne
    have hd1 : p.1 ≤ D := le_of_not_gt fun h ↦ hl1 (hsupp.2 p.1 h)
    have hd2 : p.2 ≤ D := le_of_not_gt fun h ↦ hl2 (hsupp.2 p.2 h)
    refine ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hp1) (Nat.dvd_of_mem_divisors hp2), ?_⟩
    calc Nat.lcm p.1 p.2
      _ ≤ p.1 * p.2 := Nat.div_le_self (p.1 * p.2) (Nat.gcd p.1 p.2)
      _ ≤ D * D := Nat.mul_le_mul hd1 hd2
      _ = D ^ 2 := (sq D).symm

/-- `D`-truncated twisted Möbius deconvolution `∑_{d ∣ m, d ≤ D} μ(d) χ(d) A(m / d)`. -/
@[expose]
def truncMobiusDeconv (χ : ℕ →* ℂ) (D : ℕ) (A : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors with d ≤ D, ((μ d : ℂ) * χ d) * A (m / d)

/-- Remainder of `D`-truncated twisted Möbius deconvolution
`∑_{d ∣ m, D < d} μ(d) χ(d) A(m / d)`. -/
@[expose]
def truncMobiusRemainder (χ : ℕ →* ℂ) (D : ℕ) (A : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors with D < d, ((μ d : ℂ) * χ d) * A (m / d)

/-- Exact splitting of `mobiusCycleDeconv` into its `D`-truncated sum plus remainder. -/
theorem mobiusCycleDeconv_eq_trunc_add_remainder (χ : ℕ →* ℂ) (D : ℕ) (A : ℕ → ℂ) (m : ℕ) :
    mobiusCycleDeconv χ A m = truncMobiusDeconv χ D A m + truncMobiusRemainder χ D A m := by
  simp only [mobiusCycleDeconv, smul_eq_mul, truncMobiusDeconv, truncMobiusRemainder]
  have hpart := Finset.sum_filter_add_sum_filter_not m.divisors (fun d ↦ d ≤ D)
    (fun d ↦ ((μ d : ℂ) * χ d) * A (m / d))
  simp only [not_le] at hpart
  exact hpart.symm

/-- Below the sieve cutoff (`m ≤ D`), the truncation remainder vanishes identically. -/
theorem truncMobiusRemainder_eq_zero_of_le (χ : ℕ →* ℂ) {D m : ℕ} (hm : m ≤ D) (A : ℕ → ℂ) :
    truncMobiusRemainder χ D A m = 0 := by
  rw [truncMobiusRemainder]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  obtain ⟨hd_div, hd_gt⟩ := Finset.mem_filter.mp hd
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hd_div
  · exfalso
    exact not_le_of_gt hd_gt ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
      (Nat.dvd_of_mem_divisors hd_div)).trans hm)

/-- Below the sieve cutoff (`m ≤ D`), `truncMobiusDeconv` equals `mobiusCycleDeconv` exactly. -/
theorem truncMobiusDeconv_eq_of_le (χ : ℕ →* ℂ) {D m : ℕ} (hm : m ≤ D) (A : ℕ → ℂ) :
    truncMobiusDeconv χ D A m = mobiusCycleDeconv χ A m := by
  rw [mobiusCycleDeconv_eq_trunc_add_remainder χ D A m,
    truncMobiusRemainder_eq_zero_of_le χ hm A, add_zero]

end TruncatedSieveWeights

/-! ### 5. `L¹` and `L²` Remainder Bounds on Deconvolved Modular-Form Fourier Coefficients -/

section ModularRemainderBounds

/-- Divisor-quotient double-sum reindexing: summing `g(d, m / d)` over `1 ≤ m ≤ M` and divisors
`d ∣ m` with `D < d` equals summing `g(d, q)` over `d ∈ (D, M]` and `1 ≤ q ≤ M / d`. -/
theorem sum_Icc_divisors_gt_eq_sum_Ioc_Icc {α : Type*} [AddCommMonoid α]
    (D M : ℕ) (g : ℕ → ℕ → α) :
    (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors with D < d, g d (m / d)) =
      ∑ d ∈ Finset.Ioc D M, ∑ q ∈ Finset.Icc 1 (M / d), g d q := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun ⟨m, d⟩ _ ↦ ⟨d, m / d⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_Ioc] at h ⊢
    obtain ⟨⟨hm1, hmM⟩, ⟨hd_dvd, hm0⟩, hdD⟩ := h
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm1
    have hd_le_m : d ≤ m := Nat.le_of_dvd hm1 hd_dvd
    exact ⟨⟨hdD, hd_le_m.trans hmM⟩, Nat.div_pos hd_le_m hd_pos, Nat.div_le_div_right hmM⟩
  · rintro ⟨m₁, d₁⟩ h₁ ⟨m₂, d₂⟩ h₂ heq
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨rfl, hq_eq⟩ := heq
    have hdiv₁ : d₁ * (m₁ / d₁) = m₁ :=
      Nat.mul_div_cancel'
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).1)
    have hdiv₂ : d₁ * (m₂ / d₁) = m₂ :=
      Nat.mul_div_cancel'
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).1)
    have hm_eq : m₁ = m₂ := by rw [← hdiv₁, eq_of_heq hq_eq, hdiv₂]
    subst hm_eq
    rfl
  · rintro ⟨d, q⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at h
    obtain ⟨⟨hdD, hdM⟩, hq1, hqM⟩ := h
    have hd_pos : 0 < d := Nat.zero_lt_of_lt hdD
    refine ⟨⟨d * q, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.mul_pos hd_pos hq1, ?_⟩, ⟨⟨q, rfl⟩, (Nat.mul_pos hd_pos hq1).ne'⟩, hdD⟩
      exact (Nat.mul_le_mul_left d hqM).trans (Nat.mul_div_le M d)
    · simp [Nat.mul_div_right q hd_pos]
  · rintro ⟨m, d⟩ _
    rfl

/-- Pointwise norm bound `‖μ(d) χ(d) z‖ ≤ ‖z‖` when `‖χ(d)‖ ≤ 1`. -/
private theorem norm_moebius_twist_mul_le {χ : ℕ →* ℂ} {d : ℕ} (hχ : ‖χ d‖ ≤ 1) (z : ℂ) :
    ‖((μ d : ℂ) * χ d) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_mul]
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hχ_nn : 0 ≤ ‖χ d‖ := norm_nonneg _
  have hprod : ‖(μ d : ℂ)‖ * ‖χ d‖ ≤ 1 := by nlinarith
  exact mul_le_of_le_one_left (norm_nonneg z) hprod

/-- **`L¹` Truncation Remainder Bound**: for any unit-bounded twist `χ` (`‖χ(d)‖ ≤ 1` for `d ≥ 1`),
the `L¹` norm of `truncMobiusRemainder χ D A` on `[1, M]` is bounded by the double tail sum
`∑_{D < d ≤ M} ∑_{1 ≤ q ≤ M / d} ‖A(q)‖`. -/
theorem sum_norm_truncMobiusRemainder_le {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (D M : ℕ) (A : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 M, ‖truncMobiusRemainder χ D A m‖ ≤
      ∑ d ∈ Finset.Ioc D M, ∑ q ∈ Finset.Icc 1 (M / d), ‖A q‖ := by
  rw [← sum_Icc_divisors_gt_eq_sum_Ioc_Icc D M (fun _ q ↦ ‖A q‖)]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd1 : d ≥ 1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  exact norm_moebius_twist_mul_le (hχ d hd1) (A (m / d))

/-- Finite Cauchy–Schwarz inequality `(∑_{i ∈ s} f i)² ≤ s.card * ∑_{i ∈ s} (f i)²` on `ℝ`. -/
private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa using h

/-- **`L²` Truncation Remainder Bound**: for any unit-bounded twist `χ`, the `L²` energy of
`truncMobiusRemainder χ D A` over `1 ≤ m ≤ M` is bounded by
`M * ∑_{D < d ≤ M} ∑_{1 ≤ q ≤ M / d} ‖A(q)‖²`. -/
theorem sum_norm_sq_truncMobiusRemainder_le {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (D M : ℕ) (A : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 M, ‖truncMobiusRemainder χ D A m‖ ^ 2 ≤
      (M : ℝ) * ∑ d ∈ Finset.Ioc D M, ∑ q ∈ Finset.Icc 1 (M / d), ‖A q‖ ^ 2 := by
  rw [← sum_Icc_divisors_gt_eq_sum_Ioc_Icc D M (fun _ q ↦ ‖A q‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
  let S := {d ∈ m.divisors | D < d}
  have h1 : ‖truncMobiusRemainder χ D A m‖ ≤ ∑ d ∈ S, ‖A (m / d)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    exact norm_moebius_twist_mul_le (hχ d (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1)) _
  have hsq : ‖truncMobiusRemainder χ D A m‖ ^ 2 ≤ (∑ d ∈ S, ‖A (m / d)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcard : (S.card : ℝ) ≤ M := by
    have hsub : S ⊆ Finset.Icc 1 m := fun d hd ↦ by
      have hd_div := (Finset.mem_filter.mp hd).1
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_div,
        Nat.le_of_dvd hm1 (Nat.dvd_of_mem_divisors hd_div)⟩
    have hc : S.card ≤ m := (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hc.trans hmM
  exact hsq.trans ((sq_sum_le_card_mul_sum_sq S _).trans
    (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

private theorem sum_Ioc_Icc_norm_sq_le_range (D M : ℕ) (A : ℕ → ℂ) :
    ∑ d ∈ Finset.Ioc D M, ∑ q ∈ Finset.Icc 1 (M / d), ‖A q‖ ^ 2 ≤
      ((M - D : ℕ) : ℝ) * ∑ q ∈ Finset.range (M / (D + 1) + 1), ‖A q‖ ^ 2 := by
  calc ∑ d ∈ Finset.Ioc D M, ∑ q ∈ Finset.Icc 1 (M / d), ‖A q‖ ^ 2
    _ ≤ ∑ _d ∈ Finset.Ioc D M, ∑ q ∈ Finset.range (M / (D + 1) + 1), ‖A q‖ ^ 2 := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd1 : D + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun _ _ _ ↦ sq_nonneg _
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le
          ((Finset.mem_Icc.mp hq).2.trans (Nat.div_le_div_left hd1 (Nat.succ_pos D)))
    _ = ((M - D : ℕ) : ℝ) * ∑ q ∈ Finset.range (M / (D + 1) + 1), ‖A q‖ ^ 2 := by
        simp [Nat.card_Ioc]

/-- **Horizontal-Line Bessel `L²` Bound on Truncated Möbius Remainders**: for any `h`-periodic
holomorphic function `f : ℍ → ℂ` bounded at `i∞` and any height `y > 0`, the `L²` remainder of its
`D`-truncated deconvolved `q`-expansion is explicitly controlled by the horizontal-line mean square
`h⁻¹ * ∫ x in 0..h, ‖f(x + i y)‖²`. -/
theorem sum_norm_sq_truncMobiusRemainder_qExpansion_le {χ : ℕ →* ℂ}
    (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1) {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) h) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) {y : ℝ} (hy : 0 < y) (D M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M,
        ‖truncMobiusRemainder χ D (fun n ↦ (UpperHalfPlane.qExpansion h f).coeff n) m‖ ^ 2 ≤
      (M : ℝ) * ((M - D : ℕ) : ℝ) *
        (Real.exp (4 * π * ((M / (D + 1) + 1 : ℕ) : ℝ) * y / h) *
          (h⁻¹ * ∫ x in 0..h, ‖f ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2)) := by
  let A := fun n ↦ (UpperHalfPlane.qExpansion h f).coeff n
  let Q := M / (D + 1) + 1
  have hbessel := UpperHalfPlane.sum_range_norm_sq_qExpansion_coeff_le hh hfper hfhol hfbdd hy Q
  refine (sum_norm_sq_truncMobiusRemainder_le hχ D M A).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum_Ioc_Icc_norm_sq_le_range D M A).trans
    (mul_le_mul_of_nonneg_left hbessel (Nat.cast_nonneg _))) (Nat.cast_nonneg M)

/-- **Weight-`k` Cusp-Form `L²` Remainder Bound**: for any weight-`k` cusp form `f` on an
arithmetic subgroup `Γ` with strict period `h > 0`, there exists `C ≥ 0` such that for all `D, M`,
the `L²` norm squared of `truncMobiusRemainder` is `≤ C * M * (M - D) * (M / (D + 1) + 1)^k`. -/
theorem exists_cuspForm_truncMobiusRemainder_l2_bound {χ : ℕ →* ℂ}
    (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1) {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)}
    [Γ.IsArithmetic] {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ (k : ℤ)] (f : F)
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D M : ℕ,
      ∑ m ∈ Finset.Icc 1 M,
          ‖truncMobiusRemainder χ D (fun n ↦ (UpperHalfPlane.qExpansion h f).coeff n) m‖ ^ 2 ≤
        C * (M : ℝ) * ((M - D : ℕ) : ℝ) * ((M / (D + 1) + 1 : ℕ) : ℝ) ^ k := by
  obtain ⟨C₀, hC₀⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods f hh hΓ
  refine ⟨max C₀ 0, le_max_right _ _, fun D M ↦ ?_⟩
  let A := fun n ↦ (UpperHalfPlane.qExpansion h f).coeff n
  let Q := M / (D + 1) + 1
  have hQ : ∑ n ∈ Finset.range Q, ‖A n‖ ^ 2 ≤ max C₀ 0 * (Q : ℝ) ^ k :=
    (hC₀ Q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine (sum_norm_sq_truncMobiusRemainder_le hχ D M A).trans ?_
  have hsum := (sum_Ioc_Icc_norm_sq_le_range D M A).trans
    (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _))
  calc (M : ℝ) * ∑ d ∈ Finset.Ioc D M, ∑ q ∈ Finset.Icc 1 (M / d), ‖A q‖ ^ 2
    _ ≤ (M : ℝ) * (((M - D : ℕ) : ℝ) * (max C₀ 0 * (Q : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg M)
    _ = max C₀ 0 * (M : ℝ) * ((M - D : ℕ) : ℝ) * (Q : ℝ) ^ k := by ring

end ModularRemainderBounds

/-! ### 6. Preservation of Hecke and Petersson Orthogonality Against Eisenstein Main Terms -/

section HeckePeterssonOrthogonality

/-- Twisted Eisenstein divisor power sum `σ_{r, χ}(m) = ∑_{d ∣ m} χ(d) (m / d)^r`. -/
@[expose]
def twistedDivisorPowerSum (χ : ℕ →* ℂ) (r m : ℕ) : ℂ :=
  divisorCycleConv χ (fun n ↦ (n : ℂ) ^ r) m

/-- **Eisenstein Main-Term Deconvolution Collapse**: twisted Möbius deconvolution collapses the
composite divisor sum `σ_{r, χ}(m)` to the pure monomial `m^r` for every `m > 0`. -/
theorem mobiusCycleDeconv_twistedDivisorPowerSum (χ : ℕ →* ℂ) (r : ℕ) {m : ℕ} (hm : 0 < m) :
    mobiusCycleDeconv χ (twistedDivisorPowerSum χ r) m = (m : ℂ) ^ r := by
  exact mobiusCycleDeconv_divisorCycleConv χ (fun n ↦ (n : ℂ) ^ r) hm

/-- **Petersson Exponential Decay of Cuspidal Remainders**: if `ϕ` and an Eisenstein main term `E`
are weight-`k` modular forms whose difference `ϕ - E` vanishes at `i∞`, then the Petersson
integrand `petersson k (ϕ - E) E` decays exponentially at `i∞`. -/
theorem petersson_cuspidal_remainder_exp_decay (k : ℤ)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))
    [Fact (IsCusp OnePoint.infty Γ)] [Γ.HasDetPlusMinusOne] [DiscreteTopology Γ]
    (ϕ E : ModularForm Γ k) (hcusp : IsZeroAtImInfty ((ϕ - E : ModularForm Γ k) : ℍ → ℂ)) :
    ∃ a > 0, UpperHalfPlane.petersson k (ϕ - E : ModularForm Γ k) E
      =O[atImInfty] fun τ ↦ Real.exp (-a * τ.im) :=
  hcusp.petersson_exp_decay_left k Γ E

/-- The Möbius-deconvolved Hecke operator `T̃_{χ, m} = ∑_{d ∣ m} μ(d) χ(d) T_{m / d}` on a `ℂ`-space
`V` carrying a family of Hecke operators `T : ℕ → (V →ₗ[ℂ] V)`. -/
@[expose]
def mobiusHeckeOperator {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : ℕ →* ℂ) (T : ℕ → (V →ₗ[ℂ] V)) (m : ℕ) : V →ₗ[ℂ] V :=
  ∑ d ∈ m.divisors, ((μ d : ℂ) * χ d) • T (m / d)

@[simp]
theorem mobiusHeckeOperator_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : ℕ →* ℂ) (T : ℕ → (V →ₗ[ℂ] V)) (m : ℕ) (v : V) :
    mobiusHeckeOperator χ T m v = mobiusCycleDeconv χ (fun q ↦ T q v) m := by
  simp [mobiusHeckeOperator, mobiusCycleDeconv]

/-- **Hecke–Fourier Compatibility**: if a linear `q`-expansion functional `c₁ : V →ₗ[ℂ] ℂ` extracts
the `m`-th coefficient via `c₁ (T m v) = coeff v m`, then `c₁ (mobiusHeckeOperator χ T m v)` equals
the Möbius-deconvolved Fourier coefficient `mobiusCycleDeconv χ (coeff v) m`. -/
theorem coeff_one_mobiusHeckeOperator {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : ℕ →* ℂ) (T : ℕ → (V →ₗ[ℂ] V)) (c₁ : V →ₗ[ℂ] ℂ) (coeff : V → ℕ → ℂ)
    (hHecke : ∀ q > 0, ∀ v : V, c₁ (T q v) = coeff v q) {m : ℕ} (hm : 0 < m) (v : V) :
    c₁ (mobiusHeckeOperator χ T m v) = mobiusCycleDeconv χ (coeff v) m := by
  rw [mobiusHeckeOperator_apply, mobiusCycleDeconv, map_sum]
  simp only [mobiusCycleDeconv, smul_eq_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hpos : 0 < m / d :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  rw [map_smul, hHecke (m / d) hpos v, smul_eq_mul]

/-- Any `T`-invariant subspace `W ≤ V` is invariant under every `mobiusHeckeOperator χ T m`. -/
theorem mobiusHeckeOperator_mem_of_invariant {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : ℕ →* ℂ) (T : ℕ → (V →ₗ[ℂ] V)) {W : Submodule ℂ V}
    (hinv : ∀ q > 0, ∀ w ∈ W, T q w ∈ W) {m : ℕ} (hm : 0 < m) {w : V} (hw : w ∈ W) :
    mobiusHeckeOperator χ T m w ∈ W := by
  rw [mobiusHeckeOperator_apply, mobiusCycleDeconv]
  refine Submodule.sum_mem W fun d hd ↦ Submodule.smul_mem W _ ?_
  have hpos : 0 < m / d :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  exact hinv (m / d) hpos w hw

/-- **Preservation of Hecke–Petersson Orthogonality**: if an Eisenstein subspace `ℰ` and a cuspidal
subspace `𝒮` of a complex inner-product space `V` are orthogonal and Hecke-invariant, their images
under `mobiusHeckeOperator χ T` remain mutually orthogonal for all positive indices `m, n`. -/
theorem inner_mobiusHeckeOperator_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (χ : ℕ →* ℂ) (T : ℕ → (V →ₗ[ℂ] V))
    {ℰ 𝒮 : Submodule ℂ V} (horth : ∀ e ∈ ℰ, ∀ s ∈ 𝒮, ⟪e, s⟫_ℂ = 0)
    (hℰ : ∀ q > 0, ∀ e ∈ ℰ, T q e ∈ ℰ) (h𝒮 : ∀ q > 0, ∀ s ∈ 𝒮, T q s ∈ 𝒮)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {e s : V} (he : e ∈ ℰ) (hs : s ∈ 𝒮) :
    ⟪mobiusHeckeOperator χ T m e, mobiusHeckeOperator χ T n s⟫_ℂ = 0 :=
  horth _ (mobiusHeckeOperator_mem_of_invariant χ T hℰ hm he)
    _ (mobiusHeckeOperator_mem_of_invariant χ T h𝒮 hn hs)

/-- **Pythagorean Petersson Norm Splitting**: for any decomposition `ϕ = e + s` into orthogonal
Hecke-invariant Eisenstein and cuspidal components, the Petersson norm squared of
`mobiusHeckeOperator χ T m (e + s)` splits additively. -/
theorem norm_sq_mobiusHeckeOperator_add_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (χ : ℕ →* ℂ) (T : ℕ → (V →ₗ[ℂ] V))
    {ℰ 𝒮 : Submodule ℂ V} (horth : ∀ e ∈ ℰ, ∀ s ∈ 𝒮, ⟪e, s⟫_ℂ = 0)
    (hℰ : ∀ q > 0, ∀ e ∈ ℰ, T q e ∈ ℰ) (h𝒮 : ∀ q > 0, ∀ s ∈ 𝒮, T q s ∈ 𝒮)
    {m : ℕ} (hm : 0 < m) {e s : V} (he : e ∈ ℰ) (hs : s ∈ 𝒮) :
    ‖mobiusHeckeOperator χ T m (e + s)‖ ^ 2 =
      ‖mobiusHeckeOperator χ T m e‖ ^ 2 + ‖mobiusHeckeOperator χ T m s‖ ^ 2 := by
  rw [map_add]
  have h0 : ⟪mobiusHeckeOperator χ T m e, mobiusHeckeOperator χ T m s⟫_ℂ = 0 :=
    inner_mobiusHeckeOperator_eq_zero χ T horth hℰ h𝒮 hm hm he hs
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (mobiusHeckeOperator χ T m e) (mobiusHeckeOperator χ T m s) h0

/-- **Cuspidal Petersson Projection Annihilates Eisenstein Main Terms**: pairing any cuspidal vector
`w ∈ 𝒮` against `mobiusHeckeOperator χ T m (e + s)` annihilates the Eisenstein component `e ∈ ℰ`. -/
theorem inner_cuspidal_mobiusHeckeOperator_add {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (χ : ℕ →* ℂ) (T : ℕ → (V →ₗ[ℂ] V))
    {ℰ 𝒮 : Submodule ℂ V} (horth : ∀ e ∈ ℰ, ∀ s ∈ 𝒮, ⟪e, s⟫_ℂ = 0)
    (hℰ : ∀ q > 0, ∀ e ∈ ℰ, T q e ∈ ℰ) {m : ℕ} (hm : 0 < m)
    {w e s : V} (hw : w ∈ 𝒮) (he : e ∈ ℰ) :
    ⟪w, mobiusHeckeOperator χ T m (e + s)⟫_ℂ = ⟪w, mobiusHeckeOperator χ T m s⟫_ℂ := by
  rw [map_add, inner_add_right]
  have hwe : ⟪w, mobiusHeckeOperator χ T m e⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth _ (mobiusHeckeOperator_mem_of_invariant χ T hℰ hm he) w hw,
      map_zero]
  rw [hwe, zero_add]

/-- **Eisenstein Hecke Eigenform Collapse**: on an Eisenstein Hecke eigenform `E` with eigenvalues
`T_q E = σ_{r, χ}(q) • E`, the Möbius-deconvolved Hecke operator acts by the scalar `m^r`. -/
theorem mobiusHeckeOperator_eisenstein_eigenform {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : ℕ →* ℂ) (T : ℕ → (V →ₗ[ℂ] V)) (r : ℕ) (E : V)
    (heig : ∀ q > 0, T q E = twistedDivisorPowerSum χ r q • E) {m : ℕ} (hm : 0 < m) :
    mobiusHeckeOperator χ T m E = (m : ℂ) ^ r • E := by
  rw [mobiusHeckeOperator_apply]
  have hcongr : mobiusCycleDeconv χ (fun q ↦ T q E) m =
      mobiusCycleDeconv χ (fun q ↦ twistedDivisorPowerSum χ r q • E) m := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpos : 0 < m / d :=
      Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    dsimp only
    rw [heig (m / d) hpos]
  rw [hcongr, mobiusCycleDeconv]
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  exact mobiusCycleDeconv_twistedDivisorPowerSum χ r hm

end HeckePeterssonOrthogonality

end PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
