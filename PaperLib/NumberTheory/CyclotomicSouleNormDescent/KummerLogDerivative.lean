module

public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.CircularUnitDistribution
public import PaperLib.NumberTheory.Padics.DirichletLFunction
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-!
# Kummer–Coates–Wiles Logarithmic Derivatives and Non-$p$-th-Power Cyclotomic Units

This module constructs the mod-$p$ reduction homomorphism from $\mathcal{O}_{\mathbb{Q}(\mu_p)}$
to $\mathbb{F}_p[T]/(T^{p-1})$, the Kummer / Coates–Wiles logarithmic derivative homomorphisms
$\varphi_k$ ($1 \le k \le p - 2$), their exact Bernoulli evaluation on circular quotient units
and Teichmüller-projected global cyclotomic units, the unconditional non-$p$-th-power theorem
whenever $p \nmid B_k/k$, and the interpolation formula for the Kubota–Leopoldt $p$-adic
$L$-function `PadicComplex.padicLFunction` at even negative integers. All results are proven
exclusively under standard Lean axioms.

## Main Results

- **Mod-$p$ cyclotomic reduction**: `TruncPoly`, `cyclotomicModPRed`,
  `truncPoly_pow_prime_eq_const`, and `cyclotomicModPRed_eq_const_of_isPowPrime`.
- **Kummer logarithmic derivatives**: `logDerivOp`, `kummerLogDeriv`, `kummerLogDerivHom`,
  `kummerLogDeriv_const`, and `kummerLogDeriv_cyclotomicModPRed_eq_zero_of_isPowPrime`.
- **Exact Bernoulli evaluation & non-$p$-th-power theorems**: `bernoulliDivModP`,
  `kummerLogDeriv_circularQuotientUnit`, `teichmullerCyclotomicUnit`,
  `kummerLogDeriv_teichmullerCyclotomicUnit`, `teichmullerCyclotomicUnit_not_pow_p`,
  and `prod_one_sub_pow_teichmuller_not_pow_p`.
- **$p$-adic $L$-function bridge & witnesses**: `padicLFunction_teichmullerPow_one_sub_even`,
  `witness_bernoulliDivModP_p5_k2`, and `witness_bernoulliDivModP_p7_k4`.
-/

public section

open scoped Polynomial NumberField BigOperators

namespace NumberField.CyclotomicSoule

/-! ### Section 1: Mod-$p$ Cyclotomic Reduction Homomorphism -/

/-- The truncated polynomial ring `𝔽_p[T] / (T ^ (p - 1))`. -/
abbrev TruncPoly (p : ℕ) :=
  (ZMod p)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ (p - 1)}

/-- Canonical quotient ring homomorphism `(ZMod p)[X] →+* TruncPoly p`. -/
noncomputable def truncPolyMk (p : ℕ) : (ZMod p)[X] →+* TruncPoly p :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ (p - 1)})

/-- The generator `T = X mod (X ^ (p - 1))` of `TruncPoly p`. -/
noncomputable def truncT (p : ℕ) : TruncPoly p :=
  truncPolyMk p Polynomial.X

/-- Unfolding lemma for `truncPolyMk`. -/
@[simp]
theorem truncPolyMk_apply (p : ℕ) (f : (ZMod p)[X]) :
    truncPolyMk p f =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ (p - 1)}) f := by
  unfold truncPolyMk; rfl

/-- Unfolding lemma for `truncT`. -/
@[simp]
theorem truncT_def (p : ℕ) : truncT p = truncPolyMk p Polynomial.X := by unfold truncT; rfl

/-- `truncPolyMk p` is surjective. -/
theorem truncPolyMk_surjective (p : ℕ) : Function.Surjective (truncPolyMk p) :=
  Ideal.Quotient.mk_surjective

/-- Kernel characterization of `truncPolyMk p`: `truncPolyMk p f = 0 ↔ X ^ (p - 1) ∣ f`. -/
theorem truncPolyMk_eq_zero_iff (p : ℕ) (f : (ZMod p)[X]) :
    truncPolyMk p f = 0 ↔ (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣ f := by
  rw [truncPolyMk_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Equality characterization in `TruncPoly p`. -/
theorem truncPolyMk_eq_iff (p : ℕ) (f g : (ZMod p)[X]) :
    truncPolyMk p f = truncPolyMk p g ↔ (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣ (f - g) := by
  rw [← sub_eq_zero, ← map_sub, truncPolyMk_eq_zero_iff]

/-- Nilpotence of the generator: `T ^ (p - 1) = 0` in `TruncPoly p`. -/
theorem truncT_pow_pred (p : ℕ) : truncT p ^ (p - 1) = 0 := by
  rw [truncT_def, ← map_pow, truncPolyMk_eq_zero_iff]

/-- Every power `T ^ n` with `p - 1 ≤ n` vanishes in `TruncPoly p`. -/
theorem truncT_pow_eq_zero {p n : ℕ} (hn : p - 1 ≤ n) : truncT p ^ n = 0 := by
  rw [show n = (p - 1) + (n - (p - 1)) by omega, pow_add, truncT_pow_pred, zero_mul]

/-- Characteristic-`p` polynomial identity: in `(ZMod p)[X]`,
`∑ j ∈ Finset.range p, (1 + X) ^ j = X ^ (p - 1)`. -/
theorem geom_sum_one_add_X_eq_X_pow_pred (p : ℕ) [hp : Fact p.Prime] :
    ∑ j ∈ Finset.range p, (1 + Polynomial.X : (ZMod p)[X]) ^ j =
      (Polynomial.X : (ZMod p)[X]) ^ (p - 1) := by
  have hmul : (∑ j ∈ Finset.range p, (1 + Polynomial.X : (ZMod p)[X]) ^ j) * Polynomial.X =
      (Polynomial.X : (ZMod p)[X]) ^ (p - 1) * Polynomial.X := by
    have hgeom := geom_sum_mul (1 + Polynomial.X : (ZMod p)[X]) p
    have hsub : (1 + Polynomial.X : (ZMod p)[X]) - 1 = Polynomial.X := by ring
    rw [hsub] at hgeom
    rw [hgeom, add_pow_char, one_pow, add_sub_cancel_left, ← pow_succ,
      Nat.sub_add_cancel hp.out.pos]
  exact mul_right_cancel₀ Polynomial.X_ne_zero hmul

/-- The `p`-th cyclotomic polynomial vanishes at `1 + T` in `TruncPoly p`. -/
theorem aeval_one_add_truncT_cyclotomic (p : ℕ) [hp : Fact p.Prime] :
    Polynomial.aeval (1 + truncT p) (Polynomial.cyclotomic p ℤ) = 0 := by
  rw [Polynomial.cyclotomic_prime ℤ p, map_sum]
  have hterm : ∀ i ∈ Finset.range p,
      Polynomial.aeval (1 + truncT p) ((Polynomial.X : ℤ[X]) ^ i) =
        truncPolyMk p ((1 + Polynomial.X : (ZMod p)[X]) ^ i) := by
    intro i _
    rw [map_pow, Polynomial.aeval_X, map_pow, map_add, map_one, truncT_def]
  rw [Finset.sum_congr rfl hterm, ← map_sum, geom_sum_one_add_X_eq_X_pow_pred p,
    truncPolyMk_eq_zero_iff]

private lemma exists_cyclotomicPowerBasis (p : ℕ) [hp : Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    ∃ pb : PowerBasis ℤ (𝓞 (CyclotomicField p ℚ)), pb.gen = ζ := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let hζK : IsPrimitiveRoot (ζ : CyclotomicField p ℚ) p :=
    hζ.map_of_injective
      (IsFractionRing.injective (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ))
  refine ⟨hζK.integralPowerBasis, Subtype.ext ?_⟩
  rw [IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

private noncomputable def cyclotomicPowerBasis (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    PowerBasis ℤ (𝓞 (CyclotomicField p ℚ)) :=
  (exists_cyclotomicPowerBasis p ζ hζ).choose

private lemma cyclotomicPowerBasis_gen (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    (cyclotomicPowerBasis p ζ hζ).gen = ζ :=
  (exists_cyclotomicPowerBasis p ζ hζ).choose_spec

private lemma minpoly_cyclotomicPowerBasis_gen (p : ℕ) [hp : Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    minpoly ℤ (cyclotomicPowerBasis p ζ hζ).gen = Polynomial.cyclotomic p ℤ := by
  rw [cyclotomicPowerBasis_gen]
  have hint : IsIntegral ℤ ζ := Algebra.IsIntegral.isIntegral ζ
  have hae : Polynomial.aeval ζ (Polynomial.cyclotomic p ℤ) = 0 := by
    have hroot : (Polynomial.cyclotomic p (𝓞 (CyclotomicField p ℚ))).IsRoot ζ :=
      hζ.isRoot_cyclotomic hp.out.pos
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hroot
  have hdvd : minpoly ℤ ζ ∣ Polynomial.cyclotomic p ℤ :=
    minpoly.isIntegrallyClosed_dvd hint hae
  have hdvdQ : (minpoly ℤ ζ).map (algebraMap ℤ ℚ) ∣ Polynomial.cyclotomic p ℚ := by
    simpa [Polynomial.map_cyclotomic] using Polynomial.map_dvd (algebraMap ℤ ℚ) hdvd
  have hmon1 : ((minpoly ℤ ζ).map (algebraMap ℤ ℚ)).Monic := (minpoly.monic hint).map _
  have hnotunit : ¬ IsUnit ((minpoly ℤ ζ).map (algebraMap ℤ ℚ)) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at h0
    exact (minpoly.natDegree_pos hint).ne' h0
  have hassoc : Associated ((minpoly ℤ ζ).map (algebraMap ℤ ℚ)) (Polynomial.cyclotomic p ℚ) := by
    obtain ⟨g, hg⟩ := hdvdQ
    rcases (Polynomial.cyclotomic.irreducible_rat hp.out.pos).isUnit_or_isUnit hg with hu | hu
    · exact absurd hu hnotunit
    · exact ⟨hu.unit, by rw [hg, IsUnit.unit_spec]⟩
  have heqQ : (minpoly ℤ ζ).map (algebraMap ℤ ℚ) =
      (Polynomial.cyclotomic p ℤ).map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_cyclotomic]
    exact Polynomial.eq_of_monic_of_associated hmon1 (Polynomial.cyclotomic.monic p ℚ) hassoc
  exact Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) heqQ

/-- The canonical mod-`p` reduction ring homomorphism
`ρ_p : 𝓞 (CyclotomicField p ℚ) →+* TruncPoly p` sending a primitive `p`-th root `ζ` to `1 + T`. -/
noncomputable def cyclotomicModPRed (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    𝓞 (CyclotomicField p ℚ) →+* TruncPoly p :=
  ((cyclotomicPowerBasis p ζ hζ).lift (1 + truncT p) (by
    rw [minpoly_cyclotomicPowerBasis_gen p ζ hζ]
    exact aeval_one_add_truncT_cyclotomic p)).toRingHom

/-- `cyclotomicModPRed p ζ hζ` sends `ζ` to `1 + T`. -/
@[simp]
theorem cyclotomicModPRed_zeta (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    cyclotomicModPRed p ζ hζ ζ = 1 + truncT p := by
  unfold cyclotomicModPRed
  have hgen := cyclotomicPowerBasis_gen p ζ hζ
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hgen] using
    PowerBasis.lift_gen (cyclotomicPowerBasis p ζ hζ) (1 + truncT p) (by
      rw [minpoly_cyclotomicPowerBasis_gen p ζ hζ]
      exact aeval_one_add_truncT_cyclotomic p)

/-- Every `p`-th power in `TruncPoly p` is a constant in `ZMod p`. -/
theorem truncPoly_pow_prime_eq_const (p : ℕ) [hp : Fact p.Prime] (x : TruncPoly p) :
    ∃ c : ZMod p, x ^ p = algebraMap (ZMod p) (TruncPoly p) c := by
  obtain ⟨f, rfl⟩ := truncPolyMk_surjective p x
  have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
    rw [add_comm]
    exact (Polynomial.X_mul_divX_add f).symm
  have _ : CharP (TruncPoly p) p := by
    have _ : CharP (ZMod p) p := ZMod.charP p
    refine ⟨fun n ↦ ?_⟩
    rw [← map_natCast (truncPolyMk p), ← Polynomial.C_eq_natCast]
    constructor
    · intro h0
      rw [truncPolyMk_eq_zero_iff] at h0
      by_cases hcn : (n : ZMod p) = 0
      · exact (ZMod.natCast_eq_zero_iff n p).mp hcn
      · obtain ⟨q, hq⟩ := h0
        have hev := congrArg (Polynomial.eval (0 : ZMod p)) hq
        simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne', zero_mul] at hev
        exact absurd hev hcn
    · intro hdvd
      rw [show (n : ZMod p) = 0 from (ZMod.natCast_eq_zero_iff n p).mpr hdvd, map_zero, map_zero]
  refine ⟨f.coeff 0, ?_⟩
  conv_lhs => rw [hsplit]
  rw [map_add, map_mul, add_pow_char, mul_pow, ← truncT_def,
    truncT_pow_eq_zero (Nat.sub_le p 1), zero_mul, add_zero, ← map_pow, ← map_pow, ZMod.pow_card]
  rfl

/-- Integral `p`-th root descent: if a global unit `u : (𝓞 K)ˣ` becomes a `p`-th power in `K`,
then `u` is already a `p`-th power in `(𝓞 K)ˣ`. -/
theorem isUnit_pow_prime_descent {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : 0 < p)
    (u : (𝓞 K)ˣ) {w : K} (hw : ((u : 𝓞 K) : K) = w ^ p) :
    ∃ w₀ : (𝓞 K)ˣ, w₀ ^ p = u := by
  have hint_u : IsIntegral ℤ ((u : 𝓞 K) : K) := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.RingOfIntegers.isIntegral_coe (u : 𝓞 K)
  have hint : IsIntegral ℤ w := IsIntegral.of_pow hp (hw ▸ hint_u)
  let w₁ : 𝓞 K := ⟨w, hint⟩
  have hw₁_pow : w₁ ^ p = (u : 𝓞 K) := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_pow]
    exact hw.symm
  have hu_inv : w₁ * (w₁ ^ (p - 1) * (u⁻¹ : (𝓞 K)ˣ)) = 1 := by
    calc
      w₁ * (w₁ ^ (p - 1) * (u⁻¹ : (𝓞 K)ˣ))
          = (w₁ * w₁ ^ (p - 1)) * (u⁻¹ : (𝓞 K)ˣ) := by ring
      _ = w₁ ^ p * (u⁻¹ : (𝓞 K)ˣ) := by rw [← pow_succ', Nat.sub_add_cancel hp]
      _ = 1 := by rw [hw₁_pow, u.mul_inv]
  refine ⟨⟨w₁, w₁ ^ (p - 1) * (u⁻¹ : (𝓞 K)ˣ), hu_inv, by rw [mul_comm]; exact hu_inv⟩,
    Units.ext ?_⟩
  simpa using hw₁_pow

/-- If `u : (𝓞 (CyclotomicField p ℚ))ˣ` is a `p`-th power in `CyclotomicField p ℚ`, then its
mod-`p` reduction `cyclotomicModPRed p ζ hζ u` is a constant in `ZMod p`. -/
theorem cyclotomicModPRed_eq_const_of_isPowPrime (p : ℕ) [hp : Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (u : (𝓞 (CyclotomicField p ℚ))ˣ) {w : CyclotomicField p ℚ}
    (hw : ((u : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ) = w ^ p) :
    ∃ c : ZMod p,
      cyclotomicModPRed p ζ hζ (u : 𝓞 (CyclotomicField p ℚ)) =
        algebraMap (ZMod p) (TruncPoly p) c := by
  obtain ⟨w₀, hw₀⟩ := isUnit_pow_prime_descent hp.out.pos u hw
  rw [← hw₀, Units.val_pow_eq_pow_val, map_pow]
  exact truncPoly_pow_prime_eq_const p (cyclotomicModPRed p ζ hζ (w₀ : 𝓞 (CyclotomicField p ℚ)))

/-! ### Section 2: Kummer / Coates–Wiles Logarithmic Derivative Homomorphism -/

/-- The logarithmic derivation `D(f) = (1 + X) * f'` on `(ZMod p)[X]`. -/
noncomputable def logDerivOp (p : ℕ) : (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X] where
  toFun f := (1 + Polynomial.X) * Polynomial.derivative f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by simp only [RingHom.id_apply, Polynomial.derivative_smul, mul_smul_comm]

/-- Evaluation formula for `logDerivOp`. -/
@[simp]
theorem logDerivOp_apply (p : ℕ) (f : (ZMod p)[X]) :
    logDerivOp p f = (1 + Polynomial.X) * Polynomial.derivative f := by unfold logDerivOp; rfl

/-- Leibniz rule for `logDerivOp`. -/
theorem logDerivOp_mul (p : ℕ) (f g : (ZMod p)[X]) :
    logDerivOp p (f * g) = logDerivOp p f * g + f * logDerivOp p g := by
  simp only [logDerivOp_apply, Polynomial.derivative_mul]; ring

/-- `logDerivOp` annihilates constants. -/
theorem logDerivOp_C (p : ℕ) (c : ZMod p) : logDerivOp p (Polynomial.C c) = 0 := by
  simp [logDerivOp_apply]

/-- Iterated `logDerivOp` is additive. -/
theorem logDerivOp_iterate_add (p n : ℕ) (f g : (ZMod p)[X]) :
    (logDerivOp p)^[n] (f + g) = (logDerivOp p)^[n] f + (logDerivOp p)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]

/-- Iterated `logDerivOp` preserves subtraction. -/
theorem logDerivOp_iterate_sub (p n : ℕ) (f g : (ZMod p)[X]) :
    (logDerivOp p)^[n] (f - g) = (logDerivOp p)^[n] f - (logDerivOp p)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

/-- Iterated `logDerivOp` sends `0` to `0`. -/
theorem logDerivOp_iterate_zero (p n : ℕ) : (logDerivOp p)^[n] (0 : (ZMod p)[X]) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- If `X ^ m ∣ f` with `1 ≤ m`, then `X ^ (m - 1) ∣ f.derivative`. -/
theorem X_pow_dvd_derivative {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) {f : R[X]}
    (hf : Polynomial.X ^ m ∣ f) :
    Polynomial.X ^ (m - 1) ∣ Polynomial.derivative f := by
  obtain ⟨q, rfl⟩ := hf
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  refine dvd_add ⟨Polynomial.C (m : R) * q, by ring⟩ ?_
  rw [show (Polynomial.X : R[X]) ^ m = Polynomial.X ^ (m - 1) * Polynomial.X by
    rw [← pow_succ, Nat.sub_add_cancel hm]]
  exact ⟨Polynomial.X * Polynomial.derivative q, by ring⟩

/-- Ideal preservation under `logDerivOp`: if `X ^ m ∣ f` and `1 ≤ m`, then
`X ^ (m - 1) ∣ logDerivOp p f`. -/
theorem X_pow_dvd_logDerivOp {p m : ℕ} (hm : 1 ≤ m) {f : (ZMod p)[X]}
    (hf : (Polynomial.X : (ZMod p)[X]) ^ m ∣ f) :
    (Polynomial.X : (ZMod p)[X]) ^ (m - 1) ∣ logDerivOp p f :=
  dvd_mul_of_dvd_right (X_pow_dvd_derivative hm hf) (1 + Polynomial.X)

/-- Iterated ideal preservation: if `X ^ m ∣ f` and `n ≤ m`, then
`X ^ (m - n) ∣ (logDerivOp p)^[n] f`. -/
theorem X_pow_dvd_logDerivOp_iterate {p m n : ℕ} (hn : n ≤ m) {f : (ZMod p)[X]}
    (hf : (Polynomial.X : (ZMod p)[X]) ^ m ∣ f) :
    (Polynomial.X : (ZMod p)[X]) ^ (m - n) ∣ (logDerivOp p)^[n] f := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h2 := X_pow_dvd_logDerivOp (by omega : 1 ≤ m - n) (ih (by omega))
    rwa [show m - n - 1 = m - (n + 1) by omega] at h2

/-- If `X ^ m ∣ f` and `n < m`, then `((logDerivOp p)^[n] f).eval 0 = 0`. -/
theorem eval_zero_logDerivOp_iterate_eq_zero_of_X_pow_dvd {p m n : ℕ} (hn : n < m)
    {f : (ZMod p)[X]} (hf : (Polynomial.X : (ZMod p)[X]) ^ m ∣ f) :
    ((logDerivOp p)^[n] f).eval 0 = 0 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_logDerivOp_iterate (le_of_lt hn) hf
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega : m - n ≠ 0), zero_mul]

private lemma kummerLogDeriv_well_defined {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    {F₁ G₁ F₂ G₂ : (ZMod p)[X]}
    (hF : truncPolyMk p F₁ = truncPolyMk p F₂)
    (hG : truncPolyMk p G₁ = truncPolyMk p G₂) :
    ((logDerivOp p)^[k - 1] (logDerivOp p F₁ * G₁)).eval 0 =
      ((logDerivOp p)^[k - 1] (logDerivOp p F₂ * G₂)).eval 0 := by
  rw [← sub_eq_zero, ← Polynomial.eval_sub, ← logDerivOp_iterate_sub]
  refine eval_zero_logDerivOp_iterate_eq_zero_of_X_pow_dvd (m := p - 2) (by omega) ?_
  have h1 : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣ logDerivOp p (F₁ - F₂) := by
    simpa [show p - 1 - 1 = p - 2 by omega] using
      X_pow_dvd_logDerivOp (by omega : 1 ≤ p - 1) ((truncPolyMk_eq_iff p F₁ F₂).mp hF)
  have h2 : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣ (G₁ - G₂) :=
    dvd_trans (pow_dvd_pow Polynomial.X (by omega)) ((truncPolyMk_eq_iff p G₁ G₂).mp hG)
  rw [show logDerivOp p F₁ * G₁ - logDerivOp p F₂ * G₂ =
      logDerivOp p (F₁ - F₂) * G₁ + logDerivOp p F₂ * (G₁ - G₂) by rw [map_sub]; ring]
  exact dvd_add (dvd_mul_of_dvd_left h1 G₁) (dvd_mul_of_dvd_right h2 _)

/-- The `k`-th Kummer / Coates–Wiles logarithmic derivative `φ_k : (TruncPoly p)ˣ → ZMod p`
for `1 ≤ k ≤ p - 2`, defined by `φ_k(u) = (D^[k - 1] (D(F) * G))(0)` for lifts `F, G` of `u, u⁻¹`.
-/
noncomputable def kummerLogDeriv (p : ℕ) [Fact p.Prime] (k : ℕ) (_hk1 : 1 ≤ k) (_hkp : k ≤ p - 2)
    (u : (TruncPoly p)ˣ) : ZMod p :=
  let F := (truncPolyMk_surjective p (u : TruncPoly p)).choose
  let G := (truncPolyMk_surjective p ((u⁻¹ : (TruncPoly p)ˣ) : TruncPoly p)).choose
  ((logDerivOp p)^[k - 1] (logDerivOp p F * G)).eval 0

/-- Evaluation of `kummerLogDeriv` using any chosen polynomial lifts `F` of `u` and `G` of `u⁻¹`. -/
theorem kummerLogDeriv_eq_eval {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    (u : (TruncPoly p)ˣ) {F G : (ZMod p)[X]}
    (hF : truncPolyMk p F = (u : TruncPoly p))
    (hG : truncPolyMk p G = ((u⁻¹ : (TruncPoly p)ˣ) : TruncPoly p)) :
    kummerLogDeriv p k hk1 hkp u = ((logDerivOp p)^[k - 1] (logDerivOp p F * G)).eval 0 := by
  unfold kummerLogDeriv
  exact kummerLogDeriv_well_defined hk1 hkp
    ((truncPolyMk_surjective p (u : TruncPoly p)).choose_spec.trans hF.symm)
    ((truncPolyMk_surjective p ((u⁻¹ : (TruncPoly p)ˣ) : TruncPoly p)).choose_spec.trans hG.symm)

/-- `kummerLogDeriv` vanishes on constant units in `ZMod p`. -/
theorem kummerLogDeriv_const {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    (u : (TruncPoly p)ˣ) {c : ZMod p}
    (hc : (u : TruncPoly p) = algebraMap (ZMod p) (TruncPoly p) c) :
    kummerLogDeriv p k hk1 hkp u = 0 := by
  obtain ⟨G, hG⟩ := truncPolyMk_surjective p ((u⁻¹ : (TruncPoly p)ˣ) : TruncPoly p)
  have hF : truncPolyMk p (Polynomial.C c) = (u : TruncPoly p) := hc.symm
  rw [kummerLogDeriv_eq_eval hk1 hkp u hF hG, logDerivOp_C, zero_mul,
    logDerivOp_iterate_zero, Polynomial.eval_zero]

/-- `kummerLogDeriv` vanishes at `1`. -/
@[simp]
theorem kummerLogDeriv_one {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    kummerLogDeriv p k hk1 hkp 1 = 0 :=
  kummerLogDeriv_const hk1 hkp 1 (c := 1) (by simp)

/-- Homomorphism property: `φ_k(u * v) = φ_k(u) + φ_k(v)`. -/
theorem kummerLogDeriv_mul {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    (u v : (TruncPoly p)ˣ) :
    kummerLogDeriv p k hk1 hkp (u * v) =
      kummerLogDeriv p k hk1 hkp u + kummerLogDeriv p k hk1 hkp v := by
  obtain ⟨F₁, hF₁⟩ := truncPolyMk_surjective p (u : TruncPoly p)
  obtain ⟨G₁, hG₁⟩ := truncPolyMk_surjective p ((u⁻¹ : (TruncPoly p)ˣ) : TruncPoly p)
  obtain ⟨F₂, hF₂⟩ := truncPolyMk_surjective p (v : TruncPoly p)
  obtain ⟨G₂, hG₂⟩ := truncPolyMk_surjective p ((v⁻¹ : (TruncPoly p)ˣ) : TruncPoly p)
  have hF : truncPolyMk p (F₁ * F₂) = ((u * v : (TruncPoly p)ˣ) : TruncPoly p) := by
    rw [map_mul, hF₁, hF₂, Units.val_mul]
  have hG : truncPolyMk p (G₁ * G₂) = (((u * v)⁻¹ : (TruncPoly p)ˣ) : TruncPoly p) := by
    rw [map_mul, hG₁, hG₂, mul_inv_rev, Units.val_mul, mul_comm]
  rw [kummerLogDeriv_eq_eval hk1 hkp (u * v) hF hG,
    kummerLogDeriv_eq_eval hk1 hkp u hF₁ hG₁,
    kummerLogDeriv_eq_eval hk1 hkp v hF₂ hG₂,
    ← Polynomial.eval_add, ← logDerivOp_iterate_add,
    ← sub_eq_zero, ← Polynomial.eval_sub, ← logDerivOp_iterate_sub]
  refine eval_zero_logDerivOp_iterate_eq_zero_of_X_pow_dvd (m := p - 2) (by omega) ?_
  have h1 : (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣ (F₁ * G₁ - 1) := by
    rw [← truncPolyMk_eq_zero_iff, map_sub, map_mul, map_one, hF₁, hG₁, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, sub_self]
  have h2 : (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣ (F₂ * G₂ - 1) := by
    rw [← truncPolyMk_eq_zero_iff, map_sub, map_mul, map_one, hF₂, hG₂, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, sub_self]
  rw [show logDerivOp p (F₁ * F₂) * (G₁ * G₂) - (logDerivOp p F₁ * G₁ + logDerivOp p F₂ * G₂) =
      (logDerivOp p F₁ * G₁) * (F₂ * G₂ - 1) + (logDerivOp p F₂ * G₂) * (F₁ * G₁ - 1) by
    rw [logDerivOp_mul]; ring]
  exact dvd_add
    (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h2) _)
    (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h1) _)

/-- `kummerLogDeriv` packaged as a `MonoidHom` into `Multiplicative (ZMod p)`. -/
noncomputable def kummerLogDerivHom (p : ℕ) [Fact p.Prime] (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    (TruncPoly p)ˣ →* Multiplicative (ZMod p) where
  toFun u := Multiplicative.ofAdd (kummerLogDeriv p k hk1 hkp u)
  map_one' := by simp
  map_mul' u v := by simp only [kummerLogDeriv_mul hk1 hkp u v, ofAdd_add]

/-- Evaluation of `kummerLogDerivHom`. -/
@[simp]
theorem kummerLogDerivHom_apply {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    (u : (TruncPoly p)ˣ) :
    Multiplicative.toAdd (kummerLogDerivHom p k hk1 hkp u) = kummerLogDeriv p k hk1 hkp u := by
  unfold kummerLogDerivHom; rfl

/-- Power rule: `φ_k(u ^ n) = (n : ZMod p) * φ_k(u)`. -/
theorem kummerLogDeriv_pow {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    (u : (TruncPoly p)ˣ) (n : ℕ) :
    kummerLogDeriv p k hk1 hkp (u ^ n) = (n : ZMod p) * kummerLogDeriv p k hk1 hkp u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, kummerLogDeriv_mul hk1 hkp, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Product rule: `φ_k(∏ i ∈ s, f i) = ∑ i ∈ s, φ_k(f i)`. -/
theorem kummerLogDeriv_prod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    {ι : Type*} (s : Finset ι) (f : ι → (TruncPoly p)ˣ) :
    kummerLogDeriv p k hk1 hkp (∏ i ∈ s, f i) =
      ∑ i ∈ s, kummerLogDeriv p k hk1 hkp (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, kummerLogDeriv_mul hk1 hkp, ih]

/-- `kummerLogDeriv` vanishes on all `p`-th powers in `(TruncPoly p)ˣ`. -/
@[simp]
theorem kummerLogDeriv_pow_prime {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    (u : (TruncPoly p)ˣ) :
    kummerLogDeriv p k hk1 hkp (u ^ p) = 0 := by
  rw [kummerLogDeriv_pow hk1 hkp, ZMod.natCast_self, zero_mul]

/-- Vanishing criterion for global `p`-th powers: if `u : (𝓞 (CyclotomicField p ℚ))ˣ` is a `p`-th
power in `CyclotomicField p ℚ`, then `φ_k(ρ_p(u)) = 0` for all `1 ≤ k ≤ p - 2`. -/
theorem kummerLogDeriv_cyclotomicModPRed_eq_zero_of_isPowPrime (p : ℕ) [Fact p.Prime]
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (u : (𝓞 (CyclotomicField p ℚ))ˣ) {w : CyclotomicField p ℚ}
    (hw : ((u : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ) = w ^ p) :
    kummerLogDeriv p k hk1 hkp (Units.map (cyclotomicModPRed p ζ hζ).toMonoidHom u) = 0 := by
  obtain ⟨c, hc⟩ := cyclotomicModPRed_eq_const_of_isPowPrime p ζ hζ u hw
  exact kummerLogDeriv_const hk1 hkp _ hc

/-! ### Section 3: Exact Bernoulli Evaluation and Non-$p$-th-Power Theorems -/

/-- Reduction modulo `p` of a rational number `q` via `q.num * (q.den)⁻¹` in `ZMod p`. -/
def ratModP (p : ℕ) (q : ℚ) : ZMod p := (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

/-- Unfolding lemma for `ratModP`. -/
@[simp]
theorem ratModP_apply (p : ℕ) (q : ℚ) :
    ratModP p q = (q.num : ZMod p) * ((q.den : ZMod p))⁻¹ := by unfold ratModP; rfl

/-- The mod-`p` Bernoulli ratio `B_k / k mod p` in `ZMod p`. -/
def bernoulliDivModP (p : ℕ) (k : ℕ) : ZMod p := ratModP p (bernoulli k / (k : ℚ))

/-- Unfolding lemma for `bernoulliDivModP`. -/
@[simp]
theorem bernoulliDivModP_apply (p : ℕ) (k : ℕ) :
    bernoulliDivModP p k = ratModP p (bernoulli k / (k : ℚ)) := by unfold bernoulliDivModP; rfl

private lemma rat_num_mul_eq {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0) (hq : q = (a : ℚ) / (b : ℚ)) :
    q.num * (b : ℤ) = a * (q.den : ℤ) := by
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den]; exact hq
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h1 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    field_simp [hd0, hb0] at hq_eq; linarith
  exact_mod_cast h1

private lemma rat_den_not_dvd_of_mul_eq {p : ℕ} [hp : Fact p.Prime] {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ p ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) : ¬ p ∣ q.den := by
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero p)
  have h1z := rat_num_mul_eq hb0 hq
  intro hpd
  have hp_dvd : (p : ℤ) ∣ q.num * (b : ℤ) := h1z ▸ dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpd) a
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd hp_dvd with hpn | hpb
  · have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpn) hpd
    rw [q.reduced] at hgcd
    exact hp.out.not_dvd_one hgcd
  · exact hb (Int.ofNat_dvd.mp hpb)

private lemma ratModP_eq_of_div {p : ℕ} [hp : Fact p.Prime] {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ p ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    ratModP p q = (a : ZMod p) * ((b : ZMod p))⁻¹ := by
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero p)
  have hpd : ¬ p ∣ q.den := rat_den_not_dvd_of_mul_eq hb hq
  have h1p : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    simpa using congrArg (Int.cast : ℤ → ZMod p) (rat_num_mul_eq hb0 hq)
  have hdnz : (q.den : ZMod p) ≠ 0 := fun h ↦ hpd ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have hbnz : (b : ZMod p) ≠ 0 := fun h ↦ hb ((ZMod.natCast_eq_zero_iff _ p).mp h)
  rw [ratModP_apply]
  field_simp [hdnz, hbnz]
  linear_combination h1p

private lemma rat_add_eq_div (q₁ q₂ : ℚ) :
    q₁ + q₂ = ((q₁.num * q₂.den + q₂.num * q₁.den : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
  have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
  have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
  conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
  push_cast; field_simp [hd1, hd2]

private lemma rat_mul_eq_div (q₁ q₂ : ℚ) :
    q₁ * q₂ = ((q₁.num * q₂.num : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
  conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
  push_cast; ring

private lemma rat_div_nat_eq_div (q : ℚ) (n : ℕ) :
    q / (n : ℚ) = (q.num : ℚ) / ((q.den * n : ℕ) : ℚ) := by
  conv_lhs => rw [← Rat.num_div_den q]
  push_cast; rw [div_div]

private lemma rat_den_not_dvd_add {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) : ¬ p ∣ (q₁ + q₂).den :=
  rat_den_not_dvd_of_mul_eq (fun h ↦ (hp.out.dvd_mul.mp h).elim h₁ h₂) (rat_add_eq_div q₁ q₂)

private lemma rat_den_not_dvd_mul {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) : ¬ p ∣ (q₁ * q₂).den :=
  rat_den_not_dvd_of_mul_eq (fun h ↦ (hp.out.dvd_mul.mp h).elim h₁ h₂) (rat_mul_eq_div q₁ q₂)

private lemma rat_den_not_dvd_div_nat {p : ℕ} [hp : Fact p.Prime] {q : ℚ} {n : ℕ}
    (hq : ¬ p ∣ q.den) (hn : ¬ p ∣ n) : ¬ p ∣ (q / (n : ℚ)).den :=
  rat_den_not_dvd_of_mul_eq (fun h ↦ (hp.out.dvd_mul.mp h).elim hq hn) (rat_div_nat_eq_div q n)

private lemma ratModP_add {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ratModP p (q₁ + q₂) = ratModP p q₁ + ratModP p q₂ := by
  rw [ratModP_eq_of_div (fun h ↦ (hp.out.dvd_mul.mp h).elim h₁ h₂) (rat_add_eq_div q₁ q₂)]
  have hd1 : (q₁.den : ZMod p) ≠ 0 := fun h ↦ h₁ ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have hd2 : (q₂.den : ZMod p) ≠ 0 := fun h ↦ h₂ ((ZMod.natCast_eq_zero_iff _ p).mp h)
  simp only [ratModP_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_inv]
  field_simp [hd1, hd2]

private lemma ratModP_mul {p : ℕ} [hp : Fact p.Prime] {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ratModP p (q₁ * q₂) = ratModP p q₁ * ratModP p q₂ := by
  rw [ratModP_eq_of_div (fun h ↦ (hp.out.dvd_mul.mp h).elim h₁ h₂) (rat_mul_eq_div q₁ q₂)]
  simp only [ratModP_apply, Int.cast_mul, Nat.cast_mul, mul_inv]; ring

private lemma ratModP_div_nat {p : ℕ} [hp : Fact p.Prime] {q : ℚ} {n : ℕ}
    (hq : ¬ p ∣ q.den) (hn : ¬ p ∣ n) :
    ratModP p (q / (n : ℚ)) = ratModP p q * (n : ZMod p)⁻¹ := by
  rw [ratModP_eq_of_div (fun h ↦ (hp.out.dvd_mul.mp h).elim hq hn) (rat_div_nat_eq_div q n)]
  simp only [ratModP_apply, Nat.cast_mul, mul_inv]; ring

private lemma rat_den_not_dvd_sum {p : ℕ} [hp : Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hp.out.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rat_den_not_dvd_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ratModP_sum {p : ℕ} [hp : Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) :
    ratModP p (∑ i ∈ s, f i) = ∑ i ∈ s, ratModP p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ratModP_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ratModP_add (hf a (Finset.mem_insert_self a s))
        (rat_den_not_dvd_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For every prime `p` and every `n ≤ p - 2`, the denominator of `bernoulli n` is not divisible
by `p`. -/
theorem not_dvd_bernoulli_den {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : n ≤ p - 2) :
    ¬ p ∣ (bernoulli n).den := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [bernoulli_zero] using hp.out.not_dvd_one
    | succ m =>
      have hsum := sum_bernoulli (m + 2)
      simp only [show m + 2 ≠ 1 by omega, ↓reduceIte] at hsum
      rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at hsum
      have hterm : bernoulli (m + 1) =
          (-(∑ k ∈ Finset.range (m + 1), (((m + 2).choose k : ℕ) : ℚ) * bernoulli k)) /
            ((m + 2 : ℕ) : ℚ) := by
        rw [eq_div_iff (by positivity : ((m + 2 : ℕ) : ℚ) ≠ 0)]; linarith
      have hsum_den : ¬ p ∣ (∑ k ∈ Finset.range (m + 1),
          (((m + 2).choose k : ℕ) : ℚ) * bernoulli k).den :=
        rat_den_not_dvd_sum _ _ fun k hk ↦
          rat_den_not_dvd_mul (by simpa using hp.out.not_dvd_one)
            (ih k (Finset.mem_range.mp hk) (by rw [Finset.mem_range] at hk; omega))
      rw [hterm]
      exact rat_den_not_dvd_div_nat (by simpa using hsum_den)
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- For any prime `p` and `1 ≤ k ≤ p - 2`,
`bernoulliDivModP p k = ratModP p (bernoulli k) * k⁻¹`. -/
theorem bernoulliDivModP_eq {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    bernoulliDivModP p k = ratModP p (bernoulli k) * (k : ZMod p)⁻¹ :=
  ratModP_div_nat (not_dvd_bernoulli_den hkp) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- Mod-`p` Bernoulli recursion for all `m ≤ p - 2`:
`∑ j ∈ Finset.range (m + 1), C(m + 1, j) * (B_j mod p) = if m = 0 then 1 else 0`. -/
theorem sum_bernoulli_modP {p : ℕ} [hp : Fact p.Prime] {m : ℕ} (hm : m ≤ p - 2) :
    ∑ j ∈ Finset.range (m + 1),
        (((m + 1).choose j : ℕ) : ZMod p) * ratModP p (bernoulli j) =
      if m = 0 then 1 else 0 := by
  have hmod := congrArg (ratModP p) (sum_bernoulli (m + 1))
  rw [ratModP_sum _ _ fun j hj ↦ rat_den_not_dvd_mul (by simpa using hp.out.not_dvd_one)
    (not_dvd_bernoulli_den (by rw [Finset.mem_range] at hj; omega))] at hmod
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ratModP p ((((m + 1).choose j : ℕ) : ℚ) * bernoulli j) =
        (((m + 1).choose j : ℕ) : ZMod p) * ratModP p (bernoulli j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ratModP_mul (by simpa using hp.out.not_dvd_one) (not_dvd_bernoulli_den (by omega))]
    simp [ratModP_apply]
  rw [Finset.sum_congr rfl hterm] at hmod
  rw [hmod]
  split_ifs <;> first | omega | simp [ratModP_apply]

/-- The truncated exponential polynomial `E(X) = ∑_{n=0}^{p-2} (n!)⁻¹ * X^n` in `(ZMod p)[X]`. -/
noncomputable def truncExp (p : ℕ) : (ZMod p)[X] :=
  ∑ n ∈ Finset.range (p - 1),
    Polynomial.C (((n.factorial : ℕ) : ZMod p)⁻¹) * Polynomial.X ^ n

/-- The shifted truncated exponential `τ(X) = E(X) - 1` in `(ZMod p)[X]`. -/
noncomputable def truncExpSubOne (p : ℕ) : (ZMod p)[X] := truncExp p - 1

/-- Unfolding lemma for `truncExp`. -/
@[simp]
theorem truncExp_def (p : ℕ) :
    truncExp p =
      ∑ n ∈ Finset.range (p - 1),
        Polynomial.C (((n.factorial : ℕ) : ZMod p)⁻¹) * Polynomial.X ^ n := by
  unfold truncExp; rfl

/-- Unfolding lemma for `truncExpSubOne`. -/
@[simp]
theorem truncExpSubOne_def (p : ℕ) : truncExpSubOne p = truncExp p - 1 := by
  unfold truncExpSubOne; rfl

private lemma prime_dvd_factorial_imp_le {p n : ℕ} (hp : p.Prime) (h : p ∣ n.factorial) :
    p ≤ n := by
  induction n with
  | zero => exact absurd h hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact (ih h2).trans (Nat.le_succ n)

private lemma natCast_factorial_ne_zero {p n : ℕ} [hp : Fact p.Prime] (hn : n < p) :
    ((n.factorial : ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hle : p ≤ n := prime_dvd_factorial_imp_le hp.out ((ZMod.natCast_eq_zero_iff _ p).mp h)
  omega

private lemma inv_factorial_mul_inv_factorial {p a b : ℕ} [Fact p.Prime] (hab : a + b < p) :
    ((a.factorial : ℕ) : ZMod p)⁻¹ * ((b.factorial : ℕ) : ZMod p)⁻¹ =
      (((a + b).factorial : ℕ) : ZMod p)⁻¹ * (((a + b).choose a : ℕ) : ZMod p) := by
  have hfac : ((a.factorial : ℕ) : ZMod p) * ((b.factorial : ℕ) : ZMod p) *
      (((a + b).choose a : ℕ) : ZMod p) = (((a + b).factorial : ℕ) : ZMod p) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) h
    push_cast at hcast
    linear_combination hcast
  have ha : ((a.factorial : ℕ) : ZMod p) ≠ 0 := natCast_factorial_ne_zero (by omega)
  have hb : ((b.factorial : ℕ) : ZMod p) ≠ 0 := natCast_factorial_ne_zero (by omega)
  have hsum : (((a + b).factorial : ℕ) : ZMod p) ≠ 0 := natCast_factorial_ne_zero hab
  field_simp [ha, hb, hsum]
  linear_combination -hfac

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (N : ℕ) (a : ℕ → R) (n : ℕ) :
    (∑ m ∈ Finset.range N, Polynomial.C (a m) * Polynomial.X ^ m).coeff n =
      if n < N then a n else 0 := by
  change Polynomial.lcoeff R n (∑ m ∈ Finset.range N, Polynomial.C (a m) * Polynomial.X ^ m) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]

private lemma coeff_sum_C_mul_X_pow_comp_scale {R : Type*} [CommRing R] (N : ℕ) (a : ℕ → R)
    (c : R) (n : ℕ) :
    ((∑ m ∈ Finset.range N, Polynomial.C (a m) * Polynomial.X ^ m).comp
      (Polynomial.C c * Polynomial.X)).coeff n =
      if n < N then c ^ n * a n else 0 := by
  rw [Polynomial.sum_comp]
  have hterm : ∀ m ∈ Finset.range N,
      (Polynomial.C (a m) * Polynomial.X ^ m).comp (Polynomial.C c * Polynomial.X) =
        Polynomial.C (c ^ m * a m) * Polynomial.X ^ m := fun m _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, mul_comm (a m)]
  rw [Finset.sum_congr rfl hterm, coeff_sum_C_mul_X_pow]

private lemma coeff_truncExp {p n : ℕ} :
    (truncExp p).coeff n = if n < p - 1 then ((n.factorial : ℕ) : ZMod p)⁻¹ else 0 := by
  rw [truncExp_def, coeff_sum_C_mul_X_pow]

private lemma eval_zero_truncExp {p : ℕ} [hp : Fact p.Prime] :
    (truncExp p).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_truncExp]
  simp [Nat.sub_pos_of_lt hp.out.one_lt]

private lemma eval_zero_truncExpSubOne {p : ℕ} [Fact p.Prime] :
    (truncExpSubOne p).eval 0 = 0 := by
  rw [truncExpSubOne_def, Polynomial.eval_sub, Polynomial.eval_one, eval_zero_truncExp, sub_self]

private lemma X_dvd_truncExpSubOne {p : ℕ} [Fact p.Prime] :
    (Polynomial.X : (ZMod p)[X]) ∣ truncExpSubOne p := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_zero_truncExpSubOne]

private lemma X_pow_dvd_iff_coeff {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) :
    Polynomial.X ^ m ∣ f ↔ ∀ j < m, f.coeff j = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ j hj
    rw [Polynomial.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hj))
  · exact Polynomial.X_pow_dvd_iff.mpr

private lemma X_pow_dvd_comp_of_X_dvd {R : Type*} [CommRing R] {m : ℕ} {f τ : R[X]}
    (hf : Polynomial.X ^ m ∣ f) (hτ : Polynomial.X ∣ τ) :
    Polynomial.X ^ m ∣ f.comp τ := by
  obtain ⟨q, rfl⟩ := hf
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hτ m) _

private lemma X_pow_dvd_derivative_truncExp_sub {p : ℕ} [Fact p.Prime] :
    (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      (Polynomial.derivative (truncExp p) - truncExp p) := by
  rw [X_pow_dvd_iff_coeff]
  intro j hj
  rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, coeff_truncExp, coeff_truncExp]
  have hj1 : j + 1 < p - 1 := by omega
  have hj2 : j < p - 1 := by omega
  simp only [hj1, hj2, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_add,
    Nat.cast_one]
  have hj1_ne : ((j : ZMod p) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one]
    intro h0
    exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (j + 1) p).mp h0)) (by omega)
  field_simp [hj1_ne]
  ring

/-- Chain rule for `logDerivOp` under `τ = truncExpSubOne p`:
`X ^ (p - 2) ∣ (logDerivOp p H).comp τ - (H.comp τ).derivative`. -/
theorem X_pow_dvd_logDerivOp_comp_sub_derivative {p : ℕ} [Fact p.Prime] (H : (ZMod p)[X]) :
    (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      ((logDerivOp p H).comp (truncExpSubOne p) -
        Polynomial.derivative (H.comp (truncExpSubOne p))) := by
  rw [logDerivOp_apply, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp,
    Polynomial.X_comp, Polynomial.derivative_comp]
  have h1 : 1 + truncExpSubOne p = truncExp p := by simp [truncExpSubOne_def]
  have h2 : Polynomial.derivative (truncExpSubOne p) = Polynomial.derivative (truncExp p) := by
    simp [truncExpSubOne_def]
  rw [h1, h2, show truncExp p * (Polynomial.derivative H).comp (truncExpSubOne p) -
      Polynomial.derivative (truncExp p) * (Polynomial.derivative H).comp (truncExpSubOne p) =
      -(Polynomial.derivative (truncExp p) - truncExp p) *
        (Polynomial.derivative H).comp (truncExpSubOne p) by ring]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr X_pow_dvd_derivative_truncExp_sub) _

/-- Iterated chain rule: for `n ≤ p - 2`,
`X ^ (p - 2 - n) ∣ ((logDerivOp p)^[n] H).comp τ - derivative^[n] (H.comp τ)`. -/
theorem X_pow_dvd_logDerivOp_iterate_comp_sub_derivative_iterate {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)[X]) {n : ℕ} (hn : n ≤ p - 2) :
    (Polynomial.X : (ZMod p)[X]) ^ (p - 2 - n) ∣
      (((logDerivOp p)^[n] H).comp (truncExpSubOne p) -
        (Polynomial.derivative)^[n] (H.comp (truncExpSubOne p))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep1 := X_pow_dvd_logDerivOp_comp_sub_derivative ((logDerivOp p)^[n] H)
    have hstep2 := X_pow_dvd_derivative (m := p - 2 - n) (by omega) (ih (by omega))
    rw [map_sub, show p - 2 - n - 1 = p - 2 - (n + 1) by omega] at hstep2
    rw [show (logDerivOp p ((logDerivOp p)^[n] H)).comp (truncExpSubOne p) -
        Polynomial.derivative ((Polynomial.derivative)^[n] (H.comp (truncExpSubOne p))) =
        ((logDerivOp p ((logDerivOp p)^[n] H)).comp (truncExpSubOne p) -
          Polynomial.derivative (((logDerivOp p)^[n] H).comp (truncExpSubOne p))) +
        (Polynomial.derivative (((logDerivOp p)^[n] H).comp (truncExpSubOne p)) -
          Polynomial.derivative ((Polynomial.derivative)^[n] (H.comp (truncExpSubOne p)))) by ring]
    exact dvd_add (dvd_trans (pow_dvd_pow Polynomial.X (by omega)) hstep1) hstep2

private lemma eval_zero_derivative_iterate {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) :
    ((Polynomial.derivative)^[n] f).eval 0 = (n.factorial : R) * f.coeff n := by
  have hcoeff : ∀ m k : ℕ, ((Polynomial.derivative)^[m] f).coeff k =
      ((k + m).descFactorial m : R) * f.coeff (k + m) := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (k + 1),
        show k + 1 + m = k + (m + 1) by omega,
        show (k + (m + 1)).descFactorial (m + 1) = (k + 1) * (k + (m + 1)).descFactorial m by
          rw [Nat.descFactorial_succ, show k + (m + 1) - m = k + 1 by omega]]
      push_cast; ring
  rw [← Polynomial.coeff_zero_eq_eval_zero, hcoeff n 0, zero_add, Nat.descFactorial_self]

/-- Reduction of `((logDerivOp p)^[k - 1] H).eval 0` to the `(k - 1)`-st Taylor coefficient of
`H.comp (truncExpSubOne p)` for `1 ≤ k ≤ p - 2`. -/
theorem eval_zero_logDerivOp_iterate_eq_factorial_mul_coeff {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)[X]) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    ((logDerivOp p)^[k - 1] H).eval 0 =
      (((k - 1).factorial : ℕ) : ZMod p) * (H.comp (truncExpSubOne p)).coeff (k - 1) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_logDerivOp_iterate_comp_sub_derivative_iterate H (n := k - 1)
    (by omega)
  have hev : (((logDerivOp p)^[k - 1] H).comp (truncExpSubOne p) -
      (Polynomial.derivative)^[k - 1] (H.comp (truncExpSubOne p))).eval 0 = 0 := by
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega : p - 2 - (k - 1) ≠ 0), zero_mul]
  rw [Polynomial.eval_sub, sub_eq_zero, Polynomial.eval_comp, eval_zero_truncExpSubOne,
    eval_zero_derivative_iterate] at hev
  exact hev

private lemma truncExp_pow_mod {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣
      ((truncExp p) ^ a - (truncExp p).comp (Polynomial.C (a : ZMod p) * Polynomial.X)) := by
  induction a with
  | zero =>
    rw [X_pow_dvd_iff_coeff]
    intro j _
    rw [pow_zero, Nat.cast_zero, map_zero, zero_mul, Polynomial.comp_zero,
      Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C, eval_zero_truncExp]
    split_ifs <;> simp
  | succ a ih =>
    have hmul : (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣
        ((truncExp p).comp (Polynomial.C (a : ZMod p) * Polynomial.X) * truncExp p -
          (truncExp p).comp (Polynomial.C ((a + 1 : ℕ) : ZMod p) * Polynomial.X)) := by
      rw [X_pow_dvd_iff_coeff]
      intro n hn
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          ((truncExp p).comp (Polynomial.C (a : ZMod p) * Polynomial.X)).coeff i *
            (truncExp p).coeff j)]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          ((truncExp p).comp (Polynomial.C (a : ZMod p) * Polynomial.X)).coeff i *
            (truncExp p).coeff (n - i) =
          ((n.factorial : ℕ) : ZMod p)⁻¹ * ((n.choose i : ZMod p) * (a : ZMod p) ^ i) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [truncExp_def, coeff_sum_C_mul_X_pow_comp_scale, coeff_sum_C_mul_X_pow]
        have hi1 : i < p - 1 := by omega
        have hi2 : n - i < p - 1 := by omega
        simp only [hi1, hi2, ↓reduceIte]
        have hinv := inv_factorial_mul_inv_factorial (p := p) (a := i) (b := n - i) (by omega)
        rw [Nat.add_sub_of_le (by omega : i ≤ n)] at hinv
        calc
          (a : ZMod p) ^ i * ((i.factorial : ℕ) : ZMod p)⁻¹ * (((n - i).factorial : ℕ) : ZMod p)⁻¹
              = (a : ZMod p) ^ i *
                (((i.factorial : ℕ) : ZMod p)⁻¹ * (((n - i).factorial : ℕ) : ZMod p)⁻¹) := by ring
          _ = ((n.factorial : ℕ) : ZMod p)⁻¹ * ((n.choose i : ZMod p) * (a : ZMod p) ^ i) := by
            rw [hinv]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, truncExp_def,
        coeff_sum_C_mul_X_pow_comp_scale, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
      have hbin : ∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod p) * (a : ZMod p) ^ i =
          ((a + 1 : ℕ) : ZMod p) ^ n := by
        rw [Nat.cast_add, Nat.cast_one, add_pow]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one, mul_comm]
      rw [hbin]; ring
    rw [show (truncExp p) ^ (a + 1) -
        (truncExp p).comp (Polynomial.C ((a + 1 : ℕ) : ZMod p) * Polynomial.X) =
        ((truncExp p) ^ a - (truncExp p).comp (Polynomial.C (a : ZMod p) * Polynomial.X)) *
          truncExp p +
        ((truncExp p).comp (Polynomial.C (a : ZMod p) * Polynomial.X) * truncExp p -
          (truncExp p).comp (Polynomial.C ((a + 1 : ℕ) : ZMod p) * Polynomial.X)) by
      rw [pow_succ]; ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) hmul

private noncomputable def truncExpDivX (p : ℕ) : (ZMod p)[X] :=
  ∑ n ∈ Finset.range (p - 2),
    Polynomial.C ((((n + 1).factorial : ℕ) : ZMod p)⁻¹) * Polynomial.X ^ n

private noncomputable def truncBernoulliPoly (p : ℕ) : (ZMod p)[X] :=
  ∑ n ∈ Finset.range (p - 2),
    Polynomial.C (ratModP p (bernoulli n) * ((n.factorial : ℕ) : ZMod p)⁻¹) * Polynomial.X ^ n

private lemma X_mul_truncExpDivX {p : ℕ} [hp : Fact p.Prime] :
    Polynomial.X * truncExpDivX p = truncExpSubOne p := by
  ext n
  rw [truncExpSubOne_def, Polynomial.coeff_sub, coeff_truncExp]
  cases n with
  | zero => simp [Nat.sub_pos_of_lt hp.out.one_lt]
  | succ n =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    rw [truncExpDivX, coeff_sum_C_mul_X_pow]
    by_cases hn : n < p - 2
    · have hn1 : n + 1 < p - 1 := by omega
      simp [hn, hn1]
    · have hn1 : ¬ n + 1 < p - 1 := by omega
      simp [hn, hn1]

private lemma truncExpDivX_mul_truncBernoulliPoly_mod {p : ℕ} [Fact p.Prime] :
    (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      (truncExpDivX p * truncBernoulliPoly p - 1) := by
  rw [X_pow_dvd_iff_coeff]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (truncExpDivX p).coeff i * (truncBernoulliPoly p).coeff j)]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (truncExpDivX p).coeff i * (truncBernoulliPoly p).coeff (m - i) =
      (((m + 1).factorial : ℕ) : ZMod p)⁻¹ *
        ((((m + 1).choose (m - i) : ℕ) : ZMod p) * ratModP p (bernoulli (m - i))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [truncExpDivX, truncBernoulliPoly, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow]
    have hi1 : i < p - 2 := by omega
    have hi2 : m - i < p - 2 := by omega
    simp only [hi1, hi2, ↓reduceIte]
    have hinv := inv_factorial_mul_inv_factorial (p := p) (a := m - i) (b := i + 1) (by omega)
    rw [show m - i + (i + 1) = m + 1 by omega] at hinv
    calc
      (((i + 1).factorial : ℕ) : ZMod p)⁻¹ *
          (ratModP p (bernoulli (m - i)) * (((m - i).factorial : ℕ) : ZMod p)⁻¹)
          = ((((m - i).factorial : ℕ) : ZMod p)⁻¹ * (((i + 1).factorial : ℕ) : ZMod p)⁻¹) *
            ratModP p (bernoulli (m - i)) := by ring
      _ = (((m + 1).factorial : ℕ) : ZMod p)⁻¹ *
            (((m + 1).choose (m - i) : ZMod p) * ratModP p (bernoulli (m - i))) := by
        rw [hinv]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have href : ∑ i ∈ Finset.range (m + 1),
      (((m + 1).choose (m - i) : ℕ) : ZMod p) * ratModP p (bernoulli (m - i)) =
      ∑ j ∈ Finset.range (m + 1),
        (((m + 1).choose j : ℕ) : ZMod p) * ratModP p (bernoulli j) :=
    Finset.sum_range_reflect (fun j ↦ (((m + 1).choose j : ℕ) : ZMod p) *
      ratModP p (bernoulli j)) (m + 1)
  rw [href, sum_bernoulli_modP (p := p) (m := m) (by omega)]
  split_ifs with hm0
  · subst hm0; simp
  · simp

private lemma X_mul_derivative_truncExpDivX_mul_B_mod {p : ℕ} [Fact p.Prime] :
    (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      (Polynomial.X * Polynomial.derivative (truncExpDivX p) * truncBernoulliPoly p -
        (truncBernoulliPoly p - 1 + Polynomial.X)) := by
  have h1 : truncExpDivX p + Polynomial.X * Polynomial.derivative (truncExpDivX p) =
      Polynomial.derivative (truncExp p) := by
    have h := congrArg Polynomial.derivative (X_mul_truncExpDivX (p := p))
    simpa [Polynomial.derivative_mul, truncExpSubOne_def] using h
  have h2 : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      (truncExpDivX p + Polynomial.X * Polynomial.derivative (truncExpDivX p) -
        (1 + Polynomial.X * truncExpDivX p)) := by
    rw [h1, X_mul_truncExpDivX, truncExpSubOne_def, add_sub_cancel]
    exact X_pow_dvd_derivative_truncExp_sub
  rw [show Polynomial.X * Polynomial.derivative (truncExpDivX p) * truncBernoulliPoly p -
      (truncBernoulliPoly p - 1 + Polynomial.X) =
      (truncExpDivX p + Polynomial.X * Polynomial.derivative (truncExpDivX p) -
        (1 + Polynomial.X * truncExpDivX p)) * truncBernoulliPoly p +
      (Polynomial.X - 1) * (truncExpDivX p * truncBernoulliPoly p - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h2 _)
    (dvd_mul_of_dvd_right truncExpDivX_mul_truncBernoulliPoly_mod _)

/-- Key polynomial identity for `circularQuotientUnit`:
`(circularQuotientUnit hp le_rfl hζ ha (Nat.coprime_one_left p) : 𝓞 K) = ∑ j ∈ range a, ζ ^ j`. -/
theorem circularQuotientUnit_eq_geom_sum {K : Type*} [Field K]
    {p a : ℕ} (hp : p.Prime) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ 1))
    (ha : Nat.Coprime a p) :
    (circularQuotientUnit hp le_rfl hζ ha (Nat.coprime_one_left p) : 𝓞 K) =
      ∑ j ∈ Finset.range a, ζ ^ j := by
  have hne : (1 : 𝓞 K) - ζ ≠ 0 :=
    sub_ne_zero.mpr (hζ.ne_one (by simpa using hp.one_lt)).symm
  apply mul_left_cancel₀ hne
  have h1 := one_sub_pow_mul_circularQuotientUnit hp le_rfl hζ ha (Nat.coprime_one_left p)
  rw [pow_one] at h1
  rw [h1, mul_comm, geom_sum_mul_neg]

private lemma X_pow_dvd_logDeriv_comp_formula {p a : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ha : Nat.Coprime a p) {Fa Ga : (ZMod p)[X]}
    (hXFa : Polynomial.X * Fa = (1 + Polynomial.X : (ZMod p)[X]) ^ a - 1)
    (hFG : (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣ (Fa * Ga - 1)) :
    (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      (Polynomial.X * (logDerivOp p Fa * Ga).comp (truncExpSubOne p) -
        ((truncBernoulliPoly p).comp (Polynomial.C (a : ZMod p) * Polynomial.X) -
          truncBernoulliPoly p + (Polynomial.C (a : ZMod p) - 1) * Polynomial.X)) := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  set τ := truncExpSubOne p
  set P := truncExpDivX p
  set B := truncBernoulliPoly p
  set c : ZMod p := (a : ZMod p)
  have hc_ne : c ≠ 0 := fun h0 ↦ hp.out.not_dvd_one
    (ha ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp h0) dvd_rfl)
  have hcc : Polynomial.C c * Polynomial.C c⁻¹ = (1 : (ZMod p)[X]) := by
    rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one]
  set Pa : (ZMod p)[X] := Polynomial.C c * P.comp (Polynomial.C c * Polynomial.X)
  set Ba : (ZMod p)[X] := Polynomial.C c⁻¹ * B.comp (Polynomial.C c * Polynomial.X)
  have hPFa : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣ (P * Fa.comp τ - Pa) := by
    have hτFa : τ * Fa.comp τ = (truncExp p) ^ a - 1 := by
      have hc1 := congrArg (fun f ↦ Polynomial.comp f τ) hXFa
      simp only [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp,
        Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp] at hc1
      rwa [show 1 + τ = truncExp p by simp [τ, truncExpSubOne_def]] at hc1
    have hXPa : Polynomial.X * Pa = (truncExp p).comp (Polynomial.C c * Polynomial.X) - 1 := by
      have hcomp := congrArg (fun f ↦ Polynomial.comp f (Polynomial.C c * Polynomial.X))
        (X_mul_truncExpDivX (p := p))
      simp only [Polynomial.mul_comp, Polynomial.X_comp, truncExpSubOne_def,
        Polynomial.sub_comp, Polynomial.one_comp] at hcomp
      rw [← hcomp]; simp only [Pa]; ring
    have hXmul : (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣
        (Polynomial.X * (P * Fa.comp τ - Pa)) := by
      rw [show Polynomial.X * (P * Fa.comp τ - Pa) =
          (truncExp p) ^ a - (truncExp p).comp (Polynomial.C c * Polynomial.X) by
        calc
          Polynomial.X * (P * Fa.comp τ - Pa)
              = (Polynomial.X * P) * Fa.comp τ - Polynomial.X * Pa := by ring
          _ = ((truncExp p) ^ a - 1) - ((truncExp p).comp (Polynomial.C c * Polynomial.X) - 1) := by
            rw [X_mul_truncExpDivX, hτFa, hXPa]
          _ = _ := by ring]
      exact truncExp_pow_mod a
    obtain ⟨q, hq⟩ := hXmul
    refine ⟨q, mul_left_cancel₀ Polynomial.X_ne_zero ?_⟩
    rw [hq, ← mul_assoc, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have hFaGa : (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣ (Fa.comp τ * Ga.comp τ - 1) := by
    have h := X_pow_dvd_comp_of_X_dvd hFG X_dvd_truncExpSubOne
    simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp] using h
  set Hc : (ZMod p)[X] := (logDerivOp p Fa * Ga).comp τ
  have hHc_eq : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      (Hc - Polynomial.derivative (Fa.comp τ) * Ga.comp τ) := by
    rw [show Hc - Polynomial.derivative (Fa.comp τ) * Ga.comp τ =
        ((logDerivOp p Fa).comp τ - Polynomial.derivative (Fa.comp τ)) * Ga.comp τ by
      simp only [Hc, Polynomial.mul_comp]; ring]
    exact dvd_mul_of_dvd_left (X_pow_dvd_logDerivOp_comp_sub_derivative Fa) _
  have hPB : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣ (P * B - 1) :=
    truncExpDivX_mul_truncBernoulliPoly_mod
  have hPaBa : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣ (Pa * Ba - 1) := by
    have hcomp := X_pow_dvd_comp_of_X_dvd hPB (dvd_mul_left Polynomial.X (Polynomial.C c))
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp] at hcomp
    rwa [show P.comp (Polynomial.C c * Polynomial.X) * B.comp (Polynomial.C c * Polynomial.X) =
        Pa * Ba by
      dsimp only [Pa, Ba]
      linear_combination -(P.comp (Polynomial.C c * Polynomial.X) *
        B.comp (Polynomial.C c * Polynomial.X)) * hcc] at hcomp
  have hdiff_P : (Polynomial.X : (ZMod p)[X]) ^ (p - 3) ∣
      (Polynomial.derivative P * Fa.comp τ + P * Polynomial.derivative (Fa.comp τ) -
        Polynomial.derivative Pa) := by
    have hd := X_pow_dvd_derivative (m := p - 2) (by omega) hPFa
    rwa [show p - 2 - 1 = p - 3 by omega, map_sub, Polynomial.derivative_mul] at hd
  have d32 : ∀ {f : (ZMod p)[X]}, (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣ f →
      (Polynomial.X : (ZMod p)[X]) ^ (p - 3) ∣ f :=
    fun h ↦ dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h
  have d21 : ∀ {f : (ZMod p)[X]}, (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣ f →
      (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣ f :=
    fun h ↦ dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h
  have hPaPHc : (Polynomial.X : (ZMod p)[X]) ^ (p - 3) ∣
      (Pa * P * Hc - (Polynomial.derivative Pa * P - Pa * Polynomial.derivative P)) := by
    have hP_sub_PaGa : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣ (P - Pa * Ga.comp τ) := by
      rw [show P - Pa * Ga.comp τ =
          (P * Fa.comp τ - Pa) * Ga.comp τ - P * (Fa.comp τ * Ga.comp τ - 1) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hPFa _) (dvd_mul_of_dvd_right (d21 hFaGa) _)
    rw [show Pa * P * Hc - (Polynomial.derivative Pa * P - Pa * Polynomial.derivative P) =
        Pa * P * (Hc - Polynomial.derivative (Fa.comp τ) * Ga.comp τ) +
        Pa * (Polynomial.derivative P * Fa.comp τ + P * Polynomial.derivative (Fa.comp τ) -
          Polynomial.derivative Pa) * Ga.comp τ -
        Polynomial.derivative Pa * (P - Pa * Ga.comp τ) -
        Pa * Polynomial.derivative P * (Fa.comp τ * Ga.comp τ - 1) by ring]
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right (d32 hHc_eq) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiff_P _) _))
      (dvd_mul_of_dvd_right (d32 hP_sub_PaGa) _)) (dvd_mul_of_dvd_right (d32 (d21 hFaGa)) _)
  have hHc_main : (Polynomial.X : (ZMod p)[X]) ^ (p - 3) ∣
      (Hc - (Polynomial.derivative Pa * Ba - Polynomial.derivative P * B)) := by
    rw [show Hc - (Polynomial.derivative Pa * Ba - Polynomial.derivative P * B) =
        (Pa * P * Hc - (Polynomial.derivative Pa * P - Pa * Polynomial.derivative P)) * (Ba * B) -
        Hc * ((Pa * Ba - 1) * (P * B) + (P * B - 1)) +
        Polynomial.derivative Pa * Ba * (P * B - 1) -
        Polynomial.derivative P * B * (Pa * Ba - 1) by ring]
    exact dvd_sub (dvd_add (dvd_sub (dvd_mul_of_dvd_left hPaPHc _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (d32 hPaBa) _) (d32 hPB)) _))
      (dvd_mul_of_dvd_right (d32 hPB) _)) (dvd_mul_of_dvd_right (d32 hPaBa) _)
  have hXPa'Ba : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      (Polynomial.X * Polynomial.derivative Pa * Ba -
        (B.comp (Polynomial.C c * Polynomial.X) - 1 + Polynomial.C c * Polynomial.X)) := by
    have hcomp := X_pow_dvd_comp_of_X_dvd (X_mul_derivative_truncExpDivX_mul_B_mod (p := p))
      (dvd_mul_left Polynomial.X (Polynomial.C c))
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.X_comp, Polynomial.one_comp] at hcomp
    have hPa_deriv : Polynomial.derivative Pa =
        Polynomial.C c * (Polynomial.C c * (Polynomial.derivative P).comp
          (Polynomial.C c * Polynomial.X)) := by
      simp only [Pa, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_comp, Polynomial.derivative_X, mul_one]
    have heq : Polynomial.X * Polynomial.derivative Pa * Ba =
        Polynomial.C c * Polynomial.X *
          (Polynomial.derivative P).comp (Polynomial.C c * Polynomial.X) *
          B.comp (Polynomial.C c * Polynomial.X) := by
      rw [hPa_deriv]; dsimp only [Ba]
      linear_combination (Polynomial.C c * Polynomial.X *
        (Polynomial.derivative P).comp (Polynomial.C c * Polynomial.X) *
        B.comp (Polynomial.C c * Polynomial.X)) * hcc
    rwa [heq]
  have hXmul : (Polynomial.X : (ZMod p)[X]) ^ (p - 2) ∣
      (Polynomial.X * (Hc - (Polynomial.derivative Pa * Ba - Polynomial.derivative P * B))) := by
    rw [show (Polynomial.X : (ZMod p)[X]) ^ (p - 2) = Polynomial.X * Polynomial.X ^ (p - 3) by
      rw [← pow_succ', show p - 3 + 1 = p - 2 by omega]]
    exact mul_dvd_mul_left Polynomial.X hHc_main
  rw [show Polynomial.X * Hc -
      (B.comp (Polynomial.C c * Polynomial.X) - B + (Polynomial.C c - 1) * Polynomial.X) =
      Polynomial.X * (Hc - (Polynomial.derivative Pa * Ba - Polynomial.derivative P * B)) +
      (Polynomial.X * Polynomial.derivative Pa * Ba -
        (B.comp (Polynomial.C c * Polynomial.X) - 1 + Polynomial.C c * Polynomial.X)) -
      (Polynomial.X * Polynomial.derivative P * B - (B - 1 + Polynomial.X)) by ring]
  exact dvd_sub (dvd_add hXmul hXPa'Ba) X_mul_derivative_truncExpDivX_mul_B_mod

/-- **Main Bernoulli evaluation theorem**: for an odd prime `p`, `2 ≤ k ≤ p - 3`, `Nat.Coprime a p`,
and a primitive `p`-th root `ζ : 𝓞 (CyclotomicField p ℚ)`,
`φ_k(ρ_p((1 - ζ^a)/(1 - ζ))) = (a^k - 1) * (B_k / k mod p)`. -/
theorem kummerLogDeriv_circularQuotientUnit (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3) {a : ℕ} (ha : Nat.Coprime a p)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    kummerLogDeriv p k (by omega) (by omega)
        (Units.map (cyclotomicModPRed p ζ hζ).toMonoidHom
          (circularQuotientUnit hp.out le_rfl
            (by rw [pow_one]; exact hζ : IsPrimitiveRoot ζ (p ^ 1))
            ha (Nat.coprime_one_left p))) =
      ((a : ZMod p) ^ k - 1) * bernoulliDivModP p k := by
  have hζ1 : IsPrimitiveRoot ζ (p ^ 1) := by rw [pow_one]; exact hζ
  set u := Units.map (cyclotomicModPRed p ζ hζ).toMonoidHom
    (circularQuotientUnit hp.out le_rfl hζ1 ha (Nat.coprime_one_left p))
  set Fa : (ZMod p)[X] := ∑ j ∈ Finset.range a, (1 + Polynomial.X : (ZMod p)[X]) ^ j
  have hFa_lift : truncPolyMk p Fa = (u : TruncPoly p) := by
    change truncPolyMk p Fa = cyclotomicModPRed p ζ hζ
      (circularQuotientUnit hp.out le_rfl hζ1 ha (Nat.coprime_one_left p) :
        𝓞 (CyclotomicField p ℚ))
    rw [circularQuotientUnit_eq_geom_sum hp.out hζ1 ha, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_pow, map_pow, cyclotomicModPRed_zeta, map_add, map_one, truncT_def]
  obtain ⟨Ga, hGa_lift⟩ := truncPolyMk_surjective p ((u⁻¹ : (TruncPoly p)ˣ) : TruncPoly p)
  rw [kummerLogDeriv_eq_eval (by omega) (by omega) u hFa_lift hGa_lift,
    eval_zero_logDerivOp_iterate_eq_factorial_mul_coeff _ (by omega) (by omega)]
  have hXFa : Polynomial.X * Fa = (1 + Polynomial.X : (ZMod p)[X]) ^ a - 1 := by
    have hgeom := geom_sum_mul (1 + Polynomial.X : (ZMod p)[X]) a
    rwa [show (1 + Polynomial.X : (ZMod p)[X]) - 1 = Polynomial.X by ring, mul_comm] at hgeom
  have hFG : (Polynomial.X : (ZMod p)[X]) ^ (p - 1) ∣ (Fa * Ga - 1) := by
    rw [← truncPolyMk_eq_zero_iff, map_sub, map_mul, map_one, hFa_lift, hGa_lift,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
  have hcoeff_k := (X_pow_dvd_iff_coeff (p - 2) _).mp
    (X_pow_dvd_logDeriv_comp_formula hp2 ha hXFa hFG) k (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero] at hcoeff_k
  have hlhs : (Polynomial.X * (logDerivOp p Fa * Ga).comp (truncExpSubOne p)).coeff k =
      ((logDerivOp p Fa * Ga).comp (truncExpSubOne p)).coeff (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact Polynomial.coeff_X_mul _ (k - 1)
  have hlin : ((Polynomial.C (a : ZMod p) - 1) * Polynomial.X).coeff k = 0 := by
    rw [show Polynomial.C (a : ZMod p) - 1 = Polynomial.C ((a : ZMod p) - 1) by simp,
      Polynomial.coeff_C_mul, Polynomial.coeff_X,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
  rw [hlhs, Polynomial.coeff_add, Polynomial.coeff_sub, truncBernoulliPoly,
    coeff_sum_C_mul_X_pow_comp_scale, coeff_sum_C_mul_X_pow, hlin, add_zero] at hcoeff_k
  simp only [show k < p - 2 by omega, ↓reduceIte] at hcoeff_k
  rw [hcoeff_k, bernoulliDivModP_eq (by omega) (by omega)]
  have hfac_k : ((k.factorial : ℕ) : ZMod p) =
      (k : ZMod p) * (((k - 1).factorial : ℕ) : ZMod p) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [show ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  have hfk1_ne : (((k - 1).factorial : ℕ) : ZMod p) ≠ 0 := natCast_factorial_ne_zero (by omega)
  rw [hfac_k, mul_inv]
  field_simp [hfk1_ne]

/-- Sum of `m`-th powers over `1, ..., p - 1` vanishes in `ZMod p` whenever `1 ≤ m < p - 1`. -/
theorem sum_Ico_pow_eq_zero_modP {p m : ℕ} [hp : Fact p.Prime] (hm1 : 1 ≤ m) (hmp : m < p - 1) :
    ∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ m = 0 := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hsum_units : ∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ m =
      ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ m := by
    refine Finset.sum_bij (fun a ha ↦ Units.mk0 (a : ZMod p) (by
      rw [Finset.mem_Ico] at ha
      intro h0
      exact absurd (Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a p).mp h0))
        (not_le_of_gt ha.2)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_Ico] at ha₁ ha₂
      have h1 := congrArg ZMod.val (congrArg Units.val heq)
      simp only [Units.val_mk0] at h1
      rwa [ZMod.val_natCast_of_lt ha₁.2, ZMod.val_natCast_of_lt ha₂.2] at h1
    · intro x _
      have hv_pos : 0 < (x : ZMod p).val := Nat.pos_of_ne_zero fun h0 ↦
        x.ne_zero (by rw [← ZMod.natCast_zmod_val (x : ZMod p), h0, Nat.cast_zero])
      refine ⟨(x : ZMod p).val, Finset.mem_Ico.mpr ⟨hv_pos, ZMod.val_lt _⟩, Units.ext (by simp)⟩
  rw [hsum_units]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hgm_ne : (g : ZMod p) ^ m ≠ 1 := fun h1 ↦ by
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1))
    rw [hord] at hdvd
    exact absurd (Nat.le_of_dvd hm1 hdvd) (not_le_of_gt hmp)
  set S : ZMod p := ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ m
  have hmul : (g : ZMod p) ^ m * S = S := by
    rw [Finset.mul_sum, show ∑ x : (ZMod p)ˣ, (g : ZMod p) ^ m * (x : ZMod p) ^ m =
        ∑ x : (ZMod p)ˣ, ((g * x : (ZMod p)ˣ) : ZMod p) ^ m from
      Finset.sum_congr rfl fun x _ ↦ by rw [Units.val_mul, mul_pow]]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
  exact (mul_eq_zero.mp (by linear_combination hmul : ((g : ZMod p) ^ m - 1) * S = 0)).resolve_left
    (sub_ne_zero.mpr hgm_ne)

/-- The Teichmüller-projected global cyclotomic unit
`∏_{a=1}^{p-1} ((1 - ζ^a) / (1 - ζ)) ^ (a ^ (p - 1 - k))` in `(𝓞 (CyclotomicField p ℚ))ˣ`. -/
noncomputable def teichmullerCyclotomicUnit (p : ℕ) (hp : p.Prime)
    {ζ : 𝓞 (CyclotomicField p ℚ)} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    (𝓞 (CyclotomicField p ℚ))ˣ :=
  (Finset.Ico 1 p).attach.prod fun a ↦
    (circularQuotientUnit hp le_rfl (by rw [pow_one]; exact hζ : IsPrimitiveRoot ζ (p ^ 1))
      (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp a.2).1 (Finset.mem_Ico.mp a.2).2)).symm
      (Nat.coprime_one_left p)) ^ (a.1 ^ (p - 1 - k))

/-- **Main Teichmüller evaluation theorem**: for an odd prime `p` and `2 ≤ k ≤ p - 3`,
`φ_k(ρ_p(teichmullerCyclotomicUnit p hp hζ k)) = -bernoulliDivModP p k`. -/
theorem kummerLogDeriv_teichmullerCyclotomicUnit (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    kummerLogDeriv p k (by omega) (by omega)
        (Units.map (cyclotomicModPRed p ζ hζ).toMonoidHom
          (teichmullerCyclotomicUnit p hp.out hζ k)) =
      -bernoulliDivModP p k := by
  unfold teichmullerCyclotomicUnit
  rw [map_prod, kummerLogDeriv_prod (by omega) (by omega)]
  have hterm : ∀ a ∈ (Finset.Ico 1 p).attach,
      kummerLogDeriv p k (by omega) (by omega)
        ((Units.map (cyclotomicModPRed p ζ hζ).toMonoidHom)
          ((circularQuotientUnit hp.out le_rfl
            (by rw [pow_one]; exact hζ : IsPrimitiveRoot ζ (p ^ 1))
            (hp.out.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp a.2).1
                (Finset.mem_Ico.mp a.2).2)).symm
            (Nat.coprime_one_left p)) ^ (a.1 ^ (p - 1 - k)))) =
      ((1 : ZMod p) - (a.1 : ZMod p) ^ (p - 1 - k)) * bernoulliDivModP p k := by
    intro a _
    rw [map_pow, kummerLogDeriv_pow (by omega) (by omega),
      kummerLogDeriv_circularQuotientUnit p hp2 hk2 hkp _ ζ hζ]
    have ha_ne : (a.1 : ZMod p) ≠ 0 := by
      have ha := Finset.mem_Ico.mp a.2
      intro h0
      exact absurd (Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff a.1 p).mp h0))
        (not_le_of_gt ha.2)
    rw [Nat.cast_pow]
    calc
      (a.1 : ZMod p) ^ (p - 1 - k) * (((a.1 : ZMod p) ^ k - 1) * bernoulliDivModP p k)
          = ((a.1 : ZMod p) ^ (p - 1 - k + k) - (a.1 : ZMod p) ^ (p - 1 - k)) *
              bernoulliDivModP p k := by rw [pow_add]; ring
      _ = ((1 : ZMod p) - (a.1 : ZMod p) ^ (p - 1 - k)) * bernoulliDivModP p k := by
        rw [Nat.sub_add_cancel (by omega : k ≤ p - 1), ZMod.pow_card_sub_one_eq_one ha_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    Finset.sum_attach (Finset.Ico 1 p)
      (fun a ↦ (1 : ZMod p) - (a : ZMod p) ^ (p - 1 - k)),
    Finset.sum_sub_distrib,
    sum_Ico_pow_eq_zero_modP (p := p) (m := p - 1 - k) (by omega) (by omega), sub_zero,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    show ((p - 1 : ℕ) : ZMod p) = -1 by
      rw [Nat.cast_sub hp.out.pos, ZMod.natCast_self, zero_sub, Nat.cast_one],
    neg_one_mul]

/-- **Unconditional non-$p$-th-power theorem**: for an odd prime `p` and `2 ≤ k ≤ p - 3`, if
`bernoulliDivModP p k ≠ 0`, then `teichmullerCyclotomicUnit p hp hζ k` is NOT a `p`-th power
in `CyclotomicField p ℚ` (nor in `(CyclotomicField p ℚ)ˣ`). -/
theorem teichmullerCyclotomicUnit_not_pow_p (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3)
    (hB : bernoulliDivModP p k ≠ 0)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    ¬ ∃ w : CyclotomicField p ℚ,
      ((teichmullerCyclotomicUnit p hp.out hζ k : 𝓞 (CyclotomicField p ℚ)) :
        CyclotomicField p ℚ) = w ^ p := by
  rintro ⟨w, hw⟩
  have h0 := kummerLogDeriv_cyclotomicModPRed_eq_zero_of_isPowPrime p (by omega : 1 ≤ k)
    (by omega : k ≤ p - 2) ζ hζ (teichmullerCyclotomicUnit p hp.out hζ k) hw
  rw [kummerLogDeriv_teichmullerCyclotomicUnit p hp2 hk2 hkp ζ hζ, neg_eq_zero] at h0
  exact hB h0

/-- Relation between the raw Teichmüller product `∏_{a=1}^{p-1} (1 - ζ^a)^(a^(p-1-k))` and
`teichmullerCyclotomicUnit`: they differ by `(1 - ζ)^(∑_{a=1}^{p-1} a^(p-1-k))`. -/
theorem prod_one_sub_pow_teichmuller_eq_mul_teichmullerCyclotomicUnit (p : ℕ) (hp : p.Prime)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    ∏ a ∈ Finset.Ico 1 p, (1 - ζ ^ a) ^ (a ^ (p - 1 - k)) =
      (1 - ζ) ^ (∑ a ∈ Finset.Ico 1 p, a ^ (p - 1 - k)) *
        (teichmullerCyclotomicUnit p hp hζ k : 𝓞 (CyclotomicField p ℚ)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  unfold teichmullerCyclotomicUnit
  change _ = (∏ i ∈ Finset.Ico 1 p, (1 - ζ) ^ (i ^ (p - 1 - k))) *
    (Units.coeHom (𝓞 (CyclotomicField p ℚ))) _
  rw [map_prod,
    ← Finset.prod_attach (Finset.Ico 1 p) (fun a ↦ (1 - ζ) ^ (a ^ (p - 1 - k))),
    ← Finset.prod_mul_distrib,
    ← Finset.prod_attach (Finset.Ico 1 p) (fun a ↦ (1 - ζ ^ a) ^ (a ^ (p - 1 - k)))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Units.coeHom_apply, Units.val_pow_eq_pow_val, ← mul_pow]
  have h1 := one_sub_pow_mul_circularQuotientUnit hp le_rfl
    (by rw [pow_one]; exact hζ : IsPrimitiveRoot ζ (p ^ 1))
    (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp a.2).1 (Finset.mem_Ico.mp a.2).2)).symm
    (Nat.coprime_one_left p)
  rw [pow_one] at h1
  rw [h1]

/-- Divisibility of the exponent sum: `p ∣ ∑_{a=1}^{p-1} a^(p-1-k)` for `2 ≤ k ≤ p - 3`. -/
theorem prime_dvd_sum_Ico_pow {p k : ℕ} [Fact p.Prime] (hk2 : 2 ≤ k) (hkp : k ≤ p - 3) :
    p ∣ ∑ a ∈ Finset.Ico 1 p, a ^ (p - 1 - k) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simpa only [Nat.cast_pow] using
    sum_Ico_pow_eq_zero_modP (p := p) (m := p - 1 - k) (by omega) (by omega)

/-- **Unconditional non-$p$-th-power theorem for the raw Teichmüller product**: whenever
`bernoulliDivModP p k ≠ 0`, `∏_{a=1}^{p-1} (1 - ζ^a)^(a^(p-1-k))` is NOT a `p`-th power in
`CyclotomicField p ℚ`. -/
theorem prod_one_sub_pow_teichmuller_not_pow_p (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3)
    (hB : bernoulliDivModP p k ≠ 0)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    ¬ ∃ w : CyclotomicField p ℚ,
      (∏ a ∈ Finset.Ico 1 p, (1 - (ζ : CyclotomicField p ℚ) ^ a) ^ (a ^ (p - 1 - k))) = w ^ p := by
  rintro ⟨w, hw⟩
  obtain ⟨q, hq⟩ := prime_dvd_sum_Ico_pow (p := p) hk2 hkp
  have hrel := congrArg (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ))
    (prod_one_sub_pow_teichmuller_eq_mul_teichmullerCyclotomicUnit p hp.out ζ hζ k)
  simp only [map_prod, map_mul, map_pow, map_sub, map_one] at hrel
  rw [hq, mul_comm p q, pow_mul] at hrel
  have h1ζ : (1 : CyclotomicField p ℚ) - (ζ : CyclotomicField p ℚ) ≠ 0 := by
    simpa only [pow_one] using one_sub_coe_pow_ne_zero hp.out le_rfl
      (by rw [pow_one]; exact hζ : IsPrimitiveRoot ζ (p ^ 1)) (Nat.coprime_one_left p)
  apply teichmullerCyclotomicUnit_not_pow_p p hp2 hk2 hkp hB ζ hζ
  refine ⟨w / ((1 - (ζ : CyclotomicField p ℚ)) ^ q), ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero p (pow_ne_zero q h1ζ)), mul_comm, ← hrel, hw]

/-! ### Section 4: Connection to `PadicComplex.padicLFunction` and Non-Vacuity Witnesses -/

/-- **Kubota–Leopoldt $p$-adic $L$-function evaluation at even negative integers**:
for every odd prime `p` and every even `k ≥ 2`,
`L_p(1 - k, ω^k) = -(1 - p^(k - 1)) * (B_k / k)` in `ℂ_[p]`. -/
theorem padicLFunction_teichmullerPow_one_sub_even (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk2 : 2 ≤ k) :
    PadicComplex.padicLFunction p (PadicComplex.teichmullerPow p k) (1 - (k : ℂ_[p])) =
      -(1 - (p : ℂ_[p]) ^ (k - 1)) * ((bernoulli k / (k : ℚ) : ℚ) : ℂ_[p]) := by
  have hq : PadicComplex.teichmullerConductor p = p :=
    PadicComplex.teichmullerConductor_of_ne_two hp2
  have h1 := PadicComplex.padicLFunction_one_sub_natCast_succ (p := p)
    (PadicComplex.teichmullerPow p k) (F := p) (by rw [hq]) (by rw [hq]) hp.out.ne_zero (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
  rw [h1]
  have hset : (Finset.Icc 1 p).filter (fun a ↦ ¬ p ∣ a) = Finset.Ico 1 p := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨⟨h1, h2⟩, hnd⟩ ↦ ⟨h1, lt_of_le_of_ne h2 (fun h ↦ hnd (h ▸ dvd_rfl))⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, le_of_lt h2⟩, Nat.not_dvd_of_pos_of_lt h1 h2⟩⟩
  rw [hset]
  have hterm : ∀ a ∈ Finset.Ico 1 p,
      PadicComplex.teichmullerPow p k (a : ZMod (PadicComplex.teichmullerConductor p)) *
        (PadicComplex.teichmullerDirichletChar p
          (a : ZMod (PadicComplex.teichmullerConductor p)))⁻¹ ^ k *
        (((Polynomial.bernoulli k).eval ((a : ℚ) / (p : ℚ)) : ℚ) : ℂ_[p]) =
      (((Polynomial.bernoulli k).eval ((a : ℚ) / (p : ℚ)) : ℚ) : ℂ_[p]) := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have hnd : ¬ (p : ℤ) ∣ (a : ℤ) :=
      Int.ofNat_dvd.not.mpr (Nat.not_dvd_of_pos_of_lt ha.1 ha.2)
    have hχ := PadicComplex.teichmullerPow_apply_intCast (p := p) (k : ℤ) hnd
    simp only [Int.cast_natCast, zpow_natCast] at hχ
    have hne : PadicComplex.teichmullerDirichletChar p
        (a : ZMod (PadicComplex.teichmullerConductor p)) ≠ 0 := by
      simpa using PadicComplex.teichmullerDirichletChar_ne_zero (p := p) hnd
    rw [hχ, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hrat_sum : (p : ℚ) ^ (k - 1) *
      ∑ a ∈ Finset.Ico 1 p, (Polynomial.bernoulli k).eval ((a : ℚ) / (p : ℚ)) =
      (1 - (p : ℚ) ^ (k - 1)) * bernoulli k := by
    have hmul := PadicComplex.bernoulli_mul_eq k p hp.out.pos 0
    simp only [zero_add, Polynomial.bernoulli_eval_zero] at hmul
    have hr : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := hp.out.pos; omega
    rw [hr, Finset.sum_insert (by simp), Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero,
      show (p : ℚ) ^ k = (p : ℚ) ^ (k - 1) * (p : ℚ) by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]] at hmul
    have hdiv : (p : ℚ) ^ (k - 1) *
        (bernoulli k + ∑ a ∈ Finset.Ico 1 p, (Polynomial.bernoulli k).eval ((a : ℚ) / (p : ℚ))) =
        bernoulli k :=
      mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) (by linarith)
    linarith
  have hcp_sum := congrArg (Rat.cast : ℚ → ℂ_[p]) hrat_sum
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sum, Rat.cast_sub,
    Rat.cast_one] at hcp_sum
  rw [mul_assoc, hcp_sum, Rat.cast_div, Rat.cast_natCast]
  ring

private lemma exists_primitiveRoot_ringOfIntegers_prime (p : ℕ) (hp : p.Prime) :
    ∃ ζ : 𝓞 (CyclotomicField p ℚ), IsPrimitiveRoot ζ p := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let z : CyclotomicField p ℚ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hz : IsPrimitiveRoot z p := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  exact ⟨⟨z, hz.isIntegral hp.pos⟩,
    hz.of_map_of_injective
      (IsFractionRing.injective (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ))⟩

/-- Concrete non-vacuity witness for `p = 5, k = 2`: `bernoulliDivModP 5 2 = 3 ≠ 0`, so
`teichmullerCyclotomicUnit` is unconditionally not a `5`-th power in `CyclotomicField 5 ℚ`. -/
theorem witness_bernoulliDivModP_p5_k2 :
    bernoulliDivModP 5 2 = 3 ∧
      ∃ (ζ : 𝓞 (CyclotomicField 5 ℚ)) (hζ : IsPrimitiveRoot ζ 5),
        ¬ ∃ w : CyclotomicField 5 ℚ,
          ((teichmullerCyclotomicUnit 5 (by decide) hζ 2 : 𝓞 (CyclotomicField 5 ℚ)) :
            CyclotomicField 5 ℚ) = w ^ 5 := by
  have h12ne : ((12 : ℕ) : ZMod 5) ≠ 0 := by decide
  have h12mul : ((1 : ℤ) : ZMod 5) = (3 : ZMod 5) * ((12 : ℕ) : ZMod 5) := by decide
  have hne : (3 : ZMod 5) ≠ 0 := by decide
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hval : bernoulliDivModP 5 2 = 3 := by
    rw [bernoulliDivModP_apply,
      ratModP_eq_of_div (p := 5) (a := 1) (b := 12) (by decide) (by rw [bernoulli_two]; norm_num)]
    exact mul_right_cancel₀ h12ne (by rw [mul_assoc, inv_mul_cancel₀ h12ne, mul_one]; exact h12mul)
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_ringOfIntegers_prime 5 (by decide)
  exact ⟨hval, ζ, hζ, teichmullerCyclotomicUnit_not_pow_p 5 (by decide) (le_refl 2)
    (le_refl 2) (hval ▸ hne) ζ hζ⟩

/-- Concrete non-vacuity witness for `p = 7, k = 4`: `bernoulliDivModP 7 4 = 6 ≠ 0`, so
`teichmullerCyclotomicUnit` is unconditionally not a `7`-th power in `CyclotomicField 7 ℚ`. -/
theorem witness_bernoulliDivModP_p7_k4 :
    bernoulliDivModP 7 4 = 6 ∧
      ∃ (ζ : 𝓞 (CyclotomicField 7 ℚ)) (hζ : IsPrimitiveRoot ζ 7),
        ¬ ∃ w : CyclotomicField 7 ℚ,
          ((teichmullerCyclotomicUnit 7 (by decide) hζ 4 : 𝓞 (CyclotomicField 7 ℚ)) :
            CyclotomicField 7 ℚ) = w ^ 7 := by
  have h120ne : ((120 : ℕ) : ZMod 7) ≠ 0 := by decide
  have h120mul : ((-1 : ℤ) : ZMod 7) = (6 : ZMod 7) * ((120 : ℕ) : ZMod 7) := by decide
  have hne : (6 : ZMod 7) ≠ 0 := by decide
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hB4 : bernoulli 4 = -(1 / 30 : ℚ) := by
    have hs := sum_bernoulli 5
    have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
    have hc : Nat.choose 5 2 = 10 := by decide
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show (5 : ℕ) ≠ 1 by decide, ↓reduceIte, bernoulli_zero, bernoulli_one, bernoulli_two, h3,
      hc] at hs
    norm_num at hs; linarith
  have hval : bernoulliDivModP 7 4 = 6 := by
    rw [bernoulliDivModP_apply,
      ratModP_eq_of_div (p := 7) (a := -1) (b := 120) (by decide) (by rw [hB4]; norm_num)]
    exact mul_right_cancel₀ h120ne
      (by rw [mul_assoc, inv_mul_cancel₀ h120ne, mul_one]; exact h120mul)
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_ringOfIntegers_prime 7 (by decide)
  exact ⟨hval, ζ, hζ, teichmullerCyclotomicUnit_not_pow_p 7 (by decide) (by decide)
    (le_refl 4) (hval ▸ hne) ζ hζ⟩

end NumberField.CyclotomicSoule
