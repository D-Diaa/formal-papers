module

public import PaperLib.Algebra.MvPolynomial.HasseDeriv
public import Mathlib.RingTheory.MvPowerSeries.Rename

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Fourier–Jacobi Expansions, the $q = 1 + T$ Serre–Tate Bridge, and Binomial Taylor Coefficients

This module formalizes the characteristic-free algebraic bridge between cuspidal Fourier–Jacobi
polynomial $q$-expansions and Serre–Tate formal torus Taylor $T$-expansions centered at the unit
character $q = 1 + T$ on PEL-type Shimura varieties (H. Hida, *p-Adic Automorphic Forms on Shimura
Varieties*, Ch. 6–8, §§8.4.2–8.4.4, and K.-W. Lan, *Arithmetic Compactifications of PEL-Type
Shimura Varieties*, Ch. 5–7, §§5.3 and 7.1):

1. **Algebraic Fourier–Jacobi-to-Serre–Tate coordinate bridge (`fjToSerreTateAlgHom`,
   `serreTateCharSeries`, `fjPolyOfSupport`)**: the `R`-algebra homomorphism
   `MvPolynomial σ R →ₐ[R] MvPowerSeries σ R` defined as `MvPolynomial.hasseJetAtHom (fun _ ↦ 1)`,
   mapping each variable `q_i = X i` to `1 + T_i = 1 + MvPowerSeries.X i` and each monomial `q^β`
   to `∏ i, (1 + T_i)^(β i)`, with characteristic-free injectivity over every `[CommRing R]`,
   Hasse–Schmidt and invariant derivation intertwining `(1 + T_i) ∂_{T_i} ↔ q_i ∂_{q_i}`, and
   origin CM evaluation `constantCoeff = eval 1 = ∑ β ∈ P.support, P.coeff β`.
2. **Exact multivariate binomial transform and Möbius binomial recovery (`serreTateTaylorOfFJ`,
   `recoverFJCoeffFromSerreTate`)**: multivariate binomial formula for Serre–Tate Taylor
   coefficients, triangular vanishing bounds, alternating binomial orthogonality, and two-sided
   finite recovery of univariate Fourier–Jacobi coefficients on `Fin 1` and `Unit`.
3. **Base-change commutation, Hasse-invariant divisibility, two-step `(σ₁ ⊕ σ₂)` cusp–abelian
   theta compatibility, and Frobenius congruences (`fjThetaBlock`, `fjThetaExpansion`,
   `splitMultiIndex`)**: naturality along ring homomorphisms `φ : R →+* S`, ideal/divisibility
   equivalence between Fourier–Jacobi and Serre–Tate coefficients, `rename`/`killCompl`
   compatibility on `σ₁ ⊕ σ₂`, factored Taylor coefficients of Weil-theta blocks, and
   characteristic-`p` Frobenius congruences with a composite `ZMod 4` counterexample.
4. **Concrete Taylor tables over `ℤ` and `ZMod 9` and unbounded-support non-stabilization
   (`witnessFJPoly`, `unweightedGeomSerreTatePartialSum`, `dampedGeomSerreTatePartialSum`)**:
   explicit Serre–Tate Taylor tables for `1 + 3 q_0 + 5 q_0^2 q_1` over `ℤ` and `ZMod 9`,
   Hockey-Stick divergence `[T^k] ∑_{m < M} (1 + T)^m = M.choose (k + 1)` at `T = 0`, and
   nilpotent `ϖ^r = 0` stabilization of `ϖ`-damped geometric sums.

## Main declarations

* `fjToSerreTateAlgHom`, `serreTateCharSeries`, `fjPolyOfSupport`, `fjToSerreTateAlgHom_X`,
  `fjToSerreTateAlgHom_eq_coe_taylor`, `serreTateCharSeries_eq_finsuppProd`,
  `fjToSerreTateAlgHom_injective`, `serreTateCharSeries_injective`, `serreTateCharSeries_ne_zero`,
  `hasseDeriv_fjToSerreTateAlgHom`, `pderiv_fjToSerreTateAlgHom`,
  `torusInvDeriv_fjToSerreTateAlgHom`, `torusInvDeriv_serreTateCharSeries`,
  `sum_torusInvDeriv_fjToSerreTateAlgHom_of_isHomogeneous`, `constantCoeff_fjToSerreTateAlgHom`,
  `constantCoeff_fjToSerreTateAlgHom_eq_sum_support`, `isUnit_serreTateCharSeries`,
  `le_orderAt_one_iff_coeff_fjToSerreTateAlgHom_eq_zero`, `orderAt_one_eq_top_iff_eq_zero`.
* `serreTateTaylorOfFJ`, `coeff_serreTateCharSeries`, `coeff_fjToSerreTateAlgHom_fjPolyOfSupport`,
  `coeff_fjToSerreTateAlgHom_sum_smul`, `coeff_fjToSerreTateAlgHom_eq_serreTateTaylorOfFJ`,
  `recoverFJCoeffFromSerreTate`, `alternating_sum_choose_mul_choose`,
  `recoverFJCoeffFromSerreTate_binomial_sum`, `binomial_sum_recoverFJCoeffFromSerreTate`,
  `recoverFJCoeffFromSerreTate_fin_one`, `recoverFJCoeffFromSerreTate_unit`.
* `map_fjToSerreTateAlgHom`, `forall_coeff_fjToSerreTateAlgHom_mem_ideal_iff`,
  `forall_dvd_coeff_fjToSerreTateAlgHom_iff`, `fjThetaBlock`, `fjThetaExpansion`,
  `splitMultiIndex`, `fjToSerreTateAlgHom_rename`, `coeff_splitMultiIndex_fjThetaExpansion`,
  `killCompl_inl_fjThetaExpansion`, `killCompl_inr_fjThetaExpansion`,
  `fjToSerreTateAlgHom_X_pow_char`, `fjToSerreTateAlgHom_X_pow_char_pow`,
  `fjToSerreTateAlgHom_X_pow_div_mod_char`, `serreTateCharSeries_nsmul_char_pow`,
  `fjToSerreTateAlgHom_X_pow_four_zmod_four_ne`.
* `witnessFJPoly`, `eval_zero_witnessFJPoly`, `coeff_witnessFJPoly_int`,
  `constantCoeff_witnessFJPoly_zmod_nine`, `coeff_witnessFJPoly_zmod_nine`,
  `fjToSerreTateAlgHom_witnessFJPoly_zmod_nine_ne_zero`, `unweightedGeomSerreTatePartialSum`,
  `constantCoeff_one_add_X_pow`, `constantCoeff_unweightedGeomSerreTatePartialSum`,
  `coeff_unweightedGeomSerreTatePartialSum`, `not_stabilizes_constantCoeff_unweighted_geom`,
  `not_stabilizes_coeff_unweighted_geom`, `dampedGeomSerreTatePartialSum`,
  `dampedGeomSerreTatePartialSum_eq_of_pow_eq_zero`,
  `one_sub_mul_dampedGeomSerreTatePartialSum`.
-/

@[expose] public section

namespace UnitaryShimura.SerreTateCompletion.FourierJacobiBridge

open Finsupp

/-! ### 1. Algebraic Fourier–Jacobi-to-Serre–Tate Coordinate Bridge -/

section CoordinateBridge

/-- The algebraic Fourier–Jacobi-to-Serre–Tate coordinate `R`-algebra homomorphism
`MvPolynomial σ R →ₐ[R] MvPowerSeries σ R`, defined as `MvPolynomial.hasseJetAtHom (fun _ ↦ 1)`
(`\label{def:fjb-alg-hom}`). -/
noncomputable def fjToSerreTateAlgHom (σ R : Type*) [CommRing R] :
    MvPolynomial σ R →ₐ[R] MvPowerSeries σ R :=
  MvPolynomial.hasseJetAtHom (fun _ : σ ↦ (1 : R))

/-- Definitional identification of `fjToSerreTateAlgHom` (`\label{def:fjb-alg-hom}`). -/
theorem fjToSerreTateAlgHom_def (σ R : Type*) [CommRing R] :
    fjToSerreTateAlgHom σ R = MvPolynomial.hasseJetAtHom (fun _ : σ ↦ (1 : R)) := rfl

/-- Applied form of `fjToSerreTateAlgHom_def` (`\label{def:fjb-alg-hom}`). -/
theorem fjToSerreTateAlgHom_apply (σ R : Type*) [CommRing R] (P : MvPolynomial σ R) :
    fjToSerreTateAlgHom σ R P = MvPolynomial.hasseJetAtHom (fun _ : σ ↦ (1 : R)) P := rfl

/-- `fjToSerreTateAlgHom σ R P` equals the coercion of `MvPolynomial.taylor (fun _ ↦ 1) P`
(`\label{def:fjb-alg-hom}`). -/
theorem fjToSerreTateAlgHom_eq_coe_taylor (σ R : Type*) [CommRing R] (P : MvPolynomial σ R) :
    fjToSerreTateAlgHom σ R P =
      (MvPolynomial.taylor (fun _ : σ ↦ (1 : R)) P : MvPowerSeries σ R) := by
  rw [fjToSerreTateAlgHom_apply, MvPolynomial.hasseJetAtHom_eq_coe_taylor]

/-- The `ν`-th Serre–Tate Taylor coefficient of `fjToSerreTateAlgHom σ R P` equals
`MvPolynomial.eval (fun _ ↦ 1) (MvPolynomial.hasseDeriv ν P)` (`\label{def:fjb-alg-hom}`). -/
theorem coeff_fjToSerreTateAlgHom (σ R : Type*) [CommRing R] (ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R P) =
      MvPolynomial.eval (fun _ : σ ↦ (1 : R)) (MvPolynomial.hasseDeriv ν P) := by
  rw [fjToSerreTateAlgHom_apply, MvPolynomial.coeff_hasseJetAtHom]

/-- `fjToSerreTateAlgHom` maps `MvPolynomial.C r` to `MvPowerSeries.C r`
(`\label{def:fjb-alg-hom}`). -/
theorem fjToSerreTateAlgHom_C (σ R : Type*) [CommRing R] (r : R) :
    fjToSerreTateAlgHom σ R (MvPolynomial.C r) = MvPowerSeries.C r := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_fjToSerreTateAlgHom, MvPowerSeries.coeff_C]
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [MvPolynomial.hasseDeriv_C hd, map_zero, ite_eq_right hd]

/-- `fjToSerreTateAlgHom` maps each variable `MvPolynomial.X i` to `1 + MvPowerSeries.X i`
(`\label{def:fjb-alg-hom}`). -/
theorem fjToSerreTateAlgHom_X (σ R : Type*) [CommRing R] (i : σ) :
    fjToSerreTateAlgHom σ R (MvPolynomial.X i) = 1 + MvPowerSeries.X i := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_fjToSerreTateAlgHom, MvPolynomial.hasseDeriv_X, map_add, MvPowerSeries.coeff_one,
    MvPowerSeries.coeff_X]
  by_cases hd0 : d = 0
  · subst hd0
    have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h i
    simp [hne]
  · by_cases hd1 : d = Finsupp.single i 1
    · subst hd1
      simp [hd0]
    · simp [hd0, hd1]

/-- `fjToSerreTateAlgHom` sends `X i ^ m` to `(1 + MvPowerSeries.X i) ^ m`
(`\label{def:fjb-alg-hom}`). -/
theorem fjToSerreTateAlgHom_X_pow (σ R : Type*) [CommRing R] (i : σ) (m : ℕ) :
    fjToSerreTateAlgHom σ R (MvPolynomial.X i ^ m) = (1 + MvPowerSeries.X i) ^ m := by
  rw [map_pow, fjToSerreTateAlgHom_X]

/-- Serre–Tate formal character power series `χ_β(T) = fjToSerreTateAlgHom σ R (monomial β 1)`
(`\label{def:fjb-alg-hom}`). -/
noncomputable def serreTateCharSeries (σ R : Type*) [CommRing R] (β : σ →₀ ℕ) :
    MvPowerSeries σ R :=
  fjToSerreTateAlgHom σ R (MvPolynomial.monomial β 1)

/-- Definitional unfolding of `serreTateCharSeries` (`\label{def:fjb-alg-hom}`). -/
theorem serreTateCharSeries_def (σ R : Type*) [CommRing R] (β : σ →₀ ℕ) :
    serreTateCharSeries σ R β = fjToSerreTateAlgHom σ R (MvPolynomial.monomial β 1) := rfl

/-- At `β = 0`, `serreTateCharSeries σ R 0 = 1` (`\label{def:fjb-alg-hom}`). -/
@[scoped simp] theorem serreTateCharSeries_zero (σ R : Type*) [CommRing R] :
    serreTateCharSeries σ R 0 = 1 := by
  rw [serreTateCharSeries_def, MvPolynomial.monomial_zero', map_one, map_one]

/-- Multiplicativity `χ_{β₁ + β₂}(T) = χ_{β₁}(T) * χ_{β₂}(T)` (`\label{def:fjb-alg-hom}`). -/
theorem serreTateCharSeries_add (σ R : Type*) [CommRing R] (β₁ β₂ : σ →₀ ℕ) :
    serreTateCharSeries σ R (β₁ + β₂) =
      serreTateCharSeries σ R β₁ * serreTateCharSeries σ R β₂ := by
  rw [serreTateCharSeries_def, serreTateCharSeries_def, serreTateCharSeries_def, ← map_mul,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- On `Finsupp.single i m`, `serreTateCharSeries` equals `(1 + MvPowerSeries.X i) ^ m`
(`\label{def:fjb-alg-hom}`). -/
@[scoped simp] theorem serreTateCharSeries_single (σ R : Type*) [CommRing R] (i : σ) (m : ℕ) :
    serreTateCharSeries σ R (Finsupp.single i m) = (1 + MvPowerSeries.X i) ^ m := by
  rw [serreTateCharSeries_def, ← MvPolynomial.X_pow_eq_monomial, fjToSerreTateAlgHom_X_pow]

/-- Multivariate product formula `χ_β(T) = ∏ i ∈ β.support, (1 + T_i)^(β_i)`
(`\label{def:fjb-alg-hom}`). -/
theorem serreTateCharSeries_eq_finsuppProd (σ R : Type*) [CommRing R] (β : σ →₀ ℕ) :
    serreTateCharSeries σ R β = β.prod fun i m ↦ (1 + MvPowerSeries.X i) ^ m := by
  rw [serreTateCharSeries_def, MvPolynomial.monic_monomial_eq, map_finsuppProd]
  exact Finsupp.prod_congr fun i _ ↦ fjToSerreTateAlgHom_X_pow σ R i (β i)

/-- Image of `MvPolynomial.monomial β c` under `fjToSerreTateAlgHom` (`\label{def:fjb-alg-hom}`). -/
theorem fjToSerreTateAlgHom_monomial (σ R : Type*) [CommRing R] (β : σ →₀ ℕ) (c : R) :
    fjToSerreTateAlgHom σ R (MvPolynomial.monomial β c) = c • serreTateCharSeries σ R β := by
  have hm : MvPolynomial.monomial β c = c • MvPolynomial.monomial β (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, AlgHom.map_smul_of_tower, serreTateCharSeries_def]

/-- Finite-support Fourier–Jacobi polynomial `P_{S, c}(q) = ∑ β ∈ S, monomial β (c β)`
(`\label{def:fjb-alg-hom}`). -/
noncomputable def fjPolyOfSupport {σ R : Type*} [CommRing R]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) : MvPolynomial σ R :=
  ∑ β ∈ S, MvPolynomial.monomial β (c β)

/-- Definitional unfolding of `fjPolyOfSupport` (`\label{def:fjb-alg-hom}`). -/
theorem fjPolyOfSupport_def {σ R : Type*} [CommRing R] (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) :
    fjPolyOfSupport S c = ∑ β ∈ S, MvPolynomial.monomial β (c β) := rfl

/-- Scalar-multiple presentation `fjPolyOfSupport S c = ∑ β ∈ S, c β • monomial β 1`
(`\label{def:fjb-alg-hom}`). -/
theorem fjPolyOfSupport_eq_sum_smul {σ R : Type*} [CommRing R]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) :
    fjPolyOfSupport S c = ∑ β ∈ S, c β • MvPolynomial.monomial β (1 : R) := by
  rw [fjPolyOfSupport_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Reconstructing any polynomial `P` from `P.support` and `P.coeff` (`\label{def:fjb-alg-hom}`). -/
@[scoped simp]
theorem fjPolyOfSupport_support_coeff {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    fjPolyOfSupport P.support P.coeff = P := P.as_sum.symm

/-- **Characteristic-free faithfulness**: `fjToSerreTateAlgHom σ R` is injective over every
commutative ring `R` (`\label{thm:fjb-injective-diff-cm}`). -/
theorem fjToSerreTateAlgHom_injective (σ R : Type*) [CommRing R] :
    Function.Injective (fjToSerreTateAlgHom σ R) :=
  MvPolynomial.hasseJetAtHom_injective (fun _ : σ ↦ (1 : R))

/-- Two Fourier–Jacobi polynomials have equal Serre–Tate expansions iff they are equal
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem fjToSerreTateAlgHom_eq_iff {σ R : Type*} [CommRing R] {P Q : MvPolynomial σ R} :
    fjToSerreTateAlgHom σ R P = fjToSerreTateAlgHom σ R Q ↔ P = Q :=
  (fjToSerreTateAlgHom_injective σ R).eq_iff

/-- `fjToSerreTateAlgHom σ R P = 0` iff `P = 0` (`\label{thm:fjb-injective-diff-cm}`). -/
theorem fjToSerreTateAlgHom_eq_zero_iff {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    fjToSerreTateAlgHom σ R P = 0 ↔ P = 0 := by
  rw [← map_zero (fjToSerreTateAlgHom σ R), fjToSerreTateAlgHom_eq_iff]

/-- Over `[Nontrivial R]`, `serreTateCharSeries σ R` is injective
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem serreTateCharSeries_injective (σ R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (serreTateCharSeries σ R) := by
  classical
  intro β₁ β₂ h
  have hm := fjToSerreTateAlgHom_injective σ R h
  have hc := congrArg (fun P : MvPolynomial σ R ↦ P.coeff β₁) hm
  rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, MvPolynomial.coeff_monomial] at hc
  by_cases heq : β₂ = β₁
  · exact heq.symm
  · rw [ite_eq_right heq] at hc
    exact False.elim (one_ne_zero hc)

/-- Over `[Nontrivial R]`, every `serreTateCharSeries σ R β` is nonzero
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem serreTateCharSeries_ne_zero (σ R : Type*) [CommRing R] [Nontrivial R] (β : σ →₀ ℕ) :
    serreTateCharSeries σ R β ≠ 0 := by
  rw [serreTateCharSeries_def, ne_eq, fjToSerreTateAlgHom_eq_zero_iff,
    MvPolynomial.monomial_eq_zero]
  exact one_ne_zero

/-- **Hasse–Schmidt differential intertwining**: `MvPowerSeries.hasseDeriv ν` intertwines
`fjToSerreTateAlgHom` with `MvPolynomial.hasseDeriv ν` (`\label{thm:fjb-injective-diff-cm}`). -/
theorem hasseDeriv_fjToSerreTateAlgHom (σ R : Type*) [CommRing R]
    (ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPowerSeries.hasseDeriv ν (fjToSerreTateAlgHom σ R P) =
      fjToSerreTateAlgHom σ R (MvPolynomial.hasseDeriv ν P) := by
  rw [fjToSerreTateAlgHom_apply, fjToSerreTateAlgHom_apply, MvPolynomial.hasseDeriv_hasseJetAtHom]

/-- First-order partial derivative intertwining (`\label{thm:fjb-injective-diff-cm}`). -/
theorem pderiv_fjToSerreTateAlgHom (σ R : Type*) [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    MvPowerSeries.pderiv i (fjToSerreTateAlgHom σ R P) =
      fjToSerreTateAlgHom σ R (MvPolynomial.pderiv i P) := by
  rw [← MvPowerSeries.hasseDeriv_single_one, hasseDeriv_fjToSerreTateAlgHom,
    MvPolynomial.hasseDeriv_single_one]

/-- **Invariant formal torus derivation intertwining**: `(1 + T_i) ∂_{T_i}` intertwines with
`q_i ∂_{q_i}` (`\label{thm:fjb-injective-diff-cm}`). -/
theorem torusInvDeriv_fjToSerreTateAlgHom (σ R : Type*) [CommRing R]
    (i : σ) (P : MvPolynomial σ R) :
    (1 + MvPowerSeries.X i) * MvPowerSeries.pderiv i (fjToSerreTateAlgHom σ R P) =
      fjToSerreTateAlgHom σ R (MvPolynomial.X i * MvPolynomial.pderiv i P) := by
  rw [pderiv_fjToSerreTateAlgHom, ← fjToSerreTateAlgHom_X, ← map_mul]

/-- Eigencharacter equation `(1 + T_i) ∂_{T_i} χ_β(T) = β_i • χ_β(T)`
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem torusInvDeriv_serreTateCharSeries (σ R : Type*) [CommRing R] (i : σ) (β : σ →₀ ℕ) :
    (1 + MvPowerSeries.X i) * MvPowerSeries.pderiv i (serreTateCharSeries σ R β) =
      β i • serreTateCharSeries σ R β := by
  rw [serreTateCharSeries_def, torusInvDeriv_fjToSerreTateAlgHom,
    MvPolynomial.X_mul_pderiv_monomial, map_nsmul]

/-- **Homogeneous Euler identity in Serre–Tate coordinates**
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem sum_torusInvDeriv_fjToSerreTateAlgHom_of_isHomogeneous {σ R : Type*} [CommRing R]
    {n : ℕ} {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) {s : Finset σ} (hs : P.vars ⊆ s) :
    ∑ i ∈ s, (1 + MvPowerSeries.X i) * MvPowerSeries.pderiv i (fjToSerreTateAlgHom σ R P) =
      n • fjToSerreTateAlgHom σ R P := by
  have heq : ∑ i ∈ s, (1 + MvPowerSeries.X i) *
      MvPowerSeries.pderiv i (fjToSerreTateAlgHom σ R P) =
        fjToSerreTateAlgHom σ R
          (∑ i ∈ s, MvPolynomial.X i * MvPolynomial.hasseDeriv (Finsupp.single i 1) P) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.hasseDeriv_single_one, torusInvDeriv_fjToSerreTateAlgHom]
  rw [heq, hP.sum_X_mul_hasseDeriv_single_one hs, map_nsmul]

/-- **Origin CM value**: `constantCoeff (fjToSerreTateAlgHom σ R P) = eval (fun _ ↦ 1) P`
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem constantCoeff_fjToSerreTateAlgHom (σ R : Type*) [CommRing R] (P : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (fjToSerreTateAlgHom σ R P) =
      MvPolynomial.eval (fun _ : σ ↦ (1 : R)) P := by
  rw [fjToSerreTateAlgHom_apply, MvPolynomial.constantCoeff_hasseJetAtHom]

/-- Evaluating `MvPolynomial.monomial β c` at `fun _ ↦ 1` returns `c`. -/
private lemma eval_one_monomial {σ R : Type*} [CommRing R] (β : σ →₀ ℕ) (c : R) :
    MvPolynomial.eval (fun _ : σ ↦ (1 : R)) (MvPolynomial.monomial β c) = c := by
  rw [MvPolynomial.eval_monomial]
  have hp : (β.prod fun _ k ↦ (1 : R) ^ k) = 1 := Finset.prod_eq_one fun _ _ ↦ one_pow _
  rw [hp, mul_one]

/-- Evaluating `P` at `fun _ ↦ 1` equals `∑ β ∈ P.support, P.coeff β`
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem eval_one_eq_sum_support {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    MvPolynomial.eval (fun _ : σ ↦ (1 : R)) P = ∑ β ∈ P.support, P.coeff β := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun β _ ↦ eval_one_monomial β (P.coeff β)

/-- **Origin CM value as sum of Fourier–Jacobi coefficients**
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem constantCoeff_fjToSerreTateAlgHom_eq_sum_support (σ R : Type*) [CommRing R]
    (P : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (fjToSerreTateAlgHom σ R P) = ∑ β ∈ P.support, P.coeff β := by
  rw [constantCoeff_fjToSerreTateAlgHom, eval_one_eq_sum_support]

/-- Every `serreTateCharSeries` has constant term `1` (`\label{thm:fjb-injective-diff-cm}`). -/
theorem constantCoeff_serreTateCharSeries (σ R : Type*) [CommRing R] (β : σ →₀ ℕ) :
    MvPowerSeries.constantCoeff (serreTateCharSeries σ R β) = 1 := by
  rw [serreTateCharSeries_def, constantCoeff_fjToSerreTateAlgHom, eval_one_monomial]

/-- Every `serreTateCharSeries σ R β` is a unit in `MvPowerSeries σ R`
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem isUnit_serreTateCharSeries (σ R : Type*) [CommRing R] (β : σ →₀ ℕ) :
    IsUnit (serreTateCharSeries σ R β) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_serreTateCharSeries]
  exact isUnit_one

/-- **Vanishing-order characterization at the CM point `q = 1`**
(`\label{thm:fjb-injective-diff-cm}`). -/
theorem le_orderAt_one_iff_coeff_fjToSerreTateAlgHom_eq_zero (σ R : Type*) [CommRing R]
    (P : MvPolynomial σ R) (n : ℕ) :
    (n : ℕ∞) ≤ P.orderAt (fun _ : σ ↦ (1 : R)) ↔
      ∀ ν : σ →₀ ℕ, ν.degree < n → MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R P) = 0 := by
  rw [fjToSerreTateAlgHom_apply, MvPolynomial.le_orderAt_iff_hasseJetAtHom]

/-- `P.orderAt (fun _ ↦ 1) = ⊤` iff `P = 0` (`\label{thm:fjb-injective-diff-cm}`). -/
theorem orderAt_one_eq_top_iff_eq_zero {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    P.orderAt (fun _ : σ ↦ (1 : R)) = ⊤ ↔ P = 0 := by
  rw [MvPolynomial.orderAt_eq_top_iff_hasseJetAtHom_eq_zero, ← fjToSerreTateAlgHom_apply,
    fjToSerreTateAlgHom_eq_zero_iff]

end CoordinateBridge

/-! ### 2. Exact Multivariate Binomial Transform and Möbius Binomial Recovery -/

section BinomialTransformAndRecovery

/-- **Multivariate binomial Taylor transform**
`∑ β ∈ S, c β * ∏ i ∈ ν.support, (β i).choose (ν i)` (`\label{def:fjb-binomial-transform}`). -/
def serreTateTaylorOfFJ {σ R : Type*} [CommRing R]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) (ν : σ →₀ ℕ) : R :=
  ∑ β ∈ S, c β * ((ν.prod fun i k ↦ (β i).choose k : ℕ) : R)

/-- Definitional unfolding of `serreTateTaylorOfFJ` (`\label{def:fjb-binomial-transform}`). -/
theorem serreTateTaylorOfFJ_def {σ R : Type*} [CommRing R]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) (ν : σ →₀ ℕ) :
    serreTateTaylorOfFJ S c ν =
      ∑ β ∈ S, c β * ((ν.prod fun i k ↦ (β i).choose k : ℕ) : R) := rfl

/-- Over `∅`, `serreTateTaylorOfFJ` vanishes (`\label{def:fjb-binomial-transform}`). -/
@[scoped simp] theorem serreTateTaylorOfFJ_empty {σ R : Type*} [CommRing R]
    (c : (σ →₀ ℕ) → R) (ν : σ →₀ ℕ) :
    serreTateTaylorOfFJ (∅ : Finset (σ →₀ ℕ)) c ν = 0 := by
  rw [serreTateTaylorOfFJ_def, Finset.sum_empty]

/-- At `ν = 0`, `serreTateTaylorOfFJ S c 0 = ∑ β ∈ S, c β`
(`\label{def:fjb-binomial-transform}`). -/
@[scoped simp] theorem serreTateTaylorOfFJ_zero_right {σ R : Type*} [CommRing R]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) :
    serreTateTaylorOfFJ S c 0 = ∑ β ∈ S, c β := by
  rw [serreTateTaylorOfFJ_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Exact binomial formula for `serreTateCharSeries`**:
`[T^ν] χ_β(T) = ∏ i ∈ ν.support, (β i).choose (ν i)` (`\label{thm:fjb-binomial-taylor}`). -/
theorem coeff_serreTateCharSeries (σ R : Type*) [CommRing R] (β ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (serreTateCharSeries σ R β) =
      ((ν.prod fun i k ↦ (β i).choose k : ℕ) : R) := by
  rw [serreTateCharSeries_def, coeff_fjToSerreTateAlgHom, MvPolynomial.hasseDeriv_monomial,
    mul_one, eval_one_monomial]

/-- Upper-triangular vanishing: if `¬ ν ≤ β`, then `[T^ν] χ_β(T) = 0`
(`\label{thm:fjb-binomial-taylor}`). -/
theorem coeff_serreTateCharSeries_of_not_le (σ R : Type*) [CommRing R]
    {β ν : σ →₀ ℕ} (h : ¬ ν ≤ β) :
    MvPowerSeries.coeff ν (serreTateCharSeries σ R β) = 0 := by
  rw [coeff_serreTateCharSeries, Finsupp.prod_choose_eq_zero h, Nat.cast_zero]

/-- Unit diagonal normalization `[T^β] χ_β(T) = 1` (`\label{thm:fjb-binomial-taylor}`). -/
theorem coeff_serreTateCharSeries_self (σ R : Type*) [CommRing R] (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (serreTateCharSeries σ R β) = 1 := by
  rw [coeff_serreTateCharSeries]
  have hp : (β.prod fun i k ↦ (β i).choose k) = 1 :=
    Finset.prod_eq_one fun i _ ↦ Nat.choose_self (β i)
  rw [hp, Nat.cast_one]

/-- Exact Serre–Tate Taylor coefficient of `monomial β a` (`\label{thm:fjb-binomial-taylor}`). -/
theorem coeff_fjToSerreTateAlgHom_monomial (σ R : Type*) [CommRing R] (β ν : σ →₀ ℕ) (a : R) :
    MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R (MvPolynomial.monomial β a)) =
      a * ((ν.prod fun i k ↦ (β i).choose k : ℕ) : R) := by
  rw [coeff_fjToSerreTateAlgHom, MvPolynomial.hasseDeriv_monomial, eval_one_monomial, mul_comm]

/-- **Exact binomial transform formula on `fjPolyOfSupport`**
(`\label{thm:fjb-binomial-taylor}`). -/
theorem coeff_fjToSerreTateAlgHom_fjPolyOfSupport (σ R : Type*) [CommRing R]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R (fjPolyOfSupport S c)) =
      serreTateTaylorOfFJ S c ν := by
  rw [fjPolyOfSupport_def, map_sum, map_sum, serreTateTaylorOfFJ_def]
  exact Finset.sum_congr rfl fun β _ ↦ coeff_fjToSerreTateAlgHom_monomial σ R β ν (c β)

/-- **Exact binomial transform formula on `∑ β ∈ S, c β • q^β`**
(`\label{thm:fjb-binomial-taylor}`). -/
theorem coeff_fjToSerreTateAlgHom_sum_smul (σ R : Type*) [CommRing R]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν
        (fjToSerreTateAlgHom σ R (∑ β ∈ S, c β • MvPolynomial.monomial β (1 : R))) =
      serreTateTaylorOfFJ S c ν := by
  rw [← fjPolyOfSupport_eq_sum_smul, coeff_fjToSerreTateAlgHom_fjPolyOfSupport]

/-- **Exact binomial transform formula for any `P : MvPolynomial σ R`**
(`\label{thm:fjb-binomial-taylor}`). -/
theorem coeff_fjToSerreTateAlgHom_eq_serreTateTaylorOfFJ (σ R : Type*) [CommRing R]
    (P : MvPolynomial σ R) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R P) =
      serreTateTaylorOfFJ P.support P.coeff ν := by
  conv_lhs => rw [← fjPolyOfSupport_support_coeff P]
  exact coeff_fjToSerreTateAlgHom_fjPolyOfSupport σ R P.support P.coeff ν

/-- Vanishing of Serre–Tate Taylor coefficients above `P.totalDegree`
(`\label{thm:fjb-binomial-taylor}`). -/
theorem coeff_fjToSerreTateAlgHom_eq_zero_of_totalDegree_lt {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} {ν : σ →₀ ℕ} (h : P.totalDegree < ν.degree) :
    MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R P) = 0 := by
  rw [coeff_fjToSerreTateAlgHom, MvPolynomial.hasseDeriv_eq_zero_of_totalDegree_lt h, map_zero]

/-- **Univariate alternating binomial recovery operator**
`∑ ν ∈ Finset.Icc β N, (-1)^(ν - β) * (ν.choose β) * b ν`
(`\label{def:fjb-binomial-transform}`). -/
def recoverFJCoeffFromSerreTate {R : Type*} [CommRing R] (N : ℕ) (b : ℕ → R) (β : ℕ) : R :=
  ∑ ν ∈ Finset.Icc β N, (-1 : R) ^ (ν - β) * (ν.choose β : R) * b ν

/-- Definitional unfolding of `recoverFJCoeffFromSerreTate`
(`\label{def:fjb-binomial-transform}`). -/
theorem recoverFJCoeffFromSerreTate_def {R : Type*} [CommRing R] (N : ℕ) (b : ℕ → R) (β : ℕ) :
    recoverFJCoeffFromSerreTate N b β =
      ∑ ν ∈ Finset.Icc β N, (-1 : R) ^ (ν - β) * (ν.choose β : R) * b ν := rfl

/-- At `β = N`, `recoverFJCoeffFromSerreTate N b N = b N` (`\label{def:fjb-binomial-transform}`). -/
@[scoped simp]
theorem recoverFJCoeffFromSerreTate_self {R : Type*} [CommRing R] (N : ℕ) (b : ℕ → R) :
    recoverFJCoeffFromSerreTate N b N = b N := by
  rw [recoverFJCoeffFromSerreTate_def, Finset.Icc_self, Finset.sum_singleton, tsub_self, pow_zero,
    Nat.choose_self, Nat.cast_one, one_mul, one_mul]

/-- Alternating binomial sum over `Finset.range (k + 1)` equals `if k = 0 then 1 else 0`. -/
private lemma alternating_sum_range_choose_eq {R : Type*} [CommRing R] (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R)) =
      if k = 0 then 1 else 0 := by
  have hbin := add_pow (-1 : R) (1 : R) k
  rw [neg_add_cancel] at hbin
  have hsum : (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (1 : R) ^ (k - j) * (k.choose j : R)) =
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one]
  rw [← hsum, ← hbin]
  cases k with
  | zero => simp
  | succ _ => simp

/-- **Alternating binomial orthogonality**: for `β ≤ N` and `m ≤ N`,
`∑ ν ∈ Icc β N, (-1)^(ν - β) * (ν.choose β) * (m.choose ν) = if m = β then 1 else 0`
(`\label{thm:fjb-mobius-recovery}`). -/
theorem alternating_sum_choose_mul_choose {R : Type*} [CommRing R]
    {N β m : ℕ} (hβ : β ≤ N) (hm : m ≤ N) :
    (∑ ν ∈ Finset.Icc β N, (-1 : R) ^ (ν - β) * (ν.choose β : R) * (m.choose ν : R)) =
      if m = β then 1 else 0 := by
  by_cases hlt : m < β
  · have hne : m ≠ β := by omega
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hlt (Finset.mem_Icc.mp hν).1), Nat.cast_zero,
      mul_zero]
  · have hsub : (∑ ν ∈ Finset.Icc β N,
        (-1 : R) ^ (ν - β) * (ν.choose β : R) * (m.choose ν : R)) =
        ∑ ν ∈ Finset.Icc β m, (-1 : R) ^ (ν - β) * (ν.choose β : R) * (m.choose ν : R) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun ν hν hnot ↦ ?_).symm
      have hβν : β ≤ ν := (Finset.mem_Icc.mp hν).1
      rw [Finset.mem_Icc, not_and] at hnot
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (hnot hβν)), Nat.cast_zero, mul_zero]
    rw [hsub]
    have hbij : (∑ ν ∈ Finset.Icc β m,
        (-1 : R) ^ (ν - β) * (ν.choose β : R) * (m.choose ν : R)) =
        ∑ j ∈ Finset.range (m - β + 1),
          (m.choose β : R) * ((-1 : R) ^ j * ((m - β).choose j : R)) := by
      refine Finset.sum_bij (fun ν _ ↦ ν - β) ?_ ?_ ?_ ?_
      · intro ν hν
        have h1 := (Finset.mem_Icc.mp hν).1
        have h2 := (Finset.mem_Icc.mp hν).2
        exact Finset.mem_range.mpr (by omega)
      · intro ν₁ hν₁ ν₂ hν₂ heq
        have h1 := (Finset.mem_Icc.mp hν₁).1
        have h2 := (Finset.mem_Icc.mp hν₂).1
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨β + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro ν hν
        have hcm := Nat.choose_mul (n := m) (Finset.mem_Icc.mp hν).1
        have hcast : (ν.choose β : R) * (m.choose ν : R) =
            (m.choose β : R) * ((m - β).choose (ν - β) : R) := by
          rw [mul_comm (ν.choose β : R), ← Nat.cast_mul, hcm, Nat.cast_mul]
        rw [mul_assoc, hcast]
        ring
    rw [hbij, ← Finset.mul_sum, alternating_sum_range_choose_eq]
    by_cases heq : m = β
    · subst heq
      simp
    · have hsub_ne : m - β ≠ 0 := by omega
      rw [ite_eq_right hsub_ne, ite_eq_right heq, mul_zero]

/-- **Explicit left-inverse Möbius binomial recovery**: if `b(ν) = ∑ m ≤ N, c(m) * (m.choose ν)`,
then `recoverFJCoeffFromSerreTate N b β = c β` for every `β ≤ N`
(`\label{thm:fjb-mobius-recovery}`). -/
theorem recoverFJCoeffFromSerreTate_binomial_sum {R : Type*} [CommRing R]
    (N : ℕ) (c : ℕ → R) {β : ℕ} (hβ : β ≤ N) :
    recoverFJCoeffFromSerreTate N
        (fun ν ↦ ∑ m ∈ Finset.range (N + 1), c m * (m.choose ν : R)) β = c β := by
  rw [recoverFJCoeffFromSerreTate_def]
  have hexp : (∑ ν ∈ Finset.Icc β N,
      (-1 : R) ^ (ν - β) * (ν.choose β : R) *
        ∑ m ∈ Finset.range (N + 1), c m * (m.choose ν : R)) =
      ∑ m ∈ Finset.range (N + 1), c m *
        ∑ ν ∈ Finset.Icc β N, (-1 : R) ^ (ν - β) * (ν.choose β : R) * (m.choose ν : R) := by
    trans ∑ ν ∈ Finset.Icc β N, ∑ m ∈ Finset.range (N + 1),
      c m * ((-1 : R) ^ (ν - β) * (ν.choose β : R) * (m.choose ν : R))
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexp, Finset.sum_eq_single β]
  · rw [alternating_sum_choose_mul_choose hβ hβ, ite_eq_left rfl, mul_one]
  · intro m hm hne
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [alternating_sum_choose_mul_choose hβ hmN, ite_eq_right hne, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- **Explicit right-inverse binomial reconstruction**: for any `b : ℕ → R` and `ν ≤ N`,
`∑ β ≤ N, recoverFJCoeffFromSerreTate N b β * (β.choose ν) = b ν`
(`\label{thm:fjb-mobius-recovery}`). -/
theorem binomial_sum_recoverFJCoeffFromSerreTate {R : Type*} [CommRing R]
    (N : ℕ) (b : ℕ → R) {ν : ℕ} (hν : ν ≤ N) :
    (∑ β ∈ Finset.range (N + 1), recoverFJCoeffFromSerreTate N b β * (β.choose ν : R)) = b ν := by
  have hsub : (∑ β ∈ Finset.range (N + 1), recoverFJCoeffFromSerreTate N b β * (β.choose ν : R)) =
      ∑ β ∈ Finset.Icc ν N, recoverFJCoeffFromSerreTate N b β * (β.choose ν : R) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · exact fun β hβ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hβ).2)
    · intro β hβ hnot
      have hβN : β ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
      rw [Finset.mem_Icc, not_and] at hnot
      have hlt : β < ν := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  rw [hsub]
  have hswap : (∑ β ∈ Finset.Icc ν N, recoverFJCoeffFromSerreTate N b β * (β.choose ν : R)) =
      ∑ μ ∈ Finset.Icc ν N, b μ * (-1 : R) ^ (μ - ν) *
        ∑ β ∈ Finset.Icc ν N, (-1 : R) ^ (β - ν) * (β.choose ν : R) * (μ.choose β : R) := by
    trans ∑ β ∈ Finset.Icc ν N, ∑ μ ∈ Finset.Icc ν N,
      ((-1 : R) ^ (μ - β) * (μ.choose β : R) * b μ) * (β.choose ν : R)
    · refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [recoverFJCoeffFromSerreTate_def, Finset.sum_mul]
      have hνβ : ν ≤ β := (Finset.mem_Icc.mp hβ).1
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left hνβ)]
      intro μ hμ hnot
      rw [Finset.mem_Icc, not_and] at hnot
      have hμN : μ ≤ N := (Finset.mem_Icc.mp hμ).2
      have hlt : μ < β := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      by_cases hβμ : β ≤ μ
      · have hνβ : ν ≤ β := (Finset.mem_Icc.mp hβ).1
        have hsign : (-1 : R) ^ (μ - ν) * (-1 : R) ^ (β - ν) = (-1 : R) ^ (μ - β) := by
          have hexp : (μ - ν) + (β - ν) = (μ - β) + 2 * (β - ν) := by omega
          rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        calc
          ((-1 : R) ^ (μ - β) * (μ.choose β : R) * b μ) * (β.choose ν : R)
            = b μ * ((-1 : R) ^ (μ - ν) * (-1 : R) ^ (β - ν)) *
                (β.choose ν : R) * (μ.choose β : R) := by
              rw [hsign]
              ring
          _ = b μ * (-1 : R) ^ (μ - ν) *
                ((-1 : R) ^ (β - ν) * (β.choose ν : R) * (μ.choose β : R)) := by ring
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hβμ), Nat.cast_zero]
        ring
  rw [hswap, Finset.sum_eq_single ν]
  · rw [alternating_sum_choose_mul_choose hν hν, ite_eq_left rfl, tsub_self, pow_zero, mul_one,
      mul_one]
  · intro μ hμ hne
    rw [alternating_sum_choose_mul_choose hν (Finset.mem_Icc.mp hμ).2, ite_eq_right hne, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hν⟩))

/-- Univariate Serre–Tate Taylor coefficient over `[Unique σ]` when `P.degreeOf default ≤ N`. -/
private lemma coeff_single_fjToSerreTateAlgHom_unique {σ R : Type*} [Unique σ] [CommRing R]
    {N : ℕ} {P : MvPolynomial σ R} (hdeg : P.degreeOf default ≤ N) (ν : ℕ) :
    MvPowerSeries.coeff (Finsupp.single default ν) (fjToSerreTateAlgHom σ R P) =
      ∑ m ∈ Finset.range (N + 1), P.coeff (Finsupp.single default m) * (m.choose ν : R) := by
  classical
  rw [coeff_fjToSerreTateAlgHom_eq_serreTateTaylorOfFJ, serreTateTaylorOfFJ_def]
  have hsupp : P.support ⊆ (Finset.range (N + 1)).image (Finsupp.single default) := by
    intro β hβ
    rw [Finset.mem_image]
    refine ⟨β default,
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf default hβ).trans
        hdeg)), ?_⟩
    exact Finsupp.ext fun i ↦ by rw [Unique.eq_default i, Finsupp.single_eq_same]
  rw [Finset.sum_subset hsupp]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finsupp.prod_single_index (by simp), Finsupp.single_eq_same]
    · intro m₁ _ m₂ _ heq
      simpa using DFunLike.congr_fun heq default
  · intro β _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

/-- **Univariate Fourier–Jacobi recovery on `Fin 1`** (`\label{thm:fjb-mobius-recovery}`). -/
theorem recoverFJCoeffFromSerreTate_fin_one {R : Type*} [CommRing R]
    {N : ℕ} (P : MvPolynomial (Fin 1) R) (hdeg : P.degreeOf 0 ≤ N) {β : ℕ} (hβ : β ≤ N) :
    recoverFJCoeffFromSerreTate N
        (fun ν ↦ MvPowerSeries.coeff (Finsupp.single 0 ν)
          (fjToSerreTateAlgHom (Fin 1) R P)) β =
      P.coeff (Finsupp.single 0 β) := by
  have hfun : (fun ν ↦ MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) ν)
      (fjToSerreTateAlgHom (Fin 1) R P)) =
      fun ν ↦ ∑ m ∈ Finset.range (N + 1),
        P.coeff (Finsupp.single 0 m) * (m.choose ν : R) :=
    funext fun ν ↦ coeff_single_fjToSerreTateAlgHom_unique (σ := Fin 1) hdeg ν
  rw [hfun, recoverFJCoeffFromSerreTate_binomial_sum N _ hβ]

/-- **Univariate Fourier–Jacobi recovery on `Unit`** (`\label{thm:fjb-mobius-recovery}`). -/
theorem recoverFJCoeffFromSerreTate_unit {R : Type*} [CommRing R]
    {N : ℕ} (P : MvPolynomial Unit R) (hdeg : P.degreeOf () ≤ N) {β : ℕ} (hβ : β ≤ N) :
    recoverFJCoeffFromSerreTate N
        (fun ν ↦ MvPowerSeries.coeff (Finsupp.single () ν)
          (fjToSerreTateAlgHom Unit R P)) β =
      P.coeff (Finsupp.single () β) := by
  have hfun : (fun ν ↦ MvPowerSeries.coeff (Finsupp.single () ν)
      (fjToSerreTateAlgHom Unit R P)) =
      fun ν ↦ ∑ m ∈ Finset.range (N + 1),
        P.coeff (Finsupp.single () m) * (m.choose ν : R) :=
    funext fun ν ↦ coeff_single_fjToSerreTateAlgHom_unique (σ := Unit) hdeg ν
  rw [hfun, recoverFJCoeffFromSerreTate_binomial_sum N _ hβ]

end BinomialTransformAndRecovery

/-! ### 3. Base Change, Divisibility, Two-Step `(σ₁ ⊕ σ₂)` Theta Blocks, and Frobenius -/

section BaseChangeAndDivisibility

/-- **Base-change commutation** along any ring homomorphism `φ : R →+* S`
(`\label{thm:fjb-base-change-divisibility}`). -/
theorem map_fjToSerreTateAlgHom (σ : Type*) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : MvPolynomial σ R) :
    MvPowerSeries.map φ (fjToSerreTateAlgHom σ R P) =
      fjToSerreTateAlgHom σ S (MvPolynomial.map φ P) := by
  classical
  have hhom : (MvPowerSeries.map φ).comp (fjToSerreTateAlgHom σ R).toRingHom =
      (fjToSerreTateAlgHom σ S).toRingHom.comp (MvPolynomial.map φ) := by
    refine MvPolynomial.ringHom_ext' ?_ ?_
    · ext r d
      simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    · intro i
      simp [fjToSerreTateAlgHom_X]
  exact DFunLike.congr_fun hhom P

/-- Base-change invariance of `serreTateCharSeries` along `φ : R →+* S`
(`\label{thm:fjb-base-change-divisibility}`). -/
theorem map_serreTateCharSeries (σ : Type*) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (β : σ →₀ ℕ) :
    MvPowerSeries.map φ (serreTateCharSeries σ R β) = serreTateCharSeries σ S β := by
  rw [serreTateCharSeries_def, map_fjToSerreTateAlgHom, MvPolynomial.map_monomial, map_one,
    serreTateCharSeries_def]

/-- **Ideal-membership equivalence (Katz–Hida–Lan Serre–Tate congruence principle)**: all
Serre–Tate Taylor coefficients of `fjToSerreTateAlgHom σ R P` lie in `I` iff all Fourier–Jacobi
coefficients of `P` lie in `I` (`\label{thm:fjb-base-change-divisibility}`). -/
theorem forall_coeff_fjToSerreTateAlgHom_mem_ideal_iff {σ R : Type*} [CommRing R]
    (I : Ideal R) (P : MvPolynomial σ R) :
    (∀ ν : σ →₀ ℕ, MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R P) ∈ I) ↔
      ∀ β : σ →₀ ℕ, P.coeff β ∈ I := by
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hps : (∀ ν : σ →₀ ℕ, MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R P) ∈ I) ↔
      MvPowerSeries.map π (fjToSerreTateAlgHom σ R P) = 0 := by
    rw [MvPowerSeries.ext_iff]
    exact forall_congr' fun ν ↦ by
      rw [MvPowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hpoly : (∀ β : σ →₀ ℕ, P.coeff β ∈ I) ↔ MvPolynomial.map π P = 0 := by
    rw [MvPolynomial.ext_iff]
    exact forall_congr' fun β ↦ by
      simp [π, MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  rw [hps, hpoly, map_fjToSerreTateAlgHom, fjToSerreTateAlgHom_eq_zero_iff]

/-- **Hasse-invariant / scalar divisibility equivalence**
(`\label{thm:fjb-base-change-divisibility}`). -/
theorem forall_dvd_coeff_fjToSerreTateAlgHom_iff {σ R : Type*} [CommRing R]
    (h : R) (P : MvPolynomial σ R) :
    (∀ ν : σ →₀ ℕ, h ∣ MvPowerSeries.coeff ν (fjToSerreTateAlgHom σ R P)) ↔
      ∀ β : σ →₀ ℕ, h ∣ P.coeff β := by
  simpa only [Ideal.mem_span_singleton] using
    forall_coeff_fjToSerreTateAlgHom_mem_ideal_iff (Ideal.span ({h} : Set R)) P

end BaseChangeAndDivisibility

section TwoStepThetaCompatibility

/-- **Two-step cusp–abelian Fourier–Jacobi theta block** on `σ₁ ⊕ σ₂`
(`\label{def:fjb-theta-expansion}`). -/
noncomputable def fjThetaBlock {σ₁ σ₂ R : Type*} [CommRing R]
    (β : σ₁ →₀ ℕ) (Θ : MvPolynomial σ₂ R) : MvPolynomial (σ₁ ⊕ σ₂) R :=
  MvPolynomial.rename Sum.inl (MvPolynomial.monomial β 1) * MvPolynomial.rename Sum.inr Θ

/-- Definitional unfolding of `fjThetaBlock` (`\label{def:fjb-theta-expansion}`). -/
theorem fjThetaBlock_def {σ₁ σ₂ R : Type*} [CommRing R] (β : σ₁ →₀ ℕ) (Θ : MvPolynomial σ₂ R) :
    fjThetaBlock β Θ =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial β 1) * MvPolynomial.rename Sum.inr Θ :=
  rfl

/-- At `Θ = 0`, `fjThetaBlock β 0 = 0` (`\label{def:fjb-theta-expansion}`). -/
@[scoped simp] theorem fjThetaBlock_zero_right {σ₁ σ₂ R : Type*} [CommRing R] (β : σ₁ →₀ ℕ) :
    fjThetaBlock β (0 : MvPolynomial σ₂ R) = 0 := by
  rw [fjThetaBlock_def, map_zero, mul_zero]

/-- Finite Fourier–Jacobi theta expansion `∑ β ∈ S, fjThetaBlock β (Θ β)` on `σ₁ ⊕ σ₂`
(`\label{def:fjb-theta-expansion}`). -/
noncomputable def fjThetaExpansion {σ₁ σ₂ R : Type*} [CommRing R]
    (S : Finset (σ₁ →₀ ℕ)) (Θ : (σ₁ →₀ ℕ) → MvPolynomial σ₂ R) : MvPolynomial (σ₁ ⊕ σ₂) R :=
  ∑ β ∈ S, fjThetaBlock β (Θ β)

/-- Definitional unfolding of `fjThetaExpansion` (`\label{def:fjb-theta-expansion}`). -/
theorem fjThetaExpansion_def {σ₁ σ₂ R : Type*} [CommRing R]
    (S : Finset (σ₁ →₀ ℕ)) (Θ : (σ₁ →₀ ℕ) → MvPolynomial σ₂ R) :
    fjThetaExpansion S Θ = ∑ β ∈ S, fjThetaBlock β (Θ β) := rfl

/-- Over `∅`, `fjThetaExpansion` vanishes (`\label{def:fjb-theta-expansion}`). -/
@[scoped simp] theorem fjThetaExpansion_empty {σ₁ σ₂ R : Type*} [CommRing R]
    (Θ : (σ₁ →₀ ℕ) → MvPolynomial σ₂ R) :
    fjThetaExpansion (∅ : Finset (σ₁ →₀ ℕ)) Θ = 0 := by
  rw [fjThetaExpansion_def, Finset.sum_empty]

/-- Direct-sum Serre–Tate multi-index `ν₁ ⊕ ν₂` on `σ₁ ⊕ σ₂` (`\label{def:fjb-theta-expansion}`). -/
noncomputable def splitMultiIndex {σ₁ σ₂ : Type*}
    (ν₁ : σ₁ →₀ ℕ) (ν₂ : σ₂ →₀ ℕ) : (σ₁ ⊕ σ₂) →₀ ℕ :=
  ν₁.embDomain (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) +
    ν₂.embDomain (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂)

/-- Definitional unfolding of `splitMultiIndex` (`\label{def:fjb-theta-expansion}`). -/
theorem splitMultiIndex_def {σ₁ σ₂ : Type*} (ν₁ : σ₁ →₀ ℕ) (ν₂ : σ₂ →₀ ℕ) :
    splitMultiIndex ν₁ ν₂ =
      ν₁.embDomain (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) +
        ν₂.embDomain (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂) := rfl

/-- Evaluating `splitMultiIndex ν₁ ν₂` at `Sum.inl i` returns `ν₁ i`
(`\label{def:fjb-theta-expansion}`). -/
theorem splitMultiIndex_inl {σ₁ σ₂ : Type*} (ν₁ : σ₁ →₀ ℕ) (ν₂ : σ₂ →₀ ℕ) (i : σ₁) :
    splitMultiIndex ν₁ ν₂ (Sum.inl i) = ν₁ i := by
  let einl : σ₁ ↪ σ₁ ⊕ σ₂ := Function.Embedding.inl
  let einr : σ₂ ↪ σ₁ ⊕ σ₂ := Function.Embedding.inr
  rw [splitMultiIndex_def, Finsupp.add_apply]
  have h1 : ν₁.embDomain einl (einl i) = ν₁ i := Finsupp.embDomain_apply_self einl ν₁ i
  have h2 : ν₂.embDomain einr (Sum.inl i) = 0 := by
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨_, hj⟩
    exact Sum.inr_ne_inl hj
  exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)

/-- Evaluating `splitMultiIndex ν₁ ν₂` at `Sum.inr j` returns `ν₂ j`
(`\label{def:fjb-theta-expansion}`). -/
theorem splitMultiIndex_inr {σ₁ σ₂ : Type*} (ν₁ : σ₁ →₀ ℕ) (ν₂ : σ₂ →₀ ℕ) (j : σ₂) :
    splitMultiIndex ν₁ ν₂ (Sum.inr j) = ν₂ j := by
  let einl : σ₁ ↪ σ₁ ⊕ σ₂ := Function.Embedding.inl
  let einr : σ₂ ↪ σ₁ ⊕ σ₂ := Function.Embedding.inr
  rw [splitMultiIndex_def, Finsupp.add_apply]
  have h1 : ν₁.embDomain einl (Sum.inr j) = 0 := by
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨_, hi⟩
    exact Sum.inl_ne_inr hi
  have h2 : ν₂.embDomain einr (einr j) = ν₂ j := Finsupp.embDomain_apply_self einr ν₂ j
  exact (congrArg₂ (· + ·) h1 h2).trans (zero_add _)

/-- **Variable-renaming naturality of `fjToSerreTateAlgHom`**
(`\label{thm:fjb-two-step-compatibility}`). -/
theorem fjToSerreTateAlgHom_rename {σ τ R : Type*} [CommRing R]
    (f : σ → τ) [Filter.TendstoCofinite f] (P : MvPolynomial σ R) :
    fjToSerreTateAlgHom τ R (MvPolynomial.rename f P) =
      MvPowerSeries.rename f (fjToSerreTateAlgHom σ R P) := by
  have hhom : (fjToSerreTateAlgHom τ R).comp (MvPolynomial.rename f) =
      (MvPowerSeries.rename f).comp (fjToSerreTateAlgHom σ R) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, fjToSerreTateAlgHom_X,
      fjToSerreTateAlgHom_X, map_add, map_one, MvPowerSeries.rename_X]
  exact DFunLike.congr_fun hhom P

/-- Compatibility of `fjToSerreTateAlgHom` with `Sum.inl`
(`\label{thm:fjb-two-step-compatibility}`). -/
theorem fjToSerreTateAlgHom_rename_inl (σ₁ σ₂ R : Type*) [CommRing R] (P₁ : MvPolynomial σ₁ R) :
    fjToSerreTateAlgHom (σ₁ ⊕ σ₂) R (MvPolynomial.rename Sum.inl P₁) =
      MvPowerSeries.rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂)
        (fjToSerreTateAlgHom σ₁ R P₁) :=
  fjToSerreTateAlgHom_rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) P₁

/-- Compatibility of `fjToSerreTateAlgHom` with `Sum.inr`
(`\label{thm:fjb-two-step-compatibility}`). -/
theorem fjToSerreTateAlgHom_rename_inr (σ₁ σ₂ R : Type*) [CommRing R] (P₂ : MvPolynomial σ₂ R) :
    fjToSerreTateAlgHom (σ₁ ⊕ σ₂) R (MvPolynomial.rename Sum.inr P₂) =
      MvPowerSeries.rename (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂)
        (fjToSerreTateAlgHom σ₂ R P₂) :=
  fjToSerreTateAlgHom_rename (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂) P₂

/-- Multiplicative factorization of `fjToSerreTateAlgHom` on `fjThetaBlock β Θ`
(`\label{thm:fjb-two-step-compatibility}`). -/
theorem fjToSerreTateAlgHom_fjThetaBlock (σ₁ σ₂ R : Type*) [CommRing R]
    (β : σ₁ →₀ ℕ) (Θ : MvPolynomial σ₂ R) :
    fjToSerreTateAlgHom (σ₁ ⊕ σ₂) R (fjThetaBlock β Θ) =
      MvPowerSeries.rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) (serreTateCharSeries σ₁ R β) *
        MvPowerSeries.rename (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂)
          (fjToSerreTateAlgHom σ₂ R Θ) := by
  rw [fjThetaBlock_def, map_mul, fjToSerreTateAlgHom_rename_inl, fjToSerreTateAlgHom_rename_inr,
    serreTateCharSeries_def]

/-- Cauchy-product decoupling at `splitMultiIndex ν₁ ν₂` on `σ₁ ⊕ σ₂`
(`\label{thm:fjb-two-step-compatibility}`). -/
theorem coeff_splitMultiIndex_rename_mul {σ₁ σ₂ R : Type*} [CommRing R]
    (F₁ : MvPowerSeries σ₁ R) (F₂ : MvPowerSeries σ₂ R) (ν₁ : σ₁ →₀ ℕ) (ν₂ : σ₂ →₀ ℕ) :
    MvPowerSeries.coeff (splitMultiIndex ν₁ ν₂)
        (MvPowerSeries.rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) F₁ *
          MvPowerSeries.rename (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂) F₂) =
      MvPowerSeries.coeff ν₁ F₁ * MvPowerSeries.coeff ν₂ F₂ := by
  classical
  let einl : σ₁ ↪ σ₁ ⊕ σ₂ := Function.Embedding.inl
  let einr : σ₂ ↪ σ₁ ⊕ σ₂ := Function.Embedding.inr
  rw [MvPowerSeries.coeff_mul]
  let x₀ : ((σ₁ ⊕ σ₂) →₀ ℕ) × ((σ₁ ⊕ σ₂) →₀ ℕ) := (ν₁.embDomain einl, ν₂.embDomain einr)
  have hx₀ : x₀ ∈ Finset.antidiagonal (splitMultiIndex ν₁ ν₂) := by
    rw [Finset.mem_antidiagonal, splitMultiIndex_def]
  rw [Finset.sum_eq_single x₀]
  · rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 ∈ Set.range (Finsupp.mapDomain einl)
    · by_cases h2 : p.2 ∈ Set.range (Finsupp.mapDomain einr)
      · obtain ⟨u₁, hu₁⟩ := h1
        obtain ⟨u₂, hu₂⟩ := h2
        rw [← Finsupp.embDomain_eq_mapDomain] at hu₁ hu₂
        have heq : u₁ = ν₁ ∧ u₂ = ν₂ := by
          refine ⟨Finsupp.ext fun i ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
          · have hc := DFunLike.congr_fun hp (Sum.inl i)
            rw [Finsupp.add_apply, ← hu₁, ← hu₂, splitMultiIndex_inl] at hc
            have hl := Finsupp.embDomain_apply_self einl u₁ i
            have hr : u₂.embDomain einr (Sum.inl i) = 0 := by
              apply Finsupp.embDomain_of_notMem_range
              rintro ⟨_, hj⟩
              exact Sum.inr_ne_inl hj
            have hc' : u₁ i + 0 = ν₁ i := (congrArg₂ (· + ·) hl hr).symm.trans hc
            omega
          · have hc := DFunLike.congr_fun hp (Sum.inr j)
            rw [Finsupp.add_apply, ← hu₁, ← hu₂, splitMultiIndex_inr] at hc
            have hl : u₁.embDomain einl (Sum.inr j) = 0 := by
              apply Finsupp.embDomain_of_notMem_range
              rintro ⟨_, hi⟩
              exact Sum.inl_ne_inr hi
            have hr := Finsupp.embDomain_apply_self einr u₂ j
            have hc' : 0 + u₂ j = ν₂ j := (congrArg₂ (· + ·) hl hr).symm.trans hc
            omega
        rcases heq with ⟨rfl, rfl⟩
        exact False.elim (hne (Prod.ext hu₁.symm hu₂.symm))
      · rw [MvPowerSeries.coeff_rename_eq_zero einr F₂ h2, mul_zero]
    · rw [MvPowerSeries.coeff_rename_eq_zero einl F₁ h1, zero_mul]
  · intro hnot
    exact False.elim (hnot hx₀)

/-- **Factored Serre–Tate Taylor coefficient of a single theta block**
(`\label{thm:fjb-two-step-compatibility}`). -/
theorem coeff_splitMultiIndex_fjThetaBlock (σ₁ σ₂ R : Type*) [CommRing R]
    (β ν₁ : σ₁ →₀ ℕ) (ν₂ : σ₂ →₀ ℕ) (Θ : MvPolynomial σ₂ R) :
    MvPowerSeries.coeff (splitMultiIndex ν₁ ν₂)
        (fjToSerreTateAlgHom (σ₁ ⊕ σ₂) R (fjThetaBlock β Θ)) =
      ((ν₁.prod fun i k ↦ (β i).choose k : ℕ) : R) *
        MvPowerSeries.coeff ν₂ (fjToSerreTateAlgHom σ₂ R Θ) := by
  rw [fjToSerreTateAlgHom_fjThetaBlock, coeff_splitMultiIndex_rename_mul,
    coeff_serreTateCharSeries]

/-- **Factored Serre–Tate Taylor coefficient of a finite Fourier–Jacobi theta expansion**
(`\label{thm:fjb-two-step-compatibility}`). -/
theorem coeff_splitMultiIndex_fjThetaExpansion (σ₁ σ₂ R : Type*) [CommRing R]
    (S : Finset (σ₁ →₀ ℕ)) (Θ : (σ₁ →₀ ℕ) → MvPolynomial σ₂ R)
    (ν₁ : σ₁ →₀ ℕ) (ν₂ : σ₂ →₀ ℕ) :
    MvPowerSeries.coeff (splitMultiIndex ν₁ ν₂)
        (fjToSerreTateAlgHom (σ₁ ⊕ σ₂) R (fjThetaExpansion S Θ)) =
      ∑ β ∈ S, ((ν₁.prod fun i k ↦ (β i).choose k : ℕ) : R) *
        MvPowerSeries.coeff ν₂ (fjToSerreTateAlgHom σ₂ R (Θ β)) := by
  rw [fjThetaExpansion_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun β _ ↦ coeff_splitMultiIndex_fjThetaBlock σ₁ σ₂ R β ν₁ ν₂ (Θ β)

/-- Killing complement coordinates along `e₁` on an `e₂`-renamed series with disjoint ranges. -/
private lemma killCompl_rename_of_disjoint {α β γ R : Type*} [CommRing R]
    (e₁ : α ↪ γ) (e₂ : β ↪ γ) (hdisj : ∀ a b, e₁ a ≠ e₂ b) (F : MvPowerSeries β R) :
    MvPowerSeries.killCompl e₁ (MvPowerSeries.rename e₂ F) =
      MvPowerSeries.C (MvPowerSeries.constantCoeff F) := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_killCompl (e := e₁)]
  by_cases hd : d = 0
  · subst hd
    rw [Finsupp.embDomain_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_rename, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_C]
  · obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hd
    have hnot : d.embDomain e₁ ∉ Set.range (Finsupp.mapDomain e₂) := by
      rintro ⟨u, hu⟩
      rw [← Finsupp.embDomain_eq_mapDomain] at hu
      have hc := DFunLike.congr_fun hu (e₁ a)
      have hr := Finsupp.embDomain_apply_self e₁ d a
      have hl : u.embDomain e₂ (e₁ a) = 0 := by
        apply Finsupp.embDomain_of_notMem_range
        rintro ⟨b, hb⟩
        exact hdisj a b hb.symm
      exact Finsupp.mem_support_iff.mp ha (hr.symm.trans (hc.symm.trans hl))
    rw [MvPowerSeries.coeff_rename_eq_zero e₂ F hnot, MvPowerSeries.coeff_C, ite_eq_right hd]

/-- **Cusp-slice restriction (`T_{σ₂} = 0`)** (`\label{thm:fjb-two-step-compatibility}`). -/
theorem killCompl_inl_fjThetaExpansion (σ₁ σ₂ R : Type*) [CommRing R]
    (S : Finset (σ₁ →₀ ℕ)) (Θ : (σ₁ →₀ ℕ) → MvPolynomial σ₂ R) :
    MvPowerSeries.killCompl (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂)
        (fjToSerreTateAlgHom (σ₁ ⊕ σ₂) R (fjThetaExpansion S Θ)) =
      fjToSerreTateAlgHom σ₁ R
        (∑ β ∈ S, MvPolynomial.monomial β
          (MvPolynomial.eval (fun _ : σ₂ ↦ (1 : R)) (Θ β))) := by
  rw [fjThetaExpansion_def, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [fjToSerreTateAlgHom_fjThetaBlock, map_mul, MvPowerSeries.killCompl_rename_app,
    killCompl_rename_of_disjoint _ _ (fun _ _ ↦ Sum.inl_ne_inr),
    constantCoeff_fjToSerreTateAlgHom, mul_comm, fjToSerreTateAlgHom_monomial]
  ext d
  simp

/-- **Abelian-fiber restriction (`T_{σ₁} = 0`)** (`\label{thm:fjb-two-step-compatibility}`). -/
theorem killCompl_inr_fjThetaExpansion (σ₁ σ₂ R : Type*) [CommRing R]
    (S : Finset (σ₁ →₀ ℕ)) (Θ : (σ₁ →₀ ℕ) → MvPolynomial σ₂ R) :
    MvPowerSeries.killCompl (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂)
        (fjToSerreTateAlgHom (σ₁ ⊕ σ₂) R (fjThetaExpansion S Θ)) =
      ∑ β ∈ S, fjToSerreTateAlgHom σ₂ R (Θ β) := by
  rw [fjThetaExpansion_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [fjToSerreTateAlgHom_fjThetaBlock, map_mul,
    killCompl_rename_of_disjoint _ _ (fun _ _ ↦ Sum.inr_ne_inl),
    constantCoeff_serreTateCharSeries, map_one, one_mul, MvPowerSeries.killCompl_rename_app]

end TwoStepThetaCompatibility

section FrobeniusCongruence

/-- Propagating `CharP R p` to `CharP (MvPowerSeries σ R) p`. -/
private lemma charP_mvPowerSeries (σ R : Type*) [CommRing R] (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries σ R) p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff R p x]
    refine ⟨fun h ↦ by simpa using congrArg MvPowerSeries.constantCoeff h, fun h ↦ ?_⟩
    rw [← map_natCast MvPowerSeries.C x, h, map_zero]

/-- **Characteristic-`p` Frobenius character congruence**:
`fjToSerreTateAlgHom σ R (X i ^ p) = 1 + (MvPowerSeries.X i) ^ p`
(`\label{prop:fjb-frobenius-congruence}`). -/
theorem fjToSerreTateAlgHom_X_pow_char (σ R : Type*) [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (i : σ) :
    fjToSerreTateAlgHom σ R (MvPolynomial.X i ^ p) = 1 + (MvPowerSeries.X i) ^ p := by
  have hchar : CharP (MvPowerSeries σ R) p := charP_mvPowerSeries σ R p
  rw [fjToSerreTateAlgHom_X_pow, @add_pow_char (MvPowerSeries σ R) _ 1 _ p _ hchar, one_pow]

/-- **Iterated `p^r`-power Frobenius character congruence**
(`\label{prop:fjb-frobenius-congruence}`). -/
theorem fjToSerreTateAlgHom_X_pow_char_pow (σ R : Type*) [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (i : σ) (r : ℕ) :
    fjToSerreTateAlgHom σ R (MvPolynomial.X i ^ (p ^ r)) =
      1 + (MvPowerSeries.X i) ^ (p ^ r) := by
  have hchar : CharP (MvPowerSeries σ R) p := charP_mvPowerSeries σ R p
  rw [fjToSerreTateAlgHom_X_pow, @add_pow_char_pow (MvPowerSeries σ R) _ 1 _ p r _ hchar, one_pow]

/-- **Base-`p` Lucas factorization of Serre–Tate powers**
(`\label{prop:fjb-frobenius-congruence}`). -/
theorem fjToSerreTateAlgHom_X_pow_div_mod_char (σ R : Type*) [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (i : σ) (n : ℕ) :
    fjToSerreTateAlgHom σ R (MvPolynomial.X i ^ n) =
      (1 + MvPowerSeries.X i) ^ (n % p) * (1 + (MvPowerSeries.X i) ^ p) ^ (n / p) := by
  have hchar : CharP (MvPowerSeries σ R) p := charP_mvPowerSeries σ R p
  rw [fjToSerreTateAlgHom_X_pow,
    @add_pow_eq_mul_pow_add_pow_div_char (MvPowerSeries σ R) _ 1 _ p n _ hchar, one_pow]

/-- **Frobenius scaling of multivariate character series**
(`\label{prop:fjb-frobenius-congruence}`). -/
theorem serreTateCharSeries_nsmul_char_pow (σ R : Type*) [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (r : ℕ) (β : σ →₀ ℕ) :
    serreTateCharSeries σ R ((p ^ r) • β) =
      β.prod fun i m ↦ (1 + (MvPowerSeries.X i) ^ (p ^ r)) ^ m := by
  have hp_pos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hchar : CharP (MvPowerSeries σ R) p := charP_mvPowerSeries σ R p
  rw [serreTateCharSeries_eq_finsuppProd]
  have hsupp : ((p ^ r) • β).support = β.support := by
    ext i
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul,
      mul_ne_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp_pos.ne', h⟩⟩
  rw [Finsupp.prod, Finsupp.prod, hsupp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, pow_mul,
    @add_pow_char_pow (MvPowerSeries σ R) _ 1 _ p r _ hchar, one_pow]

/-- **Composite-characteristic sharpness witness over `ZMod 4`**
(`\label{prop:fjb-frobenius-congruence}`). -/
theorem fjToSerreTateAlgHom_X_pow_four_zmod_four_ne :
    fjToSerreTateAlgHom (Fin 1) (ZMod 4) (MvPolynomial.X 0 ^ 4) ≠
      1 + (MvPowerSeries.X 0) ^ 4 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)) h
  have hlhs : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)
      (fjToSerreTateAlgHom (Fin 1) (ZMod 4) (MvPolynomial.X 0 ^ 4)) = (2 : ZMod 4) := by
    rw [MvPolynomial.X_pow_eq_monomial, coeff_fjToSerreTateAlgHom_monomial, one_mul,
      Finsupp.prod_single_index (by simp), Finsupp.single_eq_same]
    decide
  have hrhs : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)
      (1 + (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod 4)) ^ 4) = 0 := by
    rw [map_add, MvPowerSeries.coeff_one, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    have h0 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := fun hz ↦ by
      simpa using DFunLike.congr_fun hz 0
    have h4 : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single (0 : Fin 1) 4 := fun h4' ↦ by
      simpa using DFunLike.congr_fun h4' 0
    rw [ite_eq_right h0, ite_eq_right h4, add_zero]
  rw [hlhs, hrhs] at hc
  exact absurd hc (by decide)

end FrobeniusCongruence

/-! ### 4. Concrete Witnesses over `ℤ` and `ZMod 9` and Unbounded-Support Sharpness -/

section ConcreteWitnessesAndSharpness

/-- Concrete bivariate Fourier–Jacobi witness polynomial
`P₀(q₀, q₁) = 1 + 3 q₀ + 5 q₀² q₁ ∈ MvPolynomial (Fin 2) R` (`\label{ex:fjb-witness-table}`). -/
noncomputable def witnessFJPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  1 + 3 * MvPolynomial.X 0 + 5 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

/-- Definitional unfolding of `witnessFJPoly` (`\label{ex:fjb-witness-table}`). -/
theorem witnessFJPoly_def (R : Type*) [CommRing R] :
    witnessFJPoly R = 1 + 3 * MvPolynomial.X 0 + 5 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := rfl

/-- Explicit monomial-sum decomposition of `witnessFJPoly R` (`\label{ex:fjb-witness-table}`). -/
theorem witnessFJPoly_eq_monomial_sum (R : Type*) [CommRing R] : witnessFJPoly R =
      MvPolynomial.monomial 0 1 +
        MvPolynomial.monomial (Finsupp.single 0 1) 3 +
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 5 := by
  rw [witnessFJPoly_def]
  have h1 : (1 : MvPolynomial (Fin 2) R) = MvPolynomial.monomial 0 1 := by
    rw [MvPolynomial.monomial_zero', map_one]
  have h2 : (3 * MvPolynomial.X 0 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 1) 3 := by
    rw [MvPolynomial.X, ← map_ofNat MvPolynomial.C 3, MvPolynomial.C_mul_monomial, mul_one]
  have h3 : (5 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 5 := by
    rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, ← map_ofNat MvPolynomial.C 5,
      MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, h2, h3]

/-- At the cusp `q = 0`, `witnessFJPoly R` evaluates to `1` (`\label{ex:fjb-witness-table}`). -/
theorem eval_zero_witnessFJPoly (R : Type*) [CommRing R] :
    MvPolynomial.eval 0 (witnessFJPoly R) = 1 := by
  rw [witnessFJPoly_def]
  simp

/-- Closed-form bivariate formula for every Serre–Tate Taylor coefficient of `witnessFJPoly R`
(`\label{ex:fjb-witness-table}`). -/
theorem coeff_fjToSerreTateAlgHom_witnessFJPoly (R : Type*) [CommRing R] (ν : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff ν (fjToSerreTateAlgHom (Fin 2) R (witnessFJPoly R)) =
      (if ν = 0 then (1 : R) else 0) +
        3 * ((1 : ℕ).choose (ν 0) : R) * (if ν 1 = 0 then 1 else 0) +
        5 * ((2 : ℕ).choose (ν 0) : R) * ((1 : ℕ).choose (ν 1) : R) := by
  have hν : ν = Finsupp.single 0 (ν 0) + Finsupp.single 1 (ν 1) := by
    ext i
    fin_cases i
    · simp
    · simp
  have hprod_fin2 : ∀ β : Fin 2 →₀ ℕ,
      (ν.prod fun i k ↦ (β i).choose k) = (β 0).choose (ν 0) * (β 1).choose (ν 1) := fun β ↦ by
    rw [Finsupp.prod_fintype ν (fun i k ↦ (β i).choose k) (fun i ↦ Nat.choose_zero_right (β i)),
      Fin.prod_univ_two]
  rw [witnessFJPoly_eq_monomial_sum, map_add, map_add, map_add, map_add,
    coeff_fjToSerreTateAlgHom_monomial, coeff_fjToSerreTateAlgHom_monomial,
    coeff_fjToSerreTateAlgHom_monomial, hprod_fin2, hprod_fin2, hprod_fin2]
  have h00 : ((0 : Fin 2 →₀ ℕ) 0).choose (ν 0) * ((0 : Fin 2 →₀ ℕ) 1).choose (ν 1) =
      if ν = 0 then 1 else 0 := by
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hz : ν = 0
    · subst hz
      simp
    · rw [ite_eq_right hz]
      by_cases h0 : ν 0 = 0
      · have h1 : ν 1 ≠ 0 := fun h1 ↦ hz (by
          rw [hν, h0, h1, Finsupp.single_zero, Finsupp.single_zero, add_zero])
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h1), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h0), zero_mul]
  have h10 : ((Finsupp.single (0 : Fin 2) 1) 0).choose (ν 0) = (1 : ℕ).choose (ν 0) := by simp
  have h11 : ((Finsupp.single (0 : Fin 2) 1) 1).choose (ν 1) = if ν 1 = 0 then 1 else 0 := by
    have hs : (Finsupp.single (0 : Fin 2) 1) 1 = 0 := by simp
    rw [hs]
    by_cases hv1 : ν 1 = 0
    · rw [hv1, ite_eq_left rfl, Nat.choose_zero_right]
    · rw [ite_eq_right hv1, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hv1)]
  have h20 : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0).choose (ν 0) =
      (2 : ℕ).choose (ν 0) := by simp
  have h21 : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1).choose (ν 1) =
      (1 : ℕ).choose (ν 1) := by simp
  rw [h00, h10, h11, h20, h21]
  push_cast
  ring

/-- Helper evaluating `coeff_fjToSerreTateAlgHom_witnessFJPoly` at `single 0 a + single 1 b`. -/
private lemma coeff_witnessFJPoly_pair (R : Type*) [CommRing R] (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b)
        (fjToSerreTateAlgHom (Fin 2) R (witnessFJPoly R)) =
      (if a = 0 ∧ b = 0 then (1 : R) else 0) +
        3 * ((1 : ℕ).choose a : R) * (if b = 0 then 1 else 0) +
        5 * ((2 : ℕ).choose a : R) * ((1 : ℕ).choose b : R) := by
  rw [coeff_fjToSerreTateAlgHom_witnessFJPoly]
  have hv0 : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b : Fin 2 →₀ ℕ) 0 = a := by simp
  have hv1 : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b : Fin 2 →₀ ℕ) 1 = b := by simp
  have hz : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = 0) ↔ (a = 0 ∧ b = 0) := by
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    rw [hv0] at h0
    rw [hv1] at h1
    exact ⟨h0, h1⟩
  simp only [hv0, hv1, hz]

/-- **Complete Serre–Tate Taylor table of `witnessFJPoly ℤ` over `ℤ`**
(`\label{ex:fjb-witness-table}`). -/
theorem coeff_witnessFJPoly_int :
    MvPowerSeries.constantCoeff (fjToSerreTateAlgHom (Fin 2) ℤ (witnessFJPoly ℤ)) = 9 ∧
      MvPowerSeries.coeff (Finsupp.single 0 1)
        (fjToSerreTateAlgHom (Fin 2) ℤ (witnessFJPoly ℤ)) = 13 ∧
      MvPowerSeries.coeff (Finsupp.single 1 1)
        (fjToSerreTateAlgHom (Fin 2) ℤ (witnessFJPoly ℤ)) = 5 ∧
      MvPowerSeries.coeff (Finsupp.single 0 2)
        (fjToSerreTateAlgHom (Fin 2) ℤ (witnessFJPoly ℤ)) = 5 ∧
      MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
        (fjToSerreTateAlgHom (Fin 2) ℤ (witnessFJPoly ℤ)) = 10 ∧
      MvPowerSeries.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
        (fjToSerreTateAlgHom (Fin 2) ℤ (witnessFJPoly ℤ)) = 5 ∧
      ∀ ν : Fin 2 →₀ ℕ, (2 < ν 0 ∨ 1 < ν 1) →
        MvPowerSeries.coeff ν (fjToSerreTateAlgHom (Fin 2) ℤ (witnessFJPoly ℤ)) = 0 := by
  refine ⟨by simpa using coeff_witnessFJPoly_pair ℤ 0 0,
    by simpa using coeff_witnessFJPoly_pair ℤ 1 0,
    by simpa using coeff_witnessFJPoly_pair ℤ 0 1,
    by simpa using coeff_witnessFJPoly_pair ℤ 2 0,
    by simpa using coeff_witnessFJPoly_pair ℤ 1 1,
    by simpa using coeff_witnessFJPoly_pair ℤ 2 1, fun ν hdeg ↦ ?_⟩
  rw [coeff_fjToSerreTateAlgHom_witnessFJPoly]
  rcases hdeg with h0 | h1
  · have hne : ν ≠ 0 := fun hz ↦ by simp [hz] at h0
    rw [ite_eq_right hne, Nat.choose_eq_zero_of_lt (by omega : 1 < ν 0),
      Nat.choose_eq_zero_of_lt h0]
    norm_num
  · have hne : ν ≠ 0 := fun hz ↦ by simp [hz] at h1
    have hv1 : ν 1 ≠ 0 := by omega
    rw [ite_eq_right hne, ite_eq_right hv1, Nat.choose_eq_zero_of_lt h1]
    norm_num

/-- Over `ZMod 9` (`3² = 0`), the CM constant term of `witnessFJPoly (ZMod 9)` vanishes
(`\label{ex:fjb-witness-table}`). -/
theorem constantCoeff_witnessFJPoly_zmod_nine : MvPowerSeries.constantCoeff
      (fjToSerreTateAlgHom (Fin 2) (ZMod 9) (witnessFJPoly (ZMod 9))) = 0 := by
  have h := coeff_witnessFJPoly_pair (ZMod 9) 0 0
  rw [Finsupp.single_zero, Finsupp.single_zero, add_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  exact h.trans (by decide)

/-- **Complete nonzero Serre–Tate Taylor table of `witnessFJPoly (ZMod 9)`** (`(4, 5, 5, 1, 5)`)
(`\label{ex:fjb-witness-table}`). -/
theorem coeff_witnessFJPoly_zmod_nine : MvPowerSeries.coeff (Finsupp.single 0 1)
        (fjToSerreTateAlgHom (Fin 2) (ZMod 9) (witnessFJPoly (ZMod 9))) = 4 ∧
      MvPowerSeries.coeff (Finsupp.single 1 1)
        (fjToSerreTateAlgHom (Fin 2) (ZMod 9) (witnessFJPoly (ZMod 9))) = 5 ∧
      MvPowerSeries.coeff (Finsupp.single 0 2)
        (fjToSerreTateAlgHom (Fin 2) (ZMod 9) (witnessFJPoly (ZMod 9))) = 5 ∧
      MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
        (fjToSerreTateAlgHom (Fin 2) (ZMod 9) (witnessFJPoly (ZMod 9))) = 1 ∧
      MvPowerSeries.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
        (fjToSerreTateAlgHom (Fin 2) (ZMod 9) (witnessFJPoly (ZMod 9))) = 5 := by
  have hmap : MvPolynomial.map (Int.castRingHom (ZMod 9)) (witnessFJPoly ℤ) =
      witnessFJPoly (ZMod 9) := by
    rw [witnessFJPoly_def, witnessFJPoly_def]
    simp
  obtain ⟨_, h10, h01, h20, h11, h21, _⟩ := coeff_witnessFJPoly_int
  rw [← hmap, ← map_fjToSerreTateAlgHom]
  refine ⟨by rw [MvPowerSeries.coeff_map, h10]
             decide,
    by rw [MvPowerSeries.coeff_map, h01]
       decide,
    by rw [MvPowerSeries.coeff_map, h20]
       decide,
    by rw [MvPowerSeries.coeff_map, h11]
       decide,
    by rw [MvPowerSeries.coeff_map, h21]
       decide⟩

/-- Despite vanishing at `T = 0`, the Serre–Tate expansion of `witnessFJPoly (ZMod 9)` is nonzero
(`\label{ex:fjb-witness-table}`). -/
theorem fjToSerreTateAlgHom_witnessFJPoly_zmod_nine_ne_zero :
    fjToSerreTateAlgHom (Fin 2) (ZMod 9) (witnessFJPoly (ZMod 9)) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h
  rw [coeff_witnessFJPoly_zmod_nine.1, map_zero] at hc
  exact absurd hc (by decide)

/-- Unweighted geometric partial sums `G_M(T) = ∑ m ∈ Finset.range M, (1 + X)^m` in
`PowerSeries ℤ` (`\label{thm:fjb-nonconvergence-sharpness}`). -/
noncomputable def unweightedGeomSerreTatePartialSum (M : ℕ) : PowerSeries ℤ :=
  ∑ m ∈ Finset.range M, (1 + PowerSeries.X) ^ m

/-- Definitional unfolding of `unweightedGeomSerreTatePartialSum`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem unweightedGeomSerreTatePartialSum_def (M : ℕ) :
    unweightedGeomSerreTatePartialSum M = ∑ m ∈ Finset.range M, (1 + PowerSeries.X) ^ m := rfl

/-- At `M = 0`, `unweightedGeomSerreTatePartialSum 0 = 0`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
@[scoped simp] theorem unweightedGeomSerreTatePartialSum_zero :
    unweightedGeomSerreTatePartialSum 0 = 0 := by
  rw [unweightedGeomSerreTatePartialSum_def, Finset.range_zero, Finset.sum_empty]

/-- Step recurrence `G_{M + 1}(T) = G_M(T) + (1 + T)^M`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem unweightedGeomSerreTatePartialSum_succ (M : ℕ) :
    unweightedGeomSerreTatePartialSum (M + 1) =
      unweightedGeomSerreTatePartialSum M + (1 + PowerSeries.X) ^ M := by
  rw [unweightedGeomSerreTatePartialSum_def, unweightedGeomSerreTatePartialSum_def,
    Finset.sum_range_succ]

/-- Every `(1 + T)^m` in `PowerSeries ℤ` has constant term `1` at `T = 0`, whereas `q^(m + 1)` has
constant term `0` at `q = 0` (`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem constantCoeff_one_add_X_pow (m : ℕ) :
    PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries ℤ) ^ m) = 1 ∧
      PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow]
  · rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero m)]

/-- The constant term of `unweightedGeomSerreTatePartialSum M` at `T = 0` equals `(M : ℤ)`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem constantCoeff_unweightedGeomSerreTatePartialSum (M : ℕ) :
    PowerSeries.constantCoeff (unweightedGeomSerreTatePartialSum M) = (M : ℤ) := by
  rw [unweightedGeomSerreTatePartialSum_def, map_sum]
  have h1 : ∀ m ∈ Finset.range M,
      PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries ℤ) ^ m) = 1 :=
    fun m _ ↦ (constantCoeff_one_add_X_pow m).1
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_one]

/-- The `k`-th Taylor coefficient of `(1 + X)^m` in `PowerSeries ℤ` equals `(m.choose k : ℤ)`. -/
private lemma coeff_one_add_X_pow_int (m k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℤ) ^ m) = (m.choose k : ℤ) := by
  have hunit : ((1 + PowerSeries.X : PowerSeries ℤ) ^ m) =
      serreTateCharSeries Unit ℤ (Finsupp.single () m) := by
    rw [serreTateCharSeries_single]
    rfl
  rw [hunit, PowerSeries.coeff, coeff_serreTateCharSeries,
    Finsupp.prod_single_index (by simp), Finsupp.single_eq_same]

/-- **Hockey-Stick identity**: `[T^k] G_M(T) = (M.choose (k + 1) : ℤ)` for all `M, k : ℕ`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem coeff_unweightedGeomSerreTatePartialSum (M k : ℕ) :
    PowerSeries.coeff k (unweightedGeomSerreTatePartialSum M) = (M.choose (k + 1) : ℤ) := by
  induction M with
  | zero =>
    rw [unweightedGeomSerreTatePartialSum_zero, map_zero, Nat.choose_zero_succ, Nat.cast_zero]
  | succ M ih =>
    rw [unweightedGeomSerreTatePartialSum_succ, map_add, ih, coeff_one_add_X_pow_int,
      Nat.choose_succ_succ' M k, Nat.cast_add, add_comm]

/-- **Sharpness counterexample (non-stabilization at `T = 0`)**: in `PowerSeries ℤ`, the constant
terms `M ↦ constantCoeff (∑_{m < M} (1 + X)^m)` do not stabilize as `M → ∞`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem not_stabilizes_constantCoeff_unweighted_geom : ¬ ∃ L : ℤ, ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M →
      PowerSeries.constantCoeff (unweightedGeomSerreTatePartialSum M) = L := by
  rintro ⟨L, N₀, hstab⟩
  have h1 := hstab N₀ le_rfl
  have h2 := hstab (N₀ + 1) (Nat.le_succ N₀)
  rw [constantCoeff_unweightedGeomSerreTatePartialSum] at h1
  rw [constantCoeff_unweightedGeomSerreTatePartialSum] at h2
  have heq : (N₀ : ℤ) = ((N₀ + 1 : ℕ) : ℤ) := h1.trans h2.symm
  push_cast at heq
  omega

/-- Every Taylor coefficient `k : ℕ` of `unweightedGeomSerreTatePartialSum M` likewise fails to
stabilize in `ℤ` as `M → ∞` (`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem not_stabilizes_coeff_unweighted_geom (k : ℕ) : ¬ ∃ L : ℤ, ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M →
      PowerSeries.coeff k (unweightedGeomSerreTatePartialSum M) = L := by
  rintro ⟨L, N₀, hstab⟩
  let M₀ : ℕ := max N₀ (k + 1)
  have hM₀ : N₀ ≤ M₀ := le_max_left N₀ (k + 1)
  have hkM₀ : k ≤ M₀ := Nat.le_of_succ_le (le_max_right N₀ (k + 1))
  have h1 := hstab M₀ hM₀
  have h2 := hstab (M₀ + 1) (hM₀.trans (Nat.le_succ M₀))
  rw [coeff_unweightedGeomSerreTatePartialSum] at h1
  rw [coeff_unweightedGeomSerreTatePartialSum, Nat.choose_succ_succ' M₀ k, Nat.cast_add] at h2
  have hpos : 0 < M₀.choose k := Nat.choose_pos hkM₀
  have hzero : (M₀.choose k : ℤ) = 0 := by linarith
  exact absurd (Int.ofNat_inj.mp hzero) hpos.ne'

/-- `ϖ`-damped geometric Serre–Tate partial sum `G_{ϖ, M}(T) = ∑ m ∈ range M, ϖ^m • (1 + X)^m`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
noncomputable def dampedGeomSerreTatePartialSum {R : Type*} [CommRing R]
    (ϖ : R) (M : ℕ) : PowerSeries R :=
  ∑ m ∈ Finset.range M, ϖ ^ m • (1 + PowerSeries.X) ^ m

/-- Definitional unfolding of `dampedGeomSerreTatePartialSum`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem dampedGeomSerreTatePartialSum_def {R : Type*} [CommRing R] (ϖ : R) (M : ℕ) :
    dampedGeomSerreTatePartialSum ϖ M =
      ∑ m ∈ Finset.range M, ϖ ^ m • (1 + PowerSeries.X) ^ m := rfl

/-- **Nilpotent / `p^r`-torsion stabilization**: if `ϖ ^ r = 0` in `R`, then
`dampedGeomSerreTatePartialSum ϖ M = dampedGeomSerreTatePartialSum ϖ r` for all `r ≤ M`
(`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem dampedGeomSerreTatePartialSum_eq_of_pow_eq_zero {R : Type*} [CommRing R]
    {ϖ : R} {r M : ℕ} (hϖ : ϖ ^ r = 0) (hrM : r ≤ M) :
    dampedGeomSerreTatePartialSum ϖ M = dampedGeomSerreTatePartialSum ϖ r := by
  rw [dampedGeomSerreTatePartialSum_def, dampedGeomSerreTatePartialSum_def]
  refine (Finset.sum_subset (Finset.range_mono hrM) fun m _ hnot ↦ ?_).symm
  have hrm : r ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrm
  rw [pow_add, hϖ, zero_mul, zero_smul]

/-- Exact geometric inverse `(1 - ϖ • (1 + X)) * dampedGeomSerreTatePartialSum ϖ r = 1` when
`ϖ ^ r = 0` (`\label{thm:fjb-nonconvergence-sharpness}`). -/
theorem one_sub_mul_dampedGeomSerreTatePartialSum {R : Type*} [CommRing R]
    {ϖ : R} {r : ℕ} (hϖ : ϖ ^ r = 0) :
    (1 - ϖ • (1 + PowerSeries.X)) * dampedGeomSerreTatePartialSum ϖ r = 1 := by
  let u : PowerSeries R := ϖ • (1 + PowerSeries.X)
  have hsum : dampedGeomSerreTatePartialSum ϖ r = ∑ m ∈ Finset.range r, u ^ m := by
    rw [dampedGeomSerreTatePartialSum_def]
    exact Finset.sum_congr rfl fun m _ ↦ (smul_pow ϖ (1 + PowerSeries.X) m).symm
  have hu_pow : u ^ r = 0 := by rw [smul_pow, hϖ, zero_smul]
  have hgeom : (1 - u) * ∑ m ∈ Finset.range r, u ^ m = 1 - u ^ r := by
    simpa [mul_comm] using mul_neg_geom_sum u r
  rw [hsum, hgeom, hu_pow, sub_zero]

end ConcreteWitnessesAndSharpness

end UnitaryShimura.SerreTateCompletion.FourierJacobiBridge
