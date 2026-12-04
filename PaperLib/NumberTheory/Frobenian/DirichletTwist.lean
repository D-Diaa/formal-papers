module

public import PaperLib.NumberTheory.Frobenian.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Dirichlet Character Twists, Phase Rigidity, and Frobenian Multiplicative Functions

This module develops Dirichlet character twists of Serre's prime-level Frobenian functions and
introduces weak and strong Frobenian multiplicative arithmetic functions:

1. **Dirichlet characters are Frobenian**: every Dirichlet character `χ : DirichletCharacter ℂ N`
   (`N ≠ 0`) is Frobenian via the cyclotomic extension `ℚ(ζ_N) / ℚ`, with mean `1` if `χ = 1` and
   `0` otherwise; hence twisting any Frobenian function by `χ` preserves Frobenianity.
2. **Positivity on split primes (`IsFrobenianPosAtOne`)**: the identity value `φ(1)` of a Frobenian
   witness `(K / ℚ, S, φ)` is independent of the witness, giving a canonical positivity condition
   on completely split primes.
3. **Dirichlet twist finiteness, triangle bound, phase rigidity, and sharpness**:
   * Only finitely many primitive Dirichlet characters `χ` of nonzero modulus satisfy
     `frobenianMean (fun n ↦ ρ n * χ n) ≠ 0`.
   * When `ρ` is real and non-negative on primes, `‖m(ρ χ)‖ ≤ Re m(ρ)`, and `m(ρ χ) = m(ρ)` holds
     iff `ρ p * χ p = ρ p` for all but finitely many primes `p`.
   * Under `IsFrobenianPosAtOne ρ`, phase rigidity holds: `‖m(ρ χ)‖ = Re m(ρ)` iff `m(ρ χ) = m(ρ)`.
   * Sharpness when `φ(1) = 0`: `ρ(n) = 1_{n ≡ 3 (mod 4)}` and `χ₄` achieve
     `‖m(ρ χ₄)‖ = 1 / 2 = Re m(ρ)` with `m(ρ χ₄) = -1 / 2 ≠ m(ρ)`.
4. **Weak and strong Frobenian multiplicative functions**: definitions and closure under pointwise
   products, Dirichlet twists, and squarefree-supported multiplicative Frobenian functions.

## Main declarations

* `NumberTheory.IsFrobenian.dirichletCharacter`,
  `NumberTheory.IsFrobenian.mul_dirichletCharacter`,
  `NumberTheory.frobenianMean_dirichletCharacter_one`,
  `NumberTheory.frobenianMean_dirichletCharacter_of_ne_one`,
  `NumberTheory.frobenianMean_dirichletCharacter`.
* `NumberTheory.IsFrobenianPosAtOne`, `NumberTheory.isFrobenianPosAtOne_def`,
  `NumberTheory.isFrobenianPosAtOne_const`, `NumberTheory.galois_eval_one_eq_galois_eval_one`,
  `NumberTheory.IsFrobenianPosAtOne.of_galois`,
  `NumberTheory.IsFrobenianPosAtOne.of_split_prime_eq_one`,
  `NumberTheory.IsFrobenianPosAtOne.eval_one_pos_of_galois`,
  `NumberTheory.IsFrobenianPosAtOne.frobenianMean_re_pos`.
* `NumberTheory.IsFrobenian.finite_primitive_dirichletCharacter_mean_ne_zero`,
  `NumberTheory.norm_frobenianMean_mul_dirichletCharacter_le`,
  `NumberTheory.frobenianMean_mul_dirichletCharacter_eq_iff`,
  `NumberTheory.frobenianMean_mul_dirichletCharacter_eq_iff_norm_eq`,
  `NumberTheory.norm_frobenianMean_mul_dirichletCharacter_eq_iff_cofinite`,
  `NumberTheory.phaseRigidity_sharpness_modFour`.
* `NumberTheory.IsWeakFrobenianMultiplicative`, `NumberTheory.IsFrobenianMultiplicative`,
  `NumberTheory.IsWeakFrobenianMultiplicative.mul`, `NumberTheory.IsFrobenianMultiplicative.mul`,
  `NumberTheory.IsWeakFrobenianMultiplicative.mul_dirichletCharacter`,
  `NumberTheory.IsFrobenianMultiplicative.mul_dirichletCharacter`,
  `NumberTheory.IsFrobenianMultiplicative.of_squarefree_supported`.
-/

public section

open Filter IsDedekindDomain
open scoped BigOperators NumberField

namespace NumberTheory

/-! ### Private algebraic and Chebotarev helpers -/

private lemma absNorm_asIdeal_prime (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm 𝔭.asIdeal).Prime := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭

private lemma absNorm_asIdeal_injective :
    Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) := by
  intro v w h
  dsimp only at h
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at h
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

private lemma exists_prime_notMem_and_frobenius {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : Set ℕ) (hE : E.Finite) (C : ConjClasses (L ≃ₐ[ℚ] L)) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm 𝔭.asIdeal ∉ E ∧ 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C := by
  have hbad : {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ E}.Finite :=
    hE.preimage absNorm_asIdeal_injective.injOn
  obtain ⟨𝔭, hC, hnotE⟩ :=
    ((NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L C).sdiff hbad).nonempty
  exact ⟨𝔭, hnotE, hC⟩

private lemma exists_intermediateField_algEquiv (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (_ : IsGalois ℚ K),
      Nonempty (L ≃ₐ[ℚ] K) := by
  have _ : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  let ι : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) := ι.fieldRange
  let e : L ≃ₐ[ℚ] K := AlgEquiv.ofInjectiveField ι
  have hfin : FiniteDimensional ℚ K := Module.Finite.equiv e.toLinearEquiv
  have hNF : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have _ : Normal ℚ K := Normal.of_algEquiv e
  have _ : Algebra.IsSeparable ℚ K := Algebra.IsSeparable.of_integral ℚ K
  exact ⟨K, hNF, ⟨⟩, ⟨e⟩⟩

private lemma intermediateField_sup_numberField_isGalois
    (K₁ K₂ : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K₁] [IsGalois ℚ K₁]
    [NumberField K₂] [IsGalois ℚ K₂] :
    NumberField ↥(K₁ ⊔ K₂) ∧ IsGalois ℚ ↥(K₁ ⊔ K₂) := by
  have hfin : FiniteDimensional ℚ ↥(K₁ ⊔ K₂) := IntermediateField.finiteDimensional_sup K₁ K₂
  have hNF : NumberField ↥(K₁ ⊔ K₂) :=
    { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have _ : Normal ℚ ↥(K₁ ⊔ K₂) := IntermediateField.normal_sup ℚ (AlgebraicClosure ℚ) K₁ K₂
  have _ : Algebra.IsSeparable ℚ ↥(K₁ ⊔ K₂) := Algebra.IsSeparable.of_integral ℚ ↥(K₁ ⊔ K₂)
  exact ⟨hNF, ⟨⟩⟩

private lemma finite_monoidHom_units_complex {G : Type*} [Group G] [Finite G] :
    Finite (G →* ℂˣ) := by
  have _ : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let Φ : (G →* ℂˣ) → (G → rootsOfUnity (Nat.card G) ℂ) := fun ψ g ↦
    ⟨ψ g, (mem_rootsOfUnity (Nat.card G) (ψ g)).mpr (by rw [← map_pow, pow_card_eq_one', map_one])⟩
  refine Finite.of_injective Φ fun ψ₁ ψ₂ h ↦ MonoidHom.ext fun g ↦ ?_
  exact congrArg Subtype.val (congrFun h g)

private lemma complex_eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hnorm : ‖z‖ = 1)
    (hre : z.re = 1) : z = 1 := by
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [Complex.normSq_apply] at hns
  have him : z.im = 0 := by nlinarith
  exact Complex.ext (by simpa using hre) (by simpa using him)

private lemma complex_norm_eq_re_of_im_eq_zero_of_re_nonneg {z : ℂ} (him : z.im = 0)
    (hre : 0 ≤ z.re) : ‖z‖ = z.re := by
  have hz : z = (z.re : ℂ) := Complex.ext (Complex.ofReal_re z.re).symm (by simpa using him)
  rw [hz, Complex.norm_real, Real.norm_of_nonneg hre, Complex.ofReal_re]

private lemma galois_nonneg_of_prime_nonneg {ρ : ℕ → ℂ} {L : Type*} [Field L] [NumberField L]
    [IsGalois ℚ L] {S : Finset ℕ} {φ : (L ≃ₐ[ℚ] L) → ℂ}
    (hφ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : L ≃ₐ[ℚ] L),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk γ) →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ γ)
    (hnonneg : ∀ p : ℕ, p.Prime → (ρ p).im = 0 ∧ 0 ≤ (ρ p).re) (γ : L ≃ₐ[ℚ] L) :
    (φ γ).im = 0 ∧ 0 ≤ (φ γ).re := by
  obtain ⟨𝔭, hS, hC⟩ := exists_prime_notMem_and_frobenius (L := L) S S.finite_toSet
    (ConjClasses.mk γ)
  rw [← hφ 𝔭 γ hS hC]
  exact hnonneg _ (absNorm_asIdeal_prime 𝔭)

/-! ### 1. Dirichlet characters as Frobenian functions -/

private lemma dirichletCharacter_galois_witness {N : ℕ} [NeZero N]
    [IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ)]
    [IsGalois ℚ (CyclotomicField N ℚ)] (χ : DirichletCharacter ℂ N) :
    let κ := IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ)
    (∀ τ γ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ, χ (κ (τ * γ * τ⁻¹)) = χ (κ γ)) ∧
    ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ),
      Ideal.absNorm 𝔭.asIdeal ∉ N.divisors →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ (CyclotomicField N ℚ) (ConjClasses.mk γ) →
      χ (Ideal.absNorm 𝔭.asIdeal) = χ (κ γ) := by
  intro κ
  refine ⟨fun τ γ ↦ ?_, fun 𝔭 γ hnotMem hC ↦ ?_⟩
  · rw [map_mul, map_mul, map_inv, mul_comm (κ τ), mul_assoc, mul_inv_cancel, mul_one]
  · have hndvd : ¬ Ideal.absNorm 𝔭.asIdeal ∣ N := fun hdvd ↦
      hnotMem (Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne N⟩)
    have hm : (N : 𝓞 ℚ) ∉ 𝔭.asIdeal := by
      rwa [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
    have hC' : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ (CyclotomicField N ℚ)
        (ConjClasses.mk (κ.symm (κ γ))) := by
      simpa only [MulEquiv.symm_apply_apply] using hC
    rw [(NumberField.Chebotarev.mem_frobeniusPrimeSet_galEquivZMod_symm_iff
      (CyclotomicField N ℚ) N hm (κ γ)).mp hC']

private lemma dirichletCharacter_frob_and_mean {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    IsFrobenian (fun n ↦ χ n) ∧
    frobenianMean (fun n ↦ χ n) = (∑ u : (ZMod N)ˣ, χ u) / (Nat.card (ZMod N)ˣ : ℂ) := by
  classical
  have _ : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have _ : IsGalois ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  let κ := IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ)
  obtain ⟨hconj, hwit⟩ := dirichletCharacter_galois_witness χ
  refine ⟨IsFrobenian.of_galois (CyclotomicField N ℚ) N.divisors (fun γ ↦ χ (κ γ)) hconj hwit, ?_⟩
  have hsum : ∑ γ : (CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ), χ (κ γ) =
      ∑ u : (ZMod N)ˣ, χ u :=
    Fintype.sum_equiv κ.toEquiv _ _ fun _ ↦ rfl
  rw [frobenianMean_eq_of_galois (CyclotomicField N ℚ) N.divisors (fun γ ↦ χ (κ γ)) hconj hwit,
    hsum, Nat.card_congr κ.toEquiv]

/-- Every Dirichlet character `χ` of nonzero modulus `N` is a Frobenian function on primes,
witnessed by the cyclotomic extension `ℚ(ζ_N) / ℚ`. -/
@[simp]
theorem IsFrobenian.dirichletCharacter {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    IsFrobenian (fun n ↦ χ n) :=
  (dirichletCharacter_frob_and_mean χ).1

/-- Twisting a Frobenian function by any Dirichlet character of nonzero modulus preserves
Frobenianity. -/
theorem IsFrobenian.mul_dirichletCharacter {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    IsFrobenian (fun n ↦ ρ n * χ n) :=
  hρ.mul (IsFrobenian.dirichletCharacter χ)

/-- The Frobenian mean of the principal Dirichlet character of nonzero modulus is `1`. -/
@[simp]
theorem frobenianMean_dirichletCharacter_one {N : ℕ} [NeZero N] :
    frobenianMean (fun n ↦ (1 : DirichletCharacter ℂ N) n) = 1 := by
  rw [(dirichletCharacter_frob_and_mean (1 : DirichletCharacter ℂ N)).2]
  have hone : ∀ u : (ZMod N)ˣ, (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1 :=
    fun u ↦ MulChar.one_apply u.isUnit
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- The Frobenian mean of any non-principal Dirichlet character of nonzero modulus is `0`. -/
theorem frobenianMean_dirichletCharacter_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    frobenianMean (fun n ↦ χ n) = 0 := by
  rw [(dirichletCharacter_frob_and_mean χ).2]
  have hex : ∃ u₀ : (ZMod N)ˣ, χ u₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    ext a
    rw [MulChar.one_apply a.isUnit]
    exact hall a
  obtain ⟨u₀, hu₀⟩ := hex
  have hzero : ∑ u : (ZMod N)ˣ, χ u = 0 := by
    refine eq_zero_of_mul_eq_self_left hu₀ ?_
    rw [Finset.mul_sum]
    have hmul : ∀ u : (ZMod N)ˣ, χ (u₀ : ZMod N) * χ (u : ZMod N) =
        χ ((u₀ * u : (ZMod N)ˣ) : ZMod N) := fun u ↦ by rw [Units.val_mul, map_mul]
    simp_rw [hmul]
    exact Fintype.sum_bijective (fun u : (ZMod N)ˣ ↦ u₀ * u) (Group.mulLeft_bijective u₀)
      _ _ fun _ ↦ rfl
  rw [hzero, zero_div]

/-- The Frobenian mean of a Dirichlet character `χ` of nonzero modulus is `1` if `χ = 1` and `0`
otherwise. -/
theorem frobenianMean_dirichletCharacter {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    [Decidable (χ = 1)] :
    frobenianMean (fun n ↦ χ n) = if χ = 1 then 1 else 0 := by
  split_ifs with h1
  · subst h1
    exact frobenianMean_dirichletCharacter_one
  · exact frobenianMean_dirichletCharacter_of_ne_one h1

/-! ### 2. Positivity at the identity element (completely split primes) -/

/-- **Witness-independence of the identity value**: if `(L₁ / ℚ, S₁, φ₁)` and `(L₂ / ℚ, S₂, φ₂)`
witness functions agreeing at all but finitely many primes, then their values at the trivial
conjugacy class `ConjClasses.mk 1` coincide. -/
theorem galois_eval_one_eq_galois_eval_one {ρ₁ ρ₂ : ℕ → ℂ}
    (hcongr : ∀ᶠ p in cofinite, p.Prime → ρ₁ p = ρ₂ p)
    (L₁ : Type*) [Field L₁] [NumberField L₁] [IsGalois ℚ L₁]
    (S₁ : Finset ℕ) (φ₁ : ConjClasses (L₁ ≃ₐ[ℚ] L₁) → ℂ)
    (hρ₁ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (L₁ ≃ₐ[ℚ] L₁)),
      Ideal.absNorm 𝔭.asIdeal ∉ S₁ →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L₁ C →
      ρ₁ (Ideal.absNorm 𝔭.asIdeal) = φ₁ C)
    (L₂ : Type*) [Field L₂] [NumberField L₂] [IsGalois ℚ L₂]
    (S₂ : Finset ℕ) (φ₂ : ConjClasses (L₂ ≃ₐ[ℚ] L₂) → ℂ)
    (hρ₂ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (L₂ ≃ₐ[ℚ] L₂)),
      Ideal.absNorm 𝔭.asIdeal ∉ S₂ →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L₂ C →
      ρ₂ (Ideal.absNorm 𝔭.asIdeal) = φ₂ C) :
    φ₁ (ConjClasses.mk 1) = φ₂ (ConjClasses.mk 1) := by
  classical
  obtain ⟨K₁, _, _, ⟨e₁⟩⟩ := exists_intermediateField_algEquiv L₁
  obtain ⟨K₂, _, _, ⟨e₂⟩⟩ := exists_intermediateField_algEquiv L₂
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := K₁ ⊔ K₂
  obtain ⟨_, _⟩ := intermediateField_sup_numberField_isGalois K₁ K₂
  let _ : Algebra K₁ M := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₁ M :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IntermediateField.inclusion le_sup_left).commutes r).symm
  let _ : Algebra K₂ M := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₂ M :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IntermediateField.inclusion le_sup_right).commutes r).symm
  have hbad : ({p : ℕ | p ∈ S₁ ∨ p ∈ S₂ ∨ (p.Prime ∧ ρ₁ p ≠ ρ₂ p)}).Finite := by
    have hdiff : {p : ℕ | p.Prime ∧ ρ₁ p ≠ ρ₂ p}.Finite := by
      simpa only [eventually_cofinite, not_imp] using hcongr
    refine (S₁.finite_toSet.union (S₂.finite_toSet.union hdiff)).subset fun p hp ↦ ?_
    rcases hp with hp₁ | hp₂ | hp₃
    · exact Or.inl hp₁
    · exact Or.inr (Or.inl hp₂)
    · exact Or.inr (Or.inr hp₃)
  obtain ⟨𝔭, hnotBad, h𝔭M⟩ := exists_prime_notMem_and_frobenius (L := M) _ hbad (ConjClasses.mk 1)
  simp only [Set.mem_ofPred_eq, not_or, not_and, not_not] at hnotBad
  obtain ⟨hnotS₁, hnotS₂, heqp⟩ := hnotBad
  have h𝔭K₁ : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K₁ (ConjClasses.mk 1) := by
    simpa only [ConjClasses.map_mk, map_one] using
      NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := K₁)
        (ConjClasses.mk (1 : M ≃ₐ[ℚ] M)) h𝔭M
  have h𝔭K₂ : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K₂ (ConjClasses.mk 1) := by
    simpa only [ConjClasses.map_mk, map_one] using
      NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := K₂)
        (ConjClasses.mk (1 : M ≃ₐ[ℚ] M)) h𝔭M
  have h𝔭L₁ : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L₁ (ConjClasses.mk 1) := by
    have h := (NumberField.Chebotarev.frobeniusPrimeSet_map_autCongr (ConjClasses.mk 1)
      e₁.symm).symm ▸ h𝔭K₁
    simpa only [ConjClasses.map_mk, map_one] using h
  have h𝔭L₂ : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L₂ (ConjClasses.mk 1) := by
    have h := (NumberField.Chebotarev.frobeniusPrimeSet_map_autCongr (ConjClasses.mk 1)
      e₂.symm).symm ▸ h𝔭K₂
    simpa only [ConjClasses.map_mk, map_one] using h
  calc
    φ₁ (ConjClasses.mk 1) = ρ₁ (Ideal.absNorm 𝔭.asIdeal) := (hρ₁ 𝔭 _ hnotS₁ h𝔭L₁).symm
    _ = ρ₂ (Ideal.absNorm 𝔭.asIdeal) := heqp (absNorm_asIdeal_prime 𝔭)
    _ = φ₂ (ConjClasses.mk 1) := hρ₂ 𝔭 _ hnotS₂ h𝔭L₂

/-- A Frobenian function `ρ : ℕ → ℂ` is **positive at the identity** (strictly positive on
completely split primes) if it admits a Frobenian witness `(K / ℚ, S, φ)` with
`0 < (φ (ConjClasses.mk 1)).re`. By `galois_eval_one_eq_galois_eval_one`, this property is
independent of the chosen witness. -/
def IsFrobenianPosAtOne (ρ : ℕ → ℂ) : Prop :=
  ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (_ : IsGalois ℚ K) (S : Finset ℕ) (φ : ConjClasses (K ≃ₐ[ℚ] K) → ℂ),
    (∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
      𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K → Ideal.absNorm 𝔭.asIdeal ∈ S) ∧
    (∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (K ≃ₐ[ℚ] K)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K C →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ C) ∧
    0 < (φ (ConjClasses.mk 1)).re

/-- Definitional unfolding of `NumberTheory.IsFrobenianPosAtOne`. -/
theorem isFrobenianPosAtOne_def (ρ : ℕ → ℂ) :
    IsFrobenianPosAtOne ρ ↔
      ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
        (_ : IsGalois ℚ K) (S : Finset ℕ) (φ : ConjClasses (K ≃ₐ[ℚ] K) → ℂ),
        (∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
          𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K → Ideal.absNorm 𝔭.asIdeal ∈ S) ∧
        (∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (K ≃ₐ[ℚ] K)),
          Ideal.absNorm 𝔭.asIdeal ∉ S →
          𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K C →
          ρ (Ideal.absNorm 𝔭.asIdeal) = φ C) ∧
        0 < (φ (ConjClasses.mk 1)).re :=
  Iff.rfl

/-- Every function satisfying `IsFrobenianPosAtOne` is Frobenian. -/
theorem IsFrobenianPosAtOne.isFrobenian {ρ : ℕ → ℂ} (h : IsFrobenianPosAtOne ρ) :
    IsFrobenian ρ := by
  obtain ⟨K, hNF, hGal, S, φ, hram, hφ, _⟩ := h
  exact (isFrobenian_def ρ).mpr ⟨K, hNF, hGal, S, φ, hram, hφ⟩

/-- Construct `IsFrobenianPosAtOne ρ` from any finite Galois witness `(L / ℚ, S, φ)` on conjugacy
classes satisfying `0 < (φ (ConjClasses.mk 1)).re`. -/
theorem IsFrobenianPosAtOne.of_galois_conjClasses {ρ : ℕ → ℂ} (L : Type*) [Field L]
    [NumberField L] [IsGalois ℚ L] (S : Finset ℕ) (φ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (L ≃ₐ[ℚ] L)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ C)
    (hpos : 0 < (φ (ConjClasses.mk 1)).re) :
    IsFrobenianPosAtOne ρ := by
  obtain ⟨K, hNF, hGal, S', φ', hram, hφ'⟩ :=
    (isFrobenian_def ρ).mp (IsFrobenian.of_galois_conjClasses L S φ hρ)
  refine ⟨K, hNF, hGal, S', φ', hram, hφ', ?_⟩
  rw [galois_eval_one_eq_galois_eval_one (Eventually.of_forall fun _ _ ↦ rfl) K S' φ' hφ' L S φ hρ]
  exact hpos

/-- Construct `IsFrobenianPosAtOne ρ` from any finite Galois witness `(L / ℚ, S, φ)` with a class
function `φ : (L ≃ₐ[ℚ] L) → ℂ` satisfying `0 < (φ 1).re`. -/
theorem IsFrobenianPosAtOne.of_galois {ρ : ℕ → ℂ} (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] (S : Finset ℕ) (φ : (L ≃ₐ[ℚ] L) → ℂ)
    (hφ : ∀ τ γ : L ≃ₐ[ℚ] L, φ (τ * γ * τ⁻¹) = φ γ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : L ≃ₐ[ℚ] L),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk γ) →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ γ)
    (hpos : 0 < (φ 1).re) :
    IsFrobenianPosAtOne ρ := by
  let ψ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ := Quot.lift φ fun a b hab ↦ by
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    exact (hφ c a).symm
  refine IsFrobenianPosAtOne.of_galois_conjClasses L S ψ (fun 𝔭 C hS hC ↦ ?_) hpos
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective C
  exact hρ 𝔭 γ hS hC

/-- If `(L / ℚ, S, φ)` witnesses `ρ` and some prime outside `S` splits completely in `L` with
`0 < (ρ p).re`, then `IsFrobenianPosAtOne ρ`. -/
theorem IsFrobenianPosAtOne.of_exists_split_prime_pos {ρ : ℕ → ℂ} (L : Type*) [Field L]
    [NumberField L] [IsGalois ℚ L] (S : Finset ℕ) (φ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (L ≃ₐ[ℚ] L)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ C)
    (hsplit : ∃ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm 𝔭.asIdeal ∉ S ∧
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk 1) ∧
      0 < (ρ (Ideal.absNorm 𝔭.asIdeal)).re) :
    IsFrobenianPosAtOne ρ := by
  obtain ⟨𝔭, hS, h1, hpos⟩ := hsplit
  exact IsFrobenianPosAtOne.of_galois_conjClasses L S φ hρ
    (by rwa [← hρ 𝔭 (ConjClasses.mk 1) hS h1])

/-- If `(L / ℚ, S, φ)` witnesses `ρ` and `ρ p = 1` at completely split primes outside `S`, then
`IsFrobenianPosAtOne ρ`. -/
theorem IsFrobenianPosAtOne.of_split_prime_eq_one {ρ : ℕ → ℂ} (L : Type*) [Field L]
    [NumberField L] [IsGalois ℚ L] (S : Finset ℕ) (φ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (L ≃ₐ[ℚ] L)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ C)
    (hone : ∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk 1) →
      ρ (Ideal.absNorm 𝔭.asIdeal) = 1) :
    IsFrobenianPosAtOne ρ := by
  obtain ⟨𝔭, hS, h1⟩ := exists_prime_notMem_and_frobenius (L := L) S S.finite_toSet
    (ConjClasses.mk 1)
  refine IsFrobenianPosAtOne.of_exists_split_prime_pos L S φ hρ ⟨𝔭, hS, h1, ?_⟩
  rw [hone 𝔭 hS h1]
  simp

/-- Every finite Galois witness of a function satisfying `IsFrobenianPosAtOne` has strictly positive
real part at the identity element. -/
theorem IsFrobenianPosAtOne.eval_one_pos_of_galois {ρ : ℕ → ℂ} (hpos : IsFrobenianPosAtOne ρ)
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] (S : Finset ℕ)
    (φ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (L ≃ₐ[ℚ] L)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ C) :
    0 < (φ (ConjClasses.mk 1)).re := by
  obtain ⟨K, _, _, S₀, φ₀, _, hφ₀, h0⟩ := hpos
  rwa [← galois_eval_one_eq_galois_eval_one (Eventually.of_forall fun _ _ ↦ rfl) K S₀ φ₀ hφ₀ L S φ
    hρ]

/-- A constant function `fun _ ↦ c` satisfies `IsFrobenianPosAtOne` iff `0 < c.re`. -/
@[simp]
theorem isFrobenianPosAtOne_const (c : ℂ) :
    IsFrobenianPosAtOne (fun _ ↦ c) ↔ 0 < c.re :=
  ⟨fun h ↦ h.eval_one_pos_of_galois ℚ ∅ (fun _ ↦ c) fun _ _ _ _ ↦ rfl,
   fun hc ↦ IsFrobenianPosAtOne.of_galois ℚ ∅ (fun _ ↦ c) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hc⟩

/-- If `ρ` satisfies `IsFrobenianPosAtOne ρ` and has non-negative real part on primes, then its
Frobenian mean has strictly positive real part. -/
theorem IsFrobenianPosAtOne.frobenianMean_re_pos {ρ : ℕ → ℂ} (hpos : IsFrobenianPosAtOne ρ)
    (hnonneg : ∀ p : ℕ, p.Prime → 0 ≤ (ρ p).re) :
    0 < (frobenianMean ρ).re := by
  classical
  obtain ⟨K, _, _, S, φ, _, hφ, h0⟩ := hpos
  rw [frobenianMean_eq_of_galois_conjClasses K S φ hφ, Complex.div_natCast_re, Complex.re_sum]
  have hge : ∀ γ : (K ≃ₐ[ℚ] K), 0 ≤ (φ (ConjClasses.mk γ)).re := fun γ ↦ by
    obtain ⟨𝔭, hS, hC⟩ := exists_prime_notMem_and_frobenius (L := K) S S.finite_toSet
      (ConjClasses.mk γ)
    rw [← hφ 𝔭 _ hS hC]
    exact hnonneg _ (absNorm_asIdeal_prime 𝔭)
  have hsum_pos : 0 < ∑ γ : (K ≃ₐ[ℚ] K), (φ (ConjClasses.mk γ)).re :=
    lt_of_lt_of_le h0 (Finset.single_le_sum (fun γ _ ↦ hge γ) (Finset.mem_univ (1 : K ≃ₐ[ℚ] K)))
  exact div_pos hsum_pos (Nat.cast_pos.mpr Nat.card_pos)

/-! ### 3. Dirichlet character twists, phase rigidity, and sharpness -/

/-- Common Galois-compositum witness for a Frobenian function `ρ` (over `K`) and a Dirichlet
character `χ` of nonzero modulus `N` (over `ℚ(ζ_N)`). -/
private lemma exists_galois_twist_witness {ρ : ℕ → ℂ}
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [IsGalois ℚ K]
    (S : Finset ℕ) (φ : (K ≃ₐ[ℚ] K) → ℂ)
    (hφ_conj : ∀ τ γ : K ≃ₐ[ℚ] K, φ (τ * γ * τ⁻¹) = φ γ)
    (hφ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : K ≃ₐ[ℚ] K),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk γ) →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ γ)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (_ : IsGalois ℚ L)
      (πK : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K)) (χtilde : (L ≃ₐ[ℚ] L) →* ℂˣ),
      Function.Surjective πK ∧
      (∀ g : L ≃ₐ[ℚ] L, ‖(χtilde g : ℂ)‖ = 1) ∧
      (∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (g : L ≃ₐ[ℚ] L),
        Ideal.absNorm 𝔭.asIdeal ∉ S ∪ N.divisors →
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk g) →
        ρ (Ideal.absNorm 𝔭.asIdeal) = φ (πK g) ∧
        χ (Ideal.absNorm 𝔭.asIdeal) = (χtilde g : ℂ) ∧
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk (πK g))) ∧
      frobenianMean ρ =
        (∑ g : (L ≃ₐ[ℚ] L), φ (πK g)) / (Nat.card (L ≃ₐ[ℚ] L) : ℂ) ∧
      frobenianMean (fun n ↦ ρ n * χ n) =
        (∑ g : (L ≃ₐ[ℚ] L), φ (πK g) * (χtilde g : ℂ)) / (Nat.card (L ≃ₐ[ℚ] L) : ℂ) := by
  classical
  have _ : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have _ : IsGalois ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  let κ := IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ)
  obtain ⟨_, hχwit⟩ := dirichletCharacter_galois_witness χ
  obtain ⟨E, _, _, ⟨e⟩⟩ := exists_intermediateField_algEquiv (CyclotomicField N ℚ)
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := K ⊔ E
  obtain ⟨hNFL, hGalL⟩ := intermediateField_sup_numberField_isGalois K E
  let _ : Algebra K L := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IntermediateField.inclusion le_sup_left).commutes r).symm
  let _ : Algebra E L := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ E L :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IntermediateField.inclusion le_sup_right).commutes r).symm
  let πK : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
  let πE : (L ≃ₐ[ℚ] L) →* (E ≃ₐ[ℚ] E) := AlgEquiv.restrictNormalHom E
  let κE : (E ≃ₐ[ℚ] E) ≃* (ZMod N)ˣ := (AlgEquiv.autCongr e.symm).trans κ
  let χtilde : (L ≃ₐ[ℚ] L) →* ℂˣ := (χ.toUnitHom.comp κE.toMonoidHom).comp πE
  have hnorm : ∀ g : L ≃ₐ[ℚ] L, ‖(χtilde g : ℂ)‖ = 1 := fun g ↦ χ.unit_norm_eq_one (κE (πE g))
  have hmatch : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (g : L ≃ₐ[ℚ] L),
      Ideal.absNorm 𝔭.asIdeal ∉ S ∪ N.divisors →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk g) →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ (πK g) ∧
      χ (Ideal.absNorm 𝔭.asIdeal) = (χtilde g : ℂ) ∧
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk (πK g)) := by
    intro 𝔭 g hnotMem hC
    have hnotS : Ideal.absNorm 𝔭.asIdeal ∉ S := fun h ↦ hnotMem (Finset.mem_union_left _ h)
    have hnotN : Ideal.absNorm 𝔭.asIdeal ∉ N.divisors :=
      fun h ↦ hnotMem (Finset.mem_union_right _ h)
    have h𝔭K : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk (πK g)) := by
      simpa only [ConjClasses.map_mk] using
        NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := K)
          (ConjClasses.mk g) hC
    have h𝔭E : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ E (ConjClasses.mk (πE g)) := by
      simpa only [ConjClasses.map_mk] using
        NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := E)
          (ConjClasses.mk g) hC
    have h𝔭F : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ (CyclotomicField N ℚ)
        (ConjClasses.mk (AlgEquiv.autCongr e.symm (πE g))) := by
      have h := (NumberField.Chebotarev.frobeniusPrimeSet_map_autCongr (ConjClasses.mk (πE g))
        e.symm).symm ▸ h𝔭E
      simpa only [ConjClasses.map_mk, MulEquiv.coe_toMonoidHom] using h
    exact ⟨hφ 𝔭 (πK g) hnotS h𝔭K,
      hχwit 𝔭 (AlgEquiv.autCongr e.symm (πE g)) hnotN h𝔭F, h𝔭K⟩
  have hconj1 : ∀ τ g : L ≃ₐ[ℚ] L, φ (πK (τ * g * τ⁻¹)) = φ (πK g) := fun τ g ↦ by
    rw [map_mul, map_mul, map_inv, hφ_conj]
  have hconj2 : ∀ τ g : L ≃ₐ[ℚ] L,
      φ (πK (τ * g * τ⁻¹)) * (χtilde (τ * g * τ⁻¹) : ℂ) = φ (πK g) * (χtilde g : ℂ) := fun τ g ↦ by
    rw [hconj1 τ g, map_mul, map_mul, map_inv, mul_comm (χtilde τ), mul_assoc, mul_inv_cancel,
      mul_one]
  exact ⟨L, hNFL, hGalL, πK, χtilde, AlgEquiv.restrictNormalHom_surjective L, hnorm, hmatch,
    frobenianMean_eq_of_galois L (S ∪ N.divisors) (fun g ↦ φ (πK g)) hconj1
      (fun 𝔭 g hnotMem hC ↦ (hmatch 𝔭 g hnotMem hC).1),
    frobenianMean_eq_of_galois L (S ∪ N.divisors) (fun g ↦ φ (πK g) * (χtilde g : ℂ)) hconj2
      (fun 𝔭 g hnotMem hC ↦ by
        obtain ⟨h1, h2, _⟩ := hmatch 𝔭 g hnotMem hC
        rw [h1, h2])⟩

/-- **Finiteness of non-vanishing primitive Dirichlet twists**: for any Frobenian function `ρ`,
there are only finitely many pairs `⟨q, χ⟩` consisting of a positive modulus `q ≠ 0` and a
primitive Dirichlet character `χ : DirichletCharacter ℂ q` with
`frobenianMean (fun n ↦ ρ n * χ n) ≠ 0`. -/
theorem IsFrobenian.finite_primitive_dirichletCharacter_mean_ne_zero {ρ : ℕ → ℂ}
    (hρ : IsFrobenian ρ) :
    {p : Σ q : ℕ, DirichletCharacter ℂ q |
      p.1 ≠ 0 ∧ p.2.IsPrimitive ∧ frobenianMean (fun n ↦ ρ n * p.2 n) ≠ 0}.Finite := by
  classical
  obtain ⟨K, _, _, S, φ, hφ_conj, hram, hφ⟩ := hρ.exists_galois
  let T : Set (Σ q : ℕ, DirichletCharacter ℂ q) :=
    {p | p.1 ≠ 0 ∧ p.2.IsPrimitive ∧ frobenianMean (fun n ↦ ρ n * p.2 n) ≠ 0}
  have hdesc : ∀ p : T, ∃ ψ : (K ≃ₐ[ℚ] K) →* ℂˣ, ∃ B : Finset ℕ,
      ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : K ≃ₐ[ℚ] K),
        Ideal.absNorm 𝔭.asIdeal ∉ B →
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk γ) →
        p.1.2 (Ideal.absNorm 𝔭.asIdeal) = (ψ γ : ℂ) := by
    rintro ⟨⟨q, χ⟩, hq, _, hmean⟩
    have _ : NeZero q := ⟨hq⟩
    obtain ⟨L, _, _, πK, χtilde, hsurj, _, hmatch, _, hmeanL⟩ :=
      exists_galois_twist_witness K S φ hφ_conj hφ χ
    have hsum_ne : ∑ g : (L ≃ₐ[ℚ] L), φ (πK g) * (χtilde g : ℂ) ≠ 0 := by
      intro hzero
      rw [hzero, zero_div] at hmeanL
      exact hmean hmeanL
    have hker : πK.ker ≤ χtilde.ker := by
      intro h₀ hh₀
      rw [MonoidHom.mem_ker] at hh₀ ⊢
      by_contra hne
      have hne' : (χtilde h₀ : ℂ) ≠ 1 := fun heq ↦ hne (Units.ext heq)
      apply hsum_ne
      refine eq_zero_of_mul_eq_self_left hne' ?_
      rw [Finset.mul_sum]
      have hterm : ∀ g : (L ≃ₐ[ℚ] L),
          (χtilde h₀ : ℂ) * (φ (πK g) * (χtilde g : ℂ)) =
            φ (πK (g * h₀)) * (χtilde (g * h₀) : ℂ) := fun g ↦ by
        rw [map_mul, hh₀, mul_one, map_mul, Units.val_mul]
        ring
      simp_rw [hterm]
      exact Fintype.sum_bijective (fun g : (L ≃ₐ[ℚ] L) ↦ g * h₀)
        (Group.mulRight_bijective h₀) _ _ fun _ ↦ rfl
    let ψ : (K ≃ₐ[ℚ] K) →* ℂˣ := MonoidHom.liftOfSurjective πK hsurj ⟨χtilde, hker⟩
    have hψ_comp : ψ.comp πK = χtilde := MonoidHom.liftOfRightInverse_comp ..
    let B : Finset ℕ := (S ∪ q.divisors) ∪
      (NumberField.Chebotarev.ramifiedPrimes ℚ L).image (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal)
    refine ⟨ψ, B, fun 𝔭 γ hnotB hγ ↦ ?_⟩
    have hnotSN : Ideal.absNorm 𝔭.asIdeal ∉ S ∪ q.divisors :=
      fun h ↦ hnotB (Finset.mem_union_left _ h)
    have hunrL : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ L := fun hr ↦
      hnotB (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
    obtain ⟨CL, hCL, -⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hunrL
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective CL
    obtain ⟨_, hχg, h𝔭K⟩ := hmatch 𝔭 g hnotSN hCL
    have hconj : ConjClasses.mk (πK g) = ConjClasses.mk γ := by
      by_contra hne
      exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) h𝔭K hγ
    obtain ⟨τ, hτ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hconj)
    have hψeq : ψ (πK g) = ψ γ := by
      rw [← hτ, map_mul, map_mul, map_inv, mul_comm (ψ τ), mul_assoc, mul_inv_cancel, mul_one]
    rw [hχg, ← DFunLike.congr_fun hψ_comp g, MonoidHom.comp_apply, hψeq]
  choose Ψ B hΨ using hdesc
  have hinj : Function.Injective Ψ := by
    intro p₁ p₂ heq
    have _ : NeZero p₁.1.1 := ⟨p₁.2.1⟩
    have _ : NeZero p₂.1.1 := ⟨p₂.2.1⟩
    let E : Finset ℕ := B p₁ ∪ B p₂ ∪ S
    have hagree : ∀ᶠ p : ℕ in cofinite, p.Prime → (p₁.1.2 p : ℂ) = p₂.1.2 p := by
      filter_upwards [E.finite_toSet.eventually_cofinite_notMem] with p hpE hp
      obtain ⟨𝔭, h𝔭p⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      have hnotE : Ideal.absNorm 𝔭.asIdeal ∉ E := h𝔭p.symm ▸ hpE
      have hnotB₁ : Ideal.absNorm 𝔭.asIdeal ∉ B p₁ :=
        fun h ↦ hnotE (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnotB₂ : Ideal.absNorm 𝔭.asIdeal ∉ B p₂ :=
        fun h ↦ hnotE (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hunrK : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ K :=
        fun hr ↦ hnotE (Finset.mem_union_right _ (hram 𝔭 hr))
      obtain ⟨CK, hCK, -⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hunrK
      obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective CK
      rw [← h𝔭p, hΨ p₁ 𝔭 γ hnotB₁ hCK, hΨ p₂ 𝔭 γ hnotB₂ hCK, heq]
    have hlevel : p₁.1.1 = p₂.1.1 :=
      p₁.2.2.1.level_eq_of_eventually_apply_prime_eq p₂.2.2.1 hagree
    apply Subtype.ext
    rcases p₁ with ⟨⟨q₁, χ₁⟩, hq₁', hp₁, hm₁⟩
    rcases p₂ with ⟨⟨q₂, χ₂⟩, hq₂', hp₂, hm₂⟩
    dsimp only at hlevel hagree
    subst hlevel
    have hχeq : χ₁ = χ₂ := DirichletCharacter.eq_of_eventually_apply_prime_eq hagree
    subst hχeq
    rfl
  have _ : Finite ((K ≃ₐ[ℚ] K) →* ℂˣ) := finite_monoidHom_units_complex
  have _ : Finite T := Finite.of_injective Ψ hinj
  exact Set.toFinite T

/-- **Triangle bound for Dirichlet character twists**: if `ρ` is Frobenian, real-valued, and
non-negative on all primes, then for every Dirichlet character `χ` of nonzero modulus,
`‖frobenianMean (fun n ↦ ρ n * χ n)‖ ≤ (frobenianMean ρ).re`. -/
theorem norm_frobenianMean_mul_dirichletCharacter_le {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ)
    (hnonneg : ∀ p : ℕ, p.Prime → (ρ p).im = 0 ∧ 0 ≤ (ρ p).re)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖frobenianMean (fun n ↦ ρ n * χ n)‖ ≤ (frobenianMean ρ).re := by
  classical
  obtain ⟨K, _, _, S, φ, hφ_conj, _, hφ⟩ := hρ.exists_galois
  obtain ⟨L, _, _, πK, χtilde, _, hnorm, _, hmean1, hmean2⟩ :=
    exists_galois_twist_witness K S φ hφ_conj hφ χ
  have hφ_nonneg := galois_nonneg_of_prime_nonneg hφ hnonneg
  rw [hmean2, hmean1, norm_div, Complex.norm_natCast, Complex.div_natCast_re, Complex.re_sum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    ‖∑ g : (L ≃ₐ[ℚ] L), φ (πK g) * (χtilde g : ℂ)‖
      ≤ ∑ g : (L ≃ₐ[ℚ] L), ‖φ (πK g) * (χtilde g : ℂ)‖ := norm_sum_le _ _
    _ = ∑ g : (L ≃ₐ[ℚ] L), (φ (πK g)).re := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [norm_mul, hnorm g, mul_one]
        exact complex_norm_eq_re_of_im_eq_zero_of_re_nonneg
          (hφ_nonneg (πK g)).1 (hφ_nonneg (πK g)).2

/-- **Unconditional equality characterization for Dirichlet twists**: if `ρ` is Frobenian,
real-valued, and non-negative on primes, then `frobenianMean (fun n ↦ ρ n * χ n) = frobenianMean ρ`
holds if and only if `ρ p * χ p = ρ p` for all but finitely many primes `p`. -/
theorem frobenianMean_mul_dirichletCharacter_eq_iff {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ)
    (hnonneg : ∀ p : ℕ, p.Prime → (ρ p).im = 0 ∧ 0 ≤ (ρ p).re)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    frobenianMean (fun n ↦ ρ n * χ n) = frobenianMean ρ ↔
      ∀ᶠ p : ℕ in cofinite, p.Prime → ρ p * χ p = ρ p := by
  classical
  refine ⟨fun hmean_eq ↦ ?_, fun hcongr ↦ frobenianMean_congr_cofinite hcongr⟩
  obtain ⟨K, _, _, S, φ, hφ_conj, _, hφ⟩ := hρ.exists_galois
  obtain ⟨L, _, _, πK, χtilde, _, hnorm, hmatch, hmean1, hmean2⟩ :=
    exists_galois_twist_witness K S φ hφ_conj hφ χ
  have hφ_nonneg := galois_nonneg_of_prime_nonneg hφ hnonneg
  have hre_eq : (frobenianMean (fun n ↦ ρ n * χ n)).re = (frobenianMean ρ).re :=
    congrArg Complex.re hmean_eq
  rw [hmean1, hmean2, Complex.div_natCast_re, Complex.div_natCast_re,
    Complex.re_sum, Complex.re_sum] at hre_eq
  have hcard_ne : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsum_zero : ∑ g : (L ≃ₐ[ℚ] L), (φ (πK g)).re * (1 - (χtilde g : ℂ).re) = 0 := by
    have hdiff : ∑ g : (L ≃ₐ[ℚ] L), ((φ (πK g)).re - (φ (πK g) * (χtilde g : ℂ)).re) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact (div_left_inj₀ hcard_ne).mp hre_eq.symm
    refine (Finset.sum_congr rfl fun g _ ↦ ?_).trans hdiff
    rw [Complex.mul_re, (hφ_nonneg (πK g)).1, zero_mul, sub_zero]
    ring
  have hterm_nonneg : ∀ g ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      0 ≤ (φ (πK g)).re * (1 - (χtilde g : ℂ).re) := fun g _ ↦
    mul_nonneg (hφ_nonneg (πK g)).2
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hnorm g)))
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  have hpoint : ∀ g : (L ≃ₐ[ℚ] L), φ (πK g) * (χtilde g : ℂ) = φ (πK g) := fun g ↦ by
    rcases mul_eq_zero.mp (hterm_zero g (Finset.mem_univ g)) with hre0 | hchi1
    · have hφ0 : φ (πK g) = 0 :=
        Complex.ext (by simpa using hre0) (by simpa using (hφ_nonneg (πK g)).1)
      rw [hφ0, zero_mul]
    · rw [complex_eq_one_of_norm_eq_one_of_re_eq_one (hnorm g) (by linarith), mul_one]
  let B : Finset ℕ := (S ∪ N.divisors) ∪
    (NumberField.Chebotarev.ramifiedPrimes ℚ L).image (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal)
  filter_upwards [B.finite_toSet.eventually_cofinite_notMem] with p hpB hp
  obtain ⟨𝔭, h𝔭p⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  have hnotB : Ideal.absNorm 𝔭.asIdeal ∉ B := h𝔭p.symm ▸ hpB
  have hnotSN : Ideal.absNorm 𝔭.asIdeal ∉ S ∪ N.divisors :=
    fun h ↦ hnotB (Finset.mem_union_left _ h)
  have hunrL : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ L :=
    fun hr ↦ hnotB (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  obtain ⟨CL, hCL, -⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hunrL
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective CL
  obtain ⟨h1, h2, _⟩ := hmatch 𝔭 g hnotSN hCL
  rw [← h𝔭p, h1, h2, hpoint g]

/-- **Phase rigidity for Dirichlet twists**: if `ρ` is Frobenian, real-valued and non-negative on
primes, and strictly positive on completely split primes (`IsFrobenianPosAtOne ρ`), then
`‖frobenianMean (fun n ↦ ρ n * χ n)‖ = (frobenianMean ρ).re` holds if and only if
`frobenianMean (fun n ↦ ρ n * χ n) = frobenianMean ρ`. -/
theorem frobenianMean_mul_dirichletCharacter_eq_iff_norm_eq {ρ : ℕ → ℂ}
    (hpos : IsFrobenianPosAtOne ρ)
    (hnonneg : ∀ p : ℕ, p.Prime → (ρ p).im = 0 ∧ 0 ≤ (ρ p).re)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖frobenianMean (fun n ↦ ρ n * χ n)‖ = (frobenianMean ρ).re ↔
      frobenianMean (fun n ↦ ρ n * χ n) = frobenianMean ρ := by
  classical
  have him : (frobenianMean ρ).im = 0 :=
    frobenianMean_im_eq_zero_of_cofinite_im_eq_zero hpos.isFrobenian
      (Eventually.of_forall fun p hp ↦ (hnonneg p hp).1)
  have hre_pos : 0 < (frobenianMean ρ).re :=
    hpos.frobenianMean_re_pos (fun p hp ↦ (hnonneg p hp).2)
  refine ⟨fun hnorm_eq ↦ ?_, fun hmean_eq ↦ by
    rw [hmean_eq]
    exact complex_norm_eq_re_of_im_eq_zero_of_re_nonneg him hre_pos.le⟩
  obtain ⟨K, _, _, S, φ_cc, _, hφ_cc, hφ1_pos⟩ := hpos
  let φ : (K ≃ₐ[ℚ] K) → ℂ := fun γ ↦ φ_cc (ConjClasses.mk γ)
  have hφ_conj : ∀ τ γ : K ≃ₐ[ℚ] K, φ (τ * γ * τ⁻¹) = φ γ := fun τ γ ↦
    congrArg φ_cc (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨τ, rfl⟩)).symm
  have hφ_wit : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : K ≃ₐ[ℚ] K),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk γ) →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ γ := fun 𝔭 γ hS hC ↦ hφ_cc 𝔭 _ hS hC
  obtain ⟨L, _, _, πK, χtilde, _, hnorm, _, hmean1, hmean2⟩ :=
    exists_galois_twist_witness K S φ hφ_conj hφ_wit χ
  have hφ_nonneg := galois_nonneg_of_prime_nonneg hφ_wit hnonneg
  set μ : ℂ := frobenianMean ρ
  set μχ : ℂ := frobenianMean (fun n ↦ ρ n * χ n)
  have hμ_eq_re : μ = (μ.re : ℂ) :=
    Complex.ext (Complex.ofReal_re μ.re).symm (by simpa using him)
  have hμχ_norm_pos : 0 < ‖μχ‖ := hnorm_eq.symm ▸ hre_pos
  let u : ℂ := μχ / (‖μχ‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hμχ_norm_pos.le,
      div_self hμχ_norm_pos.ne']
  have hu_inv_norm : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu_norm, inv_one]
  have hu_mul : u⁻¹ * μχ = (μ.re : ℂ) := by
    have h1 : u * (μ.re : ℂ) = μχ := by
      dsimp only [u]
      rw [← hnorm_eq, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hμχ_norm_pos.ne')]
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    rw [← h1, inv_mul_cancel_left₀ hu_ne]
  have hcard_ne : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hprod_eq : u⁻¹ * μχ =
      (∑ g : (L ≃ₐ[ℚ] L), φ (πK g) * (u⁻¹ * (χtilde g : ℂ))) / (Nat.card (L ≃ₐ[ℚ] L) : ℂ) := by
    rw [hmean2, mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  have hsum_zero :
      ∑ g : (L ≃ₐ[ℚ] L), (φ (πK g)).re * (1 - (u⁻¹ * (χtilde g : ℂ)).re) = 0 := by
    have hre_diff : (μ.re : ℝ) - (u⁻¹ * μχ).re = 0 := by rw [hu_mul, Complex.ofReal_re, sub_self]
    have hre1 : μ.re = (∑ g : (L ≃ₐ[ℚ] L), (φ (πK g)).re) / (Nat.card (L ≃ₐ[ℚ] L) : ℝ) := by
      rw [hmean1, Complex.div_natCast_re, Complex.re_sum]
    have hre2 : (u⁻¹ * μχ).re =
        (∑ g : (L ≃ₐ[ℚ] L), (φ (πK g)).re * (u⁻¹ * (χtilde g : ℂ)).re) /
          (Nat.card (L ≃ₐ[ℚ] L) : ℝ) := by
      rw [hprod_eq, Complex.div_natCast_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Complex.mul_re, (hφ_nonneg (πK g)).1, zero_mul, sub_zero]
    rw [hre1, hre2, ← sub_div, div_eq_zero_iff] at hre_diff
    have hnum := hre_diff.resolve_right hcard_ne
    rw [← Finset.sum_sub_distrib] at hnum
    exact (Finset.sum_congr rfl fun g _ ↦ by ring).trans hnum
  have hterm_nonneg : ∀ g ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      0 ≤ (φ (πK g)).re * (1 - (u⁻¹ * (χtilde g : ℂ)).re) := fun g _ ↦
    mul_nonneg (hφ_nonneg (πK g)).2 <| sub_nonneg.mpr <|
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hu_inv_norm, hnorm g, mul_one])
  have h1_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero 1 (Finset.mem_univ 1)
  rw [map_one, map_one, Units.val_one, mul_one] at h1_zero
  have hu_inv_re : (u⁻¹).re = 1 := by
    rcases mul_eq_zero.mp h1_zero with h0 | h0
    · exact absurd h0 hφ1_pos.ne'
    · linarith
  rw [complex_eq_one_of_norm_eq_one_of_re_eq_one hu_inv_norm hu_inv_re, one_mul] at hu_mul
  exact hu_mul.trans hμ_eq_re.symm

/-- Combined characterization under `IsFrobenianPosAtOne`: equality in the triangle bound is
equivalent to pointwise agreement `ρ p * χ p = ρ p` at all but finitely many primes `p`. -/
theorem norm_frobenianMean_mul_dirichletCharacter_eq_iff_cofinite {ρ : ℕ → ℂ}
    (hpos : IsFrobenianPosAtOne ρ)
    (hnonneg : ∀ p : ℕ, p.Prime → (ρ p).im = 0 ∧ 0 ≤ (ρ p).re)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖frobenianMean (fun n ↦ ρ n * χ n)‖ = (frobenianMean ρ).re ↔
      ∀ᶠ p : ℕ in cofinite, p.Prime → ρ p * χ p = ρ p :=
  (frobenianMean_mul_dirichletCharacter_eq_iff_norm_eq hpos hnonneg χ).trans
    (frobenianMean_mul_dirichletCharacter_eq_iff hpos.isFrobenian hnonneg χ)

/-- **Sharpness of phase rigidity when `φ(1) = 0`**: for `ρ(n) = 1_{n ≡ 3 (mod 4)}` and the
non-principal character `χ₄` modulo `4`, `ρ` is Frobenian and non-negative on primes with
`frobenianMean ρ = 1 / 2`, `frobenianMean (fun n ↦ ρ n * χ₄ n) = -(1 / 2)`, and
`‖frobenianMean (fun n ↦ ρ n * χ₄ n)‖ = (frobenianMean ρ).re`, yet
`frobenianMean (fun n ↦ ρ n * χ₄ n) ≠ frobenianMean ρ`. -/
theorem phaseRigidity_sharpness_modFour :
    let ρ : ℕ → ℂ := fun n ↦ if n % 4 = 3 then 1 else 0
    let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    IsFrobenian ρ ∧
    (∀ p : ℕ, p.Prime → (ρ p).im = 0 ∧ 0 ≤ (ρ p).re) ∧
    frobenianMean ρ = 1 / 2 ∧
    frobenianMean (fun n ↦ ρ n * χ₄ n) = -(1 / 2) ∧
    ‖frobenianMean (fun n ↦ ρ n * χ₄ n)‖ = (frobenianMean ρ).re ∧
    frobenianMean (fun n ↦ ρ n * χ₄ n) ≠ frobenianMean ρ := by
  intro ρ χ₄
  have hχ₄_apply : ∀ n : ℕ, χ₄ n = (ZMod.χ₄ n : ℂ) := fun _ ↦ rfl
  have hχ₄_ne_one : χ₄ ≠ 1 := by
    intro h
    have h3 := DFunLike.congr_fun h (3 : ZMod 4)
    have hL : χ₄ (3 : ZMod 4) = -1 := by
      change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1
      norm_num
    have hR : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
      MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
    rw [hL, hR] at h3
    norm_num at h3
  have hcongr : ∀ᶠ p : ℕ in cofinite, p.Prime → ((1 / 2 : ℂ) * (1 - χ₄ p)) = ρ p := by
    filter_upwards [({2} : Finset ℕ).finite_toSet.eventually_cofinite_notMem] with p hp2 hp
    have hne2 : p ≠ 2 := by simpa using hp2
    have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hne2
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
    · have hχ1 : χ₄ p = 1 := by rw [hχ₄_apply, ZMod.χ₄_nat_one_mod_four h1, Int.cast_one]
      have hρ0 : ρ p = 0 := by simp [ρ, h1]
      rw [hχ1, hρ0]
      norm_num
    · have hχ3 : χ₄ p = -1 := by
        rw [hχ₄_apply, ZMod.χ₄_nat_three_mod_four h3, Int.cast_neg, Int.cast_one]
      have hρ1 : ρ p = 1 := by simp [ρ, h3]
      rw [hχ3, hρ1]
      norm_num
  have hfrob_ρ : IsFrobenian ρ :=
    (((IsFrobenian.const 1).sub (IsFrobenian.dirichletCharacter χ₄)).const_mul
      (1 / 2)).congr_cofinite hcongr
  have hnonneg : ∀ p : ℕ, p.Prime → (ρ p).im = 0 ∧ 0 ≤ (ρ p).re := fun p _ ↦ by
    dsimp only [ρ]
    split_ifs <;> simp
  have hmean_ρ : frobenianMean ρ = 1 / 2 := by
    rw [← frobenianMean_congr_cofinite hcongr, frobenianMean_const_mul,
      frobenianMean_sub (IsFrobenian.const 1) (IsFrobenian.dirichletCharacter χ₄),
      frobenianMean_const, frobenianMean_dirichletCharacter_of_ne_one hχ₄_ne_one]
    norm_num
  have htwist_eq : (fun n ↦ ρ n * χ₄ n) = (fun n ↦ -ρ n) := by
    funext n
    dsimp only [ρ]
    split_ifs with h3
    · rw [one_mul, hχ₄_apply, ZMod.χ₄_nat_three_mod_four h3, Int.cast_neg, Int.cast_one]
    · simp
  have hmean_twist : frobenianMean (fun n ↦ ρ n * χ₄ n) = -(1 / 2) := by
    rw [htwist_eq, frobenianMean_neg, hmean_ρ]
  refine ⟨hfrob_ρ, hnonneg, hmean_ρ, hmean_twist, ?_, ?_⟩
  · rw [hmean_twist, hmean_ρ, norm_neg]
    norm_num
  · rw [hmean_twist, hmean_ρ]
    norm_num

/-! ### 4. Weak and strong Frobenian multiplicative functions -/

/-- An arithmetic function `ρ : ℕ → ℂ` is **ε-weak Frobenian multiplicative** (for `0 < ε < 1`) if:
1. `ρ` is multiplicative (`ρ 0 = 0`, `ρ 1 = 1`, `ρ (m * n) = ρ m * ρ n` for coprime `m, n`);
2. its restriction to primes is Frobenian (`IsFrobenian ρ`);
3. `‖ρ n‖ ≤ C * n ^ ε` for all `n ≥ 1` and some constant `C ≥ 0`;
4. `‖ρ (p ^ k)‖ ≤ H ^ k` for all primes `p` and integers `k ≥ 1` for some `H : ℕ`. -/
def IsWeakFrobenianMultiplicative (ε : ℝ) (ρ : ℕ → ℂ) : Prop :=
  0 < ε ∧ ε < 1 ∧
  ρ 0 = 0 ∧ ρ 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → ρ (m * n) = ρ m * ρ n) ∧
  IsFrobenian ρ ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖ρ n‖ ≤ C * (n : ℝ) ^ ε) ∧
  (∃ H : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → ‖ρ (p ^ k)‖ ≤ (H : ℝ) ^ k)

/-- Definitional unfolding of `NumberTheory.IsWeakFrobenianMultiplicative`. -/
theorem isWeakFrobenianMultiplicative_def (ε : ℝ) (ρ : ℕ → ℂ) :
    IsWeakFrobenianMultiplicative ε ρ ↔
      0 < ε ∧ ε < 1 ∧
      ρ 0 = 0 ∧ ρ 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → ρ (m * n) = ρ m * ρ n) ∧
      IsFrobenian ρ ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖ρ n‖ ≤ C * (n : ℝ) ^ ε) ∧
      (∃ H : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → ‖ρ (p ^ k)‖ ≤ (H : ℝ) ^ k) :=
  Iff.rfl

/-- An arithmetic function `ρ : ℕ → ℂ` is **Frobenian multiplicative** if it is `ε`-weak Frobenian
multiplicative for every `ε ∈ (0, 1)`. -/
def IsFrobenianMultiplicative (ρ : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → IsWeakFrobenianMultiplicative ε ρ

/-- Definitional unfolding of `NumberTheory.IsFrobenianMultiplicative`. -/
theorem isFrobenianMultiplicative_def (ρ : ℕ → ℂ) :
    IsFrobenianMultiplicative ρ ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 → IsWeakFrobenianMultiplicative ε ρ :=
  Iff.rfl

namespace IsWeakFrobenianMultiplicative

variable {ε : ℝ} {ρ : ℕ → ℂ}

/-- Extract `0 < ε` from `IsWeakFrobenianMultiplicative ε ρ`. -/
theorem eps_pos (h : IsWeakFrobenianMultiplicative ε ρ) : 0 < ε := h.1

/-- Extract `ε < 1` from `IsWeakFrobenianMultiplicative ε ρ`. -/
theorem eps_lt_one (h : IsWeakFrobenianMultiplicative ε ρ) : ε < 1 := h.2.1

/-- Extract `ρ 0 = 0` from `IsWeakFrobenianMultiplicative ε ρ`. -/
theorem map_zero (h : IsWeakFrobenianMultiplicative ε ρ) : ρ 0 = 0 := h.2.2.1

/-- Extract `ρ 1 = 1` from `IsWeakFrobenianMultiplicative ε ρ`. -/
theorem map_one (h : IsWeakFrobenianMultiplicative ε ρ) : ρ 1 = 1 := h.2.2.2.1

/-- Extract multiplicativity on coprime inputs from `IsWeakFrobenianMultiplicative ε ρ`. -/
theorem map_mul_of_coprime (h : IsWeakFrobenianMultiplicative ε ρ) {m n : ℕ} (hmn : m.Coprime n) :
    ρ (m * n) = ρ m * ρ n :=
  h.2.2.2.2.1 m n hmn

/-- Extract `IsFrobenian ρ` from `IsWeakFrobenianMultiplicative ε ρ`. -/
theorem isFrobenian (h : IsWeakFrobenianMultiplicative ε ρ) : IsFrobenian ρ := h.2.2.2.2.2.1

/-- Extract the polynomial growth bound `‖ρ n‖ ≤ C * n ^ ε` for `n ≥ 1`. -/
theorem exists_poly_bound (h : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖ρ n‖ ≤ C * (n : ℝ) ^ ε :=
  h.2.2.2.2.2.2.1

/-- Extract the prime-power exponential bound `‖ρ (p ^ k)‖ ≤ H ^ k` for `k ≥ 1`. -/
theorem exists_primePow_bound (h : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ H : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → ‖ρ (p ^ k)‖ ≤ (H : ℝ) ^ k :=
  h.2.2.2.2.2.2.2

/-- Every weak Frobenian multiplicative function is represented by a multiplicative
`ArithmeticFunction ℂ`. -/
theorem exists_arithmeticFunction (h : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ f : ArithmeticFunction ℂ, f.IsMultiplicative ∧ ∀ n : ℕ, ρ n = f n :=
  ⟨⟨ρ, h.map_zero⟩, ⟨h.map_one, fun hmn ↦ h.map_mul_of_coprime hmn⟩, fun _ ↦ rfl⟩

/-- Construct `IsWeakFrobenianMultiplicative ε` from a multiplicative `ArithmeticFunction ℂ`. -/
theorem of_arithmeticFunction {f : ArithmeticFunction ℂ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmul : f.IsMultiplicative) (hfrob : IsFrobenian (fun n ↦ f n))
    (hpoly : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ ε)
    (hpow : ∃ H : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → ‖f (p ^ k)‖ ≤ (H : ℝ) ^ k) :
    IsWeakFrobenianMultiplicative ε (fun n ↦ f n) :=
  ⟨hε0, hε1, f.map_zero, hmul.map_one, fun _ _ hmn ↦ hmul.map_mul_of_coprime hmn, hfrob, hpoly,
    hpow⟩

/-- **Pointwise product closure for weak Frobenian multiplicative functions**: if `ρ₁` is
`ε₁`-weak and `ρ₂` is `ε₂`-weak with `ε₁ + ε₂ < 1`, then `fun n ↦ ρ₁ n * ρ₂ n` is
`(ε₁ + ε₂)`-weak Frobenian multiplicative. -/
theorem mul {ε₁ ε₂ : ℝ} {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsWeakFrobenianMultiplicative ε₁ ρ₁)
    (h₂ : IsWeakFrobenianMultiplicative ε₂ ρ₂) (hε : ε₁ + ε₂ < 1) :
    IsWeakFrobenianMultiplicative (ε₁ + ε₂) (fun n ↦ ρ₁ n * ρ₂ n) := by
  obtain ⟨C₁, hC₁, hpoly₁⟩ := h₁.exists_poly_bound
  obtain ⟨C₂, hC₂, hpoly₂⟩ := h₂.exists_poly_bound
  obtain ⟨H₁, hpow₁⟩ := h₁.exists_primePow_bound
  obtain ⟨H₂, hpow₂⟩ := h₂.exists_primePow_bound
  refine ⟨add_pos h₁.eps_pos h₂.eps_pos, hε, ?_, ?_, ?_, h₁.isFrobenian.mul h₂.isFrobenian,
    ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n hn ↦ ?_⟩,
    ⟨H₁ * H₂, fun p hp k hk ↦ ?_⟩⟩
  · dsimp only
    rw [h₁.map_zero, h₂.map_zero, mul_zero]
  · dsimp only
    rw [h₁.map_one, h₂.map_one, mul_one]
  · intro m n hmn
    dsimp only
    rw [h₁.map_mul_of_coprime hmn, h₂.map_mul_of_coprime hmn]
    ring
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    dsimp only
    rw [norm_mul, Real.rpow_add hn_pos]
    calc
      ‖ρ₁ n‖ * ‖ρ₂ n‖ ≤ (C₁ * (n : ℝ) ^ ε₁) * (C₂ * (n : ℝ) ^ ε₂) :=
        mul_le_mul (hpoly₁ n hn) (hpoly₂ n hn) (norm_nonneg _)
          (mul_nonneg hC₁ (Real.rpow_nonneg hn_pos.le _))
      _ = C₁ * C₂ * ((n : ℝ) ^ ε₁ * (n : ℝ) ^ ε₂) := by ring
  · dsimp only
    rw [norm_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul (hpow₁ p hp k hk) (hpow₂ p hp k hk) (norm_nonneg _)
      (pow_nonneg (Nat.cast_nonneg _) _)

/-- **Dirichlet twist closure for weak Frobenian multiplicative functions**: twisting an
`ε`-weak Frobenian multiplicative function by a Dirichlet character of nonzero modulus yields an
`ε`-weak Frobenian multiplicative function. -/
theorem mul_dirichletCharacter (h : IsWeakFrobenianMultiplicative ε ρ) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    IsWeakFrobenianMultiplicative ε (fun n ↦ ρ n * χ n) := by
  obtain ⟨C, hC, hpoly⟩ := h.exists_poly_bound
  obtain ⟨H, hpow⟩ := h.exists_primePow_bound
  refine ⟨h.eps_pos, h.eps_lt_one, ?_, ?_, ?_, h.isFrobenian.mul_dirichletCharacter χ,
    ⟨C, hC, fun n hn ↦ ?_⟩, ⟨H, fun p hp k hk ↦ ?_⟩⟩
  · dsimp only
    rw [h.map_zero, zero_mul]
  · dsimp only
    rw [h.map_one, Nat.cast_one, χ.map_one, mul_one]
  · intro m n hmn
    dsimp only
    rw [h.map_mul_of_coprime hmn, Nat.cast_mul, map_mul]
    ring
  · dsimp only
    calc
      ‖ρ n * χ n‖ = ‖ρ n‖ * ‖χ n‖ := norm_mul _ _
      _ ≤ ‖ρ n‖ * 1 := mul_le_mul_of_nonneg_left (χ.norm_le_one _) (norm_nonneg _)
      _ = ‖ρ n‖ := mul_one _
      _ ≤ C * (n : ℝ) ^ ε := hpoly n hn
  · dsimp only
    calc
      ‖ρ (p ^ k) * χ (p ^ k : ℕ)‖ = ‖ρ (p ^ k)‖ * ‖χ (p ^ k : ℕ)‖ := norm_mul _ _
      _ ≤ ‖ρ (p ^ k)‖ * 1 := mul_le_mul_of_nonneg_left (χ.norm_le_one _) (norm_nonneg _)
      _ = ‖ρ (p ^ k)‖ := mul_one _
      _ ≤ (H : ℝ) ^ k := hpow p hp k hk

end IsWeakFrobenianMultiplicative

namespace IsFrobenianMultiplicative

variable {ρ : ℕ → ℂ}

/-- Specialize a strong Frobenian multiplicative function to any `ε ∈ (0, 1)`. -/
theorem weak (h : IsFrobenianMultiplicative ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsWeakFrobenianMultiplicative ε ρ :=
  h ε hε0 hε1

/-- Extract `ρ 0 = 0` from `IsFrobenianMultiplicative ρ`. -/
theorem map_zero (h : IsFrobenianMultiplicative ρ) : ρ 0 = 0 :=
  (h (1 / 2) (by norm_num) (by norm_num)).map_zero

/-- Extract `ρ 1 = 1` from `IsFrobenianMultiplicative ρ`. -/
theorem map_one (h : IsFrobenianMultiplicative ρ) : ρ 1 = 1 :=
  (h (1 / 2) (by norm_num) (by norm_num)).map_one

/-- Extract multiplicativity on coprime inputs from `IsFrobenianMultiplicative ρ`. -/
theorem map_mul_of_coprime (h : IsFrobenianMultiplicative ρ) {m n : ℕ} (hmn : m.Coprime n) :
    ρ (m * n) = ρ m * ρ n :=
  (h (1 / 2) (by norm_num) (by norm_num)).map_mul_of_coprime hmn

/-- Extract `IsFrobenian ρ` from `IsFrobenianMultiplicative ρ`. -/
theorem isFrobenian (h : IsFrobenianMultiplicative ρ) : IsFrobenian ρ :=
  (h (1 / 2) (by norm_num) (by norm_num)).isFrobenian

/-- Every Frobenian multiplicative function is represented by a multiplicative
`ArithmeticFunction ℂ`. -/
theorem exists_arithmeticFunction (h : IsFrobenianMultiplicative ρ) :
    ∃ f : ArithmeticFunction ℂ, f.IsMultiplicative ∧ ∀ n : ℕ, ρ n = f n :=
  (h (1 / 2) (by norm_num) (by norm_num)).exists_arithmeticFunction

/-- Extract the prime-power exponential bound `‖ρ (p ^ k)‖ ≤ H ^ k` for `k ≥ 1`. -/
theorem exists_primePow_bound (h : IsFrobenianMultiplicative ρ) :
    ∃ H : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → ‖ρ (p ^ k)‖ ≤ (H : ℝ) ^ k :=
  (h (1 / 2) (by norm_num) (by norm_num)).exists_primePow_bound

/-- **Pointwise product closure for strong Frobenian multiplicative functions**. -/
theorem mul {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsFrobenianMultiplicative ρ₁)
    (h₂ : IsFrobenianMultiplicative ρ₂) :
    IsFrobenianMultiplicative (fun n ↦ ρ₁ n * ρ₂ n) := by
  intro ε hε0 hε1
  rw [← add_halves ε]
  exact (h₁ (ε / 2) (by linarith) (by linarith)).mul (h₂ (ε / 2) (by linarith) (by linarith))
    (by linarith)

/-- **Dirichlet twist closure for strong Frobenian multiplicative functions**. -/
theorem mul_dirichletCharacter (h : IsFrobenianMultiplicative ρ) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    IsFrobenianMultiplicative (fun n ↦ ρ n * χ n) :=
  fun ε hε0 hε1 ↦ (h ε hε0 hε1).mul_dirichletCharacter χ

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Squarefree-supported Frobenian multiplicative criterion**: any multiplicative function `ρ`
that vanishes on all higher prime powers (`ρ (p ^ k) = 0` for `k ≥ 2`) and is Frobenian on primes
is a strong Frobenian multiplicative function. -/
theorem of_squarefree_supported (h0 : ρ 0 = 0) (h1 : ρ 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → ρ (m * n) = ρ m * ρ n)
    (hsq : ∀ p k : ℕ, p.Prime → 2 ≤ k → ρ (p ^ k) = 0)
    (hfrob : IsFrobenian ρ) :
    IsFrobenianMultiplicative ρ := by
  classical
  obtain ⟨B, _, hB⟩ := hfrob.exists_norm_prime_le
  let H : ℕ := max 1 (Nat.ceil B)
  have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_max_left 1 (Nat.ceil B)
  have hprime_le : ∀ p : ℕ, p.Prime → ‖ρ p‖ ≤ (H : ℝ) := fun p hp ↦
    (hB p hp).trans ((Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 (Nat.ceil B)))
  have hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → ‖ρ (p ^ k)‖ ≤ (H : ℝ) ^ k := fun p hp k hk ↦ by
    by_cases hk1 : k = 1
    · subst hk1
      simpa using hprime_le p hp
    · rw [hsq p k hp (by omega), norm_zero]
      exact pow_nonneg (by positivity) k
  let f : ArithmeticFunction ℂ := ⟨ρ, h0⟩
  have hfm : f.IsMultiplicative := ⟨h1, fun hmn ↦ hmul _ _ hmn⟩
  intro ε hε0 hε1
  let N₀ : ℕ := Nat.ceil ((H : ℝ) ^ (1 / ε))
  let P : Finset ℕ := (Finset.range (N₀ + 1)).filter Nat.Prime
  let g : ℕ → ℝ := fun p ↦ max 1 ((H : ℝ) / (p : ℝ) ^ ε)
  let C : ℝ := ∏ p ∈ P, g p
  have hg_ge : ∀ p : ℕ, 1 ≤ g p := fun p ↦ le_max_left 1 _
  have hC_ge : 1 ≤ C := Finset.one_le_prod₀ fun p _ ↦ hg_ge p
  refine ⟨hε0, hε1, h0, h1, hmul, hfrob, ⟨C, zero_le_one.trans hC_ge, fun n hn ↦ ?_⟩, ⟨H, hpow⟩⟩
  have hn0 : n ≠ 0 := by omega
  by_cases hsf : Squarefree n
  · have hρn : ρ n = ∏ p ∈ n.primeFactors, ρ p := (hfm.prod_primeFactors hsf).symm
    have hprod_n : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    have hnrpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε := by
      rw [hprod_n, real_finset_prod_rpow _ _ _ fun p _ ↦ Nat.cast_nonneg p]
    have hle_prod : ‖ρ n‖ ≤ (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by
      rw [hρn, norm_prod, hnrpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp'.pos) ε
      calc
        ‖ρ p‖ ≤ (H : ℝ) := hprime_le p hp'
        _ = ((H : ℝ) / (p : ℝ) ^ ε) * (p : ℝ) ^ ε := (div_mul_cancel₀ _ hp_pos.ne').symm
        _ ≤ g p * (p : ℝ) ^ ε := mul_le_mul_of_nonneg_right (le_max_right 1 _) hp_pos.le
    have hprod_le_C : ∏ p ∈ n.primeFactors, g p ≤ C := by
      have hg_one : ∀ p ∈ n.primeFactors, p ∉ P → g p = 1 := fun p hp hnotP ↦ by
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hgt : N₀ < p := by
          by_contra hle
          push Not at hle
          exact hnotP (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp'⟩)
        have hHle : (H : ℝ) ≤ (p : ℝ) ^ ε := by
          have h1 : (H : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast hgt.le)
          have h2 : ((H : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hε0.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one] at h2
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp'.pos) ε
        exact max_eq_left ((div_le_one hp_pos).mpr hHle)
      calc
        ∏ p ∈ n.primeFactors, g p = ∏ p ∈ n.primeFactors ∩ P, g p := by
          refine (Finset.prod_subset Finset.inter_subset_left fun p hp hnotInter ↦ ?_).symm
          exact hg_one p hp fun hP ↦ hnotInter (Finset.mem_inter.mpr ⟨hp, hP⟩)
        _ ≤ ∏ p ∈ P, g p :=
          Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
            (fun p _ ↦ zero_le_one.trans (hg_ge p)) (fun p _ _ ↦ hg_ge p)
    exact hle_prod.trans (mul_le_mul_of_nonneg_right hprod_le_C
      (Real.rpow_nonneg (Nat.cast_nonneg n) ε))
  · have hnotle : ¬ ∀ p : ℕ, n.factorization p ≤ 1 := by
      rwa [← Nat.squarefree_iff_factorization_le_one hn0]
    push Not at hnotle
    obtain ⟨p, hp2⟩ := hnotle
    have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    have hp_prime : p.Prime :=
      Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hmem)
    have hzero : ρ n = 0 := by
      change f n = 0
      rw [hfm.multiplicative_factorization f hn0]
      exact Finset.prod_eq_zero hmem (hsq p (n.factorization p) hp_prime hp2)
    rw [hzero, norm_zero]
    exact mul_nonneg (zero_le_one.trans hC_ge) (Real.rpow_nonneg (Nat.cast_nonneg n) ε)

/-- Squarefree-supported Frobenian multiplicative criterion phrased directly for a multiplicative
`ArithmeticFunction ℂ`. -/
theorem of_arithmeticFunction_squarefree_supported {f : ArithmeticFunction ℂ}
    (hmul : f.IsMultiplicative)
    (hsq : ∀ p k : ℕ, p.Prime → 2 ≤ k → f (p ^ k) = 0)
    (hfrob : IsFrobenian (fun n ↦ f n)) :
    IsFrobenianMultiplicative (fun n ↦ f n) :=
  of_squarefree_supported f.map_zero hmul.map_one (fun _ _ hmn ↦ hmul.map_mul_of_coprime hmn)
    hsq hfrob

end IsFrobenianMultiplicative

end NumberTheory
