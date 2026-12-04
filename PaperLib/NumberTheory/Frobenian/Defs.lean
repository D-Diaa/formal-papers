module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

import TauCeti.Algebra.Group.ConjFinite
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Frobenian Functions, Well-Definedness of the Mean, and Algebra Closure

This module formalizes Serre's prime-level Frobenian functions `ρ : ℕ → ℂ`, their Galois-group
mean `frobenianMean ρ`, Chebotarev well-definedness of the mean across arbitrary Galois witnesses,
and the `ℂ`-algebra closure of Frobenian functions via field composita in `AlgebraicClosure ℚ`.

## Main declarations

* `NumberTheory.IsFrobenian`, `NumberTheory.frobenianMean`: Frobenian functions on primes and
  their Galois-group average.
* `NumberTheory.IsFrobenian.of_galois_conjClasses`, `NumberTheory.IsFrobenian.of_galois`,
  `NumberTheory.IsFrobenian.exists_galois`: ergonomic witness constructors and eliminators over any
  finite Galois extension `L / ℚ`.
* `NumberTheory.galois_mean_eq_galois_mean`, `NumberTheory.frobenianMean_eq_of_galois_conjClasses`,
  `NumberTheory.frobenianMean_eq_of_galois`, `NumberTheory.IsFrobenian.exists_norm_prime_le`,
  `NumberTheory.frobenianMean_im_eq_zero_of_cofinite_im_eq_zero`,
  `NumberTheory.frobenianMean_re_nonneg_of_cofinite_nonneg`: witness-independent mean evaluation,
  uniform prime boundedness, and real/non-negative mean preservation.
* `NumberTheory.IsFrobenian.const`, `NumberTheory.IsFrobenian.congr_cofinite`,
  `NumberTheory.IsFrobenian.add`, `NumberTheory.IsFrobenian.sub`, `NumberTheory.IsFrobenian.neg`,
  `NumberTheory.IsFrobenian.const_mul`, `NumberTheory.IsFrobenian.smul`,
  `NumberTheory.IsFrobenian.conj`, `NumberTheory.IsFrobenian.mul`: `ℂ`-algebra closure and
  linearity of `frobenianMean`.
-/

public section

open Filter IsDedekindDomain
open scoped BigOperators NumberField

namespace NumberTheory

/-! ### 1. Prime-level Frobenian functions and Galois witnesses -/

/-- A function `ρ : ℕ → ℂ` is **Frobenian** if there exist a finite Galois extension `K / ℚ` inside
`AlgebraicClosure ℚ`, a finite set `S` of natural numbers containing all rational primes that
ramify in `K`, and a class function `φ : ConjClasses (K ≃ₐ[ℚ] K) → ℂ` such that
`ρ (Ideal.absNorm 𝔭.asIdeal) = φ C` whenever `Ideal.absNorm 𝔭.asIdeal ∉ S` and `𝔭` has Artin
Frobenius class `C` in `K / ℚ`. -/
def IsFrobenian (ρ : ℕ → ℂ) : Prop :=
  ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (_ : IsGalois ℚ K) (S : Finset ℕ) (φ : ConjClasses (K ≃ₐ[ℚ] K) → ℂ),
    (∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
      𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K → Ideal.absNorm 𝔭.asIdeal ∈ S) ∧
    ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (K ≃ₐ[ℚ] K)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K C →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ C

/-- Definitional unfolding of `NumberTheory.IsFrobenian`. -/
theorem isFrobenian_def (ρ : ℕ → ℂ) :
    IsFrobenian ρ ↔
      ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
        (_ : IsGalois ℚ K) (S : Finset ℕ) (φ : ConjClasses (K ≃ₐ[ℚ] K) → ℂ),
        (∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
          𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K → Ideal.absNorm 𝔭.asIdeal ∈ S) ∧
        ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (K ≃ₐ[ℚ] K)),
          Ideal.absNorm 𝔭.asIdeal ∉ S →
          𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K C →
          ρ (Ideal.absNorm 𝔭.asIdeal) = φ C :=
  Iff.rfl

/-- The **Frobenian mean** `m(ρ)` of `ρ : ℕ → ℂ`, defined as the Galois-group average
`|Gal(K / ℚ)|⁻¹ ∑_{γ ∈ Gal(K / ℚ)} φ([γ])` for a Frobenian witness `(K, S, φ)` when `IsFrobenian ρ`
holds, and `0` otherwise. -/
noncomputable def frobenianMean (ρ : ℕ → ℂ) : ℂ :=
  @dite _ (IsFrobenian ρ) (Classical.propDecidable _)
    (fun h ↦
      let h' := (isFrobenian_def ρ).mp h
      let K := Classical.choose h'
      let _ : NumberField K := Classical.choose (Classical.choose_spec h')
      let _ : IsGalois ℚ K := Classical.choose (Classical.choose_spec (Classical.choose_spec h'))
      let φ := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h'))))
      (∑ γ : (K ≃ₐ[ℚ] K), φ (ConjClasses.mk γ)) / (Nat.card (K ≃ₐ[ℚ] K) : ℂ))
    (fun _ ↦ 0)

/-- Definitional unfolding of `NumberTheory.frobenianMean`. -/
theorem frobenianMean_def (ρ : ℕ → ℂ) :
    frobenianMean ρ =
      @dite _ (IsFrobenian ρ) (Classical.propDecidable _)
        (fun h ↦
          let h' := (isFrobenian_def ρ).mp h
          let K := Classical.choose h'
          let _ : NumberField K := Classical.choose (Classical.choose_spec h')
          let _ : IsGalois ℚ K :=
            Classical.choose (Classical.choose_spec (Classical.choose_spec h'))
          let φ := Classical.choose (Classical.choose_spec
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h'))))
          (∑ γ : (K ≃ₐ[ℚ] K), φ (ConjClasses.mk γ)) / (Nat.card (K ≃ₐ[ℚ] K) : ℂ))
        (fun _ ↦ 0) := by
  unfold frobenianMean
  rfl

@[simp]
theorem frobenianMean_of_not_isFrobenian {ρ : ℕ → ℂ} (h : ¬ IsFrobenian ρ) :
    frobenianMean ρ = 0 := by
  rw [frobenianMean_def, dite_eq_right]
  intro h'
  exact absurd h' h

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

private lemma liftClassFunction {G : Type*} [Group G] (φ : G → ℂ)
    (hφ : ∀ τ γ : G, φ (τ * γ * τ⁻¹) = φ γ) :
    ∃ ψ : ConjClasses G → ℂ, ∀ γ : G, ψ (ConjClasses.mk γ) = φ γ := by
  refine ⟨Quot.lift φ ?_, fun _ ↦ rfl⟩
  intro a b hab
  obtain ⟨c, rfl⟩ := isConj_iff.mp hab
  exact (hφ c a).symm

/-- Embed an arbitrary finite Galois extension `L / ℚ` into `AlgebraicClosure ℚ`. -/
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
  have hGal : IsGalois ℚ K := ⟨⟩
  exact ⟨K, hNF, hGal, ⟨e⟩⟩

/-- Construct `IsFrobenian ρ` from any finite Galois extension `L / ℚ` and function on conjugacy
classes `φ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ` agreeing with `ρ` outside a finite set `S`. -/
theorem IsFrobenian.of_galois_conjClasses {ρ : ℕ → ℂ} (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] (S : Finset ℕ) (φ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (L ≃ₐ[ℚ] L)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ C) :
    IsFrobenian ρ := by
  classical
  obtain ⟨K, hNF, hGal, ⟨e⟩⟩ := exists_intermediateField_algEquiv L
  let S' : Finset ℕ :=
    S ∪ (NumberField.Chebotarev.ramifiedPrimes ℚ K).image (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal)
  let φ' : ConjClasses (K ≃ₐ[ℚ] K) → ℂ :=
    fun C ↦ φ (ConjClasses.map (AlgEquiv.autCongr e.symm).toMonoidHom C)
  refine ⟨K, hNF, hGal, S', φ', ?_, ?_⟩
  · intro 𝔭 h𝔭
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h𝔭)
  · intro 𝔭 C hnotMem hC
    have hnotS : Ideal.absNorm 𝔭.asIdeal ∉ S :=
      fun hS ↦ hnotMem (Finset.mem_union_left _ hS)
    have hCL : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L
        (ConjClasses.map (AlgEquiv.autCongr e.symm).toMonoidHom C) := by
      rwa [NumberField.Chebotarev.frobeniusPrimeSet_map_autCongr C e.symm]
    exact hρ 𝔭 _ hnotS hCL

/-- Construct `IsFrobenian ρ` from any finite Galois extension `L / ℚ` and class function
`φ : (L ≃ₐ[ℚ] L) → ℂ` (`∀ τ γ, φ (τ * γ * τ⁻¹) = φ γ`) agreeing with `ρ` outside a finite set `S`.
-/
theorem IsFrobenian.of_galois {ρ : ℕ → ℂ} (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (S : Finset ℕ) (φ : (L ≃ₐ[ℚ] L) → ℂ) (hφ : ∀ τ γ : L ≃ₐ[ℚ] L, φ (τ * γ * τ⁻¹) = φ γ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : L ≃ₐ[ℚ] L),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk γ) →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ γ) :
    IsFrobenian ρ := by
  obtain ⟨ψ, hψ⟩ := liftClassFunction φ hφ
  refine IsFrobenian.of_galois_conjClasses L S ψ fun 𝔭 C hS hC ↦ ?_
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective C
  rw [hψ]
  exact hρ 𝔭 γ hS hC

/-- Eliminate `IsFrobenian ρ` into a Galois subfield `K` of `AlgebraicClosure ℚ`, a finite set `S`
containing all ramified primes of `K / ℚ`, and a class function `φ : (K ≃ₐ[ℚ] K) → ℂ`. -/
theorem IsFrobenian.exists_galois {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (_ : IsGalois ℚ K)
      (S : Finset ℕ) (φ : (K ≃ₐ[ℚ] K) → ℂ),
      (∀ τ γ : K ≃ₐ[ℚ] K, φ (τ * γ * τ⁻¹) = φ γ) ∧
      (∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
        𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes ℚ K → Ideal.absNorm 𝔭.asIdeal ∈ S) ∧
      ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : K ≃ₐ[ℚ] K),
        Ideal.absNorm 𝔭.asIdeal ∉ S →
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk γ) →
        ρ (Ideal.absNorm 𝔭.asIdeal) = φ γ := by
  obtain ⟨K, hNF, hGal, S, ψ, hram, hψ⟩ := hρ
  refine ⟨K, hNF, hGal, S, fun γ ↦ ψ (ConjClasses.mk γ), ?_, hram, fun 𝔭 γ hS hγ ↦ hψ 𝔭 _ hS hγ⟩
  intro τ γ
  exact congrArg ψ (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨τ, rfl⟩)).symm

/-! ### 2. Well-definedness and basic properties of the Frobenian mean -/

private lemma sum_comp_div_card_of_surjective {G Γ : Type*} [Group G] [Fintype G] [Group Γ]
    [Fintype Γ] (π : G →* Γ) (hπ : Function.Surjective π) (f : Γ → ℂ) :
    (∑ g : G, f (π g)) / (Nat.card G : ℂ) = (∑ γ : Γ, f γ) / (Nat.card Γ : ℂ) := by
  classical
  have hfiber : ∀ γ : Γ,
      (Finset.univ.filter (fun g : G ↦ π g = γ)).card =
        (Finset.univ.filter (fun g : G ↦ π g = 1)).card := by
    intro γ
    obtain ⟨g₀, rfl⟩ := hπ γ
    refine Finset.card_bij (fun k _ ↦ g₀⁻¹ * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [map_mul, map_inv, hk, inv_mul_cancel]
    · intro k₁ _ k₂ _ heq
      exact mul_left_cancel heq
    · intro k hk
      refine ⟨g₀ * k, ?_, inv_mul_cancel_left g₀ k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [map_mul, hk, mul_one]
  set m : ℕ := (Finset.univ.filter (fun g : G ↦ π g = 1)).card
  have hsum_eq : ∑ g : G, f (π g) = (m : ℂ) * ∑ γ : Γ, f γ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hconst : ∑ x ∈ Finset.univ.filter (fun g : G ↦ π g = γ), f (π x) =
        ∑ _x ∈ Finset.univ.filter (fun g : G ↦ π g = γ), f γ :=
      Finset.sum_congr rfl fun x hx ↦ congrArg f (Finset.mem_filter.mp hx).2
    rw [hconst, Finset.sum_const, hfiber γ, nsmul_eq_mul]
  have hcardG : (Nat.card G : ℂ) = (m : ℂ) * (Nat.card Γ : ℂ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h1, Nat.cast_mul, mul_comm]
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨1, by simp [map_one]⟩
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [hsum_eq, hcardG, mul_div_mul_left _ _ hm_ne]

private lemma intermediateField_sup_numberField_isGalois
    (K₁ K₂ : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K₁] [IsGalois ℚ K₁]
    [NumberField K₂] [IsGalois ℚ K₂] :
    NumberField ↥(K₁ ⊔ K₂) ∧ IsGalois ℚ ↥(K₁ ⊔ K₂) := by
  have hfin : FiniteDimensional ℚ ↥(K₁ ⊔ K₂) :=
    IntermediateField.finiteDimensional_sup K₁ K₂
  have hNF : NumberField ↥(K₁ ⊔ K₂) :=
    { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have _ : Normal ℚ ↥(K₁ ⊔ K₂) := IntermediateField.normal_sup ℚ (AlgebraicClosure ℚ) K₁ K₂
  have _ : Algebra.IsSeparable ℚ ↥(K₁ ⊔ K₂) := Algebra.IsSeparable.of_integral ℚ ↥(K₁ ⊔ K₂)
  exact ⟨hNF, ⟨⟩⟩

/-- **Witness-independence of Galois-group averages**: if `(L₁ / ℚ, S₁, φ₁)` and `(L₂ / ℚ, S₂, φ₂)`
witness functions `ρ₁` and `ρ₂` that agree at all but finitely many primes, then the Galois averages
of `φ₁` and `φ₂` are equal. -/
theorem galois_mean_eq_galois_mean {ρ₁ ρ₂ : ℕ → ℂ}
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
    (∑ γ₁ : (L₁ ≃ₐ[ℚ] L₁), φ₁ (ConjClasses.mk γ₁)) / (Nat.card (L₁ ≃ₐ[ℚ] L₁) : ℂ) =
      (∑ γ₂ : (L₂ ≃ₐ[ℚ] L₂), φ₂ (ConjClasses.mk γ₂)) / (Nat.card (L₂ ≃ₐ[ℚ] L₂) : ℂ) := by
  classical
  obtain ⟨K₁, hNF₁, hGal₁, ⟨e₁⟩⟩ := exists_intermediateField_algEquiv L₁
  obtain ⟨K₂, hNF₂, hGal₂, ⟨e₂⟩⟩ := exists_intermediateField_algEquiv L₂
  let ψ₁ : ConjClasses (K₁ ≃ₐ[ℚ] K₁) → ℂ :=
    fun C ↦ φ₁ (ConjClasses.map (AlgEquiv.autCongr e₁.symm).toMonoidHom C)
  let ψ₂ : ConjClasses (K₂ ≃ₐ[ℚ] K₂) → ℂ :=
    fun C ↦ φ₂ (ConjClasses.map (AlgEquiv.autCongr e₂.symm).toMonoidHom C)
  have havg₁ :
      (∑ γ₁ : (L₁ ≃ₐ[ℚ] L₁), φ₁ (ConjClasses.mk γ₁)) / (Nat.card (L₁ ≃ₐ[ℚ] L₁) : ℂ) =
        (∑ σ₁ : (K₁ ≃ₐ[ℚ] K₁), ψ₁ (ConjClasses.mk σ₁)) / (Nat.card (K₁ ≃ₐ[ℚ] K₁) : ℂ) := by
    simpa only [ψ₁, ConjClasses.map_mk] using
      (sum_comp_div_card_of_surjective (AlgEquiv.autCongr e₁.symm).toMonoidHom
        (AlgEquiv.autCongr e₁.symm).surjective (fun γ₁ ↦ φ₁ (ConjClasses.mk γ₁))).symm
  have havg₂ :
      (∑ γ₂ : (L₂ ≃ₐ[ℚ] L₂), φ₂ (ConjClasses.mk γ₂)) / (Nat.card (L₂ ≃ₐ[ℚ] L₂) : ℂ) =
        (∑ σ₂ : (K₂ ≃ₐ[ℚ] K₂), ψ₂ (ConjClasses.mk σ₂)) / (Nat.card (K₂ ≃ₐ[ℚ] K₂) : ℂ) := by
    simpa only [ψ₂, ConjClasses.map_mk] using
      (sum_comp_div_card_of_surjective (AlgEquiv.autCongr e₂.symm).toMonoidHom
        (AlgEquiv.autCongr e₂.symm).surjective (fun γ₂ ↦ φ₂ (ConjClasses.mk γ₂))).symm
  rw [havg₁, havg₂]
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := K₁ ⊔ K₂
  obtain ⟨hNFM, hGalM⟩ := intermediateField_sup_numberField_isGalois K₁ K₂
  let _ : Algebra K₁ M := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₁ M :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IntermediateField.inclusion le_sup_left).commutes r).symm
  let _ : Algebra K₂ M := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₂ M :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IntermediateField.inclusion le_sup_right).commutes r).symm
  let π₁ : (M ≃ₐ[ℚ] M) →* (K₁ ≃ₐ[ℚ] K₁) := AlgEquiv.restrictNormalHom K₁
  let π₂ : (M ≃ₐ[ℚ] M) →* (K₂ ≃ₐ[ℚ] K₂) := AlgEquiv.restrictNormalHom K₂
  have hsurj₁ : Function.Surjective π₁ := AlgEquiv.restrictNormalHom_surjective M
  have hsurj₂ : Function.Surjective π₂ := AlgEquiv.restrictNormalHom_surjective M
  rw [← sum_comp_div_card_of_surjective π₁ hsurj₁ (fun σ₁ ↦ ψ₁ (ConjClasses.mk σ₁)),
    ← sum_comp_div_card_of_surjective π₂ hsurj₂ (fun σ₂ ↦ ψ₂ (ConjClasses.mk σ₂))]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hbad_nat : ({p : ℕ | p ∈ S₁ ∨ p ∈ S₂ ∨ (p.Prime ∧ ρ₁ p ≠ ρ₂ p)}).Finite := by
    have hdiff : {p : ℕ | p.Prime ∧ ρ₁ p ≠ ρ₂ p}.Finite := by
      simpa only [eventually_cofinite, not_imp] using hcongr
    refine (S₁.finite_toSet.union (S₂.finite_toSet.union hdiff)).subset fun p hp ↦ ?_
    rcases hp with hp₁ | hp₂ | hp₃
    · exact Or.inl hp₁
    · exact Or.inr (Or.inl hp₂)
    · exact Or.inr (Or.inr hp₃)
  have hbad_spec :
      ({𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Ideal.absNorm 𝔭.asIdeal ∈ S₁ ∨ Ideal.absNorm 𝔭.asIdeal ∈ S₂ ∨
          ((Ideal.absNorm 𝔭.asIdeal).Prime ∧
            ρ₁ (Ideal.absNorm 𝔭.asIdeal) ≠ ρ₂ (Ideal.absNorm 𝔭.asIdeal))}).Finite :=
    hbad_nat.preimage absNorm_asIdeal_injective.injOn
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ M (ConjClasses.mk g)
  obtain ⟨𝔭, h𝔭M, h𝔭good⟩ := (hinf.sdiff hbad_spec).nonempty
  simp only [Set.mem_ofPred_eq, not_or, not_and, not_not] at h𝔭good
  obtain ⟨hnotS₁, hnotS₂, heqp⟩ := h𝔭good
  have h𝔭K₁ : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K₁ (ConjClasses.mk (π₁ g)) := by
    simpa only [ConjClasses.map_mk] using
      NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := K₁)
        (ConjClasses.mk g) h𝔭M
  have h𝔭K₂ : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K₂ (ConjClasses.mk (π₂ g)) := by
    simpa only [ConjClasses.map_mk] using
      NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := K₂)
        (ConjClasses.mk g) h𝔭M
  have h𝔭L₁ : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L₁
      (ConjClasses.map (AlgEquiv.autCongr e₁.symm).toMonoidHom (ConjClasses.mk (π₁ g))) := by
    rwa [NumberField.Chebotarev.frobeniusPrimeSet_map_autCongr _ e₁.symm]
  have h𝔭L₂ : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L₂
      (ConjClasses.map (AlgEquiv.autCongr e₂.symm).toMonoidHom (ConjClasses.mk (π₂ g))) := by
    rwa [NumberField.Chebotarev.frobeniusPrimeSet_map_autCongr _ e₂.symm]
  calc
    ψ₁ (ConjClasses.mk (π₁ g)) = ρ₁ (Ideal.absNorm 𝔭.asIdeal) := (hρ₁ 𝔭 _ hnotS₁ h𝔭L₁).symm
    _ = ρ₂ (Ideal.absNorm 𝔭.asIdeal) := heqp (absNorm_asIdeal_prime 𝔭)
    _ = ψ₂ (ConjClasses.mk (π₂ g)) := hρ₂ 𝔭 _ hnotS₂ h𝔭L₂

/-- Evaluate `frobenianMean ρ` using any finite Galois extension `L / ℚ` and function on conjugacy
classes `φ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ` witnessing `ρ`. -/
theorem frobenianMean_eq_of_galois_conjClasses {ρ : ℕ → ℂ} (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] (S : Finset ℕ) (φ : ConjClasses (L ≃ₐ[ℚ] L) → ℂ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (L ≃ₐ[ℚ] L)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ C) :
    frobenianMean ρ =
      (∑ γ : (L ≃ₐ[ℚ] L), φ (ConjClasses.mk γ)) / (Nat.card (L ≃ₐ[ℚ] L) : ℂ) := by
  classical
  have hfrob : IsFrobenian ρ := IsFrobenian.of_galois_conjClasses L S φ hρ
  rw [frobenianMean_def, dite_eq_left]
  swap
  · exact hfrob
  let h' := (isFrobenian_def ρ).mp hfrob
  let K₀ := Classical.choose h'
  let _ : NumberField K₀ := Classical.choose (Classical.choose_spec h')
  let _ : IsGalois ℚ K₀ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec h'))
  let S₀ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h')))
  let φ₀ := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h'))))
  have hφ₀ := (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h'))))).2
  exact galois_mean_eq_galois_mean (Filter.Eventually.of_forall fun _ _ ↦ rfl)
    K₀ S₀ φ₀ hφ₀ L S φ hρ

/-- **Witness-independent evaluation of the Frobenian mean**: for any finite Galois extension
`L / ℚ`, finite exceptional set `S`, and class function `φ : (L ≃ₐ[ℚ] L) → ℂ` witnessing `ρ`,
`frobenianMean ρ` equals the group average `(∑ γ, φ γ) / |Gal(L / ℚ)|`. -/
theorem frobenianMean_eq_of_galois {ρ : ℕ → ℂ} (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (S : Finset ℕ) (φ : (L ≃ₐ[ℚ] L) → ℂ) (hφ : ∀ τ γ : L ≃ₐ[ℚ] L, φ (τ * γ * τ⁻¹) = φ γ)
    (hρ : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (γ : L ≃ₐ[ℚ] L),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk γ) →
      ρ (Ideal.absNorm 𝔭.asIdeal) = φ γ) :
    frobenianMean ρ = (∑ γ : (L ≃ₐ[ℚ] L), φ γ) / (Nat.card (L ≃ₐ[ℚ] L) : ℂ) := by
  obtain ⟨ψ, hψ⟩ := liftClassFunction φ hφ
  have h := frobenianMean_eq_of_galois_conjClasses L S ψ fun 𝔭 C hS hC ↦ by
    obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective C
    rw [hψ]
    exact hρ 𝔭 γ hS hC
  simpa only [hψ] using h

private lemma exists_prime_notMem_and_frobenius {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (E : Set ℕ) (hE : E.Finite) (C : ConjClasses (L ≃ₐ[ℚ] L)) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm 𝔭.asIdeal ∉ E ∧ 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C := by
  have hbad : {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ E}.Finite :=
    hE.preimage absNorm_asIdeal_injective.injOn
  obtain ⟨𝔭, hC, hnotE⟩ :=
    ((NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L C).sdiff hbad).nonempty
  exact ⟨𝔭, hnotE, hC⟩

/-- Every Frobenian function is uniformly bounded on prime numbers. -/
theorem IsFrobenian.exists_norm_prime_le {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, p.Prime → ‖ρ p‖ ≤ B := by
  classical
  obtain ⟨K, _, _, S, φ, hram, hφ⟩ := hρ
  let B₁ : ℝ := ∑ γ : (K ≃ₐ[ℚ] K), ‖φ (ConjClasses.mk γ)‖
  let B₂ : ℝ := ∑ n ∈ S, ‖ρ n‖
  have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun p hp ↦ ?_⟩
  by_cases hpS : p ∈ S
  · have hle : ‖ρ p‖ ≤ B₂ :=
      Finset.single_le_sum (f := fun n ↦ ‖ρ n‖) (fun _ _ ↦ norm_nonneg _) hpS
    linarith
  · obtain ⟨𝔭, h𝔭p⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    have hnotS : Ideal.absNorm 𝔭.asIdeal ∉ S := h𝔭p.symm ▸ hpS
    have hunr : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ K :=
      fun hr ↦ hnotS (hram 𝔭 hr)
    obtain ⟨C, hC, -⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hunr
    obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective C
    have heq : ρ p = φ (ConjClasses.mk γ) := h𝔭p ▸ hφ 𝔭 (ConjClasses.mk γ) hnotS hC
    have hle : ‖φ (ConjClasses.mk γ)‖ ≤ B₁ :=
      Finset.single_le_sum (f := fun σ : (K ≃ₐ[ℚ] K) ↦ ‖φ (ConjClasses.mk σ)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ γ)
    rw [heq]
    linarith

/-- If a Frobenian function `ρ` is real-valued at all but finitely many primes, then its Frobenian
mean `frobenianMean ρ` has zero imaginary part. -/
theorem frobenianMean_im_eq_zero_of_cofinite_im_eq_zero {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ)
    (him : ∀ᶠ p in cofinite, p.Prime → (ρ p).im = 0) :
    (frobenianMean ρ).im = 0 := by
  classical
  obtain ⟨K, _, _, S, φ, _, hφ⟩ := hρ
  rw [frobenianMean_eq_of_galois_conjClasses K S φ hφ]
  have hbad : {p : ℕ | p ∈ S ∨ (p.Prime ∧ (ρ p).im ≠ 0)}.Finite := by
    have hd : {p : ℕ | p.Prime ∧ (ρ p).im ≠ 0}.Finite := by
      simpa only [eventually_cofinite, not_imp] using him
    exact (S.finite_toSet.union hd).subset fun p hp ↦ hp
  have hφ_im : ∀ γ : (K ≃ₐ[ℚ] K), (φ (ConjClasses.mk γ)).im = 0 := by
    intro γ
    obtain ⟨𝔭, hnotE, hC⟩ := exists_prime_notMem_and_frobenius _ hbad (ConjClasses.mk γ)
    simp only [Set.mem_ofPred_eq, not_or, not_and, not_not] at hnotE
    rw [← hφ 𝔭 _ hnotE.1 hC]
    exact hnotE.2 (absNorm_asIdeal_prime 𝔭)
  rw [Complex.div_natCast_im, Complex.im_sum]
  simp [hφ_im]

/-- If a Frobenian function `ρ` has non-negative real part at all but finitely many primes, then
`0 ≤ (frobenianMean ρ).re`. -/
theorem frobenianMean_re_nonneg_of_cofinite_nonneg {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ)
    (hre : ∀ᶠ p in cofinite, p.Prime → 0 ≤ (ρ p).re) :
    0 ≤ (frobenianMean ρ).re := by
  classical
  obtain ⟨K, _, _, S, φ, _, hφ⟩ := hρ
  rw [frobenianMean_eq_of_galois_conjClasses K S φ hφ]
  have hbad : {p : ℕ | p ∈ S ∨ (p.Prime ∧ ¬ 0 ≤ (ρ p).re)}.Finite := by
    have hd : {p : ℕ | p.Prime ∧ ¬ 0 ≤ (ρ p).re}.Finite := by
      simpa only [eventually_cofinite, not_imp] using hre
    exact (S.finite_toSet.union hd).subset fun p hp ↦ hp
  have hφ_re : ∀ γ : (K ≃ₐ[ℚ] K), 0 ≤ (φ (ConjClasses.mk γ)).re := by
    intro γ
    obtain ⟨𝔭, hnotE, hC⟩ := exists_prime_notMem_and_frobenius _ hbad (ConjClasses.mk γ)
    simp only [Set.mem_ofPred_eq, not_or, not_and, not_not] at hnotE
    rw [← hφ 𝔭 _ hnotE.1 hC]
    exact hnotE.2 (absNorm_asIdeal_prime 𝔭)
  rw [Complex.div_natCast_re, Complex.re_sum]
  exact div_nonneg (Finset.sum_nonneg fun γ _ ↦ hφ_re γ) (Nat.cast_nonneg _)

/-! ### 3. Algebra closure of Frobenian functions and linearity of the mean -/

/-- Every constant function `fun _ ↦ c` is Frobenian (witnessed by `K = ℚ`). -/
theorem IsFrobenian.const (c : ℂ) : IsFrobenian (fun _ ↦ c) :=
  IsFrobenian.of_galois ℚ ∅ (fun _ ↦ c) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

@[simp]
theorem frobenianMean_const (c : ℂ) : frobenianMean (fun _ ↦ c) = c := by
  rw [frobenianMean_eq_of_galois ℚ ∅ (fun _ ↦ c) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)]
  have hcard1 : Nat.card (ℚ ≃ₐ[ℚ] ℚ) = 1 := by
    rw [IsGalois.card_aut_eq_finrank, Module.finrank_self]
  have hcard2 : Fintype.card (ℚ ≃ₐ[ℚ] ℚ) = 1 := by
    rwa [← Nat.card_eq_fintype_card]
  rw [Finset.sum_const, Finset.card_univ, hcard2, hcard1]
  simp

/-- Any function agreeing with a Frobenian function at all but finitely many primes is Frobenian. -/
theorem IsFrobenian.congr_cofinite {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsFrobenian ρ₁)
    (h : ∀ᶠ p in cofinite, p.Prime → ρ₁ p = ρ₂ p) :
    IsFrobenian ρ₂ := by
  classical
  obtain ⟨K, hNF, hGal, S, φ, hram, hφ⟩ := h₁
  have hdiff : {p : ℕ | p.Prime ∧ ρ₁ p ≠ ρ₂ p}.Finite := by
    simpa only [eventually_cofinite, not_imp] using h
  refine ⟨K, hNF, hGal, S ∪ hdiff.toFinset, φ, ?_, ?_⟩
  · intro 𝔭 hr
    exact Finset.mem_union_left _ (hram 𝔭 hr)
  · intro 𝔭 C hnotMem hC
    have hnotS : Ideal.absNorm 𝔭.asIdeal ∉ S :=
      fun hS ↦ hnotMem (Finset.mem_union_left _ hS)
    have hnotDiff : Ideal.absNorm 𝔭.asIdeal ∉ hdiff.toFinset :=
      fun hD ↦ hnotMem (Finset.mem_union_right _ hD)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and, not_not] at hnotDiff
    rw [← hnotDiff (absNorm_asIdeal_prime 𝔭)]
    exact hφ 𝔭 C hnotS hC

/-- Functions agreeing at all but finitely many primes have the same Frobenian mean. -/
theorem frobenianMean_congr_cofinite {ρ₁ ρ₂ : ℕ → ℂ}
    (h : ∀ᶠ p in cofinite, p.Prime → ρ₁ p = ρ₂ p) :
    frobenianMean ρ₁ = frobenianMean ρ₂ := by
  by_cases h₁ : IsFrobenian ρ₁
  · have h₂ : IsFrobenian ρ₂ := h₁.congr_cofinite h
    obtain ⟨K₁, _, _, S₁, φ₁, _, hφ₁⟩ := h₁
    obtain ⟨K₂, _, _, S₂, φ₂, _, hφ₂⟩ := h₂
    rw [frobenianMean_eq_of_galois_conjClasses K₁ S₁ φ₁ hφ₁,
      frobenianMean_eq_of_galois_conjClasses K₂ S₂ φ₂ hφ₂]
    exact galois_mean_eq_galois_mean h K₁ S₁ φ₁ hφ₁ K₂ S₂ φ₂ hφ₂
  · have h₂ : ¬ IsFrobenian ρ₂ := fun h₂ ↦
      h₁ (h₂.congr_cofinite (h.mono fun p hp hpr ↦ (hp hpr).symm))
    rw [frobenianMean_of_not_isFrobenian h₁, frobenianMean_of_not_isFrobenian h₂]

private lemma exists_compositum_witness {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsFrobenian ρ₁)
    (h₂ : IsFrobenian ρ₂) :
    ∃ (M : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField M) (_ : IsGalois ℚ M)
      (S : Finset ℕ) (ψ₁ ψ₂ : ConjClasses (M ≃ₐ[ℚ] M) → ℂ),
      (∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (M ≃ₐ[ℚ] M)),
        Ideal.absNorm 𝔭.asIdeal ∉ S →
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ M C →
        ρ₁ (Ideal.absNorm 𝔭.asIdeal) = ψ₁ C) ∧
      (∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (M ≃ₐ[ℚ] M)),
        Ideal.absNorm 𝔭.asIdeal ∉ S →
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ M C →
        ρ₂ (Ideal.absNorm 𝔭.asIdeal) = ψ₂ C) := by
  classical
  obtain ⟨K₁, _, _, S₁, φ₁, _, hφ₁⟩ := h₁
  obtain ⟨K₂, _, _, S₂, φ₂, _, hφ₂⟩ := h₂
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := K₁ ⊔ K₂
  obtain ⟨hNFM, hGalM⟩ := intermediateField_sup_numberField_isGalois K₁ K₂
  let _ : Algebra K₁ M := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₁ M :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IntermediateField.inclusion le_sup_left).commutes r).symm
  let _ : Algebra K₂ M := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₂ M :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IntermediateField.inclusion le_sup_right).commutes r).symm
  let π₁ : (M ≃ₐ[ℚ] M) →* (K₁ ≃ₐ[ℚ] K₁) := AlgEquiv.restrictNormalHom K₁
  let π₂ : (M ≃ₐ[ℚ] M) →* (K₂ ≃ₐ[ℚ] K₂) := AlgEquiv.restrictNormalHom K₂
  refine ⟨M, hNFM, hGalM, S₁ ∪ S₂, fun C ↦ φ₁ (ConjClasses.map π₁ C),
    fun C ↦ φ₂ (ConjClasses.map π₂ C), ?_, ?_⟩
  · intro 𝔭 C hS hC
    exact hφ₁ 𝔭 _ (fun h ↦ hS (Finset.mem_union_left _ h))
      (NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := K₁) C hC)
  · intro 𝔭 C hS hC
    exact hφ₂ 𝔭 _ (fun h ↦ hS (Finset.mem_union_right _ h))
      (NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := K₂) C hC)

/-- Pointwise sums of Frobenian functions are Frobenian. -/
theorem IsFrobenian.add {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsFrobenian ρ₁) (h₂ : IsFrobenian ρ₂) :
    IsFrobenian (fun n ↦ ρ₁ n + ρ₂ n) := by
  obtain ⟨M, _, _, S, ψ₁, ψ₂, hψ₁, hψ₂⟩ := exists_compositum_witness h₁ h₂
  refine IsFrobenian.of_galois_conjClasses M S (fun C ↦ ψ₁ C + ψ₂ C) fun 𝔭 C hS hC ↦ ?_
  rw [hψ₁ 𝔭 C hS hC, hψ₂ 𝔭 C hS hC]

/-- Pointwise products of Frobenian functions are Frobenian. -/
theorem IsFrobenian.mul {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsFrobenian ρ₁) (h₂ : IsFrobenian ρ₂) :
    IsFrobenian (fun n ↦ ρ₁ n * ρ₂ n) := by
  obtain ⟨M, _, _, S, ψ₁, ψ₂, hψ₁, hψ₂⟩ := exists_compositum_witness h₁ h₂
  refine IsFrobenian.of_galois_conjClasses M S (fun C ↦ ψ₁ C * ψ₂ C) fun 𝔭 C hS hC ↦ ?_
  rw [hψ₁ 𝔭 C hS hC, hψ₂ 𝔭 C hS hC]

/-- Scalar multiples `fun n ↦ c * ρ n` of a Frobenian function are Frobenian. -/
theorem IsFrobenian.const_mul {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) (c : ℂ) :
    IsFrobenian (fun n ↦ c * ρ n) :=
  (IsFrobenian.const c).mul hρ

/-- Scalar multiples `c • ρ` of a Frobenian function are Frobenian. -/
theorem IsFrobenian.smul {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) (c : ℂ) :
    IsFrobenian (c • ρ) :=
  hρ.const_mul c

/-- The pointwise negation of a Frobenian function is Frobenian. -/
theorem IsFrobenian.neg {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    IsFrobenian (fun n ↦ -ρ n) := by
  simpa only [neg_one_mul] using hρ.const_mul (-1)

/-- Pointwise differences of Frobenian functions are Frobenian. -/
theorem IsFrobenian.sub {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsFrobenian ρ₁) (h₂ : IsFrobenian ρ₂) :
    IsFrobenian (fun n ↦ ρ₁ n - ρ₂ n) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- The pointwise complex conjugate of a Frobenian function is Frobenian. -/
theorem IsFrobenian.conj {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    IsFrobenian (fun n ↦ starRingEnd ℂ (ρ n)) := by
  obtain ⟨K, hNF, hGal, S, φ, hram, hφ⟩ := hρ
  refine ⟨K, hNF, hGal, S, fun C ↦ starRingEnd ℂ (φ C), hram, fun 𝔭 C hS hC ↦ ?_⟩
  exact congrArg (starRingEnd ℂ) (hφ 𝔭 C hS hC)

/-- Linearity of `frobenianMean` under pointwise addition of Frobenian functions. -/
theorem frobenianMean_add {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsFrobenian ρ₁) (h₂ : IsFrobenian ρ₂) :
    frobenianMean (fun n ↦ ρ₁ n + ρ₂ n) = frobenianMean ρ₁ + frobenianMean ρ₂ := by
  classical
  obtain ⟨M, _, _, S, ψ₁, ψ₂, hψ₁, hψ₂⟩ := exists_compositum_witness h₁ h₂
  have hsum : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (M ≃ₐ[ℚ] M)),
      Ideal.absNorm 𝔭.asIdeal ∉ S →
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ M C →
      ρ₁ (Ideal.absNorm 𝔭.asIdeal) + ρ₂ (Ideal.absNorm 𝔭.asIdeal) = ψ₁ C + ψ₂ C :=
    fun 𝔭 C hS hC ↦ by rw [hψ₁ 𝔭 C hS hC, hψ₂ 𝔭 C hS hC]
  rw [frobenianMean_eq_of_galois_conjClasses M S (fun C ↦ ψ₁ C + ψ₂ C) hsum,
    frobenianMean_eq_of_galois_conjClasses M S ψ₁ hψ₁,
    frobenianMean_eq_of_galois_conjClasses M S ψ₂ hψ₂, Finset.sum_add_distrib, add_div]

/-- Homogeneity of `frobenianMean` under constant multiplication. -/
theorem frobenianMean_const_mul (c : ℂ) (ρ : ℕ → ℂ) :
    frobenianMean (fun n ↦ c * ρ n) = c * frobenianMean ρ := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hρ : IsFrobenian ρ
    · obtain ⟨K, _, _, S, φ, _, hφ⟩ := hρ
      have hcmul : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (K ≃ₐ[ℚ] K)),
          Ideal.absNorm 𝔭.asIdeal ∉ S →
          𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K C →
          c * ρ (Ideal.absNorm 𝔭.asIdeal) = c * φ C :=
        fun 𝔭 C hS hC ↦ by rw [hφ 𝔭 C hS hC]
      rw [frobenianMean_eq_of_galois_conjClasses K S (fun C ↦ c * φ C) hcmul,
        frobenianMean_eq_of_galois_conjClasses K S φ hφ, ← Finset.mul_sum, mul_div_assoc]
    · have hnc : ¬ IsFrobenian (fun n ↦ c * ρ n) := fun h ↦ by
        have h' := h.const_mul c⁻¹
        have heq : (fun n ↦ c⁻¹ * (c * ρ n)) = ρ := by
          ext n
          exact inv_mul_cancel_left₀ hc (ρ n)
        exact hρ (heq ▸ h')
      rw [frobenianMean_of_not_isFrobenian hnc, frobenianMean_of_not_isFrobenian hρ, mul_zero]

/-- Homogeneity of `frobenianMean` under `ℂ`-scalar multiplication. -/
theorem frobenianMean_smul (c : ℂ) (ρ : ℕ → ℂ) :
    frobenianMean (c • ρ) = c * frobenianMean ρ :=
  frobenianMean_const_mul c ρ

/-- Negation commutes with `frobenianMean`. -/
theorem frobenianMean_neg (ρ : ℕ → ℂ) :
    frobenianMean (fun n ↦ -ρ n) = -frobenianMean ρ := by
  simpa only [neg_one_mul] using frobenianMean_const_mul (-1) ρ

/-- Linearity of `frobenianMean` under pointwise subtraction of Frobenian functions. -/
theorem frobenianMean_sub {ρ₁ ρ₂ : ℕ → ℂ} (h₁ : IsFrobenian ρ₁) (h₂ : IsFrobenian ρ₂) :
    frobenianMean (fun n ↦ ρ₁ n - ρ₂ n) = frobenianMean ρ₁ - frobenianMean ρ₂ := by
  simpa only [sub_eq_add_neg, frobenianMean_neg] using frobenianMean_add h₁ h₂.neg

/-- Complex conjugation commutes with `frobenianMean`. -/
theorem frobenianMean_conj (ρ : ℕ → ℂ) :
    frobenianMean (fun n ↦ starRingEnd ℂ (ρ n)) = starRingEnd ℂ (frobenianMean ρ) := by
  classical
  by_cases hρ : IsFrobenian ρ
  · obtain ⟨K, _, _, S, φ, _, hφ⟩ := hρ
    have hconj : ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (C : ConjClasses (K ≃ₐ[ℚ] K)),
        Ideal.absNorm 𝔭.asIdeal ∉ S →
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K C →
        starRingEnd ℂ (ρ (Ideal.absNorm 𝔭.asIdeal)) = starRingEnd ℂ (φ C) :=
      fun 𝔭 C hS hC ↦ congrArg (starRingEnd ℂ) (hφ 𝔭 C hS hC)
    rw [frobenianMean_eq_of_galois_conjClasses K S (fun C ↦ starRingEnd ℂ (φ C)) hconj,
      frobenianMean_eq_of_galois_conjClasses K S φ hφ, map_div₀, map_sum, map_natCast]
  · have hnc : ¬ IsFrobenian (fun n ↦ starRingEnd ℂ (ρ n)) := fun h ↦ by
      have h' := h.conj
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at h'
      exact hρ h'
    rw [frobenianMean_of_not_isFrobenian hnc, frobenianMean_of_not_isFrobenian hρ, map_zero]

end NumberTheory
