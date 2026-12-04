module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherBase
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
public import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CentralTwoEmbedding
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure

/-!
# Quadratic Character Twisting Away Finite Sets of Unramified Odd Primes

This module establishes `twist_central_two_solution`, the quadratic-twisting theorem used to
clear unintended ramification at finite sets of odd primes in central `C₂` embedding solutions
over `ℚ`:

- Given a global solution `β : AbsoluteGaloisGroup ℚ →* E` over a finite Galois extension
  `K ⊆ SeparableClosure ℚ` (`α (β g) = eQ (g.restrictNormal K)`), a finite set `B` of odd
  primes unramified in `K`, and a disjoint finite set `S_keep` of primes, twisting `β` by the
  quadratic character of `ℚ(√d)` (with `d ≡ 1 (mod 4)` supported on the primes of `B` that
  ramify in the fixed field of `β.ker`) yields a solution `β'` such that:
  1. `α (β' g) = eQ (g.restrictNormal K)` for all `g`;
  2. `(β g)⁻¹ * β' g ∈ α.ker` for all `g`;
  3. every `p ∈ B` is unramified in the fixed field of `β'.ker`;
  4. for every `q ∈ S_keep`, `β'` and `β` agree identically on the local inertia subgroup at `q`.

## Main declarations

- `Algebra.SchacherSonnProof.twist_central_two_solution`
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField
open scoped NumberField Pointwise ValuativeRel AdicCompletionExtension

namespace Algebra.SchacherSonnProof

open TauCeti TauCeti.ClassFieldTheory

/-- Signed prime `(-1)^((p-1)/2) * p`, congruent to `1` modulo `4` for every odd prime `p`. -/
private def signedOddPrime (p : ℕ) : ℤ :=
  if p % 4 = 1 then (p : ℤ) else -(p : ℤ)

private theorem signedOddPrime_emod_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    signedOddPrime p % 4 = 1 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  unfold signedOddPrime
  split_ifs with h4 <;> omega

private theorem signedOddPrime_natAbs (p : ℕ) : (signedOddPrime p).natAbs = p := by
  unfold signedOddPrime
  split_ifs <;> simp

private theorem prod_signedOddPrime_emod_four {R : Finset ℕ}
    (hR_prime : ∀ p ∈ R, p.Prime) (hR_odd : ∀ p ∈ R, p ≠ 2) :
    (∏ p ∈ R, signedOddPrime p) % 4 = 1 := by
  induction R using Finset.cons_induction with
  | empty => rfl
  | cons p s hps ih =>
    rw [Finset.prod_cons, Int.mul_emod,
      signedOddPrime_emod_four (hR_prime p (Finset.mem_cons_self p s))
        (hR_odd p (Finset.mem_cons_self p s)),
      ih (fun q hq ↦ hR_prime q (Finset.mem_cons_of_mem hq))
        (fun q hq ↦ hR_odd q (Finset.mem_cons_of_mem hq))]
    norm_num

private theorem prod_signedOddPrime_natAbs (R : Finset ℕ) :
    (∏ p ∈ R, signedOddPrime p).natAbs = ∏ p ∈ R, p := by
  induction R using Finset.cons_induction with
  | empty => rfl
  | cons p s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, signedOddPrime_natAbs, ih]

private theorem prod_primes_squarefree {R : Finset ℕ} (hR_prime : ∀ p ∈ R, p.Prime) :
    Squarefree (∏ p ∈ R, p) := by
  induction R using Finset.cons_induction with
  | empty => exact squarefree_one
  | cons p s hps ih =>
    rw [Finset.prod_cons]
    have hp : p.Prime := hR_prime p (Finset.mem_cons_self p s)
    have hs_sf := ih (fun q hq ↦ hR_prime q (Finset.mem_cons_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqs, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hdvd
      have hpeq : q = p :=
        ((hR_prime q (Finset.mem_cons_of_mem hqs)).dvd_iff_eq hp.ne_one).mp hpq
      exact hps (hpeq.symm ▸ hqs)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hs_sf⟩

/-- Product `∏ p ∈ R, signedOddPrime p` for a finite set `R` of distinct odd primes: squarefree,
`≡ 1 (mod 4)`, nonsquare when nonempty, and divisible by a prime `q` iff `q ∈ R`. -/
private theorem prod_signedOddPrime_props {R : Finset ℕ}
    (hR_prime : ∀ p ∈ R, p.Prime) (hR_odd : ∀ p ∈ R, p ≠ 2) :
    Squarefree (∏ p ∈ R, signedOddPrime p) ∧
      (∏ p ∈ R, signedOddPrime p) % 4 = 1 ∧
      (R.Nonempty → ¬ IsSquare (∏ p ∈ R, signedOddPrime p)) ∧
      ∀ q : ℕ, q.Prime → ((q : ℤ) ∣ (∏ p ∈ R, signedOddPrime p) ↔ q ∈ R) := by
  set d : ℤ := ∏ p ∈ R, signedOddPrime p
  have hmod4 : d % 4 = 1 := prod_signedOddPrime_emod_four hR_prime hR_odd
  have hnatAbs : d.natAbs = ∏ p ∈ R, p := prod_signedOddPrime_natAbs R
  have hdvd : ∀ q : ℕ, q.Prime → ((q : ℤ) ∣ d ↔ q ∈ R) := by
    intro q hq
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, hnatAbs]
    refine ⟨fun hd ↦ ?_, fun hqR ↦ Finset.dvd_prod_of_mem _ hqR⟩
    obtain ⟨p, hpR, hqp⟩ := Prime.exists_mem_finset_dvd hq.prime hd
    have hqp_eq : p = q := ((hR_prime p hpR).dvd_iff_eq hq.ne_one).mp hqp
    rwa [← hqp_eq]
  have hsf : Squarefree d := Int.squarefree_natAbs.mp (hnatAbs ▸ prod_primes_squarefree hR_prime)
  have hnsq : R.Nonempty → ¬ IsSquare d := by
    rintro ⟨p, hpR⟩ ⟨r, hr⟩
    have hp : p.Prime := hR_prime p hpR
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_d : (p : ℤ) ∣ d := (hdvd p hp).mpr hpR
    rw [hr] at hdvd_d
    have hdvd_r : (p : ℤ) ∣ r := hp_int.dvd_of_dvd_pow (n := 2) (by simpa only [sq] using hdvd_d)
    have hsq_dvd : (p : ℤ) * (p : ℤ) ∣ d := hr ▸ mul_dvd_mul hdvd_r hdvd_r
    exact hp_int.not_isUnit (hsf (p : ℤ) hsq_dvd)
  exact ⟨hsf, hmod4, hnsq, hdvd⟩

/-- Existence of a quadratic character `χ : AbsoluteGaloisGroup ℚ →* E` landing in `α.ker`
attached to a nonempty finite set `R` of odd primes, cutting out a quadratic Galois extension
`F ⊆ SeparableClosure ℚ` whose ramified rational primes are precisely `R`. -/
private theorem exists_quadratic_character_exact_ramified_primes
    {E Q : Type} [Group E] [Group Q] (α : E →* Q) (hcard : Nat.card α.ker = 2)
    {R : Finset ℕ} (hR_ne : R.Nonempty)
    (hR_prime : ∀ p ∈ R, p.Prime) (hR_odd : ∀ p ∈ R, p ≠ 2) :
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ)) (_ : FiniteDimensional ℚ F)
      (_ : IsGalois ℚ F) (χ : AbsoluteGaloisGroup ℚ →* E),
      (∀ g : AbsoluteGaloisGroup ℚ, χ g ∈ α.ker) ∧
      χ.ker = F.fixingSubgroup ∧
      Module.finrank ℚ F = 2 ∧
      (∀ q : ℕ, q.Prime → (Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(q : ℤ)}) ↔ q ∉ R)) := by
  classical
  let d : ℤ := ∏ p ∈ R, signedOddPrime p
  obtain ⟨hsf, hd4, hnsq_imp, hdvd⟩ := prod_signedOddPrime_props hR_prime hR_odd
  have hnsq : ¬ IsSquare d := hnsq_imp hR_ne
  let _ : Fact (¬ IsSquare d) := ⟨hnsq⟩
  let A := QuadraticAlgebra ℚ (d : ℚ) 0
  have hdiscrA : NumberField.discr A = d :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := d) hsf hd4
  have hfinA : Module.finrank ℚ A = 2 :=
    NumberField.finrank_rat_eq_two (QuadraticAlgebra.minpoly_integralSqrt_omega (d := d))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := d))
  let ι : A →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let F : IntermediateField ℚ (SeparableClosure ℚ) := ι.fieldRange
  let eAF : A ≃ₐ[ℚ] F := ι.equivFieldRange
  have : FiniteDimensional ℚ F := eAF.toLinearEquiv.finiteDimensional
  have : NumberField F := NumberField.of_module_finite ℚ F
  have hfinF : Module.finrank ℚ F = 2 := by
    rw [← eAF.toLinearEquiv.finrank_eq, hfinA]
  have : IsGalois ℚ F := by
    let σA : A ≃ₐ[ℚ] A := NumberField.quadraticConj
      (QuadraticAlgebra.minpoly_integralSqrt_omega (d := d))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := d))
    have hσA_ne : σA ≠ 1 := NumberField.quadraticConj_ne_one _ _
    let σF : F ≃ₐ[ℚ] F := eAF.autCongr σA
    have hσF_ne : σF ≠ 1 := fun h ↦ hσA_ne ((eAF.autCongr).injective (h.trans (map_one _).symm))
    have hle : 2 ≤ Nat.card (F ≃ₐ[ℚ] F) := by
      have hpos : 0 < Nat.card (F ≃ₐ[ℚ] F) := Nat.card_pos
      have hne1 : Nat.card (F ≃ₐ[ℚ] F) ≠ 1 := by
        intro hc1
        have : Subsingleton (F ≃ₐ[ℚ] F) := Finite.card_le_one_iff_subsingleton.mp hc1.le
        exact hσF_ne (Subsingleton.elim _ _)
      omega
    have hge : Nat.card (F ≃ₐ[ℚ] F) ≤ 2 := by
      have hc := AlgEquiv.card_le (F := ℚ) (K := F)
      rw [← Nat.card_eq_fintype_card, hfinF] at hc
      exact hc
    exact IsGalois.of_card_aut_eq_finrank ℚ F (by omega)
  have hcardGal : Nat.card (F ≃ₐ[ℚ] F) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfinF]
  obtain ⟨σ₀, hσ₀_ne, hσ₀_sq, hσ₀_all⟩ := exists_unique_ne_one_of_card_eq_two hcardGal
  obtain ⟨z₀, hz₀_ne, hz₀_sq, _⟩ := exists_unique_ne_one_of_card_eq_two hcard
  let φGal : (F ≃ₐ[ℚ] F) →* E :=
    { toFun := fun σ ↦ if σ = 1 then 1 else (z₀ : E)
      map_one' := by simp only [↓reduceIte]
      map_mul' := fun σ τ ↦ by
        rcases hσ₀_all σ with rfl | rfl <;> rcases hσ₀_all τ with rfl | rfl
        · simp only [one_mul, ↓reduceIte]
        · simp only [one_mul, hσ₀_ne, ↓reduceIte]
        · simp only [mul_one, hσ₀_ne, ↓reduceIte]
        · have hz0E : (z₀ : E) * z₀ = 1 := by exact_mod_cast hz₀_sq
          simp only [hσ₀_sq, hσ₀_ne, ↓reduceIte, hz0E] }
  let resF : AbsoluteGaloisGroup ℚ →* (F ≃ₐ[ℚ] F) := AlgEquiv.restrictNormalHom F
  let χ : AbsoluteGaloisGroup ℚ →* E := φGal.comp resF
  have hχ_mem_ker : ∀ g : AbsoluteGaloisGroup ℚ, χ g ∈ α.ker := by
    intro g
    change (if g.restrictNormal F = 1 then (1 : E) else (z₀ : E)) ∈ α.ker
    split_ifs
    · exact α.ker.one_mem
    · exact z₀.2
  have hχ_ker : χ.ker = F.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    change (if g.restrictNormal F = 1 then (1 : E) else (z₀ : E)) = 1 ↔ ∀ x ∈ F, g x = x
    have hz0E_ne : (z₀ : E) ≠ 1 := fun h ↦ hz₀_ne (Subtype.ext h)
    split_ifs with hres
    · simp only [true_iff]
      intro x hx
      have hcomm := AlgEquiv.restrictNormal_commutes g F ⟨x, hx⟩
      rw [hres, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    · simp only [hz0E_ne, false_iff]
      intro hall
      apply hres
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      rw [AlgEquiv.one_apply]
      exact (AlgEquiv.restrictNormal_commutes g F x).trans (hall x.1 x.2)
  have hram_eq : NumberField.ramifiedPrimes F = (R : Set ℕ) := by
    rw [← eAF.ramifiedPrimes_eq]
    ext q
    constructor
    · intro hq
      have hqp : q.Prime := NumberField.prime_of_mem_ramifiedPrimes hq
      have hdvd_discr := (NumberField.mem_ramifiedPrimes_iff_dvd_discr hqp).mp hq
      rw [hdiscrA] at hdvd_discr
      exact (hdvd q hqp).mp hdvd_discr
    · intro hqR
      have hqp : q.Prime := hR_prime q hqR
      rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hqp, hdiscrA]
      exact (hdvd q hqp).mpr hqR
  have hunr : ∀ q : ℕ, q.Prime →
      (Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(q : ℤ)}) ↔ q ∉ R) := by
    intro q hqp
    have hmem : q ∈ NumberField.ramifiedPrimes F ↔ q ∈ R := by
      simpa only [Finset.mem_coe] using Set.ext_iff.mp hram_eq q
    rw [NumberField.mem_ramifiedPrimes_iff, and_iff_right hqp, not_iff_comm] at hmem
    exact hmem.symm
  exact ⟨F, inferInstance, inferInstance, χ, hχ_mem_ker, hχ_ker, hfinF, hunr⟩

/-- Any two `F₀`-algebra homomorphisms from a normal extension `F / F₀` into an algebraically
closed or separably closed field `Ω` have the same `Set.range`. -/
private theorem algHom_range_eq_of_normal
    {F₀ : Type*} [Field F₀]
    (F : Type*) [Field F] [_root_.Algebra F₀ F] [Normal F₀ F]
    {Ω : Type*} [Field Ω] [_root_.Algebra F₀ Ω]
    (j₁ j₂ : F →ₐ[F₀] Ω) :
    Set.range j₁ = Set.range j₂ := by
  have hsub : ∀ (a b : F →ₐ[F₀] Ω), Set.range a ⊆ Set.range b := by
    rintro a b _ ⟨x, rfl⟩
    let E := b.fieldRange
    let e := b.equivFieldRange
    have : Normal F₀ E := Normal.of_algEquiv e
    let φ : E →ₐ[F₀] Ω := a.comp e.symm.toAlgHom
    let τ : E →ₐ[F₀] E := φ.restrictNormal E
    have hτ : ∀ y : E, (τ y : Ω) = φ y := fun y ↦ AlgHom.restrictNormal_commutes φ E y
    refine ⟨e.symm (τ (e x)), ?_⟩
    have h1 : b (e.symm (τ (e x))) = (τ (e x) : Ω) := by
      change (e (e.symm (τ (e x))) : Ω) = (τ (e x) : Ω)
      rw [e.apply_symm_apply]
    have h2 : (τ (e x) : Ω) = a x := by
      rw [hτ (e x)]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact h1.trans h2
  exact Set.Subset.antisymm (hsub j₁ j₂) (hsub j₂ j₁)

/-- Equivalence between `LiesOver (Ideal.span {(q : ℤ)})` and
`LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).asIdeal`. -/
private theorem liesOver_span_iff_liesOver_primesEquiv_symm
    {N : Type*} [Field N] [NumberField N] {q : ℕ} (hq : q.Prime) (Q : Ideal (𝓞 N)) :
    Q.LiesOver (Ideal.span {(q : ℤ)}) ↔
      Q.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).asIdeal := by
  let eℤ : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  let vq : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩
  have hvp : vq.asIdeal = (Ideal.span {(q : ℤ)}).map eℤ.symm.toRingHom := rfl
  constructor <;> intro h <;> refine ⟨?_⟩
  · ext x
    obtain ⟨z, rfl⟩ := eℤ.symm.surjective x
    have hz : algebraMap (𝓞 ℚ) (𝓞 N) (eℤ.symm z) = algebraMap ℤ (𝓞 N) z := by simp
    have hmem_vp : eℤ.symm z ∈ vq.asIdeal ↔ z ∈ Ideal.span {(q : ℤ)} := by
      rw [hvp]
      exact ⟨fun hm ↦ by
        obtain ⟨w, hw, hweq⟩ := (Ideal.mem_map_iff_of_surjective _ eℤ.symm.surjective).mp hm
        rwa [← eℤ.symm.injective hweq],
        fun hm ↦ Ideal.mem_map_of_mem _ hm⟩
    have hmem_Q : eℤ.symm z ∈ Ideal.under (𝓞 ℚ) Q ↔ z ∈ Ideal.under ℤ Q := by
      simp only [Ideal.under, Ideal.mem_comap, hz]
    rw [hmem_vp, hmem_Q, h.over]
  · ext z
    have hz : algebraMap ℤ (𝓞 N) z = algebraMap (𝓞 ℚ) (𝓞 N) (eℤ.symm z) := by simp
    have hmem_vp : eℤ.symm z ∈ vq.asIdeal ↔ z ∈ Ideal.span {(q : ℤ)} := by
      rw [hvp]
      exact ⟨fun hm ↦ by
        obtain ⟨w, hw, hweq⟩ := (Ideal.mem_map_iff_of_surjective _ eℤ.symm.surjective).mp hm
        rwa [← eℤ.symm.injective hweq],
        fun hm ↦ Ideal.mem_map_of_mem _ hm⟩
    have hmem_Q : z ∈ Ideal.under ℤ Q ↔ eℤ.symm z ∈ Ideal.under (𝓞 ℚ) Q := by
      simp only [Ideal.under, Ideal.mem_comap, hz]
    rw [← hmem_vp, hmem_Q, h.over]

/-- Equivalence between `Algebra.IsUnramifiedIn (𝓞 N) (Ideal.span {(q : ℤ)})` and
`Algebra.IsUnramifiedIn (𝓞 N) ((primesEquiv.symm ⟨q, hq⟩).asIdeal)`. -/
private theorem isUnramifiedIn_span_iff_primesEquiv_symm
    (N : Type*) [Field N] [NumberField N] {q : ℕ} (hq : q.Prime) :
    Algebra.IsUnramifiedIn (𝓞 N) (Ideal.span {(q : ℤ)}) ↔
      Algebra.IsUnramifiedIn (𝓞 N)
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).asIdeal := by
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one,
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  refine forall₂_congr fun Q _ ↦ ?_
  rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int Q]
  exact ⟨fun h hlo ↦ h ((liesOver_span_iff_liesOver_primesEquiv_symm hq Q).mpr hlo),
    fun h hlo ↦ h ((liesOver_span_iff_liesOver_primesEquiv_symm hq Q).mp hlo)⟩

/-- If a rational prime `q` is unramified in a Galois number field `F ⊆ SeparableClosure ℚ`, then
for every local embedding `τ`, the image of the inertia subgroup at `q` fixes `F` pointwise. -/
private theorem local_inertia_le_fixingSubgroup_of_isUnramifiedIn
    (F : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    {q : ℕ} (hq : q.Prime)
    (hunr : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(q : ℤ)}))
    (τ : SeparableClosure ℚ →ₐ[ℚ]
      SeparableClosure
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ))
    (σ : Field.absoluteGaloisGroup
      (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ))
    (hσ : σ ∈ inertiaSubgroup
      (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ)) :
    absoluteGaloisGroupMap τ
      (absoluteGaloisGroupRestrictEquiv
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ) σ) ∈
      F.fixingSubgroup := by
  have : NumberField F := NumberField.of_module_finite ℚ F
  let vq : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩
  let K_v := vq.adicCompletion ℚ
  obtain ⟨wF, hwF⟩ :=
    TauCeti.Algebra.exists_heightOneSpectrum_liesOver (L := F) vq
  let _ := hwF
  have hwF_int : wF.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    (liesOver_span_iff_liesOver_primesEquiv_symm hq wF.asIdeal).mpr hwF
  let _ := hwF_int
  have hram1 : wF.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    have hunr_iff := Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunr
    exact hunr_iff wF.asIdeal hwF_int
  have : Finite (𝓞 ℚ ⧸ vq.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient vq.ne_bot
  have : Finite (𝓞 F ⧸ wF.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient wF.ne_bot
  have hunr_loc : TauCeti.IsUnramified K_v (wF.adicCompletion F) := by
    rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      HeightOneSpectrum.ramificationIndex_adicCompletion vq wF]
    exact hram1
  have := hunr_loc
  have : Algebra.IsSeparable K_v (wF.adicCompletion F) :=
    (HeightOneSpectrum.isGalois_adicCompletion (v := vq) (w := wF)).to_isSeparable
  let κ : wF.adicCompletion F →ₐ[K_v] SeparableClosure K_v := IsSepClosed.lift
  let E_loc : IntermediateField K_v (SeparableClosure K_v) := κ.fieldRange
  let e_loc : wF.adicCompletion F ≃ₐ[K_v] E_loc := κ.equivFieldRange
  have : FiniteDimensional K_v E_loc := e_loc.toLinearEquiv.finiteDimensional
  let _ : ValuativeRel E_loc :=
    finiteIntermediateFieldValuativeRel K_v (SeparableClosure K_v) E_loc
  let _ : TopologicalSpace E_loc :=
    finiteIntermediateFieldTopology K_v (SeparableClosure K_v) E_loc
  have : IsNonarchimedeanLocalField E_loc :=
    finiteIntermediateField_isNonarchimedeanLocalField K_v (SeparableClosure K_v) E_loc
  have : ValuativeExtension K_v E_loc :=
    finiteIntermediateField_valuativeExtension K_v (SeparableClosure K_v) E_loc
  have hunr_Eloc : TauCeti.IsUnramified K_v E_loc := TauCeti.IsUnramified.of_algEquiv e_loc
  have hfix_Eloc :
      (inertiaSubgroup K_v).map (absoluteGaloisGroupRestrictEquiv K_v).toMonoidHom ≤
        E_loc.fixingSubgroup :=
    (map_inertiaSubgroup_le_fixingSubgroup_iff E_loc).mpr hunr_Eloc
  have hσ_fix : absoluteGaloisGroupRestrictEquiv K_v σ ∈ E_loc.fixingSubgroup :=
    hfix_Eloc ⟨σ, hσ, rfl⟩
  let j₁ : F →ₐ[ℚ] SeparableClosure K_v := τ.comp F.val
  let j₂ : F →ₐ[ℚ] SeparableClosure K_v :=
    { (κ.toRingHom.comp (algebraMap F (wF.adicCompletion F))) with
      commutes' := fun r ↦ by
        change κ (algebraMap F (wF.adicCompletion F) (algebraMap ℚ F r)) =
          algebraMap ℚ (SeparableClosure K_v) r
        have hsc : algebraMap F (wF.adicCompletion F) (algebraMap ℚ F r) =
            algebraMap K_v (wF.adicCompletion F) (algebraMap ℚ K_v r) := by
          rw [← IsScalarTower.algebraMap_apply ℚ F (wF.adicCompletion F),
            ← IsScalarTower.algebraMap_apply ℚ K_v (wF.adicCompletion F)]
        rw [hsc, κ.commutes]
        rfl }
  have hrange : Set.range j₁ = Set.range j₂ := algHom_range_eq_of_normal F j₁ j₂
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hj1_mem : τ x ∈ Set.range j₁ := ⟨⟨x, hx⟩, rfl⟩
  rw [hrange] at hj1_mem
  obtain ⟨y, hy⟩ := hj1_mem
  have hy_Eloc : τ x ∈ E_loc := ⟨algebraMap F (wF.adicCompletion F) y, hy⟩
  have hfix_τx : absoluteGaloisGroupRestrictEquiv K_v σ (τ x) = τ x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ_fix (τ x) hy_Eloc
  apply τ.injective
  have hcomm := absoluteGaloisGroupMap_commutes τ (absoluteGaloisGroupRestrictEquiv K_v σ) x
  exact hcomm.trans hfix_τx

/-- Helper identifying `(X.comap M.val).fixingSubgroup` inside `M ≃ₐ[ℚ] M` with the kernel of a
quotient homomorphism `φ_M : (M ≃ₐ[ℚ] M) →* R` lifting `φ_G : AbsoluteGaloisGroup ℚ →* R`. -/
private theorem mem_comap_fixingSubgroup_iff_eq_one
    {R : Type} [Group R]
    (M X : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ M]
    (hXM : X ≤ M)
    (φ_M : (M ≃ₐ[ℚ] M) →* R) (φ_G : AbsoluteGaloisGroup ℚ →* R)
    (hφ_apply : ∀ g : AbsoluteGaloisGroup ℚ, φ_M (g.restrictNormal M) = φ_G g)
    (hX_fix : X.fixingSubgroup = φ_G.ker)
    (σ : M ≃ₐ[ℚ] M) :
    σ ∈ (X.comap M.val).fixingSubgroup ↔ φ_M σ = 1 := by
  let resM : AbsoluteGaloisGroup ℚ →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
  have hresM_surj : Function.Surjective resM :=
    AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ)
  obtain ⟨g, hg⟩ := hresM_surj σ
  have hg' : g.restrictNormal M = σ := hg
  have h1_iff : φ_G g = 1 ↔ g ∈ X.fixingSubgroup := by
    rw [← MonoidHom.mem_ker, hX_fix]
  rw [← hg', hφ_apply, h1_iff, IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 : g.restrictNormal M ⟨x, hXM hx⟩ = ⟨x, hXM hx⟩ := h ⟨x, hXM hx⟩ hx
    have hcomm : ((g.restrictNormal M ⟨x, hXM hx⟩ : M) : SeparableClosure ℚ) = g x :=
      AlgEquiv.restrictNormal_commutes g M ⟨x, hXM hx⟩
    exact hcomm.symm.trans (congrArg Subtype.val h1)
  · apply Subtype.ext
    have hcomm : ((g.restrictNormal M y : M) : SeparableClosure ℚ) = g y.1 :=
      AlgEquiv.restrictNormal_commutes g M y
    exact hcomm.trans (h y.1 hy)

/-- For any finite Galois extension `K ⊆ SeparableClosure ℚ` and isomorphism
`eQ : (K ≃ₐ[ℚ] K) ≃* Q`, `K.fixingSubgroup` is the kernel of `eQ ∘ restrictNormalHom K`. -/
private theorem fixingSubgroup_eq_ker_comp_restrictNormalHom
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ K]
    {Q : Type} [Group Q] (eQ : (K ≃ₐ[ℚ] K) ≃* Q) :
    K.fixingSubgroup =
      (eQ.toMonoidHom.comp
        (AlgEquiv.restrictNormalHom K : AbsoluteGaloisGroup ℚ →* (K ≃ₐ[ℚ] K))).ker := by
  ext g
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  change (∀ x ∈ K, g x = x) ↔ eQ (g.restrictNormal K) = 1
  rw [map_eq_one_iff _ eQ.injective]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [AlgEquiv.one_apply]
    exact (AlgEquiv.restrictNormal_commutes g K x).trans (h x.1 x.2)
  · have hcomm := AlgEquiv.restrictNormal_commutes g K ⟨x, hx⟩
    rw [h, AlgEquiv.one_apply] at hcomm
    exact hcomm.symm

/-- Galois-quotient descent and cardinality-dividing-`4` helper for the central `C₂` twist on the
composite Galois extension `M / ℚ`. Extracting `M` as a variable prevents kernel/elaborator
unfolding of `classField ℚ VM`. -/
private theorem descent_galois_twist_props
    {E Q : Type} [Group E] [Group Q]
    (α : E →* Q) (hcard : Nat.card α.ker = 2)
    (M K L F L' : IntermediateField ℚ (SeparableClosure ℚ))
    [IsGalois ℚ M] [IsGalois ℚ K]
    (hKM : K ≤ M) (hLM : L ≤ M) (hFM : F ≤ M) (hL'M : L' ≤ M)
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    (β χ β' : AbsoluteGaloisGroup ℚ →* E)
    (hβ_comp : ∀ g : AbsoluteGaloisGroup ℚ, α (β g) = eQ (g.restrictNormal K))
    (hχ_mem_ker : ∀ g : AbsoluteGaloisGroup ℚ, χ g ∈ α.ker)
    (hβ'_def : ∀ g : AbsoluteGaloisGroup ℚ, β' g = β g * χ g)
    (hL_fix : L.fixingSubgroup = β.ker)
    (hF_fix : F.fixingSubgroup = χ.ker)
    (hL'_fix : L'.fixingSubgroup = β'.ker)
    (hM_fix : M.fixingSubgroup = β.ker ⊓ F.fixingSubgroup) :
    ∃ (barβ barχ : (M ≃ₐ[ℚ] M) →* E),
      (∀ σ : M ≃ₐ[ℚ] M, σ ∈ (L.comap M.val).fixingSubgroup ↔ barβ σ = 1) ∧
      (∀ σ : M ≃ₐ[ℚ] M, σ ∈ (F.comap M.val).fixingSubgroup ↔ barχ σ = 1) ∧
      (∀ σ : M ≃ₐ[ℚ] M, σ ∈ (L'.comap M.val).fixingSubgroup ↔ barβ σ * barχ σ = 1) ∧
      (∀ σ : (K.comap M.val).fixingSubgroup, barβ σ.1 ∈ α.ker) ∧
      (∀ σ : M ≃ₐ[ℚ] M, barχ σ ∈ α.ker) ∧
      Nat.card (K.comap M.val).fixingSubgroup ∣ 4 := by
  let resM : AbsoluteGaloisGroup ℚ →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
  have hresM_surj : Function.Surjective resM :=
    AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ)
  let eGalM := (quotientFixingSubgroupEquiv ℚ (SeparableClosure ℚ) M).toMulEquiv
  have hq_mk : ∀ g : AbsoluteGaloisGroup ℚ,
      eGalM.symm (g.restrictNormal M) = QuotientGroup.mk g := fun g ↦
    eGalM.injective <| (eGalM.apply_symm_apply (g.restrictNormal M)).trans
      (quotientFixingSubgroupEquiv_mk g).symm
  have hle_β : M.fixingSubgroup ≤ β.ker := hM_fix.le.trans inf_le_left
  have hle_χ : M.fixingSubgroup ≤ χ.ker := hM_fix.le.trans (inf_le_right.trans hF_fix.le)
  have hle_β' : M.fixingSubgroup ≤ β'.ker := by
    intro g hg
    rw [MonoidHom.mem_ker, hβ'_def, MonoidHom.mem_ker.mp (hle_β hg),
      MonoidHom.mem_ker.mp (hle_χ hg), mul_one]
  let barβ : (M ≃ₐ[ℚ] M) →* E :=
    (QuotientGroup.lift M.fixingSubgroup β hle_β).comp eGalM.symm.toMonoidHom
  let barχ : (M ≃ₐ[ℚ] M) →* E :=
    (QuotientGroup.lift M.fixingSubgroup χ hle_χ).comp eGalM.symm.toMonoidHom
  let barβ' : (M ≃ₐ[ℚ] M) →* E :=
    (QuotientGroup.lift M.fixingSubgroup β' hle_β').comp eGalM.symm.toMonoidHom
  have hbarβ_apply : ∀ g : AbsoluteGaloisGroup ℚ, barβ (g.restrictNormal M) = β g := fun g ↦ by
    dsimp only [barβ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hq_mk g, QuotientGroup.lift_mk]
  have hbarχ_apply : ∀ g : AbsoluteGaloisGroup ℚ, barχ (g.restrictNormal M) = χ g := fun g ↦ by
    dsimp only [barχ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hq_mk g, QuotientGroup.lift_mk]
  have hbarβ'_apply : ∀ g : AbsoluteGaloisGroup ℚ, barβ' (g.restrictNormal M) = β' g := fun g ↦ by
    dsimp only [barβ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hq_mk g, QuotientGroup.lift_mk]
  have hbar_ker_L : ∀ σ : M ≃ₐ[ℚ] M, σ ∈ (L.comap M.val).fixingSubgroup ↔ barβ σ = 1 :=
    mem_comap_fixingSubgroup_iff_eq_one M L hLM barβ β hbarβ_apply hL_fix
  have hbar_ker_F : ∀ σ : M ≃ₐ[ℚ] M, σ ∈ (F.comap M.val).fixingSubgroup ↔ barχ σ = 1 :=
    mem_comap_fixingSubgroup_iff_eq_one M F hFM barχ χ hbarχ_apply hF_fix
  have hbarβ'_eq_mul : ∀ σ : M ≃ₐ[ℚ] M, barβ' σ = barβ σ * barχ σ := by
    intro σ
    obtain ⟨g, hg⟩ := hresM_surj σ
    have hg' : g.restrictNormal M = σ := hg
    rw [← hg', hbarβ'_apply, hbarβ_apply, hbarχ_apply, hβ'_def]
  have hbar_ker_L' : ∀ σ : M ≃ₐ[ℚ] M, σ ∈ (L'.comap M.val).fixingSubgroup ↔ barβ σ * barχ σ = 1 :=
    fun σ ↦ (hbarβ'_eq_mul σ) ▸
      mem_comap_fixingSubgroup_iff_eq_one M L' hL'M barβ' β' hbarβ'_apply hL'_fix σ
  have hbar_ker_K : ∀ σ : M ≃ₐ[ℚ] M, σ ∈ (K.comap M.val).fixingSubgroup ↔ α (barβ σ) = 1 :=
    mem_comap_fixingSubgroup_iff_eq_one M K hKM (α.comp barβ)
      (eQ.toMonoidHom.comp
        (AlgEquiv.restrictNormalHom K : AbsoluteGaloisGroup ℚ →* (K ≃ₐ[ℚ] K)))
      (fun g ↦ (congrArg α (hbarβ_apply g)).trans (hβ_comp g))
      (fixingSubgroup_eq_ker_comp_restrictNormalHom K eQ)
  have hbarβ_ker_of_KM : ∀ σ : (K.comap M.val).fixingSubgroup, barβ σ.1 ∈ α.ker :=
    fun σ ↦ MonoidHom.mem_ker.mpr ((hbar_ker_K σ.1).mp σ.2)
  have hbarχ_ker_all : ∀ σ : M ≃ₐ[ℚ] M, barχ σ ∈ α.ker := by
    intro σ
    obtain ⟨g, hg⟩ := hresM_surj σ
    have hg' : g.restrictNormal M = σ := hg
    rw [← hg', hbarχ_apply]
    exact hχ_mem_ker g
  have hKM_card_dvd_four : Nat.card (K.comap M.val).fixingSubgroup ∣ 4 := by
    have hcard4 : Nat.card (α.ker × α.ker) = 4 := by
      rw [Nat.card_prod, hcard]
    rw [← hcard4]
    let pairFn : (K.comap M.val).fixingSubgroup → α.ker × α.ker :=
      fun σ ↦ (⟨barβ σ.1, hbarβ_ker_of_KM σ⟩, ⟨barχ σ.1, hbarχ_ker_all σ.1⟩)
    have hpair_mul : ∀ a b : (K.comap M.val).fixingSubgroup, pairFn (a * b) = pairFn a * pairFn b :=
      fun a b ↦ Prod.ext (Subtype.ext (map_mul barβ a.1 b.1))
        (Subtype.ext (map_mul barχ a.1 b.1))
    let pairHom : (K.comap M.val).fixingSubgroup →* α.ker × α.ker :=
      MonoidHom.mk' pairFn hpair_mul
    refine Subgroup.card_dvd_of_injective pairHom ?_
    intro a b hab
    have hβ_eq : barβ a.1 = barβ b.1 :=
      congrArg (fun p : α.ker × α.ker ↦ (p.1 : E)) hab
    have hχ_eq : barχ a.1 = barχ b.1 :=
      congrArg (fun p : α.ker × α.ker ↦ (p.2 : E)) hab
    have hβ1 : barβ ((a * b⁻¹).1) = 1 := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hβ_eq, mul_inv_cancel]
    have hχ1 : barχ ((a * b⁻¹).1) = 1 := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hχ_eq, mul_inv_cancel]
    obtain ⟨g, hg⟩ := hresM_surj ((a * b⁻¹).1)
    have hg' : g.restrictNormal M = (a * b⁻¹).1 := hg
    rw [← hg', hbarβ_apply] at hβ1
    rw [← hg', hbarχ_apply] at hχ1
    have hχ_mem : g ∈ F.fixingSubgroup := by
      have hmem : g ∈ χ.ker := MonoidHom.mem_ker.mpr hχ1
      rwa [hF_fix]
    have hgM : g ∈ M.fixingSubgroup := by
      rw [hM_fix]
      exact ⟨MonoidHom.mem_ker.mpr hβ1, hχ_mem⟩
    have hres1 : g.restrictNormal M = 1 := by
      apply AlgEquiv.ext
      intro y
      apply Subtype.ext
      rw [AlgEquiv.one_apply]
      exact (AlgEquiv.restrictNormal_commutes g M y).trans
        ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hgM y.1 y.2)
    have hab1 : a * b⁻¹ = 1 := Subtype.ext (hg'.symm.trans hres1)
    exact mul_inv_eq_one.mp hab1
  exact ⟨barβ, barχ, hbar_ker_L, hbar_ker_F, hbar_ker_L', hbarβ_ker_of_KM, hbarχ_ker_all,
    hKM_card_dvd_four⟩

/-- If `M / ℚ` is a Galois number field and `P_M` is a prime of `𝓞 M` lying over an odd rational
prime `p` whose inertia group `P_M.inertia (M ≃ₐ[ℚ] M)` has cardinality dividing `4`, then
`P_M.inertia (M ≃ₐ[ℚ] M)` is cyclic (tame inertia at an odd prime is cyclic). -/
private theorem isCyclic_inertia_of_card_dvd_four
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P_M : Ideal (𝓞 M)) [P_M.IsPrime]
    [P_M.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).asIdeal]
    (hI_card_dvd_four : Nat.card (P_M.inertia (M ≃ₐ[ℚ] M)) ∣ 4) :
    IsCyclic (P_M.inertia (M ≃ₐ[ℚ] M)) := by
  let vp : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  have hPM_ne_bot : P_M ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot vp.ne_bot P_M
  let wM : HeightOneSpectrum (𝓞 M) := ⟨P_M, inferInstance, hPM_ne_bot⟩
  have hram_dvd_four : wM.asIdeal.ramificationIdx (𝓞 ℚ) ∣ 4 := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ) (M ≃ₐ[ℚ] M) P_M]
    exact hI_card_dvd_four
  have : Finite (𝓞 ℚ ⧸ vp.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient vp.ne_bot
  have : Finite (𝓞 M ⧸ wM.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient wM.ne_bot
  have : IsGalois (vp.adicCompletion ℚ) (wM.adicCompletion M) :=
    HeightOneSpectrum.isGalois_adicCompletion vp wM
  have htame_loc : TauCeti.IsTamelyRamified (vp.adicCompletion ℚ) (wM.adicCompletion M) := by
    rw [HeightOneSpectrum.isTamelyRamified_adicCompletion_iff vp wM]
    intro hzero
    have hmem : (wM.asIdeal.ramificationIdx (𝓞 ℚ) : 𝓞 ℚ) ∈ vp.asIdeal := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem]
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd vp] at hmem
    have habs : Ideal.absNorm vp.asIdeal = p := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
    rw [habs] at hmem
    have hp_dvd_4 : p ∣ 4 := hmem.trans hram_dvd_four
    have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact hp_dvd_4)
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd_2
    have hge2 : 2 ≤ p := hp.two_le
    exact hp2 (le_antisymm hle2 hge2)
  let K_vp := vp.adicCompletion ℚ
  let L_w := wM.adicCompletion M
  have hG1_bot : TauCeti.LocalFieldsRamification.lowerRamificationGroup K_vp L_w 1 = ⊥ :=
    (TauCeti.LocalFieldsRamification.lowerRamificationGroup_one_eq_bot_iff_isTamelyRamified
      K_vp L_w).mpr htame_loc
  have hcyc_grad := isCyclic_ramificationGroupGraded_zero L_w (L_w ≃ₐ[K_vp] L_w)
  let qHom : TauCeti.IsLocalRing.ramificationGroup (L_w ≃ₐ[K_vp] L_w) 𝒪[L_w] 0 →*
      TauCeti.IsLocalRing.RamificationGroupGraded (L_w ≃ₐ[K_vp] L_w) 𝒪[L_w] 0 :=
    QuotientGroup.mk' _
  have hqHom_inj : Function.Injective qHom := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_subgroupOf] at hx
    have hx1 : x.1 ∈ TauCeti.LocalFieldsRamification.lowerRamificationGroup K_vp L_w 1 := by
      rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
      exact hx
    rw [hG1_bot, Subgroup.mem_bot] at hx1
    exact Subtype.ext hx1
  have hcyc_comp : IsCyclic
      (TauCeti.LocalFieldsRamification.lowerRamificationGroup K_vp L_w 0) := by
    rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
    exact isCyclic_of_injective qHom hqHom_inj
  have hmap_ram := HeightOneSpectrum.map_ramificationGroup_decompositionHom vp wM 0
  have hinj_dec := HeightOneSpectrum.decompositionHom_injective vp wM
  let eqv2 := (Subgroup.equivMapOfInjective _ _ hinj_dec).trans
    (MulEquiv.subgroupCongr hmap_ram)
  have hcyc_stab : IsCyclic (wM.asIdeal.ramificationGroup
      (MulAction.stabilizer (M ≃ₐ[ℚ] M) wM.asIdeal) 0) :=
    isCyclic_of_surjective eqv2.symm.toMonoidHom eqv2.symm.surjective
  have hram0_inertia :
      P_M.ramificationGroup (M ≃ₐ[ℚ] M) 0 = P_M.inertia (M ≃ₐ[ℚ] M) := by
    ext γ
    rw [Ideal.mem_ramificationGroup_iff, Ideal.mem_inertia]
    simp only [zero_add, pow_one]
  rw [← hram0_inertia]
  let eqv3 := Subgroup.subgroupOfEquivOfLe
    (P_M.ramificationGroup_le_stabilizer (G := (M ≃ₐ[ℚ] M)) 0)
  have hsub_eq : wM.asIdeal.ramificationGroup
      (MulAction.stabilizer (M ≃ₐ[ℚ] M) wM.asIdeal) 0 =
      (P_M.ramificationGroup (M ≃ₐ[ℚ] M) 0).subgroupOf
        (MulAction.stabilizer (M ≃ₐ[ℚ] M) wM.asIdeal) :=
    (Ideal.ramificationGroup_subgroupOf (Q := P_M)
      (H := MulAction.stabilizer (M ≃ₐ[ℚ] M) wM.asIdeal) (i := 0)).symm
  let eqv4 := (MulEquiv.subgroupCongr hsub_eq).trans eqv3
  exact isCyclic_of_surjective eqv4.toMonoidHom eqv4.surjective

/-- Ramification-cancellation lemma on an abstract Galois composite `M / ℚ` at an odd prime `p`. -/
private theorem isUnramifiedIn_twist_at_odd_prime
    {E Q : Type} [Group E] [Group Q]
    (α : E →* Q)
    (z₀ : α.ker) (hz₀_sq : z₀ * z₀ = 1) (hz₀_all : ∀ x : α.ker, x = 1 ∨ x = z₀)
    (M : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ M] [NumberField M]
    (K L F L' : IntermediateField ℚ (SeparableClosure ℚ))
    [IsGalois ℚ L] [NumberField L] [IsGalois ℚ F] [NumberField F]
    [NumberField K] [NumberField L']
    (eKM : K ≃ₐ[ℚ] K.comap M.val) (eLM : L ≃ₐ[ℚ] L.comap M.val)
    (eFM : F ≃ₐ[ℚ] F.comap M.val) (eL'M : L' ≃ₐ[ℚ] L'.comap M.val)
    (barβ barχ : (M ≃ₐ[ℚ] M) →* E)
    (hbar_ker_L : ∀ σ : M ≃ₐ[ℚ] M, σ ∈ (L.comap M.val).fixingSubgroup ↔ barβ σ = 1)
    (hbar_ker_F : ∀ σ : M ≃ₐ[ℚ] M, σ ∈ (F.comap M.val).fixingSubgroup ↔ barχ σ = 1)
    (hbar_ker_L' : ∀ σ : M ≃ₐ[ℚ] M, σ ∈ (L'.comap M.val).fixingSubgroup ↔ barβ σ * barχ σ = 1)
    (hbarβ_ker_of_KM : ∀ σ : (K.comap M.val).fixingSubgroup, barβ σ.1 ∈ α.ker)
    (hbarχ_ker_all : ∀ σ : M ≃ₐ[ℚ] M, barχ σ ∈ α.ker)
    (hKM_card_dvd_four : Nat.card (K.comap M.val).fixingSubgroup ∣ 4)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hunr_K : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}))
    (hiff_LF : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) ↔
      Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)})) :
    Algebra.IsUnramifiedIn (𝓞 L') (Ideal.span {(p : ℤ)}) := by
  have : FiniteDimensional ℚ ↥(K.comap M.val) := eKM.toLinearEquiv.finiteDimensional
  have : NumberField ↥(K.comap M.val) := NumberField.of_module_finite ℚ ↥(K.comap M.val)
  have : FiniteDimensional ℚ ↥(L.comap M.val) := eLM.toLinearEquiv.finiteDimensional
  have : NumberField ↥(L.comap M.val) := NumberField.of_module_finite ℚ ↥(L.comap M.val)
  have : FiniteDimensional ℚ ↥(F.comap M.val) := eFM.toLinearEquiv.finiteDimensional
  have : NumberField ↥(F.comap M.val) := NumberField.of_module_finite ℚ ↥(F.comap M.val)
  have : FiniteDimensional ℚ ↥(L'.comap M.val) := eL'M.toLinearEquiv.finiteDimensional
  have : NumberField ↥(L'.comap M.val) := NumberField.of_module_finite ℚ ↥(L'.comap M.val)
  have hunr_iff : ∀ (X : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField X]
      (Y : IntermediateField ℚ M) [NumberField Y] (eXY : X ≃ₐ[ℚ] Y),
      Algebra.IsUnramifiedIn (𝓞 X) (Ideal.span {(p : ℤ)}) ↔
        Algebra.IsUnramifiedIn (𝓞 Y) (Ideal.span {(p : ℤ)}) := by
    intro X _ Y _ eXY
    have h := Set.ext_iff.mp eXY.ramifiedPrimes_eq p
    rw [NumberField.mem_ramifiedPrimes_iff, NumberField.mem_ramifiedPrimes_iff,
      and_iff_right hp, and_iff_right hp, not_iff_not] at h
    exact h
  let vp : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  rw [hunr_iff L' (L'.comap M.val) eL'M,
    isUnramifiedIn_span_iff_primesEquiv_symm (L'.comap M.val) hp,
    Ideal.isUnramifiedIn_iff_forall_inertia_le vp.asIdeal (L'.comap M.val)]
  intro P_M hPM
  have : P_M.IsPrime := hPM.1
  have : P_M.LiesOver vp.asIdeal := hPM.2
  have hunr_KM : Algebra.IsUnramifiedIn (𝓞 ↥(K.comap M.val)) vp.asIdeal :=
    (isUnramifiedIn_span_iff_primesEquiv_symm (K.comap M.val) hp).mp
      ((hunr_iff K (K.comap M.val) eKM).mp hunr_K)
  have hI_le_K : P_M.inertia (M ≃ₐ[ℚ] M) ≤ (K.comap M.val).fixingSubgroup :=
    (Ideal.isUnramifiedIn_iff_forall_inertia_le vp.asIdeal (K.comap M.val)).mp hunr_KM P_M hPM
  by_cases hunr_L : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})
  · have hunr_F : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := hiff_LF.mp hunr_L
    have hI_le_L : P_M.inertia (M ≃ₐ[ℚ] M) ≤ (L.comap M.val).fixingSubgroup :=
      (Ideal.isUnramifiedIn_iff_forall_inertia_le vp.asIdeal (L.comap M.val)).mp
        ((isUnramifiedIn_span_iff_primesEquiv_symm (L.comap M.val) hp).mp
          ((hunr_iff L (L.comap M.val) eLM).mp hunr_L)) P_M hPM
    have hI_le_F : P_M.inertia (M ≃ₐ[ℚ] M) ≤ (F.comap M.val).fixingSubgroup :=
      (Ideal.isUnramifiedIn_iff_forall_inertia_le vp.asIdeal (F.comap M.val)).mp
        ((isUnramifiedIn_span_iff_primesEquiv_symm (F.comap M.val) hp).mp
          ((hunr_iff F (F.comap M.val) eFM).mp hunr_F)) P_M hPM
    intro x hx
    rw [hbar_ker_L', (hbar_ker_L x).mp (hI_le_L hx), (hbar_ker_F x).mp (hI_le_F hx), mul_one]
  · have hram_F : ¬ Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) :=
      mt hiff_LF.mpr hunr_L
    have hI_card_dvd_four : Nat.card (P_M.inertia (M ≃ₐ[ℚ] M)) ∣ 4 :=
      (Subgroup.card_dvd_of_le hI_le_K).trans hKM_card_dvd_four
    have hI_cyclic : IsCyclic (P_M.inertia (M ≃ₐ[ℚ] M)) :=
      isCyclic_inertia_of_card_dvd_four M hp hp2 P_M hI_card_dvd_four
    obtain ⟨γ₀, hγ₀_gen⟩ := hI_cyclic.exists_generator
    have hnot_le_sub : ∀ (X : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ X]
        [NumberField X] (eXM : X ≃ₐ[ℚ] X.comap M.val),
        ¬ Algebra.IsUnramifiedIn (𝓞 X) (Ideal.span {(p : ℤ)}) →
        ¬ P_M.inertia (M ≃ₐ[ℚ] M) ≤ (X.comap M.val).fixingSubgroup := by
      intro X _ _ eXM hramX hle
      have : FiniteDimensional ℚ ↥(X.comap M.val) := eXM.toLinearEquiv.finiteDimensional
      have : NumberField ↥(X.comap M.val) := NumberField.of_module_finite ℚ ↥(X.comap M.val)
      apply hramX
      rw [hunr_iff X (X.comap M.val) eXM,
        isUnramifiedIn_span_iff_primesEquiv_symm (X.comap M.val) hp,
        Ideal.isUnramifiedIn_iff_forall_inertia_le vp.asIdeal (X.comap M.val)]
      intro Q' hQ'
      have : Q'.IsPrime := hQ'.1
      have : Q'.LiesOver vp.asIdeal := hQ'.2
      have : IsGaloisGroup (M ≃ₐ[ℚ] M) (𝓞 ℚ) (𝓞 M) := .of_isFractionRing _ _ _ ℚ M
      obtain ⟨σ, rfl⟩ :=
        Ideal.exists_smul_eq_of_isGaloisGroup vp.asIdeal P_M Q' (M ≃ₐ[ℚ] M)
      have : IsGalois ℚ ↥(X.comap M.val) := IsGalois.of_algEquiv eXM
      have hnorm : (X.comap M.val).fixingSubgroup.Normal :=
        (X.comap M.val).fixingSubgroup_normal
      intro γ hγ
      have hγ' : σ⁻¹ * γ * σ ∈ P_M.inertia (M ≃ₐ[ℚ] M) := by
        rw [Ideal.mem_inertia] at hγ ⊢
        intro x
        have h1 := hγ (σ • x)
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h1
        have h2 : (σ⁻¹ * γ * σ) • x - x = σ⁻¹ • (γ • (σ • x) - σ • x) := by
          simp only [mul_smul, smul_sub, inv_smul_smul]
        rwa [h2]
      have hconj := hnorm.conj_mem _ (hle hγ') σ
      have heq_γ : σ * (σ⁻¹ * γ * σ) * σ⁻¹ = γ := by group
      rwa [heq_γ] at hconj
    have hnot_sub_gen : ∀ H : Subgroup (M ≃ₐ[ℚ] M),
        ¬ P_M.inertia (M ≃ₐ[ℚ] M) ≤ H → γ₀.1 ∉ H := fun H hnot hmem ↦
      hnot fun x hx ↦ by
        obtain ⟨n, hn⟩ := hγ₀_gen ⟨x, hx⟩
        have hx_eq : x = γ₀.1 ^ n := (congrArg Subtype.val hn).symm
        rw [hx_eq]
        exact H.zpow_mem hmem n
    have hγ₀_not_L : γ₀.1 ∉ (L.comap M.val).fixingSubgroup :=
      hnot_sub_gen _ (hnot_le_sub L eLM hunr_L)
    have hγ₀_not_F : γ₀.1 ∉ (F.comap M.val).fixingSubgroup :=
      hnot_sub_gen _ (hnot_le_sub F eFM hram_F)
    have hβ_γ₀_ker : barβ γ₀.1 ∈ α.ker := hbarβ_ker_of_KM ⟨γ₀.1, hI_le_K γ₀.2⟩
    have hχ_γ₀_ker : barχ γ₀.1 ∈ α.ker := hbarχ_ker_all γ₀.1
    have hβ_γ₀_ne : barβ γ₀.1 ≠ 1 := mt (hbar_ker_L γ₀.1).mpr hγ₀_not_L
    have hχ_γ₀_ne : barχ γ₀.1 ≠ 1 := mt (hbar_ker_F γ₀.1).mpr hγ₀_not_F
    have hβ_γ₀_eq : barβ γ₀.1 = z₀.1 := by
      rcases hz₀_all ⟨barβ γ₀.1, hβ_γ₀_ker⟩ with h1 | hz
      · exact absurd (congrArg Subtype.val h1) hβ_γ₀_ne
      · exact congrArg Subtype.val hz
    have hχ_γ₀_eq : barχ γ₀.1 = z₀.1 := by
      rcases hz₀_all ⟨barχ γ₀.1, hχ_γ₀_ker⟩ with h1 | hz
      · exact absurd (congrArg Subtype.val h1) hχ_γ₀_ne
      · exact congrArg Subtype.val hz
    have hγ₀_in_L' : γ₀.1 ∈ (L'.comap M.val).fixingSubgroup := by
      rw [hbar_ker_L', hβ_γ₀_eq, hχ_γ₀_eq]
      exact_mod_cast hz₀_sq
    intro x hx
    obtain ⟨n, hn⟩ := hγ₀_gen ⟨x, hx⟩
    have hx_eq : x = γ₀.1 ^ n := (congrArg Subtype.val hn).symm
    rw [hx_eq]
    exact Subgroup.zpow_mem _ hγ₀_in_L' n

/-- **Twisting away finite bad odd primes (`twist_central_two_solution`).**
Given any global solution `β : AbsoluteGaloisGroup ℚ →* E` (`α (β g) = eQ (g.restrictNormal K)`,
`IsOpen β.ker`) over a finite Galois extension `K / ℚ`, a finite set `B : Finset ℕ` of odd primes
that are unramified in `K / ℚ`, and a disjoint finite set `S_keep : Finset ℕ` of primes where we
preserve inertia, there exists a central quadratic twist `β' : AbsoluteGaloisGroup ℚ →* E`
(`(β g)⁻¹ * β' g ∈ α.ker`) together with `hβ'_open : IsOpen β'.ker` such that:
1. `α (β' g) = eQ (g.restrictNormal K)` for all `g`;
2. every prime `p ∈ B` is unramified in
   `classField ℚ ⟨⟨β'.ker, hβ'_open⟩, MonoidHom.normal_ker β'⟩`;
3. for every prime `q ∈ S_keep`, `β'` and `β` agree identically on the local inertia subgroup at
   `q`. -/
theorem twist_central_two_solution
    {E Q : Type} [Group E] [Group Q]
    (α : E →* Q)
    (hcent : ∀ z ∈ α.ker, ∀ e : E, z * e = e * z)
    (hcard : Nat.card α.ker = 2)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    (β : AbsoluteGaloisGroup ℚ →* E)
    (hβ_open : IsOpen (β.ker : Set (AbsoluteGaloisGroup ℚ)))
    (hβ_comp : ∀ g : AbsoluteGaloisGroup ℚ, α (β g) = eQ (g.restrictNormal K))
    (B S_keep : Finset ℕ)
    (hB_prime : ∀ p ∈ B, p.Prime)
    (hB_odd : ∀ p ∈ B, p ≠ 2)
    (hB_unr_K : ∀ p ∈ B, Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}))
    (hdisj : Disjoint B S_keep) :
    ∃ (β' : AbsoluteGaloisGroup ℚ →* E) (hβ'_open : IsOpen (β'.ker : Set (AbsoluteGaloisGroup ℚ))),
      (∀ g : AbsoluteGaloisGroup ℚ, α (β' g) = eQ (g.restrictNormal K)) ∧
      (∀ g : AbsoluteGaloisGroup ℚ, (β g)⁻¹ * β' g ∈ α.ker) ∧
      (∀ p ∈ B, Algebra.IsUnramifiedIn
        (𝓞 (classField ℚ ⟨⟨β'.ker, hβ'_open⟩, MonoidHom.normal_ker β'⟩))
        (Ideal.span {(p : ℤ)})) ∧
      (∀ q ∈ S_keep, ∀ (hq : q.Prime)
        (τ : SeparableClosure ℚ →ₐ[ℚ]
          SeparableClosure
            (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ))
        (σ : Field.absoluteGaloisGroup
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ)),
        σ ∈ inertiaSubgroup
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ) →
        β' (absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv
            (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ) σ)) =
        β (absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv
            (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩).adicCompletion ℚ)
            σ))) := by
  classical
  have : NumberField K := NumberField.of_module_finite ℚ K
  let V : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) := ⟨⟨β.ker, hβ_open⟩, MonoidHom.normal_ker β⟩
  let L : IntermediateField ℚ (SeparableClosure ℚ) := classField ℚ V
  have : FiniteDimensional ℚ L := finiteDimensional_classField V
  have : IsGalois ℚ L := isGalois_classField V
  have : NumberField L := numberField_classField V
  have hle_fix : V.toSubgroup ≤ K.fixingSubgroup := by
    intro g hg
    have hβg : β g = 1 := hg
    have heQ : eQ (g.restrictNormal K) = 1 := by rw [← hβ_comp g, hβg, map_one]
    have hres : g.restrictNormal K = 1 := eQ.injective (heQ.trans (map_one eQ).symm)
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hcomm := AlgEquiv.restrictNormal_commutes g K ⟨x, hx⟩
    rw [hres, AlgEquiv.one_apply] at hcomm
    exact hcomm.symm
  have hKL : K ≤ L := by
    have hfixL : L.fixingSubgroup = V.toSubgroup := fixingSubgroup_classField V
    rw [← InfiniteGalois.fixedField_fixingSubgroup K,
      ← InfiniteGalois.fixedField_fixingSubgroup L, hfixL]
    exact fun x hx ⟨g, hg⟩ ↦ hx ⟨g, hle_fix hg⟩
  let R : Finset ℕ := B.filter fun p ↦ ¬ Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})
  by_cases hR_empty : R = ∅
  · refine ⟨β, hβ_open, hβ_comp, fun _ ↦ by simp only [inv_mul_cancel, Subgroup.one_mem], ?_,
      fun _ _ _ _ _ _ ↦ rfl⟩
    intro p hpB
    by_contra hram
    have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hpB, hram⟩
    rw [hR_empty] at hpR
    exact Finset.notMem_empty p hpR
  · have hR_ne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR_empty
    have hR_prime : ∀ p ∈ R, p.Prime := fun p hp ↦ hB_prime p (Finset.mem_filter.mp hp).1
    have hR_odd : ∀ p ∈ R, p ≠ 2 := fun p hp ↦ hB_odd p (Finset.mem_filter.mp hp).1
    obtain ⟨F, hF_fin, hF_gal, χ, hχ_mem_ker, hχ_ker_eq, -, hunrF⟩ :=
      exists_quadratic_character_exact_ramified_primes α hcard hR_ne hR_prime hR_odd
    have := hF_fin; have := hF_gal
    have : NumberField F := NumberField.of_module_finite ℚ F
    obtain ⟨z₀, hz₀_ne, hz₀_sq, hz₀_all⟩ := exists_unique_ne_one_of_card_eq_two hcard
    let β' : AbsoluteGaloisGroup ℚ →* E :=
      { toFun := fun g ↦ β g * χ g
        map_one' := by simp only [map_one, mul_one]
        map_mul' := fun g h ↦ by
          have hc : χ g * β h = β h * χ g := hcent _ (hχ_mem_ker g) _
          calc
            β (g * h) * χ (g * h) = β g * β h * (χ g * χ h) := by rw [map_mul, map_mul]
            _ = β g * (β h * χ g) * χ h := by group
            _ = β g * (χ g * β h) * χ h := by rw [hc]
            _ = (β g * χ g) * (β h * χ h) := by group }
    have hinf_le_ker : β.ker ⊓ F.fixingSubgroup ≤ β'.ker := by
      rintro g ⟨hgβ, hgF⟩
      have hβg : β g = 1 := hgβ
      have hχg : χ g = 1 := by
        have hgχ : g ∈ χ.ker := by rwa [hχ_ker_eq]
        exact hgχ
      change β g * χ g = 1
      rw [hβg, hχg, mul_one]
    have hβ'_open : IsOpen (β'.ker : Set (AbsoluteGaloisGroup ℚ)) :=
      Subgroup.isOpen_mono hinf_le_ker (hβ_open.inter F.fixingSubgroup_isOpen)
    have hβ'_comp : ∀ g : AbsoluteGaloisGroup ℚ, α (β' g) = eQ (g.restrictNormal K) := by
      intro g
      change α (β g * χ g) = eQ (g.restrictNormal K)
      rw [map_mul, (MonoidHom.mem_ker.mp (hχ_mem_ker g)), mul_one, hβ_comp]
    have hβ'_diff : ∀ g : AbsoluteGaloisGroup ℚ, (β g)⁻¹ * β' g ∈ α.ker := by
      intro g
      change (β g)⁻¹ * (β g * χ g) ∈ α.ker
      simpa only [inv_mul_cancel_left] using hχ_mem_ker g
    let V' : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) :=
      ⟨⟨β'.ker, hβ'_open⟩, MonoidHom.normal_ker β'⟩
    let L' : IntermediateField ℚ (SeparableClosure ℚ) := classField ℚ V'
    have : FiniteDimensional ℚ L' := finiteDimensional_classField V'
    have : IsGalois ℚ L' := isGalois_classField V'
    have : NumberField L' := numberField_classField V'
    let VF : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) :=
      ⟨⟨F.fixingSubgroup, F.fixingSubgroup_isOpen⟩, F.fixingSubgroup_normal⟩
    let VM : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) :=
      ⟨⟨V.toSubgroup ⊓ VF.toSubgroup, V.isOpen'.inter VF.isOpen'⟩, Subgroup.normal_inf_normal _ _⟩
    let M : IntermediateField ℚ (SeparableClosure ℚ) := classField ℚ VM
    have : FiniteDimensional ℚ M := finiteDimensional_classField VM
    have : IsGalois ℚ M := isGalois_classField VM
    have : NumberField M := numberField_classField VM
    have hLM : L ≤ M := (classField_le_classField_iff ℚ VM V).mpr inf_le_left
    have hL'M : L' ≤ M := (classField_le_classField_iff ℚ VM V').mpr hinf_le_ker
    have hFM : F ≤ M := by
      have hF_eq : classField ℚ VF = F := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup (classField ℚ VF),
          fixingSubgroup_classField VF]
        exact InfiniteGalois.fixedField_fixingSubgroup F
      rw [← hF_eq]
      exact (classField_le_classField_iff ℚ VM VF).mpr inf_le_right
    have hKM : K ≤ M := hKL.trans hLM
    have comap_equiv : ∀ (X : IntermediateField ℚ (SeparableClosure ℚ)) (hXM : X ≤ M),
        Nonempty (X ≃ₐ[ℚ] X.comap M.val) := fun X hXM ↦
      ⟨{ toFun := fun x ↦ ⟨⟨x.1, hXM x.2⟩, x.2⟩
         invFun := fun y ↦ ⟨y.1.1, y.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         map_mul' := fun _ _ ↦ rfl
         map_add' := fun _ _ ↦ rfl
         commutes' := fun _ ↦ rfl }⟩
    obtain ⟨eKM⟩ := comap_equiv K hKM
    obtain ⟨eLM⟩ := comap_equiv L hLM
    obtain ⟨eFM⟩ := comap_equiv F hFM
    obtain ⟨eL'M⟩ := comap_equiv L' hL'M
    obtain ⟨barβ, barχ, hbar_ker_L, hbar_ker_F, hbar_ker_L', hbarβ_ker_of_KM, hbarχ_ker_all,
        hKM_card_dvd_four⟩ :=
      descent_galois_twist_props α hcard M K L F L' hKM hLM hFM hL'M eQ β χ β' hβ_comp
        hχ_mem_ker (fun _ ↦ rfl) (fixingSubgroup_classField V) hχ_ker_eq.symm
        (fixingSubgroup_classField V') (fixingSubgroup_classField VM)
    have hB_unr_L' : ∀ p ∈ B, Algebra.IsUnramifiedIn (𝓞 L') (Ideal.span {(p : ℤ)}) := by
      intro p hpB
      have hp : p.Prime := hB_prime p hpB
      have hp2 : p ≠ 2 := hB_odd p hpB
      have hiff_LF : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) ↔
          Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := by
        rw [hunrF p hp]
        exact ⟨fun hunr hpR ↦ (Finset.mem_filter.mp hpR).2 hunr,
          fun hnotR ↦ by_contra fun hram ↦ hnotR (Finset.mem_filter.mpr ⟨hpB, hram⟩)⟩
      exact isUnramifiedIn_twist_at_odd_prime α z₀ hz₀_sq hz₀_all M K L F L'
        eKM eLM eFM eL'M barβ barχ hbar_ker_L hbar_ker_F hbar_ker_L'
        hbarβ_ker_of_KM hbarχ_ker_all hKM_card_dvd_four hp hp2 (hB_unr_K p hpB) hiff_LF
    refine ⟨β', hβ'_open, hβ'_comp, hβ'_diff, hB_unr_L', ?_⟩
    intro q hqS hq τ σ hσ
    have hqB : q ∉ B := Finset.disjoint_right.mp hdisj hqS
    have hqR : q ∉ R := fun hmem ↦ hqB (Finset.mem_filter.mp hmem).1
    have hunr_qF : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(q : ℤ)}) :=
      (hunrF q hq).mpr hqR
    have hfix := local_inertia_le_fixingSubgroup_of_isUnramifiedIn F hq hunr_qF τ σ hσ
    let vq : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩
    have hχ_one : χ (absoluteGaloisGroupMap τ
        (absoluteGaloisGroupRestrictEquiv (vq.adicCompletion ℚ) σ)) = 1 := by
      have hmem : absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv (vq.adicCompletion ℚ) σ) ∈ χ.ker := by
        rwa [hχ_ker_eq]
      exact hmem
    change β _ * χ _ = β _
    rw [hχ_one, mul_one]

end Algebra.SchacherSonnProof

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.Algebra.SchacherSonnProof

export _root_.Algebra.SchacherSonnProof (twist_central_two_solution)

end TauCeti.Algebra.SchacherSonnProof
