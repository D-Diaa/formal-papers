module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherLocal
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion

import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Base Number Field Construction for Schacher's Admissibility Theorem

This module builds the base number field `F₀` needed for Schacher's global admissibility proof
together with its local completion bridges:

* `TauCeti.Algebra.ratPlace`, `TauCeti.Algebra.exists_heightOneSpectrum_liesOver`,
  `TauCeti.Algebra.finrank_adicCompletion_tower`, `TauCeti.Algebra.ne_of_liesOver_ratPlace_ne`:
  basic lifting, distinctness, and degree-multiplicativity lemmas for finite places of number
  fields.
* `TauCeti.Algebra.exists_local_isGalois_mulEquiv_adicCompletion`: transports local Demushkin
  realization (`SchacherLocal.exists_local_isGalois_mulEquiv_of_isPGroup`) to a number-field
  completion `v.adicCompletion F` via `Padic.adicCompletionEquiv`.
* `TauCeti.Algebra.exists_base_numberField`: given a nonempty finite set of rational primes `S`
  and `D > 0`, constructs a number field `F₀` with two distinct places `v₁ ≠ v₂` above each
  `p ∈ S` whose completions have degree at least `D` over `ℚ_p` and contain primitive `p`-th
  (and, if `p = 2`, `4`-th) roots of unity.
-/

public section

noncomputable section

open Polynomial IsDedekindDomain
open scoped NumberField ValuativeRel AdicCompletionExtension

namespace TauCeti.Algebra

section CompletionHelpers

/-- The rational height-one prime associated to a natural prime `p`. -/
def ratPlace (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩

/-- Lifting a height-one prime of `𝓞 K` to a height-one prime of `𝓞 L` in a number-field
extension `L / K`. -/
theorem exists_heightOneSpectrum_liesOver
    {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨P, hPm, hPv⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨P, hPm.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPv⟩

/-- Multiplicativity of local degrees in a tower `K ⊆ M ⊆ L` of number fields. -/
theorem finrank_adicCompletion_tower
    {K M L : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra K M] [Algebra K L] [Algebra M L]
    [IsScalarTower K M L]
    (v : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 M))
    (w : HeightOneSpectrum (𝓞 L))
    [Ideal.LiesOver u.asIdeal v.asIdeal] [Ideal.LiesOver w.asIdeal u.asIdeal]
    [Ideal.LiesOver w.asIdeal v.asIdeal] :
    Module.finrank (v.adicCompletion K) (u.adicCompletion M) *
        Module.finrank (u.adicCompletion M) (w.adicCompletion L) =
      Module.finrank (v.adicCompletion K) (w.adicCompletion L) := by
  have _ : IsScalarTower (v.adicCompletion K) (u.adicCompletion M) (w.adicCompletion L) := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    have hcomp := v.completionAlgHom_comp u w
    have hx := congrArg (fun f : v.adicCompletion K →ₐ[K] w.adicCompletion L ↦ f x) hcomp
    rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom,
      HeightOneSpectrum.algebraMap_eq_completionAlgHom,
      HeightOneSpectrum.algebraMap_eq_completionAlgHom]
    exact hx.symm
  exact Module.finrank_mul_finrank (v.adicCompletion K) (u.adicCompletion M) (w.adicCompletion L)

/-- Two places of `𝓞 F` lying over distinct rational primes are distinct. -/
theorem ne_of_liesOver_ratPlace_ne
    {F : Type*} [Field F] [NumberField F]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {v w : HeightOneSpectrum (𝓞 F)}
    [v.asIdeal.LiesOver (ratPlace p hp).asIdeal]
    [w.asIdeal.LiesOver (ratPlace q hq).asIdeal] :
    v ≠ w := by
  intro hvw
  subst hvw
  have h1 : v.asIdeal.under (𝓞 ℚ) = (ratPlace p hp).asIdeal :=
    (Ideal.LiesOver.over (P := v.asIdeal) (p := (ratPlace p hp).asIdeal)).symm
  have h2 : v.asIdeal.under (𝓞 ℚ) = (ratPlace q hq).asIdeal :=
    (Ideal.LiesOver.over (P := v.asIdeal) (p := (ratPlace q hq).asIdeal)).symm
  have hplace : ratPlace p hp = ratPlace q hq := HeightOneSpectrum.ext (h1.symm.trans h2)
  have hpr : (⟨p, hp⟩ : Nat.Primes) = ⟨q, hq⟩ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective hplace
  exact hpq (congrArg Subtype.val hpr)

/-- Local Demushkin realization over a number-field completion `v.adicCompletion F` lying above
`p`, bridging the `ℚ_[p]`-algebra structure through `Padic.adicCompletionEquiv`. -/
theorem exists_local_isGalois_mulEquiv_adicCompletion
    (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Finite P] (hP : IsPGroup p P)
    {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    [v.asIdeal.LiesOver (ratPlace p Fact.out).asIdeal]
    (hmu : ∃ ζ : v.adicCompletion F, IsPrimitiveRoot ζ p)
    (hmu4 : p = 2 → ∃ ζ : v.adicCompletion F, IsPrimitiveRoot ζ 4)
    (hdeg : 2 * Nat.card P ≤
      Module.finrank ((ratPlace p Fact.out).adicCompletion ℚ) (v.adicCompletion F)) :
    ∃ (M : IntermediateField (v.adicCompletion F) (SeparableClosure (v.adicCompletion F))),
      FiniteDimensional (v.adicCompletion F) M ∧ IsGalois (v.adicCompletion F) M ∧
      Nonempty ((M ≃ₐ[v.adicCompletion F] M) ≃* P) := by
  let vp : HeightOneSpectrum (𝓞 ℚ) := ratPlace p Fact.out
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Algebra ℚ (vp.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ vp
  let e : ℚ_[p] ≃A[ℚ] vp.adicCompletion ℚ :=
    Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩
  let _ : Algebra ℚ_[p] (vp.adicCompletion ℚ) := e.toRingHom.toAlgebra
  let _ : Algebra ℚ_[p] (v.adicCompletion F) :=
    ((vp.adicCompletionExtension ℚ F v).comp e.toRingHom).toAlgebra
  have hcont : Continuous (algebraMap ℚ_[p] (v.adicCompletion F)) :=
    (vp.continuous_adicCompletionExtension ℚ F v).comp e.continuous
  have _ : MulArchimedean (ValuativeRel.ValueGroupWithZero ℚ_[p]) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have _ : MulArchimedean (ValuativeRel.ValueGroupWithZero (v.adicCompletion F)) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have _ : ValuativeExtension ℚ_[p] (v.adicCompletion F) :=
    ValuativeExtension.of_continuous_algebraMap hcont
  have _ : IsScalarTower ℚ_[p] (vp.adicCompletion ℚ) (v.adicCompletion F) := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    change vp.adicCompletionExtension ℚ F v (e x) =
      algebraMap (vp.adicCompletion ℚ) (v.adicCompletion F) (e x)
    rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
  let linE : ℚ_[p] ≃ₗ[ℚ_[p]] vp.adicCompletion ℚ :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := map_add e
      map_smul' := fun r x ↦ by
        change e (r * x) = e r * e x
        exact map_mul e r x }
  have _ : FiniteDimensional ℚ_[p] (vp.adicCompletion ℚ) :=
    Module.Finite.equiv linE
  have hfin1 : Module.finrank ℚ_[p] (vp.adicCompletion ℚ) = 1 := by
    rw [← linE.finrank_eq, Module.finrank_self]
  have hfin_eq : Module.finrank ℚ_[p] (v.adicCompletion F) =
      Module.finrank (vp.adicCompletion ℚ) (v.adicCompletion F) := by
    have hmul := Module.finrank_mul_finrank ℚ_[p] (vp.adicCompletion ℚ) (v.adicCompletion F)
    rw [hfin1, one_mul] at hmul
    exact hmul.symm
  exact exists_local_isGalois_mulEquiv_of_isPGroup p P hP (v.adicCompletion F) hmu hmu4
    (hfin_eq ▸ hdeg)

end CompletionHelpers

section BaseNumberField

/-- At `ratPlace p hp`, the valuation of a squarefree product `m = ∏ q ∈ S, q` of primes
containing `p` is `WithZero.exp (-1)`. -/
private theorem ratPlace_valuation_prod_primes
    {S : Finset ℕ} (hS_prime : ∀ q ∈ S, q.Prime) {p : ℕ} (hp_mem : p ∈ S) :
    (ratPlace p (hS_prime p hp_mem)).valuation ℚ ((∏ q ∈ S, q : ℕ) : ℚ) =
      WithZero.exp (-1) := by
  classical
  have hp : p.Prime := hS_prime p hp_mem
  let vp := ratPlace p hp
  let eℤ : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hvp_ideal : vp.asIdeal = (Ideal.span {(p : ℤ)}).map eℤ.symm := rfl
  have hmem_iff (n : ℕ) : (n : 𝓞 ℚ) ∈ vp.asIdeal ↔ p ∣ n := by
    rw [hvp_ideal, Ideal.mem_map_iff_of_surjective _ eℤ.symm.surjective]
    constructor
    · rintro ⟨z, hz, hzn⟩
      have heq : (n : ℤ) = z := by
        have h := congrArg eℤ hzn
        simpa [eℤ] using h.symm
      rw [← heq] at hz
      exact Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp hz)
    · intro hpn
      refine ⟨(n : ℤ), Ideal.mem_span_singleton.mpr (Int.ofNat_dvd.mpr hpn), ?_⟩
      exact map_natCast eℤ.symm n
  have hmem_sq_iff (n : ℕ) : (n : 𝓞 ℚ) ∈ vp.asIdeal ^ 2 ↔ p ^ 2 ∣ n := by
    rw [hvp_ideal, ← Ideal.map_pow, Ideal.span_singleton_pow,
      Ideal.mem_map_iff_of_surjective _ eℤ.symm.surjective]
    constructor
    · rintro ⟨z, hz, hzn⟩
      have heq : (n : ℤ) = z := by
        have h := congrArg eℤ hzn
        simpa [eℤ] using h.symm
      rw [← heq] at hz
      have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) := by
        simpa using Ideal.mem_span_singleton.mp hz
      exact Int.ofNat_dvd.mp hdvd
    · intro hpn
      refine ⟨(n : ℤ),
        Ideal.mem_span_singleton.mpr (by simpa using Int.ofNat_dvd.mpr hpn), ?_⟩
      exact map_natCast eℤ.symm n
  have hval_p : vp.intValuation (p : 𝓞 ℚ) = WithZero.exp (-1) := by
    have hle1 : vp.intValuation (p : 𝓞 ℚ) ≤ WithZero.exp (-1) := by
      have h := (vp.intValuation_le_pow_iff_mem (p : 𝓞 ℚ) 1).mpr
        (by simpa using (hmem_iff p).mpr dvd_rfl)
      simpa using h
    have hnot2 : ¬ vp.intValuation (p : 𝓞 ℚ) ≤ WithZero.exp (-2) := by
      intro hle2
      have hmem2 : (p : 𝓞 ℚ) ∈ vp.asIdeal ^ 2 :=
        (vp.intValuation_le_pow_iff_mem (p : 𝓞 ℚ) 2).mp (by simpa using hle2)
      have hdvd : p ^ 2 ∣ p := (hmem_sq_iff p).mp hmem2
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
      have h2 := hp.two_le
      nlinarith
    have hne0 : vp.intValuation (p : 𝓞 ℚ) ≠ 0 :=
      fun h0 ↦ hnot2 (by rw [h0]; exact zero_le)
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne0
    have hk_eq : vp.intValuation (p : 𝓞 ℚ) = WithZero.exp (Multiplicative.toAdd k) := by
      rw [← hk]; rfl
    rw [hk_eq] at hle1 hnot2 ⊢
    rw [WithZero.exp_le_exp] at hle1 hnot2
    congr 1
    omega
  set m' : ℕ := ∏ q ∈ S.erase p, q
  have hnot_dvd : ¬ p ∣ m' := by
    intro hdvd
    obtain ⟨q, hq_mem, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
    have hq_pr : q.Prime := hS_prime q (Finset.mem_of_mem_erase hq_mem)
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
    exact (Finset.mem_erase.mp hq_mem).1 heq.symm
  have hval_m' : vp.intValuation (m' : 𝓞 ℚ) = 1 := by
    have hle0 : vp.intValuation (m' : 𝓞 ℚ) ≤ WithZero.exp (0 : ℤ) := by
      rw [WithZero.exp_zero]
      exact vp.intValuation_le_one _
    have hnot1 : ¬ vp.intValuation (m' : 𝓞 ℚ) ≤ WithZero.exp (-1) := by
      intro hle1
      have hmem1 : (m' : 𝓞 ℚ) ∈ vp.asIdeal := by
        simpa using (vp.intValuation_le_pow_iff_mem (m' : 𝓞 ℚ) 1).mp (by simpa using hle1)
      exact hnot_dvd ((hmem_iff m').mp hmem1)
    have hne0 : vp.intValuation (m' : 𝓞 ℚ) ≠ 0 :=
      fun h0 ↦ hnot1 (by rw [h0]; exact zero_le)
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne0
    have hk_eq : vp.intValuation (m' : 𝓞 ℚ) = WithZero.exp (Multiplicative.toAdd k) := by
      rw [← hk]; rfl
    rw [hk_eq] at hle0 hnot1 ⊢
    rw [WithZero.exp_le_exp] at hle0 hnot1
    have h0 : Multiplicative.toAdd k = 0 := by omega
    rw [h0, WithZero.exp_zero]
  have hprod : (∏ q ∈ S, q : ℕ) = p * m' := (Finset.mul_prod_erase S id hp_mem).symm
  have hcast : ((∏ q ∈ S, q : ℕ) : ℚ) =
      algebraMap (𝓞 ℚ) ℚ ((∏ q ∈ S, q : ℕ) : 𝓞 ℚ) := by
    simp
  rw [hcast, vp.valuation_of_algebraMap, hprod, Nat.cast_mul, map_mul, hval_p, hval_m', mul_one]

/-- Eisenstein irreducibility of `X ^ D + C a` over the completion `v.adicCompletion K` whenever
`v.valuation K a = WithZero.exp (-1)`. -/
private theorem irreducible_X_pow_add_C_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {a : K} (ha : v.valuation K a = WithZero.exp (-1))
    {D : ℕ} (hD : 0 < D) :
    Irreducible (X ^ D + C (algebraMap K (v.adicCompletion K) a)) := by
  let F := v.adicCompletion K
  have hval : Valued.v (algebraMap K F a) = WithZero.exp (-1) := by
    change Valued.v ((a : K) : v.adicCompletion K) = WithZero.exp (-1)
    rwa [v.valuedAdicCompletion_eq_valuation']
  have hint : algebraMap K F a ∈ 𝒪[F] := by
    rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
      HeightOneSpectrum.mem_adicCompletionIntegers, hval, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by norm_num)
  let a₀ : 𝒪[F] := ⟨algebraMap K F a, hint⟩
  have ha1 : -a₀ ∈ 𝓂[F] := by
    rw [neg_mem_iff, ← pow_one 𝓂[F], v.mem_maximalIdeal_integer_pow_iff]
    change Valued.v (algebraMap K F a) ≤ WithZero.exp (-(1 : ℤ))
    rw [hval]
  have ha2 : -a₀ ∉ 𝓂[F] ^ 2 := by
    rw [Ideal.neg_mem_iff, v.mem_maximalIdeal_integer_pow_iff]
    change ¬ Valued.v (algebraMap K F a) ≤ WithZero.exp (-(2 : ℤ))
    rw [hval, WithZero.exp_le_exp]
    norm_num
  have hmo : (X ^ D - C (-a₀)).Monic := monic_X_pow_sub_C (-a₀) hD.ne'
  have hirr_F : Irreducible ((X ^ D - C (-a₀)).map (algebraMap 𝒪[F] F)) :=
    (hmo.irreducible_iff_irreducible_map_fraction_map (K := F)).mp <|
      (TauCeti.isEisensteinAt_X_pow_sub_C ha1 ha2 hD).irreducible inferInstance hmo.isPrimitive
        (by rw [natDegree_X_pow_sub_C]; exact hD)
  have ha₀ : algebraMap 𝒪[F] F a₀ = algebraMap K F a := rfl
  have hmap : (X ^ D - C (-a₀)).map (algebraMap 𝒪[F] F) = X ^ D + C (algebraMap K F a) := by
    simp [sub_neg_eq_add, ha₀]
  rwa [hmap] at hirr_F

/-- A monic polynomial over a field whose image over an extension field is irreducible is itself
irreducible. -/
private theorem irreducible_of_irreducible_map_field {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) {f : K[X]} (hf : f.Monic) (hirr : Irreducible (f.map φ)) :
    Irreducible f := by
  refine ⟨fun hu ↦ hirr.not_isUnit (hu.map (Polynomial.mapRingHom φ)), fun a b hab ↦ ?_⟩
  have hmap : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have ha0 : a ≠ 0 := by rintro rfl; simp [hf.ne_zero] at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp [hf.ne_zero] at hab
  rcases hirr.isUnit_or_isUnit hmap with hua | hub
  · left
    have hdeg : (a.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
    rw [Polynomial.natDegree_map_eq_of_injective φ.injective] at hdeg
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, hdeg]; rfl)
  · right
    have hdeg : (b.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
    rw [Polynomial.natDegree_map_eq_of_injective φ.injective] at hdeg
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hb0, hdeg]; rfl)

/-- A quadratic polynomial `X ^ 2 - C a` over a field `F` is irreducible when `a` is not a square
in `F`. -/
private theorem irreducible_X_sq_sub_C_of_not_isSquare {F : Type*} [Field F] {a : F}
    (hnsq : ¬ IsSquare a) : Irreducible (X ^ 2 - C a : F[X]) := by
  have hmon : (X ^ 2 - C a : F[X]).Monic := monic_X_pow_sub_C a two_ne_zero
  have hdeg : (X ^ 2 - C a : F[X]).natDegree = 2 := by simp
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun p q hpq ↦ ?_⟩
  by_contra h
  push Not at h
  have hp0 : p ≠ 0 := by rintro rfl; simp [hmon.ne_zero] at hpq
  have hq0 : q ≠ 0 := by rintro rfl; simp [hmon.ne_zero] at hpq
  have hp_pos : 0 < p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    exact h.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hp0, hdeg0]; rfl))
  have hq_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    exact h.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hq0, hdeg0]; rfl))
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hp1 : p.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hp0, hp1]; rfl)
  have hroot : (X ^ 2 - C a).IsRoot r := by
    rw [hpq, Polynomial.IsRoot, Polynomial.eval_mul, hr, zero_mul]
  have hr2 : r ^ 2 = a := by
    have : r ^ 2 - a = 0 := by simpa [Polynomial.IsRoot] using hroot
    exact sub_eq_zero.mp this
  exact hnsq ⟨r, by simpa [sq] using hr2.symm⟩

/-- An irreducible quadratic `AdjoinRoot (X ^ 2 - C a)` in characteristic zero is a Galois
extension of `F`. -/
private theorem isGalois_adjoinRoot_X_sq_sub_C {F : Type*} [Field F] [CharZero F] {a : F}
    (hirr : Irreducible (X ^ 2 - C a : F[X])) :
    let _ : Fact (Irreducible (X ^ 2 - C a : F[X])) := ⟨hirr⟩
    IsGalois F (AdjoinRoot (X ^ 2 - C a : F[X])) := by
  let _ : Fact (Irreducible (X ^ 2 - C a : F[X])) := ⟨hirr⟩
  let q : F[X] := X ^ 2 - C a
  let L := AdjoinRoot q
  let α : L := AdjoinRoot.root q
  have hα2 : α ^ 2 = algebraMap F L a := by
    have h0 : aeval α q = 0 := by
      rw [Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root q
    have : α ^ 2 - algebraMap F L a = 0 := by simpa [q] using h0
    exact sub_eq_zero.mp this
  have hfac : q.map (algebraMap F L) = (X - C α) * (X + C α) := by
    have : (X - C α) * (X + C α) = X ^ 2 - C (α ^ 2) := by
      ring_nf
      simp [map_pow]
    rw [this, hα2]
    simp [q]
  have hsplits : (q.map (algebraMap F L)).Splits := by
    rw [hfac]
    exact (Splits.X_sub_C α).mul (by
      have h : X + C α = X - C (-α) := by simp [sub_neg_eq_add]
      rw [h]
      exact Splits.X_sub_C (-α))
  have hsep : q.Separable := PerfectField.separable_of_irreducible hirr
  have hα_mem : α ∈ q.rootSet L := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hirr.ne_zero, ?_⟩
    simpa [q] using sub_eq_zero.mpr hα2
  have hadj : Algebra.adjoin F (q.rootSet L) = ⊤ := by
    rw [eq_top_iff]
    have htop : Algebra.adjoin F ({α} : Set L) = ⊤ := by
      rw [show α = (AdjoinRoot.powerBasis hirr.ne_zero).gen from
        (AdjoinRoot.powerBasis_gen hirr.ne_zero).symm]
      exact (AdjoinRoot.powerBasis hirr.ne_zero).adjoin_gen_eq_top
    rw [← htop]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_mem)
  have _ : Polynomial.IsSplittingField F L q := ⟨hsplits, hadj⟩
  exact IsGalois.of_separable_splitting_field hsep

/-- **Base number field with double places of large local degree and roots of unity.**
Given a nonempty finite set of rational primes `S` and `D > 0`, there exists a number field `F₀`
with two distinct finite places `v₁ ≠ v₂` above each `p ∈ S` whose completions have degree at
least `D` over `ℚ_p` and contain a primitive `p`-th root of unity (and a primitive `4`-th root
of unity if `p = 2`). -/
theorem exists_base_numberField
    (S : Finset ℕ) (hS_ne : S.Nonempty) (hS_prime : ∀ p ∈ S, p.Prime) (D : ℕ) (hD : 0 < D) :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀),
      ∀ (p : ℕ) (hp : p ∈ S),
        ∃ (v₁ v₂ : HeightOneSpectrum (𝓞 F₀))
          (_ : v₁.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal)
          (_ : v₂.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal),
          v₁ ≠ v₂ ∧
          D ≤ Module.finrank ((ratPlace p (hS_prime p hp)).adicCompletion ℚ)
            (v₁.adicCompletion F₀) ∧
          D ≤ Module.finrank ((ratPlace p (hS_prime p hp)).adicCompletion ℚ)
            (v₂.adicCompletion F₀) ∧
          (∃ ζ : v₁.adicCompletion F₀, IsPrimitiveRoot ζ p) ∧
          (∃ ζ : v₂.adicCompletion F₀, IsPrimitiveRoot ζ p) ∧
          (p = 2 → ∃ ζ : v₁.adicCompletion F₀, IsPrimitiveRoot ζ 4) ∧
          (p = 2 → ∃ ζ : v₂.adicCompletion F₀, IsPrimitiveRoot ζ 4) := by
  classical
  -- Step 1: Eisenstein radical field `E₀ = ℚ(m^{1/D})` with `m = ∏ p ∈ S, p`.
  set m : ℕ := ∏ q ∈ S, q
  have hm_pos : 0 < m := Finset.prod_pos fun q hq ↦ (hS_prime q hq).pos
  let g : ℚ[X] := X ^ D + C (m : ℚ)
  have hg_mon : g.Monic := monic_X_pow_add_C (m : ℚ) hD.ne'
  have hg_irr_local (p : ℕ) (hp : p ∈ S) :
      Irreducible (g.map (algebraMap ℚ ((ratPlace p (hS_prime p hp)).adicCompletion ℚ))) := by
    let vp := ratPlace p (hS_prime p hp)
    have hval : vp.valuation ℚ (m : ℚ) = WithZero.exp (-1) :=
      ratPlace_valuation_prod_primes hS_prime hp
    have hirr := irreducible_X_pow_add_C_adicCompletion vp hval hD
    have halg :
        (algebraMap ℚ (vp.adicCompletion ℚ)) =
        (@algebraMap ℚ (vp.adicCompletion ℚ) _ _
          (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ vp)) :=
      RingHom.ext_rat _ _
    have hmap : g.map (algebraMap ℚ (vp.adicCompletion ℚ)) =
        X ^ D + C ((@algebraMap ℚ (vp.adicCompletion ℚ) _ _
          (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ vp)) (m : ℚ)) := by
      rw [halg]
      simp [g]
    rwa [hmap]
  obtain ⟨p₀, hp₀⟩ := hS_ne
  have hg_irr : Irreducible g :=
    irreducible_of_irreducible_map_field
      (algebraMap ℚ ((ratPlace p₀ (hS_prime p₀ hp₀)).adicCompletion ℚ))
      hg_mon (hg_irr_local p₀ hp₀)
  have _ : Fact (Irreducible g) := ⟨hg_irr⟩
  let E₀ : Type := AdjoinRoot g
  have _ : FiniteDimensional ℚ E₀ := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
  have hE₀_deg (p : ℕ) (hp : p ∈ S) (u : HeightOneSpectrum (𝓞 E₀))
      [u.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal] :
      D ≤ Module.finrank ((ratPlace p (hS_prime p hp)).adicCompletion ℚ)
        (u.adicCompletion E₀) := by
    let vp := ratPlace p (hS_prime p hp)
    let β : u.adicCompletion E₀ := algebraMap E₀ (u.adicCompletion E₀) (AdjoinRoot.root g)
    have hβ_root : aeval β (g.map (algebraMap ℚ (vp.adicCompletion ℚ))) = 0 := by
      have h0 : g.eval₂ (algebraMap ℚ E₀) (AdjoinRoot.root g) = 0 := AdjoinRoot.eval₂_root g
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (vp.adicCompletion ℚ) (u.adicCompletion E₀)).comp
          (algebraMap ℚ (vp.adicCompletion ℚ)) =
          (algebraMap E₀ (u.adicCompletion E₀)).comp (algebraMap ℚ E₀) :=
        RingHom.ext_rat _ _
      rw [hcomp]
      change g.eval₂ ((algebraMap E₀ (u.adicCompletion E₀)).comp (algebraMap ℚ E₀))
        (algebraMap E₀ (u.adicCompletion E₀) (AdjoinRoot.root g)) = 0
      rw [← Polynomial.hom_eval₂, h0, map_zero]
    have hmin :
        minpoly (vp.adicCompletion ℚ) β = g.map (algebraMap ℚ (vp.adicCompletion ℚ)) :=
      (minpoly.eq_of_irreducible_of_monic (hg_irr_local p hp) hβ_root (hg_mon.map _)).symm
    have hint : IsIntegral (vp.adicCompletion ℚ) β := Algebra.IsIntegral.isIntegral β
    have hadj_deg : Module.finrank (vp.adicCompletion ℚ)
        (IntermediateField.adjoin (vp.adicCompletion ℚ)
          ({β} : Set (u.adicCompletion E₀))) = D := by
      rw [IntermediateField.adjoin.finrank hint, hmin, hg_mon.natDegree_map,
        Polynomial.natDegree_X_pow_add_C]
    have hmul := Module.finrank_mul_finrank (vp.adicCompletion ℚ)
      (IntermediateField.adjoin (vp.adicCompletion ℚ) ({β} : Set (u.adicCompletion E₀)))
      (u.adicCompletion E₀)
    rw [hadj_deg] at hmul
    have hpos : 0 < Module.finrank
        (IntermediateField.adjoin (vp.adicCompletion ℚ) ({β} : Set (u.adicCompletion E₀)))
        (u.adicCompletion E₀) := Module.finrank_pos
    nlinarith
  -- Step 2: Adjoin `(4 * m)`-th roots of unity: `F₁ = CyclotomicField (4 * m) E₀`.
  have _ : NeZero (4 * m) := ⟨by positivity⟩
  let F₁ : Type := CyclotomicField (4 * m) E₀
  have _ : IsCyclotomicExtension {4 * m} E₀ F₁ :=
    CyclotomicField.isCyclotomicExtension (4 * m) E₀
  have _ : FiniteDimensional E₀ F₁ := IsCyclotomicExtension.finiteDimensional {4 * m} E₀ F₁
  have _ : NumberField F₁ := NumberField.of_module_finite E₀ F₁
  have _ : IsScalarTower ℚ E₀ F₁ :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp [map_ratCast]
  let ζ₀ : F₁ := IsCyclotomicExtension.zeta (4 * m) E₀ F₁
  have hζ₀ : IsPrimitiveRoot ζ₀ (4 * m) := IsCyclotomicExtension.zeta_spec (4 * m) E₀ F₁
  have hF₁_mu (p : ℕ) (hp : p ∈ S) : ∃ ζ : F₁, IsPrimitiveRoot ζ p := by
    have hp_dvd : p ∣ 4 * m :=
      (Finset.dvd_prod_of_mem id hp).trans (dvd_mul_left m 4)
    obtain ⟨k, hk⟩ := hp_dvd
    exact ⟨ζ₀ ^ k, hζ₀.pow (by positivity) (by linarith)⟩
  have hF₁_mu4 : ∃ ζ : F₁, IsPrimitiveRoot ζ 4 :=
    ⟨ζ₀ ^ m, hζ₀.pow (by positivity) (mul_comm 4 m)⟩
  have hF₁_deg (p : ℕ) (hp : p ∈ S) (v' : HeightOneSpectrum (𝓞 F₁))
      [v'.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal] :
      D ≤ Module.finrank ((ratPlace p (hS_prime p hp)).adicCompletion ℚ)
        (v'.adicCompletion F₁) := by
    let vp := ratPlace p (hS_prime p hp)
    let u : HeightOneSpectrum (𝓞 E₀) := v'.under (𝓞 E₀)
    have _ : v'.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
    have _ : u.asIdeal.LiesOver vp.asIdeal := by
      refine ⟨?_⟩
      change vp.asIdeal = (v'.asIdeal.under (𝓞 E₀)).under (𝓞 ℚ)
      rw [Ideal.under_under]
      exact Ideal.LiesOver.over
    have hmul := finrank_adicCompletion_tower vp u v'
    have h1 := hE₀_deg p hp u
    have hpos : 0 < Module.finrank (u.adicCompletion E₀) (v'.adicCompletion F₁) :=
      Module.finrank_pos
    nlinarith
  -- Step 3: Split one place `v'_p` above each `p ∈ S` via a quadratic field `F₀ = F₁(√a)`.
  choose vPrime hvPrime using fun p : S ↦
    exists_heightOneSpectrum_liesOver (L := F₁) (ratPlace p.1 (hS_prime p.1 p.2))
  obtain ⟨r, hr_ge, hr_pr⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  obtain ⟨u₀, hu₀⟩ := exists_heightOneSpectrum_liesOver (L := F₁) (ratPlace r hr_pr)
  have hu₀_ne (p : S) : u₀ ≠ vPrime p := by
    have _ : u₀.asIdeal.LiesOver (ratPlace r hr_pr).asIdeal := hu₀
    have _ : (vPrime p).asIdeal.LiesOver (ratPlace p.1 (hS_prime p.1 p.2)).asIdeal := hvPrime p
    have hrp : r ≠ p.1 := by
      have hle : p.1 ≤ S.sup id := Finset.le_sup (f := id) p.2
      omega
    exact ne_of_liesOver_ratPlace_ne hr_pr (hS_prime p.1 p.2) hrp
  obtain ⟨π_val, hπ_val⟩ := u₀.valuedAdicCompletion_surjective F₁ (WithZero.exp (-1))
  have hπ_mem : π_val ∈ u₀.adicCompletionIntegers F₁ := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hπ_val, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by norm_num)
  let π : u₀.adicCompletionIntegers F₁ := ⟨π_val, hπ_mem⟩
  let T : Finset (HeightOneSpectrum (𝓞 F₁)) := insert u₀ (Finset.univ.image vPrime)
  let target : ∀ v : HeightOneSpectrum (𝓞 F₁), v.adicCompletionIntegers F₁ := fun v ↦
    if hv : v = u₀ then hv ▸ π else 1
  let prec : HeightOneSpectrum (𝓞 F₁) → ℕ := fun v ↦
    if v = u₀ then 2
    else
      have _ : Finite (𝓞 F₁ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      2 * TauCeti.natCastValuation (v.adicCompletion F₁) 2 (by norm_num) + 1
  obtain ⟨a₀, ha₀⟩ :=
    HeightOneSpectrum.exists_forall_valued_sub_le (R := 𝓞 F₁) (K := F₁) T target prec
  let a : F₁ := algebraMap (𝓞 F₁) F₁ a₀
  -- At `u₀`, `a` has valuation `exp (-1)`, so `a` is not a square in `(F₁)_{u₀}` or `F₁`.
  have ha_u₀ : u₀.valuation F₁ a = WithZero.exp (-1) := by
    have hdiff := ha₀ u₀ (Finset.mem_insert_self _ _)
    simp only [target, prec, ↓reduceDIte, ↓reduceIte] at hdiff
    have hlt :
        Valued.v ((π : u₀.adicCompletion F₁) -
          algebraMap (𝓞 F₁) (u₀.adicCompletion F₁) a₀) <
          Valued.v (π : u₀.adicCompletion F₁) := by
      refine hdiff.trans_lt ?_
      change WithZero.exp (-(2 : ℤ)) < Valued.v π_val
      rw [hπ_val, WithZero.exp_lt_exp]
      norm_num
    have hval_a :
        Valued.v (algebraMap (𝓞 F₁) (u₀.adicCompletion F₁) a₀) = WithZero.exp (-1) := by
      have hrew : algebraMap (𝓞 F₁) (u₀.adicCompletion F₁) a₀ =
          (π : u₀.adicCompletion F₁) -
            ((π : u₀.adicCompletion F₁) -
              algebraMap (𝓞 F₁) (u₀.adicCompletion F₁) a₀) := by
        ring
      rw [hrew, Valuation.map_sub_eq_of_lt_left _ hlt]
      exact hπ_val
    have hcomp : algebraMap (𝓞 F₁) (u₀.adicCompletion F₁) a₀ =
        algebraMap F₁ (u₀.adicCompletion F₁) a := by
      simp [a, IsScalarTower.algebraMap_apply (𝓞 F₁) F₁ (u₀.adicCompletion F₁)]
    rw [hcomp] at hval_a
    change Valued.v ((a : F₁) : u₀.adicCompletion F₁) = WithZero.exp (-1) at hval_a
    rwa [u₀.valuedAdicCompletion_eq_valuation'] at hval_a
  have hnsq_a : ¬ IsSquare a := by
    intro hsq
    exact u₀.not_isSquare_adicCompletion_of_valuation_eq_exp_of_not_even
      a (-1) (by decide) ha_u₀ (hsq.map (algebraMap F₁ (u₀.adicCompletion F₁)))
  let q : F₁[X] := X ^ 2 - C a
  have hq_irr : Irreducible q := irreducible_X_sq_sub_C_of_not_isSquare hnsq_a
  have _ : Fact (Irreducible q) := ⟨hq_irr⟩
  let F₀ : Type := AdjoinRoot q
  have _ : FiniteDimensional F₁ F₀ := (AdjoinRoot.powerBasis hq_irr.ne_zero).finite
  have _ : NumberField F₀ := NumberField.of_module_finite F₁ F₀
  have _ : IsGalois F₁ F₀ := isGalois_adjoinRoot_X_sq_sub_C hq_irr
  have _ : IsScalarTower ℚ F₁ F₀ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by simp [map_ratCast]
  have hfin_F₀ : Module.finrank F₁ F₀ = 2 := by
    rw [(AdjoinRoot.powerBasis hq_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_X_pow_sub_C]
  refine ⟨F₀, inferInstance, inferInstance, fun p hp ↦ ?_⟩
  let pS : S := ⟨p, hp⟩
  let v' : HeightOneSpectrum (𝓞 F₁) := vPrime pS
  have _ : v'.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal := hvPrime pS
  have hv'_ne : v' ≠ u₀ := (hu₀_ne pS).symm
  have _ : Finite (𝓞 F₁ ⧸ v'.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v'.ne_bot
  -- At `v'`, `a` lies in the deep unit filtration, hence is a square in `(F₁)_{v'}`.
  have hsq_v' : IsSquare (algebraMap F₁ (v'.adicCompletion F₁) a) := by
    have hdiff := ha₀ v'
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ pS)))
    simp only [target, prec, hv'_ne, ↓reduceDIte, ↓reduceIte] at hdiff
    have hcomp : algebraMap (𝓞 F₁) (v'.adicCompletion F₁) a₀ =
        algebraMap F₁ (v'.adicCompletion F₁) a := by
      simp [a, IsScalarTower.algebraMap_apply (𝓞 F₁) F₁ (v'.adicCompletion F₁)]
    set N := 2 * TauCeti.natCastValuation (v'.adicCompletion F₁) 2 (by norm_num) + 1
    have hdiff' :
        Valued.v (algebraMap F₁ (v'.adicCompletion F₁) a - 1) ≤
          WithZero.exp (-(N : ℤ)) := by
      rw [Valuation.map_sub_swap, ← hcomp]
      exact hdiff
    have hlt1 :
        Valued.v (algebraMap F₁ (v'.adicCompletion F₁) a - 1) <
          Valued.v (1 : v'.adicCompletion F₁) := by
      rw [map_one, ← WithZero.exp_zero]
      exact hdiff'.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
    have hval1 : Valued.v (algebraMap F₁ (v'.adicCompletion F₁) a) = 1 := by
      have hrew : algebraMap F₁ (v'.adicCompletion F₁) a =
          1 + (algebraMap F₁ (v'.adicCompletion F₁) a - 1) := by ring
      rw [hrew, Valuation.map_add_eq_of_lt_left _ hlt1, map_one]
    have ha_ne0 : algebraMap F₁ (v'.adicCompletion F₁) a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hval1
      exact zero_ne_one hval1
    let ua : (v'.adicCompletion F₁)ˣ := Units.mk0 _ ha_ne0
    have hua_mem : ua ∈ TauCeti.unitFiltration (v'.adicCompletion F₁) N :=
      (v'.mem_unitFiltration_adicCompletion_iff (K := F₁)).mpr ⟨hval1, hdiff'⟩
    obtain ⟨ub, hub⟩ :=
      TauCeti.unitFiltration_le_range_powMonoidHom_two (K := v'.adicCompletion F₁)
        (by norm_num) hua_mem
    refine ⟨(ub : v'.adicCompletion F₁), ?_⟩
    have hcoe := congrArg (fun u : (v'.adicCompletion F₁)ˣ ↦ (u : v'.adicCompletion F₁)) hub
    simpa [powMonoidHom, sq, ua] using hcoe.symm
  -- Every place `w` of `F₀` above `v'` has local degree `1` over `v'`.
  have hdeg1 (w : HeightOneSpectrum (𝓞 F₀)) [w.asIdeal.LiesOver v'.asIdeal] :
      Module.finrank (v'.adicCompletion F₁) (w.adicCompletion F₀) = 1 := by
    let α : F₀ := AdjoinRoot.root q
    have hα_gen : IntermediateField.adjoin F₁ ({α} : Set F₀) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have htop : Algebra.adjoin F₁ ({α} : Set F₀) = ⊤ := by
        rw [show α = (AdjoinRoot.powerBasis hq_irr.ne_zero).gen from
          (AdjoinRoot.powerBasis_gen hq_irr.ne_zero).symm]
        exact (AdjoinRoot.powerBasis hq_irr.ne_zero).adjoin_gen_eq_top
      have hmem : x ∈ Algebra.adjoin F₁ ({α} : Set F₀) := htop.symm ▸ Algebra.mem_top
      change x ∈ (IntermediateField.adjoin F₁ ({α} : Set F₀)).toSubalgebra
      rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun y _ ↦ (Algebra.IsIntegral.isIntegral y).isAlgebraic)]
    obtain ⟨b, hb⟩ := hsq_v'
    refine HeightOneSpectrum.finrank_adicCompletion_eq_one_of_adjoin_eq_top v' w hα_gen ?_
    rintro _ rfl
    let αw : w.adicCompletion F₀ := algebraMap F₀ (w.adicCompletion F₀) α
    let bw : w.adicCompletion F₀ := algebraMap (v'.adicCompletion F₁) (w.adicCompletion F₀) b
    have hα2 : α ^ 2 = algebraMap F₁ F₀ a := by
      have h0 : aeval α q = 0 := by
        rw [Polynomial.aeval_def]
        exact AdjoinRoot.eval₂_root q
      have : α ^ 2 - algebraMap F₁ F₀ a = 0 := by simpa [q] using h0
      exact sub_eq_zero.mp this
    have hsq_eq : αw ^ 2 = bw ^ 2 := by
      have h1 : αw ^ 2 = algebraMap F₀ (w.adicCompletion F₀) (algebraMap F₁ F₀ a) := by
        rw [← map_pow, hα2]
      have h2 : algebraMap F₀ (w.adicCompletion F₀) (algebraMap F₁ F₀ a) =
          algebraMap (v'.adicCompletion F₁) (w.adicCompletion F₀)
            (algebraMap F₁ (v'.adicCompletion F₁) a) := by
        rw [← IsScalarTower.algebraMap_apply F₁ F₀ (w.adicCompletion F₀),
          ← IsScalarTower.algebraMap_apply F₁ (v'.adicCompletion F₁) (w.adicCompletion F₀)]
      rw [h1, h2, hb, map_mul, sq]
    have hprod0 : (αw - bw) * (αw + bw) = 0 := by linear_combination hsq_eq
    rcases mul_eq_zero.mp hprod0 with hsub | hadd
    · exact ⟨b, (sub_eq_zero.mp hsub).symm⟩
    · exact ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hadd).symm⟩
  -- Since `∑_{w ∣ v'} 1 = [F₀ : F₁] = 2`, there are two distinct places `w₁ ≠ w₂` over `v'`.
  let _ : Fintype {w : HeightOneSpectrum (𝓞 F₀) // w.asIdeal.LiesOver v'.asIdeal} :=
    Fintype.ofFinite _
  have hsum := v'.sum_finrank_adicCompletion_of_finite (K := F₁) (B := 𝓞 F₀) (L := F₀)
  have hcard2 :
      Fintype.card {w : HeightOneSpectrum (𝓞 F₀) // w.asIdeal.LiesOver v'.asIdeal} = 2 := by
    have hsum1 : ∑ w : {w : HeightOneSpectrum (𝓞 F₀) // w.asIdeal.LiesOver v'.asIdeal},
        Module.finrank (v'.adicCompletion F₁) (w.1.adicCompletion F₀) =
        Fintype.card {w : HeightOneSpectrum (𝓞 F₀) // w.asIdeal.LiesOver v'.asIdeal} := by
      have hcongr : ∑ w : {w : HeightOneSpectrum (𝓞 F₀) // w.asIdeal.LiesOver v'.asIdeal},
          Module.finrank (v'.adicCompletion F₁) (w.1.adicCompletion F₀) =
          ∑ _w : {w : HeightOneSpectrum (𝓞 F₀) // w.asIdeal.LiesOver v'.asIdeal}, 1 :=
        Finset.sum_congr rfl fun w _ ↦ @hdeg1 w.1 w.2
      rw [hcongr]
      simp
    rw [← hsum1, hsum, hfin_F₀]
  obtain ⟨w₁, w₂, hw_ne⟩ := Fintype.one_lt_card_iff.mp (hcard2 ▸ (by decide : 1 < 2))
  have hw₁_over : w₁.1.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal := by
    refine ⟨?_⟩
    have _ := w₁.2
    rw [← Ideal.under_under (A := 𝓞 ℚ) (B := 𝓞 F₁) (C := 𝓞 F₀),
      ← Ideal.LiesOver.over (P := w₁.1.asIdeal) (p := v'.asIdeal)]
    exact Ideal.LiesOver.over
  have hw₂_over : w₂.1.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal := by
    refine ⟨?_⟩
    have _ := w₂.2
    rw [← Ideal.under_under (A := 𝓞 ℚ) (B := 𝓞 F₁) (C := 𝓞 F₀),
      ← Ideal.LiesOver.over (P := w₂.1.asIdeal) (p := v'.asIdeal)]
    exact Ideal.LiesOver.over
  have hdeg_lift (w : {w : HeightOneSpectrum (𝓞 F₀) // w.asIdeal.LiesOver v'.asIdeal})
      (hw_over : w.1.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal) :
      D ≤ Module.finrank ((ratPlace p (hS_prime p hp)).adicCompletion ℚ)
        (w.1.adicCompletion F₀) := by
    have _ : w.1.asIdeal.LiesOver v'.asIdeal := w.2
    have _ : w.1.asIdeal.LiesOver (ratPlace p (hS_prime p hp)).asIdeal := hw_over
    have hmul := finrank_adicCompletion_tower (ratPlace p (hS_prime p hp)) v' w.1
    have h1 := hF₁_deg p hp v'
    have hpos : 0 < Module.finrank (v'.adicCompletion F₁) (w.1.adicCompletion F₀) :=
      Module.finrank_pos
    nlinarith
  have hmu_lift (w : HeightOneSpectrum (𝓞 F₀)) {k : ℕ}
      (h : ∃ ζ : F₁, IsPrimitiveRoot ζ k) :
      ∃ ζ : w.adicCompletion F₀, IsPrimitiveRoot ζ k := by
    obtain ⟨ζ, hζ⟩ := h
    let φ : F₁ →+* w.adicCompletion F₀ :=
      (algebraMap F₀ (w.adicCompletion F₀)).comp (algebraMap F₁ F₀)
    exact ⟨φ ζ, hζ.map_of_injective φ.injective⟩
  exact ⟨w₁.1, w₂.1, hw₁_over, hw₂_over, fun h ↦ hw_ne (Subtype.ext h),
    hdeg_lift w₁ hw₁_over, hdeg_lift w₂ hw₂_over,
    hmu_lift w₁.1 (hF₁_mu p hp), hmu_lift w₂.1 (hF₁_mu p hp),
    fun _ ↦ hmu_lift w₁.1 hF₁_mu4, fun _ ↦ hmu_lift w₂.1 hF₁_mu4⟩

end BaseNumberField

end TauCeti.Algebra

end
