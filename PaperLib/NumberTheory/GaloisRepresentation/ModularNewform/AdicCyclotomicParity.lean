module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.Tactic.Ring

/-!
# Adic Cyclotomic Continuity, Oddness, and Good-Prime Frobenius Evaluation

For a number field `K` and a height-one prime `𝔭` of `𝓞 K`, this module establishes the complete
local-global characterization of the `𝔭`-adic cyclotomic character
`adicCyclotomicChar 𝔭 : Gal(ℚ̄/ℚ) →* (𝔭.adicCompletion K)ˣ`:

1. **Continuity**: `σ ↦ (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion K)` is continuous with respect
   to the Krull topology on `Gal(ℚ̄/ℚ)` and the `𝔭`-adic topology on `𝔭.adicCompletion K`.
2. **Archimedean oddness**: every archimedean complex conjugation `c` in `Gal(ℚ̄/ℚ)` satisfies
   `(adicCyclotomicChar 𝔭 c : 𝔭.adicCompletion K) = -1`.
3. **Unramifiedness and Frobenius value away from `𝔭`**: for every rational prime `ℓ` with
   `(ℓ : 𝓞 K) ∉ 𝔭.asIdeal` and every prime ideal `Q` of `𝓞_ℚ̄` lying over `(ℓ)ℤ`, the inertia
   subgroup `Q.inertia Gal(ℚ̄/ℚ)` lies in `(adicCyclotomicChar 𝔭).ker`, and every arithmetic
   Frobenius automorphism `σ` at `Q` satisfies
   `(adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion K) = (ℓ : 𝔭.adicCompletion K)`.

## Main results

* `AdicCyclotomicParity.continuous_adicCyclotomicChar_val`:
  continuity of `adicCyclotomicChar 𝔭` into `𝔭.adicCompletion K`.
* `AdicCyclotomicParity.adicCyclotomicChar_archimedeanConj`:
  oddness `(adicCyclotomicChar 𝔭 c : 𝔭.adicCompletion K) = -1` on archimedean complex conjugations.
* `AdicCyclotomicParity.adicCyclotomicChar_inertia_le_ker`,
  `AdicCyclotomicParity.adicCyclotomicChar_isArithFrobAt`:
  unramifiedness and arithmetic Frobenius evaluation away from `residuePrime 𝔭`.
* `AdicCyclotomicParity.adicCyclotomicChar_continuous_odd_frobenius`:
  combined continuity, archimedean oddness, and good-prime Frobenius theorem.

## References

* J.-P. Serre, *Abelian ℓ-Adic Representations and Elliptic Curves*, W. A. Benjamin (1968), Ch. I.
* P. Deligne, *Formes modulaires et représentations ℓ-adiques*, Séminaire Bourbaki, Exp. 355,
  Lecture Notes in Math. **179**, Springer (1971), 139–172.
-/

public section

open IsDedekindDomain PaperLib.GaloisRepresentation.ModularNewform
open scoped NumberField

namespace PaperLib.GaloisRepresentation.ModularNewform.AdicCyclotomicParity

/-! ### 1. Krull-to-Adic Continuity and Archimedean Complex Conjugation -/

/-- Underlying scalar map `σ ↦ (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion K)` is continuous. -/
theorem continuous_adicCyclotomicChar_val {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Continuous (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦
      (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion K)) := by
  have heq : (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦
      (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion K)) =
      (padicIntToAdicCompletion 𝔭) ∘ Units.val ∘
        ((cyclotomicCharacter (AlgebraicClosure ℚ) (residuePrime 𝔭)).comp
          (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
            (AlgebraicClosure ℚ))) := by
    funext σ
    rfl
  rw [heq]
  exact (continuous_padicIntToAdicCompletion 𝔭).comp
    (Units.continuous_val.comp
      (cyclotomicCharacter.continuous (residuePrime 𝔭) ℚ (AlgebraicClosure ℚ)))

private theorem archimedeanConj_mul_self_of_pow_eq_one
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hc : AlgebraicClosure.IsArchimedeanConj c) {m : ℕ} (hm : 0 < m)
    {t : AlgebraicClosure ℚ} (ht : t ^ m = 1) :
    c t * t = 1 := by
  rcases hc with ⟨ι, hι⟩
  apply ι.injective
  have hpow : (ι t) ^ m = 1 := by
    rw [← map_pow, ht, map_one]
  have hnorm_pow : ‖ι t‖ ^ m = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖ι t‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp hnorm_pow
  rw [map_mul, hι t, mul_comm, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow, map_one]

/-- Every archimedean complex conjugation `c` maps to `-1` under `adicCyclotomicChar 𝔭`. -/
theorem adicCyclotomicChar_archimedeanConj {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K))
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hc : AlgebraicClosure.IsArchimedeanConj c) :
    (adicCyclotomicChar 𝔭 c : 𝔭.adicCompletion K) = -1 := by
  have hneg : cyclotomicCharacter (AlgebraicClosure ℚ) (residuePrime 𝔭) c.toRingEquiv = -1 := by
    refine TauCeti.cyclotomicCharacter_eq_neg_one (residuePrime 𝔭) fun n t ht ↦ ?_
    exact archimedeanConj_mul_self_of_pow_eq_one hc
      (pow_pos (prime_residuePrime 𝔭).pos n) ht
  rw [coe_adicCyclotomicChar_apply, hneg, Units.val_neg, Units.val_one, map_neg, map_one]

/-! ### 2. Separability of Prime-Power Roots of Unity Modulo Prime-to-`p` Ideals -/

private theorem eq_of_pow_prime_pow_eq_one_of_sub_mem {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] {n : ℕ} {x y : 𝓞 (AlgebraicClosure ℚ)}
    (hx : x ^ p ^ n = 1) (hy : y ^ p ^ n = 1) (hxy : x - y ∈ Q) :
    x = y := by
  have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
  have hy_inv : y * y ^ (p ^ n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hpn_pos, hy]
  let y_inv : 𝓞 (AlgebraicClosure ℚ) := y ^ (p ^ n - 1)
  let z : 𝓞 (AlgebraicClosure ℚ) := x * y_inv
  have hzy : z * y = x := by
    calc
      z * y = x * (y * y_inv) := by ring
      _ = x * 1 := by rw [hy_inv]
      _ = x := mul_one x
  have hz_pow : z ^ p ^ n = 1 := by
    calc
      z ^ p ^ n = x ^ p ^ n * (y ^ p ^ n) ^ (p ^ n - 1) := by
        dsimp only [z, y_inv]
        rw [mul_pow, ← pow_mul, mul_comm (p ^ n - 1) (p ^ n), pow_mul]
      _ = 1 := by rw [hx, hy, one_pow, mul_one]
  have hz_mod : z - 1 ∈ Q := by
    have hmul : (x - y) * y_inv ∈ Q := Q.mul_mem_right y_inv hxy
    have hsub : (x - y) * y_inv = z - 1 := by
      calc
        (x - y) * y_inv = x * y_inv - y * y_inv := sub_mul x y y_inv
        _ = z - 1 := by rw [hy_inv]
    rwa [hsub] at hmul
  have hgeom : (∑ i ∈ Finset.range (p ^ n), z ^ i) * (z - 1) = 0 := by
    rw [geom_sum_mul, hz_pow, sub_self]
  rcases mul_eq_zero.mp hgeom with hsum | hz1
  · exfalso
    have hq_z : Ideal.Quotient.mk Q z = 1 :=
      Ideal.Quotient.eq.mpr (by simpa using hz_mod)
    have hq_sum : Ideal.Quotient.mk Q (∑ i ∈ Finset.range (p ^ n), z ^ i) =
        ((p ^ n : ℕ) : 𝓞 (AlgebraicClosure ℚ) ⧸ Q) := by
      simp [map_sum, map_pow, hq_z]
    rw [hsum, map_zero] at hq_sum
    have hmemZ : ((p ^ n : ℕ) : ℤ) ∈ Q.under ℤ := by
      rw [Ideal.mem_under, map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq_sum.symm
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)}),
      Ideal.mem_span_singleton] at hmemZ
    have hdvd : ℓ ∣ p := hℓ.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hmemZ)
    exact hℓp ((hp.dvd_iff_eq hℓ.ne_one).mp hdvd).symm
  · rw [← hzy, sub_eq_zero.mp hz1, one_mul]

/-- Inertia at `Q ∣ (ℓ)` lies in `(adicCyclotomicChar 𝔭).ker` whenever `(ℓ : 𝓞 K) ∉ 𝔭.asIdeal`. -/
theorem adicCyclotomicChar_inertia_le_ker {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ𝔭 : (ℓ : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ (adicCyclotomicChar 𝔭).ker := by
  have hℓp : ℓ ≠ residuePrime 𝔭 := (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mp hℓ𝔭
  intro τ hτ
  rw [MonoidHom.mem_ker]
  have hcyc : cyclotomicCharacter (AlgebraicClosure ℚ) (residuePrime 𝔭) τ.toRingEquiv = 1 := by
    rw [TauCeti.cyclotomicCharacter_eq_one_iff (residuePrime 𝔭)]
    intro n t ht
    let p := residuePrime 𝔭
    have hp : p.Prime := prime_residuePrime 𝔭
    let tO : 𝓞 (AlgebraicClosure ℚ) :=
      ⟨t, ⟨Polynomial.X ^ p ^ n - 1,
        Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero n hp.ne_zero), by simp [p, ht]⟩⟩
    have htO_val : algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) tO = t := rfl
    have htO_pow : tO ^ p ^ n = 1 := Subtype.ext ht
    have hτtO_pow : (τ • tO) ^ p ^ n = 1 := by
      apply Subtype.ext
      change (τ t) ^ p ^ n = 1
      rw [← map_pow, ht, map_one]
    have heq := congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
      (eq_of_pow_prime_pow_eq_one_of_sub_mem hp hℓ hℓp Q hτtO_pow htO_pow
        (Ideal.mem_inertia.mp hτ tO))
    simpa [htO_val] using heq
  apply Units.ext
  rw [coe_adicCyclotomicChar_apply, hcyc, Units.val_one, map_one, Units.val_one]

/-- Arithmetic Frobenius at `Q ∣ (ℓ)` maps to `(ℓ : K_𝔭)` under `adicCyclotomicChar 𝔭` whenever
`(ℓ : 𝓞 K) ∉ 𝔭.asIdeal`. -/
theorem adicCyclotomicChar_isArithFrobAt {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ𝔭 : (ℓ : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion K) = (ℓ : 𝔭.adicCompletion K) := by
  have hℓp : ℓ ≠ residuePrime 𝔭 := (prime_natCast_notMem_asIdeal_iff_ne 𝔭 hℓ).mp hℓ𝔭
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv).trans (Nat.card_zmod ℓ)
  have hcyc : (cyclotomicCharacter (AlgebraicClosure ℚ) (residuePrime 𝔭) σ.toRingEquiv :
      ℤ_[residuePrime 𝔭]) = ℓ := by
    refine TauCeti.coe_cyclotomicCharacter_eq_natCast (residuePrime 𝔭) fun n t ht ↦ ?_
    let p := residuePrime 𝔭
    have hp : p.Prime := prime_residuePrime 𝔭
    let tO : 𝓞 (AlgebraicClosure ℚ) :=
      ⟨t, ⟨Polynomial.X ^ p ^ n - 1,
        Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero n hp.ne_zero), by simp [p, ht]⟩⟩
    have htO_val : algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) tO = t := rfl
    have htO_one : tO ^ p ^ n = 1 := Subtype.ext ht
    have htO_pow : (tO ^ ℓ) ^ p ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, htO_one, one_pow]
    have hσtO_pow : (σ • tO) ^ p ^ n = 1 := by
      apply Subtype.ext
      change (σ t) ^ p ^ n = 1
      rw [← map_pow, ht, map_one]
    have hmem : σ • tO - tO ^ ℓ ∈ Q := by
      have h := hσ tO
      rwa [MulSemiringAction.toAlgHom_apply, hcard] at h
    have heq := congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
      (eq_of_pow_prime_pow_eq_one_of_sub_mem hp hℓ hℓp Q hσtO_pow htO_pow hmem)
    simpa [htO_val] using heq
  rw [coe_adicCyclotomicChar_apply, hcyc, map_natCast]

/-! ### 3. Combined Continuity, Parity, and Frobenius Theorem -/

/-- Complete Krull continuity, archimedean oddness, and good-prime inertia/Frobenius
evaluation of `adicCyclotomicChar 𝔭` over `𝔭.adicCompletion K`. -/
theorem adicCyclotomicChar_continuous_odd_frobenius {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Continuous (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦
      (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion K)) ∧
    (∀ c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      AlgebraicClosure.IsArchimedeanConj c →
      (adicCyclotomicChar 𝔭 c : 𝔭.adicCompletion K) = -1) ∧
    ∀ (ℓ : ℕ), ℓ.Prime → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
        [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
          (adicCyclotomicChar 𝔭).ker ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          (adicCyclotomicChar 𝔭 σ : 𝔭.adicCompletion K) = (ℓ : 𝔭.adicCompletion K) :=
  ⟨continuous_adicCyclotomicChar_val 𝔭,
    fun _ hc ↦ adicCyclotomicChar_archimedeanConj 𝔭 hc,
    fun _ hℓ hℓ𝔭 Q _ _ ↦
      ⟨adicCyclotomicChar_inertia_le_ker 𝔭 hℓ hℓ𝔭 Q,
        fun _ hσ ↦ adicCyclotomicChar_isArithFrobAt 𝔭 hℓ hℓ𝔭 Q hσ⟩⟩

end PaperLib.GaloisRepresentation.ModularNewform.AdicCyclotomicParity

end
