module

public import PaperLib.AlgebraicGeometry.Variety.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative
public import TauCeti.AlgebraicGeometry.Frobenius.Finite

import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.Cohomology.DifferentialsBaseChange
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.RingTheory.Flat.QuotientRegular
import TauCeti.RingTheory.Jacobson.FiniteType
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Closed-Point Reduction of Finite-Type Schemes over `ℤ`

This module develops closed-point reduction tools for finitely generated `ℤ`-subalgebras `A ⊆ k`
of a field and finite-type algebras and schemes over `Spec (.of A)`.

## Main declarations

* `AlgebraicGeometry.finite_quotient_of_isMaximal`,
  `AlgebraicGeometry.finite_residueField_of_isClosed`,
  `AlgebraicGeometry.prime_ringChar_quotient_of_isMaximal`,
  `AlgebraicGeometry.prime_ringChar_residueField_of_isClosed`,
  `AlgebraicGeometry.not_ringChar_dvd_of_isUnit_natCast`,
  `AlgebraicGeometry.exists_adjoinInv_prime_not_dvd`: finiteness and positive prime
  characteristic of closed-point residue fields over finite-type `ℤ`-algebras, and prime
  avoidance by inverting nonzero integers.
* `AlgebraicGeometry.eq_zero_of_mod_prime_infinite`,
  `AlgebraicGeometry.rat_eq_zero_of_clear_denom_mod_prime_infinite`,
  `AlgebraicGeometry.exists_closedPoint_lift_of_fg`,
  `AlgebraicGeometry.exists_closedPoint_ringChar_eq_for_cofinite_primes`,
  `AlgebraicGeometry.exists_adjoinInv_forall_infinite_primes`: vanishing from infinitely many
  prime reductions, closed-point lifting under finitely generated algebra enlargements,
  realization of all sufficiently large primes, and the prime pigeonhole principle.
* `AlgebraicGeometry.exists_adjoinInv_isSMulRegular_and_flat_quotient`,
  `AlgebraicGeometry.mem_nonZeroDivisors_fiber_of_flat_quotient`,
  `AlgebraicGeometry.isRegularRing_fiber_of_smooth`,
  `AlgebraicGeometry.isFinite_frobenius_fiber_of_isClosed`: relative non-zero-divisor spreading,
  regularity of smooth closed-point fibers, and `F`-finiteness on closed-point fibers.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### 1. Closed Points and Finite Residue Fields of Finite-Type `ℤ`-Algebras -/

section FiniteResidueFields

private lemma finite_of_moduleFinite_int_field (κ : Type*) [Field κ] [Module.Finite ℤ κ] :
    Finite κ := by
  have hne : ringChar κ ≠ 0 := by
    intro h0
    have hcz : CharZero κ := @CharP.charP_to_charZero κ _ (h0 ▸ ringChar.charP κ)
    have hint : _root_.IsIntegral ℤ ((2 : κ)⁻¹) := Algebra.IsIntegral.isIntegral _
    obtain ⟨f, hmonic, heval⟩ := hint
    let n : ℕ := f.natDegree
    have htwo_ne : (2 : κ) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℤ) ≠ 0)
    have hmul : (2 : κ) ^ n * Polynomial.eval₂ (algebraMap ℤ κ) ((2 : κ)⁻¹) f = 0 := by
      rw [heval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
    have hsplit : (∑ i ∈ Finset.range (n + 1),
        (2 : κ) ^ n * ((f.coeff i : κ) * ((2 : κ)⁻¹) ^ i)) =
        (1 : κ) + (2 : κ) * (∑ i ∈ Finset.range n,
          (f.coeff i : κ) * (2 : κ) ^ (n - 1 - i)) := by
      rw [Finset.sum_range_succ, add_comm]
      congr 1
      · rw [hmonic.coeff_natDegree, Int.cast_one, one_mul, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero n htwo_ne)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hexp : n = 1 + (n - 1 - i) + i := by omega
        rw [inv_pow]
        have hpow : (2 : κ) ^ n * ((2 : κ) ^ i)⁻¹ = (2 : κ) * (2 : κ) ^ (n - 1 - i) := by
          conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero i htwo_ne), mul_one]
        calc (2 : κ) ^ n * ((f.coeff i : κ) * ((2 : κ) ^ i)⁻¹)
            = (f.coeff i : κ) * ((2 : κ) ^ n * ((2 : κ) ^ i)⁻¹) := by ring
          _ = (f.coeff i : κ) * ((2 : κ) * (2 : κ) ^ (n - 1 - i)) := by rw [hpow]
          _ = (2 : κ) * ((f.coeff i : κ) * (2 : κ) ^ (n - 1 - i)) := by ring
    let m : ℤ := ∑ i ∈ Finset.range n, f.coeff i * (2 : ℤ) ^ (n - 1 - i)
    have hm_cast : ((1 + 2 * m : ℤ) : κ) = 0 := by
      have hcast : ((1 + 2 * m : ℤ) : κ) =
          (1 : κ) + (2 : κ) * (∑ i ∈ Finset.range n, (f.coeff i : κ) * (2 : κ) ^ (n - 1 - i)) := by
        simp [m]
      rw [hcast, ← hsplit]
      exact hmul
    have hm_zero : (1 + 2 * m : ℤ) = 0 := Int.cast_eq_zero.mp hm_cast
    omega
  have hp_prime : Nat.Prime (ringChar κ) :=
    (CharP.char_is_prime_or_zero κ (ringChar κ)).resolve_right hne
  have _ : Fact (ringChar κ).Prime := ⟨hp_prime⟩
  have _ : CharP κ (ringChar κ) := ringChar.charP κ
  have _ : NeZero (ringChar κ) := ⟨hp_prime.ne_zero⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := κ)
  let _ : Algebra (ZMod (ringChar κ)) κ := ZMod.algebra κ (ringChar κ)
  let f : (s → ZMod (ringChar κ)) → κ := fun c ↦ ∑ x : s, c x • (x.1 : κ)
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ Submodule.span ℤ (s : Set κ) := by rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨g, _, rfl⟩ := hy
    refine ⟨fun x ↦ (g x.1 : ZMod (ringChar κ)), ?_⟩
    dsimp only [f]
    rw [← Finset.sum_coe_sort s (fun x ↦ g x • x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Algebra.smul_def, map_intCast, zsmul_eq_mul]
  exact Finite.of_surjective f hsurj

/-- The quotient of a finitely generated `ℤ`-algebra by any maximal ideal is a finite field. -/
theorem finite_quotient_of_isMaximal {A : Type*} [CommRing A] [Algebra.FiniteType ℤ A]
    (𝔪 : Ideal A) [𝔪.IsMaximal] : Finite (A ⧸ 𝔪) := by
  have _ : IsJacobsonRing ℤ := Cohomology.DifferentialsBaseChange.isJacobsonRing_int
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : Algebra.FiniteType ℤ (A ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ 𝔪) Ideal.Quotient.mk_surjective
  have _ : Module.Finite ℤ (A ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ 𝔪)
  exact finite_of_moduleFinite_int_field (A ⧸ 𝔪)

/-- At any closed point `t` of `Spec (.of A)` for a finite-type `ℤ`-algebra `A`, the residue
field at `t` is finite. -/
theorem finite_residueField_of_isClosed {A : Type u} [CommRing A] [Algebra.FiniteType ℤ A]
    {t : Spec (.of A)} (ht : IsClosed ({t} : Set (Spec (.of A)))) :
    Finite ((Spec (.of A)).residueField t) := by
  have _ : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
  have _ : Finite (A ⧸ t.asIdeal) := finite_quotient_of_isMaximal t.asIdeal
  let e := (Scheme.Spec.residueFieldIso (.of A) t).commRingCatIsoToRingEquiv
  exact Finite.of_equiv t.asIdeal.ResidueField e.symm.toEquiv

/-- Every finite field has prime ring characteristic. -/
theorem prime_ringChar_of_finite_field (κ : Type*) [Field κ] [Finite κ] :
    Nat.Prime (ringChar κ) := by
  refine (CharP.char_is_prime_or_zero κ (ringChar κ)).resolve_right fun h0 ↦ ?_
  have _ : CharZero κ := @CharP.charP_to_charZero κ _ (h0 ▸ ringChar.charP κ)
  obtain ⟨n, m, hnm, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (n : κ))
  exact hnm (Nat.cast_injective heq)

/-- For a finitely generated `ℤ`-algebra `A` and maximal ideal `𝔪`, `ringChar (A ⧸ 𝔪)` is prime. -/
theorem prime_ringChar_quotient_of_isMaximal {A : Type*} [CommRing A] [Algebra.FiniteType ℤ A]
    (𝔪 : Ideal A) [𝔪.IsMaximal] : Nat.Prime (ringChar (A ⧸ 𝔪)) := by
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : Finite (A ⧸ 𝔪) := finite_quotient_of_isMaximal 𝔪
  exact prime_ringChar_of_finite_field (A ⧸ 𝔪)

/-- At any closed point `t` of `Spec (.of A)` (`[Algebra.FiniteType ℤ A]`), the residue field
characteristic `ringChar ((Spec (.of A)).residueField t)` is prime. -/
theorem prime_ringChar_residueField_of_isClosed {A : Type u} [CommRing A] [Algebra.FiniteType ℤ A]
    {t : Spec (.of A)} (ht : IsClosed ({t} : Set (Spec (.of A)))) :
    Nat.Prime (ringChar ((Spec (.of A)).residueField t)) := by
  have _ : Finite ((Spec (.of A)).residueField t) := finite_residueField_of_isClosed ht
  exact prime_ringChar_of_finite_field ((Spec (.of A)).residueField t)

/-- If `(d : R)` is a unit in `R`, then for every maximal ideal `𝔪` of `R`, `ringChar (R ⧸ 𝔪)`
does not divide `d`. -/
theorem not_ringChar_dvd_of_isUnit_natCast {R : Type*} [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal]
    {d : ℕ} (hd : IsUnit (d : R)) : ¬ ringChar (R ⧸ 𝔪) ∣ d := by
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  intro ⟨q, hq⟩
  have hunit : IsUnit ((d : R ⧸ 𝔪)) := by
    simpa only [map_natCast] using hd.map (Ideal.Quotient.mk 𝔪)
  have hzero : (d : R ⧸ 𝔪) = 0 := by
    rw [hq, Nat.cast_mul, CharP.cast_eq_zero (R ⧸ 𝔪) (ringChar (R ⧸ 𝔪)), zero_mul]
  exact hunit.ne_zero hzero

/-- Adjoining the inverse of a nonzero natural number `d` to a finitely generated `ℤ`-subalgebra
`A ⊆ k` of a characteristic-zero field produces a localization `B` in which `ringChar (B ⧸ 𝔪)`
never divides `d`. -/
theorem exists_adjoinInv_prime_not_dvd {k : Type u} [Field k] [CharZero k]
    (A : Subalgebra ℤ k) (hA : A.FG) {d : ℕ} (hd : d ≠ 0) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k), B.FG ∧ IsLocalization.Away (d : A) B ∧
      ∀ (𝔪 : Ideal B) [𝔪.IsMaximal], ¬ ringChar (B ⧸ 𝔪) ∣ d := by
  have hdA : (d : A) ≠ 0 := by
    intro h0
    have hk0 : (d : k) = 0 := congrArg Subtype.val h0
    exact hd (Nat.cast_eq_zero.mp hk0)
  obtain ⟨B, hAB, hZAB, hABk, hB_fg, hloc⟩ := exists_adjoinInv A hA hdA
  refine ⟨B, hAB, hZAB, hABk, hB_fg, hloc, fun 𝔪 _ ↦ ?_⟩
  have hunit : IsUnit (d : B) := by
    have hmap : algebraMap A B (d : A) = (d : B) := map_natCast (algebraMap A B) d
    exact hmap ▸ IsLocalization.Away.algebraMap_isUnit (S := B) (d : A)
  exact not_ringChar_dvd_of_isUnit_natCast 𝔪 hunit

end FiniteResidueFields

/-! ### 2. Infinite Prime Vanishing, Enlargement Lifting, and Prime Pigeonhole -/

section PrimeLiftingAndPigeonhole

/-- An integer `z : ℤ` vanishing modulo infinitely many primes must equal `0`. -/
theorem eq_zero_of_mod_prime_infinite {z : ℤ}
    (hinf : {p : ℕ | p.Prime ∧ (z : ZMod p) = 0}.Infinite) : z = 0 := by
  by_contra hz
  have hsub : {p : ℕ | p.Prime ∧ (z : ZMod p) = 0} ⊆ Set.Iic z.natAbs := by
    rintro p ⟨-, hp0⟩
    have hdvd_int : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hp0
    have hdvd_nat : p ∣ z.natAbs := Int.natCast_dvd.mp hdvd_int
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd_nat
  exact hinf ((Set.finite_Iic z.natAbs).subset hsub)

/-- A rational number `q : ℚ` whose cleared numerator `m : ℤ` (`(d : ℚ) * q = m`, `d ≠ 0`)
vanishes modulo infinitely many primes must equal `0`. -/
theorem rat_eq_zero_of_clear_denom_mod_prime_infinite {q : ℚ} {d : ℕ} (hd : d ≠ 0) {m : ℤ}
    (hm : (d : ℚ) * q = (m : ℚ))
    (hinf : {p : ℕ | p.Prime ∧ (m : ZMod p) = 0}.Infinite) : q = 0 := by
  have hm0 : m = 0 := eq_zero_of_mod_prime_infinite hinf
  rw [hm0, Int.cast_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr hd)

private lemma exists_prime_over_of_mem_freeLocus {R S k : Type*} [CommRing R]
    [CommRing S] [Field k] [Algebra R S] [Algebra R k] [FaithfulSMul R k] [Algebra S k]
    [IsScalarTower R S k] {q : PrimeSpectrum R} (hq : q ∈ Module.freeLocus R S) :
    ∃ P : PrimeSpectrum S, PrimeSpectrum.comap (algebraMap R S) P = q := by
  let Rq := Localization.AtPrime q.asIdeal
  have hunit : ∀ y : q.asIdeal.primeCompl, IsUnit (algebraMap R k y) := fun y ↦ by
    have hy0 : (y : R) ≠ 0 := fun h0 ↦ y.2 (h0 ▸ q.asIdeal.zero_mem)
    have hky : algebraMap R k y ≠ 0 :=
      fun hk0 ↦ hy0 ((FaithfulSMul.algebraMap_injective R k) (by simpa using hk0))
    exact IsUnit.mk0 _ hky
  let φ : Rq →+* k := IsLocalization.lift (M := q.asIdeal.primeCompl) hunit
  let φ_alg : Rq →ₐ[R] k :=
    { φ with
      commutes' := fun r ↦ IsLocalization.lift_eq hunit r }
  let ψ : Rq ⊗[R] S →ₐ[R] k :=
    Algebra.TensorProduct.lift φ_alg (IsScalarTower.toAlgHom R S k) fun _ _ ↦ Commute.all _ _
  have _ : Nontrivial (Rq ⊗[R] S) := ψ.toRingHom.domain_nontrivial
  have _ : Module.Free Rq (Rq ⊗[R] S) := (Module.mem_freeLocus_iff_tensor q Rq).mp hq
  let κ := IsLocalRing.ResidueField Rq
  let b := Module.Free.chooseBasis Rq (Rq ⊗[R] S)
  have _ : Nonempty (Module.Free.ChooseBasisIndex Rq (Rq ⊗[R] S)) := b.index_nonempty
  obtain ⟨i₀⟩ := ‹Nonempty (Module.Free.ChooseBasisIndex Rq (Rq ⊗[R] S))›
  let bκ : Module.Basis (Module.Free.ChooseBasisIndex Rq (Rq ⊗[R] S)) κ (κ ⊗[Rq] (Rq ⊗[R] S)) :=
    b.baseChange κ
  have _ : Nontrivial (κ ⊗[Rq] (Rq ⊗[R] S)) := by
    refine ⟨0, bκ i₀, fun h0 ↦ ?_⟩
    have h1 : bκ.repr (bκ i₀) i₀ = (1 : κ) := by simp
    rw [← h0, map_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1.symm
  obtain ⟨Q⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr ‹Nontrivial (κ ⊗[Rq] (Rq ⊗[R] S))›
  let ιS : S →+* κ ⊗[Rq] (Rq ⊗[R] S) :=
    (Algebra.TensorProduct.includeRight : Rq ⊗[R] S →ₐ[Rq] κ ⊗[Rq] (Rq ⊗[R] S)).toRingHom.comp
      (Algebra.TensorProduct.includeRight : S →ₐ[R] Rq ⊗[R] S).toRingHom
  refine ⟨PrimeSpectrum.comap ιS Q, ?_⟩
  ext x
  change ιS (algebraMap R S x) ∈ Q.asIdeal ↔ x ∈ q.asIdeal
  have hmap : ιS (algebraMap R S x) =
      algebraMap κ (κ ⊗[Rq] (Rq ⊗[R] S)) (algebraMap Rq κ (algebraMap R Rq x)) := by
    have h1 : ((1 : Rq) ⊗ₜ[R] algebraMap R S x) =
        algebraMap R Rq x • ((1 : Rq) ⊗ₜ[R] (1 : S)) := by
      rw [Algebra.algebraMap_eq_smul_one x, ← TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change (1 : κ) ⊗ₜ[Rq] ((1 : Rq) ⊗ₜ[R] algebraMap R S x) =
      (algebraMap Rq κ (algebraMap R Rq x)) ⊗ₜ[Rq] ((1 : Rq) ⊗ₜ[R] (1 : S))
    rw [h1, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  rw [hmap]
  have hfield : algebraMap κ (κ ⊗[Rq] (Rq ⊗[R] S)) (algebraMap Rq κ (algebraMap R Rq x)) ∈
      Q.asIdeal ↔ algebraMap Rq κ (algebraMap R Rq x) = 0 := by
    refine ⟨fun hmem ↦ ?_, fun h0 ↦ by rw [h0, map_zero]; exact Q.asIdeal.zero_mem⟩
    by_contra hne
    have hu : IsUnit (algebraMap Rq κ (algebraMap R Rq x)) := IsUnit.mk0 _ hne
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (hu.map (algebraMap κ (κ ⊗[Rq] (Rq ⊗[R] S)))))
  rw [hfield]
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal Rq) (algebraMap R Rq x) = 0 ↔ x ∈ q.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff Rq q.asIdeal x

/-- **Closed-point lifting under finitely generated algebra enlargements.** Given finitely
generated `ℤ`-subalgebras `A ⊆ A' ⊆ k` of a field `k`, there exists a nonzero `a : A` such that
`PrimeSpectrum.basicOpen a` lies in the image of `Spec A' → Spec A`, and every closed point of
`Spec A` in `basicOpen a` is the image of a closed point of `Spec A'`. -/
theorem exists_closedPoint_lift_of_fg {k : Type u} [Field k] (A A' : Subalgebra ℤ k)
    [Algebra A A'] [IsScalarTower A A' k] (hA : A.FG) (hA' : A'.FG) :
    ∃ a : A, a ≠ 0 ∧
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
        Set.range (PrimeSpectrum.comap (algebraMap A A')) ∧
      ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) → t ∈ PrimeSpectrum.basicOpen a →
        ∃ t' : Spec (.of A'), IsClosed ({t'} : Set (Spec (.of A'))) ∧
          Spec.map (CommRingCat.ofHom (algebraMap A A')) t' = t := by
  have _ : IsNoetherianRing A := isNoetherianRing_of_fg hA
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have _ : Algebra.FiniteType ℤ A' := (Subalgebra.fg_iff_finiteType A').mp hA'
  have _ : IsScalarTower ℤ A A' := IsScalarTower.of_algebraMap_smul fun n x ↦ by
    rw [eq_intCast, Algebra.smul_def, map_intCast, ← zsmul_eq_mul]
  have _ : Algebra.FiniteType A A' := Algebra.FiniteType.of_restrictScalars_finiteType ℤ A A'
  have _ : Module.Finite A' A' := Module.Finite.self A'
  have hbot : (⊥ : Ideal A) ∈ minimalPrimes A := ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
  have hnhds := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := A) (B := A') A' hbot
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff] at hnhds
  obtain ⟨_, ⟨a, rfl⟩, ha_bot, ha_sub⟩ := hnhds
  have ha_ne : a ≠ 0 := by
    have ha_bot' : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a := ha_bot
    rw [PrimeSpectrum.mem_basicOpen] at ha_bot'
    exact fun h0 ↦ ha_bot' (h0 ▸ Submodule.zero_mem _)
  have _ : FaithfulSMul A k :=
    ⟨fun h ↦ Subtype.ext (by simpa [Algebra.smul_def] using h (1 : k))⟩
  have hrange : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A A')) := by
    intro q hq
    obtain ⟨P, hP⟩ := exists_prime_over_of_mem_freeLocus (k := k) (ha_sub hq)
    exact ⟨P, hP⟩
  refine ⟨a, ha_ne, hrange, fun t ht hta ↦ ?_⟩
  let f : Spec (.of A') ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A A'))
  have _ : LocallyOfFiniteType f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have _ : IsJacobsonRing ℤ := Cohomology.DifferentialsBaseChange.isJacobsonRing_int
  have _ : IsJacobsonRing A :=
    RingHom.FiniteType.isJacobsonRing (RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType ℤ A›)
  have _ : JacobsonSpace (Spec (.of A)) := PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp ‹_›
  have ht_mem : t ∈ Set.range f ∩ closedPoints (Spec (.of A)) := by
    refine ⟨?_, ht⟩
    obtain ⟨P, hP⟩ := hrange hta
    exact ⟨P, hP⟩
  rw [← f.image_closedPoints_eq_range_inter_closedPoints] at ht_mem
  obtain ⟨t', ht'_closed, ht'_eq⟩ := ht_mem
  exact ⟨t', ht'_closed, ht'_eq⟩

/-- Every finitely generated `ℤ`-subalgebra `A ⊆ k` of a characteristic-zero field realizes all
sufficiently large prime numbers as residue field characteristics of closed points of `Spec A`. -/
theorem exists_closedPoint_ringChar_eq_for_cofinite_primes {k : Type u} [Field k] [CharZero k]
    (A : Subalgebra ℤ k) (hA : A.FG) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      ∃ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) ∧
        ringChar (A ⧸ t.asIdeal) = p := by
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have _ : Module.Finite A A := Module.Finite.self A
  have hbot : (⊥ : Ideal ℤ) ∈ minimalPrimes ℤ := ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
  have hnhds := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := ℤ) (B := A) A hbot
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff] at hnhds
  obtain ⟨_, ⟨n, rfl⟩, hn_bot, hn_sub⟩ := hnhds
  have hn_ne : n ≠ 0 := by
    have hn_bot' : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∈ PrimeSpectrum.basicOpen n := hn_bot
    rw [PrimeSpectrum.mem_basicOpen] at hn_bot'
    exact fun h0 ↦ hn_bot' (h0 ▸ Submodule.zero_mem _)
  have _ : FaithfulSMul ℤ k := ⟨fun h ↦ by simpa [zsmul_one] using h (1 : k)⟩
  refine ⟨n.natAbs, fun p hp hnp ↦ ?_⟩
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have _ : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp_prime_int.ne_zero).mpr
    hp_prime_int
  let qp : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, inferInstance⟩
  have hqp_mem : qp ∈ PrimeSpectrum.basicOpen n := by
    rw [PrimeSpectrum.mem_basicOpen, Ideal.mem_span_singleton]
    intro hdvd
    have hdvd_nat : p ∣ n.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn_ne) hdvd_nat
    omega
  obtain ⟨P, hP⟩ := exists_prime_over_of_mem_freeLocus (R := ℤ) (S := A) (k := k) (hn_sub hqp_mem)
  obtain ⟨𝔪, hm_max, hPm⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
  let t : Spec (.of A) := ⟨𝔪, hm_max.isPrime⟩
  have ht_closed : IsClosed ({t} : Set (Spec (.of A))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mpr hm_max
  have hp_in_P : algebraMap ℤ A (p : ℤ) ∈ P.asIdeal := by
    have h1 : (p : ℤ) ∈ qp.asIdeal := Ideal.subset_span rfl
    rw [← hP] at h1
    exact h1
  have hp_zero_quot : (p : A ⧸ 𝔪) = 0 := by
    have hm_mem : (p : A) ∈ 𝔪 := hPm (by simpa using hp_in_P)
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm_mem)
  have hdvd_p : ringChar (A ⧸ 𝔪) ∣ p := ringChar.dvd hp_zero_quot
  have hchar_prime : Nat.Prime (ringChar (A ⧸ 𝔪)) := prime_ringChar_quotient_of_isMaximal 𝔪
  exact ⟨t, ht_closed, (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hchar_prime.ne_one⟩

private lemma isClosed_and_ringChar_comap_of_localizationAway {A B : Type*} [CommRing A]
    [Algebra.FiniteType ℤ A] [CommRing B] [Algebra A B]
    (a : A) [IsLocalization.Away a B] {t' : PrimeSpectrum B}
    (ht' : IsClosed ({t'} : Set (PrimeSpectrum B))) :
    let t := PrimeSpectrum.comap (algebraMap A B) t'
    IsClosed ({t} : Set (PrimeSpectrum A)) ∧
      ringChar (A ⧸ t.asIdeal) = ringChar (B ⧸ t'.asIdeal) := by
  intro t
  have _ : IsScalarTower ℤ A B := IsScalarTower.of_algebraMap_smul fun n b ↦ by
    rw [eq_intCast, Algebra.smul_def, map_intCast, ← zsmul_eq_mul]
  have _ : Algebra.FiniteType A B := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers a) B
  have _ : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans ‹Algebra.FiniteType ℤ A› ‹_›
  have _ : t'.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t').mp ht'
  let _ : Field (B ⧸ t'.asIdeal) := Ideal.Quotient.field t'.asIdeal
  have _ : Finite (B ⧸ t'.asIdeal) := finite_quotient_of_isMaximal t'.asIdeal
  let ψ : A ⧸ t.asIdeal →+* B ⧸ t'.asIdeal :=
    Ideal.Quotient.lift t.asIdeal ((Ideal.Quotient.mk t'.asIdeal).comp (algebraMap A B))
      fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change (Ideal.Quotient.mk t'.asIdeal) (algebraMap A B x) = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have _ : Finite (A ⧸ t.asIdeal) := Finite.of_injective ψ hψ_inj
  have _ : IsDomain (A ⧸ t.asIdeal) := (Ideal.Quotient.isDomain_iff_prime t.asIdeal).mpr t.isPrime
  have hm : t.asIdeal.IsMaximal :=
    Ideal.Quotient.maximal_of_isField t.asIdeal (Finite.isField_of_domain (A ⧸ t.asIdeal))
  refine ⟨(PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mpr hm, ?_⟩
  let _ : Field (A ⧸ t.asIdeal) := Ideal.Quotient.field t.asIdeal
  have hc : CharP (A ⧸ t.asIdeal) (ringChar (B ⧸ t'.asIdeal)) :=
    (RingHom.charP_iff_charP ψ (ringChar (B ⧸ t'.asIdeal))).mpr (ringChar.charP _)
  exact (CharP.eq (A ⧸ t.asIdeal) (ringChar.charP _) hc)

private lemma exists_closed_lift_of_localizationAway {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {a : A} [IsLocalization.Away a B] {t : PrimeSpectrum A}
    (ht : IsClosed ({t} : Set (PrimeSpectrum A))) (ha : a ∉ t.asIdeal) :
    ∃ t' : PrimeSpectrum B, IsClosed ({t'} : Set (PrimeSpectrum B)) ∧
      PrimeSpectrum.comap (algebraMap A B) t' = t := by
  have _ : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht
  let _ : Field (A ⧸ t.asIdeal) := Ideal.Quotient.field t.asIdeal
  have ht_bo : t ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
    (PrimeSpectrum.mem_basicOpen a t).mpr ha
  rw [← PrimeSpectrum.localization_away_comap_range B a] at ht_bo
  obtain ⟨t', ht'_eq⟩ := ht_bo
  refine ⟨t', (PrimeSpectrum.isClosed_singleton_iff_isMaximal t').mpr ?_, ht'_eq⟩
  have hcomap_eq : t'.asIdeal.comap (algebraMap A B) = t.asIdeal :=
    congrArg PrimeSpectrum.asIdeal ht'_eq
  let φ : A ⧸ t.asIdeal →+* B ⧸ t'.asIdeal :=
    Ideal.Quotient.lift t.asIdeal ((Ideal.Quotient.mk t'.asIdeal).comp (algebraMap A B))
      fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← hcomap_eq] at hx; exact hx)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨r, s⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) b
    obtain ⟨m, hm_eq⟩ := s.2
    have hs_eq : (s : A) = a ^ m := hm_eq.symm
    have hmul : algebraMap A B (a ^ m) * b = algebraMap A B r := by
      rw [← hs_eq, ← hb]
      exact IsLocalization.mk'_spec' B r s
    have ha_ne : Ideal.Quotient.mk t.asIdeal (a ^ m) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact fun hm ↦ ha (t.isPrime.mem_of_pow_mem m hm)
    obtain ⟨u_bar, hu_bar⟩ := IsUnit.exists_left_inv (IsUnit.mk0 _ ha_ne)
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u_bar
    have hua_mem : u * a ^ m - 1 ∈ t.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, map_one, hu_bar, sub_self])
    have hua_mem' : algebraMap A B (u * a ^ m - 1) ∈ t'.asIdeal := by
      rwa [← hcomap_eq] at hua_mem
    refine ⟨Ideal.Quotient.mk _ (u * r), ?_⟩
    change Ideal.Quotient.mk t'.asIdeal (algebraMap A B (u * r)) = Ideal.Quotient.mk t'.asIdeal b
    rw [Ideal.Quotient.eq]
    have hcalc : algebraMap A B (u * r) - b = algebraMap A B (u * a ^ m - 1) * b := by
      rw [map_sub, map_one, sub_mul, one_mul, map_mul, map_mul, mul_assoc, hmul]
    rw [hcalc]
    exact t'.asIdeal.mul_mem_right b hua_mem'
  have _ : Nontrivial (B ⧸ t'.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr t'.isPrime.ne_top
  have hbij : Function.Bijective φ := ⟨φ.injective, hsurj⟩
  exact Ideal.Quotient.maximal_of_isField t'.asIdeal
    ((RingEquiv.ofBijective φ hbij).symm.toMulEquiv.isField (Field.toIsField _))

/-- **Prime pigeonhole principle for finite-value families over `Spec A`.** Let `A ⊆ k` be a
finitely generated `ℤ`-subalgebra of a characteristic-zero field `k`, `s : Finset α` a finite
index set, and `P : PrimeSpectrum A → α → Prop` a family of conditions. After inverting a nonzero
integer `d` in `A` to form `B`, every `x ∈ s` that holds at some closed point of `Spec B` holds
across closed points of `Spec B` of infinitely many distinct prime characteristics. -/
theorem exists_adjoinInv_forall_infinite_primes {k : Type u} [Field k] [CharZero k] {α : Type*}
    (A : Subalgebra ℤ k) (hA : A.FG) (s : Finset α) (P : PrimeSpectrum A → α → Prop) :
    ∃ (a : A) (_ : a ≠ 0) (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k), B.FG ∧ IsLocalization.Away a B ∧
      ∀ x ∈ s,
        (∃ t' : PrimeSpectrum B, IsClosed ({t'} : Set (PrimeSpectrum B)) ∧
          P (PrimeSpectrum.comap (algebraMap A B) t') x) →
        {p : ℕ | ∃ t' : PrimeSpectrum B, IsClosed ({t'} : Set (PrimeSpectrum B)) ∧
          ringChar (B ⧸ t'.asIdeal) = p ∧
          P (PrimeSpectrum.comap (algebraMap A B) t') x}.Infinite := by
  classical
  have _ : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  let primesOf : α → Set ℕ := fun x ↦
    {p : ℕ | ∃ t : PrimeSpectrum A, IsClosed ({t} : Set (PrimeSpectrum A)) ∧
      ringChar (A ⧸ t.asIdeal) = p ∧ P t x}
  let s_fin : Finset α := s.filter fun x ↦ (primesOf x).Finite
  have hU_fin : (⋃ x ∈ s_fin, primesOf x).Finite :=
    s_fin.finite_toSet.biUnion fun x hx ↦ (Finset.mem_filter.mp hx).2
  let F : Finset ℕ := hU_fin.toFinset
  let d : ℕ := ∏ p ∈ F, p
  have hd_ne : d ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hpU : p ∈ ⋃ x ∈ s_fin, primesOf x := hU_fin.mem_toFinset.mp hp
    obtain ⟨x, -, t, ht_cl, rfl, -⟩ := Set.mem_iUnion₂.mp hpU
    have _ : t.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht_cl
    exact (prime_ringChar_quotient_of_isMaximal t.asIdeal).ne_zero
  obtain ⟨B, hAB, hZAB, hABk, hB_fg, hloc, hnot_dvd⟩ := exists_adjoinInv_prime_not_dvd A hA hd_ne
  have hdA : (d : A) ≠ 0 := fun h0 ↦ hd_ne (Nat.cast_eq_zero.mp (congrArg Subtype.val h0))
  refine ⟨(d : A), hdA, B, hAB, hZAB, hABk, hB_fg, hloc, fun x hx ⟨t₀', ht₀'_cl, hPt₀'⟩ ↦ ?_⟩
  obtain ⟨ht₀_cl, hchar₀⟩ := isClosed_and_ringChar_comap_of_localizationAway (d : A) ht₀'_cl
  let p₀ : ℕ := ringChar (B ⧸ t₀'.asIdeal)
  have hp₀_in : p₀ ∈ primesOf x := ⟨PrimeSpectrum.comap (algebraMap A B) t₀', ht₀_cl, hchar₀, hPt₀'⟩
  have _ : t₀'.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal t₀').mp ht₀'_cl
  have hp₀_ndvd : ¬ p₀ ∣ d := hnot_dvd t₀'.asIdeal
  have hx_inf : (primesOf x).Infinite := by
    intro hfin
    have hp₀_F : p₀ ∈ F := hU_fin.mem_toFinset.mpr
      (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hfin⟩, hp₀_in⟩)
    exact hp₀_ndvd (Finset.dvd_prod_of_mem _ hp₀_F)
  have hdiv_fin : {p : ℕ | p ∣ d}.Finite :=
    (Set.finite_Iic d).subset fun p hp ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) hp
  refine (hx_inf.sdiff hdiv_fin).mono ?_
  rintro p ⟨⟨t, ht_cl, rfl, hPt⟩, hp_ndvd⟩
  have ha_notin : (d : A) ∉ t.asIdeal := fun hmem ↦ by
    have h0 : (d : A ⧸ t.asIdeal) = 0 := by
      simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact hp_ndvd (ringChar.dvd h0)
  obtain ⟨t', ht'_cl, ht'_eq⟩ := exists_closed_lift_of_localizationAway (B := B) ht_cl ha_notin
  obtain ⟨-, hchar_eq⟩ := isClosed_and_ringChar_comap_of_localizationAway (d : A) ht'_cl
  exact ⟨t', ht'_cl, hchar_eq.symm.trans (by rw [ht'_eq]), ht'_eq.symm ▸ hPt⟩

end PrimeLiftingAndPigeonhole

/-! ### 3. Relative Regular Elements, Regular Closed Fibers, and `F`-Finiteness -/

section FiberRegularityAndFrobenius

private lemma flat_tensor_of_basicOpen_subset_freeLocus {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] {a : A} [IsLocalization.Away a B]
    (hbo : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆ Module.freeLocus A M) :
    Module.Flat B (B ⊗[A] M) := by
  refine Module.flat_of_localized_maximal (B ⊗[A] M) fun P _ ↦ ?_
  let pB : PrimeSpectrum B := ⟨P, (‹P.IsMaximal›).isPrime⟩
  have hP_mem : pB ∈ Module.freeLocus B (B ⊗[A] M) := by
    apply Module.comap_freeLocus_le
    apply hbo
    rw [← PrimeSpectrum.localization_away_comap_range B a]
    exact ⟨pB, rfl⟩
  have _ : Module.Free (Localization.AtPrime pB.asIdeal)
      (LocalizedModule pB.asIdeal.primeCompl (B ⊗[A] M)) :=
    Module.mem_freeLocus.mp hP_mem
  have hflat : Module.Flat (Localization.AtPrime pB.asIdeal)
      (LocalizedModule pB.asIdeal.primeCompl (B ⊗[A] M)) :=
    Module.Flat.of_free
  exact (Module.flat_iff_of_isLocalization (Localization.AtPrime pB.asIdeal)
    pB.asIdeal.primeCompl _).mp hflat

private noncomputable def tensorQuotientLinearEquiv {A B R_A : Type*} [CommRing A] [CommRing B]
    [CommRing R_A] [Algebra A B] [Algebra A R_A] (f_A : R_A) :
    ((B ⊗[A] R_A) ⧸ Ideal.span {(1 : B) ⊗ₜ[A] f_A}) ≃ₗ[B]
      (B ⊗[A] (R_A ⧸ Ideal.span {f_A})) := by
  have hmap : (Ideal.span {f_A}).map
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := R_A)) =
      Ideal.span {(1 : B) ⊗ₜ[A] f_A} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact hmap ▸
    (Algebra.TensorProduct.tensorQuotientEquiv (R := A) B R_A B (Ideal.span {f_A})
      ).symm.toLinearEquiv

private lemma flat_quotient_of_basicOpen_subset_freeLocus (A B : Type*) {R_A : Type*} [CommRing A]
    [CommRing B] [CommRing R_A] [Algebra A B] [Algebra A R_A] (a : A) [IsLocalization.Away a B]
    (f_A : R_A)
    (hbo : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
      Module.freeLocus A (R_A ⧸ Ideal.span {f_A})) :
    Module.Flat B ((B ⊗[A] R_A) ⧸ Ideal.span {(1 : B) ⊗ₜ[A] f_A}) := by
  have _ : Module.Flat B (B ⊗[A] (R_A ⧸ Ideal.span {f_A})) :=
    flat_tensor_of_basicOpen_subset_freeLocus hbo
  exact Module.Flat.of_linearEquiv (tensorQuotientLinearEquiv (A := A) (B := B) f_A)

private lemma isSMulRegular_and_flat_quotient_aux {A B R_A : Type u} [CommRing A] [CommRing B]
    [CommRing R_A] [Algebra A B] [Algebra A R_A] (a₁ a₂ a : A) (ha_def : a = a₁ * a₂)
    (f_A : R_A) (hkill_a₁ : ∀ r : R_A, f_A * r = 0 → a₁ • r = 0)
    (hbo_le : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
      Module.freeLocus A (R_A ⧸ Ideal.span {f_A}))
    [IsLocalization.Away a B] :
    ((1 : B) ⊗ₜ[A] f_A) ∈ nonZeroDivisors (B ⊗[A] R_A) ∧
      Module.Flat B ((B ⊗[A] R_A) ⧸ Ideal.span {(1 : B) ⊗ₜ[A] f_A}) := by
  refine ⟨?_, flat_quotient_of_basicOpen_subset_freeLocus A B a f_A hbo_le⟩
  rw [mem_nonZeroDivisors_iff]
  have hreg : ∀ z : B ⊗[A] R_A, ((1 : B) ⊗ₜ[A] f_A) * z = 0 → z = 0 := by
    have _ : IsLocalizedModule (Submonoid.powers a) (TensorProduct.mk A B R_A 1) :=
      IsLocalization.tensorProduct_isLocalizedModule (Submonoid.powers a) B
    have hsz_all : ∀ w : B ⊗[A] R_A, ∃ (m : ℕ) (r : R_A), a ^ m • w = (1 : B) ⊗ₜ[A] r := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul b x =>
        obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, hbm⟩ := IsLocalization.surj (Submonoid.powers a) b
        dsimp only at hbm
        refine ⟨m, c • x, ?_⟩
        have hbm' : b * algebraMap A B (a ^ m) = algebraMap A B c := hbm
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, hbm',
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      | add z₁ z₂ ih₁ ih₂ =>
        obtain ⟨m₁, r₁, h₁⟩ := ih₁
        obtain ⟨m₂, r₂, h₂⟩ := ih₂
        refine ⟨m₁ + m₂, a ^ m₂ • r₁ + a ^ m₁ • r₂, ?_⟩
        rw [smul_add, pow_add, mul_comm (a ^ m₁) (a ^ m₂), mul_smul, h₁,
          mul_comm (a ^ m₂) (a ^ m₁), mul_smul, h₂, TensorProduct.tmul_add,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    intro z hz
    obtain ⟨m, r, hsz⟩ := hsz_all z
    have hfr0 : TensorProduct.mk A B R_A 1 (f_A * r) = TensorProduct.mk A B R_A 1 0 := by
      simp only [TensorProduct.mk_apply, TensorProduct.tmul_zero]
      calc (1 : B) ⊗ₜ[A] (f_A * r)
          = ((1 : B) ⊗ₜ[A] f_A) * ((1 : B) ⊗ₜ[A] r) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        _ = ((1 : B) ⊗ₜ[A] f_A) * (a ^ m • z) := by rw [hsz]
        _ = a ^ m • (((1 : B) ⊗ₜ[A] f_A) * z) := by rw [mul_smul_comm]
        _ = 0 := by rw [hz, smul_zero]
    obtain ⟨t_pow, ht_pow⟩ :=
      (IsLocalizedModule.eq_iff_exists (Submonoid.powers a) (TensorProduct.mk A B R_A 1)).mp hfr0
    obtain ⟨k_exp, hk_eq⟩ := t_pow.2
    have hk_exp : (a ^ k_exp) • (f_A * r) = 0 := by
      have ht_pow' : (t_pow : A) • (f_A * r) = 0 := by
        simpa [Submonoid.smul_def] using ht_pow
      rwa [← hk_eq] at ht_pow'
    have ha₁_kill : a₁ • (a ^ k_exp • r) = 0 :=
      hkill_a₁ (a ^ k_exp • r) (by rw [mul_smul_comm]; exact hk_exp)
    have ha_kill : a ^ (k_exp + 1) • r = 0 := by
      calc a ^ (k_exp + 1) • r = a₂ • (a₁ • (a ^ k_exp • r)) := by
            rw [pow_succ, mul_comm (a ^ k_exp), ha_def, mul_comm a₁ a₂, mul_assoc,
              mul_smul, mul_smul]
        _ = 0 := by rw [ha₁_kill, smul_zero]
    have hz_kill : (algebraMap A B (a ^ (k_exp + 1 + m))) • z = 0 := by
      rw [IsScalarTower.algebraMap_smul B (a ^ (k_exp + 1 + m)) z, pow_add, mul_smul, hsz,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul, ha_kill, TensorProduct.tmul_zero]
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := B) a).pow (k_exp + 1 + m)
    rw [map_pow] at hz_kill
    rw [← hu] at hz_kill
    calc z = (↑u⁻¹ : B) • ((u : B) • z) := by rw [← mul_smul, Units.inv_mul, one_smul]
      _ = 0 := by rw [hz_kill, smul_zero]
  exact ⟨hreg, fun z hz ↦ hreg z (mul_comm z _ ▸ hz)⟩

/-- If `f_A : R_A` becomes a non-zero-divisor in `k ⊗[A] R_A` over a finitely generated
`ℤ`-subalgebra `A ⊆ k`, then after inverting a nonzero `a : A` to form `B`, `1 ⊗ f_A` is a
non-zero-divisor in `B ⊗[A] R_A` and `(B ⊗[A] R_A) ⧸ Ideal.span {1 ⊗ f_A}` is flat over `B`. -/
theorem exists_adjoinInv_isSMulRegular_and_flat_quotient {k : Type u} [Field k]
    (A : Subalgebra ℤ k) (hA : A.FG) {R_A : Type u} [CommRing R_A] [Algebra A R_A]
    [Algebra.FiniteType A R_A] {f_A : R_A}
    (hf : ((1 : k) ⊗ₜ[A] f_A) ∈ nonZeroDivisors (k ⊗[A] R_A)) :
    ∃ (a : A) (_ : a ≠ 0) (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k), B.FG ∧ IsLocalization.Away a B ∧
      ((1 : B) ⊗ₜ[A] f_A) ∈ nonZeroDivisors (B ⊗[A] R_A) ∧
      Module.Flat B ((B ⊗[A] R_A) ⧸ Ideal.span {(1 : B) ⊗ₜ[A] f_A}) := by
  classical
  have _ : IsNoetherianRing A := isNoetherianRing_of_fg hA
  have _ : IsNoetherianRing R_A := Algebra.FiniteType.isNoetherianRing A R_A
  let K_ann : Ideal R_A :=
    { carrier := {x : R_A | f_A * x = 0}
      zero_mem' := mul_zero f_A
      add_mem' := fun hx hy ↦ by change f_A * _ = 0; rw [mul_add, hx, hy, add_zero]
      smul_mem' := fun r x hx ↦ by
        change f_A * (r * x) = 0; rw [mul_left_comm, hx, mul_zero] }
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian K_ann
  have hkill : ∀ g ∈ G, ∃ u : A, u ≠ 0 ∧ u • g = 0 := fun g hg ↦ by
    have hg_mem : f_A * g = 0 := by
      change g ∈ K_ann; rw [← hG]; exact Submodule.subset_span hg
    refine exists_smul_eq_zero_of_tmul_eq_zero A ?_
    have hmul0 : ((1 : k) ⊗ₜ[A] f_A) * ((1 : k) ⊗ₜ[A] g) = 0 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hg_mem, TensorProduct.tmul_zero]
    exact (mem_nonZeroDivisors_iff.mp hf).1 ((1 : k) ⊗ₜ[A] g) hmul0
  choose u hu_ne hu_kill using hkill
  obtain ⟨a₁, ha₁_def⟩ : ∃ x : A, x = G.attach.prod fun g ↦ u g.1 g.2 := ⟨_, rfl⟩
  have ha₁_ne : a₁ ≠ 0 :=
    ha₁_def ▸ Finset.prod_ne_zero_iff.mpr fun g _ ↦ hu_ne g.1 g.2
  have _ : Module.Finite R_A (R_A ⧸ Ideal.span {f_A}) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R_A (Ideal.span {f_A})).toLinearMap
      Ideal.Quotient.mk_surjective
  have hbot : (⊥ : Ideal A) ∈ minimalPrimes A := ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
  have hnhds :=
    Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := A) (B := R_A)
      (R_A ⧸ Ideal.span {f_A}) hbot
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff] at hnhds
  obtain ⟨_, ⟨a₂, rfl⟩, ha₂_bot, ha₂_sub⟩ := hnhds
  have ha₂_ne : a₂ ≠ 0 := by
    have ha₂_bot' : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a₂ :=
      ha₂_bot
    rw [PrimeSpectrum.mem_basicOpen] at ha₂_bot'
    exact fun h0 ↦ ha₂_bot' (h0 ▸ Submodule.zero_mem _)
  obtain ⟨a, ha_def⟩ : ∃ x : A, x = a₁ * a₂ := ⟨_, rfl⟩
  have ha_ne : a ≠ 0 := ha_def ▸ mul_ne_zero ha₁_ne ha₂_ne
  have hkill_a₁ : ∀ r : R_A, f_A * r = 0 → a₁ • r = 0 := fun r hr ↦ by
    have hmem_span : r ∈ Submodule.span R_A (G : Set R_A) := hG ▸ hr
    refine Submodule.span_induction ?_ (smul_zero a₁)
      (fun _ _ _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [smul_comm a₁ c x, hx, smul_zero])
      hmem_span
    intro g hg
    obtain ⟨q_u, hq_u⟩ := Finset.dvd_prod_of_mem (fun q : {x // x ∈ G} ↦ u q.1 q.2)
      (Finset.mem_attach G ⟨g, hg⟩)
    have ha₁_eq : a₁ = u g hg * q_u := ha₁_def.trans hq_u
    rw [ha₁_eq, mul_comm (u g hg), mul_smul, hu_kill g hg, smul_zero]
  have hbo_le :
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
        Module.freeLocus A (R_A ⧸ Ideal.span {f_A}) := by
    intro q hq
    have hq' : q ∈ PrimeSpectrum.basicOpen a := hq
    have hqa₂ : q ∈ PrimeSpectrum.basicOpen a₂ := by
      rw [PrimeSpectrum.mem_basicOpen] at hq' ⊢
      exact fun hmem ↦ hq' (ha_def ▸ q.asIdeal.mul_mem_left a₁ hmem)
    exact ha₂_sub hqa₂
  obtain ⟨B, hAB, hZAB, hABk, hB_fg, hloc⟩ := exists_adjoinInv A hA ha_ne
  have hpair := @isSMulRegular_and_flat_quotient_aux A B R_A _ _ _ hAB _ a₁ a₂ a ha_def f_A
    hkill_a₁ hbo_le hloc
  exact ⟨a, ha_ne, B, hAB, hZAB, hABk, hB_fg, hloc, hpair.1, hpair.2⟩

/-- Under flatness of `(B ⊗[A] R_A) ⧸ Ideal.span {1 ⊗ f_A}` over `B` and regularity of `1 ⊗ f_A`,
for any `B`-algebra `κ`, the fiber element `1 ⊗ (1 ⊗ f_A)` is a non-zero-divisor in
`κ ⊗[B] (B ⊗[A] R_A)`. -/
theorem mem_nonZeroDivisors_fiber_of_flat_quotient {A B R_A : Type*} (κ : Type*) [CommRing A]
    [CommRing B] [CommRing R_A] [CommRing κ] [Algebra A B] [Algebra A R_A] [Algebra B κ]
    {f_A : R_A} (hreg : ((1 : B) ⊗ₜ[A] f_A) ∈ nonZeroDivisors (B ⊗[A] R_A))
    [Module.Flat B ((B ⊗[A] R_A) ⧸ Ideal.span {(1 : B) ⊗ₜ[A] f_A})] :
    ((1 : κ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] f_A)) ∈ nonZeroDivisors (κ ⊗[B] (B ⊗[A] R_A)) := by
  have hsmul : IsSMulRegular (B ⊗[A] R_A) ((1 : B) ⊗ₜ[A] f_A) := fun x y hxy ↦
    sub_eq_zero.mp <| (mem_nonZeroDivisors_iff.mp hreg).1 (x - y) <| by
      change ((1 : B) ⊗ₜ[A] f_A) * (x - y) = 0
      rw [mul_sub, sub_eq_zero]
      exact hxy
  have hκ := Module.Flat.isSMulRegular_one_tmul_of_quotient_span_singleton (R := B) hsmul κ
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx ↦ hκ (by change _ * x = _ * 0; rw [mul_zero, hx]),
    fun x hx ↦ hκ (by change _ * x = _ * 0; rw [mul_zero, mul_comm _ x, hx])⟩

/-- For any smooth `B`-algebra `S` and field `κ` over `B`, the fiber `κ ⊗[B] S` is a regular
ring. -/
theorem isRegularRing_fiber_of_smooth {B S κ : Type*} [CommRing B] [CommRing S] [Field κ]
    [Algebra B S] [Algebra B κ] [Algebra.Smooth B S] :
    IsRegularRing (κ ⊗[B] S) :=
  TauCeti.IsRegularRing.of_smooth (R := κ) (S := κ ⊗[B] S)

/-- At any closed point `t` of `Spec (.of A)` (`[Algebra.FiniteType ℤ A]`), any scheme `Y` locally
of finite type over `Spec ((Spec (.of A)).residueField t)` has a finite Frobenius morphism. -/
theorem isFinite_frobenius_fiber_of_isClosed {A : Type u} [CommRing A] [Algebra.FiniteType ℤ A]
    {t : Spec (.of A)} (ht : IsClosed ({t} : Set (Spec (.of A))))
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of ((Spec (.of A)).residueField t)))
    [LocallyOfFiniteType f] :
    ∃ (_ : Fact (ringChar ((Spec (.of A)).residueField t)).Prime)
      (hp_zero : (ringChar ((Spec (.of A)).residueField t) : Γ(Y, ⊤)) = 0),
      IsFinite (Y.frobenius (ringChar ((Spec (.of A)).residueField t)) hp_zero) := by
  let p := ringChar ((Spec (.of A)).residueField t)
  have _ : Finite ((Spec (.of A)).residueField t) := finite_residueField_of_isClosed ht
  have hp_prime : Nat.Prime p := prime_ringChar_residueField_of_isClosed ht
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have _ : CharP ((Spec (.of A)).residueField t) p := ringChar.charP _
  have _ : ExpChar ((Spec (.of A)).residueField t) p := .prime hp_prime
  have hbase0 : (p : Γ(Spec (.of ((Spec (.of A)).residueField t)), ⊤)) = 0 := by
    have hc : (p : (Spec (.of A)).residueField t) = 0 := CharP.cast_eq_zero _ p
    rw [← map_natCast (Scheme.ΓSpecIso (.of ((Spec (.of A)).residueField t))).inv.hom p, hc,
      map_zero]
  have hp_zero : (p : Γ(Y, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom f hbase0
  exact ⟨⟨hp_prime⟩, hp_zero, Y.isFinite_frobenius f hp_zero⟩

end FiberRegularityAndFrobenius

end AlgebraicGeometry
