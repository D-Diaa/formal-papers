/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Henselian.GreenbergApproximation.Defs
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Topology.Algebra.Valued.ValuedField

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Base Cases, Smooth Henselian Lifting, and Sharpness Counterexamples for Greenberg Approximation

This module establishes unconditional results (under standard Lean axioms) for
`PaperLib.ValuationRing.HasGreenbergApproximation` and
smooth algebra lifting over Henselian local rings, together with explicit counterexamples proving
the sharpness of every hypothesis in Moret-Bailly's Greenberg approximation theorem:

1. **Positive base cases** (`prop:ga-base-cases`): fields (including `ℚ`) satisfy
   `HasGreenbergApproximation`.
2. **Unconditional smooth Henselian lifting** (`prop:ga-smooth-henselian`): over any Henselian local
   ring `R` and any proper ideal `I ≠ ⊤`, every `R`-algebra homomorphism `S →ₐ[R] R ⧸ I` from a
   smooth `R`-algebra `S` lifts to `S →ₐ[R] R`.
3. **Failure over non-local domains** (`prop:ga-int-counterexample`): `ℤ` fails
   `HasGreenbergApproximation`.
4. **Sharpness of Henselianity** (`thm:ga-henselian-sharpness`): the characteristic-zero discrete
   valuation domain `ℤ_{(3)}` has transcendentally separable completion over `FractionRing ℤ_{(3)}`
   yet fails both `HenselianLocalRing` and `HasGreenbergApproximation`.
5. **Sharpness of completion separability** (`thm:ga-separability-sharpness`): there exists a
   characteristic-`2` Henselian discrete valuation domain `V` whose completed fraction field is not
   transcendentally separable over `FractionRing V` and which fails `HasGreenbergApproximation`.

## Main declarations

* `PaperLib.ValuationRing.hasGreenbergApproximation_of_isField`,
  `PaperLib.ValuationRing.hasGreenbergApproximation_rat`.
* `PaperLib.HenselianLocalRing.exists_algHom_comp_eq_of_smooth`,
  `PaperLib.HenselianLocalRing.exists_algHom_residueField_comp_eq_of_smooth`.
* `PaperLib.ValuationRing.not_hasGreenbergApproximation_int`,
  `PaperLib.ValuationRing.isPrime_span_three_int`,
  `PaperLib.ValuationRing.LocalizationAtThree`,
  `PaperLib.ValuationRing.isDiscreteValuationRing_localization_three`,
  `PaperLib.ValuationRing.isTranscendentalSeparable_completion_localization_three`,
  `PaperLib.ValuationRing.not_henselianLocalRing_localization_three`,
  `PaperLib.ValuationRing.not_hasGreenbergApproximation_localization_three`,
  `PaperLib.ValuationRing.exists_henselian_valuationRing_not_hasGreenbergApproximation`.
-/

public section

open Filter Polynomial Topology

namespace PaperLib

open scoped PaperLib

/-! ### Base cases: fields -/

namespace ValuationRing

/-- Every commutative ring that is a field satisfies
`PaperLib.ValuationRing.HasGreenbergApproximation` (`prop:ga-base-cases`). -/
theorem hasGreenbergApproximation_of_isField {K : Type*} [CommRing K] (hK : IsField K) :
    HasGreenbergApproximation K := fun _ _ _ ↦
  let _ : Nontrivial K := ⟨hK.exists_pair_ne⟩
  ⟨1, 1, Nat.one_pos, one_ne_zero, fun _ ha₀ ha_unit ↦
    let ⟨b, hb⟩ := hK.mul_inv_cancel ha₀
    (ha_unit (IsUnit.of_mul_eq_one b hb)).elim⟩

/-- Positive base-case witness: `ℚ` satisfies
`PaperLib.ValuationRing.HasGreenbergApproximation`. -/
theorem hasGreenbergApproximation_rat : HasGreenbergApproximation ℚ :=
  hasGreenbergApproximation_of_isField (Field.toIsField ℚ)

end ValuationRing

/-! ### Unconditional smooth lifting over Henselian local rings -/

namespace HenselianLocalRing

/-- Over any Henselian local ring `R` and any proper ideal `I ≠ ⊤`, every `R`-algebra homomorphism
`φ : S →ₐ[R] R ⧸ I` from a smooth `R`-algebra `S` lifts to an `R`-algebra homomorphism
`g : S →ₐ[R] R` satisfying `(Ideal.Quotient.mkₐ R I).comp g = φ` (`prop:ga-smooth-henselian`). -/
theorem exists_algHom_comp_eq_of_smooth {R S : Type*} [CommRing R] [HenselianLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (φ : S →ₐ[R] R ⧸ I) :
    ∃ g : S →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp g = φ := by
  have hI_le : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  let π : (R ⧸ I) →+* IsLocalRing.ResidueField R :=
    Ideal.Quotient.lift I (IsLocalRing.residue R) fun r hr ↦
      (IsLocalRing.residue_eq_zero_iff r).mpr (hI_le hr)
  have hπ_mk : ∀ r : R, π (Ideal.Quotient.mk I r) = IsLocalRing.residue R r := fun _ ↦ rfl
  have hisUnit_of_mk : ∀ r : R, IsUnit (Ideal.Quotient.mk I r) → IsUnit r := fun r hr ↦ by
    have hres : IsUnit (IsLocalRing.residue R r) := by simpa only [hπ_mk] using hr.map π
    exact (IsLocalRing.residue_ne_zero_iff_isUnit r).mp hres.ne_zero
  let p : Ideal S := RingHom.ker (π.comp φ.toRingHom)
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hfp, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := p)
  have hf_unit : IsUnit (φ f) := by
    obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective (φ f)
    have hπf : π (φ f) ≠ 0 := fun h0 ↦ hfp (RingHom.mem_ker.mpr h0)
    have hr₀_unit : IsUnit r₀ :=
      (IsLocalRing.residue_ne_zero_iff_isUnit r₀).mp (by simpa only [← hπ_mk, hr₀] using hπf)
    exact hr₀ ▸ hr₀_unit.map (Ideal.Quotient.mk I)
  let φ' : Localization.Away f →ₐ[R] R ⧸ I := IsLocalization.Away.liftAlgHom f hf_unit
  let ψ : MvPolynomial (Fin n) R →ₐ[R] R ⧸ I :=
    φ'.comp (IsScalarTower.toAlgHom R (MvPolynomial (Fin n) R) (Localization.Away f))
  choose r hr using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (ψ (MvPolynomial.X i))
  let α : MvPolynomial (Fin n) R →ₐ[R] R := MvPolynomial.aeval r
  have hα_comp : (Ideal.Quotient.mkₐ R I).comp α = ψ := by
    ext i
    simpa [α] using hr i
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := MvPolynomial (Fin n) R) (S := Localization.Away f)
  let Q : StandardEtalePair R := P.P.map α.toRingHom
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (φ' P.x)
  have hmk_eval : ∀ q : Polynomial (MvPolynomial (Fin n) R),
      Ideal.Quotient.mk I ((q.map α.toRingHom).eval a₀) = φ' (Polynomial.aeval P.x q) := fun q ↦ by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, ha₀]
    have hcomp_ring : (Ideal.Quotient.mk I).comp α.toRingHom =
        φ'.toRingHom.comp (algebraMap (MvPolynomial (Fin n) R) (Localization.Away f)) :=
      congrArg AlgHom.toRingHom hα_comp
    rw [hcomp_ring, Polynomial.aeval_def]
    exact (Polynomial.hom_eval₂ q _ φ'.toRingHom P.x).symm
  have hfa₀ : Q.f.eval a₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk I ((P.f.map α.toRingHom).eval a₀) = 0
    rw [hmk_eval, P.hasMap.1, map_zero]
  have hga₀_mk : IsUnit (Ideal.Quotient.mk I (Q.g.eval a₀)) := by
    change IsUnit (Ideal.Quotient.mk I ((P.g.map α.toRingHom).eval a₀))
    rw [hmk_eval]
    exact P.hasMap.2.map φ'
  have hderiv_unit : IsUnit (Q.f.derivative.eval a₀) := by
    apply hisUnit_of_mk
    change IsUnit (Ideal.Quotient.mk I ((P.f.map α.toRingHom).derivative.eval a₀))
    rw [Polynomial.derivative_map, hmk_eval]
    exact P.hasMap.isUnit_derivative_f.map φ'
  obtain ⟨a, ha_root, ha_sub_max⟩ :=
    HenselianLocalRing.is_henselian Q.f Q.monic_f a₀ (hI_le hfa₀) hderiv_unit
  have ha_sub_I : a - a₀ ∈ I := by
    obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add Q.f a₀ (a - a₀)
    have hmul : (c * (a - a₀) + Q.f.derivative.eval a₀) * (a - a₀) = -Q.f.eval a₀ := by
      have hroot : Q.f.eval (a₀ + (a - a₀)) = 0 := by rw [add_sub_cancel]; exact ha_root
      rw [hroot] at hc
      linear_combination hc
    have hu : IsUnit (c * (a - a₀) + Q.f.derivative.eval a₀) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hderiv_mem : Q.f.derivative.eval a₀ ∈ IsLocalRing.maximalIdeal R := by
        have hsub := (IsLocalRing.maximalIdeal R).sub_mem hmem
          ((IsLocalRing.maximalIdeal R).mul_mem_left c ha_sub_max)
        simpa only [add_sub_cancel_left] using hsub
      exact (IsLocalRing.mem_maximalIdeal _).mp hderiv_mem hderiv_unit
    obtain ⟨u, hu_eq⟩ := hu
    have hmem_u : (↑u⁻¹ : R) * (-Q.f.eval a₀) ∈ I := I.mul_mem_left _ (I.neg_mem hfa₀)
    rwa [show (↑u⁻¹ : R) * (-Q.f.eval a₀) = a - a₀ by
      rw [← hmul, ← hu_eq, ← mul_assoc, Units.inv_mul, one_mul]] at hmem_u
  have ha_mk : Ideal.Quotient.mk I a = Ideal.Quotient.mk I a₀ := Ideal.Quotient.eq.mpr ha_sub_I
  have hga_unit : IsUnit (Q.g.eval a) := by
    apply hisUnit_of_mk
    rw [← Polynomial.eval₂_at_apply, ha_mk, Polynomial.eval₂_at_apply]
    exact hga₀_mk
  let _ : Algebra (MvPolynomial (Fin n) R) R := α.toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin n) R) R :=
    IsScalarTower.of_algebraMap_eq' α.comp_algebraMap.symm
  have hP_hasMap : P.HasMap (S := R) a :=
    ⟨by
      change Polynomial.eval₂ α.toRingHom a P.f = 0
      rw [← Polynomial.eval_map]
      exact ha_root,
     by
      change IsUnit (Polynomial.eval₂ α.toRingHom a P.g)
      rw [← Polynomial.eval_map]
      exact hga_unit⟩
  let g_loc : Localization.Away f →ₐ[MvPolynomial (Fin n) R] R :=
    (P.lift a hP_hasMap).comp P.equivRing.toAlgHom
  let g : S →ₐ[R] R :=
    (g_loc.restrictScalars R).comp (IsScalarTower.toAlgHom R S (Localization.Away f))
  refine ⟨g, ?_⟩
  let φ'_mv : Localization.Away f →ₐ[MvPolynomial (Fin n) R] R ⧸ I :=
    { __ := φ'.toRingHom
      commutes' := fun q ↦ (AlgHom.congr_fun hα_comp q).symm }
  have hcomp_mv : (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) R) I).comp g_loc = φ'_mv := by
    apply P.hom_ext
    change Ideal.Quotient.mk I ((P.lift a hP_hasMap) (P.equivRing P.x)) = φ' P.x
    rw [StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X, ha_mk, ha₀]
  ext s
  have h1 := AlgHom.congr_fun hcomp_mv (algebraMap S (Localization.Away f) s)
  change Ideal.Quotient.mk I (g_loc (algebraMap S (Localization.Away f) s)) =
    φ' (algebraMap S (Localization.Away f) s) at h1
  change Ideal.Quotient.mk I (g_loc (algebraMap S (Localization.Away f) s)) = φ s
  rw [h1]
  exact IsLocalization.Away.lift_eq f hf_unit s

/-- Over any Henselian local ring `R`, every residue-field `R`-algebra homomorphism
`φ : S →ₐ[R] IsLocalRing.ResidueField R` from a smooth `R`-algebra `S` lifts to `g : S →ₐ[R] R`. -/
theorem exists_algHom_residueField_comp_eq_of_smooth {R S : Type*} [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (φ : S →ₐ[R] IsLocalRing.ResidueField R) :
    ∃ g : S →ₐ[R] R, (Algebra.ofId R (IsLocalRing.ResidueField R)).comp g = φ := by
  let e : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[R] IsLocalRing.ResidueField R :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal R)
        (Algebra.ofId R (IsLocalRing.ResidueField R))
        fun x hx ↦ (IsLocalRing.residue_eq_zero_iff x).mpr hx)
      ⟨fun x y hxy ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.Quotient.eq.mpr ((IsLocalRing.residue_eq_zero_iff (x - y)).mp (by
          rw [map_sub, sub_eq_zero]; exact hxy)),
       fun y ↦ let ⟨x, hx⟩ := IsLocalRing.residue_surjective y; ⟨Ideal.Quotient.mk _ x, hx⟩⟩
  obtain ⟨g, hg⟩ := exists_algHom_comp_eq_of_smooth
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (e.symm.toAlgHom.comp φ)
  refine ⟨g, ?_⟩
  ext s
  have hgs : Ideal.Quotient.mkₐ R (IsLocalRing.maximalIdeal R) (g s) = e.symm (φ s) :=
    AlgHom.congr_fun hg s
  have he : e (Ideal.Quotient.mkₐ R (IsLocalRing.maximalIdeal R) (g s)) =
      IsLocalRing.residue R (g s) := rfl
  simp only [AlgHom.comp_apply]
  rw [← AlgEquiv.apply_symm_apply e (φ s), ← hgs]
  exact he.symm

end HenselianLocalRing

/-! ### Sharpness counterexample 1: failure over `ℤ` -/

namespace ValuationRing

private lemma exists_odd_mul_two_pow (m : ℕ) (hm : 0 < m) :
    ∃ d k : ℕ, m = (2 * d + 1) * 2 ^ k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd' m with ⟨d, rfl | rfl⟩
    · obtain ⟨d₀, k, hd⟩ := ih d (by omega) (by omega)
      exact ⟨d₀, k + 1, by rw [hd, pow_succ]; ring⟩
    · exact ⟨d, 0, by simp⟩

private lemma not_three_dvd_two_pow (k : ℕ) : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ k) := by
  induction k with
  | zero => omega
  | succ k ih => rw [pow_succ]; rintro ⟨c, hc⟩; exact ih ⟨(2 : ℤ) ^ k - c, by linarith⟩

/-- The ring of integers `ℤ` does not satisfy
`PaperLib.ValuationRing.HasGreenbergApproximation`. -/
theorem not_hasGreenbergApproximation_int : ¬ HasGreenbergApproximation ℤ := by
  intro hZ
  let f : Fin 1 → MvPolynomial (Fin 2) ℤ := fun _ ↦ (2 * MvPolynomial.X 0 - 1) * MvPolynomial.X 1
  obtain ⟨N, b, _, hb₀, h_approx⟩ := hZ 2 1 f
  obtain ⟨_, h_approx_3⟩ := h_approx 3 (by decide) (by rw [Int.isUnit_iff]; omega)
  obtain ⟨d, k, hdk⟩ := exists_odd_mul_two_pow ((3 : ℤ) ^ N * b).natAbs
    (Int.natAbs_pos.mpr (mul_ne_zero (pow_ne_zero N (by decide)) hb₀))
  let z : Fin 2 → ℤ := fun i ↦ if i = 0 then (d : ℤ) + 1 else (2 : ℤ) ^ k
  have hz_dvd : ∀ j : Fin 1, (3 : ℤ) ^ N * b ∣ MvPolynomial.eval z (f j) := fun j ↦ by
    have heval : MvPolynomial.eval z (f j) = ((3 : ℤ) ^ N * b).natAbs := by
      simp only [f, z, map_mul, map_sub, map_ofNat, map_one, MvPolynomial.eval_X, ↓reduceIte,
        Fin.one_eq_zero_iff]
      push_cast [hdk]
      ring
    rw [heval]
    exact Int.dvd_natAbs.mpr dvd_rfl
  obtain ⟨z', hz'_zero, hz'_dvd⟩ := h_approx_3 z hz_dvd
  have hz'1 : z' 1 = 0 :=
    (mul_eq_zero.mp (by simpa [f] using hz'_zero 0 : (2 * z' 0 - 1) * z' 1 = 0)).resolve_left
      (by omega)
  exact not_three_dvd_two_pow k (by simpa [z, hz'1] using hz'_dvd 1)

/-! ### Sharpness counterexample 2: necessity of Henselianity on `ℤ_{(3)}` -/

/-- The principal ideal `(3)` in `ℤ` is prime. -/
theorem isPrime_span_three_int : (Ideal.span {(3 : ℤ)}).IsPrime := by
  rw [Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)]
  exact Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime 3)

/-- The localization `ℤ_{(3)}` of `ℤ` at the prime ideal `(3)`. -/
abbrev LocalizationAtThree : Type :=
  @Localization.AtPrime ℤ _ (Ideal.span {(3 : ℤ)}) isPrime_span_three_int

/-- `ℤ_{(3)}` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization_three :
    IsDiscreteValuationRing LocalizationAtThree := by
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have : P.IsPrime := isPrime_span_three_int
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦
    (by decide : (3 : ℤ) ≠ 0) (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hP_ne_bot
    LocalizationAtThree

scoped[PaperLib] attribute [instance] ValuationRing.isDiscreteValuationRing_localization_three

/-- The completed fraction field of `ℤ_{(3)}` is transcendentally separable over
`FractionRing ℤ_{(3)}`. -/
theorem isTranscendentalSeparable_completion_localization_three :
    Algebra.IsTranscendentalSeparable (FractionRing LocalizationAtThree)
      (ValuationRing.valuation LocalizationAtThree
        (FractionRing LocalizationAtThree)).Completion := by
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have : P.IsPrime := isPrime_span_three_int
  have hinjZ : Function.Injective (algebraMap ℤ LocalizationAtThree) :=
    IsLocalization.injective LocalizationAtThree P.primeCompl_le_nonZeroDivisors
  have : CharZero LocalizationAtThree := charZero_of_injective_algebraMap hinjZ
  have : CharZero (FractionRing LocalizationAtThree) :=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective LocalizationAtThree (FractionRing LocalizationAtThree))
  infer_instance

private lemma seven_dvd_of_emod_sq_zero {a : ℤ} (hmod : a ^ 2 % 7 = 0) : (7 : ℤ) ∣ a := by
  have h0 := Int.emod_nonneg a (by decide : (7 : ℤ) ≠ 0)
  have hm : (a % 7) * (a % 7) % 7 = 0 := by simpa [sq, Int.mul_emod] using hmod
  have hr : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨
      a % 7 = 4 ∨ a % 7 = 5 ∨ a % 7 = 6 := by omega
  rcases hr with h | h | h | h | h | h | h <;> simp [h] at hm
  exact Int.dvd_of_emod_eq_zero h

private lemma sq_ne_seven_mul_sq :
    ∀ (n : ℕ) (p q : ℤ), q.natAbs = n → q ≠ 0 → p ^ 2 ≠ 7 * q ^ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q hqn hq0 hpq
    obtain ⟨p₁, rfl⟩ := seven_dvd_of_emod_sq_zero (by rw [hpq]; omega)
    have hq_sq : q ^ 2 = 7 * p₁ ^ 2 := by linarith
    obtain ⟨q₁, rfl⟩ := seven_dvd_of_emod_sq_zero (by rw [hq_sq]; omega)
    have hq₁0 : q₁ ≠ 0 := fun h0 ↦ hq0 (by simp [h0])
    have hlt : q₁.natAbs < n := by
      rw [← hqn, Int.natAbs_mul]
      have : 0 < q₁.natAbs := Int.natAbs_pos.mpr hq₁0
      change q₁.natAbs < 7 * q₁.natAbs
      omega
    exact ih q₁.natAbs hlt p₁ q₁ rfl hq₁0 (by linarith)

private lemma not_exists_sq_eq_seven_locThree : ¬ ∃ x : LocalizationAtThree, x ^ 2 = 7 := by
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have : P.IsPrime := isPrime_span_three_int
  have hinj : Function.Injective (algebraMap ℤ LocalizationAtThree) :=
    IsLocalization.injective LocalizationAtThree P.primeCompl_le_nonZeroDivisors
  rintro ⟨x, hx⟩
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj P.primeCompl x
  have hs0 : (s : ℤ) ≠ 0 := fun h0 ↦ s.2 (h0 ▸ P.zero_mem)
  have h_eq : algebraMap ℤ LocalizationAtThree (p ^ 2) =
      algebraMap ℤ LocalizationAtThree (7 * (s : ℤ) ^ 2) := by
    rw [map_pow, ← hps, mul_pow, hx, map_mul, map_pow, map_ofNat]
  exact sq_ne_seven_mul_sq (s : ℤ).natAbs p (s : ℤ) rfl hs0 (hinj h_eq)

/-- `ℤ_{(3)}` is not a Henselian local ring. -/
theorem not_henselianLocalRing_localization_three :
    ¬ HenselianLocalRing LocalizationAtThree := by
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have : P.IsPrime := isPrime_span_three_int
  intro hHens
  let f : Polynomial LocalizationAtThree :=
    Polynomial.X ^ 2 - Polynomial.C (7 : LocalizationAtThree)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C (7 : LocalizationAtThree) (by decide)
  have h3_mem : algebraMap ℤ LocalizationAtThree 3 ∈
      IsLocalRing.maximalIdeal LocalizationAtThree :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff LocalizationAtThree P 3).mpr
      (Ideal.subset_span rfl)
  have hf_eval : f.eval 1 ∈ IsLocalRing.maximalIdeal LocalizationAtThree := by
    have heq : f.eval (1 : LocalizationAtThree) = algebraMap ℤ LocalizationAtThree 3 * (-2) := by
      simp only [f, eval_sub, eval_pow, eval_X, eval_C]; rw [map_ofNat]; ring
    exact heq ▸ (IsLocalRing.maximalIdeal LocalizationAtThree).mul_mem_right (-2) h3_mem
  have hf_deriv : IsUnit (f.derivative.eval 1) := by
    have hd : f.derivative.eval (1 : LocalizationAtThree) = algebraMap ℤ LocalizationAtThree 2 := by
      simp only [f, derivative_sub, derivative_X_pow, derivative_ofNat, sub_zero,
        eval_mul, eval_C, eval_pow, eval_X, map_ofNat]; ring
    exact hd ▸ IsLocalization.map_units LocalizationAtThree
      (⟨2, fun h2 ↦ by obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2; omega⟩ : P.primeCompl)
  obtain ⟨y, hy, _⟩ := hHens.is_henselian f hf_monic 1 hf_eval hf_deriv
  exact not_exists_sq_eq_seven_locThree
    ⟨y, sub_eq_zero.mp (by simpa [f, Polynomial.IsRoot] using hy)⟩

private lemma exists_three_pow_mul_not_dvd (m : ℕ) (hm : 0 < m) :
    ∃ k t : ℕ, m = 3 ^ k * t ∧ ¬ ((3 : ℤ) ∣ (t : ℤ)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h3 : 3 ∣ m
    · obtain ⟨d, rfl⟩ := h3; obtain ⟨k, t, hkt, hndvd⟩ := ih d (by omega) (by omega)
      exact ⟨k + 1, t, by rw [hkt, pow_succ]; ring, hndvd⟩
    · exact ⟨0, m, by simp, fun hdvd ↦ h3 (Int.ofNat_dvd.mp hdvd)⟩

private lemma exists_int_three_pow_dvd_sq_sub_seven :
    ∀ r : ℕ, ∃ c : ℤ, (3 : ℤ) ^ (r + 1) ∣ c ^ 2 - 7
  | 0 => ⟨1, -2, by ring⟩
  | r + 1 => by
    obtain ⟨c, q, hcq⟩ := exists_int_three_pow_dvd_sq_sub_seven r
    have hmod : (3 : ℤ) ∣ 1 + 2 * c ^ 2 := Int.dvd_of_emod_eq_zero (by
      obtain ⟨k, hk⟩ := (dvd_pow_self (3 : ℤ) (Nat.succ_ne_zero r)).trans ⟨q, hcq⟩; omega)
    obtain ⟨m, hm⟩ := hmod
    refine ⟨c + (3 : ℤ) ^ (r + 1) * (c * q), m * q + (3 : ℤ) ^ r * (c ^ 2 * q ^ 2), ?_⟩
    calc (c + (3 : ℤ) ^ (r + 1) * (c * q)) ^ 2 - 7
        = (c ^ 2 - 7) + 2 * (3 : ℤ) ^ (r + 1) * c ^ 2 * q +
            (3 : ℤ) ^ (r + 1) * (3 : ℤ) ^ (r + 1) * (c ^ 2 * q ^ 2) := by ring
      _ = (3 : ℤ) ^ (r + 1) * q * (1 + 2 * c ^ 2) +
            (3 : ℤ) ^ (r + 2) * (3 : ℤ) ^ r * (c ^ 2 * q ^ 2) := by
          rw [hcq]; ring
      _ = (3 : ℤ) ^ (r + 2) * (m * q + (3 : ℤ) ^ r * (c ^ 2 * q ^ 2)) := by
          rw [hm]; ring

/-- `ℤ_{(3)}` fails `PaperLib.ValuationRing.HasGreenbergApproximation`. -/
theorem not_hasGreenbergApproximation_localization_three :
    ¬ HasGreenbergApproximation LocalizationAtThree := by
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have : P.IsPrime := isPrime_span_three_int
  have hinj : Function.Injective (algebraMap ℤ LocalizationAtThree) :=
    IsLocalization.injective LocalizationAtThree P.primeCompl_le_nonZeroDivisors
  intro hG
  let f : Fin 1 → MvPolynomial (Fin 1) LocalizationAtThree :=
    fun _ ↦ MvPolynomial.X 0 ^ 2 - MvPolynomial.C (7 : LocalizationAtThree)
  let a : LocalizationAtThree := algebraMap ℤ LocalizationAtThree 3
  have ha₀ : a ≠ 0 := fun h0 ↦ (by decide : (3 : ℤ) ≠ 0) (hinj (by simpa [a] using h0))
  have ha_mem : a ∈ IsLocalRing.maximalIdeal LocalizationAtThree :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff LocalizationAtThree P 3).mpr
      (Ideal.subset_span rfl)
  have ha_unit : ¬ IsUnit a := (IsLocalRing.mem_maximalIdeal a).mp ha_mem
  obtain ⟨N, b, _, hb₀, h_approx⟩ := hG 1 1 f
  obtain ⟨_, h_approx_a⟩ := h_approx a ha₀ ha_unit
  obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj P.primeCompl b
  have hu₀ : u ≠ 0 := fun h0 ↦ hb₀ (by
    have hs_unit : IsUnit (algebraMap ℤ LocalizationAtThree s.1) :=
      IsLocalization.map_units LocalizationAtThree s
    exact mul_right_cancel₀ hs_unit.ne_zero (by simpa [h0] using hus))
  obtain ⟨k, t, hkt, ht_ndvd⟩ := exists_three_pow_mul_not_dvd u.natAbs (Int.natAbs_pos.mpr hu₀)
  have hb_dvd : b ∣ a ^ k := by
    have ht_unit : IsUnit (algebraMap ℤ LocalizationAtThree (t : ℤ)) :=
      IsLocalization.map_units LocalizationAtThree
        (⟨(t : ℤ), fun htP ↦ ht_ndvd (Ideal.mem_span_singleton.mp htP)⟩ : P.primeCompl)
    have hu_dvd : u ∣ (3 : ℤ) ^ k * (t : ℤ) :=
      Int.natAbs_dvd.mp (dvd_of_eq (by exact_mod_cast hkt))
    have hmap_dvd : algebraMap ℤ LocalizationAtThree u ∣
        a ^ k * algebraMap ℤ LocalizationAtThree (t : ℤ) := by
      simpa [a, map_mul, map_pow] using _root_.map_dvd (algebraMap ℤ LocalizationAtThree) hu_dvd
    have hb_u : b ∣ algebraMap ℤ LocalizationAtThree u :=
      ⟨algebraMap ℤ LocalizationAtThree s.1, hus.symm⟩
    exact (hb_u.trans hmap_dvd).trans ⟨↑ht_unit.unit⁻¹, by simp [mul_assoc]⟩
  obtain ⟨c, hc⟩ := exists_int_three_pow_dvd_sq_sub_seven (N + k)
  let z : Fin 1 → LocalizationAtThree := fun _ ↦ algebraMap ℤ LocalizationAtThree c
  have hz_dvd : ∀ j : Fin 1, a ^ N * b ∣ MvPolynomial.eval z (f j) := by
    intro j
    fin_cases j
    have hev : MvPolynomial.eval z (f 0) = algebraMap ℤ LocalizationAtThree (c ^ 2 - 7) := by
      simp [f, z, map_sub, map_pow]
    have hpow_dvd : a ^ (N + k + 1) ∣ MvPolynomial.eval z (f 0) := by
      rw [hev]
      simpa [a, map_pow] using _root_.map_dvd (algebraMap ℤ LocalizationAtThree) hc
    have hmul_dvd : a ^ N * b ∣ a ^ (N + k) := by
      rw [pow_add]
      exact mul_dvd_mul_left (a ^ N) hb_dvd
    exact hmul_dvd.trans ((pow_dvd_pow a (by omega : N + k ≤ N + k + 1)).trans hpow_dvd)
  obtain ⟨z', hz'0, _⟩ := h_approx_a z hz_dvd
  exact not_exists_sq_eq_seven_locThree ⟨z' 0,
    sub_eq_zero.mp (by simpa [f] using hz'0 0)⟩

/-! ### Sharpness counterexample 3: necessity of completion separability in char `2` -/

section CharTwoSeparabilitySharpness

private abbrev PS2 : Type := PowerSeries (ZMod 2)

private abbrev FracPS2 : Type := FractionRing PS2

private abbrev Poly2 : Type := Polynomial (ZMod 2)

private noncomputable def poly2ToFracPS2 : Poly2 →+* FracPS2 :=
  (algebraMap PS2 FracPS2).comp Polynomial.coeToPowerSeries.ringHom

private lemma poly2ToFracPS2_injective : Function.Injective poly2ToFracPS2 :=
  (IsFractionRing.injective PS2 FracPS2).comp fun _ _ h ↦
    Polynomial.coe_injective (ZMod 2) (by simpa using h)

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hcnt
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  exact Bool.not_ne_self (g n n) (congrFun hn n).symm

private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] : Countable R[X] :=
  Function.Injective.countable
    (f := fun p : R[X] ↦ (⟨p.support, p.coeff, fun _ ↦ Polynomial.mem_support_iff⟩ : ℕ →₀ R))
    fun _ _ h ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ congrArg (fun f : ℕ →₀ R ↦ f n) h

private lemma exists_transcendental_powerSeries :
    ∃ f : PS2, ¬ @IsAlgebraic Poly2 FracPS2 _ _ poly2ToFracPS2.toAlgebra
      (algebraMap PS2 FracPS2 f) := by
  classical
  let _ : Algebra Poly2 FracPS2 := poly2ToFracPS2.toAlgebra
  by_contra h_all
  push Not at h_all
  let S_alg : Set FracPS2 := {x : FracPS2 | IsAlgebraic Poly2 x}
  have hS_eq : S_alg = ⋃ p : {p : Polynomial Poly2 // p ≠ 0},
      {x : FracPS2 | Polynomial.aeval x p.1 = 0} := by
    ext x; simp [S_alg, IsAlgebraic]
  have h_fin : ∀ p : {p : Polynomial Poly2 // p ≠ 0},
      {x : FracPS2 | Polynomial.aeval x p.1 = 0}.Finite := fun p ↦ by
    have hmap_ne : p.1.map (algebraMap Poly2 FracPS2) ≠ 0 :=
      Polynomial.map_ne_zero_iff poly2ToFracPS2_injective |>.mpr p.2
    refine ((p.1.map (algebraMap Poly2 FracPS2)).roots.toFinset).finite_toSet.subset
      fun x hx ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hx
  have : Countable Poly2 := countable_polynomial
  have : Countable (Polynomial Poly2) := countable_polynomial
  have hS_cnt : S_alg.Countable := hS_eq ▸ Set.countable_iUnion fun p ↦ (h_fin p).countable
  have : Countable S_alg := hS_cnt.to_subtype
  let emb : (ℕ → Bool) → S_alg := fun b ↦
    ⟨algebraMap PS2 FracPS2 (PowerSeries.mk fun n ↦ if b n then 1 else 0),
      h_all _⟩
  have hemb_inj : Function.Injective emb := fun b₁ b₂ h ↦ by
    have hps := IsFractionRing.injective PS2 FracPS2 (congrArg Subtype.val h)
    funext n
    have hc := congrArg (PowerSeries.coeff n) hps
    simp only [PowerSeries.coeff_mk] at hc
    cases hb1 : b₁ n <;> cases hb2 : b₂ n <;> simp_all
  exact not_countable_nat_bool (Function.Injective.countable hemb_inj)

private lemma sub_sq_char_two {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a - b) ^ 2 = a ^ 2 - b ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc (a - b) ^ 2 = a ^ 2 - 2 * a * b + (2 * b ^ 2 - b ^ 2) := by ring
    _ = a ^ 2 - b ^ 2 := by rw [h2]; ring

private lemma not_isSeparable_of_sq_eq_of_charTwo {K L : Type*} [Field K] [CharP K 2]
    [Field L] [Algebra K L] {y : L} {c : K} (hy_sq : y ^ 2 = algebraMap K L c)
    (hy_not_mem : ∀ x : K, algebraMap K L x ≠ y) :
    ¬ IsSeparable K y := by
  intro hsep
  let pK : Polynomial K := Polynomial.X ^ 2 - Polynomial.C c
  have hpK_monic : pK.Monic := Polynomial.monic_X_pow_sub_C c (by decide)
  have hpK_eval : Polynomial.aeval y pK = 0 := by
    simp [pK, hy_sq]
  have hpK_int : IsIntegral K y := ⟨pK, hpK_monic, hpK_eval⟩
  have hdvd : minpoly K y ∣ pK := minpoly.dvd K y hpK_eval
  have hdeg_le : (minpoly K y).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd hpK_monic.ne_zero).trans_eq
      (Polynomial.natDegree_X_pow_sub_C (n := 2) c)
  have hdeg_pos : 0 < (minpoly K y).natDegree := minpoly.natDegree_pos hpK_int
  have hdeg_ne_one : (minpoly K y).natDegree ≠ 1 := fun h1 ↦ by
    have h_eq := (minpoly.monic hpK_int).eq_X_add_C h1
    have h0 : Polynomial.aeval y (minpoly K y) = 0 := minpoly.aeval K y
    rw [h_eq, map_add, aeval_X, aeval_C] at h0
    exact hy_not_mem (-(minpoly K y).coeff 0)
      (by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm)
  have hdeg_two : (minpoly K y).natDegree = 2 := by omega
  have hmin_eq : minpoly K y = pK :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hpK_int) hpK_monic hdvd
      (by rw [Polynomial.natDegree_X_pow_sub_C, hdeg_two])).symm
  have hpK_sep : pK.Separable := hmin_eq ▸ hsep
  have hpK_deriv : pK.derivative = 0 := by
    simp only [pK, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    rw [CharP.cast_eq_zero K 2, map_zero, zero_mul]
  exact Polynomial.not_isUnit_of_natDegree_pos pK
    (by rw [Polynomial.natDegree_X_pow_sub_C]; decide)
    (isCoprime_zero_right.mp (hpK_deriv ▸ hpK_sep))

/-- **Sharpness of completion separability on Henselian discrete valuation domains**: there exists a
characteristic-`2` Henselian discrete valuation domain `V` that fails
`PaperLib.ValuationRing.HasGreenbergApproximation` and whose completed fraction field is not
transcendentally separable over `FractionRing V`. -/
theorem exists_henselian_valuationRing_not_hasGreenbergApproximation :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : ValuationRing V) (_ : HenselianLocalRing V),
      CharP V 2 ∧
      ¬ HasGreenbergApproximation V ∧
      ¬ Algebra.IsTranscendentalSeparable (FractionRing V)
          (ValuationRing.valuation V (FractionRing V)).Completion := by
  classical
  have : CharP PS2 2 :=
    (PowerSeries.C.charP_iff (PowerSeries.C_injective (R := ZMod 2)) 2).mp inferInstance
  have : CharP FracPS2 2 :=
    ((algebraMap PS2 FracPS2).charP_iff (IsFractionRing.injective PS2 FracPS2) 2).mp inferInstance
  let _ : Algebra Poly2 FracPS2 := poly2ToFracPS2.toAlgebra
  obtain ⟨f, hf_tr⟩ := exists_transcendental_powerSeries
  let fE : FracPS2 := algebraMap PS2 FracPS2 f
  let ψ : Polynomial Poly2 →+* FracPS2 := (Polynomial.aeval (R := Poly2) (fE ^ 2)).toRingHom
  have hψ_inj : Function.Injective ψ :=
    (RingHom.injective_iff_ker_eq_bot ψ).mpr <| eq_bot_iff.mpr fun P hP ↦ by
      rw [RingHom.mem_ker] at hP
      have hexp : Polynomial.aeval fE (Polynomial.expand Poly2 2 P) = 0 := by
        simpa [ψ, Polynomial.expand_aeval] using hP
      by_contra hP0
      exact hf_tr ⟨Polynomial.expand Poly2 2 P,
        fun h0 ↦ hP0 (Polynomial.expand_injective (by decide : 0 < 2) (by simpa using h0)), hexp⟩
  let F : Subfield FracPS2 :=
    { carrier := {z | ∃ P Q : Polynomial Poly2, Q ≠ 0 ∧ z = ψ P / ψ Q}
      mul_mem' := fun ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩ ↦
        ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by rw [h₁, h₂, map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      add_mem' := fun ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩ ↦
        have hψ1 : ψ Q₁ ≠ 0 := fun h0 ↦ hQ₁ (hψ_inj (by simpa using h0))
        have hψ2 : ψ Q₂ ≠ 0 := fun h0 ↦ hQ₂ (hψ_inj (by simpa using h0))
        ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by
          rw [h₁, h₂, div_add_div _ _ hψ1 hψ2]; simp [map_add, map_mul]⟩
      neg_mem' := fun ⟨P, Q, hQ, h⟩ ↦ ⟨-P, Q, hQ, by rw [h, map_neg, neg_div]⟩
      inv_mem' := fun _ ⟨P, Q, _, h⟩ ↦ if hP : P = 0 then
        ⟨0, 1, one_ne_zero, by simp [h, hP]⟩
        else ⟨Q, P, hP, by rw [h, inv_div]⟩ }
  have hfE_not_F : fE ∉ F := by
    rintro ⟨P, Q, hQ0, hf_eq⟩
    have hψQ : ψ Q ≠ 0 := fun h0 ↦ hQ0 (hψ_inj (by simpa using h0))
    have hrel : fE * ψ Q - ψ P = 0 := by rw [hf_eq, div_mul_cancel₀ _ hψQ, sub_self]
    let G : Polynomial Poly2 :=
      Polynomial.X * Polynomial.expand Poly2 2 Q - Polynomial.expand Poly2 2 P
    have hG_eval : Polynomial.aeval fE G = 0 := by
      simpa [G, ψ, Polynomial.expand_aeval] using hrel
    have hG_ne : G ≠ 0 := by
      intro hG0
      let d := Q.natDegree
      have hQd : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      have hc := congrArg (fun H : Polynomial Poly2 ↦ H.coeff (2 * d + 1)) hG0
      have hexpQ : (Polynomial.X * Polynomial.expand Poly2 2 Q).coeff (2 * d + 1) = Q.coeff d := by
        rw [mul_comm, Polynomial.coeff_mul_X, Polynomial.coeff_expand_mul' (by decide : 0 < 2)]
      have hexpP : (Polynomial.expand Poly2 2 P).coeff (2 * d + 1) = 0 := by
        rw [Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_right_iff]
        omega
      simp only [G, coeff_sub, hexpQ, hexpP, sub_zero, coeff_zero] at hc
      exact hQd hc
    exact hf_tr ⟨G, hG_ne, hG_eval⟩
  let S_if : IntermediateField F FracPS2 := separableClosure F FracPS2
  let S : Subfield FracPS2 := S_if.toSubfield
  have hF_le_S : F ≤ S := fun x hx ↦
    mem_separableClosure_iff.mpr (isSeparable_algebraMap (⟨x, hx⟩ : F))
  have hfE_sq_mem_S : fE ^ 2 ∈ S := hF_le_S ⟨Polynomial.X, 1, one_ne_zero, by simp [ψ]⟩
  have hcharF : CharP F 2 := (F.subtype.charP_iff Subtype.val_injective 2).mpr inferInstance
  have hfE_not_S : fE ∉ S := fun hfS ↦
    not_isSeparable_of_sq_eq_of_charTwo (K := F) (L := FracPS2)
      (c := ⟨fE ^ 2, ⟨Polynomial.X, 1, one_ne_zero, by simp [ψ]⟩⟩) rfl
      (fun x hx ↦ hfE_not_F (by simpa using hx ▸ x.2)) (mem_separableClosure_iff.mp hfS)
  let V_sub : Subring PS2 := S.toSubring.comap (algebraMap PS2 FracPS2)
  let V := V_sub
  have hinj_VE : Function.Injective ((algebraMap PS2 FracPS2).comp V_sub.subtype) :=
    (IsFractionRing.injective PS2 FracPS2).comp Subtype.val_injective
  have hcharV : CharP V 2 := (V_sub.subtype.charP_iff Subtype.val_injective 2).mpr inferInstance
  have hX_mem_V : (PowerSeries.X : PS2) ∈ V_sub :=
    hF_le_S ⟨Polynomial.C Polynomial.X, 1, one_ne_zero, by
      simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_one, div_one]
      change algebraMap PS2 FracPS2 PowerSeries.X = poly2ToFracPS2 Polynomial.X
      simp [poly2ToFracPS2]⟩
  let XV : V := ⟨PowerSeries.X, hX_mem_V⟩
  have hXV_ne : XV ≠ 0 := fun h0 ↦ PowerSeries.X_ne_zero (congrArg Subtype.val h0)
  have hunit_iff : ∀ v : V, IsUnit v ↔ IsUnit (v.1 : PS2) := fun v ↦
    ⟨fun hv ↦ hv.map V_sub.subtype, fun ⟨u, hu⟩ ↦ by
      have hv_ne : algebraMap PS2 FracPS2 v.1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective PS2 FracPS2)).mpr (hu ▸ u.ne_zero)
      have hmul : algebraMap PS2 FracPS2 v.1 * algebraMap PS2 FracPS2 (↑u⁻¹ : PS2) = 1 := by
        rw [← map_mul, ← hu, Units.mul_inv, map_one]
      have hu_inv_mem : (↑u⁻¹ : PS2) ∈ V_sub := by
        change algebraMap PS2 FracPS2 (↑u⁻¹ : PS2) ∈ S
        rw [mul_left_cancel₀ hv_ne (hmul.trans (mul_inv_cancel₀ hv_ne).symm)]; exact S.inv_mem v.2
      exact ⟨⟨v, ⟨↑u⁻¹, hu_inv_mem⟩,
        Subtype.ext (by change v.1 * ↑u⁻¹ = 1; rw [← hu, Units.mul_inv]),
        Subtype.ext (by change ↑u⁻¹ * v.1 = 1; rw [← hu, Units.inv_mul])⟩, rfl⟩⟩
  have hXV_not_unit : ¬ IsUnit XV := by
    rw [hunit_iff, PowerSeries.isUnit_iff_constantCoeff]; simp [XV]
  have hfactor : ∀ v : V, v ≠ 0 → ∃ (k : ℕ) (u : Vˣ), v = XV ^ k * ↑u := fun v hv0 ↦ by
    have hv_ps0 : (v.1 : PS2) ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
    let k := v.1.order.toNat; let d : PS2 := v.1.divXPowOrder
    have h_eq : PowerSeries.X ^ k * d = v.1 := PowerSeries.X_pow_order_mul_divXPowOrder
    have hd_mem : d ∈ V_sub := by
      change algebraMap PS2 FracPS2 d ∈ S
      have hX_ne : algebraMap PS2 FracPS2 (PowerSeries.X ^ k) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective PS2 FracPS2)).mpr
          (pow_ne_zero k PowerSeries.X_ne_zero)
      have hd_eq : algebraMap PS2 FracPS2 d =
          algebraMap PS2 FracPS2 v.1 / algebraMap PS2 FracPS2 (PowerSeries.X ^ k) :=
        (eq_div_iff hX_ne).mpr (by rw [mul_comm, ← map_mul, h_eq])
      rw [hd_eq, map_pow]; exact S.div_mem v.2 (S.pow_mem hX_mem_V k)
    obtain ⟨u, hu⟩ := (hunit_iff ⟨d, hd_mem⟩).mpr (PowerSeries.isUnit_divided_by_X_pow_order hv_ps0)
    exact ⟨k, u, Subtype.ext (by
      change v.1 = PowerSeries.X ^ k * (u : V).1; rw [congrArg Subtype.val hu, h_eq])⟩
  have hXV_irr : Irreducible XV :=
    ⟨hXV_not_unit, fun a b hab ↦
      (PowerSeries.irreducible_X.isUnit_or_isUnit (congrArg Subtype.val hab)).imp
        (hunit_iff a).mpr (hunit_iff b).mpr⟩
  have hDVR : IsDiscreteValuationRing V :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨XV, hXV_irr, fun {v} hv0 ↦ let ⟨k, u, hv⟩ := hfactor v hv0; ⟨k, u, hv.symm⟩⟩
  have hValRing : ValuationRing V := inferInstance
  have hmax_V : IsLocalRing.maximalIdeal V = Ideal.span {XV} := hXV_irr.maximalIdeal_eq
  have hHens : HenselianLocalRing V :=
    { is_henselian := fun g hg_monic a₀ hga₀ hderiv ↦ by
        let I_ps : Ideal PS2 := Ideal.span {PowerSeries.X}
        have hI_ps_max : I_ps = IsLocalRing.maximalIdeal PS2 :=
          PowerSeries.maximalIdeal_eq_span_X.symm
        have hga₀_ps : (g.map V_sub.subtype).eval (V_sub.subtype a₀) ∈ I_ps := by
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hmax_V ▸ hga₀)
          rw [Ideal.mem_span_singleton, Polynomial.eval_map_apply]
          exact ⟨c.1, congrArg Subtype.val hc⟩
        have hderiv_ps :
            IsUnit ((Ideal.Quotient.mk I_ps)
              ((g.map V_sub.subtype).derivative.eval (V_sub.subtype a₀))) := by
          rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
          exact ((hunit_iff _).mp hderiv).map (Ideal.Quotient.mk I_ps)
        obtain ⟨y, hy_root, hy_sub⟩ :=
          HenselianRing.is_henselian (g.map V_sub.subtype) (hg_monic.map V_sub.subtype)
            (V_sub.subtype a₀) hga₀_ps hderiv_ps
        have hy_mk : Ideal.Quotient.mk I_ps y = Ideal.Quotient.mk I_ps (V_sub.subtype a₀) :=
          Ideal.Quotient.eq.mpr hy_sub
        have hy_deriv_ne : (g.map V_sub.subtype).derivative.eval y ≠ 0 := fun h0 ↦ by
          have hmk_eq : Ideal.Quotient.mk I_ps ((g.map V_sub.subtype).derivative.eval y) =
              Ideal.Quotient.mk I_ps
                ((g.map V_sub.subtype).derivative.eval (V_sub.subtype a₀)) := by
            rw [← Polynomial.eval₂_at_apply, hy_mk, Polynomial.eval₂_at_apply]
          rw [h0, map_zero] at hmk_eq
          have : Nontrivial (PS2 ⧸ I_ps) :=
            Ideal.Quotient.nontrivial_iff.mpr
              (hI_ps_max ▸ (IsLocalRing.maximalIdeal.isMaximal PS2).ne_top)
          exact not_isUnit_zero (hmk_eq ▸ hderiv_ps)
        let yE : FracPS2 := algebraMap PS2 FracPS2 y
        let ι_VS : V →+* S_if :=
          { toFun := fun v ↦ ⟨algebraMap PS2 FracPS2 v.1, v.2⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.1 b.1)
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
        let gS : Polynomial S_if := g.map ι_VS
        have hcomp_VS : (algebraMap S_if FracPS2).comp ι_VS =
            (algebraMap PS2 FracPS2).comp V_sub.subtype := RingHom.ext fun _ ↦ rfl
        have hgS_aeval : Polynomial.aeval yE gS = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]; dsimp only [gS]
          rw [Polynomial.map_map, hcomp_VS, ← Polynomial.map_map, Polynomial.eval_map_apply,
            hy_root.eq_zero, map_zero]
        have hgS_deriv_ne : Polynomial.aeval yE gS.derivative ≠ 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map]
          dsimp only [gS]
          rw [Polynomial.map_map, hcomp_VS, ← Polynomial.map_map, Polynomial.derivative_map,
            Polynomial.eval_map_apply]
          exact (map_ne_zero_iff _ (IsFractionRing.injective PS2 FracPS2)).mpr hy_deriv_ne
        have hyE_int : IsIntegral S_if yE := ⟨gS, hg_monic.map ι_VS, hgS_aeval⟩
        obtain ⟨h, hgS_eq⟩ := minpoly.dvd S_if yE hgS_aeval
        have hmin_deriv_ne : (minpoly S_if yE).derivative ≠ 0 := fun h0 ↦
          hgS_deriv_ne (by
            rw [hgS_eq, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul,
              minpoly.aeval, zero_mul])
        have hyE_sep : IsSeparable S_if yE :=
          (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hyE_int)).mpr
            hmin_deriv_ne
        have hyE_bot : yE ∈ separableClosure S_if FracPS2 := mem_separableClosure_iff.mpr hyE_sep
        rw [separableClosure.separableClosure_eq_bot] at hyE_bot
        obtain ⟨s_y, hs_y⟩ := IntermediateField.mem_bot.mp hyE_bot
        have hy_mem_V : y ∈ V_sub := by change yE ∈ S; exact hs_y ▸ s_y.2
        let yV : V := ⟨y, hy_mem_V⟩
        have hyV_sub : yV - a₀ ∈ IsLocalRing.maximalIdeal V := by
          rw [hmax_V, Ideal.mem_span_singleton]
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy_sub
          by_cases hc0 : c = 0
          · exact ⟨0, Subtype.ext (by
              simp only [yV, hc0, AddSubgroupClass.coe_sub, mul_zero,
                ZeroMemClass.coe_zero] at hc ⊢; exact hc)⟩
          · have hX_ne : algebraMap PS2 FracPS2 PowerSeries.X ≠ 0 :=
              (map_ne_zero_iff _ (IsFractionRing.injective PS2 FracPS2)).mpr PowerSeries.X_ne_zero
            have hc_mem : c ∈ V_sub := by
              change algebraMap PS2 FracPS2 c ∈ S
              have hc_eq : algebraMap PS2 FracPS2 c =
                  (algebraMap PS2 FracPS2 y - algebraMap PS2 FracPS2 (V_sub.subtype a₀)) /
                    algebraMap PS2 FracPS2 PowerSeries.X :=
                (eq_div_iff hX_ne).mpr (by rw [mul_comm, ← map_mul, ← map_sub, hc])
              rw [hc_eq]; exact S.div_mem (S.sub_mem hy_mem_V a₀.2) hX_mem_V
            exact ⟨⟨c, hc_mem⟩, Subtype.ext hc⟩
        exact ⟨yV, hy_root.of_map Subtype.val_injective, hyV_sub⟩ }
  let f_sq : V := ⟨f ^ 2, by
    change algebraMap PS2 FracPS2 (f ^ 2) ∈ S; rw [map_pow]; exact hfE_sq_mem_S⟩
  let truncV : ℕ → V := fun m ↦
    ∑ j ∈ Finset.range m, if PowerSeries.coeff j f = 0 then 0 else XV ^ j
  have htrunc_dvd_ps : ∀ m : ℕ, (PowerSeries.X : PS2) ^ m ∣ (truncV m).1 - f := fun m ↦ by
    rw [PowerSeries.X_pow_dvd_iff]; intro i hi
    have hval : (truncV m).1 = ∑ j ∈ Finset.range m,
        if PowerSeries.coeff j f = 0 then (0 : PS2) else PowerSeries.X ^ j := by
      change V_sub.subtype (truncV m) = _; simp only [truncV, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> rfl
    rw [map_sub, hval, map_sum]
    have hsum : (∑ j ∈ Finset.range m,
        PowerSeries.coeff i (if PowerSeries.coeff j f = 0 then (0 : PS2) else PowerSeries.X ^ j)) =
        PowerSeries.coeff i f := by
      rw [Finset.sum_eq_single i]
      · split_ifs with h0
        · simp [h0]
        · rw [PowerSeries.coeff_X_pow_self]; generalize PowerSeries.coeff i f = c at h0 ⊢
          fin_cases c
          · exact (h0 rfl).elim
          · rfl
      · intro j _ hji; split_ifs <;> simp [PowerSeries.coeff_X_pow, hji.symm]
      · exact fun hi_not ↦ (hi_not (Finset.mem_range.mpr hi)).elim
    rw [hsum, sub_self]
  have htrunc_sq_dvd_V : ∀ m : ℕ, XV ^ m ∣ truncV m ^ 2 - f_sq := fun m ↦ by
    obtain ⟨q_ps, hq_ps⟩ := htrunc_dvd_ps m
    have hsq_ps : (truncV m ^ 2 - f_sq).1 =
        (PowerSeries.X : PS2) ^ m * (PowerSeries.X ^ m * q_ps ^ 2) := by
      change (truncV m).1 ^ 2 - f ^ 2 = _
      rw [← sub_sq_char_two, hq_ps, mul_pow, ← pow_mul, mul_two, pow_add, mul_assoc]
    let r_ps : PS2 := PowerSeries.X ^ m * q_ps ^ 2
    by_cases hr0 : r_ps = 0
    · exact ⟨0, Subtype.ext (by
        change (truncV m ^ 2 - f_sq).1 = (XV ^ m * 0).1
        rw [hsq_ps, mul_eq_zero_of_right _ hr0]; simp)⟩
    · have hr_mem : r_ps ∈ V_sub := by
        change algebraMap PS2 FracPS2 r_ps ∈ S
        have hXm_ne : algebraMap PS2 FracPS2 (PowerSeries.X ^ m) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective PS2 FracPS2)).mpr
            (pow_ne_zero m PowerSeries.X_ne_zero)
        have hr_eq : algebraMap PS2 FracPS2 r_ps =
            algebraMap PS2 FracPS2 (truncV m ^ 2 - f_sq).1 /
              algebraMap PS2 FracPS2 (PowerSeries.X ^ m) :=
          (eq_div_iff hXm_ne).mpr (by rw [mul_comm, ← map_mul, ← hsq_ps])
        rw [hr_eq, map_pow]; exact S.div_mem (truncV m ^ 2 - f_sq).2 (S.pow_mem hX_mem_V m)
      exact ⟨⟨r_ps, hr_mem⟩, Subtype.ext hsq_ps⟩
  have hnot_GA : ¬ HasGreenbergApproximation V := fun hGA ↦ by
    let P_sys : Fin 1 → MvPolynomial (Fin 1) V :=
      fun _ ↦ MvPolynomial.X 0 ^ 2 - MvPolynomial.C f_sq
    obtain ⟨N, b, _, hb0, h_approx⟩ := hGA 1 1 P_sys
    obtain ⟨_, h_approx_XV⟩ := h_approx XV hXV_ne hXV_not_unit
    obtain ⟨k, u, hbu⟩ := hfactor b hb0
    let z : Fin 1 → V := fun _ ↦ truncV (N + k)
    have hz_dvd : ∀ j : Fin 1, XV ^ N * b ∣ MvPolynomial.eval z (P_sys j) := fun j ↦ by
      fin_cases j
      have hev : MvPolynomial.eval z (P_sys 0) = truncV (N + k) ^ 2 - f_sq := by simp [P_sys, z]
      rw [hev, hbu, ← mul_assoc, ← pow_add]
      obtain ⟨r, hr⟩ := htrunc_sq_dvd_V (N + k)
      exact ⟨↑u⁻¹ * r, by rw [hr]; simp [mul_assoc]⟩
    obtain ⟨z', hz'0, _⟩ := h_approx_XV z hz_dvd
    have hz'_sq : (z' 0).1 ^ 2 - f ^ 2 = 0 :=
      congrArg Subtype.val (by simpa [P_sys] using hz'0 0 : z' 0 ^ 2 - f_sq = 0)
    rw [← sub_sq_char_two] at hz'_sq
    have hf_eq : f = (z' 0).1 := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz'_sq)).symm
    have hfE_eq : fE = algebraMap PS2 FracPS2 (z' 0).1 := congrArg (algebraMap PS2 FracPS2) hf_eq
    exact hfE_not_S (hfE_eq ▸ (z' 0).2)
  have hnot_TS : ¬ Algebra.IsTranscendentalSeparable (FractionRing V)
      (ValuationRing.valuation V (FractionRing V)).Completion := fun hTS ↦ by
    let K := FractionRing V
    let v := ValuationRing.valuation V K
    let hv : v.Integers V := ValuationRing.integers V K
    let K_hat := v.Completion
    have hcharK : CharP K 2 :=
      ((algebraMap V K).charP_iff (IsFractionRing.injective V K) 2).mp hcharV
    let φ_KE : K →+* FracPS2 := IsFractionRing.lift hinj_VE
    have hφ_mem_S : ∀ x : K, φ_KE x ∈ S := fun x ↦ by
      obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := V) x
      rw [← hab, map_div₀, IsFractionRing.lift_algebraMap hinj_VE a,
        IsFractionRing.lift_algebraMap hinj_VE b]
      exact S.div_mem a.2 b.2
    let c_K : K := algebraMap V K f_sq
    have hno_root_K : ∀ x : K, x ^ 2 ≠ c_K := fun x hx ↦ by
      have hx_ps : φ_KE x ^ 2 - fE ^ 2 = 0 := by
        have h1 := congrArg φ_KE hx
        rw [map_pow, IsFractionRing.lift_algebraMap hinj_VE f_sq] at h1
        change φ_KE x ^ 2 = algebraMap PS2 FracPS2 (f ^ 2) at h1
        exact sub_eq_zero.mpr (by rwa [map_pow] at h1)
      rw [← sub_sq_char_two] at hx_ps
      have hf_eq : fE = φ_KE x := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx_ps)).symm
      exact hfE_not_S (hf_eq ▸ hφ_mem_S x)
    have hv_XV_lt : v (algebraMap V K XV) < 1 :=
      lt_of_le_of_ne (hv.map_le_one XV) fun h_eq ↦
        hXV_not_unit (hv.isUnit_of_one
          (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hXV_ne)) h_eq)
    have hv_XV_pos : 0 < v (algebraMap V K XV) :=
      (Valuation.pos_iff v).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hXV_ne)
    have htendsto_XV : Tendsto (fun m : ℕ ↦ WithVal.toVal v (algebraMap V K (XV ^ m)))
        atTop (𝓝 0) := by
      rw [(Valued.hasBasis_nhds_zero (WithVal v) _).tendsto_right_iff]
      intro γ _
      obtain ⟨r, t, hr0, ht0, hrt⟩ := Valuation.exists_div_eq_of_unit Valued.v γ
      let q : WithVal v := r / t
      have hq_rest : Valued.v.restrict q = γ.1 := by rw [← hrt, map_div₀]
      have hq_ne : q.ofVal ≠ 0 := by
        have hr_ne : r ≠ 0 := fun h0 ↦ hr0.ne' (by simp [h0])
        have ht_ne : t ≠ 0 := fun h0 ↦ ht0.ne' (by simp [h0])
        exact (WithVal.ofVal_eq_zero v q).not.mpr (div_ne_zero hr_ne ht_ne)
      obtain ⟨a, b, hb_nzd, hab⟩ := IsFractionRing.div_surjective (A := V) q.ofVal
      have ha0 : a ≠ 0 := fun h0 ↦ hq_ne (by simp [← hab, h0])
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_nzd
      obtain ⟨ka, ua, hau⟩ := hfactor a ha0
      have hva_le_vq : v (algebraMap V K a) ≤ v q.ofVal := by
        have hvb_pos : 0 < v (algebraMap V K b) :=
          (Valuation.pos_iff v).mpr ((map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hb0)
        rw [← hab, map_div₀, le_div_iff₀ hvb_pos]
        exact mul_le_of_le_one_right' (hv.map_le_one b)
      have hv_ka_lt : v (algebraMap V K (XV ^ (ka + 1))) < v (algebraMap V K a) := by
        rw [hau, map_mul, map_mul, hv.one_of_isUnit ua.isUnit, mul_one, pow_succ,
          map_mul, map_mul, map_pow, map_pow]
        exact mul_lt_of_lt_one_right (pow_pos hv_XV_pos ka) hv_XV_lt
      refine Filter.eventually_atTop.mpr ⟨ka + 1, fun m hm ↦ ?_⟩
      change Valued.v.restrict (WithVal.toVal v (algebraMap V K (XV ^ m))) < γ.1
      rw [← hq_rest, Valuation.restrict_lt_iff]
      exact ((hv.le_of_dvd (pow_dvd_pow XV hm)).trans_lt hv_ka_lt).trans_le hva_le_vq
    let s_val : ℕ → WithVal v := fun m ↦ WithVal.toVal v (algebraMap V K (truncV m))
    have htrunc_dvd_N : ∀ N m : ℕ, N ≤ m → XV ^ N ∣ truncV m - truncV N := fun N m hm ↦ by
      rw [← Finset.sum_Ico_eq_sub _ hm]; refine Finset.dvd_sum fun i hi ↦ ?_
      split_ifs
      · exact dvd_zero _
      · exact pow_dvd_pow XV (Finset.mem_Ico.mp hi).1
    have hcauchy_val : CauchySeq s_val := by
      refine Valued.cauchy_iff.mpr ⟨inferInstance, fun γ ↦ ?_⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((Valued.hasBasis_nhds_zero (WithVal v) _).tendsto_right_iff.mp htendsto_XV γ trivial)
      refine ⟨s_val '' Set.Ici N, Filter.image_mem_map (Filter.mem_atTop N), ?_⟩
      rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
      have hdvd : XV ^ N ∣ truncV m₂ - truncV m₁ := by
        have hsub : truncV m₂ - truncV m₁ = (truncV m₂ - truncV N) - (truncV m₁ - truncV N) := by
          ring
        rw [hsub]; exact dvd_sub (htrunc_dvd_N N m₂ hm₂) (htrunc_dvd_N N m₁ hm₁)
      have hle : Valued.v.restrict (s_val m₂ - s_val m₁) ≤
          Valued.v.restrict (WithVal.toVal v (algebraMap V K (XV ^ N))) := by
        rw [Valuation.restrict_le_iff]
        change v (algebraMap V K (truncV m₂) - algebraMap V K (truncV m₁)) ≤
          v (algebraMap V K (XV ^ N))
        rw [← map_sub]; exact hv.le_of_dvd hdvd
      exact hle.trans_lt (hN N le_rfl)
    let s_hat : ℕ → K_hat := fun m ↦ (s_val m : K_hat)
    have hcauchy_hat : CauchySeq s_hat :=
      (UniformSpace.Completion.uniformContinuous_coe (WithVal v)).comp_cauchySeq hcauchy_val
    obtain ⟨f_hat, hf_hat⟩ := cauchySeq_tendsto_of_complete hcauchy_hat
    have hsq_tendsto_zero : Tendsto (fun m ↦ s_hat m ^ 2 - algebraMap K K_hat c_K)
        atTop (𝓝 0) := by
      have h_val_zero : Tendsto
          (fun m ↦ WithVal.toVal v (algebraMap V K (truncV m ^ 2 - f_sq))) atTop (𝓝 0) := by
        rw [(Valued.hasBasis_nhds_zero (WithVal v) _).tendsto_right_iff]; intro γ hγ
        filter_upwards [(Valued.hasBasis_nhds_zero (WithVal v) _).tendsto_right_iff.mp
          htendsto_XV γ hγ] with m hm
        have hle : Valued.v.restrict (WithVal.toVal v (algebraMap V K (truncV m ^ 2 - f_sq))) ≤
            Valued.v.restrict (WithVal.toVal v (algebraMap V K (XV ^ m))) := by
          rw [Valuation.restrict_le_iff]; exact hv.le_of_dvd (htrunc_sq_dvd_V m)
        exact hle.trans_lt hm
      have h_coe := (UniformSpace.Completion.continuous_coe (WithVal v)).continuousAt.tendsto.comp
        h_val_zero
      simp only [UniformSpace.Completion.coe_zero] at h_coe
      refine h_coe.congr fun m ↦ ?_
      simp only [Function.comp_apply, map_sub, map_pow, WithVal.toVal_sub, WithVal.toVal_pow,
        UniformSpace.Completion.coe_sub]
      rw [sq (s_val m), UniformSpace.Completion.coe_mul, ← sq]; rfl
    have hf_hat_sq : f_hat ^ 2 = algebraMap K K_hat c_K :=
      sub_eq_zero.mp (tendsto_nhds_unique
        ((hf_hat.pow 2).sub tendsto_const_nhds) hsq_tendsto_zero)
    have hf_hat_not_K : ∀ x : K, algebraMap K K_hat x ≠ f_hat := fun x hx ↦
      hno_root_K x ((RingHom.injective (algebraMap K K_hat)) (by rw [map_pow, hx, hf_hat_sq]))
    let L : IntermediateField K K_hat := IntermediateField.adjoin K {f_hat}
    have hL_fin : Algebra.EssFiniteType K L :=
      IntermediateField.essFiniteType_iff.mpr
        (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton f_hat))
    have hf_hat_int : IsIntegral K f_hat :=
      ⟨Polynomial.X ^ 2 - Polynomial.C c_K, Polynomial.monic_X_pow_sub_C c_K (by decide),
        by simp [hf_hat_sq]⟩
    have hL_sep : Algebra.IsSeparable K L :=
      (Algebra.isSeparable_iff_isSeparablyGenerated_and_isAlgebraic K L).mpr
        ⟨hTS.forall_isSeparablyGenerated L hL_fin,
          IntermediateField.isAlgebraic_adjoin_simple hf_hat_int⟩
    exact not_isSeparable_of_sq_eq_of_charTwo hf_hat_sq hf_hat_not_K
      (Subalgebra.isSeparable_iff.mp hL_sep f_hat
        (IntermediateField.mem_adjoin_simple_self K f_hat))
  exact ⟨V, inferInstance, inferInstance, hDVR, hValRing, hHens, hcharV, hnot_GA, hnot_TS⟩

end CharTwoSeparabilitySharpness

end ValuationRing

end PaperLib
