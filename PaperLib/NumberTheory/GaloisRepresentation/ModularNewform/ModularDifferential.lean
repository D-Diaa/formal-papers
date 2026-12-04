module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenCore
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialCore
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialGalois
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialHecke
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialRegular
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialTrace
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateCuspMorphism
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateDifferentialPullback
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Ring

/-!
# Kodaira–Spencer Regular Differentials, Smooth Models, and Coleman–Edixhoven Bridge

This module assembles the complete Kodaira–Spencer regular differential package for weight-two
cusp forms on `X₁(M)` (`M ≥ 5`) under standard Lean axioms, re-exporting all submodules and
supplying the arithmetic smooth-model denominator and Coleman–Edixhoven wiring:

1. **Analytic construction and regularity** (`ModularDifferentialCore`,
   `ModularDifferentialRegular`): the Ramanujan–Serre derivative `q dj/dq = -E₄² E₆ / Δ`,
   the meromorphic quotient `cuspFormQuotientJ`, the everywhere-regular Weil differential
   `cuspFormToRegularDiff`, and its `q`-expansion `qExpansion_cuspFormToRegularDiff`.
2. **Intrinsic Weil differential trace and Hecke equivariance** (`ModularDifferentialHecke`,
   `ModularDifferentialTrace`, `ModularDifferentialGalois`): `weilDifferentialTrace`,
   diamond equivariance `diamondDiffOp_cuspFormToRegularDiff`, correspondence operators
   `heckeDiffOp`, Galois coset trace `cotrace_cuspFormToRegularDiff`, and full integral
   Hecke algebra equivariance `heckeAlgebraInt_cuspFormToRegularDiff`.
3. **Smooth affine `R`-model over `CoeffRingAtPrime f ℓ`** (Section 1 below): for a weight-two
   newform `f`, level `M ≥ 4`, and prime `ℓ ∤ M`, the moduli scheme
   `yOneCoeffRing f ℓ M := EllObj.yOne (Spec (CoeffRingAtPrime f ℓ)) M` is affine and smooth over
   `Spec (CoeffRingAtPrime f ℓ)` and receives the formal Tate curve cusp morphism.
4. **Uniform bounded `ℓ`-denominators and formal residue-tube pullbacks** (Section 2 below):
   every `K_f`-rational Kähler differential `ω ∈ K_f ⊗[R] Ω[A⁄R]` on an `R`-model admits a
   single uniform denominator power `ℓ^{B₀}` clearing all formal chart expansions simultaneously
   (`exists_uniform_prime_denom_kaehler_of_smooth_model`), and satisfies the formal residue-tube
   chain rule `h(ℓ V) d(ℓ V)` (`tube_pullback_of_smooth_model_kaehler`).
5. **Wiring into `TateDifferentialPullback`** (Section 3 below): discharges the uniform
   denominator bound and residue-tube pullback witnesses into
   `TateDifferentialPullback.coleman_edixhoven_weight_two_of_castelnuovo_corrZero`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005).
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton Univ. Press (1985), Chs. 2, 4, and 8.
* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chs. 3 and 7.
-/

public section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup HeckeRing.GL2 IsDedekindDomain
open Matrix.SpecialLinearGroup PowerSeries TauCeti TauCeti.AlgebraicGeometry UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open scoped BigOperators IntermediateField KaehlerDifferential LaurentSeries MatrixGroups
  ModularForm NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential

universe u v

/-! ### 1. Smooth Affine `R`-Model `Y₁(M)` over `CoeffRingAtPrime f ℓ` -/

section SmoothCoeffRingModel

/-- Every natural number not divisible by `ℓ` is a unit in `CoeffRingAtPrime f ℓ`. -/
theorem isUnit_natCast_of_not_dvd_coeffRingAtPrime {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] {m : ℕ} (hm : ¬ ℓ ∣ m) :
    IsUnit (m : CoeffRingAtPrime f ℓ) := by
  let mSub : primeToNatSubmonoid (𝓞 (TauCeti.CoefficientField f)) ℓ Fact.out :=
    ⟨(m : 𝓞 (TauCeti.CoefficientField f)), m, hm, rfl⟩
  simpa only [mSub, map_natCast] using IsLocalization.map_units (CoeffRingAtPrime f ℓ) mSub

/-- At good reduction (`¬ ℓ ∣ M`), the level `M` is invertible in `CoeffRingAtPrime f ℓ`. -/
theorem isUnit_level_coeffRingAtPrime {N M : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M) :
    IsUnit (M : CoeffRingAtPrime f ℓ) :=
  isUnit_natCast_of_not_dvd_coeffRingAtPrime f ℓ hℓM

/-- Every element of `TauCeti.CoefficientField f` lands in the image of `CoeffRingAtPrime f ℓ`
after multiplying by a finite power of `ℓ`. -/
theorem exists_pow_prime_mul_eq_coeffRingAtPrime {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (c : TauCeti.CoefficientField f) :
    ∃ (B : ℕ) (r : CoeffRingAtPrime f ℓ),
      (ℓ : TauCeti.CoefficientField f) ^ B * c = coeffRingAtPrimeHom f ℓ r := by
  have hℓ : ℓ.Prime := Fact.out
  have _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (le_refl 2)
  have hc_int : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
  obtain ⟨⟨m, hm_nzd⟩, hmc⟩ :=
    hc_int.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) c
  have hm0 : m ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hm_nzd
  set a : ℕ := m.natAbs
  have ha0 : a ≠ 0 := Int.natAbs_ne_zero.mpr hm0
  have ha_int : IsIntegral ℤ ((a : TauCeti.CoefficientField f) * c) := by
    have hmc' : IsIntegral ℤ ((m : TauCeti.CoefficientField f) * c) := by
      simpa only [Submonoid.smul_def, zsmul_eq_mul] using hmc
    rcases Int.natAbs_eq m with hpos | hneg
    · have hpos' : (a : ℤ) = m := hpos.symm
      have heq : (a : TauCeti.CoefficientField f) = (m : TauCeti.CoefficientField f) := by
        exact_mod_cast hpos'
      rwa [heq]
    · have hneg' : m = -(a : ℤ) := hneg
      have heq : (a : TauCeti.CoefficientField f) * c = -((m : TauCeti.CoefficientField f) * c) :=
        by
          have h1 : (m : TauCeti.CoefficientField f) = -(a : TauCeti.CoefficientField f) := by
            exact_mod_cast hneg'
          rw [h1, neg_mul, neg_neg]
      rw [heq]
      exact hmc'.neg
  set k : ℕ := a.factorization ℓ
  set u : ℕ := ordCompl[ℓ] a
  have hfac : ℓ ^ k * u = a := Nat.ordProj_mul_ordCompl_eq_self a ℓ
  have hu_ndvd : ¬ ℓ ∣ u := Nat.not_dvd_ordCompl hℓ ha0
  have hu0 : u ≠ 0 := fun h0 ↦ hu_ndvd (h0 ▸ dvd_zero ℓ)
  have hu_unit : IsUnit (u : CoeffRingAtPrime f ℓ) :=
    isUnit_natCast_of_not_dvd_coeffRingAtPrime f ℓ hu_ndvd
  let r_int : 𝓞 (TauCeti.CoefficientField f) := ⟨(a : TauCeti.CoefficientField f) * c, ha_int⟩
  let r : CoeffRingAtPrime f ℓ :=
    (↑hu_unit.unit⁻¹ : CoeffRingAtPrime f ℓ) *
      algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ) r_int
  refine ⟨k, r, ?_⟩
  have huK : (u : TauCeti.CoefficientField f) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  apply mul_left_cancel₀ huK
  have hleft : (u : TauCeti.CoefficientField f) * coeffRingAtPrimeHom f ℓ r =
      (a : TauCeti.CoefficientField f) * c := by
    have hmul : (u : CoeffRingAtPrime f ℓ) * r =
        algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ) r_int := by
      dsimp only [r]
      rw [← mul_assoc, hu_unit.mul_val_inv, one_mul]
    rw [← map_natCast (coeffRingAtPrimeHom f ℓ) u, ← map_mul, hmul, coeffRingAtPrimeHom_algebraMap]
    rfl
  rw [hleft, ← hfac, Nat.cast_mul, Nat.cast_pow]
  ring

/-- Uniform prime-power denominator clearing on any finite family of elements in
`TauCeti.CoefficientField f`. -/
theorem exists_pow_prime_mul_finset_eq_coeffRingAtPrime {N : ℕ} [NeZero N] {ι : Type*}
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (s : Finset ι)
    (c : ι → TauCeti.CoefficientField f) :
    ∃ B : ℕ, ∀ i ∈ s, ∃ r : CoeffRingAtPrime f ℓ,
      (ℓ : TauCeti.CoefficientField f) ^ B * c i = coeffRingAtPrimeHom f ℓ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨B₁, r₁, hr₁⟩ := exists_pow_prime_mul_eq_coeffRingAtPrime f ℓ (c a)
    obtain ⟨B₂, hB₂⟩ := ih
    refine ⟨max B₁ B₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · refine ⟨(ℓ : CoeffRingAtPrime f ℓ) ^ (max B₁ B₂ - B₁) * r₁, ?_⟩
      rw [map_mul, map_pow, map_natCast, ← hr₁, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (le_max_left B₁ B₂)]
    · obtain ⟨r₂, hr₂⟩ := hB₂ i his
      refine ⟨(ℓ : CoeffRingAtPrime f ℓ) ^ (max B₁ B₂ - B₂) * r₂, ?_⟩
      rw [map_mul, map_pow, map_natCast, ← hr₂, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (le_max_right B₁ B₂)]

/-- If `M` is a unit in a commutative ring `R`, then `M` is nonzero in every residue field of
`Spec R`. -/
theorem natCast_residueField_spec_ne_zero_of_isUnit {R : Type u} [CommRing R] {M : ℕ}
    (hM : IsUnit (M : R)) (s : Spec (.of R)) :
    (M : (Spec (.of R)).residueField s) ≠ 0 := by
  let ψ : R →+* (Spec (.of R)).residueField s :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ s trivial ≫
      (Spec (.of R)).residue s).hom
  simpa only [map_natCast] using (hM.map ψ).ne_zero

/-- The fine moduli scheme `Y₁(M)` over `Spec (CoeffRingAtPrime f ℓ)`. -/
noncomputable abbrev yOneCoeffRing {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (ℓ M : ℕ) [Fact ℓ.Prime] [NeZero M] : EllObj (Spec (.of (CoeffRingAtPrime f ℓ))) :=
  EllObj.yOne (Spec (.of (CoeffRingAtPrime f ℓ))) M

/-- At good reduction (`¬ ℓ ∣ M`), `Y₁(M)` over `Spec (CoeffRingAtPrime f ℓ)` is affine. -/
theorem isAffine_yOne_coeffRingAtPrime {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M) :
    IsAffine (yOneCoeffRing f ℓ M).base :=
  EllObj.isAffine_yOne_base (Spec (.of (CoeffRingAtPrime f ℓ))) M
    (natCast_residueField_spec_ne_zero_of_isUnit (isUnit_level_coeffRingAtPrime f ℓ hℓM))

/-- At good reduction (`4 ≤ M`, `¬ ℓ ∣ M`), the structure morphism
`Y₁(M) ⟶ Spec (CoeffRingAtPrime f ℓ)` is smooth. -/
theorem smooth_yOne_coeffRingAtPrime {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) :
    Smooth (yOneCoeffRing f ℓ M).structureMap :=
  EllObj.smooth_yOne_structureMap (Spec (.of (CoeffRingAtPrime f ℓ))) M
    (natCast_residueField_spec_ne_zero_of_isUnit (isUnit_level_coeffRingAtPrime f ℓ hℓM)) h4

/-- At good reduction (`4 ≤ M`, `¬ ℓ ∣ M`), `Y₁(M)` over `Spec (CoeffRingAtPrime f ℓ)` receives
the formal Tate curve cusp morphism over `Spec k⸨q⸩` for any separably closed field `k` equipped
with `fR : CoeffRingAtPrime f ℓ →+* k`. -/
theorem exists_formalTateCurveToYOne_coeffRingAtPrime {N M : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M)
    {k : Type} [Field k] [IsSepClosed k] (fR : CoeffRingAtPrime f ℓ →+* k) :
    ∃ (ζ : k) (hζ : IsPrimitiveRoot ζ M),
      let ζL := fieldConstLaurentHom k ζ
      let hζL := hζ.map_of_injective (RingHom.injective (fieldConstLaurentHom k))
      let fCusp := formalTateCurveToYOne fR h4 ζ hζ
      EllipticCurveGeom.pointsPullback
          (fCusp ≫ EllObj.yOneι (Spec (.of (CoeffRingAtPrime f ℓ))) M).isPullback
          (fCusp ≫ EllObj.yOneι (Spec (.of (CoeffRingAtPrime f ℓ))) M).zero_total
          (EllObj.universalTatePoint (Spec (.of (CoeffRingAtPrime f ℓ)))) =
        tateCurveRootPoint (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) ζL hζL ∧
      tateCurveAt (laurentSeriesParam k) (norm_laurentSeriesParam_lt_one k) =
        tateCurve.map (formalLaurentIntHom k) ∧
      (tateCurve.map (tateParamHom (CoeffRingAtPrime f ℓ))).toAffine.polynomialY.evalEval
          (tateFormalX (CoeffRingAtPrime f ℓ)) (tateFormalY (CoeffRingAtPrime f ℓ)) =
        eulerDiffDerivation (CoeffRingAtPrime f ℓ) (tateFormalX (CoeffRingAtPrime f ℓ)) ∧
      eulerDiffDerivation (CoeffRingAtPrime f ℓ) (tateFormalX (CoeffRingAtPrime f ℓ)) =
        2 * tateFormalY (CoeffRingAtPrime f ℓ) + tateFormalX (CoeffRingAtPrime f ℓ) ∧
      (tateCurve.map (tateParamHom (CoeffRingAtPrime f ℓ))).toAffine.polynomialX.evalEval
          (tateFormalX (CoeffRingAtPrime f ℓ)) (tateFormalY (CoeffRingAtPrime f ℓ)) =
        -eulerDiffDerivation (CoeffRingAtPrime f ℓ) (tateFormalY (CoeffRingAtPrime f ℓ)) :=
  exists_formalTateCurveToYOne_of_isUnit fR h4 (isUnit_level_coeffRingAtPrime f ℓ hℓM)

end SmoothCoeffRingModel

/-! ### 2. Uniform Bounded `ℓ`-Denominators and Residue-Tube Pullbacks on Kähler Differentials -/

section SmoothModelKaehlerDifferentials

/-- Mapping coefficients of a power series commutes with the formal derivative `d⁄dX`. -/
theorem powerSeries_map_derivative {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : R⟦X⟧) :
    PowerSeries.map φ (d⁄dX P) = d⁄dX (PowerSeries.map φ P) := by
  ext n
  simp [PowerSeries.coeff_derivative]

/-- Mapping coefficients of a power series commutes with scalar multiplication. -/
theorem powerSeries_map_smul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : R) (P : R⟦X⟧) :
    PowerSeries.map φ (r • P) = φ r • PowerSeries.map φ P := by
  ext n
  simp

/-- `R`-linear coefficient map `R⟦X⟧ →ₗ[R] K⟦X⟧` induced by `[Algebra R K]`. -/
noncomputable def powerSeriesMapLinearMap {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] :
    R⟦X⟧ →ₗ[R] K⟦X⟧ where
  toFun := PowerSeries.map (algebraMap R K)
  map_add' := map_add _
  map_smul' r P := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply, PowerSeries.map_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- Derivation `a ↦ d⁄dX (ψ a)` associated with an `R`-algebra formal chart `ψ : A →ₐ[R] R⟦X⟧`. -/
noncomputable def powerSeriesDerivOfAlgHom {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (ψ : A →ₐ[R] R⟦X⟧) [Algebra A R⟦X⟧]
    (hψ : ∀ a : A, algebraMap A R⟦X⟧ a = ψ a) : Derivation R A R⟦X⟧ where
  toLinearMap :=
    { toFun := fun a ↦ d⁄dX (ψ a)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, map_smul]
        exact (PowerSeries.derivative (R := R)).map_smul r (ψ a) }
  map_one_eq_zero' := by
    change d⁄dX (ψ 1) = 0
    rw [map_one, PowerSeries.derivative_one]
  leibniz' a b := by
    change d⁄dX (ψ (a * b)) = a • d⁄dX (ψ b) + b • d⁄dX (ψ a)
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
      hψ a, hψ b]

/-- Auxiliary pullback map from `Ω[A⁄R]` to `R⟦X⟧` given an explicit `[Algebra A R⟦X⟧]`
compatible with `ψ : A →ₐ[R] R⟦X⟧`. -/
noncomputable def kaehlerToPowerSeriesDerivAux {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (ψ : A →ₐ[R] R⟦X⟧) [Algebra A R⟦X⟧] [IsScalarTower R A R⟦X⟧]
    (hψ : ∀ a : A, algebraMap A R⟦X⟧ a = ψ a) : Ω[A⁄R] →ₗ[R] R⟦X⟧ :=
  (powerSeriesDerivOfAlgHom ψ hψ).liftKaehlerDifferential.restrictScalars R

private theorem kaehlerToPowerSeriesDerivAux_D {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (ψ : A →ₐ[R] R⟦X⟧) [Algebra A R⟦X⟧] [IsScalarTower R A R⟦X⟧]
    (hψ : ∀ a : A, algebraMap A R⟦X⟧ a = ψ a) (a : A) :
    kaehlerToPowerSeriesDerivAux ψ hψ (KaehlerDifferential.D R A a) = d⁄dX (ψ a) :=
  Derivation.liftKaehlerDifferential_comp_D (powerSeriesDerivOfAlgHom ψ hψ) a

private theorem kaehlerToPowerSeriesDerivAux_smul {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (ψ : A →ₐ[R] R⟦X⟧) [Algebra A R⟦X⟧] [IsScalarTower R A R⟦X⟧]
    (hψ : ∀ a : A, algebraMap A R⟦X⟧ a = ψ a) (a : A) (ω₀ : Ω[A⁄R]) :
    kaehlerToPowerSeriesDerivAux ψ hψ (a • ω₀) = ψ a * kaehlerToPowerSeriesDerivAux ψ hψ ω₀ := by
  simpa only [kaehlerToPowerSeriesDerivAux, LinearMap.restrictScalars_apply, Algebra.smul_def,
    hψ a] using (powerSeriesDerivOfAlgHom ψ hψ).liftKaehlerDifferential.map_smul a ω₀

/-- Pullback of an integral Kähler differential `ω₀ ∈ Ω[A⁄R]` to a formal power series
`h ∈ R⟦X⟧` (representing `h dX`) along a formal `R`-chart `ψ : A →ₐ[R] R⟦X⟧`. -/
noncomputable def kaehlerToPowerSeriesDeriv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (ψ : A →ₐ[R] R⟦X⟧) : Ω[A⁄R] →ₗ[R] R⟦X⟧ :=
  let _ : Algebra A R⟦X⟧ := ψ.toRingHom.toAlgebra
  let _ : IsScalarTower R A R⟦X⟧ := IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  kaehlerToPowerSeriesDerivAux ψ fun _ ↦ rfl

@[simp]
theorem kaehlerToPowerSeriesDeriv_D {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (ψ : A →ₐ[R] R⟦X⟧) (a : A) :
    kaehlerToPowerSeriesDeriv ψ (KaehlerDifferential.D R A a) = d⁄dX (ψ a) :=
  let _ : Algebra A R⟦X⟧ := ψ.toRingHom.toAlgebra
  let _ : IsScalarTower R A R⟦X⟧ := IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  kaehlerToPowerSeriesDerivAux_D ψ (fun _ ↦ rfl) a

@[simp]
theorem kaehlerToPowerSeriesDeriv_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (ψ : A →ₐ[R] R⟦X⟧) (a : A) (ω₀ : Ω[A⁄R]) :
    kaehlerToPowerSeriesDeriv ψ (a • ω₀) = ψ a * kaehlerToPowerSeriesDeriv ψ ω₀ :=
  let _ : Algebra A R⟦X⟧ := ψ.toRingHom.toAlgebra
  let _ : IsScalarTower R A R⟦X⟧ := IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  kaehlerToPowerSeriesDerivAux_smul ψ (fun _ ↦ rfl) a ω₀

/-- **Formal Chain Rule on Kähler Differentials**: composing a formal `R`-chart `ψ : A →ₐ[R] R⟦X⟧`
with power-series substitution `X ↦ g` (`HasSubst g`) pulls every Kähler differential `ω₀ ∈ Ω[A⁄R]`
back by `h(X) dX ↦ h(g) · (d⁄dX g) dX`. -/
theorem kaehlerToPowerSeriesDeriv_comp_subst {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (ψ : A →ₐ[R] R⟦X⟧) {g : R⟦X⟧} (hg : PowerSeries.HasSubst g) (ω₀ : Ω[A⁄R]) :
    kaehlerToPowerSeriesDeriv ((PowerSeries.substAlgHom hg).comp ψ) ω₀ =
      (kaehlerToPowerSeriesDeriv ψ ω₀).subst g * d⁄dX g := by
  have hmem : ω₀ ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    rw [kaehlerToPowerSeriesDeriv_D, kaehlerToPowerSeriesDeriv_D, AlgHom.comp_apply,
      PowerSeries.coe_substAlgHom hg, PowerSeries.derivative_subst hg]
  · rw [map_zero, map_zero, ← PowerSeries.coe_substAlgHom hg, map_zero, zero_mul]
  · intro x y _ _ hx hy
    rw [map_add, map_add, PowerSeries.subst_add hg, add_mul, hx, hy]
  · intro a x _ hx
    rw [kaehlerToPowerSeriesDeriv_smul, kaehlerToPowerSeriesDeriv_smul, AlgHom.comp_apply,
      PowerSeries.coe_substAlgHom hg, PowerSeries.subst_mul hg, hx, mul_assoc]

/-- Base-changed formal-chart evaluation `(K ⊗[R] Ω[A⁄R]) →ₗ[K] K⟦X⟧` sending
`c ⊗ₜ ω₀ ↦ c • map(h_{ω₀})`. -/
noncomputable def kaehlerBaseChangeToPowerSeriesDeriv {R K A : Type*} [CommRing R] [Field K]
    [CommRing A] [Algebra R A] [Algebra R K] (ψ : A →ₐ[R] R⟦X⟧) :
    (K ⊗[R] Ω[A⁄R]) →ₗ[K] K⟦X⟧ :=
  ((powerSeriesMapLinearMap (R := R) (K := K)).comp (kaehlerToPowerSeriesDeriv ψ)).liftBaseChange K

@[simp]
theorem kaehlerBaseChangeToPowerSeriesDeriv_tmul {R K A : Type*} [CommRing R] [Field K]
    [CommRing A] [Algebra R A] [Algebra R K] (ψ : A →ₐ[R] R⟦X⟧) (c : K) (ω₀ : Ω[A⁄R]) :
    kaehlerBaseChangeToPowerSeriesDeriv ψ (c ⊗ₜ[R] ω₀) =
      c • PowerSeries.map (algebraMap R K) (kaehlerToPowerSeriesDeriv ψ ω₀) := by
  rw [kaehlerBaseChangeToPowerSeriesDeriv, LinearMap.liftBaseChange_tmul]
  rfl

/-- **Uniform Denominator Clearing in `K ⊗[R] Ω[A⁄R]`**: whenever every element of `K` becomes
`R`-integral after multiplying by a power of `ℓ`, every `K`-rational differential
`ω ∈ K ⊗[R] Ω[A⁄R]` admits a single uniform exponent `B₀ : ℕ` and an integral differential
`ω₀ ∈ Ω[A⁄R]` with `ℓ^{B₀} • ω = 1 ⊗ₜ ω₀`, simultaneously clearing denominators across every
formal `R`-chart `ψ : A →ₐ[R] R⟦X⟧`. -/
theorem exists_uniform_prime_denom_kaehler {R K A : Type*} [CommRing R] [Field K]
    [CommRing A] [Algebra R A] [Algebra R K] (ℓ : ℕ)
    (hclear : ∀ c : K, ∃ (B : ℕ) (r : R), (ℓ : K) ^ B * c = algebraMap R K r)
    (ω : K ⊗[R] Ω[A⁄R]) :
    ∃ (B₀ : ℕ) (ω₀ : Ω[A⁄R]),
      (ℓ : K) ^ B₀ • ω = 1 ⊗ₜ[R] ω₀ ∧
      ∀ ψ : A →ₐ[R] R⟦X⟧,
        (ℓ : K) ^ B₀ • kaehlerBaseChangeToPowerSeriesDeriv ψ ω =
          PowerSeries.map (algebraMap R K) (kaehlerToPowerSeriesDeriv ψ ω₀) := by
  have hex : ∃ (B₀ : ℕ) (ω₀ : Ω[A⁄R]), (ℓ : K) ^ B₀ • ω = 1 ⊗ₜ[R] ω₀ := by
    induction ω using TensorProduct.inductionOn with
    | tmul c μ =>
      obtain ⟨B, r, hr⟩ := hclear c
      refine ⟨B, r • μ, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, hr, ← mul_one (algebraMap R K r),
        ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add x y ihx ihy =>
      obtain ⟨B₁, μ₁, h₁⟩ := ihx
      obtain ⟨B₂, μ₂, h₂⟩ := ihy
      refine ⟨max B₁ B₂,
        (ℓ : R) ^ (max B₁ B₂ - B₁) • μ₁ + (ℓ : R) ^ (max B₁ B₂ - B₂) • μ₂, ?_⟩
      have hscale : ∀ (B : ℕ) (z : K ⊗[R] Ω[A⁄R]) (μ : Ω[A⁄R]) (_hle : B ≤ max B₁ B₂),
          (ℓ : K) ^ B • z = 1 ⊗ₜ[R] μ →
          (ℓ : K) ^ max B₁ B₂ • z = 1 ⊗ₜ[R] ((ℓ : R) ^ (max B₁ B₂ - B) • μ) := by
        intro B z μ hle hz
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        rw [pow_add, mul_smul, hz, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          show (ℓ : K) ^ (max B₁ B₂ - B) = algebraMap R K ((ℓ : R) ^ (max B₁ B₂ - B)) by simp,
          ← mul_one (algebraMap R K _), ← Algebra.smul_def, TensorProduct.smul_tmul]
      rw [smul_add, hscale B₁ x μ₁ (le_max_left B₁ B₂) h₁,
        hscale B₂ y μ₂ (le_max_right B₁ B₂) h₂, TensorProduct.tmul_add]
  obtain ⟨B₀, ω₀, hω₀⟩ := hex
  refine ⟨B₀, ω₀, hω₀, fun ψ ↦ ?_⟩
  rw [← LinearMap.map_smul, hω₀, kaehlerBaseChangeToPowerSeriesDeriv_tmul, one_smul]

/-- **Uniform Bounded `ℓ`-Denominators on Smooth `CoeffRingAtPrime f ℓ`-Models**: specializing
`exists_uniform_prime_denom_kaehler` to `R := CoeffRingAtPrime f ℓ` and
`K := TauCeti.CoefficientField f`, every `K_f`-rational Kähler differential on an `R`-model has a
uniform denominator bound `ℓ^{B₀}` across all formal `R`-charts. -/
theorem exists_uniform_prime_denom_kaehler_of_smooth_model {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    {A : Type*} [CommRing A] [Algebra (CoeffRingAtPrime f ℓ) A] :
    let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
      (coeffRingAtPrimeHom f ℓ).toAlgebra
    ∀ ω : TauCeti.CoefficientField f ⊗[CoeffRingAtPrime f ℓ] Ω[A⁄CoeffRingAtPrime f ℓ],
      ∃ (B₀ : ℕ) (ω₀ : Ω[A⁄CoeffRingAtPrime f ℓ]),
        (ℓ : TauCeti.CoefficientField f) ^ B₀ • ω = 1 ⊗ₜ[CoeffRingAtPrime f ℓ] ω₀ ∧
        ∀ ψ : A →ₐ[CoeffRingAtPrime f ℓ] (CoeffRingAtPrime f ℓ)⟦X⟧,
          (ℓ : TauCeti.CoefficientField f) ^ B₀ • kaehlerBaseChangeToPowerSeriesDeriv ψ ω =
            PowerSeries.map (coeffRingAtPrimeHom f ℓ) (kaehlerToPowerSeriesDeriv ψ ω₀) := by
  dsimp only
  let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
    (coeffRingAtPrimeHom f ℓ).toAlgebra
  intro ω
  exact exists_uniform_prime_denom_kaehler (R := CoeffRingAtPrime f ℓ)
    (K := TauCeti.CoefficientField f) ℓ (exists_pow_prime_mul_eq_coeffRingAtPrime f ℓ) ω

/-- **Bounded `ℓ`-Denominators on Any Finite Set `S` of Good-Reduction Points**: immediate
specialization of `exists_uniform_prime_denom_kaehler_of_smooth_model` to any finite set `S`
equipped with formal `R`-charts `ψ_P : A →ₐ[R] R⟦X⟧`. -/
theorem exists_bounded_prime_denom_regularDiff_on_finset {N : ℕ} [NeZero N] {ι : Type*}
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    {A : Type*} [CommRing A] [Algebra (CoeffRingAtPrime f ℓ) A] :
    let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
      (coeffRingAtPrimeHom f ℓ).toAlgebra
    ∀ (ω : TauCeti.CoefficientField f ⊗[CoeffRingAtPrime f ℓ] Ω[A⁄CoeffRingAtPrime f ℓ])
      (S : Finset ι) (ψ : ι → A →ₐ[CoeffRingAtPrime f ℓ] (CoeffRingAtPrime f ℓ)⟦X⟧),
      ∃ B₀ : ℕ, ∀ P ∈ S, ∃ h_P : (CoeffRingAtPrime f ℓ)⟦X⟧,
        (ℓ : TauCeti.CoefficientField f) ^ B₀ • kaehlerBaseChangeToPowerSeriesDeriv (ψ P) ω =
          PowerSeries.map (coeffRingAtPrimeHom f ℓ) h_P := by
  dsimp only
  let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
    (coeffRingAtPrimeHom f ℓ).toAlgebra
  intro ω S ψ
  obtain ⟨B₀, ω₀, -, hcharts⟩ := exists_uniform_prime_denom_kaehler_of_smooth_model f ℓ ω
  exact ⟨B₀, fun P _ ↦ ⟨kaehlerToPowerSeriesDeriv (ψ P) ω₀, hcharts (ψ P)⟩⟩

/-- **Formal Residue-Tube Pullback Identity**: given `(ℓ : K_f)^B₀ • ω = 1 ⊗ₜ ω₀`, a formal
`R`-chart `ψ : A →ₐ[R] R⟦X⟧`, and a tube parameter `V : R⟦X⟧` with `constantCoeff V = 0`, the
pullback along the residue-tube chart `(substAlgHom (ℓ • V)) ∘ ψ` equals
`(map φ h).subst (map φ (ℓ • V)) * d⁄dX (map φ (ℓ • V))` where
`h := kaehlerToPowerSeriesDeriv ψ ω₀ ∈ R⟦X⟧`. -/
theorem tube_pullback_of_smooth_model_kaehler {R K A : Type*} [CommRing R] [Field K]
    [CommRing A] [Algebra R A] [Algebra R K] (ℓ : ℕ)
    {ω : K ⊗[R] Ω[A⁄R]} {B₀ : ℕ} {ω₀ : Ω[A⁄R]} (hω₀ : (ℓ : K) ^ B₀ • ω = 1 ⊗ₜ[R] ω₀)
    (ψ : A →ₐ[R] R⟦X⟧) {V : R⟦X⟧} (hV : PowerSeries.constantCoeff V = 0) :
    have hsub : PowerSeries.HasSubst ((ℓ : R) • V) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV])
    let h := kaehlerToPowerSeriesDeriv ψ ω₀
    (ℓ : K) ^ B₀ • kaehlerBaseChangeToPowerSeriesDeriv ((PowerSeries.substAlgHom hsub).comp ψ) ω =
      (PowerSeries.map (algebraMap R K) h).subst
          (PowerSeries.map (algebraMap R K) ((ℓ : R) • V)) *
        d⁄dX (PowerSeries.map (algebraMap R K) ((ℓ : R) • V)) := by
  have hsub : PowerSeries.HasSubst ((ℓ : R) • V) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV])
  dsimp only
  rw [← LinearMap.map_smul, hω₀, kaehlerBaseChangeToPowerSeriesDeriv_tmul, one_smul,
    kaehlerToPowerSeriesDeriv_comp_subst ψ hsub ω₀, map_mul,
    show PowerSeries.map (algebraMap R K)
        ((kaehlerToPowerSeriesDeriv ψ ω₀).subst ((ℓ : R) • V)) =
      (PowerSeries.map (algebraMap R K) (kaehlerToPowerSeriesDeriv ψ ω₀)).subst
        (PowerSeries.map (algebraMap R K) ((ℓ : R) • V)) from
      PowerSeries.map_subst hsub (kaehlerToPowerSeriesDeriv ψ ω₀),
    powerSeries_map_derivative]

end SmoothModelKaehlerDifferentials

/-! ### 3. Modular Differential Package and Coleman–Edixhoven Wiring -/

section ColemanEdixhovenWiring

/-- **Complete Modular Differential Package for a Weight-Two Newform**: for `f : Newform N 2`,
auxiliary level `M ≥ 5` with `N ∣ M`, and prime `ℓ ∤ M`, bundles the Kodaira–Spencer regular
differential `ω_{f_M}` on `X₁(M)`, its `q`-expansion at `∞`, the smooth affine `R`-model
`Y₁(M)` over `R := CoeffRingAtPrime f ℓ`, and Hecke pullback equivariance for every
`E₁ ∈ primeToLevelEllHeckeAlgebraInt M ℓ` with `E₁(f_M) = N₁ • f_M`. -/
theorem modular_differential_package_of_newform {N M ℓ : ℕ} [NeZero N] [NeZero M]
    [Fact ℓ.Prime] (hM : 5 ≤ M) (hNM : N ∣ M) (hℓM : ¬ ℓ ∣ M)
    (f : HeckeRing.GL2.Newform N 2) :
    let f_M := oldspaceEigenform f hNM
    let ω := cuspFormToRegularDiff hM f_M
    ((ω : Module.Dual ℂ _) ∈
      weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) ∧
    (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
        (cuspFormQuotientJ M f_M) *
      LaurentSeries.derivative ℂ
        (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) (jFuncX1 M)) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) * (qExpansion 1 f_M : LaurentSeries ℂ)) ∧
    IsAffine (yOneCoeffRing f ℓ M).base ∧
    Smooth (yOneCoeffRing f ℓ M).structureMap ∧
    (∀ (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ) (N₁ : ℕ),
      E₁.1 f_M = (N₁ : ℂ) • f_M →
      ∃ E₁_diff : Module.End ℂ
          ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))),
        (∀ μ : ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))),
          (μ : Module.Dual ℂ _) ∈
            weilDifferentialFiltration
              (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M))) →
          (E₁_diff μ : Module.Dual ℂ _) ∈
            weilDifferentialFiltration
              (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) ∧
        E₁_diff ω = (N₁ : ℂ) • ω) :=
  ⟨isRegular_cuspFormToRegularDiff hM (oldspaceEigenform f hNM),
    qExpansion_cuspFormToRegularDiff (oldspaceEigenform f hNM),
    isAffine_yOne_coeffRingAtPrime f ℓ hℓM,
    smooth_yOne_coeffRingAtPrime f ℓ (by omega) hℓM,
    fun E₁ _ heig ↦ heckeAlgebraInt_cuspFormToRegularDiff hM E₁ (oldspaceEigenform f hNM) heig⟩

/-- **Coleman–Edixhoven Weight-Two Closure via Smooth-Model Kähler Differentials and
Castelnuovo `CorrZero`**: eliminates the explicit denominator-bound and `h_Q ∈ R⟦X⟧` residue-tube
hypotheses of `TateDifferentialPullback.coleman_edixhoven_weight_two_of_castelnuovo_corrZero` by
deriving the uniform denominator exponent `B₀` and local power series `h_Q` directly from a
`K_f`-rational Kähler differential `ω_alg ∈ K_f ⊗[R] Ω[A⁄R]` on a smooth `R`-model. -/
theorem coleman_edixhoven_weight_two_of_smooth_kaehler_and_castelnuovo_corrZero
    {N M ℓ : ℕ} [NeZero N] [NeZero M] [Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (hNM : N ∣ M)
    (f : HeckeRing.GL2.Newform N 2)
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    {K_mod : Type v} [Field K_mod] [PerfectField K_mod] [IsAlgClosed K_mod] [Algebra (ZMod ℓ) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)] (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K_mod)
    (ξ : AddMonoid.End (GeomPicZero hF_mod hex_mod))
    (hrel : ξ * relVerschiebungEnd hF_mod hex_mod ^ (4 * Nat.totient M) =
      (ℓ ^ (4 * Nat.totient M / 2) : ℕ) • ξ)
    {Q_q Q_s Q_inf : Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_q.integers ↔ (coeffFrobeniusEquiv ℓ F_mod K_mod)^[4 * Nat.totient M] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F_mod K_mod g ∈ Q_inf.integers)
    {D_q_mod D_s_mod : Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hdeg_qm : Divisor.degree D_q_mod = 0) (hdeg_sm : Divisor.degree D_s_mod = 0)
    (hDq_mod : picZeroMk D_q_mod hdeg_qm =
      (geomEndToColemanCorrZero hF_mod hex_mod eK ξ).toEnd K_mod
        (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])))
    (hDs_mod : picZeroMk D_s_mod hdeg_sm =
      (geomEndToColemanCorrZero hF_mod hex_mod eK ξ).toEnd K_mod
        (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf])))
    (badPts : Finset (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))))
    {L K F₀ : Type*} [Field L] [CharZero L] [Field K] [CharZero K] [IsAlgClosed K]
    [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K (FractionRing (K ⊗[L] F₀)) (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (red : Divisor K (FractionRing (K ⊗[L] F₀)) →+
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)))
    (hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red C)
    (hred_prin : ∀ u : (FractionRing (K ⊗[L] F₀))ˣ,
      ∃ u' : (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))ˣ,
        Divisor.principal (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) u' =
          red (Divisor.principal hFE₀ u))
    (D_q_lift D_s_lift : Divisor K (FractionRing (K ⊗[L] F₀)))
    (hdeg_ql : Divisor.degree D_q_lift = 0) (hdeg_sl : Divisor.degree D_s_lift = 0)
    (hred_Dq : red D_q_lift = D_q_mod) (hred_Ds : red D_s_lift = D_s_mod)
    (emb : (TauCeti.CoefficientField f)⟦X⟧ →+* K) (hemb_inj : Function.Injective emb)
    {A_mod : Type*} [CommRing A_mod] [Algebra (CoeffRingAtPrime f ℓ) A_mod]
    (ω_alg : let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
        (coeffRingAtPrimeHom f ℓ).toAlgebra
      TauCeti.CoefficientField f ⊗[CoeffRingAtPrime f ℓ] Ω[A_mod⁄CoeffRingAtPrime f ℓ])
    {N₁ e : ℕ} (hN₁ : 0 < N₁) (he : 1 ≤ e)
    (hlift_chart : ∀ S : Finset (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))),
      Disjoint S badPts →
      Divisor.dim
        (WeilDivisor.ofFinset S : Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))) = 1 →
      ∃ B_lift : Divisor K (FractionRing (K ⊗[L] F₀)),
        Divisor.degree B_lift = genus K (FractionRing (K ⊗[L] F₀)) ∧
        (∀ Q ∈ B_lift.support, derK (a_unif Q) = 0) ∧
        red B_lift = WeilDivisor.ofFinset S ∧
        ∀ (A : Divisor K (FractionRing (K ⊗[L] F₀))),
          0 ≤ A → red A = WeilDivisor.ofFinset S → ∀ Q ∈ A.support,
            ∃ (ψ_Q : A_mod →ₐ[CoeffRingAtPrime f ℓ] (CoeffRingAtPrime f ℓ)⟦X⟧)
              (V_Q : (CoeffRingAtPrime f ℓ)⟦X⟧) (hV_Q : PowerSeries.constantCoeff V_Q = 0),
              let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
                (coeffRingAtPrimeHom f ℓ).toAlgebra
              have hsub : PowerSeries.HasSubst ((ℓ : CoeffRingAtPrime f ℓ) • V_Q) :=
                PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
              weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
                  (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
                derK (a_unif Q) =
              emb (kaehlerBaseChangeToPowerSeriesDeriv
                ((PowerSeries.substAlgHom hsub).comp ψ_Q) ω_alg))
    (hcusp_q : horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_q_lift =
      emb ((N₁ : TauCeti.CoefficientField f) •
        ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
          algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst (X ^ e) *
          d⁄dX (X ^ e))))
    (hcusp_s : horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_s_lift =
      emb ((N₁ : TauCeti.CoefficientField f) •
        ((PowerSeries.map (coeffRingAtPrimeHom f ℓ) (PowerSeries.mk fun k ↦
          algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
            (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))).subst
              ((X ^ e) ^ (ℓ ^ (4 * Nat.totient M))) *
          d⁄dX ((X ^ e) ^ (ℓ ^ (4 * Nat.totient M)))))) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) := by
  let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
    (coeffRingAtPrimeHom f ℓ).toAlgebra
  obtain ⟨B₀, ω₀, hω₀, -⟩ := exists_uniform_prime_denom_kaehler_of_smooth_model f ℓ ω_alg
  have hemb_scale : ∀ (P : (TauCeti.CoefficientField f)⟦X⟧),
      (ℓ : K) ^ B₀ * emb P = emb ((ℓ : TauCeti.CoefficientField f) ^ B₀ • P) := fun P ↦ by
    have hsmul : (ℓ : TauCeti.CoefficientField f) ^ B₀ • P = (ℓ ^ B₀ : ℕ) • P := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rw [hsmul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  refine coleman_edixhoven_weight_two_of_castelnuovo_corrZero hℓN hNM f hF_mod hex_mod eK ξ hrel
    hQq hQs hQinf hshift hinf hdeg_qm hdeg_sm hDq_mod hDs_mod badPts hF₀ hFE₀ derK x_unif a_unif
    ht_unif ω hω_reg red hred_nonneg hred_prin D_q_lift D_s_lift hdeg_ql hdeg_sl hred_Dq hred_Ds
    emb hemb_inj (B₀ := B₀) hN₁ he ?_ ?_ ?_
  · intro S hSdisj hSdim
    obtain ⟨B_lift, hdeg_Bl, hB_const, hred_B, hchart⟩ := hlift_chart S hSdisj hSdim
    refine ⟨B_lift, hdeg_Bl, hB_const, hred_B, fun A hA hredA Q hQ ↦ ?_⟩
    obtain ⟨ψ_Q, V_Q, hV_Q, hval⟩ := hchart A hA hredA Q hQ
    refine ⟨kaehlerToPowerSeriesDeriv ψ_Q ω₀, V_Q, hV_Q, ?_⟩
    rw [hval, hemb_scale]
    exact congrArg emb (tube_pullback_of_smooth_model_kaehler ℓ hω₀ ψ_Q hV_Q)
  · rw [hcusp_q, hemb_scale, smul_smul]
  · rw [hcusp_s, hemb_scale, smul_smul]

end ColemanEdixhovenWiring

end PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
