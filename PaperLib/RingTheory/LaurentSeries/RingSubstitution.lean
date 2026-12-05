module

public import PaperLib.RingTheory.LaurentSeries.Units
public import TauCeti.RingTheory.LaurentSeries.HasseDeriv
public import TauCeti.RingTheory.LaurentSeries.ResiduePairing

/-!
# Ring-Level Coordinate Substitutions and Nilpotent Taylor Shifts on Formal Laurent Series
Over a commutative ring `R`, `R⸨X⸩` is the localization of `R⟦X⟧` at powers of `X`
(`LaurentSeries.of_powerSeries_localization`). For any `φ : R⟦X⟧` with `PowerSeries.HasSubst φ`
and `IsUnit (φ : R⸨X⸩)`, localization extends `PowerSeries.substAlgHom` uniquely to
`LaurentSeries.ringSubstAlgHom : R⸨X⸩ →ₐ[R] R⸨X⸩`. Formal coordinates `TauCeti.FormalCoordinate R`
induce the injective anti-homomorphism `laurentSubstAlgEquivHom` satisfying the chain rule, `dlog`
covariance, and unconditional residue and `residuePairing` invariance. Using the Chu–Vandermonde
Leibniz rule `LaurentSeries.hasseDeriv_mul`, we construct nilpotent Taylor shifts
`LaurentSeries.taylorShift`, identify them with substitution at `X + c`, and bundle the injective
homomorphism `LaurentSeries.nilradicalTaylorShiftHom`.

## Main declarations
* `LaurentSeries.ringSubstAlgHom`, `LaurentSeries.derivative_ringSubstAlgHom`: localization
  substitution on `R⸨X⸩` and its formal chain rule.
* `TauCeti.FormalCoordinate.laurentSubstAlgEquiv`,
  `TauCeti.FormalCoordinate.laurentSubstAlgEquivHom`,
  `TauCeti.FormalCoordinate.coeff_neg_one_laurentSubstAlgEquiv_mul_derivative`,
  `TauCeti.FormalCoordinate.residuePairing_laurentSubstAlgEquiv`: formal coordinate automorphisms
  and characteristic-free residue invariance.
* `LaurentSeries.taylorShift`, `LaurentSeries.taylorShiftAlgHom`,
  `LaurentSeries.taylorShiftAlgEquiv`, `LaurentSeries.nilradicalTaylorShiftHom`: nilpotent
  Taylor-shift automorphisms.
-/

public section

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

section RingSubst
variable {R : Type*} [CommRing R] {φ : R⟦X⟧}

/-- Under `PowerSeries.substAlgHom hφ`, powers of `X` map to units in `R⸨X⸩` when `(φ : R⸨X⸩)` is
a unit. -/
theorem map_powers_X_isUnit (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩)) :
    ∀ y : Submonoid.powers (PowerSeries.X : R⟦X⟧),
      IsUnit (((IsScalarTower.toAlgHom R R⟦X⟧ R⸨X⸩).comp (PowerSeries.substAlgHom hφ)) y) := by
  rintro ⟨_, k, rfl⟩
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', coe_algebraMap, map_pow,
    PowerSeries.substAlgHom_X]
  exact hφu.pow k

/-- Localization substitution `f ↦ f(φ)` extending power-series substitution along
`R⟦X⟧ → R⸨X⸩ = R⟦X⟧[X⁻¹]` for `φ : R⟦X⟧` with `HasSubst φ` and `IsUnit (φ : R⸨X⸩)`. -/
noncomputable def ringSubstAlgHom (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩)) :
    R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (PowerSeries.X : R⟦X⟧))
    (f := (IsScalarTower.toAlgHom R R⟦X⟧ R⸨X⸩).comp (PowerSeries.substAlgHom hφ))
    (map_powers_X_isUnit hφ hφu)

/-- Definitional unfolding of `ringSubstAlgHom` as the localization lift of
`PowerSeries.substAlgHom`. -/
theorem ringSubstAlgHom_def (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩)) :
    ringSubstAlgHom hφ hφu =
      IsLocalization.liftAlgHom (M := Submonoid.powers (PowerSeries.X : R⟦X⟧))
        (f := (IsScalarTower.toAlgHom R R⟦X⟧ R⸨X⸩).comp (PowerSeries.substAlgHom hφ))
        (map_powers_X_isUnit hφ hφu) := by rfl

/-- On embedded formal power series, `ringSubstAlgHom` evaluates as `PowerSeries.subst`. -/
@[simp, grind =]
theorem ringSubstAlgHom_coe (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩)) (g : R⟦X⟧) :
    ringSubstAlgHom hφ hφu (g : R⸨X⸩) = ((g.subst φ : R⟦X⟧) : R⸨X⸩) := by
  rw [ringSubstAlgHom_def, IsLocalization.coe_liftAlgHom, ← coe_algebraMap,
    IsLocalization.lift_eq]
  simp [PowerSeries.coe_substAlgHom]

/-- Uniqueness of localization lifts: any `R`-algebra endomorphism of `R⸨X⸩` agreeing with
`PowerSeries.subst φ` on `R⟦X⟧` equals `ringSubstAlgHom hφ hφu`. -/
theorem eq_ringSubstAlgHom_of_coe_eq (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩))
    {ψ : R⸨X⸩ →ₐ[R] R⸨X⸩}
    (hcoe : ∀ g : R⟦X⟧, ψ (g : R⸨X⸩) = ((g.subst φ : R⟦X⟧) : R⸨X⸩)) :
    ψ = ringSubstAlgHom hφ hφu := by
  refine AlgHom.toRingHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧)) ?_)
  ext g
  simp only [RingHom.comp_apply, RingHom.coe_coe, coe_algebraMap, hcoe, ringSubstAlgHom_coe]

/-- `ringSubstAlgHom` maps `X = single 1 1` to `(φ : R⸨X⸩)`. -/
theorem ringSubstAlgHom_single_one (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩)) :
    ringSubstAlgHom hφ hφu (single 1 1) = (φ : R⸨X⸩) := by
  rw [← PowerSeries.coe_X, ringSubstAlgHom_coe, PowerSeries.subst_X hφ]

/-- `ringSubstAlgHom` maps `singleUnit R n` to `hφu.unit ^ n`. -/
@[simp, grind =] theorem units_map_ringSubstAlgHom_singleUnit (hφ : PowerSeries.HasSubst φ)
    (hφu : IsUnit (φ : R⸨X⸩)) (n : ℤ) :
    Units.map (ringSubstAlgHom hφ hφu : R⸨X⸩ →* R⸨X⸩) (singleUnit R n) = hφu.unit ^ n := by
  have h1 : Units.map (ringSubstAlgHom hφ hφu : R⸨X⸩ →* R⸨X⸩) (singleUnit R 1) =
      hφu.unit := by ext1; simp [ringSubstAlgHom_single_one]
  rw [show singleUnit R n = singleUnit R 1 ^ n by simp, map_zpow, h1]

/-- `ringSubstAlgHom` sends every monomial `single n a` (`n ∈ ℤ`, `a ∈ R`) to
`C a * ↑(hφu.unit ^ n)`. -/
@[simp, grind =]
theorem ringSubstAlgHom_single (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩))
    (n : ℤ) (a : R) :
    ringSubstAlgHom hφ hφu (single n a) = HahnSeries.C a * ((hφu.unit ^ n : R⸨X⸩ˣ) : R⸨X⸩) := by
  have hsplit : (single n a : R⸨X⸩) = algebraMap R R⸨X⸩ a * (singleUnit R n : R⸨X⸩) := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      val_singleUnit, HahnSeries.C_apply, single_mul_single, zero_add, mul_one]
  rw [hsplit, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C]
  exact congrArg (HahnSeries.C a * ·)
    (congrArg Units.val (units_map_ringSubstAlgHom_singleUnit hφ hφu n))

/-- On a monomial-shifted power series `X^n * g`, `ringSubstAlgHom` evaluates as `φ^n * g(φ)`. -/
theorem ringSubstAlgHom_single_mul_coe (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩))
    (n : ℤ) (g : R⟦X⟧) :
    ringSubstAlgHom hφ hφu (single n 1 * (g : R⸨X⸩)) =
      ((hφu.unit ^ n : R⸨X⸩ˣ) : R⸨X⸩) * ((g.subst φ : R⟦X⟧) : R⸨X⸩) := by
  rw [map_mul, ringSubstAlgHom_single, HahnSeries.C_one, one_mul, ringSubstAlgHom_coe]

/-- Substituting `X` via `ringSubstAlgHom` is the identity `R`-algebra endomorphism of `R⸨X⸩`. -/
@[simp, grind =] theorem ringSubstAlgHom_X :
    ringSubstAlgHom (R := R) PowerSeries.HasSubst.X'
      (by rw [PowerSeries.coe_X, ← val_singleUnit]; exact (singleUnit R 1).isUnit) =
      AlgHom.id R R⸨X⸩ :=
  (eq_ringSubstAlgHom_of_coe_eq _ _ fun g ↦ by simp).symm

/-- `ringSubstAlgHom` for any series propositionally equal to `X` is the identity. -/
theorem ringSubstAlgHom_eq_id_of_eq_X (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩))
    (hX : φ = PowerSeries.X) :
    ringSubstAlgHom hφ hφu = AlgHom.id R R⸨X⸩ :=
  (eq_ringSubstAlgHom_of_coe_eq hφ hφu fun g ↦ by subst hX; simp).symm

/-- Composition law for `ringSubstAlgHom`: substituting `φ` and then `ψ` equals substituting
`φ(ψ)`. -/
theorem ringSubstAlgHom_comp {ψ : R⟦X⟧} (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩))
    (hψ : PowerSeries.HasSubst ψ) (hψu : IsUnit (ψ : R⸨X⸩)) :
    (ringSubstAlgHom hψ hψu).comp (ringSubstAlgHom hφ hφu) =
      ringSubstAlgHom (φ := φ.subst ψ)
        (by simpa [PowerSeries.coe_substAlgHom] using hφ.comp hψ)
        (by have hu := hφu.map (ringSubstAlgHom hψ hψu); rwa [ringSubstAlgHom_coe] at hu) :=
  eq_ringSubstAlgHom_of_coe_eq _ _ fun g ↦ by
    rw [AlgHom.comp_apply, ringSubstAlgHom_coe, ringSubstAlgHom_coe,
      PowerSeries.subst_comp_subst_apply hφ hψ]

/-- Pointwise form of `ringSubstAlgHom_comp`. -/
theorem ringSubstAlgHom_comp_apply {ψ : R⟦X⟧} (hφ : PowerSeries.HasSubst φ)
    (hφu : IsUnit (φ : R⸨X⸩)) (hψ : PowerSeries.HasSubst ψ) (hψu : IsUnit (ψ : R⸨X⸩)) (f : R⸨X⸩) :
    ringSubstAlgHom hψ hψu (ringSubstAlgHom hφ hφu f) =
      ringSubstAlgHom (φ := φ.subst ψ)
        (by simpa [PowerSeries.coe_substAlgHom] using hφ.comp hψ)
        (by have hu := hφu.map (ringSubstAlgHom hψ hψu); rwa [ringSubstAlgHom_coe] at hu) f :=
  congr($(ringSubstAlgHom_comp hφ hφu hψ hψu) f)

/-- Base-change naturality of `ringSubstAlgHom` along any ring homomorphism `ρ : R →+* S`. -/
theorem mapRingHom_ringSubstAlgHom {S : Type*} [CommRing S] (ρ : R →+* S)
    (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩))
    {ψ : S⟦X⟧} (hψ : PowerSeries.HasSubst ψ) (hψu : IsUnit (ψ : S⸨X⸩))
    (hmap : PowerSeries.map ρ φ = ψ) (f : R⸨X⸩) :
    HahnSeries.mapRingHom ρ (ringSubstAlgHom hφ hφu f) =
      ringSubstAlgHom hψ hψu (HahnSeries.mapRingHom ρ f) := by
  subst hmap
  have hhom :
      (HahnSeries.mapRingHom ρ).comp (ringSubstAlgHom hφ hφu).toRingHom =
        (ringSubstAlgHom hψ hψu).toRingHom.comp (HahnSeries.mapRingHom ρ) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧)) (RingHom.ext ?_)
    intro g
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_algebraMap,
      ringSubstAlgHom_coe, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]
    exact congrArg (HahnSeries.ofPowerSeries ℤ S) (PowerSeries.map_subst (h := ρ) hφ g)
  exact congr($hhom f)

/-- **Formal chain rule for `ringSubstAlgHom` over arbitrary commutative rings**:
`D(σ_φ(f)) = σ_φ(Df) * Dφ`. -/
theorem derivative_ringSubstAlgHom (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩))
    (f : R⸨X⸩) :
    derivative R (ringSubstAlgHom hφ hφu f) =
      ringSubstAlgHom hφ hφu (derivative R f) * derivative R (φ : R⸨X⸩) := by
  have hpow (m : ℤ) :
      derivative R ((hφu.unit ^ m : R⸨X⸩ˣ) : R⸨X⸩) =
        m • (((hφu.unit ^ (m - 1) : R⸨X⸩ˣ) : R⸨X⸩) * derivative R (φ : R⸨X⸩)) := by
    cases m with
    | ofNat k =>
      rcases k with _ | k
      · rw [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, Units.val_one, zero_smul,
          ← TauCeti.laurentSeriesDerivation_apply, Derivation.map_one_eq_zero]
      · have hder := (TauCeti.laurentSeriesDerivation R).leibniz_pow (φ : R⸨X⸩) (k + 1)
        simp only [TauCeti.laurentSeriesDerivation_apply, smul_eq_mul, nsmul_eq_mul] at hder
        have hk : ((hφu.unit ^ ((k + 1 : ℕ) : ℤ) : R⸨X⸩ˣ) : R⸨X⸩) = (φ : R⸨X⸩) ^ (k + 1) := by
          rw [zpow_natCast, Units.val_pow_eq_pow_val, hφu.unit_spec]
        have hk1 : ((hφu.unit ^ (((k + 1 : ℕ) : ℤ) - 1) : R⸨X⸩ˣ) : R⸨X⸩) = (φ : R⸨X⸩) ^ k := by
          rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, zpow_natCast,
            Units.val_pow_eq_pow_val, hφu.unit_spec]
        rw [Int.ofNat_eq_natCast, hk, hder, Nat.add_sub_cancel, hk1, zsmul_eq_mul]
        push_cast; ring
    | negSucc k =>
      have hprod1 : (↑hφu.unit⁻¹ : R⸨X⸩) * (φ : R⸨X⸩) = 1 :=
        (congrArg _ hφu.unit_spec.symm).trans (Units.inv_mul hφu.unit)
      have hd : derivative R (↑hφu.unit⁻¹ : R⸨X⸩) * (φ : R⸨X⸩) +
          (↑hφu.unit⁻¹ : R⸨X⸩) * derivative R (φ : R⸨X⸩) = 0 := by
        rw [← derivative_mul, hprod1, ← TauCeti.laurentSeriesDerivation_apply,
          Derivation.map_one_eq_zero]
      have hinv_der : derivative R (↑hφu.unit⁻¹ : R⸨X⸩) =
          -(↑hφu.unit⁻¹ : R⸨X⸩) ^ 2 * derivative R (φ : R⸨X⸩) := by
        calc derivative R (↑hφu.unit⁻¹ : R⸨X⸩)
            = (derivative R (↑hφu.unit⁻¹ : R⸨X⸩) * (φ : R⸨X⸩)) * (↑hφu.unit⁻¹ : R⸨X⸩) := by
              rw [mul_assoc, mul_comm (φ : R⸨X⸩), hprod1, mul_one]
          _ = -(↑hφu.unit⁻¹ : R⸨X⸩) ^ 2 * derivative R (φ : R⸨X⸩) := by
              linear_combination hd * (↑hφu.unit⁻¹ : R⸨X⸩)
      have hder := (TauCeti.laurentSeriesDerivation R).leibniz_pow (↑hφu.unit⁻¹ : R⸨X⸩) (k + 1)
      simp only [TauCeti.laurentSeriesDerivation_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.add_sub_cancel] at hder
      have hk : ((hφu.unit ^ Int.negSucc k : R⸨X⸩ˣ) : R⸨X⸩) = (↑hφu.unit⁻¹ : R⸨X⸩) ^ (k + 1) := by
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      have hk1 : ((hφu.unit ^ (Int.negSucc k - 1) : R⸨X⸩ˣ) : R⸨X⸩) =
          (↑hφu.unit⁻¹ : R⸨X⸩) ^ (k + 2) := by
        rw [show Int.negSucc k - 1 = -((k + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          ← inv_pow, Units.val_pow_eq_pow_val]
      rw [hk, hder, hinv_der, hk1, zsmul_eq_mul, Int.negSucc_eq]
      push_cast; ring
  have hseries (g : R⟦X⟧) :
      derivative R ((g.subst φ : R⟦X⟧) : R⸨X⸩) =
        (((d⁄dX g).subst φ : R⟦X⟧) : R⸨X⸩) * derivative R (φ : R⸨X⸩) := by
    rw [← PowerSeries.coe_derivative, PowerSeries.derivative_subst hφ, PowerSeries.coe_mul,
      PowerSeries.coe_derivative]
  conv_lhs => rw [← single_order_mul_powerSeriesPart f]
  conv_rhs => rw [← single_order_mul_powerSeriesPart f]
  rw [ringSubstAlgHom_single_mul_coe, derivative_mul, hpow, hseries, derivative_single_mul_coe]
  simp only [map_add, map_mul, ringSubstAlgHom_single, ringSubstAlgHom_coe, HahnSeries.C_one,
    one_mul, mul_one, zsmul_eq_mul]
  have hC : HahnSeries.C (f.order : R) = (f.order : R⸨X⸩) := by
    rw [HahnSeries.C_apply, single_zero_intCast]
  rw [hC]; ring

/-- Logarithmic-derivative covariance under `ringSubstAlgHom`:
`dlog (σ_φ(u)) = σ_φ(dlog u) * Dφ`. -/
theorem dlog_map_ringSubstAlgHom (hφ : PowerSeries.HasSubst φ) (hφu : IsUnit (φ : R⸨X⸩))
    (u : R⸨X⸩ˣ) :
    dlog (Units.map (ringSubstAlgHom hφ hφu).toRingHom.toMonoidHom u) =
      ringSubstAlgHom hφ hφu (dlog u) * derivative R (φ : R⸨X⸩) := by
  have hinv : ((Units.map (ringSubstAlgHom hφ hφu).toRingHom.toMonoidHom u)⁻¹ : R⸨X⸩ˣ) =
      Units.map (ringSubstAlgHom hφ hφu).toRingHom.toMonoidHom u⁻¹ := (map_inv _ u).symm
  rw [dlog_def, hinv]
  change derivative R (ringSubstAlgHom hφ hφu (u : R⸨X⸩)) *
      ringSubstAlgHom hφ hφu (↑u⁻¹ : R⸨X⸩) = _
  rw [derivative_ringSubstAlgHom, dlog_def, map_mul]; ring

/-- Over a field `K`, `ringSubstAlgHom` agrees identically with
`TauCeti.LaurentSeries.substAlgHom`. -/
theorem ringSubstAlgHom_eq_substAlgHom {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) :
    ringSubstAlgHom (.of_constantCoeff_zero' hφ)
        (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hφ₀)) =
      TauCeti.LaurentSeries.substAlgHom hφ hφ₀ :=
  (eq_ringSubstAlgHom_of_coe_eq _ _ fun g ↦ TauCeti.LaurentSeries.substAlgHom_coe hφ hφ₀ g).symm
end RingSubst

end LaurentSeries

namespace TauCeti.FormalCoordinate

section CommRing
variable {R : Type*} [CommRing R]

/-- For every formal coordinate `φ : TauCeti.FormalCoordinate R`, its Laurent image
`(φ.toPowerSeries : R⸨X⸩)` is a unit in `R⸨X⸩`. -/
theorem isUnit_coe_toPowerSeries (φ : TauCeti.FormalCoordinate R) :
    IsUnit (φ.toPowerSeries : R⸨X⸩) := by
  refine _root_.LaurentSeries.isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent (n := 1)
    (by simpa using (_root_.LaurentSeries.coeff_coe_powerSeries φ.toPowerSeries 1).symm ▸
      φ.isUnit_coeff_one) fun m hm ↦ ?_
  by_cases hm0 : m < 0
  · simp [PowerSeries.coeff_coe, hm0, IsNilpotent.zero]
  · obtain rfl : m = 0 := by omega
    have h0 : (φ.toPowerSeries : R⸨X⸩).coeff 0 = 0 :=
      (by simpa using _root_.LaurentSeries.coeff_coe_powerSeries φ.toPowerSeries 0 :
        (φ.toPowerSeries : R⸨X⸩).coeff 0 = _).trans φ.constantCoeff_toPowerSeries
    exact h0 ▸ IsNilpotent.zero

/-- Ring-level formal coordinate substitution automorphism `σ_φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩` over an
arbitrary commutative ring `R`, with inverse `σ_{φ⁻¹}`. -/
noncomputable def laurentSubstAlgEquiv (φ : TauCeti.FormalCoordinate R) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ :=
  AlgEquiv.ofAlgHom
    (_root_.LaurentSeries.ringSubstAlgHom φ.hasSubst φ.isUnit_coe_toPowerSeries)
    (_root_.LaurentSeries.ringSubstAlgHom φ⁻¹.hasSubst φ⁻¹.isUnit_coe_toPowerSeries)
    (by rw [_root_.LaurentSeries.ringSubstAlgHom_comp]
        exact _root_.LaurentSeries.ringSubstAlgHom_eq_id_of_eq_X _ _ φ.toPowerSeries_inv_mul)
    (by rw [_root_.LaurentSeries.ringSubstAlgHom_comp]
        exact _root_.LaurentSeries.ringSubstAlgHom_eq_id_of_eq_X _ _ φ.toPowerSeries_mul_inv)

/-- Definitional unfolding of `φ.laurentSubstAlgEquiv` via `ringSubstAlgHom`. -/
theorem laurentSubstAlgEquiv_def (φ : TauCeti.FormalCoordinate R) (f : R⸨X⸩) :
    φ.laurentSubstAlgEquiv f =
      _root_.LaurentSeries.ringSubstAlgHom φ.hasSubst φ.isUnit_coe_toPowerSeries f := by rfl

/-- Coercing `φ.laurentSubstAlgEquiv` to an `R`-algebra endomorphism recovers `ringSubstAlgHom`. -/
@[simp, grind =] theorem coe_laurentSubstAlgEquiv (φ : TauCeti.FormalCoordinate R) :
    (φ.laurentSubstAlgEquiv : R⸨X⸩ →ₐ[R] R⸨X⸩) =
      _root_.LaurentSeries.ringSubstAlgHom φ.hasSubst φ.isUnit_coe_toPowerSeries := by rfl

/-- On coerced power series, `φ.laurentSubstAlgEquiv` agrees with `φ.substAlgEquiv`. -/
@[simp, grind =] theorem laurentSubstAlgEquiv_coe (φ : TauCeti.FormalCoordinate R) (g : R⟦X⟧) :
    φ.laurentSubstAlgEquiv (g : R⸨X⸩) = ((φ.substAlgEquiv g : R⟦X⟧) : R⸨X⸩) := by
  rw [laurentSubstAlgEquiv_def, _root_.LaurentSeries.ringSubstAlgHom_coe, substAlgEquiv_apply]

/-- `laurentSubstAlgEquiv` sends `X = single 1 1` to `(φ.toPowerSeries : R⸨X⸩)`. -/
theorem laurentSubstAlgEquiv_single_one (φ : TauCeti.FormalCoordinate R) :
    φ.laurentSubstAlgEquiv (single 1 1) = (φ.toPowerSeries : R⸨X⸩) :=
  _root_.LaurentSeries.ringSubstAlgHom_single_one φ.hasSubst φ.isUnit_coe_toPowerSeries

/-- Action of `φ.laurentSubstAlgEquiv` on a monomial `a X^n`. -/
@[simp, grind =]
theorem laurentSubstAlgEquiv_single (φ : TauCeti.FormalCoordinate R) (n : ℤ) (a : R) :
    φ.laurentSubstAlgEquiv (single n a) =
      HahnSeries.C a * ((φ.isUnit_coe_toPowerSeries.unit ^ n : R⸨X⸩ˣ) : R⸨X⸩) :=
  _root_.LaurentSeries.ringSubstAlgHom_single φ.hasSubst φ.isUnit_coe_toPowerSeries n a

/-- The inverse automorphism of `φ.laurentSubstAlgEquiv` is `φ⁻¹.laurentSubstAlgEquiv`. -/
@[simp, grind =] theorem laurentSubstAlgEquiv_symm (φ : TauCeti.FormalCoordinate R) :
    φ.laurentSubstAlgEquiv.symm = φ⁻¹.laurentSubstAlgEquiv := by ext; rfl

/-- Coordinate composition reverses order under Laurent substitution: `σ_{φ * ψ} = σ_ψ * σ_φ`. -/
@[simp, grind =] theorem laurentSubstAlgEquiv_mul (φ ψ : TauCeti.FormalCoordinate R) :
    (φ * ψ).laurentSubstAlgEquiv = ψ.laurentSubstAlgEquiv * φ.laurentSubstAlgEquiv := by
  ext f
  rw [AlgEquiv.mul_apply, laurentSubstAlgEquiv_def, laurentSubstAlgEquiv_def,
    laurentSubstAlgEquiv_def, _root_.LaurentSeries.ringSubstAlgHom_comp_apply]

/-- The identity formal coordinate `1` acts as the identity automorphism on `R⸨X⸩`. -/
@[simp, grind =]
theorem laurentSubstAlgEquiv_one : (1 : TauCeti.FormalCoordinate R).laurentSubstAlgEquiv = 1 := by
  ext f
  rw [laurentSubstAlgEquiv_def,
    _root_.LaurentSeries.ringSubstAlgHom_eq_id_of_eq_X _ _ toPowerSeries_one,
    AlgHom.id_apply, AlgEquiv.one_apply]

/-- Group-inverse law `(σ_φ)⁻¹ = σ_{φ⁻¹}` in `R⸨X⸩ ≃ₐ[R] R⸨X⸩`. -/
@[grind =] theorem laurentSubstAlgEquiv_inv (φ : TauCeti.FormalCoordinate R) :
    φ⁻¹.laurentSubstAlgEquiv = (φ.laurentSubstAlgEquiv)⁻¹ :=
  (laurentSubstAlgEquiv_symm φ).symm

/-- **Unconditional injectivity of the formal coordinate action** over any commutative ring `R`. -/
theorem laurentSubstAlgEquiv_injective :
    Function.Injective (laurentSubstAlgEquiv (R := R)) := fun φ ψ h ↦
  TauCeti.FormalCoordinate.ext <| HahnSeries.ofPowerSeries_injective (Γ := ℤ) <|
    (laurentSubstAlgEquiv_single_one φ).symm.trans
      ((congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ ↦ e (single 1 1)) h).trans
        (laurentSubstAlgEquiv_single_one ψ))

variable (R) in
/-- Bundled group homomorphism `FormalCoordinate R →* (R⸨X⸩ ≃ₐ[R] R⸨X⸩)ᵐᵒᵖ` sending `φ` to
`MulOpposite.op φ.laurentSubstAlgEquiv`. -/
noncomputable def laurentSubstAlgEquivHom :
    TauCeti.FormalCoordinate R →* (R⸨X⸩ ≃ₐ[R] R⸨X⸩)ᵐᵒᵖ where
  toFun φ := MulOpposite.op φ.laurentSubstAlgEquiv
  map_one' := by simp
  map_mul' φ ψ := by simp

/-- Evaluating `laurentSubstAlgEquivHom R` at `φ` gives `MulOpposite.op φ.laurentSubstAlgEquiv`. -/
@[simp, grind =] theorem laurentSubstAlgEquivHom_apply (φ : TauCeti.FormalCoordinate R) :
    laurentSubstAlgEquivHom R φ = MulOpposite.op φ.laurentSubstAlgEquiv := by rfl

variable (R) in
/-- `laurentSubstAlgEquivHom R` is unconditionally injective over every commutative ring `R`. -/
theorem laurentSubstAlgEquivHom_injective :
    Function.Injective (laurentSubstAlgEquivHom R) :=
  MulOpposite.op_injective.comp laurentSubstAlgEquiv_injective

/-- Base-change naturality of `laurentSubstAlgEquiv` along any ring homomorphism `ρ : R →+* S`. -/
theorem mapRingHom_laurentSubstAlgEquiv {S : Type*} [CommRing S] (ρ : R →+* S)
    (φ : TauCeti.FormalCoordinate R) (f : R⸨X⸩) :
    HahnSeries.mapRingHom ρ (φ.laurentSubstAlgEquiv f) =
      (TauCeti.FormalCoordinate.map ρ φ).laurentSubstAlgEquiv (HahnSeries.mapRingHom ρ f) :=
  _root_.LaurentSeries.mapRingHom_ringSubstAlgHom ρ φ.hasSubst φ.isUnit_coe_toPowerSeries
    (TauCeti.FormalCoordinate.map ρ φ).hasSubst
    (TauCeti.FormalCoordinate.map ρ φ).isUnit_coe_toPowerSeries (toPowerSeries_map ρ φ).symm f

/-- Over a field `K`, `laurentSubstAlgEquiv` coincides with
`TauCeti.LaurentSeries.substAlgEquiv`. -/
theorem laurentSubstAlgEquiv_eq_substAlgEquiv {K : Type*} [Field K]
    (φ : TauCeti.FormalCoordinate K) :
    φ.laurentSubstAlgEquiv = TauCeti.LaurentSeries.substAlgEquiv φ := by
  ext f
  rw [laurentSubstAlgEquiv_def, TauCeti.LaurentSeries.coe_substAlgEquiv,
    ← _root_.LaurentSeries.ringSubstAlgHom_eq_substAlgHom]

/-- **Formal chain rule for `laurentSubstAlgEquiv`** over arbitrary commutative rings. -/
theorem derivative_laurentSubstAlgEquiv (φ : TauCeti.FormalCoordinate R) (f : R⸨X⸩) :
    _root_.LaurentSeries.derivative R (φ.laurentSubstAlgEquiv f) =
      φ.laurentSubstAlgEquiv (_root_.LaurentSeries.derivative R f) *
        _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) :=
  _root_.LaurentSeries.derivative_ringSubstAlgHom φ.hasSubst φ.isUnit_coe_toPowerSeries f

/-- Logarithmic-derivative covariance for `laurentSubstAlgEquiv`. -/
theorem dlog_map_laurentSubstAlgEquiv (φ : TauCeti.FormalCoordinate R) (u : R⸨X⸩ˣ) :
    _root_.LaurentSeries.dlog (Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom u) =
      φ.laurentSubstAlgEquiv (_root_.LaurentSeries.dlog u) *
        _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) :=
  _root_.LaurentSeries.dlog_map_ringSubstAlgHom φ.hasSubst φ.isUnit_coe_toPowerSeries u

/-- Birkhoff factorization of a formal coordinate's Laurent unit: every
`φ : TauCeti.FormalCoordinate R` satisfies
`φ.isUnit_coe_toPowerSeries.unit = singleUnit R 1 * constUnit φ.linearCoeff * uPos` for a
positive principal unit `uPos : LaurentSeries.posPrincipalUnits R`. -/
theorem exists_posPrincipalUnit_isUnit_coe_toPowerSeries (φ : TauCeti.FormalCoordinate R) :
    ∃ uPos : _root_.LaurentSeries.posPrincipalUnits R,
      φ.isUnit_coe_toPowerSeries.unit =
        _root_.LaurentSeries.singleUnit R 1 * _root_.LaurentSeries.constUnit φ.linearCoeff *
          (uPos : R⸨X⸩ˣ) := by
  obtain ⟨u0, hu0⟩ := PowerSeries.X_dvd_iff.mpr φ.constantCoeff_toPowerSeries
  have hc0 : PowerSeries.constantCoeff u0 = (φ.linearCoeff : R) := by
    rw [val_linearCoeff, hu0, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  let v : R⟦X⟧ := PowerSeries.C (↑φ.linearCoeff⁻¹ : R) * u0
  have hv0 : PowerSeries.constantCoeff v = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hc0, Units.inv_mul]
  refine ⟨_root_.LaurentSeries.mkPosPrincipalUnit v hv0, ?_⟩
  ext1
  rw [IsUnit.unit_spec, Units.val_mul, Units.val_mul, _root_.LaurentSeries.val_singleUnit,
    _root_.LaurentSeries.val_constUnit, _root_.LaurentSeries.val_mkPosPrincipalUnit, hu0,
    PowerSeries.coe_mul, PowerSeries.coe_X]
  simp only [v, PowerSeries.coe_mul, PowerSeries.coe_C, HahnSeries.C_apply]
  calc single 1 (1 : R) * (u0 : R⸨X⸩)
      = single 1 1 * ((single 0 (φ.linearCoeff : R) * single 0 (↑φ.linearCoeff⁻¹ : R)) *
          (u0 : R⸨X⸩)) := by
        rw [single_mul_single, zero_add, Units.mul_inv, single_zero_one, one_mul]
    _ = single 1 1 * single 0 (φ.linearCoeff : R) *
          (single 0 (↑φ.linearCoeff⁻¹ : R) * (u0 : R⸨X⸩)) := by ring

private theorem coeff_neg_one_coord_inv_mul_derivative (φ : TauCeti.FormalCoordinate R) :
    (((φ.isUnit_coe_toPowerSeries.unit ^ (-1 : ℤ) : R⸨X⸩ˣ) : R⸨X⸩) *
      _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) = 1 := by
  obtain ⟨uPos, hunit_eq⟩ := φ.exists_posPrincipalUnit_isUnit_coe_toPowerSeries
  have hdlog :
      ((φ.isUnit_coe_toPowerSeries.unit ^ (-1 : ℤ) : R⸨X⸩ˣ) : R⸨X⸩) *
        _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) =
      _root_.LaurentSeries.dlog φ.isUnit_coe_toPowerSeries.unit := by
    rw [_root_.LaurentSeries.dlog_def, zpow_neg_one, IsUnit.unit_spec, mul_comm]
  rw [hdlog, hunit_eq, _root_.LaurentSeries.dlog_mul, _root_.LaurentSeries.dlog_mul,
    _root_.LaurentSeries.dlog_singleUnit, _root_.LaurentSeries.dlog_constUnit, add_zero,
    coeff_add, coeff_single_same, Int.cast_one,
    _root_.LaurentSeries.coeff_neg_one_dlog_coe_posPrincipalUnits, add_zero]

private theorem coeff_neg_one_coord_zpow_neg_ge_two_mul_derivative
    (φ : TauCeti.FormalCoordinate R) (m : ℕ) :
    (((φ.isUnit_coe_toPowerSeries.unit ^ (-((m + 2 : ℕ) : ℤ)) : R⸨X⸩ˣ) : R⸨X⸩) *
      _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) = 0 := by
  obtain ⟨uPos, hunit_eq⟩ := φ.exists_posPrincipalUnit_isUnit_coe_toPowerSeries
  obtain ⟨v, hv0, hv⟩ := _root_.LaurentSeries.mem_posPrincipalUnits_iff_exists_powerSeries.mp uPos.2
  have hu_unit : IsUnit (PowerSeries.C (φ.linearCoeff : R) * v) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr <| by
      rw [map_mul, PowerSeries.constantCoeff_C, hv0, mul_one]; exact φ.linearCoeff.isUnit
  let u : R⟦X⟧ˣ := hu_unit.unit
  let uL : R⸨X⸩ˣ := Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) u
  have hunit_eq' : φ.isUnit_coe_toPowerSeries.unit = _root_.LaurentSeries.singleUnit R 1 * uL := by
    rw [hunit_eq, mul_assoc]; congr 1; ext1
    change _ = ((u : R⟦X⟧) : R⸨X⸩)
    rw [hu_unit.unit_spec, PowerSeries.coe_mul, PowerSeries.coe_C, HahnSeries.C_apply,
      Units.val_mul, _root_.LaurentSeries.val_constUnit, hv]
  have hu0 : φ.toPowerSeries = PowerSeries.X * (u : R⟦X⟧) :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
      have hval := congrArg Units.val hunit_eq'
      rw [IsUnit.unit_spec, Units.val_mul, _root_.LaurentSeries.val_singleUnit] at hval
      simpa [uL, PowerSeries.coe_mul, PowerSeries.coe_X] using hval
  have hzpow :
      ((φ.isUnit_coe_toPowerSeries.unit ^ (-((m + 2 : ℕ) : ℤ)) : R⸨X⸩ˣ) : R⸨X⸩) =
        single (-((m + 2 : ℕ) : ℤ)) (1 : R) *
          ((((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) ^ (m + 2) : R⟦X⟧) : R⸨X⸩) := by
    have h1 : φ.isUnit_coe_toPowerSeries.unit ^ (-((m + 2 : ℕ) : ℤ)) =
        _root_.LaurentSeries.singleUnit R 1 ^ (-((m + 2 : ℕ) : ℤ)) *
          uL ^ (-((m + 2 : ℕ) : ℤ)) := by rw [hunit_eq', (Commute.all _ _).mul_zpow]
    have h2 : (uL ^ (-((m + 2 : ℕ) : ℤ)) : R⸨X⸩ˣ) =
        Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) (u⁻¹ ^ (m + 2)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, map_pow, map_inv]
    rw [h1, Units.val_mul, _root_.LaurentSeries.singleUnit_zpow, mul_one,
      _root_.LaurentSeries.val_singleUnit, h2]; rfl
  let w : R⟦X⟧ := (u⁻¹ : R⟦X⟧ˣ)
  have hvu : w * (u : R⟦X⟧) = 1 := Units.inv_mul u
  have hId : w ^ (m + 2) * (PowerSeries.X * d⁄dX (PowerSeries.X * (u : R⟦X⟧))) =
      PowerSeries.X * (w ^ (m + 1) + PowerSeries.X * (w ^ (m + 2) * d⁄dX (u : R⟦X⟧))) := by
    calc w ^ (m + 2) * (PowerSeries.X * d⁄dX (PowerSeries.X * (u : R⟦X⟧)))
        = w ^ (m + 1) * (w * (u : R⟦X⟧)) * (PowerSeries.X * d⁄dX (PowerSeries.X : R⟦X⟧)) +
          PowerSeries.X * (PowerSeries.X * (w ^ (m + 2) * d⁄dX (u : R⟦X⟧))) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pow_succ]; ring
      _ = PowerSeries.X * (w ^ (m + 1) + PowerSeries.X * (w ^ (m + 2) * d⁄dX (u : R⟦X⟧))) := by
          rw [hvu, mul_one, PowerSeries.derivative_X, mul_one]; ring
  have hshift :
      (((φ.isUnit_coe_toPowerSeries.unit ^ (-((m + 2 : ℕ) : ℤ)) : R⸨X⸩ˣ) : R⸨X⸩) *
        _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) =
      (((PowerSeries.X : R⟦X⟧) : R⸨X⸩) *
        (((φ.isUnit_coe_toPowerSeries.unit ^ (-((m + 2 : ℕ) : ℤ)) : R⸨X⸩ˣ) : R⸨X⸩) *
          _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩))).coeff 0 := by
    rw [PowerSeries.coe_X, coeff_single_mul, zero_sub, one_mul]
  rw [hshift, hzpow, hu0, ← PowerSeries.coe_derivative]
  have hprod :
      ((PowerSeries.X : R⟦X⟧) : R⸨X⸩) *
        (single (-((m + 2 : ℕ) : ℤ)) (1 : R) * ((w ^ (m + 2) : R⟦X⟧) : R⸨X⸩) *
          ((d⁄dX (PowerSeries.X * (u : R⟦X⟧)) : R⟦X⟧) : R⸨X⸩)) =
      single (-((m + 2 : ℕ) : ℤ)) (1 : R) *
        (((w ^ (m + 2) * (PowerSeries.X * d⁄dX (PowerSeries.X * (u : R⟦X⟧))) : R⟦X⟧)) : R⸨X⸩) := by
    rw [PowerSeries.coe_mul, PowerSeries.coe_mul]; ring
  rw [hprod, hId, PowerSeries.coe_mul, PowerSeries.coe_X, ← mul_assoc, single_mul_single, one_mul,
    show -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) by omega,
    coeff_single_mul, one_mul, zero_sub, neg_neg, _root_.LaurentSeries.coeff_coe_powerSeries,
    map_add]
  have hzero :=
    nsmul_coeff_val_inv_pow_succ_add_coeff_X_mul_val_inv_pow_add_two_mul_derivative_eq_zero
      u 1 m
  simpa [w] using hzero

/-- **Characteristic-free residue invariance under formal coordinate changes** over any
commutative ring `R`: `[X⁻¹](σ_φ(f) * Dφ) = [X⁻¹] f`. -/
theorem coeff_neg_one_laurentSubstAlgEquiv_mul_derivative (φ : TauCeti.FormalCoordinate R)
    (f : R⸨X⸩) :
    (φ.laurentSubstAlgEquiv f *
      _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) =
      f.coeff (-1) := by
  have hmono (n : ℤ) (a : R) :
      (φ.laurentSubstAlgEquiv (single n a) *
        _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) =
        (single n a : R⸨X⸩).coeff (-1) := by
    rw [laurentSubstAlgEquiv_single, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    cases n with
    | ofNat k =>
      have hk : ((φ.isUnit_coe_toPowerSeries.unit ^ (k : ℤ) : R⸨X⸩ˣ) : R⸨X⸩) =
          ((φ.toPowerSeries ^ k : R⟦X⟧) : R⸨X⸩) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, PowerSeries.coe_pow]
      rw [Int.ofNat_eq_natCast, hk, ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul,
        PowerSeries.coeff_coe, ite_eq_left (by omega), smul_zero, coeff_single_of_ne (by omega)]
    | negSucc m =>
      rcases m with _ | m
      · rw [show Int.negSucc 0 = -1 from rfl, coeff_neg_one_coord_inv_mul_derivative,
          smul_eq_mul, mul_one, coeff_single_same]
      · rw [show Int.negSucc (m + 1) = -((m + 2 : ℕ) : ℤ) by omega,
          coeff_neg_one_coord_zpow_neg_ge_two_mul_derivative φ m, smul_zero,
          coeff_single_of_ne (by omega)]
  let fPos : R⟦X⟧ := PowerSeries.mk fun k ↦ f.coeff k
  let fNeg : R⸨X⸩ := HahnSeries.truncLT 0 f
  have hf_decomp : f = fNeg + (fPos : R⸨X⸩) := by
    ext n
    by_cases hn : n < 0
    · simp [fNeg, fPos, PowerSeries.coeff_coe, hn]
    · simp [fNeg, fPos, PowerSeries.coeff_coe, hn, Int.natAbs_of_nonneg (not_lt.mp hn)]
  have hfNeg_sum : fNeg = ∑ n ∈ Finset.Ico fNeg.order 0, single n (fNeg.coeff n) :=
    _root_.LaurentSeries.eq_sum_Ico_of_forall_ge_coeff_eq_zero fun m hm ↦ by
      simp [fNeg, not_lt.mpr hm]
  have hPos_zero :
      (φ.laurentSubstAlgEquiv (fPos : R⸨X⸩) *
        _root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩)).coeff (-1) = 0 := by
    rw [laurentSubstAlgEquiv_coe, ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul,
      PowerSeries.coeff_coe, ite_eq_left (by omega)]
  conv_lhs => rw [hf_decomp]
  rw [map_add, add_mul, coeff_add, hPos_zero, add_zero, hfNeg_sum, map_sum, Finset.sum_mul,
    coeff_sum]
  exact (Finset.sum_congr rfl fun x _ ↦ hmono x (fNeg.coeff x)).trans
    (by rw [← coeff_sum, ← hfNeg_sum]; simp [fNeg])

/-- **Coordinate-change invariance of the Laurent residue pairing** over any commutative ring `R`:
`Res(σ_φ(f) d(σ_φ(g))) = Res(f dg)`. -/
@[simp, grind =]
theorem residuePairing_laurentSubstAlgEquiv (φ : TauCeti.FormalCoordinate R) (f g : R⸨X⸩) :
    _root_.LaurentSeries.residuePairing R (φ.laurentSubstAlgEquiv f) (φ.laurentSubstAlgEquiv g) =
      _root_.LaurentSeries.residuePairing R f g := by
  rw [_root_.LaurentSeries.residuePairing_apply, derivative_laurentSubstAlgEquiv, ← mul_assoc,
    ← map_mul, coeff_neg_one_laurentSubstAlgEquiv_mul_derivative,
    _root_.LaurentSeries.residuePairing_apply]
end CommRing

end TauCeti.FormalCoordinate

namespace LaurentSeries

section TaylorShift
variable {R : Type*} [CommRing R]

/-- Formal Taylor shift `τ_c : R⸨X⸩ →ₗ[R] R⸨X⸩` at a nilpotent element `c ∈ R` (`IsNilpotent c`),
defined via Hasse derivatives as the finite sum `∑_{k=0}^{N-1} c^k • hasseDeriv R k`. -/
noncomputable def taylorShift {c : R} (hc : IsNilpotent c) : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  ∑ k ∈ Finset.range hc.choose, c ^ k • hasseDeriv R k

/-- Definitional unfolding of `taylorShift hc` as a finite sum of scaled Hasse derivatives. -/
theorem taylorShift_def {c : R} (hc : IsNilpotent c) :
    taylorShift hc = ∑ k ∈ Finset.range hc.choose, c ^ k • hasseDeriv R k := by rfl

/-- Cutoff-independence of `taylorShift` for any `N : ℕ` satisfying `c ^ N = 0`. -/
theorem taylorShift_eq_sum_of_pow_eq_zero {c : R} (hc : IsNilpotent c) {N : ℕ} (hN : c ^ N = 0)
    (f : R⸨X⸩) :
    taylorShift hc f = ∑ k ∈ Finset.range N, c ^ k • hasseDeriv R k f := by
  have hcut {A B : ℕ} (hAB : A ≤ B) (hA : c ^ A = 0) :
      ∑ k ∈ Finset.range B, c ^ k • hasseDeriv R k f =
        ∑ k ∈ Finset.range A, c ^ k • hasseDeriv R k f :=
    (Finset.sum_subset (Finset.range_mono hAB) fun k _ hkA ↦ by
      rw [pow_eq_zero_of_le (not_lt.mp (Finset.mem_range.not.mp hkA)) hA, zero_smul]).symm
  rw [taylorShift_def, LinearMap.sum_apply]; simp only [LinearMap.smul_apply]
  exact (le_total hc.choose N).elim (fun h ↦ (hcut h hc.choose_spec).symm) fun h ↦ hcut h hN

/-- Explicit coefficient formula for `taylorShift` with any cutoff `N` satisfying `c ^ N = 0`. -/
theorem coeff_taylorShift_of_pow_eq_zero {c : R} (hc : IsNilpotent c) {N : ℕ} (hN : c ^ N = 0)
    (f : R⸨X⸩) (n : ℤ) :
    (taylorShift hc f).coeff n =
      ∑ k ∈ Finset.range N, c ^ k * (Ring.choose (n + k) k • f.coeff (n + k)) := by
  rw [taylorShift_eq_sum_of_pow_eq_zero hc hN, coeff_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [HahnSeries.coeff_smul, hasseDeriv_coeff, smul_eq_mul]

/-- Explicit coefficient formula for `taylorShift`. -/
@[simp, grind =] theorem coeff_taylorShift {c : R} (hc : IsNilpotent c) (f : R⸨X⸩) (n : ℤ) :
    (taylorShift hc f).coeff n =
      ∑ k ∈ Finset.range hc.choose, c ^ k * (Ring.choose (n + k) k • f.coeff (n + k)) :=
  coeff_taylorShift_of_pow_eq_zero hc hc.choose_spec f n

/-- `taylorShift` is independent of the nilpotency proof `hc`. -/
theorem taylorShift_congr {c₁ c₂ : R} (h : c₁ = c₂) (hc₁ : IsNilpotent c₁)
    (hc₂ : IsNilpotent c₂) :
    taylorShift hc₁ = taylorShift hc₂ := by
  subst h
  exact LinearMap.ext fun f ↦
    (taylorShift_eq_sum_of_pow_eq_zero hc₁ hc₂.choose_spec f).trans
      (taylorShift_eq_sum_of_pow_eq_zero hc₂ hc₂.choose_spec f).symm

/-- At `c = 0`, `taylorShift` is the identity `R`-linear map on `R⸨X⸩`. -/
@[simp, grind =] theorem taylorShift_zero (hc : IsNilpotent (0 : R)) :
    taylorShift hc = LinearMap.id := by
  ext f n
  rw [taylorShift_eq_sum_of_pow_eq_zero hc (pow_one (0 : R)), Finset.sum_range_one]; simp

/-- `taylorShift` fixes all constants `algebraMap R R⸨X⸩ r`. -/
@[simp, grind =] theorem taylorShift_algebraMap {c : R} (hc : IsNilpotent c) (r : R) :
    taylorShift hc (algebraMap R R⸨X⸩ r) = algebraMap R R⸨X⸩ r := by
  have halg : algebraMap R R⸨X⸩ r = single 0 r := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply]
  have hN : c ^ (hc.choose + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ _) hc.choose_spec
  rw [halg, taylorShift_eq_sum_of_pow_eq_zero hc hN, Finset.sum_range_succ']
  simp [hasseDeriv_single]

/-- `taylorShift` preserves `1`. -/
@[simp, grind =] theorem taylorShift_one {c : R} (hc : IsNilpotent c) : taylorShift hc 1 = 1 := by
  simpa using taylorShift_algebraMap hc 1

private theorem sum_sigma_antidiagonal_eq_product {M : Type*} [AddCommMonoid M] {N : ℕ}
    (F : ℕ → ℕ → M) (hzero1 : ∀ i j, N ≤ i → F i j = 0) (hzero2 : ∀ i j, N ≤ j → F i j = 0) :
    ∑ x ∈ (Finset.range (2 * N)).sigma Finset.HasAntidiagonal.antidiagonal, F x.2.1 x.2.2 =
      ∑ ij ∈ Finset.range N ×ˢ Finset.range N, F ij.1 ij.2 := by
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x.2) ?_ ?_ ?_ fun _ _ _ ↦ rfl
  · rintro ⟨k, ⟨i, j⟩⟩ hx hne
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by_contra fun hi ↦ hne (hzero1 i j (not_lt.mp hi)),
      by_contra fun hj ↦ hne (hzero2 i j (not_lt.mp hj))⟩
  · rintro ⟨k₁, ⟨i₁, j₁⟩⟩ hx₁ _ ⟨k₂, ⟨i₂, j₂⟩⟩ hx₂ _ heq
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
    dsimp only at heq; injection heq with hi hj; subst hi hj
    obtain rfl : k₁ = k₂ := hx₁.2.symm.trans hx₂.2; rfl
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    refine ⟨⟨i + j, (i, j)⟩, ?_, hne, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨by omega, trivial⟩

/-- Multiplicativity of `taylorShift`, deduced from `hasseDeriv_mul`. -/
theorem taylorShift_mul {c : R} (hc : IsNilpotent c) (f g : R⸨X⸩) :
    taylorShift hc (f * g) = taylorShift hc f * taylorShift hc g := by
  set N := hc.choose; have hN : c ^ N = 0 := hc.choose_spec
  rw [taylorShift_eq_sum_of_pow_eq_zero hc (pow_eq_zero_of_le (show N ≤ 2 * N by omega) hN) (f * g),
    taylorShift_eq_sum_of_pow_eq_zero hc hN f, taylorShift_eq_sum_of_pow_eq_zero hc hN g,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, hasseDeriv_mul, Finset.smul_sum]
  have hL :
      (∑ k ∈ Finset.range (2 * N), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        c ^ k • (hasseDeriv R ij.1 f * hasseDeriv R ij.2 g)) =
      ∑ x ∈ (Finset.range (2 * N)).sigma Finset.HasAntidiagonal.antidiagonal,
        c ^ (x.2.1 + x.2.2) • (hasseDeriv R x.2.1 f * hasseDeriv R x.2.2 g) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2]
  have hR :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (c ^ i • hasseDeriv R i f) * (c ^ j • hasseDeriv R j g)) =
      ∑ ij ∈ Finset.range N ×ˢ Finset.range N,
        c ^ (ij.1 + ij.2) • (hasseDeriv R ij.1 f * hasseDeriv R ij.2 g) := by
    rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun ij _ ↦ by rw [pow_add, smul_mul_smul_comm]
  rw [hL, hR]
  exact sum_sigma_antidiagonal_eq_product
    (N := N) (fun i j ↦ c ^ (i + j) • (hasseDeriv R i f * hasseDeriv R j g))
    (fun i j hi ↦ by rw [pow_eq_zero_of_le (by omega) hN, zero_smul])
    (fun i j hj ↦ by rw [pow_eq_zero_of_le (by omega) hN, zero_smul])

/-- Nilpotent Taylor shift bundled as an `R`-algebra endomorphism `R⸨X⸩ →ₐ[R] R⸨X⸩`. -/
noncomputable def taylorShiftAlgHom {c : R} (hc : IsNilpotent c) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun := taylorShift hc
  map_one' := taylorShift_one hc
  map_mul' := taylorShift_mul hc
  map_zero' := (taylorShift hc).map_zero
  map_add' := (taylorShift hc).map_add
  commutes' := taylorShift_algebraMap hc

/-- Applying `taylorShiftAlgHom hc` agrees with the linear map `taylorShift hc`. -/
@[simp, grind =] theorem taylorShiftAlgHom_apply {c : R} (hc : IsNilpotent c) (f : R⸨X⸩) :
    taylorShiftAlgHom hc f = taylorShift hc f := by rfl

/-- For `c : R` nilpotent, `(X + C c : R⸨X⸩)` is a unit in `R⸨X⸩`. -/
theorem isUnit_coe_X_add_C {c : R} (hc : IsNilpotent c) :
    IsUnit ((PowerSeries.X + PowerSeries.C c : R⟦X⟧) : R⸨X⸩) := by
  refine isUnit_of_isUnit_coeff_of_forall_lt_isNilpotent (n := 1) ?_ fun m hm ↦ ?_
  · rw [PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C, HahnSeries.C_apply,
      coeff_add, coeff_single_same, coeff_single_of_ne (by omega), add_zero]
    exact isUnit_one
  · by_cases hm0 : m < 0
    · rw [PowerSeries.coeff_coe, ite_eq_left hm0]; exact IsNilpotent.zero
    · obtain rfl : m = 0 := by omega
      have h0 : ((PowerSeries.X + PowerSeries.C c : R⟦X⟧) : R⸨X⸩).coeff 0 = c := by
        rw [PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C, HahnSeries.C_apply,
          coeff_add, coeff_single_of_ne (by omega), coeff_single_same, zero_add]
      rwa [h0]

private theorem coeff_subst_X_add_C {c : R} {N : ℕ} (hN : c ^ N = 0) (g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (g.subst (PowerSeries.X + PowerSeries.C c)) =
      ∑ k ∈ Finset.range N, c ^ k * ((n + k).choose k : R) * PowerSeries.coeff (n + k) g := by
  have hS := PowerSeries.HasSubst.X'.add (PowerSeries.HasSubst.C ⟨N, hN⟩)
  have hpow (m : ℕ) :
      PowerSeries.coeff n ((PowerSeries.X + PowerSeries.C c) ^ m) =
        if n ≤ m then c ^ (m - n) * (m.choose n : R) else 0 := by
    rw [(Commute.all PowerSeries.X (PowerSeries.C c)).add_pow, map_sum]
    have hterm (j : ℕ) :
        PowerSeries.X ^ j * PowerSeries.C c ^ (m - j) * (m.choose j : R⟦X⟧) =
          PowerSeries.C (c ^ (m - j) * (m.choose j : R)) * PowerSeries.X ^ j := by
      rw [← (PowerSeries.C (R := R)).map_pow, ← map_natCast (PowerSeries.C (R := R)),
        map_mul (PowerSeries.C (R := R))]; ring
    by_cases hnm : n ≤ m
    · rw [ite_eq_left hnm, Finset.sum_eq_single n]
      · rw [hterm n, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro j _ hjn; rw [hterm j, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hjn.symm]
      · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm))).elim
    · rw [ite_eq_right hnm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : n ≠ j := by have := Finset.mem_range.mp hj; omega
      rw [hterm j, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hjn]
  rw [PowerSeries.coeff_subst' hS, finsum_eq_sum_of_support_subset _ (s := Finset.Ico n (n + N))]
  · refine Finset.sum_bij (fun m _ ↦ m - n) ?_ ?_ ?_ ?_
    · intro m hm; have := Finset.mem_Ico.mp hm; exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ _; have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega
    · intro k hk; have := Finset.mem_range.mp hk
      exact ⟨n + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; have hm' := Finset.mem_Ico.mp hm
      rw [hpow m, ite_eq_left hm'.1, Nat.add_sub_of_le hm'.1, ← Nat.choose_symm hm'.1,
        smul_eq_mul]; ring
  · intro m hm; rw [Function.mem_support] at hm; simp only [Finset.coe_Ico, Set.mem_Ico]
    by_contra hnot; apply hm; rw [hpow m]
    by_cases hnm : n ≤ m
    · rw [ite_eq_left hnm, pow_eq_zero_of_le (by omega) hN, zero_mul, smul_zero]
    · rw [ite_eq_right hnm, smul_zero]

/-- **Identity of nilpotent Taylor shifts with localization substitutions**:
`taylorShiftAlgHom hc` coincides identically with `ringSubstAlgHom` at `X + C c`. -/
theorem taylorShiftAlgHom_eq_ringSubstAlgHom {c : R} (hc : IsNilpotent c) :
    taylorShiftAlgHom hc =
      ringSubstAlgHom (PowerSeries.HasSubst.X'.add (PowerSeries.HasSubst.C hc))
        (isUnit_coe_X_add_C hc) := by
  refine eq_ringSubstAlgHom_of_coe_eq _ _ fun g ↦ ?_
  ext i; rw [taylorShiftAlgHom_apply, coeff_taylorShift]
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, coeff_coe_powerSeries, coeff_subst_X_add_C hc.choose_spec g n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Nat.cast_add, Ring.choose_natCast, coeff_coe_powerSeries, zsmul_eq_mul,
      Int.cast_natCast, mul_assoc]
  | negSucc m =>
    rw [PowerSeries.coeff_coe, ite_eq_left (Int.negSucc_lt_zero m)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hlt : Int.negSucc m + k < 0
    · rw [PowerSeries.coeff_coe, ite_eq_left hlt, smul_zero, mul_zero]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, Int.negSucc m + k = j :=
        ⟨(Int.negSucc m + k).toNat, (Int.toNat_of_nonneg (not_lt.mp hlt)).symm⟩
      rw [hj, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul,
        mul_zero]

/-- Composition of nilpotent Taylor shifts adds translation parameters:
`τ_c ∘ τ_{c'} = τ_{c + c'}`. -/
theorem taylorShift_comp_taylorShift {c c' : R} (hc : IsNilpotent c) (hc' : IsNilpotent c') :
    (taylorShift hc).comp (taylorShift hc') =
      taylorShift ((Commute.all c c').isNilpotent_add hc hc') := by
  have hsub : (PowerSeries.X + PowerSeries.C c').subst (PowerSeries.X + PowerSeries.C c) =
      PowerSeries.X + PowerSeries.C (c + c') := by
    have hS := PowerSeries.HasSubst.X'.add (PowerSeries.HasSubst.C hc)
    rw [PowerSeries.subst_add hS, PowerSeries.subst_X hS, PowerSeries.subst_C, map_add]
    exact add_assoc _ _ _
  have halg : (taylorShiftAlgHom hc).comp (taylorShiftAlgHom hc') =
      taylorShiftAlgHom ((Commute.all c c').isNilpotent_add hc hc') := by
    rw [taylorShiftAlgHom_eq_ringSubstAlgHom ((Commute.all c c').isNilpotent_add hc hc')]
    refine eq_ringSubstAlgHom_of_coe_eq _ _ fun g ↦ ?_
    rw [AlgHom.comp_apply, taylorShiftAlgHom_eq_ringSubstAlgHom hc,
      taylorShiftAlgHom_eq_ringSubstAlgHom hc', ringSubstAlgHom_coe, ringSubstAlgHom_coe,
      PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.X'.add (PowerSeries.HasSubst.C hc'))
        (PowerSeries.HasSubst.X'.add (PowerSeries.HasSubst.C hc)), hsub]
  exact LinearMap.ext fun f ↦ congr($halg f)

/-- Nilpotent Taylor shift bundled as an `R`-algebra automorphism `R⸨X⸩ ≃ₐ[R] R⸨X⸩`, with inverse
`τ_{-c}`. -/
noncomputable def taylorShiftAlgEquiv {c : R} (hc : IsNilpotent c) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ :=
  AlgEquiv.ofAlgHom (taylorShiftAlgHom hc) (taylorShiftAlgHom hc.neg)
    (AlgHom.ext fun f ↦ by
      have h := congr($(taylorShift_comp_taylorShift hc hc.neg) f)
      have h0 := congr($(taylorShift_congr (add_neg_cancel c)
        ((Commute.all c (-c)).isNilpotent_add hc hc.neg) IsNilpotent.zero) f)
      simpa using h.trans h0)
    (AlgHom.ext fun f ↦ by
      have h := congr($(taylorShift_comp_taylorShift hc.neg hc) f)
      have h0 := congr($(taylorShift_congr (neg_add_cancel c)
        ((Commute.all (-c) c).isNilpotent_add hc.neg hc) IsNilpotent.zero) f)
      simpa using h.trans h0)

/-- Applying `taylorShiftAlgEquiv hc` agrees with the linear map `taylorShift hc`. -/
@[simp, grind =] theorem taylorShiftAlgEquiv_apply {c : R} (hc : IsNilpotent c) (f : R⸨X⸩) :
    taylorShiftAlgEquiv hc f = taylorShift hc f := by rfl

/-- The inverse automorphism of `taylorShiftAlgEquiv hc` is `taylorShiftAlgEquiv hc.neg`. -/
@[simp, grind =] theorem taylorShiftAlgEquiv_symm {c : R} (hc : IsNilpotent c) :
    (taylorShiftAlgEquiv hc).symm = taylorShiftAlgEquiv hc.neg := by ext; rfl

/-- The Taylor shift at `0` is the identity `R`-algebra automorphism `1`. -/
@[simp, grind =] theorem taylorShiftAlgEquiv_zero (hc : IsNilpotent (0 : R)) :
    taylorShiftAlgEquiv hc = 1 := by ext; simp

/-- Group law for nilpotent Taylor-shift automorphisms: `τ_{c + c'} = τ_c * τ_{c'}`. -/
theorem taylorShiftAlgEquiv_add {c c' : R} (hc : IsNilpotent c) (hc' : IsNilpotent c') :
    taylorShiftAlgEquiv ((Commute.all c c').isNilpotent_add hc hc') =
      taylorShiftAlgEquiv hc * taylorShiftAlgEquiv hc' :=
  AlgEquiv.ext fun f ↦ (congr($(taylorShift_comp_taylorShift hc hc') f)).symm

variable (R) in
/-- Bundled group homomorphism `(nilradical R, +) →* (R⸨X⸩ ≃ₐ[R] R⸨X⸩)` sending `c ∈ nilradical R`
to `taylorShiftAlgEquiv`. -/
noncomputable def nilradicalTaylorShiftHom :
    Multiplicative (nilradical R) →* (R⸨X⸩ ≃ₐ[R] R⸨X⸩) where
  toFun c := taylorShiftAlgEquiv (mem_nilradical.mp (Multiplicative.toAdd c).2)
  map_one' := by simp
  map_mul' x y := by
    have hx := mem_nilradical.mp (Multiplicative.toAdd x).2
    have hy := mem_nilradical.mp (Multiplicative.toAdd y).2
    have hxy := mem_nilradical.mp (Multiplicative.toAdd (x * y)).2
    have hcongr : taylorShiftAlgEquiv hxy =
        taylorShiftAlgEquiv ((Commute.all _ _).isNilpotent_add hx hy) :=
      AlgEquiv.ext fun f ↦ congr($(taylorShift_congr rfl hxy _) f)
    exact hcongr.trans (taylorShiftAlgEquiv_add hx hy)

/-- Evaluating `nilradicalTaylorShiftHom R` at `c` gives the Taylor-shift automorphism for `c`. -/
@[simp, grind =] theorem nilradicalTaylorShiftHom_apply (c : Multiplicative (nilradical R)) :
    nilradicalTaylorShiftHom R c =
      taylorShiftAlgEquiv (mem_nilradical.mp (Multiplicative.toAdd c).2) := by rfl

variable (R) in
/-- `nilradicalTaylorShiftHom R` is injective: `τ_c(X) = X + c` recovers `c`. -/
theorem nilradicalTaylorShiftHom_injective :
    Function.Injective (nilradicalTaylorShiftHom R) := fun x y h ↦ by
  apply Multiplicative.toAdd.injective
  ext1
  have hx := mem_nilradical.mp (Multiplicative.toAdd x).2
  have hy := mem_nilradical.mp (Multiplicative.toAdd y).2
  have hX := congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ ↦ (e (single 1 1)).coeff 0) h
  have heval {c : R} (hc : IsNilpotent c) :
      (taylorShiftAlgEquiv hc (single 1 1)).coeff 0 = c := by
    rw [taylorShiftAlgEquiv_apply, ← taylorShiftAlgHom_apply, taylorShiftAlgHom_eq_ringSubstAlgHom,
      ringSubstAlgHom_single_one, PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C,
      HahnSeries.C_apply, coeff_add, coeff_single_of_ne (by omega), coeff_single_same, zero_add]
  change (nilradicalTaylorShiftHom R x (single 1 1)).coeff 0 =
    (nilradicalTaylorShiftHom R y (single 1 1)).coeff 0 at hX
  rw [nilradicalTaylorShiftHom_apply, nilradicalTaylorShiftHom_apply, heval hx, heval hy] at hX
  exact hX

/-- Formal differentiation commutes with nilpotent Taylor shifts: `D ∘ τ_c = τ_c ∘ D`. -/
theorem derivative_taylorShift {c : R} (hc : IsNilpotent c) (f : R⸨X⸩) :
    derivative R (taylorShift hc f) = taylorShift hc (derivative R f) := by
  rw [taylorShift_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, derivative_apply, derivative_apply,
    hasseDeriv_comp, hasseDeriv_comp, add_comm 1 k, Nat.choose_symm_add]

/-- Nilpotent Taylor shifts preserve the formal residue `[X⁻¹]`:
`(taylorShift hc f).coeff (-1) = f.coeff (-1)`. -/
theorem coeff_neg_one_taylorShift {c : R} (hc : IsNilpotent c) (f : R⸨X⸩) :
    (taylorShift hc f).coeff (-1) = f.coeff (-1) := by
  have hN : c ^ (hc.choose + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ _) hc.choose_spec
  rw [coeff_taylorShift_of_pow_eq_zero hc hN, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, Ring.choose_zero_right, one_smul]
  rw [Finset.sum_eq_zero, zero_add]
  intro k _
  rw [show (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) by omega, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, zero_smul, mul_zero]
end TaylorShift

section NonVacuityWitnesses
/-- Non-vacuity witness over `DualNumber ℤ`: the nilpotent Taylor shift by `ε` (`ε ^ 2 = 0`) is a
nontrivial `(DualNumber ℤ)`-algebra automorphism of `(DualNumber ℤ)⸨X⸩`. -/
theorem taylorShiftAlgEquiv_eps_ne_one :
    taylorShiftAlgEquiv (⟨2, DualNumber.eps_pow_two (R := ℤ)⟩ :
      IsNilpotent (DualNumber.eps : DualNumber ℤ)) ≠ 1 := fun h ↦ by
  let hc_eps : IsNilpotent (DualNumber.eps : DualNumber ℤ) := ⟨2, DualNumber.eps_pow_two⟩
  have hc := congrArg
    (fun e : (DualNumber ℤ)⸨X⸩ ≃ₐ[DualNumber ℤ] (DualNumber ℤ)⸨X⸩ ↦
      ((e (single 1 1)).coeff 0).snd) h
  have heval : (taylorShiftAlgEquiv hc_eps (single 1 1)).coeff 0 = DualNumber.eps := by
    rw [taylorShiftAlgEquiv_apply, coeff_taylorShift_of_pow_eq_zero hc_eps DualNumber.eps_pow_two,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [heval, AlgEquiv.one_apply, coeff_single_of_ne (by omega)] at hc
  simp at hc
end NonVacuityWitnesses

end LaurentSeries
