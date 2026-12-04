module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GradedCurvePlace
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Demazure Divisors and Riemann–Roch Spaces on Graded Normal Surface Domains

Given a finite-type normal `ℕ`-graded domain `A = ⨁_{ℓ ≥ 0} 𝒜_ℓ` of Krull dimension `2` over a
field `k` with `𝒜 0 = span k {1}` and effective grading, together with nonzero homogeneous elements
`u ∈ 𝒜 (M + 1)` and `v ∈ 𝒜 M` giving the grade-one parameter `T = u / v ∈ Frac(A)`, this module
constructs Pinkham–Dolgachev–Demazure's rational divisor `D_dem` on the places of the degree-zero
function field `K₀ / k` and identifies each graded piece `𝒜_ℓ` with the Riemann–Roch space
`L(⌊ℓ • D_dem⌋)`.

Using `Ideal.finite_minimalPrimes_of_isNoetherianRing`, the rational support of `D_dem` is finite,
and for `M_dem = ∏_P e_P` clearing the ramification denominators we prove `deg ⌊M_dem • D_dem⌋ > 0`.
Over an algebraically closed field `k`, Riemann–Roch gives the asymptotic graded dimension formula
and the exact genus-`0` formula `ℓ(D) = (deg D + 1).toNat`.

## Main declarations

* `AlgebraicGeometry.GradedSurfaceCurve.homPrimeValuation`: discrete valuation on `Frac(A)` at a
  homogeneous height-one prime `𝔭` of `A`.
* `AlgebraicGeometry.GradedSurfaceCurve.placeRamIndex`,
  `placeRamIndex_pos`, `homPrimeValuation_ord_eq_place_ord_mul`: positive integer ramification index
  `e_P` relating the order along `A_𝔭` to the normalized place order `P.ord` on `K₀`.
* `AlgebraicGeometry.GradedSurfaceCurve.demazureCoeff`, `demazureSupport`,
  `demazureCoeff_eq_zero_of_notMem`, `demazureFloorDivisor`, `demazureFloorDivisor_coeff`:
  Demazure `ℚ`-divisor coefficients `ord_𝔭(T) / e_P`, finite support, and floor divisor
  `⌊ℓ • D_dem⌋`.
* `AlgebraicGeometry.GradedSurfaceCurve.gradedPieceLinearEquivRiemannRochSpace`: canonical
  `k`-linear isomorphism `𝒜 ℓ ≃ₗ[k] riemannRochSpace (demazureFloorDivisor ... ℓ)`.
* `AlgebraicGeometry.GradedSurfaceCurve.demazureFloorDivisor_degree_pos`,
  `demazureFloorDivisor_degree_formula`, `finrank_gradedPiece_eq_riemannRoch_large`,
  `dim_eq_degree_add_one_toNat_of_genus_zero`: positivity of `D_dem`, degree expansion via
  ceilings, large-degree Riemann–Roch formula for `finrank k (𝒜 ℓ)`, and genus-`0` exact RR
  dimension.
-/

public section

open DirectSum Ideal

open scoped nonZeroDivisors WithZero

namespace AlgebraicGeometry.GradedSurfaceCurve

noncomputable section

universe u v

section ValuationAndRamification

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- The discrete valuation on `Frac(A)` associated to the localization `A_𝔭` at a homogeneous
height-one prime ideal `𝔭` of `A`. -/
def homPrimeValuation [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭) :
    Valuation (FractionRing A) ℤᵐ⁰ :=
  let : 𝔭.IsPrime := h𝔭.1
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let Aₚ := Localization.AtPrime 𝔭
  let : IsDomain Aₚ := IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  let : IsDiscreteValuationRing Aₚ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭.2.2 Aₚ
  (IsDiscreteValuationRing.maximalIdeal Aₚ).valuation (FractionRing A)

private lemma algebraMap_frac_ne_zero' {x : A} (hx : x ≠ 0) :
    algebraMap A (FractionRing A) x ≠ 0 :=
  mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hx

private lemma homPrimeValuation_le_one_iff [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭) (x : FractionRing A) :
    homPrimeValuation 𝒜 𝔭 h𝔭 x ≤ 1 ↔
      let : 𝔭.IsPrime := h𝔭.1
      x ∈ Set.range (algebraMap (Localization.AtPrime 𝔭) (FractionRing A)) := by
  let : 𝔭.IsPrime := h𝔭.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let Aₚ := Localization.AtPrime 𝔭
  have : IsDomain Aₚ := IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing Aₚ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭.2.2 Aₚ
  change (IsDiscreteValuationRing.maximalIdeal Aₚ).valuation (FractionRing A) x ≤ 1 ↔ _
  constructor
  · intro hx
    exact IsDiscreteValuationRing.exists_lift_of_le_one hx
  · rintro ⟨r, rfl⟩
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r

private lemma homPrimeValuation_ord_nonneg_iff [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭) {x : FractionRing A} (hx : x ≠ 0) :
    0 ≤ (homPrimeValuation 𝒜 𝔭 h𝔭).ord x ↔ homPrimeValuation 𝒜 𝔭 h𝔭 x ≤ 1 := by
  let w := homPrimeValuation 𝒜 𝔭 h𝔭
  have hwx : w x ≠ 0 := w.ne_zero_iff.mpr hx
  change 0 ≤ w.ord x ↔ w x ≤ 1
  rw [Valuation.valuation_eq_exp_neg_ord w hwx, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private lemma homPrimeValuation_ord_algebraMap_nonneg [Algebra.FiniteType k A]
    [IsIntegrallyClosed A] (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭) (a : A) :
    0 ≤ (homPrimeValuation 𝒜 𝔭 h𝔭).ord (algebraMap A (FractionRing A) a) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  let : 𝔭.IsPrime := h𝔭.1
  rw [homPrimeValuation_ord_nonneg_iff 𝒜 𝔭 h𝔭 (algebraMap_frac_ne_zero' ha0),
    homPrimeValuation_le_one_iff]
  exact ⟨algebraMap A (Localization.AtPrime 𝔭) a,
    (IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) (FractionRing A) a).symm⟩

private lemma homPrimeValuation_ord_algebraMap_pos_iff [Algebra.FiniteType k A]
    [IsIntegrallyClosed A] (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭)
    {a : A} (ha : a ≠ 0) :
    0 < (homPrimeValuation 𝒜 𝔭 h𝔭).ord (algebraMap A (FractionRing A) a) ↔ a ∈ 𝔭 := by
  let : 𝔭.IsPrime := h𝔭.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let Aₚ := Localization.AtPrime 𝔭
  have : IsDomain Aₚ := IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing Aₚ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭.2.2 Aₚ
  let w := (IsDiscreteValuationRing.maximalIdeal Aₚ).valuation (FractionRing A)
  have haK : w (algebraMap A (FractionRing A) a) ≠ 0 :=
    w.ne_zero_iff.mpr (algebraMap_frac_ne_zero' ha)
  have hlt : 0 < w.ord (algebraMap A (FractionRing A) a) ↔
      w (algebraMap A (FractionRing A) a) < 1 := by
    rw [Valuation.valuation_eq_exp_neg_ord w haK, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  change 0 < w.ord _ ↔ a ∈ 𝔭
  rw [hlt, IsScalarTower.algebraMap_apply A Aₚ (FractionRing A),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  change algebraMap A Aₚ a ∈ IsLocalRing.maximalIdeal Aₚ ↔ a ∈ 𝔭
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff Aₚ 𝔭 a

private lemma homPrimeValuation_ord_algebraMap_eq_zero_of_notMem [Algebra.FiniteType k A]
    [IsIntegrallyClosed A] (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭)
    {a : A} (ha : a ∉ 𝔭) :
    (homPrimeValuation 𝒜 𝔭 h𝔭).ord (algebraMap A (FractionRing A) a) = 0 := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ 𝔭.zero_mem)
  have hnn := homPrimeValuation_ord_algebraMap_nonneg 𝒜 𝔭 h𝔭 a
  have hnp : ¬ 0 < (homPrimeValuation 𝒜 𝔭 h𝔭).ord (algebraMap A (FractionRing A) a) :=
    mt (homPrimeValuation_ord_algebraMap_pos_iff 𝒜 𝔭 h𝔭 ha0).mp ha
  omega

/-- Positive integer ramification index `e_P = ord_{A_𝔭}(π_P)` of a place `P` of
`degreeZeroField 𝒜 / k` with respect to the graded surface ring `A`. -/
def placeRamIndex [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) : ℕ :=
  let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
  let π := (P.exists_ne_zero_ord_eq 1).choose
  ((homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord (π : FractionRing A)).natAbs

private lemma homPrimeValuation_ord_uniformizer_pos [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) :
    let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
    let π := (P.exists_ne_zero_ord_eq 1).choose
    0 < (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord (π : FractionRing A) := by
  let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
  have hP : homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭.1 𝔭.2 = P := by
    rw [← homHeightOnePrimeEquivPlace_apply]
    exact (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).apply_symm_apply P
  let π := (P.exists_ne_zero_ord_eq 1).choose
  have hπ0 : π ≠ 0 := (P.exists_ne_zero_ord_eq 1).choose_spec.1
  have hπ1 : P.ord π = 1 := (P.exists_ne_zero_ord_eq 1).choose_spec.2
  have hπF0 : (π : FractionRing A) ≠ 0 := fun h ↦ hπ0 (Subtype.ext h)
  have hπ_int : π ∈ (homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭.1 𝔭.2).integers := by
    rw [hP, P.mem_integers_iff_ord_nonneg, hπ1]
    exact zero_le_one
  rw [mem_integers_homHeightOnePrimeToPlace_iff] at hπ_int
  have hle1 : homPrimeValuation 𝒜 𝔭.1 𝔭.2 (π : FractionRing A) ≤ 1 :=
    (homPrimeValuation_le_one_iff 𝒜 𝔭.1 𝔭.2 (π : FractionRing A)).mpr hπ_int
  have hnn : 0 ≤ (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord (π : FractionRing A) :=
    (homPrimeValuation_ord_nonneg_iff 𝒜 𝔭.1 𝔭.2 hπF0).mpr hle1
  have hne0 : (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord (π : FractionRing A) ≠ 0 := by
    intro h0
    let w := homPrimeValuation 𝒜 𝔭.1 𝔭.2
    have hw1 : w (π : FractionRing A) = 1 := by
      have hw0 : w (π : FractionRing A) ≠ 0 := w.ne_zero_iff.mpr hπF0
      rw [Valuation.valuation_eq_exp_neg_ord w hw0, show w.ord (π : FractionRing A) = 0 from h0,
        neg_zero, WithZero.exp_zero]
    have hwinv : w ((π⁻¹ : degreeZeroField 𝒜) : FractionRing A) ≤ 1 := by
      change w ((π : FractionRing A)⁻¹) ≤ 1
      rw [map_inv₀, hw1, inv_one]
    have hinv_mem : π⁻¹ ∈ (homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭.1 𝔭.2).integers := by
      rw [mem_integers_homHeightOnePrimeToPlace_iff]
      exact (homPrimeValuation_le_one_iff 𝒜 𝔭.1 𝔭.2 _).mp hwinv
    rw [hP, P.mem_integers_iff_ord_nonneg, P.ord_inv, hπ1] at hinv_mem
    omega
  exact lt_of_le_of_ne hnn (Ne.symm hne0)

/-- Every place `P` has positive ramification index `placeRamIndex P > 0`. -/
theorem placeRamIndex_pos [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) :
    0 < placeRamIndex 𝒜 hdim hzero heff P := by
  have hpos := homPrimeValuation_ord_uniformizer_pos 𝒜 hdim hzero heff P
  dsimp only [placeRamIndex]
  omega

private lemma placeRamIndex_cast_eq [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) :
    let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
    let π := (P.exists_ne_zero_ord_eq 1).choose
    (placeRamIndex 𝒜 hdim hzero heff P : ℤ) =
      (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord (π : FractionRing A) := by
  have hpos := homPrimeValuation_ord_uniformizer_pos 𝒜 hdim hzero heff P
  dsimp only [placeRamIndex]
  exact Int.natAbs_of_nonneg hpos.le

/-- For any nonzero element `z ∈ degreeZeroField 𝒜`, its order along `A_𝔭` equals
`P.ord z * placeRamIndex P`. -/
theorem homPrimeValuation_ord_eq_place_ord_mul [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) {z : degreeZeroField 𝒜} (hz : z ≠ 0) :
    let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
    (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord (z : FractionRing A) =
      P.ord z * (placeRamIndex 𝒜 hdim hzero heff P : ℤ) := by
  let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
  have hP : homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭.1 𝔭.2 = P := by
    rw [← homHeightOnePrimeEquivPlace_apply]
    exact (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).apply_symm_apply P
  let π := (P.exists_ne_zero_ord_eq 1).choose
  have hπ0 : π ≠ 0 := (P.exists_ne_zero_ord_eq 1).choose_spec.1
  have hπ1 : P.ord π = 1 := (P.exists_ne_zero_ord_eq 1).choose_spec.2
  let m : ℤ := P.ord z
  let u₀ : degreeZeroField 𝒜 := z * π ^ (-m)
  have hu₀_ne : u₀ ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hπ0)
  have hu₀_ord : P.ord u₀ = 0 := by
    rw [P.ord_mul hz (zpow_ne_zero _ hπ0), P.ord_zpow, hπ1]
    simp [m]
  have hu₀_int : u₀ ∈ (homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭.1 𝔭.2).integers := by
    rw [hP, P.mem_integers_iff_ord_nonneg, hu₀_ord]
  have hu₀_inv_int : u₀⁻¹ ∈ (homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭.1 𝔭.2).integers := by
    rw [hP, P.mem_integers_iff_ord_nonneg, P.ord_inv, hu₀_ord, neg_zero]
  rw [mem_integers_homHeightOnePrimeToPlace_iff] at hu₀_int hu₀_inv_int
  let w := homPrimeValuation 𝒜 𝔭.1 𝔭.2
  have hu₀F : (u₀ : FractionRing A) ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
  have hw_u₀_nonneg : 0 ≤ w.ord (u₀ : FractionRing A) :=
    (homPrimeValuation_ord_nonneg_iff 𝒜 𝔭.1 𝔭.2 hu₀F).mpr
      ((homPrimeValuation_le_one_iff 𝒜 𝔭.1 𝔭.2 _).mpr hu₀_int)
  have hw_u₀_inv_nonneg : 0 ≤ w.ord ((u₀⁻¹ : degreeZeroField 𝒜) : FractionRing A) :=
    (homPrimeValuation_ord_nonneg_iff 𝒜 𝔭.1 𝔭.2 (inv_ne_zero hu₀F)).mpr
      ((homPrimeValuation_le_one_iff 𝒜 𝔭.1 𝔭.2 _).mpr hu₀_inv_int)
  have hw_u₀_zero : w.ord (u₀ : FractionRing A) = 0 := by
    change 0 ≤ w.ord ((u₀ : FractionRing A)⁻¹) at hw_u₀_inv_nonneg
    rw [Valuation.ord_inv] at hw_u₀_inv_nonneg
    omega
  have hz_eq : (z : FractionRing A) = (u₀ : FractionRing A) * (π : FractionRing A) ^ m := by
    have h1 : z = u₀ * π ^ m := by
      dsimp only [u₀]
      rw [mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
    have h2 := congrArg Subtype.val h1
    push_cast at h2
    exact h2
  have hπF0 : (π : FractionRing A) ≠ 0 := fun h ↦ hπ0 (Subtype.ext h)
  change w.ord (z : FractionRing A) = m * (placeRamIndex 𝒜 hdim hzero heff P : ℤ)
  rw [hz_eq, Valuation.ord_mul w (w.ne_zero_iff.mpr hu₀F) (w.ne_zero_iff.mpr (zpow_ne_zero _ hπF0)),
    hw_u₀_zero, zero_add, Valuation.ord_zpow, placeRamIndex_cast_eq 𝒜 hdim hzero heff P]

end ValuationAndRamification

section DemazureDivisor

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private lemma mem_minimalPrimes_span_singleton_of_height_one {a : A} (ha0 : a ≠ 0)
    {𝔭 : Ideal A} (h𝔭_prime : 𝔭.IsPrime) (h𝔭_ht : 𝔭.height = 1) (ha𝔭 : a ∈ 𝔭) :
    𝔭 ∈ (Ideal.span ({a} : Set A)).minimalPrimes := by
  have : 𝔭.IsPrime := h𝔭_prime
  have : 𝔭.FiniteHeight :=
    Ideal.finiteHeight_iff_lt.mpr (Or.inr (by rw [h𝔭_ht]; exact ENat.natCast_lt_top 1))
  refine ⟨⟨h𝔭_prime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha𝔭)⟩,
    fun q ⟨hq_prime, hq_le⟩ hqp ↦ ?_⟩
  by_contra hnle
  have hlt : q < 𝔭 := lt_of_le_of_ne hqp fun h ↦ hnle h.ge
  have hq_ne_bot : q ≠ ⊥ := fun hbot ↦
    ha0 (by simpa [hbot] using hq_le (Ideal.subset_span (Set.mem_singleton a)))
  have h1_le_q : 1 ≤ q.height :=
    Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hq_ne_bot)
  have hlt_ht := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
  rw [h𝔭_ht] at hlt_ht
  exact lt_irrefl (1 : ℕ∞) (h1_le_q.trans_lt hlt_ht)

/-- The Demazure `ℚ`-divisor coefficient `ord_𝔭(u / v) / e_P` at a place `P` of
`degreeZeroField 𝒜 / k`. -/
def demazureCoeff [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) (P : TauCeti.Place k (degreeZeroField 𝒜)) : ℚ :=
  let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  (((homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord T : ℤ) : ℚ) /
    (placeRamIndex 𝒜 hdim hzero heff P : ℚ)

/-- Finite set of places of `degreeZeroField 𝒜 / k` corresponding to homogeneous height-one
primes minimal over `(u)` or `(v)`. -/
def demazureSupport [Algebra.FiniteType k A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    [IsIntegrallyClosed A] (u v : A) : Finset (TauCeti.Place k (degreeZeroField 𝒜)) :=
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let S_uv : Set (Ideal A) :=
    (Ideal.span ({u} : Set A)).minimalPrimes ∪ (Ideal.span ({v} : Set A)).minimalPrimes
  have hS_fin : S_uv.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A _).union
      (Ideal.finite_minimalPrimes_of_isNoetherianRing A _)
  have hinj : Function.Injective (fun P : TauCeti.Place k (degreeZeroField 𝒜) ↦
      ((homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P).1) :=
    Subtype.val_injective.comp (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm.injective
  (hS_fin.preimage (hinj.injOn)).toFinset

/-- Away from `demazureSupport`, the Demazure `ℚ`-divisor coefficient `demazureCoeff` vanishes. -/
theorem demazureCoeff_eq_zero_of_notMem [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {u v : A} (hu0 : u ≠ 0) (hv0 : v ≠ 0) {P : TauCeti.Place k (degreeZeroField 𝒜)}
    (hP : P ∉ demazureSupport 𝒜 hdim hzero heff u v) :
    demazureCoeff 𝒜 hdim hzero heff u v P = 0 := by
  let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
  have hnmem : 𝔭.1 ∉ (Ideal.span ({u} : Set A)).minimalPrimes ∪
      (Ideal.span ({v} : Set A)).minimalPrimes := by
    simpa only [demazureSupport, Set.Finite.mem_toFinset, Set.mem_preimage] using hP
  have hu_nmem : u ∉ 𝔭.1 := fun hu ↦ hnmem <| Or.inl <|
    mem_minimalPrimes_span_singleton_of_height_one hu0 𝔭.2.1 𝔭.2.2.2 hu
  have hv_nmem : v ∉ 𝔭.1 := fun hv ↦ hnmem <| Or.inr <|
    mem_minimalPrimes_span_singleton_of_height_one hv0 𝔭.2.1 𝔭.2.2.2 hv
  have hord_u : (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord (algebraMap A (FractionRing A) u) = 0 :=
    homPrimeValuation_ord_algebraMap_eq_zero_of_notMem 𝒜 𝔭.1 𝔭.2 hu_nmem
  have hord_v : (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord (algebraMap A (FractionRing A) v) = 0 :=
    homPrimeValuation_ord_algebraMap_eq_zero_of_notMem 𝒜 𝔭.1 𝔭.2 hv_nmem
  dsimp only [demazureCoeff]
  rw [Valuation.ord_div _ (algebraMap_frac_ne_zero' hu0) (algebraMap_frac_ne_zero' hv0),
    hord_u, hord_v, sub_zero, Int.cast_zero, zero_div]

/-- The integral Demazure floor divisor `⌊ℓ • D_dem⌋` as a `TauCeti.Divisor`. -/
def demazureFloorDivisor [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) (ℓ : ℤ) : TauCeti.Divisor k (degreeZeroField 𝒜) :=
  ∑ P ∈ demazureSupport 𝒜 hdim hzero heff u v,
    Finsupp.single P ⌊(ℓ : ℚ) * demazureCoeff 𝒜 hdim hzero heff u v P⌋

/-- Coefficient of `demazureFloorDivisor` at every place `P` equals
`⌊(ℓ : ℚ) * demazureCoeff u v P⌋`. -/
@[simp]
theorem demazureFloorDivisor_coeff [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {u v : A} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (ℓ : ℤ)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) :
    (demazureFloorDivisor 𝒜 hdim hzero heff u v ℓ).coeff P =
      ⌊(ℓ : ℚ) * demazureCoeff 𝒜 hdim hzero heff u v P⌋ := by
  classical
  dsimp only [demazureFloorDivisor, TauCeti.AlgebraicGeometry.WeilDivisor.coeff]
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hP : P ∈ demazureSupport 𝒜 hdim hzero heff u v
  · rw [Finset.sum_eq_single P
        (fun Q _ hQP ↦ ite_eq_right (by rintro rfl; exact hQP rfl)) (fun h ↦ absurd hP h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun Q hQ ↦ ite_eq_right (by rintro rfl; exact hP hQ)),
      demazureCoeff_eq_zero_of_notMem 𝒜 hdim hzero heff hu0 hv0 hP, mul_zero, Int.floor_zero]

private lemma demazure_floor_cond_iff [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {u v : A} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (ℓ : ℕ) {x : degreeZeroField 𝒜} (hx : x ≠ 0)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) :
    -(demazureFloorDivisor 𝒜 hdim hzero heff u v (ℓ : ℤ)).coeff P ≤ P.ord x ↔
      0 ≤ (homPrimeValuation 𝒜
          ((homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P).1
          ((homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P).2).ord
        ((x : FractionRing A) *
          (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ ℓ) := by
  let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
  let w := homPrimeValuation 𝒜 𝔭.1 𝔭.2
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  have hxF : (x : FractionRing A) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hT0 : T ≠ 0 := div_ne_zero (algebraMap_frac_ne_zero' hu0) (algebraMap_frac_ne_zero' hv0)
  have hw_prod : w.ord ((x : FractionRing A) * T ^ ℓ) =
      P.ord x * (placeRamIndex 𝒜 hdim hzero heff P : ℤ) + (ℓ : ℤ) * w.ord T := by
    rw [Valuation.ord_mul w (w.ne_zero_iff.mpr hxF) (w.ne_zero_iff.mpr (pow_ne_zero ℓ hT0)),
      Valuation.ord_pow, homPrimeValuation_ord_eq_place_ord_mul 𝒜 hdim hzero heff P hx]
  have hepos : (0 : ℚ) < (placeRamIndex 𝒜 hdim hzero heff P : ℚ) :=
    Nat.cast_pos.mpr (placeRamIndex_pos 𝒜 hdim hzero heff P)
  rw [demazureFloorDivisor_coeff 𝒜 hdim hzero heff hu0 hv0 (ℓ : ℤ) P]
  dsimp only [demazureCoeff]
  have hprod_eq : (homPrimeValuation 𝒜
        ((homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P).1
        ((homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P).2).ord
      ((x : FractionRing A) *
        (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ ℓ) =
      P.ord x * (placeRamIndex 𝒜 hdim hzero heff P : ℤ) + (ℓ : ℤ) * w.ord T := hw_prod
  rw [hprod_eq, ← mul_div_assoc]
  have h_le : -⌊((ℓ : ℤ) : ℚ) * (w.ord T : ℚ) / (placeRamIndex 𝒜 hdim hzero heff P : ℚ)⌋ ≤
      P.ord x ↔
      ((-P.ord x : ℤ) : ℚ) ≤
        ((ℓ : ℤ) : ℚ) * (w.ord T : ℚ) / (placeRamIndex 𝒜 hdim hzero heff P : ℚ) := by
    rw [neg_le, Int.le_floor]
  change -⌊((ℓ : ℤ) : ℚ) * (w.ord T : ℚ) / (placeRamIndex 𝒜 hdim hzero heff P : ℚ)⌋ ≤
      P.ord x ↔ _
  rw [h_le, le_div_iff₀ hepos]
  have hℤ : (-P.ord x) * (placeRamIndex 𝒜 hdim hzero heff P : ℤ) ≤ (ℓ : ℤ) * w.ord T ↔
      0 ≤ P.ord x * (placeRamIndex 𝒜 hdim hzero heff P : ℤ) + (ℓ : ℤ) * w.ord T := by
    constructor <;> intro h <;> linarith
  have hQℤ : ((-P.ord x : ℤ) : ℚ) * (placeRamIndex 𝒜 hdim hzero heff P : ℚ) ≤
        ((ℓ : ℤ) : ℚ) * (w.ord T : ℚ) ↔
      (-P.ord x) * (placeRamIndex 𝒜 hdim hzero heff P : ℤ) ≤ (ℓ : ℤ) * w.ord T := by
    exact_mod_cast Iff.rfl
  exact hQℤ.trans hℤ

/-- **Demazure–Pinkham graded-piece correspondence**: for every `ℓ : ℕ`, multiplication by
`T^(-ℓ)` induces a canonical `k`-linear isomorphism
`𝒜 ℓ ≃ₗ[k] riemannRochSpace (demazureFloorDivisor 𝒜 ... u v ℓ)`. -/
def gradedPieceLinearEquivRiemannRochSpace [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {M : ℕ} {u v : A} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0) (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0)
    (ℓ : ℕ) :
    𝒜 ℓ ≃ₗ[k]
      TauCeti.riemannRochSpace (demazureFloorDivisor 𝒜 hdim hzero heff u v (ℓ : ℤ)) := by
  let K₀ := degreeZeroField 𝒜
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  have hT0 : T ≠ 0 := div_ne_zero (algebraMap_frac_ne_zero' hu0) (algebraMap_frac_ne_zero' hv0)
  let D := demazureFloorDivisor 𝒜 hdim hzero heff u v (ℓ : ℤ)
  have hmem_map : ∀ a : 𝒜 ℓ,
      (⟨algebraMap A (FractionRing A) a.1 / T ^ ℓ,
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 ℓ a.1).mp a.2⟩ : K₀) ∈
        TauCeti.riemannRochSpace D := fun a ↦ by
    let x : K₀ := ⟨algebraMap A (FractionRing A) a.1 / T ^ ℓ,
      (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 ℓ a.1).mp a.2⟩
    change x ∈ TauCeti.riemannRochSpace D
    rcases eq_or_ne x 0 with hx0 | hx
    · rw [hx0]; exact Submodule.zero_mem _
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hx]
    intro P
    rw [demazure_floor_cond_iff 𝒜 hdim hzero heff hu0 hv0 ℓ hx P]
    have hprod : (x : FractionRing A) * T ^ ℓ = algebraMap A (FractionRing A) a.1 := by
      change (algebraMap A (FractionRing A) a.1 / T ^ ℓ) * T ^ ℓ = _
      exact div_mul_cancel₀ _ (pow_ne_zero ℓ hT0)
    change 0 ≤ (homPrimeValuation 𝒜 _ _).ord ((x : FractionRing A) * T ^ ℓ)
    rw [hprod]
    exact homPrimeValuation_ord_algebraMap_nonneg 𝒜 _ _ a.1
  let φ : 𝒜 ℓ →ₗ[k] TauCeti.riemannRochSpace D :=
    { toFun := fun a ↦ ⟨⟨algebraMap A (FractionRing A) a.1 / T ^ ℓ,
          (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 ℓ a.1).mp a.2⟩, hmem_map a⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext; apply Subtype.ext
        change algebraMap A (FractionRing A) (a.1 + b.1) / T ^ ℓ =
          algebraMap A (FractionRing A) a.1 / T ^ ℓ + algebraMap A (FractionRing A) b.1 / T ^ ℓ
        rw [map_add, add_div]
      map_smul' := fun c a ↦ by
        apply Subtype.ext; apply Subtype.ext
        simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply k A (FractionRing A), mul_div_assoc]
        push_cast; rfl }
  refine LinearEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · have hval := congrArg (fun z : TauCeti.riemannRochSpace D ↦ (z.1 : FractionRing A)) hab
    change algebraMap A (FractionRing A) a.1 / T ^ ℓ =
      algebraMap A (FractionRing A) b.1 / T ^ ℓ at hval
    have hfrac : algebraMap A (FractionRing A) a.1 = algebraMap A (FractionRing A) b.1 :=
      (div_eq_div_iff (pow_ne_zero ℓ hT0) (pow_ne_zero ℓ hT0)).mp hval |> fun h ↦
        mul_right_cancel₀ (pow_ne_zero ℓ hT0) h
    exact Subtype.ext (IsFractionRing.injective A (FractionRing A) hfrac)
  · rcases eq_or_ne y.1 0 with hy0 | hy0
    · refine ⟨0, ?_⟩
      rw [map_zero]
      exact Subtype.ext hy0.symm
    obtain ⟨n, a₀, b₀, _, _, hb₀0, hy_frac⟩ := (mem_degreeZeroField_iff 𝒜 y.1.1).mp y.1.2
    have hord_all : ∀ P : TauCeti.Place k K₀,
        let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
        0 ≤ (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord ((y.1 : FractionRing A) * T ^ ℓ) := fun P ↦
      (demazure_floor_cond_iff 𝒜 hdim hzero heff hu0 hv0 ℓ hy0 P).mp
        ((TauCeti.mem_riemannRochSpace_iff_neg_le_ord hy0).mp y.2 P)
    have hmem_A : (y.1 : FractionRing A) * T ^ ℓ ∈
        Set.range (algebraMap A (FractionRing A)) := by
      have hprod_eq : (y.1 : FractionRing A) * T ^ ℓ =
          algebraMap A (FractionRing A) (a₀ * u ^ ℓ) /
            algebraMap A (FractionRing A) (b₀ * v ^ ℓ) := by
        rw [hy_frac, show T = algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
          from rfl, div_pow, map_mul, map_mul, map_pow, map_pow]
        field_simp [algebraMap_frac_ne_zero' hb₀0, algebraMap_frac_ne_zero' hv0]
      have hbv_deg : b₀ * v ^ ℓ ∈ 𝒜 (n + ℓ * M) := by
        have hvℓ : v ^ ℓ ∈ 𝒜 (ℓ * M) := by
          simpa only [smul_eq_mul] using SetLike.pow_mem_graded ℓ hv
        exact SetLike.mul_mem_graded ‹b₀ ∈ 𝒜 n› hvℓ
      have hbv0 : b₀ * v ^ ℓ ≠ 0 := mul_ne_zero hb₀0 (pow_ne_zero ℓ hv0)
      have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
      rw [hprod_eq, mem_range_algebraMap_iff_forall_homHeightOnePrime 𝒜 hbv_deg hbv0]
      intro 𝔭 h𝔭
      let P := homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff ⟨𝔭, h𝔭⟩
      have hsymm : (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P = ⟨𝔭, h𝔭⟩ :=
        (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm_apply_apply ⟨𝔭, h𝔭⟩
      have hyT0 : (y.1 : FractionRing A) * T ^ ℓ ≠ 0 :=
        mul_ne_zero (fun h ↦ hy0 (Subtype.ext h)) (pow_ne_zero ℓ hT0)
      have hordP := hord_all P
      rw [hsymm] at hordP
      rw [← hprod_eq]
      exact (homPrimeValuation_le_one_iff 𝒜 𝔭 h𝔭 _).mp
        ((homPrimeValuation_ord_nonneg_iff 𝒜 𝔭 h𝔭 hyT0).mp hordP)
    obtain ⟨a, ha_eq⟩ := hmem_A
    have ha_deg : a ∈ 𝒜 ℓ := by
      rw [mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 ℓ a, ha_eq,
        mul_div_cancel_right₀ _ (pow_ne_zero ℓ hT0)]
      exact y.1.2
    refine ⟨⟨a, ha_deg⟩, Subtype.ext (Subtype.ext ?_)⟩
    change algebraMap A (FractionRing A) a / T ^ ℓ = (y.1 : FractionRing A)
    rw [ha_eq, mul_div_cancel_right₀ _ (pow_ne_zero ℓ hT0)]

end DemazureDivisor

section DegreePositivityAndRiemannRoch

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- Common denominator `M_dem = ∏ P ∈ demazureSupport, placeRamIndex P` clearing all denominators
of the Demazure `ℚ`-divisor. -/
def demazurePeriod [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) : ℕ :=
  ∏ P ∈ demazureSupport 𝒜 hdim hzero heff u v, placeRamIndex 𝒜 hdim hzero heff P

/-- The common denominator `demazurePeriod` is strictly positive. -/
theorem demazurePeriod_pos [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) :
    0 < demazurePeriod 𝒜 hdim hzero heff u v :=
  Finset.prod_pos fun P _ ↦ placeRamIndex_pos 𝒜 hdim hzero heff P

private lemma exists_int_demazurePeriod_mul_demazureCoeff [Algebra.FiniteType k A]
    [IsIntegrallyClosed A] (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) {P : TauCeti.Place k (degreeZeroField 𝒜)}
    (hP : P ∈ demazureSupport 𝒜 hdim hzero heff u v) :
    ∃ z : ℤ,
      (demazurePeriod 𝒜 hdim hzero heff u v : ℚ) *
        demazureCoeff 𝒜 hdim hzero heff u v P = z := by
  let M_dem := demazurePeriod 𝒜 hdim hzero heff u v
  let 𝔭 := (homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff).symm P
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  let eP := placeRamIndex 𝒜 hdim hzero heff P
  have heP_dvd : eP ∣ M_dem := Finset.dvd_prod_of_mem _ hP
  obtain ⟨q, hq⟩ := heP_dvd
  have heP_ne : (eP : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (placeRamIndex_pos 𝒜 hdim hzero heff P).ne'
  refine ⟨(q : ℤ) * (homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord T, ?_⟩
  dsimp only [demazureCoeff]
  have hM_eq : (M_dem : ℚ) = (eP : ℚ) * (q : ℚ) := by exact_mod_cast hq
  change (M_dem : ℚ) *
      ((((homPrimeValuation 𝒜 𝔭.1 𝔭.2).ord T : ℤ) : ℚ) / (eP : ℚ)) = _
  rw [hM_eq]
  push_cast
  field_simp [heP_ne]

private lemma demazureFloorDivisor_mul_period [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {u v : A} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (d : ℕ) :
    demazureFloorDivisor 𝒜 hdim hzero heff u v
        ((d * demazurePeriod 𝒜 hdim hzero heff u v : ℕ) : ℤ) =
      d • demazureFloorDivisor 𝒜 hdim hzero heff u v
        (demazurePeriod 𝒜 hdim hzero heff u v : ℤ) := by
  let M_dem := demazurePeriod 𝒜 hdim hzero heff u v
  ext P
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul,
    demazureFloorDivisor_coeff 𝒜 hdim hzero heff hu0 hv0 _ P,
    demazureFloorDivisor_coeff 𝒜 hdim hzero heff hu0 hv0 _ P]
  by_cases hP : P ∈ demazureSupport 𝒜 hdim hzero heff u v
  · obtain ⟨z, hz⟩ := exists_int_demazurePeriod_mul_demazureCoeff 𝒜 hdim hzero heff u v hP
    have h1' : ((M_dem : ℤ) : ℚ) * demazureCoeff 𝒜 hdim hzero heff u v P = (z : ℚ) := by
      simpa only [Int.cast_natCast] using hz
    have h2 : (((d * M_dem : ℕ) : ℤ) : ℚ) * demazureCoeff 𝒜 hdim hzero heff u v P =
        ((d : ℤ) * z : ℤ) := by
      have hm : (((d * M_dem : ℕ) : ℤ) : ℚ) = (d : ℚ) * (M_dem : ℚ) := by push_cast; ring
      rw [hm, mul_assoc, hz]
      push_cast; ring
    rw [h1', h2, Int.floor_intCast, Int.floor_intCast]
  · rw [demazureCoeff_eq_zero_of_notMem 𝒜 hdim hzero heff hu0 hv0 hP, mul_zero, mul_zero,
      Int.floor_zero, mul_zero]

/-- Positivity of the Demazure divisor degree: for `M_dem = demazurePeriod`,
`0 < Divisor.degree (demazureFloorDivisor ... M_dem)`. -/
theorem demazureFloorDivisor_degree_pos [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {M : ℕ} {u v : A} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0) (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0) :
    0 < TauCeti.Divisor.degree
      (demazureFloorDivisor 𝒜 hdim hzero heff u v (demazurePeriod 𝒜 hdim hzero heff u v : ℤ)) := by
  let K₀ := degreeZeroField 𝒜
  have hK₀ : TauCeti.IsFunctionField k K₀ := isFunctionField_degreeZeroField 𝒜 hdim hzero heff
  have hex : IsIntegrallyClosedIn k K₀ := isIntegrallyClosedIn_degreeZeroField 𝒜 hzero heff
  let M_dem := demazurePeriod 𝒜 hdim hzero heff u v
  have hM_pos : 0 < M_dem := demazurePeriod_pos 𝒜 hdim hzero heff u v
  let D₁ := demazureFloorDivisor 𝒜 hdim hzero heff u v (M_dem : ℤ)
  obtain ⟨z, hz_trans⟩ := hK₀.exists_transcendental
  obtain ⟨d, a, b, ha, hb, hb0, hz_eq⟩ := (mem_degreeZeroField_iff 𝒜 z.1).mp z.2
  have hd_pos : 0 < d := by
    by_contra! hd0
    have hd : d = 0 := Nat.le_zero.mp hd0
    subst hd
    rw [hzero, Submodule.mem_span_singleton] at ha hb
    obtain ⟨ca, rfl⟩ := ha
    obtain ⟨cb, hcb⟩ := hb
    have hcb0 : cb ≠ 0 := fun h ↦ hb0 (by rw [← hcb, h, zero_smul])
    have hz_const : z = algebraMap k K₀ (ca / cb) := by
      apply Subtype.ext
      rw [hz_eq, ← hcb, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        ← IsScalarTower.algebraMap_apply k A (FractionRing A),
        ← IsScalarTower.algebraMap_apply k A (FractionRing A), ← map_div₀]
      rfl
    exact hz_trans (hz_const ▸ isAlgebraic_algebraMap _)
  let eqv := gradedPieceLinearEquivRiemannRochSpace 𝒜 hdim hzero heff hu hu0 hv hv0 (d * M_dem)
  have hdiv_eq : demazureFloorDivisor 𝒜 hdim hzero heff u v ((d * M_dem : ℕ) : ℤ) = d • D₁ :=
    demazureFloorDivisor_mul_period 𝒜 hdim hzero heff hu0 hv0 d
  let bM : A := b ^ M_dem
  have hbM_deg : bM ∈ 𝒜 (d * M_dem) := by
    rw [mul_comm]; simpa only [smul_eq_mul] using SetLike.pow_mem_graded M_dem hb
  let abM : A := a * b ^ (M_dem - 1)
  have habM_deg : abM ∈ 𝒜 (d * M_dem) := by
    have hpow : b ^ (M_dem - 1) ∈ 𝒜 ((M_dem - 1) * d) := by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded (M_dem - 1) hb
    have hsum_deg : d + (M_dem - 1) * d = d * M_dem := by
      calc d + (M_dem - 1) * d = 1 * d + (M_dem - 1) * d := by rw [one_mul]
        _ = (1 + (M_dem - 1)) * d := (add_mul _ _ _).symm
        _ = M_dem * d := by rw [Nat.add_sub_cancel' hM_pos]
        _ = d * M_dem := mul_comm _ _
    exact hsum_deg ▸ SetLike.mul_mem_graded ha hpow
  have hli : LinearIndependent k ![ (⟨bM, hbM_deg⟩ : 𝒜 (d * M_dem)), ⟨abM, habM_deg⟩ ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hA_sum : c 0 • bM + c 1 • abM = 0 := by
      rw [Fin.sum_univ_two] at hc
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
        SetLike.val_smul, ZeroMemClass.coe_zero] using congrArg Subtype.val hc
    have hA' : algebraMap k A (c 0) * b ^ M_dem +
        algebraMap k A (c 1) * (a * b ^ (M_dem - 1)) = 0 := by
      simpa only [Algebra.smul_def, bM, abM] using hA_sum
    have hK : algebraMap k K₀ (c 0) + algebraMap k K₀ (c 1) * z = 0 := by
      apply Subtype.ext
      have hbK0 : algebraMap A (FractionRing A) b ≠ 0 := algebraMap_frac_ne_zero' hb0
      have hA_frac := congrArg (algebraMap A (FractionRing A)) hA'
      rw [map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_zero,
        ← IsScalarTower.algebraMap_apply k A (FractionRing A),
        ← IsScalarTower.algebraMap_apply k A (FractionRing A)] at hA_frac
      have hbm1 : algebraMap A (FractionRing A) b ^ (M_dem - 1) ≠ 0 := pow_ne_zero _ hbK0
      have hmul : algebraMap k (FractionRing A) (c 0) * algebraMap A (FractionRing A) b +
          algebraMap k (FractionRing A) (c 1) * algebraMap A (FractionRing A) a = 0 := by
        apply mul_right_cancel₀ hbm1
        rw [zero_mul, add_mul, mul_assoc, mul_assoc, ← pow_succ',
          Nat.sub_add_cancel hM_pos, ← map_pow]
        simpa only [← map_pow, ← mul_assoc] using hA_frac
      change (algebraMap k K₀ (c 0) : FractionRing A) +
          (algebraMap k K₀ (c 1) : FractionRing A) * z.1 = 0
      rw [hz_eq, show (algebraMap k K₀ (c 0) : FractionRing A) = algebraMap k (FractionRing A) (c 0)
          from rfl,
        show (algebraMap k K₀ (c 1) : FractionRing A) = algebraMap k (FractionRing A) (c 1)
          from rfl]
      apply mul_right_cancel₀ hbK0
      rw [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hbK0]
      exact hmul
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hz_alg : IsAlgebraic k z := by
        have hzeq : z = algebraMap k K₀ (-(c 0) / c 1) := by
          rw [map_div₀, map_neg]
          apply eq_div_of_mul_eq (mt (FaithfulSMul.algebraMap_eq_zero_iff k K₀).mp h1)
          linear_combination hK
        exact hzeq ▸ isAlgebraic_algebraMap _
      exact hz_trans hz_alg
    have hc0 : c 0 = 0 := by
      rw [hc1, map_zero, zero_mul, add_zero] at hK
      exact (FaithfulSMul.algebraMap_eq_zero_iff k K₀).mp hK
    intro i
    fin_cases i <;> assumption
  have : FiniteDimensional k (TauCeti.riemannRochSpace
      (demazureFloorDivisor 𝒜 hdim hzero heff u v ((d * M_dem : ℕ) : ℤ))) :=
    TauCeti.finiteDimensional_riemannRochSpace hK₀ _
  have : Module.Finite k (𝒜 (d * M_dem)) := Module.Finite.equiv eqv.symm
  have h2_le_A : 2 ≤ Module.finrank k (𝒜 (d * M_dem)) := by
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  have h2_le_dim : 2 ≤ TauCeti.Divisor.dim (d • D₁) := by
    have hrank_eq : Module.finrank k (𝒜 (d * M_dem)) = TauCeti.Divisor.dim (d • D₁) := by
      rw [TauCeti.Divisor.dim_def, ← hdiv_eq]
      exact eqv.finrank_eq
    omega
  by_contra! hle
  rcases lt_or_eq_of_le hle with hlt | heq0
  · have hd_lt : TauCeti.Divisor.degree (d • D₁) < 0 := by
      rw [map_nsmul, nsmul_eq_mul]
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hd_pos) hlt
    have h0 := TauCeti.Divisor.dim_eq_zero_of_degree_neg hK₀ hd_lt
    omega
  · have hd_eq0 : TauCeti.Divisor.degree (d • D₁) = 0 := by
      rw [map_nsmul, nsmul_eq_mul, heq0, mul_zero]
    rcases TauCeti.Divisor.dim_eq_zero_or_one_of_degree_eq_zero hK₀ hex hd_eq0 with h0 | h1 <;>
      omega

/-- Exact Riemann–Roch dimension `ℓ(D) = (deg D + 1).toNat` for every divisor `D` on a genus-`0`
function field with exact constant field `k`. -/
theorem dim_eq_degree_add_one_toNat_of_genus_zero {k₀ F : Type*} [Field k₀] [Field F] [Algebra k₀ F]
    (hF : TauCeti.IsFunctionField k₀ F) (hex : IsIntegrallyClosedIn k₀ F)
    (hg : TauCeti.genus k₀ F = 0) (D : TauCeti.Divisor k₀ F) :
    TauCeti.Divisor.dim D = (TauCeti.Divisor.degree D + 1).toNat := by
  by_cases hneg : TauCeti.Divisor.degree D < 0
  · rw [TauCeti.Divisor.dim_eq_zero_of_degree_neg hF hneg]
    omega
  · have hnn : 0 ≤ TauCeti.Divisor.degree D := not_lt.mp hneg
    have hlow := TauCeti.Divisor.degree_add_one_sub_genus_le_dim hF D
    rw [hg, Nat.cast_zero, sub_zero] at hlow
    have hpos : 1 ≤ TauCeti.Divisor.dim D := by omega
    have hne : TauCeti.riemannRochSpace D ≠ ⊥ :=
      (TauCeti.Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp hpos
    have hhigh := TauCeti.Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hne
    rw [TauCeti.isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex] at hhigh
    omega

section AlgebraicallyClosed

variable [IsAlgClosed k]

/-- Integer ceiling part `⌈D_dem(P)⌉` at a place `P`. -/
def demazureIntCoeff [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) (P : TauCeti.Place k (degreeZeroField 𝒜)) : ℤ :=
  ⌈demazureCoeff 𝒜 hdim hzero heff u v P⌉

/-- Fractional part `⌈D_dem(P)⌉ - D_dem(P) ∈ [0, 1)` at a place `P`. -/
def demazureFracPart [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) (P : TauCeti.Place k (degreeZeroField 𝒜)) : ℚ :=
  (demazureIntCoeff 𝒜 hdim hzero heff u v P : ℚ) - demazureCoeff 𝒜 hdim hzero heff u v P

omit [IsAlgClosed k] in
/-- Clearing denominators with `demazurePeriod` turns `demazureFracPart` into an integer at every
place `P ∈ demazureSupport`. -/
theorem exists_int_demazurePeriod_mul_demazureFracPart [Algebra.FiniteType k A]
    [IsIntegrallyClosed A] (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) {P : TauCeti.Place k (degreeZeroField 𝒜)}
    (hP : P ∈ demazureSupport 𝒜 hdim hzero heff u v) :
    ∃ z : ℤ,
      (demazurePeriod 𝒜 hdim hzero heff u v : ℚ) *
        demazureFracPart 𝒜 hdim hzero heff u v P = z := by
  obtain ⟨z, hz⟩ := exists_int_demazurePeriod_mul_demazureCoeff 𝒜 hdim hzero heff u v hP
  refine ⟨(demazurePeriod 𝒜 hdim hzero heff u v : ℤ) *
      demazureIntCoeff 𝒜 hdim hzero heff u v P - z, ?_⟩
  dsimp only [demazureFracPart]
  rw [mul_sub, hz]
  push_cast
  ring

/-- Total integer degree `∑_{P ∈ supp} ⌈D_dem(P)⌉` of the Demazure divisor. -/
def demazureIntDeg [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) : ℤ :=
  ∑ P ∈ demazureSupport 𝒜 hdim hzero heff u v, demazureIntCoeff 𝒜 hdim hzero heff u v P

/-- Closed-form degree of `demazureFloorDivisor ℓ` over an algebraically closed field `k`:
`deg ⌊ℓ • D_dem⌋ = ℓ * demazureIntDeg - ∑ P ∈ demazureSupport, ⌈ℓ * demazureFracPart P⌉`. -/
theorem demazureFloorDivisor_degree_formula [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (u v : A) (ℓ : ℤ) :
    TauCeti.Divisor.degree (demazureFloorDivisor 𝒜 hdim hzero heff u v ℓ) =
      ℓ * demazureIntDeg 𝒜 hdim hzero heff u v -
        ∑ P ∈ demazureSupport 𝒜 hdim hzero heff u v,
          ⌈(ℓ : ℚ) * demazureFracPart 𝒜 hdim hzero heff u v P⌉ := by
  have hK₀ : TauCeti.IsFunctionField k (degreeZeroField 𝒜) :=
    isFunctionField_degreeZeroField 𝒜 hdim hzero heff
  dsimp only [demazureFloorDivisor, demazureIntDeg]
  rw [map_sum]
  simp only [TauCeti.Divisor.degree_single,
    TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hK₀, Nat.cast_one, mul_one]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hdecomp : (ℓ : ℚ) * demazureCoeff 𝒜 hdim hzero heff u v P =
      -((ℓ : ℚ) * demazureFracPart 𝒜 hdim hzero heff u v P) +
        ((ℓ * demazureIntCoeff 𝒜 hdim hzero heff u v P : ℤ) : ℚ) := by
    dsimp only [demazureFracPart]
    push_cast; ring
  rw [hdecomp, Int.floor_add_intCast, Int.floor_neg]
  ring

/-- **Large-degree Pinkham–Riemann–Roch formula**: over an algebraically closed field `k`, for
all sufficiently large `ℓ : ℕ`,
`finrank k (𝒜 ℓ) = 1 - g_{K₀} + ℓ * demazureIntDeg - ∑ P, ⌈ℓ * demazureFracPart P⌉`. -/
theorem finrank_gradedPiece_eq_riemannRoch_large [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {M : ℕ} {u v : A} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0) (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0) :
    ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ →
      (Module.finrank k (𝒜 ℓ) : ℤ) =
        1 - (TauCeti.genus k (degreeZeroField 𝒜) : ℤ) +
          (ℓ : ℤ) * demazureIntDeg 𝒜 hdim hzero heff u v -
          ∑ P ∈ demazureSupport 𝒜 hdim hzero heff u v,
            ⌈((ℓ : ℤ) : ℚ) * demazureFracPart 𝒜 hdim hzero heff u v P⌉ := by
  let K₀ := degreeZeroField 𝒜
  have hK₀ : TauCeti.IsFunctionField k K₀ := isFunctionField_degreeZeroField 𝒜 hdim hzero heff
  have hex : IsIntegrallyClosedIn k K₀ := isIntegrallyClosedIn_degreeZeroField 𝒜 hzero heff
  obtain ⟨c_rr, hc_rr⟩ := TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus hK₀ hex
  let M_dem := demazurePeriod 𝒜 hdim hzero heff u v
  have hM_pos : 0 < M_dem := demazurePeriod_pos 𝒜 hdim hzero heff u v
  let D₁ := demazureFloorDivisor 𝒜 hdim hzero heff u v (M_dem : ℤ)
  have hD₁_pos : 0 < TauCeti.Divisor.degree D₁ :=
    demazureFloorDivisor_degree_pos 𝒜 hdim hzero heff hu hu0 hv hv0
  have hdeg_lin : ∀ ℓ : ℕ,
      (((ℓ : ℤ) : ℚ) * (TauCeti.Divisor.degree D₁ : ℚ)) / (M_dem : ℚ) -
          (demazureSupport 𝒜 hdim hzero heff u v).card ≤
        TauCeti.Divisor.degree (demazureFloorDivisor 𝒜 hdim hzero heff u v (ℓ : ℤ)) := fun ℓ ↦ by
    have hsumD₁ : (TauCeti.Divisor.degree D₁ : ℚ) =
        (M_dem : ℚ) * ∑ P ∈ demazureSupport 𝒜 hdim hzero heff u v,
          demazureCoeff 𝒜 hdim hzero heff u v P := by
      dsimp only [D₁, demazureFloorDivisor]
      rw [map_sum]
      simp only [TauCeti.Divisor.degree_single,
        TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hK₀, Nat.cast_one, mul_one]
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      obtain ⟨z, hz⟩ := exists_int_demazurePeriod_mul_demazureCoeff 𝒜 hdim hzero heff u v hP
      change (⌊(M_dem : ℚ) * demazureCoeff 𝒜 hdim hzero heff u v P⌋ : ℚ) = _
      rw [hz, Int.floor_intCast]
    have hM_ne : (M_dem : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hsum_eq :
        (((ℓ : ℤ) : ℚ) * (TauCeti.Divisor.degree D₁ : ℚ)) / (M_dem : ℚ) =
          ∑ P ∈ demazureSupport 𝒜 hdim hzero heff u v,
            ((ℓ : ℤ) : ℚ) * demazureCoeff 𝒜 hdim hzero heff u v P := by
      rw [hsumD₁, mul_left_comm, mul_div_cancel_left₀ _ hM_ne, Finset.mul_sum]
    rw [hsum_eq]
    dsimp only [demazureFloorDivisor]
    rw [map_sum]
    simp only [TauCeti.Divisor.degree_single,
      TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hK₀, Nat.cast_one, mul_one,
      Int.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun P _ ↦ (Int.sub_one_lt_floor _).le
  let C_rr : ℤ := max c_rr 0 + (demazureSupport 𝒜 hdim hzero heff u v).card
  let L₀ : ℕ := (C_rr * (M_dem : ℤ)).toNat
  refine ⟨L₀, fun ℓ hℓ ↦ ?_⟩
  have hdeg_ge : c_rr ≤
      TauCeti.Divisor.degree (demazureFloorDivisor 𝒜 hdim hzero heff u v (ℓ : ℤ)) := by
    have hQ := hdeg_lin ℓ
    have hM_posQ : (0 : ℚ) < (M_dem : ℚ) := Nat.cast_pos.mpr hM_pos
    have hD1_ge1 : (1 : ℚ) ≤ (TauCeti.Divisor.degree D₁ : ℚ) := by exact_mod_cast hD₁_pos
    have hC_nn : 0 ≤ C_rr := by omega
    have hℓ_ge : (C_rr : ℚ) * (M_dem : ℚ) ≤ ((ℓ : ℤ) : ℚ) := by
      have h1 : C_rr * (M_dem : ℤ) ≤ (ℓ : ℤ) := by
        have := Int.ofNat_le.mpr hℓ
        have hCM : C_rr * (M_dem : ℤ) ≥ 0 := mul_nonneg hC_nn (Int.natCast_nonneg M_dem)
        omega
      exact_mod_cast h1
    have hstep1 :
        (C_rr : ℚ) ≤ ((ℓ : ℤ) : ℚ) * (TauCeti.Divisor.degree D₁ : ℚ) / (M_dem : ℚ) := by
      rw [le_div_iff₀ hM_posQ]
      calc (C_rr : ℚ) * (M_dem : ℚ) ≤ ((ℓ : ℤ) : ℚ) := hℓ_ge
        _ = ((ℓ : ℤ) : ℚ) * 1 := (mul_one _).symm
        _ ≤ ((ℓ : ℤ) : ℚ) * (TauCeti.Divisor.degree D₁ : ℚ) :=
            mul_le_mul_of_nonneg_left hD1_ge1 (by positivity)
    have hQ' : (c_rr : ℚ) ≤
        (TauCeti.Divisor.degree (demazureFloorDivisor 𝒜 hdim hzero heff u v (ℓ : ℤ)) : ℚ) := by
      have hc :
          (c_rr : ℚ) ≤ (C_rr : ℚ) - ((demazureSupport 𝒜 hdim hzero heff u v).card : ℚ) := by
        have : c_rr ≤ C_rr - (demazureSupport 𝒜 hdim hzero heff u v).card := by omega
        exact_mod_cast this
      linarith
    exact_mod_cast hQ'
  have hrr := hc_rr (demazureFloorDivisor 𝒜 hdim hzero heff u v (ℓ : ℤ)) hdeg_ge
  have hfin_eq : Module.finrank k (𝒜 ℓ) =
      TauCeti.Divisor.dim (demazureFloorDivisor 𝒜 hdim hzero heff u v (ℓ : ℤ)) := by
    rw [TauCeti.Divisor.dim_def]
    exact (gradedPieceLinearEquivRiemannRochSpace 𝒜 hdim hzero heff hu hu0 hv hv0 ℓ).finrank_eq
  rw [hfin_eq, hrr, demazureFloorDivisor_degree_formula]
  ring

end AlgebraicallyClosed

end DegreePositivityAndRiemannRoch

end

end AlgebraicGeometry.GradedSurfaceCurve
