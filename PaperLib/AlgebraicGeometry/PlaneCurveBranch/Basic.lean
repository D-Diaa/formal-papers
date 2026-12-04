module

public import PaperLib.Analysis.Analytic.GermRing
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.RamificationInertia.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Finite
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-!
# Complex Analytic Curve Branches and the Projection Formula

Local `ℂ`-algebras with residue field `ℂ` (`IsComplexResidueLocal`), analytic curve branches via
primitive parametrizations into `TauCeti.analyticGerms ℂ (0 : ℂ)` (`AnalyticBranch`),
reparametrization-invariant intersection multiplicities and value semigroups, finite-codimension
conductor and integral normalization properties, and the discrete-valuation projection formula along
local homomorphisms.

## Main declarations

* `AlgebraicGeometry.IsComplexResidueLocal`, `AlgebraicGeometry.residueℂEquiv`,
  `AlgebraicGeometry.localEval`, `AlgebraicGeometry.ker_localEval_eq_maximalIdeal`,
  `AlgebraicGeometry.isUnit_iff_localEval_ne_zero`,
  `AlgebraicGeometry.isLocalHom_of_localEval`: local `ℂ`-algebras whose residue field is `ℂ`,
  canonical evaluation to `ℂ`, automatic unit reflection, and instances on
  `TauCeti.analyticGerms ℂ a`, `PowerSeries ℂ`, and `MvPowerSeries ι ℂ`.
* `AlgebraicGeometry.AnalyticBranch`, `AlgebraicGeometry.AnalyticBranch.isLocalHom_param`,
  `AlgebraicGeometry.AnalyticBranch.branchPrime`, `AlgebraicGeometry.AnalyticBranch.interMult`,
  `AlgebraicGeometry.AnalyticBranch.natInterMult`,
  `AlgebraicGeometry.AnalyticBranch.valueSemigroup`: analytic curve branches on `A`, their prime
  kernels, `ℕ∞`- and `ℕ`-valued intersection multiplicities, and value semigroups.
* `AlgebraicGeometry.AnalyticBranch.isNumericalSemigroup_valueSemigroup`,
  `AlgebraicGeometry.AnalyticBranch.exists_uniformizer_pow_le_range`,
  `AlgebraicGeometry.AnalyticBranch.moduleFinite_over_range`,
  `AlgebraicGeometry.AnalyticBranch.isIntegral_over_range`,
  `AlgebraicGeometry.AnalyticBranch.isFractionRing_range`,
  `AlgebraicGeometry.AnalyticBranch.reparam`: finiteness of the gap set, conductor bound,
  integrality and birationality of the normalization, and reparametrization invariance.
* `AlgebraicGeometry.inducedDVRHom`, `AlgebraicGeometry.branchDirectImageDegree`,
  `AlgebraicGeometry.branchDirectImageDegree_pos`,
  `AlgebraicGeometry.branchDirectImageDegree_eq_finrank`,
  `AlgebraicGeometry.interMult_pullback_eq_mul`,
  `AlgebraicGeometry.divisorInterMult`, `AlgebraicGeometry.branchDivisorPushforward`,
  `AlgebraicGeometry.divisorInterMult_pullback_eq_pushforward`: canonical DVR lift via integral
  closedness, direct image ramification degree, the projection formula, and `WeilDivisor`
  `Finsupp` linear extensions.
* `AlgebraicGeometry.coordBranchX`, `AlgebraicGeometry.coordBranchY`,
  `AlgebraicGeometry.coordBranchX_ne_coordBranchY`,
  `AlgebraicGeometry.interMult_coordBranchX_planeCoordGerm`,
  `AlgebraicGeometry.valueSemigroup_coordBranchX`: concrete coordinate axis branches on
  `TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)`.
-/

@[expose] public section

open Filter Function IsLocalRing TauCeti TauCeti.analyticGerms
open scoped TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section ComplexResidueLocal

/-- A local `ℂ`-algebra `(A, 𝔪_A)` has residue field `ℂ` if the structure map
`ℂ →+* IsLocalRing.ResidueField A` is surjective (hence bijective). -/
class IsComplexResidueLocal (A : Type*) [CommRing A] [IsLocalRing A] [Algebra ℂ A] : Prop where
  /-- The canonical map `ℂ →+* IsLocalRing.ResidueField A` is surjective. -/
  surjective_residueMap : Function.Surjective (algebraMap ℂ (IsLocalRing.ResidueField A))

section BasicResidueAPI

variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra ℂ A]

/-- Unfolding characterization of `IsComplexResidueLocal`. -/
theorem isComplexResidueLocal_def :
    IsComplexResidueLocal A ↔
      Function.Surjective (algebraMap ℂ (IsLocalRing.ResidueField A)) :=
  ⟨fun h ↦ h.surjective_residueMap, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsComplexResidueLocal` by surjectivity of the residue structure map. -/
@[simp, grind =]
theorem isComplexResidueLocal_iff :
    IsComplexResidueLocal A ↔
      Function.Surjective (algebraMap ℂ (IsLocalRing.ResidueField A)) :=
  isComplexResidueLocal_def A

variable [IsComplexResidueLocal A]

/-- In a `IsComplexResidueLocal` algebra, `ℂ →+* ResidueField A` is bijective. -/
theorem bijective_residueMap :
    Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField A)) :=
  ⟨RingHom.injective _, IsComplexResidueLocal.surjective_residueMap⟩

/-- Canonical `ℂ`-algebra isomorphism `IsLocalRing.ResidueField A ≃ₐ[ℂ] ℂ`. -/
noncomputable def residueℂEquiv : IsLocalRing.ResidueField A ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ (IsLocalRing.ResidueField A))
    (bijective_residueMap A)).symm

/-- Definitional unfolding of `residueℂEquiv`. -/
theorem residueℂEquiv_def :
    residueℂEquiv A =
      (AlgEquiv.ofBijective (Algebra.ofId ℂ (IsLocalRing.ResidueField A))
        (bijective_residueMap A)).symm :=
  rfl

/-- `residueℂEquiv A` maps `algebraMap ℂ _ c` back to `c` via its inverse. -/
@[simp, grind =]
theorem residueℂEquiv_symm_apply (c : ℂ) :
    (residueℂEquiv A).symm c = algebraMap ℂ (IsLocalRing.ResidueField A) c :=
  rfl

/-- The canonical evaluation homomorphism `ev_A : A →ₐ[ℂ] ℂ` factoring through `residueℂEquiv A`. -/
noncomputable def localEval : A →ₐ[ℂ] ℂ :=
  (residueℂEquiv A).toAlgHom.comp (IsScalarTower.toAlgHom ℂ A (IsLocalRing.ResidueField A))

/-- Definitional unfolding of `localEval`. -/
theorem localEval_def :
    localEval A =
      (residueℂEquiv A).toAlgHom.comp (IsScalarTower.toAlgHom ℂ A (IsLocalRing.ResidueField A)) :=
  rfl

/-- `residueℂEquiv A` sends the residue of `a` to `localEval A a`. -/
@[simp, grind =]
theorem residueℂEquiv_residue (a : A) :
    residueℂEquiv A (IsLocalRing.residue A a) = localEval A a :=
  rfl

/-- `localEval A` acts as the identity on scalar constants `algebraMap ℂ A c`. -/
@[grind =]
theorem localEval_algebraMap (c : ℂ) : localEval A (algebraMap ℂ A c) = c :=
  (localEval A).commutes c

/-- Base-point evaluation `localEval A : A →ₐ[ℂ] ℂ` is surjective. -/
theorem localEval_surjective : Function.Surjective (localEval A) :=
  fun c ↦ ⟨algebraMap ℂ A c, localEval_algebraMap A c⟩

/-- The kernel of `localEval A` equals the unique maximal ideal of `A`. -/
theorem ker_localEval_eq_maximalIdeal :
    RingHom.ker (localEval A).toRingHom = IsLocalRing.maximalIdeal A := by
  ext a
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← residueℂEquiv_residue A a,
    map_eq_zero_iff (residueℂEquiv A) (residueℂEquiv A).injective, IsLocalRing.residue_eq_zero_iff]

variable {A}

/-- An element of `A` lies in the maximal ideal iff its `localEval` vanishes. -/
@[grind =]
theorem mem_maximalIdeal_iff_localEval_eq_zero {a : A} :
    a ∈ IsLocalRing.maximalIdeal A ↔ localEval A a = 0 := by
  rw [← ker_localEval_eq_maximalIdeal A, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- An element of a `IsComplexResidueLocal` algebra `A` is a unit iff `localEval A a ≠ 0`. -/
@[simp, grind =]
theorem isUnit_iff_localEval_ne_zero {a : A} : IsUnit a ↔ localEval A a ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, mem_maximalIdeal_iff_localEval_eq_zero]

end BasicResidueAPI

/-- Any `ℂ`-algebra homomorphism from a local `ℂ`-algebra into a `IsComplexResidueLocal` algebra
automatically reflects units (`IsLocalHom`). -/
theorem isLocalHom_of_localEval {B A : Type*} [CommRing B] [IsLocalRing B] [Algebra ℂ B]
    [CommRing A] [IsLocalRing A] [Algebra ℂ A] [IsComplexResidueLocal A] (φ : B →ₐ[ℂ] A) :
    IsLocalHom φ.toRingHom where
  map_nonunit b hφ := by
    by_contra hnb
    have hc : localEval A (φ b) ≠ 0 := isUnit_iff_localEval_ne_zero.1 hφ
    have himg : IsUnit (φ (b - algebraMap ℂ B (localEval A (φ b)))) :=
      (TauCeti.isUnit_sub_of_not_isUnit_of_isUnit hnb ((Ne.isUnit hc).map (algebraMap ℂ B))).map
        φ.toRingHom
    rw [map_sub, AlgHom.commutes, isUnit_iff_localEval_ne_zero, map_sub, localEval_algebraMap,
      sub_self] at himg
    exact himg rfl

/-- Any `ℂ`-algebra homomorphism between `IsComplexResidueLocal` algebras commutes with
`localEval`. -/
@[simp, grind =]
theorem localEval_map {B A : Type*} [CommRing B] [IsLocalRing B] [Algebra ℂ B]
    [IsComplexResidueLocal B] [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    [IsComplexResidueLocal A] (φ : B →ₐ[ℂ] A) (b : B) :
    localEval A (φ b) = localEval B b := by
  have : IsLocalHom φ.toRingHom := isLocalHom_of_localEval φ
  have hmem : b - algebraMap ℂ B (localEval B b) ∈ IsLocalRing.maximalIdeal B := by
    rw [mem_maximalIdeal_iff_localEval_eq_zero, map_sub, localEval_algebraMap, sub_self]
  have hn : ¬ IsUnit (φ (b - algebraMap ℂ B (localEval B b))) :=
    fun h ↦ (IsLocalRing.mem_maximalIdeal _).1 hmem (isUnit_of_map_unit φ.toRingHom _ h)
  rw [map_sub, AlgHom.commutes, isUnit_iff_localEval_ne_zero, not_not, map_sub,
    localEval_algebraMap, sub_eq_zero] at hn
  exact hn

/-- Complex analytic germs at any point `a` of a complex normed space have residue field `ℂ`. -/
instance instIsComplexResidueLocalAnalyticGerms {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (a : E) :
    IsComplexResidueLocal (analyticGerms ℂ a) where
  surjective_residueMap y := by
    refine ⟨residueFieldAlgEquiv (𝕜 := ℂ) a y, ?_⟩
    have hc := (residueFieldAlgEquiv (𝕜 := ℂ) a).symm.commutes (residueFieldAlgEquiv (𝕜 := ℂ) a y)
    rw [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.symm_apply_apply] at hc
    exact hc.symm

/-- Multivariate formal power series `MvPowerSeries ι ℂ` have residue field `ℂ`. -/
instance instIsComplexResidueLocalMvPowerSeries (ι : Type*) :
    IsComplexResidueLocal (MvPowerSeries ι ℂ) where
  surjective_residueMap y := by
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective y
    refine ⟨MvPowerSeries.constantCoeff f, ?_⟩
    rw [IsScalarTower.algebraMap_apply ℂ (MvPowerSeries ι ℂ),
      IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      MvPowerSeries.isUnit_iff_constantCoeff, map_sub, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact not_isUnit_zero

/-- Univariate formal power series `PowerSeries ℂ` have residue field `ℂ`. -/
example : IsComplexResidueLocal (PowerSeries ℂ) := inferInstance

/-- On `analyticGerms ℂ a`, `localEval` agrees with `TauCeti.analyticGerms.eval a`. -/
@[simp, grind =]
theorem localEval_analyticGerms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : E)
    (φ : analyticGerms ℂ a) : localEval (analyticGerms ℂ a) φ = eval a φ := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  have hsub : ofAnalyticAt f hf - algebraMap ℂ (analyticGerms ℂ a) (eval a (ofAnalyticAt f hf)) ∈
      IsLocalRing.maximalIdeal (analyticGerms ℂ a) := by
    rw [TauCeti.analyticGerms.mem_maximalIdeal_iff, map_sub, eval_algebraMap, sub_self]
  rwa [mem_maximalIdeal_iff_localEval_eq_zero, map_sub, localEval_algebraMap, sub_eq_zero] at hsub

end ComplexResidueLocal

/-- An **analytic branch** `γ` on a local complex domain `(A, 𝔪_A)` with residue field `ℂ` is a
`ℂ`-algebra homomorphism `γ.param : A →ₐ[ℂ] ℂ{t}` into one-variable convergent germs whose kernel
is nonzero and strictly inside `𝔪_A`, and such that `ℂ{t} / im(γ.param)` is finite-dimensional
over `ℂ`. -/
@[ext]
structure AnalyticBranch (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
    [IsComplexResidueLocal A] where
  /-- Parametrization pullback `η_γ^* : A →ₐ[ℂ] ℂ{t}`. -/
  param : A →ₐ[ℂ] analyticGerms ℂ (0 : ℂ)
  /-- The kernel `p_γ = ker(η_γ^*)` is nonzero. -/
  ker_ne_bot : RingHom.ker param.toRingHom ≠ ⊥
  /-- The kernel `p_γ = ker(η_γ^*)` is strictly smaller than the maximal ideal `𝔪_A`. -/
  ker_ne_maximalIdeal : RingHom.ker param.toRingHom ≠ IsLocalRing.maximalIdeal A
  /-- The normalization cokernel `ℂ{t} / im(η_γ^*)` is finite-dimensional over `ℂ`. -/
  finite_quotient_range :
    Module.Finite ℂ (analyticGerms ℂ (0 : ℂ) ⧸ param.range.toSubmodule)

namespace AnalyticBranch

section CoreInvariants

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A]

/-- The parametrization pullback `γ.param : A →ₐ[ℂ] ℂ{t}` is automatically a local ring
homomorphism. -/
theorem isLocalHom_param (γ : AnalyticBranch A) : IsLocalHom γ.param.toRingHom :=
  isLocalHom_of_localEval γ.param

attribute [instance] isLocalHom_param

/-- The prime ideal `p_γ = ker(γ.param) ⊆ A` of an analytic branch `γ`. -/
noncomputable def branchPrime (γ : AnalyticBranch A) : Ideal A :=
  RingHom.ker γ.param.toRingHom

/-- Definitional unfolding of `branchPrime`. -/
theorem branchPrime_def (γ : AnalyticBranch A) : γ.branchPrime = RingHom.ker γ.param.toRingHom :=
  rfl

/-- An element `h ∈ A` lies in `γ.branchPrime` iff `γ.param h = 0`. -/
@[simp, grind =]
theorem mem_branchPrime_iff (γ : AnalyticBranch A) {h : A} :
    h ∈ γ.branchPrime ↔ γ.param h = 0 :=
  RingHom.mem_ker

/-- The kernel `γ.branchPrime` is a prime ideal of `A`. -/
instance instIsPrimeBranchPrime (γ : AnalyticBranch A) : γ.branchPrime.IsPrime :=
  RingHom.ker_isPrime _

/-- The branch prime `γ.branchPrime` is nonzero. -/
theorem branchPrime_ne_bot (γ : AnalyticBranch A) : γ.branchPrime ≠ ⊥ :=
  γ.ker_ne_bot

/-- The branch prime `γ.branchPrime` is contained in the maximal ideal of `A`. -/
theorem branchPrime_le_maximalIdeal (γ : AnalyticBranch A) :
    γ.branchPrime ≤ IsLocalRing.maximalIdeal A :=
  IsLocalRing.le_maximalIdeal (γ.instIsPrimeBranchPrime.ne_top)

/-- The branch prime `γ.branchPrime` is strictly contained in the maximal ideal of `A`. -/
theorem branchPrime_lt_maximalIdeal (γ : AnalyticBranch A) :
    γ.branchPrime < IsLocalRing.maximalIdeal A :=
  lt_of_le_of_ne γ.branchPrime_le_maximalIdeal γ.ker_ne_maximalIdeal

/-- Every analytic branch admits a nonzero nonunit `a ∈ 𝔪_A \ p_γ`. -/
theorem exists_mem_maximalIdeal_notMem_branchPrime (γ : AnalyticBranch A) :
    ∃ a ∈ IsLocalRing.maximalIdeal A, a ∉ γ.branchPrime := by
  by_contra! hsub
  exact γ.ker_ne_maximalIdeal (le_antisymm γ.branchPrime_le_maximalIdeal hsub)

/-- The **intersection multiplicity** `I_z(h, γ) ∈ ℕ∞` of `h ∈ A` with an analytic branch `γ`,
defined as the order of the formal Taylor series of `γ.param h` at `0`. -/
noncomputable def interMult (γ : AnalyticBranch A) (h : A) : ℕ∞ :=
  PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) (γ.param h))

/-- Definitional unfolding of `interMult`. -/
theorem interMult_def (γ : AnalyticBranch A) (h : A) :
    γ.interMult h = PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) (γ.param h)) :=
  rfl

private theorem order_taylorSeries_eq_addVal (ψ : analyticGerms ℂ (0 : ℂ)) :
    PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) ψ) =
      IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) ψ := by
  by_cases hψ : ψ = 0
  · subst hψ; simp only [map_zero, PowerSeries.order_zero, IsDiscreteValuationRing.addVal_zero]
  · obtain ⟨n, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit hψ
    have hadd : IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) ψ = n :=
      IsDiscreteValuationRing.addVal_def ψ u (irreducible_uniformizer (0 : ℂ)) n
        (by rw [mul_comm]; exact hfac)
    have hord : PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) ψ) = n := by
      rw [hfac, map_mul, map_pow, taylorSeriesAlgHom_uniformizer, PowerSeries.order_mul,
        PowerSeries.order_X_pow, PowerSeries.order_zero_of_isUnit (u.isUnit.map _), add_zero]
    exact hord.trans hadd.symm

/-- Intersection multiplicity `γ.interMult h` coincides with the DVR additive valuation of
`γ.param h` in `ℂ{t}`. -/
theorem interMult_eq_addVal (γ : AnalyticBranch A) (h : A) :
    γ.interMult h = IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (γ.param h) :=
  order_taylorSeries_eq_addVal (γ.param h)

/-- `γ.interMult 0 = ⊤`. -/
@[simp]
theorem interMult_zero (γ : AnalyticBranch A) : γ.interMult 0 = ⊤ := by
  rw [interMult_def, map_zero, map_zero, PowerSeries.order_zero]

/-- `γ.interMult 1 = 0`. -/
@[simp]
theorem interMult_one (γ : AnalyticBranch A) : γ.interMult 1 = 0 := by
  rw [interMult_def, map_one, map_one, PowerSeries.order_one]

/-- Intersection multiplicity of a constant scalar `algebraMap ℂ A c`. -/
@[simp]
theorem interMult_C (γ : AnalyticBranch A) (c : ℂ) :
    γ.interMult (algebraMap ℂ A c) = if c = 0 then (⊤ : ℕ∞) else 0 := by
  rw [interMult_def, AlgHom.commutes, AlgHom.commutes, PowerSeries.algebraMap_eq,
    ← PowerSeries.monomial_zero_eq_C_apply]
  classical simpa using PowerSeries.order_monomial 0 c

/-- Additivity of `interMult` on products. -/
@[simp]
theorem interMult_mul (γ : AnalyticBranch A) (h₁ h₂ : A) :
    γ.interMult (h₁ * h₂) = γ.interMult h₁ + γ.interMult h₂ := by
  simp only [interMult_def, map_mul, PowerSeries.order_mul]

/-- Compatibility of `interMult` with natural powers. -/
@[simp]
theorem interMult_pow (γ : AnalyticBranch A) (h : A) (n : ℕ) :
    γ.interMult (h ^ n) = n • γ.interMult h := by
  simp only [interMult_def, map_pow, PowerSeries.order_pow]

/-- Invariance of `interMult` under negation. -/
@[simp]
theorem interMult_neg (γ : AnalyticBranch A) (h : A) : γ.interMult (-h) = γ.interMult h := by
  simp only [interMult_def, map_neg, PowerSeries.order_neg]

/-- `γ.interMult h = ⊤` iff `h ∈ γ.branchPrime`. -/
@[simp, grind =]
theorem interMult_eq_top_iff (γ : AnalyticBranch A) {h : A} :
    γ.interMult h = ⊤ ↔ h ∈ γ.branchPrime := by
  rw [interMult_def, PowerSeries.order_eq_top,
    map_eq_zero_iff _ (taylorSeriesAlgHom_injective (0 : ℂ)), mem_branchPrime_iff]

/-- Ultrametric inequality for intersection multiplicity with an analytic branch. -/
theorem min_le_interMult_add (γ : AnalyticBranch A) (h₁ h₂ : A) :
    min (γ.interMult h₁) (γ.interMult h₂) ≤ γ.interMult (h₁ + h₂) := by
  simp only [interMult_def, map_add]
  exact PowerSeries.min_order_le_order_add _ _

/-- When two elements have distinct intersection multiplicities with `γ`, their sum achieves the
minimum multiplicity. -/
theorem interMult_add_of_ne (γ : AnalyticBranch A) {h₁ h₂ : A}
    (hne : γ.interMult h₁ ≠ γ.interMult h₂) :
    γ.interMult (h₁ + h₂) = min (γ.interMult h₁) (γ.interMult h₂) := by
  simp only [interMult_def, map_add] at hne ⊢
  exact PowerSeries.order_add_of_order_ne _ _ hne

/-- `1 ≤ γ.interMult h` iff `h ∈ IsLocalRing.maximalIdeal A`. -/
@[simp]
theorem one_le_interMult_iff (γ : AnalyticBranch A) {h : A} :
    1 ≤ γ.interMult h ↔ h ∈ IsLocalRing.maximalIdeal A := by
  rw [interMult_eq_addVal, Order.one_le_iff_ne_zero, ne_eq,
    IsDiscreteValuationRing.addVal_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hloc : IsLocalHom γ.param.toRingHom := γ.isLocalHom_param
  exact not_congr ⟨fun hu ↦ isUnit_of_map_unit γ.param.toRingHom _ hu, fun hu ↦ hu.map _⟩

/-- `γ.interMult h = 0` iff `IsUnit h`. -/
@[simp]
theorem interMult_eq_zero_iff (γ : AnalyticBranch A) {h : A} :
    γ.interMult h = 0 ↔ IsUnit h := by
  rw [← not_iff_not, ← ne_eq, ← Order.one_le_iff_ne_zero, one_le_interMult_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- The natural-number-valued intersection multiplicity `I_z(h, γ).toNat` (totalized to `0` on
`γ.branchPrime`; faithful whenever `h ∉ γ.branchPrime`). -/
noncomputable def natInterMult (γ : AnalyticBranch A) (h : A) : ℕ :=
  (γ.interMult h).toNat

/-- Definitional unfolding of `natInterMult`. -/
theorem natInterMult_def (γ : AnalyticBranch A) (h : A) :
    γ.natInterMult h = (γ.interMult h).toNat := rfl

/-- Outside `γ.branchPrime`, `(γ.natInterMult h : ℕ∞)` faithfully recovers `γ.interMult h`. -/
theorem natCast_natInterMult (γ : AnalyticBranch A) {h : A} (hh : h ∉ γ.branchPrime) :
    (γ.natInterMult h : ℕ∞) = γ.interMult h :=
  ENat.natCast_toNat (γ.interMult_eq_top_iff.not.mpr hh)

/-- `γ.natInterMult 0 = 0`. -/
@[simp]
theorem natInterMult_zero (γ : AnalyticBranch A) : γ.natInterMult 0 = 0 := by
  rw [natInterMult_def, interMult_zero, ENat.toNat_top]

/-- `γ.natInterMult 1 = 0`. -/
@[simp]
theorem natInterMult_one (γ : AnalyticBranch A) : γ.natInterMult 1 = 0 := by
  rw [natInterMult_def, interMult_one, ENat.toNat_zero]

/-- Invariance of `natInterMult` under negation. -/
@[simp]
theorem natInterMult_neg (γ : AnalyticBranch A) (h : A) :
    γ.natInterMult (-h) = γ.natInterMult h := by
  rw [natInterMult_def, interMult_neg, ← natInterMult_def]

/-- Multiplicativity of `natInterMult` for elements outside `γ.branchPrime`. -/
theorem natInterMult_mul (γ : AnalyticBranch A) {h₁ h₂ : A} (h₁_not : h₁ ∉ γ.branchPrime)
    (h₂_not : h₂ ∉ γ.branchPrime) :
    γ.natInterMult (h₁ * h₂) = γ.natInterMult h₁ + γ.natInterMult h₂ := by
  rw [natInterMult_def, interMult_mul,
    ENat.toNat_add (γ.interMult_eq_top_iff.not.mpr h₁_not) (γ.interMult_eq_top_iff.not.mpr h₂_not)]
  rfl

/-- The **value semigroup** `S_γ = {n ∈ ℕ : ∃ h ∈ A, I_z(h, γ) = n}` of an analytic branch `γ`. -/
def valueSemigroup (γ : AnalyticBranch A) : AddSubmonoid ℕ where
  carrier := {n : ℕ | ∃ h : A, γ.interMult h = n}
  zero_mem' := ⟨1, γ.interMult_one⟩
  add_mem' := by
    rintro a b ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    exact ⟨h₁ * h₂, by rw [interMult_mul, hh₁, hh₂, Nat.cast_add]⟩

/-- Definitional unfolding of `valueSemigroup`. -/
theorem valueSemigroup_def (γ : AnalyticBranch A) :
    (γ.valueSemigroup : Set ℕ) = {n : ℕ | ∃ h : A, γ.interMult h = n} := rfl

/-- Membership in `γ.valueSemigroup`. -/
@[simp, grind =]
theorem mem_valueSemigroup_iff (γ : AnalyticBranch A) {n : ℕ} :
    n ∈ γ.valueSemigroup ↔ ∃ h : A, γ.interMult h = n := Iff.rfl

/-- Characterization of `valueSemigroup` membership via `natInterMult` and non-membership in
`γ.branchPrime`. -/
theorem mem_valueSemigroup_iff_natInterMult (γ : AnalyticBranch A) {n : ℕ} :
    n ∈ γ.valueSemigroup ↔ ∃ h : A, h ∉ γ.branchPrime ∧ γ.natInterMult h = n := by
  rw [mem_valueSemigroup_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨h, ?_, ?_⟩, fun ⟨h, hh_not, hnat⟩ ↦ ⟨h, ?_⟩⟩
  · rw [← interMult_eq_top_iff, hh]; exact ENat.natCast_ne_top n
  · rw [natInterMult_def, hh, ENat.toNat_natCast]
  · rw [← natCast_natInterMult γ hh_not, hnat]

end CoreInvariants

section SemigroupAndConductor

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A]

private lemma linearIndependent_uniformizer_pow_quot (γ : AnalyticBranch A)
    (s : Finset ℕ) (hs : (s : Set ℕ) ⊆ (γ.valueSemigroup : Set ℕ)ᶜ) :
    LinearIndependent ℂ
      (fun g : s ↦ γ.param.range.toSubmodule.mkQ (uniformizer (0 : ℂ) ^ g.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  let supp : Finset ℕ := (Finset.univ.filter (fun g : s ↦ c g ≠ 0)).image Subtype.val
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨g, hg⟩ := hne
    exact ⟨g.1, Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩⟩
  set m := supp.min' hsupp_ne
  obtain ⟨g₀, hg₀_filt, hg₀_val⟩ := Finset.mem_image.mp (Finset.min'_mem supp hsupp_ne)
  have hc₀ : c g₀ ≠ 0 := (Finset.mem_filter.mp hg₀_filt).2
  have hmem_range :
      (∑ g : s, c g • uniformizer (0 : ℂ) ^ g.1) ∈ γ.param.range.toSubmodule := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul, Submodule.mkQ_apply] using hc
  obtain ⟨h, hh⟩ := hmem_range
  change γ.param h = _ at hh
  let f : analyticGerms ℂ (0 : ℂ) := ∑ g : s, c g • uniformizer (0 : ℂ) ^ g.1
  have htf :
      taylorSeriesAlgHom (0 : ℂ) f = ∑ g : s, c g • (PowerSeries.X : PowerSeries ℂ) ^ g.1 := by
    simp only [f, map_sum, map_smul, map_pow, taylorSeriesAlgHom_uniformizer]
  have hcoeff_m : PowerSeries.coeff m (taylorSeriesAlgHom (0 : ℂ) f) ≠ 0 := by
    rw [htf, map_sum, Finset.sum_eq_single g₀]
    · rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, hg₀_val,
        ite_eq_left rfl, mul_one]
      exact hc₀
    · intro g _ hgne
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
      split_ifs with hgm
      · exact (hgne (Subtype.ext (hgm.symm.trans hg₀_val.symm))).elim
      · rw [mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ g₀)).elim
  have hcoeff_lt : ∀ i < m, PowerSeries.coeff i (taylorSeriesAlgHom (0 : ℂ) f) = 0 := fun i _ ↦ by
    rw [htf, map_sum]; refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
    split_ifs with hig
    · by_cases hcg : c g = 0
      · simp [hcg]
      · exfalso
        have hle := Finset.min'_le supp g.1
          (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcg⟩, rfl⟩)
        omega
    · rw [mul_zero]
  have hord := PowerSeries.order_eq_nat.mpr ⟨hcoeff_m, hcoeff_lt⟩
  exact hs (hg₀_val ▸ g₀.2) ⟨h, by rw [interMult_def, hh, hord]⟩

/-- **Finiteness of value-semigroup gaps.** For every analytic branch `γ`, `γ.valueSemigroup` is a
numerical semigroup (`(γ.valueSemigroup : Set ℕ)ᶜ.Finite`). -/
theorem isNumericalSemigroup_valueSemigroup (γ : AnalyticBranch A) :
    γ.valueSemigroup.IsNumericalSemigroup := by
  have : Module.Finite ℂ (analyticGerms ℂ (0 : ℂ) ⧸ γ.param.range.toSubmodule) :=
    γ.finite_quotient_range
  let d := Module.finrank ℂ (analyticGerms ℂ (0 : ℂ) ⧸ γ.param.range.toSubmodule)
  rw [AddSubmonoid.isNumericalSemigroup_def]; by_contra hinf
  obtain ⟨t, ht_sub, ht_fin, ht_card⟩ := Set.Infinite.exists_subset_ncard_eq hinf (d + 1)
  have hle := (linearIndependent_uniformizer_pow_quot γ ht_fin.toFinset
    (by simpa using ht_sub)).fintype_card_le_finrank
  simp only [Fintype.card_coe, ← Set.ncard_coe_finset, ht_fin.coe_toFinset, ht_card] at hle; omega

/-- The genus of `γ.valueSemigroup` is bounded above by `dim_ℂ(ℂ{t} / im(γ.param))`. -/
theorem numericalGenus_valueSemigroup_le (γ : AnalyticBranch A) :
    γ.valueSemigroup.numericalGenus ≤
      Module.finrank ℂ (analyticGerms ℂ (0 : ℂ) ⧸ γ.param.range.toSubmodule) := by
  have : Module.Finite ℂ (analyticGerms ℂ (0 : ℂ) ⧸ γ.param.range.toSubmodule) :=
    γ.finite_quotient_range
  have hfin := γ.isNumericalSemigroup_valueSemigroup.finite_numericalGaps
  have hsub : (hfin.toFinset : Set ℕ) ⊆ (γ.valueSemigroup : Set ℕ)ᶜ := fun n hn ↦ by
    rwa [Finset.mem_coe, Set.Finite.mem_toFinset, AddSubmonoid.mem_numericalGaps] at hn
  have hle := (linearIndependent_uniformizer_pow_quot γ hfin.toFinset hsub).fintype_card_le_finrank
  rwa [Fintype.card_coe, ← Set.ncard_coe_finset, hfin.coe_toFinset,
    ← AddSubmonoid.numericalGenus_def] at hle

/-- Every `a ∈ 𝔪_A` has a finite power `N` whose image `(γ.param a) ^ N` absorbs `ℂ{t}` into
`γ.param.range`. -/
theorem exists_pow_mul_mem_range_of_mem_maximalIdeal (γ : AnalyticBranch A) {a : A}
    (ha : a ∈ IsLocalRing.maximalIdeal A) :
    ∃ N : ℕ, ∀ x : analyticGerms ℂ (0 : ℂ), (γ.param a) ^ N * x ∈ γ.param.range := by
  let R := γ.param.range.toSubmodule
  let M := analyticGerms ℂ (0 : ℂ) ⧸ R
  have : Module.Finite ℂ M := γ.finite_quotient_range
  let u : analyticGerms ℂ (0 : ℂ) := γ.param a
  let T : Module.End ℂ M :=
    R.liftQ (R.mkQ.comp (LinearMap.mulLeft ℂ u)) fun z hz ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact γ.param.range.mul_mem (AlgHom.mem_range_self γ.param a) hz
  have hT_pow_mkQ (k : ℕ) (x : analyticGerms ℂ (0 : ℂ)) :
      (T ^ k) (R.mkQ x) = R.mkQ (u ^ k * x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change T ((T ^ k) (R.mkQ x)) = R.mkQ (u ^ (k + 1) * x)
      rw [ih]
      change R.mkQ (u * (u ^ k * x)) = R.mkQ (u ^ (k + 1) * x)
      rw [pow_succ', mul_assoc]
  have hT_aeval_mkQ (p : Polynomial ℂ) (x : analyticGerms ℂ (0 : ℂ)) :
      Polynomial.aeval T p (R.mkQ x) = R.mkQ (Polynomial.aeval u p * x) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add, add_mul, map_add]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply, hT_pow_mkQ, ← map_smul, Polynomial.aeval_monomial]
      change R.mkQ (c • (u ^ n * x)) = R.mkQ (algebraMap ℂ (analyticGerms ℂ (0 : ℂ)) c * u ^ n * x)
      rw [Algebra.smul_def, mul_assoc]
  let P := minpoly ℂ T
  obtain ⟨Q, hPQ, hQ_not_dvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)) 0
  have hPQ' : P = Polynomial.X ^ P.rootMultiplicity 0 * Q := by rwa [map_zero, sub_zero] at hPQ
  set N := P.rootMultiplicity 0
  have hQ0 : Q.eval 0 ≠ 0 := fun hev ↦
    hQ_not_dvd (Polynomial.dvd_iff_isRoot.mpr hev)
  have hb_eval : localEval A (Polynomial.aeval a Q) = Q.eval 0 := by
    rw [← Polynomial.aeval_algHom_apply, mem_maximalIdeal_iff_localEval_eq_zero.mp ha,
      Polynomial.coe_aeval_eq_eval]
  obtain ⟨v, hv⟩ := isUnit_iff_localEval_ne_zero.mpr (hb_eval ▸ hQ0)
  refine ⟨N, fun x ↦ ?_⟩
  let x' : analyticGerms ℂ (0 : ℂ) := γ.param (v⁻¹ : Aˣ) * x
  have hzero : Polynomial.aeval T P (R.mkQ x') = 0 := by
    rw [minpoly.aeval ℂ T, LinearMap.zero_apply]
  have hcalc : Polynomial.aeval T P (R.mkQ x') = R.mkQ (u ^ N * (Polynomial.aeval u Q * x')) := by
    rw [hPQ', map_mul]
    change (Polynomial.aeval T (Polynomial.X ^ N)) ((Polynomial.aeval T Q) (R.mkQ x')) = _
    rw [map_pow, Polynomial.aeval_X, hT_aeval_mkQ, hT_pow_mkQ]
  have hux : Polynomial.aeval u Q * x' = x := by
    have hbu : Polynomial.aeval u Q = γ.param (v : A) := by
      rw [hv, ← Polynomial.aeval_algHom_apply]
    rw [hbu]; dsimp [x']; rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  rw [hcalc, hux, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
  exact hzero

/-- **Conductor containment.** There exists `c : ℕ` such that `t^c ℂ{t}` is contained in
`γ.param.range`. -/
theorem exists_uniformizer_pow_le_range (γ : AnalyticBranch A) :
    ∃ c : ℕ, ∀ x : analyticGerms ℂ (0 : ℂ), uniformizer (0 : ℂ) ^ c * x ∈ γ.param.range := by
  obtain ⟨a, ha_max, ha_not⟩ := γ.exists_mem_maximalIdeal_notMem_branchPrime
  obtain ⟨N, hN⟩ := γ.exists_pow_mul_mem_range_of_mem_maximalIdeal ha_max
  obtain ⟨k, w, hfac, -⟩ :=
    exists_eq_uniformizer_pow_mul_unit ((γ.mem_branchPrime_iff).not.mp ha_not)
  refine ⟨k * N, fun x ↦ ?_⟩
  have hpow : uniformizer (0 : ℂ) ^ (k * N) =
      (γ.param a) ^ N * (w⁻¹ : (analyticGerms ℂ (0 : ℂ))ˣ).1 ^ N := by
    rw [hfac, mul_pow, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, pow_mul]
  rw [hpow, mul_assoc]
  exact hN _

/-- `ℂ{t}` is a finite module over `γ.param.range`. -/
theorem moduleFinite_over_range (γ : AnalyticBranch A) :
    Module.Finite γ.param.range (analyticGerms ℂ (0 : ℂ)) := by
  classical
  have : Module.Finite ℂ (analyticGerms ℂ (0 : ℂ) ⧸ γ.param.range.toSubmodule) :=
    γ.finite_quotient_range
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ)
    (M := analyticGerms ℂ (0 : ℂ) ⧸ γ.param.range.toSubmodule)
  choose lift lifts using fun y : s ↦ γ.param.range.toSubmodule.mkQ_surjective y.1
  refine Module.Finite.of_fg_top ⟨insert (1 : analyticGerms ℂ (0 : ℂ))
    (Finset.univ.image lift), eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hmk : γ.param.range.toSubmodule.mkQ x ∈
      Submodule.span ℂ (s : Set (analyticGerms ℂ (0 : ℂ) ⧸ γ.param.range.toSubmodule)) := by
    rw [hs]; trivial
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hmk
  have hdiff : x - ∑ y ∈ s.attach, c y.1 • lift y ∈ γ.param.range.toSubmodule := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
    have hsum : ∑ y ∈ s.attach, γ.param.range.toSubmodule.mkQ (c y.1 • lift y) =
        ∑ y ∈ s, c y • y := by
      simp only [map_smul]
      rw [← Finset.sum_attach s (fun y ↦ c y • y)]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [lifts y]
    rw [hsum, hc, sub_self]
  let rem : γ.param.range := ⟨x - ∑ y ∈ s.attach, c y.1 • lift y, hdiff⟩
  have hx : x = rem • (1 : analyticGerms ℂ (0 : ℂ)) +
      ∑ y ∈ s.attach, (algebraMap ℂ γ.param.range (c y.1)) • lift y := by
    have h1 : rem • (1 : analyticGerms ℂ (0 : ℂ)) = rem.1 := mul_one rem.1
    have h2 : ∀ y ∈ s.attach,
        (algebraMap ℂ γ.param.range (c y.1)) • lift y = c y.1 • lift y := fun _ _ ↦ rfl
    rw [h1, Finset.sum_congr rfl h2, sub_add_cancel]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y)))))

/-- `ℂ{t}` is integral over `γ.param.range`. -/
theorem isIntegral_over_range (γ : AnalyticBranch A) :
    Algebra.IsIntegral γ.param.range (analyticGerms ℂ (0 : ℂ)) :=
  @Algebra.IsIntegral.of_finite γ.param.range (analyticGerms ℂ (0 : ℂ)) _ _ _
    γ.moduleFinite_over_range

/-- `γ.param.range` and `ℂ{t}` have the same fraction field. -/
theorem isFractionRing_range (γ : AnalyticBranch A)
    {K : Type*} [Field K] [Algebra (analyticGerms ℂ (0 : ℂ)) K]
    [IsFractionRing (analyticGerms ℂ (0 : ℂ)) K] :
    IsFractionRing γ.param.range K := by
  have hinj : Function.Injective (algebraMap γ.param.range K) := by
    rw [IsScalarTower.algebraMap_eq γ.param.range (analyticGerms ℂ (0 : ℂ)) K]
    exact (IsFractionRing.injective (analyticGerms ℂ (0 : ℂ)) K).comp Subtype.val_injective
  have : FaithfulSMul γ.param.range K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  refine IsFractionRing.of_field γ.param.range K fun z ↦ ?_
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := analyticGerms ℂ (0 : ℂ)) z
  obtain ⟨c, hc⟩ := γ.exists_uniformizer_pow_le_range
  let t := uniformizer (0 : ℂ)
  have htc_ne : algebraMap (analyticGerms ℂ (0 : ℂ)) K (t ^ c) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero c ((map_ne_zero_iff _
      (IsFractionRing.injective (analyticGerms ℂ (0 : ℂ)) K)).mpr (uniformizer_ne_zero (0 : ℂ)))
  refine ⟨⟨t ^ c * x, hc x⟩, ⟨t ^ c * y, hc y⟩, ?_⟩
  rw [Subalgebra.algebraMap_def, Subalgebra.algebraMap_def, map_mul, map_mul,
    mul_div_mul_left _ _ htc_ne]

/-- Canonical `ℂ`-algebra isomorphism `Frac(γ.param.range) ≃ₐ[ℂ] meromorphicGerms ℂ 0`. -/
noncomputable def fractionRingRangeEquivMeromorphic (γ : AnalyticBranch A) :
    FractionRing γ.param.range ≃ₐ[ℂ] meromorphicGerms ℂ (0 : ℂ) := by
  have : IsLocalization (nonZeroDivisors γ.param.range) (meromorphicGerms ℂ (0 : ℂ)) :=
    γ.isFractionRing_range
  refine AlgEquiv.ofRingEquiv
    (f := (IsLocalization.algEquiv (nonZeroDivisors γ.param.range) (FractionRing γ.param.range)
      (meromorphicGerms ℂ (0 : ℂ))).toRingEquiv) fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply ℂ γ.param.range (FractionRing γ.param.range),
    IsScalarTower.algebraMap_apply ℂ γ.param.range (meromorphicGerms ℂ (0 : ℂ))]
  exact (IsLocalization.algEquiv (nonZeroDivisors γ.param.range) (FractionRing γ.param.range)
    (meromorphicGerms ℂ (0 : ℂ))).commutes (algebraMap ℂ γ.param.range c)

/-- Evaluation of `fractionRingRangeEquivMeromorphic` on `algebraMap`. -/
@[simp, grind =]
theorem fractionRingRangeEquivMeromorphic_algebraMap (γ : AnalyticBranch A) (r : γ.param.range) :
    γ.fractionRingRangeEquivMeromorphic (algebraMap γ.param.range _ r) =
      toMeromorphicGerms (0 : ℂ) r.1 := by
  have : IsLocalization (nonZeroDivisors γ.param.range) (meromorphicGerms ℂ (0 : ℂ)) :=
    γ.isFractionRing_range
  exact (IsLocalization.algEquiv (nonZeroDivisors γ.param.range) (FractionRing γ.param.range)
    (meromorphicGerms ℂ (0 : ℂ))).commutes r

/-- Reparametrize an analytic branch `γ` along a `ℂ`-algebra automorphism `e` of `ℂ{t}`. -/
noncomputable def reparam (γ : AnalyticBranch A)
    (e : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : ℂ)) : AnalyticBranch A where
  param := e.toAlgHom.comp γ.param
  ker_ne_bot := by
    have hker : RingHom.ker (e.toAlgHom.comp γ.param).toRingHom = γ.branchPrime := by
      ext h; simp [mem_branchPrime_iff]
    rw [hker]; exact γ.ker_ne_bot
  ker_ne_maximalIdeal := by
    have hker : RingHom.ker (e.toAlgHom.comp γ.param).toRingHom = γ.branchPrime := by
      ext h; simp [mem_branchPrime_iff]
    rw [hker]; exact γ.ker_ne_maximalIdeal
  finite_quotient_range := by
    have : Module.Finite ℂ (analyticGerms ℂ (0 : ℂ) ⧸ γ.param.range.toSubmodule) :=
      γ.finite_quotient_range
    have hmap : γ.param.range.toSubmodule.map e.toLinearMap =
        (e.toAlgHom.comp γ.param).range.toSubmodule := by
      ext z
      simp only [Subalgebra.mem_toSubmodule, AlgHom.mem_range, AlgHom.coe_comp,
        AlgEquiv.coe_toAlgHom, Function.comp_apply, Submodule.mem_map, AlgEquiv.toLinearMap_apply]
      exact ⟨fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨γ.param a, ⟨a, rfl⟩, ha⟩⟩
    exact Module.Finite.equiv (Submodule.Quotient.equiv γ.param.range.toSubmodule
      (e.toAlgHom.comp γ.param).range.toSubmodule e.toLinearEquiv hmap)

/-- Parametrization pullback of a reparametrized branch. -/
@[simp, grind =]
theorem reparam_param (γ : AnalyticBranch A)
    (e : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : ℂ)) :
    (γ.reparam e).param = e.toAlgHom.comp γ.param := rfl

/-- Reparametrizing a branch preserves its prime ideal `branchPrime`. -/
@[simp, grind =]
theorem branchPrime_reparam (γ : AnalyticBranch A)
    (e : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : ℂ)) :
    (γ.reparam e).branchPrime = γ.branchPrime := by ext h; simp [mem_branchPrime_iff]

private theorem addVal_algEquiv {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (e : R ≃+* R) (x : R) :
    IsDiscreteValuationRing.addVal R (e x) = IsDiscreteValuationRing.addVal R x := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    have heϖ : Irreducible (e ϖ) := (MulEquiv.irreducible_iff e).mpr hϖ
    have hx' : e ((u : R) * ϖ ^ n) = ((Units.map e.toMonoidHom u : Rˣ) : R) * (e ϖ) ^ n := by simp
    rw [IsDiscreteValuationRing.addVal_def' u hϖ n, hx',
      IsDiscreteValuationRing.addVal_def' (Units.map e.toMonoidHom u) heϖ n]

/-- **Reparametrization invariance of intersection multiplicity.** Changing the uniformizing
parameter by any `ℂ`-algebra automorphism of `ℂ{t}` preserves `γ.interMult h`. -/
@[simp, grind =]
theorem interMult_reparam (γ : AnalyticBranch A)
    (e : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : ℂ)) (h : A) :
    (γ.reparam e).interMult h = γ.interMult h := by
  rw [interMult_eq_addVal, interMult_eq_addVal, reparam_param, AlgHom.coe_comp,
    AlgEquiv.coe_toAlgHom, Function.comp_apply]
  exact addVal_algEquiv e.toRingEquiv (γ.param h)

/-- Reparametrization invariance of `natInterMult`. -/
@[simp]
theorem natInterMult_reparam (γ : AnalyticBranch A)
    (e : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : ℂ)) (h : A) :
    (γ.reparam e).natInterMult h = γ.natInterMult h := by
  rw [natInterMult_def, interMult_reparam, ← natInterMult_def]

/-- Reparametrization invariance of `valueSemigroup`. -/
@[simp]
theorem valueSemigroup_reparam (γ : AnalyticBranch A)
    (e : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : ℂ)) :
    (γ.reparam e).valueSemigroup = γ.valueSemigroup := by ext n; simp [mem_valueSemigroup_iff]

/-- Reparametrization by the identity automorphism is the identity. -/
@[simp]
theorem reparam_refl (γ : AnalyticBranch A) : γ.reparam (AlgEquiv.refl) = γ := by ext1; rfl

/-- Reparametrizations compose via `AlgEquiv.trans`. -/
theorem reparam_trans (γ : AnalyticBranch A)
    (e₁ e₂ : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : ℂ)) :
    (γ.reparam e₁).reparam e₂ = γ.reparam (e₁.trans e₂) := by ext1; rfl

end SemigroupAndConductor

end AnalyticBranch

section ProjectionFormula

open AnalyticBranch

variable {B A : Type*} [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℂ B]
  [IsComplexResidueLocal B] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A] (φ : B →ₐ[ℂ] A) (γ : AnalyticBranch A) (δ : AnalyticBranch B)
  (himg : δ.branchPrime = γ.branchPrime.comap φ.toRingHom)

/-- Induced injective `ℂ`-algebra homomorphism `(B ⧸ δ.branchPrime) →ₐ[ℂ] (A ⧸ γ.branchPrime)`. -/
noncomputable def branchQuotientMap : (B ⧸ δ.branchPrime) →ₐ[ℂ] (A ⧸ γ.branchPrime) :=
  Ideal.Quotient.liftₐ δ.branchPrime ((Ideal.Quotient.mkₐ ℂ γ.branchPrime).comp φ) fun b hb ↦ by
    rw [himg, Ideal.mem_comap] at hb
    change Ideal.Quotient.mk γ.branchPrime (φ b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb

/-- Injectivity of `branchQuotientMap` when `δ.branchPrime = φ⁻¹(γ.branchPrime)`. -/
theorem branchQuotientMap_injective : Function.Injective (branchQuotientMap φ γ δ himg) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk γ.branchPrime (φ b) = 0 at hx
  rw [Ideal.Quotient.eq_zero_iff_mem] at hx
  change Ideal.Quotient.mk δ.branchPrime b = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, himg, Ideal.mem_comap]
  exact hx

/-- Induced injective `ℂ`-algebra homomorphism `δ.param.range →ₐ[ℂ] γ.param.range`. -/
noncomputable def branchRangeMap : δ.param.range →ₐ[ℂ] γ.param.range :=
  ((Ideal.quotientKerEquivRange γ.param).toAlgHom.comp (branchQuotientMap φ γ δ himg)).comp
    (Ideal.quotientKerEquivRange δ.param).symm.toAlgHom

/-- Action of `branchRangeMap` on a parametrized element `δ.param b`. -/
theorem branchRangeMap_apply_param (b : B) :
    (branchRangeMap φ γ δ himg ⟨δ.param b, b, rfl⟩ : analyticGerms ℂ (0 : ℂ)) = γ.param (φ b) := by
  change ((Ideal.quotientKerEquivRange γ.param) (branchQuotientMap φ γ δ himg
    ((Ideal.quotientKerEquivRange δ.param).symm ⟨δ.param b, b, rfl⟩))).1 = γ.param (φ b)
  have hsymm : (Ideal.quotientKerEquivRange δ.param).symm ⟨δ.param b, b, rfl⟩ =
      Ideal.Quotient.mk (RingHom.ker δ.param.toRingHom) b :=
    (Ideal.quotientKerEquivRange δ.param).symm_apply_eq.mpr (Subtype.ext rfl)
  rw [hsymm]
  rfl

/-- Injectivity of `branchRangeMap`. -/
theorem branchRangeMap_injective : Function.Injective (branchRangeMap φ γ δ himg) :=
  (Ideal.quotientKerEquivRange γ.param).injective.comp
    ((branchQuotientMap_injective φ γ δ himg).comp
      (Ideal.quotientKerEquivRange δ.param).symm.injective)

/-- Induced meromorphic fraction-field endomorphism extending `branchRangeMap`. -/
noncomputable def branchMeroEndo :
    meromorphicGerms ℂ (0 : ℂ) →ₐ[ℂ] meromorphicGerms ℂ (0 : ℂ) :=
  let : IsLocalization (nonZeroDivisors δ.param.range) (meromorphicGerms ℂ (0 : ℂ)) :=
    δ.isFractionRing_range
  let g : δ.param.range →ₐ[ℂ] meromorphicGerms ℂ (0 : ℂ) :=
    (toMeromorphicGerms (0 : ℂ)).comp (γ.param.range.val.comp (branchRangeMap φ γ δ himg))
  have hginj : Function.Injective g := fun _ _ h ↦
    branchRangeMap_injective φ γ δ himg <| Subtype.val_injective <|
      toMeromorphicGerms_injective (0 : ℂ) h
  IsFractionRing.liftAlgHom (R := ℂ) (A := δ.param.range)
    (K := meromorphicGerms ℂ (0 : ℂ)) (L := meromorphicGerms ℂ (0 : ℂ)) hginj

/-- Compatibility of `branchMeroEndo` with `δ.param` and `γ.param ∘ φ`. -/
theorem branchMeroEndo_param (b : B) :
    branchMeroEndo φ γ δ himg (toMeromorphicGerms (0 : ℂ) (δ.param b)) =
      toMeromorphicGerms (0 : ℂ) (γ.param (φ b)) := by
  let : IsLocalization (nonZeroDivisors δ.param.range) (meromorphicGerms ℂ (0 : ℂ)) :=
    δ.isFractionRing_range
  let r : δ.param.range := ⟨δ.param b, b, rfl⟩
  have hlift := IsFractionRing.lift_algebraMap (A := δ.param.range)
    (K := meromorphicGerms ℂ (0 : ℂ)) (L := meromorphicGerms ℂ (0 : ℂ))
    (g := ((toMeromorphicGerms (0 : ℂ)).comp
      (γ.param.range.val.comp (branchRangeMap φ γ δ himg))).toRingHom)
    (fun _ _ h ↦ branchRangeMap_injective φ γ δ himg <| Subtype.val_injective <|
      toMeromorphicGerms_injective (0 : ℂ) h) r
  refine hlift.trans ?_
  change toMeromorphicGerms (0 : ℂ) ((branchRangeMap φ γ δ himg r).1) = _
  rw [branchRangeMap_apply_param]

/-- Integrality of `ℂ{τ}` over `δ.param.range` and integral closedness of `ℂ{t}` ensure that
`branchMeroEndo` maps `ℂ{τ}` into `ℂ{t}`. -/
theorem exists_preimage_branchMeroEndo (ψ : analyticGerms ℂ (0 : ℂ)) :
    ∃ ψ' : analyticGerms ℂ (0 : ℂ),
      toMeromorphicGerms (0 : ℂ) ψ' =
        branchMeroEndo φ γ δ himg (toMeromorphicGerms (0 : ℂ) ψ) := by
  have : IsIntegrallyClosed (analyticGerms ℂ (0 : ℂ)) := inferInstance
  have hint_range : IsIntegral δ.param.range ψ :=
    @Algebra.IsIntegral.isIntegral δ.param.range (analyticGerms ℂ (0 : ℂ)) _ _ _
      δ.isIntegral_over_range ψ
  obtain ⟨p, hp_monic, hp_eval⟩ := hint_range
  let h_hom : δ.param.range →+* analyticGerms ℂ (0 : ℂ) :=
    γ.param.range.val.toRingHom.comp (branchRangeMap φ γ δ himg).toRingHom
  have hint_M : IsIntegral (analyticGerms ℂ (0 : ℂ))
      (branchMeroEndo φ γ δ himg (toMeromorphicGerms (0 : ℂ) ψ)) := by
    refine ⟨p.map h_hom, hp_monic.map h_hom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomm :
        (algebraMap (analyticGerms ℂ (0 : ℂ)) (meromorphicGerms ℂ (0 : ℂ))).comp h_hom =
          (branchMeroEndo φ γ δ himg).toRingHom.comp
            ((toMeromorphicGerms (0 : ℂ)).toRingHom.comp δ.param.range.val.toRingHom) := by
      ext r; obtain ⟨b, hb⟩ := r.2
      have hr : r = ⟨δ.param b, b, rfl⟩ := Subtype.ext hb.symm; rw [hr]
      have h_lhs : ((algebraMap (analyticGerms ℂ (0 : ℂ)) (meromorphicGerms ℂ (0 : ℂ))).comp h_hom)
          ⟨δ.param b, b, rfl⟩ = toMeromorphicGerms (0 : ℂ) (γ.param (φ b)) := by
        change toMeromorphicGerms (0 : ℂ) ((branchRangeMap φ γ δ himg ⟨δ.param b, b, rfl⟩).1) = _
        rw [branchRangeMap_apply_param]
      have h_rhs : ((branchMeroEndo φ γ δ himg).toRingHom.comp
          ((toMeromorphicGerms (0 : ℂ)).toRingHom.comp δ.param.range.val.toRingHom))
            ⟨δ.param b, b, rfl⟩ =
          branchMeroEndo φ γ δ himg (toMeromorphicGerms (0 : ℂ) (δ.param b)) := rfl
      rw [h_lhs, h_rhs, branchMeroEndo_param]
    rw [hcomm]
    refine (Polynomial.hom_eval₂ p
      ((toMeromorphicGerms (0 : ℂ)).toRingHom.comp δ.param.range.val.toRingHom)
      (branchMeroEndo φ γ δ himg).toRingHom (toMeromorphicGerms (0 : ℂ) ψ)).symm.trans ?_
    have hp_eval' : Polynomial.eval₂
        ((toMeromorphicGerms (0 : ℂ)).toRingHom.comp δ.param.range.val.toRingHom)
        (toMeromorphicGerms (0 : ℂ) ψ) p = 0 :=
      (Polynomial.hom_eval₂ p (algebraMap δ.param.range (analyticGerms ℂ (0 : ℂ)))
        (toMeromorphicGerms (0 : ℂ)).toRingHom ψ).symm.trans (by rw [hp_eval, map_zero])
    rw [hp_eval', map_zero]
  exact (isIntegrallyClosed_iff (meromorphicGerms ℂ (0 : ℂ))).mp inferInstance hint_M

/-- The canonical local DVR `ℂ`-algebra homomorphism `ℂ{τ} →ₐ[ℂ] ℂ{t}` induced by `φ : B →ₐ[ℂ] A`
via `integralClosure` (`IsIntegrallyClosed` of `ℂ{t}` and integrality of `ℂ{τ}` over
`δ.param.range`). -/
noncomputable def inducedDVRHom : analyticGerms ℂ (0 : ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : ℂ) :=
  let fn : analyticGerms ℂ (0 : ℂ) → analyticGerms ℂ (0 : ℂ) :=
    fun ψ ↦ (exists_preimage_branchMeroEndo φ γ δ himg ψ).choose
  have hfn (ψ : analyticGerms ℂ (0 : ℂ)) :
      toMeromorphicGerms (0 : ℂ) (fn ψ) =
        branchMeroEndo φ γ δ himg (toMeromorphicGerms (0 : ℂ) ψ) :=
    (exists_preimage_branchMeroEndo φ γ δ himg ψ).choose_spec
  { toFun := fn
    map_one' := toMeromorphicGerms_injective (0 : ℂ) <| by rw [hfn, map_one, map_one]
    map_mul' := fun ψ₁ ψ₂ ↦ toMeromorphicGerms_injective (0 : ℂ) <| by
      rw [map_mul, hfn, map_mul, map_mul, hfn, hfn]
    map_zero' := toMeromorphicGerms_injective (0 : ℂ) <| by rw [hfn, map_zero, map_zero]
    map_add' := fun ψ₁ ψ₂ ↦ toMeromorphicGerms_injective (0 : ℂ) <| by
      rw [map_add, hfn, map_add, map_add, hfn, hfn]
    commutes' := fun c ↦ toMeromorphicGerms_injective (0 : ℂ) <| by
      rw [hfn, AlgHom.commutes, AlgHom.commutes] }

private theorem toMeromorphicGerms_inducedDVRHom (ψ : analyticGerms ℂ (0 : ℂ)) :
    toMeromorphicGerms (0 : ℂ) (inducedDVRHom φ γ δ himg ψ) =
      branchMeroEndo φ γ δ himg (toMeromorphicGerms (0 : ℂ) ψ) :=
  (exists_preimage_branchMeroEndo φ γ δ himg ψ).choose_spec

/-- On the parametrization image of `B`, `inducedDVRHom` agrees with `γ.param ∘ φ`. -/
@[simp, grind =]
theorem inducedDVRHom_param (b : B) : inducedDVRHom φ γ δ himg (δ.param b) = γ.param (φ b) :=
  toMeromorphicGerms_injective (0 : ℂ) <|
    (toMeromorphicGerms_inducedDVRHom φ γ δ himg (δ.param b)).trans
      (branchMeroEndo_param φ γ δ himg b)

/-- The canonical DVR lift `inducedDVRHom` is injective. -/
theorem inducedDVRHom_injective : Function.Injective (inducedDVRHom φ γ δ himg) := by
  intro ψ₁ ψ₂ h
  have h2 := congrArg (toMeromorphicGerms (0 : ℂ)) h
  rw [toMeromorphicGerms_inducedDVRHom, toMeromorphicGerms_inducedDVRHom] at h2
  exact toMeromorphicGerms_injective (0 : ℂ) ((branchMeroEndo φ γ δ himg).injective h2)

/-- The canonical DVR lift `inducedDVRHom` is a local ring homomorphism. -/
theorem isLocalHom_inducedDVRHom : IsLocalHom (inducedDVRHom φ γ δ himg).toRingHom :=
  isLocalHom_of_localEval (inducedDVRHom φ γ δ himg)

/-- The **branch direct image degree** (ramification index `e(ℂ{t} / ℂ{τ})`) of `γ` over `δ`
along `φ : B →ₐ[ℂ] A`. -/
noncomputable def branchDirectImageDegree : ℕ :=
  (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ))).ramificationIdx
    (inducedDVRHom φ γ δ himg).range

/-- Definitional unfolding of `branchDirectImageDegree`. -/
theorem branchDirectImageDegree_def :
    branchDirectImageDegree φ γ δ himg =
      (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ))).ramificationIdx
        (inducedDVRHom φ γ δ himg).range := rfl

private theorem branchDirectImageDegree_eq_addVal_toNat :
    branchDirectImageDegree φ γ δ himg =
      (IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ))
        (inducedDVRHom φ γ δ himg (uniformizer (0 : ℂ)))).toNat := by
  let ι := inducedDVRHom φ γ δ himg
  let e_iso := AlgEquiv.ofInjective ι (inducedDVRHom_injective φ γ δ himg)
  have : IsDiscreteValuationRing ι.range :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e_iso.toRingEquiv
  have hϖ_irr : Irreducible (e_iso (uniformizer (0 : ℂ))) :=
    (MulEquiv.irreducible_iff e_iso.toRingEquiv).mpr (irreducible_uniformizer (0 : ℂ))
  have hι_ne : ι (uniformizer (0 : ℂ)) ≠ 0 := fun h0 ↦
    uniformizer_ne_zero (0 : ℂ) (inducedDVRHom_injective φ γ δ himg (h0.trans (map_zero ι).symm))
  obtain ⟨k, u, hk, -⟩ := exists_eq_uniformizer_pow_mul_unit hι_ne
  have hk_val :
      IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (ι (uniformizer (0 : ℂ))) = k :=
    IsDiscreteValuationRing.addVal_def _ u (irreducible_uniformizer (0 : ℂ)) k
      (by rw [mul_comm]; exact hk)
  have hpow :
      (IsLocalRing.maximalIdeal ι.range).map (algebraMap ι.range (analyticGerms ℂ (0 : ℂ))) =
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ)) ^ k := by
    rw [hϖ_irr.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    change Ideal.span {ι (uniformizer (0 : ℂ))} = _
    rw [hk, Ideal.span_singleton_mul_right_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← (irreducible_uniformizer (0 : ℂ)).maximalIdeal_eq]
  have : IsLocalHom (algebraMap ι.range (analyticGerms ℂ (0 : ℂ))) :=
    isLocalHom_of_localEval ι.range.val
  rw [branchDirectImageDegree_def,
    TauCeti.IsDiscreteValuationRing.ramificationIdx_eq_of_map_maximalIdeal_eq_pow hpow,
    hk_val, ENat.toNat_natCast]

/-- The branch direct image degree `branchDirectImageDegree φ γ δ himg` is strictly positive. -/
theorem branchDirectImageDegree_pos : 0 < branchDirectImageDegree φ γ δ himg := by
  rw [branchDirectImageDegree_eq_addVal_toNat]
  let ι := inducedDVRHom φ γ δ himg
  have hne : ι (uniformizer (0 : ℂ)) ≠ 0 := fun h0 ↦
    uniformizer_ne_zero (0 : ℂ) (inducedDVRHom_injective φ γ δ himg (h0.trans (map_zero ι).symm))
  have : IsLocalHom ι.toRingHom := isLocalHom_inducedDVRHom φ γ δ himg
  have hmem : ι (uniformizer (0 : ℂ)) ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ)) :=
    fun hu ↦ (irreducible_uniformizer (0 : ℂ)).not_isUnit (isUnit_of_map_unit ι.toRingHom _ hu)
  have h1 : (1 : ℕ∞) ≤
      IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (ι (uniformizer (0 : ℂ))) := by
    rw [Order.one_le_iff_ne_zero, ne_eq, IsDiscreteValuationRing.addVal_eq_zero_iff]
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem
  rwa [← ENat.natCast_toNat ((IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hne),
    ← Nat.cast_one, Nat.cast_le] at h1

/-- **Projection formula** (`Proposition 1.1`): for every `h ∈ B`,
`γ.interMult (φ h) = branchDirectImageDegree φ γ δ himg * δ.interMult h`. -/
theorem interMult_pullback_eq_mul (h : B) :
    γ.interMult (φ h) = (branchDirectImageDegree φ γ δ himg : ℕ∞) * δ.interMult h := by
  let ι := inducedDVRHom φ γ δ himg
  rw [interMult_eq_addVal, interMult_eq_addVal, ← inducedDVRHom_param φ γ δ himg h]
  have hpos := branchDirectImageDegree_pos φ γ δ himg
  have hι_ne : ι (uniformizer (0 : ℂ)) ≠ 0 := fun h0 ↦
    uniformizer_ne_zero (0 : ℂ) (inducedDVRHom_injective φ γ δ himg (h0.trans (map_zero ι).symm))
  have hk_eq : IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (ι (uniformizer (0 : ℂ))) =
      (branchDirectImageDegree φ γ δ himg : ℕ∞) := by
    rw [branchDirectImageDegree_eq_addVal_toNat,
      ENat.natCast_toNat ((IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hι_ne)]
  by_cases hδ : δ.param h = 0
  · rw [hδ, map_zero, IsDiscreteValuationRing.addVal_zero,
      ENat.mul_top (Nat.cast_ne_zero.mpr hpos.ne')]
  · obtain ⟨m, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit hδ
    have hm : IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (δ.param h) = m :=
      IsDiscreteValuationRing.addVal_def _ u (irreducible_uniformizer (0 : ℂ)) m
        (by rw [mul_comm]; exact hfac)
    have hval_u : IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (ι u) = 0 :=
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (u.isUnit.map ι.toRingHom)
    rw [hm, hfac, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_pow, hk_eq, hval_u, add_zero, nsmul_eq_mul, mul_comm]

/-- Natural-number projection formula for `natInterMult` (valid for all `h : B`, including
`h ∈ δ.branchPrime`). -/
theorem natInterMult_pullback_eq_mul (h : B) :
    γ.natInterMult (φ h) = branchDirectImageDegree φ γ δ himg * δ.natInterMult h := by
  by_cases hh : h ∈ δ.branchPrime
  · have hφh : φ h ∈ γ.branchPrime := by rw [himg, Ideal.mem_comap] at hh; exact hh
    rw [natInterMult_def, (interMult_eq_top_iff γ).mpr hφh, ENat.toNat_top,
      natInterMult_def, (interMult_eq_top_iff δ).mpr hh, ENat.toNat_top, mul_zero]
  · have hφh : φ h ∉ γ.branchPrime := fun hc ↦ hh (by rw [himg, Ideal.mem_comap]; exact hc)
    have hmul := interMult_pullback_eq_mul φ γ δ himg h
    rw [← natCast_natInterMult γ hφh, ← natCast_natInterMult δ hh, ← Nat.cast_mul,
      Nat.cast_inj] at hmul
    exact hmul

/-- When `φ : B →ₐ[ℂ] A` is module-finite (`φ.Finite`), `ℂ{t}` is a finite module over the image
subalgebra `(inducedDVRHom φ γ δ himg).range`. -/
theorem moduleFinite_over_inducedRange (hfin : φ.Finite) :
    Module.Finite (inducedDVRHom φ γ δ himg).range (analyticGerms ℂ (0 : ℂ)) := by
  classical
  let : Algebra B A := φ.toRingHom.toAlgebra
  have : Module.Finite B A := hfin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := A)
  have : Module.Finite γ.param.range (analyticGerms ℂ (0 : ℂ)) := γ.moduleFinite_over_range
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := γ.param.range) (M := analyticGerms ℂ (0 : ℂ))
  refine Module.Finite.of_fg_top ⟨(s ×ˢ t).image (fun p ↦ γ.param p.1 * p.2),
    eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hxt : x ∈ Submodule.span γ.param.range (t : Set (analyticGerms ℂ (0 : ℂ))) := by
    rw [ht]; trivial
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hxt
  have ha : ∀ j : analyticGerms ℂ (0 : ℂ), ∃ b : A → B,
      γ.param (∑ i ∈ s, φ (b i) * i) = (c j).1 := fun j ↦ by
    obtain ⟨a, ha⟩ := (c j).2; change γ.param a = (c j).1 at ha
    have has : a ∈ Submodule.span B (s : Set A) := by rw [hs]; trivial
    obtain ⟨b, -, hb⟩ := Submodule.mem_span_finset.mp has
    exact ⟨b, by rw [show ∑ i ∈ s, φ (b i) * i = ∑ i ∈ s, b i • i from rfl, hb, ha]⟩
  choose b hb using ha
  have hx_eq : x = ∑ p ∈ s ×ˢ t,
      (⟨inducedDVRHom φ γ δ himg (δ.param (b p.2 p.1)),
        AlgHom.mem_range_self _ _⟩ : (inducedDVRHom φ γ δ himg).range) •
        (γ.param p.1 * p.2) := by
    rw [← hc]
    calc ∑ j ∈ t, c j • j
        = ∑ j ∈ t, γ.param (∑ i ∈ s, φ (b j i) * i) * j :=
          Finset.sum_congr rfl fun j _ ↦ by change (c j).1 * j = _; rw [hb j]
      _ = ∑ j ∈ t, ∑ i ∈ s, γ.param (φ (b j i)) * (γ.param i * j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
      _ = ∑ p ∈ s ×ˢ t, γ.param (φ (b p.2 p.1)) * (γ.param p.1 * p.2) := by
          rw [Finset.sum_product_right]
      _ = _ := Finset.sum_congr rfl fun p _ ↦ by
          change _ = inducedDVRHom φ γ δ himg (δ.param (b p.2 p.1)) * (γ.param p.1 * p.2)
          rw [inducedDVRHom_param]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun p hp ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hp))

/-- When `φ : B →ₐ[ℂ] A` is module-finite (`φ.Finite`), `inducedDVRHom φ γ δ himg` is
module-finite. -/
theorem finite_inducedDVRHom (hfin : φ.Finite) : (inducedDVRHom φ γ δ himg).Finite := by
  let ι := inducedDVRHom φ γ δ himg
  let e_iso : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] ι.range :=
    AlgEquiv.ofInjective ι (inducedDVRHom_injective φ γ δ himg)
  have hcomp : ι.toRingHom = (algebraMap ι.range (analyticGerms ℂ (0 : ℂ))).comp e_iso.toRingHom :=
    RingHom.ext fun _ ↦ rfl
  rw [AlgHom.Finite, hcomp]
  have hf2 : RingHom.Finite (algebraMap ι.range (analyticGerms ℂ (0 : ℂ))) := by
    rw [RingHom.finite_algebraMap]
    exact moduleFinite_over_inducedRange φ γ δ himg hfin
  exact hf2.comp (RingHom.Finite.of_surjective _ e_iso.surjective)

/-- The canonical fraction-field embedding `Frac(B ⧸ δ.branchPrime) →ₐ[ℂ] Frac(A ⧸ γ.branchPrime)`
induced by `φ` when `δ.branchPrime = φ⁻¹(γ.branchPrime)`. -/
noncomputable def branchQuotientFracHom :
    FractionRing (B ⧸ δ.branchPrime) →ₐ[ℂ] FractionRing (A ⧸ γ.branchPrime) :=
  let g : (B ⧸ δ.branchPrime) →ₐ[ℂ] FractionRing (A ⧸ γ.branchPrime) :=
    (IsScalarTower.toAlgHom ℂ (A ⧸ γ.branchPrime) (FractionRing (A ⧸ γ.branchPrime))).comp
      (branchQuotientMap φ γ δ himg)
  have hginj : Function.Injective g := fun _ _ h ↦
    branchQuotientMap_injective φ γ δ himg <|
      IsFractionRing.injective (A ⧸ γ.branchPrime) (FractionRing (A ⧸ γ.branchPrime)) h
  IsFractionRing.liftAlgHom hginj

/-- Evaluation of `branchQuotientFracHom` on the quotient residue of `b : B`. -/
@[simp, grind =]
theorem branchQuotientFracHom_mk (b : B) :
    branchQuotientFracHom φ γ δ himg
        (algebraMap (B ⧸ δ.branchPrime) _ (Ideal.Quotient.mk δ.branchPrime b)) =
      algebraMap (A ⧸ γ.branchPrime) _ (Ideal.Quotient.mk γ.branchPrime (φ b)) :=
  IsFractionRing.lift_algebraMap (A := B ⧸ δ.branchPrime)
    (K := FractionRing (B ⧸ δ.branchPrime)) (L := FractionRing (A ⧸ γ.branchPrime))
    (g := ((IsScalarTower.toAlgHom ℂ (A ⧸ γ.branchPrime) (FractionRing (A ⧸ γ.branchPrime))).comp
      (branchQuotientMap φ γ δ himg)).toRingHom)
    (fun _ _ h ↦ branchQuotientMap_injective φ γ δ himg <|
      IsFractionRing.injective (A ⧸ γ.branchPrime) (FractionRing (A ⧸ γ.branchPrime)) h)
    (Ideal.Quotient.mk δ.branchPrime b)

private theorem ramificationIdx_eq_finrank_dvr_subalgebra
    (S : Subalgebra ℂ (analyticGerms ℂ (0 : ℂ))) [hdvr : IsDiscreteValuationRing S]
    [Module.Finite S (analyticGerms ℂ (0 : ℂ))] :
    (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ))).ramificationIdx S =
      Module.finrank S (analyticGerms ℂ (0 : ℂ)) := by
  have : IsDedekindDomain S :=
    ((IsDiscreteValuationRing.TFAE S (IsDiscreteValuationRing.not_isField S)).out 1 3).mp hdvr
  have htf : Module.IsTorsionFree S (analyticGerms ℂ (0 : ℂ)) :=
    (faithfulSMul_iff_algebraMap_injective S (analyticGerms ℂ (0 : ℂ))).mpr
      Subtype.val_injective |>.to_isTorsionFree
  have : Module.Flat S (analyticGerms ℂ (0 : ℂ)) := by
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact htf
  have : IsLocalHom (algebraMap S (analyticGerms ℂ (0 : ℂ))) := isLocalHom_of_localEval S.val
  have hm_over : (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ))).LiesOver
      (IsLocalRing.maximalIdeal S) := ⟨(IsLocalRing.maximalIdeal_comap _).symm⟩
  have huniq : ∀ q : (IsLocalRing.maximalIdeal S).primesOver (analyticGerms ℂ (0 : ℂ)),
      q.1 = IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ)) := by
    intro ⟨q, hqp, hqo⟩
    have hq_ne : q ≠ ⊥ := by
      intro hbot
      apply IsDiscreteValuationRing.not_a_field S
      rw [hqo.over, hbot, Ideal.under_def, Ideal.comap_bot_of_injective _ Subtype.val_injective]
    exact IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal hqp hq_ne)
  let : Fintype ((IsLocalRing.maximalIdeal S).primesOver (analyticGerms ℂ (0 : ℂ))) :=
    ⟨{⟨IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ)), inferInstance, hm_over⟩},
      fun q ↦ Finset.mem_singleton.mpr (Subtype.ext (huniq q))⟩
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (IsLocalRing.maximalIdeal S)
    (analyticGerms ℂ (0 : ℂ))
  rw [Finset.sum_eq_single_of_mem ⟨_, inferInstance, hm_over⟩ (Finset.mem_univ _)
    (fun q _ hq ↦ (hq (Subtype.ext (huniq q))).elim)] at hsum
  have hinertia : (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ))).inertiaDeg S = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal S)
      (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ)))]
    let : Field (S ⧸ IsLocalRing.maximalIdeal S) := Ideal.Quotient.field _
    let : Field (analyticGerms ℂ (0 : ℂ) ⧸ IsLocalRing.maximalIdeal _) := Ideal.Quotient.field _
    refine Module.finrank_of_bijective_algebraMap ⟨RingHom.injective _, fun w ↦ ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
    let c := localEval (analyticGerms ℂ (0 : ℂ)) f
    refine ⟨Ideal.Quotient.mk _ (algebraMap ℂ S c), ?_⟩
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ)))
      (algebraMap ℂ (analyticGerms ℂ (0 : ℂ)) c) = _
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    change _ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : ℂ))
    rw [mem_maximalIdeal_iff_localEval_eq_zero, map_sub, localEval_algebraMap, sub_self]
  rwa [hinertia, mul_one] at hsum

private noncomputable def branchQuotientEquivRange {C : Type*} [CommRing C] [IsDomain C]
    [IsLocalRing C] [Algebra ℂ C] [IsComplexResidueLocal C] (η : AnalyticBranch C) :
    (C ⧸ η.branchPrime) ≃ₐ[ℂ] η.param.range :=
  Ideal.quotientKerEquivRange η.param

private noncomputable def branchFracEquivMero {C : Type*} [CommRing C] [IsDomain C]
    [IsLocalRing C] [Algebra ℂ C] [IsComplexResidueLocal C] (η : AnalyticBranch C) :
    FractionRing (C ⧸ η.branchPrime) ≃ₐ[ℂ] meromorphicGerms ℂ (0 : ℂ) :=
  (IsFractionRing.algEquivOfAlgEquiv (branchQuotientEquivRange η)).trans
    η.fractionRingRangeEquivMeromorphic

private theorem branchFracEquivMero_mk {C : Type*} [CommRing C] [IsDomain C] [IsLocalRing C]
    [Algebra ℂ C] [IsComplexResidueLocal C] (η : AnalyticBranch C) (c : C) :
    branchFracEquivMero η (algebraMap (C ⧸ η.branchPrime) _ (Ideal.Quotient.mk η.branchPrime c)) =
      toMeromorphicGerms (0 : ℂ) (η.param c) := by
  dsimp only [branchFracEquivMero, AlgEquiv.trans_apply]
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  have hmk : branchQuotientEquivRange η (Ideal.Quotient.mk η.branchPrime c) =
      ⟨η.param c, c, rfl⟩ := Subtype.ext rfl
  rw [hmk, η.fractionRingRangeEquivMeromorphic_algebraMap]

/-- **Degree identity** (`Proposition 1.1`): when `φ : B →ₐ[ℂ] A` is module-finite (`φ.Finite`),
`branchDirectImageDegree φ γ δ himg` equals the fraction-field degree
`[Frac(A ⧸ γ.branchPrime) : Frac(B ⧸ δ.branchPrime)]`. -/
theorem branchDirectImageDegree_eq_finrank (hfin : φ.Finite) :
    branchDirectImageDegree φ γ δ himg =
      Module.finrank (branchQuotientFracHom φ γ δ himg).toRingHom.fieldRange
        (FractionRing (A ⧸ γ.branchPrime)) := by
  let ι := inducedDVRHom φ γ δ himg
  let e_iso : analyticGerms ℂ (0 : ℂ) ≃ₐ[ℂ] ι.range :=
    AlgEquiv.ofInjective ι (inducedDVRHom_injective φ γ δ himg)
  have : IsDiscreteValuationRing ι.range :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e_iso.toRingEquiv
  have : Module.Finite ι.range (analyticGerms ℂ (0 : ℂ)) :=
    moduleFinite_over_inducedRange φ γ δ himg hfin
  have hsum : branchDirectImageDegree φ γ δ himg =
      Module.finrank ι.range (analyticGerms ℂ (0 : ℂ)) :=
    ramificationIdx_eq_finrank_dvr_subalgebra ι.range
  let f_mero := branchMeroEndo φ γ δ himg
  let M_sub := f_mero.toRingHom.fieldRange
  let : Algebra ι.range M_sub :=
    RingHom.toAlgebra
      { toFun := fun r ↦ ⟨toMeromorphicGerms (0 : ℂ) r.1, by
          obtain ⟨ψ, hψ⟩ := r.2
          exact ⟨toMeromorphicGerms (0 : ℂ) ψ,
            (toMeromorphicGerms_inducedDVRHom φ γ δ himg ψ).symm.trans
              (congrArg (toMeromorphicGerms (0 : ℂ)) hψ)⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  have : IsScalarTower ι.range M_sub (meromorphicGerms ℂ (0 : ℂ)) :=
    ⟨fun r m z ↦ mul_assoc (toMeromorphicGerms (0 : ℂ) r.1) m.1 z⟩
  have : IsLocalization (nonZeroDivisors ι.range) M_sub := by
    have hinj : Function.Injective (algebraMap ι.range M_sub) := fun r₁ r₂ h ↦
      Subtype.val_injective (toMeromorphicGerms_injective (0 : ℂ) (congrArg Subtype.val h))
    have : FaithfulSMul ι.range M_sub := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    refine IsFractionRing.of_field ι.range M_sub fun z ↦ ?_
    obtain ⟨w, hw⟩ := z.2
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := analyticGerms ℂ (0 : ℂ)) w
    refine ⟨⟨ι x, x, rfl⟩, ⟨ι y, y, rfl⟩, Subtype.ext ?_⟩
    change z.1 = toMeromorphicGerms (0 : ℂ) (ι x) / toMeromorphicGerms (0 : ℂ) (ι y)
    rw [← hw, toMeromorphicGerms_inducedDVRHom, toMeromorphicGerms_inducedDVRHom]
    exact map_div₀ f_mero _ _
  have hfin_M : branchDirectImageDegree φ γ δ himg =
      Module.finrank M_sub (meromorphicGerms ℂ (0 : ℂ)) :=
    hsum.trans (IsFractionRing.finrank_eq ι.range M_sub (analyticGerms ℂ (0 : ℂ))
      (meromorphicGerms ℂ (0 : ℂ))).symm
  rw [hfin_M]
  let eA := branchFracEquivMero γ
  let eB := branchFracEquivMero δ
  have hcomm : ∀ z : FractionRing (B ⧸ δ.branchPrime),
      eA (branchQuotientFracHom φ γ δ himg z) = f_mero (eB z) := by
    have hring : eA.toRingHom.comp (branchQuotientFracHom φ γ δ himg).toRingHom =
        f_mero.toRingHom.comp eB.toRingHom :=
      IsFractionRing.ringHom_ext (A := B ⧸ δ.branchPrime) fun x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change eA (branchQuotientFracHom φ γ δ himg
            (algebraMap (B ⧸ δ.branchPrime) _ (Ideal.Quotient.mk δ.branchPrime b))) =
          f_mero (eB (algebraMap (B ⧸ δ.branchPrime) _ (Ideal.Quotient.mk δ.branchPrime b)))
        rw [branchQuotientFracHom_mk, branchFracEquivMero_mk, branchFracEquivMero_mk]
        exact (branchMeroEndo_param φ γ δ himg b).symm
    exact fun z ↦ DFunLike.congr_fun hring z
  let e_sub : (branchQuotientFracHom φ γ δ himg).toRingHom.fieldRange ≃+* M_sub :=
    { toFun := fun w ↦ ⟨eA w.1, by
        obtain ⟨z, hz⟩ := w.2; exact ⟨eB z, (hcomm z).symm.trans (congrArg eA hz)⟩⟩
      invFun := fun m ↦ ⟨eA.symm m.1, by
        obtain ⟨u, hu⟩ := m.2
        refine ⟨eB.symm u, eA.injective ?_⟩
        change eA (branchQuotientFracHom φ γ δ himg (eB.symm u)) = eA (eA.symm m.1)
        rw [eA.apply_symm_apply, hcomm, eB.apply_symm_apply]; exact hu⟩
      left_inv := fun w ↦ Subtype.ext (eA.symm_apply_apply w.1)
      right_inv := fun m ↦ Subtype.ext (eA.apply_symm_apply m.1)
      map_mul' := fun w₁ w₂ ↦ Subtype.ext (map_mul eA w₁.1 w₂.1)
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add eA w₁.1 w₂.1) }
  exact (Algebra.finrank_eq_of_equiv_equiv e_sub eA.toRingEquiv (RingHom.ext fun _ ↦ rfl)).symm

end ProjectionFormula

section WeilDivisorExtension

open AnalyticBranch

/-- Linear extension of `natInterMult` to formal `ℤ`-divisors of analytic branches (`WeilDivisor
(AnalyticBranch A) →+ ℤ`). -/
noncomputable def divisorInterMult {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℂ A] [IsComplexResidueLocal A] (h : A) :
    TauCeti.AlgebraicGeometry.WeilDivisor (AnalyticBranch A) →+ ℤ :=
  (Finsupp.linearCombination ℤ (fun γ : AnalyticBranch A ↦ (γ.natInterMult h : ℤ))).toAddMonoidHom

/-- Definitional unfolding of `divisorInterMult`. -/
theorem divisorInterMult_def {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℂ A] [IsComplexResidueLocal A] (h : A)
    (D : TauCeti.AlgebraicGeometry.WeilDivisor (AnalyticBranch A)) :
    divisorInterMult h D = D.sum fun γ c ↦ c * (γ.natInterMult h : ℤ) := by
  simp [divisorInterMult, Finsupp.linearCombination_apply]

/-- Evaluation of `divisorInterMult` on a point divisor `WeilDivisor.ofPoint γ`. -/
@[simp, grind =]
theorem divisorInterMult_ofPoint {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℂ A] [IsComplexResidueLocal A] (h : A) (γ : AnalyticBranch A) :
    divisorInterMult h (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint γ) =
      (γ.natInterMult h : ℤ) := by
  have hof : TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint γ = Finsupp.single γ (1 : ℤ) :=
    (one_smul ℤ _).symm.trans
      (TauCeti.AlgebraicGeometry.WeilDivisor.single_eq_zsmul_ofPoint γ 1).symm
  rw [divisorInterMult_def, hof]; simp

section PushforwardDivisor

variable {B A : Type*} [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℂ B]
  [IsComplexResidueLocal B] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A] (φ : B →ₐ[ℂ] A) (π : AnalyticBranch A → AnalyticBranch B)
  (hπ : ∀ γ, (π γ).branchPrime = γ.branchPrime.comap φ.toRingHom)

/-- Weighted pushforward of a `WeilDivisor` of analytic branches along `φ : B →ₐ[ℂ] A` given a
branch correspondence `π` with `hπ`. -/
noncomputable def branchDivisorPushforward :
    TauCeti.AlgebraicGeometry.WeilDivisor (AnalyticBranch A) →+
      TauCeti.AlgebraicGeometry.WeilDivisor (AnalyticBranch B) :=
  (Finsupp.lsum (R := ℤ) (M := ℤ) ℤ fun γ : AnalyticBranch A ↦
    (branchDirectImageDegree φ γ (π γ) (hπ γ) : ℤ) •
      (LinearMap.toSpanSingleton ℤ (TauCeti.AlgebraicGeometry.WeilDivisor (AnalyticBranch B))
        (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (π γ)))).toAddMonoidHom

/-- Evaluation of `branchDivisorPushforward` on a point divisor `WeilDivisor.ofPoint γ`. -/
@[simp, grind =]
theorem branchDivisorPushforward_ofPoint (γ : AnalyticBranch A) :
    branchDivisorPushforward φ π hπ (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint γ) =
      (branchDirectImageDegree φ γ (π γ) (hπ γ) : ℤ) •
        TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (π γ) := by
  have hof : TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint γ = Finsupp.single γ (1 : ℤ) :=
    (one_smul ℤ _).symm.trans
      (TauCeti.AlgebraicGeometry.WeilDivisor.single_eq_zsmul_ofPoint γ 1).symm
  rw [branchDivisorPushforward, hof]; simp

/-- **Divisor-level projection formula** for `WeilDivisor (AnalyticBranch A)` via `Finsupp`
linearity: `I_z(φ^* h, D) = I_0(h, φ_* D)`. -/
theorem divisorInterMult_pullback_eq_pushforward
    (D : TauCeti.AlgebraicGeometry.WeilDivisor (AnalyticBranch A)) (h : B) :
    divisorInterMult (φ h) D = divisorInterMult h (branchDivisorPushforward φ π hπ D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single γ c =>
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul,
      map_zsmul, branchDivisorPushforward_ofPoint, map_zsmul, divisorInterMult_ofPoint,
      divisorInterMult_ofPoint, natInterMult_pullback_eq_mul φ γ (π γ) (hπ γ) h, Nat.cast_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_comm (branchDirectImageDegree φ γ (π γ) (hπ γ) : ℤ)]

end PushforwardDivisor

end WeilDivisorExtension

section CoordinateWitnesses

/-- The `i`-th planar coordinate germ `[z ↦ z i]_0` in `analyticGerms ℂ (0 : Fin 2 → ℂ)`. -/
noncomputable def planeCoordGerm (i : Fin 2) : analyticGerms ℂ (0 : Fin 2 → ℂ) :=
  coordGerm (0 : Fin 2 → ℂ) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i)

/-- Definitional unfolding of `planeCoordGerm`. -/
theorem planeCoordGerm_def (i : Fin 2) : planeCoordGerm i =
    coordGerm (0 : Fin 2 → ℂ) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i) := rfl

private lemma planeCoordGerm_ne_zero (i : Fin 2) : planeCoordGerm i ≠ 0 := fun h0 ↦ by
  have hev := congrArg (fun L : StrongDual ℂ (Fin 2 → ℂ) ↦ L (Pi.single i (1 : ℂ)))
    (congrArg (germFDeriv (0 : Fin 2 → ℂ)) h0)
  rw [planeCoordGerm_def, germFDeriv_coordGerm, map_zero] at hev; simp at hev

private lemma pullback_planeCoordGerm (i j : Fin 2) :
    pullbackAlgHom (fun t : ℂ ↦ t • Pi.single i (1 : ℂ))
        (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _) (planeCoordGerm j) =
      if j = i then uniformizer (0 : ℂ) else 0 := by
  rw [planeCoordGerm_def, coordGerm_def, pullbackAlgHom_apply, pullback_ofAnalyticAt]
  split_ifs with hji
  · subst hji; rw [uniformizer_def]; exact ofAnalyticAt_congr (.of_forall fun _ ↦ by simp)
  · rw [← ofAnalyticAt_zero]; exact ofAnalyticAt_congr (.of_forall fun _ ↦ by simp [hji])

/-- Coordinate axis branch `t ↦ t • e_i` on `TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)`. -/
noncomputable def coordAxisBranch (i j : Fin 2) (hne : j ≠ i) :
    AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)) where
  param := pullbackAlgHom (fun t : ℂ ↦ t • Pi.single i (1 : ℂ))
    (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _)
  ker_ne_bot := by
    rw [Submodule.ne_bot_iff]
    exact ⟨planeCoordGerm j, by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pullback_planeCoordGerm,
        ite_eq_right hne], planeCoordGerm_ne_zero j⟩
  ker_ne_maximalIdeal := fun heq ↦ by
    have hmem : planeCoordGerm i ∈ RingHom.ker (pullbackAlgHom (fun t : ℂ ↦ t • Pi.single i (1 : ℂ))
        (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _)).toRingHom :=
      heq ▸ mem_maximalIdeal_iff.mpr (by rw [planeCoordGerm_def, eval_coordGerm])
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pullback_planeCoordGerm,
      ite_eq_left rfl] at hmem
    exact uniformizer_ne_zero (0 : ℂ) hmem
  finite_quotient_range := by
    let p_i : analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : ℂ) :=
      pullbackAlgHom (fun t : ℂ ↦ t • Pi.single i (1 : ℂ))
        (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _)
    have hsurj : Function.Surjective p_i := fun ψ ↦ by
      obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt ψ
      refine ⟨ofAnalyticAt _ (hf.comp_of_eq
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt 0) rfl), ?_⟩
      rw [pullbackAlgHom_apply, pullback_ofAnalyticAt]
      exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)
    refine Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective p_i.range.toSubmodule x
    obtain ⟨φ, rfl⟩ := hsurj ψ
    have hzero : Submodule.Quotient.mk (p := p_i.range.toSubmodule) (p_i φ) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩
    rw [hzero]; exact Submodule.zero_mem _

/-- Parametrization pullback of `coordAxisBranch i j hne`. -/
@[simp, grind =]
theorem coordAxisBranch_param (i j : Fin 2) (hne : j ≠ i) :
    (coordAxisBranch i j hne).param = pullbackAlgHom (fun t : ℂ ↦ t • Pi.single i (1 : ℂ))
      (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _) := rfl

/-- Horizontal coordinate axis branch `t ↦ (t, 0)` on `analyticGerms ℂ (0 : Fin 2 → ℂ)`. -/
noncomputable def coordBranchX : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)) :=
  coordAxisBranch 0 1 (by decide)

/-- Definitional unfolding of `coordBranchX`. -/
theorem coordBranchX_def : coordBranchX = coordAxisBranch 0 1 (by decide) := rfl

/-- Vertical coordinate axis branch `t ↦ (0, t)` on `analyticGerms ℂ (0 : Fin 2 → ℂ)`. -/
noncomputable def coordBranchY : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)) :=
  coordAxisBranch 1 0 (by decide)

/-- Definitional unfolding of `coordBranchY`. -/
theorem coordBranchY_def : coordBranchY = coordAxisBranch 1 0 (by decide) := rfl

/-- The horizontal and vertical coordinate axis branches are distinct. -/
theorem coordBranchX_ne_coordBranchY : coordBranchX ≠ coordBranchY := by
  intro heq
  have h1 : planeCoordGerm 0 ∈ coordBranchY.branchPrime := by
    rw [AnalyticBranch.mem_branchPrime_iff, coordBranchY_def, coordAxisBranch_param,
      pullback_planeCoordGerm, ite_eq_right (by decide)]
  rw [← heq, AnalyticBranch.mem_branchPrime_iff, coordBranchX_def, coordAxisBranch_param,
    pullback_planeCoordGerm, ite_eq_left rfl] at h1
  exact uniformizer_ne_zero (0 : ℂ) h1

/-- Concrete intersection multiplicities of the planar coordinates with `coordBranchX`:
`I_0(x, coordBranchX) = 1` and `I_0(y, coordBranchX) = ⊤`. -/
theorem interMult_coordBranchX_planeCoordGerm :
    coordBranchX.interMult (planeCoordGerm 0) = 1 ∧
      coordBranchX.interMult (planeCoordGerm 1) = ⊤ :=
  ⟨by rw [AnalyticBranch.interMult_def, coordBranchX_def, coordAxisBranch_param,
        pullback_planeCoordGerm, ite_eq_left rfl, taylorSeriesAlgHom_uniformizer,
        PowerSeries.order_X],
   by rw [AnalyticBranch.interMult_def, coordBranchX_def, coordAxisBranch_param,
        pullback_planeCoordGerm, ite_eq_right (by decide), map_zero, PowerSeries.order_zero]⟩

/-- Smooth coordinate axis branch witness: `coordBranchX` has value semigroup `⊤ = ℕ`. -/
@[simp]
theorem valueSemigroup_coordBranchX : coordBranchX.valueSemigroup = ⊤ :=
  top_unique fun n _ ↦ ⟨planeCoordGerm 0 ^ n, by
    rw [AnalyticBranch.interMult_pow, interMult_coordBranchX_planeCoordGerm.1, nsmul_one]⟩
end CoordinateWitnesses
end AlgebraicGeometry
