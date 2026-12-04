module

public import PaperLib.RingTheory.MvFormalGroup.Hom
public import PaperLib.RingTheory.Spectrum.Maximal
public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import PaperLib.RingTheory.MvPowerSeries.Ideal
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.MvPowerSeries.Ideal
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Group Automorphisms, Power Series Jacobson Radicals, and Maximal Spectrum Bridge

This module bridges the augmentation-ideal, Jacobson-radical, Krull-dimension, and maximal-spectrum
theory of univariate and multivariate formal power series rings with formal coordinate automorphisms
and multivariate formal group translations over arbitrary commutative rings, proved under standard
Lean axioms.

## Main declarations

- **Augmentation ideals and Jacobson radical**:
  `powerSeries_jacobsonRadical_augmentation`, `mvAugmentation_eq_span_X_of_finite`,
  `mvFormalGroupSeries_mem_jacobson`, `formalCoordinate_mem_jacobson`.
- **Strict series, units, formal coordinate automorphisms, and quotient Krull dimension**:
  `powerSeries_eq_X_mul_unit_of_isUnit_coeff_one`, `strictPowerSeries_unit_compInvertible`,
  `mvStrictSeries_isUnit_det`, `mvStrictSeries_isFormalCoordAuto`,
  `MvFormalGroup.MvFormalGroupIso.toAlgEquiv`, `MvFormalGroup.MvFormalGroupIso.isFormalCoordAuto`,
  `formalCoordAlgEquiv_comp_constantCoeff`, `formalCoordAlgEquiv_comap_augIdeal`,
  `formalCoordAlgEquiv_mem_jacobson_iff`, `formalCoordAlgEquiv_ringKrullDim_quotient`.
- **Formal-group translations, maximal-spectrum invariance, and Krull dimension**:
  `formalGroupParamTranslation`, `det_originJacobian_formalGroupParamTranslation`,
  `formalGroupParamTranslationAlgEquiv`, `formalGroupPointTranslation`,
  `formalGroupPointTranslationAlgEquiv`, `mvMaximalSpectrum_formalGroupTranslation_inv`,
  `formalGroupTranslation_ringKrullDim_eq`.
- **Concrete witnesses**:
  `witness_intPowerSeries_jacobson_maxSpec`, `witness_strictQuad_unit_compInvertible`,
  `witness_zmod4_formalGroupTranslation_maxSpec`.
-/

public section

namespace RingTheory.LazardHopfAlgebroidLogInterop

open scoped PowerSeries

/-! ### Augmentation ideals and Jacobson radical bridge -/

section AugmentationJacobson

private theorem mvConstSurj {σ R : Type*} [CommSemiring R] :
    Function.Surjective (MvPowerSeries.constantCoeff (σ := σ) (R := R)) :=
  fun r ↦ ⟨MvPowerSeries.C r, MvPowerSeries.constantCoeff_C r⟩

private theorem mvKerConstLeMax {σ R : Type*} [CommRing R] (M : Ideal (MvPowerSeries σ R))
    [M.IsMaximal] :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≤ M := by
  have hjac : RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≤
      Ring.jacobson (MvPowerSeries σ R) := fun f hf ↦ by
    rw [RingHom.mem_ker] at hf
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    exact fun g ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hf])
  exact hjac.trans ((Ideal.ringJacobson_le_jacobson (I := M)).trans
    (by rw [Ideal.jacobson_eq_self_of_isMaximal]))

private theorem mvMapConstIsMax {σ R : Type*} [CommRing R] (M : Ideal (MvPowerSeries σ R))
    [M.IsMaximal] : (M.map (MvPowerSeries.constantCoeff (σ := σ) (R := R))).IsMaximal :=
  Ideal.IsMaximal.map_of_surjective_of_ker_le mvConstSurj (mvKerConstLeMax M)

private theorem mvComapMapConst {σ R : Type*} [CommRing R] (M : Ideal (MvPowerSeries σ R))
    [M.IsMaximal] :
    (M.map (MvPowerSeries.constantCoeff (σ := σ) (R := R))).comap
        (MvPowerSeries.constantCoeff (σ := σ) (R := R)) = M := by
  rw [Ideal.comap_map_of_surjective'
    (MvPowerSeries.constantCoeff (σ := σ) (R := R)) mvConstSurj M]
  exact sup_of_le_left (mvKerConstLeMax M)

private noncomputable def quotientComapRingEquiv {A : Type*} [CommRing A]
    (e : A ≃+* A) (I : Ideal A) : (A ⧸ I.comap e.toRingHom) ≃+* (A ⧸ I) :=
  let fwd := Ideal.Quotient.lift (I.comap e.toRingHom) ((Ideal.Quotient.mk I).comp e.toRingHom)
    fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let bwd := Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.comap e.toRingHom)).comp e.symm.toRingHom)
    fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by
      change e.toRingHom (e.symm.toRingHom _) ∈ I; simpa using ha)
  { toFun := fwd
    invFun := bwd
    left_inv := Quotient.ind fun a ↦ congrArg (Ideal.Quotient.mk _) (e.symm_apply_apply a)
    right_inv := Quotient.ind fun a ↦ congrArg (Ideal.Quotient.mk _) (e.apply_symm_apply a)
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

/-- **Augmentation and Jacobson radical correspondence**: over any commutative ring `R` and
arbitrary variable index type `σ`, the augmentation ideal `ker (constantCoeff)` contains the span
of the variables, lies inside the Jacobson radical together with every positive power
`(ker constantCoeff)^k` (`k ≥ 1`) and every maximal ideal, and in one variable coincides with `(X)`
inside `Ring.jacobson R⟦X⟧`. -/
theorem powerSeries_jacobsonRadical_augmentation (σ R : Type*) [CommRing R] :
    (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) ≤
        RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R))) ∧
      (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≤
        Ring.jacobson (MvPowerSeries σ R)) ∧
      (∀ k : ℕ, 1 ≤ k →
        (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R))) ^ k ≤
          Ring.jacobson (MvPowerSeries σ R)) ∧
      (∀ M : Ideal (MvPowerSeries σ R), M.IsMaximal →
        RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≤ M) ∧
      (Ideal.span {(PowerSeries.X : R⟦X⟧)} =
        RingHom.ker (PowerSeries.constantCoeff (R := R))) ∧
      (RingHom.ker (PowerSeries.constantCoeff (R := R)) ≤ Ring.jacobson R⟦X⟧) ∧
      (∀ M : Ideal R⟦X⟧, M.IsMaximal → Ideal.span {(PowerSeries.X : R⟦X⟧)} ≤ M) := by
  have hspan : Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) ≤
      RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [RingHom.mem_ker])
  have hjac : RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≤
      Ring.jacobson (MvPowerSeries σ R) := fun f hf ↦ by
    rw [RingHom.mem_ker] at hf
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    exact fun g ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hf])
  have hpow : ∀ k : ℕ, 1 ≤ k →
      (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R))) ^ k ≤
        Ring.jacobson (MvPowerSeries σ R) :=
    fun k hk ↦ (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hk)).trans hjac
  have hmax : ∀ M : Ideal (MvPowerSeries σ R), M.IsMaximal →
      RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≤ M :=
    fun M _ ↦ mvKerConstLeMax M
  have huni_eq : Ideal.span {(PowerSeries.X : R⟦X⟧)} =
      RingHom.ker (PowerSeries.constantCoeff (R := R)) :=
    PowerSeries.ker_constantCoeff.symm
  have huni_jac : RingHom.ker (PowerSeries.constantCoeff (R := R)) ≤ Ring.jacobson R⟦X⟧ :=
    fun f hf ↦ by
      rw [RingHom.mem_ker] at hf; rw [Ring.mem_jacobson_iff]
      exact fun g ↦ PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hf])
  have huni_max : ∀ M : Ideal R⟦X⟧, M.IsMaximal →
      Ideal.span {(PowerSeries.X : R⟦X⟧)} ≤ M := fun M hM ↦ by
    rw [huni_eq]
    exact huni_jac.trans ((Ideal.ringJacobson_le_jacobson (I := M)).trans
      (by rw [Ideal.jacobson_eq_self_of_isMaximal]))
  exact ⟨hspan, hjac, hpow, hmax, huni_eq, huni_jac, huni_max⟩

/-- For finitely many variables, the kernel of `MvPowerSeries.constantCoeff` equals the ideal
generated by all coordinate variables `X i`. -/
theorem mvAugmentation_eq_span_X_of_finite {σ R : Type*} [CommRing R] [Finite σ] :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) =
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) := by
  ext f
  rw [RingHom.mem_ker, MvPowerSeries.mem_span_range_X_iff]

/-- Every component series of a multivariate formal group law lies in the Jacobson radical of
`MvPowerSeries (σ ⊕ σ) R`. -/
theorem mvFormalGroupSeries_mem_jacobson {σ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) (i : σ) :
    F.toSeries i ∈ Ring.jacobson (MvPowerSeries (σ ⊕ σ) R) :=
  (powerSeries_jacobsonRadical_augmentation (σ ⊕ σ) R).2.1 (F.zero_constantCoeff i)

/-- Every formal coordinate power series lies in the Jacobson radical of `R⟦X⟧`. -/
theorem formalCoordinate_mem_jacobson {R : Type*} [CommRing R] (φ : TauCeti.FormalCoordinate R) :
    φ.toPowerSeries ∈ Ring.jacobson R⟦X⟧ :=
  (powerSeries_jacobsonRadical_augmentation Unit R).2.2.2.2.2.1 φ.constantCoeff_toPowerSeries

end AugmentationJacobson

/-! ### Strict power series, units, and formal coordinate automorphisms -/

section StrictFormalCoord

/-- Any formal power series with zero constant term and unit linear coefficient factors as `X * u`
for a unit `u` with constant coefficient `coeff 1 f`. -/
theorem powerSeries_eq_X_mul_unit_of_isUnit_coeff_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf₀ : PowerSeries.constantCoeff f = 0) (hf₁ : IsUnit (PowerSeries.coeff 1 f)) :
    ∃ u : R⟦X⟧ˣ, f = PowerSeries.X * (u : R⟦X⟧) ∧
      PowerSeries.constantCoeff (u : R⟦X⟧) = PowerSeries.coeff 1 f := by
  let u₀ : R⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f
  have hu₀_const : PowerSeries.constantCoeff u₀ = PowerSeries.coeff 1 f := by simp [u₀]
  have hu₀_unit : IsUnit u₀ := PowerSeries.isUnit_iff_constantCoeff.mpr (hu₀_const ▸ hf₁)
  refine ⟨hu₀_unit.unit, ?_, ?_⟩
  · have hsub := PowerSeries.sub_const_eq_X_mul_shift f
    rw [hf₀, map_zero, sub_zero] at hsub
    simpa [u₀, IsUnit.unit_spec] using hsub
  · simpa [IsUnit.unit_spec] using hu₀_const

/-- **Strict power series unit and compositional invertibility theorem**: for `f : R⟦X⟧` with
`constantCoeff f = 0` and `coeff 1 f = 1`, its shifted quotient `u₀` is a unit with `f = X * u₀`,
`f` admits a two-sided compositional inverse `g`, and `f` lifts to a strict
`TauCeti.FormalCoordinate R`. -/
theorem strictPowerSeries_unit_compInvertible {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf₀ : PowerSeries.constantCoeff f = 0) (hf₁ : PowerSeries.coeff 1 f = 1) :
    let u₀ : R⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f
    (IsUnit u₀ ∧ PowerSeries.constantCoeff u₀ = 1 ∧ f = PowerSeries.X * u₀) ∧
      (∃ g : R⟦X⟧, PowerSeries.constantCoeff g = 0 ∧ PowerSeries.coeff 1 g = 1 ∧
        f.subst g = PowerSeries.X ∧ g.subst f = PowerSeries.X) ∧
      (∃ φ : TauCeti.FormalCoordinate R,
        φ.toPowerSeries = f ∧ TauCeti.FormalCoordinate.linearCoeff φ = 1) := by
  intro u₀
  have hu₀_const : PowerSeries.constantCoeff u₀ = 1 := by simpa [u₀] using hf₁
  have hu₀_unit : IsUnit u₀ := PowerSeries.isUnit_iff_constantCoeff.mpr (hu₀_const ▸ isUnit_one)
  have hf_eq : f = PowerSeries.X * u₀ := by
    have hsub := PowerSeries.sub_const_eq_X_mul_shift f
    rw [hf₀, map_zero, sub_zero] at hsub
    exact hsub
  have hf₁_unit : IsUnit (PowerSeries.coeff 1 f) := hf₁ ▸ isUnit_one
  let g := f.substInvOfIsUnit hf₁_unit
  have hg₀ : PowerSeries.constantCoeff g = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit f hf₁_unit
  have hg₁ : PowerSeries.coeff 1 g = 1 := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit]
    have hunit : hf₁_unit.unit = 1 := Units.ext hf₁
    rw [hunit, inv_one, Units.val_one]
  have hfg : f.subst g = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_right f hf₀ hf₁_unit
  have hgf : g.subst f = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left f hf₀ hf₁_unit
  let φ : TauCeti.FormalCoordinate R := ⟨f, hf₀, hf₁_unit⟩
  have hφ_lin : TauCeti.FormalCoordinate.linearCoeff φ = 1 :=
    Units.ext (by simp [φ, TauCeti.FormalCoordinate.val_linearCoeff, hf₁])
  exact ⟨⟨hu₀_unit, hu₀_const, hf_eq⟩, ⟨g, hg₀, hg₁, hfg, hgf⟩, ⟨φ, rfl, hφ_lin⟩⟩

/-- Any family with `originJacobian f = 1` over a finite index type has unit Jacobian
determinant. -/
theorem mvStrictSeries_isUnit_det {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {f : σ → MvPowerSeries σ R} (hfJ : MvPowerSeries.originJacobian f = 1) :
    IsUnit (MvPowerSeries.originJacobian f).det := by
  rw [hfJ, Matrix.det_one]
  exact isUnit_one

/-- Every strict constant-free multivariate series family (`originJacobian f = 1`) over a finite
index type is a formal coordinate automorphism. -/
theorem mvStrictSeries_isFormalCoordAuto {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    {f : σ → MvPowerSeries σ R} (hf₀ : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hfJ : MvPowerSeries.originJacobian f = 1) :
    MvPowerSeries.IsFormalCoordAuto f := by
  cases nonempty_fintype σ
  exact MvPowerSeries.isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨hf₀, mvStrictSeries_isUnit_det hfJ⟩

end StrictFormalCoord

end RingTheory.LazardHopfAlgebroidLogInterop

namespace MvFormalGroup

namespace MvFormalGroupIso

/-- An isomorphism `e : MvFormalGroupIso F G` induces an `R`-algebra automorphism of
`MvPowerSeries σ R` via substitution of `e.toHom.toSeries`. -/
noncomputable def toAlgEquiv {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    {F G : MvFormalGroup σ R} (e : MvFormalGroupIso F G) :
    MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R :=
  AlgEquiv.ofAlgHom
    (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
      e.toHom.zero_constantCoeff))
    (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
      e.invHom.zero_constantCoeff))
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.substAlgHom_apply]
      rw [MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero e.invHom.zero_constantCoeff)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero e.toHom.zero_constantCoeff)]
      simp_rw [← MvPowerSeries.substComp_apply]
      have hcomp : MvPowerSeries.substComp e.invHom.toSeries e.toHom.toSeries =
          MvPowerSeries.X := by
        have h' := congrArg MvFormalGroupHom.toSeries e.inv_comp
        simpa [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries] using h'
      rw [hcomp, MvPowerSeries.subst_self, id_eq])
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.substAlgHom_apply]
      rw [MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero e.toHom.zero_constantCoeff)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero e.invHom.zero_constantCoeff)]
      simp_rw [← MvPowerSeries.substComp_apply]
      have hcomp : MvPowerSeries.substComp e.toHom.toSeries e.invHom.toSeries =
          MvPowerSeries.X := by
        have h' := congrArg MvFormalGroupHom.toSeries e.comp_inv
        simpa [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries] using h'
      rw [hcomp, MvPowerSeries.subst_self, id_eq])

/-- Evaluation formula for `MvFormalGroup.MvFormalGroupIso.toAlgEquiv`. -/
@[simp, grind =]
theorem toAlgEquiv_apply {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    {F G : MvFormalGroup σ R} (e : MvFormalGroupIso F G) (h : MvPowerSeries σ R) :
    e.toAlgEquiv h = MvPowerSeries.subst e.toHom.toSeries h := by
  rw [toAlgEquiv, AlgEquiv.ofAlgHom_apply, MvPowerSeries.substAlgHom_apply]

/-- Inverse evaluation formula for `MvFormalGroup.MvFormalGroupIso.toAlgEquiv`. -/
@[simp, grind =]
theorem toAlgEquiv_symm_apply {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    {F G : MvFormalGroup σ R} (e : MvFormalGroupIso F G) (h : MvPowerSeries σ R) :
    e.toAlgEquiv.symm h = MvPowerSeries.subst e.invHom.toSeries h := by
  rw [toAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, MvPowerSeries.substAlgHom_apply]

/-- Every isomorphism `e : MvFormalGroupIso F G` has a formal coordinate automorphism as its
underlying power-series family `e.toHom.toSeries`. -/
theorem isFormalCoordAuto {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    {F G : MvFormalGroup σ R} (e : MvFormalGroupIso F G) :
    MvPowerSeries.IsFormalCoordAuto e.toHom.toSeries := by
  rw [MvPowerSeries.isFormalCoordAuto_iff]
  refine ⟨e.toHom.zero_constantCoeff, e.invHom.toSeries, e.invHom.zero_constantCoeff, ?_, ?_⟩
  · have h' := congrArg MvFormalGroupHom.toSeries e.comp_inv
    simpa [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries] using h'
  · have h' := congrArg MvFormalGroupHom.toSeries e.inv_comp
    simpa [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries] using h'

end MvFormalGroupIso

end MvFormalGroup

namespace RingTheory.LazardHopfAlgebroidLogInterop

open scoped PowerSeries

section FormalCoordAugmentationKrull

/-- Any formal coordinate automorphism preserves the constant-coefficient ring homomorphism. -/
theorem formalCoordAlgEquiv_comp_constantCoeff {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] {f : σ → MvPowerSeries σ R} (hf₀ : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hdet : IsUnit (MvPowerSeries.originJacobian f).det) :
    (MvPowerSeries.constantCoeff (σ := σ) (R := R)).comp
        (MvPowerSeries.formalCoordAlgEquiv hf₀ hdet).toRingHom =
      MvPowerSeries.constantCoeff := by
  ext h
  change MvPowerSeries.constantCoeff (MvPowerSeries.formalCoordAlgEquiv hf₀ hdet h) =
    MvPowerSeries.constantCoeff h
  rw [MvPowerSeries.formalCoordAlgEquiv_apply]
  simpa using MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hf₀) hf₀ h

/-- Any formal coordinate automorphism fixes the augmentation ideal `ker (constantCoeff)` under
pullback. -/
theorem formalCoordAlgEquiv_comap_augIdeal {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {f : σ → MvPowerSeries σ R} (hf₀ : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hdet : IsUnit (MvPowerSeries.originJacobian f).det) :
    (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R))).comap
        (MvPowerSeries.formalCoordAlgEquiv hf₀ hdet).toRingHom =
      RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) := by
  ext h
  have hcomp := RingHom.congr_fun (formalCoordAlgEquiv_comp_constantCoeff hf₀ hdet) h
  simpa [Ideal.mem_comap, RingHom.mem_ker] using congrArg (· = 0) hcomp

/-- A formal coordinate automorphism preserves membership in the Jacobson radical of
`MvPowerSeries σ R`. -/
theorem formalCoordAlgEquiv_mem_jacobson_iff {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {f : σ → MvPowerSeries σ R} (hf₀ : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hdet : IsUnit (MvPowerSeries.originJacobian f).det) (h : MvPowerSeries σ R) :
    MvPowerSeries.formalCoordAlgEquiv hf₀ hdet h ∈ Ring.jacobson (MvPowerSeries σ R) ↔
      h ∈ Ring.jacobson (MvPowerSeries σ R) := by
  have hcomp := RingHom.congr_fun (formalCoordAlgEquiv_comp_constantCoeff hf₀ hdet) h
  change MvPowerSeries.constantCoeff (MvPowerSeries.formalCoordAlgEquiv hf₀ hdet h) =
    MvPowerSeries.constantCoeff h at hcomp
  rw [MvPowerSeries.mem_jacobson_iff_constantCoeff, MvPowerSeries.mem_jacobson_iff_constantCoeff,
    hcomp]

/-- Any formal coordinate automorphism over a finite variable set preserves quotient Krull
dimensions, fixes the variable ideal `(X_i) = ker (constantCoeff)`, and leaves the quotient Krull
dimension of `MvPowerSeries σ R ⧸ Ideal.span (Set.range X)` equal to `ringKrullDim R`. -/
theorem formalCoordAlgEquiv_ringKrullDim_quotient {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] {f : σ → MvPowerSeries σ R}
    (hf₀ : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hdet : IsUnit (MvPowerSeries.originJacobian f).det) :
    (ringKrullDim (MvPowerSeries σ R ⧸
        Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) = ringKrullDim R) ∧
      ((Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))).comap
          (MvPowerSeries.formalCoordAlgEquiv hf₀ hdet).toRingHom =
        Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ∧
      (∀ I : Ideal (MvPowerSeries σ R),
        ringKrullDim (MvPowerSeries σ R ⧸
            I.comap (MvPowerSeries.formalCoordAlgEquiv hf₀ hdet).toRingHom) =
          ringKrullDim (MvPowerSeries σ R ⧸ I)) := by
  have hdim_quot :
      ringKrullDim (MvPowerSeries σ R ⧸
          Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) = ringKrullDim R := by
    let e : (MvPowerSeries σ R ⧸
          Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ≃+* R :=
      (Ideal.quotEquivOfEq (mvAugmentation_eq_span_X_of_finite (σ := σ) (R := R)).symm).trans
        (RingHom.quotientKerEquivOfSurjective mvConstSurj)
    exact ringKrullDim_eq_of_ringEquiv e
  have hfix_span :
      (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))).comap
          (MvPowerSeries.formalCoordAlgEquiv hf₀ hdet).toRingHom =
        Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) := by
    rw [← mvAugmentation_eq_span_X_of_finite]
    exact formalCoordAlgEquiv_comap_augIdeal hf₀ hdet
  exact ⟨hdim_quot, hfix_span, fun I ↦ ringKrullDim_eq_of_ringEquiv
    (quotientComapRingEquiv (MvPowerSeries.formalCoordAlgEquiv hf₀ hdet).toRingEquiv I)⟩

end FormalCoordAugmentationKrull

/-! ### Formal-group translation automorphisms and maximal spectrum invariance -/

section FormalGroupTranslations

open MvPowerSeries

private theorem substComp_evalPair_of_hasSubst {σ τ υ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) {f g : σ → MvPowerSeries τ R} {h : τ → MvPowerSeries υ R}
    (hf : HasSubst f) (hg : HasSubst g) (hh : HasSubst h) :
    substComp (F.evalPair f g) h = F.evalPair (substComp f h) (substComp g h) := by
  funext i
  rw [substComp_apply, F.evalPair_apply, F.evalPair_apply,
    subst_comp_subst_apply (hf.sumElim hg) hh]
  congr 1; funext s; rcases s with k | k <;> simp [substComp_apply]

private theorem evalPair_assoc_of_hasSubst {σ τ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {f g h : σ → MvPowerSeries τ R}
    (hf : HasSubst f) (hg : HasSubst g) (hh : HasSubst h) :
    F.evalPair (F.evalPair f g) h = F.evalPair f (F.evalPair g h) := by
  let x : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inl i))
  let y : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inr i))
  let z : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inr i)
  let Φ : (σ ⊕ σ) ⊕ σ → MvPowerSeries τ R := Sum.elim (Sum.elim f g) h
  have hΦ : HasSubst Φ := (hf.sumElim hg).sumElim hh
  have hx₀ : ∀ i, constantCoeff (x i) = 0 := fun _ ↦ constantCoeff_X _
  have hy₀ : ∀ i, constantCoeff (y i) = 0 := fun _ ↦ constantCoeff_X _
  have hz₀ : ∀ i, constantCoeff (z i) = 0 := fun _ ↦ constantCoeff_X _
  have hx := hasSubst_of_constantCoeff_zero hx₀
  have hy := hasSubst_of_constantCoeff_zero hy₀
  have hz := hasSubst_of_constantCoeff_zero hz₀
  have hxy := hasSubst_of_constantCoeff_zero (F.constantCoeff_evalPair hx₀ hy₀)
  have hyz := hasSubst_of_constantCoeff_zero (F.constantCoeff_evalPair hy₀ hz₀)
  have hxf : substComp x Φ = f := funext fun i ↦ by simp [x, Φ, substComp_apply, subst_X hΦ]
  have hyg : substComp y Φ = g := funext fun i ↦ by simp [y, Φ, substComp_apply, subst_X hΦ]
  have hzh : substComp z Φ = h := funext fun i ↦ by simp [z, Φ, substComp_apply, subst_X hΦ]
  have hlhs : substComp (F.evalPair (F.evalPair x y) z) Φ = F.evalPair (F.evalPair f g) h := by
    rw [substComp_evalPair_of_hasSubst F hxy hz hΦ, substComp_evalPair_of_hasSubst F hx hy hΦ,
      hxf, hyg, hzh]
  have hrhs : substComp (F.evalPair x (F.evalPair y z)) Φ = F.evalPair f (F.evalPair g h) := by
    rw [substComp_evalPair_of_hasSubst F hx hyz hΦ, substComp_evalPair_of_hasSubst F hy hz hΦ,
      hxf, hyg, hzh]
  rw [← hlhs, ← hrhs]
  exact congrArg (fun u ↦ substComp u Φ) (by simp only [MvFormalGroup.evalPair_def]; exact F.assoc)

private theorem substComp_zero_left_hasSubst {σ τ R : Type*} [CommRing R]
    (f : σ → MvPowerSeries τ R) : substComp (0 : σ → MvPowerSeries σ R) f = 0 :=
  funext fun _ ↦ by
    simp only [substComp_apply, Pi.zero_apply]; rw [← C.map_zero, subst_C, C.map_zero]

private theorem evalPair_zero_right_of_hasSubst {σ τ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {f : σ → MvPowerSeries τ R} (hf : HasSubst f) :
    F.evalPair f 0 = f := by
  have h := substComp_evalPair_of_hasSubst F (f := X) (g := 0)
    HasSubst.X (HasSubst.zero (σ := σ) (τ := σ) (S := R)) hf
  rw [F.evalPair_zero_right, substComp_zero_left_hasSubst] at h
  have hXf : substComp (X : σ → MvPowerSeries σ R) f = f :=
    funext fun i ↦ by rw [substComp_apply, subst_X hf]
  rw [hXf] at h
  exact h.symm

private theorem evalPair_zero_left_of_hasSubst {σ τ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {f : σ → MvPowerSeries τ R} (hf : HasSubst f) :
    F.evalPair 0 f = f := by
  have h := substComp_evalPair_of_hasSubst F (f := 0) (g := X)
    (HasSubst.zero (σ := σ) (τ := σ) (S := R)) HasSubst.X hf
  rw [F.evalPair_zero_left, substComp_zero_left_hasSubst] at h
  have hXf : substComp (X : σ → MvPowerSeries σ R) f = f :=
    funext fun i ↦ by rw [substComp_apply, subst_X hf]
  rw [hXf] at h
  exact h.symm

private theorem evalPair_invSeries_right_of_hasSubst {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {f : σ → MvPowerSeries τ R} (hf : HasSubst f) :
    F.evalPair f (substComp F.invSeries f) = 0 := by
  have hi : HasSubst F.invSeries := hasSubst_of_constantCoeff_zero F.constantCoeff_invSeries
  have h := substComp_evalPair_of_hasSubst F (f := X) (g := F.invSeries) HasSubst.X hi hf
  rw [F.evalPair_invSeries_right, substComp_zero_left_hasSubst] at h
  have hXf : substComp (X : σ → MvPowerSeries σ R) f = f :=
    funext fun i ↦ by rw [substComp_apply, subst_X hf]
  rw [hXf] at h
  exact h.symm

private theorem evalPair_invSeries_left_of_hasSubst {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {f : σ → MvPowerSeries τ R} (hf : HasSubst f) :
    F.evalPair (substComp F.invSeries f) f = 0 := by
  have hi : HasSubst F.invSeries := hasSubst_of_constantCoeff_zero F.constantCoeff_invSeries
  have h := substComp_evalPair_of_hasSubst F (f := F.invSeries) (g := X) hi HasSubst.X hf
  rw [F.evalPair_invSeries_left, substComp_zero_left_hasSubst] at h
  have hXf : substComp (X : σ → MvPowerSeries σ R) f = f :=
    funext fun i ↦ by rw [substComp_apply, subst_X hf]
  rw [hXf] at h
  exact h.symm

/-- **Parameter-bundle formal-group translation**: given `F : MvFormalGroup σ R` and parameter
series `y : σ → MvPowerSeries τ R`, sends `Sum.inl i` to `F(X_inl, y(X_inr))_i` and `Sum.inr j`
to `X (Sum.inr j)`. -/
noncomputable def formalGroupParamTranslation {σ τ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) (y : σ → MvPowerSeries τ R) : σ ⊕ τ → MvPowerSeries (σ ⊕ τ) R :=
  Sum.elim (F.evalPair (fun k ↦ X (Sum.inl k))
    (fun k ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k))) (fun j ↦ X (Sum.inr j))

/-- Definitional formula for `formalGroupParamTranslation`. -/
theorem formalGroupParamTranslation_def {σ τ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) (y : σ → MvPowerSeries τ R) :
    formalGroupParamTranslation F y =
      Sum.elim (F.evalPair (fun k ↦ X (Sum.inl k))
        (fun k ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k)))
        (fun j ↦ X (Sum.inr j)) := by
  rw [formalGroupParamTranslation]

/-- Evaluation of `formalGroupParamTranslation F y` on `Sum.inl i`. -/
@[simp, grind =]
theorem formalGroupParamTranslation_inl {σ τ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) (y : σ → MvPowerSeries τ R) (i : σ) :
    formalGroupParamTranslation F y (Sum.inl i) =
      F.evalPair (fun k ↦ X (Sum.inl k))
        (fun k ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k)) i := by
  rw [formalGroupParamTranslation_def]; rfl

/-- Evaluation of `formalGroupParamTranslation F y` on `Sum.inr j`. -/
@[simp, grind =]
theorem formalGroupParamTranslation_inr {σ τ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) (y : σ → MvPowerSeries τ R) (j : τ) :
    formalGroupParamTranslation F y (Sum.inr j) = X (Sum.inr j) := by
  rw [formalGroupParamTranslation_def]; rfl

/-- When `y` is constant-free, every component of `formalGroupParamTranslation F y` has zero
constant coefficient. -/
theorem constantCoeff_formalGroupParamTranslation {σ τ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) (s : σ ⊕ τ) :
    constantCoeff (formalGroupParamTranslation F y s) = 0 := by
  rcases s with i | j
  · simp only [formalGroupParamTranslation_inl]
    refine F.constantCoeff_evalPair (fun _ ↦ constantCoeff_X _) (fun k ↦ ?_) i
    rw [constantCoeff_rename, hy₀]
  · simp [formalGroupParamTranslation_inr]

/-- Every constant-free parameter translation family satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_formalGroupParamTranslation {σ τ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) : HasSubst (formalGroupParamTranslation F y) := by
  have h1 : HasSubst (fun i ↦ formalGroupParamTranslation F y (Sum.inl i)) :=
    hasSubst_of_constantCoeff_zero
      (fun i ↦ constantCoeff_formalGroupParamTranslation F hy₀ (Sum.inl i))
  have h2 : HasSubst (fun j ↦ formalGroupParamTranslation F y (Sum.inr j)) := by
    change HasSubst (X ∘ (Function.Embedding.inr : τ ↪ σ ⊕ τ))
    exact HasSubst.X_comp (⇑(Function.Embedding.inr : τ ↪ σ ⊕ τ))
  convert h1.sumElim h2 using 1
  ext s; rcases s with i | j <;> rfl

private theorem subst_formalGroupParamTranslation_rename_inr {σ τ R : Type*} [CommRing R]
    [Finite σ] [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) (g : MvPowerSeries τ R) :
    subst (formalGroupParamTranslation F y)
        (rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) g) =
      rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) g := by
  rw [rename_eq_subst, subst_comp_subst_apply
    (HasSubst.X_comp (⇑(Function.Embedding.inr : τ ↪ σ ⊕ τ)))
    (hasSubst_formalGroupParamTranslation F hy₀)]
  congr 1; funext j; simp [subst_X (hasSubst_formalGroupParamTranslation F hy₀)]

/-- Right compositional inverse law for `formalGroupParamTranslation`: translating by `y` and
then by `i_F ∘_subst y` gives `X`. -/
theorem substComp_formalGroupParamTranslation_inv_right {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) :
    substComp (formalGroupParamTranslation F y)
        (formalGroupParamTranslation F (substComp F.invSeries y)) = X := by
  let yInv := substComp F.invSeries y
  have hyInv₀ : ∀ i, constantCoeff (yInv i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp F.invSeries hy₀, F.constantCoeff_invSeries]
  have hTinv := hasSubst_formalGroupParamTranslation F hyInv₀
  have hx_has : HasSubst (fun k : σ ↦ (X (Sum.inl k) : MvPowerSeries (σ ⊕ τ) R)) :=
    hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)
  have hry_has : HasSubst (fun k : σ ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k)) :=
    hasSubst_of_constantCoeff_zero (fun k ↦ by rw [constantCoeff_rename, hy₀])
  have hryInv_has : HasSubst
      (fun k : σ ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (yInv k)) :=
    hasSubst_of_constantCoeff_zero (fun k ↦ by rw [constantCoeff_rename, hyInv₀])
  funext s
  rcases s with i | j
  · rw [substComp_apply, formalGroupParamTranslation_inl]
    have hsc_i := congrFun (substComp_evalPair_of_hasSubst F hx_has hry_has hTinv) i
    rw [substComp_apply] at hsc_i; rw [hsc_i]
    have hXinl : substComp (fun k : σ ↦ (X (Sum.inl k) : MvPowerSeries (σ ⊕ τ) R))
        (formalGroupParamTranslation F yInv) =
        fun k ↦ formalGroupParamTranslation F yInv (Sum.inl k) :=
      funext fun k ↦ by simp [substComp_apply, subst_X hTinv]
    have hreny : substComp (fun k ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k))
        (formalGroupParamTranslation F yInv) =
        fun k ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k) :=
      funext fun k ↦ by
        rw [substComp_apply]; exact subst_formalGroupParamTranslation_rename_inr F hyInv₀ (y k)
    rw [hXinl, hreny]
    have hyInv_ren : (fun k ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (yInv k)) =
        substComp F.invSeries (fun k ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k)) := by
      funext k; simp only [yInv, substComp_apply, rename_eq_subst]
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hy₀)
        (HasSubst.X_comp (⇑(Function.Embedding.inr : τ ↪ σ ⊕ τ)))]
    have hfull : F.evalPair (fun k ↦ formalGroupParamTranslation F yInv (Sum.inl k))
        (fun k ↦ rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k)) =
        fun k ↦ X (Sum.inl k) := by
      change F.evalPair (F.evalPair _ _) _ = _
      rw [evalPair_assoc_of_hasSubst F hx_has hryInv_has hry_has, hyInv_ren,
        evalPair_invSeries_left_of_hasSubst F hry_has]
      exact evalPair_zero_right_of_hasSubst F hx_has
    exact congrFun hfull i
  · rw [substComp_apply, formalGroupParamTranslation_inr, subst_X hTinv,
      formalGroupParamTranslation_inr]

/-- Left compositional inverse law for `formalGroupParamTranslation`: translating by
`i_F ∘_subst y` and then by `y` gives `X`. -/
theorem substComp_formalGroupParamTranslation_inv_left {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) :
    substComp (formalGroupParamTranslation F (substComp F.invSeries y))
        (formalGroupParamTranslation F y) = X := by
  let yInv := substComp F.invSeries y
  have hyInv₀ : ∀ i, constantCoeff (yInv i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp F.invSeries hy₀, F.constantCoeff_invSeries]
  have hyInvInv : substComp F.invSeries yInv = y := by
    rw [← substComp_assoc F.invSeries F.constantCoeff_invSeries hy₀,
      F.substComp_invSeries_invSeries, X_substComp hy₀]
  simpa [yInv, hyInvInv] using substComp_formalGroupParamTranslation_inv_right F hyInv₀

/-- `formalGroupParamTranslation F y` is a formal coordinate automorphism for any constant-free
parameter family `y` over finite `σ` (for arbitrary `τ`). -/
theorem isFormalCoordAuto_formalGroupParamTranslation {σ τ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) :
    IsFormalCoordAuto (formalGroupParamTranslation F y) := by
  cases nonempty_fintype σ
  rw [isFormalCoordAuto_iff]
  refine ⟨constantCoeff_formalGroupParamTranslation F hy₀,
    formalGroupParamTranslation F (substComp F.invSeries y), ?_,
    substComp_formalGroupParamTranslation_inv_right F hy₀,
    substComp_formalGroupParamTranslation_inv_left F hy₀⟩
  exact fun s ↦ constantCoeff_formalGroupParamTranslation F (fun i ↦ by
    rw [constantCoeff_substComp F.invSeries hy₀, F.constantCoeff_invSeries]) s

/-- Entrywise block formula for the origin Jacobian of `formalGroupParamTranslation F y`. -/
theorem originJacobian_formalGroupParamTranslation {σ τ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] [DecidableEq τ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) :
    (∀ i j : σ, originJacobian (formalGroupParamTranslation F y)
        (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0) ∧
      (∀ (i : σ) (l : τ), originJacobian (formalGroupParamTranslation F y)
        (Sum.inl i) (Sum.inr l) = originJacobian y i l) ∧
      (∀ (k : τ) (j : σ), originJacobian (formalGroupParamTranslation F y)
        (Sum.inr k) (Sum.inl j) = 0) ∧
      (∀ k l : τ, originJacobian (formalGroupParamTranslation F y)
        (Sum.inr k) (Sum.inr l) = if k = l then 1 else 0) := by
  have hx₀ : ∀ k : σ, constantCoeff (X (Sum.inl k) : MvPowerSeries (σ ⊕ τ) R) = 0 :=
    fun _ ↦ constantCoeff_X _
  have hry₀ : ∀ k : σ, constantCoeff (rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y k)) = 0 :=
    fun k ↦ by rw [constantCoeff_rename, hy₀]
  have hevalJ := F.originJacobian_evalPair hx₀ hry₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have hij := congrFun (congrFun hevalJ i) (Sum.inl j)
    simp only [Matrix.add_apply, originJacobian_eq_coeff_single] at hij
    have hnot : Finsupp.single (Sum.inl j : σ ⊕ τ) 1 ∉
        Set.range (Finsupp.mapDomain (Function.Embedding.inr : τ ↪ σ ⊕ τ)) := by
      rintro ⟨d, hd⟩
      have h0 := congrArg (fun f : σ ⊕ τ →₀ ℕ ↦ f (Sum.inl j)) hd
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, hx⟩; cases hx),
        Finsupp.single_eq_same] at h0
      exact one_ne_zero h0.symm
    have hren0 : coeff (Finsupp.single (Sum.inl j) 1)
        (rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y i)) = 0 :=
      coeff_rename_eq_zero (⇑(Function.Embedding.inr : τ ↪ σ ⊕ τ)) (y i) hnot
    have hXinl : coeff (Finsupp.single (Sum.inl j : σ ⊕ τ) 1)
        (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R) = if i = j then 1 else 0 := by
      rw [coeff_index_single_X]; simp [eq_comm]
    rw [originJacobian_eq_coeff_single, formalGroupParamTranslation_inl]
    simpa [originJacobian_eq_coeff_single, hren0, hXinl] using hij
  · intro i l
    have hil := congrFun (congrFun hevalJ i) (Sum.inr l)
    simp only [Matrix.add_apply, originJacobian_eq_coeff_single] at hil
    have hemb : Finsupp.single (Sum.inr l : σ ⊕ τ) 1 =
        Finsupp.embDomain (Function.Embedding.inr : τ ↪ σ ⊕ τ) (Finsupp.single l 1) := by
      ext s; rcases s with j | m <;> simp
    have hren : coeff (Finsupp.single (Sum.inr l) 1)
        (rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y i)) = coeff (Finsupp.single l 1) (y i) := by
      rw [hemb]; exact coeff_embDomain_rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) (y i) _
    rw [originJacobian_eq_coeff_single, formalGroupParamTranslation_inl,
      originJacobian_eq_coeff_single]
    simpa [originJacobian_eq_coeff_single, coeff_index_single_X, hren] using hil
  · intro k j
    rw [originJacobian_eq_coeff_single, formalGroupParamTranslation_inr, coeff_index_single_X]; simp
  · intro k l
    rw [originJacobian_eq_coeff_single, formalGroupParamTranslation_inr, coeff_index_single_X]
    simp [eq_comm]

/-- The origin Jacobian determinant of `formalGroupParamTranslation F y` equals `1` whenever
`σ` and `τ` are finite. -/
theorem det_originJacobian_formalGroupParamTranslation {σ τ R : Type*} [CommRing R]
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (F : MvFormalGroup σ R)
    {y : σ → MvPowerSeries τ R} (hy₀ : ∀ i, constantCoeff (y i) = 0) :
    (originJacobian (formalGroupParamTranslation F y)).det = 1 := by
  obtain ⟨h11, h12, h21, h22⟩ := originJacobian_formalGroupParamTranslation F hy₀
  have hblock : originJacobian (formalGroupParamTranslation F y) =
      Matrix.fromBlocks (1 : Matrix σ σ R) (originJacobian y) 0 (1 : Matrix τ τ R) := by
    ext s₁ s₂
    rcases s₁ with i | k <;> rcases s₂ with j | l
    · rw [h11 i j, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    · rw [h12 i l, Matrix.fromBlocks_apply₁₂]
    · rw [h21 k j, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [h22 k l, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- The origin Jacobian determinant of `formalGroupParamTranslation F y` is a unit in `R`
whenever `σ` and `τ` are finite. -/
theorem isUnit_det_originJacobian_formalGroupParamTranslation {σ τ R : Type*} [CommRing R]
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (F : MvFormalGroup σ R)
    {y : σ → MvPowerSeries τ R} (hy₀ : ∀ i, constantCoeff (y i) = 0) :
    IsUnit (originJacobian (formalGroupParamTranslation F y)).det := by
  rw [det_originJacobian_formalGroupParamTranslation F hy₀]
  exact isUnit_one

/-- `R`-algebra automorphism of `MvPowerSeries (σ ⊕ τ) R` induced by the parameter-bundle
formal-group translation `formalGroupParamTranslation F y`. -/
noncomputable def formalGroupParamTranslationAlgEquiv {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries (σ ⊕ τ) R :=
  let yInv := substComp F.invSeries y
  have hyInv₀ : ∀ i, constantCoeff (yInv i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp F.invSeries hy₀, F.constantCoeff_invSeries]
  AlgEquiv.ofAlgHom
    (substAlgHom (hasSubst_formalGroupParamTranslation F hy₀))
    (substAlgHom (hasSubst_formalGroupParamTranslation F hyInv₀))
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_formalGroupParamTranslation F hyInv₀)
        (hasSubst_formalGroupParamTranslation F hy₀)]
      simp_rw [← substComp_apply]
      rw [substComp_formalGroupParamTranslation_inv_left F hy₀, subst_self, id_eq])
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_formalGroupParamTranslation F hy₀)
        (hasSubst_formalGroupParamTranslation F hyInv₀)]
      simp_rw [← substComp_apply]
      rw [substComp_formalGroupParamTranslation_inv_right F hy₀, subst_self, id_eq])

/-- Underlying `R`-algebra homomorphism of `formalGroupParamTranslationAlgEquiv`. -/
theorem formalGroupParamTranslationAlgEquiv_def {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) :
    (formalGroupParamTranslationAlgEquiv F hy₀ :
        MvPowerSeries (σ ⊕ τ) R →ₐ[R] MvPowerSeries (σ ⊕ τ) R) =
      substAlgHom (hasSubst_formalGroupParamTranslation F hy₀) := by
  rw [formalGroupParamTranslationAlgEquiv]; rfl

/-- Evaluation formula for `formalGroupParamTranslationAlgEquiv`. -/
@[simp, grind =]
theorem formalGroupParamTranslationAlgEquiv_apply {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) (h : MvPowerSeries (σ ⊕ τ) R) :
    formalGroupParamTranslationAlgEquiv F hy₀ h = subst (formalGroupParamTranslation F y) h := by
  change (formalGroupParamTranslationAlgEquiv F hy₀ :
    MvPowerSeries (σ ⊕ τ) R →ₐ[R] MvPowerSeries (σ ⊕ τ) R) h = _
  rw [formalGroupParamTranslationAlgEquiv_def, substAlgHom_apply]

/-- Inverse evaluation formula for `formalGroupParamTranslationAlgEquiv`. -/
@[simp, grind =]
theorem formalGroupParamTranslationAlgEquiv_symm_apply {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) (h : MvPowerSeries (σ ⊕ τ) R) :
    (formalGroupParamTranslationAlgEquiv F hy₀).symm h =
      subst (formalGroupParamTranslation F (substComp F.invSeries y)) h := by
  rw [formalGroupParamTranslationAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, substAlgHom_apply]

/-- `formalGroupParamTranslationAlgEquiv` preserves constant coefficients. -/
theorem constantCoeff_formalGroupParamTranslationAlgEquiv {σ τ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
    (hy₀ : ∀ i, constantCoeff (y i) = 0) (h : MvPowerSeries (σ ⊕ τ) R) :
    constantCoeff (formalGroupParamTranslationAlgEquiv F hy₀ h) = constantCoeff h := by
  classical
  rw [formalGroupParamTranslationAlgEquiv_apply,
    constantCoeff_subst (hasSubst_formalGroupParamTranslation F hy₀)]
  refine (finsum_eq_single _ 0 fun d hd ↦ ?_).trans (by simp)
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hd
  have hprod0 : constantCoeff (d.prod fun s n ↦ formalGroupParamTranslation F y s ^ n) = 0 := by
    rw [map_finsuppProd]
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs) ?_
    change constantCoeff (formalGroupParamTranslation F y s ^ d s) = 0
    rw [map_pow, constantCoeff_formalGroupParamTranslation F hy₀ s, zero_pow hs]
  simp [hprod0]

/-- **Nilpotent-point formal-group translation**: given `F : MvFormalGroup σ R` and `b : σ → R`,
evaluates `F(X, C ∘ b)` in `MvPowerSeries σ R`. -/
noncomputable def formalGroupPointTranslation {σ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) (b : σ → R) : σ → MvPowerSeries σ R :=
  F.evalPair X (fun i ↦ C (b i))

/-- Definitional formula for `formalGroupPointTranslation`. -/
theorem formalGroupPointTranslation_def {σ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) (b : σ → R) :
    formalGroupPointTranslation F b = F.evalPair X (fun i ↦ C (b i)) := by
  rw [formalGroupPointTranslation]

/-- Componentwise evaluation formula for `formalGroupPointTranslation`. -/
@[simp, grind =]
theorem formalGroupPointTranslation_apply {σ R : Type*} [CommRing R] [DecidableEq σ]
    (F : MvFormalGroup σ R) (b : σ → R) (i : σ) :
    formalGroupPointTranslation F b i = F.evalPair X (fun j ↦ C (b j)) i := by
  rw [formalGroupPointTranslation_def]

private theorem hasSubst_C_of_isNilpotent {σ R : Type*} [CommRing R] [Finite σ] {b : σ → R}
    (hb : ∀ i, IsNilpotent (b i)) : HasSubst (fun i ↦ (C (b i) : MvPowerSeries σ R)) :=
  hasSubst_of_constantCoeff_nilpotent fun i ↦ by simpa only [constantCoeff_C] using hb i

private theorem substComp_C_eval {σ τ R : Type*} [CommRing R] (b : σ → R)
    (h : σ → MvPowerSeries τ R) :
    substComp (fun j ↦ (C (b j) : MvPowerSeries σ R)) h = fun j ↦ C (b j) :=
  funext fun _ ↦ by rw [substComp_apply, subst_C]

/-- For a nilpotent point `b`, the constant coefficient of `formalGroupPointTranslation F b i`
is `b i`. -/
theorem constantCoeff_formalGroupPointTranslation {σ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i))
    (i : σ) : constantCoeff (formalGroupPointTranslation F b i) = b i := by
  have hC := hasSubst_C_of_isNilpotent hb
  have h0 : HasSubst (0 : σ → MvPowerSeries σ R) := HasSubst.zero (σ := σ) (τ := σ) (S := R)
  have hsc := congrFun (substComp_evalPair_of_hasSubst F HasSubst.X hC h0) i
  have hX0 : substComp (X : σ → MvPowerSeries σ R) (0 : σ → MvPowerSeries σ R) = 0 :=
    funext fun j ↦ by rw [substComp_apply, subst_X h0]
  rw [substComp_apply, hX0, substComp_C_eval, evalPair_zero_left_of_hasSubst F hC] at hsc
  have hsub0 : subst (0 : σ → MvPowerSeries σ R) (formalGroupPointTranslation F b i) =
      C (constantCoeff (formalGroupPointTranslation F b i)) := by
    rw [subst_zero_eq_C_constantCoeff]; simp
  rw [formalGroupPointTranslation_apply]
  exact C_injective (by rw [← formalGroupPointTranslation_apply, ← hsub0]; exact hsc)

/-- A nilpotent-point formal-group translation `formalGroupPointTranslation F b` satisfies
`MvPowerSeries.HasSubst`. -/
theorem hasSubst_formalGroupPointTranslation {σ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)) :
    HasSubst (formalGroupPointTranslation F b) :=
  hasSubst_of_constantCoeff_nilpotent fun i ↦ by
    rw [constantCoeff_formalGroupPointTranslation F hb i]; exact hb i

private theorem evalPair_C_eq_C_constantCoeff {σ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b₁ b₂ : σ → R}
    (hb₁ : ∀ i, IsNilpotent (b₁ i)) (hb₂ : ∀ i, IsNilpotent (b₂ i)) (i : σ) :
    F.evalPair (fun j ↦ (C (b₁ j) : MvPowerSeries σ R)) (fun j ↦ C (b₂ j)) i =
      C (constantCoeff (F.evalPair (fun j ↦ (C (b₁ j) : MvPowerSeries σ R))
        (fun j ↦ C (b₂ j)) i)) := by
  have h0 : HasSubst (0 : σ → MvPowerSeries σ R) := HasSubst.zero (σ := σ) (τ := σ) (S := R)
  have hsc := congrFun (substComp_evalPair_of_hasSubst F (hasSubst_C_of_isNilpotent hb₁)
    (hasSubst_C_of_isNilpotent hb₂) h0) i
  rw [substComp_apply, substComp_C_eval, substComp_C_eval, subst_zero_eq_C_constantCoeff] at hsc
  simpa using hsc.symm

/-- **Formal-group translation group law**: composing two nilpotent-point translations equals
translating by their `F`-sum point. -/
theorem substComp_formalGroupPointTranslation {σ R : Type*} [CommRing R] [Finite σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b₁ b₂ : σ → R}
    (hb₁ : ∀ i, IsNilpotent (b₁ i)) (hb₂ : ∀ i, IsNilpotent (b₂ i)) :
    substComp (formalGroupPointTranslation F b₂) (formalGroupPointTranslation F b₁) =
      formalGroupPointTranslation F (fun i ↦ constantCoeff
        (F.evalPair (fun j ↦ (C (b₁ j) : MvPowerSeries σ R)) (fun j ↦ C (b₂ j)) i)) := by
  have hC₁ := hasSubst_C_of_isNilpotent hb₁
  have hC₂ := hasSubst_C_of_isNilpotent hb₂
  have hT₁ := hasSubst_formalGroupPointTranslation F hb₁
  have hX_T₁ : substComp (X : σ → MvPowerSeries σ R) (formalGroupPointTranslation F b₁) =
      formalGroupPointTranslation F b₁ :=
    funext fun i ↦ by rw [substComp_apply, subst_X hT₁]
  calc
    substComp (formalGroupPointTranslation F b₂) (formalGroupPointTranslation F b₁) =
        F.evalPair (substComp X (formalGroupPointTranslation F b₁))
          (substComp (fun j ↦ C (b₂ j)) (formalGroupPointTranslation F b₁)) :=
      substComp_evalPair_of_hasSubst F HasSubst.X hC₂ hT₁
    _ = F.evalPair (F.evalPair X (fun j ↦ C (b₁ j))) (fun j ↦ C (b₂ j)) := by
      rw [hX_T₁, substComp_C_eval, formalGroupPointTranslation_def]
    _ = F.evalPair X (F.evalPair (fun j ↦ C (b₁ j)) (fun j ↦ C (b₂ j))) :=
      evalPair_assoc_of_hasSubst F HasSubst.X hC₁ hC₂
    _ = formalGroupPointTranslation F (fun i ↦ constantCoeff
          (F.evalPair (fun j ↦ (C (b₁ j) : MvPowerSeries σ R)) (fun j ↦ C (b₂ j)) i)) := by
      rw [formalGroupPointTranslation_def]; congr 1; funext i
      exact evalPair_C_eq_C_constantCoeff F hb₁ hb₂ i

private theorem substComp_invSeries_C_eq_C_constantCoeff {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)) (i : σ) :
    substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i =
      C (constantCoeff (substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i)) := by
  have h0 : HasSubst (0 : σ → MvPowerSeries σ R) := HasSubst.zero (σ := σ) (τ := σ) (S := R)
  have hC0 : (fun j ↦ subst (0 : σ → MvPowerSeries σ R) (C (b j) : MvPowerSeries σ R)) =
      fun j ↦ C (b j) := funext fun _ ↦ subst_C _
  have hsub := subst_comp_subst_apply (hasSubst_C_of_isNilpotent hb) h0 (F.invSeries i)
  rw [hC0, subst_zero_eq_C_constantCoeff] at hsub
  simpa [substComp_apply] using hsub.symm

private theorem isNilpotent_constantCoeff_invSeries_C {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)) (i : σ) :
    IsNilpotent (constantCoeff
      (substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i)) := by
  rw [substComp_apply]
  refine IsNilpotent_subst (hasSubst_C_of_isNilpotent hb) ?_
  rw [F.constantCoeff_invSeries i]; exact IsNilpotent.zero

/-- Right compositional inverse law for `formalGroupPointTranslation` via `F.invSeries`. -/
theorem substComp_formalGroupPointTranslation_inv_right {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)) :
    substComp (formalGroupPointTranslation F b)
        (formalGroupPointTranslation F (fun i ↦ constantCoeff
          (substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i))) = X := by
  let bInv : σ → R := fun i ↦
    constantCoeff (substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i)
  have hC := hasSubst_C_of_isNilpotent hb
  have hbInv : ∀ i, IsNilpotent (bInv i) := isNilpotent_constantCoeff_invSeries_C F hb
  rw [substComp_formalGroupPointTranslation F hbInv hb]
  have hCinv_eq : (fun i ↦ (C (bInv i) : MvPowerSeries σ R)) =
      substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) :=
    funext fun i ↦ (substComp_invSeries_C_eq_C_constantCoeff F hb i).symm
  have heq : formalGroupPointTranslation F (fun i ↦ constantCoeff
      (F.evalPair (fun j ↦ (C (bInv j) : MvPowerSeries σ R)) (fun j ↦ C (b j)) i)) =
      F.evalPair X (F.evalPair (fun i ↦ (C (bInv i) : MvPowerSeries σ R)) (fun j ↦ C (b j))) := by
    rw [formalGroupPointTranslation_def]; congr 1; funext i
    exact (evalPair_C_eq_C_constantCoeff F hbInv hb i).symm
  rw [heq, hCinv_eq, evalPair_invSeries_left_of_hasSubst F hC]
  exact evalPair_zero_right_of_hasSubst F HasSubst.X

/-- Left compositional inverse law for `formalGroupPointTranslation` via `F.invSeries`. -/
theorem substComp_formalGroupPointTranslation_inv_left {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)) :
    substComp (formalGroupPointTranslation F (fun i ↦ constantCoeff
          (substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i)))
        (formalGroupPointTranslation F b) = X := by
  let bInv : σ → R := fun i ↦
    constantCoeff (substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i)
  have hC := hasSubst_C_of_isNilpotent hb
  have hbInv : ∀ i, IsNilpotent (bInv i) := isNilpotent_constantCoeff_invSeries_C F hb
  rw [substComp_formalGroupPointTranslation F hb hbInv]
  have hCinv_eq : (fun i ↦ (C (bInv i) : MvPowerSeries σ R)) =
      substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) :=
    funext fun i ↦ (substComp_invSeries_C_eq_C_constantCoeff F hb i).symm
  have heq : formalGroupPointTranslation F (fun i ↦ constantCoeff
      (F.evalPair (fun j ↦ (C (b j) : MvPowerSeries σ R)) (fun j ↦ C (bInv j)) i)) =
      F.evalPair X (F.evalPair (fun j ↦ (C (b j) : MvPowerSeries σ R))
        (fun i ↦ (C (bInv i) : MvPowerSeries σ R))) := by
    rw [formalGroupPointTranslation_def]; congr 1; funext i
    exact (evalPair_C_eq_C_constantCoeff F hb hbInv i).symm
  rw [heq, hCinv_eq, evalPair_invSeries_right_of_hasSubst F hC]
  exact evalPair_zero_right_of_hasSubst F HasSubst.X

private noncomputable def formalGroupPointInv {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) (b : σ → R) : σ → R :=
  fun i ↦ constantCoeff (substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i)

private theorem isNilpotent_formalGroupPointInv {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)) (i : σ) :
    IsNilpotent (formalGroupPointInv F b i) :=
  isNilpotent_constantCoeff_invSeries_C F hb i

/-- `R`-algebra automorphism of `MvPowerSeries σ R` induced by translation by a nilpotent
point `b` under a multivariate formal group law `F`. -/
noncomputable def formalGroupPointTranslationAlgEquiv {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)) :
    MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R :=
  have hbInv := isNilpotent_formalGroupPointInv F hb
  AlgEquiv.ofAlgHom
    (substAlgHom (hasSubst_formalGroupPointTranslation F hb))
    (substAlgHom (hasSubst_formalGroupPointTranslation F hbInv))
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_formalGroupPointTranslation F hbInv)
        (hasSubst_formalGroupPointTranslation F hb)]
      simp_rw [← substComp_apply]
      have hsub : substComp (formalGroupPointTranslation F (formalGroupPointInv F b))
          (formalGroupPointTranslation F b) = X :=
        substComp_formalGroupPointTranslation_inv_left F hb
      rw [hsub, subst_self, id_eq])
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_formalGroupPointTranslation F hb)
        (hasSubst_formalGroupPointTranslation F hbInv)]
      simp_rw [← substComp_apply]
      have hsub : substComp (formalGroupPointTranslation F b)
          (formalGroupPointTranslation F (formalGroupPointInv F b)) = X :=
        substComp_formalGroupPointTranslation_inv_right F hb
      rw [hsub, subst_self, id_eq])

/-- Underlying `R`-algebra homomorphism of `formalGroupPointTranslationAlgEquiv`. -/
theorem formalGroupPointTranslationAlgEquiv_def {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)) :
    (formalGroupPointTranslationAlgEquiv F hb : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) =
      substAlgHom (hasSubst_formalGroupPointTranslation F hb) := by
  rw [formalGroupPointTranslationAlgEquiv]; rfl

/-- Evaluation formula for `formalGroupPointTranslationAlgEquiv`. -/
@[simp, grind =]
theorem formalGroupPointTranslationAlgEquiv_apply {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i))
    (h : MvPowerSeries σ R) :
    formalGroupPointTranslationAlgEquiv F hb h = subst (formalGroupPointTranslation F b) h := by
  change (formalGroupPointTranslationAlgEquiv F hb :
    MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) h = _
  rw [formalGroupPointTranslationAlgEquiv_def, substAlgHom_apply]

/-- Inverse evaluation formula for `formalGroupPointTranslationAlgEquiv`. -/
@[simp, grind =]
theorem formalGroupPointTranslationAlgEquiv_symm_apply {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i))
    (h : MvPowerSeries σ R) :
    (formalGroupPointTranslationAlgEquiv F hb).symm h =
      subst (formalGroupPointTranslation F (fun i ↦ constantCoeff
        (substComp F.invSeries (fun j ↦ (C (b j) : MvPowerSeries σ R)) i))) h := by
  rw [formalGroupPointTranslationAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, substAlgHom_apply]
  rfl

/-- Although a nilpotent-point formal-group translation shifts constant coefficients, the shift
always lies in the nilradical of `R`. -/
theorem constantCoeff_formalGroupPointTranslation_sub_mem_nilradical {σ R : Type*} [CommRing R]
    [Fintype σ] [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R}
    (hb : ∀ i, IsNilpotent (b i)) (h : MvPowerSeries σ R) :
    constantCoeff (formalGroupPointTranslationAlgEquiv F hb h) - constantCoeff h ∈
      nilradical R := by
  classical
  have ha := hasSubst_formalGroupPointTranslation F hb
  rw [formalGroupPointTranslationAlgEquiv_apply, constantCoeff_subst ha]
  let term : (σ →₀ ℕ) → R := fun d ↦
    coeff d h • constantCoeff (d.prod fun s n ↦ formalGroupPointTranslation F b s ^ n)
  let S : Finset (σ →₀ ℕ) := insert 0 (coeff_subst_finite ha h 0).toFinset
  have hsum : (∑ᶠ d : σ →₀ ℕ, term d) = ∑ d ∈ S, term d :=
    finsum_eq_sum_of_support_subset term fun d hd ↦ Finset.mem_coe.mpr <|
      Finset.mem_insert_of_mem ((coeff_subst_finite ha h 0).mem_toFinset.mpr
        (by simpa [term, coeff_zero_eq_constantCoeff_apply] using hd))
  have h0_term : term 0 = constantCoeff h := by simp [term, coeff_zero_eq_constantCoeff_apply]
  rw [hsum, ← h0_term, ← Finset.sum_erase_add S _ (Finset.mem_insert_self 0 _),
    add_sub_cancel_right]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp (Finset.mem_erase.mp hd).1
  have hprod_nil : constantCoeff
      (d.prod fun t n ↦ formalGroupPointTranslation F b t ^ n) ∈ nilradical R := by
    rw [map_finsuppProd, Finsupp.prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr hs),
      mem_nilradical]
    refine (Commute.all _ _).isNilpotent_mul_right ?_
    change IsNilpotent (constantCoeff (formalGroupPointTranslation F b s ^ d s))
    rw [map_pow, constantCoeff_formalGroupPointTranslation F hb s]
    obtain ⟨m, hm⟩ := hb s
    exact ⟨m, by rw [← pow_mul, mul_comm, pow_mul, hm, zero_pow hs]⟩
  simpa only [term, smul_eq_mul] using Ideal.mul_mem_left _ _ hprod_nil

/-- Nilpotent-point formal-group translations preserve membership in every maximal ideal of
`MvPowerSeries σ R`. -/
theorem formalGroupPointTranslationAlgEquiv_mem_maximalIdeal_iff {σ R : Type*} [CommRing R]
    [Fintype σ] [DecidableEq σ] (F : MvFormalGroup σ R) {b : σ → R}
    (hb : ∀ i, IsNilpotent (b i)) (M : Ideal (MvPowerSeries σ R)) [M.IsMaximal]
    (h : MvPowerSeries σ R) :
    formalGroupPointTranslationAlgEquiv F hb h ∈ M ↔ h ∈ M := by
  let m : Ideal R := M.map (constantCoeff (σ := σ) (R := R))
  have hm_prime : m.IsPrime := (mvMapConstIsMax M).isPrime
  have hdiff : constantCoeff (formalGroupPointTranslationAlgEquiv F hb h) - constantCoeff h ∈ m :=
    nilradical_le_prime m (constantCoeff_formalGroupPointTranslation_sub_mem_nilradical F hb h)
  rw [← mvComapMapConst M, Ideal.mem_comap, Ideal.mem_comap]
  exact ⟨fun he ↦ by simpa [sub_sub_cancel] using Ideal.sub_mem _ he hdiff,
    fun hh ↦ by simpa [sub_add_cancel] using Ideal.add_mem _ hdiff hh⟩

private theorem homeomorphOfRingEquiv_fix_of_constantCoeff_sub_nil {σ R : Type*} [CommRing R]
    (e : MvPowerSeries σ R ≃+* MvPowerSeries σ R)
    (he : ∀ h : MvPowerSeries σ R, constantCoeff (e h) - constantCoeff h ∈ nilradical R) :
    (∀ M : MaximalSpectrum (MvPowerSeries σ R),
      MaximalSpectrum.homeomorphOfRingEquiv e M = M) ∧
      (∀ m : MaximalSpectrum R,
        (m.asIdeal.comap (constantCoeff (σ := σ) (R := R))).comap e.toRingHom =
          m.asIdeal.comap (constantCoeff (σ := σ) (R := R))) := by
  have hfix : ∀ M : MaximalSpectrum (MvPowerSeries σ R),
      MaximalSpectrum.homeomorphOfRingEquiv e M = M := fun M ↦ by
    refine MaximalSpectrum.ext ?_
    rw [MaximalSpectrum.homeomorphOfRingEquiv_apply_asIdeal]
    have hM := M.isMaximal
    let m : Ideal R := M.asIdeal.map (constantCoeff (σ := σ) (R := R))
    have hm_prime : m.IsPrime := (mvMapConstIsMax M.asIdeal).isPrime
    have hmem : ∀ h : MvPowerSeries σ R, constantCoeff (e.symm h) - constantCoeff h ∈ m :=
      fun h ↦ by
      have h1 := nilradical_le_prime m (he (e.symm h))
      rw [e.apply_symm_apply] at h1
      simpa using m.neg_mem h1
    ext h
    rw [Ideal.mem_comap]
    change e.symm.toRingHom h ∈ M.asIdeal ↔ h ∈ M.asIdeal
    rw [← mvComapMapConst M.asIdeal, Ideal.mem_comap, Ideal.mem_comap]
    have hdiff := hmem h
    exact ⟨fun hs ↦ by simpa [sub_sub_cancel] using Ideal.sub_mem _ hs hdiff,
      fun hh ↦ by simpa [sub_add_cancel] using Ideal.add_mem _ hdiff hh⟩
  refine ⟨hfix, fun m ↦ ?_⟩
  have hm_prime : m.asIdeal.IsPrime := m.isMaximal.isPrime
  ext h
  have hdiff : constantCoeff (e.toRingHom h) - constantCoeff h ∈ m.asIdeal :=
    nilradical_le_prime m.asIdeal (he h)
  simp only [Ideal.mem_comap]
  exact ⟨fun heh ↦ by simpa [sub_sub_cancel] using Ideal.sub_mem _ heh hdiff,
    fun hh ↦ by simpa [sub_add_cancel] using Ideal.add_mem _ hdiff hh⟩

/-- **Maximal spectrum invariance under formal-group translations and formal coordinate
automorphisms**: proves exact pointwise invariance of `MaximalSpectrum` and preimage maximal ideals
`m.asIdeal.comap constantCoeff` under:
1. arbitrary multivariate formal coordinate automorphisms `formalCoordAlgEquiv hf₀ hdet`,
2. parameter-bundle formal-group translations `formalGroupParamTranslationAlgEquiv F hy₀`,
3. nilpotent-point formal-group translations `formalGroupPointTranslationAlgEquiv F hb` (even when
   constant coefficients shift by nonzero nilpotents), and
4. one-dimensional formal coordinate automorphisms `φ.substAlgEquiv`. -/
theorem mvMaximalSpectrum_formalGroupTranslation_inv (σ τ R : Type*) [CommRing R] [Fintype σ]
    [DecidableEq σ] :
    (∀ {f : σ → MvPowerSeries σ R} (hf₀ : ∀ i, constantCoeff (f i) = 0)
        (hdet : IsUnit (originJacobian f).det),
      (∀ M : MaximalSpectrum (MvPowerSeries σ R),
        MaximalSpectrum.homeomorphOfRingEquiv
          (formalCoordAlgEquiv hf₀ hdet).toRingEquiv M = M) ∧
      (∀ m : MaximalSpectrum R,
        (m.asIdeal.comap (constantCoeff (σ := σ) (R := R))).comap
            (formalCoordAlgEquiv hf₀ hdet).toRingHom =
          m.asIdeal.comap (constantCoeff (σ := σ) (R := R)))) ∧
    (∀ (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
        (hy₀ : ∀ i, constantCoeff (y i) = 0),
      (∀ M : MaximalSpectrum (MvPowerSeries (σ ⊕ τ) R),
        MaximalSpectrum.homeomorphOfRingEquiv
          (formalGroupParamTranslationAlgEquiv F hy₀).toRingEquiv M = M) ∧
      (∀ m : MaximalSpectrum R,
        (m.asIdeal.comap (constantCoeff (σ := σ ⊕ τ) (R := R))).comap
            (formalGroupParamTranslationAlgEquiv F hy₀).toRingHom =
          m.asIdeal.comap (constantCoeff (σ := σ ⊕ τ) (R := R)))) ∧
    (∀ (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i)),
      (∀ M : MaximalSpectrum (MvPowerSeries σ R),
        MaximalSpectrum.homeomorphOfRingEquiv
          (formalGroupPointTranslationAlgEquiv F hb).toRingEquiv M = M) ∧
      (∀ m : MaximalSpectrum R,
        (m.asIdeal.comap (constantCoeff (σ := σ) (R := R))).comap
            (formalGroupPointTranslationAlgEquiv F hb).toRingHom =
          m.asIdeal.comap (constantCoeff (σ := σ) (R := R)))) ∧
    (∀ (φ : TauCeti.FormalCoordinate R),
      (∀ M : MaximalSpectrum R⟦X⟧,
        MaximalSpectrum.homeomorphOfRingEquiv φ.substAlgEquiv.toRingEquiv M = M) ∧
      (∀ m : MaximalSpectrum R,
        (m.asIdeal.comap (PowerSeries.constantCoeff (R := R))).comap
            φ.substAlgEquiv.toRingHom =
          m.asIdeal.comap (PowerSeries.constantCoeff (R := R)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf₀ hdet
    refine homeomorphOfRingEquiv_fix_of_constantCoeff_sub_nil _ fun h ↦ ?_
    have hcomp := RingHom.congr_fun (formalCoordAlgEquiv_comp_constantCoeff hf₀ hdet) h
    change constantCoeff (formalCoordAlgEquiv hf₀ hdet h) = constantCoeff h at hcomp
    rw [AlgEquiv.coe_toRingEquiv, hcomp, sub_self]; exact zero_mem _
  · intro F y hy₀
    refine homeomorphOfRingEquiv_fix_of_constantCoeff_sub_nil _ fun h ↦ ?_
    rw [AlgEquiv.coe_toRingEquiv, constantCoeff_formalGroupParamTranslationAlgEquiv F hy₀ h,
      sub_self]
    exact zero_mem _
  · intro F b hb
    refine homeomorphOfRingEquiv_fix_of_constantCoeff_sub_nil _ fun h ↦ ?_
    exact constantCoeff_formalGroupPointTranslation_sub_mem_nilradical F hb h
  · intro φ
    refine homeomorphOfRingEquiv_fix_of_constantCoeff_sub_nil φ.substAlgEquiv.toRingEquiv fun h ↦ ?_
    change PowerSeries.constantCoeff (φ.substAlgEquiv h) - PowerSeries.constantCoeff h ∈
      nilradical R
    rw [TauCeti.FormalCoordinate.constantCoeff_substAlgEquiv, sub_self]; exact zero_mem _

/-- Augmentation-ideal and quotient Krull-dimension invariance under formal group isomorphisms,
parameter-bundle translations, nilpotent-point translations, and univariate formal coordinate
automorphisms. -/
theorem formalGroupTranslation_ringKrullDim_eq (σ τ R : Type*) [CommRing R] [Fintype σ]
    [DecidableEq σ] :
    (∀ {F G : MvFormalGroup σ R} (e : MvFormalGroup.MvFormalGroupIso F G)
        (I : Ideal (MvPowerSeries σ R)),
      ringKrullDim (MvPowerSeries σ R ⧸ I.comap e.toAlgEquiv.toRingHom) =
        ringKrullDim (MvPowerSeries σ R ⧸ I)) ∧
    (∀ (F : MvFormalGroup σ R) {y : σ → MvPowerSeries τ R}
        (hy₀ : ∀ i, constantCoeff (y i) = 0),
      (RingHom.ker (constantCoeff (σ := σ ⊕ τ) (R := R))).comap
          (formalGroupParamTranslationAlgEquiv F hy₀).toRingHom =
        RingHom.ker (constantCoeff (σ := σ ⊕ τ) (R := R)) ∧
      (∀ I : Ideal (MvPowerSeries (σ ⊕ τ) R),
        ringKrullDim (MvPowerSeries (σ ⊕ τ) R ⧸
            I.comap (formalGroupParamTranslationAlgEquiv F hy₀).toRingHom) =
          ringKrullDim (MvPowerSeries (σ ⊕ τ) R ⧸ I))) ∧
    (∀ (F : MvFormalGroup σ R) {b : σ → R} (hb : ∀ i, IsNilpotent (b i))
        (I : Ideal (MvPowerSeries σ R)),
      ringKrullDim (MvPowerSeries σ R ⧸
          I.comap (formalGroupPointTranslationAlgEquiv F hb).toRingHom) =
        ringKrullDim (MvPowerSeries σ R ⧸ I)) ∧
    (∀ (φ : TauCeti.FormalCoordinate R),
      (Ideal.span {(PowerSeries.X : R⟦X⟧)}).comap φ.substAlgEquiv.toRingHom =
        Ideal.span {(PowerSeries.X : R⟦X⟧)} ∧
      (∀ I : Ideal R⟦X⟧,
        ringKrullDim (R⟦X⟧ ⧸ I.comap φ.substAlgEquiv.toRingHom) =
          ringKrullDim (R⟦X⟧ ⧸ I))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G e I
    exact ringKrullDim_eq_of_ringEquiv (quotientComapRingEquiv e.toAlgEquiv.toRingEquiv I)
  · intro F y hy₀
    refine ⟨?_, fun I ↦ ringKrullDim_eq_of_ringEquiv
      (quotientComapRingEquiv (formalGroupParamTranslationAlgEquiv F hy₀).toRingEquiv I)⟩
    ext h
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    change constantCoeff (formalGroupParamTranslationAlgEquiv F hy₀ h) = 0 ↔ constantCoeff h = 0
    rw [constantCoeff_formalGroupParamTranslationAlgEquiv F hy₀ h]
  · intro F b hb I
    exact ringKrullDim_eq_of_ringEquiv
      (quotientComapRingEquiv (formalGroupPointTranslationAlgEquiv F hb).toRingEquiv I)
  · intro φ
    refine ⟨?_, fun I ↦ ringKrullDim_eq_of_ringEquiv
      (quotientComapRingEquiv φ.substAlgEquiv.toRingEquiv I)⟩
    ext h
    rw [Ideal.mem_comap, ← PowerSeries.ker_constantCoeff, RingHom.mem_ker, RingHom.mem_ker]
    change PowerSeries.constantCoeff (φ.substAlgEquiv h) = 0 ↔ PowerSeries.constantCoeff h = 0
    rw [TauCeti.FormalCoordinate.constantCoeff_substAlgEquiv]

end FormalGroupTranslations

/-! ### Non-vacuity concrete witnesses -/

section Witnesses

/-- Concrete witness on `ℤ⟦X⟧` and `MvPowerSeries (Fin 2) ℤ` at the maximal ideal `(2)`. -/
theorem witness_intPowerSeries_jacobson_maxSpec :
    ∃ m₂ : MaximalSpectrum ℤ, m₂.asIdeal = Ideal.span {(2 : ℤ)} ∧
      (∃ M₁ : MaximalSpectrum ℤ⟦X⟧,
        M₁.asIdeal = m₂.asIdeal.comap (PowerSeries.constantCoeff (R := ℤ)) ∧
        PowerSeries.X ∈ M₁.asIdeal ∧ PowerSeries.C (2 : ℤ) ∈ M₁.asIdeal ∧
        PowerSeries.C (3 : ℤ) ∉ M₁.asIdeal) ∧
      (∃ M₂ : MaximalSpectrum (MvPowerSeries (Fin 2) ℤ),
        M₂.asIdeal = m₂.asIdeal.comap (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℤ)) ∧
        MvPowerSeries.X (0 : Fin 2) ∈ M₂.asIdeal ∧ MvPowerSeries.C (2 : ℤ) ∈ M₂.asIdeal ∧
        MvPowerSeries.C (3 : ℤ) ∉ M₂.asIdeal) ∧
      (PowerSeries.X ∈ Ring.jacobson ℤ⟦X⟧) ∧
      (MvPowerSeries.X (0 : Fin 2) ∈ Ring.jacobson (MvPowerSeries (Fin 2) ℤ)) ∧
      ((2 : WithBot ℕ∞) ≤ ringKrullDim ℤ⟦X⟧) ∧
      (ringKrullDim ℤ⟦X⟧ = ringKrullDim ℤ + 1) ∧
      (ringKrullDim (MvPowerSeries (Fin 2) ℤ ⧸
        Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) ℤ))) =
        ringKrullDim ℤ) := by
  let m₂ : MaximalSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, Int.ideal_span_isMaximal_of_prime 2⟩
  have : m₂.asIdeal.IsMaximal := m₂.isMaximal
  let M₁ : MaximalSpectrum ℤ⟦X⟧ :=
    ⟨m₂.asIdeal.comap (PowerSeries.constantCoeff (R := ℤ)),
      Ideal.comap_isMaximal_of_surjective _ PowerSeries.constantCoeff_surj⟩
  let M₂ : MaximalSpectrum (MvPowerSeries (Fin 2) ℤ) :=
    ⟨m₂.asIdeal.comap (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℤ)),
      Ideal.comap_isMaximal_of_surjective _ mvConstSurj⟩
  have hdim_int : (1 : WithBot ℕ∞) ≤ ringKrullDim ℤ := by
    have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_iff_ne_zero.mpr (by decide : (2 : ℤ) ≠ 0))
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
      zero_le_ringKrullDim_iff_nontrivial.mpr
        (Ideal.Quotient.nontrivial_iff.mpr (Int.ideal_span_isMaximal_of_prime 2).ne_top)
    exact (zero_add (1 : WithBot ℕ∞)).symm.trans_le (le_trans (add_le_add h0 le_rfl) h)
  have hquot_fin2 :
      ringKrullDim (MvPowerSeries (Fin 2) ℤ ⧸
          Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) ℤ))) =
        ringKrullDim ℤ :=
    (formalCoordAlgEquiv_ringKrullDim_quotient
      (MvPowerSeries.constantCoeff_shearQuadAuto (R := ℤ) (0 : Fin 2))
      (mvStrictSeries_isUnit_det
        (MvPowerSeries.originJacobian_shearQuadAuto (R := ℤ) (0 : Fin 2)))).1
  refine ⟨m₂, rfl, ⟨M₁, rfl, ?_, ?_, ?_⟩, ⟨M₂, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    PowerSeries.ringKrullDim_of_isNoetherianRing, hquot_fin2⟩
  · simp [M₁]
  · simp only [M₁, Ideal.mem_comap, PowerSeries.constantCoeff_C, m₂, Ideal.mem_span_singleton]
    decide
  · simp only [M₁, Ideal.mem_comap, PowerSeries.constantCoeff_C, m₂, Ideal.mem_span_singleton]
    decide
  · simp [M₂]
  · simp only [M₂, Ideal.mem_comap, MvPowerSeries.constantCoeff_C, m₂, Ideal.mem_span_singleton]
    decide
  · simp only [M₂, Ideal.mem_comap, MvPowerSeries.constantCoeff_C, m₂, Ideal.mem_span_singleton]
    decide
  · exact (powerSeries_jacobsonRadical_augmentation Unit ℤ).2.2.2.2.2.1 (by simp)
  · exact (powerSeries_jacobsonRadical_augmentation (Fin 2) ℤ).2.1 (by simp)
  · rw [PowerSeries.ringKrullDim_of_isNoetherianRing]
    exact (add_le_add hdim_int le_rfl : (1 : WithBot ℕ∞) + 1 ≤ ringKrullDim ℤ + 1)

/-- Concrete witness on `X + X^2 ∈ ℤ⟦X⟧` and `MvPowerSeries.shearQuadAuto 0` on `Fin 2`. -/
theorem witness_strictQuad_unit_compInvertible :
    let f : ℤ⟦X⟧ := PowerSeries.X + PowerSeries.X ^ 2
    (PowerSeries.constantCoeff f = 0 ∧ PowerSeries.coeff 1 f = 1) ∧
      (∃ u : ℤ⟦X⟧ˣ, f = PowerSeries.X * (u : ℤ⟦X⟧) ∧
        PowerSeries.constantCoeff (u : ℤ⟦X⟧) = 1) ∧
      (∃ g : ℤ⟦X⟧, PowerSeries.constantCoeff g = 0 ∧ PowerSeries.coeff 1 g = 1 ∧
        f.subst g = PowerSeries.X ∧ g.subst f = PowerSeries.X) ∧
      (∃ φ : TauCeti.FormalCoordinate ℤ, φ.toPowerSeries = f ∧
        TauCeti.FormalCoordinate.linearCoeff φ = 1 ∧
        ∀ m : MaximalSpectrum ℤ,
          (m.asIdeal.comap (PowerSeries.constantCoeff (R := ℤ))).comap
              φ.substAlgEquiv.toRingHom =
            m.asIdeal.comap (PowerSeries.constantCoeff (R := ℤ))) ∧
      (MvPowerSeries.IsFormalCoordAuto (MvPowerSeries.shearQuadAuto (R := ℤ) (0 : Fin 2)) ∧
        IsUnit (MvPowerSeries.originJacobian
          (MvPowerSeries.shearQuadAuto (R := ℤ) (0 : Fin 2))).det ∧
        ∀ M : MaximalSpectrum (MvPowerSeries (Fin 2) ℤ),
          MaximalSpectrum.homeomorphOfRingEquiv
            (MvPowerSeries.formalCoordAlgEquiv
              (MvPowerSeries.constantCoeff_shearQuadAuto (R := ℤ) (0 : Fin 2))
              (mvStrictSeries_isUnit_det
                (MvPowerSeries.originJacobian_shearQuadAuto (R := ℤ) (0 : Fin 2)))).toRingEquiv
            M = M) := by
  intro f
  have hf₀ : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hf₁ : PowerSeries.coeff 1 f = 1 := by simp [f, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  obtain ⟨u, hfu, hu_const⟩ :=
    powerSeries_eq_X_mul_unit_of_isUnit_coeff_one hf₀ (hf₁ ▸ isUnit_one)
  obtain ⟨-, hg, ⟨φ, hφ, hφ_lin⟩⟩ := strictPowerSeries_unit_compInvertible hf₀ hf₁
  have hauto := mvStrictSeries_isFormalCoordAuto
    (MvPowerSeries.constantCoeff_shearQuadAuto (R := ℤ) (0 : Fin 2))
    (MvPowerSeries.originJacobian_shearQuadAuto (R := ℤ) (0 : Fin 2))
  have hdet := mvStrictSeries_isUnit_det
    (MvPowerSeries.originJacobian_shearQuadAuto (R := ℤ) (0 : Fin 2))
  have hinv_uni := (mvMaximalSpectrum_formalGroupTranslation_inv (Fin 2) (Fin 1) ℤ).2.2.2 φ
  have hinv_mv := (mvMaximalSpectrum_formalGroupTranslation_inv (Fin 2) (Fin 1) ℤ).1
    (MvPowerSeries.constantCoeff_shearQuadAuto (R := ℤ) (0 : Fin 2)) hdet
  refine ⟨⟨hf₀, hf₁⟩, ⟨u, hfu, hu_const ▸ hf₁⟩, hg, ⟨φ, hφ, hφ_lin, hinv_uni.2⟩,
    ⟨hauto, hdet, hinv_mv.1⟩⟩

/-- Concrete witness on `MvFormalGroup.multiplicative (ZMod 4)` with nilpotent translation
`b = ![2]`, showing nonzero constant-term shift fixing the unique maximal ideal of
`MvPowerSeries (Fin 1) (ZMod 4)`. -/
theorem witness_zmod4_formalGroupTranslation_maxSpec :
    let b : Fin 1 → ZMod 4 := ![2]
    have hb : ∀ i : Fin 1, IsNilpotent (b i) := fun i ↦ by
      fin_cases i; exact ⟨2, by decide⟩
    let F := MvFormalGroup.multiplicative (ZMod 4)
    let e := formalGroupPointTranslationAlgEquiv F hb
    ((2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ^ 2 = 0) ∧
      (MvPowerSeries.constantCoeff (formalGroupPointTranslation F b 0) = (2 : ZMod 4)) ∧
      (MvPowerSeries.constantCoeff (e (MvPowerSeries.X 0)) = (2 : ZMod 4) ∧
        MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 1) :
          MvPowerSeries (Fin 1) (ZMod 4)) = 0) ∧
      (∃ M₀ : MaximalSpectrum (MvPowerSeries (Fin 1) (ZMod 4)),
        (∀ M : MaximalSpectrum (MvPowerSeries (Fin 1) (ZMod 4)), M = M₀) ∧
        MaximalSpectrum.homeomorphOfRingEquiv e.toRingEquiv M₀ = M₀) := by
  intro b hb F e
  have hconst_trans : MvPowerSeries.constantCoeff (formalGroupPointTranslation F b 0) = 2 := by
    rw [constantCoeff_formalGroupPointTranslation F hb 0]; rfl
  have hconst_e : MvPowerSeries.constantCoeff (e (MvPowerSeries.X 0)) = 2 := by
    rw [formalGroupPointTranslationAlgEquiv_apply,
      MvPowerSeries.subst_X (hasSubst_formalGroupPointTranslation F hb), hconst_trans]
  have hunit_of_notMem : ∀ x : ZMod 4, x ∉ Ideal.span {(2 : ZMod 4)} → ∃ y : ZMod 4, y * x = 1 := by
    intro x hx
    have hnot : ∀ k : ZMod 4, x ≠ 2 * k := fun k hk ↦ hx (Ideal.mem_span_singleton.mpr ⟨k, hk⟩)
    clear hx; revert x hnot; decide
  have hm₂_max : (Ideal.span {(2 : ZMod 4)}).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, fun J x _ hxI hxJ ↦ ?_⟩
    · rw [Ideal.mem_span_singleton]; rintro ⟨k, hk⟩; revert k hk; decide
    · obtain ⟨y, hy⟩ := hunit_of_notMem x hxI; rw [← hy]; exact J.mul_mem_left y hxJ
  let m₀ : MaximalSpectrum (ZMod 4) := ⟨Ideal.span {(2 : ZMod 4)}, hm₂_max⟩
  have hm_uniq : ∀ m : MaximalSpectrum (ZMod 4), m = m₀ := fun m ↦ MaximalSpectrum.ext <|
    m.isMaximal.eq_of_le hm₂_max.ne_top fun x hx ↦ by
      by_contra hx2
      obtain ⟨y, hy⟩ := hunit_of_notMem x hx2
      exact m.isMaximal.ne_top
        ((Ideal.eq_top_iff_one m.asIdeal).mpr (hy ▸ m.asIdeal.mul_mem_left y hx))
  let M₀ : MaximalSpectrum (MvPowerSeries (Fin 1) (ZMod 4)) :=
    ⟨m₀.asIdeal.comap (MvPowerSeries.constantCoeff (σ := Fin 1) (R := ZMod 4)),
      Ideal.comap_isMaximal_of_surjective _ mvConstSurj⟩
  have hM_uniq : ∀ M : MaximalSpectrum (MvPowerSeries (Fin 1) (ZMod 4)), M = M₀ := fun M ↦ by
    refine MaximalSpectrum.ext ?_
    have hm_eq : M.asIdeal.map (MvPowerSeries.constantCoeff (σ := Fin 1) (R := ZMod 4)) =
        m₀.asIdeal :=
      congrArg MaximalSpectrum.asIdeal
        (hm_uniq ⟨M.asIdeal.map _, mvMapConstIsMax M.asIdeal⟩)
    rw [← mvComapMapConst M.asIdeal, hm_eq]
  have hfix := (mvMaximalSpectrum_formalGroupTranslation_inv (Fin 1) (Fin 1) (ZMod 4)).2.2.1 F hb
  exact ⟨⟨by decide, by decide⟩, hconst_trans, ⟨hconst_e, MvPowerSeries.constantCoeff_X 0⟩,
    ⟨M₀, hM_uniq, hfix.1 M₀⟩⟩

end Witnesses

end RingTheory.LazardHopfAlgebroidLogInterop
