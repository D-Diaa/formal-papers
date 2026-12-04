module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Grading
public import TauCeti.RingTheory.FormalGroup.CoordinateChange.HopfAlgebroid
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Graded
public import TauCeti.Data.Fin.Sum
public import PaperLib.RingTheory.MvFormalGroup.Logarithm

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.FormalGroup.BaseChange
import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
import TauCeti.RingTheory.FormalGroup.CoordinateChange.Coproduct
import TauCeti.RingTheory.FormalGroup.CoordinateChange.Graded
import TauCeti.RingTheory.FormalGroup.CoordinateChange.Homogeneous
import TauCeti.RingTheory.FormalGroup.CoordinateChange.Lazard
import TauCeti.RingTheory.FormalGroup.Height.Ideal
import TauCeti.RingTheory.FormalGroup.Hom.Basic
import TauCeti.RingTheory.FormalGroup.LazardRing.Basic
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.RingTheory.PowerSeries.Coordinate.Universal
import TauCeti.RingTheory.PowerSeries.Substitution
import PaperLib.RingTheory.MvFormalGroup.Basic
import PaperLib.RingTheory.MvFormalGroup.Hom
import PaperLib.RingTheory.MvPowerSeries.InverseFunction

/-!
# Lazard Hopf Algebroid, Graded Coherence, and Multivariate Logarithm Bridge

This module unifies the graded Hopf algebroid `(L, Γ)` of strict coordinate changes
(`TauCeti.LazardRing` with `Γ = MvPolynomial ℕ+ TauCeti.LazardRing`), the 1-dimensional formal
logarithm (`FormalGroup.logIso`), and the multivariate formal logarithm and endomorphism ring
classification (`MvFormalGroup.logIso`, `MvFormalGroup.endMatrixRingEquiv`):

1. **Hopf algebroid coherence and functor-of-points groupoid**: counit, conjugation/antipode,
   and coassociativity laws (`hopfAlgebroid_counit_coproduct_id`,
   `hopfAlgebroid_conjugation_involution`, `hopfAlgebroid_coproduct_coassoc`); cast-free
   `pointStrictIso f`; groupoid operations `idPoint`, `invPoint`, and `composePoint`.
2. **Graded Hopf algebroid**: degree preservation along graded classifying maps
   (`gradedCoordinateChange_preserves_degree`), `map_rightUnit_mem_coordinateTensorGrading`,
   graded groupoid maps (`gradedIdPoint`, `gradedInvPoint`, `gradedComposePoint`), and height-ideal
   invariance (`gradedPoint_heightIdeal_invariant`).
3. **1-D to `Unit`-indexed multivariate bridge**: `formalGroupEquivMvUnit`,
   `formalGroupHomEquivMvUnit`, `formalGroupEndRingEquivMvUnit`, `formalGroupIsoEquivMvUnit`, and
   over commutative `ℚ`-algebras `K`: `toMvFormalGroup_logSeries`, `toMvFormalGroup_expSeries`,
   `formalGroupIsoEquivMvUnit_logIso`, `rationalLazard_logarithm_strictIsoAdditive`,
   `unitMatrixRingEquiv`, `rationalOneDimEndRingEquiv`, and `mvAdditiveEndRing_equiv_matrixRing`.
4. **Non-vacuity witnesses**: concrete witnesses over `ℤ` (`𝔾ₘ` with `X + X^2`) and `ℚ`
   (`MvFormalGroup.twistQuad ℚ`, `𝔾ₘ`, and `Matrix (Fin 2) (Fin 2) ℚ`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace RingTheory.LazardHopfAlgebroidLogInterop

noncomputable section

open MvPowerSeries

/-! ## Section 1: Hopf Algebroid `(L, Γ)` Coherence and Functor-of-Points Groupoid -/

section HopfAlgebroidGroupoid

/-- **Counit coherence** for `(L, Γ)`: `(ε ⊗ id) ∘ Δ = id`, `(id ⊗ ε) ∘ Δ = id`,
`ε ∘ η_L = id`, and `ε ∘ η_R = id`. -/
theorem hopfAlgebroid_counit_coproduct_id :
    (TauCeti.LazardRing.tensorLift
        ⟨(MvPolynomial.C.comp TauCeti.LazardRing.counit,
          RingHom.id (MvPolynomial ℕ+ TauCeti.LazardRing)),
          by rw [RingHom.comp_assoc, TauCeti.LazardRing.counit_comp_rightUnit,
            RingHom.comp_id, RingHom.id_comp]⟩).comp
        TauCeti.LazardRing.coproduct = RingHom.id (MvPolynomial ℕ+ TauCeti.LazardRing) ∧
    (TauCeti.LazardRing.tensorLift
        ⟨(RingHom.id (MvPolynomial ℕ+ TauCeti.LazardRing),
          TauCeti.LazardRing.rightUnit.comp TauCeti.LazardRing.counit),
          by rw [RingHom.comp_assoc, TauCeti.LazardRing.counit_comp_C,
            RingHom.comp_id, RingHom.id_comp]⟩).comp
        TauCeti.LazardRing.coproduct = RingHom.id (MvPolynomial ℕ+ TauCeti.LazardRing) ∧
    TauCeti.LazardRing.counit.comp MvPolynomial.C = RingHom.id TauCeti.LazardRing ∧
    TauCeti.LazardRing.counit.comp TauCeti.LazardRing.rightUnit =
      RingHom.id TauCeti.LazardRing :=
  ⟨TauCeti.LazardRing.tensorLift_counit_id_comp_coproduct,
   TauCeti.LazardRing.tensorLift_id_counit_comp_coproduct,
   TauCeti.LazardRing.counit_comp_C, TauCeti.LazardRing.counit_comp_rightUnit⟩

/-- **Conjugation and antipode coherence** for `(L, Γ)`: `c ∘ c = id`, `c ∘ η_L = η_R`,
`c ∘ η_R = η_L`, `ε ∘ c = ε`, `μ ∘ (c ⊗ id) ∘ Δ = η_R ∘ ε`, and `μ ∘ (id ⊗ c) ∘ Δ = η_L ∘ ε`. -/
theorem hopfAlgebroid_conjugation_involution :
    TauCeti.LazardRing.conjugation.comp TauCeti.LazardRing.conjugation =
      RingHom.id (MvPolynomial ℕ+ TauCeti.LazardRing) ∧
    TauCeti.LazardRing.conjugation.comp MvPolynomial.C = TauCeti.LazardRing.rightUnit ∧
    TauCeti.LazardRing.conjugation.comp TauCeti.LazardRing.rightUnit = MvPolynomial.C ∧
    TauCeti.LazardRing.counit.comp TauCeti.LazardRing.conjugation = TauCeti.LazardRing.counit ∧
    (TauCeti.LazardRing.tensorLift
        ⟨(TauCeti.LazardRing.conjugation, RingHom.id (MvPolynomial ℕ+ TauCeti.LazardRing)),
          by rw [TauCeti.LazardRing.conjugation_comp_rightUnit, RingHom.id_comp]⟩).comp
        TauCeti.LazardRing.coproduct =
      TauCeti.LazardRing.rightUnit.comp TauCeti.LazardRing.counit ∧
    (TauCeti.LazardRing.tensorLift
        ⟨(RingHom.id (MvPolynomial ℕ+ TauCeti.LazardRing), TauCeti.LazardRing.conjugation),
          by rw [TauCeti.LazardRing.conjugation_comp_C, RingHom.id_comp]⟩).comp
        TauCeti.LazardRing.coproduct =
      MvPolynomial.C.comp TauCeti.LazardRing.counit :=
  ⟨TauCeti.LazardRing.conjugation_comp_conjugation, TauCeti.LazardRing.conjugation_comp_C,
   TauCeti.LazardRing.conjugation_comp_rightUnit, TauCeti.LazardRing.counit_comp_conjugation,
   TauCeti.LazardRing.tensorLift_conjugation_id_comp_coproduct,
   TauCeti.LazardRing.tensorLift_id_conjugation_comp_coproduct⟩

/-- **Coassociativity and unit compatibility** of the coproduct `Δ` on `(L, Γ)`. -/
theorem hopfAlgebroid_coproduct_coassoc :
    (TauCeti.LazardRing.tensorLift
        (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing)))
        ⟨(MvPolynomial.C.comp TauCeti.LazardRing.coproduct,
          MvPolynomial.map ((MvPolynomial.map (σ := ℕ+)
            TauCeti.LazardRing.rightUnit).comp TauCeti.LazardRing.rightUnit)),
          RingHom.ext fun r ↦ by simp⟩).comp TauCeti.LazardRing.coproduct =
      (TauCeti.LazardRing.tensorLift
        (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing)))
        ⟨((MvPolynomial.C :
            MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing) →+* _).comp MvPolynomial.C,
          (MvPolynomial.map (MvPolynomial.map (σ := ℕ+)
            TauCeti.LazardRing.rightUnit)).comp TauCeti.LazardRing.coproduct),
          RingHom.ext fun r ↦ by simp⟩).comp TauCeti.LazardRing.coproduct ∧
    TauCeti.LazardRing.coproduct.comp MvPolynomial.C =
      (MvPolynomial.C : MvPolynomial ℕ+ TauCeti.LazardRing →+* _).comp MvPolynomial.C ∧
    TauCeti.LazardRing.coproduct.comp TauCeti.LazardRing.rightUnit =
      (MvPolynomial.map TauCeti.LazardRing.rightUnit).comp TauCeti.LazardRing.rightUnit :=
  ⟨TauCeti.LazardRing.coproduct_coassoc, TauCeti.LazardRing.coproduct_comp_C,
   TauCeti.LazardRing.coproduct_comp_rightUnit⟩

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Strict isomorphism of 1-D formal group laws classified by `f : MvPolynomial ℕ+ L →+* R`,
constructed directly without `Eq.rec` casts via `TauCeti.FormalGroupIso.ofSubstEqX`. -/
def pointStrictIso (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    TauCeti.FormalGroupIso
      (TauCeti.LazardRing.formalGroup.map (f.comp MvPolynomial.C))
      (TauCeti.LazardRing.formalGroup.map (f.comp TauCeti.LazardRing.rightUnit)) :=
  let φ := TauCeti.FormalCoordinate.map f TauCeti.FormalCoordinate.universalStrictCoordinate
  let Fs := TauCeti.LazardRing.formalGroup.map (f.comp MvPolynomial.C)
  let eSmul := FormalGroup.smulIso φ Fs
  TauCeti.FormalGroupIso.ofSubstEqX
    { toPowerSeries := φ.toPowerSeries
      zero_constantCoeff := φ.constantCoeff_toPowerSeries
      hom := by
        have h := eSmul.toHom.hom; rw [FormalGroup.smulIso_toHom_toPowerSeries] at h
        rw [TauCeti.LazardRing.map_comp_rightUnit f]; exact h }
    { toPowerSeries := φ⁻¹.toPowerSeries
      zero_constantCoeff := φ⁻¹.constantCoeff_toPowerSeries
      hom := by
        have h := eSmul.invHom.hom; rw [FormalGroup.smulIso_invHom_toPowerSeries] at h
        rw [TauCeti.LazardRing.map_comp_rightUnit f]; exact h }
    (by change PowerSeries.subst φ⁻¹.toPowerSeries φ.toPowerSeries = PowerSeries.X
        rw [← TauCeti.FormalCoordinate.toPowerSeries_mul,
          TauCeti.FormalCoordinate.toPowerSeries_mul_inv])
    (by change PowerSeries.subst φ.toPowerSeries φ⁻¹.toPowerSeries = PowerSeries.X
        rw [← TauCeti.FormalCoordinate.toPowerSeries_mul,
          TauCeti.FormalCoordinate.toPowerSeries_inv_mul])

/-- Forward power series of `pointStrictIso f`. -/
@[simp] theorem pointStrictIso_toHom_toPowerSeries
    (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    (pointStrictIso f).toHom.toPowerSeries =
      (TauCeti.FormalCoordinate.map f
        TauCeti.FormalCoordinate.universalStrictCoordinate).toPowerSeries :=
  congrArg TauCeti.FormalGroupHom.toPowerSeries (TauCeti.FormalGroupIso.ofSubstEqX_toHom _ _ _ _)

/-- Inverse power series of `pointStrictIso f`. -/
@[simp] theorem pointStrictIso_invHom_toPowerSeries
    (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    (pointStrictIso f).invHom.toPowerSeries =
      (TauCeti.FormalCoordinate.map f
        TauCeti.FormalCoordinate.universalStrictCoordinate)⁻¹.toPowerSeries :=
  congrArg TauCeti.FormalGroupHom.toPowerSeries (TauCeti.FormalGroupIso.ofSubstEqX_invHom _ _ _ _)

/-- Every `pointStrictIso f` is strict. -/
instance instIsStrictPointStrictIso (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    (pointStrictIso f).IsStrict where
  coeff_one := by
    rw [pointStrictIso_toHom_toPowerSeries, ← TauCeti.FormalCoordinate.val_linearCoeff]
    exact congrArg Units.val
      (MonoidHom.mem_ker.mp (TauCeti.FormalCoordinate.map_universalStrictCoordinate_mem_ker f))

/-- Identity `R`-point of `(L, Γ)` attached to `φ : TauCeti.LazardRing →+* R`. -/
def idPoint (φ : TauCeti.LazardRing →+* R) : MvPolynomial ℕ+ TauCeti.LazardRing →+* R :=
  φ.comp TauCeti.LazardRing.counit

theorem idPoint_def (φ : TauCeti.LazardRing →+* R) :
    idPoint φ = φ.comp TauCeti.LazardRing.counit := by rfl

@[simp] theorem idPoint_comp_C (φ : TauCeti.LazardRing →+* R) :
    (idPoint φ).comp MvPolynomial.C = φ := by
  rw [idPoint_def, RingHom.comp_assoc, TauCeti.LazardRing.counit_comp_C, RingHom.comp_id]

@[simp] theorem idPoint_comp_rightUnit (φ : TauCeti.LazardRing →+* R) :
    (idPoint φ).comp TauCeti.LazardRing.rightUnit = φ := by
  rw [idPoint_def, RingHom.comp_assoc, TauCeti.LazardRing.counit_comp_rightUnit, RingHom.comp_id]

@[simp] theorem map_idPoint_universalStrictCoordinate (φ : TauCeti.LazardRing →+* R) :
    TauCeti.FormalCoordinate.map (idPoint φ) TauCeti.FormalCoordinate.universalStrictCoordinate =
      1 := by
  rw [idPoint_def, TauCeti.FormalCoordinate.map_comp,
    TauCeti.LazardRing.map_counit_universalStrictCoordinate, map_one]

/-- Inverse `R`-point of `f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R`. -/
def invPoint (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    MvPolynomial ℕ+ TauCeti.LazardRing →+* R :=
  f.comp TauCeti.LazardRing.conjugation

theorem invPoint_def (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    invPoint f = f.comp TauCeti.LazardRing.conjugation := by rfl

@[simp] theorem invPoint_comp_C (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    (invPoint f).comp MvPolynomial.C = f.comp TauCeti.LazardRing.rightUnit := by
  rw [invPoint_def, RingHom.comp_assoc, TauCeti.LazardRing.conjugation_comp_C]

@[simp] theorem invPoint_comp_rightUnit (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    (invPoint f).comp TauCeti.LazardRing.rightUnit = f.comp MvPolynomial.C := by
  rw [invPoint_def, RingHom.comp_assoc, TauCeti.LazardRing.conjugation_comp_rightUnit]

@[simp] theorem map_invPoint_universalStrictCoordinate
    (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    TauCeti.FormalCoordinate.map (invPoint f) TauCeti.FormalCoordinate.universalStrictCoordinate =
      (TauCeti.FormalCoordinate.map f TauCeti.FormalCoordinate.universalStrictCoordinate)⁻¹ := by
  rw [invPoint_def, TauCeti.FormalCoordinate.map_comp,
    TauCeti.LazardRing.map_conjugation_universalStrictCoordinate, map_inv]

@[simp] theorem invPoint_invPoint (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    invPoint (invPoint f) = f := by
  rw [invPoint_def, invPoint_def, RingHom.comp_assoc,
    TauCeti.LazardRing.conjugation_comp_conjugation, RingHom.comp_id]

/-- Composition of composable `R`-points `f, g` satisfying `f.comp rightUnit = g.comp C`. -/
def composePoint (f g : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (hfg : f.comp TauCeti.LazardRing.rightUnit = g.comp MvPolynomial.C) :
    MvPolynomial ℕ+ TauCeti.LazardRing →+* R :=
  (TauCeti.LazardRing.tensorLift ⟨(f, g), hfg⟩).comp TauCeti.LazardRing.coproduct

theorem composePoint_def (f g : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (hfg : f.comp TauCeti.LazardRing.rightUnit = g.comp MvPolynomial.C) :
    composePoint f g hfg =
      (TauCeti.LazardRing.tensorLift ⟨(f, g), hfg⟩).comp TauCeti.LazardRing.coproduct := by rfl

@[simp] theorem composePoint_comp_C (f g : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (hfg : f.comp TauCeti.LazardRing.rightUnit = g.comp MvPolynomial.C) :
    (composePoint f g hfg).comp MvPolynomial.C = f.comp MvPolynomial.C := by
  rw [composePoint_def, TauCeti.LazardRing.comp_coproduct_comp_C,
    TauCeti.LazardRing.tensorLift_comp_C]

@[simp] theorem composePoint_comp_rightUnit (f g : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (hfg : f.comp TauCeti.LazardRing.rightUnit = g.comp MvPolynomial.C) :
    (composePoint f g hfg).comp TauCeti.LazardRing.rightUnit =
      g.comp TauCeti.LazardRing.rightUnit := by
  rw [composePoint_def, RingHom.comp_assoc, TauCeti.LazardRing.coproduct_comp_rightUnit,
    ← RingHom.comp_assoc, TauCeti.LazardRing.tensorLift_comp_map_rightUnit]

@[simp] theorem map_composePoint_universalStrictCoordinate
    (f g : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (hfg : f.comp TauCeti.LazardRing.rightUnit = g.comp MvPolynomial.C) :
    TauCeti.FormalCoordinate.map (composePoint f g hfg)
        TauCeti.FormalCoordinate.universalStrictCoordinate =
      TauCeti.FormalCoordinate.map g TauCeti.FormalCoordinate.universalStrictCoordinate *
        TauCeti.FormalCoordinate.map f TauCeti.FormalCoordinate.universalStrictCoordinate := by
  rw [composePoint_def, TauCeti.LazardRing.map_comp_coproduct_universalStrictCoordinate,
    TauCeti.LazardRing.tensorLift_comp_map_rightUnit, TauCeti.LazardRing.tensorLift_comp_C]

@[simp] theorem composePoint_idPoint_left (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    composePoint (idPoint (f.comp MvPolynomial.C)) f (idPoint_comp_rightUnit _) = f :=
  TauCeti.FormalCoordinate.ringHom_ext_universalStrictCoordinate
    (by rw [composePoint_comp_C, idPoint_comp_C]) (by simp)

@[simp] theorem composePoint_idPoint_right (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    composePoint f (idPoint (f.comp TauCeti.LazardRing.rightUnit)) (idPoint_comp_C _).symm = f :=
  TauCeti.FormalCoordinate.ringHom_ext_universalStrictCoordinate
    (by rw [composePoint_comp_C]) (by simp)

@[simp] theorem composePoint_invPoint_left (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    composePoint (invPoint f) f (invPoint_comp_rightUnit f) =
      idPoint (f.comp TauCeti.LazardRing.rightUnit) :=
  TauCeti.FormalCoordinate.ringHom_ext_universalStrictCoordinate
    (by rw [composePoint_comp_C, invPoint_comp_C, idPoint_comp_C]) (by simp)

@[simp] theorem composePoint_invPoint_right (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    composePoint f (invPoint f) (invPoint_comp_C f).symm = idPoint (f.comp MvPolynomial.C) :=
  TauCeti.FormalCoordinate.ringHom_ext_universalStrictCoordinate
    (by rw [composePoint_comp_C, idPoint_comp_C]) (by simp)

/-- Associativity of functor-of-points composition on composable `R`-points. -/
theorem composePoint_assoc (f g k : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (hfg : f.comp TauCeti.LazardRing.rightUnit = g.comp MvPolynomial.C)
    (hgk : g.comp TauCeti.LazardRing.rightUnit = k.comp MvPolynomial.C) :
    composePoint (composePoint f g hfg) k (by rw [composePoint_comp_rightUnit]; exact hgk) =
      composePoint f (composePoint g k hgk) (by rw [composePoint_comp_C]; exact hfg) :=
  TauCeti.FormalCoordinate.ringHom_ext_universalStrictCoordinate
    (by rw [composePoint_comp_C, composePoint_comp_C, composePoint_comp_C]) (by simp [mul_assoc])

private theorem formalGroupIso_heq_of_eq {F₁ F₂ G₁ G₂ : FormalGroup R}
    (hF : F₁ = F₂) (hG : G₁ = G₂)
    (e₁ : TauCeti.FormalGroupIso F₁ G₁) (e₂ : TauCeti.FormalGroupIso F₂ G₂)
    (hs : e₁.toHom.toPowerSeries = e₂.toHom.toPowerSeries) : HEq e₁ e₂ := by
  subst hF; subst hG; exact heq_of_eq (TauCeti.FormalGroupIso.ext (TauCeti.FormalGroupHom.ext hs))

/-- Coherence between `pointStrictIso` and `idPoint`. -/
theorem pointStrictIso_idPoint (φ : TauCeti.LazardRing →+* R) :
    ((pointStrictIso (idPoint φ)).toHom.toPowerSeries =
        (TauCeti.FormalGroupIso.refl (TauCeti.LazardRing.formalGroup.map φ)).toHom.toPowerSeries ∧
      (pointStrictIso (idPoint φ)).invHom.toPowerSeries =
        (TauCeti.FormalGroupIso.refl
          (TauCeti.LazardRing.formalGroup.map φ)).invHom.toPowerSeries) ∧
    HEq (pointStrictIso (idPoint φ))
      (TauCeti.FormalGroupIso.refl (TauCeti.LazardRing.formalGroup.map φ)) := by
  have hto : (pointStrictIso (idPoint φ)).toHom.toPowerSeries =
      (TauCeti.FormalGroupIso.refl (TauCeti.LazardRing.formalGroup.map φ)).toHom.toPowerSeries := by
    simp [TauCeti.FormalCoordinate.toPowerSeries_one]
  exact ⟨⟨hto, by simp [TauCeti.FormalCoordinate.toPowerSeries_one]⟩,
    formalGroupIso_heq_of_eq (by rw [idPoint_comp_C]) (by rw [idPoint_comp_rightUnit]) _ _ hto⟩

/-- Coherence between `pointStrictIso` and `invPoint`. -/
theorem pointStrictIso_invPoint (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    ((pointStrictIso (invPoint f)).toHom.toPowerSeries =
        (pointStrictIso f).symm.toHom.toPowerSeries ∧
      (pointStrictIso (invPoint f)).invHom.toPowerSeries =
        (pointStrictIso f).symm.invHom.toPowerSeries) ∧
    HEq (pointStrictIso (invPoint f)) (pointStrictIso f).symm :=
  ⟨⟨by simp, by simp⟩, formalGroupIso_heq_of_eq (by rw [invPoint_comp_C])
    (by rw [invPoint_comp_rightUnit]) _ _ (by simp)⟩

/-- Coherence between `pointStrictIso` and `composePoint`. -/
theorem pointStrictIso_composePoint (f g : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (hfg : f.comp TauCeti.LazardRing.rightUnit = g.comp MvPolynomial.C) :
    (pointStrictIso (composePoint f g hfg)).toHom.toPowerSeries =
        PowerSeries.subst (pointStrictIso f).toHom.toPowerSeries
          (pointStrictIso g).toHom.toPowerSeries ∧
      (pointStrictIso (composePoint f g hfg)).invHom.toPowerSeries =
        PowerSeries.subst (pointStrictIso g).invHom.toPowerSeries
          (pointStrictIso f).invHom.toPowerSeries :=
  ⟨by simp [TauCeti.FormalCoordinate.toPowerSeries_mul],
   by simp [mul_inv_rev, TauCeti.FormalCoordinate.toPowerSeries_mul]⟩

@[simp] theorem ringHom_comp_idPoint (α : R →+* S) (φ : TauCeti.LazardRing →+* R) :
    α.comp (idPoint φ) = idPoint (α.comp φ) := by rw [idPoint_def, idPoint_def, RingHom.comp_assoc]

@[simp] theorem ringHom_comp_invPoint (α : R →+* S) (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* R) :
    α.comp (invPoint f) = invPoint (α.comp f) := by
      rw [invPoint_def, invPoint_def, RingHom.comp_assoc]

@[simp] theorem ringHom_comp_composePoint (α : R →+* S)
  (f g : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (hfg : f.comp TauCeti.LazardRing.rightUnit = g.comp MvPolynomial.C) :
    α.comp (composePoint f g hfg) =
      composePoint (α.comp f) (α.comp g) (by simp only [RingHom.comp_assoc, hfg]) := by
  refine TauCeti.FormalCoordinate.ringHom_ext_universalStrictCoordinate ?_ ?_
  · rw [RingHom.comp_assoc, composePoint_comp_C, composePoint_comp_C, RingHom.comp_assoc]
  · simp [TauCeti.FormalCoordinate.map_comp]

end HopfAlgebroidGroupoid

/-! ## Section 2: Graded Hopf Algebroid and Degree Preservation -/

section GradedHopfAlgebroid

/-- **Degree preservation along graded classifying maps**: `F`, `φ`, `φ • F`, `φ⁻¹`, and the
composites with `η_L`, `η_R`, and `c` all preserve homological degrees. -/
theorem gradedCoordinateChange_preserves_degree {σ A : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (f : TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜) :
    let p := (TauCeti.LazardRing.gradedCoordinateChangeLift.symm f).1
    (∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d p.1.1.toPowerSeries ∈ 𝒜 (2 * (d.degree - 1))) ∧
    (p.2.1 ∈ TauCeti.FormalCoordinate.gradedSubgroup 𝒜 2 ∧
      ∀ i : ℕ+, PowerSeries.coeff (i + 1) p.2.1.toPowerSeries ∈ 𝒜 (2 * (i : ℕ))) ∧
    (∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d (p.2.1 • p.1.1).toPowerSeries ∈ 𝒜 (2 * (d.degree - 1))) ∧
    p.2.1⁻¹ ∈ TauCeti.FormalCoordinate.gradedSubgroup 𝒜 2 ∧
    ((∀ ⦃n : ℕ⦄ ⦃x : TauCeti.LazardRing⦄, x ∈ TauCeti.LazardRing.grading n →
        f.toRingHom.comp MvPolynomial.C x ∈ 𝒜 n) ∧
      (∀ ⦃n : ℕ⦄ ⦃x : TauCeti.LazardRing⦄, x ∈ TauCeti.LazardRing.grading n →
        f.toRingHom.comp TauCeti.LazardRing.rightUnit x ∈ 𝒜 n) ∧
      (∀ ⦃n : ℕ⦄ ⦃x : MvPolynomial ℕ+ TauCeti.LazardRing⦄,
        x ∈ TauCeti.LazardRing.coordinateGrading n →
          f.toRingHom.comp TauCeti.LazardRing.conjugation x ∈ 𝒜 n)) := by
  have hmem := (TauCeti.LazardRing.gradedCoordinateChangeLift.symm f).2
  set p := (TauCeti.LazardRing.gradedCoordinateChangeLift.symm f).1
  have hφ : p.2.1 ∈ TauCeti.FormalCoordinate.gradedSubgroup 𝒜 2 := by
    rw [TauCeti.FormalCoordinate.mem_gradedSubgroup]
    rintro (_ | _ | n)
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · have h1 : PowerSeries.coeff 1 p.2.1.toPowerSeries = 1 := by
        rw [← TauCeti.FormalCoordinate.val_linearCoeff]
        exact congrArg Units.val (MonoidHom.mem_ker.mp p.2.2)
      simpa [h1] using (SetLike.one_mem_graded (A := 𝒜))
    · simpa [Nat.succPNat_coe] using hmem.2 n.succPNat
  refine ⟨hmem.1, ⟨hφ, hmem.2⟩, fun d ↦ FormalGroup.coeff_smul_mem p.1.1 2 p.2.1 hφ hmem.1 d,
    (TauCeti.FormalCoordinate.gradedSubgroup 𝒜 2).inv_mem hφ,
    fun _ _ hx ↦ f.map_mem (TauCeti.LazardRing.C_mem_coordinateGrading hx),
    fun _ _ hx ↦ f.map_mem (TauCeti.LazardRing.rightUnit_mem_coordinateGrading hx),
    fun _ _ hx ↦ f.map_mem (TauCeti.LazardRing.conjugation_mem_coordinateGrading hx)⟩

/-- `MvPolynomial.map rightUnit` maps `coordinateGrading n` into `coordinateTensorGrading n`. -/
theorem map_rightUnit_mem_coordinateTensorGrading {n : ℕ}
    {x : MvPolynomial ℕ+ TauCeti.LazardRing} (hx : x ∈ TauCeti.LazardRing.coordinateGrading n) :
    MvPolynomial.map TauCeti.LazardRing.rightUnit x ∈
      TauCeti.LazardRing.coordinateTensorGrading n :=
  (TauCeti.LazardRing.coordinateGrading_map_mem_iff TauCeti.LazardRing.coordinateTensorGrading
    (.id ℕ) (MvPolynomial.map TauCeti.LazardRing.rightUnit)).mpr
    ⟨fun _ _ hr ↦ by
        simpa only [RingHom.comp_apply, MvPolynomial.map_C, AddMonoidHom.id_apply] using
          TauCeti.LazardRing.C_mem_coordinateTensorGrading
            (TauCeti.LazardRing.rightUnit_mem_coordinateGrading hr),
     fun i ↦ by
        simpa only [MvPolynomial.map_X, AddMonoidHom.id_apply] using
          TauCeti.LazardRing.X_mem_coordinateTensorGrading i⟩ hx

/-- `MvPolynomial.map rightUnit` preserves and reflects `coordinateGrading`. -/
theorem map_rightUnit_mem_coordinateTensorGrading_iff {n : ℕ}
    {x : MvPolynomial ℕ+ TauCeti.LazardRing} :
    MvPolynomial.map TauCeti.LazardRing.rightUnit x ∈
        TauCeti.LazardRing.coordinateTensorGrading n ↔
      x ∈ TauCeti.LazardRing.coordinateGrading n := by
  refine ⟨fun hx ↦ ?_, map_rightUnit_mem_coordinateTensorGrading⟩
  have h := TauCeti.LazardRing.tensorLift_mem TauCeti.LazardRing.coordinateGrading (.id ℕ)
    ⟨(MvPolynomial.C.comp TauCeti.LazardRing.counit,
      RingHom.id (MvPolynomial ℕ+ TauCeti.LazardRing)),
      by rw [RingHom.comp_assoc, TauCeti.LazardRing.counit_comp_rightUnit,
        RingHom.comp_id, RingHom.id_comp]⟩
    (fun _ _ hy ↦ TauCeti.LazardRing.C_mem_coordinateGrading
      (TauCeti.LazardRing.counit_mem_grading hy)) (fun _ _ hy ↦ hy) hx
  simpa only [← RingHom.comp_apply, TauCeti.LazardRing.tensorLift_comp_map_rightUnit,
    RingHom.id_apply, AddMonoidHom.id_apply] using h

section GradedGroupoid

variable {σ A : Type*} [CommRing A] [SetLike σ A] {𝒜 : ℕ → σ}

/-- Graded identity point `gradedIdPoint φ : coordinateGrading →+*ᵍ 𝒜`. -/
def gradedIdPoint (φ : TauCeti.LazardRing.grading →+*ᵍ 𝒜) :
    TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜 where
  toRingHom := idPoint φ.toRingHom
  map_mem hx := φ.map_mem (TauCeti.LazardRing.counit_mem_grading hx)

@[simp] theorem gradedIdPoint_toRingHom (φ : TauCeti.LazardRing.grading →+*ᵍ 𝒜) :
    (gradedIdPoint φ).toRingHom = idPoint φ.toRingHom := by rfl

/-- Graded inverse point `gradedInvPoint f : coordinateGrading →+*ᵍ 𝒜`. -/
def gradedInvPoint (f : TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜) :
    TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜 where
  toRingHom := invPoint f.toRingHom
  map_mem hx := f.map_mem (TauCeti.LazardRing.conjugation_mem_coordinateGrading hx)

@[simp] theorem gradedInvPoint_toRingHom (f : TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜) :
    (gradedInvPoint f).toRingHom = invPoint f.toRingHom := by rfl

/-- Graded composite point `gradedComposePoint f g hfg : coordinateGrading →+*ᵍ 𝒜`. -/
def gradedComposePoint [AddSubgroupClass σ A] [SetLike.GradedMonoid 𝒜]
    (f g : TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜)
    (hfg : f.toRingHom.comp TauCeti.LazardRing.rightUnit = g.toRingHom.comp MvPolynomial.C) :
    TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜 where
  toRingHom := composePoint f.toRingHom g.toRingHom hfg
  map_mem hx :=
    TauCeti.LazardRing.tensorLift_mem 𝒜 (.id ℕ) ⟨(f.toRingHom, g.toRingHom), hfg⟩
      (fun _ _ h ↦ f.map_mem h) (fun _ _ h ↦ g.map_mem h)
      (TauCeti.LazardRing.coproduct_mem_coordinateTensorGrading hx)

@[simp] theorem gradedComposePoint_toRingHom [AddSubgroupClass σ A] [SetLike.GradedMonoid 𝒜]
    (f g : TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜)
    (hfg : f.toRingHom.comp TauCeti.LazardRing.rightUnit = g.toRingHom.comp MvPolynomial.C) :
    (gradedComposePoint f g hfg).toRingHom = composePoint f.toRingHom g.toRingHom hfg := by rfl

/-- Invariance of height ideals along any graded classifying map `f : coordinateGrading →+*ᵍ 𝒜`.
-/
theorem gradedPoint_heightIdeal_invariant (f : TauCeti.LazardRing.coordinateGrading →+*ᵍ 𝒜)
    (p n : ℕ) :
    (TauCeti.LazardRing.formalGroup.map (f.toRingHom.comp MvPolynomial.C)).heightIdeal p n =
      (TauCeti.LazardRing.formalGroup.map
        (f.toRingHom.comp TauCeti.LazardRing.rightUnit)).heightIdeal p n := by
  rw [← FormalGroup.map_heightIdeal, ← FormalGroup.map_heightIdeal, ← Ideal.map_map,
    ← Ideal.map_map, TauCeti.LazardRing.map_rightUnit_heightIdeal]

end GradedGroupoid

end GradedHopfAlgebroid

/-! ## Section 3: 1-D `FormalGroup` / `TauCeti.LazardRing` to `MvFormalGroup.Logarithm` Bridge -/

section UnitEquivBridge

open TauCeti (unitSumUnitEquivFinTwo unitSumUnitEquivFinTwo_inl unitSumUnitEquivFinTwo_inr
  unitSumUnitEquivFinTwo_symm_zero unitSumUnitEquivFinTwo_symm_one)

section MvFormalGroupEquiv

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma hasSubst_X_pair {σ : Type*} (i j : σ) :
    MvPowerSeries.HasSubst (![X i, X j] : Fin 2 → MvPowerSeries σ R) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> exact constantCoeff_X _

private lemma coeff_embDomain_rename_equiv {τ υ A : Type*} [CommRing A] (e : τ ≃ υ)
    (p : MvPowerSeries τ A) (d : τ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding d) (MvPowerSeries.rename e p) =
      MvPowerSeries.coeff d p :=
  MvPowerSeries.coeff_embDomain_rename e.toEmbedding p d

private lemma hasSubst_of_powerSeriesHasSubst {τ : Type*} {f : Unit → MvPowerSeries τ R}
    (hf : PowerSeries.HasSubst (f ())) : MvPowerSeries.HasSubst f := by
  have h1 : f = Function.const Unit (f ()) := funext fun u ↦ by cases u; rfl
  rw [h1]; exact PowerSeries.hasSubst_iff.mp hf

private lemma subst_rename_unitSumUnitEquivFinTwo_symm {τ : Type*} (p : MvPowerSeries (Fin 2) R)
    {a b : Unit → MvPowerSeries τ R}
    (ha : PowerSeries.HasSubst (a ())) (hb : PowerSeries.HasSubst (b ())) :
    MvPowerSeries.subst (Sum.elim a b) (MvPowerSeries.rename unitSumUnitEquivFinTwo.symm p) =
      MvPowerSeries.subst ![a (), b ()] p := by
  have hX : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ unitSumUnitEquivFinTwo.symm :
      Fin 2 → MvPowerSeries (Unit ⊕ Unit) R) :=
    MvPowerSeries.HasSubst.X.comp_injective unitSumUnitEquivFinTwo.symm.injective
  have hab : MvPowerSeries.HasSubst (Sum.elim a b) :=
    (hasSubst_of_powerSeriesHasSubst ha).sumElim (hasSubst_of_powerSeriesHasSubst hb)
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply hX hab]
  congr 1; funext i; fin_cases i <;> simp [MvPowerSeries.subst_X hab]

private lemma subst_rename_unitSumUnitEquivFinTwo {τ : Type*} (p : MvPowerSeries (Unit ⊕ Unit) R)
    {f₀ f₁ : MvPowerSeries τ R} (h₀ : PowerSeries.HasSubst f₀)
    (h₁ : PowerSeries.HasSubst f₁) :
    MvPowerSeries.subst ![f₀, f₁] (MvPowerSeries.rename unitSumUnitEquivFinTwo p) =
      MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ f₀) (fun _ : Unit ↦ f₁)) p := by
  have hX : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ unitSumUnitEquivFinTwo :
      Unit ⊕ Unit → MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.HasSubst.X.comp_injective unitSumUnitEquivFinTwo.injective
  have hf : MvPowerSeries.HasSubst ![f₀, f₁] :=
    hasSubst_of_constantCoeff_nilpotent fun s ↦ by
      fin_cases s
      · exact (PowerSeries.hasSubst_iff.mp h₀).const_coeff ()
      · exact (PowerSeries.hasSubst_iff.mp h₁).const_coeff ()
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply hX hf]
  congr 1; funext s
  rcases s with u | u <;> cases u <;> simp [MvPowerSeries.subst_X hf]

/-- Convert `F : FormalGroup R` into a `Unit`-indexed `MvFormalGroup Unit R`. -/
def toMvFormalGroup (F : FormalGroup R) : MvFormalGroup Unit R where
  toSeries _ := MvPowerSeries.rename unitSumUnitEquivFinTwo.symm F.toPowerSeries
  zero_constantCoeff _ := by rw [MvPowerSeries.constantCoeff_rename, F.zero_constantCoeff]
  lin_coeff_left i j := by
    cases i; cases j
    rw [show Finsupp.single (Sum.inl () : Unit ⊕ Unit) 1 = Finsupp.embDomain
      unitSumUnitEquivFinTwo.symm.toEmbedding (Finsupp.single 0 1) by
        simp [Finsupp.embDomain_single], coeff_embDomain_rename_equiv, F.lin_coeff_X]; rfl
  lin_coeff_right i j := by
    cases i; cases j
    rw [show Finsupp.single (Sum.inr () : Unit ⊕ Unit) 1 = Finsupp.embDomain
      unitSumUnitEquivFinTwo.symm.toEmbedding (Finsupp.single 1 1) by
        simp [Finsupp.embDomain_single], coeff_embDomain_rename_equiv, F.lin_coeff_Y]; rfl
  assoc := by
    let x : Unit → MvPowerSeries ((Unit ⊕ Unit) ⊕ Unit) R := fun _ ↦ X (Sum.inl (Sum.inl ()))
    let y : Unit → MvPowerSeries ((Unit ⊕ Unit) ⊕ Unit) R := fun _ ↦ X (Sum.inl (Sum.inr ()))
    let z : Unit → MvPowerSeries ((Unit ⊕ Unit) ⊕ Unit) R := fun _ ↦ X (Sum.inr ())
    have hx : PowerSeries.HasSubst (x ()) := PowerSeries.HasSubst.X _
    have hy : PowerSeries.HasSubst (y ()) := PowerSeries.HasSubst.X _
    have hz : PowerSeries.HasSubst (z ()) := PowerSeries.HasSubst.X _
    have hs : ∀ i j : ((Unit ⊕ Unit) ⊕ Unit), PowerSeries.HasSubst
        (F.toPowerSeries.subst (![X i, X j] : Fin 2 → MvPowerSeries _ R)) := fun i j ↦
      PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_subst_eq_zero
        (hasSubst_X_pair i j) (fun s ↦ by fin_cases s <;> simp) F.zero_constantCoeff)
    funext u; rw [substComp_apply, substComp_apply]
    have hL₂ : (MvPowerSeries.substComp (fun _ ↦ MvPowerSeries.rename
        unitSumUnitEquivFinTwo.symm F.toPowerSeries) (Sum.elim x y)) () =
        F.toPowerSeries.subst ![x (), y ()] := by
      rw [substComp_apply]; exact subst_rename_unitSumUnitEquivFinTwo_symm F.toPowerSeries hx hy
    have hR₂ : (MvPowerSeries.substComp (fun _ ↦ MvPowerSeries.rename
        unitSumUnitEquivFinTwo.symm F.toPowerSeries) (Sum.elim y z)) () =
        F.toPowerSeries.subst ![y (), z ()] := by
      rw [substComp_apply]; exact subst_rename_unitSumUnitEquivFinTwo_symm F.toPowerSeries hy hz
    rw [subst_rename_unitSumUnitEquivFinTwo_symm F.toPowerSeries (by rw [hL₂]; exact hs _ _) hz,
      subst_rename_unitSumUnitEquivFinTwo_symm F.toPowerSeries hx (by rw [hR₂]; exact hs _ _),
      hL₂, hR₂]
    exact F.assoc' hx hy hz

@[simp] theorem toMvFormalGroup_toSeries (F : FormalGroup R) (i : Unit) :
    (toMvFormalGroup F).toSeries i =
      MvPowerSeries.rename unitSumUnitEquivFinTwo.symm F.toPowerSeries := by rfl

private theorem toMvFormalGroup_evalPair {τ : Type*} (F : FormalGroup R)
    {a b : Unit → MvPowerSeries τ R}
    (ha : PowerSeries.HasSubst (a ())) (hb : PowerSeries.HasSubst (b ())) (i : Unit) :
    (toMvFormalGroup F).evalPair a b i = F.toPowerSeries.subst ![a (), b ()] := by
  rw [MvFormalGroup.evalPair_apply, toMvFormalGroup_toSeries]
  exact subst_rename_unitSumUnitEquivFinTwo_symm F.toPowerSeries ha hb

/-- Convert `G : MvFormalGroup Unit R` back into a 1-D `FormalGroup R`. -/
def ofMvFormalGroup (G : MvFormalGroup Unit R) : FormalGroup R where
  toPowerSeries := MvPowerSeries.rename unitSumUnitEquivFinTwo (G.toSeries ())
  zero_constantCoeff := by rw [MvPowerSeries.constantCoeff_rename, G.zero_constantCoeff]
  lin_coeff_X := by
    rw [show Finsupp.single (0 : Fin 2) 1 = Finsupp.embDomain unitSumUnitEquivFinTwo.toEmbedding
        (Finsupp.single (Sum.inl ()) 1) by simp [Finsupp.embDomain_single],
      coeff_embDomain_rename_equiv, G.lin_coeff_left]; rfl
  lin_coeff_Y := by
    rw [show Finsupp.single (1 : Fin 2) 1 = Finsupp.embDomain unitSumUnitEquivFinTwo.toEmbedding
        (Finsupp.single (Sum.inr ()) 1) by simp [Finsupp.embDomain_single],
      coeff_embDomain_rename_equiv, G.lin_coeff_right]; rfl
  assoc := by
    have hy : ∀ k : Fin 3, ∀ _ : Unit, constantCoeff (X k : MvPowerSeries (Fin 3) R) = 0 :=
      fun _ _ ↦ constantCoeff_X _
    have hX : ∀ k : Fin 3, PowerSeries.HasSubst (X k : MvPowerSeries (Fin 3) R) :=
      PowerSeries.HasSubst.X
    have h01 := subst_rename_unitSumUnitEquivFinTwo (G.toSeries ()) (hX 0) (hX 1)
    have h12 := subst_rename_unitSumUnitEquivFinTwo (G.toSeries ()) (hX 1) (hX 2)
    have hs : ∀ i j : Fin 3, PowerSeries.HasSubst (MvPowerSeries.subst
        (![X i, X j] : Fin 2 → MvPowerSeries (Fin 3) R)
        (MvPowerSeries.rename unitSumUnitEquivFinTwo (G.toSeries ()))) := fun i j ↦
      PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_subst_eq_zero
        (hasSubst_X_pair i j) (fun s ↦ by fin_cases s <;> simp)
        (by rw [MvPowerSeries.constantCoeff_rename, G.zero_constantCoeff]))
    have hass := congrFun (G.evalPair_assoc (hy 0) (hy 1) (hy 2)) ()
    have hL : G.evalPair (fun _ ↦ (X (0 : Fin 3) : MvPowerSeries (Fin 3) R)) (fun _ ↦ X 1) =
        fun _ ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ X 0) (fun _ ↦ X 1)) (G.toSeries ()) :=
      funext fun ⟨⟩ ↦ MvFormalGroup.evalPair_apply G _ _ ()
    have hR : G.evalPair (fun _ ↦ (X (1 : Fin 3) : MvPowerSeries (Fin 3) R)) (fun _ ↦ X 2) =
        fun _ ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ X 1) (fun _ ↦ X 2)) (G.toSeries ()) :=
      funext fun ⟨⟩ ↦ MvFormalGroup.evalPair_apply G _ _ ()
    rw [MvFormalGroup.evalPair_apply, MvFormalGroup.evalPair_apply, hL, hR] at hass
    rw [subst_rename_unitSumUnitEquivFinTwo (G.toSeries ()) (hs 0 1) (hX 2),
      subst_rename_unitSumUnitEquivFinTwo (G.toSeries ()) (hX 0) (hs 1 2), h01, h12]
    exact hass

@[simp] theorem ofMvFormalGroup_toPowerSeries (G : MvFormalGroup Unit R) :
    (ofMvFormalGroup G).toPowerSeries =
      MvPowerSeries.rename unitSumUnitEquivFinTwo (G.toSeries ()) :=
  by rfl

/-- Canonical bijection `FormalGroup R ≃ MvFormalGroup Unit R`. -/
def formalGroupEquivMvUnit : FormalGroup R ≃ MvFormalGroup Unit R where
  toFun := toMvFormalGroup
  invFun := ofMvFormalGroup
  left_inv F := by ext d; simp [MvPowerSeries.rename_rename]
  right_inv G := by ext i d; cases i; simp [MvPowerSeries.rename_rename]

@[simp] theorem formalGroupEquivMvUnit_apply (F : FormalGroup R) :
    formalGroupEquivMvUnit F = toMvFormalGroup F := by rfl

@[simp] theorem formalGroupEquivMvUnit_symm_apply (G : MvFormalGroup Unit R) :
    formalGroupEquivMvUnit.symm G = ofMvFormalGroup G := by rfl

@[simp] theorem toMvFormalGroup_isComm_iff (F : FormalGroup R) :
    (toMvFormalGroup F).IsComm ↔ F.IsComm := by
  have hInr : (fun i : Unit ↦ (X (Sum.inr i) : MvPowerSeries (Unit ⊕ Unit) R)) =
      fun _ ↦ X (Sum.inr ()) := funext fun ⟨⟩ ↦ rfl
  have hInl : (fun i : Unit ↦ (X (Sum.inl i) : MvPowerSeries (Unit ⊕ Unit) R)) =
      fun _ ↦ X (Sum.inl ()) := funext fun ⟨⟩ ↦ rfl
  constructor
  · intro h; refine ⟨?_⟩
    have hcomm := congrArg (MvPowerSeries.rename unitSumUnitEquivFinTwo) (congrFun h.comm ())
    have hL : MvPowerSeries.rename unitSumUnitEquivFinTwo
        ((toMvFormalGroup F).evalPair (fun i ↦ X (Sum.inr i)) (fun i ↦ X (Sum.inl i)) ()) =
        F.toPowerSeries.subst ![X (1 : Fin 2), X 0] := by
      rw [hInr, hInl, toMvFormalGroup_evalPair F
          (a := fun _ ↦ X (Sum.inr ())) (b := fun _ ↦ X (Sum.inl ()))
          (PowerSeries.HasSubst.X _) (PowerSeries.HasSubst.X _), MvPowerSeries.rename_eq_subst]
      have hX : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ unitSumUnitEquivFinTwo :
          Unit ⊕ Unit → MvPowerSeries (Fin 2) R) :=
        MvPowerSeries.HasSubst.X.comp_injective unitSumUnitEquivFinTwo.injective
      rw [MvPowerSeries.subst_comp_subst_apply
          (hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp) hX]
      congr 1; funext i; fin_cases i <;> simp [MvPowerSeries.subst_X hX]
    have hR : MvPowerSeries.rename unitSumUnitEquivFinTwo ((toMvFormalGroup F).toSeries ()) =
        F.toPowerSeries := by simp [MvPowerSeries.rename_rename]
    rw [hL, hR] at hcomm; exact hcomm.symm
  · intro h; refine ⟨funext fun u ↦ ?_⟩; cases u
    rw [hInr, hInl, toMvFormalGroup_evalPair F
        (a := fun _ ↦ X (Sum.inr ())) (b := fun _ ↦ X (Sum.inl ()))
        (PowerSeries.HasSubst.X _) (PowerSeries.HasSubst.X _),
      toMvFormalGroup_toSeries, MvPowerSeries.rename_eq_subst]
    have hcomm := congrArg (MvPowerSeries.subst
      (![X (Sum.inl ()), X (Sum.inr ())] : Fin 2 → MvPowerSeries (Unit ⊕ Unit) R)) h.comm
    rw [MvPowerSeries.subst_comp_subst_apply MvPowerSeries.HasSubst.X_X
      MvPowerSeries.HasSubst.X_X] at hcomm
    have helim : (fun i : Fin 2 ↦ MvPowerSeries.subst
        (![X (Sum.inl ()), X (Sum.inr ())] : Fin 2 → MvPowerSeries (Unit ⊕ Unit) R)
        ((![X (1 : Fin 2), X 0] : Fin 2 → MvPowerSeries (Fin 2) R) i)) =
        ![X (Sum.inr ()), X (Sum.inl ())] := by
      funext i; fin_cases i <;> simp [MvPowerSeries.subst_X MvPowerSeries.HasSubst.X_X]
    have heq : (![X (Sum.inl ()), X (Sum.inr ())] : Fin 2 → MvPowerSeries (Unit ⊕ Unit) R) =
        MvPowerSeries.X ∘ unitSumUnitEquivFinTwo.symm :=
      funext fun i ↦ by fin_cases i <;> simp
    rw [helim, heq] at hcomm; exact hcomm.symm

/-- `toMvFormalGroup F` inherits commutativity from `F`. -/
instance instIsCommToMvFormalGroup (F : FormalGroup R) [F.IsComm] :
    (toMvFormalGroup F).IsComm := (toMvFormalGroup_isComm_iff F).mpr inferInstance

@[simp] theorem toMvFormalGroup_additive :
    toMvFormalGroup (FormalGroup.𝔾ₐ (R := R)) = MvFormalGroup.additive Unit R := by
  ext i d; cases i; simp [MvPowerSeries.rename_X]

@[simp] theorem toMvFormalGroup_map (φ : R →+* S) (F : FormalGroup R) :
    toMvFormalGroup (F.map φ) = (toMvFormalGroup F).map φ := by
  ext i d; cases i; simp [MvPowerSeries.rename_map]

end MvFormalGroupEquiv

section HomIsoBridge

variable {R : Type*} [CommRing R]

private lemma powerSeries_subst_rename {τ υ : Type*} (e : τ ≃ υ)
    {p : MvPowerSeries τ R} (hp : PowerSeries.HasSubst p) (q : PowerSeries R) :
    PowerSeries.subst (MvPowerSeries.rename e p) q =
      MvPowerSeries.rename e (PowerSeries.subst p q) := by
  have he : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ e : τ → MvPowerSeries υ R) :=
    MvPowerSeries.HasSubst.X.comp_injective e.injective
  symm
  rw [MvPowerSeries.rename_eq_subst, PowerSeries.subst_def, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_of_powerSeriesHasSubst hp) he]
  congr 1; funext u; exact (MvPowerSeries.rename_eq_subst e p).symm

private lemma subst_unit_X (c : Unit → Unit ⊕ Unit) (p : Unit → PowerSeries R) :
    (fun i : Unit ↦ MvPowerSeries.subst
        (fun j : Unit ↦ (X (c j) : MvPowerSeries (Unit ⊕ Unit) R)) (p i)) =
      fun _ ↦ PowerSeries.subst (X (c ())) (p ()) := by funext ⟨⟩; rw [PowerSeries.subst_def]

private lemma hasSubst_subst_X (s : Unit ⊕ Unit) {p : PowerSeries R}
    (hp : PowerSeries.constantCoeff p = 0) :
    PowerSeries.HasSubst (PowerSeries.subst (X s : MvPowerSeries (Unit ⊕ Unit) R) p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero
    (PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X _) _ hp)

private lemma subst_rename_unit_X (s : Unit ⊕ Unit) (p : PowerSeries R) :
    MvPowerSeries.subst (MvPowerSeries.X ∘ unitSumUnitEquivFinTwo :
        Unit ⊕ Unit → MvPowerSeries (Fin 2) R)
      (PowerSeries.subst (X s : MvPowerSeries (Unit ⊕ Unit) R) p) =
      MvPowerSeries.subst (fun _ : Unit ↦ X (unitSumUnitEquivFinTwo s)) p := by
  have hX : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ unitSumUnitEquivFinTwo :
      Unit ⊕ Unit → MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.HasSubst.X.comp_injective unitSumUnitEquivFinTwo.injective
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (hasSubst_of_powerSeriesHasSubst (f := fun _ ↦ (X s : MvPowerSeries (Unit ⊕ Unit) R))
      (PowerSeries.HasSubst.X _)) hX]
  exact congrArg (MvPowerSeries.subst · p) (funext fun ⟨⟩ ↦ MvPowerSeries.subst_X hX s)

/-- Convert `f : TauCeti.FormalGroupHom F G` to `MvFormalGroupHom`. -/
def toMvFormalGroupHom {F G : FormalGroup R} (f : TauCeti.FormalGroupHom F G) :
    MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup G) where
  toSeries _ := f.toPowerSeries
  zero_constantCoeff _ := f.zero_constantCoeff
  map_law := by
    funext u; cases u
    have hsL := hasSubst_subst_X (Sum.inl ()) f.zero_constantCoeff
    have hsR := hasSubst_subst_X (Sum.inr ()) f.zero_constantCoeff
    have hF : (toMvFormalGroup F).toSeries =
        fun _ ↦ MvPowerSeries.rename unitSumUnitEquivFinTwo.symm F.toPowerSeries :=
      funext (toMvFormalGroup_toSeries F)
    rw [substComp_apply, subst_unit_X Sum.inl (fun _ ↦ f.toPowerSeries),
      subst_unit_X Sum.inr (fun _ ↦ f.toPowerSeries),
      toMvFormalGroup_evalPair G (a := fun _ ↦ PowerSeries.subst (X (Sum.inl ())) f.toPowerSeries)
        (b := fun _ ↦ PowerSeries.subst (X (Sum.inr ())) f.toPowerSeries) hsL hsR,
      hF, ← PowerSeries.subst_def,
      powerSeries_subst_rename unitSumUnitEquivFinTwo.symm
        (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff) f.toPowerSeries,
      f.hom, MvPowerSeries.rename_eq_subst]
    have hX : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ unitSumUnitEquivFinTwo.symm :
        Fin 2 → MvPowerSeries (Unit ⊕ Unit) R) :=
      MvPowerSeries.HasSubst.X.comp_injective unitSumUnitEquivFinTwo.symm.injective
    have hs : MvPowerSeries.HasSubst (fun i : Fin 2 ↦ f.toPowerSeries.toMvPowerSeries i) :=
      MvPowerSeries.HasSubst.toMvPowerSeries f.zero_constantCoeff
    rw [MvPowerSeries.subst_comp_subst_apply hs hX]
    congr 1; funext i
    rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply
        (hasSubst_of_powerSeriesHasSubst (f := fun _ ↦ (X i : MvPowerSeries (Fin 2) R))
          (PowerSeries.HasSubst.X i)) hX]
    fin_cases i
    · dsimp only; rw [PowerSeries.subst_def]
      exact congrArg (MvPowerSeries.subst · f.toPowerSeries) (funext fun ⟨⟩ ↦
        (MvPowerSeries.subst_X hX 0).trans (by simp [unitSumUnitEquivFinTwo_symm_zero]))
    · dsimp only; rw [PowerSeries.subst_def]
      exact congrArg (MvPowerSeries.subst · f.toPowerSeries) (funext fun ⟨⟩ ↦
        (MvPowerSeries.subst_X hX 1).trans (by simp [unitSumUnitEquivFinTwo_symm_one]))

@[simp] theorem toMvFormalGroupHom_toSeries {F G : FormalGroup R}
    (f : TauCeti.FormalGroupHom F G) (i : Unit) :
    (toMvFormalGroupHom f).toSeries i = f.toPowerSeries := by rfl

/-- Convert `g : MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup G)` back to
`TauCeti.FormalGroupHom F G`. -/
def ofMvFormalGroupHom {F G : FormalGroup R}
    (g : MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup G)) :
    TauCeti.FormalGroupHom F G where
  toPowerSeries := g.toSeries ()
  zero_constantCoeff := g.zero_constantCoeff ()
  hom := by
    have hlaw := congrArg (MvPowerSeries.rename unitSumUnitEquivFinTwo) (congrFun g.map_law ())
    have hF : (toMvFormalGroup F).toSeries =
        fun _ ↦ MvPowerSeries.rename unitSumUnitEquivFinTwo.symm F.toPowerSeries :=
      funext (toMvFormalGroup_toSeries F)
    have hsL := hasSubst_subst_X (Sum.inl ()) (g.zero_constantCoeff ())
    have hsR := hasSubst_subst_X (Sum.inr ()) (g.zero_constantCoeff ())
    rw [substComp_apply, hF, ← PowerSeries.subst_def,
      powerSeries_subst_rename unitSumUnitEquivFinTwo.symm
        (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff),
      MvPowerSeries.rename_rename] at hlaw
    simp only [Equiv.self_comp_symm, MvPowerSeries.rename_id_apply] at hlaw
    rw [hlaw, subst_unit_X Sum.inl g.toSeries, subst_unit_X Sum.inr g.toSeries,
      toMvFormalGroup_evalPair G (a := fun _ ↦ PowerSeries.subst (X (Sum.inl ())) (g.toSeries ()))
        (b := fun _ ↦ PowerSeries.subst (X (Sum.inr ())) (g.toSeries ())) hsL hsR,
      MvPowerSeries.rename_eq_subst]
    have hX : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ unitSumUnitEquivFinTwo :
        Unit ⊕ Unit → MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.HasSubst.X.comp_injective unitSumUnitEquivFinTwo.injective
    have ha : MvPowerSeries.HasSubst
        ![PowerSeries.subst (X (Sum.inl ())) (g.toSeries ()),
          PowerSeries.subst (X (Sum.inr ())) (g.toSeries ())] :=
      hasSubst_of_constantCoeff_nilpotent fun s ↦ by
        fin_cases s
        · exact (PowerSeries.hasSubst_iff.mp hsL).const_coeff ()
        · exact (PowerSeries.hasSubst_iff.mp hsR).const_coeff ()
    rw [MvPowerSeries.subst_comp_subst_apply ha hX]
    congr 1; funext i; rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_def]
    fin_cases i
    · exact (subst_rename_unit_X (Sum.inl ()) (g.toSeries ())).trans (by
        simp [unitSumUnitEquivFinTwo_inl, PowerSeries.subst_def])
    · exact (subst_rename_unit_X (Sum.inr ()) (g.toSeries ())).trans (by
        simp [unitSumUnitEquivFinTwo_inr, PowerSeries.subst_def])

@[simp] theorem ofMvFormalGroupHom_toPowerSeries {F G : FormalGroup R}
    (g : MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup G)) :
    (ofMvFormalGroupHom g).toPowerSeries = g.toSeries () := by rfl

@[simp] theorem ofMvFormalGroupHom_toMvFormalGroupHom {F G : FormalGroup R}
    (f : TauCeti.FormalGroupHom F G) : ofMvFormalGroupHom (toMvFormalGroupHom f) = f := by
  ext; simp

@[simp] theorem toMvFormalGroupHom_ofMvFormalGroupHom {F G : FormalGroup R}
    (g : MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup G)) :
    toMvFormalGroupHom (ofMvFormalGroupHom g) = g := by
  ext i d; cases i; simp

/-- `toMvFormalGroupHom` is injective. -/
theorem toMvFormalGroupHom_injective {F G : FormalGroup R} :
    Function.Injective (toMvFormalGroupHom (F := F) (G := G)) := fun _ _ h ↦ by
  simpa using congrArg ofMvFormalGroupHom h

@[simp] theorem toMvFormalGroupHom_id (F : FormalGroup R) :
    toMvFormalGroupHom (TauCeti.FormalGroupHom.id F) =
      MvFormalGroup.MvFormalGroupHom.id (toMvFormalGroup F) := by
  ext i d; cases i; simp [TauCeti.FormalGroupHom.id_toPowerSeries]; rfl

@[simp] theorem toMvFormalGroupHom_comp {F G H : FormalGroup R}
    (g : TauCeti.FormalGroupHom G H) (f : TauCeti.FormalGroupHom F G) :
    toMvFormalGroupHom (g.comp f) = (toMvFormalGroupHom g).comp (toMvFormalGroupHom f) := by
  ext i d; cases i
  simp [TauCeti.FormalGroupHom.comp_toPowerSeries, PowerSeries.subst_def, substComp_apply]; rfl

/-- Bijection `TauCeti.FormalGroupHom F G ≃ MvFormalGroupHom`. -/
def formalGroupHomEquiv (F G : FormalGroup R) :
    TauCeti.FormalGroupHom F G ≃
      MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup G) where
  toFun := toMvFormalGroupHom
  invFun := ofMvFormalGroupHom
  left_inv := ofMvFormalGroupHom_toMvFormalGroupHom
  right_inv := toMvFormalGroupHom_ofMvFormalGroupHom

/-- Scoped additive group structure on `TauCeti.FormalGroupHom F G` for commutative `G`. -/
scoped instance instAddCommGroupFormalGroupHom {F G : FormalGroup R} [G.IsComm] :
    AddCommGroup (TauCeti.FormalGroupHom F G) :=
  (formalGroupHomEquiv F G).addCommGroup

/-- Additive equivalence `TauCeti.FormalGroupHom F G ≃+ MvFormalGroupHom`. -/
def formalGroupHomEquivMvUnit (F G : FormalGroup R) [G.IsComm] :
    TauCeti.FormalGroupHom F G ≃+
      MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup G) where
  toFun := toMvFormalGroupHom
  invFun := ofMvFormalGroupHom
  left_inv := ofMvFormalGroupHom_toMvFormalGroupHom
  right_inv := toMvFormalGroupHom_ofMvFormalGroupHom
  map_add' f g := by
    rw [Equiv.add_def (formalGroupHomEquiv F G)]; exact (formalGroupHomEquiv F G).apply_symm_apply _

@[simp] theorem formalGroupHomEquivMvUnit_apply (F G : FormalGroup R) [G.IsComm]
    (f : TauCeti.FormalGroupHom F G) :
    formalGroupHomEquivMvUnit F G f = toMvFormalGroupHom f := by rfl

@[simp] theorem formalGroupHomEquivMvUnit_symm_apply (F G : FormalGroup R) [G.IsComm]
    (g : MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup G)) :
    (formalGroupHomEquivMvUnit F G).symm g = ofMvFormalGroupHom g := by rfl

@[simp] theorem toMvFormalGroupHom_zero {F G : FormalGroup R} [G.IsComm] :
    toMvFormalGroupHom (0 : TauCeti.FormalGroupHom F G) = 0 :=
  (formalGroupHomEquivMvUnit F G).map_zero

@[simp] theorem toMvFormalGroupHom_add {F G : FormalGroup R} [G.IsComm]
    (f g : TauCeti.FormalGroupHom F G) :
    toMvFormalGroupHom (f + g) = toMvFormalGroupHom f + toMvFormalGroupHom g :=
  (formalGroupHomEquivMvUnit F G).map_add f g

theorem formalGroupHomEquivMvUnit_id (F : FormalGroup R) [F.IsComm] :
    formalGroupHomEquivMvUnit F F (TauCeti.FormalGroupHom.id F) =
      MvFormalGroup.MvFormalGroupHom.id (toMvFormalGroup F) :=
  toMvFormalGroupHom_id F

theorem formalGroupHomEquivMvUnit_comp {F G H : FormalGroup R} [G.IsComm] [H.IsComm]
    (g : TauCeti.FormalGroupHom G H) (f : TauCeti.FormalGroupHom F G) :
    formalGroupHomEquivMvUnit F H (g.comp f) =
      (formalGroupHomEquivMvUnit G H g).comp (formalGroupHomEquivMvUnit F G f) :=
  toMvFormalGroupHom_comp g f

/-- Scoped ring structure on `TauCeti.FormalGroupHom F F` for commutative `F`. -/
scoped instance instRingFormalGroupHom {F : FormalGroup R} [F.IsComm] :
    Ring (TauCeti.FormalGroupHom F F) where
  toAddCommGroup := instAddCommGroupFormalGroupHom
  one := TauCeti.FormalGroupHom.id F
  mul g f := g.comp f
  mul_assoc := TauCeti.FormalGroupHom.comp_assoc
  one_mul := TauCeti.FormalGroupHom.id_comp
  mul_one := TauCeti.FormalGroupHom.comp_id
  zero_mul f := toMvFormalGroupHom_injective (by
    change toMvFormalGroupHom ((0 : TauCeti.FormalGroupHom F F).comp f) = toMvFormalGroupHom 0
    rw [toMvFormalGroupHom_comp, toMvFormalGroupHom_zero]; exact MulZeroClass.zero_mul _)
  mul_zero f := toMvFormalGroupHom_injective (by
    change toMvFormalGroupHom (f.comp (0 : TauCeti.FormalGroupHom F F)) = toMvFormalGroupHom 0
    rw [toMvFormalGroupHom_comp, toMvFormalGroupHom_zero]; exact MulZeroClass.mul_zero _)
  left_distrib h f₁ f₂ := toMvFormalGroupHom_injective (by
    change toMvFormalGroupHom (h.comp (f₁ + f₂)) = toMvFormalGroupHom (h.comp f₁ + h.comp f₂)
    rw [toMvFormalGroupHom_add, toMvFormalGroupHom_comp, toMvFormalGroupHom_add,
      toMvFormalGroupHom_comp, toMvFormalGroupHom_comp]
    exact _root_.left_distrib (toMvFormalGroupHom h) _ _)
  right_distrib g₁ g₂ f := toMvFormalGroupHom_injective (by
    change toMvFormalGroupHom ((g₁ + g₂).comp f) = toMvFormalGroupHom (g₁.comp f + g₂.comp f)
    rw [toMvFormalGroupHom_add, toMvFormalGroupHom_comp, toMvFormalGroupHom_add,
      toMvFormalGroupHom_comp, toMvFormalGroupHom_comp]
    exact _root_.right_distrib (toMvFormalGroupHom g₁) (toMvFormalGroupHom g₂) _)

/-- Ring isomorphism `TauCeti.FormalGroupHom F F ≃+* MvFormalGroupHom`. -/
def formalGroupEndRingEquivMvUnit (F : FormalGroup R) [F.IsComm] :
    TauCeti.FormalGroupHom F F ≃+*
      MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup F) where
  toFun := toMvFormalGroupHom
  invFun := ofMvFormalGroupHom
  left_inv := ofMvFormalGroupHom_toMvFormalGroupHom
  right_inv := toMvFormalGroupHom_ofMvFormalGroupHom
  map_mul' g f := toMvFormalGroupHom_comp g f
  map_add' f g := (formalGroupHomEquivMvUnit F F).map_add f g

@[simp] theorem formalGroupEndRingEquivMvUnit_apply (F : FormalGroup R) [F.IsComm]
    (f : TauCeti.FormalGroupHom F F) :
    formalGroupEndRingEquivMvUnit F f = toMvFormalGroupHom f := by rfl

@[simp] theorem formalGroupEndRingEquivMvUnit_symm_apply (F : FormalGroup R) [F.IsComm]
    (g : MvFormalGroup.MvFormalGroupHom (toMvFormalGroup F) (toMvFormalGroup F)) :
    (formalGroupEndRingEquivMvUnit F).symm g = ofMvFormalGroupHom g := by rfl

private lemma subst_ofMvFormalGroupHom_eq_X {A B : FormalGroup R}
    (a : MvFormalGroup.MvFormalGroupHom (toMvFormalGroup A) (toMvFormalGroup B))
    (b : MvFormalGroup.MvFormalGroupHom (toMvFormalGroup B) (toMvFormalGroup A))
    (hab : a.comp b = MvFormalGroup.MvFormalGroupHom.id (toMvFormalGroup B)) :
    PowerSeries.subst (ofMvFormalGroupHom b).toPowerSeries
      (ofMvFormalGroupHom a).toPowerSeries = PowerSeries.X := by
  have hcomp := congrFun (congrArg MvFormalGroup.MvFormalGroupHom.toSeries hab) ()
  rw [MvFormalGroup.MvFormalGroupHom.comp_toSeries, substComp_apply,
    MvFormalGroup.MvFormalGroupHom.id_toSeries] at hcomp
  rw [PowerSeries.subst_def, show (fun _ : Unit ↦ (ofMvFormalGroupHom b).toPowerSeries) =
    b.toSeries from funext fun ⟨⟩ ↦ rfl, ofMvFormalGroupHom_toPowerSeries]
  exact hcomp

/-- Equivalence `TauCeti.FormalGroupIso F G ≃ MvFormalGroupIso`, preserving strictness, `refl`,
`symm`, and `trans`. -/
def formalGroupIsoEquivMvUnit (F G : FormalGroup R) :
    TauCeti.FormalGroupIso F G ≃
      MvFormalGroup.MvFormalGroupIso (toMvFormalGroup F) (toMvFormalGroup G) where
  toFun e :=
    { toHom := toMvFormalGroupHom e.toHom
      invHom := toMvFormalGroupHom e.invHom
      comp_inv := by rw [← toMvFormalGroupHom_comp, e.toHom_comp_invHom, toMvFormalGroupHom_id]
      inv_comp := by rw [← toMvFormalGroupHom_comp, e.invHom_comp_toHom, toMvFormalGroupHom_id] }
  invFun e :=
    TauCeti.FormalGroupIso.ofSubstEqX (ofMvFormalGroupHom e.toHom) (ofMvFormalGroupHom e.invHom)
      (subst_ofMvFormalGroupHom_eq_X e.toHom e.invHom e.comp_inv)
      (subst_ofMvFormalGroupHom_eq_X e.invHom e.toHom e.inv_comp)
  left_inv e := by
    apply TauCeti.FormalGroupIso.ext; dsimp only
    rw [TauCeti.FormalGroupIso.ofSubstEqX_toHom]; exact ofMvFormalGroupHom_toMvFormalGroupHom _
  right_inv e := by
    ext1 <;> dsimp only
    · rw [TauCeti.FormalGroupIso.ofSubstEqX_toHom]; exact toMvFormalGroupHom_ofMvFormalGroupHom _
    · rw [TauCeti.FormalGroupIso.ofSubstEqX_invHom]; exact toMvFormalGroupHom_ofMvFormalGroupHom _

@[simp] theorem formalGroupIsoEquivMvUnit_toHom (F G : FormalGroup R)
    (e : TauCeti.FormalGroupIso F G) :
    (formalGroupIsoEquivMvUnit F G e).toHom = toMvFormalGroupHom e.toHom := by rfl

@[simp] theorem formalGroupIsoEquivMvUnit_invHom (F G : FormalGroup R)
    (e : TauCeti.FormalGroupIso F G) :
    (formalGroupIsoEquivMvUnit F G e).invHom = toMvFormalGroupHom e.invHom := by rfl

@[simp] theorem formalGroupIsoEquivMvUnit_refl (F : FormalGroup R) :
    formalGroupIsoEquivMvUnit F F (TauCeti.FormalGroupIso.refl F) =
      MvFormalGroup.MvFormalGroupIso.refl (toMvFormalGroup F) := by
  ext1 <;> simp [TauCeti.FormalGroupIso.refl_toHom, TauCeti.FormalGroupIso.refl_invHom]

@[simp] theorem formalGroupIsoEquivMvUnit_symm (F G : FormalGroup R)
    (e : TauCeti.FormalGroupIso F G) :
    formalGroupIsoEquivMvUnit G F e.symm = (formalGroupIsoEquivMvUnit F G e).symm := by
  ext1 <;> simp [TauCeti.FormalGroupIso.symm_toHom, TauCeti.FormalGroupIso.symm_invHom]

@[simp] theorem formalGroupIsoEquivMvUnit_trans {F G H : FormalGroup R}
    (e₁ : TauCeti.FormalGroupIso F G) (e₂ : TauCeti.FormalGroupIso G H) :
    formalGroupIsoEquivMvUnit F H (e₁.trans e₂) =
      (formalGroupIsoEquivMvUnit F G e₁).trans (formalGroupIsoEquivMvUnit G H e₂) := by
  ext1 <;> simp [TauCeti.FormalGroupIso.trans_toHom, TauCeti.FormalGroupIso.trans_invHom]

private lemma toMvFormalGroupHom_jacobian_apply {F G : FormalGroup R}
    (f : TauCeti.FormalGroupHom F G) :
    (toMvFormalGroupHom f).jacobian () () = PowerSeries.coeff 1 f.toPowerSeries := by
  rw [MvFormalGroup.MvFormalGroupHom.jacobian_def,
    MvPowerSeries.originJacobian_eq_coeff_single, toMvFormalGroupHom_toSeries]; rfl

theorem formalGroupIsoEquivMvUnit_isStrict_iff (F G : FormalGroup R)
    (e : TauCeti.FormalGroupIso F G) :
    (formalGroupIsoEquivMvUnit F G e).IsStrict ↔ e.IsStrict := by
  rw [MvFormalGroup.MvFormalGroupIso.isStrict_iff, formalGroupIsoEquivMvUnit_toHom]
  constructor
  · intro h; refine ⟨?_⟩
    have h1 := congrArg (fun M : Matrix Unit Unit R ↦ M () ()) h
    rw [toMvFormalGroupHom_jacobian_apply] at h1; exact h1
  · intro h; ext i j; cases i; cases j
    rw [toMvFormalGroupHom_jacobian_apply, Matrix.one_apply_eq]; exact h.coeff_one

end HomIsoBridge

section RationalLogarithmEndRing

variable {K : Type*} [CommRing K] [Algebra ℚ K]

private lemma toMvFormalGroup_logIso_eq (F : FormalGroup K) [F.IsComm] :
    (toMvFormalGroup_additive (R := K) ▸
      formalGroupIsoEquivMvUnit F (FormalGroup.𝔾ₐ (R := K)) F.logIso) =
      (toMvFormalGroup F).logIso := by
  refine MvFormalGroup.eq_logIso_of_isStrict (toMvFormalGroup F) _ ?_
  have hcast : ∀ (H : MvFormalGroup Unit K) (hH : H = MvFormalGroup.additive Unit K)
      (e : MvFormalGroup.MvFormalGroupIso (toMvFormalGroup F) H),
      e.IsStrict → (hH ▸ e).IsStrict := fun _ hH _ he ↦ by subst hH; exact he
  exact hcast _ (toMvFormalGroup_additive (R := K)) _
    (by rw [formalGroupIsoEquivMvUnit_isStrict_iff]; infer_instance)

@[simp] theorem toMvFormalGroup_logSeries (F : FormalGroup K) [F.IsComm] :
    (toMvFormalGroup F).logSeries = fun _ ↦ F.log := by
  have h := congrArg (fun e : MvFormalGroup.MvFormalGroupIso (toMvFormalGroup F)
      (MvFormalGroup.additive Unit K) ↦ e.toHom.toSeries) (toMvFormalGroup_logIso_eq F)
  have hc : ∀ (H : MvFormalGroup Unit K) (hH : H = MvFormalGroup.additive Unit K)
      (e : MvFormalGroup.MvFormalGroupIso (toMvFormalGroup F) H),
      (hH ▸ e).toHom.toSeries = e.toHom.toSeries := fun _ hH _ ↦ by subst hH; rfl
  rw [MvFormalGroup.logIso_toHom_toSeries, hc _ toMvFormalGroup_additive _,
    formalGroupIsoEquivMvUnit_toHom] at h
  funext ⟨⟩
  rw [← h, toMvFormalGroupHom_toSeries, FormalGroup.logIso_toHom, FormalGroup.logHom_toPowerSeries]

@[simp] theorem toMvFormalGroup_expSeries (F : FormalGroup K) [F.IsComm] :
    (toMvFormalGroup F).expSeries = fun _ ↦ F.exp := by
  have h := congrArg (fun e : MvFormalGroup.MvFormalGroupIso (toMvFormalGroup F)
      (MvFormalGroup.additive Unit K) ↦ e.invHom.toSeries) (toMvFormalGroup_logIso_eq F)
  have hc : ∀ (H : MvFormalGroup Unit K) (hH : H = MvFormalGroup.additive Unit K)
      (e : MvFormalGroup.MvFormalGroupIso (toMvFormalGroup F) H),
      (hH ▸ e).invHom.toSeries = e.invHom.toSeries := fun _ hH _ ↦ by subst hH; rfl
  rw [MvFormalGroup.logIso_invHom_toSeries, hc _ toMvFormalGroup_additive _,
    formalGroupIsoEquivMvUnit_invHom] at h
  funext ⟨⟩
  rw [← h, toMvFormalGroupHom_toSeries, FormalGroup.logIso_invHom, FormalGroup.expHom_toPowerSeries]

/-- Transporting `F.logIso` along `formalGroupIsoEquivMvUnit` recovers `(toMvFormalGroup F).logIso`
componentwise and heterogeneously. -/
theorem formalGroupIsoEquivMvUnit_logIso (F : FormalGroup K) [F.IsComm] :
    ((formalGroupIsoEquivMvUnit F (FormalGroup.𝔾ₐ (R := K)) F.logIso).toHom.toSeries =
        (toMvFormalGroup F).logIso.toHom.toSeries ∧
      (formalGroupIsoEquivMvUnit F (FormalGroup.𝔾ₐ (R := K)) F.logIso).invHom.toSeries =
        (toMvFormalGroup F).logIso.invHom.toSeries) ∧
    HEq (formalGroupIsoEquivMvUnit F (FormalGroup.𝔾ₐ (R := K)) F.logIso)
      (toMvFormalGroup F).logIso := by
  have hto : (formalGroupIsoEquivMvUnit F (FormalGroup.𝔾ₐ (R := K)) F.logIso).toHom.toSeries =
      (toMvFormalGroup F).logIso.toHom.toSeries := by
    funext ⟨⟩; simp [FormalGroup.logIso_toHom, FormalGroup.logHom_toPowerSeries,
      MvFormalGroup.logIso_toHom_toSeries]
  have hinv : (formalGroupIsoEquivMvUnit F (FormalGroup.𝔾ₐ (R := K)) F.logIso).invHom.toSeries =
      (toMvFormalGroup F).logIso.invHom.toSeries := by
    funext ⟨⟩; simp [FormalGroup.logIso_invHom, FormalGroup.expHom_toPowerSeries,
      MvFormalGroup.logIso_invHom_toSeries]
  have hc : ∀ (H : MvFormalGroup Unit K) (hH : H = MvFormalGroup.additive Unit K)
      (e : MvFormalGroup.MvFormalGroupIso (toMvFormalGroup F) H), HEq e (hH ▸ e) :=
    fun _ hH _ ↦ by subst hH; rfl
  exact ⟨⟨hto, hinv⟩,
    (hc _ toMvFormalGroup_additive _).trans (heq_of_eq (toMvFormalGroup_logIso_eq F))⟩

/-- **Universal Lazard strict-coordinate logarithm bridge over `ℚ`-algebras**. -/
theorem rationalLazard_logarithm_strictIsoAdditive
    (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* K)
    {σ : Type*} [Finite σ] [DecidableEq σ] (G : MvFormalGroup σ K) [G.IsComm] :
    let Fs := TauCeti.LazardRing.formalGroup.map (f.comp MvPolynomial.C)
    let Ft := TauCeti.LazardRing.formalGroup.map (f.comp TauCeti.LazardRing.rightUnit)
    (∃! e : TauCeti.FormalGroupIso Fs (FormalGroup.𝔾ₐ (R := K)), e.IsStrict) ∧
    (∃! e : MvFormalGroup.MvFormalGroupIso (toMvFormalGroup Fs) (MvFormalGroup.additive Unit K),
      e.IsStrict) ∧
    ((pointStrictIso f).trans Ft.logIso = Fs.logIso) ∧
    (PowerSeries.subst
        (TauCeti.FormalCoordinate.map f
          TauCeti.FormalCoordinate.universalStrictCoordinate).toPowerSeries
        Ft.log = Fs.log) ∧
    ((formalGroupIsoEquivMvUnit Fs Ft (pointStrictIso f)).trans (toMvFormalGroup Ft).logIso =
      (toMvFormalGroup Fs).logIso) ∧
    (∃! e : MvFormalGroup.MvFormalGroupIso G (MvFormalGroup.additive σ K), e.IsStrict) := by
  intro Fs Ft; let _ := Fintype.ofFinite σ
  refine ⟨⟨Fs.logIso, inferInstance, fun e _ ↦ Fs.eq_logIso e⟩,
    ⟨(toMvFormalGroup Fs).logIso, MvFormalGroup.isStrict_logIso _,
      fun e he ↦ MvFormalGroup.eq_logIso_of_isStrict _ e he⟩,
    TauCeti.FormalGroupIso.trans_logIso (pointStrictIso f), ?_, ?_,
    ⟨G.logIso, MvFormalGroup.isStrict_logIso G,
      fun e he ↦ MvFormalGroup.eq_logIso_of_isStrict G e he⟩⟩
  · have h := (pointStrictIso f).toHom.subst_log
    have h1 : PowerSeries.coeff 1 (pointStrictIso f).toHom.toPowerSeries = 1 :=
      (instIsStrictPointStrictIso f).coeff_one
    rw [h1, one_smul, pointStrictIso_toHom_toPowerSeries] at h; exact h
  · refine MvFormalGroup.eq_logIso_of_isStrict (toMvFormalGroup Fs) _
      (MvFormalGroup.MvFormalGroupIso.isStrict_trans _ _ ?_
        (MvFormalGroup.isStrict_logIso (toMvFormalGroup Ft)))
    rw [formalGroupIsoEquivMvUnit_isStrict_iff]; exact instIsStrictPointStrictIso f

/-- Canonical ring isomorphism `Matrix Unit Unit R ≃+* R`. -/
def unitMatrixRingEquiv (R : Type*) [Semiring R] : Matrix Unit Unit R ≃+* R where
  toFun M := M () ()
  invFun r := Matrix.of fun _ _ ↦ r
  left_inv M := by ext i j; cases i; cases j; rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

@[simp] theorem unitMatrixRingEquiv_apply {R : Type*} [Semiring R] (M : Matrix Unit Unit R) :
    unitMatrixRingEquiv R M = M () () := by rfl

@[simp] theorem unitMatrixRingEquiv_symm_apply {R : Type*} [Semiring R] (r : R) (i j : Unit) :
    (unitMatrixRingEquiv R).symm r i j = r := by rfl

/-- Over a commutative `ℚ`-algebra `K`, the tangent coefficient gives
`TauCeti.FormalGroupHom F F ≃+* K`. -/
def rationalOneDimEndRingEquiv (F : FormalGroup K) [F.IsComm] :
    TauCeti.FormalGroupHom F F ≃+* K where
  toFun f := PowerSeries.coeff 1 f.toPowerSeries
  invFun c := TauCeti.FormalGroupHom.ofCoeffOne F F c
  left_inv f := by
    dsimp only; rw [← TauCeti.FormalGroupHom.coeffOneEquiv_apply,
      ← TauCeti.FormalGroupHom.coeffOneEquiv_symm_apply]
    exact (TauCeti.FormalGroupHom.coeffOneEquiv F F).left_inv f
  right_inv c := by
    dsimp only; rw [← TauCeti.FormalGroupHom.coeffOneEquiv_symm_apply,
      ← TauCeti.FormalGroupHom.coeffOneEquiv_apply]
    exact (TauCeti.FormalGroupHom.coeffOneEquiv F F).right_inv c
  map_mul' g f := TauCeti.FormalGroupHom.coeff_one_comp g f
  map_add' f g := by
    rw [← toMvFormalGroupHom_jacobian_apply (f + g), ← toMvFormalGroupHom_jacobian_apply f,
      ← toMvFormalGroupHom_jacobian_apply g, toMvFormalGroupHom_add,
      MvFormalGroup.MvFormalGroupHom.jacobian_def, MvFormalGroup.MvFormalGroupHom.add_toSeries,
      (toMvFormalGroup F).originJacobian_evalPair
        (toMvFormalGroupHom f).zero_constantCoeff (toMvFormalGroupHom g).zero_constantCoeff,
      Matrix.add_apply, ← MvFormalGroup.MvFormalGroupHom.jacobian_def,
      ← MvFormalGroup.MvFormalGroupHom.jacobian_def]

@[simp] theorem rationalOneDimEndRingEquiv_apply (F : FormalGroup K) [F.IsComm]
    (f : TauCeti.FormalGroupHom F F) :
    rationalOneDimEndRingEquiv F f = PowerSeries.coeff 1 f.toPowerSeries := by rfl

@[simp] theorem rationalOneDimEndRingEquiv_symm_toPowerSeries (F : FormalGroup K) [F.IsComm]
    (c : K) :
    ((rationalOneDimEndRingEquiv F).symm c).toPowerSeries = PowerSeries.subst (c • F.log) F.exp :=
  TauCeti.FormalGroupHom.ofCoeffOne_toPowerSeries c

/-- **Matrix and 1-D/multivariate endomorphism ring bridge** over a commutative `ℚ`-algebra `K`. -/
theorem mvAdditiveEndRing_equiv_matrixRing
    {σ : Type*} [Fintype σ] [DecidableEq σ] (G : MvFormalGroup σ K) [G.IsComm]
    (F : FormalGroup K) [F.IsComm] :
    ((MvFormalGroup.additiveEndRingEquiv (σ := σ) (K := K)).toAddEquiv =
        MvFormalGroup.additiveHomEquiv (σ := σ) (τ := σ) (K := K)) ∧
    (MvFormalGroup.endMatrixRingEquiv (MvFormalGroup.additive σ K) =
      MvFormalGroup.additiveEndRingEquiv) ∧
    (∀ A : Matrix σ σ K,
      (MvFormalGroup.additiveEndRingEquiv (σ := σ) (K := K)).symm A =
        MvFormalGroup.MvFormalGroupHom.ofLinear A) ∧
    (∀ A : Matrix σ σ K,
      (MvFormalGroup.endMatrixRingEquiv G).symm A =
        (G.expIso.toHom.comp (MvFormalGroup.MvFormalGroupHom.ofLinear A)).comp G.logIso.toHom) ∧
    ((formalGroupEndRingEquivMvUnit F).trans
        ((MvFormalGroup.endMatrixRingEquiv (toMvFormalGroup F)).trans
          (unitMatrixRingEquiv K)) =
      rationalOneDimEndRingEquiv F) := by
  refine ⟨AddEquiv.ext fun f ↦ by
      change MvFormalGroup.additiveEndRingEquiv f = MvFormalGroup.additiveHomEquiv f
      rw [MvFormalGroup.additiveEndRingEquiv_apply, MvFormalGroup.additiveHomEquiv_apply],
    RingEquiv.ext fun f ↦ by
      rw [MvFormalGroup.endMatrixRingEquiv_apply, MvFormalGroup.additiveEndRingEquiv_apply],
    fun A ↦ MvFormalGroup.additiveEndRingEquiv_symm_apply A,
    fun A ↦ MvFormalGroup.endMatrixRingEquiv_symm_apply A, ?_⟩
  ext f; simp only [RingEquiv.trans_apply, formalGroupEndRingEquivMvUnit_apply,
    MvFormalGroup.endMatrixRingEquiv_apply, unitMatrixRingEquiv_apply,
    toMvFormalGroupHom_jacobian_apply, rationalOneDimEndRingEquiv_apply]

end RationalLogarithmEndRing

end UnitEquivBridge

/-! ## Section 4: Non-Vacuity Concrete Witnesses over `ℤ` and `ℚ` -/

section ConcreteWitnesses

/-- Concrete positive witness over `ℤ`: `𝔾ₘ` and `φ(X) = X + X ^ 2` realize a nontrivial
strict coordinate change `φ • 𝔾ₘ ≠ 𝔾ₘ`, satisfy Hopf algebroid inversion with
`coeff 2 φ⁻¹ = -1`, and embed into `MvFormalGroup Unit ℤ`. -/
theorem witness_int_hopfAlgebroid_coordinateChange :
    ∃ (φ : TauCeti.FormalCoordinate ℤ) (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* ℤ),
      φ = TauCeti.FormalCoordinate.ofStrictCoeffs (Pi.single 1 (1 : ℤ)) ∧
      TauCeti.LazardRing.formalGroup.map (f.comp MvPolynomial.C) = FormalGroup.𝔾ₘ ∧
      TauCeti.LazardRing.formalGroup.map (f.comp TauCeti.LazardRing.rightUnit) =
        φ • FormalGroup.𝔾ₘ ∧
      (pointStrictIso f).IsStrict ∧
      (pointStrictIso f).toHom.toPowerSeries = PowerSeries.X + PowerSeries.X ^ 2 ∧
      φ • (FormalGroup.𝔾ₘ (R := ℤ)) ≠ FormalGroup.𝔾ₘ ∧
      composePoint f (invPoint f) (invPoint_comp_C f).symm = idPoint (f.comp MvPolynomial.C) ∧
      PowerSeries.coeff 2 (pointStrictIso (invPoint f)).toHom.toPowerSeries = -1 ∧
      MvPowerSeries.coeff (Finsupp.single (Sum.inl ()) 1 + Finsupp.single (Sum.inr ()) 1)
        ((toMvFormalGroup (FormalGroup.𝔾ₘ (R := ℤ))).toSeries ()) = 1 := by
  let φ : TauCeti.FormalCoordinate ℤ :=
    TauCeti.FormalCoordinate.ofStrictCoeffs (Pi.single 1 (1 : ℤ))
  let p : {F : FormalGroup ℤ // F.IsComm} × (TauCeti.FormalCoordinate.linearCoeff (R := ℤ)).ker :=
    (⟨FormalGroup.𝔾ₘ, inferInstance⟩,
      ⟨φ, TauCeti.FormalCoordinate.ofStrictCoeffs_mem_ker_linearCoeff _⟩)
  let f : MvPolynomial ℕ+ TauCeti.LazardRing →+* ℤ := TauCeti.LazardRing.coordinateChangeLift p
  have hs : TauCeti.LazardRing.formalGroup.map (f.comp MvPolynomial.C) = FormalGroup.𝔾ₘ := by
    rw [TauCeti.LazardRing.coordinateChangeLift_comp_C, TauCeti.LazardRing.map_lift]
  have ht : TauCeti.LazardRing.formalGroup.map (f.comp TauCeti.LazardRing.rightUnit) =
      φ • FormalGroup.𝔾ₘ := by
    rw [TauCeti.LazardRing.coordinateChangeLift_comp_rightUnit, TauCeti.LazardRing.map_lift]
  have hφ_series : φ.toPowerSeries = PowerSeries.X + PowerSeries.X ^ 2 := by
    simpa [φ] using TauCeti.FormalCoordinate.toPowerSeries_ofStrictCoeffs_single (1 : ℕ+) (1 : ℤ)
  have hpt_series : (pointStrictIso f).toHom.toPowerSeries = PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [pointStrictIso_toHom_toPowerSeries,
      TauCeti.LazardRing.map_coordinateChangeLift_universalStrictCoordinate]; exact hφ_series
  have hne : φ • (FormalGroup.𝔾ₘ (R := ℤ)) ≠ FormalGroup.𝔾ₘ := by
    intro heq
    let q : ℤ →+* ℚ := Int.castRingHom ℚ
    have hq := congrArg (FormalGroup.map · q) heq
    rw [FormalGroup.map_smul, FormalGroup.map_𝔾ₘ] at hq
    have hlog := (FormalGroup.log_smul (FormalGroup.𝔾ₘ (R := ℚ))
      (TauCeti.FormalCoordinate.map q φ)).symm.trans (congrArg (fun F : FormalGroup ℚ ↦ F.log) hq)
    have hlin : (TauCeti.FormalCoordinate.linearCoeff
        (TauCeti.FormalCoordinate.map q φ) : ℚ) = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp (by
        rw [show φ = TauCeti.FormalCoordinate.ofStrictCoeffs (Pi.single 1 (1 : ℤ)) from rfl,
          TauCeti.FormalCoordinate.map_ofStrictCoeffs]
        exact TauCeti.FormalCoordinate.ofStrictCoeffs_mem_ker_linearCoeff _))
    rw [hlin, one_smul] at hlog
    have hlog_exp := congrArg (fun s ↦ PowerSeries.subst s (FormalGroup.𝔾ₘ (R := ℚ)).exp) hlog
    rw [FormalGroup.subst_subst_log_exp (FormalGroup.𝔾ₘ (R := ℚ))
      ((TauCeti.FormalCoordinate.map q φ)⁻¹.hasSubst), FormalGroup.subst_log_exp] at hlog_exp
    have h1 : TauCeti.FormalCoordinate.map q φ = 1 := inv_eq_one.mp
      (TauCeti.FormalCoordinate.ext (by rw [hlog_exp, TauCeti.FormalCoordinate.toPowerSeries_one]))
    have hc2 := congrArg (PowerSeries.coeff 2 ∘ TauCeti.FormalCoordinate.toPowerSeries) h1
    simp only [Function.comp_apply, TauCeti.FormalCoordinate.toPowerSeries_map, hφ_series,
      map_add, map_pow, PowerSeries.map_X, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      TauCeti.FormalCoordinate.toPowerSeries_one] at hc2
    norm_num at hc2
  have hinv_coeff : PowerSeries.coeff 2 (pointStrictIso (invPoint f)).toHom.toPowerSeries = -1 := by
    rw [pointStrictIso_toHom_toPowerSeries, map_invPoint_universalStrictCoordinate,
      TauCeti.LazardRing.map_coordinateChangeLift_universalStrictCoordinate p]
    change PowerSeries.coeff 2 φ⁻¹.toPowerSeries = -1
    have hmul := congrArg (PowerSeries.coeff 2) (TauCeti.FormalCoordinate.toPowerSeries_mul_inv φ)
    rw [TauCeti.FormalCoordinate.toPowerSeries_mul,
      PowerSeries.coeff_subst_eq_sum_range _ φ⁻¹.constantCoeff_toPowerSeries,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add] at hmul
    have hc0 : PowerSeries.coeff 0 φ.toPowerSeries = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, φ.constantCoeff_toPowerSeries]
    have hc1 : PowerSeries.coeff 1 φ.toPowerSeries = 1 := by rw [hφ_series]; simp
    have hc2 : PowerSeries.coeff 2 φ.toPowerSeries = 1 := by
      rw [hφ_series, map_add, PowerSeries.coeff_X]; simp
    have hc0_inv : PowerSeries.coeff 0 φ⁻¹.toPowerSeries = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, φ⁻¹.constantCoeff_toPowerSeries]
    have hc1_inv : PowerSeries.coeff 1 φ⁻¹.toPowerSeries = 1 := by
      rw [← TauCeti.FormalCoordinate.val_linearCoeff, map_inv,
        show TauCeti.FormalCoordinate.linearCoeff φ = 1 from
          MonoidHom.mem_ker.mp (TauCeti.FormalCoordinate.ofStrictCoeffs_mem_ker_linearCoeff _)]
      simp
    have hsq2 : PowerSeries.coeff 2 (φ⁻¹.toPowerSeries ^ 2) = 1 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty]
      dsimp only [Nat.reduceAdd, Nat.reduceSub, Finset.sum_empty]
      rw [zero_add, hc0_inv, hc1_inv, zero_mul, mul_zero, zero_add, add_zero, one_mul]
    rw [hc0, hc1, hc2, zero_smul, zero_add, pow_one, smul_eq_mul, one_mul, smul_eq_mul, one_mul,
      hsq2, PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ by cases h] at hmul
    omega
  have hmv_coeff : MvPowerSeries.coeff
      (Finsupp.single (Sum.inl ()) 1 + Finsupp.single (Sum.inr ()) 1)
      ((toMvFormalGroup (FormalGroup.𝔾ₘ (R := ℤ))).toSeries ()) = 1 := by
    have hd : Finsupp.single (Sum.inl () : Unit ⊕ Unit) 1 + Finsupp.single (Sum.inr ()) 1 =
        Finsupp.embDomain TauCeti.unitSumUnitEquivFinTwo.symm.toEmbedding
          (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) := by
      simp [Finsupp.embDomain_add, Finsupp.embDomain_single]
    rw [toMvFormalGroup_toSeries, hd, coeff_embDomain_rename_equiv, FormalGroup.𝔾ₘ_toPowerSeries,
      map_add, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
      ite_eq_right_iff.mpr (fun h ↦ by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h),
      ite_eq_right_iff.mpr (fun h ↦ by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h),
      MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one,
      MvPowerSeries.coeff_monomial, ite_eq_left rfl, add_zero, zero_add]
  exact ⟨φ, f, rfl, hs, ht, instIsStrictPointStrictIso f, hpt_series, hne,
    composePoint_invPoint_right f, hinv_coeff, hmv_coeff⟩

/-- Concrete positive witness over `ℚ`: `MvFormalGroup.twistQuad ℚ` has a unique strict
logarithm isomorphism, explicit inverse, and non-commutative `2 × 2` endomorphism ring. -/
theorem witness_rat_twistQuad_logIso_matrixEnd :
    (∃! e : MvFormalGroup.MvFormalGroupIso (MvFormalGroup.twistQuad ℚ)
        (MvFormalGroup.additive (Fin 2) ℚ), e.IsStrict) ∧
    (MvFormalGroup.twistQuad ℚ).invSeries =
      ![-MvPowerSeries.X 0 + MvPowerSeries.X 1 ^ 2, -MvPowerSeries.X 1] ∧
    (∃ g₁ g₂ : MvFormalGroup.MvFormalGroupHom (MvFormalGroup.twistQuad ℚ)
        (MvFormalGroup.twistQuad ℚ),
      g₁.jacobian = Matrix.of ![ ![(2 : ℚ), 1], ![0, 3] ] ∧
      g₂.jacobian = Matrix.of ![ ![(1 : ℚ), 0], ![1, 1] ] ∧
      g₁ * g₂ ≠ g₂ * g₁) := by
  let G := MvFormalGroup.twistQuad ℚ
  refine ⟨⟨G.logIso, MvFormalGroup.isStrict_logIso G,
      fun e he ↦ MvFormalGroup.eq_logIso_of_isStrict G e he⟩,
    MvFormalGroup.twistQuad_invSeries, ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![ ![2, 1], ![0, 3] ]
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![ ![1, 0], ![1, 1] ]
  let g₁ := (MvFormalGroup.endMatrixRingEquiv G).symm A
  let g₂ := (MvFormalGroup.endMatrixRingEquiv G).symm B
  have hj₁ : g₁.jacobian = A := by
    rw [← MvFormalGroup.endMatrixRingEquiv_apply g₁,
      (MvFormalGroup.endMatrixRingEquiv G).apply_symm_apply]
  have hj₂ : g₂.jacobian = B := by
    rw [← MvFormalGroup.endMatrixRingEquiv_apply g₂,
      (MvFormalGroup.endMatrixRingEquiv G).apply_symm_apply]
  refine ⟨g₁, g₂, hj₁, hj₂, fun heq ↦ ?_⟩
  have hj := congrArg (MvFormalGroup.endMatrixRingEquiv G) heq
  rw [map_mul, map_mul, MvFormalGroup.endMatrixRingEquiv_apply,
    MvFormalGroup.endMatrixRingEquiv_apply, hj₁, hj₂] at hj
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) hj
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Concrete positive witness over `ℚ`: Lazard strict coordinate change on `𝔾ₘ (R := ℚ)`
transports `logIso` and matches `rationalOneDimEndRingEquiv` and `unitMatrixRingEquiv`. -/
theorem witness_rat_lazard_logIso :
    ∃ (f : MvPolynomial ℕ+ TauCeti.LazardRing →+* ℚ),
      ((pointStrictIso f).trans
        (TauCeti.LazardRing.formalGroup.map (f.comp TauCeti.LazardRing.rightUnit)).logIso =
        (TauCeti.LazardRing.formalGroup.map (f.comp MvPolynomial.C)).logIso) ∧
      ((formalGroupIsoEquivMvUnit _ _ (pointStrictIso f)).trans
        (toMvFormalGroup (TauCeti.LazardRing.formalGroup.map
          (f.comp TauCeti.LazardRing.rightUnit))).logIso =
        (toMvFormalGroup (TauCeti.LazardRing.formalGroup.map
          (f.comp MvPolynomial.C))).logIso) ∧
      ((toMvFormalGroup (FormalGroup.𝔾ₘ (R := ℚ))).logSeries () = PowerSeries.log ℚ) ∧
      ((unitMatrixRingEquiv ℚ) ((MvFormalGroup.endMatrixRingEquiv
        (toMvFormalGroup (FormalGroup.𝔾ₘ (R := ℚ))))
        ((formalGroupEndRingEquivMvUnit (FormalGroup.𝔾ₘ (R := ℚ)))
          ((rationalOneDimEndRingEquiv (FormalGroup.𝔾ₘ (R := ℚ))).symm 3))) = 3) := by
  let φ : TauCeti.FormalCoordinate ℚ :=
    TauCeti.FormalCoordinate.ofStrictCoeffs (Pi.single 1 (1 : ℚ))
  let f : MvPolynomial ℕ+ TauCeti.LazardRing →+* ℚ :=
    TauCeti.LazardRing.coordinateChangeLift
      (⟨FormalGroup.𝔾ₘ, inferInstance⟩,
        ⟨φ, TauCeti.FormalCoordinate.ofStrictCoeffs_mem_ker_linearCoeff _⟩)
  have hlog := rationalLazard_logarithm_strictIsoAdditive f (MvFormalGroup.additive Unit ℚ)
  refine ⟨f, hlog.2.2.1, hlog.2.2.2.2.1, by rw [toMvFormalGroup_logSeries, FormalGroup.log_𝔾ₘ], ?_⟩
  have hbridge := (mvAdditiveEndRing_equiv_matrixRing
    (MvFormalGroup.additive Unit ℚ) (FormalGroup.𝔾ₘ (R := ℚ))).2.2.2.2
  have hval := congrArg (fun e : TauCeti.FormalGroupHom (FormalGroup.𝔾ₘ (R := ℚ)) _ ≃+* ℚ ↦
    e ((rationalOneDimEndRingEquiv (FormalGroup.𝔾ₘ (R := ℚ))).symm 3)) hbridge
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.apply_symm_apply] at hval
  exact hval

end ConcreteWitnesses

end

end RingTheory.LazardHopfAlgebroidLogInterop
