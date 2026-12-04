module

public import PaperLib.RingTheory.Ideal.FractionalIdeal.Canonical
public import PaperLib.RingTheory.LocalRing.AnalyticallyReduced
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.SetTheory.Cardinal.ENat
public import TauCeti.RingTheory.Conductor

import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Admissible One-Dimensional Local Rings, Discrete Valuation Branches, and Conductors

This module introduces admissible one-dimensional local rings (`IsLocalRing.IsAdmissibleRing`)
together with their discrete valuation branches (`IsLocalRing.BranchIndex`,
`IsLocalRing.BranchDVR`), residual rationality (`IsLocalRing.IsResiduallyRational`),
normalization and conductor fractional ideals, and concrete `[Nontrivial]` witnesses.

## Main declarations

- `IsLocalRing.BranchIndex`, `IsLocalRing.BranchDVR`, `IsLocalRing.nonempty_branchIndex`,
  `IsLocalRing.IsResiduallyRational`, `IsLocalRing.isResiduallyRational_def`,
  `IsLocalRing.isResiduallyRational_iff`, `IsLocalRing.under_asIdeal_branchIndex`,
  `IsLocalRing.instIsLocalHomAlgebraMapBranchDVR`,
  `IsLocalRing.isResiduallyRational_iff_surjective_residueField_map`,
  `IsLocalRing.IsResiduallyRational.residueFieldEquivBranch`.
- `IsLocalRing.IsAdmissibleRing`, `IsLocalRing.isAdmissibleRing_iff`,
  `IsLocalRing.IsAdmissibleRing.mk_of_isAnalyticallyReduced`,
  `IsLocalRing.IsAdmissibleRing.isReduced`, `IsLocalRing.IsAdmissibleRing.krullDimLE_one`,
  `IsLocalRing.IsAdmissibleRing.finite_integralClosure`,
  `IsLocalRing.IsAdmissibleRing.isNoetherianRing_integralClosure`,
  `IsLocalRing.IsAdmissibleRing.isReduced_integralClosure`,
  `IsLocalRing.IsAdmissibleRing.isPrincipalIdealRing_integralClosure`,
  `IsLocalRing.IsAdmissibleRing.finite_branchIndex`,
  `IsLocalRing.IsAdmissibleRing.isDomain_branchDVR`,
  `IsLocalRing.IsAdmissibleRing.isDiscreteValuationRing_branchDVR`,
  `IsLocalRing.IsAdmissibleRing.residueFieldEquivBranch`,
  `IsLocalRing.IsAdmissibleRing.isFractional_integralClosure`,
  `IsLocalRing.IsAdmissibleRing.integralClosureFractionalIdeal`,
  `IsLocalRing.IsAdmissibleRing.conductorFractionalIdeal`,
  `IsLocalRing.IsAdmissibleRing.conductorFractionalIdeal_eq_coeIdeal`.
- `IsLocalRing.isAdmissibleRing_powerSeries_rat`, `IsLocalRing.not_isAdmissibleRing_zmod_four`.
-/

public section

open scoped nonZeroDivisors

namespace IsLocalRing

/-! ### 1. Branch index, discrete valuation branches, and residual rationality -/

section ResidualRationality

/-- The index type of analytic/algebraic branches of `R`: maximal ideals of its normalization
`integralClosure R (FractionRing R)`. -/
abbrev BranchIndex (R : Type*) [CommRing R] :=
  MaximalSpectrum ↥(integralClosure R (FractionRing R))

/-- The local ring of the normalization `integralClosure R (FractionRing R)` at branch `i`. -/
abbrev BranchDVR (R : Type*) [CommRing R] (i : BranchIndex R) :=
  Localization.AtPrime i.asIdeal

/-- Every local ring has at least one branch. -/
theorem nonempty_branchIndex (R : Type*) [CommRing R] [IsLocalRing R] :
    Nonempty (BranchIndex R) :=
  nonempty_maximalSpectrum_integralClosure R

/-- A commutative ring `R` is *residually rational* along its normalization if for every maximal
ideal `M` of `integralClosure R (FractionRing R)`, the canonical map `R →+* S ⧸ M` is surjective.
When `R` is local, this says every branch residue field `S ⧸ M` is isomorphic to `ResidueField R`.
-/
def IsResiduallyRational (R : Type*) [CommRing R] : Prop :=
  ∀ i : BranchIndex R,
    Function.Surjective
      ((Ideal.Quotient.mk i.asIdeal).comp (algebraMap R ↥(integralClosure R (FractionRing R))))

/-- Definitional unfolding of `IsLocalRing.IsResiduallyRational`. -/
theorem isResiduallyRational_def {R : Type*} [CommRing R] :
    IsResiduallyRational R ↔
      ∀ i : BranchIndex R,
        Function.Surjective
          ((Ideal.Quotient.mk i.asIdeal).comp
            (algebraMap R ↥(integralClosure R (FractionRing R)))) :=
  Iff.rfl

/-- Elementwise characterization of `IsLocalRing.IsResiduallyRational`. -/
@[simp, grind =]
theorem isResiduallyRational_iff {R : Type*} [CommRing R] :
    IsResiduallyRational R ↔
      ∀ (i : BranchIndex R) (s : integralClosure R (FractionRing R)),
        ∃ r : R, algebraMap R ↥(integralClosure R (FractionRing R)) r - s ∈ i.asIdeal := by
  refine forall_congr' fun i ↦ ⟨fun h s ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h (Ideal.Quotient.mk i.asIdeal s)
    exact ⟨r, Ideal.Quotient.eq.mp hr⟩
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r, hr⟩ := h s
    exact ⟨r, Ideal.Quotient.eq.mpr hr⟩

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Every maximal ideal of the normalization `integralClosure R (FractionRing R)` contracts to the
unique maximal ideal `maximalIdeal R`. -/
theorem under_asIdeal_branchIndex (i : BranchIndex R) :
    i.asIdeal.under R = maximalIdeal R :=
  eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal i.asIdeal)

/-- The canonical algebra map `R → BranchDVR R i` is a local ring homomorphism. -/
instance instIsLocalHomAlgebraMapBranchDVR (i : BranchIndex R) :
    IsLocalHom (algebraMap R (BranchDVR R i)) := by
  refine ⟨fun r hr ↦ ?_⟩
  by_contra hr_not
  have hrm : r ∈ maximalIdeal R := (mem_maximalIdeal r).mpr hr_not
  have hrI : algebraMap R ↥(integralClosure R (FractionRing R)) r ∈ i.asIdeal := by
    have : r ∈ i.asIdeal.under R := (under_asIdeal_branchIndex i).symm ▸ hrm
    exact this
  have hmem : algebraMap R (BranchDVR R i) r ∈ maximalIdeal (BranchDVR R i) := by
    rw [IsScalarTower.algebraMap_apply R ↥(integralClosure R (FractionRing R)) (BranchDVR R i),
      ← IsLocalization.AtPrime.map_eq_maximalIdeal i.asIdeal]
    exact Ideal.mem_map_of_mem _ hrI
  exact (mem_maximalIdeal _).mp hmem hr

/-- Residual rationality is equivalent to surjectivity of the induced residue-field maps
`ResidueField R →+* ResidueField (BranchDVR R i)` for all branches `i`. -/
theorem isResiduallyRational_iff_surjective_residueField_map :
    IsResiduallyRational R ↔
      ∀ i : BranchIndex R,
        Function.Surjective (ResidueField.map (algebraMap R (BranchDVR R i))) := by
  refine forall_congr' fun i ↦ ?_
  let S := integralClosure R (FractionRing R)
  let e : (↥S ⧸ i.asIdeal) ≃ₐ[↥S] (BranchDVR R i ⧸ maximalIdeal (BranchDVR R i)) :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal i.asIdeal (BranchDVR R i)
  have hcomm (r : R) :
      ResidueField.map (algebraMap R (BranchDVR R i)) (residue R r) =
        e (Ideal.Quotient.mk i.asIdeal (algebraMap R ↥S r)) := by
    rw [ResidueField.map_residue,
      IsScalarTower.algebraMap_apply R ↥S (BranchDVR R i),
      IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk]
    rfl
  constructor
  · intro hsurj z
    obtain ⟨q, rfl⟩ := e.surjective z
    obtain ⟨r, hr⟩ := hsurj q
    exact ⟨residue R r, (hcomm r).trans (congrArg e hr)⟩
  · intro hsurj q
    obtain ⟨x, hx⟩ := hsurj (e q)
    obtain ⟨r, rfl⟩ := residue_surjective x
    refine ⟨r, e.injective ?_⟩
    change e (Ideal.Quotient.mk i.asIdeal (algebraMap R ↥S r)) = e q
    rw [← hcomm r, hx]

/-- For a residually rational local ring `R` and branch `i`, the canonical residue-field ring
equivalence `ResidueField R ≃+* ResidueField (BranchDVR R i)`. -/
noncomputable def IsResiduallyRational.residueFieldEquivBranch (h : IsResiduallyRational R)
    (i : BranchIndex R) : ResidueField R ≃+* ResidueField (BranchDVR R i) :=
  RingEquiv.ofBijective (ResidueField.map (algebraMap R (BranchDVR R i)))
    ⟨(ResidueField.map (algebraMap R (BranchDVR R i))).injective,
      (isResiduallyRational_iff_surjective_residueField_map.mp h) i⟩

/-- Evaluation of `IsResiduallyRational.residueFieldEquivBranch` on `residue R r`. -/
@[simp, grind =]
theorem IsResiduallyRational.residueFieldEquivBranch_apply_residue (h : IsResiduallyRational R)
    (i : BranchIndex R) (r : R) :
    h.residueFieldEquivBranch i (residue R r) =
      residue (BranchDVR R i) (algebraMap R (BranchDVR R i) r) :=
  ResidueField.map_residue (algebraMap R (BranchDVR R i)) r

end ResidualRationality

/-! ### 2. Admissible one-dimensional local rings, normalization, and conductor -/

section AdmissibleRing

/-- An *admissible local ring* is a one-dimensional Cohen–Macaulay (in particular Noetherian),
analytically reduced, residually rational local ring whose residue field has cardinality at least
the number of branches (`ENat.card (BranchIndex R) ≤ ENat.card (ResidueField R)`). -/
class IsAdmissibleRing (R : Type*) [CommRing R] [IsLocalRing R] : Prop
    extends TauCeti.Ring.IsCohenMacaulay R where
  /-- Krull dimension of `R` equals `1`. -/
  ringKrullDim_eq_one : ringKrullDim R = 1
  /-- The maximal-ideal adic completion of `R` is reduced. -/
  isAnalyticallyReduced : IsAnalyticallyReduced R
  /-- Every branch residue field coincides with `ResidueField R`. -/
  isResiduallyRational : IsResiduallyRational R
  /-- The residue field has at least as many elements as there are branches. -/
  branch_card_le_residueField_card : ENat.card (BranchIndex R) ≤ ENat.card (ResidueField R)

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Logical characterization of `IsLocalRing.IsAdmissibleRing`. -/
theorem isAdmissibleRing_iff :
    IsAdmissibleRing R ↔
      TauCeti.Ring.IsCohenMacaulay R ∧ ringKrullDim R = 1 ∧ IsAnalyticallyReduced R ∧
        IsResiduallyRational R ∧ ENat.card (BranchIndex R) ≤ ENat.card (ResidueField R) :=
  ⟨fun h ↦ ⟨h.toIsCohenMacaulay, h.ringKrullDim_eq_one, h.isAnalyticallyReduced,
      h.isResiduallyRational, h.branch_card_le_residueField_card⟩,
   fun ⟨hCM, hdim, hred, hrat, hcard⟩ ↦
      { toIsCohenMacaulay := hCM
        ringKrullDim_eq_one := hdim
        isAnalyticallyReduced := hred
        isResiduallyRational := hrat
        branch_card_le_residueField_card := hcard }⟩

/-- Constructor for `IsLocalRing.IsAdmissibleRing` inferring `TauCeti.Ring.IsCohenMacaulay R`
automatically from Noetherianity, analytic reducedness, and `ringKrullDim R = 1`. -/
theorem IsAdmissibleRing.mk_of_isAnalyticallyReduced [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) (hred : IsAnalyticallyReduced R)
    (hrat : IsResiduallyRational R)
    (hcard : ENat.card (BranchIndex R) ≤ ENat.card (ResidueField R)) :
    IsAdmissibleRing R := by
  have : IsReduced R := hred.isReduced
  have : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one hdim
  exact ⟨hdim, hred, hrat, hcard⟩

namespace IsAdmissibleRing

variable (R) [IsAdmissibleRing R]

/-- Every admissible local ring is reduced. -/
theorem isReduced : IsReduced R :=
  (IsAdmissibleRing.isAnalyticallyReduced (R := R)).isReduced

/-- Every admissible local ring has Krull dimension at most `1`. -/
theorem krullDimLE_one : Ring.KrullDimLE 1 R :=
  Ring.krullDimLE_iff.mpr (IsAdmissibleRing.ringKrullDim_eq_one (R := R)).le

/-- The normalization of an admissible local ring is a finite `R`-module. -/
theorem finite_integralClosure : Module.Finite R ↥(integralClosure R (FractionRing R)) := by
  have : Ring.KrullDimLE 1 R := krullDimLE_one R
  exact (IsAdmissibleRing.isAnalyticallyReduced (R := R)).finite_integralClosure

/-- The normalization of an admissible local ring is Noetherian. -/
theorem isNoetherianRing_integralClosure :
    IsNoetherianRing ↥(integralClosure R (FractionRing R)) := by
  have : Ring.KrullDimLE 1 R := krullDimLE_one R
  exact (IsAdmissibleRing.isAnalyticallyReduced (R := R)).isNoetherianRing_integralClosure

/-- The normalization of an admissible local ring is reduced. -/
theorem isReduced_integralClosure :
    IsReduced ↥(integralClosure R (FractionRing R)) :=
  (IsAdmissibleRing.isAnalyticallyReduced (R := R)).isReduced_integralClosure

/-- The normalization of an admissible local ring is a principal ideal ring. -/
theorem isPrincipalIdealRing_integralClosure :
    IsPrincipalIdealRing ↥(integralClosure R (FractionRing R)) := by
  have : Ring.KrullDimLE 1 R := krullDimLE_one R
  exact (IsAdmissibleRing.isAnalyticallyReduced (R := R)).isPrincipalIdealRing_integralClosure

/-- An admissible local ring has finitely many branches. -/
theorem finite_branchIndex : Finite (BranchIndex R) := by
  have : Ring.KrullDimLE 1 R := krullDimLE_one R
  exact (IsAdmissibleRing.isAnalyticallyReduced (R := R)).finite_maximalSpectrum_integralClosure

/-- Each branch localization `BranchDVR R i` of an admissible local ring is an integral domain. -/
theorem isDomain_branchDVR (i : BranchIndex R) : IsDomain (BranchDVR R i) :=
  (IsAdmissibleRing.isAnalyticallyReduced (R := R)).isDomain_localization_atPrime_integralClosure
    i.asIdeal

/-- Each branch localization `BranchDVR R i` of an admissible local ring is a discrete valuation
ring. -/
theorem isDiscreteValuationRing_branchDVR (i : BranchIndex R) :
    have : IsDomain (BranchDVR R i) := isDomain_branchDVR R i
    IsDiscreteValuationRing (BranchDVR R i) :=
  (IsAdmissibleRing.isAnalyticallyReduced (R := R))
    |>.isDiscreteValuationRing_localization_atPrime_integralClosure
      (IsAdmissibleRing.ringKrullDim_eq_one (R := R)) i

/-- The canonical residue-field ring equivalence `ResidueField R ≃+* ResidueField (BranchDVR R i)`
for a branch `i` of an admissible local ring `R`. -/
noncomputable def residueFieldEquivBranch (i : BranchIndex R) :
    ResidueField R ≃+* ResidueField (BranchDVR R i) :=
  (IsAdmissibleRing.isResiduallyRational (R := R)).residueFieldEquivBranch i

/-- Evaluation of `IsAdmissibleRing.residueFieldEquivBranch` on `residue R r`. -/
@[simp, grind =]
theorem residueFieldEquivBranch_apply_residue (i : BranchIndex R) (r : R) :
    residueFieldEquivBranch R i (residue R r) =
      residue (BranchDVR R i) (algebraMap R (BranchDVR R i) r) :=
  (IsAdmissibleRing.isResiduallyRational (R := R)).residueFieldEquivBranch_apply_residue i r

/-- The normalization `integralClosure R (FractionRing R)` is a fractional `R`-submodule of
`FractionRing R`. -/
theorem isFractional_integralClosure :
    IsFractional R⁰ (integralClosure R (FractionRing R)).toSubmodule := by
  have : Module.Finite R ↥(integralClosure R (FractionRing R)) := finite_integralClosure R
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := ↥(integralClosure R (FractionRing R)))
  have hden (x : ↥(integralClosure R (FractionRing R))) :
      ∃ d : R⁰, ∃ a : R, algebraMap R (FractionRing R) a =
        algebraMap R (FractionRing R) d.1 * x.1 := by
    obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj R⁰ x.1
    exact ⟨d, a, by rw [← had, mul_comm]⟩
  choose d a hda using hden
  let D : R⁰ := ∏ x ∈ s, d x
  refine ⟨D.1, D.2, fun y hy ↦ ?_⟩
  rw [IsLocalization.IsInteger, Algebra.smul_def]
  have hy_span :
      (⟨y, hy⟩ : ↥(integralClosure R (FractionRing R))) ∈ Submodule.span R (s : Set _) :=
    hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun z _ ↦
      ∃ b : R, algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) D.1 * z.1)
    (fun z hz ↦ ?_) ⟨0, by simp⟩
    (fun z₁ z₂ _ _ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂, Subalgebra.coe_add,
      mul_add]⟩)
    (fun r z _ ⟨b, hb⟩ ↦ ⟨r * b, by
      rw [map_mul, hb, Subalgebra.coe_smul, Algebra.smul_def, mul_left_comm]⟩)
    hy_span
  classical
  have hsplit : D.1 = (∏ x ∈ s.erase z, (d x).1) * (d z).1 := by
    have hmul := Finset.mul_prod_erase s (fun x ↦ (d x).1) hz
    rw [mul_comm] at hmul
    exact (map_prod (Submonoid.subtype R⁰) d s).trans hmul.symm
  refine ⟨(∏ x ∈ s.erase z, (d x).1) * a z, ?_⟩
  rw [map_mul, hda z, hsplit, map_mul, mul_assoc]

/-- The normalization `integralClosure R (FractionRing R)` viewed as a fractional ideal of `R` in
`FractionRing R`. -/
@[expose] noncomputable def integralClosureFractionalIdeal :
    FractionalIdeal R⁰ (FractionRing R) :=
  ⟨(integralClosure R (FractionRing R)).toSubmodule, isFractional_integralClosure R⟩

/-- Definitional characterization of `IsAdmissibleRing.integralClosureFractionalIdeal`. -/
theorem integralClosureFractionalIdeal_def :
    integralClosureFractionalIdeal R =
      ⟨(integralClosure R (FractionRing R)).toSubmodule, isFractional_integralClosure R⟩ :=
  rfl

/-- Underlying submodule of `IsAdmissibleRing.integralClosureFractionalIdeal`. -/
@[simp, grind =]
theorem coe_integralClosureFractionalIdeal :
    (integralClosureFractionalIdeal R : Submodule R (FractionRing R)) =
      (integralClosure R (FractionRing R)).toSubmodule :=
  rfl

/-- Membership in `IsAdmissibleRing.integralClosureFractionalIdeal`. -/
@[simp, grind =]
theorem mem_integralClosureFractionalIdeal_iff {x : FractionRing R} :
    x ∈ integralClosureFractionalIdeal R ↔ x ∈ integralClosure R (FractionRing R) :=
  Iff.rfl

/-- `1 ≤ integralClosureFractionalIdeal R`. -/
theorem one_le_integralClosureFractionalIdeal :
    (1 : FractionalIdeal R⁰ (FractionRing R)) ≤ integralClosureFractionalIdeal R := by
  intro x hx
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hx
  exact (integralClosure R (FractionRing R)).algebraMap_mem r

/-- The normalization fractional ideal is regular. -/
theorem isRegular_integralClosureFractionalIdeal :
    PaperLib.FractionalIdeal.IsRegular (integralClosureFractionalIdeal R) :=
  PaperLib.FractionalIdeal.isRegular_one.mono (one_le_integralClosureFractionalIdeal R)

/-- The conductor fractional ideal `(1 :_Q R̃)` of an admissible local ring `R`. -/
@[expose] noncomputable def conductorFractionalIdeal : FractionalIdeal R⁰ (FractionRing R) :=
  PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R))
    (integralClosureFractionalIdeal R) (isRegular_integralClosureFractionalIdeal R)

/-- Definitional characterization of `IsAdmissibleRing.conductorFractionalIdeal`. -/
theorem conductorFractionalIdeal_def :
    conductorFractionalIdeal R =
      PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R))
        (integralClosureFractionalIdeal R) (isRegular_integralClosureFractionalIdeal R) :=
  rfl

/-- The conductor fractional ideal coincides with the image of `TauCeti.Algebra.conductor R R̃`
as an integral ideal of `R`. -/
theorem conductorFractionalIdeal_eq_coeIdeal :
    conductorFractionalIdeal R =
      ((TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) := by
  ext x
  rw [conductorFractionalIdeal_def, PaperLib.FractionalIdeal.mem_colon_iff,
    FractionalIdeal.mem_coeIdeal]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff R⁰).mp
      (hx 1 (integralClosure R (FractionRing R)).one_mem)
    rw [mul_one] at ha
    refine ⟨a, TauCeti.Algebra.mem_conductor_iff.mpr fun s ↦ ?_, ha⟩
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (hx s.1 s.2)
    refine ⟨c, Subtype.ext ?_⟩
    simpa only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, ha] using hc
  · rintro ⟨a, ha, rfl⟩ y hy
    obtain ⟨c, hc⟩ := (TauCeti.Algebra.mem_conductor_iff.mp ha) ⟨y, hy⟩
    refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨c, ?_⟩
    simpa only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul] using congrArg Subtype.val hc

/-- The conductor fractional ideal of an admissible local ring is regular. -/
theorem isRegular_conductorFractionalIdeal :
    PaperLib.FractionalIdeal.IsRegular (conductorFractionalIdeal R) :=
  PaperLib.FractionalIdeal.isRegular_one.colon (isRegular_integralClosureFractionalIdeal R)

end IsAdmissibleRing

end AdmissibleRing

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `PowerSeries ℚ` is a nontrivial admissible local ring. -/
theorem isAdmissibleRing_powerSeries_rat :
    Nontrivial (PowerSeries ℚ) ∧ IsAdmissibleRing (PowerSeries ℚ) := by
  let R := PowerSeries ℚ
  have hred : IsAnalyticallyReduced R := isAnalyticallyReduced_and_ringKrullDim_powerSeries_rat.2.1
  have hdim : ringKrullDim R = 1 := isAnalyticallyReduced_and_ringKrullDim_powerSeries_rat.2.2
  have hbot : integralClosure R (FractionRing R) = ⊥ :=
    IsIntegrallyClosed.integralClosure_eq_bot (R := R) (K := FractionRing R)
  have hsurj : Function.Surjective (algebraMap R ↥(integralClosure R (FractionRing R))) := by
    intro ⟨y, hy⟩
    rw [hbot, Algebra.mem_bot] at hy
    obtain ⟨r, rfl⟩ := hy
    exact ⟨r, rfl⟩
  have hrat : IsResiduallyRational R := fun _ ↦
    (Ideal.Quotient.mk_surjective).comp hsurj
  have hbij : Function.Bijective (algebraMap R ↥(integralClosure R (FractionRing R))) :=
    ⟨Function.Injective.of_comp (f := Subtype.val) (IsFractionRing.injective R (FractionRing R)),
      hsurj⟩
  let e : R ≃+* ↥(integralClosure R (FractionRing R)) := RingEquiv.ofBijective _ hbij
  have : IsLocalRing ↥(integralClosure R (FractionRing R)) := e.isLocalRing
  have hsub : Subsingleton (BranchIndex R) := ⟨fun i j ↦
    MaximalSpectrum.ext ((eq_maximalIdeal i.isMaximal).trans (eq_maximalIdeal j.isMaximal).symm)⟩
  have hcard : ENat.card (BranchIndex R) ≤ ENat.card (ResidueField R) :=
    ((ENat.card_le_one_iff_subsingleton (BranchIndex R)).mpr hsub).trans
      ((ENat.one_le_card_iff_nonempty (ResidueField R)).mpr inferInstance)
  exact ⟨inferInstance, IsAdmissibleRing.mk_of_isAnalyticallyReduced hdim hred hrat hcard⟩

/-- Negative `[Nontrivial]` witness: `ZMod 4` is a nontrivial local ring that is not admissible.
-/
theorem not_isAdmissibleRing_zmod_four :
    ∃ (_ : IsLocalRing (ZMod 4)), Nontrivial (ZMod 4) ∧ ¬ IsAdmissibleRing (ZMod 4) := by
  obtain ⟨hloc, hnt, _, hnotred⟩ := not_isAnalyticallyReduced_zmod_four
  exact ⟨hloc, hnt, fun hadm ↦ hnotred hadm.isAnalyticallyReduced⟩

end Witnesses

end IsLocalRing
