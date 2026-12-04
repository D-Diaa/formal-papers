module

public import PaperLib.LowDimTopology.FourManifold.FourManifoldClassification
public import TauCeti.LinearAlgebra.IntegralLattice.CoordinatePower

import PaperLib.LinearAlgebra.IntegralLattice.Transvection.Basic
import PaperLib.LinearAlgebra.IntegralLattice.Transvection.OrthogonalLift
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Signature Congruences, Indefinite Bounds, and Wall-Chamber Geometry for 4-Manifolds

This module develops the rational inertia and signature API (under standard Lean axioms) for
integral bilinear forms and oriented closed `4`-manifolds, constructs the canonical indefinite even
unimodular lattice families `(-E₈)² ⊕ H^m` and `E₈ ⊕ H^m`, formalizes the Donaldson
wall-and-chamber equivalence relation directly on `LinearMap.BilinForm ℤ A`, proves base-case
witnesses and hypothesis-sharpness counterexamples under standard Lean axioms, and registers the
canonical published `megatheorem` pillar of Furuta (2001) together with its
`@[megatheorem_corollary]` consequences.

## Main definitions

- **Integral bilinear form inertia & signature**: `PaperLib.LinearMap.BilinForm.sigPosInt`,
  `PaperLib.LinearMap.BilinForm.sigNegInt`, `PaperLib.LinearMap.BilinForm.signatureInt`,
  `PaperLib.LinearMap.BilinForm.rankInt`.
- **Donaldson walls and chambers**: `PaperLib.LinearMap.BilinForm.IsDonaldsonWallClass`,
  `PaperLib.LinearMap.BilinForm.IsOffDonaldsonWalls`,
  `PaperLib.LinearMap.BilinForm.SeparatesPeriodPoints`,
  `PaperLib.LinearMap.BilinForm.AreInSameDonaldsonChamber`.
- **4-manifold Betti and signature invariants**: `PaperLib.HomologicalOrientation.b2Pos`,
  `PaperLib.HomologicalOrientation.b2Neg`, `PaperLib.HomologicalOrientation.b2`,
  `PaperLib.HomologicalOrientation.signature`.
- **Even unimodular lattices**: `PaperLib.IntegralLattice.hyperbolicPow`,
  `PaperLib.IntegralLattice.negE8TwicePlusHyp`, `PaperLib.IntegralLattice.e8PlusHyp`.

## Main results

- **Inertia & isometry invariance**: `PaperLib.LinearMap.BilinForm.IsometryEquiv.sigPosInt_eq`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.sigNegInt_eq`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.signatureInt_eq`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.rankInt_eq`,
  `PaperLib.LinearMap.BilinForm.isTorsionFree_of_isDefiniteOnInt`, and exact agreement with
  `TauCeti.IntegralLattice` (`PaperLib.IntegralLattice.integralForm_sigPosInt`,
  `PaperLib.IntegralLattice.integralForm_sigNegInt`,
  `PaperLib.IntegralLattice.integralForm_signatureInt`,
  `PaperLib.IntegralLattice.integralForm_rankInt`).
- **Donaldson chambers**: `PaperLib.LinearMap.BilinForm.equivalence_areInSameDonaldsonChamber`,
  `PaperLib.LinearMap.BilinForm.areInSameDonaldsonChamber_iff_not_separatesPeriodPoints`.
- **4-manifold invariants**: `PaperLib.HomologicalOrientation.signature_eq_b2Pos_sub_b2Neg` and
  atlas-independence (`PaperLib.HomologicalOrientation.b2_eq_of_chartedSpace`,
  `PaperLib.HomologicalOrientation.signature_eq_or_eq_neg_of_chartedSpace`,
  `PaperLib.HomologicalOrientation.abs_signature_eq_of_chartedSpace`,
  `PaperLib.HomologicalOrientation.b2Pos_b2Neg_of_chartedSpace`,
  `PaperLib.HomologicalOrientation.isEvenInt_iff_of_chartedSpace`).
- **Witnesses (under standard Lean axioms) & sharpness** (in
  `PaperLib.Topology.Manifold`): `sphere_four_signature_zero`,
  `hyperbolicPlane_furuta_equality`, `k3Lattice_furuta_equality`,
  `not_sixteen_dvd_signature_typeE8`, `not_sixteen_dvd_signature_unitLattice_one`,
  `sphere_four_violates_furuta_without_indefinite`, `negE8TwicePlusHyp_one_violates_furuta`.
- **Canonical megatheorems & corollaries** (in `PaperLib.Topology.Manifold`):
  `furuta_ten_eighths_bound`,
  `donaldson_subsingleton_integralCohomology_two_of_isEven_isDefinite`,
  `donaldson_freedman_homeomorph_sphere_four_of_isEven_isDefinite`,
  `donaldson_freedman_diffeomorph_sphere_four_of_smoothPoincare`,
  `furuta_ten_eighths_bound_rat`, `freedman_unique_realization_of_isEven`,
  `freedman_unique_e8Manifold`.

## References

* S. K. Donaldson, *An application of gauge theory to four-dimensional topology*, J. Differential
  Geom. 18 (1983), no. 2, 279–315, doi:10.4310/jdg/1214437665.
* M. Furuta, *Monopole equation and the 11/8-conjecture*, Math. Res. Lett. 8 (2001), no. 3,
  279–291, doi:10.4310/mrl.2001.v8.n3.a5.
* S. K. Donaldson, *The orientation of Yang-Mills moduli spaces and 4-manifold topology*, J.
  Differential Geom. 26 (1987), no. 3, 397–428, doi:10.4310/jdg/1214441485.
* M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. 17 (1982),
  no. 3, 357–453, doi:10.4310/jdg/1214437136.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Clarendon Press,
  Oxford (1990), doi:10.1093/oso/9780198535539.001.0001.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS (1999), ISBN 0-8218-0994-6, doi:10.1090/gsm/020.
* A. Scorpan, *The Wild World of 4-Manifolds*, AMS (2005).
-/

public section

open CategoryTheory Module
open scoped Manifold ContDiff TensorProduct

namespace PaperLib

/-! ## Rational Inertia and Signature for Integral Bilinear Forms -/

namespace LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm

section IntSignature

variable {A A₁ A₂ : Type*} [AddCommGroup A] [Module ℤ A]
  [AddCommGroup A₁] [Module ℤ A₁] [AddCommGroup A₂] [Module ℤ A₂]

private theorem baseChange_rat_neg (B : BilinForm ℤ A) :
    (-B).baseChange ℚ = -(B.baseChange ℚ) := by
  refine _root_.LinearMap.ext fun x ↦ _root_.LinearMap.ext fun y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    induction y using TensorProduct.inductionOn with
    | tmul q' a' => simp only [baseChange_tmul, _root_.LinearMap.neg_apply, neg_smul]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, _root_.LinearMap.neg_apply, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, _root_.LinearMap.add_apply, _root_.LinearMap.neg_apply, hx₁, hx₂]

private theorem subsingleton_rat_tensor [Subsingleton A] : Subsingleton (ℚ ⊗[ℤ] A) := by
  refine Subsingleton.intro fun x y ↦ ?_
  have hzero : ∀ z : ℚ ⊗[ℤ] A, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q a => rw [Subsingleton.elim a 0, TensorProduct.tmul_zero]
    | add z₁ z₂ hz₁ hz₂ => rw [hz₁, hz₂, add_zero]
  rw [hzero x, hzero y]

/-- Positive index of inertia `b₂⁺` of an integral bilinear form via `B.baseChange ℚ`. -/
noncomputable def sigPosInt (B : BilinForm ℤ A) : ℕ :=
  _root_.sigPos (B.baseChange ℚ).toQuadraticMap

/-- Definitional unfolding of `sigPosInt B`. -/
theorem sigPosInt_def (B : BilinForm ℤ A) :
    sigPosInt B = _root_.sigPos (B.baseChange ℚ).toQuadraticMap := (rfl)

/-- Negative index of inertia `b₂⁻` of an integral bilinear form via `B.baseChange ℚ`. -/
noncomputable def sigNegInt (B : BilinForm ℤ A) : ℕ :=
  _root_.sigNeg (B.baseChange ℚ).toQuadraticMap

/-- Definitional unfolding of `sigNegInt B`. -/
theorem sigNegInt_def (B : BilinForm ℤ A) :
    sigNegInt B = _root_.sigNeg (B.baseChange ℚ).toQuadraticMap := (rfl)

/-- Integer signature `σ(B) = sigPosInt B - sigNegInt B` of an integral bilinear form. -/
noncomputable def signatureInt (B : BilinForm ℤ A) : ℤ :=
  (sigPosInt B : ℤ) - sigNegInt B

/-- Definitional unfolding of `signatureInt B`. -/
theorem signatureInt_def (B : BilinForm ℤ A) :
    signatureInt B = (sigPosInt B : ℤ) - sigNegInt B := (rfl)

/-- Rational rank `dim_ℚ (ℚ ⊗[ℤ] A)` of the carrier of an integral bilinear form. -/
noncomputable def rankInt : BilinForm ℤ A → ℕ :=
  fun _ ↦ Module.finrank ℚ (ℚ ⊗[ℤ] A)

/-- Definitional unfolding of `rankInt B`. -/
theorem rankInt_def (B : BilinForm ℤ A) :
    rankInt B = Module.finrank ℚ (ℚ ⊗[ℤ] A) := (rfl)

/-- Negating an integral bilinear form swaps `sigPosInt` with `sigNegInt`. -/
@[simp] theorem sigPosInt_neg (B : BilinForm ℤ A) : sigPosInt (-B) = sigNegInt B := by
  rw [sigPosInt_def, sigNegInt_def, baseChange_rat_neg,
    _root_.LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg]

/-- Negating an integral bilinear form swaps `sigNegInt` with `sigPosInt`. -/
@[simp] theorem sigNegInt_neg (B : BilinForm ℤ A) : sigNegInt (-B) = sigPosInt B := by
  rw [sigNegInt_def, sigPosInt_def, baseChange_rat_neg,
    _root_.LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]

/-- Negating an integral bilinear form negates its integer signature. -/
@[simp] theorem signatureInt_neg (B : BilinForm ℤ A) :
    signatureInt (-B) = -signatureInt B := by
  rw [signatureInt_def, signatureInt_def, sigPosInt_neg, sigNegInt_neg]; ring

/-- Negating an integral bilinear form preserves its rational rank. -/
@[simp] theorem rankInt_neg (B : BilinForm ℤ A) : rankInt (-B) = rankInt B := (rfl)

/-- On a subsingleton `ℤ`-module, `rankInt` vanishes. -/
theorem rankInt_of_subsingleton [Subsingleton A] (B : BilinForm ℤ A) : rankInt B = 0 := by
  have := subsingleton_rat_tensor (A := A); exact Module.finrank_zero_of_subsingleton

/-- On a subsingleton `ℤ`-module, `sigPosInt` vanishes. -/
theorem sigPosInt_of_subsingleton [Subsingleton A] (B : BilinForm ℤ A) :
    sigPosInt B = 0 := by
  have := subsingleton_rat_tensor (A := A)
  have hle := sigPos_le_finrank (B.baseChange ℚ).toQuadraticMap
  rw [Module.finrank_zero_of_subsingleton] at hle; exact Nat.le_zero.mp hle

/-- On a subsingleton `ℤ`-module, `sigNegInt` vanishes. -/
theorem sigNegInt_of_subsingleton [Subsingleton A] (B : BilinForm ℤ A) :
    sigNegInt B = 0 := by
  simpa only [sigPosInt_neg] using sigPosInt_of_subsingleton (-B)

/-- On a subsingleton `ℤ`-module, `signatureInt` vanishes. -/
theorem signatureInt_of_subsingleton [Subsingleton A] (B : BilinForm ℤ A) :
    signatureInt B = 0 := by
  rw [signatureInt_def, sigPosInt_of_subsingleton, sigNegInt_of_subsingleton]; simp

section IsometryInvariance

variable {B₁ : BilinForm ℤ A₁} {B₂ : BilinForm ℤ A₂}

/-- Isometric integral bilinear forms have the same positive index of inertia. -/
theorem IsometryEquiv.sigPosInt_eq (e : B₁.IsometryEquiv B₂) : sigPosInt B₁ = sigPosInt B₂ :=
  (_root_.LinearMap.BilinForm.Equivalent.toQuadraticMap ⟨e.baseChange ℚ⟩).sigPos_eq

/-- Isometric integral bilinear forms have the same negative index of inertia. -/
theorem IsometryEquiv.sigNegInt_eq (e : B₁.IsometryEquiv B₂) : sigNegInt B₁ = sigNegInt B₂ :=
  (_root_.LinearMap.BilinForm.Equivalent.toQuadraticMap ⟨e.baseChange ℚ⟩).sigNeg_eq

/-- Isometric integral bilinear forms have the same integer signature. -/
theorem IsometryEquiv.signatureInt_eq (e : B₁.IsometryEquiv B₂) :
    signatureInt B₁ = signatureInt B₂ := by
  rw [signatureInt_def, signatureInt_def, IsometryEquiv.sigPosInt_eq e,
    IsometryEquiv.sigNegInt_eq e]

/-- Isometric integral bilinear forms have the same rational rank. -/
theorem IsometryEquiv.rankInt_eq (e : B₁.IsometryEquiv B₂) : rankInt B₁ = rankInt B₂ :=
  LinearEquiv.finrank_eq (e.toLinearEquiv.baseChange ℤ ℚ A₁ A₂)

end IsometryInvariance

/-- Any `ℤ`-module supporting a definite integral bilinear form is torsion-free. -/
theorem isTorsionFree_of_isDefiniteOnInt {B : BilinForm ℤ A} (hdef : IsDefiniteOnInt B) :
    Module.IsTorsionFree ℤ A := by
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x hax ↦ ?_
  by_cases ha : a = 0
  · exact Or.inl ha
  · right; by_contra hx
    have hax' : a • x = 0 := (int_smul_eq_zsmul ‹Module ℤ A› a x).symm.trans hax
    have hmul : a * B x x = 0 := by
      calc a * B x x = B (a • x) x := by rw [map_zsmul, _root_.LinearMap.smul_apply]; rfl
        _ = 0 := by rw [hax', map_zero, _root_.LinearMap.zero_apply]
    have hB0 : B x x = 0 := (mul_eq_zero.mp hmul).resolve_left ha
    rcases (isDefiniteOnInt_iff B).mp hdef with hpos | hneg
    · exact ((isPosDefOnInt_iff B).mp hpos x hx).ne' hB0
    · exact ((isNegDefOnInt_iff B).mp hneg x hx).ne hB0

end IntSignature

/-! ## Donaldson Wall and Chamber Theory on Integral Bilinear Forms -/

section DonaldsonWalls

variable {A A₁ A₂ : Type*} [AddCommGroup A] [Module ℤ A]
  [AddCommGroup A₁] [Module ℤ A₁] [AddCommGroup A₂] [Module ℤ A₂]

/-- A cohomology class `ξ : A` is a **Donaldson wall class** of type `(c, d)` for `B` if
`ξ ≡ c (mod 2)` in `A` and `-d ≤ B ξ ξ < 0`. -/
def IsDonaldsonWallClass (B : BilinForm ℤ A) (c : A) (d : ℤ) (ξ : A) : Prop :=
  (∃ η : A, ξ - c = (2 : ℤ) • η) ∧ -d ≤ B ξ ξ ∧ B ξ ξ < 0

/-- Definitional characterization of `IsDonaldsonWallClass`. -/
theorem isDonaldsonWallClass_iff (B : BilinForm ℤ A) (c : A) (d : ℤ) (ξ : A) :
    IsDonaldsonWallClass B c d ξ ↔ (∃ η : A, ξ - c = (2 : ℤ) • η) ∧ -d ≤ B ξ ξ ∧ B ξ ξ < 0 :=
  Iff.rfl

/-- Negating a class preserves the Donaldson wall class property. -/
@[simp] theorem isDonaldsonWallClass_neg_iff (B : BilinForm ℤ A) (c : A) (d : ℤ)
    (ξ : A) : IsDonaldsonWallClass B c d (-ξ) ↔ IsDonaldsonWallClass B c d ξ := by
  have hmod : ∀ x : A, (∃ η : A, x - c = (2 : ℤ) • η) → ∃ η : A, -x - c = (2 : ℤ) • η := by
    rintro x ⟨η, hη⟩; refine ⟨-η - c, ?_⟩; rw [eq_add_of_sub_eq' hη, two_zsmul, two_zsmul]; abel
  simp only [isDonaldsonWallClass_iff, map_neg, _root_.LinearMap.neg_apply, neg_neg]
  exact and_congr ⟨fun h ↦ by simpa only [neg_neg] using hmod (-ξ) h, hmod ξ⟩ Iff.rfl

/-- For nonpositive energy parameter `d ≤ 0`, no Donaldson wall classes exist. -/
theorem not_isDonaldsonWallClass_of_nonpos (B : BilinForm ℤ A) (c : A) {d : ℤ}
    (hd : d ≤ 0) (ξ : A) : ¬ IsDonaldsonWallClass B c d ξ := fun ⟨_, hlo, hhi⟩ ↦ by omega

/-- Bilinear-form isometries transport Donaldson wall classes. -/
theorem IsometryEquiv.isDonaldsonWallClass_iff {B₁ : BilinForm ℤ A₁}
    {B₂ : BilinForm ℤ A₂} (e : B₁.IsometryEquiv B₂) (c : A₁) (d : ℤ) (ξ : A₁) :
    IsDonaldsonWallClass B₂ (e c) d (e ξ) ↔ IsDonaldsonWallClass B₁ c d ξ := by
  simp only [LinearMap.BilinForm.isDonaldsonWallClass_iff, e.map_app ξ ξ]
  refine and_congr ⟨fun ⟨η, hη⟩ ↦ ⟨e.symm η, e.toLinearEquiv.injective ?_⟩,
    fun ⟨η, hη⟩ ↦ ⟨e η, by rw [← map_sub, hη, map_zsmul]⟩⟩ Iff.rfl
  simpa only [_root_.LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv, map_sub, map_zsmul,
    e.apply_symm_apply] using hη

section Chambers

variable {R : Type*} [CommRing R]

/-- A period point `w : R ⊗[ℤ] A` lies off all Donaldson walls of type `(c, d)` if it pairs
non-trivially with every wall class of type `(c, d)`. -/
def IsOffDonaldsonWalls (B : BilinForm ℤ A) (c : A) (d : ℤ) (w : R ⊗[ℤ] A) : Prop :=
  ∀ ξ : A, IsDonaldsonWallClass B c d ξ → B.baseChange R (1 ⊗ₜ[ℤ] ξ) w ≠ 0

/-- Definitional characterization of `IsOffDonaldsonWalls`. -/
theorem isOffDonaldsonWalls_iff (B : BilinForm ℤ A) (c : A) (d : ℤ) (w : R ⊗[ℤ] A) :
    IsOffDonaldsonWalls B c d w ↔
      ∀ ξ : A, IsDonaldsonWallClass B c d ξ → B.baseChange R (1 ⊗ₜ[ℤ] ξ) w ≠ 0 := Iff.rfl

section OrderedChambers

variable [LinearOrder R]

/-- A wall class `ξ : A` separates two period points `w₁, w₂ : R ⊗[ℤ] A` when `B_R(1 ⊗ ξ, ·)`
takes strictly opposite signs on `w₁` and `w₂`. -/
def SeparatesPeriodPoints (B : BilinForm ℤ A) (ξ : A) (w₁ w₂ : R ⊗[ℤ] A) : Prop :=
  B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₁ * B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₂ < 0

/-- Definitional characterization of `SeparatesPeriodPoints`. -/
theorem separatesPeriodPoints_iff (B : BilinForm ℤ A) (ξ : A) (w₁ w₂ : R ⊗[ℤ] A) :
    SeparatesPeriodPoints B ξ w₁ w₂ ↔
      B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₁ * B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₂ < 0 := Iff.rfl

/-- Wall separation is symmetric in the two period points. -/
theorem separatesPeriodPoints_symm (B : BilinForm ℤ A) (ξ : A) (w₁ w₂ : R ⊗[ℤ] A) :
    SeparatesPeriodPoints B ξ w₁ w₂ ↔ SeparatesPeriodPoints B ξ w₂ w₁ := by
  simp only [separatesPeriodPoints_iff, mul_comm]

/-- Negating a wall class preserves separation of two period points. -/
@[simp] theorem separatesPeriodPoints_neg_wall (B : BilinForm ℤ A) (ξ : A)
    (w₁ w₂ : R ⊗[ℤ] A) :
    SeparatesPeriodPoints B (-ξ) w₁ w₂ ↔ SeparatesPeriodPoints B ξ w₁ w₂ := by
  simp only [separatesPeriodPoints_iff, TensorProduct.tmul_neg, map_neg, _root_.LinearMap.neg_apply,
    neg_mul_neg]

/-- Two period points `w₁, w₂ : R ⊗[ℤ] A` lie in the same Donaldson chamber (stratum) of type
`(c, d)` when every wall class of type `(c, d)` assigns them the same sign. -/
def AreInSameDonaldsonChamber (B : BilinForm ℤ A) (c : A) (d : ℤ)
    (w₁ w₂ : R ⊗[ℤ] A) : Prop :=
  ∀ ξ : A, IsDonaldsonWallClass B c d ξ →
    (0 < B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₁ ↔ 0 < B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₂) ∧
      (B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₁ < 0 ↔ B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₂ < 0)

/-- Characterization of `AreInSameDonaldsonChamber` by sign agreement across all wall classes of
type `(c, d)`. -/
theorem areInSameDonaldsonChamber_iff (B : BilinForm ℤ A) (c : A) (d : ℤ)
    (w₁ w₂ : R ⊗[ℤ] A) :
    AreInSameDonaldsonChamber B c d w₁ w₂ ↔
      ∀ ξ : A, IsDonaldsonWallClass B c d ξ →
        (0 < B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₁ ↔ 0 < B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₂) ∧
          (B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₁ < 0 ↔ B.baseChange R (1 ⊗ₜ[ℤ] ξ) w₂ < 0) :=
  Iff.rfl

/-- Reflexivity of the Donaldson chamber relation. -/
theorem areInSameDonaldsonChamber_refl (B : BilinForm ℤ A) (c : A) (d : ℤ)
    (w : R ⊗[ℤ] A) : AreInSameDonaldsonChamber B c d w w := fun _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩

/-- Symmetry of the Donaldson chamber relation. -/
theorem areInSameDonaldsonChamber_symm {B : BilinForm ℤ A} {c : A} {d : ℤ}
    {w₁ w₂ : R ⊗[ℤ] A} (h : AreInSameDonaldsonChamber B c d w₁ w₂) :
    AreInSameDonaldsonChamber B c d w₂ w₁ := fun ξ hξ ↦ ⟨(h ξ hξ).1.symm, (h ξ hξ).2.symm⟩

/-- Transitivity of the Donaldson chamber relation. -/
theorem areInSameDonaldsonChamber_trans {B : BilinForm ℤ A} {c : A} {d : ℤ}
    {w₁ w₂ w₃ : R ⊗[ℤ] A} (h₁₂ : AreInSameDonaldsonChamber B c d w₁ w₂)
    (h₂₃ : AreInSameDonaldsonChamber B c d w₂ w₃) :
    AreInSameDonaldsonChamber B c d w₁ w₃ :=
  fun ξ hξ ↦ ⟨(h₁₂ ξ hξ).1.trans (h₂₃ ξ hξ).1, (h₁₂ ξ hξ).2.trans (h₂₃ ξ hξ).2⟩

/-- Lying in the same Donaldson chamber of type `(c, d)` is an equivalence relation. -/
theorem equivalence_areInSameDonaldsonChamber (B : BilinForm ℤ A) (c : A) (d : ℤ) :
    Equivalence (AreInSameDonaldsonChamber (R := R) B c d) :=
  ⟨areInSameDonaldsonChamber_refl B c d, fun h ↦ areInSameDonaldsonChamber_symm h,
    fun h₁₂ h₂₃ ↦ areInSameDonaldsonChamber_trans h₁₂ h₂₃⟩

section StrictOrder

variable [IsStrictOrderedRing R]

/-- No wall class separates a period point from itself. -/
theorem not_separatesPeriodPoints_self (B : BilinForm ℤ A) (ξ : A) (w : R ⊗[ℤ] A) :
    ¬ SeparatesPeriodPoints B ξ w w := not_lt.mpr (mul_self_nonneg _)

/-- For two period points off all Donaldson walls of type `(c, d)`, lying in the same chamber is
equivalent to not being separated by any wall class of type `(c, d)`. -/
theorem areInSameDonaldsonChamber_iff_not_separatesPeriodPoints (B : BilinForm ℤ A)
    (c : A) (d : ℤ) {w₁ w₂ : R ⊗[ℤ] A} (h₁ : IsOffDonaldsonWalls B c d w₁)
    (h₂ : IsOffDonaldsonWalls B c d w₂) :
    AreInSameDonaldsonChamber B c d w₁ w₂ ↔
      ∀ ξ : A, IsDonaldsonWallClass B c d ξ → ¬ SeparatesPeriodPoints B ξ w₁ w₂ := by
  refine forall₂_congr fun ξ hξ ↦ ?_
  have ha₁ := h₁ ξ hξ; have ha₂ := h₂ ξ hξ
  rw [separatesPeriodPoints_iff]
  constructor
  · rintro ⟨hpos, hneg⟩ hlt
    rcases lt_or_gt_of_ne ha₁ with h1 | h1
    · exact not_lt.mpr (mul_pos_of_neg_of_neg h1 (hneg.mp h1)).le hlt
    · exact not_lt.mpr (mul_pos h1 (hpos.mp h1)).le hlt
  · intro hnot
    refine ⟨⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩, ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
    · exact (lt_or_gt_of_ne ha₂).resolve_left fun h2 ↦ hnot (mul_neg_of_pos_of_neg h1 h2)
    · exact (lt_or_gt_of_ne ha₁).resolve_left fun h1 ↦ hnot (mul_neg_of_neg_of_pos h1 h2)
    · exact (lt_or_gt_of_ne ha₂).resolve_right fun h2 ↦ hnot (mul_neg_of_neg_of_pos h1 h2)
    · exact (lt_or_gt_of_ne ha₁).resolve_right fun h1 ↦ hnot (mul_neg_of_pos_of_neg h1 h2)

end StrictOrder

end OrderedChambers

end Chambers

section WallWitnesses

/-- Positive witness for `IsDonaldsonWallClass`: on `ℤ` with the negative unit form `-mul`, `1` is
a Donaldson wall class of type `(1, 1)`. -/
theorem isDonaldsonWallClass_neg_mul_one :
    IsDonaldsonWallClass (-_root_.LinearMap.mul ℤ ℤ) (1 : ℤ) (1 : ℤ) (1 : ℤ) :=
  ⟨⟨0, by norm_num⟩, by simp, by simp⟩

/-- Negative witness for `IsDonaldsonWallClass`: on `ℤ` with `-mul`, `0` is not a Donaldson wall
class of type `(1, 1)`. -/
theorem not_isDonaldsonWallClass_neg_mul_zero :
    ¬ IsDonaldsonWallClass (-_root_.LinearMap.mul ℤ ℤ) (1 : ℤ) (1 : ℤ) (0 : ℤ) :=
  fun ⟨_, _, hneg⟩ ↦ by simp at hneg

/-- Positive witness for `IsOffDonaldsonWalls`: on `ℚ ⊗[ℤ] ℤ` with `-mul`, `1 ⊗ 1` lies off all
Donaldson walls of type `(1, 1)`. -/
theorem isOffDonaldsonWalls_neg_mul_one :
    IsOffDonaldsonWalls (R := ℚ) (-_root_.LinearMap.mul ℤ ℤ) (1 : ℤ) (1 : ℤ)
      (1 ⊗ₜ[ℤ] (1 : ℤ)) := by
  intro ξ ⟨_, _, hneg⟩
  rw [baseChange_tmul]
  simp only [_root_.LinearMap.neg_apply, _root_.LinearMap.mul_apply', mul_one, zsmul_eq_mul,
    Int.cast_neg, neg_ne_zero, Int.cast_ne_zero]
  intro hξ
  simp [hξ] at hneg

/-- Negative witness for `IsOffDonaldsonWalls`: on `ℚ ⊗[ℤ] ℤ` with `-mul`, `0` lies on the
Donaldson wall `ξ = 1` of type `(1, 1)`. -/
theorem not_isOffDonaldsonWalls_neg_mul_zero :
    ¬ IsOffDonaldsonWalls (R := ℚ) (-_root_.LinearMap.mul ℤ ℤ) (1 : ℤ) (1 : ℤ)
      (0 : ℚ ⊗[ℤ] ℤ) :=
  fun h ↦ h 1 isDonaldsonWallClass_neg_mul_one (map_zero _)

/-- Positive witness for `SeparatesPeriodPoints`: on `ℚ ⊗[ℤ] ℤ` with `-mul`, the wall class `1`
separates `1 ⊗ 1` and `(-1) ⊗ 1`. -/
theorem separatesPeriodPoints_neg_mul_one_neg_one :
    SeparatesPeriodPoints (R := ℚ) (-_root_.LinearMap.mul ℤ ℤ) (1 : ℤ)
      (1 ⊗ₜ[ℤ] (1 : ℤ)) ((-1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) := by
  rw [separatesPeriodPoints_iff, baseChange_tmul, baseChange_tmul]
  simp only [_root_.LinearMap.neg_apply, _root_.LinearMap.mul_apply', mul_one, one_mul]
  norm_num

/-- Negative non-reflexive witness for `SeparatesPeriodPoints`: on `ℚ ⊗[ℤ] ℤ` with `-mul`, the wall
class `1` does not separate `1 ⊗ 1` and `2 ⊗ 1`. -/
theorem not_separatesPeriodPoints_neg_mul_one_two :
    ¬ SeparatesPeriodPoints (R := ℚ) (-_root_.LinearMap.mul ℤ ℤ) (1 : ℤ)
      (1 ⊗ₜ[ℤ] (1 : ℤ)) ((2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) := by
  rw [separatesPeriodPoints_iff, baseChange_tmul, baseChange_tmul]
  simp only [_root_.LinearMap.neg_apply, _root_.LinearMap.mul_apply', mul_one, one_mul]
  norm_num

/-- Positive non-reflexive witness for `AreInSameDonaldsonChamber`: on `ℚ ⊗[ℤ] ℤ` with `-mul`,
`1 ⊗ 1` and `2 ⊗ 1` lie in the same Donaldson chamber of type `(1, 1)`. -/
theorem areInSameDonaldsonChamber_neg_mul_one_two :
    AreInSameDonaldsonChamber (R := ℚ) (-_root_.LinearMap.mul ℤ ℤ) (1 : ℤ) (1 : ℤ)
      (1 ⊗ₜ[ℤ] (1 : ℤ)) ((2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) := by
  intro ξ _
  rw [baseChange_tmul, baseChange_tmul]
  simp only [_root_.LinearMap.neg_apply, _root_.LinearMap.mul_apply', mul_one, one_mul,
    zsmul_eq_mul]
  constructor <;> constructor <;> intro h <;> linarith

/-- Negative witness for `AreInSameDonaldsonChamber`: on `ℚ ⊗[ℤ] ℤ` with `-mul`, `1 ⊗ 1` and
`(-1) ⊗ 1` lie in opposite Donaldson chambers of type `(1, 1)`. -/
theorem not_areInSameDonaldsonChamber_neg_mul_one_neg_one :
    ¬ AreInSameDonaldsonChamber (R := ℚ) (-_root_.LinearMap.mul ℤ ℤ) (1 : ℤ) (1 : ℤ)
      (1 ⊗ₜ[ℤ] (1 : ℤ)) ((-1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) := by
  intro h
  have h1 := (h 1 isDonaldsonWallClass_neg_mul_one).2
  rw [baseChange_tmul, baseChange_tmul] at h1
  simp only [_root_.LinearMap.neg_apply, _root_.LinearMap.mul_apply', mul_one, one_mul] at h1
  norm_num at h1

end WallWitnesses

end DonaldsonWalls

end LinearMap.BilinForm

/-! ## Integral Lattice Signature Bridge and Indefinite Families -/

namespace IntegralLattice

open TauCeti (IntegralLattice)
open TauCeti.IntegralLattice

section SignatureBridge

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Positive index of inertia of `L.integralForm` agrees with `L.sigPos`. -/
@[simp] theorem integralForm_sigPosInt (L : IntegralLattice V) :
    PaperLib.LinearMap.BilinForm.sigPosInt L.integralForm = L.sigPos :=
  (_root_.LinearMap.BilinForm.Equivalent.toQuadraticMap ⟨L.rationalizationIsometry⟩).sigPos_eq

/-- Negative index of inertia of `L.integralForm` agrees with `L.sigNeg`. -/
@[simp] theorem integralForm_sigNegInt (L : IntegralLattice V) :
    PaperLib.LinearMap.BilinForm.sigNegInt L.integralForm = L.sigNeg :=
  (_root_.LinearMap.BilinForm.Equivalent.toQuadraticMap ⟨L.rationalizationIsometry⟩).sigNeg_eq

/-- Integer signature of `L.integralForm` equals `(L.sigPos : ℤ) - L.sigNeg`. -/
@[simp] theorem integralForm_signatureInt (L : IntegralLattice V) :
    PaperLib.LinearMap.BilinForm.signatureInt L.integralForm = (L.sigPos : ℤ) - L.sigNeg := by
  rw [PaperLib.LinearMap.BilinForm.signatureInt_def, integralForm_sigPosInt,
    integralForm_sigNegInt]

/-- Rational rank of `L.integralForm` agrees with `Module.finrank ℤ L`. -/
@[simp] theorem integralForm_rankInt (L : IntegralLattice V) :
    PaperLib.LinearMap.BilinForm.rankInt L.integralForm = Module.finrank ℤ L := by
  rw [PaperLib.LinearMap.BilinForm.rankInt_def,
    LinearEquiv.finrank_eq (Submodule.rationalizationEquiv L.carrier), L.finrank_carrier]

/-- Indefiniteness of an integral lattice in terms of positive inertia indices. -/
theorem isIndefinite_iff_sigPos_pos_and_sigNeg_pos (L : IntegralLattice V) :
    L.IsIndefinite ↔ 0 < L.sigPos ∧ 0 < L.sigNeg := by
  rw [L.isIndefinite_iff_not_semidef, L.isPosSemidef_iff_sigNeg_eq_zero,
    L.isNegSemidef_iff_sigPos_eq_zero]; omega

private theorem isUnimodular_neg_iff (L : IntegralLattice V) :
    (-L).IsUnimodular ↔ L.IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one, isUnimodular_iff_discriminant_eq_one, discriminant_neg]

/-- An orthogonal sum of integral lattices is unimodular iff both summands are unimodular. -/
theorem isUnimodular_orthogonalSum_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).IsUnimodular ↔ L.IsUnimodular ∧ M.IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one, isUnimodular_iff_discriminant_eq_one,
    isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum, mul_eq_one]

/-- The positive index of inertia of the hyperbolic plane `H` is `1`. -/
@[simp] theorem sigPos_hyperbolicPlane : hyperbolicPlane.sigPos = 1 :=
  congrArg Prod.fst hyperbolicPlane_signature

/-- The negative index of inertia of the hyperbolic plane `H` is `1`. -/
@[simp] theorem sigNeg_hyperbolicPlane : hyperbolicPlane.sigNeg = 1 :=
  congrArg (fun s ↦ s.2.2) hyperbolicPlane_signature

/-- The rank of the hyperbolic plane `H` over `ℤ` is `2`. -/
@[simp] theorem finrank_hyperbolicPlane : Module.finrank ℤ hyperbolicPlane = 2 := by
  rw [hyperbolicPlane.finrank_carrier, Module.finrank_fin_fun]

/-- The rank of the `E₈` root lattice over `ℤ` is `8`. -/
@[simp] theorem finrank_typeE₈RootLattice : Module.finrank ℤ typeE₈RootLattice = 8 := by
  rw [typeE₈RootLattice.finrank_carrier, Module.finrank_fin_fun]

/-- The positive index of inertia of the `E₈` root lattice is `8`. -/
@[simp] theorem sigPos_typeE₈RootLattice : typeE₈RootLattice.sigPos = 8 := by
  simpa only [finrank_typeE₈RootLattice] using
    congrArg Prod.fst isPosDef_typeE₈RootLattice.signature_eq

/-- The negative index of inertia of the `E₈` root lattice is `0`. -/
@[simp] theorem sigNeg_typeE₈RootLattice : typeE₈RootLattice.sigNeg = 0 :=
  congrArg (fun s ↦ s.2.2) isPosDef_typeE₈RootLattice.signature_eq

end SignatureBridge

/-! ### Indefinite Even Unimodular Lattice Families `H^m`, `(-E₈)² ⊕ H^m`, and `E₈ ⊕ H^m` -/

section IndefiniteFamilies

/-- The `m`-fold orthogonal sum `H^m` of the hyperbolic plane `H` inside `Fin m → Fin 2 → ℚ`. -/
noncomputable def hyperbolicPow (m : ℕ) : IntegralLattice (Fin m → Fin 2 → ℚ) :=
  hyperbolicPlane.coordinatePower (Fin m)

/-- Definitional unfolding of `hyperbolicPow m`. -/
theorem hyperbolicPow_def (m : ℕ) :
    hyperbolicPow m = hyperbolicPlane.coordinatePower (Fin m) := (rfl)

private noncomputable def hyperbolicPowSuccIsometry (m : ℕ) :
    Isometry (hyperbolicPow (m + 1)) ((hyperbolicPow m).orthogonalSum hyperbolicPlane) where
  toIsometryEquiv :=
    { toFun := fun f ↦ (Fin.init f, f (Fin.last m))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun f ↦ Fin.snoc_init_self f
      right_inv := fun ⟨g, v⟩ ↦ Prod.ext (by simp) (by simp)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_app' := fun x y ↦ by
        simp only [hyperbolicPow_def, coordinatePower, pi_form, piForm_apply, orthogonalSum_form,
          _root_.LinearMap.BilinForm.prod_apply, Fin.sum_univ_castSucc]; rfl }
  map_carrier := by
    ext ⟨g, v⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, hyperbolicPow_def, coordinatePower,
      orthogonalSum_carrier, mem_pi_carrier_iff]
    constructor
    · rintro ⟨f, hf, hfv⟩
      have hg : Fin.init f = g := congrArg Prod.fst hfv
      have hv : f (Fin.last m) = v := congrArg Prod.snd hfv
      subst hg; subst hv; exact ⟨fun i ↦ hf i.castSucc, hf (Fin.last m)⟩
    · rintro ⟨hg, hv⟩
      let f : Fin (m + 1) → Fin 2 → ℚ := Fin.snoc g v
      refine ⟨f, fun i ↦ ?_, Prod.ext (by change Fin.init f = g; simp [f])
        (by change f (Fin.last m) = v; simp [f])⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [f, Fin.snoc_last] using hv
      · simpa only [f, Fin.snoc_castSucc] using hg j

/-- Every hyperbolic power `H^m` is even. -/
theorem isEven_hyperbolicPow (m : ℕ) : (hyperbolicPow m).IsEven :=
  isEven_hyperbolicPlane.coordinatePower (Fin m)

/-- Every hyperbolic power `H^m` is unimodular. -/
theorem isUnimodular_hyperbolicPow (m : ℕ) : (hyperbolicPow m).IsUnimodular := by
  induction m with
  | zero =>
    rw [isUnimodular_iff_dualCarrier_le]
    intro x _; rw [Subsingleton.elim x 0]; exact (hyperbolicPow 0).carrier.zero_mem
  | succ m ih =>
    rw [(hyperbolicPowSuccIsometry m).isUnimodular_iff, isUnimodular_orthogonalSum_iff]
    exact ⟨ih, isUnimodular_hyperbolicPlane⟩

/-- The positive index of inertia of `H^m` is `m`. -/
@[simp] theorem sigPos_hyperbolicPow (m : ℕ) : (hyperbolicPow m).sigPos = m := by
  induction m with
  | zero =>
    have := (hyperbolicPow 0).signature_sum_eq_finrank
    have : Module.finrank ℚ (Fin 0 → Fin 2 → ℚ) = 0 := Module.finrank_zero_of_subsingleton; omega
  | succ m ih =>
    rw [(hyperbolicPowSuccIsometry m).sigPos_eq, sigPos_orthogonalSum, ih, sigPos_hyperbolicPlane]

/-- The negative index of inertia of `H^m` is `m`. -/
@[simp] theorem sigNeg_hyperbolicPow (m : ℕ) : (hyperbolicPow m).sigNeg = m := by
  induction m with
  | zero =>
    have := (hyperbolicPow 0).signature_sum_eq_finrank
    have : Module.finrank ℚ (Fin 0 → Fin 2 → ℚ) = 0 := Module.finrank_zero_of_subsingleton; omega
  | succ m ih =>
    rw [(hyperbolicPowSuccIsometry m).sigNeg_eq, sigNeg_orthogonalSum, ih, sigNeg_hyperbolicPlane]

/-- The rank of `H^m` over `ℤ` is `2 * m`. -/
@[simp] theorem finrank_hyperbolicPow (m : ℕ) : Module.finrank ℤ (hyperbolicPow m) = 2 * m := by
  rw [hyperbolicPow_def, coordinatePower, TauCeti.IntegralLattice.finrank_pi]
  simp only [finrank_hyperbolicPlane, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]

/-- The indefinite even unimodular lattice `(-E₈) ⊕ (-E₈) ⊕ H^m` of signature `-16` and rank
`16 + 2m` (K3 lattice at `m = 3`; Furuta `10/8`-violating family at `m ∈ {1, 2}`). -/
noncomputable def negE8TwicePlusHyp (m : ℕ) :
    IntegralLattice (((Fin 8 → ℚ) × (Fin 8 → ℚ)) × (Fin m → Fin 2 → ℚ)) :=
  ((-typeE₈RootLattice).orthogonalSum (-typeE₈RootLattice)).orthogonalSum (hyperbolicPow m)

/-- Definitional unfolding of `negE8TwicePlusHyp m`. -/
theorem negE8TwicePlusHyp_def (m : ℕ) :
    negE8TwicePlusHyp m =
      ((-typeE₈RootLattice).orthogonalSum (-typeE₈RootLattice)).orthogonalSum (hyperbolicPow m) :=
  (rfl)

/-- Every lattice `(-E₈)² ⊕ H^m` is even. -/
theorem isEven_negE8TwicePlusHyp (m : ℕ) : (negE8TwicePlusHyp m).IsEven := by
  rw [negE8TwicePlusHyp_def, isEven_orthogonalSum_iff, isEven_orthogonalSum_iff, isEven_neg_iff]
  exact ⟨⟨isEven_typeE₈RootLattice, isEven_typeE₈RootLattice⟩, isEven_hyperbolicPow m⟩

/-- Every lattice `(-E₈)² ⊕ H^m` is unimodular. -/
theorem isUnimodular_negE8TwicePlusHyp (m : ℕ) : (negE8TwicePlusHyp m).IsUnimodular := by
  rw [negE8TwicePlusHyp_def, isUnimodular_orthogonalSum_iff, isUnimodular_orthogonalSum_iff,
    isUnimodular_neg_iff]
  exact ⟨⟨isUnimodular_typeE₈RootLattice, isUnimodular_typeE₈RootLattice⟩,
    isUnimodular_hyperbolicPow m⟩

/-- The positive index of inertia of `(-E₈)² ⊕ H^m` is `m`. -/
@[simp] theorem sigPos_negE8TwicePlusHyp (m : ℕ) : (negE8TwicePlusHyp m).sigPos = m := by
  rw [negE8TwicePlusHyp_def, sigPos_orthogonalSum, sigPos_orthogonalSum,
    TauCeti.IntegralLattice.sigPos_neg, sigNeg_typeE₈RootLattice, sigPos_hyperbolicPow]; omega

/-- The negative index of inertia of `(-E₈)² ⊕ H^m` is `16 + m`. -/
@[simp] theorem sigNeg_negE8TwicePlusHyp (m : ℕ) : (negE8TwicePlusHyp m).sigNeg = 16 + m := by
  rw [negE8TwicePlusHyp_def, sigNeg_orthogonalSum, sigNeg_orthogonalSum,
    TauCeti.IntegralLattice.sigNeg_neg, sigPos_typeE₈RootLattice, sigNeg_hyperbolicPow]

/-- The rank of `(-E₈)² ⊕ H^m` over `ℤ` is `16 + 2 * m`. -/
@[simp] theorem finrank_negE8TwicePlusHyp (m : ℕ) :
    Module.finrank ℤ (negE8TwicePlusHyp m) = 16 + 2 * m := by
  rw [negE8TwicePlusHyp_def, finrank_orthogonalSum, finrank_orthogonalSum, finrank_neg,
    finrank_typeE₈RootLattice, finrank_hyperbolicPow]

/-- The signature of `(-E₈)² ⊕ H^m` equals `-16`. -/
theorem signature_negE8TwicePlusHyp (m : ℕ) :
    ((negE8TwicePlusHyp m).sigPos : ℤ) - (negE8TwicePlusHyp m).sigNeg = -16 := by
  rw [sigPos_negE8TwicePlusHyp, sigNeg_negE8TwicePlusHyp]; push_cast; ring

/-- The signature `-16` of `(-E₈)² ⊕ H^m` is divisible by `16` (passing Rokhlin's congruence). -/
theorem sixteen_dvd_signature_negE8TwicePlusHyp (m : ℕ) :
    (16 : ℤ) ∣ ((negE8TwicePlusHyp m).sigPos : ℤ) - (negE8TwicePlusHyp m).sigNeg := by
  rw [signature_negE8TwicePlusHyp]; exact ⟨-1, by norm_num⟩

/-- For every `m ≥ 1`, the lattice `(-E₈)² ⊕ H^m` is indefinite. -/
theorem isIndefinite_negE8TwicePlusHyp {m : ℕ} (hm : 1 ≤ m) :
    (negE8TwicePlusHyp m).IsIndefinite := by
  rw [isIndefinite_iff_sigPos_pos_and_sigNeg_pos, sigPos_negE8TwicePlusHyp,
    sigNeg_negE8TwicePlusHyp]; omega

/-- For `m ∈ {1, 2}`, `(-E₈)² ⊕ H^m` strictly violates Furuta's `10/8` inequality. -/
theorem negE8TwicePlusHyp_violates_furuta {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
    8 * (Module.finrank ℤ (negE8TwicePlusHyp m) : ℤ) <
      10 * |((negE8TwicePlusHyp m).sigPos : ℤ) - (negE8TwicePlusHyp m).sigNeg| + 16 := by
  rw [finrank_negE8TwicePlusHyp, signature_negE8TwicePlusHyp]; norm_num; omega

/-- The indefinite even unimodular lattice `E₈ ⊕ H^m` of signature `8` and rank `8 + 2m`. -/
noncomputable def e8PlusHyp (m : ℕ) : IntegralLattice ((Fin 8 → ℚ) × (Fin m → Fin 2 → ℚ)) :=
  typeE₈RootLattice.orthogonalSum (hyperbolicPow m)

/-- Definitional unfolding of `e8PlusHyp m`. -/
theorem e8PlusHyp_def (m : ℕ) :
    e8PlusHyp m = typeE₈RootLattice.orthogonalSum (hyperbolicPow m) := (rfl)

/-- Every lattice `E₈ ⊕ H^m` is even. -/
theorem isEven_e8PlusHyp (m : ℕ) : (e8PlusHyp m).IsEven := by
  rw [e8PlusHyp_def, isEven_orthogonalSum_iff]
  exact ⟨isEven_typeE₈RootLattice, isEven_hyperbolicPow m⟩

/-- Every lattice `E₈ ⊕ H^m` is unimodular. -/
theorem isUnimodular_e8PlusHyp (m : ℕ) : (e8PlusHyp m).IsUnimodular := by
  rw [e8PlusHyp_def, isUnimodular_orthogonalSum_iff]
  exact ⟨isUnimodular_typeE₈RootLattice, isUnimodular_hyperbolicPow m⟩

/-- The positive index of inertia of `E₈ ⊕ H^m` is `8 + m`. -/
@[simp] theorem sigPos_e8PlusHyp (m : ℕ) : (e8PlusHyp m).sigPos = 8 + m := by
  rw [e8PlusHyp_def, sigPos_orthogonalSum, sigPos_typeE₈RootLattice, sigPos_hyperbolicPow]

/-- The negative index of inertia of `E₈ ⊕ H^m` is `m`. -/
@[simp] theorem sigNeg_e8PlusHyp (m : ℕ) : (e8PlusHyp m).sigNeg = m := by
  rw [e8PlusHyp_def, sigNeg_orthogonalSum, sigNeg_typeE₈RootLattice, sigNeg_hyperbolicPow, zero_add]

/-- The rank of `E₈ ⊕ H^m` over `ℤ` is `8 + 2 * m`. -/
@[simp] theorem finrank_e8PlusHyp (m : ℕ) : Module.finrank ℤ (e8PlusHyp m) = 8 + 2 * m := by
  rw [e8PlusHyp_def, finrank_orthogonalSum, finrank_typeE₈RootLattice, finrank_hyperbolicPow]

/-- The signature of `E₈ ⊕ H^m` equals `8`. -/
theorem signature_e8PlusHyp (m : ℕ) :
    ((e8PlusHyp m).sigPos : ℤ) - (e8PlusHyp m).sigNeg = 8 := by
  rw [sigPos_e8PlusHyp, sigNeg_e8PlusHyp]; push_cast; ring

/-- The signature `8` of `E₈ ⊕ H^m` is not divisible by `16`. -/
theorem not_sixteen_dvd_signature_e8PlusHyp (m : ℕ) :
    ¬ ((16 : ℤ) ∣ ((e8PlusHyp m).sigPos : ℤ) - (e8PlusHyp m).sigNeg) := by
  rw [signature_e8PlusHyp]; omega

end IndefiniteFamilies

end IntegralLattice

/-! ## Canonical Betti and Signature Invariants of Oriented 4-Manifolds -/

namespace HomologicalOrientation

section FourManifoldInvariants

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- Positive second Betti number `b₂⁺(M, o)` of a closed oriented topological `4`-manifold. -/
noncomputable def b2Pos (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) : ℕ :=
  PaperLib.LinearMap.BilinForm.sigPosInt (intersectionForm o)

/-- Definitional unfolding of `b2Pos o`. -/
theorem b2Pos_def (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    b2Pos o = PaperLib.LinearMap.BilinForm.sigPosInt (intersectionForm o) := (rfl)

/-- Negative second Betti number `b₂⁻(M, o)` of a closed oriented topological `4`-manifold. -/
noncomputable def b2Neg (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) : ℕ :=
  PaperLib.LinearMap.BilinForm.sigNegInt (intersectionForm o)

/-- Definitional unfolding of `b2Neg o`. -/
theorem b2Neg_def (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    b2Neg o = PaperLib.LinearMap.BilinForm.sigNegInt (intersectionForm o) := (rfl)

/-- Second Betti number `b₂(M) = dim_ℚ (ℚ ⊗[ℤ] H²(M; ℤ))` of a closed oriented `4`-manifold. -/
noncomputable def b2 (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) : ℕ :=
  PaperLib.LinearMap.BilinForm.rankInt (intersectionForm o)

/-- Definitional unfolding of `b2 o`. -/
theorem b2_def (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    b2 o = PaperLib.LinearMap.BilinForm.rankInt (intersectionForm o) := (rfl)

/-- Signature `σ(M, o) = b₂⁺(M, o) - b₂⁻(M, o)` of a closed oriented topological `4`-manifold. -/
noncomputable def signature
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) : ℤ :=
  PaperLib.LinearMap.BilinForm.signatureInt (intersectionForm o)

/-- Definitional unfolding of `signature o`. -/
theorem signature_def (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    signature o = PaperLib.LinearMap.BilinForm.signatureInt (intersectionForm o) := (rfl)

/-- Expresses `signature o` as the difference `(b2Pos o : ℤ) - b2Neg o`. -/
theorem signature_eq_b2Pos_sub_b2Neg
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    signature o = (b2Pos o : ℤ) - b2Neg o := (rfl)

/-- Reversing the homological orientation swaps `b2Pos` with `b2Neg`. -/
@[simp] theorem b2Pos_neg (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    b2Pos (-o) = b2Neg o := by
  rw [b2Pos_def, b2Neg_def, intersectionForm_neg,
    PaperLib.LinearMap.BilinForm.sigPosInt_neg]

/-- Reversing the homological orientation swaps `b2Neg` with `b2Pos`. -/
@[simp] theorem b2Neg_neg (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    b2Neg (-o) = b2Pos o := by
  rw [b2Neg_def, b2Pos_def, intersectionForm_neg,
    PaperLib.LinearMap.BilinForm.sigNegInt_neg]

/-- Reversing the homological orientation preserves `b2`. -/
@[simp] theorem b2_neg (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    b2 (-o) = b2 o := by
  rw [b2_def, b2_def, intersectionForm_neg,
    PaperLib.LinearMap.BilinForm.rankInt_neg]

/-- Reversing the homological orientation negates `signature`. -/
@[simp] theorem signature_neg
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    signature (-o) = -signature o := by
  rw [signature_def, signature_def, intersectionForm_neg,
    PaperLib.LinearMap.BilinForm.signatureInt_neg]

end FourManifoldInvariants

section AtlasIndependence

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- Atlas-independence of the second Betti number `b₂(M)`. -/
theorem b2_eq_of_chartedSpace (c₁ c₂ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
    (o₁ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₁ 4)
    (o₂ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₂ 4) :
    @b2 M _ _ _ c₂ o₂ = @b2 M _ _ _ c₁ o₁ := (rfl)

variable [ConnectedSpace M]

/-- Atlas-independence of the `4`-manifold signature up to orientation sign. -/
theorem signature_eq_or_eq_neg_of_chartedSpace (c₁ c₂ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
    (o₁ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₁ 4)
    (o₂ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₂ 4) :
    @signature M _ _ _ c₂ o₂ = @signature M _ _ _ c₁ o₁ ∨
      @signature M _ _ _ c₂ o₂ = -@signature M _ _ _ c₁ o₁ := by
  rcases intersectionForm_eq_or_eq_neg_of_chartedSpace c₁ c₂ o₁ o₂ with h | h
  · left
    rw [@signature_def M _ _ _ c₂ o₂, @signature_def M _ _ _ c₁ o₁, h]
  · right
    rw [@signature_def M _ _ _ c₂ o₂, @signature_def M _ _ _ c₁ o₁, h,
      PaperLib.LinearMap.BilinForm.signatureInt_neg]

/-- Atlas-independence of the absolute value `|σ(M)|` of the signature. -/
theorem abs_signature_eq_of_chartedSpace (c₁ c₂ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
    (o₁ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₁ 4)
    (o₂ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₂ 4) :
    |@signature M _ _ _ c₂ o₂| = |@signature M _ _ _ c₁ o₁| := by
  rcases signature_eq_or_eq_neg_of_chartedSpace c₁ c₂ o₁ o₂ with h | h <;> simp [h]

/-- Atlas-independence of the unordered pair `{b₂⁺, b₂⁻}`. -/
theorem b2Pos_b2Neg_of_chartedSpace (c₁ c₂ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
    (o₁ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₁ 4)
    (o₂ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₂ 4) :
    (@b2Pos M _ _ _ c₂ o₂ = @b2Pos M _ _ _ c₁ o₁ ∧ @b2Neg M _ _ _ c₂ o₂ = @b2Neg M _ _ _ c₁ o₁) ∨
      (@b2Pos M _ _ _ c₂ o₂ = @b2Neg M _ _ _ c₁ o₁ ∧
        @b2Neg M _ _ _ c₂ o₂ = @b2Pos M _ _ _ c₁ o₁) := by
  rcases intersectionForm_eq_or_eq_neg_of_chartedSpace c₁ c₂ o₁ o₂ with h | h
  · left
    exact ⟨by rw [@b2Pos_def M _ _ _ c₂ o₂, @b2Pos_def M _ _ _ c₁ o₁, h],
      by rw [@b2Neg_def M _ _ _ c₂ o₂, @b2Neg_def M _ _ _ c₁ o₁, h]⟩
  · right
    exact ⟨by rw [@b2Pos_def M _ _ _ c₂ o₂, @b2Neg_def M _ _ _ c₁ o₁, h,
        PaperLib.LinearMap.BilinForm.sigPosInt_neg],
      by rw [@b2Neg_def M _ _ _ c₂ o₂, @b2Pos_def M _ _ _ c₁ o₁, h,
        PaperLib.LinearMap.BilinForm.sigNegInt_neg]⟩

/-- Atlas-independence of evenness of the `4`-manifold intersection form. -/
theorem isEvenInt_iff_of_chartedSpace (c₁ c₂ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
    (o₁ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₁ 4)
    (o₂ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₂ 4) :
    PaperLib.LinearMap.BilinForm.IsEvenInt (@intersectionForm M _ _ _ c₂ o₂) ↔
      PaperLib.LinearMap.BilinForm.IsEvenInt (@intersectionForm M _ _ _ c₁ o₁) := by
  rcases intersectionForm_eq_or_eq_neg_of_chartedSpace c₁ c₂ o₁ o₂ with h | h
  · rw [h]
  · rw [h, PaperLib.LinearMap.BilinForm.isEvenInt_neg_iff]

end AtlasIndependence

end HomologicalOrientation

/-! ## Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples -/

namespace Topology.Manifold

open TauCeti

section StandardAxiomsWitnesses

/-- Base-case (under standard Lean axioms) witness for Rokhlin's theorem: `S⁴` has
`b₂⁺ = b₂⁻ = b₂ = 0`, `σ = 0`, and `16 ∣ σ`. -/
theorem sphere_four_signature_zero
    (o : HomologicalOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (EuclideanSpace ℝ (Fin 4)) 4) :
    PaperLib.HomologicalOrientation.b2Pos o = 0 ∧
      PaperLib.HomologicalOrientation.b2Neg o = 0 ∧
      PaperLib.HomologicalOrientation.b2 o = 0 ∧
      PaperLib.HomologicalOrientation.signature o = 0 ∧
      (16 : ℤ) ∣ PaperLib.HomologicalOrientation.signature o := by
  have := PaperLib.LowDimTopology.FourManifold.subsingleton_integralCohomology_two_sphere_four
  have hsig : PaperLib.HomologicalOrientation.signature o = 0 :=
    PaperLib.LinearMap.BilinForm.signatureInt_of_subsingleton
      (PaperLib.HomologicalOrientation.intersectionForm o)
  exact ⟨PaperLib.LinearMap.BilinForm.sigPosInt_of_subsingleton
      (PaperLib.HomologicalOrientation.intersectionForm o),
    PaperLib.LinearMap.BilinForm.sigNegInt_of_subsingleton
      (PaperLib.HomologicalOrientation.intersectionForm o),
    PaperLib.LinearMap.BilinForm.rankInt_of_subsingleton
      (PaperLib.HomologicalOrientation.intersectionForm o),
    hsig, hsig ▸ dvd_zero 16⟩

/-- Base-case (under standard Lean axioms) witness for Rokhlin's and Furuta's theorems: the
hyperbolic plane `H` has `b₂⁺ = 1`, `b₂⁻ = 1`, `b₂ = 2`, `σ = 0`, `16 ∣ σ`, and equality
`10 * |σ| + 16 = 8 * b₂`. -/
theorem hyperbolicPlane_furuta_equality :
    PaperLib.LinearMap.BilinForm.sigPosInt
        TauCeti.IntegralLattice.hyperbolicPlane.integralForm = 1 ∧
      PaperLib.LinearMap.BilinForm.sigNegInt
        TauCeti.IntegralLattice.hyperbolicPlane.integralForm = 1 ∧
      PaperLib.LinearMap.BilinForm.rankInt
        TauCeti.IntegralLattice.hyperbolicPlane.integralForm = 2 ∧
      PaperLib.LinearMap.BilinForm.signatureInt
        TauCeti.IntegralLattice.hyperbolicPlane.integralForm = 0 ∧
      (16 : ℤ) ∣ PaperLib.LinearMap.BilinForm.signatureInt
        TauCeti.IntegralLattice.hyperbolicPlane.integralForm ∧
      10 * |PaperLib.LinearMap.BilinForm.signatureInt
        TauCeti.IntegralLattice.hyperbolicPlane.integralForm| + 16 =
        8 * (PaperLib.LinearMap.BilinForm.rankInt
          TauCeti.IntegralLattice.hyperbolicPlane.integralForm : ℤ) := by
  simp only [PaperLib.IntegralLattice.integralForm_sigPosInt,
    PaperLib.IntegralLattice.integralForm_sigNegInt,
    PaperLib.IntegralLattice.integralForm_rankInt,
    PaperLib.IntegralLattice.integralForm_signatureInt,
    PaperLib.IntegralLattice.sigPos_hyperbolicPlane,
    PaperLib.IntegralLattice.sigNeg_hyperbolicPlane,
    PaperLib.IntegralLattice.finrank_hyperbolicPlane]; norm_num

/-- Base-case (under standard Lean axioms) witness for Rokhlin's and Furuta's theorems: the K3
lattice `(-E₈)² ⊕ H³` has `b₂⁺ = 3`, `b₂⁻ = 19`, `b₂ = 22`, `σ = -16`, `16 ∣ σ`, and equality
`176 = 176`. -/
theorem k3Lattice_furuta_equality :
    PaperLib.LinearMap.BilinForm.sigPosInt
        (PaperLib.IntegralLattice.negE8TwicePlusHyp 3).integralForm = 3 ∧
      PaperLib.LinearMap.BilinForm.sigNegInt
        (PaperLib.IntegralLattice.negE8TwicePlusHyp 3).integralForm = 19 ∧
      PaperLib.LinearMap.BilinForm.rankInt
        (PaperLib.IntegralLattice.negE8TwicePlusHyp 3).integralForm = 22 ∧
      PaperLib.LinearMap.BilinForm.signatureInt
        (PaperLib.IntegralLattice.negE8TwicePlusHyp 3).integralForm = -16 ∧
      (16 : ℤ) ∣ PaperLib.LinearMap.BilinForm.signatureInt
        (PaperLib.IntegralLattice.negE8TwicePlusHyp 3).integralForm ∧
      10 * |PaperLib.LinearMap.BilinForm.signatureInt
        (PaperLib.IntegralLattice.negE8TwicePlusHyp 3).integralForm| + 16 =
        8 * (PaperLib.LinearMap.BilinForm.rankInt
          (PaperLib.IntegralLattice.negE8TwicePlusHyp 3).integralForm : ℤ) := by
  simp only [PaperLib.IntegralLattice.integralForm_sigPosInt,
    PaperLib.IntegralLattice.integralForm_sigNegInt,
    PaperLib.IntegralLattice.integralForm_rankInt,
    PaperLib.IntegralLattice.integralForm_signatureInt,
    PaperLib.IntegralLattice.sigPos_negE8TwicePlusHyp,
    PaperLib.IntegralLattice.sigNeg_negE8TwicePlusHyp,
    PaperLib.IntegralLattice.finrank_negE8TwicePlusHyp]; norm_num

/-- Smoothness-sharpness witness for Rokhlin's theorem: even unimodular `E₈` has signature `8`,
not divisible by `16`. -/
theorem not_sixteen_dvd_signature_typeE8 :
    TauCeti.IntegralLattice.typeE₈RootLattice.IsEven ∧
      TauCeti.IntegralLattice.typeE₈RootLattice.IsUnimodular ∧
      PaperLib.LinearMap.BilinForm.signatureInt
        TauCeti.IntegralLattice.typeE₈RootLattice.integralForm = 8 ∧
      ¬ ((16 : ℤ) ∣ PaperLib.LinearMap.BilinForm.signatureInt
        TauCeti.IntegralLattice.typeE₈RootLattice.integralForm) := by
  refine ⟨TauCeti.IntegralLattice.isEven_typeE₈RootLattice,
    TauCeti.IntegralLattice.isUnimodular_typeE₈RootLattice, ?_, ?_⟩ <;>
  · simp only [PaperLib.IntegralLattice.integralForm_signatureInt,
      PaperLib.IntegralLattice.sigPos_typeE₈RootLattice,
      PaperLib.IntegralLattice.sigNeg_typeE₈RootLattice]
    norm_num

/-- Evenness-sharpness witness for Rokhlin's theorem: odd unimodular `I₁` (realized by smooth
`ℂℙ²`) has signature `1`, not divisible by `16`. -/
theorem not_sixteen_dvd_signature_unitLattice_one :
    (TauCeti.IntegralLattice.unitLattice (Fin 1)).IsUnimodular ∧
      ¬ (TauCeti.IntegralLattice.unitLattice (Fin 1)).IsEven ∧
      PaperLib.LinearMap.BilinForm.signatureInt
        (TauCeti.IntegralLattice.unitLattice (Fin 1)).integralForm = 1 ∧
      ¬ ((16 : ℤ) ∣ PaperLib.LinearMap.BilinForm.signatureInt
        (TauCeti.IntegralLattice.unitLattice (Fin 1)).integralForm) := by
  have hpos : (TauCeti.IntegralLattice.unitLattice (Fin 1)).sigPos = 1 := by
    simpa only [Fintype.card_fin] using
      congrArg Prod.fst (TauCeti.IntegralLattice.unitLattice_signature (Fin 1))
  have hneg : (TauCeti.IntegralLattice.unitLattice (Fin 1)).sigNeg = 0 :=
    congrArg (fun s ↦ s.2.2) (TauCeti.IntegralLattice.unitLattice_signature (Fin 1))
  refine ⟨TauCeti.IntegralLattice.isUnimodular_unitLattice (Fin 1),
    TauCeti.IntegralLattice.not_isEven_unitLattice (Fin 1), ?_, ?_⟩ <;>
  · rw [PaperLib.IntegralLattice.integralForm_signatureInt, hpos, hneg]; norm_num

/-- Indefiniteness-sharpness witness for Furuta's `10/8` theorem: smooth even definite `S⁴`
violates `10 * |σ| + 16 ≤ 8 * b₂` (`0 < 16`). -/
theorem sphere_four_violates_furuta_without_indefinite
    (o : HomologicalOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (EuclideanSpace ℝ (Fin 4)) 4) :
    PaperLib.LinearMap.BilinForm.IsEvenInt (PaperLib.HomologicalOrientation.intersectionForm o) ∧
      8 * (PaperLib.HomologicalOrientation.b2 o : ℤ) <
        10 * |PaperLib.HomologicalOrientation.signature o| + 16 := by
  obtain ⟨_, _, hb2, hsig, _⟩ := sphere_four_signature_zero o
  exact ⟨PaperLib.LowDimTopology.FourManifold.isEvenInt_intersectionForm_sphere_four o,
    by rw [hb2, hsig]; norm_num⟩

/-- Smoothness-sharpness witness for Furuta's `10/8` theorem: `(-E₈)² ⊕ H` is even unimodular
indefinite with `16 ∣ -16` yet strictly violates `10 * |σ| + 16 ≤ 8 * b₂` (`144 < 176`). -/
theorem negE8TwicePlusHyp_one_violates_furuta :
    (PaperLib.IntegralLattice.negE8TwicePlusHyp 1).IsEven ∧
      (PaperLib.IntegralLattice.negE8TwicePlusHyp 1).IsUnimodular ∧
      (PaperLib.IntegralLattice.negE8TwicePlusHyp 1).IsIndefinite ∧
      (16 : ℤ) ∣ PaperLib.LinearMap.BilinForm.signatureInt
        (PaperLib.IntegralLattice.negE8TwicePlusHyp 1).integralForm ∧
      8 * (PaperLib.LinearMap.BilinForm.rankInt
          (PaperLib.IntegralLattice.negE8TwicePlusHyp 1).integralForm : ℤ) <
        10 * |PaperLib.LinearMap.BilinForm.signatureInt
          (PaperLib.IntegralLattice.negE8TwicePlusHyp 1).integralForm| + 16 := by
  refine ⟨PaperLib.IntegralLattice.isEven_negE8TwicePlusHyp 1,
    PaperLib.IntegralLattice.isUnimodular_negE8TwicePlusHyp 1,
    PaperLib.IntegralLattice.isIndefinite_negE8TwicePlusHyp le_rfl, ?_, ?_⟩
  · rw [PaperLib.IntegralLattice.integralForm_signatureInt]
    exact PaperLib.IntegralLattice.sixteen_dvd_signature_negE8TwicePlusHyp 1
  · rw [PaperLib.IntegralLattice.integralForm_rankInt,
      PaperLib.IntegralLattice.integralForm_signatureInt]
    exact PaperLib.IntegralLattice.negE8TwicePlusHyp_violates_furuta le_rfl (by decide)

/- Joint-hypothesis non-vacuity witness under standard Lean axioms on `S⁴`: `S⁴` is a closed
simply connected smooth `4`-manifold admitting a homological orientation `o` with even definite
intersection form and `b₂⁺(o) = b₂⁻(o) = b₂(o) = σ(o) = 0`. -/
example :
    Nonempty (TopologicalSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) ∧
    T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
    CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) ∧
    IsManifold (𝓡 4) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
    Nonempty (HomologicalOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (EuclideanSpace ℝ (Fin 4)) 4) ∧
    ∃ (o : HomologicalOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        (EuclideanSpace ℝ (Fin 4)) 4),
      PaperLib.LinearMap.BilinForm.IsEvenInt
        (PaperLib.HomologicalOrientation.intersectionForm o) ∧
      PaperLib.LinearMap.BilinForm.IsDefiniteOnInt
        (PaperLib.HomologicalOrientation.intersectionForm o) ∧
      PaperLib.HomologicalOrientation.b2Pos o = 0 ∧
      PaperLib.HomologicalOrientation.b2Neg o = 0 ∧
      PaperLib.HomologicalOrientation.b2 o = 0 ∧
      PaperLib.HomologicalOrientation.signature o = 0 := by
  have hsc : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 4) (by norm_num)
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (E := EuclideanSpace ℝ (Fin 4))
    (finrank_euclideanSpace_fin (n := 4))
  have := PaperLib.LowDimTopology.FourManifold.subsingleton_integralCohomology_two_sphere_four
  have hdef : PaperLib.LinearMap.BilinForm.IsDefiniteOnInt
      (PaperLib.HomologicalOrientation.intersectionForm o) :=
    (PaperLib.LinearMap.BilinForm.isDefiniteOnInt_iff _).mpr <| Or.inl <|
      (PaperLib.LinearMap.BilinForm.isPosDefOnInt_iff _).mpr fun x hx ↦
        absurd (Subsingleton.elim x 0) hx
  obtain ⟨hb2p, hb2n, hb2, hsig, _⟩ := sphere_four_signature_zero o
  exact ⟨⟨inferInstance⟩, inferInstance, inferInstance, hsc, ⟨inferInstance⟩, inferInstance,
    ⟨o⟩, ⟨o, PaperLib.LowDimTopology.FourManifold.isEvenInt_intersectionForm_sphere_four o,
      hdef, hb2p, hb2n, hb2, hsig⟩⟩

end StandardAxiomsWitnesses

/-! ## Canonical Megatheorems: Furuta (2001) -/

section CanonicalMegatheorems

/-- **Furuta's `10/8` Theorem.**
For every closed simply connected oriented smooth `4`-manifold `(M, o)` whose intersection form
`PaperLib.HomologicalOrientation.intersectionForm o` is even
(`PaperLib.LinearMap.BilinForm.IsEvenInt (PaperLib.HomologicalOrientation.intersectionForm o)`)
and indefinite (`0 < PaperLib.HomologicalOrientation.b2Pos o` and
`0 < PaperLib.HomologicalOrientation.b2Neg o`), the second Betti number and signature satisfy
`10 * |PaperLib.HomologicalOrientation.signature o| + 16 ≤`
`8 * (PaperLib.HomologicalOrientation.b2 o : ℤ)` (equivalently,
`b₂(M, o) ≥ (10 / 8) * |σ(M, o)| + 2`).

`M : Type` is fixed at universe `0` because upstream `TauCeti.TopCat.integralCohomology` and
`TauCeti.HomologicalOrientation.evalFundamentalClass` live at universe `0`, and
`TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4` places `M` in the universe of
`EuclideanSpace ℝ (Fin 4)`. Closedness (`[T2Space] [CompactSpace]` together with
`[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]`) automatically implies second-countability,
metrizability, and empty boundary.

Reference:
- M. Furuta, *Monopole equation and the 11/8-conjecture*, Math. Res. Lett. **8** (2001), no. 3,
  279–291, Theorem 1 / Corollary 1, DOI: `10.4310/mrl.2001.v8.n3.a5`. -/
megatheorem furuta_ten_eighths_bound
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M]
    (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o))
    (hpos : 0 < PaperLib.HomologicalOrientation.b2Pos o)
    (hneg : 0 < PaperLib.HomologicalOrientation.b2Neg o) :
    10 * |PaperLib.HomologicalOrientation.signature o| + 16 ≤
      8 * (PaperLib.HomologicalOrientation.b2 o : ℤ)

end CanonicalMegatheorems

/-! ## Corollaries of Donaldson, Freedman, and Furuta -/

section MegatheoremCorollaries

/-- **Triviality of `H²` for smooth even definite `4`-manifolds (Donaldson).**
If a closed connected oriented smooth `4`-manifold `(M, o)` has even definite intersection form on
`H²(M; ℤ)`, then `H²(M; ℤ)` is trivial (`Subsingleton`). -/
@[megatheorem_corollary]
theorem donaldson_subsingleton_integralCohomology_two_of_isEven_isDefinite
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o))
    (hdef : PaperLib.LinearMap.BilinForm.IsDefiniteOnInt
      (PaperLib.HomologicalOrientation.intersectionForm o)) :
    Subsingleton ((TopCat.of M).integralCohomology 2) := by
  have := PaperLib.LinearMap.BilinForm.isTorsionFree_of_isDefiniteOnInt hdef
  let qEquiv := PaperLib.LinearMap.BilinForm.descendTorsionFreeIsometryEquiv
    (PaperLib.HomologicalOrientation.intersectionForm o)
  by_contra hNotSub
  have : Nontrivial ((TopCat.of M).integralCohomology 2) :=
    not_subsingleton_iff_nontrivial.mp hNotSub
  have hNontrivQ : Nontrivial ((TopCat.of M).integralCohomology 2 ⧸
      Submodule.torsion ℤ ((TopCat.of M).integralCohomology 2)) := qEquiv.symm.toEquiv.nontrivial
  have hdefQ : PaperLib.LinearMap.BilinForm.IsDefiniteOnInt
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) := by
    rw [PaperLib.HomologicalOrientation.torsionFreeIntersectionForm_def o]
    exact (PaperLib.LinearMap.BilinForm.IsometryEquiv.isDefiniteOnInt_iff qEquiv).mp hdef
  have hevenQ : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) := by
    rw [PaperLib.HomologicalOrientation.torsionFreeIntersectionForm_def o]
    exact (PaperLib.LinearMap.BilinForm.IsometryEquiv.isEvenInt_iff qEquiv).mp heven
  exact PaperLib.LowDimTopology.FourManifold.donaldson_not_isEven_of_definite_nontrivial
    o hNontrivQ hdefQ hevenQ

section SimplyConnectedSmooth

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- **Topological `S⁴` rigidity for smooth even definite `4`-manifolds (Donaldson + Freedman).**
Every closed simply connected oriented smooth `4`-manifold with even definite intersection form is
homeomorphic to `S⁴`. -/
@[megatheorem_corollary]
theorem donaldson_freedman_homeomorph_sphere_four_of_isEven_isDefinite
    (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o))
    (hdef : PaperLib.LinearMap.BilinForm.IsDefiniteOnInt
      (PaperLib.HomologicalOrientation.intersectionForm o)) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  PaperLib.LowDimTopology.FourManifold.freedman_poincare_homeomorph
    (donaldson_subsingleton_integralCohomology_two_of_isEven_isDefinite o heven hdef)

/-- **Conditional smooth `S⁴` rigidity under the open Smooth `4`-Dimensional Poincaré Conjecture.**
Assuming `SmoothFourDimensionalPoincareConjecture`, every closed simply connected oriented smooth
`4`-manifold with even definite intersection form is smoothly diffeomorphic to `S⁴`. -/
@[megatheorem_corollary]
theorem donaldson_freedman_diffeomorph_sphere_four_of_smoothPoincare
    (hSPC : PaperLib.LowDimTopology.FourManifold.SmoothFourDimensionalPoincareConjecture)
    (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o))
    (hdef : PaperLib.LinearMap.BilinForm.IsDefiniteOnInt
      (PaperLib.HomologicalOrientation.intersectionForm o)) :
    Nonempty (M ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  rw [PaperLib.LowDimTopology.FourManifold.smoothFourDimensionalPoincareConjecture_def] at hSPC
  exact hSPC M (donaldson_freedman_homeomorph_sphere_four_of_isEven_isDefinite o heven hdef)

/-- **Rational form of Furuta's `10/8` inequality**: `(10 / 8) * |σ(M)| + 2 ≤ b₂(M)` over `ℚ`. -/
@[megatheorem_corollary]
theorem furuta_ten_eighths_bound_rat
    (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o))
    (hpos : 0 < PaperLib.HomologicalOrientation.b2Pos o)
    (hneg : 0 < PaperLib.HomologicalOrientation.b2Neg o) :
    (10 / 8 : ℚ) * |(PaperLib.HomologicalOrientation.signature o : ℚ)| + 2 ≤
      (PaperLib.HomologicalOrientation.b2 o : ℚ) := by
  have h := furuta_ten_eighths_bound o heven hpos hneg
  have hq : (10 : ℚ) * |(PaperLib.HomologicalOrientation.signature o : ℚ)| + 16 ≤
      8 * (PaperLib.HomologicalOrientation.b2 o : ℚ) := by exact_mod_cast h
  linarith

end SimplyConnectedSmooth

section EvenUniqueness

variable {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
  [SimplyConnectedSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁]
  [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
  [SimplyConnectedSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂]

/-- **Homeomorphism uniqueness of Freedman realizations of an even integral lattice.**
Any two closed simply connected oriented topological `4`-manifolds realizing the same even integral
lattice `L` are homeomorphic. -/
@[megatheorem_corollary]
theorem freedman_unique_realization_of_isEven
    {V : Type*} [AddCommGroup V] [Module ℚ V] (L : TauCeti.IntegralLattice V) (hEven : L.IsEven)
    (o₁ : HomologicalOrientation M₁ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₂ : HomologicalOrientation M₂ (EuclideanSpace ℝ (Fin 4)) 4)
    (h₁ : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      L.integralForm))
    (h₂ : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₂).IsometryEquiv
      L.integralForm)) :
    Nonempty (M₁ ≃ₜ M₂) := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
  exact PaperLib.LowDimTopology.FourManifold.freedman_classification_even o₁ o₂
    ((PaperLib.LinearMap.BilinForm.IsometryEquiv.isEvenInt_iff e₁).mpr
      ((PaperLib.IntegralLattice.integralForm_isEvenInt_iff L).mpr hEven))
    ⟨e₁.trans e₂.symm⟩

/-- **Topological uniqueness of Freedman's `E₈` `4`-manifold.**
Any two closed simply connected oriented topological `4`-manifolds realizing `E₈` are
homeomorphic. -/
@[megatheorem_corollary]
theorem freedman_unique_e8Manifold
    (o₁ : HomologicalOrientation M₁ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₂ : HomologicalOrientation M₂ (EuclideanSpace ℝ (Fin 4)) 4)
    (h₁ : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      TauCeti.IntegralLattice.typeE₈RootLattice.integralForm))
    (h₂ : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₂).IsometryEquiv
      TauCeti.IntegralLattice.typeE₈RootLattice.integralForm)) :
    Nonempty (M₁ ≃ₜ M₂) :=
  freedman_unique_realization_of_isEven TauCeti.IntegralLattice.typeE₈RootLattice
    TauCeti.IntegralLattice.isEven_typeE₈RootLattice o₁ o₂ h₁ h₂

end EvenUniqueness

end MegatheoremCorollaries

end Topology.Manifold

end PaperLib
